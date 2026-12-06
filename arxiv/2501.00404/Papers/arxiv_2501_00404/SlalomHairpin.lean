module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Coralia Cartis, Raphael Hauser, Yang Liu,
   Karl Welzel, Wenqi Zhu, "Efficient Implementation of Third-Order Tensor Methods with Adaptive
   Regularization for Unconstrained Optimization", arXiv:2501.00404 (v3),
   https://arxiv.org/abs/2501.00404, DOI: https://doi.org/10.1007/s12532-026-00313-6. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00404.TestFunctions

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Two-Dimensional Slalom and Hairpin Turn Test Functions

Formalizes the two-dimensional piecewise $C^3$ slalom and hairpin turn benchmark objectives from
Appendix A.4 of Cartis, Hauser, Liu, Welzel, and Zhu (`arXiv:2501.00404v3`), together with the
branch-shift discrepancy in the printed formula for $f_{\mathrm{slalom}}$.

## Main declarations

- `slalomH4`, `slalomH4_contDiff_three`, `slalomH4_contDiffOn_three`: piecewise $C^3$ transverse
  interpolation function $h_4(x, y)$.
- `slalomStepFun`: main two-dimensional building block $g(x, y)$ (Eq. (37)).
- `hairpinBarrier`, `hairpinBarrier_contDiff_three`, `fHairpin`,
  `fHairpin_contDiff_three`: fourth-order barrier $b$ and globally $C^3$ hairpin turn objective
  (Eq. (39)).
- `fSlalom`, `slalom_printed_y0_discrepancy`, `fSlalomCorrected`,
  `slalom_corrected_branches_agree_at_zero`, `fSlalomCorrected_continuous`,
  `fSlalomCorrected_contDiffOn_ne_zero`, `fSlalomCorrected_not_differentiableAt_zero`: literal
  and shift-corrected slalom functions (Eq. (40)).

## Source correspondence

- `ARp.tex`: Example 1.1 (`lines 43–58`).
- `appendix.tex`: Appendix A.4 (`lines 112–158`), Eq. (37), Eq. (39), Eq. (40).

## Formalization notes

- In Eq. (40) (`appendix.tex:150-152`), the printed $y \le 0$ branch writes
  $g(x + 1 - 2\lfloor (x + 1) / 2 \rfloor, y) + 2\lfloor (x + 1) / 2 \rfloor$, whose first
  argument ranges over $[0, 2)$ rather than $[-1, 1]$ (for instance $3 / 2 \notin [-1, 1]$ at
  $x = 1 / 2$) and evaluates to $1$ at $(x, y) = (0, 0)$ whereas the $y \ge 0$ branch evaluates
  to $0$ (`slalom_printed_y0_discrepancy`). Omitting the inner $+ 1$ yields
  $g(x - 2\lfloor (x + 1) / 2 \rfloor, y) + 2\lfloor (x + 1) / 2 \rfloor$ (`fSlalomCorrected`),
  keeping both shifted arguments in $[-1, 1)$ and making both branches agree identically with
  $r x + h_2(x)$ along $y = 0$ (`slalom_corrected_branches_agree_at_zero`,
  `fSlalomCorrected_continuous`).
-/

public section

open Filter Set Topology
open scoped ContDiff

namespace Papers.arxiv_2501_00404

/-! ### Smoothness gluing helpers on `ℝ` -/

section C3GluingHelpers

private lemma hasDerivAt_of_Iic_Ici {f : ℝ → ℝ} {a d : ℝ}
    (hL : HasDerivWithinAt f d (Iic a) a) (hR : HasDerivWithinAt f d (Ici a) a) :
    HasDerivAt f d a := by
  rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := a)]
  exact hL.union hR

private lemma continuousAt_of_Iic_Ici {f : ℝ → ℝ} {a : ℝ}
    (hL : ContinuousWithinAt f (Iic a) a) (hR : ContinuousWithinAt f (Ici a) a) :
    ContinuousAt f a := by
  rw [← continuousWithinAt_univ, ← Iic_union_Ici (a := a)]
  exact hL.union hR

private lemma Icc_mem_nhdsWithin_Iic {b a : ℝ} (hba : b < a) :
    Icc b a ∈ 𝓝[Iic a] a :=
  Filter.mem_of_superset (inter_mem_nhdsWithin (Iic a) (Ioi_mem_nhds hba))
    fun _ hx ↦ ⟨hx.2.le, hx.1⟩

private lemma Icc_mem_nhdsWithin_Ici {a c : ℝ} (hac : a < c) :
    Icc a c ∈ 𝓝[Ici a] a :=
  Filter.mem_of_superset (inter_mem_nhdsWithin (Ici a) (Iio_mem_nhds hac))
    fun _ hx ↦ ⟨hx.1, hx.2.le⟩

private lemma hasDerivWithinAt_Iic_of_eqOn_Icc {f g : ℝ → ℝ} {b a d : ℝ} (hba : b < a)
    (heq : EqOn f g (Icc b a)) (hg : HasDerivAt g d a) :
    HasDerivWithinAt f d (Iic a) a :=
  hg.hasDerivWithinAt.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (Icc_mem_nhdsWithin_Iic hba) heq) (heq ⟨hba.le, le_rfl⟩)

private lemma hasDerivWithinAt_Ici_of_eqOn_Icc {f g : ℝ → ℝ} {a c d : ℝ} (hac : a < c)
    (heq : EqOn f g (Icc a c)) (hg : HasDerivAt g d a) :
    HasDerivWithinAt f d (Ici a) a :=
  hg.hasDerivWithinAt.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (Icc_mem_nhdsWithin_Ici hac) heq) (heq ⟨le_rfl, hac.le⟩)

private lemma contDiff_three_of_hasDerivAt {f f₁ f₂ f₃ : ℝ → ℝ}
    (hf₁ : ∀ x, HasDerivAt f (f₁ x) x)
    (hf₂ : ∀ x, HasDerivAt f₁ (f₂ x) x)
    (hf₃ : ∀ x, HasDerivAt f₂ (f₃ x) x)
    (hc₃ : Continuous f₃) :
    ContDiff ℝ 3 f ∧ deriv f = f₁ ∧ iteratedDeriv 2 f = f₂ ∧ iteratedDeriv 3 f = f₃ := by
  have hd₀ : deriv f = f₁ := funext fun x ↦ (hf₁ x).deriv
  have hd₁ : deriv f₁ = f₂ := funext fun x ↦ (hf₂ x).deriv
  have hd₂ : deriv f₂ = f₃ := funext fun x ↦ (hf₃ x).deriv
  have hc₁ : ContDiff ℝ 1 f₂ :=
    contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hf₃ x).differentiableAt, hd₂ ▸ hc₃⟩
  have hc₂ : ContDiff ℝ 2 f₁ := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl]
    exact contDiff_succ_iff_deriv.mpr ⟨fun x ↦ (hf₂ x).differentiableAt, by simp, hd₁ ▸ hc₁⟩
  have hc₀ : ContDiff ℝ 3 f := by
    rw [show (3 : ℕ∞ω) = 2 + 1 from rfl]
    exact contDiff_succ_iff_deriv.mpr ⟨fun x ↦ (hf₁ x).differentiableAt, by simp, hd₀ ▸ hc₂⟩
  have hi₂ : iteratedDeriv 2 f = f₂ := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd₀, hd₁]
  have hi₃ : iteratedDeriv 3 f = f₃ := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hi₂, hd₂]
  exact ⟨hc₀, hd₀, hi₂, hi₃⟩

end C3GluingHelpers


section SlalomAndHairpin2D

/-- Transverse piecewise $C^3$ interpolation function `h_4(x, y)` transitioning smoothly from `1`
outside `[-1, 1]` to `y` on `[-1 / 2, 1 / 2]`. -/
noncomputable def slalomH4 (x y : ℝ) : ℝ :=
  if x < -1 then 1
  else if x < -1 / 2 then -slalomH3 (2 * x + 2) * (1 - y) + 1
  else if x ≤ 1 / 2 then y
  else if x ≤ 1 then slalomH3 (2 * x - 1) * (1 - y) + y
  else 1

lemma slalomH4_def (x y : ℝ) :
    slalomH4 x y =
      if x < -1 then 1
      else if x < -1 / 2 then -slalomH3 (2 * x + 2) * (1 - y) + 1
      else if x ≤ 1 / 2 then y
      else if x ≤ 1 then slalomH3 (2 * x - 1) * (1 - y) + y
      else 1 := by
  rw [slalomH4]

private noncomputable def slalomBump (x : ℝ) : ℝ :=
  slalomStep01 (2 * x + 2) - slalomStep01 (2 * x - 1)

private lemma slalomBump_contDiff_three : ContDiff ℝ 3 slalomBump := by
  unfold slalomBump
  have h1 : ContDiff ℝ 3 (fun x : ℝ ↦ slalomStep01 (2 * x + 2)) :=
    slalomStep01_contDiff_three.comp (by fun_prop)
  have h2 : ContDiff ℝ 3 (fun x : ℝ ↦ slalomStep01 (2 * x - 1)) :=
    slalomStep01_contDiff_three.comp (by fun_prop)
  exact h1.sub h2

private lemma slalomH4_eq_bump (x y : ℝ) :
    slalomH4 x y = 1 - slalomBump x * (1 - y) := by
  rw [slalomH4_def]
  unfold slalomBump
  simp only [slalomStep01_def]
  have h3_0 : slalomH3 0 = 0 := by norm_num [slalomH3_def]
  have h3_1 : slalomH3 1 = 1 := by norm_num [slalomH3_def]
  by_cases h1 : x < -1
  · have ha : 2 * x + 2 ≤ 0 := by linarith
    have hb : 2 * x - 1 ≤ 0 := by linarith
    simp only [h1, ha, hb, ↓reduceIte]; ring
  · by_cases h2 : x < -1 / 2
    · have hb : 2 * x - 1 ≤ 0 := by linarith
      have hc : 2 * x + 2 ≤ 1 := by linarith
      rcases eq_or_lt_of_le (not_lt.mp h1) with rfl | hgt
      · norm_num [h3_0]
      · have ha : ¬ 2 * x + 2 ≤ 0 := by linarith
        simp only [h1, h2, ha, hb, hc, ↓reduceIte]; ring
    · by_cases h3 : x ≤ 1 / 2
      · rcases eq_or_lt_of_le (not_lt.mp h2) with rfl | hgt
        · norm_num [h3_1]
        · have ha : ¬ 2 * x + 2 ≤ 0 := by linarith
          have hc : ¬ 2 * x + 2 ≤ 1 := by linarith
          have hb : 2 * x - 1 ≤ 0 := by linarith
          simp only [h1, h2, h3, ha, hb, hc, ↓reduceIte]; ring
      · by_cases h4 : x ≤ 1
        · have ha : ¬ 2 * x + 2 ≤ 0 := by linarith
          have hc : ¬ 2 * x + 2 ≤ 1 := by linarith
          have hb : ¬ 2 * x - 1 ≤ 0 := by linarith
          have hd : 2 * x - 1 ≤ 1 := by linarith
          simp only [h1, h2, h3, h4, ha, hb, hc, hd, ↓reduceIte]; ring
        · have ha : ¬ 2 * x + 2 ≤ 0 := by linarith
          have hc : ¬ 2 * x + 2 ≤ 1 := by linarith
          have hb : ¬ 2 * x - 1 ≤ 0 := by linarith
          have hd : ¬ 2 * x - 1 ≤ 1 := by linarith
          simp only [h1, h2, h3, h4, ha, hb, hc, hd, ↓reduceIte]; ring

/-- Left-transition formula for `slalomH4` on `[-1, -1 / 2)`. -/
theorem slalomH4_of_mem_Ico {x : ℝ} (hx : x ∈ Ico (-1) (-1 / 2)) (y : ℝ) :
    slalomH4 x y = -slalomH3 (2 * x + 2) * (1 - y) + 1 := by
  rw [slalomH4_def]
  split_ifs <;> linarith [hx.1, hx.2]

/-- On `[-1 / 2, 1 / 2]`, `slalomH4 x y = y`. -/
theorem slalomH4_middle {x : ℝ} (hx : x ∈ Icc (-1 / 2) (1 / 2)) (y : ℝ) :
    slalomH4 x y = y := by
  rw [slalomH4_def]
  split_ifs <;> linarith [hx.1, hx.2]

/-- Right-transition formula for `slalomH4` on `(1 / 2, 1]`. -/
theorem slalomH4_of_mem_Ioc {x : ℝ} (hx : x ∈ Ioc (1 / 2) 1) (y : ℝ) :
    slalomH4 x y = slalomH3 (2 * x - 1) * (1 - y) + y := by
  rw [slalomH4_def]
  split_ifs <;> linarith [hx.1, hx.2]

/-- At `x = -1`, `slalomH4 (-1) y = 1`. -/
@[simp, grind =]
theorem slalomH4_boundary_neg_one (y : ℝ) : slalomH4 (-1) y = 1 := by
  rw [slalomH4_of_mem_Ico ⟨le_rfl, by norm_num⟩]
  norm_num [slalomH3_def]

/-- At `x = 1`, `slalomH4 1 y = 1`. -/
@[simp, grind =]
theorem slalomH4_boundary_one (y : ℝ) : slalomH4 1 y = 1 := by
  rw [slalomH4_of_mem_Ioc ⟨by norm_num, le_rfl⟩]
  norm_num [slalomH3_def]

/-- At `y = 1`, `slalomH4 x 1 = 1` for every `x : ℝ`. -/
@[simp, grind =]
theorem slalomH4_one_right (x : ℝ) : slalomH4 x 1 = 1 := by
  rw [slalomH4_eq_bump]
  ring

/-- Joint `C^3` smoothness of `slalomH4` on `ℝ × ℝ`. -/
theorem slalomH4_joint_contDiff_three :
    ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ slalomH4 p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ slalomH4 p.1 p.2) =
      fun p : ℝ × ℝ ↦ 1 - slalomBump p.1 * (1 - p.2) :=
    funext fun p ↦ slalomH4_eq_bump p.1 p.2
  rw [heq]
  have hb : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ slalomBump p.1) :=
    slalomBump_contDiff_three.comp contDiff_fst
  exact contDiff_const.sub (hb.mul (contDiff_const.sub contDiff_snd))

/-- For fixed `y : ℝ`, `x ↦ slalomH4 x y` is `C^3` on `ℝ`. -/
theorem slalomH4_contDiff_three (y : ℝ) :
    ContDiff ℝ 3 (fun x ↦ slalomH4 x y) := by
  have heq : (fun x ↦ slalomH4 x y) = fun x ↦ 1 - slalomBump x * (1 - y) :=
    funext fun x ↦ slalomH4_eq_bump x y
  rw [heq]
  exact contDiff_const.sub (slalomBump_contDiff_three.mul contDiff_const)

/-- For fixed `y : ℝ`, `x ↦ slalomH4 x y` is `C^3` on `[-1, 1]` (and hence on `(-1, 1)`). -/
theorem slalomH4_contDiffOn_three (y : ℝ) :
    ContDiffOn ℝ 3 (fun x ↦ slalomH4 x y) (Icc (-1) 1) :=
  (slalomH4_contDiff_three y).contDiffOn

/-- Slalom and hairpin building block `g(x, y) = h_2(x) h_4(x, 2 / (1 + exp y))`. -/
noncomputable def slalomStepFun (x y : ℝ) : ℝ :=
  slalomH2 x * slalomH4 x (2 / (1 + Real.exp y))

lemma slalomStepFun_def (x y : ℝ) :
    slalomStepFun x y = slalomH2 x * slalomH4 x (2 / (1 + Real.exp y)) := by
  rw [slalomStepFun]

/-- Along `y = 0`, `slalomStepFun x 0 = slalomH2 x`. -/
@[simp, grind =]
theorem slalomStepFun_zero_right (x : ℝ) :
    slalomStepFun x 0 = slalomH2 x := by
  rw [slalomStepFun_def]
  norm_num

private lemma contDiff_three_two_div_one_add_exp :
    ContDiff ℝ 3 (fun y : ℝ ↦ 2 / (1 + Real.exp y)) := by
  have hden : ContDiff ℝ 3 (fun y : ℝ ↦ 1 + Real.exp y) := by fun_prop
  exact contDiff_const.div hden fun y ↦ by linarith [Real.exp_pos y]

/-- Joint `C^3` smoothness of `slalomStepFun` on `ℝ × ℝ`. -/
theorem slalomStepFun_contDiff_three :
    ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ slalomStepFun p.1 p.2) := by
  have h1 : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ slalomH2 p.1) :=
    slalomH2_contDiff_three.comp contDiff_fst
  have h2 : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ slalomH4 p.1 (2 / (1 + Real.exp p.2))) :=
    slalomH4_joint_contDiff_three.comp
      (contDiff_fst.prodMk (contDiff_three_two_div_one_add_exp.comp contDiff_snd))
  exact h1.mul h2

/-- Fourth-order box-barrier helper `b(x, xMin, xMax)` vanishing on `(xMin, xMax)` and growing as
`(x - xMin) ^ 4` below `xMin` and `(x - xMax) ^ 4` above `xMax`. -/
noncomputable def hairpinBarrier (x xMin xMax : ℝ) : ℝ :=
  if x ≤ xMin then (x - xMin) ^ 4
  else if xMax ≤ x then (x - xMax) ^ 4
  else 0

lemma hairpinBarrier_def (x xMin xMax : ℝ) :
    hairpinBarrier x xMin xMax =
      if x ≤ xMin then (x - xMin) ^ 4
      else if xMax ≤ x then (x - xMax) ^ 4
      else 0 := by
  rw [hairpinBarrier]

/-- Below `xMin`, `hairpinBarrier x xMin xMax = (x - xMin) ^ 4`. -/
theorem hairpinBarrier_of_le {x xMin xMax : ℝ} (hx : x ≤ xMin) :
    hairpinBarrier x xMin xMax = (x - xMin) ^ 4 := by
  rw [hairpinBarrier_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

/-- Strictly inside `(xMin, xMax)`, `hairpinBarrier` vanishes. -/
theorem hairpinBarrier_of_mem_Ioo {x xMin xMax : ℝ} (hx : x ∈ Ioo xMin xMax) :
    hairpinBarrier x xMin xMax = 0 := by
  rw [hairpinBarrier_def]
  split_ifs <;> linarith [hx.1, hx.2]

/-- Above `xMax` (when `xMin ≤ xMax`), `hairpinBarrier x xMin xMax = (x - xMax) ^ 4`. -/
theorem hairpinBarrier_of_ge {x xMin xMax : ℝ} (h : xMin ≤ xMax) (hx : xMax ≤ x) :
    hairpinBarrier x xMin xMax = (x - xMax) ^ 4 := by
  rw [hairpinBarrier_def]
  split_ifs with hle
  · have hx1 : x = xMin := le_antisymm hle (h.trans hx)
    have hx2 : xMin = xMax := le_antisymm h (hx.trans hle)
    subst hx1; subst hx2; rfl
  · rfl

/-- `hairpinBarrier` is everywhere nonnegative. -/
theorem hairpinBarrier_nonneg (x xMin xMax : ℝ) :
    0 ≤ hairpinBarrier x xMin xMax := by
  rw [hairpinBarrier_def]
  split_ifs <;> positivity

private noncomputable def posPowFour (t : ℝ) : ℝ :=
  if 0 ≤ t then t ^ 4 else 0

private lemma posPowFour_contDiff_three : ContDiff ℝ 3 posPowFour := by
  let f₁ : ℝ → ℝ := fun t ↦ if 0 ≤ t then 4 * t ^ 3 else 0
  let f₂ : ℝ → ℝ := fun t ↦ if 0 ≤ t then 12 * t ^ 2 else 0
  let f₃ : ℝ → ℝ := fun t ↦ if 0 ≤ t then 24 * t else 0
  refine (contDiff_three_of_hasDerivAt (f₁ := f₁) (f₂ := f₂) (f₃ := f₃) ?_ ?_ ?_ ?_).1
  · intro t
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · simp only [f₁, not_le.mpr hlt, ↓reduceIte]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt)
          fun s (hs : s < 0) ↦ by simp [posPowFour, not_le.mpr hs])
    · simp only [f₁, le_refl, ↓reduceIte, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
      apply hasDerivAt_of_Iic_Ici
      · exact hasDerivWithinAt_Iic_of_eqOn_Icc (b := -1) (g := fun _ ↦ 0) (by norm_num)
          (fun s hs ↦ by
            rcases eq_or_lt_of_le hs.2 with rfl | hlt
            · simp [posPowFour]
            · simp [posPowFour, not_le.mpr hlt])
          (hasDerivAt_const 0 0)
      · exact hasDerivWithinAt_Ici_of_eqOn_Icc (c := 1) (g := fun s ↦ s ^ 4) (by norm_num)
          (fun s hs ↦ by simp [posPowFour, hs.1])
          (by simpa using hasDerivAt_pow 4 (0 : ℝ))
    · simp only [f₁, hgt.le, ↓reduceIte]
      exact (by simpa using hasDerivAt_pow 4 t :
          HasDerivAt (fun s : ℝ ↦ s ^ 4) (4 * t ^ 3) t).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt)
          fun s (hs : 0 < s) ↦ by simp [posPowFour, hs.le])
  · intro t
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · simp only [f₂, not_le.mpr hlt, ↓reduceIte]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt)
          fun s (hs : s < 0) ↦ by simp [f₁, not_le.mpr hs])
    · simp only [f₂, le_refl, ↓reduceIte, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
      apply hasDerivAt_of_Iic_Ici
      · exact hasDerivWithinAt_Iic_of_eqOn_Icc (b := -1) (g := fun _ ↦ 0) (by norm_num)
          (fun s hs ↦ by
            rcases eq_or_lt_of_le hs.2 with rfl | hlt
            · simp [f₁]
            · simp [f₁, not_le.mpr hlt])
          (hasDerivAt_const 0 0)
      · exact hasDerivWithinAt_Ici_of_eqOn_Icc (c := 1) (g := fun s ↦ 4 * s ^ 3) (by norm_num)
          (fun s hs ↦ by simp [f₁, hs.1])
          (by simpa using (hasDerivAt_pow 3 (0 : ℝ)).const_mul 4)
    · simp only [f₂, hgt.le, ↓reduceIte]
      have hd : HasDerivAt (fun s : ℝ ↦ 4 * s ^ 3) (12 * t ^ 2) t := by
        convert (hasDerivAt_pow 3 t).const_mul 4 using 1
        ring
      exact hd.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt)
          fun s (hs : 0 < s) ↦ by simp [f₁, hs.le])
  · intro t
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · simp only [f₃, not_le.mpr hlt, ↓reduceIte]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt)
          fun s (hs : s < 0) ↦ by simp [f₂, not_le.mpr hs])
    · simp only [f₃, le_refl, ↓reduceIte, mul_zero]
      apply hasDerivAt_of_Iic_Ici
      · exact hasDerivWithinAt_Iic_of_eqOn_Icc (b := -1) (g := fun _ ↦ 0) (by norm_num)
          (fun s hs ↦ by
            rcases eq_or_lt_of_le hs.2 with rfl | hlt
            · simp [f₂]
            · simp [f₂, not_le.mpr hlt])
          (hasDerivAt_const 0 0)
      · exact hasDerivWithinAt_Ici_of_eqOn_Icc (c := 1) (g := fun s ↦ 12 * s ^ 2) (by norm_num)
          (fun s hs ↦ by simp [f₂, hs.1])
          (by simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul 12)
    · simp only [f₃, hgt.le, ↓reduceIte]
      have hd : HasDerivAt (fun s : ℝ ↦ 12 * s ^ 2) (24 * t) t := by
        convert (hasDerivAt_pow 2 t).const_mul 12 using 1
        ring
      exact hd.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt)
          fun s (hs : 0 < s) ↦ by simp [f₂, hs.le])
  · have heq : f₃ = fun t : ℝ ↦ 24 * max t 0 := by
      ext t
      by_cases ht : 0 ≤ t
      · simp [f₃, ht]
      · simp [f₃, ht, max_eq_right (le_of_not_ge ht)]
    rw [heq]
    exact continuous_const.mul (continuous_id.max continuous_const)

/-- For `xMin ≤ xMax`, `x ↦ hairpinBarrier x xMin xMax` is three times continuously
differentiable on `ℝ`. -/
theorem hairpinBarrier_contDiff_three {xMin xMax : ℝ} (h : xMin ≤ xMax) :
    ContDiff ℝ 3 (fun x ↦ hairpinBarrier x xMin xMax) := by
  have heq : (fun x ↦ hairpinBarrier x xMin xMax) =
      fun x ↦ posPowFour (xMin - x) + posPowFour (x - xMax) := by
    ext x
    rw [hairpinBarrier_def]
    unfold posPowFour
    by_cases hx1 : x ≤ xMin
    · have ha : 0 ≤ xMin - x := by linarith
      rcases eq_or_lt_of_le (hx1.trans h) with hx2 | hx2
      · have h0a : x = xMin := le_antisymm hx1 (hx2 ▸ h)
        subst h0a; subst hx2; norm_num
      · have hb : ¬ 0 ≤ x - xMax := by linarith
        simp [hx1, ha, hb]; ring
    · have ha : ¬ 0 ≤ xMin - x := by linarith
      by_cases hx2 : xMax ≤ x
      · have hb : 0 ≤ x - xMax := by linarith
        simp [hx1, hx2, ha, hb]
      · have hb : ¬ 0 ≤ x - xMax := by linarith
        simp [hx1, hx2, ha, hb]
  rw [heq]
  have h1 : ContDiff ℝ 3 (fun x : ℝ ↦ posPowFour (xMin - x)) :=
    posPowFour_contDiff_three.comp (by fun_prop)
  have h2 : ContDiff ℝ 3 (fun x : ℝ ↦ posPowFour (x - xMax)) :=
    posPowFour_contDiff_three.comp (by fun_prop)
  exact h1.add h2

/-- Hairpin turn test function
`f_hairpin(x, y) = g(x, y) + r x + 50 b(x, -2 / 5, 1 / 2) + 50 b(y, 0, 5)`. -/
noncomputable def fHairpin (r x y : ℝ) : ℝ :=
  slalomStepFun x y + r * x + 50 * hairpinBarrier x (-2 / 5) (1 / 2) +
    50 * hairpinBarrier y 0 5

lemma fHairpin_def (r x y : ℝ) :
    fHairpin r x y =
      slalomStepFun x y + r * x + 50 * hairpinBarrier x (-2 / 5) (1 / 2) +
        50 * hairpinBarrier y 0 5 := by
  rw [fHairpin]

/-- Joint `C^3` smoothness of `fHairpin r` on `ℝ × ℝ`. -/
theorem fHairpin_contDiff_three (r : ℝ) :
    ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ fHairpin r p.1 p.2) := by
  have hbx : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ hairpinBarrier p.1 (-2 / 5) (1 / 2)) :=
    (hairpinBarrier_contDiff_three (by norm_num)).comp contDiff_fst
  have hby : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ hairpinBarrier p.2 0 5) :=
    (hairpinBarrier_contDiff_three (by norm_num)).comp contDiff_snd
  have hlin : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ r * p.1) := contDiff_const.mul contDiff_fst
  exact ((slalomStepFun_contDiff_three.add hlin).add (contDiff_const.mul hbx)).add
    (contDiff_const.mul hby)

/-- Literal slalom test function matching the printed piecewise formula:
for `y ≤ 0`, `r x + g(x + 1 - 2⌊(x + 1) / 2⌋, y) + 2⌊(x + 1) / 2⌋`;
for `y > 0`, `r x + g(x - 2⌊x / 2⌋ - 1, y) + 2⌊x / 2⌋ + 1`. -/
noncomputable def fSlalom (r x y : ℝ) : ℝ :=
  if y ≤ 0 then
    r * x + slalomStepFun (x + 1 - 2 * ⌊(x + 1) / 2⌋) y + 2 * ⌊(x + 1) / 2⌋
  else
    r * x + slalomStepFun (x - 2 * ⌊x / 2⌋ - 1) y + 2 * ⌊x / 2⌋ + 1

lemma fSlalom_def (r x y : ℝ) :
    fSlalom r x y =
      if y ≤ 0 then
        r * x + slalomStepFun (x + 1 - 2 * ⌊(x + 1) / 2⌋) y + 2 * ⌊(x + 1) / 2⌋
      else
        r * x + slalomStepFun (x - 2 * ⌊x / 2⌋ - 1) y + 2 * ⌊x / 2⌋ + 1 := by
  rw [fSlalom]

/-- Discrepancy in the printed slalom formula along `y = 0`:
1. At `(x, y) = (0, 0)`, the printed `y ≤ 0` branch evaluates to `1` while the printed `y ≥ 0`
   branch evaluates to `0`, so `y ↦ fSlalom r 0 y` is discontinuous at `y = 0`.
2. At `x = 1 / 2`, the printed lower-branch shift `x + 1 - 2⌊(x + 1) / 2⌋` equals `3 / 2`, which
   lies outside `[-1, 1]`. -/
theorem slalom_printed_y0_discrepancy (r : ℝ) :
    slalomStepFun ((0 : ℝ) + 1 - 2 * ⌊((0 : ℝ) + 1) / 2⌋) 0 +
        2 * ⌊((0 : ℝ) + 1) / 2⌋ = 1 ∧
      slalomStepFun ((0 : ℝ) - 2 * ⌊(0 : ℝ) / 2⌋ - 1) 0 +
        2 * ⌊(0 : ℝ) / 2⌋ + 1 = 0 ∧
      ((1 / 2 : ℝ) + 1 - 2 * ⌊((1 / 2 : ℝ) + 1) / 2⌋ = 3 / 2 ∧
        (3 / 2 : ℝ) ∉ Icc (-1 : ℝ) 1) ∧
      ¬ ContinuousAt (fSlalom r 0) 0 := by
  have hfl_half : ⌊((0 : ℝ) + 1) / 2⌋ = 0 :=
    Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hfl_zero : ⌊(0 : ℝ) / 2⌋ = 0 :=
    Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hfl_34 : ⌊((1 / 2 : ℝ) + 1) / 2⌋ = 0 :=
    Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hh2_1 : slalomH2 1 = 1 := by
    have h1 : ⌊(1 : ℝ) + 1 / 2⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [slalomH2_def, h1]
    push_cast
    rw [slalomH1_def]
    norm_num
  have hh2_neg1 : slalomH2 (-1) = -1 := by
    have := slalomH2_sub_intCast 1 2
    norm_num at this
    linarith
  have hb1 : slalomStepFun ((0 : ℝ) + 1 - 2 * ⌊((0 : ℝ) + 1) / 2⌋) 0 +
      2 * ⌊((0 : ℝ) + 1) / 2⌋ = 1 := by
    rw [hfl_half]
    simp [hh2_1]
  have hb2 : slalomStepFun ((0 : ℝ) - 2 * ⌊(0 : ℝ) / 2⌋ - 1) 0 +
      2 * ⌊(0 : ℝ) / 2⌋ + 1 = 0 := by
    rw [hfl_zero]
    simp [hh2_neg1]
  refine ⟨hb1, hb2, ⟨by rw [hfl_34]; norm_num, by simp; norm_num⟩, ?_⟩
  intro hcont
  have hf0 : fSlalom r 0 0 = 1 := by
    rw [fSlalom_def, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
    linarith [hb1]
  have hfy : ∀ y : ℝ, 0 < y → fSlalom r 0 y = 0 := by
    intro y hy
    rw [fSlalom_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hy), hfl_zero]
    simp [slalomStepFun_def, hh2_neg1]
  have htend1 : Tendsto (fSlalom r 0) (𝓝[>] 0) (𝓝 1) := by
    rw [← hf0]
    exact hcont.continuousWithinAt
  have htend0 : Tendsto (fSlalom r 0) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr'
      (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun y hy ↦ (hfy y hy).symm)
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique htend1 htend0
  norm_num at h10

/-- Shift-corrected slalom function replacing `x + 1 - 2⌊(x + 1) / 2⌋` by
`x - 2⌊(x + 1) / 2⌋` in the `y ≤ 0` branch so that both reduced `x`-arguments lie in `[-1, 1)`
and the two branches agree along `y = 0`. -/
noncomputable def fSlalomCorrected (r x y : ℝ) : ℝ :=
  if y ≤ 0 then
    r * x + slalomStepFun (x - 2 * ⌊(x + 1) / 2⌋) y + 2 * ⌊(x + 1) / 2⌋
  else
    r * x + slalomStepFun (x - 2 * ⌊x / 2⌋ - 1) y + 2 * ⌊x / 2⌋ + 1

lemma fSlalomCorrected_def (r x y : ℝ) :
    fSlalomCorrected r x y =
      if y ≤ 0 then
        r * x + slalomStepFun (x - 2 * ⌊(x + 1) / 2⌋) y + 2 * ⌊(x + 1) / 2⌋
      else
        r * x + slalomStepFun (x - 2 * ⌊x / 2⌋ - 1) y + 2 * ⌊x / 2⌋ + 1 := by
  rw [fSlalomCorrected]

/-- For all `x : ℝ`, the corrected `y ≤ 0` reduced coordinate `x - 2⌊(x + 1) / 2⌋` lies in
`[-1, 1)`. -/
theorem slalom_corrected_lower_arg_mem_Ico (x : ℝ) :
    x - 2 * ⌊(x + 1) / 2⌋ ∈ Ico (-1 : ℝ) 1 := by
  have hle := Int.floor_le ((x + 1) / 2)
  have hlt := Int.lt_floor_add_one ((x + 1) / 2)
  exact ⟨by linarith, by linarith⟩

/-- For all `x : ℝ`, the `y ≥ 0` reduced coordinate `x - 2⌊x / 2⌋ - 1` lies in `[-1, 1)`. -/
theorem slalom_corrected_upper_arg_mem_Ico (x : ℝ) :
    x - 2 * ⌊x / 2⌋ - 1 ∈ Ico (-1 : ℝ) 1 := by
  have hle := Int.floor_le (x / 2)
  have hlt := Int.lt_floor_add_one (x / 2)
  exact ⟨by linarith, by linarith⟩

/-- Along `y = 0`, both branches of `fSlalomCorrected` equal `r * x + slalomH2 x` for all
`x : ℝ`. -/
theorem slalom_corrected_branches_agree_at_zero (r x : ℝ) :
    r * x + slalomStepFun (x - 2 * ⌊(x + 1) / 2⌋) 0 + 2 * ⌊(x + 1) / 2⌋ =
        r * x + slalomH2 x ∧
      r * x + slalomStepFun (x - 2 * ⌊x / 2⌋ - 1) 0 + 2 * ⌊x / 2⌋ + 1 =
        r * x + slalomH2 x := by
  have h1 : slalomH2 (x - 2 * ⌊(x + 1) / 2⌋) + 2 * ⌊(x + 1) / 2⌋ = slalomH2 x := by
    have hs := slalomH2_sub_intCast x (2 * ⌊(x + 1) / 2⌋)
    push_cast at hs
    linarith
  have h2 : slalomH2 (x - 2 * ⌊x / 2⌋ - 1) + 2 * ⌊x / 2⌋ + 1 = slalomH2 x := by
    have hs := slalomH2_sub_intCast x (2 * ⌊x / 2⌋ + 1)
    push_cast at hs
    rw [show x - (2 * (⌊x / 2⌋ : ℝ) + 1) = x - 2 * ⌊x / 2⌋ - 1 by ring] at hs
    linarith
  simp only [slalomStepFun_zero_right]
  exact ⟨by linarith, by linarith⟩

@[simp, grind =]
theorem fSlalomCorrected_zero_right (r x : ℝ) :
    fSlalomCorrected r x 0 = r * x + slalomH2 x := by
  rw [fSlalomCorrected_def, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
  exact (slalom_corrected_branches_agree_at_zero r x).1

private noncomputable def slalomPeriodicWave (x : ℝ) : ℝ :=
  slalomH2 (x - 2 * ⌊(x + 1) / 2⌋) * slalomBump (x - 2 * ⌊(x + 1) / 2⌋)

private lemma slalomBump_eq_zero_of_le_neg_one {u : ℝ} (hu : u ≤ -1) :
    slalomBump u = 0 := by
  unfold slalomBump
  simp only [slalomStep01_def]
  simp [show 2 * u + 2 ≤ 0 by linarith, show 2 * u - 1 ≤ 0 by linarith]

private lemma slalomBump_eq_zero_of_one_le {u : ℝ} (hu : 1 ≤ u) :
    slalomBump u = 0 := by
  unfold slalomBump
  simp only [slalomStep01_def]
  rcases eq_or_lt_of_le hu with rfl | hgt
  · norm_num [slalomH3_def]
  · simp [not_le.mpr (by linarith : (0 : ℝ) < 2 * u + 2),
      not_le.mpr (by linarith : (1 : ℝ) < 2 * u + 2),
      not_le.mpr (by linarith : (0 : ℝ) < 2 * u - 1),
      not_le.mpr (by linarith : (1 : ℝ) < 2 * u - 1)]

private lemma deriv_zero_at_boundary_of_eq_zero_left {g : ℝ → ℝ} (hc : Continuous (deriv g))
    (h0 : ∀ u < -1, g u = 0) : deriv g (-1) = 0 := by
  have hev : deriv g =ᶠ[𝓝[<] (-1)] fun _ ↦ (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with u (hu : u < -1)
    exact ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Iio_mem_nhds hu) fun t (ht : t < -1) ↦ h0 t ht)).deriv
  have ht1 : Tendsto (deriv g) (𝓝[<] (-1)) (𝓝 (deriv g (-1))) :=
    hc.continuousAt.continuousWithinAt
  have ht0 : Tendsto (deriv g) (𝓝[<] (-1)) (𝓝 0) :=
    tendsto_const_nhds.congr' hev.symm
  exact tendsto_nhds_unique ht1 ht0

private lemma deriv_zero_at_boundary_of_eq_zero_right {g : ℝ → ℝ} (hc : Continuous (deriv g))
    (h0 : ∀ u, 1 < u → g u = 0) : deriv g 1 = 0 := by
  have hev : deriv g =ᶠ[𝓝[>] 1] fun _ ↦ (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with u (hu : 1 < u)
    exact ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hu) fun t (ht : 1 < t) ↦ h0 t ht)).deriv
  have ht1 : Tendsto (deriv g) (𝓝[>] 1) (𝓝 (deriv g 1)) :=
    hc.continuousAt.continuousWithinAt
  have ht0 : Tendsto (deriv g) (𝓝[>] 1) (𝓝 0) :=
    tendsto_const_nhds.congr' hev.symm
  exact tendsto_nhds_unique ht1 ht0

private lemma slalomPeriodicWave_contDiff_three :
    ContDiff ℝ 3 slalomPeriodicWave := by
  let ψ : ℝ → ℝ := fun u ↦ slalomH2 u * slalomBump u
  have hψ3 : ContDiff ℝ 3 ψ := slalomH2_contDiff_three.mul slalomBump_contDiff_three
  have hψ_diff : Differentiable ℝ ψ := by
    rw [show (3 : ℕ∞ω) = 2 + 1 from rfl] at hψ3
    exact (contDiff_succ_iff_deriv.mp hψ3).1
  let ψ₁ : ℝ → ℝ := deriv ψ
  have hψ1_c2 : ContDiff ℝ 2 ψ₁ := by
    rw [show (3 : ℕ∞ω) = 2 + 1 from rfl] at hψ3
    exact (contDiff_succ_iff_deriv.mp hψ3).2.2
  have hψ1_diff : Differentiable ℝ ψ₁ := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl] at hψ1_c2
    exact (contDiff_succ_iff_deriv.mp hψ1_c2).1
  let ψ₂ : ℝ → ℝ := deriv ψ₁
  have hψ2_c1 : ContDiff ℝ 1 ψ₂ := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl] at hψ1_c2
    exact (contDiff_succ_iff_deriv.mp hψ1_c2).2.2
  have hψ2_diff : Differentiable ℝ ψ₂ := (contDiff_one_iff_deriv.mp hψ2_c1).1
  let ψ₃ : ℝ → ℝ := deriv ψ₂
  have hψ3_cont : Continuous ψ₃ := (contDiff_one_iff_deriv.mp hψ2_c1).2
  have hψ_L : ∀ u ≤ -1, ψ u = 0 := fun u hu ↦ by simp [ψ, slalomBump_eq_zero_of_le_neg_one hu]
  have hψ_R : ∀ u, 1 ≤ u → ψ u = 0 := fun u hu ↦ by simp [ψ, slalomBump_eq_zero_of_one_le hu]
  have hψ1_L : ∀ u < -1, ψ₁ u = 0 := fun u hu ↦
    ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Iio_mem_nhds hu) fun t (ht : t < -1) ↦ hψ_L t ht.le)).deriv
  have hψ1_R : ∀ u, 1 < u → ψ₁ u = 0 := fun u hu ↦
    ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hu) fun t (ht : 1 < t) ↦ hψ_R t ht.le)).deriv
  have hψ2_L : ∀ u < -1, ψ₂ u = 0 := fun u hu ↦
    ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Iio_mem_nhds hu) fun t (ht : t < -1) ↦ hψ1_L t ht)).deriv
  have hψ2_R : ∀ u, 1 < u → ψ₂ u = 0 := fun u hu ↦
    ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hu) fun t (ht : 1 < t) ↦ hψ1_R t ht)).deriv
  have hψ1_neg1 : ψ₁ (-1) = 0 :=
    deriv_zero_at_boundary_of_eq_zero_left hψ1_c2.continuous fun u hu ↦ hψ_L u hu.le
  have hψ1_pos1 : ψ₁ 1 = 0 :=
    deriv_zero_at_boundary_of_eq_zero_right hψ1_c2.continuous fun u hu ↦ hψ_R u hu.le
  have hψ2_neg1 : ψ₂ (-1) = 0 :=
    deriv_zero_at_boundary_of_eq_zero_left hψ2_c1.continuous hψ1_L
  have hψ2_pos1 : ψ₂ 1 = 0 :=
    deriv_zero_at_boundary_of_eq_zero_right hψ2_c1.continuous hψ1_R
  have hψ3_neg1 : ψ₃ (-1) = 0 :=
    deriv_zero_at_boundary_of_eq_zero_left hψ3_cont hψ2_L
  have hψ3_pos1 : ψ₃ 1 = 0 :=
    deriv_zero_at_boundary_of_eq_zero_right hψ3_cont hψ2_R
  let φ₁ : ℝ → ℝ := fun x ↦ ψ₁ (x - 2 * ⌊(x + 1) / 2⌋)
  let φ₂ : ℝ → ℝ := fun x ↦ ψ₂ (x - 2 * ⌊(x + 1) / 2⌋)
  let φ₃ : ℝ → ℝ := fun x ↦ ψ₃ (x - 2 * ⌊(x + 1) / 2⌋)
  have h_eq_on : ∀ (g : ℝ → ℝ), g (-1) = 0 → g 1 = 0 → ∀ m : ℤ,
      EqOn (fun x ↦ g (x - 2 * ⌊(x + 1) / 2⌋)) (fun x ↦ g (x - 2 * m))
        (Icc (2 * (m : ℝ) - 1) (2 * (m : ℝ) + 1)) := by
    intro g hgL hgR m x hx
    dsimp only
    rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · have hfl : ⌊(2 * (m : ℝ) + 1 + 1) / 2⌋ = m + 1 := by
        rw [show (2 * (m : ℝ) + 1 + 1) / 2 = ((m + 1 : ℤ) : ℝ) by push_cast; ring,
          Int.floor_intCast]
      rw [hfl]
      push_cast
      rw [show 2 * (m : ℝ) + 1 - 2 * (m + 1) = -1 by ring,
        show 2 * (m : ℝ) + 1 - 2 * m = 1 by ring, hgL, hgR]
    · have hfl : ⌊(x + 1) / 2⌋ = m :=
        Int.floor_eq_iff.mpr ⟨by linarith [hx.1], by linarith⟩
      rw [hfl]
  have hstep : ∀ {F F' : ℝ → ℝ} (hFd : Differentiable ℝ F) (hDF : deriv F = F')
      (hFL : F (-1) = 0) (hFR : F 1 = 0) (hF'L : F' (-1) = 0) (hF'R : F' 1 = 0) (x : ℝ),
      HasDerivAt (fun t ↦ F (t - 2 * ⌊(t + 1) / 2⌋)) (F' (x - 2 * ⌊(x + 1) / 2⌋)) x := by
    intro F F' hFd hDF hFL hFR hF'L hF'R x
    have hFp : ∀ (m : ℤ) (t : ℝ),
        HasDerivAt (fun s : ℝ ↦ F (s - 2 * m)) (F' (t - 2 * m)) t := by
      intro m t
      have hd : HasDerivAt F (F' (t - 2 * m)) (t - 2 * m) := hDF ▸ (hFd (t - 2 * m)).hasDerivAt
      simpa [Function.comp_def] using hd.comp t ((hasDerivAt_id t).sub_const (2 * (m : ℝ)))
    let k : ℤ := ⌊(x + 1) / 2⌋
    by_cases hxk : (x + 1) / 2 = k
    · let m : ℤ := k - 1
      have hxm : x = 2 * (m : ℝ) + 1 := by push_cast [m]; linarith
      rw [hxm]
      have hdL := h_eq_on F' hF'L hF'R m ⟨by linarith, le_rfl⟩
      have hdR := h_eq_on F' hF'L hF'R (m + 1) (x := 2 * (m : ℝ) + 1)
        ⟨by push_cast; linarith, by push_cast; linarith⟩
      dsimp only at hdL hdR
      apply hasDerivAt_of_Iic_Ici
      · rw [hdL]
        exact hasDerivWithinAt_Iic_of_eqOn_Icc (b := 2 * (m : ℝ) - 1) (by linarith)
          (h_eq_on F hFL hFR m) (hFp m _)
      · rw [hdR]
        exact hasDerivWithinAt_Ici_of_eqOn_Icc (c := 2 * ((m + 1 : ℤ) : ℝ) + 1)
          (by push_cast; linarith)
          (fun t ht ↦ h_eq_on F hFL hFR (m + 1) ⟨by push_cast; linarith [ht.1], ht.2⟩)
          (hFp (m + 1) _)
    · have hlt1 : 2 * (k : ℝ) - 1 < x := by
        have := lt_of_le_of_ne (Int.floor_le ((x + 1) / 2)) (Ne.symm hxk)
        linarith
      have hlt2 : x < 2 * (k : ℝ) + 1 := by
        have := Int.lt_floor_add_one ((x + 1) / 2)
        linarith
      have hdk : F' (x - 2 * ⌊(x + 1) / 2⌋) = F' (x - 2 * k) :=
        h_eq_on F' hF'L hF'R k ⟨hlt1.le, hlt2.le⟩
      rw [hdk]
      exact (hFp k x).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hlt1 hlt2)
          fun t ht ↦ h_eq_on F hFL hFR k ⟨ht.1.le, ht.2.le⟩)
  refine (contDiff_three_of_hasDerivAt (f₁ := φ₁) (f₂ := φ₂) (f₃ := φ₃) ?_ ?_ ?_ ?_).1
  · exact hstep hψ_diff rfl (hψ_L (-1) le_rfl) (hψ_R 1 le_rfl) hψ1_neg1 hψ1_pos1
  · exact hstep hψ1_diff rfl hψ1_neg1 hψ1_pos1 hψ2_neg1 hψ2_pos1
  · exact hstep hψ2_diff rfl hψ2_neg1 hψ2_pos1 hψ3_neg1 hψ3_pos1
  · rw [continuous_iff_continuousAt]
    intro x
    have hc_shift : ∀ m : ℤ, Continuous (fun t : ℝ ↦ ψ₃ (t - 2 * m)) :=
      fun m ↦ hψ3_cont.comp (continuous_id.sub continuous_const)
    let k : ℤ := ⌊(x + 1) / 2⌋
    by_cases hxk : (x + 1) / 2 = k
    · let m : ℤ := k - 1
      have hxm : x = 2 * (m : ℝ) + 1 := by push_cast [m]; linarith
      rw [hxm]
      apply continuousAt_of_Iic_Ici
      · exact (hc_shift m).continuousWithinAt.congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem
            (Icc_mem_nhdsWithin_Iic (b := 2 * (m : ℝ) - 1) (by linarith))
            (h_eq_on ψ₃ hψ3_neg1 hψ3_pos1 m))
          (h_eq_on ψ₃ hψ3_neg1 hψ3_pos1 m ⟨by linarith, le_rfl⟩)
      · exact (hc_shift (m + 1)).continuousWithinAt.congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem
            (Icc_mem_nhdsWithin_Ici (c := 2 * ((m + 1 : ℤ) : ℝ) + 1) (by push_cast; linarith))
            fun t ht ↦ h_eq_on ψ₃ hψ3_neg1 hψ3_pos1 (m + 1)
              ⟨by push_cast; linarith [ht.1], ht.2⟩)
          (h_eq_on ψ₃ hψ3_neg1 hψ3_pos1 (m + 1)
            ⟨by push_cast; linarith, by push_cast; linarith⟩)
    · have hlt1 : 2 * (k : ℝ) - 1 < x := by
        linarith [lt_of_le_of_ne (Int.floor_le ((x + 1) / 2)) (Ne.symm hxk)]
      have hlt2 : x < 2 * (k : ℝ) + 1 := by linarith [Int.lt_floor_add_one ((x + 1) / 2)]
      exact (hc_shift k).continuousAt.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hlt1 hlt2)
          fun t ht ↦ h_eq_on ψ₃ hψ3_neg1 hψ3_pos1 k ⟨ht.1.le, ht.2.le⟩)

private noncomputable def slalomLowerSmooth (r : ℝ) (p : ℝ × ℝ) : ℝ :=
  r * p.1 + slalomH2 p.1 - slalomPeriodicWave p.1 * (1 - 2 / (1 + Real.exp p.2))

private noncomputable def slalomUpperSmooth (r : ℝ) (p : ℝ × ℝ) : ℝ :=
  r * p.1 + slalomH2 p.1 - slalomPeriodicWave (p.1 - 1) * (1 - 2 / (1 + Real.exp p.2))

private lemma slalomLowerSmooth_contDiff_three (r : ℝ) :
    ContDiff ℝ 3 (slalomLowerSmooth r) := by
  unfold slalomLowerSmooth
  have h1 : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ r * p.1) := contDiff_const.mul contDiff_fst
  have h2 : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ slalomH2 p.1) :=
    slalomH2_contDiff_three.comp contDiff_fst
  have h3 : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ slalomPeriodicWave p.1) :=
    slalomPeriodicWave_contDiff_three.comp contDiff_fst
  have h4 : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ 1 - 2 / (1 + Real.exp p.2)) :=
    contDiff_const.sub (contDiff_three_two_div_one_add_exp.comp contDiff_snd)
  exact (h1.add h2).sub (h3.mul h4)

private lemma slalomUpperSmooth_contDiff_three (r : ℝ) :
    ContDiff ℝ 3 (slalomUpperSmooth r) := by
  unfold slalomUpperSmooth
  have h1 : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ r * p.1) := contDiff_const.mul contDiff_fst
  have h2 : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ slalomH2 p.1) :=
    slalomH2_contDiff_three.comp contDiff_fst
  have h3 : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ slalomPeriodicWave (p.1 - 1)) :=
    slalomPeriodicWave_contDiff_three.comp (contDiff_fst.sub contDiff_const)
  have h4 : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ 1 - 2 / (1 + Real.exp p.2)) :=
    contDiff_const.sub (contDiff_three_two_div_one_add_exp.comp contDiff_snd)
  exact (h1.add h2).sub (h3.mul h4)

private lemma fSlalomCorrected_eq_lower {r x y : ℝ} (hy : y ≤ 0) :
    fSlalomCorrected r x y = slalomLowerSmooth r (x, y) := by
  rw [fSlalomCorrected_def, ite_eq_left_iff.mpr fun h ↦ absurd hy h, slalomStepFun_def,
    slalomH4_eq_bump, slalomLowerSmooth, slalomPeriodicWave]
  have hs := slalomH2_sub_intCast x (2 * ⌊(x + 1) / 2⌋)
  push_cast at hs
  dsimp only
  linarith

private lemma fSlalomCorrected_eq_upper {r x y : ℝ} (hy : 0 ≤ y) :
    fSlalomCorrected r x y = slalomUpperSmooth r (x, y) := by
  rcases eq_or_lt_of_le hy with rfl | hpos
  · rw [fSlalomCorrected_zero_right, slalomUpperSmooth]
    norm_num
  · rw [fSlalomCorrected_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hpos),
      slalomStepFun_def, slalomH4_eq_bump, slalomUpperSmooth, slalomPeriodicWave]
    have hs := slalomH2_sub_intCast x (2 * ⌊x / 2⌋ + 1)
    push_cast at hs
    rw [show x - (2 * (⌊x / 2⌋ : ℝ) + 1) = x - 2 * ⌊x / 2⌋ - 1 by ring] at hs
    dsimp only
    rw [show (x - 1 + 1) / 2 = x / 2 by ring,
      show x - 1 - 2 * (⌊x / 2⌋ : ℝ) = x - 2 * ⌊x / 2⌋ - 1 by ring]
    linarith

/-- The shift-corrected slalom function `fSlalomCorrected r` is jointly continuous on `ℝ × ℝ`. -/
theorem fSlalomCorrected_continuous (r : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ fSlalomCorrected r p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  have hL_cont := (slalomLowerSmooth_contDiff_three r).continuous
  have hU_cont := (slalomUpperSmooth_contDiff_three r).continuous
  rcases lt_trichotomy p.2 0 with hlt | hy0 | hgt
  · have hopen : IsOpen {q : ℝ × ℝ | q.2 < 0} := isOpen_lt continuous_snd continuous_const
    exact hL_cont.continuousAt.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hopen.mem_nhds hlt)
        fun q (hq : q.2 < 0) ↦ by rw [fSlalomCorrected_eq_lower hq.le, Prod.mk.eta])
  · rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hLp : fSlalomCorrected r p.1 p.2 = slalomLowerSmooth r p :=
      fSlalomCorrected_eq_lower hy0.le
    have hUp : fSlalomCorrected r p.1 p.2 = slalomUpperSmooth r p :=
      fSlalomCorrected_eq_upper hy0.ge
    have evL := Metric.tendsto_nhds.mp (hL_cont.continuousAt (x := p)) ε hε
    have evU := Metric.tendsto_nhds.mp (hU_cont.continuousAt (x := p)) ε hε
    filter_upwards [evL, evU] with q hqL hqU
    by_cases hq : q.2 ≤ 0
    · rwa [fSlalomCorrected_eq_lower hq, hLp]
    · rwa [fSlalomCorrected_eq_upper (le_of_not_ge hq), hUp]
  · have hopen : IsOpen {q : ℝ × ℝ | 0 < q.2} := isOpen_lt continuous_const continuous_snd
    exact hU_cont.continuousAt.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hopen.mem_nhds hgt)
        fun q (hq : 0 < q.2) ↦ by rw [fSlalomCorrected_eq_upper hq.le, Prod.mk.eta])

/-- The shift-corrected slalom function `fSlalomCorrected r` is three times continuously
differentiable everywhere outside the line `y = 0`. -/
theorem fSlalomCorrected_contDiffOn_ne_zero (r : ℝ) :
    ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ fSlalomCorrected r p.1 p.2) {p : ℝ × ℝ | p.2 ≠ 0} := by
  intro p (hp : p.2 ≠ 0)
  rcases lt_or_gt_of_ne hp with hlt | hgt
  · have hopen : IsOpen {q : ℝ × ℝ | q.2 < 0} := isOpen_lt continuous_snd continuous_const
    exact (((slalomLowerSmooth_contDiff_three r).contDiffAt).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hopen.mem_nhds hlt)
        fun q (hq : q.2 < 0) ↦ fSlalomCorrected_eq_lower hq.le)).contDiffWithinAt
  · have hopen : IsOpen {q : ℝ × ℝ | 0 < q.2} := isOpen_lt continuous_const continuous_snd
    exact (((slalomUpperSmooth_contDiff_three r).contDiffAt).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hopen.mem_nhds hgt)
        fun q (hq : 0 < q.2) ↦ fSlalomCorrected_eq_upper hq.le)).contDiffWithinAt

/-- Across `y = 0` at `x = 1 / 2`, `y ↦ fSlalomCorrected r (1 / 2) y` has left derivative
`-1 / 4` and right derivative `1 / 4`, witnessing the first-derivative discontinuity along the
line `y = 0`. -/
theorem fSlalomCorrected_not_differentiableAt_zero (r : ℝ) :
    ¬ DifferentiableAt ℝ (fSlalomCorrected r (1 / 2)) 0 := by
  have hh2_half : slalomH2 (1 / 2) = 1 / 2 := by
    have hfl : ⌊(1 / 2 : ℝ) + 1 / 2⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [slalomH2_def, hfl]
    push_cast
    rw [slalomH1_def]; norm_num
  have hh2_neg_half : slalomH2 (-1 / 2) = -1 / 2 := by
    have := slalomH2_sub_intCast (1 / 2) 1
    norm_num at this
    linarith
  have hd_inv : HasDerivAt (fun y : ℝ ↦ (1 + Real.exp y)⁻¹) (-1 / 4) 0 := by
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 + Real.exp y) 1 0 := by
      simpa using HasDerivAt.const_add 1 (Real.hasDerivAt_exp 0)
    convert h1.inv (by norm_num : (1 : ℝ) + Real.exp 0 ≠ 0) using 1
    norm_num
  have hL_eq : EqOn (fSlalomCorrected r (1 / 2))
      (fun y ↦ r / 2 + (1 + Real.exp y)⁻¹) (Iic 0) := by
    intro y (hy : y ≤ 0)
    have hfl : ⌊((1 / 2 : ℝ) + 1) / 2⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [fSlalomCorrected_def, ite_eq_left_iff.mpr fun h ↦ absurd hy h, hfl]
    push_cast
    rw [show (1 / 2 : ℝ) - 2 * 0 = 1 / 2 by ring, slalomStepFun_def, hh2_half,
      slalomH4_middle ⟨by norm_num, le_rfl⟩]
    ring
  have hR_eq : EqOn (fSlalomCorrected r (1 / 2))
      (fun y ↦ r / 2 + 1 - (1 + Real.exp y)⁻¹) (Ici 0) := by
    intro y (hy : 0 ≤ y)
    rcases eq_or_lt_of_le hy with rfl | hpos
    · rw [fSlalomCorrected_zero_right, hh2_half]; norm_num; ring
    · have hfl : ⌊(1 / 2 : ℝ) / 2⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
      rw [fSlalomCorrected_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hpos), hfl]
      push_cast
      rw [show (1 / 2 : ℝ) - 2 * 0 - 1 = -1 / 2 by ring, slalomStepFun_def, hh2_neg_half,
        slalomH4_middle ⟨le_rfl, by norm_num⟩]
      ring
  have hdL : HasDerivWithinAt (fSlalomCorrected r (1 / 2)) (-1 / 4) (Iic 0) 0 := by
    have hd : HasDerivAt (fun y : ℝ ↦ r / 2 + (1 + Real.exp y)⁻¹) (-1 / 4) 0 := by
      simpa using hd_inv.const_add (r / 2)
    exact hasDerivWithinAt_Iic_of_eqOn_Icc (b := -1) (by norm_num)
      (fun y hy ↦ hL_eq hy.2) hd
  have hdR : HasDerivWithinAt (fSlalomCorrected r (1 / 2)) (1 / 4) (Ici 0) 0 := by
    have hd : HasDerivAt (fun y : ℝ ↦ r / 2 + 1 - (1 + Real.exp y)⁻¹) (1 / 4) 0 := by
      convert (hasDerivAt_const 0 (r / 2 + 1)).sub hd_inv using 1
      norm_num
    exact hasDerivWithinAt_Ici_of_eqOn_Icc (c := 1) (by norm_num)
      (fun y hy ↦ hR_eq hy.1) hd
  intro hdiff
  have h1 := (uniqueDiffOn_Iic (0 : ℝ) 0 le_rfl).eq_deriv (Iic 0) hdL
    hdiff.hasDerivAt.hasDerivWithinAt
  have h2 := (uniqueDiffOn_Ici (0 : ℝ) 0 le_rfl).eq_deriv (Ici 0) hdR
    hdiff.hasDerivAt.hasDerivWithinAt
  linarith

end SlalomAndHairpin2D

end Papers.arxiv_2501_00404
