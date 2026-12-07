module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Linde, "An improved bound for the
   ground state of a Schrödinger operator on a loop", arXiv:2504.20229 (v2),
   https://arxiv.org/abs/2504.20229. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20229.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Analytical Lower Bound for the Variational Infimum (Section 2 & Section 5)

This module formalizes the crude $B_1$-only bound from Section 2 and the analytical proof of
Theorem 2.2 ($\lambda_\Gamma > 0.81$) from Section 5 of Helmut Linde's paper *An improved bound
for the ground state energy of a Schrödinger operator on a loop* (`arXiv:2504.20229v2`).

## Main results

1. **Monotonicity and boundary values** (`main.tex:641-647`):
   * `G_pos`, `strictMonoOn_G`, `G_pi_div_two`, `G_lt_half`
   * `B1_anti_left`, `B1_anti_right`, `B1_strictAnti_right`, `B2_strictMono_left`
2. **Crude `B1`-only bound** (`main.tex:111-115`):
   * `B1_gt_crude`, `crude_lower_bound` showing `(3 + 2 * √2) / 8 ≤ mainLowerBound`
3. **Level set $\mathcal{L}$, $\Delta_{\min}$, and restriction $B_{2,\mathcal{L}}$**
   (`main.tex:648-727`):
   * `deltaMin`, `G_deltaMin`, `inv_18G_le_one_iff`, `levelSetL`, `mem_levelSetL_iff`,
     `reduction_to_levelSetL`, `B2_on_L`
4. **Step-by-step linearizations** (`main.tex:729-791`):
   * `F`, `concaveOn_F`, `F_le_tangent`
   * `convexOn_tan`, `tan_quarter_le`, `k`, `inv_G_ge_sq`
   * `H`, `linear_sub_H`, `H_le_linear`, `B2_on_L_ge_H`, `B2_on_L_ge_linear`
5. **Depressed cubic, Cardano root, and rigorous lower bound `> 0.81`** (`main.tex:792-844`):
   * `fTilde`, `cubicP`, `cubicQ`, `cubicPoly`, `hasDerivAt_fTilde`
   * `cardanoD0`, `cubicPoly_cardanoD0`, `cardanoD0_mem_Ioo`, `fTilde_cardanoD0_le`,
     `fTilde_cardanoD0_gt_081`
   * `max_B1_B2_gt_081`, `mainLowerBound_ge_081`, `mainLowerBound_gt_081`,
     `theorem_main_result2_of_main_result`

## Source correspondence

* `main.tex` (`arXiv:2504.20229v2`):
  * Section 2 (`main.tex:110-122`): crude bound and Theorem 2.2 (`theorem:main_result2`).
  * Section 5 (`main.tex:631-844`): level-set characterization, linearizations
    (`eq:estimate_F_tangent`, `eq:estimate_G_tangent`, `eq:B2_on_L2`, `eq:estimate_D_tangent`,
    `eq:B2_on_L3`), depressed cubic (`eq:third_deg_polynomial`), and Cardano minimum.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2504_20229

open Real Set

/-! ### 1. Elementary Trigonometric Values and Monotonicity -/

private theorem sqrt_two_bounds : (14142 : ℝ) / 10000 < √2 ∧ √2 < 14143 / 10000 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

private theorem sqrt_three_bounds : (17320 : ℝ) / 10000 < √3 ∧ √3 < 17321 / 10000 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

/-- Exact value $\tan(\pi / 8) = \sqrt{2} - 1$. -/
theorem tan_pi_div_eight : Real.tan (Real.pi / 8) = √2 - 1 := by
  set t := Real.tan (Real.pi / 8)
  have hpi : 0 < Real.pi := Real.pi_pos
  have ht_pos : 0 < t := Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have ht_lt : t < 1 := by
    rw [← Real.tan_pi_div_four]
    exact Real.strictMonoOn_tan ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have h1 : 1 - t ^ 2 ≠ 0 := by nlinarith
  have hdouble : Real.tan (Real.pi / 4) = 2 * t / (1 - t ^ 2) := by
    have h2 : Real.pi / 4 = 2 * (Real.pi / 8) := by ring
    rw [h2, Real.tan_two_mul]
  rw [Real.tan_pi_div_four] at hdouble
  have hsq : (t + 1) ^ 2 = 2 := by
    have := (eq_div_iff h1).mp hdouble
    linarith
  have hsqrt : t + 1 = √2 := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ t + 1), hsq]
  linarith

/-- Exact value $\tan(\pi / 12) = 2 - \sqrt{3}$. -/
theorem tan_pi_div_twelve : Real.tan (Real.pi / 12) = 2 - √3 := by
  have heq : Real.pi / 12 = Real.pi / 3 - Real.pi / 4 := by ring
  rw [heq, Real.tan_eq_sin_div_cos, Real.sin_sub, Real.cos_sub,
    Real.sin_pi_div_three, Real.cos_pi_div_three, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have h3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hden : 1 / 2 * (√2 / 2) + √3 / 2 * (√2 / 2) ≠ 0 := by positivity
  rw [div_eq_iff hden]
  ring_nf
  rw [h3]
  ring

/-- Positivity $G(\Delta) > 0$ for $\Delta \in (0, \pi / 2)$. -/
theorem G_pos {Δ : ℝ} (hΔ : Δ ∈ Ioo 0 (Real.pi / 2)) : 0 < G Δ := by
  rw [G_eq_inv_sq]
  have htan : 0 < Real.tan (Δ / 4) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [hΔ.1]) (by linarith [hΔ.2, Real.pi_pos])
  positivity

private theorem strictMonoOn_G_Ioc : StrictMonoOn G (Ioc 0 (Real.pi / 2)) := by
  intro x hx y hy hxy
  rw [G_eq_inv_sq, G_eq_inv_sq]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hx_tan : 0 < Real.tan (x / 4) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [hx.1]) (by linarith [hx.2])
  have htan_lt : Real.tan (x / 4) < Real.tan (y / 4) :=
    Real.strictMonoOn_tan ⟨by linarith [hx.1], by linarith [hx.2]⟩
      ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by linarith)
  have hinv : (Real.tan (y / 4))⁻¹ < (Real.tan (x / 4))⁻¹ := inv_strictAnti₀ hx_tan htan_lt
  have hpos_y : 0 < 1 + (Real.tan (y / 4))⁻¹ := by
    have : 0 < Real.tan (y / 4) := hx_tan.trans htan_lt
    positivity
  exact inv_strictAnti₀ (by positivity) (by nlinarith : (1 + (Real.tan (y / 4))⁻¹) ^ 2 < _)

/-- $G(\Delta)$ is strictly increasing on $(0, \pi / 2)$. -/
theorem strictMonoOn_G : StrictMonoOn G (Ioo 0 (Real.pi / 2)) :=
  strictMonoOn_G_Ioc.mono Ioo_subset_Ioc_self

/-- Exact right-endpoint value $G(\pi / 2) = \frac{3}{2} - \sqrt{2}$. -/
theorem G_pi_div_two : G (Real.pi / 2) = 3 / 2 - √2 := by
  rw [G_eq_inv_sq]
  have h8 : Real.pi / 2 / 4 = Real.pi / 8 := by ring
  rw [h8, tan_pi_div_eight]
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hinv : (√2 - 1)⁻¹ = √2 + 1 := by
    rw [inv_eq_iff_eq_inv, inv_eq_one_div, eq_div_iff (by positivity)]
    nlinarith
  rw [hinv, inv_eq_one_div, div_eq_iff (by positivity)]
  nlinarith

/-- Strict upper bound $G(\Delta) < \frac{3}{2} - \sqrt{2}$ on $(0, \pi / 2)$. -/
theorem G_lt_pi_div_two {Δ : ℝ} (hΔ : Δ ∈ Ioo 0 (Real.pi / 2)) : G Δ < 3 / 2 - √2 := by
  rw [← G_pi_div_two]
  exact strictMonoOn_G_Ioc ⟨hΔ.1, hΔ.2.le⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ hΔ.2

/-- Upper bound $G(\Delta) < \frac{1}{2}$ on $(0, \pi / 2)$. -/
theorem G_lt_half {Δ : ℝ} (hΔ : Δ ∈ Ioo 0 (Real.pi / 2)) : G Δ < 1 / 2 := by
  linarith [G_lt_pi_div_two hΔ, sqrt_two_bounds.1]

private theorem B1_strictAntiOn_Ici {Δ : ℝ} (hΔ : Δ ∈ Ioo 0 (Real.pi / 2)) :
    StrictAntiOn (fun νt ↦ B1 νt Δ) (Ici 0) := by
  intro x hx y hy hxy
  dsimp only
  rw [B1_eq_inv_sq, B1_eq_inv_sq]
  have hG : 0 < G Δ := G_pos hΔ
  have hx1 : 0 < 1 + 2 * x * G Δ := by nlinarith [mem_Ici.mp hx]
  have hlt : 1 + 2 * x * G Δ < 1 + 2 * y * G Δ := by nlinarith
  exact inv_strictAnti₀ (by positivity) (by nlinarith)

/-- $B_1(\tilde\nu, \Delta)$ is strictly decreasing in $\tilde\nu \in [0, 1]$ for
$\Delta \in (0, \pi / 2)$. -/
theorem B1_anti_left {Δ : ℝ} (hΔ : Δ ∈ Ioo 0 (Real.pi / 2)) :
    StrictAntiOn (fun νt ↦ B1 νt Δ) (Icc 0 1) :=
  (B1_strictAntiOn_Ici hΔ).mono Icc_subset_Ici_self

/-- $B_1(\tilde\nu, \Delta)$ is strictly decreasing in $\Delta \in (0, \pi / 2]$ whenever
$\tilde\nu > 0$. -/
theorem B1_strictAnti_right {νt : ℝ} (hν : 0 < νt) :
    StrictAntiOn (fun Δ ↦ B1 νt Δ) (Ioc 0 (Real.pi / 2)) := by
  intro x hx y hy hxy
  dsimp only
  rw [B1_eq_inv_sq, B1_eq_inv_sq]
  have hGx : 0 < G x := G_pos ⟨hx.1, hxy.trans_le hy.2⟩
  have hGlt : G x < G y := strictMonoOn_G_Ioc hx hy hxy
  have hx1 : 0 < 1 + 2 * νt * G x := by nlinarith
  have hlt : 1 + 2 * νt * G x < 1 + 2 * νt * G y := by nlinarith
  exact inv_strictAnti₀ (by positivity) (by nlinarith)

/-- $B_1(\tilde\nu, \Delta)$ is non-increasing in $\Delta \in (0, \pi / 2)$ for
$\tilde\nu \in [0, 1]$ (and constant equal to $1$ at $\tilde\nu = 0$). -/
theorem B1_anti_right {νt : ℝ} (hν : νt ∈ Icc 0 1) :
    AntitoneOn (fun Δ ↦ B1 νt Δ) (Ioo 0 (Real.pi / 2)) := by
  rcases eq_or_lt_of_le hν.1 with rfl | hpos
  · intro x _ y _ _
    simp [B1_eq_inv_sq]
  · exact ((B1_strictAnti_right hpos).mono Ioo_subset_Ioc_self).antitoneOn

/-- Secant factor $F(\Delta) = 2 - \sec^2(\Delta / 2)$. -/
noncomputable def F (Δ : ℝ) : ℝ :=
  2 - (Real.cos (Δ / 2))⁻¹ ^ 2

theorem F_def (Δ : ℝ) : F Δ = 2 - (Real.cos (Δ / 2))⁻¹ ^ 2 := by rfl

private theorem cos_half_pos {Δ : ℝ} (hΔ : Δ ∈ Ioo 0 (Real.pi / 2)) : 0 < Real.cos (Δ / 2) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hΔ.1, Real.pi_pos], by linarith [hΔ.2, Real.pi_pos]⟩

/-- Trigonometric identity $F(\Delta) = \frac{\cos \Delta}{\cos^2(\Delta / 2)}$ on
$(0, \pi / 2)$. -/
theorem F_eq_cos_div {Δ : ℝ} (hΔ : Δ ∈ Ioo 0 (Real.pi / 2)) :
    F Δ = Real.cos Δ / Real.cos (Δ / 2) ^ 2 := by
  rw [F_def]
  have hcos_pos : 0 < Real.cos (Δ / 2) := cos_half_pos hΔ
  have hdouble : Real.cos Δ = 2 * Real.cos (Δ / 2) ^ 2 - 1 := by
    have h2 : Δ = 2 * (Δ / 2) := by ring
    conv_lhs => rw [h2, Real.cos_two_mul]
  field_simp [hcos_pos.ne']
  linarith

/-- Positivity $F(\Delta) > 0$ on $(0, \pi / 2)$. -/
theorem F_pos {Δ : ℝ} (hΔ : Δ ∈ Ioo 0 (Real.pi / 2)) : 0 < F Δ := by
  rw [F_eq_cos_div hΔ]
  have hcos : 0 < Real.cos Δ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hΔ.1, Real.pi_pos], hΔ.2⟩
  have hcos2 : 0 < Real.cos (Δ / 2) := cos_half_pos hΔ
  positivity

private theorem F_lt_one {Δ : ℝ} (hΔ : Δ ∈ Ioo 0 (Real.pi / 2)) : F Δ < 1 := by
  rw [F_def]
  have hcos_pos : 0 < Real.cos (Δ / 2) := cos_half_pos hΔ
  have hcos_lt : Real.cos (Δ / 2) < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, by linarith [Real.pi_pos]⟩
      ⟨by linarith [hΔ.1], by linarith [hΔ.2, Real.pi_pos]⟩ (by linarith [hΔ.1])
  have hinv : 1 < (Real.cos (Δ / 2))⁻¹ := (one_lt_inv₀ hcos_pos).mpr hcos_lt
  nlinarith

/-- $B_2(\tilde\nu, \Delta)$ is strictly increasing in $\tilde\nu \in [0, 1]$ for
$\Delta \in (0, \pi / 2)$. -/
theorem B2_strictMono_left {Δ : ℝ} (hΔ : Δ ∈ Ioo 0 (Real.pi / 2)) :
    StrictMonoOn (fun νt ↦ B2 νt Δ) (Icc 0 1) := by
  intro x hx y hy hxy
  dsimp only
  rw [B2_eq_inv_sq, B2_eq_inv_sq, ← F_def Δ]
  have hF : 0 < F Δ := F_pos hΔ
  have hG0 : 0 < G Δ := G_pos hΔ
  have hGhalf : G Δ < 1 / 2 := G_lt_half hΔ
  have huy_pos : 0 < 2 + 2 * y * G Δ - y := by nlinarith [hy.1, hy.2]
  have hu_lt : 2 + 2 * y * G Δ - y < 2 + 2 * x * G Δ - x := by nlinarith
  have hinv : ((2 + 2 * x * G Δ - x) ^ 2)⁻¹ < ((2 + 2 * y * G Δ - y) ^ 2)⁻¹ :=
    inv_strictAnti₀ (by positivity) (by nlinarith : (2 + 2 * y * G Δ - y) ^ 2 < _)
  nlinarith

/-! ### 2. Crude `B1`-Only Bound (Section 2, `main.tex:111-115`) -/

/-- Exact value $B_1(1, \pi / 2) = \frac{3 + 2\sqrt{2}}{8}$. -/
theorem B1_one_pi_div_two : B1 1 (Real.pi / 2) = (3 + 2 * √2) / 8 := by
  rw [B1_eq_inv_sq, G_pi_div_two]
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : (1 + 2 * 1 * (3 / 2 - √2)) ^ 2 ≠ 0 := by
    have := sqrt_two_bounds.2
    have : 0 < 1 + 2 * 1 * (3 / 2 - √2) := by linarith
    positivity
  rw [inv_eq_one_div, div_eq_iff hpos]
  nlinarith

/-- Pointwise crude lower bound $\frac{3 + 2\sqrt{2}}{8} < B_1(\tilde\nu, \Delta)$ on
$[0, 1] \times (0, \pi / 2)$. -/
theorem B1_gt_crude {νt Δ : ℝ} (hν : νt ∈ Icc 0 1) (hΔ : Δ ∈ Ioo 0 (Real.pi / 2)) :
    (3 + 2 * √2) / 8 < B1 νt Δ := by
  calc
    (3 + 2 * √2) / 8 = B1 1 (Real.pi / 2) := B1_one_pi_div_two.symm
    _ < B1 1 Δ :=
      B1_strictAnti_right zero_lt_one ⟨hΔ.1, hΔ.2.le⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ hΔ.2
    _ ≤ B1 νt Δ :=
      (B1_anti_left hΔ).antitoneOn hν ⟨by norm_num, le_rfl⟩ hν.2

private theorem boundDomain_nonempty : boundDomain.Nonempty := by
  refine ⟨(0, Real.pi / 4), ?_⟩
  rw [mem_boundDomain]
  exact ⟨⟨le_rfl, by norm_num⟩, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩

/-- Crude $B_1$-only lower bound $\frac{3 + 2\sqrt{2}}{8} \le \inf \max(B_1, B_2)$. -/
theorem crude_lower_bound : (3 + 2 * √2) / 8 ≤ mainLowerBound := by
  rw [mainLowerBound_def]
  refine le_csInf (boundDomain_nonempty.image _) ?_
  rintro _ ⟨⟨νt, Δ⟩, hp, rfl⟩
  rw [mem_boundDomain] at hp
  exact le_trans (B1_gt_crude hp.1 hp.2).le (le_max_left _ _)

/-! ### 3. Level Set `L`, `deltaMin`, and Restriction `B2_on_L` (`main.tex:648-727`) -/

/-- Minimum angle $\Delta_{\min} = 4 \arctan\!\left(\frac{1}{3\sqrt{2} - 1}\right)$ where the
level curve $\mathcal{L} = \{B_1 = 0.81\}$ meets $\tilde\nu = 1$. -/
noncomputable def deltaMin : ℝ :=
  4 * Real.arctan (1 / (3 * √2 - 1))

theorem deltaMin_def : deltaMin = 4 * Real.arctan (1 / (3 * √2 - 1)) := by rfl

/-- Strict lower bound $\frac{\pi}{3} < \Delta_{\min}$. -/
theorem pi_div_three_lt_deltaMin : Real.pi / 3 < deltaMin := by
  rw [deltaMin_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : Real.tan (Real.pi / 12) < 1 / (3 * √2 - 1) := by
    rw [tan_pi_div_twelve]
    have hden : 0 < 3 * √2 - 1 := by linarith [sqrt_two_bounds.1]
    rw [lt_div_iff₀ hden]
    nlinarith [sqrt_two_bounds.2, sqrt_three_bounds.1]
  have h2 : Real.pi / 12 < Real.arctan (1 / (3 * √2 - 1)) := by
    rw [← Real.arctan_tan (x := Real.pi / 12) (by linarith) (by linarith)]
    exact Real.arctan_strictMono h1
  linarith

/-- Upper bound $\Delta_{\min} < \frac{\pi}{2}$. -/
theorem deltaMin_lt_pi_div_two : deltaMin < Real.pi / 2 := by
  rw [deltaMin_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : 1 / (3 * √2 - 1) < Real.tan (Real.pi / 8) := by
    rw [tan_pi_div_eight]
    have hden : 0 < 3 * √2 - 1 := by linarith [sqrt_two_bounds.1]
    rw [div_lt_iff₀ hden]
    have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [sqrt_two_bounds.2]
  have h2 : Real.arctan (1 / (3 * √2 - 1)) < Real.pi / 8 := by
    rw [← Real.arctan_tan (x := Real.pi / 8) (by linarith) (by linarith)]
    exact Real.arctan_strictMono h1
  linarith

/-- $\Delta_{\min} \in (0, \pi / 2)$. -/
theorem deltaMin_mem_Ioo : deltaMin ∈ Ioo 0 (Real.pi / 2) :=
  ⟨by linarith [pi_div_three_lt_deltaMin, Real.pi_pos], deltaMin_lt_pi_div_two⟩

/-- Exact value $G(\Delta_{\min}) = \frac{1}{18}$. -/
theorem G_deltaMin : G deltaMin = 1 / 18 := by
  rw [G_eq_inv_sq, deltaMin_def]
  have h4 : 4 * Real.arctan (1 / (3 * √2 - 1)) / 4 = Real.arctan (1 / (3 * √2 - 1)) := by ring
  rw [h4, Real.tan_arctan, one_div, inv_inv]
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have heq : (1 + (3 * √2 - 1)) ^ 2 = 18 := by nlinarith
  rw [heq, one_div]

/-- Admissibility equivalence $(18 G(\Delta))^{-1} \le 1 \iff \Delta_{\min} \le \Delta$ for
$\Delta \in (0, \pi / 2)$. -/
theorem inv_18G_le_one_iff {Δ : ℝ} (hΔ : Δ ∈ Ioo 0 (Real.pi / 2)) :
    1 / (18 * G Δ) ≤ 1 ↔ deltaMin ≤ Δ := by
  have hG : 0 < G Δ := G_pos hΔ
  rw [div_le_one (by positivity)]
  have hiff : 1 ≤ 18 * G Δ ↔ G deltaMin ≤ G Δ := by
    rw [G_deltaMin]
    constructor <;> intro h <;> linarith
  rw [hiff, strictMonoOn_G.le_iff_le deltaMin_mem_Ioo hΔ]

/-- Value of $B_1$ along the curve $\tilde\nu = (18 G(\Delta))^{-1}$. -/
theorem B1_on_L {Δ : ℝ} (hΔ : Δ ∈ Ioo 0 (Real.pi / 2)) :
    B1 (1 / (18 * G Δ)) Δ = 81 / 100 := by
  rw [B1_eq_inv_sq]
  have hG : G Δ ≠ 0 := (G_pos hΔ).ne'
  have hsimp : 1 + 2 * (1 / (18 * G Δ)) * G Δ = 10 / 9 := by
    field_simp [hG]
    ring
  rw [hsimp]
  norm_num

/-- Level set $\mathcal{L} = \{(\tilde\nu, \Delta) \in [0, 1] \times (0, \pi / 2) \mid
B_1(\tilde\nu, \Delta) = 0.81\}$. -/
noncomputable def levelSetL : Set (ℝ × ℝ) :=
  {p ∈ boundDomain | B1 p.1 p.2 = 81 / 100}

theorem levelSetL_def : levelSetL = {p ∈ boundDomain | B1 p.1 p.2 = 81 / 100} := by rfl

/-- Explicit graph characterization of the level set $\mathcal{L}$. -/
theorem mem_levelSetL_iff {p : ℝ × ℝ} :
    p ∈ levelSetL ↔ p.1 = 1 / (18 * G p.2) ∧ p.2 ∈ Ico deltaMin (Real.pi / 2) := by
  rw [levelSetL_def, mem_ofPred_eq, mem_boundDomain]
  constructor
  · rintro ⟨⟨⟨hν0, hν1⟩, hΔ⟩, hB1⟩
    have hG : 0 < G p.2 := G_pos hΔ
    rw [B1_eq_inv_sq] at hB1
    have hpos : 0 < 1 + 2 * p.1 * G p.2 := by nlinarith
    have hsq : (1 + 2 * p.1 * G p.2) ^ 2 = (10 / 9) ^ 2 := by
      have hinv : ((1 + 2 * p.1 * G p.2) ^ 2)⁻¹ = ((10 / 9) ^ 2)⁻¹ := by
        rw [hB1]; norm_num
      exact inv_injective hinv
    have hlin : 1 + 2 * p.1 * G p.2 = 10 / 9 := by nlinarith
    have hp1 : p.1 = 1 / (18 * G p.2) := by
      field_simp [hG.ne']
      linarith
    refine ⟨hp1, ?_, hΔ.2⟩
    exact (inv_18G_le_one_iff hΔ).mp (hp1 ▸ hν1)
  · rintro ⟨hp1, hΔmin, hΔhi⟩
    have hΔ : p.2 ∈ Ioo 0 (Real.pi / 2) := ⟨deltaMin_mem_Ioo.1.trans_le hΔmin, hΔhi⟩
    have hG : 0 < G p.2 := G_pos hΔ
    refine ⟨⟨⟨hp1 ▸ by positivity, hp1 ▸ (inv_18G_le_one_iff hΔ).mpr hΔmin⟩, hΔ⟩, ?_⟩
    rw [hp1]
    exact B1_on_L hΔ

/-- Monotonicity reduction to $\mathcal{L}$: every point in $[0, 1] \times (0, \pi / 2)$ either
satisfies $B_1 > 0.81$, or satisfies $\Delta \ge \Delta_{\min}$ and
$B_2((18 G(\Delta))^{-1}, \Delta) \le B_2(\tilde\nu, \Delta)$. -/
theorem reduction_to_levelSetL {νt Δ : ℝ} (hν : νt ∈ Icc 0 1) (hΔ : Δ ∈ Ioo 0 (Real.pi / 2)) :
    (81 : ℝ) / 100 < B1 νt Δ ∨ (deltaMin ≤ Δ ∧ B2 (1 / (18 * G Δ)) Δ ≤ B2 νt Δ) := by
  have hG : 0 < G Δ := G_pos hΔ
  have hνL_pos : 0 ≤ 1 / (18 * G Δ) := by positivity
  by_cases hlt : νt < 1 / (18 * G Δ)
  · left
    rw [← B1_on_L hΔ]
    exact B1_strictAntiOn_Ici hΔ hν.1 hνL_pos hlt
  · right
    have hge : 1 / (18 * G Δ) ≤ νt := not_lt.mp hlt
    have hle1 : 1 / (18 * G Δ) ≤ 1 := hge.trans hν.2
    refine ⟨(inv_18G_le_one_iff hΔ).mp hle1, ?_⟩
    exact (B2_strictMono_left hΔ).monotoneOn ⟨hνL_pos, hle1⟩ hν hge

/-- Explicit formula for $B_2$ restricted to the level curve $\mathcal{L}$. -/
theorem B2_on_L {Δ : ℝ} (hΔ : Δ ∈ Ioo 0 (Real.pi / 2)) :
    B2 (1 / (18 * G Δ)) Δ =
      1 - (2 - (Real.cos (Δ / 2))⁻¹ ^ 2) * (1 - (19 / 9 - (18 * G Δ)⁻¹) ^ (-2 : ℤ)) := by
  rw [B2_def]
  have hG : G Δ ≠ 0 := (G_pos hΔ).ne'
  have hinner : 2 + 2 * (1 / (18 * G Δ)) * G Δ - 1 / (18 * G Δ) = 19 / 9 - (18 * G Δ)⁻¹ := by
    field_simp [hG]
    ring
  rw [hinner]

/-! ### 4. Step-by-Step Linearizations (`main.tex:729-791`) -/

/-- Derivative $F'(\Delta) = -\sec^2(\Delta / 2) \tan(\Delta / 2)$ on $(0, \pi / 2)$. -/
theorem hasDerivAt_F {Δ : ℝ} (hΔ : Δ ∈ Ioo 0 (Real.pi / 2)) :
    HasDerivAt F (-((Real.cos (Δ / 2))⁻¹ ^ 2 * Real.tan (Δ / 2))) Δ := by
  have hcos : Real.cos (Δ / 2) ≠ 0 := (cos_half_pos hΔ).ne'
  have h1 : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) Δ := (hasDerivAt_id Δ).div_const 2
  have h2 := h1.cos
  have h3 := h2.inv hcos
  have h4 := (h3.pow 2).const_sub (2 : ℝ)
  have hfun : F = fun x : ℝ ↦ 2 - (Real.cos (x / 2))⁻¹ ^ 2 := funext fun x ↦ F_def x
  rw [hfun]
  refine h4.congr_deriv ?_
  rw [Real.tan_eq_sin_div_cos]
  simp only [Pi.inv_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp [hcos]

private theorem strictAntiOn_deriv_F : StrictAntiOn (deriv F) (Ioo 0 (Real.pi / 2)) := by
  intro x hx y hy hxy
  rw [(hasDerivAt_F hx).deriv, (hasDerivAt_F hy).deriv]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos_y : 0 < Real.cos (y / 2) := cos_half_pos hy
  have hcos_lt : Real.cos (y / 2) < Real.cos (x / 2) :=
    Real.strictAntiOn_cos ⟨by linarith [hx.1], by linarith [hx.2]⟩
      ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by linarith)
  have hcos_x : 0 < Real.cos (x / 2) := hcos_y.trans hcos_lt
  have hinv_lt : (Real.cos (x / 2))⁻¹ < (Real.cos (y / 2))⁻¹ := inv_strictAnti₀ hcos_y hcos_lt
  have hsec_lt : (Real.cos (x / 2))⁻¹ ^ 2 < (Real.cos (y / 2))⁻¹ ^ 2 := by
    have : 0 < (Real.cos (x / 2))⁻¹ := inv_pos.mpr hcos_x
    nlinarith
  have htan_x : 0 < Real.tan (x / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [hx.1]) (by linarith [hx.2])
  have htan_lt : Real.tan (x / 2) < Real.tan (y / 2) :=
    Real.strictMonoOn_tan ⟨by linarith [hx.1], by linarith [hx.2]⟩
      ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by linarith)
  have hsec_pos : 0 < (Real.cos (x / 2))⁻¹ ^ 2 := by positivity
  nlinarith

/-- Concavity of $F(\Delta) = 2 - \sec^2(\Delta / 2)$ on $(0, \pi / 2)$. -/
theorem concaveOn_F : ConcaveOn ℝ (Ioo 0 (Real.pi / 2)) F := by
  have hcont : ContinuousOn F (Ioo 0 (Real.pi / 2)) :=
    fun x hx ↦ (hasDerivAt_F hx).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn (deriv F) (interior (Ioo 0 (Real.pi / 2))) := by
    rw [interior_Ioo]
    exact strictAntiOn_deriv_F
  exact (hanti.strictConcaveOn_of_deriv (convex_Ioo _ _) hcont).concaveOn

private theorem F_pi_div_three : F (Real.pi / 3) = 2 / 3 := by
  rw [F_def]
  have h6 : Real.pi / 3 / 2 = Real.pi / 6 := by ring
  rw [h6, Real.cos_pi_div_six]
  have h3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : √3 ≠ 0 := by positivity
  field_simp [hne]
  linarith

private theorem deriv_F_pi_div_three : deriv F (Real.pi / 3) = -(4 * √3 / 9) := by
  have hmem : Real.pi / 3 ∈ Ioo 0 (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [(hasDerivAt_F hmem).deriv]
  have h6 : Real.pi / 3 / 2 = Real.pi / 6 := by ring
  rw [h6, Real.cos_pi_div_six, Real.tan_pi_div_six]
  have h3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : √3 ≠ 0 := by positivity
  field_simp [hne]
  nlinarith

/-- Tangent upper bound on $F(\Delta)$ at $\Delta = \pi / 3$ on $(0, \pi / 2)$. -/
theorem F_le_tangent {Δ : ℝ} (hΔ : Δ ∈ Ioo 0 (Real.pi / 2)) :
    2 - (Real.cos (Δ / 2))⁻¹ ^ 2 ≤ -(4 * √3 / 9) * (Δ - Real.pi / 3) + 2 / 3 := by
  rw [← F_def Δ]
  set g : ℝ → ℝ := fun x ↦ -(4 * √3 / 9) * (x - Real.pi / 3) + 2 / 3 - F x
  have hpi3 : Real.pi / 3 ∈ Ioo 0 (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hg_pi3 : g (Real.pi / 3) = 0 := by
    simp only [g, sub_self, mul_zero, zero_add, F_pi_div_three]
  have hdg : ∀ x ∈ Ioo 0 (Real.pi / 2), HasDerivAt g (deriv F (Real.pi / 3) - deriv F x) x := by
    intro x hx
    have hlin : HasDerivAt (fun t : ℝ ↦ -(4 * √3 / 9) * (t - Real.pi / 3) + 2 / 3)
        (-(4 * √3 / 9)) x := by
      simpa using (((hasDerivAt_id x).sub_const (Real.pi / 3)).const_mul (-(4 * √3 / 9))).add_const
        (2 / 3)
    rw [deriv_F_pi_div_three, (hasDerivAt_F hx).deriv]
    exact hlin.sub (hasDerivAt_F hx)
  suffices h0 : 0 ≤ g Δ by
    simp only [g] at h0
    linarith
  rcases le_total Δ (Real.pi / 3) with hle | hle
  · have hsub : Icc Δ (Real.pi / 3) ⊆ Ioo 0 (Real.pi / 2) := fun x hx ↦
      ⟨hΔ.1.trans_le hx.1, hx.2.trans_lt hpi3.2⟩
    have hanti : AntitoneOn g (Icc Δ (Real.pi / 3)) :=
      antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun x hx ↦ (hdg x (hsub hx)).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hdg x (hsub (interior_subset hx))).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ by
          have hx' := hsub (interior_subset hx)
          rw [(hdg x hx').deriv, sub_nonpos]
          exact strictAntiOn_deriv_F.antitoneOn hx' hpi3 (interior_subset hx).2)
    rw [← hg_pi3]
    exact hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
  · have hsub : Icc (Real.pi / 3) Δ ⊆ Ioo 0 (Real.pi / 2) := fun x hx ↦
      ⟨hpi3.1.trans_le hx.1, hx.2.trans_lt hΔ.2⟩
    have hmono : MonotoneOn g (Icc (Real.pi / 3) Δ) :=
      monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun x hx ↦ (hdg x (hsub hx)).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hdg x (hsub (interior_subset hx))).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ by
          have hx' := hsub (interior_subset hx)
          rw [(hdg x hx').deriv, sub_nonneg]
          exact strictAntiOn_deriv_F.antitoneOn hpi3 hx' (interior_subset hx).1)
    rw [← hg_pi3]
    exact hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle

/-- Convexity of $\tan$ on $[0, \pi / 8]$. -/
theorem convexOn_tan : ConvexOn ℝ (Icc 0 (Real.pi / 8)) Real.tan := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcont : ContinuousOn Real.tan (Icc 0 (Real.pi / 8)) := fun x hx ↦
    (Real.hasDerivAt_tan
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩).ne').continuousAt
      |>.continuousWithinAt
  have hmono : StrictMonoOn (deriv Real.tan) (interior (Icc 0 (Real.pi / 8))) := by
    rw [interior_Icc]
    intro x hx y hy hxy
    have hcx : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hcy : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [(Real.hasDerivAt_tan hcx.ne').deriv, (Real.hasDerivAt_tan hcy.ne').deriv]
    have hcos_lt : Real.cos y < Real.cos x :=
      Real.strictAntiOn_cos ⟨hx.1.le, by linarith [hx.2]⟩ ⟨hy.1.le, by linarith [hy.2]⟩ hxy
    exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith : Real.cos y ^ 2 < Real.cos x ^ 2)
  exact (hmono.strictConvexOn_of_deriv (convex_Icc _ _) hcont).convexOn

/-- Secant upper bound $\tan(\Delta / 4) \le \frac{2}{\pi}\Delta(\sqrt{2} - 1)$ on
$(0, \pi / 2)$. -/
theorem tan_quarter_le {Δ : ℝ} (hΔ : Δ ∈ Ioo 0 (Real.pi / 2)) :
    Real.tan (Δ / 4) ≤ (2 / Real.pi) * Δ * (√2 - 1) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hΔpos : 0 < Δ := hΔ.1
  set t : ℝ := 2 * Δ / Real.pi
  have ht0 : 0 ≤ t := by positivity
  have ht1 : 0 ≤ 1 - t := by
    have : t < 1 := (div_lt_one hpi).mpr (by linarith [hΔ.2])
    linarith
  have hcomb : (1 - t) • (0 : ℝ) + t • (Real.pi / 8) = Δ / 4 := by
    simp only [smul_eq_mul, mul_zero, zero_add, t]
    field_simp [hpi.ne']
    ring
  have hconv := convexOn_tan.2 ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ ht1 ht0 (by ring)
  rw [hcomb, Real.tan_zero, tan_pi_div_eight] at hconv
  simp only [smul_eq_mul, mul_zero, zero_add, t] at hconv
  calc
    Real.tan (Δ / 4) ≤ 2 * Δ / Real.pi * (√2 - 1) := hconv
    _ = 2 / Real.pi * Δ * (√2 - 1) := by ring

/-- Constant $k = \frac{\pi}{2}(\sqrt{2} + 1)$. -/
noncomputable def k : ℝ :=
  Real.pi / 2 * (√2 + 1)

theorem k_def : k = Real.pi / 2 * (√2 + 1) := by rfl

/-- Positivity $k > 0$. -/
theorem k_pos : 0 < k := by
  rw [k_def]
  have := Real.pi_pos
  have := sqrt_two_bounds.1
  positivity

/-- Lower bound $(1 + k / \Delta)^2 \le G(\Delta)^{-1}$ on $(0, \pi / 2)$. -/
theorem inv_G_ge_sq {Δ : ℝ} (hΔ : Δ ∈ Ioo 0 (Real.pi / 2)) :
    (1 + k / Δ) ^ 2 ≤ (G Δ)⁻¹ := by
  rw [G_eq_inv_sq, inv_inv]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hΔpos : 0 < Δ := hΔ.1
  have htan_pos : 0 < Real.tan (Δ / 4) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith [hΔ.2])
  have htan_le := tan_quarter_le hΔ
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hprod : 2 / Real.pi * Δ * (√2 - 1) * (k / Δ) = 1 := by
    rw [k_def]
    field_simp [hpi.ne', hΔpos.ne']
    nlinarith
  have hinv : k / Δ ≤ (Real.tan (Δ / 4))⁻¹ := by
    have hle := inv_anti₀ htan_pos htan_le
    have heq : (2 / Real.pi * Δ * (√2 - 1))⁻¹ = k / Δ := by
      rw [inv_eq_iff_eq_inv, inv_eq_one_div, eq_div_iff (by have := k_pos; positivity)]
      linarith
    rwa [heq] at hle
  have hk_pos : 0 < k / Δ := div_pos k_pos hΔpos
  nlinarith

/-- Auxiliary concave function
$H(\Delta) = \frac{37}{2} - \frac{k}{\Delta} - \frac{1}{2}(k/\Delta)^2$. -/
noncomputable def H (Δ : ℝ) : ℝ :=
  37 / 2 - k / Δ - 1 / 2 * (k / Δ) ^ 2

theorem H_def (Δ : ℝ) : H Δ = 37 / 2 - k / Δ - 1 / 2 * (k / Δ) ^ 2 := by rfl

/-- Upper bound $\frac{19}{9} - (18 G(\Delta))^{-1} \le H(\Delta) / 9$ on $(0, \pi / 2)$. -/
theorem inner_le_H_div_nine {Δ : ℝ} (hΔ : Δ ∈ Ioo 0 (Real.pi / 2)) :
    19 / 9 - (18 * G Δ)⁻¹ ≤ H Δ / 9 := by
  have hG := inv_G_ge_sq hΔ
  rw [H_def, mul_inv]
  linarith

/-- Exact algebraic factorization of the tangent-line gap for $H(\Delta)$ at $\Delta = k / 3$. -/
theorem linear_sub_H {Δ : ℝ} (hΔ : Δ ≠ 0) :
    (36 / k * Δ - 1) - H Δ = (3 * Δ - k) ^ 2 * (8 * Δ + k) / (2 * k * Δ ^ 2) := by
  rw [H_def]
  have hk : k ≠ 0 := k_pos.ne'
  field_simp [hk, hΔ]
  ring

/-- Linear upper bound $H(\Delta) \le \frac{36}{k}\Delta - 1$ for all $\Delta > 0$. -/
theorem H_le_linear {Δ : ℝ} (hΔ : 0 < Δ) : H Δ ≤ 36 / k * Δ - 1 := by
  have hk : 0 < k := k_pos
  have hnn : 0 ≤ (3 * Δ - k) ^ 2 * (8 * Δ + k) / (2 * k * Δ ^ 2) := by positivity
  linarith [linear_sub_H hΔ.ne']

private theorem inner_gt_one_of_G_ge {Δ : ℝ} (hG : 111 / 2000 ≤ G Δ) :
    1 < 19 / 9 - (18 * G Δ)⁻¹ := by
  have hinv : (18 * G Δ)⁻¹ ≤ (18 * (111 / 2000))⁻¹ := inv_anti₀ (by norm_num) (by linarith)
  linarith [show (18 * (111 / 2000 : ℝ))⁻¹ < 10 / 9 by norm_num]

private theorem B2_on_L_ge_of_upper {Δ M : ℝ} (hΔ : Δ ∈ Ioo 0 (Real.pi / 2))
    (hG : 111 / 2000 ≤ G Δ) (hM : H Δ ≤ M) :
    1 - (-(4 * √3 / 9) * (Δ - Real.pi / 3) + 2 / 3) * (1 - 81 / M ^ 2) ≤
      B2 (1 / (18 * G Δ)) Δ := by
  rw [B2_on_L hΔ, zpow_neg]
  set u := 19 / 9 - (18 * G Δ)⁻¹
  have hu1 : 1 < u := inner_gt_one_of_G_ge hG
  have hu_le : u ≤ H Δ / 9 := inner_le_H_div_nine hΔ
  have huM : u ≤ M / 9 := by linarith
  have hM_pos : 0 < M := by linarith
  have hF_pos : 0 < 2 - (Real.cos (Δ / 2))⁻¹ ^ 2 := F_pos hΔ
  have hF_le : 2 - (Real.cos (Δ / 2))⁻¹ ^ 2 ≤ -(4 * √3 / 9) * (Δ - Real.pi / 3) + 2 / 3 :=
    F_le_tangent hΔ
  have hLF_pos : 0 < -(4 * √3 / 9) * (Δ - Real.pi / 3) + 2 / 3 := hF_pos.trans_le hF_le
  have h1u : 0 ≤ 1 - (u ^ (2 : ℤ))⁻¹ := by
    have : (u ^ 2)⁻¹ < 1 := (inv_lt_one₀ (by positivity)).mpr (by nlinarith)
    norm_cast
    linarith
  have hstep1 :
      (2 - (Real.cos (Δ / 2))⁻¹ ^ 2) * (1 - (u ^ (2 : ℤ))⁻¹) ≤
        (-(4 * √3 / 9) * (Δ - Real.pi / 3) + 2 / 3) * (1 - (u ^ (2 : ℤ))⁻¹) :=
    mul_le_mul_of_nonneg_right hF_le h1u
  have hinv_le : 81 / M ^ 2 ≤ (u ^ (2 : ℤ))⁻¹ := by
    have hinv := inv_anti₀ (by positivity) (by nlinarith : u ^ 2 ≤ (M / 9) ^ 2)
    have heq : ((M / 9) ^ 2)⁻¹ = 81 / M ^ 2 := by
      field_simp [hM_pos.ne']
      ring
    norm_cast
    rwa [heq] at hinv
  nlinarith

/-- First linearized lower bound on $B_{2,\mathcal{L}}(\Delta)$ in terms of $H(\Delta)$. -/
theorem B2_on_L_ge_H {Δ : ℝ} (hΔ : Δ ∈ Ico deltaMin (Real.pi / 2)) :
    1 - (-(4 * √3 / 9) * (Δ - Real.pi / 3) + 2 / 3) * (1 - 81 / H Δ ^ 2) ≤
      B2 (1 / (18 * G Δ)) Δ := by
  have hΔ' : Δ ∈ Ioo 0 (Real.pi / 2) := ⟨deltaMin_mem_Ioo.1.trans_le hΔ.1, hΔ.2⟩
  have hG : 1 / 18 ≤ G Δ := G_deltaMin ▸ strictMonoOn_G.monotoneOn deltaMin_mem_Ioo hΔ' hΔ.1
  exact B2_on_L_ge_of_upper hΔ' (by linarith) le_rfl

/-- Fully linearized lower bound on $B_{2,\mathcal{L}}(\Delta)$ for
$\Delta \in [\Delta_{\min}, \pi / 2)$. -/
theorem B2_on_L_ge_linear {Δ : ℝ} (hΔ : Δ ∈ Ico deltaMin (Real.pi / 2)) :
    1 - (-(4 * √3 / 9) * (Δ - Real.pi / 3) + 2 / 3) * (1 - 81 / (36 / k * Δ - 1) ^ 2) ≤
      B2 (1 / (18 * G Δ)) Δ := by
  have hΔ' : Δ ∈ Ioo 0 (Real.pi / 2) := ⟨deltaMin_mem_Ioo.1.trans_le hΔ.1, hΔ.2⟩
  have hG : 1 / 18 ≤ G Δ := G_deltaMin ▸ strictMonoOn_G.monotoneOn deltaMin_mem_Ioo hΔ' hΔ.1
  exact B2_on_L_ge_of_upper hΔ' (by linarith) (H_le_linear hΔ'.1)

/-! ### 5. Depressed Cubic, Cardano Root `cardanoD0`, and Numerical Bound (`main.tex:792-844`) -/

/-- Transformed lower-bound function $\tilde{f}(D)$ in the variable $D = \frac{36}{k}\Delta - 1$. -/
noncomputable def fTilde (D : ℝ) : ℝ :=
  1 + (√3 * k / 81 * D + √3 * k / 81 - 4 * √3 * Real.pi / 27 - 2 / 3) * (1 - 81 / D ^ 2)

theorem fTilde_def (D : ℝ) :
    fTilde D =
      1 + (√3 * k / 81 * D + √3 * k / 81 - 4 * √3 * Real.pi / 27 - 2 / 3) *
        (1 - 81 / D ^ 2) := by rfl

/-- Exact change-of-variables identity relating the linearized bound in $\Delta$ to
$\tilde{f}(36\Delta / k - 1)$. -/
theorem fTilde_sub_eq (Δ : ℝ) :
    1 - (-(4 * √3 / 9) * (Δ - Real.pi / 3) + 2 / 3) * (1 - 81 / (36 / k * Δ - 1) ^ 2) =
      fTilde (36 / k * Δ - 1) := by
  rw [fTilde_def]
  have hk : k ≠ 0 := k_pos.ne'
  field_simp [hk]
  ring

/-- Linear coefficient $p = 81$ of the depressed cubic `cubicPoly`. -/
def cubicP : ℝ := 81

theorem cubicP_def : cubicP = 81 := by rfl

/-- Constant term $q = 162 - 162 \frac{36}{k}\!\left(\frac{\pi}{3} + \frac{\sqrt{3}}{2}\right)$
of the depressed cubic `cubicPoly`. -/
noncomputable def cubicQ : ℝ :=
  162 - 162 * (36 / k) * (Real.pi / 3 + √3 / 2)

theorem cubicQ_def : cubicQ = 162 - 162 * (36 / k) * (Real.pi / 3 + √3 / 2) := by rfl

/-- Depressed cubic polynomial $D^3 + p D + q$ governing critical points of $\tilde{f}$. -/
noncomputable def cubicPoly (D : ℝ) : ℝ :=
  D ^ 3 + cubicP * D + cubicQ

theorem cubicPoly_def (D : ℝ) : cubicPoly D = D ^ 3 + cubicP * D + cubicQ := by rfl

/-- Derivative formula $\tilde{f}'(D) = \frac{\sqrt{3} k}{81} \frac{D^3 + p D + q}{D^3}$ for
$D \ne 0$. -/
theorem hasDerivAt_fTilde {D : ℝ} (hD : D ≠ 0) :
    HasDerivAt fTilde ((√3 * k / 81) * (D ^ 3 + cubicP * D + cubicQ) / D ^ 3) D := by
  have hk : k ≠ 0 := k_pos.ne'
  have h3sq : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3ne : √3 ≠ 0 := by positivity
  set c1 : ℝ := √3 * k / 81
  set c0 : ℝ := √3 * k / 81 - 4 * √3 * Real.pi / 27 - 2 / 3
  have hlin : HasDerivAt (fun x : ℝ ↦ c1 * x + c0) c1 D := by
    simpa using ((hasDerivAt_id D).const_mul c1).add_const c0
  have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * D) D := by
    simpa using hasDerivAt_pow 2 D
  have hinv : HasDerivAt (fun x : ℝ ↦ (x ^ 2)⁻¹) (-(2 * D) / (D ^ 2) ^ 2) D :=
    hpow.inv (pow_ne_zero 2 hD)
  have hfrac : HasDerivAt (fun x : ℝ ↦ 1 - 81 * (x ^ 2)⁻¹)
      (-(81 * (-(2 * D) / (D ^ 2) ^ 2))) D :=
    (hinv.const_mul 81).const_sub 1
  have hfull := (hlin.mul hfrac).const_add 1
  have hfun : fTilde = fun x : ℝ ↦ 1 + (c1 * x + c0) * (1 - 81 * (x ^ 2)⁻¹) :=
    funext fun x ↦ by rw [fTilde_def, div_eq_mul_inv]; ring
  rw [hfun]
  refine hfull.congr_deriv ?_
  rw [cubicP_def, cubicQ_def]
  simp only [c1, c0]
  field_simp [hD, hk, h3ne]
  ring_nf
  rw [h3sq]
  ring

/-- The depressed cubic $D \mapsto D^3 + p D + q$ is strictly increasing on $\mathbb{R}$. -/
theorem cubicPoly_strictMono : StrictMono cubicPoly := by
  intro x y hxy
  rw [cubicPoly_def, cubicPoly_def, cubicP_def]
  have hfac : (y ^ 3 + 81 * y + cubicQ) - (x ^ 3 + 81 * x + cubicQ) =
      (y - x) * ((y + x / 2) ^ 2 + 3 / 4 * x ^ 2 + 81) := by ring
  have hpos : 0 < (y - x) * ((y + x / 2) ^ 2 + 3 / 4 * x ^ 2 + 81) := by nlinarith
  linarith

/-- The cubic discriminant $-4 p^3 - 27 q^2$ is strictly negative. -/
theorem cubic_discriminant_neg : -4 * cubicP ^ 3 - 27 * cubicQ ^ 2 < 0 := by
  rw [cubicP_def]
  nlinarith [sq_nonneg cubicQ]

/-- Signed real cube root $\sqrt[3]{x}$ on $\mathbb{R}$. -/
noncomputable def realCbrt (x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ ((1 : ℝ) / 3) else -((-x) ^ ((1 : ℝ) / 3))

/-- The signed real cube root satisfies $(\sqrt[3]{x})^3 = x$ for every $x \in \mathbb{R}$. -/
theorem realCbrt_cube (x : ℝ) : realCbrt x ^ 3 = x := by
  rw [realCbrt]
  split_ifs with hx
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  · have hnx : 0 ≤ -x := by linarith
    have hcube : ((-x) ^ ((1 : ℝ) / 3)) ^ 3 = -x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnx]
      norm_num
    nlinarith

/-- First Cardano radical term $u_1 = -\frac{q}{2} + \sqrt{\frac{q^2}{4} + \frac{p^3}{27}}$. -/
noncomputable def cardanoU1 : ℝ :=
  -(cubicQ / 2) + √(cubicQ ^ 2 / 4 + cubicP ^ 3 / 27)

/-- Second Cardano radical term $u_2 = -\frac{q}{2} - \sqrt{\frac{q^2}{4} + \frac{p^3}{27}}$. -/
noncomputable def cardanoU2 : ℝ :=
  -(cubicQ / 2) - √(cubicQ ^ 2 / 4 + cubicP ^ 3 / 27)

/-- Cardano root $D_0 = \sqrt[3]{u_1} + \sqrt[3]{u_2}$ of $D^3 + p D + q = 0$. -/
noncomputable def cardanoD0 : ℝ :=
  realCbrt cardanoU1 + realCbrt cardanoU2

theorem cardanoD0_def : cardanoD0 = realCbrt cardanoU1 + realCbrt cardanoU2 := by rfl

/-- Cardano's formula produces a real root of the depressed cubic `cubicPoly`. -/
theorem cubicPoly_cardanoD0 : cubicPoly cardanoD0 = 0 := by
  rw [cubicPoly_def, cardanoD0_def]
  set a := realCbrt cardanoU1
  set b := realCbrt cardanoU2
  have ha : a ^ 3 = cardanoU1 := realCbrt_cube cardanoU1
  have hb : b ^ 3 = cardanoU2 := realCbrt_cube cardanoU2
  have hsum : cardanoU1 + cardanoU2 = -cubicQ := by
    rw [cardanoU1, cardanoU2]; ring
  have hrad_nn : 0 ≤ cubicQ ^ 2 / 4 + cubicP ^ 3 / 27 := by
    rw [cubicP_def]; positivity
  have hprod : cardanoU1 * cardanoU2 = -(cubicP / 3) ^ 3 := by
    rw [cardanoU1, cardanoU2]
    have hsq := Real.sq_sqrt hrad_nn
    nlinarith
  have hab3 : (a * b) ^ 3 = (-cubicP / 3) ^ 3 := by
    calc
      (a * b) ^ 3 = a ^ 3 * b ^ 3 := by ring
      _ = cardanoU1 * cardanoU2 := by rw [ha, hb]
      _ = (-cubicP / 3) ^ 3 := by rw [hprod]; ring
  have hab : a * b = -cubicP / 3 := by
    have hinj : Function.Injective (fun x : ℝ ↦ x ^ 3) := (Odd.strictMono_pow (by decide)).injective
    exact hinj hab3
  calc
    (a + b) ^ 3 + cubicP * (a + b) + cubicQ
        = (a ^ 3 + b ^ 3 + cubicQ) + (3 * (a * b) + cubicP) * (a + b) := by ring
    _ = 0 := by rw [ha, hb, hsum, hab]; ring

/-- Uniqueness of the real root of $D^3 + p D + q = 0$. -/
theorem cubicPoly_eq_zero_iff {D : ℝ} : cubicPoly D = 0 ↔ D = cardanoD0 := by
  constructor
  · intro h
    exact cubicPoly_strictMono.injective (h.trans cubicPoly_cardanoD0.symm)
  · rintro rfl
    exact cubicPoly_cardanoD0

private theorem k_bounds : (37921 : ℝ) / 10000 < k ∧ k < 37924 / 10000 := by
  rw [k_def]
  have hpi1 : (31415 : ℝ) / 10000 < Real.pi := by linarith [Real.pi_gt_d4]
  have hpi2 : Real.pi < (31416 : ℝ) / 10000 := by linarith [Real.pi_lt_d4]
  have hs1 := sqrt_two_bounds.1
  have hs2 := sqrt_two_bounds.2
  constructor <;> nlinarith

private theorem cubicQ_bounds : (-2781 : ℝ) < cubicQ ∧ cubicQ < -2780 := by
  rw [cubicQ_def]
  have hpi1 : (31415 : ℝ) / 10000 < Real.pi := by linarith [Real.pi_gt_d4]
  have hpi2 : Real.pi < (31416 : ℝ) / 10000 := by linarith [Real.pi_lt_d4]
  have hs1 := sqrt_three_bounds.1
  have hs2 := sqrt_three_bounds.2
  have hk1 := k_bounds.1
  have hk2 := k_bounds.2
  have hkpos : 0 < k := k_pos
  have hdiv_hi : 36 / k < 36 / (37921 / 10000) :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) hk1
  have hdiv_lo : 36 / (37924 / 10000) < 36 / k :=
    div_lt_div_of_pos_left (by norm_num) hkpos hk2
  constructor <;> nlinarith

/-- Rigorous enclosure $12.1 < D_0 < 12.2$ for the Cardano root. -/
theorem cardanoD0_mem_Ioo : cardanoD0 ∈ Ioo ((121 : ℝ) / 10) (122 / 10) := by
  have hq := cubicQ_bounds
  have hlt : cubicPoly (121 / 10) < cubicPoly cardanoD0 := by
    rw [cubicPoly_cardanoD0, cubicPoly_def, cubicP_def]
    linarith [show ((121 : ℝ) / 10) ^ 3 + 81 * (121 / 10) - 2780 < 0 by norm_num]
  have hgt : cubicPoly cardanoD0 < cubicPoly (122 / 10) := by
    rw [cubicPoly_cardanoD0, cubicPoly_def, cubicP_def]
    linarith [show (0 : ℝ) < (122 / 10) ^ 3 + 81 * (122 / 10) - 2781 by norm_num]
  exact ⟨cubicPoly_strictMono.lt_iff_lt.mp hlt, cubicPoly_strictMono.lt_iff_lt.mp hgt⟩

/-- Global minimality of `cardanoD0` for $\tilde{f}$ on $(0, \infty)$. -/
theorem fTilde_cardanoD0_le {D : ℝ} (hD : 0 < D) : fTilde cardanoD0 ≤ fTilde D := by
  have hD0_pos : 0 < cardanoD0 := by linarith [cardanoD0_mem_Ioo.1]
  have hcoeff : 0 < √3 * k / 81 := by
    have := sqrt_three_bounds.1
    have := k_pos
    positivity
  rcases le_total D cardanoD0 with hle | hle
  · have hsub : ∀ x ∈ Icc D cardanoD0, x ≠ 0 := fun x hx ↦ (hD.trans_le hx.1).ne'
    have hanti : AntitoneOn fTilde (Icc D cardanoD0) :=
      antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun x hx ↦ (hasDerivAt_fTilde (hsub x hx)).continuousAt.continuousWithinAt)
        (fun x hx ↦
          (hasDerivAt_fTilde (hsub x (interior_subset hx))).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ by
          have hx' := interior_subset hx
          rw [(hasDerivAt_fTilde (hsub x hx')).deriv, ← cubicPoly_def]
          have hcub : cubicPoly x ≤ 0 :=
            cubicPoly_cardanoD0 ▸ cubicPoly_strictMono.monotone hx'.2
          have hxpos : 0 < x ^ 3 := pow_pos (hD.trans_le hx'.1) 3
          exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hcoeff.le hcub)
            hxpos.le)
    exact hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
  · have hsub : ∀ x ∈ Icc cardanoD0 D, x ≠ 0 := fun x hx ↦ (hD0_pos.trans_le hx.1).ne'
    have hmono : MonotoneOn fTilde (Icc cardanoD0 D) :=
      monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun x hx ↦ (hasDerivAt_fTilde (hsub x hx)).continuousAt.continuousWithinAt)
        (fun x hx ↦
          (hasDerivAt_fTilde (hsub x (interior_subset hx))).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ by
          have hx' := interior_subset hx
          rw [(hasDerivAt_fTilde (hsub x hx')).deriv, ← cubicPoly_def]
          have hcub : 0 ≤ cubicPoly x :=
            cubicPoly_cardanoD0 ▸ cubicPoly_strictMono.monotone hx'.1
          have hxpos : 0 < x ^ 3 := pow_pos (hD0_pos.trans_le hx'.1) 3
          exact div_nonneg (mul_nonneg hcoeff.le hcub) hxpos.le)
    exact hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle

/-- Tight rational lower bound $0.8126 < \tilde{f}(D_0)$. -/
theorem fTilde_cardanoD0_gt_08126 : (8126 : ℝ) / 10000 < fTilde cardanoD0 := by
  rw [fTilde_def]
  have hD := cardanoD0_mem_Ioo
  have hpi2 : Real.pi < (31416 : ℝ) / 10000 := by linarith [Real.pi_lt_d4]
  have hpi1 : (31415 : ℝ) / 10000 < Real.pi := by linarith [Real.pi_gt_d4]
  have hs1 := sqrt_three_bounds.1
  have hs2 := sqrt_three_bounds.2
  have hk1 := k_bounds.1
  have hk2 := k_bounds.2
  set A : ℝ := √3 * k / 81 * cardanoD0 + √3 * k / 81 - 4 * √3 * Real.pi / 27 - 2 / 3
  have hA_lo : (-411 : ℝ) / 1000 < A := by
    have h1 : (17320 / 10000 : ℝ) * (37921 / 10000) < √3 * k := by nlinarith
    have h2 : √3 * Real.pi < (17321 / 10000 : ℝ) * (31416 / 10000) := by nlinarith
    have h3 : (17320 / 10000 : ℝ) * (37921 / 10000) / 81 * (121 / 10) <
        √3 * k / 81 * cardanoD0 := by nlinarith [hD.1]
    simp only [A]
    linarith
  have hA_neg : A < 0 := by
    have h1 : √3 * k < (17321 / 10000 : ℝ) * (37924 / 10000) := by nlinarith
    have h1_pos : 0 < √3 * k := by nlinarith
    have h2 : (17320 / 10000 : ℝ) * (31415 / 10000) < √3 * Real.pi := by nlinarith
    have h3 : √3 * k / 81 * cardanoD0 <
        (17321 / 10000 : ℝ) * (37924 / 10000) / 81 * (122 / 10) := by nlinarith [hD.1, hD.2]
    simp only [A]
    linarith
  have hsq_lt : cardanoD0 ^ 2 < (122 / 10 : ℝ) ^ 2 := by nlinarith [hD.1, hD.2]
  have hfrac_gt : 81 / (122 / 10 : ℝ) ^ 2 < 81 / cardanoD0 ^ 2 :=
    div_lt_div_of_pos_left (by norm_num) (by nlinarith [hD.1]) hsq_lt
  have hB_pos : 0 < 1 - 81 / cardanoD0 ^ 2 := by
    have : 81 < cardanoD0 ^ 2 := by nlinarith [hD.1]
    have : 81 / cardanoD0 ^ 2 < 1 := (div_lt_one (by nlinarith [hD.1])).mpr this
    linarith
  have hB_lt : 1 - 81 / cardanoD0 ^ 2 < 1 - 81 / (122 / 10 : ℝ) ^ 2 := by linarith
  have hmul : (-411 / 1000 : ℝ) * (1 - 81 / (122 / 10 : ℝ) ^ 2) <
      A * (1 - 81 / cardanoD0 ^ 2) := by nlinarith
  linarith [show (8126 : ℝ) / 10000 < 1 + (-411 / 1000) * (1 - 81 / (122 / 10 : ℝ) ^ 2) by
    norm_num]

/-- Strict analytical bound $0.81 < \tilde{f}(D_0)$. -/
theorem fTilde_cardanoD0_gt_081 : (81 : ℝ) / 100 < fTilde cardanoD0 := by
  linarith [fTilde_cardanoD0_gt_08126]

/-- Strict lower bound $B_{2,\mathcal{L}}(\Delta) > 0.81$ for all
$\Delta \in [\Delta_{\min}, \pi / 2)$. -/
theorem B2_on_L_gt_081 {Δ : ℝ} (hΔ : Δ ∈ Ico deltaMin (Real.pi / 2)) :
    (81 : ℝ) / 100 < B2 (1 / (18 * G Δ)) Δ := by
  have hΔ' : Δ ∈ Ioo 0 (Real.pi / 2) := ⟨deltaMin_mem_Ioo.1.trans_le hΔ.1, hΔ.2⟩
  have hG : 1 / 18 ≤ G Δ := G_deltaMin ▸ strictMonoOn_G.monotoneOn deltaMin_mem_Ioo hΔ' hΔ.1
  have hD_pos : 0 < 36 / k * Δ - 1 := by
    have hu1 := inner_gt_one_of_G_ge (by linarith : 111 / 2000 ≤ G Δ)
    linarith [inner_le_H_div_nine hΔ', H_le_linear hΔ'.1]
  calc
    (81 : ℝ) / 100 < fTilde cardanoD0 := fTilde_cardanoD0_gt_081
    _ ≤ fTilde (36 / k * Δ - 1) := fTilde_cardanoD0_le hD_pos
    _ = 1 - (-(4 * √3 / 9) * (Δ - Real.pi / 3) + 2 / 3) * (1 - 81 / (36 / k * Δ - 1) ^ 2) :=
      (fTilde_sub_eq Δ).symm
    _ ≤ B2 (1 / (18 * G Δ)) Δ := B2_on_L_ge_linear hΔ

/-! ### 6. Proof of Theorem 2.2 (`main.tex:117-122, 842-844`) -/

/-- Pointwise bound $0.81 < \max(B_1(\tilde\nu, \Delta), B_2(\tilde\nu, \Delta))$ on
$[0, 1] \times (0, \pi / 2)$. -/
theorem max_B1_B2_gt_081 {νt Δ : ℝ} (hν : νt ∈ Icc 0 1) (hΔ : Δ ∈ Ioo 0 (Real.pi / 2)) :
    (81 : ℝ) / 100 < max (B1 νt Δ) (B2 νt Δ) := by
  rcases reduction_to_levelSetL hν hΔ with h1 | ⟨hΔmin, h2⟩
  · exact h1.trans_le (le_max_left _ _)
  · exact ((B2_on_L_gt_081 ⟨hΔmin, hΔ.2⟩).trans_le h2).trans_le (le_max_right _ _)

private theorem max_B1_B2_ge_08101 {νt Δ : ℝ} (hν : νt ∈ Icc 0 1) (hΔ : Δ ∈ Ioo 0 (Real.pi / 2)) :
    (8101 : ℝ) / 10000 ≤ max (B1 νt Δ) (B2 νt Δ) := by
  by_cases hB1 : (8101 : ℝ) / 10000 ≤ B1 νt Δ
  · exact hB1.trans (le_max_left _ _)
  · have hB1_lt : B1 νt Δ < 8101 / 10000 := not_le.mp hB1
    refine le_trans ?_ (le_max_right _ _)
    have hGpos : 0 < G Δ := G_pos hΔ
    have hGhalf : G Δ < 1 / 2 := G_lt_half hΔ
    rw [B1_eq_inv_sq] at hB1_lt
    have hpos1 : 0 < 1 + 2 * νt * G Δ := by nlinarith [hν.1]
    have hinv_gt : (1111 / 1000 : ℝ) ^ 2 < (1 + 2 * νt * G Δ) ^ 2 := by
      have h1 : (10000 : ℝ) / 8101 < (1 + 2 * νt * G Δ) ^ 2 := by
        have := inv_strictAnti₀ (by positivity : 0 < ((1 + 2 * νt * G Δ) ^ 2)⁻¹) hB1_lt
        rw [inv_inv] at this
        linarith [show ((8101 : ℝ) / 10000)⁻¹ = 10000 / 8101 by norm_num]
      linarith [show (1111 / 1000 : ℝ) ^ 2 < 10000 / 8101 by norm_num]
    have h2νG : (111 : ℝ) / 1000 < 2 * νt * G Δ := by nlinarith
    have hG_lo : (111 : ℝ) / 2000 ≤ G Δ := by nlinarith [hν.2]
    have hD_pos : 0 < 36 / k * Δ - 1 := by
      have hu1 := inner_gt_one_of_G_ge hG_lo
      linarith [inner_le_H_div_nine hΔ, H_le_linear hΔ.1]
    have hB2L : (8126 : ℝ) / 10000 < B2 (1 / (18 * G Δ)) Δ := by
      calc
        (8126 : ℝ) / 10000 < fTilde cardanoD0 := fTilde_cardanoD0_gt_08126
        _ ≤ fTilde (36 / k * Δ - 1) := fTilde_cardanoD0_le hD_pos
        _ = 1 - (-(4 * √3 / 9) * (Δ - Real.pi / 3) + 2 / 3) *
              (1 - 81 / (36 / k * Δ - 1) ^ 2) := (fTilde_sub_eq Δ).symm
        _ ≤ B2 (1 / (18 * G Δ)) Δ := B2_on_L_ge_of_upper hΔ hG_lo (H_le_linear hΔ.1)
    set u₀ : ℝ := 19 / 9 - (18 * G Δ)⁻¹
    set u : ℝ := 2 + 2 * νt * G Δ - νt
    have hu₀_gt : 1 < u₀ := inner_gt_one_of_G_ge hG_lo
    have hu_ge : 1 ≤ u := by nlinarith [hν.1, hν.2]
    have hu_le : u ≤ u₀ + 1 / 1000 := by
      have hν_lo : 111 / (2000 * G Δ) < νt := (div_lt_iff₀ (by positivity)).mpr (by linarith)
      have h1 : u ≤ 2 - (111 / (2000 * G Δ)) * (1 - 2 * G Δ) := by
        have : (111 / (2000 * G Δ)) * (1 - 2 * G Δ) < νt * (1 - 2 * G Δ) := by nlinarith
        simp only [u]
        linarith
      have h2 : 2 - (111 / (2000 * G Δ)) * (1 - 2 * G Δ) =
          u₀ + (18000 * G Δ)⁻¹ - 1 / 9000 := by
        simp only [u₀]
        field_simp [hGpos.ne']
        ring
      have h3 : (18000 * G Δ)⁻¹ ≤ (18000 * (111 / 2000))⁻¹ :=
        inv_anti₀ (by norm_num) (by linarith)
      linarith [show (18000 * (111 / 2000 : ℝ))⁻¹ - 1 / 9000 ≤ 1 / 1000 by norm_num]
    have hdiff_inv : (u₀ ^ 2)⁻¹ - (u ^ 2)⁻¹ ≤ 2 / 1000 := by
      have hprod : 0 < u₀ ^ 2 * u ^ 2 := by positivity
      have hnum : u ^ 2 - u₀ ^ 2 ≤ (2 / 1000) * (u₀ ^ 2 * u ^ 2) := by
        rcases le_or_gt u u₀ with hle | hlt
        · nlinarith
        · have hu2 : 1 ≤ u ^ 2 := by nlinarith
          have hu₀2 : 1 ≤ u₀ ^ 2 := by nlinarith
          have hsum : u + u₀ ≤ 2 * (u₀ ^ 2 * u ^ 2) := by
            have h1 : u ≤ u ^ 2 := by nlinarith
            have h2 : u₀ ≤ u₀ ^ 2 := by nlinarith
            nlinarith
          nlinarith
      have heq : (u₀ ^ 2)⁻¹ - (u ^ 2)⁻¹ = (u ^ 2 - u₀ ^ 2) / (u₀ ^ 2 * u ^ 2) := by
        field_simp [(by linarith : u₀ ≠ 0), (by linarith : u ≠ 0)]
      rw [heq, div_le_iff₀ hprod]
      exact hnum
    have hB2_diff : B2 (1 / (18 * G Δ)) Δ - B2 νt Δ ≤ 2 / 1000 := by
      rw [B2_on_L hΔ, B2_eq_inv_sq, zpow_neg, ← F_def Δ]
      norm_cast
      have hF0 : 0 < F Δ := F_pos hΔ
      have hF1 : F Δ < 1 := F_lt_one hΔ
      have hdiff_eq :
          (1 - F Δ * (1 - (u₀ ^ 2)⁻¹)) - (1 - F Δ * (1 - (u ^ 2)⁻¹)) =
            F Δ * ((u₀ ^ 2)⁻¹ - (u ^ 2)⁻¹) := by ring
      rw [hdiff_eq]
      rcases le_or_gt ((u₀ ^ 2)⁻¹ - (u ^ 2)⁻¹) 0 with hle | hpos
      · nlinarith
      · nlinarith
    linarith

/-- Uniform strict lower bound $0.81 < \inf \max(B_1, B_2)$ on $[0, 1] \times (0, \pi / 2)$. -/
theorem mainLowerBound_gt_081 : (81 : ℝ) / 100 < mainLowerBound := by
  have hge : (8101 : ℝ) / 10000 ≤ mainLowerBound := by
    rw [mainLowerBound_def]
    refine le_csInf (boundDomain_nonempty.image _) ?_
    rintro _ ⟨⟨νt, Δ⟩, hp, rfl⟩
    rw [mem_boundDomain] at hp
    exact max_B1_B2_ge_08101 hp.1 hp.2
  linarith

/-- Non-strict lower bound $0.81 \le \inf \max(B_1, B_2)$. -/
theorem mainLowerBound_ge_081 : (81 : ℝ) / 100 ≤ mainLowerBound :=
  mainLowerBound_gt_081.le

/-- Any real number $\lambda$ strictly greater than `mainLowerBound` satisfies $\lambda > 0.81$. -/
theorem theorem_main_result2_of_main_result {lam : ℝ} (h : mainLowerBound < lam) :
    (81 : ℝ) / 100 < lam :=
  mainLowerBound_gt_081.trans h

end Papers.arxiv_2504_20229
