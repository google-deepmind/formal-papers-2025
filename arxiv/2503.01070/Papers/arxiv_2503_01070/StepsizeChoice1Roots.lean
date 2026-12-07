module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flavia Chorobura, Ion Necoara,
   Jean-Christophe Pesquet, "An adaptive forward-backward-forward splitting algorithm for
   solving pseudo-monotone inclusions", arXiv:2503.01070 (v1), https://arxiv.org/abs/2503.01070v1,
   DOI: https://doi.org/10.1287/moor.2025.0931. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Adaptive Stepsize Choice 1 Root Calculus for Pseudo-Monotone Inclusions

Scalar nonlinear root existence and uniqueness, upper and lower stepsize bounds, weak Minty
contraction margins, closed-form quartic QCQP roots, and cubic fractional-program reductions for
the first adaptive forward-backward-forward (AFBF) stepsize rule ($\mu = 2$) of Chorobura, Necoara,
and Pesquet (`arXiv:2503.01070v1`), proved under standard Lean axioms.

## Main declarations

- **Stepsize Choice 1 ($\mu = 2$)**:
  `stepsizeEta`, `stepsize1AuxFun`, `continuousOn_stepsize1AuxFun`,
  `strictMonoOn_stepsize1AuxFun`, `le_stepsize1AuxFun_sqrt_div`,
  `existsUnique_pos_stepsize1AuxFun_eq_zero`, `stepsize1Root`, `stepsize1Root_pos`,
  `stepsize1AuxFun_stepsize1Root`, `stepsize1Root_eq_iff`, `stepsize1AuxFun_nonpos_iff`,
  `stepsize1Root_le_stepsizeEta`, `stepsize1Root_lt_stepsizeEta_of_lt`,
  `stepsize1Root_lt_stepsizeEta_of_pos_coeff`, `stepsize1Root_eq_stepsizeEta_of_zero_coeffs`.
- **Stepsize Choice 1 lower bound & weak Minty contraction algebra**:
  `stepsize1MinBound`, `stepsize1MinBound_pos`, `sqrt_div_le_stepsize1Root`,
  `stepsize1MinBound_le_stepsize1Root_min_sigma`, `weakMintyRhoMax`, `weakMintyRhoMax_pos`,
  `two_mul_weakMintyRhoMax_div_eq_sqrt`, `weakMinty_contraction_margin_alphaMax_le`.
- **Closed-form QCQP quartic root & fractional cubic reduction**:
  `stepsize1Root_qcqp_eq`, `stepsize1Root_qcqp_zero_eq`, `stepsize1Root_quadFrac_iff_cubic`,
  `existsUnique_pos_quadFrac_cubic`, `stepsize1Root_quadFrac_eq_sqrt`.

## Source correspondence

Anchored to `MOR_feb25_vers1.tex` (`arXiv:2503.01070v1`):
- Subsection 4.2, Eq. (38)–(39) (lines 945–981): `stepsize1AuxFun`,
  `stepsize1AuxFun_eq_zero_iff`, `existsUnique_pos_stepsize1AuxFun_eq_zero`, `stepsize1Root`,
  `stepsize1AuxFun_nonpos_iff`.
- Lemma 1, Eq. (40) (lines 983–1037): `stepsizeEta`, `stepsize1Root_le_stepsizeEta`,
  `stepsize1Root_lt_stepsizeEta_of_lt`, `stepsize1Root_lt_stepsizeEta_of_pos_coeff`,
  `stepsize1Root_eq_stepsizeEta_of_zero_coeffs`.
- Eq. (44) and fractional cubic reduction (lines 1039–1071): `stepsize1Root_qcqp_eq`,
  `stepsize1Root_qcqp_zero_eq`, `stepsize1Root_quadFrac_iff_cubic`,
  `existsUnique_pos_quadFrac_cubic`, `stepsize1Root_quadFrac_eq_sqrt`.
- Eq. (55)–(56) (lines 1209–1232): `stepsize1MinBound`,
  `stepsize1MinBound_pos`, `stepsize1MinBound_le_stepsize1Root_min_sigma`.
- Remark 4(ii), Eq. (61), Eq. (63) (lines 1294–1332):
  `weakMintyRhoMax`, `weakMintyRhoMax_pos`, `weakMinty_contraction_margin_alphaMax_le`.

## Formalization Notes

- **Boundary equality in Lemma 1, Eq. (40) (lines 993, 1036)**: Step 2(a) of Stepsize Choice 1
  (line 943) allows $\alpha_k \in [\alpha_{\min}, \alpha_{\max}]$ and Assumption 1(vi) allows
  $a(x_k) = b(x_k) = c(x_k) = 0$. At that boundary, `stepsize1Root_eq_stepsizeEta_of_zero_coeffs`
  shows $\bar{\gamma}_k = \eta$. Unconditional weak inequality $\bar{\gamma}_k \le \eta$ holds
  (`stepsize1Root_le_stepsizeEta`), and strict inequality holds whenever $\alpha_k < \alpha_{\max}$
  (`stepsize1Root_lt_stepsizeEta_of_lt`) or $d > 0$ with $a + b + c > 0$
  (`stepsize1Root_lt_stepsizeEta_of_pos_coeff`).
- **Exponent and margin bound in Weak Minty Remark (lines 1290, 1330)**: Since
  $\alpha_{\min} \le \alpha_k \le \alpha_{\max}$ and $\rho \le \rho_{\max}$, one has
  $1 - \alpha_k \ge 1 - \alpha_{\max}$ (rather than $1 - \alpha_{\min}$), proved in
  `weakMinty_contraction_margin_alphaMax_le`.
-/

public section

namespace Papers.arxiv_2503_01070

open Set

/-! ### Private Scalar Root Helpers on $[0, \infty)$ -/

section PrivateRootHelpers

private lemma existsUnique_pos_eq_zero_of_strictMonoOn {f : ℝ → ℝ} {w : ℝ}
    (hcont : ContinuousOn f (Ici 0)) (hmono : StrictMonoOn f (Ici 0))
    (hf0 : f 0 < 0) (hw : 0 < w) (hfw : 0 < f w) :
    (∃ γ : ℝ, (0 < γ ∧ f γ = 0) ∧ γ < w) ∧ ∃! γ : ℝ, 0 < γ ∧ f γ = 0 := by
  have hcont_Icc : ContinuousOn f (Icc 0 w) := hcont.mono Icc_subset_Ici_self
  have hmem : (0 : ℝ) ∈ Icc (f 0) (f w) := ⟨hf0.le, hfw.le⟩
  obtain ⟨γ, ⟨hγ0, hγw⟩, hfγ⟩ := intermediate_value_Icc hw.le hcont_Icc hmem
  have hγ_pos : 0 < γ := lt_of_le_of_ne hγ0 fun h ↦ by subst h; linarith
  have hγ_lt : γ < w := lt_of_le_of_ne hγw fun h ↦ by subst h; linarith
  refine ⟨⟨γ, ⟨hγ_pos, hfγ⟩, hγ_lt⟩, γ, ⟨hγ_pos, hfγ⟩, ?_⟩
  rintro γ' ⟨hγ'_pos, hfγ'⟩
  exact hmono.injOn (mem_Ici.mpr hγ'_pos.le) (mem_Ici.mpr hγ_pos.le) (hfγ'.trans hfγ.symm)

private lemma pos_root_spec {f : ℝ → ℝ} {r : ℝ}
    (hr_eq : r = by classical exact if h : ∃ γ : ℝ, 0 < γ ∧ f γ = 0 then Classical.choose h else 0)
    (hex : ∃ γ : ℝ, 0 < γ ∧ f γ = 0) :
    0 < r ∧ f r = 0 := by
  classical
  have hr_choose : r = Classical.choose hex := by
    rw [hr_eq]
    simp only [hex, ↓reduceDIte]
  rw [hr_choose]
  exact Classical.choose_spec hex

private lemma pos_root_eq_iff_of_strictMonoOn {f : ℝ → ℝ} {r γ : ℝ}
    (hmono : StrictMonoOn f (Ici 0)) (hr_pos : 0 < r) (hfr : f r = 0) (hγ : 0 < γ) :
    γ = r ↔ f γ = 0 := by
  refine ⟨fun h ↦ h ▸ hfr, fun hfγ ↦ ?_⟩
  exact hmono.injOn (mem_Ici.mpr hγ.le) (mem_Ici.mpr hr_pos.le) (hfγ.trans hfr.symm)

private lemma nonpos_iff_le_root_of_strictMonoOn {f : ℝ → ℝ} {r γ : ℝ}
    (hmono : StrictMonoOn f (Ici 0)) (hr_pos : 0 < r) (hfr : f r = 0) (hγ : 0 ≤ γ) :
    f γ ≤ 0 ↔ γ ≤ r := by
  rw [← hfr]
  exact ⟨fun hle ↦ le_of_not_gt fun hlt ↦ not_lt_of_ge hle
    (hmono (mem_Ici.mpr hr_pos.le) (mem_Ici.mpr hγ) hlt),
    fun hle ↦ hmono.monotoneOn (mem_Ici.mpr hγ) (mem_Ici.mpr hr_pos.le) hle⟩

private lemma root_lt_of_pos_of_strictMonoOn {f : ℝ → ℝ} {r w : ℝ}
    (hmono : StrictMonoOn f (Ici 0)) (hr_pos : 0 < r) (hfr : f r = 0)
    (hw : 0 ≤ w) (hfw : 0 < f w) : r < w := by
  by_contra! hle
  have hfw_le := hmono.monotoneOn (mem_Ici.mpr hw) (mem_Ici.mpr hr_pos.le) hle
  linarith

private lemma two_mul_lb_sq_sq_eq {LB α : ℝ} (hLB : 0 < LB) (hα : 0 ≤ α) :
    LB ^ 2 * (Real.sqrt α / LB) ^ 2 = α := by
  have hne : LB ^ 2 ≠ 0 := by positivity
  rw [div_pow, mul_div_cancel₀ _ hne, Real.sq_sqrt hα]

private lemma rpow_split_mul {γ μ p : ℝ} (hγ : 0 < γ) : γ ^ p = γ ^ μ * γ ^ (p - μ) := by
  rw [← Real.rpow_add hγ]; ring_nf

end PrivateRootHelpers

/-! ### Stepsize Choice 1 ($\mu = 2$): Upper Bound $\eta$, Auxiliary Function, and Positive Root -/

section StepsizeChoice1

/-- Stepsize upper-bound constant $\eta = \sqrt{\alpha_{\max} / (2 L_B^2)}$ for adaptive
forward-backward-forward splitting. -/
noncomputable def stepsizeEta (LB αMax : ℝ) : ℝ :=
  Real.sqrt (αMax / (2 * LB ^ 2))

/-- Definitional unfolding of `stepsizeEta`. -/
theorem stepsizeEta_def (LB αMax : ℝ) :
    stepsizeEta LB αMax = Real.sqrt (αMax / (2 * LB ^ 2)) := by rfl

/-- When $L_B > 0$ and $\alpha_{\max} > 0$, `stepsizeEta LB αMax` is strictly positive. -/
theorem stepsizeEta_pos {LB αMax : ℝ} (hLB : 0 < LB) (hαMax : 0 < αMax) :
    0 < stepsizeEta LB αMax := by rw [stepsizeEta_def]; positivity

/-- `stepsizeEta LB αMax` is always nonnegative. -/
theorem stepsizeEta_nonneg (LB αMax : ℝ) : 0 ≤ stepsizeEta LB αMax := by
  rw [stepsizeEta_def]; exact Real.sqrt_nonneg _

/-- Quadratic identity $2 L_B^2 \eta^2 = \alpha_{\max}$ for $L_B > 0$ and $\alpha_{\max} \ge 0$. -/
theorem two_mul_sq_mul_stepsizeEta_sq {LB αMax : ℝ} (hLB : 0 < LB) (hαMax : 0 ≤ αMax) :
    2 * LB ^ 2 * stepsizeEta LB αMax ^ 2 = αMax := by
  rw [stepsizeEta_def, Real.sq_sqrt (by positivity)]
  have hne : 2 * LB ^ 2 ≠ 0 := by positivity
  field_simp

/-- Scalar auxiliary function
$h(\gamma) = 2 b d^{\theta - 2} \gamma^\theta + 2 c d^{\beta - 2} \gamma^\beta
  + 2 (a + L_B^2) \gamma^2 - \alpha$
whose unique positive root defines the adaptive stepsize for $\mu = 2$. -/
noncomputable def stepsize1AuxFun (LB a b c d θ β α : ℝ) (γ : ℝ) : ℝ :=
  2 * b * d ^ (θ - 2) * γ ^ θ + 2 * c * d ^ (β - 2) * γ ^ β + 2 * (a + LB ^ 2) * γ ^ 2 - α

/-- Definitional unfolding of `stepsize1AuxFun`. -/
theorem stepsize1AuxFun_def (LB a b c d θ β α : ℝ) :
    stepsize1AuxFun LB a b c d θ β α = fun γ ↦
      2 * b * d ^ (θ - 2) * γ ^ θ + 2 * c * d ^ (β - 2) * γ ^ β +
        2 * (a + LB ^ 2) * γ ^ 2 - α := by rfl

@[simp, grind =] theorem stepsize1AuxFun_apply (LB a b c d θ β α γ : ℝ) :
    stepsize1AuxFun LB a b c d θ β α γ =
      2 * b * d ^ (θ - 2) * γ ^ θ + 2 * c * d ^ (β - 2) * γ ^ β +
        2 * (a + LB ^ 2) * γ ^ 2 - α := by rfl

/-- Evaluation of `stepsize1AuxFun` at $\gamma = 0$ when $\theta \ge 2$ and $\beta \ge 2$. -/
theorem stepsize1AuxFun_zero {LB a b c d θ β α : ℝ} (hθ : 2 ≤ θ) (hβ : 2 ≤ β) :
    stepsize1AuxFun LB a b c d θ β α 0 = -α := by
  rw [stepsize1AuxFun_apply, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]; ring

/-- Equivalence between $h(\gamma) = 0$ and the normalized stepsize equation
$b d^{\theta - 2} \gamma^\theta + c d^{\beta - 2} \gamma^\beta + (L_B^2 + a) \gamma^2 = \alpha / 2$.
-/
theorem stepsize1AuxFun_eq_zero_iff {LB a b c d θ β α γ : ℝ} :
    stepsize1AuxFun LB a b c d θ β α γ = 0 ↔
      b * d ^ (θ - 2) * γ ^ θ + c * d ^ (β - 2) * γ ^ β + (LB ^ 2 + a) * γ ^ 2 = α / 2 := by
  rw [stepsize1AuxFun_apply]; constructor <;> intro h <;> linarith

/-- Equivalence between $h(\gamma) \le 0$ and the descent bound
$2 (L_B^2 \gamma^2 + a \gamma^2 + b d^{\theta - 2} \gamma^\theta + c d^{\beta - 2} \gamma^\beta)
  \le \alpha$. -/
theorem stepsize1AuxFun_nonpos_iff_le {LB a b c d θ β α γ : ℝ} :
    stepsize1AuxFun LB a b c d θ β α γ ≤ 0 ↔
      2 * (LB ^ 2 * γ ^ 2 + a * γ ^ 2 + b * d ^ (θ - 2) * γ ^ θ + c * d ^ (β - 2) * γ ^ β) ≤ α := by
  rw [stepsize1AuxFun_apply]; constructor <;> intro h <;> linarith

/-- Continuity of `stepsize1AuxFun` on $[0, \infty)$ for $\theta \ge 2$ and $\beta \ge 2$. -/
theorem continuousOn_stepsize1AuxFun {LB a b c d θ β α : ℝ} (hθ : 2 ≤ θ) (hβ : 2 ≤ β) :
    ContinuousOn (stepsize1AuxFun LB a b c d θ β α) (Ici 0) := by
  rw [stepsize1AuxFun_def]
  have hcθ : Continuous fun γ : ℝ ↦ γ ^ θ := continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)
  have hcβ : Continuous fun γ : ℝ ↦ γ ^ β := continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)
  exact (((continuous_const.mul hcθ).add (continuous_const.mul hcβ)).add
    (continuous_const.mul (continuous_pow 2))).sub continuous_const |>.continuousOn

/-- Strict monotonicity of `stepsize1AuxFun` on $[0, \infty)$ under $L_B > 0$,
$a, b, c, d \ge 0$, and $\theta, \beta \ge 2$. -/
theorem strictMonoOn_stepsize1AuxFun {LB a b c d θ β α : ℝ}
    (hLB : 0 < LB) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hθ : 2 ≤ θ) (hβ : 2 ≤ β) :
    StrictMonoOn (stepsize1AuxFun LB a b c d θ β α) (Ici 0) := by
  intro x hx y hy hxy
  rw [mem_Ici] at hx hy; simp only [stepsize1AuxFun_apply]
  have h1 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hxy.le (by linarith : (0 : ℝ) ≤ θ))
    (by positivity : 0 ≤ 2 * b * d ^ (θ - 2))
  have h2 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hxy.le (by linarith : (0 : ℝ) ≤ β))
    (by positivity : 0 ≤ 2 * c * d ^ (β - 2))
  have h3 := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy hx (by norm_num : 2 ≠ 0))
    (by positivity : 0 < 2 * (a + LB ^ 2))
  linarith

/-- At the upper test point $w = \sqrt{\alpha} / L_B$, `stepsize1AuxFun` is bounded below by
$\alpha > 0$. -/
theorem le_stepsize1AuxFun_sqrt_div {LB a b c d θ β α : ℝ}
    (hLB : 0 < LB) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hα : 0 < α) :
    α ≤ stepsize1AuxFun LB a b c d θ β α (Real.sqrt α / LB) := by
  set w := Real.sqrt α / LB; have hw : 0 < w := by positivity
  have hw2 := two_mul_lb_sq_sq_eq hLB hα.le
  rw [stepsize1AuxFun_apply]
  have ht1 : 0 ≤ 2 * b * d ^ (θ - 2) * w ^ θ := by positivity
  have ht2 : 0 ≤ 2 * c * d ^ (β - 2) * w ^ β := by positivity
  have ht3 : 0 ≤ 2 * a * w ^ 2 := by positivity
  linarith

/-- Existence and uniqueness of a strictly positive root of `stepsize1AuxFun` when $L_B > 0$,
$a, b, c, d \ge 0$, $\theta, \beta \ge 2$, and $\alpha > 0$. -/
theorem existsUnique_pos_stepsize1AuxFun_eq_zero {LB a b c d θ β α : ℝ}
    (hLB : 0 < LB) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hθ : 2 ≤ θ) (hβ : 2 ≤ β) (hα : 0 < α) :
    ∃! γ : ℝ, 0 < γ ∧ stepsize1AuxFun LB a b c d θ β α γ = 0 := by
  have hw_pos : 0 < Real.sqrt α / LB := by positivity
  have hfw : 0 < stepsize1AuxFun LB a b c d θ β α (Real.sqrt α / LB) :=
    lt_of_lt_of_le hα (le_stepsize1AuxFun_sqrt_div hLB ha hb hc hd hα)
  have hf0 : stepsize1AuxFun LB a b c d θ β α 0 < 0 := by
    rw [stepsize1AuxFun_zero hθ hβ]; linarith
  exact (existsUnique_pos_eq_zero_of_strictMonoOn
    (continuousOn_stepsize1AuxFun hθ hβ)
    (strictMonoOn_stepsize1AuxFun hLB ha hb hc hd hθ hβ) hf0 hw_pos hfw).2

/-- Totalized positive root $\bar{\gamma}$ of `stepsize1AuxFun`, returning the positive solution of
$h(\gamma) = 0$ when one exists and `0` otherwise. -/
noncomputable def stepsize1Root (LB a b c d θ β α : ℝ) : ℝ := by
  classical
  exact if h : ∃ γ : ℝ, 0 < γ ∧ stepsize1AuxFun LB a b c d θ β α γ = 0 then Classical.choose h
    else 0

/-- Definitional unfolding of `stepsize1Root`. -/
theorem stepsize1Root_def (LB a b c d θ β α : ℝ) :
    stepsize1Root LB a b c d θ β α = by
      classical
      exact if h : ∃ γ : ℝ, 0 < γ ∧ stepsize1AuxFun LB a b c d θ β α γ = 0 then Classical.choose h
        else 0 := by rfl

/-- Totalized-value guard: when no positive root of `stepsize1AuxFun` exists, `stepsize1Root`
returns `0`. -/
theorem stepsize1Root_eq_zero_of_not_exists {LB a b c d θ β α : ℝ}
    (h : ¬ ∃ γ : ℝ, 0 < γ ∧ stepsize1AuxFun LB a b c d θ β α γ = 0) :
    stepsize1Root LB a b c d θ β α = 0 := by
  classical
  rw [stepsize1Root_def, dite_eq_right_of_eq_false (eq_false h)]

private lemma stepsize1Root_eq_of_unique_pos {LB a b c d θ β α γ₀ : ℝ}
    (hγ₀ : 0 < γ₀) (hf₀ : stepsize1AuxFun LB a b c d θ β α γ₀ = 0)
    (huniq : ∀ γ : ℝ, 0 < γ → stepsize1AuxFun LB a b c d θ β α γ = 0 → γ = γ₀) :
    stepsize1Root LB a b c d θ β α = γ₀ := by
  obtain ⟨hr_pos, hfr⟩ := pos_root_spec (stepsize1Root_def LB a b c d θ β α) ⟨γ₀, hγ₀, hf₀⟩
  exact huniq _ hr_pos hfr

/-- Strict positivity of `stepsize1Root` under standard parameter hypotheses. -/
theorem stepsize1Root_pos {LB a b c d θ β α : ℝ}
    (hLB : 0 < LB) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hθ : 2 ≤ θ) (hβ : 2 ≤ β) (hα : 0 < α) :
    0 < stepsize1Root LB a b c d θ β α :=
  (pos_root_spec (stepsize1Root_def LB a b c d θ β α)
    (existsUnique_pos_stepsize1AuxFun_eq_zero hLB ha hb hc hd hθ hβ hα).exists).1

/-- `stepsize1Root` solves `stepsize1AuxFun LB a b c d θ β α γ = 0`. -/
theorem stepsize1AuxFun_stepsize1Root {LB a b c d θ β α : ℝ}
    (hLB : 0 < LB) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hθ : 2 ≤ θ) (hβ : 2 ≤ β) (hα : 0 < α) :
    stepsize1AuxFun LB a b c d θ β α (stepsize1Root LB a b c d θ β α) = 0 :=
  (pos_root_spec (stepsize1Root_def LB a b c d θ β α)
    (existsUnique_pos_stepsize1AuxFun_eq_zero hLB ha hb hc hd hθ hβ hα).exists).2

/-- Characterization of `stepsize1Root` as the unique positive zero of `stepsize1AuxFun`. -/
theorem stepsize1Root_eq_iff {LB a b c d θ β α γ : ℝ}
    (hLB : 0 < LB) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hθ : 2 ≤ θ) (hβ : 2 ≤ β) (hα : 0 < α) (hγ : 0 < γ) :
    γ = stepsize1Root LB a b c d θ β α ↔ stepsize1AuxFun LB a b c d θ β α γ = 0 :=
  pos_root_eq_iff_of_strictMonoOn (strictMonoOn_stepsize1AuxFun hLB ha hb hc hd hθ hβ)
    (stepsize1Root_pos hLB ha hb hc hd hθ hβ hα)
    (stepsize1AuxFun_stepsize1Root hLB ha hb hc hd hθ hβ hα) hγ

/-- Sublevel characterization of `stepsize1AuxFun` on $[0, \infty)$: $h(\gamma) \le 0$ holds if and
only if $\gamma \le \bar{\gamma}$. -/
theorem stepsize1AuxFun_nonpos_iff {LB a b c d θ β α γ : ℝ}
    (hLB : 0 < LB) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hθ : 2 ≤ θ) (hβ : 2 ≤ β) (hα : 0 < α) (hγ : 0 ≤ γ) :
    stepsize1AuxFun LB a b c d θ β α γ ≤ 0 ↔ γ ≤ stepsize1Root LB a b c d θ β α :=
  nonpos_iff_le_root_of_strictMonoOn (strictMonoOn_stepsize1AuxFun hLB ha hb hc hd hθ hβ)
    (stepsize1Root_pos hLB ha hb hc hd hθ hβ hα)
    (stepsize1AuxFun_stepsize1Root hLB ha hb hc hd hθ hβ hα) hγ

/-- Strict upper bound `stepsize1Root LB a b c d θ β α < Real.sqrt α / LB`. -/
theorem stepsize1Root_lt_sqrt_div {LB a b c d θ β α : ℝ}
    (hLB : 0 < LB) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hθ : 2 ≤ θ) (hβ : 2 ≤ β) (hα : 0 < α) :
    stepsize1Root LB a b c d θ β α < Real.sqrt α / LB :=
  root_lt_of_pos_of_strictMonoOn (strictMonoOn_stepsize1AuxFun hLB ha hb hc hd hθ hβ)
    (stepsize1Root_pos hLB ha hb hc hd hθ hβ hα)
    (stepsize1AuxFun_stepsize1Root hLB ha hb hc hd hθ hβ hα)
    (by positivity) (lt_of_lt_of_le hα (le_stepsize1AuxFun_sqrt_div hLB ha hb hc hd hα))

/-! ### Stepsize Choice 1 Upper Bound $\eta$ and Boundary Sharpness -/

private lemma two_mul_lb_sq_mul_stepsize1Root_sq_le {LB a b c d θ β α : ℝ}
    (hLB : 0 < LB) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hθ : 2 ≤ θ) (hβ : 2 ≤ β) (hα : 0 < α) :
    2 * LB ^ 2 * stepsize1Root LB a b c d θ β α ^ 2 ≤ α := by
  set γ := stepsize1Root LB a b c d θ β α
  have hγ : 0 < γ := stepsize1Root_pos hLB ha hb hc hd hθ hβ hα
  have hroot : stepsize1AuxFun LB a b c d θ β α γ = 0 :=
    stepsize1AuxFun_stepsize1Root hLB ha hb hc hd hθ hβ hα
  rw [stepsize1AuxFun_apply] at hroot
  have ht1 : 0 ≤ 2 * b * d ^ (θ - 2) * γ ^ θ := by positivity
  have ht2 : 0 ≤ 2 * c * d ^ (β - 2) * γ ^ β := by positivity
  have ht3 : 0 ≤ 2 * a * γ ^ 2 := by positivity
  linarith

/-- Unconditional upper bound $\bar{\gamma} \le \eta = \sqrt{\alpha_{\max} / (2 L_B^2)}$ whenever
$\alpha \le \alpha_{\max}$. -/
theorem stepsize1Root_le_stepsizeEta {LB a b c d θ β α αMax : ℝ}
    (hLB : 0 < LB) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hθ : 2 ≤ θ) (hβ : 2 ≤ β) (hα : 0 < α) (hαMax : α ≤ αMax) :
    stepsize1Root LB a b c d θ β α ≤ stepsizeEta LB αMax := by
  have hγ_pos : 0 < stepsize1Root LB a b c d θ β α :=
    stepsize1Root_pos hLB ha hb hc hd hθ hβ hα
  have hsq : 2 * LB ^ 2 * stepsize1Root LB a b c d θ β α ^ 2 ≤
      2 * LB ^ 2 * stepsizeEta LB αMax ^ 2 := by
    rw [two_mul_sq_mul_stepsizeEta_sq hLB (hα.le.trans hαMax)]
    exact (two_mul_lb_sq_mul_stepsize1Root_sq_le hLB ha hb hc hd hθ hβ hα).trans hαMax
  have hsq' : stepsize1Root LB a b c d θ β α ^ 2 ≤ stepsizeEta LB αMax ^ 2 :=
    le_of_mul_le_mul_left hsq (by positivity)
  nlinarith [stepsizeEta_nonneg LB αMax]

/-- Strict upper bound $\bar{\gamma} < \eta$ whenever $\alpha < \alpha_{\max}$. -/
theorem stepsize1Root_lt_stepsizeEta_of_lt {LB a b c d θ β α αMax : ℝ}
    (hLB : 0 < LB) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hθ : 2 ≤ θ) (hβ : 2 ≤ β) (hα : 0 < α) (hαMax : α < αMax) :
    stepsize1Root LB a b c d θ β α < stepsizeEta LB αMax := by
  have hsq : 2 * LB ^ 2 * stepsize1Root LB a b c d θ β α ^ 2 <
      2 * LB ^ 2 * stepsizeEta LB αMax ^ 2 := by
    rw [two_mul_sq_mul_stepsizeEta_sq hLB (hα.trans hαMax).le]
    exact lt_of_le_of_lt (two_mul_lb_sq_mul_stepsize1Root_sq_le hLB ha hb hc hd hθ hβ hα) hαMax
  have hsq' : stepsize1Root LB a b c d θ β α ^ 2 < stepsizeEta LB αMax ^ 2 :=
    lt_of_mul_lt_mul_left hsq (by positivity)
  nlinarith [stepsize1Root_pos hLB ha hb hc hd hθ hβ hα, stepsizeEta_nonneg LB αMax]

/-- Strict upper bound $\bar{\gamma} < \eta$ whenever $d > 0$, $a + b + c > 0$, and
$\alpha \le \alpha_{\max}$. -/
theorem stepsize1Root_lt_stepsizeEta_of_pos_coeff {LB a b c d θ β α αMax : ℝ}
    (hLB : 0 < LB) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 < d)
    (hθ : 2 ≤ θ) (hβ : 2 ≤ β) (hα : 0 < α) (hpos : 0 < a + b + c) (hαMax : α ≤ αMax) :
    stepsize1Root LB a b c d θ β α < stepsizeEta LB αMax := by
  set γ := stepsize1Root LB a b c d θ β α
  have hγ : 0 < γ := stepsize1Root_pos hLB ha hb hc hd.le hθ hβ hα
  have hroot : stepsize1AuxFun LB a b c d θ β α γ = 0 :=
    stepsize1AuxFun_stepsize1Root hLB ha hb hc hd.le hθ hβ hα
  rw [stepsize1AuxFun_apply] at hroot
  have h_extra_pos :
      0 < 2 * b * d ^ (θ - 2) * γ ^ θ + 2 * c * d ^ (β - 2) * γ ^ β + 2 * a * γ ^ 2 := by
    have ht1 : 0 ≤ 2 * b * d ^ (θ - 2) * γ ^ θ := by positivity
    have ht2 : 0 ≤ 2 * c * d ^ (β - 2) * γ ^ β := by positivity
    have ht3 : 0 ≤ 2 * a * γ ^ 2 := by positivity
    rcases lt_or_eq_of_le ha with ha_pos | rfl
    · have : 0 < 2 * a * γ ^ 2 := by positivity
      linarith
    · rcases lt_or_eq_of_le hb with hb_pos | rfl
      · have : 0 < 2 * b * d ^ (θ - 2) * γ ^ θ := by positivity
        linarith
      · have hc_pos : 0 < c := by linarith
        have : 0 < 2 * c * d ^ (β - 2) * γ ^ β := by positivity
        linarith
  have hsq : 2 * LB ^ 2 * γ ^ 2 < 2 * LB ^ 2 * stepsizeEta LB αMax ^ 2 := by
    rw [two_mul_sq_mul_stepsizeEta_sq hLB (hα.le.trans hαMax)]; linarith
  have hsq' : γ ^ 2 < stepsizeEta LB αMax ^ 2 := lt_of_mul_lt_mul_left hsq (by positivity)
  nlinarith [stepsizeEta_nonneg LB αMax]

/-- Boundary equality $\bar{\gamma} = \eta$ when $a = b = c = 0$ and $\alpha = \alpha_{\max}$. -/
theorem stepsize1Root_eq_stepsizeEta_of_zero_coeffs {LB αMax : ℝ} (d θ β : ℝ)
    (hLB : 0 < LB) (hαMax : 0 < αMax) :
    stepsize1Root LB 0 0 0 d θ β αMax = stepsizeEta LB αMax := by
  refine stepsize1Root_eq_of_unique_pos (stepsizeEta_pos hLB hαMax) ?_ ?_
  · rw [stepsize1AuxFun_apply]
    have hsq := two_mul_sq_mul_stepsizeEta_sq hLB hαMax.le; linarith
  · intro γ hγ hfγ
    rw [stepsize1AuxFun_apply] at hfγ
    have hsq : 2 * LB ^ 2 * γ ^ 2 = 2 * LB ^ 2 * stepsizeEta LB αMax ^ 2 := by
      rw [two_mul_sq_mul_stepsizeEta_sq hLB hαMax.le]; linarith
    have hsq' : γ ^ 2 = stepsizeEta LB αMax ^ 2 :=
      mul_left_cancel₀ (by positivity : 2 * LB ^ 2 ≠ 0) hsq
    nlinarith [stepsizeEta_pos hLB hαMax]

/-! ### Stepsize Choice 1 Lower Bound and Weak Minty Contraction Algebra -/

/-- Stepsize lower-bound constant
$\gamma_{\min} = \min\left\{\sigma,
  \sqrt{\alpha_{\min} / (2 (L_B^2 + R_1 + R_2 \eta^{\theta - 2} + R_3 \eta^{\beta - 2}))}\right\}$
with $\eta = \mathrm{stepsizeEta}(L_B, \alpha_{\max})$. -/
noncomputable def stepsize1MinBound (LB αMin σ R₁ R₂ R₃ θ β αMax : ℝ) : ℝ :=
  min σ (Real.sqrt (αMin / (2 * (LB ^ 2 + R₁ + R₂ * stepsizeEta LB αMax ^ (θ - 2) +
    R₃ * stepsizeEta LB αMax ^ (β - 2)))))

/-- Definitional unfolding of `stepsize1MinBound`. -/
theorem stepsize1MinBound_def (LB αMin σ R₁ R₂ R₃ θ β αMax : ℝ) :
    stepsize1MinBound LB αMin σ R₁ R₂ R₃ θ β αMax =
      min σ (Real.sqrt (αMin / (2 * (LB ^ 2 + R₁ + R₂ * stepsizeEta LB αMax ^ (θ - 2) +
        R₃ * stepsizeEta LB αMax ^ (β - 2))))) := by rfl

/-- Strict positivity of `stepsize1MinBound` when $L_B > 0$, $\alpha_{\min} > 0$, $\sigma > 0$, and
$R_1, R_2, R_3 \ge 0$. -/
theorem stepsize1MinBound_pos {LB αMin σ R₁ R₂ R₃ θ β αMax : ℝ}
    (hLB : 0 < LB) (hαMin : 0 < αMin) (hσ : 0 < σ)
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hR₃ : 0 ≤ R₃) :
    0 < stepsize1MinBound LB αMin σ R₁ R₂ R₃ θ β αMax := by
  rw [stepsize1MinBound_def]
  have hη := stepsizeEta_nonneg LB αMax
  have h1 := mul_nonneg hR₂ (Real.rpow_nonneg hη (θ - 2))
  have h2 := mul_nonneg hR₃ (Real.rpow_nonneg hη (β - 2))
  exact lt_min hσ (Real.sqrt_pos.mpr (div_pos hαMin (by positivity)))

/-- Direct lower bound on `stepsize1Root` without clamping by $\sigma$: when
$\alpha_{\min} \le \alpha \le \alpha_{\max}$, $a \le R_1$, $b d^{\theta - 2} \le R_2$, and
$c d^{\beta - 2} \le R_3$, the root $\bar{\gamma}$ is bounded below by the radical in
`stepsize1MinBound`. -/
theorem sqrt_div_le_stepsize1Root {LB αMin αMax a b c d R₁ R₂ R₃ θ β α : ℝ}
    (hLB : 0 < LB) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hθ : 2 ≤ θ) (hβ : 2 ≤ β) (hαMin : 0 < αMin) (hα₁ : αMin ≤ α) (hα₂ : α ≤ αMax)
    (hR₁ : a ≤ R₁) (hR₂ : b * d ^ (θ - 2) ≤ R₂) (hR₃ : c * d ^ (β - 2) ≤ R₃) :
    Real.sqrt (αMin / (2 * (LB ^ 2 + R₁ + R₂ * stepsizeEta LB αMax ^ (θ - 2) +
      R₃ * stepsizeEta LB αMax ^ (β - 2)))) ≤ stepsize1Root LB a b c d θ β α := by
  have hα : 0 < α := lt_of_lt_of_le hαMin hα₁
  set γ := stepsize1Root LB a b c d θ β α
  set η := stepsizeEta LB αMax
  have hγ : 0 < γ := stepsize1Root_pos hLB ha hb hc hd hθ hβ hα
  have hγη : γ ≤ η := stepsize1Root_le_stepsizeEta hLB ha hb hc hd hθ hβ hα hα₂
  have hroot : stepsize1AuxFun LB a b c d θ β α γ = 0 :=
    stepsize1AuxFun_stepsize1Root hLB ha hb hc hd hθ hβ hα
  rw [stepsize1AuxFun_apply] at hroot
  have hγθ : γ ^ θ = γ ^ 2 * γ ^ (θ - 2) := by rw [← Real.rpow_two]; exact rpow_split_mul hγ
  have hγβ : γ ^ β = γ ^ 2 * γ ^ (β - 2) := by rw [← Real.rpow_two]; exact rpow_split_mul hγ
  have hb_le : (b * d ^ (θ - 2)) * γ ^ (θ - 2) ≤ R₂ * η ^ (θ - 2) :=
    mul_le_mul hR₂ (Real.rpow_le_rpow hγ.le hγη (by linarith)) (by positivity)
      ((by positivity : 0 ≤ b * d ^ (θ - 2)).trans hR₂)
  have hc_le : (c * d ^ (β - 2)) * γ ^ (β - 2) ≤ R₃ * η ^ (β - 2) :=
    mul_le_mul hR₃ (Real.rpow_le_rpow hγ.le hγη (by linarith)) (by positivity)
      ((by positivity : 0 ≤ c * d ^ (β - 2)).trans hR₃)
  set D := 2 * (LB ^ 2 + R₁ + R₂ * η ^ (θ - 2) + R₃ * η ^ (β - 2))
  have hD_pos : 0 < D := by
    have hR₁0 : 0 ≤ R₁ := ha.trans hR₁
    have h1 := (by positivity : 0 ≤ (b * d ^ (θ - 2)) * γ ^ (θ - 2)).trans hb_le
    have h2 := (by positivity : 0 ≤ (c * d ^ (β - 2)) * γ ^ (β - 2)).trans hc_le
    positivity
  have hα_le : αMin ≤ D * γ ^ 2 := by
    have hsum : LB ^ 2 + a + (b * d ^ (θ - 2)) * γ ^ (θ - 2) + (c * d ^ (β - 2)) * γ ^ (β - 2) ≤
        LB ^ 2 + R₁ + R₂ * η ^ (θ - 2) + R₃ * η ^ (β - 2) := by linarith
    have hmul := mul_le_mul_of_nonneg_right hsum (by positivity : 0 ≤ 2 * γ ^ 2)
    rw [hγθ, hγβ] at hroot; linarith
  have hdiv : αMin / D ≤ γ ^ 2 := (div_le_iff₀ hD_pos).mpr (by linarith)
  simpa [Real.sqrt_sq hγ.le] using Real.sqrt_le_sqrt hdiv

/-- Lower bound `stepsize1MinBound ... ≤ min σ (stepsize1Root ...)` under bounded coefficient
envelopes $a \le R_1$, $b d^{\theta - 2} \le R_2$, $c d^{\beta - 2} \le R_3$, and
$\alpha_{\min} \le \alpha \le \alpha_{\max}$. -/
theorem stepsize1MinBound_le_stepsize1Root_min_sigma
    {LB αMin σ R₁ R₂ R₃ θ β αMax a b c d α : ℝ}
    (hLB : 0 < LB) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hθ : 2 ≤ θ) (hβ : 2 ≤ β) (hαMin : 0 < αMin) (hα₁ : αMin ≤ α) (hα₂ : α ≤ αMax)
    (hR₁ : a ≤ R₁) (hR₂ : b * d ^ (θ - 2) ≤ R₂) (hR₃ : c * d ^ (β - 2) ≤ R₃) :
    stepsize1MinBound LB αMin σ R₁ R₂ R₃ θ β αMax ≤ min σ (stepsize1Root LB a b c d θ β α) := by
  rw [stepsize1MinBound_def]
  exact min_le_min_left σ
    (sqrt_div_le_stepsize1Root hLB ha hb hc hd hθ hβ hαMin hα₁ hα₂ hR₁ hR₂ hR₃)

/-- Maximum admissible weak Minty parameter
$\rho_{\max} = \frac{2^{-3/2} \sqrt{\alpha_{\min}} (1 - \sqrt{\alpha_{\max}})}
  {(1 + \sqrt{\alpha_{\max}}) \sqrt{L_B^2 + R_a + R_b \eta^{\theta - 2} + R_c \eta^{\beta - 2}}}$
for convergence of AFBF under the weak Minty condition. -/
noncomputable def weakMintyRhoMax (LB αMin αMax Rₐ R_b R_c θ β : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(3 / 2 : ℝ)) * Real.sqrt αMin * (1 - Real.sqrt αMax) /
    ((1 + Real.sqrt αMax) *
      Real.sqrt (LB ^ 2 + Rₐ + R_b * stepsizeEta LB αMax ^ (θ - 2) +
        R_c * stepsizeEta LB αMax ^ (β - 2)))

/-- Definitional unfolding of `weakMintyRhoMax`. -/
theorem weakMintyRhoMax_def (LB αMin αMax Rₐ R_b R_c θ β : ℝ) :
    weakMintyRhoMax LB αMin αMax Rₐ R_b R_c θ β =
      (2 : ℝ) ^ (-(3 / 2 : ℝ)) * Real.sqrt αMin * (1 - Real.sqrt αMax) /
        ((1 + Real.sqrt αMax) *
          Real.sqrt (LB ^ 2 + Rₐ + R_b * stepsizeEta LB αMax ^ (θ - 2) +
            R_c * stepsizeEta LB αMax ^ (β - 2))) := by rfl

/-- Strict positivity of `weakMintyRhoMax` when $L_B > 0$, $\alpha_{\min} > 0$,
$0 \le \alpha_{\max} < 1$, and $R_a, R_b, R_c \ge 0$. -/
theorem weakMintyRhoMax_pos {LB αMin αMax Rₐ R_b R_c : ℝ} (θ β : ℝ)
    (hLB : 0 < LB) (hαMin : 0 < αMin) (hαMax₀ : 0 ≤ αMax) (hαMax₁ : αMax < 1)
    (hRₐ : 0 ≤ Rₐ) (hRb : 0 ≤ R_b) (hRc : 0 ≤ R_c) :
    0 < weakMintyRhoMax LB αMin αMax Rₐ R_b R_c θ β := by
  rw [weakMintyRhoMax_def]
  have hsqrt_lt : Real.sqrt αMax < 1 := by simpa using Real.sqrt_lt_sqrt hαMax₀ hαMax₁
  have h1sub : 0 < 1 - Real.sqrt αMax := sub_pos.mpr hsqrt_lt
  have h1add : 0 < 1 + Real.sqrt αMax := by linarith [Real.sqrt_nonneg αMax]
  have hη : 0 ≤ stepsizeEta LB αMax := stepsizeEta_nonneg LB αMax
  have ht1 : 0 ≤ R_b * stepsizeEta LB αMax ^ (θ - 2) := mul_nonneg hRb (Real.rpow_nonneg hη _)
  have ht2 : 0 ≤ R_c * stepsizeEta LB αMax ^ (β - 2) := mul_nonneg hRc (Real.rpow_nonneg hη _)
  have hS : 0 < LB ^ 2 + Rₐ + R_b * stepsizeEta LB αMax ^ (θ - 2) +
      R_c * stepsizeEta LB αMax ^ (β - 2) := by positivity
  have h2pow : 0 < (2 : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  positivity

/-- Exact algebraic identity relating `weakMintyRhoMax` to the stepsize lower-bound radical:
$\frac{2 \rho_{\max} (1 + \sqrt{\alpha_{\max}})}{1 - \sqrt{\alpha_{\max}}}
  = \sqrt{\frac{\alpha_{\min}}{2 (L_B^2 + R_a + R_b \eta^{\theta - 2} + R_c \eta^{\beta - 2})}}$. -/
theorem two_mul_weakMintyRhoMax_div_eq_sqrt {LB αMin αMax Rₐ R_b R_c θ β : ℝ}
    (hLB : 0 < LB) (hαMin : 0 ≤ αMin) (hαMax₀ : 0 ≤ αMax) (hαMax₁ : αMax < 1)
    (hRₐ : 0 ≤ Rₐ) (hRb : 0 ≤ R_b) (hRc : 0 ≤ R_c) :
    2 * weakMintyRhoMax LB αMin αMax Rₐ R_b R_c θ β * (1 + Real.sqrt αMax) /
        (1 - Real.sqrt αMax) =
      Real.sqrt (αMin / (2 * (LB ^ 2 + Rₐ + R_b * stepsizeEta LB αMax ^ (θ - 2) +
        R_c * stepsizeEta LB αMax ^ (β - 2)))) := by
  rw [weakMintyRhoMax_def]
  set S := LB ^ 2 + Rₐ + R_b * stepsizeEta LB αMax ^ (θ - 2) +
    R_c * stepsizeEta LB αMax ^ (β - 2)
  have hη := stepsizeEta_nonneg LB αMax
  have hS_pos : 0 < S := by
    have ht1 := mul_nonneg hRb (Real.rpow_nonneg hη (θ - 2))
    have ht2 := mul_nonneg hRc (Real.rpow_nonneg hη (β - 2))
    positivity
  have hsqrt_lt : Real.sqrt αMax < 1 := by simpa using Real.sqrt_lt_sqrt hαMax₀ hαMax₁
  have h1sub_ne : 1 - Real.sqrt αMax ≠ 0 := sub_ne_zero.mpr (ne_of_lt hsqrt_lt).symm
  have h1add_ne : 1 + Real.sqrt αMax ≠ 0 := by linarith [Real.sqrt_nonneg αMax]
  have h2pow : 2 * (2 : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / Real.sqrt 2 := by
    have h2 : (2 : ℝ) * (2 : ℝ) ^ (-(3 / 2 : ℝ)) =
        (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [Real.rpow_one]
    rw [h2, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show (1 : ℝ) + -(3 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_eq_rpow, one_div]
  have hsqrt_div : Real.sqrt (αMin / (2 * S)) = Real.sqrt αMin / (Real.sqrt 2 * Real.sqrt S) := by
    rw [Real.sqrt_div hαMin, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hsqrtS_ne : Real.sqrt S ≠ 0 := (Real.sqrt_pos.mpr hS_pos).ne'
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [hsqrt_div]
  calc 2 * ((2 : ℝ) ^ (-(3 / 2 : ℝ)) * Real.sqrt αMin * (1 - Real.sqrt αMax) /
          ((1 + Real.sqrt αMax) * Real.sqrt S)) * (1 + Real.sqrt αMax) / (1 - Real.sqrt αMax)
      = (2 * (2 : ℝ) ^ (-(3 / 2 : ℝ))) * Real.sqrt αMin / Real.sqrt S := by field_simp
    _ = (1 / Real.sqrt 2) * Real.sqrt αMin / Real.sqrt S := by rw [h2pow]
    _ = Real.sqrt αMin / (Real.sqrt 2 * Real.sqrt S) := by field_simp

private lemma two_mul_weakMintyRhoMax_div_le_gamma {LB αMin αMax Rₐ R_b R_c θ β α γ : ℝ}
    (hLB : 0 < LB) (hαMin : 0 < αMin) (hα₀ : 0 ≤ α) (hαMax : α ≤ αMax) (hαMax₁ : αMax < 1)
    (hRₐ : 0 ≤ Rₐ) (hRb : 0 ≤ R_b) (hRc : 0 ≤ R_c)
    (hγ : Real.sqrt (αMin / (2 * (LB ^ 2 + Rₐ + R_b * stepsizeEta LB αMax ^ (θ - 2) +
      R_c * stepsizeEta LB αMax ^ (β - 2)))) ≤ γ) :
    2 * weakMintyRhoMax LB αMin αMax Rₐ R_b R_c θ β * (1 + Real.sqrt α) /
        (1 - Real.sqrt α) ≤ γ := by
  have hαMax₀ : 0 ≤ αMax := hα₀.trans hαMax
  have hρ_pos := weakMintyRhoMax_pos θ β hLB hαMin hαMax₀ hαMax₁ hRₐ hRb hRc
  have hsqrt_le : Real.sqrt α ≤ Real.sqrt αMax := Real.sqrt_le_sqrt hαMax
  have hsqrt_lt : Real.sqrt αMax < 1 := by simpa using Real.sqrt_lt_sqrt hαMax₀ hαMax₁
  have h1subMax : 0 < 1 - Real.sqrt αMax := sub_pos.mpr hsqrt_lt
  have h1sub : 0 < 1 - Real.sqrt α := by linarith
  have hfrac : (1 + Real.sqrt α) / (1 - Real.sqrt α) ≤
      (1 + Real.sqrt αMax) / (1 - Real.sqrt αMax) := by
    rw [div_le_div_iff₀ h1sub h1subMax]; nlinarith
  calc 2 * weakMintyRhoMax LB αMin αMax Rₐ R_b R_c θ β * (1 + Real.sqrt α) / (1 - Real.sqrt α)
      ≤ 2 * weakMintyRhoMax LB αMin αMax Rₐ R_b R_c θ β * (1 + Real.sqrt αMax) /
          (1 - Real.sqrt αMax) := by
        rw [mul_div_assoc, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hfrac (by positivity)
    _ = Real.sqrt (αMin / (2 * (LB ^ 2 + Rₐ + R_b * stepsizeEta LB αMax ^ (θ - 2) +
          R_c * stepsizeEta LB αMax ^ (β - 2)))) :=
          two_mul_weakMintyRhoMax_div_eq_sqrt hLB hαMin.le hαMax₀ hαMax₁ hRₐ hRb hRc
    _ ≤ γ := hγ

private lemma weakMinty_contraction_margin_le {LB αMin αMax Rₐ R_b R_c θ β α γ ρ : ℝ}
    (hLB : 0 < LB) (hαMin : 0 < αMin) (hα₀ : 0 ≤ α) (hαMax : α ≤ αMax) (hαMax₁ : αMax < 1)
    (hRₐ : 0 ≤ Rₐ) (hRb : 0 ≤ R_b) (hRc : 0 ≤ R_c) (hρ₀ : 0 ≤ ρ)
    (hγ : Real.sqrt (αMin / (2 * (LB ^ 2 + Rₐ + R_b * stepsizeEta LB αMax ^ (θ - 2) +
      R_c * stepsizeEta LB αMax ^ (β - 2)))) ≤ γ) :
    (1 - ρ / weakMintyRhoMax LB αMin αMax Rₐ R_b R_c θ β) * (1 - α) ≤
      1 - α - 2 * γ⁻¹ * ρ * (1 + Real.sqrt α) ^ 2 := by
  set ρMax := weakMintyRhoMax LB αMin αMax Rₐ R_b R_c θ β
  have hρMax_pos := weakMintyRhoMax_pos θ β hLB hαMin (hα₀.trans hαMax) hαMax₁ hRₐ hRb hRc
  have hsqrt_lt : Real.sqrt α < 1 := lt_of_le_of_lt (Real.sqrt_le_sqrt hαMax)
    (by simpa using Real.sqrt_lt_sqrt (hα₀.trans hαMax) hαMax₁)
  have h1sub : 0 < 1 - Real.sqrt α := sub_pos.mpr hsqrt_lt
  have h1add : 0 < 1 + Real.sqrt α := by linarith [Real.sqrt_nonneg α]
  have hγ_bound := two_mul_weakMintyRhoMax_div_le_gamma hLB hαMin hα₀ hαMax hαMax₁ hRₐ hRb hRc hγ
  have hlo_pos : 0 < 2 * ρMax * (1 + Real.sqrt α) / (1 - Real.sqrt α) := by positivity
  have hinv_le : γ⁻¹ ≤ (1 - Real.sqrt α) / (2 * ρMax * (1 + Real.sqrt α)) := by
    rw [← inv_div]; exact inv_anti₀ hlo_pos hγ_bound
  have hterm : 2 * γ⁻¹ * ρ * (1 + Real.sqrt α) ^ 2 ≤ ρ / ρMax * (1 - α) := by
    calc 2 * γ⁻¹ * ρ * (1 + Real.sqrt α) ^ 2
        = γ⁻¹ * (2 * ρ * (1 + Real.sqrt α) ^ 2) := by ring
      _ ≤ ((1 - Real.sqrt α) / (2 * ρMax * (1 + Real.sqrt α))) *
            (2 * ρ * (1 + Real.sqrt α) ^ 2) := mul_le_mul_of_nonneg_right hinv_le (by positivity)
      _ = ρ / ρMax * ((1 - Real.sqrt α) * (1 + Real.sqrt α)) := by field_simp
      _ = ρ / ρMax * (1 - Real.sqrt α ^ 2) := by ring
      _ = ρ / ρMax * (1 - α) := by rw [Real.sq_sqrt hα₀]
  linarith

/-- Uniform weak Minty contraction margin lower bound: when $0 \le \rho \le \rho_{\max}$ and
$0 \le \alpha \le \alpha_{\max} < 1$,
$(1 - \rho / \rho_{\max}) (1 - \alpha_{\max}) \le
  1 - \alpha - 2 \gamma^{-1} \rho (1 + \sqrt{\alpha})^2$. -/
theorem weakMinty_contraction_margin_alphaMax_le {LB αMin αMax Rₐ R_b R_c θ β α γ ρ : ℝ}
    (hLB : 0 < LB) (hαMin : 0 < αMin) (hα₀ : 0 ≤ α) (hαMax : α ≤ αMax) (hαMax₁ : αMax < 1)
    (hRₐ : 0 ≤ Rₐ) (hRb : 0 ≤ R_b) (hRc : 0 ≤ R_c)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ weakMintyRhoMax LB αMin αMax Rₐ R_b R_c θ β)
    (hγ : Real.sqrt (αMin / (2 * (LB ^ 2 + Rₐ + R_b * stepsizeEta LB αMax ^ (θ - 2) +
      R_c * stepsizeEta LB αMax ^ (β - 2)))) ≤ γ) :
    (1 - ρ / weakMintyRhoMax LB αMin αMax Rₐ R_b R_c θ β) * (1 - αMax) ≤
      1 - α - 2 * γ⁻¹ * ρ * (1 + Real.sqrt α) ^ 2 := by
  have hρMax_pos := weakMintyRhoMax_pos θ β hLB hαMin (hα₀.trans hαMax) hαMax₁ hRₐ hRb hRc
  have hfac_nonneg : 0 ≤ 1 - ρ / weakMintyRhoMax LB αMin αMax Rₐ R_b R_c θ β :=
    sub_nonneg.mpr ((div_le_one hρMax_pos).mpr hρ₁)
  exact (mul_le_mul_of_nonneg_left (by linarith) hfac_nonneg).trans
    (weakMinty_contraction_margin_le hLB hαMin hα₀ hαMax hαMax₁ hRₐ hRb hRc hρ₀ hγ)

/-! ### Closed-Form QCQP Quartic Root and Fractional Cubic Reduction -/

/-- Closed-form quartic root for quadratically constrained quadratic programs ($c = 0$,
$\theta = 4$, $b > 0$, $d > 0$):
$\bar{\gamma} = \sqrt{\frac{\sqrt{(L_B^2 + a)^2 + 2 b d^2 \alpha} - (L_B^2 + a)}{2 b d^2}}$. -/
theorem stepsize1Root_qcqp_eq {LB a b d β α : ℝ}
    (hLB : 0 < LB) (ha : 0 ≤ a) (hb : 0 < b) (hd : 0 < d) (hα : 0 < α) :
    stepsize1Root LB a b 0 d 4 β α =
      Real.sqrt ((Real.sqrt ((LB ^ 2 + a) ^ 2 + 2 * b * d ^ 2 * α) - (LB ^ 2 + a)) /
        (2 * b * d ^ 2)) := by
  let A := LB ^ 2 + a
  let B := b * d ^ 2
  have hA_pos : 0 < A := by positivity
  have hB_pos : 0 < B := by positivity
  have hdisc_gt : A ^ 2 < A ^ 2 + 2 * B * α := by
    have : 0 < 2 * B * α := by positivity
    linarith
  have hsqrt_gt : A < Real.sqrt (A ^ 2 + 2 * B * α) := by
    have h := Real.sqrt_lt_sqrt (sq_nonneg A) hdisc_gt
    rwa [Real.sqrt_sq hA_pos.le] at h
  let η := (Real.sqrt ((LB ^ 2 + a) ^ 2 + 2 * b * d ^ 2 * α) - (LB ^ 2 + a)) / (2 * b * d ^ 2)
  have hη_eq : η = (Real.sqrt (A ^ 2 + 2 * B * α) - A) / (2 * B) := by
    dsimp only [η, A, B]
    rw [show (LB ^ 2 + a) ^ 2 + 2 * b * d ^ 2 * α = (LB ^ 2 + a) ^ 2 + 2 * (b * d ^ 2) * α
      by ring, show 2 * b * d ^ 2 = 2 * (b * d ^ 2) by ring]
  have hη_pos : 0 < η := by
    rw [hη_eq]
    exact div_pos (sub_pos.mpr hsqrt_gt) (by positivity)
  have hγ₀_pos : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη_pos
  have hd2 : d ^ ((4 : ℝ) - 2) = d ^ 2 := by
    have : (4 : ℝ) - 2 = (2 : ℝ) := by norm_num
    rw [this, Real.rpow_two]
  have hquad_η : 2 * B * η ^ 2 + 2 * A * η - α = 0 := by
    have h2B_ne : 2 * B ≠ 0 := by positivity
    have hlin : 2 * B * η + A = Real.sqrt (A ^ 2 + 2 * B * α) := by
      have : 2 * B * ((Real.sqrt (A ^ 2 + 2 * B * α) - A) / (2 * B)) =
          Real.sqrt (A ^ 2 + 2 * B * α) - A := mul_div_cancel₀ _ h2B_ne
      rw [hη_eq]; linarith
    have hsq : (2 * B * η + A) ^ 2 = A ^ 2 + 2 * B * α := by rw [hlin, Real.sq_sqrt (by positivity)]
    have hexp : 2 * B * (2 * B * η ^ 2 + 2 * A * η - α) =
        (2 * B * η + A) ^ 2 - (A ^ 2 + 2 * B * α) := by ring
    exact (mul_eq_zero.mp (by linarith : 2 * B * (2 * B * η ^ 2 + 2 * A * η - α) = 0)).resolve_left
      h2B_ne
  refine stepsize1Root_eq_of_unique_pos hγ₀_pos ?_ ?_
  · rw [stepsize1AuxFun_apply, hd2]
    have hγ2 : Real.sqrt η ^ 2 = η := Real.sq_sqrt hη_pos.le
    have hγ4 : Real.sqrt η ^ (4 : ℝ) = η ^ 2 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show Real.sqrt η ^ 4 = (Real.sqrt η ^ 2) ^ 2 by ring, hγ2]
    rw [hγ4, hγ2]; dsimp only [A, B] at hquad_η; linarith
  · intro γ hγ hfγ
    rw [stepsize1AuxFun_apply, hd2,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hfγ
    have hdiff : 2 * B * ((γ ^ 2) ^ 2 - η ^ 2) + 2 * A * (γ ^ 2 - η) = 0 := by
      dsimp only [A, B] at hquad_η ⊢; linarith
    have hγ2_eq : γ ^ 2 = η := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsq_lt := pow_lt_pow_left₀ hlt (sq_nonneg γ) (by norm_num : 2 ≠ 0); nlinarith
      · have hsq_gt := pow_lt_pow_left₀ hgt hη_pos.le (by norm_num : 2 ≠ 0); nlinarith
    have hγ0_sq : Real.sqrt η ^ 2 = η := Real.sq_sqrt hη_pos.le
    nlinarith

/-- Degenerate QCQP closed-form root when $b = 0$ and $c = 0$:
$\bar{\gamma} = \sqrt{\alpha / (2 (L_B^2 + a))}$. -/
theorem stepsize1Root_qcqp_zero_eq {LB a d β α : ℝ}
    (hLB : 0 < LB) (ha : 0 ≤ a) (hα : 0 < α) :
    stepsize1Root LB a 0 0 d 4 β α = Real.sqrt (α / (2 * (LB ^ 2 + a))) := by
  set γ₀ := Real.sqrt (α / (2 * (LB ^ 2 + a)))
  have hγ₀_pos : 0 < γ₀ := by positivity
  have hγ₀_sq : 2 * (LB ^ 2 + a) * γ₀ ^ 2 = α := by
    have hne : 2 * (LB ^ 2 + a) ≠ 0 := by positivity
    rw [Real.sq_sqrt (by positivity)]; field_simp
  refine stepsize1Root_eq_of_unique_pos hγ₀_pos ?_ ?_
  · rw [stepsize1AuxFun_apply]; linarith
  · intro γ hγ hfγ
    rw [stepsize1AuxFun_apply] at hfγ
    have hsq : γ ^ 2 = γ₀ ^ 2 :=
      mul_left_cancel₀ (by positivity : 2 * (LB ^ 2 + a) ≠ 0) (by linarith)
    nlinarith

private lemma stepsize1AuxFun_quadFrac_eq (LB a b c d α γ : ℝ) :
    stepsize1AuxFun LB a b c d 4 6 α γ =
      2 * (c * d ^ 4 * (γ ^ 2) ^ 3 + b * d ^ 2 * (γ ^ 2) ^ 2 + (a + LB ^ 2) * γ ^ 2 - α / 2) := by
  rw [stepsize1AuxFun_apply, show (4 : ℝ) - 2 = ((2 : ℕ) : ℝ) by norm_num,
    show (6 : ℝ) - 2 = ((4 : ℕ) : ℝ) by norm_num,
    show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num]
  simp only [Real.rpow_natCast]; ring

/-- Cubic reduction of the stepsize equation for quadratic-over-linear fractional programs
($\theta = 4$, $\beta = 6$): $\gamma = \bar{\gamma}$ if and only if $\gamma > 0$ and
$\eta = \gamma^2$ solves $c d^4 \eta^3 + b d^2 \eta^2 + (a + L_B^2) \eta - \alpha / 2 = 0$. -/
theorem stepsize1Root_quadFrac_iff_cubic {LB a b c d α γ : ℝ}
    (hLB : 0 < LB) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hα : 0 < α) :
    γ = stepsize1Root LB a b c d 4 6 α ↔
      0 < γ ∧ c * d ^ 4 * (γ ^ 2) ^ 3 + b * d ^ 2 * (γ ^ 2) ^ 2 +
        (a + LB ^ 2) * γ ^ 2 - α / 2 = 0 := by
  have hθ : (2 : ℝ) ≤ 4 := by norm_num
  have hβ : (2 : ℝ) ≤ 6 := by norm_num
  constructor
  · rintro rfl
    have hpos := stepsize1Root_pos hLB ha hb hc hd hθ hβ hα
    have hroot := stepsize1AuxFun_stepsize1Root hLB ha hb hc hd hθ hβ hα
    rw [stepsize1AuxFun_quadFrac_eq] at hroot; exact ⟨hpos, by linarith⟩
  · rintro ⟨hγ, hcub⟩
    rw [stepsize1Root_eq_iff hLB ha hb hc hd hθ hβ hα hγ, stepsize1AuxFun_quadFrac_eq]; linarith

/-- Existence and uniqueness of the positive root $\eta > 0$ of the reduced cubic
$c d^4 \eta^3 + b d^2 \eta^2 + (a + L_B^2) \eta - \alpha / 2 = 0$ for $\theta = 4$, $\beta = 6$. -/
theorem existsUnique_pos_quadFrac_cubic {LB a b c d α : ℝ}
    (hLB : 0 < LB) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hα : 0 < α) :
    ∃! η : ℝ, 0 < η ∧
      c * d ^ 4 * η ^ 3 + b * d ^ 2 * η ^ 2 + (a + LB ^ 2) * η - α / 2 = 0 := by
  set γ₀ := stepsize1Root LB a b c d 4 6 α
  obtain ⟨hγ₀_pos, hcub₀⟩ := (stepsize1Root_quadFrac_iff_cubic hLB ha hb hc hd hα).mp rfl
  refine ⟨γ₀ ^ 2, ⟨sq_pos_of_pos hγ₀_pos, hcub₀⟩, ?_⟩
  rintro η ⟨hη_pos, hcub⟩
  have hsqrt_pos := Real.sqrt_pos.mpr hη_pos
  have hsqrt_sq : Real.sqrt η ^ 2 = η := Real.sq_sqrt hη_pos.le
  have hsqrt_eq : Real.sqrt η = γ₀ :=
    (stepsize1Root_quadFrac_iff_cubic hLB ha hb hc hd hα).mpr ⟨hsqrt_pos, by rwa [hsqrt_sq]⟩
  calc η = Real.sqrt η ^ 2 := hsqrt_sq.symm
    _ = γ₀ ^ 2 := by rw [hsqrt_eq]

/-- Recovery of `stepsize1Root LB a b c d 4 6 α` as $\sqrt{\eta}$ from the positive root $\eta > 0$
of the reduced cubic equation. -/
theorem stepsize1Root_quadFrac_eq_sqrt {LB a b c d α η : ℝ}
    (hLB : 0 < LB) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hα : 0 < α)
    (hη : 0 < η)
    (hcub : c * d ^ 4 * η ^ 3 + b * d ^ 2 * η ^ 2 + (a + LB ^ 2) * η - α / 2 = 0) :
    stepsize1Root LB a b c d 4 6 α = Real.sqrt η := by
  symm; rw [stepsize1Root_quadFrac_iff_cubic hLB ha hb hc hd hα]
  refine ⟨Real.sqrt_pos.mpr hη, ?_⟩; rwa [Real.sq_sqrt hη.le]

end StepsizeChoice1

end Papers.arxiv_2503_01070
