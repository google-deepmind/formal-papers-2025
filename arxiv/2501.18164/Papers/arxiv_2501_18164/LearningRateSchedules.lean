module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kanata Oowada, Hideaki Iiduka, "Faster
   Convergence of Riemannian Stochastic Gradient Descent with Increasing Batch Size",
   arXiv:2501.18164 (v6), https://arxiv.org/abs/2501.18164. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Learning-Rate Schedules and Summation Bounds for RSGD

Formalization of all constant, decaying, and warm-up learning-rate schedules (equations (1)–(4) and
(7)–(8) in Section 3) and all learning-rate summation bounds from Appendix D.2, D.4, and D.5 of
Kanata Oowada and Hideaki Iiduka, *Faster Convergence of Riemannian Stochastic Gradient Descent
with Increasing Batch Size*, `arXiv:2501.18164v6`, proved under standard Lean axioms:

1. **Constant and decaying learning-rate schedules (1)–(4)**:
   * `constLR` (eq. (1)): $\eta_t = \eta_{\max}$.
   * `diminishingLR` (eq. (2)): $\eta_t = \eta_{\max} / \sqrt{t + 1}$.
   * `cosineAnnealingLR` (eq. (3)):
     $\eta_t = \eta_{\min} + \frac{\eta_{\max} - \eta_{\min}}{2} (1 + \cos(\frac{t}{T}\pi))$.
   * `polyDecayLR` (eq. (4)):
     $\eta_t = \eta_{\min} + (\eta_{\max} - \eta_{\min})(1 - \frac{t}{T})^p$.
2. **Warm-up growth schedules (7)–(8) and shifted decay schedules on $[T_w, T)$**:
   * `expGrowthLR` (eq. (7)): $\eta_t = \eta_0 \delta^{\lfloor t / K' \rfloor}$.
   * `polyGrowthLR` (eq. (8)):
     $\eta_t = (s \lfloor t / K' \rfloor + \eta_0)^q$.
   * `warmupSchedule`, `cosineAnnealingDecayFrom`, `polyDecayFrom`, and monotonicity/range bounds
     `monotone_expGrowthLR`, `expGrowthLR_bounds_of_lt`, `monotone_polyGrowthLR`, and
     `polyGrowthLR_bounds_of_lt`.
3. **Range, monotonicity, and summation bounds for learning rates (Appendix D.2, D.4, D.5)**:
   * Lower bounds on $\sum_{t=0}^{T-1} \eta_t$ and $\sum_{t=T_w}^{T-1} \eta_t$ for constant,
     diminishing, cosine annealing, and polynomial decay learning rates.
   * Upper bounds on $\sum_{t=0}^{T-1} \eta_t^2$ and $\sum_{t=T_w}^{T-1} \eta_t^2$ (including
     harmonic-logarithmic bounds for diminishing LR, reflection pairing for cosine annealing, and
     Riemann-sum bounds for polynomial decay).

## Main declarations

* `Papers.arxiv_2501_18164.constLR`,
  `Papers.arxiv_2501_18164.diminishingLR`,
  `Papers.arxiv_2501_18164.cosineAnnealingLR`,
  `Papers.arxiv_2501_18164.polyDecayLR`
* `Papers.arxiv_2501_18164.expGrowthLR`,
  `Papers.arxiv_2501_18164.polyGrowthLR`,
  `Papers.arxiv_2501_18164.warmupSchedule`,
  `Papers.arxiv_2501_18164.cosineAnnealingDecayFrom`,
  `Papers.arxiv_2501_18164.polyDecayFrom`
* `Papers.arxiv_2501_18164.le_sum_range_diminishingLR`,
  `Papers.arxiv_2501_18164.le_sum_Ico_diminishingLR`,
  `Papers.arxiv_2501_18164.sum_range_diminishingLR_sq_le`,
  `Papers.arxiv_2501_18164.sum_Ico_diminishingLR_sq_le`
* `Papers.arxiv_2501_18164.sum_range_cos_div_mul_pi`,
  `Papers.arxiv_2501_18164.le_sum_range_cosineAnnealingLR`,
  `Papers.arxiv_2501_18164.sum_range_cosineAnnealingLR_sq_le`
* `Papers.arxiv_2501_18164.le_sum_range_one_sub_div_rpow`,
  `Papers.arxiv_2501_18164.sum_range_one_sub_div_rpow_le`,
  `Papers.arxiv_2501_18164.le_sum_range_polyDecayLR`,
  `Papers.arxiv_2501_18164.sum_range_polyDecayLR_sq_le`,
  `Papers.arxiv_2501_18164.sum_range_polyDecayLR_sq_le_refined`

## Source correspondence

* Section 3.1 (`main.tex:137–188`), equations (1)–(4):
  `constLR`, `diminishingLR`, `cosineAnnealingLR`, `polyDecayLR`.
* Section 3.3 (`main.tex:217–232`), equations (7)–(8):
  `expGrowthLR`, `polyGrowthLR`, `warmupSchedule`, `cosineAnnealingDecayFrom`, `polyDecayFrom`.
* Appendix D.2 (`main.tex:659`), D.4 (`main.tex:903`), and D.5 (`main.tex:1100`):
  learning-rate summation bounds on `[0, T)` and `[T_w, T)`.

## Formalization notes

* In Appendix D.2 (`arXiv:2501.18164v6`, `main.tex:767–768`), the intermediate
  display for $\sum_{t=0}^{T-1} \eta_t^2$ under polynomial decay writes $\eta_{\min} T$ for the
  constant-squared term instead of $\eta_{\min}^2 T$ (disproved under strict
  $0 < \eta_{\min} < \eta_{\max}$ in `appendixD2_polyDecayLR_sq_sum_counterexample`); both the
  uniform upper bound $\sum_{t=0}^{T-1} \eta_t^2 \leq \eta_{\max}^2 T$ (used in Appendix D.3 line
  834, D.4 line 999, and D.5 line 1163) and the repaired refined Riemann-sum upper bound with
  $\eta_{\min}^2$ are proved below (`sum_range_polyDecayLR_sq_le` and
  `sum_range_polyDecayLR_sq_le_refined`). See `README.md#formalization-notes`.
-/

public section

open Finset Filter Function Real Set
open scoped BigOperators Topology

noncomputable section

namespace Papers.arxiv_2501_18164

/-! ### 1. Learning-Rate Schedules (1)–(4) and Warm-Up Schedules (7)–(8) -/

/-- Constant learning-rate schedule $\eta_t = \eta_{\max}$. -/
def constLR (η_max : ℝ) (_ : ℕ) : ℝ :=
  η_max

/-- Evaluation of `constLR`. -/
@[simp, grind =]
theorem constLR_apply (η_max : ℝ) (t : ℕ) :
    constLR η_max t = η_max := by
  unfold constLR; rfl

/-- Diminishing learning-rate schedule $\eta_t = \eta_{\max} / \sqrt{t + 1}$. -/
def diminishingLR (η_max : ℝ) (t : ℕ) : ℝ :=
  η_max / Real.sqrt ((t : ℝ) + 1)

/-- Evaluation of `diminishingLR`. -/
@[simp, grind =]
theorem diminishingLR_apply (η_max : ℝ) (t : ℕ) :
    diminishingLR η_max t = η_max / Real.sqrt ((t : ℝ) + 1) := by
  unfold diminishingLR; rfl

/-- Cosine annealing learning-rate schedule
$\eta_t = \eta_{\min} + \frac{\eta_{\max} - \eta_{\min}}{2} (1 + \cos(\frac{t}{T}\pi))$. -/
def cosineAnnealingLR (η_min η_max : ℝ) (T t : ℕ) : ℝ :=
  η_min + ((η_max - η_min) / 2) * (1 + Real.cos (((t : ℝ) / (T : ℝ)) * Real.pi))

/-- Evaluation of `cosineAnnealingLR`. -/
@[simp, grind =]
theorem cosineAnnealingLR_apply (η_min η_max : ℝ) (T t : ℕ) :
    cosineAnnealingLR η_min η_max T t =
      η_min + ((η_max - η_min) / 2) * (1 + Real.cos (((t : ℝ) / (T : ℝ)) * Real.pi)) := by
  unfold cosineAnnealingLR; rfl

/-- Polynomial decay learning-rate schedule
$\eta_t = \eta_{\min} + (\eta_{\max} - \eta_{\min})(1 - \frac{t}{T})^p$. -/
def polyDecayLR (η_min η_max p : ℝ) (T t : ℕ) : ℝ :=
  η_min + (η_max - η_min) * (1 - (t : ℝ) / (T : ℝ)) ^ p

/-- Evaluation of `polyDecayLR`. -/
@[simp, grind =]
theorem polyDecayLR_apply (η_min η_max p : ℝ) (T t : ℕ) :
    polyDecayLR η_min η_max p T t =
      η_min + (η_max - η_min) * (1 - (t : ℝ) / (T : ℝ)) ^ p := by
  unfold polyDecayLR; rfl

/-- Exponential growth warm-up learning-rate schedule
$\eta_t = \eta_0 \delta^{\lfloor t / K' \rfloor}$. -/
def expGrowthLR (η₀ δ : ℝ) (K' t : ℕ) : ℝ :=
  η₀ * δ ^ (t / K')

/-- Evaluation of `expGrowthLR`. -/
@[simp, grind =]
theorem expGrowthLR_apply (η₀ δ : ℝ) (K' t : ℕ) :
    expGrowthLR η₀ δ K' t = η₀ * δ ^ (t / K') := by
  unfold expGrowthLR; rfl

/-- Polynomial growth warm-up learning-rate schedule
$\eta_t = (s \lfloor t / K' \rfloor + \eta_0)^q$. -/
def polyGrowthLR (s η₀ q : ℝ) (K' t : ℕ) : ℝ :=
  (s * ((t / K' : ℕ) : ℝ) + η₀) ^ q

/-- Evaluation of `polyGrowthLR`. -/
@[simp, grind =]
theorem polyGrowthLR_apply (s η₀ q : ℝ) (K' t : ℕ) :
    polyGrowthLR s η₀ q K' t = (s * ((t / K' : ℕ) : ℝ) + η₀) ^ q := by
  unfold polyGrowthLR; rfl

/-- Piecewise warm-up schedule using `η_warm` for `t < T_w` and `η_decay` for `t ≥ T_w`. -/
def warmupSchedule (η_warm η_decay : ℕ → ℝ) (T_w t : ℕ) : ℝ :=
  if t < T_w then η_warm t else η_decay t

/-- Evaluation of `warmupSchedule` in the warm-up phase `t < T_w`. -/
@[simp]
theorem warmupSchedule_of_lt (η_warm η_decay : ℕ → ℝ) {T_w t : ℕ} (ht : t < T_w) :
    warmupSchedule η_warm η_decay T_w t = η_warm t := by
  unfold warmupSchedule
  split_ifs
  rfl

/-- Evaluation of `warmupSchedule` in the decay phase `T_w ≤ t`. -/
@[simp]
theorem warmupSchedule_of_le (η_warm η_decay : ℕ → ℝ) {T_w t : ℕ} (ht : T_w ≤ t) :
    warmupSchedule η_warm η_decay T_w t = η_decay t := by
  have hnot : ¬ t < T_w := not_lt.mpr ht
  unfold warmupSchedule
  split_ifs
  rfl

/-- Shifted cosine annealing learning-rate schedule on the post-warm-up window `[T_w, T)`:
$\eta_t = \eta_{\min} + \frac{\eta_{\max} - \eta_{\min}}{2}
(1 + \cos(\frac{t - T_w}{T - T_w}\pi))$. -/
def cosineAnnealingDecayFrom (η_min η_max : ℝ) (T_w T t : ℕ) : ℝ :=
  η_min +
    ((η_max - η_min) / 2) *
      (1 + Real.cos ((((t - T_w : ℕ) : ℝ) / ((T - T_w : ℕ) : ℝ)) * Real.pi))

/-- Shifted cosine annealing on `[T_w, T)` is `cosineAnnealingLR` with horizon `T - T_w` and
shifted step `t - T_w`. -/
theorem cosineAnnealingDecayFrom_eq (η_min η_max : ℝ) (T_w T t : ℕ) :
    cosineAnnealingDecayFrom η_min η_max T_w T t =
      cosineAnnealingLR η_min η_max (T - T_w) (t - T_w) := by
  unfold cosineAnnealingDecayFrom cosineAnnealingLR; rfl

/-- Shifted polynomial decay learning-rate schedule on the post-warm-up window `[T_w, T)`:
$\eta_t = \eta_{\min} + (\eta_{\max} - \eta_{\min})(1 - \frac{t - T_w}{T - T_w})^p$. -/
def polyDecayFrom (η_min η_max p : ℝ) (T_w T t : ℕ) : ℝ :=
  η_min + (η_max - η_min) * (1 - ((t - T_w : ℕ) : ℝ) / ((T - T_w : ℕ) : ℝ)) ^ p

/-- Shifted polynomial decay on `[T_w, T)` is `polyDecayLR` with horizon `T - T_w` and shifted step
`t - T_w`. -/
theorem polyDecayFrom_eq (η_min η_max p : ℝ) (T_w T t : ℕ) :
    polyDecayFrom η_min η_max p T_w T t =
      polyDecayLR η_min η_max p (T - T_w) (t - T_w) := by
  unfold polyDecayFrom polyDecayLR; rfl

/-! ### 2. Learning-Rate Range, Monotonicity, and Summation Bounds -/

section LearningRateBounds

/-! #### 2.1 Range and Monotonicity of Learning-Rate Schedules -/

/-- Bounds for `constLR`: `0 ≤ constLR η_max t ≤ η_max` when `0 ≤ η_max`. -/
theorem constLR_bounds {η_max : ℝ} (hη : 0 ≤ η_max) (t : ℕ) :
    0 ≤ constLR η_max t ∧ constLR η_max t ≤ η_max :=
  ⟨hη, le_rfl⟩

/-- Bounds for `diminishingLR`: `0 ≤ diminishingLR η_max t ≤ η_max` when `0 ≤ η_max`. -/
theorem diminishingLR_bounds {η_max : ℝ} (hη : 0 ≤ η_max) (t : ℕ) :
    0 ≤ diminishingLR η_max t ∧ diminishingLR η_max t ≤ η_max := by
  have h1 : (1 : ℝ) ≤ Real.sqrt ((t : ℝ) + 1) :=
    Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) t])
  exact ⟨div_nonneg hη (Real.sqrt_nonneg _), div_le_self hη h1⟩

/-- `diminishingLR η_max` is antitone when `0 ≤ η_max`. -/
theorem antitone_diminishingLR {η_max : ℝ} (hη : 0 ≤ η_max) :
    Antitone (diminishingLR η_max) := by
  intro t₁ t₂ ht
  simp only [diminishingLR]
  have h1 : (0 : ℝ) < Real.sqrt ((t₁ : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have h2 : Real.sqrt ((t₁ : ℝ) + 1) ≤ Real.sqrt ((t₂ : ℝ) + 1) :=
    Real.sqrt_le_sqrt (by gcongr)
  exact div_le_div_of_nonneg_left hη h1 h2

/-- Bounds for `cosineAnnealingLR`: `η_min ≤ cosineAnnealingLR η_min η_max T t ≤ η_max` when
`η_min ≤ η_max`. -/
theorem cosineAnnealingLR_mem_Icc {η_min η_max : ℝ} (hη : η_min ≤ η_max) (T t : ℕ) :
    η_min ≤ cosineAnnealingLR η_min η_max T t ∧
      cosineAnnealingLR η_min η_max T t ≤ η_max := by
  simp only [cosineAnnealingLR]
  have hcos_ge : -1 ≤ Real.cos (((t : ℝ) / (T : ℝ)) * Real.pi) := Real.neg_one_le_cos _
  have hcos_le : Real.cos (((t : ℝ) / (T : ℝ)) * Real.pi) ≤ 1 := Real.cos_le_one _
  constructor <;> nlinarith

/-- Nonnegativity and upper bound `0 ≤ cosineAnnealingLR η_min η_max T t ≤ η_max` when
`0 ≤ η_min ≤ η_max`. -/
theorem cosineAnnealingLR_bounds {η_min η_max : ℝ} (hmin : 0 ≤ η_min) (hη : η_min ≤ η_max)
    (T t : ℕ) :
    0 ≤ cosineAnnealingLR η_min η_max T t ∧
      cosineAnnealingLR η_min η_max T t ≤ η_max :=
  ⟨hmin.trans (cosineAnnealingLR_mem_Icc hη T t).1, (cosineAnnealingLR_mem_Icc hη T t).2⟩

/-- Bounds for `cosineAnnealingDecayFrom`:
`0 ≤ cosineAnnealingDecayFrom η_min η_max T_w T t ≤ η_max` when `0 ≤ η_min ≤ η_max`. -/
theorem cosineAnnealingDecayFrom_bounds {η_min η_max : ℝ} (hmin : 0 ≤ η_min) (hη : η_min ≤ η_max)
    (T_w T t : ℕ) :
    0 ≤ cosineAnnealingDecayFrom η_min η_max T_w T t ∧
      cosineAnnealingDecayFrom η_min η_max T_w T t ≤ η_max :=
  cosineAnnealingLR_bounds hmin hη (T - T_w) (t - T_w)

/-- Bounds for `polyDecayLR`: for `t ≤ T`, `0 ≤ p`, and `η_min ≤ η_max`,
`η_min ≤ polyDecayLR η_min η_max p T t ≤ η_max`. -/
theorem polyDecayLR_mem_Icc {η_min η_max p : ℝ} (hη : η_min ≤ η_max) (hp : 0 ≤ p)
    {T t : ℕ} (ht : t ≤ T) :
    η_min ≤ polyDecayLR η_min η_max p T t ∧ polyDecayLR η_min η_max p T t ≤ η_max := by
  simp only [polyDecayLR]
  have hdiv_le : (t : ℝ) / (T : ℝ) ≤ 1 := by
    rcases eq_or_lt_of_le (Nat.zero_le T) with rfl | hT
    · simp
    · exact (div_le_one (Nat.cast_pos.mpr hT)).mpr (by exact_mod_cast ht)
  have h1_nn : 0 ≤ 1 - (t : ℝ) / (T : ℝ) := sub_nonneg.mpr hdiv_le
  have h1_le : 1 - (t : ℝ) / (T : ℝ) ≤ 1 := sub_le_self 1 (by positivity)
  have hrpow_nn : 0 ≤ (1 - (t : ℝ) / (T : ℝ)) ^ p := Real.rpow_nonneg h1_nn p
  have hrpow_le : (1 - (t : ℝ) / (T : ℝ)) ^ p ≤ 1 := Real.rpow_le_one h1_nn h1_le hp
  constructor <;> nlinarith

/-- Nonnegativity and upper bound `0 ≤ polyDecayLR η_min η_max p T t ≤ η_max` when
`0 ≤ η_min ≤ η_max`, `0 ≤ p`, and `t ≤ T`. -/
theorem polyDecayLR_bounds {η_min η_max p : ℝ} (hmin : 0 ≤ η_min) (hη : η_min ≤ η_max)
    (hp : 0 ≤ p) {T t : ℕ} (ht : t ≤ T) :
    0 ≤ polyDecayLR η_min η_max p T t ∧ polyDecayLR η_min η_max p T t ≤ η_max :=
  ⟨hmin.trans (polyDecayLR_mem_Icc hη hp ht).1, (polyDecayLR_mem_Icc hη hp ht).2⟩

/-- Bounds for `polyDecayFrom` on `t ≤ T`: `0 ≤ polyDecayFrom η_min η_max p T_w T t ≤ η_max`
when `0 ≤ η_min ≤ η_max` and `0 ≤ p`. -/
theorem polyDecayFrom_bounds {η_min η_max p : ℝ} (hmin : 0 ≤ η_min) (hη : η_min ≤ η_max)
    (hp : 0 ≤ p) (T_w : ℕ) {T t : ℕ} (ht : t ≤ T) :
    0 ≤ polyDecayFrom η_min η_max p T_w T t ∧ polyDecayFrom η_min η_max p T_w T t ≤ η_max :=
  polyDecayLR_bounds hmin hη hp (Nat.sub_le_sub_right ht T_w)

/-- Monotonicity of `expGrowthLR η₀ δ K'` when `0 ≤ η₀` and `1 ≤ δ`. -/
theorem monotone_expGrowthLR {η₀ δ : ℝ} (hη₀ : 0 ≤ η₀) (hδ : 1 ≤ δ) (K' : ℕ) :
    Monotone (expGrowthLR η₀ δ K') := by
  intro t₁ t₂ ht
  simp only [expGrowthLR_apply]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hδ (Nat.div_le_div_right ht)) hη₀

/-- Range bounds `0 ≤ expGrowthLR η₀ δ K' t ≤ η_max` for `t < T_w` when `0 ≤ η₀`, `1 ≤ δ`, and
`expGrowthLR η₀ δ K' (T_w - 1) ≤ η_max`. -/
theorem expGrowthLR_bounds_of_lt {η₀ δ η_max : ℝ} {K' T_w : ℕ}
    (hη₀ : 0 ≤ η₀) (hδ : 1 ≤ δ) (hmax : expGrowthLR η₀ δ K' (T_w - 1) ≤ η_max) :
    ∀ t < T_w, 0 ≤ expGrowthLR η₀ δ K' t ∧ expGrowthLR η₀ δ K' t ≤ η_max := by
  intro t ht
  have h0 : 0 ≤ expGrowthLR η₀ δ K' t := by
    simp only [expGrowthLR_apply]
    positivity
  have hle : t ≤ T_w - 1 := Nat.le_sub_one_of_lt ht
  exact ⟨h0, (monotone_expGrowthLR hη₀ hδ K' hle).trans hmax⟩

/-- Monotonicity of `polyGrowthLR s η₀ q K'` when `0 ≤ s`, `0 ≤ η₀`, and `0 ≤ q`. -/
theorem monotone_polyGrowthLR {s η₀ q : ℝ} (hs : 0 ≤ s) (hη₀ : 0 ≤ η₀) (hq : 0 ≤ q) (K' : ℕ) :
    Monotone (polyGrowthLR s η₀ q K') := by
  intro t₁ t₂ ht
  simp only [polyGrowthLR_apply]
  have hdiv : ((t₁ / K' : ℕ) : ℝ) ≤ ((t₂ / K' : ℕ) : ℝ) := by
    exact_mod_cast Nat.div_le_div_right ht
  have hbase_nn : 0 ≤ s * ((t₁ / K' : ℕ) : ℝ) + η₀ := by positivity
  have hbase_le : s * ((t₁ / K' : ℕ) : ℝ) + η₀ ≤ s * ((t₂ / K' : ℕ) : ℝ) + η₀ := by
    linarith [mul_le_mul_of_nonneg_left hdiv hs]
  exact Real.rpow_le_rpow hbase_nn hbase_le hq

/-- Range bounds `0 ≤ polyGrowthLR s η₀ q K' t ≤ exp (q * log ...)` bounded by `η_max` for
`t < T_w` when `0 ≤ s`, `0 ≤ η₀`, `0 ≤ q`, and `polyGrowthLR s η₀ q K' (T_w - 1) ≤ η_max`. -/
theorem polyGrowthLR_bounds_of_lt {s η₀ q η_max : ℝ} {K' T_w : ℕ}
    (hs : 0 ≤ s) (hη₀ : 0 ≤ η₀) (hq : 0 ≤ q)
    (hmax : polyGrowthLR s η₀ q K' (T_w - 1) ≤ η_max) :
    ∀ t < T_w, 0 ≤ polyGrowthLR s η₀ q K' t ∧ polyGrowthLR s η₀ q K' t ≤ η_max := by
  intro t ht
  have h0 : 0 ≤ polyGrowthLR s η₀ q K' t := by
    simp only [polyGrowthLR_apply]
    exact Real.rpow_nonneg (by positivity) q
  have hle : t ≤ T_w - 1 := Nat.le_sub_one_of_lt ht
  exact ⟨h0, (monotone_polyGrowthLR hs hη₀ hq K' hle).trans hmax⟩

/-- If both the warm-up and decay parts lie in `[0, η_max]`, then `warmupSchedule` lies in
`[0, η_max]` on `[0, T)`. -/
theorem warmupSchedule_bounds {η_warm η_decay : ℕ → ℝ} {η_max : ℝ} {T_w T : ℕ}
    (hwarm : ∀ t < T_w, 0 ≤ η_warm t ∧ η_warm t ≤ η_max)
    (hdecay : ∀ t ∈ Finset.Ico T_w T, 0 ≤ η_decay t ∧ η_decay t ≤ η_max) :
    ∀ t < T, 0 ≤ warmupSchedule η_warm η_decay T_w t ∧
      warmupSchedule η_warm η_decay T_w t ≤ η_max := by
  intro t ht
  by_cases htw : t < T_w
  · rw [warmupSchedule_of_lt _ _ htw]
    exact hwarm t htw
  · rw [warmupSchedule_of_le _ _ (not_lt.mp htw)]
    exact hdecay t (Finset.mem_Ico.mpr ⟨not_lt.mp htw, ht⟩)

/-- On the post-warm-up window `[T_w, T)`, the sum of `warmupSchedule η_warm η_decay T_w` equals
the sum of `η_decay`. -/
@[simp]
theorem sum_Ico_warmupSchedule (η_warm η_decay : ℕ → ℝ) (T_w T : ℕ) :
    (∑ t ∈ Finset.Ico T_w T, warmupSchedule η_warm η_decay T_w t) =
      ∑ t ∈ Finset.Ico T_w T, η_decay t :=
  Finset.sum_congr rfl fun _ ht ↦ warmupSchedule_of_le _ _ (Finset.mem_Ico.mp ht).1

/-- On the post-warm-up window `[T_w, T)`, the weighted squared sum of
`warmupSchedule η_warm η_decay T_w` equals the weighted squared sum of `η_decay`. -/
@[simp]
theorem sum_Ico_warmupSchedule_sq_mul (η_warm η_decay : ℕ → ℝ) (w : ℕ → ℝ) (T_w T : ℕ) :
    (∑ t ∈ Finset.Ico T_w T, (warmupSchedule η_warm η_decay T_w t) ^ 2 * w t) =
      ∑ t ∈ Finset.Ico T_w T, (η_decay t) ^ 2 * w t :=
  Finset.sum_congr rfl fun _ ht ↦ by rw [warmupSchedule_of_le _ _ (Finset.mem_Ico.mp ht).1]

/-! #### 2.2 Constant Learning-Rate Sums -/

/-- Exact sum of `constLR` over `Finset.range T`. -/
theorem sum_range_constLR (η_max : ℝ) (T : ℕ) :
    (∑ t ∈ Finset.range T, constLR η_max t) = η_max * (T : ℝ) := by
  simp [constLR, mul_comm]

/-- Exact sum of `constLR` over `Finset.Ico T_w T`. -/
theorem sum_Ico_constLR (η_max : ℝ) (T_w T : ℕ) :
    (∑ t ∈ Finset.Ico T_w T, constLR η_max t) = η_max * ((T - T_w : ℕ) : ℝ) := by
  simp [constLR, mul_comm]

/-- Exact sum of `(constLR η_max t) ^ 2` over `Finset.range T`. -/
theorem sum_range_constLR_sq (η_max : ℝ) (T : ℕ) :
    (∑ t ∈ Finset.range T, (constLR η_max t) ^ 2) = η_max ^ 2 * (T : ℝ) := by
  simp [constLR, mul_comm]

/-- Exact sum of `(constLR η_max t) ^ 2` over `Finset.Ico T_w T`. -/
theorem sum_Ico_constLR_sq (η_max : ℝ) (T_w T : ℕ) :
    (∑ t ∈ Finset.Ico T_w T, (constLR η_max t) ^ 2) = η_max ^ 2 * ((T - T_w : ℕ) : ℝ) := by
  simp [constLR, mul_comm]

/-! #### 2.3 Diminishing Learning-Rate Sums -/

/-- Lower bound $\eta_{\max} \sqrt{T} \leq \sum_{t=0}^{T-1} \frac{\eta_{\max}}{\sqrt{t + 1}}$
for the diminishing learning rate over `Finset.range T`. -/
theorem le_sum_range_diminishingLR {η_max : ℝ} (hη : 0 ≤ η_max) (T : ℕ) :
    η_max * Real.sqrt (T : ℝ) ≤ ∑ t ∈ Finset.range T, diminishingLR η_max t := by
  rcases eq_or_lt_of_le (Nat.zero_le T) with rfl | hT
  · simp
  · have hterm : ∀ t ∈ Finset.range T,
        η_max / Real.sqrt (T : ℝ) ≤ diminishingLR η_max t := by
      intro t ht
      simp only [diminishingLR]
      have ht_le : (t : ℝ) + 1 ≤ (T : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp ht)
      exact div_le_div_of_nonneg_left hη (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt ht_le)
    calc η_max * Real.sqrt (T : ℝ)
        = (Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ)) * (η_max / Real.sqrt (T : ℝ)) := by
          have hsqrt_ne : Real.sqrt (T : ℝ) ≠ 0 :=
            (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)).ne'
          field_simp [hsqrt_ne]
      _ = (T : ℝ) * (η_max / Real.sqrt (T : ℝ)) := by
          rw [Real.mul_self_sqrt (Nat.cast_nonneg T)]
      _ = ∑ _t ∈ Finset.range T, (η_max / Real.sqrt (T : ℝ)) := by simp
      _ ≤ ∑ t ∈ Finset.range T, diminishingLR η_max t :=
          Finset.sum_le_sum hterm

/-- Elementary radical step inequality
$2(\sqrt{x + 1} - \sqrt{x}) \leq \frac{1}{\sqrt{x}}$ for $x > 0$. -/
private lemma two_mul_sqrt_add_one_sub_sqrt_le {x : ℝ} (hx : 0 < x) :
    2 * (Real.sqrt (x + 1) - Real.sqrt x) ≤ 1 / Real.sqrt x := by
  have hu : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hv : Real.sqrt x ≤ Real.sqrt (x + 1) := Real.sqrt_le_sqrt (by linarith)
  have hdiff : (Real.sqrt (x + 1) - Real.sqrt x) * (Real.sqrt (x + 1) + Real.sqrt x) = 1 := by
    calc (Real.sqrt (x + 1) - Real.sqrt x) * (Real.sqrt (x + 1) + Real.sqrt x)
        = Real.sqrt (x + 1) * Real.sqrt (x + 1) - Real.sqrt x * Real.sqrt x := by ring
      _ = (x + 1) - x := by
        rw [Real.mul_self_sqrt (by linarith), Real.mul_self_sqrt hx.le]
      _ = 1 := by ring
  rw [le_div_iff₀ hu]
  have hsub_nn : 0 ≤ Real.sqrt (x + 1) - Real.sqrt x := sub_nonneg.mpr hv
  nlinarith

/-- Lower bound
$2 \eta_{\max} (\sqrt{T + 1} - \sqrt{T_w + 1}) \leq
\sum_{t=T_w}^{T-1} \frac{\eta_{\max}}{\sqrt{t + 1}}$ for the diminishing learning rate over
`Finset.Ico T_w T`. -/
theorem le_sum_Ico_diminishingLR {η_max : ℝ} (hη : 0 ≤ η_max) {T_w T : ℕ} (hTw : T_w ≤ T) :
    2 * η_max * (Real.sqrt ((T : ℝ) + 1) - Real.sqrt ((T_w : ℝ) + 1)) ≤
      ∑ t ∈ Finset.Ico T_w T, diminishingLR η_max t := by
  have hstep : ∀ t ∈ Finset.Ico T_w T,
      η_max * (2 * (Real.sqrt (((t + 1 : ℕ) : ℝ) + 1) - Real.sqrt ((t : ℝ) + 1))) ≤
        diminishingLR η_max t := by
    intro t _
    have hx : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have hrad := two_mul_sqrt_add_one_sub_sqrt_le hx
    have hcast : (((t + 1 : ℕ) : ℝ) + 1) = ((t : ℝ) + 1) + 1 := by push_cast; ring
    rw [hcast]
    simpa only [diminishingLR, mul_one_div] using mul_le_mul_of_nonneg_left hrad hη
  calc 2 * η_max * (Real.sqrt ((T : ℝ) + 1) - Real.sqrt ((T_w : ℝ) + 1))
      = η_max * (2 * ∑ t ∈ Finset.Ico T_w T,
          (Real.sqrt (((t + 1 : ℕ) : ℝ) + 1) - Real.sqrt ((t : ℝ) + 1))) := by
        rw [Finset.sum_Ico_sub (fun t : ℕ ↦ Real.sqrt ((t : ℝ) + 1)) hTw]
        ring
    _ = ∑ t ∈ Finset.Ico T_w T,
          η_max * (2 * (Real.sqrt (((t + 1 : ℕ) : ℝ) + 1) - Real.sqrt ((t : ℝ) + 1))) := by
        simp only [Finset.mul_sum]
    _ ≤ ∑ t ∈ Finset.Ico T_w T, diminishingLR η_max t :=
        Finset.sum_le_sum hstep

/-- Elementary logarithmic step inequality
$\frac{1}{x + 1} \leq \log(x + 1) - \log x$ for $x > 0$. -/
private lemma one_div_add_one_le_log_sub_log {x : ℝ} (hx : 0 < x) :
    1 / (x + 1) ≤ Real.log (x + 1) - Real.log x := by
  have hx1 : 0 < x + 1 := by linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos hx hx1)
  rw [Real.log_div hx.ne' hx1.ne'] at hlog
  have hsub : x / (x + 1) - 1 = - (1 / (x + 1)) := by
    field_simp [hx1.ne']
    ring
  linarith

/-- Harmonic-logarithmic upper bound on `[T_w, T)`: for `1 ≤ T_w ≤ T`,
$\sum_{t=T_w}^{T-1} \frac{1}{t + 1} \leq \log(T / T_w)$. -/
theorem sum_Ico_one_div_add_one_le_log {T_w T : ℕ} (hTw1 : 1 ≤ T_w) (hTw : T_w ≤ T) :
    (∑ t ∈ Finset.Ico T_w T, (1 : ℝ) / ((t : ℝ) + 1)) ≤
      Real.log ((T : ℝ) / (T_w : ℝ)) := by
  have hT1 : 1 ≤ T := hTw1.trans hTw
  have hstep : ∀ t ∈ Finset.Ico T_w T,
      (1 : ℝ) / ((t : ℝ) + 1) ≤ Real.log (((t + 1 : ℕ) : ℝ)) - Real.log (t : ℝ) := by
    intro t ht
    have ht_pos : (0 : ℝ) < (t : ℝ) :=
      Nat.cast_pos.mpr (hTw1.trans (Finset.mem_Ico.mp ht).1)
    simpa only [Nat.cast_add, Nat.cast_one] using one_div_add_one_le_log_sub_log ht_pos
  calc (∑ t ∈ Finset.Ico T_w T, (1 : ℝ) / ((t : ℝ) + 1))
      ≤ ∑ t ∈ Finset.Ico T_w T, (Real.log (((t + 1 : ℕ) : ℝ)) - Real.log (t : ℝ)) :=
        Finset.sum_le_sum hstep
    _ = Real.log (T : ℝ) - Real.log (T_w : ℝ) :=
        Finset.sum_Ico_sub (fun t : ℕ ↦ Real.log (t : ℝ)) hTw
    _ = Real.log ((T : ℝ) / (T_w : ℝ)) := by
        rw [Real.log_div (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))]

/-- Harmonic-logarithmic upper bound on `[0, T)`: for `1 ≤ T`,
$\sum_{t=0}^{T-1} \frac{1}{t + 1} \leq 1 + \log T$. -/
theorem sum_range_one_div_add_one_le_one_add_log {T : ℕ} (hT : 1 ≤ T) :
    (∑ t ∈ Finset.range T, (1 : ℝ) / ((t : ℝ) + 1)) ≤ 1 + Real.log (T : ℝ) := by
  rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hT]
  simp only [Nat.cast_zero, zero_add, div_one]
  have hIco := sum_Ico_one_div_add_one_le_log le_rfl hT
  simp only [Nat.cast_one, div_one] at hIco
  linarith

/-- Squared sum bound for `diminishingLR` on `[0, T)`: for `1 ≤ T`,
$\sum_{t=0}^{T-1} (\mathrm{diminishingLR}\ \eta_{\max}\ t)^2 \leq \eta_{\max}^2 (1 + \log T)$. -/
theorem sum_range_diminishingLR_sq_le (η_max : ℝ) {T : ℕ} (hT : 1 ≤ T) :
    (∑ t ∈ Finset.range T, (diminishingLR η_max t) ^ 2) ≤
      η_max ^ 2 * (1 + Real.log (T : ℝ)) := by
  have hpt : ∀ t : ℕ, (diminishingLR η_max t) ^ 2 = η_max ^ 2 * (1 / ((t : ℝ) + 1)) := by
    intro t
    simp only [diminishingLR, div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (t : ℝ) + 1)]
    ring
  simp_rw [hpt, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_range_one_div_add_one_le_one_add_log hT) (sq_nonneg η_max)

/-- Squared sum bound for `diminishingLR` on `[T_w, T)`: for `1 ≤ T_w ≤ T`,
$\sum_{t=T_w}^{T-1} (\mathrm{diminishingLR}\ \eta_{\max}\ t)^2 \leq
\eta_{\max}^2 (1 + \log(T / T_w))$. -/
theorem sum_Ico_diminishingLR_sq_le (η_max : ℝ) {T_w T : ℕ} (hTw1 : 1 ≤ T_w) (hTw : T_w ≤ T) :
    (∑ t ∈ Finset.Ico T_w T, (diminishingLR η_max t) ^ 2) ≤
      η_max ^ 2 * (1 + Real.log ((T : ℝ) / (T_w : ℝ))) := by
  have hpt : ∀ t : ℕ, (diminishingLR η_max t) ^ 2 = η_max ^ 2 * (1 / ((t : ℝ) + 1)) := by
    intro t
    simp only [diminishingLR, div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (t : ℝ) + 1)]
    ring
  simp_rw [hpt, ← Finset.mul_sum]
  have hlog := sum_Ico_one_div_add_one_le_log hTw1 hTw
  exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg η_max)

/-! #### 2.4 Cosine Annealing Learning-Rate Sums -/

/-- Exact trigonometric identity $\sum_{t=0}^{T-1} \cos(\frac{t}{T}\pi) = 1$ for $0 < T$, proved by
pairing $t$ and $T - t$ on $\{1, \dots, T - 1\}$ via $\cos(\pi - \theta) = -\cos \theta$. -/
theorem sum_range_cos_div_mul_pi {T : ℕ} (hT : 0 < T) :
    (∑ t ∈ Finset.range T, Real.cos (((t : ℝ) / (T : ℝ)) * Real.pi)) = 1 := by
  rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hT]
  simp only [Nat.cast_zero, zero_div, zero_mul, Real.cos_zero]
  suffices hzero : (∑ t ∈ Finset.Ico 1 T, Real.cos (((t : ℝ) / (T : ℝ)) * Real.pi)) = 0 by
    linarith
  have hrefl := Finset.sum_Ico_reflect
    (fun t : ℕ ↦ Real.cos (((t : ℝ) / (T : ℝ)) * Real.pi)) 1 (Nat.le_succ T)
  have hsub : T + 1 - T = 1 := by omega
  have htop : T + 1 - 1 = T := by omega
  rw [hsub, htop] at hrefl
  have hneg : ∀ t ∈ Finset.Ico 1 T,
      Real.cos ((((T - t : ℕ) : ℝ) / (T : ℝ)) * Real.pi) =
        -Real.cos (((t : ℝ) / (T : ℝ)) * Real.pi) := by
    intro t ht
    have ht_le : t ≤ T := (Finset.mem_Ico.mp ht).2.le
    have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
    have harg : (((T - t : ℕ) : ℝ) / (T : ℝ)) * Real.pi =
        Real.pi - ((t : ℝ) / (T : ℝ)) * Real.pi := by
      rw [Nat.cast_sub ht_le]
      field_simp [hT_ne]
    rw [harg]
    exact Real.cos_pi_sub (((t : ℝ) / (T : ℝ)) * Real.pi)
  have hsum_neg :
      (∑ j ∈ Finset.Ico 1 T, Real.cos ((((T - j : ℕ) : ℝ) / (T : ℝ)) * Real.pi)) =
        -(∑ t ∈ Finset.Ico 1 T, Real.cos (((t : ℝ) / (T : ℝ)) * Real.pi)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl hneg
  linarith

/-- Exact closed form for the sum of `cosineAnnealingLR` over `Finset.range T` (`0 < T`). -/
theorem sum_range_cosineAnnealingLR_eq (η_min η_max : ℝ) {T : ℕ} (hT : 0 < T) :
    (∑ t ∈ Finset.range T, cosineAnnealingLR η_min η_max T t) =
      ((η_max + η_min) / 2) * (T : ℝ) + (η_max - η_min) / 2 := by
  have hpt : ∀ t : ℕ,
      cosineAnnealingLR η_min η_max T t =
        (η_max + η_min) / 2 +
          ((η_max - η_min) / 2) * Real.cos (((t : ℝ) / (T : ℝ)) * Real.pi) := by
    intro t
    unfold cosineAnnealingLR
    ring
  simp_rw [hpt]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum, sum_range_cos_div_mul_pi hT]
  ring

/-- Lower bound
$\frac{\eta_{\max} + \eta_{\min}}{2} T \leq
\sum_{t=0}^{T-1} \mathrm{cosineAnnealingLR}\ \eta_{\min}\ \eta_{\max}\ T\ t$. -/
theorem le_sum_range_cosineAnnealingLR {η_min η_max : ℝ} (hη : η_min ≤ η_max) (T : ℕ) :
    ((η_max + η_min) / 2) * (T : ℝ) ≤
      ∑ t ∈ Finset.range T, cosineAnnealingLR η_min η_max T t := by
  rcases eq_or_lt_of_le (Nat.zero_le T) with rfl | hT
  · simp
  · rw [sum_range_cosineAnnealingLR_eq η_min η_max hT]
    linarith

/-- Lower bound for `cosineAnnealingDecayFrom` on `[T_w, T)`:
$\frac{\eta_{\max} + \eta_{\min}}{2} (T - T_w) \leq
\sum_{t=T_w}^{T-1} \mathrm{cosineAnnealingDecayFrom}\ \eta_{\min}\ \eta_{\max}\ T_w\ T\ t$. -/
theorem le_sum_Ico_cosineAnnealingDecayFrom {η_min η_max : ℝ} (hη : η_min ≤ η_max)
    (T_w T : ℕ) :
    ((η_max + η_min) / 2) * ((T - T_w : ℕ) : ℝ) ≤
      ∑ t ∈ Finset.Ico T_w T, cosineAnnealingDecayFrom η_min η_max T_w T t := by
  rw [Finset.sum_Ico_eq_sum_range]
  have hshift :
      (∑ x ∈ Finset.range (T - T_w), cosineAnnealingDecayFrom η_min η_max T_w T (T_w + x)) =
        ∑ x ∈ Finset.range (T - T_w), cosineAnnealingLR η_min η_max (T - T_w) x := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [cosineAnnealingDecayFrom_eq, Nat.add_sub_cancel_left]
  rw [hshift]
  exact le_sum_range_cosineAnnealingLR hη (T - T_w)

/-- Squared sum upper bound for `cosineAnnealingLR` on `[0, T)`:
$\sum_{t=0}^{T-1} (\mathrm{cosineAnnealingLR}\ \eta_{\min}\ \eta_{\max}\ T\ t)^2 \leq
\eta_{\max}^2 T$. -/
theorem sum_range_cosineAnnealingLR_sq_le {η_min η_max : ℝ} (hmin : 0 ≤ η_min)
    (hη : η_min ≤ η_max) (T : ℕ) :
    (∑ t ∈ Finset.range T, (cosineAnnealingLR η_min η_max T t) ^ 2) ≤
      η_max ^ 2 * (T : ℝ) := by
  calc (∑ t ∈ Finset.range T, (cosineAnnealingLR η_min η_max T t) ^ 2)
      ≤ ∑ _t ∈ Finset.range T, η_max ^ 2 := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        have hb := cosineAnnealingLR_bounds hmin hη T t
        exact pow_le_pow_left₀ hb.1 hb.2 2
    _ = η_max ^ 2 * (T : ℝ) := by simp [mul_comm]

/-- Squared sum upper bound for `cosineAnnealingDecayFrom` on `[T_w, T)`:
$\sum_{t=T_w}^{T-1} (\mathrm{cosineAnnealingDecayFrom}\ \eta_{\min}\ \eta_{\max}\ T_w\ T\ t)^2 \leq
\eta_{\max}^2 (T - T_w)$. -/
theorem sum_Ico_cosineAnnealingDecayFrom_sq_le {η_min η_max : ℝ} (hmin : 0 ≤ η_min)
    (hη : η_min ≤ η_max) (T_w T : ℕ) :
    (∑ t ∈ Finset.Ico T_w T, (cosineAnnealingDecayFrom η_min η_max T_w T t) ^ 2) ≤
      η_max ^ 2 * ((T - T_w : ℕ) : ℝ) := by
  rw [Finset.sum_Ico_eq_sum_range]
  have hshift :
      (∑ x ∈ Finset.range (T - T_w),
          (cosineAnnealingDecayFrom η_min η_max T_w T (T_w + x)) ^ 2) =
        ∑ x ∈ Finset.range (T - T_w), (cosineAnnealingLR η_min η_max (T - T_w) x) ^ 2 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [cosineAnnealingDecayFrom_eq, Nat.add_sub_cancel_left]
  rw [hshift]
  exact sum_range_cosineAnnealingLR_sq_le hmin hη (T - T_w)

/-! #### 2.5 Polynomial Decay Learning-Rate Sums -/

/-- By the Mean Value Theorem applied to $F(x) = \frac{(1 - x)^{p + 1}}{p + 1}$ on
$[a, b] \subset [0, 1]$, for $0 \leq a < b \leq 1$ and $0 \leq p$,
$(1 - b)^p (b - a) \leq \frac{(1 - a)^{p + 1} - (1 - b)^{p + 1}}{p + 1} \leq (1 - a)^p (b - a)$. -/
private lemma rpow_one_sub_mvt_bounds {a b p : ℝ} (hab : a < b) (hb1 : b ≤ 1) (hp : 0 ≤ p) :
    (1 - b) ^ p * (b - a) ≤ ((1 - a) ^ (p + 1) - (1 - b) ^ (p + 1)) / (p + 1) ∧
      ((1 - a) ^ (p + 1) - (1 - b) ^ (p + 1)) / (p + 1) ≤ (1 - a) ^ p * (b - a) := by
  have hp1 : 0 < p + 1 := by linarith
  let F : ℝ → ℝ := fun x ↦ (1 - x) ^ (p + 1) / (p + 1)
  have hcont : ContinuousOn F (Icc a b) :=
    (((continuous_const.sub continuous_id).rpow_const
      fun _ ↦ Or.inr hp1.le).div_const (p + 1)).continuousOn
  have hderiv : ∀ x ∈ Ioo a b, HasDerivAt F (-(1 - x) ^ p) x := by
    intro x hx
    have hx_lt1 : 0 < 1 - x := by linarith [hx.2]
    have hinner : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub 1
    have hdiv := (hinner.rpow_const (p := p + 1) (Or.inl hx_lt1.ne')).div_const (p + 1)
    refine hdiv.congr_deriv ?_
    rw [add_sub_cancel_right]
    field_simp [hp1.ne']
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F (fun x ↦ -(1 - x) ^ p) hab hcont hderiv
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hF_diff : ((1 - a) ^ (p + 1) - (1 - b) ^ (p + 1)) / (p + 1) = (1 - c) ^ p * (b - a) := by
    have h1 := congrArg (· * (b - a)) hslope
    dsimp only [F] at h1
    rw [div_mul_cancel₀ _ hba_pos.ne'] at h1
    rw [sub_div]
    linarith
  rw [hF_diff]
  have h1b_nn : 0 ≤ 1 - b := sub_nonneg.mpr hb1
  have h1c_nn : 0 ≤ 1 - c := by linarith [hc.2]
  have hbc : 1 - b ≤ 1 - c := by linarith [hc.2]
  have hca : 1 - c ≤ 1 - a := by linarith [hc.1]
  exact ⟨mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h1b_nn hbc hp) hba_pos.le,
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h1c_nn hca hp) hba_pos.le⟩

/-- Lower Riemann-sum bound
$\frac{T}{p + 1} \leq \sum_{t=0}^{T-1} (1 - \frac{t}{T})^p$ for $0 \leq p$. -/
theorem le_sum_range_one_sub_div_rpow {p : ℝ} (hp : 0 ≤ p) (T : ℕ) :
    (T : ℝ) / (p + 1) ≤ ∑ t ∈ Finset.range T, (1 - (t : ℝ) / (T : ℝ)) ^ p := by
  rcases eq_or_lt_of_le (Nat.zero_le T) with rfl | hT
  · simp
  · have hp1 : 0 < p + 1 := by linarith
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    have hstep : ∀ t ∈ Finset.range T,
        (T : ℝ) * (((1 - (t : ℝ) / (T : ℝ)) ^ (p + 1) -
            (1 - ((t + 1 : ℕ) : ℝ) / (T : ℝ)) ^ (p + 1)) / (p + 1)) ≤
          (1 - (t : ℝ) / (T : ℝ)) ^ p := by
      intro t ht
      have hab : (t : ℝ) / (T : ℝ) < ((t + 1 : ℕ) : ℝ) / (T : ℝ) := by
        apply div_lt_div_of_pos_right _ hT_pos
        exact_mod_cast Nat.lt_succ_self t
      have hb1 : ((t + 1 : ℕ) : ℝ) / (T : ℝ) ≤ 1 :=
        (div_le_one hT_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp ht))
      have hmvt := (rpow_one_sub_mvt_bounds hab hb1 hp).2
      have hdiff : ((t + 1 : ℕ) : ℝ) / (T : ℝ) - (t : ℝ) / (T : ℝ) = 1 / (T : ℝ) := by
        push_cast; ring
      rw [hdiff] at hmvt
      have hmul := mul_le_mul_of_nonneg_left hmvt hT_pos.le
      refine hmul.trans_eq ?_
      field_simp [hT_pos.ne']
    calc (T : ℝ) / (p + 1)
        = (T : ℝ) * ((∑ t ∈ Finset.range T,
            ((1 - (t : ℝ) / (T : ℝ)) ^ (p + 1) -
              (1 - ((t + 1 : ℕ) : ℝ) / (T : ℝ)) ^ (p + 1))) / (p + 1)) := by
          rw [Finset.sum_range_sub' (fun t : ℕ ↦ (1 - (t : ℝ) / (T : ℝ)) ^ (p + 1)) T]
          simp only [div_self hT_pos.ne', sub_self, Real.zero_rpow hp1.ne', sub_zero,
            Nat.cast_zero, zero_div, Real.one_rpow]
          ring
      _ = ∑ t ∈ Finset.range T,
            (T : ℝ) * (((1 - (t : ℝ) / (T : ℝ)) ^ (p + 1) -
              (1 - ((t + 1 : ℕ) : ℝ) / (T : ℝ)) ^ (p + 1)) / (p + 1)) := by
          rw [Finset.sum_div, Finset.mul_sum]
      _ ≤ ∑ t ∈ Finset.range T, (1 - (t : ℝ) / (T : ℝ)) ^ p :=
          Finset.sum_le_sum hstep

/-- Upper Riemann-sum bound
$\sum_{t=0}^{T-1} (1 - \frac{t}{T})^p \leq \frac{T}{p + 1} + 1$ for $0 < T$ and $0 < p$. -/
theorem sum_range_one_sub_div_rpow_le {p : ℝ} (hp : 0 < p) {T : ℕ} (hT : 0 < T) :
    (∑ t ∈ Finset.range T, (1 - (t : ℝ) / (T : ℝ)) ^ p) ≤ (T : ℝ) / (p + 1) + 1 := by
  have hp1 : 0 < p + 1 := by linarith
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hstep : ∀ t ∈ Finset.range T,
      (1 - ((t + 1 : ℕ) : ℝ) / (T : ℝ)) ^ p ≤
        (T : ℝ) * (((1 - (t : ℝ) / (T : ℝ)) ^ (p + 1) -
            (1 - ((t + 1 : ℕ) : ℝ) / (T : ℝ)) ^ (p + 1)) / (p + 1)) := by
    intro t ht
    have hab : (t : ℝ) / (T : ℝ) < ((t + 1 : ℕ) : ℝ) / (T : ℝ) := by
      apply div_lt_div_of_pos_right _ hT_pos
      exact_mod_cast Nat.lt_succ_self t
    have hb1 : ((t + 1 : ℕ) : ℝ) / (T : ℝ) ≤ 1 :=
      (div_le_one hT_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp ht))
    have hmvt := (rpow_one_sub_mvt_bounds hab hb1 hp.le).1
    have hdiff : ((t + 1 : ℕ) : ℝ) / (T : ℝ) - (t : ℝ) / (T : ℝ) = 1 / (T : ℝ) := by
      push_cast; ring
    rw [hdiff] at hmvt
    have hmul := mul_le_mul_of_nonneg_left hmvt hT_pos.le
    refine (?_ : (1 - ((t + 1 : ℕ) : ℝ) / (T : ℝ)) ^ p = _).trans_le hmul
    field_simp [hT_pos.ne']
  have hshift_eq :
      (∑ t ∈ Finset.range T, (1 - (t : ℝ) / (T : ℝ)) ^ p) =
        (∑ t ∈ Finset.range T, (1 - ((t + 1 : ℕ) : ℝ) / (T : ℝ)) ^ p) + 1 := by
    have h1 := Finset.sum_range_succ (fun t : ℕ ↦ (1 - (t : ℝ) / (T : ℝ)) ^ p) T
    have h2 := Finset.sum_range_succ' (fun t : ℕ ↦ (1 - (t : ℝ) / (T : ℝ)) ^ p) T
    simp only [div_self hT_pos.ne', sub_self, Real.zero_rpow hp.ne', add_zero,
      Nat.cast_zero, zero_div, sub_zero, Real.one_rpow] at h1 h2
    linarith
  rw [hshift_eq]
  have hsum_le :
      (∑ t ∈ Finset.range T, (1 - ((t + 1 : ℕ) : ℝ) / (T : ℝ)) ^ p) ≤ (T : ℝ) / (p + 1) := by
    calc (∑ t ∈ Finset.range T, (1 - ((t + 1 : ℕ) : ℝ) / (T : ℝ)) ^ p)
        ≤ ∑ t ∈ Finset.range T,
            (T : ℝ) * (((1 - (t : ℝ) / (T : ℝ)) ^ (p + 1) -
              (1 - ((t + 1 : ℕ) : ℝ) / (T : ℝ)) ^ (p + 1)) / (p + 1)) :=
          Finset.sum_le_sum hstep
      _ = (T : ℝ) * ((∑ t ∈ Finset.range T,
            ((1 - (t : ℝ) / (T : ℝ)) ^ (p + 1) -
              (1 - ((t + 1 : ℕ) : ℝ) / (T : ℝ)) ^ (p + 1))) / (p + 1)) := by
          rw [← Finset.mul_sum, ← Finset.sum_div]
      _ = (T : ℝ) / (p + 1) := by
          rw [Finset.sum_range_sub' (fun t : ℕ ↦ (1 - (t : ℝ) / (T : ℝ)) ^ (p + 1)) T]
          simp only [div_self hT_pos.ne', sub_self, Real.zero_rpow hp1.ne', sub_zero,
            Nat.cast_zero, zero_div, Real.one_rpow]
          ring
  linarith

/-- Lower bound for `polyDecayLR` on `[0, T)`:
$\frac{\eta_{\max} + p \eta_{\min}}{p + 1} T \leq
\sum_{t=0}^{T-1} \mathrm{polyDecayLR}\ \eta_{\min}\ \eta_{\max}\ p\ T\ t$. -/
theorem le_sum_range_polyDecayLR {η_min η_max p : ℝ} (hη : η_min ≤ η_max) (hp : 0 ≤ p) (T : ℕ) :
    ((η_max + p * η_min) / (p + 1)) * (T : ℝ) ≤
      ∑ t ∈ Finset.range T, polyDecayLR η_min η_max p T t := by
  have hp1 : 0 < p + 1 := by linarith
  simp only [polyDecayLR, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.mul_sum]
  have hrpow := mul_le_mul_of_nonneg_left (le_sum_range_one_sub_div_rpow hp T)
    (sub_nonneg.mpr hη)
  have halg : ((η_max + p * η_min) / (p + 1)) * (T : ℝ) =
      (T : ℝ) * η_min + (η_max - η_min) * ((T : ℝ) / (p + 1)) := by
    field_simp [hp1.ne']
    ring
  linarith

/-- Lower bound for `polyDecayFrom` on `[T_w, T)`:
$\frac{\eta_{\max} + p \eta_{\min}}{p + 1} (T - T_w) \leq
\sum_{t=T_w}^{T-1} \mathrm{polyDecayFrom}\ \eta_{\min}\ \eta_{\max}\ p\ T_w\ T\ t$. -/
theorem le_sum_Ico_polyDecayFrom {η_min η_max p : ℝ} (hη : η_min ≤ η_max) (hp : 0 ≤ p)
    (T_w T : ℕ) :
    ((η_max + p * η_min) / (p + 1)) * ((T - T_w : ℕ) : ℝ) ≤
      ∑ t ∈ Finset.Ico T_w T, polyDecayFrom η_min η_max p T_w T t := by
  rw [Finset.sum_Ico_eq_sum_range]
  have hshift :
      (∑ x ∈ Finset.range (T - T_w), polyDecayFrom η_min η_max p T_w T (T_w + x)) =
        ∑ x ∈ Finset.range (T - T_w), polyDecayLR η_min η_max p (T - T_w) x := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [polyDecayFrom_eq, Nat.add_sub_cancel_left]
  rw [hshift]
  exact le_sum_range_polyDecayLR hη hp (T - T_w)

/-- Squared sum upper bound for `polyDecayLR` on `[0, T)`:
$\sum_{t=0}^{T-1} (\mathrm{polyDecayLR}\ \eta_{\min}\ \eta_{\max}\ p\ T\ t)^2 \leq
\eta_{\max}^2 T$. -/
theorem sum_range_polyDecayLR_sq_le {η_min η_max p : ℝ} (hmin : 0 ≤ η_min) (hη : η_min ≤ η_max)
    (hp : 0 ≤ p) (T : ℕ) :
    (∑ t ∈ Finset.range T, (polyDecayLR η_min η_max p T t) ^ 2) ≤
      η_max ^ 2 * (T : ℝ) := by
  calc (∑ t ∈ Finset.range T, (polyDecayLR η_min η_max p T t) ^ 2)
      ≤ ∑ _t ∈ Finset.range T, η_max ^ 2 := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        have hb := polyDecayLR_bounds hmin hη hp (Finset.mem_range.mp ht).le
        exact pow_le_pow_left₀ hb.1 hb.2 2
    _ = η_max ^ 2 * (T : ℝ) := by simp [mul_comm]

/-- Refined Riemann-sum squared upper bound for `polyDecayLR` on `[0, T)`:
$\sum_{t=0}^{T-1} (\mathrm{polyDecayLR}\ \eta_{\min}\ \eta_{\max}\ p\ T\ t)^2 \leq
(\eta_{\max}^2 - \eta_{\min}^2) + (\eta_{\min}^2 +
\frac{2 \eta_{\min}(\eta_{\max} - \eta_{\min})}{p + 1} +
\frac{(\eta_{\max} - \eta_{\min})^2}{2 p + 1}) T$. -/
theorem sum_range_polyDecayLR_sq_le_refined {η_min η_max p : ℝ} (hmin : 0 ≤ η_min)
    (hη : η_min ≤ η_max) (hp : 0 < p) {T : ℕ} (hT : 0 < T) :
    (∑ t ∈ Finset.range T, (polyDecayLR η_min η_max p T t) ^ 2) ≤
      (η_max ^ 2 - η_min ^ 2) +
        (η_min ^ 2 + 2 * η_min * (η_max - η_min) / (p + 1) +
          (η_max - η_min) ^ 2 / (2 * p + 1)) * (T : ℝ) := by
  have hexpand : ∀ t ∈ Finset.range T,
      (polyDecayLR η_min η_max p T t) ^ 2 =
        η_min ^ 2 +
          2 * η_min * (η_max - η_min) * (1 - (t : ℝ) / (T : ℝ)) ^ p +
          (η_max - η_min) ^ 2 * (1 - (t : ℝ) / (T : ℝ)) ^ (2 * p) := by
    intro t ht
    unfold polyDecayLR
    have ht_le : (t : ℝ) / (T : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr hT)).mpr (by exact_mod_cast (Finset.mem_range.mp ht).le)
    have hsq : ((1 - (t : ℝ) / (T : ℝ)) ^ p) ^ 2 = (1 - (t : ℝ) / (T : ℝ)) ^ (2 * p) := by
      rw [← Real.rpow_natCast ((1 - (t : ℝ) / (T : ℝ)) ^ p) 2,
        ← Real.rpow_mul (sub_nonneg.mpr ht_le)]
      push_cast
      ring_nf
    calc (η_min + (η_max - η_min) * (1 - (t : ℝ) / (T : ℝ)) ^ p) ^ 2
        = η_min ^ 2 + 2 * η_min * (η_max - η_min) * (1 - (t : ℝ) / (T : ℝ)) ^ p +
            (η_max - η_min) ^ 2 * ((1 - (t : ℝ) / (T : ℝ)) ^ p) ^ 2 := by ring
      _ = _ := by rw [hsq]
  rw [Finset.sum_congr rfl hexpand, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  have hp1 : 0 < 2 * p := by linarith
  have hb1 := mul_le_mul_of_nonneg_left (sum_range_one_sub_div_rpow_le hp hT)
    (by nlinarith : 0 ≤ 2 * η_min * (η_max - η_min))
  have hb2 := mul_le_mul_of_nonneg_left (sum_range_one_sub_div_rpow_le hp1 hT)
    (sq_nonneg (η_max - η_min))
  have hring :
      (T : ℝ) * η_min ^ 2 + 2 * η_min * (η_max - η_min) * ((T : ℝ) / (p + 1) + 1) +
        (η_max - η_min) ^ 2 * ((T : ℝ) / (2 * p + 1) + 1) =
      (η_max ^ 2 - η_min ^ 2) +
        (η_min ^ 2 + 2 * η_min * (η_max - η_min) / (p + 1) +
          (η_max - η_min) ^ 2 / (2 * p + 1)) * (T : ℝ) := by ring
  linarith

/-- Squared sum upper bound for `polyDecayFrom` on `[T_w, T)`:
$\sum_{t=T_w}^{T-1} (\mathrm{polyDecayFrom}\ \eta_{\min}\ \eta_{\max}\ p\ T_w\ T\ t)^2 \leq
\eta_{\max}^2 (T - T_w)$. -/
theorem sum_Ico_polyDecayFrom_sq_le {η_min η_max p : ℝ} (hmin : 0 ≤ η_min) (hη : η_min ≤ η_max)
    (hp : 0 ≤ p) (T_w T : ℕ) :
    (∑ t ∈ Finset.Ico T_w T, (polyDecayFrom η_min η_max p T_w T t) ^ 2) ≤
      η_max ^ 2 * ((T - T_w : ℕ) : ℝ) := by
  rw [Finset.sum_Ico_eq_sum_range]
  have hshift :
      (∑ x ∈ Finset.range (T - T_w),
          (polyDecayFrom η_min η_max p T_w T (T_w + x)) ^ 2) =
        ∑ x ∈ Finset.range (T - T_w), (polyDecayLR η_min η_max p (T - T_w) x) ^ 2 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [polyDecayFrom_eq, Nat.add_sub_cancel_left]
  rw [hshift]
  exact sum_range_polyDecayLR_sq_le hmin hη hp (T - T_w)

/-- If `η t ≤ η_max`, `0 ≤ η t`, and `0 ≤ w t` on a finite set `s`, then
`∑ t ∈ s, (η t) ^ 2 * w t ≤ η_max ^ 2 * ∑ t ∈ s, w t`. -/
theorem sum_sq_mul_le_of_le {s : Finset ℕ} {η w : ℕ → ℝ} {η_max : ℝ}
    (hη : ∀ t ∈ s, 0 ≤ η t ∧ η t ≤ η_max) (hw : ∀ t ∈ s, 0 ≤ w t) :
    (∑ t ∈ s, (η t) ^ 2 * w t) ≤ η_max ^ 2 * ∑ t ∈ s, w t := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun t ht ↦ ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hη t ht).1 (hη t ht).2 2) (hw t ht)

end LearningRateBounds

end Papers.arxiv_2501_18164
