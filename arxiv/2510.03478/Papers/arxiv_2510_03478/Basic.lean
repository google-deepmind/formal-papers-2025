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

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Max
public import PaperLib.Optimization.FirstOrder.Adam

/-!
# Core Definitions and Equivalence of Adam and FTRL (`arXiv:2510.03478v1`)

Formulates the Adam update rule as Follow-the-Regularized-Leader (FTRL) on discounted linear
losses (Algorithm 1) and its normalized-loss reparameterization (Algorithm 2) from Quan Nguyen,
*How to Set $\beta_1, \beta_2$ in Adam: An Online Learning Perspective* (`arXiv:2510.03478v1`,
Section 1).

## Main declarations

- **Parameters & clipping**: `Papers.arxiv_2510_03478.pRatio`,
  `Papers.arxiv_2510_03478.normalizedLoss`, `Papers.arxiv_2510_03478.clipToRadius`.
- **Algorithm 1 (Adam as FTRL on discounted losses)**:
  `Papers.arxiv_2510_03478.adamLearningRate`, `Papers.arxiv_2510_03478.adamObjective`,
  `Papers.arxiv_2510_03478.adamUnclippedUpdate`, `Papers.arxiv_2510_03478.adamUpdate`,
  `Papers.arxiv_2510_03478.discountedRegret`.
- **Algorithm 2 (FTRL on normalized losses)**:
  `Papers.arxiv_2510_03478.ftrlLearningRate`, `Papers.arxiv_2510_03478.ftrlObjective`,
  `Papers.arxiv_2510_03478.ftrlUnclippedUpdate`, `Papers.arxiv_2510_03478.ftrlUpdate`,
  `Papers.arxiv_2510_03478.ftrlRegret`, `Papers.arxiv_2510_03478.maxUpdateNorm`,
  `Papers.arxiv_2510_03478.regretBoundFunc`.
- **Equivalence & optimality**: `Papers.arxiv_2510_03478.ftrlLearningRate_eq_adamLearningRate`,
  `Papers.arxiv_2510_03478.ftrlObjective_eq_adamObjective`,
  `Papers.arxiv_2510_03478.ftrlUpdate_eq_adamUpdate`,
  `Papers.arxiv_2510_03478.discountedRegret_eq_mul_ftrlRegret`,
  `Papers.arxiv_2510_03478.isMinOn_ftrlUpdate_Icc`,
  `Papers.arxiv_2510_03478.isMinOn_ftrlUnclippedUpdate_univ`,
  `Papers.arxiv_2510_03478.ftrlLearningRate_antitone`,
  `Papers.arxiv_2510_03478.abs_ftrlUpdate_sub_succ_le`.

## Source correspondence

Corresponds to `alt2026-sample.tex` (Section 1):
- Equations `(1)`–`(5)` (Algorithm 1 update Eq. 1, discounted regret Eq. 3),
  Algorithm 1, and Algorithm 2.

## Formalization notes

1. In Equation `(21)` (`alt2026-sample.tex:382`), the benchmark function
   `B_{T, α, p, (v_t)_t}(u)` writes `(p^t g_t)^2` instead of `(p^t v_t)^2` inside the square root;
   `regretBoundFunc` uses `(p^t v_t)^2`, matching the proof at `alt2026-sample.tex:442` (Eq. 25).
-/

public section

namespace Papers.arxiv_2510_03478

/-! ### Nonempty finset helpers for `1..T` and `0..T` -/

/-- The integer interval `[1, T]` is nonempty whenever `1 ≤ T`. -/
theorem nonempty_Icc_one {T : ℕ} (hT : 1 ≤ T) : (Finset.Icc 1 T).Nonempty :=
  ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩

/-- The integer interval `[0, T]` (`Finset.range (T + 1)`) is nonempty for every `T : ℕ`. -/
theorem nonempty_range_succ (T : ℕ) : (Finset.range (T + 1)).Nonempty :=
  ⟨0, Finset.mem_range.mpr (Nat.succ_pos T)⟩

/-! ### Momentum ratio, normalized losses, and clipping -/

/-- The momentum ratio `p = β₁ / √β₂`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def pRatio (β₁ β₂ : ℝ) : ℝ := β₁ / Real.sqrt β₂

/-- Definitional unfolding of `pRatio`. -/
theorem pRatio_def (β₁ β₂ : ℝ) : pRatio β₁ β₂ = β₁ / Real.sqrt β₂ := rfl

/-- Positivity of `pRatio β₁ β₂` when `0 < β₁` and `0 < β₂`. -/
theorem pRatio_pos {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) : 0 < pRatio β₁ β₂ :=
  div_pos hβ₁ (Real.sqrt_pos.mpr hβ₂)

/-- `pRatio β₁ β₂ ≤ 1` when `0 < β₂` and `β₁ ≤ √β₂`. -/
theorem pRatio_le_one {β₁ β₂ : ℝ} (hβ₂ : 0 < β₂) (h : β₁ ≤ Real.sqrt β₂) :
    pRatio β₁ β₂ ≤ 1 :=
  (div_le_one (Real.sqrt_pos.mpr hβ₂)).mpr h

/-- `1 ≤ pRatio β₁ β₂` when `0 < β₂` and `√β₂ ≤ β₁`. -/
theorem one_le_pRatio {β₁ β₂ : ℝ} (hβ₂ : 0 < β₂) (h : Real.sqrt β₂ ≤ β₁) :
    1 ≤ pRatio β₁ β₂ :=
  (one_le_div (Real.sqrt_pos.mpr hβ₂)).mpr h

/-- Discount-normalized linear loss `v_s = β₁⁻ˢ g_s`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def normalizedLoss (β₁ : ℝ) (g : ℕ → ℝ) (s : ℕ) : ℝ :=
  (β₁ ^ s)⁻¹ * g s

/-- Definitional unfolding of `normalizedLoss`. -/
theorem normalizedLoss_def (β₁ : ℝ) (g : ℕ → ℝ) (s : ℕ) :
    normalizedLoss β₁ g s = (β₁ ^ s)⁻¹ * g s := rfl

/-- Euclidean projection onto the closed symmetric interval `[-D, D]`. -/
@[expose, nolint defsWithUnderscore]
def clipToRadius (D x : ℝ) : ℝ := max (-D) (min D x)

/-- Definitional unfolding of `clipToRadius`. -/
theorem clipToRadius_def (D x : ℝ) : clipToRadius D x = max (-D) (min D x) := rfl

/-- For `0 < D`, `clipToRadius D x` agrees with the paper's formula `x * min (D / |x|) 1`
for all `x : ℝ` (including `x = 0`). -/
theorem clipToRadius_eq_mul_min {D : ℝ} (hD : 0 < D) (x : ℝ) :
    clipToRadius D x = x * min (D / |x|) 1 := by
  rw [clipToRadius_def]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have habs : |x| = -x := abs_of_neg hx
    have hneg_pos : 0 < -x := neg_pos.mpr hx
    rw [habs]
    by_cases hle : -x ≤ D
    · have hmin1 : min D x = x := min_eq_right (by linarith)
      have hmax : max (-D) x = x := max_eq_right (by linarith)
      have hdiv : 1 ≤ D / (-x) := (one_le_div hneg_pos).mpr hle
      rw [hmin1, hmax, min_eq_right hdiv, mul_one]
    · push Not at hle
      have hmin1 : min D x = x := min_eq_right (by linarith)
      have hmax : max (-D) x = -D := max_eq_left (by linarith)
      have hdiv : D / (-x) ≤ 1 := (div_le_one hneg_pos).mpr hle.le
      rw [hmin1, hmax, min_eq_left hdiv]
      field_simp [hx.ne, hneg_pos.ne']
  · simp [hD.le]
  · have habs : |x| = x := abs_of_pos hx
    rw [habs]
    by_cases hle : x ≤ D
    · have hmin1 : min D x = x := min_eq_right hle
      have hmax : max (-D) x = x := max_eq_right (by linarith)
      have hdiv : 1 ≤ D / x := (one_le_div hx).mpr hle
      rw [hmin1, hmax, min_eq_right hdiv, mul_one]
    · push Not at hle
      have hmin1 : min D x = D := min_eq_left hle.le
      have hmax : max (-D) D = D := max_eq_right (by linarith)
      have hdiv : D / x ≤ 1 := (div_le_one hx).mpr hle.le
      rw [hmin1, hmax, min_eq_left hdiv]
      field_simp [hx.ne]

/-- When `0 ≤ D`, `clipToRadius D x` lies in `[-D, D]`. -/
theorem clipToRadius_mem_Icc {D : ℝ} (hD : 0 ≤ D) (x : ℝ) :
    clipToRadius D x ∈ Set.Icc (-D) D := by
  rw [clipToRadius_def, Set.mem_Icc]
  refine ⟨le_max_left _ _, max_le ?_ (min_le_left _ _)⟩
  linarith

/-- When `0 ≤ D`, `|clipToRadius D x| ≤ D`. -/
theorem abs_clipToRadius_le {D : ℝ} (hD : 0 ≤ D) (x : ℝ) :
    |clipToRadius D x| ≤ D :=
  abs_le.mpr (clipToRadius_mem_Icc hD x)

/-- `|clipToRadius D x| ≤ |x|` whenever `0 ≤ D`. -/
theorem abs_clipToRadius_le_abs {D : ℝ} (hD : 0 ≤ D) (x : ℝ) :
    |clipToRadius D x| ≤ |x| := by
  rw [clipToRadius_def]
  by_cases hlo : x ≤ -D
  · have hmin : min D x = x := min_eq_right (by linarith)
    have hmax : max (-D) x = -D := max_eq_left hlo
    rw [hmin, hmax, abs_neg, abs_of_nonneg hD, abs_of_nonpos (by linarith)]
    linarith
  · push Not at hlo
    by_cases hhi : x ≤ D
    · rw [min_eq_right hhi, max_eq_right hlo.le]
    · push Not at hhi
      rw [min_eq_left hhi.le, max_eq_right (by linarith), abs_of_nonneg hD,
        abs_of_pos (hD.trans_lt hhi)]
      exact hhi.le

/-- `clipToRadius D x = x` whenever `|x| ≤ D`. -/
theorem clipToRadius_eq_self {D x : ℝ} (hx : |x| ≤ D) :
    clipToRadius D x = x := by
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  rw [clipToRadius_def, min_eq_right h2, max_eq_right h1]

/-- `clipToRadius D` is `1`-Lipschitz. -/
theorem abs_clipToRadius_sub_le (D x y : ℝ) :
    |clipToRadius D x - clipToRadius D y| ≤ |x - y| := by
  have h1 : |min D x - min D y| ≤ |x - y| := by
    rcases le_total D x with hx | hx <;> rcases le_total D y with hy | hy
    · simp [min_eq_left hx, min_eq_left hy]
    · rw [min_eq_left hx, min_eq_right hy, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [min_eq_right hx, min_eq_left hy, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · simp [min_eq_right hx, min_eq_right hy]
  have h2 : |max (-D) (min D x) - max (-D) (min D y)| ≤ |min D x - min D y| := by
    set a := min D x
    set b := min D y
    rcases le_total (-D) a with ha | ha <;> rcases le_total (-D) b with hb | hb
    · simp [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left ha, max_eq_right hb, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · simp [max_eq_left ha, max_eq_left hb]
  exact h2.trans h1

/-! ### Algorithm 1 (Adam as FTRL on discounted losses) and Algorithm 2 (FTRL on `v_t`) -/

/-- Effective FTRL learning rate in round `t` of Algorithm 1:
`η_t = α_t * ((β₁ / √β₂)^(t - 1)) / √(∑_{s=0}^{t-1} β₂⁻ˢ g_s²)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def adamLearningRate (β₁ β₂ : ℝ) (α : ℕ → ℝ) (g : ℕ → ℝ) (t : ℕ) : ℝ :=
  α t * ((pRatio β₁ β₂) ^ (t - 1) /
    Real.sqrt (∑ s ∈ Finset.range t, (β₂ ^ s)⁻¹ * (g s) ^ 2))

/-- Definitional unfolding of `adamLearningRate`. -/
theorem adamLearningRate_def (β₁ β₂ : ℝ) (α : ℕ → ℝ) (g : ℕ → ℝ) (t : ℕ) :
    adamLearningRate β₁ β₂ α g t =
      α t * ((pRatio β₁ β₂) ^ (t - 1) /
        Real.sqrt (∑ s ∈ Finset.range t, (β₂ ^ s)⁻¹ * (g s) ^ 2)) := rfl

/-- Regularized FTRL objective `F_t(x) = x² / (2 η_t) + (∑_{s=0}^{t-1} β₁⁻ˢ g_s) * x` in round `t`
of Algorithm 1. -/
@[expose, nolint defsWithUnderscore]
noncomputable def adamObjective (β₁ β₂ : ℝ) (α : ℕ → ℝ) (g : ℕ → ℝ) (t : ℕ) (x : ℝ) : ℝ :=
  x ^ 2 / (2 * adamLearningRate β₁ β₂ α g t) + (∑ s ∈ Finset.range t, (β₁ ^ s)⁻¹ * g s) * x

/-- Definitional unfolding of `adamObjective`. -/
theorem adamObjective_def (β₁ β₂ : ℝ) (α : ℕ → ℝ) (g : ℕ → ℝ) (t : ℕ) (x : ℝ) :
    adamObjective β₁ β₂ α g t x =
      x ^ 2 / (2 * adamLearningRate β₁ β₂ α g t) +
        (∑ s ∈ Finset.range t, (β₁ ^ s)⁻¹ * g s) * x := rfl

/-- Unclipped Adam update `Δ̄_t = -η_t ∑_{s=0}^{t-1} β₁⁻ˢ g_s` in round `t` of Algorithm 1. -/
@[expose, nolint defsWithUnderscore]
noncomputable def adamUnclippedUpdate (β₁ β₂ : ℝ) (α : ℕ → ℝ) (g : ℕ → ℝ) (t : ℕ) : ℝ :=
  -adamLearningRate β₁ β₂ α g t * ∑ s ∈ Finset.range t, (β₁ ^ s)⁻¹ * g s

/-- Definitional unfolding of `adamUnclippedUpdate`. -/
theorem adamUnclippedUpdate_def (β₁ β₂ : ℝ) (α : ℕ → ℝ) (g : ℕ → ℝ) (t : ℕ) :
    adamUnclippedUpdate β₁ β₂ α g t =
      -adamLearningRate β₁ β₂ α g t * ∑ s ∈ Finset.range t, (β₁ ^ s)⁻¹ * g s := rfl

/-- Clipped Adam update `Δ_t = clip_D(Δ̄_t)` on `[-D, D]` in round `t` of Algorithm 1. -/
@[expose, nolint defsWithUnderscore]
noncomputable def adamUpdate (β₁ β₂ D : ℝ) (α : ℕ → ℝ) (g : ℕ → ℝ) (t : ℕ) : ℝ :=
  clipToRadius D (adamUnclippedUpdate β₁ β₂ α g t)

/-- Definitional unfolding of `adamUpdate`. -/
theorem adamUpdate_def (β₁ β₂ D : ℝ) (α : ℕ → ℝ) (g : ℕ → ℝ) (t : ℕ) :
    adamUpdate β₁ β₂ D α g t = clipToRadius D (adamUnclippedUpdate β₁ β₂ α g t) := rfl

/-- `β₁`-discounted regret `R_{T, β₁}(u) = β₁^T ∑_{t=1}^T β₁⁻ᵗ g_t (Δ_t - u)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def discountedRegret (β₁ : ℝ) (g : ℕ → ℝ) (Δ : ℕ → ℝ) (T : ℕ) (u : ℝ) : ℝ :=
  β₁ ^ T * ∑ t ∈ Finset.Icc 1 T, (β₁ ^ t)⁻¹ * g t * (Δ t - u)

/-- Definitional unfolding of `discountedRegret`. -/
theorem discountedRegret_def (β₁ : ℝ) (g : ℕ → ℝ) (Δ : ℕ → ℝ) (T : ℕ) (u : ℝ) :
    discountedRegret β₁ g Δ T u =
      β₁ ^ T * ∑ t ∈ Finset.Icc 1 T, (β₁ ^ t)⁻¹ * g t * (Δ t - u) := rfl

/-- Effective FTRL learning rate in round `t` of Algorithm 2:
`η_t = α_t * p^(t - 1) / √(∑_{s=0}^{t-1} (p^s v_s)²)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def ftrlLearningRate (p : ℝ) (α : ℕ → ℝ) (v : ℕ → ℝ) (t : ℕ) : ℝ :=
  α t * (p ^ (t - 1) / Real.sqrt (∑ s ∈ Finset.range t, (p ^ s * v s) ^ 2))

/-- Definitional unfolding of `ftrlLearningRate`. -/
theorem ftrlLearningRate_def (p : ℝ) (α : ℕ → ℝ) (v : ℕ → ℝ) (t : ℕ) :
    ftrlLearningRate p α v t =
      α t * (p ^ (t - 1) / Real.sqrt (∑ s ∈ Finset.range t, (p ^ s * v s) ^ 2)) := rfl

/-- Regularized FTRL objective `F_t(x) = x² / (2 η_t) + (∑_{s=0}^{t-1} v_s) * x` in round `t`
of Algorithm 2. -/
@[expose, nolint defsWithUnderscore]
noncomputable def ftrlObjective (p : ℝ) (α : ℕ → ℝ) (v : ℕ → ℝ) (t : ℕ) (x : ℝ) : ℝ :=
  x ^ 2 / (2 * ftrlLearningRate p α v t) + (∑ s ∈ Finset.range t, v s) * x

/-- Definitional unfolding of `ftrlObjective`. -/
theorem ftrlObjective_def (p : ℝ) (α : ℕ → ℝ) (v : ℕ → ℝ) (t : ℕ) (x : ℝ) :
    ftrlObjective p α v t x =
      x ^ 2 / (2 * ftrlLearningRate p α v t) + (∑ s ∈ Finset.range t, v s) * x := rfl

/-- Unclipped FTRL update `Δ̄_t = -η_t ∑_{s=0}^{t-1} v_s` in round `t` of Algorithm 2. -/
@[expose, nolint defsWithUnderscore]
noncomputable def ftrlUnclippedUpdate (p : ℝ) (α : ℕ → ℝ) (v : ℕ → ℝ) (t : ℕ) : ℝ :=
  -ftrlLearningRate p α v t * ∑ s ∈ Finset.range t, v s

/-- Definitional unfolding of `ftrlUnclippedUpdate`. -/
theorem ftrlUnclippedUpdate_def (p : ℝ) (α : ℕ → ℝ) (v : ℕ → ℝ) (t : ℕ) :
    ftrlUnclippedUpdate p α v t = -ftrlLearningRate p α v t * ∑ s ∈ Finset.range t, v s := rfl

/-- Clipped FTRL update `Δ_t = clip_D(Δ̄_t)` on `[-D, D]` in round `t` of Algorithm 2. -/
@[expose, nolint defsWithUnderscore]
noncomputable def ftrlUpdate (p D : ℝ) (α : ℕ → ℝ) (v : ℕ → ℝ) (t : ℕ) : ℝ :=
  clipToRadius D (ftrlUnclippedUpdate p α v t)

/-- Definitional unfolding of `ftrlUpdate`. -/
theorem ftrlUpdate_def (p D : ℝ) (α : ℕ → ℝ) (v : ℕ → ℝ) (t : ℕ) :
    ftrlUpdate p D α v t = clipToRadius D (ftrlUnclippedUpdate p α v t) := rfl

/-- Standard non-discounted FTRL regret `R_T(u) = ∑_{t=1}^T v_t (Δ_t - u)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def ftrlRegret (v Δ : ℕ → ℝ) (T : ℕ) (u : ℝ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 T, v t * (Δ t - u)

/-- Definitional unfolding of `ftrlRegret`. -/
theorem ftrlRegret_def (v Δ : ℕ → ℝ) (T : ℕ) (u : ℝ) :
    ftrlRegret v Δ T u = ∑ t ∈ Finset.Icc 1 T, v t * (Δ t - u) := rfl

/-- Maximum update magnitude `D_T = max_{t ∈ [T]} |Δ_t|` for `1 ≤ T`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def maxUpdateNorm (Δ : ℕ → ℝ) {T : ℕ} (hT : 1 ≤ T) : ℝ :=
  (Finset.Icc 1 T).sup' (nonempty_Icc_one hT) (fun t ↦ |Δ t|)

/-- Definitional unfolding of `maxUpdateNorm`. -/
theorem maxUpdateNorm_def (Δ : ℕ → ℝ) {T : ℕ} (hT : 1 ≤ T) :
    maxUpdateNorm Δ hT = (Finset.Icc 1 T).sup' (nonempty_Icc_one hT) (fun t ↦ |Δ t|) := rfl

/-- Tight upper-bound benchmark function `B_{T, α, p, (v_t)_t}(u)` from Section 2.3
(Equation 21; repairing the source typo `(p^t g_t)^2` to `(p^t v_t)^2` as in Eq. 25). -/
@[expose, nolint defsWithUnderscore]
noncomputable def regretBoundFunc (T : ℕ) (α p : ℝ) (v : ℕ → ℝ) (D u : ℝ) : ℝ :=
  (u ^ 2 / α + α / p) * (1 / p ^ T) *
      Real.sqrt (∑ t ∈ Finset.range (T + 1), (p ^ t * v t) ^ 2) +
    D * (Finset.range (T + 1)).sup' (nonempty_range_succ T) (fun t ↦ |v t|)

/-- Definitional unfolding of `regretBoundFunc`. -/
theorem regretBoundFunc_def (T : ℕ) (α p : ℝ) (v : ℕ → ℝ) (D u : ℝ) :
    regretBoundFunc T α p v D u =
      (u ^ 2 / α + α / p) * (1 / p ^ T) *
          Real.sqrt (∑ t ∈ Finset.range (T + 1), (p ^ t * v t) ^ 2) +
        D * (Finset.range (T + 1)).sup' (nonempty_range_succ T) (fun t ↦ |v t|) := rfl

/-! ### Exact equivalence between Algorithm 1 and Algorithm 2 -/

private lemma sqrt_pow_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (Real.sqrt x) ^ n = Real.sqrt (x ^ n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, ih, ← Real.sqrt_mul (pow_nonneg hx k)]

/-- Term-by-term identity `(p^s v_s)² = β₂⁻ˢ g_s²` when `p = β₁ / √β₂`, `v_s = β₁⁻ˢ g_s`,
and `0 < β₁`, `0 < β₂`. -/
theorem pRatio_pow_mul_normalizedLoss_sq {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (g : ℕ → ℝ) (s : ℕ) :
    ((pRatio β₁ β₂) ^ s * normalizedLoss β₁ g s) ^ 2 = (β₂ ^ s)⁻¹ * (g s) ^ 2 := by
  rw [pRatio_def, normalizedLoss_def, mul_pow, div_pow, sqrt_pow_nonneg hβ₂.le s, div_pow, mul_pow,
    Real.sq_sqrt (pow_nonneg hβ₂.le s), inv_pow]
  have h1 : β₁ ^ s ≠ 0 := pow_ne_zero s hβ₁.ne'
  have h2 : β₂ ^ s ≠ 0 := pow_ne_zero s hβ₂.ne'
  field_simp [h1, h2]

/-- Algorithm 2's learning rate with `p = β₁ / √β₂` and `v_s = β₁⁻ˢ g_s` equals Algorithm 1's
learning rate `adamLearningRate`. -/
theorem ftrlLearningRate_eq_adamLearningRate {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (α : ℕ → ℝ) (g : ℕ → ℝ) (t : ℕ) :
    ftrlLearningRate (pRatio β₁ β₂) α (normalizedLoss β₁ g) t =
      adamLearningRate β₁ β₂ α g t := by
  simp only [ftrlLearningRate, adamLearningRate]
  congr 3
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  exact pRatio_pow_mul_normalizedLoss_sq hβ₁ hβ₂ g s

/-- Algorithm 2's regularized objective equals Algorithm 1's regularized objective. -/
theorem ftrlObjective_eq_adamObjective {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (α : ℕ → ℝ) (g : ℕ → ℝ) (t : ℕ) (x : ℝ) :
    ftrlObjective (pRatio β₁ β₂) α (normalizedLoss β₁ g) t x =
      adamObjective β₁ β₂ α g t x := by
  simp only [ftrlObjective, adamObjective, ftrlLearningRate_eq_adamLearningRate hβ₁ hβ₂,
    normalizedLoss_def]

/-- Algorithm 2's unclipped update equals Algorithm 1's unclipped update. -/
theorem ftrlUnclippedUpdate_eq_adamUnclippedUpdate {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (α : ℕ → ℝ) (g : ℕ → ℝ) (t : ℕ) :
    ftrlUnclippedUpdate (pRatio β₁ β₂) α (normalizedLoss β₁ g) t =
      adamUnclippedUpdate β₁ β₂ α g t := by
  simp only [ftrlUnclippedUpdate, adamUnclippedUpdate,
    ftrlLearningRate_eq_adamLearningRate hβ₁ hβ₂, normalizedLoss_def]

/-- Algorithm 2's clipped update equals Algorithm 1's clipped update. -/
theorem ftrlUpdate_eq_adamUpdate {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (D : ℝ)
    (α : ℕ → ℝ) (g : ℕ → ℝ) (t : ℕ) :
    ftrlUpdate (pRatio β₁ β₂) D α (normalizedLoss β₁ g) t =
      adamUpdate β₁ β₂ D α g t := by
  simp only [ftrlUpdate, adamUpdate, ftrlUnclippedUpdate_eq_adamUnclippedUpdate hβ₁ hβ₂]

/-- `β₁`-discounted regret equals `β₁^T` times the non-discounted FTRL regret
on `v_s = β₁⁻ˢ g_s`. -/
theorem discountedRegret_eq_mul_ftrlRegret (β₁ : ℝ) (g : ℕ → ℝ) (Δ : ℕ → ℝ) (T : ℕ) (u : ℝ) :
    discountedRegret β₁ g Δ T u = β₁ ^ T * ftrlRegret (normalizedLoss β₁ g) Δ T u := by
  simp only [discountedRegret, ftrlRegret, normalizedLoss_def]

/-- Direct coordinate update identity showing that Algorithm 1's unclipped update equals
`-α_t * (∑_{s=0}^{t-1} β₁^{t-1-s} g_s) / √(∑_{s=0}^{t-1} β₂^{t-1-s} g_s²)`. -/
theorem adamUnclippedUpdate_eq_discounted_sum_ratio {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (α : ℕ → ℝ) (g : ℕ → ℝ) :
    ∀ {t : ℕ}, 1 ≤ t →
      adamUnclippedUpdate β₁ β₂ α g t =
        -α t * ((∑ s ∈ Finset.range t, β₁ ^ (t - 1 - s) * g s) /
          Real.sqrt (∑ s ∈ Finset.range t, β₂ ^ (t - 1 - s) * (g s) ^ 2)) := by
  intro t _
  unfold adamUnclippedUpdate adamLearningRate pRatio
  have hβ₁_ne : β₁ ≠ 0 := hβ₁.ne'
  have hβ₂_ne : β₂ ≠ 0 := hβ₂.ne'
  have hsqrt_ne : Real.sqrt β₂ ≠ 0 := (Real.sqrt_pos.mpr hβ₂).ne'
  have hnum : (β₁ ^ (t - 1)) * ∑ s ∈ Finset.range t, (β₁ ^ s)⁻¹ * g s =
      ∑ s ∈ Finset.range t, β₁ ^ (t - 1 - s) * g s := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs_le : s ≤ t - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hs)
    rw [← mul_assoc, ← pow_sub₀ β₁ hβ₁_ne hs_le]
  have hden : (Real.sqrt β₂) ^ (t - 1) *
      Real.sqrt (∑ s ∈ Finset.range t, (β₂ ^ s)⁻¹ * (g s) ^ 2) =
      Real.sqrt (∑ s ∈ Finset.range t, β₂ ^ (t - 1 - s) * (g s) ^ 2) := by
    rw [sqrt_pow_nonneg hβ₂.le (t - 1), ← Real.sqrt_mul (pow_nonneg hβ₂.le _), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs_le : s ≤ t - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hs)
    rw [← mul_assoc, ← pow_sub₀ β₂ hβ₂_ne hs_le]
  rw [div_pow, neg_mul, neg_mul]
  congr 1
  calc
    α t * (β₁ ^ (t - 1) / (Real.sqrt β₂) ^ (t - 1) /
        Real.sqrt (∑ s ∈ Finset.range t, (β₂ ^ s)⁻¹ * (g s) ^ 2)) *
        ∑ s ∈ Finset.range t, (β₁ ^ s)⁻¹ * g s
      = α t * ((β₁ ^ (t - 1) * ∑ s ∈ Finset.range t, (β₁ ^ s)⁻¹ * g s) /
          ((Real.sqrt β₂) ^ (t - 1) *
            Real.sqrt (∑ s ∈ Finset.range t, (β₂ ^ s)⁻¹ * (g s) ^ 2))) := by ring
    _ = α t * ((∑ s ∈ Finset.range t, β₁ ^ (t - 1 - s) * g s) /
          Real.sqrt (∑ s ∈ Finset.range t, β₂ ^ (t - 1 - s) * (g s) ^ 2)) := by
        rw [hnum, hden]

/-! ### Positivity, monotonicity, and convex minimization properties -/

/-- Strict positivity of `ftrlLearningRate` when `0 < p`, `0 < α t`, `1 ≤ t`, and `v 0 ≠ 0`. -/
theorem ftrlLearningRate_pos {p : ℝ} (hp : 0 < p) {α : ℕ → ℝ} {v : ℕ → ℝ} {t : ℕ}
    (hα : 0 < α t) (ht : 1 ≤ t) (hv0 : v 0 ≠ 0) :
    0 < ftrlLearningRate p α v t := by
  unfold ftrlLearningRate
  refine mul_pos hα (div_pos (pow_pos hp _) (Real.sqrt_pos.mpr ?_))
  have h0_mem : 0 ∈ Finset.range t := Finset.mem_range.mpr ht
  have h0_pos : 0 < (p ^ 0 * v 0) ^ 2 := by
    simp only [pow_zero, one_mul]
    exact sq_pos_of_ne_zero hv0
  exact lt_of_lt_of_le h0_pos
    (Finset.single_le_sum (f := fun s ↦ (p ^ s * v s) ^ 2) (fun s _ ↦ sq_nonneg _) h0_mem)

/-- Non-increasing property of `ftrlLearningRate` when `0 < p ≤ 1`, `α (t + 1) ≤ α t`,
`0 ≤ α (t + 1)`, `1 ≤ t`, and `v 0 ≠ 0`. -/
theorem ftrlLearningRate_antitone {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {α : ℕ → ℝ} {v : ℕ → ℝ}
    {t : ℕ} (hα_nonneg : 0 ≤ α (t + 1)) (hα_anti : α (t + 1) ≤ α t) (ht : 1 ≤ t)
    (hv0 : v 0 ≠ 0) :
    ftrlLearningRate p α v (t + 1) ≤ ftrlLearningRate p α v t := by
  unfold ftrlLearningRate
  have hQ_t_pos : 0 < ∑ s ∈ Finset.range t, (p ^ s * v s) ^ 2 := by
    have h0_mem : 0 ∈ Finset.range t := Finset.mem_range.mpr ht
    exact lt_of_lt_of_le (by simpa using sq_pos_of_ne_zero hv0)
      (Finset.single_le_sum (f := fun s ↦ (p ^ s * v s) ^ 2) (fun s _ ↦ sq_nonneg _) h0_mem)
  have hQ_le : ∑ s ∈ Finset.range t, (p ^ s * v s) ^ 2 ≤
      ∑ s ∈ Finset.range (t + 1), (p ^ s * v s) ^ 2 := by
    rw [Finset.sum_range_succ]
    linarith [sq_nonneg (p ^ t * v t)]
  have hsqrt_pos : 0 < Real.sqrt (∑ s ∈ Finset.range t, (p ^ s * v s) ^ 2) :=
    Real.sqrt_pos.mpr hQ_t_pos
  have hsqrt_le : Real.sqrt (∑ s ∈ Finset.range t, (p ^ s * v s) ^ 2) ≤
      Real.sqrt (∑ s ∈ Finset.range (t + 1), (p ^ s * v s) ^ 2) :=
    Real.sqrt_le_sqrt hQ_le
  have hpow_le : p ^ t ≤ p ^ (t - 1) := by
    cases t with
    | zero => omega
    | succ k =>
      simp only [Nat.add_sub_cancel]
      exact pow_le_pow_of_le_one hp0.le hp1 (Nat.le_succ k)
  have hfrac : p ^ t / Real.sqrt (∑ s ∈ Finset.range (t + 1), (p ^ s * v s) ^ 2) ≤
      p ^ (t - 1) / Real.sqrt (∑ s ∈ Finset.range t, (p ^ s * v s) ^ 2) :=
    div_le_div₀ (pow_nonneg hp0.le _) hpow_le hsqrt_pos hsqrt_le
  have hfrac_nonneg :
      0 ≤ p ^ t / Real.sqrt (∑ s ∈ Finset.range (t + 1), (p ^ s * v s) ^ 2) :=
    div_nonneg (pow_nonneg hp0.le _) (Real.sqrt_nonneg _)
  simpa only [Nat.add_sub_cancel] using
    mul_le_mul hα_anti hfrac hfrac_nonneg (hα_nonneg.trans hα_anti)

/-- Completing the square for `ftrlObjective`:
`F_t(x) - F_t(y) = ((y + η_t S_{t-1}) / η_t) * (x - y) + (x - y)² / (2 η_t)`. -/
theorem ftrlObjective_sub_eq (p : ℝ) (α : ℕ → ℝ) (v : ℕ → ℝ) (t : ℕ) (x y : ℝ) :
    ftrlObjective p α v t x - ftrlObjective p α v t y =
      (y / ftrlLearningRate p α v t + ∑ s ∈ Finset.range t, v s) * (x - y) +
        (x - y) ^ 2 / (2 * ftrlLearningRate p α v t) := by
  unfold ftrlObjective
  ring

/-- On the unbounded domain `Set.univ`, `ftrlUnclippedUpdate p α v t` globally minimizes
`ftrlObjective p α v t` whenever `0 < ftrlLearningRate p α v t`. -/
theorem isMinOn_ftrlUnclippedUpdate_univ {p : ℝ} {α : ℕ → ℝ} {v : ℕ → ℝ} {t : ℕ}
    (hη : 0 < ftrlLearningRate p α v t) :
    IsMinOn (ftrlObjective p α v t) Set.univ (ftrlUnclippedUpdate p α v t) := by
  intro x _
  set η := ftrlLearningRate p α v t
  set S := ∑ s ∈ Finset.range t, v s
  set Δbar := ftrlUnclippedUpdate p α v t
  have hΔ : Δbar = -η * S := rfl
  have h0 : Δbar / η + S = 0 := by
    rw [hΔ]
    field_simp [hη.ne']
    ring
  have hdiff : ftrlObjective p α v t x - ftrlObjective p α v t Δbar =
      (Δbar / η + S) * (x - Δbar) + (x - Δbar) ^ 2 / (2 * η) :=
    ftrlObjective_sub_eq p α v t x Δbar
  rw [h0, zero_mul, zero_add] at hdiff
  have hsq : 0 ≤ (x - Δbar) ^ 2 / (2 * η) := div_nonneg (sq_nonneg _) (by linarith)
  change ftrlObjective p α v t Δbar ≤ ftrlObjective p α v t x
  linarith

/-- On the bounded domain `Set.Icc (-D) D`, `ftrlUpdate p D α v t` minimizes
`ftrlObjective p α v t` over `Set.Icc (-D) D` whenever `0 < ftrlLearningRate p α v t`. -/
theorem isMinOn_ftrlUpdate_Icc {p D : ℝ} {α : ℕ → ℝ} {v : ℕ → ℝ} {t : ℕ}
    (hη : 0 < ftrlLearningRate p α v t) :
    IsMinOn (ftrlObjective p α v t) (Set.Icc (-D) D) (ftrlUpdate p D α v t) := by
  intro x hx
  obtain ⟨hx1, hx2⟩ := Set.mem_Icc.mp hx
  set η := ftrlLearningRate p α v t
  set S := ∑ s ∈ Finset.range t, v s
  set Δbar := ftrlUnclippedUpdate p α v t
  set Δ := ftrlUpdate p D α v t
  have hΔ_def : Δ = clipToRadius D Δbar := rfl
  have hΔbar : Δbar = -η * S := rfl
  have hS : S = -Δbar / η := by
    rw [hΔbar]
    field_simp [hη.ne']
  have hlin : 0 ≤ (Δ / η + S) * (x - Δ) := by
    rw [hS, ← add_div, ← sub_eq_add_neg, div_mul_eq_mul_div]
    refine div_nonneg ?_ hη.le
    rw [hΔ_def, clipToRadius_def]
    rcases le_total (-D) (min D Δbar) with h1 | h1
    · rw [max_eq_right h1]
      rcases le_total D Δbar with h2 | h2
      · rw [min_eq_left h2]
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · rw [min_eq_right h2, sub_self, zero_mul]
    · rw [max_eq_left h1]
      rcases le_total D Δbar with h2 | h2
      · have hD_le : D ≤ -D := by rwa [min_eq_left h2] at h1
        have hx_eq : x = -D := by linarith
        rw [hx_eq, sub_self, mul_zero]
      · have hΔbar_le : Δbar ≤ -D := by rwa [min_eq_right h2] at h1
        exact mul_nonneg (by linarith) (by linarith)
  have hdiff : ftrlObjective p α v t x - ftrlObjective p α v t Δ =
      (Δ / η + S) * (x - Δ) + (x - Δ) ^ 2 / (2 * η) :=
    ftrlObjective_sub_eq p α v t x Δ
  have hsq : 0 ≤ (x - Δ) ^ 2 / (2 * η) := div_nonneg (sq_nonneg _) (by linarith)
  change ftrlObjective p α v t Δ ≤ ftrlObjective p α v t x
  linarith

/-! ### Properties of `maxUpdateNorm` and consecutive update difference -/

/-- Nonnegativity of `maxUpdateNorm Δ hT`. -/
theorem maxUpdateNorm_nonneg (Δ : ℕ → ℝ) {T : ℕ} (hT : 1 ≤ T) :
    0 ≤ maxUpdateNorm Δ hT := by
  have h1 : 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨le_rfl, hT⟩
  exact (abs_nonneg (Δ 1)).trans (Finset.le_sup' (fun t ↦ |Δ t|) h1)

/-- For any `t ∈ Finset.Icc 1 T`, `|Δ t| ≤ maxUpdateNorm Δ hT`. -/
theorem abs_le_maxUpdateNorm (Δ : ℕ → ℝ) {T : ℕ} (hT : 1 ≤ T) {t : ℕ}
    (ht : t ∈ Finset.Icc 1 T) :
    |Δ t| ≤ maxUpdateNorm Δ hT :=
  Finset.le_sup' (fun s ↦ |Δ s|) ht

/-- If `Δ t ∈ [-D, D]` for all `t ∈ [T]`, then `maxUpdateNorm Δ hT ≤ D`. -/
theorem maxUpdateNorm_le_of_mem_Icc {Δ : ℕ → ℝ} {D : ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hmem : ∀ t ∈ Finset.Icc 1 T, Δ t ∈ Set.Icc (-D) D) :
    maxUpdateNorm Δ hT ≤ D := by
  unfold maxUpdateNorm
  rw [Finset.sup'_le_iff]
  intro t ht
  exact abs_le.mpr (hmem t ht)

/-- Consecutive unclipped update recurrence: for `t ≥ 1`,
`Δ̄_{t+1} = c_t * Δ̄_t + w_t` where `c_t = (α_{t+1} / α_t) * p * (√Q_{t-1} / √Q_t)` and
`w_t = -α_{t+1} * (p^t v_t) / √Q_t`. -/
theorem ftrlUnclippedUpdate_succ_eq {p : ℝ} (hp : 0 < p) {α : ℕ → ℝ} {v : ℕ → ℝ} {t : ℕ}
    (hα_pos : 0 < α t) (ht : 1 ≤ t) (hv0 : v 0 ≠ 0) :
    let Q_prev := ∑ s ∈ Finset.range t, (p ^ s * v s) ^ 2
    let Q_curr := ∑ s ∈ Finset.range (t + 1), (p ^ s * v s) ^ 2
    let c := (α (t + 1) / α t) * p * (Real.sqrt Q_prev / Real.sqrt Q_curr)
    let w := -α (t + 1) * (p ^ t * v t / Real.sqrt Q_curr)
    ftrlUnclippedUpdate p α v (t + 1) = c * ftrlUnclippedUpdate p α v t + w := by
  intro Q_prev Q_curr c w
  have hQ_prev_pos : 0 < Q_prev := by
    have h0_mem : 0 ∈ Finset.range t := Finset.mem_range.mpr ht
    exact lt_of_lt_of_le (by simpa using sq_pos_of_ne_zero hv0)
      (Finset.single_le_sum (f := fun s ↦ (p ^ s * v s) ^ 2) (fun s _ ↦ sq_nonneg _) h0_mem)
  have hQ_curr_pos : 0 < Q_curr := by
    have hle : Q_prev ≤ Q_curr := by
      dsimp only [Q_prev, Q_curr]
      rw [Finset.sum_range_succ]
      linarith [sq_nonneg (p ^ t * v t)]
    exact lt_of_lt_of_le hQ_prev_pos hle
  set A := Real.sqrt Q_prev
  set B := Real.sqrt Q_curr
  have hs_prev : A ≠ 0 := (Real.sqrt_pos.mpr hQ_prev_pos).ne'
  have hs_curr : B ≠ 0 := (Real.sqrt_pos.mpr hQ_curr_pos).ne'
  have h1 : ftrlUnclippedUpdate p α v (t + 1) =
      -α (t + 1) * (p ^ t / B) * (∑ s ∈ Finset.range t, v s + v t) := by
    unfold ftrlUnclippedUpdate ftrlLearningRate
    change -(α (t + 1) * (p ^ (t + 1 - 1) / B)) * ∑ s ∈ Finset.range (t + 1), v s = _
    rw [Nat.add_sub_cancel, Finset.sum_range_succ]
    ring
  have h2 : ftrlUnclippedUpdate p α v t =
      -α t * (p ^ (t - 1) / A) * ∑ s ∈ Finset.range t, v s := by
    unfold ftrlUnclippedUpdate ftrlLearningRate
    change -(α t * (p ^ (t - 1) / A)) * ∑ s ∈ Finset.range t, v s = _
    ring
  have hc_eq : c = (α (t + 1) / α t) * p * (A / B) := rfl
  have hw_eq : w = -α (t + 1) * (p ^ t * v t / B) := rfl
  rw [h1, h2, hc_eq, hw_eq]
  cases t with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel, pow_succ]
    field_simp [hα_pos.ne', hs_prev, hs_curr, hp.ne']
    ring

/-- Step-difference bound `|Δ_t - Δ_{t+1}| ≤ 2 * D_T` for all `t ∈ [T]` (including `t = T`)
for unclipped updates `Δ = ftrlUnclippedUpdate p α v`, whenever `0 < p ≤ 1`,
`0 < α (t + 1) ≤ α t`, and `v 0 ≠ 0`. -/
theorem abs_ftrlUnclippedUpdate_sub_succ_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {α : ℕ → ℝ} {v : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hα_pos : ∀ t ∈ Finset.Icc 1 (T + 1), 0 < α t)
    (hα_anti : ∀ t ∈ Finset.Icc 1 T, α (t + 1) ≤ α t) (hv0 : v 0 ≠ 0)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    |ftrlUnclippedUpdate p α v t - ftrlUnclippedUpdate p α v (t + 1)| ≤
      2 * maxUpdateNorm (ftrlUnclippedUpdate p α v) hT := by
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
  have h1_mem : 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨le_rfl, hT⟩
  have hα1_pos : 0 < α 1 := hα_pos 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have hαt_pos : 0 < α t := hα_pos t (Finset.mem_Icc.mpr ⟨ht1, by omega⟩)
  have hαt1_pos : 0 < α (t + 1) := hα_pos (t + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hαt1_le_t : α (t + 1) ≤ α t := hα_anti t ht
  have hαt1_le_1 : α (t + 1) ≤ α 1 := by
    have h_step : ∀ k, 1 ≤ k → k ≤ T + 1 → α k ≤ α 1 := by
      intro k hk1 hkT
      induction k with
      | zero => omega
      | succ m ih =>
        by_cases hm : m = 0
        · rw [hm]
        · have hm1 : 1 ≤ m := by omega
          exact (hα_anti m (Finset.mem_Icc.mpr ⟨hm1, by omega⟩)).trans (ih hm1 (by omega))
    exact h_step (t + 1) (by omega) (by omega)
  have hΔ1 : |ftrlUnclippedUpdate p α v 1| = α 1 := by
    unfold ftrlUnclippedUpdate ftrlLearningRate
    simp only [Nat.sub_self, pow_zero, Finset.range_one, Finset.sum_singleton, one_mul,
      Real.sqrt_sq_eq_abs, abs_neg, abs_mul, abs_div, abs_abs]
    rw [abs_of_pos hα1_pos, abs_one]
    have hv0_abs : |v 0| ≠ 0 := abs_ne_zero.mpr hv0
    field_simp [hv0_abs]
  set Q_prev := ∑ s ∈ Finset.range t, (p ^ s * v s) ^ 2
  set Q_curr := ∑ s ∈ Finset.range (t + 1), (p ^ s * v s) ^ 2
  have hQ_prev_pos : 0 < Q_prev := by
    have h0_mem : 0 ∈ Finset.range t := Finset.mem_range.mpr ht1
    exact lt_of_lt_of_le (by simpa using sq_pos_of_ne_zero hv0)
      (Finset.single_le_sum (f := fun s ↦ (p ^ s * v s) ^ 2) (fun s _ ↦ sq_nonneg _) h0_mem)
  have hQ_le : Q_prev ≤ Q_curr := by
    dsimp only [Q_prev, Q_curr]
    rw [Finset.sum_range_succ]
    linarith [sq_nonneg (p ^ t * v t)]
  have hQ_curr_pos : 0 < Q_curr := lt_of_lt_of_le hQ_prev_pos hQ_le
  set c := (α (t + 1) / α t) * p * (Real.sqrt Q_prev / Real.sqrt Q_curr)
  set w := -α (t + 1) * (p ^ t * v t / Real.sqrt Q_curr)
  have hc0 : 0 ≤ c := mul_nonneg (mul_nonneg (div_nonneg hαt1_pos.le hαt_pos.le) hp0.le)
    (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hc1 : c ≤ 1 := by
    have h1 : α (t + 1) / α t ≤ 1 := (div_le_one hαt_pos).mpr hαt1_le_t
    have h2 : Real.sqrt Q_prev / Real.sqrt Q_curr ≤ 1 :=
      (div_le_one (Real.sqrt_pos.mpr hQ_curr_pos)).mpr (Real.sqrt_le_sqrt hQ_le)
    nlinarith [mul_nonneg (div_nonneg hαt1_pos.le hαt_pos.le) hp0.le]
  have hw_le : |w| ≤ α 1 := by
    dsimp only [w]
    rw [abs_mul, abs_neg, abs_of_pos hαt1_pos, abs_div, abs_of_pos (Real.sqrt_pos.mpr hQ_curr_pos)]
    have hterm : (p ^ t * v t) ^ 2 ≤ Q_curr := by
      dsimp only [Q_curr]
      rw [Finset.sum_range_succ]
      linarith [show 0 ≤ ∑ s ∈ Finset.range t, (p ^ s * v s) ^ 2 from
        Finset.sum_nonneg fun s _ ↦ sq_nonneg _]
    have hdiv_le : |p ^ t * v t| / Real.sqrt Q_curr ≤ 1 :=
      (div_le_one (Real.sqrt_pos.mpr hQ_curr_pos)).mpr
        (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hterm)
    nlinarith
  have hrec := ftrlUnclippedUpdate_succ_eq hp0 hαt_pos ht1 hv0
  dsimp only at hrec
  set Δt := ftrlUnclippedUpdate p α v t
  set Δt1 := ftrlUnclippedUpdate p α v (t + 1)
  have hdiff_id : Δt - Δt1 = (1 - c) * Δt - w := by rw [hrec]; ring
  calc
    |Δt - Δt1| = |(1 - c) * Δt - w| := by rw [hdiff_id]
    _ ≤ |(1 - c) * Δt| + |w| := abs_sub _ _
    _ = (1 - c) * |Δt| + |w| := by rw [abs_mul, abs_of_nonneg (by linarith)]
    _ ≤ 1 * |Δt| + α 1 := by nlinarith [abs_nonneg Δt]
    _ = |ftrlUnclippedUpdate p α v t| + |ftrlUnclippedUpdate p α v 1| := by rw [one_mul, hΔ1]
    _ ≤ maxUpdateNorm (ftrlUnclippedUpdate p α v) hT +
          maxUpdateNorm (ftrlUnclippedUpdate p α v) hT :=
        add_le_add (abs_le_maxUpdateNorm (ftrlUnclippedUpdate p α v) hT ht)
          (abs_le_maxUpdateNorm (ftrlUnclippedUpdate p α v) hT h1_mem)
    _ = 2 * maxUpdateNorm (ftrlUnclippedUpdate p α v) hT := by ring

/-- Clipped version of `abs_ftrlUnclippedUpdate_sub_succ_le`: on `[-D, D]` (`0 < D`),
`|ftrlUpdate p D α v t - ftrlUpdate p D α v (t + 1)| ≤ 2 * maxUpdateNorm (ftrlUpdate p D α v) hT`
for all `t ∈ [T]`. -/
theorem abs_ftrlUpdate_sub_succ_le {p D : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hD : 0 < D)
    {α : ℕ → ℝ} {v : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hα_pos : ∀ t ∈ Finset.Icc 1 (T + 1), 0 < α t)
    (hα_anti : ∀ t ∈ Finset.Icc 1 T, α (t + 1) ≤ α t) (hv0 : v 0 ≠ 0)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    |ftrlUpdate p D α v t - ftrlUpdate p D α v (t + 1)| ≤
      2 * maxUpdateNorm (ftrlUpdate p D α v) hT := by
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
  have h1_mem : 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨le_rfl, hT⟩
  have hα1_pos : 0 < α 1 := hα_pos 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have hΔbar1 : |ftrlUnclippedUpdate p α v 1| = α 1 := by
    unfold ftrlUnclippedUpdate ftrlLearningRate
    simp only [Nat.sub_self, pow_zero, Finset.range_one, Finset.sum_singleton, one_mul,
      Real.sqrt_sq_eq_abs, abs_neg, abs_mul, abs_div, abs_abs]
    rw [abs_of_pos hα1_pos, abs_one]
    have hv0_abs : |v 0| ≠ 0 := abs_ne_zero.mpr hv0
    field_simp [hv0_abs]
  rcases le_or_gt (α 1) D with hαD | hαD
  · have hΔ1_eq : ftrlUpdate p D α v 1 = ftrlUnclippedUpdate p α v 1 :=
      clipToRadius_eq_self (hΔbar1.le.trans hαD)
    have hΔ1_abs : |ftrlUpdate p D α v 1| = α 1 := by rw [hΔ1_eq, hΔbar1]
    by_cases hclip_t : |ftrlUnclippedUpdate p α v t| ≤ D
    · have hΔt_eq : ftrlUpdate p D α v t = ftrlUnclippedUpdate p α v t :=
        clipToRadius_eq_self hclip_t
      have hαt_pos : 0 < α t := hα_pos t (Finset.mem_Icc.mpr ⟨ht1, by omega⟩)
      have hαt1_pos : 0 < α (t + 1) := hα_pos (t + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hαt1_le_t : α (t + 1) ≤ α t := hα_anti t ht
      have hαt1_le_1 : α (t + 1) ≤ α 1 := by
        have h_step : ∀ k, 1 ≤ k → k ≤ T + 1 → α k ≤ α 1 := by
          intro k hk1 hkT
          induction k with
          | zero => omega
          | succ m ih =>
            by_cases hm : m = 0
            · rw [hm]
            · have hm1 : 1 ≤ m := by omega
              exact (hα_anti m (Finset.mem_Icc.mpr ⟨hm1, by omega⟩)).trans (ih hm1 (by omega))
        exact h_step (t + 1) (by omega) (by omega)
      set Q_prev := ∑ s ∈ Finset.range t, (p ^ s * v s) ^ 2
      set Q_curr := ∑ s ∈ Finset.range (t + 1), (p ^ s * v s) ^ 2
      have hQ_prev_pos : 0 < Q_prev := by
        have h0_mem : 0 ∈ Finset.range t := Finset.mem_range.mpr ht1
        exact lt_of_lt_of_le (by simpa using sq_pos_of_ne_zero hv0)
          (Finset.single_le_sum (f := fun s ↦ (p ^ s * v s) ^ 2) (fun s _ ↦ sq_nonneg _) h0_mem)
      have hQ_le : Q_prev ≤ Q_curr := by
        dsimp only [Q_prev, Q_curr]
        rw [Finset.sum_range_succ]
        linarith [sq_nonneg (p ^ t * v t)]
      have hQ_curr_pos : 0 < Q_curr := lt_of_lt_of_le hQ_prev_pos hQ_le
      set c := (α (t + 1) / α t) * p * (Real.sqrt Q_prev / Real.sqrt Q_curr)
      set w := -α (t + 1) * (p ^ t * v t / Real.sqrt Q_curr)
      have hc0 : 0 ≤ c := mul_nonneg (mul_nonneg (div_nonneg hαt1_pos.le hαt_pos.le) hp0.le)
        (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      have hc1 : c ≤ 1 := by
        have h1 : α (t + 1) / α t ≤ 1 := (div_le_one hαt_pos).mpr hαt1_le_t
        have h2 : Real.sqrt Q_prev / Real.sqrt Q_curr ≤ 1 :=
          (div_le_one (Real.sqrt_pos.mpr hQ_curr_pos)).mpr (Real.sqrt_le_sqrt hQ_le)
        nlinarith [mul_nonneg (div_nonneg hαt1_pos.le hαt_pos.le) hp0.le]
      have hw_le : |w| ≤ α 1 := by
        dsimp only [w]
        rw [abs_mul, abs_neg, abs_of_pos hαt1_pos, abs_div,
          abs_of_pos (Real.sqrt_pos.mpr hQ_curr_pos)]
        have hterm : (p ^ t * v t) ^ 2 ≤ Q_curr := by
          dsimp only [Q_curr]
          rw [Finset.sum_range_succ]
          linarith [show 0 ≤ ∑ s ∈ Finset.range t, (p ^ s * v s) ^ 2 from
            Finset.sum_nonneg fun s _ ↦ sq_nonneg _]
        have hdiv_le : |p ^ t * v t| / Real.sqrt Q_curr ≤ 1 :=
          (div_le_one (Real.sqrt_pos.mpr hQ_curr_pos)).mpr
            (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hterm)
        nlinarith
      have hrec := ftrlUnclippedUpdate_succ_eq hp0 hαt_pos ht1 hv0
      dsimp only at hrec
      set Δbar_t := ftrlUnclippedUpdate p α v t
      set Δbar_t1 := ftrlUnclippedUpdate p α v (t + 1)
      calc
        |ftrlUpdate p D α v t - ftrlUpdate p D α v (t + 1)|
          ≤ |Δbar_t - Δbar_t1| := abs_clipToRadius_sub_le D _ _
        _ = |(1 - c) * Δbar_t - w| := by rw [show Δbar_t - Δbar_t1 = (1 - c) * Δbar_t - w by
            rw [hrec]; ring]
        _ ≤ |(1 - c) * Δbar_t| + |w| := abs_sub _ _
        _ = (1 - c) * |Δbar_t| + |w| := by rw [abs_mul, abs_of_nonneg (by linarith)]
        _ ≤ |Δbar_t| + α 1 := by nlinarith [abs_nonneg Δbar_t]
        _ = |ftrlUpdate p D α v t| + |ftrlUpdate p D α v 1| := by rw [hΔt_eq, hΔ1_abs]
        _ ≤ maxUpdateNorm (ftrlUpdate p D α v) hT + maxUpdateNorm (ftrlUpdate p D α v) hT :=
            add_le_add (abs_le_maxUpdateNorm (ftrlUpdate p D α v) hT ht)
              (abs_le_maxUpdateNorm (ftrlUpdate p D α v) hT h1_mem)
        _ = 2 * maxUpdateNorm (ftrlUpdate p D α v) hT := by ring
    · push Not at hclip_t
      have hΔt_abs : |ftrlUpdate p D α v t| = D := by
        unfold ftrlUpdate clipToRadius
        rcases le_or_gt 0 (ftrlUnclippedUpdate p α v t) with hpos | hneg
        · have hgt : D < ftrlUnclippedUpdate p α v t := by
            rwa [abs_of_nonneg hpos] at hclip_t
          rw [min_eq_left hgt.le, max_eq_right (by linarith), abs_of_pos hD]
        · have hlt : ftrlUnclippedUpdate p α v t < -D := by
            linarith [abs_of_neg hneg]
          rw [min_eq_right (by linarith), max_eq_left hlt.le, abs_neg, abs_of_pos hD]
      calc
        |ftrlUpdate p D α v t - ftrlUpdate p D α v (t + 1)|
          ≤ |ftrlUpdate p D α v t| + |ftrlUpdate p D α v (t + 1)| := abs_sub _ _
        _ ≤ D + D := add_le_add (abs_clipToRadius_le hD.le _) (abs_clipToRadius_le hD.le _)
        _ = 2 * |ftrlUpdate p D α v t| := by rw [hΔt_abs]; ring
        _ ≤ 2 * maxUpdateNorm (ftrlUpdate p D α v) hT := by
            gcongr; exact abs_le_maxUpdateNorm (ftrlUpdate p D α v) hT ht
  · have hΔ1_abs : |ftrlUpdate p D α v 1| = D := by
      unfold ftrlUpdate clipToRadius
      rcases le_or_gt 0 (ftrlUnclippedUpdate p α v 1) with hpos | hneg
      · have hgt : D < ftrlUnclippedUpdate p α v 1 := by
          rw [abs_of_nonneg hpos] at hΔbar1; linarith
        rw [min_eq_left hgt.le, max_eq_right (by linarith), abs_of_pos hD]
      · have hlt : ftrlUnclippedUpdate p α v 1 < -D := by linarith [abs_of_neg hneg]
        rw [min_eq_right (by linarith), max_eq_left hlt.le, abs_neg, abs_of_pos hD]
    calc
      |ftrlUpdate p D α v t - ftrlUpdate p D α v (t + 1)|
        ≤ |ftrlUpdate p D α v t| + |ftrlUpdate p D α v (t + 1)| := abs_sub _ _
      _ ≤ D + D := add_le_add (abs_clipToRadius_le hD.le _) (abs_clipToRadius_le hD.le _)
      _ = 2 * |ftrlUpdate p D α v 1| := by rw [hΔ1_abs]; ring
      _ ≤ 2 * maxUpdateNorm (ftrlUpdate p D α v) hT := by
          gcongr; exact abs_le_maxUpdateNorm (ftrlUpdate p D α v) hT h1_mem

/-! ### Bias-correction absorption bridge to `Optimization.adamRollout` -/

/-- Closed-form first moment of `Optimization.adamRollout` from `AdamState.init 0` under a
gradient sequence `g : ℕ → ℝ`:
`m_t = (1 - β₁) * ∑_{s=0}^{t-1} β₁^{t-1-s} g_s`. -/
theorem adamRollout_firstMoment_eq_discounted_sum (cfg : Optimization.AdamParams)
    (g : ℕ → ℝ) (t : ℕ) :
    (Optimization.adamRollout cfg (fun k _ _ ↦ g k) t (Optimization.AdamState.init 0)).firstMoment
        () =
      (1 - cfg.beta1) * ∑ s ∈ Finset.range t, cfg.beta1 ^ (t - 1 - s) * g s := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [Optimization.adamRollout_succ, Optimization.adamRollout_step,
      Optimization.AdamState.init_step, zero_add, Optimization.adamStep_firstMoment, ih,
      Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul,
      Finset.mul_sum, Finset.mul_sum, mul_add]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs_lt : s < k := Finset.mem_range.mp hs
    have hexp : k - s = (k - 1 - s) + 1 := by omega
    rw [hexp, pow_succ']
    ring

/-- Closed-form second moment of `Optimization.adamRollout` from `AdamState.init 0` under a
gradient sequence `g : ℕ → ℝ`:
`v_t = (1 - β₂) * ∑_{s=0}^{t-1} β₂^{t-1-s} g_s²`. -/
theorem adamRollout_secondMoment_eq_discounted_sum (cfg : Optimization.AdamParams)
    (g : ℕ → ℝ) (t : ℕ) :
    (Optimization.adamRollout cfg (fun k _ _ ↦ g k) t (Optimization.AdamState.init 0)).secondMoment
        () =
      (1 - cfg.beta2) * ∑ s ∈ Finset.range t, cfg.beta2 ^ (t - 1 - s) * (g s) ^ 2 := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [Optimization.adamRollout_succ, Optimization.adamRollout_step,
      Optimization.AdamState.init_step, zero_add, Optimization.adamStep_secondMoment, ih,
      Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul,
      Finset.mul_sum, Finset.mul_sum, mul_add]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs_lt : s < k := Finset.mem_range.mp hs
    have hexp : k - s = (k - 1 - s) + 1 := by omega
    rw [hexp, pow_succ']
    ring

/-- Bias-correction absorption (Section 1, Equation 1): for `1 ≤ t`, `0 < β₁, β₂ < 1`, `ε = 0`,
and effective learning rate
`lr = α_t * ((1 - β₁^t) / (1 - β₁)) / √((1 - β₂^t) / (1 - β₂))`,
the `t`-th parameter increment of `Optimization.adamRollout` equals
`adamUnclippedUpdate β₁ β₂ α g t`. -/
theorem adamRollout_params_step_eq_adamUnclippedUpdate (β₁ β₂ : ℝ) (hβ₁0 : 0 < β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1) (α : ℕ → ℝ) (g : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    let lr_t := α t * ((1 - β₁ ^ t) / (1 - β₁)) /
      Real.sqrt ((1 - β₂ ^ t) / (1 - β₂))
    let cfg : Optimization.AdamParams := { lr := lr_t, beta1 := β₁, beta2 := β₂, eps := 0 }
    let st_prev := Optimization.adamRollout cfg (fun k _ _ ↦ g k) (t - 1)
      (Optimization.AdamState.init 0)
    let st_curr := Optimization.adamRollout cfg (fun k _ _ ↦ g k) t
      (Optimization.AdamState.init 0)
    st_curr.params () - st_prev.params () = adamUnclippedUpdate β₁ β₂ α g t := by
  intro lr_t cfg st_prev st_curr
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have hst_curr : st_curr = Optimization.adamStep cfg st_prev (fun _ ↦ g k) := by
    dsimp only [st_curr, st_prev]
    rw [Nat.succ_sub_one, Optimization.adamRollout_succ, Optimization.adamRollout_step,
      Optimization.AdamState.init_step, zero_add]
  have hm : st_curr.firstMoment () =
      (1 - β₁) * ∑ s ∈ Finset.range (k + 1), β₁ ^ (k - s) * g s := by
    have h1 := adamRollout_firstMoment_eq_discounted_sum cfg g (k + 1)
    simpa only [cfg, Nat.add_sub_cancel] using h1
  have hv : st_curr.secondMoment () =
      (1 - β₂) * ∑ s ∈ Finset.range (k + 1), β₂ ^ (k - s) * (g s) ^ 2 := by
    have h1 := adamRollout_secondMoment_eq_discounted_sum cfg g (k + 1)
    simpa only [cfg, Nat.add_sub_cancel] using h1
  have hstep : st_curr.step = k + 1 := by
    dsimp only [st_curr]
    rw [Optimization.adamRollout_step, Optimization.AdamState.init_step, zero_add]
  have h1b1 : 0 < 1 - β₁ := sub_pos.mpr hβ₁1
  have h1b2 : 0 < 1 - β₂ := sub_pos.mpr hβ₂1
  have h1b1t : 0 < 1 - β₁ ^ (k + 1) := sub_pos.mpr (pow_lt_one₀ hβ₁0.le hβ₁1 (Nat.succ_ne_zero k))
  have h1b2t : 0 < 1 - β₂ ^ (k + 1) := sub_pos.mpr (pow_lt_one₀ hβ₂0.le hβ₂1 (Nat.succ_ne_zero k))
  have hratio_pos : 0 < (1 - β₂ ^ (k + 1)) / (1 - β₂) := div_pos h1b2t h1b2
  have hvHat_eq : Optimization.adamSecondMomentHat cfg st_curr () =
      ((1 - β₂) / (1 - β₂ ^ (k + 1))) *
        ∑ s ∈ Finset.range (k + 1), β₂ ^ (k - s) * (g s) ^ 2 := by
    rw [Optimization.adamSecondMomentHat_def, hstep, hv]
    dsimp only [cfg]
    ring
  have hmHat_eq : Optimization.adamFirstMomentHat cfg st_curr () =
      ((1 - β₁) / (1 - β₁ ^ (k + 1))) *
        ∑ s ∈ Finset.range (k + 1), β₁ ^ (k - s) * g s := by
    rw [Optimization.adamFirstMomentHat_def, hstep, hm]
    dsimp only [cfg]
    ring
  have hsqrt_vHat : Real.sqrt (Optimization.adamSecondMomentHat cfg st_curr ()) =
      Real.sqrt ((1 - β₂) / (1 - β₂ ^ (k + 1))) *
        Real.sqrt (∑ s ∈ Finset.range (k + 1), β₂ ^ (k - s) * (g s) ^ 2) := by
    rw [hvHat_eq, Real.sqrt_mul (div_nonneg h1b2.le h1b2t.le)]
  have hinv_sqrt : Real.sqrt ((1 - β₂ ^ (k + 1)) / (1 - β₂)) *
      Real.sqrt ((1 - β₂) / (1 - β₂ ^ (k + 1))) = 1 := by
    rw [← Real.sqrt_mul hratio_pos.le, div_mul_div_cancel₀ h1b2.ne',
      div_self h1b2t.ne', Real.sqrt_one]
  rw [hst_curr, Optimization.adamStep_params_eq_hat, ← hst_curr, hmHat_eq, hsqrt_vHat,
    adamUnclippedUpdate_eq_discounted_sum_ratio hβ₁0 hβ₂0 α g (Nat.succ_pos k)]
  dsimp only [cfg, lr_t]
  simp only [Nat.succ_eq_add_one, add_zero]
  set S1 := ∑ s ∈ Finset.range (k + 1), β₁ ^ (k - s) * g s
  set S2 := Real.sqrt (∑ s ∈ Finset.range (k + 1), β₂ ^ (k - s) * (g s) ^ 2)
  set R2 := Real.sqrt ((1 - β₂ ^ (k + 1)) / (1 - β₂))
  set R2' := Real.sqrt ((1 - β₂) / (1 - β₂ ^ (k + 1)))
  calc
    st_prev.params () -
        α (k + 1) * ((1 - β₁ ^ (k + 1)) / (1 - β₁)) / R2 *
          ((1 - β₁) / (1 - β₁ ^ (k + 1)) * S1 / (R2' * S2)) -
        st_prev.params ()
      = -α (k + 1) * (((1 - β₁ ^ (k + 1)) / (1 - β₁) * ((1 - β₁) / (1 - β₁ ^ (k + 1)))) *
          (S1 / ((R2 * R2') * S2))) := by ring
    _ = -α (k + 1) * (1 * (S1 / (1 * S2))) := by
          rw [div_mul_div_cancel₀ h1b1.ne', div_self h1b1t.ne', hinv_sqrt]
    _ = -α (k + 1) * (S1 / S2) := by ring

end Papers.arxiv_2510_03478
