module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan T. Barron, "A Power Transform",
   arXiv:2502.10647 (v1), https://arxiv.org/abs/2502.10647. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Multivariate.CompositionalSimplex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Core Definitions for Barron's Power Transform (`arXiv:2502.10647v1`)

Defines the symmetric power transform `powerTransform` over extended real shape parameters
`lam : EReal` (`[-∞, +∞]`), its root and numerically stable `expm1`/`log1p` algebraic forms,
its derivative `powerTransformDeriv`, its domain predicates `MemDomain` and `MemNonnegDom`,
the induced robust loss `powerLoss`, stationary kernel `powerKernel`, probability density
`powerProbDensity` and partition function `powerNormConst`, compactly supported bump function
`powerBump`, signed extension `signedPowerTransform`, and Box-Cox / normalized Box-Cox functions
`boxCoxOfPower` (backed by `Statistics.boxCox`) and `normBoxCox`.

## Main declarations

* `Papers.arxiv_2502_10647.powerTransform`: piecewise power transform `f(x, λ)`.
* `Papers.arxiv_2502_10647.powerTransformRoot`: root algebraic form of `f(x, λ)`.
* `Papers.arxiv_2502_10647.powerTransformStable`: `expm1`/`log1p` piecewise form of `f(x, λ)`.
* `Papers.arxiv_2502_10647.powerTransformStableRoot`: `expm1`/`log1p` root form.
* `Papers.arxiv_2502_10647.powerTransformDeriv`: derivative `g(x, λ) = ∂_x f(x, λ)`.
* `Papers.arxiv_2502_10647.MemDomain`, `Papers.arxiv_2502_10647.MemNonnegDom`:
  analytic and nonnegative domains.
* `Papers.arxiv_2502_10647.powerLoss`, `Papers.arxiv_2502_10647.powerKernel`:
  robust loss `ρ(x, λ, c)` and kernel `k(x, λ, c)`.
* `Papers.arxiv_2502_10647.powerNormConst`, `Papers.arxiv_2502_10647.powerProbDensity`:
  partition function `Z(λ)` and probability density `P(x, λ, c)`.
* `Papers.arxiv_2502_10647.powerBump`, `Papers.arxiv_2502_10647.classicBump`:
  bump function family `b(x, λ)` and classic bump function.
* `Papers.arxiv_2502_10647.signedPowerTransform`: two-parameter signed extension `f_±`.
* `Papers.arxiv_2502_10647.boxCoxOfPower`, `Papers.arxiv_2502_10647.normBoxCox`:
  Box-Cox transform `h` and Zip-NeRF normalized Box-Cox transform `\hat{h}`.

## Source correspondence

* `main.tex` (`arXiv:2502.10647v1`):
  - Section 1 (`sec:power_transform`, L63-116): `powerTransformRoot`, `powerTransform`,
    `nonnegUpperBound`, `MemNonnegDom`, `MemDomain`.
  - Section 2 (`sec:loss_function`, L123): `powerLoss`.
  - Section 3 (`sec:kernel_function`, L155-160): `powerTransformDeriv`, `powerKernel`.
  - Section 4 (`sec:prob`, L198): `powerUnnormDensity`, `powerNormConst`, `powerProbDensity`.
  - Section 5 (`sec:bump`, L253, L264): `powerBump`, `classicBump`.
  - Section 6 (`sec:neg_act`, L287-290): `signedPowerTransform`.
  - Section 7 (`sec:boxcox`, L323, L327-332): `boxCoxOfPower`, `normBoxCox`.
  - Section 8 (`sec:numerical`, L372, L376-384): `powerExpm1`, `powerLog1p`,
    `powerTransformStableRoot`, `powerTransformStable`.

## Formalization notes

None in this module (see `README.md` (`## Formalization Notes`) for discrepancies proved in
downstream modules).
-/

public section

noncomputable section

namespace Papers.arxiv_2502_10647

open Real Set MeasureTheory

/-! ### 1. Exponential/Logarithmic Shorthand Helpers and Core Power Transform -/

/-- Exact real-analytic `expm1` specification `Real.exp x - 1` (Section 8). -/
@[nolint defsWithUnderscore]
def powerExpm1 (x : ℝ) : ℝ :=
  Real.exp x - 1

/-- Definitional expansion of `powerExpm1`. -/
theorem powerExpm1_def (x : ℝ) : powerExpm1 x = Real.exp x - 1 := by rfl

/-- Evaluation formula for `powerExpm1`. -/
@[simp, grind =]
theorem powerExpm1_apply (x : ℝ) : powerExpm1 x = Real.exp x - 1 := by rfl

/-- Exact real-analytic `log1p` specification `Real.log (1 + x)` (Section 8). -/
@[nolint defsWithUnderscore]
def powerLog1p (x : ℝ) : ℝ :=
  Real.log (1 + x)

/-- Definitional expansion of `powerLog1p`. -/
theorem powerLog1p_def (x : ℝ) : powerLog1p x = Real.log (1 + x) := by rfl

/-- Evaluation formula for `powerLog1p`. -/
@[simp, grind =]
theorem powerLog1p_apply (x : ℝ) : powerLog1p x = Real.log (1 + x) := by rfl

/-- Piecewise definition of Barron's power transform `f(x, λ)` over `λ ∈ [-∞, +∞]` (`EReal`). -/
@[nolint defsWithUnderscore]
def powerTransform (x : ℝ) (lam : EReal) : ℝ :=
  if lam = ⊤ then -Real.log (1 - x)
  else if lam = ⊥ then 1 - Real.exp (-x)
  else
    let l := lam.toReal
    if l = 1 then Real.exp x - 1
    else if 0 < l then l * ((1 + (1 - l) / l * x) ^ (1 / (1 - l)) - 1)
    else if l = 0 then x
    else if l = -1 then Real.log (1 + x)
    else -(l / (l + 1)) * ((1 - x / l) ^ (l + 1) - 1)

/-- Definitional unfolding of `powerTransform`. -/
theorem powerTransform_def (x : ℝ) (lam : EReal) :
    powerTransform x lam =
      if lam = ⊤ then -Real.log (1 - x)
      else if lam = ⊥ then 1 - Real.exp (-x)
      else
        let l := lam.toReal
        if l = 1 then Real.exp x - 1
        else if 0 < l then l * ((1 + (1 - l) / l * x) ^ (1 / (1 - l)) - 1)
        else if l = 0 then x
        else if l = -1 then Real.log (1 + x)
        else -(l / (l + 1)) * ((1 - x / l) ^ (l + 1) - 1) := by rfl

private lemma one_ereal_ne_top : (1 : EReal) ≠ ⊤ := by
  rw [← EReal.coe_one]; exact EReal.coe_ne_top 1

private lemma one_ereal_ne_bot : (1 : EReal) ≠ ⊥ := by
  rw [← EReal.coe_one]; exact EReal.coe_ne_bot 1

private lemma neg_one_ereal_ne_top : (-1 : EReal) ≠ ⊤ := by
  rw [← EReal.coe_one, ← EReal.coe_neg]; exact EReal.coe_ne_top (-1)

private lemma neg_one_ereal_ne_bot : (-1 : EReal) ≠ ⊥ := by
  rw [← EReal.coe_one, ← EReal.coe_neg]; exact EReal.coe_ne_bot (-1)

private lemma neg_one_ereal_toReal : ((-1 : EReal)).toReal = -1 := by simp

/-- Evaluation of `powerTransform` at `λ = +∞` (`⊤`). -/
@[simp]
theorem powerTransform_top (x : ℝ) : powerTransform x ⊤ = -Real.log (1 - x) := by
  simp [powerTransform_def]

/-- Evaluation of `powerTransform` at `λ = -∞` (`⊥`). -/
@[simp]
theorem powerTransform_bot (x : ℝ) : powerTransform x ⊥ = 1 - Real.exp (-x) := by
  simp [powerTransform_def]

/-- Evaluation of `powerTransform` at `λ = 1`. -/
@[simp]
theorem powerTransform_one (x : ℝ) : powerTransform x (1 : EReal) = Real.exp x - 1 := by
  simp [powerTransform_def, one_ereal_ne_top, one_ereal_ne_bot]

/-- Evaluation of `powerTransform` at `λ = 0`. -/
@[simp]
theorem powerTransform_zero_param (x : ℝ) : powerTransform x (0 : EReal) = x := by
  simp [powerTransform_def]

/-- Evaluation of `powerTransform` at `λ = -1`. -/
@[simp]
theorem powerTransform_neg_one (x : ℝ) : powerTransform x (-1 : EReal) = Real.log (1 + x) := by
  rw [powerTransform_def]
  simp only [neg_one_ereal_ne_top, neg_one_ereal_ne_bot, neg_one_ereal_toReal, ↓reduceIte]
  norm_num

/-- Evaluation of `powerTransform` for finite `0 < l` with `l ≠ 1`. -/
@[simp]
theorem powerTransform_coe_pos_ne_one {l : ℝ} (hl0 : 0 < l) (hl1 : l ≠ 1) (x : ℝ) :
    powerTransform x (l : EReal) = l * ((1 + (1 - l) / l * x) ^ (1 / (1 - l)) - 1) := by
  simp [powerTransform_def, EReal.coe_ne_top l, EReal.coe_ne_bot l, hl1, hl0]

/-- Evaluation of `powerTransform` for finite `l < 0` with `l ≠ -1`. -/
@[simp]
theorem powerTransform_coe_neg_ne_neg_one {l : ℝ} (hl0 : l < 0) (hl1 : l ≠ -1) (x : ℝ) :
    powerTransform x (l : EReal) = -(l / (l + 1)) * ((1 - x / l) ^ (l + 1) - 1) := by
  simp [powerTransform_def, EReal.coe_ne_top l, EReal.coe_ne_bot l,
    hl0.ne, (by linarith : l ≠ 1), hl0.not_gt, hl1]

/-- Root algebraic form `f_root(x, λ)` (Equation 1 of the paper). -/
@[nolint defsWithUnderscore]
def powerTransformRoot (x lam : ℝ) : ℝ :=
  (2 * |lam|) / (2 - |lam| + lam) *
    ((1 + (2 - |lam| - lam) / (2 * |lam|) * x) ^ ((1 - |lam|) ^ (-Real.sign lam)) - 1)

/-- Definitional unfolding of `powerTransformRoot`. -/
theorem powerTransformRoot_def (x lam : ℝ) :
    powerTransformRoot x lam =
      (2 * |lam|) / (2 - |lam| + lam) *
        ((1 + (2 - |lam| - lam) / (2 * |lam|) * x) ^ ((1 - |lam|) ^ (-Real.sign lam)) - 1) := by
  rfl

/-- Numerically stable `expm1`/`log1p` root form (Equation 32 / line 372 of the paper). -/
@[nolint defsWithUnderscore]
def powerTransformStableRoot (x lam : ℝ) : ℝ :=
  (2 * |lam|) / (2 - |lam| + lam) *
    powerExpm1 ((1 - |lam|) ^ (-Real.sign lam) *
      powerLog1p ((2 - |lam| - lam) / (2 * |lam|) * x))

/-- Definitional unfolding of `powerTransformStableRoot`. -/
theorem powerTransformStableRoot_def (x lam : ℝ) :
    powerTransformStableRoot x lam =
      (2 * |lam|) / (2 - |lam| + lam) *
        powerExpm1 ((1 - |lam|) ^ (-Real.sign lam) *
          powerLog1p ((2 - |lam| - lam) / (2 * |lam|) * x)) := by rfl

/-- Piecewise `expm1`/`log1p` form of `f(x, λ)` (`eq:stablecases`). -/
@[nolint defsWithUnderscore]
def powerTransformStable (x : ℝ) (lam : EReal) : ℝ :=
  if lam = ⊤ then -powerLog1p (-x)
  else if lam = ⊥ then -powerExpm1 (-x)
  else
    let l := lam.toReal
    if l = 1 then powerExpm1 x
    else if 0 < l then l * powerExpm1 (1 / (1 - l) * powerLog1p ((1 - l) / l * x))
    else if l = 0 then x
    else if l = -1 then powerLog1p x
    else -(l / (l + 1)) * powerExpm1 ((l + 1) * powerLog1p (-(1 / l) * x))

/-- Definitional unfolding of `powerTransformStable`. -/
theorem powerTransformStable_def (x : ℝ) (lam : EReal) :
    powerTransformStable x lam =
      if lam = ⊤ then -powerLog1p (-x)
      else if lam = ⊥ then -powerExpm1 (-x)
      else
        let l := lam.toReal
        if l = 1 then powerExpm1 x
        else if 0 < l then l * powerExpm1 (1 / (1 - l) * powerLog1p ((1 - l) / l * x))
        else if l = 0 then x
        else if l = -1 then powerLog1p x
        else -(l / (l + 1)) * powerExpm1 ((l + 1) * powerLog1p (-(1 / l) * x)) := by rfl

/-! ### 2. Domains, Bounds, and Derivative -/

/-- Upper bound `D₊(λ)` on the domain of `x ↦ powerTransform x λ`. -/
@[nolint defsWithUnderscore]
def nonnegUpperBound (lam : EReal) : EReal :=
  if lam = ⊤ then (1 : EReal)
  else if (1 : EReal) < lam then ((lam.toReal / (lam.toReal - 1) : ℝ) : EReal)
  else ⊤

/-- Definitional unfolding of `nonnegUpperBound`. -/
theorem nonnegUpperBound_def (lam : EReal) :
    nonnegUpperBound lam =
      if lam = ⊤ then (1 : EReal)
      else if (1 : EReal) < lam then ((lam.toReal / (lam.toReal - 1) : ℝ) : EReal)
      else ⊤ := by rfl

@[simp]
theorem nonnegUpperBound_top : nonnegUpperBound ⊤ = (1 : EReal) := by
  simp [nonnegUpperBound_def]

@[simp]
theorem nonnegUpperBound_of_le_one {lam : EReal} (hlam : lam ≤ 1) :
    nonnegUpperBound lam = ⊤ := by
  have h1 : (1 : EReal) < ⊤ := by rw [← EReal.coe_one]; exact EReal.coe_lt_top 1
  have hntop : lam ≠ ⊤ := (lt_of_le_of_lt hlam h1).ne
  have hnot : ¬ (1 : EReal) < lam := not_lt.mpr hlam
  simp [nonnegUpperBound_def, hntop, hnot]

@[simp]
theorem nonnegUpperBound_of_one_lt_coe {l : ℝ} (hl : 1 < l) :
    nonnegUpperBound (l : EReal) = ((l / (l - 1) : ℝ) : EReal) := by
  have hntop : (l : EReal) ≠ ⊤ := EReal.coe_ne_top l
  have hlt : (1 : EReal) < (l : EReal) := by rw [← EReal.coe_one]; exact EReal.coe_lt_coe_iff.mpr hl
  simp [nonnegUpperBound_def, hntop, hlt]

/-- Real-valued upper domain boundary `max_domain(λ)` from Section 9 (`L413-415`), returning `⊤`
(`(1 : EReal)`) at `λ = +∞`, `l / (l - 1)` for `1 < l < +∞`, and `⊤` (`EReal`) for `λ ≤ 1`.
This is definitionally equal to `nonnegUpperBound lam`. -/
@[nolint defsWithUnderscore]
abbrev maxDomain (lam : EReal) : EReal :=
  nonnegUpperBound lam

/-- Section 9 formula `max_domain(λ) = max(λ, 1) / max(λ - 1, 0)` for finite `1 < λ`. -/
theorem maxDomain_coe_of_one_lt {l : ℝ} (hl : 1 < l) :
    maxDomain (l : EReal) = ((max l 1 / max (l - 1) 0 : ℝ) : EReal) := by
  rw [maxDomain, nonnegUpperBound_of_one_lt_coe hl, max_eq_left hl.le,
    max_eq_left (sub_nonneg.mpr hl.le)]

/-- Nonnegative input domain `[0, D₊(λ))` (Section 1 domain inequalities). -/
@[nolint defsWithUnderscore]
def MemNonnegDom (x : ℝ) (lam : EReal) : Prop :=
  0 ≤ x ∧ (x : EReal) < nonnegUpperBound lam

/-- Characterization of `MemNonnegDom`. -/
@[simp, grind =]
theorem memNonnegDom_iff (x : ℝ) (lam : EReal) :
    MemNonnegDom x lam ↔ 0 ≤ x ∧ (x : EReal) < nonnegUpperBound lam := by rfl

/-- Maximal open real domain `(D₋(λ), D₊(λ))` where the base of `powerTransform` is positive. -/
@[nolint defsWithUnderscore]
def MemDomain (x : ℝ) (lam : EReal) : Prop :=
  if lam = ⊤ then x < 1
  else if lam = ⊥ then True
  else
    let l := lam.toReal
    if l = 1 then True
    else if 0 < l then 0 < 1 + (1 - l) / l * x
    else if l = 0 then True
    else if l = -1 then -1 < x
    else 0 < 1 - x / l

/-- Definitional unfolding of `MemDomain`. -/
theorem memDomain_def (x : ℝ) (lam : EReal) :
    MemDomain x lam ↔
      if lam = ⊤ then x < 1
      else if lam = ⊥ then True
      else
        let l := lam.toReal
        if l = 1 then True
        else if 0 < l then 0 < 1 + (1 - l) / l * x
        else if l = 0 then True
        else if l = -1 then -1 < x
        else 0 < 1 - x / l := by rfl

@[simp]
theorem memDomain_top (x : ℝ) : MemDomain x ⊤ ↔ x < 1 := by
  simp [memDomain_def]

@[simp]
theorem memDomain_bot (x : ℝ) : MemDomain x ⊥ := by
  simp [memDomain_def]

@[simp]
theorem memDomain_one (x : ℝ) : MemDomain x (1 : EReal) := by
  simp [memDomain_def, one_ereal_ne_top, one_ereal_ne_bot]

@[simp]
theorem memDomain_zero (x : ℝ) : MemDomain x (0 : EReal) := by
  simp [memDomain_def]

@[simp]
theorem memDomain_neg_one (x : ℝ) : MemDomain x (-1 : EReal) ↔ -1 < x := by
  rw [memDomain_def]
  simp only [neg_one_ereal_ne_top, neg_one_ereal_ne_bot, neg_one_ereal_toReal, ↓reduceIte]
  norm_num

@[simp]
theorem memDomain_coe_pos_ne_one {l : ℝ} (hl0 : 0 < l) (hl1 : l ≠ 1) (x : ℝ) :
    MemDomain x (l : EReal) ↔ 0 < 1 + (1 - l) / l * x := by
  simp [memDomain_def, EReal.coe_ne_top l, EReal.coe_ne_bot l, hl1, hl0]

@[simp]
theorem memDomain_coe_neg_ne_neg_one {l : ℝ} (hl0 : l < 0) (hl1 : l ≠ -1) (x : ℝ) :
    MemDomain x (l : EReal) ↔ 0 < 1 - x / l := by
  simp [memDomain_def, EReal.coe_ne_top l, EReal.coe_ne_bot l,
    hl0.ne, (by linarith : l ≠ 1), hl0.not_gt, hl1]

/-- Derivative `g(x, λ) = ∂_x f(x, λ)` (Section 3 of the paper). -/
@[nolint defsWithUnderscore]
def powerTransformDeriv (x : ℝ) (lam : EReal) : ℝ :=
  if lam = ⊤ then (1 - x)⁻¹
  else if lam = ⊥ then Real.exp (-x)
  else
    let l := lam.toReal
    if l = 1 then Real.exp x
    else if 0 < l then (1 + (1 - l) / l * x) ^ (l / (1 - l))
    else if l = 0 then 1
    else if l = -1 then (1 + x)⁻¹
    else (1 - x / l) ^ l

/-- Definitional unfolding of `powerTransformDeriv`. -/
theorem powerTransformDeriv_def (x : ℝ) (lam : EReal) :
    powerTransformDeriv x lam =
      if lam = ⊤ then (1 - x)⁻¹
      else if lam = ⊥ then Real.exp (-x)
      else
        let l := lam.toReal
        if l = 1 then Real.exp x
        else if 0 < l then (1 + (1 - l) / l * x) ^ (l / (1 - l))
        else if l = 0 then 1
        else if l = -1 then (1 + x)⁻¹
        else (1 - x / l) ^ l := by rfl

@[simp]
theorem powerTransformDeriv_top (x : ℝ) : powerTransformDeriv x ⊤ = (1 - x)⁻¹ := by
  simp [powerTransformDeriv_def]

@[simp]
theorem powerTransformDeriv_bot (x : ℝ) : powerTransformDeriv x ⊥ = Real.exp (-x) := by
  simp [powerTransformDeriv_def]

@[simp]
theorem powerTransformDeriv_one (x : ℝ) : powerTransformDeriv x (1 : EReal) = Real.exp x := by
  simp [powerTransformDeriv_def, one_ereal_ne_top, one_ereal_ne_bot]

@[simp]
theorem powerTransformDeriv_zero (x : ℝ) : powerTransformDeriv x (0 : EReal) = 1 := by
  simp [powerTransformDeriv_def]

@[simp]
theorem powerTransformDeriv_neg_one (x : ℝ) : powerTransformDeriv x (-1 : EReal) = (1 + x)⁻¹ := by
  rw [powerTransformDeriv_def]
  simp only [neg_one_ereal_ne_top, neg_one_ereal_ne_bot, neg_one_ereal_toReal, ↓reduceIte]
  norm_num

@[simp]
theorem powerTransformDeriv_coe_pos_ne_one {l : ℝ} (hl0 : 0 < l) (hl1 : l ≠ 1) (x : ℝ) :
    powerTransformDeriv x (l : EReal) = (1 + (1 - l) / l * x) ^ (l / (1 - l)) := by
  simp [powerTransformDeriv_def, EReal.coe_ne_top l, EReal.coe_ne_bot l, hl1, hl0]

@[simp]
theorem powerTransformDeriv_coe_neg_ne_neg_one {l : ℝ} (hl0 : l < 0) (hl1 : l ≠ -1) (x : ℝ) :
    powerTransformDeriv x (l : EReal) = (1 - x / l) ^ l := by
  simp [powerTransformDeriv_def, EReal.coe_ne_top l, EReal.coe_ne_bot l,
    hl0.ne, (by linarith : l ≠ 1), hl0.not_gt, hl1]

/-! ### 3. Loss Functions, Kernels, Probability Distributions, and Bump Functions -/

/-- Family of robust loss functions `ρ(x, λ, c) = f(½(x/c)², λ)` (Section 2). -/
@[nolint defsWithUnderscore]
def powerLoss (x : ℝ) (lam : EReal) (c : ℝ) : ℝ :=
  powerTransform ((1 / 2 : ℝ) * (x / c) ^ 2) lam

/-- Definitional unfolding of `powerLoss`. -/
theorem powerLoss_def (x : ℝ) (lam : EReal) (c : ℝ) :
    powerLoss x lam c = powerTransform ((1 / 2 : ℝ) * (x / c) ^ 2) lam := by rfl

@[simp, grind =]
theorem powerLoss_apply (x : ℝ) (lam : EReal) (c : ℝ) :
    powerLoss x lam c = powerTransform ((1 / 2 : ℝ) * (x / c) ^ 2) lam := by rfl

/-- Stationary kernel family `k(x, λ, c) = g(½(x/c)², λ)` (Section 3). -/
@[nolint defsWithUnderscore]
def powerKernel (x : ℝ) (lam : EReal) (c : ℝ) : ℝ :=
  powerTransformDeriv ((1 / 2 : ℝ) * (x / c) ^ 2) lam

/-- Definitional unfolding of `powerKernel`. -/
theorem powerKernel_def (x : ℝ) (lam : EReal) (c : ℝ) :
    powerKernel x lam c = powerTransformDeriv ((1 / 2 : ℝ) * (x / c) ^ 2) lam := by rfl

@[simp, grind =]
theorem powerKernel_apply (x : ℝ) (lam : EReal) (c : ℝ) :
    powerKernel x lam c = powerTransformDeriv ((1 / 2 : ℝ) * (x / c) ^ 2) lam := by rfl

/-- Unnormalized density `exp(-ρ(x, λ, c))` extended by `0` outside the loss domain. -/
@[nolint defsWithUnderscore]
def powerUnnormDensity (x : ℝ) (lam : EReal) (c : ℝ) : ℝ := by
  classical
  exact if MemDomain ((1 / 2 : ℝ) * (x / c) ^ 2) lam then Real.exp (-powerLoss x lam c) else 0

/-- Definitional unfolding of `powerUnnormDensity`. -/
theorem powerUnnormDensity_def (x : ℝ) (lam : EReal) (c : ℝ) :
    powerUnnormDensity x lam c =
      @ite ℝ (MemDomain ((1 / 2 : ℝ) * (x / c) ^ 2) lam) (Classical.propDecidable _)
        (Real.exp (-powerLoss x lam c)) 0 := by
  classical
  rfl

@[simp]
theorem powerUnnormDensity_of_mem {x : ℝ} {lam : EReal} {c : ℝ}
    (hx : MemDomain ((2⁻¹ : ℝ) * (x / c) ^ 2) lam) :
    powerUnnormDensity x lam c = Real.exp (-powerLoss x lam c) := by
  rw [powerUnnormDensity_def, one_div]
  split_ifs with h
  · rfl
  · exact absurd hx h

@[simp]
theorem powerUnnormDensity_of_not_mem {x : ℝ} {lam : EReal} {c : ℝ}
    (hx : ¬ MemDomain ((2⁻¹ : ℝ) * (x / c) ^ 2) lam) :
    powerUnnormDensity x lam c = 0 := by
  rw [powerUnnormDensity_def, one_div]
  split_ifs with h
  · exact absurd h hx
  · rfl

/-- Partition function `Z(λ) = ∫_{-∞}^∞ exp(-ρ(x, λ, 1)) dx` (Section 4). -/
@[nolint defsWithUnderscore]
def powerNormConst (lam : EReal) : ℝ :=
  ∫ x : ℝ, powerUnnormDensity x lam 1

/-- Definitional unfolding of `powerNormConst`. -/
theorem powerNormConst_def (lam : EReal) :
    powerNormConst lam = ∫ x : ℝ, powerUnnormDensity x lam 1 := by rfl

/-- Normalized probability density `P(x, λ, c)` (Section 4). -/
@[nolint defsWithUnderscore]
def powerProbDensity (x : ℝ) (lam : EReal) (c : ℝ) : ℝ :=
  powerUnnormDensity x lam c / (c * powerNormConst lam)

/-- Definitional unfolding of `powerProbDensity`. -/
theorem powerProbDensity_def (x : ℝ) (lam : EReal) (c : ℝ) :
    powerProbDensity x lam c = powerUnnormDensity x lam c / (c * powerNormConst lam) := by rfl

@[simp, grind =]
theorem powerProbDensity_apply (x : ℝ) (lam : EReal) (c : ℝ) :
    powerProbDensity x lam c = powerUnnormDensity x lam c / (c * powerNormConst lam) := by rfl

/-- Parametric bump function `b(x, λ)` for `λ ∈ (1, ∞)` (Section 5). -/
@[nolint defsWithUnderscore]
def powerBump (x lam : ℝ) : ℝ :=
  if |x| < 1 then Real.exp (-powerTransform (lam / (lam - 1) * x ^ 2) (lam : EReal)) else 0

/-- Definitional unfolding of `powerBump`. -/
theorem powerBump_def (x lam : ℝ) :
    powerBump x lam =
      if |x| < 1 then Real.exp (-powerTransform (lam / (lam - 1) * x ^ 2) (lam : EReal))
      else 0 := by rfl

@[simp]
theorem powerBump_of_lt {x : ℝ} (hx : |x| < 1) (lam : ℝ) :
    powerBump x lam = Real.exp (-powerTransform (lam / (lam - 1) * x ^ 2) (lam : EReal)) := by
  simp [powerBump_def, hx]

@[simp]
theorem powerBump_of_one_le {x : ℝ} (hx : 1 ≤ |x|) (lam : ℝ) : powerBump x lam = 0 := by
  simp [powerBump_def, not_lt.mpr hx]

/-- Classic smooth bump function `b_classic(x) = exp(-(1 - x²)⁻¹) · 1_{|x| < 1}` (Section 5). -/
@[nolint defsWithUnderscore]
def classicBump (x : ℝ) : ℝ :=
  if |x| < 1 then Real.exp (-(1 - x ^ 2)⁻¹) else 0

/-- Definitional unfolding of `classicBump`. -/
theorem classicBump_def (x : ℝ) :
    classicBump x = if |x| < 1 then Real.exp (-(1 - x ^ 2)⁻¹) else 0 := by rfl

@[simp]
theorem classicBump_of_lt {x : ℝ} (hx : |x| < 1) :
    classicBump x = Real.exp (-(1 - x ^ 2)⁻¹) := by
  simp [classicBump_def, hx]

@[simp]
theorem classicBump_of_one_le {x : ℝ} (hx : 1 ≤ |x|) : classicBump x = 0 := by
  simp [classicBump_def, not_lt.mpr hx]

/-! ### 4. Signed Power Transform and Box-Cox Relation -/

/-- Two-parameter signed power transform `f_±(x, λ₊, λ₋)` (Section 6). -/
@[nolint defsWithUnderscore]
def signedPowerTransform (x : ℝ) (lamPos lamNeg : EReal) : ℝ :=
  if 0 ≤ x then powerTransform x lamPos else -powerTransform (-x) lamNeg

/-- Definitional unfolding of `signedPowerTransform`. -/
theorem signedPowerTransform_def (x : ℝ) (lamPos lamNeg : EReal) :
    signedPowerTransform x lamPos lamNeg =
      if 0 ≤ x then powerTransform x lamPos else -powerTransform (-x) lamNeg := by rfl

@[simp]
theorem signedPowerTransform_of_nonneg {x : ℝ} (hx : 0 ≤ x) (lamPos lamNeg : EReal) :
    signedPowerTransform x lamPos lamNeg = powerTransform x lamPos := by
  simp [signedPowerTransform_def, hx]

@[simp]
theorem signedPowerTransform_of_neg {x : ℝ} (hx : x < 0) (lamPos lamNeg : EReal) :
    signedPowerTransform x lamPos lamNeg = -powerTransform (-x) lamNeg := by
  simp [signedPowerTransform_def, not_le.mpr hx]

/-- Box-Cox transform `h(x, λ)` backed by canonical `Statistics.boxCox` (Section 7). -/
@[nolint defsWithUnderscore]
def boxCoxOfPower (x lam : ℝ) : ℝ :=
  if lam = 0 then Real.log (1 + x) else Statistics.boxCox lam (1 + x)

/-- Definitional unfolding of `boxCoxOfPower`. -/
theorem boxCoxOfPower_def (x lam : ℝ) :
    boxCoxOfPower x lam =
      if lam = 0 then Real.log (1 + x) else Statistics.boxCox lam (1 + x) := by rfl

@[simp]
theorem boxCoxOfPower_zero (x : ℝ) : boxCoxOfPower x 0 = Real.log (1 + x) := by
  simp [boxCoxOfPower_def]

@[simp]
theorem boxCoxOfPower_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) (x : ℝ) :
    boxCoxOfPower x lam = Statistics.boxCox lam (1 + x) := by
  simp [boxCoxOfPower_def, hlam]

/-- Zip-NeRF normalized Box-Cox transform `\hat{h}(x, λ)` (Section 7). -/
@[nolint defsWithUnderscore]
def normBoxCox (x lam : ℝ) : ℝ :=
  if lam = 0 then Real.log (1 + x)
  else if lam < 1 then (1 / lam - 1) * ((1 + x / (1 - lam)) ^ lam - 1)
  else if lam = 1 then x
  else ((lam - 1) / lam) * ((1 + x / (lam - 1)) ^ lam - 1)

/-- Definitional unfolding of `normBoxCox`. -/
theorem normBoxCox_def (x lam : ℝ) :
    normBoxCox x lam =
      if lam = 0 then Real.log (1 + x)
      else if lam < 1 then (1 / lam - 1) * ((1 + x / (1 - lam)) ^ lam - 1)
      else if lam = 1 then x
      else ((lam - 1) / lam) * ((1 + x / (lam - 1)) ^ lam - 1) := by rfl

@[simp]
theorem normBoxCox_zero (x : ℝ) : normBoxCox x 0 = Real.log (1 + x) := by
  simp [normBoxCox_def]

@[simp]
theorem normBoxCox_one (x : ℝ) : normBoxCox x 1 = x := by
  simp [normBoxCox_def]

@[simp]
theorem normBoxCox_of_lt_one_ne_zero {lam : ℝ} (h0 : lam ≠ 0) (h1 : lam < 1) (x : ℝ) :
    normBoxCox x lam = (1 / lam - 1) * ((1 + x / (1 - lam)) ^ lam - 1) := by
  simp [normBoxCox_def, h0, h1]

@[simp]
theorem normBoxCox_of_gt_one {lam : ℝ} (h1 : 1 < lam) (x : ℝ) :
    normBoxCox x lam = ((lam - 1) / lam) * ((1 + x / (lam - 1)) ^ lam - 1) := by
  have h0 : lam ≠ 0 := by linarith
  have hnot1 : ¬ lam < 1 := not_lt.mpr h1.le
  have hne1 : lam ≠ 1 := h1.ne'
  simp [normBoxCox_def, h0, hnot1, hne1]

end Papers.arxiv_2502_10647
