module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Orabona, Ryan D'Orazio, "New
   Perspectives on the Polyak Stepsize: Surrogate Functions and Negative Results",
   arXiv:2505.20219 (v2), https://arxiv.org/abs/2505.20219v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.PolyakStepsize
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import TauCeti.Analysis.Convex.Differentiability
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Definitions and Canonical Carrier Bridges for Polyak Stepsize Surrogates

Core definitions, API lemmas, and subdifferential/stepsize bridges for Orabona and D'Orazio
(`arXiv:2505.20219`, `main.tex`), expressed on canonical `Mathlib`, `TauCeti`, and `PaperLib`
inner-product, subdifferential, smoothness, and Polyak/SPS stepsize carriers.

## Main declarations

* `Papers.arxiv_2505_20219.HasSharpMin`, `Papers.arxiv_2505_20219.IsSelfBounded`:
  $s$-sharp minimum and $L$-self-boundedness (Section 3).
* `Papers.arxiv_2505_20219.HasLSUCAt`, `Papers.arxiv_2505_20219.HasLSUCAtSubgrad`,
  `Papers.arxiv_2505_20219.HasApproxLSUCAt`, `Papers.arxiv_2505_20219.HasApproxLSUCAtSubgrad`:
  local star upper curvature (LSUC) and approximate LSUC (Sections 4–5).
* `Papers.arxiv_2505_20219.IsQuadUpperBounded`,
  `Papers.arxiv_2505_20219.IsHolderSelfBounded`: $L$-$\mathrm{QG}^+$ and
  $(L_\nu, \nu)$-Hölder self-boundedness (Appendices B and D).
* `Papers.arxiv_2505_20219.polyakSurrogate`, `Papers.arxiv_2505_20219.genSurrogate`:
  surrogate objectives $\phi$ and $\psi$.
* `Papers.arxiv_2505_20219.genPolyakStepsize`, `Papers.arxiv_2505_20219.genPolyakStep`,
  `Papers.arxiv_2505_20219.genPolyakIter`, `Papers.arxiv_2505_20219.detPolyakMap`:
  Algorithm 1 generalized Polyak stepsize and deterministic update map $T$.
* `Papers.arxiv_2505_20219.IsQuasiFirmlyNonexpansive`,
  `Papers.arxiv_2505_20219.SatisfiesMeasureLusinNInv`,
  `Papers.arxiv_2505_20219.SatisfiesLusinNInv`:
  quasi-firm non-expansiveness and Lusin $(N^{-1})$ preimage-null property.

## Source correspondence

Read against `main.tex` (`arXiv:2505.20219v2`):

* Section 3 (`main.tex:202-227`): `HasSharpMin`, `IsSelfBounded`, subgradient/smoothness bridges.
* Section 4 (`main.tex:228-255`): `polyakSurrogate`, `HasLSUCAt`, `HasLSUCAtSubgrad`.
* Section 5 (`main.tex:369-467`): `genSurrogate`, `HasApproxLSUCAt`, `HasApproxLSUCAtSubgrad`,
  `genPolyakStepsize`, `genPolyakStep`, `genPolyakIter`.
* Section 6 (`main.tex:563-602`): `detPolyakMap`, `IsQuasiFirmlyNonexpansive`.
* Appendices B, D, E (`main.tex:1008-1014`, `1293-1299`, `1527-1534`):
  `IsQuadUpperBounded`, `IsHolderSelfBounded`, `SatisfiesLusinNInv`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

open Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2505_20219

/-! ### Sharp minima and quadratic upper boundedness -/

section NormedPredicates

variable {H : Type*} [NormedAddCommGroup H]

/-- A function `f : H → ℝ` has an `s`-sharp minimum at `xStar` (`0 < s`) if
`s * ‖x - xStar‖ ≤ f x - f xStar` for all `x : H`. -/
def HasSharpMin (f : H → ℝ) (xStar : H) (s : ℝ) : Prop :=
  0 < s ∧ ∀ x : H, s * ‖x - xStar‖ ≤ f x - f xStar

/-- Defining formula for `HasSharpMin`. -/
theorem hasSharpMin_def (f : H → ℝ) (xStar : H) (s : ℝ) :
    HasSharpMin f xStar s = (0 < s ∧ ∀ x : H, s * ‖x - xStar‖ ≤ f x - f xStar) := by
  rfl

/-- Characterization of `HasSharpMin`. -/
@[simp, grind =]
theorem hasSharpMin_iff {f : H → ℝ} {xStar : H} {s : ℝ} :
    HasSharpMin f xStar s ↔ 0 < s ∧ ∀ x : H, s * ‖x - xStar‖ ≤ f x - f xStar := by
  rfl

/-- Positivity of the sharpness constant `s`. -/
theorem HasSharpMin.pos {f : H → ℝ} {xStar : H} {s : ℝ} (h : HasSharpMin f xStar s) : 0 < s := by
  exact h.1

/-- Pointwise sharpness bound `s * ‖x - xStar‖ ≤ f x - f xStar`. -/
theorem HasSharpMin.le {f : H → ℝ} {xStar : H} {s : ℝ} (h : HasSharpMin f xStar s) (x : H) :
    s * ‖x - xStar‖ ≤ f x - f xStar := by
  exact h.2 x

/-- A point with an `s`-sharp minimum is a global minimizer on `Set.univ`. -/
theorem HasSharpMin.isMinOn {f : H → ℝ} {xStar : H} {s : ℝ} (h : HasSharpMin f xStar s) :
    IsMinOn f univ xStar := by
  intro x _
  have h1 : 0 ≤ s * ‖x - xStar‖ := mul_nonneg h.pos.le (norm_nonneg _)
  have h2 : s * ‖x - xStar‖ ≤ f x - f xStar := h.le x
  exact sub_nonneg.mp (h1.trans h2)

/-- An `s`-sharp minimum is the unique global minimizer. -/
theorem HasSharpMin.eq_of_le {f : H → ℝ} {xStar x : H} {s : ℝ} (h : HasSharpMin f xStar s)
    (hx : f x ≤ f xStar) : x = xStar := by
  have h1 : s * ‖x - xStar‖ ≤ 0 := (h.le x).trans (sub_nonpos.mpr hx)
  have h2 : ‖x - xStar‖ ≤ 0 := nonpos_of_mul_nonpos_right h1 h.pos
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h2)

/-- Quadratic upper boundedness (`L`-$\mathrm{QG}^+$): for all `x`,
`f x - f* ≤ (L / 2) * infDist x X* ^ 2`, where `X* = {z | IsMinOn f univ z}`. -/
def IsQuadUpperBounded (f : H → ℝ) (L : ℝ) : Prop :=
  0 ≤ L ∧ BddBelow (range f) ∧ {z : H | IsMinOn f univ z}.Nonempty ∧
    ∀ x : H, f x - sInf (range f) ≤ (L / 2) * (Metric.infDist x {z : H | IsMinOn f univ z}) ^ 2

/-- Defining formula for `IsQuadUpperBounded`. -/
theorem isQuadUpperBounded_def (f : H → ℝ) (L : ℝ) :
    IsQuadUpperBounded f L =
      (0 ≤ L ∧ BddBelow (range f) ∧ {z : H | IsMinOn f univ z}.Nonempty ∧
        ∀ x : H,
          f x - sInf (range f) ≤
            (L / 2) * (Metric.infDist x {z : H | IsMinOn f univ z}) ^ 2) := by
  rfl

/-- Characterization of `IsQuadUpperBounded`. -/
@[simp, grind =]
theorem isQuadUpperBounded_iff {f : H → ℝ} {L : ℝ} :
    IsQuadUpperBounded f L ↔
      0 ≤ L ∧ BddBelow (range f) ∧ {z : H | IsMinOn f univ z}.Nonempty ∧
        ∀ x : H,
          f x - sInf (range f) ≤
            (L / 2) * (Metric.infDist x {z : H | IsMinOn f univ z}) ^ 2 := by
  rfl

end NormedPredicates

/-! ### Self-boundedness, LSUC, approximate LSUC, and Hölder self-boundedness -/

section InnerPredicates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A function `f : H → ℝ` is `L`-self-bounded (`0 ≤ L`) if it is bounded below and every
subgradient `g ∈ ∂f(x)` satisfies `‖g‖ ^ 2 ≤ 2 * L * (f x - sInf (range f))`. -/
def IsSelfBounded (f : H → ℝ) (L : ℝ) : Prop :=
  0 ≤ L ∧ BddBelow (range f) ∧
    ∀ x g : H, g ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x →
      ‖g‖ ^ 2 ≤ 2 * L * (f x - sInf (range f))

/-- Defining formula for `IsSelfBounded`. -/
theorem isSelfBounded_def (f : H → ℝ) (L : ℝ) :
    IsSelfBounded f L =
      (0 ≤ L ∧ BddBelow (range f) ∧
        ∀ x g : H, g ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x →
          ‖g‖ ^ 2 ≤ 2 * L * (f x - sInf (range f))) := by
  rfl

/-- Characterization of `IsSelfBounded`. -/
@[simp, grind =]
theorem isSelfBounded_iff {f : H → ℝ} {L : ℝ} :
    IsSelfBounded f L ↔
      0 ≤ L ∧ BddBelow (range f) ∧
        ∀ x g : H, g ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x →
          ‖g‖ ^ 2 ≤ 2 * L * (f x - sInf (range f)) := by
  rfl

/-- Nonnegativity of `L` in `IsSelfBounded`. -/
theorem IsSelfBounded.nonneg {f : H → ℝ} {L : ℝ} (h : IsSelfBounded f L) : 0 ≤ L := by
  exact h.1

/-- Lower boundedness in `IsSelfBounded`. -/
theorem IsSelfBounded.bddBelow {f : H → ℝ} {L : ℝ} (h : IsSelfBounded f L) :
    BddBelow (range f) := by
  exact h.2.1

/-- Subgradient norm-squared bound relative to `sInf (range f)`. -/
theorem IsSelfBounded.norm_sq_le {f : H → ℝ} {L : ℝ} (h : IsSelfBounded f L) {x g : H}
    (hg : g ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x) :
    ‖g‖ ^ 2 ≤ 2 * L * (f x - sInf (range f)) := by
  exact h.2.2 x g hg

/-- If `xStar` is a global minimizer of an `L`-self-bounded function `f`, then
`‖g‖ ^ 2 ≤ 2 * L * (f x - f xStar)` for all `g ∈ ∂f(x)`. -/
theorem IsSelfBounded.norm_sq_le_of_isMinOn {f : H → ℝ} {L : ℝ} (h : IsSelfBounded f L)
    {xStar x g : H} (hmin : IsMinOn f univ xStar)
    (hg : g ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x) :
    ‖g‖ ^ 2 ≤ 2 * L * (f x - f xStar) := by
  have hinf : sInf (range f) = f xStar := by
    apply le_antisymm
    · exact csInf_le h.bddBelow ⟨xStar, rfl⟩
    · exact le_csInf (range_nonempty f) (fun _ ⟨y, hy⟩ ↦ hy ▸ hmin (mem_univ y))
  simpa [hinf] using h.norm_sq_le hg

/-- Monotonicity of `IsSelfBounded` in the constant `L`. -/
theorem IsSelfBounded.mono {f : H → ℝ} {L L' : ℝ} (h : IsSelfBounded f L) (hLL' : L ≤ L') :
    IsSelfBounded f L' := by
  refine ⟨h.nonneg.trans hLL', h.bddBelow, fun x g hg ↦ ?_⟩
  have hsub : 0 ≤ f x - sInf (range f) := sub_nonneg.mpr (csInf_le h.bddBelow ⟨x, rfl⟩)
  exact (h.norm_sq_le hg).trans (mul_le_mul_of_nonneg_right (by linarith) hsub)

/-- Local star upper curvature (LSUC) of `f` around `y` with respect to minimizer `xStar` and
constant `lam > 0`, quantified over all subgradients `g ∈ ∂f(y)`. -/
def HasLSUCAt (f : H → ℝ) (xStar y : H) (lam : ℝ) : Prop :=
  0 < lam ∧ ∀ g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) y,
    (1 / (2 * lam)) * ‖g‖ ^ 2 ≤ f xStar - f y - ⟪g, xStar - y⟫

/-- Defining formula for `HasLSUCAt`. -/
theorem hasLSUCAt_def (f : H → ℝ) (xStar y : H) (lam : ℝ) :
    HasLSUCAt f xStar y lam =
      (0 < lam ∧ ∀ g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) y,
        (1 / (2 * lam)) * ‖g‖ ^ 2 ≤ f xStar - f y - ⟪g, xStar - y⟫) := by
  rfl

/-- Characterization of `HasLSUCAt`. -/
@[simp, grind =]
theorem hasLSUCAt_iff {f : H → ℝ} {xStar y : H} {lam : ℝ} :
    HasLSUCAt f xStar y lam ↔
      0 < lam ∧ ∀ g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) y,
        (1 / (2 * lam)) * ‖g‖ ^ 2 ≤ f xStar - f y - ⟪g, xStar - y⟫ := by
  rfl

/-- Positivity of `lam` in `HasLSUCAt`. -/
theorem HasLSUCAt.pos {f : H → ℝ} {xStar y : H} {lam : ℝ} (h : HasLSUCAt f xStar y lam) :
    0 < lam := by
  exact h.1

/-- LSUC inequality for a subgradient `g ∈ ∂f(y)`. -/
theorem HasLSUCAt.ineq {f : H → ℝ} {xStar y g : H} {lam : ℝ} (h : HasLSUCAt f xStar y lam)
    (hg : g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) y) :
    (1 / (2 * lam)) * ‖g‖ ^ 2 ≤ f xStar - f y - ⟪g, xStar - y⟫ := by
  exact h.2 g hg

/-- Monotonicity of `HasLSUCAt` in `lam`. -/
theorem HasLSUCAt.mono {f : H → ℝ} {xStar y : H} {lam lam' : ℝ}
    (h : HasLSUCAt f xStar y lam) (hle : lam ≤ lam') : HasLSUCAt f xStar y lam' := by
  refine ⟨h.pos.trans_le hle, fun g hg ↦ ?_⟩
  have h1 : 1 / (2 * lam') ≤ 1 / (2 * lam) :=
    one_div_le_one_div_of_le (by linarith [h.pos]) (by linarith)
  exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖g‖)).trans (h.ineq hg)

/-- Single-subgradient LSUC around `y` for a specific subgradient `g ∈ ∂f(y)` and `lam > 0`. -/
def HasLSUCAtSubgrad (f : H → ℝ) (xStar y g : H) (lam : ℝ) : Prop :=
  0 < lam ∧ g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) y ∧
    (1 / (2 * lam)) * ‖g‖ ^ 2 ≤ f xStar - f y - ⟪g, xStar - y⟫

/-- Defining formula for `HasLSUCAtSubgrad`. -/
theorem hasLSUCAtSubgrad_def (f : H → ℝ) (xStar y g : H) (lam : ℝ) :
    HasLSUCAtSubgrad f xStar y g lam =
      (0 < lam ∧ g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) y ∧
        (1 / (2 * lam)) * ‖g‖ ^ 2 ≤ f xStar - f y - ⟪g, xStar - y⟫) := by
  rfl

/-- Characterization of `HasLSUCAtSubgrad`. -/
@[simp, grind =]
theorem hasLSUCAtSubgrad_iff {f : H → ℝ} {xStar y g : H} {lam : ℝ} :
    HasLSUCAtSubgrad f xStar y g lam ↔
      0 < lam ∧ g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) y ∧
        (1 / (2 * lam)) * ‖g‖ ^ 2 ≤ f xStar - f y - ⟪g, xStar - y⟫ := by
  rfl

/-- `HasLSUCAt` implies `HasLSUCAtSubgrad` for any `g ∈ ∂f(y)`. -/
theorem HasLSUCAt.toSubgrad {f : H → ℝ} {xStar y g : H} {lam : ℝ}
    (h : HasLSUCAt f xStar y lam)
    (hg : g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) y) :
    HasLSUCAtSubgrad f xStar y g lam := by
  exact ⟨h.pos, hg, h.ineq hg⟩

/-- Approximate local star upper curvature (`eps`-approximate `lam`-LSUC) around `y`. -/
def HasApproxLSUCAt (f : H → ℝ) (xStar y : H) (lam eps : ℝ) : Prop :=
  0 < lam ∧ ∀ g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) y,
    (1 / (2 * lam)) * ‖g‖ ^ 2 - eps ≤ f xStar - f y - ⟪g, xStar - y⟫

/-- Defining formula for `HasApproxLSUCAt`. -/
theorem hasApproxLSUCAt_def (f : H → ℝ) (xStar y : H) (lam eps : ℝ) :
    HasApproxLSUCAt f xStar y lam eps =
      (0 < lam ∧ ∀ g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) y,
        (1 / (2 * lam)) * ‖g‖ ^ 2 - eps ≤ f xStar - f y - ⟪g, xStar - y⟫) := by
  rfl

/-- Characterization of `HasApproxLSUCAt`. -/
@[simp, grind =]
theorem hasApproxLSUCAt_iff {f : H → ℝ} {xStar y : H} {lam eps : ℝ} :
    HasApproxLSUCAt f xStar y lam eps ↔
      0 < lam ∧ ∀ g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) y,
        (1 / (2 * lam)) * ‖g‖ ^ 2 - eps ≤ f xStar - f y - ⟪g, xStar - y⟫ := by
  rfl

/-- Single-subgradient `eps`-approximate `lam`-LSUC around `y` for `g ∈ ∂f(y)`. -/
def HasApproxLSUCAtSubgrad (f : H → ℝ) (xStar y g : H) (lam eps : ℝ) : Prop :=
  0 < lam ∧ g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) y ∧
    (1 / (2 * lam)) * ‖g‖ ^ 2 - eps ≤ f xStar - f y - ⟪g, xStar - y⟫

/-- Defining formula for `HasApproxLSUCAtSubgrad`. -/
theorem hasApproxLSUCAtSubgrad_def (f : H → ℝ) (xStar y g : H) (lam eps : ℝ) :
    HasApproxLSUCAtSubgrad f xStar y g lam eps =
      (0 < lam ∧ g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) y ∧
        (1 / (2 * lam)) * ‖g‖ ^ 2 - eps ≤ f xStar - f y - ⟪g, xStar - y⟫) := by
  rfl

/-- Characterization of `HasApproxLSUCAtSubgrad`. -/
@[simp, grind =]
theorem hasApproxLSUCAtSubgrad_iff {f : H → ℝ} {xStar y g : H} {lam eps : ℝ} :
    HasApproxLSUCAtSubgrad f xStar y g lam eps ↔
      0 < lam ∧ g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) y ∧
        (1 / (2 * lam)) * ‖g‖ ^ 2 - eps ≤ f xStar - f y - ⟪g, xStar - y⟫ := by
  rfl

/-- `HasApproxLSUCAt` implies `HasApproxLSUCAtSubgrad` for any `g ∈ ∂f(y)`. -/
theorem HasApproxLSUCAt.toSubgrad {f : H → ℝ} {xStar y g : H} {lam eps : ℝ}
    (h : HasApproxLSUCAt f xStar y lam eps)
    (hg : g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) y) :
    HasApproxLSUCAtSubgrad f xStar y g lam eps := by
  exact ⟨h.1, hg, h.2 g hg⟩

/-- Exact LSUC is `0`-approximate LSUC. -/
theorem HasLSUCAtSubgrad.toApprox {f : H → ℝ} {xStar y g : H} {lam : ℝ}
    (h : HasLSUCAtSubgrad f xStar y g lam) : HasApproxLSUCAtSubgrad f xStar y g lam 0 := by
  simpa using h

/-- `(Lν, ν)`-Hölder self-boundedness for `ν ∈ [0, 1]` and `0 ≤ Lν`. -/
def IsHolderSelfBounded (f : H → ℝ) (Lν ν : ℝ) : Prop :=
  0 ≤ Lν ∧ ν ∈ Icc (0 : ℝ) 1 ∧ BddBelow (range f) ∧
    ∀ x g : H, g ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x →
      ‖g‖ ^ 2 ≤
        (1 + 1 / ν) ^ (2 * ν / (1 + ν)) * Lν ^ (2 / (1 + ν)) *
          (f x - sInf (range f)) ^ (2 * ν / (1 + ν))

/-- Defining formula for `IsHolderSelfBounded`. -/
theorem isHolderSelfBounded_def (f : H → ℝ) (Lν ν : ℝ) :
    IsHolderSelfBounded f Lν ν =
      (0 ≤ Lν ∧ ν ∈ Icc (0 : ℝ) 1 ∧ BddBelow (range f) ∧
        ∀ x g : H, g ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x →
          ‖g‖ ^ 2 ≤
            (1 + 1 / ν) ^ (2 * ν / (1 + ν)) * Lν ^ (2 / (1 + ν)) *
              (f x - sInf (range f)) ^ (2 * ν / (1 + ν))) := by
  rfl

/-- Characterization of `IsHolderSelfBounded`. -/
@[simp, grind =]
theorem isHolderSelfBounded_iff {f : H → ℝ} {Lν ν : ℝ} :
    IsHolderSelfBounded f Lν ν ↔
      0 ≤ Lν ∧ ν ∈ Icc (0 : ℝ) 1 ∧ BddBelow (range f) ∧
        ∀ x g : H, g ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x →
          ‖g‖ ^ 2 ≤
            (1 + 1 / ν) ^ (2 * ν / (1 + ν)) * Lν ^ (2 / (1 + ν)) *
              (f x - sInf (range f)) ^ (2 * ν / (1 + ν)) := by
  rfl

/-- If `xStar` is a global minimizer of an `(Lν, ν)`-Hölder self-bounded function `f`, then
`‖g‖ ^ 2 ≤ (1 + 1 / ν) ^ (2 * ν / (1 + ν)) * Lν ^ (2 / (1 + ν)) * (f x - f xStar) ^ ...`. -/
theorem IsHolderSelfBounded.norm_sq_le_of_isMinOn {f : H → ℝ} {Lν ν : ℝ}
    (h : IsHolderSelfBounded f Lν ν) {xStar x g : H} (hmin : IsMinOn f univ xStar)
    (hg : g ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x) :
    ‖g‖ ^ 2 ≤
      (1 + 1 / ν) ^ (2 * ν / (1 + ν)) * Lν ^ (2 / (1 + ν)) *
        (f x - f xStar) ^ (2 * ν / (1 + ν)) := by
  have hinf : sInf (range f) = f xStar := by
    apply le_antisymm
    · exact csInf_le h.2.2.1 ⟨xStar, rfl⟩
    · exact le_csInf (range_nonempty f) (fun _ ⟨y, hy⟩ ↦ hy ▸ hmin (mem_univ y))
  simpa [hinf] using h.2.2.2 x g hg

end InnerPredicates

/-! ### Surrogate functions and Polyak / SPS step operators -/

section Surrogates

variable {H : Type*}

/-- Polyak surrogate function `φ x = (1 / 2) * (f x - f xStar) ^ 2`. -/
noncomputable def polyakSurrogate (f : H → ℝ) (xStar x : H) : ℝ :=
  (1 / 2 : ℝ) * (f x - f xStar) ^ 2

/-- Defining formula for `polyakSurrogate`. -/
theorem polyakSurrogate_def (f : H → ℝ) (xStar x : H) :
    polyakSurrogate f xStar x = (1 / 2 : ℝ) * (f x - f xStar) ^ 2 := by
  rfl

/-- Evaluation formula for `polyakSurrogate`. -/
theorem polyakSurrogate_apply (f : H → ℝ) (xStar x : H) :
    polyakSurrogate f xStar x = (1 / 2 : ℝ) * (f x - f xStar) ^ 2 := by
  rfl

@[simp] theorem polyakSurrogate_self (f : H → ℝ) (xStar : H) :
    polyakSurrogate f xStar xStar = 0 := by
  simp [polyakSurrogate_def]

theorem polyakSurrogate_nonneg (f : H → ℝ) (xStar x : H) : 0 ≤ polyakSurrogate f xStar x := by
  rw [polyakSurrogate_def]
  positivity

/-- Generalized nonnegative surrogate `ψ x = (1 / 2) * (h x) ^ 2`. -/
noncomputable def genSurrogate (h : H → ℝ) (x : H) : ℝ :=
  (1 / 2 : ℝ) * (h x) ^ 2

/-- Defining formula for `genSurrogate`. -/
theorem genSurrogate_def (h : H → ℝ) (x : H) :
    genSurrogate h x = (1 / 2 : ℝ) * (h x) ^ 2 := by
  rfl

/-- Evaluation formula for `genSurrogate`. -/
theorem genSurrogate_apply (h : H → ℝ) (x : H) :
    genSurrogate h x = (1 / 2 : ℝ) * (h x) ^ 2 := by
  rfl

theorem genSurrogate_nonneg (h : H → ℝ) (x : H) : 0 ≤ genSurrogate h x := by
  rw [genSurrogate_def]
  positivity

/-- `polyakSurrogate f xStar` equals `genSurrogate (fun y ↦ f y - f xStar)`. -/
theorem polyakSurrogate_eq_genSurrogate (f : H → ℝ) (xStar : H) :
    polyakSurrogate f xStar = genSurrogate (fun y ↦ f y - f xStar) := by
  rfl

end Surrogates

section Steps

variable {H : Type*} [SeminormedAddCommGroup H]

/-- Step-size `η_t = min (1 / ‖g‖ ^ 2) (γ / h x)` in Algorithm 1 (guarded to `0` at `g = 0`). -/
noncomputable def genPolyakStepsize (γ : ℝ) (h : H → ℝ) (g x : H) : ℝ := by
  classical
  exact if g = 0 then 0 else min (1 / ‖g‖ ^ 2) (γ / h x)

/-- Defining formula for `genPolyakStepsize`. -/
theorem genPolyakStepsize_def (γ : ℝ) (h : H → ℝ) (g x : H) [Decidable (g = 0)] :
    genPolyakStepsize γ h g x = if g = 0 then 0 else min (1 / ‖g‖ ^ 2) (γ / h x) := by
  unfold genPolyakStepsize
  congr

@[simp, grind =] theorem genPolyakStepsize_zero_grad (γ : ℝ) (h : H → ℝ) (x : H) :
    genPolyakStepsize γ h 0 x = 0 := by
  classical simp [genPolyakStepsize_def]

theorem genPolyakStepsize_of_ne_zero (γ : ℝ) (h : H → ℝ) {g : H} (x : H) (hg : g ≠ 0) :
    genPolyakStepsize γ h g x = min (1 / ‖g‖ ^ 2) (γ / h x) := by
  classical simp [genPolyakStepsize_def, hg]

theorem genPolyakStepsize_nonneg {γ : ℝ} {h : H → ℝ} (g : H) {x : H}
    (hγ : 0 ≤ γ) (hx : 0 ≤ h x) : 0 ≤ genPolyakStepsize γ h g x := by
  classical
  rw [genPolyakStepsize_def]
  split_ifs
  · exact le_rfl
  · exact le_min (by positivity) (div_nonneg hγ hx)

theorem genPolyakStepsize_le_inv_norm_sq {γ : ℝ} {h : H → ℝ} {g : H} (x : H) (hg : g ≠ 0) :
    genPolyakStepsize γ h g x ≤ 1 / ‖g‖ ^ 2 := by
  rw [genPolyakStepsize_of_ne_zero γ h x hg]
  exact min_le_left _ _

theorem genPolyakStepsize_mul_apply_eq_spsStepsize {γ : ℝ} {h : H → ℝ} (g : H) {x : H}
    (hγ : 0 ≤ γ) (hx : 0 ≤ h x) :
    genPolyakStepsize γ h g x * h x = TauCeti.spsStepsize 1 γ 0 h g x := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  · rw [genPolyakStepsize_of_ne_zero γ h x hg,
      TauCeti.spsStepsize_of_ne_zero 1 γ 0 h x hg, TauCeti.spsUncappedStepsize_def, sub_zero,
      one_mul]
    rcases eq_or_lt_of_le hx with hx0 | hxpos
    · rw [← hx0, zero_div, div_zero, min_eq_right (by positivity), zero_mul, min_eq_left hγ]
    · rw [min_mul_of_nonneg _ _ hx, div_mul_eq_mul_div, one_mul, div_mul_cancel₀ _ hxpos.ne']

variable [NormedSpace ℝ H]

/-- Single-step Algorithm 1 generalized Polyak update
`x - (genPolyakStepsize γ h g x * h x) • g`. -/
noncomputable def genPolyakStep (γ : ℝ) (h : H → ℝ) (g x : H) : H :=
  x - (genPolyakStepsize γ h g x * h x) • g

/-- Defining formula for `genPolyakStep`. -/
theorem genPolyakStep_def (γ : ℝ) (h : H → ℝ) (g x : H) :
    genPolyakStep γ h g x = x - (genPolyakStepsize γ h g x * h x) • g := by
  rfl

@[simp, grind =] theorem genPolyakStep_zero_grad (γ : ℝ) (h : H → ℝ) (x : H) :
    genPolyakStep γ h 0 x = x := by
  simp [genPolyakStep_def]

/-- Exact equivalence between Algorithm 1's update `genPolyakStep` and
`TauCeti.spsStep 1 γ 0`. -/
theorem genPolyakStep_eq_spsStep {γ : ℝ} {h : H → ℝ} (g : H) {x : H}
    (hγ : 0 ≤ γ) (hx : 0 ≤ h x) :
    genPolyakStep γ h g x = TauCeti.spsStep 1 γ 0 h g x := by
  rw [genPolyakStep_def, TauCeti.spsStep_def, genPolyakStepsize_mul_apply_eq_spsStepsize g hγ hx]

/-- Iterate sequence of Algorithm 1 driven by sample path `ξ : ℕ → S` and subgradient oracle
`G : H → S → H`. -/
noncomputable def genPolyakIter {S : Type*} (γ : ℝ) (h : H → S → ℝ) (G : H → S → H)
    (ξ : ℕ → S) (x₀ : H) : ℕ → H :=
  Nat.rec x₀ fun t x ↦ genPolyakStep γ (fun y ↦ h y (ξ t)) (G x (ξ t)) x

/-- Defining formula for `genPolyakIter`. -/
theorem genPolyakIter_def {S : Type*} (γ : ℝ) (h : H → S → ℝ) (G : H → S → H)
    (ξ : ℕ → S) (x₀ : H) (t : ℕ) :
    genPolyakIter γ h G ξ x₀ t =
      Nat.rec x₀ (fun k x ↦ genPolyakStep γ (fun y ↦ h y (ξ k)) (G x (ξ k)) x) t := by
  rfl

@[simp, grind =] theorem genPolyakIter_zero {S : Type*} (γ : ℝ) (h : H → S → ℝ) (G : H → S → H)
    (ξ : ℕ → S) (x₀ : H) : genPolyakIter γ h G ξ x₀ 0 = x₀ := by
  rfl

@[simp, grind =] theorem genPolyakIter_succ {S : Type*} (γ : ℝ) (h : H → S → ℝ) (G : H → S → H)
    (ξ : ℕ → S) (x₀ : H) (t : ℕ) :
    genPolyakIter γ h G ξ x₀ (t + 1) =
      genPolyakStep γ (fun y ↦ h y (ξ t))
        (G (genPolyakIter γ h G ξ x₀ t) (ξ t)) (genPolyakIter γ h G ξ x₀ t) := by
  rfl

/-- Deterministic generalized Polyak operator `T` from Section 6 (`eq:det-gen-polyak`):
`x - (h x / ‖G x‖ ^ 2) • G x` when `G x ≠ 0`, and `x` when `G x = 0`. -/
noncomputable def detPolyakMap (h : H → ℝ) (G : H → H) (x : H) : H := by
  classical
  exact if G x = 0 then x else x - (h x / ‖G x‖ ^ 2) • G x

/-- Defining formula for `detPolyakMap`. -/
theorem detPolyakMap_def (h : H → ℝ) (G : H → H) (x : H) [Decidable (G x = 0)] :
    detPolyakMap h G x = if G x = 0 then x else x - (h x / ‖G x‖ ^ 2) • G x := by
  unfold detPolyakMap
  congr

theorem detPolyakMap_of_eq_zero (h : H → ℝ) (G : H → H) {x : H} (hx : G x = 0) :
    detPolyakMap h G x = x := by
  classical simp [detPolyakMap_def, hx]

theorem detPolyakMap_of_ne_zero (h : H → ℝ) (G : H → H) {x : H} (hx : G x ≠ 0) :
    detPolyakMap h G x = x - (h x / ‖G x‖ ^ 2) • G x := by
  classical simp [detPolyakMap_def, hx]

/-- Exact equivalence between `detPolyakMap` and `TauCeti.polyakStep 1 0`. -/
theorem detPolyakMap_eq_polyakStep (h : H → ℝ) (G : H → H) (x : H) :
    detPolyakMap h G x = TauCeti.polyakStep 1 0 h (G x) x := by
  classical
  rw [detPolyakMap_def, TauCeti.polyakStep_def, TauCeti.polyakStepsize_def]
  split_ifs with hgx
  · simp [hgx]
  · simp

end Steps

section QuasiFirm

variable {H : Type*} [SeminormedAddCommGroup H]

/-- Quasi-firm non-expansiveness (`‖T x - xStar‖ ^ 2 ≤ ‖x - xStar‖ ^ 2 - ‖T x - x‖ ^ 2` for every
fixed point `xStar` of `T`). -/
def IsQuasiFirmlyNonexpansive (T : H → H) : Prop :=
  ∀ xStar : H, T xStar = xStar → ∀ x : H, ‖T x - xStar‖ ^ 2 ≤ ‖x - xStar‖ ^ 2 - ‖T x - x‖ ^ 2

/-- Defining formula for `IsQuasiFirmlyNonexpansive`. -/
theorem isQuasiFirmlyNonexpansive_def (T : H → H) :
    IsQuasiFirmlyNonexpansive T =
      (∀ xStar : H, T xStar = xStar → ∀ x : H,
        ‖T x - xStar‖ ^ 2 ≤ ‖x - xStar‖ ^ 2 - ‖T x - x‖ ^ 2) := by
  rfl

@[simp, grind =] theorem isQuasiFirmlyNonexpansive_iff {T : H → H} :
    IsQuasiFirmlyNonexpansive T ↔
      ∀ xStar : H, T xStar = xStar → ∀ x : H,
        ‖T x - xStar‖ ^ 2 ≤ ‖x - xStar‖ ^ 2 - ‖T x - x‖ ^ 2 := by
  rfl

end QuasiFirm

/-! ### Lusin `(N⁻¹)` condition -/

section Lusin

/-- Measure-theoretic Lusin `(N⁻¹)` condition relative to measures `μ` and `ν`: preimages of
`ν`-null sets are `μ`-null. -/
def SatisfiesMeasureLusinNInv {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (μ : MeasureTheory.Measure E) (ν : MeasureTheory.Measure F) (T : E → F) : Prop :=
  ∀ s : Set F, ν s = 0 → μ (T ⁻¹' s) = 0

/-- Defining formula for `SatisfiesMeasureLusinNInv`. -/
theorem satisfiesMeasureLusinNInv_def {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (μ : MeasureTheory.Measure E) (ν : MeasureTheory.Measure F) (T : E → F) :
    SatisfiesMeasureLusinNInv μ ν T = (∀ s : Set F, ν s = 0 → μ (T ⁻¹' s) = 0) := by
  rfl

@[simp, grind =] theorem satisfiesMeasureLusinNInv_iff {E F : Type*}
    [MeasurableSpace E] [MeasurableSpace F]
    (μ : MeasureTheory.Measure E) (ν : MeasureTheory.Measure F) (T : E → F) :
    SatisfiesMeasureLusinNInv μ ν T ↔ ∀ s : Set F, ν s = 0 → μ (T ⁻¹' s) = 0 := by
  rfl

/-- Lusin `(N⁻¹)` condition for Lebesgue/volume measure (Definition 6, `def:lusin`). -/
def SatisfiesLusinNInv {E F : Type*} [MeasureTheory.MeasureSpace E] [MeasureTheory.MeasureSpace F]
    (T : E → F) : Prop :=
  SatisfiesMeasureLusinNInv (MeasureTheory.volume : MeasureTheory.Measure E)
    (MeasureTheory.volume : MeasureTheory.Measure F) T

/-- Defining formula for `SatisfiesLusinNInv`. -/
theorem satisfiesLusinNInv_def {E F : Type*} [MeasureTheory.MeasureSpace E]
    [MeasureTheory.MeasureSpace F] (T : E → F) :
    SatisfiesLusinNInv T =
      (∀ s : Set F, MeasureTheory.volume s = 0 → MeasureTheory.volume (T ⁻¹' s) = 0) := by
  rfl

@[simp, grind =] theorem satisfiesLusinNInv_iff {E F : Type*} [MeasureTheory.MeasureSpace E]
    [MeasureTheory.MeasureSpace F] (T : E → F) :
    SatisfiesLusinNInv T ↔
      ∀ s : Set F, MeasureTheory.volume s = 0 → MeasureTheory.volume (T ⁻¹' s) = 0 := by
  rfl

end Lusin

/-! ### Subdifferential and smoothness bridges -/

section SubdifferentialBridges

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Convex subgradient inequality `f x + ⟪g, y - x⟫ ≤ f y` for `g ∈ ∂f(x)`. -/
theorem apply_add_inner_le_of_mem_subdifferential {f : H → ℝ} {g x : H}
    (hg : g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x) (y : H) :
    f x + ⟪g, y - x⟫ ≤ f y := by
  have h1 := (TauCeti.mem_subdifferential_coe_iff (innerₗ H) f).mp hg y
  rwa [innerₗ_apply_apply, real_inner_comm] at h1

/-- Characterization of global minimizers as points with `0 ∈ ∂f(x)`. -/
theorem zero_mem_subdifferential_iff_isMinOn {f : H → ℝ} {x : H} :
    (0 : H) ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x ↔
      IsMinOn f univ x := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  constructor
  · intro h y _
    simpa using h y
  · intro h y
    simpa using h (mem_univ y)

/-- At a differentiable point `x`, every subgradient `g ∈ ∂f(x)` equals `gradient f x`. -/
theorem eq_gradient_of_mem_subdifferential [CompleteSpace H] {f : H → ℝ} {g x : H}
    (hg : g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x)
    (hd : DifferentiableAt ℝ f x) : g = gradient f x :=
  (TauCeti.gradient_toReal_eq_of_mem_subdifferential (f := fun z ↦ (f z : EReal)) hg
    (Filter.Eventually.of_forall fun _ ↦ EReal.coe_ne_top _) hd).symm

/-- For convex `f`, `HasGradientAt f g x` implies `g ∈ ∂f(x)`. -/
theorem hasGradientAt_mem_subdifferential_of_convexOn [CompleteSpace H] {f : H → ℝ} {g x : H}
    (hconv : ConvexOn ℝ univ f) (hd : HasGradientAt f g x) :
    g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  intro y
  have hgrad : gradient f x = g := hd.gradient
  have hle := hconv.inner_gradient_sub_le hd.differentiableAt y
  rw [hgrad] at hle
  simp only [innerₗ_apply_apply]
  rw [real_inner_comm]
  linarith

/-- For convex `f` differentiable at `x`, `∂f(x) = {gradient f x}`. -/
theorem subdifferential_eq_singleton_of_differentiableAt [CompleteSpace H] {f : H → ℝ} {x : H}
    (hconv : ConvexOn ℝ univ f) (hd : DifferentiableAt ℝ f x) :
    TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x = {gradient f x} := by
  ext g
  refine ⟨fun hg ↦ eq_gradient_of_mem_subdifferential hg hd, fun hg ↦ ?_⟩
  rw [mem_singleton_iff] at hg
  subst hg
  exact hasGradientAt_mem_subdifferential_of_convexOn hconv hd.hasGradientAt

/-- For a `G`-Lipschitz function `f`, every subgradient `g ∈ ∂f(x)` satisfies `‖g‖ ≤ G`. -/
theorem norm_le_of_lipschitz_of_mem_subdifferential {f : H → ℝ} {G : ℝ} (hG : 0 ≤ G)
    (hlip : ∀ x y : H, |f x - f y| ≤ G * ‖x - y‖) {x g : H}
    (hg : g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x) :
    ‖g‖ ≤ G := by
  rcases eq_or_ne g 0 with rfl | hgne
  · simpa using hG
  · have hsub := apply_add_inner_le_of_mem_subdifferential hg (x + g)
    rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at hsub
    have habs := hlip (x + g) x
    rw [add_sub_cancel_left] at habs
    have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hgne
    have hmul : ‖g‖ * ‖g‖ ≤ G * ‖g‖ := by
      calc ‖g‖ * ‖g‖ = ‖g‖ ^ 2 := (sq ‖g‖).symm
        _ ≤ f (x + g) - f x := by linarith
        _ ≤ |f (x + g) - f x| := le_abs_self _
        _ ≤ G * ‖g‖ := habs
    exact le_of_mul_le_mul_right hmul hgn

/-- Every convex function on a finite-dimensional real inner product space has a nonempty
subdifferential at every point. -/
theorem subdifferential_nonempty_of_convexOn_finiteDimensional [FiniteDimensional ℝ H]
    {f : H → ℝ} (hconv : ConvexOn ℝ univ f) (x : H) :
    (TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x).Nonempty := by
  have hbot : ∀ y : H, (f y : EReal) ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hepi : Convex ℝ {p : H × ℝ | (f p.1 : EReal) ≤ (p.2 : EReal)} := by
    simpa [EReal.coe_le_coe_iff] using hconv.convex_epigraph
  have hdom : x ∈ interior {y : H | (f y : EReal) ≠ ⊤} := by
    simp [interior_univ]
  exact TauCeti.nonempty_subdifferential_of_mem_interior (f := fun z ↦ (f z : EReal))
    hepi hbot hdom

end SubdifferentialBridges

end Papers.arxiv_2505_20219

end
