module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zepeng Wang and Juan Peypouquet, "Fast convex optimization via inertial systems with
asymptotically vanishing viscosity and Hessian-driven damping", arXiv:2506.21730v2 (2025-07-17),
https://arxiv.org/abs/2506.21730. Original paper copyright (c) 2025 Zepeng Wang and Juan
Peypouquet, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements, definitions, and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness

import PaperLib.Optimization.FirstOrder.StrongSmooth
import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Accelerated Proximal-Gradient Definitions and Energy Identity (`arXiv:2506.21730v2`, Section 4)

Core definitions, proximal descent inequalities, subdifferential Polyak–Łojasiewicz framework,
discrete energy identity, and statement-discrepancy counterexample for Section 4 of Zepeng Wang
and Juan Peypouquet, *Fast convex optimization via inertial systems with asymptotically vanishing
viscosity and Hessian-driven damping* (`arXiv:2506.21730v2`, `2025-07-17`), verified under
standard Lean axioms.

For a real Hilbert space `H`, a convex `L`-smooth function `f : H → ℝ`, and a proper, convex,
lower semicontinuous extended-real regularizer `g : H → EReal`, this module provides:

* The accelerated proximal-gradient recursion `(APM)` (FISTA with parameter `α > 0` and stepsize
  `s`), its constructive iterate generator `(apmX, apmY)` from `x_1 = y_1 = y₁`, effective-domain
  invariance, and coupled residual identity;
* The subdifferential Polyak–Łojasiewicz inequality `IsSubdiffPolyakLojasiewicz` for
  `F : H → EReal`, its equivalence with smooth Polyak–Łojasiewicz on convex differentiable `f`,
  and its derivation from `μ`-strong convexity of `f`;
* Three-point proximal-gradient descent inequalities under `μ`-strong convexity or convexity
  of `f`, and composite gradient-mapping dominance under `IsSubdiffPolyakLojasiewicz`;
* The discrete energy sequence `E_k = (1 / 2) * ‖x_k - y_k‖ ^ 2 + s * (F(y_k) - F^*)`, the exact
  repaired energy increment identity, and a counterexample to the printed `‖x_{k+1} - x_{k+1}‖^2`
  typo.

## Main declarations

* `Papers.arxiv_2506_21730.IsAPMSeq`, `Papers.arxiv_2506_21730.apmState`,
  `Papers.arxiv_2506_21730.apmX`, `Papers.arxiv_2506_21730.apmY`,
  `Papers.arxiv_2506_21730.apply_apm_y_ne_top`, `Papers.arxiv_2506_21730.apm_x_sub_y_succ`:
  the `(APM)` recursion, constructive iterate generator, domain invariance, and residual identity.
* `Papers.arxiv_2506_21730.IsSubdiffPolyakLojasiewicz`,
  `Papers.arxiv_2506_21730.isSubdiffPolyakLojasiewicz_coe_iff`,
  `Papers.arxiv_2506_21730.isSubdiffPolyakLojasiewicz_erealCompositeObj_of_strongConvexOn`:
  subdifferential Polyak–Łojasiewicz condition, smooth equivalence, and strong-convexity criterion.
* `Papers.arxiv_2506_21730.compositeObj_sub_smul_gradMapping_le_of_strongConvexOn`,
  `Papers.arxiv_2506_21730.compositeObj_sub_smul_gradMapping_le_of_convexOn`,
  `Papers.arxiv_2506_21730.erealCompositeObj_sub_smul_gradMapping_le_of_strongConvexOn`,
  `Papers.arxiv_2506_21730.erealCompositeObj_sub_smul_gradMapping_le_of_convexOn`,
  `Papers.arxiv_2506_21730.two_mul_compositeObj_sub_le_norm_gradMapping_sq`: proximal descent
  inequalities and composite Polyak–Łojasiewicz gradient-mapping bound.
* `Papers.arxiv_2506_21730.apmEnergy`, `Papers.arxiv_2506_21730.apmEnergy_succ_sub_eq`,
  `Papers.arxiv_2506_21730.erratum_apmEnergy_succ_sub_xx_typo_ne`: discrete energy sequence,
  exact energy increment identity, and statement-discrepancy counterexample for
  `‖x_{k+1} - x_{k+1}‖^2`.

## Source correspondence

Read against `main.tex` (`arXiv:2506.21730v2`, `2025-07-17`,
Section 4, lines 612–728):

* Problem (4.1), Algorithm `(APM)`, and identity Eq. (4.2) (lines 614–633):
  `Papers.arxiv_2506_21730.IsAPMSeq`, `Papers.arxiv_2506_21730.apmState`,
  `Papers.arxiv_2506_21730.apmX`, `Papers.arxiv_2506_21730.apmY`,
  `Papers.arxiv_2506_21730.isAPMSeq_apmX_apmY`, `Papers.arxiv_2506_21730.apply_apm_y_ne_top`,
  `Papers.arxiv_2506_21730.apm_x_sub_y_succ`, `Papers.arxiv_2506_21730.IsSubdiffPolyakLojasiewicz`.
* Lemma 4.1 (lines 638–642):
  `Papers.arxiv_2506_21730.erealCompositeObj_sub_smul_gradMapping_le_of_strongConvexOn`,
  `Papers.arxiv_2506_21730.erealCompositeObj_sub_smul_gradMapping_le_of_convexOn`,
  `Papers.arxiv_2506_21730.compositeObj_sub_smul_gradMapping_le_of_strongConvexOn`,
  `Papers.arxiv_2506_21730.compositeObj_sub_smul_gradMapping_le_of_convexOn`.
* Lemma 4.2 (lines 645–667):
  `Papers.arxiv_2506_21730.two_mul_compositeObj_sub_le_norm_gradMapping_sq`.
* Energy Eq. (4.3) and Proposition 4.3 (lines 677–728):
  `Papers.arxiv_2506_21730.apmEnergy`, `Papers.arxiv_2506_21730.apmEnergy_succ_sub_eq`,
  `Papers.arxiv_2506_21730.erratum_apmEnergy_succ_sub_xx_typo_ne`.

## Formalization notes

* **Typo `‖x_{k+1} - x_{k+1}‖^2` in Proposition 4.3 (`main.tex:687,725,759-760`):**
  Lines 687 and 725 print `‖x_{k+1} - x_{k+1}‖^2` (identically zero) in place of
  `‖x_{k+1} - y_{k+1}‖^2 = ‖φ_{k+1}‖^2` obtained by substituting Eq. (4.2) into
  line 720. `Papers.arxiv_2506_21730.apmEnergy_succ_sub_eq` establishes the exact repaired
  identity with `‖x (k + 1) - y (k + 1)‖ ^ 2`, while
  `Papers.arxiv_2506_21730.erratum_apmEnergy_succ_sub_xx_typo_ne` shows on `H = ℝ` with
  `f(z) = (1 / 2) * z ^ 2`, `g = 0`, `L = 1`, `s = 1 / 2`, `α = 1`, and `x_1 = y_1 = 1` that all
  standing assumptions of Section 4 hold while the printed expression with `‖x_2 - x_2‖^2` fails
  at `k = 1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_21730

open Filter Set Topology
open scoped NNReal RealInnerProductSpace

/-! ### Accelerated proximal-gradient recursion `(APM)` and constructive iterates -/

section APMDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Accelerated proximal-gradient sequence `(APM)` (`1`-indexed):
`y_{k + 1} = x_k - s • G_s(x_k)` and `x_{k + 1} = y_{k + 1} + (k / (k + α)) • (y_{k + 1} - y_k)`
for all `k ≥ 1`, where `G_s = TauCeti.gradMapping (gradient f) g s`. -/
def IsAPMSeq (α : ℝ) (s : ℝ≥0) (f : H → ℝ) (g : H → EReal) (x y : ℕ → H) : Prop :=
  (∀ k ≥ 1, y (k + 1) = x k - (s : ℝ) • TauCeti.gradMapping (gradient f) g s (x k)) ∧
    (∀ k ≥ 1, x (k + 1) = y (k + 1) + ((k : ℝ) / ((k : ℝ) + α)) • (y (k + 1) - y k))

/-- Defining formula for `Papers.arxiv_2506_21730.IsAPMSeq`. -/
theorem isAPMSeq_def (α : ℝ) (s : ℝ≥0) (f : H → ℝ) (g : H → EReal) (x y : ℕ → H) :
    IsAPMSeq α s f g x y =
      ((∀ k ≥ 1, y (k + 1) = x k - (s : ℝ) • TauCeti.gradMapping (gradient f) g s (x k)) ∧
        (∀ k ≥ 1, x (k + 1) =
          y (k + 1) + ((k : ℝ) / ((k : ℝ) + α)) • (y (k + 1) - y k))) := by
  unfold IsAPMSeq
  rfl

@[simp, grind =]
theorem isAPMSeq_iff {α : ℝ} {s : ℝ≥0} {f : H → ℝ} {g : H → EReal} {x y : ℕ → H} :
    IsAPMSeq α s f g x y ↔
      (∀ k ≥ 1, y (k + 1) = x k - (s : ℝ) • TauCeti.gradMapping (gradient f) g s (x k)) ∧
        (∀ k ≥ 1, x (k + 1) =
          y (k + 1) + ((k : ℝ) / ((k : ℝ) + α)) • (y (k + 1) - y k)) := by
  rw [isAPMSeq_def]

/-- Proximal-gradient update `y_{k + 1} = x_k - s • G_s(x_k)` for an `(APM)` sequence (`k ≥ 1`). -/
theorem IsAPMSeq.y_succ {α : ℝ} {s : ℝ≥0} {f : H → ℝ} {g : H → EReal} {x y : ℕ → H}
    (h : IsAPMSeq α s f g x y) {k : ℕ} (hk : 1 ≤ k) :
    y (k + 1) = x k - (s : ℝ) • TauCeti.gradMapping (gradient f) g s (x k) :=
  (isAPMSeq_iff.1 h).1 k hk

/-- Inertial extrapolation update `x_{k + 1} = y_{k + 1} + (k / (k + α)) • (y_{k + 1} - y_k)` for
an `(APM)` sequence (`k ≥ 1`). -/
theorem IsAPMSeq.x_succ {α : ℝ} {s : ℝ≥0} {f : H → ℝ} {g : H → EReal} {x y : ℕ → H}
    (h : IsAPMSeq α s f g x y) {k : ℕ} (hk : 1 ≤ k) :
    x (k + 1) = y (k + 1) + ((k : ℝ) / ((k : ℝ) + α)) • (y (k + 1) - y k) :=
  (isAPMSeq_iff.1 h).2 k hk

/-- For positive stepsize `0 < s`, the `(APM)` iterate `y_{k + 1}` coincides with the
forward–backward proximal-gradient step `TauCeti.proxGradStep (gradient f) g s (x k)`. -/
theorem IsAPMSeq.y_succ_eq_proxGradStep {α : ℝ} {s : ℝ≥0} {f : H → ℝ} {g : H → EReal}
    {x y : ℕ → H} (h : IsAPMSeq α s f g x y) (hs : 0 < s) {k : ℕ} (hk : 1 ≤ k) :
    y (k + 1) = TauCeti.proxGradStep (gradient f) g s (x k) := by
  rw [h.y_succ hk, ← TauCeti.proxGradStep_eq_sub_smul_gradMapping (gradient f) g hs (x k)]

/-- Effective-domain invariance of `(APM)`: when `g` is proper, convex, and lower semicontinuous,
`0 < s`, and `g (y 1) ≠ ⊤`, every iterate `y k` with `k ≥ 1` satisfies `g (y k) ≠ ⊤`. -/
theorem apply_apm_y_ne_top {α : ℝ} {s : ℝ≥0} {f : H → ℝ} {g : H → EReal} {x y : ℕ → H}
    (h : IsAPMSeq α s f g x y) (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    (hs : 0 < s) (hy1 : g (y 1) ≠ ⊤) {k : ℕ} (hk : 1 ≤ k) : g (y k) ≠ ⊤ := by
  induction k, hk using Nat.le_induction with
  | base => exact hy1
  | succ m hm _ =>
    rw [h.y_succ_eq_proxGradStep hs hm]
    exact TauCeti.apply_proxGradStep_ne_top (gradient f) hg_prop hg_lsc hg_conv hs (x m)

/-- Coupled residual recurrence
`x_{k + 1} - y_{k + 1} = (k / (k + α)) • (x_k - y_k - s • G_s(x_k))` for any `(APM)` sequence and
`k ≥ 1`. -/
theorem apm_x_sub_y_succ {α : ℝ} {s : ℝ≥0} {f : H → ℝ} {g : H → EReal} {x y : ℕ → H}
    (h : IsAPMSeq α s f g x y) {k : ℕ} (hk : 1 ≤ k) :
    x (k + 1) - y (k + 1) = ((k : ℝ) / ((k : ℝ) + α)) •
      (x k - y k - (s : ℝ) • TauCeti.gradMapping (gradient f) g s (x k)) := by
  rw [h.x_succ hk, add_sub_cancel_left, h.y_succ hk]; congr 1; abel

/-- Coupled state sequence `(x_k, y_k)` generated by `(APM)` from initial point `x_1 = y_1 = y₁`
(with index `0` also set to `(y₁, y₁)`). -/
def apmState (α : ℝ) (s : ℝ≥0) (f : H → ℝ) (g : H → EReal) (y₁ : H) : ℕ → H × H
  | 0 => (y₁, y₁)
  | 1 => (y₁, y₁)
  | k + 2 =>
    let p := apmState α s f g y₁ (k + 1)
    let yNext := p.1 - (s : ℝ) • TauCeti.gradMapping (gradient f) g s p.1
    (yNext + (((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + α)) • (yNext - p.2), yNext)

/-- Defining recursion for `Papers.arxiv_2506_21730.apmState`. -/
theorem apmState_def (α : ℝ) (s : ℝ≥0) (f : H → ℝ) (g : H → EReal) (y₁ : H) (k : ℕ) :
    apmState α s f g y₁ k =
      match k with
      | 0 => (y₁, y₁)
      | 1 => (y₁, y₁)
      | m + 2 =>
        let p := apmState α s f g y₁ (m + 1)
        let yNext := p.1 - (s : ℝ) • TauCeti.gradMapping (gradient f) g s p.1
        (yNext + (((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) + α)) • (yNext - p.2), yNext) := by
  cases k with
  | zero => unfold apmState; rfl
  | succ n =>
    cases n with
    | zero => unfold apmState; rfl
    | succ m => rw [apmState]

@[simp, grind =]
theorem apmState_zero (α : ℝ) (s : ℝ≥0) (f : H → ℝ) (g : H → EReal) (y₁ : H) :
    apmState α s f g y₁ 0 = (y₁, y₁) := by
  rw [apmState_def]

@[simp, grind =]
theorem apmState_one (α : ℝ) (s : ℝ≥0) (f : H → ℝ) (g : H → EReal) (y₁ : H) :
    apmState α s f g y₁ 1 = (y₁, y₁) := by
  rw [apmState_def]

@[simp, grind =]
theorem apmState_add_two (α : ℝ) (s : ℝ≥0) (f : H → ℝ) (g : H → EReal) (y₁ : H) (k : ℕ) :
    apmState α s f g y₁ (k + 2) =
      let p := apmState α s f g y₁ (k + 1)
      let yNext := p.1 - (s : ℝ) • TauCeti.gradMapping (gradient f) g s p.1
      (yNext + (((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + α)) • (yNext - p.2), yNext) := by
  rw [apmState]

/-- Extrapolated iterate sequence `x_k` generated by `(APM)` from `x_1 = y_1 = y₁`. -/
def apmX (α : ℝ) (s : ℝ≥0) (f : H → ℝ) (g : H → EReal) (y₁ : H) (k : ℕ) : H :=
  (apmState α s f g y₁ k).1

/-- Defining projection for `Papers.arxiv_2506_21730.apmX`. -/
theorem apmX_def (α : ℝ) (s : ℝ≥0) (f : H → ℝ) (g : H → EReal) (y₁ : H) (k : ℕ) :
    apmX α s f g y₁ k = (apmState α s f g y₁ k).1 := by
  unfold apmX
  rfl

@[simp, grind =]
theorem apmX_zero (α : ℝ) (s : ℝ≥0) (f : H → ℝ) (g : H → EReal) (y₁ : H) :
    apmX α s f g y₁ 0 = y₁ := by
  rw [apmX_def, apmState_zero]

@[simp, grind =]
theorem apmX_one (α : ℝ) (s : ℝ≥0) (f : H → ℝ) (g : H → EReal) (y₁ : H) :
    apmX α s f g y₁ 1 = y₁ := by
  rw [apmX_def, apmState_one]

/-- Proximal-gradient iterate sequence `y_k` generated by `(APM)` from `x_1 = y_1 = y₁`. -/
def apmY (α : ℝ) (s : ℝ≥0) (f : H → ℝ) (g : H → EReal) (y₁ : H) (k : ℕ) : H :=
  (apmState α s f g y₁ k).2

/-- Defining projection for `Papers.arxiv_2506_21730.apmY`. -/
theorem apmY_def (α : ℝ) (s : ℝ≥0) (f : H → ℝ) (g : H → EReal) (y₁ : H) (k : ℕ) :
    apmY α s f g y₁ k = (apmState α s f g y₁ k).2 := by
  unfold apmY
  rfl

@[simp, grind =]
theorem apmY_zero (α : ℝ) (s : ℝ≥0) (f : H → ℝ) (g : H → EReal) (y₁ : H) :
    apmY α s f g y₁ 0 = y₁ := by
  rw [apmY_def, apmState_zero]

@[simp, grind =]
theorem apmY_one (α : ℝ) (s : ℝ≥0) (f : H → ℝ) (g : H → EReal) (y₁ : H) :
    apmY α s f g y₁ 1 = y₁ := by
  rw [apmY_def, apmState_one]

/-- The constructive sequences `apmX` and `apmY` satisfy the `(APM)` recursion `IsAPMSeq`. -/
theorem isAPMSeq_apmX_apmY (α : ℝ) (s : ℝ≥0) (f : H → ℝ) (g : H → EReal) (y₁ : H) :
    IsAPMSeq α s f g (apmX α s f g y₁) (apmY α s f g y₁) := by
  rw [isAPMSeq_iff]
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩ <;>
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      simp [apmX_def, apmY_def, apmState_add_two]

end APMDefs

/-! ### Subdifferential Polyak–Łojasiewicz inequality for extended-real objectives -/

section SubdiffPL

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Nonsmooth subdifferential Polyak–Łojasiewicz condition with constant `μ > 0` and minimum value
`FStar`: `F` is bounded below by `FStar` and every subgradient `ξ ∈ ∂F(y)` satisfies
`2 * μ * ((F y).toReal - FStar) ≤ ‖ξ‖ ^ 2`. -/
def IsSubdiffPolyakLojasiewicz (μ FStar : ℝ) (F : H → EReal) : Prop :=
  0 < μ ∧ (∀ z : H, (FStar : EReal) ≤ F z) ∧
    ∀ y : H, ∀ ξ ∈ TauCeti.subdifferential (innerₗ H) F y,
      2 * μ * ((F y).toReal - FStar) ≤ ‖ξ‖ ^ 2

/-- Defining formula for `Papers.arxiv_2506_21730.IsSubdiffPolyakLojasiewicz`. -/
theorem isSubdiffPolyakLojasiewicz_def (μ FStar : ℝ) (F : H → EReal) :
    IsSubdiffPolyakLojasiewicz μ FStar F =
      (0 < μ ∧ (∀ z : H, (FStar : EReal) ≤ F z) ∧
        ∀ y : H, ∀ ξ ∈ TauCeti.subdifferential (innerₗ H) F y,
          2 * μ * ((F y).toReal - FStar) ≤ ‖ξ‖ ^ 2) := by
  unfold IsSubdiffPolyakLojasiewicz
  rfl

@[simp, grind =]
theorem isSubdiffPolyakLojasiewicz_iff {μ FStar : ℝ} {F : H → EReal} :
    IsSubdiffPolyakLojasiewicz μ FStar F ↔
      0 < μ ∧ (∀ z : H, (FStar : EReal) ≤ F z) ∧
        ∀ y : H, ∀ ξ ∈ TauCeti.subdifferential (innerₗ H) F y,
          2 * μ * ((F y).toReal - FStar) ≤ ‖ξ‖ ^ 2 := by
  rw [isSubdiffPolyakLojasiewicz_def]

/-- Strict positivity of the Polyak–Łojasiewicz parameter `μ`. -/
theorem IsSubdiffPolyakLojasiewicz.pos {μ FStar : ℝ} {F : H → EReal}
    (h : IsSubdiffPolyakLojasiewicz μ FStar F) : 0 < μ :=
  (isSubdiffPolyakLojasiewicz_iff.1 h).1

/-- Global lower bound `(FStar : EReal) ≤ F z` under `IsSubdiffPolyakLojasiewicz`. -/
theorem IsSubdiffPolyakLojasiewicz.coe_le {μ FStar : ℝ} {F : H → EReal}
    (h : IsSubdiffPolyakLojasiewicz μ FStar F) (z : H) : (FStar : EReal) ≤ F z :=
  (isSubdiffPolyakLojasiewicz_iff.1 h).2.1 z

/-- Subgradient dominance `2 * μ * ((F y).toReal - FStar) ≤ ‖ξ‖ ^ 2` for `ξ ∈ ∂F(y)`. -/
theorem IsSubdiffPolyakLojasiewicz.two_mul_toReal_sub_le {μ FStar : ℝ} {F : H → EReal}
    (h : IsSubdiffPolyakLojasiewicz μ FStar F) {y ξ : H}
    (hξ : ξ ∈ TauCeti.subdifferential (innerₗ H) F y) :
    2 * μ * ((F y).toReal - FStar) ≤ ‖ξ‖ ^ 2 :=
  (isSubdiffPolyakLojasiewicz_iff.1 h).2.2 y ξ hξ

/-- Real lower bound `FStar ≤ compositeObj f g z` at any `z` with `g z ≠ ⊤` when
`erealCompositeObj f g` satisfies `IsSubdiffPolyakLojasiewicz μ FStar` and `g` is proper. -/
theorem IsSubdiffPolyakLojasiewicz.le_compositeObj {μ FStar : ℝ} {f : H → ℝ} {g : H → EReal}
    (h : IsSubdiffPolyakLojasiewicz μ FStar (TauCeti.erealCompositeObj f g))
    (hg_prop : TauCeti.IsProper g) {z : H} (hz : g z ≠ ⊤) :
    FStar ≤ TauCeti.compositeObj f g z := by
  have hle := h.coe_le z
  rwa [TauCeti.erealCompositeObj_eq_coe_compositeObj (hg_prop.ne_bot z) hz,
    EReal.coe_le_coe_iff] at hle

/-- If `f` is `μ`-strongly convex (`0 < μ`), `g` is proper and convex, and `xStar` globally
minimizes `erealCompositeObj f g` with `FStar = compositeObj f g xStar`, then
`erealCompositeObj f g` satisfies `IsSubdiffPolyakLojasiewicz μ FStar`. -/
theorem isSubdiffPolyakLojasiewicz_erealCompositeObj_of_strongConvexOn {μ FStar : ℝ} {f : H → ℝ}
    {g : H → EReal} {xStar : H} (hf_sc : StrongConvexOn Set.univ μ f) (hμ : 0 < μ)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hmin : ∀ z : H, TauCeti.erealCompositeObj f g xStar ≤ TauCeti.erealCompositeObj f g z)
    (hFStar : FStar = TauCeti.compositeObj f g xStar) :
    IsSubdiffPolyakLojasiewicz μ FStar (TauCeti.erealCompositeObj f g) := by
  obtain ⟨z₀, hz₀⟩ := hg_prop.exists_ne_top
  have hxStar_top : g xStar ≠ ⊤ := fun htop ↦ hz₀ <| TauCeti.erealCompositeObj_eq_top_iff.1 <|
    top_le_iff.1 (TauCeti.erealCompositeObj_eq_top_iff.2 htop ▸ hmin z₀)
  have hxStar_coe : TauCeti.erealCompositeObj f g xStar = (FStar : EReal) := by
    rw [hFStar, TauCeti.erealCompositeObj_eq_coe_compositeObj (hg_prop.ne_bot xStar) hxStar_top]
  refine ⟨hμ, fun z ↦ hxStar_coe ▸ hmin z, fun y ξ hξ ↦ ?_⟩
  have hy_top : g y ≠ ⊤ :=
    mt TauCeti.erealCompositeObj_eq_top_iff.2 (TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hξ)
  have hy_real : (TauCeti.erealCompositeObj f g y).toReal = TauCeti.compositeObj f g y := by
    rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hg_prop.ne_bot y) hy_top, EReal.toReal_coe]
  rw [hy_real, hFStar]
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ⟪xStar - y, ξ⟫ ≤ TauCeti.compositeObj f g xStar - TauCeti.compositeObj f g y -
        (1 - t) * (μ / 2 * ‖y - xStar‖ ^ 2) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    set w := (1 - t) • y + t • xStar
    have hw_top : g w ≠ ⊤ := (TauCeti.convex_setOf_ne_top hg_conv) hy_top hxStar_top
      (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hsub_w := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hξ
      (mt TauCeti.erealCompositeObj_eq_top_iff.1 hw_top)
    have hw_real : (TauCeti.erealCompositeObj f g w).toReal = TauCeti.compositeObj f g w := by
      rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hg_prop.ne_bot w) hw_top, EReal.toReal_coe]
    rw [hy_real, hw_real, innerₗ_apply_apply,
      show w - y = t • (xStar - y) by dsimp only [w]; module, real_inner_smul_left] at hsub_w
    have hf_w := hf_sc.2 (mem_univ y) (mem_univ xStar) (sub_nonneg.2 ht.2.le) ht.1.le
      (sub_add_cancel 1 t)
    have hg_w := (TauCeti.convexOn_toReal hg_conv hg_prop.ne_bot).2 hy_top hxStar_top
      (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hf_w hg_w
    rw [TauCeti.compositeObj_def, TauCeti.compositeObj_def] at hsub_w ⊢
    dsimp only [w] at hsub_w
    exact le_of_mul_le_mul_left (by nlinarith) ht.1
  have hlim : Tendsto (fun t : ℝ ↦ TauCeti.compositeObj f g xStar - TauCeti.compositeObj f g y -
      (1 - t) * (μ / 2 * ‖y - xStar‖ ^ 2)) (𝓝[>] 0)
      (𝓝 (TauCeti.compositeObj f g xStar - TauCeti.compositeObj f g y -
        (1 - 0) * (μ / 2 * ‖y - xStar‖ ^ 2))) :=
    (by fun_prop : Continuous _).continuousWithinAt
  have hgrowth := ge_of_tendsto hlim hev
  rw [sub_zero, one_mul, show xStar - y = -(y - xStar) by abel, inner_neg_left] at hgrowth
  nlinarith [real_inner_le_norm (y - xStar) ξ, sq_nonneg (μ * ‖y - xStar‖ - ‖ξ‖)]

/-- For a convex Fréchet-differentiable function `f : H → ℝ` on a real Hilbert space, the
subdifferential Polyak–Łojasiewicz condition on `x ↦ (f x : EReal)` is equivalent to the smooth
Polyak–Łojasiewicz condition `TauCeti.IsPolyakLojasiewicz μ FStar f (gradient f)`. -/
theorem isSubdiffPolyakLojasiewicz_coe_iff [CompleteSpace H] {μ FStar : ℝ} {f : H → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f) :
    IsSubdiffPolyakLojasiewicz μ FStar (fun x ↦ (f x : EReal)) ↔
      TauCeti.IsPolyakLojasiewicz μ FStar f (gradient f) := by
  have hfd_at : ∀ z : H, HasFDerivAt f (innerSL ℝ (gradient f z)) z := fun z ↦
    (hasGradientAt_iff_hasFDerivAt.1 (hf_diff z).hasGradientAt).congr_fderiv (by ext u; simp)
  have hsub_eq : ∀ y ξ : H,
      ξ ∈ TauCeti.subdifferential (innerₗ H) (fun x ↦ (f x : EReal)) y ↔ ξ = gradient f y := by
    intro y ξ
    rw [TauCeti.mem_subdifferential_coe_iff]
    refine ⟨fun hle ↦ ?_, fun hξ x' ↦ ?_⟩
    · set v := ξ - gradient f y
      have hd0 : HasDerivAt (fun s : ℝ ↦ f (y + s • v)) ⟪gradient f y, v⟫ 0 := by
        have hlin : HasDerivAt (fun s : ℝ ↦ y + s • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
        have hf0 : HasFDerivAt f (innerSL ℝ (gradient f y)) (y + (0 : ℝ) • v) := by
          simpa using hfd_at y
        simpa [Function.comp_def] using hf0.comp_hasDerivAt (0 : ℝ) hlin
      have hslope : Tendsto (slope (fun s : ℝ ↦ f (y + s • v)) 0) (𝓝[>] 0) (𝓝 ⟪gradient f y, v⟫) :=
        (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hd0.hasDerivWithinAt
      have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, ⟪v, ξ⟫ ≤ slope (fun s : ℝ ↦ f (y + s • v)) 0 t := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        have hm := hle (y + t • v)
        rw [add_sub_cancel_left, innerₗ_apply_apply, real_inner_smul_left] at hm
        simp only [slope_def_field, sub_zero, zero_smul, add_zero]
        rw [le_div_iff₀ ht]; linarith
      have hge := ge_of_tendsto hslope hev
      rw [real_inner_comm v (gradient f y)] at hge
      have hnorm : ‖v‖ ^ 2 ≤ 0 := by
        rw [← real_inner_self_eq_norm_sq, show ⟪v, v⟫ = ⟪v, ξ⟫ - ⟪v, gradient f y⟫ by
          dsimp only [v]; rw [inner_sub_right]]
        linarith
      exact sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg v]))
    · rw [hξ, innerₗ_apply_apply, real_inner_comm]
      exact hf_conv.add_inner_le_of_hasFDerivAt (hfd_at y) x'
  rw [isSubdiffPolyakLojasiewicz_iff, TauCeti.isPolyakLojasiewicz_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hlow, hdom⟩ x ↦ ?_, fun h ↦ ⟨fun z ↦ ?_, fun y ξ hξ ↦ ?_⟩⟩
  · exact ⟨EReal.coe_le_coe_iff.1 (hlow x),
      by simpa [EReal.toReal_coe] using hdom x (gradient f x) ((hsub_eq x (gradient f x)).2 rfl)⟩
  · exact EReal.coe_le_coe_iff.2 (h z).1
  · rw [(hsub_eq y ξ).1 hξ, EReal.toReal_coe]; exact (h y).2

end SubdiffPL

/-! ### Proximal three-point descent and composite Polyak–Łojasiewicz gradient-mapping bound -/

section ProxBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Real composite proximal-gradient three-point inequality under `μ`-strong convexity and
`L`-smoothness of `f`: for `0 < s`, every `x : H`, and every `y : H` with `g y ≠ ⊤`,
`F(x - s G_s(x)) ≤ F(y) + ⟪G_s(x), x - y⟫ - (s (2 - s L) / 2) ‖G_s(x)‖^2 - (μ / 2) ‖x - y‖^2`. -/
theorem compositeObj_sub_smul_gradMapping_le_of_strongConvexOn {μ L : ℝ} {f : H → ℝ}
    {g : H → EReal} {s : ℝ≥0} (hf_sc : StrongConvexOn Set.univ μ f)
    (hf_sm : TauCeti.HasLipschitzGrad L f (gradient f)) (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    (hs : 0 < s) (x : H) {y : H} (hy : g y ≠ ⊤) :
    TauCeti.compositeObj f g (x - (s : ℝ) • TauCeti.gradMapping (gradient f) g s x) ≤
      TauCeti.compositeObj f g y + ⟪TauCeti.gradMapping (gradient f) g s x, x - y⟫ -
        (s : ℝ) * (2 - (s : ℝ) * L) / 2 * ‖TauCeti.gradMapping (gradient f) g s x‖ ^ 2 -
        μ / 2 * ‖x - y‖ ^ 2 := by
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 hs
  have hstep := TauCeti.compositeObj_proxGradStep_sub_le hg_prop hg_lsc hg_conv hs
    hf_sm.apply_le_add_inner_add_div_norm_sq
    (fun u z ↦ hf_sc.add_inner_add_half_le_of_hasFDerivAt (hf_sm.hasFDerivAt u) z) x hy
  rw [TauCeti.proxGradStep_eq_sub_smul_gradMapping (gradient f) g hs x] at hstep
  set G := TauCeti.gradMapping (gradient f) g s x
  have hnorm1 : ‖x - (s : ℝ) • G - y‖ ^ 2 =
      ‖x - y‖ ^ 2 - 2 * (s : ℝ) * ⟪G, x - y⟫ + (s : ℝ) ^ 2 * ‖G‖ ^ 2 := by
    rw [show x - (s : ℝ) • G - y = (x - y) - (s : ℝ) • G by abel, norm_sub_sq_real,
      real_inner_smul_right, real_inner_comm (x - y) G, norm_smul, Real.norm_of_nonneg hs'.le,
      mul_pow]; ring
  have hnorm2 : ‖x - (s : ℝ) • G - x‖ ^ 2 = (s : ℝ) ^ 2 * ‖G‖ ^ 2 := by
    rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hs'.le, mul_pow]
  rw [hnorm1, hnorm2] at hstep
  have hs_ne : (s : ℝ) ≠ 0 := hs'.ne'
  have hrhs : 1 / (2 * (s : ℝ)) * ((1 - (s : ℝ) * μ) * ‖x - y‖ ^ 2 -
      (‖x - y‖ ^ 2 - 2 * (s : ℝ) * ⟪G, x - y⟫ + (s : ℝ) ^ 2 * ‖G‖ ^ 2) -
      (1 - (s : ℝ) * L) * ((s : ℝ) ^ 2 * ‖G‖ ^ 2)) =
      ⟪G, x - y⟫ - (s : ℝ) * (2 - (s : ℝ) * L) / 2 * ‖G‖ ^ 2 - μ / 2 * ‖x - y‖ ^ 2 := by
    field_simp; ring
  rw [hrhs] at hstep; linarith

/-- Real composite proximal-gradient three-point inequality for convex `L`-smooth `f` (`0 < s`,
`g y ≠ ⊤`). -/
theorem compositeObj_sub_smul_gradMapping_le_of_convexOn {L : ℝ} {f : H → ℝ} {g : H → EReal}
    {s : ℝ≥0} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_sm : TauCeti.HasLipschitzGrad L f (gradient f)) (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    (hs : 0 < s) (x : H) {y : H} (hy : g y ≠ ⊤) :
    TauCeti.compositeObj f g (x - (s : ℝ) • TauCeti.gradMapping (gradient f) g s x) ≤
      TauCeti.compositeObj f g y + ⟪TauCeti.gradMapping (gradient f) g s x, x - y⟫ -
        (s : ℝ) * (2 - (s : ℝ) * L) / 2 * ‖TauCeti.gradMapping (gradient f) g s x‖ ^ 2 := by
  simpa using compositeObj_sub_smul_gradMapping_le_of_strongConvexOn
    (strongConvexOn_zero.2 hf_conv) hf_sm hg_prop hg_conv hg_lsc hs x hy

/-- Extended-real composite proximal-gradient three-point inequality under `μ`-strong convexity
and `L`-smoothness of `f`, valid unrestrictedly for all `x, y : H` (`0 < s`). -/
theorem erealCompositeObj_sub_smul_gradMapping_le_of_strongConvexOn {μ L : ℝ} {f : H → ℝ}
    {g : H → EReal} {s : ℝ≥0} (hf_sc : StrongConvexOn Set.univ μ f)
    (hf_sm : TauCeti.HasLipschitzGrad L f (gradient f)) (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    (hs : 0 < s) (x y : H) :
    TauCeti.erealCompositeObj f g (x - (s : ℝ) • TauCeti.gradMapping (gradient f) g s x) ≤
      TauCeti.erealCompositeObj f g y +
        ((⟪TauCeti.gradMapping (gradient f) g s x, x - y⟫ -
          (s : ℝ) * (2 - (s : ℝ) * L) / 2 * ‖TauCeti.gradMapping (gradient f) g s x‖ ^ 2 -
          μ / 2 * ‖x - y‖ ^ 2 : ℝ) : EReal) := by
  rcases eq_or_ne (g y) ⊤ with hy | hy
  · rw [TauCeti.erealCompositeObj_eq_top_iff.2 hy, EReal.top_add_coe]; exact le_top
  · have hxPlus_top : g (x - (s : ℝ) • TauCeti.gradMapping (gradient f) g s x) ≠ ⊤ := by
      rw [← TauCeti.proxGradStep_eq_sub_smul_gradMapping (gradient f) g hs x]
      exact TauCeti.apply_proxGradStep_ne_top (gradient f) hg_prop hg_lsc hg_conv hs x
    rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hg_prop.ne_bot _) hxPlus_top,
      TauCeti.erealCompositeObj_eq_coe_compositeObj (hg_prop.ne_bot y) hy, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    linarith [compositeObj_sub_smul_gradMapping_le_of_strongConvexOn hf_sc hf_sm hg_prop hg_conv
      hg_lsc hs x hy]

/-- Extended-real composite proximal-gradient three-point inequality for convex `L`-smooth `f`,
valid unrestrictedly for all `x, y : H` (`0 < s`). -/
theorem erealCompositeObj_sub_smul_gradMapping_le_of_convexOn {L : ℝ} {f : H → ℝ} {g : H → EReal}
    {s : ℝ≥0} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_sm : TauCeti.HasLipschitzGrad L f (gradient f)) (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    (hs : 0 < s) (x y : H) :
    TauCeti.erealCompositeObj f g (x - (s : ℝ) • TauCeti.gradMapping (gradient f) g s x) ≤
      TauCeti.erealCompositeObj f g y +
        ((⟪TauCeti.gradMapping (gradient f) g s x, x - y⟫ -
          (s : ℝ) * (2 - (s : ℝ) * L) / 2 *
            ‖TauCeti.gradMapping (gradient f) g s x‖ ^ 2 : ℝ) : EReal) := by
  simpa using erealCompositeObj_sub_smul_gradMapping_le_of_strongConvexOn
    (strongConvexOn_zero.2 hf_conv) hf_sm hg_prop hg_conv hg_lsc hs x y

/-- Composite gradient-mapping Polyak–Łojasiewicz inequality: if `f` is convex and `L`-smooth
(`0 < L`), `g` is proper, convex, and lower semicontinuous, `F = f + g` satisfies
`IsSubdiffPolyakLojasiewicz μ FStar`, and `0 < s ≤ 1 / L`, then
`2 * μ * (F(x - s G_s(x)) - FStar) ≤ ‖G_s(x)‖ ^ 2` for every `x : H`. -/
theorem two_mul_compositeObj_sub_le_norm_gradMapping_sq {μ L FStar : ℝ} {f : H → ℝ}
    {g : H → EReal} {s : ℝ≥0} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_sm : TauCeti.HasLipschitzGrad L f (gradient f)) (hL : 0 < L)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g)
    (hPL : IsSubdiffPolyakLojasiewicz μ FStar (TauCeti.erealCompositeObj f g))
    (hs : 0 < s) (hsL : (s : ℝ) ≤ 1 / L) (x : H) :
    2 * μ * (TauCeti.compositeObj f g
        (x - (s : ℝ) • TauCeti.gradMapping (gradient f) g s x) - FStar) ≤
      ‖TauCeti.gradMapping (gradient f) g s x‖ ^ 2 := by
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 hs
  have hsL_mul : (s : ℝ) * L ≤ 1 := (le_div_iff₀ hL).1 hsL
  set G := TauCeti.gradMapping (gradient f) g s x
  set y := x - (s : ℝ) • G
  have hy_eq : y = TauCeti.proxGradStep (gradient f) g s x :=
    (TauCeti.proxGradStep_eq_sub_smul_gradMapping (gradient f) g hs x).symm
  have hgy_top : g y ≠ ⊤ :=
    hy_eq ▸ TauCeti.apply_proxGradStep_ne_top (gradient f) hg_prop hg_lsc hg_conv hs x
  have hsub_g : G - gradient f x ∈ TauCeti.subdifferential (innerₗ H) g y :=
    hy_eq ▸ TauCeti.gradMapping_sub_mem_subdifferential (gradient f) hg_prop hg_lsc hg_conv hs x
  set ξ := G + gradient f y - gradient f x
  have hξ_mem : ξ ∈ TauCeti.subdifferential (innerₗ H) (TauCeti.erealCompositeObj f g) y := by
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨TauCeti.erealCompositeObj_ne_bot hg_prop.ne_bot y,
      mt TauCeti.erealCompositeObj_eq_top_iff.1 hgy_top, fun z ↦ ?_⟩
    rcases eq_or_ne (g z) ⊤ with hgz | hgz
    · rw [TauCeti.erealCompositeObj_eq_top_iff.2 hgz]; exact le_top
    · have hg_ineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hsub_g hgz
      have hf_ineq := hf_conv.add_inner_le_of_hasFDerivAt (hf_sm.hasFDerivAt y) z
      rw [innerₗ_apply_apply] at hg_ineq ⊢
      rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hg_prop.ne_bot y) hgy_top,
        TauCeti.erealCompositeObj_eq_coe_compositeObj (hg_prop.ne_bot z) hgz, ← EReal.coe_add,
        EReal.coe_le_coe_iff, TauCeti.compositeObj_def, TauCeti.compositeObj_def,
        show ξ = (G - gradient f x) + gradient f y by dsimp only [ξ]; abel, inner_add_right,
        real_inner_comm (gradient f y) (z - y)]
      linarith
  have hpl_y := hPL.two_mul_toReal_sub_le hξ_mem
  rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hg_prop.ne_bot y) hgy_top,
    EReal.toReal_coe] at hpl_y
  set d := gradient f y - gradient f x
  have hξ_norm : ‖ξ‖ ^ 2 = ‖G‖ ^ 2 + 2 * ⟪G, d⟫ + ‖d‖ ^ 2 := by
    rw [show ξ = G + d by dsimp only [ξ, d]; abel, norm_add_sq_real]
  have hs_inner : (s : ℝ) * ⟪G, d⟫ = -⟪d, y - x⟫ := by
    rw [← real_inner_smul_left, show (s : ℝ) • G = -(y - x) by dsimp only [y]; abel,
      inner_neg_left, real_inner_comm]
  have hbh := TauCeti.baillon_haddad_of_convexOn_of_quad_upper_bound hL hf_conv
    hf_sm.hasFDerivAt hf_sm.apply_le_add_inner_add_div_norm_sq y x
  have hmul : (s : ℝ) * L * (‖ξ‖ ^ 2 - ‖G‖ ^ 2) ≤ 0 := by
    have h1 : (s : ℝ) * L * (‖ξ‖ ^ 2 - ‖G‖ ^ 2) =
        2 * L * ((s : ℝ) * ⟪G, d⟫) + (s : ℝ) * L * ‖d‖ ^ 2 := by rw [hξ_norm]; ring
    rw [h1, hs_inner]; nlinarith [sq_nonneg ‖d‖]
  exact hpl_y.trans (by linarith [nonpos_of_mul_nonpos_right hmul (mul_pos hs' hL)])

end ProxBounds

/-! ### Discrete energy sequence, repaired energy increment identity, and counterexample -/

section EnergyDefs

variable {H : Type*} [NormedAddCommGroup H]

/-- Discrete energy sequence `E_k = (1 / 2) * ‖x_k - y_k‖ ^ 2 + s * (F(y_k) - FStar)` associated
with `(APM)`. -/
def apmEnergy (s : ℝ≥0) (FStar : ℝ) (f : H → ℝ) (g : H → EReal) (x y : ℕ → H) (k : ℕ) : ℝ :=
  (1 / 2) * ‖x k - y k‖ ^ 2 + (s : ℝ) * (TauCeti.compositeObj f g (y k) - FStar)

/-- Defining formula for `Papers.arxiv_2506_21730.apmEnergy`. -/
theorem apmEnergy_def (s : ℝ≥0) (FStar : ℝ) (f : H → ℝ) (g : H → EReal) (x y : ℕ → H) (k : ℕ) :
    apmEnergy s FStar f g x y k =
      (1 / 2) * ‖x k - y k‖ ^ 2 + (s : ℝ) * (TauCeti.compositeObj f g (y k) - FStar) := by
  unfold apmEnergy
  rfl

@[simp, grind =]
theorem apmEnergy_zero_step (FStar : ℝ) (f : H → ℝ) (g : H → EReal) (x y : ℕ → H) (k : ℕ) :
    apmEnergy 0 FStar f g x y k = (1 / 2) * ‖x k - y k‖ ^ 2 := by simp [apmEnergy_def]

@[simp, grind =]
theorem apmEnergy_same (s : ℝ≥0) (FStar : ℝ) (f : H → ℝ) (g : H → EReal) (y : ℕ → H) (k : ℕ) :
    apmEnergy s FStar f g y y k = (s : ℝ) * (TauCeti.compositeObj f g (y k) - FStar) := by
  simp [apmEnergy_def]

/-- When `x k = y k`, the kinetic term in `apmEnergy` vanishes and `E_k = s * (F(y_k) - FStar)`. -/
theorem apmEnergy_of_eq (s : ℝ≥0) (FStar : ℝ) (f : H → ℝ) (g : H → EReal) {x y : ℕ → H} {k : ℕ}
    (hxy : x k = y k) :
    apmEnergy s FStar f g x y k = (s : ℝ) * (TauCeti.compositeObj f g (y k) - FStar) := by
  simp [apmEnergy_def, hxy]

end EnergyDefs

section EnergyEstimation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Exact discrete energy difference identity for `(APM)` (repairing the printed
`‖x_{k+1} - x_{k+1}‖^2` typo to `‖x (k + 1) - y (k + 1)‖ ^ 2`): for `0 < α` and `k ≥ 1`,
`E_{k+1} - E_k = -(α / k) (1 + α / (2 k)) ‖x_{k+1} - y_{k+1}‖^2 - s ⟪G_s(x_k), x_k - y_k⟫
  + (s^2 / 2) ‖G_s(x_k)‖^2 + s (F(y_{k+1}) - F(y_k))`. -/
theorem apmEnergy_succ_sub_eq {α FStar : ℝ} {s : ℝ≥0} {f : H → ℝ} {g : H → EReal} {x y : ℕ → H}
    (hα : 0 < α) (hseq : IsAPMSeq α s f g x y) {k : ℕ} (hk : 1 ≤ k) :
    apmEnergy s FStar f g x y (k + 1) - apmEnergy s FStar f g x y k =
      -(α / (k : ℝ)) * (1 + α / (2 * (k : ℝ))) * ‖x (k + 1) - y (k + 1)‖ ^ 2 -
        (s : ℝ) * ⟪TauCeti.gradMapping (gradient f) g s (x k), x k - y k⟫ +
        (s : ℝ) ^ 2 / 2 * ‖TauCeti.gradMapping (gradient f) g s (x k)‖ ^ 2 +
        (s : ℝ) * (TauCeti.compositeObj f g (y (k + 1)) - TauCeti.compositeObj f g (y k)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.1 hk))
  have hkα_pos : 0 < (k : ℝ) + α := add_pos hk_pos hα
  set G := TauCeti.gradMapping (gradient f) g s (x k)
  set φk := x k - y k
  set W := φk - (s : ℝ) • G
  have hφ_succ : ‖x (k + 1) - y (k + 1)‖ ^ 2 = ((k : ℝ) / ((k : ℝ) + α)) ^ 2 * ‖W‖ ^ 2 := by
    rw [apm_x_sub_y_succ hseq hk, norm_smul,
      Real.norm_of_nonneg (div_nonneg hk_pos.le hkα_pos.le), mul_pow]
  have hW_norm : ‖W‖ ^ 2 = ‖φk‖ ^ 2 - 2 * (s : ℝ) * ⟪G, φk⟫ + (s : ℝ) ^ 2 * ‖G‖ ^ 2 := by
    dsimp only [W]
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm φk G, norm_smul,
      Real.norm_of_nonneg (NNReal.coe_nonneg s), mul_pow]; ring
  rw [apmEnergy_def, apmEnergy_def, hφ_succ]
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hkα_ne : (k : ℝ) + α ≠ 0 := hkα_pos.ne'
  have hkin : (1 / 2) * (((k : ℝ) / ((k : ℝ) + α)) ^ 2 * ‖W‖ ^ 2) - (1 / 2) * ‖φk‖ ^ 2 =
      -(α / (k : ℝ)) * (1 + α / (2 * (k : ℝ))) * (((k : ℝ) / ((k : ℝ) + α)) ^ 2 * ‖W‖ ^ 2) +
        ((1 / 2) * ‖W‖ ^ 2 - (1 / 2) * ‖φk‖ ^ 2) := by field_simp; ring
  linarith [show (1 / 2) * ‖W‖ ^ 2 - (1 / 2) * ‖φk‖ ^ 2 =
    -(s : ℝ) * ⟪G, φk⟫ + (s : ℝ) ^ 2 / 2 * ‖G‖ ^ 2 by rw [hW_norm]; ring]

private lemma real_half_sq_props :
    let f : ℝ → ℝ := fun z ↦ (1 / 2) * z ^ 2
    StrongConvexOn Set.univ 1 f ∧ ConvexOn ℝ Set.univ f ∧
      TauCeti.HasLipschitzGrad 1 f (gradient f) ∧ gradient f = id := by
  intro f
  have hf_eq : f = fun z : ℝ ↦ ‖z‖ ^ 2 / 2 := by ext z; rw [Real.norm_eq_abs, sq_abs]; ring
  have hsm_id : TauCeti.HasLipschitzGrad 1 f id := hf_eq ▸ TauCeti.hasLipschitzGrad_half_norm_sq
  have hgrad : gradient f = id := funext fun z ↦ by
    have hfd := hsm_id.hasFDerivAt z
    have hg : HasGradientAt f (id z) z := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hd : InnerProductSpace.toDual ℝ ℝ (id z) = innerSL ℝ (id z) := by ext; simp
      rwa [hd]
    exact hg.gradient
  have hf_sc : StrongConvexOn Set.univ 1 f := by
    rw [strongConvexOn_iff_convex, show (fun z : ℝ ↦ f z - 1 / 2 * ‖z‖ ^ 2) = 0 by
      ext z; simp [f, Real.norm_eq_abs, sq_abs]]
    exact convexOn_const 0 convex_univ
  exact ⟨hf_sc, strongConvexOn_zero.1 (hf_sc.mono zero_le_one), hgrad.symm ▸ hsm_id, hgrad⟩

/-- Counterexample to the printed `‖x_{k+1} - x_{k+1}‖^2` formula: on `H = ℝ` with
`f(z) = (1 / 2) * z ^ 2` (`L = 1`), `g = 0`, `s = 1 / 2`, `α = 1`, and iterates
`x = apmX 1 (1 / 2) f 0 1`, `y = apmY 1 (1 / 2) f 0 1`, all standing assumptions hold
(convexity and `1`-smoothness of `f`, properness, convexity, and lower semicontinuity of `g = 0`,
global optimality of `0`, and `(APM)` recursion) while at `k = 1` the energy increment `E_2 - E_1`
differs strictly from the expression containing `‖x 2 - x 2‖ ^ 2`. -/
theorem erratum_apmEnergy_succ_sub_xx_typo_ne :
    let f : ℝ → ℝ := fun z ↦ (1 / 2) * z ^ 2
    let x := apmX 1 (1 / 2) f 0 1
    let y := apmY 1 (1 / 2) f 0 1
    ConvexOn ℝ Set.univ f ∧ TauCeti.HasLipschitzGrad 1 f (gradient f) ∧
      TauCeti.IsProper (0 : ℝ → EReal) ∧
      Convex ℝ {p : ℝ × ℝ | (0 : ℝ → EReal) p.1 ≤ p.2} ∧
      LowerSemicontinuous (0 : ℝ → EReal) ∧
      (∀ z : ℝ, TauCeti.erealCompositeObj f 0 0 ≤ TauCeti.erealCompositeObj f 0 z) ∧
      IsAPMSeq 1 (1 / 2) f 0 x y ∧
      apmEnergy (1 / 2) 0 f 0 x y 2 - apmEnergy (1 / 2) 0 f 0 x y 1 ≠
        -(1 / (1 : ℝ)) * (1 + 1 / (2 * (1 : ℝ))) * ‖x 2 - x 2‖ ^ 2 -
          ((1 / 2 : ℝ≥0) : ℝ) * ⟪TauCeti.gradMapping (gradient f) 0 (1 / 2) (x 1), x 1 - y 1⟫ +
          ((1 / 2 : ℝ≥0) : ℝ) ^ 2 / 2 * ‖TauCeti.gradMapping (gradient f) 0 (1 / 2) (x 1)‖ ^ 2 +
          ((1 / 2 : ℝ≥0) : ℝ) *
            (TauCeti.compositeObj f 0 (y 2) - TauCeti.compositeObj f 0 (y 1)) := by
  intro f x y
  obtain ⟨_, hf_conv, hf_sm, hgrad⟩ := real_half_sq_props
  have hg_prop : TauCeti.IsProper (0 : ℝ → EReal) := TauCeti.isProper_coe (0 : ℝ → ℝ)
  have hg_conv : Convex ℝ {p : ℝ × ℝ | (0 : ℝ → EReal) p.1 ≤ p.2} := by
    intro p hp q hq a b ha hb _
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, EReal.coe_nonneg] at hp hq ⊢
    exact add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hq)
  have hg_lsc : LowerSemicontinuous (0 : ℝ → EReal) := lowerSemicontinuous_const
  have hmin : ∀ z : ℝ, TauCeti.erealCompositeObj f 0 0 ≤ TauCeti.erealCompositeObj f 0 z := by
    intro z
    simp only [TauCeti.erealCompositeObj_zero_right, EReal.coe_le_coe_iff, f]
    norm_num
    exact sq_nonneg z
  have hseq : IsAPMSeq 1 (1 / 2) f 0 x y := isAPMSeq_apmX_apmY 1 (1 / 2) f 0 1
  refine ⟨hf_conv, hf_sm, hg_prop, hg_conv, hg_lsc, hmin, hseq, fun htypo ↦ ?_⟩
  have hexact := apmEnergy_succ_sub_eq (FStar := 0) one_pos hseq (le_rfl : 1 ≤ 1)
  have hdiff : x 2 - y 2 = (-1 / 4 : ℝ) := by
    have hxy := apm_x_sub_y_succ hseq (le_rfl : 1 ≤ 1)
    have hs : (0 : ℝ≥0) < 1 / 2 := by norm_num
    dsimp only [x, y] at hxy ⊢
    rw [show 1 + 1 = 2 from rfl, apmX_one, apmY_one,
      TauCeti.gradMapping_zero_regularizer (gradient f) hs 1, hgrad] at hxy
    norm_num at hxy ⊢; exact hxy
  rw [show 1 + 1 = 2 from rfl] at hexact
  rw [hexact, hdiff, sub_self, norm_zero] at htypo
  norm_num at htypo

end EnergyEstimation

end Papers.arxiv_2506_21730
