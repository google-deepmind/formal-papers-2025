module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laszlo Gacsi, Max H. Cohen, Tamas G.
   Molnar, "Activated Backstepping with Control Barrier Functions for the Safe Navigation of
   Automated Vehicles", arXiv:2508.20822 (v1), https://arxiv.org/abs/2508.20822, DOI:
   https://doi.org/10.1109/LCSYS.2025.3577096. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Optimization.Control.ControlBarrier

import PaperLib.Analysis.ODE.NagumoViability
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Control Barrier Functions and Safety Invariance

Formalizes the first half of Section II.A of Gacsi, Cohen, and Molnar (`arXiv:2508.20822v1`):

1. **Control-affine dynamics and CBF condition** (`controlAffineSystem`, `closedLoopField`,
   `dotH`, `extendedClassKInterval`, `IsExtendedClassKOn`, `IsControlBarrierFunctionWith`,
   `IsControlBarrierFunctionWithOn`, `IsControlBarrierFunction`):
   Definition 1 (`Eq. (4)`, Footnote 2) using `IsExtendedClassKOn` on an open
   interval `(-b, a)` containing `0` (`a, b ∈ (0, ∞]`, including finite `Ioo (-b) a` and
   `ℝ = (-∞, ∞)`) and `EReal`-valued `⨆` to avoid real-`iSup` totalization, bridged directly to
   `Dynamics.IsExtendedClassK`, `Dynamics.safeSet`, `Dynamics.lieDeriv`, and
   `Dynamics.cbfCondition`.
2. **Safety invariance and Lemma 1** (`isSafeOn_of_cbf`, `cbf_lemma_with`, `cbf_lemma`,
   `cbf_maximal_safe_trajectory`, `cbf_global_safe_trajectory_of_compact`):
   Theorem 1 proved via local Bouligand tangent-cone viability and Dini comparison
   on open neighborhoods of trajectories in `E_dom`, plus Lemma 1.

## Main declarations

* `Papers.arxiv_2508_20822.controlAffineSystem`, `Papers.arxiv_2508_20822.closedLoopField`,
  `Papers.arxiv_2508_20822.dotH`, `Papers.arxiv_2508_20822.extendedClassKInterval`,
  `Papers.arxiv_2508_20822.IsExtendedClassKOn`
* `Papers.arxiv_2508_20822.IsControlBarrierFunctionWith`,
  `Papers.arxiv_2508_20822.IsControlBarrierFunctionWithOn`,
  `Papers.arxiv_2508_20822.IsControlBarrierFunction`,
  `Papers.arxiv_2508_20822.IsSafeOn`
* `Papers.arxiv_2508_20822.cbf_lemma_with`, `Papers.arxiv_2508_20822.cbf_lemma`,
  `Papers.arxiv_2508_20822.isSafeOn_of_cbf`,
  `Papers.arxiv_2508_20822.cbf_maximal_safe_trajectory`,
  `Papers.arxiv_2508_20822.cbf_global_safe_trajectory_of_compact`

## Source correspondence

* `lcss_cdc_2025.tex` (`arXiv:2508.20822v1`, Section II.A):
  - `Eq. (1)`–`Eq. (3)`:
    `controlAffineSystem`, `closedLoopField`, `Dynamics.safeSet`.
  - Definition 1 (`Eq. (4)`), Footnote 2 (`line 208`): `extendedClassKInterval`,
    `IsControlBarrierFunctionWith`, `IsControlBarrierFunctionWithOn`,
    `IsControlBarrierFunction`.
  - Theorem 1 (`Eq. (5)`): `isSafeOn_of_cbf`,
    `cbf_maximal_safe_trajectory`, `cbf_global_safe_trajectory_of_compact`.
  - Lemma 1 (`Eq. (10)`): `cbf_lemma_with`, `cbf_lemma`.

## Formalization Notes

Definition 1 Footnote 2 (`line 208`) defines extended class-$\mathcal{K}$ functions on an open
interval `(-b, a)` containing `0` (`a, b > 0`). We formalize this via `extendedClassKInterval b a`
with `b, a : EReal` (`0 < b, 0 < a`), capturing both finite open intervals `Ioo (-b) a` (`b, a : ℝ`)
and extended intervals such as `ℝ = (-∞, ∞)` (`b = ⊤, a = ⊤`) needed when `h` is unbounded on
`E_dom`.
-/

public section

open Filter Metric Set Topology
open scoped NNReal Topology

namespace Papers.arxiv_2508_20822

/-! ### Control-Affine Systems, Safe Sets, and CBF Definition -/

section Definitions

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Control-affine dynamics `f(x) + g(x) u` (`Eq. (1)`). -/
@[nolint defsWithUnderscore]
def controlAffineSystem (f : E → E) (g : E → U →L[ℝ] E) (x : E) (u : U) : E :=
  f x + g x u

theorem controlAffineSystem_def (f : E → E) (g : E → U →L[ℝ] E) :
    controlAffineSystem f g = fun x u ↦ f x + g x u := by rfl

@[simp, grind =]
theorem controlAffineSystem_apply (f : E → E) (g : E → U →L[ℝ] E) (x : E) (u : U) :
    controlAffineSystem f g x u = f x + g x u := by rfl

/-- Closed-loop vector field `f(x) + g(x) k(x)` under state feedback `k` (`Eq. (2)`). -/
@[nolint defsWithUnderscore]
def closedLoopField (f : E → E) (g : E → U →L[ℝ] E) (k : E → U) (x : E) : E :=
  f x + g x (k x)

theorem closedLoopField_def (f : E → E) (g : E → U →L[ℝ] E) (k : E → U) :
    closedLoopField f g k = fun x ↦ f x + g x (k x) := by rfl

@[simp, grind =]
theorem closedLoopField_apply (f : E → E) (g : E → U →L[ℝ] E) (k : E → U) (x : E) :
    closedLoopField f g k x = f x + g x (k x) := by rfl

/-- Time derivative of `h` along `(f, g)` at `(x, u)`: `L_f h(x) + (Dh(x) ∘ g(x))(u)`. -/
@[nolint defsWithUnderscore]
noncomputable def dotH (f : E → E) (g : E → U →L[ℝ] E) (h : E → ℝ) (x : E) (u : U) : ℝ :=
  Dynamics.lieDeriv f h x + (fderiv ℝ h x).comp (g x) u

theorem dotH_def (f : E → E) (g : E → U →L[ℝ] E) (h : E → ℝ) (x : E) (u : U) :
    dotH f g h x u = Dynamics.lieDeriv f h x + (fderiv ℝ h x).comp (g x) u := by rfl

/-- Bridge between `Dynamics.cbfCondition` for `controlAffineSystem f g` and `dotH f g h x u`. -/
theorem dotH_eq_cbfCondition (f : E → E) (g : E → U →L[ℝ] E) (h : E → ℝ) (α : ℝ → ℝ)
    (x : E) (u : U) :
    Dynamics.cbfCondition (controlAffineSystem f g) h 0 α x u = dotH f g h x u + α (h x) := by
  rw [Dynamics.cbfCondition_apply, Dynamics.lieDeriv_def, controlAffineSystem_def]
  simp only [mul_zero, sub_zero, map_add]
  rw [dotH_def, Dynamics.lieDeriv_def, ContinuousLinearMap.comp_apply]

/-- Open interval `(-b, a)` containing `0` for `a, b ∈ (0, ∞]` (`0 < b, 0 < a` in `EReal`),
matching Definition 1 Footnote 2 (`lcss_cdc_2025.tex`, line 208). -/
@[nolint defsWithUnderscore]
def extendedClassKInterval (b a : EReal) : Set ℝ :=
  {r : ℝ | -b < (r : EReal) ∧ (r : EReal) < a}

theorem extendedClassKInterval_def (b a : EReal) :
    extendedClassKInterval b a = {r : ℝ | -b < (r : EReal) ∧ (r : EReal) < a} := by rfl

@[simp, grind =]
theorem mem_extendedClassKInterval_iff {b a : EReal} {r : ℝ} :
    r ∈ extendedClassKInterval b a ↔ -b < (r : EReal) ∧ (r : EReal) < a := by rfl

theorem zero_mem_extendedClassKInterval {b a : EReal} (hb : 0 < b) (ha : 0 < a) :
    (0 : ℝ) ∈ extendedClassKInterval b a :=
  ⟨by simpa only [EReal.coe_zero, neg_zero] using EReal.neg_lt_neg_iff.mpr hb,
    by simpa only [EReal.coe_zero] using ha⟩

@[simp]
theorem extendedClassKInterval_top : extendedClassKInterval ⊤ ⊤ = univ := by
  ext r
  simp [EReal.neg_top, EReal.bot_lt_coe, EReal.coe_lt_top]

theorem extendedClassKInterval_coe {b a : ℝ} :
    extendedClassKInterval (b : EReal) (a : EReal) = Ioo (-b) a := by
  ext r
  simp [mem_extendedClassKInterval_iff, ← EReal.coe_neg, EReal.coe_lt_coe_iff]

theorem isOpen_extendedClassKInterval (b a : EReal) : IsOpen (extendedClassKInterval b a) := by
  have h1 : IsOpen {r : ℝ | -b < (r : EReal)} :=
    isOpen_Ioi.preimage continuous_coe_real_ereal
  have h2 : IsOpen {r : ℝ | (r : EReal) < a} :=
    isOpen_Iio.preimage continuous_coe_real_ereal
  exact h1.inter h2

theorem ordConnected_extendedClassKInterval (b a : EReal) :
    OrdConnected (extendedClassKInterval b a) := by
  refine ⟨fun x hx y hy z hz ↦ ⟨?_, ?_⟩⟩
  · exact lt_of_lt_of_le hx.1 (EReal.coe_le_coe_iff.mpr hz.1)
  · exact lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hz.2) hy.2

/-- `α : ℝ → ℝ` is of extended class-$\mathcal{K}$ on a subset `I : Set ℝ` containing `0`
(`α 0 = 0`, continuous and strictly increasing on `I`, Definition 1 Footnote 2). -/
@[nolint defsWithUnderscore]
def IsExtendedClassKOn (α : ℝ → ℝ) (I : Set ℝ) : Prop :=
  (0 : ℝ) ∈ I ∧ ContinuousOn α I ∧ α 0 = 0 ∧ StrictMonoOn α I

theorem isExtendedClassKOn_def (α : ℝ → ℝ) (I : Set ℝ) :
    IsExtendedClassKOn α I = ((0 : ℝ) ∈ I ∧ ContinuousOn α I ∧ α 0 = 0 ∧ StrictMonoOn α I) := by
  rfl

@[simp, grind =]
theorem isExtendedClassKOn_iff {α : ℝ → ℝ} {I : Set ℝ} :
    IsExtendedClassKOn α I ↔ (0 : ℝ) ∈ I ∧ ContinuousOn α I ∧ α 0 = 0 ∧ StrictMonoOn α I := by
  rfl

namespace IsExtendedClassKOn

theorem zero_mem {α : ℝ → ℝ} {I : Set ℝ} (h : IsExtendedClassKOn α I) : (0 : ℝ) ∈ I := h.1
theorem continuousOn {α : ℝ → ℝ} {I : Set ℝ} (h : IsExtendedClassKOn α I) :
    ContinuousOn α I := h.2.1
theorem map_zero {α : ℝ → ℝ} {I : Set ℝ} (h : IsExtendedClassKOn α I) : α 0 = 0 := h.2.2.1
theorem strictMonoOn {α : ℝ → ℝ} {I : Set ℝ} (h : IsExtendedClassKOn α I) :
    StrictMonoOn α I := h.2.2.2

theorem pos_of_pos {α : ℝ → ℝ} {I : Set ℝ} (h : IsExtendedClassKOn α I) {r : ℝ} (hr : r ∈ I)
    (hr0 : 0 < r) : 0 < α r :=
  h.map_zero ▸ h.strictMonoOn h.zero_mem hr hr0

theorem neg_of_neg {α : ℝ → ℝ} {I : Set ℝ} (h : IsExtendedClassKOn α I) {r : ℝ} (hr : r ∈ I)
    (hr0 : r < 0) : α r < 0 :=
  h.map_zero ▸ h.strictMonoOn hr h.zero_mem hr0

theorem nonneg_of_nonneg {α : ℝ → ℝ} {I : Set ℝ} (h : IsExtendedClassKOn α I) {r : ℝ} (hr : r ∈ I)
    (hr0 : 0 ≤ r) : 0 ≤ α r :=
  h.map_zero ▸ h.strictMonoOn.monotoneOn h.zero_mem hr hr0

theorem nonpos_of_nonpos {α : ℝ → ℝ} {I : Set ℝ} (h : IsExtendedClassKOn α I) {r : ℝ} (hr : r ∈ I)
    (hr0 : r ≤ 0) : α r ≤ 0 :=
  h.map_zero ▸ h.strictMonoOn.monotoneOn hr h.zero_mem hr0

end IsExtendedClassKOn

/-- A continuous global extended class-$\mathcal{K}$ function satisfies
`IsExtendedClassKOn` on `extendedClassKInterval ⊤ ⊤ = ℝ`. -/
theorem isExtendedClassKOn_extendedClassKInterval_top {α : ℝ → ℝ}
    (hα_cont : Continuous α) (hα_K : Dynamics.IsExtendedClassK α) :
    IsExtendedClassKOn α (extendedClassKInterval ⊤ ⊤) := by
  rw [extendedClassKInterval_top]
  exact ⟨mem_univ 0, hα_cont.continuousOn, hα_K.map_zero, hα_K.strictMono.strictMonoOn univ⟩

/-- `h` is a control barrier function for `(f, g)` witnessed by an extended class-$\mathcal{K}$
function `α` on an open interval `(-b, a)` containing `0` (`a, b ∈ (0, ∞]`) and an open domain
`E_dom ⊇ Dynamics.safeSet h` with `h '' E_dom ⊆ (-b, a)` (`Eq. (4)`, Footnote 2). -/
@[nolint defsWithUnderscore]
def IsControlBarrierFunctionWith (f : E → E) (g : E → U →L[ℝ] E) (h : E → ℝ)
    (α : ℝ → ℝ) (E_dom : Set E) : Prop :=
  IsOpen E_dom ∧ Dynamics.safeSet h ⊆ E_dom ∧
    (∃ b a : EReal, 0 < b ∧ 0 < a ∧
      IsExtendedClassKOn α (extendedClassKInterval b a) ∧
      ∀ x ∈ E_dom, h x ∈ extendedClassKInterval b a) ∧
    ∀ x ∈ E_dom, ((-α (h x) : ℝ) : EReal) < ⨆ u : U, (dotH f g h x u : EReal)

theorem isControlBarrierFunctionWith_def (f : E → E) (g : E → U →L[ℝ] E) (h : E → ℝ)
    (α : ℝ → ℝ) (E_dom : Set E) :
    IsControlBarrierFunctionWith f g h α E_dom =
      (IsOpen E_dom ∧ Dynamics.safeSet h ⊆ E_dom ∧
        (∃ b a : EReal, 0 < b ∧ 0 < a ∧
          IsExtendedClassKOn α (extendedClassKInterval b a) ∧
          ∀ x ∈ E_dom, h x ∈ extendedClassKInterval b a) ∧
        ∀ x ∈ E_dom, ((-α (h x) : ℝ) : EReal) < ⨆ u : U, (dotH f g h x u : EReal)) := by rfl

@[simp, grind =]
theorem isControlBarrierFunctionWith_iff (f : E → E) (g : E → U →L[ℝ] E) (h : E → ℝ)
    (α : ℝ → ℝ) (E_dom : Set E) :
    IsControlBarrierFunctionWith f g h α E_dom ↔
      IsOpen E_dom ∧ Dynamics.safeSet h ⊆ E_dom ∧
        (∃ b a : EReal, 0 < b ∧ 0 < a ∧
          IsExtendedClassKOn α (extendedClassKInterval b a) ∧
          ∀ x ∈ E_dom, h x ∈ extendedClassKInterval b a) ∧
        ∀ x ∈ E_dom, ((-α (h x) : ℝ) : EReal) < ⨆ u : U, (dotH f g h x u : EReal) := by rfl

/-- `h` is a control barrier function for `(f, g)` on an open state-space domain `X_dom`,
witnessed by an extended class-$\mathcal{K}$ function `α` on `(-b, a)` (`a, b ∈ (0, ∞]`) and
open set `E_dom` satisfying `X_dom ∩ Dynamics.safeSet h ⊆ E_dom` and `h '' E_dom ⊆ (-b, a)`
(`Eq. (4)`, Footnote 2). -/
@[nolint defsWithUnderscore]
def IsControlBarrierFunctionWithOn (f : E → E) (g : E → U →L[ℝ] E) (h : E → ℝ)
    (α : ℝ → ℝ) (X_dom E_dom : Set E) : Prop :=
  IsOpen X_dom ∧ IsOpen E_dom ∧ X_dom ∩ Dynamics.safeSet h ⊆ E_dom ∧
    (∃ b a : EReal, 0 < b ∧ 0 < a ∧
      IsExtendedClassKOn α (extendedClassKInterval b a) ∧
      ∀ x ∈ E_dom, h x ∈ extendedClassKInterval b a) ∧
    ∀ x ∈ E_dom, ((-α (h x) : ℝ) : EReal) < ⨆ u : U, (dotH f g h x u : EReal)

theorem isControlBarrierFunctionWithOn_def (f : E → E) (g : E → U →L[ℝ] E) (h : E → ℝ)
    (α : ℝ → ℝ) (X_dom E_dom : Set E) :
    IsControlBarrierFunctionWithOn f g h α X_dom E_dom =
      (IsOpen X_dom ∧ IsOpen E_dom ∧ X_dom ∩ Dynamics.safeSet h ⊆ E_dom ∧
        (∃ b a : EReal, 0 < b ∧ 0 < a ∧
          IsExtendedClassKOn α (extendedClassKInterval b a) ∧
          ∀ x ∈ E_dom, h x ∈ extendedClassKInterval b a) ∧
        ∀ x ∈ E_dom, ((-α (h x) : ℝ) : EReal) < ⨆ u : U, (dotH f g h x u : EReal)) := by
  rfl

@[simp, grind =]
theorem isControlBarrierFunctionWithOn_iff (f : E → E) (g : E → U →L[ℝ] E) (h : E → ℝ)
    (α : ℝ → ℝ) (X_dom E_dom : Set E) :
    IsControlBarrierFunctionWithOn f g h α X_dom E_dom ↔
      IsOpen X_dom ∧ IsOpen E_dom ∧ X_dom ∩ Dynamics.safeSet h ⊆ E_dom ∧
        (∃ b a : EReal, 0 < b ∧ 0 < a ∧
          IsExtendedClassKOn α (extendedClassKInterval b a) ∧
          ∀ x ∈ E_dom, h x ∈ extendedClassKInterval b a) ∧
        ∀ x ∈ E_dom, ((-α (h x) : ℝ) : EReal) < ⨆ u : U, (dotH f g h x u : EReal) := by
  rfl

theorem IsControlBarrierFunctionWith.on {f : E → E} {g : E → U →L[ℝ] E} {h : E → ℝ}
    {α : ℝ → ℝ} {E_dom : Set E} (hcbf : IsControlBarrierFunctionWith f g h α E_dom) :
    IsControlBarrierFunctionWithOn f g h α univ E_dom :=
  ⟨isOpen_univ, hcbf.1, fun _ hx ↦ hcbf.2.1 hx.2, hcbf.2.2⟩

/-- Pointwise existential characterization of the `EReal` supremum CBF condition. -/
theorem lt_iSup_dotH_iff_exists {f : E → E} {g : E → U →L[ℝ] E} {h : E → ℝ} {α : ℝ → ℝ} {x : E} :
    ((-α (h x) : ℝ) : EReal) < ⨆ u : U, (dotH f g h x u : EReal) ↔
      ∃ u : U, -α (h x) < dotH f g h x u := by
  simp only [lt_iSup_iff, EReal.coe_lt_coe_iff]

/-- `h` is a control barrier function for `(f, g)` on `Dynamics.safeSet h` (Definition 1). -/
@[nolint defsWithUnderscore]
def IsControlBarrierFunction (f : E → E) (g : E → U →L[ℝ] E) (h : E → ℝ) : Prop :=
  ∃ α E_dom, IsControlBarrierFunctionWith f g h α E_dom

theorem isControlBarrierFunction_def (f : E → E) (g : E → U →L[ℝ] E) (h : E → ℝ) :
    IsControlBarrierFunction f g h =
      ∃ α E_dom, IsControlBarrierFunctionWith f g h α E_dom := by rfl

@[simp, grind =]
theorem isControlBarrierFunction_iff (f : E → E) (g : E → U →L[ℝ] E) (h : E → ℝ) :
    IsControlBarrierFunction f g h ↔
      ∃ α E_dom, IsControlBarrierFunctionWith f g h α E_dom := by rfl

/-- Construct `IsControlBarrierFunctionWith` from a global continuous extended class-$\mathcal{K}$
function `α : ℝ → ℝ` (`b = a = ⊤`). -/
theorem isControlBarrierFunctionWith_of_global {f : E → E} {g : E → U →L[ℝ] E} {h : E → ℝ}
    {α : ℝ → ℝ} {E_dom : Set E} (hE : IsOpen E_dom) (hSE : Dynamics.safeSet h ⊆ E_dom)
    (hα_cont : Continuous α) (hα_K : Dynamics.IsExtendedClassK α)
    (hcond : ∀ x ∈ E_dom, ((-α (h x) : ℝ) : EReal) < ⨆ u : U, (dotH f g h x u : EReal)) :
    IsControlBarrierFunctionWith f g h α E_dom :=
  ⟨hE, hSE,
    ⟨⊤, ⊤, EReal.zero_lt_top, EReal.zero_lt_top,
      isExtendedClassKOn_extendedClassKInterval_top hα_cont hα_K,
      fun _ _ ↦ by rw [extendedClassKInterval_top]; trivial⟩,
    hcond⟩

/-- Construct `IsControlBarrierFunctionWith` from a local extended class-$\mathcal{K}$
function `α : (-b, a) → ℝ` with finite bounds `0 < b, 0 < a` (`Ioo (-b) a`). -/
theorem isControlBarrierFunctionWith_of_Ioo {f : E → E} {g : E → U →L[ℝ] E} {h : E → ℝ}
    {α : ℝ → ℝ} {b a : ℝ} {E_dom : Set E}
    (hE : IsOpen E_dom) (hSE : Dynamics.safeSet h ⊆ E_dom)
    (hb : 0 < b) (ha : 0 < a) (hα_K : IsExtendedClassKOn α (Ioo (-b) a))
    (hmem : ∀ x ∈ E_dom, h x ∈ Ioo (-b) a)
    (hcond : ∀ x ∈ E_dom, ((-α (h x) : ℝ) : EReal) < ⨆ u : U, (dotH f g h x u : EReal)) :
    IsControlBarrierFunctionWith f g h α E_dom :=
  ⟨hE, hSE,
    ⟨(b : EReal), (a : EReal), EReal.coe_pos.mpr hb, EReal.coe_pos.mpr ha,
      by rwa [extendedClassKInterval_coe],
      fun x hx ↦ by rw [extendedClassKInterval_coe]; exact hmem x hx⟩,
    hcond⟩

/-- Construct `IsControlBarrierFunctionWithOn` from a global continuous extended
class-$\mathcal{K}$ function `α : ℝ → ℝ` (`b = a = ⊤`). -/
theorem isControlBarrierFunctionWithOn_of_global {f : E → E} {g : E → U →L[ℝ] E} {h : E → ℝ}
    {α : ℝ → ℝ} {X_dom E_dom : Set E} (hX : IsOpen X_dom) (hE : IsOpen E_dom)
    (hXSE : X_dom ∩ Dynamics.safeSet h ⊆ E_dom)
    (hα_cont : Continuous α) (hα_K : Dynamics.IsExtendedClassK α)
    (hcond : ∀ x ∈ E_dom, ((-α (h x) : ℝ) : EReal) < ⨆ u : U, (dotH f g h x u : EReal)) :
    IsControlBarrierFunctionWithOn f g h α X_dom E_dom :=
  ⟨hX, hE, hXSE,
    ⟨⊤, ⊤, EReal.zero_lt_top, EReal.zero_lt_top,
      isExtendedClassKOn_extendedClassKInterval_top hα_cont hα_K,
      fun _ _ ↦ by rw [extendedClassKInterval_top]; trivial⟩,
    hcond⟩

/-- Construct `IsControlBarrierFunctionWithOn` from a local extended class-$\mathcal{K}$
function `α : (-b, a) → ℝ` with finite bounds `0 < b, 0 < a` (`Ioo (-b) a`). -/
theorem isControlBarrierFunctionWithOn_of_Ioo {f : E → E} {g : E → U →L[ℝ] E} {h : E → ℝ}
    {α : ℝ → ℝ} {b a : ℝ} {X_dom E_dom : Set E}
    (hX : IsOpen X_dom) (hE : IsOpen E_dom) (hXSE : X_dom ∩ Dynamics.safeSet h ⊆ E_dom)
    (hb : 0 < b) (ha : 0 < a) (hα_K : IsExtendedClassKOn α (Ioo (-b) a))
    (hmem : ∀ x ∈ E_dom, h x ∈ Ioo (-b) a)
    (hcond : ∀ x ∈ E_dom, ((-α (h x) : ℝ) : EReal) < ⨆ u : U, (dotH f g h x u : EReal)) :
    IsControlBarrierFunctionWithOn f g h α X_dom E_dom :=
  ⟨hX, hE, hXSE,
    ⟨(b : EReal), (a : EReal), EReal.coe_pos.mpr hb, EReal.coe_pos.mpr ha,
      by rwa [extendedClassKInterval_coe],
      fun x hx ↦ by rw [extendedClassKInterval_coe]; exact hmem x hx⟩,
    hcond⟩

/-- Forward invariance of `S` along all local forward ODE solutions of `v` in `dom`. -/
@[nolint defsWithUnderscore]
def IsSafeOn (v : E → E) (dom S : Set E) : Prop :=
  ∀ x₀ ∈ S, ∀ T ≥ 0, ∀ x : ℝ → E,
    ODE.IsLocalForwardODESol v dom x₀ T x → ∀ t ∈ Set.Icc 0 T, x t ∈ S

theorem isSafeOn_def (v : E → E) (dom S : Set E) :
    IsSafeOn v dom S =
      (∀ x₀ ∈ S, ∀ T ≥ 0, ∀ x : ℝ → E,
        ODE.IsLocalForwardODESol v dom x₀ T x → ∀ t ∈ Set.Icc 0 T, x t ∈ S) := by rfl

@[simp, grind =]
theorem isSafeOn_iff (v : E → E) (dom S : Set E) :
    IsSafeOn v dom S ↔
      ∀ x₀ ∈ S, ∀ T ≥ 0, ∀ x : ℝ → E,
        ODE.IsLocalForwardODESol v dom x₀ T x → ∀ t ∈ Set.Icc 0 T, x t ∈ S := by rfl

/-- `IsSafeOn` implies half-open trajectory invariance on `[0, T)`. -/
theorem IsSafeOn.mem_of_isForwardODESolIco {v : E → E} {dom S : Set E}
    (hsafe : IsSafeOn v dom S) {x₀ : E} (hx₀ : x₀ ∈ S) {T : ℝ} {x : ℝ → E}
    (hx : ODE.IsForwardODESolIco v dom x₀ T x) {t : ℝ} (ht : t ∈ Set.Ico 0 T) : x t ∈ S :=
  hsafe x₀ hx₀ t ht.1 x (ODE.IsForwardODESolIco.restrict_Icc hx ht.1 ht.2) t ⟨ht.1, le_rfl⟩

/-- `IsSafeOn` implies `ODE.IsForwardInvariantOn`. -/
theorem IsSafeOn.isForwardInvariantOn {v : E → E} {dom S : Set E}
    (hsafe : IsSafeOn v dom S) : ODE.IsForwardInvariantOn v dom S :=
  fun x₀ hx₀ x hx t ht ↦
    hsafe x₀ hx₀ t ht x (ODE.IsGlobalForwardODESol.restrict_Icc hx ht) t ⟨ht, le_rfl⟩

end Definitions

/-! ### Lemma 1 and Theorem 1 (Safety Invariance) -/

section LemmaAndSafety

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- **Lemma 1 (fixed `α, E_dom`)**: `h` satisfies the CBF condition with `(α, E_dom)`
iff `L_g h(x) = 0 → L_f h(x) > -α(h(x))` for all `x ∈ E_dom`. -/
theorem cbf_lemma_with {f : E → E} {g : E → U →L[ℝ] E} {h : E → ℝ} {α : ℝ → ℝ}
    {E_dom : Set E} :
    IsControlBarrierFunctionWith f g h α E_dom ↔
      IsOpen E_dom ∧ Dynamics.safeSet h ⊆ E_dom ∧
        (∃ b a : EReal, 0 < b ∧ 0 < a ∧
          IsExtendedClassKOn α (extendedClassKInterval b a) ∧
          ∀ x ∈ E_dom, h x ∈ extendedClassKInterval b a) ∧
        ∀ x ∈ E_dom, (fderiv ℝ h x).comp (g x) = 0 → -α (h x) < Dynamics.lieDeriv f h x := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun x _ ↦ ?_
  rw [lt_iSup_dotH_iff_exists]
  constructor
  · rintro ⟨u, hu⟩ hcomp
    simpa only [dotH_def, hcomp, zero_apply, add_zero] using hu
  · intro h0
    by_cases hcomp : (fderiv ℝ h x).comp (g x) = 0
    · exact ⟨0, by simpa only [dotH_def, hcomp, zero_apply, add_zero] using h0 hcomp⟩
    · obtain ⟨w, hw⟩ : ∃ w : U, (fderiv ℝ h x).comp (g x) w ≠ 0 := by
        by_contra hnone
        push Not at hnone
        exact hcomp (ContinuousLinearMap.ext fun y ↦ hnone y)
      refine ⟨((-α (h x) + 1 - Dynamics.lieDeriv f h x) /
        ((fderiv ℝ h x).comp (g x) w)) • w, ?_⟩
      rw [dotH_def, map_smul, smul_eq_mul, div_mul_cancel₀ _ hw]
      linarith

/-- **Lemma 1**: `h` is a CBF on `Dynamics.safeSet h` iff there exist an open
interval `(-b, a)` containing `0` (`a, b ∈ (0, ∞]`), extended class-$\mathcal{K}$ `α` on
`(-b, a)`, and open `E_dom ⊇ Dynamics.safeSet h` with `h '' E_dom ⊆ (-b, a)` such that
`L_g h(x) = 0 → L_f h(x) > -α(h(x))` for all `x ∈ E_dom`. -/
theorem cbf_lemma {f : E → E} {g : E → U →L[ℝ] E} {h : E → ℝ} :
    IsControlBarrierFunction f g h ↔
      ∃ α E_dom, IsOpen E_dom ∧ Dynamics.safeSet h ⊆ E_dom ∧
        (∃ b a : EReal, 0 < b ∧ 0 < a ∧
          IsExtendedClassKOn α (extendedClassKInterval b a) ∧
          ∀ x ∈ E_dom, h x ∈ extendedClassKInterval b a) ∧
        ∀ x ∈ E_dom, (fderiv ℝ h x).comp (g x) = 0 → -α (h x) < Dynamics.lieDeriv f h x := by
  simp only [isControlBarrierFunction_iff, cbf_lemma_with]

/-- Closed-loop vector field `closedLoopField f g k` is locally Lipschitz on an open set `E_dom`
whenever `f`, `g`, and `k` are locally Lipschitz on `E_dom`. -/
theorem locallyLipschitzOn_closedLoopField {f : E → E} {g : E → U →L[ℝ] E} {k : E → U}
    {E_dom : Set E} (hE : IsOpen E_dom)
    (hf : LocallyLipschitzOn E_dom f) (hg : LocallyLipschitzOn E_dom g)
    (hk : LocallyLipschitzOn E_dom k) :
    LocallyLipschitzOn E_dom (closedLoopField f g k) := by
  intro x hx
  obtain ⟨Kf, sf, hsf, hlipf⟩ := hf hx
  obtain ⟨Kg, sg, hsg, hlipg⟩ := hg hx
  obtain ⟨Kk, sk, hsk, hlipk⟩ := hk hx
  rw [hE.nhdsWithin_eq hx] at hsf hsg hsk
  obtain ⟨r, hr, hr_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hsf (inter_mem hsg hsk))
  let Mg : ℝ := ‖g x‖ + (Kg : ℝ) * r
  let Mk : ℝ := ‖k x‖ + (Kk : ℝ) * r
  let K : ℝ≥0 := Kf + ⟨Mg * (Kk : ℝ) + (Kg : ℝ) * Mk, by positivity⟩
  have hK : (K : ℝ) = (Kf : ℝ) + (Mg * (Kk : ℝ) + (Kg : ℝ) * Mk) :=
    (NNReal.coe_add Kf ⟨Mg * (Kk : ℝ) + (Kg : ℝ) * Mk, _⟩).trans rfl
  refine ⟨K, closedBall x r, nhdsWithin_le_nhds (closedBall_mem_nhds x hr),
    LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
  have hx_mem : x ∈ closedBall x r := mem_closedBall_self hr.le
  have hfyz : ‖f y - f z‖ ≤ (Kf : ℝ) * ‖y - z‖ := by
    simpa only [dist_eq_norm] using
      (hlipf.mono (hr_sub.trans inter_subset_left)).dist_le_mul y hy z hz
  have hgyz : ‖g y - g z‖ ≤ (Kg : ℝ) * ‖y - z‖ := by
    simpa only [dist_eq_norm] using
      (hlipg.mono (hr_sub.trans (inter_subset_right.trans inter_subset_left))).dist_le_mul y hy z hz
  have hkyz : ‖k y - k z‖ ≤ (Kk : ℝ) * ‖y - z‖ := by
    simpa only [dist_eq_norm] using
      (hlipk.mono (hr_sub.trans (inter_subset_right.trans inter_subset_right))).dist_le_mul
        y hy z hz
  have hgy_bd : ‖g y‖ ≤ Mg := by
    have hgyx : ‖g y - g x‖ ≤ (Kg : ℝ) * ‖y - x‖ := by
      simpa only [dist_eq_norm] using
        (hlipg.mono (hr_sub.trans (inter_subset_right.trans inter_subset_left))).dist_le_mul
          y hy x hx_mem
    have hyx : ‖y - x‖ ≤ r := mem_closedBall_iff_norm.mp hy
    linarith [norm_le_norm_sub_add (g y) (g x),
      mul_le_mul_of_nonneg_left hyx Kg.coe_nonneg]
  have hkz_bd : ‖k z‖ ≤ Mk := by
    have hkzx : ‖k z - k x‖ ≤ (Kk : ℝ) * ‖z - x‖ := by
      simpa only [dist_eq_norm] using
        (hlipk.mono (hr_sub.trans (inter_subset_right.trans inter_subset_right))).dist_le_mul
          z hz x hx_mem
    have hzx : ‖z - x‖ ≤ r := mem_closedBall_iff_norm.mp hz
    linarith [norm_le_norm_sub_add (k z) (k x),
      mul_le_mul_of_nonneg_left hzx Kk.coe_nonneg]
  have hgkyz : ‖g y (k y) - g z (k z)‖ ≤ (Mg * (Kk : ℝ) + (Kg : ℝ) * Mk) * ‖y - z‖ := by
    have hsplit : g y (k y) - g z (k z) = g y (k y - k z) + (g y - g z) (k z) := by
      simp only [map_sub, sub_apply]
      abel
    rw [hsplit]
    calc ‖g y (k y - k z) + (g y - g z) (k z)‖
        ≤ ‖g y (k y - k z)‖ + ‖(g y - g z) (k z)‖ := norm_add_le _ _
      _ ≤ ‖g y‖ * ‖k y - k z‖ + ‖g y - g z‖ * ‖k z‖ :=
          add_le_add ((g y).le_opNorm _) ((g y - g z).le_opNorm _)
      _ ≤ Mg * ((Kk : ℝ) * ‖y - z‖) + ((Kg : ℝ) * ‖y - z‖) * Mk :=
          add_le_add (mul_le_mul hgy_bd hkyz (norm_nonneg _) (by positivity))
            (mul_le_mul hgyz hkz_bd (norm_nonneg _) (by positivity))
      _ = (Mg * (Kk : ℝ) + (Kg : ℝ) * Mk) * ‖y - z‖ := by ring
  rw [dist_eq_norm, closedLoopField_apply, closedLoopField_apply]
  have hcl_split : (f y + g y (k y)) - (f z + g z (k z)) =
      (f y - f z) + (g y (k y) - g z (k z)) := by
    abel
  rw [hcl_split]
  calc ‖(f y - f z) + (g y (k y) - g z (k z))‖
      ≤ ‖f y - f z‖ + ‖g y (k y) - g z (k z)‖ := norm_add_le _ _
    _ ≤ (Kf : ℝ) * ‖y - z‖ + (Mg * (Kk : ℝ) + (Kg : ℝ) * Mk) * ‖y - z‖ := add_le_add hfyz hgkyz
    _ = (K : ℝ) * dist y z := by
        rw [dist_eq_norm, hK]
        ring

private lemma mem_tangentConeAt_safeSet_of_cbf
    {f : E → E} {g : E → U →L[ℝ] E} {h : E → ℝ} {α : ℝ → ℝ} {E_dom : Set E} {k : E → U}
    (hcbf : IsControlBarrierFunctionWith f g h α E_dom)
    (hh : ContDiffOn ℝ 1 h E_dom)
    (hsafe : ∀ x ∈ Dynamics.safeSet h, -α (h x) ≤ dotH f g h x (k x))
    {p : E} (hp : p ∈ Dynamics.safeSet h) :
    closedLoopField f g k p ∈ tangentConeAt ℝ≥0 (Dynamics.safeSet h) p := by
  rcases hcbf with ⟨hE_open, hSE, ⟨_, _, _, _, hα, _⟩, hcond⟩
  have hpE : p ∈ E_dom := hSE hp
  have hp_diff : DifferentiableAt ℝ h p :=
    (hh.contDiffAt (hE_open.mem_nhds hpE)).differentiableAt one_ne_zero
  rcases lt_or_eq_of_le ((Dynamics.mem_safeSet_iff h p).mp hp) with hpos | heq
  · have hopen_pos : {y ∈ E_dom | 0 < h y} ⊆ Dynamics.safeSet h := fun _ hy ↦ hy.2.le
    have hmem_int : p ∈ interior (Dynamics.safeSet h) := by
      rw [mem_interior_iff_mem_nhds]
      exact Filter.mem_of_superset
        (inter_mem (hE_open.mem_nhds hpE)
          (hp_diff.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hpos)))
        hopen_pos
    rw [ODE.tangentConeAt_eq_univ_of_mem_interior hmem_int]
    trivial
  · have hpos_deriv : ∃ u : U, 0 < dotH f g h p u := by
      obtain ⟨u, hu⟩ := lt_iSup_dotH_iff_exists.mp (hcond p hpE)
      rw [← heq, hα.map_zero, neg_zero] at hu
      exact ⟨u, hu⟩
    have hfderiv_ne : fderiv ℝ h p ≠ 0 := by
      intro h0
      obtain ⟨u, hu⟩ := hpos_deriv
      simp [dotH_def, Dynamics.lieDeriv_def, h0] at hu
    obtain ⟨w, hw⟩ : ∃ w : E, 0 < fderiv ℝ h p w := by
      by_contra hnone
      push Not at hnone
      exact hfderiv_ne (ContinuousLinearMap.ext fun y ↦
        le_antisymm (hnone y) (by simpa using neg_le_neg (hnone (-y))))
    have hv_nonneg : 0 ≤ fderiv ℝ h p (closedLoopField f g k p) := by
      have hsf := hsafe p hp
      rw [← heq, hα.map_zero, neg_zero] at hsf
      simpa only [dotH_def, Dynamics.lieDeriv_def, ContinuousLinearMap.comp_apply,
        ← map_add, closedLoopField_apply] using hsf
    have hlim_seq : ∀ n : ℕ,
        closedLoopField f g k p + ((1 : ℝ) / (n + 1 : ℝ)) • w ∈
          tangentConeAt ℝ≥0 (Dynamics.safeSet h) p := by
      intro n
      set ε : ℝ := (1 : ℝ) / (n + 1 : ℝ)
      have hε : 0 < ε := by positivity
      set vε : E := closedLoopField f g k p + ε • w
      have hd_pos : 0 < fderiv ℝ h p vε := by
        rw [map_add, map_smul, smul_eq_mul]
        nlinarith
      have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (h (p + t • vε) - h p))
          (𝓝[>] 0) (𝓝 (fderiv ℝ h p vε)) := by
        have hline : HasDerivAt (fun t : ℝ ↦ p + t • vε) vε 0 := by
          simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const vε).const_add p
        have hcomp : HasDerivAt (fun t : ℝ ↦ h (p + t • vε)) (fderiv ℝ h p vε) 0 := by
          have h0 : HasFDerivAt h (fderiv ℝ h p) (p + (0 : ℝ) • vε) := by
            simpa only [zero_smul, add_zero] using hp_diff.hasFDerivAt
          simpa only [Function.comp_def] using h0.comp_hasDerivAt 0 hline
        have htend := (hasDerivAt_iff_tendsto_slope_zero.mp hcomp).mono_left
          (nhdsWithin_mono 0 fun t (ht : t ∈ Set.Ioi 0) ↦ ne_of_gt ht)
        simpa only [zero_add, zero_smul, add_zero, smul_eq_mul] using htend
      have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < h (p + t • vε) := by
        filter_upwards [self_mem_nhdsWithin, hslope (Ioi_mem_nhds hd_pos)] with t ht hgt
        have htpos : 0 < t := ht
        have hprod : 0 < t * (t⁻¹ * (h (p + t • vε) - h p)) := mul_pos htpos hgt
        rw [← mul_assoc, mul_inv_cancel₀ htpos.ne', one_mul, ← heq, sub_zero] at hprod
        exact hprod
      obtain ⟨δ, hδ, hδ_mem⟩ := Metric.mem_nhdsWithin_iff.mp hev
      refine ODE.mem_tangentConeAt_nnreal_iff_seq.mpr
        ⟨fun m ↦ δ / (m + 2 : ℝ), fun m ↦ p + (δ / (m + 2 : ℝ)) • vε,
          fun _ ↦ by positivity, ?_, fun m ↦ ?_, ?_⟩
      · have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m + 2 : ℝ)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
            fun m ↦ by simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]; ring
        simpa only [mul_zero, mul_one_div] using h1.const_mul δ
      · have hm_pos : 0 < δ / (m + 2 : ℝ) := by positivity
        have hm_lt : δ / (m + 2 : ℝ) < δ :=
          div_lt_self hδ (by linarith [Nat.cast_nonneg (α := ℝ) m])
        have hball : δ / (m + 2 : ℝ) ∈ Metric.ball 0 δ ∩ Set.Ioi 0 :=
          ⟨by rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hm_pos.le]; exact hm_lt,
            hm_pos⟩
        have hpos_m : 0 < h (p + (δ / (m + 2 : ℝ)) • vε) := by
          simpa using hδ_mem hball
        exact le_of_lt hpos_m
      · refine tendsto_const_nhds.congr fun m ↦ ?_
        have hm_ne : δ / (m + 2 : ℝ) ≠ 0 := by positivity
        rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hm_ne, one_smul]
    have hlim_v : Tendsto (fun n : ℕ ↦ closedLoopField f g k p + ((1 : ℝ) / (n + 1 : ℝ)) • w)
        atTop (𝓝 (closedLoopField f g k p)) := by
      have hadd := (tendsto_const_nhds (x := closedLoopField f g k p)).add
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const w)
      simpa only [zero_smul, add_zero] using hadd
    exact (ODE.isClosed_tangentConeAt (Dynamics.safeSet h) p).mem_of_tendsto hlim_v
      (Eventually.of_forall hlim_seq)

private lemma mem_tangentConeAt_inter_closedBall
    {S : Set E} {z p v : E} {r : ℝ} (hp : p ∈ Metric.ball z r)
    (hv : v ∈ tangentConeAt ℝ≥0 S p) :
    v ∈ tangentConeAt ℝ≥0 (S ∩ Metric.closedBall z r) p := by
  obtain ⟨hseq, yseq, hh_pos, hh0, hyS, hlim⟩ := ODE.mem_tangentConeAt_nnreal_iff_seq.mp hv
  have hy_lim : Tendsto yseq atTop (𝓝 p) := by
    have hdiff : Tendsto (fun k ↦ hseq k • ((hseq k)⁻¹ • (yseq k - p))) atTop (𝓝 0) := by
      simpa only [zero_smul] using hh0.smul hlim
    have hy0 : Tendsto (fun k ↦ yseq k - p) atTop (𝓝 0) := hdiff.congr fun k ↦ by
      rw [smul_smul, mul_inv_cancel₀ (hh_pos k).ne', one_smul]
    simpa only [sub_add_cancel, zero_add] using hy0.add_const p
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hy_lim.eventually (isOpen_ball.mem_nhds hp))
  refine ODE.mem_tangentConeAt_nnreal_iff_seq.mpr
    ⟨fun k ↦ hseq (k + N), fun k ↦ yseq (k + N), fun k ↦ hh_pos (k + N),
      hh0.comp (tendsto_add_atTop_nat N),
      fun k ↦ ⟨hyS (k + N), ball_subset_closedBall (hN (k + N) (Nat.le_add_left N k))⟩,
      hlim.comp (tendsto_add_atTop_nat N)⟩

/-- Local Nagumo viability for a locally Lipschitz closed-loop field of a CBF (Theorem 1). -/
theorem isSafeOn_of_cbf_locallyLipschitz [ProperSpace E]
    {f : E → E} {g : E → U →L[ℝ] E} {h : E → ℝ} {α : ℝ → ℝ} {E_dom : Set E} {k : E → U}
    (hcbf : IsControlBarrierFunctionWith f g h α E_dom)
    (hh : ContDiffOn ℝ 1 h E_dom)
    (hv : LocallyLipschitzOn E_dom (closedLoopField f g k))
    (hsafe : ∀ x ∈ Dynamics.safeSet h, -α (h x) ≤ dotH f g h x (k x)) :
    IsSafeOn (closedLoopField f g k) E_dom (Dynamics.safeSet h) := by
  classical
  rcases hcbf with ⟨hE_open, hSE, hI, hcond⟩
  have hcbf' : IsControlBarrierFunctionWith f g h α E_dom := ⟨hE_open, hSE, hI, hcond⟩
  set v : E → E := closedLoopField f g k
  set S : Set E := Dynamics.safeSet h
  intro x₀ hx₀ T _ x hx
  by_contra hnot
  push Not at hnot
  obtain ⟨t₁, ht₁, hxt₁⟩ := hnot
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁.1 fun h0 ↦ by
    rw [← h0, hx.apply_zero] at hxt₁
    exact hxt₁ hx₀
  let A : Set ℝ := {s ∈ Icc 0 t₁ | ∀ τ ∈ Icc 0 s, x τ ∈ S}
  have h0A : (0 : ℝ) ∈ A := ⟨⟨le_rfl, ht₁_pos.le⟩, fun τ hτ ↦ by
    rw [le_antisymm hτ.2 hτ.1, hx.apply_zero]; exact hx₀⟩
  have hAbdd : BddAbove A := ⟨t₁, fun _ hs ↦ hs.1.2⟩
  set t₀ : ℝ := sSup A
  have ht₀_Icc : t₀ ∈ Icc 0 t₁ := ⟨le_csSup hAbdd h0A, csSup_le ⟨0, h0A⟩ fun _ hs ↦ hs.1.2⟩
  have hbelow : ∀ τ ∈ Ico 0 t₀, x τ ∈ S := fun τ hτ ↦ by
    obtain ⟨s, hsA, hτs⟩ := exists_lt_of_lt_csSup ⟨0, h0A⟩ hτ.2
    exact hsA.2 τ ⟨hτ.1, hτs.le⟩
  have hxt₀_S : x t₀ ∈ S := by
    rcases eq_or_lt_of_le ht₀_Icc.1 with ht₀0 | ht₀_pos
    · rw [← ht₀0, hx.apply_zero]; exact hx₀
    · have ht₀_T : t₀ ∈ Icc 0 T := ⟨ht₀_Icc.1, ht₀_Icc.2.trans ht₁.2⟩
      have hx_cont : ContinuousWithinAt (fun τ ↦ h (x τ)) (Ico 0 t₀) t₀ :=
        ((hh.continuousOn _ (hx.mem_domain ht₀_T)).continuousAt
          (hE_open.mem_nhds (hx.mem_domain ht₀_T))).continuousWithinAt.comp
          ((hx.continuousOn t₀ ht₀_T).mono fun _ hs ↦ ⟨hs.1, hs.2.le.trans ht₀_T.2⟩)
          (fun _ hs ↦ hx.mem_domain ⟨hs.1, hs.2.le.trans ht₀_T.2⟩)
      have hne : (𝓝[Ico 0 t₀] t₀).NeBot := by
        rw [nhdsWithin_Ico_eq_nhdsLT ht₀_pos]; infer_instance
      exact ge_of_tendsto hx_cont (eventually_nhdsWithin_of_forall fun τ hτ ↦ hbelow τ hτ)
  have ht₀A : t₀ ∈ A := ⟨ht₀_Icc, fun τ hτ ↦ by
    rcases eq_or_lt_of_le hτ.2 with rfl | hlt
    · exact hxt₀_S
    · exact hbelow τ ⟨hτ.1, hlt⟩⟩
  have ht₀_lt : t₀ < t₁ := lt_of_le_of_ne ht₀_Icc.2 fun heq ↦ hxt₁ (heq ▸ hxt₀_S)
  set z : E := x t₀
  have hzE : z ∈ E_dom := hx.mem_domain ⟨ht₀_Icc.1, ht₀_Icc.2.trans ht₁.2⟩
  obtain ⟨L, sL, hsL, hlip⟩ := hv hzE
  rw [hE_open.nhdsWithin_eq hzE] at hsL
  obtain ⟨r, hr, hr_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hsL (hE_open.mem_nhds hzE))
  have hr2_pos : 0 < r / 2 := half_pos hr
  have hx_cont_t₀ : ContinuousWithinAt x (Icc 0 T) t₀ :=
    hx.continuousOn t₀ ⟨ht₀_Icc.1, ht₀_Icc.2.trans ht₁.2⟩
  obtain ⟨δ₀, hδ₀, hδ₀_ball⟩ := Metric.mem_nhdsWithin_iff.mp
    (hx_cont_t₀ (ball_mem_nhds z (half_pos hr2_pos)))
  set δ : ℝ := min (δ₀ / 2) ((t₁ - t₀) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) (half_pos (sub_pos.mpr ht₀_lt))
  have ht₀δ_le : t₀ + δ ≤ t₁ := by linarith [min_le_right (δ₀ / 2) ((t₁ - t₀) / 2)]
  set S_loc : Set E := S ∩ closedBall z (r / 2)
  have hS_loc_closed : IsClosed S_loc := by
    have heq : S_loc = closedBall z (r / 2) ∩ h ⁻¹' Ici 0 := by ext y; simp [S_loc, S, and_comm]
    rw [heq]
    exact (hh.continuousOn.mono ((closedBall_subset_closedBall (by linarith : r / 2 ≤ r)).trans
      (hr_sub.trans inter_subset_right))).preimage_isClosed_of_isClosed
      isClosed_closedBall isClosed_Ici
  have hz_S_loc : z ∈ S_loc := ⟨hxt₀_S, mem_closedBall_self hr2_pos.le⟩
  have hS_loc_ne : S_loc.Nonempty := ⟨z, hz_S_loc⟩
  set φ : ℝ → ℝ := fun s ↦ infDist (x (t₀ + s)) S_loc
  set g_fn : ℝ → ℝ := fun s ↦ Real.exp (-(L : ℝ) * s) * φ s
  have hmaps_Icc : MapsTo (fun s ↦ t₀ + s) (Icc 0 δ) (Icc 0 T) := fun s hs ↦
    ⟨by linarith [ht₀_Icc.1, hs.1], by linarith [hs.2, ht₀δ_le, ht₁.2]⟩
  have hx_shift_cont : ContinuousOn (fun s ↦ x (t₀ + s)) (Icc 0 δ) :=
    hx.continuousOn.comp (continuous_const.add continuous_id).continuousOn hmaps_Icc
  have hg_cont : ContinuousOn g_fn (Icc 0 δ) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((Metric.continuous_infDist_pt S_loc).comp_continuousOn hx_shift_cont)
  have hlip_half : LipschitzOnWith L v (closedBall z (r / 2)) :=
    hlip.mono ((closedBall_subset_closedBall (by linarith : r / 2 ≤ r)).trans
      (hr_sub.trans inter_subset_left))
  have hdini : ∀ s ∈ Ico 0 δ, ∀ ε > 0, ∀ δ' > 0,
      ∃ hstep ∈ Ioo 0 δ', g_fn (s + hstep) ≤ g_fn s + ε * hstep := by
    intro s hs ε hε δ' hδ'
    set w : E := x (t₀ + s)
    have hw_Icc : t₀ + s ∈ Icc 0 T := hmaps_Icc ⟨hs.1, hs.2.le⟩
    have hw_Ico : t₀ + s ∈ Ico 0 T :=
      ⟨hw_Icc.1, lt_of_lt_of_le (by linarith [hs.2, ht₀δ_le]) ht₁.2⟩
    have hw_dist : dist w z < r / 4 := by
      have hs_ball : t₀ + s ∈ ball t₀ δ₀ ∩ Icc 0 T := by
        refine ⟨?_, hw_Icc⟩
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hs.1]
        exact hs.2.trans_le ((min_le_left _ _).trans (half_lt_self hδ₀).le)
      have hw_mem : dist w z < r / 2 / 2 := mem_ball.mp (hδ₀_ball hs_ball)
      linarith
    have hw_ball : w ∈ closedBall z (r / 2) := mem_closedBall.mpr (by linarith)
    obtain ⟨p, hpS, hp_dist⟩ := hS_loc_closed.exists_infDist_eq_dist hS_loc_ne w
    have hpw_le : dist p w ≤ dist z w := by
      rw [dist_comm p w, ← hp_dist, dist_comm z w]
      exact infDist_le_dist_of_mem hz_S_loc
    have hp_ball : p ∈ ball z (r / 2) := by
      rw [mem_ball]
      linarith [dist_triangle p w z, dist_comm z w]
    have htan_p : v p ∈ tangentConeAt ℝ≥0 S_loc p :=
      mem_tangentConeAt_inter_closedBall hp_ball
        (mem_tangentConeAt_safeSet_of_cbf hcbf' hh hsafe hpS.1)
    obtain ⟨hseq, qseq, hh_pos, hh0, hqS, hq_lim⟩ :=
      ODE.mem_tangentConeAt_nnreal_iff_seq.mp htan_p
    have hderiv_w : HasDerivWithinAt (fun τ ↦ x (t₀ + τ)) (v w) (Ici s) s := by
      have hmaps_s : MapsTo (fun τ ↦ t₀ + τ) (Ici s) (Ici (t₀ + s)) := fun τ hτ ↦ by
        rw [mem_Ici] at hτ ⊢
        linarith
      have hid := ((hasDerivAt_id' s).const_add t₀).hasDerivWithinAt (s := Ici s)
      simpa only [one_smul, Function.comp_def] using
        (hx.hasDerivWithinAt_Ici hw_Ico).scomp s hid hmaps_s
    have hw_slope : Tendsto (fun m ↦ (hseq m)⁻¹ • (x (t₀ + (s + hseq m)) - w))
        atTop (𝓝 (v w)) := by
      have hsl := hasDerivWithinAt_iff_tendsto_slope.mp hderiv_w
      have hset : Ici s \ {s} = Ioi s := by ext τ; simp [lt_iff_le_and_ne]
      rw [hset] at hsl
      have hseq_tend : Tendsto (fun m ↦ s + hseq m) atTop (𝓝[>] s) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨by simpa only [add_zero] using tendsto_const_nhds.add hh0,
            Eventually.of_forall fun m ↦ by simp [hh_pos m]⟩
      refine (hsl.comp hseq_tend).congr fun m ↦ ?_
      simp only [Function.comp_def, slope_def_module, add_sub_cancel_left, w]
    set err : ℕ → ℝ := fun m ↦
      ‖(hseq m)⁻¹ • (x (t₀ + (s + hseq m)) - w) - v w‖ + ‖(hseq m)⁻¹ • (qseq m - p) - v p‖
    have herr0 : Tendsto err atTop (𝓝 0) := by
      simpa only [add_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hw_slope).add
        (tendsto_iff_norm_sub_tendsto_zero.mp hq_lim)
    obtain ⟨m, hm_lt, herr_lt⟩ :=
      ((hh0.eventually (gt_mem_nhds hδ')).and (herr0.eventually (gt_mem_nhds hε))).exists
    refine ⟨hseq m, ⟨hh_pos m, hm_lt⟩, ?_⟩
    have hhm : 0 < hseq m := hh_pos m
    have hsplit : x (t₀ + (s + hseq m)) - qseq m =
        (w - p) + hseq m • (v w - v p) +
          hseq m • (((hseq m)⁻¹ • (x (t₀ + (s + hseq m)) - w) - v w) -
            ((hseq m)⁻¹ • (qseq m - p) - v p)) := by
      simp only [smul_sub, smul_smul, mul_inv_cancel₀ hhm.ne', one_smul]; abel
    have hφ_le : φ (s + hseq m) ≤ (1 + (L : ℝ) * hseq m) * φ s + hseq m * err m := by
      have h1 : φ (s + hseq m) ≤ ‖x (t₀ + (s + hseq m)) - qseq m‖ := by
        simpa only [dist_eq_norm, φ] using Metric.infDist_le_dist_of_mem (hqS m)
      have htri2 : ‖hseq m • (((hseq m)⁻¹ • (x (t₀ + (s + hseq m)) - w) - v w) -
          ((hseq m)⁻¹ • (qseq m - p) - v p))‖ ≤ hseq m * err m := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hhm]
        exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) hhm.le
      have htri1 := (norm_add_le _ _).trans
        (add_le_add (norm_add_le (w - p) (hseq m • (v w - v p))) htri2)
      rw [← hsplit, norm_smul, Real.norm_eq_abs, abs_of_pos hhm] at htri1
      have hnorm_p : ‖w - p‖ = φ s := by rw [← dist_eq_norm, ← hp_dist]
      have hlip_wp : ‖v w - v p‖ ≤ (L : ℝ) * φ s := by
        have hdist_wp : ‖v w - v p‖ ≤ (L : ℝ) * dist w p := by
          simpa only [dist_eq_norm] using hlip_half.dist_le_mul w hw_ball p hpS.2
        rw [← hp_dist] at hdist_wp
        exact hdist_wp
      have hmul_lip := mul_le_mul_of_nonneg_left hlip_wp hhm.le
      linarith
    have hexp_fac : Real.exp (-(L : ℝ) * hseq m) * (1 + (L : ℝ) * hseq m) ≤ 1 := by
      calc Real.exp (-(L : ℝ) * hseq m) * (1 + (L : ℝ) * hseq m)
          ≤ Real.exp (-(L : ℝ) * hseq m) * Real.exp ((L : ℝ) * hseq m) :=
            mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ((L : ℝ) * hseq m)])
              (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    have hterm1 : Real.exp (-(L : ℝ) * (s + hseq m)) * ((1 + (L : ℝ) * hseq m) * φ s) ≤
        g_fn s := by
      have hsplit_exp : Real.exp (-(L : ℝ) * (s + hseq m)) =
          Real.exp (-(L : ℝ) * s) * Real.exp (-(L : ℝ) * hseq m) := by
        rw [← Real.exp_add]; ring_nf
      calc Real.exp (-(L : ℝ) * (s + hseq m)) * ((1 + (L : ℝ) * hseq m) * φ s)
          = (Real.exp (-(L : ℝ) * hseq m) * (1 + (L : ℝ) * hseq m)) * g_fn s := by
            rw [hsplit_exp]; dsimp only [g_fn]; ring
        _ ≤ 1 * g_fn s := mul_le_mul_of_nonneg_right hexp_fac
            (mul_nonneg (Real.exp_pos _).le Metric.infDist_nonneg)
        _ = g_fn s := one_mul _
    have hterm2 : Real.exp (-(L : ℝ) * (s + hseq m)) * (hseq m * err m) ≤ ε * hseq m := by
      have hexp1 : Real.exp (-(L : ℝ) * (s + hseq m)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [L.coe_nonneg, hs.1, hhm])
      calc Real.exp (-(L : ℝ) * (s + hseq m)) * (hseq m * err m)
          ≤ 1 * (hseq m * err m) := mul_le_mul_of_nonneg_right hexp1
            (mul_nonneg hhm.le (add_nonneg (norm_nonneg _) (norm_nonneg _)))
        _ ≤ hseq m * ε := by rw [one_mul]; exact mul_le_mul_of_nonneg_left herr_lt.le hhm.le
        _ = ε * hseq m := mul_comm _ _
    have hmul_φ := mul_le_mul_of_nonneg_left hφ_le (Real.exp_pos (-(L : ℝ) * (s + hseq m))).le
    dsimp only [g_fn] at hterm1 ⊢
    linarith [mul_add (Real.exp (-(L : ℝ) * (s + hseq m))) ((1 + (L : ℝ) * hseq m) * φ s)
      (hseq m * err m)]
  have hg0 : g_fn 0 = 0 := by
    simp only [g_fn, φ, mul_zero, Real.exp_zero, add_zero]
    rw [Metric.infDist_zero_of_mem hz_S_loc, mul_zero]
  have hstay_S : ∀ s ∈ Icc 0 δ, x (t₀ + s) ∈ S := fun s hs ↦ by
    have hφ0 : φ s = 0 := le_antisymm
      (nonpos_of_mul_nonpos_right (hg0 ▸ ODE.le_of_lower_dini_nonpos hg_cont hdini s hs)
        (Real.exp_pos _))
      Metric.infDist_nonneg
    exact ((hS_loc_closed.mem_iff_infDist_zero hS_loc_ne).mpr hφ0).1
  have ht₀δ_A : t₀ + δ ∈ A := by
    refine ⟨⟨by linarith [ht₀_Icc.1, hδ_pos], ht₀δ_le⟩, fun τ hτ ↦ ?_⟩
    rcases le_or_gt τ t₀ with hle | hgt
    · exact ht₀A.2 τ ⟨hτ.1, hle⟩
    · simpa only [add_sub_cancel] using hstay_S (τ - t₀) ⟨sub_nonneg.mpr hgt.le, by linarith [hτ.2]⟩
  linarith [le_csSup hAbdd ht₀δ_A]

/-- **Theorem 1**: if `h` is a CBF for `(f, g)` witnessed by `(α, E_dom)`, `h` is
`C^1` on `E_dom`, `f, g, k` are locally Lipschitz on `E_dom`, and `k` satisfies the safety
condition `dotH f g h x (k x) ≥ -α(h(x))` on `Dynamics.safeSet h`, then the closed-loop system
is safe w.r.t. `Dynamics.safeSet h` along all forward solutions in `E_dom`. -/
theorem isSafeOn_of_cbf [ProperSpace E]
    {f : E → E} {g : E → U →L[ℝ] E} {h : E → ℝ} {α : ℝ → ℝ} {E_dom : Set E} {k : E → U}
    (hcbf : IsControlBarrierFunctionWith f g h α E_dom)
    (hh : ContDiffOn ℝ 1 h E_dom)
    (hf : LocallyLipschitzOn E_dom f)
    (hg : LocallyLipschitzOn E_dom g)
    (hk : LocallyLipschitzOn E_dom k)
    (hsafe : ∀ x ∈ Dynamics.safeSet h, -α (h x) ≤ dotH f g h x (k x)) :
    IsSafeOn (closedLoopField f g k) E_dom (Dynamics.safeSet h) :=
  isSafeOn_of_cbf_locallyLipschitz hcbf hh
    (locallyLipschitzOn_closedLoopField hcbf.1 hf hg hk) hsafe

/-- Maximal-interval existence, uniqueness, and safety w.r.t. `Dynamics.safeSet h` for
Theorem 1. -/
theorem cbf_maximal_safe_trajectory [ProperSpace E]
    {f : E → E} {g : E → U →L[ℝ] E} {h : E → ℝ} {α : ℝ → ℝ} {E_dom : Set E} {k : E → U}
    (hcbf : IsControlBarrierFunctionWith f g h α E_dom)
    (hh : ContDiffOn ℝ 1 h E_dom)
    (hf : LocallyLipschitzOn E_dom f)
    (hg : LocallyLipschitzOn E_dom g)
    (hk : LocallyLipschitzOn E_dom k)
    (hsafe : ∀ x ∈ Dynamics.safeSet h, -α (h x) ≤ dotH f g h x (k x))
    {x₀ : E} (hx₀ : x₀ ∈ Dynamics.safeSet h) :
    (∃ x : ℝ → E,
      ODE.IsGlobalForwardODESol (closedLoopField f g k) E_dom x₀ x ∧
      (∀ t ≥ 0, x t ∈ Dynamics.safeSet h) ∧
      ∀ y : ℝ → E, ODE.IsGlobalForwardODESol (closedLoopField f g k) E_dom x₀ y →
        EqOn y x (Ici 0)) ∨
    (∃ T_max > (0 : ℝ), ∃ x : ℝ → E,
      ODE.IsForwardODESolIco (closedLoopField f g k) E_dom x₀ T_max x ∧
      (∀ t ∈ Ico 0 T_max, x t ∈ Dynamics.safeSet h) ∧
      ∀ y : ℝ → E, ODE.IsForwardODESolIco (closedLoopField f g k) E_dom x₀ T_max y →
        EqOn y x (Ico 0 T_max)) := by
  have hv := locallyLipschitzOn_closedLoopField hcbf.1 hf hg hk
  have hs := isSafeOn_of_cbf_locallyLipschitz hcbf hh hv hsafe
  rcases ODE.exists_globalForwardODESol_or_compact_exit hcbf.1 hv (hcbf.2.1 hx₀) with
    ⟨x, hx, huniq⟩ | ⟨T_max, hT, x, _, hx, huniq, _⟩
  · exact Or.inl ⟨x, hx, fun t ht ↦ hs.isForwardInvariantOn x₀ hx₀ x hx t ht, huniq⟩
  · exact Or.inr ⟨T_max, hT, x, hx, fun t ht ↦ hs.mem_of_isForwardODESolIco hx₀ hx ht, huniq⟩

/-- Global `[0, ∞)` existence, uniqueness, and safety when `Dynamics.safeSet h` is compact
(Theorem 1). -/
theorem cbf_global_safe_trajectory_of_compact [ProperSpace E]
    {f : E → E} {g : E → U →L[ℝ] E} {h : E → ℝ} {α : ℝ → ℝ} {E_dom : Set E} {k : E → U}
    (hcbf : IsControlBarrierFunctionWith f g h α E_dom)
    (hh : ContDiffOn ℝ 1 h E_dom)
    (hf : LocallyLipschitzOn E_dom f)
    (hg : LocallyLipschitzOn E_dom g)
    (hk : LocallyLipschitzOn E_dom k)
    (hsafe : ∀ x ∈ Dynamics.safeSet h, -α (h x) ≤ dotH f g h x (k x))
    (hK : IsCompact (Dynamics.safeSet h))
    {x₀ : E} (hx₀ : x₀ ∈ Dynamics.safeSet h) :
    ∃ x : ℝ → E,
      ODE.IsGlobalForwardODESol (closedLoopField f g k) E_dom x₀ x ∧
      (∀ t ∈ Ici 0, x t ∈ Dynamics.safeSet h) ∧
      ∀ y : ℝ → E, ODE.IsGlobalForwardODESol (closedLoopField f g k) E_dom x₀ y →
        EqOn y x (Ici 0) := by
  have hv := locallyLipschitzOn_closedLoopField hcbf.1 hf hg hk
  have hs := isSafeOn_of_cbf_locallyLipschitz hcbf hh hv hsafe
  exact ODE.existsUnique_globalForwardODESol_of_compact_trap hcbf.1 hv hK hcbf.2.1 hx₀
    (fun T hT x hx t ht ↦ hs x₀ hx₀ T hT x hx t ht)

/-- **Lemma 1 on restricted state-space domain `X_dom`**:
`IsControlBarrierFunctionWithOn f g h α X_dom E_dom` iff `L_g h(x) = 0 → L_f h(x) > -α(h(x))`
for all `x ∈ E_dom`. -/
theorem cbf_lemma_with_on {f : E → E} {g : E → U →L[ℝ] E} {h : E → ℝ} {α : ℝ → ℝ}
    {X_dom E_dom : Set E} :
    IsControlBarrierFunctionWithOn f g h α X_dom E_dom ↔
      IsOpen X_dom ∧ IsOpen E_dom ∧ X_dom ∩ Dynamics.safeSet h ⊆ E_dom ∧
        (∃ b a : EReal, 0 < b ∧ 0 < a ∧
          IsExtendedClassKOn α (extendedClassKInterval b a) ∧
          ∀ x ∈ E_dom, h x ∈ extendedClassKInterval b a) ∧
        ∀ x ∈ E_dom, (fderiv ℝ h x).comp (g x) = 0 → -α (h x) < Dynamics.lieDeriv f h x := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
  rw [lt_iSup_dotH_iff_exists]
  constructor
  · rintro ⟨u, hu⟩ hcomp
    simpa only [dotH_def, hcomp, zero_apply, add_zero] using hu
  · intro h0
    by_cases hcomp : (fderiv ℝ h x).comp (g x) = 0
    · exact ⟨0, by simpa only [dotH_def, hcomp, zero_apply, add_zero] using h0 hcomp⟩
    · obtain ⟨w, hw⟩ : ∃ w : U, (fderiv ℝ h x).comp (g x) w ≠ 0 := by
        by_contra hnone
        push Not at hnone
        exact hcomp (ContinuousLinearMap.ext fun y ↦ hnone y)
      refine ⟨((-α (h x) + 1 - Dynamics.lieDeriv f h x) /
        ((fderiv ℝ h x).comp (g x) w)) • w, ?_⟩
      rw [dotH_def, map_smul, smul_eq_mul, div_mul_cancel₀ _ hw]
      linarith

private lemma mem_tangentConeAt_safeSet_of_cbf_on
    {f : E → E} {g : E → U →L[ℝ] E} {h : E → ℝ} {α : ℝ → ℝ} {X_dom E_dom : Set E} {k : E → U}
    (hcbf : IsControlBarrierFunctionWithOn f g h α X_dom E_dom)
    (hh : ContDiffOn ℝ 1 h E_dom)
    (hsafe : ∀ x ∈ X_dom ∩ Dynamics.safeSet h, -α (h x) ≤ dotH f g h x (k x))
    {p : E} (hp : p ∈ X_dom ∩ Dynamics.safeSet h) :
    closedLoopField f g k p ∈ tangentConeAt ℝ≥0 (Dynamics.safeSet h) p := by
  rcases hcbf with ⟨_, hE_open, hXSE, ⟨_, _, _, _, hα, _⟩, hcond⟩
  have hpE : p ∈ E_dom := hXSE hp
  have hp_diff : DifferentiableAt ℝ h p :=
    (hh.contDiffAt (hE_open.mem_nhds hpE)).differentiableAt one_ne_zero
  rcases lt_or_eq_of_le ((Dynamics.mem_safeSet_iff h p).mp hp.2) with hpos | heq
  · have hopen_pos : {y ∈ E_dom | 0 < h y} ⊆ Dynamics.safeSet h := fun _ hy ↦ hy.2.le
    have hmem_int : p ∈ interior (Dynamics.safeSet h) := by
      rw [mem_interior_iff_mem_nhds]
      exact Filter.mem_of_superset
        (inter_mem (hE_open.mem_nhds hpE)
          (hp_diff.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hpos)))
        hopen_pos
    rw [ODE.tangentConeAt_eq_univ_of_mem_interior hmem_int]
    trivial
  · have hpos_deriv : ∃ u : U, 0 < dotH f g h p u := by
      obtain ⟨u, hu⟩ := lt_iSup_dotH_iff_exists.mp (hcond p hpE)
      rw [← heq, hα.map_zero, neg_zero] at hu
      exact ⟨u, hu⟩
    have hfderiv_ne : fderiv ℝ h p ≠ 0 := by
      intro h0
      obtain ⟨u, hu⟩ := hpos_deriv
      simp [dotH_def, Dynamics.lieDeriv_def, h0] at hu
    obtain ⟨w, hw⟩ : ∃ w : E, 0 < fderiv ℝ h p w := by
      by_contra hnone
      push Not at hnone
      exact hfderiv_ne (ContinuousLinearMap.ext fun y ↦
        le_antisymm (hnone y) (by simpa using neg_le_neg (hnone (-y))))
    have hv_nonneg : 0 ≤ fderiv ℝ h p (closedLoopField f g k p) := by
      have hsf := hsafe p hp
      rw [← heq, hα.map_zero, neg_zero] at hsf
      simpa only [dotH_def, Dynamics.lieDeriv_def, ContinuousLinearMap.comp_apply,
        ← map_add, closedLoopField_apply] using hsf
    have hlim_seq : ∀ n : ℕ,
        closedLoopField f g k p + ((1 : ℝ) / (n + 1 : ℝ)) • w ∈
          tangentConeAt ℝ≥0 (Dynamics.safeSet h) p := by
      intro n
      set ε : ℝ := (1 : ℝ) / (n + 1 : ℝ)
      have hε : 0 < ε := by positivity
      set vε : E := closedLoopField f g k p + ε • w
      have hd_pos : 0 < fderiv ℝ h p vε := by
        rw [map_add, map_smul, smul_eq_mul]
        nlinarith
      have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (h (p + t • vε) - h p))
          (𝓝[>] 0) (𝓝 (fderiv ℝ h p vε)) := by
        have hline : HasDerivAt (fun t : ℝ ↦ p + t • vε) vε 0 := by
          simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const vε).const_add p
        have hcomp : HasDerivAt (fun t : ℝ ↦ h (p + t • vε)) (fderiv ℝ h p vε) 0 := by
          have h0 : HasFDerivAt h (fderiv ℝ h p) (p + (0 : ℝ) • vε) := by
            simpa only [zero_smul, add_zero] using hp_diff.hasFDerivAt
          simpa only [Function.comp_def] using h0.comp_hasDerivAt 0 hline
        have htend := (hasDerivAt_iff_tendsto_slope_zero.mp hcomp).mono_left
          (nhdsWithin_mono 0 fun t (ht : t ∈ Set.Ioi 0) ↦ ne_of_gt ht)
        simpa only [zero_add, zero_smul, add_zero, smul_eq_mul] using htend
      have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < h (p + t • vε) := by
        filter_upwards [self_mem_nhdsWithin, hslope (Ioi_mem_nhds hd_pos)] with t ht hgt
        have htpos : 0 < t := ht
        have hprod : 0 < t * (t⁻¹ * (h (p + t • vε) - h p)) := mul_pos htpos hgt
        rw [← mul_assoc, mul_inv_cancel₀ htpos.ne', one_mul, ← heq, sub_zero] at hprod
        exact hprod
      obtain ⟨δ, hδ, hδ_mem⟩ := Metric.mem_nhdsWithin_iff.mp hev
      refine ODE.mem_tangentConeAt_nnreal_iff_seq.mpr
        ⟨fun m ↦ δ / (m + 2 : ℝ), fun m ↦ p + (δ / (m + 2 : ℝ)) • vε,
          fun _ ↦ by positivity, ?_, fun m ↦ ?_, ?_⟩
      · have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m + 2 : ℝ)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
            fun m ↦ by simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]; ring
        simpa only [mul_zero, mul_one_div] using h1.const_mul δ
      · have hm_pos : 0 < δ / (m + 2 : ℝ) := by positivity
        have hm_lt : δ / (m + 2 : ℝ) < δ :=
          div_lt_self hδ (by linarith [Nat.cast_nonneg (α := ℝ) m])
        have hball : δ / (m + 2 : ℝ) ∈ Metric.ball 0 δ ∩ Set.Ioi 0 :=
          ⟨by rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hm_pos.le]; exact hm_lt,
            hm_pos⟩
        have hpos_m : 0 < h (p + (δ / (m + 2 : ℝ)) • vε) := by
          simpa using hδ_mem hball
        exact le_of_lt hpos_m
      · refine tendsto_const_nhds.congr fun m ↦ ?_
        have hm_ne : δ / (m + 2 : ℝ) ≠ 0 := by positivity
        rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hm_ne, one_smul]
    have hlim_v : Tendsto (fun n : ℕ ↦ closedLoopField f g k p + ((1 : ℝ) / (n + 1 : ℝ)) • w)
        atTop (𝓝 (closedLoopField f g k p)) := by
      have hadd := (tendsto_const_nhds (x := closedLoopField f g k p)).add
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const w)
      simpa only [zero_smul, add_zero] using hadd
    exact (ODE.isClosed_tangentConeAt (Dynamics.safeSet h) p).mem_of_tendsto hlim_v
      (Eventually.of_forall hlim_seq)

/-- Local Nagumo viability on `X_dom ∩ Dynamics.safeSet h` along closed-loop trajectories in
`E_dom ∩ X_dom` (Theorem 1). -/
theorem isSafeOn_of_cbf_locallyLipschitz_on [ProperSpace E]
    {f : E → E} {g : E → U →L[ℝ] E} {h : E → ℝ} {α : ℝ → ℝ} {X_dom E_dom : Set E} {k : E → U}
    (hcbf : IsControlBarrierFunctionWithOn f g h α X_dom E_dom)
    (hh : ContDiffOn ℝ 1 h E_dom)
    (hv : LocallyLipschitzOn E_dom (closedLoopField f g k))
    (hsafe : ∀ x ∈ X_dom ∩ Dynamics.safeSet h, -α (h x) ≤ dotH f g h x (k x)) :
    IsSafeOn (closedLoopField f g k) (E_dom ∩ X_dom) (X_dom ∩ Dynamics.safeSet h) := by
  classical
  rcases hcbf with ⟨hX_open, hE_open, hXSE, hI, hcond⟩
  have hcbf' : IsControlBarrierFunctionWithOn f g h α X_dom E_dom :=
    ⟨hX_open, hE_open, hXSE, hI, hcond⟩
  set v : E → E := closedLoopField f g k
  set S : Set E := Dynamics.safeSet h
  intro x₀ hx₀ T _ x hx
  suffices hS : ∀ t ∈ Icc 0 T, x t ∈ S from
    fun t ht ↦ ⟨(hx.mem_domain ht).2, hS t ht⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨t₁, ht₁, hxt₁⟩ := hnot
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁.1 fun h0 ↦ by
    rw [← h0, hx.apply_zero] at hxt₁
    exact hxt₁ hx₀.2
  let A : Set ℝ := {s ∈ Icc 0 t₁ | ∀ τ ∈ Icc 0 s, x τ ∈ S}
  have h0A : (0 : ℝ) ∈ A := ⟨⟨le_rfl, ht₁_pos.le⟩, fun τ hτ ↦ by
    rw [le_antisymm hτ.2 hτ.1, hx.apply_zero]; exact hx₀.2⟩
  have hAbdd : BddAbove A := ⟨t₁, fun _ hs ↦ hs.1.2⟩
  set t₀ : ℝ := sSup A
  have ht₀_Icc : t₀ ∈ Icc 0 t₁ := ⟨le_csSup hAbdd h0A, csSup_le ⟨0, h0A⟩ fun _ hs ↦ hs.1.2⟩
  have hbelow : ∀ τ ∈ Ico 0 t₀, x τ ∈ S := fun τ hτ ↦ by
    obtain ⟨s, hsA, hτs⟩ := exists_lt_of_lt_csSup ⟨0, h0A⟩ hτ.2
    exact hsA.2 τ ⟨hτ.1, hτs.le⟩
  have hxt₀_S : x t₀ ∈ S := by
    rcases eq_or_lt_of_le ht₀_Icc.1 with ht₀0 | ht₀_pos
    · rw [← ht₀0, hx.apply_zero]; exact hx₀.2
    · have ht₀_T : t₀ ∈ Icc 0 T := ⟨ht₀_Icc.1, ht₀_Icc.2.trans ht₁.2⟩
      have hx_cont : ContinuousWithinAt (fun τ ↦ h (x τ)) (Ico 0 t₀) t₀ :=
        ((hh.continuousOn _ (hx.mem_domain ht₀_T).1).continuousAt
          (hE_open.mem_nhds (hx.mem_domain ht₀_T).1)).continuousWithinAt.comp
          ((hx.continuousOn t₀ ht₀_T).mono fun _ hs ↦ ⟨hs.1, hs.2.le.trans ht₀_T.2⟩)
          (fun _ hs ↦ (hx.mem_domain ⟨hs.1, hs.2.le.trans ht₀_T.2⟩).1)
      have hne : (𝓝[Ico 0 t₀] t₀).NeBot := by
        rw [nhdsWithin_Ico_eq_nhdsLT ht₀_pos]; infer_instance
      exact ge_of_tendsto hx_cont (eventually_nhdsWithin_of_forall fun τ hτ ↦ hbelow τ hτ)
  have ht₀A : t₀ ∈ A := ⟨ht₀_Icc, fun τ hτ ↦ by
    rcases eq_or_lt_of_le hτ.2 with rfl | hlt
    · exact hxt₀_S
    · exact hbelow τ ⟨hτ.1, hlt⟩⟩
  have ht₀_lt : t₀ < t₁ := lt_of_le_of_ne ht₀_Icc.2 fun heq ↦ hxt₁ (heq ▸ hxt₀_S)
  set z : E := x t₀
  have hz_dom := hx.mem_domain ⟨ht₀_Icc.1, ht₀_Icc.2.trans ht₁.2⟩
  have hzE : z ∈ E_dom := hz_dom.1
  have hzX : z ∈ X_dom := hz_dom.2
  obtain ⟨L, sL, hsL, hlip⟩ := hv hzE
  rw [hE_open.nhdsWithin_eq hzE] at hsL
  obtain ⟨r, hr, hr_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hsL (inter_mem (hE_open.mem_nhds hzE) (hX_open.mem_nhds hzX)))
  have hr2_pos : 0 < r / 2 := half_pos hr
  have hx_cont_t₀ : ContinuousWithinAt x (Icc 0 T) t₀ :=
    hx.continuousOn t₀ ⟨ht₀_Icc.1, ht₀_Icc.2.trans ht₁.2⟩
  obtain ⟨δ₀, hδ₀, hδ₀_ball⟩ := Metric.mem_nhdsWithin_iff.mp
    (hx_cont_t₀ (ball_mem_nhds z (half_pos hr2_pos)))
  set δ : ℝ := min (δ₀ / 2) ((t₁ - t₀) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) (half_pos (sub_pos.mpr ht₀_lt))
  have ht₀δ_le : t₀ + δ ≤ t₁ := by linarith [min_le_right (δ₀ / 2) ((t₁ - t₀) / 2)]
  set S_loc : Set E := S ∩ closedBall z (r / 2)
  have hS_loc_closed : IsClosed S_loc := by
    have heq : S_loc = closedBall z (r / 2) ∩ h ⁻¹' Ici 0 := by ext y; simp [S_loc, S, and_comm]
    rw [heq]
    exact (hh.continuousOn.mono ((closedBall_subset_closedBall (by linarith : r / 2 ≤ r)).trans
      (hr_sub.trans (inter_subset_right.trans inter_subset_left)))).preimage_isClosed_of_isClosed
      isClosed_closedBall isClosed_Ici
  have hz_S_loc : z ∈ S_loc := ⟨hxt₀_S, mem_closedBall_self hr2_pos.le⟩
  have hS_loc_ne : S_loc.Nonempty := ⟨z, hz_S_loc⟩
  set φ : ℝ → ℝ := fun s ↦ infDist (x (t₀ + s)) S_loc
  set g_fn : ℝ → ℝ := fun s ↦ Real.exp (-(L : ℝ) * s) * φ s
  have hmaps_Icc : MapsTo (fun s ↦ t₀ + s) (Icc 0 δ) (Icc 0 T) := fun s hs ↦
    ⟨by linarith [ht₀_Icc.1, hs.1], by linarith [hs.2, ht₀δ_le, ht₁.2]⟩
  have hx_shift_cont : ContinuousOn (fun s ↦ x (t₀ + s)) (Icc 0 δ) :=
    hx.continuousOn.comp (continuous_const.add continuous_id).continuousOn hmaps_Icc
  have hg_cont : ContinuousOn g_fn (Icc 0 δ) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((Metric.continuous_infDist_pt S_loc).comp_continuousOn hx_shift_cont)
  have hlip_half : LipschitzOnWith L v (closedBall z (r / 2)) :=
    hlip.mono ((closedBall_subset_closedBall (by linarith : r / 2 ≤ r)).trans
      (hr_sub.trans inter_subset_left))
  have hdini : ∀ s ∈ Ico 0 δ, ∀ ε > 0, ∀ δ' > 0,
      ∃ hstep ∈ Ioo 0 δ', g_fn (s + hstep) ≤ g_fn s + ε * hstep := by
    intro s hs ε hε δ' hδ'
    set w : E := x (t₀ + s)
    have hw_Icc : t₀ + s ∈ Icc 0 T := hmaps_Icc ⟨hs.1, hs.2.le⟩
    have hw_Ico : t₀ + s ∈ Ico 0 T :=
      ⟨hw_Icc.1, lt_of_lt_of_le (by linarith [hs.2, ht₀δ_le]) ht₁.2⟩
    have hw_dist : dist w z < r / 4 := by
      have hs_ball : t₀ + s ∈ ball t₀ δ₀ ∩ Icc 0 T := by
        refine ⟨?_, hw_Icc⟩
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hs.1]
        exact hs.2.trans_le ((min_le_left _ _).trans (half_lt_self hδ₀).le)
      have hw_mem : dist w z < r / 2 / 2 := mem_ball.mp (hδ₀_ball hs_ball)
      linarith
    have hw_ball : w ∈ closedBall z (r / 2) := mem_closedBall.mpr (by linarith)
    obtain ⟨p, hpS, hp_dist⟩ := hS_loc_closed.exists_infDist_eq_dist hS_loc_ne w
    have hp_X : p ∈ X_dom :=
      (hr_sub (closedBall_subset_closedBall (by linarith : r / 2 ≤ r) hpS.2)).2.2
    have hpw_le : dist p w ≤ dist z w := by
      rw [dist_comm p w, ← hp_dist, dist_comm z w]
      exact infDist_le_dist_of_mem hz_S_loc
    have hp_ball : p ∈ ball z (r / 2) := by
      rw [mem_ball]
      linarith [dist_triangle p w z, dist_comm z w]
    have htan_p : v p ∈ tangentConeAt ℝ≥0 S_loc p :=
      mem_tangentConeAt_inter_closedBall hp_ball
        (mem_tangentConeAt_safeSet_of_cbf_on hcbf' hh hsafe ⟨hp_X, hpS.1⟩)
    obtain ⟨hseq, qseq, hh_pos, hh0, hqS, hq_lim⟩ :=
      ODE.mem_tangentConeAt_nnreal_iff_seq.mp htan_p
    have hderiv_w : HasDerivWithinAt (fun τ ↦ x (t₀ + τ)) (v w) (Ici s) s := by
      have hmaps_s : MapsTo (fun τ ↦ t₀ + τ) (Ici s) (Ici (t₀ + s)) := fun τ hτ ↦ by
        rw [mem_Ici] at hτ ⊢
        linarith
      have hid := ((hasDerivAt_id' s).const_add t₀).hasDerivWithinAt (s := Ici s)
      simpa only [one_smul, Function.comp_def] using
        (hx.hasDerivWithinAt_Ici hw_Ico).scomp s hid hmaps_s
    have hw_slope : Tendsto (fun m ↦ (hseq m)⁻¹ • (x (t₀ + (s + hseq m)) - w))
        atTop (𝓝 (v w)) := by
      have hsl := hasDerivWithinAt_iff_tendsto_slope.mp hderiv_w
      have hset : Ici s \ {s} = Ioi s := by ext τ; simp [lt_iff_le_and_ne]
      rw [hset] at hsl
      have hseq_tend : Tendsto (fun m ↦ s + hseq m) atTop (𝓝[>] s) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨by simpa only [add_zero] using tendsto_const_nhds.add hh0,
            Eventually.of_forall fun m ↦ by simp [hh_pos m]⟩
      refine (hsl.comp hseq_tend).congr fun m ↦ ?_
      simp only [Function.comp_def, slope_def_module, add_sub_cancel_left, w]
    set err : ℕ → ℝ := fun m ↦
      ‖(hseq m)⁻¹ • (x (t₀ + (s + hseq m)) - w) - v w‖ + ‖(hseq m)⁻¹ • (qseq m - p) - v p‖
    have herr0 : Tendsto err atTop (𝓝 0) := by
      simpa only [add_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hw_slope).add
        (tendsto_iff_norm_sub_tendsto_zero.mp hq_lim)
    obtain ⟨m, hm_lt, herr_lt⟩ :=
      ((hh0.eventually (gt_mem_nhds hδ')).and (herr0.eventually (gt_mem_nhds hε))).exists
    refine ⟨hseq m, ⟨hh_pos m, hm_lt⟩, ?_⟩
    have hhm : 0 < hseq m := hh_pos m
    have hsplit : x (t₀ + (s + hseq m)) - qseq m =
        (w - p) + hseq m • (v w - v p) +
          hseq m • (((hseq m)⁻¹ • (x (t₀ + (s + hseq m)) - w) - v w) -
            ((hseq m)⁻¹ • (qseq m - p) - v p)) := by
      simp only [smul_sub, smul_smul, mul_inv_cancel₀ hhm.ne', one_smul]; abel
    have hφ_le : φ (s + hseq m) ≤ (1 + (L : ℝ) * hseq m) * φ s + hseq m * err m := by
      have h1 : φ (s + hseq m) ≤ ‖x (t₀ + (s + hseq m)) - qseq m‖ := by
        simpa only [dist_eq_norm, φ] using Metric.infDist_le_dist_of_mem (hqS m)
      have htri2 : ‖hseq m • (((hseq m)⁻¹ • (x (t₀ + (s + hseq m)) - w) - v w) -
          ((hseq m)⁻¹ • (qseq m - p) - v p))‖ ≤ hseq m * err m := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hhm]
        exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) hhm.le
      have htri1 := (norm_add_le _ _).trans
        (add_le_add (norm_add_le (w - p) (hseq m • (v w - v p))) htri2)
      rw [← hsplit, norm_smul, Real.norm_eq_abs, abs_of_pos hhm] at htri1
      have hnorm_p : ‖w - p‖ = φ s := by rw [← dist_eq_norm, ← hp_dist]
      have hlip_wp : ‖v w - v p‖ ≤ (L : ℝ) * φ s := by
        have hdist_wp : ‖v w - v p‖ ≤ (L : ℝ) * dist w p := by
          simpa only [dist_eq_norm] using hlip_half.dist_le_mul w hw_ball p hpS.2
        rw [← hp_dist] at hdist_wp
        exact hdist_wp
      have hmul_lip := mul_le_mul_of_nonneg_left hlip_wp hhm.le
      linarith
    have hexp_fac : Real.exp (-(L : ℝ) * hseq m) * (1 + (L : ℝ) * hseq m) ≤ 1 := by
      calc Real.exp (-(L : ℝ) * hseq m) * (1 + (L : ℝ) * hseq m)
          ≤ Real.exp (-(L : ℝ) * hseq m) * Real.exp ((L : ℝ) * hseq m) :=
            mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ((L : ℝ) * hseq m)])
              (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    have hterm1 : Real.exp (-(L : ℝ) * (s + hseq m)) * ((1 + (L : ℝ) * hseq m) * φ s) ≤
        g_fn s := by
      have hsplit_exp : Real.exp (-(L : ℝ) * (s + hseq m)) =
          Real.exp (-(L : ℝ) * s) * Real.exp (-(L : ℝ) * hseq m) := by
        rw [← Real.exp_add]; ring_nf
      calc Real.exp (-(L : ℝ) * (s + hseq m)) * ((1 + (L : ℝ) * hseq m) * φ s)
          = (Real.exp (-(L : ℝ) * hseq m) * (1 + (L : ℝ) * hseq m)) * g_fn s := by
            rw [hsplit_exp]; dsimp only [g_fn]; ring
        _ ≤ 1 * g_fn s := mul_le_mul_of_nonneg_right hexp_fac
            (mul_nonneg (Real.exp_pos _).le Metric.infDist_nonneg)
        _ = g_fn s := one_mul _
    have hterm2 : Real.exp (-(L : ℝ) * (s + hseq m)) * (hseq m * err m) ≤ ε * hseq m := by
      have hexp1 : Real.exp (-(L : ℝ) * (s + hseq m)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [L.coe_nonneg, hs.1, hhm])
      calc Real.exp (-(L : ℝ) * (s + hseq m)) * (hseq m * err m)
          ≤ 1 * (hseq m * err m) := mul_le_mul_of_nonneg_right hexp1
            (mul_nonneg hhm.le (add_nonneg (norm_nonneg _) (norm_nonneg _)))
        _ ≤ hseq m * ε := by rw [one_mul]; exact mul_le_mul_of_nonneg_left herr_lt.le hhm.le
        _ = ε * hseq m := mul_comm _ _
    have hmul_φ := mul_le_mul_of_nonneg_left hφ_le (Real.exp_pos (-(L : ℝ) * (s + hseq m))).le
    dsimp only [g_fn] at hterm1 ⊢
    linarith [mul_add (Real.exp (-(L : ℝ) * (s + hseq m))) ((1 + (L : ℝ) * hseq m) * φ s)
      (hseq m * err m)]
  have hg0 : g_fn 0 = 0 := by
    simp only [g_fn, φ, mul_zero, Real.exp_zero, add_zero]
    rw [Metric.infDist_zero_of_mem hz_S_loc, mul_zero]
  have hstay_S : ∀ s ∈ Icc 0 δ, x (t₀ + s) ∈ S := fun s hs ↦ by
    have hφ0 : φ s = 0 := le_antisymm
      (nonpos_of_mul_nonpos_right (hg0 ▸ ODE.le_of_lower_dini_nonpos hg_cont hdini s hs)
        (Real.exp_pos _))
      Metric.infDist_nonneg
    exact ((hS_loc_closed.mem_iff_infDist_zero hS_loc_ne).mpr hφ0).1
  have ht₀δ_A : t₀ + δ ∈ A := by
    refine ⟨⟨by linarith [ht₀_Icc.1, hδ_pos], ht₀δ_le⟩, fun τ hτ ↦ ?_⟩
    rcases le_or_gt τ t₀ with hle | hgt
    · exact ht₀A.2 τ ⟨hτ.1, hle⟩
    · simpa only [add_sub_cancel] using hstay_S (τ - t₀) ⟨sub_nonneg.mpr hgt.le, by linarith [hτ.2]⟩
  linarith [le_csSup hAbdd ht₀δ_A]

/-- **Theorem 1 on restricted state-space domain `X_dom`**:
if `h` is a CBF on open `X_dom` witnessed by `(α, E_dom)`, `h` is `C^1` on `E_dom`,
`f, g, k` are locally Lipschitz on `E_dom`, and `k` satisfies `dotH f g h x (k x) ≥ -α(h(x))` on
`X_dom ∩ Dynamics.safeSet h`, then `X_dom ∩ Dynamics.safeSet h` is safe along all forward
solutions in `E_dom ∩ X_dom`. -/
theorem isSafeOn_of_cbf_on [ProperSpace E]
    {f : E → E} {g : E → U →L[ℝ] E} {h : E → ℝ} {α : ℝ → ℝ} {X_dom E_dom : Set E} {k : E → U}
    (hcbf : IsControlBarrierFunctionWithOn f g h α X_dom E_dom)
    (hh : ContDiffOn ℝ 1 h E_dom)
    (hf : LocallyLipschitzOn E_dom f)
    (hg : LocallyLipschitzOn E_dom g)
    (hk : LocallyLipschitzOn E_dom k)
    (hsafe : ∀ x ∈ X_dom ∩ Dynamics.safeSet h, -α (h x) ≤ dotH f g h x (k x)) :
    IsSafeOn (closedLoopField f g k) (E_dom ∩ X_dom) (X_dom ∩ Dynamics.safeSet h) :=
  isSafeOn_of_cbf_locallyLipschitz_on hcbf hh
    (locallyLipschitzOn_closedLoopField hcbf.2.1 hf hg hk) hsafe

end LemmaAndSafety

end Papers.arxiv_2508_20822
