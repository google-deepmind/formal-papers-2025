module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico Tauchnitz, "Optimal control problems
   with free right end point", arXiv:2503.07134, https://arxiv.org/abs/2503.07134. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2503_07134.Spaces
public import Papers.arxiv_2503_07134.PiecewiseSpaces
public import Papers.arxiv_2503_07134.LinearIntegralEquations

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact

/-!
# Nonlinear Volterra Integral Kernels, Bridges, and Volterra–Gronwall Inequalities

This module formalizes the strip neighborhoods, kernel regularity predicates, `[ProperSpace E]`
composition bridges, interval integrability, continuity of fixed and variable-upper-limit Volterra
integrals, derivative kernel bridges, and Volterra–Gronwall stability/uniqueness inequalities
used in Appendix II.2 (`II-Differentialgleichung.tex:179-504`) of Nico Tauchnitz's monograph
*Optimal control problems with free right end point* (`arXiv:2503.07134`) in Lean with standard
axioms. Local and global existence and initial-value differentiability theorems live in
`VolterraExistence` and `VolterraDifferentiability`.

## Main declarations

* Neighborhood strips: `volterraStripT`, `volterraStripS`, `volterraStripConst`,
  `volterraOpenStripT`, `volterraOpenStripS`, `volterraOpenStripConst`,
  `isOpen_volterraOpenStripT`, `isOpen_volterraOpenStripS`, `isOpen_volterraOpenStripConst`,
  `volterraOpenStripT_subset_interior`, `volterraOpenStripS_subset_interior`,
  `volterraOpenStripConst_subset_interior`, `isClosed_volterraStripT`, `isClosed_volterraStripS`,
  `isClosed_volterraStripConst`, `isCompact_volterraStripT`, `isCompact_volterraStripS`,
  `isCompact_volterraStripConst`, `mem_Ioo_of_mem_interior_strip`.
* Kernel predicates and `[ProperSpace E]` bridges: `IsVolterraLipschitzOn`,
  `IsVolterraLipschitzOn.mono_domain`, `IsVolterraUniformC1On`,
  `IsVolterraUniformC1On.of_lip_deriv`, `isVolterraUniformC1On_comp_of_proper_of_isClosed`,
  `isVolterraUniformC1On_comp_of_proper`,
  `isVolterraUniformC1On_comp_stripT_of_proper_of_isClosed`,
  `isVolterraUniformC1On_comp_stripT_of_proper`.
* Integrability, integral continuity, derivative kernels, and Volterra–Gronwall inequalities:
  `IsContInTPiecewiseContInS.intervalIntegrable_snd`,
  `IsContInTPiecewiseContInS.continuousOn_volterraIntegral_kernel`,
  `IsVolterraLipschitzOn.intervalIntegrable_comp`,
  `IsVolterraLipschitzOn.intervalIntegrable_comp_of_prod`,
  `IsVolterraLipschitzOn.continuousOn_volterraIntegral`,
  `IsVolterraLipschitzOn.continuousOn_fixedIntegral`,
  `IsVolterraUniformC1On.exists_isContInTPiecewiseContInS_deriv`,
  `IsVolterraUniformC1On.isContInTPiecewiseContInS_deriv_right_end`,
  `gronwall_integral_nonneg_right`, `gronwall_integral_nonneg_left`,
  `volterra_gronwall_le`, `volterra_eqOn_of_eq_forcing`.

## Source correspondence

* `II-Differentialgleichung.tex` (lines 195–208): `volterraStripT`, `volterraStripS`,
  `volterraStripConst`, `IsVolterraLipschitzOn`, `IsVolterraUniformC1On`,
  `IsVolterraUniformC1On.of_lip_deriv`.
* `II-Differentialgleichung.tex` (`LemmaDGLFortsetzung` & `SatzEEglobal` continuity/stability
  foundations, lines 308–428): `IsVolterraLipschitzOn.continuousOn_fixedIntegral`,
  `volterra_gronwall_le`, `volterra_eqOn_of_eq_forcing`.

## Formalization notes

None (the local extension and Fréchet derivative errata in `II-Differentialgleichung.tex` are
documented and disproved in `VolterraExistence` and `VolterraDifferentiability`).
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2503_07134

/-! ### Neighborhood Strips -/

section Strips

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Closed neighborhood strip around `x_ref` indexed by the outer variable `t`:
`{(t, s, x) | t ∈ [a, b] ∧ s ∈ [a, b] ∧ ‖x - x_ref t‖ ≤ γ}`. -/
@[expose]
def volterraStripT (x_ref : ℝ → E) (a b γ : ℝ) : Set (ℝ × ℝ × E) :=
  {p | p.1 ∈ Icc a b ∧ p.2.1 ∈ Icc a b ∧ ‖p.2.2 - x_ref p.1‖ ≤ γ}

/-- Definitional unfolding of `volterraStripT`. -/
lemma volterraStripT_def (x_ref : ℝ → E) (a b γ : ℝ) :
    volterraStripT x_ref a b γ =
      {p | p.1 ∈ Icc a b ∧ p.2.1 ∈ Icc a b ∧ ‖p.2.2 - x_ref p.1‖ ≤ γ} :=
  rfl

/-- Membership characterization for `volterraStripT`. -/
@[simp, grind =]
lemma mem_volterraStripT_iff {x_ref : ℝ → E} {a b γ : ℝ} {p : ℝ × ℝ × E} :
    p ∈ volterraStripT x_ref a b γ ↔
      p.1 ∈ Icc a b ∧ p.2.1 ∈ Icc a b ∧ ‖p.2.2 - x_ref p.1‖ ≤ γ :=
  Iff.rfl

/-- Closed neighborhood strip around `x_ref` indexed by the inner variable `s`:
`{(t, s, x) | t ∈ [a, b] ∧ s ∈ [a, b] ∧ ‖x - x_ref s‖ ≤ γ}`. -/
@[expose]
def volterraStripS (x_ref : ℝ → E) (a b γ : ℝ) : Set (ℝ × ℝ × E) :=
  {p | p.1 ∈ Icc a b ∧ p.2.1 ∈ Icc a b ∧ ‖p.2.2 - x_ref p.2.1‖ ≤ γ}

/-- Definitional unfolding of `volterraStripS`. -/
lemma volterraStripS_def (x_ref : ℝ → E) (a b γ : ℝ) :
    volterraStripS x_ref a b γ =
      {p | p.1 ∈ Icc a b ∧ p.2.1 ∈ Icc a b ∧ ‖p.2.2 - x_ref p.2.1‖ ≤ γ} :=
  rfl

/-- Membership characterization for `volterraStripS`. -/
@[simp, grind =]
lemma mem_volterraStripS_iff {x_ref : ℝ → E} {a b γ : ℝ} {p : ℝ × ℝ × E} :
    p ∈ volterraStripS x_ref a b γ ↔
      p.1 ∈ Icc a b ∧ p.2.1 ∈ Icc a b ∧ ‖p.2.2 - x_ref p.2.1‖ ≤ γ :=
  Iff.rfl

/-- Closed constant-center neighborhood strip around `x₀`:
`{(t, s, x) | t ∈ [a, b] ∧ s ∈ [a, b] ∧ ‖x - x₀‖ ≤ γ}`. -/
@[expose]
def volterraStripConst (x₀ : E) (a b γ : ℝ) : Set (ℝ × ℝ × E) :=
  {p | p.1 ∈ Icc a b ∧ p.2.1 ∈ Icc a b ∧ ‖p.2.2 - x₀‖ ≤ γ}

/-- Definitional unfolding of `volterraStripConst`. -/
lemma volterraStripConst_def (x₀ : E) (a b γ : ℝ) :
    volterraStripConst x₀ a b γ =
      {p | p.1 ∈ Icc a b ∧ p.2.1 ∈ Icc a b ∧ ‖p.2.2 - x₀‖ ≤ γ} :=
  rfl

/-- Membership characterization for `volterraStripConst`. -/
@[simp, grind =]
lemma mem_volterraStripConst_iff {x₀ : E} {a b γ : ℝ} {p : ℝ × ℝ × E} :
    p ∈ volterraStripConst x₀ a b γ ↔
      p.1 ∈ Icc a b ∧ p.2.1 ∈ Icc a b ∧ ‖p.2.2 - x₀‖ ≤ γ :=
  Iff.rfl

/-- Open neighborhood strip around `x_ref` indexed by the outer variable `t`:
`{(t, s, x) | t ∈ (a, b) ∧ s ∈ (a, b) ∧ ‖x - x_ref t‖ < γ}`. -/
@[expose]
def volterraOpenStripT (x_ref : ℝ → E) (a b γ : ℝ) : Set (ℝ × ℝ × E) :=
  {p | p.1 ∈ Ioo a b ∧ p.2.1 ∈ Ioo a b ∧ ‖p.2.2 - x_ref p.1‖ < γ}

/-- Definitional unfolding of `volterraOpenStripT`. -/
lemma volterraOpenStripT_def (x_ref : ℝ → E) (a b γ : ℝ) :
    volterraOpenStripT x_ref a b γ =
      {p | p.1 ∈ Ioo a b ∧ p.2.1 ∈ Ioo a b ∧ ‖p.2.2 - x_ref p.1‖ < γ} :=
  rfl

/-- Membership characterization for `volterraOpenStripT`. -/
@[simp, grind =]
lemma mem_volterraOpenStripT_iff {x_ref : ℝ → E} {a b γ : ℝ} {p : ℝ × ℝ × E} :
    p ∈ volterraOpenStripT x_ref a b γ ↔
      p.1 ∈ Ioo a b ∧ p.2.1 ∈ Ioo a b ∧ ‖p.2.2 - x_ref p.1‖ < γ :=
  Iff.rfl

/-- Open neighborhood strip around `x_ref` indexed by the inner variable `s`:
`{(t, s, x) | t ∈ (a, b) ∧ s ∈ (a, b) ∧ ‖x - x_ref s‖ < γ}`. -/
@[expose]
def volterraOpenStripS (x_ref : ℝ → E) (a b γ : ℝ) : Set (ℝ × ℝ × E) :=
  {p | p.1 ∈ Ioo a b ∧ p.2.1 ∈ Ioo a b ∧ ‖p.2.2 - x_ref p.2.1‖ < γ}

/-- Definitional unfolding of `volterraOpenStripS`. -/
lemma volterraOpenStripS_def (x_ref : ℝ → E) (a b γ : ℝ) :
    volterraOpenStripS x_ref a b γ =
      {p | p.1 ∈ Ioo a b ∧ p.2.1 ∈ Ioo a b ∧ ‖p.2.2 - x_ref p.2.1‖ < γ} :=
  rfl

/-- Membership characterization for `volterraOpenStripS`. -/
@[simp, grind =]
lemma mem_volterraOpenStripS_iff {x_ref : ℝ → E} {a b γ : ℝ} {p : ℝ × ℝ × E} :
    p ∈ volterraOpenStripS x_ref a b γ ↔
      p.1 ∈ Ioo a b ∧ p.2.1 ∈ Ioo a b ∧ ‖p.2.2 - x_ref p.2.1‖ < γ :=
  Iff.rfl

/-- Open constant-center neighborhood strip around `x₀`:
`{(t, s, x) | t ∈ (a, b) ∧ s ∈ (a, b) ∧ ‖x - x₀‖ < γ}`. -/
@[expose]
def volterraOpenStripConst (x₀ : E) (a b γ : ℝ) : Set (ℝ × ℝ × E) :=
  {p | p.1 ∈ Ioo a b ∧ p.2.1 ∈ Ioo a b ∧ ‖p.2.2 - x₀‖ < γ}

/-- Definitional unfolding of `volterraOpenStripConst`. -/
lemma volterraOpenStripConst_def (x₀ : E) (a b γ : ℝ) :
    volterraOpenStripConst x₀ a b γ =
      {p | p.1 ∈ Ioo a b ∧ p.2.1 ∈ Ioo a b ∧ ‖p.2.2 - x₀‖ < γ} :=
  rfl

/-- Membership characterization for `volterraOpenStripConst`. -/
@[simp, grind =]
lemma mem_volterraOpenStripConst_iff {x₀ : E} {a b γ : ℝ} {p : ℝ × ℝ × E} :
    p ∈ volterraOpenStripConst x₀ a b γ ↔
      p.1 ∈ Ioo a b ∧ p.2.1 ∈ Ioo a b ∧ ‖p.2.2 - x₀‖ < γ :=
  Iff.rfl

@[simp]
lemma volterraStripT_const (x₀ : E) (a b γ : ℝ) :
    volterraStripT (fun _ ↦ x₀) a b γ = volterraStripConst x₀ a b γ :=
  rfl

@[simp]
lemma volterraStripS_const (x₀ : E) (a b γ : ℝ) :
    volterraStripS (fun _ ↦ x₀) a b γ = volterraStripConst x₀ a b γ :=
  rfl

lemma volterraOpenStripT_subset_volterraStripT (x_ref : ℝ → E) (a b γ : ℝ) :
    volterraOpenStripT x_ref a b γ ⊆ volterraStripT x_ref a b γ := fun _ hp ↦
  ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2.1, hp.2.2.le⟩

lemma volterraOpenStripS_subset_volterraStripS (x_ref : ℝ → E) (a b γ : ℝ) :
    volterraOpenStripS x_ref a b γ ⊆ volterraStripS x_ref a b γ := fun _ hp ↦
  ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2.1, hp.2.2.le⟩

lemma volterraOpenStripConst_subset_volterraStripConst (x₀ : E) (a b γ : ℝ) :
    volterraOpenStripConst x₀ a b γ ⊆ volterraStripConst x₀ a b γ := fun _ hp ↦
  ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2.1, hp.2.2.le⟩

private lemma isOpen_strip_open_aux {ref : ℝ × ℝ → E} {a b γ : ℝ}
    (href : ContinuousOn ref (Ioo a b ×ˢ Ioo a b)) :
    IsOpen {p : ℝ × ℝ × E | p.1 ∈ Ioo a b ∧ p.2.1 ∈ Ioo a b ∧ ‖p.2.2 - ref (p.1, p.2.1)‖ < γ} := by
  let U : Set (ℝ × ℝ × E) := Ioo a b ×ˢ (Ioo a b ×ˢ univ)
  have hU : IsOpen U := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_univ)
  have hcont : ContinuousOn (fun p : ℝ × ℝ × E ↦ ‖p.2.2 - ref (p.1, p.2.1)‖) U := by
    refine ContinuousOn.norm (continuous_snd.snd.continuousOn.sub ?_)
    exact href.comp (continuous_fst.prodMk continuous_snd.fst).continuousOn
      fun p (hp : p ∈ U) ↦ ⟨hp.1, hp.2.1⟩
  have hopen := hcont.isOpen_inter_preimage hU (isOpen_Iio (a := γ))
  convert hopen using 1
  ext p
  simp [U, and_assoc]

/-- The open `t`-strip `volterraOpenStripT x_ref a b γ` is open whenever `x_ref` is continuous on
`(a, b)`. -/
theorem isOpen_volterraOpenStripT {x_ref : ℝ → E} {a b γ : ℝ}
    (hx : ContinuousOn x_ref (Ioo a b)) :
    IsOpen (volterraOpenStripT x_ref a b γ) :=
  isOpen_strip_open_aux (hx.comp continuous_fst.continuousOn fun _ hp ↦ hp.1)

/-- The open `s`-strip `volterraOpenStripS x_ref a b γ` is open whenever `x_ref` is continuous on
`(a, b)`. -/
theorem isOpen_volterraOpenStripS {x_ref : ℝ → E} {a b γ : ℝ}
    (hx : ContinuousOn x_ref (Ioo a b)) :
    IsOpen (volterraOpenStripS x_ref a b γ) :=
  isOpen_strip_open_aux (hx.comp continuous_snd.continuousOn fun _ hp ↦ hp.2)

/-- The open constant strip `volterraOpenStripConst x₀ a b γ` is always open. -/
theorem isOpen_volterraOpenStripConst (x₀ : E) (a b γ : ℝ) :
    IsOpen (volterraOpenStripConst x₀ a b γ) :=
  isOpen_volterraOpenStripT continuousOn_const

/-- If `x_ref` is continuous on `(a, b)`, `volterraOpenStripT x_ref a b γ` lies in the interior
of `volterraStripT x_ref a b γ`. -/
theorem volterraOpenStripT_subset_interior {x_ref : ℝ → E} {a b γ : ℝ}
    (hx : ContinuousOn x_ref (Ioo a b)) :
    volterraOpenStripT x_ref a b γ ⊆ interior (volterraStripT x_ref a b γ) :=
  interior_maximal (volterraOpenStripT_subset_volterraStripT x_ref a b γ)
    (isOpen_volterraOpenStripT hx)

/-- If `x_ref` is continuous on `(a, b)`, `volterraOpenStripS x_ref a b γ` lies in the interior
of `volterraStripS x_ref a b γ`. -/
theorem volterraOpenStripS_subset_interior {x_ref : ℝ → E} {a b γ : ℝ}
    (hx : ContinuousOn x_ref (Ioo a b)) :
    volterraOpenStripS x_ref a b γ ⊆ interior (volterraStripS x_ref a b γ) :=
  interior_maximal (volterraOpenStripS_subset_volterraStripS x_ref a b γ)
    (isOpen_volterraOpenStripS hx)

/-- `volterraOpenStripConst x₀ a b γ` lies in the interior of `volterraStripConst x₀ a b γ`. -/
theorem volterraOpenStripConst_subset_interior (x₀ : E) (a b γ : ℝ) :
    volterraOpenStripConst x₀ a b γ ⊆ interior (volterraStripConst x₀ a b γ) :=
  interior_maximal (volterraOpenStripConst_subset_volterraStripConst x₀ a b γ)
    (isOpen_volterraOpenStripConst x₀ a b γ)

private lemma isClosed_strip_closed_aux {ref : ℝ × ℝ → E} {a b γ : ℝ}
    (href : ContinuousOn ref (Icc a b ×ˢ Icc a b)) :
    IsClosed
      {p : ℝ × ℝ × E | p.1 ∈ Icc a b ∧ p.2.1 ∈ Icc a b ∧ ‖p.2.2 - ref (p.1, p.2.1)‖ ≤ γ} := by
  let F : Set (ℝ × ℝ × E) := Icc a b ×ˢ (Icc a b ×ˢ univ)
  have hF : IsClosed F := isClosed_Icc.prod (isClosed_Icc.prod isClosed_univ)
  have hcont : ContinuousOn (fun p : ℝ × ℝ × E ↦ ‖p.2.2 - ref (p.1, p.2.1)‖) F := by
    refine ContinuousOn.norm (continuous_snd.snd.continuousOn.sub ?_)
    exact href.comp (continuous_fst.prodMk continuous_snd.fst).continuousOn
      fun p (hp : p ∈ F) ↦ ⟨hp.1, hp.2.1⟩
  have hcl := hcont.preimage_isClosed_of_isClosed hF (isClosed_Iic (a := γ))
  convert hcl using 1
  ext p
  simp [F, and_assoc]

/-- The closed `t`-strip `volterraStripT x_ref a b γ` is closed whenever `x_ref` is continuous on
`[a, b]`. -/
theorem isClosed_volterraStripT {x_ref : ℝ → E} {a b γ : ℝ}
    (hx : ContinuousOn x_ref (Icc a b)) :
    IsClosed (volterraStripT x_ref a b γ) :=
  isClosed_strip_closed_aux (hx.comp continuous_fst.continuousOn fun _ hp ↦ hp.1)

/-- The closed `s`-strip `volterraStripS x_ref a b γ` is closed whenever `x_ref` is continuous on
`[a, b]`. -/
theorem isClosed_volterraStripS {x_ref : ℝ → E} {a b γ : ℝ}
    (hx : ContinuousOn x_ref (Icc a b)) :
    IsClosed (volterraStripS x_ref a b γ) :=
  isClosed_strip_closed_aux (hx.comp continuous_snd.continuousOn fun _ hp ↦ hp.2)

/-- The closed constant strip `volterraStripConst x₀ a b γ` is always closed. -/
theorem isClosed_volterraStripConst (x₀ : E) (a b γ : ℝ) :
    IsClosed (volterraStripConst x₀ a b γ) :=
  isClosed_volterraStripT continuousOn_const

private lemma isCompact_strip_aux [ProperSpace E] {ref : ℝ × ℝ → E} {a b γ : ℝ}
    (href : ContinuousOn ref (Icc a b ×ˢ Icc a b)) :
    IsCompact
      {p : ℝ × ℝ × E | p.1 ∈ Icc a b ∧ p.2.1 ∈ Icc a b ∧ ‖p.2.2 - ref (p.1, p.2.1)‖ ≤ γ} := by
  let K : Set ((ℝ × ℝ) × E) := (Icc a b ×ˢ Icc a b) ×ˢ Metric.closedBall (0 : E) γ
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall 0 γ)
  let ψ : (ℝ × ℝ) × E → ℝ × ℝ × E := fun q ↦ (q.1.1, q.1.2, ref q.1 + q.2)
  have hψ : ContinuousOn ψ K := by
    refine continuous_fst.fst.continuousOn.prodMk (continuous_fst.snd.continuousOn.prodMk ?_)
    exact (href.comp continuous_fst.continuousOn fun _ (hq : _ ∈ K) ↦ hq.1).add
      continuous_snd.continuousOn
  have himg : ψ '' K =
      {p : ℝ × ℝ × E | p.1 ∈ Icc a b ∧ p.2.1 ∈ Icc a b ∧ ‖p.2.2 - ref (p.1, p.2.1)‖ ≤ γ} := by
    ext p
    simp only [mem_image, mem_prod, Metric.mem_closedBall, mem_ofPred_eq, Prod.exists, ψ, K]
    constructor
    · rintro ⟨t, s, v, ⟨⟨ht, hs⟩, hv⟩, rfl⟩
      exact ⟨ht, hs, by simpa using hv⟩
    · rintro ⟨ht, hs, hnorm⟩
      refine ⟨p.1, p.2.1, p.2.2 - ref (p.1, p.2.1), ⟨⟨ht, hs⟩, by simpa using hnorm⟩, ?_⟩
      ext <;> simp
  rw [← himg]
  exact hK.image_of_continuousOn hψ

/-- In a proper normed space, `volterraStripT x_ref a b γ` is compact whenever `x_ref` is
continuous on `[a, b]`. -/
theorem isCompact_volterraStripT [ProperSpace E] {x_ref : ℝ → E} {a b γ : ℝ}
    (hx : ContinuousOn x_ref (Icc a b)) :
    IsCompact (volterraStripT x_ref a b γ) :=
  isCompact_strip_aux (hx.comp continuous_fst.continuousOn fun _ hp ↦ hp.1)

/-- In a proper normed space, `volterraStripS x_ref a b γ` is compact whenever `x_ref` is
continuous on `[a, b]`. -/
theorem isCompact_volterraStripS [ProperSpace E] {x_ref : ℝ → E} {a b γ : ℝ}
    (hx : ContinuousOn x_ref (Icc a b)) :
    IsCompact (volterraStripS x_ref a b γ) :=
  isCompact_strip_aux (hx.comp continuous_snd.continuousOn fun _ hp ↦ hp.2)

/-- In a proper normed space, `volterraStripConst x₀ a b γ` is compact. -/
theorem isCompact_volterraStripConst [ProperSpace E] (x₀ : E) (a b γ : ℝ) :
    IsCompact (volterraStripConst x₀ a b γ) :=
  isCompact_volterraStripT continuousOn_const

/-- Any point in the interior of a domain `R ⊆ {p | p.1 ∈ [a, b] ∧ p.2.1 ∈ [a, b]}` has both
time coordinates in `(a, b)`. -/
theorem mem_Ioo_of_mem_interior_strip {R : Set (ℝ × ℝ × E)} {a b : ℝ}
    (hsub : R ⊆ {p | p.1 ∈ Icc a b ∧ p.2.1 ∈ Icc a b})
    {t s : ℝ} {x : E} (h : (t, s, x) ∈ interior R) :
    t ∈ Ioo a b ∧ s ∈ Ioo a b := by
  have h1 : (t, s, x) ∈ interior {p : ℝ × ℝ × E | p.1 ∈ Icc a b ∧ p.2.1 ∈ Icc a b} :=
    interior_mono hsub h
  have heq : {p : ℝ × ℝ × E | p.1 ∈ Icc a b ∧ p.2.1 ∈ Icc a b} =
      Icc a b ×ˢ (Icc a b ×ˢ (univ : Set E)) := by
    ext ⟨t', s', x'⟩
    simp
  rw [heq, interior_prod_eq, interior_prod_eq, interior_Icc, interior_univ] at h1
  exact ⟨h1.1, h1.2.1⟩

/-- Any point in `interior (volterraStripT x_ref a b γ)` has both time coordinates in `(a, b)`. -/
theorem mem_Ioo_of_mem_interior_volterraStripT {x_ref : ℝ → E} {a b γ t s : ℝ} {x : E}
    (h : (t, s, x) ∈ interior (volterraStripT x_ref a b γ)) :
    t ∈ Ioo a b ∧ s ∈ Ioo a b :=
  mem_Ioo_of_mem_interior_strip
    (fun _ hp ↦ ⟨(mem_volterraStripT_iff.mp hp).1, (mem_volterraStripT_iff.mp hp).2.1⟩) h

/-- Any point in `interior (volterraStripS x_ref a b γ)` has both time coordinates in `(a, b)`. -/
theorem mem_Ioo_of_mem_interior_volterraStripS {x_ref : ℝ → E} {a b γ t s : ℝ} {x : E}
    (h : (t, s, x) ∈ interior (volterraStripS x_ref a b γ)) :
    t ∈ Ioo a b ∧ s ∈ Ioo a b :=
  mem_Ioo_of_mem_interior_strip
    (fun _ hp ↦ ⟨(mem_volterraStripS_iff.mp hp).1, (mem_volterraStripS_iff.mp hp).2.1⟩) h

/-- Any point in `interior (volterraStripConst x₀ a b γ)` has both time coordinates in
`(a, b)`. -/
theorem mem_Ioo_of_mem_interior_volterraStripConst {x₀ : E} {a b γ t s : ℝ} {x : E}
    (h : (t, s, x) ∈ interior (volterraStripConst x₀ a b γ)) :
    t ∈ Ioo a b ∧ s ∈ Ioo a b :=
  mem_Ioo_of_mem_interior_strip
    (fun _ hp ↦ ⟨(mem_volterraStripConst_iff.mp hp).1, (mem_volterraStripConst_iff.mp hp).2.1⟩) h

end Strips

/-! ### Nonlinear Volterra Kernel Predicates -/

section KernelPredicates

variable {E : Type*} [NormedAddCommGroup E]

/-- A Volterra kernel `φ : ℝ → ℝ → E → E` is **piecewise continuous in `s`, continuous in
`(t, s, x)`, bounded by `M`, and `L`-Lipschitz in `x`** on `R ⊆ ℝ × ℝ × E` over `[a, b]` if
`a < b`, `0 < L`, `0 < M`, `φ` admits continuous extensions `Φ i` on each breakpoint slab
`{p ∈ R | p.2.1 ∈ [sᵢ, sᵢ₊₁]}` matching `φ` on `[sᵢ, sᵢ₊₁)` and at `s = b`, `φ` is
`L`-Lipschitz in `x` on `R`, and `‖φ t s x‖ ≤ M` on `R`. -/
@[expose]
def IsVolterraLipschitzOn (φ : ℝ → ℝ → E → E) (R : Set (ℝ × ℝ × E)) (a b L M : ℝ) : Prop :=
  a < b ∧ 0 < L ∧ 0 < M ∧
  (∃ (N : ℕ) (s : Fin (N + 2) → ℝ) (Φ : Fin (N + 1) → ℝ × ℝ × E → E),
    StrictMono s ∧ s 0 = a ∧ s (Fin.last (N + 1)) = b ∧
    (∀ i : Fin (N + 1),
      ContinuousOn (Φ i) {p ∈ R | p.2.1 ∈ Icc (s i.castSucc) (s i.succ)}) ∧
    (∀ i : Fin (N + 1), ∀ p ∈ R, p.2.1 ∈ Ico (s i.castSucc) (s i.succ) →
      Φ i p = φ p.1 p.2.1 p.2.2) ∧
    (∀ t : ℝ, ∀ x : E, (t, b, x) ∈ R → Φ (Fin.last N) (t, b, x) = φ t b x)) ∧
  (∀ t s : ℝ, ∀ x₁ x₂ : E, (t, s, x₁) ∈ R → (t, s, x₂) ∈ R →
    ‖φ t s x₁ - φ t s x₂‖ ≤ L * ‖x₁ - x₂‖) ∧
  (∀ t s : ℝ, ∀ x : E, (t, s, x) ∈ R → ‖φ t s x‖ ≤ M)

/-- Definitional unfolding of `IsVolterraLipschitzOn`. -/
lemma isVolterraLipschitzOn_def (φ : ℝ → ℝ → E → E) (R : Set (ℝ × ℝ × E)) (a b L M : ℝ) :
    IsVolterraLipschitzOn φ R a b L M =
      (a < b ∧ 0 < L ∧ 0 < M ∧
      (∃ (N : ℕ) (s : Fin (N + 2) → ℝ) (Φ : Fin (N + 1) → ℝ × ℝ × E → E),
        StrictMono s ∧ s 0 = a ∧ s (Fin.last (N + 1)) = b ∧
        (∀ i : Fin (N + 1),
          ContinuousOn (Φ i) {p ∈ R | p.2.1 ∈ Icc (s i.castSucc) (s i.succ)}) ∧
        (∀ i : Fin (N + 1), ∀ p ∈ R, p.2.1 ∈ Ico (s i.castSucc) (s i.succ) →
          Φ i p = φ p.1 p.2.1 p.2.2) ∧
        (∀ t : ℝ, ∀ x : E, (t, b, x) ∈ R → Φ (Fin.last N) (t, b, x) = φ t b x)) ∧
      (∀ t s : ℝ, ∀ x₁ x₂ : E, (t, s, x₁) ∈ R → (t, s, x₂) ∈ R →
        ‖φ t s x₁ - φ t s x₂‖ ≤ L * ‖x₁ - x₂‖) ∧
      (∀ t s : ℝ, ∀ x : E, (t, s, x) ∈ R → ‖φ t s x‖ ≤ M)) :=
  rfl

/-- Equivalence characterization of `IsVolterraLipschitzOn`. -/
@[simp, grind =]
lemma isVolterraLipschitzOn_iff (φ : ℝ → ℝ → E → E) (R : Set (ℝ × ℝ × E)) (a b L M : ℝ) :
    IsVolterraLipschitzOn φ R a b L M ↔
      a < b ∧ 0 < L ∧ 0 < M ∧
      (∃ (N : ℕ) (s : Fin (N + 2) → ℝ) (Φ : Fin (N + 1) → ℝ × ℝ × E → E),
        StrictMono s ∧ s 0 = a ∧ s (Fin.last (N + 1)) = b ∧
        (∀ i : Fin (N + 1),
          ContinuousOn (Φ i) {p ∈ R | p.2.1 ∈ Icc (s i.castSucc) (s i.succ)}) ∧
        (∀ i : Fin (N + 1), ∀ p ∈ R, p.2.1 ∈ Ico (s i.castSucc) (s i.succ) →
          Φ i p = φ p.1 p.2.1 p.2.2) ∧
        (∀ t : ℝ, ∀ x : E, (t, b, x) ∈ R → Φ (Fin.last N) (t, b, x) = φ t b x)) ∧
      (∀ t s : ℝ, ∀ x₁ x₂ : E, (t, s, x₁) ∈ R → (t, s, x₂) ∈ R →
        ‖φ t s x₁ - φ t s x₂‖ ≤ L * ‖x₁ - x₂‖) ∧
      (∀ t s : ℝ, ∀ x : E, (t, s, x) ∈ R → ‖φ t s x‖ ≤ M) :=
  Iff.rfl

lemma IsVolterraLipschitzOn.lt {φ : ℝ → ℝ → E → E} {R : Set (ℝ × ℝ × E)} {a b L M : ℝ}
    (h : IsVolterraLipschitzOn φ R a b L M) : a < b := h.1

lemma IsVolterraLipschitzOn.lip_pos {φ : ℝ → ℝ → E → E} {R : Set (ℝ × ℝ × E)} {a b L M : ℝ}
    (h : IsVolterraLipschitzOn φ R a b L M) : 0 < L := h.2.1

lemma IsVolterraLipschitzOn.bound_pos {φ : ℝ → ℝ → E → E} {R : Set (ℝ × ℝ × E)} {a b L M : ℝ}
    (h : IsVolterraLipschitzOn φ R a b L M) : 0 < M := h.2.2.1

lemma IsVolterraLipschitzOn.lipschitz {φ : ℝ → ℝ → E → E} {R : Set (ℝ × ℝ × E)} {a b L M : ℝ}
    (h : IsVolterraLipschitzOn φ R a b L M) {t s : ℝ} {x₁ x₂ : E}
    (h₁ : (t, s, x₁) ∈ R) (h₂ : (t, s, x₂) ∈ R) :
    ‖φ t s x₁ - φ t s x₂‖ ≤ L * ‖x₁ - x₂‖ :=
  h.2.2.2.2.1 t s x₁ x₂ h₁ h₂

lemma IsVolterraLipschitzOn.norm_le {φ : ℝ → ℝ → E → E} {R : Set (ℝ × ℝ × E)} {a b L M : ℝ}
    (h : IsVolterraLipschitzOn φ R a b L M) {t s : ℝ} {x : E} (hx : (t, s, x) ∈ R) :
    ‖φ t s x‖ ≤ M :=
  h.2.2.2.2.2 t s x hx

/-- `IsVolterraLipschitzOn` restricts monotonically to any subset `R' ⊆ R`. -/
theorem IsVolterraLipschitzOn.mono_domain {φ : ℝ → ℝ → E → E} {R R' : Set (ℝ × ℝ × E)}
    {a b L M : ℝ} (h : IsVolterraLipschitzOn φ R a b L M) (hsub : R' ⊆ R) :
    IsVolterraLipschitzOn φ R' a b L M := by
  obtain ⟨hab, hL, hM, ⟨N, s, Φ, hsm, hs0, hslast, hc, heq, hlast⟩, hlip, hbd⟩ := h
  refine ⟨hab, hL, hM, ⟨N, s, Φ, hsm, hs0, hslast, fun i ↦ (hc i).mono ?_,
    fun i p hp hmem ↦ heq i p (hsub hp) hmem, fun t x hx ↦ hlast t x (hsub hx)⟩,
    fun t s x₁ x₂ h₁ h₂ ↦ hlip t s x₁ x₂ (hsub h₁) (hsub h₂),
    fun t s x hx ↦ hbd t s x (hsub hx)⟩
  exact fun _ hp ↦ ⟨hsub hp.1, hp.2⟩

variable [NormedSpace ℝ E]

/-- A Volterra kernel `φ` with partial derivative `φx : ℝ → ℝ → E → (E →L[ℝ] E)` is **uniformly
piecewise continuous and `C¹` in `x`** on `R` over `[a, b]` if `IsVolterraLipschitzOn φ R a b L M`,
`φx` admits piecewise continuous extensions `Φx i` on `[s'ᵢ, s'ᵢ₊₁]`, `φ t s` has Fréchet
derivative `φx t s x` at every `x`-interior point of `R`, `‖φx t s x‖ ≤ M` on `R`, and `φx` is
uniformly continuous in `x` uniformly in `(t, s)` on `R`. -/
@[expose]
def IsVolterraUniformC1On (φ : ℝ → ℝ → E → E) (φx : ℝ → ℝ → E → (E →L[ℝ] E))
    (R : Set (ℝ × ℝ × E)) (a b L M : ℝ) : Prop :=
  IsVolterraLipschitzOn φ R a b L M ∧
  (∃ (N' : ℕ) (s' : Fin (N' + 2) → ℝ) (Φx : Fin (N' + 1) → ℝ × ℝ × E → (E →L[ℝ] E)),
    StrictMono s' ∧ s' 0 = a ∧ s' (Fin.last (N' + 1)) = b ∧
    (∀ i : Fin (N' + 1),
      ContinuousOn (Φx i) {p ∈ R | p.2.1 ∈ Icc (s' i.castSucc) (s' i.succ)}) ∧
    (∀ i : Fin (N' + 1), ∀ p ∈ R, p.2.1 ∈ Ico (s' i.castSucc) (s' i.succ) →
      Φx i p = φx p.1 p.2.1 p.2.2) ∧
    (∀ t : ℝ, ∀ x : E, (t, b, x) ∈ R → Φx (Fin.last N') (t, b, x) = φx t b x)) ∧
  (∀ t s : ℝ, ∀ x : E, (∃ r > 0, ∀ z : E, ‖z - x‖ < r → (t, s, z) ∈ R) →
    HasFDerivAt (φ t s) (φx t s x) x) ∧
  (∀ t s : ℝ, ∀ x : E, (t, s, x) ∈ R → ‖φx t s x‖ ≤ M) ∧
  (∀ ε > 0, ∃ δ > 0, ∀ t s : ℝ, ∀ x₁ x₂ : E,
    (t, s, x₁) ∈ R → (t, s, x₂) ∈ R → ‖x₁ - x₂‖ < δ → ‖φx t s x₁ - φx t s x₂‖ < ε)

/-- Definitional unfolding of `IsVolterraUniformC1On`. -/
lemma isVolterraUniformC1On_def (φ : ℝ → ℝ → E → E) (φx : ℝ → ℝ → E → (E →L[ℝ] E))
    (R : Set (ℝ × ℝ × E)) (a b L M : ℝ) :
    IsVolterraUniformC1On φ φx R a b L M =
      (IsVolterraLipschitzOn φ R a b L M ∧
      (∃ (N' : ℕ) (s' : Fin (N' + 2) → ℝ) (Φx : Fin (N' + 1) → ℝ × ℝ × E → (E →L[ℝ] E)),
        StrictMono s' ∧ s' 0 = a ∧ s' (Fin.last (N' + 1)) = b ∧
        (∀ i : Fin (N' + 1),
          ContinuousOn (Φx i) {p ∈ R | p.2.1 ∈ Icc (s' i.castSucc) (s' i.succ)}) ∧
        (∀ i : Fin (N' + 1), ∀ p ∈ R, p.2.1 ∈ Ico (s' i.castSucc) (s' i.succ) →
          Φx i p = φx p.1 p.2.1 p.2.2) ∧
        (∀ t : ℝ, ∀ x : E, (t, b, x) ∈ R → Φx (Fin.last N') (t, b, x) = φx t b x)) ∧
      (∀ t s : ℝ, ∀ x : E, (∃ r > 0, ∀ z : E, ‖z - x‖ < r → (t, s, z) ∈ R) →
        HasFDerivAt (φ t s) (φx t s x) x) ∧
      (∀ t s : ℝ, ∀ x : E, (t, s, x) ∈ R → ‖φx t s x‖ ≤ M) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ t s : ℝ, ∀ x₁ x₂ : E,
        (t, s, x₁) ∈ R → (t, s, x₂) ∈ R → ‖x₁ - x₂‖ < δ → ‖φx t s x₁ - φx t s x₂‖ < ε)) :=
  rfl

/-- Equivalence characterization of `IsVolterraUniformC1On`. -/
@[simp, grind =]
lemma isVolterraUniformC1On_iff (φ : ℝ → ℝ → E → E) (φx : ℝ → ℝ → E → (E →L[ℝ] E))
    (R : Set (ℝ × ℝ × E)) (a b L M : ℝ) :
    IsVolterraUniformC1On φ φx R a b L M ↔
      IsVolterraLipschitzOn φ R a b L M ∧
      (∃ (N' : ℕ) (s' : Fin (N' + 2) → ℝ) (Φx : Fin (N' + 1) → ℝ × ℝ × E → (E →L[ℝ] E)),
        StrictMono s' ∧ s' 0 = a ∧ s' (Fin.last (N' + 1)) = b ∧
        (∀ i : Fin (N' + 1),
          ContinuousOn (Φx i) {p ∈ R | p.2.1 ∈ Icc (s' i.castSucc) (s' i.succ)}) ∧
        (∀ i : Fin (N' + 1), ∀ p ∈ R, p.2.1 ∈ Ico (s' i.castSucc) (s' i.succ) →
          Φx i p = φx p.1 p.2.1 p.2.2) ∧
        (∀ t : ℝ, ∀ x : E, (t, b, x) ∈ R → Φx (Fin.last N') (t, b, x) = φx t b x)) ∧
      (∀ t s : ℝ, ∀ x : E, (∃ r > 0, ∀ z : E, ‖z - x‖ < r → (t, s, z) ∈ R) →
        HasFDerivAt (φ t s) (φx t s x) x) ∧
      (∀ t s : ℝ, ∀ x : E, (t, s, x) ∈ R → ‖φx t s x‖ ≤ M) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ t s : ℝ, ∀ x₁ x₂ : E,
        (t, s, x₁) ∈ R → (t, s, x₂) ∈ R → ‖x₁ - x₂‖ < δ → ‖φx t s x₁ - φx t s x₂‖ < ε) :=
  Iff.rfl

/-- A kernel satisfying `IsVolterraLipschitzOn` with piecewise continuous, bounded, and
`L`-Lipschitz partial derivative `φx` in `x` satisfies `IsVolterraUniformC1On`. -/
theorem IsVolterraUniformC1On.of_lip_deriv {φ : ℝ → ℝ → E → E}
    {φx : ℝ → ℝ → E → (E →L[ℝ] E)} {R : Set (ℝ × ℝ × E)} {a b L M : ℝ}
    (hφ : IsVolterraLipschitzOn φ R a b L M)
    (hpieces : ∃ (N' : ℕ) (s' : Fin (N' + 2) → ℝ)
        (Φx : Fin (N' + 1) → ℝ × ℝ × E → (E →L[ℝ] E)),
      StrictMono s' ∧ s' 0 = a ∧ s' (Fin.last (N' + 1)) = b ∧
      (∀ i : Fin (N' + 1),
        ContinuousOn (Φx i) {p ∈ R | p.2.1 ∈ Icc (s' i.castSucc) (s' i.succ)}) ∧
      (∀ i : Fin (N' + 1), ∀ p ∈ R, p.2.1 ∈ Ico (s' i.castSucc) (s' i.succ) →
        Φx i p = φx p.1 p.2.1 p.2.2) ∧
      (∀ t : ℝ, ∀ x : E, (t, b, x) ∈ R → Φx (Fin.last N') (t, b, x) = φx t b x))
    (hderiv : ∀ t s : ℝ, ∀ x : E, (∃ r > 0, ∀ z : E, ‖z - x‖ < r → (t, s, z) ∈ R) →
      HasFDerivAt (φ t s) (φx t s x) x)
    (hbd : ∀ t s : ℝ, ∀ x : E, (t, s, x) ∈ R → ‖φx t s x‖ ≤ M)
    (hlip : ∀ t s : ℝ, ∀ x₁ x₂ : E, (t, s, x₁) ∈ R → (t, s, x₂) ∈ R →
      ‖φx t s x₁ - φx t s x₂‖ ≤ L * ‖x₁ - x₂‖) :
    IsVolterraUniformC1On φ φx R a b L M := by
  refine ⟨hφ, hpieces, hderiv, hbd, fun ε hε ↦ ⟨ε / L, div_pos hε hφ.lip_pos, ?_⟩⟩
  intro t s x₁ x₂ hx₁ hx₂ hlt
  calc ‖φx t s x₁ - φx t s x₂‖ ≤ L * ‖x₁ - x₂‖ := hlip t s x₁ x₂ hx₁ hx₂
  _ < L * (ε / L) := mul_lt_mul_of_pos_left hlt hφ.lip_pos
  _ = ε := mul_div_cancel₀ _ hφ.lip_pos.ne'

private lemma exists_mem_Ico_of_mem_Ico_sorted {a b : ℝ} {N : ℕ} {s : Fin (N + 2) → ℝ}
    (hs0 : s 0 = a) (hslast : s (Fin.last (N + 1)) = b) {t : ℝ} (ht : t ∈ Ico a b) :
    ∃ i : Fin (N + 1), t ∈ Ico (s i.castSucc) (s i.succ) := by
  classical
  let S : Finset (Fin (N + 2)) := Finset.univ.filter fun j ↦ s j ≤ t
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs0 ▸ ht.1⟩⟩
  set j := S.max' hS
  have hj : s j ≤ t := (Finset.mem_filter.mp (S.max'_mem hS)).2
  have hjlast : j ≠ Fin.last (N + 1) := fun h ↦ by rw [h, hslast] at hj; exact hj.not_gt ht.2
  refine ⟨j.castPred hjlast, by simpa only [Fin.castSucc_castPred] using hj, ?_⟩
  by_contra! hle
  have hlt : j < (j.castPred hjlast).succ := by
    simpa only [Fin.castSucc_castPred] using @Fin.castSucc_lt_succ (N + 1) (j.castPred hjlast)
  exact (S.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)).not_gt hlt

private lemma isVolterraUniformC1On_comp_strip_of_proper [ProperSpace E]
    {X : Type*} [TopologicalSpace X]
    {F : ℝ → ℝ → E → X → E} {Fx : ℝ → ℝ → E → X → (E →L[ℝ] E)}
    {ref : ℝ × ℝ → E} {U : Set X} (hU : IsClosed U) {u : ℝ → X}
    {t₀ t₁ γ₀ γ : ℝ} (ht : t₀ < t₁) (_hγ₀ : 0 < γ₀) (hγ : γ₀ < γ)
    (href : ContinuousOn ref (Icc t₀ t₁ ×ˢ Icc t₀ t₁))
    (hu : IsPiecewiseContinuousOn u t₀ t₁) (hu_mem : MapsTo u (Icc t₀ t₁) U)
    (hF : ContinuousOn (fun q : ℝ × ℝ × E × X ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2)
      {q | q.1 ∈ Icc t₀ t₁ ∧ q.2.1 ∈ Icc t₀ t₁ ∧
        ‖q.2.2.1 - ref (q.1, q.2.1)‖ < γ ∧ q.2.2.2 ∈ U})
    (hFx : ContinuousOn (fun q : ℝ × ℝ × E × X ↦ Fx q.1 q.2.1 q.2.2.1 q.2.2.2)
      {q | q.1 ∈ Icc t₀ t₁ ∧ q.2.1 ∈ Icc t₀ t₁ ∧
        ‖q.2.2.1 - ref (q.1, q.2.1)‖ < γ ∧ q.2.2.2 ∈ U})
    (hderiv : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, ∀ x : E,
      ‖x - ref (t, s)‖ < γ → ∀ v ∈ U, HasFDerivAt (fun y ↦ F t s y v) (Fx t s x v) x) :
    ∃ L > 0, ∃ M > 0,
      IsVolterraUniformC1On (fun t s x ↦ F t s x (u s)) (fun t s x ↦ Fx t s x (u s))
        {p | p.1 ∈ Icc t₀ t₁ ∧ p.2.1 ∈ Icc t₀ t₁ ∧ ‖p.2.2 - ref (p.1, p.2.1)‖ ≤ γ₀}
        t₀ t₁ L M := by
  let R : Set (ℝ × ℝ × E) :=
    {p | p.1 ∈ Icc t₀ t₁ ∧ p.2.1 ∈ Icc t₀ t₁ ∧ ‖p.2.2 - ref (p.1, p.2.1)‖ ≤ γ₀}
  have hR_comp : IsCompact R := isCompact_strip_aux href
  have hR_closed : IsClosed R := isClosed_strip_closed_aux href
  obtain ⟨N, s, g, hs_mono, hs0, hslast, hg_cont, hg_eq, hgb⟩ :=
    hu.exists_continuousExtension_pieces ht
  have hs_sub : ∀ i : Fin (N + 1), Icc (s i.castSucc) (s i.succ) ⊆ Icc t₀ t₁ := fun i r hr ↦
    ⟨hs0 ▸ (hs_mono.monotone (Fin.zero_le _) |>.trans hr.1),
      hr.2.trans (hslast ▸ hs_mono.monotone (Fin.le_last _))⟩
  have hg_memU : ∀ i : Fin (N + 1), ∀ r ∈ Icc (s i.castSucc) (s i.succ), g i r ∈ U := by
    intro i r hr
    rcases hr.2.eq_or_lt with rfl | hlt_r
    · have hlt_i : s i.castSucc < s i.succ := hs_mono Fin.castSucc_lt_succ
      have hne : (𝓝[<] s i.succ).NeBot := nhdsLT_neBot_of_exists_lt ⟨s i.castSucc, hlt_i⟩
      have hlim : Tendsto (g i) (𝓝[<] s i.succ) (𝓝 (g i (s i.succ))) :=
        ((hg_cont i _ (right_mem_Icc.mpr hlt_i.le)).tendsto).comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within id
            (tendsto_id.mono_left nhdsWithin_le_nhds) (by
              filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hlt_i),
                self_mem_nhdsWithin] with w hw1 hw2
              exact ⟨hw1.le, hw2.le⟩))
      have hev : ∀ᶠ w in 𝓝[<] s i.succ, g i w ∈ U := by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hlt_i), self_mem_nhdsWithin] with w hw1 hw2
        have hIco : w ∈ Ico (s i.castSucc) (s i.succ) := ⟨hw1.le, hw2⟩
        rw [hg_eq i hIco]
        exact hu_mem (hs_sub i (Ico_subset_Icc_self hIco))
      exact hU.mem_of_tendsto hlim hev
    · rw [hg_eq i ⟨hr.1, hlt_r⟩]
      exact hu_mem (hs_sub i hr)
  let R_i : Fin (N + 1) → Set (ℝ × ℝ × E) := fun i ↦
    {p ∈ R | p.2.1 ∈ Icc (s i.castSucc) (s i.succ)}
  have hR_i_comp : ∀ i, IsCompact (R_i i) := fun i ↦
    hR_comp.of_isClosed_subset (hR_closed.inter (isClosed_Icc.preimage continuous_snd.fst))
      fun _ (hp : _ ∈ R_i i) ↦ hp.1
  let Φ : Fin (N + 1) → ℝ × ℝ × E → E := fun i p ↦ F p.1 p.2.1 p.2.2 (g i p.2.1)
  let Φx : Fin (N + 1) → ℝ × ℝ × E → (E →L[ℝ] E) := fun i p ↦ Fx p.1 p.2.1 p.2.2 (g i p.2.1)
  have hmap_i : ∀ i : Fin (N + 1),
      ContinuousOn (fun p : ℝ × ℝ × E ↦ (p.1, p.2.1, p.2.2, g i p.2.1)) (R_i i) := fun i ↦
    continuous_fst.continuousOn.prodMk (continuous_snd.fst.continuousOn.prodMk
      (continuous_snd.snd.continuousOn.prodMk
        ((hg_cont i).comp continuous_snd.fst.continuousOn fun _ hp ↦ hp.2)))
  have hmaps_i : ∀ i : Fin (N + 1), MapsTo (fun p : ℝ × ℝ × E ↦ (p.1, p.2.1, p.2.2, g i p.2.1))
      (R_i i) {q | q.1 ∈ Icc t₀ t₁ ∧ q.2.1 ∈ Icc t₀ t₁ ∧
        ‖q.2.2.1 - ref (q.1, q.2.1)‖ < γ ∧ q.2.2.2 ∈ U} := fun i p hp ↦
    ⟨hp.1.1, hp.1.2.1, hp.1.2.2.trans_lt hγ, hg_memU i p.2.1 hp.2⟩
  have hΦ_cont : ∀ i, ContinuousOn (Φ i) (R_i i) := fun i ↦
    hF.comp (hmap_i i) (hmaps_i i)
  have hΦx_cont : ∀ i, ContinuousOn (Φx i) (R_i i) := fun i ↦
    hFx.comp (hmap_i i) (hmaps_i i)
  have hbdd_F : ∀ i, ∃ M_i : ℝ, 0 ≤ M_i ∧ ∀ p ∈ R_i i, ‖Φ i p‖ ≤ M_i := fun i ↦ by
    obtain ⟨B, hB⟩ :=
      ((hR_i_comp i).image_of_continuousOn (continuous_norm.comp_continuousOn (hΦ_cont i))).bddAbove
    exact ⟨max 0 B, le_max_left _ _, fun p hp ↦ (hB ⟨p, hp, rfl⟩).trans (le_max_right _ _)⟩
  have hbdd_Fx : ∀ i, ∃ K_i : ℝ, 0 ≤ K_i ∧ ∀ p ∈ R_i i, ‖Φx i p‖ ≤ K_i := fun i ↦ by
    obtain ⟨B, hB⟩ := ((hR_i_comp i).image_of_continuousOn
      (continuous_norm.comp_continuousOn (hΦx_cont i))).bddAbove
    exact ⟨max 0 B, le_max_left _ _, fun p hp ↦ (hB ⟨p, hp, rfl⟩).trans (le_max_right _ _)⟩
  choose MF hMF0 hMF using hbdd_F
  choose MFx hMFx0 hMFx using hbdd_Fx
  let M : ℝ := max 1 (max (Finset.univ.sup' Finset.univ_nonempty MF)
    (Finset.univ.sup' Finset.univ_nonempty MFx))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hF_bd : ∀ t s' : ℝ, ∀ x : E, (t, s', x) ∈ R → ‖F t s' x (u s')‖ ≤ M := by
    intro t r x hp
    rcases hp.2.1.2.eq_or_lt with hrt₁ | hrt₁
    · have hslast' : s (Fin.last N).succ = t₁ := by simpa [Fin.succ_last] using hslast
      change r = t₁ at hrt₁
      have hmem : (t, t₁, x) ∈ R_i (Fin.last N) :=
        ⟨hrt₁ ▸ hp, by
          rw [hslast']
          exact right_mem_Icc.mpr (hslast' ▸ (hs_mono (Fin.castSucc_lt_succ (i := Fin.last N))).le)⟩
      have heq_last : Φ (Fin.last N) (t, t₁, x) = F t t₁ x (u t₁) := by simp [Φ, hgb]
      rw [hrt₁, ← heq_last]
      exact (hMF (Fin.last N) _ hmem).trans (le_trans (Finset.le_sup' MF (Finset.mem_univ _))
        (le_trans (le_max_left _ _) (le_max_right _ _)))
    · obtain ⟨i, hi⟩ := exists_mem_Ico_of_mem_Ico_sorted hs0 hslast ⟨hp.2.1.1, hrt₁⟩
      have hmem : (t, r, x) ∈ R_i i := ⟨hp, Ico_subset_Icc_self hi⟩
      have heq_i : Φ i (t, r, x) = F t r x (u r) := by simp [Φ, hg_eq i hi]
      rw [← heq_i]
      exact (hMF i _ hmem).trans (le_trans (Finset.le_sup' MF (Finset.mem_univ i))
        (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hFx_bd : ∀ t s' : ℝ, ∀ x : E, (t, s', x) ∈ R → ‖Fx t s' x (u s')‖ ≤ M := by
    intro t r x hp
    rcases hp.2.1.2.eq_or_lt with hrt₁ | hrt₁
    · have hslast' : s (Fin.last N).succ = t₁ := by simpa [Fin.succ_last] using hslast
      change r = t₁ at hrt₁
      have hmem : (t, t₁, x) ∈ R_i (Fin.last N) :=
        ⟨hrt₁ ▸ hp, by
          rw [hslast']
          exact right_mem_Icc.mpr (hslast' ▸ (hs_mono (Fin.castSucc_lt_succ (i := Fin.last N))).le)⟩
      have heq_last : Φx (Fin.last N) (t, t₁, x) = Fx t t₁ x (u t₁) := by simp [Φx, hgb]
      rw [hrt₁, ← heq_last]
      exact (hMFx (Fin.last N) _ hmem).trans (le_trans (Finset.le_sup' MFx (Finset.mem_univ _))
        (le_trans (le_max_right _ _) (le_max_right _ _)))
    · obtain ⟨i, hi⟩ := exists_mem_Ico_of_mem_Ico_sorted hs0 hslast ⟨hp.2.1.1, hrt₁⟩
      have hmem : (t, r, x) ∈ R_i i := ⟨hp, Ico_subset_Icc_self hi⟩
      have heq_i : Φx i (t, r, x) = Fx t r x (u r) := by simp [Φx, hg_eq i hi]
      rw [← heq_i]
      exact (hMFx i _ hmem).trans (le_trans (Finset.le_sup' MFx (Finset.mem_univ i))
        (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hF_lip : ∀ t s' : ℝ, ∀ x₁ x₂ : E, (t, s', x₁) ∈ R → (t, s', x₂) ∈ R →
      ‖F t s' x₁ (u s') - F t s' x₂ (u s')‖ ≤ M * ‖x₁ - x₂‖ := by
    intro t r x₁ x₂ hx₁ hx₂
    have hconv : Convex ℝ (Metric.closedBall (ref (t, r)) γ₀) := convex_closedBall _ _
    have hx₂' : x₂ ∈ Metric.closedBall (ref (t, r)) γ₀ := mem_closedBall_iff_norm.mpr hx₂.2.2
    have hx₁' : x₁ ∈ Metric.closedBall (ref (t, r)) γ₀ := mem_closedBall_iff_norm.mpr hx₁.2.2
    refine hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun y ↦ F t r y (u r)) (f' := fun y ↦ Fx t r y (u r))
      (fun z hz ↦ ?_) (fun z hz ↦ ?_) hx₂' hx₁'
    · have hzR : (t, r, z) ∈ R := ⟨hx₁.1, hx₁.2.1, mem_closedBall_iff_norm.mp hz⟩
      exact (hderiv t hx₁.1 r hx₁.2.1 z (hzR.2.2.trans_lt hγ) (u r)
        (hu_mem hx₁.2.1)).hasFDerivWithinAt
    · exact hFx_bd t r z ⟨hx₁.1, hx₁.2.1, mem_closedBall_iff_norm.mp hz⟩
  have hFx_unif : ∀ ε > 0, ∃ δ > 0, ∀ t s' : ℝ, ∀ x₁ x₂ : E,
      (t, s', x₁) ∈ R → (t, s', x₂) ∈ R → ‖x₁ - x₂‖ < δ →
      ‖Fx t s' x₁ (u s') - Fx t s' x₂ (u s')‖ < ε := by
    intro ε hε
    have hunif_i : ∀ i : Fin (N + 1), ∃ δ > 0,
        ∀ p ∈ R_i i, ∀ q ∈ R_i i, dist p q < δ → dist (Φx i p) (Φx i q) < ε := fun i ↦
      Metric.uniformContinuousOn_iff.mp ((hR_i_comp i).uniformContinuousOn_of_continuous
        (hΦx_cont i)) ε hε
    choose δ hδ0 hδ using hunif_i
    refine ⟨Finset.univ.inf' Finset.univ_nonempty δ,
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hδ0 i,
      fun t r x₁ x₂ hx₁ hx₂ hdist ↦ ?_⟩
    have hprod_dist : ∀ i, dist (t, r, x₁) (t, r, x₂) < δ i := fun i ↦ by
      have h1 : dist (t, r, x₁) (t, r, x₂) = ‖x₁ - x₂‖ := by simp [dist_eq_norm]
      rw [h1]
      exact hdist.trans_le (Finset.inf'_le δ (Finset.mem_univ i))
    rcases hx₁.2.1.2.eq_or_lt with hrt₁ | hrt₁
    · have hslast' : s (Fin.last N).succ = t₁ := by simpa [Fin.succ_last] using hslast
      change r = t₁ at hrt₁
      have hmem1 : (t, t₁, x₁) ∈ R_i (Fin.last N) :=
        ⟨hrt₁ ▸ hx₁, by
          rw [hslast']
          exact right_mem_Icc.mpr (hslast' ▸ (hs_mono (Fin.castSucc_lt_succ (i := Fin.last N))).le)⟩
      have hmem2 : (t, t₁, x₂) ∈ R_i (Fin.last N) :=
        ⟨hrt₁ ▸ hx₂, by
          rw [hslast']
          exact right_mem_Icc.mpr (hslast' ▸ (hs_mono (Fin.castSucc_lt_succ (i := Fin.last N))).le)⟩
      have heq1 : Φx (Fin.last N) (t, t₁, x₁) = Fx t t₁ x₁ (u t₁) := by simp [Φx, hgb]
      have heq2 : Φx (Fin.last N) (t, t₁, x₂) = Fx t t₁ x₂ (u t₁) := by simp [Φx, hgb]
      rw [hrt₁, ← heq1, ← heq2, ← dist_eq_norm]
      exact hδ (Fin.last N) _ hmem1 _ hmem2 (hrt₁ ▸ hprod_dist (Fin.last N))
    · obtain ⟨i, hi⟩ := exists_mem_Ico_of_mem_Ico_sorted hs0 hslast ⟨hx₁.2.1.1, hrt₁⟩
      have hmem1 : (t, r, x₁) ∈ R_i i := ⟨hx₁, Ico_subset_Icc_self hi⟩
      have hmem2 : (t, r, x₂) ∈ R_i i := ⟨hx₂, Ico_subset_Icc_self hi⟩
      have heq1 : Φx i (t, r, x₁) = Fx t r x₁ (u r) := by simp [Φx, hg_eq i hi]
      have heq2 : Φx i (t, r, x₂) = Fx t r x₂ (u r) := by simp [Φx, hg_eq i hi]
      rw [← heq1, ← heq2, ← dist_eq_norm]
      exact hδ i _ hmem1 _ hmem2 (hprod_dist i)
  refine ⟨M, hM_pos, M, hM_pos, ⟨ht, hM_pos, hM_pos,
    ⟨N, s, Φ, hs_mono, hs0, hslast, hΦ_cont,
      fun i p hp hmem ↦ by dsimp [Φ]; rw [hg_eq i hmem],
      fun t x hx ↦ by dsimp [Φ]; rw [hgb]⟩,
    hF_lip, hF_bd⟩,
    ⟨N, s, Φx, hs_mono, hs0, hslast, hΦx_cont,
      fun i p hp hmem ↦ by dsimp [Φx]; rw [hg_eq i hmem],
      fun t x hx ↦ by dsimp [Φx]; rw [hgb]⟩,
    fun t r x ⟨r₀, hr₀, hball⟩ ↦ by
      have hxR : (t, r, x) ∈ R := hball x (by simp [hr₀])
      exact hderiv t hxR.1 r hxR.2.1 x (hxR.2.2.trans_lt hγ) (u r) (hu_mem hxR.2.1),
    hFx_bd, hFx_unif⟩

/-- **`[ProperSpace E]` bridge on `volterraStripS` (closed control set `U`)**: continuous
`F, Fx` in `(t, s, x, u)` with Fréchet derivative `Fx` in `x` on `‖x - x_ref s‖ < γ` composed with
`u ∈ PC([t₀, t₁], U)` satisfy `IsVolterraUniformC1On` on `volterraStripS x_ref t₀ t₁ γ₀` for any
`0 < γ₀ < γ`. -/
theorem isVolterraUniformC1On_comp_of_proper_of_isClosed [ProperSpace E]
    {X : Type*} [TopologicalSpace X]
    {F : ℝ → ℝ → E → X → E} {Fx : ℝ → ℝ → E → X → (E →L[ℝ] E)}
    {x_ref : ℝ → E} {U : Set X} (hU : IsClosed U) {u : ℝ → X}
    {t₀ t₁ γ₀ γ : ℝ} (ht : t₀ < t₁) (hγ₀ : 0 < γ₀) (hγ : γ₀ < γ)
    (hx_ref : ContinuousOn x_ref (Icc t₀ t₁))
    (hu : IsPiecewiseContinuousOn u t₀ t₁) (hu_mem : MapsTo u (Icc t₀ t₁) U)
    (hF : ContinuousOn (fun q : ℝ × ℝ × E × X ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2)
      {q | q.1 ∈ Icc t₀ t₁ ∧ q.2.1 ∈ Icc t₀ t₁ ∧
        ‖q.2.2.1 - x_ref q.2.1‖ < γ ∧ q.2.2.2 ∈ U})
    (hFx : ContinuousOn (fun q : ℝ × ℝ × E × X ↦ Fx q.1 q.2.1 q.2.2.1 q.2.2.2)
      {q | q.1 ∈ Icc t₀ t₁ ∧ q.2.1 ∈ Icc t₀ t₁ ∧
        ‖q.2.2.1 - x_ref q.2.1‖ < γ ∧ q.2.2.2 ∈ U})
    (hderiv : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, ∀ x : E,
      ‖x - x_ref s‖ < γ → ∀ v ∈ U, HasFDerivAt (fun y ↦ F t s y v) (Fx t s x v) x) :
    ∃ L > 0, ∃ M > 0,
      IsVolterraUniformC1On (fun t s x ↦ F t s x (u s)) (fun t s x ↦ Fx t s x (u s))
        (volterraStripS x_ref t₀ t₁ γ₀) t₀ t₁ L M :=
  isVolterraUniformC1On_comp_strip_of_proper (ref := fun q ↦ x_ref q.2) hU ht hγ₀ hγ
    (hx_ref.comp continuous_snd.continuousOn fun _ hq ↦ hq.2) hu hu_mem hF hFx hderiv

/-- **`[ProperSpace E]` bridge on `volterraStripS`**: continuous `F, Fx` in `(t, s, x, u)` with
Fréchet derivative `Fx` in `x` on `‖x - x_ref s‖ < γ` composed with `u ∈ PC([t₀, t₁], X)` satisfy
`IsVolterraUniformC1On` on `volterraStripS x_ref t₀ t₁ γ₀` for any `0 < γ₀ < γ`. -/
theorem isVolterraUniformC1On_comp_of_proper [ProperSpace E]
    {X : Type*} [TopologicalSpace X]
    {F : ℝ → ℝ → E → X → E} {Fx : ℝ → ℝ → E → X → (E →L[ℝ] E)}
    {x_ref : ℝ → E} {u : ℝ → X} {t₀ t₁ γ₀ γ : ℝ} (ht : t₀ < t₁) (hγ₀ : 0 < γ₀) (hγ : γ₀ < γ)
    (hx_ref : ContinuousOn x_ref (Icc t₀ t₁)) (hu : IsPiecewiseContinuousOn u t₀ t₁)
    (hF : ContinuousOn (fun q : ℝ × ℝ × E × X ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2)
      {q | q.1 ∈ Icc t₀ t₁ ∧ q.2.1 ∈ Icc t₀ t₁ ∧ ‖q.2.2.1 - x_ref q.2.1‖ < γ})
    (hFx : ContinuousOn (fun q : ℝ × ℝ × E × X ↦ Fx q.1 q.2.1 q.2.2.1 q.2.2.2)
      {q | q.1 ∈ Icc t₀ t₁ ∧ q.2.1 ∈ Icc t₀ t₁ ∧ ‖q.2.2.1 - x_ref q.2.1‖ < γ})
    (hderiv : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, ∀ x : E,
      ‖x - x_ref s‖ < γ → ∀ v : X, HasFDerivAt (fun y ↦ F t s y v) (Fx t s x v) x) :
    ∃ L > 0, ∃ M > 0,
      IsVolterraUniformC1On (fun t s x ↦ F t s x (u s)) (fun t s x ↦ Fx t s x (u s))
        (volterraStripS x_ref t₀ t₁ γ₀) t₀ t₁ L M :=
  isVolterraUniformC1On_comp_of_proper_of_isClosed isClosed_univ ht hγ₀ hγ hx_ref hu
    (fun _ _ ↦ trivial) (by simpa using hF) (by simpa using hFx) fun t ht s hs x hx v _ ↦
      hderiv t ht s hs x hx v

/-- **`[ProperSpace E]` bridge on `volterraStripT` (closed control set `U`)**: continuous
`F, Fx` in `(t, s, x, u)` with Fréchet derivative `Fx` in `x` on `‖x - x_ref t‖ < γ` composed with
`u ∈ PC([t₀, t₁], U)` satisfy `IsVolterraUniformC1On` on `volterraStripT x_ref t₀ t₁ γ₀` for any
`0 < γ₀ < γ`. -/
theorem isVolterraUniformC1On_comp_stripT_of_proper_of_isClosed [ProperSpace E]
    {X : Type*} [TopologicalSpace X]
    {F : ℝ → ℝ → E → X → E} {Fx : ℝ → ℝ → E → X → (E →L[ℝ] E)}
    {x_ref : ℝ → E} {U : Set X} (hU : IsClosed U) {u : ℝ → X}
    {t₀ t₁ γ₀ γ : ℝ} (ht : t₀ < t₁) (hγ₀ : 0 < γ₀) (hγ : γ₀ < γ)
    (hx_ref : ContinuousOn x_ref (Icc t₀ t₁))
    (hu : IsPiecewiseContinuousOn u t₀ t₁) (hu_mem : MapsTo u (Icc t₀ t₁) U)
    (hF : ContinuousOn (fun q : ℝ × ℝ × E × X ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2)
      {q | q.1 ∈ Icc t₀ t₁ ∧ q.2.1 ∈ Icc t₀ t₁ ∧
        ‖q.2.2.1 - x_ref q.1‖ < γ ∧ q.2.2.2 ∈ U})
    (hFx : ContinuousOn (fun q : ℝ × ℝ × E × X ↦ Fx q.1 q.2.1 q.2.2.1 q.2.2.2)
      {q | q.1 ∈ Icc t₀ t₁ ∧ q.2.1 ∈ Icc t₀ t₁ ∧
        ‖q.2.2.1 - x_ref q.1‖ < γ ∧ q.2.2.2 ∈ U})
    (hderiv : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, ∀ x : E,
      ‖x - x_ref t‖ < γ → ∀ v ∈ U, HasFDerivAt (fun y ↦ F t s y v) (Fx t s x v) x) :
    ∃ L > 0, ∃ M > 0,
      IsVolterraUniformC1On (fun t s x ↦ F t s x (u s)) (fun t s x ↦ Fx t s x (u s))
        (volterraStripT x_ref t₀ t₁ γ₀) t₀ t₁ L M :=
  isVolterraUniformC1On_comp_strip_of_proper (ref := fun q ↦ x_ref q.1) hU ht hγ₀ hγ
    (hx_ref.comp continuous_fst.continuousOn fun _ hq ↦ hq.1) hu hu_mem hF hFx hderiv

/-- **`[ProperSpace E]` bridge on `volterraStripT`**: continuous `F, Fx` in `(t, s, x, u)` with
Fréchet derivative `Fx` in `x` on `‖x - x_ref t‖ < γ` composed with `u ∈ PC([t₀, t₁], X)` satisfy
`IsVolterraUniformC1On` on `volterraStripT x_ref t₀ t₁ γ₀` for any `0 < γ₀ < γ`. -/
theorem isVolterraUniformC1On_comp_stripT_of_proper [ProperSpace E]
    {X : Type*} [TopologicalSpace X]
    {F : ℝ → ℝ → E → X → E} {Fx : ℝ → ℝ → E → X → (E →L[ℝ] E)}
    {x_ref : ℝ → E} {u : ℝ → X} {t₀ t₁ γ₀ γ : ℝ} (ht : t₀ < t₁) (hγ₀ : 0 < γ₀) (hγ : γ₀ < γ)
    (hx_ref : ContinuousOn x_ref (Icc t₀ t₁)) (hu : IsPiecewiseContinuousOn u t₀ t₁)
    (hF : ContinuousOn (fun q : ℝ × ℝ × E × X ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2)
      {q | q.1 ∈ Icc t₀ t₁ ∧ q.2.1 ∈ Icc t₀ t₁ ∧ ‖q.2.2.1 - x_ref q.1‖ < γ})
    (hFx : ContinuousOn (fun q : ℝ × ℝ × E × X ↦ Fx q.1 q.2.1 q.2.2.1 q.2.2.2)
      {q | q.1 ∈ Icc t₀ t₁ ∧ q.2.1 ∈ Icc t₀ t₁ ∧ ‖q.2.2.1 - x_ref q.1‖ < γ})
    (hderiv : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, ∀ x : E,
      ‖x - x_ref t‖ < γ → ∀ v : X, HasFDerivAt (fun y ↦ F t s y v) (Fx t s x v) x) :
    ∃ L > 0, ∃ M > 0,
      IsVolterraUniformC1On (fun t s x ↦ F t s x (u s)) (fun t s x ↦ Fx t s x (u s))
        (volterraStripT x_ref t₀ t₁ γ₀) t₀ t₁ L M :=
  isVolterraUniformC1On_comp_stripT_of_proper_of_isClosed isClosed_univ ht hγ₀ hγ hx_ref hu
    (fun _ _ ↦ trivial) (by simpa using hF) (by simpa using hFx) fun t ht s hs x hx v _ ↦
      hderiv t ht s hs x hx v

end KernelPredicates

/-! ### Subinterval Kernel Restrictions, Volterra Integral Continuity, and Gronwall -/

section SubintervalAndGronwall

variable {E : Type*} [NormedAddCommGroup E]

/-- For fixed `t ∈ [c, d]`, a kernel `ψ ∈ IsContInTPiecewiseContInS ψ c d` has `s ↦ ψ t s`
interval-integrable on `c..d`. -/
theorem IsContInTPiecewiseContInS.intervalIntegrable_snd {ψ : ℝ → ℝ → E} {c d : ℝ}
    (hψ : IsContInTPiecewiseContInS ψ c d) {t : ℝ} (ht : t ∈ Icc c d) :
    IntervalIntegrable (ψ t) volume c d :=
  (hψ.isPiecewiseContinuousOn_snd ht).intervalIntegrable hψ.lt.le

/-- For any kernel `ψ ∈ IsContInTPiecewiseContInS ψ c d` into a Banach space `E` and any
`τ ∈ [c, d]`, `t ↦ ∫ s in τ..t, ψ t s` is continuous on `[c, d]`. -/
theorem IsContInTPiecewiseContInS.continuousOn_volterraIntegral_kernel [NormedSpace ℝ E]
    {ψ : ℝ → ℝ → E} {c d τ : ℝ} (hψ : IsContInTPiecewiseContInS ψ c d) (hτ : τ ∈ Icc c d) :
    ContinuousOn (fun t ↦ ∫ s in τ..t, ψ t s) (Icc c d) := by
  obtain ⟨M, hM0, hM⟩ := hψ.exists_norm_le
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  have hlen : 0 < d - c := sub_pos.mpr hψ.lt
  let ε₁ : ℝ := ε / (2 * (d - c))
  obtain ⟨δ₁, hδ₁, hδ₁_bound⟩ := hψ.uniform_equicontinuous_fst ε₁ (by positivity)
  let δ₂ : ℝ := ε / (2 * (M + 1))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ (by positivity), fun t' ht' hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist
  have hint_t := hψ.intervalIntegrable_snd ht
  have hint_t' := hψ.intervalIntegrable_snd ht'
  have hsub : (∫ s in τ..t', ψ t' s) - ∫ s in τ..t, ψ t s =
      (∫ s in τ..t', (ψ t' s - ψ t s)) + ∫ s in t..t', ψ t s := by
    have h1 := hint_t'.mono_set (uIcc_subset_uIcc (uIcc_of_le hψ.lt.le ▸ hτ)
      (uIcc_of_le hψ.lt.le ▸ ht'))
    have h2 := hint_t.mono_set (uIcc_subset_uIcc (uIcc_of_le hψ.lt.le ▸ hτ)
      (uIcc_of_le hψ.lt.le ▸ ht'))
    have h3 := hint_t.mono_set (uIcc_subset_uIcc (uIcc_of_le hψ.lt.le ▸ hτ)
      (uIcc_of_le hψ.lt.le ▸ ht))
    have h4 := hint_t.mono_set (uIcc_subset_uIcc (uIcc_of_le hψ.lt.le ▸ ht)
      (uIcc_of_le hψ.lt.le ▸ ht'))
    have h34 := intervalIntegral.integral_add_adjacent_intervals h3 h4
    rw [intervalIntegral.integral_sub h1 h2, eq_sub_of_add_eq' h34, sub_add_sub_cancel]
  have hbound1 : ‖∫ s in τ..t', (ψ t' s - ψ t s)‖ ≤ ε₁ * |t' - τ| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    have hs_Icc : s ∈ Icc c d :=
      (uIcc_of_le hψ.lt.le ▸ uIcc_subset_uIcc (uIcc_of_le hψ.lt.le ▸ hτ)
        (uIcc_of_le hψ.lt.le ▸ ht')) (uIoc_subset_uIcc hs)
    rw [← dist_eq_norm]
    exact (hδ₁_bound t ht t' ht' (hdist.trans_le (min_le_left _ _)) s hs_Icc).le
  have hlen_le : |t' - τ| ≤ d - c :=
    abs_sub_le_iff.mpr ⟨by linarith [ht'.2, hτ.1], by linarith [hτ.2, ht'.1]⟩
  have hterm1 : ‖∫ s in τ..t', (ψ t' s - ψ t s)‖ ≤ ε / 2 :=
    hbound1.trans (calc ε₁ * |t' - τ| ≤ ε₁ * (d - c) :=
        mul_le_mul_of_nonneg_left hlen_le (by positivity)
      _ = ε / 2 := by dsimp [ε₁]; field_simp [hlen.ne'])
  have hbound2 : ‖∫ s in t..t', ψ t s‖ ≤ M * |t' - t| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    have hs_Icc : s ∈ Icc c d :=
      (uIcc_of_le hψ.lt.le ▸ uIcc_subset_uIcc (uIcc_of_le hψ.lt.le ▸ ht)
        (uIcc_of_le hψ.lt.le ▸ ht')) (uIoc_subset_uIcc hs)
    exact hM t ht s hs_Icc
  have hterm2 : ‖∫ s in t..t', ψ t s‖ < ε / 2 := by
    refine hbound2.trans_lt ?_
    have h1 : |t' - t| < δ₂ := hdist.trans_le (min_le_right _ _)
    calc M * |t' - t| ≤ (M + 1) * |t' - t| :=
          mul_le_mul_of_nonneg_right (lt_add_one _).le (abs_nonneg _)
      _ < (M + 1) * δ₂ := mul_lt_mul_of_pos_left h1 (by positivity)
      _ = ε / 2 := by dsimp [δ₂]; field_simp [(by positivity : 0 < M + 1)]
  rw [dist_eq_norm, hsub]
  exact (norm_add_le _ _).trans_lt (by linarith)


private lemma isContInTPiecewiseContInS_comp_of_pieces {F : Type*} [TopologicalSpace F]
    {ψ : ℝ → ℝ → E → F} {R : Set (ℝ × ℝ × E)} {a b c₁ d₁ c₂ d₂ : ℝ}
    (hcd₂ : c₂ < d₂) (hsub₂ : Icc c₂ d₂ ⊆ Icc a b)
    {N : ℕ} {s : Fin (N + 2) → ℝ} {Ψ : Fin (N + 1) → ℝ × ℝ × E → F}
    (hs0 : s 0 = a) (hslast : s (Fin.last (N + 1)) = b)
    (hcont : ∀ i, ContinuousOn (Ψ i) {p ∈ R | p.2.1 ∈ Icc (s i.castSucc) (s i.succ)})
    (heq : ∀ i, ∀ p ∈ R, p.2.1 ∈ Ico (s i.castSucc) (s i.succ) → Ψ i p = ψ p.1 p.2.1 p.2.2)
    {y : ℝ → E} (hy : ContinuousOn y (Icc c₂ d₂))
    (hyR : ∀ t ∈ Icc c₁ d₁, ∀ r ∈ Icc c₂ d₂, (t, r, y r) ∈ R) :
    ∃ (M : ℕ) (τ : Fin (M + 2) → ℝ) (A_ext : Fin (M + 1) → ℝ × ℝ → F)
      (i_last : Fin (N + 1)),
      StrictMono τ ∧ τ 0 = c₂ ∧ τ (Fin.last (M + 1)) = d₂ ∧
      d₂ ∈ Ioc (s i_last.castSucc) (s i_last.succ) ∧
      (∀ j : Fin (M + 1), ContinuousOn (A_ext j)
        (Icc c₁ d₁ ×ˢ Icc (τ j.castSucc) (τ j.succ))) ∧
      (∀ j : Fin (M + 1), EqOn (A_ext j) (fun p : ℝ × ℝ ↦ ψ p.1 p.2 (y p.2))
        (Icc c₁ d₁ ×ˢ Ico (τ j.castSucc) (τ j.succ))) ∧
      (∀ t ∈ Icc c₁ d₁, A_ext (Fin.last M) (t, d₂) = Ψ i_last (t, d₂, y d₂)) := by
  classical
  let S_in : Finset ℝ := (Finset.univ.image s).filter (· ∈ Ioo c₂ d₂)
  let T : Finset ℝ := insert c₂ (insert d₂ S_in)
  have hc₂T : c₂ ∈ T := Finset.mem_insert_self _ _
  have hd₂T : d₂ ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hT_sub : (T : Set ℝ) ⊆ Icc c₂ d₂ := fun x hx ↦ by
    simp only [T, S_in, Finset.coe_insert, Finset.coe_filter, mem_insert_iff, mem_ofPred_eq] at hx
    rcases hx with rfl | rfl | ⟨_, hmem⟩
    · exact left_mem_Icc.mpr hcd₂.le
    · exact right_mem_Icc.mpr hcd₂.le
    · exact Ioo_subset_Icc_self hmem
  have hcard : 2 ≤ T.card := by
    have hsub : {c₂, d₂} ⊆ T := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    simpa [hcd₂.ne] using Finset.card_le_card hsub
  let M : ℕ := T.card - 2
  have hTM : T.card = M + 2 := by omega
  let τ : Fin (M + 2) → ℝ := T.orderEmbOfFin hTM
  have hτ_mono : StrictMono τ := fun _ _ hij ↦ (T.orderEmbOfFin hTM).strictMono hij
  have hτ_mem (k : Fin (M + 2)) : τ k ∈ T := Finset.orderEmbOfFin_mem T hTM k
  have hτ_range : range τ = (T : Set ℝ) := T.range_orderEmbOfFin hTM
  have hτ0 : τ 0 = c₂ := le_antisymm
    (by obtain ⟨k, hk⟩ := (hτ_range ▸ hc₂T : c₂ ∈ range τ)
        exact hk ▸ hτ_mono.monotone (Fin.zero_le k))
    (hT_sub (hτ_mem 0)).1
  have hτlast : τ (Fin.last (M + 1)) = d₂ := le_antisymm (hT_sub (hτ_mem _)).2
    (by obtain ⟨k, hk⟩ := (hτ_range ▸ hd₂T : d₂ ∈ range τ)
        exact hk ▸ hτ_mono.monotone (Fin.le_last k))
  have hsub_τ : ∀ j : Fin (M + 1), Icc (τ j.castSucc) (τ j.succ) ⊆ Icc c₂ d₂ := fun j _ hr ↦
    ⟨(hT_sub (hτ_mem j.castSucc)).1.trans hr.1, hr.2.trans (hT_sub (hτ_mem j.succ)).2⟩
  have hpiece_idx : ∀ j : Fin (M + 1), ∃ i : Fin (N + 1),
      Icc (τ j.castSucc) (τ j.succ) ⊆ Icc (s i.castSucc) (s i.succ) ∧
      Ico (τ j.castSucc) (τ j.succ) ⊆ Ico (s i.castSucc) (s i.succ) := by
    intro j
    have hlt_j : τ j.castSucc < τ j.succ := hτ_mono Fin.castSucc_lt_succ
    have hmem_ab : τ j.castSucc ∈ Ico a b := by
      have hsub_j := hsub_τ j (left_mem_Icc.mpr hlt_j.le)
      exact ⟨(hsub₂ hsub_j).1, (hlt_j.trans_le (hT_sub (hτ_mem j.succ)).2).trans_le
        (hsub₂ (right_mem_Icc.mpr hcd₂.le)).2⟩
    obtain ⟨i, hi⟩ := exists_mem_Ico_of_mem_Ico_sorted hs0 hslast hmem_ab
    have hle_succ : τ j.succ ≤ s i.succ := by
      by_contra! hgt
      have hs_Ioo : s i.succ ∈ Ioo c₂ d₂ :=
        ⟨(hT_sub (hτ_mem j.castSucc)).1.trans_lt hi.2,
          hgt.trans_le (hT_sub (hτ_mem j.succ)).2⟩
      have hs_T : s i.succ ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hs_Ioo⟩))
      obtain ⟨k, hk⟩ := (hτ_range ▸ hs_T : s i.succ ∈ range τ)
      have h1 : j.castSucc < k := hτ_mono.lt_iff_lt.mp (hk ▸ hi.2)
      have h2 : k < j.succ := hτ_mono.lt_iff_lt.mp (hk ▸ hgt)
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1 h2; omega
    refine ⟨i, fun r hr ↦ ⟨hi.1.trans hr.1, hr.2.trans hle_succ⟩,
      fun r hr ↦ ⟨hi.1.trans hr.1, hr.2.trans_le hle_succ⟩⟩
  choose idx hidx_Icc hidx_Ico using hpiece_idx
  let i_last : Fin (N + 1) := idx (Fin.last M)
  have hτlast' : τ (Fin.last M).succ = d₂ := by simpa [Fin.succ_last] using hτlast
  have hi_last : d₂ ∈ Ioc (s i_last.castSucc) (s i_last.succ) := by
    have hlt_last : τ (Fin.last M).castSucc < d₂ :=
      hτlast' ▸ hτ_mono Fin.castSucc_lt_succ
    have h1 := hidx_Ico (Fin.last M) ⟨le_rfl, hτlast'.symm ▸ hlt_last⟩
    have h2 := hidx_Icc (Fin.last M) ⟨hlt_last.le, hτlast'.ge⟩
    exact ⟨h1.1.trans_lt hlt_last, h2.2⟩
  let A_ext : Fin (M + 1) → ℝ × ℝ → F := fun j p ↦ Ψ (idx j) (p.1, p.2, y p.2)
  refine ⟨M, τ, A_ext, i_last, hτ_mono, hτ0, hτlast, hi_last, fun j ↦ ?_, fun j p hp ↦ ?_, ?_⟩
  · refine (hcont (idx j)).comp
      (continuous_fst.continuousOn.prodMk (continuous_snd.continuousOn.prodMk
        ((hy.comp continuous_snd.continuousOn fun _ hp ↦ hsub_τ j hp.2))))
      fun p hp ↦ ⟨hyR p.1 hp.1 p.2 (hsub_τ j hp.2), hidx_Icc j hp.2⟩
  · have hmem_R : (p.1, p.2, y p.2) ∈ R := hyR p.1 hp.1 p.2 (hsub_τ j (Ico_subset_Icc_self hp.2))
    exact heq (idx j) (p.1, p.2, y p.2) hmem_R (hidx_Ico j hp.2)
  · intro t _; dsimp only [A_ext, i_last]

private lemma isContInTPiecewiseContInS_subinterval_of_pieces {F : Type*} [TopologicalSpace F]
    {ψ : ℝ → ℝ → E → F} {R : Set (ℝ × ℝ × E)} {a b c d : ℝ}
    (hcd : c < d) (hsub : Icc c d ⊆ Icc a b)
    {N : ℕ} {s : Fin (N + 2) → ℝ} {Ψ : Fin (N + 1) → ℝ × ℝ × E → F}
    (hs0 : s 0 = a) (hslast : s (Fin.last (N + 1)) = b)
    (hcont : ∀ i, ContinuousOn (Ψ i) {p ∈ R | p.2.1 ∈ Icc (s i.castSucc) (s i.succ)})
    (heq : ∀ i, ∀ p ∈ R, p.2.1 ∈ Ico (s i.castSucc) (s i.succ) → Ψ i p = ψ p.1 p.2.1 p.2.2)
    {y : ℝ → E} (hy : ContinuousOn y (Icc c d))
    (hyR : ∀ t ∈ Icc c d, ∀ r ∈ Icc c d, (t, r, y r) ∈ R) :
    ∃ i_last : Fin (N + 1), d ∈ Ioc (s i_last.castSucc) (s i_last.succ) ∧
      IsContInTPiecewiseContInS
        (fun t r ↦ if r < d then ψ t r (y r) else Ψ i_last (t, d, y d)) c d := by
  obtain ⟨M, τ, A_ext, i_last, hτ_mono, hτ0, hτlast, hi_last, hA_cont, hA_eq, hA_last⟩ :=
    isContInTPiecewiseContInS_comp_of_pieces hcd hsub hs0 hslast hcont heq hy hyR
  refine ⟨i_last, hi_last, M, τ, A_ext, hτ_mono, hτ0, hτlast, hA_cont, fun j p hp ↦ ?_,
    fun t ht ↦ ?_⟩
  · have hpd : p.2 < d := hp.2.2.trans_le (hτlast ▸ hτ_mono.monotone (Fin.le_last _))
    rw [hA_eq j hp]
    exact (ite_eq_left hpd).symm
  · dsimp only
    rw [hA_last t ht, ite_eq_right (lt_irrefl d)]

/-- For any `c ≤ d` with `[c, d] ⊆ [a, b]`, continuous `y` on `[c, d]` staying in `R`, and
`t ∈ [c, d]`, `s ↦ φ t s (y s)` is interval-integrable on `c..d`. -/
theorem IsVolterraLipschitzOn.intervalIntegrable_comp {φ : ℝ → ℝ → E → E}
    {R : Set (ℝ × ℝ × E)} {a b L M c d : ℝ} (hφ : IsVolterraLipschitzOn φ R a b L M)
    (hcd : c ≤ d) (hsub : Icc c d ⊆ Icc a b) {y : ℝ → E} (hy : ContinuousOn y (Icc c d))
    (hyR : ∀ t ∈ Icc c d, ∀ s ∈ Icc c d, (t, s, y s) ∈ R) {t : ℝ} (ht : t ∈ Icc c d) :
    IntervalIntegrable (fun s ↦ φ t s (y s)) volume c d := by
  rcases hcd.eq_or_lt with rfl | hcd_lt
  · exact IntervalIntegrable.refl
  obtain ⟨_, _, _, ⟨N, s, Φ, _, hs0, hslast, hcont, heq, _⟩, _⟩ := hφ
  obtain ⟨i_last, _, hψ⟩ := isContInTPiecewiseContInS_subinterval_of_pieces hcd_lt hsub
    hs0 hslast hcont heq hy hyR
  refine (hψ.intervalIntegrable_snd ht).congr_uIoo fun r hr ↦ ?_
  rw [uIoo_of_le hcd_lt.le] at hr
  exact ite_eq_left hr.2

/-- For any `c ≤ d` with `[c, d] ⊆ [a, b]`, continuous `y` on `[c, d]` staying in `R`, and
`τ ∈ [c, d]`, `t ↦ ∫ s in τ..t, φ t s (y s)` is continuous on `[c, d]`. -/
theorem IsVolterraLipschitzOn.continuousOn_volterraIntegral [NormedSpace ℝ E]
    {φ : ℝ → ℝ → E → E} {R : Set (ℝ × ℝ × E)} {a b L M c d τ : ℝ}
    (hφ : IsVolterraLipschitzOn φ R a b L M) (hcd : c ≤ d) (hsub : Icc c d ⊆ Icc a b)
    {y : ℝ → E} (hy : ContinuousOn y (Icc c d))
    (hyR : ∀ t ∈ Icc c d, ∀ s ∈ Icc c d, (t, s, y s) ∈ R) (hτ : τ ∈ Icc c d) :
    ContinuousOn (fun t ↦ ∫ s in τ..t, φ t s (y s)) (Icc c d) := by
  rcases hcd.eq_or_lt with rfl | hcd_lt
  · exact (continuousOn_const (c := (0 : E))).congr fun t ht ↦ by
      rw [le_antisymm ht.2 ht.1, le_antisymm hτ.2 hτ.1, intervalIntegral.integral_same]
  obtain ⟨_, _, _, ⟨N, s, Φ, _, hs0, hslast, hcont, heq, _⟩, _⟩ := hφ
  obtain ⟨i_last, _, hψ⟩ := isContInTPiecewiseContInS_subinterval_of_pieces hcd_lt hsub
    hs0 hslast hcont heq hy hyR
  refine (hψ.continuousOn_volterraIntegral_kernel hτ).congr fun t ht ↦ ?_
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [show ∀ᵐ r ∂volume, r ≠ d by simp [ae_iff, measure_singleton]] with r hrd hr
  have hr_le : r ≤ d := (uIoc_subset_uIcc hr).2.trans (max_le hτ.2 ht.2)
  exact (ite_eq_left (lt_of_le_of_ne hr_le hrd)).symm

/-- For `[c₁, d₁], [c₂, d₂] ⊆ [a, b]`, `y` continuous on `[c₂, d₂]` staying in `R` over
`[c₁, d₁] × [c₂, d₂]`, and `t ∈ [c₁, d₁]`, `s ↦ φ t s (y s)` is interval-integrable on
`c₂..d₂`. -/
theorem IsVolterraLipschitzOn.intervalIntegrable_comp_of_prod {φ : ℝ → ℝ → E → E}
    {R : Set (ℝ × ℝ × E)} {a b L M c₁ d₁ c₂ d₂ : ℝ} (hφ : IsVolterraLipschitzOn φ R a b L M)
    (hcd₂ : c₂ ≤ d₂) (hsub₂ : Icc c₂ d₂ ⊆ Icc a b) {y : ℝ → E} (hy : ContinuousOn y (Icc c₂ d₂))
    (hyR : ∀ t ∈ Icc c₁ d₁, ∀ s ∈ Icc c₂ d₂, (t, s, y s) ∈ R) {t : ℝ} (ht : t ∈ Icc c₁ d₁) :
    IntervalIntegrable (fun s ↦ φ t s (y s)) volume c₂ d₂ := by
  rcases hcd₂.eq_or_lt with rfl | hcd₂_lt
  · exact IntervalIntegrable.refl
  obtain ⟨_, _, _, ⟨N, s, Φ, _, hs0, hslast, hcont, heq, _⟩, _⟩ := hφ
  obtain ⟨M', τ, A_ext, _, hτ_mono, hτ0, hτlast, _, hA_cont, hA_eq, _⟩ :=
    isContInTPiecewiseContInS_comp_of_pieces hcd₂_lt hsub₂ hs0 hslast hcont heq hy hyR
  have hpc : IsPiecewiseContinuousOn
      (fun r ↦ if r < d₂ then φ t r (y r) else A_ext (Fin.last M') (t, d₂)) c₂ d₂ := by
    refine IsPiecewiseContinuousOn.of_continuousExtension_pieces hτ_mono hτ0 hτlast
      (fun j ↦ (hA_cont j).comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ hr ↦ ⟨ht, hr⟩)
      (fun j r hr ↦ ?_) ?_
    · have hrd₂ : r < d₂ := hr.2.trans_le (hτlast ▸ hτ_mono.monotone (Fin.le_last _))
      dsimp only [Function.comp_def, id_eq]
      rw [hA_eq j ⟨ht, hr⟩, ite_eq_left hrd₂]
    · rw [ite_eq_right (lt_irrefl d₂)]
      rfl
  refine (hpc.intervalIntegrable hcd₂_lt.le).congr_uIoo fun r hr ↦ ?_
  rw [uIoo_of_le hcd₂_lt.le] at hr
  exact ite_eq_left hr.2

private lemma continuousOn_intervalIntegral_of_continuousOn_prod [NormedSpace ℝ E]
    {F : ℝ × ℝ → E} {c₁ d₁ u v : ℝ} (huv : u < v)
    (hF : ContinuousOn F (Icc c₁ d₁ ×ˢ Icc u v)) :
    ContinuousOn (fun t ↦ ∫ s in u..v, F (t, s)) (Icc c₁ d₁) := by
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  have hlen : 0 < v - u := sub_pos.mpr huv
  obtain ⟨δ, hδ, hδ_bound⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hF)
    (ε / (2 * (v - u))) (by positivity)
  refine ⟨δ, hδ, fun t' ht' hdist ↦ ?_⟩
  have hint : ∀ x ∈ Icc c₁ d₁, IntervalIntegrable (fun s ↦ F (x, s)) volume u v := fun x hx ↦
    (hF.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hs ↦ ⟨hx, hs⟩).intervalIntegrable_of_Icc huv.le
  rw [dist_eq_norm, ← intervalIntegral.integral_sub (hint t' ht') (hint t ht)]
  have hbound : ‖∫ s in u..v, (F (t', s) - F (t, s))‖ ≤ (ε / (2 * (v - u))) * |v - u| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    have hs_Icc : s ∈ Icc u v := (uIcc_of_le huv.le ▸ uIoc_subset_uIcc hs)
    have hprod : dist (t', s) (t, s) < δ := by simpa [Prod.dist_eq] using hdist
    rw [← dist_eq_norm]
    exact (hδ_bound (t', s) ⟨ht', hs_Icc⟩ (t, s) ⟨ht, hs_Icc⟩ hprod).le
  refine hbound.trans_lt ?_
  rw [abs_of_pos hlen]
  have heq : (ε / (2 * (v - u))) * (v - u) = ε / 2 := by field_simp [hlen.ne']
  rw [heq]
  exact half_lt_self hε

/-- For `[c₁, d₁], [c₂, d₂] ⊆ [a, b]` and `y` continuous on `[c₂, d₂]` staying in `R` over
`[c₁, d₁] × [c₂, d₂]`, the fixed-endpoint integral `t ↦ ∫ s in c₂..d₂, φ t s (y s)` is
continuous on `[c₁, d₁]`. -/
theorem IsVolterraLipschitzOn.continuousOn_fixedIntegral [NormedSpace ℝ E]
    {φ : ℝ → ℝ → E → E} {R : Set (ℝ × ℝ × E)} {a b L M c₁ d₁ c₂ d₂ : ℝ}
    (hφ : IsVolterraLipschitzOn φ R a b L M) (hcd₂ : c₂ ≤ d₂) (hsub₂ : Icc c₂ d₂ ⊆ Icc a b)
    {y : ℝ → E} (hy : ContinuousOn y (Icc c₂ d₂))
    (hyR : ∀ t ∈ Icc c₁ d₁, ∀ s ∈ Icc c₂ d₂, (t, s, y s) ∈ R) :
    ContinuousOn (fun t ↦ ∫ s in c₂..d₂, φ t s (y s)) (Icc c₁ d₁) := by
  rcases hcd₂.eq_or_lt with rfl | hcd₂_lt
  · simpa using (continuousOn_const (c := (0 : E)))
  have hτ_all : ∀ t ∈ Icc c₁ d₁, IntervalIntegrable (fun r ↦ φ t r (y r)) volume c₂ d₂ :=
    fun t ht ↦ IsVolterraLipschitzOn.intervalIntegrable_comp_of_prod hφ hcd₂_lt.le hsub₂ hy hyR ht
  obtain ⟨_, _, _, ⟨N, s, Φ, _, hs0, hslast, hcont, heq, _⟩, _⟩ := hφ
  obtain ⟨M', τ, A_ext, _, hτ_mono, hτ0, hτlast, _, hA_cont, hA_eq, _⟩ :=
    isContInTPiecewiseContInS_comp_of_pieces hcd₂_lt hsub₂ hs0 hslast hcont heq hy hyR
  have hcont_sum : ContinuousOn
      (fun t ↦ ∑ j : Fin (M' + 1), ∫ r in τ j.castSucc..τ j.succ, A_ext j (t, r))
      (Icc c₁ d₁) := by
    classical
    have hmem_sum : ∀ S : Finset (Fin (M' + 1)),
        ContinuousOn (fun t ↦ ∑ j ∈ S, ∫ r in τ j.castSucc..τ j.succ, A_ext j (t, r))
          (Icc c₁ d₁) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simpa using (continuousOn_const (c := (0 : E)))
      | @insert j S hj ih =>
        have hsum_ins : (fun t ↦ ∑ k ∈ insert j S, ∫ r in τ k.castSucc..τ k.succ, A_ext k (t, r)) =
            fun t ↦ (∫ r in τ j.castSucc..τ j.succ, A_ext j (t, r)) +
              ∑ k ∈ S, ∫ r in τ k.castSucc..τ k.succ, A_ext k (t, r) := by
          ext t; exact Finset.sum_insert hj
        rw [hsum_ins]
        exact (continuousOn_intervalIntegral_of_continuousOn_prod
          (hτ_mono Fin.castSucc_lt_succ) (hA_cont j)).add ih
    exact hmem_sum Finset.univ
  refine hcont_sum.congr fun t ht ↦ ?_
  have hpiece_eq : ∀ j : Fin (M' + 1),
      ∫ r in τ j.castSucc..τ j.succ, A_ext j (t, r) =
        ∫ r in τ j.castSucc..τ j.succ, φ t r (y r) := by
    intro j
    refine intervalIntegral.integral_congr_ae ?_
    have hlt_j : τ j.castSucc < τ j.succ := hτ_mono Fin.castSucc_lt_succ
    filter_upwards [show ∀ᵐ r ∂volume, r ≠ τ j.succ by simp [ae_iff, measure_singleton]] with
      r hrd hr
    rw [uIoc_of_le hlt_j.le] at hr
    exact hA_eq j ⟨ht, hr.1.le, lt_of_le_of_ne hr.2 hrd⟩
  simp_rw [hpiece_eq]
  have hτ_sub : ∀ a b : Fin (M' + 2), a ≤ b →
      IntervalIntegrable (fun r ↦ φ t r (y r)) volume (τ a) (τ b) := fun a b hab ↦
    (hτ_all t ht).mono_set (by
      rw [uIcc_of_le (hτ_mono.monotone hab), uIcc_of_le hcd₂_lt.le]
      exact fun _ hr ↦ ⟨hτ0 ▸ (hτ_mono.monotone (Fin.zero_le a)).trans hr.1,
        hr.2.trans (hτlast ▸ hτ_mono.monotone (Fin.le_last b))⟩)
  let idx (k : ℕ) : Fin (M' + 2) := ⟨min k (M' + 1), Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hsum_prefix : ∀ m (hm : m ≤ M' + 1),
      (∑ k ∈ Finset.range m, ∫ r in τ (idx k)..τ (idx (k + 1)), φ t r (y r)) =
        ∫ r in τ 0..τ (idx m), φ t r (y r) := by
    intro m hm
    induction m with
    | zero => simp [idx]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih (Nat.le_of_lt hm)]
      exact intervalIntegral.integral_add_adjacent_intervals
        (hτ_sub 0 (idx m) (Fin.zero_le _))
        (hτ_sub (idx m) (idx (m + 1)) (Fin.mk_le_mk.mpr (min_le_min_right _ (Nat.le_succ m))))
  have hfin_eq : (∑ j : Fin (M' + 1), ∫ r in τ j.castSucc..τ j.succ, φ t r (y r)) =
      ∑ k ∈ Finset.range (M' + 1), ∫ r in τ (idx k)..τ (idx (k + 1)), φ t r (y r) := by
    have h1 : (∑ j : Fin (M' + 1), ∫ r in τ j.castSucc..τ j.succ, φ t r (y r)) =
        ∑ j : Fin (M' + 1), ∫ r in τ (idx j.1)..τ (idx (j.1 + 1)), φ t r (y r) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hja : j.castSucc = idx j.1 := Fin.ext (min_eq_left (Nat.le_of_lt j.isLt)).symm
      have hjb : j.succ = idx (j.1 + 1) := Fin.ext (min_eq_left j.isLt).symm
      rw [hja, hjb]
    rw [h1, Fin.sum_univ_eq_sum_range
      (fun k ↦ ∫ r in τ (idx k)..τ (idx (k + 1)), φ t r (y r))]
  rw [hfin_eq, hsum_prefix (M' + 1) le_rfl, hτ0]
  have hlast_idx : idx (M' + 1) = Fin.last (M' + 1) := Fin.ext (min_self _)
  rw [hlast_idx, hτlast]

/-- On any subinterval `[c, d] ⊆ [a, b]` (`c < d`), `IsVolterraUniformC1On` produces a kernel
`ψ ∈ IsContInTPiecewiseContInS ψ c d` agreeing with `fun t s ↦ φx t s (y s)` for `s ∈ [c, d)`
(and on all of `[c, d]` when `d = b`). -/
theorem IsVolterraUniformC1On.exists_isContInTPiecewiseContInS_deriv [NormedSpace ℝ E]
    {φ : ℝ → ℝ → E → E} {φx : ℝ → ℝ → E → (E →L[ℝ] E)} {R : Set (ℝ × ℝ × E)}
    {a b L M c d : ℝ} (hφ : IsVolterraUniformC1On φ φx R a b L M)
    (hcd : c < d) (hsub : Icc c d ⊆ Icc a b) {y : ℝ → E} (hy : ContinuousOn y (Icc c d))
    (hyR : ∀ t ∈ Icc c d, ∀ s ∈ Icc c d, (t, s, y s) ∈ R) :
    ∃ ψ : ℝ → ℝ → (E →L[ℝ] E),
      IsContInTPiecewiseContInS ψ c d ∧
      (∀ t ∈ Icc c d, ∀ s ∈ Ico c d, ψ t s = φx t s (y s)) ∧
      (d = b → ∀ t ∈ Icc c d, ψ t d = φx t d (y d)) := by
  obtain ⟨_, ⟨N', s', Φx, hs'_mono, hs'0, hs'last, hΦx_cont, hΦx_eq, hΦx_last⟩, _⟩ := hφ
  obtain ⟨i_last, hi_last, hψ⟩ := isContInTPiecewiseContInS_subinterval_of_pieces hcd hsub
    hs'0 hs'last hΦx_cont hΦx_eq hy hyR
  refine ⟨fun t r ↦ if r < d then φx t r (y r) else Φx i_last (t, d, y d), hψ,
    fun t _ s hs ↦ ite_eq_left hs.2, fun hdb t ht ↦ ?_⟩
  subst hdb
  dsimp only
  rw [ite_eq_right (lt_irrefl d)]
  have hi_eq : i_last = Fin.last N' := by
    by_contra hne
    have hlt_last : i_last.succ < Fin.last (N' + 1) := by
      have h1 : (i_last : ℕ) < N' := lt_of_le_of_ne (Nat.lt_succ_iff.mp i_last.isLt)
        (fun h ↦ hne (Fin.ext h))
      exact Fin.lt_def.mpr (by simpa [Fin.val_succ, Fin.val_last] using Nat.succ_lt_succ h1)
    have hlt_d : s' i_last.succ < d := by simpa [hs'last] using hs'_mono hlt_last
    exact (hi_last.2.trans_lt hlt_d).false
  rw [hi_eq]
  exact hΦx_last t (y d) (hyR t ht d (right_mem_Icc.mpr hcd.le))

/-- On `[c, b] ⊆ [a, b]` (`c < b`), `fun t s ↦ φx t s (y s)` directly satisfies
`IsContInTPiecewiseContInS` whenever `IsVolterraUniformC1On` holds. -/
theorem IsVolterraUniformC1On.isContInTPiecewiseContInS_deriv_right_end [NormedSpace ℝ E]
    {φ : ℝ → ℝ → E → E} {φx : ℝ → ℝ → E → (E →L[ℝ] E)} {R : Set (ℝ × ℝ × E)}
    {a b L M c : ℝ} (hφ : IsVolterraUniformC1On φ φx R a b L M)
    (hcb : c < b) (hsub : Icc c b ⊆ Icc a b) {y : ℝ → E} (hy : ContinuousOn y (Icc c b))
    (hyR : ∀ t ∈ Icc c b, ∀ s ∈ Icc c b, (t, s, y s) ∈ R) :
    IsContInTPiecewiseContInS (fun t s ↦ φx t s (y s)) c b := by
  obtain ⟨ψ, hψ, hψ_Ico, hψ_b⟩ :=
    hφ.exists_isContInTPiecewiseContInS_deriv hcb hsub hy hyR
  refine hψ.congr fun t ht s hs ↦ ?_
  rcases hs.2.eq_or_lt with rfl | hsb
  · exact (hψ_b rfl t ht).symm
  · exact (hψ_Ico t ht s ⟨hs.1, hsb⟩).symm

/-- Scalar Gronwall inequality to the right for nonnegative continuous functions satisfying
`u t ≤ δ + L * ∫ s in τ..t, u s` on `[τ, d]`. -/
theorem gronwall_integral_nonneg_right {u : ℝ → ℝ} {τ d δ L : ℝ}
    (hτd : τ ≤ d) (hu : ContinuousOn u (Icc τ d)) (hu0 : ∀ t ∈ Icc τ d, 0 ≤ u t)
    (hδ : 0 ≤ δ) (hL : 0 ≤ L) (hbound : ∀ t ∈ Icc τ d, u t ≤ δ + L * ∫ s in τ..t, u s) :
    ∀ t ∈ Icc τ d, u t ≤ δ * Real.exp (L * (t - τ)) := by
  let g : ℝ → ℝ := fun t ↦ δ + L * ∫ s in τ..t, u s
  have hint : IntervalIntegrable u volume τ d := hu.intervalIntegrable_of_Icc hτd
  have hg_cont : ContinuousOn g (Icc τ d) := by
    refine continuousOn_const.add (continuousOn_const.mul ?_)
    rw [← uIcc_of_le hτd]
    exact intervalIntegral.continuousOn_primitive_interval' hint
      (uIcc_of_le hτd ▸ left_mem_Icc.mpr hτd)
  have hg_deriv : ∀ t ∈ Ico τ d, HasDerivWithinAt g (L * u t) (Ici t) t := by
    intro t ht
    have hIcc_mem : Icc τ d ∈ 𝓝[Ioi t] t := by
      refine Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (Iio_mem_nhds ht.2))) fun s hs ↦ ?_
      exact ⟨ht.1.trans hs.1.le, hs.2.le⟩
    have hu_cont : ContinuousWithinAt u (Ioi t) t :=
      (hu t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin hIcc_mem
    have hu_meas : StronglyMeasurableAtFilter u (𝓝[Ioi t] t) :=
      ⟨Icc τ d, hIcc_mem, hu.aestronglyMeasurable measurableSet_Icc⟩
    have hint_t : IntervalIntegrable u volume τ t :=
      hint.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hτd ▸ Ico_subset_Icc_self ht))
    have hderiv : HasDerivWithinAt (fun x ↦ ∫ s in τ..x, u s) (u t) (Ici t) t :=
      intervalIntegral.integral_hasDerivWithinAt_right hint_t hu_meas hu_cont
    exact (hderiv.const_mul L).const_add δ
  have hg_a : ‖g τ‖ ≤ δ := by
    simp [g, Real.norm_of_nonneg hδ]
  have hg_nn : ∀ t ∈ Icc τ d, 0 ≤ g t := fun t ht ↦ (hu0 t ht).trans (hbound t ht)
  have hg_bd : ∀ t ∈ Ico τ d, ‖L * u t‖ ≤ L * ‖g t‖ + 0 := by
    intro t ht
    have ht_Icc := Ico_subset_Icc_self ht
    rw [Real.norm_of_nonneg (mul_nonneg hL (hu0 t ht_Icc)), Real.norm_of_nonneg (hg_nn t ht_Icc),
      add_zero]
    exact mul_le_mul_of_nonneg_left (hbound t ht_Icc) hL
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hg_cont hg_deriv hg_a hg_bd
  intro t ht
  calc u t ≤ g t := hbound t ht
    _ ≤ ‖g t‖ := Real.le_norm_self (g t)
    _ ≤ gronwallBound δ L 0 (t - τ) := hgron t ht
    _ = δ * Real.exp (L * (t - τ)) := gronwallBound_ε0 δ L (t - τ)

/-- Scalar Gronwall inequality to the left for nonnegative continuous functions satisfying
`u t ≤ δ + L * ∫ s in t..τ, u s` on `[c, τ]`. -/
theorem gronwall_integral_nonneg_left {u : ℝ → ℝ} {c τ δ L : ℝ}
    (hcτ : c ≤ τ) (hu : ContinuousOn u (Icc c τ)) (hu0 : ∀ t ∈ Icc c τ, 0 ≤ u t)
    (hδ : 0 ≤ δ) (hL : 0 ≤ L) (hbound : ∀ t ∈ Icc c τ, u t ≤ δ + L * ∫ s in t..τ, u s) :
    ∀ t ∈ Icc c τ, u t ≤ δ * Real.exp (L * (τ - t)) := by
  let v : ℝ → ℝ := fun s ↦ u (-s)
  have hv_cont : ContinuousOn v (Icc (-τ) (-c)) :=
    hu.comp continuous_neg.continuousOn fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hv0 : ∀ s ∈ Icc (-τ) (-c), 0 ≤ v s := fun s hs ↦
    hu0 (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hv_bound : ∀ y ∈ Icc (-τ) (-c), v y ≤ δ + L * ∫ s in (-τ)..y, v s := by
    intro y hy
    have hny : -y ∈ Icc c τ := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have heq : ∫ s in (-τ)..y, u (-s) = ∫ r in (-y)..τ, u r := by
      simp [intervalIntegral.integral_comp_neg]
    simpa [v, heq] using hbound (-y) hny
  have hgron := gronwall_integral_nonneg_right (neg_le_neg hcτ) hv_cont hv0 hδ hL hv_bound
  intro t ht
  have hnt : -t ∈ Icc (-τ) (-c) := ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩
  have hle := hgron (-t) hnt
  dsimp only [v] at hle
  rw [neg_neg, sub_neg_eq_add, add_comm, ← sub_eq_add_neg] at hle
  exact hle

/-- **Volterra–Gronwall stability inequality**: if two continuous curves `x₁, x₂` on `[c, d] ⊆
[a, b]` stay in `R` and solve `xᵢ(t) = ξᵢ(t) + ∫ τ..t, φ(t, s, xᵢ(s)) ds` with `‖ξ₁ t - ξ₂ t‖ ≤ δ`,
then `‖x₁ t - x₂ t‖ ≤ δ * Real.exp (L * |t - τ|)` for all `t ∈ [c, d]`. -/
theorem volterra_gronwall_le [NormedSpace ℝ E] {φ : ℝ → ℝ → E → E}
    {R : Set (ℝ × ℝ × E)} {a b L M c d τ δ : ℝ} (hφ : IsVolterraLipschitzOn φ R a b L M)
    (hcd : c ≤ d) (hsub : Icc c d ⊆ Icc a b) (hτ : τ ∈ Icc c d)
    {x₁ x₂ ξ₁ ξ₂ : ℝ → E} (hx₁ : ContinuousOn x₁ (Icc c d)) (hx₂ : ContinuousOn x₂ (Icc c d))
    (hx₁R : ∀ t ∈ Icc c d, ∀ s ∈ Icc c d, (t, s, x₁ s) ∈ R)
    (hx₂R : ∀ t ∈ Icc c d, ∀ s ∈ Icc c d, (t, s, x₂ s) ∈ R)
    (heq₁ : ∀ t ∈ Icc c d, x₁ t = ξ₁ t + ∫ s in τ..t, φ t s (x₁ s))
    (heq₂ : ∀ t ∈ Icc c d, x₂ t = ξ₂ t + ∫ s in τ..t, φ t s (x₂ s))
    (hδ : 0 ≤ δ) (hξ : ∀ t ∈ Icc c d, ‖ξ₁ t - ξ₂ t‖ ≤ δ) :
    ∀ t ∈ Icc c d, ‖x₁ t - x₂ t‖ ≤ δ * Real.exp (L * |t - τ|) := by
  let u : ℝ → ℝ := fun t ↦ ‖x₁ t - x₂ t‖
  have hu_cont : ContinuousOn u (Icc c d) := continuous_norm.comp_continuousOn (hx₁.sub hx₂)
  have hint_u : IntervalIntegrable u volume c d := hu_cont.intervalIntegrable_of_Icc hcd
  have hle_right : ∀ t ∈ Icc τ d, u t ≤ δ + L * ∫ s in τ..t, u s := by
    intro t ht
    have ht_cd : t ∈ Icc c d := ⟨hτ.1.trans ht.1, ht.2⟩
    have h1 := (hφ.intervalIntegrable_comp hcd hsub hx₁ hx₁R ht_cd).mono_set
      (uIcc_subset_uIcc (uIcc_of_le hcd ▸ hτ) (uIcc_of_le hcd ▸ ht_cd))
    have h2 := (hφ.intervalIntegrable_comp hcd hsub hx₂ hx₂R ht_cd).mono_set
      (uIcc_subset_uIcc (uIcc_of_le hcd ▸ hτ) (uIcc_of_le hcd ▸ ht_cd))
    have h3 : IntervalIntegrable (fun s ↦ L * u s) volume τ t :=
      (hint_u.mono_set (uIcc_subset_uIcc (uIcc_of_le hcd ▸ hτ)
        (uIcc_of_le hcd ▸ ht_cd))).const_mul L
    have hdiff : x₁ t - x₂ t = (ξ₁ t - ξ₂ t) + ∫ s in τ..t, (φ t s (x₁ s) - φ t s (x₂ s)) := by
      rw [heq₁ t ht_cd, heq₂ t ht_cd, add_sub_add_comm, ← intervalIntegral.integral_sub h1 h2]
    have hint_le : ‖∫ s in τ..t, (φ t s (x₁ s) - φ t s (x₂ s))‖ ≤ ∫ s in τ..t, L * u s := by
      refine intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_ h3
      filter_upwards with s hs
      have hs_cd : s ∈ Icc c d := ⟨hτ.1.trans hs.1.le, hs.2.trans ht.2⟩
      exact hφ.lipschitz (hx₁R t ht_cd s hs_cd) (hx₂R t ht_cd s hs_cd)
    calc u t = ‖x₁ t - x₂ t‖ := rfl
      _ ≤ ‖ξ₁ t - ξ₂ t‖ + ‖∫ s in τ..t, (φ t s (x₁ s) - φ t s (x₂ s))‖ := by
          rw [hdiff]; exact norm_add_le _ _
      _ ≤ δ + ∫ s in τ..t, L * u s := add_le_add (hξ t ht_cd) hint_le
      _ = δ + L * ∫ s in τ..t, u s := by rw [intervalIntegral.integral_const_mul]
  have hle_left : ∀ t ∈ Icc c τ, u t ≤ δ + L * ∫ s in t..τ, u s := by
    intro t ht
    have ht_cd : t ∈ Icc c d := ⟨ht.1, ht.2.trans hτ.2⟩
    have h1 := (hφ.intervalIntegrable_comp hcd hsub hx₁ hx₁R ht_cd).mono_set
      (uIcc_subset_uIcc (uIcc_of_le hcd ▸ ht_cd) (uIcc_of_le hcd ▸ hτ))
    have h2 := (hφ.intervalIntegrable_comp hcd hsub hx₂ hx₂R ht_cd).mono_set
      (uIcc_subset_uIcc (uIcc_of_le hcd ▸ ht_cd) (uIcc_of_le hcd ▸ hτ))
    have h3 : IntervalIntegrable (fun s ↦ L * u s) volume t τ :=
      (hint_u.mono_set (uIcc_subset_uIcc (uIcc_of_le hcd ▸ ht_cd)
        (uIcc_of_le hcd ▸ hτ))).const_mul L
    have hdiff : x₁ t - x₂ t = (ξ₁ t - ξ₂ t) - ∫ s in t..τ, (φ t s (x₁ s) - φ t s (x₂ s)) := by
      calc x₁ t - x₂ t
          = (ξ₁ t + ∫ s in τ..t, φ t s (x₁ s)) - (ξ₂ t + ∫ s in τ..t, φ t s (x₂ s)) := by
              rw [heq₁ t ht_cd, heq₂ t ht_cd]
        _ = (ξ₁ t - ξ₂ t) -
              ((∫ s in t..τ, φ t s (x₁ s)) - ∫ s in t..τ, φ t s (x₂ s)) := by
              rw [intervalIntegral.integral_symm τ t, intervalIntegral.integral_symm τ t]
              abel
        _ = (ξ₁ t - ξ₂ t) - ∫ s in t..τ, (φ t s (x₁ s) - φ t s (x₂ s)) := by
              rw [intervalIntegral.integral_sub h1 h2]
    have hint_le : ‖∫ s in t..τ, (φ t s (x₁ s) - φ t s (x₂ s))‖ ≤ ∫ s in t..τ, L * u s := by
      refine intervalIntegral.norm_integral_le_of_norm_le ht.2 ?_ h3
      filter_upwards with s hs
      have hs_cd : s ∈ Icc c d := ⟨ht.1.trans hs.1.le, hs.2.trans hτ.2⟩
      exact hφ.lipschitz (hx₁R t ht_cd s hs_cd) (hx₂R t ht_cd s hs_cd)
    calc u t = ‖x₁ t - x₂ t‖ := rfl
      _ ≤ ‖ξ₁ t - ξ₂ t‖ + ‖∫ s in t..τ, (φ t s (x₁ s) - φ t s (x₂ s))‖ := by
          rw [hdiff]; exact norm_sub_le _ _
      _ ≤ δ + ∫ s in t..τ, L * u s := add_le_add (hξ t ht_cd) hint_le
      _ = δ + L * ∫ s in t..τ, u s := by rw [intervalIntegral.integral_const_mul]
  intro t ht
  rcases le_total τ t with hτt | htτ
  · rw [abs_of_nonneg (sub_nonneg.mpr hτt)]
    exact gronwall_integral_nonneg_right hτ.2
      (hu_cont.mono (Icc_subset_Icc_left hτ.1)) (fun _ _ ↦ norm_nonneg _)
      hδ hφ.lip_pos.le hle_right t ⟨hτt, ht.2⟩
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr htτ)]
    exact gronwall_integral_nonneg_left hτ.1
      (hu_cont.mono (Icc_subset_Icc_right hτ.2)) (fun _ _ ↦ norm_nonneg _)
      hδ hφ.lip_pos.le hle_left t ⟨ht.1, htτ⟩

/-- **Global uniqueness for Lipschitz Volterra integral equations**: any two continuous solutions
on `[c, d] ⊆ [a, b]` staying in `R` with equal forcing functions on `[c, d]` coincide on
`[c, d]`. -/
theorem volterra_eqOn_of_eq_forcing [NormedSpace ℝ E] {φ : ℝ → ℝ → E → E}
    {R : Set (ℝ × ℝ × E)} {a b L M c d τ : ℝ} (hφ : IsVolterraLipschitzOn φ R a b L M)
    (hcd : c ≤ d) (hsub : Icc c d ⊆ Icc a b) (hτ : τ ∈ Icc c d)
    {x₁ x₂ ξ₁ ξ₂ : ℝ → E} (hx₁ : ContinuousOn x₁ (Icc c d)) (hx₂ : ContinuousOn x₂ (Icc c d))
    (hx₁R : ∀ t ∈ Icc c d, ∀ s ∈ Icc c d, (t, s, x₁ s) ∈ R)
    (hx₂R : ∀ t ∈ Icc c d, ∀ s ∈ Icc c d, (t, s, x₂ s) ∈ R)
    (heq₁ : ∀ t ∈ Icc c d, x₁ t = ξ₁ t + ∫ s in τ..t, φ t s (x₁ s))
    (heq₂ : ∀ t ∈ Icc c d, x₂ t = ξ₂ t + ∫ s in τ..t, φ t s (x₂ s))
    (hξ : EqOn ξ₁ ξ₂ (Icc c d)) :
    EqOn x₁ x₂ (Icc c d) := fun t ht ↦ by
  have hle := volterra_gronwall_le hφ hcd hsub hτ hx₁ hx₂ hx₁R hx₂R heq₁ heq₂ le_rfl
    (fun s hs ↦ by rw [hξ hs, sub_self, norm_zero]) t ht
  rw [zero_mul] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

end SubintervalAndGronwall

end Papers.arxiv_2503_07134
