module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyue Cheng, Yalu Feng, "Concentration and
   relevant properties of Finsler metric measure manifolds", arXiv:2512.00703,
   https://arxiv.org/abs/2512.00703v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.EMetricSpace.Diam
public import Papers.arxiv_2512_00703.IrreversibleMetric
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Observable Diameter and Concentration on Irreversible Metric Measure Spaces

This module formalizes the directed extended diameter, partial diameter, observable diameter, and
generalized inverse of the concentration function on irreversible metric measure spaces, proving
the pushforward-preimage characterization of observable diameter, the upper bound of observable
diameter by twice the generalized inverse of the concentration function, and the resulting
observable-diameter bounds under normal and exponential concentration under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_00703.irrevEDiam`: directed `ℝ≥0∞`-valued diameter
  `\sup_{x, z \in A} d(x, z)`.
- `Papers.arxiv_2512_00703.partialEDiam`: partial diameter `\mathrm{ParDiam}_\mu(X; \kappa)`.
- `Papers.arxiv_2512_00703.observableEDiam`, `Papers.arxiv_2512_00703.observableDiam`:
  `ℝ≥0∞`-valued and `ℝ`-valued observable diameter `\mathrm{ObsDiam}_\mu(X; \kappa)`.
- `Papers.arxiv_2512_00703.observableEDiam_eq_iSup_iInf_ediam`: pushforward-preimage
  representation of `\mathrm{ObsDiam}_\mu(X; \kappa)`.
- `Papers.arxiv_2512_00703.concentrationEInv`, `Papers.arxiv_2512_00703.concentrationInv`:
  generalized inverse `\alpha_\mu^{-1}(\varepsilon)` of the concentration function.
- `Papers.arxiv_2512_00703.observableEDiam_le_two_mul_concentrationEInv`,
  `Papers.arxiv_2512_00703.observableDiam_le_two_mul_concentrationInv`: upper bound
  `\mathrm{ObsDiam}_\mu(X; \varepsilon) \le 2 \alpha_\mu^{-1}(\varepsilon / 2)`.
- `Papers.arxiv_2512_00703.observableEDiam_le_of_hasNormalConcentrationWith`,
  `Papers.arxiv_2512_00703.observableDiam_le_of_hasNormalConcentrationWith`,
  `Papers.arxiv_2512_00703.observableDiam_le_of_hasNormalConcentrationWith_of_le`:
  observable-diameter bounds under normal concentration.
- `Papers.arxiv_2512_00703.observableEDiam_le_of_hasExponentialConcentrationWith`,
  `Papers.arxiv_2512_00703.observableDiam_le_of_hasExponentialConcentrationWith`:
  observable-diameter bounds under exponential concentration.

## Source correspondence

- `arXiv:2512.00703`, §4, eq. `\label{obdia}`: `irrevEDiam`, `partialEDiam`, `observableEDiam`,
  `observableDiam`, `observableEDiam_eq_iSup_iInf_ediam`,
  `observableEDiam_eq_iSup_iInf_ediam_set`.
- `arXiv:2512.00703`, §4, eq. `\label{inverse}`: `concentrationEInv`, `concentrationInv`,
  `concentrationInv_eq_csInf`.
- `arXiv:2512.00703`, §4, Theorem 4.1 (`\label{osb-alpha}`, eq. `\label{esObs}`):
  `observableEDiam_le_two_mul_concentrationEInv`, `observableDiam_le_two_mul_concentrationInv`,
  `observableEDiam_lt_top`.
- `arXiv:2512.00703`, §4, eqs. `\label{Ob-nor}`, `\label{Ob-ex}`:
  `log_two_mul_div_nonneg`,
  `observableEDiam_le_of_hasNormalConcentrationWith`,
  `observableDiam_le_of_hasNormalConcentrationWith`,
  `observableDiam_le_of_hasNormalConcentrationWith_of_le`,
  `observableDiam_le_of_hasNormalConcentrationWith_of_half_le`,
  `observableEDiam_le_of_hasExponentialConcentrationWith`,
  `observableDiam_le_of_hasExponentialConcentrationWith`,
  `observableDiam_le_of_hasExponentialConcentrationWith_of_half_le`.

## Formalization Notes (`arXiv:2512.00703v1`)

In `arXiv:2512.00703v1`, §4, eqs. (4.4)–(4.5) (`\label{Ob-nor}`, lines 604–611)
state `ObsDiam_μ(X; ε) ≤ 2 √((1 / c) log (2 C / ε))` and `ObsDiam_μ(X; ε) ≤ (2 / c) log (2 C / ε)`
for all `0 < ε < 1` under `(3.2)`/`(3.3)` without constraining `C` or `ε`. Whenever
`0 < C < 1 / 2` and `2 * C < ε < 1`, `log (2 * C / ε) < 0` makes eq. (4.5) strictly negative
(`< 0 ≤ ObsDiam`) and the radicand in eq. (4.4) negative. See
`Papers.arxiv_2512_00703.eq_4_4_4_5_unguarded_counterexample` (`Counterexamples.lean`) and
`README.md#formalization-notes`; the repaired formulations here prove
`observableEDiam_eq_zero_*_of_le` (`ObsDiam = 0` when `2 * C ≤ ε`) and require `ε ≤ 2 * C` or
`1 / 2 ≤ C` in the positive real bounds.
-/

public section

namespace Papers.arxiv_2512_00703

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

/-! ### Directed extended diameter, partial diameter, and observable diameter -/

/-- Directed `ℝ≥0∞`-valued diameter `\sup_{x, z \in A} d(x, z)` of a subset `A ⊆ X`. -/
noncomputable def irrevEDiam {X : Type*} (d : X → X → ℝ) (A : Set X) : ℝ≥0∞ :=
  ⨆ x ∈ A, ⨆ z ∈ A, ENNReal.ofReal (d x z)

theorem irrevEDiam_def {X : Type*} (d : X → X → ℝ) (A : Set X) :
    irrevEDiam d A = ⨆ x ∈ A, ⨆ z ∈ A, ENNReal.ofReal (d x z) := by
  rfl

@[simp]
theorem irrevEDiam_empty {X : Type*} (d : X → X → ℝ) : irrevEDiam d ∅ = 0 := by
  simp [irrevEDiam_def]

theorem le_irrevEDiam {X : Type*} {d : X → X → ℝ} {A : Set X} {x z : X}
    (hx : x ∈ A) (hz : z ∈ A) : ENNReal.ofReal (d x z) ≤ irrevEDiam d A := by
  rw [irrevEDiam_def]
  exact (le_biSup (fun w ↦ ENNReal.ofReal (d x w)) hz).trans
    (le_biSup (fun u ↦ ⨆ w ∈ A, ENNReal.ofReal (d u w)) hx)

theorem irrevEDiam_le_iff {X : Type*} {d : X → X → ℝ} {A : Set X} {b : ℝ≥0∞} :
    irrevEDiam d A ≤ b ↔ ∀ x ∈ A, ∀ z ∈ A, ENNReal.ofReal (d x z) ≤ b := by
  simp [irrevEDiam_def]

theorem irrevEDiam_mono {X : Type*} {d : X → X → ℝ} {A B : Set X} (hAB : A ⊆ B) :
    irrevEDiam d A ≤ irrevEDiam d B :=
  irrevEDiam_le_iff.mpr fun _ hx _ hz ↦ le_irrevEDiam (hAB hx) (hAB hz)

/-- On any `PseudoMetricSpace`, `irrevEDiam dist` agrees with `Metric.ediam`. -/
@[simp]
theorem irrevEDiam_dist_eq_ediam {X : Type*} [PseudoMetricSpace X] (A : Set X) :
    irrevEDiam dist A = Metric.ediam A := by
  rw [irrevEDiam_def, Metric.ediam]
  refine iSup_congr fun x ↦ iSup_congr fun _ ↦ iSup_congr fun z ↦ iSup_congr fun _ ↦ ?_
  exact (edist_dist x z).symm

/-- On `ℝ`, `irrevEDiam (fun a b ↦ |a - b|)` agrees with `Metric.ediam`. -/
@[simp]
theorem irrevEDiam_abs_sub_eq_ediam (I : Set ℝ) :
    irrevEDiam (fun a b : ℝ ↦ |a - b|) I = Metric.ediam I := by
  have heq : (fun a b : ℝ ↦ |a - b|) = dist := by
    ext a b
    exact (Real.dist_eq a b).symm
  rw [heq, irrevEDiam_dist_eq_ediam]

/-- Partial diameter `\mathrm{ParDiam}_\mu(X; \kappa)` on `(X, d, μ)`, defined as the `ℝ≥0∞`-infimum
of `irrevEDiam d A` over measurable sets `A ⊆ X` satisfying `ENNReal.ofReal (1 - κ) ≤ μ A`. -/
noncomputable def partialEDiam {X : Type*} [MeasurableSpace X]
    (d : X → X → ℝ) (μ : MeasureTheory.Measure X) (κ : ℝ) : ℝ≥0∞ :=
  ⨅ (A : Set X) (_ : MeasurableSet A) (_ : ENNReal.ofReal (1 - κ) ≤ μ A), irrevEDiam d A

theorem partialEDiam_def {X : Type*} [MeasurableSpace X]
    (d : X → X → ℝ) (μ : MeasureTheory.Measure X) (κ : ℝ) :
    partialEDiam d μ κ =
      ⨅ (A : Set X) (_ : MeasurableSet A) (_ : ENNReal.ofReal (1 - κ) ≤ μ A),
        irrevEDiam d A := by
  rfl

theorem partialEDiam_le {X : Type*} [MeasurableSpace X] {d : X → X → ℝ}
    {μ : MeasureTheory.Measure X} {κ : ℝ} {A : Set X}
    (hA : MeasurableSet A) (hμA : ENNReal.ofReal (1 - κ) ≤ μ A) :
    partialEDiam d μ κ ≤ irrevEDiam d A := by
  rw [partialEDiam_def]
  exact iInf₂_le_of_le A hA (iInf_le _ hμA)

theorem le_partialEDiam_iff {X : Type*} [MeasurableSpace X] {d : X → X → ℝ}
    {μ : MeasureTheory.Measure X} {κ : ℝ} {b : ℝ≥0∞} :
    b ≤ partialEDiam d μ κ ↔
      ∀ A : Set X, MeasurableSet A → ENNReal.ofReal (1 - κ) ≤ μ A → b ≤ irrevEDiam d A := by
  simp [partialEDiam_def]

/-- `partialEDiam d μ` is antitone in `κ`. -/
theorem partialEDiam_anti {X : Type*} [MeasurableSpace X] (d : X → X → ℝ)
    (μ : MeasureTheory.Measure X) : Antitone (partialEDiam d μ) := by
  intro κ₁ κ₂ hκ
  rw [le_partialEDiam_iff]
  intro A hA hμA
  exact partialEDiam_le hA ((ENNReal.ofReal_le_ofReal (by linarith)).trans hμA)

/-- Extended observable diameter `\mathrm{ObsDiam}_\mu(X; \kappa)` in `ℝ≥0∞`, defined as the
supremum of `partialEDiam (fun a b ↦ |a - b|) (μ.map f) κ` over all `1`-Lipschitz functions `f`. -/
noncomputable def observableEDiam {X : Type*} [MeasurableSpace X]
    (d : X → X → ℝ) (μ : MeasureTheory.Measure X) (κ : ℝ) : ℝ≥0∞ :=
  ⨆ (f : X → ℝ) (_ : IsIrrevLipschitz d 1 f),
    partialEDiam (fun a b : ℝ ↦ |a - b|) (μ.map f) κ

/-- Real-valued observable diameter `(observableEDiam d μ κ).toReal`. -/
noncomputable def observableDiam {X : Type*} [MeasurableSpace X]
    (d : X → X → ℝ) (μ : MeasureTheory.Measure X) (κ : ℝ) : ℝ :=
  (observableEDiam d μ κ).toReal

theorem observableEDiam_def {X : Type*} [MeasurableSpace X]
    (d : X → X → ℝ) (μ : MeasureTheory.Measure X) (κ : ℝ) :
    observableEDiam d μ κ =
      ⨆ (f : X → ℝ) (_ : IsIrrevLipschitz d 1 f),
        partialEDiam (fun a b : ℝ ↦ |a - b|) (μ.map f) κ := by
  rfl

theorem observableDiam_def {X : Type*} [MeasurableSpace X]
    (d : X → X → ℝ) (μ : MeasureTheory.Measure X) (κ : ℝ) :
    observableDiam d μ κ = (observableEDiam d μ κ).toReal := by
  rfl

theorem observableDiam_nonneg {X : Type*} [MeasurableSpace X]
    (d : X → X → ℝ) (μ : MeasureTheory.Measure X) (κ : ℝ) :
    0 ≤ observableDiam d μ κ := by
  rw [observableDiam_def]
  exact ENNReal.toReal_nonneg

theorem le_observableEDiam {X : Type*} [MeasurableSpace X] {d : X → X → ℝ}
    {μ : MeasureTheory.Measure X} {κ : ℝ} {f : X → ℝ} (hf : IsIrrevLipschitz d 1 f) :
    partialEDiam (fun a b : ℝ ↦ |a - b|) (μ.map f) κ ≤ observableEDiam d μ κ := by
  rw [observableEDiam_def]
  exact le_iSup₂ (f := fun g (_ : IsIrrevLipschitz d 1 g) ↦
    partialEDiam (fun a b : ℝ ↦ |a - b|) (μ.map g) κ) f hf

theorem observableEDiam_le_iff {X : Type*} [MeasurableSpace X] {d : X → X → ℝ}
    {μ : MeasureTheory.Measure X} {κ : ℝ} {b : ℝ≥0∞} :
    observableEDiam d μ κ ≤ b ↔
      ∀ f : X → ℝ, IsIrrevLipschitz d 1 f →
        partialEDiam (fun a b : ℝ ↦ |a - b|) (μ.map f) κ ≤ b := by
  simp [observableEDiam_def]

/-- `observableEDiam d μ` is antitone in `κ`. -/
theorem observableEDiam_anti {X : Type*} [MeasurableSpace X]
    (d : X → X → ℝ) (μ : MeasureTheory.Measure X) : Antitone (observableEDiam d μ) := by
  intro κ₁ κ₂ hκ
  rw [observableEDiam_le_iff]
  intro f hf
  exact (partialEDiam_anti _ (μ.map f) hκ).trans (le_observableEDiam hf)

/-- Pushforward-preimage identity for the observable diameter over Borel subsets `I ⊆ ℝ`:
`\mathrm{ObsDiam}_\mu(X; \kappa) = \sup_{f \in \mathrm{Lip}_1(X)} \inf \{ \mathrm{diam}(I) \mid
I \subseteq \mathbb{R}\text{ Borel}, \mu(f^{-1}(I)) \ge 1 - \kappa \}`. -/
theorem observableEDiam_eq_iSup_iInf_ediam {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {d : X → X → ℝ} {μ : MeasureTheory.Measure X}
    (hX : IsIrreversibleMetricMeasureSpace d μ) (κ : ℝ) :
    observableEDiam d μ κ =
      ⨆ (f : X → ℝ) (_ : IsIrrevLipschitz d 1 f),
        ⨅ (I : Set ℝ) (_ : MeasurableSet I) (_ : ENNReal.ofReal (1 - κ) ≤ μ (f ⁻¹' I)),
          Metric.ediam I := by
  rw [observableEDiam_def]
  refine iSup_congr fun f ↦ iSup_congr fun hf ↦ ?_
  have hf_meas : Measurable f := hf.measurable hX
  rw [partialEDiam_def]
  refine iInf_congr fun I ↦ iInf_congr fun hI ↦ ?_
  rw [Measure.map_apply hf_meas hI, irrevEDiam_abs_sub_eq_ediam]

/-- Pushforward-preimage identity for the observable diameter ranging over arbitrary subsets
`I ⊆ ℝ` without a Borel-measurability restriction, since `closure I` is Borel measurable with the
same diameter and larger preimage measure. -/
theorem observableEDiam_eq_iSup_iInf_ediam_set {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {d : X → X → ℝ} {μ : MeasureTheory.Measure X}
    (hX : IsIrreversibleMetricMeasureSpace d μ) (κ : ℝ) :
    observableEDiam d μ κ =
      ⨆ (f : X → ℝ) (_ : IsIrrevLipschitz d 1 f),
        ⨅ (I : Set ℝ) (_ : ENNReal.ofReal (1 - κ) ≤ μ (f ⁻¹' I)),
          Metric.ediam I := by
  rw [observableEDiam_eq_iSup_iInf_ediam hX κ]
  refine iSup_congr fun f ↦ iSup_congr fun _ ↦ le_antisymm ?_ ?_
  · refine le_iInf₂ fun I hμI ↦ ?_
    have hcl_meas : MeasurableSet (closure I) := isClosed_closure.measurableSet
    have hcl_meas_le : ENNReal.ofReal (1 - κ) ≤ μ (f ⁻¹' closure I) :=
      hμI.trans (measure_mono (preimage_mono subset_closure))
    refine (iInf₂_le_of_le (closure I) hcl_meas (iInf_le _ hcl_meas_le)).trans ?_
    rw [Metric.ediam_closure]
  · exact le_iInf₂ fun I _ ↦ le_iInf fun hμI ↦ iInf₂_le I hμI

/-! ### Generalized inverse of the concentration function -/

/-- Extended generalized inverse `\alpha_\mu^{-1}(\varepsilon)` of the concentration function in
`ℝ≥0∞`, defined as `\inf \{ r > 0 \mid \alpha_\mu(r) \le \varepsilon \}`. -/
noncomputable def concentrationEInv {X : Type*} [MeasurableSpace X]
    (d : X → X → ℝ) (μ : MeasureTheory.Measure X) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (r : ℝ) (_ : 0 < r) (_ : concentrationFunction d μ r ≤ ε), ENNReal.ofReal r

/-- Real-valued generalized inverse `(concentrationEInv d μ ε).toReal`. -/
noncomputable def concentrationInv {X : Type*} [MeasurableSpace X]
    (d : X → X → ℝ) (μ : MeasureTheory.Measure X) (ε : ℝ) : ℝ :=
  (concentrationEInv d μ ε).toReal

theorem concentrationEInv_def {X : Type*} [MeasurableSpace X]
    (d : X → X → ℝ) (μ : MeasureTheory.Measure X) (ε : ℝ) :
    concentrationEInv d μ ε =
      ⨅ (r : ℝ) (_ : 0 < r) (_ : concentrationFunction d μ r ≤ ε), ENNReal.ofReal r := by
  rfl

theorem concentrationInv_def {X : Type*} [MeasurableSpace X]
    (d : X → X → ℝ) (μ : MeasureTheory.Measure X) (ε : ℝ) :
    concentrationInv d μ ε = (concentrationEInv d μ ε).toReal := by
  rfl

theorem concentrationInv_nonneg {X : Type*} [MeasurableSpace X]
    (d : X → X → ℝ) (μ : MeasureTheory.Measure X) (ε : ℝ) :
    0 ≤ concentrationInv d μ ε := by
  rw [concentrationInv_def]
  exact ENNReal.toReal_nonneg

theorem concentrationEInv_le {X : Type*} [MeasurableSpace X] {d : X → X → ℝ}
    {μ : MeasureTheory.Measure X} {ε r : ℝ} (hr : 0 < r)
    (hα : concentrationFunction d μ r ≤ ε) :
    concentrationEInv d μ ε ≤ ENNReal.ofReal r := by
  rw [concentrationEInv_def]
  exact iInf₂_le_of_le r hr (iInf_le _ hα)

/-- `concentrationEInv d μ` is antitone in `ε`. -/
theorem concentrationEInv_anti {X : Type*} [MeasurableSpace X]
    (d : X → X → ℝ) (μ : MeasureTheory.Measure X) : Antitone (concentrationEInv d μ) := by
  intro ε₁ ε₂ hε
  rw [concentrationEInv_def]
  exact le_iInf₂ fun r hr ↦ le_iInf fun hα ↦ concentrationEInv_le hr (hα.trans hε)

/-- When `{r > 0 | concentrationFunction d μ r ≤ ε}` is nonempty, `concentrationEInv d μ ε` is
`ENNReal.ofReal` of its real infimum. -/
theorem concentrationEInv_eq_ofReal_csInf {X : Type*} [MeasurableSpace X]
    (d : X → X → ℝ) (μ : MeasureTheory.Measure X) {ε : ℝ}
    (hne : {r : ℝ | 0 < r ∧ concentrationFunction d μ r ≤ ε}.Nonempty) :
    concentrationEInv d μ ε =
      ENNReal.ofReal (sInf {r : ℝ | 0 < r ∧ concentrationFunction d μ r ≤ ε}) := by
  let S : Set ℝ := {r : ℝ | 0 < r ∧ concentrationFunction d μ r ≤ ε}
  have hbdd : BddBelow S := ⟨0, fun r hr ↦ (mem_ofPred.mp hr).1.le⟩
  have hsInf_nonneg : 0 ≤ sInf S := Real.sInf_nonneg fun r hr ↦ (mem_ofPred.mp hr).1.le
  apply le_antisymm
  · refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    have hlt : sInf S < sInf S + (δ : ℝ) := by
      have hδ' : (0 : ℝ) < δ := NNReal.coe_pos.mpr hδ
      linarith
    rcases exists_lt_of_csInf_lt hne hlt with ⟨r, hrS, hr_lt⟩
    rcases mem_ofPred.mp hrS with ⟨hr_pos, hr_α⟩
    calc
      concentrationEInv d μ ε ≤ ENNReal.ofReal r := concentrationEInv_le hr_pos hr_α
      _ ≤ ENNReal.ofReal (sInf S + (δ : ℝ)) := ENNReal.ofReal_le_ofReal hr_lt.le
      _ = ENNReal.ofReal (sInf S) + δ := by
        rw [ENNReal.ofReal_add hsInf_nonneg (NNReal.coe_nonneg δ), ENNReal.ofReal_coe_nnreal]
  · rw [concentrationEInv_def]
    refine le_iInf₂ fun r hr ↦ le_iInf fun hα ↦ ?_
    exact ENNReal.ofReal_le_ofReal (csInf_le hbdd (mem_ofPred.mpr ⟨hr, hα⟩))

/-- When `{r > 0 | concentrationFunction d μ r ≤ ε}` is nonempty, `concentrationEInv d μ ε < ⊤`. -/
theorem concentrationEInv_lt_top_of_nonempty {X : Type*} [MeasurableSpace X]
    (d : X → X → ℝ) (μ : MeasureTheory.Measure X) {ε : ℝ}
    (hne : {r : ℝ | 0 < r ∧ concentrationFunction d μ r ≤ ε}.Nonempty) :
    concentrationEInv d μ ε < ⊤ := by
  rw [concentrationEInv_eq_ofReal_csInf d μ hne]
  exact ENNReal.ofReal_lt_top

/-- When `{r > 0 | concentrationFunction d μ r ≤ ε}` is nonempty, `concentrationInv d μ ε` equals
the real infimum `sInf {r : ℝ | 0 < r ∧ concentrationFunction d μ r ≤ ε}`. -/
theorem concentrationInv_eq_csInf {X : Type*} [MeasurableSpace X]
    (d : X → X → ℝ) (μ : MeasureTheory.Measure X) {ε : ℝ}
    (hne : {r : ℝ | 0 < r ∧ concentrationFunction d μ r ≤ ε}.Nonempty) :
    concentrationInv d μ ε = sInf {r : ℝ | 0 < r ∧ concentrationFunction d μ r ≤ ε} := by
  have hsInf_nonneg : 0 ≤ sInf {r : ℝ | 0 < r ∧ concentrationFunction d μ r ≤ ε} :=
    Real.sInf_nonneg fun r hr ↦ (mem_ofPred.mp hr).1.le
  rw [concentrationInv_def, concentrationEInv_eq_ofReal_csInf d μ hne,
    ENNReal.toReal_ofReal hsInf_nonneg]

/-- On any irreversible metric measure space, `concentrationEInv d μ ε < ⊤` for every `0 < ε`. -/
theorem concentrationEInv_lt_top {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {d : X → X → ℝ} {μ : MeasureTheory.Measure X}
    (hX : IsIrreversibleMetricMeasureSpace d μ) {ε : ℝ} (hε : 0 < ε) :
    concentrationEInv d μ ε < ⊤ := by
  rcases exists_pos_concentrationFunction_le hX hε with ⟨r, hr, hα⟩
  exact concentrationEInv_lt_top_of_nonempty d μ ⟨r, mem_ofPred.mpr ⟨hr, hα⟩⟩

/-- On any irreversible metric measure space and `0 < ε`, `concentrationInv d μ ε` agrees with
`sInf {r : ℝ | 0 < r ∧ concentrationFunction d μ r ≤ ε}`. -/
theorem concentrationInv_eq_csInf_of_pos {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {d : X → X → ℝ} {μ : MeasureTheory.Measure X}
    (hX : IsIrreversibleMetricMeasureSpace d μ) {ε : ℝ} (hε : 0 < ε) :
    concentrationInv d μ ε = sInf {r : ℝ | 0 < r ∧ concentrationFunction d μ r ≤ ε} := by
  rcases exists_pos_concentrationFunction_le hX hε with ⟨r, hr, hα⟩
  exact concentrationInv_eq_csInf d μ ⟨r, mem_ofPred.mpr ⟨hr, hα⟩⟩

/-! ### Observable diameter controlled by the concentration function -/

/-- Extended-real observable-diameter bound in terms of the generalized inverse of the
concentration function:
`\mathrm{ObsDiam}_\mu(X; \varepsilon) \le 2 \alpha_\mu^{-1}(\varepsilon / 2)`. -/
theorem observableEDiam_le_two_mul_concentrationEInv {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {d : X → X → ℝ} {μ : MeasureTheory.Measure X}
    (hX : IsIrreversibleMetricMeasureSpace d μ) (ε : ℝ) :
    observableEDiam d μ ε ≤ 2 * concentrationEInv d μ (ε / 2) := by
  have hprob := hX.isProbability
  rw [observableEDiam_le_iff]
  intro f hf
  have hf_meas : Measurable f := hf.measurable hX
  rcases exists_isMedian μ hf_meas with ⟨m, hm⟩
  rw [concentrationEInv_def, ENNReal.mul_iInf_of_ne two_ne_zero ENNReal.ofNat_ne_top]
  refine le_iInf fun r ↦ ?_
  by_cases hr : 0 < r
  · rw [iInf_pos hr]
    by_cases hα : concentrationFunction d μ r ≤ ε / 2
    · rw [iInf_pos hα]
      let E : Set X := {z : X | r ≤ |f z - m|}
      have hE_meas : MeasurableSet E := by
        have hcont_abs : Measurable (fun z ↦ |f z - m|) :=
          (continuous_abs.comp (continuous_id.sub continuous_const)).measurable.comp hf_meas
        exact hcont_abs measurableSet_Ici
      have hE_bound : μ.real E ≤ ε := by
        have h := measureReal_abs_sub_median_ge_le hX zero_lt_one hf hm hr
        rw [div_one] at h
        linarith
      have hsum := measureReal_add_measureReal_compl (μ := μ) hE_meas
      rw [probReal_univ] at hsum
      let I : Set ℝ := Icc (m - r) (m + r)
      have hsub : Eᶜ ⊆ f ⁻¹' I := by
        intro z hz
        have hlt : |f z - m| < r := not_le.mp (fun hge ↦ hz (mem_ofPred.mpr hge))
        rcases abs_lt.mp hlt with ⟨h1, h2⟩
        exact ⟨by linarith, by linarith⟩
      have hreal_I : 1 - ε ≤ μ.real (f ⁻¹' I) := by
        have hmono : μ.real Eᶜ ≤ μ.real (f ⁻¹' I) := measureReal_mono hsub
        linarith
      have hmeas_I : ENNReal.ofReal (1 - ε) ≤ (μ.map f) I := by
        rw [Measure.map_apply hf_meas measurableSet_Icc]
        calc
          ENNReal.ofReal (1 - ε) ≤ ENNReal.ofReal (μ.real (f ⁻¹' I)) :=
            ENNReal.ofReal_le_ofReal hreal_I
          _ = μ (f ⁻¹' I) := ENNReal.ofReal_toReal (measure_ne_top μ _)
      calc
        partialEDiam (fun a b : ℝ ↦ |a - b|) (μ.map f) ε ≤
            irrevEDiam (fun a b : ℝ ↦ |a - b|) I :=
          partialEDiam_le measurableSet_Icc hmeas_I
        _ = Metric.ediam I := irrevEDiam_abs_sub_eq_ediam I
        _ = ENNReal.ofReal ((m + r) - (m - r)) := Real.ediam_Icc (m - r) (m + r)
        _ = 2 * ENNReal.ofReal r := by
          have hsub_eq : (m + r) - (m - r) = 2 * r := by ring
          rw [hsub_eq, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    · rw [iInf_neg hα, ENNReal.mul_top two_ne_zero]
      exact le_top
  · rw [iInf_neg hr, ENNReal.mul_top two_ne_zero]
    exact le_top

/-- When `{r > 0 | concentrationFunction d μ r ≤ ε / 2}` is nonempty, the extended observable
diameter `observableEDiam d μ ε` is finite. -/
theorem observableEDiam_lt_top_of_nonempty {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {d : X → X → ℝ} {μ : MeasureTheory.Measure X}
    (hX : IsIrreversibleMetricMeasureSpace d μ) {ε : ℝ}
    (hne : {r : ℝ | 0 < r ∧ concentrationFunction d μ r ≤ ε / 2}.Nonempty) :
    observableEDiam d μ ε < ⊤ := by
  refine lt_of_le_of_lt (observableEDiam_le_two_mul_concentrationEInv hX ε) ?_
  exact ENNReal.mul_lt_top (by simp) (concentrationEInv_lt_top_of_nonempty d μ hne)

/-- Real-valued observable-diameter bound when `{r > 0 | concentrationFunction d μ r ≤ ε / 2}` is
nonempty. -/
theorem observableDiam_le_two_mul_concentrationInv_of_nonempty {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {d : X → X → ℝ} {μ : MeasureTheory.Measure X}
    (hX : IsIrreversibleMetricMeasureSpace d μ) {ε : ℝ}
    (hne : {r : ℝ | 0 < r ∧ concentrationFunction d μ r ≤ ε / 2}.Nonempty) :
    observableDiam d μ ε ≤ 2 * concentrationInv d μ (ε / 2) := by
  have hfin : 2 * concentrationEInv d μ (ε / 2) ≠ ⊤ :=
    (ENNReal.mul_lt_top (by simp) (concentrationEInv_lt_top_of_nonempty d μ hne)).ne
  have h := ENNReal.toReal_mono hfin (observableEDiam_le_two_mul_concentrationEInv hX ε)
  rw [observableDiam_def, concentrationInv_def]
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h

/-- On any irreversible metric measure space, `observableEDiam d μ ε < ⊤` for every `0 < ε`. -/
theorem observableEDiam_lt_top {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {d : X → X → ℝ} {μ : MeasureTheory.Measure X}
    (hX : IsIrreversibleMetricMeasureSpace d μ) {ε : ℝ} (hε : 0 < ε) :
    observableEDiam d μ ε < ⊤ := by
  rcases exists_pos_concentrationFunction_le hX (half_pos hε) with ⟨r, hr, hα⟩
  exact observableEDiam_lt_top_of_nonempty hX ⟨r, mem_ofPred.mpr ⟨hr, hα⟩⟩

/-- Real-valued observable-diameter bound on an irreversible metric measure space: for every
`0 < ε`, `\mathrm{ObsDiam}_\mu(X; \varepsilon) \le 2 \alpha_\mu^{-1}(\varepsilon / 2)`. -/
theorem observableDiam_le_two_mul_concentrationInv {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {d : X → X → ℝ} {μ : MeasureTheory.Measure X}
    (hX : IsIrreversibleMetricMeasureSpace d μ) {ε : ℝ} (hε : 0 < ε) :
    observableDiam d μ ε ≤ 2 * concentrationInv d μ (ε / 2) := by
  rcases exists_pos_concentrationFunction_le hX (half_pos hε) with ⟨r, hr, hα⟩
  exact observableDiam_le_two_mul_concentrationInv_of_nonempty hX ⟨r, mem_ofPred.mpr ⟨hr, hα⟩⟩

/-! ### Observable-diameter bounds under normal and exponential concentration -/

/-- Nonnegativity of `Real.log (2 * C / ε)` whenever `0 < ε` and `ε ≤ 2 * C`. -/
theorem log_two_mul_div_nonneg {C ε : ℝ} (hε : 0 < ε) (hεC : ε ≤ 2 * C) :
    0 ≤ Real.log (2 * C / ε) :=
  Real.log_nonneg ((one_le_div hε).mpr hεC)

private lemma log_two_mul_div_pos_of_half_le {C ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hC : (1 / 2 : ℝ) ≤ C) : 0 < Real.log (2 * C / ε) :=
  Real.log_pos ((one_lt_div hε₀).mpr (by linarith))

/-- Under normal concentration with `2 * C ≤ ε`, `concentrationEInv d μ (ε / 2) = 0` and hence
`observableEDiam d μ ε = 0`. -/
theorem observableEDiam_eq_zero_of_hasNormalConcentrationWith_of_le {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] {d : X → X → ℝ} {μ : MeasureTheory.Measure X}
    (hX : IsIrreversibleMetricMeasureSpace d μ) {C c : ℝ}
    (hconc : HasNormalConcentrationWith d μ C c) {ε : ℝ} (hεC : 2 * C ≤ ε) :
    observableEDiam d μ ε = 0 := by
  rcases hasNormalConcentrationWith_iff.mp hconc with ⟨hC, hc, hbound⟩
  have hinv : concentrationEInv d μ (ε / 2) = 0 := by
    apply nonpos_iff_eq_zero.mp
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    rw [zero_add, ← ENNReal.ofReal_coe_nnreal]
    have hδ_pos : (0 : ℝ) < δ := NNReal.coe_pos.mpr hδ
    refine concentrationEInv_le hδ_pos ?_
    have hexp_le : Real.exp (-c * (δ : ℝ) ^ 2) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      have hpos : 0 < c * (δ : ℝ) ^ 2 := mul_pos hc (sq_pos_of_pos hδ_pos)
      linarith
    have h1 : concentrationFunction d μ δ ≤ C * 1 :=
      (hbound δ hδ_pos).trans (mul_le_mul_of_nonneg_left hexp_le hC.le)
    linarith
  refine nonpos_iff_eq_zero.mp ?_
  calc
    observableEDiam d μ ε ≤ 2 * concentrationEInv d μ (ε / 2) :=
      observableEDiam_le_two_mul_concentrationEInv hX ε
    _ = 0 := by rw [hinv, mul_zero]

/-- Extended observable-diameter bound under normal concentration when `0 < ε ≤ 2 * C`:
`observableEDiam d μ ε ≤ ENNReal.ofReal (2 * √((1 / c) * log (2 * C / ε)))`. -/
theorem observableEDiam_le_of_hasNormalConcentrationWith {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {d : X → X → ℝ} {μ : MeasureTheory.Measure X}
    (hX : IsIrreversibleMetricMeasureSpace d μ) {C c : ℝ}
    (hconc : HasNormalConcentrationWith d μ C c) {ε : ℝ} (hε : 0 < ε) (hεC : ε ≤ 2 * C) :
    observableEDiam d μ ε ≤
      ENNReal.ofReal (2 * Real.sqrt ((1 / c) * Real.log (2 * C / ε))) := by
  rcases hεC.lt_or_eq with hlt | rfl
  · rcases hasNormalConcentrationWith_iff.mp hconc with ⟨hC, hc, hbound⟩
    have hratio : 1 < 2 * C / ε := (one_lt_div hε).mpr hlt
    have hlog_pos : 0 < Real.log (2 * C / ε) := Real.log_pos hratio
    have hrad_pos : 0 < (1 / c) * Real.log (2 * C / ε) :=
      mul_pos (one_div_pos.mpr hc) hlog_pos
    let r₀ : ℝ := Real.sqrt ((1 / c) * Real.log (2 * C / ε))
    have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr hrad_pos
    have hr₀_sq : r₀ ^ 2 = (1 / c) * Real.log (2 * C / ε) := Real.sq_sqrt hrad_pos.le
    have hα : concentrationFunction d μ r₀ ≤ ε / 2 := by
      refine (hbound r₀ hr₀_pos).trans ?_
      have hexp_arg : -c * r₀ ^ 2 = Real.log (ε / (2 * C)) := by
        have hmul : -c * ((1 / c) * Real.log (2 * C / ε)) = -Real.log (2 * C / ε) := by
          field_simp [hc.ne']
        have hinv : (2 * C / ε)⁻¹ = ε / (2 * C) := inv_div (2 * C) ε
        rw [hr₀_sq, hmul, ← Real.log_inv, hinv]
      rw [hexp_arg, Real.exp_log (div_pos hε (mul_pos zero_lt_two hC))]
      have heq : C * (ε / (2 * C)) = ε / 2 := by
        field_simp [hC.ne']
      exact heq.le
    calc
      observableEDiam d μ ε ≤ 2 * concentrationEInv d μ (ε / 2) :=
        observableEDiam_le_two_mul_concentrationEInv hX ε
      _ ≤ 2 * ENNReal.ofReal r₀ :=
        mul_le_mul_of_nonneg_left (concentrationEInv_le hr₀_pos hα) zero_le
      _ = ENNReal.ofReal (2 * r₀) := by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  · rw [observableEDiam_eq_zero_of_hasNormalConcentrationWith_of_le hX hconc le_rfl]
    exact zero_le

/-- Real-valued observable-diameter bound under normal concentration when `0 < ε ≤ 2 * C`:
`observableDiam d μ ε ≤ 2 * √((1 / c) * log (2 * C / ε))`. -/
theorem observableDiam_le_of_hasNormalConcentrationWith {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {d : X → X → ℝ} {μ : MeasureTheory.Measure X}
    (hX : IsIrreversibleMetricMeasureSpace d μ) {C c : ℝ}
    (hconc : HasNormalConcentrationWith d μ C c) {ε : ℝ} (hε : 0 < ε) (hεC : ε ≤ 2 * C) :
    observableDiam d μ ε ≤ 2 * Real.sqrt ((1 / c) * Real.log (2 * C / ε)) := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (observableEDiam_le_of_hasNormalConcentrationWith hX hconc hε hεC)
  have hnn : 0 ≤ 2 * Real.sqrt ((1 / c) * Real.log (2 * C / ε)) :=
    mul_nonneg zero_le_two (Real.sqrt_nonneg _)
  rw [observableDiam_def]
  rwa [ENNReal.toReal_ofReal hnn] at h

/-- Under normal concentration with `0 < ε ≤ 2 * C`, `(1 / c) * log (2 * C / ε)` is nonnegative and
`observableDiam d μ ε ≤ 2 * √((1 / c) * log (2 * C / ε))`. -/
theorem observableDiam_le_of_hasNormalConcentrationWith_of_le {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] {d : X → X → ℝ} {μ : MeasureTheory.Measure X}
    (hX : IsIrreversibleMetricMeasureSpace d μ) {C c : ℝ}
    (hconc : HasNormalConcentrationWith d μ C c) {ε : ℝ}
    (hε : 0 < ε) (hεC : ε ≤ 2 * C) :
    0 ≤ (1 / c) * Real.log (2 * C / ε) ∧
      observableDiam d μ ε ≤ 2 * Real.sqrt ((1 / c) * Real.log (2 * C / ε)) :=
  ⟨mul_nonneg (one_div_nonneg.mpr hconc.c_pos.le) (log_two_mul_div_nonneg hε hεC),
    observableDiam_le_of_hasNormalConcentrationWith hX hconc hε hεC⟩

/-- Under normal concentration with `1 / 2 ≤ C` and `0 < ε < 1`, the radicand
`(1 / c) * log (2 * C / ε)` is strictly positive and
`observableDiam d μ ε ≤ 2 * √((1 / c) * log (2 * C / ε))`. -/
theorem observableDiam_le_of_hasNormalConcentrationWith_of_half_le {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] {d : X → X → ℝ} {μ : MeasureTheory.Measure X}
    (hX : IsIrreversibleMetricMeasureSpace d μ) {C c : ℝ}
    (hconc : HasNormalConcentrationWith d μ C c) {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hC : (1 / 2 : ℝ) ≤ C) :
    0 < (1 / c) * Real.log (2 * C / ε) ∧
      observableDiam d μ ε ≤ 2 * Real.sqrt ((1 / c) * Real.log (2 * C / ε)) :=
  ⟨mul_pos (one_div_pos.mpr hconc.c_pos) (log_two_mul_div_pos_of_half_le hε₀ hε₁ hC),
    observableDiam_le_of_hasNormalConcentrationWith hX hconc hε₀ (by linarith)⟩

/-- Existential normal-concentration bound on the observable diameter, with `C ≥ 1 / 2` so that
every `0 < ε ≤ 2 * C` (in particular every `0 < ε < 1`) has nonnegative radicand
`(1 / c) * log (2 * C / ε)`. -/
theorem exists_observableDiam_le_of_hasNormalConcentration {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {d : X → X → ℝ} {μ : MeasureTheory.Measure X}
    (hX : IsIrreversibleMetricMeasureSpace d μ) (hconc : HasNormalConcentration d μ) :
    ∃ C ≥ (1 / 2 : ℝ), ∃ c > 0, ∀ ε : ℝ, 0 < ε → ε ≤ 2 * C →
      observableDiam d μ ε ≤ 2 * Real.sqrt ((1 / c) * Real.log (2 * C / ε)) := by
  rcases hasNormalConcentration_iff.mp hconc with ⟨C, c, hCc⟩
  have hCc' : HasNormalConcentrationWith d μ (max C (1 / 2)) c := by
    refine hasNormalConcentrationWith_iff.mpr
      ⟨lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_right _ _), hCc.c_pos,
        fun r hr ↦ (hCc.bound hr).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))⟩
  exact ⟨max C (1 / 2), le_max_right _ _, c, hCc.c_pos,
    fun _ hε hεC ↦ observableDiam_le_of_hasNormalConcentrationWith hX hCc' hε hεC⟩

/-- Under exponential concentration with `2 * C ≤ ε`, `concentrationEInv d μ (ε / 2) = 0` and
hence `observableEDiam d μ ε = 0`. -/
theorem observableEDiam_eq_zero_of_hasExponentialConcentrationWith_of_le {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] {d : X → X → ℝ} {μ : MeasureTheory.Measure X}
    (hX : IsIrreversibleMetricMeasureSpace d μ) {C c : ℝ}
    (hconc : HasExponentialConcentrationWith d μ C c) {ε : ℝ} (hεC : 2 * C ≤ ε) :
    observableEDiam d μ ε = 0 := by
  rcases hasExponentialConcentrationWith_iff.mp hconc with ⟨hC, hc, hbound⟩
  have hinv : concentrationEInv d μ (ε / 2) = 0 := by
    apply nonpos_iff_eq_zero.mp
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    rw [zero_add, ← ENNReal.ofReal_coe_nnreal]
    have hδ_pos : (0 : ℝ) < δ := NNReal.coe_pos.mpr hδ
    refine concentrationEInv_le hδ_pos ?_
    have hexp_le : Real.exp (-c * (δ : ℝ)) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      have hpos : 0 < c * (δ : ℝ) := mul_pos hc hδ_pos
      linarith
    have h1 : concentrationFunction d μ δ ≤ C * 1 :=
      (hbound δ hδ_pos).trans (mul_le_mul_of_nonneg_left hexp_le hC.le)
    linarith
  refine nonpos_iff_eq_zero.mp ?_
  calc
    observableEDiam d μ ε ≤ 2 * concentrationEInv d μ (ε / 2) :=
      observableEDiam_le_two_mul_concentrationEInv hX ε
    _ = 0 := by rw [hinv, mul_zero]

/-- Extended observable-diameter bound under exponential concentration when `0 < ε ≤ 2 * C`:
`observableEDiam d μ ε ≤ ENNReal.ofReal ((2 / c) * log (2 * C / ε))`. -/
theorem observableEDiam_le_of_hasExponentialConcentrationWith {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {d : X → X → ℝ} {μ : MeasureTheory.Measure X}
    (hX : IsIrreversibleMetricMeasureSpace d μ) {C c : ℝ}
    (hconc : HasExponentialConcentrationWith d μ C c) {ε : ℝ} (hε : 0 < ε) (hεC : ε ≤ 2 * C) :
    observableEDiam d μ ε ≤ ENNReal.ofReal ((2 / c) * Real.log (2 * C / ε)) := by
  rcases hεC.lt_or_eq with hlt | rfl
  · rcases hasExponentialConcentrationWith_iff.mp hconc with ⟨hC, hc, hbound⟩
    have hratio : 1 < 2 * C / ε := (one_lt_div hε).mpr hlt
    have hlog_pos : 0 < Real.log (2 * C / ε) := Real.log_pos hratio
    let r₀ : ℝ := (1 / c) * Real.log (2 * C / ε)
    have hr₀_pos : 0 < r₀ := mul_pos (one_div_pos.mpr hc) hlog_pos
    have hα : concentrationFunction d μ r₀ ≤ ε / 2 := by
      refine (hbound r₀ hr₀_pos).trans ?_
      have hexp_arg : -c * r₀ = Real.log (ε / (2 * C)) := by
        have hmul : -c * ((1 / c) * Real.log (2 * C / ε)) = -Real.log (2 * C / ε) := by
          field_simp [hc.ne']
        have hinv : (2 * C / ε)⁻¹ = ε / (2 * C) := inv_div (2 * C) ε
        rw [hmul, ← Real.log_inv, hinv]
      rw [hexp_arg, Real.exp_log (div_pos hε (mul_pos zero_lt_two hC))]
      have heq : C * (ε / (2 * C)) = ε / 2 := by
        field_simp [hC.ne']
      exact heq.le
    calc
      observableEDiam d μ ε ≤ 2 * concentrationEInv d μ (ε / 2) :=
        observableEDiam_le_two_mul_concentrationEInv hX ε
      _ ≤ 2 * ENNReal.ofReal r₀ :=
        mul_le_mul_of_nonneg_left (concentrationEInv_le hr₀_pos hα) zero_le
      _ = ENNReal.ofReal ((2 / c) * Real.log (2 * C / ε)) := by
        have htwo : 2 * r₀ = (2 / c) * Real.log (2 * C / ε) := by
          dsimp [r₀]
          ring
        rw [← htwo, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  · rw [observableEDiam_eq_zero_of_hasExponentialConcentrationWith_of_le hX hconc le_rfl]
    exact zero_le

/-- Real-valued observable-diameter bound under exponential concentration when `0 < ε ≤ 2 * C`:
`observableDiam d μ ε ≤ (2 / c) * log (2 * C / ε)`. -/
theorem observableDiam_le_of_hasExponentialConcentrationWith {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {d : X → X → ℝ} {μ : MeasureTheory.Measure X}
    (hX : IsIrreversibleMetricMeasureSpace d μ) {C c : ℝ}
    (hconc : HasExponentialConcentrationWith d μ C c) {ε : ℝ}
    (hε : 0 < ε) (hεC : ε ≤ 2 * C) :
    observableDiam d μ ε ≤ (2 / c) * Real.log (2 * C / ε) := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (observableEDiam_le_of_hasExponentialConcentrationWith hX hconc hε hεC)
  have hnn : 0 ≤ (2 / c) * Real.log (2 * C / ε) :=
    mul_nonneg (div_nonneg zero_le_two hconc.c_pos.le) (log_two_mul_div_nonneg hε hεC)
  rw [observableDiam_def]
  rwa [ENNReal.toReal_ofReal hnn] at h

/-- Real-valued observable-diameter bound under exponential concentration when `0 < ε < 1` and
`1 / 2 ≤ C`: `observableDiam d μ ε ≤ (2 / c) * log (2 * C / ε)`. -/
theorem observableDiam_le_of_hasExponentialConcentrationWith_of_half_le {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] {d : X → X → ℝ} {μ : MeasureTheory.Measure X}
    (hX : IsIrreversibleMetricMeasureSpace d μ) {C c : ℝ}
    (hconc : HasExponentialConcentrationWith d μ C c) {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hC : (1 / 2 : ℝ) ≤ C) :
    observableDiam d μ ε ≤ (2 / c) * Real.log (2 * C / ε) :=
  observableDiam_le_of_hasExponentialConcentrationWith hX hconc hε₀ (by linarith)

/-- Existential extended observable-diameter bound under exponential concentration, with
`C ≥ 1 / 2` so that every `0 < ε ≤ 2 * C` (in particular every `0 < ε < 1`) has nonnegative
`(2 / c) * log (2 * C / ε)`. -/
theorem exists_observableEDiam_le_of_hasExponentialConcentration {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] {d : X → X → ℝ} {μ : MeasureTheory.Measure X}
    (hX : IsIrreversibleMetricMeasureSpace d μ) (hconc : HasExponentialConcentration d μ) :
    ∃ C ≥ (1 / 2 : ℝ), ∃ c > 0, ∀ ε : ℝ, 0 < ε → ε ≤ 2 * C →
      observableEDiam d μ ε ≤ ENNReal.ofReal ((2 / c) * Real.log (2 * C / ε)) := by
  rcases hasExponentialConcentration_iff.mp hconc with ⟨C, c, hCc⟩
  have hCc' : HasExponentialConcentrationWith d μ (max C (1 / 2)) c := by
    refine hasExponentialConcentrationWith_iff.mpr
      ⟨lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_right _ _), hCc.c_pos,
        fun r hr ↦ (hCc.bound hr).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))⟩
  exact ⟨max C (1 / 2), le_max_right _ _, c, hCc.c_pos,
    fun _ hε hεC ↦ observableEDiam_le_of_hasExponentialConcentrationWith hX hCc' hε hεC⟩

end Papers.arxiv_2512_00703
