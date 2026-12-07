module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Earnest Akofor, "Set-valued metrics and generalized Hausdorff distances", arXiv:2503.10815
(2026-03-11), https://arxiv.org/abs/2503.10815. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.Topology.MetricSpace.RegularSemimetric
public import PaperLib.Topology.UniformSpace.Premetric
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Algebra.Order.Module.Basic
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Order.Ring.Defs

/-!
# Generalized Extended Metrics and Ordered Algebraic Structures

Formalizes the extended-real distance hierarchy (metrics, distances, pseudometrics, quasimetrics,
and semimetrics) and their canonical conversions (`Definition MetricDfn`, `Remark SemiMetConv`),
together with positive-cone characterizations and monotonicity laws for partially ordered abelian
groups, rings, and modules (`Definition OrdAbelGrp`) from Section 2 of Earnest Akofor,
*Set-valued metrics and generalized Hausdorff distances* (`arXiv:2503.10815`, `2026-03-11`).

## Main declarations

- `IsEDistanceFun`, `IsEPseudometricFun`, `IsEQuasimetricFun`, `IsESemimetricFun`, `IsEMetricFun`:
  extended-real (`ℝ≥0∞`-valued) distance predicates and bridges to `EMetricSpace` and
  `QuasiUniformity`.
- `IsEPseudometricFun.setoid`, `IsEPseudometricFun.quotientEMetricSpace`:
  quotient metric space $[Z]$ induced by a reflexive extended pseudometric.
- `symmMaxEDist`, `symmAddEDist`, `IsEQuasimetricFun.symmMaxEMetricSpace`,
  `IsEQuasimetricFun.symmAddEMetricSpace`:
  symmetric metric spaces induced by an extended quasimetric.
- `chainSumEDist`, `chainInfEDist`, `IsESemimetricFun.chainInfEDist_le`,
  `IsESemimetricFun.isEPseudometricFun_chainInfEDist`:
  finite-chain infimum pseudometric $d_{ps}(z, z') \le d_s(z, z')$ induced by an extended
  semimetric.
- `IsPositiveCone`, `isPositiveCone_nonneg`, `partialOrderOfPositiveCone`,
  `posMulMono_and_mulPosMono_iff_positiveCone_mul`, `isOrderedRing_iff_positiveCone_mul`,
  `posSMulMono_iff_positiveCone_smul`:
  positive-cone characterizations of ordered abelian groups, ordered rings, and ordered modules.

## Source correspondence

- `SvMetricsGenHausDist.tex` (Section 2, lines 213–235 and 323–331):
  - `Definition 2.1 (MetricDfn)` (`IsEDistanceFun`, `IsEPseudometricFun`, `IsEQuasimetricFun`,
    `IsESemimetricFun`, `IsEMetricFun`)
  - `Remark 2.2 (SemiMetConv)`, `Eq. (2.1) (SemiPseudEq)`
    (`IsEPseudometricFun.quotientEMetricSpace`, `IsEQuasimetricFun.symmMaxEMetricSpace`,
    `IsEQuasimetricFun.symmAddEMetricSpace`, `chainInfEDist`)
  - `Definition 2.8 (OrdAbelGrp)` (`IsPositiveCone`, `partialOrderOfPositiveCone`,
    `posMulMono_and_mulPosMono_iff_positiveCone_mul`, `isOrderedRing_iff_positiveCone_mul`,
    `posSMulMono_iff_positiveCone_smul`)
-/

public section

namespace Papers.arxiv_2503_10815

open Metric
open scoped ENNReal

/-! ### Extended-Real Distance Hierarchy (`Definition MetricDfn`) -/

section ExtendedHierarchy

variable {Z : Type*}

/-- An extended-real distance function `d : Z → Z → ℝ≥0∞` is a *distance* if it is symmetric and
vanishes on the diagonal (`d x x = 0`). Nonnegativity holds automatically in `ℝ≥0∞`. -/
@[expose] def IsEDistanceFun (d : Z → Z → ℝ≥0∞) : Prop :=
  (∀ x y, d x y = d y x) ∧ ∀ x, d x x = 0

/-- Definitional unfolding of `Metric.IsEDistanceFun`. -/
theorem isEDistanceFun_def (d : Z → Z → ℝ≥0∞) :
    IsEDistanceFun d = ((∀ x y, d x y = d y x) ∧ ∀ x, d x x = 0) := rfl

@[simp, grind =]
theorem isEDistanceFun_iff {d : Z → Z → ℝ≥0∞} :
    IsEDistanceFun d ↔ (∀ x y, d x y = d y x) ∧ ∀ x, d x x = 0 := Iff.rfl

/-- An extended-real function `d : Z → Z → ℝ≥0∞` is a *pseudometric* if it is symmetric,
vanishes on the diagonal, and satisfies the triangle inequality. -/
@[expose] def IsEPseudometricFun (d : Z → Z → ℝ≥0∞) : Prop :=
  (∀ x y, d x y = d y x) ∧ (∀ x y z, d x y ≤ d x z + d z y) ∧ ∀ x, d x x = 0

/-- Definitional unfolding of `Metric.IsEPseudometricFun`. -/
theorem isEPseudometricFun_def (d : Z → Z → ℝ≥0∞) :
    IsEPseudometricFun d =
      ((∀ x y, d x y = d y x) ∧ (∀ x y z, d x y ≤ d x z + d z y) ∧ ∀ x, d x x = 0) := rfl

@[simp, grind =]
theorem isEPseudometricFun_iff {d : Z → Z → ℝ≥0∞} :
    IsEPseudometricFun d ↔
      (∀ x y, d x y = d y x) ∧ (∀ x y z, d x y ≤ d x z + d z y) ∧ ∀ x, d x x = 0 := Iff.rfl

/-- An extended-real function `d : Z → Z → ℝ≥0∞` is a *quasimetric* if it satisfies the triangle
inequality and faithfulness (`d x y = 0 ↔ x = y`). -/
@[expose] def IsEQuasimetricFun (d : Z → Z → ℝ≥0∞) : Prop :=
  (∀ x y z, d x y ≤ d x z + d z y) ∧ ∀ x y, d x y = 0 ↔ x = y

/-- Definitional unfolding of `Metric.IsEQuasimetricFun`. -/
theorem isEQuasimetricFun_def (d : Z → Z → ℝ≥0∞) :
    IsEQuasimetricFun d = ((∀ x y z, d x y ≤ d x z + d z y) ∧ ∀ x y, d x y = 0 ↔ x = y) := rfl

@[simp, grind =]
theorem isEQuasimetricFun_iff {d : Z → Z → ℝ≥0∞} :
    IsEQuasimetricFun d ↔ (∀ x y z, d x y ≤ d x z + d z y) ∧ ∀ x y, d x y = 0 ↔ x = y := Iff.rfl

/-- An extended-real function `d : Z → Z → ℝ≥0∞` is a *semimetric* if it is symmetric and
faithful (`d x y = 0 ↔ x = y`). -/
@[expose] def IsESemimetricFun (d : Z → Z → ℝ≥0∞) : Prop :=
  (∀ x y, d x y = d y x) ∧ ∀ x y, d x y = 0 ↔ x = y

/-- Definitional unfolding of `Metric.IsESemimetricFun`. -/
theorem isESemimetricFun_def (d : Z → Z → ℝ≥0∞) :
    IsESemimetricFun d = ((∀ x y, d x y = d y x) ∧ ∀ x y, d x y = 0 ↔ x = y) := rfl

@[simp, grind =]
theorem isESemimetricFun_iff {d : Z → Z → ℝ≥0∞} :
    IsESemimetricFun d ↔ (∀ x y, d x y = d y x) ∧ ∀ x y, d x y = 0 ↔ x = y := Iff.rfl

/-- An extended-real function `d : Z → Z → ℝ≥0∞` is a *metric* if it is symmetric, satisfies the
triangle inequality, and is faithful (`d x y = 0 ↔ x = y`). -/
@[expose] def IsEMetricFun (d : Z → Z → ℝ≥0∞) : Prop :=
  (∀ x y, d x y = d y x) ∧ (∀ x y z, d x y ≤ d x z + d z y) ∧ ∀ x y, d x y = 0 ↔ x = y

/-- Definitional unfolding of `Metric.IsEMetricFun`. -/
theorem isEMetricFun_def (d : Z → Z → ℝ≥0∞) :
    IsEMetricFun d =
      ((∀ x y, d x y = d y x) ∧ (∀ x y z, d x y ≤ d x z + d z y) ∧ ∀ x y, d x y = 0 ↔ x = y) :=
  rfl

@[simp, grind =]
theorem isEMetricFun_iff {d : Z → Z → ℝ≥0∞} :
    IsEMetricFun d ↔
      (∀ x y, d x y = d y x) ∧ (∀ x y z, d x y ≤ d x z + d z y) ∧ ∀ x y, d x y = 0 ↔ x = y :=
  Iff.rfl

theorem IsEMetricFun.isEPseudometricFun {d : Z → Z → ℝ≥0∞} (hd : IsEMetricFun d) :
    IsEPseudometricFun d :=
  ⟨hd.1, hd.2.1, fun x ↦ (hd.2.2 x x).mpr rfl⟩

theorem IsEMetricFun.isEQuasimetricFun {d : Z → Z → ℝ≥0∞} (hd : IsEMetricFun d) :
    IsEQuasimetricFun d :=
  ⟨hd.2.1, hd.2.2⟩

theorem IsEMetricFun.isESemimetricFun {d : Z → Z → ℝ≥0∞} (hd : IsEMetricFun d) :
    IsESemimetricFun d :=
  ⟨hd.1, hd.2.2⟩

theorem IsEPseudometricFun.isEDistanceFun {d : Z → Z → ℝ≥0∞} (hd : IsEPseudometricFun d) :
    IsEDistanceFun d :=
  ⟨hd.1, hd.2.2⟩

theorem IsESemimetricFun.isEDistanceFun {d : Z → Z → ℝ≥0∞} (hd : IsESemimetricFun d) :
    IsEDistanceFun d :=
  ⟨hd.1, fun x ↦ (hd.2 x x).mpr rfl⟩

theorem isEMetricFun_edist [EMetricSpace Z] : IsEMetricFun (edist : Z → Z → ℝ≥0∞) :=
  ⟨edist_comm, fun x y z ↦ edist_triangle x z y, fun _ _ ↦ edist_eq_zero⟩

theorem isEPseudometricFun_edist [PseudoEMetricSpace Z] :
    IsEPseudometricFun (edist : Z → Z → ℝ≥0∞) :=
  ⟨edist_comm, fun x y z ↦ edist_triangle x z y, edist_self⟩

/-- Construct an `EMetricSpace` on `Z` from `IsEMetricFun d`. -/
@[expose, instance_reducible]
noncomputable def IsEMetricFun.toEMetricSpace {d : Z → Z → ℝ≥0∞} (hd : IsEMetricFun d) :
    EMetricSpace Z where
  edist := d
  edist_self x := (hd.2.2 x x).mpr rfl
  edist_comm := hd.1
  edist_triangle x y z := hd.2.1 x z y
  eq_of_edist_eq_zero h := (hd.2.2 _ _).mp h

/-- Bridge from real-valued `QuasiUniformity.IsPseudometric` to `IsEPseudometricFun`. -/
theorem isEPseudometricFun_ofReal_of_isPseudometric {d : Z → Z → ℝ}
    (hd : QuasiUniformity.IsPseudometric d) :
    IsEPseudometricFun (fun x y ↦ ENNReal.ofReal (d x y)) := by
  refine ⟨fun x y ↦ congrArg ENNReal.ofReal (hd.symm x y), fun x y z ↦ ?_,
    fun x ↦ by simp [hd.isQuasiPseudometric.isPremetric.self]⟩
  calc
    ENNReal.ofReal (d x y) ≤ ENNReal.ofReal (d x z + d z y) :=
      ENNReal.ofReal_le_ofReal (hd.isQuasiPseudometric.triangle x z y)
    _ = ENNReal.ofReal (d x z) + ENNReal.ofReal (d z y) :=
      ENNReal.ofReal_add (hd.isQuasiPseudometric.isPremetric.nonneg x z)
        (hd.isQuasiPseudometric.isPremetric.nonneg z y)

/-- Bridge from real-valued `Metric.IsWeakMetric` to `IsEQuasimetricFun`. -/
theorem isEQuasimetricFun_ofReal_of_isWeakMetric {d : Z → Z → ℝ} (hd : IsWeakMetric d) :
    IsEQuasimetricFun (fun x y ↦ ENNReal.ofReal (d x y)) := by
  refine ⟨fun x y z ↦ ?_, fun x y ↦ ?_⟩
  · calc
      ENNReal.ofReal (d x y) ≤ ENNReal.ofReal (d x z + d z y) :=
        ENNReal.ofReal_le_ofReal (hd.triangle x z y)
      _ = ENNReal.ofReal (d x z) + ENNReal.ofReal (d z y) :=
        ENNReal.ofReal_add (hd.nonneg x z) (hd.nonneg z y)
  · rw [ENNReal.ofReal_eq_zero]
    exact ⟨fun h ↦ hd.eq_of_eq_zero (le_antisymm h (hd.nonneg x y)), fun h ↦ by simp [h, hd.self]⟩

/-- Bridge from real-valued `Metric.IsSemimetric` to `IsESemimetricFun`. -/
theorem isESemimetricFun_ofReal_of_isSemimetric {d : Z → Z → ℝ} (hd : IsSemimetric d) :
    IsESemimetricFun (fun x y ↦ ENNReal.ofReal (d x y)) := by
  refine ⟨fun x y ↦ congrArg ENNReal.ofReal (hd.comm x y), fun x y ↦ ?_⟩
  rw [ENNReal.ofReal_eq_zero]
  exact ⟨fun h ↦ hd.eq_zero_iff.mp (le_antisymm h (hd.nonneg x y)),
    fun h ↦ by simp [h, hd.self]⟩

end ExtendedHierarchy

/-! ### Conversions in `Remark SemiMetConv` -/

section Conversions

variable {Z : Type*}

/-- Equivalence relation `d z z' = 0` generated by an extended pseudometric
(`Remark SemiMetConv`, bullet 1). -/
@[expose] def IsEPseudometricFun.setoid {d : Z → Z → ℝ≥0∞} (hd : IsEPseudometricFun d) :
    Setoid Z where
  r x y := d x y = 0
  iseqv :=
    { refl := fun x ↦ hd.2.2 x
      symm := fun {x y} h ↦ by rwa [hd.1]
      trans := fun {x y z} hxy hyz ↦ by
        have hle := hd.2.1 x z y
        rw [hxy, hyz, add_zero] at hle
        exact le_antisymm hle zero_le }

lemma IsEPseudometricFun.eq_of_setoid {d : Z → Z → ℝ≥0∞} (hd : IsEPseudometricFun d)
    {x₁ x₂ y₁ y₂ : Z} (hx : d x₁ x₂ = 0) (hy : d y₁ y₂ = 0) : d x₁ y₁ = d x₂ y₂ := by
  refine le_antisymm ?_ ?_
  · calc
      d x₁ y₁ ≤ d x₁ x₂ + d x₂ y₁ := hd.2.1 x₁ y₁ x₂
      _ = d x₂ y₁ := by rw [hx, zero_add]
      _ ≤ d x₂ y₂ + d y₂ y₁ := hd.2.1 x₂ y₁ y₂
      _ = d x₂ y₂ := by rw [hd.1 y₂ y₁, hy, add_zero]
  · calc
      d x₂ y₂ ≤ d x₂ x₁ + d x₁ y₂ := hd.2.1 x₂ y₂ x₁
      _ = d x₁ y₂ := by rw [hd.1 x₂ x₁, hx, zero_add]
      _ ≤ d x₁ y₁ + d y₁ y₂ := hd.2.1 x₁ y₂ y₁
      _ = d x₁ y₁ := by rw [hy, add_zero]

/-- Induced extended distance on the quotient `[Z]` of an extended pseudometric
(`Remark SemiMetConv`, bullet 1). -/
@[expose] def IsEPseudometricFun.quotientEDist {d : Z → Z → ℝ≥0∞} (hd : IsEPseudometricFun d) :
    Quotient hd.setoid → Quotient hd.setoid → ℝ≥0∞ :=
  Quotient.lift₂ d fun _ _ _ _ hx hy ↦ hd.eq_of_setoid hx hy

@[simp, grind =]
theorem IsEPseudometricFun.quotientEDist_mk {d : Z → Z → ℝ≥0∞} (hd : IsEPseudometricFun d)
    (x y : Z) : hd.quotientEDist ⟦x⟧ ⟦y⟧ = d x y := rfl

/-- The quotient `[Z]` equipped with `quotientEDist` is an `EMetricSpace` (`Remark SemiMetConv`,
bullet 1). -/
@[expose, instance_reducible]
noncomputable def IsEPseudometricFun.quotientEMetricSpace {d : Z → Z → ℝ≥0∞}
    (hd : IsEPseudometricFun d) : EMetricSpace (Quotient hd.setoid) where
  edist := hd.quotientEDist
  edist_self := Quotient.ind fun x ↦ hd.2.2 x
  edist_comm := Quotient.ind₂ fun x y ↦ hd.1 x y
  edist_triangle := fun a b c ↦
    Quotient.inductionOn₃ a b c fun x y z ↦ hd.2.1 x z y
  eq_of_edist_eq_zero := fun {a b} ↦
    Quotient.inductionOn₂ a b fun _ _ h ↦ Quotient.sound h

/-- Max-symmetrization `max (d z z') (d z' z)` of an extended quasimetric (`Remark SemiMetConv`,
bullet 2). -/
@[expose] def symmMaxEDist (d : Z → Z → ℝ≥0∞) (x y : Z) : ℝ≥0∞ := max (d x y) (d y x)

/-- Definitional unfolding of `Metric.symmMaxEDist`. -/
theorem symmMaxEDist_def (d : Z → Z → ℝ≥0∞) (x y : Z) :
    symmMaxEDist d x y = max (d x y) (d y x) := rfl

@[simp, grind =]
theorem symmMaxEDist_apply (d : Z → Z → ℝ≥0∞) (x y : Z) :
    symmMaxEDist d x y = max (d x y) (d y x) := rfl

/-- Sum-symmetrization `d z z' + d z' z` of an extended quasimetric (`Remark SemiMetConv`,
bullet 2). -/
@[expose] def symmAddEDist (d : Z → Z → ℝ≥0∞) (x y : Z) : ℝ≥0∞ := d x y + d y x

/-- Definitional unfolding of `Metric.symmAddEDist`. -/
theorem symmAddEDist_def (d : Z → Z → ℝ≥0∞) (x y : Z) :
    symmAddEDist d x y = d x y + d y x := rfl

@[simp, grind =]
theorem symmAddEDist_apply (d : Z → Z → ℝ≥0∞) (x y : Z) :
    symmAddEDist d x y = d x y + d y x := rfl

/-- Max-symmetrization of an extended quasimetric is an extended metric (`Remark SemiMetConv`,
bullet 2). -/
theorem IsEQuasimetricFun.isEMetricFun_symmMaxEDist {d : Z → Z → ℝ≥0∞}
    (hd : IsEQuasimetricFun d) : IsEMetricFun (symmMaxEDist d) := by
  refine ⟨fun x y ↦ max_comm _ _, fun x y z ↦ max_le ?_ ?_, fun x y ↦ ?_⟩
  · exact (hd.1 x y z).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (hd.1 y x z).trans ((add_comm _ _).le.trans (add_le_add (le_max_right _ _)
      (le_max_right _ _)))
  · exact ⟨fun h ↦ (hd.2 _ _).mp (le_antisymm ((le_max_left _ _).trans_eq h) zero_le),
      fun h ↦ by simp [symmMaxEDist, (hd.2 _ _).mpr h, (hd.2 _ _).mpr h.symm]⟩

/-- Sum-symmetrization of an extended quasimetric is an extended metric (`Remark SemiMetConv`,
bullet 2). -/
theorem IsEQuasimetricFun.isEMetricFun_symmAddEDist {d : Z → Z → ℝ≥0∞}
    (hd : IsEQuasimetricFun d) : IsEMetricFun (symmAddEDist d) := by
  refine ⟨fun x y ↦ add_comm _ _, fun x y z ↦ ?_, fun x y ↦ ?_⟩
  · calc
      d x y + d y x ≤ (d x z + d z y) + (d y z + d z x) := add_le_add (hd.1 x y z) (hd.1 y x z)
      _ = (d x z + d z x) + (d z y + d y z) := by ring
  · simp only [symmAddEDist, add_eq_zero, hd.2]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.symm⟩⟩

/-- `EMetricSpace` induced by max-symmetrizing an extended quasimetric. -/
@[expose, instance_reducible]
noncomputable def IsEQuasimetricFun.symmMaxEMetricSpace {d : Z → Z → ℝ≥0∞}
    (hd : IsEQuasimetricFun d) : EMetricSpace Z :=
  hd.isEMetricFun_symmMaxEDist.toEMetricSpace

/-- `EMetricSpace` induced by sum-symmetrizing an extended quasimetric. -/
@[expose, instance_reducible]
noncomputable def IsEQuasimetricFun.symmAddEMetricSpace {d : Z → Z → ℝ≥0∞}
    (hd : IsEQuasimetricFun d) : EMetricSpace Z :=
  hd.isEMetricFun_symmAddEDist.toEMetricSpace

/-- Extended chain sum along intermediate points `l : List Z` from `z` to `z'`. -/
@[expose] def chainSumEDist (d : Z → Z → ℝ≥0∞) (z : Z) : List Z → Z → ℝ≥0∞
  | [], z' => d z z'
  | w :: l, z' => d z w + chainSumEDist d w l z'

@[simp, grind =]
theorem chainSumEDist_nil (d : Z → Z → ℝ≥0∞) (z z' : Z) :
    chainSumEDist d z [] z' = d z z' := rfl

@[simp, grind =]
theorem chainSumEDist_cons (d : Z → Z → ℝ≥0∞) (z w : Z) (l : List Z) (z' : Z) :
    chainSumEDist d z (w :: l) z' = d z w + chainSumEDist d w l z' := rfl

private lemma chainSumEDist_append (d : Z → Z → ℝ≥0∞) (z : Z) (l₁ : List Z) (m : Z)
    (l₂ : List Z) (z' : Z) :
    chainSumEDist d z (l₁ ++ m :: l₂) z' =
      chainSumEDist d z l₁ m + chainSumEDist d m l₂ z' := by
  induction l₁ generalizing z with
  | nil => simp
  | cons a t ih =>
    simp [chainSumEDist_cons, ih, add_assoc]

private lemma chainSumEDist_reverse {d : Z → Z → ℝ≥0∞} (hsymm : ∀ x y, d x y = d y x)
    (z : Z) (l : List Z) (z' : Z) :
    chainSumEDist d z' l.reverse z = chainSumEDist d z l z' := by
  induction l generalizing z with
  | nil => simp [hsymm]
  | cons a t ih =>
    rw [List.reverse_cons]
    have h := chainSumEDist_append d z' t.reverse a [] z
    simp only [chainSumEDist_nil, hsymm a z] at h
    rw [h, ih, chainSumEDist_cons, hsymm z a, add_comm]

/-- Finite-chain infimum pseudometric `d_ps` induced by an extended semimetric (`Eq. (SemiPseudEq)`
in `Remark SemiMetConv`, bullet 3). -/
@[expose] noncomputable def chainInfEDist (d : Z → Z → ℝ≥0∞) (z z' : Z) : ℝ≥0∞ :=
  ⨅ l : List Z, chainSumEDist d z l z'

/-- Definitional unfolding of `Metric.chainInfEDist`. -/
theorem chainInfEDist_def (d : Z → Z → ℝ≥0∞) (z z' : Z) :
    chainInfEDist d z z' = ⨅ l : List Z, chainSumEDist d z l z' := rfl

/-- The chain-infimum pseudometric is bounded above by the original semimetric
(`Eq. (SemiPseudEq)`). -/
theorem chainInfEDist_le (d : Z → Z → ℝ≥0∞) (z z' : Z) :
    chainInfEDist d z z' ≤ d z z' :=
  iInf_le (fun l ↦ chainSumEDist d z l z') []

/-- Symmetry of `chainInfEDist` whenever `d` is symmetric. -/
theorem chainInfEDist_comm {d : Z → Z → ℝ≥0∞} (hsymm : ∀ x y, d x y = d y x) (z z' : Z) :
    chainInfEDist d z z' = chainInfEDist d z' z := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun l ↦ ?_
    calc
      chainInfEDist d z z' ≤ chainSumEDist d z l.reverse z' := iInf_le _ l.reverse
      _ = chainSumEDist d z' l z := by
        simpa [List.reverse_reverse] using chainSumEDist_reverse hsymm z' l z
  · refine le_iInf fun l ↦ ?_
    calc
      chainInfEDist d z' z ≤ chainSumEDist d z' l.reverse z := iInf_le _ l.reverse
      _ = chainSumEDist d z l z' := chainSumEDist_reverse hsymm z l z'

/-- Triangle inequality for `chainInfEDist`. -/
theorem chainInfEDist_triangle (d : Z → Z → ℝ≥0∞) (x y z : Z) :
    chainInfEDist d x y ≤ chainInfEDist d x z + chainInfEDist d z y := by
  rw [chainInfEDist_def d x z, ENNReal.iInf_add]
  refine le_iInf fun l₁ ↦ ?_
  rw [chainInfEDist_def d z y, ENNReal.add_iInf]
  refine le_iInf fun l₂ ↦ ?_
  calc
    chainInfEDist d x y ≤ chainSumEDist d x (l₁ ++ z :: l₂) y := iInf_le _ (l₁ ++ z :: l₂)
    _ = chainSumEDist d x l₁ z + chainSumEDist d z l₂ y :=
      chainSumEDist_append d x l₁ z l₂ y

/-- `chainInfEDist d` of an extended semimetric is an extended pseudometric bounded above by `d`
(`Remark SemiMetConv`, bullet 3). -/
theorem IsESemimetricFun.isEPseudometricFun_chainInfEDist {d : Z → Z → ℝ≥0∞}
    (hd : IsESemimetricFun d) : IsEPseudometricFun (chainInfEDist d) := by
  refine ⟨chainInfEDist_comm hd.1, chainInfEDist_triangle d, fun z ↦ ?_⟩
  exact le_antisymm ((chainInfEDist_le d z z).trans_eq ((hd.2 z z).mpr rfl)) zero_le

end Conversions

/-! ### Ordered Abelian Groups, Ordered Rings, and Ordered Modules (`Definition OrdAbelGrp`) -/

section PositiveCone

variable {A : Type*}

/-- Positive-cone axioms (`Definition OrdAbelGrp` footnote) on a subset `P ⊆ A` of an abelian
group `A`: `0 ∈ P`, `a ∈ P ∧ -a ∈ P → a = 0`, and `P + P ⊆ P`. -/
@[expose] def IsPositiveCone [AddCommGroup A] (P : Set A) : Prop :=
  (0 : A) ∈ P ∧ (∀ a, a ∈ P → -a ∈ P → a = 0) ∧ ∀ a ∈ P, ∀ b ∈ P, a + b ∈ P

/-- Definitional unfolding of `Algebra.IsPositiveCone`. -/
theorem isPositiveCone_def [AddCommGroup A] (P : Set A) :
    IsPositiveCone P =
      ((0 : A) ∈ P ∧ (∀ a, a ∈ P → -a ∈ P → a = 0) ∧ ∀ a ∈ P, ∀ b ∈ P, a + b ∈ P) := rfl

@[simp, grind =]
theorem isPositiveCone_iff [AddCommGroup A] {P : Set A} :
    IsPositiveCone P ↔
      (0 : A) ∈ P ∧ (∀ a, a ∈ P → -a ∈ P → a = 0) ∧ ∀ a ∈ P, ∀ b ∈ P, a + b ∈ P := Iff.rfl

/-- The nonnegative cone `A^+ = {a : A | 0 ≤ a}` of an ordered abelian group satisfies
`IsPositiveCone`. -/
theorem isPositiveCone_nonneg [AddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A] :
    IsPositiveCone {a : A | 0 ≤ a} :=
  ⟨le_rfl, fun _ ha hna ↦ le_antisymm (neg_nonneg.mp hna) ha, fun _ ha _ hb ↦ add_nonneg ha hb⟩

/-- The `PartialOrder` on an abelian group `A` determined by a positive cone `P`:
`a ≤ b ↔ b - a ∈ P`. -/
@[expose, instance_reducible]
def partialOrderOfPositiveCone [AddCommGroup A] {P : Set A} (hP : IsPositiveCone P) :
    PartialOrder A where
  le a b := b - a ∈ P
  le_refl a := by simpa only [sub_self] using hP.1
  le_trans a b c hab hbc := by
    have hadd := hP.2.2 (c - b) hbc (b - a) hab
    simpa only [sub_add_sub_cancel] using hadd
  le_antisymm a b hab hba := by
    have hneg : -(b - a) ∈ P := by simpa only [neg_sub] using hba
    exact (sub_eq_zero.mp (hP.2.1 (b - a) hab hneg)).symm

/-- Recovering `P` as the nonnegative elements `{a | 0 ≤ a}` under `partialOrderOfPositiveCone`. -/
theorem le_partialOrderOfPositiveCone_iff [AddCommGroup A] {P : Set A} (hP : IsPositiveCone P)
    {a b : A} : @LE.le A (partialOrderOfPositiveCone hP).toLE a b ↔ b - a ∈ P :=
  Iff.rfl

/-- Translation invariance of the partial order induced by a positive cone (`Definition OrdAbelGrp`
footnote). -/
theorem isOrderedAddMonoid_ofPositiveCone [AddCommGroup A] {P : Set A} (hP : IsPositiveCone P) :
    @IsOrderedAddMonoid A _ (partialOrderOfPositiveCone hP).toPreorder := by
  let _ : PartialOrder A := partialOrderOfPositiveCone hP
  refine @IsOrderedAddMonoid.mk A _ (partialOrderOfPositiveCone hP).toPreorder
    (fun a b hab c ↦ ?_) (fun a b hab c ↦ ?_)
  · change (b + c) - (a + c) ∈ P
    simpa only [add_sub_add_right_eq_sub] using (le_partialOrderOfPositiveCone_iff hP).mp hab
  · change (c + b) - (c + a) ∈ P
    simpa only [add_sub_add_left_eq_sub] using (le_partialOrderOfPositiveCone_iff hP).mp hab

/-- Round-trip identity: in an ordered abelian group, `partialOrderOfPositiveCone` built from
`{a | 0 ≤ a}` reproduces the original partial order. -/
theorem partialOrderOfPositiveCone_nonneg_eq [AddCommGroup A] [po : PartialOrder A]
    [IsOrderedAddMonoid A] :
    partialOrderOfPositiveCone (isPositiveCone_nonneg (A := A)) = po := by
  ext a b
  rw [le_partialOrderOfPositiveCone_iff]
  change 0 ≤ b - a ↔ a ≤ b
  exact sub_nonneg

end PositiveCone

section OrderedRingAndModule

/-- Characterization of an ordered ring in the sense of `Definition OrdAbelGrp` (without assuming
`0 ≤ 1`): a ring `(R, +, ≤)` whose addition is translation-invariant and whose nonnegative cone
`R^+` is closed under multiplication (`PosMulMono R ∧ MulPosMono R`). -/
theorem posMulMono_and_mulPosMono_iff_positiveCone_mul {R : Type*} [Ring R] [PartialOrder R]
    [IsOrderedAddMonoid R] :
    (PosMulMono R ∧ MulPosMono R) ↔ ∀ a : R, 0 ≤ a → ∀ b : R, 0 ≤ b → 0 ≤ a * b := by
  refine ⟨fun ⟨_, _⟩ a ha b hb ↦ mul_nonneg ha hb, fun hmul ↦ ⟨⟨fun a ha b c hbc ↦ ?_⟩,
    ⟨fun a ha b c hbc ↦ ?_⟩⟩⟩
  · simpa only [mul_sub, sub_nonneg] using hmul a ha (c - b) (sub_nonneg.2 hbc)
  · simpa only [sub_mul, sub_nonneg] using hmul (c - b) (sub_nonneg.2 hbc) a ha

/-- Mathlib's `IsOrderedRing R` equivalence when `[ZeroLEOneClass R]` also holds. -/
theorem isOrderedRing_iff_positiveCone_mul {R : Type*} [Ring R] [PartialOrder R]
    [IsOrderedAddMonoid R] [ZeroLEOneClass R] :
    IsOrderedRing R ↔ ∀ a : R, 0 ≤ a → ∀ b : R, 0 ≤ b → 0 ≤ a * b := by
  constructor
  · intro _ a ha b hb
    exact mul_nonneg ha hb
  · intro hmul
    exact IsOrderedRing.of_mul_nonneg fun a b ha hb ↦ hmul a ha b hb

/-- Equivalence between multiplicative closure of `R^+` and closure under finite sums of products
(`Definition OrdAbelGrp` footnote 2). -/
theorem posMulMono_and_mulPosMono_iff_finite_sum_mul_nonneg {R : Type*} [Ring R] [PartialOrder R]
    [IsOrderedAddMonoid R] :
    (PosMulMono R ∧ MulPosMono R) ↔
      ∀ (k : ℕ) (a b : Fin k → R), (∀ i, 0 ≤ a i) → (∀ i, 0 ≤ b i) →
        0 ≤ ∑ i : Fin k, a i * b i := by
  rw [posMulMono_and_mulPosMono_iff_positiveCone_mul]
  constructor
  · intro hmul k a b ha hb
    exact Finset.sum_nonneg fun i _ ↦ hmul (a i) (ha i) (b i) (hb i)
  · intro hsum a ha b hb
    simpa only [Fin.sum_univ_one] using hsum 1 (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ ha) (fun _ ↦ hb)

/-- Characterization of an ordered `R`-module (`Definition OrdAbelGrp`): an `R`-module `M` that is
an ordered abelian group satisfying `R^+ • M^+ ⊆ M^+`. -/
theorem posSMulMono_iff_positiveCone_smul {R M : Type*} [Ring R] [PartialOrder R]
    [AddCommGroup M] [PartialOrder M] [IsOrderedAddMonoid M] [Module R M] :
    PosSMulMono R M ↔ ∀ r : R, 0 ≤ r → ∀ m : M, 0 ≤ m → 0 ≤ r • m := by
  constructor
  · intro _ r hr m hm
    simpa only [smul_zero] using smul_le_smul_of_nonneg_left hm hr
  · intro hsmul
    refine ⟨fun r hr a b hab ↦ ?_⟩
    rw [← sub_nonneg] at hab ⊢
    simpa only [← smul_sub] using hsmul r hr (b - a) hab

/-- Equivalence between `R^+ • M^+ ⊆ M^+` and closure under finite sums `R^+ M^+ ⊆ M^+`
(`Definition OrdAbelGrp` footnote 2). -/
theorem posSMulMono_iff_finite_sum_smul_nonneg {R M : Type*} [Ring R] [PartialOrder R]
    [AddCommGroup M] [PartialOrder M] [IsOrderedAddMonoid M] [Module R M] :
    PosSMulMono R M ↔
      ∀ (k : ℕ) (r : Fin k → R) (m : Fin k → M), (∀ i, 0 ≤ r i) → (∀ i, 0 ≤ m i) →
        0 ≤ ∑ i : Fin k, r i • m i := by
  rw [posSMulMono_iff_positiveCone_smul]
  constructor
  · intro hsmul k r m hr hm
    exact Finset.sum_nonneg fun i _ ↦ hsmul (r i) (hr i) (m i) (hm i)
  · intro hsum r hr m hm
    simpa only [Fin.sum_univ_one] using hsum 1 (fun _ ↦ r) (fun _ ↦ m) (fun _ ↦ hr) (fun _ ↦ hm)

/-- Monotonicity and negation facts stated immediately after `Definition OrdAbelGrp`. -/
theorem orderedRing_and_module_laws {R M : Type*} [Ring R] [PartialOrder R]
    [IsOrderedAddMonoid R] [PosMulMono R] [MulPosMono R] [AddCommGroup M] [PartialOrder M]
    [IsOrderedAddMonoid M] [Module R M] [PosSMulMono R M]
    {a b p : R} {m n : M} (hab : a ≤ b) (hp : 0 ≤ p) (hmn : m ≤ n) :
    (-b ≤ -a ∧ a * p ≤ b * p ∧ p * a ≤ p * b) ∧ (-n ≤ -m ∧ p • m ≤ p • n) :=
  ⟨⟨neg_le_neg hab, mul_le_mul_of_nonneg_right hab hp, mul_le_mul_of_nonneg_left hab hp⟩,
   ⟨neg_le_neg hmn, smul_le_smul_of_nonneg_left hmn hp⟩⟩

end OrderedRingAndModule

end Papers.arxiv_2503_10815
