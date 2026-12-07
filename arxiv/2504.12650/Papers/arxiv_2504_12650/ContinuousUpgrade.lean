module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Wang, Victor Solo, "Tangent Space
   Parametrization for Stochastic Differential Equations on SO(n)", arXiv:2504.12650 (v1),
   https://arxiv.org/abs/2504.12650v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Probability.Process.Filtration.AmbientNullAugmentation

import Papers.arxiv_2504_12650.Geometry

/-!
# Continuous Adapted $\mathrm{SO}(n)$ Modification on Null-Augmented Filtrations

Given an $\mathcal{F}_t$-adapted matrix process $X$ on $\mathbb{R}_{\ge 0} \times \Omega$ that
is $P$-almost surely continuous, satisfies $X_0 = R_0 \in \mathrm{SO}(n)$ almost surely, and
remains in $\mathrm{SO}(n)$ for all $t \ge 0$ almost surely, this module constructs an
everywhere-continuous $\mathrm{SO}(n)$-valued modification $R$ with $R_0(\omega) = R_0$
everywhere.

Because modifying an almost-surely continuous process on a $P$-null set need not preserve
measurability with respect to an unaugmented raw filtration $\mathcal{F}$, adaptation of $R$ holds
with respect to the ambient null augmentation `ℱ.ambientNullAugmentation P` (and directly with
respect to `ℱ` whenever `ℱ` already contains all ambient-measurable $P$-null sets).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2504_12650.exists_continuous_adapted_so_modification_ambientNullAugmentation`:
  everywhere-continuous $\mathrm{SO}(n)$ modification adapted to `ℱ.ambientNullAugmentation P`.
- `Papers.arxiv_2504_12650.exists_continuous_adapted_so_modification_of_nullComplete`:
  everywhere-continuous $\mathrm{SO}(n)$ modification adapted to `ℱ` when `ℱ` contains all
  ambient-measurable $P$-null events.
- `exists_continuous_stronglyAdapted_so_modification_ambientNullAugmentation` and
  `exists_continuous_stronglyAdapted_so_modification_of_nullComplete`:
  `MeasureTheory.Adapted` packaged variants.
-/

public section

noncomputable section

open MeasureTheory
open scoped NNReal

namespace Papers.arxiv_2504_12650

private lemma measurable_so_piecewise {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {X : ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ}
    (hX_ad : ∀ t : ℝ≥0, Measurable[ℱ t] (X t))
    {N : Set Ω} [DecidablePred (· ∈ N)] (hN_meas : MeasurableSet N) (hN_null : P N = 0)
    (t : ℝ≥0) :
    Measurable[ℱ.ambientNullAugmentation P t]
      (fun ω ↦ if ω ∈ N then (R₀ : Matrix (Fin n) (Fin n) ℝ) else X t ω) := by
  let _ : MeasurableSpace Ω := ℱ.ambientNullAugmentation P t
  have hN_aug : MeasurableSet N :=
    ℱ.measurableSet_ambientNullAugmentation_of_null P t hN_meas hN_null
  have hXt_aug : Measurable (X t) :=
    (hX_ad t).mono (ℱ.le_ambientNullAugmentation P t) le_rfl
  exact Measurable.ite hN_aug measurable_const hXt_aug

/-- An $\mathcal{F}_t$-measurable, $P$-a.s. continuous, $P$-a.s. $\mathrm{SO}(n)$-valued process
starting $P$-a.s. at $R_0 \in \mathrm{SO}(n)$ admits an everywhere-continuous $\mathrm{SO}(n)$
modification $R$ with $R_0(\omega) = R_0$ everywhere that is adapted to the ambient null
augmentation `ℱ.ambientNullAugmentation P` and indistinguishable from $X$. -/
theorem exists_continuous_adapted_so_modification_ambientNullAugmentation
    {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {X : ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ}
    (hX_ad : ∀ t : ℝ≥0, Measurable[ℱ t] (X t))
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ X t ω))
    (hX_zero : ∀ᵐ ω ∂P, X 0 ω = (R₀ : Matrix (Fin n) (Fin n) ℝ))
    (hX_so : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    ∃ R : ℝ≥0 → Ω → Matrix.specialOrthogonalGroup (Fin n) ℝ,
      (∀ ω : Ω, R 0 ω = R₀) ∧
      (∀ t : ℝ≥0,
        Measurable[ℱ.ambientNullAugmentation P t]
          (fun ω ↦ (R t ω : Matrix (Fin n) (Fin n) ℝ))) ∧
      (∀ ω : Ω, Continuous (fun t : ℝ≥0 ↦ (R t ω : Matrix (Fin n) (Fin n) ℝ))) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, (R t ω : Matrix (Fin n) (Fin n) ℝ) = X t ω) := by
  classical
  have hgood : ∀ᵐ ω ∂P,
      Continuous (fun t : ℝ≥0 ↦ X t ω) ∧
      X 0 ω = (R₀ : Matrix (Fin n) (Fin n) ℝ) ∧
      ∀ t : ℝ≥0, X t ω ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ :=
    hX_cont.and (hX_zero.and hX_so)
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null hgood
  have hnotN : ∀ {ω : Ω}, ω ∉ N →
      Continuous (fun t : ℝ≥0 ↦ X t ω) ∧
      X 0 ω = (R₀ : Matrix (Fin n) (Fin n) ℝ) ∧
      ∀ t : ℝ≥0, X t ω ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
    intro ω hω
    by_contra hbad
    exact hω (hN_sub hbad)
  let R : ℝ≥0 → Ω → Matrix.specialOrthogonalGroup (Fin n) ℝ := fun t ω ↦
    if hω : ω ∈ N then R₀ else ⟨X t ω, (hnotN hω).2.2 t⟩
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · intro ω
    dsimp only [R]
    split_ifs with hω
    · rfl
    · ext i j
      exact congrFun (congrFun (hnotN hω).2.1 i) j
  · intro t
    have hfun : (fun ω ↦ (R t ω : Matrix (Fin n) (Fin n) ℝ)) =
        fun ω ↦ if ω ∈ N then (R₀ : Matrix (Fin n) (Fin n) ℝ) else X t ω := by
      ext ω i j
      dsimp only [R]
      split_ifs <;> rfl
    rw [hfun]
    exact measurable_so_piecewise R₀ hX_ad hN_meas hN_null t
  · intro ω
    by_cases hω : ω ∈ N
    · have hconst : (fun t : ℝ≥0 ↦ (R t ω : Matrix (Fin n) (Fin n) ℝ)) =
          fun _ ↦ (R₀ : Matrix (Fin n) (Fin n) ℝ) := by
        ext t i j
        dsimp only [R]
        split_ifs
        rfl
      rw [hconst]
      exact continuous_const
    · have heq : (fun t : ℝ≥0 ↦ (R t ω : Matrix (Fin n) (Fin n) ℝ)) =
          fun t ↦ X t ω := by
        ext t i j
        dsimp only [R]
        split_ifs
        rfl
      rw [heq]
      exact (hnotN hω).1
  · filter_upwards [compl_mem_ae_iff.mpr hN_null] with ω hω t
    have hω' : ω ∉ N := hω
    dsimp only [R]
    split_ifs
    rfl

/-- When `ℱ` already contains all ambient-measurable $P$-null events at every time, the
everywhere-continuous $\mathrm{SO}(n)$ modification is adapted to `ℱ` itself. -/
theorem exists_continuous_adapted_so_modification_of_nullComplete
    {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    (hℱ_null : ∀ (t : ℝ≥0) (s : Set Ω),
      MeasurableSet s → P s = 0 → MeasurableSet[ℱ t] s)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {X : ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ}
    (hX_ad : ∀ t : ℝ≥0, Measurable[ℱ t] (X t))
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ X t ω))
    (hX_zero : ∀ᵐ ω ∂P, X 0 ω = (R₀ : Matrix (Fin n) (Fin n) ℝ))
    (hX_so : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    ∃ R : ℝ≥0 → Ω → Matrix.specialOrthogonalGroup (Fin n) ℝ,
      (∀ ω : Ω, R 0 ω = R₀) ∧
      (∀ t : ℝ≥0, Measurable[ℱ t] (fun ω ↦ (R t ω : Matrix (Fin n) (Fin n) ℝ))) ∧
      (∀ ω : Ω, Continuous (fun t : ℝ≥0 ↦ (R t ω : Matrix (Fin n) (Fin n) ℝ))) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, (R t ω : Matrix (Fin n) (Fin n) ℝ) = X t ω) := by
  obtain ⟨R, h0, had, hcont, hae⟩ :=
    exists_continuous_adapted_so_modification_ambientNullAugmentation
      (P := P) R₀ hX_ad hX_cont hX_zero hX_so
  rw [ℱ.ambientNullAugmentation_eq_self P hℱ_null] at had
  exact ⟨R, h0, had, hcont, hae⟩

/-- `MeasureTheory.Adapted` packaged variant of
`exists_continuous_adapted_so_modification_ambientNullAugmentation`. -/
theorem exists_continuous_stronglyAdapted_so_modification_ambientNullAugmentation
    {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {X : ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ}
    (hX_ad : ∀ t : ℝ≥0, Measurable[ℱ t] (X t))
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ X t ω))
    (hX_zero : ∀ᵐ ω ∂P, X 0 ω = (R₀ : Matrix (Fin n) (Fin n) ℝ))
    (hX_so : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    ∃ R : ℝ≥0 → Ω → Matrix.specialOrthogonalGroup (Fin n) ℝ,
      (∀ ω : Ω, R 0 ω = R₀) ∧
      Adapted (ℱ.ambientNullAugmentation P)
        (fun t ω ↦ (R t ω : Matrix (Fin n) (Fin n) ℝ)) ∧
      (∀ ω : Ω, Continuous (fun t : ℝ≥0 ↦ (R t ω : Matrix (Fin n) (Fin n) ℝ))) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, (R t ω : Matrix (Fin n) (Fin n) ℝ) = X t ω) := by
  obtain ⟨R, h0, had, hcont, hae⟩ :=
    exists_continuous_adapted_so_modification_ambientNullAugmentation
      (P := P) R₀ hX_ad hX_cont hX_zero hX_so
  refine ⟨R, h0, fun t ↦ had t, hcont, hae⟩

/-- `MeasureTheory.Adapted` packaged variant of
`exists_continuous_adapted_so_modification_of_nullComplete`. -/
theorem exists_continuous_stronglyAdapted_so_modification_of_nullComplete
    {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    (hℱ_null : ∀ (t : ℝ≥0) (s : Set Ω),
      MeasurableSet s → P s = 0 → MeasurableSet[ℱ t] s)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {X : ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ}
    (hX_ad : ∀ t : ℝ≥0, Measurable[ℱ t] (X t))
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ X t ω))
    (hX_zero : ∀ᵐ ω ∂P, X 0 ω = (R₀ : Matrix (Fin n) (Fin n) ℝ))
    (hX_so : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    ∃ R : ℝ≥0 → Ω → Matrix.specialOrthogonalGroup (Fin n) ℝ,
      (∀ ω : Ω, R 0 ω = R₀) ∧
      Adapted ℱ (fun t ω ↦ (R t ω : Matrix (Fin n) (Fin n) ℝ)) ∧
      (∀ ω : Ω, Continuous (fun t : ℝ≥0 ↦ (R t ω : Matrix (Fin n) (Fin n) ℝ))) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, (R t ω : Matrix (Fin n) (Fin n) ℝ) = X t ω) := by
  obtain ⟨R, h0, had, hcont, hae⟩ :=
    exists_continuous_adapted_so_modification_of_nullComplete
      hℱ_null R₀ hX_ad hX_cont hX_zero hX_so
  refine ⟨R, h0, fun t ↦ had t, hcont, hae⟩

end Papers.arxiv_2504_12650
