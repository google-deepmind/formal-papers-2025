module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Barker, Le Xuan Dong, Vu Trong
   Luong, Nguyen Duong Toan, "Traveling waves in nonclassical diffusion equations",
   arXiv:2510.22349, https://arxiv.org/abs/2510.22349. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22349.MonotoneIteration
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Section 3 (Part V): Piecewise Upper/Lower Solutions, Regularity Bootstrap, and Existence

Formalization of Section 3 (*Main Results*, lines 1357–1707) of Barker, Dong, Luong, and Toan,
"Traveling waves in nonclassical diffusion equations" (`arXiv:2510.22349`): supersolutions,
subsolutions, and quasi upper/lower solutions (`IsSupersolution`, `IsSubsolution`,
`IsQuasiUpperSolution`, `IsQuasiLowerSolution`), piecewise Green's kernel integration by parts
(Lemma 3.14, `piecewise_green_ibp`), regularity bootstrap (Theorem 3.15,
`F_op_mem_gamma`, `F_op_iter2_w3Infty`, `F_op_iter3_memBCk_three`, `isUpperSolution_F_op_iter3`,
`isLowerSolution_F_op_iter3`), and existence (Corollary 3.16, Lemma 3.17, Lemma 3.18).

## Formalization notes

* In Lemma 3.14 (line 1467), the source prints `- D G(t - t_i)` in the
  jump coefficient; differentiating `G(t - s)` with respect to `s` introduces a minus sign
  `d/ds [G(t - s)] = -G'(t - s)`, so with the true derivative `G'` the jump coefficient is
  `c G'(t - t_i) + D G(t - t_i)`, as formalized in `piecewise_green_ibp`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_22349

open Filter MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal Interval Topology

/-! ### 1. Supersolutions, subsolutions, and quasi upper/lower solutions -/

section PiecewiseDefinitions

/-- A bounded continuous function `ϕ : ℝ → ℝ` is a *supersolution* of Eq. (3.3) (Definition 3.12)
if there exist finitely many sorted corners `t : Fin m → ℝ` such that `ϕ` is `C^2` off
`Set.range t`, `ϕ', ϕ''` are locally absolutely continuous off `Set.range t`, one-sided limits
`dR i ≤ dL i` of `ϕ'` exist at each `t i`, `ϕ', ϕ'', ϕ'''` are bounded off `Set.range t`, and
`c ϕ''' + D ϕ'' - c ϕ' + f_c(ϕ_·) ≤ 0` at every `ξ ∉ Set.range t` where `ϕ''` is differentiable. -/
@[expose] def IsSupersolution (c D : ℝ) (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ)
    (f : HistorySpace τ → ℝ) (ϕ : ℝ → ℝ) : Prop :=
  ∃ (hcont : Continuous ϕ), BddAbove (range fun x : ℝ ↦ ‖ϕ x‖) ∧
    ∃ (m : ℕ) (t : Fin m → ℝ) (dL dR : Fin m → ℝ), StrictMono t ∧
      ContDiffOn ℝ 2 ϕ {x : ℝ | x ∉ range t} ∧ (∀ a b : ℝ, Disjoint
        (uIcc a b) (range t) → AbsolutelyContinuousOnInterval (deriv ϕ) a b ∧
          AbsolutelyContinuousOnInterval (iteratedDeriv 2 ϕ) a b) ∧ (∀ i : Fin m,
        Tendsto (deriv ϕ) (nhdsWithin (t i) (Iio (t i))) (nhds (dL i)) ∧
          Tendsto (deriv ϕ) (nhdsWithin (t i) (Ioi (t i))) (nhds (dR i)) ∧ dR i ≤ dL i) ∧
      BddAbove (range fun x : {x : ℝ // x ∉ range t} ↦ ‖deriv ϕ x.1‖) ∧
      BddAbove (range fun x : {x : ℝ // x ∉ range t} ↦ ‖iteratedDeriv 2 ϕ x.1‖) ∧
      BddAbove (range fun x : {x : ℝ // x ∉ range t} ↦ ‖iteratedDeriv 3 ϕ x.1‖) ∧
      ∀ ξ : ℝ, ξ ∉ range t → DifferentiableAt ℝ (iteratedDeriv 2 ϕ) ξ →
        c * iteratedDeriv 3 ϕ ξ + D * iteratedDeriv 2 ϕ ξ - c * deriv ϕ ξ +
          scaledReaction c hc hτ f (historySegment (c * τ) (mul_nonneg hc.le hτ) ϕ hcont ξ) ≤ 0

/-- Definitional expansion of `IsSupersolution`. -/
theorem isSupersolution_def (c D : ℝ) (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ)
    (f : HistorySpace τ → ℝ) (ϕ : ℝ → ℝ) : IsSupersolution c D hc hτ f ϕ =
      (∃ (hcont : Continuous ϕ), BddAbove (range fun x : ℝ ↦ ‖ϕ x‖) ∧
        ∃ (m : ℕ) (t : Fin m → ℝ) (dL dR : Fin m → ℝ), StrictMono t ∧
          ContDiffOn ℝ 2 ϕ {x : ℝ | x ∉ range t} ∧ (∀ a b : ℝ, Disjoint
            (uIcc a b) (range t) → AbsolutelyContinuousOnInterval (deriv ϕ) a b ∧
              AbsolutelyContinuousOnInterval (iteratedDeriv 2 ϕ) a b) ∧ (∀ i : Fin m,
            Tendsto (deriv ϕ) (nhdsWithin (t i) (Iio (t i))) (nhds (dL i)) ∧
              Tendsto (deriv ϕ) (nhdsWithin (t i) (Ioi (t i))) (nhds (dR i)) ∧ dR i ≤ dL i) ∧
          BddAbove (range fun x : {x : ℝ // x ∉ range t} ↦ ‖deriv ϕ x.1‖) ∧
          BddAbove (range fun x : {x : ℝ // x ∉ range t} ↦ ‖iteratedDeriv 2 ϕ x.1‖) ∧
          BddAbove (range fun x : {x : ℝ // x ∉ range t} ↦ ‖iteratedDeriv 3 ϕ x.1‖) ∧
          ∀ ξ : ℝ, ξ ∉ range t → DifferentiableAt ℝ (iteratedDeriv 2 ϕ) ξ →
            c * iteratedDeriv 3 ϕ ξ + D * iteratedDeriv 2 ϕ ξ - c * deriv ϕ ξ +
              scaledReaction c hc hτ f
                (historySegment (c * τ) (mul_nonneg hc.le hτ) ϕ hcont ξ) ≤ 0) := rfl

/-- Characterization of `IsSupersolution`. -/
@[simp, grind =] theorem isSupersolution_iff (c D : ℝ) (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ)
    (f : HistorySpace τ → ℝ) (ϕ : ℝ → ℝ) : IsSupersolution c D hc hτ f ϕ ↔
      ∃ (hcont : Continuous ϕ), BddAbove (range fun x : ℝ ↦ ‖ϕ x‖) ∧
        ∃ (m : ℕ) (t : Fin m → ℝ) (dL dR : Fin m → ℝ), StrictMono t ∧
          ContDiffOn ℝ 2 ϕ {x : ℝ | x ∉ range t} ∧ (∀ a b : ℝ, Disjoint
            (uIcc a b) (range t) → AbsolutelyContinuousOnInterval (deriv ϕ) a b ∧
              AbsolutelyContinuousOnInterval (iteratedDeriv 2 ϕ) a b) ∧ (∀ i : Fin m,
            Tendsto (deriv ϕ) (nhdsWithin (t i) (Iio (t i))) (nhds (dL i)) ∧
              Tendsto (deriv ϕ) (nhdsWithin (t i) (Ioi (t i))) (nhds (dR i)) ∧ dR i ≤ dL i) ∧
          BddAbove (range fun x : {x : ℝ // x ∉ range t} ↦ ‖deriv ϕ x.1‖) ∧
          BddAbove (range fun x : {x : ℝ // x ∉ range t} ↦ ‖iteratedDeriv 2 ϕ x.1‖) ∧
          BddAbove (range fun x : {x : ℝ // x ∉ range t} ↦ ‖iteratedDeriv 3 ϕ x.1‖) ∧
          ∀ ξ : ℝ, ξ ∉ range t → DifferentiableAt ℝ (iteratedDeriv 2 ϕ) ξ →
            c * iteratedDeriv 3 ϕ ξ + D * iteratedDeriv 2 ϕ ξ - c * deriv ϕ ξ +
              scaledReaction c hc hτ f
                (historySegment (c * τ) (mul_nonneg hc.le hτ) ϕ hcont ξ) ≤ 0 := Iff.rfl

/-- A bounded continuous function `ϕ : ℝ → ℝ` is a *subsolution* of Eq. (3.3) (Definition 3.12)
if there exist finitely many sorted corners `t : Fin m → ℝ` such that `ϕ` is `C^2` off
`Set.range t`, `ϕ', ϕ''` are locally absolutely continuous off `Set.range t`, one-sided limits
`dL i ≤ dR i` of `ϕ'` exist at each `t i`, `ϕ', ϕ'', ϕ'''` are bounded off `Set.range t`, and
`0 ≤ c ϕ''' + D ϕ'' - c ϕ' + f_c(ϕ_·)` at every `ξ ∉ Set.range t` where `ϕ''` is differentiable. -/
@[expose] def IsSubsolution (c D : ℝ) (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ)
    (f : HistorySpace τ → ℝ) (ϕ : ℝ → ℝ) : Prop :=
  ∃ (hcont : Continuous ϕ), BddAbove (range fun x : ℝ ↦ ‖ϕ x‖) ∧
    ∃ (m : ℕ) (t : Fin m → ℝ) (dL dR : Fin m → ℝ), StrictMono t ∧
      ContDiffOn ℝ 2 ϕ {x : ℝ | x ∉ range t} ∧ (∀ a b : ℝ, Disjoint
        (uIcc a b) (range t) → AbsolutelyContinuousOnInterval (deriv ϕ) a b ∧
          AbsolutelyContinuousOnInterval (iteratedDeriv 2 ϕ) a b) ∧ (∀ i : Fin m,
        Tendsto (deriv ϕ) (nhdsWithin (t i) (Iio (t i))) (nhds (dL i)) ∧
          Tendsto (deriv ϕ) (nhdsWithin (t i) (Ioi (t i))) (nhds (dR i)) ∧ dL i ≤ dR i) ∧
      BddAbove (range fun x : {x : ℝ // x ∉ range t} ↦ ‖deriv ϕ x.1‖) ∧
      BddAbove (range fun x : {x : ℝ // x ∉ range t} ↦ ‖iteratedDeriv 2 ϕ x.1‖) ∧
      BddAbove (range fun x : {x : ℝ // x ∉ range t} ↦ ‖iteratedDeriv 3 ϕ x.1‖) ∧
      ∀ ξ : ℝ, ξ ∉ range t → DifferentiableAt ℝ (iteratedDeriv 2 ϕ) ξ →
        0 ≤ c * iteratedDeriv 3 ϕ ξ + D * iteratedDeriv 2 ϕ ξ -
          c * deriv ϕ ξ + scaledReaction c hc hτ f
            (historySegment (c * τ) (mul_nonneg hc.le hτ) ϕ hcont ξ)

/-- Definitional expansion of `IsSubsolution`. -/
theorem isSubsolution_def (c D : ℝ) (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ)
    (f : HistorySpace τ → ℝ) (ϕ : ℝ → ℝ) : IsSubsolution c D hc hτ f ϕ =
      (∃ (hcont : Continuous ϕ), BddAbove (range fun x : ℝ ↦ ‖ϕ x‖) ∧
        ∃ (m : ℕ) (t : Fin m → ℝ) (dL dR : Fin m → ℝ), StrictMono t ∧
          ContDiffOn ℝ 2 ϕ {x : ℝ | x ∉ range t} ∧ (∀ a b : ℝ, Disjoint
            (uIcc a b) (range t) → AbsolutelyContinuousOnInterval (deriv ϕ) a b ∧
              AbsolutelyContinuousOnInterval (iteratedDeriv 2 ϕ) a b) ∧ (∀ i : Fin m,
            Tendsto (deriv ϕ) (nhdsWithin (t i) (Iio (t i))) (nhds (dL i)) ∧
              Tendsto (deriv ϕ) (nhdsWithin (t i) (Ioi (t i))) (nhds (dR i)) ∧ dL i ≤ dR i) ∧
          BddAbove (range fun x : {x : ℝ // x ∉ range t} ↦ ‖deriv ϕ x.1‖) ∧
          BddAbove (range fun x : {x : ℝ // x ∉ range t} ↦ ‖iteratedDeriv 2 ϕ x.1‖) ∧
          BddAbove (range fun x : {x : ℝ // x ∉ range t} ↦ ‖iteratedDeriv 3 ϕ x.1‖) ∧
          ∀ ξ : ℝ, ξ ∉ range t → DifferentiableAt ℝ (iteratedDeriv 2 ϕ) ξ →
            0 ≤ c * iteratedDeriv 3 ϕ ξ + D * iteratedDeriv 2 ϕ ξ -
              c * deriv ϕ ξ + scaledReaction c hc hτ f
                (historySegment (c * τ) (mul_nonneg hc.le hτ) ϕ hcont ξ)) := rfl

/-- Characterization of `IsSubsolution`. -/
@[simp, grind =] theorem isSubsolution_iff (c D : ℝ) (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ)
    (f : HistorySpace τ → ℝ) (ϕ : ℝ → ℝ) : IsSubsolution c D hc hτ f ϕ ↔
      ∃ (hcont : Continuous ϕ), BddAbove (range fun x : ℝ ↦ ‖ϕ x‖) ∧
        ∃ (m : ℕ) (t : Fin m → ℝ) (dL dR : Fin m → ℝ), StrictMono t ∧
          ContDiffOn ℝ 2 ϕ {x : ℝ | x ∉ range t} ∧ (∀ a b : ℝ, Disjoint
            (uIcc a b) (range t) → AbsolutelyContinuousOnInterval (deriv ϕ) a b ∧
              AbsolutelyContinuousOnInterval (iteratedDeriv 2 ϕ) a b) ∧ (∀ i : Fin m,
            Tendsto (deriv ϕ) (nhdsWithin (t i) (Iio (t i))) (nhds (dL i)) ∧
              Tendsto (deriv ϕ) (nhdsWithin (t i) (Ioi (t i))) (nhds (dR i)) ∧ dL i ≤ dR i) ∧
          BddAbove (range fun x : {x : ℝ // x ∉ range t} ↦ ‖deriv ϕ x.1‖) ∧
          BddAbove (range fun x : {x : ℝ // x ∉ range t} ↦ ‖iteratedDeriv 2 ϕ x.1‖) ∧
          BddAbove (range fun x : {x : ℝ // x ∉ range t} ↦ ‖iteratedDeriv 3 ϕ x.1‖) ∧
          ∀ ξ : ℝ, ξ ∉ range t → DifferentiableAt ℝ (iteratedDeriv 2 ϕ) ξ →
            0 ≤ c * iteratedDeriv 3 ϕ ξ + D * iteratedDeriv 2 ϕ ξ -
              c * deriv ϕ ξ + scaledReaction c hc hτ f
                (historySegment (c * τ) (mul_nonneg hc.le hτ) ϕ hcont ξ) := Iff.rfl

/-- A function `ϕ ∈ BC^1(ℝ, ℝ)` is a *quasi upper solution* of Eq. (3.3) (Definition 3.13) if there
exist finitely many sorted corners `t : Fin m → ℝ` such that `ϕ` is `C^3` off `Set.range t`,
`ϕ'', ϕ'''` are locally absolutely continuous and bounded off `Set.range t`, and
`c ϕ''' + D ϕ'' - c ϕ' + f_c(ϕ_·) ≤ 0` off `Set.range t`. -/
@[expose] def IsQuasiUpperSolution (c D : ℝ) (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ)
    (f : HistorySpace τ → ℝ) (ϕ : ℝ → ℝ) : Prop :=
  ∃ (hϕ : MemBCk 1 ϕ) (m : ℕ) (t : Fin m → ℝ), StrictMono t ∧
    ContDiffOn ℝ 3 ϕ {x : ℝ | x ∉ range t} ∧ (∀ a b : ℝ, Disjoint (uIcc a b) (range t) →
      AbsolutelyContinuousOnInterval (iteratedDeriv 2 ϕ) a b ∧
        AbsolutelyContinuousOnInterval (iteratedDeriv 3 ϕ) a b) ∧
    BddAbove (range fun x : {x : ℝ // x ∉ range t} ↦ ‖iteratedDeriv 2 ϕ x.1‖) ∧
    BddAbove (range fun x : {x : ℝ // x ∉ range t} ↦ ‖iteratedDeriv 3 ϕ x.1‖) ∧
    ∀ ξ : ℝ, ξ ∉ range t → c * iteratedDeriv 3 ϕ ξ + D * iteratedDeriv 2 ϕ ξ - c * deriv ϕ ξ +
      scaledReaction c hc hτ f (historySegment (c * τ) (mul_nonneg hc.le hτ) ϕ hϕ.1.continuous ξ)
        ≤ 0

/-- Definitional expansion of `IsQuasiUpperSolution`. -/
theorem isQuasiUpperSolution_def (c D : ℝ) (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ)
    (f : HistorySpace τ → ℝ) (ϕ : ℝ → ℝ) : IsQuasiUpperSolution c D hc hτ f ϕ =
      (∃ (hϕ : MemBCk 1 ϕ) (m : ℕ) (t : Fin m → ℝ), StrictMono t ∧
        ContDiffOn ℝ 3 ϕ {x : ℝ | x ∉ range t} ∧ (∀ a b : ℝ, Disjoint (uIcc a b) (range t) →
          AbsolutelyContinuousOnInterval (iteratedDeriv 2 ϕ) a b ∧
            AbsolutelyContinuousOnInterval (iteratedDeriv 3 ϕ) a b) ∧
        BddAbove (range fun x : {x : ℝ // x ∉ range t} ↦ ‖iteratedDeriv 2 ϕ x.1‖) ∧
        BddAbove (range fun x : {x : ℝ // x ∉ range t} ↦ ‖iteratedDeriv 3 ϕ x.1‖) ∧
        ∀ ξ : ℝ, ξ ∉ range t → c * iteratedDeriv 3 ϕ ξ + D * iteratedDeriv 2 ϕ ξ - c * deriv ϕ ξ +
          scaledReaction c hc hτ f (historySegment (c * τ) (mul_nonneg hc.le hτ) ϕ
            hϕ.1.continuous ξ) ≤ 0) := rfl

/-- Characterization of `IsQuasiUpperSolution`. -/
@[simp, grind =] theorem isQuasiUpperSolution_iff (c D : ℝ) (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ)
    (f : HistorySpace τ → ℝ) (ϕ : ℝ → ℝ) : IsQuasiUpperSolution c D hc hτ f ϕ ↔
      ∃ (hϕ : MemBCk 1 ϕ) (m : ℕ) (t : Fin m → ℝ), StrictMono t ∧
        ContDiffOn ℝ 3 ϕ {x : ℝ | x ∉ range t} ∧ (∀ a b : ℝ, Disjoint (uIcc a b) (range t) →
          AbsolutelyContinuousOnInterval (iteratedDeriv 2 ϕ) a b ∧
            AbsolutelyContinuousOnInterval (iteratedDeriv 3 ϕ) a b) ∧
        BddAbove (range fun x : {x : ℝ // x ∉ range t} ↦ ‖iteratedDeriv 2 ϕ x.1‖) ∧
        BddAbove (range fun x : {x : ℝ // x ∉ range t} ↦ ‖iteratedDeriv 3 ϕ x.1‖) ∧
        ∀ ξ : ℝ, ξ ∉ range t → c * iteratedDeriv 3 ϕ ξ + D * iteratedDeriv 2 ϕ ξ - c * deriv ϕ ξ +
          scaledReaction c hc hτ f (historySegment (c * τ) (mul_nonneg hc.le hτ) ϕ
            hϕ.1.continuous ξ) ≤ 0 := Iff.rfl

/-- A function `ϕ ∈ BC^1(ℝ, ℝ)` is a *quasi lower solution* of Eq. (3.3) (Definition 3.13) if there
exist finitely many sorted corners `t : Fin m → ℝ` such that `ϕ` is `C^3` off `Set.range t`,
`ϕ'', ϕ'''` are locally absolutely continuous and bounded off `Set.range t`, and
`0 ≤ c ϕ''' + D ϕ'' - c ϕ' + f_c(ϕ_·)` off `Set.range t`. -/
@[expose] def IsQuasiLowerSolution (c D : ℝ) (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ)
    (f : HistorySpace τ → ℝ) (ϕ : ℝ → ℝ) : Prop :=
  ∃ (hϕ : MemBCk 1 ϕ) (m : ℕ) (t : Fin m → ℝ), StrictMono t ∧
    ContDiffOn ℝ 3 ϕ {x : ℝ | x ∉ range t} ∧ (∀ a b : ℝ, Disjoint (uIcc a b) (range t) →
      AbsolutelyContinuousOnInterval (iteratedDeriv 2 ϕ) a b ∧
        AbsolutelyContinuousOnInterval (iteratedDeriv 3 ϕ) a b) ∧
    BddAbove (range fun x : {x : ℝ // x ∉ range t} ↦ ‖iteratedDeriv 2 ϕ x.1‖) ∧
    BddAbove (range fun x : {x : ℝ // x ∉ range t} ↦ ‖iteratedDeriv 3 ϕ x.1‖) ∧
    ∀ ξ : ℝ, ξ ∉ range t → 0 ≤ c * iteratedDeriv 3 ϕ ξ + D * iteratedDeriv 2 ϕ ξ - c * deriv ϕ ξ +
      scaledReaction c hc hτ f (historySegment (c * τ) (mul_nonneg hc.le hτ) ϕ hϕ.1.continuous ξ)

/-- Definitional expansion of `IsQuasiLowerSolution`. -/
theorem isQuasiLowerSolution_def (c D : ℝ) (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ)
    (f : HistorySpace τ → ℝ) (ϕ : ℝ → ℝ) : IsQuasiLowerSolution c D hc hτ f ϕ =
      (∃ (hϕ : MemBCk 1 ϕ) (m : ℕ) (t : Fin m → ℝ), StrictMono t ∧
        ContDiffOn ℝ 3 ϕ {x : ℝ | x ∉ range t} ∧ (∀ a b : ℝ, Disjoint (uIcc a b) (range t) →
          AbsolutelyContinuousOnInterval (iteratedDeriv 2 ϕ) a b ∧
            AbsolutelyContinuousOnInterval (iteratedDeriv 3 ϕ) a b) ∧
        BddAbove (range fun x : {x : ℝ // x ∉ range t} ↦ ‖iteratedDeriv 2 ϕ x.1‖) ∧
        BddAbove (range fun x : {x : ℝ // x ∉ range t} ↦ ‖iteratedDeriv 3 ϕ x.1‖) ∧
        ∀ ξ : ℝ, ξ ∉ range t → 0 ≤ c * iteratedDeriv 3 ϕ ξ + D * iteratedDeriv 2 ϕ ξ -
          c * deriv ϕ ξ + scaledReaction c hc hτ f (historySegment (c * τ)
            (mul_nonneg hc.le hτ) ϕ hϕ.1.continuous ξ)) := rfl

/-- Characterization of `IsQuasiLowerSolution`. -/
@[simp, grind =] theorem isQuasiLowerSolution_iff (c D : ℝ) (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ)
    (f : HistorySpace τ → ℝ) (ϕ : ℝ → ℝ) : IsQuasiLowerSolution c D hc hτ f ϕ ↔
      ∃ (hϕ : MemBCk 1 ϕ) (m : ℕ) (t : Fin m → ℝ), StrictMono t ∧
        ContDiffOn ℝ 3 ϕ {x : ℝ | x ∉ range t} ∧ (∀ a b : ℝ, Disjoint (uIcc a b) (range t) →
          AbsolutelyContinuousOnInterval (iteratedDeriv 2 ϕ) a b ∧
            AbsolutelyContinuousOnInterval (iteratedDeriv 3 ϕ) a b) ∧
        BddAbove (range fun x : {x : ℝ // x ∉ range t} ↦ ‖iteratedDeriv 2 ϕ x.1‖) ∧
        BddAbove (range fun x : {x : ℝ // x ∉ range t} ↦ ‖iteratedDeriv 3 ϕ x.1‖) ∧
        ∀ ξ : ℝ, ξ ∉ range t → 0 ≤ c * iteratedDeriv 3 ϕ ξ + D * iteratedDeriv 2 ϕ ξ -
          c * deriv ϕ ξ + scaledReaction c hc hτ f (historySegment (c * τ)
            (mul_nonneg hc.le hτ) ϕ hϕ.1.continuous ξ) := Iff.rfl

private lemma quasi_imp_piecewise_data {ϕ : ℝ → ℝ} (hϕ1 : MemBCk 1 ϕ) {m : ℕ} {t : Fin m → ℝ}
    (hcd : ContDiffOn ℝ 3 ϕ {x : ℝ | x ∉ range t})
    (hac23 : ∀ a b : ℝ, Disjoint (uIcc a b) (range t) →
      AbsolutelyContinuousOnInterval (iteratedDeriv 2 ϕ) a b ∧
        AbsolutelyContinuousOnInterval (iteratedDeriv 3 ϕ) a b) :
    BddAbove (range fun x : ℝ ↦ ‖ϕ x‖) ∧ (∀ a b : ℝ, Disjoint (uIcc a b) (range t) →
      AbsolutelyContinuousOnInterval (deriv ϕ) a b ∧
        AbsolutelyContinuousOnInterval (iteratedDeriv 2 ϕ) a b) ∧
    (∀ i : Fin m, Tendsto (deriv ϕ) (nhdsWithin (t i) (Iio (t i))) (nhds (deriv ϕ (t i))) ∧
      Tendsto (deriv ϕ) (nhdsWithin (t i) (Ioi (t i))) (nhds (deriv ϕ (t i)))) ∧
    BddAbove (range fun x : {x : ℝ // x ∉ range t} ↦ ‖deriv ϕ x.1‖) := by
  have hcont1 : Continuous (deriv ϕ) := (contDiff_one_iff_deriv.mp hϕ1.1).2
  obtain ⟨C1, hC1⟩ := hϕ1.2 1 le_rfl
  refine ⟨by simpa [iteratedDeriv_zero] using hϕ1.2 0 (Nat.zero_le 1), fun a b hdisj ↦ ⟨?_,
    (hac23 a b hdisj).1⟩, fun _ ↦ ⟨hcont1.continuousWithinAt, hcont1.continuousWithinAt⟩,
    ⟨C1, by rintro _ ⟨x, rfl⟩; simpa [iteratedDeriv_one] using hC1 ⟨x.1, rfl⟩⟩⟩
  have hcd_d1 : ContDiffOn ℝ 1 (deriv ϕ) (Ioo (min a b) (max a b)) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp ((hcd.mono fun x hx hxS ↦
      disjoint_left.mp hdisj (Ioo_subset_Icc_self hx) hxS).of_le (by norm_num))).2.2
  refine hcont1.continuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
    countable_empty (fun x hx ↦ ?_) (hac23 a b hdisj).1.continuousOn.intervalIntegrable
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact ((hcd_d1.differentiableOn one_ne_zero x hx.1).differentiableAt
    (isOpen_Ioo.mem_nhds hx.1)).hasDerivAt

/-- Every quasi upper solution is a supersolution (with continuous first derivative at each
corner). -/
theorem IsQuasiUpperSolution.isSupersolution {c D : ℝ} {hc : 0 < c} {τ : ℝ} {hτ : 0 ≤ τ}
    {f : HistorySpace τ → ℝ} {ϕ : ℝ → ℝ} (h : IsQuasiUpperSolution c D hc hτ f ϕ) :
    IsSupersolution c D hc hτ f ϕ := by
  obtain ⟨hϕ1, m, t, ht, hcd, hac23, hb2, hb3, hineq⟩ := h
  obtain ⟨hb0, hac12, hlim, hb1⟩ := quasi_imp_piecewise_data hϕ1 hcd hac23
  exact ⟨hϕ1.1.continuous, hb0, m, t, fun i ↦ deriv ϕ (t i), fun i ↦ deriv ϕ (t i), ht,
    hcd.of_le (by norm_num), hac12, fun i ↦ ⟨(hlim i).1, (hlim i).2, le_rfl⟩, hb1, hb2, hb3,
    fun ξ hξ _ ↦ hineq ξ hξ⟩

/-- Every quasi lower solution is a subsolution (with continuous first derivative at each
corner). -/
theorem IsQuasiLowerSolution.isSubsolution {c D : ℝ} {hc : 0 < c} {τ : ℝ} {hτ : 0 ≤ τ}
    {f : HistorySpace τ → ℝ} {ϕ : ℝ → ℝ} (h : IsQuasiLowerSolution c D hc hτ f ϕ) :
    IsSubsolution c D hc hτ f ϕ := by
  obtain ⟨hϕ1, m, t, ht, hcd, hac23, hb2, hb3, hineq⟩ := h
  obtain ⟨hb0, hac12, hlim, hb1⟩ := quasi_imp_piecewise_data hϕ1 hcd hac23
  exact ⟨hϕ1.1.continuous, hb0, m, t, fun i ↦ deriv ϕ (t i), fun i ↦ deriv ϕ (t i), ht,
    hcd.of_le (by norm_num), hac12, fun i ↦ ⟨(hlim i).1, (hlim i).2, le_rfl⟩, hb1, hb2, hb3,
    fun ξ hξ _ ↦ hineq ξ hξ⟩

private lemma memBCk3_quasi_fields {ϕ : ℝ → ℝ} (hϕ3 : MemBCk 3 ϕ)
    (hac3 : ∀ a b : ℝ, AbsolutelyContinuousOnInterval (iteratedDeriv 3 ϕ) a b) :
    MemBCk 1 ϕ ∧ ContDiffOn ℝ 3 ϕ {x : ℝ | x ∉ range (Fin.elim0 : Fin 0 → ℝ)} ∧
      (∀ a b : ℝ, Disjoint (uIcc a b) (range (Fin.elim0 : Fin 0 → ℝ)) →
        AbsolutelyContinuousOnInterval (iteratedDeriv 2 ϕ) a b ∧
          AbsolutelyContinuousOnInterval (iteratedDeriv 3 ϕ) a b) ∧
      BddAbove (range fun x : {x : ℝ // x ∉ range (Fin.elim0 : Fin 0 → ℝ)} ↦
        ‖iteratedDeriv 2 ϕ x.1‖) ∧
      BddAbove (range fun x : {x : ℝ // x ∉ range (Fin.elim0 : Fin 0 → ℝ)} ↦
        ‖iteratedDeriv 3 ϕ x.1‖) := by
  have hcd2 : ContDiff ℝ 1 (iteratedDeriv 2 ϕ) := by
    have h2 := ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp
      ((contDiff_succ_iff_deriv (n := (2 : ℕ))).mp hϕ3.1).2.2).2.2
    have hfn : deriv (deriv ϕ) = iteratedDeriv 2 ϕ := funext fun x ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rwa [hfn] at h2
  obtain ⟨C2, hC2⟩ := hϕ3.2 2 (by norm_num); obtain ⟨C3, hC3⟩ := hϕ3.2 3 le_rfl
  exact ⟨⟨hϕ3.1.of_le (by norm_num), fun j hj ↦ hϕ3.2 j (hj.trans (by norm_num))⟩,
    hϕ3.1.contDiffOn, fun a b _ ↦ ⟨hcd2.continuous.continuousOn
      |>.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable countable_empty
        (fun x _ ↦ (hcd2.differentiable one_ne_zero x).hasDerivAt)
        (contDiff_one_iff_deriv.mp hcd2).2.continuousOn.intervalIntegrable, hac3 a b⟩,
    ⟨C2, by rintro _ ⟨x, rfl⟩; exact hC2 ⟨x.1, rfl⟩⟩,
    ⟨C3, by rintro _ ⟨x, rfl⟩; exact hC3 ⟨x.1, rfl⟩⟩⟩

/-- Every `BC^3` upper solution whose third derivative is locally absolutely continuous is a quasi
upper solution with `m = 0` corners. -/
theorem IsUpperSolution.isQuasiUpperSolution {c D : ℝ} {hc : 0 < c} {τ : ℝ} {hτ : 0 ≤ τ}
    {f : HistorySpace τ → ℝ} {ϕ : ℝ → ℝ} (h : IsUpperSolution c D hc hτ f ϕ)
    (hac3 : ∀ a b : ℝ, AbsolutelyContinuousOnInterval (iteratedDeriv 3 ϕ) a b) :
    IsQuasiUpperSolution c D hc hτ f ϕ := by
  obtain ⟨hϕ1, hcd, hac23, hb2, hb3⟩ := memBCk3_quasi_fields h.1 hac3
  exact ⟨hϕ1, 0, Fin.elim0, fun i ↦ Fin.elim0 i, hcd, hac23, hb2, hb3, fun ξ _ ↦ h.2 ξ⟩

/-- Every `BC^3` lower solution whose third derivative is locally absolutely continuous is a quasi
lower solution with `m = 0` corners. -/
theorem IsLowerSolution.isQuasiLowerSolution {c D : ℝ} {hc : 0 < c} {τ : ℝ} {hτ : 0 ≤ τ}
    {f : HistorySpace τ → ℝ} {ϕ : ℝ → ℝ} (h : IsLowerSolution c D hc hτ f ϕ)
    (hac3 : ∀ a b : ℝ, AbsolutelyContinuousOnInterval (iteratedDeriv 3 ϕ) a b) :
    IsQuasiLowerSolution c D hc hτ f ϕ := by
  obtain ⟨hϕ1, hcd, hac23, hb2, hb3⟩ := memBCk3_quasi_fields h.1 hac3
  exact ⟨hϕ1, 0, Fin.elim0, fun i ↦ Fin.elim0 i, hcd, hac23, hb2, hb3, fun ξ _ ↦ h.2 ξ⟩

end PiecewiseDefinitions

/-! ### 2. Piecewise integration by parts (Lemma 3.14) -/

section PiecewiseGreenIBP

private def liftBmu0 {K : ℝ} (ϕ : ℝ → ℝ) (hϕ : Continuous ϕ)
    (hbd : ∀ t : ℝ, 0 ≤ ϕ t ∧ ϕ t ≤ K) : B_mu 0 :=
  Dynamics.ExpWeightedMap.mkOfBound ϕ hϕ K fun ξ ↦ by
    rw [neg_zero, zero_mul, Real.exp_zero, one_mul, Real.norm_eq_abs, abs_of_nonneg (hbd ξ).1]
    exact (hbd ξ).2

private lemma abs_le_of_bddAbove {α : Type*} {g : α → ℝ}
    (hb : BddAbove (range fun x : α ↦ ‖g x‖)) (x : α) : |g x| ≤ |hb.choose| + 1 := by
  have h : ‖g x‖ ≤ hb.choose := hb.choose_spec ⟨x, rfl⟩
  rw [Real.norm_eq_abs] at h; linarith [le_abs_self hb.choose]

private abbrev greenLeftFun (c lam₁ lam₂ lam₃ ξ : ℝ) : ℝ :=
  greenCoeff₃ c lam₁ lam₂ lam₃ * Real.exp (lam₃ * ξ)

private abbrev greenRightFun (c lam₁ lam₂ lam₃ ξ : ℝ) : ℝ :=
  -(greenCoeff₁ c lam₁ lam₂ lam₃ * Real.exp (lam₁ * ξ) +
    greenCoeff₂ c lam₁ lam₂ lam₃ * Real.exp (lam₂ * ξ))

private lemma iteratedDeriv_exp_mul (a r : ℝ) (k : ℕ) (ξ : ℝ) :
    iteratedDeriv k (fun x ↦ a * Real.exp (r * x)) ξ = r ^ k * a * Real.exp (r * ξ) := by
  induction k generalizing ξ with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, funext ih,
      (((hasDerivAt_id' ξ).const_mul r).exp.const_mul (r ^ k * a)).deriv]; ring

private lemma greenKernel_eqOn_left {c lam₁ lam₂ lam₃ : ℝ} :
    EqOn (greenKernel c lam₁ lam₂ lam₃) (greenLeftFun c lam₁ lam₂ lam₃) (Iio 0) :=
  fun _ hξ ↦ by simp [greenKernel_apply, mem_Iio.mp hξ]

private lemma greenKernel_eqOn_right {c lam₁ lam₂ lam₃ : ℝ} :
    EqOn (greenKernel c lam₁ lam₂ lam₃) (greenRightFun c lam₁ lam₂ lam₃) (Ioi 0) :=
  fun _ hξ ↦ by simp [greenKernel_apply, not_lt.mpr (mem_Ioi.mp hξ).le]

private lemma iteratedDeriv_greenKernel_neg (c lam₁ lam₂ lam₃ : ℝ) (k : ℕ) {ξ : ℝ} (hξ : ξ < 0) :
    iteratedDeriv k (greenKernel c lam₁ lam₂ lam₃) ξ =
      lam₃ ^ k * greenCoeff₃ c lam₁ lam₂ lam₃ * Real.exp (lam₃ * ξ) := by
  rw [← iteratedDeriv_exp_mul (greenCoeff₃ c lam₁ lam₂ lam₃) lam₃ k ξ]
  exact (eventuallyEq_of_mem (Iio_mem_nhds hξ) greenKernel_eqOn_left).iteratedDeriv_eq k

private lemma iteratedDeriv_greenKernel_pos (c lam₁ lam₂ lam₃ : ℝ) (k : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    iteratedDeriv k (greenKernel c lam₁ lam₂ lam₃) ξ =
      -(lam₁ ^ k * greenCoeff₁ c lam₁ lam₂ lam₃ * Real.exp (lam₁ * ξ) +
        lam₂ ^ k * greenCoeff₂ c lam₁ lam₂ lam₃ * Real.exp (lam₂ * ξ)) := by
  rw [(eventuallyEq_of_mem (Ioi_mem_nhds hξ) greenKernel_eqOn_right).iteratedDeriv_eq k]
  have h1 : ContDiff ℝ k (fun x ↦ greenCoeff₁ c lam₁ lam₂ lam₃ * Real.exp (lam₁ * x)) := by fun_prop
  have h2 : ContDiff ℝ k (fun x ↦ greenCoeff₂ c lam₁ lam₂ lam₃ * Real.exp (lam₂ * x)) := by fun_prop
  rw [show greenRightFun c lam₁ lam₂ lam₃ = -((fun x ↦ greenCoeff₁ c lam₁ lam₂ lam₃ *
      Real.exp (lam₁ * x)) + (fun x ↦ greenCoeff₂ c lam₁ lam₂ lam₃ * Real.exp (lam₂ * x))) from rfl,
    iteratedDeriv_neg, iteratedDeriv_add h1.contDiffAt h2.contDiffAt,
    iteratedDeriv_exp_mul, iteratedDeriv_exp_mul]

private lemma contDiffOn_greenKernel_compl_zero {c lam₁ lam₂ lam₃ : ℝ} (k : ℕ) :
    ContDiffOn ℝ k (greenKernel c lam₁ lam₂ lam₃) {ξ : ℝ | ξ ≠ 0} := fun ξ hξ ↦ by
  rcases lt_or_gt_of_ne hξ with hneg | hpos
  · exact ((by fun_prop : ContDiff ℝ k (greenLeftFun c lam₁ lam₂ lam₃)).contDiffAt
      |>.congr_of_eventuallyEq (eventuallyEq_of_mem (Iio_mem_nhds hneg)
        greenKernel_eqOn_left)).contDiffWithinAt
  · exact ((by fun_prop : ContDiff ℝ k (greenRightFun c lam₁ lam₂ lam₃)).contDiffAt
      |>.congr_of_eventuallyEq (eventuallyEq_of_mem (Ioi_mem_nhds hpos)
        greenKernel_eqOn_right)).contDiffWithinAt

private lemma greenKernel_homogeneous_ode {c D β lam₁ lam₂ lam₃ ξ : ℝ} (hξ : ξ ≠ 0)
    (hr₁ : charPoly c D β (lam₁ : ℂ) = 0) (hr₂ : charPoly c D β (lam₂ : ℂ) = 0)
    (hr₃ : charPoly c D β (lam₃ : ℂ) = 0) :
    c * iteratedDeriv 3 (greenKernel c lam₁ lam₂ lam₃) ξ +
      D * iteratedDeriv 2 (greenKernel c lam₁ lam₂ lam₃) ξ -
      c * deriv (greenKernel c lam₁ lam₂ lam₃) ξ -
      β * greenKernel c lam₁ lam₂ lam₃ ξ = 0 := by
  have hR : ∀ r : ℝ, charPoly c D β (r : ℂ) = 0 → charPolyReal c D β r = 0 := fun r hr ↦
    Complex.ofReal_injective (by rw [← charPoly_ofReal, hr, Complex.ofReal_zero])
  have hR₁ := hR lam₁ hr₁; have hR₂ := hR lam₂ hr₂; have hR₃ := hR lam₃ hr₃
  simp only [charPolyReal_apply] at hR₁ hR₂ hR₃; rw [← iteratedDeriv_one]
  rcases lt_or_gt_of_ne hξ with hneg | hpos
  · rw [greenKernel_eqOn_left hneg]
    simp only [iteratedDeriv_greenKernel_neg _ _ _ _ _ hneg, pow_one]
    linear_combination (greenCoeff₃ c lam₁ lam₂ lam₃ * Real.exp (lam₃ * ξ)) * hR₃
  · rw [greenKernel_eqOn_right hpos]
    simp only [iteratedDeriv_greenKernel_pos _ _ _ _ _ hpos, pow_one]
    linear_combination -(greenCoeff₁ c lam₁ lam₂ lam₃ * Real.exp (lam₁ * ξ)) * hR₁ -
      (greenCoeff₂ c lam₁ lam₂ lam₃ * Real.exp (lam₂ * ξ)) * hR₂

private lemma greenKernel_all_exp_bound {c lam₁ lam₂ lam₃ : ℝ}
    (hc : 0 < c) (h₁₂ : lam₁ < lam₂) (h₂₀ : lam₂ < 0) (h₀₃ : 0 < lam₃) :
    ∃ γ > 0, ∃ C > 0, ∀ ξ : ℝ,
      |greenKernel c lam₁ lam₂ lam₃ ξ| ≤ C * Real.exp (-γ * |ξ|) ∧
      |deriv (greenKernel c lam₁ lam₂ lam₃) ξ| ≤ C * Real.exp (-γ * |ξ|) ∧
      |iteratedDeriv 2 (greenKernel c lam₁ lam₂ lam₃) ξ| ≤ C * Real.exp (-γ * |ξ|) := by
  obtain ⟨γ, hγ, hdec⟩ := greenKernel_exp_decay hc h₁₂ h₂₀ h₀₃
  obtain ⟨C₀, _, hb0⟩ := hdec 0 (by norm_num); obtain ⟨C₁, _, hb1⟩ := hdec 1 (by norm_num)
  obtain ⟨C₂, _, hb2⟩ := hdec 2 le_rfl; let G := greenKernel c lam₁ lam₂ lam₃
  let C : ℝ := max (max C₀ (max C₁ C₂)) (|G 0| + |deriv G 0| + |iteratedDeriv 2 G 0| + 1)
  refine ⟨γ, hγ, C, lt_of_lt_of_le (by positivity) (le_max_right _ _), fun ξ ↦ ?_⟩
  by_cases hξ : ξ = 0
  · subst hξ; simp only [abs_zero, mul_zero, Real.exp_zero, mul_one]
    have hmax := le_max_right (max C₀ (max C₁ C₂)) (|G 0| + |deriv G 0| + |iteratedDeriv 2 G 0| + 1)
    exact ⟨by linarith [abs_nonneg (deriv G 0), abs_nonneg (iteratedDeriv 2 G 0)],
      by linarith [abs_nonneg (G 0), abs_nonneg (iteratedDeriv 2 G 0)],
      by linarith [abs_nonneg (G 0), abs_nonneg (deriv G 0)]⟩
  · have hE := (Real.exp_pos (-γ * |ξ|)).le
    exact ⟨by simpa only [iteratedDeriv_zero] using ((hb0 ξ hξ).trans
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hE)),
      by rw [← iteratedDeriv_one]; exact (hb1 ξ hξ).trans (mul_le_mul_of_nonneg_right
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)) hE),
      (hb2 ξ hξ).trans (mul_le_mul_of_nonneg_right
        (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)) hE)⟩

private def ibpPrim (c D lam₁ lam₂ lam₃ t₀ : ℝ) (ϕ : ℝ → ℝ) (s : ℝ) : ℝ :=
  c * (greenKernel c lam₁ lam₂ lam₃ (t₀ - s) * iteratedDeriv 2 ϕ s +
       deriv (greenKernel c lam₁ lam₂ lam₃) (t₀ - s) * deriv ϕ s +
       iteratedDeriv 2 (greenKernel c lam₁ lam₂ lam₃) (t₀ - s) * ϕ s) +
  D * (greenKernel c lam₁ lam₂ lam₃ (t₀ - s) * deriv ϕ s +
       deriv (greenKernel c lam₁ lam₂ lam₃) (t₀ - s) * ϕ s) -
  c * greenKernel c lam₁ lam₂ lam₃ (t₀ - s) * ϕ s

private lemma hasDerivAt_zero_one_two_of_contDiffOn {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f U) {x : ℝ} (hx : x ∈ U) :
    HasDerivAt f (deriv f x) x ∧ HasDerivAt (deriv f) (iteratedDeriv 2 f x) x ∧
    HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f x) x := by
  have hf1 : ContDiffOn ℝ 2 (deriv f) U :=
    ((contDiffOn_succ_iff_deriv_of_isOpen (n := (2 : ℕ)) hU).mp hf).2.2
  have hf2 : ContDiffOn ℝ 1 (iteratedDeriv 2 f) U := by
    have h := ((contDiffOn_succ_iff_deriv_of_isOpen (n := (1 : ℕ)) hU).mp hf1).2.2
    rwa [← iteratedDeriv_one (f := f), ← iteratedDeriv_succ] at h
  refine ⟨((hf.differentiableOn (by norm_num) x hx).differentiableAt (hU.mem_nhds hx)).hasDerivAt,
    ?_, ?_⟩
  · rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((hf1.differentiableOn (by norm_num) x hx).differentiableAt (hU.mem_nhds hx)).hasDerivAt
  · rw [show iteratedDeriv 3 f x = deriv (iteratedDeriv 2 f) x by
      rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ] ]
    exact ((hf2.differentiableOn one_ne_zero x hx).differentiableAt (hU.mem_nhds hx)).hasDerivAt

private lemma hasDerivAt_ibpPrim {c D β lam₁ lam₂ lam₃ t₀ : ℝ}
    (hr₁ : charPoly c D β (lam₁ : ℂ) = 0) (hr₂ : charPoly c D β (lam₂ : ℂ) = 0)
    (hr₃ : charPoly c D β (lam₃ : ℂ) = 0) {S : Set ℝ} (hS : S.Finite) {ϕ : ℝ → ℝ}
    (hcd : ContDiffOn ℝ 3 ϕ {x : ℝ | x ∉ S}) {s : ℝ} (hsS : s ∉ S) (hst₀ : s ≠ t₀) :
    HasDerivAt (ibpPrim c D lam₁ lam₂ lam₃ t₀ ϕ)
      (greenKernel c lam₁ lam₂ lam₃ (t₀ - s) * diffOp c D β ϕ s) s := by
  have hts : t₀ - s ≠ 0 := sub_ne_zero.mpr hst₀.symm
  obtain ⟨hGd0, hGd1, hGd2⟩ := hasDerivAt_zero_one_two_of_contDiffOn
    isOpen_ne (f := greenKernel c lam₁ lam₂ lam₃) (contDiffOn_greenKernel_compl_zero 3) hts
  obtain ⟨hϕ0, hϕ1, hϕ2⟩ := hasDerivAt_zero_one_two_of_contDiffOn hS.isClosed.isOpen_compl hcd hsS
  have hsub : HasDerivAt (fun x : ℝ ↦ t₀ - x) (-1) s :=
    by simpa using (hasDerivAt_id s).const_sub t₀
  have hG0 := (hGd0.comp s hsub).congr_deriv (mul_neg_one _)
  have hG1 := (hGd1.comp s hsub).congr_deriv (mul_neg_one _)
  have hG2 := (hGd2.comp s hsub).congr_deriv (mul_neg_one _)
  have hd_all := ((((hG0.mul hϕ2).add (hG1.mul hϕ1)).add (hG2.mul hϕ0)).const_mul c).add
    (((hG0.mul hϕ1).add (hG1.mul hϕ0)).const_mul D) |>.sub ((hG0.const_mul c).mul hϕ0)
  have hode := greenKernel_homogeneous_ode hts hr₁ hr₂ hr₃
  refine hd_all.congr_deriv ?_
  dsimp only [Function.comp_def]; rw [diffOp_apply]; linear_combination -ϕ s * hode

private lemma bddAbove_triple_bound {S : Set ℝ} {ϕ : ℝ → ℝ}
    (hb0 : BddAbove (range fun x : ℝ ↦ ‖ϕ x‖))
    (hb1 : BddAbove (range fun x : {x : ℝ // x ∉ S} ↦ ‖deriv ϕ x.1‖))
    (hb2 : BddAbove (range fun x : {x : ℝ // x ∉ S} ↦ ‖iteratedDeriv 2 ϕ x.1‖)) :
    ∃ M > 0, ∀ {s : ℝ}, s ∉ S → |ϕ s| ≤ M ∧ |deriv ϕ s| ≤ M ∧ |iteratedDeriv 2 ϕ s| ≤ M := by
  let M : ℝ := max (max (|hb0.choose| + 1) (|hb1.choose| + 1)) (|hb2.choose| + 1)
  refine ⟨M, lt_of_lt_of_le (by positivity) ((le_max_left _ _).trans (le_max_left _ _)),
    fun hs ↦ ⟨(abs_le_of_bddAbove hb0 _).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (abs_le_of_bddAbove hb1 ⟨_, hs⟩).trans ((le_max_right _ _).trans (le_max_left _ _)),
      (abs_le_of_bddAbove hb2 ⟨_, hs⟩).trans (le_max_right _ _)⟩⟩

private lemma ibpPrim_tendsto_atBot_and_atTop {c D lam₁ lam₂ lam₃ t₀ : ℝ}
    (hc : 0 < c) (h₁₂ : lam₁ < lam₂) (h₂₀ : lam₂ < 0) (h₀₃ : 0 < lam₃)
    {S : Set ℝ} (hS : S.Finite) {ϕ : ℝ → ℝ} (hb0 : BddAbove (range fun x : ℝ ↦ ‖ϕ x‖))
    (hb1 : BddAbove (range fun x : {x : ℝ // x ∉ S} ↦ ‖deriv ϕ x.1‖))
    (hb2 : BddAbove (range fun x : {x : ℝ // x ∉ S} ↦ ‖iteratedDeriv 2 ϕ x.1‖)) :
    Tendsto (ibpPrim c D lam₁ lam₂ lam₃ t₀ ϕ) atBot (nhds 0) ∧
    Tendsto (ibpPrim c D lam₁ lam₂ lam₃ t₀ ϕ) atTop (nhds 0) := by
  obtain ⟨γ, hγ, C_G, hCG, hG_bd⟩ := greenKernel_all_exp_bound hc h₁₂ h₂₀ h₀₃
  obtain ⟨M, _, hM⟩ := bddAbove_triple_bound hb0 hb1 hb2
  let K_tot : ℝ := (|c| * (3 * M) + |D| * (2 * M) + |c| * M) * C_G
  have hnotS : ∀ᶠ s : ℝ in atBot ⊔ atTop, s ∉ S := by
    rcases S.eq_empty_or_nonempty with rfl | _
    · exact Eventually.of_forall fun _ ↦ notMem_empty _
    · obtain ⟨a, ha⟩ := hS.bddBelow; obtain ⟨b, hb⟩ := hS.bddAbove
      exact eventually_sup.mpr ⟨(eventually_lt_atBot a).mono fun s hs hsS ↦ not_lt.mpr (ha hsS) hs,
        (eventually_gt_atTop b).mono fun s hs hsS ↦ not_lt.mpr (hb hsS) hs⟩
  have hbd_ev : ∀ᶠ s : ℝ in atBot ⊔ atTop,
      |ibpPrim c D lam₁ lam₂ lam₃ t₀ ϕ s| ≤ K_tot * Real.exp (-γ * |t₀ - s|) := by
    refine hnotS.mono fun s hsS ↦ ?_
    obtain ⟨h0, h1, h2⟩ := hM hsS; obtain ⟨hg0, hg1, hg2⟩ := hG_bd (t₀ - s)
    let E : ℝ := Real.exp (-γ * |t₀ - s|); let G := greenKernel c lam₁ lam₂ lam₃
    have hterm : ∀ {g u : ℝ}, |g| ≤ C_G * E → |u| ≤ M → |g * u| ≤ M * C_G * E := fun hg hu ↦ by
      rw [abs_mul, mul_comm M, mul_assoc]
      exact ((mul_le_mul_of_nonneg_right hg (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hu (mul_nonneg hCG.le (Real.exp_pos _).le))).trans_eq (by ring)
    have hsum3 : |G (t₀ - s) * iteratedDeriv 2 ϕ s + deriv G (t₀ - s) * deriv ϕ s +
        iteratedDeriv 2 G (t₀ - s) * ϕ s| ≤ 3 * (M * C_G * E) :=
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add (hterm hg0 h2) (hterm hg1 h1))) (hterm hg2 h0))).trans_eq (by ring)
    have hsum2 : |G (t₀ - s) * deriv ϕ s + deriv G (t₀ - s) * ϕ s| ≤ 2 * (M * C_G * E) :=
      ((abs_add_le _ _).trans (add_le_add (hterm hg0 h1) (hterm hg1 h0))).trans_eq (by ring)
    have htri : |ibpPrim c D lam₁ lam₂ lam₃ t₀ ϕ s| ≤ |c| * |G (t₀ - s) * iteratedDeriv 2 ϕ s +
        deriv G (t₀ - s) * deriv ϕ s + iteratedDeriv 2 G (t₀ - s) * ϕ s| +
        |D| * |G (t₀ - s) * deriv ϕ s + deriv G (t₀ - s) * ϕ s| + |c| * |G (t₀ - s) * ϕ s| := by
      unfold ibpPrim; refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add (abs_mul _ _).le (abs_mul _ _).le)) ?_); rw [mul_assoc c, abs_mul]
    exact htri.trans ((add_le_add (add_le_add (mul_le_mul_of_nonneg_left hsum3 (abs_nonneg c))
      (mul_le_mul_of_nonneg_left hsum2 (abs_nonneg D)))
      (mul_le_mul_of_nonneg_left (hterm hg0 h0) (abs_nonneg c))).trans_eq (by dsimp [K_tot]; ring))
  have hlim_abs : ∀ {l : Filter ℝ}, Tendsto (fun s : ℝ ↦ |t₀ - s|) l atTop →
      Tendsto (fun s : ℝ ↦ K_tot * Real.exp (-γ * |t₀ - s|)) l (nhds 0) := fun htabs ↦ by
    simpa using (Real.tendsto_exp_atBot.comp
      (htabs.const_mul_atTop_of_neg (neg_neg_of_pos hγ))).const_mul K_tot
  have hsub : (fun s : ℝ ↦ t₀ - s) = fun s ↦ t₀ + -s := funext fun _ ↦ sub_eq_add_neg _ _
  have hlim_bot := hlim_abs (tendsto_abs_atTop_atTop.comp
    (hsub ▸ (tendsto_const_nhds (x := t₀)).add_atTop tendsto_neg_atBot_atTop))
  have hlim_top := hlim_abs (tendsto_abs_atBot_atTop.comp
    (hsub ▸ (tendsto_const_nhds (x := t₀)).add_atBot tendsto_neg_atTop_atBot))
  exact ⟨tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hlim_bot (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hbd_ev.filter_mono le_sup_left)),
    tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hlim_top (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hbd_ev.filter_mono le_sup_right))⟩

/-- Green's kernel convolution representation of `F_op` on bounded continuous functions
`0 ≤ ϕ ≤ K` when `charPoly c D β` has three distinct real roots `λ₁ < λ₂ < 0 < λ₃`. -/
theorem F_op_eq_greenConvolution {c D β : ℝ} (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β)
    {τ : ℝ} (hτ : 0 ≤ τ) {K : ℝ} {f : HistorySpace τ → ℝ}
    (hC2 : CondC2 c hc hτ K β f) (hC3 : CondC3 c hc hτ K β f)
    {lam₁ lam₂ lam₃ : ℝ} (h₁₂ : lam₁ < lam₂) (h₂₀ : lam₂ < 0) (h₀₃ : 0 < lam₃)
    (hr₁ : charPoly c D β (lam₁ : ℂ) = 0) (hr₂ : charPoly c D β (lam₂ : ℂ) = 0)
    (hr₃ : charPoly c D β (lam₃ : ℂ) = 0)
    {ϕ : ℝ → ℝ} (hϕ : Continuous ϕ) (hbound : ∀ t : ℝ, 0 ≤ ϕ t ∧ ϕ t ≤ K) (t : ℝ) :
    F_op c D β hc hD hβ hτ K f hC3 ϕ hϕ hbound t =
      -∫ s : ℝ, greenKernel c lam₁ lam₂ lam₃ (t - s) * H_op c β hc hτ f ϕ hϕ s := by
  have hμ : (0 : ℝ) < min (-lam₂) lam₃ := lt_min (neg_pos.mpr h₂₀) h₀₃
  let u₀ : B_mu 0 := liftBmu0 ϕ hϕ hbound
  exact (F_weighted_eq_F_op hc hD hβ hτ hC2 hC3 le_rfl
    (spectralGap_of_three_roots hc h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ hμ) (ϕ := u₀) hbound t).symm.trans
    (F_weighted_eq_greenConvolution hc hD hβ hτ hC2 h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ le_rfl hμ u₀ t)

private abbrev ibpJumpAt (c D lam₁ lam₂ lam₃ t₀ x dL dR ddL ddR : ℝ) : ℝ :=
  (c * deriv (greenKernel c lam₁ lam₂ lam₃) (t₀ - x) +
    D * greenKernel c lam₁ lam₂ lam₃ (t₀ - x)) * (dL - dR) +
  c * greenKernel c lam₁ lam₂ lam₃ (t₀ - x) * (ddL - ddR)

private lemma ibpPrim_tendsto_of_G2 {c D lam₁ lam₂ lam₃ t₀ x d dd g2 : ℝ} {s : Set ℝ}
    (hG0 : Tendsto (fun y : ℝ ↦ greenKernel c lam₁ lam₂ lam₃ (t₀ - y))
      (nhdsWithin x s) (nhds (greenKernel c lam₁ lam₂ lam₃ (t₀ - x))))
    (hG1 : Tendsto (fun y : ℝ ↦ deriv (greenKernel c lam₁ lam₂ lam₃) (t₀ - y))
      (nhdsWithin x s) (nhds (deriv (greenKernel c lam₁ lam₂ lam₃) (t₀ - x))))
    (hG2 : Tendsto (fun y : ℝ ↦ iteratedDeriv 2 (greenKernel c lam₁ lam₂ lam₃) (t₀ - y))
      (nhdsWithin x s) (nhds g2))
    {ϕ : ℝ → ℝ} (hϕ : Tendsto ϕ (nhdsWithin x s) (nhds (ϕ x)))
    (hd : Tendsto (deriv ϕ) (nhdsWithin x s) (nhds d))
    (hdd : Tendsto (iteratedDeriv 2 ϕ) (nhdsWithin x s) (nhds dd)) :
    Tendsto (ibpPrim c D lam₁ lam₂ lam₃ t₀ ϕ) (nhdsWithin x s)
      (nhds (c * (greenKernel c lam₁ lam₂ lam₃ (t₀ - x) * dd +
        deriv (greenKernel c lam₁ lam₂ lam₃) (t₀ - x) * d + g2 * ϕ x) +
        D * (greenKernel c lam₁ lam₂ lam₃ (t₀ - x) * d +
        deriv (greenKernel c lam₁ lam₂ lam₃) (t₀ - x) * ϕ x) -
        c * greenKernel c lam₁ lam₂ lam₃ (t₀ - x) * ϕ x)) :=
  (((((hG0.mul hdd).add (hG1.mul hd)).add (hG2.mul hϕ)).const_mul c).add
    (((hG0.mul hd).add (hG1.mul hϕ)).const_mul D)).sub ((hG0.const_mul c).mul hϕ)

private lemma ibpPrim_oneSided_limits {c D lam₁ lam₂ lam₃ t₀ x dL dR ddL ddR : ℝ}
    (hc : c ≠ 0) (h₁₂ : lam₁ ≠ lam₂) (h₁₃ : lam₁ ≠ lam₃) (h₂₃ : lam₂ ≠ lam₃)
    {ϕ : ℝ → ℝ} (hϕx : ContinuousAt ϕ x)
    (hdL : Tendsto (deriv ϕ) (nhdsWithin x (Iio x)) (nhds dL))
    (hdR : Tendsto (deriv ϕ) (nhdsWithin x (Ioi x)) (nhds dR))
    (hddL : Tendsto (iteratedDeriv 2 ϕ) (nhdsWithin x (Iio x)) (nhds ddL))
    (hddR : Tendsto (iteratedDeriv 2 ϕ) (nhdsWithin x (Ioi x)) (nhds ddR)) :
    ∃ LMinus LPlus : ℝ,
      Tendsto (ibpPrim c D lam₁ lam₂ lam₃ t₀ ϕ) (nhdsWithin x (Iio x)) (nhds LMinus) ∧
      Tendsto (ibpPrim c D lam₁ lam₂ lam₃ t₀ ϕ) (nhdsWithin x (Ioi x)) (nhds LPlus) ∧
      LMinus - LPlus =
        (if x = t₀ then ϕ t₀ else 0) + ibpJumpAt c D lam₁ lam₂ lam₃ t₀ x dL dR ddL ddR := by
  let G := greenKernel c lam₁ lam₂ lam₃
  have hsub_cont : ContinuousAt (fun s : ℝ ↦ t₀ - s) x :=
    (continuous_const.sub continuous_id).continuousAt
  have hG0 : ContinuousAt (fun y : ℝ ↦ G (t₀ - y)) x :=
    (greenKernel_continuous hc h₁₂ h₁₃ h₂₃).continuousAt.comp hsub_cont
  have hG1 : ContinuousAt (fun y : ℝ ↦ deriv G (t₀ - y)) x :=
    (greenKernel_deriv_continuous hc h₁₂ h₁₃ h₂₃).continuousAt.comp hsub_cont
  by_cases hxt₀ : x = t₀
  · subst hxt₀
    obtain ⟨lPlus, lMinus, hlPlus, hlMinus, hjump⟩ := greenKernel_secondDeriv_jump hc h₁₂ h₁₃ h₂₃
    have hG2L := hlPlus.comp (tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using hsub_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio x)),
       eventually_mem_nhdsWithin.mono fun s hs ↦ mem_Ioi.mpr (sub_pos.mpr (mem_Iio.mp hs))⟩)
    have hG2R := hlMinus.comp (tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using hsub_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi x)),
       eventually_mem_nhdsWithin.mono fun s hs ↦ mem_Iio.mpr (sub_neg.mpr (mem_Ioi.mp hs))⟩)
    refine ⟨_, _, ibpPrim_tendsto_of_G2 hG0.continuousWithinAt hG1.continuousWithinAt hG2L
        hϕx.continuousWithinAt hdL hddL, ibpPrim_tendsto_of_G2 hG0.continuousWithinAt
        hG1.continuousWithinAt hG2R hϕx.continuousWithinAt hdR hddR, ?_⟩
    simp only [↓reduceIte]; have h1 : c * (lPlus - lMinus) * ϕ x = ϕ x := by rw [hjump]; field_simp
    linear_combination h1
  · obtain ⟨_, _, hGd2⟩ := hasDerivAt_zero_one_two_of_contDiffOn
      isOpen_ne (f := G) (contDiffOn_greenKernel_compl_zero 3) (sub_ne_zero.mpr (Ne.symm hxt₀))
    have hG2 : ContinuousAt (fun y : ℝ ↦ iteratedDeriv 2 G (t₀ - y)) x :=
      hGd2.continuousAt.comp hsub_cont
    refine ⟨_, _, ibpPrim_tendsto_of_G2 hG0.continuousWithinAt hG1.continuousWithinAt
        hG2.continuousWithinAt hϕx.continuousWithinAt hdL hddL, ibpPrim_tendsto_of_G2
        hG0.continuousWithinAt hG1.continuousWithinAt hG2.continuousWithinAt
        hϕx.continuousWithinAt hdR hddR, ?_⟩
    simp only [hxt₀, ↓reduceIte]; ring

private lemma integral_Ioo_of_hasDerivAt_of_tendsto {a b Lₐ Lb : ℝ} (hab : a < b)
    {F f : ℝ → ℝ} (hderiv : ∀ x ∈ Ioo a b, HasDerivAt F (f x) x)
    (hf_int : IntegrableOn f (Ioo a b)) (hLa : Tendsto F (nhdsWithin a (Ioi a)) (nhds Lₐ))
    (hLb : Tendsto F (nhdsWithin b (Iio b)) (nhds Lb)) : ∫ x in Ioo a b, f x = Lb - Lₐ := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hab hderiv
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hf_int) hLa hLb
  rwa [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo] at hftc

private lemma integral_Ioi_of_hasDerivAt_of_tendsto_nhdsWithin {a Lₐ : ℝ}
    {F f : ℝ → ℝ} (hderiv : ∀ x ∈ Ioi a, HasDerivAt F (f x) x) (hf_int : IntegrableOn f (Ioi a))
    (hLa : Tendsto F (nhdsWithin a (Ioi a)) (nhds Lₐ)) (htop : Tendsto F atTop (nhds 0)) :
    ∫ x in Ioi a, f x = -Lₐ := by
  let F_ext : ℝ → ℝ := fun x ↦ if x ≤ a then Lₐ else F x
  have hF_ext_eq : ∀ x ∈ Ioi a, F_ext x = F x := fun x hx ↦ by simp [F_ext, not_le.mpr hx]
  have hcont : ContinuousWithinAt F_ext (Ici a) a := by
    have hIci : Ici a = Ioi a ∪ {a} := by ext x; simp [le_iff_lt_or_eq, or_comm]
    rw [ContinuousWithinAt, hIci, nhdsWithin_union, tendsto_sup, nhdsWithin_singleton]
    have hFa : F_ext a = Lₐ := by simp [F_ext]
    rw [hFa]; exact ⟨hLa.congr' (eventually_mem_nhdsWithin.mono fun y hy ↦ (hF_ext_eq y hy).symm),
      by simpa [hFa] using tendsto_pure_nhds F_ext a⟩
  simpa [F_ext] using integral_Ioi_of_hasDerivAt_of_tendsto hcont
    (fun x hx ↦ (hderiv x hx).congr_of_eventuallyEq (eventuallyEq_of_mem (Ioi_mem_nhds hx)
      hF_ext_eq)) hf_int (htop.congr' ((eventually_gt_atTop a).mono fun x hx ↦
      (hF_ext_eq x hx).symm))

private lemma integral_Iio_of_hasDerivAt_of_tendsto_nhdsWithin {b Lb : ℝ}
    {F f : ℝ → ℝ} (hderiv : ∀ x ∈ Iio b, HasDerivAt F (f x) x) (hf_int : IntegrableOn f (Iio b))
    (hLb : Tendsto F (nhdsWithin b (Iio b)) (nhds Lb)) (hbot : Tendsto F atBot (nhds 0)) :
    ∫ x in Iio b, f x = Lb := by
  have hG_lim : Tendsto (fun y : ℝ ↦ -F (-y)) (nhdsWithin (-b) (Ioi (-b))) (nhds (-Lb)) :=
    (hLb.comp (tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using (continuous_neg.continuousAt (x := -b)).tendsto.mono_left nhdsWithin_le_nhds,
       eventually_mem_nhdsWithin.mono fun y hy ↦ mem_Iio.mpr (neg_lt.mp (mem_Ioi.mp hy))⟩)).neg
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto_nhdsWithin
    (fun y hy ↦ ((hderiv (-y) (neg_lt.mp hy)).comp y (hasDerivAt_neg y)).neg.congr_deriv (by ring))
    (by rw [show Ioi (-b) = Neg.neg ⁻¹' Iio b by ext y; simp]; exact hf_int.comp_neg)
    hG_lim (by rw [← neg_zero]; exact (hbot.comp tendsto_neg_atTop_atBot).neg)
  have hch : ∫ x in Iio b, f x = ∫ y in Ioi (-b), f (-y) := by
    rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
      ← integral_neg_eq_self (fun y : ℝ ↦ indicator (Ioi (-b)) (fun z ↦ f (-z)) y) volume]
    congr 1; ext y; simp [indicator]
  linarith

private lemma integral_split_fin {g : ℝ → ℝ} (hint : Integrable g) :
    ∀ (N : ℕ) (p : Fin (N + 1) → ℝ), StrictMono p →
      ∫ s : ℝ, g s = (∫ s in Iio (p 0), g s) +
        (∑ j : Fin N, ∫ s in Ioo (p j.castSucc) (p j.succ), g s) +
        (∫ s in Ioi (p (Fin.last N)), g s)
  | 0, p, _ => by
    have hae : (Iio (p 0) ∪ Ioi (p 0)) =ᵐ[volume] (univ : Set ℝ) := by
      rw [Iio_union_Ioi, eventuallyEqSet_iff, ae_iff]
      exact measure_mono_null (fun s hs ↦ by simpa using hs) (measure_singleton (p 0))
    rw [Finset.univ_eq_empty, Finset.sum_empty, add_zero, ← setIntegral_univ,
      ← setIntegral_congr_set (f := g) hae, setIntegral_union (disjoint_left.mpr fun _ h1 h2 ↦
        lt_asymm (mem_Iio.mp h1) (mem_Ioi.mp h2)) measurableSet_Ioi hint.integrableOn
        hint.integrableOn]; rfl
  | N + 1, p, hp => by
    have hsplit_tail : ∫ s in Ioi (p (Fin.last N).castSucc), g s =
        (∫ s in Ioo (p (Fin.last N).castSucc) (p (Fin.last (N + 1))), g s) +
        (∫ s in Ioi (p (Fin.last (N + 1))), g s) := by
      have hae : (Ioo (p (Fin.last N).castSucc) (p (Fin.last (N + 1))) ∪
          Ioi (p (Fin.last (N + 1)))) =ᵐ[volume] Ioi (p (Fin.last N).castSucc) := by
        rw [show Ioo (p (Fin.last N).castSucc) (p (Fin.last (N + 1))) ∪
            Ioi (p (Fin.last (N + 1))) = Ioi (p (Fin.last N).castSucc) \ {p (Fin.last (N + 1))} by
          have hlt := hp (Fin.castSucc_lt_succ (i := Fin.last N))
          ext s; simp only [mem_union, mem_Ioo, mem_Ioi, Set.mem_sdiff]
          exact ⟨fun | Or.inl ⟨h1, h2⟩ => ⟨h1, h2.ne⟩ | Or.inr h2 => ⟨hlt.trans h2, h2.ne'⟩,
            fun ⟨h1, hne⟩ ↦ (lt_trichotomy s (p (Fin.last (N + 1)))).elim (fun h ↦ Or.inl ⟨h1, h⟩)
              fun h ↦ h.elim (fun heq ↦ absurd heq hne) Or.inr⟩]
        exact sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (measure_singleton _))
      rw [← setIntegral_congr_set (f := g) hae, setIntegral_union (disjoint_left.mpr fun _ h1 h2 ↦
        lt_asymm (mem_Ioo.mp h1).2 (mem_Ioi.mp h2)) measurableSet_Ioi hint.integrableOn
        hint.integrableOn]
    rw [integral_split_fin hint N (fun k ↦ p k.castSucc) (fun _ _ h ↦ hp h), hsplit_tail]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    simp only [Fin.succ_last, Fin.castSucc_zero, Fin.succ_castSucc]; ring

private lemma fin_telescope : ∀ (M : ℕ) (a b : Fin (M + 1) → ℝ),
    a 0 + (∑ j : Fin M, (a j.succ - b j.castSucc)) + (-b (Fin.last M)) =
      ∑ k : Fin (M + 1), (a k - b k)
  | 0, a, b => by simp; ring
  | M + 1, a, b => by
    have ih := fin_telescope M (fun k ↦ a k.castSucc) (fun k ↦ b k.castSucc)
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.succ_castSucc, Fin.succ_last, Fin.castSucc_zero] at ih ⊢; linarith

private lemma piecewise_green_integrable {c D β lam₁ lam₂ lam₃ : ℝ} (hc : 0 < c)
    (h₁₂ : lam₁ < lam₂) (h₂₀ : lam₂ < 0) (h₀₃ : 0 < lam₃) {S : Set ℝ} (hS : S.Finite)
    {ϕ : ℝ → ℝ} (hcont : Continuous ϕ) (hb0 : BddAbove (range fun x : ℝ ↦ ‖ϕ x‖))
    (hb1 : BddAbove (range fun x : {x : ℝ // x ∉ S} ↦ ‖deriv ϕ x.1‖))
    (hb2 : BddAbove (range fun x : {x : ℝ // x ∉ S} ↦ ‖iteratedDeriv 2 ϕ x.1‖))
    (hb3 : BddAbove (range fun x : {x : ℝ // x ∉ S} ↦ ‖iteratedDeriv 3 ϕ x.1‖)) (t₀ : ℝ) :
    Integrable (fun s : ℝ ↦ greenKernel c lam₁ lam₂ lam₃ (t₀ - s) * diffOp c D β ϕ s) := by
  have h₂₃ : lam₂ < lam₃ := h₂₀.trans h₀₃; have h₁₃ : lam₁ < lam₃ := h₁₂.trans h₂₃
  obtain ⟨γ, hγ, C_G, _, hG_bd⟩ := greenKernel_all_exp_bound hc h₁₂ h₂₀ h₀₃
  obtain ⟨M₀, _, hM₀⟩ := bddAbove_triple_bound hb0 hb1 hb2
  let M : ℝ := max M₀ (|hb3.choose| + 1); let C_tot : ℝ := C_G * ((|c| + |D| + |c| + |β|) * M)
  have haes : AEStronglyMeasurable
      (fun s : ℝ ↦ greenKernel c lam₁ lam₂ lam₃ (t₀ - s) * diffOp c D β ϕ s) volume := by
    have hfn2 : iteratedDeriv 2 ϕ = deriv (deriv ϕ) :=
      funext fun _ ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hfn3 : iteratedDeriv 3 ϕ = deriv (deriv (deriv ϕ)) :=
      funext fun _ ↦ by rw [iteratedDeriv_succ, hfn2]
    rw [show (fun s : ℝ ↦ greenKernel c lam₁ lam₂ lam₃ (t₀ - s) * diffOp c D β ϕ s) =
        fun s ↦ greenKernel c lam₁ lam₂ lam₃ (t₀ - s) * (c * iteratedDeriv 3 ϕ s +
          D * iteratedDeriv 2 ϕ s - c * deriv ϕ s - β * ϕ s) from
        funext fun s ↦ (by rw [diffOp_apply])]
    exact (((greenKernel_continuous hc.ne' h₁₂.ne h₁₃.ne h₂₃.ne).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
      ((((((by rw [hfn3]; exact aestronglyMeasurable_deriv _ volume :
            AEStronglyMeasurable (iteratedDeriv 3 ϕ) volume).const_mul c).add
          ((by rw [hfn2]; exact aestronglyMeasurable_deriv _ volume :
            AEStronglyMeasurable (iteratedDeriv 2 ϕ) volume).const_mul D)).sub
          ((aestronglyMeasurable_deriv ϕ volume).const_mul c)).sub
        (hcont.aestronglyMeasurable.const_mul β)))
  have hint_exp : Integrable (fun s : ℝ ↦ C_tot * Real.exp (-γ * |t₀ - s|)) :=
    (((TauCeti.integrable_exp_neg_mul_abs hγ).comp_sub_right t₀).congr
      (Eventually.of_forall fun s ↦ by simp [neg_mul, abs_sub_comm])).const_mul C_tot
  refine hint_exp.mono' haes ?_
  filter_upwards [compl_mem_ae_iff.mpr (hS.measure_zero volume)] with s hsS
  rw [Real.norm_eq_abs, abs_mul, diffOp_apply]
  obtain ⟨h0', h1', h2'⟩ := hM₀ hsS
  have h0 : |ϕ s| ≤ M := h0'.trans (le_max_left _ _)
  have h1 : |deriv ϕ s| ≤ M := h1'.trans (le_max_left _ _)
  have h2 : |iteratedDeriv 2 ϕ s| ≤ M := h2'.trans (le_max_left _ _)
  have h3 : |iteratedDeriv 3 ϕ s| ≤ M := (abs_le_of_bddAbove hb3 ⟨s, hsS⟩).trans (le_max_right _ _)
  have ha1 := abs_sub (c * iteratedDeriv 3 ϕ s + D * iteratedDeriv 2 ϕ s - c * deriv ϕ s) (β * ϕ s)
  have ha2 := abs_sub (c * iteratedDeriv 3 ϕ s + D * iteratedDeriv 2 ϕ s) (c * deriv ϕ s)
  have ha3 := abs_add_le (c * iteratedDeriv 3 ϕ s) (D * iteratedDeriv 2 ϕ s)
  simp only [abs_mul] at ha1 ha2 ha3
  have hL_bd : |c * iteratedDeriv 3 ϕ s + D * iteratedDeriv 2 ϕ s - c * deriv ϕ s - β * ϕ s| ≤
      (|c| + |D| + |c| + |β|) * M := by nlinarith [abs_nonneg c, abs_nonneg D, abs_nonneg β]
  exact ((mul_le_mul (hG_bd (t₀ - s)).1 hL_bd (abs_nonneg _) (by positivity)).trans_eq
    (by dsimp [C_tot]; ring))

/-- Lemma 3.14 (piecewise integration by parts with Green's kernel):
for a piecewise `C^3` continuous function `ϕ` with sorted corners `t : Fin m → ℝ`, one-sided
first-derivative limits `(dL, dR)`, and one-sided second-derivative limits `(ddL, ddR)`,
`∫_{-∞}^∞ G(t₀ - s) (L ϕ)(s) ds` equals `ϕ(t₀)` plus the boundary jump sum at the corners `t_i`. -/
theorem piecewise_green_ibp {c D β : ℝ} (hc : 0 < c) {lam₁ lam₂ lam₃ : ℝ} (h₁₂ : lam₁ < lam₂)
    (h₂₀ : lam₂ < 0) (h₀₃ : 0 < lam₃) (hr₁ : charPoly c D β (lam₁ : ℂ) = 0)
    (hr₂ : charPoly c D β (lam₂ : ℂ) = 0) (hr₃ : charPoly c D β (lam₃ : ℂ) = 0)
    {m : ℕ} {t : Fin m → ℝ} (ht : StrictMono t) {ϕ : ℝ → ℝ} (hcont : Continuous ϕ)
    (hcd : ContDiffOn ℝ 3 ϕ {x : ℝ | x ∉ Set.range t})
    (hb0 : BddAbove (Set.range fun x : ℝ ↦ ‖ϕ x‖))
    (hb1 : BddAbove (Set.range fun x : {x : ℝ // x ∉ Set.range t} ↦ ‖deriv ϕ x.1‖))
    (hb2 : BddAbove (Set.range fun x : {x : ℝ // x ∉ Set.range t} ↦ ‖iteratedDeriv 2 ϕ x.1‖))
    (hb3 : BddAbove (Set.range fun x : {x : ℝ // x ∉ Set.range t} ↦ ‖iteratedDeriv 3 ϕ x.1‖))
    {dL dR ddL ddR : Fin m → ℝ}
    (hdL : ∀ i : Fin m, Filter.Tendsto (deriv ϕ) (nhdsWithin (t i) (Set.Iio (t i))) (nhds (dL i)))
    (hdR : ∀ i : Fin m, Filter.Tendsto (deriv ϕ) (nhdsWithin (t i) (Set.Ioi (t i))) (nhds (dR i)))
    (hddL : ∀ i : Fin m,
      Filter.Tendsto (iteratedDeriv 2 ϕ) (nhdsWithin (t i) (Set.Iio (t i))) (nhds (ddL i)))
    (hddR : ∀ i : Fin m,
      Filter.Tendsto (iteratedDeriv 2 ϕ) (nhdsWithin (t i) (Set.Ioi (t i))) (nhds (ddR i)))
    (t₀ : ℝ) :
    Integrable (fun s : ℝ ↦ greenKernel c lam₁ lam₂ lam₃ (t₀ - s) * diffOp c D β ϕ s) ∧
    ∫ s : ℝ, greenKernel c lam₁ lam₂ lam₃ (t₀ - s) * diffOp c D β ϕ s =
      ϕ t₀ + ∑ i : Fin m,
        ((c * deriv (greenKernel c lam₁ lam₂ lam₃) (t₀ - t i) +
            D * greenKernel c lam₁ lam₂ lam₃ (t₀ - t i)) * (dL i - dR i) +
          c * greenKernel c lam₁ lam₂ lam₃ (t₀ - t i) * (ddL i - ddR i)) := by
  have h₂₃ : lam₂ < lam₃ := h₂₀.trans h₀₃; have h₁₃ : lam₁ < lam₃ := h₁₂.trans h₂₃
  let S : Set ℝ := range t; have hS : S.Finite := finite_range t
  let g : ℝ → ℝ := fun s ↦ greenKernel c lam₁ lam₂ lam₃ (t₀ - s) * diffOp c D β ϕ s
  have hint_g := piecewise_green_integrable (D := D) (β := β) hc h₁₂ h₂₀ h₀₃ hS hcont hb0 hb1 hb2
    hb3 t₀
  refine ⟨hint_g, ?_⟩
  let P : Finset ℝ := Finset.univ.image t ∪ {t₀}
  have hP_card : 0 < P.card := Finset.card_pos.mpr ⟨t₀, by simp [P]⟩
  let N : ℕ := P.card - 1; have hN : P.card = N + 1 := (Nat.succ_pred_eq_of_pos hP_card).symm
  let p : Fin (N + 1) → ℝ := P.orderEmbOfFin hN
  have hp_mono : StrictMono p := (P.orderEmbOfFin hN).strictMono
  have hp_range : range p = (P : Set ℝ) := by simp [p]
  let J : Fin m → ℝ := fun i ↦ ibpJumpAt c D lam₁ lam₂ lam₃ t₀ (t i) (dL i) (dR i) (ddL i) (ddR i)
  have h_oneSided : ∀ k : Fin (N + 1), ∃ LMinus LPlus : ℝ,
      Tendsto (ibpPrim c D lam₁ lam₂ lam₃ t₀ ϕ) (nhdsWithin (p k) (Iio (p k))) (nhds LMinus) ∧
      Tendsto (ibpPrim c D lam₁ lam₂ lam₃ t₀ ϕ) (nhdsWithin (p k) (Ioi (p k))) (nhds LPlus) ∧
      LMinus - LPlus =
        (if p k = t₀ then ϕ t₀ else 0) + ∑ i : Fin m, if p k = t i then J i else 0 := by
    intro k; by_cases hmem : p k ∈ S
    · obtain ⟨i, hi⟩ := hmem
      obtain ⟨LMinus, LPlus, hL, hR, hdiff⟩ := ibpPrim_oneSided_limits hc.ne' h₁₂.ne h₁₃.ne h₂₃.ne
        (hcont.continuousAt (x := p k)) (hi ▸ hdL i) (hi ▸ hdR i) (hi ▸ hddL i) (hi ▸ hddR i)
      refine ⟨LMinus, LPlus, hL, hR, ?_⟩
      have hsum_i : (∑ j : Fin m, if p k = t j then J j else 0) = J i := by
        rw [Finset.sum_eq_single i (fun j _ hne ↦ ite_eq_right_iff.mpr fun h ↦
          absurd (ht.injective (hi.trans h)) hne.symm) (fun habs ↦ absurd (Finset.mem_univ i) habs)]
        simp [hi]
      rw [hdiff, hsum_i, ← hi]
    · obtain ⟨_, hd1, hd2⟩ := hasDerivAt_zero_one_two_of_contDiffOn
        hS.isClosed.isOpen_compl hcd hmem
      obtain ⟨LMinus, LPlus, hL, hR, hdiff⟩ := ibpPrim_oneSided_limits hc.ne' h₁₂.ne h₁₃.ne h₂₃.ne
        (hcont.continuousAt (x := p k)) (hd1.continuousAt (x := p k)).continuousWithinAt
        (hd1.continuousAt (x := p k)).continuousWithinAt
        (hd2.continuousAt (x := p k)).continuousWithinAt
        (hd2.continuousAt (x := p k)).continuousWithinAt
      refine ⟨LMinus, LPlus, hL, hR, ?_⟩
      have hsum_0 : (∑ j : Fin m, if p k = t j then J j else 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd ⟨j, h.symm⟩ hmem
      simp only [ibpJumpAt, sub_self, mul_zero, add_zero] at hdiff; rw [hdiff, hsum_0, add_zero]
  choose LMinus LPlus hL_lim hR_lim hLR_diff using h_oneSided
  obtain ⟨hbot, htop⟩ := ibpPrim_tendsto_atBot_and_atTop hc h₁₂ h₂₀ h₀₃ hS hb0 hb1 hb2
  have hderiv_notP : ∀ s : ℝ, (∀ k : Fin (N + 1), s ≠ p k) →
      HasDerivAt (ibpPrim c D lam₁ lam₂ lam₃ t₀ ϕ) (g s) s := fun s hsP ↦ by
    have hsP' : s ∉ P := by
      rw [← Finset.mem_coe, ← hp_range]; rintro ⟨k, rfl⟩; exact hsP k rfl
    simp only [P, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton, not_or] at hsP'
    exact hasDerivAt_ibpPrim hr₁ hr₂ hr₃ hS hcd (fun ⟨i, hi⟩ ↦ hsP'.1 ⟨i, hi⟩) hsP'.2
  have hsum_single : ∀ (y v : ℝ), y ∈ range p → (∑ k : Fin (N + 1), if p k = y then v else 0) = v :=
    fun y v ⟨k₀, hk₀⟩ ↦ by
      rw [Finset.sum_eq_single k₀ (fun k _ hne ↦ ite_eq_right_iff.mpr fun h ↦
        absurd (hp_mono.injective (h.trans hk₀.symm)) hne)
        (fun habs ↦ absurd (Finset.mem_univ k₀) habs)]; simp [hk₀]
  have h_int_Iio : ∫ s in Iio (p 0), g s = LMinus 0 :=
    integral_Iio_of_hasDerivAt_of_tendsto_nhdsWithin (fun s hs ↦ hderiv_notP s fun k h ↦
      not_lt.mpr (hp_mono.monotone (Nat.zero_le k)) (h ▸ hs)) hint_g.integrableOn (hL_lim 0) hbot
  have h_int_Ioo : ∀ j : Fin N, ∫ s in Ioo (p j.castSucc) (p j.succ), g s =
      LMinus j.succ - LPlus j.castSucc := fun j ↦
    integral_Ioo_of_hasDerivAt_of_tendsto (hp_mono Fin.castSucc_lt_succ) (fun s hs ↦
      hderiv_notP s fun k h ↦ (le_or_gt k j.castSucc).elim
        (fun hk ↦ not_lt.mpr (hp_mono.monotone hk) (h ▸ hs.1))
        (fun hk ↦ not_lt.mpr (hp_mono.monotone (Nat.succ_le_of_lt hk)) (h ▸ hs.2)))
      hint_g.integrableOn (hR_lim j.castSucc) (hL_lim j.succ)
  have h_int_Ioi : ∫ s in Ioi (p (Fin.last N)), g s = -LPlus (Fin.last N) :=
    integral_Ioi_of_hasDerivAt_of_tendsto_nhdsWithin (fun s hs ↦ hderiv_notP s fun k h ↦
      not_lt.mpr (hp_mono.monotone (Fin.le_last k)) (h ▸ hs))
      hint_g.integrableOn (hR_lim (Fin.last N)) htop
  rw [integral_split_fin hint_g N p hp_mono, h_int_Iio, h_int_Ioi,
    Finset.sum_congr rfl (fun j _ ↦ h_int_Ioo j), fin_telescope N LMinus LPlus]
  simp only [hLR_diff, Finset.sum_add_distrib]
  have hsum_J :
      (∑ y : Fin m, ∑ x : Fin (N + 1), if p x = t y then J y else 0) = ∑ y : Fin m, J y := by
    congr 1; funext y; exact hsum_single (t y) (J y) (by rw [hp_range]; simp [P])
  rw [hsum_single t₀ (ϕ t₀) (by rw [hp_range]; simp [P]), Finset.sum_comm, hsum_J]
  simp [J, Finset.sum_add_distrib]

private lemma integrable_greenKernel_mul_bounded {c lam₁ lam₂ lam₃ M : ℝ}
    (hc : 0 < c) (h₁₂ : lam₁ < lam₂) (h₂₀ : lam₂ < 0) (h₀₃ : 0 < lam₃)
    {h : ℝ → ℝ} (hh_cont : Continuous h) (hh_bd : ∀ s : ℝ, |h s| ≤ M) (t₀ : ℝ) :
    Integrable (fun s : ℝ ↦ greenKernel c lam₁ lam₂ lam₃ (t₀ - s) * h s) := by
  have h₂₃ : lam₂ < lam₃ := h₂₀.trans h₀₃; have h₁₃ : lam₁ < lam₃ := h₁₂.trans h₂₃
  obtain ⟨γ, hγ, C_G, _, hG_bd⟩ := greenKernel_all_exp_bound hc h₁₂ h₂₀ h₀₃
  have hcont : Continuous (fun s : ℝ ↦ greenKernel c lam₁ lam₂ lam₃ (t₀ - s) * h s) :=
    ((greenKernel_continuous hc.ne' h₁₂.ne h₁₃.ne h₂₃.ne).comp
      (continuous_const.sub continuous_id)).mul hh_cont
  have hint_exp : Integrable (fun s : ℝ ↦ C_G * M * Real.exp (-γ * |t₀ - s|)) :=
    (((TauCeti.integrable_exp_neg_mul_abs hγ).comp_sub_right t₀).congr
      (Eventually.of_forall fun s ↦ by simp [neg_mul, abs_sub_comm])).const_mul (C_G * M)
  refine hint_exp.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun s ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul (hG_bd (t₀ - s)).1 (hh_bd s) (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- Piecewise Green representation of `ϕ(t₀) - F(ϕ)(t₀)` for a `BC^1` function `ϕ ∈ BC(ℝ, [0, K])`
that is `C^3` off finitely many sorted corners `t_1 < ... < t_m` with one-sided second-derivative
limits `(ddL, ddR)`. -/
theorem phi_sub_F_op_piecewise_eq {c D β : ℝ} (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β) {τ : ℝ}
    (hτ : 0 ≤ τ) {K : ℝ} {f : HistorySpace τ → ℝ} (hC2 : CondC2 c hc hτ K β f)
    (hC3 : CondC3 c hc hτ K β f) {lam₁ lam₂ lam₃ : ℝ} (h₁₂ : lam₁ < lam₂) (h₂₀ : lam₂ < 0)
    (h₀₃ : 0 < lam₃) (hr₁ : charPoly c D β (lam₁ : ℂ) = 0) (hr₂ : charPoly c D β (lam₂ : ℂ) = 0)
    (hr₃ : charPoly c D β (lam₃ : ℂ) = 0) {ϕ : ℝ → ℝ} (hϕ1 : MemBCk 1 ϕ)
    (hbound : ∀ t : ℝ, 0 ≤ ϕ t ∧ ϕ t ≤ K) {m : ℕ} {t : Fin m → ℝ} (ht : StrictMono t)
    (hcd : ContDiffOn ℝ 3 ϕ {x : ℝ | x ∉ range t})
    (hb2 : BddAbove (range fun x : {x : ℝ // x ∉ range t} ↦ ‖iteratedDeriv 2 ϕ x.1‖))
    (hb3 : BddAbove (range fun x : {x : ℝ // x ∉ range t} ↦ ‖iteratedDeriv 3 ϕ x.1‖))
    {ddL ddR : Fin m → ℝ}
    (hddL : ∀ i : Fin m, Tendsto (iteratedDeriv 2 ϕ) (nhdsWithin (t i) (Iio (t i))) (nhds (ddL i)))
    (hddR : ∀ i : Fin m, Tendsto (iteratedDeriv 2 ϕ) (nhdsWithin (t i) (Ioi (t i))) (nhds (ddR i)))
    (t₀ : ℝ) :
    ϕ t₀ - F_op c D β hc hD hβ hτ K f hC3 ϕ hϕ1.1.continuous hbound t₀ =
      (∫ s : ℝ, greenKernel c lam₁ lam₂ lam₃ (t₀ - s) *
        (c * iteratedDeriv 3 ϕ s + D * iteratedDeriv 2 ϕ s - c * deriv ϕ s +
          scaledReaction c hc hτ f
            (historySegment (c * τ) (mul_nonneg hc.le hτ) ϕ hϕ1.1.continuous s))) -
      ∑ i : Fin m, c * greenKernel c lam₁ lam₂ lam₃ (t₀ - t i) * (ddL i - ddR i) := by
  have hcont : Continuous ϕ := hϕ1.1.continuous
  have hd_cont : Continuous (deriv ϕ) := (contDiff_one_iff_deriv.mp hϕ1.1).2
  obtain ⟨C₁, hC₁⟩ := hϕ1.2 1 le_rfl
  obtain ⟨hint_L, hibp⟩ := piecewise_green_ibp hc h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ ht hcont hcd
    (hϕ1.2 0 zero_le_one) ⟨C₁, by rintro _ ⟨x, rfl⟩; simpa [iteratedDeriv_one] using hC₁ ⟨x.1, rfl⟩⟩
    hb2 hb3 (fun _ ↦ hd_cont.continuousWithinAt) (fun _ ↦ hd_cont.continuousWithinAt) hddL hddR t₀
  let H₀ := H_weighted hc hτ hC2 le_rfl (liftBmu0 ϕ hcont hbound)
  have hint_H : Integrable
      (fun s : ℝ ↦ greenKernel c lam₁ lam₂ lam₃ (t₀ - s) * H_op c β hc hτ f ϕ hcont s) :=
    integrable_greenKernel_mul_bounded hc h₁₂ h₂₀ h₀₃ (h := H_op c β hc hτ f ϕ hcont)
      H₀.continuous_toFun
      (fun s ↦ by change |(H₀ : ℝ → ℝ) s| ≤ ‖H₀‖; simpa using H₀.norm_apply_le_exp_mul_norm s) t₀
  have hadd := integral_add hint_L hint_H
  have hsum_fn : (fun s : ℝ ↦ greenKernel c lam₁ lam₂ lam₃ (t₀ - s) * diffOp c D β ϕ s +
      greenKernel c lam₁ lam₂ lam₃ (t₀ - s) * H_op c β hc hτ f ϕ hcont s) =
      fun s : ℝ ↦ greenKernel c lam₁ lam₂ lam₃ (t₀ - s) *
        (c * iteratedDeriv 3 ϕ s + D * iteratedDeriv 2 ϕ s - c * deriv ϕ s +
          scaledReaction c hc hτ f
            (historySegment (c * τ) (mul_nonneg hc.le hτ) ϕ hϕ1.1.continuous s)) :=
    funext fun s ↦ by rw [diffOp_apply, H_op_apply]; ring
  rw [hsum_fn, hibp] at hadd; simp only [sub_self, mul_zero, zero_add] at hadd
  linarith [F_op_eq_greenConvolution hc hD hβ hτ hC2 hC3 h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ hcont hbound t₀]

private lemma integral_greenKernel_mul_sign {c lam₁ lam₂ lam₃ t₀ : ℝ} (hc : 0 < c)
    (h₁₂ : lam₁ < lam₂) (h₂₀ : lam₂ < 0) (h₀₃ : 0 < lam₃) {S : Set ℝ} (hS : S.Finite)
    {h : ℝ → ℝ} :
    ((∀ ξ ∉ S, h ξ ≤ 0) → 0 ≤ ∫ s : ℝ, greenKernel c lam₁ lam₂ lam₃ (t₀ - s) * h s) ∧
    ((∀ ξ ∉ S, 0 ≤ h ξ) → ∫ s : ℝ, greenKernel c lam₁ lam₂ lam₃ (t₀ - s) * h s ≤ 0) := by
  have hae : ∀ᵐ s ∂volume, s ∉ S := compl_mem_ae_iff.mpr (hS.measure_zero volume)
  exact ⟨fun hi ↦ integral_nonneg_of_ae (hae.mono fun s hs ↦
      mul_nonneg_of_nonpos_of_nonpos (greenKernel_neg hc h₁₂ h₂₀ h₀₃ (t₀ - s)).le (hi s hs)),
    fun hi ↦ integral_nonpos_of_ae (hae.mono fun s hs ↦
      mul_nonpos_of_nonpos_of_nonneg (greenKernel_neg hc h₁₂ h₂₀ h₀₃ (t₀ - s)).le (hi s hs))⟩

/-- Quasi upper solution inequality `F(ϕ) ≤ ϕ`: if `ϕ ∈ BC(ℝ, [0, K])` is a quasi upper solution
piecewise `C^3` off `t_1 < ... < t_m` with `ϕ''(t_i⁺) ≤ ϕ''(t_i⁻)`, then `F(ϕ)(t₀) ≤ ϕ(t₀)`. -/
theorem quasiUpperSolution_imp_F_le {c D β : ℝ} (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β) {τ : ℝ}
    (hτ : 0 ≤ τ) {K : ℝ} {f : HistorySpace τ → ℝ} (hC2 : CondC2 c hc hτ K β f)
    (hC3 : CondC3 c hc hτ K β f) {lam₁ lam₂ lam₃ : ℝ} (h₁₂ : lam₁ < lam₂) (h₂₀ : lam₂ < 0)
    (h₀₃ : 0 < lam₃) (hr₁ : charPoly c D β (lam₁ : ℂ) = 0) (hr₂ : charPoly c D β (lam₂ : ℂ) = 0)
    (hr₃ : charPoly c D β (lam₃ : ℂ) = 0) {ϕ : ℝ → ℝ} (hϕ1 : MemBCk 1 ϕ)
    (hbound : ∀ t : ℝ, 0 ≤ ϕ t ∧ ϕ t ≤ K) {m : ℕ} {t : Fin m → ℝ} (ht : StrictMono t)
    (hcd : ContDiffOn ℝ 3 ϕ {x : ℝ | x ∉ Set.range t})
    (hb2 : BddAbove (Set.range fun x : {x : ℝ // x ∉ Set.range t} ↦ ‖iteratedDeriv 2 ϕ x.1‖))
    (hb3 : BddAbove (Set.range fun x : {x : ℝ // x ∉ Set.range t} ↦ ‖iteratedDeriv 3 ϕ x.1‖))
    {ddL ddR : Fin m → ℝ}
    (hddL : ∀ i : Fin m,
      Filter.Tendsto (iteratedDeriv 2 ϕ) (nhdsWithin (t i) (Set.Iio (t i))) (nhds (ddL i)))
    (hddR : ∀ i : Fin m,
      Filter.Tendsto (iteratedDeriv 2 ϕ) (nhdsWithin (t i) (Set.Ioi (t i))) (nhds (ddR i)))
    (hdd_jump : ∀ i : Fin m, ddR i ≤ ddL i)
    (hineq : ∀ ξ : ℝ, ξ ∉ Set.range t →
      c * iteratedDeriv 3 ϕ ξ + D * iteratedDeriv 2 ϕ ξ - c * deriv ϕ ξ +
        scaledReaction c hc hτ f
          (historySegment (c * τ) (mul_nonneg hc.le hτ) ϕ hϕ1.1.continuous ξ) ≤ 0) :
    ∀ t₀ : ℝ, F_op c D β hc hD hβ hτ K f hC3 ϕ hϕ1.1.continuous hbound t₀ ≤ ϕ t₀ := fun t₀ ↦ by
  have heq := phi_sub_F_op_piecewise_eq hc hD hβ hτ hC2 hC3 h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃
    hϕ1 hbound ht hcd hb2 hb3 hddL hddR t₀
  have h1 := (integral_greenKernel_mul_sign hc h₁₂ h₂₀ h₀₃ (finite_range t) (t₀ := t₀)).1 hineq
  have h2 : ∑ i : Fin m, c * greenKernel c lam₁ lam₂ lam₃ (t₀ - t i) * (ddL i - ddR i) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hc.le (greenKernel_neg hc h₁₂ h₂₀ h₀₃ (t₀ - t i)).le)
      (sub_nonneg.mpr (hdd_jump i))
  linarith

/-- Quasi lower solution inequality `ϕ ≤ F(ϕ)`: if `ϕ ∈ BC(ℝ, [0, K])` is a quasi lower solution
piecewise `C^3` off `t_1 < ... < t_m` with `ϕ''(t_i⁻) ≤ ϕ''(t_i⁺)`, then `ϕ(t₀) ≤ F(ϕ)(t₀)`. -/
theorem quasiLowerSolution_imp_le_F {c D β : ℝ} (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β) {τ : ℝ}
    (hτ : 0 ≤ τ) {K : ℝ} {f : HistorySpace τ → ℝ} (hC2 : CondC2 c hc hτ K β f)
    (hC3 : CondC3 c hc hτ K β f) {lam₁ lam₂ lam₃ : ℝ} (h₁₂ : lam₁ < lam₂) (h₂₀ : lam₂ < 0)
    (h₀₃ : 0 < lam₃) (hr₁ : charPoly c D β (lam₁ : ℂ) = 0) (hr₂ : charPoly c D β (lam₂ : ℂ) = 0)
    (hr₃ : charPoly c D β (lam₃ : ℂ) = 0) {ϕ : ℝ → ℝ} (hϕ1 : MemBCk 1 ϕ)
    (hbound : ∀ t : ℝ, 0 ≤ ϕ t ∧ ϕ t ≤ K) {m : ℕ} {t : Fin m → ℝ} (ht : StrictMono t)
    (hcd : ContDiffOn ℝ 3 ϕ {x : ℝ | x ∉ Set.range t})
    (hb2 : BddAbove (Set.range fun x : {x : ℝ // x ∉ Set.range t} ↦ ‖iteratedDeriv 2 ϕ x.1‖))
    (hb3 : BddAbove (Set.range fun x : {x : ℝ // x ∉ Set.range t} ↦ ‖iteratedDeriv 3 ϕ x.1‖))
    {ddL ddR : Fin m → ℝ}
    (hddL : ∀ i : Fin m,
      Filter.Tendsto (iteratedDeriv 2 ϕ) (nhdsWithin (t i) (Set.Iio (t i))) (nhds (ddL i)))
    (hddR : ∀ i : Fin m,
      Filter.Tendsto (iteratedDeriv 2 ϕ) (nhdsWithin (t i) (Set.Ioi (t i))) (nhds (ddR i)))
    (hdd_jump : ∀ i : Fin m, ddL i ≤ ddR i)
    (hineq : ∀ ξ : ℝ, ξ ∉ Set.range t →
      0 ≤ c * iteratedDeriv 3 ϕ ξ + D * iteratedDeriv 2 ϕ ξ - c * deriv ϕ ξ +
        scaledReaction c hc hτ f
          (historySegment (c * τ) (mul_nonneg hc.le hτ) ϕ hϕ1.1.continuous ξ)) :
    ∀ t₀ : ℝ, ϕ t₀ ≤ F_op c D β hc hD hβ hτ K f hC3 ϕ hϕ1.1.continuous hbound t₀ := fun t₀ ↦ by
  have heq := phi_sub_F_op_piecewise_eq hc hD hβ hτ hC2 hC3 h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃
    hϕ1 hbound ht hcd hb2 hb3 hddL hddR t₀
  have h1 := (integral_greenKernel_mul_sign hc h₁₂ h₂₀ h₀₃ (finite_range t) (t₀ := t₀)).2 hineq
  have h2 : 0 ≤ ∑ i : Fin m, c * greenKernel c lam₁ lam₂ lam₃ (t₀ - t i) * (ddL i - ddR i) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos hc.le (greenKernel_neg hc h₁₂ h₂₀ h₀₃ (t₀ - t i)).le)
      (sub_nonpos.mpr (hdd_jump i))
  linarith

end PiecewiseGreenIBP


end Papers.arxiv_2510_22349

end
