module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Giesselmann, Hendrik Ranocha,
   "Convergence of hyperbolic approximations to higher-order PDEs for smooth solutions",
   arXiv:2508.04112v2, https://arxiv.org/abs/2508.04112, DOI: https://doi.org/10.5802/jcm.144.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_04112.RelativeEnergy
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Smooth-Approximable Periodic Test Fields and Extended Weak Balance Identities

This module defines smooth periodic `L^2`-approximable and uniformly bounded test fields on
`(0, T) × AddCircle L`, proves the quadratic time integration-by-parts identity
`IsSmoothApproxTestField.time_cutoff_quadratic_ibp`, and extends the weak balance identity of
`IsPeriodicWeakBalanceSolution` from smooth compactly supported test functions to
`IsSmoothApproxTestField` (for `L^2` fluxes/sources) and `IsBoundedSmoothApproxTestField` (for
general `L^1` fluxes/sources).

## Main declarations

* `Papers.«arxiv-2508.04112».IsSmoothApproxTestField`,
  `Papers.«arxiv-2508.04112».IsBoundedSmoothApproxTestField`: smooth periodic approximation
  predicates on every strict sub-horizon `(0, T₁)` (`T₁ < T`) up to `t = 0`, in `L^2` and with
  uniform bounds on `(0, T₁) × AddCircle L`, together with `_def`, `@[simp]` `_iff`, and field
  projection lemmas.
* `Papers.«arxiv-2508.04112».IsSmoothApproxTestField.time_cutoff_quadratic_ibp`: quadratic
  time integration-by-parts identity against any `IsNonnegTimeCutoff T θ`.
* `Papers.«arxiv-2508.04112».IsPeriodicWeakBalanceSolution.weak_balance_of_smoothApprox_l2`,
  `Papers.«arxiv-2508.04112».IsPeriodicWeakBalanceSolution.weak_balance_of_boundedSmoothApprox`:
  extension of the weak balance identity from `IsPeriodicSpacetimeTest` to smooth-approximable
  test fields (`L^2` fluxes/sources and general `L^1` fluxes/sources).

## Source correspondence

* Section 1, Section 2.1, Section 2.2 (Theorem 2.1), and Section 3 (Theorems 3.2, 3.3, 3.5, and
  3.7): weak balance pairing and time integration-by-parts for
  smooth-approximable test fields in the Dafermos relative-energy method.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal NNReal ContDiff

namespace Papers.arxiv_2508_04112

section SmoothApproxTestField

/-- Smooth periodic `L^2`-approximable test field `(v, v_t, v_x)` with `L^2` initial data `v₀`:
every component is square-integrable on `(0, T) × AddCircle L` (`v₀` on `AddCircle L`), and on
every strict sub-horizon `(0, T₁)` (`0 < T₁ < T`) there exists a smooth periodic sequence `ψ n`
converging to `(v, v_t, v_x)` in `L^2((0, T₁) × AddCircle L)` and `ψ n 0 → v₀` in
`L^2(AddCircle L)`. -/
def IsSmoothApproxTestField (L T : ℝ) [Fact (0 < L)]
    (v vt vx : ℝ → AddCircle L → ℝ) (v₀ : AddCircle L → ℝ) : Prop :=
  MemLp (Function.uncurry v) 2 ((volume.restrict (Ioo 0 T)).prod volume) ∧
  MemLp (Function.uncurry vt) 2 ((volume.restrict (Ioo 0 T)).prod volume) ∧
  MemLp (Function.uncurry vx) 2 ((volume.restrict (Ioo 0 T)).prod volume) ∧
  MemLp v₀ 2 volume ∧
  ∀ T₁ : ℝ, 0 < T₁ → T₁ < T → ∃ ψ : ℕ → ℝ → AddCircle L → ℝ,
    (∀ n, ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ ψ n z.1 z.2)) ∧
    Tendsto (fun n ↦ eLpNorm (fun z : ℝ × AddCircle L ↦ ψ n z.1 z.2 - v z.1 z.2) 2
      ((volume.restrict (Ioo 0 T₁)).prod volume)) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ eLpNorm
      (fun z : ℝ × AddCircle L ↦ periodicTestTimeDeriv (ψ n) z.1 z.2 - vt z.1 z.2) 2
      ((volume.restrict (Ioo 0 T₁)).prod volume)) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ eLpNorm
      (fun z : ℝ × AddCircle L ↦ periodicTestSpaceDeriv (ψ n) z.1 z.2 - vx z.1 z.2) 2
      ((volume.restrict (Ioo 0 T₁)).prod volume)) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ eLpNorm (fun x : AddCircle L ↦ ψ n 0 x - v₀ x) 2 volume) atTop (𝓝 0)

theorem isSmoothApproxTestField_def (L T : ℝ) [Fact (0 < L)]
    (v vt vx : ℝ → AddCircle L → ℝ) (v₀ : AddCircle L → ℝ) :
    IsSmoothApproxTestField L T v vt vx v₀ =
      (MemLp (Function.uncurry v) 2 ((volume.restrict (Ioo 0 T)).prod volume) ∧
      MemLp (Function.uncurry vt) 2 ((volume.restrict (Ioo 0 T)).prod volume) ∧
      MemLp (Function.uncurry vx) 2 ((volume.restrict (Ioo 0 T)).prod volume) ∧
      MemLp v₀ 2 volume ∧
      ∀ T₁ : ℝ, 0 < T₁ → T₁ < T → ∃ ψ : ℕ → ℝ → AddCircle L → ℝ,
        (∀ n, ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ ψ n z.1 z.2)) ∧
        Tendsto (fun n ↦ eLpNorm (fun z : ℝ × AddCircle L ↦ ψ n z.1 z.2 - v z.1 z.2) 2
          ((volume.restrict (Ioo 0 T₁)).prod volume)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ eLpNorm
          (fun z : ℝ × AddCircle L ↦ periodicTestTimeDeriv (ψ n) z.1 z.2 - vt z.1 z.2) 2
          ((volume.restrict (Ioo 0 T₁)).prod volume)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ eLpNorm
          (fun z : ℝ × AddCircle L ↦ periodicTestSpaceDeriv (ψ n) z.1 z.2 - vx z.1 z.2) 2
          ((volume.restrict (Ioo 0 T₁)).prod volume)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ eLpNorm (fun x : AddCircle L ↦ ψ n 0 x - v₀ x) 2 volume) atTop (𝓝 0)) := by
  rfl

@[simp]
theorem isSmoothApproxTestField_iff (L T : ℝ) [Fact (0 < L)]
    (v vt vx : ℝ → AddCircle L → ℝ) (v₀ : AddCircle L → ℝ) :
    IsSmoothApproxTestField L T v vt vx v₀ ↔
      MemLp (Function.uncurry v) 2 ((volume.restrict (Ioo 0 T)).prod volume) ∧
      MemLp (Function.uncurry vt) 2 ((volume.restrict (Ioo 0 T)).prod volume) ∧
      MemLp (Function.uncurry vx) 2 ((volume.restrict (Ioo 0 T)).prod volume) ∧
      MemLp v₀ 2 volume ∧
      ∀ T₁ : ℝ, 0 < T₁ → T₁ < T → ∃ ψ : ℕ → ℝ → AddCircle L → ℝ,
        (∀ n, ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ ψ n z.1 z.2)) ∧
        Tendsto (fun n ↦ eLpNorm (fun z : ℝ × AddCircle L ↦ ψ n z.1 z.2 - v z.1 z.2) 2
          ((volume.restrict (Ioo 0 T₁)).prod volume)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ eLpNorm
          (fun z : ℝ × AddCircle L ↦ periodicTestTimeDeriv (ψ n) z.1 z.2 - vt z.1 z.2) 2
          ((volume.restrict (Ioo 0 T₁)).prod volume)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ eLpNorm
          (fun z : ℝ × AddCircle L ↦ periodicTestSpaceDeriv (ψ n) z.1 z.2 - vx z.1 z.2) 2
          ((volume.restrict (Ioo 0 T₁)).prod volume)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ eLpNorm (fun x : AddCircle L ↦ ψ n 0 x - v₀ x) 2 volume) atTop (𝓝 0) := by
  rfl

/-- Uniformly bounded smooth-approximable periodic test field `(v, v_t, v_x)` with initial trace
`v₀`: in addition to `IsSmoothApproxTestField`, `(v, v_t, v_x)` belong to `L^∞((0, T) × Ω)` and
the smooth periodic approximants `ψ n` on `(0, T₁) × Ω` are uniformly bounded together with their
first partials. -/
def IsBoundedSmoothApproxTestField (L T : ℝ) [Fact (0 < L)]
    (v vt vx : ℝ → AddCircle L → ℝ) (v₀ : AddCircle L → ℝ) : Prop :=
  IsSmoothApproxTestField L T v vt vx v₀ ∧
  MemLp (Function.uncurry v) ⊤ ((volume.restrict (Ioo 0 T)).prod volume) ∧
  MemLp (Function.uncurry vt) ⊤ ((volume.restrict (Ioo 0 T)).prod volume) ∧
  MemLp (Function.uncurry vx) ⊤ ((volume.restrict (Ioo 0 T)).prod volume) ∧
  ∀ T₁ : ℝ, 0 < T₁ → T₁ < T → ∃ ψ : ℕ → ℝ → AddCircle L → ℝ, ∃ B ≥ 0,
    (∀ n, ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ ψ n z.1 z.2)) ∧
    Tendsto (fun n ↦ eLpNorm (fun z : ℝ × AddCircle L ↦ ψ n z.1 z.2 - v z.1 z.2) 2
      ((volume.restrict (Ioo 0 T₁)).prod volume)) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ eLpNorm
      (fun z : ℝ × AddCircle L ↦ periodicTestTimeDeriv (ψ n) z.1 z.2 - vt z.1 z.2) 2
      ((volume.restrict (Ioo 0 T₁)).prod volume)) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ eLpNorm
      (fun z : ℝ × AddCircle L ↦ periodicTestSpaceDeriv (ψ n) z.1 z.2 - vx z.1 z.2) 2
      ((volume.restrict (Ioo 0 T₁)).prod volume)) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ eLpNorm (fun x : AddCircle L ↦ ψ n 0 x - v₀ x) 2 volume) atTop (𝓝 0) ∧
    (∀ n, ∀ t ∈ Ioo 0 T₁, ∀ x : AddCircle L,
      |ψ n t x| ≤ B ∧ |periodicTestTimeDeriv (ψ n) t x| ≤ B ∧
        |periodicTestSpaceDeriv (ψ n) t x| ≤ B)

theorem isBoundedSmoothApproxTestField_def (L T : ℝ) [Fact (0 < L)]
    (v vt vx : ℝ → AddCircle L → ℝ) (v₀ : AddCircle L → ℝ) :
    IsBoundedSmoothApproxTestField L T v vt vx v₀ =
      (IsSmoothApproxTestField L T v vt vx v₀ ∧
      MemLp (Function.uncurry v) ⊤ ((volume.restrict (Ioo 0 T)).prod volume) ∧
      MemLp (Function.uncurry vt) ⊤ ((volume.restrict (Ioo 0 T)).prod volume) ∧
      MemLp (Function.uncurry vx) ⊤ ((volume.restrict (Ioo 0 T)).prod volume) ∧
      ∀ T₁ : ℝ, 0 < T₁ → T₁ < T → ∃ ψ : ℕ → ℝ → AddCircle L → ℝ, ∃ B ≥ 0,
        (∀ n, ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ ψ n z.1 z.2)) ∧
        Tendsto (fun n ↦ eLpNorm (fun z : ℝ × AddCircle L ↦ ψ n z.1 z.2 - v z.1 z.2) 2
          ((volume.restrict (Ioo 0 T₁)).prod volume)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ eLpNorm
          (fun z : ℝ × AddCircle L ↦ periodicTestTimeDeriv (ψ n) z.1 z.2 - vt z.1 z.2) 2
          ((volume.restrict (Ioo 0 T₁)).prod volume)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ eLpNorm
          (fun z : ℝ × AddCircle L ↦ periodicTestSpaceDeriv (ψ n) z.1 z.2 - vx z.1 z.2) 2
          ((volume.restrict (Ioo 0 T₁)).prod volume)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ eLpNorm (fun x : AddCircle L ↦ ψ n 0 x - v₀ x) 2 volume) atTop (𝓝 0) ∧
        (∀ n, ∀ t ∈ Ioo 0 T₁, ∀ x : AddCircle L,
          |ψ n t x| ≤ B ∧ |periodicTestTimeDeriv (ψ n) t x| ≤ B ∧
            |periodicTestSpaceDeriv (ψ n) t x| ≤ B)) := by
  rfl

@[simp]
theorem isBoundedSmoothApproxTestField_iff (L T : ℝ) [Fact (0 < L)]
    (v vt vx : ℝ → AddCircle L → ℝ) (v₀ : AddCircle L → ℝ) :
    IsBoundedSmoothApproxTestField L T v vt vx v₀ ↔
      IsSmoothApproxTestField L T v vt vx v₀ ∧
      MemLp (Function.uncurry v) ⊤ ((volume.restrict (Ioo 0 T)).prod volume) ∧
      MemLp (Function.uncurry vt) ⊤ ((volume.restrict (Ioo 0 T)).prod volume) ∧
      MemLp (Function.uncurry vx) ⊤ ((volume.restrict (Ioo 0 T)).prod volume) ∧
      ∀ T₁ : ℝ, 0 < T₁ → T₁ < T → ∃ ψ : ℕ → ℝ → AddCircle L → ℝ, ∃ B ≥ 0,
        (∀ n, ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ ψ n z.1 z.2)) ∧
        Tendsto (fun n ↦ eLpNorm (fun z : ℝ × AddCircle L ↦ ψ n z.1 z.2 - v z.1 z.2) 2
          ((volume.restrict (Ioo 0 T₁)).prod volume)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ eLpNorm
          (fun z : ℝ × AddCircle L ↦ periodicTestTimeDeriv (ψ n) z.1 z.2 - vt z.1 z.2) 2
          ((volume.restrict (Ioo 0 T₁)).prod volume)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ eLpNorm
          (fun z : ℝ × AddCircle L ↦ periodicTestSpaceDeriv (ψ n) z.1 z.2 - vx z.1 z.2) 2
          ((volume.restrict (Ioo 0 T₁)).prod volume)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ eLpNorm (fun x : AddCircle L ↦ ψ n 0 x - v₀ x) 2 volume) atTop (𝓝 0) ∧
        (∀ n, ∀ t ∈ Ioo 0 T₁, ∀ x : AddCircle L,
          |ψ n t x| ≤ B ∧ |periodicTestTimeDeriv (ψ n) t x| ≤ B ∧
            |periodicTestSpaceDeriv (ψ n) t x| ≤ B) := by
  rfl

section SmoothApproxAPI

variable {L T : ℝ} [Fact (0 < L)] {v vt vx : ℝ → AddCircle L → ℝ} {v₀ : AddCircle L → ℝ}

theorem IsSmoothApproxTestField.memLp_val (hv : IsSmoothApproxTestField L T v vt vx v₀) :
    MemLp (Function.uncurry v) 2 ((volume.restrict (Ioo 0 T)).prod volume) := hv.1

theorem IsSmoothApproxTestField.memLp_timeDeriv (hv : IsSmoothApproxTestField L T v vt vx v₀) :
    MemLp (Function.uncurry vt) 2 ((volume.restrict (Ioo 0 T)).prod volume) := hv.2.1

theorem IsSmoothApproxTestField.memLp_spaceDeriv (hv : IsSmoothApproxTestField L T v vt vx v₀) :
    MemLp (Function.uncurry vx) 2 ((volume.restrict (Ioo 0 T)).prod volume) := hv.2.2.1

theorem IsSmoothApproxTestField.memLp_init (hv : IsSmoothApproxTestField L T v vt vx v₀) :
    MemLp v₀ 2 volume := hv.2.2.2.1

theorem IsBoundedSmoothApproxTestField.toIsSmoothApproxTestField
    (hv : IsBoundedSmoothApproxTestField L T v vt vx v₀) :
    IsSmoothApproxTestField L T v vt vx v₀ := hv.1

theorem IsBoundedSmoothApproxTestField.memLp_top_val
    (hv : IsBoundedSmoothApproxTestField L T v vt vx v₀) :
    MemLp (Function.uncurry v) ⊤ ((volume.restrict (Ioo 0 T)).prod volume) := hv.2.1

theorem IsBoundedSmoothApproxTestField.memLp_top_timeDeriv
    (hv : IsBoundedSmoothApproxTestField L T v vt vx v₀) :
    MemLp (Function.uncurry vt) ⊤ ((volume.restrict (Ioo 0 T)).prod volume) := hv.2.2.1

theorem IsBoundedSmoothApproxTestField.memLp_top_spaceDeriv
    (hv : IsBoundedSmoothApproxTestField L T v vt vx v₀) :
    MemLp (Function.uncurry vx) ⊤ ((volume.restrict (Ioo 0 T)).prod volume) := hv.2.2.2.1

end SmoothApproxAPI

lemma continuous_uncurry_lift {L : ℝ} {g : ℝ → AddCircle L → ℝ}
    (hg : Continuous (fun z : ℝ × ℝ ↦ g z.1 z.2)) :
    Continuous (fun z : ℝ × AddCircle L ↦ g z.1 z.2) := by
  let p : ℝ × ℝ → ℝ × AddCircle L := Prod.map id ((↑) : ℝ → AddCircle L)
  have hp_open : IsOpenMap p := IsOpenMap.id.prodMap QuotientAddGroup.isOpenMap_coe
  have hp_cont : Continuous p := continuous_id.prodMap (AddCircle.continuous_mk' L)
  have hp_surj : Function.Surjective p :=
    Function.Surjective.prodMap Function.surjective_id QuotientAddGroup.mk_surjective
  exact (hp_open.isQuotientMap hp_cont hp_surj).continuous_iff.mpr hg

private lemma timeDeriv_coe_eq_fderiv {L : ℝ} {g : ℝ → AddCircle L → ℝ} {t x : ℝ}
    (hg : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ g z.1 z.2) (t, x)) :
    periodicTestTimeDeriv g t (x : AddCircle L) =
      fderiv ℝ (fun z : ℝ × ℝ ↦ g z.1 z.2) (t, x) (1, 0) := by
  rw [periodicTestTimeDeriv_def]
  exact (hg.hasFDerivAt.comp_hasDerivAt t
    (HasDerivAt.prodMk (hasDerivAt_id' t) (hasDerivAt_const t x))).deriv

private lemma spaceDeriv_coe_eq_fderiv {L : ℝ} {g : ℝ → AddCircle L → ℝ} {t x : ℝ}
    (hg : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ g z.1 z.2) (t, x)) :
    periodicTestSpaceDeriv g t (x : AddCircle L) =
      fderiv ℝ (fun z : ℝ × ℝ ↦ g z.1 z.2) (t, x) (0, 1) := by
  rw [periodicTestSpaceDeriv_coe]
  exact (hg.hasFDerivAt.comp_hasDerivAt x
    (HasDerivAt.prodMk (hasDerivAt_const x t) (hasDerivAt_id x))).deriv

lemma continuous_timeDeriv_of_contDiff {L : ℝ} {g : ℝ → AddCircle L → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ g z.1 z.2)) :
    Continuous (fun z : ℝ × AddCircle L ↦ periodicTestTimeDeriv g z.1 z.2) := by
  have hg1 : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ g z.1 z.2) :=
    hg.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))
  refine continuous_uncurry_lift ?_
  have hfun : (fun z : ℝ × ℝ ↦ periodicTestTimeDeriv g z.1 (z.2 : AddCircle L)) =
      fun z : ℝ × ℝ ↦ fderiv ℝ (fun w : ℝ × ℝ ↦ g w.1 w.2) z (1, 0) :=
    funext fun z ↦ timeDeriv_coe_eq_fderiv (hg1.differentiable one_ne_zero z)
  rw [hfun]
  exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp
    (hg1.continuous_fderiv one_ne_zero)

lemma continuous_spaceDeriv_of_contDiff {L : ℝ} {g : ℝ → AddCircle L → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ g z.1 z.2)) :
    Continuous (fun z : ℝ × AddCircle L ↦ periodicTestSpaceDeriv g z.1 z.2) := by
  have hg1 : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ g z.1 z.2) :=
    hg.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))
  refine continuous_uncurry_lift ?_
  have hfun : (fun z : ℝ × ℝ ↦ periodicTestSpaceDeriv g z.1 (z.2 : AddCircle L)) =
      fun z : ℝ × ℝ ↦ fderiv ℝ (fun w : ℝ × ℝ ↦ g w.1 w.2) z (0, 1) :=
    funext fun z ↦ spaceDeriv_coe_eq_fderiv (hg1.differentiable one_ne_zero z)
  rw [hfun]
  exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp
    (hg1.continuous_fderiv one_ne_zero)

lemma integrable_prod_bdd_mul_continuous {L T₁ : ℝ} [Fact (0 < L)]
    {f g : ℝ × AddCircle L → ℝ} (hf : Integrable f ((volume.restrict (Ioo 0 T₁)).prod volume))
    (hg : Continuous g) :
    Integrable (fun z ↦ g z * f z) ((volume.restrict (Ioo 0 T₁)).prod volume) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_univ (X := AddCircle L)))
    |>.exists_bound_of_continuousOn (s := Set.Icc 0 T₁ ×ˢ Set.univ) hg.continuousOn
  refine hf.bdd_mul (c := M) hg.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (self_mem_ae_restrict measurableSet_Ioo)] with z hz
  exact hM z ⟨Ioo_subset_Icc_self hz, mem_univ z.2⟩

lemma memLp_prod_of_continuous {L T₁ : ℝ} [Fact (0 < L)]
    {g : ℝ × AddCircle L → ℝ} (hg : Continuous g) :
    MemLp g 2 ((volume.restrict (Ioo 0 T₁)).prod volume) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_univ (X := AddCircle L)))
    |>.exists_bound_of_continuousOn (s := Set.Icc 0 T₁ ×ˢ Set.univ) hg.continuousOn
  refine MemLp.of_bound hg.aestronglyMeasurable (max M 0) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (self_mem_ae_restrict measurableSet_Ioo)] with z hz
  exact (hM z ⟨Ioo_subset_Icc_self hz, mem_univ z.2⟩).trans (le_max_left M 0)

lemma memLp_init_of_continuous {L : ℝ} [Fact (0 < L)]
    {g : AddCircle L → ℝ} (hg : Continuous g) : MemLp g 2 volume :=
  (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr
    ((hg.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

private lemma eLpNorm_one_mul_le_two_mul_two {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun x ↦ f x * g x) 1 μ ≤ eLpNorm f 2 μ * eLpNorm g 2 μ := by
  have hbil := eLpNorm_le_eLpNorm_mul_eLpNorm (p := 2) (q := 2) (r := 1) (μ := μ)
    (· * ·) 1 continuous_mul hf hg (.of_forall fun x ↦ by simp)
  simpa using hbil

lemma tendsto_integral_mul_of_tendsto_eLpNorm_two {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {u : ℕ → α → ℝ} {v w : α → ℝ}
    (hu : ∀ n, MemLp (u n) 2 μ) (hv : MemLp v 2 μ) (hw : MemLp w 2 μ)
    (hlim : Tendsto (fun n ↦ eLpNorm (fun x ↦ u n x - v x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, u n x * w x ∂μ) atTop (𝓝 (∫ x, v x * w x ∂μ)) := by
  have heq : (fun n ↦ ‖(∫ x, u n x * w x ∂μ) - (∫ x, v x * w x ∂μ)‖) =
      fun n ↦ |∫ x, (u n x - v x) * w x ∂μ| := by
    ext n
    have hi_u : Integrable (fun x ↦ u n x * w x) μ := (hu n).integrable_mul hw
    have hi_v : Integrable (fun x ↦ v x * w x) μ := hv.integrable_mul hw
    rw [← integral_sub hi_u hi_v, Real.norm_eq_abs]
    congr 1; exact integral_congr_ae (.of_forall fun x ↦ by ring)
  rw [tendsto_iff_norm_sub_tendsto_zero, heq]
  have hle : ∀ n, |∫ x, (u n x - v x) * w x ∂μ| ≤
      (eLpNorm (fun x ↦ u n x - v x) 2 μ * eLpNorm w 2 μ).toReal := fun n ↦ by
    have h1 := norm_integral_le_integral_norm (μ := μ) (fun x ↦ (u n x - v x) * w x)
    rw [Real.norm_eq_abs] at h1
    have hholder := eLpNorm_one_mul_le_two_mul_two
      ((hu n).aestronglyMeasurable.sub hv.aestronglyMeasurable) hw.aestronglyMeasurable
    have hint1 : Integrable (fun x ↦ (u n x - v x) * w x) μ := ((hu n).sub hv).integrable_mul hw
    have hnorm1 : ∫ x, ‖(u n x - v x) * w x‖ ∂μ =
        (eLpNorm (fun x ↦ (u n x - v x) * w x) 1 μ).toReal := by
      rw [eLpNorm_one_eq_lintegral_eNorm hint1.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hint1,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact h1.trans <| hnorm1.le.trans <| ENNReal.toReal_mono
      (ENNReal.mul_ne_top ((hu n).sub hv).eLpNorm_ne_top hw.eLpNorm_ne_top) hholder
  have hlim_rhs : Tendsto (fun n ↦ (eLpNorm (fun x ↦ u n x - v x) 2 μ * eLpNorm w 2 μ).toReal)
      atTop (𝓝 0) := by
    have hmul : Tendsto (fun n ↦ eLpNorm (fun x ↦ u n x - v x) 2 μ * eLpNorm w 2 μ)
        atTop (𝓝 (0 * eLpNorm w 2 μ)) := ENNReal.Tendsto.mul_const hlim (Or.inr hw.eLpNorm_ne_top)
    rw [zero_mul] at hmul
    exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hmul |>.trans_eq
      (by simp)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
    (fun _ ↦ abs_nonneg _) hle

lemma tendsto_integral_sq_of_tendsto_eLpNorm_two {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {u : ℕ → α → ℝ} {v : α → ℝ}
    (hu : ∀ n, MemLp (u n) 2 μ) (hv : MemLp v 2 μ)
    (hlim : Tendsto (fun n ↦ eLpNorm (fun x ↦ u n x - v x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, (u n x) ^ 2 ∂μ) atTop (𝓝 (∫ x, (v x) ^ 2 ∂μ)) := by
  have hbound : ∃ C : ℝ, ∀ n, (eLpNorm (fun x ↦ u n x + v x) 2 μ).toReal ≤ C := by
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).2 1 one_pos)
    let B₀ : ℝ := (Finset.range (N₀ + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩
      fun n ↦ (eLpNorm (fun x ↦ u n x - v x) 2 μ).toReal
    refine ⟨max B₀ 1 + 2 * (eLpNorm v 2 μ).toReal, fun n ↦ ?_⟩
    have hsub_le : (eLpNorm (fun x ↦ u n x - v x) 2 μ).toReal ≤ max B₀ 1 := by
      rcases lt_or_ge n (N₀ + 1) with hn | hn
      · exact (Finset.le_sup' (f := fun k ↦ (eLpNorm (fun x ↦ u k x - v x) 2 μ).toReal)
          (Finset.mem_range.2 hn)).trans (le_max_left _ _)
      · exact (ENNReal.toReal_mono ENNReal.one_ne_top (hN₀ n (by omega)).le).trans_eq (by simp)
          |>.trans (le_max_right _ _)
    have htri : eLpNorm (fun x ↦ u n x + v x) 2 μ ≤
        eLpNorm (fun x ↦ u n x - v x) 2 μ + eLpNorm (fun x ↦ 2 * v x) 2 μ := by
      rw [show (fun x ↦ u n x + v x) = fun x ↦ (u n x - v x) + 2 * v x by ext x; ring]
      exact eLpNorm_add_le one_le_two
    have h2v : eLpNorm (fun x ↦ 2 * v x) 2 μ = 2 * eLpNorm v 2 μ := by
      change eLpNorm ((2 : ℝ) • v) 2 μ = 2 * eLpNorm v 2 μ
      rw [eLpNorm_const_smul (2 : ℝ) v, Real.eNorm_eq_ofReal_abs]; norm_num
    have htriR := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨((hu n).sub hv).eLpNorm_ne_top, (hv.const_smul (2 : ℝ)).eLpNorm_ne_top⟩) htri
    rw [ENNReal.toReal_add ((hu n).sub hv).eLpNorm_ne_top
      (hv.const_smul (2 : ℝ)).eLpNorm_ne_top] at htriR
    change (eLpNorm (fun x ↦ u n x + v x) 2 μ).toReal ≤
        (eLpNorm (fun x ↦ u n x - v x) 2 μ).toReal + (eLpNorm (fun x ↦ 2 * v x) 2 μ).toReal at htriR
    rw [h2v, ENNReal.toReal_mul] at htriR
    simp only [ENNReal.toReal_ofNat] at htriR; linarith
  obtain ⟨C, hC⟩ := hbound
  have heq : (fun n ↦ ‖(∫ x, (u n x) ^ 2 ∂μ) - (∫ x, (v x) ^ 2 ∂μ)‖) =
      fun n ↦ |∫ x, (u n x - v x) * (u n x + v x) ∂μ| := by
    ext n; rw [← integral_sub (hu n).integrable_sq hv.integrable_sq, Real.norm_eq_abs]
    congr 1; exact integral_congr_ae (.of_forall fun x ↦ by ring)
  rw [tendsto_iff_norm_sub_tendsto_zero, heq]
  have hle : ∀ n, |∫ x, (u n x - v x) * (u n x + v x) ∂μ| ≤
      (eLpNorm (fun x ↦ u n x - v x) 2 μ).toReal * C := fun n ↦ by
    have h1 := norm_integral_le_integral_norm (μ := μ) (fun x ↦ (u n x - v x) * (u n x + v x))
    rw [Real.norm_eq_abs] at h1
    have hholder := eLpNorm_one_mul_le_two_mul_two
      ((hu n).aestronglyMeasurable.sub hv.aestronglyMeasurable)
      ((hu n).aestronglyMeasurable.add hv.aestronglyMeasurable)
    have hint1 : Integrable (fun x ↦ (u n x - v x) * (u n x + v x)) μ :=
      ((hu n).sub hv).integrable_mul ((hu n).add hv)
    have hnorm1 : ∫ x, ‖(u n x - v x) * (u n x + v x)‖ ∂μ =
        (eLpNorm (fun x ↦ (u n x - v x) * (u n x + v x)) 1 μ).toReal := by
      rw [eLpNorm_one_eq_lintegral_eNorm hint1.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hint1,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    refine h1.trans <| hnorm1.le.trans <| (ENNReal.toReal_mono
      (ENNReal.mul_ne_top ((hu n).sub hv).eLpNorm_ne_top ((hu n).add hv).eLpNorm_ne_top)
      hholder).trans ?_
    rw [ENNReal.toReal_mul]; exact mul_le_mul_of_nonneg_left (hC n) ENNReal.toReal_nonneg
  have hlim_rhs : Tendsto (fun n ↦ (eLpNorm (fun x ↦ u n x - v x) 2 μ).toReal * C) atTop (𝓝 0) := by
    have h0 := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim
    simpa using h0.mul_const C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
    (fun _ ↦ abs_nonneg _) hle

lemma tendsto_integral_mul_of_tendsto_prod_two {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {u : ℕ → α → ℝ} {v : α → ℝ} {w : ℕ → α → ℝ} {z : α → ℝ}
    (hu : ∀ n, MemLp (u n) 2 μ) (hv : MemLp v 2 μ)
    (hw : ∀ n, MemLp (w n) 2 μ) (hz : MemLp z 2 μ)
    (hlim_u : Tendsto (fun n ↦ eLpNorm (fun x ↦ u n x - v x) 2 μ) atTop (𝓝 0))
    (hlim_w : Tendsto (fun n ↦ eLpNorm (fun x ↦ w n x - z x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, u n x * w n x ∂μ) atTop (𝓝 (∫ x, v x * z x ∂μ)) := by
  have h1 := tendsto_integral_sq_of_tendsto_eLpNorm_two
    (fun n ↦ (hu n).add (hw n)) (hv.add hz) (by
      have hsub_le : ∀ n, eLpNorm (fun x ↦ (u n x + w n x) - (v x + z x)) 2 μ ≤
          eLpNorm (fun x ↦ u n x - v x) 2 μ + eLpNorm (fun x ↦ w n x - z x) 2 μ := fun n ↦ by
        rw [show (fun x ↦ (u n x + w n x) - (v x + z x)) =
          fun x ↦ (u n x - v x) + (w n x - z x) by ext x; ring]
        exact eLpNorm_add_le one_le_two
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hlim_u.add hlim_w) (fun _ ↦ bot_le) hsub_le)
  have h2 := tendsto_integral_sq_of_tendsto_eLpNorm_two hu hv hlim_u
  have h3 := tendsto_integral_sq_of_tendsto_eLpNorm_two hw hz hlim_w
  have hpol_n : ∀ n, ∫ x, u n x * w n x ∂μ =
      (1 / 2 : ℝ) * ((∫ x, (u n x + w n x) ^ 2 ∂μ) - (∫ x, (u n x) ^ 2 ∂μ) -
        (∫ x, (w n x) ^ 2 ∂μ)) := fun n ↦ by
    have hi_add : Integrable (fun x ↦ (u n x + w n x) ^ 2) μ := ((hu n).add (hw n)).integrable_sq
    have hi_u : Integrable (fun x ↦ (u n x) ^ 2) μ := (hu n).integrable_sq
    have hi_w : Integrable (fun x ↦ (w n x) ^ 2) μ := (hw n).integrable_sq
    have hdiff1 : ∫ x, ((u n x + w n x) ^ 2 - (u n x) ^ 2) ∂μ =
        (∫ x, (u n x + w n x) ^ 2 ∂μ) - (∫ x, (u n x) ^ 2 ∂μ) := integral_sub hi_add hi_u
    have hdiff2 : ∫ x, (((u n x + w n x) ^ 2 - (u n x) ^ 2) - (w n x) ^ 2) ∂μ =
        (∫ x, ((u n x + w n x) ^ 2 - (u n x) ^ 2) ∂μ) - (∫ x, (w n x) ^ 2 ∂μ) :=
      integral_sub (hi_add.sub hi_u) hi_w
    rw [← hdiff1, ← hdiff2, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x ↦ by ring)
  have hpol_lim : ∫ x, v x * z x ∂μ =
      (1 / 2 : ℝ) * ((∫ x, (v x + z x) ^ 2 ∂μ) - (∫ x, (v x) ^ 2 ∂μ) -
        (∫ x, (z x) ^ 2 ∂μ)) := by
    have hi_add : Integrable (fun x ↦ (v x + z x) ^ 2) μ := (hv.add hz).integrable_sq
    have hi_v : Integrable (fun x ↦ (v x) ^ 2) μ := hv.integrable_sq
    have hi_z : Integrable (fun x ↦ (z x) ^ 2) μ := hz.integrable_sq
    have hdiff1 : ∫ x, ((v x + z x) ^ 2 - (v x) ^ 2) ∂μ =
        (∫ x, (v x + z x) ^ 2 ∂μ) - (∫ x, (v x) ^ 2 ∂μ) := integral_sub hi_add hi_v
    have hdiff2 : ∫ x, (((v x + z x) ^ 2 - (v x) ^ 2) - (z x) ^ 2) ∂μ =
        (∫ x, ((v x + z x) ^ 2 - (v x) ^ 2) ∂μ) - (∫ x, (z x) ^ 2 ∂μ) :=
      integral_sub (hi_add.sub hi_v) hi_z
    rw [← hdiff1, ← hdiff2, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x ↦ by ring)
  simp_rw [hpol_n, hpol_lim]; exact tendsto_const_nhds.mul ((h1.sub h2).sub h3)

private lemma tendsto_integral_bounded_sub_zero_of_tendsto_eLpNorm_two {α : Type*}
    [MeasurableSpace α] {μ : Measure α}
    {g : ℕ → α → ℝ} {f : α → ℝ} {B : ℝ}
    (hf : Integrable f μ) (hg_meas : ∀ n, AEStronglyMeasurable (g n) μ)
    (hg_bdd : ∀ n, ∀ᵐ x ∂μ, |g n x| ≤ B)
    (hg_lim : Tendsto (fun n ↦ eLpNorm (g n) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, g n x * f x ∂μ) atTop (𝓝 0) := by
  have htend : Tendsto (fun n ↦ ∫ x, g n x * f x ∂μ) atTop (𝓝 (∫ x, (0 : ℝ) * f x ∂μ)) := by
    refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    have hcomp : Tendsto (fun k ↦ eLpNorm (g (ns k) - 0) 2 μ) atTop (𝓝 0) :=
      (hg_lim.comp hns).congr fun k ↦ by simp
    have hm : TendstoInMeasure μ (fun k ↦ g (ns k)) atTop 0 :=
      tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hcomp
    obtain ⟨ms, _, hms_ae⟩ := hm.exists_seq_tendsto_ae
    refine ⟨ms, tendsto_integral_of_dominated_convergence (fun x ↦ max B 0 * ‖f x‖)
      (fun k ↦ (hg_meas _).mul hf.aestronglyMeasurable) (hf.norm.const_mul (max B 0))
      (fun k ↦ ?_) ?_⟩
    · filter_upwards [hg_bdd (ns (ms k))] with x hx
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hx.trans (le_max_left B 0)) (norm_nonneg _)
    · filter_upwards [hms_ae] with x hx using hx.mul_const (f x)
  simpa using htend

private lemma prod_restrict_Ioo_subset {L T₁ T : ℝ} [Fact (0 < L)] (hT₁T : T₁ ≤ T) :
    ((volume.restrict (Ioo 0 T₁)).prod (volume : Measure (AddCircle L))) ≤
      ((volume.restrict (Ioo 0 T)).prod volume) :=
  Measure.prod_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hT₁T) le_rfl) le_rfl

private lemma integral_prod_eq_of_support_Ioo {L T₁ T : ℝ} [Fact (0 < L)] (hT₁T : T₁ ≤ T)
    {g : ℝ × AddCircle L → ℝ} (hg_zero : ∀ t ≥ T₁, ∀ x : AddCircle L, g (t, x) = 0) :
    ∫ z, g z ∂((volume.restrict (Ioo 0 T)).prod volume) =
      ∫ z, g z ∂((volume.restrict (Ioo 0 T₁)).prod volume) := by
  have hsdiff : ∀ z ∈ (Ioo 0 T ×ˢ (univ : Set (AddCircle L))) \ (Ioo 0 T₁ ×ˢ univ), g z = 0 := by
    rintro z ⟨⟨⟨hz1, _⟩, _⟩, hz2⟩
    exact hg_zero z.1 (by by_contra! hlt; exact hz2 ⟨⟨hz1, hlt⟩, mem_univ _⟩) z.2
  rw [Measure.restrict_prod_eq_prod_univ, Measure.restrict_prod_eq_prod_univ]
  exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (measurableSet_Ioo.prod MeasurableSet.univ)
    (Set.prod_mono (Ioo_subset_Ioo_right hT₁T) Subset.rfl) hsdiff

lemma setIntegral_Ioo_eq_of_zero_ge {T₁ T : ℝ} (hT₁T : T₁ ≤ T) {f : ℝ → ℝ}
    (hf_zero : ∀ t ≥ T₁, f t = 0) : ∫ t in Ioo 0 T, f t = ∫ t in Ioo 0 T₁, f t :=
  setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo (Ioo_subset_Ioo_right hT₁T)
    fun t ht ↦ hf_zero t (by by_contra! hlt; exact ht.2 ⟨ht.1.1, hlt⟩)

lemma exists_cutoff_sub_horizon {T : ℝ} (hT : 0 < T) {θ : ℝ → ℝ}
    (hθ : IsNonnegTimeCutoff T θ) : ∃ T₁ : ℝ, 0 < T₁ ∧ T₁ < T ∧ ∀ t ≥ T₁, θ t = 0 := by
  obtain ⟨T₀, hT₀, hzero⟩ := hθ.exists_eq_zero
  exact ⟨max T₀ (T / 2), lt_max_of_lt_right (half_pos hT), max_lt hT₀ (half_lt_self hT),
    fun t ht ↦ hzero t ((le_max_left _ _).trans ht)⟩

lemma cutoff_deriv_eq_zero_of_ge {T T₁ : ℝ} {θ : ℝ → ℝ}
    (hθ : IsNonnegTimeCutoff T θ) (hθ_zero : ∀ t ≥ T₁, θ t = 0) {t : ℝ} (ht : T₁ ≤ t) :
    deriv θ t = 0 := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · have hd0 : HasDerivWithinAt θ 0 (Set.Ioi T₁) T₁ :=
      (hasDerivWithinAt_const T₁ (Set.Ioi T₁) (0 : ℝ)).congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun s hs ↦ hθ_zero s (le_of_lt hs)) (hθ_zero T₁ le_rfl)
    have h1 : HasDerivWithinAt θ (deriv θ T₁) (Set.Ioi T₁) T₁ :=
      (hθ.contDiff.differentiable (by simp) T₁).hasDerivAt.hasDerivWithinAt
    rw [← h1.derivWithin (uniqueDiffWithinAt_Ioi T₁), hd0.derivWithin (uniqueDiffWithinAt_Ioi T₁)]
  · have hev : θ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := Filter.eventuallyEq_of_mem (Ioi_mem_nhds hlt)
      fun s hs ↦ hθ_zero s (le_of_lt hs)
    exact (Filter.EventuallyEq.deriv_eq hev).trans (by simp)

lemma integrable_prod_cutoff_mul {L T₁ T : ℝ} [Fact (0 < L)] (hT₁T : T₁ ≤ T)
    {a : ℝ → ℝ} (ha : Continuous a) {f : ℝ × AddCircle L → ℝ}
    (hf : Integrable f ((volume.restrict (Ioo 0 T)).prod volume)) :
    Integrable (fun z : ℝ × AddCircle L ↦ a z.1 * f z)
      ((volume.restrict (Ioo 0 T₁)).prod volume) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc 0 T₁) ha.continuousOn
  refine (hf.mono_measure (prod_restrict_Ioo_subset hT₁T)).bdd_mul (c := M)
    (ha.comp continuous_fst).aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (self_mem_ae_restrict measurableSet_Ioo)] with z hz
  exact hM z.1 (Ioo_subset_Icc_self hz)

lemma memLp_prod_cutoff_mul {L T₁ T : ℝ} [Fact (0 < L)] (hT₁T : T₁ ≤ T)
    {a : ℝ → ℝ} (ha : Continuous a) {f : ℝ × AddCircle L → ℝ}
    (hf : MemLp f 2 ((volume.restrict (Ioo 0 T)).prod volume)) :
    MemLp (fun z : ℝ × AddCircle L ↦ a z.1 * f z) 2
      ((volume.restrict (Ioo 0 T₁)).prod volume) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc 0 T₁) ha.continuousOn
  have ha_top : MemLp (fun z : ℝ × AddCircle L ↦ a z.1) ⊤
      ((volume.restrict (Ioo 0 T₁)).prod volume) := by
    refine MemLp.of_bound (ha.comp continuous_fst).aestronglyMeasurable (max M 0) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (self_mem_ae_restrict measurableSet_Ioo)] with z hz
    exact (hM z.1 (Ioo_subset_Icc_self hz)).trans (le_max_left M 0)
  have : ENNReal.HolderTriple (⊤ : ℝ≥0∞) 2 2 := ⟨by simp⟩
  exact ha_top.mul (hf.mono_measure (prod_restrict_Ioo_subset hT₁T))

private lemma scale_eLpNorm_cutoff_sub_tendsto_zero {L T₁ : ℝ} [Fact (0 < L)]
    {a : ℝ → ℝ} (ha : Continuous a) {u : ℕ → ℝ × AddCircle L → ℝ} {v : ℝ × AddCircle L → ℝ}
    (hu : ∀ n, AEStronglyMeasurable (u n) ((volume.restrict (Ioo 0 T₁)).prod volume))
    (hv : AEStronglyMeasurable v ((volume.restrict (Ioo 0 T₁)).prod volume))
    (hlim : Tendsto (fun n ↦ eLpNorm (fun z ↦ u n z - v z) 2
      ((volume.restrict (Ioo 0 T₁)).prod volume)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (fun z : ℝ × AddCircle L ↦ a z.1 * u n z - a z.1 * v z) 2
      ((volume.restrict (Ioo 0 T₁)).prod volume)) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc 0 T₁) ha.continuousOn
  let M' : ℝ≥0 := ⟨max M 0, le_max_right M 0⟩
  have hle : ∀ n, eLpNorm (fun z : ℝ × AddCircle L ↦ a z.1 * u n z - a z.1 * v z) 2
      ((volume.restrict (Ioo 0 T₁)).prod volume) ≤
      (M' : ℝ≥0∞) * eLpNorm (fun z ↦ u n z - v z) 2
        ((volume.restrict (Ioo 0 T₁)).prod volume) := by
    intro n
    have hae : ∀ᵐ z ∂((volume.restrict (Ioo 0 T₁)).prod (volume : Measure (AddCircle L))),
        ‖a z.1 * u n z - a z.1 * v z‖₊ ≤ M' * ‖u n z - v z‖₊ := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (self_mem_ae_restrict measurableSet_Ioo)] with z hz
      rw [show a z.1 * u n z - a z.1 * v z = a z.1 * (u n z - v z) by ring,
        ← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnNorm, coe_nnNorm, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right
        ((hM z.1 (Ioo_subset_Icc_self hz)).trans (le_max_left M 0)) (abs_nonneg _)
    have ha_meas : AEStronglyMeasurable (fun z : ℝ × AddCircle L ↦ a z.1)
        ((volume.restrict (Ioo 0 T₁)).prod volume) :=
      (ha.comp continuous_fst).aestronglyMeasurable
    have hsm := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (c := M')
      (f := fun z : ℝ × AddCircle L ↦ a z.1 * u n z - a z.1 * v z) (g := fun z ↦ u n z - v z)
      ((ha_meas.mul (hu n)).sub (ha_meas.mul hv)) hae 2
    simpa [ENNReal.smul_def] using hsm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ENNReal.Tendsto.const_mul hlim (Or.inr ENNReal.coe_ne_top))
    (fun _ ↦ bot_le) hle

private lemma eLpNorm_cutoff_time_deriv_sub_tendsto_zero {L T T₁ : ℝ} [Fact (0 < L)]
    {θ : ℝ → ℝ} (hθ : IsNonnegTimeCutoff T θ) {ψ : ℕ → ℝ → AddCircle L → ℝ}
    {v vt : ℝ → AddCircle L → ℝ}
    (hψ : ∀ n, AEStronglyMeasurable (Function.uncurry (ψ n))
      ((volume.restrict (Ioo 0 T₁)).prod volume))
    (hψt : ∀ n, AEStronglyMeasurable (fun z : ℝ × AddCircle L ↦ periodicTestTimeDeriv (ψ n) z.1 z.2)
      ((volume.restrict (Ioo 0 T₁)).prod volume))
    (hv : AEStronglyMeasurable (Function.uncurry v) ((volume.restrict (Ioo 0 T₁)).prod volume))
    (hvt : AEStronglyMeasurable (Function.uncurry vt) ((volume.restrict (Ioo 0 T₁)).prod volume))
    (hlim_v : Tendsto (fun n ↦ eLpNorm (fun z : ℝ × AddCircle L ↦ ψ n z.1 z.2 - v z.1 z.2) 2
      ((volume.restrict (Ioo 0 T₁)).prod volume)) atTop (𝓝 0))
    (hlim_vt : Tendsto (fun n ↦ eLpNorm
      (fun z : ℝ × AddCircle L ↦ periodicTestTimeDeriv (ψ n) z.1 z.2 - vt z.1 z.2) 2
      ((volume.restrict (Ioo 0 T₁)).prod volume)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (fun z : ℝ × AddCircle L ↦
      (deriv θ z.1 * ψ n z.1 z.2 + θ z.1 * periodicTestTimeDeriv (ψ n) z.1 z.2) -
        (deriv θ z.1 * v z.1 z.2 + θ z.1 * vt z.1 z.2)) 2
      ((volume.restrict (Ioo 0 T₁)).prod volume)) atTop (𝓝 0) := by
  have h1 := scale_eLpNorm_cutoff_sub_tendsto_zero (hθ.contDiff.continuous_deriv (by simp))
    hψ hv hlim_v
  have h2 := scale_eLpNorm_cutoff_sub_tendsto_zero hθ.contDiff.continuous hψt hvt hlim_vt
  have hle : ∀ n, eLpNorm (fun z : ℝ × AddCircle L ↦
      (deriv θ z.1 * ψ n z.1 z.2 + θ z.1 * periodicTestTimeDeriv (ψ n) z.1 z.2) -
        (deriv θ z.1 * v z.1 z.2 + θ z.1 * vt z.1 z.2)) 2
      ((volume.restrict (Ioo 0 T₁)).prod volume) ≤
      eLpNorm (fun z : ℝ × AddCircle L ↦
        deriv θ z.1 * ψ n z.1 z.2 - deriv θ z.1 * v z.1 z.2) 2
        ((volume.restrict (Ioo 0 T₁)).prod volume) +
      eLpNorm (fun z : ℝ × AddCircle L ↦
        θ z.1 * periodicTestTimeDeriv (ψ n) z.1 z.2 - θ z.1 * vt z.1 z.2) 2
        ((volume.restrict (Ioo 0 T₁)).prod volume) := fun n ↦ by
    rw [show (fun z : ℝ × AddCircle L ↦
        (deriv θ z.1 * ψ n z.1 z.2 + θ z.1 * periodicTestTimeDeriv (ψ n) z.1 z.2) -
          (deriv θ z.1 * v z.1 z.2 + θ z.1 * vt z.1 z.2)) =
        fun z ↦ (deriv θ z.1 * ψ n z.1 z.2 - deriv θ z.1 * v z.1 z.2) +
          (θ z.1 * periodicTestTimeDeriv (ψ n) z.1 z.2 - θ z.1 * vt z.1 z.2) by ext z; ring]
    exact eLpNorm_add_le one_le_two
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa [Function.uncurry] using h1.add h2) (fun _ ↦ bot_le) hle

private lemma tendsto_init_cutoff_mul {L : ℝ} [Fact (0 < L)] (c : ℝ)
    {ψ : ℕ → ℝ → AddCircle L → ℝ} {v₀ qInit : AddCircle L → ℝ}
    (hψ0 : ∀ n, MemLp (ψ n 0) 2 volume) (hv₀ : MemLp v₀ 2 volume) (hqInit : MemLp qInit 2 volume)
    (hlim_0 : Tendsto (fun n ↦ eLpNorm (fun x : AddCircle L ↦ ψ n 0 x - v₀ x) 2 volume)
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x : AddCircle L, (c * ψ n 0 x) * qInit x) atTop
      (𝓝 (∫ x : AddCircle L, (c * v₀ x) * qInit x)) := by
  refine tendsto_integral_mul_of_tendsto_eLpNorm_two
    (fun n ↦ (hψ0 n).const_smul c) (hv₀.const_smul c) hqInit
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by
        have hmul := ENNReal.Tendsto.const_mul hlim_0 (a := (‖c‖₊ : ℝ≥0∞))
          (Or.inr ENNReal.coe_ne_top)
        simpa using hmul)
      (fun _ ↦ bot_le) fun n ↦ ?_)
  have hsm := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (c := ‖c‖₊)
    (μ := (volume : Measure (AddCircle L)))
    (f := fun x : AddCircle L ↦ c * ψ n 0 x - c * v₀ x) (g := fun x ↦ ψ n 0 x - v₀ x)
    (((hψ0 n).aestronglyMeasurable.const_mul _).sub (hv₀.aestronglyMeasurable.const_mul _))
    (.of_forall fun x ↦ ?_) 2
  · simpa [ENNReal.smul_def] using hsm
  · rw [show c * ψ n 0 x - c * v₀ x = c * (ψ n 0 x - v₀ x) by ring,
      ← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnNorm, coe_nnNorm, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_mul]
    exact le_rfl

private lemma weak_balance_mul_cutoff_eq {L T T₁ : ℝ} [Fact (0 < L)] {N : ℕ}
    (hT₁T : T₁ < T)
    {F S : Fin N → (Fin N → ℝ) → ℝ} {qInit : Fin N → AddCircle L → ℝ}
    {q : Fin N → ℝ → AddCircle L → ℝ} (hq : IsPeriodicWeakBalanceSolution L T F S qInit q)
    (j : Fin N) {θ : ℝ → ℝ} (hθ : IsNonnegTimeCutoff T θ) (hθ_zero : ∀ t ≥ T₁, θ t = 0)
    {ψ : ℝ → AddCircle L → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ ψ z.1 z.2)) :
    - (∫ z : ℝ × AddCircle L,
        ((deriv θ z.1 * ψ z.1 z.2 + θ z.1 * periodicTestTimeDeriv ψ z.1 z.2) * q j z.1 z.2 +
          (θ z.1 * periodicTestSpaceDeriv ψ z.1 z.2) * F j (fun i ↦ q i z.1 z.2))
        ∂((volume.restrict (Ioo 0 T₁)).prod volume)) -
      (∫ x : AddCircle L, (θ 0 * ψ 0 x) * qInit j x) =
      ∫ z : ℝ × AddCircle L, (θ z.1 * ψ z.1 z.2) * S j (fun i ↦ q i z.1 z.2)
        ∂((volume.restrict (Ioo 0 T₁)).prod volume) := by
  let φ : ℝ → AddCircle L → ℝ := fun t x ↦ θ t * ψ t x
  have hφ_test : IsPeriodicSpacetimeTest L T φ :=
    (isPeriodicSpacetimeTest_iff L T φ).mpr
      ⟨(hθ.contDiff.comp contDiff_fst).mul hψ, T₁, hT₁T, fun t ht _ ↦ by simp [φ, hθ_zero t ht]⟩
  have hwb := hq.weak_balance j φ hφ_test
  let μT : Measure (ℝ × AddCircle L) := (volume.restrict (Ioo 0 T)).prod volume
  have hi_lhs : Integrable (fun z : ℝ × AddCircle L ↦
      periodicTestTimeDeriv φ z.1 z.2 * q j z.1 z.2 +
        periodicTestSpaceDeriv φ z.1 z.2 * F j (fun i ↦ q i z.1 z.2)) μT :=
    (integrable_prod_bdd_mul_continuous (hq.memLinfL2 j).integrable_prod
      (continuous_timeDeriv_of_contDiff hφ_test.contDiff_lift)).add
      (integrable_prod_bdd_mul_continuous (hq.integrable_flux j)
        (continuous_spaceDeriv_of_contDiff hφ_test.contDiff_lift))
  have hi_rhs : Integrable (fun z : ℝ × AddCircle L ↦ φ z.1 z.2 * S j (fun i ↦ q i z.1 z.2)) μT :=
    integrable_prod_bdd_mul_continuous (hq.integrable_source j)
      (continuous_uncurry_lift hφ_test.contDiff_lift.continuous)
  have hdt_eq : ∀ s y, periodicTestTimeDeriv φ s y =
      deriv θ s * ψ s y + θ s * periodicTestTimeDeriv ψ s y := fun s y ↦ by
    induction y using QuotientAddGroup.induction_on with
    | H x₀ =>
      have hψ1 : ContDiff ℝ 1 (fun r : ℝ ↦ ψ r (x₀ : AddCircle L)) :=
        ((hψ.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))).comp
          (contDiff_id.prodMk contDiff_const))
      exact periodicTestTimeDeriv_mul_left (hθ.contDiff.differentiable (by simp) s)
        (hψ1.differentiable one_ne_zero s)
  have hdx_eq : ∀ s y, periodicTestSpaceDeriv φ s y = θ s * periodicTestSpaceDeriv ψ s y :=
    fun s y ↦ periodicTestSpaceDeriv_mul_left θ ψ s y
  have hφt_zero : ∀ t ≥ T₁, ∀ x : AddCircle L, periodicTestTimeDeriv φ t x = 0 := fun t ht x ↦ by
    rw [hdt_eq, hθ_zero t ht, cutoff_deriv_eq_zero_of_ge hθ hθ_zero ht]; ring
  have hφx_zero : ∀ t ≥ T₁, ∀ x : AddCircle L, periodicTestSpaceDeriv φ t x = 0 := fun t ht x ↦ by
    rw [hdx_eq, hθ_zero t ht, zero_mul]
  rw [← integral_prod _ hi_lhs, ← integral_prod _ hi_rhs] at hwb
  rw [integral_prod_eq_of_support_Ioo hT₁T.le (fun t ht x ↦ by
        rw [hφt_zero t ht x, hφx_zero t ht x, zero_mul, zero_mul, add_zero]),
      integral_prod_eq_of_support_Ioo hT₁T.le (fun t ht x ↦ by simp [φ, hθ_zero t ht])] at hwb
  simpa only [hdt_eq, hdx_eq, φ] using hwb

/-- Shared limit step for `weak_balance_of_smoothApprox_l2` and
`weak_balance_of_boundedSmoothApprox`: given smooth periodic approximants `ψ n` on `(0, T₁)`
converging in `L^2` (for `ψ n`, `ψ_t n`, and `ψ n 0`), plus convergence of the flux and source
integrals on `(0, T₁) × AddCircle L`, the weak balance identity passes to the limit `(v, v_t, v_x)`
on `(0, T)`. -/
private lemma weak_balance_of_approx_core {L T T₁ : ℝ} [Fact (0 < L)] {N : ℕ}
    (hT₁T : T₁ < T)
    {F S : Fin N → (Fin N → ℝ) → ℝ} {qInit : Fin N → AddCircle L → ℝ}
    {q : Fin N → ℝ → AddCircle L → ℝ} (hq : IsPeriodicWeakBalanceSolution L T F S qInit q)
    (j : Fin N) {v vt vx : ℝ → AddCircle L → ℝ} {v₀ : AddCircle L → ℝ}
    (hv : IsSmoothApproxTestField L T v vt vx v₀)
    {θ : ℝ → ℝ} (hθ : IsNonnegTimeCutoff T θ) (hθ_zero : ∀ t ≥ T₁, θ t = 0)
    (ψ : ℕ → ℝ → AddCircle L → ℝ)
    (hψ_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ ψ n z.1 z.2))
    (hlim_v : Tendsto (fun n ↦ eLpNorm (fun z : ℝ × AddCircle L ↦ ψ n z.1 z.2 - v z.1 z.2) 2
      ((volume.restrict (Ioo 0 T₁)).prod volume)) atTop (𝓝 0))
    (hlim_vt : Tendsto (fun n ↦ eLpNorm
      (fun z : ℝ × AddCircle L ↦ periodicTestTimeDeriv (ψ n) z.1 z.2 - vt z.1 z.2) 2
      ((volume.restrict (Ioo 0 T₁)).prod volume)) atTop (𝓝 0))
    (hlim_0 : Tendsto (fun n ↦ eLpNorm (fun x : AddCircle L ↦ ψ n 0 x - v₀ x) 2 volume)
      atTop (𝓝 0))
    (hlim_F : Tendsto (fun n ↦ ∫ z : ℝ × AddCircle L,
      (θ z.1 * periodicTestSpaceDeriv (ψ n) z.1 z.2) * F j (fun i ↦ q i z.1 z.2)
      ∂((volume.restrict (Ioo 0 T₁)).prod volume)) atTop
      (𝓝 (∫ z : ℝ × AddCircle L, (θ z.1 * vx z.1 z.2) * F j (fun i ↦ q i z.1 z.2)
        ∂((volume.restrict (Ioo 0 T₁)).prod volume))))
    (hlim_S : Tendsto (fun n ↦ ∫ z : ℝ × AddCircle L,
      (θ z.1 * ψ n z.1 z.2) * S j (fun i ↦ q i z.1 z.2)
      ∂((volume.restrict (Ioo 0 T₁)).prod volume)) atTop
      (𝓝 (∫ z : ℝ × AddCircle L, (θ z.1 * v z.1 z.2) * S j (fun i ↦ q i z.1 z.2)
        ∂((volume.restrict (Ioo 0 T₁)).prod volume))))
    (hi_F_n : ∀ n, Integrable (fun z : ℝ × AddCircle L ↦
      (θ z.1 * periodicTestSpaceDeriv (ψ n) z.1 z.2) * F j (fun i ↦ q i z.1 z.2))
      ((volume.restrict (Ioo 0 T₁)).prod volume))
    (hi_F_lim : Integrable (fun z : ℝ × AddCircle L ↦
      (θ z.1 * vx z.1 z.2) * F j (fun i ↦ q i z.1 z.2))
      ((volume.restrict (Ioo 0 T₁)).prod volume))
    (hi_S_lim : Integrable (fun z : ℝ × AddCircle L ↦
      (θ z.1 * v z.1 z.2) * S j (fun i ↦ q i z.1 z.2))
      ((volume.restrict (Ioo 0 T₁)).prod volume)) :
    - (∫ t in Ioo 0 T, ∫ x : AddCircle L,
        ((deriv θ t * v t x + θ t * vt t x) * q j t x +
          (θ t * vx t x) * F j (fun i ↦ q i t x))) -
      (∫ x : AddCircle L, (θ 0 * v₀ x) * qInit j x) =
      ∫ t in Ioo 0 T, ∫ x : AddCircle L, (θ t * v t x) * S j (fun i ↦ q i t x) := by
  let μI : Measure (ℝ × AddCircle L) := (volume.restrict (Ioo 0 T₁)).prod volume
  have hθ_cont : Continuous θ := hθ.contDiff.continuous
  have hθ'_cont : Continuous (deriv θ) := hθ.contDiff.continuous_deriv (by simp)
  have hv_sub := hv.memLp_val.mono_measure (prod_restrict_Ioo_subset hT₁T.le)
  have hvt_sub := hv.memLp_timeDeriv.mono_measure (prod_restrict_Ioo_subset hT₁T.le)
  have hq_l2 : MemLp (Function.uncurry (q j)) 2 μI :=
    (hq.memLinfL2 j).memLp_two_prod.mono_measure (prod_restrict_Ioo_subset hT₁T.le)
  have hψ_mem : ∀ n, MemLp (fun z : ℝ × AddCircle L ↦ ψ n z.1 z.2) 2 μI := fun n ↦
    memLp_prod_of_continuous (continuous_uncurry_lift (hψ_smooth n).continuous)
  have hψt_mem : ∀ n, MemLp (fun z : ℝ × AddCircle L ↦ periodicTestTimeDeriv (ψ n) z.1 z.2) 2
      μI := fun n ↦ memLp_prod_of_continuous (continuous_timeDeriv_of_contDiff (hψ_smooth n))
  have hψ_top_mem : ∀ n, MemLp (fun z : ℝ × AddCircle L ↦ ψ n z.1 z.2) 2
      ((volume.restrict (Ioo 0 T)).prod volume) := fun n ↦
    memLp_prod_of_continuous (continuous_uncurry_lift (hψ_smooth n).continuous)
  have hψt_top_mem : ∀ n, MemLp (fun z : ℝ × AddCircle L ↦ periodicTestTimeDeriv (ψ n) z.1 z.2) 2
      ((volume.restrict (Ioo 0 T)).prod volume) := fun n ↦
    memLp_prod_of_continuous (continuous_timeDeriv_of_contDiff (hψ_smooth n))
  have hψ0_mem : ∀ n, MemLp (ψ n 0) 2 volume := fun n ↦
    memLp_init_of_continuous ((continuous_uncurry_lift (hψ_smooth n).continuous).comp
      (continuous_const.prodMk continuous_id))
  have hwb_n : ∀ n,
      - (∫ z : ℝ × AddCircle L,
          ((deriv θ z.1 * ψ n z.1 z.2 + θ z.1 * periodicTestTimeDeriv (ψ n) z.1 z.2) *
              q j z.1 z.2 +
            (θ z.1 * periodicTestSpaceDeriv (ψ n) z.1 z.2) * F j (fun i ↦ q i z.1 z.2)) ∂μI) -
        (∫ x : AddCircle L, (θ 0 * ψ n 0 x) * qInit j x) =
        ∫ z : ℝ × AddCircle L, (θ z.1 * ψ n z.1 z.2) * S j (fun i ↦ q i z.1 z.2) ∂μI :=
    fun n ↦ weak_balance_mul_cutoff_eq hT₁T hq j hθ hθ_zero (hψ_smooth n)
  have hlim_q := tendsto_integral_mul_of_tendsto_prod_two
    (fun n ↦ (memLp_prod_cutoff_mul hT₁T.le hθ'_cont (hψ_top_mem n)).add
      (memLp_prod_cutoff_mul hT₁T.le hθ_cont (hψt_top_mem n)))
    ((memLp_prod_cutoff_mul hT₁T.le hθ'_cont hv.memLp_val).add
      (memLp_prod_cutoff_mul hT₁T.le hθ_cont hv.memLp_timeDeriv))
    (fun _ ↦ hq_l2) hq_l2
    (eLpNorm_cutoff_time_deriv_sub_tendsto_zero hθ (fun n ↦ (hψ_mem n).aestronglyMeasurable)
      (fun n ↦ (hψt_mem n).aestronglyMeasurable) hv_sub.aestronglyMeasurable
      hvt_sub.aestronglyMeasurable hlim_v hlim_vt)
    (by simp)
  have hlim_0q := tendsto_init_cutoff_mul (θ 0) hψ0_mem hv.memLp_init (hq.memLp_init j) hlim_0
  have hi_q_n : ∀ n, Integrable (fun z : ℝ × AddCircle L ↦
      (deriv θ z.1 * ψ n z.1 z.2 + θ z.1 * periodicTestTimeDeriv (ψ n) z.1 z.2) * q j z.1 z.2)
      μI := fun n ↦ ((memLp_prod_cutoff_mul hT₁T.le hθ'_cont (hψ_top_mem n)).add
    (memLp_prod_cutoff_mul hT₁T.le hθ_cont (hψt_top_mem n))).integrable_mul hq_l2
  have hi_q_lim : Integrable (fun z : ℝ × AddCircle L ↦
      (deriv θ z.1 * v z.1 z.2 + θ z.1 * vt z.1 z.2) * q j z.1 z.2) μI :=
    ((memLp_prod_cutoff_mul hT₁T.le hθ'_cont hv.memLp_val).add
      (memLp_prod_cutoff_mul hT₁T.le hθ_cont hv.memLp_timeDeriv)).integrable_mul hq_l2
  have hlim_lhs_eq : Tendsto (fun n ↦
      - (∫ z : ℝ × AddCircle L,
          ((deriv θ z.1 * ψ n z.1 z.2 + θ z.1 * periodicTestTimeDeriv (ψ n) z.1 z.2) *
              q j z.1 z.2 +
            (θ z.1 * periodicTestSpaceDeriv (ψ n) z.1 z.2) * F j (fun i ↦ q i z.1 z.2)) ∂μI) -
        (∫ x : AddCircle L, (θ 0 * ψ n 0 x) * qInit j x)) atTop
      (𝓝 (- (∫ z : ℝ × AddCircle L,
          ((deriv θ z.1 * v z.1 z.2 + θ z.1 * vt z.1 z.2) * q j z.1 z.2 +
            (θ z.1 * vx z.1 z.2) * F j (fun i ↦ q i z.1 z.2)) ∂μI) -
        (∫ x : AddCircle L, (θ 0 * v₀ x) * qInit j x))) := by
    have hsum_n : ∀ n, ∫ z : ℝ × AddCircle L,
        ((deriv θ z.1 * ψ n z.1 z.2 + θ z.1 * periodicTestTimeDeriv (ψ n) z.1 z.2) *
            q j z.1 z.2 +
          (θ z.1 * periodicTestSpaceDeriv (ψ n) z.1 z.2) * F j (fun i ↦ q i z.1 z.2)) ∂μI =
        (∫ z : ℝ × AddCircle L, (deriv θ z.1 * ψ n z.1 z.2 +
          θ z.1 * periodicTestTimeDeriv (ψ n) z.1 z.2) * q j z.1 z.2 ∂μI) +
        (∫ z : ℝ × AddCircle L, (θ z.1 * periodicTestSpaceDeriv (ψ n) z.1 z.2) *
          F j (fun i ↦ q i z.1 z.2) ∂μI) := fun n ↦ integral_add (hi_q_n n) (hi_F_n n)
    have hsum_lim : ∫ z : ℝ × AddCircle L,
        ((deriv θ z.1 * v z.1 z.2 + θ z.1 * vt z.1 z.2) * q j z.1 z.2 +
          (θ z.1 * vx z.1 z.2) * F j (fun i ↦ q i z.1 z.2)) ∂μI =
        (∫ z : ℝ × AddCircle L,
          (deriv θ z.1 * v z.1 z.2 + θ z.1 * vt z.1 z.2) * q j z.1 z.2 ∂μI) +
        (∫ z : ℝ × AddCircle L,
          (θ z.1 * vx z.1 z.2) * F j (fun i ↦ q i z.1 z.2) ∂μI) := integral_add hi_q_lim hi_F_lim
    simp_rw [hsum_n, hsum_lim]
    exact (hlim_q.add hlim_F).neg.sub hlim_0q
  have heq_sub := tendsto_nhds_unique (hlim_lhs_eq.congr hwb_n) hlim_S
  rw [setIntegral_Ioo_eq_of_zero_ge hT₁T.le fun t ht ↦ by
        simp [hθ_zero t ht, cutoff_deriv_eq_zero_of_ge hθ hθ_zero ht],
      setIntegral_Ioo_eq_of_zero_ge hT₁T.le fun t ht ↦ by simp [hθ_zero t ht]]
  have heq_l : ∫ t in Ioo 0 T₁, ∫ x : AddCircle L,
      ((deriv θ t * v t x + θ t * vt t x) * q j t x + (θ t * vx t x) * F j (fun i ↦ q i t x)) =
      ∫ z : ℝ × AddCircle L,
        ((deriv θ z.1 * v z.1 z.2 + θ z.1 * vt z.1 z.2) * q j z.1 z.2 +
          (θ z.1 * vx z.1 z.2) * F j (fun i ↦ q i z.1 z.2)) ∂μI :=
    (integral_prod _ (hi_q_lim.add hi_F_lim)).symm
  have heq_r : ∫ t in Ioo 0 T₁, ∫ x : AddCircle L, (θ t * v t x) * S j (fun i ↦ q i t x) =
      ∫ z : ℝ × AddCircle L, (θ z.1 * v z.1 z.2) * S j (fun i ↦ q i z.1 z.2) ∂μI :=
    (integral_prod _ hi_S_lim).symm
  rw [heq_l, heq_r]; exact heq_sub

/-- Quadratic time integration-by-parts identity for any `IsSmoothApproxTestField`:
`- ∫_0^T θ'(t) (∫_Ω v(t, x)^2 / 2) dt - θ(0) ∫_Ω v₀(x)^2 / 2`
`= ∫_0^T θ(t) (∫_Ω v(t, x) v_t(t, x)) dt`. -/
theorem IsSmoothApproxTestField.time_cutoff_quadratic_ibp {L T : ℝ} [Fact (0 < L)]
    (hT : 0 < T) {v vt vx : ℝ → AddCircle L → ℝ} {v₀ : AddCircle L → ℝ}
    (hv : IsSmoothApproxTestField L T v vt vx v₀) {θ : ℝ → ℝ} (hθ : IsNonnegTimeCutoff T θ) :
    - (∫ t in Ioo 0 T, deriv θ t * (∫ x : AddCircle L, (v t x) ^ 2 / 2)) -
      θ 0 * (∫ x : AddCircle L, (v₀ x) ^ 2 / 2) =
      ∫ t in Ioo 0 T, θ t * (∫ x : AddCircle L, v t x * vt t x) := by
  obtain ⟨T₁, hT₁, hT₁T, hθ_zero⟩ := exists_cutoff_sub_horizon hT hθ
  obtain ⟨ψ, hψ_smooth, hlim_v, hlim_vt, -, hlim_0⟩ := hv.2.2.2.2 T₁ hT₁ hT₁T
  let μI : Measure (ℝ × AddCircle L) := (volume.restrict (Ioo 0 T₁)).prod volume
  have hθ_cont : Continuous θ := hθ.contDiff.continuous
  have hθ'_cont : Continuous (deriv θ) := hθ.contDiff.continuous_deriv (by simp)
  have hψ_mem : ∀ n, MemLp (fun z : ℝ × AddCircle L ↦ ψ n z.1 z.2) 2 μI := fun n ↦
    memLp_prod_of_continuous (continuous_uncurry_lift (hψ_smooth n).continuous)
  have hψt_mem : ∀ n, MemLp (fun z : ℝ × AddCircle L ↦ periodicTestTimeDeriv (ψ n) z.1 z.2) 2
      μI := fun n ↦ memLp_prod_of_continuous (continuous_timeDeriv_of_contDiff (hψ_smooth n))
  have hψ_top_mem : ∀ n, MemLp (fun z : ℝ × AddCircle L ↦ ψ n z.1 z.2) 2
      ((volume.restrict (Ioo 0 T)).prod volume) := fun n ↦
    memLp_prod_of_continuous (continuous_uncurry_lift (hψ_smooth n).continuous)
  have hψ0_mem : ∀ n, MemLp (ψ n 0) 2 volume := fun n ↦
    memLp_init_of_continuous ((continuous_uncurry_lift (hψ_smooth n).continuous).comp
      (continuous_const.prodMk continuous_id))
  have hv_sub : MemLp (Function.uncurry v) 2 μI :=
    hv.memLp_val.mono_measure (prod_restrict_Ioo_subset hT₁T.le)
  have hvt_sub : MemLp (Function.uncurry vt) 2 μI :=
    hv.memLp_timeDeriv.mono_measure (prod_restrict_Ioo_subset hT₁T.le)
  have h_ibp_n : ∀ n,
      - (∫ z : ℝ × AddCircle L, deriv θ z.1 * ((ψ n z.1 z.2) ^ 2 / 2) ∂μI) -
        θ 0 * (∫ x : AddCircle L, (ψ n 0 x) ^ 2 / 2) =
        ∫ z : ℝ × AddCircle L, θ z.1 * (ψ n z.1 z.2 * periodicTestTimeDeriv (ψ n) z.1 z.2)
          ∂μI := fun n ↦ by
    have hψ_cont := continuous_uncurry_lift (hψ_smooth n).continuous
    have hint1 : Integrable (fun z : ℝ × AddCircle L ↦ deriv θ z.1 * ((ψ n z.1 z.2) ^ 2 / 2))
        μI :=
      (integrable_prod_bdd_mul_continuous
        ((memLp_prod_of_continuous hψ_cont).integrable_sq.div_const 2)
        (hθ'_cont.comp continuous_fst)).congr (.of_forall fun z ↦ rfl)
    have hint2 : Integrable
        (fun z : ℝ × AddCircle L ↦ θ z.1 * (ψ n z.1 z.2 * periodicTestTimeDeriv (ψ n) z.1 z.2))
        μI :=
      (integrable_prod_bdd_mul_continuous
        ((memLp_prod_of_continuous hψ_cont).integrable_mul
          (memLp_prod_of_continuous (continuous_timeDeriv_of_contDiff (hψ_smooth n))))
        (hθ_cont.comp continuous_fst)).congr (.of_forall fun z ↦ rfl)
    have hpt : ∀ x : AddCircle L,
        - (∫ t in Ioo 0 T₁, deriv θ t * ((ψ n t x) ^ 2 / 2)) - θ 0 * ((ψ n 0 x) ^ 2 / 2) =
          ∫ t in Ioo 0 T₁, θ t * (ψ n t x * periodicTestTimeDeriv (ψ n) t x) := fun x ↦ by
      induction x using QuotientAddGroup.induction_on with
      | H y =>
        have hψy : ContDiff ℝ 1 (fun s : ℝ ↦ ψ n s (y : AddCircle L)) :=
          ((hψ_smooth n).of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))).comp
            (contDiff_id.prodMk contDiff_const)
        have hθ1 : ContDiff ℝ 1 θ := hθ.contDiff.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))
        have hprod_eq : ∀ s : ℝ,
            deriv (fun r ↦ θ r * ((ψ n r (y : AddCircle L)) ^ 2 / 2)) s =
              deriv θ s * ((ψ n s y) ^ 2 / 2) +
                θ s * (ψ n s y * periodicTestTimeDeriv (ψ n) s y) := fun s ↦ by
          have hd_sq : HasDerivAt (fun r ↦ (ψ n r (y : AddCircle L)) ^ 2 / 2)
              (ψ n s y * periodicTestTimeDeriv (ψ n) s y) s := by
            have h1 := ((hψy.differentiable one_ne_zero s).hasDerivAt.pow 2).div_const 2
            refine h1.congr_deriv ?_
            simp only [periodicTestTimeDeriv_apply, Nat.add_one_sub_one, pow_one]; ring
          exact ((hθ1.differentiable one_ne_zero s).hasDerivAt.mul hd_sq).deriv
        have hi1 : IntegrableOn (fun s ↦ deriv θ s * ((ψ n s y) ^ 2 / 2)) (Ioo 0 T₁) volume :=
          (hθ'_cont.mul ((hψy.continuous.pow 2).div_const 2)).continuousOn.integrableOn_Icc.mono_set
            Ioo_subset_Icc_self
        have hi2 : IntegrableOn (fun s ↦ θ s * (ψ n s y * periodicTestTimeDeriv (ψ n) s y))
            (Ioo 0 T₁) volume :=
          ((hθ_cont.mul (hψy.continuous.mul (hψy.continuous_deriv le_rfl))).continuousOn
            |>.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
            (fun s _ ↦ by simp only [periodicTestTimeDeriv_apply]; rfl) measurableSet_Ioo
        have hsum_int : (∫ s in Ioo 0 T₁, deriv θ s * ((ψ n s y) ^ 2 / 2)) +
            (∫ s in Ioo 0 T₁, θ s * (ψ n s y * periodicTestTimeDeriv (ψ n) s y)) =
              - (θ 0 * ((ψ n 0 y) ^ 2 / 2)) := by
          rw [← integral_add hi1 hi2]
          simp_rw [← hprod_eq]
          rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hT₁.le,
            intervalIntegral.integral_deriv_of_contDiffOn_Icc
              ((hθ1.mul ((hψy.pow 2).div_const 2)).contDiffOn) hT₁.le,
            hθ_zero T₁ le_rfl, zero_mul, zero_sub]
        linarith
    have hi1_x : Integrable (fun x : AddCircle L ↦
        ∫ t in Ioo 0 T₁, deriv θ t * ((ψ n t x) ^ 2 / 2)) volume := hint1.swap.integral_prod_left
    have hi0_x : Integrable (fun x : AddCircle L ↦ θ 0 * ((ψ n 0 x) ^ 2 / 2)) volume :=
      ((hψ0_mem n).integrable_sq.div_const 2).const_mul _
    rw [integral_prod_symm _ hint1, integral_prod_symm _ hint2]
    have hleft_eq : - (∫ x : AddCircle L, ∫ t in Ioo 0 T₁, deriv θ t * ((ψ n t x) ^ 2 / 2)) -
        θ 0 * (∫ x : AddCircle L, (ψ n 0 x) ^ 2 / 2) =
        ∫ x : AddCircle L,
          (- (∫ t in Ioo 0 T₁, deriv θ t * ((ψ n t x) ^ 2 / 2)) -
            θ 0 * ((ψ n 0 x) ^ 2 / 2)) := by
      rw [← integral_const_mul, ← integral_neg]
      have hsub_x := integral_sub hi1_x.neg hi0_x
      refine hsub_x.symm.trans (integral_congr_ae (.of_forall fun x ↦ ?_))
      change (-∫ (t : ℝ) in Ioo 0 T₁, deriv θ t * (ψ n t x ^ 2 / 2)) - θ 0 * (ψ n 0 x ^ 2 / 2) =
        (-∫ (t : ℝ) in Ioo 0 T₁, deriv θ t * (ψ n t x ^ 2 / 2)) - θ 0 * (ψ n 0 x ^ 2 / 2)
      rfl
    rw [hleft_eq]; exact integral_congr_ae (.of_forall hpt)
  have hlim_lhs : Tendsto (fun n ↦
      - (∫ z : ℝ × AddCircle L, deriv θ z.1 * ((ψ n z.1 z.2) ^ 2 / 2) ∂μI) -
        θ 0 * (∫ x : AddCircle L, (ψ n 0 x) ^ 2 / 2)) atTop
      (𝓝 (- (∫ z : ℝ × AddCircle L, deriv θ z.1 * ((v z.1 z.2) ^ 2 / 2) ∂μI) -
        θ 0 * (∫ x : AddCircle L, (v₀ x) ^ 2 / 2))) := by
    have h1 := tendsto_integral_mul_of_tendsto_prod_two
      (fun n ↦ memLp_prod_cutoff_mul hT₁T.le hθ'_cont (hψ_top_mem n))
      (memLp_prod_cutoff_mul hT₁T.le hθ'_cont hv.memLp_val) hψ_mem hv_sub
      (scale_eLpNorm_cutoff_sub_tendsto_zero hθ'_cont (fun n ↦ (hψ_mem n).aestronglyMeasurable)
        hv_sub.aestronglyMeasurable hlim_v) hlim_v
    have h1' : Tendsto (fun n ↦ ∫ z : ℝ × AddCircle L, deriv θ z.1 * ((ψ n z.1 z.2) ^ 2 / 2) ∂μI)
        atTop (𝓝 (∫ z : ℝ × AddCircle L, deriv θ z.1 * ((v z.1 z.2) ^ 2 / 2) ∂μI)) := by
      have heq_n : ∀ n, ∫ z : ℝ × AddCircle L, deriv θ z.1 * ((ψ n z.1 z.2) ^ 2 / 2) ∂μI =
          (1 / 2 : ℝ) * ∫ z : ℝ × AddCircle L, (deriv θ z.1 * ψ n z.1 z.2) * ψ n z.1 z.2 ∂μI :=
        fun n ↦ by rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun _ ↦ by ring)
      have heq_lim : ∫ z : ℝ × AddCircle L, deriv θ z.1 * ((v z.1 z.2) ^ 2 / 2) ∂μI =
          (1 / 2 : ℝ) * ∫ z : ℝ × AddCircle L, (deriv θ z.1 * v z.1 z.2) * v z.1 z.2 ∂μI := by
        rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun _ ↦ by ring)
      simp_rw [heq_n, heq_lim]; exact tendsto_const_nhds.mul h1
    have h2 : Tendsto (fun n ↦ θ 0 * (∫ x : AddCircle L, (ψ n 0 x) ^ 2 / 2)) atTop
        (𝓝 (θ 0 * (∫ x : AddCircle L, (v₀ x) ^ 2 / 2))) := by
      simpa only [integral_div] using tendsto_const_nhds.mul
        ((tendsto_integral_sq_of_tendsto_eLpNorm_two hψ0_mem hv.memLp_init hlim_0).div_const 2)
    exact h1'.neg.sub h2
  have hlim_rhs : Tendsto (fun n ↦
      ∫ z : ℝ × AddCircle L, θ z.1 * (ψ n z.1 z.2 * periodicTestTimeDeriv (ψ n) z.1 z.2) ∂μI)
      atTop (𝓝 (∫ z : ℝ × AddCircle L, θ z.1 * (v z.1 z.2 * vt z.1 z.2) ∂μI)) := by
    have h1 := tendsto_integral_mul_of_tendsto_prod_two
      (fun n ↦ memLp_prod_cutoff_mul hT₁T.le hθ_cont (hψ_top_mem n))
      (memLp_prod_cutoff_mul hT₁T.le hθ_cont hv.memLp_val) hψt_mem hvt_sub
      (scale_eLpNorm_cutoff_sub_tendsto_zero hθ_cont (fun n ↦ (hψ_mem n).aestronglyMeasurable)
        hv_sub.aestronglyMeasurable hlim_v) hlim_vt
    simp_rw [show ∀ n, ∫ z : ℝ × AddCircle L, θ z.1 *
        (ψ n z.1 z.2 * periodicTestTimeDeriv (ψ n) z.1 z.2) ∂μI =
        ∫ z : ℝ × AddCircle L, (θ z.1 * ψ n z.1 z.2) * periodicTestTimeDeriv (ψ n) z.1 z.2 ∂μI
      from fun n ↦ integral_congr_ae (.of_forall fun _ ↦ by ring)]
    rw [show ∫ z : ℝ × AddCircle L, θ z.1 * (v z.1 z.2 * vt z.1 z.2) ∂μI =
        ∫ z : ℝ × AddCircle L, (θ z.1 * v z.1 z.2) * vt z.1 z.2 ∂μI
      from integral_congr_ae (.of_forall fun _ ↦ by ring)]
    exact h1
  have heq_prod := tendsto_nhds_unique (hlim_lhs.congr h_ibp_n) hlim_rhs
  have hi_v1 : Integrable (fun z : ℝ × AddCircle L ↦ deriv θ z.1 * ((v z.1 z.2) ^ 2 / 2)) μI :=
    ((memLp_prod_cutoff_mul hT₁T.le hθ'_cont hv.memLp_val).integrable_mul hv_sub).div_const 2
      |>.congr (.of_forall fun z ↦ by dsimp [Function.uncurry]; ring)
  have hi_v2 : Integrable (fun z : ℝ × AddCircle L ↦ θ z.1 * (v z.1 z.2 * vt z.1 z.2)) μI :=
    ((memLp_prod_cutoff_mul hT₁T.le hθ_cont hv.memLp_val).integrable_mul hvt_sub).congr
      (.of_forall fun z ↦ by dsimp [Function.uncurry]; ring)
  rw [setIntegral_Ioo_eq_of_zero_ge hT₁T.le fun t ht ↦ by
        rw [cutoff_deriv_eq_zero_of_ge hθ hθ_zero ht, zero_mul],
      setIntegral_Ioo_eq_of_zero_ge hT₁T.le fun t ht ↦ by rw [hθ_zero t ht, zero_mul]]
  have heq1 : ∫ t in Ioo 0 T₁, deriv θ t * (∫ x : AddCircle L, (v t x) ^ 2 / 2) =
      ∫ z : ℝ × AddCircle L, deriv θ z.1 * ((v z.1 z.2) ^ 2 / 2) ∂μI := by
    rw [integral_prod _ hi_v1]
    exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by rw [← integral_const_mul]
  have heq2 : ∫ t in Ioo 0 T₁, θ t * (∫ x : AddCircle L, v t x * vt t x) =
      ∫ z : ℝ × AddCircle L, θ z.1 * (v z.1 z.2 * vt z.1 z.2) ∂μI := by
    rw [integral_prod _ hi_v2]
    exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by rw [← integral_const_mul]
  rw [heq1, heq2]; exact heq_prod

/-- Extension of the weak balance identity of `IsPeriodicWeakBalanceSolution` from smooth compactly
supported test functions `φ` to any `IsSmoothApproxTestField` multiplied by a smooth nonnegative
time cutoff `θ`, assuming `F j (q)` and `S j (q)` belong to `L^2((0, T) × AddCircle L)`. -/
theorem IsPeriodicWeakBalanceSolution.weak_balance_of_smoothApprox_l2
    {L T : ℝ} [Fact (0 < L)] {N : ℕ}
    {F S : Fin N → (Fin N → ℝ) → ℝ} {qInit : Fin N → AddCircle L → ℝ}
    {q : Fin N → ℝ → AddCircle L → ℝ}
    (hT : 0 < T) (hq : IsPeriodicWeakBalanceSolution L T F S qInit q) (j : Fin N)
    (hFq_l2 : MemLp (fun z : ℝ × AddCircle L ↦ F j (fun i ↦ q i z.1 z.2)) 2
      ((volume.restrict (Ioo 0 T)).prod volume))
    (hSq_l2 : MemLp (fun z : ℝ × AddCircle L ↦ S j (fun i ↦ q i z.1 z.2)) 2
      ((volume.restrict (Ioo 0 T)).prod volume))
    {v vt vx : ℝ → AddCircle L → ℝ} {v₀ : AddCircle L → ℝ}
    (hv : IsSmoothApproxTestField L T v vt vx v₀) {θ : ℝ → ℝ} (hθ : IsNonnegTimeCutoff T θ) :
    - (∫ t in Ioo 0 T, ∫ x : AddCircle L,
        ((deriv θ t * v t x + θ t * vt t x) * q j t x +
          (θ t * vx t x) * F j (fun i ↦ q i t x))) -
      (∫ x : AddCircle L, (θ 0 * v₀ x) * qInit j x) =
      ∫ t in Ioo 0 T, ∫ x : AddCircle L, (θ t * v t x) * S j (fun i ↦ q i t x) := by
  obtain ⟨T₁, hT₁, hT₁T, hθ_zero⟩ := exists_cutoff_sub_horizon hT hθ
  obtain ⟨ψ, hψ_smooth, hlim_v, hlim_vt, hlim_vx, hlim_0⟩ := hv.2.2.2.2 T₁ hT₁ hT₁T
  let μI : Measure (ℝ × AddCircle L) := (volume.restrict (Ioo 0 T₁)).prod volume
  have hθ_cont : Continuous θ := hθ.contDiff.continuous
  have hv_sub := hv.memLp_val.mono_measure (prod_restrict_Ioo_subset hT₁T.le)
  have hvx_sub := hv.memLp_spaceDeriv.mono_measure (prod_restrict_Ioo_subset hT₁T.le)
  have hFq_sub := hFq_l2.mono_measure (prod_restrict_Ioo_subset hT₁T.le)
  have hSq_sub := hSq_l2.mono_measure (prod_restrict_Ioo_subset hT₁T.le)
  have hψ_mem : ∀ n, MemLp (fun z : ℝ × AddCircle L ↦ ψ n z.1 z.2) 2 μI := fun n ↦
    memLp_prod_of_continuous (continuous_uncurry_lift (hψ_smooth n).continuous)
  have hψx_mem : ∀ n, MemLp (fun z : ℝ × AddCircle L ↦ periodicTestSpaceDeriv (ψ n) z.1 z.2) 2
      μI := fun n ↦ memLp_prod_of_continuous (continuous_spaceDeriv_of_contDiff (hψ_smooth n))
  have hψ_top_mem : ∀ n, MemLp (fun z : ℝ × AddCircle L ↦ ψ n z.1 z.2) 2
      ((volume.restrict (Ioo 0 T)).prod volume) := fun n ↦
    memLp_prod_of_continuous (continuous_uncurry_lift (hψ_smooth n).continuous)
  have hψx_top_mem : ∀ n, MemLp (fun z : ℝ × AddCircle L ↦ periodicTestSpaceDeriv (ψ n) z.1 z.2) 2
      ((volume.restrict (Ioo 0 T)).prod volume) := fun n ↦
    memLp_prod_of_continuous (continuous_spaceDeriv_of_contDiff (hψ_smooth n))
  refine weak_balance_of_approx_core hT₁T hq j hv hθ hθ_zero ψ hψ_smooth
    hlim_v hlim_vt hlim_0 ?_ ?_ ?_ ?_ ?_
  · exact tendsto_integral_mul_of_tendsto_prod_two
      (fun n ↦ memLp_prod_cutoff_mul hT₁T.le hθ_cont (hψx_top_mem n))
      (memLp_prod_cutoff_mul hT₁T.le hθ_cont hv.memLp_spaceDeriv) (fun _ ↦ hFq_sub) hFq_sub
      (scale_eLpNorm_cutoff_sub_tendsto_zero hθ_cont (fun n ↦ (hψx_mem n).aestronglyMeasurable)
        hvx_sub.aestronglyMeasurable hlim_vx) (by simp)
  · exact tendsto_integral_mul_of_tendsto_prod_two
      (fun n ↦ memLp_prod_cutoff_mul hT₁T.le hθ_cont (hψ_top_mem n))
      (memLp_prod_cutoff_mul hT₁T.le hθ_cont hv.memLp_val) (fun _ ↦ hSq_sub) hSq_sub
      (scale_eLpNorm_cutoff_sub_tendsto_zero hθ_cont (fun n ↦ (hψ_mem n).aestronglyMeasurable)
        hv_sub.aestronglyMeasurable hlim_v) (by simp)
  · exact fun n ↦ (memLp_prod_cutoff_mul hT₁T.le hθ_cont (hψx_top_mem n)).integrable_mul hFq_sub
  · exact (memLp_prod_cutoff_mul hT₁T.le hθ_cont hv.memLp_spaceDeriv).integrable_mul hFq_sub
  · exact (memLp_prod_cutoff_mul hT₁T.le hθ_cont hv.memLp_val).integrable_mul hSq_sub

lemma integrable_cutoff_top_mul_l1 {L T₁ T : ℝ} [Fact (0 < L)] (hT₁T : T₁ ≤ T)
    {θ : ℝ → ℝ} (hθ : Continuous θ) {u : ℝ → AddCircle L → ℝ}
    (hu : MemLp (Function.uncurry u) ⊤ ((volume.restrict (Ioo 0 T)).prod volume))
    {f : ℝ × AddCircle L → ℝ} (hf : Integrable f ((volume.restrict (Ioo 0 T)).prod volume)) :
    Integrable (fun z : ℝ × AddCircle L ↦ (θ z.1 * u z.1 z.2) * f z)
      ((volume.restrict (Ioo 0 T₁)).prod volume) := by
  let μI : Measure (ℝ × AddCircle L) := (volume.restrict (Ioo 0 T₁)).prod volume
  obtain ⟨Mθ, hMθ⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc 0 T₁) hθ.continuousOn
  have hu_sub : MemLp (Function.uncurry u) ⊤ μI := hu.mono_measure (prod_restrict_Ioo_subset hT₁T)
  refine (hf.mono_measure (prod_restrict_Ioo_subset hT₁T)).bdd_mul
    (c := max Mθ 0 * (eLpNorm (Function.uncurry u) ⊤ μI).toReal)
    ((hθ.comp continuous_fst).aestronglyMeasurable.mul hu_sub.aestronglyMeasurable) ?_
  have hu_ae : ∀ᵐ z ∂μI, ‖u z.1 z.2‖ₑ ≤ eLpNormEssSup (Function.uncurry u) μI :=
    ae_le_eLpNormEssSup
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (self_mem_ae_restrict measurableSet_Ioo), hu_ae] with z hz hzu
  have hne : eLpNormEssSup (Function.uncurry u) μI ≠ ⊤ := by
    simpa [eLpNorm_exponent_top hu_sub.aestronglyMeasurable] using hu_sub.eLpNorm_ne_top
  have hzuR : |u z.1 z.2| ≤ (eLpNorm (Function.uncurry u) ⊤ μI).toReal := by
    rw [← ENNReal.toReal_ofReal (abs_nonneg (u z.1 z.2)), ← Real.eNorm_eq_ofReal_abs,
      eLpNorm_exponent_top hu_sub.aestronglyMeasurable]
    exact ENNReal.toReal_mono hne hzu
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul ((hMθ z.1 (Ioo_subset_Icc_self hz)).trans (le_max_left Mθ 0)) hzuR
    (abs_nonneg _) (le_max_right Mθ 0)

private lemma tendsto_cutoff_approx_mul_l1 {L T₁ T : ℝ} [Fact (0 < L)] (hT₁T : T₁ ≤ T)
    {θ : ℝ → ℝ} (hθ : Continuous θ) {a : ℕ → ℝ → AddCircle L → ℝ}
    {u : ℝ → AddCircle L → ℝ} {B : ℝ}
    (ha_cont : ∀ n, Continuous (Function.uncurry (a n)))
    (ha_bdd : ∀ n, ∀ t ∈ Ioo 0 T₁, ∀ x : AddCircle L, |a n t x| ≤ B)
    (ha_lim : Tendsto (fun n ↦ eLpNorm (fun z : ℝ × AddCircle L ↦ a n z.1 z.2 - u z.1 z.2) 2
      ((volume.restrict (Ioo 0 T₁)).prod volume)) atTop (𝓝 0))
    (hu : MemLp (Function.uncurry u) ⊤ ((volume.restrict (Ioo 0 T)).prod volume))
    {f : ℝ × AddCircle L → ℝ} (hf : Integrable f ((volume.restrict (Ioo 0 T)).prod volume)) :
    Tendsto (fun n ↦ ∫ z : ℝ × AddCircle L, (θ z.1 * a n z.1 z.2) * f z
      ∂((volume.restrict (Ioo 0 T₁)).prod volume)) atTop
      (𝓝 (∫ z : ℝ × AddCircle L, (θ z.1 * u z.1 z.2) * f z
        ∂((volume.restrict (Ioo 0 T₁)).prod volume))) := by
  let μI : Measure (ℝ × AddCircle L) := (volume.restrict (Ioo 0 T₁)).prod volume
  obtain ⟨Mθ, hMθ⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc 0 T₁) hθ.continuousOn
  let Mθ₀ : ℝ := max Mθ 0
  have hu_sub : MemLp (Function.uncurry u) ⊤ μI := hu.mono_measure (prod_restrict_Ioo_subset hT₁T)
  have hf_sub := hf.mono_measure (prod_restrict_Ioo_subset hT₁T)
  have hu_ae_bdd : ∀ᵐ z ∂μI, |u z.1 z.2| ≤ (eLpNorm (Function.uncurry u) ⊤ μI).toReal := by
    have hu_ae : ∀ᵐ z ∂μI, ‖u z.1 z.2‖ₑ ≤ eLpNormEssSup (Function.uncurry u) μI :=
      ae_le_eLpNormEssSup
    have hne : eLpNormEssSup (Function.uncurry u) μI ≠ ⊤ := by
      simpa [eLpNorm_exponent_top hu_sub.aestronglyMeasurable] using hu_sub.eLpNorm_ne_top
    filter_upwards [hu_ae] with z hzu
    rw [← ENNReal.toReal_ofReal (abs_nonneg (u z.1 z.2)), ← Real.eNorm_eq_ofReal_abs,
      eLpNorm_exponent_top hu_sub.aestronglyMeasurable]
    exact ENNReal.toReal_mono hne hzu
  have hsub0 : Tendsto (fun n ↦ ∫ z : ℝ × AddCircle L,
      (θ z.1 * a n z.1 z.2 - θ z.1 * u z.1 z.2) * f z ∂μI) atTop (𝓝 0) := by
    refine tendsto_integral_bounded_sub_zero_of_tendsto_eLpNorm_two (μ := μI)
      (B := Mθ₀ * (B + (eLpNorm (Function.uncurry u) ⊤ μI).toReal)) hf_sub ?_ ?_
      (scale_eLpNorm_cutoff_sub_tendsto_zero hθ (fun n ↦ (ha_cont n).aestronglyMeasurable)
        hu_sub.aestronglyMeasurable ha_lim)
    · exact fun n ↦ ((hθ.comp continuous_fst).aestronglyMeasurable.mul
        (ha_cont n).aestronglyMeasurable).sub
        ((hθ.comp continuous_fst).aestronglyMeasurable.mul hu_sub.aestronglyMeasurable)
    · intro n
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (self_mem_ae_restrict measurableSet_Ioo), hu_ae_bdd] with z hz hzu
      rw [show θ z.1 * a n z.1 z.2 - θ z.1 * u z.1 z.2 = θ z.1 * (a n z.1 z.2 - u z.1 z.2) by ring,
        abs_mul]
      exact mul_le_mul ((hMθ z.1 (Ioo_subset_Icc_self hz)).trans (le_max_left Mθ 0))
        ((abs_sub _ _).trans (add_le_add (ha_bdd n z.1 hz z.2) hzu)) (abs_nonneg _)
        (le_max_right Mθ 0)
  have hint_n : ∀ n, Integrable (fun z : ℝ × AddCircle L ↦ (θ z.1 * a n z.1 z.2) * f z) μI :=
    fun n ↦ integrable_prod_bdd_mul_continuous hf_sub
      ((hθ.comp continuous_fst).mul (ha_cont n))
  have hint_u := integrable_cutoff_top_mul_l1 hT₁T hθ hu hf
  have heq : (fun n ↦ ∫ z : ℝ × AddCircle L,
      (θ z.1 * a n z.1 z.2 - θ z.1 * u z.1 z.2) * f z ∂μI) =
      fun n ↦ (∫ z : ℝ × AddCircle L, (θ z.1 * a n z.1 z.2) * f z ∂μI) -
        (∫ z : ℝ × AddCircle L, (θ z.1 * u z.1 z.2) * f z ∂μI) := funext fun n ↦ by
    rw [← integral_sub (hint_n n) hint_u]; exact integral_congr_ae (.of_forall fun z ↦ by ring)
  rw [heq] at hsub0
  have hadd := hsub0.add_const (∫ z : ℝ × AddCircle L, (θ z.1 * u z.1 z.2) * f z ∂μI)
  simpa using hadd

/-- Extension of the weak balance identity of `IsPeriodicWeakBalanceSolution` from smooth compactly
supported test functions `φ` to any `IsBoundedSmoothApproxTestField` multiplied by a smooth
nonnegative time cutoff `θ`, requiring ONLY the solution's `L^1((0, T) × AddCircle L)` flux and
source integrability (`hq.integrable_flux j`, `hq.integrable_source j`). -/
theorem IsPeriodicWeakBalanceSolution.weak_balance_of_boundedSmoothApprox
    {L T : ℝ} [Fact (0 < L)] {N : ℕ}
    {F S : Fin N → (Fin N → ℝ) → ℝ} {qInit : Fin N → AddCircle L → ℝ}
    {q : Fin N → ℝ → AddCircle L → ℝ}
    (hT : 0 < T) (hq : IsPeriodicWeakBalanceSolution L T F S qInit q) (j : Fin N)
    {v vt vx : ℝ → AddCircle L → ℝ} {v₀ : AddCircle L → ℝ}
    (hv : IsBoundedSmoothApproxTestField L T v vt vx v₀) {θ : ℝ → ℝ} (hθ : IsNonnegTimeCutoff T θ) :
    - (∫ t in Ioo 0 T, ∫ x : AddCircle L,
        ((deriv θ t * v t x + θ t * vt t x) * q j t x +
          (θ t * vx t x) * F j (fun i ↦ q i t x))) -
      (∫ x : AddCircle L, (θ 0 * v₀ x) * qInit j x) =
      ∫ t in Ioo 0 T, ∫ x : AddCircle L, (θ t * v t x) * S j (fun i ↦ q i t x) := by
  obtain ⟨T₁, hT₁, hT₁T, hθ_zero⟩ := exists_cutoff_sub_horizon hT hθ
  obtain ⟨ψ, B, _, hψ_smooth, hlim_v, hlim_vt, hlim_vx, hlim_0, hψ_bdd⟩ :=
    hv.2.2.2.2 T₁ hT₁ hT₁T
  have hθ_cont : Continuous θ := hθ.contDiff.continuous
  refine weak_balance_of_approx_core hT₁T hq j hv.toIsSmoothApproxTestField hθ hθ_zero ψ
    hψ_smooth hlim_v hlim_vt hlim_0 ?_ ?_ ?_ ?_ ?_
  · exact tendsto_cutoff_approx_mul_l1 hT₁T.le hθ_cont
      (a := fun n ↦ periodicTestSpaceDeriv (ψ n)) (u := vx) (B := B)
      (fun n ↦ continuous_spaceDeriv_of_contDiff (hψ_smooth n))
      (fun n t ht x ↦ (hψ_bdd n t ht x).2.2) hlim_vx hv.memLp_top_spaceDeriv (hq.integrable_flux j)
  · exact tendsto_cutoff_approx_mul_l1 hT₁T.le hθ_cont (a := ψ) (u := v) (B := B)
      (fun n ↦ continuous_uncurry_lift (hψ_smooth n).continuous)
      (fun n t ht x ↦ (hψ_bdd n t ht x).1) hlim_v hv.memLp_top_val (hq.integrable_source j)
  · exact fun n ↦ integrable_prod_bdd_mul_continuous
      ((hq.integrable_flux j).mono_measure (prod_restrict_Ioo_subset hT₁T.le))
      ((hθ_cont.comp continuous_fst).mul (continuous_spaceDeriv_of_contDiff (hψ_smooth n)))
  · exact integrable_cutoff_top_mul_l1 hT₁T.le hθ_cont hv.memLp_top_spaceDeriv
      (hq.integrable_flux j)
  · exact integrable_cutoff_top_mul_l1 hT₁T.le hθ_cont hv.memLp_top_val
      (hq.integrable_source j)

end SmoothApproxTestField

end Papers.arxiv_2508_04112

end
