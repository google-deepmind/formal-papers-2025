module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damião J. Araújo, Aelson Sobral, Eduardo V.
   Teixeira, José Miguel Urbano, "Borderline regularity in singular free boundary problems",
   arXiv:2508.14736, https://arxiv.org/abs/2508.14736, DOI:
   https://doi.org/10.1080/03605302.2026.2704981. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.W1p.Restriction
public import TauCeti.Analysis.Sobolev.W1p.Zero

import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.W1p.Extension

/-!
# Variational Setup for Bounded-Potential Energy Minimizers

This module formalizes Section 2.1 ("Mathematical setup") of *Borderline regularity in singular
free boundary problems* (`arXiv:2508.14736v1`, `ASTU4-FINAL.tex`), under standard Lean axioms.
We work on open domains `Ω ⊆ ℝ^{n + 1}` modeled as `Opens (EuclideanSpace ℝ (Fin (n + 1)))` with
Lebesgue measure `volume`, using `TauCeti.W1p volume Ω 2` and `TauCeti.w1p0Submodule volume Ω 2`
for `H¹(Ω)` and `H¹₀(Ω)`.

## Main declarations

* `Papers.«arxiv-2508.14736».ballOpen`: open Euclidean ball `B_r(x₀)` bundled as an element of
  `Opens (EuclideanSpace ℝ (Fin (n + 1)))`, with monotonicity and finite-measure API.
* `Papers.«arxiv-2508.14736».dirichletPotentialEnergy`: the variational energy functional
  `J(v, Ω) = ∫_Ω ((1 / 2) ‖∇v‖² + σ(x, v(x))) dx` on `W^{1,2}(Ω)`, together with
  `Papers.«arxiv-2508.14736».integrableOn_potential_of_bound`,
  `Papers.«arxiv-2508.14736».integrableOn_potential_of_bound_const`, and
  `Papers.«arxiv-2508.14736».dirichletPotentialEnergy_eq_add`.
* `Papers.«arxiv-2508.14736».IsEnergyMinimizer` and
  `Papers.«arxiv-2508.14736».IsLocalEnergyMinimizer`: global and local energy minimizers with
  respect to `W^{1,2}_0`-perturbations, restriction monotonicity
  (`Papers.«arxiv-2508.14736».IsLocalEnergyMinimizer.mono`), and the equivalence between
  global and local minimizers (`Papers.«arxiv-2508.14736».IsLocalEnergyMinimizer.isEnergyMinimizer`,
  `Papers.«arxiv-2508.14736».IsEnergyMinimizer.isLocalEnergyMinimizer`).
* `Papers.«arxiv-2508.14736».setIntegral_split_open`: splitting a set integral over `Ω` into `U`
  and `Ω \ U`.
* `Papers.«arxiv-2508.14736».isLocalEnergyMinimizer_zero_zero` and
  `Papers.«arxiv-2508.14736».exists_not_isLocalEnergyMinimizer_zero`: non-vacuity and separation
  witnesses for `IsLocalEnergyMinimizer`.

## Source correspondence

Corresponds to Section 2.1 of `ASTU4-FINAL.tex` (`arXiv:2508.14736v1`):
* `\eqref{main functional}` and `\eqref{fifi}`: `dirichletPotentialEnergy`, `IsEnergyMinimizer`,
  `IsLocalEnergyMinimizer`, `IsLocalEnergyMinimizer.isEnergyMinimizer`,
  `IsEnergyMinimizer.isLocalEnergyMinimizer`.

## Formalization notes

* In `ASTU4-FINAL.tex` (`arXiv:2508.14736v1`, Section 2.1, `\eqref{fifi}`), the potential term in
  the definition of `\mathcal{J}(v, \Omega)` is written as `\sigma(x, u)` rather than
  `\sigma(x, v)`. Since `\mathcal{J}(v, \Omega)` is evaluated on competing functions `v`, the
  formalization uses `\sigma(x, v(x))` throughout (`dirichletPotentialEnergy`), separating the
  functional evaluation from the minimizer `u` in `IsEnergyMinimizer` and
  `IsLocalEnergyMinimizer`.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_14736

open MeasureTheory Set TopologicalSpace TauCeti
open scoped Distributions ENNReal InnerProductSpace

/-! ### Open Euclidean balls -/

section BallOpen

variable {n : ℕ}

/-- The open Euclidean ball `B_r(x₀)` bundled as an element of
`Opens (EuclideanSpace ℝ (Fin (n + 1)))`. -/
@[expose] def ballOpen (x₀ : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ) :
    Opens (EuclideanSpace ℝ (Fin (n + 1))) :=
  ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩

/-- Defining formula of `ballOpen`. -/
theorem ballOpen_def (x₀ : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ) :
    ballOpen x₀ r = ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ := by rfl

@[simp, grind =]
theorem coe_ballOpen (x₀ : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ) :
    (ballOpen x₀ r : Set (EuclideanSpace ℝ (Fin (n + 1)))) = Metric.ball x₀ r := by rfl

@[simp]
theorem mem_ballOpen {x₀ x : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ} :
    x ∈ ballOpen x₀ r ↔ x ∈ Metric.ball x₀ r := by rfl

/-- Open Euclidean balls are monotone in their radius. -/
theorem ballOpen_mono {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {r s : ℝ} (hrs : r ≤ s) :
    ballOpen x₀ r ≤ ballOpen x₀ s :=
  Metric.ball_subset_ball hrs

/-- Every open Euclidean ball `ballOpen x₀ r` is bounded. -/
theorem isBounded_ballOpen (x₀ : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ) :
    Bornology.IsBounded (ballOpen x₀ r : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
  Metric.isBounded_ball

/-- Every open Euclidean ball `ballOpen x₀ r` has finite Lebesgue measure. -/
theorem volume_ballOpen_ne_top (x₀ : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ) :
    volume (ballOpen x₀ r : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≠ ⊤ :=
  (isBounded_ballOpen x₀ r).measure_lt_top.ne

end BallOpen

/-! ### Variational energy functional and minimizers -/

section Energy

variable {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}

/-- The variational energy functional `∫_Ω (1/2 |∇v|² + σ(x, v(x))) dx` on `W^{1,2}(Ω)`. -/
def dirichletPotentialEnergy (σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ)
    (v : W1p volume Omega 2) : ℝ :=
  ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
    ((1 / 2 : ℝ) * ‖W1p.gradient v x‖ ^ 2 + σ x (W1p.value v x))

/-- Defining formula of `dirichletPotentialEnergy`. -/
theorem dirichletPotentialEnergy_def (σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ)
    (v : W1p volume Omega 2) :
    dirichletPotentialEnergy σ v =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        ((1 / 2 : ℝ) * ‖W1p.gradient v x‖ ^ 2 + σ x (W1p.value v x)) := by rfl

/-- A jointly measurable bounded potential composed with a Sobolev function is integrable on any
open domain of finite Lebesgue measure. -/
theorem integrableOn_potential_of_bound {σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ} {M : ℝ}
    (hσ_meas : Measurable (Function.uncurry σ)) (hσ_bdd : ∀ x t, |σ x t| ≤ M)
    (hΩ : volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≠ ⊤)
    (v : W1p volume Omega 2) :
    IntegrableOn (fun x ↦ σ x (W1p.value v x))
      (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) volume := by
  have : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict.2 hΩ
  have hval_meas : AEMeasurable (W1p.value v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    (Lp.aestronglyMeasurable (W1p.value v)).aemeasurable
  have hcomp_meas : AEStronglyMeasurable (fun x ↦ σ x (W1p.value v x))
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    (hσ_meas.comp_aemeasurable (aemeasurable_id.prodMk hval_meas)).aestronglyMeasurable
  refine (integrable_const M).mono' hcomp_meas (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact hσ_bdd x (W1p.value v x)

/-- A measurable bounded autonomous potential `σ : ℝ → ℝ` composed with a Sobolev function is
integrable on any open domain of finite Lebesgue measure. -/
theorem integrableOn_potential_of_bound_const {σ : ℝ → ℝ} {M : ℝ}
    (hσ_meas : Measurable σ) (hσ_bdd : ∀ t, |σ t| ≤ M)
    (hΩ : volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≠ ⊤)
    (v : W1p volume Omega 2) :
    IntegrableOn (fun x ↦ σ (W1p.value v x))
      (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) volume :=
  integrableOn_potential_of_bound (σ := fun _ ↦ σ) (hσ_meas.comp measurable_snd)
    (fun _ t ↦ hσ_bdd t) hΩ v

/-- For any `v ∈ W^{1,2}(Ω)`, `‖∇v‖²` is integrable on `Ω`. -/
theorem integrable_norm_gradient_sq (v : W1p volume Omega 2) :
    IntegrableOn (fun x ↦ ‖W1p.gradient v x‖ ^ 2)
      (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) volume :=
  (Lp.memLp (W1p.gradient v)).norm.integrable_sq

/-- When the potential term is integrable on `Ω`, `dirichletPotentialEnergy` splits into the
Dirichlet energy and the potential integral. -/
theorem dirichletPotentialEnergy_eq_add {σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ}
    {v : W1p volume Omega 2}
    (hσ : IntegrableOn (fun x ↦ σ x (W1p.value v x))
      (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) volume) :
    dirichletPotentialEnergy σ v =
      (1 / 2 : ℝ) *
        (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖W1p.gradient v x‖ ^ 2) +
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), σ x (W1p.value v x) := by
  rw [dirichletPotentialEnergy_def,
    integral_add ((integrable_norm_gradient_sq v).const_mul (1 / 2 : ℝ)) hσ,
    integral_const_mul]

/-- Comparing `dirichletPotentialEnergy` of two Sobolev functions as split integrals when both
potential terms are integrable. -/
theorem dirichletPotentialEnergy_le_iff_integral
    {σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ} {u v : W1p volume Omega 2}
    (hu : IntegrableOn (fun x ↦ σ x (W1p.value u x))
      (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) volume)
    (hv : IntegrableOn (fun x ↦ σ x (W1p.value v x))
      (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) volume) :
    dirichletPotentialEnergy σ u ≤ dirichletPotentialEnergy σ v ↔
      (1 / 2 : ℝ) *
          (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖W1p.gradient u x‖ ^ 2) +
        (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), σ x (W1p.value u x)) ≤
      (1 / 2 : ℝ) *
          (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖W1p.gradient v x‖ ^ 2) +
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), σ x (W1p.value v x) := by
  rw [dirichletPotentialEnergy_eq_add hu, dirichletPotentialEnergy_eq_add hv]

/-- When `σ = 0`, `dirichletPotentialEnergy` reduces to half the squared `L²` norm of the weak
gradient. -/
theorem dirichletPotentialEnergy_zero_potential (v : W1p volume Omega 2) :
    dirichletPotentialEnergy (fun _ _ ↦ (0 : ℝ)) v =
      (1 / 2 : ℝ) *
        (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖W1p.gradient v x‖ ^ 2) := by
  rw [dirichletPotentialEnergy_def]
  simp only [add_zero, integral_const_mul]

/-- `u ∈ W^{1,2}(Ω)` minimizes `dirichletPotentialEnergy σ` on `Ω` with respect to its own
boundary data if `J(u, Ω) ≤ J(v, Ω)` whenever `v - u ∈ W^{1,2}_0(Ω)`. -/
def IsEnergyMinimizer (σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ)
    (u : W1p volume Omega 2) : Prop :=
  ∀ v : W1p volume Omega 2, v - u ∈ w1p0Submodule volume Omega 2 →
    dirichletPotentialEnergy σ u ≤ dirichletPotentialEnergy σ v

/-- Defining characterization of `IsEnergyMinimizer`. -/
theorem isEnergyMinimizer_def (σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ)
    (u : W1p volume Omega 2) :
    IsEnergyMinimizer σ u =
      (∀ v : W1p volume Omega 2, v - u ∈ w1p0Submodule volume Omega 2 →
        dirichletPotentialEnergy σ u ≤ dirichletPotentialEnergy σ v) := by rfl

@[simp, grind =]
theorem isEnergyMinimizer_iff (σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ)
    (u : W1p volume Omega 2) :
    IsEnergyMinimizer σ u ↔
      ∀ v : W1p volume Omega 2, v - u ∈ w1p0Submodule volume Omega 2 →
        dirichletPotentialEnergy σ u ≤ dirichletPotentialEnergy σ v := by rfl

/-- `u ∈ W^{1,2}(Ω)` is a local minimizer of `dirichletPotentialEnergy σ` on `Ω` if on every
open subset `U ⊆ Ω`, `u|_U` minimizes the energy among competitors with
`v - u|_U ∈ W^{1,2}_0(U)`. -/
def IsLocalEnergyMinimizer (σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ)
    (u : W1p volume Omega 2) : Prop :=
  ∀ (U : Opens (EuclideanSpace ℝ (Fin (n + 1)))) (hU : U ≤ Omega),
    IsEnergyMinimizer σ (W1p.restrictL hU u)

/-- Defining characterization of `IsLocalEnergyMinimizer`. -/
theorem isLocalEnergyMinimizer_def (σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ)
    (u : W1p volume Omega 2) :
    IsLocalEnergyMinimizer σ u =
      (∀ (U : Opens (EuclideanSpace ℝ (Fin (n + 1)))) (hU : U ≤ Omega),
        IsEnergyMinimizer σ (W1p.restrictL hU u)) := by rfl

@[simp, grind =]
theorem isLocalEnergyMinimizer_iff (σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ)
    (u : W1p volume Omega 2) :
    IsLocalEnergyMinimizer σ u ↔
      ∀ (U : Opens (EuclideanSpace ℝ (Fin (n + 1)))) (hU : U ≤ Omega),
        IsEnergyMinimizer σ (W1p.restrictL hU u) := by rfl

/-- Every local energy minimizer on `Ω` is in particular a global energy minimizer on `Ω`. -/
theorem IsLocalEnergyMinimizer.isEnergyMinimizer {σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ}
    {u : W1p volume Omega 2} (hu : IsLocalEnergyMinimizer σ u) :
    IsEnergyMinimizer σ u := by
  simpa only [W1p.restrictL_self] using hu Omega le_rfl

/-- Local energy minimization is inherited by restrictions to open subsets. -/
theorem IsLocalEnergyMinimizer.mono {σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ}
    {u : W1p volume Omega 2} (hu : IsLocalEnergyMinimizer σ u)
    {U : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hU : U ≤ Omega) :
    IsLocalEnergyMinimizer σ (W1p.restrictL hU u) := by
  intro V hVU
  simpa only [W1p.restrictL_restrictL] using hu V (hVU.trans hU)

/-- Splitting a set integral over `Ω` into `U` and `Ω \ U`. -/
theorem setIntegral_split_open {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {U Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hU : U ≤ Omega)
    (hf : IntegrableOn f (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) volume) :
    (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), f x) =
      (∫ x in (U : Set (EuclideanSpace ℝ (Fin (n + 1)))), f x) +
        ∫ x in ((Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) \
          (U : Set (EuclideanSpace ℝ (Fin (n + 1))))), f x := by
  have hU_sub : (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
      (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    SetLike.coe_subset_coe.2 hU
  have hdisj : Disjoint (U : Set (EuclideanSpace ℝ (Fin (n + 1))))
      ((Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) \
        (U : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    disjoint_sdiff_self_right
  have hun := setIntegral_union hdisj (Omega.isOpen.measurableSet.diff U.isOpen.measurableSet)
    (hf.mono_set hU_sub) (hf.mono_set Set.sdiff_subset)
  rw [Set.union_sdiff_cancel hU_sub] at hun
  exact hun

/-- Set difference of two open sets is measurable. -/
private theorem measurableSet_sdiff_open {U Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} :
    MeasurableSet ((Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) \
      (U : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
  Omega.isOpen.measurableSet.diff U.isOpen.measurableSet

/-- Outside `U`, adding the zero-extension of `w0 : W^{1,2}_0(U)` does not change `W1p.value`. -/
private theorem value_add_extendByZeroL_ae_compl
    {U Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hU : U ≤ Omega)
    (u : W1p volume Omega 2) (w0 : W1p0 volume U 2) :
    W1p.value (u + (W1p0.extendByZeroL hU w0 : W1p volume Omega 2)) =ᵐ[
        volume.restrict ((Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) \
          (U : Set (EuclideanSpace ℝ (Fin (n + 1)))))]
      W1p.value u := by
  have hwExt_val_ae :
      (W1p.value (W1p0.extendByZeroL hU w0 : W1p volume Omega 2) :
          EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[
          volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))]
        (U : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
          (W1p.value (w0 : W1p volume U 2) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) := by
    rw [W1p0.value_extendByZeroL]
    exact coeFn_extendByZeroLpₗᵢ ℝ U.isOpen.nullMeasurableSet (SetLike.coe_subset_coe.2 hU)
      (W1p.value (w0 : W1p volume U 2))
  have hadd : W1p.value (u + (W1p0.extendByZeroL hU w0 : W1p volume Omega 2)) =ᵐ[
      volume.restrict ((Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) \
        (U : Set (EuclideanSpace ℝ (Fin (n + 1)))))]
      fun x ↦ W1p.value u x +
        W1p.value (W1p0.extendByZeroL hU w0 : W1p volume Omega 2) x :=
    ae_restrict_of_ae_restrict_of_subset Set.sdiff_subset
      (W1p.value_add_ae u (W1p0.extendByZeroL hU w0 : W1p volume Omega 2))
  have hw : (W1p.value (W1p0.extendByZeroL hU w0 : W1p volume Omega 2) :
      EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[
      volume.restrict ((Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) \
        (U : Set (EuclideanSpace ℝ (Fin (n + 1)))))]
      (U : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
        (W1p.value (w0 : W1p volume U 2) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :=
    ae_restrict_of_ae_restrict_of_subset Set.sdiff_subset hwExt_val_ae
  filter_upwards [hadd, hw, ae_restrict_mem measurableSet_sdiff_open] with x h1 h2 hx
  rw [h1, h2, Set.indicator_of_notMem hx.2, add_zero]

/-- Outside `U`, adding the zero-extension of `w0 : W^{1,2}_0(U)` does not change
`W1p.gradient`. -/
private theorem gradient_add_extendByZeroL_ae_compl
    {U Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hU : U ≤ Omega)
    (u : W1p volume Omega 2) (w0 : W1p0 volume U 2) :
    W1p.gradient (u + (W1p0.extendByZeroL hU w0 : W1p volume Omega 2)) =ᵐ[
        volume.restrict ((Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) \
          (U : Set (EuclideanSpace ℝ (Fin (n + 1)))))]
      W1p.gradient u := by
  have hwExt_grad_ae :
      (W1p.gradient (W1p0.extendByZeroL hU w0 : W1p volume Omega 2) :
          EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) =ᵐ[
          volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))]
        (U : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
          (W1p.gradient (w0 : W1p volume U 2) :
            EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [W1p0.gradient_extendByZeroL]
    exact coeFn_extendByZeroLpₗᵢ ℝ U.isOpen.nullMeasurableSet (SetLike.coe_subset_coe.2 hU)
      (W1p.gradient (w0 : W1p volume U 2))
  have hadd_Ω :
      (W1p.gradient (u + (W1p0.extendByZeroL hU w0 : W1p volume Omega 2)) :
          EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) =ᵐ[
          volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))]
        fun x ↦ W1p.gradient u x +
          W1p.gradient (W1p0.extendByZeroL hU w0 : W1p volume Omega 2) x :=
    (Filter.EventuallyEq.of_eq
      (congrArg (fun g : Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
          (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) ↦
          (g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))))
        (W1p.gradient_add u (W1p0.extendByZeroL hU w0 : W1p volume Omega 2)))).trans
      (Lp.coeFn_add (W1p.gradient u)
        (W1p.gradient (W1p0.extendByZeroL hU w0 : W1p volume Omega 2)))
  have hadd : W1p.gradient (u + (W1p0.extendByZeroL hU w0 : W1p volume Omega 2)) =ᵐ[
      volume.restrict ((Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) \
        (U : Set (EuclideanSpace ℝ (Fin (n + 1)))))]
      fun x ↦ W1p.gradient u x +
        W1p.gradient (W1p0.extendByZeroL hU w0 : W1p volume Omega 2) x :=
    ae_restrict_of_ae_restrict_of_subset Set.sdiff_subset hadd_Ω
  have hw : (W1p.gradient (W1p0.extendByZeroL hU w0 : W1p volume Omega 2) :
      EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) =ᵐ[
      volume.restrict ((Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) \
        (U : Set (EuclideanSpace ℝ (Fin (n + 1)))))]
      (U : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
        (W1p.gradient (w0 : W1p volume U 2) :
          EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) :=
    ae_restrict_of_ae_restrict_of_subset Set.sdiff_subset hwExt_grad_ae
  filter_upwards [hadd, hw, ae_restrict_mem measurableSet_sdiff_open] with x h1 h2 hx
  rw [h1, h2, Set.indicator_of_notMem hx.2, add_zero]

/-- On an open domain of finite Lebesgue measure with a jointly measurable bounded potential,
every global energy minimizer is a local energy minimizer. -/
theorem IsEnergyMinimizer.isLocalEnergyMinimizer
    {σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ} {M : ℝ}
    (hσ_meas : Measurable (Function.uncurry σ)) (hσ_bdd : ∀ x t, |σ x t| ≤ M)
    (hΩ : volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≠ ⊤)
    {u : W1p volume Omega 2} (hu : IsEnergyMinimizer σ u) :
    IsLocalEnergyMinimizer σ u := by
  intro U hU v hv
  let w0 : W1p0 volume U 2 :=
    ⟨v - W1p.restrictL hU u, (ClosedSubmodule.mem_toSubmodule_iff _ _).2 hv⟩
  let wExt : W1p0 volume Omega 2 := W1p0.extendByZeroL hU w0
  let vExt : W1p volume Omega 2 := u + (wExt : W1p volume Omega 2)
  have hvExt_sub : vExt - u ∈ w1p0Submodule volume Omega 2 := by
    have hdiff : vExt - u = (wExt : W1p volume Omega 2) := add_sub_cancel_left u _
    rw [hdiff]
    exact (ClosedSubmodule.mem_toSubmodule_iff _ _).1 wExt.2
  have hmin : dirichletPotentialEnergy σ u ≤ dirichletPotentialEnergy σ vExt :=
    hu vExt hvExt_sub
  have hint_u : IntegrableOn
      (fun x ↦ (1 / 2 : ℝ) * ‖W1p.gradient u x‖ ^ 2 + σ x (W1p.value u x))
      (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) volume :=
    ((integrable_norm_gradient_sq u).const_mul (1 / 2 : ℝ)).add
      (integrableOn_potential_of_bound hσ_meas hσ_bdd hΩ u)
  have hint_vExt : IntegrableOn
      (fun x ↦ (1 / 2 : ℝ) * ‖W1p.gradient vExt x‖ ^ 2 + σ x (W1p.value vExt x))
      (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) volume :=
    ((integrable_norm_gradient_sq vExt).const_mul (1 / 2 : ℝ)).add
      (integrableOn_potential_of_bound hσ_meas hσ_bdd hΩ vExt)
  have hvExt_restrict : W1p.restrictL hU vExt = v := by
    have hmap : W1p.restrictL hU vExt =
        W1p.restrictL hU u + W1p.restrictL hU (wExt : W1p volume Omega 2) :=
      map_add (W1p.restrictL hU) u (wExt : W1p volume Omega 2)
    rw [hmap, W1p0.restrictL_extendByZeroL hU w0]
    exact add_sub_cancel (W1p.restrictL hU u) v
  have hvExt_val_U :
      W1p.value vExt =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1))))]
        W1p.value v := by
    have h := W1p.value_restrictL_ae hU vExt
    rw [hvExt_restrict] at h
    exact h.symm
  have hvExt_grad_U :
      W1p.gradient vExt =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1))))]
        W1p.gradient v := by
    have h := W1p.gradient_restrictL_ae hU vExt
    rw [hvExt_restrict] at h
    exact h.symm
  have hvExt_val_compl :
      W1p.value vExt =ᵐ[volume.restrict ((Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) \
          (U : Set (EuclideanSpace ℝ (Fin (n + 1)))))]
        W1p.value u :=
    value_add_extendByZeroL_ae_compl hU u w0
  have hvExt_grad_compl :
      W1p.gradient vExt =ᵐ[volume.restrict ((Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) \
          (U : Set (EuclideanSpace ℝ (Fin (n + 1)))))]
        W1p.gradient u :=
    gradient_add_extendByZeroL_ae_compl hU u w0
  have hsplit_u : dirichletPotentialEnergy σ u =
      dirichletPotentialEnergy σ (W1p.restrictL hU u) +
        ∫ x in ((Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) \
            (U : Set (EuclideanSpace ℝ (Fin (n + 1))))),
          ((1 / 2 : ℝ) * ‖W1p.gradient u x‖ ^ 2 + σ x (W1p.value u x)) := by
    have hs := setIntegral_split_open hU hint_u
    rw [dirichletPotentialEnergy_def σ u, hs]
    refine congrArg (· + _) ?_
    rw [dirichletPotentialEnergy_def σ (W1p.restrictL hU u)]
    refine setIntegral_congr_ae U.isOpen.measurableSet ?_
    filter_upwards [(ae_restrict_iff' U.isOpen.measurableSet).1 (W1p.value_restrictL_ae hU u),
      (ae_restrict_iff' U.isOpen.measurableSet).1 (W1p.gradient_restrictL_ae hU u)]
      with x hv' hg' hxU
    rw [hv' hxU, hg' hxU]
  have hsplit_vExt : dirichletPotentialEnergy σ vExt =
      dirichletPotentialEnergy σ v +
        ∫ x in ((Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) \
            (U : Set (EuclideanSpace ℝ (Fin (n + 1))))),
          ((1 / 2 : ℝ) * ‖W1p.gradient u x‖ ^ 2 + σ x (W1p.value u x)) := by
    have hs := setIntegral_split_open hU hint_vExt
    rw [dirichletPotentialEnergy_def σ vExt, hs]
    congr 1
    · rw [dirichletPotentialEnergy_def σ v]
      refine setIntegral_congr_ae U.isOpen.measurableSet ?_
      filter_upwards [(ae_restrict_iff' U.isOpen.measurableSet).1 hvExt_val_U,
        (ae_restrict_iff' U.isOpen.measurableSet).1 hvExt_grad_U] with x hv' hg' hxU
      rw [hv' hxU, hg' hxU]
    · refine setIntegral_congr_ae measurableSet_sdiff_open ?_
      filter_upwards [(ae_restrict_iff' measurableSet_sdiff_open).1 hvExt_val_compl,
        (ae_restrict_iff' measurableSet_sdiff_open).1 hvExt_grad_compl] with x hv' hg' hxC
      rw [hv' hxC, hg' hxC]
  rw [hsplit_u, hsplit_vExt] at hmin
  exact le_of_add_le_add_right hmin

end Energy

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

variable {n : ℕ}

/-- Non-vacuity witness: the zero function is a local energy minimizer for the zero potential on
`B_1(0)`. -/
theorem isLocalEnergyMinimizer_zero_zero :
    IsLocalEnergyMinimizer (n := n)
      (Omega := ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (fun _ _ ↦ (0 : ℝ)) 0 := by
  intro U hU v _
  rw [map_zero, dirichletPotentialEnergy_zero_potential, dirichletPotentialEnergy_zero_potential]
  have h0 : (∫ x in (U : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ‖W1p.gradient (0 : W1p volume U 2) x‖ ^ 2) = 0 := by
    rw [W1p.integral_norm_gradient_sq_eq_norm_gradient_sq (0 : W1p volume U 2),
      ← W1p.gradientL_apply, ContinuousLinearMap.map_zero, norm_zero, zero_pow two_ne_zero]
  rw [h0, mul_zero]
  exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Any nonzero `W^{1,2}_0(Ω)` function on a bounded open domain is not a local energy minimizer
for the zero potential. -/
private theorem not_isLocalEnergyMinimizer_zero_of_w1p0_ne_zero
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {c : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball c R)
    (w : W1p0 volume Omega 2) (hw : W1p.value (w : W1p volume Omega 2) ≠ 0) :
    ¬ IsLocalEnergyMinimizer (fun _ _ ↦ (0 : ℝ)) (w : W1p volume Omega 2) := by
  intro hmin
  have hglob := hmin.isEnergyMinimizer
  have hsub : (0 : W1p volume Omega 2) - (w : W1p volume Omega 2) ∈
      w1p0Submodule volume Omega 2 :=
    (ClosedSubmodule.mem_toSubmodule_iff _ _).1
      ((w1p0Submodule volume Omega 2).toSubmodule.sub_mem
        ((w1p0Submodule volume Omega 2).zero_mem) w.2)
  have hle := hglob 0 hsub
  have hw_energy : dirichletPotentialEnergy (fun _ _ ↦ (0 : ℝ)) (w : W1p volume Omega 2) =
      (1 / 2 : ℝ) * ‖W1p.gradient (w : W1p volume Omega 2)‖ ^ 2 :=
    (dirichletPotentialEnergy_zero_potential (w : W1p volume Omega 2)).trans
      (congrArg ((1 / 2 : ℝ) * ·)
        (W1p.integral_norm_gradient_sq_eq_norm_gradient_sq (w : W1p volume Omega 2)))
  have h0_energy : dirichletPotentialEnergy (fun _ _ ↦ (0 : ℝ)) (0 : W1p volume Omega 2) = 0 := by
    have hg0 : W1p.gradient (0 : W1p volume Omega 2) = 0 := by
      rw [← W1p.gradientL_apply, ContinuousLinearMap.map_zero]
    rw [dirichletPotentialEnergy_zero_potential (0 : W1p volume Omega 2),
      W1p.integral_norm_gradient_sq_eq_norm_gradient_sq (0 : W1p volume Omega 2),
      hg0, norm_zero, zero_pow two_ne_zero, mul_zero]
  have hle' : (1 / 2 : ℝ) * ‖W1p.gradient (w : W1p volume Omega 2)‖ ^ 2 ≤ 0 :=
    le_of_eq_of_le hw_energy.symm (le_of_le_of_eq hle h0_energy)
  have hgrad_zero : W1p.gradient (w : W1p volume Omega 2) = 0 := by
    have hsq : ‖W1p.gradient (w : W1p volume Omega 2)‖ ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right hle' one_half_pos
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _)))
  have hpoinc := W1p.norm_value_le_mul_norm_gradient_of_subset_ball
    hΩ ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 w.2)
  rw [hgrad_zero, norm_zero, mul_zero] at hpoinc
  have hval0 : W1p.value (w : W1p volume Omega 2) = 0 :=
    norm_eq_zero.1 (le_antisymm hpoinc (norm_nonneg _))
  exact hw hval0

/-- Non-tautology witness: on `B_1(0)` with zero potential, there exists a Sobolev function that
is not a local energy minimizer. -/
theorem exists_not_isLocalEnergyMinimizer_zero :
    ∃ u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2,
      ¬ IsLocalEnergyMinimizer (fun _ _ ↦ (0 : ℝ)) u := by
  obtain ⟨w, hw_ne⟩ := W1p0.exists_value_ne_zero (mu := volume)
    (Omega := ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (p := 2)
    ⟨0, Metric.mem_ball_self zero_lt_one⟩
  exact ⟨w.1, not_isLocalEnergyMinimizer_zero_of_w1p0_ne_zero (fun _ hx ↦ hx) w hw_ne⟩

end Witnesses

end Papers.arxiv_2508_14736
