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

public import Papers.arxiv_2508_04112.PeriodicSobolev

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc
import TauCeti.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.Analysis.Sobolev.WeakDeriv.Symmetry
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Pettis

/-!
# Periodic Spacetime Classical Partial Derivatives and `L^2` Initial Traces

This module develops classical iterated spacetime partial derivatives `iteratedPeriodicPartial`,
`L^∞(0, T; L^2(AddCircle L))` slice bounds, existence and almost-everywhere uniqueness of
`L^2(AddCircle L)` initial traces at `t = 0` for `H^1_t((0, T) × AddCircle L)` functions, and
spatial-derivative trace compatibility for Giesselmann and Ranocha (2025).

## Main declarations

* `Papers.«arxiv-2508.04112».hasPeriodicWeakTimeDeriv_of_contDiff`,
  `Papers.«arxiv-2508.04112».hasPeriodicWeakSpaceDeriv_of_contDiff`,
  `Papers.«arxiv-2508.04112».iteratedPeriodicPartial`: classical spacetime partial derivatives
  and mixed-partial symmetry on `ℝ × AddCircle L`.
* `Papers.«arxiv-2508.04112».hasInitialL2Trace_and_essSup_of_continuous`,
  `Papers.«arxiv-2508.04112».memPeriodicWkp_of_contDiff`,
  `Papers.«arxiv-2508.04112».memPeriodicSpaceWkp_zero_of_contDiff`: continuous trace and `C^k`
  Sobolev membership bridges.
* `Papers.«arxiv-2508.04112».HasPeriodicWeakTimeDeriv.essSup_eLpNorm_two_lt_top`,
  `Papers.«arxiv-2508.04112».HasPeriodicWeakTimeDeriv.exists_hasInitialL2Trace_ae_eq`,
  `Papers.«arxiv-2508.04112».HasInitialL2Trace.ae_eq`,
  `Papers.«arxiv-2508.04112».ae_eq_space_trace_step`: `L^∞(0, T; L^2(AddCircle L))` slice
  bounds, continuous-in-`L^2` time representatives, initial trace uniqueness and linearity, and
  one-step spatial weak-derivative trace compatibility.

## Source correspondence

* Section 2, Theorem 2.1: `L^2` initial trace theory at `t = 0`,
  `L^∞(0, T; L^2(Ω))` regularity, and classical smooth periodic bridges.
* Section 3: spatial-derivative trace compatibility at `t = 0`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_04112

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Topology

/-! ### Section 1: Classical spacetime partial derivatives and continuous `L^2` traces -/

private theorem memLp_of_continuous_addCircle' {L : ℝ} [Fact (0 < L)] {p : ℝ≥0∞}
    {v : AddCircle L → ℝ} (hv : Continuous v) : MemLp v p volume := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  exact (memLp_top_of_bound hv.aestronglyMeasurable C
    (.of_forall fun x ↦ hC x (mem_univ x))).mono_exponent le_top

/-- The product measure on `(0, T) × AddCircle L` is finite. -/
theorem isFiniteMeasure_prod_slab (L T : ℝ) [Fact (0 < L)] :
    IsFiniteMeasure ((volume.restrict (Ioo 0 T)).prod (volume : Measure (AddCircle L))) := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  infer_instance

private theorem continuous_uncurry_of_continuous_spacetimeCover {L : ℝ}
    {v : ℝ → AddCircle L → ℝ} (hv : Continuous (spacetimeCover v)) :
    Continuous (Function.uncurry v) := by
  have hquot := QuotientAddGroup.isOpenQuotientMap_mk (N := AddSubgroup.zmultiples L)
  rw [(IsOpenQuotientMap.id.prodMap hquot).isQuotientMap.continuous_iff]
  have hfun : Function.uncurry v ∘ Prod.map id QuotientAddGroup.mk =
      spacetimeCover v ∘ WithLp.toLp 2 := by
    ext ⟨t, x⟩; simp
  rw [hfun]
  exact hv.comp (WithLp.prod_continuous_toLp 2 ℝ ℝ)

private theorem spacetimeCover_periodicTimeDeriv_eq_fderiv {L : ℝ} (v : ℝ → AddCircle L → ℝ)
    (hv : ContDiff ℝ 1 (spacetimeCover v)) (z : WithLp 2 (ℝ × ℝ)) :
    spacetimeCover (periodicTimeDeriv v) z = fderiv ℝ (spacetimeCover v) z timeDir := by
  have hp : HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 (s, (WithLp.ofLp z).2)) timeDir
      (WithLp.ofLp z).1 := by
    have h0 : HasDerivAt (fun s : ℝ ↦ (s, (WithLp.ofLp z).2)) (WithLp.ofLp timeDir)
        (WithLp.ofLp z).1 := by
      simpa [ofLp_timeDir] using (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
    exact ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.hasFDerivAt).comp_hasDerivAt _ h0
  have hz : WithLp.toLp 2 ((WithLp.ofLp z).1, (WithLp.ofLp z).2) = z :=
    (WithLp.ofLp_injective 2) (by ext <;> rfl)
  have hcomp := (hv.differentiable one_ne_zero z).hasFDerivAt.comp_hasDerivAt _ hp
  have hfun : ((spacetimeCover v) ∘ fun s : ℝ ↦ WithLp.toLp 2 (s, (WithLp.ofLp z).2)) =
      fun s : ℝ ↦ v s (WithLp.ofLp z).2 := by
    ext s; simp
  rw [hfun] at hcomp
  have hcomp' : HasDerivAt (fun s : ℝ ↦ v s (WithLp.ofLp z).2)
      (fderiv ℝ (spacetimeCover v) z timeDir) (WithLp.ofLp z).1 := by
    simpa [hz] using hcomp
  simpa using hcomp'.deriv

private theorem spacetimeCover_periodicSpaceDeriv_eq_fderiv {L : ℝ} (v : ℝ → AddCircle L → ℝ)
    (hv : ContDiff ℝ 1 (spacetimeCover v)) (z : WithLp 2 (ℝ × ℝ)) :
    spacetimeCover (fun t ↦ periodicSpaceDeriv (v t)) z =
      fderiv ℝ (spacetimeCover v) z spaceDir := by
  have hp : HasDerivAt (fun y : ℝ ↦ WithLp.toLp 2 ((WithLp.ofLp z).1, y)) spaceDir
      (WithLp.ofLp z).2 := by
    have h0 : HasDerivAt (fun y : ℝ ↦ ((WithLp.ofLp z).1, y)) (WithLp.ofLp spaceDir)
        (WithLp.ofLp z).2 := by
      simpa [ofLp_spaceDir] using (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    exact ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.hasFDerivAt).comp_hasDerivAt _ h0
  have hz : WithLp.toLp 2 ((WithLp.ofLp z).1, (WithLp.ofLp z).2) = z :=
    (WithLp.ofLp_injective 2) (by ext <;> rfl)
  have hcomp := (hv.differentiable one_ne_zero z).hasFDerivAt.comp_hasDerivAt _ hp
  have hfun : ((spacetimeCover v) ∘ fun y : ℝ ↦ WithLp.toLp 2 ((WithLp.ofLp z).1, y)) =
      spaceCover (v (WithLp.ofLp z).1) := by
    ext y; simp
  rw [hfun] at hcomp
  have hcomp' : HasDerivAt (spaceCover (v (WithLp.ofLp z).1))
      (fderiv ℝ (spacetimeCover v) z spaceDir) (WithLp.ofLp z).2 := by
    simpa [hz] using hcomp
  simpa using hcomp'.deriv

private theorem hasWeakLineDerivOn_top_time_of_contDiff {L : ℝ} (v : ℝ → AddCircle L → ℝ)
    (hv : ContDiff ℝ 1 (spacetimeCover v)) :
    TauCeti.HasWeakLineDerivOn volume ⊤ (spacetimeCover v)
      (spacetimeCover (periodicTimeDeriv v)) timeDir := by
  have hd_eq := spacetimeCover_periodicTimeDeriv_eq_fderiv v hv
  have hc : Continuous (spacetimeCover (periodicTimeDeriv v)) := by
    rw [funext hd_eq]
    exact (hv.continuous_fderiv one_ne_zero).clm_apply continuous_const
  refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
    (hv.continuous.locallyIntegrable.locallyIntegrableOn _)
    (hc.locallyIntegrable.locallyIntegrableOn _) fun z _ ↦ ?_
  rw [hd_eq z]
  exact ((hv.differentiable one_ne_zero z).hasFDerivAt).hasLineDerivAt timeDir

private theorem hasWeakLineDerivOn_top_space_of_contDiff {L : ℝ} (v : ℝ → AddCircle L → ℝ)
    (hv : ContDiff ℝ 1 (spacetimeCover v)) :
    TauCeti.HasWeakLineDerivOn volume ⊤ (spacetimeCover v)
      (spacetimeCover (fun t ↦ periodicSpaceDeriv (v t))) spaceDir := by
  have hd_eq := spacetimeCover_periodicSpaceDeriv_eq_fderiv v hv
  have hc : Continuous (spacetimeCover (fun t ↦ periodicSpaceDeriv (v t))) := by
    rw [funext hd_eq]
    exact (hv.continuous_fderiv one_ne_zero).clm_apply continuous_const
  refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
    (hv.continuous.locallyIntegrable.locallyIntegrableOn _)
    (hc.locallyIntegrable.locallyIntegrableOn _) fun z _ ↦ ?_
  rw [hd_eq z]
  exact ((hv.differentiable one_ne_zero z).hasFDerivAt).hasLineDerivAt spaceDir

/-- Classical `C^1` periodic spacetime functions have `periodicTimeDeriv` as their weak time
derivative on `(0, T) × AddCircle L`. -/
theorem hasPeriodicWeakTimeDeriv_of_contDiff {L T : ℝ} (v : ℝ → AddCircle L → ℝ)
    (hv : ContDiff ℝ 1 (spacetimeCover v)) :
    HasPeriodicWeakTimeDeriv L T v (periodicTimeDeriv v) := by
  rw [hasPeriodicWeakTimeDeriv_iff]
  exact (hasWeakLineDerivOn_top_time_of_contDiff v hv).mono le_top

/-- Classical `C^1` periodic spacetime functions have `fun t ↦ periodicSpaceDeriv (v t)` as their
weak space derivative on `(0, T) × AddCircle L`. -/
theorem hasPeriodicWeakSpaceDeriv_of_contDiff {L T : ℝ} (v : ℝ → AddCircle L → ℝ)
    (hv : ContDiff ℝ 1 (spacetimeCover v)) :
    HasPeriodicWeakSpaceDeriv L T v (fun t ↦ periodicSpaceDeriv (v t)) := by
  rw [hasPeriodicWeakSpaceDeriv_iff]
  exact (hasWeakLineDerivOn_top_space_of_contDiff v hv).mono le_top

private theorem contDiff_spacetimeCover_periodicTimeDeriv {L : ℝ} {n : ℕ}
    {v : ℝ → AddCircle L → ℝ} (hv : ContDiff ℝ (n + 1 : ℕ) (spacetimeCover v)) :
    ContDiff ℝ n (spacetimeCover (periodicTimeDeriv v)) := by
  have hv1 : ContDiff ℝ 1 (spacetimeCover v) := hv.of_le (by exact_mod_cast Nat.le_add_left 1 n)
  rw [funext (spacetimeCover_periodicTimeDeriv_eq_fderiv v hv1)]
  exact (hv.fderiv_right (m := n) (by exact_mod_cast le_rfl)).clm_apply contDiff_const

private theorem contDiff_spacetimeCover_periodicSpaceDeriv {L : ℝ} {n : ℕ}
    {v : ℝ → AddCircle L → ℝ} (hv : ContDiff ℝ (n + 1 : ℕ) (spacetimeCover v)) :
    ContDiff ℝ n (spacetimeCover (fun t ↦ periodicSpaceDeriv (v t))) := by
  have hv1 : ContDiff ℝ 1 (spacetimeCover v) := hv.of_le (by exact_mod_cast Nat.le_add_left 1 n)
  rw [funext (spacetimeCover_periodicSpaceDeriv_eq_fderiv v hv1)]
  exact (hv.fderiv_right (m := n) (by exact_mod_cast le_rfl)).clm_apply contDiff_const

private theorem periodicTimeDeriv_comm_periodicSpaceDeriv {L : ℝ} {v : ℝ → AddCircle L → ℝ}
    (hv : ContDiff ℝ (2 : ℕ) (spacetimeCover v)) :
    periodicTimeDeriv (fun t ↦ periodicSpaceDeriv (v t)) =
      fun t ↦ periodicSpaceDeriv (periodicTimeDeriv v t) := by
  have hv1 : ContDiff ℝ 1 (spacetimeCover v) := hv.of_le (by norm_num)
  have hvt1 : ContDiff ℝ 1 (spacetimeCover (periodicTimeDeriv v)) :=
    contDiff_spacetimeCover_periodicTimeDeriv (n := 1) hv
  have hvx1 : ContDiff ℝ 1 (spacetimeCover (fun t ↦ periodicSpaceDeriv (v t))) :=
    contDiff_spacetimeCover_periodicSpaceDeriv (n := 1) hv
  have hcomm := TauCeti.HasWeakLineDerivOn.comm
    (hasWeakLineDerivOn_top_time_of_contDiff v hv1)
    (hasWeakLineDerivOn_top_space_of_contDiff (periodicTimeDeriv v) hvt1)
    (hasWeakLineDerivOn_top_space_of_contDiff v hv1)
  have hae := (hasWeakLineDerivOn_top_time_of_contDiff _ hvx1).ae_eq hcomm
  rw [Opens.coe_top] at hae
  have heq := Measure.eqOn_open_of_ae_eq hae isOpen_univ
    (contDiff_spacetimeCover_periodicTimeDeriv (n := 0) hvx1).continuous.continuousOn
    (contDiff_spacetimeCover_periodicSpaceDeriv (n := 0) hvt1).continuous.continuousOn
  ext t x
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  simpa using heq (mem_univ (WithLp.toLp 2 (t, y)))

/-- Classical iterated partial derivative `∂_t^α ∂_x^β u` of a periodic spacetime function
`u : ℝ → AddCircle L → ℝ`, differentiating `α` times in time and then `β` times in space. -/
def iteratedPeriodicPartial {L : ℝ} :
    ℕ → ℕ → (ℝ → AddCircle L → ℝ) → ℝ → AddCircle L → ℝ
  | 0, 0, u => u
  | α + 1, 0, u => periodicTimeDeriv (iteratedPeriodicPartial α 0 u)
  | α, β + 1, u => fun t ↦ periodicSpaceDeriv (iteratedPeriodicPartial α β u t)

@[simp] theorem iteratedPeriodicPartial_zero_zero {L : ℝ} (u : ℝ → AddCircle L → ℝ) :
    iteratedPeriodicPartial 0 0 u = u := by unfold iteratedPeriodicPartial; rfl
@[simp] theorem iteratedPeriodicPartial_succ_zero {L : ℝ} (α : ℕ) (u : ℝ → AddCircle L → ℝ) :
    iteratedPeriodicPartial (α + 1) 0 u =
      periodicTimeDeriv (iteratedPeriodicPartial α 0 u) := by
  conv_lhs => unfold iteratedPeriodicPartial
@[simp] theorem iteratedPeriodicPartial_succ_right {L : ℝ} (α β : ℕ) (u : ℝ → AddCircle L → ℝ) :
    iteratedPeriodicPartial α (β + 1) u =
      fun t ↦ periodicSpaceDeriv (iteratedPeriodicPartial α β u t) := by
  cases α <;> conv_lhs => unfold iteratedPeriodicPartial

theorem iteratedPeriodicPartial_def {L : ℝ} (α β : ℕ) (u : ℝ → AddCircle L → ℝ) :
    iteratedPeriodicPartial α β u =
      Nat.rec (motive := fun _ ↦ ℝ → AddCircle L → ℝ)
        (Nat.rec u (fun _ ih ↦ periodicTimeDeriv ih) α)
        (fun _ ih t ↦ periodicSpaceDeriv (ih t)) β := by
  induction β with
  | zero =>
    induction α with
    | zero => simp
    | succ α ih => simp [ih]
  | succ β ih => simp [ih]

/-- Smoothness of `spacetimeCover (iteratedPeriodicPartial α β u)` when `u` is `C^{n+α+β}`. -/
theorem contDiff_spacetimeCover_iteratedPeriodicPartial {L : ℝ}
    {u : ℝ → AddCircle L → ℝ} :
    ∀ n α β : ℕ, ContDiff ℝ (n + (α + β) : ℕ) (spacetimeCover u) →
      ContDiff ℝ n (spacetimeCover (iteratedPeriodicPartial α β u)) := by
  intro n α β
  induction β generalizing n with
  | zero =>
    induction α generalizing n with
    | zero => intro hu; simpa using hu
    | succ α ih =>
      intro hu
      rw [iteratedPeriodicPartial_succ_zero]
      exact contDiff_spacetimeCover_periodicTimeDeriv
        (ih (n + 1) (by convert hu using 2; omega))
  | succ β ih =>
    intro hu
    rw [iteratedPeriodicPartial_succ_right]
    exact contDiff_spacetimeCover_periodicSpaceDeriv
      (ih (n + 1) (by convert hu using 2; omega))

/-- Classical mixed-partial commutation `∂_t (∂_t^α ∂_x^β u) = ∂_t^{α+1} ∂_x^β u` for smooth
periodic spacetime functions. -/
theorem iteratedPeriodicPartial_succ_left {L : ℝ} {k : WithTop ℕ∞} {α β : ℕ}
    {u : ℝ → AddCircle L → ℝ} (hu : ContDiff ℝ k (spacetimeCover u))
    (hαβ : ((α + 1 + β : ℕ) : WithTop ℕ∞) ≤ k) :
    iteratedPeriodicPartial (α + 1) β u =
      periodicTimeDeriv (iteratedPeriodicPartial α β u) := by
  have hu_fin : ContDiff ℝ (α + 1 + β : ℕ) (spacetimeCover u) := hu.of_le hαβ
  induction β with
  | zero => rw [iteratedPeriodicPartial_succ_zero]
  | succ β ih =>
    have hprev : ((α + 1 + β : ℕ) : WithTop ℕ∞) ≤ k :=
      le_trans (by exact_mod_cast Nat.le_succ (α + 1 + β)) hαβ
    have hprev_fin : ContDiff ℝ (α + 1 + β : ℕ) (spacetimeCover u) := hu.of_le hprev
    have h2 : ContDiff ℝ (2 : ℕ) (spacetimeCover (iteratedPeriodicPartial α β u)) :=
      contDiff_spacetimeCover_iteratedPeriodicPartial 2 α β (by convert hu_fin using 2; omega)
    rw [iteratedPeriodicPartial_succ_right, ih hprev hprev_fin, iteratedPeriodicPartial_succ_right,
      periodicTimeDeriv_comm_periodicSpaceDeriv h2]

/-- At `t = 0`, classical spatial partial derivatives commute with evaluation and agree with
`spaceWeakDeriv β (u 0)`. -/
theorem iteratedPeriodicPartial_zero_eval_zero_eq_spaceWeakDeriv {L : ℝ} [Fact (0 < L)]
    {k : WithTop ℕ∞} {β : ℕ} {u : ℝ → AddCircle L → ℝ}
    (hu : ContDiff ℝ k (spacetimeCover u)) (hβ : ((β : ℕ) : WithTop ℕ∞) ≤ k) :
    iteratedPeriodicPartial 0 β u 0 = spaceWeakDeriv β (u 0) := by
  induction β with
  | zero => simp
  | succ β ih =>
    have hprev : ((β : ℕ) : WithTop ℕ∞) ≤ k := le_trans (by exact_mod_cast Nat.le_succ β) hβ
    have hc1 : ContDiff ℝ 1 (spacetimeCover (iteratedPeriodicPartial 0 β u)) :=
      contDiff_spacetimeCover_iteratedPeriodicPartial 1 0 β
        (by simpa [Nat.add_comm] using hu.of_le hβ)
    have hpath : ContDiff ℝ 1 (fun x : ℝ ↦ WithLp.toLp 2 ((0 : ℝ), x)) :=
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.contDiff.of_le le_top).comp
        (contDiff_const.prodMk contDiff_id)
    have hfun : (spacetimeCover (iteratedPeriodicPartial 0 β u) ∘ fun x : ℝ ↦
        WithLp.toLp 2 ((0 : ℝ), x)) = spaceCover (iteratedPeriodicPartial 0 β u 0) := by
      ext x; simp
    have hc1_zero : ContDiff ℝ 1 (spaceCover (iteratedPeriodicPartial 0 β u 0)) := by
      rw [← hfun]; exact hc1.comp hpath
    rw [iteratedPeriodicPartial_succ_right, spaceWeakDeriv_succ, ← ih hprev,
      spaceWeakDeriv_eq_periodicSpaceDeriv_of_contDiff _ hc1_zero]

/-- Every continuous periodic spacetime function satisfies `HasInitialL2Trace L v (v 0)` and has
bounded `L^2(AddCircle L)` slice norms on `(0, T)`. -/
theorem hasInitialL2Trace_and_essSup_of_continuous {L T : ℝ} [Fact (0 < L)]
    {v : ℝ → AddCircle L → ℝ} (hv : Continuous (spacetimeCover v)) :
    HasInitialL2Trace L v (v 0) ∧
      essSup (fun t ↦ eLpNorm (v t) 2 volume) (volume.restrict (Ioo 0 T)) < ⊤ := by
  have hv_prod : Continuous (Function.uncurry v) :=
    continuous_uncurry_of_continuous_spacetimeCover hv
  let V : ℝ → C(AddCircle L, ℝ) := fun t ↦
    ⟨v t, hv_prod.comp (continuous_const.prodMk continuous_id)⟩
  have hV : Continuous V := ContinuousMap.continuous_of_continuous_uncurry V hv_prod
  have hvol_ne : volume (univ : Set (AddCircle L)) ^ (1 / (2 : ℝ)) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_lt_top volume univ).ne
  have hbound_sub (t : ℝ) :
      eLpNorm (v t - v 0) 2 volume ≤
        ENNReal.ofReal ‖V t - V 0‖ * volume (univ : Set (AddCircle L)) ^ (1 / (2 : ℝ)) := by
    have htop : eLpNorm (v t - v 0) ⊤ volume ≤ ENNReal.ofReal ‖V t - V 0‖ := by
      have hm : AEStronglyMeasurable (fun x ↦ v t x - v 0 x) volume :=
        ((V t).continuous.sub (V 0).continuous).aestronglyMeasurable
      change eLpNorm (fun x ↦ v t x - v 0 x) ⊤ volume ≤ _
      rw [eLpNorm_exponent_top hm]
      refine eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun x ↦ ?_)
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((V t - V 0).norm_coe_le_norm x)
    have hexp : (1 / (2 : ℝ≥0∞).toReal - 1 / (⊤ : ℝ≥0∞).toReal) = 1 / (2 : ℝ) := by simp
    calc eLpNorm (v t - v 0) 2 volume
        ≤ eLpNorm (v t - v 0) ⊤ volume *
            volume (univ : Set (AddCircle L)) ^ (1 / (2 : ℝ≥0∞).toReal - 1 / (⊤ : ℝ≥0∞).toReal) :=
          eLpNorm_le_eLpNorm_mul_rpow_measure_univ le_top
            ((V t).continuous.sub (V 0).continuous).aestronglyMeasurable
      _ = eLpNorm (v t - v 0) ⊤ volume * volume (univ : Set (AddCircle L)) ^ (1 / (2 : ℝ)) := by
          rw [hexp]
      _ ≤ ENNReal.ofReal ‖V t - V 0‖ * volume (univ : Set (AddCircle L)) ^ (1 / (2 : ℝ)) :=
          mul_le_mul_left htop _
  refine ⟨hasInitialL2Trace_iff.2 ⟨memLp_of_continuous_addCircle' (V 0).continuous,
    .of_forall fun t ↦ memLp_of_continuous_addCircle' (V t).continuous, ?_⟩, ?_⟩
  · have hlim0 : Tendsto (fun t ↦ ENNReal.ofReal ‖V t - V 0‖ *
        volume (univ : Set (AddCircle L)) ^ (1 / (2 : ℝ))) (nhds 0) (nhds 0) := by
      have h1 : Tendsto (fun t ↦ ENNReal.ofReal ‖V t - V 0‖) (nhds 0) (nhds 0) := by
        have h1' : Tendsto (fun t ↦ ENNReal.ofReal ‖V t - V 0‖) (nhds 0)
            (nhds (ENNReal.ofReal ‖V 0 - V 0‖)) :=
          ENNReal.tendsto_ofReal (((hV.tendsto 0).sub tendsto_const_nhds).norm)
        simpa only [sub_self, norm_zero, ENNReal.ofReal_zero] using h1'
      simpa [zero_mul] using ENNReal.Tendsto.mul_const h1 (Or.inr hvol_ne)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hlim0.mono_left nhdsWithin_le_nhds) (fun _ ↦ zero_le) hbound_sub
  · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hV.norm.continuousOn : ContinuousOn (fun t ↦ ‖V t‖) (Icc 0 (max T 0)))
    have hle : essSup (fun t ↦ eLpNorm (v t) 2 volume) (volume.restrict (Ioo 0 T)) ≤
        ENNReal.ofReal M * volume (univ : Set (AddCircle L)) ^ (1 / (2 : ℝ)) := by
      refine essSup_le_of_ae_le _ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hMt : ‖V t‖ ≤ M := by
        simpa using hM t ⟨ht.1.le, ht.2.le.trans (le_max_left T 0)⟩
      have htop : eLpNorm (v t) ⊤ volume ≤ ENNReal.ofReal M := by
        rw [eLpNorm_exponent_top (f := v t) (V t).continuous.aestronglyMeasurable]
        refine eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun x ↦ ?_)
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (((V t).norm_coe_le_norm x).trans hMt)
      have hexp : (1 / (2 : ℝ≥0∞).toReal - 1 / (⊤ : ℝ≥0∞).toReal) = 1 / (2 : ℝ) := by simp
      calc eLpNorm (v t) 2 volume
          ≤ eLpNorm (v t) ⊤ volume *
              volume (univ : Set (AddCircle L)) ^
                (1 / (2 : ℝ≥0∞).toReal - 1 / (⊤ : ℝ≥0∞).toReal) :=
            eLpNorm_le_eLpNorm_mul_rpow_measure_univ le_top (V t).continuous.aestronglyMeasurable
        _ = eLpNorm (v t) ⊤ volume * volume (univ : Set (AddCircle L)) ^ (1 / (2 : ℝ)) := by
            rw [hexp]
        _ ≤ ENNReal.ofReal M * volume (univ : Set (AddCircle L)) ^ (1 / (2 : ℝ)) :=
            mul_le_mul_left htop _
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol_ne.lt_top)

/-- Every `C^k` periodic spacetime function (`m ≤ k`) belongs to `MemPeriodicWkp L T p m`. -/
theorem memPeriodicWkp_of_contDiff {L T : ℝ} {p : ENNReal} [Fact (1 ≤ p)] {m : ℕ}
    {k : WithTop ℕ∞} {u : ℝ → AddCircle L → ℝ} (hu : ContDiff ℝ k (spacetimeCover u))
    (hm : (m : WithTop ℕ∞) ≤ k) :
    MemPeriodicWkp L T p m u := by
  let K : Set (WithLp 2 (ℝ × ℝ)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toHomeomorph ⁻¹'
      (Icc (min 0 T) (max 0 T) ×ˢ Icc (min (-L) (2 * L)) (max (-L) (2 * L)))
  have hK : IsCompact K :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toHomeomorph.isCompact_preimage.2
      (isCompact_Icc.prod isCompact_Icc)
  have hsub : (periodicSlab L T : Set (WithLp 2 (ℝ × ℝ))) ⊆ K := fun _ hz ↦ by
    rw [SetLike.mem_coe, mem_periodicSlab] at hz
    exact ⟨⟨(min_le_left 0 T).trans hz.1.1.le, hz.1.2.le.trans (le_max_right 0 T)⟩,
      ⟨(min_le_left (-L) (2 * L)).trans hz.2.1.le, hz.2.2.le.trans (le_max_right (-L) (2 * L))⟩⟩
  rw [memPeriodicWkp_iff]
  exact TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact m isOpen_univ
    (hu.of_le hm).contDiffOn hK hsub (subset_univ K)

/-- Evaluating a `C^k` periodic spacetime function (`m ≤ k`) at `t = 0` yields an element of
`MemPeriodicSpaceWkp L p m (u 0)`. -/
theorem memPeriodicSpaceWkp_zero_of_contDiff {L : ℝ} {p : ENNReal} [Fact (1 ≤ p)] {m : ℕ}
    {k : WithTop ℕ∞} {u : ℝ → AddCircle L → ℝ} (hu : ContDiff ℝ k (spacetimeCover u))
    (hm : (m : WithTop ℕ∞) ≤ k) :
    MemPeriodicSpaceWkp L p m (u 0) := by
  have hpath : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ WithLp.toLp 2 ((0 : ℝ), x)) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.contDiff).comp
      (contDiff_const.prodMk contDiff_id)
  have hfun : (spacetimeCover u ∘ fun x : ℝ ↦ WithLp.toLp 2 ((0 : ℝ), x)) = spaceCover (u 0) := by
    ext x; simp
  have hu0 : ContDiff ℝ m (spaceCover (u 0)) := by
    rw [← hfun]
    exact (hu.of_le hm).comp (hpath.of_le (by exact_mod_cast le_top))
  have hsub : (periodicInterval L : Set ℝ) ⊆ Icc (min (-L) (2 * L)) (max (-L) (2 * L)) :=
    fun _ hx ↦ by
      rw [SetLike.mem_coe, mem_periodicInterval] at hx
      exact ⟨(min_le_left _ _).trans hx.1.le, hx.2.le.trans (le_max_right _ _)⟩
  rw [memPeriodicSpaceWkp_iff]
  exact TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact m isOpen_univ
    hu0.contDiffOn isCompact_Icc hsub (subset_univ _)

/-! ### Section 2: `L^2` initial traces, slice bounds, and canonical time representatives -/

private theorem nhdsWithin_zero_Ioi_inf_ae_neBot :
    Filter.NeBot (nhdsWithin (0 : ℝ) (Ioi 0) ⊓ ae (volume : Measure ℝ)) := by
  rw [Filter.neBot_iff]
  intro hbot
  have hempty : (∅ : Set ℝ) ∈ nhdsWithin (0 : ℝ) (Ioi 0) ⊓ ae (volume : Measure ℝ) := by
    rw [hbot]; trivial
  obtain ⟨s, hs, t, ht, hst⟩ := Filter.mem_inf_iff.1 hempty
  rw [Metric.mem_nhdsWithin_iff] at hs
  obtain ⟨δ, hδ, hball⟩ := hs
  have hsub : Ioo 0 δ ⊆ tᶜ := fun x hx hxt ↦ by
    have hxball : x ∈ Metric.ball 0 δ ∩ Ioi 0 :=
      ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx.1]; exact hx.2, hx.1⟩
    have hmem : x ∈ s ∩ t := ⟨hball hxball, hxt⟩
    rw [← hst] at hmem
    exact hmem
  have h0 : volume (Ioo 0 δ) = 0 := measure_mono_null hsub (mem_ae_iff.1 ht)
  rw [Real.volume_Ioo] at h0
  exact (ENNReal.ofReal_pos.2 (by linarith : 0 < δ - 0)).ne' h0

private def toSliceL2 {L : ℝ} [Fact (0 < L)] (v : ℝ → AddCircle L → ℝ) (t : ℝ) :
    Lp ℝ 2 (volume : Measure (AddCircle L)) := by
  classical
  exact if hm : MemLp (v t) 2 volume then hm.toLp (v t) else 0

private theorem toSliceL2_coeFn_ae_of_memLp {L : ℝ} [Fact (0 < L)]
    {v : ℝ → AddCircle L → ℝ} {t : ℝ} (hm : MemLp (v t) 2 volume) :
    (toSliceL2 v t : AddCircle L → ℝ) =ᵐ[volume] v t := by
  classical
  have heq : toSliceL2 v t = hm.toLp (v t) := dite_eq_left hm
  rw [heq]
  exact hm.coeFn_toLp

private theorem tendsto_toSliceL2_of_hasInitialL2Trace {L : ℝ} [Fact (0 < L)]
    {v : ℝ → AddCircle L → ℝ} {v₀ : AddCircle L → ℝ} (hv : HasInitialL2Trace L v v₀) :
    Tendsto (toSliceL2 v) (nhdsWithin 0 (Ioi 0))
      (nhds ((hasInitialL2Trace_iff.1 hv).1.toLp v₀)) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine (hasInitialL2Trace_iff.1 hv).2.2.congr' ?_
  filter_upwards [(hasInitialL2Trace_iff.1 hv).2.1] with t ht
  exact eLpNorm_congr_ae
    ((toSliceL2_coeFn_ae_of_memLp ht).sub (hasInitialL2Trace_iff.1 hv).1.coeFn_toLp).symm

private theorem memLp_toSliceL2 {L T : ℝ} [Fact (0 < L)] {v : ℝ → AddCircle L → ℝ}
    (hv : MemLp (Function.uncurry v) 2 ((volume.restrict (Ioo 0 T)).prod volume)) :
    MemLp (toSliceL2 v) 2 (volume.restrict (Ioo 0 T)) := by
  have hae_sec : ∀ᵐ t ∂volume.restrict (Ioo 0 T), MemLp (v t) 2 volume := hv.ae_memLp_prod_right
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have : BorelSpace (AddCircle L) := QuotientAddGroup.borelSpace
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have : SecondCountableTopology (Lp ℝ 2 (volume : Measure (AddCircle L))) := inferInstance
  have hmeas : AEStronglyMeasurable (toSliceL2 v) (volume.restrict (Ioo 0 T)) := by
    refine (TauCeti.aestronglyMeasurable_iff_forall_inner (𝕜 := ℝ)).2 fun ψ ↦ ?_
    have h1 : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Ioo 0 T)) := memLp_const 1
    have heq : eLpNorm (fun p : ℝ × AddCircle L ↦ (ψ : AddCircle L → ℝ) p.2) 2
        ((volume.restrict (Ioo 0 T)).prod volume) =
        eLpNorm (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Ioo 0 T)) *
          eLpNorm (ψ : AddCircle L → ℝ) 2 volume := by
      simpa using TauCeti.eLpNorm_prod_smul (p := 2) (μ := volume.restrict (Ioo 0 T))
        (ν := (volume : Measure (AddCircle L))) (f := fun _ : ℝ ↦ (1 : ℝ))
        (g := (ψ : AddCircle L → ℝ)) aestronglyMeasurable_const (Lp.aestronglyMeasurable ψ)
    have hψ_prod : MemLp (fun p : ℝ × AddCircle L ↦ (ψ : AddCircle L → ℝ) p.2) 2
        ((volume.restrict (Ioo 0 T)).prod volume) :=
      heq.trans_lt (ENNReal.mul_lt_top h1.eLpNorm_lt_top (Lp.memLp ψ).eLpNorm_lt_top)
    have hint_prod : Integrable (fun p : ℝ × AddCircle L ↦ ψ p.2 * v p.1 p.2)
        ((volume.restrict (Ioo 0 T)).prod volume) := hψ_prod.integrable_mul hv
    refine hint_prod.aestronglyMeasurable.integral_prod_right'.congr ?_
    filter_upwards [hae_sec] with t ht
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [toSliceL2_coeFn_ae_of_memLp ht] with x hx
    simp [hx, mul_comm]
  have hnorm : eLpNorm (toSliceL2 v) 2 (volume.restrict (Ioo 0 T)) =
      eLpNorm (Function.uncurry v) 2 ((volume.restrict (Ioo 0 T)).prod volume) := by
    rw [TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hv.aestronglyMeasurable]
    refine (eLpNorm_eNorm _ hmeas).symm.trans (eLpNorm_congr_ae ?_)
    filter_upwards [hae_sec] with t ht
    rw [Lp.eNorm_def]
    exact eLpNorm_congr_ae (toSliceL2_coeFn_ae_of_memLp ht)
  exact lt_of_eq_of_lt hnorm hv.eLpNorm_lt_top

private def foldToCircle {L : ℝ} [Fact (0 < L)] (β : ℝ → ℝ) : AddCircle L → ℝ :=
  AddCircle.liftIoc L 0 (fun x ↦ β (x - L) + β x + β (x + L))

private theorem memLp_foldToCircle {L : ℝ} [Fact (0 < L)] {β : ℝ → ℝ}
    (hβ : Continuous β) (hβc : HasCompactSupport β) :
    MemLp (foldToCircle (L := L) β) 2 volume := by
  obtain ⟨C, hC⟩ := hβ.bounded_above_of_compact_support hβc
  have hm : Measurable (foldToCircle (L := L) β) := by
    have hfun : foldToCircle (L := L) β = (fun x : ℝ ↦ β (x - L) + β x + β (x + L)) ∘
        Subtype.val ∘ AddCircle.equivIoc L 0 := by
      ext y; simp [foldToCircle, AddCircle.liftIoc]
    rw [hfun]
    exact (((hβ.comp (continuous_id.sub continuous_const)).add hβ |>.add
      (hβ.comp (continuous_id.add continuous_const))).measurable.comp
      measurable_subtype_coe).comp (AddCircle.measurableEquivIoc L 0).measurable
  refine (memLp_top_of_bound hm.aestronglyMeasurable (3 * C)
    (.of_forall fun y ↦ ?_)).mono_exponent le_top
  dsimp only [foldToCircle, AddCircle.liftIoc, Function.comp_apply]
  set x : ℝ := (AddCircle.equivIoc L 0 y : ℝ)
  calc ‖β (x - L) + β x + β (x + L)‖
      ≤ ‖β (x - L) + β x‖ + ‖β (x + L)‖ := norm_add_le _ _
    _ ≤ ‖β (x - L)‖ + ‖β x‖ + ‖β (x + L)‖ := add_le_add_left (norm_add_le _ _) _
    _ ≤ C + C + C := add_le_add (add_le_add (hC _) (hC _)) (hC _)
    _ = 3 * C := by ring

private theorem integral_periodicInterval_mul_spaceCover_eq_inner {L : ℝ} [hL : Fact (0 < L)]
    {β : ℝ → ℝ} (hβ : Continuous β) (hβc : HasCompactSupport β)
    {g : AddCircle L → ℝ} (hg : MemLp g 2 volume) :
    (∫ x in periodicInterval L, β x * spaceCover g x) =
      ⟪(memLp_foldToCircle hβ hβc).toLp (foldToCircle β), hg.toLp g⟫_ℝ := by
  have hinner : ⟪(memLp_foldToCircle hβ hβc).toLp (foldToCircle β), hg.toLp g⟫_ℝ =
      ∫ y : AddCircle L, foldToCircle β y * g y := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_foldToCircle hβ hβc).coeFn_toLp, hg.coeFn_toLp] with _ h1 h2
    simp [h1, h2, mul_comm]
  obtain ⟨C, hC⟩ := hβ.bounded_above_of_compact_support hβc
  have : IsFiniteMeasure (volume.restrict (periodicInterval L : Set ℝ)) :=
    isFiniteMeasure_periodicInterval L
  have hbg_Ioo : IntegrableOn (fun x ↦ β x * spaceCover g x) (Ioo (-L) (2 * L)) volume := by
    rw [IntegrableOn, ← coe_periodicInterval]
    exact ((memLp_spaceCover_iff.2 hg).integrable one_le_two).bdd_mul
      hβ.aestronglyMeasurable.restrict (.of_forall hC)
  have hbg_Icc : IntegrableOn (fun x ↦ β x * spaceCover g x) (Icc (-L) (2 * L)) volume := by
    rwa [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  have hivl {a b : ℝ} (hab : a ≤ b) (ha : -L ≤ a) (hb : b ≤ 2 * L) :
      IntervalIntegrable (fun x ↦ β x * spaceCover g x) volume a b :=
    (hbg_Icc.mono_set (by rw [uIcc_of_le hab]; exact Icc_subset_Icc ha hb)).intervalIntegrable
  have hivl1 := hivl (by linarith [hL.out] : -L ≤ 0) le_rfl (by linarith [hL.out])
  have hivl2 := hivl hL.out.le (by linarith [hL.out]) (by linarith [hL.out])
  have hivl3 := hivl (by linarith [hL.out] : L ≤ 2 * L) (by linarith [hL.out]) le_rfl
  rw [hinner, ← AddCircle.intervalIntegral_preimage L 0, zero_add,
    coe_periodicInterval, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [hL.out]),
    ← intervalIntegral.integral_add_adjacent_intervals (hivl1.trans hivl2) hivl3,
    ← intervalIntegral.integral_add_adjacent_intervals hivl1 hivl2]
  have hs1 : (∫ x in (-L)..0, β x * spaceCover g x) =
      ∫ x in (0 : ℝ)..L, β (x - L) * spaceCover g (x - L) := by
    simpa [sub_self] using (intervalIntegral.integral_comp_sub_right
      (fun y ↦ β y * spaceCover g y) L (a := 0) (b := L)).symm
  have hs3 : (∫ x in L..(2 * L), β x * spaceCover g x) =
      ∫ x in (0 : ℝ)..L, β (x + L) * spaceCover g (x + L) := by
    simpa [zero_add, two_mul] using (intervalIntegral.integral_comp_add_right
      (fun y ↦ β y * spaceCover g y) L (a := 0) (b := L)).symm
  have hi_s1 : IntervalIntegrable (fun x ↦ β (x - L) * spaceCover g (x - L)) volume 0 L := by
    simpa [sub_self] using hivl1.comp_sub_right L
  have hi_s3 : IntervalIntegrable (fun x ↦ β (x + L) * spaceCover g (x + L)) volume 0 L := by
    simpa [zero_add, two_mul] using hivl3.comp_add_right L
  rw [hs1, hs3, ← intervalIntegral.integral_add hi_s1 hivl2,
    ← intervalIntegral.integral_add (hi_s1.add hivl2) hi_s3,
    intervalIntegral.integral_of_le hL.out.le, intervalIntegral.integral_of_le hL.out.le]
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
  have hl := AddCircle.liftIoc_coe_apply (p := L) (a := 0)
    (f := fun z ↦ β (z - L) + β z + β (z + L)) (by simpa using hx)
  have hp1 : spaceCover g (x - L) = g x := by
    have h1 := (periodic_spaceCover g (x - L)).symm
    simpa [sub_add_cancel, spaceCover_apply] using h1
  have hp2 : spaceCover g (x + L) = g x := by
    have h2 := periodic_spaceCover g x
    simp [spaceCover_apply]
  change (β (x - L) * spaceCover g (x - L) + β x * spaceCover g x) +
      β (x + L) * spaceCover g (x + L) = foldToCircle β x * g x
  rw [foldToCircle, hl, hp1, hp2, spaceCover_apply]
  ring

private def tensorSlabTest {L T : ℝ}
    {φ χ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ioo 0 T) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ Ioo (-L) (2 * L)) : 𝓓(periodicSlab L T, ℝ) := by
  refine ⟨fun z ↦ φ (WithLp.ofLp z).1 * χ (WithLp.ofLp z).2, ?_, ?_, ?_⟩
  · exact ((hφ.comp contDiff_fst).mul (hχ.comp contDiff_snd)).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).contDiff
  · refine HasCompactSupport.intro
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toHomeomorph.isCompact_preimage.2
        (hφc.isCompact.prod hχc.isCompact)) fun z hz ↦ ?_
    by_contra hne
    have hne' := mul_ne_zero_iff.1 hne
    exact hz ⟨subset_tsupport _ hne'.1, subset_tsupport _ hne'.2⟩
  · refine (closure_minimal (fun z hz ↦ ?_) ((isClosed_tsupport φ |>.prod (isClosed_tsupport χ))
      |>.preimage (WithLp.prod_continuous_ofLp 2 ℝ ℝ))).trans ?_
    · have hne := mul_ne_zero_iff.1 (Function.mem_support.1 hz)
      exact ⟨subset_tsupport φ hne.1, subset_tsupport χ hne.2⟩
    · intro z hz
      rw [SetLike.mem_coe, mem_periodicSlab]
      exact ⟨hφs hz.1, hχs hz.2⟩

private theorem integral_tensorSlab_eq {L T : ℝ} [Fact (0 < L)]
    {g : ℝ → AddCircle L → ℝ}
    (hg : MemLp (Function.uncurry g) 2 ((volume.restrict (Ioo 0 T)).prod volume))
    {α β : ℝ → ℝ} (hα : Continuous α) (hαc : HasCompactSupport α) (hα0 : ∀ t ∉ Ioo 0 T, α t = 0)
    (hβ : Continuous β) (hβc : HasCompactSupport β) (hβ0 : ∀ x ∉ Ioo (-L) (2 * L), β x = 0) :
    (∫ z : WithLp 2 (ℝ × ℝ), (α (WithLp.ofLp z).1 * β (WithLp.ofLp z).2) * spacetimeCover g z) =
      ∫ t in Ioo 0 T, α t *
        ⟪(memLp_foldToCircle hβ hβc).toLp (foldToCircle β), toSliceL2 g t⟫_ℝ := by
  have hsub_supp : ∀ z ∉ (periodicSlab L T : Set (WithLp 2 (ℝ × ℝ))),
      (α (WithLp.ofLp z).1 * β (WithLp.ofLp z).2) * spacetimeCover g z = 0 := by
    intro z hz
    rw [SetLike.mem_coe, mem_periodicSlab, not_and] at hz
    by_cases h1 : (WithLp.ofLp z).1 ∈ Ioo 0 T
    · rw [hβ0 _ (hz h1), mul_zero, zero_mul]
    · rw [hα0 _ h1, zero_mul, zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsub_supp,
    ← (measurePreserving_toLp_periodicSlab L T).integral_comp
      (MeasurableEquiv.toLp 2 (ℝ × ℝ)).measurableEmbedding]
  obtain ⟨Cα, hCα⟩ := hα.bounded_above_of_compact_support hαc
  obtain ⟨Cβ, hCβ⟩ := hβ.bounded_above_of_compact_support hβc
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (periodicInterval L : Set ℝ)) :=
    isFiniteMeasure_periodicInterval L
  have hg_slab : Integrable (fun p : ℝ × ℝ ↦ g p.1 p.2)
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict (periodicInterval L))) := by
    have hcomp := (memLp_spacetimeCover_iff.2 hg).comp_measurePreserving
      (measurePreserving_toLp_periodicSlab L T)
    have hfn : spacetimeCover g ∘ WithLp.toLp 2 = fun p : ℝ × ℝ ↦ g p.1 p.2 := by
      ext p; simp
    rw [hfn] at hcomp
    exact hcomp.integrable one_le_two
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ (α p.1 * β p.2) * g p.1 p.2)
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict (periodicInterval L))) :=
    hg_slab.bdd_mul ((hα.comp continuous_fst).mul (hβ.comp continuous_snd)).aestronglyMeasurable
      (.of_forall fun p ↦ by
        rw [norm_mul]
        exact mul_le_mul (hCα p.1) (hCβ p.2) (norm_nonneg _) ((norm_nonneg _).trans (hCα p.1)))
  have hfun_eq : (fun x : ℝ × ℝ ↦ (α (WithLp.ofLp (WithLp.toLp 2 x)).1 *
      β (WithLp.ofLp (WithLp.toLp 2 x)).2) * spacetimeCover g (WithLp.toLp 2 x)) =
      fun p : ℝ × ℝ ↦ (α p.1 * β p.2) * g p.1 p.2 := by
    ext p; simp
  change (∫ x : ℝ × ℝ, (α (WithLp.ofLp (WithLp.toLp 2 x)).1 *
      β (WithLp.ofLp (WithLp.toLp 2 x)).2) * spacetimeCover g (WithLp.toLp 2 x)
      ∂(volume.restrict (Ioo 0 T)).prod (volume.restrict (periodicInterval L))) = _
  rw [hfun_eq, integral_prod _ hint_prod]
  refine integral_congr_ae ?_
  filter_upwards [hg.ae_memLp_prod_right] with t hgt
  have hmul : (fun x : ℝ ↦ (α t * β x) * g t x) =
      fun x : ℝ ↦ α t * (β x * spaceCover (g t) x) := by ext x; simp [mul_assoc]
  have hgt' : MemLp (g t) 2 volume := hgt
  rw [hmul, integral_const_mul, integral_periodicInterval_mul_spaceCover_eq_inner hβ hβc hgt']
  congr 2
  exact Lp.ext (hgt'.coeFn_toLp.trans (toSliceL2_coeFn_ae_of_memLp hgt').symm)

private theorem eq_zero_of_inner_foldToCircle_eq_zero {L : ℝ} [Fact (0 < L)]
    (W : Lp ℝ 2 (volume : Measure (AddCircle L)))
    (hW : ∀ (χ : ℝ → ℝ) (_ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ),
      tsupport χ ⊆ Ioo (-L) (2 * L) → ∀ hχcont : Continuous χ,
        ⟪(memLp_foldToCircle hχcont hχc).toLp (foldToCircle (L := L) χ), W⟫_ℝ = 0) :
    W = 0 := by
  have : IsFiniteMeasure (volume.restrict (periodicInterval L : Set ℝ)) :=
    isFiniteMeasure_periodicInterval L
  apply Lp.ext
  rw [← ae_eq_spaceCover_iff]
  have hW_zero : (0 : Lp ℝ 2 (volume : Measure (AddCircle L))) =ᵐ[volume] (0 : AddCircle L → ℝ) :=
    Lp.coeFn_zero ℝ 2 volume
  have hW_ae : spaceCover (W : AddCircle L → ℝ) =ᵐ[volume.restrict (periodicInterval L)] 0 := by
    have hW_int : IntegrableOn (spaceCover (W : AddCircle L → ℝ)) (Ioo (-L) (2 * L)) volume := by
      rw [IntegrableOn, ← coe_periodicInterval]
      exact (memLp_spaceCover_iff.2 (Lp.memLp W)).integrable one_le_two
    rw [coe_periodicInterval]
    refine (ae_restrict_iff' measurableSet_Ioo).2
      (isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hW_int.locallyIntegrableOn
        fun χ hχ hχc hχs ↦ ?_)
    have hχ0 : ∀ x ∉ Ioo (-L) (2 * L), χ x = 0 := fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (hχs h)
    have hint_χW : (∫ x, χ x • spaceCover (W : AddCircle L → ℝ) x) =
        ∫ x in periodicInterval L, χ x * spaceCover (W : AddCircle L → ℝ) x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [SetLike.mem_coe, mem_periodicInterval] at hx; simp [hχ0 x hx]).symm
    rw [hint_χW, integral_periodicInterval_mul_spaceCover_eq_inner hχ.continuous hχc (Lp.memLp W)]
    have htoLpW : (Lp.memLp W).toLp (W : AddCircle L → ℝ) = W := Lp.ext (Lp.memLp W).coeFn_toLp
    rw [htoLpW]
    exact hW χ hχ hχc hχs hχ.continuous
  have h0_eq : (0 : ℝ → ℝ) = spaceCover (0 : AddCircle L → ℝ) := by ext x; simp [spaceCover_apply]
  exact hW_ae.trans (h0_eq ▸ (ae_eq_spaceCover_iff.2 hW_zero).symm)

private theorem hasWeakLineDerivOn_toSliceL2 {L T : ℝ} [Fact (0 < L)]
    {v vt : ℝ → AddCircle L → ℝ}
    (hv : MemLp (Function.uncurry v) 2 ((volume.restrict (Ioo 0 T)).prod volume))
    (hvt : MemLp (Function.uncurry vt) 2 ((volume.restrict (Ioo 0 T)).prod volume))
    (hd : HasPeriodicWeakTimeDeriv L T v vt) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ (toSliceL2 v) (toSliceL2 vt) 1 := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hv_int : IntegrableOn (toSliceL2 v) (Ioo 0 T) volume :=
    (memLp_toSliceL2 hv).integrable one_le_two
  have hvt_int : IntegrableOn (toSliceL2 vt) (Ioo 0 T) volume :=
    (memLp_toSliceL2 hvt).integrable one_le_two
  refine TauCeti.hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance,
    hv_int.locallyIntegrableOn, hvt_int.locallyIntegrableOn, fun φ ↦ ?_⟩
  have hφ1 : ContDiff ℝ 1 (φ : ℝ → ℝ) := φ.contDiff.of_le (by simp)
  have hφ0 : ∀ t ∉ Ioo 0 T, (φ : ℝ → ℝ) t = 0 := fun t ht ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ ht (φ.tsupport_subset h)
  have hφ'0 : ∀ t ∉ Ioo 0 T, deriv (φ : ℝ → ℝ) t = 0 := fun t ht ↦
    Function.notMem_support.1 fun h ↦ ht (φ.tsupport_subset (support_deriv_subset h))
  let W : Lp ℝ 2 (volume : Measure (AddCircle L)) :=
    (∫ t, lineDeriv ℝ (φ : ℝ → ℝ) t 1 • toSliceL2 v t) +
      ∫ t, (φ : ℝ → ℝ) t • toSliceL2 vt t
  suffices hW0 : W = 0 from eq_neg_of_add_eq_zero_left hW0
  refine eq_zero_of_inner_foldToCircle_eq_zero W fun χ hχ hχc hχs hχcont ↦ ?_
  have hχ0 : ∀ x ∉ Ioo (-L) (2 * L), χ x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (hχs h)
  let Φ := tensorSlabTest φ.contDiff φ.hasCompactSupport φ.tsupport_subset hχ hχc hχs
  have hline_Φ (z : WithLp 2 (ℝ × ℝ)) :
      lineDeriv ℝ (Φ : WithLp 2 (ℝ × ℝ) → ℝ) z timeDir =
        deriv (φ : ℝ → ℝ) (WithLp.ofLp z).1 * χ (WithLp.ofLp z).2 := by
    have h1 : (fun s : ℝ ↦ (Φ : WithLp 2 (ℝ × ℝ) → ℝ) (z + s • timeDir)) =
        fun s : ℝ ↦ (φ : ℝ → ℝ) ((WithLp.ofLp z).1 + s) * χ (WithLp.ofLp z).2 := by
      ext s; simp [Φ, tensorSlabTest, timeDir_def]
    have hd1 : HasDerivAt
        (fun s : ℝ ↦ (φ : ℝ → ℝ) ((WithLp.ofLp z).1 + s) * χ (WithLp.ofLp z).2)
        (deriv (φ : ℝ → ℝ) (WithLp.ofLp z).1 * χ (WithLp.ofLp z).2) 0 := by
      simpa using (((hφ1.differentiable one_ne_zero _).hasDerivAt.comp (0 : ℝ)
        ((hasDerivAt_id 0).const_add (WithLp.ofLp z).1)).mul_const (χ (WithLp.ofLp z).2))
    rw [lineDeriv, h1]; exact hd1.deriv
  have hweak := hd.integral_lineDeriv_smul_eq_neg_integral_smul Φ
  have hL_eq : (∫ z, lineDeriv ℝ (Φ : WithLp 2 (ℝ × ℝ) → ℝ) z timeDir • spacetimeCover v z) =
      ∫ t in Ioo 0 T, deriv (φ : ℝ → ℝ) t *
        ⟪(memLp_foldToCircle hχcont hχc).toLp (foldToCircle (L := L) χ), toSliceL2 v t⟫_ℝ := by
    simp_rw [hline_Φ, smul_eq_mul]
    exact integral_tensorSlab_eq hv (hφ1.continuous_deriv le_rfl) φ.hasCompactSupport.deriv hφ'0
      hχcont hχc hχ0
  have hR_eq : (∫ z, (Φ : WithLp 2 (ℝ × ℝ) → ℝ) z • spacetimeCover vt z) =
      ∫ t in Ioo 0 T, (φ : ℝ → ℝ) t *
        ⟪(memLp_foldToCircle hχcont hχc).toLp (foldToCircle (L := L) χ), toSliceL2 vt t⟫_ℝ := by
    have hfun : (fun z : WithLp 2 (ℝ × ℝ) ↦
        (Φ : WithLp 2 (ℝ × ℝ) → ℝ) z • spacetimeCover vt z) =
        fun z ↦ ((φ : ℝ → ℝ) (WithLp.ofLp z).1 * χ (WithLp.ofLp z).2) * spacetimeCover vt z := by
      ext z; simp [Φ, tensorSlabTest]
    rw [hfun]
    exact integral_tensorSlab_eq hvt φ.contDiff.continuous φ.hasCompactSupport hφ0
      hχcont hχc hχ0
  rw [hL_eq, hR_eq] at hweak
  set B := (memLp_foldToCircle hχcont hχc).toLp (foldToCircle (L := L) χ)
  have hi1 : Integrable (fun t ↦ lineDeriv ℝ (φ : ℝ → ℝ) t 1 • toSliceL2 v t) volume :=
    TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hv_int.locallyIntegrableOn φ 1
  have hi2 : Integrable (fun t ↦ (φ : ℝ → ℝ) t • toSliceL2 vt t) volume :=
    TestFunction.integrable_smul φ hvt_int.locallyIntegrableOn
  have hsupp1 : (∫ t, ⟪B, lineDeriv ℝ (φ : ℝ → ℝ) t 1 • toSliceL2 v t⟫_ℝ) =
      ∫ t in Ioo 0 T, deriv (φ : ℝ → ℝ) t * ⟪B, toSliceL2 v t⟫_ℝ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by simp [hφ'0 t ht]]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by simp [real_inner_smul_right]
  have hsupp2 : (∫ t, ⟪B, (φ : ℝ → ℝ) t • toSliceL2 vt t⟫_ℝ) =
      ∫ t in Ioo 0 T, (φ : ℝ → ℝ) t * ⟪B, toSliceL2 vt t⟫_ℝ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by simp [hφ0 t ht]]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by simp [real_inner_smul_right]
  dsimp only [W]
  rw [inner_add_right, ← integral_inner hi1 B, ← integral_inner hi2 B, hsupp1, hsupp2]
  linarith [hweak]

/-- Slice `L^∞(0, T; L^2(AddCircle L))` bound for any `v ∈ L^2((0, T) × AddCircle L)` with weak
time derivative `vt ∈ L^2((0, T) × AddCircle L)`. -/
theorem HasPeriodicWeakTimeDeriv.essSup_eLpNorm_two_lt_top {L T : ℝ} [Fact (0 < L)]
    {v vt : ℝ → AddCircle L → ℝ} (hT : 0 < T)
    (hv : MemLp (Function.uncurry v) 2 ((volume.restrict (Ioo 0 T)).prod volume))
    (hvt : MemLp (Function.uncurry vt) 2 ((volume.restrict (Ioo 0 T)).prod volume))
    (hd : HasPeriodicWeakTimeDeriv L T v vt) :
    essSup (fun t ↦ eLpNorm (v t) 2 volume) (volume.restrict (Ioo 0 T)) < ⊤ := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hweak := hasWeakLineDerivOn_toSliceL2 hv hvt hd
  have hvt_int : IntegrableOn (toSliceL2 vt) (Ioo 0 T) volume :=
    (memLp_toSliceL2 hvt).integrable one_le_two
  obtain ⟨W, hWc, hWae⟩ := hweak.exists_continuousOn_ae_eq hvt_int
  set M : ℝ := (⨍ s in Ioo 0 T, ‖toSliceL2 v s‖) + ∫ s in Ioo 0 T, ‖toSliceL2 vt s‖
  have hle : essSup (fun t ↦ eLpNorm (v t) 2 volume) (volume.restrict (Ioo 0 T)) ≤
      ENNReal.ofReal M := by
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [hv.ae_memLp_prod_right, hWae, ae_restrict_mem measurableSet_Ioo]
      with t hvt_mem htW htIoo
    have hnormW : ‖W t‖ ≤ M :=
      hweak.norm_le_setAverage_add_integral hT hvt_int hWc hWae (Ioo_subset_Icc_self htIoo)
    calc eLpNorm (v t) 2 volume
        = ‖toSliceL2 v t‖ₑ := by
          rw [Lp.eNorm_def]
          exact (eLpNorm_congr_ae (toSliceL2_coeFn_ae_of_memLp hvt_mem)).symm
      _ = ‖W t‖ₑ := by rw [htW]
      _ ≤ ENNReal.ofReal M := by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hnormW
  exact hle.trans_lt ENNReal.ofReal_lt_top

/-- Existence of an almost-everywhere equal representative `v_rep` satisfying
`HasInitialL2Trace L v_rep v₀` whenever `v, vt ∈ L^2((0, T) × AddCircle L)` and
`HasPeriodicWeakTimeDeriv L T v vt` (`0 < T`). -/
theorem HasPeriodicWeakTimeDeriv.exists_hasInitialL2Trace_ae_eq {L T : ℝ} [Fact (0 < L)]
    {v vt : ℝ → AddCircle L → ℝ} (hT : 0 < T)
    (hv : MemLp (Function.uncurry v) 2 ((volume.restrict (Ioo 0 T)).prod volume))
    (hvt : MemLp (Function.uncurry vt) 2 ((volume.restrict (Ioo 0 T)).prod volume))
    (hd : HasPeriodicWeakTimeDeriv L T v vt) :
    ∃ (v_rep : ℝ → AddCircle L → ℝ) (v₀ : AddCircle L → ℝ),
      Function.uncurry v_rep =ᵐ[(volume.restrict (Ioo 0 T)).prod volume] Function.uncurry v ∧
      HasInitialL2Trace L v_rep v₀ := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hweak := hasWeakLineDerivOn_toSliceL2 hv hvt hd
  have hvt_int : IntegrableOn (toSliceL2 vt) (Ioo 0 T) volume :=
    (memLp_toSliceL2 hvt).integrable one_le_two
  obtain ⟨W, hWc, hWae⟩ := hweak.exists_continuousOn_ae_eq hvt_int
  set S_bad : Set ℝ := {t ∈ Ioo 0 T | ¬ MemLp (v t) 2 volume ∨ toSliceL2 v t ≠ W t}
  have hS_null : volume S_bad = 0 := by
    have hae_good : ∀ᵐ t ∂volume.restrict (Ioo 0 T), MemLp (v t) 2 volume ∧ toSliceL2 v t = W t :=
      hv.ae_memLp_prod_right.and hWae
    have hres0 : (volume.restrict (Ioo 0 T)) S_bad = 0 := by
      have hae_not : ∀ᵐ t ∂volume.restrict (Ioo 0 T), t ∉ S_bad := by
        filter_upwards [hae_good] with t ht hbad
        exact hbad.2.elim (fun h ↦ h ht.1) (fun h ↦ h ht.2)
      simpa only [not_not, ofPred_mem_eq] using ae_iff.1 hae_not
    have hsub : S_bad ⊆ Ioo 0 T := fun _ h ↦ h.1
    rwa [Measure.restrict_apply' measurableSet_Ioo, inter_eq_self_of_subset_left hsub] at hres0
  set E : Set ℝ := toMeasurable volume S_bad
  have hEm : MeasurableSet E := measurableSet_toMeasurable volume S_bad
  have hE0 : volume E = 0 := by rw [measure_toMeasurable, hS_null]
  classical
  let v_rep : ℝ → AddCircle L → ℝ := fun t ↦
    if t ∈ Ioo 0 T \ E then v t else (W (projIcc 0 T hT.le t) : AddCircle L → ℝ)
  let v₀ : AddCircle L → ℝ := (W 0 : AddCircle L → ℝ)
  refine ⟨v_rep, v₀, ?_, hasInitialL2Trace_iff.2 ⟨Lp.memLp (W 0), ?_, ?_⟩⟩
  · have hprod0 : ((volume.restrict (Ioo 0 T)).prod (volume : Measure (AddCircle L)))
        (E ×ˢ univ) = 0 := by
      rw [Measure.prod_prod, Measure.restrict_apply hEm,
        measure_mono_null inter_subset_left hE0, zero_mul]
    have hfst_Ioo : ∀ᵐ p : ℝ × AddCircle L ∂(volume.restrict (Ioo 0 T)).prod volume,
        p.1 ∈ Ioo 0 T :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.preimage measurable_fst)).2 (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact Eventually.of_forall fun _ ↦ ht)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hprod0, hfst_Ioo] with ⟨t, x⟩ hnotE htIoo
    have htmem : t ∈ Ioo 0 T \ E := ⟨htIoo, fun h ↦ hnotE ⟨h, trivial⟩⟩
    exact congrFun (ite_eq_left htmem) x
  · filter_upwards [Ioo_mem_nhdsGT hT] with t ht
    by_cases htE : t ∈ E
    · have hnot : t ∉ Ioo 0 T \ E := fun h ↦ h.2 htE
      have heq : v_rep t = (W (projIcc 0 T hT.le t) : AddCircle L → ℝ) := ite_eq_right hnot
      rw [heq]
      exact Lp.memLp (W (projIcc 0 T hT.le t))
    · have hmem : t ∈ Ioo 0 T \ E := ⟨ht, htE⟩
      have hm : MemLp (v t) 2 volume := by
        by_contra h; exact htE (subset_toMeasurable _ _ ⟨ht, Or.inl h⟩)
      have heq : v_rep t = v t := ite_eq_left hmem
      rw [heq]
      exact hm
  · have hc0 := hWc.continuousWithinAt ⟨le_rfl, hT.le⟩
    have hc_sub : Tendsto (fun t ↦ W t - W 0) (nhdsWithin 0 (Icc 0 T)) (nhds 0) := by
      have h0 : Tendsto (fun t ↦ W t - W 0) (nhdsWithin 0 (Icc 0 T)) (nhds (W 0 - W 0)) :=
        hc0.tendsto.sub tendsto_const_nhds
      simpa only [sub_self] using h0
    have hmono : nhdsWithin (0 : ℝ) (Ioi 0) ≤ nhdsWithin 0 (Icc 0 T) :=
      nhdsWithin_le_iff.2 (mem_nhdsWithin.2 ⟨Iio T, isOpen_Iio, hT,
        fun _ ⟨hy1, hy2⟩ ↦ ⟨hy2.le, hy1.le⟩⟩)
    have hlimW : Tendsto (fun t ↦ ‖W t - W 0‖ₑ) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have h0 : ‖(0 : Lp ℝ 2 (volume : Measure (AddCircle L)))‖ₑ = 0 := eNorm_zero
      rw [← h0]
      exact (continuous_eNorm.tendsto (0 : Lp ℝ 2 volume)).comp (hc_sub.mono_left hmono)
    refine hlimW.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hT] with t ht
    have hae_t : v_rep t =ᵐ[volume] (W t : AddCircle L → ℝ) := by
      by_cases htE : t ∈ E
      · have hnot : t ∉ Ioo 0 T \ E := fun h ↦ h.2 htE
        have heq : v_rep t = (W (projIcc 0 T hT.le t) : AddCircle L → ℝ) := ite_eq_right hnot
        have hp : projIcc 0 T hT.le t = ⟨t, Ioo_subset_Icc_self ht⟩ :=
          projIcc_of_mem hT.le (Ioo_subset_Icc_self ht)
        rw [heq, hp]
      · have hmem : t ∈ Ioo 0 T \ E := ⟨ht, htE⟩
        have hnotbad : t ∉ S_bad := fun h ↦ htE (subset_toMeasurable _ _ h)
        have hm : MemLp (v t) 2 volume := by by_contra h; exact hnotbad ⟨ht, Or.inl h⟩
        have heqW : toSliceL2 v t = W t := by by_contra h; exact hnotbad ⟨ht, Or.inr h⟩
        have heq : v_rep t = v t := ite_eq_left hmem
        rw [heq, ← heqW]
        exact (toSliceL2_coeFn_ae_of_memLp hm).symm
    rw [Lp.eNorm_def]
    exact eLpNorm_congr_ae ((Lp.coeFn_sub (W t) (W 0)).trans (hae_t.symm.sub EventuallyEq.rfl))

/-- Replacing the target `v₀` by an almost-everywhere equal function preserves
`HasInitialL2Trace`. -/
theorem HasInitialL2Trace.congr_right {L : ℝ} [Fact (0 < L)] {v : ℝ → AddCircle L → ℝ}
    {v₀ w₀ : AddCircle L → ℝ} (hv : HasInitialL2Trace L v v₀) (h : v₀ =ᵐ[volume] w₀) :
    HasInitialL2Trace L v w₀ := by
  have hv' := hasInitialL2Trace_iff.1 hv
  exact hasInitialL2Trace_iff.2
    ⟨hv'.1.ae_eq h, hv'.2.1, hv'.2.2.congr fun _ ↦ eLpNorm_congr_ae (EventuallyEq.rfl.sub h)⟩

/-- Same-function uniqueness of `HasInitialL2Trace` (no positive-horizon hypothesis required). -/
theorem HasInitialL2Trace.ae_eq_of_same {L : ℝ} [Fact (0 < L)]
    {v : ℝ → AddCircle L → ℝ} {v₀ w₀ : AddCircle L → ℝ}
    (hv₁ : HasInitialL2Trace L v v₀) (hv₂ : HasInitialL2Trace L v w₀) :
    v₀ =ᵐ[volume] w₀ := by
  have hne : (nhdsWithin (0 : ℝ) (Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have heq := tendsto_nhds_unique (tendsto_toSliceL2_of_hasInitialL2Trace hv₁)
    (tendsto_toSliceL2_of_hasInitialL2Trace hv₂)
  exact (hasInitialL2Trace_iff.1 hv₁).1.coeFn_toLp.symm.trans
    (heq ▸ (hasInitialL2Trace_iff.1 hv₂).1.coeFn_toLp)

/-- Uniqueness of `HasInitialL2Trace` up to almost-everywhere equality on `AddCircle L`. -/
theorem HasInitialL2Trace.ae_eq {L T : ℝ} [Fact (0 < L)]
    {v₁ v₂ : ℝ → AddCircle L → ℝ} {v₀ w₀ : AddCircle L → ℝ} (hT : 0 < T)
    (h₁₂ : Function.uncurry v₁ =ᵐ[(volume.restrict (Ioo 0 T)).prod volume] Function.uncurry v₂)
    (hv₁ : HasInitialL2Trace L v₁ v₀) (hv₂ : HasInitialL2Trace L v₂ w₀) :
    v₀ =ᵐ[volume] w₀ := by
  have := nhdsWithin_zero_Ioi_inf_ae_neBot
  have hae_t : ∀ᵐ t ∂volume, t ∈ Ioo 0 T → v₁ t =ᵐ[volume] v₂ t :=
    (ae_restrict_iff' measurableSet_Ioo).1 (Measure.ae_ae_of_ae_prod h₁₂)
  have hev_eq : toSliceL2 v₁ =ᶠ[nhdsWithin 0 (Ioi 0) ⊓ ae volume] toSliceL2 v₂ := by
    filter_upwards [Filter.mem_inf_of_left (Ioo_mem_nhdsGT hT),
      Filter.mem_inf_of_left (hasInitialL2Trace_iff.1 hv₁).2.1,
      Filter.mem_inf_of_left (hasInitialL2Trace_iff.1 hv₂).2.1,
      Filter.mem_inf_of_right hae_t] with t htIoo hm1 hm2 h12
    exact Lp.ext ((toSliceL2_coeFn_ae_of_memLp hm1).trans
      ((h12 htIoo).trans (toSliceL2_coeFn_ae_of_memLp hm2).symm))
  have ht1 : Tendsto (toSliceL2 v₁) (nhdsWithin (0 : ℝ) (Ioi 0) ⊓ ae volume)
      (nhds ((hasInitialL2Trace_iff.1 hv₁).1.toLp v₀)) :=
    (tendsto_toSliceL2_of_hasInitialL2Trace hv₁).mono_left inf_le_left
  have ht2 : Tendsto (toSliceL2 v₂) (nhdsWithin (0 : ℝ) (Ioi 0) ⊓ ae volume)
      (nhds ((hasInitialL2Trace_iff.1 hv₂).1.toLp w₀)) :=
    (tendsto_toSliceL2_of_hasInitialL2Trace hv₂).mono_left inf_le_left
  have heq := tendsto_nhds_unique (ht1.congr' hev_eq) ht2
  exact (hasInitialL2Trace_iff.1 hv₁).1.coeFn_toLp.symm.trans
    (heq ▸ (hasInitialL2Trace_iff.1 hv₂).1.coeFn_toLp)

/-- The zero function has initial `L^2` trace `0`. -/
theorem hasInitialL2Trace_zero (L : ℝ) [Fact (0 < L)] : HasInitialL2Trace L 0 0 :=
  hasInitialL2Trace_iff.2 ⟨MemLp.zero, .of_forall fun _ ↦ MemLp.zero, by simp⟩

/-- Closure of `HasInitialL2Trace` under addition. -/
theorem HasInitialL2Trace.add {L : ℝ} [Fact (0 < L)] {v w : ℝ → AddCircle L → ℝ}
    {v₀ w₀ : AddCircle L → ℝ} (hv : HasInitialL2Trace L v v₀) (hw : HasInitialL2Trace L w w₀) :
    HasInitialL2Trace L (v + w) (v₀ + w₀) := by
  have hv' := hasInitialL2Trace_iff.1 hv
  have hw' := hasInitialL2Trace_iff.1 hw
  refine hasInitialL2Trace_iff.2
    ⟨hv'.1.add hw'.1, (hv'.2.1.and hw'.2.1).mono fun _ ht ↦ ht.1.add ht.2, ?_⟩
  have hlim : Tendsto (fun t ↦ eLpNorm (v t - v₀) 2 volume + eLpNorm (w t - w₀) 2 volume)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by simpa using hv'.2.2.add hw'.2.2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hv'.2.1, hw'.2.1] with t hvt hwt
  have heq : (v + w) t - (v₀ + w₀) = (v t - v₀) + (w t - w₀) := by ext; simp; ring
  rw [heq]
  exact eLpNorm_add_le one_le_two

/-- Closure of `HasInitialL2Trace` under negation. -/
theorem HasInitialL2Trace.neg {L : ℝ} [Fact (0 < L)] {v : ℝ → AddCircle L → ℝ}
    {v₀ : AddCircle L → ℝ} (hv : HasInitialL2Trace L v v₀) :
    HasInitialL2Trace L (-v) (-v₀) := by
  have hv' := hasInitialL2Trace_iff.1 hv
  refine hasInitialL2Trace_iff.2
    ⟨hv'.1.neg, hv'.2.1.mono fun _ ht ↦ ht.neg, hv'.2.2.congr fun t ↦ ?_⟩
  have heq : (-v) t - (-v₀) = -(v t - v₀) := by ext; simp; ring
  rw [heq, eLpNorm_neg]

/-- Closure of `HasInitialL2Trace` under subtraction. -/
theorem HasInitialL2Trace.sub {L : ℝ} [Fact (0 < L)] {v w : ℝ → AddCircle L → ℝ}
    {v₀ w₀ : AddCircle L → ℝ} (hv : HasInitialL2Trace L v v₀) (hw : HasInitialL2Trace L w w₀) :
    HasInitialL2Trace L (v - w) (v₀ - w₀) := by
  simpa only [sub_eq_add_neg] using hv.add hw.neg

/-- Closure of `HasInitialL2Trace` under scalar multiplication. -/
theorem HasInitialL2Trace.const_smul {L : ℝ} [Fact (0 < L)] (c : ℝ) {v : ℝ → AddCircle L → ℝ}
    {v₀ : AddCircle L → ℝ} (hv : HasInitialL2Trace L v v₀) :
    HasInitialL2Trace L (c • v) (c • v₀) := by
  have hv' := hasInitialL2Trace_iff.1 hv
  refine hasInitialL2Trace_iff.2 ⟨hv'.1.const_smul c, hv'.2.1.mono fun _ ht ↦ ht.const_smul c, ?_⟩
  have hlim : Tendsto (fun t ↦ ‖c‖ₑ * eLpNorm (v t - v₀) 2 volume)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa [mul_zero] using ENNReal.Tendsto.const_mul hv'.2.2 (Or.inr eNorm_ne_top)
  refine hlim.congr fun t ↦ ?_
  have heq : (c • v) t - c • v₀ = c • (v t - v₀) := by ext; simp [mul_sub]
  rw [heq, eLpNorm_const_smul]

/-- Spatial-derivative trace compatibility for a single weak spatial derivative step. -/
theorem ae_eq_space_trace_step {L T : ℝ} [Fact (0 < L)]
    {v vx : ℝ → AddCircle L → ℝ} {v₀ vx₀ vx_tr : AddCircle L → ℝ} (hT : 0 < T)
    (hv : MemLp (Function.uncurry v) 2 ((volume.restrict (Ioo 0 T)).prod volume))
    (hvx : MemLp (Function.uncurry vx) 2 ((volume.restrict (Ioo 0 T)).prod volume))
    (hd_x : HasPeriodicWeakSpaceDeriv L T v vx)
    (hv₀_tr : HasInitialL2Trace L v v₀) (hvx_tr : HasInitialL2Trace L vx vx_tr)
    (hvx₀ : MemLp vx₀ 2 volume) (hd_x₀ : HasPeriodicSpaceWeakDeriv L v₀ vx₀) :
    vx_tr =ᵐ[volume] vx₀ := by
  have hv₀_tr' := hasInitialL2Trace_iff.1 hv₀_tr
  have hvx_tr' := hasInitialL2Trace_iff.1 hvx_tr
  have : IsFiniteMeasure (volume.restrict (periodicInterval L : Set ℝ)) :=
    isFiniteMeasure_periodicInterval L
  rw [← ae_eq_spaceCover_iff]
  have hdiff_loc : LocallyIntegrableOn (spaceCover vx_tr - spaceCover vx₀)
      (Ioo (-L) (2 * L)) volume := by
    have hint : IntegrableOn (spaceCover (vx_tr - vx₀)) (Ioo (-L) (2 * L)) volume := by
      rw [IntegrableOn, ← coe_periodicInterval]
      exact (memLp_spaceCover_iff.2 (hvx_tr'.1.sub hvx₀)).integrable one_le_two
    have hfun : spaceCover (vx_tr - vx₀) = spaceCover vx_tr - spaceCover vx₀ := by
      ext x; simp [spaceCover_apply]
    rw [hfun] at hint
    exact hint.locallyIntegrableOn
  have hae := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hdiff_loc
    fun χ hχ hχc hχs ↦ ?_
  · rw [coe_periodicInterval]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).2 hae] with _ hx
    exact sub_eq_zero.1 hx
  · have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
    have hχc' : Continuous χ := hχ.continuous
    have hχ0 : ∀ x ∉ Ioo (-L) (2 * L), χ x = 0 := fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (hχs h)
    have hχ'0 : ∀ x ∉ Ioo (-L) (2 * L), deriv χ x = 0 := fun x hx ↦
      Function.notMem_support.1 fun h ↦ hx (hχs (support_deriv_subset h))
    set Bχ := (memLp_foldToCircle hχc' hχc).toLp (foldToCircle (L := L) χ)
    set Bχ' := (memLp_foldToCircle (hχ1.continuous_deriv le_rfl) hχc.deriv).toLp
      (foldToCircle (L := L) (deriv χ))
    have hae_t : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        ⟪Bχ', toSliceL2 v t⟫_ℝ + ⟪Bχ, toSliceL2 vx t⟫_ℝ = 0 := by
      have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
        isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
      have hint_pair : IntegrableOn
          (fun t ↦ ⟪Bχ', toSliceL2 v t⟫_ℝ + ⟪Bχ, toSliceL2 vx t⟫_ℝ) (Ioo 0 T) volume :=
        (((memLp_toSliceL2 hv).integrable one_le_two).const_inner Bχ').add
          (((memLp_toSliceL2 hvx).integrable one_le_two).const_inner Bχ)
      refine (ae_restrict_iff' measurableSet_Ioo).2
        (isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hint_pair.locallyIntegrableOn
          fun φ hφ hφc hφs ↦ ?_)
      have hφc' : Continuous φ := hφ.continuous
      have hφ0 : ∀ t ∉ Ioo 0 T, φ t = 0 := fun t ht ↦
        image_eq_zero_of_notMem_tsupport fun h ↦ ht (hφs h)
      let Φ := tensorSlabTest hφ hφc hφs hχ hχc hχs
      have hline_Φ (z : WithLp 2 (ℝ × ℝ)) :
          lineDeriv ℝ (Φ : WithLp 2 (ℝ × ℝ) → ℝ) z spaceDir =
            φ (WithLp.ofLp z).1 * deriv χ (WithLp.ofLp z).2 := by
        have h1 : (fun s : ℝ ↦ (Φ : WithLp 2 (ℝ × ℝ) → ℝ) (z + s • spaceDir)) =
            fun s : ℝ ↦ φ (WithLp.ofLp z).1 * χ ((WithLp.ofLp z).2 + s) := by
          ext s; simp [Φ, tensorSlabTest, spaceDir_def]
        have hd1 : HasDerivAt (fun s : ℝ ↦ φ (WithLp.ofLp z).1 * χ ((WithLp.ofLp z).2 + s))
            (φ (WithLp.ofLp z).1 * deriv χ (WithLp.ofLp z).2) 0 := by
          simpa using (((hχ1.differentiable one_ne_zero _).hasDerivAt.comp (0 : ℝ)
            ((hasDerivAt_id 0).const_add (WithLp.ofLp z).2)).const_mul (φ (WithLp.ofLp z).1))
        rw [lineDeriv, h1]; exact hd1.deriv
      have hweak := hd_x.integral_lineDeriv_smul_eq_neg_integral_smul Φ
      have hL_eq : (∫ z, lineDeriv ℝ (Φ : WithLp 2 (ℝ × ℝ) → ℝ) z spaceDir •
          spacetimeCover v z) =
          ∫ t in Ioo 0 T, φ t * ⟪Bχ', toSliceL2 v t⟫_ℝ := by
        simp_rw [hline_Φ, smul_eq_mul]
        exact integral_tensorSlab_eq hv hφc' hφc hφ0
          (hχ1.continuous_deriv le_rfl) hχc.deriv hχ'0
      have hR_eq : (∫ z, (Φ : WithLp 2 (ℝ × ℝ) → ℝ) z • spacetimeCover vx z) =
          ∫ t in Ioo 0 T, φ t * ⟪Bχ, toSliceL2 vx t⟫_ℝ := by
        have hfun : (fun z : WithLp 2 (ℝ × ℝ) ↦
            (Φ : WithLp 2 (ℝ × ℝ) → ℝ) z • spacetimeCover vx z) =
            fun z ↦ (φ (WithLp.ofLp z).1 * χ (WithLp.ofLp z).2) * spacetimeCover vx z := by
          ext z; simp [Φ, tensorSlabTest]
        rw [hfun]
        exact integral_tensorSlab_eq hvx hφc' hφc hφ0 hχc' hχc hχ0
      rw [hL_eq, hR_eq] at hweak
      obtain ⟨Cφ, hCφ⟩ := hφc'.bounded_above_of_compact_support hφc
      have hsupp : (∫ t, φ t • (⟪Bχ', toSliceL2 v t⟫_ℝ + ⟪Bχ, toSliceL2 vx t⟫_ℝ)) =
          ∫ t in Ioo 0 T,
            (φ t * ⟪Bχ', toSliceL2 v t⟫_ℝ + φ t * ⟪Bχ, toSliceL2 vx t⟫_ℝ) := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by simp [hφ0 t ht]]
        exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by simp [mul_add]
      rw [hsupp, integral_add
        ((((memLp_toSliceL2 hv).integrable one_le_two).const_inner Bχ').bdd_mul
          hφc'.aestronglyMeasurable.restrict (.of_forall hCφ))
        ((((memLp_toSliceL2 hvx).integrable one_le_two).const_inner Bχ).bdd_mul
          hφc'.aestronglyMeasurable.restrict (.of_forall hCφ))]
      linarith [hweak]
    have := nhdsWithin_zero_Ioi_inf_ae_neBot
    have hlim_sum : ⟪Bχ', hv₀_tr'.1.toLp v₀⟫_ℝ + ⟪Bχ, hvx_tr'.1.toLp vx_tr⟫_ℝ = 0 := by
      have ht_sum : Tendsto (fun t ↦ ⟪Bχ', toSliceL2 v t⟫_ℝ + ⟪Bχ, toSliceL2 vx t⟫_ℝ)
          (nhdsWithin 0 (Ioi 0))
          (nhds (⟪Bχ', hv₀_tr'.1.toLp v₀⟫_ℝ + ⟪Bχ, hvx_tr'.1.toLp vx_tr⟫_ℝ)) :=
        (Filter.Tendsto.inner tendsto_const_nhds
          (tendsto_toSliceL2_of_hasInitialL2Trace hv₀_tr)).add
          (Filter.Tendsto.inner tendsto_const_nhds
            (tendsto_toSliceL2_of_hasInitialL2Trace hvx_tr))
      have hev0 : (fun t ↦ ⟪Bχ', toSliceL2 v t⟫_ℝ + ⟪Bχ, toSliceL2 vx t⟫_ℝ) =ᶠ[
          nhdsWithin 0 (Ioi 0) ⊓ ae volume] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Filter.mem_inf_of_left (Ioo_mem_nhdsGT hT),
          Filter.mem_inf_of_right ((ae_restrict_iff' measurableSet_Ioo).1 hae_t)]
          with t htIoo ht0 using ht0 htIoo
      exact tendsto_nhds_unique (ht_sum.mono_left inf_le_left)
        (tendsto_const_nhds.congr' hev0.symm)
    have hibp₀ : ⟪Bχ', hv₀_tr'.1.toLp v₀⟫_ℝ + ⟪Bχ, hvx₀.toLp vx₀⟫_ℝ = 0 := by
      let χT : 𝓓(periodicInterval L, ℝ) := ⟨χ, hχ, hχc, by simpa [coe_periodicInterval] using hχs⟩
      have hweak0 := hd_x₀.integral_lineDeriv_smul_eq_neg_integral_smul χT
      have hl1 : (∫ x, lineDeriv ℝ (χT : ℝ → ℝ) x 1 • spaceCover v₀ x) =
          ∫ x in periodicInterval L, deriv χ x * spaceCover v₀ x := by
        symm
        rw [coe_periodicInterval]
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [hχ'0 x hx]]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        have hd_line : lineDeriv ℝ (χT : ℝ → ℝ) x 1 = deriv χ x := by simp [χT]
        change deriv χ x * spaceCover v₀ x = lineDeriv ℝ (χT : ℝ → ℝ) x 1 • spaceCover v₀ x
        rw [hd_line, smul_eq_mul]
      have hl2 : (∫ x, (χT : ℝ → ℝ) x • spaceCover vx₀ x) =
          ∫ x in periodicInterval L, χ x * spaceCover vx₀ x := by
        rw [coe_periodicInterval]
        exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          simp [χT, hχ0 x hx]).symm
      rw [hl1, hl2,
        integral_periodicInterval_mul_spaceCover_eq_inner (hχ1.continuous_deriv le_rfl)
          hχc.deriv hv₀_tr'.1,
        integral_periodicInterval_mul_spaceCover_eq_inner hχc' hχc hvx₀] at hweak0
      linarith [hweak0]
    obtain ⟨C, hC⟩ := hχc'.bounded_above_of_compact_support hχc
    have hsupp_diff : (∫ x, χ x • (spaceCover vx_tr - spaceCover vx₀) x) =
        (∫ x in periodicInterval L, χ x * spaceCover vx_tr x) -
          ∫ x in periodicInterval L, χ x * spaceCover vx₀ x := by
      have hsub : (fun x ↦ χ x • (spaceCover vx_tr - spaceCover vx₀) x) =
          fun x ↦ χ x * spaceCover vx_tr x - χ x * spaceCover vx₀ x := by
        ext x; simp [mul_sub]
      rw [hsub, ← setIntegral_eq_integral_of_forall_compl_eq_zero
          (s := (periodicInterval L : Set ℝ)) fun x hx ↦ by
            rw [SetLike.mem_coe, mem_periodicInterval] at hx; simp [hχ0 x hx],
        integral_sub
          (((memLp_spaceCover_iff.2 hvx_tr'.1).integrable one_le_two).bdd_mul
            hχc'.aestronglyMeasurable.restrict (.of_forall hC))
          (((memLp_spaceCover_iff.2 hvx₀).integrable one_le_two).bdd_mul
            hχc'.aestronglyMeasurable.restrict (.of_forall hC))]
    rw [hsupp_diff,
      integral_periodicInterval_mul_spaceCover_eq_inner hχc' hχc hvx_tr'.1,
      integral_periodicInterval_mul_spaceCover_eq_inner hχc' hχc hvx₀]
    linarith [hlim_sum, hibp₀]


end Papers.arxiv_2508_04112

end
