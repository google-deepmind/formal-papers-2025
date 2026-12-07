module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chloe Ngo, Christian Parkinson, Weinan
   Wang, "Optimal Control of an SIR Model with Noncompliance as a Social Contagion",
   arXiv:2509.09075 (v3), https://arxiv.org/abs/2509.09075. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import PaperLib.Analysis.ODE.Compartmental
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Behavioral SIR Compartmental Model and Admissible Control Box

Core vector-field definitions, regularity, inward-pointing boundary geometry, and admissible
control box for Section 2 (`\label{sec:OurModel}`) of Ngo, Parkinson, and Wang, *Optimal Control
of an SIR Model with Noncompliance as a Social Contagion* (`arXiv:2509.09075v3`).

We formalize the classical three-compartment SIR vector field (`\eqref{eq:basicSIR}`), the
six-compartment behavioral SIR vector field with social contagion of noncompliance and four
policy-maker controls $(\alpha, \eta, \mu, \nu)$ (`\eqref{eq:SIRwithCompliance}`), inward-pointing
boundary behavior on $\mathbb{R}^6_{\ge 0}$, Lipschitz and boundedness estimates on bounded boxes,
and the compact box of admissible control actions $U_{\mathrm{ad}}$ (`\eqref{eq:controlSet}`) with
its $L^\infty([0, T]; U_{\mathrm{ad}})$ measurability predicate.

## Main declarations

* `Papers.«arxiv-2509.09075».basicSIRDrift`: classical SIR drift `\eqref{eq:basicSIR}`.
* `Papers.«arxiv-2509.09075».noncompliantPop`, `Papers.«arxiv-2509.09075».totalPop`,
  `Papers.«arxiv-2509.09075».totalPopCLM`: noncompliant population $N^* = S^* + I^* + R^*$ and
  total population $N_{\mathrm{total}} = S + I + R + S^* + I^* + R^*$.
* `Papers.«arxiv-2509.09075».behavioralSIRDrift`: six-compartment controlled behavioral SIR
  drift `\eqref{eq:SIRwithCompliance}`.
* `Papers.«arxiv-2509.09075».behavioralSIRDrift_inward`: inward-pointing drift on the boundary
  of $\mathbb{R}^6_{\ge 0}$ (`\frac{dX}{dt}|_{X=0} \ge 0`).
* `Papers.«arxiv-2509.09075».admissibleControlBox`,
  `Papers.«arxiv-2509.09075».IsMeasurableAdmissibleControl`: pointwise admissible control box
  $U_{\mathrm{ad}}$ and $L^\infty([0, T]; U_{\mathrm{ad}})$ admissibility predicate.

## Source correspondence

* `Revised_Manuscript1_clean.tex`,
  Section 2 (`\label{sec:OurModel}`):
  * `\eqref{eq:basicSIR}` (lines 218–224): `basicSIRDrift`.
  * `\eqref{eq:SIRwithCompliance}` (lines 225–233) and boundary sign (line 251):
    `behavioralSIRDrift`, `noncompliantPop`, `totalPop`, `behavioralSIRDrift_inward`.
  * `\eqref{eq:controlSet}` (lines 243, 322): `admissibleControlBox`,
    `IsMeasurableAdmissibleControl`.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2509_09075

/-! ### 1. Classical and Behavioral SIR Vector Fields -/

/-- Classical Kermack–McKendrick SIR drift with demography (`\eqref{eq:basicSIR}`), acting on
`y = (S, I, R) : EuclideanSpace ℝ (Fin 3)` with birth rate `b`, natural death rate `δ`,
transmission rate `β`, and recovery rate `γ`. -/
noncomputable def basicSIRDrift (b δ β γ : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![b - β * y 0 * y 1 - δ * y 0,
    β * y 0 * y 1 - (γ + δ) * y 1,
    γ * y 1 - δ * y 2]

theorem basicSIRDrift_def (b δ β γ : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    basicSIRDrift b δ β γ y =
      WithLp.toLp 2 ![b - β * y 0 * y 1 - δ * y 0,
        β * y 0 * y 1 - (γ + δ) * y 1,
        γ * y 1 - δ * y 2] := by rfl

@[simp] theorem basicSIRDrift_apply_zero (b δ β γ : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    basicSIRDrift b δ β γ y 0 = b - β * y 0 * y 1 - δ * y 0 := by rfl

@[simp] theorem basicSIRDrift_apply_one (b δ β γ : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    basicSIRDrift b δ β γ y 1 = β * y 0 * y 1 - (γ + δ) * y 1 := by rfl

@[simp] theorem basicSIRDrift_apply_two (b δ β γ : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    basicSIRDrift b δ β γ y 2 = γ * y 1 - δ * y 2 := by rfl

/-- Total noncompliant subpopulation $N^* = S^* + I^* + R^*$ for a six-compartment state
`x = (S, I, R, S^*, I^*, R^*) : EuclideanSpace ℝ (Fin 6)`. -/
def noncompliantPop (x : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  x 3 + x 4 + x 5

theorem noncompliantPop_def (x : EuclideanSpace ℝ (Fin 6)) :
    noncompliantPop x = x 3 + x 4 + x 5 := by rfl

@[simp] theorem noncompliantPop_zero : noncompliantPop 0 = 0 := by
  simp [noncompliantPop]

theorem noncompliantPop_nonneg {x : EuclideanSpace ℝ (Fin 6)}
    (hx : x ∈ ODE.nonnegOrthant (Fin 6)) : 0 ≤ noncompliantPop x :=
  add_nonneg (add_nonneg (hx 3) (hx 4)) (hx 5)

/-- Total population $N_{\mathrm{total}} = S + I + R + S^* + I^* + R^*$ across all six
compartments. -/
def totalPop (x : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  ∑ i : Fin 6, x i

theorem totalPop_def (x : EuclideanSpace ℝ (Fin 6)) :
    totalPop x = ∑ i : Fin 6, x i := by rfl

theorem totalPop_eq_sum_coords (x : EuclideanSpace ℝ (Fin 6)) :
    totalPop x = x 0 + x 1 + x 2 + x 3 + x 4 + x 5 := by
  simp only [totalPop, Fin.sum_univ_six]

/-- `totalPop` bundled as a continuous linear functional on `EuclideanSpace ℝ (Fin 6)`. -/
noncomputable def totalPopCLM : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ :=
  ∑ i : Fin 6, EuclideanSpace.proj i

theorem totalPopCLM_def :
    totalPopCLM = ∑ i : Fin 6, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ) := by
  rfl

@[simp] theorem totalPopCLM_apply (x : EuclideanSpace ℝ (Fin 6)) :
    totalPopCLM x = totalPop x := by
  simp [totalPopCLM, totalPop]

theorem continuous_totalPop : Continuous totalPop := by
  have heq : totalPop = ⇑totalPopCLM := funext fun x ↦ (totalPopCLM_apply x).symm
  exact heq ▸ totalPopCLM.continuous

theorem continuous_noncompliantPop : Continuous noncompliantPop := by
  unfold noncompliantPop
  exact (((EuclideanSpace.proj 3).continuous.add (EuclideanSpace.proj 4).continuous).add
    (EuclideanSpace.proj 5).continuous)

@[simp] theorem totalPop_zero : totalPop 0 = 0 := by
  simp [totalPop]

theorem totalPop_add (x y : EuclideanSpace ℝ (Fin 6)) :
    totalPop (x + y) = totalPop x + totalPop y := by
  simp [totalPop, Finset.sum_add_distrib]

theorem totalPop_nonneg {x : EuclideanSpace ℝ (Fin 6)}
    (hx : x ∈ ODE.nonnegOrthant (Fin 6)) : 0 ≤ totalPop x :=
  Finset.sum_nonneg fun i _ ↦ hx i

theorem coord_le_totalPop {x : EuclideanSpace ℝ (Fin 6)}
    (hx : x ∈ ODE.nonnegOrthant (Fin 6)) (i : Fin 6) : x i ≤ totalPop x :=
  Finset.single_le_sum (fun j _ ↦ hx j) (Finset.mem_univ i)

theorem norm_le_totalPop {x : EuclideanSpace ℝ (Fin 6)}
    (hx : x ∈ ODE.nonnegOrthant (Fin 6)) : ‖x‖ ≤ totalPop x :=
  ODE.norm_le_of_mem_massSimplex (totalPop_nonneg hx) ⟨hx, rfl⟩

/-- Six-compartment behavioral SIR drift with noncompliance as a social contagion
(`\eqref{eq:SIRwithCompliance}`), acting on state
`x = (S, I, R, S^*, I^*, R^*) : EuclideanSpace ℝ (Fin 6)` and control
`u = (α, η, μ, ν) : EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def behavioralSIRDrift (b δ β γ ξ μStar : ℝ)
    (x : EuclideanSpace ℝ (Fin 6)) (u : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 6) :=
  let α := u 0
  let η := u 1
  let μ := u 2
  let ν := u 3
  let nStar := noncompliantPop x
  let infForce := (1 - α) * x 1 + x 4
  WithLp.toLp 2 ![
    (1 - ξ) * b - β * (1 - α) * x 0 * infForce - (μStar - μ) * x 0 * nStar + ν * x 3 - δ * x 0,
    β * (1 - α) * x 0 * infForce - (γ + η) * x 1 - (μStar - μ) * x 1 * nStar + ν * x 4 - δ * x 1,
    (γ + η) * x 1 - (μStar - μ) * x 2 * nStar + ν * x 5 - δ * x 2,
    ξ * b - β * x 3 * infForce + (μStar - μ) * x 0 * nStar - ν * x 3 - δ * x 3,
    β * x 3 * infForce - γ * x 4 + (μStar - μ) * x 1 * nStar - ν * x 4 - δ * x 4,
    γ * x 4 + (μStar - μ) * x 2 * nStar - ν * x 5 - δ * x 5]

theorem behavioralSIRDrift_def (b δ β γ ξ μStar : ℝ)
    (x : EuclideanSpace ℝ (Fin 6)) (u : EuclideanSpace ℝ (Fin 4)) :
    behavioralSIRDrift b δ β γ ξ μStar x u =
      WithLp.toLp 2 ![
        (1 - ξ) * b - β * (1 - u 0) * x 0 * ((1 - u 0) * x 1 + x 4) -
          (μStar - u 2) * x 0 * noncompliantPop x + u 3 * x 3 - δ * x 0,
        β * (1 - u 0) * x 0 * ((1 - u 0) * x 1 + x 4) - (γ + u 1) * x 1 -
          (μStar - u 2) * x 1 * noncompliantPop x + u 3 * x 4 - δ * x 1,
        (γ + u 1) * x 1 - (μStar - u 2) * x 2 * noncompliantPop x + u 3 * x 5 - δ * x 2,
        ξ * b - β * x 3 * ((1 - u 0) * x 1 + x 4) +
          (μStar - u 2) * x 0 * noncompliantPop x - u 3 * x 3 - δ * x 3,
        β * x 3 * ((1 - u 0) * x 1 + x 4) - γ * x 4 +
          (μStar - u 2) * x 1 * noncompliantPop x - u 3 * x 4 - δ * x 4,
        γ * x 4 + (μStar - u 2) * x 2 * noncompliantPop x - u 3 * x 5 - δ * x 5] := by rfl

@[simp] theorem behavioralSIRDrift_apply_0 (b δ β γ ξ μStar : ℝ)
    (x : EuclideanSpace ℝ (Fin 6)) (u : EuclideanSpace ℝ (Fin 4)) :
    behavioralSIRDrift b δ β γ ξ μStar x u 0 =
      (1 - ξ) * b - β * (1 - u 0) * x 0 * ((1 - u 0) * x 1 + x 4) -
        (μStar - u 2) * x 0 * noncompliantPop x + u 3 * x 3 - δ * x 0 := by rfl

@[simp] theorem behavioralSIRDrift_apply_1 (b δ β γ ξ μStar : ℝ)
    (x : EuclideanSpace ℝ (Fin 6)) (u : EuclideanSpace ℝ (Fin 4)) :
    behavioralSIRDrift b δ β γ ξ μStar x u 1 =
      β * (1 - u 0) * x 0 * ((1 - u 0) * x 1 + x 4) - (γ + u 1) * x 1 -
        (μStar - u 2) * x 1 * noncompliantPop x + u 3 * x 4 - δ * x 1 := by rfl

@[simp] theorem behavioralSIRDrift_apply_2 (b δ β γ ξ μStar : ℝ)
    (x : EuclideanSpace ℝ (Fin 6)) (u : EuclideanSpace ℝ (Fin 4)) :
    behavioralSIRDrift b δ β γ ξ μStar x u 2 =
      (γ + u 1) * x 1 - (μStar - u 2) * x 2 * noncompliantPop x + u 3 * x 5 - δ * x 2 := by rfl

@[simp] theorem behavioralSIRDrift_apply_3 (b δ β γ ξ μStar : ℝ)
    (x : EuclideanSpace ℝ (Fin 6)) (u : EuclideanSpace ℝ (Fin 4)) :
    behavioralSIRDrift b δ β γ ξ μStar x u 3 =
      ξ * b - β * x 3 * ((1 - u 0) * x 1 + x 4) +
        (μStar - u 2) * x 0 * noncompliantPop x - u 3 * x 3 - δ * x 3 := by rfl

@[simp] theorem behavioralSIRDrift_apply_4 (b δ β γ ξ μStar : ℝ)
    (x : EuclideanSpace ℝ (Fin 6)) (u : EuclideanSpace ℝ (Fin 4)) :
    behavioralSIRDrift b δ β γ ξ μStar x u 4 =
      β * x 3 * ((1 - u 0) * x 1 + x 4) - γ * x 4 +
        (μStar - u 2) * x 1 * noncompliantPop x - u 3 * x 4 - δ * x 4 := by rfl

@[simp] theorem behavioralSIRDrift_apply_5 (b δ β γ ξ μStar : ℝ)
    (x : EuclideanSpace ℝ (Fin 6)) (u : EuclideanSpace ℝ (Fin 4)) :
    behavioralSIRDrift b δ β γ ξ μStar x u 5 =
      γ * x 4 + (μStar - u 2) * x 2 * noncompliantPop x - u 3 * x 5 - δ * x 5 := by rfl

/-- Summing all six equations of `\eqref{eq:SIRwithCompliance}` cancels all infection, recovery,
and behavioral contagion terms, yielding $N_{\mathrm{total}}' = b - \delta N_{\mathrm{total}}$
(`\eqref{eq:TOTALPOP}`). -/
@[simp] theorem totalPop_behavioralSIRDrift (b δ β γ ξ μStar : ℝ)
    (x : EuclideanSpace ℝ (Fin 6)) (u : EuclideanSpace ℝ (Fin 4)) :
    totalPop (behavioralSIRDrift b δ β γ ξ μStar x u) = b - δ * totalPop x := by
  simp only [totalPop_eq_sum_coords, behavioralSIRDrift_apply_0, behavioralSIRDrift_apply_1,
    behavioralSIRDrift_apply_2, behavioralSIRDrift_apply_3, behavioralSIRDrift_apply_4,
    behavioralSIRDrift_apply_5]
  ring

/-- The behavioral SIR drift is $C^\infty$ jointly in the state `x` and control `u`. -/
theorem contDiff_behavioralSIRDrift (b δ β γ ξ μStar : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n
      (fun p : EuclideanSpace ℝ (Fin 6) × EuclideanSpace ℝ (Fin 4) ↦
        behavioralSIRDrift b δ β γ ξ μStar p.1 p.2) := by
  let e := (EuclideanSpace.equiv (Fin 6) ℝ).symm
  have heq : (fun p : EuclideanSpace ℝ (Fin 6) × EuclideanSpace ℝ (Fin 4) ↦
      behavioralSIRDrift b δ β γ ξ μStar p.1 p.2) =
      fun p ↦ e (fun i ↦ behavioralSIRDrift b δ β γ ξ μStar p.1 p.2 i) := by
    ext p i; rfl
  rw [heq]
  refine e.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  have hx (j : Fin 6) : ContDiff ℝ n (fun p : EuclideanSpace ℝ (Fin 6) ×
      EuclideanSpace ℝ (Fin 4) ↦ p.1 j) :=
    ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ).contDiff).comp contDiff_fst
  have hu (j : Fin 4) : ContDiff ℝ n (fun p : EuclideanSpace ℝ (Fin 6) ×
      EuclideanSpace ℝ (Fin 4) ↦ p.2 j) :=
    ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff).comp contDiff_snd
  have hnStar : ContDiff ℝ n (fun p : EuclideanSpace ℝ (Fin 6) ×
      EuclideanSpace ℝ (Fin 4) ↦ noncompliantPop p.1) :=
    ((hx 3).add (hx 4)).add (hx 5)
  fin_cases i
  · simp only [Fin.zero_eta, behavioralSIRDrift_apply_0]; fun_prop
  · simp only [Fin.mk_one, behavioralSIRDrift_apply_1]; fun_prop
  · simp only [Fin.reduceFinMk, behavioralSIRDrift_apply_2]; fun_prop
  · simp only [Fin.reduceFinMk, behavioralSIRDrift_apply_3]; fun_prop
  · simp only [Fin.reduceFinMk, behavioralSIRDrift_apply_4]; fun_prop
  · simp only [Fin.reduceFinMk, behavioralSIRDrift_apply_5]; fun_prop

theorem continuous_behavioralSIRDrift (b δ β γ ξ μStar : ℝ) :
    Continuous
      (fun p : EuclideanSpace ℝ (Fin 6) × EuclideanSpace ℝ (Fin 4) ↦
        behavioralSIRDrift b δ β γ ξ μStar p.1 p.2) :=
  (contDiff_behavioralSIRDrift b δ β γ ξ μStar (n := (1 : ℕ))).continuous

/-- Coordinatewise `AEStronglyMeasurable` preservation for `behavioralSIRDrift` without product
second-countability synthesis overhead. -/
theorem aestronglyMeasurable_behavioralSIRDrift (b δ β γ ξ μStar : ℝ)
    {μm : Measure ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 6)} {u : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hx : AEStronglyMeasurable x μm) (hu : AEStronglyMeasurable u μm) :
    AEStronglyMeasurable (fun t ↦ behavioralSIRDrift b δ β γ ξ μStar (x t) (u t)) μm := by
  have heq : (fun t ↦ behavioralSIRDrift b δ β γ ξ μStar (x t) (u t)) =
      fun t ↦ ∑ i : Fin 6,
        (behavioralSIRDrift b δ β γ ξ μStar (x t) (u t) i) • EuclideanSpace.single i (1 : ℝ) := by
    ext t j
    simp [EuclideanSpace.single, Pi.single_apply]
  rw [heq]
  refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
  refine AEStronglyMeasurable.smul_const ?_ (EuclideanSpace.single i (1 : ℝ))
  have hxc (j : Fin 6) : AEStronglyMeasurable (fun t ↦ x t j) μm :=
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable
      hx
  have huc (j : Fin 4) : AEStronglyMeasurable (fun t ↦ u t j) μm :=
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable
      hu
  have hnS : AEStronglyMeasurable (fun t ↦ noncompliantPop (x t)) μm :=
    ((hxc 3).add (hxc 4)).add (hxc 5)
  have h1α : AEStronglyMeasurable (fun t ↦ 1 - u t 0) μm :=
    aestronglyMeasurable_const.sub (huc 0)
  have hμd : AEStronglyMeasurable (fun t ↦ μStar - u t 2) μm :=
    aestronglyMeasurable_const.sub (huc 2)
  have hinf : AEStronglyMeasurable (fun t ↦ (1 - u t 0) * x t 1 + x t 4) μm :=
    (h1α.mul (hxc 1)).add (hxc 4)
  fin_cases i
  · simp only [Fin.zero_eta, behavioralSIRDrift_apply_0]
    exact (((aestronglyMeasurable_const.sub
      (((aestronglyMeasurable_const.mul h1α).mul (hxc 0)).mul hinf)).sub
      ((hμd.mul (hxc 0)).mul hnS)).add ((huc 3).mul (hxc 3))).sub
      (aestronglyMeasurable_const.mul (hxc 0))
  · simp only [Fin.mk_one, behavioralSIRDrift_apply_1]
    exact ((((((aestronglyMeasurable_const.mul h1α).mul (hxc 0)).mul hinf).sub
      ((aestronglyMeasurable_const.add (huc 1)).mul (hxc 1))).sub
      ((hμd.mul (hxc 1)).mul hnS)).add ((huc 3).mul (hxc 4))).sub
      (aestronglyMeasurable_const.mul (hxc 1))
  · simp only [Fin.reduceFinMk, behavioralSIRDrift_apply_2]
    exact ((((aestronglyMeasurable_const.add (huc 1)).mul (hxc 1)).sub
      ((hμd.mul (hxc 2)).mul hnS)).add ((huc 3).mul (hxc 5))).sub
      (aestronglyMeasurable_const.mul (hxc 2))
  · simp only [Fin.reduceFinMk, behavioralSIRDrift_apply_3]
    exact (((aestronglyMeasurable_const.sub
      ((aestronglyMeasurable_const.mul (hxc 3)).mul hinf)).add
      ((hμd.mul (hxc 0)).mul hnS)).sub ((huc 3).mul (hxc 3))).sub
      (aestronglyMeasurable_const.mul (hxc 3))
  · simp only [Fin.reduceFinMk, behavioralSIRDrift_apply_4]
    exact ((((((aestronglyMeasurable_const.mul (hxc 3)).mul hinf).sub
      (aestronglyMeasurable_const.mul (hxc 4))).add
      ((hμd.mul (hxc 1)).mul hnS)).sub ((huc 3).mul (hxc 4)))).sub
      (aestronglyMeasurable_const.mul (hxc 4))
  · simp only [Fin.reduceFinMk, behavioralSIRDrift_apply_5]
    exact ((((aestronglyMeasurable_const.mul (hxc 4)).add
      ((hμd.mul (hxc 2)).mul hnS)).sub ((huc 3).mul (hxc 5)))).sub
      (aestronglyMeasurable_const.mul (hxc 5))

/-! ### 2. Admissible Control Box $U_{\mathrm{ad}}$ and Measurable Controls -/

/-- The compact hyperrectangle of admissible control values
$U_{\mathrm{ad}} = [0, \overline{\alpha}] \times [0, \overline{\eta}] \times [0, \overline{\mu}]
\times [0, \overline{\nu}]$ (`\eqref{eq:controlSet}`). -/
def admissibleControlBox (αMax ηMax μMax νMax : ℝ) : Set (EuclideanSpace ℝ (Fin 4)) :=
  {u | u 0 ∈ Icc 0 αMax ∧ u 1 ∈ Icc 0 ηMax ∧ u 2 ∈ Icc 0 μMax ∧ u 3 ∈ Icc 0 νMax}

theorem admissibleControlBox_def (αMax ηMax μMax νMax : ℝ) :
    admissibleControlBox αMax ηMax μMax νMax =
      {u | u 0 ∈ Icc 0 αMax ∧ u 1 ∈ Icc 0 ηMax ∧ u 2 ∈ Icc 0 μMax ∧ u 3 ∈ Icc 0 νMax} := by rfl

@[simp, grind =] theorem mem_admissibleControlBox_iff {αMax ηMax μMax νMax : ℝ}
    {u : EuclideanSpace ℝ (Fin 4)} :
    u ∈ admissibleControlBox αMax ηMax μMax νMax ↔
      u 0 ∈ Icc 0 αMax ∧ u 1 ∈ Icc 0 ηMax ∧ u 2 ∈ Icc 0 μMax ∧ u 3 ∈ Icc 0 νMax := by rfl

theorem zero_mem_admissibleControlBox {αMax ηMax μMax νMax : ℝ}
    (hα : 0 ≤ αMax) (hη : 0 ≤ ηMax) (hμ : 0 ≤ μMax) (hν : 0 ≤ νMax) :
    (0 : EuclideanSpace ℝ (Fin 4)) ∈ admissibleControlBox αMax ηMax μMax νMax :=
  ⟨⟨le_rfl, hα⟩, ⟨le_rfl, hη⟩, ⟨le_rfl, hμ⟩, ⟨le_rfl, hν⟩⟩

theorem convex_admissibleControlBox (αMax ηMax μMax νMax : ℝ) :
    Convex ℝ (admissibleControlBox αMax ηMax μMax νMax) := by
  intro u hu v hv a b ha hb hab
  exact ⟨convex_Icc 0 αMax hu.1 hv.1 ha hb hab,
    convex_Icc 0 ηMax hu.2.1 hv.2.1 ha hb hab,
    convex_Icc 0 μMax hu.2.2.1 hv.2.2.1 ha hb hab,
    convex_Icc 0 νMax hu.2.2.2 hv.2.2.2 ha hb hab⟩

theorem isClosed_admissibleControlBox (αMax ηMax μMax νMax : ℝ) :
    IsClosed (admissibleControlBox αMax ηMax μMax νMax) := by
  have h0 : IsClosed {u : EuclideanSpace ℝ (Fin 4) | u 0 ∈ Icc 0 αMax} :=
    isClosed_Icc.preimage (EuclideanSpace.proj 0).continuous
  have h1 : IsClosed {u : EuclideanSpace ℝ (Fin 4) | u 1 ∈ Icc 0 ηMax} :=
    isClosed_Icc.preimage (EuclideanSpace.proj 1).continuous
  have h2 : IsClosed {u : EuclideanSpace ℝ (Fin 4) | u 2 ∈ Icc 0 μMax} :=
    isClosed_Icc.preimage (EuclideanSpace.proj 2).continuous
  have h3 : IsClosed {u : EuclideanSpace ℝ (Fin 4) | u 3 ∈ Icc 0 νMax} :=
    isClosed_Icc.preimage (EuclideanSpace.proj 3).continuous
  exact h0.inter (h1.inter (h2.inter h3))

theorem norm_le_of_mem_admissibleControlBox {αMax ηMax μMax νMax : ℝ}
    {u : EuclideanSpace ℝ (Fin 4)}
    (hu : u ∈ admissibleControlBox αMax ηMax μMax νMax) :
    ‖u‖ ≤ αMax + ηMax + μMax + νMax := by
  have h0 : 0 ≤ αMax := hu.1.1.trans hu.1.2
  have h1 : 0 ≤ ηMax := hu.2.1.1.trans hu.2.1.2
  have h2 : 0 ≤ μMax := hu.2.2.1.1.trans hu.2.2.1.2
  have h3 : 0 ≤ νMax := hu.2.2.2.1.trans hu.2.2.2.2
  have hsum : 0 ≤ αMax + ηMax + μMax + νMax := by linarith
  rw [← sq_le_sq₀ (norm_nonneg u) hsum, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  have hs0 : (u 0) ^ 2 ≤ αMax ^ 2 := by nlinarith [hu.1.1, hu.1.2]
  have hs1 : (u 1) ^ 2 ≤ ηMax ^ 2 := by nlinarith [hu.2.1.1, hu.2.1.2]
  have hs2 : (u 2) ^ 2 ≤ μMax ^ 2 := by nlinarith [hu.2.2.1.1, hu.2.2.1.2]
  have hs3 : (u 3) ^ 2 ≤ νMax ^ 2 := by nlinarith [hu.2.2.2.1, hu.2.2.2.2]
  nlinarith

theorem isCompact_admissibleControlBox (αMax ηMax μMax νMax : ℝ) :
    IsCompact (admissibleControlBox αMax ηMax μMax νMax) := by
  refine isCompact_of_isClosed_isBounded (isClosed_admissibleControlBox αMax ηMax μMax νMax) ?_
  refine isBounded_iff_forall_norm_le.mpr ⟨max 0 (αMax + ηMax + μMax + νMax), fun u hu ↦ ?_⟩
  exact (norm_le_of_mem_admissibleControlBox hu).trans (le_max_right _ _)

/-- Coordinatewise clamping onto `admissibleControlBox αMax ηMax μMax νMax`. -/
noncomputable def clampControl {αMax ηMax μMax νMax : ℝ}
    (hα : 0 ≤ αMax) (hη : 0 ≤ ηMax) (hμ : 0 ≤ μMax) (hν : 0 ≤ νMax)
    (u : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![
    (Set.projIcc 0 αMax hα (u 0) : ℝ),
    (Set.projIcc 0 ηMax hη (u 1) : ℝ),
    (Set.projIcc 0 μMax hμ (u 2) : ℝ),
    (Set.projIcc 0 νMax hν (u 3) : ℝ)]

theorem clampControl_def {αMax ηMax μMax νMax : ℝ}
    (hα : 0 ≤ αMax) (hη : 0 ≤ ηMax) (hμ : 0 ≤ μMax) (hν : 0 ≤ νMax)
    (u : EuclideanSpace ℝ (Fin 4)) :
    clampControl hα hη hμ hν u =
      WithLp.toLp 2 ![
        (Set.projIcc 0 αMax hα (u 0) : ℝ),
        (Set.projIcc 0 ηMax hη (u 1) : ℝ),
        (Set.projIcc 0 μMax hμ (u 2) : ℝ),
        (Set.projIcc 0 νMax hν (u 3) : ℝ)] := by rfl

theorem clampControl_mem_admissibleControlBox {αMax ηMax μMax νMax : ℝ}
    (hα : 0 ≤ αMax) (hη : 0 ≤ ηMax) (hμ : 0 ≤ μMax) (hν : 0 ≤ νMax)
    (u : EuclideanSpace ℝ (Fin 4)) :
    clampControl hα hη hμ hν u ∈ admissibleControlBox αMax ηMax μMax νMax :=
  ⟨(Set.projIcc 0 αMax hα (u 0)).2, (Set.projIcc 0 ηMax hη (u 1)).2,
    (Set.projIcc 0 μMax hμ (u 2)).2, (Set.projIcc 0 νMax hν (u 3)).2⟩

theorem clampControl_eq_self {αMax ηMax μMax νMax : ℝ}
    (hα : 0 ≤ αMax) (hη : 0 ≤ ηMax) (hμ : 0 ≤ μMax) (hν : 0 ≤ νMax)
    {u : EuclideanSpace ℝ (Fin 4)} (hu : u ∈ admissibleControlBox αMax ηMax μMax νMax) :
    clampControl hα hη hμ hν u = u := by
  ext i
  fin_cases i
  · change (Set.projIcc 0 αMax hα (u 0) : ℝ) = u 0
    exact congrArg Subtype.val (Set.projIcc_of_mem hα hu.1)
  · change (Set.projIcc 0 ηMax hη (u 1) : ℝ) = u 1
    exact congrArg Subtype.val (Set.projIcc_of_mem hη hu.2.1)
  · change (Set.projIcc 0 μMax hμ (u 2) : ℝ) = u 2
    exact congrArg Subtype.val (Set.projIcc_of_mem hμ hu.2.2.1)
  · change (Set.projIcc 0 νMax hν (u 3) : ℝ) = u 3
    exact congrArg Subtype.val (Set.projIcc_of_mem hν hu.2.2.2)

theorem continuous_clampControl {αMax ηMax μMax νMax : ℝ}
    (hα : 0 ≤ αMax) (hη : 0 ≤ ηMax) (hμ : 0 ≤ μMax) (hν : 0 ≤ νMax) :
    Continuous (clampControl hα hη hμ hν) := by
  let e := (EuclideanSpace.equiv (Fin 4) ℝ).symm
  have heq : clampControl hα hη hμ hν =
      fun u ↦ e (fun i ↦ clampControl hα hη hμ hν u i) := by
    ext u i; rfl
  rw [heq]
  refine e.continuous.comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_subtype_val.comp (continuous_projIcc.comp (EuclideanSpace.proj 0).continuous)
  · exact continuous_subtype_val.comp (continuous_projIcc.comp (EuclideanSpace.proj 1).continuous)
  · exact continuous_subtype_val.comp (continuous_projIcc.comp (EuclideanSpace.proj 2).continuous)
  · exact continuous_subtype_val.comp (continuous_projIcc.comp (EuclideanSpace.proj 3).continuous)

/-- On the boundary of the nonnegative orthant, `behavioralSIRDrift` points inward whenever
`0 ≤ b`, `0 ≤ β`, `0 ≤ γ`, `ξ ∈ [0, 1]`, `u ∈ admissibleControlBox αMax ηMax μMax νMax`,
`αMax ≤ 1`, and `μMax ≤ μStar` (`\frac{dX}{dt}|_{X=0} \ge 0`, Section 2, line 251). -/
theorem behavioralSIRDrift_inward {b δ β γ ξ μStar αMax ηMax μMax νMax : ℝ}
    (hb : 0 ≤ b) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hξ : ξ ∈ Icc 0 1)
    (hα1 : αMax ≤ 1) (hμS : μMax ≤ μStar)
    {x : EuclideanSpace ℝ (Fin 6)} (hx : x ∈ ODE.nonnegOrthant (Fin 6))
    {u : EuclideanSpace ℝ (Fin 4)} (hu : u ∈ admissibleControlBox αMax ηMax μMax νMax)
    (i : Fin 6) (hxi : x i = 0) :
    0 ≤ behavioralSIRDrift b δ β γ ξ μStar x u i := by
  have h1α : 0 ≤ 1 - u 0 := by linarith [hu.1.2]
  have hμdiff : 0 ≤ μStar - u 2 := by linarith [hu.2.2.1.2]
  have hη : 0 ≤ u 1 := hu.2.1.1
  have hν : 0 ≤ u 3 := hu.2.2.2.1
  have hnStar : 0 ≤ noncompliantPop x := noncompliantPop_nonneg hx
  fin_cases i
  · change 0 ≤ behavioralSIRDrift b δ β γ ξ μStar x u 0
    have hx0 : x 0 = 0 := hxi
    rw [behavioralSIRDrift_apply_0, hx0]
    nlinarith [hξ.2, hx 3]
  · change 0 ≤ behavioralSIRDrift b δ β γ ξ μStar x u 1
    have hx1 : x 1 = 0 := hxi
    rw [behavioralSIRDrift_apply_1, hx1]
    have hterm1 : 0 ≤ β * (1 - u 0) * x 0 * ((1 - u 0) * 0 + x 4) := by
      rw [mul_zero, zero_add]
      exact mul_nonneg (mul_nonneg (mul_nonneg hβ h1α) (hx 0)) (hx 4)
    nlinarith [hx 4]
  · change 0 ≤ behavioralSIRDrift b δ β γ ξ μStar x u 2
    have hx2 : x 2 = 0 := hxi
    rw [behavioralSIRDrift_apply_2, hx2]
    nlinarith [hx 1, hx 5]
  · change 0 ≤ behavioralSIRDrift b δ β γ ξ μStar x u 3
    have hx3 : x 3 = 0 := hxi
    rw [behavioralSIRDrift_apply_3, hx3]
    have hterm : 0 ≤ (μStar - u 2) * x 0 * noncompliantPop x :=
      mul_nonneg (mul_nonneg hμdiff (hx 0)) hnStar
    nlinarith [hξ.1]
  · change 0 ≤ behavioralSIRDrift b δ β γ ξ μStar x u 4
    have hx4 : x 4 = 0 := hxi
    rw [behavioralSIRDrift_apply_4, hx4]
    have hterm1 : 0 ≤ β * x 3 * ((1 - u 0) * x 1 + 0) :=
      mul_nonneg (mul_nonneg hβ (hx 3)) (by linarith [mul_nonneg h1α (hx 1)])
    have hterm2 : 0 ≤ (μStar - u 2) * x 1 * noncompliantPop x :=
      mul_nonneg (mul_nonneg hμdiff (hx 1)) hnStar
    linarith
  · change 0 ≤ behavioralSIRDrift b δ β γ ξ μStar x u 5
    have hx5 : x 5 = 0 := hxi
    rw [behavioralSIRDrift_apply_5, hx5]
    have hterm : 0 ≤ (μStar - u 2) * x 2 * noncompliantPop x :=
      mul_nonneg (mul_nonneg hμdiff (hx 2)) hnStar
    nlinarith [hx 4]

/-- Joint Lipschitz continuity and boundedness of `behavioralSIRDrift` on any bounded state
cube `ODE.boxCube (Fin 6) (-R) R` and `admissibleControlBox αMax ηMax μMax νMax`. -/
theorem exists_lipschitz_bound_behavioralSIRDrift
    (b δ β γ ξ μStar αMax ηMax μMax νMax R : ℝ) :
    ∃ L M : ℝ≥0,
      (∀ x ∈ ODE.boxCube (Fin 6) (-R) R, ∀ u ∈ admissibleControlBox αMax ηMax μMax νMax,
        ‖behavioralSIRDrift b δ β γ ξ μStar x u‖ ≤ M) ∧
      (∀ x ∈ ODE.boxCube (Fin 6) (-R) R, ∀ y ∈ ODE.boxCube (Fin 6) (-R) R,
        ∀ u ∈ admissibleControlBox αMax ηMax μMax νMax,
        ∀ v ∈ admissibleControlBox αMax ηMax μMax νMax,
        ‖behavioralSIRDrift b δ β γ ξ μStar x u -
          behavioralSIRDrift b δ β γ ξ μStar y v‖ ≤ L * (‖x - y‖ + ‖u - v‖)) := by
  let Sx : Set (EuclideanSpace ℝ (Fin 6)) := ODE.boxCube (Fin 6) (-max 0 R) (max 0 R)
  let Su : Set (EuclideanSpace ℝ (Fin 4)) := admissibleControlBox αMax ηMax μMax νMax
  have hSx_sub : ODE.boxCube (Fin 6) (-R) R ⊆ Sx := fun x hx i ↦
    ⟨(neg_le_neg (le_max_right 0 R)).trans (hx i).1, (hx i).2.trans (le_max_right 0 R)⟩
  have hSx_comp : IsCompact Sx := by
    refine isCompact_of_isClosed_isBounded (ODE.isClosed_boxCube (Fin 6) _ _) ?_
    refine isBounded_iff_forall_norm_le.mpr ⟨6 * max 0 R, fun x hx ↦ ?_⟩
    have h0 : 0 ≤ 6 * max 0 R := mul_nonneg (by norm_num) (le_max_left 0 R)
    rw [← sq_le_sq₀ (norm_nonneg x) h0, EuclideanSpace.real_norm_sq_eq]
    have hcoord (i : Fin 6) : (x i) ^ 2 ≤ (max 0 R) ^ 2 := by
      nlinarith [(hx i).1, (hx i).2, le_max_left 0 R]
    calc ∑ i : Fin 6, (x i) ^ 2 ≤ ∑ _i : Fin 6, (max 0 R) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = 6 * (max 0 R) ^ 2 := by simp
      _ ≤ (6 * max 0 R) ^ 2 := by nlinarith
  have hSu_comp : IsCompact Su := isCompact_admissibleControlBox αMax ηMax μMax νMax
  have hK : IsCompact (Sx ×ˢ Su) := hSx_comp.prod hSu_comp
  have hconv : Convex ℝ (Sx ×ˢ Su) :=
    (ODE.convex_boxCube (Fin 6) _ _).prod (convex_admissibleControlBox αMax ηMax μMax νMax)
  let F : EuclideanSpace ℝ (Fin 6) × EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 6) :=
    fun p ↦ behavioralSIRDrift b δ β γ ξ μStar p.1 p.2
  have hFc1 : ContDiff ℝ 1 F := contDiff_behavioralSIRDrift b δ β γ ξ μStar
  obtain ⟨M₀, hM₀⟩ := hK.bddAbove_image hFc1.continuous.norm.continuousOn
  obtain ⟨L₀, hL₀⟩ := hK.bddAbove_image (hFc1.continuous_fderiv one_ne_zero).norm.continuousOn
  let M : ℝ≥0 := ⟨max 0 M₀, le_max_left 0 M₀⟩
  let L : ℝ≥0 := ⟨max 0 L₀, le_max_left 0 L₀⟩
  refine ⟨L, M, fun x hx u hu ↦ ?_, fun x hx y hy u hu v hv ↦ ?_⟩
  · have hmem : (x, u) ∈ Sx ×ˢ Su := Set.mk_mem_prod (hSx_sub hx) hu
    exact (hM₀ ⟨(x, u), hmem, rfl⟩).trans (le_max_right 0 M₀)
  · have hmv := hconv.norm_image_sub_le_of_norm_fderiv_le
      (fun p _ ↦ hFc1.differentiable one_ne_zero p)
      (fun p hp ↦ (hL₀ ⟨p, hp, rfl⟩).trans (le_max_right 0 L₀))
      (Set.mk_mem_prod (hSx_sub hy) hv) (Set.mk_mem_prod (hSx_sub hx) hu)
    have hprod : ‖(x, u) - (y, v)‖ ≤ ‖x - y‖ + ‖u - v‖ := by
      change max ‖x - y‖ ‖u - v‖ ≤ ‖x - y‖ + ‖u - v‖
      exact max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)
    exact hmv.trans (mul_le_mul_of_nonneg_left hprod L.coe_nonneg)

/-- Membership in $L^\infty([0, T]; U_{\mathrm{ad}})$: `u` is a.e.-strongly measurable on
`[0, T]` and takes values in `admissibleControlBox αMax ηMax μMax νMax` a.e. on `[0, T]`
(`\label{prop:exist}`). -/
def IsMeasurableAdmissibleControl (αMax ηMax μMax νMax T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 4)) : Prop :=
  AEStronglyMeasurable u (volume.restrict (Icc 0 T)) ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 T), u t ∈ admissibleControlBox αMax ηMax μMax νMax

theorem isMeasurableAdmissibleControl_def (αMax ηMax μMax νMax T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 4)) :
    IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u =
      (AEStronglyMeasurable u (volume.restrict (Icc 0 T)) ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T),
          u t ∈ admissibleControlBox αMax ηMax μMax νMax) := by rfl

@[grind =] theorem isMeasurableAdmissibleControl_iff {αMax ηMax μMax νMax T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 4)} :
    IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u ↔
      AEStronglyMeasurable u (volume.restrict (Icc 0 T)) ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T),
          u t ∈ admissibleControlBox αMax ηMax μMax νMax := by rfl

theorem isMeasurableAdmissibleControl_const {αMax ηMax μMax νMax : ℝ} (T : ℝ)
    {c : EuclideanSpace ℝ (Fin 4)} (hc : c ∈ admissibleControlBox αMax ηMax μMax νMax) :
    IsMeasurableAdmissibleControl αMax ηMax μMax νMax T (fun _ ↦ c) :=
  ⟨aestronglyMeasurable_const, Eventually.of_forall fun _ ↦ hc⟩

theorem IsMeasurableAdmissibleControl.aestronglyMeasurable {αMax ηMax μMax νMax T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hu : IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u) :
    AEStronglyMeasurable u (volume.restrict (Icc 0 T)) :=
  hu.1

theorem IsMeasurableAdmissibleControl.ae_mem {αMax ηMax μMax νMax T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hu : IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), u t ∈ admissibleControlBox αMax ηMax μMax νMax :=
  hu.2

theorem IsMeasurableAdmissibleControl.mono_right {αMax ηMax μMax νMax t₁ T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 4)} (ht₁ : t₁ ≤ T)
    (hu : IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u) :
    IsMeasurableAdmissibleControl αMax ηMax μMax νMax t₁ u :=
  ⟨hu.1.mono_set (Icc_subset_Icc_right ht₁),
    ae_mono (Measure.restrict_mono (Icc_subset_Icc_right ht₁) le_rfl) hu.2⟩

theorem IsMeasurableAdmissibleControl.congr_ae {αMax ηMax μMax νMax T : ℝ}
    {u v : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hu : IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u)
    (huv : u =ᵐ[volume.restrict (Icc 0 T)] v) :
    IsMeasurableAdmissibleControl αMax ηMax μMax νMax T v :=
  ⟨hu.1.congr huv, by filter_upwards [hu.2, huv] with t ht htv; exact htv ▸ ht⟩

end Papers.arxiv_2509_09075
