module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minseok Kim, Yeongjong Kim, Yeoneung Kim,
   "Physics-Informed Neural Networks for Optimal Vaccination Plan in SIR Epidemic Models",
   arXiv:2502.19890 (v1), https://arxiv.org/abs/2502.19890, DOI:
   https://doi.org/10.3934/mbe.2025059. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import Mathlib.Analysis.Normed.Lp.PiLp

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Controlled SIR Dynamics and Carathéodory Flow Properties

This module formalizes the continuous-time controlled Susceptible-Infectious-Recovered (SIR)
epidemic model, measurable and bang-bang vaccination controls $r : [0, \infty) \to [0, 1]$,
and global Carathéodory existence, uniqueness, positivity, monotonicity, exponential formulas,
and time-shift semigroup identities from Sections 2.1 and 2.2 of Kim, Kim, and Kim,
*Physics-Informed Neural Networks for Optimal Vaccination Plan in SIR Epidemic Models*
(`arXiv:2502.19890v1`).

## Main declarations

* `Papers.arxiv_2502_19890.stateVec`: two-dimensional Euclidean state constructor $(S, I)$.
* `Papers.arxiv_2502_19890.admissibleControls`: measurable vaccination controls taking values in
  $[0, 1]$ on $[0, \infty)$.
* `Papers.arxiv_2502_19890.bangBangControl`, `immediateControl`, `zeroControl`: bang-bang
  switching controls $r_\tau$, immediate full vaccination $r_0 \equiv 1$, and zero control.
* `Papers.arxiv_2502_19890.sirField`, `IsControlledSIRSol`, `controlledSIRTraj`,
  `controlledSIRS`, `controlledSIRI`: continuous-time Carathéodory ODE formulation and unique
  global trajectory of the controlled SIR system.
* `Papers.arxiv_2502_19890.controlledSIRS_eq_mul_exp`,
  `controlledSIRI_eq_mul_exp`, `hasDerivAt_controlledSIRI`, `controlledSIRTraj_add`: exact
  exponential representations, positivity, monotonicity, invariant simplex bounds, $C^1$
  regularity of $I^r$, and semigroup flow composition.

## Source correspondence

* `main.tex` (`arXiv:2502.19890v1`):
  - Section 2.1 (`\label{sec:prelim}`, lines 153–170): `\eqref{eq:controlled_raw}` (`sirField`,
    `IsControlledSIRSol`, `controlledSIRTraj`, `controlledSIRS`, `controlledSIRI`).
  - Section 2.2 (lines 203–240): `\eqref{eq:bangbang}` (`bangBangControl`),
    `\eqref{eq:ode_uncontrolled}` (`zeroControl`), and `\eqref{eq:controlled}`
    (`immediateControl`).

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2502_19890

/-! ### 1. Two-Dimensional Euclidean State Space Helpers -/

/-- Two-dimensional Euclidean state vector $(x, y) \in \mathbb{R}^2$ representing susceptible and
infectious populations $(S, I)$. -/
noncomputable def stateVec (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

/-- Definitional expansion of `stateVec`. -/
lemma stateVec_def (x y : ℝ) : stateVec x y = WithLp.toLp 2 ![x, y] := by rfl

@[simp]
lemma stateVec_zero (x y : ℝ) : stateVec x y 0 = x := by rfl

@[simp]
lemma stateVec_one (x y : ℝ) : stateVec x y 1 = y := by rfl

@[simp]
lemma stateVec_eta (z : EuclideanSpace ℝ (Fin 2)) : stateVec (z 0) (z 1) = z := by
  ext i
  fin_cases i <;> rfl

/-- Coordinatewise extensionality on `EuclideanSpace ℝ (Fin 2)`. -/
lemma stateVec_ext {z w : EuclideanSpace ℝ (Fin 2)} (h0 : z 0 = w 0) (h1 : z 1 = w 1) :
    z = w := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

@[simp]
lemma stateVec_add (x₁ y₁ x₂ y₂ : ℝ) :
    stateVec x₁ y₁ + stateVec x₂ y₂ = stateVec (x₁ + x₂) (y₁ + y₂) :=
  stateVec_ext rfl rfl

@[simp]
lemma stateVec_sub (x₁ y₁ x₂ y₂ : ℝ) :
    stateVec x₁ y₁ - stateVec x₂ y₂ = stateVec (x₁ - x₂) (y₁ - y₂) :=
  stateVec_ext rfl rfl

@[simp]
lemma stateVec_neg (x y : ℝ) : -stateVec x y = stateVec (-x) (-y) :=
  stateVec_ext rfl rfl

@[simp]
lemma stateVec_smul (c x y : ℝ) : c • stateVec x y = stateVec (c * x) (c * y) :=
  stateVec_ext rfl rfl

@[simp]
lemma stateVec_zero_zero : stateVec 0 0 = 0 :=
  stateVec_ext rfl rfl

/-- First-coordinate bound $|z_0| \le \|z\|_2$ in `EuclideanSpace ℝ (Fin 2)`. -/
lemma abs_coord_zero_le_norm (z : EuclideanSpace ℝ (Fin 2)) : |z 0| ≤ ‖z‖ := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  rw [Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  linarith [sq_nonneg (z 1)]

/-- Second-coordinate bound $|z_1| \le \|z\|_2$ in `EuclideanSpace ℝ (Fin 2)`. -/
lemma abs_coord_one_le_norm (z : EuclideanSpace ℝ (Fin 2)) : |z 1| ≤ ‖z‖ := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  rw [Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  linarith [sq_nonneg (z 0)]

/-- Euclidean norm of `stateVec x y` equals $\sqrt{x^2 + y^2}$. -/
lemma norm_stateVec (x y : ℝ) : ‖stateVec x y‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Coordinate sum bound $\|(x, y)\|_2 \le |x| + |y|$. -/
lemma norm_stateVec_le_add_abs (x y : ℝ) : ‖stateVec x y‖ ≤ |x| + |y| := by
  rw [norm_stateVec]
  have hnonneg : 0 ≤ |x| + |y| := by positivity
  rw [← Real.sqrt_sq hnonneg]
  refine Real.sqrt_le_sqrt ?_
  have hxy : 0 ≤ 2 * |x| * |y| := by positivity
  nlinarith [sq_abs x, sq_abs y]

/-- Continuous linear coordinate projection $z \mapsto z_i$ on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def coordCLM (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ z i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun z ↦ by
      fin_cases i
      · simpa [one_mul] using abs_coord_zero_le_norm z
      · simpa [one_mul] using abs_coord_one_le_norm z)

/-- Definitional expansion of `coordCLM`. -/
lemma coordCLM_def (i : Fin 2) (z : EuclideanSpace ℝ (Fin 2)) : coordCLM i z = z i := by rfl

@[simp]
lemma coordCLM_apply (i : Fin 2) (z : EuclideanSpace ℝ (Fin 2)) : coordCLM i z = z i := by rfl

/-- Continuous linear map $(x, y) \mapsto \mathrm{stateVec}(x, y)$ from $\mathbb{R} \times
\mathbb{R}$. -/
noncomputable def stateVecCLM : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.mkContinuous
    { toFun := fun p ↦ stateVec p.1 p.2
      map_add' := fun p q ↦ (stateVec_add p.1 p.2 q.1 q.2).symm
      map_smul' := fun c p ↦ (stateVec_smul c p.1 p.2).symm }
    2
    (fun p ↦ by
      have h0 : |p.1| ≤ ‖p‖ := le_max_left |p.1| |p.2|
      have h1 : |p.2| ≤ ‖p‖ := le_max_right |p.1| |p.2|
      exact (norm_stateVec_le_add_abs p.1 p.2).trans (by linarith))

@[simp]
lemma stateVecCLM_apply (p : ℝ × ℝ) : stateVecCLM p = stateVec p.1 p.2 := by rfl

/-- Continuity of `(x, y) ↦ stateVec x y`. -/
lemma continuous_stateVec : Continuous fun p : ℝ × ℝ ↦ stateVec p.1 p.2 :=
  stateVecCLM.continuous

/-- Inner product formula $\langle (x_1, y_1), (x_2, y_2) \rangle = x_1 x_2 + y_1 y_2$. -/
lemma inner_stateVec (x₁ y₁ x₂ y₂ : ℝ) :
    inner ℝ (stateVec x₁ y₁) (stateVec x₂ y₂) = x₁ * x₂ + y₁ * y₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

/-! ### 2. Admissible Vaccination Controls and Bang-Bang Switching Controls -/

/-- Set $\mathcal{U}$ of admissible measurable vaccination controls taking values in $[0, 1]$ for
all $t \ge 0$. -/
def admissibleControls : Set (ℝ → ℝ) :=
  {r | Measurable r ∧ ∀ t ≥ 0, r t ∈ Icc (0 : ℝ) 1}

/-- Definitional expansion of `admissibleControls`. -/
lemma admissibleControls_def :
    admissibleControls = {r | Measurable r ∧ ∀ t ≥ 0, r t ∈ Icc (0 : ℝ) 1} := by rfl

@[simp]
lemma mem_admissibleControls_iff {r : ℝ → ℝ} :
    r ∈ admissibleControls ↔ Measurable r ∧ ∀ t ≥ 0, r t ∈ Icc (0 : ℝ) 1 := by rfl

/-- Bang-bang switching control $r_\tau(t) = 0$ for $t < \tau$ and $r_\tau(t) = 1$ for $t \ge \tau$
(`\eqref{eq:bangbang}`). -/
noncomputable def bangBangControl (τ : ℝ) (t : ℝ) : ℝ :=
  if t < τ then 0 else 1

/-- Definitional expansion of `bangBangControl`. -/
lemma bangBangControl_def (τ t : ℝ) :
    bangBangControl τ t = if t < τ then 0 else 1 := by rfl

@[simp]
lemma bangBangControl_of_lt {τ t : ℝ} (h : t < τ) : bangBangControl τ t = 0 := by
  simp [bangBangControl, h]

@[simp]
lemma bangBangControl_of_le {τ t : ℝ} (h : τ ≤ t) : bangBangControl τ t = 1 := by
  simp [bangBangControl, not_lt.mpr h]

/-- Immediate full-vaccination control $r_0$ (`\eqref{eq:controlled}`), equal to $1$ on
$[0, \infty)$. -/
noncomputable abbrev immediateControl : ℝ → ℝ :=
  bangBangControl 0

/-- Uncontrolled policy $r \equiv 0$ (`\eqref{eq:ode_uncontrolled}`). -/
def zeroControl : ℝ → ℝ :=
  fun _ ↦ 0

/-- Definitional expansion of `zeroControl`. -/
lemma zeroControl_def (t : ℝ) : zeroControl t = 0 := by rfl

@[simp]
lemma zeroControl_apply (t : ℝ) : zeroControl t = 0 := by rfl

/-- Every bang-bang switching control $r_\tau$ is an admissible control in $\mathcal{U}$. -/
theorem bangBangControl_mem_admissibleControls (τ : ℝ) :
    bangBangControl τ ∈ admissibleControls := by
  refine ⟨Measurable.ite measurableSet_Iio measurable_const measurable_const, fun t _ ↦ ?_⟩
  by_cases h : t < τ <;> simp [bangBangControl, h]

/-- Immediate vaccination $r_0$ belongs to $\mathcal{U}$. -/
theorem immediateControl_mem_admissibleControls :
    immediateControl ∈ admissibleControls :=
  bangBangControl_mem_admissibleControls 0

/-- Zero vaccination $r \equiv 0$ belongs to $\mathcal{U}$. -/
theorem zeroControl_mem_admissibleControls :
    zeroControl ∈ admissibleControls :=
  ⟨measurable_const, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩

/-- Time-shifting an admissible control by $t_0 \ge 0$ preserves membership in $\mathcal{U}$. -/
theorem shift_mem_admissibleControls {r : ℝ → ℝ} (hr : r ∈ admissibleControls) {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) : (fun s ↦ r (s + t₀)) ∈ admissibleControls :=
  ⟨hr.1.comp (measurable_id.add_const t₀), fun s hs ↦ hr.2 (s + t₀) (by linarith)⟩

/-- Splicing two admissible controls at switching instant $t_0 \ge 0$. -/
noncomputable def spliceControlAt (t₀ : ℝ) (r₁ r₂ : ℝ → ℝ) (s : ℝ) : ℝ :=
  if s < t₀ then r₁ s else r₂ (s - t₀)

/-- Definitional expansion of `spliceControlAt`. -/
lemma spliceControlAt_def (t₀ : ℝ) (r₁ r₂ : ℝ → ℝ) (s : ℝ) :
    spliceControlAt t₀ r₁ r₂ s = if s < t₀ then r₁ s else r₂ (s - t₀) := by rfl

@[simp]
lemma spliceControlAt_of_lt {t₀ s : ℝ} (r₁ r₂ : ℝ → ℝ) (h : s < t₀) :
    spliceControlAt t₀ r₁ r₂ s = r₁ s := by
  simp [spliceControlAt, h]

@[simp]
lemma spliceControlAt_of_le {t₀ s : ℝ} (r₁ r₂ : ℝ → ℝ) (h : t₀ ≤ s) :
    spliceControlAt t₀ r₁ r₂ s = r₂ (s - t₀) := by
  simp [spliceControlAt, not_lt.mpr h]

/-- Every admissible control is interval-integrable on $[a, b]$ whenever $0 \le a \le b$. -/
lemma intervalIntegrable_admissibleControl {r : ℝ → ℝ} (hr : r ∈ admissibleControls)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable r volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
    hr.1.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (hr.2 s (ha.trans hs.1)).1]
  exact (hr.2 s (ha.trans hs.1)).2

/-- Splicing two admissible controls at $t_0 \ge 0$ yields an admissible control in
$\mathcal{U}$. -/
theorem spliceControlAt_mem_admissibleControls (t₀ : ℝ) {r₁ r₂ : ℝ → ℝ}
    (hr₁ : r₁ ∈ admissibleControls) (hr₂ : r₂ ∈ admissibleControls) :
    spliceControlAt t₀ r₁ r₂ ∈ admissibleControls := by
  refine ⟨Measurable.ite measurableSet_Iio hr₁.1 (hr₂.1.comp (measurable_id.sub_const t₀)),
    fun s hs ↦ ?_⟩
  by_cases h : s < t₀
  · simpa [spliceControlAt, h] using hr₁.2 s hs
  · simpa [spliceControlAt, h] using hr₂.2 (s - t₀) (by linarith)

/-! ### 3. Controlled SIR Vector Field and Global Carathéodory Trajectory -/

/-- Time-homogeneous controlled SIR vector field
$(-\beta S I - r(t) S,\, \beta S I - \gamma I)$ (`\eqref{eq:controlled_raw}`). -/
noncomputable def sirField (β γ : ℝ) (r : ℝ → ℝ) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  stateVec (-β * z 0 * z 1 - r t * z 0) (β * z 0 * z 1 - γ * z 1)

/-- Definitional expansion of `sirField`. -/
lemma sirField_def (β γ : ℝ) (r : ℝ → ℝ) (t : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    sirField β γ r t z = stateVec (-β * z 0 * z 1 - r t * z 0) (β * z 0 * z 1 - γ * z 1) := by rfl

@[simp]
lemma sirField_zero (β γ : ℝ) (r : ℝ → ℝ) (t : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    sirField β γ r t z 0 = -β * z 0 * z 1 - r t * z 0 := by rfl

@[simp]
lemma sirField_one (β γ : ℝ) (r : ℝ → ℝ) (t : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    sirField β γ r t z 1 = β * z 0 * z 1 - γ * z 1 := by rfl

/-- Carathéodory integral solution predicate on $[0, \infty)$ for the controlled SIR ODE
`\eqref{eq:controlled_raw}` with initial state $(x, y)$. -/
def IsControlledSIRSol (β γ : ℝ) (r : ℝ → ℝ) (x y : ℝ)
    (z : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ContinuousOn z (Ici 0) ∧
    ∀ t ≥ 0, z t = stateVec x y + ∫ s in (0 : ℝ)..t, sirField β γ r s (z s)

/-- Definitional expansion of `IsControlledSIRSol`. -/
lemma isControlledSIRSol_def (β γ : ℝ) (r : ℝ → ℝ) (x y : ℝ)
    (z : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsControlledSIRSol β γ r x y z =
      (ContinuousOn z (Ici 0) ∧
        ∀ t ≥ 0, z t = stateVec x y + ∫ s in (0 : ℝ)..t, sirField β γ r s (z s)) := by rfl

private def clampReal (a b u : ℝ) : ℝ :=
  max a (min b u)

private lemma clampReal_le_right {a b : ℝ} (hab : a ≤ b) (u : ℝ) : clampReal a b u ≤ b :=
  max_le hab (min_le_left b u)

private lemma le_clampReal_left (a b u : ℝ) : a ≤ clampReal a b u :=
  le_max_left a (min b u)

private lemma clampReal_eq_self {a b u : ℝ} (ha : a ≤ u) (hb : u ≤ b) :
    clampReal a b u = u := by
  simp [clampReal, min_eq_right hb, max_eq_right ha]

private lemma clampReal_of_le_left {a b u : ℝ} (hab : a ≤ b) (hu : u ≤ a) :
    clampReal a b u = a := by
  simp [clampReal, min_eq_right (hu.trans hab), max_eq_left hu]

private lemma abs_min_sub_min_le (b u v : ℝ) : |min b u - min b v| ≤ |u - v| := by
  rcases le_total b u with hu | hu <;> rcases le_total b v with hv | hv <;>
    simp only [min_eq_left, min_eq_right, hu, hv] <;>
    rw [abs_le] <;> constructor <;> linarith [le_abs_self (u - v), neg_abs_le (u - v)]

private lemma abs_max_sub_max_le (a u v : ℝ) : |max a u - max a v| ≤ |u - v| := by
  rcases le_total a u with hu | hu <;> rcases le_total a v with hv | hv <;>
    simp only [max_eq_left, max_eq_right, hu, hv] <;>
    rw [abs_le] <;> constructor <;> linarith [le_abs_self (u - v), neg_abs_le (u - v)]

private lemma abs_clampReal_sub_le (a b u v : ℝ) :
    |clampReal a b u - clampReal a b v| ≤ |u - v| :=
  (abs_max_sub_max_le a (min b u) (min b v)).trans (abs_min_sub_min_le b u v)

private lemma continuous_clampReal (a b : ℝ) : Continuous (clampReal a b) :=
  continuous_const.max (continuous_const.min continuous_id)

private noncomputable def clampedSIRField (β γ x y : ℝ) (r : ℝ → ℝ) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let mS := max x 0
  let mI := max x 0 + max y 0
  let s := clampReal 0 mS (z 0)
  let i := clampReal 0 mI (z 1)
  let rt := clampReal 0 1 (r t)
  stateVec (-β * s * i - rt * s) (β * s * i - γ * i)

private noncomputable def clampedSIRLipConst (β γ x y : ℝ) : ℝ :=
  2 * |β| * (max x 0 + (max x 0 + max y 0)) + |γ| + 1

private lemma clampedSIRLipConst_nonneg (β γ x y : ℝ) : 0 ≤ clampedSIRLipConst β γ x y := by
  unfold clampedSIRLipConst
  positivity

private lemma norm_clampedSIRField_sub_le (β γ x y : ℝ) (r : ℝ → ℝ) (t : ℝ)
    (z w : EuclideanSpace ℝ (Fin 2)) :
    ‖clampedSIRField β γ x y r t z - clampedSIRField β γ x y r t w‖ ≤
      clampedSIRLipConst β γ x y * ‖z - w‖ := by
  set mS := max x 0
  set mI := max x 0 + max y 0
  set sz := clampReal 0 mS (z 0)
  set sw := clampReal 0 mS (w 0)
  set iz := clampReal 0 mI (z 1)
  set iw := clampReal 0 mI (w 1)
  set rt := clampReal 0 1 (r t)
  have hmS : 0 ≤ mS := le_max_right x 0
  have hmI : 0 ≤ mI := add_nonneg (le_max_right x 0) (le_max_right y 0)
  have hsz0 : 0 ≤ sz := le_clampReal_left 0 mS (z 0)
  have hsz : |sz| ≤ mS := by rw [abs_of_nonneg hsz0]; exact clampReal_le_right hmS (z 0)
  have hsw0 : 0 ≤ sw := le_clampReal_left 0 mS (w 0)
  have hsw : |sw| ≤ mS := by rw [abs_of_nonneg hsw0]; exact clampReal_le_right hmS (w 0)
  have hiz0 : 0 ≤ iz := le_clampReal_left 0 mI (z 1)
  have hiz : |iz| ≤ mI := by rw [abs_of_nonneg hiz0]; exact clampReal_le_right hmI (z 1)
  have hrt0 : 0 ≤ rt := le_clampReal_left 0 1 (r t)
  have hrt : |rt| ≤ 1 := by rw [abs_of_nonneg hrt0]; exact clampReal_le_right zero_le_one (r t)
  have hds : |sz - sw| ≤ ‖z - w‖ :=
    (abs_clampReal_sub_le 0 mS (z 0) (w 0)).trans (abs_coord_zero_le_norm (z - w))
  have hdi : |iz - iw| ≤ ‖z - w‖ :=
    (abs_clampReal_sub_le 0 mI (z 1) (w 1)).trans (abs_coord_one_le_norm (z - w))
  have hprod : |sz * iz - sw * iw| ≤ (mS + mI) * ‖z - w‖ := by
    have heq : sz * iz - sw * iw = (sz - sw) * iz + sw * (iz - iw) := by ring
    rw [heq]
    calc |(sz - sw) * iz + sw * (iz - iw)|
        ≤ |sz - sw| * |iz| + |sw| * |iz - iw| := by
          simpa only [abs_mul] using abs_add_le ((sz - sw) * iz) (sw * (iz - iw))
      _ ≤ ‖z - w‖ * mI + mS * ‖z - w‖ := by
          gcongr
      _ = (mS + mI) * ‖z - w‖ := by ring
  have hc0 : |(-β * sz * iz - rt * sz) - (-β * sw * iw - rt * sw)| ≤
      (|β| * (mS + mI) + 1) * ‖z - w‖ := by
    have heq : (-β * sz * iz - rt * sz) - (-β * sw * iw - rt * sw) =
        (-β) * (sz * iz - sw * iw) + (-rt) * (sz - sw) := by ring
    rw [heq]
    calc |(-β) * (sz * iz - sw * iw) + (-rt) * (sz - sw)|
        ≤ |β| * |sz * iz - sw * iw| + |rt| * |sz - sw| := by
          simpa only [abs_mul, abs_neg] using
            abs_add_le ((-β) * (sz * iz - sw * iw)) ((-rt) * (sz - sw))
      _ ≤ |β| * ((mS + mI) * ‖z - w‖) + 1 * ‖z - w‖ := by gcongr
      _ = (|β| * (mS + mI) + 1) * ‖z - w‖ := by ring
  have hc1 : |(β * sz * iz - γ * iz) - (β * sw * iw - γ * iw)| ≤
      (|β| * (mS + mI) + |γ|) * ‖z - w‖ := by
    have heq : (β * sz * iz - γ * iz) - (β * sw * iw - γ * iw) =
        β * (sz * iz - sw * iw) + (-γ) * (iz - iw) := by ring
    rw [heq]
    calc |β * (sz * iz - sw * iw) + (-γ) * (iz - iw)|
        ≤ |β| * |sz * iz - sw * iw| + |γ| * |iz - iw| := by
          simpa only [abs_mul, abs_neg] using
            abs_add_le (β * (sz * iz - sw * iw)) ((-γ) * (iz - iw))
      _ ≤ |β| * ((mS + mI) * ‖z - w‖) + |γ| * ‖z - w‖ := by gcongr
      _ = (|β| * (mS + mI) + |γ|) * ‖z - w‖ := by ring
  unfold clampedSIRField clampedSIRLipConst
  rw [stateVec_sub]
  exact (norm_stateVec_le_add_abs _ _).trans (by linarith)

private lemma isCaratheodory_clampedSIRField (β γ x y : ℝ) {r : ℝ → ℝ} (hr : Measurable r)
    (T : ℝ) (hT : 0 ≤ T) :
    ODE.IsCaratheodoryLipschitzOn (clampedSIRField β γ x y r) 0 T
      (fun _ ↦ clampedSIRLipConst β γ x y) := by
  rw [ODE.isCaratheodoryLipschitzOn_iff]
  refine ⟨hT, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ clampedSIRLipConst_nonneg β γ x y, fun z ↦ ?_, ?_,
    Eventually.of_forall fun t z w ↦ norm_clampedSIRField_sub_le β γ x y r t z w⟩
  · have hrt : Measurable fun t ↦ clampReal 0 1 (r t) :=
      (continuous_clampReal 0 1).measurable.comp hr
    have hm0 : Measurable fun t ↦
        -β * clampReal 0 (max x 0) (z 0) * clampReal 0 (max x 0 + max y 0) (z 1) -
          clampReal 0 1 (r t) * clampReal 0 (max x 0) (z 0) :=
      measurable_const.sub (hrt.mul measurable_const)
    exact continuous_stateVec.comp_aestronglyMeasurable
      (hm0.aestronglyMeasurable.prodMk aestronglyMeasurable_const)
  · have hzero : (fun t ↦ clampedSIRField β γ x y r t 0) = fun _ ↦ 0 := by
      ext t i
      have hs0 : clampReal 0 (max x 0) 0 = 0 :=
        clampReal_of_le_left (le_max_right x 0) le_rfl
      have hi0 : clampReal 0 (max x 0 + max y 0) 0 = 0 :=
        clampReal_of_le_left (add_nonneg (le_max_right x 0) (le_max_right y 0)) le_rfl
      fin_cases i <;> simp [clampedSIRField, hs0, hi0]
    rw [hzero]
    exact integrableOn_zero

/-- Global Carathéodory trajectory $(S^r(t), I^r(t))$ of the controlled SIR system
`\eqref{eq:controlled_raw}` starting from $(x, y)$ at $t = 0$ (extended constantly by $(x, y)$ for
$t \le 0$ and for non-measurable $r$). -/
noncomputable def controlledSIRTraj (β γ : ℝ) (r : ℝ → ℝ) (x y : ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) := by
  classical
  exact if hr : Measurable r then
    (isCaratheodory_clampedSIRField β γ x y hr (max t 1) (by positivity)).forwardSol
      (stateVec x y) (max t 0)
  else
    stateVec x y

/-- Susceptible population trajectory $S^r(t)$ of `\eqref{eq:controlled_raw}`. -/
noncomputable def controlledSIRS (β γ : ℝ) (r : ℝ → ℝ) (x y : ℝ) (t : ℝ) : ℝ :=
  controlledSIRTraj β γ r x y t 0

/-- Infectious population trajectory $I^r(t)$ of `\eqref{eq:controlled_raw}`. -/
noncomputable def controlledSIRI (β γ : ℝ) (r : ℝ → ℝ) (x y : ℝ) (t : ℝ) : ℝ :=
  controlledSIRTraj β γ r x y t 1

/-- Definitional expansion of `controlledSIRS`. -/
lemma controlledSIRS_def (β γ : ℝ) (r : ℝ → ℝ) (x y t : ℝ) :
    controlledSIRS β γ r x y t = controlledSIRTraj β γ r x y t 0 := by rfl

/-- Definitional expansion of `controlledSIRI`. -/
lemma controlledSIRI_def (β γ : ℝ) (r : ℝ → ℝ) (x y t : ℝ) :
    controlledSIRI β γ r x y t = controlledSIRTraj β γ r x y t 1 := by rfl

@[simp]
lemma controlledSIRTraj_eta (β γ : ℝ) (r : ℝ → ℝ) (x y t : ℝ) :
    stateVec (controlledSIRS β γ r x y t) (controlledSIRI β γ r x y t) =
      controlledSIRTraj β γ r x y t :=
  stateVec_eta _

private lemma controlledSIRTraj_eq_forwardSol (β γ x y : ℝ) {r : ℝ → ℝ} (hr : Measurable r)
    {T : ℝ} (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    controlledSIRTraj β γ r x y t =
      (isCaratheodory_clampedSIRField β γ x y hr T hT).forwardSol (stateVec x y) t := by
  unfold controlledSIRTraj
  rw [dite_eq_left_of_eq_true (eq_true hr), max_eq_left ht.1]
  set T₁ := max t 1
  set T₂ := max T₁ T
  have hT₁ : 0 ≤ T₁ := by positivity
  have hT₂ : 0 ≤ T₂ := le_trans hT₁ (le_max_left T₁ T)
  have hc₁ := isCaratheodory_clampedSIRField β γ x y hr T₁ hT₁
  have hcT := isCaratheodory_clampedSIRField β γ x y hr T hT
  have hc₂ := isCaratheodory_clampedSIRField β γ x y hr T₂ hT₂
  have heq₁ : EqOn (hc₂.forwardSol (stateVec x y)) (hc₁.forwardSol (stateVec x y)) (Icc 0 T₁) :=
    hc₁.eqOn_forwardSol_of_eq_add_intervalIntegral
      ((hc₂.continuousOn_forwardSol (stateVec x y)).mono
        (Icc_subset_Icc_right (le_max_left T₁ T)))
      (fun s hs ↦ hc₂.forwardSol_eq_add_intervalIntegral (stateVec x y) s
        ⟨hs.1, hs.2.trans (le_max_left T₁ T)⟩)
  have heqT : EqOn (hc₂.forwardSol (stateVec x y)) (hcT.forwardSol (stateVec x y)) (Icc 0 T) :=
    hcT.eqOn_forwardSol_of_eq_add_intervalIntegral
      ((hc₂.continuousOn_forwardSol (stateVec x y)).mono
        (Icc_subset_Icc_right (le_max_right T₁ T)))
      (fun s hs ↦ hc₂.forwardSol_eq_add_intervalIntegral (stateVec x y) s
        ⟨hs.1, hs.2.trans (le_max_right T₁ T)⟩)
  exact (heq₁ ⟨ht.1, le_max_left t 1⟩).symm.trans (heqT ht)

@[simp]
lemma controlledSIRTraj_of_nonpos (β γ : ℝ) (r : ℝ → ℝ) (x y : ℝ) {t : ℝ} (ht : t ≤ 0) :
    controlledSIRTraj β γ r x y t = stateVec x y := by
  dsimp only [controlledSIRTraj]
  split_ifs with hr
  · rw [max_eq_right ht, ODE.IsCaratheodoryLipschitzOn.forwardSol_initial]
  · rfl

lemma controlledSIRTraj_zero (β γ : ℝ) (r : ℝ → ℝ) (x y : ℝ) :
    controlledSIRTraj β γ r x y 0 = stateVec x y :=
  controlledSIRTraj_of_nonpos β γ r x y le_rfl

@[simp]
lemma controlledSIRS_zero (β γ : ℝ) (r : ℝ → ℝ) (x y : ℝ) :
    controlledSIRS β γ r x y 0 = x := by
  simp [controlledSIRS]

@[simp]
lemma controlledSIRI_zero (β γ : ℝ) (r : ℝ → ℝ) (x y : ℝ) :
    controlledSIRI β γ r x y 0 = y := by
  simp [controlledSIRI]

/-- Continuity of `controlledSIRTraj` on $\mathbb{R}$. -/
theorem continuous_controlledSIRTraj (β γ : ℝ) (r : ℝ → ℝ) (x y : ℝ) :
    Continuous (controlledSIRTraj β γ r x y) := by
  by_cases hr : Measurable r
  · rw [continuous_iff_continuousAt]
    intro t₀
    set T := max (|t₀| + 1) 1
    have hT : 0 ≤ T := by positivity
    have hc := isCaratheodory_clampedSIRField β γ x y hr T hT
    have hg : ContinuousOn (fun t ↦ hc.forwardSol (stateVec x y) (clampReal 0 T t)) univ :=
      (hc.continuousOn_forwardSol (stateVec x y)).comp (continuous_clampReal 0 T).continuousOn
        (fun t _ ↦ ⟨le_clampReal_left 0 T t, clampReal_le_right hT t⟩)
    have heq : controlledSIRTraj β γ r x y =ᶠ[𝓝 t₀]
        fun t ↦ hc.forwardSol (stateVec x y) (clampReal 0 T t) := by
      have hmem : Iio T ∈ 𝓝 t₀ := Iio_mem_nhds (by
        calc t₀ ≤ |t₀| := le_abs_self t₀
          _ < |t₀| + 1 := lt_add_one _
          _ ≤ T := le_max_left _ _)
      filter_upwards [hmem] with t ht
      rcases le_or_gt t 0 with ht0 | ht0
      · rw [controlledSIRTraj_of_nonpos β γ r x y ht0, clampReal_of_le_left hT ht0,
          hc.forwardSol_initial]
      · rw [controlledSIRTraj_eq_forwardSol β γ x y hr hT ⟨ht0.le, ht.le⟩,
          clampReal_eq_self ht0.le ht.le]
    exact (hg.continuousAt univ_mem).congr_of_eventuallyEq heq
  · have heq : controlledSIRTraj β γ r x y = fun _ ↦ stateVec x y := by
      ext t i; simp [controlledSIRTraj, hr]
    rw [heq]
    exact continuous_const

/-- Continuity of $S^r$ on $\mathbb{R}$. -/
theorem continuous_controlledSIRS (β γ : ℝ) (r : ℝ → ℝ) (x y : ℝ) :
    Continuous (controlledSIRS β γ r x y) :=
  (coordCLM 0).continuous.comp (continuous_controlledSIRTraj β γ r x y)

/-- Continuity of $I^r$ on $\mathbb{R}$. -/
theorem continuous_controlledSIRI (β γ : ℝ) (r : ℝ → ℝ) (x y : ℝ) :
    Continuous (controlledSIRI β γ r x y) :=
  (coordCLM 1).continuous.comp (continuous_controlledSIRTraj β γ r x y)

private lemma clamped_eq_of_mem (β γ x y : ℝ) {r : ℝ → ℝ} (hr : Measurable r) {t : ℝ}
    (ht : 0 ≤ t) :
    controlledSIRTraj β γ r x y t =
      stateVec x y +
        ∫ s in (0 : ℝ)..t, clampedSIRField β γ x y r s (controlledSIRTraj β γ r x y s) := by
  have hc := isCaratheodory_clampedSIRField β γ x y hr t ht
  rw [controlledSIRTraj_eq_forwardSol β γ x y hr ht ⟨ht, le_rfl⟩,
    hc.forwardSol_eq_add_intervalIntegral (stateVec x y) t ⟨ht, le_rfl⟩]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht] at hs
  rw [controlledSIRTraj_eq_forwardSol β γ x y hr ht hs]

private lemma clampedField_integrable (β γ x y : ℝ) {r : ℝ → ℝ} (hr : Measurable r)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable
      (fun s ↦ clampedSIRField β γ x y r s (controlledSIRTraj β γ r x y s)) volume a b := by
  have hc := isCaratheodory_clampedSIRField β γ x y hr b (ha.trans hab)
  have hcont : ContinuousOn (controlledSIRTraj β γ r x y) (Icc 0 b) :=
    (continuous_controlledSIRTraj β γ r x y).continuousOn
  have hint := (hc.integrableOn_comp hcont).mono_set (Icc_subset_Icc ha le_rfl)
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hint

private lemma clm_comp_intervalIntegrable (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun s ↦ L (f s)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab] at hf ⊢
  exact L.integrable_comp hf

/-- Nonnegativity $S^r(t) \ge 0$ for all $t \ge 0$ when $x \ge 0$. -/
theorem controlledSIRS_nonneg {β γ : ℝ} {r : ℝ → ℝ} (hr : r ∈ admissibleControls)
    {x y : ℝ} (hx : 0 ≤ x) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ controlledSIRS β γ r x y t := by
  by_contra hlt
  push Not at hlt
  let E : Set ℝ := {s ∈ Icc 0 t | 0 ≤ controlledSIRS β γ r x y s}
  have hE_ne : E.Nonempty := ⟨0, ⟨le_rfl, ht⟩, by simp [hx]⟩
  have hE_bdd : BddAbove E := ⟨t, fun _ hs ↦ hs.1.2⟩
  have hE_closed : IsClosed E :=
    isClosed_Icc.inter (isClosed_le continuous_const (continuous_controlledSIRS β γ r x y))
  set t₀ := sSup E
  have ht₀_mem : t₀ ∈ E := hE_closed.csSup_mem hE_ne hE_bdd
  have ht₀_lt : t₀ < t := lt_of_le_of_ne ht₀_mem.1.2 (fun heq ↦ by linarith [heq ▸ ht₀_mem.2])
  have hneg_after : ∀ s ∈ Ioc t₀ t, controlledSIRS β γ r x y s < 0 := by
    intro s hs
    by_contra hge
    push Not at hge
    exact not_le_of_gt hs.1 (le_csSup hE_bdd ⟨⟨ht₀_mem.1.1.trans hs.1.le, hs.2⟩, hge⟩)
  have h0_at : controlledSIRS β γ r x y t₀ = 0 := by
    refine le_antisymm ?_ ht₀_mem.2
    by_contra hpos
    push Not at hpos
    have hev : ∀ᶠ s in 𝓝 t₀, 0 < controlledSIRS β γ r x y s :=
      (continuous_controlledSIRS β γ r x y).continuousAt.eventually (Ioi_mem_nhds hpos)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, _, hball⟩ := hev
    set s₁ := min t (t₀ + δ / 2)
    have hs₁_gt : t₀ < s₁ := lt_min ht₀_lt (by linarith)
    have hs₁_le : s₁ ≤ t := min_le_left _ _
    have hs₁_dist : dist s₁ t₀ < δ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith [min_le_right t (t₀ + δ / 2)]
    linarith [hneg_after s₁ ⟨hs₁_gt, hs₁_le⟩, hball hs₁_dist]
  have heq_t := congrArg (coordCLM 0) (clamped_eq_of_mem β γ x y hr.1 ht)
  have heq_t₀ := congrArg (coordCLM 0) (clamped_eq_of_mem β γ x y hr.1 ht₀_mem.1.1)
  rw [map_add, ← (coordCLM 0).intervalIntegral_comp_comm
    (clampedField_integrable β γ x y hr.1 le_rfl ht)] at heq_t
  rw [map_add, ← (coordCLM 0).intervalIntegral_comp_comm
    (clampedField_integrable β γ x y hr.1 le_rfl ht₀_mem.1.1)] at heq_t₀
  simp only [coordCLM_apply, stateVec_zero, ← controlledSIRS_def] at heq_t heq_t₀
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (clm_comp_intervalIntegrable (coordCLM 0) ht₀_mem.1.1
      (clampedField_integrable β γ x y hr.1 le_rfl ht₀_mem.1.1))
    (clm_comp_intervalIntegrable (coordCLM 0) ht₀_lt.le
      (clampedField_integrable β γ x y hr.1 ht₀_mem.1.1 ht₀_lt.le))).symm
  simp only [coordCLM_apply] at hsplit
  have htail : (∫ s in t₀..t,
      (clampedSIRField β γ x y r s (controlledSIRTraj β γ r x y s)) 0) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_).trans
      intervalIntegral.integral_zero
    rw [uIcc_of_le ht₀_lt.le] at hs
    have hs_le : controlledSIRS β γ r x y s ≤ 0 := by
      rcases eq_or_lt_of_le hs.1 with rfl | hgt
      · exact h0_at.le
      · exact (hneg_after s ⟨hgt, hs.2⟩).le
    have hcl0 : clampReal 0 (max x 0) (controlledSIRTraj β γ r x y s 0) = 0 :=
      clampReal_of_le_left (le_max_right x 0) hs_le
    simp [clampedSIRField, hcl0]
  linarith

/-- Nonnegativity $I^r(t) \ge 0$ for all $t \ge 0$ when $y \ge 0$. -/
theorem controlledSIRI_nonneg {β γ : ℝ} {r : ℝ → ℝ} (hr : r ∈ admissibleControls)
    {x y : ℝ} (hy : 0 ≤ y) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ controlledSIRI β γ r x y t := by
  by_contra hlt
  push Not at hlt
  let E : Set ℝ := {s ∈ Icc 0 t | 0 ≤ controlledSIRI β γ r x y s}
  have hE_ne : E.Nonempty := ⟨0, ⟨le_rfl, ht⟩, by simp [hy]⟩
  have hE_bdd : BddAbove E := ⟨t, fun _ hs ↦ hs.1.2⟩
  have hE_closed : IsClosed E :=
    isClosed_Icc.inter (isClosed_le continuous_const (continuous_controlledSIRI β γ r x y))
  set t₀ := sSup E
  have ht₀_mem : t₀ ∈ E := hE_closed.csSup_mem hE_ne hE_bdd
  have ht₀_lt : t₀ < t := lt_of_le_of_ne ht₀_mem.1.2 (fun heq ↦ by linarith [heq ▸ ht₀_mem.2])
  have hneg_after : ∀ s ∈ Ioc t₀ t, controlledSIRI β γ r x y s < 0 := by
    intro s hs
    by_contra hge
    push Not at hge
    exact not_le_of_gt hs.1 (le_csSup hE_bdd ⟨⟨ht₀_mem.1.1.trans hs.1.le, hs.2⟩, hge⟩)
  have h0_at : controlledSIRI β γ r x y t₀ = 0 := by
    refine le_antisymm ?_ ht₀_mem.2
    by_contra hpos
    push Not at hpos
    have hev : ∀ᶠ s in 𝓝 t₀, 0 < controlledSIRI β γ r x y s :=
      (continuous_controlledSIRI β γ r x y).continuousAt.eventually (Ioi_mem_nhds hpos)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, _, hball⟩ := hev
    set s₁ := min t (t₀ + δ / 2)
    have hs₁_gt : t₀ < s₁ := lt_min ht₀_lt (by linarith)
    have hs₁_le : s₁ ≤ t := min_le_left _ _
    have hs₁_dist : dist s₁ t₀ < δ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith [min_le_right t (t₀ + δ / 2)]
    linarith [hneg_after s₁ ⟨hs₁_gt, hs₁_le⟩, hball hs₁_dist]
  have heq_t := congrArg (coordCLM 1) (clamped_eq_of_mem β γ x y hr.1 ht)
  have heq_t₀ := congrArg (coordCLM 1) (clamped_eq_of_mem β γ x y hr.1 ht₀_mem.1.1)
  rw [map_add, ← (coordCLM 1).intervalIntegral_comp_comm
    (clampedField_integrable β γ x y hr.1 le_rfl ht)] at heq_t
  rw [map_add, ← (coordCLM 1).intervalIntegral_comp_comm
    (clampedField_integrable β γ x y hr.1 le_rfl ht₀_mem.1.1)] at heq_t₀
  simp only [coordCLM_apply, stateVec_one, ← controlledSIRI_def] at heq_t heq_t₀
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (clm_comp_intervalIntegrable (coordCLM 1) ht₀_mem.1.1
      (clampedField_integrable β γ x y hr.1 le_rfl ht₀_mem.1.1))
    (clm_comp_intervalIntegrable (coordCLM 1) ht₀_lt.le
      (clampedField_integrable β γ x y hr.1 ht₀_mem.1.1 ht₀_lt.le))).symm
  simp only [coordCLM_apply] at hsplit
  have htail : (∫ s in t₀..t,
      (clampedSIRField β γ x y r s (controlledSIRTraj β γ r x y s)) 1) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_).trans
      intervalIntegral.integral_zero
    rw [uIcc_of_le ht₀_lt.le] at hs
    have hi_le : controlledSIRI β γ r x y s ≤ 0 := by
      rcases eq_or_lt_of_le hs.1 with rfl | hgt
      · exact h0_at.le
      · exact (hneg_after s ⟨hgt, hs.2⟩).le
    have hcl1 : clampReal 0 (max x 0 + max y 0) (controlledSIRTraj β γ r x y s 1) = 0 :=
      clampReal_of_le_left (add_nonneg (le_max_right x 0) (le_max_right y 0)) hi_le
    simp [clampedSIRField, hcl1]
  linarith

/-- Susceptible population $S^r$ is antitone on $[0, \infty)$ for $\beta > 0$. -/
theorem antitoneOn_controlledSIRS {β γ : ℝ} (hβ : 0 < β) {r : ℝ → ℝ}
    (hr : r ∈ admissibleControls) (x y : ℝ) :
    AntitoneOn (controlledSIRS β γ r x y) (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hle
  have heq₁ := congrArg (coordCLM 0) (clamped_eq_of_mem β γ x y hr.1 ht₁)
  have heq₂ := congrArg (coordCLM 0) (clamped_eq_of_mem β γ x y hr.1 ht₂)
  rw [map_add, ← (coordCLM 0).intervalIntegral_comp_comm
    (clampedField_integrable β γ x y hr.1 le_rfl ht₁)] at heq₁
  rw [map_add, ← (coordCLM 0).intervalIntegral_comp_comm
    (clampedField_integrable β γ x y hr.1 le_rfl ht₂)] at heq₂
  simp only [coordCLM_apply, stateVec_zero, ← controlledSIRS_def] at heq₁ heq₂
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (clm_comp_intervalIntegrable (coordCLM 0) ht₁
      (clampedField_integrable β γ x y hr.1 le_rfl ht₁))
    (clm_comp_intervalIntegrable (coordCLM 0) hle
      (clampedField_integrable β γ x y hr.1 ht₁ hle))
  simp only [coordCLM_apply] at hsplit
  have hnonpos : ∫ s in t₁..t₂,
      (clampedSIRField β γ x y r s (controlledSIRTraj β γ r x y s)) 0 ≤ 0 := by
    rw [← neg_nonneg, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg hle fun s _ ↦ neg_nonneg.mpr ?_
    have hs0 : 0 ≤ clampReal 0 (max x 0) (controlledSIRTraj β γ r x y s 0) :=
      le_clampReal_left _ _ _
    have hi0 : 0 ≤ clampReal 0 (max x 0 + max y 0) (controlledSIRTraj β γ r x y s 1) :=
      le_clampReal_left _ _ _
    have hrt0 : 0 ≤ clampReal 0 1 (r s) := le_clampReal_left _ _ _
    simp only [clampedSIRField, stateVec_zero]
    nlinarith [mul_nonneg hβ.le hs0]
  linarith

/-- Upper bound $S^r(t) \le x$ for all $t \ge 0$ when $\beta > 0$. -/
theorem controlledSIRS_le_init {β γ : ℝ} (hβ : 0 < β) {r : ℝ → ℝ}
    (hr : r ∈ admissibleControls) (x y : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    controlledSIRS β γ r x y t ≤ x := by
  simpa using antitoneOn_controlledSIRS hβ hr x y (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht

/-- Total active population $S^r + I^r$ is antitone on $[0, \infty)$ for $\gamma > 0$. -/
theorem antitoneOn_controlledSIRS_add_I {β γ : ℝ} (hγ : 0 < γ) {r : ℝ → ℝ}
    (hr : r ∈ admissibleControls) (x y : ℝ) :
    AntitoneOn (fun t ↦ controlledSIRS β γ r x y t + controlledSIRI β γ r x y t) (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hle
  let sumCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := coordCLM 0 + coordCLM 1
  have heq₁ := congrArg sumCLM (clamped_eq_of_mem β γ x y hr.1 ht₁)
  have heq₂ := congrArg sumCLM (clamped_eq_of_mem β γ x y hr.1 ht₂)
  rw [map_add, ← sumCLM.intervalIntegral_comp_comm
    (clampedField_integrable β γ x y hr.1 le_rfl ht₁)] at heq₁
  rw [map_add, ← sumCLM.intervalIntegral_comp_comm
    (clampedField_integrable β γ x y hr.1 le_rfl ht₂)] at heq₂
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (clm_comp_intervalIntegrable sumCLM ht₁
      (clampedField_integrable β γ x y hr.1 le_rfl ht₁))
    (clm_comp_intervalIntegrable sumCLM hle
      (clampedField_integrable β γ x y hr.1 ht₁ hle))
  simp only [sumCLM, add_apply,
    coordCLM_apply, stateVec_zero, stateVec_one, ← controlledSIRS_def,
    ← controlledSIRI_def] at heq₁ heq₂ hsplit
  have hnonpos : ∫ s in t₁..t₂,
      (clampedSIRField β γ x y r s (controlledSIRTraj β γ r x y s) 0 +
        clampedSIRField β γ x y r s (controlledSIRTraj β γ r x y s) 1) ≤ 0 := by
    rw [← neg_nonneg, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg hle fun s _ ↦ neg_nonneg.mpr ?_
    have hs0 : 0 ≤ clampReal 0 (max x 0) (controlledSIRTraj β γ r x y s 0) :=
      le_clampReal_left _ _ _
    have hi0 : 0 ≤ clampReal 0 (max x 0 + max y 0) (controlledSIRTraj β γ r x y s 1) :=
      le_clampReal_left _ _ _
    have hrt0 : 0 ≤ clampReal 0 1 (r s) := le_clampReal_left _ _ _
    simp only [clampedSIRField, stateVec_zero, stateVec_one]
    nlinarith
  linarith

/-- Conservation bound $S^r(t) + I^r(t) \le x + y$ for all $t \ge 0$. -/
theorem controlledSIRS_add_I_le_init {β γ : ℝ} (hγ : 0 < γ) {r : ℝ → ℝ}
    (hr : r ∈ admissibleControls) (x y : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    controlledSIRS β γ r x y t + controlledSIRI β γ r x y t ≤ x + y := by
  simpa using antitoneOn_controlledSIRS_add_I hγ hr x y (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht

/-- Upper bound $I^r(t) \le x + y$ for all $t \ge 0$. -/
theorem controlledSIRI_le_init_sum {β γ : ℝ} (hγ : 0 < γ) {r : ℝ → ℝ}
    (hr : r ∈ admissibleControls) {x y : ℝ} (hx : 0 ≤ x) {t : ℝ} (ht : 0 ≤ t) :
    controlledSIRI β γ r x y t ≤ x + y :=
  le_trans (by linarith [controlledSIRS_nonneg (β := β) (γ := γ) hr hx (y := y) ht])
    (controlledSIRS_add_I_le_init hγ hr x y ht)

private lemma clampedSIRField_eq_sirField {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    {r : ℝ → ℝ} (hr : r ∈ admissibleControls) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    {s : ℝ} (hs : 0 ≤ s) :
    clampedSIRField β γ x y r s (controlledSIRTraj β γ r x y s) =
      sirField β γ r s (controlledSIRTraj β γ r x y s) := by
  have hs0 := controlledSIRS_nonneg (β := β) (γ := γ) hr hx (y := y) hs
  have hsx := controlledSIRS_le_init (γ := γ) hβ hr x y hs
  have hi0 := controlledSIRI_nonneg (β := β) (γ := γ) hr (x := x) hy hs
  have hixy := controlledSIRI_le_init_sum (β := β) hγ hr hx (y := y) hs
  have hrt := hr.2 s hs
  have hclS : clampReal 0 (max x 0) (controlledSIRTraj β γ r x y s 0) =
      controlledSIRTraj β γ r x y s 0 :=
    clampReal_eq_self hs0 (hsx.trans (le_max_left x 0))
  have hclI : clampReal 0 (max x 0 + max y 0) (controlledSIRTraj β γ r x y s 1) =
      controlledSIRTraj β γ r x y s 1 :=
    clampReal_eq_self hi0 (hixy.trans (add_le_add (le_max_left x 0) (le_max_left y 0)))
  have hclR : clampReal 0 1 (r s) = r s := clampReal_eq_self hrt.1 hrt.2
  simp [clampedSIRField, sirField, hclS, hclI, hclR]

/-- `controlledSIRTraj` is a global Carathéodory solution of the exact controlled SIR ODE
`\eqref{eq:controlled_raw}` on $[0, \infty)$. -/
theorem isControlledSIRSol_controlledSIRTraj {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    {r : ℝ → ℝ} (hr : r ∈ admissibleControls) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    IsControlledSIRSol β γ r x y (controlledSIRTraj β γ r x y) := by
  refine ⟨(continuous_controlledSIRTraj β γ r x y).continuousOn, fun t ht ↦ ?_⟩
  rw [clamped_eq_of_mem β γ x y hr.1 ht]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht] at hs
  exact clampedSIRField_eq_sirField hβ hγ hr hx hy hs.1

/-- Interval integrability of the controlled SIR vector field along any continuous curve. -/
lemma intervalIntegrable_sirField_of_continuousOn {β γ : ℝ} {r : ℝ → ℝ}
    (hr : r ∈ admissibleControls) {z : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hz : ContinuousOn z (Icc a b)) :
    IntervalIntegrable (fun s ↦ sirField β γ r s (z s)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  have hz0 : ContinuousOn (fun s ↦ z s 0) (Icc a b) := (coordCLM 0).continuous.comp_continuousOn hz
  have hz1 : ContinuousOn (fun s ↦ z s 1) (Icc a b) := (coordCLM 1).continuous.comp_continuousOn hz
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hz0
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hz1
  set B := |β| * max M₀ 0 * max M₁ 0 + max M₀ 0 +
    |β| * max M₀ 0 * max M₁ 0 + |γ| * max M₁ 0
  have hmeas : AEStronglyMeasurable (fun s ↦ sirField β γ r s (z s))
      (volume.restrict (Icc a b)) := by
    have hc0 : AEStronglyMeasurable (fun s ↦ -β * z s 0 * z s 1 - r s * z s 0)
        (volume.restrict (Icc a b)) :=
      (((continuousOn_const.mul hz0).mul hz1).aestronglyMeasurable measurableSet_Icc).sub
        (hr.1.aestronglyMeasurable.mul (hz0.aestronglyMeasurable measurableSet_Icc))
    have hc1 : AEStronglyMeasurable (fun s ↦ β * z s 0 * z s 1 - γ * z s 1)
        (volume.restrict (Icc a b)) :=
      (((continuousOn_const.mul hz0).mul hz1).sub
        (continuousOn_const.mul hz1)).aestronglyMeasurable measurableSet_Icc
    exact continuous_stateVec.comp_aestronglyMeasurable (hc0.prodMk hc1)
  refine (integrableOn_const (C := B) (hs := measure_Icc_lt_top.ne)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have h0b : |z s 0| ≤ max M₀ 0 := (hM₀ s hs).trans (le_max_left _ _)
  have h1b : |z s 1| ≤ max M₁ 0 := (hM₁ s hs).trans (le_max_left _ _)
  have hrb : |r s| ≤ 1 := by
    have hm := hr.2 s (ha.trans hs.1)
    rw [abs_of_nonneg hm.1]
    exact hm.2
  have hm0_nn : 0 ≤ max M₀ 0 := le_max_right _ _
  have hm1_nn : 0 ≤ max M₁ 0 := le_max_right _ _
  have ha0 : |-β * z s 0 * z s 1 - r s * z s 0| ≤ |β| * max M₀ 0 * max M₁ 0 + max M₀ 0 := by
    have heq : -β * z s 0 * z s 1 - r s * z s 0 = (-β) * (z s 0 * z s 1) + (-r s) * z s 0 := by ring
    rw [heq]
    calc |(-β) * (z s 0 * z s 1) + (-r s) * z s 0|
        ≤ |β| * (|z s 0| * |z s 1|) + |r s| * |z s 0| := by
          simpa only [abs_mul, abs_neg] using
            abs_add_le ((-β) * (z s 0 * z s 1)) ((-r s) * z s 0)
      _ ≤ |β| * (max M₀ 0 * max M₁ 0) + 1 * max M₀ 0 := by gcongr
      _ = |β| * max M₀ 0 * max M₁ 0 + max M₀ 0 := by ring
  have ha1 : |β * z s 0 * z s 1 - γ * z s 1| ≤ |β| * max M₀ 0 * max M₁ 0 + |γ| * max M₁ 0 := by
    have heq : β * z s 0 * z s 1 - γ * z s 1 = β * (z s 0 * z s 1) + (-γ) * z s 1 := by ring
    rw [heq]
    calc |β * (z s 0 * z s 1) + (-γ) * z s 1|
        ≤ |β| * (|z s 0| * |z s 1|) + |γ| * |z s 1| := by
          simpa only [abs_mul, abs_neg] using
            abs_add_le (β * (z s 0 * z s 1)) ((-γ) * z s 1)
      _ ≤ |β| * (max M₀ 0 * max M₁ 0) + |γ| * max M₁ 0 := by gcongr
      _ = |β| * max M₀ 0 * max M₁ 0 + |γ| * max M₁ 0 := by ring
  exact (norm_stateVec_le_add_abs _ _).trans (by linarith)

/-- Global uniqueness of Carathéodory solutions to `\eqref{eq:controlled_raw}` on $[0, \infty)$ via
$L^1$ Grönwall. -/
theorem eq_controlledSIRTraj_of_isControlledSIRSol {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    {r : ℝ → ℝ} (hr : r ∈ admissibleControls) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    {z : ℝ → EuclideanSpace ℝ (Fin 2)} (hz : IsControlledSIRSol β γ r x y z)
    {t : ℝ} (ht : 0 ≤ t) :
    z t = controlledSIRTraj β γ r x y t := by
  have hw := isControlledSIRSol_controlledSIRTraj hβ hγ hr hx hy
  have hsub_t : Icc 0 t ⊆ Ici 0 := Icc_subset_Ici_self
  obtain ⟨Mz, hMz⟩ := isCompact_Icc.exists_bound_of_continuousOn (hz.1.mono hsub_t)
  obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn (hw.1.mono hsub_t)
  set B := max Mz 0 + max Mw 0
  set L := 2 * β * B + γ + 1
  have hL_nn : 0 ≤ L := by positivity
  have hdiff_cont : ContinuousOn (fun s ↦ ‖z s - controlledSIRTraj β γ r x y s‖) (Icc 0 t) :=
    ((hz.1.mono hsub_t).sub (hw.1.mono hsub_t)).norm
  have hle : ∀ s ∈ Icc 0 t,
      ‖z s - controlledSIRTraj β γ r x y s‖ ≤
        0 + ∫ u in (0 : ℝ)..s, L * ‖z u - controlledSIRTraj β γ r x y u‖ := by
    intro s hs
    rw [zero_add, hz.2 s hs.1, hw.2 s hs.1, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub
        (intervalIntegrable_sirField_of_continuousOn (β := β) (γ := γ) hr le_rfl hs.1
          (hz.1.mono Icc_subset_Ici_self))
        (intervalIntegrable_sirField_of_continuousOn (β := β) (γ := γ) hr le_rfl hs.1
          (hw.1.mono Icc_subset_Ici_self))]
    refine (intervalIntegral.norm_integral_le_integral_norm hs.1).trans ?_
    refine intervalIntegral.integral_mono_on hs.1
      (((intervalIntegrable_sirField_of_continuousOn (β := β) (γ := γ) hr le_rfl hs.1
        (hz.1.mono Icc_subset_Ici_self)).sub
        (intervalIntegrable_sirField_of_continuousOn (β := β) (γ := γ) hr le_rfl hs.1
          (hw.1.mono Icc_subset_Ici_self))).norm)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
        ((hdiff_cont.mono (Icc_subset_Icc_right hs.2)).const_mul L |>.integrableOn_Icc))
      fun u hu ↦ ?_
    have hut : u ∈ Icc 0 t := ⟨hu.1, hu.2.trans hs.2⟩
    have hzu0 : |z u 0| ≤ max Mz 0 :=
      (abs_coord_zero_le_norm (z u)).trans ((hMz u hut).trans (le_max_left _ _))
    have hzu1 : |z u 1| ≤ max Mz 0 :=
      (abs_coord_one_le_norm (z u)).trans ((hMz u hut).trans (le_max_left _ _))
    have hwu0 : |controlledSIRTraj β γ r x y u 0| ≤ max Mw 0 :=
      (abs_coord_zero_le_norm _).trans ((hMw u hut).trans (le_max_left _ _))
    have hwu1 : |controlledSIRTraj β γ r x y u 1| ≤ max Mw 0 :=
      (abs_coord_one_le_norm _).trans ((hMw u hut).trans (le_max_left _ _))
    have hru : |r u| ≤ 1 := by
      rw [abs_of_nonneg (hr.2 u hu.1).1]
      exact (hr.2 u hu.1).2
    set dz := z u - controlledSIRTraj β γ r x y u
    have hd0 : |z u 0 - controlledSIRTraj β γ r x y u 0| ≤ ‖dz‖ := abs_coord_zero_le_norm dz
    have hd1 : |z u 1 - controlledSIRTraj β γ r x y u 1| ≤ ‖dz‖ := abs_coord_one_le_norm dz
    have hm_nn : 0 ≤ max Mz 0 := le_max_right _ _
    have hmw_nn : 0 ≤ max Mw 0 := le_max_right _ _
    have hp : |z u 0 * z u 1 -
        controlledSIRTraj β γ r x y u 0 * controlledSIRTraj β γ r x y u 1| ≤ B * ‖dz‖ := by
      have heq : z u 0 * z u 1 -
          controlledSIRTraj β γ r x y u 0 * controlledSIRTraj β γ r x y u 1 =
          (z u 0 - controlledSIRTraj β γ r x y u 0) * z u 1 +
            controlledSIRTraj β γ r x y u 0 *
              (z u 1 - controlledSIRTraj β γ r x y u 1) := by ring
      rw [heq]
      calc |(z u 0 - controlledSIRTraj β γ r x y u 0) * z u 1 +
              controlledSIRTraj β γ r x y u 0 * (z u 1 - controlledSIRTraj β γ r x y u 1)|
          ≤ |(z u 0 - controlledSIRTraj β γ r x y u 0) * z u 1| +
              |controlledSIRTraj β γ r x y u 0 *
                (z u 1 - controlledSIRTraj β γ r x y u 1)| := abs_add_le _ _
        _ = |z u 0 - controlledSIRTraj β γ r x y u 0| * |z u 1| +
              |controlledSIRTraj β γ r x y u 0| *
                |z u 1 - controlledSIRTraj β γ r x y u 1| := by simp only [abs_mul]
        _ ≤ ‖dz‖ * max Mz 0 + max Mw 0 * ‖dz‖ :=
            add_le_add (mul_le_mul hd0 hzu1 (abs_nonneg _) (norm_nonneg _))
              (mul_le_mul hwu0 hd1 (abs_nonneg _) hmw_nn)
        _ = B * ‖dz‖ := by ring
    rw [sirField_def, sirField_def, stateVec_sub]
    refine (norm_stateVec_le_add_abs _ _).trans ?_
    have hc0 : |(-β * z u 0 * z u 1 - r u * z u 0) -
        (-β * controlledSIRTraj β γ r x y u 0 * controlledSIRTraj β γ r x y u 1 -
          r u * controlledSIRTraj β γ r x y u 0)| ≤ (β * B + 1) * ‖dz‖ := by
      have heq : (-β * z u 0 * z u 1 - r u * z u 0) -
          (-β * controlledSIRTraj β γ r x y u 0 * controlledSIRTraj β γ r x y u 1 -
            r u * controlledSIRTraj β γ r x y u 0) =
          (-(β * (z u 0 * z u 1 -
            controlledSIRTraj β γ r x y u 0 * controlledSIRTraj β γ r x y u 1))) +
            (-(r u * (z u 0 - controlledSIRTraj β γ r x y u 0))) := by ring
      rw [heq]
      calc |-(β * (z u 0 * z u 1 -
              controlledSIRTraj β γ r x y u 0 * controlledSIRTraj β γ r x y u 1)) +
              -(r u * (z u 0 - controlledSIRTraj β γ r x y u 0))|
          ≤ |-(β * (z u 0 * z u 1 -
              controlledSIRTraj β γ r x y u 0 * controlledSIRTraj β γ r x y u 1))| +
              |-(r u * (z u 0 - controlledSIRTraj β γ r x y u 0))| := abs_add_le _ _
        _ = β * |z u 0 * z u 1 -
              controlledSIRTraj β γ r x y u 0 * controlledSIRTraj β γ r x y u 1| +
              |r u| * |z u 0 - controlledSIRTraj β γ r x y u 0| := by
            simp only [abs_neg, abs_mul, abs_of_pos hβ]
        _ ≤ β * (B * ‖dz‖) + 1 * ‖dz‖ :=
            add_le_add (mul_le_mul_of_nonneg_left hp hβ.le)
              (mul_le_mul hru hd0 (abs_nonneg _) zero_le_one)
        _ = (β * B + 1) * ‖dz‖ := by ring
    have hc1 : |(β * z u 0 * z u 1 - γ * z u 1) -
        (β * controlledSIRTraj β γ r x y u 0 * controlledSIRTraj β γ r x y u 1 -
          γ * controlledSIRTraj β γ r x y u 1)| ≤ (β * B + γ) * ‖dz‖ := by
      have heq : (β * z u 0 * z u 1 - γ * z u 1) -
          (β * controlledSIRTraj β γ r x y u 0 * controlledSIRTraj β γ r x y u 1 -
            γ * controlledSIRTraj β γ r x y u 1) =
          (β * (z u 0 * z u 1 -
            controlledSIRTraj β γ r x y u 0 * controlledSIRTraj β γ r x y u 1)) +
            (-(γ * (z u 1 - controlledSIRTraj β γ r x y u 1))) := by ring
      rw [heq]
      calc |β * (z u 0 * z u 1 -
              controlledSIRTraj β γ r x y u 0 * controlledSIRTraj β γ r x y u 1) +
              -(γ * (z u 1 - controlledSIRTraj β γ r x y u 1))|
          ≤ |β * (z u 0 * z u 1 -
              controlledSIRTraj β γ r x y u 0 * controlledSIRTraj β γ r x y u 1)| +
              |-(γ * (z u 1 - controlledSIRTraj β γ r x y u 1))| := abs_add_le _ _
        _ = β * |z u 0 * z u 1 -
              controlledSIRTraj β γ r x y u 0 * controlledSIRTraj β γ r x y u 1| +
              γ * |z u 1 - controlledSIRTraj β γ r x y u 1| := by
            simp only [abs_neg, abs_mul, abs_of_pos hβ, abs_of_pos hγ]
        _ ≤ β * (B * ‖dz‖) + γ * ‖dz‖ :=
            add_le_add (mul_le_mul_of_nonneg_left hp hβ.le)
              (mul_le_mul_of_nonneg_left hd1 hγ.le)
        _ = (β * B + γ) * ‖dz‖ := by ring
    linarith
  have hgron := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hdiff_cont
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (Eventually.of_forall fun _ ↦ hL_nn) hle t ⟨ht, le_rfl⟩
  rw [zero_mul] at hgron
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hgron)

/-! ### 4. Derivatives, Exponential Formulas, Semigroup Property, and Positivity -/

/-- Exact coordinate integral equation for $S^r(t)$ on $[0, \infty)$. -/
theorem controlledSIRS_eq_add_integral {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    {r : ℝ → ℝ} (hr : r ∈ admissibleControls) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    {t : ℝ} (ht : 0 ≤ t) :
    controlledSIRS β γ r x y t =
      x + ∫ s in (0 : ℝ)..t,
        (-β * controlledSIRS β γ r x y s * controlledSIRI β γ r x y s -
          r s * controlledSIRS β γ r x y s) := by
  have hsol := (isControlledSIRSol_controlledSIRTraj hβ hγ hr hx hy).2 t ht
  have h0 := congrArg (coordCLM 0) hsol
  rw [map_add, ← (coordCLM 0).intervalIntegral_comp_comm
    (intervalIntegrable_sirField_of_continuousOn (β := β) (γ := γ) hr le_rfl ht
      (continuous_controlledSIRTraj β γ r x y).continuousOn)] at h0
  simpa only [Function.comp_def, coordCLM_apply, stateVec_zero, sirField_zero,
    ← controlledSIRS_def, ← controlledSIRI_def] using h0

/-- Exact coordinate integral equation for $I^r(t)$ on $[0, \infty)$. -/
theorem controlledSIRI_eq_add_integral {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    {r : ℝ → ℝ} (hr : r ∈ admissibleControls) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    {t : ℝ} (ht : 0 ≤ t) :
    controlledSIRI β γ r x y t =
      y + ∫ s in (0 : ℝ)..t,
        (β * controlledSIRS β γ r x y s * controlledSIRI β γ r x y s -
          γ * controlledSIRI β γ r x y s) := by
  have hsol := (isControlledSIRSol_controlledSIRTraj hβ hγ hr hx hy).2 t ht
  have h1 := congrArg (coordCLM 1) hsol
  rw [map_add, ← (coordCLM 1).intervalIntegral_comp_comm
    (intervalIntegrable_sirField_of_continuousOn (β := β) (γ := γ) hr le_rfl ht
      (continuous_controlledSIRTraj β γ r x y).continuousOn)] at h1
  simpa only [Function.comp_def, coordCLM_apply, stateVec_one, sirField_one,
    ← controlledSIRS_def, ← controlledSIRI_def] using h1

/-- Classical time derivative of $I^r$ within $[0, \infty)$ at every $t \ge 0$. -/
theorem hasDerivWithinAt_controlledSIRI {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    {r : ℝ → ℝ} (hr : r ∈ admissibleControls) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (controlledSIRI β γ r x y)
      (β * controlledSIRS β γ r x y t * controlledSIRI β γ r x y t -
        γ * controlledSIRI β γ r x y t) (Ici 0) t := by
  let g : ℝ → ℝ := fun s ↦
    β * controlledSIRS β γ r x y s * controlledSIRI β γ r x y s -
      γ * controlledSIRI β γ r x y s
  have hg : Continuous g :=
    ((continuous_const.mul (continuous_controlledSIRS β γ r x y)).mul
      (continuous_controlledSIRI β γ r x y)).sub
      (continuous_const.mul (continuous_controlledSIRI β γ r x y))
  have hd : HasDerivAt (fun u ↦ y + ∫ s in (0 : ℝ)..u, g s) (g t) t := by
    simpa only [zero_add] using (hg.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add y
  exact hd.hasDerivWithinAt.congr
    (fun u hu ↦ controlledSIRI_eq_add_integral hβ hγ hr hx hy hu)
    (controlledSIRI_eq_add_integral hβ hγ hr hx hy ht)

/-- Classical everywhere differentiability of $I^r$ on $(0, \infty)$. -/
theorem hasDerivAt_controlledSIRI {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    {r : ℝ → ℝ} (hr : r ∈ admissibleControls) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (controlledSIRI β γ r x y)
      (β * controlledSIRS β γ r x y t * controlledSIRI β γ r x y t -
        γ * controlledSIRI β γ r x y t) t :=
  (hasDerivWithinAt_controlledSIRI hβ hγ hr hx hy ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Exact exponential representation $I^r(t) = y \exp\left(\int_0^t (\beta S^r(s) -
\gamma)\,ds\right)$ for all $t \ge 0$. -/
theorem controlledSIRI_eq_mul_exp {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    {r : ℝ → ℝ} (hr : r ∈ admissibleControls) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    {t : ℝ} (ht : 0 ≤ t) :
    controlledSIRI β γ r x y t =
      y * Real.exp (∫ s in (0 : ℝ)..t, (β * controlledSIRS β γ r x y s - γ)) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  let a : ℝ → ℝ := fun s ↦ β * controlledSIRS β γ r x y s - γ
  let A : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, a s
  let φ : ℝ → ℝ := fun u ↦ controlledSIRI β γ r x y u * Real.exp (-A u)
  have ha : Continuous a :=
    (continuous_const.mul (continuous_controlledSIRS β γ r x y)).sub continuous_const
  have hφ_cont : Continuous φ :=
    (continuous_controlledSIRI β γ r x y).mul
      (Real.continuous_exp.comp (Continuous.neg
        (intervalIntegral.continuous_primitive (fun b₁ b₂ ↦ ha.intervalIntegrable b₁ b₂) 0)))
  have hφ_hd : ∀ u > (0 : ℝ), HasDerivAt φ 0 u := by
    intro u hu
    have hdI := hasDerivAt_controlledSIRI hβ hγ hr hx hy hu
    have hdA : HasDerivAt A (a u) u := (ha.integral_hasStrictDerivAt 0 u).hasDerivAt
    exact (hdI.mul hdA.neg.exp).congr_deriv (by dsimp only [a]; ring)
  have hconst_pos : ∀ u > (0 : ℝ), φ u = φ t := fun u hu ↦
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun v hv ↦ (hφ_hd v hv).differentiableAt.differentiableWithinAt)
      (fun v hv ↦ (hφ_hd v hv).deriv) hu ht_pos
  have hlim0 : Tendsto φ (𝓝[>] 0) (𝓝 (φ 0)) :=
    hφ_cont.continuousAt.tendsto.mono_left inf_le_left
  have hlim_t : Tendsto φ (𝓝[>] 0) (𝓝 (φ t)) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_iff.mpr
      (Eventually.of_forall fun u hu ↦ (hconst_pos u hu).symm))
  have h1 : φ t = y := by
    rw [tendsto_nhds_unique hlim_t hlim0]
    simp [φ, A]
  calc controlledSIRI β γ r x y t
      = φ t * Real.exp (A t) := by
        dsimp only [φ]
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = y * Real.exp (A t) := by rw [h1]

/-- Exact exponential representation $S^r(t) = x \exp\left(-\int_0^t (\beta I^r(s) +
r(s))\,ds\right)$ for all $t \ge 0$. -/
theorem controlledSIRS_eq_mul_exp {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    {r : ℝ → ℝ} (hr : r ∈ admissibleControls) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    {t : ℝ} (ht : 0 ≤ t) :
    controlledSIRS β γ r x y t =
      x * Real.exp (-(∫ s in (0 : ℝ)..t, (β * controlledSIRI β γ r x y s + r s))) := by
  let k : ℝ → ℝ := fun s ↦ β * controlledSIRI β γ r x y s + r s
  have hk_int : IntegrableOn k (Icc 0 t) := by
    have h1 : IntegrableOn (fun s ↦ β * controlledSIRI β γ r x y s) (Icc 0 t) :=
      (continuous_const.mul (continuous_controlledSIRI β γ r x y)).continuousOn.integrableOn_Icc
    have h2 : IntegrableOn r (Icc 0 t) := by
      refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
        hr.1.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (hr.2 s hs.1).1]
      exact (hr.2 s hs.1).2
    exact h1.add h2
  have hk_ii : IntervalIntegrable k volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr hk_int
  have hks_int : IntegrableOn (fun s ↦ -k s * controlledSIRS β γ r x y s) (Icc 0 t) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuous_controlledSIRS β γ r x y).continuousOn
    refine (hk_int.norm.mul_const (max M 0)).mono'
      (hk_int.aestronglyMeasurable.neg.mul
        ((continuous_controlledSIRS β γ r x y).continuousOn.aestronglyMeasurable
          measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [norm_mul, norm_neg]
    exact mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left _ _)) (norm_nonneg _)
  have hS_ac_ae :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := controlledSIRS β γ r x y) ht hks_int).mpr
      fun u hu ↦ by
        rw [controlledSIRS_zero, controlledSIRS_eq_add_integral hβ hγ hr hx hy hu.1]
        congr 1
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        dsimp only [k]; ring
  let K : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, k s
  let ψ : ℝ → ℝ := fun u ↦ controlledSIRS β γ r x y u * Real.exp (K u)
  have hK_ac : AbsolutelyContinuousOnInterval K 0 t :=
    hk_ii.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hψ_ac : AbsolutelyContinuousOnInterval ψ 0 t :=
    hS_ac_ae.1.mul (hK_ac.comp_of_contDiffAt fun _ _ ↦ Real.contDiff_exp.contDiffAt)
  have hψ_ae : ∀ᵐ s ∂volume.restrict (Icc 0 t), HasDerivAt ψ 0 s := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hS_ac_ae.2,
      hk_ii.ae_hasDerivAt_integral] with s hsS hsK hst
    have hdK : HasDerivAt K (k s) s := hsK (uIcc_of_le ht ▸ hst) 0 left_mem_uIcc
    exact ((hsS hst).mul hdK.exp).congr_deriv (by ring)
  have hψ_eq := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    ht (integrableOn_zero (s := Icc 0 t))).mp ⟨hψ_ac, hψ_ae⟩ t ⟨ht, le_rfl⟩
  simp only [intervalIntegral.integral_zero, add_zero] at hψ_eq
  have hψ0 : ψ 0 = x := by simp [ψ, K]
  calc controlledSIRS β γ r x y t
      = ψ t * Real.exp (-K t) := by
        dsimp only [ψ]
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ = x * Real.exp (-K t) := by rw [hψ_eq, hψ0]

/-- Strict positivity $S^r(t) > 0$ for all $t \ge 0$ when $x > 0$. -/
theorem controlledSIRS_pos {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    {r : ℝ → ℝ} (hr : r ∈ admissibleControls) {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    {t : ℝ} (ht : 0 ≤ t) :
    0 < controlledSIRS β γ r x y t := by
  rw [controlledSIRS_eq_mul_exp hβ hγ hr hx.le hy ht]
  exact mul_pos hx (Real.exp_pos _)

/-- Zero invariance $S^r(t) = 0$ for all $t \ge 0$ when $x = 0$. -/
theorem controlledSIRS_zero_init {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    {r : ℝ → ℝ} (hr : r ∈ admissibleControls) {y : ℝ} (hy : 0 ≤ y) {t : ℝ} (ht : 0 ≤ t) :
    controlledSIRS β γ r 0 y t = 0 := by
  rw [controlledSIRS_eq_mul_exp hβ hγ hr le_rfl hy ht, zero_mul]

/-- Closed-form infectious decay $I^r(t) = y e^{-\gamma t}$ when $x = 0$. -/
theorem controlledSIRI_zero_init {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    {r : ℝ → ℝ} (hr : r ∈ admissibleControls) {y : ℝ} (hy : 0 ≤ y) {t : ℝ} (ht : 0 ≤ t) :
    controlledSIRI β γ r 0 y t = y * Real.exp (-γ * t) := by
  rw [controlledSIRI_eq_mul_exp hβ hγ hr le_rfl hy ht]
  congr 2
  have hcongr : ∫ s in (0 : ℝ)..t, (β * controlledSIRS β γ r 0 y s - γ) =
      ∫ _ in (0 : ℝ)..t, (-γ) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht] at hs
    rw [controlledSIRS_zero_init hβ hγ hr hy hs.1, mul_zero, zero_sub]
  rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]

/-- Strict positivity $I^r(t) > 0$ for all $t \ge 0$ when $y > 0$. -/
theorem controlledSIRI_pos {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    {r : ℝ → ℝ} (hr : r ∈ admissibleControls) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y)
    {t : ℝ} (ht : 0 ≤ t) :
    0 < controlledSIRI β γ r x y t := by
  rw [controlledSIRI_eq_mul_exp hβ hγ hr hx hy.le ht]
  exact mul_pos hy (Real.exp_pos _)

/-- Control congruence: if $r_1 = r_2$ on $[0, T)$, their controlled SIR trajectories coincide on
$[0, T]$. -/
theorem controlledSIRTraj_congr_control (β γ : ℝ)
    {r₁ r₂ : ℝ → ℝ} (hr₁ : r₁ ∈ admissibleControls) (hr₂ : r₂ ∈ admissibleControls)
    (x y : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hcongr : ∀ s ∈ Ico 0 T, r₁ s = r₂ s) :
    EqOn (controlledSIRTraj β γ r₁ x y) (controlledSIRTraj β γ r₂ x y) (Icc 0 T) := by
  have hc₁ := isCaratheodory_clampedSIRField β γ x y hr₁.1 T hT
  have hc₂ := isCaratheodory_clampedSIRField β γ x y hr₂.1 T hT
  intro t ht
  rw [controlledSIRTraj_eq_forwardSol β γ x y hr₁.1 hT ht]
  refine (hc₂.eqOn_forwardSol_of_eq_add_intervalIntegral
    (hc₁.continuousOn_forwardSol (stateVec x y)) ?_ ht).trans
    (controlledSIRTraj_eq_forwardSol β γ x y hr₂.1 hT ht).symm
  intro u hu
  rw [hc₁.forwardSol_eq_add_intervalIntegral (stateVec x y) u hu]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  have hne_u : ∀ᵐ s : ℝ, s ≠ u := by simp [ae_iff, measure_singleton]
  filter_upwards [hne_u] with s hs_ne hs_mem
  rw [uIoc_of_le hu.1] at hs_mem
  have hs_lt : s < T := lt_of_lt_of_le (lt_of_le_of_ne hs_mem.2 hs_ne) hu.2
  simp [clampedSIRField, hcongr s ⟨hs_mem.1.le, hs_lt⟩]

/-- Coordinate control congruence for $S^r$. -/
theorem controlledSIRS_congr_control (β γ : ℝ)
    {r₁ r₂ : ℝ → ℝ} (hr₁ : r₁ ∈ admissibleControls) (hr₂ : r₂ ∈ admissibleControls)
    (x y : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hcongr : ∀ s ∈ Ico 0 T, r₁ s = r₂ s) :
    EqOn (controlledSIRS β γ r₁ x y) (controlledSIRS β γ r₂ x y) (Icc 0 T) := fun t ht ↦ by
  simpa only [coordCLM_apply, ← controlledSIRS_def] using
    congrArg (coordCLM 0) (controlledSIRTraj_congr_control β γ hr₁ hr₂ x y hT hcongr ht)

/-- Coordinate control congruence for $I^r$. -/
theorem controlledSIRI_congr_control (β γ : ℝ)
    {r₁ r₂ : ℝ → ℝ} (hr₁ : r₁ ∈ admissibleControls) (hr₂ : r₂ ∈ admissibleControls)
    (x y : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hcongr : ∀ s ∈ Ico 0 T, r₁ s = r₂ s) :
    EqOn (controlledSIRI β γ r₁ x y) (controlledSIRI β γ r₂ x y) (Icc 0 T) := fun t ht ↦ by
  simpa only [coordCLM_apply, ← controlledSIRI_def] using
    congrArg (coordCLM 1) (controlledSIRTraj_congr_control β γ hr₁ hr₂ x y hT hcongr ht)

/-- Semigroup / flow composition property of `controlledSIRTraj` under time shift. -/
theorem controlledSIRTraj_add {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    {r : ℝ → ℝ} (hr : r ∈ admissibleControls) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    controlledSIRTraj β γ r x y (t₁ + t₂) =
      controlledSIRTraj β γ (fun s ↦ r (s + t₁))
        (controlledSIRS β γ r x y t₁) (controlledSIRI β γ r x y t₁) t₂ := by
  let z : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ controlledSIRTraj β γ r x y (s + t₁)
  have hsol_orig := isControlledSIRSol_controlledSIRTraj hβ hγ hr hx hy
  have hz_sol : IsControlledSIRSol β γ (fun s ↦ r (s + t₁))
      (controlledSIRS β γ r x y t₁) (controlledSIRI β γ r x y t₁) z := by
    refine ⟨(continuous_controlledSIRTraj β γ r x y).comp (continuous_id.add continuous_const)
      |>.continuousOn, fun s hs ↦ ?_⟩
    dsimp only [z]
    rw [controlledSIRTraj_eta, hsol_orig.2 (s + t₁) (by linarith), hsol_orig.2 t₁ ht₁]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_sirField_of_continuousOn (β := β) (γ := γ) hr le_rfl ht₁
        (continuous_controlledSIRTraj β γ r x y).continuousOn)
      (intervalIntegrable_sirField_of_continuousOn (β := β) (γ := γ) hr ht₁
        (by linarith : t₁ ≤ s + t₁)
        (continuous_controlledSIRTraj β γ r x y).continuousOn)
    have hshift : (∫ u in (0 : ℝ)..s, sirField β γ (fun v ↦ r (v + t₁)) u
        (controlledSIRTraj β γ r x y (u + t₁))) =
        ∫ u in t₁..(s + t₁), sirField β γ r u (controlledSIRTraj β γ r x y u) := by
      have hfun : (fun u ↦ sirField β γ (fun v ↦ r (v + t₁)) u
          (controlledSIRTraj β γ r x y (u + t₁))) =
          fun u ↦ sirField β γ r (u + t₁) (controlledSIRTraj β γ r x y (u + t₁)) := by
        ext u i; simp [sirField]
      rw [hfun]
      simpa only [zero_add] using
        intervalIntegral.integral_comp_add_right
          (fun u ↦ sirField β γ r u (controlledSIRTraj β γ r x y u)) t₁ (a := 0) (b := s)
    rw [← hsplit, hshift, add_assoc]
  simpa only [z, add_comm t₂ t₁] using
    eq_controlledSIRTraj_of_isControlledSIRSol hβ hγ (shift_mem_admissibleControls hr ht₁)
      (controlledSIRS_nonneg (β := β) (γ := γ) hr hx (y := y) ht₁)
      (controlledSIRI_nonneg (β := β) (γ := γ) hr (x := x) hy ht₁) hz_sol ht₂

end Papers.arxiv_2502_19890
