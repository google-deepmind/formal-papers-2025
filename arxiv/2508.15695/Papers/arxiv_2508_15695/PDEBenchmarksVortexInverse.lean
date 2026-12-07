module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qifeng Hu, Shamsulhaq Basir, Inanc Senocak,
   "Conditionally adaptive augmented Lagrangian method for physics-informed learning of forward
   and inverse problems", arXiv:2508.15695 (v2), https://arxiv.org/abs/2508.15695v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15695.PECANNModels
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reversible Vortex Advection and Inverse Heat Source (ISPF) Benchmarks

Formalization of the reversible single-vortex passive-scalar advection benchmark and the inverse
space-wise heat source identification (ISPF) benchmark from Sections 4.5–4.6
(`arXiv:2508.15695v2`):
1. Reversible single-vortex stream function, divergence-free velocity, boundary vanishing,
   time-reversal antisymmetry, midpoint/endpoint velocity and scalar reversal identities, PDE
   reversal invariance, sigmoid output bounds, non-overlapping time-window continuity gluing, and
   cell-area weighted $L^1$ interface error (§4.5);
2. Inverse space-wise heat source identification (ISPF, §4.6), including exact PDE verification, the
   two-forward-pass `TauCeti.Neuromanifold.MLPSpec` network architecture (`ispfDualPassTemp`,
   `ispfDualPassSource`) with vanishing temporal derivative and `ContDiff ℝ n` smoothness, and the
   counterexample (`erratum_ispf_source_counterexample`) documenting the omitted $\cos(\pi x)$
   factor in the printed spatial source formula (`README.md`, `## Formalization Notes`).

## Main declarations

- **§4.5 Reversible vortex**: `vortexStream`, `vortexVelX`, `vortexVelY`, `vortexInitScalar`,
  `vortexVel_from_stream`, `vortexVel_divergence_free`, `vortexVel_boundary_zero`,
  `vortexVel_time_reversal`, `vortexVel_midpoint_and_endpoint`,
  `vortexAdvection_time_reversal_invariant`, `vortexAdvection_reversal_midpoint_endpoint`,
  `vortexInitScalar_bounds`, `vortexSigmoidRealize`, `vortexSigmoidRealize_mem_Ioo`,
  `contDiff_vortexSigmoidRealize`, `timeWindowStitch`, `timeWindowStitch_eq_of_mem`,
  `timeWindowStitch_continuousOn`, `vortexCellError`, `vortexCellError_nonneg`,
  `vortexCellError_eq_zero_iff`.
- **§4.6 Inverse heat source (ISPF)**: `ispfConductivity`, `ispfTemporalSource`, `ispfExactTemp`,
  `ispfExactSource`, `ispfPrintedSource`, `ispfExactTemp_ic_bc`, `ispfExact_pde`,
  `ispfDualPassTemp`, `ispfDualPassSource`, `ispfDualPassSource_hasDerivAt_t`,
  `contDiff_ispfDualPassTemp`, `contDiff_ispfDualPassSource`,
  `erratum_ispf_source_counterexample`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2508.15695v2`):
- Section 4.5 (`main.tex:1171-1235`): `vortexStream`, `vortexVelX`, `vortexVelY`,
  `vortexInitScalar`, `vortexInitScalar_bounds`, `vortexVel_from_stream`,
  `vortexVel_divergence_free`, `vortexVel_boundary_zero`, `vortexVel_time_reversal`,
  `vortexVel_midpoint_and_endpoint`, `vortexAdvection_time_reversal_invariant`,
  `vortexAdvection_reversal_midpoint_endpoint`, `vortexSigmoidRealize`,
  `vortexSigmoidRealize_mem_Ioo`, `contDiff_vortexSigmoidRealize`, `timeWindowStitch`,
  `timeWindowStitch_eq_of_mem`, `timeWindowStitch_continuousOn`, `vortexCellError`,
  `vortexCellError_nonneg`, `vortexCellError_eq_zero_iff`.
- Section 4.6 (`main.tex:1307-1345`): `ispfConductivity`,
  `ispfTemporalSource`, `ispfExactTemp`, `ispfExactSource`, `ispfPrintedSource`,
  `ispfExactTemp_ic_bc`, `ispfExact_pde`, `ispfDualPassTemp`, `ispfDualPassSource`,
  `ispfDualPassSource_hasDerivAt_t`, `contDiff_ispfDualPassTemp`, `contDiff_ispfDualPassSource`,
  `erratum_ispf_source_counterexample`.

## Formalization notes

See `Papers/arxiv_2508_15695/README.md` (`## Formalization Notes`) for the omitted $\cos(\pi x)$
factor in the printed ISPF spatial source formula (`ispfPrintedSource` vs. `ispfExactSource`),
verified by `erratum_ispf_source_counterexample`.
-/

public section

namespace Papers.arxiv_2508_15695

open Filter Topology
open scoped Real

private lemma hasDerivAt_const_mul_id (c x : ℝ) :
    HasDerivAt (fun ξ : ℝ ↦ c * ξ) c x :=
  ((hasDerivAt_id x).const_mul c).congr_deriv (mul_one c)

private lemma hasDerivAt_sin_mul (c x : ℝ) :
    HasDerivAt (fun ξ : ℝ ↦ Real.sin (c * ξ)) (c * Real.cos (c * x)) x :=
  ((Real.hasDerivAt_sin (c * x)).comp x (hasDerivAt_const_mul_id c x)).congr_deriv
    (mul_comm _ _)

private lemma hasDerivAt_cos_mul (c x : ℝ) :
    HasDerivAt (fun ξ : ℝ ↦ Real.cos (c * ξ)) (-(c * Real.sin (c * x))) x := by
  have h := (Real.hasDerivAt_cos (c * x)).comp x (hasDerivAt_const_mul_id c x)
  exact h.congr_deriv (by ring)

section ReversibleVortex

/-- Time-dependent stream function $\Psi(x, y, t) = \frac{1}{\pi} \sin^2(\pi x) \sin^2(\pi y)
\cos(\pi t / T)$ (Section 4.5). -/
noncomputable def vortexStream (T x y t : ℝ) : ℝ :=
  (1 / π) * Real.sin (π * x) ^ 2 * Real.sin (π * y) ^ 2 * Real.cos (π * t / T)

/-- Horizontal velocity component $u_1 = \partial_y \Psi$ (Section 4.5). -/
noncomputable def vortexVelX (T x y t : ℝ) : ℝ :=
  Real.sin (π * x) ^ 2 * Real.sin (2 * π * y) * Real.cos (π * t / T)

/-- Vertical velocity component $u_2 = -\partial_x \Psi$ (Section 4.5). -/
noncomputable def vortexVelY (T x y t : ℝ) : ℝ :=
  -(Real.sin (2 * π * x) * Real.sin (π * y) ^ 2 * Real.cos (π * t / T))

/-- Initial circular passive scalar dye distribution centered at `(0.5, 0.75)` with radius `0.15`
(Section 4.5). -/
noncomputable def vortexInitScalar (x y : ℝ) : ℝ :=
  if (x - 1 / 2) ^ 2 + (y - 3 / 4) ^ 2 ≤ (3 / 20 : ℝ) ^ 2 then 1 else 0

/-- Bounds $0 \le \phi_0(x, y) \le 1$ and compact support inside $[0, 1]^2$ for
`vortexInitScalar`. -/
theorem vortexInitScalar_bounds (x y : ℝ) :
    0 ≤ vortexInitScalar x y ∧ vortexInitScalar x y ≤ 1 ∧
      (vortexInitScalar x y = 1 → x ∈ Set.Icc (0 : ℝ) 1 ∧ y ∈ Set.Icc (0 : ℝ) 1) := by
  unfold vortexInitScalar
  split_ifs with h
  · refine ⟨by norm_num, by norm_num, fun _ ↦ ?_⟩
    have hx : (x - 1 / 2) ^ 2 ≤ (3 / 20 : ℝ) ^ 2 := by linarith [sq_nonneg (y - 3 / 4)]
    have hy : (y - 3 / 4) ^ 2 ≤ (3 / 20 : ℝ) ^ 2 := by linarith [sq_nonneg (x - 1 / 2)]
    have hxa : |x - 1 / 2| ≤ 3 / 20 := by
      simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 20)] using
        Real.sqrt_le_sqrt hx
    have hya : |y - 3 / 4| ≤ 3 / 20 := by
      simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 20)] using
        Real.sqrt_le_sqrt hy
    rw [abs_le] at hxa hya
    constructor <;> constructor <;> linarith
  · exact ⟨le_rfl, zero_le_one, fun h01 ↦ by norm_num at h01⟩

/-- Stream-function differentiation identities $u_1 = \partial_y \Psi$ and $u_2 = -\partial_x \Psi$
for the single-vortex velocity field. -/
theorem vortexVel_from_stream (T x y t : ℝ) :
    HasDerivAt (fun η ↦ vortexStream T x η t) (vortexVelX T x y t) y ∧
      HasDerivAt (fun ξ ↦ vortexStream T ξ y t) (-vortexVelY T x y t) x := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  constructor
  · have hsq : HasDerivAt (fun η : ℝ ↦ Real.sin (π * η) ^ 2)
        (2 * Real.sin (π * y) * (π * Real.cos (π * y))) y := by
      have hp := (hasDerivAt_sin_mul π y).pow 2
      exact hp.congr_deriv (by ring)
    have hfull := (hsq.const_mul ((1 / π) * Real.sin (π * x) ^ 2)).mul_const
      (Real.cos (π * t / T))
    refine (hfull.congr_of_eventuallyEq (Eventually.of_forall fun η ↦ ?_)).congr_deriv ?_
    · dsimp only [vortexStream]
    · have hdbl : Real.sin (2 * π * y) = 2 * Real.sin (π * y) * Real.cos (π * y) := by
        rw [show 2 * π * y = 2 * (π * y) by ring, Real.sin_two_mul]
      dsimp only [vortexVelX]
      rw [hdbl]
      field_simp
  · have hsq : HasDerivAt (fun ξ : ℝ ↦ Real.sin (π * ξ) ^ 2)
        (2 * Real.sin (π * x) * (π * Real.cos (π * x))) x := by
      have hp := (hasDerivAt_sin_mul π x).pow 2
      exact hp.congr_deriv (by ring)
    have hfull := (hsq.const_mul (1 / π)).mul_const (Real.sin (π * y) ^ 2 * Real.cos (π * t / T))
    refine (hfull.congr_of_eventuallyEq (Eventually.of_forall fun ξ ↦ ?_)).congr_deriv ?_
    · dsimp only [vortexStream]; ring
    · have hdbl : Real.sin (2 * π * x) = 2 * Real.sin (π * x) * Real.cos (π * x) := by
        rw [show 2 * π * x = 2 * (π * x) by ring, Real.sin_two_mul]
      dsimp only [vortexVelY]
      rw [hdbl]
      field_simp

/-- Exact divergence-free condition $\partial_x u_1 + \partial_y u_2 = 0$ for the vortex velocity
field everywhere on $\mathbb{R}^2 \times \mathbb{R}$. -/
theorem vortexVel_divergence_free (T x y t : ℝ) :
    deriv (fun ξ ↦ vortexVelX T ξ y t) x + deriv (fun η ↦ vortexVelY T x η t) y = 0 := by
  have hsq_x : HasDerivAt (fun ξ : ℝ ↦ Real.sin (π * ξ) ^ 2)
      (2 * Real.sin (π * x) * (π * Real.cos (π * x))) x :=
    ((hasDerivAt_sin_mul π x).pow 2).congr_deriv (by ring)
  have hdx : HasDerivAt (fun ξ ↦ vortexVelX T ξ y t)
      ((2 * Real.sin (π * x) * (π * Real.cos (π * x))) *
        (Real.sin (2 * π * y) * Real.cos (π * t / T))) x := by
    have hm := hsq_x.mul_const (Real.sin (2 * π * y) * Real.cos (π * t / T))
    exact hm.congr_of_eventuallyEq (Eventually.of_forall fun ξ ↦ by
      dsimp only [vortexVelX]; ring)
  have hsq_y : HasDerivAt (fun η : ℝ ↦ Real.sin (π * η) ^ 2)
      (2 * Real.sin (π * y) * (π * Real.cos (π * y))) y :=
    ((hasDerivAt_sin_mul π y).pow 2).congr_deriv (by ring)
  have hdy : HasDerivAt (fun η ↦ vortexVelY T x η t)
      (-(Real.sin (2 * π * x) * (2 * Real.sin (π * y) * (π * Real.cos (π * y))) *
        Real.cos (π * t / T))) y := by
    have hm := ((hsq_y.const_mul (Real.sin (2 * π * x))).mul_const (Real.cos (π * t / T))).neg
    refine (hm.congr_of_eventuallyEq (Eventually.of_forall fun η ↦ ?_)).congr_deriv ?_
    · dsimp only [vortexVelY, Pi.neg_apply]
    · ring
  rw [hdx.deriv, hdy.deriv]
  have hsx : Real.sin (2 * π * x) = 2 * Real.sin (π * x) * Real.cos (π * x) := by
    rw [show 2 * π * x = 2 * (π * x) by ring, Real.sin_two_mul]
  have hsy : Real.sin (2 * π * y) = 2 * Real.sin (π * y) * Real.cos (π * y) := by
    rw [show 2 * π * y = 2 * (π * y) by ring, Real.sin_two_mul]
  rw [hsx, hsy]
  ring

/-- Velocity vanishes on all boundaries of the unit square $[0, 1]^2$. -/
theorem vortexVel_boundary_zero (T x y t : ℝ)
    (hbd : x = 0 ∨ x = 1 ∨ y = 0 ∨ y = 1) :
    vortexVelX T x y t = 0 ∧ vortexVelY T x y t = 0 := by
  simp only [vortexVelX, vortexVelY]
  have hsin_pi : Real.sin π = 0 := Real.sin_pi
  have hsin_2pi : Real.sin (2 * π) = 0 := Real.sin_two_pi
  rcases hbd with rfl | rfl | rfl | rfl <;>
    simp [Real.sin_zero, hsin_pi, hsin_2pi]

/-- Time-reversal antisymmetry $\mathbf{u}(x, y, T - t) = -\mathbf{u}(x, y, t)$ for $T \ne 0$. -/
theorem vortexVel_time_reversal {T : ℝ} (hT : T ≠ 0) (x y t : ℝ) :
    vortexVelX T x y (T - t) = -vortexVelX T x y t ∧
      vortexVelY T x y (T - t) = -vortexVelY T x y t := by
  have hcos : Real.cos (π * (T - t) / T) = -Real.cos (π * t / T) := by
    rw [show π * (T - t) / T = π - π * t / T by field_simp, Real.cos_pi_sub]
  simp only [vortexVelX, vortexVelY, hcos]
  constructor <;> ring

/-- Midpoint stagnation $\mathbf{u}(x, y, T / 2) = \mathbf{0}$ and endpoint velocity reversal
$\mathbf{u}(x, y, T) = -\mathbf{u}(x, y, 0)$ for $T \ne 0$ (Section 4.5). -/
theorem vortexVel_midpoint_and_endpoint {T : ℝ} (hT : T ≠ 0) (x y : ℝ) :
    (vortexVelX T x y (T / 2) = 0 ∧ vortexVelY T x y (T / 2) = 0) ∧
      (vortexVelX T x y T = -vortexVelX T x y 0 ∧
        vortexVelY T x y T = -vortexVelY T x y 0) := by
  have hmid : Real.cos (π * (T / 2) / T) = 0 := by
    rw [show π * (T / 2) / T = π / 2 by field_simp, Real.cos_pi_div_two]
  have hend := vortexVel_time_reversal hT x y 0
  rw [sub_zero] at hend
  refine ⟨?_, hend⟩
  simp only [vortexVelX, vortexVelY, hmid, mul_zero, neg_zero, and_self]

/-- Time-reversal invariance of passive scalar advection $\partial_t \phi + \mathbf{u} \cdot
\nabla \phi = 0$: if $\phi$ solves the advection PDE at $(x, y, T - t)$, then
$\tilde{\phi}(x, y, s) = \phi(x, y, T - s)$ solves the same advection PDE at $(x, y, t)$ and
swaps endpoint values while fixing the midpoint $t = T / 2$. -/
theorem vortexAdvection_time_reversal_invariant {T : ℝ} (hT : T ≠ 0)
    (ϕ : ℝ → ℝ → ℝ → ℝ) (x y t φ_t φ_x φ_y : ℝ)
    (ht : HasDerivAt (fun τ ↦ ϕ x y τ) φ_t (T - t))
    (hx : HasDerivAt (fun ξ ↦ ϕ ξ y (T - t)) φ_x x)
    (hy : HasDerivAt (fun η ↦ ϕ x η (T - t)) φ_y y)
    (hpde : φ_t + vortexVelX T x y (T - t) * φ_x + vortexVelY T x y (T - t) * φ_y = 0) :
    let ϕRev : ℝ → ℝ → ℝ → ℝ := fun x' y' s' ↦ ϕ x' y' (T - s')
    HasDerivAt (fun s ↦ ϕRev x y s) (-φ_t) t ∧
      HasDerivAt (fun ξ ↦ ϕRev ξ y t) φ_x x ∧
      HasDerivAt (fun η ↦ ϕRev x η t) φ_y y ∧
      deriv (fun s ↦ ϕRev x y s) t +
        vortexVelX T x y t * deriv (fun ξ ↦ ϕRev ξ y t) x +
        vortexVelY T x y t * deriv (fun η ↦ ϕRev x η t) y = 0 ∧
      ϕRev x y 0 = ϕ x y T ∧
      ϕRev x y (T / 2) = ϕ x y (T / 2) ∧
      ϕRev x y T = ϕ x y 0 := by
  intro ϕRev
  have hsub : HasDerivAt (fun s : ℝ ↦ T - s) (-1) t :=
    (hasDerivAt_id t).const_sub T
  have hdt : HasDerivAt (fun s ↦ ϕRev x y s) (-φ_t) t :=
    (ht.comp t hsub).congr_deriv (by ring)
  have hdx : HasDerivAt (fun ξ ↦ ϕRev ξ y t) φ_x x := hx
  have hdy : HasDerivAt (fun η ↦ ϕRev x η t) φ_y y := hy
  have hrev := vortexVel_time_reversal hT x y t
  refine ⟨hdt, hdx, hdy, ?_, ?_, ?_, ?_⟩
  · rw [hdt.deriv, hdx.deriv, hdy.deriv]
    rw [hrev.1, hrev.2] at hpde
    linarith
  · simp only [ϕRev, sub_zero]
  · simp only [ϕRev]
    congr 1
    ring
  · simp only [ϕRev, sub_self]

/-- Endpoint and midpoint evaluation identities for the time-reversed scalar field
$\tilde{\phi}(x, y, s) = \phi(x, y, T - s)$ (Section 4.5). -/
theorem vortexAdvection_reversal_midpoint_endpoint (T : ℝ) (ϕ : ℝ → ℝ → ℝ → ℝ) (x y : ℝ) :
    let ϕRev : ℝ → ℝ → ℝ → ℝ := fun x' y' s' ↦ ϕ x' y' (T - s')
    ϕRev x y 0 = ϕ x y T ∧
      ϕRev x y (T / 2) = ϕ x y (T / 2) ∧
      ϕRev x y T = ϕ x y 0 := by
  intro ϕRev
  refine ⟨?_, ?_, ?_⟩
  · simp only [ϕRev, sub_zero]
  · simp only [ϕRev]
    congr 1
    ring
  · simp only [ϕRev, sub_self]

/-- Sigmoid-bounded scalar neural network output
$\phi(z) = \mathrm{sigmoid}((A.\mathrm{realize}\,\theta\,z)_{\mathrm{idx}})$ modeling Section 4.5's
passive-scalar architecture enforcing $\phi \in (0, 1)$. -/
noncomputable def vortexSigmoidRealize {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (θ : A.Parameters) (idx : Fin (A.width (Fin.last L))) (z : Fin (A.width 0) → ℝ) : ℝ :=
  Real.sigmoid (A.realize θ z idx)

/-- Definitional unfolding of `vortexSigmoidRealize`. -/
theorem vortexSigmoidRealize_def {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (θ : A.Parameters) (idx : Fin (A.width (Fin.last L))) (z : Fin (A.width 0) → ℝ) :
    vortexSigmoidRealize A θ idx z = Real.sigmoid (A.realize θ z idx) := by rfl

/-- The sigmoid output layer enforces strict bounds $\phi \in (0, 1)$ everywhere. -/
theorem vortexSigmoidRealize_mem_Ioo {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (θ : A.Parameters) (idx : Fin (A.width (Fin.last L))) (z : Fin (A.width 0) → ℝ) :
    vortexSigmoidRealize A θ idx z ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩

/-- Smoothness (`ContDiff ℝ n`) of `vortexSigmoidRealize` whenever every hidden activation is
`ContDiff ℝ n` (e.g. `Real.tanh`). -/
theorem contDiff_vortexSigmoidRealize {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (θ : A.Parameters) (idx : Fin (A.width (Fin.last L))) {n : WithTop ℕ∞}
    (hact : ∀ i : Fin (L - 1), ContDiff ℝ n (A.activation i)) :
    ContDiff ℝ n (vortexSigmoidRealize A θ idx) := by
  have hcomp : ContDiff ℝ n fun z ↦ A.realize θ z idx :=
    (contDiff_apply ℝ (fun _ : Fin (A.width (Fin.last L)) ↦ ℝ) idx).comp
      (contDiff_mlpSpec_realize A θ hact)
  exact (contDiff_sigmoid.of_le le_top).comp hcomp

/-- Non-overlapping piecewise time-window stitcher over uniform intervals `[k * dt, (k + 1) * dt]`
(Section 4.5): on `[0, (n + 1) * dt]`, `timeWindowStitch dt f n` follows window `k` on
`[k * dt, (k + 1) * dt]`. -/
noncomputable def timeWindowStitch (dt : ℝ) (f : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, t => f 0 t
  | n + 1, t => if t ≤ ((n + 1 : ℕ) : ℝ) * dt then timeWindowStitch dt f n t else f (n + 1) t

/-- Under interface matching `f (k + 1) ((k + 1) * dt) = f k ((k + 1) * dt)` and `0 < dt`,
`timeWindowStitch dt f n` agrees with `f k` on `[k * dt, (k + 1) * dt]` for every `k ≤ n`. -/
theorem timeWindowStitch_eq_of_mem {dt : ℝ} (hdt : 0 < dt) (f : ℕ → ℝ → ℝ)
    (hmatch : ∀ k : ℕ, f (k + 1) (((k + 1 : ℕ) : ℝ) * dt) = f k (((k + 1 : ℕ) : ℝ) * dt)) :
    ∀ n k : ℕ, k ≤ n → ∀ t ∈ Set.Icc ((k : ℝ) * dt) (((k + 1 : ℕ) : ℝ) * dt),
      timeWindowStitch dt f n t = f k t := by
  intro n
  induction n with
  | zero =>
    intro k hk t _
    rw [Nat.le_zero.mp hk, timeWindowStitch]
  | succ n ih =>
    intro k hk t ht
    rw [timeWindowStitch]
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · have hk' : k ≤ n := Nat.lt_succ_iff.mp hlt
      have hle : t ≤ ((n + 1 : ℕ) : ℝ) * dt := by
        have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ hk'
        exact ht.2.trans (mul_le_mul_of_nonneg_right hk1 hdt.le)
      rw [ite_eq_left hle]
      exact ih k hk' t ht
    · by_cases hle : t ≤ ((n + 1 : ℕ) : ℝ) * dt
      · have heq : t = ((n + 1 : ℕ) : ℝ) * dt := le_antisymm hle ht.1
        subst heq
        rw [ite_eq_left le_rfl]
        have hmem_prev : (((n + 1 : ℕ) : ℝ) * dt) ∈
            Set.Icc ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt) := by
          refine ⟨mul_le_mul_of_nonneg_right ?_ hdt.le, le_rfl⟩
          exact_mod_cast Nat.le_succ n
        rw [ih n le_rfl _ hmem_prev, hmatch n]
      · rw [ite_eq_right hle]

/-- Under windowwise continuity `ContinuousOn (f k) (Set.Icc (k * dt) ((k + 1) * dt))` and
interface matching `f (k + 1) ((k + 1) * dt) = f k ((k + 1) * dt)`, the stitched trajectory is
continuous across the entire multi-window interval `[0, (n + 1) * dt]`. -/
theorem timeWindowStitch_continuousOn {dt : ℝ} (hdt : 0 < dt) (f : ℕ → ℝ → ℝ)
    (hcont : ∀ k : ℕ, ContinuousOn (f k) (Set.Icc ((k : ℝ) * dt) (((k + 1 : ℕ) : ℝ) * dt)))
    (hmatch : ∀ k : ℕ, f (k + 1) (((k + 1 : ℕ) : ℝ) * dt) = f k (((k + 1 : ℕ) : ℝ) * dt))
    (n : ℕ) :
    ContinuousOn (timeWindowStitch dt f n) (Set.Icc 0 (((n + 1 : ℕ) : ℝ) * dt)) := by
  induction n with
  | zero =>
    simpa only [Nat.cast_zero, zero_mul, Nat.zero_add, Nat.cast_one, timeWindowStitch] using
      hcont 0
  | succ n ih =>
    have hsplit : Set.Icc (0 : ℝ) (((n + 1 + 1 : ℕ) : ℝ) * dt) =
        Set.Icc (0 : ℝ) (((n + 1 : ℕ) : ℝ) * dt) ∪
          Set.Icc (((n + 1 : ℕ) : ℝ) * dt) (((n + 1 + 1 : ℕ) : ℝ) * dt) := by
      ext t
      simp only [Set.mem_Icc, Set.mem_union]
      have h0 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * dt := by positivity
      have hle : ((n + 1 : ℕ) : ℝ) * dt ≤ ((n + 1 + 1 : ℕ) : ℝ) * dt :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ (n + 1)) hdt.le
      constructor
      · rintro ⟨ht0, ht2⟩
        by_cases h1 : t ≤ ((n + 1 : ℕ) : ℝ) * dt
        · exact Or.inl ⟨ht0, h1⟩
        · exact Or.inr ⟨(not_le.mp h1).le, ht2⟩
      · rintro (⟨ht0, ht1⟩ | ⟨ht1, ht2⟩)
        · exact ⟨ht0, ht1.trans hle⟩
        · exact ⟨h0.trans ht1, ht2⟩
    rw [hsplit]
    have hc1 : ContinuousOn (timeWindowStitch dt f (n + 1))
        (Set.Icc (0 : ℝ) (((n + 1 : ℕ) : ℝ) * dt)) := by
      refine ih.congr fun t ht ↦ ?_
      rw [timeWindowStitch, ite_eq_left ht.2]
    have hc2 : ContinuousOn (timeWindowStitch dt f (n + 1))
        (Set.Icc (((n + 1 : ℕ) : ℝ) * dt) (((n + 1 + 1 : ℕ) : ℝ) * dt)) := by
      refine (hcont (n + 1)).congr fun t ht ↦ ?_
      exact timeWindowStitch_eq_of_mem hdt f hmatch (n + 1) (n + 1) le_rfl t ht
    exact hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Icc

/-- Cell-area weighted discrete $L^1$ interface-tracking error
$\sum_{i=1}^{N_e} |\phi_{p,i} - \phi_{e,i}| \Omega_i$ from Section 4.5. -/
def vortexCellError {ι : Type*} [Fintype ι] (phiPred phiExact cellArea : ι → ℝ) : ℝ :=
  ∑ i : ι, |phiPred i - phiExact i| * cellArea i

/-- Definitional unfolding of `vortexCellError`. -/
theorem vortexCellError_def {ι : Type*} [Fintype ι] (phiPred phiExact cellArea : ι → ℝ) :
    vortexCellError phiPred phiExact cellArea = ∑ i : ι, |phiPred i - phiExact i| * cellArea i := by
  rfl

/-- Nonnegativity of `vortexCellError` whenever all cell areas are nonnegative. -/
theorem vortexCellError_nonneg {ι : Type*} [Fintype ι] (phiPred phiExact : ι → ℝ)
    {cellArea : ι → ℝ} (harea : ∀ i, 0 ≤ cellArea i) :
    0 ≤ vortexCellError phiPred phiExact cellArea :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (harea i)

/-- Under strictly positive cell areas `∀ i, 0 < cellArea i`, `vortexCellError` vanishes if and
only if the predicted and exact cell values agree everywhere. -/
theorem vortexCellError_eq_zero_iff {ι : Type*} [Fintype ι] (phiPred phiExact : ι → ℝ)
    {cellArea : ι → ℝ} (harea : ∀ i, 0 < cellArea i) :
    vortexCellError phiPred phiExact cellArea = 0 ↔ phiPred = phiExact := by
  rw [vortexCellError_def, Finset.sum_eq_zero_iff_of_nonneg]
  · simp only [Finset.mem_univ, forall_const, mul_eq_zero, abs_eq_zero, sub_eq_zero]
    refine ⟨fun h ↦ funext fun i ↦ (h i).resolve_right (harea i).ne', fun h i ↦ Or.inl ?_⟩
    rw [h]
  · intro i _
    exact mul_nonneg (abs_nonneg _) (harea i).le

end ReversibleVortex

section InverseHeatISPF

/-- Spatially varying thermal conductivity $\kappa(x) = 4 + x^2$ (Section 4.6). -/
def ispfConductivity (x : ℝ) : ℝ :=
  4 + x ^ 2

/-- Known temporal heat-source factor $H(t) = 5 e^{-3 t}$ (Section 4.6). -/
noncomputable def ispfTemporalSource (t : ℝ) : ℝ :=
  5 * Real.exp (-3 * t)

/-- Exact temperature $u(x, t) = 5 e^{-3 t} \sin(\pi x)$ (Section 4.6). -/
noncomputable def ispfExactTemp (x t : ℝ) : ℝ :=
  5 * Real.exp (-3 * t) * Real.sin (π * x)

/-- Exact spatial heat source $F_{\mathrm{exact}}(x) = (-3 + \pi^2 (4 + x^2)) \sin(\pi x) -
2 \pi x \cos(\pi x)$ satisfying $\partial_t u = \partial_x(\kappa \partial_x u) +
F_{\mathrm{exact}}(x) H(t)$. -/
noncomputable def ispfExactSource (x : ℝ) : ℝ :=
  (-3 + π ^ 2 * (4 + x ^ 2)) * Real.sin (π * x) - 2 * π * x * Real.cos (π * x)

/-- Source expression $F_{\mathrm{printed}}(x) = (-3 + \pi^2 (4 + x^2)) \sin(\pi x) - 2 \pi x$
printed in Section 4.6 (`arXiv:2508.15695v2`), missing the $\cos(\pi x)$ factor on $-2 \pi x$. -/
noncomputable def ispfPrintedSource (x : ℝ) : ℝ :=
  (-3 + π ^ 2 * (4 + x ^ 2)) * Real.sin (π * x) - 2 * π * x

/-- Exact initial and Dirichlet boundary conditions for `ispfExactTemp` on $[0, 1]^2$. -/
theorem ispfExactTemp_ic_bc (x t : ℝ) :
    ispfExactTemp x 0 = 5 * Real.sin (π * x) ∧
      ispfExactTemp 0 t = 0 ∧
      ispfExactTemp 1 t = 0 := by
  simp only [ispfExactTemp, mul_zero, Real.exp_zero, mul_one, Real.sin_zero, Real.sin_pi]
  exact ⟨trivial, trivial, trivial⟩

/-- Exact parabolic heat equation identity $\partial_t u = \partial_x(\kappa \partial_x u) +
F_{\mathrm{exact}}(x) H(t)$ on $\mathbb{R} \times \mathbb{R}$. -/
theorem ispfExact_pde (x t : ℝ) :
    deriv (fun τ ↦ ispfExactTemp x τ) t =
      deriv (fun ξ ↦ ispfConductivity ξ * deriv (fun ζ ↦ ispfExactTemp ζ t) ξ) x +
        ispfExactSource x * ispfTemporalSource t := by
  have hdt : HasDerivAt (fun τ ↦ ispfExactTemp x τ)
      (-15 * Real.exp (-3 * t) * Real.sin (π * x)) t := by
    have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-3 * τ)) (Real.exp (-3 * t) * (-3)) t :=
      (Real.hasDerivAt_exp (-3 * t)).comp t (hasDerivAt_const_mul_id (-3) t)
    have hd := (hexp.const_mul (5 : ℝ)).mul_const (Real.sin (π * x))
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ rfl)).congr_deriv ?_
    ring
  have hux : deriv (fun ζ ↦ ispfExactTemp ζ t) =
      fun ζ ↦ 5 * Real.exp (-3 * t) * π * Real.cos (π * ζ) := by
    ext ζ
    have hd := (hasDerivAt_sin_mul π ζ).const_mul (5 * Real.exp (-3 * t))
    rw [show (fun ζ ↦ ispfExactTemp ζ t) = fun ζ ↦ 5 * Real.exp (-3 * t) * Real.sin (π * ζ) from
      rfl, hd.deriv]
    ring
  have hdκ : HasDerivAt (fun ξ : ℝ ↦ ispfConductivity ξ) (2 * x) x := by
    have hd := (hasDerivAt_const x (4 : ℝ)).fun_add ((hasDerivAt_id x).pow 2)
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun ξ ↦ rfl)).congr_deriv ?_
    simp
  have hdcos : HasDerivAt (fun ξ ↦ 5 * Real.exp (-3 * t) * π * Real.cos (π * ξ))
      (5 * Real.exp (-3 * t) * π * -(π * Real.sin (π * x))) x :=
    (hasDerivAt_cos_mul π x).const_mul (5 * Real.exp (-3 * t) * π)
  have hflux_deriv := hdκ.fun_mul hdcos
  rw [hdt.deriv, hux, hflux_deriv.deriv]
  simp only [ispfConductivity, ispfExactSource, ispfTemporalSource]
  ring

/-- First forward pass of the two-pass ISPF network architecture (`main.tex:1337-1344`):
evaluates $f_\theta(x, t)$ on a `TauCeti.Neuromanifold.MLPSpec ℝ L` network of input and output
width `2` and extracts the temperature output component $u(x, t)$. -/
noncomputable def ispfDualPassTemp {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (hIn : A.width 0 = 2) (hOut : A.width (Fin.last L) = 2)
    (θ : A.Parameters) (x t : ℝ) : ℝ :=
  A.realize θ (fun i ↦ ![x, t] (i.cast hIn)) ((0 : Fin 2).cast hOut.symm)

/-- Definitional unfolding of `ispfDualPassTemp`. -/
theorem ispfDualPassTemp_def {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (hIn : A.width 0 = 2) (hOut : A.width (Fin.last L) = 2)
    (θ : A.Parameters) (x t : ℝ) :
    ispfDualPassTemp A hIn hOut θ x t =
      A.realize θ (fun i ↦ ![x, t] (i.cast hIn)) ((0 : Fin 2).cast hOut.symm) := by rfl

/-- Second forward pass of the two-pass ISPF network architecture (`main.tex:1337-1344`):
evaluates $f_\theta(x, t_{\mathrm{const}})$ at a constant temporal input $t_{\mathrm{const}}$
(set to `0` in ISPF) and extracts the spatial source output component $F(x)$. -/
noncomputable def ispfDualPassSource {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (hIn : A.width 0 = 2) (hOut : A.width (Fin.last L) = 2)
    (θ : A.Parameters) (tConst x : ℝ) : ℝ :=
  A.realize θ (fun i ↦ ![x, tConst] (i.cast hIn)) ((1 : Fin 2).cast hOut.symm)

/-- Definitional unfolding of `ispfDualPassSource`. -/
theorem ispfDualPassSource_def {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (hIn : A.width 0 = 2) (hOut : A.width (Fin.last L) = 2)
    (θ : A.Parameters) (tConst x : ℝ) :
    ispfDualPassSource A hIn hOut θ tConst x =
      A.realize θ (fun i ↦ ![x, tConst] (i.cast hIn)) ((1 : Fin 2).cast hOut.symm) := by rfl

/-- Evaluating the second ISPF forward pass with fixed temporal input `tConst` removes all
temporal dependence: $\partial_t F(x) = 0$ everywhere (`main.tex:1337-1344`). -/
theorem ispfDualPassSource_hasDerivAt_t {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (hIn : A.width 0 = 2) (hOut : A.width (Fin.last L) = 2)
    (θ : A.Parameters) (tConst x t : ℝ) :
    HasDerivAt (fun _ : ℝ ↦ ispfDualPassSource A hIn hOut θ tConst x) 0 t :=
  hasDerivAt_const t (ispfDualPassSource A hIn hOut θ tConst x)

/-- Joint space-time smoothness (`ContDiff ℝ n`) of `ispfDualPassTemp` on `ℝ × ℝ` whenever all
hidden activations of `A` are `ContDiff ℝ n` (e.g. `Real.tanh`). -/
theorem contDiff_ispfDualPassTemp {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (hIn : A.width 0 = 2) (hOut : A.width (Fin.last L) = 2)
    (θ : A.Parameters) {n : WithTop ℕ∞}
    (hact : ∀ i : Fin (L - 1), ContDiff ℝ n (A.activation i)) :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ ispfDualPassTemp A hIn hOut θ p.1 p.2) := by
  have hin : ContDiff ℝ n
      (fun p : ℝ × ℝ ↦ fun i : Fin (A.width 0) ↦ ![p.1, p.2] (i.cast hIn)) := by
    refine contDiff_pi.mpr fun i ↦ ?_
    generalize hj : i.cast hIn = j
    rcases j with ⟨_ | _ | k, hk⟩
    · exact contDiff_fst
    · exact contDiff_snd
    · omega
  exact (contDiff_apply ℝ (fun _ : Fin (A.width (Fin.last L)) ↦ ℝ)
    ((0 : Fin 2).cast hOut.symm)).comp ((contDiff_mlpSpec_realize A θ hact).comp hin)

/-- Spatial smoothness (`ContDiff ℝ n`) of `ispfDualPassSource A hIn hOut θ tConst` whenever all
hidden activations of `A` are `ContDiff ℝ n` (e.g. `Real.tanh`). -/
theorem contDiff_ispfDualPassSource {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (hIn : A.width 0 = 2) (hOut : A.width (Fin.last L) = 2)
    (θ : A.Parameters) (tConst : ℝ) {n : WithTop ℕ∞}
    (hact : ∀ i : Fin (L - 1), ContDiff ℝ n (A.activation i)) :
    ContDiff ℝ n (ispfDualPassSource A hIn hOut θ tConst) := by
  have hin : ContDiff ℝ n
      (fun x : ℝ ↦ fun i : Fin (A.width 0) ↦ ![x, tConst] (i.cast hIn)) := by
    refine contDiff_pi.mpr fun i ↦ ?_
    generalize hj : i.cast hIn = j
    rcases j with ⟨_ | _ | k, hk⟩
    · exact contDiff_id
    · exact contDiff_const
    · omega
  exact (contDiff_apply ℝ (fun _ : Fin (A.width (Fin.last L)) ↦ ℝ)
    ((1 : Fin 2).cast hOut.symm)).comp ((contDiff_mlpSpec_realize A θ hact).comp hin)

/-- **Printed spatial source discrepancy counterexample** (Section 4.6, `arXiv:2508.15695v2`):
`ispfPrintedSource` violates
the governing PDE $\partial_t u = \partial_x(\kappa \partial_x u) + F(x) H(t)$ both in the strict
interior $(1/2, 1/2) \in (0, 1)^2$ and at $(1, 0)$ (where even the sign of $F(1)$ is flipped:
$F_{\mathrm{printed}}(1) = -2\pi < 0 < 2\pi = F_{\mathrm{exact}}(1)$). -/
theorem erratum_ispf_source_counterexample :
    (deriv (fun τ ↦ ispfExactTemp (1 / 2) τ) (1 / 2) -
        deriv (fun ξ ↦ ispfConductivity ξ * deriv (fun ζ ↦ ispfExactTemp ζ (1 / 2)) ξ) (1 / 2) -
        ispfPrintedSource (1 / 2) * ispfTemporalSource (1 / 2) =
      5 * Real.exp (-3 / 2) * π) ∧
    (deriv (fun τ ↦ ispfExactTemp 1 τ) 0 -
        deriv (fun ξ ↦ ispfConductivity ξ * deriv (fun ζ ↦ ispfExactTemp ζ 0) ξ) 1 -
        ispfPrintedSource 1 * ispfTemporalSource 0 = 20 * π) ∧
    (ispfPrintedSource 1 = -(2 * π) ∧ ispfExactSource 1 = 2 * π) := by
  have hpde1 := ispfExact_pde (1 / 2) (1 / 2)
  have hpde2 := ispfExact_pde 1 0
  have hsin_half : Real.sin (π * (1 / 2 : ℝ)) = 1 := by
    rw [show π * (1 / 2 : ℝ) = π / 2 by ring, Real.sin_pi_div_two]
  have hcos_half : Real.cos (π * (1 / 2 : ℝ)) = 0 := by
    rw [show π * (1 / 2 : ℝ) = π / 2 by ring, Real.cos_pi_div_two]
  have hsrc1 : ispfExactSource (1 / 2) - ispfPrintedSource (1 / 2) = π := by
    simp only [ispfExactSource, ispfPrintedSource, hsin_half, hcos_half]
    ring
  have hsrc2 : ispfExactSource 1 - ispfPrintedSource 1 = 4 * π := by
    simp only [ispfExactSource, ispfPrintedSource, mul_one, Real.sin_pi, Real.cos_pi]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      deriv (fun τ ↦ ispfExactTemp (1 / 2) τ) (1 / 2) -
          deriv (fun ξ ↦ ispfConductivity ξ * deriv (fun ζ ↦ ispfExactTemp ζ (1 / 2)) ξ) (1 / 2) -
          ispfPrintedSource (1 / 2) * ispfTemporalSource (1 / 2)
        = (ispfExactSource (1 / 2) - ispfPrintedSource (1 / 2)) * ispfTemporalSource (1 / 2) := by
            linarith
      _ = π * (5 * Real.exp (-3 * (1 / 2))) := by rw [hsrc1, ispfTemporalSource]
      _ = 5 * Real.exp (-3 / 2) * π := by
          rw [show (-3 : ℝ) * (1 / 2) = -3 / 2 by norm_num]
          ring
  · calc
      deriv (fun τ ↦ ispfExactTemp 1 τ) 0 -
          deriv (fun ξ ↦ ispfConductivity ξ * deriv (fun ζ ↦ ispfExactTemp ζ 0) ξ) 1 -
          ispfPrintedSource 1 * ispfTemporalSource 0
        = (ispfExactSource 1 - ispfPrintedSource 1) * ispfTemporalSource 0 := by linarith
      _ = 4 * π * (5 * Real.exp (-3 * 0)) := by rw [hsrc2, ispfTemporalSource]
      _ = 20 * π := by
          simp only [mul_zero, Real.exp_zero, mul_one]
          ring
  · simp only [ispfPrintedSource, mul_one, Real.sin_pi]
    ring
  · simp only [ispfExactSource, mul_one, Real.sin_pi, Real.cos_pi]
    ring

end InverseHeatISPF

end Papers.arxiv_2508_15695
