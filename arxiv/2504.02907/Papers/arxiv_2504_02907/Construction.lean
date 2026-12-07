module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Thomas, "Circular Isoptics in
   Flatland", arXiv:2504.02907, https://arxiv.org/abs/2504.02907. Original paper copyright (c)
   2025 Alexander Thomas, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2504_02907.Dynamics
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Construction of Non-Circular Constant-Angle Shapes and Main Classification Theorem

Constructive existence results, regular-polygon orbits, analytic boundary curves, and the complete
classification theorem for Alexander Thomas, *Circular isoptics in Flatland* (`arXiv:2504.02907v1`),
Sections 1 and 2:

- **Proposition 2.5**: for $\alpha = \frac{p}{q} \pi$ with $0 < p < q$ and $q - p$ odd, every
  $2\pi$-periodic $C^2$ odd-reflection perturbation $\beta(\psi) = \alpha / 2 + \theta(\psi)$
  ($\theta(\psi + \pi / q) = -\theta(\psi)$) with sufficiently small $C^2$ norm generates a convex
  body with circular isoptic `Metric.sphere 0 r` of angle $\alpha$, which is a non-disk whenever
  $\theta$ is not identically zero.
- **Remark 2.6**: for any compact convex body $S$ with circular isoptic `Metric.sphere 0 r` of
  angle $\alpha = \frac{p}{q} \pi$ ($0 < p < q$), the intermediate value theorem applied to
  $\beta(\psi) - \alpha / 2$ yields an initial tangent chord whose trajectory under
  `constantAngleStep α` is a closed (potentially star-shaped) regular $2q$-gon all of whose sides
  support $S$.
- **Example 2.7**: the explicit analytic Fourier perturbation family
  $\beta_k(\psi) = \frac{\alpha}{2} + k \sin(q \psi)$ generates an uncountable injective family
  `analyticFourierIsopticBody` of non-disk convex bodies with real-analytic boundary parametrization
  `analyticFourierBoundaryCurve` and circular isoptic `Metric.sphere O r` of angle
  $\alpha = \frac{p}{q} \pi$ ($q - p$ odd).
- **Theorem 1.3**: for any center $O \in \mathrm{Plane}$, radius $r > 0$, and angle
  $\alpha \in (0, \pi)$, there exists a non-disk compact convex body $S$ with circular isoptic
  `Metric.sphere O r` of angle $\alpha$ if and only if $\alpha = \frac{p}{q} \pi$ for coprime
  natural numbers $0 < p < q$ with $q - p$ odd; moreover, in that case the set of such non-disk
  convex bodies is uncountable (hence infinite).

## Main declarations

- `Papers.arxiv_2504_02907.isCircularIsoptic_of_odd_reflection_chordAngle`,
  `Papers.arxiv_2504_02907.not_isDisk_of_odd_reflection_chordAngle`: general $C^2$
  odd-reflection perturbation construction and non-disk proof (Proposition 2.5).
- `Papers.arxiv_2504_02907.exists_regular_polygon_orbit`: IVT existence of a closed $2q$-gon
  supporting trajectory (Remark 2.6).
- `Papers.arxiv_2504_02907.analyticChordProfile`,
  `Papers.arxiv_2504_02907.analyticFourierIsopticBody`,
  `Papers.arxiv_2504_02907.analyticFourierBoundaryCurve`,
  `Papers.arxiv_2504_02907.analyticAt_analyticFourierBoundaryCurve`,
  `Papers.arxiv_2504_02907.analyticFourierBoundaryCurve_mem_frontier`,
  `Papers.arxiv_2504_02907.analyticFourierIsopticBody_injective`: explicit real-analytic Fourier
  family of non-disk constant-angle shapes (Example 2.7).
- `Papers.arxiv_2504_02907.exists_nonDisk_isCircularIsoptic_iff`,
  `Papers.arxiv_2504_02907.uncountable_nonDisk_isCircularIsoptic`,
  `Papers.arxiv_2504_02907.uncountable_nonDisk_isCircularIsoptic_iff`,
  `Papers.arxiv_2504_02907.infinite_nonDisk_isCircularIsoptic_of_odd_sub`: complete
  classification, uncountability, and infinitude theorems (Theorem 1.3 and Proposition 2.5).

## Source correspondence

Source: `Circular-isoptics-final.tex` (`arXiv:2504.02907v1`).

- Section 1 (`\section{Flatland}`, lines 217–219):
  `exists_nonDisk_isCircularIsoptic_iff`, `uncountable_nonDisk_isCircularIsoptic`,
  `uncountable_nonDisk_isCircularIsoptic_iff`.
- Section 2 (`\section{Dynamical viewpoint}`, lines 417–496):
  `isCircularIsoptic_of_odd_reflection_chordAngle`, `not_isDisk_of_odd_reflection_chordAngle`,
  `infinite_nonDisk_isCircularIsoptic_of_odd_sub`, `exists_regular_polygon_orbit`,
  `analyticChordProfile`, `analyticFourierIsopticBody`, `analyticFourierBoundaryCurve`,
  `analyticAt_analyticFourierBoundaryCurve`, `analyticFourierBoundaryCurve_mem_frontier`.

## Formalization notes

- In Proposition 2.5 (lines 465–475), the paper parameterizes $\beta$ by the circle point $P$
  rather than the support-line normal angle $\psi$, and states only
  $\theta''(P_1) = \theta''(P_2) = 0$ without noting $\theta'(\pi/q) = -\theta'(0)$ at the arc
  junctions. Here `isCircularIsoptic_of_odd_reflection_chordAngle` is stated cleanly on the
  support-line normal angle $\psi$ for $2\pi$-periodic $C^2$ odd-periodic perturbations
  $\theta(\psi + \pi/q) = -\theta(\psi)$ (which automatically ensure $C^2$ junction matching
  $\theta(\pi/q) = -\theta(0)$, $\theta'(\pi/q) = -\theta'(0)$, and
  $\theta''(\pi/q) = -\theta''(0)$ everywhere; the specific Fourier modes
  $\theta(\psi) = k \sin(q\psi)$ of Example 2.7 additionally satisfy
  $\theta(0) = \theta(\pi/q) = 0$ and $\theta''(0) = \theta''(\pi/q) = 0$).
  See `README.md#formalization-notes`.
-/

public section

open Set Real
open scoped Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2504_02907

/-! ### Trigonometric parity helpers -/

private lemma sin_add_nat_mul_two_pi (n : ℕ) (x : ℝ) :
    Real.sin (x + (n : ℝ) * (2 * Real.pi)) = Real.sin x := by
  induction n with
  | zero => simp
  | succ k ih =>
    have heq : x + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) =
        (x + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
      push_cast; ring
    rw [heq, Real.sin_add_two_pi, ih]

private lemma rat_mul_pi_lt_pi {p q : ℕ} (hpq : p < q) :
    (p : ℝ) / (q : ℝ) * Real.pi < Real.pi := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpq_r : (p : ℝ) < (q : ℝ) := Nat.cast_lt.mpr hpq
  calc (p : ℝ) / (q : ℝ) * Real.pi < 1 * Real.pi :=
        mul_lt_mul_of_pos_right ((div_lt_one hq_pos).mpr hpq_r) Real.pi_pos
    _ = Real.pi := one_mul _

/-! ### General $C^2$ odd-reflection perturbation (Proposition 2.5) -/

/-- Explicit $C^2$ smallness threshold ensuring that `α / 2 + θ(ψ)` satisfies the chord-angle
bounds and positive support curvature. -/
noncomputable def oddReflectionBound (α : ℝ) : ℝ :=
  min (α / 4) (min ((Real.pi - α) / 4) (min (1 / 2) ((3 * Real.sin (α / 4)) / 4)))

/-- Definitional unfolding of `oddReflectionBound`. -/
theorem oddReflectionBound_def (α : ℝ) :
    oddReflectionBound α =
      min (α / 4) (min ((Real.pi - α) / 4) (min (1 / 2) ((3 * Real.sin (α / 4)) / 4))) := (rfl)

/-- Positivity of `oddReflectionBound α` for `0 < α < π`. -/
theorem oddReflectionBound_pos {α : ℝ} (hα0 : 0 < α) (hαpi : α < Real.pi) :
    0 < oddReflectionBound α := by
  dsimp [oddReflectionBound]
  refine lt_min (by linarith) (lt_min (by linarith) (lt_min (by norm_num) ?_))
  have hsin : 0 < Real.sin (α / 4) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  linarith

/-- General $C^2$ odd-reflection perturbation construction: for $\alpha = \frac{p}{q} \pi$ with
$0 < p < q$ and $q - p$ odd, any $2\pi$-periodic $C^2$ perturbation $\theta : \mathbb{R} \to
\mathbb{R}$ satisfying $\theta(\psi + \pi / q) = -\theta(\psi)$ and $C^2$-bounded by
`oddReflectionBound α` yields a convex body
`ConvexBody.planarSupportBody (fun ψ ↦ r * Real.sin (α / 2 + θ ψ)) hu` with circular isoptic
`Metric.sphere 0 r` of angle $\alpha$. -/
theorem isCircularIsoptic_of_odd_reflection_chordAngle {r : ℝ} (hr : 0 < r)
    {p q : ℕ} (hp : 0 < p) (hpq : p < q) (hodd : Odd (q - p))
    {θ : ℝ → ℝ} (hθ_per : Function.Periodic θ (2 * Real.pi))
    (hθ_odd : ∀ ψ : ℝ, θ (ψ + Real.pi / (q : ℝ)) = -θ ψ)
    (hθ_c2 : ContDiff ℝ 2 θ)
    (hθ_small : ∀ ψ : ℝ,
      |θ ψ| < oddReflectionBound ((p : ℝ) / (q : ℝ) * Real.pi) ∧
      |deriv θ ψ| < oddReflectionBound ((p : ℝ) / (q : ℝ) * Real.pi) ∧
      |deriv (deriv θ) ψ| < oddReflectionBound ((p : ℝ) / (q : ℝ) * Real.pi)) :
    ∃ hu : ConvexBody.IsPlanarSupportFun
        (fun ψ ↦ r * Real.sin (((p : ℝ) / (q : ℝ) * Real.pi) / 2 + θ ψ)),
      IsCircularIsoptic
        (ConvexBody.planarSupportBody
          (fun ψ ↦ r * Real.sin (((p : ℝ) / (q : ℝ) * Real.pi) / 2 + θ ψ)) hu)
        0 r ((p : ℝ) / (q : ℝ) * Real.pi) := by
  set α : ℝ := (p : ℝ) / (q : ℝ) * Real.pi
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα0 : 0 < α := mul_pos (div_pos (Nat.cast_pos.mpr hp) hq_pos) Real.pi_pos
  have hαpi : α < Real.pi := rat_mul_pi_lt_pi hpq
  set β : ℝ → ℝ := fun ψ ↦ α / 2 + θ ψ
  have hβ_mem : ∀ ψ, β ψ ∈ Ioo 0 (Real.pi / 2) := by
    intro ψ
    have h0 := (abs_lt.mp (hθ_small ψ).1)
    have hb1 : oddReflectionBound α ≤ α / 4 := min_le_left _ _
    have hb2 : oddReflectionBound α ≤ (Real.pi - α) / 4 :=
      (min_le_right _ _).trans (min_le_left _ _)
    dsimp [β]
    exact ⟨by linarith, by linarith⟩
  have hβ_per : Function.Periodic β (2 * Real.pi) := fun ψ ↦ by
    dsimp [β]; rw [hθ_per ψ]
  have hβ_c2 : ContDiff ℝ 2 β := ContDiff.add contDiff_const hθ_c2
  have hd1 : ∀ ψ, deriv β ψ = deriv θ ψ := fun ψ ↦ by
    have hd : HasDerivAt θ (deriv θ ψ) ψ := (hθ_c2.differentiable (by norm_num) ψ).hasDerivAt
    have h1 : HasDerivAt (fun s ↦ α / 2 + θ s) (0 + deriv θ ψ) ψ :=
      HasDerivAt.add (hasDerivAt_const ψ (α / 2)) hd
    change deriv (fun s ↦ α / 2 + θ s) ψ = deriv θ ψ
    rw [h1.deriv]
    ring
  have hd2 : ∀ ψ, deriv (deriv β) ψ = deriv (deriv θ) ψ := fun ψ ↦ by
    have heq : deriv β = deriv θ := funext hd1
    rw [heq]
  have hβ_deriv : ∀ ψ, |deriv β ψ| < 1 := by
    intro ψ
    rw [hd1 ψ]
    have hb3 : oddReflectionBound α ≤ 1 / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith [(hθ_small ψ).2.1]
  have hβ_curv : ∀ ψ,
      0 < deriv (deriv β) ψ * Real.cos (β ψ) + (1 - deriv β ψ ^ 2) * Real.sin (β ψ) := by
    intro ψ
    rw [hd1 ψ, hd2 ψ]
    have h0 := abs_lt.mp (hθ_small ψ).1
    have h1 := abs_lt.mp (hθ_small ψ).2.1
    have h2 := abs_lt.mp (hθ_small ψ).2.2
    have hb1 : oddReflectionBound α ≤ α / 4 := min_le_left _ _
    have hb3 : oddReflectionBound α ≤ 1 / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hb4 : oddReflectionBound α ≤ (3 * Real.sin (α / 4)) / 4 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hsin_ge : Real.sin (α / 4) ≤ Real.sin (β ψ) := by
      refine Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos]) (hβ_mem ψ).2.le ?_
      dsimp [β]; linarith
    have hcos_pos : 0 < Real.cos (β ψ) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [(hβ_mem ψ).1], (hβ_mem ψ).2⟩
    have hcos_le : Real.cos (β ψ) ≤ 1 := Real.cos_le_one _
    have hsq_le : deriv θ ψ ^ 2 ≤ 1 / 4 := by nlinarith
    have hcurv1 : -(3 * Real.sin (α / 4) / 4) < deriv (deriv θ) ψ * Real.cos (β ψ) := by
      nlinarith
    have hcurv2 : (3 / 4) * Real.sin (α / 4) ≤ (1 - deriv θ ψ ^ 2) * Real.sin (β ψ) := by
      have hsin4_pos : 0 < Real.sin (α / 4) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      nlinarith
    linarith
  have hθ_step : ∀ (m : ℕ) (ψ : ℝ),
      (Even m → θ (ψ + (m : ℝ) * (Real.pi / (q : ℝ))) = θ ψ) ∧
      (Odd m → θ (ψ + (m : ℝ) * (Real.pi / (q : ℝ))) = -θ ψ) := by
    intro m
    induction m with
    | zero =>
      intro ψ
      refine ⟨fun _ ↦ by simp, fun ho ↦ absurd ho (by decide)⟩
    | succ k ih =>
      intro ψ
      have heq : ψ + ((k + 1 : ℕ) : ℝ) * (Real.pi / (q : ℝ)) =
          (ψ + (k : ℝ) * (Real.pi / (q : ℝ))) + Real.pi / (q : ℝ) := by
        push_cast; ring
      rw [heq, hθ_odd]
      refine ⟨fun hev ↦ ?_, fun ho ↦ ?_⟩
      · have hkodd : Odd k := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hev)
        rw [(ih ψ).2 hkodd, neg_neg]
      · have hkeven : Even k := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp ho)
        rw [(ih ψ).1 hkeven]
  have hβ_eq : ∀ ψ : ℝ, β ψ + β (ψ + Real.pi - α) = α := by
    intro ψ
    have hshift : ψ + Real.pi - α = ψ + ((q - p : ℕ) : ℝ) * (Real.pi / (q : ℝ)) := by
      have hsub : ((q - p : ℕ) : ℝ) = (q : ℝ) - (p : ℝ) := Nat.cast_sub hpq.le
      rw [hsub]
      dsimp [α]
      field_simp [hq_pos.ne']
      ring
    dsimp [β]
    rw [hshift, (hθ_step (q - p) ψ).2 hodd]
    ring
  refine ⟨isPlanarSupportFun_mul_sin_of_chordAngle hr hβ_mem hβ_per hβ_c2 hβ_curv, ?_⟩
  exact isCircularIsoptic_planarSupportBody_of_chordAngle hr hα0 hαpi
    hβ_mem hβ_per hβ_c2 hβ_deriv hβ_curv hβ_eq

/-- Any nonzero $2\pi$-periodic $C^2$ odd-reflection perturbation $\theta$ bounded by
`oddReflectionBound α` produces a non-disk convex body with circular isoptic `Metric.sphere 0 r`
of angle $\alpha = \frac{p}{q} \pi$. -/
theorem not_isDisk_of_odd_reflection_chordAngle {r : ℝ} (hr : 0 < r)
    {p q : ℕ} (hp : 0 < p) (hpq : p < q) (hodd : Odd (q - p))
    {θ : ℝ → ℝ} (hθ_per : Function.Periodic θ (2 * Real.pi))
    (hθ_odd : ∀ ψ : ℝ, θ (ψ + Real.pi / (q : ℝ)) = -θ ψ)
    (hθ_c2 : ContDiff ℝ 2 θ)
    (hθ_small : ∀ ψ : ℝ,
      |θ ψ| < oddReflectionBound ((p : ℝ) / (q : ℝ) * Real.pi) ∧
      |deriv θ ψ| < oddReflectionBound ((p : ℝ) / (q : ℝ) * Real.pi) ∧
      |deriv (deriv θ) ψ| < oddReflectionBound ((p : ℝ) / (q : ℝ) * Real.pi))
    (hθ_ne : ∃ ψ₀ : ℝ, θ ψ₀ ≠ 0) :
    ¬ IsDisk
      (ConvexBody.planarSupportBody
        (fun ψ ↦ r * Real.sin (((p : ℝ) / (q : ℝ) * Real.pi) / 2 + θ ψ))
        (isCircularIsoptic_of_odd_reflection_chordAngle hr hp hpq hodd
          hθ_per hθ_odd hθ_c2 hθ_small).1) := by
  intro hdisk
  set hex := isCircularIsoptic_of_odd_reflection_chordAngle hr hp hpq hodd
    hθ_per hθ_odd hθ_c2 hθ_small
  obtain ⟨ψ₀, hψ₀_ne⟩ := hθ_ne
  set α : ℝ := (p : ℝ) / (q : ℝ) * Real.pi
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα0 : 0 < α := mul_pos (div_pos (Nat.cast_pos.mpr hp) hq_pos) Real.pi_pos
  have hαpi : α < Real.pi := rat_mul_pi_lt_pi hpq
  set u : ℝ → ℝ := fun ψ ↦ r * Real.sin (α / 2 + θ ψ)
  set S₀ := ConvexBody.planarSupportBody u hex.1
  have hset := eq_closedBall_of_isCircularIsoptic_of_isDisk hex.2 hα0 hαpi hdisk
  have hρ_nn : 0 ≤ r * Real.sin (α / 2) :=
    mul_nonneg hr.le (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  have hS₀_eq : S₀ = ConvexBody.closedBall (0 : Plane) _ hρ_nn :=
    SetLike.ext' (hset.trans (ConvexBody.coe_closedBall (0 : Plane) _ hρ_nn).symm)
  have hsupp := congr_arg
    (fun K : ConvexBody Plane ↦ K.innerSupportFun (ConvexBody.planarUnitVec ψ₀)) hS₀_eq
  rw [ConvexBody.innerSupportFun_planarSupportBody u hex.1 ψ₀,
    innerSupportFun_closedBall (0 : Plane) hρ_nn (ConvexBody.norm_planarUnitVec ψ₀),
    inner_zero_left, zero_add] at hsupp
  have hsin_eq : Real.sin (α / 2 + θ ψ₀) = Real.sin (α / 2) :=
    mul_left_cancel₀ hr.ne' hsupp
  have h0 := abs_lt.mp (hθ_small ψ₀).1
  have hb1 : oddReflectionBound α ≤ α / 4 := min_le_left _ _
  have hb2 : oddReflectionBound α ≤ (Real.pi - α) / 4 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have harc := congr_arg Real.arcsin hsin_eq
  rw [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith),
    Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith)] at harc
  exact hψ₀_ne (by linarith)

/-! ### Remark 2.6: IVT existence of a regular (or star-shaped regular) $2q$-gon orbit -/

/-- For any compact convex body $S$ with circular isoptic `Metric.sphere 0 r` of rational angle
$\alpha = \frac{p}{q} \pi$ ($0 < p < q$), there exists an initial state
$s_0 : \text{ConstantAngleState}$ whose iterates under `constantAngleStep α` all support $S$ at
constant chord angle $\alpha / 2$, advance in polar angle by $\pi - \alpha$ at each step, and close
after $2q$ steps into a (potentially star-shaped) regular $2q$-gon. -/
theorem exists_regular_polygon_orbit {S : ConvexBody Plane} {r α : ℝ}
    (hiso : IsCircularIsoptic S 0 r α) (p q : ℕ) (hp : 0 < p) (hpq : p < q)
    (hα : α = (p : ℝ) / (q : ℝ) * Real.pi) :
    ∃ s₀ : ConstantAngleState,
      (∀ n : ℕ,
        S.innerSupportFun (ConvexBody.planarUnitVec (((constantAngleStep α)^[n] s₀).normalAngle)) =
          ((constantAngleStep α)^[n] s₀).chordDistance r) ∧
      (∀ n : ℕ, ((constantAngleStep α)^[n] s₀).chordAngle = α / 2) ∧
      (∀ n : ℕ, ((constantAngleStep α)^[n] s₀).posAngle = s₀.posAngle + (n : ℝ) * (Real.pi - α)) ∧
      ((constantAngleStep α)^[2 * q] s₀).point r = s₀.point r := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα0 : 0 < α := by
    rw [hα]
    exact mul_pos (div_pos (Nat.cast_pos.mpr hp) hq_pos) Real.pi_pos
  have hαpi : α < Real.pi := by
    rw [hα]
    exact rat_mul_pi_lt_pi hpq
  set f : ℝ → ℝ := fun ψ ↦ chordAngle S r ψ - α / 2
  have hf_cont : Continuous f := (continuous_chordAngle S r).sub continuous_const
  have hf_opp : f (Real.pi - α) = -f 0 := by
    have hsum := chordAngle_add_chordAngle_sub_eq hiso hα0 hαpi 0
    rw [zero_add] at hsum
    dsimp [f]
    linarith
  have hex_ψ₀ : ∃ ψ₀ : ℝ, chordAngle S r ψ₀ = α / 2 := by
    have hle : 0 ≤ Real.pi - α := by linarith
    rcases le_total 0 (f 0) with h0 | h0
    · have h1 : f (Real.pi - α) ≤ 0 := by linarith
      obtain ⟨ψ₀, -, hψ₀⟩ := intermediate_value_Icc' hle hf_cont.continuousOn ⟨h1, h0⟩
      exact ⟨ψ₀, sub_eq_zero.mp hψ₀⟩
    · have h1 : 0 ≤ f (Real.pi - α) := by linarith
      obtain ⟨ψ₀, -, hψ₀⟩ := intermediate_value_Icc hle hf_cont.continuousOn ⟨h0, h1⟩
      exact ⟨ψ₀, sub_eq_zero.mp hψ₀⟩
  obtain ⟨ψ₀, hψ₀⟩ := hex_ψ₀
  let s₀ : ConstantAngleState := tangentChordState S r ψ₀
  have hs₀_eq : s₀ = ⟨ψ₀ - Real.pi / 2 + α / 2, α / 2⟩ := by
    simp [s₀, tangentChordState_def, hψ₀]
  have hsupp : ∀ n : ℕ,
      S.innerSupportFun (ConvexBody.planarUnitVec (((constantAngleStep α)^[n] s₀).normalAngle)) =
        ((constantAngleStep α)^[n] s₀).chordDistance r :=
    fun n ↦ innerSupportFun_iterate_tangentChordState hiso hα0 hαpi ψ₀ n
  have horb : ∀ n : ℕ,
      ((constantAngleStep α)^[n] s₀).posAngle = s₀.posAngle + (n : ℝ) * (Real.pi - α) ∧
      ((constantAngleStep α)^[n] s₀).chordAngle = α / 2 := by
    intro n
    induction n with
    | zero => simp [hs₀_eq]
    | succ k ih =>
      rw [Function.iterate_succ_apply', constantAngleStep_def]
      refine ⟨?_, ?_⟩
      · dsimp only
        rw [ih.1, ih.2]
        push_cast; ring
      · dsimp only
        rw [ih.2]; ring
  refine ⟨s₀, hsupp, fun n ↦ (horb n).2, fun n ↦ (horb n).1, ?_⟩
  rw [ConstantAngleState.point_def, ConstantAngleState.point_def]
  congr 1
  rw [(horb (2 * q)).1]
  have h2q : ((2 * q : ℕ) : ℝ) * (Real.pi - α) = ((q - p : ℕ) : ℝ) * (2 * Real.pi) := by
    have hsub : ((q - p : ℕ) : ℝ) = (q : ℝ) - (p : ℝ) := Nat.cast_sub hpq.le
    rw [hsub, hα]
    push_cast
    field_simp [hq_pos.ne']
  rw [h2q]
  have hper_nat : ∀ (m : ℕ) (x : ℝ),
      ConvexBody.planarUnitVec (x + (m : ℝ) * (2 * Real.pi)) = ConvexBody.planarUnitVec x := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      have heq : x + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) =
          (x + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
        push_cast; ring
      rw [heq, ConvexBody.planarUnitVec_add_two_pi, ih]
  exact hper_nat (q - p) s₀.posAngle

/-! ### Example 2.7: Analytic Fourier family of non-disk constant-angle shapes -/

/-- Explicit real-analytic Fourier chord-angle profile
$\beta_k(\psi) = \frac{\alpha}{2} + k \sin(q \psi)$ for $\alpha = \frac{p}{q} \pi$. -/
noncomputable def analyticChordProfile (p q : ℕ) (k ψ : ℝ) : ℝ :=
  ((p : ℝ) / (q : ℝ) * Real.pi) / 2 + k * Real.sin ((q : ℝ) * ψ)

/-- Definitional unfolding of `analyticChordProfile`. -/
theorem analyticChordProfile_def (p q : ℕ) (k ψ : ℝ) :
    analyticChordProfile p q k ψ =
      ((p : ℝ) / (q : ℝ) * Real.pi) / 2 + k * Real.sin ((q : ℝ) * ψ) := (rfl)

/-- Explicit positive amplitude bound for `analyticChordProfile`. -/
noncomputable def analyticFourierBound (p q : ℕ) : ℝ :=
  oddReflectionBound ((p : ℝ) / (q : ℝ) * Real.pi) / ((q : ℝ) ^ 2 + 1)

/-- Definitional unfolding of `analyticFourierBound`. -/
theorem analyticFourierBound_def (p q : ℕ) :
    analyticFourierBound p q =
      oddReflectionBound ((p : ℝ) / (q : ℝ) * Real.pi) / ((q : ℝ) ^ 2 + 1) := (rfl)

/-- Positivity of `analyticFourierBound p q` when `0 < p` and `p < q`. -/
theorem analyticFourierBound_pos {p q : ℕ} (hp : 0 < p) (hpq : p < q) :
    0 < analyticFourierBound p q := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα0 : 0 < (p : ℝ) / (q : ℝ) * Real.pi :=
    mul_pos (div_pos (Nat.cast_pos.mpr hp) hq_pos) Real.pi_pos
  have hαpi : (p : ℝ) / (q : ℝ) * Real.pi < Real.pi := by
    have hpq_r : (p : ℝ) < (q : ℝ) := Nat.cast_lt.mpr hpq
    calc (p : ℝ) / (q : ℝ) * Real.pi < 1 * Real.pi :=
          mul_lt_mul_of_pos_right ((div_lt_one hq_pos).mpr hpq_r) Real.pi_pos
      _ = Real.pi := one_mul _
  exact div_pos (oddReflectionBound_pos hα0 hαpi) (by positivity)

private lemma analyticSinPerturbation_props {p q : ℕ} (hp : 0 < p) (hpq : p < q)
    {k : ℝ} (hk : |k| < analyticFourierBound p q) :
    let θ : ℝ → ℝ := fun ψ ↦ k * Real.sin ((q : ℝ) * ψ)
    Function.Periodic θ (2 * Real.pi) ∧
    (∀ ψ : ℝ, θ (ψ + Real.pi / (q : ℝ)) = -θ ψ) ∧
    ContDiff ℝ 2 θ ∧
    ∀ ψ : ℝ,
      |θ ψ| < oddReflectionBound ((p : ℝ) / (q : ℝ) * Real.pi) ∧
      |deriv θ ψ| < oddReflectionBound ((p : ℝ) / (q : ℝ) * Real.pi) ∧
      |deriv (deriv θ) ψ| < oddReflectionBound ((p : ℝ) / (q : ℝ) * Real.pi) := by
  intro θ
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hper : Function.Periodic θ (2 * Real.pi) := fun ψ ↦ by
    dsimp [θ]
    rw [show (q : ℝ) * (ψ + 2 * Real.pi) = (q : ℝ) * ψ + (q : ℝ) * (2 * Real.pi) by ring,
      sin_add_nat_mul_two_pi q]
  have hodd_step : ∀ ψ : ℝ, θ (ψ + Real.pi / (q : ℝ)) = -θ ψ := fun ψ ↦ by
    dsimp [θ]
    have harg : (q : ℝ) * (ψ + Real.pi / (q : ℝ)) = (q : ℝ) * ψ + Real.pi := by
      field_simp [hq_pos.ne']
    rw [harg, Real.sin_add_pi]
    ring
  have hc2 : ContDiff ℝ 2 θ :=
    ContDiff.mul contDiff_const (Real.contDiff_sin.comp (ContDiff.mul contDiff_const contDiff_id))
  have hd1 : ∀ ψ, deriv θ ψ = k * (q : ℝ) * Real.cos ((q : ℝ) * ψ) := fun ψ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ (q : ℝ) * s) ((q : ℝ) * 1) ψ :=
      HasDerivAt.const_mul (q : ℝ) (hasDerivAt_id ψ)
    have h1 : HasDerivAt (fun s : ℝ ↦ k * Real.sin ((q : ℝ) * s))
        (k * (Real.cos ((q : ℝ) * ψ) * ((q : ℝ) * 1))) ψ :=
      HasDerivAt.const_mul k ((Real.hasDerivAt_sin ((q : ℝ) * ψ)).comp ψ hlin)
    dsimp [θ]
    rw [h1.deriv]
    ring
  have hd2 : ∀ ψ, deriv (deriv θ) ψ = -(k * (q : ℝ) ^ 2 * Real.sin ((q : ℝ) * ψ)) := fun ψ ↦ by
    have heq : deriv θ = fun s ↦ k * (q : ℝ) * Real.cos ((q : ℝ) * s) := funext hd1
    rw [heq]
    have hlin : HasDerivAt (fun s : ℝ ↦ (q : ℝ) * s) ((q : ℝ) * 1) ψ :=
      HasDerivAt.const_mul (q : ℝ) (hasDerivAt_id ψ)
    have h1 : HasDerivAt (fun s : ℝ ↦ k * (q : ℝ) * Real.cos ((q : ℝ) * s))
        (k * (q : ℝ) * (-Real.sin ((q : ℝ) * ψ) * ((q : ℝ) * 1))) ψ :=
      HasDerivAt.const_mul (k * (q : ℝ)) ((Real.hasDerivAt_cos ((q : ℝ) * ψ)).comp ψ hlin)
    rw [h1.deriv]
    ring
  have hB_pos : 0 < oddReflectionBound ((p : ℝ) / (q : ℝ) * Real.pi) := by
    have hα0 : 0 < (p : ℝ) / (q : ℝ) * Real.pi :=
      mul_pos (div_pos (Nat.cast_pos.mpr hp) hq_pos) Real.pi_pos
    have hαpi : (p : ℝ) / (q : ℝ) * Real.pi < Real.pi := by
      have hpq_r : (p : ℝ) < (q : ℝ) := Nat.cast_lt.mpr hpq
      calc (p : ℝ) / (q : ℝ) * Real.pi < 1 * Real.pi :=
            mul_lt_mul_of_pos_right ((div_lt_one hq_pos).mpr hpq_r) Real.pi_pos
        _ = Real.pi := one_mul _
    exact oddReflectionBound_pos hα0 hαpi
  have hk_mul : |k| * ((q : ℝ) ^ 2 + 1) < oddReflectionBound ((p : ℝ) / (q : ℝ) * Real.pi) :=
    (lt_div_iff₀ (by positivity)).mp hk
  refine ⟨hper, hodd_step, hc2, fun ψ ↦ ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · dsimp [θ]
    rw [abs_mul]
    calc |k| * |Real.sin ((q : ℝ) * ψ)|
        ≤ |k| * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg k)
      _ ≤ |k| * ((q : ℝ) ^ 2 + 1) := by nlinarith [abs_nonneg k, sq_nonneg (q : ℝ)]
      _ < _ := hk_mul
  · rw [hd1 ψ, abs_mul, abs_mul, abs_of_pos hq_pos]
    calc |k| * (q : ℝ) * |Real.cos ((q : ℝ) * ψ)|
        ≤ |k| * (q : ℝ) * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
      _ ≤ |k| * ((q : ℝ) ^ 2 + 1) := by nlinarith [abs_nonneg k, sq_nonneg ((q : ℝ) - 1)]
      _ < _ := hk_mul
  · rw [hd2 ψ, abs_neg, abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hq_pos)]
    calc |k| * (q : ℝ) ^ 2 * |Real.sin ((q : ℝ) * ψ)|
        ≤ |k| * (q : ℝ) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
      _ ≤ |k| * ((q : ℝ) ^ 2 + 1) := by nlinarith [abs_nonneg k]
      _ < _ := hk_mul

/-- The explicit analytic convex body $S_k$ with support function
$h_{S_k}(e(\psi)) = \langle O, e(\psi) \rangle + r \sin(\alpha / 2 + k \sin(q \psi))$. -/
noncomputable def analyticFourierIsopticBody (O : Plane) {r : ℝ} (hr : 0 < r)
    {p q : ℕ} (hp : 0 < p) (hpq : p < q) (hodd : Odd (q - p))
    {k : ℝ} (hk : |k| < analyticFourierBound p q) : ConvexBody Plane :=
  let hprops := analyticSinPerturbation_props hp hpq hk
  let hex := isCircularIsoptic_of_odd_reflection_chordAngle hr hp hpq hodd
    hprops.1 hprops.2.1 hprops.2.2.1 hprops.2.2.2
  O +ᵥ ConvexBody.planarSupportBody
    (fun ψ ↦ r * Real.sin (analyticChordProfile p q k ψ)) hex.1

/-- Support function of `analyticFourierIsopticBody` on unit vectors `planarUnitVec ψ`. -/
theorem innerSupportFun_analyticFourierIsopticBody (O : Plane) {r : ℝ} (hr : 0 < r)
    {p q : ℕ} (hp : 0 < p) (hpq : p < q) (hodd : Odd (q - p))
    {k : ℝ} (hk : |k| < analyticFourierBound p q) (ψ : ℝ) :
    (analyticFourierIsopticBody O hr hp hpq hodd hk).innerSupportFun
      (ConvexBody.planarUnitVec ψ) =
      inner ℝ O (ConvexBody.planarUnitVec ψ) +
        r * Real.sin (analyticChordProfile p q k ψ) := by
  dsimp [analyticFourierIsopticBody, analyticChordProfile]
  rw [ConvexBody.innerSupportFun_vadd, ConvexBody.innerSupportFun_planarSupportBody]

/-- Parametric support-envelope curve of `analyticFourierIsopticBody`:
$\gamma(\psi) = O + u(\psi) e(\psi) + u'(\psi) e'(\psi)$ for
$u(\psi) = r \sin(\frac{\alpha}{2} + k \sin(q \psi))$. -/
noncomputable def analyticFourierBoundaryCurve (O : Plane) (r : ℝ) (p q : ℕ) (k ψ : ℝ) : Plane :=
  O + ConvexBody.planarSupportCurve (fun t ↦ r * Real.sin (analyticChordProfile p q k t)) ψ

/-- Definitional unfolding of `analyticFourierBoundaryCurve`. -/
theorem analyticFourierBoundaryCurve_def (O : Plane) (r : ℝ) (p q : ℕ) (k ψ : ℝ) :
    analyticFourierBoundaryCurve O r p q k ψ =
      O + ConvexBody.planarSupportCurve (fun t ↦ r * Real.sin (analyticChordProfile p q k t)) ψ :=
  (rfl)

private lemma analyticAt_planarUnitVec (ψ : ℝ) :
    AnalyticAt ℝ ConvexBody.planarUnitVec ψ := by
  have heq : ConvexBody.planarUnitVec =
      fun t : ℝ ↦ Real.cos t • (!₂[(1 : ℝ), 0] : Plane) +
        Real.sin t • (!₂[(0 : ℝ), 1] : Plane) := by
    ext t i
    fin_cases i
    · simp [ConvexBody.planarUnitVec_zero_coord]
    · simp [ConvexBody.planarUnitVec_one_coord]
  rw [heq]
  exact (Real.analyticAt_cos.smul analyticAt_const).add
    (Real.analyticAt_sin.smul analyticAt_const)

private lemma analyticAt_planarTangentVec (ψ : ℝ) :
    AnalyticAt ℝ ConvexBody.planarTangentVec ψ := by
  have heq : ConvexBody.planarTangentVec =
      fun t : ℝ ↦ (-Real.sin t) • (!₂[(1 : ℝ), 0] : Plane) +
        Real.cos t • (!₂[(0 : ℝ), 1] : Plane) := by
    ext t i
    fin_cases i
    · simp [ConvexBody.planarTangentVec_zero_coord]
    · simp [ConvexBody.planarTangentVec_one_coord]
  rw [heq]
  exact (Real.analyticAt_sin.neg.smul analyticAt_const).add
    (Real.analyticAt_cos.smul analyticAt_const)

/-- The parametric curve `analyticFourierBoundaryCurve O r p q k` is real-analytic at every angle
`ψ : ℝ`. -/
theorem analyticAt_analyticFourierBoundaryCurve (O : Plane) (r : ℝ) (p q : ℕ) (k ψ : ℝ) :
    AnalyticAt ℝ (analyticFourierBoundaryCurve O r p q k) ψ := by
  set u : ℝ → ℝ := fun t ↦ r * Real.sin (analyticChordProfile p q k t)
  have hprof_an : ∀ t : ℝ, AnalyticAt ℝ (analyticChordProfile p q k) t := fun t ↦ by
    change AnalyticAt ℝ
      (fun s : ℝ ↦ ((p : ℝ) / (q : ℝ) * Real.pi) / 2 + k * Real.sin ((q : ℝ) * s)) t
    exact analyticAt_const.add
      (analyticAt_const.mul (Real.analyticAt_sin.comp (analyticAt_const.mul analyticAt_id)))
  have hu_an : AnalyticAt ℝ u ψ :=
    analyticAt_const.mul (Real.analyticAt_sin.comp (hprof_an ψ))
  have hdu_eq : deriv u = fun t ↦
      r * Real.cos (analyticChordProfile p q k t) * (k * (q : ℝ) * Real.cos ((q : ℝ) * t)) := by
    ext t
    have hlin : HasDerivAt (fun s : ℝ ↦ (q : ℝ) * s) ((q : ℝ) * 1) t :=
      (hasDerivAt_id t).const_mul (q : ℝ)
    have hsin : HasDerivAt (fun s : ℝ ↦ k * Real.sin ((q : ℝ) * s))
        (k * (Real.cos ((q : ℝ) * t) * ((q : ℝ) * 1))) t :=
      ((Real.hasDerivAt_sin ((q : ℝ) * t)).comp t hlin).const_mul k
    have hprof_d : HasDerivAt (analyticChordProfile p q k)
        (0 + k * (Real.cos ((q : ℝ) * t) * ((q : ℝ) * 1))) t :=
      (hasDerivAt_const t _).add hsin
    have hu_d : HasDerivAt u
        (r * (Real.cos (analyticChordProfile p q k t) *
          (0 + k * (Real.cos ((q : ℝ) * t) * ((q : ℝ) * 1))))) t :=
      ((Real.hasDerivAt_sin _).comp t hprof_d).const_mul r
    rw [hu_d.deriv]
    ring
  have hdu_an : AnalyticAt ℝ (deriv u) ψ := by
    rw [hdu_eq]
    exact (analyticAt_const.mul (Real.analyticAt_cos.comp (hprof_an ψ))).mul
      (analyticAt_const.mul (Real.analyticAt_cos.comp (analyticAt_const.mul analyticAt_id)))
  have hcurve_eq : analyticFourierBoundaryCurve O r p q k =
      fun t ↦ O + (u t • ConvexBody.planarUnitVec t + deriv u t • ConvexBody.planarTangentVec t) :=
    funext fun t ↦ by rw [analyticFourierBoundaryCurve, ConvexBody.planarSupportCurve_def]
  rw [hcurve_eq]
  exact analyticAt_const.add
    ((hu_an.smul (analyticAt_planarUnitVec ψ)).add (hdu_an.smul (analyticAt_planarTangentVec ψ)))

/-- Every point on `analyticFourierBoundaryCurve` lies on the topological boundary (`frontier`) of
`analyticFourierIsopticBody`. -/
theorem analyticFourierBoundaryCurve_mem_frontier (O : Plane) {r : ℝ} (hr : 0 < r)
    {p q : ℕ} (hp : 0 < p) (hpq : p < q) (hodd : Odd (q - p))
    {k : ℝ} (hk : |k| < analyticFourierBound p q) (ψ : ℝ) :
    analyticFourierBoundaryCurve O r p q k ψ ∈
      frontier (analyticFourierIsopticBody O hr hp hpq hodd hk : Set Plane) := by
  set S := analyticFourierIsopticBody O hr hp hpq hodd hk
  set u : ℝ → ℝ := fun t ↦ r * Real.sin (analyticChordProfile p q k t)
  set hu := (isCircularIsoptic_of_odd_reflection_chordAngle hr hp hpq hodd
    (analyticSinPerturbation_props hp hpq hk).1
    (analyticSinPerturbation_props hp hpq hk).2.1
    (analyticSinPerturbation_props hp hpq hk).2.2.1
    (analyticSinPerturbation_props hp hpq hk).2.2.2).1
  set x₀ := ConvexBody.planarSupportCurve u ψ
  have hx₀_mem : x₀ ∈ ConvexBody.planarSupportBody u hu :=
    ConvexBody.planarSupportCurve_mem_planarSupportBody hu ψ
  have hmem : analyticFourierBoundaryCurve O r p q k ψ ∈ (S : Set Plane) := by
    change O + x₀ ∈ O +ᵥ ConvexBody.planarSupportBody u hu
    rw [ConvexBody.mem_vadd, neg_add_cancel_left]
    exact hx₀_mem
  have hsupp_attain : inner ℝ (analyticFourierBoundaryCurve O r p q k ψ)
      (ConvexBody.planarUnitVec ψ) = S.innerSupportFun (ConvexBody.planarUnitVec ψ) := by
    rw [analyticFourierBoundaryCurve, inner_add_left,
      ConvexBody.inner_planarSupportCurve_planarUnitVec,
      innerSupportFun_analyticFourierIsopticBody]
  rw [frontier, S.isCompact.isClosed.closure_eq]
  refine ⟨hmem, fun hint ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  set y := analyticFourierBoundaryCurve O r p q k ψ + (ε / 2) • ConvexBody.planarUnitVec ψ
  have hy_ball : y ∈ Metric.ball (analyticFourierBoundaryCurve O r p q k ψ) ε := by
    rw [Metric.mem_ball, dist_self_add_left, norm_smul,
      Real.norm_of_nonneg (by positivity), ConvexBody.norm_planarUnitVec, mul_one]
    linarith
  have hy_le := S.inner_le_innerSupportFun (ConvexBody.planarUnitVec ψ) (hball hy_ball)
  rw [inner_add_left, hsupp_attain, real_inner_smul_left, real_inner_self_eq_norm_sq,
    ConvexBody.norm_planarUnitVec, one_pow, mul_one] at hy_le
  linarith

/-- Every `analyticFourierIsopticBody` has circular isoptic `Metric.sphere O r` of angle
$\alpha = \frac{p}{q} \pi$. -/
theorem isCircularIsoptic_analyticFourierIsopticBody (O : Plane) {r : ℝ} (hr : 0 < r)
    {p q : ℕ} (hp : 0 < p) (hpq : p < q) (hodd : Odd (q - p))
    {k : ℝ} (hk : |k| < analyticFourierBound p q) :
    IsCircularIsoptic (analyticFourierIsopticBody O hr hp hpq hodd hk) O r
      ((p : ℝ) / (q : ℝ) * Real.pi) := by
  have hprops := analyticSinPerturbation_props hp hpq hk
  have hex := isCircularIsoptic_of_odd_reflection_chordAngle hr hp hpq hodd
    hprops.1 hprops.2.1 hprops.2.2.1 hprops.2.2.2
  have h0 := hex.2
  rw [isCircularIsoptic_def] at h0 ⊢
  rcases h0 with ⟨_, hsub0, hang0⟩
  refine ⟨hr, fun x hx ↦ ?_, fun P hP ↦ ?_⟩
  · have hx0 : -O + x ∈ ConvexBody.planarSupportBody
        (fun ψ ↦ r * Real.sin (analyticChordProfile p q k ψ)) hex.1 :=
      ConvexBody.mem_vadd.mp hx
    have hb := hsub0 hx0
    rw [Metric.mem_ball, dist_zero_right] at hb
    rwa [Metric.mem_ball, dist_eq_norm, show x - O = -O + x by abel]
  · have hP0 : P - O ∈ Metric.sphere (0 : Plane) r := by
      simpa [Metric.mem_sphere, dist_eq_norm] using hP
    have hshift := angleOfSight_vadd
      (ConvexBody.planarSupportBody (fun ψ ↦ r * Real.sin (analyticChordProfile p q k ψ)) hex.1)
      O (P - O)
    rw [add_sub_cancel] at hshift
    exact hshift.trans (hang0 (P - O) hP0)

/-- For every nonzero `k` with `|k| < analyticFourierBound p q`, `analyticFourierIsopticBody` is
not a disk. -/
theorem not_isDisk_analyticFourierIsopticBody (O : Plane) {r : ℝ} (hr : 0 < r)
    {p q : ℕ} (hp : 0 < p) (hpq : p < q) (hodd : Odd (q - p))
    {k : ℝ} (hk : |k| < analyticFourierBound p q) (hk_ne : k ≠ 0) :
    ¬ IsDisk (analyticFourierIsopticBody O hr hp hpq hodd hk) := by
  intro hdisk
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  set α : ℝ := (p : ℝ) / (q : ℝ) * Real.pi
  have hα0 : 0 < α := mul_pos (div_pos (Nat.cast_pos.mpr hp) hq_pos) Real.pi_pos
  have hαpi : α < Real.pi := rat_mul_pi_lt_pi hpq
  set S := analyticFourierIsopticBody O hr hp hpq hodd hk
  have hiso := isCircularIsoptic_analyticFourierIsopticBody O hr hp hpq hodd hk
  have hset := eq_closedBall_of_isCircularIsoptic_of_isDisk hiso hα0 hαpi hdisk
  have hρ_nn : 0 ≤ r * Real.sin (α / 2) :=
    mul_nonneg hr.le (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  have hS_eq : S = ConvexBody.closedBall O _ hρ_nn :=
    SetLike.ext' (hset.trans (ConvexBody.coe_closedBall O _ hρ_nn).symm)
  set ψ₁ : ℝ := Real.pi / (2 * (q : ℝ))
  have hsupp := congr_arg
    (fun K : ConvexBody Plane ↦ K.innerSupportFun (ConvexBody.planarUnitVec ψ₁)) hS_eq
  rw [innerSupportFun_analyticFourierIsopticBody O hr hp hpq hodd hk ψ₁,
    innerSupportFun_closedBall O hρ_nn (ConvexBody.norm_planarUnitVec ψ₁)] at hsupp
  have hqψ₁ : (q : ℝ) * ψ₁ = Real.pi / 2 := by
    dsimp [ψ₁]; field_simp [hq_pos.ne']
  have hprof1 : analyticChordProfile p q k ψ₁ = α / 2 + k := by
    dsimp [analyticChordProfile, α]
    rw [hqψ₁, Real.sin_pi_div_two, mul_one]
  rw [hprof1] at hsupp
  have hsin_eq : Real.sin (α / 2 + k) = Real.sin (α / 2) :=
    mul_left_cancel₀ hr.ne' (by linarith)
  have hfb_le : analyticFourierBound p q ≤ oddReflectionBound α := by
    dsimp [analyticFourierBound, α]
    exact div_le_self (oddReflectionBound_pos hα0 hαpi).le (by nlinarith [sq_nonneg (q : ℝ)])
  have hk_bound : |k| < α / 4 := hk.trans_le (hfb_le.trans (min_le_left _ _))
  have hk_pi_bound : |k| < (Real.pi - α) / 4 :=
    hk.trans_le (hfb_le.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hk_lo := abs_lt.mp hk_bound
  have hk_pi := abs_lt.mp hk_pi_bound
  have harc := congr_arg Real.arcsin hsin_eq
  rw [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith),
    Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith)] at harc
  exact hk_ne (by linarith)

/-- Injectivity of the analytic Fourier family $k \mapsto S_k$ on
`(-analyticFourierBound p q, analyticFourierBound p q)`. -/
theorem analyticFourierIsopticBody_injective (O : Plane) {r : ℝ} (hr : 0 < r)
    {p q : ℕ} (hp : 0 < p) (hpq : p < q) (hodd : Odd (q - p))
    {k₁ k₂ : ℝ} (hk₁ : |k₁| < analyticFourierBound p q) (hk₂ : |k₂| < analyticFourierBound p q)
    (heq : analyticFourierIsopticBody O hr hp hpq hodd hk₁ =
      analyticFourierIsopticBody O hr hp hpq hodd hk₂) :
    k₁ = k₂ := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  set α : ℝ := (p : ℝ) / (q : ℝ) * Real.pi
  have hα0 : 0 < α := mul_pos (div_pos (Nat.cast_pos.mpr hp) hq_pos) Real.pi_pos
  have hαpi : α < Real.pi := rat_mul_pi_lt_pi hpq
  set ψ₁ : ℝ := Real.pi / (2 * (q : ℝ))
  have hsupp := congr_arg (fun S : ConvexBody Plane ↦
    S.innerSupportFun (ConvexBody.planarUnitVec ψ₁)) heq
  rw [innerSupportFun_analyticFourierIsopticBody O hr hp hpq hodd hk₁ ψ₁,
    innerSupportFun_analyticFourierIsopticBody O hr hp hpq hodd hk₂ ψ₁] at hsupp
  have hqψ₁ : (q : ℝ) * ψ₁ = Real.pi / 2 := by
    dsimp [ψ₁]; field_simp [hq_pos.ne']
  have hsin_eq : Real.sin (α / 2 + k₁) = Real.sin (α / 2 + k₂) := by
    have h1 : r * Real.sin (analyticChordProfile p q k₁ ψ₁) =
        r * Real.sin (analyticChordProfile p q k₂ ψ₁) := by linarith
    have h2 := mul_left_cancel₀ hr.ne' h1
    dsimp [analyticChordProfile, α] at h2
    rwa [hqψ₁, Real.sin_pi_div_two, mul_one, mul_one] at h2
  have hfb_le : analyticFourierBound p q ≤ oddReflectionBound α := by
    dsimp [analyticFourierBound, α]
    exact div_le_self (oddReflectionBound_pos hα0 hαpi).le (by nlinarith [sq_nonneg (q : ℝ)])
  have hk₁' : |k₁| < α / 4 := hk₁.trans_le (hfb_le.trans (min_le_left _ _))
  have hk₂' : |k₂| < α / 4 := hk₂.trans_le (hfb_le.trans (min_le_left _ _))
  have hk₁_pi : |k₁| < (Real.pi - α) / 4 :=
    hk₁.trans_le (hfb_le.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hk₂_pi : |k₂| < (Real.pi - α) / 4 :=
    hk₂.trans_le (hfb_le.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hk₁_lo : -(α / 4) < k₁ := (abs_lt.mp hk₁').1
  have hk₁_hi : k₁ < α / 4 := (abs_lt.mp hk₁').2
  have hk₂_lo : -(α / 4) < k₂ := (abs_lt.mp hk₂').1
  have hk₂_hi : k₂ < α / 4 := (abs_lt.mp hk₂').2
  have hk₁_pi_hi : k₁ < (Real.pi - α) / 4 := (abs_lt.mp hk₁_pi).2
  have hk₂_pi_hi : k₂ < (Real.pi - α) / 4 := (abs_lt.mp hk₂_pi).2
  have hdiff_sin : Real.sin (α / 2 + k₁) - Real.sin (α / 2 + k₂) = 0 := sub_eq_zero.mpr hsin_eq
  rw [Real.sin_sub_sin,
    show (α / 2 + k₁ - (α / 2 + k₂)) / 2 = (k₁ - k₂) / 2 by ring,
    show (α / 2 + k₁ + (α / 2 + k₂)) / 2 = (α + k₁ + k₂) / 2 by ring] at hdiff_sin
  have hcos_pos : 0 < Real.cos ((α + k₁ + k₂) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsin_diff : Real.sin ((k₁ - k₂) / 2) = 0 := by
    have hmul : (2 * Real.cos ((α + k₁ + k₂) / 2)) * Real.sin ((k₁ - k₂) / 2) = 0 := by
      linarith
    exact (mul_eq_zero.mp hmul).resolve_left (by positivity)
  have h := congr_arg Real.arcsin hsin_diff
  rw [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
    Real.arcsin_zero] at h
  linarith

/-! ### Theorem 1.3: Complete Classification and Uncountability -/

/-- For any center $O \in \mathrm{Plane}$, radius $r > 0$, and angle $\alpha \in (0, \pi)$, there
exists a compact convex body $S$ other than a disk having circular isoptic `Metric.sphere O r` of
angle $\alpha$ if and only if $\alpha = \frac{p}{q} \pi$ for coprime natural numbers $0 < p < q$
with $q - p$ odd. -/
theorem exists_nonDisk_isCircularIsoptic_iff (O : Plane) {r α : ℝ}
    (hr : 0 < r) (hα0 : 0 < α) (hαpi : α < Real.pi) :
    (∃ S : ConvexBody Plane, IsCircularIsoptic S O r α ∧ ¬ IsDisk S) ↔
      ∃ (p q : ℕ), 0 < p ∧ p < q ∧ Nat.Coprime p q ∧ Odd (q - p) ∧
        α = (p : ℝ) / (q : ℝ) * Real.pi := by
  constructor
  · rintro ⟨S, hiso, hnot_disk⟩
    by_contra hno
    by_cases hirr : Irrational (α / Real.pi)
    · exact hnot_disk (isCircularIsoptic_imp_isDisk_of_irrational hiso hα0 hαpi hirr)
    · rw [Irrational, not_not] at hirr
      rcases hirr with ⟨q₀, hq₀⟩
      have hα_rat : α = (q₀ : ℝ) * Real.pi := by
        have h := congr_arg (fun t : ℝ ↦ t * Real.pi) hq₀
        rw [div_mul_cancel₀ _ Real.pi_ne_zero] at h
        exact h.symm
      have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := by
        by_contra hle; push Not at hle
        have : (q₀ : ℝ) * Real.pi ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle Real.pi_pos.le
        linarith
      have hq₀_lt_one : (q₀ : ℝ) < 1 := by
        by_contra hge; push Not at hge
        have : 1 * Real.pi ≤ (q₀ : ℝ) * Real.pi :=
          mul_le_mul_of_nonneg_right hge Real.pi_pos.le
        linarith
      have hq₀_pos_rat : (0 : ℚ) < q₀ := Rat.cast_pos.mp hq₀_pos
      have hq₀_lt_one_rat : q₀ < 1 := Rat.cast_lt.mp (by simpa using hq₀_lt_one)
      have hnum_pos : 0 < q₀.num := Rat.num_pos.mpr hq₀_pos_rat
      set p : ℕ := q₀.num.toNat
      set q : ℕ := q₀.den
      have hp_eq : (p : ℤ) = q₀.num := Int.toNat_of_nonneg hnum_pos.le
      have hp : 0 < p := by omega
      have hq_pos_nat : 0 < q := q₀.den_nz.bot_lt
      have hpq : p < q := by
        have h1 : (q₀.num : ℚ) < (q₀.den : ℚ) := by
          have hlt := hq₀_lt_one_rat
          rw [← Rat.num_div_den q₀] at hlt
          exact (div_lt_one (Nat.cast_pos.mpr hq_pos_nat)).mp hlt
        have h2 : q₀.num < (q₀.den : ℤ) := by exact_mod_cast h1
        omega
      have hcop : Nat.Coprime p q := by
        have hc := q₀.reduced
        rw [← hp_eq] at hc
        simpa using hc
      have hα_pq : α = (p : ℝ) / (q : ℝ) * Real.pi := by
        rw [hα_rat, ← Rat.num_div_den q₀, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast,
          ← hp_eq, Int.cast_natCast]
      have heven : Even (q - p) := by
        rw [← Nat.not_odd_iff_even]
        intro hodd
        exact hno ⟨p, q, hp, hpq, hcop, hodd, hα_pq⟩
      exact hnot_disk
        (isCircularIsoptic_imp_isDisk_of_even_sub hiso p q hp hpq hcop heven hα_pq)
  · rintro ⟨p, q, hp, hpq, _, hodd, hα⟩
    have hb_pos : 0 < analyticFourierBound p q := analyticFourierBound_pos hp hpq
    set k : ℝ := analyticFourierBound p q / 2
    have hk : |k| < analyticFourierBound p q := by
      rw [abs_of_pos (by dsimp [k]; linarith)]
      dsimp [k]; linarith
    have hk_ne : k ≠ 0 := by dsimp [k]; linarith
    refine ⟨analyticFourierIsopticBody O hr hp hpq hodd hk, ?_, ?_⟩
    · rw [hα]
      exact isCircularIsoptic_analyticFourierIsopticBody O hr hp hpq hodd hk
    · exact not_isDisk_analyticFourierIsopticBody O hr hp hpq hodd hk hk_ne

/-- Whenever $\alpha = \frac{p}{q} \pi$ for natural numbers $0 < p < q$ with $q - p$ odd, there are
uncountably many non-disk compact convex bodies having circular isoptic `Metric.sphere O r` of
angle $\alpha$. -/
theorem uncountable_nonDisk_isCircularIsoptic (O : Plane) {r α : ℝ}
    (hr : 0 < r) (p q : ℕ) (hp : 0 < p) (hpq : p < q)
    (hodd : Odd (q - p)) (hα : α = (p : ℝ) / (q : ℝ) * Real.pi) :
    ¬ Set.Countable {S : ConvexBody Plane | IsCircularIsoptic S O r α ∧ ¬ IsDisk S} := by
  intro hcnt
  set b := analyticFourierBound p q
  have hb_pos : 0 < b := analyticFourierBound_pos hp hpq
  set I : Set ℝ := Ioo (-b) b \ {0}
  let f : ℝ → ConvexBody Plane := fun k ↦
    if hk : |k| < b then analyticFourierIsopticBody O hr hp hpq hodd hk
    else ConvexBody.closedBall O r hr.le
  have hinj : InjOn f I := by
    intro k₁ hk₁ k₂ hk₂ heq
    have habs₁ : |k₁| < b := abs_lt.mpr hk₁.1
    have habs₂ : |k₂| < b := abs_lt.mpr hk₂.1
    simp only [f, habs₁, habs₂, ↓reduceDIte] at heq
    exact analyticFourierIsopticBody_injective O hr hp hpq hodd habs₁ habs₂ heq
  have hmap : MapsTo f I {S : ConvexBody Plane | IsCircularIsoptic S O r α ∧ ¬ IsDisk S} := by
    intro k hk
    have habs : |k| < b := abs_lt.mpr hk.1
    have hkne : k ≠ 0 := hk.2
    simp only [f, habs, ↓reduceDIte]
    refine ⟨?_, not_isDisk_analyticFourierIsopticBody O hr hp hpq hodd habs hkne⟩
    rw [hα]
    exact isCircularIsoptic_analyticFourierIsopticBody O hr hp hpq hodd habs
  have himg_cnt : Set.Countable (f '' I) := hcnt.mono hmap.image_subset
  have hI_le_img : Cardinal.mk I ≤ Cardinal.mk (f '' I) :=
    Cardinal.mk_le_of_injective
      (f := fun x : I ↦ (⟨f x.1, x.1, x.2, rfl⟩ : f '' I))
      (fun a b h ↦ Subtype.ext (hinj a.2 b.2 (congr_arg Subtype.val h)))
  have hI_le_aleph0 : Cardinal.mk I ≤ Cardinal.aleph0 :=
    hI_le_img.trans (Cardinal.le_aleph0_iff_set_countable.mpr himg_cnt)
  have hI_cnt : Set.Countable I := Cardinal.le_aleph0_iff_set_countable.mp hI_le_aleph0
  have hIoo_cnt : Set.Countable (Ioo (-b) b) := by
    have hunion : Ioo (-b) b ⊆ I ∪ {0} := by
      intro x hx
      by_cases hx0 : x = 0
      · exact Or.inr hx0
      · exact Or.inl ⟨hx, hx0⟩
    exact (hI_cnt.union (Set.countable_singleton 0)).mono hunion
  have hcard := Cardinal.mk_Ioo_real (by linarith : -b < b)
  have hle_aleph0 : Cardinal.mk (Ioo (-b) b) ≤ Cardinal.aleph0 :=
    Cardinal.le_aleph0_iff_set_countable.mpr hIoo_cnt
  rw [hcard] at hle_aleph0
  exact not_lt_of_ge hle_aleph0 Cardinal.aleph0_lt_continuum

/-- Whenever $\alpha = \frac{p}{q} \pi$ for natural numbers $0 < p < q$ with $q - p$ odd, there are
infinitely many non-disk compact convex bodies having circular isoptic `Metric.sphere O r` of angle
$\alpha$. -/
theorem infinite_nonDisk_isCircularIsoptic_of_odd_sub (O : Plane) {r α : ℝ}
    (hr : 0 < r) (p q : ℕ) (hp : 0 < p) (hpq : p < q)
    (hodd : Odd (q - p)) (hα : α = (p : ℝ) / (q : ℝ) * Real.pi) :
    {S : ConvexBody Plane | IsCircularIsoptic S O r α ∧ ¬ IsDisk S}.Infinite :=
  fun hfin ↦ uncountable_nonDisk_isCircularIsoptic O hr p q hp hpq hodd hα hfin.countable

/-- Complete uncountability equivalence: for any center $O \in \mathrm{Plane}$, radius $r > 0$, and
angle $\alpha \in (0, \pi)$, the set of non-disk compact convex bodies having circular isoptic
`Metric.sphere O r` of angle $\alpha$ is uncountable if and only if $\alpha = \frac{p}{q} \pi$ for
coprime natural numbers $0 < p < q$ with $q - p$ odd. -/
theorem uncountable_nonDisk_isCircularIsoptic_iff (O : Plane) {r α : ℝ}
    (hr : 0 < r) (hα0 : 0 < α) (hαpi : α < Real.pi) :
    ¬ Set.Countable {S : ConvexBody Plane | IsCircularIsoptic S O r α ∧ ¬ IsDisk S} ↔
      ∃ (p q : ℕ), 0 < p ∧ p < q ∧ Nat.Coprime p q ∧ Odd (q - p) ∧
        α = (p : ℝ) / (q : ℝ) * Real.pi := by
  refine ⟨fun hunc ↦ (exists_nonDisk_isCircularIsoptic_iff O hr hα0 hαpi).mp ?_,
    fun ⟨p, q, hp, hpq, _, hodd, hα⟩ ↦
      uncountable_nonDisk_isCircularIsoptic O hr p q hp hpq hodd hα⟩
  by_contra hno
  apply hunc
  have hempty : {S : ConvexBody Plane | IsCircularIsoptic S O r α ∧ ¬ IsDisk S} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun S hS ↦ hno ⟨S, hS⟩
  rw [hempty]
  exact Set.countable_empty

end Papers.arxiv_2504_02907
