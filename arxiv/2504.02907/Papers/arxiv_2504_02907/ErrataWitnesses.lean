module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Thomas, "Circular Isoptics in
   Flatland", arXiv:2504.02907, https://arxiv.org/abs/2504.02907. Original paper copyright (c)
   2025 Alexander Thomas, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2504_02907.Construction
public import Papers.arxiv_2504_02907.OuterBilliards

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Formal Counterexamples Backing `README.md#formalization-notes`

Formal verification of the four source discrepancies documented in
`README.md#formalization-notes` for Alexander Thomas, *Circular isoptics in Flatland*
(`arXiv:2504.02907v1`):

1. **Junction $C^1$ continuity in Proposition 2.5 (`erratum_odd_reflection_not_differentiable`)**:
   imposing only $\theta(0) = \theta(\pi / q) = 0$ and $\theta''(0) = \theta''(\pi / q) = 0$ on
   $[0, \pi / q]$ does not make the odd-reflection extension $\beta$ of class $\mathcal{C}^1$
   (hence not $\mathcal{C}^2$) at the junction $\pi / q$ unless $\theta'(\pi / q) = -\theta'(0)$
   is also imposed (witnessed by $\theta_0(t) = k \sin(4 t)$ for $q = 2$ and arbitrarily small
   $k \neq 0$, in particular in every $\mathcal{C}^2$-neighborhood of $0$).
2. **Circle polar-angle vs. normal-angle parameterization in Proposition 2.5
   (`erratum_polar_angle_functional_eq_fails`)**: parameterizing $\beta$ by the circle point
   polar angle $\phi$ rather than the support-line normal angle $\psi$ violates
   $\beta(\phi) + \beta(\phi') = \alpha$ for $\beta_{\text{polar}}(\phi) = \pi / 4 + k \sin(2\phi)$
   ($\alpha = \pi / 2$, $0 < |k| < \pi / 4$).
3. **Boundary smoothness for global outer constant-angle billiards in Section 3
   (`erratum_polygonal_outer_billiard_no_return`)**: on a non-smooth convex triangle
   $C = \mathrm{conv}\{(0, 0), (-1, 1), (1/10, 1)\}$, the forward supporting tangent ray from
   $P_0 = (-1/100, 0)$ in direction $(1, 0)$ passes the vertex $(0, 0)$ and never meets the
   $\alpha_0$-isoptic $C_{\alpha_0}$ ($\alpha_0 = \text{angleOfSight}\ C\ P_0$) at any $t > 0$,
   showing that $\partial C$ smoothness is required for the outer billiard map to be globally
   defined.
4. **Nonempty interior in Section 1 exterior foliation (`erratum_foliation_empty_interior`)**:
   a degenerate compact convex segment $S = \mathrm{conv}\{(-1, 0), (1, 0)\}$ has empty interior
   and admits exterior points $P = (2, 0) \notin S$ collinear with $S$ whose angle of sight is
   $0 \notin (0, \pi)$, so $S^c = \bigcup_{\alpha \in (0, \pi)} S_\alpha$ requires
   `(interior (S : Set Plane)).Nonempty`.

## Main declarations

- `Papers.arxiv_2504_02907.erratum_odd_reflection_not_differentiable`,
  `Papers.arxiv_2504_02907.erratum_odd_reflection_not_differentiable_small`: junction
  non-smoothness counterexample for Proposition 2.5 at arbitrary $\mathcal{C}^2$-smallness.
- `Papers.arxiv_2504_02907.erratum_polar_angle_functional_eq_fails`: circle polar-angle
  parameterization counterexample for Proposition 2.5.
- `Papers.arxiv_2504_02907.erratum_polygonal_outer_billiard_no_return`: polygonal outer
  billiard non-return counterexample for Section 3.
- `Papers.arxiv_2504_02907.erratum_foliation_empty_interior`: degenerate-segment
  counterexample showing the necessity of `(interior (S : Set Plane)).Nonempty` for Section 1's
  exterior foliation.

## Source correspondence

Source: `Circular-isoptics-final.tex` (`arXiv:2504.02907v1`).

- Section 1 (`\section{Flatland}`, line 209): `erratum_foliation_empty_interior`.
- Section 2 (`\section{Dynamical viewpoint}`, lines 465–475):
  `erratum_odd_reflection_not_differentiable`,
  `erratum_odd_reflection_not_differentiable_small`, `erratum_polar_angle_functional_eq_fails`.
- Section 3 (`\section{A strange billiards}`, lines 504–516):
  `erratum_polygonal_outer_billiard_no_return`.
-/

public section

open Set Real
open scoped Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2504_02907

/-! ### Erratum 1: Junction $C^1$ condition in Proposition 2.5 -/

/-- Odd-reflection extension of a function $\theta_0$ from $[0, \pi / 2]$ to $\mathbb{R}$ by
$\beta(t) = \pi / 4 + \theta_0(t)$ for $t \le \pi / 2$ and
$\beta(t) = \pi / 4 - \theta_0(t - \pi / 2)$ for $t > \pi / 2$. -/
noncomputable def oddReflectionTwoArc (θ₀ : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ Real.pi / 2 then Real.pi / 4 + θ₀ t else Real.pi / 4 - θ₀ (t - Real.pi / 2)

/-- Definitional unfolding of `oddReflectionTwoArc`. -/
theorem oddReflectionTwoArc_def (θ₀ : ℝ → ℝ) (t : ℝ) :
    oddReflectionTwoArc θ₀ t =
      if t ≤ Real.pi / 2 then Real.pi / 4 + θ₀ t else Real.pi / 4 - θ₀ (t - Real.pi / 2) := (rfl)

/-- For $q = 2$ ($\alpha = \pi / 2$) and any $k \ne 0$, the smooth function
$\theta_0(t) = k \sin(4 t)$ satisfies $\theta_0(0) = \theta_0(\pi / 2) = 0$ and
$\theta_0''(0) = \theta_0''(\pi / 2) = 0$ with uniform $\mathcal{C}^2$ bounds
$\lvert \theta_0 \rvert \le \lvert k \rvert$, $\lvert \theta_0' \rvert \le 4 \lvert k \rvert$, and
$\lvert \theta_0'' \rvert \le 16 \lvert k \rvert$, yet its odd-reflection extension
`oddReflectionTwoArc θ₀` is not differentiable (hence neither $\mathcal{C}^1$ nor $\mathcal{C}^2$)
at the junction $t = \pi / 2$. -/
theorem erratum_odd_reflection_not_differentiable {k : ℝ} (hk0 : k ≠ 0) :
    ContDiff ℝ 2 (fun t ↦ k * Real.sin (4 * t)) ∧
    (fun t ↦ k * Real.sin (4 * t)) 0 = 0 ∧
    (fun t ↦ k * Real.sin (4 * t)) (Real.pi / 2) = 0 ∧
    deriv (deriv (fun t ↦ k * Real.sin (4 * t))) 0 = 0 ∧
    deriv (deriv (fun t ↦ k * Real.sin (4 * t))) (Real.pi / 2) = 0 ∧
    (∀ t : ℝ, |(fun t ↦ k * Real.sin (4 * t)) t| ≤ |k| ∧
      |deriv (fun t ↦ k * Real.sin (4 * t)) t| ≤ 4 * |k| ∧
      |deriv (deriv (fun t ↦ k * Real.sin (4 * t))) t| ≤ 16 * |k|) ∧
    ¬ DifferentiableAt ℝ (oddReflectionTwoArc (fun t ↦ k * Real.sin (4 * t))) (Real.pi / 2) := by
  set θ₀ : ℝ → ℝ := fun t ↦ k * Real.sin (4 * t)
  have hc2 : ContDiff ℝ 2 θ₀ :=
    ContDiff.mul contDiff_const (Real.contDiff_sin.comp (ContDiff.mul contDiff_const contDiff_id))
  have hd1 : ∀ t : ℝ, deriv θ₀ t = 4 * k * Real.cos (4 * t) := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ 4 * s) (4 * 1) t := (hasDerivAt_id t).const_mul 4
    have h1 : HasDerivAt θ₀ (k * (Real.cos (4 * t) * (4 * 1))) t :=
      ((Real.hasDerivAt_sin (4 * t)).comp t hlin).const_mul k
    rw [h1.deriv]; ring
  have hd2 : ∀ t : ℝ, deriv (deriv θ₀) t = -16 * k * Real.sin (4 * t) := fun t ↦ by
    have heq : deriv θ₀ = fun s ↦ 4 * k * Real.cos (4 * s) := funext hd1
    rw [heq]
    have hlin : HasDerivAt (fun s : ℝ ↦ 4 * s) (4 * 1) t := (hasDerivAt_id t).const_mul 4
    have h1 : HasDerivAt (fun s ↦ 4 * k * Real.cos (4 * s))
        (4 * k * (-Real.sin (4 * t) * (4 * 1))) t :=
      ((Real.hasDerivAt_cos (4 * t)).comp t hlin).const_mul (4 * k)
    rw [h1.deriv]; ring
  refine ⟨hc2, by simp [θ₀], ?_, ?_, ?_, fun t ↦ ?_, ?_⟩
  · dsimp [θ₀]
    rw [show 4 * (Real.pi / 2) = 2 * Real.pi by ring, Real.sin_two_pi, mul_zero]
  · rw [hd2 0]; simp
  · rw [hd2 (Real.pi / 2)]
    rw [show 4 * (Real.pi / 2) = 2 * Real.pi by ring, Real.sin_two_pi, mul_zero]
  · refine ⟨?_, ?_, ?_⟩
    · dsimp [θ₀]
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg k) (Real.abs_sin_le_one _)
    · rw [hd1 t, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    · rw [hd2 t, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  · intro hdiff
    have hd_eq : HasDerivAt (oddReflectionTwoArc θ₀) (deriv (oddReflectionTwoArc θ₀) (Real.pi / 2))
        (Real.pi / 2) := hdiff.hasDerivAt
    have hleft : HasDerivWithinAt (oddReflectionTwoArc θ₀) (4 * k) (Iic (Real.pi / 2))
        (Real.pi / 2) := by
      have hcongr : EqOn (fun t ↦ Real.pi / 4 + θ₀ t) (oddReflectionTwoArc θ₀)
          (Iic (Real.pi / 2)) := by
        intro t ht
        have hle : t ≤ Real.pi / 2 := ht
        dsimp [oddReflectionTwoArc]
        split_ifs <;> rfl
      have hbase : HasDerivAt (fun t ↦ Real.pi / 4 + θ₀ t)
          (0 + k * (Real.cos (4 * (Real.pi / 2)) * (4 * 1))) (Real.pi / 2) := by
        have hlin : HasDerivAt (fun s : ℝ ↦ 4 * s) (4 * 1) (Real.pi / 2) :=
          (hasDerivAt_id _).const_mul 4
        have h1 : HasDerivAt θ₀ (k * (Real.cos (4 * (Real.pi / 2)) * (4 * 1))) (Real.pi / 2) :=
          ((Real.hasDerivAt_sin _).comp _ hlin).const_mul k
        exact (hasDerivAt_const _ (Real.pi / 4)).add h1
      have hval : 0 + k * (Real.cos (4 * (Real.pi / 2)) * (4 * 1)) = 4 * k := by
        rw [show 4 * (Real.pi / 2) = 2 * Real.pi by ring, Real.cos_two_pi]; ring
      rw [hval] at hbase
      exact hbase.hasDerivWithinAt.congr (fun x hx ↦ (hcongr hx).symm) (hcongr le_rfl).symm
    have hright : HasDerivWithinAt (oddReflectionTwoArc θ₀) (-(4 * k)) (Ioi (Real.pi / 2))
        (Real.pi / 2) := by
      have hcongr : EqOn (fun t ↦ Real.pi / 4 - θ₀ (t - Real.pi / 2)) (oddReflectionTwoArc θ₀)
          (Ioi (Real.pi / 2)) := by
        intro t ht
        have hgt : Real.pi / 2 < t := ht
        dsimp [oddReflectionTwoArc]
        split_ifs
        · linarith
        · rfl
      have hbase : HasDerivAt (fun t ↦ Real.pi / 4 - θ₀ (t - Real.pi / 2))
          (0 - k * (Real.cos (4 * (Real.pi / 2 - Real.pi / 2)) * (4 * (1 - 0))))
          (Real.pi / 2) := by
        have hsub : HasDerivAt (fun s : ℝ ↦ s - Real.pi / 2) (1 - 0) (Real.pi / 2) :=
          (hasDerivAt_id _).sub (hasDerivAt_const _ (Real.pi / 2))
        have hlin : HasDerivAt (fun s : ℝ ↦ 4 * (s - Real.pi / 2))
            (4 * (1 - 0)) (Real.pi / 2) := hsub.const_mul 4
        have h1 : HasDerivAt (fun s ↦ θ₀ (s - Real.pi / 2))
            (k * (Real.cos (4 * (Real.pi / 2 - Real.pi / 2)) * (4 * (1 - 0)))) (Real.pi / 2) :=
          ((Real.hasDerivAt_sin _).comp _ hlin).const_mul k
        exact (hasDerivAt_const _ (Real.pi / 4)).sub h1
      have hval : 0 - k * (Real.cos (4 * (Real.pi / 2 - Real.pi / 2)) * (4 * (1 - 0))) =
          -(4 * k) := by
        simp; ring
      rw [hval] at hbase
      have h0 : oddReflectionTwoArc θ₀ (Real.pi / 2) =
          Real.pi / 4 - θ₀ (Real.pi / 2 - Real.pi / 2) := by
        dsimp [oddReflectionTwoArc, θ₀]
        split_ifs
        · rw [show 4 * (Real.pi / 2) = 2 * Real.pi by ring, Real.sin_two_pi]
          simp
        · rfl
      exact hbase.hasDerivWithinAt.congr (fun x hx ↦ (hcongr hx).symm) h0
    have hd_l : deriv (oddReflectionTwoArc θ₀) (Real.pi / 2) = 4 * k :=
      (hd_eq.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic (Real.pi / 2))).symm.trans
        (hleft.derivWithin (uniqueDiffWithinAt_Iic (Real.pi / 2)))
    have hd_r : deriv (oddReflectionTwoArc θ₀) (Real.pi / 2) = -(4 * k) :=
      (hd_eq.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi (Real.pi / 2))).symm.trans
        (hright.derivWithin (uniqueDiffWithinAt_Ioi (Real.pi / 2)))
    exact hk0 (by linarith)

/-- For every tolerance `ε > 0`, there exists a $C^2$ function `θ₀ : ℝ → ℝ` satisfying
`θ₀(0) = θ₀(π/2) = 0`, `θ₀''(0) = θ₀''(π/2) = 0`, uniform $\mathcal{C}^2$-smallness `< ε` with
`oddReflectionTwoArc θ₀ t ∈ Ioo 0 (π / 2)` for all `t`, whose odd-reflection extension
`oddReflectionTwoArc θ₀` fails to be differentiable at `π / 2`. -/
theorem erratum_odd_reflection_not_differentiable_small {ε : ℝ} (hε : 0 < ε) :
    ∃ θ₀ : ℝ → ℝ,
      ContDiff ℝ 2 θ₀ ∧
      θ₀ 0 = 0 ∧ θ₀ (Real.pi / 2) = 0 ∧
      deriv (deriv θ₀) 0 = 0 ∧ deriv (deriv θ₀) (Real.pi / 2) = 0 ∧
      (∀ t : ℝ, |θ₀ t| < ε ∧ |deriv θ₀ t| < ε ∧ |deriv (deriv θ₀) t| < ε) ∧
      (∀ t : ℝ, oddReflectionTwoArc θ₀ t ∈ Ioo 0 (Real.pi / 2)) ∧
      ¬ DifferentiableAt ℝ (oddReflectionTwoArc θ₀) (Real.pi / 2) := by
  set k : ℝ := min (ε / 32) (Real.pi / 8)
  have hk_pos : 0 < k := lt_min (by positivity) (by positivity)
  have hmain := erratum_odd_reflection_not_differentiable hk_pos.ne'
  refine ⟨fun t ↦ k * Real.sin (4 * t), hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2.1,
    hmain.2.2.2.2.1, fun t ↦ ?_, fun t ↦ ?_, hmain.2.2.2.2.2.2⟩
  · have hbt := hmain.2.2.2.2.2.1 t
    have hk_le : k ≤ ε / 32 := min_le_left _ _
    exact ⟨by linarith [abs_of_pos hk_pos], by linarith [abs_of_pos hk_pos],
      by linarith [abs_of_pos hk_pos]⟩
  · have hk_le : k ≤ Real.pi / 8 := min_le_right _ _
    have h0 := (hmain.2.2.2.2.2.1 t).1
    have h1 := (hmain.2.2.2.2.2.1 (t - Real.pi / 2)).1
    have hbd : |k * Real.sin (4 * t)| ≤ Real.pi / 8 := by
      exact h0.trans (by rwa [abs_of_pos hk_pos])
    have hbd' : |k * Real.sin (4 * (t - Real.pi / 2))| ≤ Real.pi / 8 := by
      exact h1.trans (by rwa [abs_of_pos hk_pos])
    have hbd_lt := abs_le.mp hbd
    have hbd'_lt := abs_le.mp hbd'
    dsimp [oddReflectionTwoArc]
    split_ifs
    · exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    · exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-! ### Erratum 2: Polar-angle parameterization failure in Proposition 2.5 -/

/-- Polar-angle chord profile $\beta_{\text{polar}}(\phi) = \pi / 4 + k \sin(2 \phi)$. -/
noncomputable def polarChordProfile (k φ : ℝ) : ℝ :=
  Real.pi / 4 + k * Real.sin (2 * φ)

/-- Definitional unfolding of `polarChordProfile`. -/
theorem polarChordProfile_def (k φ : ℝ) :
    polarChordProfile k φ = Real.pi / 4 + k * Real.sin (2 * φ) := (rfl)

/-- For $\alpha = \pi / 2$ ($p = 1, q = 2$) and $0 < |k| < \pi / 4$, parameterizing $\beta$ by the
circle point polar angle $\phi$ via $\beta_{\text{polar}}(\phi) = \pi / 4 + k \sin(2 \phi)$ fails
the chord-angle sum relation
$\beta_{\text{polar}}(\phi) + \beta_{\text{polar}}(\phi + \pi - 2\beta_{\text{polar}}(\phi)) =
\pi / 2$ at $\phi = \pi / 4$. -/
theorem erratum_polar_angle_functional_eq_fails {k : ℝ} (hk0 : k ≠ 0) (hk_lt : |k| < Real.pi / 4) :
    polarChordProfile k (Real.pi / 4) +
      polarChordProfile k (Real.pi / 4 + Real.pi - 2 * polarChordProfile k (Real.pi / 4)) ≠
      Real.pi / 2 := by
  intro hsum
  have hβ₀ : polarChordProfile k (Real.pi / 4) = Real.pi / 4 + k := by
    dsimp [polarChordProfile]
    rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one]
  have hφ₁ : Real.pi / 4 + Real.pi - 2 * polarChordProfile k (Real.pi / 4) =
      3 * Real.pi / 4 - 2 * k := by
    rw [hβ₀]; ring
  have hβ₁ : polarChordProfile k (Real.pi / 4 + Real.pi - 2 * polarChordProfile k (Real.pi / 4)) =
      Real.pi / 4 - k * Real.cos (4 * k) := by
    rw [hφ₁]
    dsimp [polarChordProfile]
    rw [show 2 * (3 * Real.pi / 4 - 2 * k) = (Real.pi / 2 - 4 * k) + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_two_sub]
    ring
  have hsum' : (Real.pi / 4 + k) + (Real.pi / 4 - k * Real.cos (4 * k)) = Real.pi / 2 := by
    rw [← hβ₀, ← hβ₁]
    exact hsum
  have hcos : Real.cos (4 * k) = 1 := by
    have hmul : k * (1 - Real.cos (4 * k)) = 0 := by rw [mul_sub, mul_one]; linarith
    rcases mul_eq_zero.mp hmul with rfl | h1
    · exact absurd rfl hk0
    · linarith
  have hsin : Real.sin (4 * k) = 0 := by
    have hsc := Real.sin_sq_add_cos_sq (4 * k)
    rw [hcos] at hsc
    exact sq_eq_zero_iff.mp (by linarith)
  have habs4 : |4 * k| < Real.pi := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  rw [Real.sin_eq_zero_iff] at hsin
  rcases hsin with ⟨m, hm⟩
  have hm0 : m = 0 := by
    by_contra hm_ne
    have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm_ne
    rw [← hm, abs_mul, abs_of_pos Real.pi_pos] at habs4
    nlinarith [Real.pi_pos]
  rw [hm0, Int.cast_zero, zero_mul] at hm
  exact hk0 (by linarith)

/-! ### Erratum 3: Polygonal outer constant-angle billiard non-return in Section 3 -/

/-- Helper constructor for points in `Plane`. -/
noncomputable def mkPlane (x y : ℝ) : Plane :=
  !₂[x, y]

/-- Definitional unfolding of `mkPlane`. -/
theorem mkPlane_def (x y : ℝ) : mkPlane x y = !₂[x, y] := (rfl)

/-- First coordinate of `mkPlane x y`. -/
theorem mkPlane_zero (x y : ℝ) : (mkPlane x y).ofLp 0 = x := by simp [mkPlane]

/-- Second coordinate of `mkPlane x y`. -/
theorem mkPlane_one (x y : ℝ) : (mkPlane x y).ofLp 1 = y := by simp [mkPlane]

/-- The compact convex triangle $C = \mathrm{conv}\{(0, 0), (-1, 1), (1/10, 1)\}$. -/
noncomputable def counterexampleTriangle : ConvexBody Plane where
  carrier := convexHull ℝ ({mkPlane 0 0, mkPlane (-1) 1, mkPlane (1 / 10) 1} : Set Plane)
  convex' := convex_convexHull ℝ _
  isCompact' :=
    (Set.toFinite
      ({mkPlane 0 0, mkPlane (-1) 1, mkPlane (1 / 10) 1} : Set Plane)).isCompact_convexHull
      (𝕜 := ℝ)
  nonempty' :=
    ⟨mkPlane 0 0,
      subset_convexHull ℝ ({mkPlane 0 0, mkPlane (-1) 1, mkPlane (1 / 10) 1} : Set Plane)
        (mem_insert _ _)⟩

/-- Underlying set of `counterexampleTriangle`. -/
theorem coe_counterexampleTriangle :
    (counterexampleTriangle : Set Plane) =
      convexHull ℝ ({mkPlane 0 0, mkPlane (-1) 1, mkPlane (1 / 10) 1} : Set Plane) := (rfl)

/-- Coordinate bounds satisfied by every point of `counterexampleTriangle`. -/
theorem mem_counterexampleTriangle_bounds {X : Plane}
    (hX : X ∈ (counterexampleTriangle : Set Plane)) :
    0 ≤ X 1 ∧ X 1 ≤ 1 ∧ -X 1 ≤ X 0 ∧ 10 * X 0 ≤ X 1 := by
  have hsub : (counterexampleTriangle : Set Plane) ⊆
      {Z : Plane | 0 ≤ Z 1 ∧ Z 1 ≤ 1 ∧ -Z 1 ≤ Z 0 ∧ 10 * Z 0 ≤ Z 1} := by
    refine convexHull_min ?_ ?_
    · intro Z hZ
      simp only [mem_insert_iff, mem_singleton_iff] at hZ
      rcases hZ with rfl | rfl | rfl <;>
        simp [mkPlane] <;> norm_num
    · intro Z₁ hZ₁ Z₂ hZ₂ a b ha hb hab
      simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hZ₁ hZ₂ ⊢
      refine ⟨by nlinarith, ?_, by nlinarith, by nlinarith⟩
      calc a * Z₁ 1 + b * Z₂ 1 ≤ a * 1 + b * 1 := by nlinarith
        _ = 1 := by linarith
  exact hsub hX

/-- The triangle `counterexampleTriangle` has nonempty interior. -/
theorem interior_counterexampleTriangle_nonempty :
    (interior (counterexampleTriangle : Set Plane)).Nonempty := by
  set c : Plane := mkPlane (-(1 / 4)) (3 / 4)
  refine ⟨c, mem_interior.mpr ⟨Metric.ball c (1 / 100), ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (by norm_num)⟩⟩
  intro Z hZ
  have hdist : ‖Z - c‖ < 1 / 100 := by simpa [Metric.mem_ball, dist_eq_norm] using hZ
  have hsq : (Z 0 - c 0) ^ 2 + (Z 1 - c 1) ^ 2 < (1 / 100 : ℝ) ^ 2 := by
    have h := sq_lt_sq' (by linarith [norm_nonneg (Z - c)]) hdist
    rwa [norm_sq_plane_eq] at h
  have hz0_sq : (Z 0 - c 0) ^ 2 < (1 / 100 : ℝ) ^ 2 := by nlinarith [sq_nonneg (Z 1 - c 1)]
  have hz1_sq : (Z 1 - c 1) ^ 2 < (1 / 100 : ℝ) ^ 2 := by nlinarith [sq_nonneg (Z 0 - c 0)]
  have hc0 : c 0 = -(1 / 4) := mkPlane_zero _ _
  have hc1 : c 1 = 3 / 4 := mkPlane_one _ _
  have hz0_lo : -(1 / 100 : ℝ) < Z 0 - c 0 := by
    by_contra hle; push Not at hle; nlinarith
  have hz0_hi : Z 0 - c 0 < 1 / 100 := by
    by_contra hle; push Not at hle; nlinarith
  have hz1_lo : -(1 / 100 : ℝ) < Z 1 - c 1 := by
    by_contra hle; push Not at hle; nlinarith
  have hz1_hi : Z 1 - c 1 < 1 / 100 := by
    by_contra hle; push Not at hle; nlinarith
  set a : ℝ := 1 - Z 1
  set b : ℝ := (Z 1 - 10 * Z 0) / 11
  set d : ℝ := 10 * (Z 0 + Z 1) / 11
  have ha : 0 ≤ a := by linarith
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hd : 0 ≤ d := by dsimp [d]; linarith
  have hsum : a + b + d = 1 := by dsimp [a, b, d]; ring
  have hcomb : a • mkPlane 0 0 + b • mkPlane (-1) 1 + d • mkPlane (1 / 10) 1 = Z := by
    apply plane_eq_of_coords
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPlane_zero]
      dsimp [a, b, d]; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPlane_one]
      dsimp [a, b, d]; ring
  rw [← hcomb, coe_counterexampleTriangle]
  have h0 : mkPlane 0 0 ∈
      convexHull ℝ ({mkPlane 0 0, mkPlane (-1) 1, mkPlane (1 / 10) 1} : Set Plane) :=
    subset_convexHull ℝ _ (by simp)
  have h1 : mkPlane (-1) 1 ∈
      convexHull ℝ ({mkPlane 0 0, mkPlane (-1) 1, mkPlane (1 / 10) 1} : Set Plane) :=
    subset_convexHull ℝ _ (by simp)
  have h2 : mkPlane (1 / 10) 1 ∈
      convexHull ℝ ({mkPlane 0 0, mkPlane (-1) 1, mkPlane (1 / 10) 1} : Set Plane) :=
    subset_convexHull ℝ _ (by simp)
  have hconv := convex_convexHull ℝ
    ({mkPlane 0 0, mkPlane (-1) 1, mkPlane (1 / 10) 1} : Set Plane)
  have h01 : (a + b) = 0 ∨ 0 < a + b := by
    rcases eq_or_lt_of_le (add_nonneg ha hb) with h | h
    · exact Or.inl h.symm
    · exact Or.inr h
  rcases h01 with hab0 | hab_pos
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    have hd1 : d = 1 := by linarith
    simpa [ha0, hb0, hd1] using h2
  · have hab_le : a + b ≤ 1 := by linarith
    have hpt01 : (a / (a + b)) • mkPlane 0 0 + (b / (a + b)) • mkPlane (-1) 1 ∈
        convexHull ℝ ({mkPlane 0 0, mkPlane (-1) 1, mkPlane (1 / 10) 1} : Set Plane) :=
      hconv h0 h1 (div_nonneg ha hab_pos.le) (div_nonneg hb hab_pos.le) (by
        rw [← add_div, div_self hab_pos.ne'])
    have hpt := hconv hpt01 h2 hab_pos.le hd (by linarith)
    convert hpt using 1
    simp only [smul_add, smul_smul]
    have ha' : (a + b) * (a / (a + b)) = a := mul_div_cancel₀ a hab_pos.ne'
    have hb' : (a + b) * (b / (a + b)) = b := mul_div_cancel₀ b hab_pos.ne'
    rw [ha', hb']

private lemma isSupportTangentRay_counterexampleTriangle {x₀ : ℝ} (hx₀ : x₀ < 0)
    (hnot_mem : mkPlane x₀ 0 ∉ (counterexampleTriangle : Set Plane)) :
    IsSupportTangentRay counterexampleTriangle (mkPlane x₀ 0) (mkPlane 1 0) := by
  have hQ₀ : mkPlane 0 0 ∈ (counterexampleTriangle : Set Plane) :=
    subset_convexHull ℝ _ (by simp)
  have hv_norm : ‖mkPlane 1 0‖ = 1 := by
    have hsq : ‖mkPlane 1 0‖ ^ 2 = 1 := by
      rw [norm_sq_plane_eq]; simp [mkPlane_zero, mkPlane_one]
    nlinarith [norm_nonneg (mkPlane 1 0)]
  have hv_tan : mkPlane 1 0 = ConvexBody.planarTangentVec (-(Real.pi / 2)) := by
    apply plane_eq_of_coords <;>
      simp [mkPlane_zero, mkPlane_one, ConvexBody.planarTangentVec_zero_coord,
        ConvexBody.planarTangentVec_one_coord]
  have hsupp_tri : counterexampleTriangle.innerSupportFun
      (ConvexBody.planarUnitVec (-(Real.pi / 2))) = 0 := by
    refine le_antisymm (counterexampleTriangle.innerSupportFun_le_iff.mpr fun Z hZ ↦ ?_) ?_
    · have hZ1 := (mem_counterexampleTriangle_bounds hZ).1
      rw [inner_plane_eq, ConvexBody.planarUnitVec_zero_coord, ConvexBody.planarUnitVec_one_coord,
        Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two]
      linarith
    · have h0 : inner ℝ (mkPlane 0 0) (ConvexBody.planarUnitVec (-(Real.pi / 2))) = 0 := by
        rw [inner_plane_eq]; simp [mkPlane_zero, mkPlane_one]
      exact h0 ▸ counterexampleTriangle.inner_le_innerSupportFun _ hQ₀
  have hP_supp : inner ℝ (mkPlane x₀ 0) (ConvexBody.planarUnitVec (-(Real.pi / 2))) =
      counterexampleTriangle.innerSupportFun (ConvexBody.planarUnitVec (-(Real.pi / 2))) := by
    rw [hsupp_tri, inner_plane_eq, ConvexBody.planarUnitVec_zero_coord,
      ConvexBody.planarUnitVec_one_coord, Real.cos_neg, Real.cos_pi_div_two]
    simp [mkPlane_zero, mkPlane_one]
  have hQ₀_ray : mkPlane 0 0 = mkPlane x₀ 0 + (-x₀) • mkPlane 1 0 := by
    apply plane_eq_of_coords
    · simp [mkPlane_zero]
    · simp [mkPlane_one]
  rw [isSupportTangentRay_def]
  exact ⟨hnot_mem, hv_norm, -(Real.pi / 2), hv_tan, hP_supp,
    mkPlane 0 0, hQ₀, -x₀, neg_pos.mpr hx₀, hQ₀_ray⟩

private lemma angleOfSight_counterexampleTriangle_gt :
    2 * Real.pi / 3 < angleOfSight counterexampleTriangle (mkPlane (-(1 / 100)) 0) := by
  set P₀ := mkPlane (-(1 / 100)) 0
  have hQ₀ : mkPlane 0 0 ∈ (counterexampleTriangle : Set Plane) :=
    subset_convexHull ℝ _ (by simp)
  have hQ₁ : mkPlane (-1) 1 ∈ (counterexampleTriangle : Set Plane) :=
    subset_convexHull ℝ _ (by simp)
  have hle : InnerProductGeometry.angle (mkPlane 0 0 - P₀) (mkPlane (-1) 1 - P₀) ≤
      angleOfSight counterexampleTriangle P₀ :=
    angle_sub_le_angleOfSight hQ₀ hQ₁
  have hcos_lt : Real.cos (InnerProductGeometry.angle (mkPlane 0 0 - P₀) (mkPlane (-1) 1 - P₀)) <
      -(1 / 2 : ℝ) := by
    rw [InnerProductGeometry.cos_angle]
    have hdot : inner ℝ (mkPlane 0 0 - P₀) (mkPlane (-1) 1 - P₀) = -(99 / 10000 : ℝ) := by
      rw [inner_plane_eq]
      simp only [P₀, PiLp.sub_apply, mkPlane_zero, mkPlane_one]
      norm_num
    have hn₀ : ‖mkPlane 0 0 - P₀‖ = 1 / 100 := by
      have hsq : ‖mkPlane 0 0 - P₀‖ ^ 2 = (1 / 100 : ℝ) ^ 2 := by
        rw [norm_sq_plane_eq]
        simp only [P₀, PiLp.sub_apply, mkPlane_zero, mkPlane_one]
        norm_num
      nlinarith [norm_nonneg (mkPlane 0 0 - P₀)]
    have hn₁_lt : ‖mkPlane (-1) 1 - P₀‖ < 3 / 2 := by
      have hsq : ‖mkPlane (-1) 1 - P₀‖ ^ 2 < (3 / 2 : ℝ) ^ 2 := by
        rw [norm_sq_plane_eq]
        simp only [P₀, PiLp.sub_apply, mkPlane_zero, mkPlane_one]
        norm_num
      nlinarith [norm_nonneg (mkPlane (-1) 1 - P₀)]
    have hn₁_pos : 0 < ‖mkPlane (-1) 1 - P₀‖ := by
      rw [norm_pos_iff]
      intro h0
      have h := congr_arg (fun p : Plane ↦ p 1) h0
      simp only [P₀, PiLp.sub_apply, PiLp.zero_apply, mkPlane_one] at h
      norm_num at h
    rw [hdot, hn₀, div_lt_iff₀ (by positivity)]
    nlinarith
  have hgt : 2 * Real.pi / 3 <
      InnerProductGeometry.angle (mkPlane 0 0 - P₀) (mkPlane (-1) 1 - P₀) := by
    by_contra hle'; push Not at hle'
    have hcos_mono := Real.cos_le_cos_of_nonneg_of_le_pi
      (InnerProductGeometry.angle_nonneg _ _) (by linarith [Real.pi_pos]) hle'
    have hcos_val : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
    linarith
  linarith

private lemma angleOfSight_counterexampleTriangle_le_of_gt {t : ℝ} (ht : 1 / 100 < t)
    (hPt_not_mem :
      mkPlane (-(1 / 100)) 0 + t • mkPlane 1 0 ∉ (counterexampleTriangle : Set Plane)) :
    angleOfSight counterexampleTriangle (mkPlane (-(1 / 100)) 0 + t • mkPlane 1 0) ≤
      3 * Real.pi / 5 := by
  set P₀ := mkPlane (-(1 / 100)) 0
  set v := mkPlane 1 0
  set P' : Plane := P₀ + t • v
  have hP'0 : P' 0 = t - 1 / 100 := by
    simp only [P', P₀, v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPlane_zero]; ring
  have hP'1 : P' 1 = 0 := by
    simp only [P', P₀, v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPlane_one]; ring
  have hx'_pos : 0 < P' 0 := by linarith
  have hmem_tri : ∀ X ∈ (counterexampleTriangle : Set Plane),
      0 ≤ X 1 ∧ X 1 ≤ 1 ∧ -X 1 ≤ X 0 ∧ 10 * X 0 ≤ X 1 :=
    fun _ hX ↦ mem_counterexampleTriangle_bounds hX
  have hub : angleOfSight counterexampleTriangle P' ≤ 3 * Real.pi / 5 := by
    rw [angleOfSight_le_iff]
    intro A hAC B hBC
    obtain ⟨hA1_nn, hA1_le, _, hA0_le⟩ := hmem_tri A hAC
    obtain ⟨hB1_nn, hB1_le, _, hB0_le⟩ := hmem_tri B hBC
    set u : Plane := mkPlane (-1) 0
    have hu_norm : ‖u‖ = 1 := by
      have hsq : ‖u‖ ^ 2 = 1 := by
        rw [norm_sq_plane_eq]; simp only [u, mkPlane_zero, mkPlane_one]; norm_num
      nlinarith [norm_nonneg u]
    have hang_u : ∀ Z ∈ (counterexampleTriangle : Set Plane),
        InnerProductGeometry.angle u (Z - P') ≤ 3 * Real.pi / 5 := by
      intro Z hZC
      obtain ⟨hZ1_nn, hZ1_le, _, hZ0_le⟩ := hmem_tri Z hZC
      have hZP'_ne : Z - P' ≠ 0 := sub_ne_zero.mpr fun h ↦ hPt_not_mem (h ▸ hZC)
      have hZP'_pos : 0 < ‖Z - P'‖ := norm_pos_iff.mpr hZP'_ne
      set dx := Z 0 - P' 0
      set dy := Z 1 - P' 1
      have hdy_nn : 0 ≤ dy := by dsimp [dy]; linarith
      have hdx_lt : dx < dy / 10 := by dsimp [dx, dy]; linarith
      have hcos_ge : -(1 / 5 : ℝ) ≤ Real.cos (InnerProductGeometry.angle u (Z - P')) := by
        rw [InnerProductGeometry.cos_angle, hu_norm, one_mul]
        have hdot : inner ℝ u (Z - P') = -dx := by
          rw [inner_plane_eq]
          simp only [u, mkPlane_zero, mkPlane_one]
          dsimp [dx]; ring
        have hn_sq : ‖Z - P'‖ ^ 2 = dx ^ 2 + dy ^ 2 := by
          rw [norm_sq_plane_eq]; rfl
        rw [hdot, le_div_iff₀ hZP'_pos]
        by_cases hdx_nn : dx ≤ 0
        · have : 0 ≤ -dx := by linarith
          linarith [mul_nonneg (show (0 : ℝ) ≤ 1 / 5 by norm_num) hZP'_pos.le]
        · push Not at hdx_nn
          have hdy_pos : 0 < dy := by linarith
          have hsq_le : (5 * dx) ^ 2 ≤ ‖Z - P'‖ ^ 2 := by
            rw [hn_sq]; nlinarith
          have h5dx_le : 5 * dx ≤ ‖Z - P'‖ := by nlinarith
          linarith
      by_contra hgt; push Not at hgt
      have hcos_lt :
          Real.cos (InnerProductGeometry.angle u (Z - P')) < Real.cos (3 * Real.pi / 5) :=
        Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity)
          (InnerProductGeometry.angle_le_pi _ _) hgt
      have hcos_val : Real.cos (3 * Real.pi / 5) < -(1 / 5 : ℝ) := by
        rw [show 3 * Real.pi / 5 = Real.pi / 10 + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
        have hsin10 : (1 / 5 : ℝ) < Real.sin (Real.pi / 10) := by
          have hlb := Real.sin_gt_sub_cube (show (0 : ℝ) < Real.pi / 10 by positivity)
          have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
          have hpi4 : Real.pi < (4 : ℝ) := Real.pi_lt_four
          have hcube : (Real.pi / 10) ^ 3 < (4 / 10 : ℝ) ^ 3 := by gcongr
          linarith
        linarith
      linarith
    have hsame_side : InnerProductGeometry.angle (A - P') (B - P') ≤
        max (InnerProductGeometry.angle u (A - P')) (InnerProductGeometry.angle u (B - P')) := by
      have hA_ne : A - P' ≠ 0 := sub_ne_zero.mpr fun h ↦ hPt_not_mem (h ▸ hAC)
      have hB_ne : B - P' ≠ 0 := sub_ne_zero.mpr fun h ↦ hPt_not_mem (h ▸ hBC)
      have hA_pos : 0 < ‖A - P'‖ := norm_pos_iff.mpr hA_ne
      have hB_pos : 0 < ‖B - P'‖ := norm_pos_iff.mpr hB_ne
      obtain ⟨θA, hθA_mem, hθA_eq⟩ := exists_polar_coords_in_Icc (A - P') 0
      obtain ⟨θB, hθB_mem, hθB_eq⟩ := exists_polar_coords_in_Icc (B - P') 0
      rw [zero_add] at hθA_mem hθB_mem
      have hθA_lt : θA < 2 * Real.pi := by
        refine lt_of_le_of_ne hθA_mem.2 fun h2pi ↦ ?_
        have h0 := congr_arg (fun p : Plane ↦ p 0) hθA_eq
        have h1 := congr_arg (fun p : Plane ↦ p 1) hθA_eq
        simp only [h2pi, PiLp.smul_apply, smul_eq_mul, ConvexBody.planarUnitVec_zero_coord,
          ConvexBody.planarUnitVec_one_coord, Real.cos_two_pi, Real.sin_two_pi,
          mul_one, mul_zero, PiLp.sub_apply, hP'1, sub_zero] at h0 h1
        linarith
      have hθB_lt : θB < 2 * Real.pi := by
        refine lt_of_le_of_ne hθB_mem.2 fun h2pi ↦ ?_
        have h0 := congr_arg (fun p : Plane ↦ p 0) hθB_eq
        have h1 := congr_arg (fun p : Plane ↦ p 1) hθB_eq
        simp only [h2pi, PiLp.smul_apply, smul_eq_mul, ConvexBody.planarUnitVec_zero_coord,
          ConvexBody.planarUnitVec_one_coord, Real.cos_two_pi, Real.sin_two_pi,
          mul_one, mul_zero, PiLp.sub_apply, hP'1, sub_zero] at h0 h1
        linarith
      have hθA_le_pi : θA ≤ Real.pi := by
        by_contra hgt; push Not at hgt
        have h1 := congr_arg (fun p : Plane ↦ p 1) hθA_eq
        simp only [PiLp.smul_apply, smul_eq_mul, ConvexBody.planarUnitVec_one_coord,
          PiLp.sub_apply, hP'1, sub_zero] at h1
        have hsin_pos : 0 < Real.sin (θA - Real.pi) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        have hsin_neg : Real.sin θA < 0 := by
          rw [show θA = (θA - Real.pi) + Real.pi by ring, Real.sin_add_pi]
          linarith
        have : A 1 < 0 := by rw [h1]; exact mul_neg_of_pos_of_neg hA_pos hsin_neg
        linarith
      have hθB_le_pi : θB ≤ Real.pi := by
        by_contra hgt; push Not at hgt
        have h1 := congr_arg (fun p : Plane ↦ p 1) hθB_eq
        simp only [PiLp.smul_apply, smul_eq_mul, ConvexBody.planarUnitVec_one_coord,
          PiLp.sub_apply, hP'1, sub_zero] at h1
        have hsin_pos : 0 < Real.sin (θB - Real.pi) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        have hsin_neg : Real.sin θB < 0 := by
          rw [show θB = (θB - Real.pi) + Real.pi by ring, Real.sin_add_pi]
          linarith
        have : B 1 < 0 := by rw [h1]; exact mul_neg_of_pos_of_neg hB_pos hsin_neg
        linarith
      have hu_eq : u = ConvexBody.planarUnitVec Real.pi := by
        apply plane_eq_of_coords <;>
          simp [u, mkPlane_zero, mkPlane_one, ConvexBody.planarUnitVec_zero_coord,
            ConvexBody.planarUnitVec_one_coord]
      have hang_AB : InnerProductGeometry.angle (A - P') (B - P') = |θA - θB| := by
        rw [hθA_eq, hθB_eq, InnerProductGeometry.angle_smul_left_of_pos _ _ hA_pos,
          InnerProductGeometry.angle_smul_right_of_pos _ _ hB_pos,
          angle_planarUnitVec_eq_abs_sub]
        rw [abs_le]; constructor <;> linarith [hθA_mem.1, hθB_mem.1]
      have hang_uA : InnerProductGeometry.angle u (A - P') = Real.pi - θA := by
        rw [hu_eq, hθA_eq, InnerProductGeometry.angle_smul_right_of_pos _ _ hA_pos,
          angle_planarUnitVec_eq_abs_sub (by rw [abs_le]; constructor <;> linarith [hθA_mem.1]),
          abs_of_nonneg (by linarith)]
      have hang_uB : InnerProductGeometry.angle u (B - P') = Real.pi - θB := by
        rw [hu_eq, hθB_eq, InnerProductGeometry.angle_smul_right_of_pos _ _ hB_pos,
          angle_planarUnitVec_eq_abs_sub (by rw [abs_le]; constructor <;> linarith [hθB_mem.1]),
          abs_of_nonneg (by linarith)]
      rw [hang_AB, hang_uA, hang_uB]
      rcases le_total θA θB with hAB_le | hBA_le
      · rw [abs_of_nonpos (sub_nonpos.mpr hAB_le)]
        exact le_max_of_le_left (by linarith [hθB_le_pi])
      · rw [abs_of_nonneg (sub_nonneg.mpr hBA_le)]
        exact le_max_of_le_right (by linarith [hθA_le_pi])
    exact hsame_side.trans (max_le (hang_u A hAC) (hang_u B hBC))
  exact hub

/-- For the compact convex triangle $C = \mathrm{conv}\{(0, 0), (-1, 1), (1/10, 1)\}$, the point
$P_0 = (-1/100, 0) \notin C$ emits the supporting tangent ray $P_0 + t \cdot (1, 0)$ through the
corner $(0, 0) \in C$ with sight angle $\alpha_0 = \text{angleOfSight}\ C\ P_0 \in (0, \pi)$, yet no
point $P_0 + t \cdot (1, 0)$ for any $t > 0$ belongs to `isoptic C α₀`. -/
theorem erratum_polygonal_outer_billiard_no_return :
    mkPlane (-(1 / 100)) 0 ∉ (counterexampleTriangle : Set Plane) ∧
    IsTangentRay counterexampleTriangle (mkPlane (-(1 / 100)) 0) (mkPlane 1 0) ∧
    0 < angleOfSight counterexampleTriangle (mkPlane (-(1 / 100)) 0) ∧
    angleOfSight counterexampleTriangle (mkPlane (-(1 / 100)) 0) < Real.pi ∧
    ∀ t : ℝ, 0 < t →
      mkPlane (-(1 / 100)) 0 + t • mkPlane 1 0 ∉
        isoptic counterexampleTriangle
          (angleOfSight counterexampleTriangle (mkPlane (-(1 / 100)) 0)) := by
  set P₀ : Plane := mkPlane (-(1 / 100)) 0
  set v : Plane := mkPlane 1 0
  set α₀ : ℝ := angleOfSight counterexampleTriangle P₀
  have hP₀_not_mem : P₀ ∉ (counterexampleTriangle : Set Plane) := by
    intro hmem
    have h := mem_counterexampleTriangle_bounds hmem
    simp only [P₀, mkPlane_zero, mkPlane_one] at h
    norm_num at h
  have hray₀ : IsSupportTangentRay counterexampleTriangle P₀ v :=
    isSupportTangentRay_counterexampleTriangle (by norm_num) hP₀_not_mem
  have hα₀_lb : 2 * Real.pi / 3 < α₀ := angleOfSight_counterexampleTriangle_gt
  have hα₀_pos : 0 < α₀ := by linarith [Real.pi_pos]
  have hα₀_pi : α₀ < Real.pi := angleOfSight_lt_pi_of_not_mem counterexampleTriangle hP₀_not_mem
  refine ⟨hP₀_not_mem, hray₀.isTangentRay, hα₀_pos, hα₀_pi, fun t ht_pos hiso ↦ ?_⟩
  rcases lt_trichotomy t (1 / 100 : ℝ) with ht_lt | rfl | ht_gt
  · have hiso₀ : P₀ ∈ isoptic counterexampleTriangle α₀ := mem_isoptic_iff.mpr ⟨hP₀_not_mem, rfl⟩
    have hPt_eq : P₀ + t • v = mkPlane (-(1 / 100) + t) 0 := by
      apply plane_eq_of_coords <;> simp [P₀, v, mkPlane_zero, mkPlane_one]
    have hray_t : IsSupportTangentRay counterexampleTriangle (P₀ + t • v) v := by
      rw [hPt_eq]
      exact isSupportTangentRay_counterexampleTriangle (by linarith)
        (hPt_eq ▸ (mem_isoptic_iff.mp hiso).1)
    have heq := eq_of_isSupportTangentRay_same_dir hα₀_pos hα₀_pi hiso₀ hiso hray₀ hray_t
    have h0 := congr_arg (fun p : Plane ↦ p 0) heq
    simp only [P₀, v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPlane_zero, mul_one] at h0
    linarith
  · have hQ₀ : mkPlane 0 0 ∈ (counterexampleTriangle : Set Plane) :=
      subset_convexHull ℝ _ (by simp)
    have hQ₀_eq : P₀ + (1 / 100 : ℝ) • v = mkPlane 0 0 := by
      apply plane_eq_of_coords <;> simp [P₀, v, mkPlane_zero, mkPlane_one]
    exact (mem_isoptic_iff.mp hiso).1 (hQ₀_eq ▸ hQ₀)
  · rcases mem_isoptic_iff.mp hiso with ⟨hPt_not_mem, hPt_ang⟩
    have hub := angleOfSight_counterexampleTriangle_le_of_gt ht_gt hPt_not_mem
    linarith [Real.pi_pos]

/-! ### Note 4: Empty interior in Section 1 exterior foliation -/

/-- The nontrivial degenerate compact convex segment $S = \mathrm{conv}\{(-1, 0), (1, 0)\}$. -/
noncomputable def counterexampleSegment : ConvexBody Plane where
  carrier := convexHull ℝ ({mkPlane (-1) 0, mkPlane 1 0} : Set Plane)
  convex' := convex_convexHull ℝ _
  isCompact' :=
    (Set.toFinite ({mkPlane (-1) 0, mkPlane 1 0} : Set Plane)).isCompact_convexHull (𝕜 := ℝ)
  nonempty' :=
    ⟨mkPlane (-1) 0,
      subset_convexHull ℝ ({mkPlane (-1) 0, mkPlane 1 0} : Set Plane) (mem_insert _ _)⟩

/-- Underlying set of `counterexampleSegment`. -/
theorem coe_counterexampleSegment :
    (counterexampleSegment : Set Plane) =
      convexHull ℝ ({mkPlane (-1) 0, mkPlane 1 0} : Set Plane) := (rfl)

/-- Coordinate bounds satisfied by every point of `counterexampleSegment`. -/
theorem mem_counterexampleSegment_bounds {X : Plane}
    (hX : X ∈ (counterexampleSegment : Set Plane)) :
    X 1 = 0 ∧ -1 ≤ X 0 ∧ X 0 ≤ 1 := by
  let B : Set Plane := {Z : Plane | Z 1 = 0 ∧ -1 ≤ Z 0 ∧ Z 0 ≤ 1}
  have hconv : Convex ℝ B := by
    rintro x ⟨hx1, hx0lo, hx0hi⟩ y ⟨hy1, hy0lo, hy0hi⟩ a b ha hb hab
    refine ⟨?_, ?_, ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx1, hy1, mul_zero, add_zero]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith
  have hsub : ({mkPlane (-1) 0, mkPlane 1 0} : Set Plane) ⊆ B := by
    intro Z hZ
    rcases hZ with rfl | hZ
    · simp [B, mkPlane_zero, mkPlane_one]
    · rw [mem_singleton_iff.mp hZ]
      simp [B, mkPlane_zero, mkPlane_one]
  exact (convexHull_min hsub hconv) hX

/-- The nontrivial compact convex segment `counterexampleSegment = conv{(-1, 0), (1, 0)}` has
empty interior, and the exterior point `(2, 0) ∉ counterexampleSegment` sees it under angle `0`, so
`(2, 0)` lies outside `⋃ α ∈ Ioo 0 Real.pi, isoptic counterexampleSegment α`. -/
theorem erratum_foliation_empty_interior :
    mkPlane (-1) 0 ∈ (counterexampleSegment : Set Plane) ∧
    mkPlane 1 0 ∈ (counterexampleSegment : Set Plane) ∧
    mkPlane (-1) 0 ≠ mkPlane 1 0 ∧
    interior (counterexampleSegment : Set Plane) = ∅ ∧
    mkPlane 2 0 ∉ (counterexampleSegment : Set Plane) ∧
    angleOfSight counterexampleSegment (mkPlane 2 0) = 0 ∧
    mkPlane 2 0 ∉ ⋃ α ∈ Ioo 0 Real.pi, isoptic counterexampleSegment α := by
  have hm1 : mkPlane (-1) 0 ∈ (counterexampleSegment : Set Plane) :=
    subset_convexHull ℝ _ (mem_insert _ _)
  have hp1 : mkPlane 1 0 ∈ (counterexampleSegment : Set Plane) :=
    subset_convexHull ℝ _ (by simp)
  have hne : mkPlane (-1) 0 ≠ mkPlane 1 0 := by
    intro h
    have h0 := congr_arg (fun p : Plane ↦ p 0) h
    simp only [mkPlane_zero] at h0
    norm_num at h0
  have hint : interior (counterexampleSegment : Set Plane) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro X hX
    have hX_mem : X ∈ (counterexampleSegment : Set Plane) := interior_subset hX
    have hX_bd := mem_counterexampleSegment_bounds hX_mem
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hX)
    have he1_norm : ‖mkPlane (0 : ℝ) 1‖ = 1 := by
      have hsq : ‖mkPlane (0 : ℝ) 1‖ ^ 2 = 1 := by
        rw [norm_sq_plane_eq, mkPlane_zero, mkPlane_one]
        norm_num
      nlinarith [norm_nonneg (mkPlane (0 : ℝ) 1)]
    have hy_ball : X + (ε / 2) • mkPlane 0 1 ∈ Metric.ball X ε := by
      rw [Metric.mem_ball, dist_self_add_left, norm_smul,
        Real.norm_of_nonneg (by positivity), he1_norm, mul_one]
      linarith
    have hy_bd := mem_counterexampleSegment_bounds (hball hy_ball)
    have hy1 : (X + (ε / 2) • mkPlane 0 1) 1 = ε / 2 := by
      simp [mkPlane_one, hX_bd.1]
    linarith [hy_bd.1]
  have hp2_not_mem : mkPlane 2 0 ∉ (counterexampleSegment : Set Plane) := by
    intro hmem
    have h := mem_counterexampleSegment_bounds hmem
    simp only [mkPlane_zero] at h
    norm_num at h
  have hang0 : angleOfSight counterexampleSegment (mkPlane 2 0) = 0 := by
    refine le_antisymm ?_ (angleOfSight_nonneg counterexampleSegment (mkPlane 2 0))
    rw [angleOfSight_le_iff]
    intro Q₁ hQ₁ Q₂ hQ₂
    have hbd₁ := mem_counterexampleSegment_bounds hQ₁
    have hbd₂ := mem_counterexampleSegment_bounds hQ₂
    have hq₁_eq : Q₁ - mkPlane 2 0 = (2 - Q₁ 0) • mkPlane (-1) 0 := by
      apply plane_eq_of_coords <;> simp [mkPlane_zero, mkPlane_one, hbd₁.1]
    have hq₂_eq : Q₂ - mkPlane 2 0 = (2 - Q₂ 0) • mkPlane (-1) 0 := by
      apply plane_eq_of_coords <;> simp [mkPlane_zero, mkPlane_one, hbd₂.1]
    have hne_u : mkPlane (-1) 0 ≠ 0 := by
      intro h
      have h0 := congr_arg (fun p : Plane ↦ p 0) h
      simp only [mkPlane_zero, PiLp.zero_apply] at h0
      norm_num at h0
    rw [hq₁_eq, hq₂_eq,
      InnerProductGeometry.angle_smul_left_of_pos _ _ (by linarith [hbd₁.2.2]),
      InnerProductGeometry.angle_smul_right_of_pos _ _ (by linarith [hbd₂.2.2]),
      InnerProductGeometry.angle_self hne_u]
  refine ⟨hm1, hp1, hne, hint, hp2_not_mem, hang0, ?_⟩
  simp only [mem_iUnion, exists_prop, mem_Ioo, mem_isoptic_iff]
  rintro ⟨α, ⟨hα0, _⟩, _, hαeq⟩
  linarith

end Papers.arxiv_2504_02907
