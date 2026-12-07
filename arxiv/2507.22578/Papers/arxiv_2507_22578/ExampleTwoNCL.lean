module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg I. Morozov, "Nonlocal conservation
   laws for the two-dimensional Euler equation in vorticity form", arXiv:2507.22578v1,
   https://arxiv.org/abs/2507.22578, DOI: https://doi.org/10.1016/j.geomphys.2025.105722.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_22578.CanonicalConservation

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Example 2: Two-Component Nonlocal Conservation Law `\omega_6`

This module formalizes the two-component nonlocal conservation law `\omega_6` associated with the
time-dependent contact symmetry generator `q = A(t)` (`ex2Generator`) of the complex-rotated
two-dimensional Euler vorticity equation `\mathcal{D}(u_t) = J(u, \mathcal{D}(u))`:

* The generator `ex2Generator A` (`z ↦ A (z 0)`), vanishing of `\mathcal{D}(A(t))`, and tangent
  covering membership `\ell_F(A(t)) = 0`.
* Explicit coefficient functions `ex2M1`..`ex2M8` (with `\mathcal{D}(u_{xx})` repaired in
  `M_{4,1}` and `M_{4,2}` and the two `+\frac{1}{2} A'(t)` signs repaired in `M_{4,3}`), horizontal
  flux components `ex2K1`, `ex2K2`, and the two-component 2-form `ex2NCL`, alongside the
  unrepaired `printedEx2NCL` and dropped-term variants `ex2NCLDroppedM41` and `ex2NCLDroppedM42`.
* Off-shell flux bridge identities `ex2K1_eq_canonicalK1_sub` and `ex2K2_eq_canonicalK2_sub`
  relating `ex2NCL` to `canonicalCL` evaluated at `nonlocalCosym`, the remainder 2-form
  `ex2RemainderEta`, the off-shell Green's formula `ex2NCL_extDeriv`, and on-shell vanishing and
  closedness `ex2RemainderEta_eq_zero_of_coveringOp₂` and
  `ex2NCL_extDeriv_eq_zero_of_isCoveringSolutionOn`.
* Genuine covering-solution counterexamples `printedEx2NCL_not_closed_on_covering`,
  `ex2M41_dropped_duxx_fails_on_quartic`, and `ex2M42_dropped_duxx_fails_on_quartic` demonstrating
  non-closure when the sign or `\mathcal{D}(u_{xx})` typos are left unrepaired, together with the
  unconditional non-degenerate covering witness `ex2NCL_covering_witness`.

## Main declarations

* `Papers.arxiv_2507_22578.EulerVorticity.ex2Generator`,
  `Papers.arxiv_2507_22578.EulerVorticity.dxy_ex2Generator`,
  `Papers.arxiv_2507_22578.EulerVorticity.linMainOp_ex2Generator`
* `Papers.arxiv_2507_22578.EulerVorticity.ex2M1`,
  `Papers.arxiv_2507_22578.EulerVorticity.ex2M2`,
  `Papers.arxiv_2507_22578.EulerVorticity.ex2M3`,
  `Papers.arxiv_2507_22578.EulerVorticity.ex2M4`,
  `Papers.arxiv_2507_22578.EulerVorticity.ex2M5`,
  `Papers.arxiv_2507_22578.EulerVorticity.ex2M6`,
  `Papers.arxiv_2507_22578.EulerVorticity.ex2M7`,
  `Papers.arxiv_2507_22578.EulerVorticity.ex2M8`,
  `Papers.arxiv_2507_22578.EulerVorticity.ex2K1`,
  `Papers.arxiv_2507_22578.EulerVorticity.ex2K2`,
  `Papers.arxiv_2507_22578.EulerVorticity.ex2NCL`,
  `Papers.arxiv_2507_22578.EulerVorticity.printedEx2NCL`
* `Papers.arxiv_2507_22578.EulerVorticity.ex2K1_eq_canonicalK1_sub`,
  `Papers.arxiv_2507_22578.EulerVorticity.ex2K2_eq_canonicalK2_sub`,
  `Papers.arxiv_2507_22578.EulerVorticity.ex2RemainderEta`,
  `Papers.arxiv_2507_22578.EulerVorticity.ex2NCL_extDeriv`,
  `Papers.arxiv_2507_22578.EulerVorticity.ex2RemainderEta_eq_zero_of_coveringOp₂`,
  `Papers.arxiv_2507_22578.EulerVorticity.ex2NCL_extDeriv_eq_zero_of_isCoveringSolutionOn`,
  `Papers.arxiv_2507_22578.EulerVorticity.ex2NCL_covering_witness`
* `Papers.arxiv_2507_22578.EulerVorticity.printedEx2NCL_not_closed_on_covering`,
  `Papers.arxiv_2507_22578.EulerVorticity.ex2M41_dropped_duxx_fails_on_quartic`,
  `Papers.arxiv_2507_22578.EulerVorticity.ex2M42_dropped_duxx_fails_on_quartic`

## Source correspondence

* Example 2 (`q = A(t)`, two-component nonlocal conservation law `\omega_6` and Green's formula) in
  `Morozov_ncls_for_Euler_eq.tex` (lines 480–563).

## Formalization Notes

* In `Morozov_ncls_for_Euler_eq.tex` (`arXiv:2507.22578v1`),
  line 510 writes `L(u_{xx})` in `M_{4,1}`
  and line 515 writes `D(u_xx)` in `M_{4,2}` in place of `\mathcal{D}(u_{xx}) = dxy (dx (dx u))`;
  omitting `\mathcal{D}(u_{xx})` breaks closure on quartic covering solutions
  (`ex2M41_dropped_duxx_fails_on_quartic`, `ex2M42_dropped_duxx_fails_on_quartic`).
* On lines 525–528, the two `A'` terms in `M_{4,3}` are printed with minus signs
  `-\frac{1}{2} A'(y \mathcal{D}(u_y) - 2 \mathcal{D}(u)) \mathcal{D}(u_x)^{-1} -
  \frac{1}{2} A'(x + 2 t u_y)` instead of plus signs `+\frac{1}{2} A'(...)`; with the printed signs,
  `\omega_6` is not closed on covering solutions (`printedEx2NCL_not_closed_on_covering`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2507_22578

namespace EulerVorticity

open ContinuousAlternatingMap Filter Set
open scoped ContDiff Topology

/-! ### Internal Calculus Helpers -/

private lemma dt_eq_pderiv (f : Spacetime → ℝ) : dt f = pderiv 0 f := rfl

private lemma dx_eq_pderiv (f : Spacetime → ℝ) : dx f = pderiv 1 f := rfl

private lemma dy_eq_pderiv (f : Spacetime → ℝ) : dy f = pderiv 2 f := rfl

private lemma contDiffAt_coord {n : ℕ∞ω} (i : Fin 3) (z : Spacetime) :
    ContDiffAt ℝ n (fun w : Spacetime ↦ w i) z :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff.contDiffAt

private lemma contDiff_coord {n : ℕ∞ω} (i : Fin 3) : ContDiff ℝ n (fun w : Spacetime ↦ w i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff

private lemma continuous_coord (i : Fin 3) : Continuous (fun w : Spacetime ↦ w i) :=
  continuous_apply i

private lemma differentiableAt_coord (i : Fin 3) (z : Spacetime) :
    DifferentiableAt ℝ (fun w : Spacetime ↦ w i) z :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).differentiableAt

private lemma diffAt_pderiv {n : ℕ∞ω} {f : Spacetime → ℝ} {z : Spacetime} (i : Fin 3)
    (hf : ContDiffAt ℝ n f z) (hn : 2 ≤ n) : DifferentiableAt ℝ (pderiv i f) z :=
  (contDiffAt_pderiv hf (m := 1)
    (by simpa [one_add_one_eq_two] using hn)).differentiableAt one_ne_zero

private lemma dxy_zero_eq : dxy (0 : Spacetime → ℝ) = 0 := by
  ext z
  have hy0 : dy (0 : Spacetime → ℝ) = 0 := by ext w; rw [dy_eq_pderiv, pderiv_zero]; rfl
  rw [dxy_def, hy0, dx_eq_pderiv, pderiv_zero]; rfl

private lemma dxy_const_eq (c : ℝ) : dxy (fun _ : Spacetime ↦ c) = 0 := by
  ext z
  have hy0 : dy (fun _ : Spacetime ↦ c) = 0 := by ext w; rw [dy_eq_pderiv, pderiv_const]; rfl
  rw [dxy_def, hy0, dx_eq_pderiv, pderiv_zero]; rfl

/-! ### 1. Symmetry Generator `q = A(t)` -/

/-- The time-dependent symmetry generator `q(t, x, y) = A(t)` of Example 2. -/
def ex2Generator (A : ℝ → ℝ) (z : Spacetime) : ℝ := A (z 0)

theorem ex2Generator_def (A : ℝ → ℝ) (z : Spacetime) : ex2Generator A z = A (z 0) := rfl

private lemma pderiv_spatial_ex2Generator (B : ℝ → ℝ) (z : Spacetime) {i : Fin 3} (hi : i ≠ 0) :
    pderiv i (ex2Generator B) z = 0 := by
  by_cases h : DifferentiableAt ℝ (ex2Generator B) z
  · have hcurve : HasDerivAt (fun r : ℝ ↦ z + r • basisVec i) (basisVec i) 0 := by
      simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec i)).const_add z
    have hAt : HasFDerivAt (ex2Generator B) (fderiv ℝ (ex2Generator B) z)
        (z + (0 : ℝ) • basisVec i) := by simpa using h.hasFDerivAt
    have hline : HasDerivAt (ex2Generator B ∘ fun r : ℝ ↦ z + r • basisVec i)
        (fderiv ℝ (ex2Generator B) z (basisVec i)) 0 := hAt.comp_hasDerivAt (0 : ℝ) hcurve
    have hconst : (ex2Generator B ∘ fun r : ℝ ↦ z + r • basisVec i) = fun _ ↦ B (z 0) := by
      ext r; simp [ex2Generator_def, basisVec_apply, hi.symm]
    rw [hconst] at hline
    rw [pderiv_def]; exact hline.unique (hasDerivAt_const (0 : ℝ) (B (z 0)))
  · rw [pderiv_def, fderiv_zero_of_not_differentiableAt h, zero_apply]

private lemma dx_ex2Generator (B : ℝ → ℝ) (z : Spacetime) : dx (ex2Generator B) z = 0 :=
  pderiv_spatial_ex2Generator B z (by decide)

private lemma dy_ex2Generator (B : ℝ → ℝ) (z : Spacetime) : dy (ex2Generator B) z = 0 :=
  pderiv_spatial_ex2Generator B z (by decide)

private lemma dt_ex2Generator {A : ℝ → ℝ} {z : Spacetime} (hA : DifferentiableAt ℝ A (z 0)) :
    dt (ex2Generator A) z = deriv A (z 0) := by
  let proj0 : Spacetime →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have heq : ex2Generator A = A ∘ proj0 := rfl
  rw [dt_eq_pderiv, pderiv_def, heq, fderiv_comp z hA proj0.differentiableAt, proj0.fderiv,
    ContinuousLinearMap.comp_apply]
  have hp0 : proj0 (basisVec 0) = 1 := by simp [proj0, basisVec_apply]
  rw [hp0, ← deriv]; rfl

/-- The mixed spatial operator `dxy` annihilates `ex2Generator A`, so the `dx ∧ dy` component of
the canonical conservation law vanishes identically. -/
theorem dxy_ex2Generator (A : ℝ → ℝ) (z : Spacetime) : dxy (ex2Generator A) z = 0 := by
  rw [dxy_def, show dy (ex2Generator A) = 0 from funext (dy_ex2Generator A), dx_eq_pderiv,
    pderiv_zero]

/-- Any differentiable time-only function `ex2Generator A` satisfies `\ell_F(A(t)) = 0`. -/
theorem linMainOp_ex2Generator {A : ℝ → ℝ} {u : Spacetime → ℝ} {z : Spacetime}
    (hA : DifferentiableAt ℝ A (z 0)) : linMainOp u (ex2Generator A) z = 0 := by
  let proj0 : Spacetime →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have hdx : dx (ex2Generator A) z = 0 := by
    change fderiv ℝ (A ∘ proj0) z (basisVec 1) = 0
    rw [fderiv_comp z hA proj0.differentiableAt, proj0.fderiv]; simp [proj0, basisVec_apply]
  have hdy : dy (ex2Generator A) z = 0 := by
    change fderiv ℝ (A ∘ proj0) z (basisVec 2) = 0
    rw [fderiv_comp z hA proj0.differentiableAt, proj0.fderiv]; simp [proj0, basisVec_apply]
  have hdt_eq : dt (ex2Generator A) = ex2Generator (fun t ↦ dt (ex2Generator A) ![t, 0, 0]) := by
    ext w
    let v : Spacetime := ![0, w 1, w 2]
    have hwv : (![w 0, 0, 0] : Spacetime) + v = w := by ext j; fin_cases j <;> simp [v]
    have hshift : (fun y : Spacetime ↦ ex2Generator A (y + v)) = ex2Generator A := by
      ext y; change A (y 0 + v 0) = A (y 0); simp [v]
    have hf := congrArg (fun F ↦ fderiv ℝ F ![w 0, 0, 0] (basisVec 0)) hshift
    change fderiv ℝ (fun y ↦ ex2Generator A (y + v)) ![w 0, 0, 0] (basisVec 0) =
      fderiv ℝ (ex2Generator A) ![w 0, 0, 0] (basisVec 0) at hf
    rw [fderiv_comp_add_right v, hwv] at hf
    simpa [dt_eq_pderiv, pderiv_def, ex2Generator_def] using hf
  rw [linMainOp_def, hdt_eq, dxy_ex2Generator, jacobi_def, hdx, hdy,
    jacobi_def, show dxy (ex2Generator A) = 0 from funext (dxy_ex2Generator A),
    dx_eq_pderiv 0, dy_eq_pderiv 0, pderiv_zero, pderiv_zero]; ring

/-! ### 2. Example 2 Coefficients `M₁..M₈` and Two-Component 2-Form `ex2NCL` -/

/-- Coefficient `M₁ = A u_y \mathcal{D}(u_y) \mathcal{D}(u_x)^{-1}` of `\omega_6`. -/
def ex2M1 (A : ℝ → ℝ) (u : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  A (z 0) * dy u z * dxy (dy u) z / dxy (dx u) z

theorem ex2M1_def (A : ℝ → ℝ) (u : Spacetime → ℝ) (z : Spacetime) :
    ex2M1 A u z = A (z 0) * dy u z * dxy (dy u) z / dxy (dx u) z := rfl

/-- Coefficient `M₂` of `\omega_6`. -/
def ex2M2 (A : ℝ → ℝ) (u : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  A (z 0) * (dy (dy u) z + dy u z * jacobi (dxy u) (dxy (dx u)) z / (dxy (dx u) z) ^ 2) -
    (1 / 2 : ℝ) * deriv A (z 0) * dxy (dy u) z / dxy (dx u) z

theorem ex2M2_def (A : ℝ → ℝ) (u : Spacetime → ℝ) (z : Spacetime) :
    ex2M2 A u z =
      A (z 0) * (dy (dy u) z + dy u z * jacobi (dxy u) (dxy (dx u)) z / (dxy (dx u) z) ^ 2) -
        (1 / 2 : ℝ) * deriv A (z 0) * dxy (dy u) z / dxy (dx u) z := rfl

/-- Coefficient `M₃ = -A \mathcal{D}(u_y)` of `\omega_6`. -/
def ex2M3 (A : ℝ → ℝ) (u : Spacetime → ℝ) (z : Spacetime) : ℝ := -A (z 0) * dxy (dy u) z

theorem ex2M3_def (A : ℝ → ℝ) (u : Spacetime → ℝ) (z : Spacetime) :
    ex2M3 A u z = -A (z 0) * dxy (dy u) z := rfl

/-- Repaired `\lambda`-subcoefficient `M_{4,1}` of `\omega_6` (with `\mathcal{D}(u_{xx})`). -/
def ex2M41 (A : ℝ → ℝ) (u : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  A (z 0) * (z 0 * z 1 * z 2 * dxy (dy u) z -
      dy u z * dxy (dx (dx u)) z / (dxy (dx u) z) ^ 2 -
      z 0 * (z 2 * dy (dy u) z + dy u z)) +
    (1 / 2 : ℝ) * deriv A (z 0) * (z 0 * z 1 - (dxy (dx u) z)⁻¹)

theorem ex2M41_def (A : ℝ → ℝ) (u : Spacetime → ℝ) (z : Spacetime) :
    ex2M41 A u z =
      A (z 0) * (z 0 * z 1 * z 2 * dxy (dy u) z -
          dy u z * dxy (dx (dx u)) z / (dxy (dx u) z) ^ 2 -
          z 0 * (z 2 * dy (dy u) z + dy u z)) +
        (1 / 2 : ℝ) * deriv A (z 0) * (z 0 * z 1 - (dxy (dx u) z)⁻¹) := rfl

/-- Repaired `\mu`-subcoefficient `M_{4,2}` of `\omega_6` (with `\mathcal{D}(u_{xx})`). -/
def ex2M42 (A : ℝ → ℝ) (u : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  A (z 0) * (z 0 * u z * dxy (dy u) z - z 0 * dx u z * dy (dy u) z +
      dy u z * (1 - z 0 * dxy u z) -
      dy u z * dxy u z * dxy (dx (dx u)) z / (dxy (dx u) z) ^ 2) +
    (1 / 2 : ℝ) * deriv A (z 0) * (z 0 * dy u z - dxy u z / dxy (dx u) z)

theorem ex2M42_def (A : ℝ → ℝ) (u : Spacetime → ℝ) (z : Spacetime) :
    ex2M42 A u z =
      A (z 0) * (z 0 * u z * dxy (dy u) z - z 0 * dx u z * dy (dy u) z +
          dy u z * (1 - z 0 * dxy u z) -
          dy u z * dxy u z * dxy (dx (dx u)) z / (dxy (dx u) z) ^ 2) +
        (1 / 2 : ℝ) * deriv A (z 0) * (z 0 * dy u z - dxy u z / dxy (dx u) z) := rfl

/-- Repaired `\varepsilon`-subcoefficient `M_{4,3}` of `\omega_6` (with both `+\frac{1}{2} A'`
signs). -/
def ex2M43 (A : ℝ → ℝ) (u : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  A (z 0) * (2 * z 0 * (u z * dxy (dy u) z - dy u z * dxy u z - dx u z * dy (dy u) z) -
      z 2 * dy u z * jacobi (dxy u) (dxy (dx u)) z / (dxy (dx u) z) ^ 2 + dy u z -
      2 * dy u z * dxy u z * dxy (dx (dx u)) z / (dxy (dx u) z) ^ 2) +
    (1 / 2 : ℝ) * deriv A (z 0) * (z 2 * dxy (dy u) z - 2 * dxy u z) / dxy (dx u) z +
    (1 / 2 : ℝ) * deriv A (z 0) * (z 1 + 2 * z 0 * dy u z)

theorem ex2M43_def (A : ℝ → ℝ) (u : Spacetime → ℝ) (z : Spacetime) :
    ex2M43 A u z =
      A (z 0) * (2 * z 0 * (u z * dxy (dy u) z - dy u z * dxy u z - dx u z * dy (dy u) z) -
          z 2 * dy u z * jacobi (dxy u) (dxy (dx u)) z / (dxy (dx u) z) ^ 2 + dy u z -
          2 * dy u z * dxy u z * dxy (dx (dx u)) z / (dxy (dx u) z) ^ 2) +
        (1 / 2 : ℝ) * deriv A (z 0) * (z 2 * dxy (dy u) z - 2 * dxy u z) / dxy (dx u) z +
        (1 / 2 : ℝ) * deriv A (z 0) * (z 1 + 2 * z 0 * dy u z) := rfl

/-- Coefficient `M₄ = \lambda M_{4,1} + \mu M_{4,2} + \varepsilon M_{4,3}` of `\omega_6`. -/
def ex2M4 (lam mu eps : ℝ) (A : ℝ → ℝ) (u : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  lam * ex2M41 A u z + mu * ex2M42 A u z + eps * ex2M43 A u z

theorem ex2M4_def (lam mu eps : ℝ) (A : ℝ → ℝ) (u : Spacetime → ℝ) (z : Spacetime) :
    ex2M4 lam mu eps A u z = lam * ex2M41 A u z + mu * ex2M42 A u z + eps * ex2M43 A u z := rfl

/-- Coefficient `M₅ = -A u_y` of `\omega_6`. -/
def ex2M5 (A : ℝ → ℝ) (u : Spacetime → ℝ) (z : Spacetime) : ℝ := -A (z 0) * dy u z

theorem ex2M5_def (A : ℝ → ℝ) (u : Spacetime → ℝ) (z : Spacetime) :
    ex2M5 A u z = -A (z 0) * dy u z := rfl

/-- Coefficient `M₆ = \frac{1}{2} A' - A \mathcal{D}(u)` of `\omega_6`. -/
def ex2M6 (A : ℝ → ℝ) (u : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  (1 / 2 : ℝ) * deriv A (z 0) - A (z 0) * dxy u z

theorem ex2M6_def (A : ℝ → ℝ) (u : Spacetime → ℝ) (z : Spacetime) :
    ex2M6 A u z = (1 / 2 : ℝ) * deriv A (z 0) - A (z 0) * dxy u z := rfl

/-- Coefficient `M₇ = A \mathcal{D}(u_x)` of `\omega_6`. -/
def ex2M7 (A : ℝ → ℝ) (u : Spacetime → ℝ) (z : Spacetime) : ℝ := A (z 0) * dxy (dx u) z

theorem ex2M7_def (A : ℝ → ℝ) (u : Spacetime → ℝ) (z : Spacetime) :
    ex2M7 A u z = A (z 0) * dxy (dx u) z := rfl

/-- `\lambda`-subcoefficient `M_{8,1}` of `\omega_6`. -/
def ex2M81 (A : ℝ → ℝ) (u : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  A (z 0) * (z 0 * (z 1 * dx (dx u) z + dx u z - z 1 * z 2 * dxy (dx u) z) - z 2) -
    (1 / 2 : ℝ) * deriv A (z 0) * z 0 * z 2

theorem ex2M81_def (A : ℝ → ℝ) (u : Spacetime → ℝ) (z : Spacetime) :
    ex2M81 A u z =
      A (z 0) * (z 0 * (z 1 * dx (dx u) z + dx u z - z 1 * z 2 * dxy (dx u) z) - z 2) -
        (1 / 2 : ℝ) * deriv A (z 0) * z 0 * z 2 := rfl

/-- `\mu`-subcoefficient `M_{8,2}` of `\omega_6`. -/
def ex2M82 (A : ℝ → ℝ) (u : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  A (z 0) * (z 0 * (dx u z * dxy u z + dy u z * dx (dx u) z - u z * dxy (dx u) z -
      dx (dt u) z) - dx u z) -
    (1 / 2 : ℝ) * deriv A (z 0) * z 0 * dx u z

theorem ex2M82_def (A : ℝ → ℝ) (u : Spacetime → ℝ) (z : Spacetime) :
    ex2M82 A u z =
      A (z 0) * (z 0 * (dx u z * dxy u z + dy u z * dx (dx u) z - u z * dxy (dx u) z -
          dx (dt u) z) - dx u z) -
        (1 / 2 : ℝ) * deriv A (z 0) * z 0 * dx u z := rfl

/-- `\varepsilon`-subcoefficient `M_{8,3}` of `\omega_6`. -/
def ex2M83 (A : ℝ → ℝ) (u : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  A (z 0) * ((z 2 + 2 * z 0 * dx u z) * dxy u z +
      (z 1 + 2 * z 0 * dy u z) * dx (dx u) z - 3 * dx u z -
      2 * z 0 * (u z * dxy (dx u) z + dx (dt u) z)) -
    deriv A (z 0) * z 0 * dx u z

theorem ex2M83_def (A : ℝ → ℝ) (u : Spacetime → ℝ) (z : Spacetime) :
    ex2M83 A u z =
      A (z 0) * ((z 2 + 2 * z 0 * dx u z) * dxy u z +
          (z 1 + 2 * z 0 * dy u z) * dx (dx u) z - 3 * dx u z -
          2 * z 0 * (u z * dxy (dx u) z + dx (dt u) z)) -
        deriv A (z 0) * z 0 * dx u z := rfl

/-- Coefficient `M₈ = \lambda M_{8,1} + \mu M_{8,2} + \varepsilon M_{8,3}` of `\omega_6`. -/
def ex2M8 (lam mu eps : ℝ) (A : ℝ → ℝ) (u : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  lam * ex2M81 A u z + mu * ex2M82 A u z + eps * ex2M83 A u z

theorem ex2M8_def (lam mu eps : ℝ) (A : ℝ → ℝ) (u : Spacetime → ℝ) (z : Spacetime) :
    ex2M8 lam mu eps A u z = lam * ex2M81 A u z + mu * ex2M82 A u z + eps * ex2M83 A u z := rfl

/-- First horizontal flux component `M₁ s_{xx} + M₂ s_x + M₃ s + M₄` (`dy ∧ dt` coefficient) of
`\omega_6`. -/
def ex2K1 (lam mu eps : ℝ) (A : ℝ → ℝ) (u s : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  ex2M1 A u z * dx (dx s) z + ex2M2 A u z * dx s z + ex2M3 A u z * s z + ex2M4 lam mu eps A u z

theorem ex2K1_def (lam mu eps : ℝ) (A : ℝ → ℝ) (u s : Spacetime → ℝ) (z : Spacetime) :
    ex2K1 lam mu eps A u s z =
      ex2M1 A u z * dx (dx s) z + ex2M2 A u z * dx s z + ex2M3 A u z * s z +
        ex2M4 lam mu eps A u z := rfl

/-- Second horizontal flux component `M₅ s_{xx} + M₆ s_x + M₇ s + M₈` (`dt ∧ dx` coefficient, since
`-dx ∧ dt = dt ∧ dx`) of `\omega_6`. -/
def ex2K2 (lam mu eps : ℝ) (A : ℝ → ℝ) (u s : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  ex2M5 A u z * dx (dx s) z + ex2M6 A u z * dx s z + ex2M7 A u z * s z + ex2M8 lam mu eps A u z

theorem ex2K2_def (lam mu eps : ℝ) (A : ℝ → ℝ) (u s : Spacetime → ℝ) (z : Spacetime) :
    ex2K2 lam mu eps A u s z =
      ex2M5 A u z * dx (dx s) z + ex2M6 A u z * dx s z + ex2M7 A u z * s z +
        ex2M8 lam mu eps A u z := rfl

/-- The repaired two-component nonlocal conservation 2-form `\omega_6` of Example 2. -/
def ex2NCL (lam mu eps : ℝ) (A : ℝ → ℝ) (u s : Spacetime → ℝ) :
    Spacetime → Spacetime [⋀^Fin 2]→L[ℝ] ℝ :=
  twoForm 0 (ex2K1 lam mu eps A u s) (ex2K2 lam mu eps A u s)

theorem ex2NCL_def (lam mu eps : ℝ) (A : ℝ → ℝ) (u s : Spacetime → ℝ) :
    ex2NCL lam mu eps A u s = twoForm 0 (ex2K1 lam mu eps A u s) (ex2K2 lam mu eps A u s) := rfl

@[simp]
theorem ex2NCL_apply_e12 (lam mu eps : ℝ) (A : ℝ → ℝ) (u s : Spacetime → ℝ) (z : Spacetime) :
    ex2NCL lam mu eps A u s z ![basisVec 1, basisVec 2] = 0 := by simp [ex2NCL_def]

@[simp]
theorem ex2NCL_apply_e02 (lam mu eps : ℝ) (A : ℝ → ℝ) (u s : Spacetime → ℝ) (z : Spacetime) :
    ex2NCL lam mu eps A u s z ![basisVec 0, basisVec 2] = -ex2K1 lam mu eps A u s z := by
  simp [ex2NCL_def]

@[simp]
theorem ex2NCL_apply_e01 (lam mu eps : ℝ) (A : ℝ → ℝ) (u s : Spacetime → ℝ) (z : Spacetime) :
    ex2NCL lam mu eps A u s z ![basisVec 0, basisVec 1] = ex2K2 lam mu eps A u s z := by
  simp [ex2NCL_def]

/-- Unrepaired `\varepsilon`-subcoefficient `M_{4,3}` using the two printed `-\frac{1}{2} A'` signs.
-/
def printedEx2M43 (A : ℝ → ℝ) (u : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  A (z 0) * (2 * z 0 * (u z * dxy (dy u) z - dy u z * dxy u z - dx u z * dy (dy u) z) -
      z 2 * dy u z * jacobi (dxy u) (dxy (dx u)) z / (dxy (dx u) z) ^ 2 + dy u z -
      2 * dy u z * dxy u z * dxy (dx (dx u)) z / (dxy (dx u) z) ^ 2) -
    (1 / 2 : ℝ) * deriv A (z 0) * (z 2 * dxy (dy u) z - 2 * dxy u z) / dxy (dx u) z -
    (1 / 2 : ℝ) * deriv A (z 0) * (z 1 + 2 * z 0 * dy u z)

theorem printedEx2M43_def (A : ℝ → ℝ) (u : Spacetime → ℝ) (z : Spacetime) :
    printedEx2M43 A u z =
      A (z 0) * (2 * z 0 * (u z * dxy (dy u) z - dy u z * dxy u z - dx u z * dy (dy u) z) -
          z 2 * dy u z * jacobi (dxy u) (dxy (dx u)) z / (dxy (dx u) z) ^ 2 + dy u z -
          2 * dy u z * dxy u z * dxy (dx (dx u)) z / (dxy (dx u) z) ^ 2) -
        (1 / 2 : ℝ) * deriv A (z 0) * (z 2 * dxy (dy u) z - 2 * dxy u z) / dxy (dx u) z -
        (1 / 2 : ℝ) * deriv A (z 0) * (z 1 + 2 * z 0 * dy u z) := rfl

/-- Unrepaired `dy ∧ dt` flux component with `printedEx2M43`. -/
def printedEx2K1 (lam mu eps : ℝ) (A : ℝ → ℝ) (u s : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  ex2M1 A u z * dx (dx s) z + ex2M2 A u z * dx s z + ex2M3 A u z * s z +
    (lam * ex2M41 A u z + mu * ex2M42 A u z + eps * printedEx2M43 A u z)

theorem printedEx2K1_def (lam mu eps : ℝ) (A : ℝ → ℝ) (u s : Spacetime → ℝ) (z : Spacetime) :
    printedEx2K1 lam mu eps A u s z =
      ex2M1 A u z * dx (dx s) z + ex2M2 A u z * dx s z + ex2M3 A u z * s z +
        (lam * ex2M41 A u z + mu * ex2M42 A u z + eps * printedEx2M43 A u z) := rfl

/-- Unrepaired two-component 2-form `\omega_6` retaining the printed `-\frac{1}{2} A'` signs in
`M_{4,3}`. -/
def printedEx2NCL (lam mu eps : ℝ) (A : ℝ → ℝ) (u s : Spacetime → ℝ) :
    Spacetime → Spacetime [⋀^Fin 2]→L[ℝ] ℝ :=
  twoForm 0 (printedEx2K1 lam mu eps A u s) (ex2K2 lam mu eps A u s)

theorem printedEx2NCL_def (lam mu eps : ℝ) (A : ℝ → ℝ) (u s : Spacetime → ℝ) :
    printedEx2NCL lam mu eps A u s =
      twoForm 0 (printedEx2K1 lam mu eps A u s) (ex2K2 lam mu eps A u s) := rfl

/-! ### 3. Off-Shell Bridge to `canonicalCL`, Green's Formula, and On-Shell Closure -/

section OffShellBridge

variable {lam mu eps : ℝ} {A : ℝ → ℝ} {u s : Spacetime → ℝ} {z : Spacetime}

private lemma contDiffAt_deriv_of_c2 (hA : ContDiffAt ℝ 2 A (z 0)) :
    ContDiffAt ℝ 1 (deriv A) (z 0) :=
  (hA.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℝ)))

private lemma diffAt_dt_ex2Generator (hA : ContDiffAt ℝ 2 A (z 0)) :
    DifferentiableAt ℝ (dt (ex2Generator A)) z := by
  have hev : dt (ex2Generator A) =ᶠ[𝓝 z] fun w ↦ deriv A (w 0) := by
    filter_upwards [(differentiableAt_coord 0 z).continuousAt.eventually (hA.eventually (by simp))]
      with w hw using dt_ex2Generator (hw.differentiableAt (by simp))
  have hd : DifferentiableAt ℝ (deriv A ∘ fun w : Spacetime ↦ w 0) z :=
    ((contDiffAt_deriv_of_c2 hA).differentiableAt one_ne_zero).comp z (differentiableAt_coord 0 z)
  exact hd.congr_of_eventuallyEq hev

private lemma pderiv_spatial_dt_ex2Generator (hA : ContDiffAt ℝ 2 A (z 0)) {i : Fin 3}
    (hi : i ≠ 0) : pderiv i (dt (ex2Generator A)) z = 0 := by
  have hev : dt (ex2Generator A) =ᶠ[𝓝 z] ex2Generator (deriv A) := by
    filter_upwards [(differentiableAt_coord 0 z).continuousAt.eventually (hA.eventually (by simp))]
      with w hw using dt_ex2Generator (hw.differentiableAt (by simp))
  rw [pderiv_congr_of_eventuallyEq hev, pderiv_spatial_ex2Generator _ _ hi]

private lemma canonicalK₁_ex2Generator_decomp {p : Spacetime → ℝ}
    (hp : DifferentiableAt ℝ p z) (hA : ContDiffAt ℝ 2 A (z 0)) :
    canonicalK₁ u (ex2Generator A) p z =
      A (z 0) * canonicalK₁ u (fun _ ↦ 1) p z - (1 / 2 : ℝ) * deriv A (z 0) * dy p z := by
  have hdy_prod : dy (fun w ↦ dt (ex2Generator A) w * p w) z = deriv A (z 0) * dy p z := by
    rw [dy_eq_pderiv, pderiv_mul (diffAt_dt_ex2Generator hA) hp,
      pderiv_spatial_dt_ex2Generator hA (by decide),
      dt_ex2Generator (hA.differentiableAt (by simp)), ← dy_eq_pderiv]; ring
  have hdy0 : dy (fun w : Spacetime ↦ dt (fun _ ↦ (1 : ℝ)) w * p w) z = 0 := by
    rw [show (fun w : Spacetime ↦ dt (fun _ ↦ (1 : ℝ)) w * p w) = 0 by
      ext w; simp [pderiv_const], dy_eq_pderiv, pderiv_zero]
  rw [canonicalK₁_def, canonicalK₁_def, ex2Generator_def, dxy_ex2Generator, dy_ex2Generator,
    hdy_prod, dxy_const_eq 1, hdy0, dy_eq_pderiv (fun _ ↦ (1 : ℝ)), pderiv_const]; dsimp; ring

private lemma canonicalK₂_ex2Generator_decomp {p : Spacetime → ℝ}
    (hp : DifferentiableAt ℝ p z) (hA : ContDiffAt ℝ 2 A (z 0)) :
    canonicalK₂ u (ex2Generator A) p z =
      A (z 0) * canonicalK₂ u (fun _ ↦ 1) p z + (1 / 2 : ℝ) * deriv A (z 0) * dx p z := by
  have hdx_prod : dx (fun w ↦ dt (ex2Generator A) w * p w) z = deriv A (z 0) * dx p z := by
    rw [dx_eq_pderiv, pderiv_mul (diffAt_dt_ex2Generator hA) hp,
      pderiv_spatial_dt_ex2Generator hA (by decide),
      dt_ex2Generator (hA.differentiableAt (by simp)), ← dx_eq_pderiv]; ring
  have hdx0 : dx (fun w : Spacetime ↦ dt (fun _ ↦ (1 : ℝ)) w * p w) z = 0 := by
    rw [show (fun w : Spacetime ↦ dt (fun _ ↦ (1 : ℝ)) w * p w) = 0 by
      ext w; simp [pderiv_const], dx_eq_pderiv, pderiv_zero]
  rw [canonicalK₂_def, canonicalK₂_def, ex2Generator_def, dxy_ex2Generator, dx_ex2Generator,
    hdx_prod, dxy_const_eq 1, hdx0, dx_eq_pderiv (fun _ ↦ (1 : ℝ)), pderiv_const]; dsimp; ring

private lemma pderiv_nonlocalCosym_aux (i : Fin 3) (hu : DifferentiableAt ℝ u z)
    (hs : DifferentiableAt ℝ s z) :
    pderiv i (nonlocalCosym lam mu eps u s) z =
      pderiv i s z -
        lam * (((if (0 : Fin 3) = i then 1 else 0) * z 1 +
          z 0 * (if (1 : Fin 3) = i then 1 else 0)) * z 2 +
          z 0 * z 1 * (if (2 : Fin 3) = i then 1 else 0)) -
        (mu + 2 * eps) * ((if (0 : Fin 3) = i then 1 else 0) * u z + z 0 * pderiv i u z) := by
  have hz0 := differentiableAt_coord 0 z
  have hz1 := differentiableAt_coord 1 z
  have hz2 := differentiableAt_coord 2 z
  have hlam := (((differentiableAt_const lam).fun_mul hz0).fun_mul hz1).fun_mul hz2
  have hc := ((differentiableAt_const (mu + 2 * eps)).fun_mul hz0).fun_mul hu
  rw [show nonlocalCosym lam mu eps u s = _ from funext (nonlocalCosym_def lam mu eps u s),
    pderiv_sub (hs.fun_sub hlam) hc, pderiv_sub hs hlam,
    show (fun w : Spacetime ↦ lam * w 0 * w 1 * w 2) = fun w ↦ lam * (w 0 * w 1 * w 2) by
      ext w; ring,
    pderiv_const_mul lam ((hz0.fun_mul hz1).fun_mul hz2),
    pderiv_mul (hz0.fun_mul hz1) hz2, pderiv_mul hz0 hz1,
    show (fun w : Spacetime ↦ (mu + 2 * eps) * w 0 * u w) =
      fun w ↦ (mu + 2 * eps) * (w 0 * u w) by ext w; ring,
    pderiv_const_mul (mu + 2 * eps) (hz0.fun_mul hu), pderiv_mul hz0 hu,
    pderiv_coord, pderiv_coord, pderiv_coord]

private lemma dx_nonlocalCosym_eq (hu : DifferentiableAt ℝ u z) (hs : DifferentiableAt ℝ s z) :
    dx (nonlocalCosym lam mu eps u s) z =
      dx s z - lam * z 0 * z 2 - (mu + 2 * eps) * z 0 * dx u z := by
  rw [dx_eq_pderiv, pderiv_nonlocalCosym_aux 1 hu hs, ← dx_eq_pderiv, ← dx_eq_pderiv]
  norm_num; ring

private lemma dy_nonlocalCosym_eq (hu : DifferentiableAt ℝ u z) (hs : DifferentiableAt ℝ s z) :
    dy (nonlocalCosym lam mu eps u s) z =
      dy s z - lam * z 0 * z 1 - (mu + 2 * eps) * z 0 * dy u z := by
  rw [dy_eq_pderiv, pderiv_nonlocalCosym_aux 2 hu hs, ← dy_eq_pderiv, ← dy_eq_pderiv]
  norm_num; ring

private lemma dt_nonlocalCosym_eq (hu : DifferentiableAt ℝ u z) (hs : DifferentiableAt ℝ s z) :
    dt (nonlocalCosym lam mu eps u s) z =
      dt s z - lam * z 1 * z 2 - (mu + 2 * eps) * u z - (mu + 2 * eps) * z 0 * dt u z := by
  rw [dt_eq_pderiv, pderiv_nonlocalCosym_aux 0 hu hs, ← dt_eq_pderiv, ← dt_eq_pderiv]
  norm_num; ring

private lemma dxy_nonlocalCosym_eq (hu : ContDiffAt ℝ 2 u z) (hs : ContDiffAt ℝ 2 s z) :
    dxy (nonlocalCosym lam mu eps u s) z =
      dxy s z - lam * z 0 - (mu + 2 * eps) * z 0 * dxy u z := by
  have hev : dy (nonlocalCosym lam mu eps u s) =ᶠ[𝓝 z]
      fun w ↦ dy s w - lam * w 0 * w 1 - (mu + 2 * eps) * w 0 * dy u w := by
    filter_upwards [hu.eventually (by simp), hs.eventually (by simp)] with w huw hsw
    exact dy_nonlocalCosym_eq (huw.differentiableAt (by simp)) (hsw.differentiableAt (by simp))
  have hz0 := differentiableAt_coord 0 z; have hz1 := differentiableAt_coord 1 z
  have huy := diffAt_pderiv 2 hu le_rfl; have hsy := diffAt_pderiv 2 hs le_rfl
  have hl := ((differentiableAt_const lam).fun_mul hz0).fun_mul hz1
  have hc := ((differentiableAt_const (mu + 2 * eps)).fun_mul hz0).fun_mul huy
  rw [dxy_def, dx_eq_pderiv, pderiv_congr_of_eventuallyEq hev,
    pderiv_sub (hsy.fun_sub hl) hc, pderiv_sub hsy hl,
    pderiv_mul ((differentiableAt_const lam).fun_mul hz0) hz1, pderiv_const_mul lam hz0,
    pderiv_mul ((differentiableAt_const (mu + 2 * eps)).fun_mul hz0) huy,
    pderiv_const_mul (mu + 2 * eps) hz0, pderiv_coord, pderiv_coord]
  norm_num
  change pderiv 1 (pderiv 2 s) z - _ - _ =
    dxy s z - _ - (mu + 2 * eps) * z 0 * pderiv 1 (pderiv 2 u) z
  rw [← dx_eq_pderiv, ← dy_eq_pderiv, ← dxy_def, ← dx_eq_pderiv, ← dy_eq_pderiv, ← dxy_def]

private lemma dx_dt_nonlocalCosym_eq (hu : ContDiffAt ℝ 2 u z) (hs : ContDiffAt ℝ 2 s z) :
    dx (dt (nonlocalCosym lam mu eps u s)) z =
      dx (dt s) z - lam * z 2 - (mu + 2 * eps) * dx u z - (mu + 2 * eps) * z 0 * dx (dt u) z := by
  have hev : dt (nonlocalCosym lam mu eps u s) =ᶠ[𝓝 z]
      fun w ↦ dt s w - lam * w 1 * w 2 - (mu + 2 * eps) * u w - (mu + 2 * eps) * w 0 * dt u w := by
    filter_upwards [hu.eventually (by simp), hs.eventually (by simp)] with w huw hsw
    exact dt_nonlocalCosym_eq (huw.differentiableAt (by simp)) (hsw.differentiableAt (by simp))
  have hz0 := differentiableAt_coord 0 z; have hz1 := differentiableAt_coord 1 z
  have hz2 := differentiableAt_coord 2 z; have hu0 := hu.differentiableAt (by simp)
  have hut := diffAt_pderiv 0 hu le_rfl; have hst := diffAt_pderiv 0 hs le_rfl
  have hl := ((differentiableAt_const lam).fun_mul hz1).fun_mul hz2
  have hc1 := (differentiableAt_const (mu + 2 * eps)).fun_mul hu0
  have hc2 := ((differentiableAt_const (mu + 2 * eps)).fun_mul hz0).fun_mul hut
  rw [dx_eq_pderiv, pderiv_congr_of_eventuallyEq hev,
    pderiv_sub ((hst.fun_sub hl).fun_sub hc1) hc2, pderiv_sub (hst.fun_sub hl) hc1,
    pderiv_sub hst hl, pderiv_mul ((differentiableAt_const lam).fun_mul hz1) hz2,
    pderiv_const_mul lam hz1, pderiv_const_mul (mu + 2 * eps) hu0,
    pderiv_mul ((differentiableAt_const (mu + 2 * eps)).fun_mul hz0) hut,
    pderiv_const_mul (mu + 2 * eps) hz0, pderiv_coord, pderiv_coord, pderiv_coord]
  norm_num

private lemma dx_eulerScale_at {f : Spacetime → ℝ} (hf : ContDiffAt ℝ 2 f z) :
    dx (eulerScale f) z = z 1 * dx (dx f) z + z 2 * dxy f z - dx f z := by
  have hx := differentiableAt_coord 1 z; have hy := differentiableAt_coord 2 z
  have hfx := diffAt_pderiv 1 hf le_rfl; have hfy := diffAt_pderiv 2 hf le_rfl
  have hf0 := hf.differentiableAt (by simp)
  rw [show eulerScale f = fun w ↦ w 1 * dx f w + w 2 * dy f w - 2 * f w from
      funext (eulerScale_def f), dx_eq_pderiv,
    pderiv_sub ((hx.fun_mul hfx).fun_add (hy.fun_mul hfy)) ((differentiableAt_const 2).fun_mul hf0),
    pderiv_add (hx.fun_mul hfx) (hy.fun_mul hfy), pderiv_mul hx hfx, pderiv_mul hy hfy,
    pderiv_const_mul 2 hf0, pderiv_coord, pderiv_coord]
  norm_num; simp only [dx_eq_pderiv, dy_eq_pderiv, dxy_def]; ring

private lemma dx_coveringOp₁_expand (hu : ContDiffAt ℝ 2 u z) (hs : ContDiffAt ℝ 2 s z) :
    dx (coveringOp₁ eps u s) z =
      dx (dt s) z - (dx (dx u) z * dy s z + dx u z * dxy s z -
        dxy u z * dx s z - dy u z * dx (dx s) z) -
        eps * (z 1 * dx (dx u) z + z 2 * dxy u z - dx u z) := by
  have hst := diffAt_pderiv 0 hs le_rfl
  have hj := (contDiffAt_jacobi hu hs (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have he := (contDiffAt_eulerScale hu (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [show coveringOp₁ eps u s = _ from funext (coveringOp₁_def eps u s), dx_eq_pderiv,
    pderiv_sub (hst.fun_sub hj) ((differentiableAt_const eps).fun_mul he),
    pderiv_sub hst hj, pderiv_const_mul eps he, pderiv_jacobi hu hs 1]
  simp only [← dx_eq_pderiv, dx_eulerScale_at hu, jacobi_def, (dxy_eq_dy_dx hu).symm,
    (dxy_eq_dy_dx hs).symm, dt_eq_pderiv]; ring

private lemma dx_coveringOp₂_expand (hu : ContDiffAt ℝ 4 u z) (hs : ContDiffAt ℝ 2 s z) :
    dx (coveringOp₂ lam mu eps u s) z =
      (dx (dx (dxy u)) z * dy s z + dx (dxy u) z * dxy s z -
        dxy (dxy u) z * dx s z - dy (dxy u) z * dx (dx s) z) -
        (mu * dx (dxy u) z -
          eps * (z 1 * dx (dx (dxy u)) z + z 2 * dxy (dxy u) z - dx (dxy u) z)) := by
  have hdu : ContDiffAt ℝ 2 (dxy u) z := contDiffAt_dxy hu (by norm_num)
  have hj := (contDiffAt_jacobi hdu hs (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdu0 := hdu.differentiableAt (by simp)
  have he := (contDiffAt_eulerScale hdu (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hrhs := ((differentiableAt_const lam).fun_add
    ((differentiableAt_const mu).fun_mul hdu0)).fun_sub ((differentiableAt_const eps).fun_mul he)
  rw [show coveringOp₂ lam mu eps u s = _ from funext (coveringOp₂_def lam mu eps u s),
    dx_eq_pderiv, pderiv_sub hj hrhs, pderiv_jacobi hdu hs 1,
    pderiv_sub ((differentiableAt_const lam).fun_add ((differentiableAt_const mu).fun_mul hdu0))
      ((differentiableAt_const eps).fun_mul he),
    pderiv_add (differentiableAt_const lam) ((differentiableAt_const mu).fun_mul hdu0),
    pderiv_const, pderiv_const_mul mu hdu0, pderiv_const_mul eps he]
  simp only [← dx_eq_pderiv, dx_eulerScale_at hdu, jacobi_def, (dxy_eq_dy_dx hdu).symm,
    (dxy_eq_dy_dx hs).symm]; ring

private lemma dxy_dx_dx_eq_dx_dx_dxy (hu : ContDiffAt ℝ 4 u z) :
    dxy (dx (dx u)) z = dx (dx (dxy u)) z := by
  have hev : dxy (dx u) =ᶠ[𝓝 z] dx (dxy u) := by
    filter_upwards [hu.eventually (by simp)] with w huw
    exact (dx_dxy_eq_dxy_dx (huw.of_le (by norm_num))).symm
  calc dxy (dx (dx u)) z = dx (dxy (dx u)) z := (dx_dxy_eq_dxy_dx (contDiffAt_pderiv hu
    (by norm_num))).symm
    _ = dx (dx (dxy u)) z := by rw [dx_eq_pderiv]; exact pderiv_congr_of_eventuallyEq hev

private lemma jacobi_dxy_dxy_dx_eq (hu : ContDiffAt ℝ 4 u z) :
    jacobi (dxy u) (dxy (dx u)) z =
      dx (dxy u) z * dxy (dxy u) z - dy (dxy u) z * dx (dx (dxy u)) z := by
  have hev : dxy (dx u) =ᶠ[𝓝 z] dx (dxy u) := by
    filter_upwards [hu.eventually (by simp)] with w huw
    exact (dx_dxy_eq_dxy_dx (huw.of_le (by norm_num))).symm
  have hdx_eq : dx (dxy (dx u)) z = dx (dx (dxy u)) z := by
    rw [dx_eq_pderiv]; exact pderiv_congr_of_eventuallyEq hev
  have hdy_eq : dy (dxy (dx u)) z = dxy (dxy u) z := by
    calc dy (dxy (dx u)) z = dy (dx (dxy u)) z := by
          rw [dy_eq_pderiv]; exact pderiv_congr_of_eventuallyEq hev
      _ = dxy (dxy u) z := (dxy_eq_dy_dx (contDiffAt_dxy hu (by norm_num))).symm
  rw [jacobi_def, hdx_eq, hdy_eq]

/-- Off-shell identity relating `ex2K1` to the `dy ∧ dt` flux component `canonicalK₁` evaluated at
`q = ex2Generator A` and `p = nonlocalCosym lam mu eps u s`. -/
theorem ex2K1_eq_canonicalK1_sub (hu : ContDiffAt ℝ 4 u z) (hs : ContDiffAt ℝ 3 s z)
    (hA : ContDiffAt ℝ 2 A (z 0)) (hdux : dx (dxy u) z ≠ 0) :
    ex2K1 lam mu eps A u s z =
      canonicalK₁ u (ex2Generator A) (nonlocalCosym lam mu eps u s) z -
        (A (z 0) * dy u z / dx (dxy u) z * dx (coveringOp₂ lam mu eps u s) z -
          (A (z 0) * dy u z * dx (dx (dxy u)) z / (dx (dxy u) z) ^ 2 +
            (1 / 2 : ℝ) * deriv A (z 0) / dx (dxy u) z) * coveringOp₂ lam mu eps u s z) := by
  have hu3 : ContDiffAt ℝ 3 u z := hu.of_le (by norm_num)
  have hu2 : ContDiffAt ℝ 2 u z := hu.of_le (by norm_num)
  have hs2 : ContDiffAt ℝ 2 s z := hs.of_le (by norm_num)
  have hu0 : DifferentiableAt ℝ u z := hu.differentiableAt (by simp)
  have hs0 : DifferentiableAt ℝ s z := hs.differentiableAt (by simp)
  have hp0 : DifferentiableAt ℝ (nonlocalCosym lam mu eps u s) z :=
    (contDiffAt_nonlocalCosym hu3 hs).differentiableAt (by simp)
  rw [canonicalK₁_ex2Generator_decomp hp0 hA, canonicalK₁_def, ex2K1_def, ex2M1_def, ex2M2_def,
    ex2M3_def, ex2M4_def, ex2M41_def, ex2M42_def, ex2M43_def,
    dxy_const_eq 1, dy_eq_pderiv (fun _ : Spacetime ↦ (1 : ℝ)), pderiv_const,
    show dy (fun w : Spacetime ↦ dt (fun _ ↦ (1 : ℝ)) w * nonlocalCosym lam mu eps u s w) z = 0 by
      rw [show (fun w : Spacetime ↦ dt (fun _ ↦ (1 : ℝ)) w * nonlocalCosym lam mu eps u s w) = 0 by
        ext w; simp [pderiv_const], dy_eq_pderiv, pderiv_zero],
    nonlocalCosym_def, dx_nonlocalCosym_eq hu0 hs0, dy_nonlocalCosym_eq hu0 hs0,
    dxy_nonlocalCosym_eq hu2 hs2, dx_coveringOp₂_expand hu hs2, coveringOp₂_def,
    jacobi_dxy_dxy_dx_eq hu, dxy_dx_dx_eq_dx_dx_dxy hu,
    (dx_dxy_eq_dxy_dx hu3).symm, (dy_dxy_eq_dxy_dy hu3).symm,
    jacobi_def (dxy u) s, eulerScale_def (dxy u)]
  dsimp; field_simp [hdux]; ring

/-- Off-shell identity relating `ex2K2` to the `dt ∧ dx` flux component `canonicalK₂` evaluated at
`q = ex2Generator A` and `p = nonlocalCosym lam mu eps u s`. -/
theorem ex2K2_eq_canonicalK2_sub (hu : ContDiffAt ℝ 4 u z) (hs : ContDiffAt ℝ 3 s z)
    (hA : ContDiffAt ℝ 2 A (z 0)) :
    ex2K2 lam mu eps A u s z =
      canonicalK₂ u (ex2Generator A) (nonlocalCosym lam mu eps u s) z -
        A (z 0) * dx (coveringOp₁ eps u s) z := by
  have hu3 : ContDiffAt ℝ 3 u z := hu.of_le (by norm_num)
  have hu2 : ContDiffAt ℝ 2 u z := hu.of_le (by norm_num)
  have hs2 : ContDiffAt ℝ 2 s z := hs.of_le (by norm_num)
  have hu0 : DifferentiableAt ℝ u z := hu.differentiableAt (by simp)
  have hs0 : DifferentiableAt ℝ s z := hs.differentiableAt (by simp)
  have hp0 : DifferentiableAt ℝ (nonlocalCosym lam mu eps u s) z :=
    (contDiffAt_nonlocalCosym hu3 hs).differentiableAt (by simp)
  rw [canonicalK₂_ex2Generator_decomp hp0 hA, canonicalK₂_def, ex2K2_def, ex2M5_def, ex2M6_def,
    ex2M7_def, ex2M8_def, ex2M81_def, ex2M82_def, ex2M83_def,
    dxy_const_eq 1, dx_eq_pderiv (fun _ : Spacetime ↦ (1 : ℝ)), pderiv_const,
    show dx (fun w : Spacetime ↦ dt (fun _ ↦ (1 : ℝ)) w * nonlocalCosym lam mu eps u s w) z = 0 by
      rw [show (fun w : Spacetime ↦ dt (fun _ ↦ (1 : ℝ)) w * nonlocalCosym lam mu eps u s w) = 0 by
        ext w; simp [pderiv_const], dx_eq_pderiv, pderiv_zero],
    nonlocalCosym_def, dx_nonlocalCosym_eq hu0 hs0, dy_nonlocalCosym_eq hu0 hs0,
    dxy_nonlocalCosym_eq hu2 hs2, dx_dt_nonlocalCosym_eq hu2 hs2, dx_coveringOp₁_expand hu2 hs2]
  dsimp; ring

end OffShellBridge

/-- Auxiliary `dy ∧ dt` coefficient of the Green's formula remainder 2-form `\eta_6`. -/
private def ex2EtaCoeff (lam mu eps : ℝ) (A : ℝ → ℝ) (u s : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  -A (z 0) * dy u z / dx (dxy u) z * dx (coveringOp₂ lam mu eps u s) z +
    (A (z 0) * dy u z * dx (dx (dxy u)) z / (dx (dxy u) z) ^ 2 +
      (1 / 2 : ℝ) * deriv A (z 0) / dx (dxy u) z) * coveringOp₂ lam mu eps u s z

/-- Exact horizontal 2-form `\eta_6` appearing in Green's formula
`d_h \omega_6 = A(t)(G_2 - (\mu + 2 \varepsilon) t F[u]) dt \wedge dx \wedge dy + d_h \eta_6`. -/
def ex2RemainderEta (lam mu eps : ℝ) (A : ℝ → ℝ) (u s : Spacetime → ℝ) :
    Spacetime → Spacetime [⋀^Fin 2]→L[ℝ] ℝ :=
  twoForm 0
    (fun z ↦ -A (z 0) * dy u z / dx (dxy u) z * dx (coveringOp₂ lam mu eps u s) z +
      (A (z 0) * dy u z * dx (dx (dxy u)) z / (dx (dxy u) z) ^ 2 +
        (1 / 2 : ℝ) * deriv A (z 0) / dx (dxy u) z) * coveringOp₂ lam mu eps u s z) 0

theorem ex2RemainderEta_def (lam mu eps : ℝ) (A : ℝ → ℝ) (u s : Spacetime → ℝ) :
    ex2RemainderEta lam mu eps A u s =
      twoForm 0
        (fun z ↦ -A (z 0) * dy u z / dx (dxy u) z * dx (coveringOp₂ lam mu eps u s) z +
          (A (z 0) * dy u z * dx (dx (dxy u)) z / (dx (dxy u) z) ^ 2 +
            (1 / 2 : ℝ) * deriv A (z 0) / dx (dxy u) z) * coveringOp₂ lam mu eps u s z) 0 := rfl

section GreensFormula

variable {lam mu eps : ℝ} {A : ℝ → ℝ} {u s : Spacetime → ℝ} {z : Spacetime} {U : Set Spacetime}

private lemma contDiffAt_ex2EtaCoeff (hu : ContDiffAt ℝ 5 u z) (hs : ContDiffAt ℝ 3 s z)
    (hA : ContDiffAt ℝ 2 A (z 0)) (hdux : dx (dxy u) z ≠ 0) :
    ContDiffAt ℝ 1 (ex2EtaCoeff lam mu eps A u s) z := by
  have hAc : ContDiffAt ℝ 1 (fun w : Spacetime ↦ A (w 0)) z :=
    (hA.of_le (by norm_num)).comp z (contDiffAt_coord 0 z)
  have hApc : ContDiffAt ℝ 1 (fun w : Spacetime ↦ deriv A (w 0)) z :=
    (contDiffAt_deriv_of_c2 hA).comp z (contDiffAt_coord 0 z)
  have huy : ContDiffAt ℝ 1 (dy u) z := contDiffAt_pderiv hu (by norm_num)
  have hdu3 : ContDiffAt ℝ 3 (dxy u) z := contDiffAt_dxy hu (by norm_num)
  have hdux_cd : ContDiffAt ℝ 1 (dx (dxy u)) z := contDiffAt_pderiv hdu3 (by norm_num)
  have hduxx_cd : ContDiffAt ℝ 1 (dx (dx (dxy u))) z :=
    contDiffAt_pderiv (contDiffAt_pderiv hdu3 (m := 2) (by norm_num)) (by norm_num)
  have hcov2_cd2 : ContDiffAt ℝ 2 (coveringOp₂ lam mu eps u s) z :=
    (contDiffAt_jacobi hdu3 hs (by norm_num)).sub
      ((contDiffAt_const.add (contDiffAt_const.mul (hdu3.of_le (by norm_num)))).sub
        (contDiffAt_const.mul (contDiffAt_eulerScale hdu3 (by norm_num))))
  have ht1 : ContDiffAt ℝ 1
      (fun w ↦ -A (w 0) * dy u w / dx (dxy u) w * dx (coveringOp₂ lam mu eps u s) w) z :=
    ((hAc.neg.mul huy).div hdux_cd hdux).mul (contDiffAt_pderiv hcov2_cd2 (by norm_num))
  have ht2 : ContDiffAt ℝ 1
      (fun w ↦ (A (w 0) * dy u w * dx (dx (dxy u)) w / (dx (dxy u) w) ^ 2 +
        (1 / 2 : ℝ) * deriv A (w 0) / dx (dxy u) w) * coveringOp₂ lam mu eps u s w) z :=
    ((((hAc.mul huy).mul hduxx_cd).div (hdux_cd.pow 2) (pow_ne_zero 2 hdux)).add
      ((contDiffAt_const.mul hApc).div hdux_cd hdux)).mul (hcov2_cd2.of_le (by norm_num))
  exact ht1.add ht2

private lemma ex2K1_K2_ev_and_diff (hu : ContDiffAt ℝ 5 u z) (hs : ContDiffAt ℝ 3 s z)
    (hA : ContDiffAt ℝ 2 A (z 0)) (hdux : dx (dxy u) z ≠ 0) :
    (ex2K1 lam mu eps A u s =ᶠ[𝓝 z]
        fun w ↦ (ex2Generator A w * canonicalK₁ u (fun _ ↦ 1) (nonlocalCosym lam mu eps u s) w -
            (1 / 2 : ℝ) * ex2Generator (deriv A) w * dy (nonlocalCosym lam mu eps u s) w) +
          ex2EtaCoeff lam mu eps A u s w) ∧
      (ex2K2 lam mu eps A u s =ᶠ[𝓝 z]
        fun w ↦ (ex2Generator A w * canonicalK₂ u (fun _ ↦ 1) (nonlocalCosym lam mu eps u s) w +
            (1 / 2 : ℝ) * ex2Generator (deriv A) w * dx (nonlocalCosym lam mu eps u s) w) -
          ex2Generator A w * dx (coveringOp₁ eps u s) w) ∧
      DifferentiableAt ℝ (ex2K1 lam mu eps A u s) z ∧
      DifferentiableAt ℝ (ex2K2 lam mu eps A u s) z := by
  let p₀ := nonlocalCosym lam mu eps u s
  have hu4 : ContDiffAt ℝ 4 u z := hu.of_le (by norm_num)
  have hu3 : ContDiffAt ℝ 3 u z := hu.of_le (by norm_num)
  have hp3 : ContDiffAt ℝ 3 p₀ z := contDiffAt_nonlocalCosym hu3 hs
  have hdux_cont : ContinuousAt (dx (dxy u)) z :=
    contDiffAt_pderiv (contDiffAt_dxy hu (m := 3) (by norm_num)) (m := 2)
      (by norm_num) |>.continuousAt
  have hev_all := ((hu.eventually (by simp)).and (hs.eventually (by simp))).and
    (((differentiableAt_coord 0 z).continuousAt.eventually (hA.eventually (by simp))).and
      (hdux_cont.eventually_ne hdux))
  have hK1_ev : ex2K1 lam mu eps A u s =ᶠ[𝓝 z]
      fun w ↦ (ex2Generator A w * canonicalK₁ u (fun _ ↦ 1) p₀ w -
        (1 / 2 : ℝ) * ex2Generator (deriv A) w * dy p₀ w) +
        ex2EtaCoeff lam mu eps A u s w := by
    filter_upwards [hev_all] with w ⟨⟨huw, hsw⟩, ⟨hAw, hduxw⟩⟩
    have hp0w : DifferentiableAt ℝ p₀ w :=
      (contDiffAt_nonlocalCosym (huw.of_le (m := 3) (by norm_num)) hsw).differentiableAt (by simp)
    rw [ex2K1_eq_canonicalK1_sub (huw.of_le (by norm_num)) hsw hAw hduxw,
      canonicalK₁_ex2Generator_decomp hp0w hAw]
    simp only [ex2EtaCoeff, ex2Generator_def]; ring
  have hK2_ev : ex2K2 lam mu eps A u s =ᶠ[𝓝 z]
      fun w ↦ (ex2Generator A w * canonicalK₂ u (fun _ ↦ 1) p₀ w +
        (1 / 2 : ℝ) * ex2Generator (deriv A) w * dx p₀ w) -
        ex2Generator A w * dx (coveringOp₁ eps u s) w := by
    filter_upwards [hev_all] with w ⟨⟨huw, hsw⟩, ⟨hAw, _⟩⟩
    have hp0w : DifferentiableAt ℝ p₀ w :=
      (contDiffAt_nonlocalCosym (huw.of_le (m := 3) (by norm_num)) hsw).differentiableAt (by simp)
    rw [ex2K2_eq_canonicalK2_sub (huw.of_le (by norm_num)) hsw hAw,
      canonicalK₂_ex2Generator_decomp hp0w hAw]
    simp only [ex2Generator_def]
  have hA_diff : DifferentiableAt ℝ (ex2Generator A) z :=
    (hA.differentiableAt (by simp)).comp z (differentiableAt_coord 0 z)
  have hAp_diff : DifferentiableAt ℝ (ex2Generator (deriv A)) z :=
    ((contDiffAt_deriv_of_c2 hA).differentiableAt one_ne_zero).comp z (differentiableAt_coord 0 z)
  have hcan1_diff : DifferentiableAt ℝ (canonicalK₁ u (fun _ ↦ 1) p₀) z :=
    (contDiffAt_canonicalK₁ hu4 (contDiffAt_const (c := (1 : ℝ))) hp3).differentiableAt one_ne_zero
  have hcan2_diff : DifferentiableAt ℝ (canonicalK₂ u (fun _ ↦ 1) p₀) z :=
    (contDiffAt_canonicalK₂ hu4 (contDiffAt_const (c := (1 : ℝ))) hp3).differentiableAt one_ne_zero
  have hcov1_cd2 : ContDiffAt ℝ 2 (coveringOp₁ eps u s) z :=
    ((contDiffAt_pderiv hs (by norm_num)).sub (contDiffAt_jacobi hu3 hs (by norm_num))).sub
      (contDiffAt_const.mul (contDiffAt_eulerScale hu3 (by norm_num)))
  have hK1_rhs : DifferentiableAt ℝ
      (fun w ↦ (ex2Generator A w * canonicalK₁ u (fun _ ↦ 1) p₀ w -
        (1 / 2 : ℝ) * ex2Generator (deriv A) w * dy p₀ w) +
        ex2EtaCoeff lam mu eps A u s w) z :=
    ((hA_diff.fun_mul hcan1_diff).fun_sub
      (((differentiableAt_const (1 / 2 : ℝ)).fun_mul hAp_diff).fun_mul
        (diffAt_pderiv 2 hp3 (by norm_num)))).fun_add
      ((contDiffAt_ex2EtaCoeff (lam := lam) (mu := mu) (eps := eps) hu hs hA
        hdux).differentiableAt one_ne_zero)
  have hK2_rhs : DifferentiableAt ℝ
      (fun w ↦ (ex2Generator A w * canonicalK₂ u (fun _ ↦ 1) p₀ w +
        (1 / 2 : ℝ) * ex2Generator (deriv A) w * dx p₀ w) -
        ex2Generator A w * dx (coveringOp₁ eps u s) w) z :=
    ((hA_diff.fun_mul hcan2_diff).fun_add
      (((differentiableAt_const (1 / 2 : ℝ)).fun_mul hAp_diff).fun_mul
        (diffAt_pderiv 1 hp3 (by norm_num)))).fun_sub
      (hA_diff.fun_mul (diffAt_pderiv 1 hcov1_cd2 le_rfl))
  exact ⟨hK1_ev, hK2_ev, hK1_rhs.congr_of_eventuallyEq hK1_ev,
    hK2_rhs.congr_of_eventuallyEq hK2_ev⟩

/-- **Off-shell Green's formula** for the two-component nonlocal conservation 2-form `ex2NCL`:
`d_h \omega_6 = A(t)(G_2 - (\mu + 2 \varepsilon) t F[u]) dt \wedge dx \wedge dy + d_h \eta_6`. -/
theorem ex2NCL_extDeriv (hu : ContDiffAt ℝ 5 u z) (hs : ContDiffAt ℝ 3 s z)
    (hA : ContDiffAt ℝ 2 A (z 0)) (hdux : dx (dxy u) z ≠ 0) :
    extDeriv (ex2NCL lam mu eps A u s) z =
      (A (z 0) * (coveringOp₂ lam mu eps u s z - (mu + 2 * eps) * z 0 * mainEqOp u z)) • dtdxdy +
        extDeriv (ex2RemainderEta lam mu eps A u s) z := by
  let p₀ := nonlocalCosym lam mu eps u s
  let q₁ : Spacetime → ℝ := fun _ ↦ 1
  have hu4 : ContDiffAt ℝ 4 u z := hu.of_le (by norm_num)
  have hu3 : ContDiffAt ℝ 3 u z := hu.of_le (by norm_num)
  have hp3 : ContDiffAt ℝ 3 p₀ z := contDiffAt_nonlocalCosym hu3 hs
  rcases ex2K1_K2_ev_and_diff (lam := lam) (mu := mu) (eps := eps) hu hs hA hdux with
    ⟨hK1_ev, hK2_ev, hK1_diff, hK2_diff⟩
  have hA_diff : DifferentiableAt ℝ (ex2Generator A) z :=
    (hA.differentiableAt (by simp)).comp z (differentiableAt_coord 0 z)
  have hAp_diff : DifferentiableAt ℝ (ex2Generator (deriv A)) z :=
    ((contDiffAt_deriv_of_c2 hA).differentiableAt one_ne_zero).comp z (differentiableAt_coord 0 z)
  have hcan1_diff : DifferentiableAt ℝ (canonicalK₁ u (fun _ ↦ 1) p₀) z :=
    (contDiffAt_canonicalK₁ hu4 (contDiffAt_const (c := (1 : ℝ))) hp3).differentiableAt one_ne_zero
  have hcan2_diff : DifferentiableAt ℝ (canonicalK₂ u (fun _ ↦ 1) p₀) z :=
    (contDiffAt_canonicalK₂ hu4 (contDiffAt_const (c := (1 : ℝ))) hp3).differentiableAt one_ne_zero
  have hpx_diff : DifferentiableAt ℝ (dx p₀) z := diffAt_pderiv 1 hp3 (by norm_num)
  have hpy_diff : DifferentiableAt ℝ (dy p₀) z := diffAt_pderiv 2 hp3 (by norm_num)
  have hcov1_cd2 : ContDiffAt ℝ 2 (coveringOp₁ eps u s) z :=
    ((contDiffAt_pderiv hs (by norm_num)).sub (contDiffAt_jacobi hu3 hs (by norm_num))).sub
      (contDiffAt_const.mul (contDiffAt_eulerScale hu3 (by norm_num)))
  have hdxcov1_diff : DifferentiableAt ℝ (dx (coveringOp₁ eps u s)) z :=
    diffAt_pderiv 1 hcov1_cd2 le_rfl
  have heta_diff := (contDiffAt_ex2EtaCoeff (lam := lam) (mu := mu) (eps := eps) hu hs hA
    hdux).differentiableAt one_ne_zero
  have hdx_K1 : dx (ex2K1 lam mu eps A u s) z =
      A (z 0) * dx (canonicalK₁ u q₁ p₀) z - (1 / 2 : ℝ) * deriv A (z 0) * dxy p₀ z +
        dx (ex2EtaCoeff lam mu eps A u s) z := by
    rw [dx_eq_pderiv, pderiv_congr_of_eventuallyEq hK1_ev,
      pderiv_add ((hA_diff.fun_mul hcan1_diff).fun_sub
        (((differentiableAt_const (1 / 2 : ℝ)).fun_mul hAp_diff).fun_mul hpy_diff)) heta_diff,
      pderiv_sub (hA_diff.fun_mul hcan1_diff)
        (((differentiableAt_const (1 / 2 : ℝ)).fun_mul hAp_diff).fun_mul hpy_diff),
      pderiv_mul hA_diff hcan1_diff,
      pderiv_mul ((differentiableAt_const (1 / 2 : ℝ)).fun_mul hAp_diff) hpy_diff,
      pderiv_const_mul (1 / 2 : ℝ) hAp_diff]
    simp only [← dx_eq_pderiv, dx_ex2Generator, ex2Generator_def, q₁, p₀, dxy_def]; ring
  have hdy_K2 : dy (ex2K2 lam mu eps A u s) z =
      A (z 0) * dy (canonicalK₂ u q₁ p₀) z + (1 / 2 : ℝ) * deriv A (z 0) * dxy p₀ z -
        A (z 0) * dxy (coveringOp₁ eps u s) z := by
    rw [dy_eq_pderiv, pderiv_congr_of_eventuallyEq hK2_ev,
      pderiv_sub ((hA_diff.fun_mul hcan2_diff).fun_add
        (((differentiableAt_const (1 / 2 : ℝ)).fun_mul hAp_diff).fun_mul hpx_diff))
        (hA_diff.fun_mul hdxcov1_diff),
      pderiv_add (hA_diff.fun_mul hcan2_diff)
        (((differentiableAt_const (1 / 2 : ℝ)).fun_mul hAp_diff).fun_mul hpx_diff),
      pderiv_mul hA_diff hcan2_diff,
      pderiv_mul ((differentiableAt_const (1 / 2 : ℝ)).fun_mul hAp_diff) hpx_diff,
      pderiv_const_mul (1 / 2 : ℝ) hAp_diff, pderiv_mul hA_diff hdxcov1_diff]
    simp only [← dy_eq_pderiv, dy_ex2Generator, ex2Generator_def, q₁, p₀,
      (dxy_eq_dy_dx (hp3.of_le (by norm_num))).symm, (dxy_eq_dy_dx hcov1_cd2).symm]; ring
  have hq1_ext := canonicalCL_nonlocalCosym_extDeriv (lam := lam) (mu := mu) (eps := eps)
    hu4 (hq := (contDiffAt_const (c := (1 : ℝ)) : ContDiffAt ℝ 3 q₁ z)) hs
  have hzero_d : DifferentiableAt ℝ (0 : Spacetime → ℝ) z := differentiableAt_const (0 : ℝ)
  have hq1_lhs : extDeriv (canonicalCL u q₁ p₀) z =
      (dx (canonicalK₁ u q₁ p₀) z + dy (canonicalK₂ u q₁ p₀) z) • dtdxdy := by
    rw [canonicalCL_def, show (fun w ↦ dxy q₁ w * p₀ w) = 0 by
      ext w; simp [q₁, dxy_const_eq 1],
      extDeriv_twoForm hzero_d hcan1_diff hcan2_diff,
      show dt (0 : Spacetime → ℝ) z = 0 by rw [dt_eq_pderiv, pderiv_zero], zero_add]
  have hlin_q1 : linMainOp u q₁ z = 0 := linMainOp_ex2Generator (differentiableAt_const (1 : ℝ))
  rw [hq1_lhs, hlin_q1] at hq1_ext
  have hcan_div : dx (canonicalK₁ u q₁ p₀) z + dy (canonicalK₂ u q₁ p₀) z =
      coveringOp₂ lam mu eps u s z + dxy (coveringOp₁ eps u s) z -
        (mu + 2 * eps) * z 0 * mainEqOp u z := by
    have hval := congrArg (fun φ ↦ φ ![basisVec 0, basisVec 1, basisVec 2]) hq1_ext
    simp only [ContinuousAlternatingMap.smul_apply, dtdxdy_basis, smul_eq_mul, mul_one, q₁] at hval
    linarith
  have heta_eq : ex2RemainderEta lam mu eps A u s =
      twoForm 0 (ex2EtaCoeff lam mu eps A u s) 0 := rfl
  rw [ex2NCL_def, heta_eq,
    extDeriv_twoForm hzero_d hK1_diff hK2_diff,
    extDeriv_twoForm hzero_d heta_diff hzero_d,
    show dt (0 : Spacetime → ℝ) z = 0 by rw [dt_eq_pderiv, pderiv_zero],
    show dy (0 : Spacetime → ℝ) z = 0 by rw [dy_eq_pderiv, pderiv_zero], ← add_smul]
  congr 1
  change (0 + dx (ex2K1 lam mu eps A u s) z + dy (ex2K2 lam mu eps A u s) z) =
    A (z 0) * (coveringOp₂ lam mu eps u s z - (mu + 2 * eps) * z 0 * mainEqOp u z) +
      (0 + dx (ex2EtaCoeff lam mu eps A u s) z + 0)
  rw [hdx_K1, hdy_K2]
  linear_combination A (z 0) * hcan_div

/-- The remainder 2-form `ex2RemainderEta` vanishes on any open set `U` where the second covering
equation `coveringOp₂ lam mu eps u s = 0` holds. -/
theorem ex2RemainderEta_eq_zero_of_coveringOp₂ (hU : IsOpen U)
    (hcov₂ : ∀ w ∈ U, coveringOp₂ lam mu eps u s w = 0) :
    ∀ z ∈ U, ex2RemainderEta lam mu eps A u s z = 0 := by
  intro z hz
  have hdx0 : dx (coveringOp₂ lam mu eps u s) z = 0 := by
    rw [dx_eq_pderiv, pderiv_congrOn_of_isOpen hU (g := 0) hcov₂ hz, pderiv_zero]
  rw [ex2RemainderEta_def, twoForm_def]; simp [hcov₂ z hz, hdx0]

/-- **On-shell closedness** of the Example 2 nonlocal conservation 2-form `ex2NCL` on any covering
solution `(u, s)` with `u ∈ C⁵(U)`, `A ∈ C²`, and `\partial_x(\mathcal{D}(u)) \neq 0` on `U`. -/
theorem ex2NCL_extDeriv_eq_zero_of_isCoveringSolutionOn
    (hsol : IsCoveringSolutionOn U lam mu eps u s) (hu5 : ContDiffOn ℝ 5 u U)
    (hA : ∀ z ∈ U, ContDiffAt ℝ 2 A (z 0)) (hdux : ∀ z ∈ U, dx (dxy u) z ≠ 0) :
    ∀ z ∈ U, extDeriv (ex2NCL lam mu eps A u s) z = 0 := by
  rw [isCoveringSolutionOn_iff, isMainEqSolutionOn_iff] at hsol
  rcases hsol with ⟨⟨hU, _, hmain⟩, hs4, hcov⟩
  intro z hz
  have hu_z : ContDiffAt ℝ 5 u z := hu5.contDiffAt (hU.mem_nhds hz)
  have hs_z : ContDiffAt ℝ 3 s z := (hs4.contDiffAt (hU.mem_nhds hz)).of_le (by norm_num)
  have heta_ev : ex2RemainderEta lam mu eps A u s =ᶠ[𝓝 z] 0 := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact ex2RemainderEta_eq_zero_of_coveringOp₂ hU (fun v hv ↦ (hcov v hv).2) w hw
  have hzero_d : DifferentiableAt ℝ (0 : Spacetime → ℝ) z := differentiableAt_const (0 : ℝ)
  have heta_ext0 : extDeriv (ex2RemainderEta lam mu eps A u s) z = 0 := by
    rw [heta_ev.extDeriv_eq, show (0 : Spacetime → Spacetime [⋀^Fin 2]→L[ℝ] ℝ) = twoForm 0 0 0 by
      ext w v; simp [twoForm_def], extDeriv_twoForm hzero_d hzero_d hzero_d]
    simp
  rw [ex2NCL_extDeriv hu_z hs_z (hA z hz) (hdux z hz), (hcov z hz).2, hmain z hz, heta_ext0]; simp

end GreensFormula

/-! ### 4. Genuine-Carrier Erratum Counterexamples -/

section Counterexamples

private lemma pderiv_spSum_pow (c : ℝ) (k : ℕ) :
    dt (fun z : Spacetime ↦ c * (z 1 + z 2) ^ k) = 0 ∧
      dx (fun z : Spacetime ↦ c * (z 1 + z 2) ^ k) =
        (fun z ↦ c * k * (z 1 + z 2) ^ (k - 1)) ∧
      dy (fun z : Spacetime ↦ c * (z 1 + z 2) ^ k) =
        (fun z ↦ c * k * (z 1 + z 2) ^ (k - 1)) := by
  let L : Spacetime →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1 +
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2
  have hsum : ∀ z : Spacetime, HasFDerivAt (fun w : Spacetime ↦ w 1 + w 2) L z :=
    fun z ↦ L.hasFDerivAt
  have hpow : ∀ z : Spacetime, HasFDerivAt (c • fun w : Spacetime ↦ (w 1 + w 2) ^ k)
      (c • (k • (z 1 + z 2) ^ (k - 1)) • L) z :=
    fun z ↦ ((hsum z).pow k).const_smul c
  have hpow_eq : (fun z : Spacetime ↦ c * (z 1 + z 2) ^ k) =
      c • fun w : Spacetime ↦ (w 1 + w 2) ^ k := rfl
  refine ⟨?_, ?_, ?_⟩
  · ext z; rw [dt_eq_pderiv, pderiv_def, hpow_eq, (hpow z).fderiv]; simp [L, basisVec_apply]
  · ext z; rw [dx_eq_pderiv, pderiv_def, hpow_eq, (hpow z).fderiv]
    simp [L, basisVec_apply, mul_assoc]
  · ext z; rw [dy_eq_pderiv, pderiv_def, hpow_eq, (hpow z).fderiv]
    simp [L, basisVec_apply, mul_assoc]

private lemma pderiv_t_spSum_pow (c : ℝ) (k : ℕ) (z : Spacetime) :
    dt (fun w : Spacetime ↦ c * w 0 * (w 1 + w 2) ^ k) z = c * (z 1 + z 2) ^ k ∧
      dx (fun w : Spacetime ↦ c * w 0 * (w 1 + w 2) ^ k) z =
        c * k * z 0 * (z 1 + z 2) ^ (k - 1) ∧
      dy (fun w : Spacetime ↦ c * w 0 * (w 1 + w 2) ^ k) z =
        c * k * z 0 * (z 1 + z 2) ^ (k - 1) := by
  have hz0 := differentiableAt_coord 0 z
  have hpk : DifferentiableAt ℝ (fun w : Spacetime ↦ 1 * (w 1 + w 2) ^ k) z :=
    (differentiableAt_const 1).fun_mul
      (((differentiableAt_coord 1 z).fun_add (differentiableAt_coord 2 z)).pow k)
  have heq : (fun w : Spacetime ↦ c * w 0 * (w 1 + w 2) ^ k) =
      fun w ↦ (c * w 0) * (1 * (w 1 + w 2) ^ k) := by ext w; ring
  rcases pderiv_spSum_pow 1 k with ⟨hdt, hdx, hdy⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [heq, dt_eq_pderiv, pderiv_mul ((differentiableAt_const c).fun_mul hz0) hpk,
      pderiv_const_mul c hz0, pderiv_coord, ← dt_eq_pderiv, hdt]; simp
  · rw [heq, dx_eq_pderiv, pderiv_mul ((differentiableAt_const c).fun_mul hz0) hpk,
      pderiv_const_mul c hz0, pderiv_coord, ← dx_eq_pderiv, hdx]; norm_num; ring
  · rw [heq, dy_eq_pderiv, pderiv_mul ((differentiableAt_const c).fun_mul hz0) hpk,
      pderiv_const_mul c hz0, pderiv_coord, ← dy_eq_pderiv, hdy]; norm_num; ring

private lemma pderiv_y_spSum (c : ℝ) (z : Spacetime) :
    dt (fun w : Spacetime ↦ c * w 2 * (w 1 + w 2)) z = 0 ∧
      dx (fun w : Spacetime ↦ c * w 2 * (w 1 + w 2)) z = c * z 2 ∧
      dy (fun w : Spacetime ↦ c * w 2 * (w 1 + w 2)) z = c * z 1 + 2 * c * z 2 := by
  have hz1 := differentiableAt_coord 1 z; have hz2 := differentiableAt_coord 2 z
  have hcz2 := (differentiableAt_const c).fun_mul hz2
  refine ⟨?_, ?_, ?_⟩
  · rw [dt_eq_pderiv, pderiv_mul hcz2 (hz1.fun_add hz2), pderiv_const_mul c hz2,
      pderiv_add hz1 hz2, pderiv_coord, pderiv_coord]; norm_num
  · rw [dx_eq_pderiv, pderiv_mul hcz2 (hz1.fun_add hz2), pderiv_const_mul c hz2,
      pderiv_add hz1 hz2, pderiv_coord, pderiv_coord]; norm_num
  · rw [dy_eq_pderiv, pderiv_mul hcz2 (hz1.fun_add hz2), pderiv_const_mul c hz2,
      pderiv_add hz1 hz2, pderiv_coord, pderiv_coord]; norm_num; ring

private lemma extDeriv_perturbed_ex2NCL {U : Set Spacetime} {lam mu eps : ℝ} {A : ℝ → ℝ}
    {u s δ : Spacetime → ℝ} {φ : Spacetime → Spacetime [⋀^Fin 2]→L[ℝ] ℝ} {z : Spacetime}
    (hsol : IsCoveringSolutionOn U lam mu eps u s) (hu5 : ContDiffOn ℝ 5 u U)
    (hA : ∀ w ∈ U, ContDiffAt ℝ 2 A (w 0)) (hdux : ∀ w ∈ U, dx (dxy u) w ≠ 0) (hz : z ∈ U)
    (hev : φ =ᶠ[𝓝 z] fun w ↦ ex2NCL lam mu eps A u s w + twoForm 0 δ 0 w)
    (hδ : DifferentiableAt ℝ δ z) :
    extDeriv φ z = (dx δ z) • dtdxdy := by
  have hU : IsOpen U := (isMainEqSolutionOn_iff.mp (isCoveringSolutionOn_iff.mp hsol).1).1
  have hs3 : ContDiffAt ℝ 3 s z :=
    (((isCoveringSolutionOn_iff.mp hsol).2.1).contDiffAt (hU.mem_nhds hz)).of_le (by norm_num)
  rcases ex2K1_K2_ev_and_diff (lam := lam) (mu := mu) (eps := eps)
    (hu5.contDiffAt (hU.mem_nhds hz)) hs3 (hA z hz) (hdux z hz) with ⟨_, _, hK1d, hK2d⟩
  have hzero_d : DifferentiableAt ℝ (0 : Spacetime → ℝ) z := differentiableAt_const (0 : ℝ)
  have hex2_d : DifferentiableAt ℝ (ex2NCL lam mu eps A u s) z :=
    differentiableAt_twoForm hzero_d hK1d hK2d
  have hδ_d : DifferentiableAt ℝ (twoForm 0 δ 0) z :=
    differentiableAt_twoForm hzero_d hδ hzero_d
  rw [hev.extDeriv_eq, extDeriv_fun_add hex2_d hδ_d,
    ex2NCL_extDeriv_eq_zero_of_isCoveringSolutionOn hsol hu5 hA hdux z hz, zero_add,
    extDeriv_twoForm hzero_d hδ hzero_d,
    show dt (0 : Spacetime → ℝ) z = 0 by rw [dt_eq_pderiv, pderiv_zero],
    show dy (0 : Spacetime → ℝ) z = 0 by rw [dy_eq_pderiv, pderiv_zero], zero_add, add_zero]

private lemma twoForm_zero_add_zero {K K' K₂ δ : Spacetime → ℝ} {z : Spacetime}
    (hK : K' z = K z + δ z) :
    twoForm 0 K' K₂ z = twoForm 0 K K₂ z + twoForm 0 δ 0 z := by
  ext v; simp [twoForm_def, hK, add_smul]; abel

private lemma smul_dtdxdy_ne_zero {c : ℝ} (hc : c ≠ 0) : c • dtdxdy ≠ 0 := by
  intro h0
  have h1 := congrArg (fun ψ ↦ ψ ![basisVec 0, basisVec 1, basisVec 2]) h0
  simp [hc] at h1

/-- Cubic Euler solution `u(t, x, y) = (x + y)^3` used to test the printed `M_{4,3}` signs. -/
def ex2CubicU (z : Spacetime) : ℝ := (z 1 + z 2) ^ 3

theorem ex2CubicU_def (z : Spacetime) : ex2CubicU z = (z 1 + z 2) ^ 3 := rfl

/-- Covering partner `s(t, x, y) = 4 t (x + y)^3 + y (x + y)` solving the covering system over
`ex2CubicU` for `(\lambda, \mu, \varepsilon) = (0, 0, 1)`. -/
def ex2CubicS (z : Spacetime) : ℝ := z 0 * (4 * (z 1 + z 2) ^ 3) + z 2 * (z 1 + z 2)

theorem ex2CubicS_def (z : Spacetime) :
    ex2CubicS z = z 0 * (4 * (z 1 + z 2) ^ 3) + z 2 * (z 1 + z 2) := rfl

/-- **Counterexample to the printed `M_{4,3}` signs**: `(ex2CubicU, ex2CubicS)` is a global `C^∞`
covering solution on `Set.univ` for `(\lambda, \mu, \varepsilon) = (0, 0, 1)` with
`\partial_x(\mathcal{D}(u)) = 6 \neq 0` everywhere, yet `printedEx2NCL` has nonzero exterior
derivative `dtdxdy` at `![0, 1, 1]`. -/
theorem printedEx2NCL_not_closed_on_covering :
    IsCoveringSolutionOn Set.univ 0 0 1 ex2CubicU ex2CubicS ∧
      ContDiff ℝ 5 ex2CubicU ∧
      (∀ z : Spacetime, dx (dxy ex2CubicU) z = 6) ∧
      extDeriv (printedEx2NCL 0 0 1 (fun t ↦ t) ex2CubicU ex2CubicS) ![0, 1, 1] = dtdxdy ∧
      extDeriv (printedEx2NCL 0 0 1 (fun t ↦ t) ex2CubicU ex2CubicS) ![0, 1, 1] ≠ 0 := by
  have hu_eq : ex2CubicU = fun z : Spacetime ↦ (1 : ℝ) * (z 1 + z 2) ^ 3 := by
    ext z; simp [ex2CubicU_def]
  have hu_dt : dt ex2CubicU = 0 := by rw [hu_eq, (pderiv_spSum_pow 1 3).1]
  have hu_dx : dx ex2CubicU = fun z ↦ 3 * (z 1 + z 2) ^ 2 := by
    rw [hu_eq, (pderiv_spSum_pow 1 3).2.1]; ext z; norm_num
  have hu_dy : dy ex2CubicU = fun z ↦ 3 * (z 1 + z 2) ^ 2 := by
    rw [hu_eq, (pderiv_spSum_pow 1 3).2.2]; ext z; norm_num
  have hu_dxy : dxy ex2CubicU = fun z ↦ 6 * (z 1 + z 2) := by
    rw [dxy_def, hu_dy, (pderiv_spSum_pow 3 2).2.1]; ext z; ring
  have hu_dux : dx (dxy ex2CubicU) = fun _ ↦ 6 := by
    rw [show dxy ex2CubicU = fun z ↦ 6 * (z 1 + z 2) ^ 1 by rw [hu_dxy]; ext z; ring,
      (pderiv_spSum_pow 6 1).2.1]; ext z; norm_num
  have hu_duy : dy (dxy ex2CubicU) = fun _ ↦ 6 := by
    rw [show dxy ex2CubicU = fun z ↦ 6 * (z 1 + z 2) ^ 1 by rw [hu_dxy]; ext z; ring,
      (pderiv_spSum_pow 6 1).2.2]; ext z; norm_num
  have hu_dxy_dx : dxy (dx ex2CubicU) = fun _ ↦ 6 := by
    rw [dxy_def, hu_dx, show dy (fun z : Spacetime ↦ 3 * (z 1 + z 2) ^ 2) =
        fun z ↦ 6 * (z 1 + z 2) ^ 1 by rw [(pderiv_spSum_pow 3 2).2.2]; ext z; ring,
      (pderiv_spSum_pow 6 1).2.1]; ext z; norm_num
  have hu_dxy_dy : dxy (dy ex2CubicU) = fun _ ↦ 6 := by rw [hu_dy, ← hu_dx, hu_dxy_dx]
  have hu_cd : ∀ {n : ℕ∞ω}, ContDiff ℝ n ex2CubicU := fun {n} ↦
    ((contDiff_coord 1).add (contDiff_coord 2)).pow 3
  have hs_eq : ex2CubicS = fun w : Spacetime ↦
      4 * w 0 * (w 1 + w 2) ^ 3 + 1 * w 2 * (w 1 + w 2) := by ext w; simp [ex2CubicS_def]; ring
  have hs_cd : ContDiffOn ℝ 4 ex2CubicS Set.univ := by
    rw [hs_eq]
    exact (((contDiff_const.mul (contDiff_coord 0)).mul
      (((contDiff_coord 1).add (contDiff_coord 2)).pow 3)).add
      ((contDiff_const.mul (contDiff_coord 2)).mul
        ((contDiff_coord 1).add (contDiff_coord 2)))).contDiffOn
  have hs_pderiv : ∀ z : Spacetime, dt ex2CubicS z = 4 * (z 1 + z 2) ^ 3 ∧
      dx ex2CubicS z = 12 * z 0 * (z 1 + z 2) ^ 2 + z 2 ∧
      dy ex2CubicS z = 12 * z 0 * (z 1 + z 2) ^ 2 + z 1 + 2 * z 2 := fun z ↦ by
    have hd1 : DifferentiableAt ℝ (fun w : Spacetime ↦ 4 * w 0 * (w 1 + w 2) ^ 3) z :=
      ((differentiableAt_const 4).fun_mul (differentiableAt_coord 0 z)).fun_mul
        (((differentiableAt_coord 1 z).fun_add (differentiableAt_coord 2 z)).pow 3)
    have hd2 : DifferentiableAt ℝ (fun w : Spacetime ↦ 1 * w 2 * (w 1 + w 2)) z :=
      ((differentiableAt_const 1).fun_mul (differentiableAt_coord 2 z)).fun_mul
        ((differentiableAt_coord 1 z).fun_add (differentiableAt_coord 2 z))
    rcases pderiv_t_spSum_pow 4 3 z with ⟨ht1, hx1, hy1⟩
    rcases pderiv_y_spSum 1 z with ⟨ht2, hx2, hy2⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hs_eq, dt_eq_pderiv, pderiv_add hd1 hd2, ← dt_eq_pderiv, ← dt_eq_pderiv, ht1, ht2]; ring
    · rw [hs_eq, dx_eq_pderiv, pderiv_add hd1 hd2, ← dx_eq_pderiv, ← dx_eq_pderiv, hx1, hx2]; ring
    · rw [hs_eq, dy_eq_pderiv, pderiv_add hd1 hd2, ← dy_eq_pderiv, ← dy_eq_pderiv, hy1, hy2]; ring
  have hcov_sol : IsCoveringSolutionOn Set.univ 0 0 1 ex2CubicU ex2CubicS := by
    rw [isCoveringSolutionOn_iff, isMainEqSolutionOn_iff]
    refine ⟨⟨isOpen_univ, hu_cd.contDiffOn, fun z _ ↦ ?_⟩, hs_cd, fun z _ ↦ ⟨?_, ?_⟩⟩
    · rw [mainEqOp_def, hu_dt, dxy_zero_eq, jacobi_def, hu_dx, hu_dy, hu_dux, hu_duy]; dsimp; ring
    · rw [coveringOp₁_def, jacobi_def, eulerScale_def, (hs_pderiv z).1, (hs_pderiv z).2.1,
        (hs_pderiv z).2.2, hu_dx, hu_dy, ex2CubicU_def]; dsimp; ring
    · rw [coveringOp₂_def, jacobi_def, eulerScale_def, (hs_pderiv z).2.1, (hs_pderiv z).2.2,
        hu_dux, hu_duy, hu_dxy]; dsimp; ring
  let δK₁ : Spacetime → ℝ := fun z ↦ 1 * (z 1 + z 2) ^ 1 + (-6) * z 0 * (z 1 + z 2) ^ 2
  have hev_form : printedEx2NCL 0 0 1 (fun t ↦ t) ex2CubicU ex2CubicS =ᶠ[𝓝 ![0, 1, 1]]
      fun z ↦ ex2NCL 0 0 1 (fun t ↦ t) ex2CubicU ex2CubicS z + twoForm 0 δK₁ 0 z := by
    filter_upwards [Filter.univ_mem] with z _
    rw [printedEx2NCL_def, ex2NCL_def]
    refine twoForm_zero_add_zero ?_
    have hd_id : deriv (fun t : ℝ ↦ t) (z 0) = 1 := deriv_id (z 0)
    rw [printedEx2K1_def, ex2K1_def, ex2M4_def, printedEx2M43_def, ex2M43_def, hd_id,
      hu_dxy_dx, hu_dxy_dy, hu_dxy, hu_dy]
    dsimp [δK₁]; ring
  have hδ1 : DifferentiableAt ℝ (fun w : Spacetime ↦ 1 * (w 1 + w 2) ^ 1) ![0, 1, 1] :=
    (differentiableAt_const (1 : ℝ)).fun_mul
      (((differentiableAt_coord 1 ![0, 1, 1]).fun_add
        (differentiableAt_coord 2 ![0, 1, 1])).pow 1)
  have hδ2 : DifferentiableAt ℝ (fun w : Spacetime ↦ (-6) * w 0 * (w 1 + w 2) ^ 2) ![0, 1, 1] :=
    (((differentiableAt_const (-6 : ℝ)).fun_mul
      (differentiableAt_coord 0 ![0, 1, 1])).fun_mul
      (((differentiableAt_coord 1 ![0, 1, 1]).fun_add
        (differentiableAt_coord 2 ![0, 1, 1])).pow 2))
  have hdx_δ : dx δK₁ ![0, 1, 1] = 1 := by
    change pderiv 1 (fun w ↦ 1 * (w 1 + w 2) ^ 1 + (-6) * w 0 * (w 1 + w 2) ^ 2) ![0, 1, 1] = 1
    rw [pderiv_add hδ1 hδ2, ← dx_eq_pderiv, ← dx_eq_pderiv,
      (pderiv_spSum_pow 1 1).2.1, (pderiv_t_spSum_pow (-6) 2 ![0, 1, 1]).2.1]
    norm_num
  have hext_print :
      extDeriv (printedEx2NCL 0 0 1 (fun t ↦ t) ex2CubicU ex2CubicS) ![0, 1, 1] = dtdxdy := by
    rw [extDeriv_perturbed_ex2NCL hcov_sol hu_cd.contDiffOn
      (fun _ _ ↦ contDiff_id.contDiffAt) (fun z _ ↦ by rw [hu_dux]; norm_num)
      (mem_univ ![0, 1, 1]) hev_form (hδ1.fun_add hδ2), hdx_δ, one_smul]
  exact ⟨hcov_sol, hu_cd, fun z ↦ by rw [hu_dux], hext_print,
    by rw [hext_print, ← one_smul ℝ dtdxdy]; exact smul_dtdxdy_ne_zero one_ne_zero⟩

/-- Quartic Euler solution `u₄(t, x, y) = (x + y)^4` with nonvanishing fourth derivative
`\mathcal{D}(u_{xx}) = 24`. -/
def ex2QuarticU (z : Spacetime) : ℝ := (z 1 + z 2) ^ 4

theorem ex2QuarticU_def (z : Spacetime) : ex2QuarticU z = (z 1 + z 2) ^ 4 := rfl

/-- Variant of `ex2NCL` omitting the `-u_y \mathcal{D}(u_{xx}) \mathcal{D}(u_x)^{-2}` term in
`M_{4,1}` (corresponding to dropping the garbled `L(u_{xx})` term). -/
def ex2NCLDroppedM41 (lam mu eps : ℝ) (A : ℝ → ℝ) (u s : Spacetime → ℝ) :
    Spacetime → Spacetime [⋀^Fin 2]→L[ℝ] ℝ :=
  twoForm 0
    (fun z ↦ ex2K1 lam mu eps A u s z +
      lam * A (z 0) * dy u z * dxy (dx (dx u)) z / (dxy (dx u) z) ^ 2)
    (ex2K2 lam mu eps A u s)

theorem ex2NCLDroppedM41_def (lam mu eps : ℝ) (A : ℝ → ℝ) (u s : Spacetime → ℝ) :
    ex2NCLDroppedM41 lam mu eps A u s =
      twoForm 0
        (fun z ↦ ex2K1 lam mu eps A u s z +
          lam * A (z 0) * dy u z * dxy (dx (dx u)) z / (dxy (dx u) z) ^ 2)
        (ex2K2 lam mu eps A u s) := rfl

/-- Variant of `ex2NCL` omitting the `-u_y \mathcal{D}(u) \mathcal{D}(u_{xx}) \mathcal{D}(u_x)^{-2}`
term in `M_{4,2}` (corresponding to dropping the garbled `D(u_xx)` term). -/
def ex2NCLDroppedM42 (lam mu eps : ℝ) (A : ℝ → ℝ) (u s : Spacetime → ℝ) :
    Spacetime → Spacetime [⋀^Fin 2]→L[ℝ] ℝ :=
  twoForm 0
    (fun z ↦ ex2K1 lam mu eps A u s z +
      mu * A (z 0) * dy u z * dxy u z * dxy (dx (dx u)) z / (dxy (dx u) z) ^ 2)
    (ex2K2 lam mu eps A u s)

theorem ex2NCLDroppedM42_def (lam mu eps : ℝ) (A : ℝ → ℝ) (u s : Spacetime → ℝ) :
    ex2NCLDroppedM42 lam mu eps A u s =
      twoForm 0
        (fun z ↦ ex2K1 lam mu eps A u s z +
          mu * A (z 0) * dy u z * dxy u z * dxy (dx (dx u)) z / (dxy (dx u) z) ^ 2)
        (ex2K2 lam mu eps A u s) := rfl

private lemma quartic_jet_identities :
    dt ex2QuarticU = 0 ∧
      dx ex2QuarticU = (fun z ↦ 4 * (z 1 + z 2) ^ 3) ∧
      dy ex2QuarticU = (fun z ↦ 4 * (z 1 + z 2) ^ 3) ∧
      dx (dx ex2QuarticU) = (fun z ↦ 12 * (z 1 + z 2) ^ 2) ∧
      dxy ex2QuarticU = (fun z ↦ 12 * (z 1 + z 2) ^ 2) ∧
      dx (dxy ex2QuarticU) = (fun z ↦ 24 * (z 1 + z 2)) ∧
      dy (dxy ex2QuarticU) = (fun z ↦ 24 * (z 1 + z 2)) ∧
      dxy (dx ex2QuarticU) = (fun z ↦ 24 * (z 1 + z 2)) ∧
      dxy (dx (dx ex2QuarticU)) = (fun _ ↦ 24) := by
  have hu_eq : ex2QuarticU = fun z : Spacetime ↦ (1 : ℝ) * (z 1 + z 2) ^ 4 := by
    ext z; simp [ex2QuarticU_def]
  have hdt : dt ex2QuarticU = 0 := by rw [hu_eq, (pderiv_spSum_pow 1 4).1]
  have hdx : dx ex2QuarticU = fun z ↦ 4 * (z 1 + z 2) ^ 3 := by
    rw [hu_eq, (pderiv_spSum_pow 1 4).2.1]; ext z; norm_num
  have hdy : dy ex2QuarticU = fun z ↦ 4 * (z 1 + z 2) ^ 3 := by
    rw [hu_eq, (pderiv_spSum_pow 1 4).2.2]; ext z; norm_num
  have hdxx : dx (dx ex2QuarticU) = fun z ↦ 12 * (z 1 + z 2) ^ 2 := by
    rw [hdx, (pderiv_spSum_pow 4 3).2.1]; ext z; ring
  have hdxy : dxy ex2QuarticU = fun z ↦ 12 * (z 1 + z 2) ^ 2 := by
    rw [dxy_def, hdy, (pderiv_spSum_pow 4 3).2.1]; ext z; ring
  have hdux : dx (dxy ex2QuarticU) = fun z ↦ 24 * (z 1 + z 2) := by
    rw [hdxy, (pderiv_spSum_pow 12 2).2.1]; ext z; ring
  have hduy : dy (dxy ex2QuarticU) = fun z ↦ 24 * (z 1 + z 2) := by
    rw [hdxy, (pderiv_spSum_pow 12 2).2.2]; ext z; ring
  have hdxy_dx : dxy (dx ex2QuarticU) = fun z ↦ 24 * (z 1 + z 2) := by
    rw [dxy_def, hdx, show dy (fun z : Spacetime ↦ 4 * (z 1 + z 2) ^ 3) =
        fun z ↦ 12 * (z 1 + z 2) ^ 2 by rw [(pderiv_spSum_pow 4 3).2.2]; ext z; ring,
      (pderiv_spSum_pow 12 2).2.1]; ext z; ring
  have hduxx : dxy (dx (dx ex2QuarticU)) = fun _ ↦ 24 := by
    rw [dxy_def, hdxx, show dy (fun z : Spacetime ↦ 12 * (z 1 + z 2) ^ 2) =
        fun z ↦ 24 * (z 1 + z 2) ^ 1 by rw [(pderiv_spSum_pow 12 2).2.2]; ext z; ring,
      (pderiv_spSum_pow 24 1).2.1]; ext z; norm_num
  exact ⟨hdt, hdx, hdy, hdxx, hdxy, hdux, hduy, hdxy_dx, hduxx⟩

/-- **Counterexample to omitting `\mathcal{D}(u_{xx})` in `M_{4,2}`**: on the open half-space
`U = \{z \mid 0 < x + y\}`, `(ex2QuarticU, 2 t (x + y)^4 + \frac{1}{2} y (x + y))` solves the
covering system for `(\lambda, \mu, \varepsilon) = (0, 1, 0)` with
`\mathcal{D}(u_{xx}) = 24 \neq 0`, while `ex2NCLDroppedM42` fails to be closed at `![1, 1, 1]`. -/
theorem ex2M42_dropped_duxx_fails_on_quartic :
    let U : Set Spacetime := {z | 0 < z 1 + z 2}
    let s₄ : Spacetime → ℝ := fun z ↦ 2 * z 0 * (z 1 + z 2) ^ 4 + (1 / 2 : ℝ) * z 2 * (z 1 + z 2)
    IsCoveringSolutionOn U 0 1 0 ex2QuarticU s₄ ∧
      dxy (dx (dx ex2QuarticU)) ![1, 1, 1] = 24 ∧
      (∀ z ∈ U, dx (dxy ex2QuarticU) z ≠ 0) ∧
      extDeriv (ex2NCLDroppedM42 0 1 0 (fun _ ↦ 1) ex2QuarticU s₄) ![1, 1, 1] =
        (24 : ℝ) • dtdxdy ∧
      extDeriv (ex2NCLDroppedM42 0 1 0 (fun _ ↦ 1) ex2QuarticU s₄) ![1, 1, 1] ≠ 0 := by
  intro U s₄
  rcases quartic_jet_identities with ⟨hdt, hdx, hdy, _, hdxy, hdux, hduy, hdxy_dx, hduxx⟩
  have hU : IsOpen U := isOpen_lt continuous_const ((continuous_coord 1).add (continuous_coord 2))
  have hz111 : (![1, 1, 1] : Spacetime) ∈ U := by change (0 : ℝ) < 1 + 1; norm_num
  have hu_cd : ∀ {n : ℕ∞ω}, ContDiff ℝ n ex2QuarticU := fun {n} ↦
    ((contDiff_coord 1).add (contDiff_coord 2)).pow 4
  have hs_cd : ContDiff ℝ 4 s₄ :=
    ((contDiff_const.mul (contDiff_coord 0)).mul
      (((contDiff_coord 1).add (contDiff_coord 2)).pow 4)).add
      ((contDiff_const.mul (contDiff_coord 2)).mul ((contDiff_coord 1).add (contDiff_coord 2)))
  have hs_pderiv : ∀ z : Spacetime, dt s₄ z = 2 * (z 1 + z 2) ^ 4 ∧
      dx s₄ z = 8 * z 0 * (z 1 + z 2) ^ 3 + (1 / 2 : ℝ) * z 2 ∧
      dy s₄ z = 8 * z 0 * (z 1 + z 2) ^ 3 + (1 / 2 : ℝ) * z 1 + z 2 := fun z ↦ by
    have hd1 : DifferentiableAt ℝ (fun w : Spacetime ↦ 2 * w 0 * (w 1 + w 2) ^ 4) z :=
      ((differentiableAt_const (2 : ℝ)).fun_mul (differentiableAt_coord 0 z)).fun_mul
        (((differentiableAt_coord 1 z).fun_add (differentiableAt_coord 2 z)).pow 4)
    have hd2 : DifferentiableAt ℝ (fun w : Spacetime ↦ (1 / 2 : ℝ) * w 2 * (w 1 + w 2)) z :=
      ((differentiableAt_const (1 / 2 : ℝ)).fun_mul (differentiableAt_coord 2 z)).fun_mul
        ((differentiableAt_coord 1 z).fun_add (differentiableAt_coord 2 z))
    rcases pderiv_t_spSum_pow 2 4 z with ⟨ht1, hx1, hy1⟩
    rcases pderiv_y_spSum (1 / 2) z with ⟨ht2, hx2, hy2⟩
    refine ⟨?_, ?_, ?_⟩
    · change dt (fun w ↦ 2 * w 0 * (w 1 + w 2) ^ 4 + (1 / 2) * w 2 * (w 1 + w 2)) z = _
      rw [dt_eq_pderiv, pderiv_add hd1 hd2, ← dt_eq_pderiv, ← dt_eq_pderiv, ht1, ht2]; ring
    · change dx (fun w ↦ 2 * w 0 * (w 1 + w 2) ^ 4 + (1 / 2) * w 2 * (w 1 + w 2)) z = _
      rw [dx_eq_pderiv, pderiv_add hd1 hd2, ← dx_eq_pderiv, ← dx_eq_pderiv, hx1, hx2]; ring
    · change dy (fun w ↦ 2 * w 0 * (w 1 + w 2) ^ 4 + (1 / 2) * w 2 * (w 1 + w 2)) z = _
      rw [dy_eq_pderiv, pderiv_add hd1 hd2, ← dy_eq_pderiv, ← dy_eq_pderiv, hy1, hy2]; ring
  have hdux_ne : ∀ z ∈ U, dx (dxy ex2QuarticU) z ≠ 0 := fun z hz ↦ by
    rw [hdux]; exact mul_ne_zero (by norm_num) (ne_of_gt hz)
  have hcov : IsCoveringSolutionOn U 0 1 0 ex2QuarticU s₄ := by
    rw [isCoveringSolutionOn_iff, isMainEqSolutionOn_iff]
    refine ⟨⟨hU, hu_cd.contDiffOn, fun z _ ↦ ?_⟩, hs_cd.contDiffOn, fun z _ ↦ ⟨?_, ?_⟩⟩
    · rw [mainEqOp_def, hdt, dxy_zero_eq, jacobi_def, hdx, hdy, hdux, hduy]; dsimp; ring
    · rw [coveringOp₁_def, jacobi_def, (hs_pderiv z).1, (hs_pderiv z).2.1, (hs_pderiv z).2.2,
        hdx, hdy]; dsimp; ring
    · rw [coveringOp₂_def, jacobi_def, (hs_pderiv z).2.1, (hs_pderiv z).2.2, hdux, hduy, hdxy]
      dsimp; ring
  let δ₄₂ : Spacetime → ℝ := fun z ↦ 2 * (z 1 + z 2) ^ 3
  have hev_form : ex2NCLDroppedM42 0 1 0 (fun _ ↦ 1) ex2QuarticU s₄ =ᶠ[𝓝 ![1, 1, 1]]
      fun z ↦ ex2NCL 0 1 0 (fun _ ↦ 1) ex2QuarticU s₄ z + twoForm 0 δ₄₂ 0 z := by
    filter_upwards [hU.mem_nhds hz111] with z hz
    have hsum_ne : z 1 + z 2 ≠ 0 := ne_of_gt hz
    rw [ex2NCLDroppedM42_def, ex2NCL_def]
    refine twoForm_zero_add_zero ?_
    rw [hdy, hdxy, hduxx, hdxy_dx]
    dsimp [δ₄₂]; field_simp [hsum_ne]; ring
  have hδ_diff : DifferentiableAt ℝ δ₄₂ ![1, 1, 1] :=
    (differentiableAt_const 2).fun_mul
      (((differentiableAt_coord 1 _).fun_add (differentiableAt_coord 2 _)).pow 3)
  have hdx_δ : dx δ₄₂ ![1, 1, 1] = 24 := by
    change dx (fun z : Spacetime ↦ 2 * (z 1 + z 2) ^ 3) ![1, 1, 1] = 24
    rw [(pderiv_spSum_pow 2 3).2.1]; norm_num
  have hext_eq : extDeriv (ex2NCLDroppedM42 0 1 0 (fun _ ↦ 1) ex2QuarticU s₄) ![1, 1, 1] =
      (24 : ℝ) • dtdxdy := by
    rw [extDeriv_perturbed_ex2NCL hcov hu_cd.contDiffOn
      (fun _ _ ↦ contDiffAt_const (c := (1 : ℝ))) hdux_ne hz111 hev_form hδ_diff, hdx_δ]
  exact ⟨hcov, by rw [hduxx], hdux_ne, hext_eq,
    by rw [hext_eq]; exact smul_dtdxdy_ne_zero (by norm_num)⟩

/-- **Counterexample to omitting `\mathcal{D}(u_{xx})` in `M_{4,1}`**: on the open half-space
`U = \{z \mid 0 < x + y\}`, `(ex2QuarticU, \frac{1}{6} t (x + y)^2 + \frac{y}{24(x + y)})` solves
the covering system for `(\lambda, \mu, \varepsilon) = (1, 0, 0)` with
`\mathcal{D}(u_{xx}) = 24 \neq 0`, while `ex2NCLDroppedM41` fails to be closed at `![1, 1, 1]`. -/
theorem ex2M41_dropped_duxx_fails_on_quartic :
    let U : Set Spacetime := {z | 0 < z 1 + z 2}
    let s₄ : Spacetime → ℝ :=
      fun z ↦ (1 / 6 : ℝ) * z 0 * (z 1 + z 2) ^ 2 + z 2 / (24 * (z 1 + z 2))
    IsCoveringSolutionOn U 1 0 0 ex2QuarticU s₄ ∧
      dxy (dx (dx ex2QuarticU)) ![1, 1, 1] = 24 ∧
      (∀ z ∈ U, dx (dxy ex2QuarticU) z ≠ 0) ∧
      extDeriv (ex2NCLDroppedM41 1 0 0 (fun _ ↦ 1) ex2QuarticU s₄) ![1, 1, 1] =
        (1 / 6 : ℝ) • dtdxdy ∧
      extDeriv (ex2NCLDroppedM41 1 0 0 (fun _ ↦ 1) ex2QuarticU s₄) ![1, 1, 1] ≠ 0 := by
  intro U s₄
  rcases quartic_jet_identities with ⟨hdt, hdx, hdy, _, hdxy, hdux, hduy, hdxy_dx, hduxx⟩
  have hU : IsOpen U := isOpen_lt continuous_const ((continuous_coord 1).add (continuous_coord 2))
  have hz111 : (![1, 1, 1] : Spacetime) ∈ U := by change (0 : ℝ) < 1 + 1; norm_num
  have hu_cd : ∀ {n : ℕ∞ω}, ContDiff ℝ n ex2QuarticU := fun {n} ↦
    ((contDiff_coord 1).add (contDiff_coord 2)).pow 4
  have hden_ne : ∀ z ∈ U, 24 * (z 1 + z 2) ≠ 0 := fun z hz ↦
    mul_ne_zero (by norm_num) (ne_of_gt hz)
  have hs_cd : ContDiffOn ℝ 4 s₄ U := fun z hz ↦
    (((contDiffAt_const.mul (contDiffAt_coord 0 z)).mul
      (((contDiffAt_coord 1 z).add (contDiffAt_coord 2 z)).pow 2)).add
      ((contDiffAt_coord 2 z).div
        (contDiffAt_const.mul ((contDiffAt_coord 1 z).add (contDiffAt_coord 2 z)))
        (hden_ne z hz))).contDiffWithinAt
  have hs_pderiv : ∀ z ∈ U, dt s₄ z = (1 / 6 : ℝ) * (z 1 + z 2) ^ 2 ∧
      dx s₄ z = (1 / 3 : ℝ) * z 0 * (z 1 + z 2) - 24 * z 2 / (24 * (z 1 + z 2)) ^ 2 ∧
      dy s₄ z = (1 / 3 : ℝ) * z 0 * (z 1 + z 2) + 24 * z 1 / (24 * (z 1 + z 2)) ^ 2 :=
    fun z hz ↦ by
      have hz1 := differentiableAt_coord 1 z; have hz2 := differentiableAt_coord 2 z
      have hden := (differentiableAt_const (24 : ℝ)).fun_mul (hz1.fun_add hz2)
      have hd1 : DifferentiableAt ℝ
          (fun w : Spacetime ↦ (1 / 6 : ℝ) * w 0 * (w 1 + w 2) ^ 2) z :=
        ((differentiableAt_const (1 / 6 : ℝ)).fun_mul
          (differentiableAt_coord 0 z)).fun_mul ((hz1.fun_add hz2).pow 2)
      have hd2 : DifferentiableAt ℝ (fun w : Spacetime ↦ w 2 / (24 * (w 1 + w 2))) z :=
        (show (fun w : Spacetime ↦ w 2 / (24 * (w 1 + w 2))) =
          fun w ↦ w 2 * (24 * (w 1 + w 2))⁻¹ by ext w; exact div_eq_mul_inv _ _) ▸
          hz2.fun_mul (hden.fun_inv (hden_ne z hz))
      rcases pderiv_t_spSum_pow (1 / 6) 2 z with ⟨ht1, hx1, hy1⟩
      refine ⟨?_, ?_, ?_⟩
      · change dt (fun w ↦ (1 / 6) * w 0 * (w 1 + w 2) ^ 2 + w 2 / (24 * (w 1 + w 2))) z = _
        rw [dt_eq_pderiv, pderiv_add hd1 hd2, pderiv_div hz2 hden (hden_ne z hz),
          pderiv_const_mul 24 (hz1.fun_add hz2), pderiv_add hz1 hz2, pderiv_coord, pderiv_coord,
          ← dt_eq_pderiv, ht1]; norm_num
      · change dx (fun w ↦ (1 / 6) * w 0 * (w 1 + w 2) ^ 2 + w 2 / (24 * (w 1 + w 2))) z = _
        rw [dx_eq_pderiv, pderiv_add hd1 hd2, pderiv_div hz2 hden (hden_ne z hz),
          pderiv_const_mul 24 (hz1.fun_add hz2), pderiv_add hz1 hz2, pderiv_coord, pderiv_coord,
          ← dx_eq_pderiv, hx1]; norm_num; ring
      · change dy (fun w ↦ (1 / 6) * w 0 * (w 1 + w 2) ^ 2 + w 2 / (24 * (w 1 + w 2))) z = _
        rw [dy_eq_pderiv, pderiv_add hd1 hd2, pderiv_div hz2 hden (hden_ne z hz),
          pderiv_const_mul 24 (hz1.fun_add hz2), pderiv_add hz1 hz2, pderiv_coord, pderiv_coord,
          ← dy_eq_pderiv, hy1]; norm_num; ring
  have hdux_ne : ∀ z ∈ U, dx (dxy ex2QuarticU) z ≠ 0 := by
    intro z hz; rw [hdux]; exact hden_ne z hz
  have hcov : IsCoveringSolutionOn U 1 0 0 ex2QuarticU s₄ := by
    rw [isCoveringSolutionOn_iff, isMainEqSolutionOn_iff]
    refine ⟨⟨hU, hu_cd.contDiffOn, fun z _ ↦ ?_⟩, hs_cd, fun z hz ↦ ⟨?_, ?_⟩⟩
    · rw [mainEqOp_def, hdt, dxy_zero_eq, jacobi_def, hdx, hdy, hdux, hduy]; dsimp; ring
    · have hsum_ne : z 1 + z 2 ≠ 0 := ne_of_gt hz
      rw [coveringOp₁_def, jacobi_def, (hs_pderiv z hz).1, (hs_pderiv z hz).2.1,
        (hs_pderiv z hz).2.2, hdx, hdy]; dsimp
      field_simp [hsum_ne]; ring
    · have hsum_ne : z 1 + z 2 ≠ 0 := ne_of_gt hz
      rw [coveringOp₂_def, jacobi_def, (hs_pderiv z hz).2.1, (hs_pderiv z hz).2.2,
        hdux, hduy, hdxy]; dsimp
      field_simp [hsum_ne]; ring
  let δ₄₁ : Spacetime → ℝ := fun z ↦ (1 / 6 : ℝ) * (z 1 + z 2)
  have hev_form : ex2NCLDroppedM41 1 0 0 (fun _ ↦ 1) ex2QuarticU s₄ =ᶠ[𝓝 ![1, 1, 1]]
      fun z ↦ ex2NCL 1 0 0 (fun _ ↦ 1) ex2QuarticU s₄ z + twoForm 0 δ₄₁ 0 z := by
    filter_upwards [hU.mem_nhds hz111] with z hz
    have hsum_ne : z 1 + z 2 ≠ 0 := ne_of_gt hz
    rw [ex2NCLDroppedM41_def, ex2NCL_def]
    refine twoForm_zero_add_zero ?_
    rw [hdy, hduxx, hdxy_dx]
    dsimp [δ₄₁]; field_simp [hsum_ne]; ring
  have hδ_diff : DifferentiableAt ℝ δ₄₁ ![1, 1, 1] :=
    (differentiableAt_const (1 / 6 : ℝ)).fun_mul
      ((differentiableAt_coord 1 _).fun_add (differentiableAt_coord 2 _))
  have hdx_δ : dx δ₄₁ ![1, 1, 1] = (1 / 6 : ℝ) := by
    rw [show δ₄₁ = fun z : Spacetime ↦ (1 / 6 : ℝ) * (z 1 + z 2) ^ 1 by ext z; simp [δ₄₁],
      (pderiv_spSum_pow (1 / 6) 1).2.1]; norm_num
  have hext_eq : extDeriv (ex2NCLDroppedM41 1 0 0 (fun _ ↦ 1) ex2QuarticU s₄) ![1, 1, 1] =
      (1 / 6 : ℝ) • dtdxdy := by
    rw [extDeriv_perturbed_ex2NCL hcov hu_cd.contDiffOn
      (fun _ _ ↦ contDiffAt_const (c := (1 : ℝ))) hdux_ne hz111 hev_form hδ_diff, hdx_δ]
  exact ⟨hcov, by rw [hduxx], hdux_ne, hext_eq,
    by rw [hext_eq]; exact smul_dtdxdy_ne_zero (by norm_num)⟩

end Counterexamples

/-! ### 5. Unconditional Non-Degenerate Covering Witness -/

/-- Unconditional non-degenerate witness showing that `ex2NCL` is simultaneously closed and
nonvanishing on a genuine `C^5` covering solution `(ex2CubicU, ex2CubicS)` with nonvanishing
`\partial_x(\mathcal{D}(u))`. -/
theorem ex2NCL_covering_witness :
    ∃ (U : Set Spacetime) (lam mu eps : ℝ) (A : ℝ → ℝ) (u s : Spacetime → ℝ) (z : Spacetime),
      IsCoveringSolutionOn U lam mu eps u s ∧
      ContDiffOn ℝ 5 u U ∧
      ContDiff ℝ 2 A ∧
      z ∈ U ∧
      dx (dxy u) z ≠ 0 ∧
      extDeriv (ex2NCL lam mu eps A u s) z = 0 ∧
      ex2NCL lam mu eps A u s z ≠ 0 := by
  rcases printedEx2NCL_not_closed_on_covering with ⟨hcov, hu5, hdux_eq, -, -⟩
  let z : Spacetime := ![0, 1, 1]
  let A : ℝ → ℝ := fun _ ↦ 1
  have hu_eq : ex2CubicU = fun w : Spacetime ↦ (1 : ℝ) * (w 1 + w 2) ^ 3 := by
    ext w; simp [ex2CubicU_def]
  have hdt_u : dt ex2CubicU = 0 := by rw [hu_eq, (pderiv_spSum_pow 1 3).1]
  have hdx_u : dx ex2CubicU = fun w ↦ 3 * (w 1 + w 2) ^ 2 := by
    rw [hu_eq, (pderiv_spSum_pow 1 3).2.1]; ext w; norm_num
  have hdy_u : dy ex2CubicU = fun w ↦ 3 * (w 1 + w 2) ^ 2 := by
    rw [hu_eq, (pderiv_spSum_pow 1 3).2.2]; ext w; norm_num
  have hdxx_u : dx (dx ex2CubicU) = fun w ↦ 6 * (w 1 + w 2) := by
    rw [hdx_u, (pderiv_spSum_pow 3 2).2.1]; ext w; ring
  have hdxy_u : dxy ex2CubicU = fun w ↦ 6 * (w 1 + w 2) := by
    rw [dxy_def, hdy_u, (pderiv_spSum_pow 3 2).2.1]; ext w; ring
  have hdxy_dx_u : dxy (dx ex2CubicU) = fun _ ↦ 6 := by
    rw [dxy_def, hdx_u, show dy (fun w : Spacetime ↦ 3 * (w 1 + w 2) ^ 2) =
        fun w ↦ 6 * (w 1 + w 2) ^ 1 by rw [(pderiv_spSum_pow 3 2).2.2]; ext w; ring,
      (pderiv_spSum_pow 6 1).2.1]; ext w; norm_num
  have hdxt_u : dx (dt ex2CubicU) z = 0 := by rw [hdt_u, dx_eq_pderiv, pderiv_zero]
  have hs_eq : ex2CubicS = fun w : Spacetime ↦
      4 * w 0 * (w 1 + w 2) ^ 3 + 1 * w 2 * (w 1 + w 2) := by
    ext w; simp [ex2CubicS_def]; ring
  have hdx_s : dx ex2CubicS = fun w ↦ 12 * w 0 * (w 1 + w 2) ^ 2 + w 2 := by
    ext w
    have hd1 : DifferentiableAt ℝ (fun v : Spacetime ↦ 4 * v 0 * (v 1 + v 2) ^ 3) w :=
      ((differentiableAt_const 4).fun_mul (differentiableAt_coord 0 w)).fun_mul
        (((differentiableAt_coord 1 w).fun_add (differentiableAt_coord 2 w)).pow 3)
    have hd2 : DifferentiableAt ℝ (fun v : Spacetime ↦ 1 * v 2 * (v 1 + v 2)) w :=
      ((differentiableAt_const 1).fun_mul (differentiableAt_coord 2 w)).fun_mul
        ((differentiableAt_coord 1 w).fun_add (differentiableAt_coord 2 w))
    rw [hs_eq, dx_eq_pderiv, pderiv_add hd1 hd2, ← dx_eq_pderiv, ← dx_eq_pderiv,
      (pderiv_t_spSum_pow 4 3 w).2.1, (pderiv_y_spSum 1 w).2.1]
    ring
  have hdxx_s : dx (dx ex2CubicS) z = 0 := by
    have hd1 : DifferentiableAt ℝ (fun v : Spacetime ↦ 12 * v 0 * (v 1 + v 2) ^ 2) z :=
      ((differentiableAt_const 12).fun_mul (differentiableAt_coord 0 z)).fun_mul
        (((differentiableAt_coord 1 z).fun_add (differentiableAt_coord 2 z)).pow 2)
    rw [hdx_s, dx_eq_pderiv, pderiv_add hd1 (differentiableAt_coord 2 z), ← dx_eq_pderiv,
      (pderiv_t_spSum_pow 12 2 z).2.1, pderiv_coord]
    dsimp [z]; norm_num
  have hderivA : deriv A 0 = 0 := deriv_const (0 : ℝ) (1 : ℝ)
  have hK2 : ex2K2 0 0 1 A ex2CubicU ex2CubicS z = -12 := by
    rw [ex2K2_def, ex2M5_def, ex2M6_def, ex2M7_def, ex2M8_def, ex2M83_def,
      hdxx_s, hdx_s, hdxx_u, hdxy_dx_u, hdx_u, hdy_u, hdxy_u, hdxt_u, ex2CubicS_def, ex2CubicU_def]
    dsimp [z, A]
    rw [hderivA]
    norm_num
  have hne : ex2NCL 0 0 1 A ex2CubicU ex2CubicS z ≠ 0 := by
    intro h0
    have hval := congrFun (congrArg DFunLike.coe h0) ![basisVec 0, basisVec 1]
    rw [ex2NCL_def, twoForm_apply_e01, hK2] at hval
    norm_num at hval
  refine ⟨Set.univ, 0, 0, 1, A, ex2CubicU, ex2CubicS, z, hcov, hu5.contDiffOn,
    contDiff_const, mem_univ z, by rw [hdux_eq]; norm_num, ?_, hne⟩
  exact ex2NCL_extDeriv_eq_zero_of_isCoveringSolutionOn hcov hu5.contDiffOn
    (fun _ _ ↦ contDiffAt_const) (fun w _ ↦ by rw [hdux_eq]; norm_num) z (mem_univ z)

end EulerVorticity

end Papers.arxiv_2507_22578

end
