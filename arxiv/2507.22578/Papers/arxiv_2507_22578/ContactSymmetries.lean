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

public import Papers.arxiv_2507_22578.SpacetimeCalculus

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Infinitesimal Contact Symmetries and Lie Algebra of the Rotated 2D Euler Equation

This module formalizes Proposition 3 of Oleg I. Morozov, *Nonlocal conservation laws for the
two-dimensional Euler equation in vorticity form* (`arXiv:2507.22578v1`, lines 288–314),
  establishing
the complete infinitesimal contact symmetry algebra of the complex-rotated Euler vorticity
equation `\mathcal{D}(u_t) = J(u, \mathcal{D}(u))`:

* The first-order jet space `Jet1 := Fin 7 → ℝ` with coordinates `(t, x, y, u, u_t, u_x, u_y)`,
  prolongation `jet1Lift`, evaluation `evalJet1`, jet partial derivatives `jpderiv`, evolutionary
  directional derivative `evoDeriv`, contact evolutionary Lie bracket `evoBracket`, and the exact
  commutator identity `evalJet1_evoBracket` showing cancellation of all second-order jet terms.
* The eight generators `symPhi1`..`symPhi5` and `symPhi6`..`symPhi8` (with repaired fourth
  generator `\varphi_4 = -t x u_x + t y u_y + x y`), together with exact off-shell linearization
  formulas `linMainOp_symPhi1`..`linMainOp_symPhi8` and contact symmetry proofs
  `isContactSymmetry_symPhi1`..`isContactSymmetry_symPhi8`.
* The complete Lie bracket table of all pairwise contact evolutionary brackets
  `[symPhi_i, symPhi_j]` (including arbitrary-function self-brackets for `symPhi6`..`symPhi8`).
* The verbatim printed fourth generator `printedSymPhi4` (`-t x u_x + t y u + x y`).

Constructive completeness and classification of all `C^4` and `C^∞` infinitesimal contact
symmetries in terms of these generators, together with the non-symmetry counterexample
`printedSymPhi4_not_contactSymmetry`, are proved in `ContactClassification`.

## Main declarations

* `Papers.arxiv_2507_22578.EulerVorticity.Jet1`,
  `Papers.arxiv_2507_22578.EulerVorticity.jet1Lift`,
  `Papers.arxiv_2507_22578.EulerVorticity.evalJet1`,
  `Papers.arxiv_2507_22578.EulerVorticity.jpderiv`,
  `Papers.arxiv_2507_22578.EulerVorticity.evoDeriv`,
  `Papers.arxiv_2507_22578.EulerVorticity.evoBracket`,
  `Papers.arxiv_2507_22578.EulerVorticity.evalJet1_evoBracket`,
  `Papers.arxiv_2507_22578.EulerVorticity.IsContactSymmetry`
* `Papers.arxiv_2507_22578.EulerVorticity.symPhi1`,
  `Papers.arxiv_2507_22578.EulerVorticity.symPhi2`,
  `Papers.arxiv_2507_22578.EulerVorticity.symPhi3`,
  `Papers.arxiv_2507_22578.EulerVorticity.symPhi4`,
  `Papers.arxiv_2507_22578.EulerVorticity.symPhi5`,
  `Papers.arxiv_2507_22578.EulerVorticity.symPhi6`,
  `Papers.arxiv_2507_22578.EulerVorticity.symPhi7`,
  `Papers.arxiv_2507_22578.EulerVorticity.symPhi8`,
  `Papers.arxiv_2507_22578.EulerVorticity.printedSymPhi4`
* `Papers.arxiv_2507_22578.EulerVorticity.linMainOp_symPhi1` ..
  `Papers.arxiv_2507_22578.EulerVorticity.linMainOp_symPhi8`,
  `Papers.arxiv_2507_22578.EulerVorticity.isContactSymmetry_symPhi1` ..
  `Papers.arxiv_2507_22578.EulerVorticity.isContactSymmetry_symPhi8`
* `Papers.arxiv_2507_22578.EulerVorticity.symPhi_evoBracket_1_2` ..
  `Papers.arxiv_2507_22578.EulerVorticity.symPhi_evoBracket_8_8`

## Source correspondence

* Proposition 3 (`\varphi_1, \dots, \varphi_8`) in `Morozov_ncls_for_Euler_eq.tex`
  (lines 288–314).

## Formalization Notes

* In `arXiv:2507.22578v1`, line 300 prints `\varphi_4 = -t x u_x + t y u + x y` (with `t y u` in
  place of `t y u_y`). The repaired `\varphi_4 = -t x u_x + t y u_y + x y`
  (`Papers.arxiv_2507_22578.EulerVorticity.symPhi4`) satisfies `\ell_F(\varphi_4) = -t x F_x + t y
  F_y` off-shell and is
  a genuine contact symmetry (`Papers.arxiv_2507_22578.EulerVorticity.isContactSymmetry_symPhi4`),
  while
  `printedSymPhi4` is refuted in `ContactClassification`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2507_22578

namespace EulerVorticity

open Filter Set
open scoped ContDiff Topology

/-! ### Internal Calculus Helpers -/

private lemma dt_eq_pderiv (f : Spacetime → ℝ) : dt f = pderiv 0 f := rfl

private lemma dx_eq_pderiv (f : Spacetime → ℝ) : dx f = pderiv 1 f := rfl

private lemma dy_eq_pderiv (f : Spacetime → ℝ) : dy f = pderiv 2 f := rfl

private lemma contDiff_coord {n : ℕ∞ω} (i : Fin 3) : ContDiff ℝ n (fun w : Spacetime ↦ w i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff

private lemma contDiffAt_coord {n : ℕ∞ω} (i : Fin 3) (z : Spacetime) :
    ContDiffAt ℝ n (fun w : Spacetime ↦ w i) z :=
  (contDiff_coord i).contDiffAt

private lemma diffAt_coord (i : Fin 3) (z : Spacetime) :
    DifferentiableAt ℝ (fun w : Spacetime ↦ w i) z :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).differentiableAt

private lemma diffAt_pderiv {n : ℕ∞ω} {f : Spacetime → ℝ} {z : Spacetime} (i : Fin 3)
    (hf : ContDiffAt ℝ n f z) (hn : 2 ≤ n) : DifferentiableAt ℝ (pderiv i f) z :=
  (contDiffAt_pderiv hf (m := 1)
    (by simpa [one_add_one_eq_two] using hn)).differentiableAt one_ne_zero

private lemma diffAt_dxy {n : ℕ∞ω} {f : Spacetime → ℝ} {z : Spacetime}
    (hf : ContDiffAt ℝ n f z) (hn : 3 ≤ n) : DifferentiableAt ℝ (dxy f) z :=
  (contDiffAt_dxy hf (m := 1)
    (by simpa [show (1 : ℕ∞ω) + 2 = 3 by norm_num] using hn)).differentiableAt one_ne_zero

private lemma dxy_congr_of_eventuallyEq {f g : Spacetime → ℝ} {z : Spacetime}
    (h : f =ᶠ[𝓝 z] g) : dxy f z = dxy g z := by
  have hy : dy f =ᶠ[𝓝 z] dy g := by
    filter_upwards [h.eventuallyEq_nhds] with w hw using pderiv_congr_of_eventuallyEq hw
  rw [dxy_def, dxy_def]
  exact pderiv_congr_of_eventuallyEq hy

/-! ### 1. First-Order Jet Space and Contact Evolutionary Bracket -/

/-- First-order jet space `J^1(\mathbb{R}^3, \mathbb{R})` with coordinates
`(0: t, 1: x, 2: y, 3: u, 4: u_t, 5: u_x, 6: u_y)`. -/
abbrev Jet1 : Type := Fin 7 → ℝ

/-- Standard coordinate basis vector `e_k` in `Jet1`. -/
def jet1Basis (k : Fin 7) : Jet1 := Pi.single k 1

theorem jet1Basis_def (k : Fin 7) : jet1Basis k = Pi.single k 1 := rfl

@[simp, grind =]
theorem jet1Basis_apply (k l : Fin 7) : jet1Basis k l = if l = k then 1 else 0 := by
  simp [jet1Basis, Pi.single_apply]

/-- Linear expansion of a `Jet1` vector in the coordinate basis. -/
theorem jet1_eq_sum_basis (v : Jet1) : v = ∑ k : Fin 7, v k • jet1Basis k := by
  ext l
  simp

/-- First-order jet prolongation `j^1 u(z) = (t, x, y, u, u_t, u_x, u_y)` of a scalar field `u`. -/
def jet1Lift (u : Spacetime → ℝ) (z : Spacetime) : Jet1 :=
  ![z 0, z 1, z 2, u z, dt u z, dx u z, dy u z]

theorem jet1Lift_def (u : Spacetime → ℝ) (z : Spacetime) :
    jet1Lift u z = ![z 0, z 1, z 2, u z, dt u z, dx u z, dy u z] := rfl

@[simp, grind =]
theorem jet1Lift_apply (u : Spacetime → ℝ) (z : Spacetime) (k : Fin 7) :
    jet1Lift u z k = ![z 0, z 1, z 2, u z, dt u z, dx u z, dy u z] k := rfl

/-- Evaluation of a first-order jet function `\Phi : Jet1 → ℝ` along the jet lift `j^1 u`. -/
def evalJet1 (Φ : Jet1 → ℝ) (u : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  Φ (jet1Lift u z)

theorem evalJet1_def (Φ : Jet1 → ℝ) (u : Spacetime → ℝ) (z : Spacetime) :
    evalJet1 Φ u z = Φ (jet1Lift u z) := rfl

/-- Coordinate partial derivative `\partial_k \Phi` on `Jet1`. -/
def jpderiv (k : Fin 7) (Φ : Jet1 → ℝ) (ξ : Jet1) : ℝ :=
  fderiv ℝ Φ ξ (jet1Basis k)

theorem jpderiv_def (k : Fin 7) (Φ : Jet1 → ℝ) (ξ : Jet1) :
    jpderiv k Φ ξ = fderiv ℝ Φ ξ (jet1Basis k) := rfl

section Jet1Calculus

variable {k l : Fin 7} {Φ Ψ : Jet1 → ℝ} {ξ : Jet1}

theorem jpderiv_const (c : ℝ) : jpderiv k (fun _ ↦ c) ξ = 0 := by
  simp [jpderiv_def]

theorem jpderiv_coord (m : Fin 7) :
    jpderiv k (fun η : Jet1 ↦ η m) ξ = if m = k then 1 else 0 := by
  have hclm : (fun η : Jet1 ↦ η m) = (ContinuousLinearMap.proj m : Jet1 →L[ℝ] ℝ) := rfl
  rw [jpderiv_def, hclm, ContinuousLinearMap.fderiv]
  simp [jet1Basis_apply]

theorem jpderiv_add (hΦ : DifferentiableAt ℝ Φ ξ) (hΨ : DifferentiableAt ℝ Ψ ξ) :
    jpderiv k (fun η ↦ Φ η + Ψ η) ξ = jpderiv k Φ ξ + jpderiv k Ψ ξ := by
  simp [jpderiv_def, fderiv_fun_add hΦ hΨ]

theorem jpderiv_sub (hΦ : DifferentiableAt ℝ Φ ξ) (hΨ : DifferentiableAt ℝ Ψ ξ) :
    jpderiv k (fun η ↦ Φ η - Ψ η) ξ = jpderiv k Φ ξ - jpderiv k Ψ ξ := by
  simp [jpderiv_def, fderiv_fun_sub hΦ hΨ]

theorem jpderiv_neg : jpderiv k (fun η ↦ -Φ η) ξ = -jpderiv k Φ ξ := by
  simp [jpderiv_def, fderiv_fun_neg]

theorem jpderiv_const_mul (c : ℝ) (hΦ : DifferentiableAt ℝ Φ ξ) :
    jpderiv k (fun η ↦ c * Φ η) ξ = c * jpderiv k Φ ξ := by
  have h : (fun η ↦ c * Φ η) = c • Φ := rfl
  rw [jpderiv_def, h, fderiv_const_smul hΦ]
  simp [jpderiv_def, smul_eq_mul]

theorem jpderiv_mul (hΦ : DifferentiableAt ℝ Φ ξ) (hΨ : DifferentiableAt ℝ Ψ ξ) :
    jpderiv k (fun η ↦ Φ η * Ψ η) ξ = jpderiv k Φ ξ * Ψ ξ + Φ ξ * jpderiv k Ψ ξ := by
  rw [jpderiv_def, fderiv_fun_mul hΦ hΨ]
  simp [jpderiv_def]; ring

theorem jpderiv_congr_of_eventuallyEq (h : Φ =ᶠ[𝓝 ξ] Ψ) : jpderiv k Φ ξ = jpderiv k Ψ ξ := by
  rw [jpderiv_def, jpderiv_def, h.fderiv_eq]

theorem contDiffAt_jpderiv {n : ℕ∞ω} (hΦ : ContDiffAt ℝ n Φ ξ) {m : ℕ∞ω} (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (jpderiv k Φ) ξ :=
  (hΦ.fderiv_right hmn).clm_apply contDiffAt_const

theorem contDiff_jpderiv {n : ℕ∞ω} (hΦ : ContDiff ℝ n Φ) {m : ℕ∞ω} (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (jpderiv k Φ) :=
  contDiff_iff_contDiffAt.2 fun _ ↦ contDiffAt_jpderiv hΦ.contDiffAt hmn

/-- **Schwarz symmetry** for `jpderiv` at a `C^2` point on `Jet1`. -/
theorem jpderiv_comm (hΦ : ContDiffAt ℝ 2 Φ ξ) (k l : Fin 7) :
    jpderiv k (jpderiv l Φ) ξ = jpderiv l (jpderiv k Φ) ξ := by
  have hΦ' : DifferentiableAt ℝ (fderiv ℝ Φ) ξ :=
    (hΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  change fderiv ℝ (fun η ↦ fderiv ℝ Φ η (jet1Basis l)) ξ (jet1Basis k) =
    fderiv ℝ (fun η ↦ fderiv ℝ Φ η (jet1Basis k)) ξ (jet1Basis l)
  rw [fderiv_clm_apply hΦ' (differentiableAt_const _),
    fderiv_clm_apply hΦ' (differentiableAt_const _)]
  simpa using hΦ.isSymmSndFDerivAt (by simp) (jet1Basis k) (jet1Basis l)

end Jet1Calculus

/-- Evolutionary directional derivative `Э_\Phi(\Psi)` along a scalar field `u`. -/
def evoDeriv (Φ Ψ : Jet1 → ℝ) (u : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  evalJet1 Φ u z * jpderiv 3 Ψ (jet1Lift u z) +
    dt (evalJet1 Φ u) z * jpderiv 4 Ψ (jet1Lift u z) +
    dx (evalJet1 Φ u) z * jpderiv 5 Ψ (jet1Lift u z) +
    dy (evalJet1 Φ u) z * jpderiv 6 Ψ (jet1Lift u z)

theorem evoDeriv_def (Φ Ψ : Jet1 → ℝ) (u : Spacetime → ℝ) (z : Spacetime) :
    evoDeriv Φ Ψ u z =
      evalJet1 Φ u z * jpderiv 3 Ψ (jet1Lift u z) +
        dt (evalJet1 Φ u) z * jpderiv 4 Ψ (jet1Lift u z) +
        dx (evalJet1 Φ u) z * jpderiv 5 Ψ (jet1Lift u z) +
        dy (evalJet1 Φ u) z * jpderiv 6 Ψ (jet1Lift u z) := rfl

/-- Contact evolutionary Lie bracket (Jacobi/Lagrange bracket) `\{\Phi, \Psi\}` of first-order
generating functions on `Jet1`. -/
def evoBracket (Φ Ψ : Jet1 → ℝ) (ξ : Jet1) : ℝ :=
  (Φ ξ * jpderiv 3 Ψ ξ - Ψ ξ * jpderiv 3 Φ ξ) +
    ((jpderiv 0 Φ ξ + ξ 4 * jpderiv 3 Φ ξ) * jpderiv 4 Ψ ξ -
      (jpderiv 0 Ψ ξ + ξ 4 * jpderiv 3 Ψ ξ) * jpderiv 4 Φ ξ) +
    ((jpderiv 1 Φ ξ + ξ 5 * jpderiv 3 Φ ξ) * jpderiv 5 Ψ ξ -
      (jpderiv 1 Ψ ξ + ξ 5 * jpderiv 3 Ψ ξ) * jpderiv 5 Φ ξ) +
    ((jpderiv 2 Φ ξ + ξ 6 * jpderiv 3 Φ ξ) * jpderiv 6 Ψ ξ -
      (jpderiv 2 Ψ ξ + ξ 6 * jpderiv 3 Ψ ξ) * jpderiv 6 Φ ξ)

theorem evoBracket_def (Φ Ψ : Jet1 → ℝ) (ξ : Jet1) :
    evoBracket Φ Ψ ξ =
      (Φ ξ * jpderiv 3 Ψ ξ - Ψ ξ * jpderiv 3 Φ ξ) +
        ((jpderiv 0 Φ ξ + ξ 4 * jpderiv 3 Φ ξ) * jpderiv 4 Ψ ξ -
          (jpderiv 0 Ψ ξ + ξ 4 * jpderiv 3 Ψ ξ) * jpderiv 4 Φ ξ) +
        ((jpderiv 1 Φ ξ + ξ 5 * jpderiv 3 Φ ξ) * jpderiv 5 Ψ ξ -
          (jpderiv 1 Ψ ξ + ξ 5 * jpderiv 3 Ψ ξ) * jpderiv 5 Φ ξ) +
        ((jpderiv 2 Φ ξ + ξ 6 * jpderiv 3 Φ ξ) * jpderiv 6 Ψ ξ -
          (jpderiv 2 Ψ ξ + ξ 6 * jpderiv 3 Ψ ξ) * jpderiv 6 Φ ξ) := rfl

/-- Antisymmetry of the contact evolutionary bracket. -/
theorem evoBracket_antisymm (Φ Ψ : Jet1 → ℝ) (ξ : Jet1) :
    evoBracket Φ Ψ ξ = -evoBracket Ψ Φ ξ := by
  rw [evoBracket_def, evoBracket_def]
  ring

private lemma contDiffAt_jet1Lift {n : ℕ∞ω} {u : Spacetime → ℝ} {z : Spacetime}
    (hu : ContDiffAt ℝ (n + 1) u z) : ContDiffAt ℝ n (jet1Lift u) z := by
  rw [contDiffAt_pi]
  intro k
  fin_cases k
  · exact contDiffAt_coord 0 z
  · exact contDiffAt_coord 1 z
  · exact contDiffAt_coord 2 z
  · exact hu.of_le le_self_add
  · exact contDiffAt_pderiv hu le_rfl
  · exact contDiffAt_pderiv hu le_rfl
  · exact contDiffAt_pderiv hu le_rfl

private lemma pderiv_jet1Lift {u : Spacetime → ℝ} {z : Spacetime} (hu : ContDiffAt ℝ 2 u z)
    (i : Fin 3) :
    fderiv ℝ (jet1Lift u) z (basisVec i) =
      ![if (0 : Fin 3) = i then 1 else 0,
        if (1 : Fin 3) = i then 1 else 0,
        if (2 : Fin 3) = i then 1 else 0,
        pderiv i u z,
        pderiv i (dt u) z,
        pderiv i (dx u) z,
        pderiv i (dy u) z] := by
  have hj1 : DifferentiableAt ℝ (jet1Lift u) z :=
    (contDiffAt_jet1Lift (n := 1) hu).differentiableAt one_ne_zero
  ext k
  have hproj :
      (fun w ↦ jet1Lift u w k) = (ContinuousLinearMap.proj k : Jet1 →L[ℝ] ℝ) ∘ jet1Lift u := rfl
  have h1 : fderiv ℝ (fun w ↦ jet1Lift u w k) z (basisVec i) =
      (fderiv ℝ (jet1Lift u) z (basisVec i)) k := by
    rw [hproj, fderiv_comp z (ContinuousLinearMap.proj k).differentiableAt hj1]
    simp
  rw [← h1]
  change pderiv i (fun w ↦ jet1Lift u w k) z = _
  fin_cases k
  · simp [pderiv_coord, eq_comm]
  · simp [pderiv_coord, eq_comm]
  · simp [pderiv_coord, eq_comm]
  · rfl
  · rfl
  · rfl
  · rfl

private lemma pderiv_evalJet1 {Φ : Jet1 → ℝ} {u : Spacetime → ℝ} {z : Spacetime}
    (hΦ : DifferentiableAt ℝ Φ (jet1Lift u z)) (hu : ContDiffAt ℝ 2 u z) (i : Fin 3) :
    pderiv i (evalJet1 Φ u) z =
      jpderiv ⟨i.1, by omega⟩ Φ (jet1Lift u z) + pderiv i u z * jpderiv 3 Φ (jet1Lift u z) +
        pderiv i (dt u) z * jpderiv 4 Φ (jet1Lift u z) +
        pderiv i (dx u) z * jpderiv 5 Φ (jet1Lift u z) +
        pderiv i (dy u) z * jpderiv 6 Φ (jet1Lift u z) := by
  have hj1 : DifferentiableAt ℝ (jet1Lift u) z :=
    (contDiffAt_jet1Lift (n := 1) hu).differentiableAt one_ne_zero
  have hcomp : pderiv i (evalJet1 Φ u) z =
      (fderiv ℝ Φ (jet1Lift u z)) (fderiv ℝ (jet1Lift u) z (basisVec i)) := by
    change fderiv ℝ (Φ ∘ jet1Lift u) z (basisVec i) = _
    rw [fderiv_comp z hΦ hj1]
    rfl
  rw [hcomp, pderiv_jet1Lift hu i]
  set v := ![if (0 : Fin 3) = i then (1 : ℝ) else 0,
    if (1 : Fin 3) = i then 1 else 0,
    if (2 : Fin 3) = i then 1 else 0,
    pderiv i u z, pderiv i (dt u) z, pderiv i (dx u) z, pderiv i (dy u) z]
  conv_lhs => rw [jet1_eq_sum_basis v]
  rw [map_sum, Fin.sum_univ_seven]
  simp only [map_smul, smul_eq_mul, ← jpderiv_def, v]
  fin_cases i <;> simp

/-- Exact identity showing that the evolutionary commutator `evoDeriv Φ Ψ - evoDeriv Ψ Φ` cancels
all second-order jet derivatives by Schwarz symmetry and restricts to the pure first-order contact
evolutionary bracket `evoBracket Φ Ψ`. -/
theorem evalJet1_evoBracket {Φ Ψ : Jet1 → ℝ} {u : Spacetime → ℝ} {z : Spacetime}
    (hΦ : DifferentiableAt ℝ Φ (jet1Lift u z)) (hΨ : DifferentiableAt ℝ Ψ (jet1Lift u z))
    (hu : ContDiffAt ℝ 2 u z) :
    evalJet1 (evoBracket Φ Ψ) u z = evoDeriv Φ Ψ u z - evoDeriv Ψ Φ u z := by
  simp only [evalJet1_def, evoBracket_def, evoDeriv_def, dt_eq_pderiv, dx_eq_pderiv, dy_eq_pderiv,
    pderiv_evalJet1 hΦ hu 0, pderiv_evalJet1 hΦ hu 1, pderiv_evalJet1 hΦ hu 2,
    pderiv_evalJet1 hΨ hu 0, pderiv_evalJet1 hΨ hu 1, pderiv_evalJet1 hΨ hu 2,
    jet1Lift_def]
  have h01 : pderiv 0 (dx u) z = pderiv 1 (dt u) z := pderiv_comm hu 0 1
  have h02 : pderiv 0 (dy u) z = pderiv 2 (dt u) z := pderiv_comm hu 0 2
  have h12 : pderiv 1 (dy u) z = pderiv 2 (dx u) z := pderiv_comm hu 1 2
  simp only [dt_eq_pderiv, dx_eq_pderiv, dy_eq_pderiv] at h01 h02 h12 ⊢
  rw [h01, h02, h12]
  dsimp
  ring

/-- A first-order jet function `\Phi : Jet1 → ℝ` is an infinitesimal contact symmetry of the
complex-rotated Euler equation `\mathcal{D}(u_t) = J(u, \mathcal{D}u)` iff `\ell_F(\Phi[u]) = 0`
along every `C^4` open-domain solution `u`. -/
def IsContactSymmetry (Φ : Jet1 → ℝ) : Prop :=
  ∀ (U : Set Spacetime) (u : Spacetime → ℝ),
    IsMainEqSolutionOn U u → ∀ z ∈ U, linMainOp u (evalJet1 Φ u) z = 0

theorem isContactSymmetry_def (Φ : Jet1 → ℝ) :
    IsContactSymmetry Φ =
      (∀ (U : Set Spacetime) (u : Spacetime → ℝ),
        IsMainEqSolutionOn U u → ∀ z ∈ U, linMainOp u (evalJet1 Φ u) z = 0) := rfl

@[simp, grind =]
theorem isContactSymmetry_iff (Φ : Jet1 → ℝ) :
    IsContactSymmetry Φ ↔
      ∀ (U : Set Spacetime) (u : Spacetime → ℝ),
        IsMainEqSolutionOn U u → ∀ z ∈ U, linMainOp u (evalJet1 Φ u) z = 0 := Iff.rfl

/-! ### 2. Contact Symmetry Generators `\varphi_1..\varphi_8` (Proposition 3) -/

/-- Contact symmetry generator `\varphi_1 = -t u_t - u`. -/
def symPhi1 (ξ : Jet1) : ℝ := -ξ 0 * ξ 4 - ξ 3

theorem symPhi1_def (ξ : Jet1) : symPhi1 ξ = -ξ 0 * ξ 4 - ξ 3 := rfl

/-- Contact symmetry generator `\varphi_2 = -u_t`. -/
def symPhi2 (ξ : Jet1) : ℝ := -ξ 4

theorem symPhi2_def (ξ : Jet1) : symPhi2 ξ = -ξ 4 := rfl

/-- Contact symmetry generator `\varphi_3 = -x u_x + y u_y`. -/
def symPhi3 (ξ : Jet1) : ℝ := -ξ 1 * ξ 5 + ξ 2 * ξ 6

theorem symPhi3_def (ξ : Jet1) : symPhi3 ξ = -ξ 1 * ξ 5 + ξ 2 * ξ 6 := rfl

/-- Repaired fourth contact symmetry generator `\varphi_4 = -t x u_x + t y u_y + x y` (correcting
the printed `t y u` term to `t y u_y`). -/
def symPhi4 (ξ : Jet1) : ℝ := -ξ 0 * ξ 1 * ξ 5 + ξ 0 * ξ 2 * ξ 6 + ξ 1 * ξ 2

theorem symPhi4_def (ξ : Jet1) :
    symPhi4 ξ = -ξ 0 * ξ 1 * ξ 5 + ξ 0 * ξ 2 * ξ 6 + ξ 1 * ξ 2 := rfl

/-- Contact symmetry generator `\varphi_5 = -x u_x - y u_y + 2 u`. -/
def symPhi5 (ξ : Jet1) : ℝ := -ξ 1 * ξ 5 - ξ 2 * ξ 6 + 2 * ξ 3

theorem symPhi5_def (ξ : Jet1) : symPhi5 ξ = -ξ 1 * ξ 5 - ξ 2 * ξ 6 + 2 * ξ 3 := rfl

/-- Contact symmetry generator family `\varphi_6(A) = -A(t) u_x + A'(t) y`. -/
def symPhi6 (A : ℝ → ℝ) (ξ : Jet1) : ℝ := -A (ξ 0) * ξ 5 + deriv A (ξ 0) * ξ 2

theorem symPhi6_def (A : ℝ → ℝ) (ξ : Jet1) :
    symPhi6 A ξ = -A (ξ 0) * ξ 5 + deriv A (ξ 0) * ξ 2 := rfl

/-- Contact symmetry generator family `\varphi_7(A) = -A(t) u_y - A'(t) x`. -/
def symPhi7 (A : ℝ → ℝ) (ξ : Jet1) : ℝ := -A (ξ 0) * ξ 6 - deriv A (ξ 0) * ξ 1

theorem symPhi7_def (A : ℝ → ℝ) (ξ : Jet1) :
    symPhi7 A ξ = -A (ξ 0) * ξ 6 - deriv A (ξ 0) * ξ 1 := rfl

/-- Gauge contact symmetry generator family `\varphi_8(A) = A(t)`. -/
def symPhi8 (A : ℝ → ℝ) (ξ : Jet1) : ℝ := A (ξ 0)

theorem symPhi8_def (A : ℝ → ℝ) (ξ : Jet1) : symPhi8 A ξ = A (ξ 0) := rfl

/-- Verbatim printed fourth generator (`Morozov_ncls_for_Euler_eq.tex`, line 300):
`-t x u_x + t y u + x y`. -/
def printedSymPhi4 (ξ : Jet1) : ℝ := -ξ 0 * ξ 1 * ξ 5 + ξ 0 * ξ 2 * ξ 3 + ξ 1 * ξ 2

theorem printedSymPhi4_def (ξ : Jet1) :
    printedSymPhi4 ξ = -ξ 0 * ξ 1 * ξ 5 + ξ 0 * ξ 2 * ξ 3 + ξ 1 * ξ 2 := rfl

section OffShellAndGenerators

private lemma dt_t_mul {f : Spacetime → ℝ} {z : Spacetime} (hf : DifferentiableAt ℝ f z) :
    dt (fun w ↦ w 0 * f w) z = f z + z 0 * dt f z := by
  rw [dt_eq_pderiv, pderiv_mul (diffAt_coord 0 z) hf, pderiv_coord]
  norm_num

private lemma dx_t_mul {f : Spacetime → ℝ} {z : Spacetime} (hf : DifferentiableAt ℝ f z) :
    dx (fun w ↦ w 0 * f w) z = z 0 * dx f z := by
  rw [dx_eq_pderiv, pderiv_mul (diffAt_coord 0 z) hf, pderiv_coord]
  norm_num

private lemma dy_t_mul {f : Spacetime → ℝ} {z : Spacetime} (hf : DifferentiableAt ℝ f z) :
    dy (fun w ↦ w 0 * f w) z = z 0 * dy f z := by
  rw [dy_eq_pderiv, pderiv_mul (diffAt_coord 0 z) hf, pderiv_coord]
  norm_num

private lemma dxy_t_mul {f : Spacetime → ℝ} {z : Spacetime} (hf : ContDiffAt ℝ 2 f z) :
    dxy (fun w ↦ w 0 * f w) z = z 0 * dxy f z := by
  have hev : dy (fun w ↦ w 0 * f w) =ᶠ[𝓝 z] fun w ↦ w 0 * dy f w := by
    filter_upwards [hf.eventually (by simp)] with w hw
    exact dy_t_mul (hw.differentiableAt (by norm_num))
  rw [dxy_def, dx_eq_pderiv, pderiv_congr_of_eventuallyEq hev, ← dx_eq_pderiv,
    dx_t_mul (diffAt_pderiv 2 hf le_rfl)]
  rfl

private lemma jacobi_t_mul_left {a b : Spacetime → ℝ} {z : Spacetime}
    (ha : DifferentiableAt ℝ a z) :
    jacobi (fun w ↦ w 0 * a w) b z = z 0 * jacobi a b z := by
  rw [jacobi_def, dx_t_mul ha, dy_t_mul ha, jacobi_def]; ring

private lemma jacobi_t_mul_right {a b : Spacetime → ℝ} {z : Spacetime}
    (hb : DifferentiableAt ℝ b z) :
    jacobi a (fun w ↦ w 0 * b w) z = z 0 * jacobi a b z := by
  rw [jacobi_def, dx_t_mul hb, dy_t_mul hb, jacobi_def]; ring

private lemma linMainOp_neg {u q : Spacetime → ℝ} {z : Spacetime} (hq : ContDiffAt ℝ 3 q z) :
    linMainOp u (fun w ↦ -q w) z = -linMainOp u q z := by
  have hqt := contDiffAt_pderiv hq (i := 0) (m := 2) (by norm_num)
  have hq0 := hq.differentiableAt (by norm_num)
  have hq_dxy := diffAt_dxy hq le_rfl
  have hdt_neg : dt (fun w ↦ -q w) = fun w ↦ -dt q w := funext fun _ ↦ by
    rw [dt_eq_pderiv, pderiv_neg]
  have hdxy_neg : dxy (fun w ↦ -q w) = fun w ↦ -dxy q w := funext fun _ ↦ dxy_neg
  have hdu0 : DifferentiableAt ℝ (fun _ : Spacetime ↦ (0 : ℝ)) z := differentiableAt_const 0
  have hq_neg_dxy : DifferentiableAt ℝ (fun w ↦ -dxy q w) z := hq_dxy.fun_neg
  have h_eq1 : (fun w ↦ -q w) = fun w ↦ (-1 : ℝ) * q w := by ext w; ring
  have h_eq2 : (fun w ↦ -dxy q w) = fun w ↦ (-1 : ℝ) * dxy q w := by ext w; ring
  rw [linMainOp_def, hdt_neg, dxy_neg,
    show jacobi (fun w ↦ -q w) (dxy u) z = -jacobi q (dxy u) z by
      rw [h_eq1, jacobi_const_mul_left (-1) q (dxy u) hq0]; ring,
    hdxy_neg,
    show jacobi u (fun w ↦ -dxy q w) z = -jacobi u (dxy q) z by
      rw [h_eq2, jacobi_const_mul_right (-1) u (dxy q) hq_dxy]; ring,
    linMainOp_def]
  ring

/-- Linearity of `linMainOp u` over sums of `C^3` fields at `z`. -/
theorem linMainOp_add {u q₁ q₂ : Spacetime → ℝ} {z : Spacetime}
    (hq₁ : ContDiffAt ℝ 3 q₁ z) (hq₂ : ContDiffAt ℝ 3 q₂ z) :
    linMainOp u (fun w ↦ q₁ w + q₂ w) z = linMainOp u q₁ z + linMainOp u q₂ z := by
  have hdt_ev : dt (fun w ↦ q₁ w + q₂ w) =ᶠ[𝓝 z] fun w ↦ dt q₁ w + dt q₂ w := by
    filter_upwards [hq₁.eventually (by simp), hq₂.eventually (by simp)] with w h1 h2
    exact pderiv_add (h1.differentiableAt (by norm_num)) (h2.differentiableAt (by norm_num))
  have hdxy_ev : dxy (fun w ↦ q₁ w + q₂ w) =ᶠ[𝓝 z] fun w ↦ dxy q₁ w + dxy q₂ w := by
    filter_upwards [hq₁.eventually (by simp), hq₂.eventually (by simp)] with w h1 h2
    exact dxy_add (h1.of_le (by norm_num)) (h2.of_le (by norm_num))
  rw [linMainOp_def, dxy_congr_of_eventuallyEq hdt_ev,
    dxy_add (contDiffAt_pderiv hq₁ (by norm_num)) (contDiffAt_pderiv hq₂ (by norm_num)),
    jacobi_add_left q₁ q₂ (dxy u) (hq₁.differentiableAt (by norm_num))
      (hq₂.differentiableAt (by norm_num)),
    show jacobi u (dxy (fun w ↦ q₁ w + q₂ w)) z =
        jacobi u (fun w ↦ dxy q₁ w + dxy q₂ w) z by
      simp only [jacobi_def, dx_eq_pderiv, dy_eq_pderiv, pderiv_congr_of_eventuallyEq hdxy_ev],
    jacobi_add_right u (dxy q₁) (dxy q₂) (diffAt_dxy hq₁ le_rfl) (diffAt_dxy hq₂ le_rfl),
    linMainOp_def, linMainOp_def]
  ring

private lemma linMainOp_sub {u q₁ q₂ : Spacetime → ℝ} {z : Spacetime}
    (hq₁ : ContDiffAt ℝ 3 q₁ z) (hq₂ : ContDiffAt ℝ 3 q₂ z) :
    linMainOp u (fun w ↦ q₁ w - q₂ w) z = linMainOp u q₁ z - linMainOp u q₂ z := by
  have heq : (fun w ↦ q₁ w - q₂ w) = fun w ↦ q₁ w + (-q₂ w) := by ext w; ring
  rw [heq, linMainOp_add hq₁ hq₂.neg, linMainOp_neg hq₂]; ring

/-- Time-multiplier identity `\ell_F(t q) = \mathcal{D}(q) + t \ell_F(q)`. -/
theorem linMainOp_t_mul {u q : Spacetime → ℝ} {z : Spacetime} (hq : ContDiffAt ℝ 3 q z) :
    linMainOp u (fun w ↦ w 0 * q w) z = dxy q z + z 0 * linMainOp u q z := by
  have hdt_ev : dt (fun w ↦ w 0 * q w) =ᶠ[𝓝 z] fun w ↦ q w + w 0 * dt q w := by
    filter_upwards [hq.eventually (by simp)] with w hw
    exact dt_t_mul (hw.differentiableAt (by norm_num))
  have hdxy_ev : dxy (fun w ↦ w 0 * q w) =ᶠ[𝓝 z] fun w ↦ w 0 * dxy q w := by
    filter_upwards [hq.eventually (by simp)] with w hw
    exact dxy_t_mul (hw.of_le (by norm_num))
  have hdxy_dt : dxy (dt (fun w ↦ w 0 * q w)) z = dxy q z + z 0 * dxy (dt q) z := by
    rw [dxy_congr_of_eventuallyEq hdt_ev,
      dxy_add (hq.of_le (by norm_num)) ((contDiffAt_coord 0 z).mul
        (contDiffAt_pderiv hq (by norm_num))),
      dxy_t_mul (contDiffAt_pderiv hq (by norm_num))]
  have hj1 : jacobi (fun w ↦ w 0 * q w) (dxy u) z = z 0 * jacobi q (dxy u) z :=
    jacobi_t_mul_left (hq.differentiableAt (by norm_num))
  have hj2 : jacobi u (dxy (fun w ↦ w 0 * q w)) z = z 0 * jacobi u (dxy q) z := by
    rw [show jacobi u (dxy (fun w ↦ w 0 * q w)) z = jacobi u (fun w ↦ w 0 * dxy q w) z by
      simp only [jacobi_def, dx_eq_pderiv, dy_eq_pderiv, pderiv_congr_of_eventuallyEq hdxy_ev]]
    exact jacobi_t_mul_right (diffAt_dxy hq le_rfl)
  rw [linMainOp_def, hdxy_dt, hj1, hj2, linMainOp_def]; ring

private lemma pderiv_mainEqOp {u : Spacetime → ℝ} {z : Spacetime} (hu : ContDiffAt ℝ 4 u z)
    (i : Fin 3) :
    pderiv i (mainEqOp u) z =
      dxy (pderiv i (dt u)) z - jacobi (pderiv i u) (dxy u) z - jacobi u (pderiv i (dxy u)) z := by
  have hu2 : ContDiffAt ℝ 2 u z := hu.of_le (by norm_num)
  have hdu2 : ContDiffAt ℝ 2 (dxy u) z := contDiffAt_dxy hu (by norm_num)
  have hd_dut : DifferentiableAt ℝ (dxy (dt u)) z :=
    diffAt_dxy (contDiffAt_pderiv hu (i := 0) (m := 3) (by norm_num)) le_rfl
  have hd_judu : DifferentiableAt ℝ (jacobi u (dxy u)) z :=
    (contDiffAt_jacobi hu2 hdu2 (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [show mainEqOp u = _ from funext (mainEqOp_def u), pderiv_sub hd_dut hd_judu,
    pderiv_jacobi hu2 hdu2 i, pderiv_dxy_eq_dxy_pderiv (contDiffAt_pderiv hu (by norm_num)) i]
  ring

private lemma pderiv_mainEqOp_eq_zero {U : Set Spacetime} {u : Spacetime → ℝ} {z : Spacetime}
    (hU : IsOpen U) (hzero : EqOn (mainEqOp u) 0 U) (hz : z ∈ U) (i : Fin 3) :
    pderiv i (mainEqOp u) z = 0 := by
  rw [pderiv_congrOn_of_isOpen hU hzero hz, pderiv_zero]

/-- Off-shell linearization identity for `\varphi_1 = -t u_t - u`:
`\ell_F(\varphi_1[u]) = -t D_t(F[u]) - 2 F[u]`. -/
theorem linMainOp_symPhi1 {u : Spacetime → ℝ} {z : Spacetime} (hu : ContDiffAt ℝ 4 u z) :
    linMainOp u (evalJet1 symPhi1 u) z = -z 0 * dt (mainEqOp u) z - 2 * mainEqOp u z := by
  have heq : evalJet1 symPhi1 u = fun w ↦ -(w 0 * dt u w + u w) := by
    ext w; rw [evalJet1_def, symPhi1_def, jet1Lift_def]; dsimp; ring
  have hut3 : ContDiffAt ℝ 3 (dt u) z := contDiffAt_pderiv hu (by norm_num)
  have hu3 : ContDiffAt ℝ 3 u z := hu.of_le (by norm_num)
  have hdt_dxy_ev : pderiv 0 (dxy u) =ᶠ[𝓝 z] dxy (dt u) := by
    filter_upwards [hu.eventually (by simp)] with w hw
    exact dt_dxy_eq_dxy_dt (hw.of_le (by norm_num))
  rw [heq, linMainOp_neg (((contDiffAt_coord 0 z).mul hut3).add hu3),
    linMainOp_add ((contDiffAt_coord 0 z).mul hut3) hu3, linMainOp_t_mul hut3,
    dt_eq_pderiv (mainEqOp u), pderiv_mainEqOp hu 0, linMainOp_def, linMainOp_def, mainEqOp_def]
  simp only [jacobi_def, dt_eq_pderiv, dx_eq_pderiv, dy_eq_pderiv]
  simp_rw [pderiv_congr_of_eventuallyEq hdt_dxy_ev]
  simp only [dxy_def]
  ring

/-- `\varphi_1 = -t u_t - u` is an infinitesimal contact symmetry of `mainEqOp u = 0`. -/
theorem isContactSymmetry_symPhi1 : IsContactSymmetry symPhi1 := by
  refine (isContactSymmetry_iff _).2 fun _ _ hu z hz ↦ ?_
  rcases isMainEqSolutionOn_iff.mp hu with ⟨hU, hu4, hzero⟩
  rw [linMainOp_symPhi1 (hu4.contDiffAt (hU.mem_nhds hz)), dt_eq_pderiv,
    pderiv_mainEqOp_eq_zero hU hzero hz 0, hzero z hz]
  ring

/-- Off-shell linearization identity for `\varphi_2 = -u_t`:
`\ell_F(\varphi_2[u]) = -D_t(F[u])`. -/
theorem linMainOp_symPhi2 {u : Spacetime → ℝ} {z : Spacetime} (hu : ContDiffAt ℝ 4 u z) :
    linMainOp u (evalJet1 symPhi2 u) z = -dt (mainEqOp u) z := by
  have heq : evalJet1 symPhi2 u = fun w ↦ -dt u w := by
    ext w; rw [evalJet1_def, symPhi2_def, jet1Lift_def]; dsimp
  have hdt_dxy_ev : pderiv 0 (dxy u) =ᶠ[𝓝 z] dxy (dt u) := by
    filter_upwards [hu.eventually (by simp)] with w hw
    exact dt_dxy_eq_dxy_dt (hw.of_le (by norm_num))
  rw [heq, linMainOp_neg (contDiffAt_pderiv hu (by norm_num)), dt_eq_pderiv (mainEqOp u),
    pderiv_mainEqOp hu 0, linMainOp_def]
  simp only [jacobi_def, dt_eq_pderiv, dx_eq_pderiv, dy_eq_pderiv]
  simp_rw [pderiv_congr_of_eventuallyEq hdt_dxy_ev]

/-- `\varphi_2 = -u_t` is an infinitesimal contact symmetry of `mainEqOp u = 0`. -/
theorem isContactSymmetry_symPhi2 : IsContactSymmetry symPhi2 := by
  refine (isContactSymmetry_iff _).2 fun _ _ hu z hz ↦ ?_
  rcases isMainEqSolutionOn_iff.mp hu with ⟨hU, hu4, hzero⟩
  rw [linMainOp_symPhi2 (hu4.contDiffAt (hU.mem_nhds hz)), dt_eq_pderiv,
    pderiv_mainEqOp_eq_zero hU hzero hz 0, neg_zero]

private lemma pderiv_neg_x_dx_add_y_dy {f : Spacetime → ℝ} {z : Spacetime}
    (hf : ContDiffAt ℝ 2 f z) :
    (∀ i : Fin 3, pderiv i (fun w ↦ -w 1 * dx f w + w 2 * dy f w) z =
      (if (1 : Fin 3) = i then -dx f z else 0) + (if (2 : Fin 3) = i then dy f z else 0) -
        z 1 * pderiv i (dx f) z + z 2 * pderiv i (dy f) z) := by
  intro i
  have hx := diffAt_coord 1 z
  have hy := diffAt_coord 2 z
  have hfx := diffAt_pderiv 1 hf le_rfl
  have hfy := diffAt_pderiv 2 hf le_rfl
  rw [pderiv_add (hx.fun_neg.fun_mul hfx) (hy.fun_mul hfy),
    pderiv_mul hx.fun_neg hfx, pderiv_neg, pderiv_mul hy hfy, pderiv_coord, pderiv_coord]
  fin_cases i <;> simp <;> ring

private lemma dxy_neg_x_dx_add_y_dy {f : Spacetime → ℝ} {z : Spacetime} (hf : ContDiffAt ℝ 3 f z) :
    dxy (fun w ↦ -w 1 * dx f w + w 2 * dy f w) z = -z 1 * dx (dxy f) z + z 2 * dy (dxy f) z := by
  have hy_ev : dy (fun w ↦ -w 1 * dx f w + w 2 * dy f w) =ᶠ[𝓝 z]
      fun w ↦ dy f w - w 1 * dxy f w + w 2 * dy (dy f) w := by
    filter_upwards [hf.eventually (by simp)] with w hw
    have hw2 : ContDiffAt ℝ 2 f w := hw.of_le (by norm_num)
    rw [dy_eq_pderiv, pderiv_neg_x_dx_add_y_dy hw2 2]
    dsimp
    simp only [dx_eq_pderiv, dy_eq_pderiv, dxy_def]
    rw [pderiv_comm hw2 2 1]
    ring
  have hfy := diffAt_pderiv 2 hf (by norm_num)
  have hfd := diffAt_dxy hf le_rfl
  have hfyy := diffAt_pderiv 2 (contDiffAt_pderiv hf (i := 2) (m := 2) (by norm_num)) le_rfl
  rw [dxy_def, dx_eq_pderiv, pderiv_congr_of_eventuallyEq hy_ev,
    pderiv_add (hfy.fun_sub ((diffAt_coord 1 z).fun_mul hfd)) ((diffAt_coord 2 z).fun_mul hfyy),
    pderiv_sub hfy ((diffAt_coord 1 z).fun_mul hfd),
    pderiv_mul (diffAt_coord 1 z) hfd, pderiv_mul (diffAt_coord 2 z) hfyy,
    pderiv_coord, pderiv_coord]
  dsimp
  have h_comm : pderiv 1 (dy (dy f)) z = dy (dxy f) z := by
    rw [← dx_eq_pderiv, ← dxy_def]; exact (dy_dxy_eq_dxy_dy hf).symm
  rw [h_comm]
  simp only [dx_eq_pderiv, dy_eq_pderiv, dxy_def]
  ring

/-- Off-shell linearization identity for `\varphi_3 = -x u_x + y u_y`:
`\ell_F(\varphi_3[u]) = -x D_x(F[u]) + y D_y(F[u])`. -/
theorem linMainOp_symPhi3 {u : Spacetime → ℝ} {z : Spacetime} (hu : ContDiffAt ℝ 4 u z) :
    linMainOp u (evalJet1 symPhi3 u) z = -z 1 * dx (mainEqOp u) z + z 2 * dy (mainEqOp u) z := by
  have heq : evalJet1 symPhi3 u = fun w ↦ -w 1 * dx u w + w 2 * dy u w := by
    ext w; rw [evalJet1_def, symPhi3_def, jet1Lift_def]; dsimp
  have hu2 : ContDiffAt ℝ 2 u z := hu.of_le (by norm_num)
  have hdt_ev : dt (fun w ↦ -w 1 * dx u w + w 2 * dy u w) =ᶠ[𝓝 z]
      fun w ↦ -w 1 * dx (dt u) w + w 2 * dy (dt u) w := by
    filter_upwards [hu.eventually (by simp)] with w hw
    have hw2 : ContDiffAt ℝ 2 u w := hw.of_le (by norm_num)
    rw [dt_eq_pderiv, pderiv_neg_x_dx_add_y_dy hw2 0]
    dsimp
    rw [pderiv_comm hw2 0 1, pderiv_comm hw2 0 2, ← dt_eq_pderiv, ← dx_eq_pderiv, ← dy_eq_pderiv]
    ring
  have hdxy_ev : dxy (fun w ↦ -w 1 * dx u w + w 2 * dy u w) =ᶠ[𝓝 z]
      fun w ↦ -w 1 * dx (dxy u) w + w 2 * dy (dxy u) w := by
    filter_upwards [hu.eventually (by simp)] with w hw
    exact dxy_neg_x_dx_add_y_dy (hw.of_le (by norm_num))
  have hdxy_dt : dxy (dt (fun w ↦ -w 1 * dx u w + w 2 * dy u w)) z =
      -z 1 * dx (dxy (dt u)) z + z 2 * dy (dxy (dt u)) z := by
    rw [dxy_congr_of_eventuallyEq hdt_ev,
      dxy_neg_x_dx_add_y_dy (contDiffAt_pderiv hu (by norm_num))]
  have hdx_q : dx (fun w ↦ -w 1 * dx u w + w 2 * dy u w) z =
      -dx u z - z 1 * dx (dx u) z + z 2 * dxy u z := by
    rw [dx_eq_pderiv, pderiv_neg_x_dx_add_y_dy hu2 1]
    dsimp; simp only [dx_eq_pderiv, dy_eq_pderiv, dxy_def]; ring
  have hdy_q : dy (fun w ↦ -w 1 * dx u w + w 2 * dy u w) z =
      -z 1 * dxy u z + dy u z + z 2 * dy (dy u) z := by
    rw [dy_eq_pderiv, pderiv_neg_x_dx_add_y_dy hu2 2]
    dsimp; simp only [dx_eq_pderiv, dy_eq_pderiv, dxy_def]; rw [pderiv_comm hu2 2 1]; ring
  have hdu2 : ContDiffAt ℝ 2 (dxy u) z := contDiffAt_dxy hu (by norm_num)
  have hdx_dq : dx (dxy (fun w ↦ -w 1 * dx u w + w 2 * dy u w)) z =
      -dx (dxy u) z - z 1 * dx (dx (dxy u)) z + z 2 * dxy (dxy u) z := by
    rw [dx_eq_pderiv, pderiv_congr_of_eventuallyEq hdxy_ev, pderiv_neg_x_dx_add_y_dy hdu2 1]
    dsimp; simp only [dx_eq_pderiv, dy_eq_pderiv, dxy_def]; ring
  have hdy_dq : dy (dxy (fun w ↦ -w 1 * dx u w + w 2 * dy u w)) z =
      -z 1 * dxy (dxy u) z + dy (dxy u) z + z 2 * dy (dy (dxy u)) z := by
    rw [dy_eq_pderiv, pderiv_congr_of_eventuallyEq hdxy_ev, pderiv_neg_x_dx_add_y_dy hdu2 2]
    dsimp; rw [pderiv_comm hdu2 2 1]; simp only [dx_eq_pderiv, dy_eq_pderiv, dxy_def]; ring
  rw [heq, linMainOp_def, hdxy_dt, jacobi_def, hdx_q, hdy_q, jacobi_def, hdx_dq, hdy_dq,
    dx_eq_pderiv (mainEqOp u), dy_eq_pderiv (mainEqOp u), pderiv_mainEqOp hu 1,
    pderiv_mainEqOp hu 2, ← dx_eq_pderiv, ← dy_eq_pderiv,
    dx_dxy_eq_dxy_dx (contDiffAt_pderiv hu (by norm_num)),
      dy_dxy_eq_dxy_dy (contDiffAt_pderiv hu (by norm_num))]
  simp only [jacobi_def, dt_eq_pderiv, dx_eq_pderiv, dy_eq_pderiv]
  simp_rw [pderiv_comm hu2 2 1, pderiv_comm hdu2 2 1]
  simp only [dxy_def]
  ring

/-- `\varphi_3 = -x u_x + y u_y` is an infinitesimal contact symmetry of `mainEqOp u = 0`. -/
theorem isContactSymmetry_symPhi3 : IsContactSymmetry symPhi3 := by
  refine (isContactSymmetry_iff _).2 fun _ _ hu z hz ↦ ?_
  rcases isMainEqSolutionOn_iff.mp hu with ⟨hU, hu4, hzero⟩
  rw [linMainOp_symPhi3 (hu4.contDiffAt (hU.mem_nhds hz)), dx_eq_pderiv, dy_eq_pderiv,
    pderiv_mainEqOp_eq_zero hU hzero hz 1, pderiv_mainEqOp_eq_zero hU hzero hz 2]
  ring

/-- Off-shell linearization identity for the repaired fourth generator
`\varphi_4 = -t x u_x + t y u_y + x y`:
`\ell_F(\varphi_4[u]) = -t x D_x(F[u]) + t y D_y(F[u])`. -/
theorem linMainOp_symPhi4 {u : Spacetime → ℝ} {z : Spacetime} (hu : ContDiffAt ℝ 4 u z) :
    linMainOp u (evalJet1 symPhi4 u) z =
      -z 0 * z 1 * dx (mainEqOp u) z + z 0 * z 2 * dy (mainEqOp u) z := by
  have heq : evalJet1 symPhi4 u = fun w ↦ w 0 * evalJet1 symPhi3 u w + w 1 * w 2 := by
    ext w; rw [evalJet1_def, evalJet1_def, symPhi4_def, symPhi3_def, jet1Lift_def]; dsimp; ring
  have hq3 : ContDiffAt ℝ 3 (evalJet1 symPhi3 u) z := by
    have heq3 : evalJet1 symPhi3 u = fun w ↦ -w 1 * dx u w + w 2 * dy u w := by
      ext w; rw [evalJet1_def, symPhi3_def, jet1Lift_def]; dsimp
    rw [heq3]
    exact ((contDiffAt_coord 1 z).neg.mul (contDiffAt_pderiv hu (by norm_num))).add
      ((contDiffAt_coord 2 z).mul (contDiffAt_pderiv hu (by norm_num)))
  have hxy_cd : ContDiffAt ℝ 3 (fun w : Spacetime ↦ w 1 * w 2) z :=
    (contDiffAt_coord 1 z).mul (contDiffAt_coord 2 z)
  have h_lin_xy : linMainOp u (fun w : Spacetime ↦ w 1 * w 2) z =
      z 1 * dx (dxy u) z - z 2 * dy (dxy u) z := by
    have hdt0 : dt (fun w : Spacetime ↦ w 1 * w 2) = fun _ ↦ 0 := by
      ext w
      rw [dt_eq_pderiv, pderiv_mul (diffAt_coord 1 w) (diffAt_coord 2 w),
        pderiv_coord, pderiv_coord]
      norm_num
    have hdx_xy : dx (fun w : Spacetime ↦ w 1 * w 2) z = z 2 := by
      rw [dx_eq_pderiv, pderiv_mul (diffAt_coord 1 z) (diffAt_coord 2 z),
        pderiv_coord, pderiv_coord]; norm_num
    have hdy_xy : dy (fun w : Spacetime ↦ w 1 * w 2) = fun w ↦ w 1 := by
      ext w
      rw [dy_eq_pderiv, pderiv_mul (diffAt_coord 1 w) (diffAt_coord 2 w),
        pderiv_coord, pderiv_coord]; norm_num
    have hdxy_xy : dxy (fun w : Spacetime ↦ w 1 * w 2) = fun _ ↦ 1 := by
      ext w; rw [dxy_def, hdy_xy, dx_eq_pderiv, pderiv_coord]; norm_num
    rw [linMainOp_def, hdt0, dxy_def,
      show dy (fun _ : Spacetime ↦ (0 : ℝ)) = fun _ ↦ 0 from
        funext fun _ ↦ by rw [dy_eq_pderiv, pderiv_const],
      dx_eq_pderiv, pderiv_const, jacobi_def, hdx_xy, hdy_xy, jacobi_def, hdxy_xy]
    simp only [dx_eq_pderiv, dy_eq_pderiv, pderiv_const]
    ring
  have hdxy3 : dxy (evalJet1 symPhi3 u) z = -z 1 * dx (dxy u) z + z 2 * dy (dxy u) z := by
    have heq3 : evalJet1 symPhi3 u = fun w ↦ -w 1 * dx u w + w 2 * dy u w := by
      ext w; rw [evalJet1_def, symPhi3_def, jet1Lift_def]; dsimp
    rw [heq3]
    exact dxy_neg_x_dx_add_y_dy (hu.of_le (by norm_num))
  rw [heq, linMainOp_add ((contDiffAt_coord 0 z).mul hq3) hxy_cd,
    linMainOp_t_mul hq3, h_lin_xy, hdxy3, linMainOp_symPhi3 hu]
  ring

/-- Repaired `\varphi_4 = -t x u_x + t y u_y + x y` is an infinitesimal contact symmetry of
`mainEqOp u = 0`. -/
theorem isContactSymmetry_symPhi4 : IsContactSymmetry symPhi4 := by
  refine (isContactSymmetry_iff _).2 fun _ _ hu z hz ↦ ?_
  rcases isMainEqSolutionOn_iff.mp hu with ⟨hU, hu4, hzero⟩
  rw [linMainOp_symPhi4 (hu4.contDiffAt (hU.mem_nhds hz)), dx_eq_pderiv, dy_eq_pderiv,
    pderiv_mainEqOp_eq_zero hU hzero hz 1, pderiv_mainEqOp_eq_zero hU hzero hz 2]
  ring

/-- Off-shell linearization identity for `\varphi_5 = -x u_x - y u_y + 2 u`:
`\ell_F(\varphi_5[u]) = -x D_x(F[u]) - y D_y(F[u])`. -/
theorem linMainOp_symPhi5 {u : Spacetime → ℝ} {z : Spacetime} (hu : ContDiffAt ℝ 4 u z) :
    linMainOp u (evalJet1 symPhi5 u) z = -z 1 * dx (mainEqOp u) z - z 2 * dy (mainEqOp u) z := by
  have heq : evalJet1 symPhi5 u = fun w ↦ -eulerScale u w := by
    ext w; rw [evalJet1_def, symPhi5_def, eulerScale_def, jet1Lift_def]; dsimp; ring
  have hu3 : ContDiffAt ℝ 3 u z := hu.of_le (by norm_num)
  have hu2 : ContDiffAt ℝ 2 u z := hu.of_le (by norm_num)
  have hdu2 : ContDiffAt ℝ 2 (dxy u) z := contDiffAt_dxy hu (by norm_num)
  have heul_cd : ContDiffAt ℝ 3 (eulerScale u) z := contDiffAt_eulerScale hu (by norm_num)
  have hdt_ev : dt (eulerScale u) =ᶠ[𝓝 z] eulerScale (dt u) := by
    filter_upwards [hu.eventually (by simp)] with w hw
    exact dt_eulerScale (hw.of_le (by norm_num))
  have hdxy_ev : dxy (eulerScale u) =ᶠ[𝓝 z] fun w ↦ eulerScale (dxy u) w + 2 * dxy u w := by
    filter_upwards [hu.eventually (by simp)] with w hw
    exact dxy_eulerScale (hw.of_le (by norm_num))
  have hdxy_dt : dxy (dt (eulerScale u)) z = eulerScale (dxy (dt u)) z + 2 * dxy (dt u) z := by
    rw [dxy_congr_of_eventuallyEq hdt_ev, dxy_eulerScale (contDiffAt_pderiv hu (by norm_num))]
  have hjac_dxy : jacobi u (dxy (eulerScale u)) z =
      jacobi u (eulerScale (dxy u)) z + 2 * jacobi u (dxy u) z := by
    rw [show jacobi u (dxy (eulerScale u)) z =
        jacobi u (fun w ↦ eulerScale (dxy u) w + 2 * dxy u w) z by
      simp only [jacobi_def, dx_eq_pderiv, dy_eq_pderiv, pderiv_congr_of_eventuallyEq hdxy_ev],
      jacobi_add_right u (eulerScale (dxy u)) (fun w ↦ 2 * dxy u w)
        ((contDiffAt_eulerScale hdu2 (m := 1) (by norm_num)).differentiableAt one_ne_zero)
        ((differentiableAt_const 2).fun_mul (diffAt_dxy hu3 le_rfl)),
      jacobi_const_mul_right 2 u (dxy u) (diffAt_dxy hu3 le_rfl)]
  have h_eul_jac : eulerScale (jacobi u (dxy u)) z =
      jacobi (eulerScale u) (dxy u) z + jacobi u (eulerScale (dxy u)) z := by
    rw [eulerScale_def, dx_eq_pderiv, dy_eq_pderiv, pderiv_jacobi hu2 hdu2 1,
      pderiv_jacobi hu2 hdu2 2]
    have hx_eul : ∀ {f : Spacetime → ℝ}, ContDiffAt ℝ 2 f z →
        dx (eulerScale f) z = z 1 * dx (dx f) z + z 2 * dxy f z - dx f z := by
      intro f hf
      have hfx := diffAt_pderiv 1 hf le_rfl
      have hfy := diffAt_pderiv 2 hf le_rfl
      have hf0 := hf.differentiableAt (by norm_num)
      rw [show eulerScale f = _ from funext (eulerScale_def f), dx_eq_pderiv,
        pderiv_sub (((diffAt_coord 1 z).fun_mul hfx).fun_add ((diffAt_coord 2 z).fun_mul hfy))
          ((differentiableAt_const 2).fun_mul hf0),
        pderiv_add ((diffAt_coord 1 z).fun_mul hfx) ((diffAt_coord 2 z).fun_mul hfy),
        pderiv_mul (diffAt_coord 1 z) hfx, pderiv_mul (diffAt_coord 2 z) hfy,
        pderiv_const_mul 2 hf0, pderiv_coord, pderiv_coord]
      norm_num; simp only [dx_eq_pderiv, dy_eq_pderiv, dxy_def]; ring
    have hy_eul : ∀ {f : Spacetime → ℝ}, ContDiffAt ℝ 2 f z →
        dy (eulerScale f) z = z 1 * dxy f z + z 2 * dy (dy f) z - dy f z := by
      intro f hf
      have hfx := diffAt_pderiv 1 hf le_rfl
      have hfy := diffAt_pderiv 2 hf le_rfl
      have hf0 := hf.differentiableAt (by norm_num)
      rw [show eulerScale f = _ from funext (eulerScale_def f), dy_eq_pderiv,
        pderiv_sub (((diffAt_coord 1 z).fun_mul hfx).fun_add ((diffAt_coord 2 z).fun_mul hfy))
          ((differentiableAt_const 2).fun_mul hf0),
        pderiv_add ((diffAt_coord 1 z).fun_mul hfx) ((diffAt_coord 2 z).fun_mul hfy),
        pderiv_mul (diffAt_coord 1 z) hfx, pderiv_mul (diffAt_coord 2 z) hfy,
        pderiv_const_mul 2 hf0, pderiv_coord, pderiv_coord, pderiv_comm hf 2 1]
      norm_num; simp only [dx_eq_pderiv, dy_eq_pderiv, dxy_def]; ring
    rw [dxy_def, dx_eq_pderiv, dy_eq_pderiv] at *
    simp only [jacobi_def, hx_eul hu2, hy_eul hu2, hx_eul hdu2, hy_eul hdu2, dxy_def,
      dx_eq_pderiv, dy_eq_pderiv]
    rw [pderiv_comm hu2 1 2, pderiv_comm hdu2 1 2]
    ring
  have hd_dut := diffAt_dxy (contDiffAt_pderiv hu (i := 0) (m := 3) (by norm_num)) le_rfl
  have hd_judu := (contDiffAt_jacobi hu2 hdu2 (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h_eul_F : eulerScale (mainEqOp u) z =
      eulerScale (dxy (dt u)) z - eulerScale (jacobi u (dxy u)) z := by
    rw [show mainEqOp u = _ from funext (mainEqOp_def u), eulerScale_def, eulerScale_def,
      eulerScale_def, dx_eq_pderiv, dy_eq_pderiv, pderiv_sub hd_dut hd_judu,
      pderiv_sub hd_dut hd_judu]
    ring
  have h_eul_id : eulerScale (mainEqOp u) z + 2 * mainEqOp u z =
      z 1 * dx (mainEqOp u) z + z 2 * dy (mainEqOp u) z := by
    rw [eulerScale_def, mainEqOp_def]; ring
  rw [heq, linMainOp_neg heul_cd, linMainOp_def, hdxy_dt, hjac_dxy]
  linear_combination h_eul_F - h_eul_jac - h_eul_id + 2 * mainEqOp_def u z

/-- `\varphi_5 = -x u_x - y u_y + 2 u` is an infinitesimal contact symmetry of `mainEqOp u = 0`. -/
theorem isContactSymmetry_symPhi5 : IsContactSymmetry symPhi5 := by
  refine (isContactSymmetry_iff _).2 fun _ _ hu z hz ↦ ?_
  rcases isMainEqSolutionOn_iff.mp hu with ⟨hU, hu4, hzero⟩
  rw [linMainOp_symPhi5 (hu4.contDiffAt (hU.mem_nhds hz)), dx_eq_pderiv, dy_eq_pderiv,
    pderiv_mainEqOp_eq_zero hU hzero hz 1, pderiv_mainEqOp_eq_zero hU hzero hz 2]
  ring

private lemma pderiv_spatial_timeOnly (B : ℝ → ℝ) (z : Spacetime) {i : Fin 3} (hi : i ≠ 0) :
    pderiv i (fun w : Spacetime ↦ B (w 0)) z = 0 := by
  by_cases h : DifferentiableAt ℝ (fun w : Spacetime ↦ B (w 0)) z
  · have hcurve : HasDerivAt (fun r : ℝ ↦ z + r • basisVec i) (basisVec i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec i)).const_add z
    have hAt : HasFDerivAt (fun w : Spacetime ↦ B (w 0))
        (fderiv ℝ (fun w : Spacetime ↦ B (w 0)) z) (z + (0 : ℝ) • basisVec i) := by
      simpa using h.hasFDerivAt
    have hline := hAt.comp_hasDerivAt (0 : ℝ) hcurve
    have hline' : HasDerivAt (fun _ : ℝ ↦ B (z 0))
        (fderiv ℝ (fun w : Spacetime ↦ B (w 0)) z (basisVec i)) 0 := by
      simpa [Function.comp_def, basisVec_apply, hi.symm] using hline
    rw [pderiv_def]
    exact hline'.unique (hasDerivAt_const (0 : ℝ) (B (z 0)))
  · rw [pderiv_def, fderiv_zero_of_not_differentiableAt h, zero_apply]

private lemma pderiv_timeOnly_mul {B : ℝ → ℝ} {f : Spacetime → ℝ} {z : Spacetime}
    (hB : DifferentiableAt ℝ B (z 0)) (hf : DifferentiableAt ℝ f z) (i : Fin 3) :
    pderiv i (fun w : Spacetime ↦ B (w 0) * f w) z =
      (if (0 : Fin 3) = i then deriv B (z 0) * f z else 0) + B (z 0) * pderiv i f z := by
  have hB0 : DifferentiableAt ℝ (fun w : Spacetime ↦ B (w 0)) z :=
    hB.comp z (diffAt_coord 0 z)
  rw [pderiv_mul hB0 hf]
  fin_cases i
  · have hdt : pderiv 0 (fun w : Spacetime ↦ B (w 0)) z = deriv B (z 0) := by
      let proj0 : Spacetime →L[ℝ] ℝ := ContinuousLinearMap.proj 0
      change fderiv ℝ (B ∘ proj0) z (basisVec 0) = deriv B (z 0)
      rw [fderiv_comp z hB proj0.differentiableAt, proj0.fderiv]
      simp [proj0, basisVec_apply]
    simp [hdt]
  · have h1 := pderiv_spatial_timeOnly B z (i := 1) (by decide)
    dsimp; rw [h1]; simp
  · have h2 := pderiv_spatial_timeOnly B z (i := 2) (by decide)
    dsimp; rw [h2]; simp

private lemma dxy_timeOnly_mul {B : ℝ → ℝ} {f : Spacetime → ℝ} {z : Spacetime}
    (hB : ContDiffAt ℝ 1 B (z 0)) (hf : ContDiffAt ℝ 2 f z) :
    dxy (fun w : Spacetime ↦ B (w 0) * f w) z = B (z 0) * dxy f z := by
  have hB_ev := (diffAt_coord 0 z).continuousAt.eventually (hB.eventually (by simp))
  have hy_ev : dy (fun w ↦ B (w 0) * f w) =ᶠ[𝓝 z] fun w ↦ B (w 0) * dy f w := by
    filter_upwards [hB_ev, hf.eventually (by simp)] with w hBw hfw
    rw [dy_eq_pderiv, pderiv_timeOnly_mul (hBw.differentiableAt (by simp))
      (hfw.differentiableAt (by norm_num)) 2]
    dsimp; ring
  rw [dxy_def, dx_eq_pderiv, pderiv_congr_of_eventuallyEq hy_ev,
    pderiv_timeOnly_mul (hB.differentiableAt (by simp)) (diffAt_pderiv 2 hf le_rfl) 1]
  dsimp; simp only [dx_eq_pderiv, dy_eq_pderiv, dxy_def]; ring

private lemma contDiffAt_deriv_of {A : ℝ → ℝ} {t : ℝ} {n m : ℕ∞ω}
    (hA : ContDiffAt ℝ n A t) (hmn : m + 1 ≤ n) : ContDiffAt ℝ m (deriv A) t :=
  (hA.fderiv_right hmn).clm_apply contDiffAt_const

private lemma linMainOp_timeOnly_mul {B : ℝ → ℝ} {u f : Spacetime → ℝ} {z : Spacetime}
    (hB : ContDiffAt ℝ 3 B (z 0)) (hf : ContDiffAt ℝ 3 f z) :
    linMainOp u (fun w : Spacetime ↦ B (w 0) * f w) z =
      deriv B (z 0) * dxy f z + B (z 0) * linMainOp u f z := by
  have hB2 : ContDiffAt ℝ 2 B (z 0) := hB.of_le (by norm_num)
  have hB1 : ContDiffAt ℝ 1 B (z 0) := hB.of_le (by norm_num)
  have hBp2 : ContDiffAt ℝ 2 (deriv B) (z 0) := contDiffAt_deriv_of hB (by norm_num)
  have hB_ev := (diffAt_coord 0 z).continuousAt.eventually (hB.eventually (by simp))
  have hdt_ev : dt (fun w ↦ B (w 0) * f w) =ᶠ[𝓝 z]
      fun w ↦ deriv B (w 0) * f w + B (w 0) * dt f w := by
    filter_upwards [hB_ev, hf.eventually (by simp)] with w hBw hfw
    rw [dt_eq_pderiv, pderiv_timeOnly_mul (hBw.differentiableAt (by simp))
      (hfw.differentiableAt (by norm_num)) 0]
    dsimp
  have hdxy_ev : dxy (fun w ↦ B (w 0) * f w) =ᶠ[𝓝 z] fun w ↦ B (w 0) * dxy f w := by
    filter_upwards [hB_ev, hf.eventually (by simp)] with w hBw hfw
    exact dxy_timeOnly_mul (hBw.of_le (by norm_num)) (hfw.of_le (by norm_num))
  have hdxy_dt : dxy (dt (fun w ↦ B (w 0) * f w)) z =
      deriv B (z 0) * dxy f z + B (z 0) * dxy (dt f) z := by
    have ht1 : ContDiffAt ℝ 2 (fun w ↦ deriv B (w 0) * f w) z :=
      (hBp2.comp z (contDiffAt_coord 0 z)).mul (hf.of_le (by norm_num))
    have ht2 : ContDiffAt ℝ 2 (fun w ↦ B (w 0) * dt f w) z :=
      (hB2.comp z (contDiffAt_coord 0 z)).mul (contDiffAt_pderiv hf (by norm_num))
    rw [dxy_congr_of_eventuallyEq hdt_ev, dxy_add ht1 ht2,
      dxy_timeOnly_mul (hBp2.of_le (by norm_num)) (hf.of_le (by norm_num)),
      dxy_timeOnly_mul hB1 (contDiffAt_pderiv hf (by norm_num))]
  have hdx_Bf : dx (fun w ↦ B (w 0) * f w) z = B (z 0) * dx f z := by
    rw [dx_eq_pderiv, pderiv_timeOnly_mul (hB1.differentiableAt (by simp))
      (hf.differentiableAt (by norm_num)) 1]
    dsimp; ring
  have hdy_Bf : dy (fun w ↦ B (w 0) * f w) z = B (z 0) * dy f z := by
    rw [dy_eq_pderiv, pderiv_timeOnly_mul (hB1.differentiableAt (by simp))
      (hf.differentiableAt (by norm_num)) 2]
    dsimp; ring
  have hj1 : jacobi (fun w ↦ B (w 0) * f w) (dxy u) z = B (z 0) * jacobi f (dxy u) z := by
    rw [jacobi_def, hdx_Bf, hdy_Bf, jacobi_def]; ring
  have hj2 : jacobi u (dxy (fun w ↦ B (w 0) * f w)) z = B (z 0) * jacobi u (dxy f) z := by
    rw [show jacobi u (dxy (fun w ↦ B (w 0) * f w)) z = jacobi u (fun w ↦ B (w 0) * dxy f w) z by
      simp only [jacobi_def, dx_eq_pderiv, dy_eq_pderiv, pderiv_congr_of_eventuallyEq hdxy_ev]]
    rw [jacobi_def,
      show dx (fun w ↦ B (w 0) * dxy f w) z = B (z 0) * dx (dxy f) z by
        rw [dx_eq_pderiv, pderiv_timeOnly_mul (hB1.differentiableAt (by simp))
          (diffAt_dxy hf le_rfl) 1]
        dsimp; ring,
      show dy (fun w ↦ B (w 0) * dxy f w) z = B (z 0) * dy (dxy f) z by
        rw [dy_eq_pderiv, pderiv_timeOnly_mul (hB1.differentiableAt (by simp))
          (diffAt_dxy hf le_rfl) 2]
        dsimp; ring,
      jacobi_def]
    ring
  rw [linMainOp_def, hdxy_dt, hj1, hj2, linMainOp_def]; ring

private lemma linMainOp_timeOnly (B : ℝ → ℝ) (u : Spacetime → ℝ) (z : Spacetime) :
    linMainOp u (fun w : Spacetime ↦ B (w 0)) z = 0 := by
  let g : Spacetime → ℝ := fun w ↦ B (w 0)
  have hdt_eq : dt g = fun w : Spacetime ↦ dt g ![w 0, 0, 0] := by
    ext w
    let v : Spacetime := ![0, w 1, w 2]
    have hwv : (![w 0, 0, 0] : Spacetime) + v = w := by ext j; fin_cases j <;> simp [v]
    have hshift : (fun y : Spacetime ↦ g (y + v)) = g := by
      ext y; change B ((y + v) 0) = B (y 0); simp [v]
    have hf := congrArg (fun F ↦ fderiv ℝ F ![w 0, 0, 0] (basisVec 0)) hshift
    change fderiv ℝ (fun y ↦ g (y + v)) ![w 0, 0, 0] (basisVec 0) =
      fderiv ℝ g ![w 0, 0, 0] (basisVec 0) at hf
    rw [fderiv_comp_add_right v, hwv] at hf
    rw [dt_eq_pderiv, pderiv_def, pderiv_def]
    exact hf
  have hdxy0 : dxy g = 0 := by
    ext w
    have hy0 : dy g = 0 := by ext v; exact pderiv_spatial_timeOnly B v (by decide)
    rw [dxy_def, hy0, dx_eq_pderiv, pderiv_zero]; rfl
  have hdxy_dt0 : dxy (dt g) z = 0 := by
    rw [hdt_eq, dxy_def,
      show dy (fun w : Spacetime ↦ dt g ![w 0, 0, 0]) = 0 by
        ext w; exact pderiv_spatial_timeOnly (fun t ↦ dt g ![t, 0, 0]) w (by decide),
      dx_eq_pderiv, pderiv_zero]
  rw [linMainOp_def, hdxy_dt0, jacobi_def,
    show dx g z = 0 from pderiv_spatial_timeOnly B z (by decide),
    show dy g z = 0 from pderiv_spatial_timeOnly B z (by decide),
    jacobi_def, hdxy0, dx_eq_pderiv 0, dy_eq_pderiv 0, pderiv_zero, pderiv_zero]
  ring

private lemma linMainOp_timeOnly_mul_coord {B : ℝ → ℝ} {u : Spacetime → ℝ} {z : Spacetime}
    (hB : ContDiffAt ℝ 2 B (z 0)) (k : Fin 3) (hk : k ≠ 0) :
    linMainOp u (fun w : Spacetime ↦ B (w 0) * w k) z =
      -B (z 0) * (if k = 1 then dy (dxy u) z else -dx (dxy u) z) := by
  have hB1 : ContDiffAt ℝ 1 B (z 0) := hB.of_le (by norm_num)
  have hBp1 : ContDiffAt ℝ 1 (deriv B) (z 0) := contDiffAt_deriv_of hB (by norm_num)
  have hB_ev := (diffAt_coord 0 z).continuousAt.eventually (hB.eventually (by simp))
  have hdt_ev : dt (fun w ↦ B (w 0) * w k) =ᶠ[𝓝 z] fun w ↦ deriv B (w 0) * w k := by
    filter_upwards [hB_ev] with w hBw
    rw [dt_eq_pderiv, pderiv_timeOnly_mul (hBw.differentiableAt (by simp)) (diffAt_coord k w) 0,
      pderiv_coord]
    simp [hk]
  have hdxy_dt0 : dxy (dt (fun w ↦ B (w 0) * w k)) z = 0 := by
    rw [dxy_congr_of_eventuallyEq hdt_ev,
      dxy_timeOnly_mul hBp1 (contDiffAt_coord k z), dxy_def,
      show dy (fun w : Spacetime ↦ w k) = fun _ ↦ if k = 2 then 1 else 0 by
        ext w; rw [dy_eq_pderiv, pderiv_coord],
      dx_eq_pderiv, pderiv_const]
    simp
  have hdxy0 : dxy (fun w ↦ B (w 0) * w k) =ᶠ[𝓝 z] fun _ ↦ 0 := by
    filter_upwards [hB_ev] with w hBw
    rw [dxy_timeOnly_mul (hBw.of_le (by norm_num)) (contDiffAt_coord k w), dxy_def,
      show dy (fun v : Spacetime ↦ v k) = fun _ ↦ if k = 2 then 1 else 0 by
        ext v; rw [dy_eq_pderiv, pderiv_coord],
      dx_eq_pderiv, pderiv_const]
    simp
  have hjac_dxy0 : jacobi u (dxy (fun w ↦ B (w 0) * w k)) z = 0 := by
    simp only [jacobi_def, dx_eq_pderiv, dy_eq_pderiv, pderiv_congr_of_eventuallyEq hdxy0,
      pderiv_const]; ring
  have hdx_Bk : dx (fun w ↦ B (w 0) * w k) z = B (z 0) * (if k = 1 then 1 else 0) := by
    rw [dx_eq_pderiv, pderiv_timeOnly_mul (hB1.differentiableAt (by simp)) (diffAt_coord k z) 1,
      pderiv_coord]
    simp
  have hdy_Bk : dy (fun w ↦ B (w 0) * w k) z = B (z 0) * (if k = 2 then 1 else 0) := by
    rw [dy_eq_pderiv, pderiv_timeOnly_mul (hB1.differentiableAt (by simp)) (diffAt_coord k z) 2,
      pderiv_coord]
    simp
  rw [linMainOp_def, hdxy_dt0, hjac_dxy0, jacobi_def, hdx_Bk, hdy_Bk]
  fin_cases k
  · exact absurd rfl hk
  · simp
  · simp

/-- Off-shell linearization identity for `\varphi_6(A) = -A(t) u_x + A'(t) y`:
`\ell_F(\varphi_6(A)[u]) = -A(t) D_x(F[u])`. -/
theorem linMainOp_symPhi6 {A : ℝ → ℝ} {u : Spacetime → ℝ} {z : Spacetime}
    (hA : ContDiffAt ℝ 4 A (z 0)) (hu : ContDiffAt ℝ 4 u z) :
    linMainOp u (evalJet1 (symPhi6 A) u) z = -A (z 0) * dx (mainEqOp u) z := by
  have heq : evalJet1 (symPhi6 A) u =
      fun w ↦ (-A (w 0)) * dx u w + deriv A (w 0) * w 2 := by
    ext w; rw [evalJet1_def, symPhi6_def, jet1Lift_def]; dsimp
  have hAn : ContDiffAt ℝ 3 (fun t ↦ -A t) (z 0) := (hA.of_le (by norm_num)).neg
  have hAp : ContDiffAt ℝ 3 (deriv A) (z 0) := contDiffAt_deriv_of hA (by norm_num)
  have hq1 : ContDiffAt ℝ 3 (fun w ↦ (-A (w 0)) * dx u w) z :=
    ((hAn.comp z (contDiffAt_coord 0 z))).mul (contDiffAt_pderiv hu (by norm_num))
  have hq2 : ContDiffAt ℝ 3 (fun w ↦ deriv A (w 0) * w 2) z :=
    (hAp.comp z (contDiffAt_coord 0 z)).mul (contDiffAt_coord 2 z)
  have hlin_dxu : linMainOp u (dx u) z = dx (mainEqOp u) z := by
    have h_dt_dx : dt (dx u) =ᶠ[𝓝 z] dx (dt u) := by
      filter_upwards [hu.eventually (by simp)] with w hw
      exact pderiv_comm (hw.of_le (by norm_num)) 0 1
    have h_dx_dxy : pderiv 1 (dxy u) =ᶠ[𝓝 z] dxy (dx u) := by
      filter_upwards [hu.eventually (by simp)] with w hw
      exact dx_dxy_eq_dxy_dx (hw.of_le (by norm_num))
    rw [dx_eq_pderiv (mainEqOp u), pderiv_mainEqOp hu 1, linMainOp_def,
      dxy_congr_of_eventuallyEq h_dt_dx]
    simp only [jacobi_def, dx_eq_pderiv, dy_eq_pderiv]
    simp_rw [pderiv_congr_of_eventuallyEq h_dx_dxy]
  have hderiv_neg : deriv (fun t ↦ -A t) (z 0) = -deriv A (z 0) := deriv.neg
  rw [heq, linMainOp_add hq1 hq2, linMainOp_timeOnly_mul hAn (contDiffAt_pderiv hu (by norm_num)),
    linMainOp_timeOnly_mul_coord (hAp.of_le (by norm_num)) 2 (by decide), hderiv_neg, hlin_dxu,
    dx_dxy_eq_dxy_dx (hu.of_le (by norm_num))]
  simp

/-- For `C^4` `A`, `\varphi_6(A) = -A(t) u_x + A'(t) y` is an infinitesimal contact symmetry of
`mainEqOp u = 0`. -/
theorem isContactSymmetry_symPhi6 {A : ℝ → ℝ} (hA : ContDiff ℝ 4 A) :
    IsContactSymmetry (symPhi6 A) := by
  refine (isContactSymmetry_iff _).2 fun _ _ hu z hz ↦ ?_
  rcases isMainEqSolutionOn_iff.mp hu with ⟨hU, hu4, hzero⟩
  rw [linMainOp_symPhi6 hA.contDiffAt (hu4.contDiffAt (hU.mem_nhds hz)), dx_eq_pderiv,
    pderiv_mainEqOp_eq_zero hU hzero hz 1, mul_zero]

/-- Off-shell linearization identity for `\varphi_7(A) = -A(t) u_y - A'(t) x`:
`\ell_F(\varphi_7(A)[u]) = -A(t) D_y(F[u])`. -/
theorem linMainOp_symPhi7 {A : ℝ → ℝ} {u : Spacetime → ℝ} {z : Spacetime}
    (hA : ContDiffAt ℝ 4 A (z 0)) (hu : ContDiffAt ℝ 4 u z) :
    linMainOp u (evalJet1 (symPhi7 A) u) z = -A (z 0) * dy (mainEqOp u) z := by
  have heq : evalJet1 (symPhi7 A) u =
      fun w ↦ (-A (w 0)) * dy u w - deriv A (w 0) * w 1 := by
    ext w; rw [evalJet1_def, symPhi7_def, jet1Lift_def]; dsimp
  have hAn : ContDiffAt ℝ 3 (fun t ↦ -A t) (z 0) := (hA.of_le (by norm_num)).neg
  have hAp : ContDiffAt ℝ 3 (deriv A) (z 0) := contDiffAt_deriv_of hA (by norm_num)
  have hq1 : ContDiffAt ℝ 3 (fun w ↦ (-A (w 0)) * dy u w) z :=
    ((hAn.comp z (contDiffAt_coord 0 z))).mul (contDiffAt_pderiv hu (by norm_num))
  have hq2 : ContDiffAt ℝ 3 (fun w ↦ deriv A (w 0) * w 1) z :=
    (hAp.comp z (contDiffAt_coord 0 z)).mul (contDiffAt_coord 1 z)
  have hlin_dyu : linMainOp u (dy u) z = dy (mainEqOp u) z := by
    have h_dt_dy : dt (dy u) =ᶠ[𝓝 z] dy (dt u) := by
      filter_upwards [hu.eventually (by simp)] with w hw
      exact pderiv_comm (hw.of_le (by norm_num)) 0 2
    have h_dy_dxy : pderiv 2 (dxy u) =ᶠ[𝓝 z] dxy (dy u) := by
      filter_upwards [hu.eventually (by simp)] with w hw
      exact dy_dxy_eq_dxy_dy (hw.of_le (by norm_num))
    rw [dy_eq_pderiv (mainEqOp u), pderiv_mainEqOp hu 2, linMainOp_def,
      dxy_congr_of_eventuallyEq h_dt_dy]
    simp only [jacobi_def, dx_eq_pderiv, dy_eq_pderiv]
    simp_rw [pderiv_congr_of_eventuallyEq h_dy_dxy]
  have hderiv_neg : deriv (fun t ↦ -A t) (z 0) = -deriv A (z 0) := deriv.neg
  rw [heq, linMainOp_sub hq1 hq2, linMainOp_timeOnly_mul hAn (contDiffAt_pderiv hu (by norm_num)),
    linMainOp_timeOnly_mul_coord (hAp.of_le (by norm_num)) 1 (by decide), hderiv_neg, hlin_dyu,
    dy_dxy_eq_dxy_dy (hu.of_le (by norm_num))]
  simp

/-- For `C^4` `A`, `\varphi_7(A) = -A(t) u_y - A'(t) x` is an infinitesimal contact symmetry of
`mainEqOp u = 0`. -/
theorem isContactSymmetry_symPhi7 {A : ℝ → ℝ} (hA : ContDiff ℝ 4 A) :
    IsContactSymmetry (symPhi7 A) := by
  refine (isContactSymmetry_iff _).2 fun _ _ hu z hz ↦ ?_
  rcases isMainEqSolutionOn_iff.mp hu with ⟨hU, hu4, hzero⟩
  rw [linMainOp_symPhi7 hA.contDiffAt (hu4.contDiffAt (hU.mem_nhds hz)), dy_eq_pderiv,
    pderiv_mainEqOp_eq_zero hU hzero hz 2, mul_zero]

/-- Off-shell linearization identity for `\varphi_8(A) = A(t)`: `\ell_F(A(t)) = 0` identically for
every function `A : ℝ → ℝ`. -/
theorem linMainOp_symPhi8 (A : ℝ → ℝ) (u : Spacetime → ℝ) (z : Spacetime) :
    linMainOp u (evalJet1 (symPhi8 A) u) z = 0 := by
  have heq : evalJet1 (symPhi8 A) u = fun w ↦ A (w 0) := by
    ext w; rw [evalJet1_def, symPhi8_def, jet1Lift_def]; dsimp
  rw [heq, linMainOp_timeOnly]

/-- Every function `A : ℝ → ℝ` defines an infinitesimal gauge contact symmetry `\varphi_8(A) = A(t)`
of `mainEqOp u = 0`. -/
theorem isContactSymmetry_symPhi8 (A : ℝ → ℝ) : IsContactSymmetry (symPhi8 A) := by
  rw [isContactSymmetry_iff]
  intro U u _ z _
  exact linMainOp_symPhi8 A u z

end OffShellAndGenerators

/-! ### 3. Complete Lie Algebra Bracket Table -/

section LieBracketTable

private lemma jdiff_coord (k : Fin 7) (ξ : Jet1) : DifferentiableAt ℝ (fun η : Jet1 ↦ η k) ξ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 ↦ ℝ) k).differentiableAt

private lemma jpderiv_symPhi1 (k : Fin 7) (ξ : Jet1) :
    jpderiv k symPhi1 ξ =
      -(if (0 : Fin 7) = k then ξ 4 else 0) - (if (4 : Fin 7) = k then ξ 0 else 0) -
        (if (3 : Fin 7) = k then 1 else 0) := by
  rw [show symPhi1 = fun η ↦ -η 0 * η 4 - η 3 from funext symPhi1_def,
    jpderiv_sub ((jdiff_coord 0 ξ).fun_neg.fun_mul (jdiff_coord 4 ξ)) (jdiff_coord 3 ξ),
    jpderiv_mul (jdiff_coord 0 ξ).fun_neg (jdiff_coord 4 ξ), jpderiv_neg,
    jpderiv_coord, jpderiv_coord, jpderiv_coord]
  fin_cases k <;> simp

private lemma jpderiv_symPhi2 (k : Fin 7) (ξ : Jet1) :
    jpderiv k symPhi2 ξ = if (4 : Fin 7) = k then -1 else 0 := by
  rw [show symPhi2 = fun η ↦ -η 4 from funext symPhi2_def, jpderiv_neg, jpderiv_coord]
  fin_cases k <;> simp

private lemma jpderiv_symPhi3 (k : Fin 7) (ξ : Jet1) :
    jpderiv k symPhi3 ξ =
      -(if (1 : Fin 7) = k then ξ 5 else 0) - (if (5 : Fin 7) = k then ξ 1 else 0) +
        (if (2 : Fin 7) = k then ξ 6 else 0) + (if (6 : Fin 7) = k then ξ 2 else 0) := by
  rw [show symPhi3 = fun η ↦ -η 1 * η 5 + η 2 * η 6 from funext symPhi3_def,
    jpderiv_add ((jdiff_coord 1 ξ).fun_neg.fun_mul (jdiff_coord 5 ξ))
      ((jdiff_coord 2 ξ).fun_mul (jdiff_coord 6 ξ)),
    jpderiv_mul (jdiff_coord 1 ξ).fun_neg (jdiff_coord 5 ξ), jpderiv_neg,
    jpderiv_mul (jdiff_coord 2 ξ) (jdiff_coord 6 ξ),
    jpderiv_coord, jpderiv_coord, jpderiv_coord, jpderiv_coord]
  fin_cases k <;> simp

private lemma jpderiv_symPhi4 (k : Fin 7) (ξ : Jet1) :
    jpderiv k symPhi4 ξ =
      (if (0 : Fin 7) = k then -ξ 1 * ξ 5 + ξ 2 * ξ 6 else 0) +
        (if (1 : Fin 7) = k then -ξ 0 * ξ 5 + ξ 2 else 0) +
        (if (2 : Fin 7) = k then ξ 0 * ξ 6 + ξ 1 else 0) +
        (if (5 : Fin 7) = k then -ξ 0 * ξ 1 else 0) +
        (if (6 : Fin 7) = k then ξ 0 * ξ 2 else 0) := by
  have h1 : DifferentiableAt ℝ (fun η : Jet1 ↦ -η 0 * η 1 * η 5) ξ :=
    ((jdiff_coord 0 ξ).fun_neg.fun_mul (jdiff_coord 1 ξ)).fun_mul (jdiff_coord 5 ξ)
  have h2 : DifferentiableAt ℝ (fun η : Jet1 ↦ η 0 * η 2 * η 6) ξ :=
    ((jdiff_coord 0 ξ).fun_mul (jdiff_coord 2 ξ)).fun_mul (jdiff_coord 6 ξ)
  have h3 : DifferentiableAt ℝ (fun η : Jet1 ↦ η 1 * η 2) ξ :=
    (jdiff_coord 1 ξ).fun_mul (jdiff_coord 2 ξ)
  rw [show symPhi4 = fun η ↦ -η 0 * η 1 * η 5 + η 0 * η 2 * η 6 + η 1 * η 2 from
      funext symPhi4_def,
    jpderiv_add (h1.fun_add h2) h3, jpderiv_add h1 h2,
    jpderiv_mul ((jdiff_coord 0 ξ).fun_neg.fun_mul (jdiff_coord 1 ξ)) (jdiff_coord 5 ξ),
    jpderiv_mul (jdiff_coord 0 ξ).fun_neg (jdiff_coord 1 ξ), jpderiv_neg,
    jpderiv_mul ((jdiff_coord 0 ξ).fun_mul (jdiff_coord 2 ξ)) (jdiff_coord 6 ξ),
    jpderiv_mul (jdiff_coord 0 ξ) (jdiff_coord 2 ξ),
    jpderiv_mul (jdiff_coord 1 ξ) (jdiff_coord 2 ξ),
    jpderiv_coord, jpderiv_coord, jpderiv_coord, jpderiv_coord, jpderiv_coord]
  fin_cases k <;> simp

private lemma jpderiv_symPhi5 (k : Fin 7) (ξ : Jet1) :
    jpderiv k symPhi5 ξ =
      -(if (1 : Fin 7) = k then ξ 5 else 0) - (if (5 : Fin 7) = k then ξ 1 else 0) -
        (if (2 : Fin 7) = k then ξ 6 else 0) - (if (6 : Fin 7) = k then ξ 2 else 0) +
        (if (3 : Fin 7) = k then 2 else 0) := by
  have h1 : DifferentiableAt ℝ (fun η : Jet1 ↦ -η 1 * η 5) ξ :=
    (jdiff_coord 1 ξ).fun_neg.fun_mul (jdiff_coord 5 ξ)
  have h2 : DifferentiableAt ℝ (fun η : Jet1 ↦ η 2 * η 6) ξ :=
    (jdiff_coord 2 ξ).fun_mul (jdiff_coord 6 ξ)
  have h3 : DifferentiableAt ℝ (fun η : Jet1 ↦ 2 * η 3) ξ :=
    (differentiableAt_const (2 : ℝ)).fun_mul (jdiff_coord 3 ξ)
  rw [show symPhi5 = fun η ↦ -η 1 * η 5 - η 2 * η 6 + 2 * η 3 from funext symPhi5_def,
    jpderiv_add (h1.fun_sub h2) h3, jpderiv_sub h1 h2,
    jpderiv_mul (jdiff_coord 1 ξ).fun_neg (jdiff_coord 5 ξ), jpderiv_neg,
    jpderiv_mul (jdiff_coord 2 ξ) (jdiff_coord 6 ξ),
    jpderiv_const_mul 2 (jdiff_coord 3 ξ),
    jpderiv_coord, jpderiv_coord, jpderiv_coord, jpderiv_coord, jpderiv_coord]
  fin_cases k <;> simp

private lemma jpderiv_time_fn {B : ℝ → ℝ} {ξ : Jet1} (hB : DifferentiableAt ℝ B (ξ 0))
    (k : Fin 7) :
    jpderiv k (fun η : Jet1 ↦ B (η 0)) ξ = if (0 : Fin 7) = k then deriv B (ξ 0) else 0 := by
  let proj0 : Jet1 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have hproj : (fun η : Jet1 ↦ B (η 0)) = B ∘ proj0 := rfl
  rw [jpderiv_def, hproj, fderiv_comp ξ hB proj0.differentiableAt, proj0.fderiv]
  simp only [proj0, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, jet1Basis_apply]
  fin_cases k <;> simp [eq_comm]

private lemma jpderiv_symPhi6 {A : ℝ → ℝ} {ξ : Jet1} (hA : ContDiffAt ℝ 2 A (ξ 0)) (k : Fin 7) :
    jpderiv k (symPhi6 A) ξ =
      (if (0 : Fin 7) = k then -deriv A (ξ 0) * ξ 5 + deriv (deriv A) (ξ 0) * ξ 2 else 0) +
        (if (2 : Fin 7) = k then deriv A (ξ 0) else 0) +
        (if (5 : Fin 7) = k then -A (ξ 0) else 0) := by
  have hA0 : DifferentiableAt ℝ A (ξ 0) := hA.differentiableAt (by norm_num)
  have hAp : DifferentiableAt ℝ (deriv A) (ξ 0) :=
    (contDiffAt_deriv_of hA (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let proj0 : Jet1 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have hjA : DifferentiableAt ℝ (fun η : Jet1 ↦ A (η 0)) ξ :=
    hA0.comp (f := proj0) ξ proj0.differentiableAt
  have hjAp : DifferentiableAt ℝ (fun η : Jet1 ↦ deriv A (η 0)) ξ :=
    hAp.comp (f := proj0) ξ proj0.differentiableAt
  rw [show symPhi6 A = fun η ↦ (-A (η 0)) * η 5 + deriv A (η 0) * η 2 from
      funext (symPhi6_def A),
    jpderiv_add (hjA.fun_neg.fun_mul (jdiff_coord 5 ξ)) (hjAp.fun_mul (jdiff_coord 2 ξ)),
    jpderiv_mul hjA.fun_neg (jdiff_coord 5 ξ), jpderiv_neg,
    jpderiv_mul hjAp (jdiff_coord 2 ξ),
    jpderiv_time_fn hA0, jpderiv_time_fn hAp, jpderiv_coord, jpderiv_coord]
  fin_cases k <;> simp

private lemma jpderiv_symPhi7 {A : ℝ → ℝ} {ξ : Jet1} (hA : ContDiffAt ℝ 2 A (ξ 0)) (k : Fin 7) :
    jpderiv k (symPhi7 A) ξ =
      (if (0 : Fin 7) = k then -deriv A (ξ 0) * ξ 6 - deriv (deriv A) (ξ 0) * ξ 1 else 0) +
        (if (1 : Fin 7) = k then -deriv A (ξ 0) else 0) +
        (if (6 : Fin 7) = k then -A (ξ 0) else 0) := by
  have hA0 : DifferentiableAt ℝ A (ξ 0) := hA.differentiableAt (by norm_num)
  have hAp : DifferentiableAt ℝ (deriv A) (ξ 0) :=
    (contDiffAt_deriv_of hA (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let proj0 : Jet1 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have hjA : DifferentiableAt ℝ (fun η : Jet1 ↦ A (η 0)) ξ :=
    hA0.comp (f := proj0) ξ proj0.differentiableAt
  have hjAp : DifferentiableAt ℝ (fun η : Jet1 ↦ deriv A (η 0)) ξ :=
    hAp.comp (f := proj0) ξ proj0.differentiableAt
  rw [show symPhi7 A = fun η ↦ (-A (η 0)) * η 6 - deriv A (η 0) * η 1 from
      funext (symPhi7_def A),
    jpderiv_sub (hjA.fun_neg.fun_mul (jdiff_coord 6 ξ)) (hjAp.fun_mul (jdiff_coord 1 ξ)),
    jpderiv_mul hjA.fun_neg (jdiff_coord 6 ξ), jpderiv_neg,
    jpderiv_mul hjAp (jdiff_coord 1 ξ),
    jpderiv_time_fn hA0, jpderiv_time_fn hAp, jpderiv_coord, jpderiv_coord]
  fin_cases k <;> simp

private lemma jpderiv_symPhi8 {A : ℝ → ℝ} {ξ : Jet1} (hA : DifferentiableAt ℝ A (ξ 0))
    (k : Fin 7) :
    jpderiv k (symPhi8 A) ξ = if (0 : Fin 7) = k then deriv A (ξ 0) else 0 := by
  rw [show symPhi8 A = fun η ↦ A (η 0) from funext (symPhi8_def A), jpderiv_time_fn hA]

/-- Lie bracket `[φ₁, φ₂] = -φ₂`. -/
theorem symPhi_evoBracket_1_2 (ξ : Jet1) : evoBracket symPhi1 symPhi2 ξ = -symPhi2 ξ := by
  simp only [evoBracket_def, symPhi1_def, symPhi2_def, jpderiv_symPhi1, jpderiv_symPhi2]
  norm_num

/-- Lie bracket `[φ₁, φ₃] = 0`. -/
theorem symPhi_evoBracket_1_3 (ξ : Jet1) : evoBracket symPhi1 symPhi3 ξ = 0 := by
  simp only [evoBracket_def, symPhi1_def, symPhi3_def, jpderiv_symPhi1, jpderiv_symPhi3]
  norm_num; ring

/-- Lie bracket `[φ₁, φ₄] = φ₄`. -/
theorem symPhi_evoBracket_1_4 (ξ : Jet1) : evoBracket symPhi1 symPhi4 ξ = symPhi4 ξ := by
  simp only [evoBracket_def, symPhi1_def, symPhi4_def, jpderiv_symPhi1, jpderiv_symPhi4]
  norm_num; ring

/-- Lie bracket `[φ₁, φ₅] = 0`. -/
theorem symPhi_evoBracket_1_5 (ξ : Jet1) : evoBracket symPhi1 symPhi5 ξ = 0 := by
  simp only [evoBracket_def, symPhi1_def, symPhi5_def, jpderiv_symPhi1, jpderiv_symPhi5]
  norm_num; ring

/-- Lie bracket `[φ₁, φ₆(A)] = φ₆(t ↦ t A'(t))`. -/
theorem symPhi_evoBracket_1_6 {A : ℝ → ℝ} {ξ : Jet1} (hA : ContDiffAt ℝ 2 A (ξ 0)) :
    evoBracket symPhi1 (symPhi6 A) ξ = symPhi6 (fun t ↦ t * deriv A t) ξ := by
  have hAp : DifferentiableAt ℝ (deriv A) (ξ 0) :=
    (contDiffAt_deriv_of hA (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd : deriv (fun t ↦ t * deriv A t) (ξ 0) =
      deriv A (ξ 0) + ξ 0 * deriv (deriv A) (ξ 0) := by
    have h := ((hasDerivAt_id (ξ 0)).mul hAp.hasDerivAt).deriv
    simpa [Pi.mul_def] using h
  simp only [evoBracket_def, symPhi1_def, symPhi6_def, jpderiv_symPhi1, jpderiv_symPhi6 hA, hd]
  norm_num; ring

/-- Lie bracket `[φ₁, φ₇(A)] = φ₇(t ↦ t A'(t))`. -/
theorem symPhi_evoBracket_1_7 {A : ℝ → ℝ} {ξ : Jet1} (hA : ContDiffAt ℝ 2 A (ξ 0)) :
    evoBracket symPhi1 (symPhi7 A) ξ = symPhi7 (fun t ↦ t * deriv A t) ξ := by
  have hAp : DifferentiableAt ℝ (deriv A) (ξ 0) :=
    (contDiffAt_deriv_of hA (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd : deriv (fun t ↦ t * deriv A t) (ξ 0) =
      deriv A (ξ 0) + ξ 0 * deriv (deriv A) (ξ 0) := by
    have h := ((hasDerivAt_id (ξ 0)).mul hAp.hasDerivAt).deriv
    simpa [Pi.mul_def] using h
  simp only [evoBracket_def, symPhi1_def, symPhi7_def, jpderiv_symPhi1, jpderiv_symPhi7 hA, hd]
  norm_num; ring

/-- Lie bracket `[φ₁, φ₈(A)] = φ₈(t ↦ t A'(t) + A(t))`. -/
theorem symPhi_evoBracket_1_8 {A : ℝ → ℝ} {ξ : Jet1} (hA : DifferentiableAt ℝ A (ξ 0)) :
    evoBracket symPhi1 (symPhi8 A) ξ = symPhi8 (fun t ↦ t * deriv A t + A t) ξ := by
  simp only [evoBracket_def, symPhi1_def, symPhi8_def, jpderiv_symPhi1, jpderiv_symPhi8 hA]
  norm_num; ring

/-- Lie bracket `[φ₂, φ₃] = 0`. -/
theorem symPhi_evoBracket_2_3 (ξ : Jet1) : evoBracket symPhi2 symPhi3 ξ = 0 := by
  simp only [evoBracket_def, symPhi2_def, symPhi3_def, jpderiv_symPhi2, jpderiv_symPhi3]
  norm_num

/-- Lie bracket `[φ₂, φ₄] = φ₃`. -/
theorem symPhi_evoBracket_2_4 (ξ : Jet1) : evoBracket symPhi2 symPhi4 ξ = symPhi3 ξ := by
  simp only [evoBracket_def, symPhi2_def, symPhi4_def, symPhi3_def, jpderiv_symPhi2,
    jpderiv_symPhi4]
  norm_num

/-- Lie bracket `[φ₂, φ₅] = 0`. -/
theorem symPhi_evoBracket_2_5 (ξ : Jet1) : evoBracket symPhi2 symPhi5 ξ = 0 := by
  simp only [evoBracket_def, symPhi2_def, symPhi5_def, jpderiv_symPhi2, jpderiv_symPhi5]
  norm_num

/-- Lie bracket `[φ₂, φ₆(A)] = φ₆(A')`. -/
theorem symPhi_evoBracket_2_6 {A : ℝ → ℝ} {ξ : Jet1} (hA : ContDiffAt ℝ 2 A (ξ 0)) :
    evoBracket symPhi2 (symPhi6 A) ξ = symPhi6 (deriv A) ξ := by
  simp only [evoBracket_def, symPhi2_def, symPhi6_def, jpderiv_symPhi2, jpderiv_symPhi6 hA]
  norm_num

/-- Lie bracket `[φ₂, φ₇(A)] = φ₇(A')`. -/
theorem symPhi_evoBracket_2_7 {A : ℝ → ℝ} {ξ : Jet1} (hA : ContDiffAt ℝ 2 A (ξ 0)) :
    evoBracket symPhi2 (symPhi7 A) ξ = symPhi7 (deriv A) ξ := by
  simp only [evoBracket_def, symPhi2_def, symPhi7_def, jpderiv_symPhi2, jpderiv_symPhi7 hA]
  norm_num; ring

/-- Lie bracket `[φ₂, φ₈(A)] = φ₈(A')`. -/
theorem symPhi_evoBracket_2_8 {A : ℝ → ℝ} {ξ : Jet1} (hA : DifferentiableAt ℝ A (ξ 0)) :
    evoBracket symPhi2 (symPhi8 A) ξ = symPhi8 (deriv A) ξ := by
  simp only [evoBracket_def, symPhi2_def, symPhi8_def, jpderiv_symPhi2, jpderiv_symPhi8 hA]
  norm_num

/-- Lie bracket `[φ₃, φ₄] = 0`. -/
theorem symPhi_evoBracket_3_4 (ξ : Jet1) : evoBracket symPhi3 symPhi4 ξ = 0 := by
  simp only [evoBracket_def, symPhi3_def, symPhi4_def, jpderiv_symPhi3, jpderiv_symPhi4]
  norm_num; ring

/-- Lie bracket `[φ₃, φ₅] = 0`. -/
theorem symPhi_evoBracket_3_5 (ξ : Jet1) : evoBracket symPhi3 symPhi5 ξ = 0 := by
  simp only [evoBracket_def, symPhi3_def, symPhi5_def, jpderiv_symPhi3, jpderiv_symPhi5]
  norm_num; ring

/-- Lie bracket `[φ₃, φ₆(A)] = -φ₆(A)`. -/
theorem symPhi_evoBracket_3_6 {A : ℝ → ℝ} {ξ : Jet1} (hA : ContDiffAt ℝ 2 A (ξ 0)) :
    evoBracket symPhi3 (symPhi6 A) ξ = -symPhi6 A ξ := by
  simp only [evoBracket_def, symPhi3_def, symPhi6_def, jpderiv_symPhi3, jpderiv_symPhi6 hA]
  norm_num; ring

/-- Lie bracket `[φ₃, φ₇(A)] = φ₇(A)`. -/
theorem symPhi_evoBracket_3_7 {A : ℝ → ℝ} {ξ : Jet1} (hA : ContDiffAt ℝ 2 A (ξ 0)) :
    evoBracket symPhi3 (symPhi7 A) ξ = symPhi7 A ξ := by
  simp only [evoBracket_def, symPhi3_def, symPhi7_def, jpderiv_symPhi3, jpderiv_symPhi7 hA]
  norm_num; ring

/-- Lie bracket `[φ₃, φ₈(A)] = 0`. -/
theorem symPhi_evoBracket_3_8 {A : ℝ → ℝ} {ξ : Jet1} (hA : DifferentiableAt ℝ A (ξ 0)) :
    evoBracket symPhi3 (symPhi8 A) ξ = 0 := by
  simp only [evoBracket_def, jpderiv_symPhi3, jpderiv_symPhi8 hA]; norm_num

/-- Lie bracket `[φ₄, φ₅] = 0`. -/
theorem symPhi_evoBracket_4_5 (ξ : Jet1) : evoBracket symPhi4 symPhi5 ξ = 0 := by
  simp only [evoBracket_def, symPhi4_def, symPhi5_def, jpderiv_symPhi4, jpderiv_symPhi5]
  norm_num; ring

/-- Lie bracket `[φ₄, φ₆(A)] = -φ₆(t ↦ t A(t))`. -/
theorem symPhi_evoBracket_4_6 {A : ℝ → ℝ} {ξ : Jet1} (hA : ContDiffAt ℝ 2 A (ξ 0)) :
    evoBracket symPhi4 (symPhi6 A) ξ = -symPhi6 (fun t ↦ t * A t) ξ := by
  have hA0 : DifferentiableAt ℝ A (ξ 0) := hA.differentiableAt (by norm_num)
  have hd : deriv (fun t ↦ t * A t) (ξ 0) = A (ξ 0) + ξ 0 * deriv A (ξ 0) := by
    have h := ((hasDerivAt_id (ξ 0)).mul hA0.hasDerivAt).deriv
    simpa [Pi.mul_def] using h
  simp only [evoBracket_def, symPhi4_def, symPhi6_def, jpderiv_symPhi4, jpderiv_symPhi6 hA, hd]
  norm_num; ring

/-- Lie bracket `[φ₄, φ₇(A)] = φ₇(t ↦ t A(t))`. -/
theorem symPhi_evoBracket_4_7 {A : ℝ → ℝ} {ξ : Jet1} (hA : ContDiffAt ℝ 2 A (ξ 0)) :
    evoBracket symPhi4 (symPhi7 A) ξ = symPhi7 (fun t ↦ t * A t) ξ := by
  have hA0 : DifferentiableAt ℝ A (ξ 0) := hA.differentiableAt (by norm_num)
  have hd : deriv (fun t ↦ t * A t) (ξ 0) = A (ξ 0) + ξ 0 * deriv A (ξ 0) := by
    have h := ((hasDerivAt_id (ξ 0)).mul hA0.hasDerivAt).deriv
    simpa [Pi.mul_def] using h
  simp only [evoBracket_def, symPhi4_def, symPhi7_def, jpderiv_symPhi4, jpderiv_symPhi7 hA, hd]
  norm_num; ring

/-- Lie bracket `[φ₄, φ₈(A)] = 0`. -/
theorem symPhi_evoBracket_4_8 {A : ℝ → ℝ} {ξ : Jet1} (hA : DifferentiableAt ℝ A (ξ 0)) :
    evoBracket symPhi4 (symPhi8 A) ξ = 0 := by
  simp only [evoBracket_def, jpderiv_symPhi4, jpderiv_symPhi8 hA]; norm_num

/-- Lie bracket `[φ₅, φ₆(A)] = -φ₆(A)`. -/
theorem symPhi_evoBracket_5_6 {A : ℝ → ℝ} {ξ : Jet1} (hA : ContDiffAt ℝ 2 A (ξ 0)) :
    evoBracket symPhi5 (symPhi6 A) ξ = -symPhi6 A ξ := by
  simp only [evoBracket_def, symPhi5_def, symPhi6_def, jpderiv_symPhi5, jpderiv_symPhi6 hA]
  norm_num; ring

/-- Lie bracket `[φ₅, φ₇(A)] = -φ₇(A)`. -/
theorem symPhi_evoBracket_5_7 {A : ℝ → ℝ} {ξ : Jet1} (hA : ContDiffAt ℝ 2 A (ξ 0)) :
    evoBracket symPhi5 (symPhi7 A) ξ = -symPhi7 A ξ := by
  simp only [evoBracket_def, symPhi5_def, symPhi7_def, jpderiv_symPhi5, jpderiv_symPhi7 hA]
  norm_num; ring

/-- Lie bracket `[φ₅, φ₈(A)] = φ₈(t ↦ -2 A(t))`. -/
theorem symPhi_evoBracket_5_8 {A : ℝ → ℝ} {ξ : Jet1} (hA : DifferentiableAt ℝ A (ξ 0)) :
    evoBracket symPhi5 (symPhi8 A) ξ = symPhi8 (fun t ↦ -2 * A t) ξ := by
  simp only [evoBracket_def, symPhi8_def, jpderiv_symPhi5, jpderiv_symPhi8 hA]; norm_num; ring

/-- Lie bracket `[φ₆(A₁), φ₆(A₂)] = 0`. -/
theorem symPhi_evoBracket_6_6 {A₁ A₂ : ℝ → ℝ} {ξ : Jet1}
    (hA₁ : ContDiffAt ℝ 2 A₁ (ξ 0)) (hA₂ : ContDiffAt ℝ 2 A₂ (ξ 0)) :
    evoBracket (symPhi6 A₁) (symPhi6 A₂) ξ = 0 := by
  simp only [evoBracket_def, jpderiv_symPhi6 hA₁, jpderiv_symPhi6 hA₂]; norm_num

/-- Lie bracket `[φ₆(A), φ₇(B)] = -φ₈((A B)')`. -/
theorem symPhi_evoBracket_6_7 {A B : ℝ → ℝ} {ξ : Jet1}
    (hA : ContDiffAt ℝ 2 A (ξ 0)) (hB : ContDiffAt ℝ 2 B (ξ 0)) :
    evoBracket (symPhi6 A) (symPhi7 B) ξ = -symPhi8 (deriv (fun t ↦ A t * B t)) ξ := by
  have hd : deriv (fun t ↦ A t * B t) (ξ 0) = deriv A (ξ 0) * B (ξ 0) + A (ξ 0) * deriv B (ξ 0) :=
    deriv_fun_mul (hA.differentiableAt (by norm_num)) (hB.differentiableAt (by norm_num))
  simp only [evoBracket_def, symPhi8_def, jpderiv_symPhi6 hA, jpderiv_symPhi7 hB, hd]
  norm_num; ring

/-- Lie bracket `[φ₆(A), φ₈(B)] = 0`. -/
theorem symPhi_evoBracket_6_8 {A B : ℝ → ℝ} {ξ : Jet1}
    (hA : ContDiffAt ℝ 2 A (ξ 0)) (hB : DifferentiableAt ℝ B (ξ 0)) :
    evoBracket (symPhi6 A) (symPhi8 B) ξ = 0 := by
  simp only [evoBracket_def, jpderiv_symPhi6 hA, jpderiv_symPhi8 hB]; norm_num

/-- Lie bracket `[φ₇(B₁), φ₇(B₂)] = 0`. -/
theorem symPhi_evoBracket_7_7 {B₁ B₂ : ℝ → ℝ} {ξ : Jet1}
    (hB₁ : ContDiffAt ℝ 2 B₁ (ξ 0)) (hB₂ : ContDiffAt ℝ 2 B₂ (ξ 0)) :
    evoBracket (symPhi7 B₁) (symPhi7 B₂) ξ = 0 := by
  simp only [evoBracket_def, jpderiv_symPhi7 hB₁, jpderiv_symPhi7 hB₂]; norm_num

/-- Lie bracket `[φ₇(A), φ₈(B)] = 0`. -/
theorem symPhi_evoBracket_7_8 {A B : ℝ → ℝ} {ξ : Jet1}
    (hA : ContDiffAt ℝ 2 A (ξ 0)) (hB : DifferentiableAt ℝ B (ξ 0)) :
    evoBracket (symPhi7 A) (symPhi8 B) ξ = 0 := by
  simp only [evoBracket_def, jpderiv_symPhi7 hA, jpderiv_symPhi8 hB]; norm_num

/-- Lie bracket `[φ₈(A₁), φ₈(A₂)] = 0`. -/
theorem symPhi_evoBracket_8_8 {A₁ A₂ : ℝ → ℝ} {ξ : Jet1}
    (hA₁ : DifferentiableAt ℝ A₁ (ξ 0)) (hA₂ : DifferentiableAt ℝ A₂ (ξ 0)) :
    evoBracket (symPhi8 A₁) (symPhi8 A₂) ξ = 0 := by
  simp only [evoBracket_def, jpderiv_symPhi8 hA₁, jpderiv_symPhi8 hA₂]; norm_num

end LieBracketTable

end EulerVorticity

end Papers.arxiv_2507_22578

end
