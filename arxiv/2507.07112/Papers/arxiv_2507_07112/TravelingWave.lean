module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Pan-Collantes, "A $\mathcal
   C^\infty$-structure-based approach to traveling wave solutions of the gKdV equation",
   arXiv:2507.07112, https://arxiv.org/abs/2507.07112. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_07112.CInfStructure

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Traveling Wave Solutions to the Generalized Korteweg--de Vries (gKdV) Equation

This file formalizes Section 3 of Antonio J. Pan-Collantes, *A $\mathcal{C}^\infty$-structures
approach to finding traveling wave solutions of the gKdV equation* (`arXiv:2507.07112`), under
standard Lean axioms.

Applying the traveling-wave ansatz $z = x - c t$, $y(z) = u(x, t)$ reduces the gKdV equation
$u_t + u_{xxx} + a(u) u_x = 0$ to the third-order ordinary differential equation
$-c y_1 + y_3 + a(y) y_1 = 0$ with associated total-derivative vector field
$Z = \partial_z + y_1 \partial_y + y_2 \partial_{y_1} + (c - a(y)) y_1 \partial_{y_2}$ on
$J^2(\mathbb{R}, \mathbb{R}) \cong \mathbb{R}^4$. Using the Lie symmetry $X_1 = \partial_z$ and
solving the determining PDE system for $X_2 = \partial_{y_1} + \eta(z, y, y_1)\partial_{y_2}$
yields $\eta = y_1 / y$ and a $\mathcal{C}^\infty$-structure $(X_1, X_2, X_3)$ on
$\{y \neq 0, y_1 \neq 0\}$. Stepwise integration of the contracted Pfaffian $1$-forms
$\omega_1, \omega_2, \omega_3$ produces the first integrals $I_3, I_2, I_1$ and the implicit and
inverse-function traveling-wave formulas $z - H_3(y; C_2, C_3) = C_1$ and
$u(x, t) = F(x - c t - C_1; C_2, C_3)$.

## Main declarations

* `Papers.arxiv_2507_07112.IsGKdVSolOn`, `Papers.arxiv_2507_07112.travelingWaveAnsatz`,
  `Papers.arxiv_2507_07112.gKdVODERhs`, `Papers.arxiv_2507_07112.gKdVVectorField`: the gKdV
  PDE, traveling-wave reduction, and third-order ODE vector field.
* `Papers.arxiv_2507_07112.gKdVDeterminingPDE_iff`,
  `Papers.arxiv_2507_07112.etaQuot_satisfies_gKdVDeterminingPDE`: determining PDEs for
  $X_2 = \partial_{y_1} + \eta \partial_{y_2}$ and verification of $\eta = y_1 / y$.
* `Papers.arxiv_2507_07112.gKdVCInfStructure`, `Papers.arxiv_2507_07112.isCInfStructureOn_gKdV`,
  `Papers.arxiv_2507_07112.gKdVPfaffianForm_zero`,
  `Papers.arxiv_2507_07112.gKdVPfaffianForm_one`,
  `Papers.arxiv_2507_07112.gKdVPfaffianForm_two`: the $\mathcal{C}^\infty$-structure and
  explicit Pfaffian $1$-forms $\omega_1, \omega_2, \omega_3$.
* `Papers.arxiv_2507_07112.gKdVI3`, `Papers.arxiv_2507_07112.gKdVIota3`,
  `Papers.arxiv_2507_07112.gKdVI2`, `Papers.arxiv_2507_07112.gKdVIota2`,
  `Papers.arxiv_2507_07112.gKdVI1`: nested level-set parametrizations and Pfaffian pullbacks.
* `Papers.arxiv_2507_07112.gKdV_implicit_ode_solution`,
  `Papers.arxiv_2507_07112.gKdV_inverse_travelingWave_solution`: implicit general ODE solution
  and traveling-wave solution theorem.

## Source correspondence

* `main_arxiv.tex`, Section 1 Eq. (1) (lines 179–181) and Section 3 (lines 294–439): ansatz
  Eq. (4) (lines 297–302), ODE Eq. (5) (lines 304–324), determining PDEs Eq. (6)
  (lines 327–343), $\mathcal{C}^\infty$-structure Eq. (7) and $1$-forms Eq. (8)
  (lines 346–363), and stepwise integration Eqs. (9)–(16) (lines 366–439).

## Formalization Notes

None.
-/

public section

noncomputable section

open Set Filter Function Module Bundle VectorField
open scoped Manifold ContDiff Topology

namespace Papers.arxiv_2507_07112

private theorem vec2_val (a b : ℝ) :
    (![a, b] : Fin 2 → ℝ) 0 = a ∧ (![a, b] : Fin 2 → ℝ) 1 = b := ⟨rfl, rfl⟩

private theorem vec3_val (a b c : ℝ) :
    (![a, b, c] : Fin 3 → ℝ) 0 = a ∧ (![a, b, c] : Fin 3 → ℝ) 1 = b ∧
      (![a, b, c] : Fin 3 → ℝ) 2 = c := ⟨rfl, rfl, rfl⟩

private theorem vec4_val (a b c d : ℝ) :
    (![a, b, c, d] : Fin 4 → ℝ) 0 = a ∧ (![a, b, c, d] : Fin 4 → ℝ) 1 = b ∧
      (![a, b, c, d] : Fin 4 → ℝ) 2 = c ∧ (![a, b, c, d] : Fin 4 → ℝ) 3 = d :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem hasFDerivAt_proj {n : ℕ} (j : Fin n) (p : Fin n → ℝ) :
    HasFDerivAt (fun q : Fin n → ℝ ↦ q j)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) p :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).hasFDerivAt

/-! ### 1. The gKdV PDE, traveling wave ansatz, and third-order ODE -/

/-- Classical solution of the generalized Korteweg--de Vries (gKdV) PDE
$u_t + u_{xxx} + a(u) u_x = 0$ on an open set $\Omega \subseteq \mathbb{R}^2$. -/
def IsGKdVSolOn (a : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  IsOpen Ω ∧
    (∀ q ∈ Ω, DifferentiableAt ℝ (fun s ↦ u q.1 s) q.2) ∧
    (∀ q ∈ Ω, ContDiffAt ℝ 3 (fun ξ ↦ u ξ q.2) q.1) ∧
    ContinuousOn (fun q : ℝ × ℝ ↦ deriv (fun s ↦ u q.1 s) q.2) Ω ∧
    ContinuousOn (fun q : ℝ × ℝ ↦ deriv (fun ξ ↦ u ξ q.2) q.1) Ω ∧
    ContinuousOn (fun q : ℝ × ℝ ↦ iteratedDeriv 3 (fun ξ ↦ u ξ q.2) q.1) Ω ∧
    ∀ q ∈ Ω,
      deriv (fun s ↦ u q.1 s) q.2 +
        iteratedDeriv 3 (fun ξ ↦ u ξ q.2) q.1 +
        a (u q.1 q.2) * deriv (fun ξ ↦ u ξ q.2) q.1 = 0

/-- Unfolding characterization of `IsGKdVSolOn`. -/
theorem isGKdVSolOn_iff {a : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} :
    IsGKdVSolOn a u Ω ↔
      IsOpen Ω ∧
        (∀ q ∈ Ω, DifferentiableAt ℝ (fun s ↦ u q.1 s) q.2) ∧
        (∀ q ∈ Ω, ContDiffAt ℝ 3 (fun ξ ↦ u ξ q.2) q.1) ∧
        ContinuousOn (fun q : ℝ × ℝ ↦ deriv (fun s ↦ u q.1 s) q.2) Ω ∧
        ContinuousOn (fun q : ℝ × ℝ ↦ deriv (fun ξ ↦ u ξ q.2) q.1) Ω ∧
        ContinuousOn (fun q : ℝ × ℝ ↦ iteratedDeriv 3 (fun ξ ↦ u ξ q.2) q.1) Ω ∧
        ∀ q ∈ Ω,
          deriv (fun s ↦ u q.1 s) q.2 +
            iteratedDeriv 3 (fun ξ ↦ u ξ q.2) q.1 +
            a (u q.1 q.2) * deriv (fun ξ ↦ u ξ q.2) q.1 = 0 := by rfl

/-- Traveling-wave ansatz $u(x, t) = y(x - c t)$ with wave speed $c \in \mathbb{R}$. -/
def travelingWaveAnsatz (c : ℝ) (y : ℝ → ℝ) (x t : ℝ) : ℝ := y (x - c * t)

/-- Unfolding formula for `travelingWaveAnsatz`. -/
theorem travelingWaveAnsatz_def (c : ℝ) (y : ℝ → ℝ) :
    travelingWaveAnsatz c y = fun x t : ℝ ↦ y (x - c * t) := by rfl

/-- Pointwise evaluation of `travelingWaveAnsatz`. -/
@[simp, grind =]
theorem travelingWaveAnsatz_apply (c : ℝ) (y : ℝ → ℝ) (x t : ℝ) :
    travelingWaveAnsatz c y x t = y (x - c * t) := by rfl

/-- Right-hand side $\phi(z, y, y_1, y_2) = (c - a(y)) y_1$ of the third-order traveling-wave ODE
$y_3 = (c - a(y)) y_1$ on $J^2(\mathbb{R}, \mathbb{R})$. -/
def gKdVODERhs (a : ℝ → ℝ) (c : ℝ) (p : JetSpace 3) : ℝ := (c - a (p 1)) * p 2

/-- Unfolding formula for `gKdVODERhs`. -/
theorem gKdVODERhs_def (a : ℝ → ℝ) (c : ℝ) :
    gKdVODERhs a c = fun p : JetSpace 3 ↦ (c - a (p 1)) * p 2 := by rfl

/-- Pointwise evaluation of `gKdVODERhs`. -/
@[simp, grind =]
theorem gKdVODERhs_apply (a : ℝ → ℝ) (c : ℝ) (p : JetSpace 3) :
    gKdVODERhs a c p = (c - a (p 1)) * p 2 := by rfl

/-- Total-derivative vector field $Z = \partial_z + y_1 \partial_y + y_2 \partial_{y_1} +
(c - a(y)) y_1 \partial_{y_2}$ associated to the traveling-wave gKdV ODE. -/
def gKdVVectorField (a : ℝ → ℝ) (c : ℝ) : JetSpace 3 → JetSpace 3 :=
  odeVectorField (gKdVODERhs a c)

/-- Unfolding formula for `gKdVVectorField`. -/
theorem gKdVVectorField_def (a : ℝ → ℝ) (c : ℝ) :
    gKdVVectorField a c = odeVectorField (gKdVODERhs a c) := by rfl

/-- Explicit $4$-tuple formula for `gKdVVectorField`. -/
theorem gKdVVectorField_apply (a : ℝ → ℝ) (c : ℝ) (p : JetSpace 3) :
    gKdVVectorField a c p = ![1, p 2, p 3, (c - a (p 1)) * p 2] :=
  odeVectorField_three (gKdVODERhs a c) p

private theorem iteratedDeriv_comp_sub_const (y : ℝ → ℝ) (d : ℝ) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun ξ ↦ y (ξ - d)) x = iteratedDeriv k y (x - d) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ, show iteratedDeriv k (fun ξ ↦ y (ξ - d)) =
      fun ξ ↦ iteratedDeriv k y (ξ - d) from funext ih]
    by_cases hd : DifferentiableAt ℝ (iteratedDeriv k y) (x - d)
    · have hsub : HasDerivAt (fun ξ : ℝ ↦ ξ - d) 1 x := (hasDerivAt_id x).sub_const d
      have hc : HasDerivAt (iteratedDeriv k y ∘ fun ξ : ℝ ↦ ξ - d)
          (deriv (iteratedDeriv k y) (x - d) * 1) x :=
        hd.hasDerivAt.comp x hsub
      simpa [Function.comp_def] using hc.deriv
    · have hnd : ¬ DifferentiableAt ℝ (fun ξ : ℝ ↦ iteratedDeriv k y (ξ - d)) x := by
        intro hdiff
        have hadd : DifferentiableAt ℝ (fun ξ : ℝ ↦ ξ + d) (x - d) :=
          ((hasDerivAt_id (x - d)).add_const d).differentiableAt
        have hx : x - d + d = x := sub_add_cancel x d
        have hback : DifferentiableAt ℝ ((fun ξ : ℝ ↦ iteratedDeriv k y (ξ - d)) ∘
            fun ξ : ℝ ↦ ξ + d) (x - d) :=
          (hx.symm ▸ hdiff).comp (x - d) hadd
        simp only [Function.comp_def, add_sub_cancel_right] at hback
        exact hd hback
      rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd]

/-- On an open set $J \subseteq \mathbb{R}$, a $\mathcal{C}^3$ function $y$ solves
`IsODESolutionOn (gKdVODERhs a c) Set.univ y J` iff $-c y'(z) + y'''(z) + a(y(z)) y'(z) = 0$ on
$J$. -/
theorem isODESolutionOn_gKdV_iff {a : ℝ → ℝ} {c : ℝ} {y : ℝ → ℝ} {J : Set ℝ}
    (hJ : IsOpen J) (hy : ContDiffOn ℝ 3 y J) :
    IsODESolutionOn (gKdVODERhs a c) Set.univ y J ↔
      ∀ z ∈ J, -c * deriv y z + iteratedDeriv 3 y z + a (y z) * deriv y z = 0 := by
  rw [isODESolutionOn_iff]
  have h2 : (2 : Fin 4) = (1 : Fin 3).succ := by decide
  refine ⟨fun ⟨_, _, hode⟩ z hz ↦ ?_, fun hode ↦ ⟨hy, fun _ _ ↦ trivial, fun z hz ↦ ?_⟩⟩
  · have h := hode z hz
    rw [iteratedDerivWithin_of_isOpen hJ hz, jetProlong_eq_univ_of_isOpen y hJ hz,
      gKdVODERhs_apply, jetProlong_one 2, h2, jetProlong_succ, iteratedDerivWithin_univ] at h
    simp only [Fin.val_one, iteratedDeriv_one] at h
    linarith
  · rw [iteratedDerivWithin_of_isOpen hJ hz, jetProlong_eq_univ_of_isOpen y hJ hz,
      gKdVODERhs_apply, jetProlong_one 2, h2, jetProlong_succ, iteratedDerivWithin_univ]
    simp only [Fin.val_one, iteratedDeriv_one]
    linarith [hode z hz]

/-- **Traveling-wave PDE–ODE equivalence**: for $y \in \mathcal{C}^3(J)$ on an open set
$J \subseteq \mathbb{R}$, $u(x, t) = y(x - c t)$ solves the gKdV PDE on
$\{(x, t) \mid x - c t \in J\}$ iff $y$ solves $-c y'(z) + y'''(z) + a(y(z)) y'(z) = 0$ on $J$. -/
theorem isGKdVSolOn_travelingWaveAnsatz_iff {a : ℝ → ℝ} {c : ℝ} {y : ℝ → ℝ} {J : Set ℝ}
    (hJ : IsOpen J) (hy : ContDiffOn ℝ 3 y J) :
    IsGKdVSolOn a (travelingWaveAnsatz c y) {q : ℝ × ℝ | q.1 - c * q.2 ∈ J} ↔
      ∀ z ∈ J, -c * deriv y z + iteratedDeriv 3 y z + a (y z) * deriv y z = 0 := by
  set Ω : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 - c * q.2 ∈ J}
  have hshift : Continuous fun q : ℝ × ℝ ↦ q.1 - c * q.2 :=
    continuous_fst.sub (continuous_const.mul continuous_snd)
  have hy1_diff : ∀ z ∈ J, DifferentiableAt ℝ y z := fun z hz ↦
    (hy.differentiableOn (by decide) z hz).differentiableAt (hJ.mem_nhds hz)
  have hderiv_t : ∀ q ∈ Ω,
      HasDerivAt (fun s ↦ travelingWaveAnsatz c y q.1 s) (-c * deriv y (q.1 - c * q.2)) q.2 := by
    intro q hq
    have hlin : HasDerivAt (fun s : ℝ ↦ q.1 - c * s) (-c) q.2 := by
      simpa using ((hasDerivAt_id q.2).const_mul c).const_sub q.1
    have hc : HasDerivAt (fun s : ℝ ↦ y (q.1 - c * s)) (deriv y (q.1 - c * q.2) * (-c)) q.2 :=
      (hy1_diff _ hq).hasDerivAt.comp q.2 hlin
    simpa [travelingWaveAnsatz_def, mul_comm] using hc
  have hderiv_x : ∀ q ∈ Ω, deriv (fun ξ ↦ travelingWaveAnsatz c y ξ q.2) q.1 =
      deriv y (q.1 - c * q.2) := fun q _ ↦ by
    simpa [travelingWaveAnsatz_apply, iteratedDeriv_one] using
      iteratedDeriv_comp_sub_const y (c * q.2) 1 q.1
  have hderiv_xxx : ∀ q ∈ Ω, iteratedDeriv 3 (fun ξ ↦ travelingWaveAnsatz c y ξ q.2) q.1 =
      iteratedDeriv 3 y (q.1 - c * q.2) := fun q _ ↦
    iteratedDeriv_comp_sub_const y (c * q.2) 3 q.1
  refine ⟨fun hsol z hz ↦ ?_, fun hode ↦ ?_⟩
  · have hz0 : (z, (0 : ℝ)) ∈ Ω := by simp [Ω, hz]
    have hpde := hsol.2.2.2.2.2.2 (z, 0) hz0
    rw [(hderiv_t (z, 0) hz0).deriv, hderiv_x (z, 0) hz0, hderiv_xxx (z, 0) hz0] at hpde
    simpa [travelingWaveAnsatz_apply] using hpde
  · have hy_cd1 : ContinuousOn (deriv y) J :=
      (hy.continuousOn_iteratedDerivWithin (m := 1) (by decide) hJ.uniqueDiffOn).congr
        fun z hz ↦ by rw [iteratedDerivWithin_of_isOpen hJ hz, iteratedDeriv_one]
    have hy_cd3 : ContinuousOn (iteratedDeriv 3 y) J :=
      (hy.continuousOn_iteratedDerivWithin (m := 3) le_rfl hJ.uniqueDiffOn).congr
        fun z hz ↦ (iteratedDerivWithin_of_isOpen hJ hz).symm
    refine ⟨hJ.preimage hshift, fun q hq ↦ (hderiv_t q hq).differentiableAt, fun q hq ↦
      (hy.contDiffAt (hJ.mem_nhds hq)).comp q.1 (contDiff_id.sub contDiff_const).contDiffAt,
      (continuousOn_const.mul (hy_cd1.comp hshift.continuousOn fun _ h ↦ h)).congr
        fun q hq ↦ (hderiv_t q hq).deriv,
      (hy_cd1.comp hshift.continuousOn fun _ h ↦ h).congr fun q hq ↦ hderiv_x q hq,
      (hy_cd3.comp hshift.continuousOn fun _ h ↦ h).congr fun q hq ↦ hderiv_xxx q hq,
      fun q hq ↦ ?_⟩
    rw [(hderiv_t q hq).deriv, hderiv_x q hq, hderiv_xxx q hq]
    exact hode (q.1 - c * q.2) hq

/-- Equivalence between traveling-wave gKdV PDE solutions and third-order ODE solutions. -/
theorem isGKdVSolOn_travelingWaveAnsatz_iff_isODESolutionOn {a : ℝ → ℝ} {c : ℝ} {y : ℝ → ℝ}
    {J : Set ℝ} (hJ : IsOpen J) (hy : ContDiffOn ℝ 3 y J) :
    IsGKdVSolOn a (travelingWaveAnsatz c y) {q : ℝ × ℝ | q.1 - c * q.2 ∈ J} ↔
      IsODESolutionOn (gKdVODERhs a c) Set.univ y J :=
  (isGKdVSolOn_travelingWaveAnsatz_iff hJ hy).trans (isODESolutionOn_gKdV_iff hJ hy).symm

/-! ### 2. Lie symmetry $X_1 = \partial_z$ and determining PDEs for $X_2$ -/

/-- First vector field $X_1 = \partial_z$ of the gKdV $\mathcal{C}^\infty$-structure. -/
def gKdVX1 : JetSpace 3 → JetSpace 3 := coordVecField 0

/-- Unfolding formula for `gKdVX1`. -/
theorem gKdVX1_def : gKdVX1 = coordVecField 0 := by rfl

/-- Evaluation of `gKdVX1`. -/
@[simp, grind =]
theorem gKdVX1_apply (p : JetSpace 3) : gKdVX1 p = Pi.single 0 1 := by
  rw [gKdVX1_def, coordVecField_apply]

/-- Ansatz $X_2 = \partial_{y_1} + \eta(z, y, y_1) \partial_{y_2}$ for the second vector field. -/
def gKdVAnsatzX2 (η : JetSpace 3 → ℝ) (p : JetSpace 3) : JetSpace 3 := ![0, 0, 1, η p]

/-- Unfolding formula for `gKdVAnsatzX2`. -/
theorem gKdVAnsatzX2_def (η : JetSpace 3 → ℝ) :
    gKdVAnsatzX2 η = fun p : JetSpace 3 ↦ ![0, 0, 1, η p] := by rfl

/-- Evaluation of `gKdVAnsatzX2`. -/
@[simp, grind =]
theorem gKdVAnsatzX2_apply (η : JetSpace 3 → ℝ) (p : JetSpace 3) :
    gKdVAnsatzX2 η p = ![0, 0, 1, η p] := by rfl

/-- Third vector field $X_3 = \partial_{y_2}$ of the gKdV $\mathcal{C}^\infty$-structure. -/
def gKdVX3 : JetSpace 3 → JetSpace 3 := coordVecField 3

/-- Unfolding formula for `gKdVX3`. -/
theorem gKdVX3_def : gKdVX3 = coordVecField 3 := by rfl

/-- Evaluation of `gKdVX3`. -/
@[simp, grind =]
theorem gKdVX3_apply (p : JetSpace 3) : gKdVX3 p = Pi.single 3 1 := by
  rw [gKdVX3_def, coordVecField_apply]

/-- $X_1 = \partial_z$ is a Lie symmetry of the autonomous gKdV ODE vector field $Z$:
$[\partial_z, Z] = 0$. -/
theorem lieBracket_gKdVX1_gKdVVectorField {a : ℝ → ℝ} (ha : Differentiable ℝ a) (c : ℝ) :
    VectorField.lieBracket ℝ gKdVX1 (gKdVVectorField a c) = 0 := by
  funext p
  rw [gKdVX1_def, lieBracket_coordVecField_left, Pi.zero_apply]
  have hd : DifferentiableAt ℝ (gKdVVectorField a c) p := by
    rw [show gKdVVectorField a c = fun q : JetSpace 3 ↦
      ![1, q 2, q 3, (c - a (q 1)) * q 2] from funext (gKdVVectorField_apply a c),
      differentiableAt_pi]
    intro j; fin_cases j
    · exact differentiableAt_const 1
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2).differentiableAt
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3).differentiableAt
    · exact ((differentiableAt_const c).sub (ha.differentiableAt.comp p
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).differentiableAt)).mul
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2).differentiableAt
  have h0 : p + (0 : ℝ) • Pi.single (0 : Fin (3 + 1)) (1 : ℝ) = p := by simp
  have hcurve : HasDerivAt (fun t : ℝ ↦ p + t • Pi.single (0 : Fin (3 + 1)) (1 : ℝ))
      (Pi.single (0 : Fin (3 + 1)) (1 : ℝ)) (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (Pi.single (0 : Fin (3 + 1)) (1 : ℝ))).const_add p
  have hd0 : HasFDerivAt (gKdVVectorField a c) (fderiv ℝ (gKdVVectorField a c) p)
      (p + (0 : ℝ) • Pi.single (0 : Fin (3 + 1)) (1 : ℝ)) := h0.symm ▸ hd.hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ gKdVVectorField a c (p + t • Pi.single 0 1))
      (fderiv ℝ (gKdVVectorField a c) p (Pi.single 0 1)) 0 :=
    hd0.comp_hasDerivAt (0 : ℝ) hcurve
  have hconst : (fun t : ℝ ↦ gKdVVectorField a c (p + t • Pi.single 0 1)) =
      fun _ ↦ gKdVVectorField a c p := by
    ext t j; fin_cases j <;> simp [gKdVVectorField_apply]
  rw [hconst] at hline
  exact hline.unique (hasDerivAt_const (0 : ℝ) (gKdVVectorField a c p))

private theorem fderiv_gKdVVectorField_ansatzX2 {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (c : ℝ) (η : JetSpace 3 → ℝ) (p : JetSpace 3) :
    fderiv ℝ (gKdVVectorField a c) p (gKdVAnsatzX2 η p) = ![0, 1, η p, c - a (p 1)] := by
  have hdZ : Differentiable ℝ (gKdVVectorField a c) := by
    rw [gKdVVectorField_def]
    exact differentiableOn_univ.mp ((contDiffOn_odeVectorField (U := Set.univ)
      ((contDiff_const.sub (ha.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (3 + 1) ↦ ℝ) 1).contDiff)).mul
        (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin (3 + 1) ↦ ℝ) 2).contDiff).contDiffOn).differentiableOn
      (by simp))
  have h0 : p + (0 : ℝ) • gKdVAnsatzX2 η p = p := by simp
  have hcurve : HasDerivAt (fun t : ℝ ↦ p + t • gKdVAnsatzX2 η p) (gKdVAnsatzX2 η p) (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (gKdVAnsatzX2 η p)).const_add p
  have hdZ0 : HasFDerivAt (gKdVVectorField a c) (fderiv ℝ (gKdVVectorField a c) p)
      (p + (0 : ℝ) • gKdVAnsatzX2 η p) := h0.symm ▸ (hdZ p).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ gKdVVectorField a c (p + t • gKdVAnsatzX2 η p))
      (fderiv ℝ (gKdVVectorField a c) p (gKdVAnsatzX2 η p)) 0 :=
    hdZ0.comp_hasDerivAt (0 : ℝ) hcurve
  have hcomp : HasDerivAt (fun t : ℝ ↦ gKdVVectorField a c (p + t • gKdVAnsatzX2 η p))
      ![0, 1, η p, c - a (p 1)] 0 := by
    rw [hasDerivAt_pi]
    intro j; fin_cases j
    · change HasDerivAt (fun t : ℝ ↦ gKdVVectorField a c (p + t • gKdVAnsatzX2 η p) 0) _ 0
      simpa [gKdVVectorField_apply] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
    · change HasDerivAt (fun t : ℝ ↦ gKdVVectorField a c (p + t • gKdVAnsatzX2 η p) 1) _ 0
      have heq : (fun t : ℝ ↦ gKdVVectorField a c (p + t • gKdVAnsatzX2 η p) 1) =
          fun t ↦ p 2 + t := by
        ext t; simp only [gKdVVectorField_apply, gKdVAnsatzX2_apply, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, (vec4_val _ _ _ _).2.1, (vec4_val _ _ _ _).2.2.1, mul_one]
      rw [heq]; exact (hasDerivAt_id (0 : ℝ)).const_add (p 2)
    · change HasDerivAt (fun t : ℝ ↦ gKdVVectorField a c (p + t • gKdVAnsatzX2 η p) 2) _ 0
      have heq : (fun t : ℝ ↦ gKdVVectorField a c (p + t • gKdVAnsatzX2 η p) 2) =
          fun t ↦ p 3 + η p * t := by
        ext t; simp only [gKdVVectorField_apply, gKdVAnsatzX2_apply, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, (vec4_val _ _ _ _).2.2.1, (vec4_val _ _ _ _).2.2.2, mul_comm]
      rw [heq]; simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (η p)).const_add (p 3)
    · change HasDerivAt (fun t : ℝ ↦ gKdVVectorField a c (p + t • gKdVAnsatzX2 η p) 3) _ 0
      have heq : (fun t : ℝ ↦ gKdVVectorField a c (p + t • gKdVAnsatzX2 η p) 3) =
          fun t ↦ (c - a (p 1)) * (p 2 + t) := by
        ext t; simp only [gKdVVectorField_apply, gKdVAnsatzX2_apply, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, (vec4_val _ _ _ _).2.1, (vec4_val _ _ _ _).2.2.1,
          (vec4_val _ _ _ _).2.2.2, mul_zero, add_zero, mul_one]
      rw [heq]; simpa using ((hasDerivAt_id (0 : ℝ)).const_add (p 2)).const_mul (c - a (p 1))
  exact hline.unique hcomp

private theorem fderiv_gKdVAnsatzX2_apply {η : JetSpace 3 → ℝ} {p : JetSpace 3}
    (hη : DifferentiableAt ℝ η p) (v : JetSpace 3) :
    fderiv ℝ (gKdVAnsatzX2 η) p v = ![0, 0, 0, fderiv ℝ η p v] := by
  have h0 : p + (0 : ℝ) • v = p := by simp
  have hcurve : HasDerivAt (fun t : ℝ ↦ p + t • v) v (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have hdX2 : DifferentiableAt ℝ (gKdVAnsatzX2 η) p := by
    rw [differentiableAt_pi]; intro j; fin_cases j <;> simp [gKdVAnsatzX2_apply, hη]
  have hdX2_0 : HasFDerivAt (gKdVAnsatzX2 η) (fderiv ℝ (gKdVAnsatzX2 η) p)
      (p + (0 : ℝ) • v) := h0.symm ▸ hdX2.hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ gKdVAnsatzX2 η (p + t • v))
      (fderiv ℝ (gKdVAnsatzX2 η) p v) 0 := by
    simpa [Function.comp_def] using hdX2_0.comp_hasDerivAt (0 : ℝ) hcurve
  have hcomp : HasDerivAt (fun t : ℝ ↦ gKdVAnsatzX2 η (p + t • v))
      ![0, 0, 0, fderiv ℝ η p v] 0 := by
    rw [hasDerivAt_pi]; intro j; fin_cases j
    · simpa [gKdVAnsatzX2_apply] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · simpa [gKdVAnsatzX2_apply] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · simpa [gKdVAnsatzX2_apply] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
    · have hη0 : HasFDerivAt η (fderiv ℝ η p) (p + (0 : ℝ) • v) := h0.symm ▸ hη.hasFDerivAt
      simpa [gKdVAnsatzX2_apply, Function.comp_def] using hη0.comp_hasDerivAt (0 : ℝ) hcurve
  exact hline.unique hcomp

private theorem mem_spanDist_gKdVPrefix2_iff {a : ℝ → ℝ} {c : ℝ} {η : JetSpace 3 → ℝ}
    {p : JetSpace 3} (hp2 : p 2 ≠ 0) (w : JetSpace 3) :
    (w : TangentSpace 𝓘(ℝ, JetSpace 3) p) ∈
        spanDist (cinfPrefix (gKdVODERhs a c) ![gKdVX1, gKdVAnsatzX2 η, gKdVX3] 2) p ↔
      w 3 * p 2 = w 1 * (c - a (p 1)) * p 2 + w 2 * η p * p 2 - w 1 * p 3 * η p := by
  set F := cinfPrefix (gKdVODERhs a c) ![gKdVX1, gKdVAnsatzX2 η, gKdVX3] 2
  have hF0 : F 0 p = ![1, p 2, p 3, (c - a (p 1)) * p 2] := by
    simp [F, cinfPrefix_zero, odeVectorField_three]
  have hF1 : F 1 p = ![1, 0, 0, 0] := by
    change cinfPrefix (gKdVODERhs a c) ![gKdVX1, gKdVAnsatzX2 η, gKdVX3] 2 (0 : Fin 2).succ p = _
    rw [cinfPrefix_succ]; ext j; fin_cases j <;> simp [gKdVX1_apply]
  have hF2 : F 2 p = ![0, 0, 1, η p] := by
    change cinfPrefix (gKdVODERhs a c) ![gKdVX1, gKdVAnsatzX2 η, gKdVX3] 2 (1 : Fin 2).succ p = _
    rw [cinfPrefix_succ]; simp [gKdVAnsatzX2_apply]
  rw [spanDist_def]
  change w ∈ Submodule.span ℝ (Set.range fun j ↦ F j p) ↔ _
  refine ⟨fun hw ↦ ?_, fun heq ↦ ?_⟩
  · induction hw using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨j, rfl⟩
      fin_cases j
      · simp [hF0]; ring
      · simp [hF1]
      · simp [hF2]
    | zero => simp
    | add u v _ _ hu hv =>
      simp only [Pi.add_apply]
      linear_combination hu + hv
    | smul r u _ hu =>
      simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination r * hu
  · have hcomb :
        (w 1 / p 2) • F 0 p + (w 0 - w 1 / p 2) • F 1 p +
          (w 2 - (w 1 / p 2) * p 3) • F 2 p = w := by
      ext j; fin_cases j
      · simp [hF0, hF1, hF2]
      · simp [hF0, hF1, hF2, div_mul_cancel₀ _ hp2]
      · simp [hF0, hF1, hF2]
      · simp only [hF0, hF1, hF2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc (w 1 / p 2) * ((c - a (p 1)) * p 2) + (w 0 - w 1 / p 2) * 0 +
              (w 2 - w 1 / p 2 * p 3) * η p
            = (w 1 * (c - a (p 1)) * p 2 + w 2 * η p * p 2 - w 1 * p 3 * η p) / p 2 := by
              field_simp; ring
          _ = (w 3 * p 2) / p 2 := by rw [← heq]
          _ = w 3 := mul_div_cancel_right₀ _ hp2
    rw [← hcomb]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)

/-- **Determining PDE system**: for $\eta = \eta(z, y, y_1)$ smooth on
an open set $U \subseteq \{y_1 \neq 0\}$, the involutivity conditions
$[Z, X_2], [X_1, X_2] \in \mathcal{S}(\{Z, X_1, X_2\})$ hold on $U$ iff $\eta$ satisfies
$\eta^2 y_1 + \eta_y y_1^2 + \eta_{y_1} y_1 y_2 - \eta y_2 + \eta_z y_1 = 0$ and $\eta_z = 0$. -/
theorem gKdVDeterminingPDE_iff {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (c : ℝ)
    {η : JetSpace 3 → ℝ} {U : Set (JetSpace 3)} (hU : IsOpen U) (hU2 : ∀ p ∈ U, p 2 ≠ 0)
    (hη : ContDiffOn ℝ ∞ η U) (hη3 : ∀ p ∈ U, fderiv ℝ η p (coordVecField 3 p) = 0) :
    ((∀ p ∈ U,
        VectorField.lieBracket ℝ (gKdVVectorField a c) (gKdVAnsatzX2 η) p ∈
          spanDist (cinfPrefix (gKdVODERhs a c) ![gKdVX1, gKdVAnsatzX2 η, gKdVX3] 2) p) ∧
      (∀ p ∈ U,
        VectorField.lieBracket ℝ gKdVX1 (gKdVAnsatzX2 η) p ∈
          spanDist (cinfPrefix (gKdVODERhs a c) ![gKdVX1, gKdVAnsatzX2 η, gKdVX3] 2) p)) ↔
      ∀ p ∈ U,
        η p ^ 2 * p 2 +
          fderiv ℝ η p (coordVecField 1 p) * p 2 ^ 2 +
          fderiv ℝ η p (coordVecField 2 p) * p 2 * p 3 -
          η p * p 3 +
          fderiv ℝ η p (coordVecField 0 p) * p 2 = 0 ∧
        fderiv ℝ η p (coordVecField 0 p) = 0 := by
  have hbr1 : ∀ p ∈ U, VectorField.lieBracket ℝ gKdVX1 (gKdVAnsatzX2 η) p =
      ![0, 0, 0, fderiv ℝ η p (coordVecField 0 p)] := by
    intro p hp
    have hηp : DifferentiableAt ℝ η p :=
      (hη.differentiableOn (by simp) p hp).differentiableAt (hU.mem_nhds hp)
    rw [gKdVX1_def, lieBracket_coordVecField_left, ← coordVecField_apply,
      fderiv_gKdVAnsatzX2_apply hηp]
  have hbrZ : ∀ p ∈ U, VectorField.lieBracket ℝ (gKdVVectorField a c) (gKdVAnsatzX2 η) p =
      ![0, -1, -η p,
        fderiv ℝ η p (coordVecField 0 p) + p 2 * fderiv ℝ η p (coordVecField 1 p) +
          p 3 * fderiv ℝ η p (coordVecField 2 p) - (c - a (p 1))] := by
    intro p hp
    have hηp : DifferentiableAt ℝ η p :=
      (hη.differentiableOn (by simp) p hp).differentiableAt (hU.mem_nhds hp)
    have hdecomp : gKdVVectorField a c p =
        coordVecField 0 p + p 2 • coordVecField 1 p + p 3 • coordVecField 2 p +
          ((c - a (p 1)) * p 2) • coordVecField 3 p := by
      ext j; fin_cases j <;> simp [gKdVVectorField_apply]
    have hfηZ : fderiv ℝ η p (gKdVVectorField a c p) =
        fderiv ℝ η p (coordVecField 0 p) + p 2 * fderiv ℝ η p (coordVecField 1 p) +
          p 3 * fderiv ℝ η p (coordVecField 2 p) := by
      rw [hdecomp, map_add, map_add, map_add, map_smul, map_smul, map_smul, hη3 p hp]
      simp [smul_eq_mul]
    simp only [VectorField.lieBracket, fderiv_gKdVAnsatzX2_apply hηp,
      fderiv_gKdVVectorField_ansatzX2 ha, hfηZ]
    ext j; fin_cases j <;> simp
  refine ⟨fun ⟨hZ, h1⟩ p hp ↦ ?_, fun hpde ↦ ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩⟩
  · have h1' := (mem_spanDist_gKdVPrefix2_iff (hU2 p hp) _).mp (hbr1 p hp ▸ h1 p hp)
    have hZ' := (mem_spanDist_gKdVPrefix2_iff (hU2 p hp) _).mp (hbrZ p hp ▸ hZ p hp)
    simp only [(vec4_val _ _ _ _).2.1, (vec4_val _ _ _ _).2.2.1, (vec4_val _ _ _ _).2.2.2]
      at h1' hZ'
    ring_nf at h1'
    refine ⟨by linear_combination hZ', (mul_eq_zero.mp h1').resolve_right (hU2 p hp)⟩
  · rw [hbrZ p hp, mem_spanDist_gKdVPrefix2_iff (hU2 p hp)]
    simp only [(vec4_val _ _ _ _).2.1, (vec4_val _ _ _ _).2.2.1, (vec4_val _ _ _ _).2.2.2]
    linear_combination (hpde p hp).1
  · rw [hbr1 p hp, mem_spanDist_gKdVPrefix2_iff (hU2 p hp)]
    simp only [(vec4_val _ _ _ _).2.1, (vec4_val _ _ _ _).2.2.1, (vec4_val _ _ _ _).2.2.2,
      (hpde p hp).2, zero_mul, sub_zero, add_zero]

/-- Nonvanishing domain $U = \{p \in J^2(\mathbb{R}, \mathbb{R}) \mid y \neq 0 \wedge y_1 \neq 0\}$
for the gKdV $\mathcal{C}^\infty$-structure. -/
def gKdVDomain : Set (JetSpace 3) := {p | p 1 ≠ 0 ∧ p 2 ≠ 0}

/-- Unfolding formula for `gKdVDomain`. -/
theorem gKdVDomain_def : gKdVDomain = {p : JetSpace 3 | p 1 ≠ 0 ∧ p 2 ≠ 0} := by rfl

/-- Membership characterization for `gKdVDomain`. -/
@[simp, grind =]
theorem mem_gKdVDomain_iff (p : JetSpace 3) : p ∈ gKdVDomain ↔ p 1 ≠ 0 ∧ p 2 ≠ 0 := by rfl

/-- `gKdVDomain` is an open subset of `JetSpace 3`. -/
theorem isOpen_gKdVDomain : IsOpen gKdVDomain :=
  (isOpen_ne.preimage (continuous_apply 1)).inter (isOpen_ne.preimage (continuous_apply 2))

private theorem fderiv_etaQuot_apply {p : JetSpace 3} (hp1 : p 1 ≠ 0) (v : JetSpace 3) :
    fderiv ℝ (fun q : JetSpace 3 ↦ q 2 / q 1) p v =
      (v 2 * p 1 - p 2 * v 1) / p 1 ^ 2 := by
  have hd : HasFDerivAt (fun q : JetSpace 3 ↦ q 2 / q 1)
      (p 2 • (-(p 1 ^ 2)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (3 + 1) ↦ ℝ) 1) +
        (p 1)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (3 + 1) ↦ ℝ) 2) p := by
    convert (hasFDerivAt_proj (2 : Fin (3 + 1)) p).mul
      ((hasDerivAt_inv hp1).comp_hasFDerivAt p (hasFDerivAt_proj (1 : Fin (3 + 1)) p)) using 1
    · ext q; exact div_eq_mul_inv (q 2) (q 1)
    · simp
  rw [hd.fderiv]
  simp
  field_simp; ring

/-- The particular solution $\eta(z, y, y_1) = y_1 / y$ satisfies the determining PDEs
Eq. (6) on `gKdVDomain`. -/
theorem etaQuot_satisfies_gKdVDeterminingPDE {p : JetSpace 3} (hp : p ∈ gKdVDomain) :
    let η : JetSpace 3 → ℝ := fun q ↦ q 2 / q 1
    η p ^ 2 * p 2 +
      fderiv ℝ η p (coordVecField 1 p) * p 2 ^ 2 +
      fderiv ℝ η p (coordVecField 2 p) * p 2 * p 3 -
      η p * p 3 +
      fderiv ℝ η p (coordVecField 0 p) * p 2 = 0 ∧
    fderiv ℝ η p (coordVecField 0 p) = 0 := by
  intro η
  have hp1 : p 1 ≠ 0 := hp.1
  have h0 : fderiv ℝ η p (coordVecField 0 p) = 0 := by simp [η, fderiv_etaQuot_apply hp1]
  have h1 : fderiv ℝ η p (coordVecField 1 p) = -p 2 / p 1 ^ 2 := by
    simp [η, fderiv_etaQuot_apply hp1]
  have h2 : fderiv ℝ η p (coordVecField 2 p) = 1 / p 1 := by
    rw [fderiv_etaQuot_apply hp1]
    simp only [coordVecField_apply, Pi.single_eq_same, ne_eq, Fin.reduceEq, not_false_eq_true,
      Pi.single_eq_of_ne, mul_zero, sub_zero, one_mul]
    field_simp
  refine ⟨?_, h0⟩
  dsimp only [η]; rw [h0, h1, h2]; field_simp; ring

/-! ### 3. The $\mathcal{C}^\infty$-structure $(X_1, X_2, X_3)$ and Pfaffian $1$-forms -/

/-- The $\mathcal{C}^\infty$-structure $(X_1, X_2, X_3) = (\partial_z, \partial_{y_1} +
\frac{y_1}{y}\partial_{y_2}, \partial_{y_2})$ for the gKdV ODE. -/
def gKdVCInfStructure : Fin 3 → JetSpace 3 → JetSpace 3 :=
  ![coordVecField 0, gKdVAnsatzX2 (fun p ↦ p 2 / p 1), coordVecField 3]

/-- Unfolding formula for `gKdVCInfStructure`. -/
theorem gKdVCInfStructure_def :
    gKdVCInfStructure = ![coordVecField 0, gKdVAnsatzX2 (fun p ↦ p 2 / p 1), coordVecField 3] := by
  rfl

/-- First vector field of `gKdVCInfStructure` is $X_1 = \partial_z$. -/
@[simp, grind =]
theorem gKdVCInfStructure_zero : gKdVCInfStructure 0 = coordVecField 0 := by rfl

/-- Second vector field of `gKdVCInfStructure` is $X_2 = \partial_{y_1} + \frac{y_1}{y}
\partial_{y_2}$. -/
@[simp, grind =]
theorem gKdVCInfStructure_one :
    gKdVCInfStructure 1 = gKdVAnsatzX2 (fun p ↦ p 2 / p 1) := by rfl

/-- Third vector field of `gKdVCInfStructure` is $X_3 = \partial_{y_2}$. -/
@[simp, grind =]
theorem gKdVCInfStructure_two : gKdVCInfStructure 2 = coordVecField 3 := by rfl

private theorem vec3p1_two (a b c d : ℝ) : (![a, b, c, d] : Fin (3 + 1) → ℝ) 2 = c := rfl
private theorem vec3p1_three (a b c d : ℝ) : (![a, b, c, d] : Fin (3 + 1) → ℝ) 3 = d := rfl

private theorem det_four_rows (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 d0 d1 d2 d3 : ℝ) :
    Matrix.det
      ((![![a0, a1, a2, a3], ![b0, b1, b2, b3], ![c0, c1, c2, c3], ![d0, d1, d2, d3]]) :
        Matrix (Fin (3 + 1)) (Fin (3 + 1)) ℝ) =
      a0 * (b1 * (c2 * d3 - c3 * d2) - b2 * (c1 * d3 - c3 * d1) + b3 * (c1 * d2 - c2 * d1)) -
      a1 * (b0 * (c2 * d3 - c3 * d2) - b2 * (c0 * d3 - c3 * d0) + b3 * (c0 * d2 - c2 * d0)) +
      a2 * (b0 * (c1 * d3 - c3 * d1) - b1 * (c0 * d3 - c3 * d0) + b3 * (c0 * d1 - c1 * d0)) -
      a3 * (b0 * (c1 * d2 - c2 * d1) - b1 * (c0 * d2 - c2 * d0) + b2 * (c0 * d1 - c1 * d0)) := by
  change Matrix.det (Matrix.of
    ![(![a0, a1, a2, a3] : Fin (3 + 1) → ℝ), ![b0, b1, b2, b3],
      ![c0, c1, c2, c3], ![d0, d1, d2, d3]]) = _
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
    pow_two, one_mul, neg_one_mul, Matrix.det_fin_three, Matrix.submatrix_apply,
    Matrix.of_apply, Fin.succAbove_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  dsimp [Fin.succAbove]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, vec3p1_two, vec3p1_three]
  ring

/-- `gKdVCInfStructure` is a $\mathcal{C}^\infty$-structure for `gKdVODERhs a c` on `gKdVDomain`
whenever $a \in \mathcal{C}^\infty(\mathbb{R})$. -/
theorem isCInfStructureOn_gKdV {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (c : ℝ) :
    IsCInfStructureOn (gKdVODERhs a c) gKdVCInfStructure gKdVDomain := by
  let η : JetSpace 3 → ℝ := fun p ↦ p 2 / p 1
  have hη_cd : ContDiffOn ℝ ∞ η gKdVDomain :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (3 + 1) ↦ ℝ) 2).contDiff.contDiffOn.div
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (3 + 1) ↦ ℝ) 1).contDiff.contDiffOn
      (fun _ hp ↦ hp.1)
  have hη3 : ∀ p ∈ gKdVDomain, fderiv ℝ η p (coordVecField 3 p) = 0 := fun _ hp ↦ by
    simp [η, fderiv_etaQuot_apply hp.1]
  have hframe0 (p : JetSpace 3) : cinfFullFrame (gKdVODERhs a c) gKdVCInfStructure 0 p =
      ![1, p 2, p 3, (c - a (p 1)) * p 2] := by
    change cinfPrefix (gKdVODERhs a c) gKdVCInfStructure (Fin.last 3) 0 p = _
    rw [cinfPrefix_zero, odeVectorField_three, gKdVODERhs_apply]
  have hframe1 (p : JetSpace 3) : cinfFullFrame (gKdVODERhs a c) gKdVCInfStructure 1 p =
      ![1, 0, 0, 0] := by
    change cinfFullFrame (gKdVODERhs a c) gKdVCInfStructure (0 : Fin 3).succ p = _
    rw [cinfFullFrame_succ]; ext j; fin_cases j <;> simp [gKdVCInfStructure_zero]
  have hframe2 (p : JetSpace 3) : cinfFullFrame (gKdVODERhs a c) gKdVCInfStructure 2 p =
      ![0, 0, 1, p 2 / p 1] := by
    change cinfFullFrame (gKdVODERhs a c) gKdVCInfStructure (1 : Fin 3).succ p = _
    rw [cinfFullFrame_succ]; rfl
  have hframe3 (p : JetSpace 3) : cinfFullFrame (gKdVODERhs a c) gKdVCInfStructure 3 p =
      ![0, 0, 0, 1] := by
    change cinfFullFrame (gKdVODERhs a c) gKdVCInfStructure (2 : Fin 3).succ p = _
    rw [cinfFullFrame_succ]; ext j; fin_cases j <;> simp [gKdVCInfStructure_two]
  have hli : ∀ p ∈ gKdVDomain,
      LinearIndependent ℝ
        (fun j : Fin 4 ↦ cinfFullFrame (gKdVODERhs a c) gKdVCInfStructure j p) := by
    intro p hp
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hc0 := congrFun hg 0
    have hc1 := congrFun hg 1
    have hc2 := congrFun hg 2
    have hc3 := congrFun hg 3
    simp only [Fin.sum_univ_four, Fin.isValue, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
      smul_eq_mul, hframe0, hframe1, hframe2, hframe3, (vec4_val _ _ _ _).1,
      (vec4_val _ _ _ _).2.1, (vec4_val _ _ _ _).2.2.1, (vec4_val _ _ _ _).2.2.2]
      at hc0 hc1 hc2 hc3
    have hg0 : g 0 = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hp.2
    have hg1 : g 1 = 0 := by linarith
    have hg2 : g 2 = 0 := by
      simp only [hg0, hg1, zero_mul, mul_zero, mul_one, zero_add, add_zero] at hc2; exact hc2
    have hg3 : g 3 = 0 := by
      simp only [hg0, hg1, hg2, zero_mul, mul_one, zero_add, add_zero] at hc3; exact hc3
    intro j; fin_cases j <;> assumption
  have hfull_top : ∀ p ∈ gKdVDomain, ∀ w : JetSpace 3,
      (w : TangentSpace 𝓘(ℝ, JetSpace 3) p) ∈
        spanDist (cinfPrefix (gKdVODERhs a c) gKdVCInfStructure 3) p := by
    intro p hp w
    rw [spanDist_def]
    change w ∈ Submodule.span ℝ
      (Set.range fun j ↦ cinfPrefix (gKdVODERhs a c) gKdVCInfStructure 3 j p)
    let c0 : ℝ := w 1 / p 2
    let c1 : ℝ := w 0 - c0
    let c2 : ℝ := w 2 - c0 * p 3
    let c3 : ℝ := w 3 - c0 * ((c - a (p 1)) * p 2) - c2 * (p 2 / p 1)
    have hcomb :
        c0 • cinfPrefix (gKdVODERhs a c) gKdVCInfStructure 3 0 p +
          c1 • cinfPrefix (gKdVODERhs a c) gKdVCInfStructure 3 1 p +
          c2 • cinfPrefix (gKdVODERhs a c) gKdVCInfStructure 3 2 p +
          c3 • cinfPrefix (gKdVODERhs a c) gKdVCInfStructure 3 3 p = w := by
      have h0' : cinfPrefix (gKdVODERhs a c) gKdVCInfStructure 3 0 p =
          cinfFullFrame (gKdVODERhs a c) gKdVCInfStructure 0 p := rfl
      have h1' : cinfPrefix (gKdVODERhs a c) gKdVCInfStructure 3 1 p =
          cinfFullFrame (gKdVODERhs a c) gKdVCInfStructure 1 p := rfl
      have h2' : cinfPrefix (gKdVODERhs a c) gKdVCInfStructure 3 2 p =
          cinfFullFrame (gKdVODERhs a c) gKdVCInfStructure 2 p := rfl
      have h3' : cinfPrefix (gKdVODERhs a c) gKdVCInfStructure 3 3 p =
          cinfFullFrame (gKdVODERhs a c) gKdVCInfStructure 3 p := rfl
      rw [h0', h1', h2', h3', hframe0, hframe1, hframe2, hframe3]
      ext j
      have hy1 : p 2 ≠ 0 := hp.2
      fin_cases j
      · simp [c1]
      · simp [c0, div_mul_cancel₀ _ hy1]
      · simp [c2]
      · simp [c3]
    rw [← hcomb]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨3, rfl⟩)
  have hpde := (gKdVDeterminingPDE_iff ha c isOpen_gKdVDomain (fun _ hp ↦ hp.2) hη_cd hη3).mpr
    (fun p hp ↦ etaQuot_satisfies_gKdVDeterminingPDE hp)
  have hloc {p : JetSpace 3} (hp : p ∈ gKdVDomain) (V W : JetSpace 3 → JetSpace 3) :
      VectorField.lieBracketWithin ℝ V W gKdVDomain p = VectorField.lieBracket ℝ V W p := by
    simp [VectorField.lieBracketWithin, VectorField.lieBracket,
      fderivWithin_of_isOpen isOpen_gKdVDomain hp]
  have hφ : ContDiffOn ℝ ∞ (gKdVODERhs a c) gKdVDomain := by
    rw [gKdVODERhs_def]
    exact ((contDiff_const.sub (ha.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (3 + 1) ↦ ℝ) 1).contDiff)).mul
      (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (3 + 1) ↦ ℝ) 2).contDiff).contDiffOn
  refine IsCInfStructureOn.of_lieBracket isOpen_gKdVDomain hφ
    (fun j ↦ ?_) hli (fun r p hp ↦ ?_) (fun i j hij p hp ↦ ?_)
  · fin_cases j
    · exact contDiffOn_coordVecField 0 gKdVDomain
    · rw [contDiffOn_pi]
      intro k
      fin_cases k
      · simpa [gKdVCInfStructure_one, gKdVAnsatzX2_apply] using (contDiffOn_const (c := (0 : ℝ)))
      · simpa [gKdVCInfStructure_one, gKdVAnsatzX2_apply] using (contDiffOn_const (c := (0 : ℝ)))
      · simpa [gKdVCInfStructure_one, gKdVAnsatzX2_apply] using (contDiffOn_const (c := (1 : ℝ)))
      · exact hη_cd
    · exact contDiffOn_coordVecField 3 gKdVDomain
  · fin_cases r
    · change VectorField.lieBracketWithin ℝ (gKdVCInfStructure 0) (odeVectorField _) _ p ∈ _
      rw [hloc hp, gKdVCInfStructure_zero, ← gKdVX1_def, ← gKdVVectorField_def,
        lieBracket_gKdVX1_gKdVVectorField (ha.differentiable (by simp)), Pi.zero_apply]
      exact Submodule.zero_mem _
    · change VectorField.lieBracketWithin ℝ (gKdVCInfStructure 1) (odeVectorField _) _ p ∈ _
      rw [hloc hp, gKdVCInfStructure_one, ← gKdVVectorField_def, VectorField.lieBracket_swap]
      exact Submodule.neg_mem _ (hpde.1 p hp)
    · exact hfull_top p hp _
  · fin_cases i <;> fin_cases j <;> simp at hij
    · change VectorField.lieBracketWithin ℝ (gKdVCInfStructure 0) (gKdVCInfStructure 1) _ p ∈ _
      rw [hloc hp, gKdVCInfStructure_zero, gKdVCInfStructure_one, ← gKdVX1_def]; exact hpde.2 p hp
    · change VectorField.lieBracketWithin ℝ (gKdVCInfStructure 0) (gKdVCInfStructure 2) _ p ∈ _
      rw [hloc hp, gKdVCInfStructure_zero, gKdVCInfStructure_two, lieBracket_coordVecField,
        Pi.zero_apply]; exact Submodule.zero_mem _
    · exact hfull_top p hp _

/-- Explicit formula for the first Pfaffian $1$-form:
$\omega_1 = -y_1 \, dz + dy$. -/
theorem gKdVPfaffianForm_zero (a : ℝ → ℝ) (c : ℝ) :
    cinfPfaffianForm (gKdVODERhs a c) gKdVCInfStructure 0 =
      fun p ↦ (-p 2) • coordOneForm 0 p + coordOneForm 1 p := by
  funext p; ext v
  rw [cinfPfaffianForm_three_zero]
  simp only [interiorForm_apply, jetVolumeForm_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, coordOneForm_apply, smul_eq_mul]
  have hr0 : odeVectorField (gKdVODERhs a c) p = ![1, p 2, p 3, (c - a (p 1)) * p 2] :=
    odeVectorField_three (gKdVODERhs a c) p
  have hr1 : gKdVCInfStructure 1 p = ![0, 0, 1, p 2 / p 1] := rfl
  have hr2 : gKdVCInfStructure 2 p = ![0, 0, 0, 1] := by
    ext j; fin_cases j <;> simp [gKdVCInfStructure_two]
  have hv : v = ![![v 0 0, v 0 1, v 0 2, v 0 3]] := by
    ext i j; fin_cases i; fin_cases j <;> rfl
  rw [hr0, hr1, hr2, hv, det_four_rows]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Explicit formula for the second Pfaffian $1$-form:
$\omega_2 = -y_2 \, dy + y_1 \, dy_1$. -/
theorem gKdVPfaffianForm_one (a : ℝ → ℝ) (c : ℝ) :
    cinfPfaffianForm (gKdVODERhs a c) gKdVCInfStructure 1 =
      fun p ↦ (-p 3) • coordOneForm 1 p + p 2 • coordOneForm 2 p := by
  funext p; ext v
  rw [cinfPfaffianForm_three_one]
  simp only [interiorForm_apply, jetVolumeForm_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, coordOneForm_apply, smul_eq_mul]
  have hr0 : odeVectorField (gKdVODERhs a c) p = ![1, p 2, p 3, (c - a (p 1)) * p 2] :=
    odeVectorField_three (gKdVODERhs a c) p
  have hr1 : gKdVCInfStructure 0 p = ![1, 0, 0, 0] := by
    ext j; fin_cases j <;> simp [gKdVCInfStructure_zero]
  have hr2 : gKdVCInfStructure 2 p = ![0, 0, 0, 1] := by
    ext j; fin_cases j <;> simp [gKdVCInfStructure_two]
  have hv : v = ![![v 0 0, v 0 1, v 0 2, v 0 3]] := by
    ext i j; fin_cases i; fin_cases j <;> rfl
  rw [hr0, hr1, hr2, hv, det_four_rows, ← hv]; ring

/-- Explicit formula for the third Pfaffian $1$-form:
$\omega_3 = -y_1\left(\frac{y_2}{y} + a(y) - c\right) dy + \frac{y_1^2}{y} \, dy_1 - y_1 \, dy_2$.
-/
theorem gKdVPfaffianForm_two (a : ℝ → ℝ) (c : ℝ) :
    cinfPfaffianForm (gKdVODERhs a c) gKdVCInfStructure 2 =
      fun p ↦
        (-p 2 * (p 3 / p 1 + a (p 1) - c)) • coordOneForm 1 p +
          (p 2 ^ 2 / p 1) • coordOneForm 2 p +
          (-p 2) • coordOneForm 3 p := by
  funext p; ext v
  rw [cinfPfaffianForm_three_two]
  simp only [interiorForm_apply, jetVolumeForm_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, coordOneForm_apply, smul_eq_mul]
  have hr0 : odeVectorField (gKdVODERhs a c) p = ![1, p 2, p 3, (c - a (p 1)) * p 2] :=
    odeVectorField_three (gKdVODERhs a c) p
  have hr1 : gKdVCInfStructure 0 p = ![1, 0, 0, 0] := by
    ext j; fin_cases j <;> simp [gKdVCInfStructure_zero]
  have hr2 : gKdVCInfStructure 1 p = ![0, 0, 1, p 2 / p 1] := rfl
  have hv : v = ![![v 0 0, v 0 1, v 0 2, v 0 3]] := by
    ext i j; fin_cases i; fin_cases j <;> rfl
  rw [hr0, hr1, hr2, hv, det_four_rows, ← hv]; ring

/-! ### 4. Stepwise Pfaffian integration and traveling wave solutions -/

/-- First integral $I_3(z, y, y_1, y_2) = y y_2 - \frac{1}{2} y_1^2 - H_1(y)$ annihilating
$\omega_3$. -/
def gKdVI3 (H1 : ℝ → ℝ) (p : JetSpace 3) : ℝ := p 1 * p 3 - (1 / 2) * p 2 ^ 2 - H1 (p 1)

/-- Unfolding formula for `gKdVI3`. -/
theorem gKdVI3_def (H1 : ℝ → ℝ) :
    gKdVI3 H1 = fun p : JetSpace 3 ↦ p 1 * p 3 - (1 / 2) * p 2 ^ 2 - H1 (p 1) := by rfl

/-- Pointwise evaluation of `gKdVI3`. -/
@[simp, grind =]
theorem gKdVI3_apply (H1 : ℝ → ℝ) (p : JetSpace 3) :
    gKdVI3 H1 p = p 1 * p 3 - (1 / 2) * p 2 ^ 2 - H1 (p 1) := by rfl

/-- Local parametrization $\iota_3(z, y, y_1) = \left(z, y, y_1, \frac{y_1^2 + 2 H_1(y) + 2 C_3}
{2 y}\right)$ of the level set $\Sigma_{(C_3)} = \{I_3 = C_3\}$. -/
def gKdVIota3 (H1 : ℝ → ℝ) (C3 : ℝ) (q : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![q 0, q 1, q 2, (q 2 ^ 2 + 2 * H1 (q 1) + 2 * C3) / (2 * q 1)]

/-- Unfolding formula for `gKdVIota3`. -/
theorem gKdVIota3_def (H1 : ℝ → ℝ) (C3 : ℝ) :
    gKdVIota3 H1 C3 = fun q : Fin 3 → ℝ ↦
      ![q 0, q 1, q 2, (q 2 ^ 2 + 2 * H1 (q 1) + 2 * C3) / (2 * q 1)] := by rfl

/-- Pointwise evaluation of `gKdVIota3`. -/
@[simp, grind =]
theorem gKdVIota3_apply (H1 : ℝ → ℝ) (C3 : ℝ) (q : Fin 3 → ℝ) :
    gKdVIota3 H1 C3 q = ![q 0, q 1, q 2, (q 2 ^ 2 + 2 * H1 (q 1) + 2 * C3) / (2 * q 1)] := by rfl

/-- $\iota_3$ parametrizes the level set $I_3 = C_3$ wherever $y \neq 0$. -/
theorem gKdVI3_comp_gKdVIota3 (H1 : ℝ → ℝ) (C3 : ℝ) {q : Fin 3 → ℝ} (hq1 : q 1 ≠ 0) :
    gKdVI3 H1 (gKdVIota3 H1 C3 q) = C3 := by
  simp only [gKdVI3_apply, gKdVIota3_apply, (vec4_val _ _ _ _).2.1,
    (vec4_val _ _ _ _).2.2.1, (vec4_val _ _ _ _).2.2.2]
  field_simp; ring

private theorem dFunc_gKdVI3_apply {a : ℝ → ℝ} {c : ℝ} {H1 : ℝ → ℝ} {p : JetSpace 3}
    (hH1 : HasDerivAt H1 (p 1 * (c - a (p 1))) (p 1)) (v : JetSpace 3) :
    dFunc (gKdVI3 H1) Set.univ p ![v] =
      (p 3 - p 1 * (c - a (p 1))) * v 1 - p 2 * v 2 + p 1 * v 3 := by
  have hd1 := hasFDerivAt_proj (1 : Fin (3 + 1)) p
  have hd2 := hasFDerivAt_proj (2 : Fin (3 + 1)) p
  have hd3 := hasFDerivAt_proj (3 : Fin (3 + 1)) p
  have hdI3 : HasFDerivAt (gKdVI3 H1)
      ((p 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (3 + 1) ↦ ℝ) 3 +
          p 3 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (3 + 1) ↦ ℝ) 1) -
        ((1 / 2 : ℝ) • ((2 * p 2) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (3 + 1) ↦ ℝ) 2)) -
        ((p 1 * (c - a (p 1))) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (3 + 1) ↦ ℝ) 1)) p := by
    rw [gKdVI3_def]
    convert ((hd1.mul hd3).sub ((hd2.pow 2).const_mul (1 / 2 : ℝ))).sub
      (hH1.comp_hasFDerivAt p hd1) using 1
    · ext s; simp [pow_two]
    · simp
  rw [dFunc_apply, fderivWithin_univ, hdI3.fderiv]
  simp
  ring

private theorem wedgeForm_eq_zero_of_proportional {n : ℕ} (α β : DiffForm n 1) (s : ℝ)
    (p : Fin n → ℝ) (hprop : ∀ w : Fin n → ℝ, β p ![w] = s * α p ![w]) :
    wedgeForm α β p = 0 := by
  ext v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv, wedgeForm_apply_one_one, hprop (v 0), hprop (v 1)]
  simp
  ring

/-- Integrability of $\omega_3$: $dI_3 \wedge \omega_3 = 0$ wherever $y \neq 0$ and
$H_1'(y) = y(c - a(y))$. -/
theorem wedgeForm_dFunc_gKdVI3_eq_zero {a : ℝ → ℝ} {c : ℝ} {H1 : ℝ → ℝ} {p : JetSpace 3}
    (hp1 : p 1 ≠ 0) (hH1 : HasDerivAt H1 (p 1 * (c - a (p 1))) (p 1)) :
    wedgeForm (dFunc (gKdVI3 H1) Set.univ)
      (cinfPfaffianForm (gKdVODERhs a c) gKdVCInfStructure 2) p = 0 := by
  refine wedgeForm_eq_zero_of_proportional _ _ (-(p 2 / p 1)) p fun w ↦ ?_
  rw [gKdVPfaffianForm_two]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    coordOneForm_apply, smul_eq_mul, dFunc_gKdVI3_apply hH1, Matrix.cons_val_zero]
  field_simp; ring

private theorem differentiableAt_gKdVIota3 {H1 : ℝ → ℝ} (C3 : ℝ) {q : Fin 3 → ℝ}
    (hq1 : q 1 ≠ 0) (hH1 : DifferentiableAt ℝ H1 (q 1)) :
    DifferentiableAt ℝ (gKdVIota3 H1 C3) q := by
  rw [differentiableAt_pi]
  intro j; fin_cases j
  · exact (hasFDerivAt_proj (0 : Fin 3) q).differentiableAt
  · exact (hasFDerivAt_proj (1 : Fin 3) q).differentiableAt
  · exact (hasFDerivAt_proj (2 : Fin 3) q).differentiableAt
  · have hp1 : DifferentiableAt ℝ (fun r : Fin 3 → ℝ ↦ r 1) q :=
      (hasFDerivAt_proj (1 : Fin 3) q).differentiableAt
    have hp2 : DifferentiableAt ℝ (fun r : Fin 3 → ℝ ↦ r 2) q :=
      (hasFDerivAt_proj (2 : Fin 3) q).differentiableAt
    have hH1q : DifferentiableAt ℝ (fun r : Fin 3 → ℝ ↦ H1 (r 1)) q :=
      DifferentiableAt.comp (x := q) hH1 hp1
    have hnum : DifferentiableAt ℝ (fun r : Fin 3 → ℝ ↦ r 2 ^ 2 + 2 * H1 (r 1) + 2 * C3) q :=
      ((hp2.pow 2).add (hH1q.const_mul (2 : ℝ))).add (differentiableAt_const (2 * C3))
    have hden : DifferentiableAt ℝ (fun r : Fin 3 → ℝ ↦ 2 * r 1) q := hp1.const_mul (2 : ℝ)
    exact hnum.mul (hden.inv (mul_ne_zero two_ne_zero hq1))

private theorem pullbackForm_coordOneForm_eq_self {m n : ℕ} {ι : (Fin m → ℝ) → (Fin n → ℝ)}
    {q : Fin m → ℝ} (hι : DifferentiableAt ℝ ι q) (j : Fin n) (k : Fin m)
    (hcoord : ∀ r : Fin m → ℝ, ι r j = r k) (v : Fin 1 → (Fin m → ℝ)) :
    pullbackForm ι (coordOneForm j) q v = coordOneForm k q v := by
  have hd := DFunLike.congr_fun (pullbackForm_coordOneForm_at hι j) v
  have hfun : (fun r : Fin m → ℝ ↦ ι r j) = fun r ↦ r k := funext hcoord
  rw [hfun, dFunc_proj_univ] at hd
  exact hd

/-- Pullback of $\omega_1$ along $\iota_3$:
$\iota_3^*(\omega_1) = -y_1 \, dz + dy$. -/
theorem pullbackForm_gKdVIota3_omega1 (a : ℝ → ℝ) (c : ℝ) {H1 : ℝ → ℝ} (C3 : ℝ)
    {q : Fin 3 → ℝ} (hq1 : q 1 ≠ 0) (hH1 : DifferentiableAt ℝ H1 (q 1)) :
    pullbackForm (gKdVIota3 H1 C3)
        (cinfPfaffianForm (gKdVODERhs a c) gKdVCInfStructure 0) q =
      (-q 2) • coordOneForm 0 q + coordOneForm 1 q := by
  have hι : DifferentiableAt ℝ (gKdVIota3 H1 C3) q := differentiableAt_gKdVIota3 C3 hq1 hH1
  rw [gKdVPfaffianForm_zero]
  ext v
  simp only [pullbackForm_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, gKdVIota3_apply, (vec4_val _ _ _ _).2.2.1, smul_eq_mul]
  have h0 : fderiv ℝ (gKdVIota3 H1 C3) q (v 0) 0 = v 0 0 := by
    simpa [pullbackForm_apply, coordOneForm_apply] using
      pullbackForm_coordOneForm_eq_self hι 0 0 (fun _ ↦ rfl) v
  have h1 : fderiv ℝ (gKdVIota3 H1 C3) q (v 0) 1 = v 0 1 := by
    simpa [pullbackForm_apply, coordOneForm_apply] using
      pullbackForm_coordOneForm_eq_self hι 1 1 (fun _ ↦ rfl) v
  simp [coordOneForm_apply, h0, h1]

/-- Pullback of $\omega_2$ along $\iota_3$:
$\iota_3^*(\omega_2) = -\frac{y_1^2 + 2 H_1(y) + 2 C_3}{2 y} \, dy + y_1 \, dy_1$. -/
theorem pullbackForm_gKdVIota3_omega2 (a : ℝ → ℝ) (c : ℝ) {H1 : ℝ → ℝ} (C3 : ℝ)
    {q : Fin 3 → ℝ} (hq1 : q 1 ≠ 0) (hH1 : DifferentiableAt ℝ H1 (q 1)) :
    pullbackForm (gKdVIota3 H1 C3)
        (cinfPfaffianForm (gKdVODERhs a c) gKdVCInfStructure 1) q =
      (-((q 2 ^ 2 + 2 * H1 (q 1) + 2 * C3) / (2 * q 1))) • coordOneForm 1 q +
        q 2 • coordOneForm 2 q := by
  have hι : DifferentiableAt ℝ (gKdVIota3 H1 C3) q := differentiableAt_gKdVIota3 C3 hq1 hH1
  rw [gKdVPfaffianForm_one]
  ext v
  simp only [pullbackForm_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, gKdVIota3_apply, (vec4_val _ _ _ _).2.2.1,
    (vec4_val _ _ _ _).2.2.2, smul_eq_mul]
  have h1 : fderiv ℝ (gKdVIota3 H1 C3) q (v 0) 1 = v 0 1 := by
    simpa [pullbackForm_apply, coordOneForm_apply] using
      pullbackForm_coordOneForm_eq_self hι 1 1 (fun _ ↦ rfl) v
  have h2 : fderiv ℝ (gKdVIota3 H1 C3) q (v 0) 2 = v 0 2 := by
    simpa [pullbackForm_apply, coordOneForm_apply] using
      pullbackForm_coordOneForm_eq_self hι 2 2 (fun _ ↦ rfl) v
  simp [coordOneForm_apply, h1, h2]

/-- Pullback of $\omega_3$ along $\iota_3$ vanishes:
$\iota_3^*(\omega_3) = 0$. -/
theorem pullbackForm_gKdVIota3_omega3 {a : ℝ → ℝ} {c : ℝ} {H1 : ℝ → ℝ} (C3 : ℝ)
    {q : Fin 3 → ℝ} (hq1 : q 1 ≠ 0) (hH1 : HasDerivAt H1 (q 1 * (c - a (q 1))) (q 1)) :
    pullbackForm (gKdVIota3 H1 C3)
      (cinfPfaffianForm (gKdVODERhs a c) gKdVCInfStructure 2) q = 0 := by
  have hι : DifferentiableAt ℝ (gKdVIota3 H1 C3) q :=
    differentiableAt_gKdVIota3 C3 hq1 hH1.differentiableAt
  have hI3_diff : DifferentiableAt ℝ (gKdVI3 H1) (gKdVIota3 H1 C3 q) := by
    have h1 := (hasFDerivAt_proj (1 : Fin 4) (gKdVIota3 H1 C3 q)).differentiableAt
    have h2 := (hasFDerivAt_proj (2 : Fin 4) (gKdVIota3 H1 C3 q)).differentiableAt
    have h3 := (hasFDerivAt_proj (3 : Fin 4) (gKdVIota3 H1 C3 q)).differentiableAt
    exact ((h1.mul h3).sub ((h2.pow 2).const_mul (1 / 2 : ℝ))).sub
      (DifferentiableAt.comp (gKdVIota3 H1 C3 q) hH1.differentiableAt h1)
  have hev : gKdVI3 H1 ∘ gKdVIota3 H1 C3 =ᶠ[𝓝 q] fun _ ↦ C3 := by
    filter_upwards [(isOpen_ne.preimage (continuous_apply 1)).mem_nhds hq1] with r hr
    exact gKdVI3_comp_gKdVIota3 H1 C3 hr
  have hchain : fderiv ℝ (gKdVI3 H1) (gKdVIota3 H1 C3 q) ∘SL fderiv ℝ (gKdVIota3 H1 C3) q = 0 := by
    rw [← fderiv_comp q hI3_diff hι, hev.fderiv_eq]; simp
  ext v
  rw [pullbackForm_apply, gKdVPfaffianForm_two]
  have hι1 : (gKdVIota3 H1 C3 q) 1 = q 1 := rfl
  have hι2 : (gKdVIota3 H1 C3 q) 2 = q 2 := rfl
  have hker : dFunc (gKdVI3 H1) Set.univ (gKdVIota3 H1 C3 q) ![fderiv ℝ (gKdVIota3 H1 C3) q (v 0)] =
      0 := by
    rw [dFunc_apply, fderivWithin_univ]
    exact DFunLike.congr_fun hchain (v 0)
  have hd := dFunc_gKdVI3_apply (p := gKdVIota3 H1 C3 q) (by simpa [hι1] using hH1)
    (fderiv ℝ (gKdVIota3 H1 C3) q (v 0))
  rw [hker, hι1, hι2] at hd
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    coordOneForm_apply, smul_eq_mul, hι1, hι2]
  calc (-q 2 * ((gKdVIota3 H1 C3 q) 3 / q 1 + a (q 1) - c)) *
          fderiv ℝ (gKdVIota3 H1 C3) q (v 0) 1 +
        (q 2 ^ 2 / q 1) * fderiv ℝ (gKdVIota3 H1 C3) q (v 0) 2 +
        (-q 2) * fderiv ℝ (gKdVIota3 H1 C3) q (v 0) 3
      = -(q 2 / q 1) *
          (((gKdVIota3 H1 C3 q) 3 - q 1 * (c - a (q 1))) *
              fderiv ℝ (gKdVIota3 H1 C3) q (v 0) 1 -
            q 2 * fderiv ℝ (gKdVIota3 H1 C3) q (v 0) 2 +
            q 1 * fderiv ℝ (gKdVIota3 H1 C3) q (v 0) 3) := by field_simp; ring
    _ = -(q 2 / q 1) * 0 := by rw [← hd]
    _ = 0 := mul_zero _

/-- Second first integral $I_2(z, y, y_1; C_3) = \frac{y_1^2 - 2 y H_2(y) + 2 C_3}{y}$
annihilating $\omega_2|_{\Sigma_{(C_3)}}$. -/
def gKdVI2 (H2 : ℝ → ℝ) (C3 : ℝ) (q : Fin 3 → ℝ) : ℝ :=
  (q 2 ^ 2 - 2 * q 1 * H2 (q 1) + 2 * C3) / q 1

/-- Unfolding formula for `gKdVI2`. -/
theorem gKdVI2_def (H2 : ℝ → ℝ) (C3 : ℝ) :
    gKdVI2 H2 C3 = fun q : Fin 3 → ℝ ↦ (q 2 ^ 2 - 2 * q 1 * H2 (q 1) + 2 * C3) / q 1 := by rfl

/-- Pointwise evaluation of `gKdVI2`. -/
@[simp, grind =]
theorem gKdVI2_apply (H2 : ℝ → ℝ) (C3 : ℝ) (q : Fin 3 → ℝ) :
    gKdVI2 H2 C3 q = (q 2 ^ 2 - 2 * q 1 * H2 (q 1) + 2 * C3) / q 1 := by rfl

/-- Local parametrization $\iota_2(z, y; C_3) = \left(z, y, \sqrt{y(C_2 + 2 H_2(y)) - 2
C_3}\right)$ of the level set $\Sigma_{(C_2, C_3)}$. -/
def gKdVIota2 (H2 : ℝ → ℝ) (C2 C3 : ℝ) (r : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![r 0, r 1, Real.sqrt (r 1 * (C2 + 2 * H2 (r 1)) - 2 * C3)]

/-- Unfolding formula for `gKdVIota2`. -/
theorem gKdVIota2_def (H2 : ℝ → ℝ) (C2 C3 : ℝ) :
    gKdVIota2 H2 C2 C3 = fun r : Fin 2 → ℝ ↦
      ![r 0, r 1, Real.sqrt (r 1 * (C2 + 2 * H2 (r 1)) - 2 * C3)] := by rfl

/-- Pointwise evaluation of `gKdVIota2`. -/
@[simp, grind =]
theorem gKdVIota2_apply (H2 : ℝ → ℝ) (C2 C3 : ℝ) (r : Fin 2 → ℝ) :
    gKdVIota2 H2 C2 C3 r = ![r 0, r 1, Real.sqrt (r 1 * (C2 + 2 * H2 (r 1)) - 2 * C3)] := by rfl

/-- $\iota_2$ parametrizes the level set $I_2 = C_2$ wherever $y \neq 0$ and
$y(C_2 + 2 H_2(y)) - 2 C_3 \ge 0$. -/
theorem gKdVI2_comp_gKdVIota2 (H2 : ℝ → ℝ) (C2 C3 : ℝ) {r : Fin 2 → ℝ} (hr1 : r 1 ≠ 0)
    (hnonneg : 0 ≤ r 1 * (C2 + 2 * H2 (r 1)) - 2 * C3) :
    gKdVI2 H2 C3 (gKdVIota2 H2 C2 C3 r) = C2 := by
  simp only [gKdVI2_apply, gKdVIota2_apply, (vec3_val _ _ _).2.1, (vec3_val _ _ _).2.2]
  rw [Real.sq_sqrt hnonneg]
  field_simp; ring

private theorem dFunc_gKdVI2_apply {H1 H2 : ℝ → ℝ} (C3 : ℝ) {q : Fin 3 → ℝ} (hq1 : q 1 ≠ 0)
    (hH2 : HasDerivAt H2 (H1 (q 1) / q 1 ^ 2) (q 1)) (v : Fin 3 → ℝ) :
    dFunc (gKdVI2 H2 C3) Set.univ q ![v] =
      (2 / q 1) *
        ((-((q 2 ^ 2 + 2 * H1 (q 1) + 2 * C3) / (2 * q 1))) * v 1 + q 2 * v 2) := by
  have hd1 := hasFDerivAt_proj (1 : Fin 3) q
  have hd2 := hasFDerivAt_proj (2 : Fin 3) q
  have hbase : HasFDerivAt
      (((fun s : Fin 3 → ℝ ↦ s 2) ^ 2 - (2 : ℝ) • (fun s : Fin 3 → ℝ ↦ s 1) * (H2 ∘ fun s ↦ s 1)) +
        fun _ : Fin 3 → ℝ ↦ 2 * C3)
      ((((2 : ℕ) • q 2 ^ (2 - 1)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2 -
          ((2 * q 1) • ((H1 (q 1) / q 1 ^ 2) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1) +
            H2 (q 1) • ((2 : ℝ) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1))) + 0) q :=
    ((hd2.pow 2).sub ((hd1.const_mul (2 : ℝ)).mul (hH2.comp_hasFDerivAt q hd1))).add
      (hasFDerivAt_const (2 * C3) q)
  have hnum : HasFDerivAt (fun s : Fin 3 → ℝ ↦ s 2 ^ 2 - 2 * s 1 * H2 (s 1) + 2 * C3)
      (((2 * q 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2 -
          ((2 * q 1) • ((H1 (q 1) / q 1 ^ 2) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1) +
            H2 (q 1) • ((2 : ℝ) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1))) + 0) q := by
    convert hbase using 1
    · ext s; simp [pow_two, mul_assoc]
    · simp
  have hdI2 : HasFDerivAt (gKdVI2 H2 C3)
      ((q 2 ^ 2 - 2 * q 1 * H2 (q 1) + 2 * C3) •
          (-(q 1 ^ 2)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1) +
        (q 1)⁻¹ • (((2 * q 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2 -
          ((2 * q 1) • ((H1 (q 1) / q 1 ^ 2) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1) +
            H2 (q 1) • ((2 : ℝ) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1))) + 0)) q := by
    convert hnum.mul ((hasDerivAt_inv hq1).comp_hasFDerivAt q hd1) using 1
    · ext s; exact div_eq_mul_inv _ (s 1)
    · simp
  rw [dFunc_apply, fderivWithin_univ, hdI2.fderiv]
  simp
  field_simp; ring

/-- Integrability of $\omega_2|_{\Sigma_{(C_3)}}$: $dI_2 \wedge \iota_3^*(\omega_2) = 0$ wherever
$y \neq 0$ and $H_2'(y) = H_1(y) / y^2$. -/
theorem wedgeForm_dFunc_gKdVI2_eq_zero (a : ℝ → ℝ) (c : ℝ) {H1 H2 : ℝ → ℝ} (C3 : ℝ)
    {q : Fin 3 → ℝ} (hq1 : q 1 ≠ 0) (hH1 : DifferentiableAt ℝ H1 (q 1))
    (hH2 : HasDerivAt H2 (H1 (q 1) / q 1 ^ 2) (q 1)) :
    wedgeForm (dFunc (gKdVI2 H2 C3) Set.univ)
      (pullbackForm (gKdVIota3 H1 C3)
        (cinfPfaffianForm (gKdVODERhs a c) gKdVCInfStructure 1)) q = 0 := by
  refine wedgeForm_eq_zero_of_proportional _ _ (q 1 / 2) q fun w ↦ ?_
  rw [dFunc_gKdVI2_apply C3 hq1 hH2, pullbackForm_gKdVIota3_omega2 a c C3 hq1 hH1]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    coordOneForm_apply, smul_eq_mul, Matrix.cons_val_zero]
  field_simp

private theorem differentiableAt_gKdVIota2 {H2 : ℝ → ℝ} (C2 C3 : ℝ) {r : Fin 2 → ℝ}
    (hpos : 0 < r 1 * (C2 + 2 * H2 (r 1)) - 2 * C3) (hH2 : DifferentiableAt ℝ H2 (r 1)) :
    DifferentiableAt ℝ (gKdVIota2 H2 C2 C3) r := by
  rw [differentiableAt_pi]
  intro j; fin_cases j
  · exact (hasFDerivAt_proj (0 : Fin 2) r).differentiableAt
  · exact (hasFDerivAt_proj (1 : Fin 2) r).differentiableAt
  · have hr1 := (hasFDerivAt_proj (1 : Fin 2) r).differentiableAt
    have hrad : DifferentiableAt ℝ (fun s : Fin 2 → ℝ ↦ s 1 * (C2 + 2 * H2 (s 1)) - 2 * C3) r :=
      (hr1.mul ((differentiableAt_const C2).add ((hH2.comp r hr1).const_mul (2 : ℝ)))).sub
        (differentiableAt_const (2 * C3))
    exact (hrad.hasFDerivAt.sqrt hpos.ne').differentiableAt

/-- Pullback of $\omega_1|_{\Sigma_{(C_3)}}$ along $\iota_2$:
$\iota_2^*(\iota_3^*(\omega_1)) = -\sqrt{y(C_2 + 2 H_2(y)) - 2 C_3} \, dz + dy$. -/
theorem pullbackForm_gKdVIota2_omega1 (a : ℝ → ℝ) (c : ℝ) {H1 H2 : ℝ → ℝ} (C2 C3 : ℝ)
    {r : Fin 2 → ℝ} (hr1 : r 1 ≠ 0) (hpos : 0 < r 1 * (C2 + 2 * H2 (r 1)) - 2 * C3)
    (hH1 : DifferentiableAt ℝ H1 (r 1)) (hH2 : DifferentiableAt ℝ H2 (r 1)) :
    pullbackForm (gKdVIota2 H2 C2 C3)
        (pullbackForm (gKdVIota3 H1 C3)
          (cinfPfaffianForm (gKdVODERhs a c) gKdVCInfStructure 0)) r =
      (-Real.sqrt (r 1 * (C2 + 2 * H2 (r 1)) - 2 * C3)) • coordOneForm 0 r +
        coordOneForm 1 r := by
  have hι2 : DifferentiableAt ℝ (gKdVIota2 H2 C2 C3) r := differentiableAt_gKdVIota2 C2 C3 hpos hH2
  ext v
  rw [pullbackForm_apply, pullbackForm_gKdVIota3_omega1 a c C3 hr1 hH1]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    gKdVIota2_apply, (vec3_val _ _ _).2.2, smul_eq_mul]
  have h0 : fderiv ℝ (gKdVIota2 H2 C2 C3) r (v 0) 0 = v 0 0 := by
    simpa [pullbackForm_apply, coordOneForm_apply] using
      pullbackForm_coordOneForm_eq_self hι2 0 0 (fun _ ↦ rfl) v
  have h1 : fderiv ℝ (gKdVIota2 H2 C2 C3) r (v 0) 1 = v 0 1 := by
    simpa [pullbackForm_apply, coordOneForm_apply] using
      pullbackForm_coordOneForm_eq_self hι2 1 1 (fun _ ↦ rfl) v
  simp [coordOneForm_apply, h0, h1]

/-- Pullback of $\omega_2|_{\Sigma_{(C_3)}}$ along $\iota_2$ vanishes:
$\iota_2^*(\iota_3^*(\omega_2)) = 0$. -/
theorem pullbackForm_gKdVIota2_omega2 (a : ℝ → ℝ) (c : ℝ) {H1 H2 : ℝ → ℝ} (C2 C3 : ℝ)
    {r : Fin 2 → ℝ} (hr1 : r 1 ≠ 0) (hpos : 0 < r 1 * (C2 + 2 * H2 (r 1)) - 2 * C3)
    (hH1 : DifferentiableAt ℝ H1 (r 1)) (hH2 : HasDerivAt H2 (H1 (r 1) / r 1 ^ 2) (r 1)) :
    pullbackForm (gKdVIota2 H2 C2 C3)
      (pullbackForm (gKdVIota3 H1 C3)
        (cinfPfaffianForm (gKdVODERhs a c) gKdVCInfStructure 1)) r = 0 := by
  have hι2 : DifferentiableAt ℝ (gKdVIota2 H2 C2 C3) r :=
    differentiableAt_gKdVIota2 C2 C3 hpos hH2.differentiableAt
  have hrad_cont : ContinuousAt (fun s : Fin 2 → ℝ ↦ s 1 * (C2 + 2 * H2 (s 1)) - 2 * C3) r := by
    have hr1c : ContinuousAt (fun s : Fin 2 → ℝ ↦ s 1) r := (continuous_apply 1).continuousAt
    have hH2c : ContinuousAt (fun s : Fin 2 → ℝ ↦ H2 (s 1)) r :=
      ContinuousAt.comp (g := H2) (f := fun s : Fin 2 → ℝ ↦ s 1)
        hH2.differentiableAt.continuousAt hr1c
    exact (hr1c.mul (continuousAt_const.add (hH2c.const_mul 2))).sub continuousAt_const
  have hev : gKdVI2 H2 C3 ∘ gKdVIota2 H2 C2 C3 =ᶠ[𝓝 r] fun _ ↦ C2 := by
    filter_upwards [(isOpen_ne.preimage (continuous_apply 1)).mem_nhds hr1,
      hrad_cont.preimage_mem_nhds (Ioi_mem_nhds hpos)] with s hs1 hspos
    exact gKdVI2_comp_gKdVIota2 H2 C2 C3 hs1 (le_of_lt hspos)
  have hI2_diff : DifferentiableAt ℝ (gKdVI2 H2 C3) (gKdVIota2 H2 C2 C3 r) := by
    let p₀ : Fin 3 → ℝ := gKdVIota2 H2 C2 C3 r
    have h1 : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ q 1) p₀ :=
      (hasFDerivAt_proj (1 : Fin 3) p₀).differentiableAt
    have h2 : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ q 2) p₀ :=
      (hasFDerivAt_proj (2 : Fin 3) p₀).differentiableAt
    have hH2p : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ H2 (q 1)) p₀ :=
      DifferentiableAt.comp (x := p₀) hH2.differentiableAt h1
    have hnum : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ q 2 ^ 2 - 2 * q 1 * H2 (q 1) + 2 * C3) p₀ :=
      ((h2.pow 2).sub ((h1.const_mul (2 : ℝ)).mul hH2p)).add (differentiableAt_const (2 * C3))
    exact hnum.mul (h1.inv hr1)
  have hchain : fderiv ℝ (gKdVI2 H2 C3) (gKdVIota2 H2 C2 C3 r) ∘SL fderiv ℝ (gKdVIota2 H2 C2 C3) r =
      0 := by
    rw [← fderiv_comp r hI2_diff hι2, hev.fderiv_eq]; simp
  ext v
  have hι1 : (gKdVIota2 H2 C2 C3 r) 1 = r 1 := rfl
  have hker : dFunc (gKdVI2 H2 C3) Set.univ (gKdVIota2 H2 C2 C3 r)
      ![fderiv ℝ (gKdVIota2 H2 C2 C3) r (v 0)] = 0 := by
    rw [dFunc_apply, fderivWithin_univ]
    exact DFunLike.congr_fun hchain (v 0)
  have hd := dFunc_gKdVI2_apply C3 (q := gKdVIota2 H2 C2 C3 r) hr1
    (by simpa [hι1] using hH2) (fderiv ℝ (gKdVIota2 H2 C2 C3) r (v 0))
  rw [hker, hι1] at hd
  have hquad : (-(((gKdVIota2 H2 C2 C3 r) 2 ^ 2 + 2 * H1 (r 1) + 2 * C3) / (2 * r 1))) *
        fderiv ℝ (gKdVIota2 H2 C2 C3) r (v 0) 1 +
      (gKdVIota2 H2 C2 C3 r) 2 * fderiv ℝ (gKdVIota2 H2 C2 C3) r (v 0) 2 = 0 :=
    (mul_eq_zero.mp hd.symm).resolve_left (div_ne_zero two_ne_zero hr1)
  rw [pullbackForm_apply, pullbackForm_gKdVIota3_omega2 a c C3 hr1 hH1]
  simpa [hι1] using hquad

/-- Final first integral $I_1(z, y) = z - H_3(y; C_2, C_3)$ annihilating
$\omega_1|_{\Sigma_{(C_2, C_3)}}$. -/
def gKdVI1 (H3 : ℝ → ℝ) (r : Fin 2 → ℝ) : ℝ := r 0 - H3 (r 1)

/-- Unfolding formula for `gKdVI1`. -/
theorem gKdVI1_def (H3 : ℝ → ℝ) : gKdVI1 H3 = fun r : Fin 2 → ℝ ↦ r 0 - H3 (r 1) := by rfl

/-- Pointwise evaluation of `gKdVI1`. -/
@[simp, grind =]
theorem gKdVI1_apply (H3 : ℝ → ℝ) (r : Fin 2 → ℝ) : gKdVI1 H3 r = r 0 - H3 (r 1) := by rfl

/-- **Implicit general traveling-wave solution theorem**: if $H_1, H_2, H_3$
satisfy $H_1'(y) = y(c - a(y))$, $H_2'(y) = H_1(y)/y^2$, and
$H_3'(y) = (y(C_2 + 2 H_2(y)) - 2 C_3)^{-1/2}$ on an open set $I_y$ where $y \neq 0$ and
$y(C_2 + 2 H_2(y)) - 2 C_3 > 0$, then any differentiable function $y : J \to I_y$ on open
$J \subseteq \mathbb{R}$ satisfying $z - H_3(y(z)) = C_1$ is $\mathcal{C}^3$ on $J$, solves the
third-order ODE $-c y' + y''' + a(y) y' = 0$, and generates a classical gKdV traveling wave
$u(x, t) = y(x - c t)$. -/
theorem gKdV_implicit_ode_solution {a : ℝ → ℝ} {c C1 C2 C3 : ℝ} {H1 H2 H3 y : ℝ → ℝ}
    {J Iy : Set ℝ} (hJ : IsOpen J) (hIy : IsOpen Iy) (ha : ContinuousOn a Iy)
    (hy_diff : DifferentiableOn ℝ y J) (hy_mem : ∀ z ∈ J, y z ∈ Iy)
    (hIy_ne : ∀ w ∈ Iy, w ≠ 0) (hIy_pos : ∀ w ∈ Iy, 0 < w * (C2 + 2 * H2 w) - 2 * C3)
    (hH1 : ∀ w ∈ Iy, HasDerivAt H1 (w * (c - a w)) w)
    (hH2 : ∀ w ∈ Iy, HasDerivAt H2 (H1 w / w ^ 2) w)
    (hH3 : ∀ w ∈ Iy, HasDerivAt H3 (1 / Real.sqrt (w * (C2 + 2 * H2 w) - 2 * C3)) w)
    (himp : ∀ z ∈ J, gKdVI1 H3 ![z, y z] = C1) :
    ContDiffOn ℝ 3 y J ∧
      (∀ z ∈ J, -c * deriv y z + iteratedDeriv 3 y z + a (y z) * deriv y z = 0) ∧
      IsGKdVSolOn a (travelingWaveAnsatz c y) {q : ℝ × ℝ | q.1 - c * q.2 ∈ J} := by
  let S : ℝ → ℝ := fun w ↦ Real.sqrt (w * (C2 + 2 * H2 w) - 2 * C3)
  let G : ℝ → ℝ := fun w ↦ (w * (C2 + 2 * H2 w) + 2 * H1 w) / (2 * w)
  have hS_pos : ∀ w ∈ Iy, 0 < S w := fun w hw ↦ Real.sqrt_pos.mpr (hIy_pos w hw)
  have hy1 : ∀ z ∈ J, HasDerivAt y (S (y z)) z := by
    intro z hz
    have hyz : DifferentiableAt ℝ y z := (hy_diff z hz).differentiableAt (hJ.mem_nhds hz)
    have hcomp : HasDerivAt (fun t : ℝ ↦ H3 (y t))
        ((1 / S (y z)) * deriv y z) z := (hH3 (y z) (hy_mem z hz)).comp z hyz.hasDerivAt
    have hsub : HasDerivAt (fun t : ℝ ↦ t - H3 (y t)) (1 - (1 / S (y z)) * deriv y z) z :=
      (hasDerivAt_id z).sub hcomp
    have hconst_zero : HasDerivAt (fun t : ℝ ↦ t - H3 (y t)) 0 z := by
      refine (hasDerivAt_const z C1).congr_of_eventuallyEq ?_
      filter_upwards [hJ.mem_nhds hz] with t ht
      simpa [gKdVI1_apply] using himp t ht
    have hzero : (1 : ℝ) - (1 / S (y z)) * deriv y z = 0 := hsub.unique hconst_zero
    have hS_ne : S (y z) ≠ 0 := (hS_pos (y z) (hy_mem z hz)).ne'
    have hdy : deriv y z = S (y z) := by
      have hmul := congrArg (fun r ↦ S (y z) * r) hzero
      field_simp at hmul; linarith
    exact hdy ▸ hyz.hasDerivAt
  have hS_deriv : ∀ w ∈ Iy, HasDerivAt S (G w / S w) w := by
    intro w hw
    have hrad : HasDerivAt (fun t : ℝ ↦ t * (C2 + 2 * H2 t) - 2 * C3)
        (1 * (C2 + 2 * H2 w) + w * (2 * (H1 w / w ^ 2))) w := by
      convert ((hasDerivAt_id w).mul
        ((hasDerivAt_const w C2).add ((hH2 w hw).const_mul 2))).sub_const (2 * C3) using 1
      · ext t; simp
      · simp
    have hw0 : w ≠ 0 := hIy_ne w hw
    convert hrad.sqrt (hIy_pos w hw).ne' using 1
    dsimp only [G, S]; field_simp
  have hy2 : ∀ z ∈ J, HasDerivAt (deriv y) (G (y z)) z := by
    intro z hz
    have hS0 : S (y z) ≠ 0 := (hS_pos (y z) (hy_mem z hz)).ne'
    have hcomp := (hS_deriv (y z) (hy_mem z hz)).comp z (hy1 z hz)
    have hev : deriv y =ᶠ[𝓝 z] S ∘ y := by
      filter_upwards [hJ.mem_nhds hz] with t ht
      exact (hy1 t ht).deriv
    convert hcomp.congr_of_eventuallyEq hev using 1
    field_simp
  have hG_deriv : ∀ w ∈ Iy, HasDerivAt G (c - a w) w := by
    intro w hw
    have hw0 : w ≠ 0 := hIy_ne w hw
    have hnum : HasDerivAt (fun t : ℝ ↦ t * (C2 + 2 * H2 t) + 2 * H1 t)
        ((1 * (C2 + 2 * H2 w) + w * (2 * (H1 w / w ^ 2))) + 2 * (w * (c - a w))) w := by
      convert ((hasDerivAt_id w).mul ((hasDerivAt_const w C2).add ((hH2 w hw).const_mul 2))).add
        ((hH1 w hw).const_mul 2) using 1
      · ext t; simp
      · simp
    have hq : HasDerivAt (fun t : ℝ ↦ (t * (C2 + 2 * H2 t) + 2 * H1 t) / (2 * t))
        ((((1 * (C2 + 2 * H2 w) + w * (2 * (H1 w / w ^ 2))) + 2 * (w * (c - a w))) * (2 * w) -
          (w * (C2 + 2 * H2 w) + 2 * H1 w) * 2) / (2 * w) ^ 2) w := by
      convert hnum.div ((hasDerivAt_id w).const_mul 2) (mul_ne_zero two_ne_zero hw0) using 1
      · ext t; simp
      · simp
    convert hq using 1; field_simp; ring
  have hy3 : ∀ z ∈ J, HasDerivAt (iteratedDeriv 2 y) ((c - a (y z)) * S (y z)) z := by
    intro z hz
    have hcomp := (hG_deriv (y z) (hy_mem z hz)).comp z (hy1 z hz)
    have hev : iteratedDeriv 2 y =ᶠ[𝓝 z] G ∘ y := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      filter_upwards [hJ.mem_nhds hz] with t ht
      exact (hy2 t ht).deriv
    exact hcomp.congr_of_eventuallyEq hev
  have hH1_cont : ContinuousOn H1 Iy := fun w hw ↦ (hH1 w hw).continuousAt.continuousWithinAt
  have hH2_cont : ContinuousOn H2 Iy := fun w hw ↦ (hH2 w hw).continuousAt.continuousWithinAt
  have hS_cont : ContinuousOn S Iy :=
    ((continuousOn_id.mul (continuousOn_const.add (hH2_cont.const_mul 2))).sub
      continuousOn_const).sqrt
  have hH1_cd1 : ContDiffOn ℝ 1 H1 Iy := by
    rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen hIy]
    refine ⟨fun w hw ↦ (hH1 w hw).differentiableAt.differentiableWithinAt, by simp,
      contDiffOn_zero.mpr ?_⟩
    exact (continuousOn_id.mul (continuousOn_const.sub ha)).congr fun w hw ↦ (hH1 w hw).deriv
  have hH2_cd1 : ContDiffOn ℝ 1 H2 Iy := by
    rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen hIy]
    refine ⟨fun w hw ↦ (hH2 w hw).differentiableAt.differentiableWithinAt, by simp,
      contDiffOn_zero.mpr ?_⟩
    exact (hH1_cont.div (continuousOn_id.pow 2) fun w hw ↦ pow_ne_zero 2 (hIy_ne w hw)).congr
      fun w hw ↦ (hH2 w hw).deriv
  have hG_cd1 : ContDiffOn ℝ 1 G Iy := by
    have h1 : ContDiffOn ℝ 1 (fun w : ℝ ↦ 2 * H2 w) Iy := hH2_cd1.const_smul (2 : ℝ)
    have h2 : ContDiffOn ℝ 1 (fun w : ℝ ↦ 2 * H1 w) Iy := hH1_cd1.const_smul (2 : ℝ)
    have h3 : ContDiffOn ℝ 1 (fun w : ℝ ↦ 2 * w) Iy := contDiffOn_id.const_smul (2 : ℝ)
    exact ((contDiffOn_id.mul (contDiffOn_const.add h1)).add h2).div h3
      (fun w hw ↦ mul_ne_zero two_ne_zero (hIy_ne w hw))
  have hy_cd1 : ContDiffOn ℝ 1 y J := by
    rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen hJ]
    refine ⟨hy_diff, by simp, contDiffOn_zero.mpr ?_⟩
    exact (hS_cont.comp hy_diff.continuousOn hy_mem).congr fun z hz ↦ (hy1 z hz).deriv
  have hy_cd2 : ContDiffOn ℝ 2 y J := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen hJ]
    refine ⟨hy_diff, by simp, ?_⟩
    rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen hJ]
    refine ⟨fun z hz ↦ (hy2 z hz).differentiableAt.differentiableWithinAt, by simp,
      contDiffOn_zero.mpr ?_⟩
    exact (hG_cd1.continuousOn.comp hy_diff.continuousOn hy_mem).congr fun z hz ↦ (hy2 z hz).deriv
  have hy_cd3 : ContDiffOn ℝ 3 y J := by
    rw [show (3 : ℕ∞ω) = (2 : ℕ∞ω) + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen hJ]
    refine ⟨hy_diff, by simp, ?_⟩
    rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen hJ]
    refine ⟨fun z hz ↦ (hy2 z hz).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact (hG_cd1.comp hy_cd1 hy_mem).congr fun z hz ↦ (hy2 z hz).deriv
  have hode : ∀ z ∈ J, -c * deriv y z + iteratedDeriv 3 y z + a (y z) * deriv y z = 0 := by
    intro z hz
    have hd1 : deriv y z = S (y z) := (hy1 z hz).deriv
    have hd3 : iteratedDeriv 3 y z = (c - a (y z)) * S (y z) := by
      rw [iteratedDeriv_succ]; exact (hy3 z hz).deriv
    rw [hd1, hd3]; ring
  exact ⟨hy_cd3, hode, (isGKdVSolOn_travelingWaveAnsatz_iff hJ hy_cd3).mpr hode⟩

/-- **Explicit inverse-function traveling-wave theorem**: when $F$ is a
differentiable right inverse of $H_3$ on an open interval $\Xi$ ($H_3(F(\xi)) = \xi$), the profile
$y(z) = F(z - C_1)$ is $\mathcal{C}^3$ on $\{z \mid z - C_1 \in \Xi\}$ and
$u(x, t) = F(x - c t - C_1)$ solves the gKdV PDE on $\{(x, t) \mid x - c t - C_1 \in \Xi\}$. -/
theorem gKdV_inverse_travelingWave_solution {a : ℝ → ℝ} {c C1 C2 C3 : ℝ} {H1 H2 H3 F : ℝ → ℝ}
    {Ξ Iy : Set ℝ} (hΞ : IsOpen Ξ) (hIy : IsOpen Iy) (ha : ContinuousOn a Iy)
    (hF_diff : DifferentiableOn ℝ F Ξ) (hF_mem : ∀ ξ ∈ Ξ, F ξ ∈ Iy)
    (hF_inv : ∀ ξ ∈ Ξ, H3 (F ξ) = ξ)
    (hIy_ne : ∀ w ∈ Iy, w ≠ 0) (hIy_pos : ∀ w ∈ Iy, 0 < w * (C2 + 2 * H2 w) - 2 * C3)
    (hH1 : ∀ w ∈ Iy, HasDerivAt H1 (w * (c - a w)) w)
    (hH2 : ∀ w ∈ Iy, HasDerivAt H2 (H1 w / w ^ 2) w)
    (hH3 : ∀ w ∈ Iy, HasDerivAt H3 (1 / Real.sqrt (w * (C2 + 2 * H2 w) - 2 * C3)) w) :
    ContDiffOn ℝ 3 (fun z ↦ F (z - C1)) {z : ℝ | z - C1 ∈ Ξ} ∧
      IsGKdVSolOn a (fun x t ↦ F (x - c * t - C1))
        {q : ℝ × ℝ | q.1 - c * q.2 - C1 ∈ Ξ} := by
  let J : Set ℝ := {z : ℝ | z - C1 ∈ Ξ}
  have hJ : IsOpen J := hΞ.preimage (continuous_id.sub continuous_const)
  have hy_diff : DifferentiableOn ℝ (fun z ↦ F (z - C1)) J :=
    hF_diff.comp (differentiable_id.sub (differentiable_const C1)).differentiableOn fun _ hz ↦ hz
  have himp : ∀ z ∈ J, gKdVI1 H3 ![z, F (z - C1)] = C1 := by
    intro z hz
    simp only [gKdVI1_apply, (vec2_val _ _).1, (vec2_val _ _).2, hF_inv (z - C1) hz]; ring
  obtain ⟨hcd, _, hsol⟩ := gKdV_implicit_ode_solution hJ hIy ha hy_diff
    (fun z hz ↦ hF_mem (z - C1) hz) hIy_ne hIy_pos hH1 hH2 hH3 himp
  exact ⟨hcd, hsol⟩

/-- Local existence of the inverse function $F = H_3^{-1}$ around $H_3(w_0)$ via the inverse
function theorem whenever $w_0 \in I_y$ and $H_3'(w) = (w(C_2 + 2 H_2(w)) - 2 C_3)^{-1/2}$ on open
$I_y$. -/
theorem exists_local_inverse_gKdVH3 {C2 C3 : ℝ} {H1 H2 H3 : ℝ → ℝ} {Iy : Set ℝ}
    (hIy : IsOpen Iy) (hIy_pos : ∀ w ∈ Iy, 0 < w * (C2 + 2 * H2 w) - 2 * C3)
    (hH2 : ∀ w ∈ Iy, HasDerivAt H2 (H1 w / w ^ 2) w)
    (hH3 : ∀ w ∈ Iy, HasDerivAt H3 (1 / Real.sqrt (w * (C2 + 2 * H2 w) - 2 * C3)) w)
    {w₀ : ℝ} (hw₀ : w₀ ∈ Iy) :
    ∃ (Ξ : Set ℝ) (F : ℝ → ℝ),
      IsOpen Ξ ∧ H3 w₀ ∈ Ξ ∧ DifferentiableOn ℝ F Ξ ∧
        (∀ ξ ∈ Ξ, F ξ ∈ Iy) ∧ (∀ ξ ∈ Ξ, H3 (F ξ) = ξ) := by
  let g : ℝ → ℝ := fun w ↦ 1 / Real.sqrt (w * (C2 + 2 * H2 w) - 2 * C3)
  have hH2_cont : ContinuousOn H2 Iy := fun w hw ↦ (hH2 w hw).continuousAt.continuousWithinAt
  have hg_cont : ContinuousOn g Iy :=
    continuousOn_const.div
      (((continuousOn_id.mul (continuousOn_const.add (hH2_cont.const_mul 2))).sub
        continuousOn_const).sqrt)
      (fun w hw ↦ (Real.sqrt_pos.mpr (hIy_pos w hw)).ne')
  have hstrict : ∀ w ∈ Iy, HasStrictDerivAt H3 (g w) w := fun w hw ↦
    hasStrictDerivAt_of_hasDerivAt_of_continuousAt
      (Filter.eventually_of_mem (hIy.mem_nhds hw) hH3)
      (hg_cont.continuousAt (hIy.mem_nhds hw))
  have hg₀ : g w₀ ≠ 0 := one_div_ne_zero (Real.sqrt_pos.mpr (hIy_pos w₀ hw₀)).ne'
  let e := (hstrict w₀ hw₀).hasStrictFDerivAt_equiv hg₀
  let φ := e.toOpenPartialHomeomorph H3
  let Ξ : Set ℝ := φ.target ∩ φ.symm ⁻¹' Iy
  have hΞ : IsOpen Ξ := by
    rw [isOpen_iff_mem_nhds]
    intro ξ hξ
    exact Filter.inter_mem (φ.open_target.mem_nhds hξ.1)
      ((φ.continuousOn_symm.continuousAt (φ.open_target.mem_nhds hξ.1)).preimage_mem_nhds
        (hIy.mem_nhds hξ.2))
  have hmem₀ : H3 w₀ ∈ Ξ := by
    refine ⟨φ.map_source (e.mem_toOpenPartialHomeomorph_source), ?_⟩
    change φ.symm (φ w₀) ∈ Iy
    rw [φ.left_inv e.mem_toOpenPartialHomeomorph_source]
    exact hw₀
  refine ⟨Ξ, φ.symm, hΞ, hmem₀, fun ξ hξ ↦ ?_, fun ξ hξ ↦ hξ.2, fun ξ hξ ↦ φ.right_inv hξ.1⟩
  have hFξ : φ.symm ξ ∈ Iy := hξ.2
  have hgξ : g (φ.symm ξ) ≠ 0 := one_div_ne_zero (Real.sqrt_pos.mpr (hIy_pos (φ.symm ξ) hFξ)).ne'
  have hcont_at : ContinuousAt φ.symm ξ :=
    φ.continuousOn_symm.continuousAt (φ.open_target.mem_nhds hξ.1)
  have hinv_nhds : ∀ᶠ η in 𝓝 ξ, H3 (φ.symm η) = η :=
    Filter.eventually_of_mem (φ.open_target.mem_nhds hξ.1) fun η hη ↦ φ.right_inv hη
  exact ((hstrict (φ.symm ξ) hFξ).hasDerivAt.of_local_left_inverse hcont_at hgξ
    hinv_nhds).differentiableAt.differentiableWithinAt

attribute [nolint defsWithUnderscore] IsGKdVSolOn travelingWaveAnsatz gKdVODERhs gKdVVectorField
  gKdVX1 gKdVAnsatzX2 gKdVX3 gKdVDomain gKdVCInfStructure gKdVI3 gKdVIota3 gKdVI2 gKdVIota2 gKdVI1

end Papers.arxiv_2507_07112
