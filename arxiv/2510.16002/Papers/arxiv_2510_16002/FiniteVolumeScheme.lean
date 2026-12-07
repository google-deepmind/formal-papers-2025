module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro González del Pino, Manuel Jesús
   Castro Díaz, Jorge Macías Sánchez, "Asymptotically well-balanced geostrophic reconstruction
   finite volumes numerical schemes for the 2D rotating NLSWE in spherical coordinates",
   arXiv:2510.16002 (v1), https://arxiv.org/abs/2510.16002. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2510_16002.SphericalNLSWE

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Path-Conservative Finite Volume Scheme and Quadrature on Spherical Latitude-Longitude Grids

This module formalizes Section 3 and Supplementary Material SM1 of
A. González, M. J. Castro, and J. Macías, *"Asymptotically well-balanced geostrophic reconstruction
finite volumes numerical schemes for the 2D rotating NLSWE in spherical coordinates"*
(`arXiv:2510.16002v1`), under standard Lean axioms.

## Main declarations

- **Cell and stencil geometry**: `CartesianCell2D`, `cellArea`, `θLeft`, `θRight`, `φBottom`,
  `φTop`, `cellSet`, `sampleMidlatCell`, `NeighborDir` (`north`, `west`, `east`, `south`),
  `edgeNormal`, `edgeLength`, `edgeMidpoint`, `edgePoint`, `neighborCell`, `stencil5`,
  `stencil9`, and boundary flux-divergence telescoping identities for constant and affine fields.
- **Quadrature rules and polynomial exactness**: `Quadrature.UnitRule` (from `PaperLib`),
  `CellQuadRule`, `CellQuadRule.ofUnitRules`, `midpointRule1D`, `gauss2Rule1D`,
  `midpointCellRule`, `gauss2x2CellRule`, `edgeQuadPoint`, `unitRuleApplyOn`, `cellQuadPoint`,
  `midpointRule1D_exact_linear`, `gauss2Rule1D_exact_cubic`, and `cellGauss2x2_exact_bicubic`.
- **1D PVM and 2D path-conservative fluctuations**: `evalMatrixPoly`, `roeMatrix1D`,
  `roePressurePreimage`, `fluctuation1D`, `fluctuation2D`, `numericalFlux2D`,
  `fluctuation2D_eq_transpose`, `rotMatrix_mulVec_numericalFlux2D`, `fluctuation1D_self`,
  `fluctuation2D_self`, `numericalFlux2D_consistent`, `fluctuation1D_sub_bound`, and
  `fluctuation2D_sub_bound`.
- **Semidiscrete finite volume operators**: `semidiscreteRHS`, `semidiscreteRHSOrder2`,
  `semidiscreteRHSOrder3`, `semidiscreteRHSIntegral`, `semidiscreteRHSOrder2_eq_integral_of_affine`,
  and `semidiscreteRHSOrder3_eq_integral_of_cubic`.

## Source correspondence

- Regular Cartesian longitude-latitude volumes $V_i$, edges $E_{i,j}$, unit normals
  $\vec{n}_{i,j}$, and 5-cell / 9-cell reconstruction stencils $\Omega_0, \dots, \Omega_4$ and
  $\Omega_0, \dots, \Omega_8$: Section 3 and Figure 1 of `review1_ex_article.tex`.
- 1D hyperbolic balance law `(SM1.1)` and polynomial viscosity method (PVM) fluctuation
  $\mathcal{D}^-$ `(SM1.2)`: Supplementary Material `SM1` (`anc/supplementary.pdf`).
- 2D rotated fluctuation $\mathcal{D}_{i,j}^-$, semidiscrete integral scheme `(3.1)`, general
  quadrature scheme `(3.3)`, midpoint second-order specialization, and 2-point Gauss third-order
  specialization: Section 3 of `review1_ex_article.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_16002

open scoped Matrix

/-! ### 1. Regular Cartesian Longitude-Latitude Cell and Stencil Geometry -/

/-- A regular Cartesian finite-volume cell
$V_i = [\theta_{i-1/2}, \theta_{i+1/2}] \times [\varphi_{i-1/2}, \varphi_{i+1/2}]$ in
longitude-latitude coordinates $(\theta, \varphi)$ with positive mesh widths $d\theta, d\varphi$. -/
@[ext]
structure CartesianCell2D where
  /-- Cell center longitude $\theta_i$. -/
  θc : ℝ
  /-- Cell center latitude $\varphi_i$. -/
  φc : ℝ
  /-- Cell longitudinal width $\Delta\theta > 0$. -/
  dθ : ℝ
  /-- Cell latitudinal height $\Delta\varphi > 0$. -/
  dφ : ℝ
  /-- Positivity of longitudinal width. -/
  hdθ : 0 < dθ
  /-- Positivity of latitudinal height. -/
  hdφ : 0 < dφ

/-- Coordinate area $|V_i| = \Delta\theta \, \Delta\varphi$ of a Cartesian cell. -/
@[expose] def cellArea (c : CartesianCell2D) : ℝ := c.dθ * c.dφ

theorem cellArea_def (c : CartesianCell2D) : cellArea c = c.dθ * c.dφ := rfl

theorem cellArea_pos (c : CartesianCell2D) : 0 < cellArea c := mul_pos c.hdθ c.hdφ

/-- Western edge coordinate $\theta_{i-1/2} = \theta_i - \Delta\theta / 2$. -/
@[expose] noncomputable def θLeft (c : CartesianCell2D) : ℝ := c.θc - c.dθ / 2

/-- Eastern edge coordinate $\theta_{i+1/2} = \theta_i + \Delta\theta / 2$. -/
@[expose] noncomputable def θRight (c : CartesianCell2D) : ℝ := c.θc + c.dθ / 2

/-- Southern edge coordinate $\varphi_{i-1/2} = \varphi_i - \Delta\varphi / 2$. -/
@[expose] noncomputable def φBottom (c : CartesianCell2D) : ℝ := c.φc - c.dφ / 2

/-- Northern edge coordinate $\varphi_{i+1/2} = \varphi_i + \Delta\varphi / 2$. -/
@[expose] noncomputable def φTop (c : CartesianCell2D) : ℝ := c.φc + c.dφ / 2

theorem θLeft_def (c : CartesianCell2D) : θLeft c = c.θc - c.dθ / 2 := rfl
theorem θRight_def (c : CartesianCell2D) : θRight c = c.θc + c.dθ / 2 := rfl
theorem φBottom_def (c : CartesianCell2D) : φBottom c = c.φc - c.dφ / 2 := rfl
theorem φTop_def (c : CartesianCell2D) : φTop c = c.φc + c.dφ / 2 := rfl

theorem θLeft_lt_θRight (c : CartesianCell2D) : θLeft c < θRight c := by
  simp only [θLeft_def, θRight_def]; linarith [c.hdθ]

theorem φBottom_lt_φTop (c : CartesianCell2D) : φBottom c < φTop c := by
  simp only [φBottom_def, φTop_def]; linarith [c.hdφ]

theorem θRight_sub_θLeft (c : CartesianCell2D) : θRight c - θLeft c = c.dθ := by
  simp only [θLeft_def, θRight_def]; ring

theorem φTop_sub_φBottom (c : CartesianCell2D) : φTop c - φBottom c = c.dφ := by
  simp only [φBottom_def, φTop_def]; ring

/-- Closed rectangular domain $V_i = [\theta_{i-1/2}, \theta_{i+1/2}] \times
[\varphi_{i-1/2}, \varphi_{i+1/2}]$. -/
@[expose] noncomputable def cellSet (c : CartesianCell2D) : Set (ℝ × ℝ) :=
  Set.Icc (θLeft c) (θRight c) ×ˢ Set.Icc (φBottom c) (φTop c)

theorem cellSet_def (c : CartesianCell2D) :
    cellSet c = Set.Icc (θLeft c) (θRight c) ×ˢ Set.Icc (φBottom c) (φTop c) := rfl

theorem mem_cellSet_iff (c : CartesianCell2D) (x : ℝ × ℝ) :
    x ∈ cellSet c ↔ θLeft c ≤ x.1 ∧ x.1 ≤ θRight c ∧ φBottom c ≤ x.2 ∧ x.2 ≤ φTop c := by
  simp only [cellSet_def, Set.mem_prod, Set.mem_Icc, and_assoc]

theorem center_mem_cellSet (c : CartesianCell2D) : (c.θc, c.φc) ∈ cellSet c := by
  rw [mem_cellSet_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [θLeft_def, θRight_def, φBottom_def, φTop_def] <;>
    linarith [c.hdθ, c.hdφ]

/-- Mid-latitude benchmark cell at $(0, \pi / 4)$ with $1^\circ$ mesh $\pi / 180$. -/
@[expose] noncomputable def sampleMidlatCell : CartesianCell2D where
  θc := 0
  φc := Real.pi / 4
  dθ := Real.pi / 180
  dφ := Real.pi / 180
  hdθ := by positivity
  hdφ := by positivity

@[simp] theorem sampleMidlatCell_θc : sampleMidlatCell.θc = 0 := rfl
@[simp] theorem sampleMidlatCell_φc : sampleMidlatCell.φc = Real.pi / 4 := rfl
@[simp] theorem sampleMidlatCell_dθ : sampleMidlatCell.dθ = Real.pi / 180 := rfl
@[simp] theorem sampleMidlatCell_dφ : sampleMidlatCell.dφ = Real.pi / 180 := rfl

/-- Local index of the four edge-sharing neighbor cells $\mathcal{N}_i$:
$\Omega_1$ (`north`), $\Omega_2$ (`west`), $\Omega_3$ (`east`), $\Omega_4$ (`south`). -/
inductive NeighborDir
  | north | west | east | south
  deriving DecidableEq, Repr

/-- Opposite neighbor direction across a shared cell edge. -/
@[expose] def NeighborDir.opposite : NeighborDir → NeighborDir
  | .north => .south
  | .west => .east
  | .east => .west
  | .south => .north

@[simp] theorem NeighborDir.opposite_north : NeighborDir.opposite .north = .south := rfl
@[simp] theorem NeighborDir.opposite_west : NeighborDir.opposite .west = .east := rfl
@[simp] theorem NeighborDir.opposite_east : NeighborDir.opposite .east = .west := rfl
@[simp] theorem NeighborDir.opposite_south : NeighborDir.opposite .south = .north := rfl
@[simp] theorem NeighborDir.opposite_opposite (dir : NeighborDir) :
    dir.opposite.opposite = dir := by cases dir <;> rfl

/-- Equivalence between `NeighborDir` and `Fin 4` matching $\Omega_1, \dots, \Omega_4$. -/
@[expose] def neighborDirEquivFin4 : NeighborDir ≃ Fin 4 where
  toFun | .north => 0 | .west => 1 | .east => 2 | .south => 3
  invFun | ⟨0, _⟩ => .north | ⟨1, _⟩ => .west | ⟨2, _⟩ => .east | ⟨3, _⟩ => .south
  left_inv dir := by cases dir <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype NeighborDir := Fintype.ofEquiv (Fin 4) neighborDirEquivFin4.symm

theorem sum_neighborDir {M : Type*} [AddCommMonoid M] (f : NeighborDir → M) :
    ∑ dir : NeighborDir, f dir = f .north + f .west + f .east + f .south := by
  rw [Fintype.sum_equiv neighborDirEquivFin4 f (fun i => f (neighborDirEquivFin4.symm i))
    (fun dir => by simp)]
  simp [Fin.sum_univ_four, neighborDirEquivFin4, add_assoc]

/-- Outward unit normal $\vec{n}_{i,j} = (n_{i,j}^\theta, n_{i,j}^\varphi)$ on edge `dir`. -/
@[expose] def edgeNormal : NeighborDir → ℝ × ℝ
  | .north => (0, 1)
  | .west => (-1, 0)
  | .east => (1, 0)
  | .south => (0, -1)

@[simp] theorem edgeNormal_north : edgeNormal .north = (0, 1) := rfl
@[simp] theorem edgeNormal_west : edgeNormal .west = (-1, 0) := rfl
@[simp] theorem edgeNormal_east : edgeNormal .east = (1, 0) := rfl
@[simp] theorem edgeNormal_south : edgeNormal .south = (0, -1) := rfl
@[simp] theorem edgeNormal_opposite (dir : NeighborDir) :
    edgeNormal dir.opposite = (- (edgeNormal dir).1, - (edgeNormal dir).2) := by
  cases dir <;> simp

@[simp] theorem edgeNormal_ne_zero (dir : NeighborDir) :
    (edgeNormal dir).1 ≠ 0 ∨ (edgeNormal dir).2 ≠ 0 := by
  cases dir <;> simp

/-- Coordinate length $|E_{i,j}|$ of edge `dir` of cell `c`. -/
@[expose] def edgeLength (c : CartesianCell2D) : NeighborDir → ℝ
  | .north => c.dθ | .west => c.dφ | .east => c.dφ | .south => c.dθ

@[simp] theorem edgeLength_north (c : CartesianCell2D) : edgeLength c .north = c.dθ := rfl
@[simp] theorem edgeLength_west (c : CartesianCell2D) : edgeLength c .west = c.dφ := rfl
@[simp] theorem edgeLength_east (c : CartesianCell2D) : edgeLength c .east = c.dφ := rfl
@[simp] theorem edgeLength_south (c : CartesianCell2D) : edgeLength c .south = c.dθ := rfl

theorem edgeLength_pos (c : CartesianCell2D) (dir : NeighborDir) : 0 < edgeLength c dir := by
  cases dir <;> simp [c.hdθ, c.hdφ]

/-- Midpoint $\mathbf{x}_{i,j}$ of edge `dir` of cell `c`. -/
@[expose] noncomputable def edgeMidpoint (c : CartesianCell2D) : NeighborDir → ℝ × ℝ
  | .north => (c.θc, φTop c)
  | .west => (θLeft c, c.φc)
  | .east => (θRight c, c.φc)
  | .south => (c.θc, φBottom c)

@[simp] theorem edgeMidpoint_north (c : CartesianCell2D) :
    edgeMidpoint c .north = (c.θc, φTop c) := rfl
@[simp] theorem edgeMidpoint_west (c : CartesianCell2D) :
    edgeMidpoint c .west = (θLeft c, c.φc) := rfl
@[simp] theorem edgeMidpoint_east (c : CartesianCell2D) :
    edgeMidpoint c .east = (θRight c, c.φc) := rfl
@[simp] theorem edgeMidpoint_south (c : CartesianCell2D) :
    edgeMidpoint c .south = (c.θc, φBottom c) := rfl

/-- Parameterization $\gamma(s)$ of edge $E_{i,j}$ for $s \in [-1/2, 1/2]$ centered at
$\mathbf{x}_{i,j} = \gamma(0)$. -/
@[expose] noncomputable def edgePoint (c : CartesianCell2D) (dir : NeighborDir) (s : ℝ) : ℝ × ℝ :=
  match dir with
  | .north => (c.θc + s * c.dθ, φTop c)
  | .west => (θLeft c, c.φc + s * c.dφ)
  | .east => (θRight c, c.φc + s * c.dφ)
  | .south => (c.θc + s * c.dθ, φBottom c)

@[simp] theorem edgePoint_north (c : CartesianCell2D) (s : ℝ) :
    edgePoint c .north s = (c.θc + s * c.dθ, φTop c) := rfl
@[simp] theorem edgePoint_west (c : CartesianCell2D) (s : ℝ) :
    edgePoint c .west s = (θLeft c, c.φc + s * c.dφ) := rfl
@[simp] theorem edgePoint_east (c : CartesianCell2D) (s : ℝ) :
    edgePoint c .east s = (θRight c, c.φc + s * c.dφ) := rfl
@[simp] theorem edgePoint_south (c : CartesianCell2D) (s : ℝ) :
    edgePoint c .south s = (c.θc + s * c.dθ, φBottom c) := rfl
@[simp] theorem edgePoint_zero (c : CartesianCell2D) (dir : NeighborDir) :
    edgePoint c dir 0 = edgeMidpoint c dir := by cases dir <;> simp

theorem edgePoint_mem_cellSet (c : CartesianCell2D) (dir : NeighborDir) {s : ℝ}
    (hs1 : -1 / 2 ≤ s) (hs2 : s ≤ 1 / 2) : edgePoint c dir s ∈ cellSet c := by
  rw [mem_cellSet_iff]
  have hdθ : 0 < c.dθ := c.hdθ
  have hdφ : 0 < c.dφ := c.hdφ
  cases dir <;>
    simp only [edgePoint_north, edgePoint_west, edgePoint_east, edgePoint_south,
      θLeft_def, θRight_def, φBottom_def, φTop_def] <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- Neighboring cell sharing edge `dir` with `c`. -/
@[expose]
noncomputable def neighborCell (c : CartesianCell2D) (dir : NeighborDir) : CartesianCell2D :=
  match dir with
  | .north => ⟨c.θc, c.φc + c.dφ, c.dθ, c.dφ, c.hdθ, c.hdφ⟩
  | .west => ⟨c.θc - c.dθ, c.φc, c.dθ, c.dφ, c.hdθ, c.hdφ⟩
  | .east => ⟨c.θc + c.dθ, c.φc, c.dθ, c.dφ, c.hdθ, c.hdφ⟩
  | .south => ⟨c.θc, c.φc - c.dφ, c.dθ, c.dφ, c.hdθ, c.hdφ⟩

@[simp] theorem neighborCell_north (c : CartesianCell2D) :
    neighborCell c .north = ⟨c.θc, c.φc + c.dφ, c.dθ, c.dφ, c.hdθ, c.hdφ⟩ := rfl
@[simp] theorem neighborCell_west (c : CartesianCell2D) :
    neighborCell c .west = ⟨c.θc - c.dθ, c.φc, c.dθ, c.dφ, c.hdθ, c.hdφ⟩ := rfl
@[simp] theorem neighborCell_east (c : CartesianCell2D) :
    neighborCell c .east = ⟨c.θc + c.dθ, c.φc, c.dθ, c.dφ, c.hdθ, c.hdφ⟩ := rfl
@[simp] theorem neighborCell_south (c : CartesianCell2D) :
    neighborCell c .south = ⟨c.θc, c.φc - c.dφ, c.dθ, c.dφ, c.hdθ, c.hdφ⟩ := rfl

@[simp] theorem neighborCell_opposite (c : CartesianCell2D) (dir : NeighborDir) :
    neighborCell (neighborCell c dir) dir.opposite = c := by
  cases dir <;> ext <;> simp

@[simp] theorem neighborCell_edgeLength (c : CartesianCell2D) (dir : NeighborDir) :
    edgeLength (neighborCell c dir) dir.opposite = edgeLength c dir := by cases dir <;> rfl

@[simp] theorem neighborCell_edgePoint (c : CartesianCell2D) (dir : NeighborDir) (s : ℝ) :
    edgePoint (neighborCell c dir) dir.opposite s = edgePoint c dir s := by
  cases dir <;> ext <;> simp [θLeft_def, θRight_def, φBottom_def, φTop_def] <;> ring

@[simp] theorem neighborCell_edgeMidpoint (c : CartesianCell2D) (dir : NeighborDir) :
    edgeMidpoint (neighborCell c dir) dir.opposite = edgeMidpoint c dir := by
  simpa using neighborCell_edgePoint c dir 0

/-- Five-cell stencil $(\Omega_0, \Omega_1, \Omega_2, \Omega_3, \Omega_4)$ for the second-order
scheme. -/
@[expose] noncomputable def stencil5 (c : CartesianCell2D) : Fin 5 → CartesianCell2D
  | ⟨0, _⟩ => c
  | ⟨1, _⟩ => neighborCell c .north
  | ⟨2, _⟩ => neighborCell c .west
  | ⟨3, _⟩ => neighborCell c .east
  | ⟨4, _⟩ => neighborCell c .south

@[simp] theorem stencil5_zero (c : CartesianCell2D) : stencil5 c 0 = c := rfl
@[simp] theorem stencil5_one (c : CartesianCell2D) : stencil5 c 1 = neighborCell c .north := rfl
@[simp] theorem stencil5_two (c : CartesianCell2D) : stencil5 c 2 = neighborCell c .west := rfl
@[simp] theorem stencil5_three (c : CartesianCell2D) : stencil5 c 3 = neighborCell c .east := rfl
@[simp] theorem stencil5_four (c : CartesianCell2D) : stencil5 c 4 = neighborCell c .south := rfl

/-- Nine-cell $3 \times 3$ stencil $(\Omega_0, \Omega_1, \dots, \Omega_8)$ for the third-order
scheme. -/
@[expose] noncomputable def stencil9 (c : CartesianCell2D) : Fin 9 → CartesianCell2D
  | ⟨0, _⟩ => c
  | ⟨1, _⟩ => ⟨c.θc - c.dθ, c.φc + c.dφ, c.dθ, c.dφ, c.hdθ, c.hdφ⟩
  | ⟨2, _⟩ => neighborCell c .north
  | ⟨3, _⟩ => ⟨c.θc + c.dθ, c.φc + c.dφ, c.dθ, c.dφ, c.hdθ, c.hdφ⟩
  | ⟨4, _⟩ => neighborCell c .west
  | ⟨5, _⟩ => neighborCell c .east
  | ⟨6, _⟩ => ⟨c.θc - c.dθ, c.φc - c.dφ, c.dθ, c.dφ, c.hdθ, c.hdφ⟩
  | ⟨7, _⟩ => neighborCell c .south
  | ⟨8, _⟩ => ⟨c.θc + c.dθ, c.φc - c.dφ, c.dθ, c.dφ, c.hdθ, c.hdφ⟩

@[simp] theorem stencil9_zero (c : CartesianCell2D) : stencil9 c 0 = c := rfl
@[simp] theorem stencil9_two (c : CartesianCell2D) : stencil9 c 2 = neighborCell c .north := rfl
@[simp] theorem stencil9_four (c : CartesianCell2D) : stencil9 c 4 = neighborCell c .west := rfl
@[simp] theorem stencil9_five (c : CartesianCell2D) : stencil9 c 5 = neighborCell c .east := rfl
@[simp] theorem stencil9_seven (c : CartesianCell2D) : stencil9 c 7 = neighborCell c .south := rfl

/-- Outward normal length-weighted sum over the four edges of a cell vanishes. -/
theorem sum_edgeLength_smul_edgeNormal (c : CartesianCell2D) :
    ∑ dir : NeighborDir, ((edgeLength c dir * (edgeNormal dir).1,
      edgeLength c dir * (edgeNormal dir).2) : ℝ × ℝ) = (0, 0) := by
  rw [sum_neighborDir]; ext <;> simp

/-- Boundary flux sum of a constant vector field `(Fθ, Fφ)` over the four cell edges vanishes. -/
theorem sum_edge_flux_const {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c : CartesianCell2D) (Fθ Fφ : E) :
    ∑ dir : NeighborDir, edgeLength c dir •
      ((edgeNormal dir).1 • Fθ + (edgeNormal dir).2 • Fφ) = 0 := by
  rw [sum_neighborDir]
  simp only [edgeLength_north, edgeNormal_north, edgeLength_west, edgeNormal_west,
    edgeLength_east, edgeNormal_east, edgeLength_south, edgeNormal_south]
  module

/-- Midpoint boundary flux sum of an affine vector field equals $|V_i| \, (a_1 + b_2)$. -/
theorem sum_edgeMidpoint_flux_affine {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c : CartesianCell2D) (a₀ a₁ a₂ b₀ b₁ b₂ : E) :
    ∑ dir : NeighborDir, edgeLength c dir •
      ((edgeNormal dir).1 •
          (a₀ + (edgeMidpoint c dir).1 • a₁ + (edgeMidpoint c dir).2 • a₂) +
        (edgeNormal dir).2 •
          (b₀ + (edgeMidpoint c dir).1 • b₁ + (edgeMidpoint c dir).2 • b₂)) =
      cellArea c • (a₁ + b₂) := by
  rw [sum_neighborDir]
  simp only [edgeLength_north, edgeNormal_north, edgeMidpoint_north,
    edgeLength_west, edgeNormal_west, edgeMidpoint_west,
    edgeLength_east, edgeNormal_east, edgeMidpoint_east,
    edgeLength_south, edgeNormal_south, edgeMidpoint_south,
    θLeft_def, θRight_def, φBottom_def, φTop_def, cellArea_def]
  module

/-- Adjacent-cell flux conservation across any shared edge. -/
theorem adjacent_edge_flux_antisymm {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c : CartesianCell2D) (dir : NeighborDir) (Fθ Fφ : ℝ × ℝ → E) (s : ℝ) :
    edgeLength c dir •
        ((edgeNormal dir).1 • Fθ (edgePoint c dir s) +
          (edgeNormal dir).2 • Fφ (edgePoint c dir s)) +
      edgeLength (neighborCell c dir) dir.opposite •
        ((edgeNormal dir.opposite).1 •
            Fθ (edgePoint (neighborCell c dir) dir.opposite s) +
          (edgeNormal dir.opposite).2 •
            Fφ (edgePoint (neighborCell c dir) dir.opposite s)) = 0 := by
  rw [neighborCell_edgeLength, neighborCell_edgePoint, edgeNormal_opposite]
  module

/-! ### 2. Quadrature Rules on `[-1/2, 1/2]` and Cartesian Cells -/

/-- A `K`-point 2D quadrature rule on the reference cell $[-1/2, 1/2]^2$. -/
@[ext]
structure CellQuadRule (K : ℕ) where
  /-- Reference quadrature nodes $(\xi_l, \eta_l) \in [-1/2, 1/2]^2$. -/
  nodes : Fin K → ℝ × ℝ
  /-- Reference quadrature weights $\beta_l$ summing to $1$. -/
  weights : Fin K → ℝ

/-- Construct a tensor-product 2D quadrature rule on $[-1/2, 1/2]^2$ from two `PaperLib` unit
interval rules `qx, qy : Quadrature.UnitRule` shifted by $-1/2$. -/
@[expose] noncomputable def CellQuadRule.ofUnitRules {m n : ℕ}
    (qx : Quadrature.UnitRule m) (qy : Quadrature.UnitRule n) : CellQuadRule (m * n) where
  nodes k :=
    let ij := finProdFinEquiv.symm k
    (qx.nodes ij.1 - 1 / 2, qy.nodes ij.2 - 1 / 2)
  weights k :=
    let ij := finProdFinEquiv.symm k
    qx.weights ij.1 * qy.weights ij.2

/-- Evaluate a 2D reference cell quadrature rule on a vector-valued function. -/
@[expose] def CellQuadRule.apply {K : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (q : CellQuadRule K) (f : ℝ × ℝ → E) : E :=
  ∑ l : Fin K, q.weights l • f (q.nodes l)

theorem CellQuadRule.apply_def {K : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (q : CellQuadRule K) (f : ℝ × ℝ → E) :
    q.apply f = ∑ l : Fin K, q.weights l • f (q.nodes l) := rfl

/-- One-point midpoint unit quadrature rule from `PaperLib` (`gaussLegendreUnitRule 0`). -/
@[expose]
noncomputable def midpointRule1D : Quadrature.UnitRule 1 := Quadrature.gaussLegendreUnitRule 0

theorem midpointRule1D_def : midpointRule1D = Quadrature.gaussLegendreUnitRule 0 := rfl

@[simp] theorem midpointRule1D_nodes (l : Fin 1) : midpointRule1D.nodes l = 1 / 2 := by
  rw [Fin.fin_one_eq_zero l]; exact Quadrature.gaussLegendreUnitNodes_zero_zero

theorem midpointRule1D_nodes_sub_half (l : Fin 1) :
    midpointRule1D.nodes l - 1 / 2 = 0 := by
  simp

@[simp] theorem midpointRule1D_weights (l : Fin 1) : midpointRule1D.weights l = 1 := by
  rw [Fin.fin_one_eq_zero l]; exact Quadrature.gaussLegendreUnitRule_zero_weights_zero

/-- Two-point Gauss-Legendre unit quadrature rule from `PaperLib` (`gaussLegendreUnitRule 1`),
giving reference nodes $\pm 1/\sqrt{12}$ on $[-1/2, 1/2]$. -/
@[expose]
noncomputable def gauss2Rule1D : Quadrature.UnitRule 2 := Quadrature.gaussLegendreUnitRule 1

theorem gauss2Rule1D_def : gauss2Rule1D = Quadrature.gaussLegendreUnitRule 1 := rfl

@[simp] theorem gauss2Rule1D_nodes_zero :
    gauss2Rule1D.nodes 0 = (Real.sqrt 3 - 1) / (2 * Real.sqrt 3) :=
  Quadrature.gaussLegendreUnitNodes_one_zero

@[simp] theorem gauss2Rule1D_nodes_one :
    gauss2Rule1D.nodes 1 = (Real.sqrt 3 + 1) / (2 * Real.sqrt 3) :=
  Quadrature.gaussLegendreUnitNodes_one_one

private lemma sqrt_twelve_eq_two_mul_sqrt_three : Real.sqrt 12 = 2 * Real.sqrt 3 := by
  rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]

theorem gauss2Rule1D_nodes_zero_sub_half :
    gauss2Rule1D.nodes 0 - 1 / 2 = -(1 / Real.sqrt 12) := by
  rw [gauss2Rule1D_nodes_zero, sqrt_twelve_eq_two_mul_sqrt_three]
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  field_simp; ring

theorem gauss2Rule1D_nodes_one_sub_half :
    gauss2Rule1D.nodes 1 - 1 / 2 = 1 / Real.sqrt 12 := by
  rw [gauss2Rule1D_nodes_one, sqrt_twelve_eq_two_mul_sqrt_three]
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  field_simp; ring

theorem gauss2Rule1D_weights_zero : gauss2Rule1D.weights 0 = 1 / 2 :=
  Quadrature.gaussLegendreUnitRule_one_weights_zero

theorem gauss2Rule1D_weights_one : gauss2Rule1D.weights 1 = 1 / 2 :=
  Quadrature.gaussLegendreUnitRule_one_weights_one

@[simp] theorem gauss2Rule1D_weights (l : Fin 2) : gauss2Rule1D.weights l = 1 / 2 := by
  fin_cases l
  · exact gauss2Rule1D_weights_zero
  · exact gauss2Rule1D_weights_one

/-- One-point cell midpoint quadrature rule built as `midpointRule1D × midpointRule1D`. -/
@[expose] noncomputable def midpointCellRule : CellQuadRule 1 :=
  CellQuadRule.ofUnitRules midpointRule1D midpointRule1D

@[simp] theorem midpointCellRule_nodes (l : Fin 1) : midpointCellRule.nodes l = (0, 0) := by
  rw [Fin.fin_one_eq_zero l]; simp [midpointCellRule, CellQuadRule.ofUnitRules]

@[simp] theorem midpointCellRule_weights (l : Fin 1) : midpointCellRule.weights l = 1 := by
  rw [Fin.fin_one_eq_zero l]; simp [midpointCellRule, CellQuadRule.ofUnitRules]

/-- Four-point $2 \times 2$ cell Gauss quadrature rule built as `gauss2Rule1D × gauss2Rule1D`,
with nodes $(\pm 1/\sqrt{12}, \pm 1/\sqrt{12})$. -/
@[expose] noncomputable def gauss2x2CellRule : CellQuadRule 4 :=
  CellQuadRule.ofUnitRules gauss2Rule1D gauss2Rule1D

@[simp] theorem gauss2x2CellRule_nodes_zero :
    gauss2x2CellRule.nodes 0 = (-(1 / Real.sqrt 12), -(1 / Real.sqrt 12)) := by
  rw [gauss2x2CellRule, CellQuadRule.ofUnitRules]; dsimp only
  rw [show finProdFinEquiv.symm (0 : Fin (2 * 2)) = (0, 0) by decide]
  simp only [gauss2Rule1D_nodes_zero_sub_half]

@[simp] theorem gauss2x2CellRule_nodes_one :
    gauss2x2CellRule.nodes 1 = (-(1 / Real.sqrt 12), 1 / Real.sqrt 12) := by
  rw [gauss2x2CellRule, CellQuadRule.ofUnitRules]; dsimp only
  rw [show finProdFinEquiv.symm (1 : Fin (2 * 2)) = (0, 1) by decide]
  simp only [gauss2Rule1D_nodes_zero_sub_half, gauss2Rule1D_nodes_one_sub_half]

@[simp] theorem gauss2x2CellRule_nodes_two :
    gauss2x2CellRule.nodes 2 = (1 / Real.sqrt 12, -(1 / Real.sqrt 12)) := by
  rw [gauss2x2CellRule, CellQuadRule.ofUnitRules]; dsimp only
  rw [show finProdFinEquiv.symm (2 : Fin (2 * 2)) = (1, 0) by decide]
  simp only [gauss2Rule1D_nodes_zero_sub_half, gauss2Rule1D_nodes_one_sub_half]

@[simp] theorem gauss2x2CellRule_nodes_three :
    gauss2x2CellRule.nodes 3 = (1 / Real.sqrt 12, 1 / Real.sqrt 12) := by
  rw [gauss2x2CellRule, CellQuadRule.ofUnitRules]; dsimp only
  rw [show finProdFinEquiv.symm (3 : Fin (2 * 2)) = (1, 1) by decide]
  simp only [gauss2Rule1D_nodes_one_sub_half]

@[simp] theorem gauss2x2CellRule_weights (l : Fin 4) : gauss2x2CellRule.weights l = 1 / 4 := by
  simp only [gauss2x2CellRule, CellQuadRule.ofUnitRules, gauss2Rule1D_weights]; norm_num

/-- Physical edge quadrature point $\gamma_{i,j}^l$ on edge `dir` of cell `c` for a `UnitRule`. -/
@[expose] noncomputable def edgeQuadPoint {n : ℕ} (c : CartesianCell2D) (dir : NeighborDir)
    (q : Quadrature.UnitRule n) (l : Fin n) : ℝ × ℝ :=
  edgePoint c dir (q.nodes l - 1 / 2)

theorem edgeQuadPoint_def {n : ℕ} (c : CartesianCell2D) (dir : NeighborDir)
    (q : Quadrature.UnitRule n) (l : Fin n) :
    edgeQuadPoint c dir q l = edgePoint c dir (q.nodes l - 1 / 2) := rfl

theorem edgeQuadPoint_midpoint (c : CartesianCell2D) (dir : NeighborDir) (l : Fin 1) :
    edgeQuadPoint c dir midpointRule1D l = edgeMidpoint c dir := by
  simp [edgeQuadPoint_def]

/-- Physical cell quadrature point $\mathbf{x}_i^l$ inside cell `c`. -/
@[expose] noncomputable def cellQuadPoint {K : ℕ} (c : CartesianCell2D) (q : CellQuadRule K)
    (l : Fin K) : ℝ × ℝ :=
  (c.θc + (q.nodes l).1 * c.dθ, c.φc + (q.nodes l).2 * c.dφ)

theorem cellQuadPoint_def {K : ℕ} (c : CartesianCell2D) (q : CellQuadRule K) (l : Fin K) :
    cellQuadPoint c q l = (c.θc + (q.nodes l).1 * c.dθ, c.φc + (q.nodes l).2 * c.dφ) := rfl

theorem cellQuadPoint_midpoint (c : CartesianCell2D) (l : Fin 1) :
    cellQuadPoint c midpointCellRule l = (c.θc, c.φc) := by
  simp [cellQuadPoint_def]

/-- Evaluate a `PaperLib` 1D unit quadrature rule along edge `dir` of cell `c` (parameterized
over $s \in [-1/2, 1/2]$ via `Quadrature.UnitRule.evalInterval (-1 / 2) 1`). -/
@[expose] noncomputable def unitRuleApplyOn {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (q : Quadrature.UnitRule n) (c : CartesianCell2D) (dir : NeighborDir)
    (f : ℝ × ℝ → E) : E :=
  q.evalInterval (-1 / 2 : ℝ) 1 (fun s => f (edgePoint c dir s))

theorem unitRuleApplyOn_def {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (q : Quadrature.UnitRule n) (c : CartesianCell2D) (dir : NeighborDir) (f : ℝ × ℝ → E) :
    unitRuleApplyOn q c dir f = q.evalInterval (-1 / 2 : ℝ) 1 (fun s => f (edgePoint c dir s)) :=
  rfl

theorem unitRuleApplyOn_eq_sum {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (q : Quadrature.UnitRule n) (c : CartesianCell2D) (dir : NeighborDir) (f : ℝ × ℝ → E) :
    unitRuleApplyOn q c dir f = ∑ l : Fin n, q.weights l • f (edgeQuadPoint c dir q l) := by
  simp only [unitRuleApplyOn, Quadrature.UnitRule.evalInterval_apply, one_smul, one_mul,
    edgeQuadPoint_def]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show (-1 / 2 : ℝ) + q.nodes l = q.nodes l - 1 / 2 by ring]

/-- Evaluate a 2D cell quadrature rule on cell `c`. -/
@[expose] noncomputable def CellQuadRule.applyOn {K : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (q : CellQuadRule K) (c : CartesianCell2D) (f : ℝ × ℝ → E) : E :=
  ∑ l : Fin K, q.weights l • f (cellQuadPoint c q l)

theorem CellQuadRule.applyOn_def {K : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (q : CellQuadRule K) (c : CartesianCell2D) (f : ℝ × ℝ → E) :
    q.applyOn c f = ∑ l : Fin K, q.weights l • f (cellQuadPoint c q l) := rfl

private theorem intervalIntegrable_sum {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) (a b : ℝ) (f : ι → ℝ → E)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) MeasureTheory.volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

private theorem intervalIntegral_sum_finset {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset ι) (a b : ℝ) (f : ι → ℝ → E)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
        (intervalIntegrable_sum s a b f (fun j hj => hf j (Finset.mem_insert_of_mem hj))),
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

private theorem natDegree_affine_le (a b : ℝ) :
    (Polynomial.C a + Polynomial.C b * Polynomial.X).natDegree ≤ 1 := by
  calc (Polynomial.C a + Polynomial.C b * Polynomial.X).natDegree
      ≤ max (Polynomial.C a).natDegree (Polynomial.C b * Polynomial.X).natDegree :=
        Polynomial.natDegree_add_le _ _
    _ ≤ max 0 (0 + 1) := by gcongr <;> [simp; exact Polynomial.natDegree_mul_le.trans (by simp)]
    _ = 1 := rfl

/-- Exactness of `midpointRule1D` for all polynomials of degree $\le 1$ on $[-1/2, 1/2]$, derived
from `Quadrature.isExactOfDegree_gaussLegendreUnitRule 0`. -/
theorem midpointRule1D_exact_linear (P : Polynomial ℝ) (hP : P.natDegree ≤ 1) :
    ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), P.eval x =
      midpointRule1D.evalInterval (-1 / 2 : ℝ) 1 (fun x => P.eval x) := by
  have hex := (Quadrature.isExactOfDegree_gaussLegendreUnitRule 0).evalInterval_poly
    (-1 / 2 : ℝ) 1 (p := P) (by simpa using hP)
  rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at hex; exact hex.symm

/-- Exactness of `gauss2Rule1D` for all polynomials of degree $\le 3$ on $[-1/2, 1/2]$, derived
from `Quadrature.isExactOfDegree_gaussLegendreUnitRule 1`. -/
theorem gauss2Rule1D_exact_cubic (P : Polynomial ℝ) (hP : P.natDegree ≤ 3) :
    ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), P.eval x =
      gauss2Rule1D.evalInterval (-1 / 2 : ℝ) 1 (fun x => P.eval x) := by
  have hex := (Quadrature.isExactOfDegree_gaussLegendreUnitRule 1).evalInterval_poly
    (-1 / 2 : ℝ) 1 (p := P) (by simpa using hP)
  rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at hex; exact hex.symm

private theorem intervalIntegral_cell_rescaled (a b : ℝ) (hb : b ≠ 0) (f : ℝ → ℝ) :
    b * ∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f (a + s * b) =
      ∫ x in (a - b / 2)..(a + b / 2), f x := by
  rw [intervalIntegral.integral_comp_mul_right (fun x => f (a + x)) hb, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hb, one_mul, intervalIntegral.integral_comp_add_left f a]
  congr 1 <;> ring

private theorem cellMidpoint_exact_affine (c : CartesianCell2D) (b₀ b₁ b₂ : ℝ) :
    (∫ θ in θLeft c..θRight c, ∫ φ in φBottom c..φTop c, b₀ + b₁ * θ + b₂ * φ) =
      cellArea c * midpointCellRule.applyOn c (fun x => b₀ + b₁ * x.1 + b₂ * x.2) := by
  have hφ : ∀ θ : ℝ, ∫ φ in φBottom c..φTop c, b₀ + b₁ * θ + b₂ * φ =
      c.dφ * (b₀ + b₁ * θ + b₂ * c.φc) := fun θ => by
    rw [φBottom_def, φTop_def, ← intervalIntegral_cell_rescaled c.φc c.dφ c.hdφ.ne']
    congr 1
    let P : Polynomial ℝ := Polynomial.C (b₀ + b₁ * θ + b₂ * c.φc) +
      Polynomial.C (b₂ * c.dφ) * Polynomial.X
    have hP : ∀ t : ℝ, b₀ + b₁ * θ + b₂ * (c.φc + t * c.dφ) = P.eval t := fun t => by
      simp [P]; ring
    simp_rw [hP]; rw [midpointRule1D_exact_linear P (natDegree_affine_le _ _)]
    simp only [Quadrature.UnitRule.evalInterval_apply, Fin.sum_univ_one, midpointRule1D_weights,
      midpointRule1D_nodes, P, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, one_smul, one_mul]
    ring
  simp_rw [hφ]
  rw [intervalIntegral.integral_const_mul, θLeft_def, θRight_def,
    ← intervalIntegral_cell_rescaled c.θc c.dθ c.hdθ.ne']
  let Q : Polynomial ℝ := Polynomial.C (b₀ + b₁ * c.θc + b₂ * c.φc) +
    Polynomial.C (b₁ * c.dθ) * Polynomial.X
  have hQ : ∀ s : ℝ, b₀ + b₁ * (c.θc + s * c.dθ) + b₂ * c.φc = Q.eval s := fun s => by
    simp [Q]; ring
  simp_rw [hQ]; rw [midpointRule1D_exact_linear Q (natDegree_affine_le _ _)]
  simp only [Quadrature.UnitRule.evalInterval_apply, Fin.sum_univ_one, midpointRule1D_weights,
    midpointRule1D_nodes, Q, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
    Polynomial.eval_X, CellQuadRule.applyOn_def, midpointCellRule_nodes, midpointCellRule_weights,
    cellQuadPoint_def, cellArea_def, one_smul, one_mul, zero_mul, add_zero]
  ring

private lemma gauss2_integral_pow (a d : ℝ) (hd : d ≠ 0) (k : ℕ) (hk : k ≤ 3) :
    ∫ x in (a - d / 2)..(a + d / 2), x ^ k =
      d * gauss2Rule1D.evalInterval (-1 / 2 : ℝ) 1 (fun t => (a + t * d) ^ k) := by
  rw [← intervalIntegral_cell_rescaled a d hd (fun x => x ^ k)]; congr 1
  let P : Polynomial ℝ := (Polynomial.C a + Polynomial.C d * Polynomial.X) ^ k
  have hP_deg : P.natDegree ≤ 3 := Polynomial.natDegree_pow_le.trans
    ((mul_le_mul_of_nonneg_left (natDegree_affine_le _ _) (Nat.zero_le k)).trans (by omega))
  have hP : ∀ t : ℝ, (a + t * d) ^ k = P.eval t := fun t => by simp [P, mul_comm t d]
  simp_rw [hP]; exact gauss2Rule1D_exact_cubic P hP_deg

/-- Exactness of `gauss2x2CellRule` on any bicubic polynomial over $V_i$. -/
theorem cellGauss2x2_exact_bicubic (c : CartesianCell2D) (a : Fin 4 → Fin 4 → ℝ) :
    (∫ θ in θLeft c..θRight c, ∫ φ in φBottom c..φTop c,
        ∑ i : Fin 4, ∑ j : Fin 4, a i j * θ ^ (i : ℕ) * φ ^ (j : ℕ)) =
      cellArea c * gauss2x2CellRule.applyOn c
        (fun x => ∑ i : Fin 4, ∑ j : Fin 4, a i j * x.1 ^ (i : ℕ) * x.2 ^ (j : ℕ)) := by
  have hmono (m n : ℕ) (hm : m ≤ 3) (hn : n ≤ 3) :
      (∫ θ in θLeft c..θRight c, ∫ φ in φBottom c..φTop c, θ ^ m * φ ^ n) =
        cellArea c * gauss2x2CellRule.applyOn c (fun x => x.1 ^ m * x.2 ^ n) := by
    have hφ (θ : ℝ) : ∫ φ in φBottom c..φTop c, θ ^ m * φ ^ n =
        θ ^ m * (c.dφ * gauss2Rule1D.evalInterval (-1 / 2 : ℝ) 1
          (fun t => (c.φc + t * c.dφ) ^ n)) := by
      rw [intervalIntegral.integral_const_mul, φBottom_def, φTop_def,
        gauss2_integral_pow c.φc c.dφ c.hdφ.ne' n hn]
    simp_rw [hφ]; rw [intervalIntegral.integral_mul_const, θLeft_def, θRight_def,
      gauss2_integral_pow c.θc c.dθ c.hdθ.ne' m hm]
    simp only [Quadrature.UnitRule.evalInterval_apply, CellQuadRule.applyOn_def,
      Fin.sum_univ_two, Fin.sum_univ_four, gauss2Rule1D_weights, one_mul,
      show ∀ x : ℝ, (-1 / 2 : ℝ) + x = x - 1 / 2 from fun x => by ring,
      gauss2Rule1D_nodes_zero_sub_half, gauss2Rule1D_nodes_one_sub_half,
      gauss2x2CellRule_weights, gauss2x2CellRule_nodes_zero, gauss2x2CellRule_nodes_one,
      gauss2x2CellRule_nodes_two, gauss2x2CellRule_nodes_three, cellQuadPoint_def, cellArea_def,
      smul_eq_mul]
    ring
  have hint_inner (θ : ℝ) :
      (∫ φ in φBottom c..φTop c,
          ∑ i : Fin 4, ∑ j : Fin 4, a i j * θ ^ (i : ℕ) * φ ^ (j : ℕ)) =
        ∑ i : Fin 4, ∑ j : Fin 4,
          (a i j * ∫ φ in φBottom c..φTop c, φ ^ (j : ℕ)) * θ ^ (i : ℕ) := by
    rw [intervalIntegral_sum_finset Finset.univ (φBottom c) (φTop c)
      (fun i φ => ∑ j : Fin 4, a i j * θ ^ (i : ℕ) * φ ^ (j : ℕ))
      (fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral_sum_finset Finset.univ (φBottom c) (φTop c)
      (fun j φ => a i j * θ ^ (i : ℕ) * φ ^ (j : ℕ))
      (fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul]; ring
  simp_rw [hint_inner]
  rw [intervalIntegral_sum_finset Finset.univ (θLeft c) (θRight c)
    (fun i θ => ∑ j : Fin 4, (a i j * ∫ φ in φBottom c..φTop c, φ ^ (j : ℕ)) * θ ^ (i : ℕ))
    (fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
  have houter (i : Fin 4) :
      (∫ θ in θLeft c..θRight c,
          ∑ j : Fin 4, (a i j * ∫ φ in φBottom c..φTop c, φ ^ (j : ℕ)) * θ ^ (i : ℕ)) =
        ∑ j : Fin 4, a i j *
          (∫ θ in θLeft c..θRight c, ∫ φ in φBottom c..φTop c, θ ^ (i : ℕ) * φ ^ (j : ℕ)) := by
    rw [intervalIntegral_sum_finset Finset.univ (θLeft c) (θRight c)
      (fun j θ => (a i j * ∫ φ in φBottom c..φTop c, φ ^ (j : ℕ)) * θ ^ (i : ℕ))
      (fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul]
    simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]; ring
  simp_rw [houter, fun (i j : Fin 4) =>
    hmono i j (Nat.lt_succ_iff.mp i.isLt) (Nat.lt_succ_iff.mp j.isLt)]
  simp only [CellQuadRule.applyOn_def, smul_eq_mul, Finset.mul_sum]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

/-! ### 3. 1D PVM and 2D Path-Conservative Fluctuations -/

/-- Evaluate a polynomial $P_n(x)$ on a $3 \times 3$ real matrix $A$. -/
@[expose] noncomputable def evalMatrixPoly (P : Polynomial ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Polynomial.aeval A P

theorem evalMatrixPoly_def (P : Polynomial ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    evalMatrixPoly P A = Polynomial.aeval A P := rfl

theorem evalMatrixPoly_eq_sum (P : Polynomial ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    evalMatrixPoly P A = ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j • A ^ j := by
  rw [evalMatrixPoly_def]; conv_lhs => rw [Polynomial.as_sum_range P]
  simp [map_sum, Polynomial.aeval_monomial, ← Algebra.smul_def]

/-- Roe-averaged normal velocity $\tilde{u}_1$ for system `(SM1.1)`. -/
@[expose] noncomputable def roeU1 (UL UR : Fin 3 → ℝ) : ℝ :=
  (UL 1 / Real.sqrt (UL 0) + UR 1 / Real.sqrt (UR 0)) / (Real.sqrt (UL 0) + Real.sqrt (UR 0))

/-- Roe-averaged tangential velocity $\tilde{u}_2$ for system `(SM1.1)`. -/
@[expose] noncomputable def roeU2 (UL UR : Fin 3 → ℝ) : ℝ :=
  (UL 2 / Real.sqrt (UL 0) + UR 2 / Real.sqrt (UR 0)) / (Real.sqrt (UL 0) + Real.sqrt (UR 0))

/-- Standard Roe matrix $J_F(g, \sigma, U_{\sigma,L}, U_{\sigma,R})$ for `(SM1.1)`. -/
@[expose] noncomputable def roeMatrix1D (g σ : ℝ) (UL UR : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let hHalf := g * (UL 0 + UR 0) / (2 * σ)
  let u1 := roeU1 UL UR
  let u2 := roeU2 UL UR
  !![0, 1, 0; hHalf - u1 ^ 2, 2 * u1, 0; -(u1 * u2), u2, u1]

theorem roeMatrix1D_def (g σ : ℝ) (UL UR : Fin 3 → ℝ) :
    roeMatrix1D g σ UL UR =
      !![0, 1, 0;
        g * (UL 0 + UR 0) / (2 * σ) - roeU1 UL UR ^ 2, 2 * roeU1 UL UR, 0;
        -(roeU1 UL UR * roeU2 UL UR), roeU2 UL UR, roeU1 UL UR] := rfl

@[simp] theorem roeMatrix1D_mulVec_zero (g σ : ℝ) (UL UR v : Fin 3 → ℝ) :
    (roeMatrix1D g σ UL UR *ᵥ v) 0 = v 1 := by
  simp [roeMatrix1D, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

@[simp] theorem roeMatrix1D_mulVec_one (g σ : ℝ) (UL UR v : Fin 3 → ℝ) :
    (roeMatrix1D g σ UL UR *ᵥ v) 1 =
      (g * (UL 0 + UR 0) / (2 * σ) - roeU1 UL UR ^ 2) * v 0 + 2 * roeU1 UL UR * v 1 := by
  simp [roeMatrix1D, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

@[simp] theorem roeMatrix1D_mulVec_two (g σ : ℝ) (UL UR v : Fin 3 → ℝ) :
    (roeMatrix1D g σ UL UR *ᵥ v) 2 =
      -(roeU1 UL UR * roeU2 UL UR) * v 0 + roeU2 UL UR * v 1 + roeU1 UL UR * v 2 := by
  simp [roeMatrix1D, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Exact Roe jump identity for `(SM1.1)`. -/
theorem roeMatrix1D_mulVec_sub (g σ : ℝ) (UL UR : Fin 3 → ℝ)
    (hσ : σ ≠ 0) (hL : 0 < UL 0) (hR : 0 < UR 0) :
    roeMatrix1D g σ UL UR *ᵥ (UR - UL) =
      flux1D UR - flux1D UL +
        (UR 0 - UL 0) • pressure1D (g * (UL 0 + UR 0) / (2 * σ)) := by
  obtain ⟨a, ha, ha2⟩ : ∃ a > 0, UL 0 = a ^ 2 :=
    ⟨Real.sqrt (UL 0), Real.sqrt_pos.mpr hL, (Real.sq_sqrt hL.le).symm⟩
  obtain ⟨b, hb, hb2⟩ : ∃ b > 0, UR 0 = b ^ 2 :=
    ⟨Real.sqrt (UR 0), Real.sqrt_pos.mpr hR, (Real.sq_sqrt hR.le).symm⟩
  have hab : a + b ≠ 0 := by positivity
  have hu1 : roeU1 UL UR = (UL 1 / a + UR 1 / b) / (a + b) := by
    rw [roeU1, ha2, hb2, Real.sqrt_sq ha.le, Real.sqrt_sq hb.le]
  have hu2 : roeU2 UL UR = (UL 2 / a + UR 2 / b) / (a + b) := by
    rw [roeU2, ha2, hb2, Real.sqrt_sq ha.le, Real.sqrt_sq hb.le]
  ext i; fin_cases i
  · simp
  · simp [hu1, ha2, hb2]; field_simp; ring
  · simp [hu1, hu2, ha2, hb2]; field_simp; ring

/-- Continuous acoustic pressure-jump preimage $v^*$ satisfying $J_F v^* =
(\eta_{\sigma,R} - \eta_{\sigma,L}) T^p(h_{1/2})$ whenever $h_{1/2} - \tilde{u}_1^2 \neq 0$,
agreeing with $J_F^{-1}\big((\eta_{\sigma,R} - \eta_{\sigma,L}) T^p(h_{1/2})\big)$ whenever
$\det J_F \neq 0$ and extending smoothly across the shear surface $\tilde{u}_1 = 0$. -/
@[expose] noncomputable def roePressurePreimage (g σ : ℝ) (UL UR : Fin 3 → ℝ)
    (ησL ησR : ℝ) : Fin 3 → ℝ :=
  let hHalf := g * (UL 0 + UR 0) / (2 * σ)
  let u1 := roeU1 UL UR
  let u2 := roeU2 UL UR
  let c := (ησR - ησL) * hHalf
  let a := hHalf - u1 ^ 2
  ![c / a, 0, u2 * c / a]

theorem roePressurePreimage_def (g σ : ℝ) (UL UR : Fin 3 → ℝ) (ησL ησR : ℝ) :
    roePressurePreimage g σ UL UR ησL ησR =
      ![((ησR - ησL) * (g * (UL 0 + UR 0) / (2 * σ))) /
          (g * (UL 0 + UR 0) / (2 * σ) - roeU1 UL UR ^ 2),
        0,
        roeU2 UL UR * ((ησR - ησL) * (g * (UL 0 + UR 0) / (2 * σ))) /
          (g * (UL 0 + UR 0) / (2 * σ) - roeU1 UL UR ^ 2)] := rfl

@[simp] theorem roePressurePreimage_self (g σ : ℝ) (U : Fin 3 → ℝ) (ησ : ℝ) :
    roePressurePreimage g σ U U ησ ησ = 0 := by
  ext i; fin_cases i <;> simp [roePressurePreimage_def]

/-- Exact determinant $\det J_F = -(h_{1/2} - \tilde{u}_1^2)\tilde{u}_1$ of `roeMatrix1D`. -/
theorem roeMatrix1D_det (g σ : ℝ) (UL UR : Fin 3 → ℝ) :
    (roeMatrix1D g σ UL UR).det =
      -(g * (UL 0 + UR 0) / (2 * σ) - roeU1 UL UR ^ 2) * roeU1 UL UR := by
  rw [roeMatrix1D_def, Matrix.det_fin_three]; simp; ring

/-- Smooth preimage identity $J_F v^* = (\eta_{\sigma,R} - \eta_{\sigma,L}) T^p(h_{1/2})$
for all non-sonic states $h_{1/2} - \tilde{u}_1^2 \neq 0$, including $\tilde{u}_1 = 0$. -/
theorem roeMatrix1D_mulVec_roePressurePreimage (g σ : ℝ) (UL UR : Fin 3 → ℝ)
    (ησL ησR : ℝ) (ha : g * (UL 0 + UR 0) / (2 * σ) - roeU1 UL UR ^ 2 ≠ 0) :
    roeMatrix1D g σ UL UR *ᵥ roePressurePreimage g σ UL UR ησL ησR =
      (ησR - ησL) • pressure1D (g * (UL 0 + UR 0) / (2 * σ)) := by
  ext i; fin_cases i
  · simp [roePressurePreimage_def]
  · by_cases hσ : σ = 0
    · subst hσ; simp [roePressurePreimage_def]
    · simp only [Fin.isValue, Fin.mk_one, roeMatrix1D_mulVec_one, roePressurePreimage_def,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, Pi.smul_apply,
        pressure1D_one, smul_eq_mul]
      rw [mul_div_cancel₀ _ ha]
  · change (roeMatrix1D g σ UL UR *ᵥ roePressurePreimage g σ UL UR ησL ησR) 2 =
      ((ησR - ησL) • pressure1D (g * (UL 0 + UR 0) / (2 * σ))) 2
    simp only [roeMatrix1D_mulVec_two, roePressurePreimage_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero, Pi.smul_apply, pressure1D_two,
      smul_eq_mul]
    ring

/-- Whenever $\det J_F \neq 0$, the literal matrix inverse $(J_F)^{-1} \big((\eta_{\sigma,R} -
\eta_{\sigma,L}) T^p(h_{1/2})\big)$ equals `roePressurePreimage`. -/
theorem roeMatrix1D_inv_pressure_eq_preimage (g σ : ℝ) (UL UR : Fin 3 → ℝ)
    (ησL ησR : ℝ) (hdet : (roeMatrix1D g σ UL UR).det ≠ 0) :
    (roeMatrix1D g σ UL UR)⁻¹ *ᵥ ((ησR - ησL) • pressure1D (g * (UL 0 + UR 0) / (2 * σ))) =
      roePressurePreimage g σ UL UR ησL ησR := by
  have ha : g * (UL 0 + UR 0) / (2 * σ) - roeU1 UL UR ^ 2 ≠ 0 := by
    intro h0; apply hdet; rw [roeMatrix1D_det, h0]; simp
  rw [← roeMatrix1D_mulVec_roePressurePreimage g σ UL UR ησL ησR ha, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]

/-- 1D PVM path-conservative fluctuation $\mathcal{D}^-(U_{\sigma,L}, \eta_{\sigma,L};
U_{\sigma,R}, \eta_{\sigma,R})$ from `(SM1.2)`, using the smooth acoustic pressure preimage
`roePressurePreimage` (which agrees identically with $J_F^{-1} T^p(h_{1/2})(\eta_{\sigma,R} -
\eta_{\sigma,L})$ wherever $\det J_F \neq 0$ and remains smooth across $\tilde{u}_1 = 0$). -/
@[expose] noncomputable def fluctuation1D (g : ℝ) (P : Polynomial ℝ) (σ : ℝ)
    (UL : Fin 3 → ℝ) (ησL : ℝ) (UR : Fin 3 → ℝ) (ησR : ℝ) : Fin 3 → ℝ :=
  let hHalf := g * (UL 0 + UR 0) / (2 * σ)
  let JF := roeMatrix1D g σ UL UR
  let QHalf := evalMatrixPoly P JF
  let Tp := pressure1D hHalf
  (1 / 2 : ℝ) • (flux1D UR - flux1D UL + (ησR - ησL) • Tp) -
    (1 / 2 : ℝ) • (QHalf *ᵥ (UR - UL + roePressurePreimage g σ UL UR ησL ησR))

/-- 2D rotated path-conservative fluctuation $\mathcal{D}_{i,j}^-(\gamma)$ from `(3.2)`. -/
@[expose] noncomputable def fluctuation2D (g : ℝ) (P : Polynomial ℝ) (n : ℝ × ℝ) (σ : ℝ)
    (wL : Fin 3 → ℝ) (ησL : ℝ) (wR : Fin 3 → ℝ) (ησR : ℝ) : Fin 3 → ℝ :=
  let ν := unitNormalNu n.1 n.2 σ
  (rotMatrix ν)⁻¹ *ᵥ fluctuation1D g P σ (rotMatrix ν *ᵥ wL) ησL (rotMatrix ν *ᵥ wR) ησR

/-- 2D edge numerical flux $F_{\vec{n}}(W_L) + \delta \, \mathcal{D}_{i,j}^-$. -/
@[expose] noncomputable def numericalFlux2D (g : ℝ) (P : Polynomial ℝ) (n : ℝ × ℝ) (σ : ℝ)
    (wL : Fin 3 → ℝ) (ησL : ℝ) (wR : Fin 3 → ℝ) (ησR : ℝ) : Fin 3 → ℝ :=
  normalFlux n.1 n.2 (augState4 wL σ) +
    normalDelta n.1 n.2 σ • fluctuation2D g P n σ wL ησL wR ησR

theorem fluctuation1D_def (g : ℝ) (P : Polynomial ℝ) (σ : ℝ)
    (UL : Fin 3 → ℝ) (ησL : ℝ) (UR : Fin 3 → ℝ) (ησR : ℝ) :
    fluctuation1D g P σ UL ησL UR ησR =
      (1 / 2 : ℝ) •
          (flux1D UR - flux1D UL +
            (ησR - ησL) • pressure1D (g * (UL 0 + UR 0) / (2 * σ))) -
        (1 / 2 : ℝ) • (evalMatrixPoly P (roeMatrix1D g σ UL UR) *ᵥ
          (UR - UL + roePressurePreimage g σ UL UR ησL ησR)) := rfl

/-- Wherever $\det J_F \neq 0$, `fluctuation1D` coincides verbatim with the `(SM1.2)` formula
involving `(roeMatrix1D g σ UL UR)⁻¹`. -/
theorem fluctuation1D_eq_inv_of_det_ne_zero (g : ℝ) (P : Polynomial ℝ) (σ : ℝ)
    (UL : Fin 3 → ℝ) (ησL : ℝ) (UR : Fin 3 → ℝ) (ησR : ℝ)
    (hdet : (roeMatrix1D g σ UL UR).det ≠ 0) :
    fluctuation1D g P σ UL ησL UR ησR =
      (1 / 2 : ℝ) •
          (flux1D UR - flux1D UL +
            (ησR - ησL) • pressure1D (g * (UL 0 + UR 0) / (2 * σ))) -
        (1 / 2 : ℝ) • (evalMatrixPoly P (roeMatrix1D g σ UL UR) *ᵥ
          (UR - UL + (roeMatrix1D g σ UL UR)⁻¹ *ᵥ
            ((ησR - ησL) • pressure1D (g * (UL 0 + UR 0) / (2 * σ))))) := by
  rw [fluctuation1D_def, roeMatrix1D_inv_pressure_eq_preimage g σ UL UR ησL ησR hdet]

theorem fluctuation2D_def (g : ℝ) (P : Polynomial ℝ) (n : ℝ × ℝ) (σ : ℝ)
    (wL : Fin 3 → ℝ) (ησL : ℝ) (wR : Fin 3 → ℝ) (ησR : ℝ) :
    fluctuation2D g P n σ wL ησL wR ησR =
      (rotMatrix (unitNormalNu n.1 n.2 σ))⁻¹ *ᵥ
        fluctuation1D g P σ (rotMatrix (unitNormalNu n.1 n.2 σ) *ᵥ wL) ησL
          (rotMatrix (unitNormalNu n.1 n.2 σ) *ᵥ wR) ησR := rfl

/-- Orthogonal transpose form of `fluctuation2D` when $\sigma \neq 0$ and $\vec{n} \neq 0$. -/
theorem fluctuation2D_eq_transpose (g : ℝ) (P : Polynomial ℝ) (n : ℝ × ℝ) (σ : ℝ)
    (hσ : σ ≠ 0) (hn : n.1 ≠ 0 ∨ n.2 ≠ 0)
    (wL : Fin 3 → ℝ) (ησL : ℝ) (wR : Fin 3 → ℝ) (ησR : ℝ) :
    fluctuation2D g P n σ wL ησL wR ησR =
      (rotMatrix (unitNormalNu n.1 n.2 σ))ᵀ *ᵥ
        fluctuation1D g P σ (rotMatrix (unitNormalNu n.1 n.2 σ) *ᵥ wL) ησL
          (rotMatrix (unitNormalNu n.1 n.2 σ) *ᵥ wR) ησR := by
  rw [fluctuation2D_def, rotMatrix_inv_eq_transpose (unitNormalNu_norm_sq hσ hn)]

theorem numericalFlux2D_def (g : ℝ) (P : Polynomial ℝ) (n : ℝ × ℝ) (σ : ℝ)
    (wL : Fin 3 → ℝ) (ησL : ℝ) (wR : Fin 3 → ℝ) (ησR : ℝ) :
    numericalFlux2D g P n σ wL ησL wR ησR =
      normalFlux n.1 n.2 (augState4 wL σ) +
        normalDelta n.1 n.2 σ • fluctuation2D g P n σ wL ησL wR ησR := rfl

/-- Rotated 1D reduction of `numericalFlux2D` when $\sigma \neq 0$ and $\vec{n} \neq 0$. -/
theorem rotMatrix_mulVec_numericalFlux2D (g : ℝ) (P : Polynomial ℝ) (n : ℝ × ℝ) (σ : ℝ)
    (hσ : σ ≠ 0) (hn : n.1 ≠ 0 ∨ n.2 ≠ 0)
    (wL : Fin 3 → ℝ) (ησL : ℝ) (wR : Fin 3 → ℝ) (ησR : ℝ) :
    rotMatrix (unitNormalNu n.1 n.2 σ) *ᵥ
        numericalFlux2D g P n σ wL ησL wR ησR =
      normalDelta n.1 n.2 σ •
        (flux1D (rotMatrix (unitNormalNu n.1 n.2 σ) *ᵥ wL) +
          fluctuation1D g P σ (rotMatrix (unitNormalNu n.1 n.2 σ) *ᵥ wL) ησL
            (rotMatrix (unitNormalNu n.1 n.2 σ) *ᵥ wR) ησR) := by
  set ν := unitNormalNu n.1 n.2 σ
  have hν : ν 0 ^ 2 + ν 1 ^ 2 = 1 := unitNormalNu_norm_sq hσ hn
  rw [numericalFlux2D_def, Matrix.mulVec_add, Matrix.mulVec_smul, fluctuation2D_def,
    Matrix.mulVec_mulVec, rotMatrix_inv_eq_transpose hν, rotMatrix_mul_transpose hν,
    Matrix.one_mulVec]
  have hflux := rotMatrix_mulVec_normalFlux n.1 n.2 (augState4 wL σ) (by simp [hσ]) hn
  simp only [augState4_three, augState4_proj_augState4] at hflux
  rw [hflux, smul_add]

/-- Consistency of `fluctuation1D` on equal states. -/
@[simp] theorem fluctuation1D_self (g : ℝ) (P : Polynomial ℝ) (σ : ℝ)
    (U : Fin 3 → ℝ) (ησ : ℝ) :
    fluctuation1D g P σ U ησ U ησ = 0 := by simp [fluctuation1D]

/-- Consistency of `fluctuation2D` on equal states. -/
@[simp] theorem fluctuation2D_self (g : ℝ) (P : Polynomial ℝ) (n : ℝ × ℝ) (σ : ℝ)
    (w : Fin 3 → ℝ) (ησ : ℝ) :
    fluctuation2D g P n σ w ησ w ησ = 0 := by simp [fluctuation2D]

/-- Consistency of `numericalFlux2D` on equal states. -/
@[simp] theorem numericalFlux2D_consistent (g : ℝ) (P : Polynomial ℝ) (n : ℝ × ℝ) (σ : ℝ)
    (w : Fin 3 → ℝ) (ησ : ℝ) :
    numericalFlux2D g P n σ w ησ w ησ = normalFlux n.1 n.2 (augState4 w σ) := by
  simp [numericalFlux2D]

private theorem div_sqrt_eq_sqrt_mul_div (x a : ℝ) (ha : 0 < a) :
    x / Real.sqrt a = Real.sqrt a * (x / a) := by
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  rw [div_eq_iff hsa.ne', mul_assoc, mul_comm (x / a), ← mul_assoc, Real.mul_self_sqrt ha.le,
    mul_div_cancel₀ _ ha.ne']

private theorem abs_roeU_le (a b x y hMin M : ℝ) (hh : 0 < hMin)
    (ha : hMin ≤ a) (hb : hMin ≤ b) (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |(x / Real.sqrt a + y / Real.sqrt b) / (Real.sqrt a + Real.sqrt b)| ≤ M / hMin := by
  have hap : 0 < a := lt_of_lt_of_le hh ha
  have hbp : 0 < b := lt_of_lt_of_le hh hb
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr hap
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hbp
  have hden : 0 < Real.sqrt a + Real.sqrt b := by positivity
  have hxa : |x / a| ≤ M / hMin := by
    rw [abs_div, abs_of_pos hap]; exact div_le_div₀ (le_trans (abs_nonneg x) hx) hx hh ha
  have hyb : |y / b| ≤ M / hMin := by
    rw [abs_div, abs_of_pos hbp]; exact div_le_div₀ (le_trans (abs_nonneg y) hy) hy hh hb
  rw [div_sqrt_eq_sqrt_mul_div x a hap, div_sqrt_eq_sqrt_mul_div y b hbp,
    abs_div, abs_of_pos hden, div_le_iff₀ hden]
  calc |Real.sqrt a * (x / a) + Real.sqrt b * (y / b)|
      ≤ |Real.sqrt a * (x / a)| + |Real.sqrt b * (y / b)| := abs_add_le _ _
    _ = Real.sqrt a * |x / a| + Real.sqrt b * |y / b| := by
        rw [abs_mul, abs_mul, abs_of_pos hsa, abs_of_pos hsb]
    _ ≤ Real.sqrt a * (M / hMin) + Real.sqrt b * (M / hMin) := by gcongr
    _ = (M / hMin) * (Real.sqrt a + Real.sqrt b) := by ring

private theorem matrix_pow_entry_bound (A : Matrix (Fin 3) (Fin 3) ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hA : ∀ i j, |A i j| ≤ B) (k : ℕ) (i j : Fin 3) : |(A ^ k) i j| ≤ (3 * B) ^ k := by
  induction k generalizing i j with
  | zero => by_cases hij : i = j <;> simp [hij]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    calc |∑ m : Fin 3, (A ^ k) i m * A m j|
        ≤ ∑ m : Fin 3, |(A ^ k) i m * A m j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m : Fin 3, (3 * B) ^ k * B := Finset.sum_le_sum fun m _ => by
          rw [abs_mul]; exact mul_le_mul (ih i m) (hA m j) (abs_nonneg _) (by positivity)
      _ = (3 * B) ^ (k + 1) := by simp; ring

private theorem roePressurePreimage_bound (a u2 c δ₀ : ℝ)
    (hδ₀ : 0 < δ₀) (ha : δ₀ ≤ |a|) (i : Fin 3) :
    |(![c / a, 0, u2 * c / a] : Fin 3 → ℝ) i| ≤ (|c| / δ₀) * (1 + |u2|) := by
  have hca : |c / a| ≤ |c| / δ₀ := by rw [abs_div]; exact div_le_div₀ (abs_nonneg c) le_rfl hδ₀ ha
  fin_cases i
  · dsimp
    calc |c / a| ≤ |c| / δ₀ := hca
      _ ≤ (|c| / δ₀) * (1 + |u2|) :=
          le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg u2])
  · dsimp; simp only [abs_zero]; positivity
  · dsimp
    rw [show u2 * c / a = (c / a) * u2 by ring, abs_mul]
    calc |c / a| * |u2| ≤ (|c| / δ₀) * |u2| := mul_le_mul_of_nonneg_right hca (abs_nonneg u2)
      _ ≤ (|c| / δ₀) * (1 + |u2|) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private theorem div_sub_div_bound (u v a b K hMin : ℝ) (hh : 0 < hMin)
    (ha : hMin ≤ a) (hb : hMin ≤ b) (hv : |v| ≤ K) :
    |u / a - v / b| ≤ (1 / hMin) * |u - v| + (K / hMin ^ 2) * |a - b| := by
  have hap : 0 < a := lt_of_lt_of_le hh ha
  have hbp : 0 < b := lt_of_lt_of_le hh hb
  have hK : 0 ≤ K := le_trans (abs_nonneg v) hv
  rw [show u / a - v / b = (u - v) / a + v * (b - a) / (a * b) by field_simp; ring]
  have h1 : |(u - v) / a| ≤ (1 / hMin) * |u - v| := by
    rw [abs_div, abs_of_pos hap]
    exact (div_le_div₀ (abs_nonneg _) le_rfl hh ha).trans (by ring_nf; rfl)
  have h2 : |v * (b - a) / (a * b)| ≤ (K / hMin ^ 2) * |a - b| := by
    rw [abs_div, abs_of_pos (mul_pos hap hbp), abs_mul, abs_sub_comm b a]
    calc |v| * |a - b| / (a * b) ≤ K * |a - b| / (hMin * hMin) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hv (abs_nonneg _))
            (by positivity) (mul_le_mul ha hb hh.le (by positivity))
      _ = (K / hMin ^ 2) * |a - b| := by ring
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

private theorem flux1D_sub_norm_le (UL UR : Fin 3 → ℝ) (hMin M : ℝ)
    (hh : 0 < hMin) (hL0 : hMin ≤ UL 0) (hR0 : hMin ≤ UR 0)
    (hLM : ‖UL‖ ≤ M) (hRM : ‖UR‖ ≤ M) :
    ‖flux1D UR - flux1D UL‖ ≤ (1 + 2 * M / hMin + M ^ 2 / hMin ^ 2) * ‖UR - UL‖ := by
  have hM : 0 ≤ M := le_trans (norm_nonneg UL) hLM
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
  have hL1 : |UL 1| ≤ M := (norm_le_pi_norm UL 1).trans hLM
  have hR1 : |UR 1| ≤ M := (norm_le_pi_norm UR 1).trans hRM
  have hR2 : |UR 2| ≤ M := (norm_le_pi_norm UR 2).trans hRM
  have hL2 : |UL 2| ≤ M := (norm_le_pi_norm UL 2).trans hLM
  have hd0 : |UR 0 - UL 0| ≤ ‖UR - UL‖ := norm_le_pi_norm (UR - UL) 0
  have hd1 : |UR 1 - UL 1| ≤ ‖UR - UL‖ := norm_le_pi_norm (UR - UL) 1
  have hd2 : |UR 2 - UL 2| ≤ ‖UR - UL‖ := norm_le_pi_norm (UR - UL) 2
  have hnonneg : 0 ≤ (2 * M / hMin + M ^ 2 / hMin ^ 2) * ‖UR - UL‖ := by positivity
  have hcomb (u : ℝ) (hu : u ≤ 2 * M * ‖UR - UL‖) :
      (1 / hMin) * u + (M ^ 2 / hMin ^ 2) * |UR 0 - UL 0| ≤
        (1 + 2 * M / hMin + M ^ 2 / hMin ^ 2) * ‖UR - UL‖ := by
    calc (1 / hMin) * u + (M ^ 2 / hMin ^ 2) * |UR 0 - UL 0|
        ≤ (1 / hMin) * (2 * M * ‖UR - UL‖) + (M ^ 2 / hMin ^ 2) * ‖UR - UL‖ := by gcongr
      _ = (2 * M / hMin + M ^ 2 / hMin ^ 2) * ‖UR - UL‖ := by ring
      _ ≤ (1 + 2 * M / hMin + M ^ 2 / hMin ^ 2) * ‖UR - UL‖ := by linarith [norm_nonneg (UR - UL)]
  intro i; fin_cases i <;> dsimp
  · rw [add_mul, add_mul, one_mul]; linarith
  · have hb := div_sub_div_bound (UR 1 ^ 2) (UL 1 ^ 2) (UR 0) (UL 0) (M ^ 2) hMin hh hR0 hL0
      (by rw [abs_sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hL1 2)
    have hnum : |UR 1 ^ 2 - UL 1 ^ 2| ≤ 2 * M * ‖UR - UL‖ := by
      rw [show UR 1 ^ 2 - UL 1 ^ 2 = (UR 1 + UL 1) * (UR 1 - UL 1) by ring, abs_mul]
      calc |UR 1 + UL 1| * |UR 1 - UL 1| ≤ (2 * M) * ‖UR - UL‖ :=
            mul_le_mul ((abs_add_le _ _).trans (by linarith)) hd1 (abs_nonneg _) (by positivity)
        _ = 2 * M * ‖UR - UL‖ := by ring
    exact hb.trans (hcomb _ hnum)
  · have hb := div_sub_div_bound (UR 1 * UR 2) (UL 1 * UL 2) (UR 0) (UL 0) (M ^ 2) hMin hh hR0 hL0
      (by rw [abs_mul]; nlinarith [abs_nonneg (UL 1), abs_nonneg (UL 2)])
    have hnum : |UR 1 * UR 2 - UL 1 * UL 2| ≤ 2 * M * ‖UR - UL‖ := by
      rw [show UR 1 * UR 2 - UL 1 * UL 2 = (UR 1 - UL 1) * UR 2 + UL 1 * (UR 2 - UL 2) by ring]
      calc |(UR 1 - UL 1) * UR 2 + UL 1 * (UR 2 - UL 2)|
          ≤ |UR 1 - UL 1| * |UR 2| + |UL 1| * |UR 2 - UL 2| :=
            (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ ‖UR - UL‖ * M + M * ‖UR - UL‖ := by gcongr
        _ = 2 * M * ‖UR - UL‖ := by ring
    exact hb.trans (hcomb _ hnum)

/-- Lipschitz perturbation bound for the 1D PVM fluctuation `fluctuation1D` on bounded
non-sonic states with positive water depths. -/
theorem fluctuation1D_sub_bound (g : ℝ) (P : Polynomial ℝ) (σ hMin M δ₀ : ℝ)
    (hσ : 0 < σ) (hh : 0 < hMin) (hδ₀ : 0 < δ₀) :
    ∃ L ≥ 0, ∀ (UL UR : Fin 3 → ℝ) (ησL ησR : ℝ),
      hMin ≤ UL 0 → hMin ≤ UR 0 → ‖UL‖ ≤ M → ‖UR‖ ≤ M →
      δ₀ ≤ |g * (UL 0 + UR 0) / (2 * σ) - roeU1 UL UR ^ 2| →
      ‖fluctuation1D g P σ UL ησL UR ησR‖ ≤ L * (‖UR - UL‖ + |ησR - ησL|) := by
  by_cases hM : M < 0
  · refine ⟨0, le_rfl, fun UL _ _ _ _ _ hUL _ _ => ?_⟩; exfalso; linarith [norm_nonneg UL]
  push Not at hM
  let BJ : ℝ := 1 + |g| * M / σ + (M / hMin) ^ 2 + 2 * (M / hMin)
  let BQ : ℝ := ∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j| * (3 * BJ) ^ j
  let CF : ℝ := 1 + 2 * M / hMin + M ^ 2 / hMin ^ 2
  let L : ℝ := (1 / 2) * CF + (3 / 2) * BQ +
    (1 / 2) * (|g| * M / σ) * (1 + 3 * BQ * (1 / δ₀) * (1 + M / hMin))
  refine ⟨L, by positivity, fun UL UR ησL ησR hUL0 hUR0 hULM hURM hSub => ?_⟩
  have hBJ : 0 ≤ BJ := by positivity
  have hBQ : 0 ≤ BQ := Finset.sum_nonneg fun _ _ => by positivity
  have hgMσ : 0 ≤ |g| * M / σ := by positivity
  have hMh : 0 ≤ M / hMin := by positivity
  have hMh2 : 0 ≤ (M / hMin) ^ 2 := by positivity
  have hu1 : |roeU1 UL UR| ≤ M / hMin :=
    abs_roeU_le (UL 0) (UR 0) (UL 1) (UR 1) hMin M hh hUL0 hUR0
      ((norm_le_pi_norm UL 1).trans hULM) ((norm_le_pi_norm UR 1).trans hURM)
  have hu2 : |roeU2 UL UR| ≤ M / hMin :=
    abs_roeU_le (UL 0) (UR 0) (UL 2) (UR 2) hMin M hh hUL0 hUR0
      ((norm_le_pi_norm UL 2).trans hULM) ((norm_le_pi_norm UR 2).trans hURM)
  have hhHalf : |g * (UL 0 + UR 0) / (2 * σ)| ≤ |g| * M / σ := by
    have h2σ : 0 < 2 * σ := by positivity
    rw [show g * (UL 0 + UR 0) / (2 * σ) = g * ((UL 0 + UR 0) / (2 * σ)) by ring,
      abs_mul, abs_div, abs_of_pos h2σ]
    have havg : |UL 0 + UR 0| / (2 * σ) ≤ M / σ :=
      (div_le_div₀ (by positivity) ((abs_add_le _ _).trans
        (add_le_add ((norm_le_pi_norm UL 0).trans hULM)
          ((norm_le_pi_norm UR 0).trans hURM))) h2σ le_rfl).trans (by ring_nf; rfl)
    calc |g| * (|UL 0 + UR 0| / (2 * σ)) ≤ |g| * (M / σ) :=
          mul_le_mul_of_nonneg_left havg (abs_nonneg g)
      _ = |g| * M / σ := by ring
  set JF := roeMatrix1D g σ UL UR
  have hJF : ∀ i j : Fin 3, |JF i j| ≤ BJ := by
    have hu1sq : roeU1 UL UR ^ 2 ≤ (M / hMin) ^ 2 := by
      rw [← sq_abs (roeU1 UL UR)]; exact pow_le_pow_left₀ (abs_nonneg _) hu1 2
    have h10 : |g * (UL 0 + UR 0) / (2 * σ) - roeU1 UL UR ^ 2| ≤ BJ :=
      (abs_sub _ _).trans (by rw [abs_sq]; dsimp [BJ]; linarith)
    have h11 : |2 * roeU1 UL UR| ≤ BJ := by
      rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]; dsimp [BJ]; linarith
    have h20 : |-(roeU1 UL UR * roeU2 UL UR)| ≤ BJ := by
      rw [abs_neg, abs_mul]
      exact (mul_le_mul hu1 hu2 (abs_nonneg _) (by positivity)).trans (by dsimp [BJ]; nlinarith)
    intro i j; fin_cases i <;> fin_cases j <;> dsimp [JF] <;>
      simp only [roeMatrix1D_def, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, abs_zero, abs_one]
    any_goals assumption
    all_goals (dsimp [BJ]; linarith)
  set Q := evalMatrixPoly P JF
  have hQ : ∀ i j : Fin 3, |Q i j| ≤ BQ := fun i j => by
    rw [show Q = evalMatrixPoly P JF from rfl, evalMatrixPoly_eq_sum]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left
        (matrix_pow_entry_bound JF BJ hBJ hJF k i j) (abs_nonneg _))
  have hF : ‖flux1D UR - flux1D UL‖ ≤ CF * ‖UR - UL‖ :=
    flux1D_sub_norm_le UL UR hMin M hh hUL0 hUR0 hULM hURM
  set Tp := (ησR - ησL) • pressure1D (g * (UL 0 + UR 0) / (2 * σ))
  set Pre := roePressurePreimage g σ UL UR ησL ησR
  have hInv : ∀ i : Fin 3,
      |Pre i| ≤ (|ησR - ησL| * (|g| * M / σ) / δ₀) * (1 + M / hMin) := fun i => by
    have hbnd := roePressurePreimage_bound
      (g * (UL 0 + UR 0) / (2 * σ) - roeU1 UL UR ^ 2) (roeU2 UL UR)
      ((ησR - ησL) * (g * (UL 0 + UR 0) / (2 * σ))) δ₀ hδ₀ hSub i
    have hc : |(ησR - ησL) * (g * (UL 0 + UR 0) / (2 * σ))| ≤ |ησR - ησL| * (|g| * M / σ) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hhHalf (abs_nonneg _)
    exact hbnd.trans (by gcongr)
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) (by positivity))]
  intro i; rw [fluctuation1D_def]
  change |(1 / 2 : ℝ) * ((flux1D UR - flux1D UL) i + Tp i) -
    (1 / 2 : ℝ) * (Q *ᵥ (UR - UL + Pre)) i| ≤ L * (‖UR - UL‖ + |ησR - ησL|)
  have hTp_i : |Tp i| ≤ (|g| * M / σ) * |ησR - ησL| := by
    fin_cases i <;> dsimp [Tp]
    · rw [mul_zero, abs_zero]; positivity
    · rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hhHalf (abs_nonneg _)
    · rw [mul_zero, abs_zero]; positivity
  have hArg : ∀ j : Fin 3,
      |(UR - UL + Pre) j| ≤ ‖UR - UL‖ + (|ησR - ησL| * (|g| * M / σ) / δ₀) * (1 + M / hMin) :=
    fun j => (abs_add_le _ _).trans (add_le_add (norm_le_pi_norm (UR - UL) j) (hInv j))
  have hQArg : |(Q *ᵥ (UR - UL + Pre)) i| ≤
      3 * BQ * (‖UR - UL‖ + (|ησR - ησL| * (|g| * M / σ) / δ₀) * (1 + M / hMin)) := by
    rw [Matrix.mulVec, dotProduct]
    calc |∑ j : Fin 3, Q i j * (UR - UL + Pre) j|
        ≤ ∑ j : Fin 3, |Q i j| * |(UR - UL + Pre) j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (by simp_rw [abs_mul]; rfl)
      _ ≤ ∑ _j : Fin 3, BQ *
            (‖UR - UL‖ + (|ησR - ησL| * (|g| * M / σ) / δ₀) * (1 + M / hMin)) :=
          Finset.sum_le_sum fun j _ => mul_le_mul (hQ i j) (hArg j) (abs_nonneg _) hBQ
      _ = 3 * BQ * (‖UR - UL‖ + (|ησR - ησL| * (|g| * M / σ) / δ₀) * (1 + M / hMin)) := by
          simp; ring
  have hF_i : |(flux1D UR - flux1D UL) i| ≤ CF * ‖UR - UL‖ :=
    (norm_le_pi_norm (flux1D UR - flux1D UL) i).trans hF
  have hCF : 0 ≤ CF := by positivity
  have h1 : ‖UR - UL‖ ≤ ‖UR - UL‖ + |ησR - ησL| := by linarith [abs_nonneg (ησR - ησL)]
  have h2 : |ησR - ησL| ≤ ‖UR - UL‖ + |ησR - ησL| := by linarith [norm_nonneg (UR - UL)]
  calc |(1 / 2 : ℝ) * ((flux1D UR - flux1D UL) i + Tp i) -
        (1 / 2 : ℝ) * (Q *ᵥ (UR - UL + Pre)) i|
      ≤ (1 / 2 : ℝ) * (|(flux1D UR - flux1D UL) i| + |Tp i|) +
        (1 / 2 : ℝ) * |(Q *ᵥ (UR - UL + Pre)) i| := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
          gcongr; exact abs_add_le _ _
    _ ≤ (1 / 2 : ℝ) * (CF * ‖UR - UL‖ + (|g| * M / σ) * |ησR - ησL|) +
        (1 / 2 : ℝ) * (3 * BQ *
          (‖UR - UL‖ + (|ησR - ησL| * (|g| * M / σ) / δ₀) * (1 + M / hMin))) := by gcongr
    _ ≤ (1 / 2 : ℝ) * (CF * (‖UR - UL‖ + |ησR - ησL|) +
          (|g| * M / σ) * (‖UR - UL‖ + |ησR - ησL|)) +
        (1 / 2 : ℝ) * (3 * BQ * ((‖UR - UL‖ + |ησR - ησL|) +
          ((‖UR - UL‖ + |ησR - ησL|) * (|g| * M / σ) / δ₀) * (1 + M / hMin))) := by gcongr
    _ = L * (‖UR - UL‖ + |ησR - ησL|) := by dsimp [L]; ring

private theorem rotMatrix_norm_le (ν : Fin 2 → ℝ) (hν : ν 0 ^ 2 + ν 1 ^ 2 = 1) (v : Fin 3 → ℝ) :
    ‖rotMatrix ν *ᵥ v‖ ≤ 2 * ‖v‖ := by
  have hν0 : |ν 0| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg (ν 1)]
  have hν1 : |ν 1| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg (ν 0)]
  have hpair (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * v 1 + b * v 2| ≤ 2 * ‖v‖ := by
    calc |a * v 1 + b * v 2| ≤ |a| * |v 1| + |b| * |v 2| :=
          (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ 1 * ‖v‖ + 1 * ‖v‖ := by gcongr <;> [exact norm_le_pi_norm v 1; exact norm_le_pi_norm v 2]
      _ = 2 * ‖v‖ := by ring
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i; fin_cases i <;> dsimp
  · rw [rotMatrix_mulVec_zero]; exact (norm_le_pi_norm v 0).trans (by linarith [norm_nonneg v])
  · rw [rotMatrix_mulVec_one]; exact hpair (ν 0) (ν 1) hν0 hν1
  · rw [rotMatrix_mulVec_two]; exact hpair (-ν 1) (ν 0) (by rwa [abs_neg]) hν0

/-- Lipschitz perturbation bound for the 2D rotated fluctuation `fluctuation2D` on bounded
non-sonic states with positive water depths. -/
theorem fluctuation2D_sub_bound (g : ℝ) (P : Polynomial ℝ) (n : ℝ × ℝ) (σ hMin M δ₀ : ℝ)
    (hσ : 0 < σ) (hh : 0 < hMin) (hδ₀ : 0 < δ₀) (hn : n.1 ≠ 0 ∨ n.2 ≠ 0) :
    ∃ L ≥ 0, ∀ (wL wR : Fin 3 → ℝ) (ησL ησR : ℝ),
      hMin ≤ wL 0 → hMin ≤ wR 0 → ‖wL‖ ≤ M → ‖wR‖ ≤ M →
      δ₀ ≤ |g * (wL 0 + wR 0) / (2 * σ) -
        roeU1 (rotMatrix (unitNormalNu n.1 n.2 σ) *ᵥ wL)
          (rotMatrix (unitNormalNu n.1 n.2 σ) *ᵥ wR) ^ 2| →
      ‖fluctuation2D g P n σ wL ησL wR ησR‖ ≤ L * (‖wR - wL‖ + |ησR - ησL|) := by
  obtain ⟨L1, hL1, hbnd⟩ := fluctuation1D_sub_bound g P σ hMin (2 * M) δ₀ hσ hh hδ₀
  refine ⟨2 * (2 * L1), by positivity, fun wL wR ησL ησR hwL0 hwR0 hwLM hwRM hSub => ?_⟩
  set ν := unitNormalNu n.1 n.2 σ
  have hνsq : ν 0 ^ 2 + ν 1 ^ 2 = 1 := unitNormalNu_norm_sq hσ.ne' hn
  have hνTsq : (![ν 0, -ν 1] : Fin 2 → ℝ) 0 ^ 2 + (![ν 0, -ν 1] : Fin 2 → ℝ) 1 ^ 2 = 1 := by
    simpa using hνsq
  have hL0' : hMin ≤ (rotMatrix ν *ᵥ wL) 0 := by rw [rotMatrix_mulVec_zero]; exact hwL0
  have hR0' : hMin ≤ (rotMatrix ν *ᵥ wR) 0 := by rw [rotMatrix_mulVec_zero]; exact hwR0
  have hSub' : δ₀ ≤ |g * ((rotMatrix ν *ᵥ wL) 0 + (rotMatrix ν *ᵥ wR) 0) / (2 * σ) -
      roeU1 (rotMatrix ν *ᵥ wL) (rotMatrix ν *ᵥ wR) ^ 2| := by
    rw [rotMatrix_mulVec_zero, rotMatrix_mulVec_zero]; exact hSub
  have h1 := hbnd (rotMatrix ν *ᵥ wL) (rotMatrix ν *ᵥ wR) ησL ησR hL0' hR0'
    ((rotMatrix_norm_le ν hνsq wL).trans (by gcongr))
    ((rotMatrix_norm_le ν hνsq wR).trans (by gcongr)) hSub'
  rw [fluctuation2D_eq_transpose g P n σ hσ.ne' hn, rotMatrix_transpose]
  calc ‖rotMatrix ![ν 0, -ν 1] *ᵥ
        fluctuation1D g P σ (rotMatrix ν *ᵥ wL) ησL (rotMatrix ν *ᵥ wR) ησR‖
      ≤ 2 * ‖fluctuation1D g P σ (rotMatrix ν *ᵥ wL) ησL (rotMatrix ν *ᵥ wR) ησR‖ :=
        rotMatrix_norm_le ![ν 0, -ν 1] hνTsq _
    _ ≤ 2 * (L1 * (‖rotMatrix ν *ᵥ wR - rotMatrix ν *ᵥ wL‖ + |ησR - ησL|)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ 2 * (2 * L1) * (‖wR - wL‖ + |ησR - ησL|) := by
        have hdiff : ‖rotMatrix ν *ᵥ wR - rotMatrix ν *ᵥ wL‖ ≤ 2 * ‖wR - wL‖ := by
          rw [← Matrix.mulVec_sub]; exact rotMatrix_norm_le ν hνsq (wR - wL)
        nlinarith [abs_nonneg (ησR - ησL)]

/-! ### 4. Semidiscrete Path-Conservative Finite Volume Scheme -/

/-- Edge flux-plus-fluctuation integrand on neighbor edge `dir`. -/
@[expose] noncomputable def semidiscreteEdgeIntegrand (g : ℝ) (Pvisc : Polynomial ℝ) (σ : ℝ × ℝ → ℝ)
    (wMinus wPlus : NeighborDir → ℝ × ℝ → Fin 3 → ℝ)
    (ησMinus ησPlus : NeighborDir → ℝ × ℝ → ℝ) (dir : NeighborDir) (γ : ℝ × ℝ) : Fin 3 → ℝ :=
  numericalFlux2D g Pvisc (edgeNormal dir) (σ γ)
    (wMinus dir γ) (ησMinus dir γ) (wPlus dir γ) (ησPlus dir γ)

theorem semidiscreteEdgeIntegrand_def (g : ℝ) (Pvisc : Polynomial ℝ) (σ : ℝ × ℝ → ℝ)
    (wMinus wPlus : NeighborDir → ℝ × ℝ → Fin 3 → ℝ)
    (ησMinus ησPlus : NeighborDir → ℝ × ℝ → ℝ) (dir : NeighborDir) (γ : ℝ × ℝ) :
    semidiscreteEdgeIntegrand g Pvisc σ wMinus wPlus ησMinus ησPlus dir γ =
      numericalFlux2D g Pvisc (edgeNormal dir) (σ γ)
        (wMinus dir γ) (ησMinus dir γ) (wPlus dir γ) (ησPlus dir γ) := rfl

/-- Cell interior non-conservative pressure and geometric source integrand. -/
@[expose] noncomputable def semidiscreteVolumeIntegrand (P : SphericalParams) (σ dσdφ : ℝ × ℝ → ℝ)
    (Pcell : ℝ × ℝ → Fin 3 → ℝ) (pησTilde dpησdθ dpησdφ : ℝ × ℝ → ℝ)
    (x : ℝ × ℝ) : Fin 3 → ℝ :=
  let W := augState4 (Pcell x) (σ x)
  dpησdθ x • dimPressureTheta P.g W + dpησdφ x • dimPressurePhi P.g W +
    dσdφ x • (sourcePhi1 P.R P.Ω W + dimSourcePhi2 P.g (W 0) (pησTilde x) (W 3))

theorem semidiscreteVolumeIntegrand_def (P : SphericalParams) (σ dσdφ : ℝ × ℝ → ℝ)
    (Pcell : ℝ × ℝ → Fin 3 → ℝ) (pησTilde dpησdθ dpησdφ : ℝ × ℝ → ℝ)
    (x : ℝ × ℝ) :
    semidiscreteVolumeIntegrand P σ dσdφ Pcell pησTilde dpησdθ dpησdφ x =
      let W := augState4 (Pcell x) (σ x)
      dpησdθ x • dimPressureTheta P.g W + dpησdφ x • dimPressurePhi P.g W +
        dσdφ x • (sourcePhi1 P.R P.Ω W + dimSourcePhi2 P.g (W 0) (pησTilde x) (W 3)) := rfl

/-- General quadrature-based semidiscrete path-conservative finite volume operator `(3.3)`. -/
@[expose] noncomputable def semidiscreteRHS {k K : ℕ} (P : SphericalParams) (Pvisc : Polynomial ℝ)
    (c : CartesianCell2D) (σ dσdφ : ℝ × ℝ → ℝ)
    (wMinus wPlus : NeighborDir → ℝ × ℝ → Fin 3 → ℝ)
    (ησMinus ησPlus : NeighborDir → ℝ × ℝ → ℝ)
    (Pcell : ℝ × ℝ → Fin 3 → ℝ) (pησTilde dpησdθ dpησdφ : ℝ × ℝ → ℝ)
    (qEdge : Quadrature.UnitRule k) (qCell : CellQuadRule K) : Fin 3 → ℝ :=
  -(1 / (P.R * cellArea c)) •
    (∑ dir : NeighborDir,
        edgeLength c dir •
          unitRuleApplyOn qEdge c dir
            (semidiscreteEdgeIntegrand P.g Pvisc σ wMinus wPlus ησMinus ησPlus dir) +
      cellArea c •
        qCell.applyOn c (semidiscreteVolumeIntegrand P σ dσdφ Pcell pησTilde dpησdθ dpησdφ))

/-- Second-order midpoint specialization ($k = 0, K = 0$) of `(3.3)`. -/
@[expose] noncomputable def semidiscreteRHSOrder2 (P : SphericalParams) (Pvisc : Polynomial ℝ)
    (c : CartesianCell2D) (σ dσdφ : ℝ × ℝ → ℝ)
    (wMinus wPlus : NeighborDir → ℝ × ℝ → Fin 3 → ℝ)
    (ησMinus ησPlus : NeighborDir → ℝ × ℝ → ℝ)
    (Pcell : ℝ × ℝ → Fin 3 → ℝ) (pησTilde dpησdθ dpησdφ : ℝ × ℝ → ℝ) : Fin 3 → ℝ :=
  semidiscreteRHS P Pvisc c σ dσdφ wMinus wPlus ησMinus ησPlus
    Pcell pησTilde dpησdθ dpησdφ midpointRule1D midpointCellRule

/-- Third-order 2-point Gauss specialization ($k = 1, K = 3$) of `(3.3)`. -/
@[expose] noncomputable def semidiscreteRHSOrder3 (P : SphericalParams) (Pvisc : Polynomial ℝ)
    (c : CartesianCell2D) (σ dσdφ : ℝ × ℝ → ℝ)
    (wMinus wPlus : NeighborDir → ℝ × ℝ → Fin 3 → ℝ)
    (ησMinus ησPlus : NeighborDir → ℝ × ℝ → ℝ)
    (Pcell : ℝ × ℝ → Fin 3 → ℝ) (pησTilde dpησdθ dpησdφ : ℝ × ℝ → ℝ) : Fin 3 → ℝ :=
  semidiscreteRHS P Pvisc c σ dσdφ wMinus wPlus ησMinus ησPlus
    Pcell pησTilde dpησdθ dpησdφ gauss2Rule1D gauss2x2CellRule

/-- Exact integral semidiscrete path-conservative finite volume operator `(3.1)`. -/
@[expose] noncomputable def semidiscreteRHSIntegral (P : SphericalParams) (Pvisc : Polynomial ℝ)
    (c : CartesianCell2D) (σ dσdφ : ℝ × ℝ → ℝ)
    (wMinus wPlus : NeighborDir → ℝ × ℝ → Fin 3 → ℝ)
    (ησMinus ησPlus : NeighborDir → ℝ × ℝ → ℝ)
    (Pcell : ℝ × ℝ → Fin 3 → ℝ) (pησTilde dpησdθ dpησdφ : ℝ × ℝ → ℝ) : Fin 3 → ℝ :=
  -(1 / (P.R * cellArea c)) •
    (∑ dir : NeighborDir,
        edgeLength c dir •
          (∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
            semidiscreteEdgeIntegrand P.g Pvisc σ wMinus wPlus ησMinus ησPlus dir
              (edgePoint c dir s)) +
      ∫ θ in θLeft c..θRight c, ∫ φ in φBottom c..φTop c,
        semidiscreteVolumeIntegrand P σ dσdφ Pcell pησTilde dpησdθ dpησdφ (θ, φ))

theorem semidiscreteRHS_def {k K : ℕ} (P : SphericalParams) (Pvisc : Polynomial ℝ)
    (c : CartesianCell2D) (σ dσdφ : ℝ × ℝ → ℝ) (wMinus wPlus : NeighborDir → ℝ × ℝ → Fin 3 → ℝ)
    (ησMinus ησPlus : NeighborDir → ℝ × ℝ → ℝ) (Pcell : ℝ × ℝ → Fin 3 → ℝ)
    (pησTilde dpησdθ dpησdφ : ℝ × ℝ → ℝ) (qEdge : Quadrature.UnitRule k)
    (qCell : CellQuadRule K) :
    semidiscreteRHS P Pvisc c σ dσdφ wMinus wPlus ησMinus ησPlus
        Pcell pησTilde dpησdθ dpησdφ qEdge qCell =
      -(1 / (P.R * cellArea c)) •
        (∑ dir : NeighborDir, edgeLength c dir • unitRuleApplyOn qEdge c dir
            (semidiscreteEdgeIntegrand P.g Pvisc σ wMinus wPlus ησMinus ησPlus dir) +
          cellArea c • qCell.applyOn c
            (semidiscreteVolumeIntegrand P σ dσdφ Pcell pησTilde dpησdθ dpησdφ)) := rfl

theorem semidiscreteRHSIntegral_def (P : SphericalParams) (Pvisc : Polynomial ℝ)
    (c : CartesianCell2D) (σ dσdφ : ℝ × ℝ → ℝ) (wMinus wPlus : NeighborDir → ℝ × ℝ → Fin 3 → ℝ)
    (ησMinus ησPlus : NeighborDir → ℝ × ℝ → ℝ) (Pcell : ℝ × ℝ → Fin 3 → ℝ)
    (pησTilde dpησdθ dpησdφ : ℝ × ℝ → ℝ) :
    semidiscreteRHSIntegral P Pvisc c σ dσdφ wMinus wPlus ησMinus ησPlus
        Pcell pησTilde dpησdθ dpησdφ =
      -(1 / (P.R * cellArea c)) •
        (∑ dir : NeighborDir, edgeLength c dir • (∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
            semidiscreteEdgeIntegrand P.g Pvisc σ wMinus wPlus ησMinus ησPlus dir
              (edgePoint c dir s)) +
          ∫ θ in θLeft c..θRight c, ∫ φ in φBottom c..φTop c,
            semidiscreteVolumeIntegrand P σ dσdφ Pcell pησTilde dpησdθ dpησdφ (θ, φ)) := rfl

theorem semidiscreteRHSOrder2_def (P : SphericalParams) (Pvisc : Polynomial ℝ)
    (c : CartesianCell2D) (σ dσdφ : ℝ × ℝ → ℝ) (wMinus wPlus : NeighborDir → ℝ × ℝ → Fin 3 → ℝ)
    (ησMinus ησPlus : NeighborDir → ℝ × ℝ → ℝ) (Pcell : ℝ × ℝ → Fin 3 → ℝ)
    (pησTilde dpησdθ dpησdφ : ℝ × ℝ → ℝ) :
    semidiscreteRHSOrder2 P Pvisc c σ dσdφ wMinus wPlus ησMinus ησPlus
        Pcell pησTilde dpησdθ dpησdφ =
      semidiscreteRHS P Pvisc c σ dσdφ wMinus wPlus ησMinus ησPlus
        Pcell pησTilde dpησdθ dpησdφ midpointRule1D midpointCellRule := rfl

theorem semidiscreteRHSOrder3_def (P : SphericalParams) (Pvisc : Polynomial ℝ)
    (c : CartesianCell2D) (σ dσdφ : ℝ × ℝ → ℝ) (wMinus wPlus : NeighborDir → ℝ × ℝ → Fin 3 → ℝ)
    (ησMinus ησPlus : NeighborDir → ℝ × ℝ → ℝ) (Pcell : ℝ × ℝ → Fin 3 → ℝ)
    (pησTilde dpησdθ dpησdφ : ℝ × ℝ → ℝ) :
    semidiscreteRHSOrder3 P Pvisc c σ dσdφ wMinus wPlus ησMinus ησPlus
        Pcell pησTilde dpησdθ dpησdφ =
      semidiscreteRHS P Pvisc c σ dσdφ wMinus wPlus ησMinus ησPlus
        Pcell pησTilde dpησdθ dpησdφ gauss2Rule1D gauss2x2CellRule := rfl

private theorem intervalIntegral_fin3_apply (a b : ℝ) (f : ℝ → Fin 3 → ℝ)
    (hf : ∀ m : Fin 3, Continuous (fun x => f x m)) (m : Fin 3) :
    (∫ x in a..b, f x) m = ∫ x in a..b, f x m :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) m).intervalIntegral_comp_comm
    ((continuous_pi_iff.mpr hf).intervalIntegrable a b)).symm

private theorem intervalIntegral_cell_pi_apply (c : CartesianCell2D) (f : ℝ × ℝ → Fin 3 → ℝ)
    (hf1 : ∀ θ : ℝ, ∀ m : Fin 3, Continuous (fun φ => f (θ, φ) m))
    (hf2 : ∀ m : Fin 3, Continuous (fun θ => ∫ φ in φBottom c..φTop c, f (θ, φ) m))
    (m : Fin 3) :
    (∫ θ in θLeft c..θRight c, ∫ φ in φBottom c..φTop c, f (θ, φ)) m =
      ∫ θ in θLeft c..θRight c, ∫ φ in φBottom c..φTop c, f (θ, φ) m := by
  have hout : ∀ k : Fin 3, Continuous (fun θ => (∫ φ in φBottom c..φTop c, f (θ, φ)) k) :=
    fun k => by simp_rw [intervalIntegral_fin3_apply _ _ _ (hf1 _) k]; exact hf2 k
  rw [intervalIntegral_fin3_apply _ _ _ hout m]
  simp_rw [intervalIntegral_fin3_apply _ _ _ (hf1 _) m]

private theorem semidiscreteRHS_eq_integral_of {k K d : ℕ} (P : SphericalParams)
    (Pvisc : Polynomial ℝ) (c : CartesianCell2D) (σ dσdφ : ℝ × ℝ → ℝ)
    (wMinus wPlus : NeighborDir → ℝ × ℝ → Fin 3 → ℝ)
    (ησMinus ησPlus : NeighborDir → ℝ × ℝ → ℝ)
    (Pcell : ℝ × ℝ → Fin 3 → ℝ) (pησTilde dpησdθ dpησdφ : ℝ × ℝ → ℝ)
    (qEdge : Quadrature.UnitRule k) (qCell : CellQuadRule K)
    (hq : ∀ Q : Polynomial ℝ, Q.natDegree ≤ d →
      ∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Q.eval s =
        qEdge.evalInterval (-1 / 2 : ℝ) 1 (fun s => Q.eval s))
    (hEdge : ∀ (dir : NeighborDir) (m : Fin 3), ∃ Q : Polynomial ℝ, Q.natDegree ≤ d ∧
      ∀ s : ℝ, semidiscreteEdgeIntegrand P.g Pvisc σ wMinus wPlus ησMinus ησPlus dir
        (edgePoint c dir s) m = Q.eval s)
    (hVolEq : ∀ m : Fin 3,
      cellArea c * qCell.applyOn c
          (semidiscreteVolumeIntegrand P σ dσdφ Pcell pησTilde dpησdθ dpησdφ) m =
        (∫ θ in θLeft c..θRight c, ∫ φ in φBottom c..φTop c,
          semidiscreteVolumeIntegrand P σ dσdφ Pcell pησTilde dpησdθ dpησdφ (θ, φ)) m) :
    semidiscreteRHS P Pvisc c σ dσdφ wMinus wPlus ησMinus ησPlus
        Pcell pησTilde dpησdθ dpησdφ qEdge qCell =
      semidiscreteRHSIntegral P Pvisc c σ dσdφ wMinus wPlus ησMinus ησPlus
        Pcell pησTilde dpησdθ dpησdφ := by
  unfold semidiscreteRHS semidiscreteRHSIntegral
  congr 1; ext m
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hedge : ∀ dir : NeighborDir,
      unitRuleApplyOn qEdge c dir
          (semidiscreteEdgeIntegrand P.g Pvisc σ wMinus wPlus ησMinus ησPlus dir) m =
        (∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          semidiscreteEdgeIntegrand P.g Pvisc σ wMinus wPlus ησMinus ησPlus dir
            (edgePoint c dir s)) m := fun dir => by
    rw [intervalIntegral_fin3_apply _ _ _ (fun j => by
      obtain ⟨Qj, _, hQj⟩ := hEdge dir j; simp_rw [hQj]; fun_prop) m]
    obtain ⟨Qm, hQm_deg, hQm⟩ := hEdge dir m
    simp only [unitRuleApplyOn, Quadrature.UnitRule.evalInterval_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, one_mul]
    simp_rw [hQm]
    have he := hq Qm hQm_deg
    simp only [Quadrature.UnitRule.evalInterval_apply, one_mul, smul_eq_mul] at he; exact he.symm
  simp_rw [hedge]; rw [hVolEq m]

/-- Agreement of `semidiscreteRHSOrder2` with `semidiscreteRHSIntegral` when edge flux integrands
are affine along each edge and the volume source integrand is affine on $V_i$. -/
theorem semidiscreteRHSOrder2_eq_integral_of_affine (P : SphericalParams) (Pvisc : Polynomial ℝ)
    (c : CartesianCell2D) (σ dσdφ : ℝ × ℝ → ℝ)
    (wMinus wPlus : NeighborDir → ℝ × ℝ → Fin 3 → ℝ)
    (ησMinus ησPlus : NeighborDir → ℝ × ℝ → ℝ)
    (Pcell : ℝ × ℝ → Fin 3 → ℝ) (pησTilde dpησdθ dpησdφ : ℝ × ℝ → ℝ)
    (hEdge : ∀ (dir : NeighborDir) (m : Fin 3), ∃ Q : Polynomial ℝ, Q.natDegree ≤ 1 ∧
      ∀ s : ℝ, semidiscreteEdgeIntegrand P.g Pvisc σ wMinus wPlus ησMinus ησPlus dir
        (edgePoint c dir s) m = Q.eval s)
    (hVol : ∀ m : Fin 3, ∃ b₀ b₁ b₂ : ℝ, ∀ θ φ : ℝ,
      semidiscreteVolumeIntegrand P σ dσdφ Pcell pησTilde dpησdθ dpησdφ (θ, φ) m =
        b₀ + b₁ * θ + b₂ * φ) :
    semidiscreteRHSOrder2 P Pvisc c σ dσdφ wMinus wPlus ησMinus ησPlus
        Pcell pησTilde dpησdθ dpησdφ =
      semidiscreteRHSIntegral P Pvisc c σ dσdφ wMinus wPlus ησMinus ησPlus
        Pcell pησTilde dpησdθ dpησdφ := by
  refine semidiscreteRHS_eq_integral_of P Pvisc c σ dσdφ wMinus wPlus ησMinus ησPlus Pcell pησTilde
    dpησdθ dpησdφ midpointRule1D midpointCellRule midpointRule1D_exact_linear hEdge fun m => ?_
  rw [intervalIntegral_cell_pi_apply c _
    (fun θ j => by obtain ⟨_, _, _, hc⟩ := hVol j; simp_rw [hc]; fun_prop)
    (fun k => by obtain ⟨_, _, _, hb⟩ := hVol k; simp_rw [hb]; fun_prop) m]
  obtain ⟨b₀, b₁, b₂, hb⟩ := hVol m
  have hmid := cellMidpoint_exact_affine c b₀ b₁ b₂
  simp only [CellQuadRule.applyOn_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hmid ⊢
  simp_rw [hb]; exact hmid.symm

/-- Agreement of `semidiscreteRHSOrder3` with `semidiscreteRHSIntegral` when edge flux integrands
are cubic along each edge and the volume source integrand is bicubic on $V_i$. -/
theorem semidiscreteRHSOrder3_eq_integral_of_cubic (P : SphericalParams) (Pvisc : Polynomial ℝ)
    (c : CartesianCell2D) (σ dσdφ : ℝ × ℝ → ℝ)
    (wMinus wPlus : NeighborDir → ℝ × ℝ → Fin 3 → ℝ)
    (ησMinus ησPlus : NeighborDir → ℝ × ℝ → ℝ)
    (Pcell : ℝ × ℝ → Fin 3 → ℝ) (pησTilde dpησdθ dpησdφ : ℝ × ℝ → ℝ)
    (hEdge : ∀ (dir : NeighborDir) (m : Fin 3), ∃ Q : Polynomial ℝ, Q.natDegree ≤ 3 ∧
      ∀ s : ℝ, semidiscreteEdgeIntegrand P.g Pvisc σ wMinus wPlus ησMinus ησPlus dir
        (edgePoint c dir s) m = Q.eval s)
    (hVol : ∀ m : Fin 3, ∃ a : Fin 4 → Fin 4 → ℝ, ∀ θ φ : ℝ,
      semidiscreteVolumeIntegrand P σ dσdφ Pcell pησTilde dpησdθ dpησdφ (θ, φ) m =
        ∑ i : Fin 4, ∑ j : Fin 4, a i j * θ ^ (i : ℕ) * φ ^ (j : ℕ)) :
    semidiscreteRHSOrder3 P Pvisc c σ dσdφ wMinus wPlus ησMinus ησPlus
        Pcell pησTilde dpησdθ dpησdφ =
      semidiscreteRHSIntegral P Pvisc c σ dσdφ wMinus wPlus ησMinus ησPlus
        Pcell pησTilde dpησdθ dpησdφ := by
  refine semidiscreteRHS_eq_integral_of P Pvisc c σ dσdφ wMinus wPlus ησMinus ησPlus Pcell pησTilde
    dpησdθ dpησdφ gauss2Rule1D gauss2x2CellRule gauss2Rule1D_exact_cubic hEdge fun m => ?_
  rw [intervalIntegral_cell_pi_apply c _
    (fun θ j => by obtain ⟨_, ha⟩ := hVol j; simp_rw [ha]; fun_prop)
    (fun k => by obtain ⟨_, ha⟩ := hVol k; simp_rw [ha]; fun_prop) m]
  obtain ⟨a, ha⟩ := hVol m
  have hgauss := cellGauss2x2_exact_bicubic c a
  simp only [CellQuadRule.applyOn_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hgauss ⊢
  simp_rw [ha]; exact hgauss.symm

end Papers.arxiv_2510_16002
