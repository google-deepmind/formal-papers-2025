module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andres Galindo-Olarte, Joseph Nakao,
   Mirjeta Pasha, Jing-Mei Qiu, William Taitano, "A Nodal Discontinuous Galerkin Method with
   Rank-Adaptive Velocity Space Representation for the Multiscale BGK Model", arXiv:2508.16564,
   https://arxiv.org/abs/2508.16564. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.NodalAdvection
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto

import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Nodal Discontinuous Galerkin Discretization in Physical Space

Formalizes the 1D spatial nodal discontinuous Galerkin (NDG) discretization on a uniform mesh
with Gauss–Legendre quadrature nodes on the reference element `[-1/2, 1/2]`.

## Main declarations

* `UniformMesh`, `glRefNodes`, `glRefWeights`, `UniformMesh.cellNodes`: uniform 1D mesh on
  `[a, b]` and Gauss–Legendre reference/physical nodes and weights.
* `refLagrangePoly`, `UniformMesh.cellLagrangePoly`, `UniformMesh.dgCellPoly`: Lagrange nodal
  bases and cellwise polynomial reconstruction with nodal interpolation and affine scaling laws.
* `UniformMesh.dgMassEntry`, `UniformMesh.dgStiffEntry`: exact diagonal mass matrix and
  differentiation-weighted stiffness matrix identities, plus partition-of-unity and derivative
  sum laws.
* `upwindSpatialFlux`, `UniformMesh.weakDGSpatialResidual`, `UniformMesh.upwindPosFluxScalar`,
  `UniformMesh.upwindNegFluxScalar`, `UniformMesh.nodalUpwindPosFlux`,
  `UniformMesh.nodalUpwindNegFlux`: weak-form spatial residual, integration-by-parts equivalence,
  upwind nodal flux decomposition, matrix-valued velocity-grid operators, and discrete periodic
  conservation.
* `UniformMesh.collisionQuadratureInner`, `ndg2WitnessMesh`, `ndg2WitnessMesh_meshWidth`:
  Gauss–Legendre quadrature evaluation of the BGK collision inner product, polynomial exactness,
  and 4-element `[0, 2 * π]` NDG2 witness mesh.

## Source correspondence

* `sec_algorithm.tex:11–17`: uniform 1D mesh `UniformMesh` and broken polynomial space
  `UniformMesh.IsBrokenPoly`.
* `sec_algorithm.tex:18–31`, Eq. (10): `upwindSpatialFlux`,
  `UniformMesh.weakDGSpatialResidual`, `UniformMesh.weakDGSpatialResidual_eq_ibp`.
* `sec_algorithm.tex:33–55`, Eq. (12), Eq. (15): `UniformMesh.dgCellPoly`,
  `UniformMesh.dgMassEntry`, `UniformMesh.dgStiffEntry`,
  `UniformMesh.weakDGSpatialResidual_dgCellPoly_eq`.
* `sec_algorithm.tex:57–72`: `refLagrangePoly`, `UniformMesh.cellLagrangePoly`,
  `UniformMesh.dgCellPoly_eval_node`, `UniformMesh.dgMassEntry_eq_ite`,
  `UniformMesh.dgStiffEntry_eq`, `UniformMesh.collisionQuadratureInner_eq`.
* `sec_algorithm.tex:73–100`, Eq. (22), Eq. (23):
  `UniformMesh.nodalUpwindPosFlux`, `UniformMesh.nodalUpwindNegFlux`,
  `UniformMesh.sum_mass_smul_nodalUpwindFlux_periodic`.

## Formalization Notes

* `sec_algorithm.tex:59`: local Lagrange denominator writes node index `p` in `x^i_p - x^i_s`
  instead of `q`; repaired in `UniformMesh.cellLagrangePoly` (counterexample in `Errata.lean`).
* `sec_algorithm.tex:69`: collision inner-product identity holds as the `(k + 1)`-point
  Gauss–Legendre quadrature `UniformMesh.collisionQuadratureInner` rather than the exact
  `L^2(I_i)` integral for general non-polynomial `M_U / ε` (counterexample in `Errata.lean`).

All declarations live in `namespace Papers.arxiv_2508_16564` and use standard Lean axioms.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2508_16564

open NumericalAnalysis.DiscontinuousGalerkin

private lemma poly_continuous (p : ℝ[X]) : Continuous fun x : ℝ ↦ p.eval x :=
  continuous_iff_continuousAt.mpr fun x ↦ (p.hasDerivAt x).continuousAt

private lemma poly_intervalIntegrable (p : ℝ[X]) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ p.eval x) MeasureTheory.volume a b :=
  (poly_continuous p).intervalIntegrable a b

/-! ### 1. Uniform Spatial Mesh & Gauss–Legendre Reference Element `[-1/2, 1/2]` -/

section UniformMeshAndNodes

/-- A uniform 1D spatial mesh partitioning `[a, b]` into `nx ≥ 1` intervals. -/
@[ext]
structure UniformMesh (nx : ℕ) where
  /-- Left domain endpoint. -/
  a : ℝ
  /-- Right domain endpoint. -/
  b : ℝ
  /-- Non-degenerate spatial interval condition `a < b`. -/
  hab : a < b
  /-- Strictly positive element count `0 < nx`. -/
  hnx : 0 < nx

/-- Uniform element width `(b - a) / nx`. -/
noncomputable def UniformMesh.meshWidth {nx : ℕ} (m : UniformMesh nx) : ℝ :=
  (m.b - m.a) / nx

theorem UniformMesh.meshWidth_def {nx : ℕ} :
    (UniformMesh.meshWidth (nx := nx)) = fun (m : UniformMesh nx) ↦ (m.b - m.a) / nx := by rfl

@[simp, grind =]
theorem UniformMesh.meshWidth_apply {nx : ℕ} (m : UniformMesh nx) :
    m.meshWidth = (m.b - m.a) / nx := by rfl

/-- Left endpoint of cell `i`. -/
noncomputable def UniformMesh.cellLeft {nx : ℕ} (m : UniformMesh nx) (i : Fin nx) : ℝ :=
  m.a + (i : ℝ) * m.meshWidth

theorem UniformMesh.cellLeft_def {nx : ℕ} (m : UniformMesh nx) :
    m.cellLeft = fun (i : Fin nx) ↦ m.a + (i : ℝ) * m.meshWidth := by rfl

@[simp, grind =]
theorem UniformMesh.cellLeft_apply {nx : ℕ} (m : UniformMesh nx) (i : Fin nx) :
    m.cellLeft i = m.a + (i : ℝ) * m.meshWidth := by rfl

/-- Right endpoint of cell `i`. -/
noncomputable def UniformMesh.cellRight {nx : ℕ} (m : UniformMesh nx) (i : Fin nx) : ℝ :=
  m.a + ((i : ℝ) + 1) * m.meshWidth

theorem UniformMesh.cellRight_def {nx : ℕ} (m : UniformMesh nx) :
    m.cellRight = fun (i : Fin nx) ↦ m.a + ((i : ℝ) + 1) * m.meshWidth := by rfl

@[simp, grind =]
theorem UniformMesh.cellRight_apply {nx : ℕ} (m : UniformMesh nx) (i : Fin nx) :
    m.cellRight i = m.a + ((i : ℝ) + 1) * m.meshWidth := by rfl

/-- Midpoint of cell `i`. -/
noncomputable def UniformMesh.cellCenter {nx : ℕ} (m : UniformMesh nx) (i : Fin nx) : ℝ :=
  m.a + ((i : ℝ) + 1 / 2) * m.meshWidth

theorem UniformMesh.cellCenter_def {nx : ℕ} (m : UniformMesh nx) :
    m.cellCenter = fun (i : Fin nx) ↦ m.a + ((i : ℝ) + 1 / 2) * m.meshWidth := by rfl

@[simp, grind =]
theorem UniformMesh.cellCenter_apply {nx : ℕ} (m : UniformMesh nx) (i : Fin nx) :
    m.cellCenter i = m.a + ((i : ℝ) + 1 / 2) * m.meshWidth := by rfl

/-- Periodic left-neighbor index `i - 1` in `Fin nx`. -/
def UniformMesh.prevCell {nx : ℕ} (m : UniformMesh nx) (i : Fin nx) : Fin nx :=
  i - ⟨1 % nx, Nat.mod_lt 1 m.hnx⟩

theorem UniformMesh.prevCell_def {nx : ℕ} (m : UniformMesh nx) :
    m.prevCell = fun (i : Fin nx) ↦ i - ⟨1 % nx, Nat.mod_lt 1 m.hnx⟩ := by rfl

@[simp, grind =]
theorem UniformMesh.prevCell_apply {nx : ℕ} (m : UniformMesh nx) (i : Fin nx) :
    m.prevCell i = i - ⟨1 % nx, Nat.mod_lt 1 m.hnx⟩ := by rfl

/-- Periodic right-neighbor index `i + 1` in `Fin nx`. -/
def UniformMesh.nextCell {nx : ℕ} (m : UniformMesh nx) (i : Fin nx) : Fin nx :=
  i + ⟨1 % nx, Nat.mod_lt 1 m.hnx⟩

theorem UniformMesh.nextCell_def {nx : ℕ} (m : UniformMesh nx) :
    m.nextCell = fun (i : Fin nx) ↦ i + ⟨1 % nx, Nat.mod_lt 1 m.hnx⟩ := by rfl

@[simp, grind =]
theorem UniformMesh.nextCell_apply {nx : ℕ} (m : UniformMesh nx) (i : Fin nx) :
    m.nextCell i = i + ⟨1 % nx, Nat.mod_lt 1 m.hnx⟩ := by rfl

/-- Periodic left-neighbor identity `m.prevCell i = i - 1` for `[NeZero nx]`. -/
theorem UniformMesh.prevCell_eq_sub_one {nx : ℕ} [NeZero nx] (m : UniformMesh nx)
    (i : Fin nx) : m.prevCell i = i - 1 := by
  rw [UniformMesh.prevCell_apply]
  rfl

/-- Periodic right-neighbor identity `m.nextCell i = i + 1` for `[NeZero nx]`. -/
theorem UniformMesh.nextCell_eq_add_one {nx : ℕ} [NeZero nx] (m : UniformMesh nx)
    (i : Fin nx) : m.nextCell i = i + 1 := by
  rw [UniformMesh.nextCell_apply]
  rfl

/-- Strict positivity `0 < m.meshWidth` of the uniform cell width. -/
theorem UniformMesh.meshWidth_pos {nx : ℕ} (m : UniformMesh nx) : 0 < m.meshWidth := by
  rw [UniformMesh.meshWidth_apply]
  exact div_pos (sub_pos.mpr m.hab) (Nat.cast_pos.mpr m.hnx)

/-- Non-vanishing `m.meshWidth ≠ 0` of the uniform cell width. -/
theorem UniformMesh.meshWidth_ne_zero {nx : ℕ} (m : UniformMesh nx) : m.meshWidth ≠ 0 :=
  m.meshWidth_pos.ne'

/-- Length `m.cellRight i - m.cellLeft i = m.meshWidth` of cell `i`. -/
theorem UniformMesh.cellRight_sub_cellLeft {nx : ℕ} (m : UniformMesh nx) (i : Fin nx) :
    m.cellRight i - m.cellLeft i = m.meshWidth := by
  simp only [UniformMesh.cellRight_apply, UniformMesh.cellLeft_apply]; ring

/-- Strict ordering `m.cellLeft i < m.cellRight i` of cell endpoints. -/
theorem UniformMesh.cellLeft_lt_cellRight {nx : ℕ} (m : UniformMesh nx) (i : Fin nx) :
    m.cellLeft i < m.cellRight i := by
  rw [← sub_pos, m.cellRight_sub_cellLeft]; exact m.meshWidth_pos

/-- Weak ordering `m.cellLeft i ≤ m.cellRight i` of cell endpoints. -/
theorem UniformMesh.cellLeft_le_cellRight {nx : ℕ} (m : UniformMesh nx) (i : Fin nx) :
    m.cellLeft i ≤ m.cellRight i := (m.cellLeft_lt_cellRight i).le

/-- Midpoint identity `m.cellCenter i = (m.cellLeft i + m.cellRight i) / 2`. -/
theorem UniformMesh.cellCenter_eq_midpoint {nx : ℕ} (m : UniformMesh nx) (i : Fin nx) :
    m.cellCenter i = (m.cellLeft i + m.cellRight i) / 2 := by
  simp only [UniformMesh.cellCenter_apply, UniformMesh.cellLeft_apply,
    UniformMesh.cellRight_apply]; ring

/-- Left cell endpoint expressed via `cellCenter` and `-1 / 2`. -/
theorem UniformMesh.cellLeft_eq_center_sub {nx : ℕ} (m : UniformMesh nx) (i : Fin nx) :
    m.cellLeft i = m.cellCenter i + m.meshWidth * (-1 / 2 : ℝ) := by
  simp only [UniformMesh.cellLeft_apply, UniformMesh.cellCenter_apply]; ring

/-- Right cell endpoint expressed via `cellCenter` and `1 / 2`. -/
theorem UniformMesh.cellRight_eq_center_add {nx : ℕ} (m : UniformMesh nx) (i : Fin nx) :
    m.cellRight i = m.cellCenter i + m.meshWidth * (1 / 2 : ℝ) := by
  simp only [UniformMesh.cellRight_apply, UniformMesh.cellCenter_apply]; ring

/-- Left endpoint of the first cell equals the domain left boundary `m.a`. -/
theorem UniformMesh.cellLeft_zero {nx : ℕ} (m : UniformMesh nx) :
    m.cellLeft ⟨0, m.hnx⟩ = m.a := by simp [UniformMesh.cellLeft_apply]

/-- Right endpoint of the last cell equals the domain right boundary `m.b`. -/
theorem UniformMesh.cellRight_last {nx : ℕ} (m : UniformMesh nx) :
    m.cellRight ⟨nx - 1, Nat.sub_lt m.hnx Nat.one_pos⟩ = m.b := by
  have hnx0 : (nx : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.hnx.ne'
  have hcast : ((nx - 1 : ℕ) : ℝ) + 1 = (nx : ℝ) := by rw [Nat.cast_sub m.hnx]; norm_num
  simp only [UniformMesh.cellRight_apply, UniformMesh.meshWidth_apply, hcast]
  field_simp [hnx0]; ring

/-- Gauss–Legendre quadrature nodes shifted to the reference element `[-1/2, 1/2]`. -/
noncomputable def glRefNodes (k : ℕ) (s : Fin (k + 1)) : ℝ :=
  Quadrature.gaussLegendreUnitNodes k s - 1 / 2

theorem glRefNodes_def (k : ℕ) :
    glRefNodes k = fun s ↦ Quadrature.gaussLegendreUnitNodes k s - 1 / 2 := by rfl

@[simp, grind =]
theorem glRefNodes_apply (k : ℕ) (s : Fin (k + 1)) :
    glRefNodes k s = Quadrature.gaussLegendreUnitNodes k s - 1 / 2 := by rfl

/-- Strict monotonicity of the reference Gauss–Legendre nodes `glRefNodes k`. -/
theorem strictMono_glRefNodes (k : ℕ) : StrictMono (glRefNodes k) := fun _ _ h ↦ by
  simp only [glRefNodes_apply]
  exact sub_lt_sub_right (Quadrature.strictMono_gaussLegendreUnitNodes k h) _

/-- Injectivity of the reference Gauss–Legendre nodes `glRefNodes k`. -/
theorem injective_glRefNodes (k : ℕ) : Function.Injective (glRefNodes k) :=
  (strictMono_glRefNodes k).injective

/-- Every reference Gauss–Legendre node lies in the open interval `(-1/2, 1/2)`. -/
theorem glRefNodes_mem_Ioo (k : ℕ) (s : Fin (k + 1)) :
    glRefNodes k s ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := by
  have h := Quadrature.gaussLegendreUnitNodes_mem_Ioo k s
  simp only [Set.mem_Ioo, glRefNodes_apply] at h ⊢
  constructor <;> linarith

/-- Every reference Gauss–Legendre node lies in the closed interval `[-1/2, 1/2]`. -/
theorem glRefNodes_mem_Icc (k : ℕ) (s : Fin (k + 1)) :
    glRefNodes k s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
  Set.Ioo_subset_Icc_self (glRefNodes_mem_Ioo k s)

/-- Reference Gauss–Legendre quadrature weights on `[-1/2, 1/2]`. -/
noncomputable def glRefWeights (k : ℕ) (s : Fin (k + 1)) : ℝ :=
  (Quadrature.gaussLegendreUnitRule k).weights s

theorem glRefWeights_def (k : ℕ) :
    glRefWeights k = (Quadrature.gaussLegendreUnitRule k).weights := by rfl

@[simp, grind =]
theorem glRefWeights_apply (k : ℕ) (s : Fin (k + 1)) :
    glRefWeights k s = (Quadrature.gaussLegendreUnitRule k).weights s := by rfl

/-- Strict positivity of the reference Gauss–Legendre quadrature weights. -/
theorem glRefWeights_pos (k : ℕ) (s : Fin (k + 1)) : 0 < glRefWeights k s :=
  Quadrature.isPositive_gaussLegendreUnitRule k s

/-- Non-vanishing of the reference Gauss–Legendre quadrature weights. -/
theorem glRefWeights_ne_zero (k : ℕ) (s : Fin (k + 1)) : glRefWeights k s ≠ 0 :=
  (glRefWeights_pos k s).ne'

/-- Unit sum `∑ s, glRefWeights k s = 1` of the reference Gauss–Legendre weights. -/
theorem sum_glRefWeights (k : ℕ) : ∑ s : Fin (k + 1), glRefWeights k s = 1 :=
  (Quadrature.isExactOfDegree_gaussLegendreUnitRule k).sum_weights

/-- Reference Gauss–Legendre quadrature integrates polynomials of degree `≤ 2 * k + 1`
exactly over `[-1/2, 1/2]`. -/
theorem glRefQuadrature_exact (k : ℕ) {p : ℝ[X]} (hp : p.natDegree ≤ 2 * k + 1) :
    ∑ q : Fin (k + 1), glRefWeights k q * p.eval (glRefNodes k q) =
      ∫ ξ in (-1 / 2 : ℝ)..(1 / 2), p.eval ξ := by
  have hex := (Quadrature.isExactOfDegree_gaussLegendreUnitRule k).evalInterval_poly
    (-1 / 2 : ℝ) 1 hp
  rw [Quadrature.UnitRule.evalInterval_apply] at hex
  simp only [smul_eq_mul, Quadrature.gaussLegendreUnitRule_nodes, one_mul] at hex
  have hnodes : ∀ q : Fin (k + 1),
      (-1 / 2 : ℝ) + Quadrature.gaussLegendreUnitNodes k q = glRefNodes k q := fun q ↦ by
    rw [glRefNodes_apply]; ring
  simp_rw [hnodes, ← glRefWeights_apply] at hex
  rw [hex]; norm_num

/-- Physical Gauss–Legendre quadrature nodes on cell `i`. -/
noncomputable def UniformMesh.cellNodes {nx : ℕ} (m : UniformMesh nx) (k : ℕ) (i : Fin nx)
    (s : Fin (k + 1)) : ℝ :=
  affineFromUnit (m.cellLeft i) (m.cellRight i) (Quadrature.gaussLegendreUnitNodes k s)

theorem UniformMesh.cellNodes_def {nx : ℕ} (m : UniformMesh nx) (k : ℕ) (i : Fin nx) :
    m.cellNodes k i =
      fun s ↦ affineFromUnit (m.cellLeft i) (m.cellRight i)
        (Quadrature.gaussLegendreUnitNodes k s) := by rfl

@[simp, grind =]
theorem UniformMesh.cellNodes_apply {nx : ℕ} (m : UniformMesh nx) (k : ℕ) (i : Fin nx)
    (s : Fin (k + 1)) :
    m.cellNodes k i s =
      affineFromUnit (m.cellLeft i) (m.cellRight i)
        (Quadrature.gaussLegendreUnitNodes k s) := by rfl

/-- Physical cell nodes expressed via the cell center and reference nodes:
`x^i_s = x_i + h_x * ξ_s`. -/
theorem UniformMesh.cellNodes_eq_center_add {nx : ℕ} (m : UniformMesh nx) (k : ℕ) (i : Fin nx)
    (s : Fin (k + 1)) :
    m.cellNodes k i s = m.cellCenter i + m.meshWidth * glRefNodes k s := by
  simp only [UniformMesh.cellNodes_apply, affineFromUnit_apply, UniformMesh.cellLeft_apply,
    UniformMesh.cellRight_apply, UniformMesh.cellCenter_apply, glRefNodes_apply]; ring

/-- Strict monotonicity of the physical Gauss–Legendre nodes on cell `i`. -/
theorem UniformMesh.strictMono_cellNodes {nx : ℕ} (m : UniformMesh nx) (k : ℕ) (i : Fin nx) :
    StrictMono (m.cellNodes k i) :=
  (strictMono_affineFromUnit (m.cellLeft_lt_cellRight i)).comp
    (Quadrature.strictMono_gaussLegendreUnitNodes k)

/-- Injectivity of the physical Gauss–Legendre nodes on cell `i`. -/
theorem UniformMesh.injective_cellNodes {nx : ℕ} (m : UniformMesh nx) (k : ℕ) (i : Fin nx) :
    Function.Injective (m.cellNodes k i) :=
  (m.strictMono_cellNodes k i).injective

/-- Every physical Gauss–Legendre node on cell `i` lies in `(cellLeft i, cellRight i)`. -/
theorem UniformMesh.cellNodes_mem_Ioo {nx : ℕ} (m : UniformMesh nx) (k : ℕ) (i : Fin nx)
    (s : Fin (k + 1)) :
    m.cellNodes k i s ∈ Set.Ioo (m.cellLeft i) (m.cellRight i) := by
  have h := glRefNodes_mem_Ioo k s
  have hw := m.meshWidth_pos
  rw [m.cellNodes_eq_center_add, m.cellLeft_eq_center_sub, m.cellRight_eq_center_add]
  exact ⟨by nlinarith [h.1], by nlinarith [h.2]⟩

/-- Every physical Gauss–Legendre node on cell `i` lies in `[cellLeft i, cellRight i]`. -/
theorem UniformMesh.cellNodes_mem_Icc {nx : ℕ} (m : UniformMesh nx) (k : ℕ) (i : Fin nx)
    (s : Fin (k + 1)) :
    m.cellNodes k i s ∈ Set.Icc (m.cellLeft i) (m.cellRight i) :=
  Set.Ioo_subset_Icc_self (m.cellNodes_mem_Ioo k i s)

/-- Physical Gauss–Legendre quadrature on cell `i` integrates polynomials of degree `≤ 2 * k + 1`
exactly over `I_i`. -/
theorem UniformMesh.cellQuadrature_exact {nx : ℕ} (m : UniformMesh nx) (k : ℕ) (i : Fin nx)
    {p : ℝ[X]} (hp : p.natDegree ≤ 2 * k + 1) :
    m.meshWidth * ∑ q : Fin (k + 1), glRefWeights k q * p.eval (m.cellNodes k i q) =
      ∫ x in (m.cellLeft i)..(m.cellRight i), p.eval x := by
  have hex := (Quadrature.isExactOfDegree_gaussLegendreUnitRule k).evalInterval_poly
    (m.cellLeft i) m.meshWidth hp
  rw [Quadrature.UnitRule.evalInterval_apply] at hex
  simp only [smul_eq_mul, Quadrature.gaussLegendreUnitRule_nodes] at hex
  have hnodes : ∀ q : Fin (k + 1),
      m.cellLeft i + m.meshWidth * Quadrature.gaussLegendreUnitNodes k q =
        m.cellNodes k i q := fun q ↦ by
    rw [m.cellNodes_apply, affineFromUnit_apply, m.cellRight_sub_cellLeft]
  simp_rw [hnodes, ← glRefWeights_apply] at hex
  have hR : m.cellLeft i + m.meshWidth = m.cellRight i := by
    rw [← m.cellRight_sub_cellLeft i]; ring
  rwa [hR] at hex

end UniformMeshAndNodes

/-! ### 2. Lagrange Nodal Basis, Mass & Stiffness Matrices, and Partition Laws -/

section LagrangeBasisAndOperators

/-- Reference Lagrange nodal basis polynomial `L_q` on `[-1/2, 1/2]`. -/
noncomputable def refLagrangePoly (k : ℕ) (q : Fin (k + 1)) : ℝ[X] :=
  Lagrange.basis Finset.univ (glRefNodes k) q

theorem refLagrangePoly_def (k : ℕ) :
    refLagrangePoly k = Lagrange.basis Finset.univ (glRefNodes k) := by rfl

@[simp, grind =]
theorem refLagrangePoly_apply (k : ℕ) (q : Fin (k + 1)) :
    refLagrangePoly k q = Lagrange.basis Finset.univ (glRefNodes k) q := by rfl

/-- Physical Lagrange nodal basis polynomial `L^i_q` on cell `I_i`. -/
noncomputable def UniformMesh.cellLagrangePoly {nx : ℕ} (m : UniformMesh nx) (k : ℕ) (i : Fin nx)
    (q : Fin (k + 1)) : ℝ[X] :=
  Lagrange.basis Finset.univ (m.cellNodes k i) q

theorem UniformMesh.cellLagrangePoly_def {nx : ℕ} (m : UniformMesh nx) (k : ℕ) (i : Fin nx) :
    m.cellLagrangePoly k i = Lagrange.basis Finset.univ (m.cellNodes k i) := by rfl

@[simp, grind =]
theorem UniformMesh.cellLagrangePoly_apply {nx : ℕ} (m : UniformMesh nx) (k : ℕ) (i : Fin nx)
    (q : Fin (k + 1)) :
    m.cellLagrangePoly k i q = Lagrange.basis Finset.univ (m.cellNodes k i) q := by rfl

private lemma natDegree_basis_le_fin {k : ℕ} {ξ : Fin (k + 1) → ℝ}
    (hξ : Function.Injective ξ) (q : Fin (k + 1)) :
    (Lagrange.basis Finset.univ ξ q).natDegree ≤ k := by
  have hdeg := Lagrange.degree_basis hξ.injOn (Finset.mem_univ q)
  rw [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at hdeg
  exact Polynomial.natDegree_le_of_degree_le (by rw [hdeg])

/-- Degree bound `(refLagrangePoly k q).natDegree ≤ k` on the reference Lagrange basis. -/
theorem natDegree_refLagrangePoly_le (k : ℕ) (q : Fin (k + 1)) :
    (refLagrangePoly k q).natDegree ≤ k := by
  rw [refLagrangePoly_apply]; exact natDegree_basis_le_fin (injective_glRefNodes k) q

/-- Degree bound `(m.cellLagrangePoly k i q).natDegree ≤ k` on the physical cell Lagrange basis. -/
theorem UniformMesh.natDegree_cellLagrangePoly_le {nx : ℕ} (m : UniformMesh nx) (k : ℕ)
    (i : Fin nx) (q : Fin (k + 1)) :
    (m.cellLagrangePoly k i q).natDegree ≤ k := by
  rw [UniformMesh.cellLagrangePoly_apply]
  exact natDegree_basis_le_fin (m.injective_cellNodes k i) q

/-- Cardinal nodal interpolation property `(refLagrangePoly k q).eval (glRefNodes k p) = δ_{qp}`. -/
theorem refLagrangePoly_eval_node (k : ℕ) (q p : Fin (k + 1)) :
    (refLagrangePoly k q).eval (glRefNodes k p) = if q = p then 1 else 0 := by
  rw [refLagrangePoly_apply]
  by_cases h : q = p
  · subst h; rw [ite_eq_left_iff.mpr fun hne ↦ (hne rfl).elim]
    exact Lagrange.eval_basis_self (injective_glRefNodes k).injOn (Finset.mem_univ q)
  · rw [ite_eq_right_iff.mpr fun heq ↦ (h heq).elim]
    exact Lagrange.eval_basis_of_ne h (Finset.mem_univ p)

/-- Cardinal nodal interpolation property `(m.cellLagrangePoly k i q).eval (x^i_p) = δ_{qp}`. -/
theorem UniformMesh.cellLagrangePoly_eval_node {nx : ℕ} (m : UniformMesh nx) (k : ℕ) (i : Fin nx)
    (q p : Fin (k + 1)) :
    (m.cellLagrangePoly k i q).eval (m.cellNodes k i p) = if q = p then 1 else 0 := by
  rw [UniformMesh.cellLagrangePoly_apply]
  by_cases h : q = p
  · subst h; rw [ite_eq_left_iff.mpr fun hne ↦ (hne rfl).elim]
    exact Lagrange.eval_basis_self (m.injective_cellNodes k i).injOn (Finset.mem_univ q)
  · rw [ite_eq_right_iff.mpr fun heq ↦ (h heq).elim]
    exact Lagrange.eval_basis_of_ne h (Finset.mem_univ p)

/-- Partition of unity `∑ q, (refLagrangePoly k q).eval ξ = 1` on the reference element. -/
theorem sum_refLagrangePoly_eval_eq_one (k : ℕ) (ξ : ℝ) :
    ∑ q : Fin (k + 1), (refLagrangePoly k q).eval ξ = 1 := by
  simp_rw [refLagrangePoly_apply]
  rw [← Polynomial.eval_finsetSum,
    Lagrange.sum_basis (injective_glRefNodes k).injOn Finset.univ_nonempty, Polynomial.eval_one]

/-- Partition of unity `∑ q, (m.cellLagrangePoly k i q).eval x = 1` on cell `I_i`. -/
theorem UniformMesh.sum_cellLagrangePoly_eval_eq_one {nx : ℕ} (m : UniformMesh nx) (k : ℕ)
    (i : Fin nx) (x : ℝ) :
    ∑ q : Fin (k + 1), (m.cellLagrangePoly k i q).eval x = 1 := by
  simp_rw [UniformMesh.cellLagrangePoly_apply]
  rw [← Polynomial.eval_finsetSum,
    Lagrange.sum_basis (m.injective_cellNodes k i).injOn Finset.univ_nonempty,
    Polynomial.eval_one]

/-- Affine scaling invariance `L^i_q(x_i + h_x * ξ) = L_q(ξ)` between cell and reference bases. -/
theorem UniformMesh.cellLagrangePoly_eval_affine {nx : ℕ} (m : UniformMesh nx) (k : ℕ)
    (i : Fin nx) (q : Fin (k + 1)) (ξ : ℝ) :
    (m.cellLagrangePoly k i q).eval (m.cellCenter i + m.meshWidth * ξ) =
      (refLagrangePoly k q).eval ξ := by
  have hnodes : m.cellNodes k i = fun s ↦ m.cellCenter i + m.meshWidth * glRefNodes k s :=
    funext fun s ↦ m.cellNodes_eq_center_add k i s
  rw [UniformMesh.cellLagrangePoly_apply, hnodes, refLagrangePoly_apply]
  exact Lagrange.eval_basis_affine m.meshWidth_ne_zero q ξ

/-- Evaluation of `cellLagrangePoly` at the left cell boundary equals `L_q(-1/2)`. -/
theorem UniformMesh.cellLagrangePoly_eval_cellLeft {nx : ℕ} (m : UniformMesh nx) (k : ℕ)
    (i : Fin nx) (q : Fin (k + 1)) :
    (m.cellLagrangePoly k i q).eval (m.cellLeft i) = (refLagrangePoly k q).eval (-1 / 2) := by
  rw [m.cellLeft_eq_center_sub]; exact m.cellLagrangePoly_eval_affine k i q (-1 / 2)

/-- Evaluation of `cellLagrangePoly` at the right cell boundary equals `L_q(1/2)`. -/
theorem UniformMesh.cellLagrangePoly_eval_cellRight {nx : ℕ} (m : UniformMesh nx) (k : ℕ)
    (i : Fin nx) (q : Fin (k + 1)) :
    (m.cellLagrangePoly k i q).eval (m.cellRight i) = (refLagrangePoly k q).eval (1 / 2) := by
  rw [m.cellRight_eq_center_add]; exact m.cellLagrangePoly_eval_affine k i q (1 / 2)

/-- Affine chain-rule scaling `(L^i_q)'(x_i + h_x * ξ) = h_x⁻¹ * L_q'(ξ)`. -/
theorem UniformMesh.cellLagrangePoly_derivative_eval_affine {nx : ℕ} (m : UniformMesh nx)
    (k : ℕ) (i : Fin nx) (q : Fin (k + 1)) (ξ : ℝ) :
    (m.cellLagrangePoly k i q).derivative.eval (m.cellCenter i + m.meshWidth * ξ) =
      (m.meshWidth)⁻¹ * (refLagrangePoly k q).derivative.eval ξ := by
  have hnodes : m.cellNodes k i = fun s ↦ m.cellCenter i + m.meshWidth * glRefNodes k s :=
    funext fun s ↦ m.cellNodes_eq_center_add k i s
  rw [UniformMesh.cellLagrangePoly_apply, hnodes, refLagrangePoly_apply]
  exact Lagrange.eval_derivative_basis_affine m.meshWidth_ne_zero q ξ

/-- Broken polynomial space predicate `V_h^k`: on each cell interior `(cellLeft i, cellRight i)`,
`g` agrees with a polynomial of degree at most `k`. -/
def UniformMesh.IsBrokenPoly {nx : ℕ} (m : UniformMesh nx) (k : ℕ) (g : ℝ → ℝ) : Prop :=
  ∀ i : Fin nx, ∃ P : ℝ[X], P.natDegree ≤ k ∧
    ∀ x ∈ Set.Ioo (m.cellLeft i) (m.cellRight i), g x = P.eval x

theorem UniformMesh.isBrokenPoly_def {nx : ℕ} (m : UniformMesh nx) (k : ℕ) (g : ℝ → ℝ) :
    m.IsBrokenPoly k g ↔
      ∀ i : Fin nx, ∃ P : ℝ[X], P.natDegree ≤ k ∧
        ∀ x ∈ Set.Ioo (m.cellLeft i) (m.cellRight i), g x = P.eval x := by rfl

@[simp, grind =]
theorem UniformMesh.isBrokenPoly_iff {nx : ℕ} (m : UniformMesh nx) (k : ℕ) (g : ℝ → ℝ) :
    m.IsBrokenPoly k g ↔
      ∀ i : Fin nx, ∃ P : ℝ[X], P.natDegree ≤ k ∧
        ∀ x ∈ Set.Ioo (m.cellLeft i) (m.cellRight i), g x = P.eval x := by rfl

/-- Local polynomial reconstruction on cell `I_i` from nodal coefficients `c`. -/
noncomputable def UniformMesh.dgCellPoly {nx : ℕ} (m : UniformMesh nx) (k : ℕ) (i : Fin nx)
    (c : Fin (k + 1) → ℝ) : ℝ[X] :=
  ∑ q : Fin (k + 1), Polynomial.C (c q) * m.cellLagrangePoly k i q

theorem UniformMesh.dgCellPoly_def {nx : ℕ} (m : UniformMesh nx) (k : ℕ) (i : Fin nx) :
    m.dgCellPoly k i =
      fun c ↦ ∑ q : Fin (k + 1), Polynomial.C (c q) * m.cellLagrangePoly k i q := by rfl

@[simp, grind =]
theorem UniformMesh.dgCellPoly_apply {nx : ℕ} (m : UniformMesh nx) (k : ℕ) (i : Fin nx)
    (c : Fin (k + 1) → ℝ) :
    m.dgCellPoly k i c =
      ∑ q : Fin (k + 1), Polynomial.C (c q) * m.cellLagrangePoly k i q := by rfl

/-- Degree bound `(m.dgCellPoly k i c).natDegree ≤ k` on the reconstructed cell polynomial. -/
theorem UniformMesh.natDegree_dgCellPoly_le {nx : ℕ} (m : UniformMesh nx) (k : ℕ) (i : Fin nx)
    (c : Fin (k + 1) → ℝ) : (m.dgCellPoly k i c).natDegree ≤ k := by
  rw [UniformMesh.dgCellPoly_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun q _ ↦ ?_
  exact (Polynomial.natDegree_C_mul_le (c q) _).trans (m.natDegree_cellLagrangePoly_le k i q)

/-- Pointwise evaluation formula `(m.dgCellPoly k i c).eval x = ∑ q, c q * L^i_q(x)`. -/
theorem UniformMesh.dgCellPoly_eval_eq {nx : ℕ} (m : UniformMesh nx) (k : ℕ) (i : Fin nx)
    (c : Fin (k + 1) → ℝ) (x : ℝ) :
    (m.dgCellPoly k i c).eval x =
      ∑ q : Fin (k + 1), c q * (m.cellLagrangePoly k i q).eval x := by
  simp only [UniformMesh.dgCellPoly_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C]

/-- Any function matching `dgCellPoly k i (C i)` on each open cell `I_i` belongs to `V_h^k`. -/
theorem UniformMesh.isBrokenPoly_of_dgCellPoly {nx : ℕ} (m : UniformMesh nx) (k : ℕ)
    (C : Fin nx → Fin (k + 1) → ℝ) {g : ℝ → ℝ}
    (hg : ∀ i : Fin nx, ∀ x ∈ Set.Ioo (m.cellLeft i) (m.cellRight i),
      g x = (m.dgCellPoly k i (C i)).eval x) :
    m.IsBrokenPoly k g :=
  fun i ↦ ⟨m.dgCellPoly k i (C i), m.natDegree_dgCellPoly_le k i (C i), hg i⟩

/-- **Nodal value identity**: evaluating `dgCellPoly` at node `x^i_p` recovers `c p`. -/
theorem UniformMesh.dgCellPoly_eval_node {nx : ℕ} (m : UniformMesh nx) (k : ℕ) (i : Fin nx)
    (c : Fin (k + 1) → ℝ) (p : Fin (k + 1)) :
    (m.dgCellPoly k i c).eval (m.cellNodes k i p) = c p := by
  rw [m.dgCellPoly_eval_eq]
  simp_rw [m.cellLagrangePoly_eval_node, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- Left boundary evaluation `(m.dgCellPoly k i c).eval (m.cellLeft i) = ∑ q, c q * L_q(-1/2)`. -/
theorem UniformMesh.dgCellPoly_eval_cellLeft {nx : ℕ} (m : UniformMesh nx) (k : ℕ) (i : Fin nx)
    (c : Fin (k + 1) → ℝ) :
    (m.dgCellPoly k i c).eval (m.cellLeft i) =
      ∑ q : Fin (k + 1), c q * (refLagrangePoly k q).eval (-1 / 2) := by
  rw [m.dgCellPoly_eval_eq]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [m.cellLagrangePoly_eval_cellLeft]

/-- Right boundary evaluation `(m.dgCellPoly k i c).eval (m.cellRight i) = ∑ q, c q * L_q(1/2)`. -/
theorem UniformMesh.dgCellPoly_eval_cellRight {nx : ℕ} (m : UniformMesh nx) (k : ℕ) (i : Fin nx)
    (c : Fin (k + 1) → ℝ) :
    (m.dgCellPoly k i c).eval (m.cellRight i) =
      ∑ q : Fin (k + 1), c q * (refLagrangePoly k q).eval (1 / 2) := by
  rw [m.dgCellPoly_eval_eq]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [m.cellLagrangePoly_eval_cellRight]

/-- Entry `(p, q)` of the nodal mass matrix on cell `I_i`: `⟨L^i_q, L^i_p⟩_{I_i}`. -/
noncomputable def UniformMesh.dgMassEntry {nx : ℕ} (m : UniformMesh nx) (k : ℕ) (i : Fin nx)
    (p q : Fin (k + 1)) : ℝ :=
  ∫ x in (m.cellLeft i)..(m.cellRight i),
    (m.cellLagrangePoly k i q).eval x * (m.cellLagrangePoly k i p).eval x

theorem UniformMesh.dgMassEntry_def {nx : ℕ} (m : UniformMesh nx) (k : ℕ) (i : Fin nx) :
    m.dgMassEntry k i = fun p q ↦ ∫ x in (m.cellLeft i)..(m.cellRight i),
      (m.cellLagrangePoly k i q).eval x * (m.cellLagrangePoly k i p).eval x := by rfl

@[simp, grind =]
theorem UniformMesh.dgMassEntry_apply {nx : ℕ} (m : UniformMesh nx) (k : ℕ) (i : Fin nx)
    (p q : Fin (k + 1)) :
    m.dgMassEntry k i p q = ∫ x in (m.cellLeft i)..(m.cellRight i),
      (m.cellLagrangePoly k i q).eval x * (m.cellLagrangePoly k i p).eval x := by rfl

/-- **Mass matrix diagonality**: `m^i_{pq} = if p = q then h_x * w_p else 0`. -/
theorem UniformMesh.dgMassEntry_eq_ite {nx : ℕ} (m : UniformMesh nx) (k : ℕ) (i : Fin nx)
    (p q : Fin (k + 1)) :
    m.dgMassEntry k i p q = if p = q then m.meshWidth * glRefWeights k p else 0 := by
  let prodPoly : ℝ[X] := m.cellLagrangePoly k i q * m.cellLagrangePoly k i p
  have hdeg : prodPoly.natDegree ≤ 2 * k + 1 := by
    have hq := m.natDegree_cellLagrangePoly_le k i q
    have hp := m.natDegree_cellLagrangePoly_le k i p
    exact (Polynomial.natDegree_mul_le).trans (by omega)
  have hex := m.cellQuadrature_exact k i hdeg
  have hprod : ∀ x : ℝ, prodPoly.eval x =
      (m.cellLagrangePoly k i q).eval x * (m.cellLagrangePoly k i p).eval x := fun x ↦ by
    simp only [prodPoly, Polynomial.eval_mul]
  simp_rw [hprod] at hex
  rw [UniformMesh.dgMassEntry_apply, ← hex]
  by_cases hpq : p = q
  · subst hpq
    rw [ite_eq_left_iff.mpr fun hne ↦ (hne rfl).elim]
    simp_rw [m.cellLagrangePoly_eval_node]
    have hterm : ∀ s : Fin (k + 1), glRefWeights k s *
        ((if p = s then (1 : ℝ) else 0) * (if p = s then 1 else 0)) =
        if s = p then glRefWeights k p else 0 := fun s ↦ by
      by_cases hs : p = s
      · subst hs; simp only [ite_true]; ring
      · simp only [hs, Ne.symm hs, ite_false]; ring
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · rw [ite_eq_right_iff.mpr fun heq ↦ (hpq heq).elim]
    have hsum : ∑ s : Fin (k + 1), glRefWeights k s *
        ((m.cellLagrangePoly k i q).eval (m.cellNodes k i s) *
          (m.cellLagrangePoly k i p).eval (m.cellNodes k i s)) = 0 := by
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      rw [m.cellLagrangePoly_eval_node, m.cellLagrangePoly_eval_node]
      by_cases h1 : q = s
      · subst h1
        have h2 : p ≠ q := hpq
        simp only [ite_true, h2, ite_false]; ring
      · simp only [h1, ite_false]; ring
    rw [hsum, mul_zero]

/-- Diagonal mass matrix identity `m^i_{pp} = h_x * w_p`. -/
theorem UniformMesh.dgMassEntry_diag {nx : ℕ} (m : UniformMesh nx) (k : ℕ) (i : Fin nx)
    (p : Fin (k + 1)) : m.dgMassEntry k i p p = m.meshWidth * glRefWeights k p := by
  rw [m.dgMassEntry_eq_ite, ite_eq_left_iff.mpr fun hne ↦ (hne rfl).elim]

/-- Strict positivity `0 < m^i_{pp}` of diagonal mass matrix entries. -/
theorem UniformMesh.dgMassEntry_pos_diag {nx : ℕ} (m : UniformMesh nx) (k : ℕ) (i : Fin nx)
    (p : Fin (k + 1)) : 0 < m.dgMassEntry k i p p := by
  rw [m.dgMassEntry_diag]; exact mul_pos m.meshWidth_pos (glRefWeights_pos k p)

/-- Entry `(p, q)` of the nodal stiffness matrix on cell `I_i`: `⟨L^i_q, (L^i_p)'⟩_{I_i}`. -/
noncomputable def UniformMesh.dgStiffEntry {nx : ℕ} (m : UniformMesh nx) (k : ℕ) (i : Fin nx)
    (p q : Fin (k + 1)) : ℝ :=
  ∫ x in (m.cellLeft i)..(m.cellRight i),
    (m.cellLagrangePoly k i q).eval x * (m.cellLagrangePoly k i p).derivative.eval x

theorem UniformMesh.dgStiffEntry_def {nx : ℕ} (m : UniformMesh nx) (k : ℕ) (i : Fin nx) :
    m.dgStiffEntry k i = fun p q ↦ ∫ x in (m.cellLeft i)..(m.cellRight i),
      (m.cellLagrangePoly k i q).eval x * (m.cellLagrangePoly k i p).derivative.eval x := by rfl

@[simp, grind =]
theorem UniformMesh.dgStiffEntry_apply {nx : ℕ} (m : UniformMesh nx) (k : ℕ) (i : Fin nx)
    (p q : Fin (k + 1)) :
    m.dgStiffEntry k i p q = ∫ x in (m.cellLeft i)..(m.cellRight i),
      (m.cellLagrangePoly k i q).eval x * (m.cellLagrangePoly k i p).derivative.eval x := by rfl

/-- **Stiffness matrix identity**: `b^i_{pq} = w_q * (D_{ref})_{q,p}`. -/
theorem UniformMesh.dgStiffEntry_eq {nx : ℕ} (m : UniformMesh nx) (k : ℕ) (i : Fin nx)
    (p q : Fin (k + 1)) :
    m.dgStiffEntry k i p q = glRefWeights k q * diffMatrix1D (glRefNodes k) q p := by
  let integrandPoly : ℝ[X] := m.cellLagrangePoly k i q * (m.cellLagrangePoly k i p).derivative
  have hdeg : integrandPoly.natDegree ≤ 2 * k + 1 := by
    have hq := m.natDegree_cellLagrangePoly_le k i q
    have hp := Polynomial.natDegree_derivative_le (m.cellLagrangePoly k i p)
    have hple := m.natDegree_cellLagrangePoly_le k i p
    exact (Polynomial.natDegree_mul_le).trans (by omega)
  have hex := m.cellQuadrature_exact k i hdeg
  have hint : ∀ x : ℝ, integrandPoly.eval x =
      (m.cellLagrangePoly k i q).eval x * (m.cellLagrangePoly k i p).derivative.eval x :=
    fun x ↦ by simp only [integrandPoly, Polynomial.eval_mul]
  simp_rw [hint] at hex
  rw [UniformMesh.dgStiffEntry_apply, ← hex]
  have hterm : ∀ s : Fin (k + 1), glRefWeights k s *
      ((m.cellLagrangePoly k i q).eval (m.cellNodes k i s) *
        (m.cellLagrangePoly k i p).derivative.eval (m.cellNodes k i s)) =
      if s = q then
        glRefWeights k q * (m.cellLagrangePoly k i p).derivative.eval (m.cellNodes k i q)
      else 0 := fun s ↦ by
    rw [m.cellLagrangePoly_eval_node]
    by_cases hs : q = s
    · subst hs; simp only [ite_true]; ring
    · simp only [hs, Ne.symm hs, ite_false]; ring
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [m.cellNodes_eq_center_add k i q, m.cellLagrangePoly_derivative_eval_affine,
    diffMatrix1D_apply, ← refLagrangePoly_apply]
  have hw := m.meshWidth_ne_zero
  field_simp [hw]

/-- Zero row-sum identity `∑ p, (D_{ref})_{q,p} = 0` for the reference differentiation matrix. -/
theorem sum_diffMatrix1D_glRefNodes_row (k : ℕ) (q : Fin (k + 1)) :
    ∑ p : Fin (k + 1), diffMatrix1D (glRefNodes k) q p = 0 :=
  sum_diffMatrix1D_row (injective_glRefNodes k) q

/-- Discrete integration-by-parts sum rule:
`∑ q, w_q * L'_p(ξ_q) = L_p(1/2) - L_p(-1/2)`. -/
theorem sum_glRefWeights_mul_deriv_eq (k : ℕ) (p : Fin (k + 1)) :
    ∑ q : Fin (k + 1), glRefWeights k q * (refLagrangePoly k p).derivative.eval (glRefNodes k q) =
      (refLagrangePoly k p).eval (1 / 2) - (refLagrangePoly k p).eval (-1 / 2) := by
  have hd := Polynomial.natDegree_derivative_le (refLagrangePoly k p)
  have hp := natDegree_refLagrangePoly_le k p
  rw [glRefQuadrature_exact k (by omega)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun ξ _ ↦ (refLagrangePoly k p).hasDerivAt ξ)
    (poly_intervalIntegrable (refLagrangePoly k p).derivative (-1 / 2) (1 / 2))

/-- Column sum `∑ q, b^i_{pq} = L_p(1/2) - L_p(-1/2)` of the nodal stiffness matrix. -/
theorem UniformMesh.sum_dgStiffEntry_cols {nx : ℕ} (m : UniformMesh nx) (k : ℕ) (i : Fin nx)
    (p : Fin (k + 1)) :
    ∑ q : Fin (k + 1), m.dgStiffEntry k i p q =
      (refLagrangePoly k p).eval (1 / 2) - (refLagrangePoly k p).eval (-1 / 2) := by
  simp_rw [m.dgStiffEntry_eq, diffMatrix1D_apply, ← refLagrangePoly_apply]
  exact sum_glRefWeights_mul_deriv_eq k p

/-- Zero row sum `∑ p, b^i_{pq} = 0` of the nodal stiffness matrix. -/
theorem UniformMesh.sum_dgStiffEntry_rows {nx : ℕ} (m : UniformMesh nx) (k : ℕ) (i : Fin nx)
    (q : Fin (k + 1)) :
    ∑ p : Fin (k + 1), m.dgStiffEntry k i p q = 0 := by
  simp_rw [m.dgStiffEntry_eq, ← Finset.mul_sum, sum_diffMatrix1D_glRefNodes_row, mul_zero]

end LagrangeBasisAndOperators

/-! ### 3. Weak Form, Upwind Numerical Fluxes, and Quadrature Collision Evaluation -/

section WeakFormAndFluxes

/-- Upwind numerical flux `vx * fMinus` for `0 ≤ vx` and `vx * fPlus` for `vx < 0`. -/
noncomputable def upwindSpatialFlux (vx fMinus fPlus : ℝ) : ℝ :=
  if 0 ≤ vx then vx * fMinus else vx * fPlus

theorem upwindSpatialFlux_def (vx : ℝ) :
    upwindSpatialFlux vx =
      fun fMinus fPlus ↦ if 0 ≤ vx then vx * fMinus else vx * fPlus := by rfl

@[simp, grind =]
theorem upwindSpatialFlux_apply (vx fMinus fPlus : ℝ) :
    upwindSpatialFlux vx fMinus fPlus = if 0 ≤ vx then vx * fMinus else vx * fPlus := by rfl

/-- Positive/negative velocity splitting
`upwindSpatialFlux vx f⁻ f⁺ = max(vx, 0) f⁻ + min(vx, 0) f⁺`. -/
theorem upwindSpatialFlux_eq_max_add_min (vx fMinus fPlus : ℝ) :
    upwindSpatialFlux vx fMinus fPlus = max vx 0 * fMinus + min vx 0 * fPlus := by
  rw [upwindSpatialFlux_apply]
  split_ifs with h
  · rw [max_eq_left h, min_eq_right h, zero_mul, add_zero]
  · have hlt : vx ≤ 0 := (lt_of_not_ge h).le
    rw [max_eq_right hlt, min_eq_left hlt, zero_mul, zero_add]

/-- Spatial weak-form residual on cell `I_i` against test polynomial `φ`. -/
noncomputable def UniformMesh.weakDGSpatialResidual {nx : ℕ} (m : UniformMesh nx) (i : Fin nx)
    (vx fLeftExt : ℝ) (fCell : ℝ[X]) (fRightExt : ℝ) (φ : ℝ[X]) : ℝ :=
  upwindSpatialFlux vx (fCell.eval (m.cellRight i)) fRightExt * φ.eval (m.cellRight i) -
    upwindSpatialFlux vx fLeftExt (fCell.eval (m.cellLeft i)) * φ.eval (m.cellLeft i) -
    ∫ x in (m.cellLeft i)..(m.cellRight i), vx * fCell.eval x * φ.derivative.eval x

theorem UniformMesh.weakDGSpatialResidual_def {nx : ℕ} (m : UniformMesh nx) (i : Fin nx)
    (vx fLeftExt : ℝ) (fCell : ℝ[X]) (fRightExt : ℝ) :
    m.weakDGSpatialResidual i vx fLeftExt fCell fRightExt = fun φ ↦
      upwindSpatialFlux vx (fCell.eval (m.cellRight i)) fRightExt * φ.eval (m.cellRight i) -
        upwindSpatialFlux vx fLeftExt (fCell.eval (m.cellLeft i)) * φ.eval (m.cellLeft i) -
        ∫ x in (m.cellLeft i)..(m.cellRight i), vx * fCell.eval x * φ.derivative.eval x := by
  rfl

@[simp, grind =]
theorem UniformMesh.weakDGSpatialResidual_apply {nx : ℕ} (m : UniformMesh nx) (i : Fin nx)
    (vx fLeftExt : ℝ) (fCell : ℝ[X]) (fRightExt : ℝ) (φ : ℝ[X]) :
    m.weakDGSpatialResidual i vx fLeftExt fCell fRightExt φ =
      upwindSpatialFlux vx (fCell.eval (m.cellRight i)) fRightExt * φ.eval (m.cellRight i) -
        upwindSpatialFlux vx fLeftExt (fCell.eval (m.cellLeft i)) * φ.eval (m.cellLeft i) -
        ∫ x in (m.cellLeft i)..(m.cellRight i), vx * fCell.eval x * φ.derivative.eval x := by
  rfl

/-- **Integration-by-parts equivalence** on cell `I_i`: the weak spatial residual equals the
strong-form volume integral plus upwind interface jump penalties. -/
theorem UniformMesh.weakDGSpatialResidual_eq_ibp {nx : ℕ} (m : UniformMesh nx) (i : Fin nx)
    (vx fLeftExt : ℝ) (fCell : ℝ[X]) (fRightExt : ℝ) (φ : ℝ[X]) :
    m.weakDGSpatialResidual i vx fLeftExt fCell fRightExt φ =
      (∫ x in (m.cellLeft i)..(m.cellRight i), vx * fCell.derivative.eval x * φ.eval x) +
        min vx 0 * (fRightExt - fCell.eval (m.cellRight i)) * φ.eval (m.cellRight i) +
        max vx 0 * (fCell.eval (m.cellLeft i) - fLeftExt) * φ.eval (m.cellLeft i) := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun x ↦ vx * fCell.eval x) (u' := fun x ↦ vx * fCell.derivative.eval x)
    (v := fun x ↦ φ.eval x) (v' := fun x ↦ φ.derivative.eval x)
    (a := m.cellLeft i) (b := m.cellRight i)
    (fun x _ ↦ (fCell.hasDerivAt x).const_mul vx)
    (fun x _ ↦ φ.hasDerivAt x)
    ((continuous_const.mul (poly_continuous fCell.derivative)).intervalIntegrable _ _)
    ((poly_continuous φ.derivative).intervalIntegrable _ _)
  have hvol :
      (∫ x in (m.cellLeft i)..(m.cellRight i), vx * fCell.eval x * φ.derivative.eval x) =
        vx * fCell.eval (m.cellRight i) * φ.eval (m.cellRight i) -
          vx * fCell.eval (m.cellLeft i) * φ.eval (m.cellLeft i) -
          ∫ x in (m.cellLeft i)..(m.cellRight i), vx * fCell.derivative.eval x * φ.eval x := by
    linarith [hibp]
  rw [UniformMesh.weakDGSpatialResidual_apply, hvol,
    upwindSpatialFlux_eq_max_add_min, upwindSpatialFlux_eq_max_add_min]
  have hvx : max vx 0 + min vx 0 = vx := (max_add_min vx 0).trans (add_zero vx)
  calc
    (max vx 0 * fCell.eval (m.cellRight i) + min vx 0 * fRightExt) * φ.eval (m.cellRight i) -
        (max vx 0 * fLeftExt + min vx 0 * fCell.eval (m.cellLeft i)) * φ.eval (m.cellLeft i) -
        (vx * fCell.eval (m.cellRight i) * φ.eval (m.cellRight i) -
          vx * fCell.eval (m.cellLeft i) * φ.eval (m.cellLeft i) -
          ∫ x in (m.cellLeft i)..(m.cellRight i), vx * fCell.derivative.eval x * φ.eval x)
      = (∫ x in (m.cellLeft i)..(m.cellRight i), vx * fCell.derivative.eval x * φ.eval x) +
          (max vx 0 + min vx 0 - vx) *
            (fCell.eval (m.cellRight i) * φ.eval (m.cellRight i) -
              fCell.eval (m.cellLeft i) * φ.eval (m.cellLeft i)) +
          min vx 0 * (fRightExt - fCell.eval (m.cellRight i)) * φ.eval (m.cellRight i) +
          max vx 0 * (fCell.eval (m.cellLeft i) - fLeftExt) * φ.eval (m.cellLeft i) := by
            ring
    _ = _ := by rw [hvx, sub_self, zero_mul, add_zero]

/-- Scalar positive-velocity upwind flux operator at node `p`. -/
noncomputable def UniformMesh.upwindPosFluxScalar {nx : ℕ} (m : UniformMesh nx) (k : ℕ)
    (vx : ℝ) (p : Fin (k + 1)) (cLeft cCurr : Fin (k + 1) → ℝ) : ℝ :=
  -(1 / (m.meshWidth * glRefWeights k p)) * max vx 0 *
    ∑ q : Fin (k + 1),
      (cCurr q * (refLagrangePoly k q).eval (1 / 2) * (refLagrangePoly k p).eval (1 / 2) -
        cLeft q * (refLagrangePoly k q).eval (1 / 2) * (refLagrangePoly k p).eval (-1 / 2) -
        cCurr q * glRefWeights k q * diffMatrix1D (glRefNodes k) q p)

theorem UniformMesh.upwindPosFluxScalar_def {nx : ℕ} (m : UniformMesh nx) (k : ℕ) (vx : ℝ)
    (p : Fin (k + 1)) :
    m.upwindPosFluxScalar k vx p = fun cLeft cCurr ↦
      -(1 / (m.meshWidth * glRefWeights k p)) * max vx 0 *
        ∑ q : Fin (k + 1),
          (cCurr q * (refLagrangePoly k q).eval (1 / 2) * (refLagrangePoly k p).eval (1 / 2) -
            cLeft q * (refLagrangePoly k q).eval (1 / 2) * (refLagrangePoly k p).eval (-1 / 2) -
            cCurr q * glRefWeights k q * diffMatrix1D (glRefNodes k) q p) := by rfl

@[simp, grind =]
theorem UniformMesh.upwindPosFluxScalar_apply {nx : ℕ} (m : UniformMesh nx) (k : ℕ) (vx : ℝ)
    (p : Fin (k + 1)) (cLeft cCurr : Fin (k + 1) → ℝ) :
    m.upwindPosFluxScalar k vx p cLeft cCurr =
      -(1 / (m.meshWidth * glRefWeights k p)) * max vx 0 *
        ∑ q : Fin (k + 1),
          (cCurr q * (refLagrangePoly k q).eval (1 / 2) * (refLagrangePoly k p).eval (1 / 2) -
            cLeft q * (refLagrangePoly k q).eval (1 / 2) * (refLagrangePoly k p).eval (-1 / 2) -
            cCurr q * glRefWeights k q * diffMatrix1D (glRefNodes k) q p) := by rfl

/-- Scalar negative-velocity upwind flux operator at node `p`. -/
noncomputable def UniformMesh.upwindNegFluxScalar {nx : ℕ} (m : UniformMesh nx) (k : ℕ)
    (vx : ℝ) (p : Fin (k + 1)) (cCurr cRight : Fin (k + 1) → ℝ) : ℝ :=
  -(1 / (m.meshWidth * glRefWeights k p)) * min vx 0 *
    ∑ q : Fin (k + 1),
      (cRight q * (refLagrangePoly k q).eval (-1 / 2) * (refLagrangePoly k p).eval (1 / 2) -
        cCurr q * (refLagrangePoly k q).eval (-1 / 2) * (refLagrangePoly k p).eval (-1 / 2) -
        cCurr q * glRefWeights k q * diffMatrix1D (glRefNodes k) q p)

theorem UniformMesh.upwindNegFluxScalar_def {nx : ℕ} (m : UniformMesh nx) (k : ℕ) (vx : ℝ)
    (p : Fin (k + 1)) :
    m.upwindNegFluxScalar k vx p = fun cCurr cRight ↦
      -(1 / (m.meshWidth * glRefWeights k p)) * min vx 0 *
        ∑ q : Fin (k + 1),
          (cRight q * (refLagrangePoly k q).eval (-1 / 2) * (refLagrangePoly k p).eval (1 / 2) -
            cCurr q * (refLagrangePoly k q).eval (-1 / 2) * (refLagrangePoly k p).eval (-1 / 2) -
            cCurr q * glRefWeights k q * diffMatrix1D (glRefNodes k) q p) := by rfl

@[simp, grind =]
theorem UniformMesh.upwindNegFluxScalar_apply {nx : ℕ} (m : UniformMesh nx) (k : ℕ) (vx : ℝ)
    (p : Fin (k + 1)) (cCurr cRight : Fin (k + 1) → ℝ) :
    m.upwindNegFluxScalar k vx p cCurr cRight =
      -(1 / (m.meshWidth * glRefWeights k p)) * min vx 0 *
        ∑ q : Fin (k + 1),
          (cRight q * (refLagrangePoly k q).eval (-1 / 2) * (refLagrangePoly k p).eval (1 / 2) -
            cCurr q * (refLagrangePoly k q).eval (-1 / 2) * (refLagrangePoly k p).eval (-1 / 2) -
            cCurr q * glRefWeights k q * diffMatrix1D (glRefNodes k) q p) := by rfl

private lemma integral_dgCellPoly_mul_deriv {nx : ℕ} (m : UniformMesh nx) (k : ℕ) (i : Fin nx)
    (vx : ℝ) (c : Fin (k + 1) → ℝ) (p : Fin (k + 1)) :
    (∫ x in (m.cellLeft i)..(m.cellRight i),
        vx * (m.dgCellPoly k i c).eval x * (m.cellLagrangePoly k i p).derivative.eval x) =
      vx * ∑ q : Fin (k + 1), c q * m.dgStiffEntry k i p q := by
  have hfun : (fun x ↦ vx * (m.dgCellPoly k i c).eval x *
      (m.cellLagrangePoly k i p).derivative.eval x) =
      fun x ↦ ∑ q : Fin (k + 1),
        (vx * c q) * ((m.cellLagrangePoly k i q).eval x *
          (m.cellLagrangePoly k i p).derivative.eval x) := by
    ext x
    rw [m.dgCellPoly_eval_eq, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hfun, intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, ← UniformMesh.dgStiffEntry_apply, mul_assoc,
      ← Finset.mul_sum]
  · intro q _
    exact (continuous_const.mul ((poly_continuous _).mul (poly_continuous _))).intervalIntegrable
      _ _

/-- Modal-nodal upwind decomposition of `weakDGSpatialResidual` on reconstructed cell
polynomials. -/
theorem UniformMesh.weakDGSpatialResidual_dgCellPoly_eq {nx : ℕ} (m : UniformMesh nx) (k : ℕ)
    (iPrev i iNext : Fin nx) (vx : ℝ) (p : Fin (k + 1))
    (cLeft cCurr cRight : Fin (k + 1) → ℝ) :
    m.weakDGSpatialResidual i vx
        ((m.dgCellPoly k iPrev cLeft).eval (m.cellRight iPrev))
        (m.dgCellPoly k i cCurr)
        ((m.dgCellPoly k iNext cRight).eval (m.cellLeft iNext))
        (m.cellLagrangePoly k i p) =
      max vx 0 * ∑ q : Fin (k + 1),
        (cCurr q * (refLagrangePoly k q).eval (1 / 2) * (refLagrangePoly k p).eval (1 / 2) -
          cLeft q * (refLagrangePoly k q).eval (1 / 2) * (refLagrangePoly k p).eval (-1 / 2) -
          cCurr q * m.dgStiffEntry k i p q) +
      min vx 0 * ∑ q : Fin (k + 1),
        (cRight q * (refLagrangePoly k q).eval (-1 / 2) * (refLagrangePoly k p).eval (1 / 2) -
          cCurr q * (refLagrangePoly k q).eval (-1 / 2) * (refLagrangePoly k p).eval (-1 / 2) -
          cCurr q * m.dgStiffEntry k i p q) := by
  rw [UniformMesh.weakDGSpatialResidual_apply, upwindSpatialFlux_eq_max_add_min,
    upwindSpatialFlux_eq_max_add_min, m.dgCellPoly_eval_cellRight, m.dgCellPoly_eval_cellRight,
    m.dgCellPoly_eval_cellLeft, m.dgCellPoly_eval_cellLeft, m.cellLagrangePoly_eval_cellRight,
    m.cellLagrangePoly_eval_cellLeft, integral_dgCellPoly_mul_deriv]
  have hvx : vx = max vx 0 + min vx 0 := ((max_add_min vx 0).trans (add_zero vx)).symm
  simp_rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  linear_combination -(∑ q : Fin (k + 1), cCurr q * m.dgStiffEntry k i p q) * hvx

/-- **Upwind flux equivalence**: dividing the negated weak spatial residual by `m^i_{pp}` yields
`upwindPosFluxScalar + upwindNegFluxScalar`. -/
theorem UniformMesh.neg_inv_mass_mul_weakDGSpatialResidual {nx : ℕ} (m : UniformMesh nx) (k : ℕ)
    (iPrev i iNext : Fin nx) (vx : ℝ) (p : Fin (k + 1))
    (cLeft cCurr cRight : Fin (k + 1) → ℝ) :
    -(1 / m.dgMassEntry k i p p) * m.weakDGSpatialResidual i vx
        ((m.dgCellPoly k iPrev cLeft).eval (m.cellRight iPrev))
        (m.dgCellPoly k i cCurr)
        ((m.dgCellPoly k iNext cRight).eval (m.cellLeft iNext))
        (m.cellLagrangePoly k i p) =
      m.upwindPosFluxScalar k vx p cLeft cCurr + m.upwindNegFluxScalar k vx p cCurr cRight := by
  rw [m.weakDGSpatialResidual_dgCellPoly_eq, m.dgMassEntry_diag,
    UniformMesh.upwindPosFluxScalar_apply, UniformMesh.upwindNegFluxScalar_apply]
  simp_rw [m.dgStiffEntry_eq]
  have h1 : (∑ q : Fin (k + 1),
      (cCurr q * (refLagrangePoly k q).eval (1 / 2) * (refLagrangePoly k p).eval (1 / 2) -
        cLeft q * (refLagrangePoly k q).eval (1 / 2) * (refLagrangePoly k p).eval (-1 / 2) -
        cCurr q * (glRefWeights k q * diffMatrix1D (glRefNodes k) q p))) =
      ∑ q : Fin (k + 1),
        (cCurr q * (refLagrangePoly k q).eval (1 / 2) * (refLagrangePoly k p).eval (1 / 2) -
          cLeft q * (refLagrangePoly k q).eval (1 / 2) * (refLagrangePoly k p).eval (-1 / 2) -
          cCurr q * glRefWeights k q * diffMatrix1D (glRefNodes k) q p) :=
    Finset.sum_congr rfl fun q _ ↦ by ring
  have h2 : (∑ q : Fin (k + 1),
      (cRight q * (refLagrangePoly k q).eval (-1 / 2) * (refLagrangePoly k p).eval (1 / 2) -
        cCurr q * (refLagrangePoly k q).eval (-1 / 2) * (refLagrangePoly k p).eval (-1 / 2) -
        cCurr q * (glRefWeights k q * diffMatrix1D (glRefNodes k) q p))) =
      ∑ q : Fin (k + 1),
        (cRight q * (refLagrangePoly k q).eval (-1 / 2) * (refLagrangePoly k p).eval (1 / 2) -
          cCurr q * (refLagrangePoly k q).eval (-1 / 2) * (refLagrangePoly k p).eval (-1 / 2) -
          cCurr q * glRefWeights k q * diffMatrix1D (glRefNodes k) q p) :=
    Finset.sum_congr rfl fun q _ ↦ by ring
  rw [h1, h2]; ring

private lemma sum_weighted_flux_core (k : ℕ) (ξ1 ξ2 : ℝ) (c1 c2 c3 : Fin (k + 1) → ℝ) :
    ∑ p : Fin (k + 1), ∑ q : Fin (k + 1),
        (c1 q * (refLagrangePoly k q).eval ξ1 * (refLagrangePoly k p).eval (1 / 2) -
          c2 q * (refLagrangePoly k q).eval ξ2 * (refLagrangePoly k p).eval (-1 / 2) -
          c3 q * glRefWeights k q * diffMatrix1D (glRefNodes k) q p) =
      ∑ q : Fin (k + 1), c1 q * (refLagrangePoly k q).eval ξ1 -
        ∑ q : Fin (k + 1), c2 q * (refLagrangePoly k q).eval ξ2 := by
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_sub_distrib]
  have h1 : (∑ q : Fin (k + 1), ∑ p : Fin (k + 1),
      c1 q * (refLagrangePoly k q).eval ξ1 * (refLagrangePoly k p).eval (1 / 2)) =
      ∑ q : Fin (k + 1), c1 q * (refLagrangePoly k q).eval ξ1 := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Finset.mul_sum, sum_refLagrangePoly_eval_eq_one, mul_one]
  have h2 : (∑ q : Fin (k + 1), ∑ p : Fin (k + 1),
      c2 q * (refLagrangePoly k q).eval ξ2 * (refLagrangePoly k p).eval (-1 / 2)) =
      ∑ q : Fin (k + 1), c2 q * (refLagrangePoly k q).eval ξ2 := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Finset.mul_sum, sum_refLagrangePoly_eval_eq_one, mul_one]
  have h3 : (∑ q : Fin (k + 1), ∑ p : Fin (k + 1),
      c3 q * glRefWeights k q * diffMatrix1D (glRefNodes k) q p) = 0 :=
    Finset.sum_eq_zero fun q _ ↦ by
      rw [← Finset.mul_sum, sum_diffMatrix1D_glRefNodes_row, mul_zero]
  rw [h1, h2, h3, sub_zero]

/-- Cellwise telescoping sum of mass-weighted positive-velocity upwind fluxes. -/
theorem UniformMesh.sum_mass_mul_upwindPosFluxScalar {nx : ℕ} (m : UniformMesh nx) (k : ℕ)
    (i : Fin nx) (vx : ℝ) (cLeft cCurr : Fin (k + 1) → ℝ) :
    ∑ p : Fin (k + 1), m.dgMassEntry k i p p * m.upwindPosFluxScalar k vx p cLeft cCurr =
      -max vx 0 *
        (∑ q : Fin (k + 1), cCurr q * (refLagrangePoly k q).eval (1 / 2) -
          ∑ q : Fin (k + 1), cLeft q * (refLagrangePoly k q).eval (1 / 2)) := by
  have hterm : ∀ p : Fin (k + 1),
      m.dgMassEntry k i p p * m.upwindPosFluxScalar k vx p cLeft cCurr =
        -max vx 0 * ∑ q : Fin (k + 1),
          (cCurr q * (refLagrangePoly k q).eval (1 / 2) * (refLagrangePoly k p).eval (1 / 2) -
            cLeft q * (refLagrangePoly k q).eval (1 / 2) * (refLagrangePoly k p).eval (-1 / 2) -
            cCurr q * glRefWeights k q * diffMatrix1D (glRefNodes k) q p) := fun p ↦ by
    have hpos : m.meshWidth * glRefWeights k p ≠ 0 :=
      mul_ne_zero m.meshWidth_ne_zero (glRefWeights_ne_zero k p)
    rw [m.dgMassEntry_diag, m.upwindPosFluxScalar_apply, ← mul_assoc, ← mul_assoc, mul_neg,
      mul_one_div, div_self hpos, neg_one_mul, neg_mul]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [sum_weighted_flux_core]

/-- Cellwise telescoping sum of mass-weighted negative-velocity upwind fluxes. -/
theorem UniformMesh.sum_mass_mul_upwindNegFluxScalar {nx : ℕ} (m : UniformMesh nx) (k : ℕ)
    (i : Fin nx) (vx : ℝ) (cCurr cRight : Fin (k + 1) → ℝ) :
    ∑ p : Fin (k + 1), m.dgMassEntry k i p p * m.upwindNegFluxScalar k vx p cCurr cRight =
      -min vx 0 *
        (∑ q : Fin (k + 1), cRight q * (refLagrangePoly k q).eval (-1 / 2) -
          ∑ q : Fin (k + 1), cCurr q * (refLagrangePoly k q).eval (-1 / 2)) := by
  have hterm : ∀ p : Fin (k + 1),
      m.dgMassEntry k i p p * m.upwindNegFluxScalar k vx p cCurr cRight =
        -min vx 0 * ∑ q : Fin (k + 1),
          (cRight q * (refLagrangePoly k q).eval (-1 / 2) * (refLagrangePoly k p).eval (1 / 2) -
            cCurr q * (refLagrangePoly k q).eval (-1 / 2) * (refLagrangePoly k p).eval (-1 / 2) -
            cCurr q * glRefWeights k q * diffMatrix1D (glRefNodes k) q p) := fun p ↦ by
    have hpos : m.meshWidth * glRefWeights k p ≠ 0 :=
      mul_ne_zero m.meshWidth_ne_zero (glRefWeights_ne_zero k p)
    rw [m.dgMassEntry_diag, m.upwindNegFluxScalar_apply, ← mul_assoc, ← mul_assoc, mul_neg,
      mul_one_div, div_self hpos, neg_one_mul, neg_mul]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [sum_weighted_flux_core]

/-- Constant-state preservation: `upwindPosFluxScalar` vanishes on spatially constant states. -/
theorem UniformMesh.upwindPosFluxScalar_const {nx : ℕ} (m : UniformMesh nx) (k : ℕ) (vx : ℝ)
    (p : Fin (k + 1)) (c : ℝ) :
    m.upwindPosFluxScalar k vx p (fun _ ↦ c) (fun _ ↦ c) = 0 := by
  rw [UniformMesh.upwindPosFluxScalar_apply]
  have hsum : ∑ q : Fin (k + 1),
      (c * (refLagrangePoly k q).eval (1 / 2) * (refLagrangePoly k p).eval (1 / 2) -
        c * (refLagrangePoly k q).eval (1 / 2) * (refLagrangePoly k p).eval (-1 / 2) -
        c * glRefWeights k q * diffMatrix1D (glRefNodes k) q p) = 0 := by
    simp_rw [Finset.sum_sub_distrib]
    have h1 : (∑ q : Fin (k + 1),
        c * (refLagrangePoly k q).eval (1 / 2) * (refLagrangePoly k p).eval (1 / 2)) =
        c * (refLagrangePoly k p).eval (1 / 2) := by
      have hf : ∀ q, c * (refLagrangePoly k q).eval (1 / 2) * (refLagrangePoly k p).eval (1 / 2) =
          (c * (refLagrangePoly k p).eval (1 / 2)) * (refLagrangePoly k q).eval (1 / 2) :=
        fun _ ↦ by ring
      simp_rw [hf, ← Finset.mul_sum, sum_refLagrangePoly_eval_eq_one, mul_one]
    have h2 : (∑ q : Fin (k + 1),
        c * (refLagrangePoly k q).eval (1 / 2) * (refLagrangePoly k p).eval (-1 / 2)) =
        c * (refLagrangePoly k p).eval (-1 / 2) := by
      have hf : ∀ q,
          c * (refLagrangePoly k q).eval (1 / 2) * (refLagrangePoly k p).eval (-1 / 2) =
            (c * (refLagrangePoly k p).eval (-1 / 2)) * (refLagrangePoly k q).eval (1 / 2) :=
        fun _ ↦ by ring
      simp_rw [hf, ← Finset.mul_sum, sum_refLagrangePoly_eval_eq_one, mul_one]
    have h3 : (∑ q : Fin (k + 1), c * glRefWeights k q * diffMatrix1D (glRefNodes k) q p) =
        c * ((refLagrangePoly k p).eval (1 / 2) - (refLagrangePoly k p).eval (-1 / 2)) := by
      simp_rw [mul_assoc, ← Finset.mul_sum, diffMatrix1D_apply, ← refLagrangePoly_apply,
        sum_glRefWeights_mul_deriv_eq]
    rw [h1, h2, h3]; ring
  rw [hsum, mul_zero]

/-- Matrix-valued positive-velocity upwind flux operator `ℱ^p_+(C^{i-1}, C^i)`. -/
noncomputable def UniformMesh.nodalUpwindPosFluxCell {nx nv : ℕ} (m : UniformMesh nx) (k : ℕ)
    (vx : Fin nv → ℝ) (p : Fin (k + 1))
    (cLeft cCurr : Fin (k + 1) → Matrix (Fin nv) (Fin nv) ℝ) : Matrix (Fin nv) (Fin nv) ℝ :=
  Matrix.of fun mv ny ↦
    m.upwindPosFluxScalar k (vx mv) p (fun q ↦ cLeft q mv ny) (fun q ↦ cCurr q mv ny)

theorem UniformMesh.nodalUpwindPosFluxCell_def {nx nv : ℕ} (m : UniformMesh nx) (k : ℕ)
    (vx : Fin nv → ℝ) (p : Fin (k + 1)) :
    m.nodalUpwindPosFluxCell k vx p = fun cLeft cCurr ↦ Matrix.of fun mv ny ↦
      m.upwindPosFluxScalar k (vx mv) p (fun q ↦ cLeft q mv ny) (fun q ↦ cCurr q mv ny) := by
  rfl

@[simp, grind =]
theorem UniformMesh.nodalUpwindPosFluxCell_apply {nx nv : ℕ} (m : UniformMesh nx) (k : ℕ)
    (vx : Fin nv → ℝ) (p : Fin (k + 1))
    (cLeft cCurr : Fin (k + 1) → Matrix (Fin nv) (Fin nv) ℝ) (mv ny : Fin nv) :
    m.nodalUpwindPosFluxCell k vx p cLeft cCurr mv ny =
      m.upwindPosFluxScalar k (vx mv) p (fun q ↦ cLeft q mv ny) (fun q ↦ cCurr q mv ny) := by
  rfl

/-- Matrix-valued negative-velocity upwind flux operator `ℱ^p_-(C^i, C^{i+1})`. -/
noncomputable def UniformMesh.nodalUpwindNegFluxCell {nx nv : ℕ} (m : UniformMesh nx) (k : ℕ)
    (vx : Fin nv → ℝ) (p : Fin (k + 1))
    (cCurr cRight : Fin (k + 1) → Matrix (Fin nv) (Fin nv) ℝ) : Matrix (Fin nv) (Fin nv) ℝ :=
  Matrix.of fun mv ny ↦
    m.upwindNegFluxScalar k (vx mv) p (fun q ↦ cCurr q mv ny) (fun q ↦ cRight q mv ny)

theorem UniformMesh.nodalUpwindNegFluxCell_def {nx nv : ℕ} (m : UniformMesh nx) (k : ℕ)
    (vx : Fin nv → ℝ) (p : Fin (k + 1)) :
    m.nodalUpwindNegFluxCell k vx p = fun cCurr cRight ↦ Matrix.of fun mv ny ↦
      m.upwindNegFluxScalar k (vx mv) p (fun q ↦ cCurr q mv ny) (fun q ↦ cRight q mv ny) := by
  rfl

@[simp, grind =]
theorem UniformMesh.nodalUpwindNegFluxCell_apply {nx nv : ℕ} (m : UniformMesh nx) (k : ℕ)
    (vx : Fin nv → ℝ) (p : Fin (k + 1))
    (cCurr cRight : Fin (k + 1) → Matrix (Fin nv) (Fin nv) ℝ) (mv ny : Fin nv) :
    m.nodalUpwindNegFluxCell k vx p cCurr cRight mv ny =
      m.upwindNegFluxScalar k (vx mv) p (fun q ↦ cCurr q mv ny) (fun q ↦ cRight q mv ny) := by
  rfl

/-- Periodic-grid matrix-valued positive-velocity upwind flux operator `ℱ^p_+` at cell `i`. -/
noncomputable def UniformMesh.nodalUpwindPosFlux {nx nv : ℕ} (m : UniformMesh nx) (k : ℕ)
    (vx : Fin nv → ℝ) (p : Fin (k + 1)) (i : Fin nx)
    (C : Fin nx → Fin (k + 1) → Matrix (Fin nv) (Fin nv) ℝ) : Matrix (Fin nv) (Fin nv) ℝ :=
  m.nodalUpwindPosFluxCell k vx p (C (m.prevCell i)) (C i)

theorem UniformMesh.nodalUpwindPosFlux_def {nx nv : ℕ} (m : UniformMesh nx) (k : ℕ)
    (vx : Fin nv → ℝ) (p : Fin (k + 1)) (i : Fin nx) :
    m.nodalUpwindPosFlux k vx p i = fun C ↦
      m.nodalUpwindPosFluxCell k vx p (C (m.prevCell i)) (C i) := by rfl

@[simp, grind =]
theorem UniformMesh.nodalUpwindPosFlux_apply {nx nv : ℕ} (m : UniformMesh nx) (k : ℕ)
    (vx : Fin nv → ℝ) (p : Fin (k + 1)) (i : Fin nx)
    (C : Fin nx → Fin (k + 1) → Matrix (Fin nv) (Fin nv) ℝ) (mv ny : Fin nv) :
    m.nodalUpwindPosFlux k vx p i C mv ny =
      m.upwindPosFluxScalar k (vx mv) p (fun q ↦ C (m.prevCell i) q mv ny)
        (fun q ↦ C i q mv ny) := by rfl

/-- Periodic-grid matrix-valued negative-velocity upwind flux operator `ℱ^p_-` at cell `i`. -/
noncomputable def UniformMesh.nodalUpwindNegFlux {nx nv : ℕ} (m : UniformMesh nx) (k : ℕ)
    (vx : Fin nv → ℝ) (p : Fin (k + 1)) (i : Fin nx)
    (C : Fin nx → Fin (k + 1) → Matrix (Fin nv) (Fin nv) ℝ) : Matrix (Fin nv) (Fin nv) ℝ :=
  m.nodalUpwindNegFluxCell k vx p (C i) (C (m.nextCell i))

theorem UniformMesh.nodalUpwindNegFlux_def {nx nv : ℕ} (m : UniformMesh nx) (k : ℕ)
    (vx : Fin nv → ℝ) (p : Fin (k + 1)) (i : Fin nx) :
    m.nodalUpwindNegFlux k vx p i = fun C ↦
      m.nodalUpwindNegFluxCell k vx p (C i) (C (m.nextCell i)) := by rfl

@[simp, grind =]
theorem UniformMesh.nodalUpwindNegFlux_apply {nx nv : ℕ} (m : UniformMesh nx) (k : ℕ)
    (vx : Fin nv → ℝ) (p : Fin (k + 1)) (i : Fin nx)
    (C : Fin nx → Fin (k + 1) → Matrix (Fin nv) (Fin nv) ℝ) (mv ny : Fin nv) :
    m.nodalUpwindNegFlux k vx p i C mv ny =
      m.upwindNegFluxScalar k (vx mv) p (fun q ↦ C i q mv ny)
        (fun q ↦ C (m.nextCell i) q mv ny) := by rfl

/-- **Discrete spatial mass conservation**: summing the mass-weighted matrix-valued upwind flux
over all periodic cells and quadrature nodes gives zero. -/
theorem UniformMesh.sum_mass_smul_nodalUpwindFlux_periodic {nx nv : ℕ} (m : UniformMesh nx)
    (k : ℕ) (vx : Fin nv → ℝ) (C : Fin nx → Fin (k + 1) → Matrix (Fin nv) (Fin nv) ℝ) :
    ∑ i : Fin nx, ∑ p : Fin (k + 1),
        m.dgMassEntry k i p p •
          (m.nodalUpwindPosFlux k vx p i C + m.nodalUpwindNegFlux k vx p i C) = 0 := by
  have hnx : NeZero nx := ⟨m.hnx.ne'⟩
  ext mv ny
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    Matrix.zero_apply, UniformMesh.nodalUpwindPosFlux_apply,
    UniformMesh.nodalUpwindNegFlux_apply, mul_add, Finset.sum_add_distrib]
  simp_rw [m.sum_mass_mul_upwindPosFluxScalar, m.sum_mass_mul_upwindNegFluxScalar,
    m.prevCell_eq_sub_one, m.nextCell_eq_add_one]
  have hshiftPrev :
      (∑ i : Fin nx, ∑ q : Fin (k + 1), C (i - 1) q mv ny * (refLagrangePoly k q).eval (1 / 2)) =
        ∑ i : Fin nx, ∑ q : Fin (k + 1), C i q mv ny * (refLagrangePoly k q).eval (1 / 2) :=
    Equiv.sum_comp (Equiv.subRight (1 : Fin nx))
      (fun i ↦ ∑ q : Fin (k + 1), C i q mv ny * (refLagrangePoly k q).eval (1 / 2))
  have hshiftNext :
      (∑ i : Fin nx, ∑ q : Fin (k + 1),
          C (i + 1) q mv ny * (refLagrangePoly k q).eval (-1 / 2)) =
        ∑ i : Fin nx, ∑ q : Fin (k + 1), C i q mv ny * (refLagrangePoly k q).eval (-1 / 2) :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin nx))
      (fun i ↦ ∑ q : Fin (k + 1), C i q mv ny * (refLagrangePoly k q).eval (-1 / 2))
  simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib, hshiftPrev, hshiftNext, sub_self, mul_zero,
    add_zero]

/-- Gauss–Legendre quadrature evaluation of the BGK collision inner product on cell `I_i`. -/
noncomputable def UniformMesh.collisionQuadratureInner {nx : ℕ} (m : UniformMesh nx) (k : ℕ)
    (i : Fin nx) (p : Fin (k + 1)) (ε M : ℝ → ℝ) (c : Fin (k + 1) → ℝ) : ℝ :=
  m.meshWidth * ∑ q : Fin (k + 1), glRefWeights k q *
    (((M (m.cellNodes k i q) - (m.dgCellPoly k i c).eval (m.cellNodes k i q)) /
      ε (m.cellNodes k i q)) * (m.cellLagrangePoly k i p).eval (m.cellNodes k i q))

theorem UniformMesh.collisionQuadratureInner_def {nx : ℕ} (m : UniformMesh nx) (k : ℕ)
    (i : Fin nx) (p : Fin (k + 1)) :
    m.collisionQuadratureInner k i p = fun ε M c ↦
      m.meshWidth * ∑ q : Fin (k + 1), glRefWeights k q *
        (((M (m.cellNodes k i q) - (m.dgCellPoly k i c).eval (m.cellNodes k i q)) /
          ε (m.cellNodes k i q)) * (m.cellLagrangePoly k i p).eval (m.cellNodes k i q)) := by
  rfl

@[simp, grind =]
theorem UniformMesh.collisionQuadratureInner_apply {nx : ℕ} (m : UniformMesh nx) (k : ℕ)
    (i : Fin nx) (p : Fin (k + 1)) (ε M : ℝ → ℝ) (c : Fin (k + 1) → ℝ) :
    m.collisionQuadratureInner k i p ε M c =
      m.meshWidth * ∑ q : Fin (k + 1), glRefWeights k q *
        (((M (m.cellNodes k i q) - (m.dgCellPoly k i c).eval (m.cellNodes k i q)) /
          ε (m.cellNodes k i q)) * (m.cellLagrangePoly k i p).eval (m.cellNodes k i q)) := by
  rfl

/-- **Quadrature collision identity**: `collisionQuadratureInner` simplifies to
`(h_x * w_p / ε(x^i_p)) * (M(x^i_p) - c_p)`. -/
theorem UniformMesh.collisionQuadratureInner_eq {nx : ℕ} (m : UniformMesh nx) (k : ℕ)
    (i : Fin nx) (p : Fin (k + 1)) (ε M : ℝ → ℝ) (c : Fin (k + 1) → ℝ) :
    m.collisionQuadratureInner k i p ε M c =
      (m.meshWidth * glRefWeights k p / ε (m.cellNodes k i p)) *
        (M (m.cellNodes k i p) - c p) := by
  rw [UniformMesh.collisionQuadratureInner_apply]
  have hterm : ∀ q : Fin (k + 1), glRefWeights k q *
      (((M (m.cellNodes k i q) - (m.dgCellPoly k i c).eval (m.cellNodes k i q)) /
        ε (m.cellNodes k i q)) * (m.cellLagrangePoly k i p).eval (m.cellNodes k i q)) =
      if q = p then glRefWeights k p * ((M (m.cellNodes k i p) - c p) / ε (m.cellNodes k i p))
      else 0 := fun q ↦ by
    rw [m.cellLagrangePoly_eval_node]
    by_cases hq : p = q
    · subst hq; simp only [ite_true, m.dgCellPoly_eval_node]; ring
    · simp only [hq, Ne.symm hq, ite_false]; ring
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- Exactness of `collisionQuadratureInner` when the collision integrand agrees on `I_i` with a
polynomial of degree at most `k + 1`. -/
theorem UniformMesh.collisionInner_eq_of_poly {nx : ℕ} (m : UniformMesh nx) (k : ℕ) (i : Fin nx)
    (p : Fin (k + 1)) (ε M : ℝ → ℝ) (c : Fin (k + 1) → ℝ) {P : ℝ[X]}
    (hP : P.natDegree ≤ k + 1)
    (hEq : ∀ x ∈ Set.Icc (m.cellLeft i) (m.cellRight i),
      (M x - (m.dgCellPoly k i c).eval x) / ε x = P.eval x) :
    m.collisionQuadratureInner k i p ε M c =
      ∫ x in (m.cellLeft i)..(m.cellRight i),
        ((M x - (m.dgCellPoly k i c).eval x) / ε x) * (m.cellLagrangePoly k i p).eval x := by
  let prodPoly : ℝ[X] := P * m.cellLagrangePoly k i p
  have hdeg : prodPoly.natDegree ≤ 2 * k + 1 := by
    have hp := m.natDegree_cellLagrangePoly_le k i p
    exact (Polynomial.natDegree_mul_le).trans (by omega)
  have hex := m.cellQuadrature_exact k i hdeg
  have hprod : ∀ x : ℝ, prodPoly.eval x = P.eval x * (m.cellLagrangePoly k i p).eval x :=
    fun x ↦ by simp only [prodPoly, Polynomial.eval_mul]
  simp_rw [hprod] at hex
  have hquad : m.collisionQuadratureInner k i p ε M c =
      m.meshWidth * ∑ q : Fin (k + 1), glRefWeights k q *
        (P.eval (m.cellNodes k i q) * (m.cellLagrangePoly k i p).eval (m.cellNodes k i q)) := by
    rw [UniformMesh.collisionQuadratureInner_apply]
    congr 1
    exact Finset.sum_congr rfl fun q _ ↦ by rw [hEq _ (m.cellNodes_mem_Icc k i q)]
  rw [hquad, hex]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le (m.cellLeft_le_cellRight i)] at hx
  rw [hEq x hx]

end WeakFormAndFluxes

/-! ### 4. Non-Vacuity Witness (NDG2 on `[0, 2π]` with `nx = 4`) -/

section Witness

/-- Concrete 4-element uniform mesh on `[0, 2 * π]` for NDG2 (`k = 1`). -/
noncomputable def ndg2WitnessMesh : UniformMesh 4 where
  a := 0
  b := 2 * Real.pi
  hab := mul_pos two_pos Real.pi_pos
  hnx := by norm_num

@[simp, grind =] theorem ndg2WitnessMesh_a : ndg2WitnessMesh.a = 0 := by rfl
@[simp, grind =] theorem ndg2WitnessMesh_b : ndg2WitnessMesh.b = 2 * Real.pi := by rfl

/-- Cell width `π / 2` of `ndg2WitnessMesh`. -/
@[grind =]
theorem ndg2WitnessMesh_meshWidth : ndg2WitnessMesh.meshWidth = Real.pi / 2 := by
  simp [ndg2WitnessMesh, UniformMesh.meshWidth_apply]; ring

/-- Non-vacuity verification for NDG2 (`k = 1`) on `ndg2WitnessMesh`. -/
theorem ndg2WitnessMesh_sound :
    ndg2WitnessMesh.meshWidth = Real.pi / 2 ∧
      ndg2WitnessMesh.cellLeft 0 = 0 ∧
      ndg2WitnessMesh.cellRight 0 = Real.pi / 2 ∧
      glRefNodes 1 0 = -1 / (2 * Real.sqrt 3) ∧
      glRefNodes 1 1 = 1 / (2 * Real.sqrt 3) ∧
      glRefWeights 1 0 = 1 / 2 ∧
      glRefWeights 1 1 = 1 / 2 ∧
      ndg2WitnessMesh.dgMassEntry 1 0 0 0 = Real.pi / 4 ∧
      ndg2WitnessMesh.dgMassEntry 1 0 0 1 = 0 ∧
      (ndg2WitnessMesh.dgCellPoly 1 0 ![1, 3]).eval (ndg2WitnessMesh.cellNodes 1 0 1) = 3 ∧
      ndg2WitnessMesh.collisionQuadratureInner 1 0 1 (fun _ ↦ 1 / 2) (fun _ ↦ 5) ![1, 3] =
        Real.pi ∧
      ndg2WitnessMesh.upwindPosFluxScalar 1 2 0 ![1, 1] ![1, 1] = 0 := by
  have hw : ndg2WitnessMesh.meshWidth = Real.pi / 2 := by
    simp [ndg2WitnessMesh, UniformMesh.meshWidth_apply]; ring
  have hL : ndg2WitnessMesh.cellLeft 0 = 0 := by
    simp [ndg2WitnessMesh, UniformMesh.cellLeft_apply]
  have hR : ndg2WitnessMesh.cellRight 0 = Real.pi / 2 := by
    rw [UniformMesh.cellRight_apply, hw]; simp [ndg2WitnessMesh]
  have hxi0 : glRefNodes 1 0 = -1 / (2 * Real.sqrt 3) := by
    rw [glRefNodes_apply, Quadrature.gaussLegendreUnitNodes_one_zero]
    have hsqrt : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hsqrt]; ring
  have hxi1 : glRefNodes 1 1 = 1 / (2 * Real.sqrt 3) := by
    rw [glRefNodes_apply, Quadrature.gaussLegendreUnitNodes_one_one]
    have hsqrt : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hsqrt]; ring
  have hw0 : glRefWeights 1 0 = 1 / 2 := Quadrature.gaussLegendreUnitRule_one_weights_zero
  have hw1 : glRefWeights 1 1 = 1 / 2 := Quadrature.gaussLegendreUnitRule_one_weights_one
  refine ⟨hw, hL, hR, hxi0, hxi1, hw0, hw1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ndg2WitnessMesh.dgMassEntry_diag, hw, hw0]; ring
  · rw [ndg2WitnessMesh.dgMassEntry_eq_ite, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
  · rw [ndg2WitnessMesh.dgCellPoly_eval_node]; norm_num
  · rw [ndg2WitnessMesh.collisionQuadratureInner_eq, hw, hw1]; norm_num
  · exact ndg2WitnessMesh.upwindPosFluxScalar_const 1 2 0 1

end Witness

end Papers.arxiv_2508_16564
