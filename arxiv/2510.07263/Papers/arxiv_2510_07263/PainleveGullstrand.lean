module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bijan Bagchi, Sauvik Sen,
   "Painlevé-Gullstrand coordinates for Kiselev black holes", arXiv:2510.07263,
   https://arxiv.org/abs/2510.07263. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Bijan Bagchi and Sauvik Sen, "Painlevé-Gullstrand coordinates for Kiselev black holes",
arXiv:2510.07263v2, https://arxiv.org/abs/2510.07263
(J. Theor. Exp. Appl. Phys. 2(3), 01-14, 2026).
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, theorems, and proofs translated and formalized in Lean 4;
no endorsement by or affiliation with the original authors or copyright holders is implied.
See README.md.
-/

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.PseudoRiemannian.EddingtonFinkelstein
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.LocalIsometry
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.Signature

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm

/-!
# Modified Painlevé–Gullstrand ADM Geometry and Charged Kiselev Lapse

Formalization of Section 1, the introductory metric setup of Section 2, and the horizon-regularity
results of Section 4 of Bijan Bagchi and Sauvik Sen, *"Painlevé-Gullstrand coordinates for Kiselev
black holes"* (`arXiv:2510.07263v2`):

- General 4D Arnowitt–Deser–Misner (ADM) coordinate matrix (`admMetric`), bilinear form, and
  quadratic form.
- Spherically symmetric ADM / acoustic-like Painlevé–Gullstrand metric (`pgADMMetric`) and its
  identification with `admMetric` under inward radial shift `Nshift = ![-v, 0, 0]`.
- Time-shift coordinate transformation `dt ↦ d\bar{t} - g(r) dr` (`pgTimeShiftMatrix`,
  `pgTimeShiftMap`), diagonalization criterion `g = α_{rr} v / (𝒩^2 - v^2 α_{rr})`, static
  diagonal metric recovery for `α_{rr} = 1 / 𝒩^2` (`pgMetric`, `staticSphereMetric`), and
  conventional Painlevé–Gullstrand reduction `𝒩 = 1`.
- Horizon regularity (`det g_PG = -r^4 sin^2 θ` and explicit inverse `pgMetricInv` independent of
  horizons `f = 0`), explicit orthonormal Lorentz frame `pgLorentzFrame` of signature `(1, 3)`
  (and `(3, 1)` under sign reversal), smooth Lorentzian manifold metrics `pgSpacetimeMetric` and
  `pgSpacetimeMetricNeg` (`IsLorentzianMetric 3`), and local isometry induced by `pgTimeShiftMap`.
- General charged Kiselev lapse function `kiselevLapse` with standard limits and a concrete
  horizon-crossing `kiselevPGSpacetimeMetricNeg` witness on `Lorentzian.efExteriorDomain`.

All declarations live strictly inside `namespace Papers.«arxiv-2510.07263»`, built on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean axioms.
-/

@[expose] public section

noncomputable section

open Bundle FiberBundle Lorentzian Set TauCeti.Manifold TopologicalSpace
open scoped BigOperators ContDiff Manifold Matrix Topology

namespace Papers.arxiv_2510_07263

private theorem forall_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := fun i ↦ by fin_cases i <;> assumption

/-! ### 1. General 4D ADM Metric -/

section ADMMetric

/-- General 4D ADM metric matrix with lapse `N`, spatial shift `Nshift : Fin 3 → ℝ`, and spatial
metric `α : Matrix (Fin 3) (Fin 3) ℝ`, representing
`(N^2 - α(Nshift, Nshift)) dt^2 - 2 α_{ik} N^k dt dx^i - α_{ik} dx^i dx^k`. -/
def admMetric (N : ℝ) (Nshift : Fin 3 → ℝ) (α : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases
      (Fin.cases (N ^ 2 - ∑ a : Fin 3, ∑ b : Fin 3, α a b * Nshift a * Nshift b)
        (fun b ↦ -(∑ k : Fin 3, α b k * Nshift k)) j)
      (fun a ↦ Fin.cases (-(∑ k : Fin 3, α a k * Nshift k)) (fun b ↦ -α a b) j)
      i

theorem admMetric_def (N : ℝ) (Nshift : Fin 3 → ℝ) (α : Matrix (Fin 3) (Fin 3) ℝ) :
    admMetric N Nshift α = Matrix.of fun i j ↦
      Fin.cases
        (Fin.cases (N ^ 2 - ∑ a : Fin 3, ∑ b : Fin 3, α a b * Nshift a * Nshift b)
          (fun b ↦ -(∑ k : Fin 3, α b k * Nshift k)) j)
        (fun a ↦ Fin.cases (-(∑ k : Fin 3, α a k * Nshift k)) (fun b ↦ -α a b) j)
        i := rfl

@[simp, grind =]
theorem admMetric_zero_zero (N : ℝ) (Nshift : Fin 3 → ℝ) (α : Matrix (Fin 3) (Fin 3) ℝ) :
    admMetric N Nshift α 0 0 =
      N ^ 2 - ∑ a : Fin 3, ∑ b : Fin 3, α a b * Nshift a * Nshift b := rfl

@[simp, grind =]
theorem admMetric_zero_succ (N : ℝ) (Nshift : Fin 3 → ℝ) (α : Matrix (Fin 3) (Fin 3) ℝ)
    (i : Fin 3) :
    admMetric N Nshift α 0 i.succ = -(∑ k : Fin 3, α i k * Nshift k) := rfl

@[simp, grind =]
theorem admMetric_succ_zero (N : ℝ) (Nshift : Fin 3 → ℝ) (α : Matrix (Fin 3) (Fin 3) ℝ)
    (i : Fin 3) :
    admMetric N Nshift α i.succ 0 = -(∑ k : Fin 3, α i k * Nshift k) := rfl

@[simp, grind =]
theorem admMetric_succ_succ (N : ℝ) (Nshift : Fin 3 → ℝ) (α : Matrix (Fin 3) (Fin 3) ℝ)
    (i j : Fin 3) :
    admMetric N Nshift α i.succ j.succ = -α i j := rfl

/-- The 4D ADM metric matrix is symmetric if and only if its spatial block `α` is symmetric. -/
theorem isSymm_admMetric_iff (N : ℝ) (Nshift : Fin 3 → ℝ) (α : Matrix (Fin 3) (Fin 3) ℝ) :
    (admMetric N Nshift α).IsSymm ↔ α.IsSymm := by
  constructor
  · intro h
    ext i j
    have hij := congrFun (congrFun h j.succ) i.succ
    simp only [Matrix.transpose_apply, admMetric_succ_succ, neg_inj] at hij
    exact hij.symm
  · intro h
    ext i j
    refine Fin.cases ?_ (fun a ↦ ?_) i <;> refine Fin.cases ?_ (fun b ↦ ?_) j
    · rfl
    · simp [Matrix.transpose_apply]
    · simp [Matrix.transpose_apply]
    · have hab := congrFun (congrFun h a) b
      simp only [Matrix.transpose_apply, admMetric_succ_succ] at hab ⊢
      rw [hab]

/-- Symmetry of `admMetric` when the spatial metric `α` is symmetric. -/
theorem isSymm_admMetric (N : ℝ) (Nshift : Fin 3 → ℝ) {α : Matrix (Fin 3) (Fin 3) ℝ}
    (hα : α.IsSymm) : (admMetric N Nshift α).IsSymm :=
  (isSymm_admMetric_iff N Nshift α).mpr hα

/-- Bilinear form attached to the 4D ADM metric `admMetric`. -/
def admBilinForm (N : ℝ) (Nshift : Fin 3 → ℝ) (α : Matrix (Fin 3) (Fin 3) ℝ) :
    LinearMap.BilinForm ℝ (Fin 4 → ℝ) :=
  Matrix.toBilin' (admMetric N Nshift α)

theorem admBilinForm_def (N : ℝ) (Nshift : Fin 3 → ℝ) (α : Matrix (Fin 3) (Fin 3) ℝ) :
    admBilinForm N Nshift α = Matrix.toBilin' (admMetric N Nshift α) := rfl

@[simp, grind =]
theorem admBilinForm_apply (N : ℝ) (Nshift : Fin 3 → ℝ) (α : Matrix (Fin 3) (Fin 3) ℝ)
    (u w : Fin 4 → ℝ) :
    admBilinForm N Nshift α u w = u ⬝ᵥ (admMetric N Nshift α *ᵥ w) :=
  Matrix.toBilin'_apply' (admMetric N Nshift α) u w

/-- Quadratic form attached to the 4D ADM metric `admMetric`. -/
def admQuadraticForm (N : ℝ) (Nshift : Fin 3 → ℝ) (α : Matrix (Fin 3) (Fin 3) ℝ) :
    QuadraticForm ℝ (Fin 4 → ℝ) :=
  (admMetric N Nshift α).toQuadraticForm'

theorem admQuadraticForm_def (N : ℝ) (Nshift : Fin 3 → ℝ) (α : Matrix (Fin 3) (Fin 3) ℝ) :
    admQuadraticForm N Nshift α = (admMetric N Nshift α).toQuadraticForm' := rfl

@[simp, grind =]
theorem admQuadraticForm_apply (N : ℝ) (Nshift : Fin 3 → ℝ) (α : Matrix (Fin 3) (Fin 3) ℝ)
    (u : Fin 4 → ℝ) :
    admQuadraticForm N Nshift α u = u ⬝ᵥ (admMetric N Nshift α *ᵥ u) :=
  Matrix.toQuadraticForm'_apply (admMetric N Nshift α) u

/-- Explicit ADM line-element expansion of `admQuadraticForm`:
`(N^2 - α(Nshift, Nshift)) dt^2 - 2 α(dx, Nshift) dt - α(dx, dx)`. -/
theorem admQuadraticForm_eq (N : ℝ) (Nshift : Fin 3 → ℝ) (α : Matrix (Fin 3) (Fin 3) ℝ)
    (u : Fin 4 → ℝ) :
    admQuadraticForm N Nshift α u =
      (N ^ 2 - α.toBilin' Nshift Nshift) * u 0 ^ 2 -
        2 * α.toBilin' (Fin.tail u) Nshift * u 0 -
        α.toBilin' (Fin.tail u) (Fin.tail u) := by
  rw [admQuadraticForm_apply]
  have h1 : (1 : Fin 4) = Fin.succ 0 := rfl
  have h2 : (2 : Fin 4) = Fin.succ 1 := rfl
  have h3 : (3 : Fin 4) = Fin.succ 2 := rfl
  simp only [Matrix.toBilin'_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_four,
    Fin.sum_univ_three, Fin.tail]
  rw [h1, h2, h3]
  simp only [admMetric_zero_zero, admMetric_zero_succ, admMetric_succ_zero, admMetric_succ_succ,
    Fin.sum_univ_three]
  ring

end ADMMetric

/-! ### 2. Spherically Symmetric ADM / Painlevé–Gullstrand Metric -/

section SphericalADM

/-- Spherically symmetric ADM / acoustic-like Painlevé–Gullstrand metric matrix representing
`N^2 dt^2 - αrr (dr - v dt)^2 - r^2 dθ^2 - r^2 sin^2 θ dφ^2`. -/
def pgADMMetric (N v αrr r θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![N ^ 2 - αrr * v ^ 2, αrr * v, 0, 0],
      ![αrr * v, -αrr, 0, 0],
      ![0, 0, -r ^ 2, 0],
      ![0, 0, 0, -(r ^ 2 * Real.sin θ ^ 2)]]

theorem pgADMMetric_def (N v αrr r θ : ℝ) :
    pgADMMetric N v αrr r θ =
      Matrix.of
        ![![N ^ 2 - αrr * v ^ 2, αrr * v, 0, 0],
          ![αrr * v, -αrr, 0, 0],
          ![0, 0, -r ^ 2, 0],
          ![0, 0, 0, -(r ^ 2 * Real.sin θ ^ 2)]] := rfl

@[simp, grind =]
theorem pgADMMetric_00 (N v αrr r θ : ℝ) :
    pgADMMetric N v αrr r θ 0 0 = N ^ 2 - αrr * v ^ 2 := rfl

@[simp, grind =]
theorem pgADMMetric_01 (N v αrr r θ : ℝ) :
    pgADMMetric N v αrr r θ 0 1 = αrr * v := rfl

@[simp, grind =]
theorem pgADMMetric_10 (N v αrr r θ : ℝ) :
    pgADMMetric N v αrr r θ 1 0 = αrr * v := rfl

@[simp, grind =]
theorem pgADMMetric_11 (N v αrr r θ : ℝ) :
    pgADMMetric N v αrr r θ 1 1 = -αrr := rfl

@[simp, grind =]
theorem pgADMMetric_22 (N v αrr r θ : ℝ) :
    pgADMMetric N v αrr r θ 2 2 = -r ^ 2 := rfl

@[simp, grind =]
theorem pgADMMetric_33 (N v αrr r θ : ℝ) :
    pgADMMetric N v αrr r θ 3 3 = -(r ^ 2 * Real.sin θ ^ 2) := rfl

theorem isSymm_pgADMMetric (N v αrr r θ : ℝ) : (pgADMMetric N v αrr r θ).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Bilinear form attached to `pgADMMetric`. -/
def pgADMBilinForm (N v αrr r θ : ℝ) : LinearMap.BilinForm ℝ (Fin 4 → ℝ) :=
  Matrix.toBilin' (pgADMMetric N v αrr r θ)

theorem pgADMBilinForm_def (N v αrr r θ : ℝ) :
    pgADMBilinForm N v αrr r θ = Matrix.toBilin' (pgADMMetric N v αrr r θ) := rfl

@[simp, grind =]
theorem pgADMBilinForm_apply (N v αrr r θ : ℝ) (u w : Fin 4 → ℝ) :
    pgADMBilinForm N v αrr r θ u w = u ⬝ᵥ (pgADMMetric N v αrr r θ *ᵥ w) :=
  Matrix.toBilin'_apply' (pgADMMetric N v αrr r θ) u w

/-- Quadratic form attached to `pgADMMetric`. -/
def pgADMQuadraticForm (N v αrr r θ : ℝ) : QuadraticForm ℝ (Fin 4 → ℝ) :=
  (pgADMMetric N v αrr r θ).toQuadraticForm'

theorem pgADMQuadraticForm_def (N v αrr r θ : ℝ) :
    pgADMQuadraticForm N v αrr r θ = (pgADMMetric N v αrr r θ).toQuadraticForm' := rfl

@[simp, grind =]
theorem pgADMQuadraticForm_apply (N v αrr r θ : ℝ) (u : Fin 4 → ℝ) :
    pgADMQuadraticForm N v αrr r θ u = u ⬝ᵥ (pgADMMetric N v αrr r θ *ᵥ u) :=
  Matrix.toQuadraticForm'_apply (pgADMMetric N v αrr r θ) u

/-- Identification of `pgADMMetric N v αrr r θ` with `admMetric` for diagonal spatial metric
`diag(αrr, r^2, r^2 sin^2 θ)` and inward radial shift `Nshift = ![-v, 0, 0]` (reconciling
`-2 α_{ik} N^k dt dx^i` in `admMetric` with `-(dr - v dt)^2`). -/
theorem pgADMMetric_eq_admMetric (N v αrr r θ : ℝ) :
    pgADMMetric N v αrr r θ =
      admMetric N ![-v, 0, 0] (Matrix.diagonal ![αrr, r ^ 2, r ^ 2 * Real.sin θ ^ 2]) := by
  have h1 : (1 : Fin 4) = Fin.succ 0 := rfl
  have h2 : (2 : Fin 4) = Fin.succ 1 := rfl
  have h3 : (3 : Fin 4) = Fin.succ 2 := rfl
  ext i j
  revert i j
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    simp only [pgADMMetric_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;>
    (try rw [h1]) <;> (try rw [h2]) <;> (try rw [h3]) <;>
    simp only [admMetric_zero_zero, admMetric_zero_succ, admMetric_succ_zero, admMetric_succ_succ,
      Matrix.diagonal_apply, Fin.sum_univ_three, Fin.isValue, Fin.ext_iff, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;>
    norm_num [Fin.val_zero, Fin.val_one, Fin.val_two]; ring

/-- Exact acoustic quadratic-form identity
`N^2 dt^2 - αrr (dr - v dt)^2 - r^2 (dθ^2 + sin^2 θ dφ^2)`. -/
theorem pgADMQuadraticForm_eq (N v αrr r θ : ℝ) (u : Fin 4 → ℝ) :
    pgADMQuadraticForm N v αrr r θ u =
      N ^ 2 * u 0 ^ 2 - αrr * (u 1 - v * u 0) ^ 2 -
        r ^ 2 * (u 2 ^ 2 + Real.sin θ ^ 2 * u 3 ^ 2) := by
  rw [pgADMQuadraticForm_apply]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, pgADMMetric_def, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

end SphericalADM

/-! ### 3. Time-Shift Transformation and Static Diagonal Recovery -/

section TimeShiftAndStaticRecovery

/-- Jacobian matrix of the time-shift coordinate transformation `t = \bar{t} - G(r)` with
`G'(r) = g`. -/
def pgTimeShiftMatrix (g : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, -g, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem pgTimeShiftMatrix_def (g : ℝ) :
    pgTimeShiftMatrix g =
      Matrix.of ![![1, -g, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] := rfl

theorem pgTimeShiftMatrix_zero : pgTimeShiftMatrix 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pgTimeShiftMatrix_def]

theorem pgTimeShiftMatrix_mul (g₁ g₂ : ℝ) :
    pgTimeShiftMatrix g₁ * pgTimeShiftMatrix g₂ = pgTimeShiftMatrix (g₁ + g₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pgTimeShiftMatrix_def, Matrix.mul_apply, Fin.sum_univ_four]

theorem pgTimeShiftMatrix_mul_neg (g : ℝ) :
    pgTimeShiftMatrix g * pgTimeShiftMatrix (-g) = 1 := by
  rw [pgTimeShiftMatrix_mul, add_neg_cancel, pgTimeShiftMatrix_zero]

theorem pgTimeShiftMatrix_neg_mul (g : ℝ) :
    pgTimeShiftMatrix (-g) * pgTimeShiftMatrix g = 1 := by
  rw [pgTimeShiftMatrix_mul, neg_add_cancel, pgTimeShiftMatrix_zero]

theorem det_pgTimeShiftMatrix (g : ℝ) : (pgTimeShiftMatrix g).det = 1 := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
    Matrix.submatrix_apply, Matrix.det_fin_zero, pgTimeShiftMatrix_def, Matrix.of_apply,
    Fin.succAbove, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  norm_num [Fin.val_zero, Fin.val_one, Fin.val_two]

/-- Coordinate map `(\bar{t}, r, θ, φ) ↦ (\bar{t} - G(r), r, θ, φ)` implementing
`dt = d\bar{t} - G'(r) dr`. -/
def pgTimeShiftMap (G : ℝ → ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![x 0 - G (x 1), x 1, x 2, x 3]

theorem pgTimeShiftMap_def (G : ℝ → ℝ) (x : Fin 4 → ℝ) :
    pgTimeShiftMap G x = ![x 0 - G (x 1), x 1, x 2, x 3] := rfl

@[simp, grind =]
theorem pgTimeShiftMap_zero (G : ℝ → ℝ) (x : Fin 4 → ℝ) :
    pgTimeShiftMap G x 0 = x 0 - G (x 1) := rfl

@[simp, grind =]
theorem pgTimeShiftMap_one (G : ℝ → ℝ) (x : Fin 4 → ℝ) :
    pgTimeShiftMap G x 1 = x 1 := rfl

@[simp, grind =]
theorem pgTimeShiftMap_two (G : ℝ → ℝ) (x : Fin 4 → ℝ) :
    pgTimeShiftMap G x 2 = x 2 := rfl

@[simp, grind =]
theorem pgTimeShiftMap_three (G : ℝ → ℝ) (x : Fin 4 → ℝ) :
    pgTimeShiftMap G x 3 = x 3 := rfl

/-- Fréchet derivative of `pgTimeShiftMap G` at `x` whenever `G` has derivative `g'` at `x 1`. -/
theorem hasFDerivAt_pgTimeShiftMap {G : ℝ → ℝ} {g' : ℝ} {x : Fin 4 → ℝ}
    (hG : HasDerivAt G g' (x 1)) :
    HasFDerivAt (pgTimeShiftMap G)
      (pgTimeShiftMatrix g').toLin'.toContinuousLinearMap x := by
  let p0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) (0 : Fin 4)
  let p1 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) (1 : Fin 4)
  let p2 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) (2 : Fin 4)
  let p3 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) (3 : Fin 4)
  let L : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) := ContinuousLinearMap.pi ![p0 - g' • p1, p1, p2, p3]
  have hLeq : L = (pgTimeShiftMatrix g').toLin'.toContinuousLinearMap := by
    ext v i
    revert i
    refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      simp only [L, p0, p1, p2, p3, ContinuousLinearMap.pi_apply, sub_apply, smul_apply,
        ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap', pgTimeShiftMatrix_def,
        Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul] <;>
      ring
  rw [← hLeq, hasFDerivAt_pi]
  refine forall_fin4 ?_ ?_ ?_ ?_
  · change HasFDerivAt (fun y : Fin 4 → ℝ ↦ pgTimeShiftMap G y 0) (p0 - g' • p1) x
    have hsub := p0.hasFDerivAt.sub (hG.comp_hasFDerivAt x p1.hasFDerivAt)
    have heq : p0 - p1.smulRight g' = p0 - g' • p1 := by
      ext v
      simp only [sub_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, p0, p1]
      ring
    exact heq ▸ hsub
  · exact p1.hasFDerivAt
  · exact p2.hasFDerivAt
  · exact p3.hasFDerivAt

/-- Exact off-diagonal `(0, 1)` entry of the time-shifted ADM pullback metric. -/
theorem pgTimeShift_pullback_01 (N v αrr r θ g : ℝ) :
    ((pgTimeShiftMatrix g)ᵀ * pgADMMetric N v αrr r θ * pgTimeShiftMatrix g) 0 1 =
      αrr * v - g * (N ^ 2 - v ^ 2 * αrr) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, pgTimeShiftMatrix_def, pgADMMetric_def,
    Matrix.of_apply, Fin.sum_univ_four]
  norm_num; ring

/-- Cross-term cancellation criterion: the `(0, 1)` cross term vanishes if and only if
`g * (N^2 - v^2 αrr) = αrr * v`. -/
theorem pgTimeShift_cross_eq_zero_iff (N v αrr r θ g : ℝ) :
    ((pgTimeShiftMatrix g)ᵀ * pgADMMetric N v αrr r θ * pgTimeShiftMatrix g) 0 1 = 0 ↔
      g * (N ^ 2 - v ^ 2 * αrr) = αrr * v := by
  rw [pgTimeShift_pullback_01, sub_eq_zero, eq_comm]

/-- Complete diagonalization of `pgADMMetric` by `pgTimeShiftMatrix (αrr * v / (N^2 - v^2 αrr))`
away from `N^2 - v^2 αrr = 0`. -/
theorem pgTimeShift_diagonalize {N v αrr r θ : ℝ} (hf : N ^ 2 - v ^ 2 * αrr ≠ 0) :
    (pgTimeShiftMatrix (αrr * v / (N ^ 2 - v ^ 2 * αrr)))ᵀ * pgADMMetric N v αrr r θ *
        pgTimeShiftMatrix (αrr * v / (N ^ 2 - v ^ 2 * αrr)) =
      Matrix.diagonal
        ![N ^ 2 - v ^ 2 * αrr, -(αrr * N ^ 2 / (N ^ 2 - v ^ 2 * αrr)),
          -r ^ 2, -(r ^ 2 * Real.sin θ ^ 2)] := by
  set D : ℝ := N ^ 2 - v ^ 2 * αrr
  have hD : D ≠ 0 := hf
  have hN2 : N ^ 2 = D + v ^ 2 * αrr := by dsimp [D]; ring
  ext i j
  revert i j
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    simp only [pgTimeShiftMatrix_def, pgADMMetric_def, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.diagonal_apply, Fin.sum_univ_four, Fin.isValue, Fin.ext_iff,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    norm_num [Fin.val_zero, Fin.val_one, Fin.val_two] <;>
    (rw [hN2]; field_simp [hD]; ring)

/-- Modified Painlevé–Gullstrand metric matrix with `αrr = 1 / N^2`. -/
def pgMetric (N v r θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  pgADMMetric N v (1 / N ^ 2) r θ

theorem pgMetric_def (N v r θ : ℝ) :
    pgMetric N v r θ = pgADMMetric N v (1 / N ^ 2) r θ := rfl

@[simp, grind =]
theorem pgMetric_00 (N v r θ : ℝ) : pgMetric N v r θ 0 0 = N ^ 2 - (1 / N ^ 2) * v ^ 2 := rfl

@[simp, grind =]
theorem pgMetric_01 (N v r θ : ℝ) : pgMetric N v r θ 0 1 = (1 / N ^ 2) * v := rfl

@[simp, grind =]
theorem pgMetric_10 (N v r θ : ℝ) : pgMetric N v r θ 1 0 = (1 / N ^ 2) * v := rfl

@[simp, grind =]
theorem pgMetric_11 (N v r θ : ℝ) : pgMetric N v r θ 1 1 = -(1 / N ^ 2) := rfl

@[simp, grind =]
theorem pgMetric_22 (N v r θ : ℝ) : pgMetric N v r θ 2 2 = -r ^ 2 := rfl

@[simp, grind =]
theorem pgMetric_33 (N v r θ : ℝ) : pgMetric N v r θ 3 3 = -(r ^ 2 * Real.sin θ ^ 2) := rfl

theorem isSymm_pgMetric (N v r θ : ℝ) : (pgMetric N v r θ).IsSymm :=
  isSymm_pgADMMetric N v (1 / N ^ 2) r θ

/-- Bilinear form attached to `pgMetric`. -/
def pgBilinForm (N v r θ : ℝ) : LinearMap.BilinForm ℝ (Fin 4 → ℝ) :=
  Matrix.toBilin' (pgMetric N v r θ)

theorem pgBilinForm_def (N v r θ : ℝ) :
    pgBilinForm N v r θ = Matrix.toBilin' (pgMetric N v r θ) := rfl

@[simp, grind =]
theorem pgBilinForm_apply (N v r θ : ℝ) (u w : Fin 4 → ℝ) :
    pgBilinForm N v r θ u w = u ⬝ᵥ (pgMetric N v r θ *ᵥ w) :=
  Matrix.toBilin'_apply' (pgMetric N v r θ) u w

/-- Quadratic form attached to `pgMetric`. -/
def pgQuadraticForm (N v r θ : ℝ) : QuadraticForm ℝ (Fin 4 → ℝ) :=
  (pgMetric N v r θ).toQuadraticForm'

theorem pgQuadraticForm_def (N v r θ : ℝ) :
    pgQuadraticForm N v r θ = (pgMetric N v r θ).toQuadraticForm' := rfl

@[simp, grind =]
theorem pgQuadraticForm_apply (N v r θ : ℝ) (u : Fin 4 → ℝ) :
    pgQuadraticForm N v r θ u = u ⬝ᵥ (pgMetric N v r θ *ᵥ u) :=
  Matrix.toQuadraticForm'_apply (pgMetric N v r θ) u

theorem pgQuadraticForm_eq (N v r θ : ℝ) (u : Fin 4 → ℝ) :
    pgQuadraticForm N v r θ u =
      N ^ 2 * u 0 ^ 2 - (1 / N ^ 2) * (u 1 - v * u 0) ^ 2 -
        r ^ 2 * (u 2 ^ 2 + Real.sin θ ^ 2 * u 3 ^ 2) :=
  pgADMQuadraticForm_eq N v (1 / N ^ 2) r θ u

/-- Static spherically symmetric diagonal metric matrix
`diag(f, -f⁻¹, -r^2, -r^2 sin^2 θ)`. -/
def staticSphereMetric (f r θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![f, -f⁻¹, -r ^ 2, -(r ^ 2 * Real.sin θ ^ 2)]

theorem staticSphereMetric_def (f r θ : ℝ) :
    staticSphereMetric f r θ =
      Matrix.diagonal ![f, -f⁻¹, -r ^ 2, -(r ^ 2 * Real.sin θ ^ 2)] := rfl

theorem isSymm_staticSphereMetric (f r θ : ℝ) : (staticSphereMetric f r θ).IsSymm :=
  Matrix.isSymm_diagonal _

/-- Equivalence of non-horizon conditions `N^2 - v^2 / N^2 ≠ 0` and `N^4 - v^2 ≠ 0` when `N ≠ 0`. -/
private theorem pgLapse_ne_zero_iff {N v : ℝ} (hN : N ≠ 0) :
    N ^ 2 - v ^ 2 / N ^ 2 ≠ 0 ↔ N ^ 4 - v ^ 2 ≠ 0 := by
  have hN2 : N ^ 2 ≠ 0 := pow_ne_zero 2 hN
  have heq : N ^ 2 - v ^ 2 / N ^ 2 = (N ^ 4 - v ^ 2) / N ^ 2 := by field_simp [hN2]
  rw [heq, div_ne_zero_iff, and_iff_left hN2]

/-- Static diagonal metric recovery: pulling back `pgMetric N v r θ` by
`pgTimeShiftMatrix (v / (N^4 - v^2))` yields `staticSphereMetric (N^2 - v^2 / N^2) r θ`. -/
theorem pgTimeShift_pgMetric_eq_staticSphereMetric {N v r θ : ℝ} (hN : N ≠ 0)
    (hf : N ^ 2 - v ^ 2 / N ^ 2 ≠ 0) :
    (pgTimeShiftMatrix (v / (N ^ 4 - v ^ 2)))ᵀ * pgMetric N v r θ *
        pgTimeShiftMatrix (v / (N ^ 4 - v ^ 2)) =
      staticSphereMetric (N ^ 2 - v ^ 2 / N ^ 2) r θ := by
  have hN2 : N ^ 2 ≠ 0 := pow_ne_zero 2 hN
  have hf' : N ^ 2 - v ^ 2 * (1 / N ^ 2) ≠ 0 := by
    simpa only [mul_one_div] using hf
  have hdiag := pgTimeShift_diagonalize (N := N) (v := v) (αrr := 1 / N ^ 2) (r := r) (θ := θ) hf'
  have hg : (1 / N ^ 2) * v / (N ^ 2 - v ^ 2 * (1 / N ^ 2)) = v / (N ^ 4 - v ^ 2) := by
    have h4 : N ^ 4 - v ^ 2 ≠ 0 := (pgLapse_ne_zero_iff hN).mp hf
    field_simp [hN2, h4]
  rw [hg] at hdiag
  rw [pgMetric_def, hdiag, staticSphereMetric_def]
  congr 1
  ext i
  fin_cases i
  · change N ^ 2 - v ^ 2 * (1 / N ^ 2) = N ^ 2 - v ^ 2 / N ^ 2
    ring
  · change -(1 / N ^ 2 * N ^ 2 / (N ^ 2 - v ^ 2 * (1 / N ^ 2))) = -(N ^ 2 - v ^ 2 / N ^ 2)⁻¹
    field_simp [hN2, hf']
  · rfl
  · rfl

/-- Conventional Painlevé–Gullstrand metric matrix (`N = 1`). -/
theorem pgMetric_one (v r θ : ℝ) :
    pgMetric 1 v r θ =
      Matrix.of
        ![![1 - v ^ 2, v, 0, 0],
          ![v, -1, 0, 0],
          ![0, 0, -r ^ 2, 0],
          ![0, 0, 0, -(r ^ 2 * Real.sin θ ^ 2)]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pgMetric_def, pgADMMetric_def]

/-- Conventional Painlevé–Gullstrand line element (`N = 1`):
`dt^2 - (dr - v dt)^2 - r^2 (dθ^2 + sin^2 θ dφ^2)`. -/
theorem pgQuadraticForm_one (v r θ : ℝ) (u : Fin 4 → ℝ) :
    pgQuadraticForm 1 v r θ u =
      u 0 ^ 2 - (u 1 - v * u 0) ^ 2 - r ^ 2 * (u 2 ^ 2 + Real.sin θ ^ 2 * u 3 ^ 2) := by
  rw [pgQuadraticForm_eq]; ring

/-- Conventional static Schwarzschild-type recovery at `N = 1`. -/
theorem pgTimeShift_pgMetric_one {v r θ : ℝ} (hf : 1 - v ^ 2 ≠ 0) :
    (pgTimeShiftMatrix (v / (1 - v ^ 2)))ᵀ * pgMetric 1 v r θ *
        pgTimeShiftMatrix (v / (1 - v ^ 2)) =
      staticSphereMetric (1 - v ^ 2) r θ := by
  simpa using pgTimeShift_pgMetric_eq_staticSphereMetric (N := 1) (v := v) (r := r) (θ := θ)
    one_ne_zero (by simpa using hf)

end TimeShiftAndStaticRecovery

/-! ### 4. Horizon Regularity, Lorentzian Signature, and Smooth Manifold Metrics -/

section HorizonRegularityAndSignature

/-- Exact determinant of `pgMetric N v r θ`: `det(g_PG) = -(r^4 sin^2 θ)` whenever `N ≠ 0`,
completely independent of `v` and horizons `f = 0`. -/
theorem det_pgMetric {N : ℝ} (hN : N ≠ 0) (v r θ : ℝ) :
    (pgMetric N v r θ).det = -(r ^ 4 * Real.sin θ ^ 2) := by
  have hN2 : N ^ 2 ≠ 0 := pow_ne_zero 2 hN
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
    Matrix.submatrix_apply, Matrix.det_fin_zero, pgMetric_def, pgADMMetric_def, Matrix.of_apply,
    Fin.succAbove, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  norm_num [Fin.val_zero, Fin.val_one, Fin.val_two]
  field_simp [hN2]
  ring

/-- Non-singularity of `pgMetric` away from `N = 0`, `r = 0`, and polar axes `sin θ = 0`,
holding even at event horizons `N^2 - v^2 / N^2 = 0`. -/
theorem det_pgMetric_ne_zero {N r θ : ℝ} (hN : N ≠ 0) (hr : r ≠ 0) (hθ : Real.sin θ ≠ 0)
    (v : ℝ) : (pgMetric N v r θ).det ≠ 0 := by
  rw [det_pgMetric hN]
  exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 4 hr) (pow_ne_zero 2 hθ))

/-- Explicit inverse metric matrix `g^{μν}` of `pgMetric N v r θ`, smooth even across horizons
`N^2 - v^2 / N^2 = 0`. -/
def pgMetricInv (N v r θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![1 / N ^ 2, v / N ^ 2, 0, 0],
      ![v / N ^ 2, v ^ 2 / N ^ 2 - N ^ 2, 0, 0],
      ![0, 0, -(1 / r ^ 2), 0],
      ![0, 0, 0, -(1 / (r ^ 2 * Real.sin θ ^ 2))]]

theorem pgMetricInv_def (N v r θ : ℝ) :
    pgMetricInv N v r θ =
      Matrix.of
        ![![1 / N ^ 2, v / N ^ 2, 0, 0],
          ![v / N ^ 2, v ^ 2 / N ^ 2 - N ^ 2, 0, 0],
          ![0, 0, -(1 / r ^ 2), 0],
          ![0, 0, 0, -(1 / (r ^ 2 * Real.sin θ ^ 2))]] := rfl

theorem isSymm_pgMetricInv (N v r θ : ℝ) : (pgMetricInv N v r θ).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Right inverse identity `pgMetric * pgMetricInv = 1` holding even at horizons `f = 0`. -/
theorem pgMetric_mul_pgMetricInv {N v r θ : ℝ} (hN : N ≠ 0) (hr : r ≠ 0)
    (hθ : Real.sin θ ≠ 0) :
    pgMetric N v r θ * pgMetricInv N v r θ = 1 := by
  have hN2 : N ^ 2 ≠ 0 := pow_ne_zero 2 hN
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pgMetric_def, pgADMMetric_def, pgMetricInv_def, Matrix.mul_apply,
      Fin.sum_univ_four] <;>
    field_simp [hN2, hr, hθ] <;> ring

/-- Left inverse identity `pgMetricInv * pgMetric = 1` holding even at horizons `f = 0`. -/
theorem pgMetricInv_mul_pgMetric {N v r θ : ℝ} (hN : N ≠ 0) (hr : r ≠ 0)
    (hθ : Real.sin θ ≠ 0) :
    pgMetricInv N v r θ * pgMetric N v r θ = 1 := by
  have h := congrArg Matrix.transpose (pgMetric_mul_pgMetricInv (v := v) hN hr hθ)
  rwa [Matrix.transpose_mul, Matrix.transpose_one, (isSymm_pgMetricInv N v r θ).eq,
    (isSymm_pgMetric N v r θ).eq] at h

/-- Nondegeneracy of `pgBilinForm` on the regular chart (`N ≠ 0`, `r ≠ 0`, `sin θ ≠ 0`). -/
theorem pgBilinForm_nondegenerate {N v r θ : ℝ} (hN : N ≠ 0) (hr : r ≠ 0)
    (hθ : Real.sin θ ≠ 0) :
    (pgBilinForm N v r θ).Nondegenerate :=
  LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _
    (det_pgMetric_ne_zero hN hr hθ v)

/-- Explicit `pgMetric`-orthonormal Lorentz frame at `(N, v, r, θ)` with signature
`(+1, -1, -1, -1)` everywhere on the regular chart, including horizons `f = 0`. -/
def pgLorentzFrame (N v r θ : ℝ) : Fin 4 → Fin 4 → ℝ
  | 0 => ![1 / N, v / N, 0, 0]
  | 1 => ![0, N, 0, 0]
  | 2 => ![0, 0, 1 / r, 0]
  | 3 => ![0, 0, 0, 1 / (r * Real.sin θ)]

/-- Matrix whose rows are the four Lorentz frame vectors `pgLorentzFrame N v r θ`. -/
def pgLorentzFrameMatrix (N v r θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of (pgLorentzFrame N v r θ)

theorem pgLorentzFrameMatrix_def (N v r θ : ℝ) :
    pgLorentzFrameMatrix N v r θ = Matrix.of (pgLorentzFrame N v r θ) := rfl

theorem det_pgLorentzFrameMatrix {N : ℝ} (hN : N ≠ 0) (v r θ : ℝ) :
    (pgLorentzFrameMatrix N v r θ).det = 1 / (r ^ 2 * Real.sin θ) := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
    Matrix.submatrix_apply, Matrix.det_fin_zero, pgLorentzFrameMatrix_def, Matrix.of_apply,
    pgLorentzFrame, Fin.succAbove, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  norm_num [Fin.val_zero, Fin.val_one, Fin.val_two]
  field_simp [hN]

/-- Congruence diagonalization `E * g_PG * Eᵀ = diag(1, -1, -1, -1)`, valid even at horizons
`N^2 - v^2 / N^2 = 0`. -/
theorem pgLorentzFrameMatrix_mul_pgMetric_mul_transpose {N v r θ : ℝ}
    (hN : N ≠ 0) (hr : r ≠ 0) (hθ : Real.sin θ ≠ 0) :
    pgLorentzFrameMatrix N v r θ * pgMetric N v r θ * (pgLorentzFrameMatrix N v r θ)ᵀ =
      Matrix.diagonal ![1, -1, -1, -1] := by
  have hN2 : N ^ 2 ≠ 0 := pow_ne_zero 2 hN
  have h3val : ((3 : Fin 4) : ℕ) = 3 := rfl
  ext i j
  revert i j
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    simp only [pgLorentzFrameMatrix_def, pgLorentzFrame, pgMetric_def, pgADMMetric_def,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.diagonal_apply,
      Fin.sum_univ_four, Fin.isValue, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two, h3val,
      Nat.reduceEqDiff, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    (field_simp [hN, hN2, hr, hθ]; ring)

/-- Quadratic-form equivalence of `pgQuadraticForm N v r θ` to `diag(+1, -1, -1, -1)`. -/
theorem equivalent_pgQuadraticForm {N v r θ : ℝ}
    (hN : N ≠ 0) (hr : r ≠ 0) (hθ : Real.sin θ ≠ 0) :
    QuadraticMap.Equivalent (pgQuadraticForm N v r θ)
      (QuadraticMap.weightedSumSquares ℝ ![(1 : ℝ), -1, -1, -1]) := by
  have hunit : IsUnit (pgLorentzFrameMatrix N v r θ).det := by
    rw [det_pgLorentzFrameMatrix hN]
    exact Ne.isUnit (one_div_ne_zero (mul_ne_zero (pow_ne_zero 2 hr) hθ))
  have heq1 := Matrix.isometryEquivCongr hunit (pgMetric N v r θ)
  rw [pgLorentzFrameMatrix_mul_pgMetric_mul_transpose hN hr hθ,
    Matrix.toQuadraticForm'_diagonal] at heq1
  exact ⟨heq1.symm⟩

/-- Positive inertia index `sigPos = 1` for `pgQuadraticForm`. -/
theorem sigPos_pgQuadraticForm {N v r θ : ℝ}
    (hN : N ≠ 0) (hr : r ≠ 0) (hθ : Real.sin θ ≠ 0) :
    sigPos (pgQuadraticForm N v r θ) = 1 := by
  rw [(equivalent_pgQuadraticForm (v := v) hN hr hθ).sigPos_eq,
    QuadraticForm.sigPos_weightedSumSquares]
  have hs : ({i : Fin 4 | 0 < (![(1 : ℝ), -1, -1, -1] : Fin 4 → ℝ) i} : Set (Fin 4)) = {0} := by
    ext i; fin_cases i <;> norm_num
  rw [hs, Set.ncard_singleton]

/-- Negative inertia index `sigNeg = 3` for `pgQuadraticForm`. -/
theorem sigNeg_pgQuadraticForm {N v r θ : ℝ}
    (hN : N ≠ 0) (hr : r ≠ 0) (hθ : Real.sin θ ≠ 0) :
    sigNeg (pgQuadraticForm N v r θ) = 3 := by
  have hnd : (pgQuadraticForm N v r θ).Nondegenerate :=
    (pgBilinForm_nondegenerate hN hr hθ).toQuadraticMap
      (LinearMap.BilinForm.isSymm_iff_flip.mp
        (Matrix.isSymm_toBilin'_iff_isSymm.mpr (isSymm_pgMetric N v r θ)))
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate (pgQuadraticForm N v r θ) hnd
  rw [sigPos_pgQuadraticForm hN hr hθ, Module.finrank_fin_fun] at hsum
  omega

/-- Positive inertia index `sigPos = 3` for the sign-flipped metric `-pgMetric` (`(+ + + -)`). -/
theorem sigPos_neg_pgQuadraticForm {N v r θ : ℝ}
    (hN : N ≠ 0) (hr : r ≠ 0) (hθ : Real.sin θ ≠ 0) :
    sigPos (-pgQuadraticForm N v r θ) = 3 := by
  rw [sigPos_neg, sigNeg_pgQuadraticForm hN hr hθ]

/-- Negative inertia index `sigNeg = 1` for the sign-flipped metric `-pgMetric` (`(+ + + -)`). -/
theorem sigNeg_neg_pgQuadraticForm {N v r θ : ℝ}
    (hN : N ≠ 0) (hr : r ≠ 0) (hθ : Real.sin θ ≠ 0) :
    sigNeg (-pgQuadraticForm N v r θ) = 1 := by
  rw [sigNeg_neg, sigPos_pgQuadraticForm hN hr hθ]

/-- Nondegeneracy of `staticSphereMetric` when `f ≠ 0`, `r ≠ 0`, `sin θ ≠ 0`. -/
theorem staticSphereMetric_nondegenerate {f r θ : ℝ}
    (hf : f ≠ 0) (hr : r ≠ 0) (hθ : Real.sin θ ≠ 0) :
    (Matrix.toBilin' (staticSphereMetric f r θ)).Nondegenerate := by
  refine LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _ ?_
  rw [staticSphereMetric_def, Matrix.det_diagonal, Fin.prod_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exact mul_ne_zero
    (mul_ne_zero (mul_ne_zero hf (neg_ne_zero.mpr (inv_ne_zero hf)))
      (neg_ne_zero.mpr (pow_ne_zero 2 hr)))
    (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hr) (pow_ne_zero 2 hθ)))

/-! #### Smooth Manifold Metrics on `Opens (Fin 4 → ℝ)` and Local Isometry -/

/-- Continuous bilinear form on `Fin 4 → ℝ` associated to a `4 × 4` real matrix `A`. -/
def matrixToCLMBilin (A : Matrix (Fin 4) (Fin 4) ℝ) :
    (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4,
    A i j • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).smulRight
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) j))

theorem matrixToCLMBilin_apply (A : Matrix (Fin 4) (Fin 4) ℝ) (u w : Fin 4 → ℝ) :
    matrixToCLMBilin A u w = u ⬝ᵥ (A *ᵥ w) := by
  simp only [matrixToCLMBilin, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem contDiffOn_matrixToCLMBilin {A : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    {s : Set (Fin 4 → ℝ)} (hA : ∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun x ↦ A x i j) s) :
    ContDiffOn ℝ ∞ (fun x ↦ matrixToCLMBilin (A x)) s := by
  refine ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦ ?_
  exact (hA i j).smul contDiffOn_const

/-- Tangent-bundle bilinear field on `Fin 4 → ℝ` associated to a matrix field `A`. -/
def matrixAmbientBilin (A : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) :
    TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →L[ℝ] ℝ :=
  matrixToCLMBilin (A x)

theorem matrixAmbientBilin_apply (A : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ)
    (v w : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    matrixAmbientBilin A x v w =
      NormedSpace.fromTangentSpace x v ⬝ᵥ (A x *ᵥ NormedSpace.fromTangentSpace x w) :=
  matrixToCLMBilin_apply (A x) v w

/-- Smooth nondegenerate metric on `U : Opens (Fin 4 → ℝ)` built from a smooth symmetric
nondegenerate matrix field `A`. -/
def matrixOpenMetric (U : Opens (Fin 4 → ℝ))
    (A : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (hA : ∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun x ↦ A x i j) (U : Set (Fin 4 → ℝ)))
    (hsymm : ∀ x ∈ U, (A x).IsSymm)
    (hnd : ∀ x ∈ U, (Matrix.toBilin' (A x)).Nondegenerate) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := U) where
  toContMDiffSection :=
    ⟨restrictOpenTangentSpaceBilinear (matrixAmbientBilin A) U, fun x ↦ by
      refine contMDiffAt_restrictOpenTangentSpaceBilinear ?_
      rw [contMDiffAt_section_iff]
      have hBx : ContDiffAt ℝ ∞ (fun y ↦ matrixToCLMBilin (A y)) x.1 :=
        (contDiffOn_matrixToCLMBilin hA).contDiffAt (U.isOpen.mem_nhds x.2)
      refine hBx.contMDiffAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
      refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
      let b : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y →L[ℝ] ℝ :=
        matrixAmbientBilin A y
      change ((trivializationAt ((Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ)
        (fun z ↦ TangentSpace 𝓘(ℝ, Fin 4 → ℝ) z →L[ℝ] TangentSpace 𝓘(ℝ, Fin 4 → ℝ) z →L[ℝ] ℝ)
        x.1) ⟨y, b⟩).2 v w = matrixToCLMBilin (A y) v w
      simp only [hom_trivializationAt_apply]
      rw [inCoordinates_apply_eq₂ (by simp) (by simp) (by simp)]
      simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
        LinearMap.id_apply]
      have hsymmT (u : Fin 4 → ℝ) :
          (trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x.1).symm y u = u := by
        have h := (trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ))
          x.1).symm_apply_apply_mk (by simp : y ∈ (trivializationAt (Fin 4 → ℝ)
            (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x.1).baseSet)
            (u : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y)
        rwa [trivializationAt_model_space_apply] at h
      rw [hsymmT v, hsymmT w]; rfl⟩
  symm x := by
    have key : (restrictOpenTangentSpaceBilinear (matrixAmbientBilin A) U x).toBilinForm.IsSymm :=
      ⟨fun v w ↦ by
        simp only [ContinuousLinearMap.toBilinForm_apply, restrictOpenTangentSpaceBilinear_apply,
          matrixAmbientBilin_apply, ← Matrix.toBilin'_apply']
        exact (Matrix.isSymm_toBilin'_iff_isSymm.mpr (hsymm x.1 x.2)).eq _ _⟩
    exact key
  nondegenerate x := by
    let e : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x ≃L[ℝ] (Fin 4 → ℝ) :=
      (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x).trans (NormedSpace.fromTangentSpace x.1)
    have key : (restrictOpenTangentSpaceBilinear (matrixAmbientBilin A) U x).toBilinForm
        |>.Nondegenerate := by
      convert (hnd x.1 x.2).congr e.symm.toLinearEquiv using 1
      ext v w
      simp only [ContinuousLinearMap.toBilinForm_apply, restrictOpenTangentSpaceBilinear_apply,
        matrixAmbientBilin_apply, LinearMap.BilinForm.congr_apply,
        ContinuousLinearEquiv.toLinearEquiv_symm, LinearEquiv.symm_symm,
        ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearEquiv.trans_apply,
        Matrix.toBilin'_apply', e]
    exact key

@[simp, grind =]
theorem matrixOpenMetric_apply (U : Opens (Fin 4 → ℝ))
    (A : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (hA : ∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun x ↦ A x i j) (U : Set (Fin 4 → ℝ)))
    (hsymm : ∀ x ∈ U, (A x).IsSymm)
    (hnd : ∀ x ∈ U, (Matrix.toBilin' (A x)).Nondegenerate)
    (x : U) (v w : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    matrixOpenMetric U A hA hsymm hnd x v w =
      NormedSpace.fromTangentSpace x.1 (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x v) ⬝ᵥ
        (A x.1 *ᵥ NormedSpace.fromTangentSpace x.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x w)) :=
  (restrictOpenTangentSpaceBilinear_apply (matrixAmbientBilin A) U x v w).trans
    (matrixAmbientBilin_apply A x.1 _ _)

theorem contDiffOn_pgMetric_entries (U : Opens (Fin 4 → ℝ)) (N v : ℝ → ℝ)
    (hN : ContDiffOn ℝ ∞ N ((fun x : Fin 4 → ℝ ↦ x 1) '' (U : Set (Fin 4 → ℝ))))
    (hv : ContDiffOn ℝ ∞ v ((fun x : Fin 4 → ℝ ↦ x 1) '' (U : Set (Fin 4 → ℝ))))
    (hN_ne : ∀ r ∈ (fun x : Fin 4 → ℝ ↦ x 1) '' (U : Set (Fin 4 → ℝ)), N r ≠ 0) :
    ∀ i j : Fin 4, ContDiffOn ℝ ∞
      (fun x : Fin 4 → ℝ ↦ pgMetric (N (x 1)) (v (x 1)) (x 1) (x 2) i j)
      (U : Set (Fin 4 → ℝ)) := by
  have hx1 : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ x 1) (U : Set (Fin 4 → ℝ)) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).contDiff.contDiffOn
  have hx2 : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ x 2) (U : Set (Fin 4 → ℝ)) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2).contDiff.contDiffOn
  have hNx : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ N (x 1)) (U : Set (Fin 4 → ℝ)) :=
    hN.comp hx1 (Set.mapsTo_image _ _)
  have hvx : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ v (x 1)) (U : Set (Fin 4 → ℝ)) :=
    hv.comp hx1 (Set.mapsTo_image _ _)
  have hN2 : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ N (x 1) ^ 2) (U : Set (Fin 4 → ℝ)) := hNx.pow 2
  have hN2_ne : ∀ x ∈ (U : Set (Fin 4 → ℝ)), N (x 1) ^ 2 ≠ 0 := fun x hx ↦
    pow_ne_zero 2 (hN_ne (x 1) ⟨x, hx, rfl⟩)
  have hαrr : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ 1 / N (x 1) ^ 2) (U : Set (Fin 4 → ℝ)) :=
    contDiffOn_const.div hN2 hN2_ne
  intro i j
  fin_cases i <;> fin_cases j
  · exact hN2.sub (hαrr.mul (hvx.pow 2))
  · exact hαrr.mul hvx
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact hαrr.mul hvx
  · exact hαrr.neg
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact (hx1.pow 2).neg
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact ((hx1.pow 2).mul ((Real.contDiff_sin.contDiffOn.comp hx2 (Set.mapsTo_univ _ _)).pow
      2)).neg

/-- Smooth modified Painlevé–Gullstrand metric on any open subset `U ⊆ Lorentzian.efRegularChart`,
with signature `(1, 3)` (`+---` convention matching `pgMetric`). -/
def pgSpacetimeMetric (U : Opens (Fin 4 → ℝ))
    (hU : (U : Set (Fin 4 → ℝ)) ⊆ efRegularChart)
    (N v : ℝ → ℝ)
    (hN : ContDiffOn ℝ ∞ N ((fun x : Fin 4 → ℝ ↦ x 1) '' (U : Set (Fin 4 → ℝ))))
    (hv : ContDiffOn ℝ ∞ v ((fun x : Fin 4 → ℝ ↦ x 1) '' (U : Set (Fin 4 → ℝ))))
    (hN_ne : ∀ r ∈ (fun x : Fin 4 → ℝ ↦ x 1) '' (U : Set (Fin 4 → ℝ)), N r ≠ 0) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := U) :=
  matrixOpenMetric U (fun x ↦ pgMetric (N (x 1)) (v (x 1)) (x 1) (x 2))
    (contDiffOn_pgMetric_entries U N v hN hv hN_ne)
    (fun _ _ ↦ isSymm_pgMetric _ _ _ _)
    (fun x hx ↦ pgBilinForm_def (N (x 1)) (v (x 1)) (x 1) (x 2) ▸
      pgBilinForm_nondegenerate (hN_ne (x 1) ⟨x, hx, rfl⟩) (hU hx).1 (hU hx).2)

@[simp, grind =]
theorem pgSpacetimeMetric_apply (U : Opens (Fin 4 → ℝ))
    (hU : (U : Set (Fin 4 → ℝ)) ⊆ efRegularChart) (N v : ℝ → ℝ)
    (hN : ContDiffOn ℝ ∞ N ((fun x : Fin 4 → ℝ ↦ x 1) '' (U : Set (Fin 4 → ℝ))))
    (hv : ContDiffOn ℝ ∞ v ((fun x : Fin 4 → ℝ ↦ x 1) '' (U : Set (Fin 4 → ℝ))))
    (hN_ne : ∀ r ∈ (fun x : Fin 4 → ℝ ↦ x 1) '' (U : Set (Fin 4 → ℝ)), N r ≠ 0)
    (x : U) (u w : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    pgSpacetimeMetric U hU N v hN hv hN_ne x u w =
      NormedSpace.fromTangentSpace x.1 (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x u) ⬝ᵥ
        (pgMetric (N (x.1 1)) (v (x.1 1)) (x.1 1) (x.1 2) *ᵥ
          NormedSpace.fromTangentSpace x.1
            (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x w)) := by
  rw [pgSpacetimeMetric, matrixOpenMetric_apply]

/-- Pointwise signature `(1, 3)` of `pgSpacetimeMetric` across all of `U`, including horizons. -/
theorem signature_pgSpacetimeMetric (U : Opens (Fin 4 → ℝ))
    (hU : (U : Set (Fin 4 → ℝ)) ⊆ efRegularChart) (N v : ℝ → ℝ)
    (hN : ContDiffOn ℝ ∞ N ((fun x : Fin 4 → ℝ ↦ x 1) '' (U : Set (Fin 4 → ℝ))))
    (hv : ContDiffOn ℝ ∞ v ((fun x : Fin 4 → ℝ ↦ x 1) '' (U : Set (Fin 4 → ℝ))))
    (hN_ne : ∀ r ∈ (fun x : Fin 4 → ℝ ↦ x 1) '' (U : Set (Fin 4 → ℝ)), N r ≠ 0) (x : U) :
    (pgSpacetimeMetric U hU N v hN hv hN_ne).signature x = (1, 3) := by
  let e : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x ≃L[ℝ] (Fin 4 → ℝ) :=
    (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x).trans (NormedSpace.fromTangentSpace x.1)
  have heq : QuadraticMap.Equivalent
      (pgSpacetimeMetric U hU N v hN hv hN_ne x).toBilinForm.toQuadraticMap
      (pgQuadraticForm (N (x.1 1)) (v (x.1 1)) (x.1 1) (x.1 2)) :=
    ⟨{ toLinearEquiv := e.toLinearEquiv
       map_app' u := by
         change pgQuadraticForm (N (x.1 1)) (v (x.1 1)) (x.1 1) (x.1 2) (e u) =
           pgSpacetimeMetric U hU N v hN hv hN_ne x u u
         rw [pgSpacetimeMetric_apply, pgQuadraticForm_apply]
         rfl }⟩
  refine Prod.ext ?_ ?_
  · rw [ContMDiffNondegenerateMetric.signature_fst, heq.sigPos_eq]
    exact sigPos_pgQuadraticForm (hN_ne (x.1 1) ⟨x.1, x.2, rfl⟩) (hU x.2).1 (hU x.2).2
  · rw [ContMDiffNondegenerateMetric.signature_snd, heq.sigNeg_eq]
    exact sigNeg_pgQuadraticForm (hN_ne (x.1 1) ⟨x.1, x.2, rfl⟩) (hU x.2).1 (hU x.2).2

/-- Sign-flipped smooth Painlevé–Gullstrand metric `-g_PG` (`-+++` convention matching
`TauCeti.Manifold.IsLorentzianMetric 3`). -/
def pgSpacetimeMetricNeg (U : Opens (Fin 4 → ℝ))
    (hU : (U : Set (Fin 4 → ℝ)) ⊆ efRegularChart)
    (N v : ℝ → ℝ)
    (hN : ContDiffOn ℝ ∞ N ((fun x : Fin 4 → ℝ ↦ x 1) '' (U : Set (Fin 4 → ℝ))))
    (hv : ContDiffOn ℝ ∞ v ((fun x : Fin 4 → ℝ ↦ x 1) '' (U : Set (Fin 4 → ℝ))))
    (hN_ne : ∀ r ∈ (fun x : Fin 4 → ℝ ↦ x 1) '' (U : Set (Fin 4 → ℝ)), N r ≠ 0) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := U) :=
  let g := pgSpacetimeMetric U hU N v hN hv hN_ne
  { toContMDiffSection := -g.toContMDiffSection
    symm x := ⟨fun u w ↦ by
      simp only [ContinuousLinearMap.toBilinForm_apply, ContMDiffSection.coe_neg, Pi.neg_apply,
        neg_apply, neg_inj]
      exact g.apply_comm x u w⟩
    nondegenerate x := by
      refine ⟨fun u hu ↦ (g.nondegenerate x).1 u fun w ↦ neg_eq_zero.mp ?_,
        fun w hw ↦ (g.nondegenerate x).2 w fun u ↦ neg_eq_zero.mp ?_⟩
      · simpa [ContinuousLinearMap.toBilinForm_apply] using hu w
      · simpa [ContinuousLinearMap.toBilinForm_apply] using hw u }

@[simp, grind =]
theorem pgSpacetimeMetricNeg_apply (U : Opens (Fin 4 → ℝ))
    (hU : (U : Set (Fin 4 → ℝ)) ⊆ efRegularChart) (N v : ℝ → ℝ)
    (hN : ContDiffOn ℝ ∞ N ((fun x : Fin 4 → ℝ ↦ x 1) '' (U : Set (Fin 4 → ℝ))))
    (hv : ContDiffOn ℝ ∞ v ((fun x : Fin 4 → ℝ ↦ x 1) '' (U : Set (Fin 4 → ℝ))))
    (hN_ne : ∀ r ∈ (fun x : Fin 4 → ℝ ↦ x 1) '' (U : Set (Fin 4 → ℝ)), N r ≠ 0)
    (x : U) (u w : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    pgSpacetimeMetricNeg U hU N v hN hv hN_ne x u w =
      -pgSpacetimeMetric U hU N v hN hv hN_ne x u w := by
  rfl

/-- Signature `(3, 1)` for `pgSpacetimeMetricNeg`. -/
theorem signature_pgSpacetimeMetricNeg (U : Opens (Fin 4 → ℝ))
    (hU : (U : Set (Fin 4 → ℝ)) ⊆ efRegularChart) (N v : ℝ → ℝ)
    (hN : ContDiffOn ℝ ∞ N ((fun x : Fin 4 → ℝ ↦ x 1) '' (U : Set (Fin 4 → ℝ))))
    (hv : ContDiffOn ℝ ∞ v ((fun x : Fin 4 → ℝ ↦ x 1) '' (U : Set (Fin 4 → ℝ))))
    (hN_ne : ∀ r ∈ (fun x : Fin 4 → ℝ ↦ x 1) '' (U : Set (Fin 4 → ℝ)), N r ≠ 0) (x : U) :
    (pgSpacetimeMetricNeg U hU N v hN hv hN_ne).signature x = (3, 1) := by
  let e : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x ≃L[ℝ] (Fin 4 → ℝ) :=
    (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x).trans (NormedSpace.fromTangentSpace x.1)
  have heq : QuadraticMap.Equivalent
      (pgSpacetimeMetricNeg U hU N v hN hv hN_ne x).toBilinForm.toQuadraticMap
      (-pgQuadraticForm (N (x.1 1)) (v (x.1 1)) (x.1 1) (x.1 2)) :=
    ⟨{ toLinearEquiv := e.toLinearEquiv
       map_app' u := by
         change (-pgQuadraticForm (N (x.1 1)) (v (x.1 1)) (x.1 1) (x.1 2)) (e u) =
           pgSpacetimeMetricNeg U hU N v hN hv hN_ne x u u
         rw [pgSpacetimeMetricNeg_apply, pgSpacetimeMetric_apply, neg_apply,
           pgQuadraticForm_apply]
         rfl }⟩
  refine Prod.ext ?_ ?_
  · rw [ContMDiffNondegenerateMetric.signature_fst, heq.sigPos_eq]
    exact sigPos_neg_pgQuadraticForm (hN_ne (x.1 1) ⟨x.1, x.2, rfl⟩) (hU x.2).1 (hU x.2).2
  · rw [ContMDiffNondegenerateMetric.signature_snd, heq.sigNeg_eq]
    exact sigNeg_neg_pgQuadraticForm (hN_ne (x.1 1) ⟨x.1, x.2, rfl⟩) (hU x.2).1 (hU x.2).2

/-- The sign-flipped modified Painlevé–Gullstrand metric is a genuine `4`-dimensional smooth
Lorentzian metric (`TauCeti.Manifold.IsLorentzianMetric 3`) everywhere on `U`, including
horizons. -/
theorem isLorentzianMetric_pgSpacetimeMetricNeg (U : Opens (Fin 4 → ℝ))
    (hU : (U : Set (Fin 4 → ℝ)) ⊆ efRegularChart) (N v : ℝ → ℝ)
    (hN : ContDiffOn ℝ ∞ N ((fun x : Fin 4 → ℝ ↦ x 1) '' (U : Set (Fin 4 → ℝ))))
    (hv : ContDiffOn ℝ ∞ v ((fun x : Fin 4 → ℝ ↦ x 1) '' (U : Set (Fin 4 → ℝ))))
    (hN_ne : ∀ r ∈ (fun x : Fin 4 → ℝ ↦ x 1) '' (U : Set (Fin 4 → ℝ)), N r ≠ 0) :
    IsLorentzianMetric 3 (pgSpacetimeMetricNeg U hU N v hN hv hN_ne) :=
  (isLorentzianMetric_iff 3 _).mpr (signature_pgSpacetimeMetricNeg U hU N v hN hv hN_ne)

theorem contDiffOn_staticSphereMetric_entries (U : Opens (Fin 4 → ℝ)) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ ∞ f ((fun x : Fin 4 → ℝ ↦ x 1) '' (U : Set (Fin 4 → ℝ))))
    (hf_ne : ∀ r ∈ (fun x : Fin 4 → ℝ ↦ x 1) '' (U : Set (Fin 4 → ℝ)), f r ≠ 0) :
    ∀ i j : Fin 4, ContDiffOn ℝ ∞
      (fun x : Fin 4 → ℝ ↦ staticSphereMetric (f (x 1)) (x 1) (x 2) i j)
      (U : Set (Fin 4 → ℝ)) := by
  have hx1 : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ x 1) (U : Set (Fin 4 → ℝ)) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).contDiff.contDiffOn
  have hx2 : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ x 2) (U : Set (Fin 4 → ℝ)) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2).contDiff.contDiffOn
  have hfx : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ f (x 1)) (U : Set (Fin 4 → ℝ)) :=
    hf.comp hx1 (Set.mapsTo_image _ _)
  have hfx_ne : ∀ x ∈ (U : Set (Fin 4 → ℝ)), f (x 1) ≠ 0 := fun x hx ↦
    hf_ne (x 1) ⟨x, hx, rfl⟩
  have hinv : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ -(f (x 1))⁻¹) (U : Set (Fin 4 → ℝ)) := by
    have h := (contDiffOn_const (c := (1 : ℝ)).div hfx hfx_ne).neg
    simpa [one_div] using h
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [staticSphereMetric_def, Matrix.diagonal_apply, Fin.isValue]
  · exact hfx
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact hinv
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact (hx1.pow 2).neg
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact ((hx1.pow 2).mul ((Real.contDiff_sin.contDiffOn.comp hx2 (Set.mapsTo_univ _ _)).pow
      2)).neg

/-- Smooth static diagonal spherical metric on an open chart `U ⊆ efRegularChart` away from
horizons `f = 0`. -/
def staticSphereSpacetimeMetric (U : Opens (Fin 4 → ℝ))
    (hU : (U : Set (Fin 4 → ℝ)) ⊆ efRegularChart) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ ∞ f ((fun x : Fin 4 → ℝ ↦ x 1) '' (U : Set (Fin 4 → ℝ))))
    (hf_ne : ∀ r ∈ (fun x : Fin 4 → ℝ ↦ x 1) '' (U : Set (Fin 4 → ℝ)), f r ≠ 0) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := U) :=
  matrixOpenMetric U (fun x ↦ staticSphereMetric (f (x 1)) (x 1) (x 2))
    (contDiffOn_staticSphereMetric_entries U f hf hf_ne)
    (fun _ _ ↦ isSymm_staticSphereMetric _ _ _)
    (fun x hx ↦ staticSphereMetric_nondegenerate (hf_ne (x 1) ⟨x, hx, rfl⟩) (hU hx).1 (hU hx).2)

@[simp, grind =]
theorem staticSphereSpacetimeMetric_apply (U : Opens (Fin 4 → ℝ))
    (hU : (U : Set (Fin 4 → ℝ)) ⊆ efRegularChart) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ ∞ f ((fun x : Fin 4 → ℝ ↦ x 1) '' (U : Set (Fin 4 → ℝ))))
    (hf_ne : ∀ r ∈ (fun x : Fin 4 → ℝ ↦ x 1) '' (U : Set (Fin 4 → ℝ)), f r ≠ 0)
    (x : U) (u w : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    staticSphereSpacetimeMetric U hU f hf hf_ne x u w =
      NormedSpace.fromTangentSpace x.1 (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x u) ⬝ᵥ
        (staticSphereMetric (f (x.1 1)) (x.1 1) (x.1 2) *ᵥ
          NormedSpace.fromTangentSpace x.1
            (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x w)) := by
  rw [staticSphereSpacetimeMetric, matrixOpenMetric_apply]

private theorem isOpen_image_coord1 (U : Opens (Fin 4 → ℝ)) :
    IsOpen ((fun x : Fin 4 → ℝ ↦ x 1) '' (U : Set (Fin 4 → ℝ))) := by
  rw [Metric.isOpen_iff]
  rintro r ⟨x, hx, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp U.isOpen x hx
  refine ⟨ε, hε, fun s hs ↦ ⟨Function.update x 1 s, hball ?_, by simp⟩⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  intro i
  by_cases hi : i = 1
  · subst hi; simpa using hs
  · simpa [Function.update_of_ne hi] using hε

private theorem contDiffOn_pgTimeShiftMap (U : Opens (Fin 4 → ℝ)) (N v G : ℝ → ℝ)
    (hN : ContDiffOn ℝ ∞ N ((fun x : Fin 4 → ℝ ↦ x 1) '' (U : Set (Fin 4 → ℝ))))
    (hv : ContDiffOn ℝ ∞ v ((fun x : Fin 4 → ℝ ↦ x 1) '' (U : Set (Fin 4 → ℝ))))
    (hN_ne : ∀ r ∈ (fun x : Fin 4 → ℝ ↦ x 1) '' (U : Set (Fin 4 → ℝ)), N r ≠ 0)
    (hf_ne : ∀ r ∈ (fun x : Fin 4 → ℝ ↦ x 1) '' (U : Set (Fin 4 → ℝ)),
      N r ^ 2 - v r ^ 2 / N r ^ 2 ≠ 0)
    (hG : ∀ r ∈ (fun x : Fin 4 → ℝ ↦ x 1) '' (U : Set (Fin 4 → ℝ)),
      HasDerivAt G (v r / (N r ^ 4 - v r ^ 2)) r) :
    ContDiffOn ℝ ∞ (pgTimeShiftMap G) (U : Set (Fin 4 → ℝ)) := by
  set R_U := (fun x : Fin 4 → ℝ ↦ x 1) '' (U : Set (Fin 4 → ℝ))
  have hR_open : IsOpen R_U := isOpen_image_coord1 U
  have hden_ne : ∀ r ∈ R_U, N r ^ 4 - v r ^ 2 ≠ 0 := fun r hr ↦
    (pgLapse_ne_zero_iff (hN_ne r hr)).mp (hf_ne r hr)
  have hg_smooth : ContDiffOn ℝ ∞ (fun r ↦ v r / (N r ^ 4 - v r ^ 2)) R_U :=
    hv.div ((hN.pow 4).sub (hv.pow 2)) hden_ne
  have hG_diff : DifferentiableOn ℝ G R_U := fun r hr ↦
    (hG r hr).differentiableAt.differentiableWithinAt
  have hG_deriv : ContDiffOn ℝ ∞ (deriv G) R_U :=
    hg_smooth.congr fun r hr ↦ (hG r hr).deriv
  have hG_smooth : ContDiffOn ℝ ∞ G R_U :=
    (contDiffOn_infty_iff_deriv_of_isOpen hR_open).mpr ⟨hG_diff, hG_deriv⟩
  have hx0 : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ x 0) (U : Set (Fin 4 → ℝ)) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).contDiff.contDiffOn
  have hx1 : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ x 1) (U : Set (Fin 4 → ℝ)) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).contDiff.contDiffOn
  have hx2 : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ x 2) (U : Set (Fin 4 → ℝ)) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2).contDiff.contDiffOn
  have hx3 : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ x 3) (U : Set (Fin 4 → ℝ)) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3).contDiff.contDiffOn
  have hGx : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ G (x 1)) (U : Set (Fin 4 → ℝ)) :=
    hG_smooth.comp hx1 (Set.mapsTo_image _ _)
  rw [contDiffOn_pi]
  intro i
  fin_cases i
  · exact hx0.sub hGx
  · exact hx1
  · exact hx2
  · exact hx3

theorem pgTimeShiftMap_subset_efRegularChart (U V : Opens (Fin 4 → ℝ))
    (hV : (V : Set (Fin 4 → ℝ)) ⊆ efRegularChart) (G : ℝ → ℝ)
    (hMaps : Set.MapsTo (pgTimeShiftMap G) (U : Set (Fin 4 → ℝ)) (V : Set (Fin 4 → ℝ))) :
    (U : Set (Fin 4 → ℝ)) ⊆ efRegularChart := fun _ hx ↦ by
  have hxV := hV (hMaps hx)
  simpa only [mem_efRegularChart_iff, pgTimeShiftMap_one, pgTimeShiftMap_two] using hxV

private theorem pgTimeShiftMap_image_subset (U V : Opens (Fin 4 → ℝ)) (G : ℝ → ℝ)
    (hMaps : Set.MapsTo (pgTimeShiftMap G) (U : Set (Fin 4 → ℝ)) (V : Set (Fin 4 → ℝ))) :
    (fun x : Fin 4 → ℝ ↦ x 1) '' (U : Set (Fin 4 → ℝ)) ⊆
      (fun x : Fin 4 → ℝ ↦ x 1) '' (V : Set (Fin 4 → ℝ)) := by
  rintro r ⟨x, hx, rfl⟩
  exact ⟨pgTimeShiftMap G x, hMaps hx, rfl⟩

theorem contDiffOn_pgLapse_of_mapsTo (U V : Opens (Fin 4 → ℝ)) (N v G : ℝ → ℝ)
    (hN : ContDiffOn ℝ ∞ N ((fun x : Fin 4 → ℝ ↦ x 1) '' (V : Set (Fin 4 → ℝ))))
    (hv : ContDiffOn ℝ ∞ v ((fun x : Fin 4 → ℝ ↦ x 1) '' (V : Set (Fin 4 → ℝ))))
    (hN_ne : ∀ r ∈ (fun x : Fin 4 → ℝ ↦ x 1) '' (V : Set (Fin 4 → ℝ)), N r ≠ 0)
    (hMaps : Set.MapsTo (pgTimeShiftMap G) (U : Set (Fin 4 → ℝ)) (V : Set (Fin 4 → ℝ))) :
    ContDiffOn ℝ ∞ (fun r ↦ N r ^ 2 - v r ^ 2 / N r ^ 2)
      ((fun x : Fin 4 → ℝ ↦ x 1) '' (U : Set (Fin 4 → ℝ))) :=
  have himg := pgTimeShiftMap_image_subset U V G hMaps
  ((hN.mono himg).pow 2).sub
    (((hv.mono himg).pow 2).div ((hN.mono himg).pow 2)
      fun r hr ↦ pow_ne_zero 2 (hN_ne r (himg hr)))

/-- `pgTimeShiftMap G` induces a genuine `ContMDiffNondegenerateMetric.IsLocalIsometry` from
`staticSphereSpacetimeMetric` (away from horizons `f = 0`) to `pgSpacetimeMetric`. -/
theorem isLocalIsometry_pgTimeShiftMap (U V : Opens (Fin 4 → ℝ))
    (hV : (V : Set (Fin 4 → ℝ)) ⊆ efRegularChart)
    (N v G : ℝ → ℝ)
    (hN : ContDiffOn ℝ ∞ N ((fun x : Fin 4 → ℝ ↦ x 1) '' (V : Set (Fin 4 → ℝ))))
    (hv : ContDiffOn ℝ ∞ v ((fun x : Fin 4 → ℝ ↦ x 1) '' (V : Set (Fin 4 → ℝ))))
    (hN_ne : ∀ r ∈ (fun x : Fin 4 → ℝ ↦ x 1) '' (V : Set (Fin 4 → ℝ)), N r ≠ 0)
    (hf_ne : ∀ r ∈ (fun x : Fin 4 → ℝ ↦ x 1) '' (U : Set (Fin 4 → ℝ)),
      N r ^ 2 - v r ^ 2 / N r ^ 2 ≠ 0)
    (hMaps : Set.MapsTo (pgTimeShiftMap G) (U : Set (Fin 4 → ℝ)) (V : Set (Fin 4 → ℝ)))
    (hG : ∀ r ∈ (fun x : Fin 4 → ℝ ↦ x 1) '' (U : Set (Fin 4 → ℝ)),
      HasDerivAt G (v r / (N r ^ 4 - v r ^ 2)) r) :
    (staticSphereSpacetimeMetric U (pgTimeShiftMap_subset_efRegularChart U V hV G hMaps)
        (fun r ↦ N r ^ 2 - v r ^ 2 / N r ^ 2)
        (contDiffOn_pgLapse_of_mapsTo U V N v G hN hv hN_ne hMaps) hf_ne)
      |>.IsLocalIsometry (pgSpacetimeMetric V hV N v hN hv hN_ne)
        (fun x : U ↦ (⟨pgTimeShiftMap G x.1, hMaps x.2⟩ : V)) := by
  have himg := pgTimeShiftMap_image_subset U V G hMaps
  let Φ : U → V := fun x ↦ ⟨pgTimeShiftMap G x.1, hMaps x.2⟩
  have hPhi_cd : ContDiffOn ℝ ∞ (pgTimeShiftMap G) (U : Set (Fin 4 → ℝ)) :=
    contDiffOn_pgTimeShiftMap U N v G (hN.mono himg) (hv.mono himg)
      (fun r hr ↦ hN_ne r (himg hr)) hf_ne hG
  have hPhi_md : ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) ∞ Φ := by
    rw [← ContMDiff.subtypeVal_comp_iff]
    intro x
    have h1 : ContMDiffAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) ∞ (pgTimeShiftMap G) x.1 :=
      (hPhi_cd.contDiffAt (U.isOpen.mem_nhds x.2)).contMDiffAt
    have h2 : ContMDiffAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) ∞ (Subtype.val : U → Fin 4 → ℝ) x :=
      (contMDiff_subtype_val (I := 𝓘(ℝ, Fin 4 → ℝ)) (U := U)) x
    exact h1.comp x h2
  have hcomp : (Subtype.val : V → Fin 4 → ℝ) ∘ Φ =
      pgTimeShiftMap G ∘ (Subtype.val : U → Fin 4 → ℝ) := rfl
  have hderiv_vec : ∀ (x : U) (u : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x),
      NormedSpace.fromTangentSpace (Φ x).1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) (Φ x)
            (mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) Φ x u)) =
        pgTimeShiftMatrix (v (x.1 1) / (N (x.1 1) ^ 4 - v (x.1 1) ^ 2)) *ᵥ
          NormedSpace.fromTangentSpace x.1
            (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x u) := by
    intro x u
    have heq := tangentSpaceOpenEquiv_mfderiv_apply (I := 𝓘(ℝ, Fin 4 → ℝ))
      (I' := 𝓘(ℝ, Fin 4 → ℝ)) hcomp u
    have hfd : HasFDerivAt (pgTimeShiftMap G)
        (pgTimeShiftMatrix
          (v (x.1 1) / (N (x.1 1) ^ 4 - v (x.1 1) ^ 2))).toLin'.toContinuousLinearMap
        x.1 :=
      hasFDerivAt_pgTimeShiftMap (hG (x.1 1) ⟨x.1, x.2, rfl⟩)
    have hmf : mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) (pgTimeShiftMap G) x.1 =
        (pgTimeShiftMatrix
          (v (x.1 1) / (N (x.1 1) ^ 4 - v (x.1 1) ^ 2))).toLin'.toContinuousLinearMap := by
      rw [mfderiv_eq_fderiv]; exact hfd.fderiv
    have heq' := congrArg (NormedSpace.fromTangentSpace (Φ x).1) heq
    rw [hmf] at heq'
    exact heq'
  refine ⟨hPhi_md, fun x ↦ ?_, fun x u w ↦ ?_⟩
  · set c : ℝ := v (x.1 1) / (N (x.1 1) ^ 4 - v (x.1 1) ^ 2)
    let J := (pgTimeShiftMatrix c).toLin'.toContinuousLinearMap
    let Jinv := (pgTimeShiftMatrix (-c)).toLin'.toContinuousLinearMap
    have hJJ : ∀ y : Fin 4 → ℝ, J (Jinv y) = y := fun y ↦ by
      change (pgTimeShiftMatrix c) *ᵥ ((pgTimeShiftMatrix (-c)) *ᵥ y) = y
      rw [Matrix.mulVec_mulVec, pgTimeShiftMatrix_mul_neg, Matrix.one_mulVec]
    have hJJ' : ∀ y : Fin 4 → ℝ, Jinv (J y) = y := fun y ↦ by
      change (pgTimeShiftMatrix (-c)) *ᵥ ((pgTimeShiftMatrix c) *ᵥ y) = y
      rw [Matrix.mulVec_mulVec, pgTimeShiftMatrix_neg_mul, Matrix.one_mulVec]
    let eJ : (Fin 4 → ℝ) ≃L[ℝ] (Fin 4 → ℝ) :=
      ContinuousLinearEquiv.equivOfInverse J Jinv hJJ' hJJ
    let eOut : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) (Φ x) ≃L[ℝ] (Fin 4 → ℝ) :=
      (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) (Φ x)).trans
        (NormedSpace.fromTangentSpace (Φ x).1)
    let eIn : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x ≃L[ℝ] (Fin 4 → ℝ) :=
      (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x).trans
        (NormedSpace.fromTangentSpace x.1)
    refine ⟨eIn.trans (eJ.trans eOut.symm), ?_⟩
    ext y
    apply eOut.injective
    have hlhs : eOut ((eIn.trans (eJ.trans eOut.symm) :
          TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 4 → ℝ) (Φ x)) y) =
        pgTimeShiftMatrix c *ᵥ eIn y := by
      change eOut (eOut.symm (eJ (eIn y))) = pgTimeShiftMatrix c *ᵥ eIn y
      rw [eOut.apply_symm_apply]
      rfl
    rw [hlhs]
    exact (hderiv_vec x y).symm
  · set c : ℝ := v (x.1 1) / (N (x.1 1) ^ 4 - v (x.1 1) ^ 2)
    let u' : Fin 4 → ℝ :=
      NormedSpace.fromTangentSpace x.1 (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x u)
    let w' : Fin 4 → ℝ :=
      NormedSpace.fromTangentSpace x.1 (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x w)
    rw [pgSpacetimeMetric_apply, staticSphereSpacetimeMetric_apply, hderiv_vec x u, hderiv_vec x w]
    change pgTimeShiftMatrix c *ᵥ u' ⬝ᵥ
        (pgMetric (N (pgTimeShiftMap G x.1 1)) (v (pgTimeShiftMap G x.1 1))
          (pgTimeShiftMap G x.1 1) (pgTimeShiftMap G x.1 2) *ᵥ (pgTimeShiftMatrix c *ᵥ w')) =
      u' ⬝ᵥ (staticSphereMetric (N (x.1 1) ^ 2 - v (x.1 1) ^ 2 / N (x.1 1) ^ 2)
        (x.1 1) (x.1 2) *ᵥ w')
    rw [pgTimeShiftMap_one, pgTimeShiftMap_two]
    have hpull := Matrix.toBilin'_comp (pgMetric (N (x.1 1)) (v (x.1 1)) (x.1 1) (x.1 2))
      (pgTimeShiftMatrix c) (pgTimeShiftMatrix c)
    have hpull_apply := DFunLike.congr_fun (DFunLike.congr_fun hpull u') w'
    simp only [LinearMap.BilinForm.comp_apply, Matrix.toLin'_apply, Matrix.toBilin'_apply']
      at hpull_apply
    rw [hpull_apply, pgTimeShift_pgMetric_eq_staticSphereMetric
      (hN_ne (x.1 1) (himg ⟨x.1, x.2, rfl⟩)) (hf_ne (x.1 1) ⟨x.1, x.2, rfl⟩)]

end HorizonRegularityAndSignature

/-! ### 5. General Charged Kiselev Lapse and Instantiation -/

section ChargedKiselevLapse

/-- Metric lapse function `f(r) = 1 - 2M/r + Q^2/r^2 - α/r^(3w + 1)` of the electrically charged
Kiselev black hole. -/
def kiselevLapse (M Q α w r : ℝ) : ℝ :=
  1 - 2 * M / r + Q ^ 2 / r ^ 2 - α / r ^ (3 * w + 1)

theorem kiselevLapse_def (M Q α w r : ℝ) :
    kiselevLapse M Q α w r = 1 - 2 * M / r + Q ^ 2 / r ^ 2 - α / r ^ (3 * w + 1) := rfl

/-- Reduction to Reissner–Nordström lapse when `α = 0`. -/
@[simp, grind =]
theorem kiselevLapse_zero_alpha (M Q w r : ℝ) :
    kiselevLapse M Q 0 w r = 1 - 2 * M / r + Q ^ 2 / r ^ 2 := by
  rw [kiselevLapse_def, zero_div, sub_zero]

/-- Reduction to uncharged Kiselev lapse when `Q = 0`. -/
@[simp, grind =]
theorem kiselevLapse_zero_charge (M α w r : ℝ) :
    kiselevLapse M 0 α w r = 1 - 2 * M / r - α / r ^ (3 * w + 1) := by
  rw [kiselevLapse_def]; ring

/-- Reduction to Schwarzschild lapse when `Q = 0` and `α = 0`. -/
theorem kiselevLapse_schwarzschild (M w r : ℝ) :
    kiselevLapse M 0 0 w r = 1 - 2 * M / r := by
  simp

/-- Radiation-sector (`w = 1 / 3`) specialization of `kiselevLapse` for `0 < r`. -/
theorem kiselevLapse_one_third (M Q α : ℝ) {r : ℝ} (hr : 0 < r) :
    kiselevLapse M Q α (1 / 3) r = 1 - 2 * M / r + (Q ^ 2 - α) / r ^ 2 := by
  rw [kiselevLapse_def]
  have hexp : (3 : ℝ) * (1 / 3) + 1 = (2 : ℕ) := by norm_num
  have hr2 : r ^ ((3 : ℝ) * (1 / 3) + 1) = r ^ 2 := by
    rw [hexp, Real.rpow_def_of_pos hr, mul_comm, Real.exp_nat_mul, Real.exp_log hr]
  rw [hr2]; ring

/-- Dust-sector (`w = 0`) specialization of `kiselevLapse`. -/
theorem kiselevLapse_zero (M Q α r : ℝ) :
    kiselevLapse M Q α 0 r = 1 - (2 * M + α) / r + Q ^ 2 / r ^ 2 := by
  rw [kiselevLapse_def]
  have hexp : (3 : ℝ) * 0 + 1 = 1 := by norm_num
  rw [hexp, Real.rpow_one]; ring

theorem contDiffOn_kiselevLapse (M Q α w : ℝ) (U : Opens (Fin 4 → ℝ))
    (hU : (U : Set (Fin 4 → ℝ)) ⊆ efExteriorDomain) :
    ContDiffOn ℝ ∞ (kiselevLapse M Q α w) ((fun x : Fin 4 → ℝ ↦ x 1) '' (U : Set (Fin 4 → ℝ))) := by
  set R_U := (fun x : Fin 4 → ℝ ↦ x 1) '' (U : Set (Fin 4 → ℝ))
  have hr_pos : ∀ r ∈ R_U, 0 < r := fun r ⟨x, hx, hxr⟩ ↦ hxr ▸ (hU hx).1
  have hr_ne : ∀ r ∈ R_U, r ≠ 0 := fun r hr ↦ (hr_pos r hr).ne'
  have hr2_ne : ∀ r ∈ R_U, r ^ 2 ≠ 0 := fun r hr ↦ pow_ne_zero 2 (hr_ne r hr)
  have hrp_ne : ∀ r ∈ R_U, r ^ (3 * w + 1) ≠ 0 := fun r hr ↦
    (Real.rpow_pos_of_pos (hr_pos r hr) _).ne'
  have hid : ContDiffOn ℝ ∞ (fun r : ℝ ↦ r) R_U := contDiffOn_id
  exact ((contDiffOn_const.sub (contDiffOn_const.div hid hr_ne)).add
    (contDiffOn_const.div (hid.pow 2) hr2_ne)).sub
    (contDiffOn_const.div (hid.rpow_const_of_ne hr_ne) hrp_ne)

theorem contDiffOn_kiselevModShift (M Q α w lam : ℝ) (hlam : 0 < 1 + lam)
    (U : Opens (Fin 4 → ℝ)) (hU : (U : Set (Fin 4 → ℝ)) ⊆ efExteriorDomain)
    (hv : ∀ r ∈ (fun x : Fin 4 → ℝ ↦ x 1) '' (U : Set (Fin 4 → ℝ)),
      kiselevLapse M Q α w r < 1 + lam) :
    ContDiffOn ℝ ∞ (fun r ↦ Real.sqrt ((1 + lam) * (1 + lam - kiselevLapse M Q α w r)))
      ((fun x : Fin 4 → ℝ ↦ x 1) '' (U : Set (Fin 4 → ℝ))) :=
  have hrad : ContDiffOn ℝ ∞ (fun r ↦ (1 + lam) * (1 + lam - kiselevLapse M Q α w r))
      ((fun x : Fin 4 → ℝ ↦ x 1) '' (U : Set (Fin 4 → ℝ))) :=
    contDiffOn_const.mul (contDiffOn_const.sub (contDiffOn_kiselevLapse M Q α w U hU))
  ContDiffOn.sqrt hrad fun r hr ↦ mul_ne_zero hlam.ne' (sub_pos.mpr (hv r hr)).ne'

/-- Explicit smooth modified Painlevé–Gullstrand metric for the charged Kiselev black hole on an
open exterior domain `U ⊆ efExteriorDomain` where `1 + lam > 0` and `kiselevLapse < 1 + lam`. -/
def kiselevPGSpacetimeMetric (M Q α w lam : ℝ) (hlam : 0 < 1 + lam)
    (U : Opens (Fin 4 → ℝ)) (hU : (U : Set (Fin 4 → ℝ)) ⊆ efExteriorDomain)
    (hv : ∀ r ∈ (fun x : Fin 4 → ℝ ↦ x 1) '' (U : Set (Fin 4 → ℝ)),
      kiselevLapse M Q α w r < 1 + lam) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := U) :=
  pgSpacetimeMetric U (fun _ hx ↦ efExteriorDomain_subset_efRegularChart (hU hx))
    (fun _ ↦ Real.sqrt (1 + lam))
    (fun r ↦ Real.sqrt ((1 + lam) * (1 + lam - kiselevLapse M Q α w r)))
    contDiffOn_const
    (contDiffOn_kiselevModShift M Q α w lam hlam U hU hv)
    (fun _ _ ↦ (Real.sqrt_pos.mpr hlam).ne')

/-- Sign-flipped (`IsLorentzianMetric 3`) modified Painlevé–Gullstrand metric for the charged
Kiselev black hole. -/
def kiselevPGSpacetimeMetricNeg (M Q α w lam : ℝ) (hlam : 0 < 1 + lam)
    (U : Opens (Fin 4 → ℝ)) (hU : (U : Set (Fin 4 → ℝ)) ⊆ efExteriorDomain)
    (hv : ∀ r ∈ (fun x : Fin 4 → ℝ ↦ x 1) '' (U : Set (Fin 4 → ℝ)),
      kiselevLapse M Q α w r < 1 + lam) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := U) :=
  pgSpacetimeMetricNeg U (fun _ hx ↦ efExteriorDomain_subset_efRegularChart (hU hx))
    (fun _ ↦ Real.sqrt (1 + lam))
    (fun r ↦ Real.sqrt ((1 + lam) * (1 + lam - kiselevLapse M Q α w r)))
    contDiffOn_const
    (contDiffOn_kiselevModShift M Q α w lam hlam U hU hv)
    (fun _ _ ↦ (Real.sqrt_pos.mpr hlam).ne')

/-- The charged Kiselev modified Painlevé–Gullstrand spacetime metric is genuinely `4`-dimensional
Lorentzian (`IsLorentzianMetric 3`) everywhere on `U`, including across event horizons. -/
theorem isLorentzianMetric_kiselevPGSpacetimeMetricNeg (M Q α w lam : ℝ) (hlam : 0 < 1 + lam)
    (U : Opens (Fin 4 → ℝ)) (hU : (U : Set (Fin 4 → ℝ)) ⊆ efExteriorDomain)
    (hv : ∀ r ∈ (fun x : Fin 4 → ℝ ↦ x 1) '' (U : Set (Fin 4 → ℝ)),
      kiselevLapse M Q α w r < 1 + lam) :
    IsLorentzianMetric 3 (kiselevPGSpacetimeMetricNeg M Q α w lam hlam U hU hv) :=
  isLorentzianMetric_pgSpacetimeMetricNeg U _ _ _ _ _ _

/-- **Horizon-crossing non-vacuity witness**: for the paper's radiation benchmark
`(M, Q, α, w, lam) = (1, 3/4, 1/2, 1/3, 1)` on the open exterior chart
`U = {x ∈ efExteriorDomain | 1 / 2 < x 1}`, `kiselevPGSpacetimeMetricNeg` is a smooth
`IsLorentzianMetric 3` spacetime metric on `U` whose chart contains the outer event horizon
`r₊ = 1 + √15 / 4` (`kiselevLapse = 0`). -/
theorem exists_kiselevPGSpacetimeMetric_horizon_crossing_witness :
    ∃ (U : Opens (Fin 4 → ℝ)) (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := U)),
      IsLorentzianMetric 3 g ∧
        mkEfPt 0 (1 + Real.sqrt 15 / 4) (Real.pi / 2) 0 ∈ U ∧
        kiselevLapse 1 (3 / 4) (1 / 2) (1 / 3) (1 + Real.sqrt 15 / 4) = 0 := by
  let U : Opens (Fin 4 → ℝ) :=
    ⟨efExteriorDomain ∩ {x : Fin 4 → ℝ | (1 / 2 : ℝ) < x 1},
      isOpen_efExteriorDomain.inter (isOpen_lt continuous_const (continuous_apply 1))⟩
  have hU : (U : Set (Fin 4 → ℝ)) ⊆ efExteriorDomain := fun _ hx ↦ hx.1
  have hlam : (0 : ℝ) < 1 + 1 := by norm_num
  have hv : ∀ r ∈ (fun x : Fin 4 → ℝ ↦ x 1) '' (U : Set (Fin 4 → ℝ)),
      kiselevLapse 1 (3 / 4) (1 / 2) (1 / 3) r < 1 + 1 := by
    rintro r ⟨x, hx, rfl⟩
    have hr_half : (1 / 2 : ℝ) < x 1 := hx.2
    have hr_pos : 0 < x 1 := hx.1.1
    rw [kiselevLapse_one_third _ _ _ hr_pos]
    have hnum : (3 / 4 : ℝ) ^ 2 - 1 / 2 = 1 / 16 := by norm_num
    rw [hnum]
    have hlt : (1 / 16 : ℝ) < 2 * x 1 := by linarith
    have hdiv : (1 / 16 : ℝ) / x 1 ^ 2 < 2 * x 1 / x 1 ^ 2 :=
      div_lt_div_of_pos_right hlt (sq_pos_of_pos hr_pos)
    have hsimp : 2 * x 1 / x 1 ^ 2 = 2 / x 1 := by field_simp [hr_pos.ne']
    linarith
  let rPlus : ℝ := 1 + Real.sqrt 15 / 4
  have hrPlus_gt : (1 / 2 : ℝ) < rPlus := by
    have hs : 0 ≤ Real.sqrt 15 := Real.sqrt_nonneg 15
    dsimp [rPlus]; linarith
  have hrPlus_pos : 0 < rPlus := by linarith
  have hmem : mkEfPt 0 rPlus (Real.pi / 2) 0 ∈ U :=
    ⟨mem_efExteriorDomain_equator hrPlus_pos, hrPlus_gt⟩
  have hlapse0 : kiselevLapse 1 (3 / 4) (1 / 2) (1 / 3) rPlus = 0 := by
    rw [kiselevLapse_one_third _ _ _ hrPlus_pos]
    have hsq : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
    have hquad : rPlus ^ 2 - 2 * rPlus + 1 / 16 = 0 := by
      dsimp [rPlus]; linear_combination hsq / 16
    have hr2 : rPlus ^ 2 ≠ 0 := pow_ne_zero 2 hrPlus_pos.ne'
    have hdiv_eq :
        1 - 2 * 1 / rPlus + ((3 / 4 : ℝ) ^ 2 - 1 / 2) / rPlus ^ 2 =
          (rPlus ^ 2 - 2 * rPlus + 1 / 16) / rPlus ^ 2 := by
      field_simp [hrPlus_pos.ne']
      ring
    rw [hdiv_eq, hquad, zero_div]
  exact ⟨U, kiselevPGSpacetimeMetricNeg 1 (3 / 4) (1 / 2) (1 / 3) 1 hlam U hU hv,
    isLorentzianMetric_kiselevPGSpacetimeMetricNeg 1 (3 / 4) (1 / 2) (1 / 3) 1 hlam U hU hv,
    hmem, hlapse0⟩

end ChargedKiselevLapse

end Papers.arxiv_2510_07263

end
