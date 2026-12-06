module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yangyang Cao, Qian Huang, Julian
   Koellermeier, Alexander Kurganov, Yongle Liu, "Flux Globalization Based Well-Balanced
   Path-Conservative Central-Upwind Schemes for Shallow Water Linearized Moment Equations",
   arXiv:2505.23144, https://arxiv.org/abs/2505.23144. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousOn

/-!
# Hyperbolic Shallow Water Linearized Moment Equations (HSWLME) Model

This module formalizes Section 1 and the Jacobian/eigenvalue calculation referenced in Section 3
of Cao, Huang, Koellermeier, Kurganov, and Liu (`arXiv:2505.23144`), modeling the one-dimensional
$N$-moment hyperbolic shallow water linearized moment equations (HSWLME) with nonflat bottom
topography and viscous slip friction directly on canonical Mathlib spaces `ℝ`, `Fin N → ℝ`,
`Fin (N + 2) → ℝ`, and `Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ`.

## Main declarations

- `Papers.arxiv_2505_23144.conservedOfPrim`, `velocityOfConserved`, `momentCoeffOfConserved`:
  conserved/primitive state conversions and round-trip identities for $h \neq 0$.
- `Papers.arxiv_2505_23144.fluxPrim`, `flux`, `ncMatrix`, `ncMatrixOfConserved`,
  `topoSource`, `frictionCoupling`, `frictionSourcePrim`, `frictionSource`: physical flux,
  nonconservative matrix, bottom-topography source, and Legendre-moment friction source.
- `Papers.arxiv_2505_23144.IsHSWLMESolution`, `IsHSWLMESteadyState`,
  `globalSourceIntegrand`, `globalSourceIntegral`, `globalFlux`,
  `hasDerivAt_globalFlux`, `isHSWLMESolution_iff_globalFlux`,
  `isHSWLMESteadyState_iff_globalFlux_const`: classical PDE and steady-state formulations and
  equivalence to the quasi-conservative global flux form.
- `Papers.arxiv_2505_23144.hswlmeSystemMatrix`, `hasFDerivAt_flux`,
  `fderiv_flux_sub_ncMatrix_eq_hswlmeSystemMatrix`, `det_scalar_sub_hswlmeSystemMatrix`,
  `abs_sub_vel_le_waveSpeed_of_det_eq_zero`: exact Fréchet derivative matrix $\partial F/\partial U$
  minus $Q$, exact characteristic polynomial of $\partial F/\partial U - Q$, and real eigenvalue
  bounds by the wave speed $u \pm \sqrt{g h + \sum_{i=1}^N \frac{3\alpha_i^2}{2i+1}}$.

## Source correspondence

- `\label{sec1}` (`arXiv:2505.23144`, lines 162–265):
  - Eq. `(1.1)`: `IsHSWLMESolution`.
  - Eq. `(1.2)`: `conservedOfPrim`, `fluxPrim`, `flux`, `ncMatrix`, `topoSource`.
  - Eq. `(1.3)`–`(1.4)`: `frictionCoupling`, `frictionSourcePrim`, `frictionSource`.
  - Eq. `(1.5)`: `IsHSWLMESteadyState` (with corrected friction sign; see below).
  - Eq. `(1.6)`–`(1.7)`: `globalSourceIntegral`, `globalFlux`, `isHSWLMESolution_iff_globalFlux`,
    `isHSWLMESteadyState_iff_globalFlux_const`.
- Section 3 (`arXiv:2505.23144`, lines 331–344, Eq. `(3.3)`):
  `hswlmeSystemMatrix`, `fderiv_flux_sub_ncMatrix_eq_hswlmeSystemMatrix`,
  `det_scalar_sub_hswlmeSystemMatrix`, `abs_sub_vel_le_waveSpeed_of_det_eq_zero`.

## Formalization Notes

- In Eq. `(1.2)` (line 173), the momentum flux prints `hu_2`, a typographical subscript for
  $h u^2$ (as written in Section 2 line 273 and Section 3.2 line 454); `fluxPrim` formalizes
  $h u^2$.
- In Eq. `(1.5)` (line 213), the steady-state equation prints `+ \bm P(\bm U)` on the left-hand
  side, whereas setting $\bm U_t = \bm 0$ in Eq. `(1.1)` and the factorization in Eq. `(2.4)`
  (line 303) require `- \bm P(\bm U)` on the left-hand side. `IsHSWLMESteadyState` formalizes the
  consistent equation $\bm F(\bm U)_x = Q(\bm U)\bm U_x + \bm S(\bm U) + \bm P(\bm U)$.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix

namespace Papers.arxiv_2505_23144

/-! ### 1. Conserved and Primitive Variables -/

section ConservedVariables

/-- Conserved state vector $U = (h, h u, h \alpha_1, \dots, h \alpha_N)$ in `Fin (N + 2) → ℝ`
(with 0-based `α i` representing $\alpha_{i+1}$) constructed from water depth `h`, depth-averaged
velocity `u`, and Legendre velocity-profile moment coefficients `α : Fin N → ℝ`. -/
def conservedOfPrim {N : ℕ} (h u : ℝ) (α : Fin N → ℝ) : Fin (N + 2) → ℝ :=
  Fin.cons h (Fin.cons (h * u) (fun i : Fin N ↦ h * α i))

theorem conservedOfPrim_def {N : ℕ} (h u : ℝ) (α : Fin N → ℝ) :
    conservedOfPrim h u α = Fin.cons h (Fin.cons (h * u) (fun i : Fin N ↦ h * α i)) := rfl

@[simp, grind =] theorem conservedOfPrim_zero {N : ℕ} (h u : ℝ) (α : Fin N → ℝ) :
    conservedOfPrim h u α 0 = h := rfl

@[simp, grind =] theorem conservedOfPrim_one {N : ℕ} (h u : ℝ) (α : Fin N → ℝ) :
    conservedOfPrim h u α 1 = h * u := by
  rw [conservedOfPrim, ← Fin.succ_zero_eq_one, Fin.cons_succ, Fin.cons_zero]

@[simp, grind =] theorem conservedOfPrim_succ_succ {N : ℕ} (h u : ℝ) (α : Fin N → ℝ)
    (i : Fin N) : conservedOfPrim h u α i.succ.succ = h * α i := by simp [conservedOfPrim]

/-- Depth-averaged velocity $u = U_1 / U_0$ recovered from a conserved state vector `U`
(evaluating to `0` at dry depth $U_0 = 0$). -/
noncomputable def velocityOfConserved {N : ℕ} (U : Fin (N + 2) → ℝ) : ℝ := U 1 / U 0

theorem velocityOfConserved_def {N : ℕ} (U : Fin (N + 2) → ℝ) :
    velocityOfConserved U = U 1 / U 0 := rfl

/-- Moment coefficient $\alpha_{i+1} = U_{i+2} / U_0$ recovered from a conserved state vector `U`
(evaluating to `0` at dry depth $U_0 = 0$). -/
noncomputable def momentCoeffOfConserved {N : ℕ} (U : Fin (N + 2) → ℝ) (i : Fin N) : ℝ :=
  U i.succ.succ / U 0

theorem momentCoeffOfConserved_def {N : ℕ} (U : Fin (N + 2) → ℝ) (i : Fin N) :
    momentCoeffOfConserved U i = U i.succ.succ / U 0 := rfl

/-- Recovering `velocityOfConserved` from `conservedOfPrim` when `h ≠ 0`. -/
@[simp] theorem velocityOfConserved_conservedOfPrim {N : ℕ} {h : ℝ} (hh : h ≠ 0) (u : ℝ)
    (α : Fin N → ℝ) : velocityOfConserved (conservedOfPrim h u α) = u := by
  simp [velocityOfConserved, hh]

/-- Recovering `momentCoeffOfConserved` from `conservedOfPrim` when `h ≠ 0`. -/
@[simp] theorem momentCoeffOfConserved_conservedOfPrim {N : ℕ} {h : ℝ} (hh : h ≠ 0) (u : ℝ)
    (α : Fin N → ℝ) (i : Fin N) :
    momentCoeffOfConserved (conservedOfPrim h u α) i = α i := by
  simp [momentCoeffOfConserved, hh]

/-- Reconstructing a conserved state vector `U` from its recovered primitive variables when
$U_0 \neq 0$. -/
theorem conservedOfPrim_of_conserved {N : ℕ} {U : Fin (N + 2) → ℝ} (h0 : U 0 ≠ 0) :
    conservedOfPrim (U 0) (velocityOfConserved U) (momentCoeffOfConserved U) = U := by
  ext j
  refine Fin.cases (by simp) (fun j1 ↦ Fin.cases ?_ (fun i ↦ ?_) j1) j
  · rw [Fin.succ_zero_eq_one]; simp [velocityOfConserved, mul_div_cancel₀ _ h0]
  · simp [momentCoeffOfConserved, mul_div_cancel₀ _ h0]

end ConservedVariables

/-! ### 2. Physical Flux, Nonconservative Matrix, Topography, and Friction -/

section FluxAndSources

/-- Physical flux $F(h, u, \alpha)$ written in primitive variables $(h, u, \alpha)$ for
gravitational acceleration `g`. -/
noncomputable def fluxPrim {N : ℕ} (g h u : ℝ) (α : Fin N → ℝ) : Fin (N + 2) → ℝ :=
  Fin.cons (h * u)
    (Fin.cons (h * u ^ 2 + (1 / 2 : ℝ) * g * h ^ 2 +
        ∑ i : Fin N, h * (α i) ^ 2 / (2 * (i : ℝ) + 3))
      (fun i : Fin N ↦ 2 * h * u * α i))

theorem fluxPrim_def {N : ℕ} (g h u : ℝ) (α : Fin N → ℝ) :
    fluxPrim g h u α = Fin.cons (h * u)
      (Fin.cons (h * u ^ 2 + (1 / 2 : ℝ) * g * h ^ 2 +
          ∑ i : Fin N, h * (α i) ^ 2 / (2 * (i : ℝ) + 3))
        (fun i : Fin N ↦ 2 * h * u * α i)) := rfl

@[simp, grind =] theorem fluxPrim_zero {N : ℕ} (g h u : ℝ) (α : Fin N → ℝ) :
    fluxPrim g h u α 0 = h * u := rfl

@[simp, grind =] theorem fluxPrim_one {N : ℕ} (g h u : ℝ) (α : Fin N → ℝ) :
    fluxPrim g h u α 1 = h * u ^ 2 + (1 / 2 : ℝ) * g * h ^ 2 +
      ∑ i : Fin N, h * (α i) ^ 2 / (2 * (i : ℝ) + 3) := by
  rw [fluxPrim, ← Fin.succ_zero_eq_one, Fin.cons_succ, Fin.cons_zero]

@[simp, grind =] theorem fluxPrim_succ_succ {N : ℕ} (g h u : ℝ) (α : Fin N → ℝ) (i : Fin N) :
    fluxPrim g h u α i.succ.succ = 2 * h * u * α i := by simp [fluxPrim]

/-- Physical flux $F(U)$ written directly in conserved variables $U \in \mathbb{R}^{N + 2}$ for
gravitational acceleration `g`. -/
noncomputable def flux {N : ℕ} (g : ℝ) (U : Fin (N + 2) → ℝ) : Fin (N + 2) → ℝ :=
  Fin.cons (U 1)
    (Fin.cons (U 1 ^ 2 / U 0 + (1 / 2 : ℝ) * g * U 0 ^ 2 +
        ∑ i : Fin N, (U i.succ.succ) ^ 2 / ((2 * (i : ℝ) + 3) * U 0))
      (fun i : Fin N ↦ 2 * U 1 * U i.succ.succ / U 0))

theorem flux_def {N : ℕ} (g : ℝ) (U : Fin (N + 2) → ℝ) :
    flux g U = Fin.cons (U 1)
      (Fin.cons (U 1 ^ 2 / U 0 + (1 / 2 : ℝ) * g * U 0 ^ 2 +
          ∑ i : Fin N, (U i.succ.succ) ^ 2 / ((2 * (i : ℝ) + 3) * U 0))
        (fun i : Fin N ↦ 2 * U 1 * U i.succ.succ / U 0)) := rfl

@[simp, grind =] theorem flux_zero {N : ℕ} (g : ℝ) (U : Fin (N + 2) → ℝ) : flux g U 0 = U 1 := rfl

@[simp, grind =] theorem flux_one {N : ℕ} (g : ℝ) (U : Fin (N + 2) → ℝ) :
    flux g U 1 = U 1 ^ 2 / U 0 + (1 / 2 : ℝ) * g * U 0 ^ 2 +
      ∑ i : Fin N, (U i.succ.succ) ^ 2 / ((2 * (i : ℝ) + 3) * U 0) := by
  rw [flux, ← Fin.succ_zero_eq_one, Fin.cons_succ, Fin.cons_zero]

@[simp, grind =] theorem flux_succ_succ {N : ℕ} (g : ℝ) (U : Fin (N + 2) → ℝ) (i : Fin N) :
    flux g U i.succ.succ = 2 * U 1 * U i.succ.succ / U 0 := by simp [flux]

/-- Consistency between the conserved-variable flux `flux` and the primitive-variable flux
`fluxPrim` when $h \neq 0$. -/
theorem flux_conservedOfPrim {N : ℕ} (g : ℝ) {h : ℝ} (hh : h ≠ 0) (u : ℝ) (α : Fin N → ℝ) :
    flux g (conservedOfPrim h u α) = fluxPrim g h u α := by
  ext j
  refine Fin.cases (by simp) (fun j1 ↦ Fin.cases ?_ (fun i ↦ ?_) j1) j
  · rw [Fin.succ_zero_eq_one]
    simp only [flux_one, fluxPrim_one, conservedOfPrim_zero, conservedOfPrim_one,
      conservedOfPrim_succ_succ]
    congr 1
    · congr 1; field_simp [hh]
    · exact Finset.sum_congr rfl fun i _ ↦ by
        have hpos : (2 * (i : ℝ) + 3) ≠ 0 := by positivity
        field_simp [hh, hpos]
  · simp only [flux_succ_succ, fluxPrim_succ_succ, conservedOfPrim_zero, conservedOfPrim_one,
      conservedOfPrim_succ_succ]; field_simp [hh]

/-- Nonconservative diagonal matrix $Q = \mathrm{diag}(0, 0, u, \dots, u)$ acting on spatial
derivatives $U_x$. -/
def ncMatrix {N : ℕ} (u : ℝ) : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ :=
  Matrix.diagonal (Fin.cons 0 (Fin.cons 0 (fun _ : Fin N ↦ u)))

theorem ncMatrix_def {N : ℕ} (u : ℝ) :
    ncMatrix u = Matrix.diagonal (Fin.cons 0 (Fin.cons 0 (fun _ : Fin N ↦ u))) := rfl

@[simp, grind =] theorem ncMatrix_apply_zero_left {N : ℕ} (u : ℝ) (j : Fin (N + 2)) :
    ncMatrix u 0 j = 0 := by simp [ncMatrix, Matrix.diagonal_apply]

@[simp, grind =] theorem ncMatrix_apply_one_left {N : ℕ} (u : ℝ) (j : Fin (N + 2)) :
    ncMatrix u 1 j = 0 := by
  rw [ncMatrix, Matrix.diagonal_apply]
  split_ifs with h <;> [rw [← Fin.succ_zero_eq_one, Fin.cons_succ, Fin.cons_zero]; rfl]

@[simp, grind =] theorem ncMatrix_apply_succ_succ {N : ℕ} (u : ℝ) (i : Fin N) (j : Fin (N + 2)) :
    ncMatrix u i.succ.succ j = if i.succ.succ = j then u else 0 := by
  rw [ncMatrix, Matrix.diagonal_apply]; split_ifs <;> simp

@[simp, grind =] theorem ncMatrix_mulVec_zero {N : ℕ} (u : ℝ) (v : Fin (N + 2) → ℝ) :
    (ncMatrix u *ᵥ v) 0 = 0 := by rw [ncMatrix, Matrix.mulVec_diagonal]; simp

@[simp, grind =] theorem ncMatrix_mulVec_one {N : ℕ} (u : ℝ) (v : Fin (N + 2) → ℝ) :
    (ncMatrix u *ᵥ v) 1 = 0 := by
  rw [ncMatrix, Matrix.mulVec_diagonal, ← Fin.succ_zero_eq_one]; simp

@[simp, grind =] theorem ncMatrix_mulVec_succ_succ {N : ℕ} (u : ℝ) (v : Fin (N + 2) → ℝ)
    (i : Fin N) : (ncMatrix u *ᵥ v) i.succ.succ = u * v i.succ.succ := by
  rw [ncMatrix, Matrix.mulVec_diagonal]; simp

@[simp] theorem ncMatrix_zero {N : ℕ} :
    (ncMatrix 0 : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ) = 0 := by
  ext i j; refine Fin.cases (by simp) (fun i1 ↦ Fin.cases ?_ (fun _ ↦ by simp) i1) i
  rw [Fin.succ_zero_eq_one]; simp

/-- Nonconservative matrix $Q(U) = \mathrm{diag}(0, 0, U_1/U_0, \dots, U_1/U_0)$ evaluated directly
on conserved variables `U`. -/
noncomputable def ncMatrixOfConserved {N : ℕ} (U : Fin (N + 2) → ℝ) :
    Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ := ncMatrix (velocityOfConserved U)

theorem ncMatrixOfConserved_def {N : ℕ} (U : Fin (N + 2) → ℝ) :
    ncMatrixOfConserved U = ncMatrix (velocityOfConserved U) := rfl

@[simp] theorem ncMatrixOfConserved_conservedOfPrim {N : ℕ} {h : ℝ} (hh : h ≠ 0) (u : ℝ)
    (α : Fin N → ℝ) : ncMatrixOfConserved (conservedOfPrim h u α) = ncMatrix u := by
  simp [ncMatrixOfConserved, hh]

/-- Bottom-topography geometric source vector $S = (0, -g h Z_x, 0, \dots, 0)^\top$. -/
def topoSource {N : ℕ} (g h Zx : ℝ) : Fin (N + 2) → ℝ :=
  Fin.cons 0 (Fin.cons (-g * h * Zx) (fun _ : Fin N ↦ 0))

theorem topoSource_def {N : ℕ} (g h Zx : ℝ) :
    topoSource g h Zx = Fin.cons 0 (Fin.cons (-g * h * Zx) (fun _ : Fin N ↦ 0)) := rfl

@[simp, grind =] theorem topoSource_zero {N : ℕ} (g h Zx : ℝ) :
    (topoSource g h Zx : Fin (N + 2) → ℝ) 0 = 0 := rfl

@[simp, grind =] theorem topoSource_one {N : ℕ} (g h Zx : ℝ) :
    (topoSource g h Zx : Fin (N + 2) → ℝ) 1 = -g * h * Zx := by
  rw [topoSource, ← Fin.succ_zero_eq_one, Fin.cons_succ, Fin.cons_zero]

@[simp, grind =] theorem topoSource_succ_succ {N : ℕ} (g h Zx : ℝ) (i : Fin N) :
    topoSource g h Zx i.succ.succ = 0 := by simp [topoSource]

@[simp] theorem topoSource_zero_slope {N : ℕ} (g h : ℝ) :
    (topoSource g h 0 : Fin (N + 2) → ℝ) = 0 := by
  ext j; refine Fin.cases (by simp) (fun j1 ↦ Fin.cases ?_ (fun _ ↦ by simp) j1) j
  rw [Fin.succ_zero_eq_one]; simp

/-- Friction coupling coefficient $a_{i,j}$ (with 1-based moment indices $i, j \ge 1$):
$0$ when $i + j$ is even, and $\frac{1}{2}\min(i - 1, j)(\min(i - 1, j) + 1)$ when $i + j$
is odd. -/
noncomputable def frictionCoupling (i j : ℕ) : ℝ :=
  if (i + j) % 2 = 0 then 0
  else (1 / 2 : ℝ) * (min (i - 1) j : ℕ) * ((min (i - 1) j : ℕ) + 1)

theorem frictionCoupling_def (i j : ℕ) : frictionCoupling i j =
    if (i + j) % 2 = 0 then 0
    else (1 / 2 : ℝ) * (min (i - 1) j : ℕ) * ((min (i - 1) j : ℕ) + 1) := rfl

theorem frictionCoupling_of_even {i j : ℕ} (h : (i + j) % 2 = 0) :
    frictionCoupling i j = 0 := by simp [frictionCoupling, h]

theorem frictionCoupling_of_odd {i j : ℕ} (h : (i + j) % 2 ≠ 0) : frictionCoupling i j =
    (1 / 2 : ℝ) * (min (i - 1) j : ℕ) * ((min (i - 1) j : ℕ) + 1) := by
  simp [frictionCoupling, h]

@[simp] theorem frictionCoupling_one_one : frictionCoupling 1 1 = 0 := by
  norm_num [frictionCoupling]

@[simp] theorem frictionCoupling_two_one : frictionCoupling 2 1 = 1 := by
  norm_num [frictionCoupling]

theorem frictionCoupling_nonneg (i j : ℕ) : 0 ≤ frictionCoupling i j := by
  rw [frictionCoupling]; split_ifs <;> positivity

/-- Viscous slip friction source $P = (0, P_0, P_1, \dots, P_N)^\top$ in primitive variables
$(h, u, \alpha)$ with kinematic viscosity `ν` and slip length `lam`. -/
noncomputable def frictionSourcePrim {N : ℕ} (ν lam h u : ℝ) (α : Fin N → ℝ) :
    Fin (N + 2) → ℝ :=
  Fin.cons 0
    (Fin.cons (-(ν / lam) * (u + ∑ j : Fin N, α j))
      (fun i : Fin N ↦ -(ν / lam) * (2 * (i : ℝ) + 3) * (u + ∑ j : Fin N, α j) -
        4 * (ν / h) * (2 * (i : ℝ) + 3) *
          ∑ j : Fin N, frictionCoupling (i.val + 1) (j.val + 1) * α j))

theorem frictionSourcePrim_def {N : ℕ} (ν lam h u : ℝ) (α : Fin N → ℝ) :
    frictionSourcePrim ν lam h u α = Fin.cons 0
      (Fin.cons (-(ν / lam) * (u + ∑ j : Fin N, α j))
        (fun i : Fin N ↦ -(ν / lam) * (2 * (i : ℝ) + 3) * (u + ∑ j : Fin N, α j) -
          4 * (ν / h) * (2 * (i : ℝ) + 3) *
            ∑ j : Fin N, frictionCoupling (i.val + 1) (j.val + 1) * α j)) := rfl

@[simp, grind =] theorem frictionSourcePrim_zero {N : ℕ} (ν lam h u : ℝ) (α : Fin N → ℝ) :
    frictionSourcePrim ν lam h u α 0 = 0 := rfl

@[simp, grind =] theorem frictionSourcePrim_one {N : ℕ} (ν lam h u : ℝ) (α : Fin N → ℝ) :
    frictionSourcePrim ν lam h u α 1 = -(ν / lam) * (u + ∑ j : Fin N, α j) := by
  rw [frictionSourcePrim, ← Fin.succ_zero_eq_one, Fin.cons_succ, Fin.cons_zero]

@[simp, grind =] theorem frictionSourcePrim_succ_succ {N : ℕ} (ν lam h u : ℝ) (α : Fin N → ℝ)
    (i : Fin N) : frictionSourcePrim ν lam h u α i.succ.succ =
      -(ν / lam) * (2 * (i : ℝ) + 3) * (u + ∑ j : Fin N, α j) -
        4 * (ν / h) * (2 * (i : ℝ) + 3) *
          ∑ j : Fin N, frictionCoupling (i.val + 1) (j.val + 1) * α j := by
  simp [frictionSourcePrim]

/-- Viscous slip friction source $P(U)$ evaluated directly on conserved variables `U`. -/
noncomputable def frictionSource {N : ℕ} (ν lam : ℝ) (U : Fin (N + 2) → ℝ) :
    Fin (N + 2) → ℝ :=
  frictionSourcePrim ν lam (U 0) (velocityOfConserved U) (momentCoeffOfConserved U)

theorem frictionSource_def {N : ℕ} (ν lam : ℝ) (U : Fin (N + 2) → ℝ) :
    frictionSource ν lam U =
      frictionSourcePrim ν lam (U 0) (velocityOfConserved U) (momentCoeffOfConserved U) := rfl

@[simp, grind =] theorem frictionSource_zero {N : ℕ} (ν lam : ℝ) (U : Fin (N + 2) → ℝ) :
    frictionSource ν lam U 0 = 0 := rfl

@[simp, grind =] theorem frictionSource_one {N : ℕ} (ν lam : ℝ) (U : Fin (N + 2) → ℝ) :
    frictionSource ν lam U 1 =
      -(ν / lam) * (velocityOfConserved U + ∑ j : Fin N, momentCoeffOfConserved U j) := by
  simp [frictionSource]

@[simp, grind =] theorem frictionSource_succ_succ {N : ℕ} (ν lam : ℝ) (U : Fin (N + 2) → ℝ)
    (i : Fin N) : frictionSource ν lam U i.succ.succ =
      -(ν / lam) * (2 * (i : ℝ) + 3) *
          (velocityOfConserved U + ∑ j : Fin N, momentCoeffOfConserved U j) -
        4 * (ν / U 0) * (2 * (i : ℝ) + 3) *
          ∑ j : Fin N, frictionCoupling (i.val + 1) (j.val + 1) * momentCoeffOfConserved U j := by
  simp [frictionSource]

/-- Consistency between conserved-variable and primitive-variable friction sources when
$h \neq 0$. -/
@[simp] theorem frictionSource_conservedOfPrim {N : ℕ} (ν lam : ℝ) {h : ℝ} (hh : h ≠ 0) (u : ℝ)
    (α : Fin N → ℝ) :
    frictionSource ν lam (conservedOfPrim h u α) = frictionSourcePrim ν lam h u α := by
  have hm : momentCoeffOfConserved (conservedOfPrim h u α) = α :=
    funext (momentCoeffOfConserved_conservedOfPrim hh u α)
  simp [frictionSource, hh, hm]

/-- At rest ($u = 0$ and $\alpha = 0$), the viscous slip friction source vanishes identically. -/
@[simp] theorem frictionSourcePrim_zero_vel {N : ℕ} (ν lam h : ℝ) :
    (frictionSourcePrim ν lam h 0 0 : Fin (N + 2) → ℝ) = 0 := by
  ext j; refine Fin.cases (by simp) (fun j1 ↦ Fin.cases ?_ (fun _ ↦ by simp) j1) j
  rw [Fin.succ_zero_eq_one]; simp

/-- In the inviscid limit ($\nu = 0$), the viscous slip friction source vanishes identically. -/
@[simp] theorem frictionSourcePrim_zero_viscosity {N : ℕ} (lam h u : ℝ) (α : Fin N → ℝ) :
    frictionSourcePrim 0 lam h u α = 0 := by
  ext j; refine Fin.cases (by simp) (fun j1 ↦ Fin.cases ?_ (fun _ ↦ by simp) j1) j
  rw [Fin.succ_zero_eq_one]; simp

end FluxAndSources

/-! ### 3. Classical PDE Solution, Steady States, and Quasi-Conservative Global Flux -/

section GlobalFlux

/-- Combined nonconservative, topographic, and friction right-hand side integrand
$Q(U(t, \xi)) \partial_\xi U(t, \xi) + S(U(t, \xi)) + P(U(t, \xi))$ at time `t` and position
`ξ`. -/
noncomputable def globalSourceIntegrand {N : ℕ} (g ν lam : ℝ) (Z' : ℝ → ℝ)
    (U : ℝ → ℝ → Fin (N + 2) → ℝ) (t ξ : ℝ) : Fin (N + 2) → ℝ :=
  ncMatrixOfConserved (U t ξ) *ᵥ deriv (U t) ξ +
    topoSource g (U t ξ 0) (Z' ξ) + frictionSource ν lam (U t ξ)

theorem globalSourceIntegrand_def {N : ℕ} (g ν lam : ℝ) (Z' : ℝ → ℝ)
    (U : ℝ → ℝ → Fin (N + 2) → ℝ) (t ξ : ℝ) :
    globalSourceIntegrand g ν lam Z' U t ξ =
      ncMatrixOfConserved (U t ξ) *ᵥ deriv (U t) ξ +
        topoSource g (U t ξ 0) (Z' ξ) + frictionSource ν lam (U t ξ) := rfl

/-- Classical solution predicate for the hyperbolic shallow water linearized moment equations:
`U` is differentiable in time and space, `x ↦ F(U(t, x))` is spatially differentiable, and
$\partial_t U + \partial_x F(U) = Q(U) \partial_x U + S(U) + P(U)$ holds pointwise everywhere. -/
def IsHSWLMESolution {N : ℕ} (g ν lam : ℝ) (Z' : ℝ → ℝ)
    (U : ℝ → ℝ → Fin (N + 2) → ℝ) : Prop :=
  (∀ t x : ℝ, DifferentiableAt ℝ (fun τ ↦ U τ x) t) ∧
  (∀ t x : ℝ, DifferentiableAt ℝ (U t) x) ∧
  (∀ t x : ℝ, DifferentiableAt ℝ (fun y ↦ flux g (U t y)) x) ∧
  (∀ t x : ℝ, deriv (fun τ ↦ U τ x) t + deriv (fun y ↦ flux g (U t y)) x =
    globalSourceIntegrand g ν lam Z' U t x)

theorem isHSWLMESolution_iff {N : ℕ} (g ν lam : ℝ) (Z' : ℝ → ℝ)
    (U : ℝ → ℝ → Fin (N + 2) → ℝ) :
    IsHSWLMESolution g ν lam Z' U ↔
      (∀ t x : ℝ, DifferentiableAt ℝ (fun τ ↦ U τ x) t) ∧
      (∀ t x : ℝ, DifferentiableAt ℝ (U t) x) ∧
      (∀ t x : ℝ, DifferentiableAt ℝ (fun y ↦ flux g (U t y)) x) ∧
      (∀ t x : ℝ, deriv (fun τ ↦ U τ x) t + deriv (fun y ↦ flux g (U t y)) x =
        globalSourceIntegrand g ν lam Z' U t x) := Iff.rfl

/-- Classical steady-state predicate for the hyperbolic shallow water linearized moment equations:
`U` and `F ∘ U` are spatially differentiable and satisfy
$\partial_x F(U) = Q(U) \partial_x U + S(U) + P(U)$ pointwise everywhere. -/
def IsHSWLMESteadyState {N : ℕ} (g ν lam : ℝ) (Z' : ℝ → ℝ)
    (U : ℝ → Fin (N + 2) → ℝ) : Prop :=
  (∀ x : ℝ, DifferentiableAt ℝ U x) ∧
  (∀ x : ℝ, DifferentiableAt ℝ (fun y ↦ flux g (U y)) x) ∧
  (∀ x : ℝ, deriv (fun y ↦ flux g (U y)) x =
    ncMatrixOfConserved (U x) *ᵥ deriv U x + topoSource g (U x 0) (Z' x) +
      frictionSource ν lam (U x))

theorem isHSWLMESteadyState_iff {N : ℕ} (g ν lam : ℝ) (Z' : ℝ → ℝ)
    (U : ℝ → Fin (N + 2) → ℝ) :
    IsHSWLMESteadyState g ν lam Z' U ↔
      (∀ x : ℝ, DifferentiableAt ℝ U x) ∧
      (∀ x : ℝ, DifferentiableAt ℝ (fun y ↦ flux g (U y)) x) ∧
      (∀ x : ℝ, deriv (fun y ↦ flux g (U y)) x =
        ncMatrixOfConserved (U x) *ᵥ deriv U x + topoSource g (U x 0) (Z' x) +
          frictionSource ν lam (U x)) := Iff.rfl

/-- A time-independent profile `U` is a steady state if and only if `(t, x) ↦ U x` is a classical
solution of the time-dependent system. -/
theorem isHSWLMESteadyState_iff_solution_const_time {N : ℕ} (g ν lam : ℝ) (Z' : ℝ → ℝ)
    (U : ℝ → Fin (N + 2) → ℝ) :
    IsHSWLMESteadyState g ν lam Z' U ↔ IsHSWLMESolution g ν lam Z' (fun _ x ↦ U x) := by
  constructor
  · rintro ⟨hU, hF, hEq⟩
    refine ⟨fun _ _ ↦ differentiableAt_const _, fun _ ↦ hU, fun _ ↦ hF, fun _ x ↦ ?_⟩
    simpa [globalSourceIntegrand] using hEq x
  · rintro ⟨_, hU, hF, hEq⟩
    exact ⟨hU 0, hF 0, fun x ↦ by simpa [globalSourceIntegrand] using hEq 0 x⟩

/-- Constant lake-at-rest states over a flat bottom ($Z' \equiv 0$, $u = 0$, $\alpha = 0$) are
classical steady-state solutions for all $N$, $g$, $\nu$, $\lambda$, and $h$. -/
theorem isHSWLMESteadyState_const_rest {N : ℕ} (g ν lam h : ℝ) :
    IsHSWLMESteadyState g ν lam (fun _ ↦ 0) (fun _ ↦ conservedOfPrim h 0 (0 : Fin N → ℝ)) := by
  refine ⟨fun _ ↦ differentiableAt_const _, fun _ ↦ differentiableAt_const _, fun x ↦ ?_⟩
  by_cases hh : h = 0
  · subst hh
    have hm : momentCoeffOfConserved (conservedOfPrim 0 0 (0 : Fin N → ℝ)) = 0 := by
      ext i; simp [momentCoeffOfConserved]
    simp [ncMatrixOfConserved, velocityOfConserved, frictionSource, hm]
  · simp [hh]

/-- Integrated nonconservative, topographic, and friction contribution
$R(t, x) = \int_{\widehat{x}}^x [Q(U(t, \xi)) \partial_\xi U(t, \xi) + S(U(t, \xi)) +
P(U(t, \xi))]\,\mathrm{d}\xi$. -/
noncomputable def globalSourceIntegral {N : ℕ} (g ν lam : ℝ) (Z' : ℝ → ℝ)
    (U : ℝ → ℝ → Fin (N + 2) → ℝ) (xHat x t : ℝ) : Fin (N + 2) → ℝ :=
  ∫ ξ in xHat..x, globalSourceIntegrand g ν lam Z' U t ξ

theorem globalSourceIntegral_def {N : ℕ} (g ν lam : ℝ) (Z' : ℝ → ℝ)
    (U : ℝ → ℝ → Fin (N + 2) → ℝ) (xHat x t : ℝ) :
    globalSourceIntegral g ν lam Z' U xHat x t =
      ∫ ξ in xHat..x, globalSourceIntegrand g ν lam Z' U t ξ := rfl

@[simp] theorem globalSourceIntegral_self {N : ℕ} (g ν lam : ℝ) (Z' : ℝ → ℝ)
    (U : ℝ → ℝ → Fin (N + 2) → ℝ) (xHat t : ℝ) :
    globalSourceIntegral g ν lam Z' U xHat xHat t = 0 := by simp [globalSourceIntegral]

/-- Global flux $K(t, x) = F(U(t, x)) - R(t, x)$ casting the HSWLME system into
quasi-conservative form $\partial_t U + \partial_x K = 0$. -/
noncomputable def globalFlux {N : ℕ} (g ν lam : ℝ) (Z' : ℝ → ℝ)
    (U : ℝ → ℝ → Fin (N + 2) → ℝ) (xHat x t : ℝ) : Fin (N + 2) → ℝ :=
  flux g (U t x) - globalSourceIntegral g ν lam Z' U xHat x t

theorem globalFlux_def {N : ℕ} (g ν lam : ℝ) (Z' : ℝ → ℝ)
    (U : ℝ → ℝ → Fin (N + 2) → ℝ) (xHat x t : ℝ) :
    globalFlux g ν lam Z' U xHat x t =
      flux g (U t x) - globalSourceIntegral g ν lam Z' U xHat x t := rfl

@[simp] theorem globalFlux_self {N : ℕ} (g ν lam : ℝ) (Z' : ℝ → ℝ)
    (U : ℝ → ℝ → Fin (N + 2) → ℝ) (xHat t : ℝ) :
    globalFlux g ν lam Z' U xHat xHat t = flux g (U t xHat) := by simp [globalFlux]

/-- For a time-independent profile `U`, `globalFlux` is independent of `t`. -/
theorem globalFlux_const_time {N : ℕ} (g ν lam : ℝ) (Z' : ℝ → ℝ) (U : ℝ → Fin (N + 2) → ℝ)
    (xHat x t : ℝ) :
    globalFlux g ν lam Z' (fun _ y ↦ U y) xHat x t =
      globalFlux g ν lam Z' (fun _ y ↦ U y) xHat x 0 := rfl

/-- Spatial derivative of `globalSourceIntegral` when the source integrand is continuous on a
neighborhood `s ∈ 𝓝 x` containing the integration interval `uIcc xHat x`. -/
theorem hasDerivAt_globalSourceIntegral {N : ℕ} {g ν lam : ℝ} {Z' : ℝ → ℝ}
    {U : ℝ → ℝ → Fin (N + 2) → ℝ} {xHat x t : ℝ} {s : Set ℝ}
    (hc : ContinuousOn (globalSourceIntegrand g ν lam Z' U t) s)
    (hsub : Set.uIcc xHat x ⊆ s) (hs : s ∈ 𝓝 x) :
    HasDerivAt (fun y ↦ globalSourceIntegral g ν lam Z' U xHat y t)
      (globalSourceIntegrand g ν lam Z' U t x) x := by
  obtain ⟨u, huSub, huOpen, hxu⟩ := mem_nhds_iff.mp hs
  exact intervalIntegral.integral_hasDerivAt_right (hc.mono hsub).intervalIntegrable
    ((hc.mono huSub).stronglyMeasurableAtFilter huOpen x hxu) (hc.continuousAt hs)

/-- Spatial derivative of the global flux `K` when `y ↦ F(U(t, y))` has derivative `F'` at `x`
and the source integrand is continuous on a neighborhood `s ∈ 𝓝 x` containing `uIcc xHat x`. -/
theorem hasDerivAt_globalFlux {N : ℕ} {g ν lam : ℝ} {Z' : ℝ → ℝ}
    {U : ℝ → ℝ → Fin (N + 2) → ℝ} {xHat x t : ℝ} {F' : Fin (N + 2) → ℝ} {s : Set ℝ}
    (hF : HasDerivAt (fun y ↦ flux g (U t y)) F' x)
    (hc : ContinuousOn (globalSourceIntegrand g ν lam Z' U t) s)
    (hsub : Set.uIcc xHat x ⊆ s) (hs : s ∈ 𝓝 x) :
    HasDerivAt (fun y ↦ globalFlux g ν lam Z' U xHat y t)
      (F' - globalSourceIntegrand g ν lam Z' U t x) x :=
  hF.sub (hasDerivAt_globalSourceIntegral hc hsub hs)

/-- Under global spatial continuity of the source integrand and spatial differentiability of `U`
and `F ∘ U`, `U` is a classical HSWLME solution if and only if it satisfies the quasi-conservative
global-flux balance $\partial_t U + \partial_x K = 0$. -/
theorem isHSWLMESolution_iff_globalFlux {N : ℕ} (g ν lam : ℝ) (Z' : ℝ → ℝ)
    (U : ℝ → ℝ → Fin (N + 2) → ℝ) (xHat : ℝ)
    (hUt : ∀ t x : ℝ, DifferentiableAt ℝ (fun τ ↦ U τ x) t)
    (hUx : ∀ t x : ℝ, DifferentiableAt ℝ (U t) x)
    (hF : ∀ t x : ℝ, DifferentiableAt ℝ (fun y ↦ flux g (U t y)) x)
    (hc : ∀ t : ℝ, Continuous (globalSourceIntegrand g ν lam Z' U t)) :
    IsHSWLMESolution g ν lam Z' U ↔
      ∀ t x : ℝ,
        deriv (fun τ ↦ U τ x) t +
          deriv (fun y ↦ globalFlux g ν lam Z' U xHat y t) x = 0 := by
  have hK : ∀ t x : ℝ, deriv (fun y ↦ globalFlux g ν lam Z' U xHat y t) x =
      deriv (fun y ↦ flux g (U t y)) x - globalSourceIntegrand g ν lam Z' U t x := fun t x ↦
    (hasDerivAt_globalFlux (hF t x).hasDerivAt (hc t).continuousOn
      (Set.subset_univ _) Filter.univ_mem).deriv
  constructor
  · intro hSol t x; rw [hK t x, ← hSol.2.2.2 t x]; abel
  · intro hCons
    refine ⟨hUt, hUx, hF, fun t x ↦ ?_⟩
    have h0 := hCons t x; rw [hK t x] at h0; exact eq_of_sub_eq_zero (by rw [← h0]; abel)

/-- A spatially differentiable profile `U` is a classical steady state if and only if its global
flux `x ↦ globalFlux ... (fun _ y ↦ U y) xHat x 0` is spatially constant. -/
theorem isHSWLMESteadyState_iff_globalFlux_const {N : ℕ} (g ν lam : ℝ) (Z' : ℝ → ℝ)
    (U : ℝ → Fin (N + 2) → ℝ) (xHat : ℝ)
    (hU : ∀ x : ℝ, DifferentiableAt ℝ U x)
    (hc : Continuous (globalSourceIntegrand g ν lam Z' (fun _ y ↦ U y) 0)) :
    IsHSWLMESteadyState g ν lam Z' U ↔
      ∃ c : Fin (N + 2) → ℝ,
        ∀ x : ℝ, globalFlux g ν lam Z' (fun _ y ↦ U y) xHat x 0 = c := by
  let K : ℝ → Fin (N + 2) → ℝ := fun y ↦ globalFlux g ν lam Z' (fun _ z ↦ U z) xHat y 0
  let R : ℝ → Fin (N + 2) → ℝ := fun y ↦ globalSourceIntegral g ν lam Z' (fun _ z ↦ U z) xHat y 0
  have hR : ∀ x : ℝ, HasDerivAt R (globalSourceIntegrand g ν lam Z' (fun _ z ↦ U z) 0 x) x :=
    fun x ↦ hasDerivAt_globalSourceIntegral hc.continuousOn (Set.subset_univ _) Filter.univ_mem
  constructor
  · rintro ⟨_, hF, hEq⟩
    have hKderiv : ∀ y : ℝ, HasDerivAt K (deriv (fun z ↦ flux g (U z)) y -
        globalSourceIntegrand g ν lam Z' (fun _ z ↦ U z) 0 y) y := fun y ↦
      hasDerivAt_globalFlux (hF y).hasDerivAt hc.continuousOn (Set.subset_univ _) Filter.univ_mem
    refine ⟨K xHat, fun x ↦ _root_.is_const_of_deriv_eq_zero
      (fun y ↦ (hKderiv y).differentiableAt) (fun y ↦ ?_) x xHat⟩
    rw [(hKderiv y).deriv, hEq y]; dsimp [globalSourceIntegrand]; exact sub_self _
  · rintro ⟨c, hcEq⟩
    have hK : ∀ x : ℝ, HasDerivAt K 0 x := fun x ↦
      (hasDerivAt_const x c).congr_of_eventuallyEq (Eventually.of_forall hcEq)
    have hF : ∀ x : ℝ, HasDerivAt (fun y ↦ flux g (U y))
        (globalSourceIntegrand g ν lam Z' (fun _ z ↦ U z) 0 x) x := fun x ↦ by
      simpa [K, R, globalFlux] using ((hK x).add (hR x)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ (sub_add_cancel (flux g (U y)) (R y)).symm)
    refine ⟨hU, fun x ↦ (hF x).differentiableAt, fun x ↦ ?_⟩
    simpa [globalSourceIntegrand] using (hF x).deriv

end GlobalFlux

/-! ### 4. System Jacobian `∂F/∂U - Q` and Characteristic Polynomial -/

section SystemMatrix

/-- System matrix $\frac{\partial F}{\partial U} - Q$ evaluated at primitive variables
$(h, u, \alpha)$. -/
noncomputable def hswlmeSystemMatrix {N : ℕ} (g h u : ℝ) (α : Fin N → ℝ) :
    Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ :=
  Matrix.of <|
    Fin.cons (Fin.cons 0 (Fin.cons 1 (fun _ : Fin N ↦ 0)))
      (Fin.cons
        (Fin.cons (g * h - u ^ 2 - ∑ j : Fin N, (α j) ^ 2 / (2 * (j : ℝ) + 3))
          (Fin.cons (2 * u) (fun j : Fin N ↦ 2 * α j / (2 * (j : ℝ) + 3))))
        (fun i : Fin N ↦
          Fin.cons (-2 * u * α i) (Fin.cons (2 * α i) (fun j : Fin N ↦ if i = j then u else 0))))

theorem hswlmeSystemMatrix_def {N : ℕ} (g h u : ℝ) (α : Fin N → ℝ) :
    hswlmeSystemMatrix g h u α =
      Matrix.of
        (Fin.cons (Fin.cons 0 (Fin.cons 1 (fun _ : Fin N ↦ 0)))
          (Fin.cons
            (Fin.cons (g * h - u ^ 2 - ∑ j : Fin N, (α j) ^ 2 / (2 * (j : ℝ) + 3))
              (Fin.cons (2 * u) (fun j : Fin N ↦ 2 * α j / (2 * (j : ℝ) + 3))))
            (fun i : Fin N ↦
              Fin.cons (-2 * u * α i)
                (Fin.cons (2 * α i) (fun j : Fin N ↦ if i = j then u else 0))))) := rfl

@[simp, grind =] theorem hswlmeSystemMatrix_zero_zero {N : ℕ} (g h u : ℝ) (α : Fin N → ℝ) :
    hswlmeSystemMatrix g h u α 0 0 = 0 := rfl

@[simp, grind =] theorem hswlmeSystemMatrix_zero_one {N : ℕ} (g h u : ℝ) (α : Fin N → ℝ) :
    hswlmeSystemMatrix g h u α 0 1 = 1 := by
  rw [hswlmeSystemMatrix, Matrix.of_apply, ← Fin.succ_zero_eq_one, Fin.cons_zero, Fin.cons_succ,
    Fin.cons_zero]

@[simp, grind =] theorem hswlmeSystemMatrix_zero_succ_succ {N : ℕ} (g h u : ℝ) (α : Fin N → ℝ)
    (j : Fin N) : hswlmeSystemMatrix g h u α 0 j.succ.succ = 0 := by simp [hswlmeSystemMatrix]

@[simp, grind =] theorem hswlmeSystemMatrix_one_zero {N : ℕ} (g h u : ℝ) (α : Fin N → ℝ) :
    hswlmeSystemMatrix g h u α 1 0 =
      g * h - u ^ 2 - ∑ j : Fin N, (α j) ^ 2 / (2 * (j : ℝ) + 3) := by
  rw [hswlmeSystemMatrix, Matrix.of_apply, ← Fin.succ_zero_eq_one, Fin.cons_succ, Fin.cons_zero,
    Fin.cons_zero]

@[simp, grind =] theorem hswlmeSystemMatrix_one_one {N : ℕ} (g h u : ℝ) (α : Fin N → ℝ) :
    hswlmeSystemMatrix g h u α 1 1 = 2 * u := by
  rw [hswlmeSystemMatrix, Matrix.of_apply, ← Fin.succ_zero_eq_one, Fin.cons_succ, Fin.cons_zero,
    Fin.cons_succ, Fin.cons_zero]

@[simp, grind =] theorem hswlmeSystemMatrix_one_succ_succ {N : ℕ} (g h u : ℝ) (α : Fin N → ℝ)
    (j : Fin N) : hswlmeSystemMatrix g h u α 1 j.succ.succ = 2 * α j / (2 * (j : ℝ) + 3) := by
  rw [hswlmeSystemMatrix, Matrix.of_apply, ← Fin.succ_zero_eq_one, Fin.cons_succ, Fin.cons_zero,
    Fin.cons_succ, Fin.cons_succ]

@[simp, grind =] theorem hswlmeSystemMatrix_succ_succ_zero {N : ℕ} (g h u : ℝ) (α : Fin N → ℝ)
    (i : Fin N) :
    hswlmeSystemMatrix g h u α i.succ.succ 0 = -2 * u * α i := by simp [hswlmeSystemMatrix]

@[simp, grind =] theorem hswlmeSystemMatrix_succ_succ_one {N : ℕ} (g h u : ℝ) (α : Fin N → ℝ)
    (i : Fin N) : hswlmeSystemMatrix g h u α i.succ.succ 1 = 2 * α i := by
  rw [hswlmeSystemMatrix, Matrix.of_apply, Fin.cons_succ, Fin.cons_succ, ← Fin.succ_zero_eq_one,
    Fin.cons_succ, Fin.cons_zero]

@[simp, grind =] theorem hswlmeSystemMatrix_succ_succ_succ_succ {N : ℕ} (g h u : ℝ)
    (α : Fin N → ℝ) (i j : Fin N) :
    hswlmeSystemMatrix g h u α i.succ.succ j.succ.succ =
      if i = j then u else 0 := by simp [hswlmeSystemMatrix]

private abbrev coordProj {N : ℕ} (k : Fin (N + 2)) : (Fin (N + 2) → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 2) ↦ ℝ) k

private theorem hasFDerivAt_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hg0 : g x ≠ 0) :
    HasFDerivAt (fun y ↦ f y / g y) ((g x)⁻¹ • f' - (f x / g x ^ 2) • g') x := by
  have hinv := (hasFDerivAt_inv hg0).comp x hg
  refine ((hf.mul hinv).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ div_eq_mul_inv _ _)).congr_fderiv ?_
  ext dV
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  field_simp [hg0]; ring

private theorem hasFDerivAt_flux_one {N : ℕ} (g : ℝ) {h : ℝ} (hh : h ≠ 0) (u : ℝ)
    (α : Fin N → ℝ) :
    HasFDerivAt (fun V : Fin (N + 2) → ℝ ↦ flux g V 1)
      ((g * h - u ^ 2 - ∑ j : Fin N, (α j) ^ 2 / (2 * (j : ℝ) + 3)) • coordProj 0 +
        (2 * u) • coordProj 1 +
        ∑ j : Fin N, (2 * α j / (2 * (j : ℝ) + 3)) • coordProj j.succ.succ)
      (conservedOfPrim h u α) := by
  let U : Fin (N + 2) → ℝ := conservedOfPrim h u α
  have hp0 : HasFDerivAt (fun V ↦ V 0) (coordProj 0) U := (coordProj 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun V ↦ V 1) (coordProj 1) U := (coordProj 1).hasFDerivAt
  have hU0 : U 0 = h := conservedOfPrim_zero h u α
  have hU1 : U 1 = h * u := conservedOfPrim_one h u α
  have hq1 := hasFDerivAt_div (hp1.pow 2) hp0 (by rw [hU0]; exact hh)
  have hq2 := (hp0.pow 2).const_mul ((1 / 2 : ℝ) * g)
  have hq3 : HasFDerivAt
      (fun V : Fin (N + 2) → ℝ ↦ ∑ j : Fin N, V j.succ.succ ^ 2 / ((2 * (j : ℝ) + 3) * V 0))
      (∑ j : Fin N,
        (((2 * (j : ℝ) + 3) * U 0)⁻¹ • ((2 : ℝ) • U j.succ.succ • coordProj j.succ.succ) -
          (U j.succ.succ ^ 2 / ((2 * (j : ℝ) + 3) * U 0) ^ 2) •
            ((2 * (j : ℝ) + 3) • coordProj 0))) U := by
    refine HasFDerivAt.fun_sum fun j _ ↦ ?_
    simpa [pow_two, smul_smul] using hasFDerivAt_div
      ((coordProj j.succ.succ).hasFDerivAt.pow 2) (hp0.const_mul _)
      (mul_ne_zero (by positivity) (by rw [hU0]; exact hh))
  refine ((hq1.add hq2).add hq3).congr_of_eventuallyEq
      (Eventually.of_forall fun V ↦ by simp [flux_one]) |>.congr_fderiv ?_
  ext dV
  simp only [add_apply, sub_apply, smul_apply, sum_apply, smul_eq_mul, coordProj,
    ContinuousLinearMap.proj_apply]
  dsimp only [U]; rw [conservedOfPrim_zero, conservedOfPrim_one]
  simp_rw [conservedOfPrim_succ_succ]
  have hterm : ∀ j : Fin N,
      ((2 * (j : ℝ) + 3) * h)⁻¹ * (2 * (h * α j * dV j.succ.succ)) -
          (h * α j) ^ 2 / ((2 * (j : ℝ) + 3) * h) ^ 2 * ((2 * (j : ℝ) + 3) * dV 0) =
        (2 * α j / (2 * (j : ℝ) + 3)) * dV j.succ.succ -
          ((α j) ^ 2 / (2 * (j : ℝ) + 3)) * dV 0 := fun j ↦ by
    have hj : (2 * (j : ℝ) + 3) ≠ 0 := by positivity
    simp only [inv_eq_one_div]; field_simp [hh, hj]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]; field_simp [hh]; ring

private theorem hasFDerivAt_flux_succ_succ {N : ℕ} (g : ℝ) {h : ℝ} (hh : h ≠ 0) (u : ℝ)
    (α : Fin N → ℝ) (i : Fin N) :
    HasFDerivAt (fun V : Fin (N + 2) → ℝ ↦ flux g V i.succ.succ)
      ((-2 * u * α i) • coordProj 0 + (2 * α i) • coordProj 1 + (2 * u) • coordProj i.succ.succ)
      (conservedOfPrim h u α) := by
  let U : Fin (N + 2) → ℝ := conservedOfPrim h u α
  have hp0 : HasFDerivAt (fun V ↦ V 0) (coordProj 0) U := (coordProj 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun V ↦ V 1) (coordProj 1) U := (coordProj 1).hasFDerivAt
  have hnum : HasFDerivAt (fun V : Fin (N + 2) → ℝ ↦ 2 * V 1 * V i.succ.succ)
      ((2 : ℝ) • (U 1 • coordProj i.succ.succ + U i.succ.succ • coordProj 1)) U := by
    simpa [mul_assoc] using ((hp1.mul (coordProj i.succ.succ).hasFDerivAt).const_mul (2 : ℝ))
  refine (hasFDerivAt_div hnum hp0 (by dsimp [U]; exact hh)).congr_of_eventuallyEq
      (Eventually.of_forall fun V ↦ by simp [flux_succ_succ]) |>.congr_fderiv ?_
  ext dV; simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, coordProj,
    ContinuousLinearMap.proj_apply]
  dsimp only [U]; rw [conservedOfPrim_zero, conservedOfPrim_one, conservedOfPrim_succ_succ]
  field_simp [hh]; ring

/-- Fréchet differentiability of the conserved-variable physical flux `flux g` at
`conservedOfPrim h u α` when $h \neq 0$, with derivative equal to
`hswlmeSystemMatrix g h u α + ncMatrix u`. -/
theorem hasFDerivAt_flux {N : ℕ} (g : ℝ) {h : ℝ} (hh : h ≠ 0) (u : ℝ) (α : Fin N → ℝ) :
    HasFDerivAt (flux g)
      (Matrix.toLin' (hswlmeSystemMatrix g h u α + ncMatrix u)).toContinuousLinearMap
      (conservedOfPrim h u α) := by
  let L : (Fin (N + 2) → ℝ) →L[ℝ] (Fin (N + 2) → ℝ) :=
    (Matrix.toLin' (hswlmeSystemMatrix g h u α + ncMatrix u)).toContinuousLinearMap
  have hL : L = ContinuousLinearMap.pi (fun k ↦ coordProj k ∘L L) := by ext v k; rfl
  change HasFDerivAt (fun V k ↦ flux g V k) L (conservedOfPrim h u α)
  rw [hL, hasFDerivAt_pi]
  intro k
  refine Fin.cases ?_ (fun k1 ↦ Fin.cases ?_ (fun i ↦ ?_) k1) k
  · have h0 : HasFDerivAt (fun V : Fin (N + 2) → ℝ ↦ flux g V 0) (coordProj 1)
        (conservedOfPrim h u α) :=
      (coordProj 1).hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    convert h0 using 1; ext dV; simp [L, coordProj, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · rw [Fin.succ_zero_eq_one]
    convert hasFDerivAt_flux_one g hh u α using 1
    ext dV
    simp only [L, coordProj, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Matrix.add_apply, Fin.sum_univ_succ, hswlmeSystemMatrix_one_zero, ncMatrix_apply_one_left,
      add_zero, Fin.succ_zero_eq_one, hswlmeSystemMatrix_one_one, hswlmeSystemMatrix_one_succ_succ,
      add_apply, smul_apply, sum_apply, smul_eq_mul]; ring
  · convert hasFDerivAt_flux_succ_succ g hh u α i using 1
    ext dV
    simp only [L, coordProj, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Matrix.add_apply, Fin.sum_univ_succ, hswlmeSystemMatrix_succ_succ_zero,
      ncMatrix_apply_succ_succ, Fin.succ_ne_zero, ite_false, add_zero, Fin.succ_zero_eq_one,
      hswlmeSystemMatrix_succ_succ_one, Fin.succ_inj, hswlmeSystemMatrix_succ_succ_succ_succ,
      add_apply, smul_apply, smul_eq_mul]
    have hsum : (∑ j : Fin N,
        ((if i = j then u else 0) + if i = j then u else 0) * dV j.succ.succ) =
        2 * u * dV i.succ.succ := by
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simp [two_mul, add_mul]
    rw [hsum]; ring

/-- Differentiability of `flux g` at `conservedOfPrim h u α` whenever $h \neq 0$. -/
theorem differentiableAt_flux {N : ℕ} (g : ℝ) {h : ℝ} (hh : h ≠ 0) (u : ℝ) (α : Fin N → ℝ) :
    DifferentiableAt ℝ (flux g) (conservedOfPrim h u α) :=
  (hasFDerivAt_flux g hh u α).differentiableAt

/-- At `conservedOfPrim h u α` with $h \neq 0$, the matrix of `fderiv ℝ (flux g)` minus
`ncMatrix u` equals `hswlmeSystemMatrix g h u α`. -/
theorem fderiv_flux_sub_ncMatrix_eq_hswlmeSystemMatrix {N : ℕ} (g : ℝ) {h : ℝ} (hh : h ≠ 0)
    (u : ℝ) (α : Fin N → ℝ) :
    LinearMap.toMatrix' ((fderiv ℝ (flux g) (conservedOfPrim h u α)).toLinearMap) - ncMatrix u =
      hswlmeSystemMatrix g h u α := by
  rw [(hasFDerivAt_flux g hh u α).fderiv]
  have hlin :
      ((Matrix.toLin' (hswlmeSystemMatrix g h u α + ncMatrix u)).toContinuousLinearMap :
        (Fin (N + 2) → ℝ) →L[ℝ] Fin (N + 2) → ℝ).toLinearMap =
      Matrix.toLin' (hswlmeSystemMatrix g h u α + ncMatrix u) := by ext v k; rfl
  rw [hlin, LinearMap.toMatrix'_toLin']; exact add_sub_cancel_right _ _

private noncomputable def elimUpper {N : ℕ} (u μ : ℝ) (α : Fin N → ℝ) :
    Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ :=
  Matrix.of <| Fin.cons (Fin.cons 1 (Fin.cons 0 (fun _ : Fin N ↦ 0)))
    (Fin.cons (Fin.cons 0 (Fin.cons 1 (fun k : Fin N ↦ 2 * α k / ((2 * (k : ℝ) + 3) * (μ - u)))))
      (fun i : Fin N ↦ Fin.cons 0 (Fin.cons 0 (fun j : Fin N ↦ if i = j then 1 else 0))))

private theorem elimUpper_isUpperTriangular {N : ℕ} (u μ : ℝ) (α : Fin N → ℝ) :
    (elimUpper u μ α).IsUpperTriangular := by
  intro i j hij; change j.val < i.val at hij; revert hij
  refine Fin.cases (fun hij ↦ by simp only [Fin.val_zero] at hij; omega)
    (fun i1 ↦ Fin.cases ?_ (fun k ↦ ?_) i1) i
  · refine Fin.cases
      (fun _ ↦ by rw [elimUpper, Matrix.of_apply, Fin.cons_succ, Fin.cons_zero, Fin.cons_zero])
      (fun j1 hij ↦ by simp only [Fin.val_succ, Fin.val_zero] at hij; omega) j
  · refine Fin.cases
      (fun _ ↦ by rw [elimUpper, Matrix.of_apply, Fin.cons_succ, Fin.cons_succ, Fin.cons_zero])
      (fun j1 ↦ Fin.cases (fun _ ↦ by
        rw [elimUpper, Matrix.of_apply, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ, Fin.cons_zero])
        (fun l hij ↦ by
          rw [elimUpper, Matrix.of_apply, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ,
            Fin.cons_succ]; simp only [ite_eq_right_iff]
          intro hkl; subst hkl; exact absurd hij (lt_irrefl _)) j1) j

private theorem elimUpper_det {N : ℕ} (u μ : ℝ) (α : Fin N → ℝ) : (elimUpper u μ α).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (elimUpper_isUpperTriangular u μ α)]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  refine Fin.cases rfl (fun i1 ↦ Fin.cases ?_ (fun k ↦ by simp [elimUpper]) i1) i
  rw [elimUpper, Matrix.of_apply, Fin.cons_succ, Fin.cons_zero, Fin.cons_succ, Fin.cons_zero]

private theorem det_scalar_sub_hswlmeSystemMatrix_ne {N : ℕ} (g h u : ℝ) (α : Fin N → ℝ)
    {μ : ℝ} (hμ : μ ≠ u) :
    (μ • (1 : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ) - hswlmeSystemMatrix g h u α).det =
      (μ - u) ^ N *
        ((μ - u) ^ 2 - (g * h + ∑ i : Fin N, 3 * (α i) ^ 2 / (2 * (i : ℝ) + 3))) := by
  let A : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ :=
    μ • (1 : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ) - hswlmeSystemMatrix g h u α
  let B : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ := elimUpper u μ α * A
  have hdet_eq : A.det = B.det := by rw [← one_mul A.det, ← elimUpper_det u μ α, ← Matrix.det_mul]
  have hB0 : ∀ j, B 0 j = A 0 j := fun j ↦ by
    dsimp [B]; rw [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]; simp [elimUpper]
  have hBk : ∀ (k : Fin N) j, B k.succ.succ j = A k.succ.succ j := fun k j ↦ by
    dsimp [B]; rw [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [elimUpper, Matrix.of_apply, Fin.cons_succ, Fin.cons_zero, zero_mul, zero_add]
    rw [Finset.sum_eq_single k (fun m _ hmk ↦ by simp [hmk.symm])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]; simp
  have hB1 : ∀ j, B 1 j = A 1 j +
      ∑ m : Fin N, (2 * α m / ((2 * (m : ℝ) + 3) * (μ - u))) * A m.succ.succ j := fun j ↦ by
    dsimp [B]; rw [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ, ← Fin.succ_zero_eq_one]
    simp [elimUpper]
  let p : Fin (N + 2) → Prop := fun i ↦ i.val < 2
  have hsu : μ - u ≠ 0 := sub_ne_zero.mpr hμ
  have hB_blk : ∀ i, p i → ∀ j, ¬p j → B i j = 0 := by
    have hj_succ : ∀ j : Fin (N + 2), ¬p j → ∃ l : Fin N, j = l.succ.succ := fun j ↦
      Fin.cases (fun h ↦ False.elim (h (by simp [p])))
        (fun j1 ↦ Fin.cases (fun h ↦ False.elim (h (by simp [p]))) (fun l _ ↦ ⟨l, rfl⟩) j1) j
    intro i hi j hj; rcases hj_succ j hj with ⟨l, rfl⟩; revert hi
    refine Fin.cases (fun _ ↦ ?_) (fun i1 ↦ Fin.cases (fun _ ↦ ?_) (fun k hi ↦ ?_) i1) i
    · rw [hB0]; simp [A, (Fin.succ_ne_zero _).symm]
    · rw [Fin.succ_zero_eq_one, hB1]
      have hl0 : (2 * (l : ℝ) + 3) ≠ 0 := by positivity
      have hsum : (∑ m : Fin N,
          (2 * α m / ((2 * (m : ℝ) + 3) * (μ - u))) * A m.succ.succ l.succ.succ) =
          2 * α l / (2 * (l : ℝ) + 3) := by
        rw [Finset.sum_eq_single l (fun m _ hml ↦ by simp [A, hml])
          (fun hl ↦ absurd (Finset.mem_univ l) hl)]
        simp only [A, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          ite_true, hswlmeSystemMatrix_succ_succ_succ_succ]; field_simp [hl0, hsu]
      have hne : (1 : Fin (N + 2)) ≠ l.succ.succ := by
        rw [← Fin.succ_zero_eq_one]; exact fun h ↦ Fin.succ_ne_zero l (Fin.succ_inj.mp h).symm
      rw [hsum]; simp [A, hne]
    · exact False.elim (by simp [p] at hi)
  have hB_det := Matrix.twoBlockTriangular_det' B p hB_blk
  let e2 : Fin 2 ≃ { i : Fin (N + 2) // p i } :=
    { toFun := fun k ↦ if k = 0 then ⟨0, by simp [p]⟩ else ⟨1, by simp [p]⟩
      invFun := fun ⟨i, _⟩ ↦ if i = 0 then 0 else 1
      left_inv := fun k ↦ by fin_cases k <;> simp
      right_inv := fun ⟨i, hi⟩ ↦ Subtype.ext <| by
        revert hi
        refine Fin.cases (fun _ ↦ by simp) (fun i1 ↦ Fin.cases (fun _ ↦ by simp)
          (fun k hi ↦ False.elim (by simp [p] at hi)) i1) i }
  let eN : Fin N ≃ { i : Fin (N + 2) // ¬p i } :=
    { toFun := fun i ↦ ⟨i.succ.succ, by simp [p]⟩
      invFun := fun ⟨i, hi⟩ ↦ ⟨i.val - 2, by have : 2 ≤ i.val := Nat.le_of_not_lt hi; omega⟩
      left_inv := fun i ↦ Fin.ext (by simp)
      right_inv := fun ⟨i, hi⟩ ↦ Subtype.ext <| Fin.ext (by
        have : 2 ≤ i.val := Nat.le_of_not_lt hi; simp; omega) }
  have hBlk1 : (B.toSquareBlockProp p).det =
      (μ - u) ^ 2 - (g * h + ∑ i : Fin N, 3 * (α i) ^ 2 / (2 * (i : ℝ) + 3)) := by
    rw [← Matrix.det_reindex_self e2.symm, Matrix.det_fin_two]
    have h00 : B 0 0 = μ := by rw [hB0]; simp [A]
    have h01 : B 0 1 = -1 := by rw [hB0]; simp [A]
    have h10 : B 1 0 = -g * h + u ^ 2 + ∑ j : Fin N, (α j) ^ 2 / (2 * (j : ℝ) + 3) +
        ∑ j : Fin N, 4 * u * (α j) ^ 2 / ((2 * (j : ℝ) + 3) * (μ - u)) := by
      rw [hB1]
      have hsum : (∑ j : Fin N, (2 * α j / ((2 * (j : ℝ) + 3) * (μ - u))) * A j.succ.succ 0) =
          ∑ j : Fin N, 4 * u * (α j) ^ 2 / ((2 * (j : ℝ) + 3) * (μ - u)) :=
        Finset.sum_congr rfl fun j _ ↦ by
          simp only [A, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
            Fin.succ_ne_zero, ite_false, hswlmeSystemMatrix_succ_succ_zero]; ring
      rw [hsum]; simp only [A, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        one_ne_zero, ite_false, hswlmeSystemMatrix_one_zero]; ring
    have h11 : B 1 1 =
        μ - 2 * u - ∑ j : Fin N, 4 * (α j) ^ 2 / ((2 * (j : ℝ) + 3) * (μ - u)) := by
      rw [hB1]
      have hsum : (∑ j : Fin N, (2 * α j / ((2 * (j : ℝ) + 3) * (μ - u))) * A j.succ.succ 1) =
          -(∑ j : Fin N, 4 * (α j) ^ 2 / ((2 * (j : ℝ) + 3) * (μ - u))) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj1 : j.succ.succ ≠ (1 : Fin (N + 2)) := fun hj ↦ by
          rw [← Fin.succ_zero_eq_one] at hj; exact Fin.succ_ne_zero j (Fin.succ_inj.mp hj)
        simp only [A, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          hj1, ite_false, hswlmeSystemMatrix_succ_succ_one]; ring
      rw [hsum]; simp only [A, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        ite_true, hswlmeSystemMatrix_one_one]; ring
    change B 0 0 * B 1 1 - B 0 1 * B 1 0 = _
    rw [h00, h01, h10, h11]
    have hcomb : μ * (∑ j : Fin N, 4 * (α j) ^ 2 / ((2 * (j : ℝ) + 3) * (μ - u))) -
        ∑ j : Fin N, 4 * u * (α j) ^ 2 / ((2 * (j : ℝ) + 3) * (μ - u)) -
        ∑ j : Fin N, (α j) ^ 2 / (2 * (j : ℝ) + 3) =
        ∑ j : Fin N, 3 * (α j) ^ 2 / (2 * (j : ℝ) + 3) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : (2 * (j : ℝ) + 3) ≠ 0 := by positivity
      field_simp [hj, hsu]; ring
    linear_combination -hcomb
  have hBlk2 : (B.toSquareBlockProp (fun i ↦ ¬p i)).det = (μ - u) ^ N := by
    rw [← Matrix.det_reindex_self eN.symm]
    have hdiag : Matrix.reindex eN.symm eN.symm (B.toSquareBlockProp fun i ↦ ¬p i) =
        Matrix.diagonal (fun _ : Fin N ↦ μ - u) := by
      ext k l; change B k.succ.succ l.succ.succ = _; rw [hBk k l.succ.succ]
      by_cases hkl : k = l
      · simp [A, hkl]
      · have hne : k.succ.succ ≠ l.succ.succ := fun h ↦ hkl (Fin.succ_inj.mp (Fin.succ_inj.mp h))
        simp [A, hkl, hne]
    rw [hdiag, Matrix.det_diagonal]; simp
  rw [hdet_eq, hB_det, hBlk1, hBlk2, mul_comm]

/-- Exact characteristic polynomial of `hswlmeSystemMatrix g h u α`:
$$\det(\mu I - (\partial F/\partial U - Q)) =
(\mu - u)^N \Big((\mu - u)^2 - \bigl(g h + \sum_{i=1}^N \frac{3\alpha_i^2}{2i+1}\bigr)\Big).$$ -/
theorem det_scalar_sub_hswlmeSystemMatrix {N : ℕ} (g h u : ℝ) (α : Fin N → ℝ) (μ : ℝ) :
    (μ • (1 : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ) - hswlmeSystemMatrix g h u α).det =
      (μ - u) ^ N *
        ((μ - u) ^ 2 - (g * h + ∑ i : Fin N, 3 * (α i) ^ 2 / (2 * (i : ℝ) + 3))) := by
  have hf : Continuous (fun ν : ℝ ↦
      (ν • (1 : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ) - hswlmeSystemMatrix g h u α).det) :=
    Continuous.matrix_det (continuous_matrix fun _ _ ↦
      (continuous_id.smul continuous_const).sub continuous_const)
  have hr : Continuous (fun ν : ℝ ↦
      (ν - u) ^ N * ((ν - u) ^ 2 - (g * h + ∑ i : Fin N, 3 * (α i) ^ 2 / (2 * (i : ℝ) + 3)))) :=
    ((continuous_id.sub continuous_const).pow N).mul
      (((continuous_id.sub continuous_const).pow 2).sub continuous_const)
  have hdense : Dense {ν : ℝ | ν ≠ u} := by
    change Dense ({u} : Set ℝ)ᶜ; rw [dense_iff_closure_eq, closure_compl_singleton]
  exact congrFun (hf.ext_on hdense hr fun ν hν ↦ det_scalar_sub_hswlmeSystemMatrix_ne g h u α hν) μ

/-- Every real eigenvalue $\mu$ of $\partial F/\partial U - Q$ (with $g h \ge 0$) is bounded by
the characteristic wave speeds $u \pm c$, where
$c = \sqrt{g h + \sum_{i=1}^N \frac{3 \alpha_i^2}{2 i + 1}}$. -/
theorem abs_sub_vel_le_waveSpeed_of_det_eq_zero {N : ℕ} {g h u : ℝ} {α : Fin N → ℝ} {μ : ℝ}
    (hgh : 0 ≤ g * h)
    (hdet : (μ • (1 : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ) -
      hswlmeSystemMatrix g h u α).det = 0) :
    u - Real.sqrt (g * h + ∑ i : Fin N, 3 * (α i) ^ 2 / (2 * (i : ℝ) + 3)) ≤ μ ∧
      μ ≤ u + Real.sqrt (g * h + ∑ i : Fin N, 3 * (α i) ^ 2 / (2 * (i : ℝ) + 3)) := by
  let s : ℝ := g * h + ∑ i : Fin N, 3 * (α i) ^ 2 / (2 * (i : ℝ) + 3)
  let c : ℝ := Real.sqrt s
  have hs : 0 ≤ s := add_nonneg hgh (Finset.sum_nonneg fun i _ ↦ by positivity)
  have hc : 0 ≤ c := Real.sqrt_nonneg s
  rw [det_scalar_sub_hswlmeSystemMatrix] at hdet
  rcases mul_eq_zero.mp hdet with hPow | hQuad
  · rw [sub_eq_zero.mp (eq_zero_of_pow_eq_zero hPow)]
    exact ⟨sub_le_self u hc, le_add_of_nonneg_right hc⟩
  · have hsq : (μ - u) ^ 2 = c ^ 2 := by rw [Real.sq_sqrt hs]; exact sub_eq_zero.mp hQuad
    have habs : |μ - u| = c := by
      rw [← abs_of_nonneg hc]; exact (sq_eq_sq_iff_abs_eq_abs (μ - u) c).mp hsq
    have hle : -c ≤ μ - u ∧ μ - u ≤ c := abs_le.mp habs.le; exact ⟨by linarith, by linarith⟩

/-- The upper wave speed $u + \sqrt{g h + \sum_{i=1}^N \frac{3\alpha_i^2}{2i+1}}$ is a root of
the characteristic polynomial of `hswlmeSystemMatrix g h u α` whenever $g h \ge 0$. -/
theorem det_vel_add_waveSpeed_sub_hswlmeSystemMatrix {N : ℕ} {g h : ℝ} (hgh : 0 ≤ g * h)
    (u : ℝ) (α : Fin N → ℝ) :
    ((u + Real.sqrt (g * h + ∑ i : Fin N, 3 * (α i) ^ 2 / (2 * (i : ℝ) + 3))) •
        (1 : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ) - hswlmeSystemMatrix g h u α).det = 0 := by
  rw [det_scalar_sub_hswlmeSystemMatrix, add_sub_cancel_left, Real.sq_sqrt
    (add_nonneg hgh (Finset.sum_nonneg fun i _ ↦ by positivity)), sub_self, mul_zero]

/-- The lower wave speed $u - \sqrt{g h + \sum_{i=1}^N \frac{3\alpha_i^2}{2i+1}}$ is a root of
the characteristic polynomial of `hswlmeSystemMatrix g h u α` whenever $g h \ge 0$. -/
theorem det_vel_sub_waveSpeed_sub_hswlmeSystemMatrix {N : ℕ} {g h : ℝ} (hgh : 0 ≤ g * h)
    (u : ℝ) (α : Fin N → ℝ) :
    ((u - Real.sqrt (g * h + ∑ i : Fin N, 3 * (α i) ^ 2 / (2 * (i : ℝ) + 3))) •
        (1 : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ) - hswlmeSystemMatrix g h u α).det = 0 := by
  rw [det_scalar_sub_hswlmeSystemMatrix, sub_sub_cancel_left, neg_sq, Real.sq_sqrt
    (add_nonneg hgh (Finset.sum_nonneg fun i _ ↦ by positivity)), sub_self, mul_zero]

end SystemMatrix

end Papers.arxiv_2505_23144
