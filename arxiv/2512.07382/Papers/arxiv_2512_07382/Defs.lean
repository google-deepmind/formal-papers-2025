module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei D. Polyanin, "Two-dimensional
   nonlinear Schrödinger equations with potential and dispersion given by arbitrary functions:
   Reductions and exact solutions", arXiv:2512.07382 (v2), https://arxiv.org/abs/2512.07382v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Core Definitions for Two-Dimensional Nonlinear Schrödinger Equations

This module introduces the spatial and temporal partial derivative operators, the two-dimensional
Cartesian and polar Laplace operators, the exponential amplitude-phase representation, and the
solution predicates for the two-dimensional nonlinear Schrödinger equations with arbitrary
dispersion and potential functions.

## Main declarations

- `pdx`, `pdy`, `pdt`: First-order partial derivatives with respect to `x`, `y`, and `t`.
- `laplacian2D`: Two-dimensional Cartesian Laplacian `u_{xx} + u_{yy}`.
- `laplacian2D_eq_laplacian`, `laplacian2D_eq_laplacian_at_time`: Equivalence between `laplacian2D`
  and `Δ` on `EuclideanSpace ℝ (Fin 2)` for `C^2` functions.
- `radialOp`: Polar radial differential operator `ρ⁻¹ (ρ u_ρ)_ρ`.
- `polarWave`: Complex wave function `w = r exp(i φ)`.
- `SolvesNLSE2D`, `SolvesNLSE2DOn`, `SolvesNLSE2DStandard`, `SolvesNLSE2DStandardOn`: Solution
  predicates for the general and standard two-dimensional nonlinear Schrödinger equations globally
  and on arbitrary domains.
- `SolvesCartesianPolarSystem`, `SolvesCartesianPolarSystemOn`, `SolvesPolarCoordSystem`,
  `SolvesPolarCoordSystemOn`, `SolvesRadialNLSE2D`, `SolvesRadialNLSE2DOn`,
  `SolvesRadialNLSE2DStandard`, `SolvesRadialNLSE2DStandardOn`, `SolvesRadialPolarSystem`,
  `SolvesRadialPolarSystemOn`: Real amplitude-phase PDE systems and radially symmetric reductions.

## Source correspondence

- `SolvesNLSE2DStandard`, `SolvesNLSE2D`: Equations `(eq00a)` and `(eq00b)` in Section 2.1 of
  `Polyanin_arXiv_2026.03.02v2.tex` (`arXiv:2512.07382v2`).
- `polarWave`, `SolvesCartesianPolarSystem`: Equations `(eq02)` and `(eq04)` in Section 2.2.
- `SolvesPolarCoordSystem`: System `(eq04ab)` in Section 4.1.
- `SolvesRadialNLSE2DStandard`, `SolvesRadialNLSE2D`, `SolvesRadialPolarSystem`: Equations
  `(eq01b)`, `(eq01c)`, and `(eq04b)` in Section 4.2.

## Formalization notes

None in the definitions themselves; see `Papers/arxiv_2512_07382/README.md` (`## Formalization
Notes`) for source sign discrepancies in Section 4.3 (`(eq91*)`, `(eq93xx)`, and `(eq93)`) and
Section 3.3 (`(eq600)` boundary behavior and `(eq51)`).
-/

public section

namespace Papers.arxiv_2512_07382

open scoped InnerProductSpace Laplacian

section Operators

variable {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]

/-- Partial derivative with respect to the first spatial coordinate `x`. -/
noncomputable def pdx (u : ℝ → ℝ → ℝ → α) (x y t : ℝ) : α :=
  deriv (fun x' ↦ u x' y t) x

/-- Partial derivative with respect to the second spatial coordinate `y`. -/
noncomputable def pdy (u : ℝ → ℝ → ℝ → α) (x y t : ℝ) : α :=
  deriv (fun y' ↦ u x y' t) y

/-- Partial derivative with respect to the time variable `t`. -/
noncomputable def pdt (u : ℝ → ℝ → ℝ → α) (x y t : ℝ) : α :=
  deriv (fun t' ↦ u x y t') t

/-- Two-dimensional Cartesian Laplacian `u_{xx} + u_{yy}`. -/
noncomputable def laplacian2D (u : ℝ → ℝ → ℝ → α) (x y t : ℝ) : α :=
  pdx (pdx u) x y t + pdy (pdy u) x y t

theorem pdx_def :
    (pdx : (ℝ → ℝ → ℝ → α) → ℝ → ℝ → ℝ → α) =
      fun u x y t ↦ deriv (fun x' ↦ u x' y t) x := by
  unfold pdx; rfl

@[simp]
theorem pdx_apply (u : ℝ → ℝ → ℝ → α) (x y t : ℝ) :
    pdx u x y t = deriv (fun x' ↦ u x' y t) x := by
  unfold pdx; rfl

theorem pdy_def :
    (pdy : (ℝ → ℝ → ℝ → α) → ℝ → ℝ → ℝ → α) =
      fun u x y t ↦ deriv (fun y' ↦ u x y' t) y := by
  unfold pdy; rfl

@[simp]
theorem pdy_apply (u : ℝ → ℝ → ℝ → α) (x y t : ℝ) :
    pdy u x y t = deriv (fun y' ↦ u x y' t) y := by
  unfold pdy; rfl

theorem pdt_def :
    (pdt : (ℝ → ℝ → ℝ → α) → ℝ → ℝ → ℝ → α) =
      fun u x y t ↦ deriv (fun t' ↦ u x y t') t := by
  unfold pdt; rfl

@[simp]
theorem pdt_apply (u : ℝ → ℝ → ℝ → α) (x y t : ℝ) :
    pdt u x y t = deriv (fun t' ↦ u x y t') t := by
  unfold pdt; rfl

theorem laplacian2D_def :
    (laplacian2D : (ℝ → ℝ → ℝ → α) → ℝ → ℝ → ℝ → α) =
      fun u x y t ↦ pdx (pdx u) x y t + pdy (pdy u) x y t := by
  unfold laplacian2D; rfl

@[simp]
theorem laplacian2D_apply (u : ℝ → ℝ → ℝ → α) (x y t : ℝ) :
    laplacian2D u x y t = pdx (pdx u) x y t + pdy (pdy u) x y t := by
  unfold laplacian2D; rfl

theorem pdx_eq_of_hasDerivAt {u : ℝ → ℝ → ℝ → α} {x y t : ℝ} {d : α}
    (h : HasDerivAt (fun x' ↦ u x' y t) d x) : pdx u x y t = d := by
  rw [pdx_apply, h.deriv]

theorem pdy_eq_of_hasDerivAt {u : ℝ → ℝ → ℝ → α} {x y t : ℝ} {d : α}
    (h : HasDerivAt (fun y' ↦ u x y' t) d y) : pdy u x y t = d := by
  rw [pdy_apply, h.deriv]

theorem pdt_eq_of_hasDerivAt {u : ℝ → ℝ → ℝ → α} {x y t : ℝ} {d : α}
    (h : HasDerivAt (fun t' ↦ u x y t') d t) : pdt u x y t = d := by
  rw [pdt_apply, h.deriv]

theorem pdx_const (c : α) (x y t : ℝ) : pdx (fun _ _ _ ↦ c) x y t = 0 := by
  simp [pdx_apply]

theorem pdy_const (c : α) (x y t : ℝ) : pdy (fun _ _ _ ↦ c) x y t = 0 := by
  simp [pdy_apply]

theorem pdt_const (c : α) (x y t : ℝ) : pdt (fun _ _ _ ↦ c) x y t = 0 := by
  simp [pdt_apply]

theorem laplacian2D_const (c : α) (x y t : ℝ) : laplacian2D (fun _ _ _ ↦ c) x y t = 0 := by
  simp [laplacian2D_apply, pdx_def, pdy_def]

theorem pdx_only_y_t (u : ℝ → ℝ → α) (x y t : ℝ) : pdx (fun _ y' t' ↦ u y' t') x y t = 0 := by
  simp [pdx_apply]

theorem pdy_only_x_t (u : ℝ → ℝ → α) (x y t : ℝ) : pdy (fun x' _ t' ↦ u x' t') x y t = 0 := by
  simp [pdy_apply]

theorem pdt_only_x_y (u : ℝ → ℝ → α) (x y t : ℝ) : pdt (fun x' y' _ ↦ u x' y') x y t = 0 := by
  simp [pdt_apply]

theorem pdx_only_x (f : ℝ → α) (x y t : ℝ) : pdx (fun x' _ _ ↦ f x') x y t = deriv f x := by
  simp [pdx_apply]

theorem pdy_only_y (f : ℝ → α) (x y t : ℝ) : pdy (fun _ y' _ ↦ f y') x y t = deriv f y := by
  simp [pdy_apply]

theorem pdt_only_t (f : ℝ → α) (x y t : ℝ) : pdt (fun _ _ t' ↦ f t') x y t = deriv f t := by
  simp [pdt_apply]

theorem laplacian2D_only_x (f : ℝ → α) (x y t : ℝ) :
    laplacian2D (fun x' _ _ ↦ f x') x y t = deriv (deriv f) x := by
  rw [laplacian2D_apply, pdx_def, pdy_def]
  simp

theorem laplacian2D_only_y (f : ℝ → α) (x y t : ℝ) :
    laplacian2D (fun _ y' _ ↦ f y') x y t = deriv (deriv f) y := by
  rw [laplacian2D_apply, pdx_def, pdy_def]
  simp

/-- Bridge between `laplacian2D` and `InnerProductSpace.laplacianWithin` (`Δ`) on
`EuclideanSpace ℝ (Fin 2)` for a `C^2` map `U`. -/
theorem laplacian2D_eq_laplacian {U : EuclideanSpace ℝ (Fin 2) → α}
    (hU : ContDiff ℝ 2 U) (x y : ℝ) :
    laplacian2D (fun x' y' _ ↦ U !₂[x', y']) x y 0 = Δ U !₂[x, y] := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hD1 : ContDiff ℝ 1 (fderiv ℝ U) := hU.fderiv_right (by norm_num)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ U) !₂[x, y] :=
    (hD1.differentiable (by norm_num)).differentiableAt
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdiff, Fin.sum_univ_two]
  have hb0 : b 0 = !₂[1, 0] := by
    ext i
    fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply]
  have hb1 : b 1 = !₂[0, 1] := by
    ext i
    fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply]
  have hline0_aux : ∀ s : ℝ, s • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) + !₂[0, y] = !₂[s, y] := by
    intro s; ext i; fin_cases i <;> simp
  have hline1_aux : ∀ s : ℝ, !₂[x, 0] + s • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) = !₂[x, s] := by
    intro s; ext i; fin_cases i <;> simp
  have hγ0 : ∀ s : ℝ,
      HasDerivAt (fun t : ℝ ↦ (!₂[t, y] : EuclideanSpace ℝ (Fin 2))) !₂[1, 0] s := by
    intro s
    have h := ((hasDerivAt_id s).smul_const (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))).add_const
      (!₂[0, y] : EuclideanSpace ℝ (Fin 2))
    simpa [hline0_aux] using h
  have hγ1 : ∀ s : ℝ,
      HasDerivAt (fun t : ℝ ↦ (!₂[x, t] : EuclideanSpace ℝ (Fin 2))) !₂[0, 1] s := by
    intro s
    have h := (((hasDerivAt_id s).smul_const (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))).const_add
      (!₂[x, 0] : EuclideanSpace ℝ (Fin 2)))
    simpa [hline1_aux] using h
  have hline0 : ∀ x' : ℝ,
      deriv (fun s ↦ U !₂[s, y]) x' = fderiv ℝ U !₂[x', y] !₂[1, 0] := fun x' ↦
    ((hU.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt x'
      (hγ0 x')).deriv
  have hline1 : ∀ y' : ℝ,
      deriv (fun s ↦ U !₂[x, s]) y' = fderiv ℝ U !₂[x, y'] !₂[0, 1] := fun y' ↦
    ((hU.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt y'
      (hγ1 y')).deriv
  have hd0 : deriv (fun x' ↦ deriv (fun s ↦ U !₂[s, y]) x') x =
      fderiv ℝ (fun p ↦ fderiv ℝ U p !₂[1, 0]) !₂[x, y] !₂[1, 0] := by
    have hfun : (fun x' ↦ deriv (fun s ↦ U !₂[s, y]) x') =
        (fun p ↦ fderiv ℝ U p !₂[1, 0]) ∘ (fun s : ℝ ↦ (!₂[s, y] : EuclideanSpace ℝ (Fin 2))) :=
      funext hline0
    rw [hfun]
    have houter : DifferentiableAt ℝ (fun p ↦ fderiv ℝ U p !₂[1, 0]) !₂[x, y] :=
      hdiff.clm_apply (differentiableAt_const _)
    exact (houter.hasFDerivAt.comp_hasDerivAt x (hγ0 x)).deriv
  have hd1 : deriv (fun y' ↦ deriv (fun s ↦ U !₂[x, s]) y') y =
      fderiv ℝ (fun p ↦ fderiv ℝ U p !₂[0, 1]) !₂[x, y] !₂[0, 1] := by
    have hfun : (fun y' ↦ deriv (fun s ↦ U !₂[x, s]) y') =
        (fun p ↦ fderiv ℝ U p !₂[0, 1]) ∘ (fun s : ℝ ↦ (!₂[x, s] : EuclideanSpace ℝ (Fin 2))) :=
      funext hline1
    rw [hfun]
    have houter : DifferentiableAt ℝ (fun p ↦ fderiv ℝ U p !₂[0, 1]) !₂[x, y] :=
      hdiff.clm_apply (differentiableAt_const _)
    exact (houter.hasFDerivAt.comp_hasDerivAt y (hγ1 y)).deriv
  simp only [laplacian2D_apply, pdx_apply, pdy_apply, hb0, hb1]
  rw [hd0, hd1]

/-- Time-slice bridge between `laplacian2D` and `Δ` on `EuclideanSpace ℝ (Fin 2)` for a
time-dependent map `U` that is `C^2` in space at time `t`. -/
theorem laplacian2D_eq_laplacian_at_time {U : EuclideanSpace ℝ (Fin 2) → ℝ → α}
    {t : ℝ} (hU : ContDiff ℝ 2 (fun p ↦ U p t)) (x y : ℝ) :
    laplacian2D (fun x' y' t' ↦ U !₂[x', y'] t') x y t =
      Δ (fun p ↦ U p t) !₂[x, y] := by
  simpa [laplacian2D_apply, pdx_apply, pdy_apply] using laplacian2D_eq_laplacian hU x y

end Operators

section Equations

/-- Polar radial second-order differential operator `ρ⁻¹ (ρ u_ρ)_ρ`. -/
noncomputable def radialOp (u : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  ρ⁻¹ * deriv (fun r ↦ r * deriv u r) ρ

theorem radialOp_def :
    radialOp = fun (u : ℝ → ℝ) (ρ : ℝ) ↦ ρ⁻¹ * deriv (fun r ↦ r * deriv u r) ρ := by
  unfold radialOp; rfl

@[simp]
theorem radialOp_apply (u : ℝ → ℝ) (ρ : ℝ) :
    radialOp u ρ = ρ⁻¹ * deriv (fun r ↦ r * deriv u r) ρ := by
  unfold radialOp; rfl

theorem radialOp_eq_of_hasDerivAt {u : ℝ → ℝ} {ρ d : ℝ}
    (h : HasDerivAt (fun r ↦ r * deriv u r) d ρ) : radialOp u ρ = ρ⁻¹ * d := by
  rw [radialOp_apply, h.deriv]

/-- Exponential amplitude-phase representation `w(x, y, t) = r(x, y, t) exp(i φ(x, y, t))`. -/
noncomputable def polarWave (r φ : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℂ :=
  (r x y t : ℂ) * Complex.exp ((φ x y t : ℂ) * Complex.I)

theorem polarWave_def :
    polarWave = fun r φ x y t ↦ (r x y t : ℂ) * Complex.exp ((φ x y t : ℂ) * Complex.I) := by
  unfold polarWave; rfl

@[simp]
theorem polarWave_apply (r φ : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    polarWave r φ x y t = (r x y t : ℂ) * Complex.exp ((φ x y t : ℂ) * Complex.I) := by
  unfold polarWave; rfl

theorem norm_polarWave (r φ : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    ‖polarWave r φ x y t‖ = |r x y t| := by
  rw [polarWave_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_exp_ofReal_mul_I, mul_one]

theorem norm_polarWave_of_nonneg {r φ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ} (hr : 0 ≤ r x y t) :
    ‖polarWave r φ x y t‖ = r x y t := by
  rw [norm_polarWave, abs_of_nonneg hr]

/-- Two-dimensional nonlinear Schrödinger equation with arbitrary dispersion `f` and
potential `g`: `i w_t + Δ[f(|w|) w] + g(|w|) w = 0`, together with pointwise `t`-differentiability
of `w` and spatial `C^2` regularity of `f(|w|) w` in `x` and `y`. -/
def SolvesNLSE2D (f g : ℝ → ℝ) (w : ℝ → ℝ → ℝ → ℂ) : Prop :=
  let H := fun x' y' t' ↦ (f ‖w x' y' t'‖ : ℂ) * w x' y' t'
  ∀ x y t : ℝ,
    DifferentiableAt ℝ (fun t' ↦ w x y t') t ∧
    ContDiffAt ℝ 2 (fun x' ↦ H x' y t) x ∧
    ContDiffAt ℝ 2 (fun y' ↦ H x y' t) y ∧
    Complex.I * pdt w x y t + laplacian2D H x y t + (g ‖w x y t‖ : ℂ) * w x y t = 0

theorem solvesNLSE2D_iff (f g : ℝ → ℝ) (w : ℝ → ℝ → ℝ → ℂ) :
    SolvesNLSE2D f g w ↔
      let H := fun x' y' t' ↦ (f ‖w x' y' t'‖ : ℂ) * w x' y' t'
      ∀ x y t : ℝ,
        DifferentiableAt ℝ (fun t' ↦ w x y t') t ∧
        ContDiffAt ℝ 2 (fun x' ↦ H x' y t) x ∧
        ContDiffAt ℝ 2 (fun y' ↦ H x y' t) y ∧
        Complex.I * pdt w x y t + laplacian2D H x y t + (g ‖w x y t‖ : ℂ) * w x y t = 0 := by
  unfold SolvesNLSE2D; rfl

/-- Standard two-dimensional nonlinear Schrödinger equation with unit dispersion:
`i w_t + Δ w + g(|w|) w = 0`, together with pointwise `t`-differentiability and spatial `C^2`
regularity of `w` in `x` and `y`. -/
def SolvesNLSE2DStandard (g : ℝ → ℝ) (w : ℝ → ℝ → ℝ → ℂ) : Prop :=
  ∀ x y t : ℝ,
    DifferentiableAt ℝ (fun t' ↦ w x y t') t ∧
    ContDiffAt ℝ 2 (fun x' ↦ w x' y t) x ∧
    ContDiffAt ℝ 2 (fun y' ↦ w x y' t) y ∧
    Complex.I * pdt w x y t + laplacian2D w x y t + (g ‖w x y t‖ : ℂ) * w x y t = 0

theorem solvesNLSE2DStandard_iff (g : ℝ → ℝ) (w : ℝ → ℝ → ℝ → ℂ) :
    SolvesNLSE2DStandard g w ↔
      ∀ x y t : ℝ,
        DifferentiableAt ℝ (fun t' ↦ w x y t') t ∧
        ContDiffAt ℝ 2 (fun x' ↦ w x' y t) x ∧
        ContDiffAt ℝ 2 (fun y' ↦ w x y' t) y ∧
        Complex.I * pdt w x y t + laplacian2D w x y t + (g ‖w x y t‖ : ℂ) * w x y t = 0 := by
  unfold SolvesNLSE2DStandard; rfl

/-- Equivalent real amplitude-phase PDE system in Cartesian coordinates `(x, y, t)`
with `h = r f(r)`, together with pointwise `t`-differentiability of `r, φ` and spatial `C^2`
regularity of `h, φ` in `x` and `y`. -/
def SolvesCartesianPolarSystem (f g : ℝ → ℝ) (r φ : ℝ → ℝ → ℝ → ℝ) : Prop :=
  let h := fun x y t ↦ r x y t * f (r x y t)
  ∀ x y t : ℝ,
    DifferentiableAt ℝ (fun t' ↦ r x y t') t ∧
    DifferentiableAt ℝ (fun t' ↦ φ x y t') t ∧
    ContDiffAt ℝ 2 (fun x' ↦ h x' y t) x ∧
    ContDiffAt ℝ 2 (fun y' ↦ h x y' t) y ∧
    ContDiffAt ℝ 2 (fun x' ↦ φ x' y t) x ∧
    ContDiffAt ℝ 2 (fun y' ↦ φ x y' t) y ∧
    -r x y t * pdt φ x y t + laplacian2D h x y t -
        h x y t * (pdx φ x y t ^ 2 + pdy φ x y t ^ 2) +
        r x y t * g (r x y t) = 0 ∧
      pdt r x y t + 2 * (pdx h x y t * pdx φ x y t + pdy h x y t * pdy φ x y t) +
        h x y t * laplacian2D φ x y t = 0

theorem solvesCartesianPolarSystem_iff (f g : ℝ → ℝ) (r φ : ℝ → ℝ → ℝ → ℝ) :
    SolvesCartesianPolarSystem f g r φ ↔
      let h := fun x y t ↦ r x y t * f (r x y t)
      ∀ x y t : ℝ,
        DifferentiableAt ℝ (fun t' ↦ r x y t') t ∧
        DifferentiableAt ℝ (fun t' ↦ φ x y t') t ∧
        ContDiffAt ℝ 2 (fun x' ↦ h x' y t) x ∧
        ContDiffAt ℝ 2 (fun y' ↦ h x y' t) y ∧
        ContDiffAt ℝ 2 (fun x' ↦ φ x' y t) x ∧
        ContDiffAt ℝ 2 (fun y' ↦ φ x y' t) y ∧
        -r x y t * pdt φ x y t + laplacian2D h x y t -
            h x y t * (pdx φ x y t ^ 2 + pdy φ x y t ^ 2) +
            r x y t * g (r x y t) = 0 ∧
          pdt r x y t + 2 * (pdx h x y t * pdx φ x y t + pdy h x y t * pdy φ x y t) +
            h x y t * laplacian2D φ x y t = 0 := by
  unfold SolvesCartesianPolarSystem; rfl

/-- Real amplitude-phase PDE system in polar coordinates `(ρ, θ, t)` for `ρ > 0`,
together with pointwise `t`-differentiability of `r, φ` and spatial `C^2` regularity of `h, φ`
in `ρ` and `θ`. Here `pdx` denotes `∂_ρ`, `pdy` denotes `∂_θ`, and `pdt` denotes `∂_t`. -/
def SolvesPolarCoordSystem (f g : ℝ → ℝ) (r φ : ℝ → ℝ → ℝ → ℝ) : Prop :=
  let h := fun ρ θ t ↦ r ρ θ t * f (r ρ θ t)
  ∀ ρ θ t : ℝ, 0 < ρ →
    DifferentiableAt ℝ (fun t' ↦ r ρ θ t') t ∧
    DifferentiableAt ℝ (fun t' ↦ φ ρ θ t') t ∧
    ContDiffAt ℝ 2 (fun ρ' ↦ h ρ' θ t) ρ ∧
    ContDiffAt ℝ 2 (fun θ' ↦ h ρ θ' t) θ ∧
    ContDiffAt ℝ 2 (fun ρ' ↦ φ ρ' θ t) ρ ∧
    ContDiffAt ℝ 2 (fun θ' ↦ φ ρ θ' t) θ ∧
    -r ρ θ t * pdt φ ρ θ t + radialOp (fun ρ' ↦ h ρ' θ t) ρ +
        ρ⁻¹ ^ 2 * pdy (pdy h) ρ θ t -
        h ρ θ t * (pdx φ ρ θ t ^ 2 + ρ⁻¹ ^ 2 * pdy φ ρ θ t ^ 2) +
        r ρ θ t * g (r ρ θ t) = 0 ∧
      pdt r ρ θ t +
        2 * (pdx h ρ θ t * pdx φ ρ θ t + ρ⁻¹ ^ 2 * pdy h ρ θ t * pdy φ ρ θ t) +
        h ρ θ t * (radialOp (fun ρ' ↦ φ ρ' θ t) ρ + ρ⁻¹ ^ 2 * pdy (pdy φ) ρ θ t) = 0

theorem solvesPolarCoordSystem_iff (f g : ℝ → ℝ) (r φ : ℝ → ℝ → ℝ → ℝ) :
    SolvesPolarCoordSystem f g r φ ↔
      let h := fun ρ θ t ↦ r ρ θ t * f (r ρ θ t)
      ∀ ρ θ t : ℝ, 0 < ρ →
        DifferentiableAt ℝ (fun t' ↦ r ρ θ t') t ∧
        DifferentiableAt ℝ (fun t' ↦ φ ρ θ t') t ∧
        ContDiffAt ℝ 2 (fun ρ' ↦ h ρ' θ t) ρ ∧
        ContDiffAt ℝ 2 (fun θ' ↦ h ρ θ' t) θ ∧
        ContDiffAt ℝ 2 (fun ρ' ↦ φ ρ' θ t) ρ ∧
        ContDiffAt ℝ 2 (fun θ' ↦ φ ρ θ' t) θ ∧
        -r ρ θ t * pdt φ ρ θ t + radialOp (fun ρ' ↦ h ρ' θ t) ρ +
            ρ⁻¹ ^ 2 * pdy (pdy h) ρ θ t -
            h ρ θ t * (pdx φ ρ θ t ^ 2 + ρ⁻¹ ^ 2 * pdy φ ρ θ t ^ 2) +
            r ρ θ t * g (r ρ θ t) = 0 ∧
          pdt r ρ θ t +
            2 * (pdx h ρ θ t * pdx φ ρ θ t + ρ⁻¹ ^ 2 * pdy h ρ θ t * pdy φ ρ θ t) +
            h ρ θ t * (radialOp (fun ρ' ↦ φ ρ' θ t) ρ + ρ⁻¹ ^ 2 * pdy (pdy φ) ρ θ t) = 0 := by
  unfold SolvesPolarCoordSystem; rfl

/-- Radially symmetric two-dimensional nonlinear Schrödinger equation with arbitrary dispersion
`f` and potential `g` for `ρ > 0`, together with pointwise `t`-differentiability of `w` and
radial `C^2` regularity of `f(|w|) w`. -/
def SolvesRadialNLSE2D (f g : ℝ → ℝ) (w : ℝ → ℝ → ℂ) : Prop :=
  ∀ ρ t : ℝ, 0 < ρ →
    DifferentiableAt ℝ (fun t' ↦ w ρ t') t ∧
    ContDiffAt ℝ 2 (fun ρ' ↦ (f ‖w ρ' t‖ : ℂ) * w ρ' t) ρ ∧
    Complex.I * deriv (fun t' ↦ w ρ t') t +
      ρ⁻¹ * deriv (fun ρ' ↦ ρ' * deriv (fun ρ'' ↦ (f ‖w ρ'' t‖ : ℂ) * w ρ'' t) ρ') ρ +
      (g ‖w ρ t‖ : ℂ) * w ρ t = 0

theorem solvesRadialNLSE2D_iff (f g : ℝ → ℝ) (w : ℝ → ℝ → ℂ) :
    SolvesRadialNLSE2D f g w ↔
      ∀ ρ t : ℝ, 0 < ρ →
        DifferentiableAt ℝ (fun t' ↦ w ρ t') t ∧
        ContDiffAt ℝ 2 (fun ρ' ↦ (f ‖w ρ' t‖ : ℂ) * w ρ' t) ρ ∧
        Complex.I * deriv (fun t' ↦ w ρ t') t +
          ρ⁻¹ * deriv (fun ρ' ↦ ρ' * deriv (fun ρ'' ↦ (f ‖w ρ'' t‖ : ℂ) * w ρ'' t) ρ') ρ +
          (g ‖w ρ t‖ : ℂ) * w ρ t = 0 := by
  unfold SolvesRadialNLSE2D; rfl

/-- Standard radially symmetric two-dimensional nonlinear Schrödinger equation with unit
dispersion for `ρ > 0`, together with pointwise `t`-differentiability and radial `C^2` regularity
of `w`. -/
def SolvesRadialNLSE2DStandard (g : ℝ → ℝ) (w : ℝ → ℝ → ℂ) : Prop :=
  ∀ ρ t : ℝ, 0 < ρ →
    DifferentiableAt ℝ (fun t' ↦ w ρ t') t ∧
    ContDiffAt ℝ 2 (fun ρ' ↦ w ρ' t) ρ ∧
    Complex.I * deriv (fun t' ↦ w ρ t') t +
      ρ⁻¹ * deriv (fun ρ' ↦ ρ' * deriv (fun ρ'' ↦ w ρ'' t) ρ') ρ +
      (g ‖w ρ t‖ : ℂ) * w ρ t = 0

theorem solvesRadialNLSE2DStandard_iff (g : ℝ → ℝ) (w : ℝ → ℝ → ℂ) :
    SolvesRadialNLSE2DStandard g w ↔
      ∀ ρ t : ℝ, 0 < ρ →
        DifferentiableAt ℝ (fun t' ↦ w ρ t') t ∧
        ContDiffAt ℝ 2 (fun ρ' ↦ w ρ' t) ρ ∧
        Complex.I * deriv (fun t' ↦ w ρ t') t +
          ρ⁻¹ * deriv (fun ρ' ↦ ρ' * deriv (fun ρ'' ↦ w ρ'' t) ρ') ρ +
          (g ‖w ρ t‖ : ℂ) * w ρ t = 0 := by
  unfold SolvesRadialNLSE2DStandard; rfl

/-- Radially symmetric real amplitude-phase PDE system in `(ρ, t)` for `ρ > 0`, together with
pointwise `t`-differentiability of `r, φ` and radial `C^2` regularity of `h, φ`. -/
def SolvesRadialPolarSystem (f g : ℝ → ℝ) (r φ : ℝ → ℝ → ℝ) : Prop :=
  let h := fun ρ t ↦ r ρ t * f (r ρ t)
  ∀ ρ t : ℝ, 0 < ρ →
    DifferentiableAt ℝ (fun t' ↦ r ρ t') t ∧
    DifferentiableAt ℝ (fun t' ↦ φ ρ t') t ∧
    ContDiffAt ℝ 2 (fun ρ' ↦ h ρ' t) ρ ∧
    ContDiffAt ℝ 2 (fun ρ' ↦ φ ρ' t) ρ ∧
    -r ρ t * deriv (fun t' ↦ φ ρ t') t + radialOp (fun ρ' ↦ h ρ' t) ρ -
        h ρ t * deriv (fun ρ' ↦ φ ρ' t) ρ ^ 2 + r ρ t * g (r ρ t) = 0 ∧
      deriv (fun t' ↦ r ρ t') t +
        2 * deriv (fun ρ' ↦ h ρ' t) ρ * deriv (fun ρ' ↦ φ ρ' t) ρ +
        h ρ t * radialOp (fun ρ' ↦ φ ρ' t) ρ = 0

theorem solvesRadialPolarSystem_iff (f g : ℝ → ℝ) (r φ : ℝ → ℝ → ℝ) :
    SolvesRadialPolarSystem f g r φ ↔
      let h := fun ρ t ↦ r ρ t * f (r ρ t)
      ∀ ρ t : ℝ, 0 < ρ →
        DifferentiableAt ℝ (fun t' ↦ r ρ t') t ∧
        DifferentiableAt ℝ (fun t' ↦ φ ρ t') t ∧
        ContDiffAt ℝ 2 (fun ρ' ↦ h ρ' t) ρ ∧
        ContDiffAt ℝ 2 (fun ρ' ↦ φ ρ' t) ρ ∧
        -r ρ t * deriv (fun t' ↦ φ ρ t') t + radialOp (fun ρ' ↦ h ρ' t) ρ -
            h ρ t * deriv (fun ρ' ↦ φ ρ' t) ρ ^ 2 + r ρ t * g (r ρ t) = 0 ∧
          deriv (fun t' ↦ r ρ t') t +
            2 * deriv (fun ρ' ↦ h ρ' t) ρ * deriv (fun ρ' ↦ φ ρ' t) ρ +
            h ρ t * radialOp (fun ρ' ↦ φ ρ' t) ρ = 0 := by
  unfold SolvesRadialPolarSystem; rfl

/-- Domain-restricted solution predicate for the general two-dimensional nonlinear Schrödinger
equation on a spacetime set `Ω ⊆ ℝ × ℝ × ℝ`, including pointwise `t`-differentiability of `w`
and spatial `C^2` regularity of `f(|w|) w` in `x` and `y`. -/
def SolvesNLSE2DOn (f g : ℝ → ℝ) (Ω : Set (ℝ × ℝ × ℝ)) (w : ℝ → ℝ → ℝ → ℂ) : Prop :=
  let H := fun x' y' t' ↦ (f ‖w x' y' t'‖ : ℂ) * w x' y' t'
  ∀ x y t : ℝ, (x, y, t) ∈ Ω →
    DifferentiableAt ℝ (fun t' ↦ w x y t') t ∧
    ContDiffAt ℝ 2 (fun x' ↦ H x' y t) x ∧
    ContDiffAt ℝ 2 (fun y' ↦ H x y' t) y ∧
    Complex.I * pdt w x y t + laplacian2D H x y t + (g ‖w x y t‖ : ℂ) * w x y t = 0

theorem solvesNLSE2DOn_iff (f g : ℝ → ℝ) (Ω : Set (ℝ × ℝ × ℝ)) (w : ℝ → ℝ → ℝ → ℂ) :
    SolvesNLSE2DOn f g Ω w ↔
      let H := fun x' y' t' ↦ (f ‖w x' y' t'‖ : ℂ) * w x' y' t'
      ∀ x y t : ℝ, (x, y, t) ∈ Ω →
        DifferentiableAt ℝ (fun t' ↦ w x y t') t ∧
        ContDiffAt ℝ 2 (fun x' ↦ H x' y t) x ∧
        ContDiffAt ℝ 2 (fun y' ↦ H x y' t) y ∧
        Complex.I * pdt w x y t + laplacian2D H x y t + (g ‖w x y t‖ : ℂ) * w x y t = 0 := by
  unfold SolvesNLSE2DOn; rfl

theorem solvesNLSE2D_iff_on_univ (f g : ℝ → ℝ) (w : ℝ → ℝ → ℝ → ℂ) :
    SolvesNLSE2D f g w ↔ SolvesNLSE2DOn f g Set.univ w := by
  simp [solvesNLSE2D_iff, solvesNLSE2DOn_iff]

/-- Domain-restricted solution predicate for the standard two-dimensional nonlinear Schrödinger
equation (`f ≡ 1`) on `Ω ⊆ ℝ × ℝ × ℝ`, including pointwise `t`-differentiability and spatial
`C^2` regularity of `w` in `x` and `y`. -/
def SolvesNLSE2DStandardOn (g : ℝ → ℝ) (Ω : Set (ℝ × ℝ × ℝ)) (w : ℝ → ℝ → ℝ → ℂ) : Prop :=
  ∀ x y t : ℝ, (x, y, t) ∈ Ω →
    DifferentiableAt ℝ (fun t' ↦ w x y t') t ∧
    ContDiffAt ℝ 2 (fun x' ↦ w x' y t) x ∧
    ContDiffAt ℝ 2 (fun y' ↦ w x y' t) y ∧
    Complex.I * pdt w x y t + laplacian2D w x y t + (g ‖w x y t‖ : ℂ) * w x y t = 0

theorem solvesNLSE2DStandardOn_iff (g : ℝ → ℝ) (Ω : Set (ℝ × ℝ × ℝ)) (w : ℝ → ℝ → ℝ → ℂ) :
    SolvesNLSE2DStandardOn g Ω w ↔
      ∀ x y t : ℝ, (x, y, t) ∈ Ω →
        DifferentiableAt ℝ (fun t' ↦ w x y t') t ∧
        ContDiffAt ℝ 2 (fun x' ↦ w x' y t) x ∧
        ContDiffAt ℝ 2 (fun y' ↦ w x y' t) y ∧
        Complex.I * pdt w x y t + laplacian2D w x y t + (g ‖w x y t‖ : ℂ) * w x y t = 0 := by
  unfold SolvesNLSE2DStandardOn; rfl

theorem solvesNLSE2DStandard_iff_on_univ (g : ℝ → ℝ) (w : ℝ → ℝ → ℝ → ℂ) :
    SolvesNLSE2DStandard g w ↔ SolvesNLSE2DStandardOn g Set.univ w := by
  simp [solvesNLSE2DStandard_iff, solvesNLSE2DStandardOn_iff]

theorem solvesNLSE2DOn_one_iff (g : ℝ → ℝ) (Ω : Set (ℝ × ℝ × ℝ)) (w : ℝ → ℝ → ℝ → ℂ) :
    SolvesNLSE2DOn (fun _ ↦ 1) g Ω w ↔ SolvesNLSE2DStandardOn g Ω w := by
  simp [solvesNLSE2DOn_iff, solvesNLSE2DStandardOn_iff]

theorem solvesNLSE2D_one_iff (g : ℝ → ℝ) (w : ℝ → ℝ → ℝ → ℂ) :
    SolvesNLSE2D (fun _ ↦ 1) g w ↔ SolvesNLSE2DStandard g w := by
  simp [solvesNLSE2D_iff, solvesNLSE2DStandard_iff]

/-- Domain-restricted Cartesian real amplitude-phase PDE system on `Ω ⊆ ℝ × ℝ × ℝ`, including
pointwise `t`-differentiability of `r, φ` and spatial `C^2` regularity of `h, φ`. -/
def SolvesCartesianPolarSystemOn (f g : ℝ → ℝ) (Ω : Set (ℝ × ℝ × ℝ))
    (r φ : ℝ → ℝ → ℝ → ℝ) : Prop :=
  let h := fun x y t ↦ r x y t * f (r x y t)
  ∀ x y t : ℝ, (x, y, t) ∈ Ω →
    DifferentiableAt ℝ (fun t' ↦ r x y t') t ∧
    DifferentiableAt ℝ (fun t' ↦ φ x y t') t ∧
    ContDiffAt ℝ 2 (fun x' ↦ h x' y t) x ∧
    ContDiffAt ℝ 2 (fun y' ↦ h x y' t) y ∧
    ContDiffAt ℝ 2 (fun x' ↦ φ x' y t) x ∧
    ContDiffAt ℝ 2 (fun y' ↦ φ x y' t) y ∧
    -r x y t * pdt φ x y t + laplacian2D h x y t -
        h x y t * (pdx φ x y t ^ 2 + pdy φ x y t ^ 2) +
        r x y t * g (r x y t) = 0 ∧
      pdt r x y t + 2 * (pdx h x y t * pdx φ x y t + pdy h x y t * pdy φ x y t) +
        h x y t * laplacian2D φ x y t = 0

theorem solvesCartesianPolarSystemOn_iff (f g : ℝ → ℝ) (Ω : Set (ℝ × ℝ × ℝ))
    (r φ : ℝ → ℝ → ℝ → ℝ) :
    SolvesCartesianPolarSystemOn f g Ω r φ ↔
      let h := fun x y t ↦ r x y t * f (r x y t)
      ∀ x y t : ℝ, (x, y, t) ∈ Ω →
        DifferentiableAt ℝ (fun t' ↦ r x y t') t ∧
        DifferentiableAt ℝ (fun t' ↦ φ x y t') t ∧
        ContDiffAt ℝ 2 (fun x' ↦ h x' y t) x ∧
        ContDiffAt ℝ 2 (fun y' ↦ h x y' t) y ∧
        ContDiffAt ℝ 2 (fun x' ↦ φ x' y t) x ∧
        ContDiffAt ℝ 2 (fun y' ↦ φ x y' t) y ∧
        -r x y t * pdt φ x y t + laplacian2D h x y t -
            h x y t * (pdx φ x y t ^ 2 + pdy φ x y t ^ 2) +
            r x y t * g (r x y t) = 0 ∧
          pdt r x y t + 2 * (pdx h x y t * pdx φ x y t + pdy h x y t * pdy φ x y t) +
            h x y t * laplacian2D φ x y t = 0 := by
  unfold SolvesCartesianPolarSystemOn; rfl

theorem solvesCartesianPolarSystem_iff_on_univ (f g : ℝ → ℝ) (r φ : ℝ → ℝ → ℝ → ℝ) :
    SolvesCartesianPolarSystem f g r φ ↔ SolvesCartesianPolarSystemOn f g Set.univ r φ := by
  simp [solvesCartesianPolarSystem_iff, solvesCartesianPolarSystemOn_iff]

/-- Domain-restricted polar-coordinate real amplitude-phase PDE system on `Ω ⊆ ℝ × ℝ × ℝ`
(intersected with `ρ > 0`), including pointwise `t`-differentiability of `r, φ` and spatial `C^2`
regularity of `h, φ` in `ρ` and `θ`. Here `pdx` denotes `∂_ρ`, `pdy` denotes `∂_θ`, and `pdt`
denotes `∂_t`. -/
def SolvesPolarCoordSystemOn (f g : ℝ → ℝ) (Ω : Set (ℝ × ℝ × ℝ))
    (r φ : ℝ → ℝ → ℝ → ℝ) : Prop :=
  let h := fun ρ θ t ↦ r ρ θ t * f (r ρ θ t)
  ∀ ρ θ t : ℝ, 0 < ρ → (ρ, θ, t) ∈ Ω →
    DifferentiableAt ℝ (fun t' ↦ r ρ θ t') t ∧
    DifferentiableAt ℝ (fun t' ↦ φ ρ θ t') t ∧
    ContDiffAt ℝ 2 (fun ρ' ↦ h ρ' θ t) ρ ∧
    ContDiffAt ℝ 2 (fun θ' ↦ h ρ θ' t) θ ∧
    ContDiffAt ℝ 2 (fun ρ' ↦ φ ρ' θ t) ρ ∧
    ContDiffAt ℝ 2 (fun θ' ↦ φ ρ θ' t) θ ∧
    -r ρ θ t * pdt φ ρ θ t + radialOp (fun ρ' ↦ h ρ' θ t) ρ +
        ρ⁻¹ ^ 2 * pdy (pdy h) ρ θ t -
        h ρ θ t * (pdx φ ρ θ t ^ 2 + ρ⁻¹ ^ 2 * pdy φ ρ θ t ^ 2) +
        r ρ θ t * g (r ρ θ t) = 0 ∧
      pdt r ρ θ t +
        2 * (pdx h ρ θ t * pdx φ ρ θ t + ρ⁻¹ ^ 2 * pdy h ρ θ t * pdy φ ρ θ t) +
        h ρ θ t * (radialOp (fun ρ' ↦ φ ρ' θ t) ρ + ρ⁻¹ ^ 2 * pdy (pdy φ) ρ θ t) = 0

theorem solvesPolarCoordSystemOn_iff (f g : ℝ → ℝ) (Ω : Set (ℝ × ℝ × ℝ))
    (r φ : ℝ → ℝ → ℝ → ℝ) :
    SolvesPolarCoordSystemOn f g Ω r φ ↔
      let h := fun ρ θ t ↦ r ρ θ t * f (r ρ θ t)
      ∀ ρ θ t : ℝ, 0 < ρ → (ρ, θ, t) ∈ Ω →
        DifferentiableAt ℝ (fun t' ↦ r ρ θ t') t ∧
        DifferentiableAt ℝ (fun t' ↦ φ ρ θ t') t ∧
        ContDiffAt ℝ 2 (fun ρ' ↦ h ρ' θ t) ρ ∧
        ContDiffAt ℝ 2 (fun θ' ↦ h ρ θ' t) θ ∧
        ContDiffAt ℝ 2 (fun ρ' ↦ φ ρ' θ t) ρ ∧
        ContDiffAt ℝ 2 (fun θ' ↦ φ ρ θ' t) θ ∧
        -r ρ θ t * pdt φ ρ θ t + radialOp (fun ρ' ↦ h ρ' θ t) ρ +
            ρ⁻¹ ^ 2 * pdy (pdy h) ρ θ t -
            h ρ θ t * (pdx φ ρ θ t ^ 2 + ρ⁻¹ ^ 2 * pdy φ ρ θ t ^ 2) +
            r ρ θ t * g (r ρ θ t) = 0 ∧
          pdt r ρ θ t +
            2 * (pdx h ρ θ t * pdx φ ρ θ t + ρ⁻¹ ^ 2 * pdy h ρ θ t * pdy φ ρ θ t) +
            h ρ θ t * (radialOp (fun ρ' ↦ φ ρ' θ t) ρ + ρ⁻¹ ^ 2 * pdy (pdy φ) ρ θ t) = 0 := by
  unfold SolvesPolarCoordSystemOn; rfl

theorem solvesPolarCoordSystem_iff_on_univ (f g : ℝ → ℝ) (r φ : ℝ → ℝ → ℝ → ℝ) :
    SolvesPolarCoordSystem f g r φ ↔ SolvesPolarCoordSystemOn f g Set.univ r φ := by
  simp [solvesPolarCoordSystem_iff, solvesPolarCoordSystemOn_iff]

/-- Domain-restricted radially symmetric two-dimensional NLSE on `Ω ⊆ ℝ × ℝ` (with `ρ > 0`),
including pointwise `t`-differentiability of `w` and radial `C^2` regularity of `f(|w|) w`. -/
def SolvesRadialNLSE2DOn (f g : ℝ → ℝ) (Ω : Set (ℝ × ℝ)) (w : ℝ → ℝ → ℂ) : Prop :=
  ∀ ρ t : ℝ, 0 < ρ → (ρ, t) ∈ Ω →
    DifferentiableAt ℝ (fun t' ↦ w ρ t') t ∧
    ContDiffAt ℝ 2 (fun ρ' ↦ (f ‖w ρ' t‖ : ℂ) * w ρ' t) ρ ∧
    Complex.I * deriv (fun t' ↦ w ρ t') t +
      ρ⁻¹ * deriv (fun ρ' ↦ ρ' * deriv (fun ρ'' ↦ (f ‖w ρ'' t‖ : ℂ) * w ρ'' t) ρ') ρ +
      (g ‖w ρ t‖ : ℂ) * w ρ t = 0

theorem solvesRadialNLSE2DOn_iff (f g : ℝ → ℝ) (Ω : Set (ℝ × ℝ)) (w : ℝ → ℝ → ℂ) :
    SolvesRadialNLSE2DOn f g Ω w ↔
      ∀ ρ t : ℝ, 0 < ρ → (ρ, t) ∈ Ω →
        DifferentiableAt ℝ (fun t' ↦ w ρ t') t ∧
        ContDiffAt ℝ 2 (fun ρ' ↦ (f ‖w ρ' t‖ : ℂ) * w ρ' t) ρ ∧
        Complex.I * deriv (fun t' ↦ w ρ t') t +
          ρ⁻¹ * deriv (fun ρ' ↦ ρ' * deriv (fun ρ'' ↦ (f ‖w ρ'' t‖ : ℂ) * w ρ'' t) ρ') ρ +
          (g ‖w ρ t‖ : ℂ) * w ρ t = 0 := by
  unfold SolvesRadialNLSE2DOn; rfl

theorem solvesRadialNLSE2D_iff_on_univ (f g : ℝ → ℝ) (w : ℝ → ℝ → ℂ) :
    SolvesRadialNLSE2D f g w ↔ SolvesRadialNLSE2DOn f g Set.univ w := by
  simp [solvesRadialNLSE2D_iff, solvesRadialNLSE2DOn_iff]

/-- Domain-restricted standard radially symmetric two-dimensional NLSE (`f ≡ 1`) on `Ω ⊆ ℝ × ℝ`,
including pointwise `t`-differentiability and radial `C^2` regularity of `w`. -/
def SolvesRadialNLSE2DStandardOn (g : ℝ → ℝ) (Ω : Set (ℝ × ℝ)) (w : ℝ → ℝ → ℂ) : Prop :=
  ∀ ρ t : ℝ, 0 < ρ → (ρ, t) ∈ Ω →
    DifferentiableAt ℝ (fun t' ↦ w ρ t') t ∧
    ContDiffAt ℝ 2 (fun ρ' ↦ w ρ' t) ρ ∧
    Complex.I * deriv (fun t' ↦ w ρ t') t +
      ρ⁻¹ * deriv (fun ρ' ↦ ρ' * deriv (fun ρ'' ↦ w ρ'' t) ρ') ρ +
      (g ‖w ρ t‖ : ℂ) * w ρ t = 0

theorem solvesRadialNLSE2DStandardOn_iff (g : ℝ → ℝ) (Ω : Set (ℝ × ℝ)) (w : ℝ → ℝ → ℂ) :
    SolvesRadialNLSE2DStandardOn g Ω w ↔
      ∀ ρ t : ℝ, 0 < ρ → (ρ, t) ∈ Ω →
        DifferentiableAt ℝ (fun t' ↦ w ρ t') t ∧
        ContDiffAt ℝ 2 (fun ρ' ↦ w ρ' t) ρ ∧
        Complex.I * deriv (fun t' ↦ w ρ t') t +
          ρ⁻¹ * deriv (fun ρ' ↦ ρ' * deriv (fun ρ'' ↦ w ρ'' t) ρ') ρ +
          (g ‖w ρ t‖ : ℂ) * w ρ t = 0 := by
  unfold SolvesRadialNLSE2DStandardOn; rfl

theorem solvesRadialNLSE2DStandard_iff_on_univ (g : ℝ → ℝ) (w : ℝ → ℝ → ℂ) :
    SolvesRadialNLSE2DStandard g w ↔ SolvesRadialNLSE2DStandardOn g Set.univ w := by
  simp [solvesRadialNLSE2DStandard_iff, solvesRadialNLSE2DStandardOn_iff]

theorem solvesRadialNLSE2DOn_one_iff (g : ℝ → ℝ) (Ω : Set (ℝ × ℝ)) (w : ℝ → ℝ → ℂ) :
    SolvesRadialNLSE2DOn (fun _ ↦ 1) g Ω w ↔ SolvesRadialNLSE2DStandardOn g Ω w := by
  simp [solvesRadialNLSE2DOn_iff, solvesRadialNLSE2DStandardOn_iff]

theorem solvesRadialNLSE2D_one_iff (g : ℝ → ℝ) (w : ℝ → ℝ → ℂ) :
    SolvesRadialNLSE2D (fun _ ↦ 1) g w ↔ SolvesRadialNLSE2DStandard g w := by
  simp [solvesRadialNLSE2D_iff, solvesRadialNLSE2DStandard_iff]

/-- Domain-restricted radially symmetric real amplitude-phase PDE system on `Ω ⊆ ℝ × ℝ`,
including pointwise `t`-differentiability of `r, φ` and radial `C^2` regularity of `h, φ`. -/
def SolvesRadialPolarSystemOn (f g : ℝ → ℝ) (Ω : Set (ℝ × ℝ)) (r φ : ℝ → ℝ → ℝ) : Prop :=
  let h := fun ρ t ↦ r ρ t * f (r ρ t)
  ∀ ρ t : ℝ, 0 < ρ → (ρ, t) ∈ Ω →
    DifferentiableAt ℝ (fun t' ↦ r ρ t') t ∧
    DifferentiableAt ℝ (fun t' ↦ φ ρ t') t ∧
    ContDiffAt ℝ 2 (fun ρ' ↦ h ρ' t) ρ ∧
    ContDiffAt ℝ 2 (fun ρ' ↦ φ ρ' t) ρ ∧
    -r ρ t * deriv (fun t' ↦ φ ρ t') t + radialOp (fun ρ' ↦ h ρ' t) ρ -
        h ρ t * deriv (fun ρ' ↦ φ ρ' t) ρ ^ 2 + r ρ t * g (r ρ t) = 0 ∧
      deriv (fun t' ↦ r ρ t') t +
        2 * deriv (fun ρ' ↦ h ρ' t) ρ * deriv (fun ρ' ↦ φ ρ' t) ρ +
        h ρ t * radialOp (fun ρ' ↦ φ ρ' t) ρ = 0

theorem solvesRadialPolarSystemOn_iff (f g : ℝ → ℝ) (Ω : Set (ℝ × ℝ)) (r φ : ℝ → ℝ → ℝ) :
    SolvesRadialPolarSystemOn f g Ω r φ ↔
      let h := fun ρ t ↦ r ρ t * f (r ρ t)
      ∀ ρ t : ℝ, 0 < ρ → (ρ, t) ∈ Ω →
        DifferentiableAt ℝ (fun t' ↦ r ρ t') t ∧
        DifferentiableAt ℝ (fun t' ↦ φ ρ t') t ∧
        ContDiffAt ℝ 2 (fun ρ' ↦ h ρ' t) ρ ∧
        ContDiffAt ℝ 2 (fun ρ' ↦ φ ρ' t) ρ ∧
        -r ρ t * deriv (fun t' ↦ φ ρ t') t + radialOp (fun ρ' ↦ h ρ' t) ρ -
            h ρ t * deriv (fun ρ' ↦ φ ρ' t) ρ ^ 2 + r ρ t * g (r ρ t) = 0 ∧
          deriv (fun t' ↦ r ρ t') t +
            2 * deriv (fun ρ' ↦ h ρ' t) ρ * deriv (fun ρ' ↦ φ ρ' t) ρ +
            h ρ t * radialOp (fun ρ' ↦ φ ρ' t) ρ = 0 := by
  unfold SolvesRadialPolarSystemOn; rfl

theorem solvesRadialPolarSystem_iff_on_univ (f g : ℝ → ℝ) (r φ : ℝ → ℝ → ℝ) :
    SolvesRadialPolarSystem f g r φ ↔ SolvesRadialPolarSystemOn f g Set.univ r φ := by
  simp [solvesRadialPolarSystem_iff, solvesRadialPolarSystemOn_iff]

end Equations

end Papers.arxiv_2512_07382
