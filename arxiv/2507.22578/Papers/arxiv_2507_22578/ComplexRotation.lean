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

public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2507_22578.SpacetimeCalculus

import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Complex Rotation of Spacetime and Equivalence of the 2D Euler Equations

This module formalizes the complex linear change of independent variables connecting the
two-dimensional Euler equation in vorticity form
`\Delta \tilde{u}_{\tilde{t}} = J(\tilde{u}, \Delta \tilde{u})` to its mixed-derivative counterpart
`\mathcal{D}(u_t) = J(u, \mathcal{D}(u))` on complexified three-dimensional spacetime
`CSpacetime := Fin 3 → ℂ`, together with the restriction bridge to real spacetime
`Spacetime := Fin 3 → ℝ`:

* Complex coordinate calculus (`cbasisVec`, `cpderiv`, `cdt`, `cdx`, `cdy`, `cdxy`, `clap`,
  `cjacobi`, `ceulerScale`), PDE and covering operators (`cmainEqOp`, `ceulerEqOp`,
  `ccoveringOp₁`, `ccoveringOp₂`, `crealCoveringOp₁`, `crealCoveringOp₂`), complex Schwarz
  symmetry `cpderiv_comm`, and open-domain solution predicates `IsCMainEqSolutionOn` and
  `IsCEulerEqSolutionOn`.
* The bundled complex rotation `complexRotation : CSpacetime ≃L[ℂ] CSpacetime` mapping
  `(t, x, y)` to `(t, \frac{1+\mathrm{i}}{2}(x+y), -\frac{1-\mathrm{i}}{2}(x-y))`, its explicit
  inverse, basis action, and quadratic identity `\tilde{x}^2 + \tilde{y}^2 = 2\mathrm{i} x y`.
* Chain rules along `complexRotation`, establishing
  `\mathcal{D}(f \circ R) = \frac{\mathrm{i}}{2} (\Delta f) \circ R`, invariance of `cjacobi` and
  `ceulerScale`, operator covariance `cmainEqOp_comp_complexRotation`, covering and nonlocal
  cosymmetry covariance (`ccoveringOp₁_comp_complexRotation`, `ccoveringOp₂_comp_complexRotation`,
  `cnonlocalCosym_comp_complexRotation`), and solution equivalence
  `isCMainEqSolutionOn_comp_complexRotation_iff` (with witness `complexRotation_solution_witness`).
* Real-to-complex restriction bridge along `ofRealSpacetime : Spacetime →L[ℝ] CSpacetime`,
  identifying `cmainEqOp` and `ceulerEqOp` with `mainEqOp` and `eulerEqOp`, together with pullback
  and real-restriction closure theorems (`pullback_complexRotation_symm_extDeriv_eq_zero` and
  `restrict_ofRealSpacetime_extDeriv_eq_zero`) for closed complex 2-forms.

## Main declarations

* `Papers.arxiv_2507_22578.EulerVorticity.CSpacetime`,
  `Papers.arxiv_2507_22578.EulerVorticity.cbasisVec`,
  `Papers.arxiv_2507_22578.EulerVorticity.cpderiv`,
  `Papers.arxiv_2507_22578.EulerVorticity.cdxy`, `Papers.arxiv_2507_22578.EulerVorticity.clap`,
  `Papers.arxiv_2507_22578.EulerVorticity.cjacobi`,
  `Papers.arxiv_2507_22578.EulerVorticity.ceulerScale`
* `Papers.arxiv_2507_22578.EulerVorticity.cmainEqOp`,
  `Papers.arxiv_2507_22578.EulerVorticity.ceulerEqOp`,
  `Papers.arxiv_2507_22578.EulerVorticity.ccoveringOp₁`,
  `Papers.arxiv_2507_22578.EulerVorticity.ccoveringOp₂`,
  `Papers.arxiv_2507_22578.EulerVorticity.crealCoveringOp₁`,
  `Papers.arxiv_2507_22578.EulerVorticity.crealCoveringOp₂`,
  `Papers.arxiv_2507_22578.EulerVorticity.cnonlocalCosym`,
  `Papers.arxiv_2507_22578.EulerVorticity.crealNonlocalCosym`,
  `Papers.arxiv_2507_22578.EulerVorticity.IsCMainEqSolutionOn`,
  `Papers.arxiv_2507_22578.EulerVorticity.IsCEulerEqSolutionOn`
* `Papers.arxiv_2507_22578.EulerVorticity.complexRotation`,
  `Papers.arxiv_2507_22578.EulerVorticity.complexRotation_sq_sum`
* `Papers.arxiv_2507_22578.EulerVorticity.cdxy_comp_complexRotation`,
  `Papers.arxiv_2507_22578.EulerVorticity.cjacobi_comp_complexRotation`,
  `Papers.arxiv_2507_22578.EulerVorticity.ceulerScale_comp_complexRotation`,
  `Papers.arxiv_2507_22578.EulerVorticity.cmainEqOp_comp_complexRotation`,
  `Papers.arxiv_2507_22578.EulerVorticity.cnonlocalCosym_comp_complexRotation`,
  `Papers.arxiv_2507_22578.EulerVorticity.isCMainEqSolutionOn_comp_complexRotation_iff`,
  `Papers.arxiv_2507_22578.EulerVorticity.complexRotation_solution_witness`
* `Papers.arxiv_2507_22578.EulerVorticity.ofRealSpacetime`,
  `Papers.arxiv_2507_22578.EulerVorticity.cmainEqOp_ofRealSpacetime`,
  `Papers.arxiv_2507_22578.EulerVorticity.ceulerEqOp_ofRealSpacetime`,
  `Papers.arxiv_2507_22578.EulerVorticity.pullback_complexRotation_symm_extDeriv_eq_zero`,
  `Papers.arxiv_2507_22578.EulerVorticity.restrict_ofRealSpacetime_extDeriv_eq_zero`

## Source correspondence

* Equations `Euler_eq`, `complex_rotation`, `main_eq`, and `s_covering` in
  `Morozov_ncls_for_Euler_eq.tex` (lines 145–241), and pullback of complex 2-forms to real
  spacetime (lines 568–570).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2507_22578

namespace EulerVorticity

open Filter Set
open scoped ContDiff Topology

/-! ### 1. Complex Spacetime Carrier and Coordinate Calculus -/

/-- Complexified three-dimensional spacetime `Fin 3 → ℂ` with coordinates `(t, x, y)`. -/
abbrev CSpacetime : Type := Fin 3 → ℂ

/-- Standard coordinate basis vector `e_i` on `CSpacetime`. -/
def cbasisVec (i : Fin 3) : CSpacetime := Pi.single i 1

theorem cbasisVec_def (i : Fin 3) : cbasisVec i = Pi.single i 1 := rfl

@[simp, grind =]
theorem cbasisVec_apply (i j : Fin 3) : cbasisVec i j = if j = i then 1 else 0 := by
  simp [cbasisVec, Pi.single_apply]

/-- Linear expansion of any complex spacetime vector in the coordinate basis. -/
theorem eq_sum_cbasisVec (v : CSpacetime) : v = ∑ i : Fin 3, v i • cbasisVec i := by ext j; simp

/-- First-order `ℂ`-partial derivative `\partial_i f` on `CSpacetime`. -/
def cpderiv (i : Fin 3) (f : CSpacetime → ℂ) (w : CSpacetime) : ℂ := fderiv ℂ f w (cbasisVec i)

theorem cpderiv_def (i : Fin 3) (f : CSpacetime → ℂ) (w : CSpacetime) :
    cpderiv i f w = fderiv ℂ f w (cbasisVec i) := rfl

/-- Complex partial derivative with respect to `t` (`w 0`). -/
abbrev cdt (f : CSpacetime → ℂ) : CSpacetime → ℂ := cpderiv 0 f

/-- Complex partial derivative with respect to `x` (`w 1`). -/
abbrev cdx (f : CSpacetime → ℂ) : CSpacetime → ℂ := cpderiv 1 f

/-- Complex partial derivative with respect to `y` (`w 2`). -/
abbrev cdy (f : CSpacetime → ℂ) : CSpacetime → ℂ := cpderiv 2 f

/-- Complex mixed spatial operator `\mathcal{D}(f) = f_{xy} = \partial_x(\partial_y f)`. -/
def cdxy (f : CSpacetime → ℂ) : CSpacetime → ℂ := cdx (cdy f)

theorem cdxy_def (f : CSpacetime → ℂ) : cdxy f = cdx (cdy f) := rfl

/-- Complex spatial Laplacian `\Delta f = f_{xx} + f_{yy}`. -/
def clap (f : CSpacetime → ℂ) (w : CSpacetime) : ℂ := cdx (cdx f) w + cdy (cdy f) w

theorem clap_def (f : CSpacetime → ℂ) (w : CSpacetime) :
    clap f w = cdx (cdx f) w + cdy (cdy f) w := rfl

/-- Complex spatial Jacobian bracket `J(a, b) = a_x b_y - a_y b_x`. -/
def cjacobi (a b : CSpacetime → ℂ) (w : CSpacetime) : ℂ := cdx a w * cdy b w - cdy a w * cdx b w

theorem cjacobi_def (a b : CSpacetime → ℂ) (w : CSpacetime) :
    cjacobi a b w = cdx a w * cdy b w - cdy a w * cdx b w := rfl

/-- Complex spatial Euler scaling operator `E(f) = x f_x + y f_y - 2 f`. -/
def ceulerScale (f : CSpacetime → ℂ) (w : CSpacetime) : ℂ :=
  w 1 * cdx f w + w 2 * cdy f w - 2 * f w

theorem ceulerScale_def (f : CSpacetime → ℂ) (w : CSpacetime) :
    ceulerScale f w = w 1 * cdx f w + w 2 * cdy f w - 2 * f w := rfl

/-- Complex rotated Euler equation operator `F[u] = \mathcal{D}(u_t) - J(u, \mathcal{D}(u))`. -/
def cmainEqOp (u : CSpacetime → ℂ) (w : CSpacetime) : ℂ := cdxy (cdt u) w - cjacobi u (cdxy u) w

theorem cmainEqOp_def (u : CSpacetime → ℂ) (w : CSpacetime) :
    cmainEqOp u w = cdxy (cdt u) w - cjacobi u (cdxy u) w := rfl

/-- Complex 2D Euler equation operator in vorticity form `\Delta u_t - J(u, \Delta u)`. -/
def ceulerEqOp (u : CSpacetime → ℂ) (w : CSpacetime) : ℂ := clap (cdt u) w - cjacobi u (clap u) w

theorem ceulerEqOp_def (u : CSpacetime → ℂ) (w : CSpacetime) :
    ceulerEqOp u w = clap (cdt u) w - cjacobi u (clap u) w := rfl

/-- First equation residual of the complex differential covering for `cmainEqOp u = 0`. -/
def ccoveringOp₁ (eps : ℂ) (u s : CSpacetime → ℂ) (w : CSpacetime) : ℂ :=
  cdt s w - cjacobi u s w - eps * ceulerScale u w

theorem ccoveringOp₁_def (eps : ℂ) (u s : CSpacetime → ℂ) (w : CSpacetime) :
    ccoveringOp₁ eps u s w = cdt s w - cjacobi u s w - eps * ceulerScale u w := rfl

/-- Second equation residual of the complex differential covering for `cmainEqOp u = 0`. -/
def ccoveringOp₂ (lam mu eps : ℂ) (u s : CSpacetime → ℂ) (w : CSpacetime) : ℂ :=
  cjacobi (cdxy u) s w - (lam + mu * cdxy u w - eps * ceulerScale (cdxy u) w)

theorem ccoveringOp₂_def (lam mu eps : ℂ) (u s : CSpacetime → ℂ) (w : CSpacetime) :
    ccoveringOp₂ lam mu eps u s w =
      cjacobi (cdxy u) s w - (lam + mu * cdxy u w - eps * ceulerScale (cdxy u) w) := rfl

/-- First equation residual of the complexified Laplacian differential covering. -/
def crealCoveringOp₁ (eps : ℂ) (u s : CSpacetime → ℂ) (w : CSpacetime) : ℂ :=
  cdt s w - cjacobi u s w - eps * ceulerScale u w

theorem crealCoveringOp₁_def (eps : ℂ) (u s : CSpacetime → ℂ) (w : CSpacetime) :
    crealCoveringOp₁ eps u s w = cdt s w - cjacobi u s w - eps * ceulerScale u w := rfl

/-- Second equation residual of the complexified Laplacian differential covering. -/
def crealCoveringOp₂ (lam mu eps : ℂ) (u s : CSpacetime → ℂ) (w : CSpacetime) : ℂ :=
  cjacobi (clap u) s w - (lam + mu * clap u w - eps * ceulerScale (clap u) w)

theorem crealCoveringOp₂_def (lam mu eps : ℂ) (u s : CSpacetime → ℂ) (w : CSpacetime) :
    crealCoveringOp₂ lam mu eps u s w =
      cjacobi (clap u) s w - (lam + mu * clap u w - eps * ceulerScale (clap u) w) := rfl

/-- Complex nonlocal cosymmetry `p_0 = s - \lambda t x y - (\mu + 2\varepsilon) t u`
for `\mathcal{D}(u_t) = J(u, \mathcal{D}u)` in complex coordinates. -/
def cnonlocalCosym (lam mu eps : ℂ) (u s : CSpacetime → ℂ) (w : CSpacetime) : ℂ :=
  s w - lam * w 0 * w 1 * w 2 - (mu + 2 * eps) * w 0 * u w

theorem cnonlocalCosym_def (lam mu eps : ℂ) (u s : CSpacetime → ℂ) (w : CSpacetime) :
    cnonlocalCosym lam mu eps u s w =
      s w - lam * w 0 * w 1 * w 2 - (mu + 2 * eps) * w 0 * u w := rfl

/-- Complexified nonlocal cosymmetry
`p_0 = s - (\mu + 2\varepsilon) t u - \frac{1}{4}\lambda t (x^2 + y^2)`
for the complexified 2D Euler vorticity equation. -/
def crealNonlocalCosym (lam mu eps : ℂ) (u s : CSpacetime → ℂ) (w : CSpacetime) : ℂ :=
  s w - (mu + 2 * eps) * w 0 * u w - (1 / 4 : ℂ) * lam * w 0 * (w 1 ^ 2 + w 2 ^ 2)

theorem crealNonlocalCosym_def (lam mu eps : ℂ) (u s : CSpacetime → ℂ) (w : CSpacetime) :
    crealNonlocalCosym lam mu eps u s w =
      s w - (mu + 2 * eps) * w 0 * u w - (1 / 4 : ℂ) * lam * w 0 * (w 1 ^ 2 + w 2 ^ 2) := rfl

section ComplexPartialDerivAPI

variable {i j : Fin 3} {f g : CSpacetime → ℂ} {w : CSpacetime} {V V' : Set CSpacetime}

/-- Congruence of `cpderiv` under filter eventual equality. -/
theorem cpderiv_congr_of_eventuallyEq (h : f =ᶠ[𝓝 w] g) : cpderiv i f w = cpderiv i g w := by
  rw [cpderiv_def, cpderiv_def, h.fderiv_eq]

/-- Linearity of `cpderiv` over addition at a `ℂ`-differentiable point. -/
theorem cpderiv_add (hf : DifferentiableAt ℂ f w) (hg : DifferentiableAt ℂ g w) :
    cpderiv i (fun v ↦ f v + g v) w = cpderiv i f w + cpderiv i g w := by
  simp [cpderiv_def, fderiv_fun_add hf hg]

/-- Linearity of `cpderiv` over subtraction at a `ℂ`-differentiable point. -/
theorem cpderiv_sub (hf : DifferentiableAt ℂ f w) (hg : DifferentiableAt ℂ g w) :
    cpderiv i (fun v ↦ f v - g v) w = cpderiv i f w - cpderiv i g w := by
  simp [cpderiv_def, fderiv_fun_sub hf hg]

/-- Complex scalar homogeneity of `cpderiv` at a `ℂ`-differentiable point. -/
theorem cpderiv_const_mul (c : ℂ) (hf : DifferentiableAt ℂ f w) :
    cpderiv i (fun v ↦ c * f v) w = c * cpderiv i f w := by
  have h : (fun v ↦ c * f v) = c • f := rfl
  rw [cpderiv_def, h, fderiv_const_smul hf]
  simp [cpderiv_def, smul_eq_mul]

/-- Leibniz product rule for `cpderiv` at a `ℂ`-differentiable point. -/
theorem cpderiv_mul (hf : DifferentiableAt ℂ f w) (hg : DifferentiableAt ℂ g w) :
    cpderiv i (fun v ↦ f v * g v) w = cpderiv i f w * g w + f w * cpderiv i g w := by
  rw [cpderiv_def, fderiv_fun_mul hf hg]
  simp only [add_apply, smul_apply, cpderiv_def, smul_eq_mul]; ring

/-- `ContDiffAt ℂ` regularity descends along complex coordinate partial derivatives. -/
theorem contDiffAt_cpderiv {n : ℕ∞ω} (hf : ContDiffAt ℂ n f w) {m : ℕ∞ω} (hmn : m + 1 ≤ n) :
    ContDiffAt ℂ m (cpderiv i f) w :=
  (hf.fderiv_right hmn).clm_apply contDiffAt_const

/-- `ContDiffOn ℂ` on an open set descends along complex coordinate partial derivatives. -/
theorem contDiffOn_cpderiv {n : ℕ∞ω} (hf : ContDiffOn ℂ n f V) (hV : IsOpen V) {m : ℕ∞ω}
    (hmn : m + 1 ≤ n) : ContDiffOn ℂ m (cpderiv i f) V :=
  fun _ hv ↦ (contDiffAt_cpderiv (hf.contDiffAt (hV.mem_nhds hv)) hmn).contDiffWithinAt

/-- `ContDiffAt ℂ` regularity descends along `cdxy`. -/
theorem contDiffAt_cdxy {n : ℕ∞ω} (hf : ContDiffAt ℂ n f w) {m : ℕ∞ω} (hmn : m + 2 ≤ n) :
    ContDiffAt ℂ m (cdxy f) w := by
  have h1 : (m + 1) + 1 ≤ n := by simpa [add_assoc, one_add_one_eq_two] using hmn
  exact contDiffAt_cpderiv (contDiffAt_cpderiv hf h1) le_rfl

/-- `ContDiffAt ℂ` regularity descends along `clap`. -/
theorem contDiffAt_clap {n : ℕ∞ω} (hf : ContDiffAt ℂ n f w) {m : ℕ∞ω} (hmn : m + 2 ≤ n) :
    ContDiffAt ℂ m (clap f) w := by
  have h1 : (m + 1) + 1 ≤ n := by simpa [add_assoc, one_add_one_eq_two] using hmn
  exact (contDiffAt_cpderiv (contDiffAt_cpderiv hf h1) le_rfl).add
    (contDiffAt_cpderiv (contDiffAt_cpderiv hf h1) le_rfl)

/-- **Complex Schwarz symmetry** of second `ℂ`-partial derivatives at a `C²` point. -/
theorem cpderiv_comm (hf : ContDiffAt ℂ 2 f w) (i j : Fin 3) :
    cpderiv i (cpderiv j f) w = cpderiv j (cpderiv i f) w := by
  have hf' : DifferentiableAt ℂ (fderiv ℂ f) w :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  change fderiv ℂ (fun v ↦ fderiv ℂ f v (cbasisVec j)) w (cbasisVec i) =
    fderiv ℂ (fun v ↦ fderiv ℂ f v (cbasisVec i)) w (cbasisVec j)
  rw [fderiv_clm_apply hf' (differentiableAt_const _),
    fderiv_clm_apply hf' (differentiableAt_const _)]
  simpa using hf.isSymmSndFDerivAt (by simp) (cbasisVec i) (cbasisVec j)

private lemma cdxy_congr_of_eventuallyEq (h : f =ᶠ[𝓝 w] g) : cdxy f w = cdxy g w := by
  refine cpderiv_congr_of_eventuallyEq ?_
  filter_upwards [h.eventually_nhds] with v hv using cpderiv_congr_of_eventuallyEq hv

private lemma cjacobi_congr_of_eventuallyEq {a₁ a₂ b₁ b₂ : CSpacetime → ℂ}
    (ha : a₁ =ᶠ[𝓝 w] a₂) (hb : b₁ =ᶠ[𝓝 w] b₂) :
    cjacobi a₁ b₁ w = cjacobi a₂ b₂ w := by
  simp only [cjacobi_def, cpderiv_congr_of_eventuallyEq ha, cpderiv_congr_of_eventuallyEq hb]

private lemma cjacobi_const_mul_right (c : ℂ) (a b : CSpacetime → ℂ)
    (hb : DifferentiableAt ℂ b w) :
    cjacobi a (fun v ↦ c * b v) w = c * cjacobi a b w := by
  simp only [cjacobi_def, cpderiv_const_mul c hb]; ring

/-- `u` is a `C^4` complex solution to `\mathcal{D}(u_t) = J(u, \mathcal{D}u)` on an open set `V`.
-/
def IsCMainEqSolutionOn (V : Set CSpacetime) (u : CSpacetime → ℂ) : Prop :=
  IsOpen V ∧ ContDiffOn ℂ 4 u V ∧ ∀ w ∈ V, cmainEqOp u w = 0

theorem isCMainEqSolutionOn_def (V : Set CSpacetime) (u : CSpacetime → ℂ) :
    IsCMainEqSolutionOn V u = (IsOpen V ∧ ContDiffOn ℂ 4 u V ∧ ∀ w ∈ V, cmainEqOp u w = 0) := rfl

@[simp, grind =]
theorem isCMainEqSolutionOn_iff {u : CSpacetime → ℂ} :
    IsCMainEqSolutionOn V u ↔ IsOpen V ∧ ContDiffOn ℂ 4 u V ∧ ∀ w ∈ V, cmainEqOp u w = 0 :=
  Iff.rfl

/-- Restriction of an `IsCMainEqSolutionOn` solution to a smaller open set. -/
theorem IsCMainEqSolutionOn.mono {u : CSpacetime → ℂ} (h : IsCMainEqSolutionOn V u)
    (hV' : IsOpen V') (hsub : V' ⊆ V) : IsCMainEqSolutionOn V' u :=
  ⟨hV', h.2.1.mono hsub, fun w hw ↦ h.2.2 w (hsub hw)⟩

/-- `uTilde` is a `C^4` complex solution to
`\Delta \tilde{u}_{\tilde{t}} = J(\tilde{u}, \Delta \tilde{u})` on an open set `V`. -/
def IsCEulerEqSolutionOn (V : Set CSpacetime) (uTilde : CSpacetime → ℂ) : Prop :=
  IsOpen V ∧ ContDiffOn ℂ 4 uTilde V ∧ ∀ w ∈ V, ceulerEqOp uTilde w = 0

theorem isCEulerEqSolutionOn_def (V : Set CSpacetime) (uTilde : CSpacetime → ℂ) :
    IsCEulerEqSolutionOn V uTilde =
      (IsOpen V ∧ ContDiffOn ℂ 4 uTilde V ∧ ∀ w ∈ V, ceulerEqOp uTilde w = 0) := rfl

@[simp, grind =]
theorem isCEulerEqSolutionOn_iff {uTilde : CSpacetime → ℂ} :
    IsCEulerEqSolutionOn V uTilde ↔
      IsOpen V ∧ ContDiffOn ℂ 4 uTilde V ∧ ∀ w ∈ V, ceulerEqOp uTilde w = 0 := Iff.rfl

/-- Restriction of an `IsCEulerEqSolutionOn` solution to a smaller open set. -/
theorem IsCEulerEqSolutionOn.mono {uTilde : CSpacetime → ℂ} (h : IsCEulerEqSolutionOn V uTilde)
    (hV' : IsOpen V') (hsub : V' ⊆ V) : IsCEulerEqSolutionOn V' uTilde :=
  ⟨hV', h.2.1.mono hsub, fun w hw ↦ h.2.2 w (hsub hw)⟩

end ComplexPartialDerivAPI

/-! ### 2. The Bundled Complex Rotation Equivalence -/

/-- The complex linear change of independent variables
`(t, x, y) \mapsto (t, \frac{1 + \mathrm{i}}{2}(x + y), -\frac{1 - \mathrm{i}}{2}(x - y))`
carrying `\mathcal{D}(u_t) = J(u, \mathcal{D}u)` to
`\Delta \tilde{u}_{\tilde{t}} = J(\tilde{u}, \Delta \tilde{u})`. -/
def complexRotation : CSpacetime ≃L[ℂ] CSpacetime where
  toFun z := ![z 0, (1 + Complex.I) / 2 * (z 1 + z 2), -(1 - Complex.I) / 2 * (z 1 - z 2)]
  map_add' z₁ z₂ := by
    ext i; fin_cases i
    · rfl
    · change (1 + Complex.I) / 2 * ((z₁ 1 + z₂ 1) + (z₁ 2 + z₂ 2)) =
        (1 + Complex.I) / 2 * (z₁ 1 + z₁ 2) + (1 + Complex.I) / 2 * (z₂ 1 + z₂ 2)
      ring
    · change -(1 - Complex.I) / 2 * ((z₁ 1 + z₂ 1) - (z₁ 2 + z₂ 2)) =
        -(1 - Complex.I) / 2 * (z₁ 1 - z₁ 2) + -(1 - Complex.I) / 2 * (z₂ 1 - z₂ 2)
      ring
  map_smul' c z := by
    ext i; fin_cases i
    · rfl
    · change (1 + Complex.I) / 2 * (c * z 1 + c * z 2) = c * ((1 + Complex.I) / 2 * (z 1 + z 2))
      ring
    · change -(1 - Complex.I) / 2 * (c * z 1 - c * z 2) = c * (-(1 - Complex.I) / 2 * (z 1 - z 2))
      ring
  invFun w :=
    ![w 0, ((1 - Complex.I) * w 1 - (1 + Complex.I) * w 2) / 2,
      ((1 - Complex.I) * w 1 + (1 + Complex.I) * w 2) / 2]
  left_inv z := by
    ext i; fin_cases i
    · rfl
    · change ((1 - Complex.I) * ((1 + Complex.I) / 2 * (z 1 + z 2)) -
          (1 + Complex.I) * (-(1 - Complex.I) / 2 * (z 1 - z 2))) / 2 = z 1
      linear_combination -z 1 / 2 * Complex.I_sq
    · change ((1 - Complex.I) * ((1 + Complex.I) / 2 * (z 1 + z 2)) +
          (1 + Complex.I) * (-(1 - Complex.I) / 2 * (z 1 - z 2))) / 2 = z 2
      linear_combination -z 2 / 2 * Complex.I_sq
  right_inv w := by
    ext i; fin_cases i
    · rfl
    · change (1 + Complex.I) / 2 * (((1 - Complex.I) * w 1 - (1 + Complex.I) * w 2) / 2 +
          ((1 - Complex.I) * w 1 + (1 + Complex.I) * w 2) / 2) = w 1
      linear_combination -w 1 / 2 * Complex.I_sq
    · change -(1 - Complex.I) / 2 * (((1 - Complex.I) * w 1 - (1 + Complex.I) * w 2) / 2 -
          ((1 - Complex.I) * w 1 + (1 + Complex.I) * w 2) / 2) = w 2
      linear_combination -w 2 / 2 * Complex.I_sq
  continuous_toFun := by rw [continuous_pi_iff]; intro i; fin_cases i <;> dsimp <;> fun_prop
  continuous_invFun := by rw [continuous_pi_iff]; intro i; fin_cases i <;> dsimp <;> fun_prop

theorem complexRotation_def (z : CSpacetime) :
    complexRotation z =
      ![z 0, (1 + Complex.I) / 2 * (z 1 + z 2), -(1 - Complex.I) / 2 * (z 1 - z 2)] := rfl

@[simp]
theorem complexRotation_apply (z : CSpacetime) (i : Fin 3) :
    complexRotation z i =
      ![z 0, (1 + Complex.I) / 2 * (z 1 + z 2), -(1 - Complex.I) / 2 * (z 1 - z 2)] i := rfl

@[simp]
theorem complexRotation_symm_apply (w : CSpacetime) (i : Fin 3) :
    complexRotation.symm w i =
      ![w 0, ((1 - Complex.I) * w 1 - (1 + Complex.I) * w 2) / 2,
        ((1 - Complex.I) * w 1 + (1 + Complex.I) * w 2) / 2] i := rfl

/-- Action of `complexRotation` on the standard coordinate basis vectors of `CSpacetime`. -/
theorem complexRotation_basisVec (i : Fin 3) :
    complexRotation (cbasisVec i) =
      match i with
      | 0 => ![1, 0, 0]
      | 1 => ![0, (1 + Complex.I) / 2, -(1 - Complex.I) / 2]
      | 2 => ![0, (1 + Complex.I) / 2, (1 - Complex.I) / 2] := by
  fin_cases i
  · change complexRotation (cbasisVec 0) = ![1, 0, 0]
    ext j; fin_cases j <;> dsimp [complexRotation] <;>
      simp only [cbasisVec_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> ring
  · change complexRotation (cbasisVec 1) = ![0, (1 + Complex.I) / 2, -(1 - Complex.I) / 2]
    ext j; fin_cases j <;> dsimp [complexRotation] <;>
      simp only [cbasisVec_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> ring
  · change complexRotation (cbasisVec 2) = ![0, (1 + Complex.I) / 2, (1 - Complex.I) / 2]
    ext j; fin_cases j <;> dsimp [complexRotation] <;>
      simp only [cbasisVec_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> ring

/-- Quadratic identity `\tilde{x}^2 + \tilde{y}^2 = 2\mathrm{i} x y` for the spatial components of
`complexRotation`. -/
theorem complexRotation_sq_sum (z : CSpacetime) :
    (complexRotation z 1) ^ 2 + (complexRotation z 2) ^ 2 = 2 * Complex.I * z 1 * z 2 := by
  simp only [complexRotation_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val]
  linear_combination (z 1 ^ 2 + z 2 ^ 2) / 2 * Complex.I_sq

/-! ### 3. Chain Rule and PDE Equivalence Along `complexRotation` -/

section ChainRule

variable {f a b uTilde sTilde : CSpacetime → ℂ} {z : CSpacetime} {lam mu eps : ℂ}

/-- First-order chain rule for complex coordinate partial derivatives along `complexRotation`. -/
theorem cpderiv_comp_complexRotation (hf : DifferentiableAt ℂ f (complexRotation z)) (i : Fin 3) :
    cpderiv i (f ∘ complexRotation) z =
      ∑ k : Fin 3, complexRotation (cbasisVec i) k * cpderiv k f (complexRotation z) := by
  rw [cpderiv_def, fderiv_comp z hf complexRotation.differentiableAt,
    ContinuousLinearEquiv.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  conv_lhs => rw [eq_sum_cbasisVec (complexRotation (cbasisVec i))]
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul, cpderiv_def]

/-- Time derivative `cdt` commutes with `complexRotation`. -/
theorem cdt_comp_complexRotation (hf : DifferentiableAt ℂ f (complexRotation z)) :
    cdt (f ∘ complexRotation) z = cdt f (complexRotation z) := by
  rw [cdt, cpderiv_comp_complexRotation hf, Fin.sum_univ_three]; simp

/-- First spatial derivative `cdx` along `complexRotation`:
`\partial_x (f \circ R) = \frac{1+\mathrm{i}}{2} f_{\tilde{x}} -
\frac{1-\mathrm{i}}{2} f_{\tilde{y}}`. -/
theorem cdx_comp_complexRotation (hf : DifferentiableAt ℂ f (complexRotation z)) :
    cdx (f ∘ complexRotation) z =
      (1 + Complex.I) / 2 * cdx f (complexRotation z) -
        (1 - Complex.I) / 2 * cdy f (complexRotation z) := by
  rw [cdx, cpderiv_comp_complexRotation hf, Fin.sum_univ_three]
  simp only [complexRotation_apply, cbasisVec_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, cdx, cdy]; ring

/-- Second spatial derivative `cdy` along `complexRotation`:
`\partial_y (f \circ R) = \frac{1+\mathrm{i}}{2} f_{\tilde{x}} +
\frac{1-\mathrm{i}}{2} f_{\tilde{y}}`. -/
theorem cdy_comp_complexRotation (hf : DifferentiableAt ℂ f (complexRotation z)) :
    cdy (f ∘ complexRotation) z =
      (1 + Complex.I) / 2 * cdx f (complexRotation z) +
        (1 - Complex.I) / 2 * cdy f (complexRotation z) := by
  rw [cdy, cpderiv_comp_complexRotation hf, Fin.sum_univ_three]
  simp only [complexRotation_apply, cbasisVec_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, cdx, cdy]; ring

/-- Mixed second derivative `cdxy` along `complexRotation` transforms into `\frac{\mathrm{i}}{2}`
times the complex Laplacian `clap`. -/
theorem cdxy_comp_complexRotation (hf : ContDiffAt ℂ 2 f (complexRotation z)) :
    cdxy (f ∘ complexRotation) z = (Complex.I / 2) * clap f (complexRotation z) := by
  have hdy : cdy (f ∘ complexRotation) =ᶠ[𝓝 z] fun w ↦
      (1 + Complex.I) / 2 * (cdx f ∘ complexRotation) w +
        (1 - Complex.I) / 2 * (cdy f ∘ complexRotation) w := by
    filter_upwards [complexRotation.continuous.continuousAt.eventually (hf.eventually (by simp))]
      with w hw using cdy_comp_complexRotation (hw.differentiableAt (by norm_num))
  have hfx : DifferentiableAt ℂ (cdx f) (complexRotation z) :=
    (contDiffAt_cpderiv hf (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hfy : DifferentiableAt ℂ (cdy f) (complexRotation z) :=
    (contDiffAt_cpderiv hf (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hfxR : DifferentiableAt ℂ (cdx f ∘ complexRotation) z :=
    hfx.comp z complexRotation.differentiableAt
  have hfyR : DifferentiableAt ℂ (cdy f ∘ complexRotation) z :=
    hfy.comp z complexRotation.differentiableAt
  have hx1 : cpderiv 1 (cdx f ∘ complexRotation) z = _ := cdx_comp_complexRotation hfx
  have hy1 : cpderiv 1 (cdy f ∘ complexRotation) z = _ := cdx_comp_complexRotation hfy
  have hcomm : cdy (cdx f) (complexRotation z) = cdx (cdy f) (complexRotation z) :=
    cpderiv_comm hf 2 1
  rw [cdxy_def]
  change cpderiv 1 (cdy (f ∘ complexRotation)) z = _
  rw [cpderiv_congr_of_eventuallyEq hdy, cpderiv_add (hfxR.const_mul _) (hfyR.const_mul _),
    cpderiv_const_mul _ hfxR, cpderiv_const_mul _ hfyR, hx1, hy1, hcomm, clap_def]
  linear_combination
    (cdx (cdx f) (complexRotation z) - cdy (cdy f) (complexRotation z)) / 4 * Complex.I_sq

/-- The planar Jacobian bracket `cjacobi` is invariant under `complexRotation`. -/
theorem cjacobi_comp_complexRotation (ha : DifferentiableAt ℂ a (complexRotation z))
    (hb : DifferentiableAt ℂ b (complexRotation z)) :
    cjacobi (a ∘ complexRotation) (b ∘ complexRotation) z = cjacobi a b (complexRotation z) := by
  rw [cjacobi_def, cjacobi_def, cdx_comp_complexRotation ha, cdy_comp_complexRotation ha,
    cdx_comp_complexRotation hb, cdy_comp_complexRotation hb]
  linear_combination
    -(cdx a (complexRotation z) * cdy b (complexRotation z) -
        cdy a (complexRotation z) * cdx b (complexRotation z)) / 2 * Complex.I_sq

/-- The spatial Euler scaling operator `ceulerScale` is invariant under `complexRotation`. -/
theorem ceulerScale_comp_complexRotation (hf : DifferentiableAt ℂ f (complexRotation z)) :
    ceulerScale (f ∘ complexRotation) z = ceulerScale f (complexRotation z) := by
  rw [ceulerScale_def, ceulerScale_def, cdx_comp_complexRotation hf, cdy_comp_complexRotation hf]
  simp only [complexRotation_apply, Function.comp_apply, Matrix.cons_val_one,
    Matrix.cons_val_zero, Matrix.cons_val]; ring

/-- Under `complexRotation`, the rotated Euler operator `cmainEqOp` equals `\frac{\mathrm{i}}{2}`
times the vorticity Euler operator `ceulerEqOp`. -/
theorem cmainEqOp_comp_complexRotation (hu : ContDiffAt ℂ 3 uTilde (complexRotation z)) :
    cmainEqOp (uTilde ∘ complexRotation) z =
      (Complex.I / 2) * ceulerEqOp uTilde (complexRotation z) := by
  have hev : ∀ᶠ w in 𝓝 z, ContDiffAt ℂ 3 uTilde (complexRotation w) :=
    complexRotation.continuous.continuousAt.eventually (hu.eventually (by simp))
  have hdt_eq : cdt (uTilde ∘ complexRotation) =ᶠ[𝓝 z] cdt uTilde ∘ complexRotation := by
    filter_upwards [hev] with w hw using cdt_comp_complexRotation (hw.differentiableAt (by simp))
  have hdxy_eq : cdxy (uTilde ∘ complexRotation) =ᶠ[𝓝 z]
      (fun v ↦ (Complex.I / 2) * clap uTilde v) ∘ complexRotation := by
    filter_upwards [hev] with w hw using cdxy_comp_complexRotation (hw.of_le (by norm_num))
  have hlap_diff : DifferentiableAt ℂ (clap uTilde) (complexRotation z) :=
    (contDiffAt_clap hu (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [cmainEqOp_def, cdxy_congr_of_eventuallyEq hdt_eq,
    cdxy_comp_complexRotation (contDiffAt_cpderiv hu (by norm_num)),
    cjacobi_congr_of_eventuallyEq EventuallyEq.rfl hdxy_eq,
    cjacobi_comp_complexRotation (hu.differentiableAt (by simp)) (hlap_diff.const_mul _),
    cjacobi_const_mul_right _ _ _ hlap_diff, ceulerEqOp_def]; ring

/-- First covering operator `ccoveringOp₁` transforms into `crealCoveringOp₁` along
`complexRotation`. -/
theorem ccoveringOp₁_comp_complexRotation (hu : DifferentiableAt ℂ uTilde (complexRotation z))
    (hs : DifferentiableAt ℂ sTilde (complexRotation z)) :
    ccoveringOp₁ eps (uTilde ∘ complexRotation) (sTilde ∘ complexRotation) z =
      crealCoveringOp₁ eps uTilde sTilde (complexRotation z) := by
  rw [ccoveringOp₁_def, crealCoveringOp₁_def, cdt_comp_complexRotation hs,
    cjacobi_comp_complexRotation hu hs, ceulerScale_comp_complexRotation hu]

/-- Second covering operator `ccoveringOp₂` transforms into `\frac{\mathrm{i}}{2}` times
`crealCoveringOp₂` (with rescaled parameter `-2\mathrm{i}\lambda`) along `complexRotation`. -/
theorem ccoveringOp₂_comp_complexRotation (hu : ContDiffAt ℂ 3 uTilde (complexRotation z))
    (hs : DifferentiableAt ℂ sTilde (complexRotation z)) :
    ccoveringOp₂ lam mu eps (uTilde ∘ complexRotation) (sTilde ∘ complexRotation) z =
      (Complex.I / 2) * crealCoveringOp₂ (-2 * Complex.I * lam) mu eps uTilde sTilde
        (complexRotation z) := by
  have hev : ∀ᶠ w in 𝓝 z, ContDiffAt ℂ 3 uTilde (complexRotation w) :=
    complexRotation.continuous.continuousAt.eventually (hu.eventually (by simp))
  have hdxy_eq : cdxy (uTilde ∘ complexRotation) =ᶠ[𝓝 z]
      (fun v ↦ (Complex.I / 2) * clap uTilde v) ∘ complexRotation := by
    filter_upwards [hev] with w hw using cdxy_comp_complexRotation (hw.of_le (by norm_num))
  have hlap_diff : DifferentiableAt ℂ (clap uTilde) (complexRotation z) :=
    (contDiffAt_clap hu (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hescale : ceulerScale (cdxy (uTilde ∘ complexRotation)) z =
      (Complex.I / 2) * ceulerScale (clap uTilde) (complexRotation z) := by
    have h1 : ceulerScale (cdxy (uTilde ∘ complexRotation)) z =
        ceulerScale ((fun v ↦ (Complex.I / 2) * clap uTilde v) ∘ complexRotation) z := by
      simp only [ceulerScale_def, cpderiv_congr_of_eventuallyEq hdxy_eq, hdxy_eq.eq_of_nhds]
    rw [h1, ceulerScale_comp_complexRotation (hlap_diff.const_mul _)]
    simp only [ceulerScale_def, cdx, cdy, cpderiv_const_mul _ hlap_diff]; ring
  rw [ccoveringOp₂_def, crealCoveringOp₂_def,
    cjacobi_congr_of_eventuallyEq hdxy_eq EventuallyEq.rfl,
    cjacobi_comp_complexRotation (hlap_diff.const_mul _) hs,
    cdxy_comp_complexRotation (hu.of_le (by norm_num)), hescale]
  simp only [cjacobi_def, cdx, cdy, cpderiv_const_mul _ hlap_diff]
  linear_combination -lam * Complex.I_sq

/-- Nonlocal cosymmetry `cnonlocalCosym` transforms into `crealNonlocalCosym` (with rescaled
parameter `-2\mathrm{i}\lambda`) along `complexRotation`. -/
theorem cnonlocalCosym_comp_complexRotation (lam mu eps : ℂ)
    (uTilde sTilde : CSpacetime → ℂ) (z : CSpacetime) :
    cnonlocalCosym lam mu eps (uTilde ∘ complexRotation) (sTilde ∘ complexRotation) z =
      crealNonlocalCosym (-2 * Complex.I * lam) mu eps uTilde sTilde (complexRotation z) := by
  rw [cnonlocalCosym_def, crealNonlocalCosym_def, Function.comp_apply, Function.comp_apply,
    complexRotation_sq_sum]
  simp only [complexRotation_apply, Matrix.cons_val_zero]
  linear_combination -lam * z 0 * z 1 * z 2 * Complex.I_sq

/-- Exact equivalence between `C^4` open-domain solutions of `\mathcal{D}(u_t) = J(u, \mathcal{D}u)`
on `complexRotation ⁻¹' V` and `C^4` open-domain solutions of
`\Delta \tilde{u}_{\tilde{t}} = J(\tilde{u}, \Delta \tilde{u})` on `V`. -/
theorem isCMainEqSolutionOn_comp_complexRotation_iff {V : Set CSpacetime} :
    IsCMainEqSolutionOn (complexRotation ⁻¹' V) (uTilde ∘ complexRotation) ↔
      IsCEulerEqSolutionOn V uTilde := by
  have hI2 : (Complex.I / 2 : ℂ) ≠ 0 := div_ne_zero Complex.I_ne_zero two_ne_zero
  constructor
  · rintro ⟨hOpenPre, hCDPre, hEqPre⟩
    have hOpen : IsOpen V := by
      rw [show V = complexRotation.symm ⁻¹' (complexRotation ⁻¹' V) by ext w; simp]
      exact hOpenPre.preimage complexRotation.symm.continuous
    have hCD : ContDiffOn ℂ 4 uTilde V := by
      rw [show uTilde = (uTilde ∘ complexRotation) ∘ complexRotation.symm by ext w; simp]
      exact hCDPre.comp complexRotation.symm.contDiff.contDiffOn fun w hw ↦ by simpa using hw
    refine ⟨hOpen, hCD, fun w hw ↦ ?_⟩
    have hzV : complexRotation (complexRotation.symm w) ∈ V := by simpa using hw
    have huAt : ContDiffAt ℂ 3 uTilde (complexRotation (complexRotation.symm w)) :=
      (hCD.contDiffAt (hOpen.mem_nhds hzV)).of_le (by norm_num)
    have h0 := hEqPre (complexRotation.symm w) (by simpa using hw)
    rw [cmainEqOp_comp_complexRotation huAt, complexRotation.apply_symm_apply] at h0
    exact (mul_eq_zero.mp h0).resolve_left hI2
  · rintro ⟨hOpen, hCD, hEq⟩
    refine ⟨hOpen.preimage complexRotation.continuous,
      hCD.comp complexRotation.contDiff.contDiffOn fun _ hz ↦ hz, fun z hz ↦ ?_⟩
    have huAt : ContDiffAt ℂ 3 uTilde (complexRotation z) :=
      (hCD.contDiffAt (hOpen.mem_nhds hz)).of_le (by norm_num)
    rw [cmainEqOp_comp_complexRotation huAt, hEq (complexRotation z) hz, mul_zero]

/-- Unconditional non-degenerate witness showing that `IsCEulerEqSolutionOn` and
`IsCMainEqSolutionOn` are jointly inhabited via `complexRotation` with nonvanishing `uTilde`. -/
theorem complexRotation_solution_witness :
    ∃ V uTilde, IsCEulerEqSolutionOn V uTilde ∧
      IsCMainEqSolutionOn (complexRotation '' V) (fun w ↦ uTilde (complexRotation.symm w)) ∧
      V.Nonempty ∧ ∃ z ∈ V, uTilde z ≠ 0 := by
  let uTilde : CSpacetime → ℂ := fun z ↦ z 1
  have huTilde_cd : ∀ {n : ℕ∞ω}, ContDiff ℂ n uTilde := fun {n} ↦
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 1).contDiff
  have hcp : ∀ (i : Fin 3) (w : CSpacetime),
      cpderiv i uTilde w = if (1 : Fin 3) = i then 1 else 0 := fun i w ↦ by
    let p1 : CSpacetime →L[ℂ] ℂ :=
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 1
    change fderiv ℂ p1 w (cbasisVec i) = _
    rw [p1.fderiv]
    simp [p1, cbasisVec_apply]
  have hcp0 : ∀ (c : ℂ) (i : Fin 3) (v : CSpacetime),
      cpderiv i (fun _ : CSpacetime ↦ c) v = 0 := fun c i v ↦ by
    simp [cpderiv_def, fderiv_const_apply]
  have hsolTilde : IsCEulerEqSolutionOn Set.univ uTilde := by
    refine isCEulerEqSolutionOn_iff.mpr ⟨isOpen_univ, huTilde_cd.contDiffOn, fun w _ ↦ ?_⟩
    have hdt0 : cdt uTilde = fun _ ↦ 0 := by ext v; rw [cdt, hcp]; norm_num
    have hdx1 : cdx uTilde = fun _ ↦ 1 := by ext v; rw [cdx, hcp]; norm_num
    have hdy0 : cdy uTilde = fun _ ↦ 0 := by ext v; rw [cdy, hcp]; norm_num
    have hclap0 : clap uTilde = fun _ ↦ 0 := by
      ext v; rw [clap_def, hdx1, hdy0, cdx, cdy, hcp0, hcp0]; ring
    have hcdx0 : cdx (fun _ : CSpacetime ↦ (0 : ℂ)) = fun _ ↦ 0 := by ext v; exact hcp0 0 1 v
    have hcdy0 : cdy (fun _ : CSpacetime ↦ (0 : ℂ)) = fun _ ↦ 0 := by ext v; exact hcp0 0 2 v
    rw [ceulerEqOp_def, hdt0, hclap0, clap_def, cjacobi_def, hcdx0, hcdy0]
    simp [cdx, cdy, hcp0]
  have huRot_cd : ContDiff ℂ 4 (fun w ↦ uTilde (complexRotation.symm w)) :=
    huTilde_cd.comp complexRotation.symm.contDiff
  have hsolRot : IsCMainEqSolutionOn (complexRotation '' (Set.univ : Set CSpacetime))
      (fun w ↦ uTilde (complexRotation.symm w)) := by
    have himg : complexRotation '' (Set.univ : Set CSpacetime) = Set.univ :=
      Set.image_univ_of_surjective complexRotation.surjective
    rw [himg]
    refine isCMainEqSolutionOn_iff.mpr ⟨isOpen_univ, huRot_cd.contDiffOn, fun w _ ↦ ?_⟩
    have hdt0 : cdt (fun v ↦ uTilde (complexRotation.symm v)) = fun _ ↦ 0 := by
      ext v
      have heq : (fun y ↦ uTilde (complexRotation.symm y)) =
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 1).comp
            complexRotation.symm.toContinuousLinearMap := rfl
      rw [cdt, cpderiv_def, heq, ContinuousLinearMap.fderiv]
      simp [cbasisVec_apply]
    have hdy_const : cdy (fun v ↦ uTilde (complexRotation.symm v)) =
        fun _ ↦ -(1 + Complex.I) / 2 := by
      ext v
      have heq : (fun y ↦ uTilde (complexRotation.symm y)) =
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 1).comp
            complexRotation.symm.toContinuousLinearMap := rfl
      rw [cdy, cpderiv_def, heq, ContinuousLinearMap.fderiv]
      simp [cbasisVec_apply]
    have hdxy0 : cdxy (fun v ↦ uTilde (complexRotation.symm v)) = fun _ ↦ 0 := by
      ext v
      rw [cdxy_def, hdy_const, cdx, hcp0]
    have hcdx0 : cdx (fun _ : CSpacetime ↦ (0 : ℂ)) = fun _ ↦ 0 := by ext v; exact hcp0 0 1 v
    have hcdy0 : cdy (fun _ : CSpacetime ↦ (0 : ℂ)) = fun _ ↦ 0 := by ext v; exact hcp0 0 2 v
    rw [cmainEqOp_def, hdt0, hdxy0, cdxy_def, cjacobi_def, hcdx0, hcdy0]
    simp [cdx, hcp0]
  refine ⟨Set.univ, uTilde, hsolTilde, hsolRot, Set.univ_nonempty, ![0, 1, 0], Set.mem_univ _, ?_⟩
  simp [uTilde]

end ChainRule

/-! ### 4. Restriction Bridge Between Real and Complex Spacetime Operators -/

/-- Canonical `ℝ`-linear continuous embedding of real spacetime `Spacetime` into `CSpacetime`. -/
def ofRealSpacetime : Spacetime →L[ℝ] CSpacetime :=
  ContinuousLinearMap.pi fun i ↦
    Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i)

theorem ofRealSpacetime_def (z : Spacetime) : ofRealSpacetime z = fun i ↦ (z i : ℂ) := rfl

@[simp, grind =]
theorem ofRealSpacetime_apply (z : Spacetime) (i : Fin 3) :
    ofRealSpacetime z i = (z i : ℂ) := rfl

@[simp]
theorem ofRealSpacetime_basisVec (i : Fin 3) : ofRealSpacetime (basisVec i) = cbasisVec i := by
  ext j; by_cases h : j = i <;> simp [h]

section RealToComplexBridge

variable {U : Set Spacetime} {z : Spacetime}
  {fC aC bC uC : CSpacetime → ℂ} {fR aR bR uReal : Spacetime → ℝ}

private lemma cpderiv_ofRealSpacetime_of_eventuallyEq
    (hfC : DifferentiableAt ℂ fC (ofRealSpacetime z))
    (hEq : (fun w ↦ fC (ofRealSpacetime w)) =ᶠ[𝓝 z] fun w ↦ (fR w : ℂ)) (i : Fin 3) :
    cpderiv i fC (ofRealSpacetime z) = (pderiv i fR z : ℂ) := by
  have hfCR : DifferentiableAt ℝ fC (ofRealSpacetime z) := hfC.restrictScalars ℝ
  have hreEq : fR =ᶠ[𝓝 z] fun w ↦ Complex.reCLM (fC (ofRealSpacetime w)) := by
    filter_upwards [hEq] with w hw using by simpa using (congrArg Complex.reCLM hw).symm
  have hfR : DifferentiableAt ℝ fR z :=
    (Complex.reCLM.differentiableAt.comp z
      (hfCR.comp z ofRealSpacetime.differentiableAt)).congr_of_eventuallyEq hreEq
  have lhs_eq : fderiv ℝ (fun w ↦ fC (ofRealSpacetime w)) z (basisVec i) =
      cpderiv i fC (ofRealSpacetime z) := by
    change fderiv ℝ (fC ∘ ofRealSpacetime) z (basisVec i) = _
    rw [fderiv_comp z hfCR ofRealSpacetime.differentiableAt,
      hfC.fderiv_restrictScalars (𝕜 := ℝ), ofRealSpacetime.fderiv]
    simp [cpderiv_def]
  have rhs_eq : fderiv ℝ (fun w : Spacetime ↦ (fR w : ℂ)) z (basisVec i) = (pderiv i fR z : ℂ) := by
    change fderiv ℝ (Complex.ofRealCLM ∘ fR) z (basisVec i) = _
    rw [fderiv_comp z Complex.ofRealCLM.differentiableAt hfR, Complex.ofRealCLM.fderiv]
    simp [pderiv_def]
  rw [← lhs_eq, ← rhs_eq, hEq.fderiv_eq]

/-- First-order derivative compatibility between a `ℂ`-differentiable function on `CSpacetime` and
its real restriction on an open set `U ⊆ Spacetime`. -/
theorem cpderiv_ofRealSpacetime (hU : IsOpen U) (hz : z ∈ U)
    (hfC : DifferentiableAt ℂ fC (ofRealSpacetime z))
    (hEq : ∀ w ∈ U, fC (ofRealSpacetime w) = (fR w : ℂ)) (i : Fin 3) :
    cpderiv i fC (ofRealSpacetime z) = (pderiv i fR z : ℂ) :=
  cpderiv_ofRealSpacetime_of_eventuallyEq hfC (Eventually.mono (hU.mem_nhds hz) hEq) i

private lemma cdxy_ofRealSpacetime_of_eventuallyEq
    (hfC : ContDiffAt ℂ 2 fC (ofRealSpacetime z))
    (hEq : (fun w ↦ fC (ofRealSpacetime w)) =ᶠ[𝓝 z] fun w ↦ (fR w : ℂ)) :
    cdxy fC (ofRealSpacetime z) = (dxy fR z : ℂ) := by
  have hevC := ofRealSpacetime.continuous.continuousAt.eventually (hfC.eventually (by simp))
  have hdy : (fun w ↦ cdy fC (ofRealSpacetime w)) =ᶠ[𝓝 z] fun w ↦ (dy fR w : ℂ) := by
    filter_upwards [hevC, hEq.eventually_nhds] with w hwC hwEq using
      cpderiv_ofRealSpacetime_of_eventuallyEq (hwC.differentiableAt (by simp)) hwEq 2
  rw [cdxy_def, dxy_def]
  exact cpderiv_ofRealSpacetime_of_eventuallyEq
    ((contDiffAt_cpderiv hfC (m := 1) (by norm_num)).differentiableAt one_ne_zero) hdy 1

private lemma clap_ofRealSpacetime_of_eventuallyEq
    (hfC : ContDiffAt ℂ 2 fC (ofRealSpacetime z))
    (hEq : (fun w ↦ fC (ofRealSpacetime w)) =ᶠ[𝓝 z] fun w ↦ (fR w : ℂ)) :
    clap fC (ofRealSpacetime z) = (lap fR z : ℂ) := by
  have hevC := ofRealSpacetime.continuous.continuousAt.eventually (hfC.eventually (by simp))
  have hdx : (fun w ↦ cdx fC (ofRealSpacetime w)) =ᶠ[𝓝 z] fun w ↦ (dx fR w : ℂ) := by
    filter_upwards [hevC, hEq.eventually_nhds] with w hwC hwEq using
      cpderiv_ofRealSpacetime_of_eventuallyEq (hwC.differentiableAt (by simp)) hwEq 1
  have hdy : (fun w ↦ cdy fC (ofRealSpacetime w)) =ᶠ[𝓝 z] fun w ↦ (dy fR w : ℂ) := by
    filter_upwards [hevC, hEq.eventually_nhds] with w hwC hwEq using
      cpderiv_ofRealSpacetime_of_eventuallyEq (hwC.differentiableAt (by simp)) hwEq 2
  have hxx : cdx (cdx fC) (ofRealSpacetime z) = (dx (dx fR) z : ℂ) :=
    cpderiv_ofRealSpacetime_of_eventuallyEq
      ((contDiffAt_cpderiv hfC (m := 1) (by norm_num)).differentiableAt one_ne_zero) hdx 1
  have hyy : cdy (cdy fC) (ofRealSpacetime z) = (dy (dy fR) z : ℂ) :=
    cpderiv_ofRealSpacetime_of_eventuallyEq
      ((contDiffAt_cpderiv hfC (m := 1) (by norm_num)).differentiableAt one_ne_zero) hdy 2
  rw [clap_def, lap_def, Complex.ofReal_add, hxx, hyy]

private lemma cjacobi_ofRealSpacetime_of_eventuallyEq
    (haC : DifferentiableAt ℂ aC (ofRealSpacetime z))
    (hbC : DifferentiableAt ℂ bC (ofRealSpacetime z))
    (haEq : (fun w ↦ aC (ofRealSpacetime w)) =ᶠ[𝓝 z] fun w ↦ (aR w : ℂ))
    (hbEq : (fun w ↦ bC (ofRealSpacetime w)) =ᶠ[𝓝 z] fun w ↦ (bR w : ℂ)) :
    cjacobi aC bC (ofRealSpacetime z) = (jacobi aR bR z : ℂ) := by
  have hax : cdx aC (ofRealSpacetime z) = (dx aR z : ℂ) :=
    cpderiv_ofRealSpacetime_of_eventuallyEq haC haEq 1
  have hay : cdy aC (ofRealSpacetime z) = (dy aR z : ℂ) :=
    cpderiv_ofRealSpacetime_of_eventuallyEq haC haEq 2
  have hbx : cdx bC (ofRealSpacetime z) = (dx bR z : ℂ) :=
    cpderiv_ofRealSpacetime_of_eventuallyEq hbC hbEq 1
  have hby : cdy bC (ofRealSpacetime z) = (dy bR z : ℂ) :=
    cpderiv_ofRealSpacetime_of_eventuallyEq hbC hbEq 2
  rw [cjacobi_def, jacobi_def, hax, hay, hbx, hby]; push_cast; rfl

/-- Compatibility of `cdxy` and `dxy` along `ofRealSpacetime` on an open set `U`. -/
theorem cdxy_ofRealSpacetime (hU : IsOpen U) (hz : z ∈ U)
    (hfC : ContDiffAt ℂ 2 fC (ofRealSpacetime z))
    (hEq : ∀ w ∈ U, fC (ofRealSpacetime w) = (fR w : ℂ)) :
    cdxy fC (ofRealSpacetime z) = (dxy fR z : ℂ) :=
  cdxy_ofRealSpacetime_of_eventuallyEq hfC (Eventually.mono (hU.mem_nhds hz) hEq)

/-- Compatibility of `clap` and `lap` along `ofRealSpacetime` on an open set `U`. -/
theorem clap_ofRealSpacetime (hU : IsOpen U) (hz : z ∈ U)
    (hfC : ContDiffAt ℂ 2 fC (ofRealSpacetime z))
    (hEq : ∀ w ∈ U, fC (ofRealSpacetime w) = (fR w : ℂ)) :
    clap fC (ofRealSpacetime z) = (lap fR z : ℂ) :=
  clap_ofRealSpacetime_of_eventuallyEq hfC (Eventually.mono (hU.mem_nhds hz) hEq)

/-- Compatibility of the rotated Euler operator `cmainEqOp` with `mainEqOp` when a `C^3` complex
function `uC` restricts on an open set `U ⊆ Spacetime` to `(uReal w : ℂ)`. -/
theorem cmainEqOp_ofRealSpacetime (hU : IsOpen U) (hz : z ∈ U)
    (huC : ContDiffAt ℂ 3 uC (ofRealSpacetime z))
    (hEq : ∀ w ∈ U, uC (ofRealSpacetime w) = (uReal w : ℂ)) :
    cmainEqOp uC (ofRealSpacetime z) = (mainEqOp uReal z : ℂ) := by
  have hEv : (fun w ↦ uC (ofRealSpacetime w)) =ᶠ[𝓝 z] fun w ↦ (uReal w : ℂ) :=
    Eventually.mono (hU.mem_nhds hz) hEq
  have hevC := ofRealSpacetime.continuous.continuousAt.eventually (huC.eventually (by simp))
  have hdtEq : (fun w ↦ cdt uC (ofRealSpacetime w)) =ᶠ[𝓝 z] fun w ↦ (dt uReal w : ℂ) := by
    filter_upwards [hevC, hEv.eventually_nhds] with w hwC hwEq using
      cpderiv_ofRealSpacetime_of_eventuallyEq (hwC.differentiableAt (by simp)) hwEq 0
  have hdxyEq : (fun w ↦ cdxy uC (ofRealSpacetime w)) =ᶠ[𝓝 z] fun w ↦ (dxy uReal w : ℂ) := by
    filter_upwards [hevC, hEv.eventually_nhds] with w hwC hwEq using
      cdxy_ofRealSpacetime_of_eventuallyEq (hwC.of_le (by norm_num)) hwEq
  rw [cmainEqOp_def, mainEqOp_def, Complex.ofReal_sub,
    cdxy_ofRealSpacetime_of_eventuallyEq (contDiffAt_cpderiv huC (by norm_num)) hdtEq,
    cjacobi_ofRealSpacetime_of_eventuallyEq (huC.differentiableAt (by simp))
      ((contDiffAt_cdxy huC (m := 1) (by norm_num)).differentiableAt one_ne_zero) hEv hdxyEq]

/-- Compatibility of the vorticity Euler operator `ceulerEqOp` with `eulerEqOp` when a `C^3`
complex function `uC` restricts on an open set `U ⊆ Spacetime` to `(uReal w : ℂ)`. -/
theorem ceulerEqOp_ofRealSpacetime (hU : IsOpen U) (hz : z ∈ U)
    (huC : ContDiffAt ℂ 3 uC (ofRealSpacetime z))
    (hEq : ∀ w ∈ U, uC (ofRealSpacetime w) = (uReal w : ℂ)) :
    ceulerEqOp uC (ofRealSpacetime z) = (eulerEqOp uReal z : ℂ) := by
  have hEv : (fun w ↦ uC (ofRealSpacetime w)) =ᶠ[𝓝 z] fun w ↦ (uReal w : ℂ) :=
    Eventually.mono (hU.mem_nhds hz) hEq
  have hevC := ofRealSpacetime.continuous.continuousAt.eventually (huC.eventually (by simp))
  have hdtEq : (fun w ↦ cdt uC (ofRealSpacetime w)) =ᶠ[𝓝 z] fun w ↦ (dt uReal w : ℂ) := by
    filter_upwards [hevC, hEv.eventually_nhds] with w hwC hwEq using
      cpderiv_ofRealSpacetime_of_eventuallyEq (hwC.differentiableAt (by simp)) hwEq 0
  have hlapEq : (fun w ↦ clap uC (ofRealSpacetime w)) =ᶠ[𝓝 z] fun w ↦ (lap uReal w : ℂ) := by
    filter_upwards [hevC, hEv.eventually_nhds] with w hwC hwEq using
      clap_ofRealSpacetime_of_eventuallyEq (hwC.of_le (by norm_num)) hwEq
  rw [ceulerEqOp_def, eulerEqOp_def, Complex.ofReal_sub,
    clap_ofRealSpacetime_of_eventuallyEq (contDiffAt_cpderiv huC (by norm_num)) hdtEq,
    cjacobi_ofRealSpacetime_of_eventuallyEq (huC.differentiableAt (by simp))
      ((contDiffAt_clap huC (m := 1) (by norm_num)).differentiableAt one_ne_zero) hEv hlapEq]

private lemma contDiffOn_real_of_restrict {V : Set CSpacetime} {n : ℕ∞ω}
    (huC : ContDiffOn ℂ n uC V) (hUV : MapsTo ofRealSpacetime U V)
    (hEq : ∀ w ∈ U, uC (ofRealSpacetime w) = (uReal w : ℂ)) :
    ContDiffOn ℝ n uReal U :=
  (Complex.reCLM.contDiff.comp_contDiffOn
    ((huC.restrict_scalars ℝ).comp ofRealSpacetime.contDiff.contDiffOn hUV)).congr
    fun w hw ↦ by simpa using (congrArg Complex.reCLM (hEq w hw)).symm

/-- A `C^4` complex solution of `cmainEqOp uC = 0` on `V` whose restriction along
`ofRealSpacetime` on an open set `U` is real-valued yields a classical `C^4` real solution
`IsMainEqSolutionOn U uReal`. -/
theorem IsCMainEqSolutionOn.isMainEqSolutionOn_of_restrict {V : Set CSpacetime}
    (hSol : IsCMainEqSolutionOn V uC) (hU : IsOpen U) (hUV : MapsTo ofRealSpacetime U V)
    (hEq : ∀ w ∈ U, uC (ofRealSpacetime w) = (uReal w : ℂ)) :
    IsMainEqSolutionOn U uReal := by
  rcases hSol with ⟨hV, huC, hZero⟩
  refine isMainEqSolutionOn_iff.mpr ⟨hU, contDiffOn_real_of_restrict huC hUV hEq, fun w hw ↦ ?_⟩
  have huAt : ContDiffAt ℂ 3 uC (ofRealSpacetime w) :=
    (huC.contDiffAt (hV.mem_nhds (hUV hw))).of_le (by norm_num)
  have hc := cmainEqOp_ofRealSpacetime hU hw huAt hEq
  rw [hZero (ofRealSpacetime w) (hUV hw)] at hc
  exact Complex.ofReal_eq_zero.mp hc.symm

/-- A `C^4` complex solution of `ceulerEqOp uC = 0` on `V` whose restriction along
`ofRealSpacetime` on an open set `U` is real-valued yields a classical `C^4` real solution
`IsEulerEqSolutionOn U uReal`. -/
theorem IsCEulerEqSolutionOn.isEulerEqSolutionOn_of_restrict {V : Set CSpacetime}
    (hSol : IsCEulerEqSolutionOn V uC) (hU : IsOpen U) (hUV : MapsTo ofRealSpacetime U V)
    (hEq : ∀ w ∈ U, uC (ofRealSpacetime w) = (uReal w : ℂ)) :
    IsEulerEqSolutionOn U uReal := by
  rcases hSol with ⟨hV, huC, hZero⟩
  refine isEulerEqSolutionOn_iff.mpr ⟨hU, contDiffOn_real_of_restrict huC hUV hEq, fun w hw ↦ ?_⟩
  have huAt : ContDiffAt ℂ 3 uC (ofRealSpacetime w) :=
    (huC.contDiffAt (hV.mem_nhds (hUV hw))).of_le (by norm_num)
  have hc := ceulerEqOp_ofRealSpacetime hU hw huAt hEq
  rw [hZero (ofRealSpacetime w) (hUV hw)] at hc
  exact Complex.ofReal_eq_zero.mp hc.symm

end RealToComplexBridge

/-! ### 5. Differential Form Pullback and Restriction -/

section DifferentialFormPullback

/-- Pulling a closed complex 2-form back along `complexRotation.symm` yields a closed complex
2-form (`Morozov_ncls_for_Euler_eq.tex`, lines 568–570). -/
theorem pullback_complexRotation_symm_extDeriv_eq_zero
    {η : CSpacetime → CSpacetime [⋀^Fin 2]→L[ℂ] ℂ} {w : CSpacetime}
    (hη : DifferentiableAt ℂ η (complexRotation.symm w))
    (hdη : extDeriv η (complexRotation.symm w) = 0) :
    extDeriv (fun z ↦ (η (complexRotation.symm z)).compContinuousLinearMap
      complexRotation.symm.toContinuousLinearMap) w = 0 :=
  ContinuousLinearMap.extDeriv_pullback_eq_zero
    complexRotation.symm.toContinuousLinearMap hη hdη

private def restrictScalarsTwoFormCLM :
    (CSpacetime [⋀^Fin 2]→L[ℂ] ℂ) →L[ℝ] (CSpacetime [⋀^Fin 2]→L[ℝ] ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun α ↦ α.restrictScalars ℝ
      map_add' := fun _ _ ↦ by ext v; rfl
      map_smul' := fun _ _ ↦ by ext v; rfl }
    1
    fun α ↦ by
      rw [one_mul]
      refine ContinuousAlternatingMap.opNorm_le_bound _ (norm_nonneg α) fun v ↦ ?_
      exact α.le_opNorm v

private lemma differentiableAt_restrictScalars_twoForm
    {η : CSpacetime → CSpacetime [⋀^Fin 2]→L[ℂ] ℂ} {y : CSpacetime}
    (hη : DifferentiableAt ℂ η y) :
    DifferentiableAt ℝ (fun w ↦ (η w).restrictScalars ℝ) y :=
  restrictScalarsTwoFormCLM.differentiableAt.comp y (hη.restrictScalars ℝ)

private lemma extDeriv_restrictScalars_twoForm_eq_zero
    {η : CSpacetime → CSpacetime [⋀^Fin 2]→L[ℂ] ℂ} {y : CSpacetime}
    (hη : DifferentiableAt ℂ η y) (hdη : extDeriv η y = 0) :
    extDeriv (fun w ↦ (η w).restrictScalars ℝ) y = 0 := by
  ext v
  rw [extDeriv_apply (differentiableAt_restrictScalars_twoForm hη),
    ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
  have h0 := congrFun (congrArg DFunLike.coe hdη) v
  rw [extDeriv_apply hη, ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at h0
  have hterm : ∀ i : Fin 3,
      fderiv ℝ (fun x ↦ ((η x).restrictScalars ℝ) (i.removeNth v)) y (v i) =
        fderiv ℂ (fun x ↦ η x (i.removeNth v)) y (v i) := fun i ↦ by
    have hi : DifferentiableAt ℂ (fun x ↦ η x (i.removeNth v)) y :=
      (ContinuousAlternatingMap.apply ℂ CSpacetime ℂ (i.removeNth v)).differentiableAt.comp y hη
    change fderiv ℝ (fun x ↦ η x (i.removeNth v)) y (v i) = _
    rw [hi.fderiv_restrictScalars (𝕜 := ℝ)]
    rfl
  simp only [hterm]
  exact h0

/-- Restricting a closed complex 2-form to real spacetime along `ofRealSpacetime` and taking its
real part yields a closed real 2-form on `Spacetime`. -/
theorem restrict_ofRealSpacetime_extDeriv_eq_zero
    {η : CSpacetime → CSpacetime [⋀^Fin 2]→L[ℂ] ℂ} {z : Spacetime}
    (hη : DifferentiableAt ℂ η (ofRealSpacetime z))
    (hdη : extDeriv η (ofRealSpacetime z) = 0) :
    extDeriv (fun x ↦ Complex.reCLM.compContinuousAlternatingMap
      (((η (ofRealSpacetime x)).restrictScalars ℝ).compContinuousLinearMap
        ofRealSpacetime)) z = 0 := by
  let ηR : CSpacetime → CSpacetime [⋀^Fin 2]→L[ℝ] ℂ := fun w ↦ (η w).restrictScalars ℝ
  have hηR : DifferentiableAt ℝ ηR (ofRealSpacetime z) :=
    differentiableAt_restrictScalars_twoForm hη
  have hdηR : extDeriv ηR (ofRealSpacetime z) = 0 :=
    extDeriv_restrictScalars_twoForm_eq_zero hη hdη
  let pullCLM := ContinuousAlternatingMap.compContinuousLinearMapCLM
    (F := ℂ) (ι := Fin 2) ofRealSpacetime
  have hpull : DifferentiableAt ℝ
      (fun x ↦ (ηR (ofRealSpacetime x)).compContinuousLinearMap ofRealSpacetime) z :=
    pullCLM.differentiableAt.comp z (hηR.comp z ofRealSpacetime.differentiableAt)
  have hdpull : extDeriv
      (fun x ↦ (ηR (ofRealSpacetime x)).compContinuousLinearMap ofRealSpacetime) z = 0 :=
    ofRealSpacetime.extDeriv_pullback_eq_zero hηR hdηR
  rw [Complex.reCLM.extDeriv_compContinuousAlternatingMap hpull, hdpull]
  ext v
  simp

end DifferentialFormPullback

end EulerVorticity

end Papers.arxiv_2507_22578

end
