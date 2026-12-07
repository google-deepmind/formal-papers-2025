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

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import TauCeti.Analysis.Calculus.DifferentialForm.Basic
public import TauCeti.Analysis.Calculus.DifferentialForm.Wedge
public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Spacetime Partial Derivatives, Coordinate Forms, and Euler Vorticity Operators

This module establishes the foundational analytic and differential-form calculus on
`Spacetime := Fin 3 → ℝ` (with coordinates `t = z 0`, `x = z 1`, `y = z 2`) for the
two-dimensional Euler equation in vorticity form and its complex-rotated counterpart:

* Standard coordinate basis vectors `basisVec`, coordinate 1-forms `dtForm`, `dxForm`, `dyForm`,
  coordinate 2-forms `dxdy`, `dydt`, `dtdx`, and the volume 3-form `dtdxdy` built from
  `ContinuousAlternatingMap.wedge`.
* Coordinate partial derivatives `pderiv`, `dt`, `dx`, `dy`, the mixed operator `dxy = dx ∘ dy`,
  the spatial Laplacian `lap`, the Jacobian bracket `jacobi`, and the scaling operator
  `eulerScale`, together with `ContDiffOn` preservation, product/quotient rules, and Schwarz
  symmetry on open sets.
* Explicit exterior derivative formula `extDeriv_twoForm` for coordinate 2-forms `twoForm A K₁ K₂`.
* The rotated Euler operator `mainEqOp`, its linearization `linMainOp`, formal adjoint
  `adjMainOp`, differential covering operators `coveringOp₁`, `coveringOp₂`, and their
  real-variable Euler counterparts `eulerEqOp`, `linEulerOp`, `adjEulerOp`, `realCoveringOp₁`,
  `realCoveringOp₂`, together with open-domain solution predicates.

## Main declarations

* `Papers.arxiv_2507_22578.EulerVorticity.Spacetime`,
  `Papers.arxiv_2507_22578.EulerVorticity.basisVec`,
  `Papers.arxiv_2507_22578.EulerVorticity.dxdy`,
  `Papers.arxiv_2507_22578.EulerVorticity.dydt`, `Papers.arxiv_2507_22578.EulerVorticity.dtdx`,
  `Papers.arxiv_2507_22578.EulerVorticity.dtdxdy`
* `Papers.arxiv_2507_22578.EulerVorticity.pderiv`, `Papers.arxiv_2507_22578.EulerVorticity.dt`,
  `Papers.arxiv_2507_22578.EulerVorticity.dx`, `Papers.arxiv_2507_22578.EulerVorticity.dy`,
  `Papers.arxiv_2507_22578.EulerVorticity.dxy`, `Papers.arxiv_2507_22578.EulerVorticity.lap`,
  `Papers.arxiv_2507_22578.EulerVorticity.jacobi`,
  `Papers.arxiv_2507_22578.EulerVorticity.eulerScale`
* `Papers.arxiv_2507_22578.EulerVorticity.twoForm`,
  `Papers.arxiv_2507_22578.EulerVorticity.extDeriv_twoForm`,
  `Papers.arxiv_2507_22578.EulerVorticity.extDeriv_twoForm_eq_zero_iff`
* `Papers.arxiv_2507_22578.EulerVorticity.mainEqOp`,
  `Papers.arxiv_2507_22578.EulerVorticity.linMainOp`,
  `Papers.arxiv_2507_22578.EulerVorticity.adjMainOp`,
  `Papers.arxiv_2507_22578.EulerVorticity.coveringOp₁`,
  `Papers.arxiv_2507_22578.EulerVorticity.coveringOp₂`
* `Papers.arxiv_2507_22578.EulerVorticity.eulerEqOp`,
  `Papers.arxiv_2507_22578.EulerVorticity.linEulerOp`,
  `Papers.arxiv_2507_22578.EulerVorticity.adjEulerOp`,
  `Papers.arxiv_2507_22578.EulerVorticity.realCoveringOp₁`,
  `Papers.arxiv_2507_22578.EulerVorticity.realCoveringOp₂`
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2507_22578

namespace EulerVorticity

open ContinuousAlternatingMap Filter Set
open scoped ContDiff Topology

/-! ### 1. Spacetime Carrier and Coordinate Differential Forms -/

/-- Three-dimensional spacetime `Fin 3 → ℝ` with coordinates `(t, x, y) = (z 0, z 1, z 2)`. -/
abbrev Spacetime : Type := Fin 3 → ℝ

/-- Standard coordinate basis vector `e_i` on `Spacetime` (`e_0 = ∂_t`, `e_1 = ∂_x`, `e_2 = ∂_y`).
-/
def basisVec (i : Fin 3) : Spacetime := Pi.single i 1

theorem basisVec_def (i : Fin 3) : basisVec i = Pi.single i 1 := rfl

@[simp, grind =]
theorem basisVec_apply (i j : Fin 3) : basisVec i j = if j = i then 1 else 0 := by
  simp [basisVec, Pi.single_apply]

/-- Linear expansion of any spacetime vector in the coordinate basis. -/
theorem eq_sum_basisVec (v : Spacetime) : v = ∑ i : Fin 3, v i • basisVec i := by
  ext j
  simp

/-- Coordinate projection 1-form `dz_i` on `Spacetime`. -/
def coordForm (i : Fin 3) : Spacetime [⋀^Fin 1]→L[ℝ] ℝ :=
  ofSubsingleton ℝ Spacetime ℝ 0 (ContinuousLinearMap.proj i)

theorem coordForm_def (i : Fin 3) :
    coordForm i = ofSubsingleton ℝ Spacetime ℝ 0 (ContinuousLinearMap.proj i) := rfl

@[simp, grind =]
theorem coordForm_apply (i : Fin 3) (v : Fin 1 → Spacetime) : coordForm i v = v 0 i := rfl

/-- The time coordinate 1-form `dt`. -/
abbrev dtForm : Spacetime [⋀^Fin 1]→L[ℝ] ℝ := coordForm 0

/-- The first spatial coordinate 1-form `dx`. -/
abbrev dxForm : Spacetime [⋀^Fin 1]→L[ℝ] ℝ := coordForm 1

/-- The second spatial coordinate 1-form `dy`. -/
abbrev dyForm : Spacetime [⋀^Fin 1]→L[ℝ] ℝ := coordForm 2

/-- The coordinate 2-form `dx ∧ dy`. -/
def dxdy : Spacetime [⋀^Fin 2]→L[ℝ] ℝ := dxForm.wedge dyForm

/-- The coordinate 2-form `dy ∧ dt`. -/
def dydt : Spacetime [⋀^Fin 2]→L[ℝ] ℝ := dyForm.wedge dtForm

/-- The coordinate 2-form `dt ∧ dx`. -/
def dtdx : Spacetime [⋀^Fin 2]→L[ℝ] ℝ := dtForm.wedge dxForm

/-- The coordinate volume 3-form `dt ∧ dx ∧ dy`. -/
def dtdxdy : Spacetime [⋀^Fin 3]→L[ℝ] ℝ := (dtForm.wedge dxForm).wedge dyForm

theorem dxdy_def : dxdy = dxForm.wedge dyForm := rfl
theorem dydt_def : dydt = dyForm.wedge dtForm := rfl
theorem dtdx_def : dtdx = dtForm.wedge dxForm := rfl
theorem dtdxdy_def : dtdxdy = (dtForm.wedge dxForm).wedge dyForm := rfl

@[simp]
theorem dxdy_apply (v w : Spacetime) : dxdy ![v, w] = v 1 * w 2 - v 2 * w 1 := by
  simp [dxdy_def, coordForm]; ring

@[simp]
theorem dydt_apply (v w : Spacetime) : dydt ![v, w] = v 2 * w 0 - v 0 * w 2 := by
  simp [dydt_def, coordForm]; ring

@[simp]
theorem dtdx_apply (v w : Spacetime) : dtdx ![v, w] = v 0 * w 1 - v 1 * w 0 := by
  simp [dtdx_def, coordForm]; ring

@[simp]
theorem dtdxdy_basis : dtdxdy ![basisVec 0, basisVec 1, basisVec 2] = 1 := by
  have hflip : dtdxdy ![basisVec 0, basisVec 1, basisVec 2] =
      ((-1 : ℝ) ^ (2 * 1)) • (dyForm.wedge (dtForm.wedge dxForm))
        (![basisVec 0, basisVec 1, basisVec 2] ∘ Fin.cast (Nat.add_comm 1 2)) := by
    rw [dtdxdy_def]
    exact wedge_comm (dtForm.wedge dxForm) dyForm ![basisVec 0, basisVec 1, basisVec 2]
  rw [hflip]
  have hcomm_cast : (![basisVec 0, basisVec 1, basisVec 2] : Fin 3 → Spacetime) ∘
      Fin.cast (Nat.add_comm 1 2) = ![basisVec 0, basisVec 1, basisVec 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hcomm_cast]
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hσ : Matrix.vecCons (basisVec 2) ![basisVec 0, basisVec 1] ∘ σ =
      ![basisVec 0, basisVec 1, basisVec 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [σ, Equiv.swap_apply_def]
  have hsign : Equiv.Perm.sign σ = 1 := by
    simp [σ]
  have hperm := (dyForm.wedge (dtForm.wedge dxForm)).toAlternatingMap.map_perm
    (Matrix.vecCons (basisVec 2) ![basisVec 0, basisVec 1]) σ
  rw [ContinuousAlternatingMap.coe_toAlternatingMap, hsign, one_smul] at hperm
  have hperm' : (dyForm.wedge (dtForm.wedge dxForm)) ![basisVec 0, basisVec 1, basisVec 2] =
      (dyForm.wedge (dtForm.wedge dxForm))
        (Matrix.vecCons (basisVec 2) ![basisVec 0, basisVec 1]) := by
    rw [← hσ]; exact hperm
  have hcast3 : (Matrix.vecCons (basisVec 2) ![basisVec 0, basisVec 1] ∘
      Fin.cast (Nat.add_comm 1 2)) = Matrix.vecCons (basisVec 2) ![basisVec 0, basisVec 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hdy : ∀ i : Fin 2, dyForm ![(![basisVec 0, basisVec 1] : Fin 2 → Spacetime) i] = 0 := by
    intro i; fin_cases i <;> rfl
  have hw := pairedWedge_apply_vecCons_of_forall (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.mul ℝ ℝ).continuous₂ dyForm (dtForm.wedge dxForm) (basisVec 2)
    ![basisVec 0, basisVec 1] hdy
  rw [hcast3, ← wedge_def] at hw
  rw [hperm', hw]
  have hdt : (dtForm.wedge dxForm) ![basisVec 0, basisVec 1] = 1 := by
    simp [coordForm, basisVec]
  have hdy1 : dyForm ![basisVec 2] = 1 := by simp [coordForm, basisVec]
  rw [hdy1, hdt]
  norm_num

/-- Any alternating 3-form on `Spacetime` is a scalar multiple of `dtdxdy`. -/
theorem alternating_fin3_eq_smul_dtdxdy (α : Spacetime [⋀^Fin 3]→L[ℝ] ℝ) :
    α = (α ![basisVec 0, basisVec 1, basisVec 2]) • dtdxdy := by
  let δ : Spacetime [⋀^Fin 3]→L[ℝ] ℝ := α - (α ![basisVec 0, basisVec 1, basisVec 2]) • dtdxdy
  have hvec : ![basisVec 0, basisVec 1, basisVec 2] = basisVec := by
    ext i j; fin_cases i <;> rfl
  have hδ0 : δ basisVec = 0 := by rw [← hvec]; simp [δ]
  have hδ_perm : ∀ σ : Equiv.Perm (Fin 3), δ (fun i ↦ basisVec (σ i)) = 0 := by
    intro σ
    have hperm := δ.toAlternatingMap.map_perm basisVec σ
    rw [coe_toAlternatingMap, hδ0, smul_zero] at hperm
    exact hperm
  have hδ_fun : ∀ f : Fin 3 → Fin 3, δ (fun i ↦ basisVec (f i)) = 0 := by
    intro f
    by_cases hf : Function.Injective f
    · have hbij : Function.Bijective f :=
        (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, rfl⟩
      exact hδ_perm (Equiv.ofBijective f hbij)
    · simp only [Function.Injective, not_forall] at hf
      obtain ⟨i, j, hij, hne⟩ := hf
      exact δ.map_eq_zero_of_eq (fun k ↦ basisVec (f k)) (by simp [hij]) hne
  ext v
  have hv' : v = fun i ↦ ∑ j ∈ Finset.univ, v i j • basisVec j :=
    funext fun i ↦ eq_sum_basisVec (v i)
  have hzero : δ v = 0 := by
    rw [hv']
    change δ.toAlternatingMap.toMultilinearMap (fun i ↦ ∑ j ∈ Finset.univ, v i j • basisVec j) = 0
    rw [MultilinearMap.map_sum_finset]
    exact Finset.sum_eq_zero fun f _ ↦ by
      rw [MultilinearMap.map_smul_univ]
      change (∏ i, v i (f i)) • δ (fun i ↦ basisVec (f i)) = 0
      rw [hδ_fun f, smul_zero]
  simpa [δ, sub_eq_zero] using hzero

/-! ### 2. Coordinate Partial Derivatives and Differential Operators -/

/-- First-order partial derivative `∂_i f` on `Spacetime` (`i = 0, 1, 2` for `t, x, y`). -/
def pderiv (i : Fin 3) (f : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  fderiv ℝ f z (basisVec i)

theorem pderiv_def (i : Fin 3) (f : Spacetime → ℝ) (z : Spacetime) :
    pderiv i f z = fderiv ℝ f z (basisVec i) := rfl

/-- Partial derivative with respect to `t` (`z 0`). -/
abbrev dt (f : Spacetime → ℝ) : Spacetime → ℝ := pderiv 0 f

/-- Partial derivative with respect to `x` (`z 1`). -/
abbrev dx (f : Spacetime → ℝ) : Spacetime → ℝ := pderiv 1 f

/-- Partial derivative with respect to `y` (`z 2`). -/
abbrev dy (f : Spacetime → ℝ) : Spacetime → ℝ := pderiv 2 f

/-- Mixed spatial operator `\mathcal{D}(f) = f_{xy} = \partial_x(\partial_y f)`. -/
def dxy (f : Spacetime → ℝ) : Spacetime → ℝ := dx (dy f)

theorem dxy_def (f : Spacetime → ℝ) : dxy f = dx (dy f) := rfl

/-- Spatial Laplacian `\Delta f = f_{xx} + f_{yy}`. -/
def lap (f : Spacetime → ℝ) (z : Spacetime) : ℝ := dx (dx f) z + dy (dy f) z

theorem lap_def (f : Spacetime → ℝ) (z : Spacetime) :
    lap f z = dx (dx f) z + dy (dy f) z := rfl

/-- Spatial Jacobian bracket `J(a, b) = a_x b_y - a_y b_x`. -/
def jacobi (a b : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  dx a z * dy b z - dy a z * dx b z

theorem jacobi_def (a b : Spacetime → ℝ) (z : Spacetime) :
    jacobi a b z = dx a z * dy b z - dy a z * dx b z := rfl

/-- Spatial Euler scaling operator `E(f) = x f_x + y f_y - 2 f`. -/
def eulerScale (f : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  z 1 * dx f z + z 2 * dy f z - 2 * f z

theorem eulerScale_def (f : Spacetime → ℝ) (z : Spacetime) :
    eulerScale f z = z 1 * dx f z + z 2 * dy f z - 2 * f z := rfl

section PartialDerivAPI

variable {i j : Fin 3} {f g : Spacetime → ℝ} {z : Spacetime} {U : Set Spacetime}

theorem pderiv_const (c : ℝ) : pderiv i (fun _ ↦ c) z = 0 := by
  simp [pderiv_def]

@[simp, grind =]
theorem pderiv_zero : pderiv i (0 : Spacetime → ℝ) z = 0 := by
  simp [pderiv_def]

theorem pderiv_coord (k : Fin 3) :
    pderiv i (fun w : Spacetime ↦ w k) z = if k = i then 1 else 0 := by
  have hclm : (fun w : Spacetime ↦ w k) = (ContinuousLinearMap.proj k : Spacetime →L[ℝ] ℝ) := rfl
  rw [pderiv_def, hclm, ContinuousLinearMap.fderiv]
  simp [basisVec_apply]

theorem pderiv_congr_of_eventuallyEq (h : f =ᶠ[𝓝 z] g) : pderiv i f z = pderiv i g z := by
  rw [pderiv_def, pderiv_def, h.fderiv_eq]

theorem pderiv_congrOn_of_isOpen (hU : IsOpen U) (h : EqOn f g U) (hz : z ∈ U) :
    pderiv i f z = pderiv i g z :=
  pderiv_congr_of_eventuallyEq (Filter.Eventually.mono (hU.mem_nhds hz) fun _ hw ↦ h hw)

theorem pderiv_add (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    pderiv i (fun w ↦ f w + g w) z = pderiv i f z + pderiv i g z := by
  simp [pderiv_def, fderiv_fun_add hf hg]

theorem pderiv_sub (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    pderiv i (fun w ↦ f w - g w) z = pderiv i f z - pderiv i g z := by
  simp [pderiv_def, fderiv_fun_sub hf hg]

theorem pderiv_neg : pderiv i (fun w ↦ -f w) z = -pderiv i f z := by
  simp [pderiv_def, fderiv_fun_neg]

theorem pderiv_const_mul (c : ℝ) (hf : DifferentiableAt ℝ f z) :
    pderiv i (fun w ↦ c * f w) z = c * pderiv i f z := by
  have h : (fun w ↦ c * f w) = c • f := rfl
  rw [pderiv_def, h, fderiv_const_smul hf]
  simp [pderiv_def, smul_eq_mul]

theorem pderiv_mul (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    pderiv i (fun w ↦ f w * g w) z = pderiv i f z * g z + f z * pderiv i g z := by
  rw [pderiv_def, fderiv_fun_mul hf hg]
  simp [pderiv_def]; ring

theorem pderiv_inv (hg : DifferentiableAt ℝ g z) (hgz : g z ≠ 0) :
    pderiv i (fun w ↦ (g w)⁻¹) z = -pderiv i g z / (g z) ^ 2 := by
  have h := ((hasFDerivAt_inv hgz).comp z hg.hasFDerivAt).fderiv
  change fderiv ℝ ((fun x ↦ x⁻¹) ∘ g) z (basisVec i) = -pderiv i g z / (g z) ^ 2
  rw [h]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, pderiv_def]
  ring

theorem pderiv_div (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (hgz : g z ≠ 0) :
    pderiv i (fun w ↦ f w / g w) z =
      (pderiv i f z * g z - f z * pderiv i g z) / (g z) ^ 2 := by
  have hdiv : (fun w ↦ f w / g w) = fun w ↦ f w * (g w)⁻¹ := by ext w; exact div_eq_mul_inv _ _
  rw [hdiv, pderiv_mul hf (hg.fun_inv hgz), pderiv_inv hg hgz]
  field_simp [hgz]
  ring

/-- `ContDiffAt` regularity descends along coordinate partial derivatives. -/
theorem contDiffAt_pderiv {n : ℕ∞ω} (hf : ContDiffAt ℝ n f z) {m : ℕ∞ω}
    (hmn : m + 1 ≤ n) : ContDiffAt ℝ m (pderiv i f) z := by
  have h1 : ContDiffAt ℝ m (fderiv ℝ f) z := hf.fderiv_right hmn
  exact h1.clm_apply contDiffAt_const

/-- `ContDiffOn` on an open set descends along coordinate partial derivatives. -/
theorem contDiffOn_pderiv {n : ℕ∞ω} (hf : ContDiffOn ℝ n f U) (hU : IsOpen U) {m : ℕ∞ω}
    (hmn : m + 1 ≤ n) : ContDiffOn ℝ m (pderiv i f) U :=
  fun _ hw ↦ (contDiffAt_pderiv (hf.contDiffAt (hU.mem_nhds hw)) hmn).contDiffWithinAt

/-- `ContDiff` descends along coordinate partial derivatives. -/
theorem contDiff_pderiv {n : ℕ∞ω} (hf : ContDiff ℝ n f) {m : ℕ∞ω} (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (pderiv i f) :=
  contDiff_iff_contDiffAt.2 fun _ ↦ contDiffAt_pderiv hf.contDiffAt hmn

theorem contDiffAt_dxy {n : ℕ∞ω} (hf : ContDiffAt ℝ n f z) {m : ℕ∞ω} (hmn : m + 2 ≤ n) :
    ContDiffAt ℝ m (dxy f) z := by
  have h1 : (m + 1) + 1 ≤ n := by simpa [add_assoc, one_add_one_eq_two] using hmn
  exact contDiffAt_pderiv (contDiffAt_pderiv hf h1) le_rfl

theorem contDiffOn_dxy {n : ℕ∞ω} (hf : ContDiffOn ℝ n f U) (hU : IsOpen U) {m : ℕ∞ω}
    (hmn : m + 2 ≤ n) : ContDiffOn ℝ m (dxy f) U :=
  fun _ hw ↦ (contDiffAt_dxy (hf.contDiffAt (hU.mem_nhds hw)) hmn).contDiffWithinAt

theorem contDiffAt_lap {n : ℕ∞ω} (hf : ContDiffAt ℝ n f z) {m : ℕ∞ω} (hmn : m + 2 ≤ n) :
    ContDiffAt ℝ m (lap f) z := by
  have h2 : (m + 1) + 1 ≤ n := by simpa [add_assoc, one_add_one_eq_two] using hmn
  exact (contDiffAt_pderiv (contDiffAt_pderiv hf h2) le_rfl).add
    (contDiffAt_pderiv (contDiffAt_pderiv hf h2) le_rfl)

theorem contDiffOn_lap {n : ℕ∞ω} (hf : ContDiffOn ℝ n f U) (hU : IsOpen U) {m : ℕ∞ω}
    (hmn : m + 2 ≤ n) : ContDiffOn ℝ m (lap f) U :=
  fun _ hw ↦ (contDiffAt_lap (hf.contDiffAt (hU.mem_nhds hw)) hmn).contDiffWithinAt

theorem contDiffAt_jacobi {n : ℕ∞ω} {a b : Spacetime → ℝ}
    (ha : ContDiffAt ℝ n a z) (hb : ContDiffAt ℝ n b z) {m : ℕ∞ω} (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (jacobi a b) z :=
  ((contDiffAt_pderiv ha hmn).mul (contDiffAt_pderiv hb hmn)).sub
    ((contDiffAt_pderiv ha hmn).mul (contDiffAt_pderiv hb hmn))

theorem contDiffOn_jacobi {n : ℕ∞ω} {a b : Spacetime → ℝ}
    (ha : ContDiffOn ℝ n a U) (hU : IsOpen U) (hb : ContDiffOn ℝ n b U) {m : ℕ∞ω} (hmn : m +
      1 ≤ n) :
    ContDiffOn ℝ m (jacobi a b) U :=
  fun _ hw ↦
    (contDiffAt_jacobi (ha.contDiffAt (hU.mem_nhds hw)) (hb.contDiffAt
      (hU.mem_nhds hw)) hmn).contDiffWithinAt

theorem contDiffAt_eulerScale {n : ℕ∞ω} (hf : ContDiffAt ℝ n f z) {m : ℕ∞ω} (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (eulerScale f) z := by
  have hf0 : ContDiffAt ℝ m f z := hf.of_le (le_trans le_self_add hmn)
  have hx : ContDiffAt ℝ m (fun w : Spacetime ↦ w 1) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).contDiff.contDiffAt
  have hy : ContDiffAt ℝ m (fun w : Spacetime ↦ w 2) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).contDiff.contDiffAt
  exact ((hx.mul (contDiffAt_pderiv hf hmn)).add (hy.mul (contDiffAt_pderiv hf hmn))).sub
    (contDiffAt_const.mul hf0)

theorem contDiffOn_eulerScale {n : ℕ∞ω} (hf : ContDiffOn ℝ n f U) (hU : IsOpen U) {m : ℕ∞ω}
    (hmn : m + 1 ≤ n) : ContDiffOn ℝ m (eulerScale f) U :=
  fun _ hw ↦ (contDiffAt_eulerScale (hf.contDiffAt (hU.mem_nhds hw)) hmn).contDiffWithinAt

/-- **Schwarz symmetry** of second partial derivatives at a `C²` point. -/
theorem pderiv_comm (hf : ContDiffAt ℝ 2 f z) (i j : Fin 3) :
    pderiv i (pderiv j f) z = pderiv j (pderiv i f) z := by
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  change fderiv ℝ (fun y ↦ fderiv ℝ f y (basisVec j)) z (basisVec i) =
    fderiv ℝ (fun y ↦ fderiv ℝ f y (basisVec i)) z (basisVec j)
  rw [fderiv_clm_apply hf' (differentiableAt_const _),
    fderiv_clm_apply hf' (differentiableAt_const _)]
  simpa using hf.isSymmSndFDerivAt (by simp) (basisVec i) (basisVec j)

theorem dxy_eq_dy_dx (hf : ContDiffAt ℝ 2 f z) : dxy f z = dy (dx f) z :=
  pderiv_comm hf 1 2

theorem pderiv_dxy_eq_dxy_pderiv (hf : ContDiffAt ℝ 3 f z) (i : Fin 3) :
    pderiv i (dxy f) z = dxy (pderiv i f) z := by
  have hfx : ContDiffAt ℝ 2 (dy f) z := contDiffAt_pderiv hf (by norm_num)
  have hf_eq : pderiv i (dy f) =ᶠ[𝓝 z] dy (pderiv i f) := by
    filter_upwards [hf.eventually (by simp)] with w hw
    exact pderiv_comm (hw.of_le (by norm_num)) i 2
  calc pderiv i (dxy f) z
      = pderiv i (dx (dy f)) z := rfl
    _ = dx (pderiv i (dy f)) z := pderiv_comm hfx i 1
    _ = dx (dy (pderiv i f)) z := pderiv_congr_of_eventuallyEq hf_eq
    _ = dxy (pderiv i f) z := rfl

theorem dt_dxy_eq_dxy_dt (hf : ContDiffAt ℝ 3 f z) : dt (dxy f) z = dxy (dt f) z :=
  pderiv_dxy_eq_dxy_pderiv hf 0

theorem dx_dxy_eq_dxy_dx (hf : ContDiffAt ℝ 3 f z) : dx (dxy f) z = dxy (dx f) z :=
  pderiv_dxy_eq_dxy_pderiv hf 1

theorem dy_dxy_eq_dxy_dy (hf : ContDiffAt ℝ 3 f z) : dy (dxy f) z = dxy (dy f) z :=
  pderiv_dxy_eq_dxy_pderiv hf 2

theorem pderiv_lap_eq_lap_pderiv (hf : ContDiffAt ℝ 3 f z) (i : Fin 3) :
    pderiv i (lap f) z = lap (pderiv i f) z := by
  have hxx : ContDiffAt ℝ 2 (dx f) z := contDiffAt_pderiv hf (by norm_num)
  have hyy : ContDiffAt ℝ 2 (dy f) z := contDiffAt_pderiv hf (by norm_num)
  have hd_xx : DifferentiableAt ℝ (dx (dx f)) z :=
    (contDiffAt_pderiv (contDiffAt_pderiv hf (m := 2) (by norm_num)) (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
  have hd_yy : DifferentiableAt ℝ (dy (dy f)) z :=
    (contDiffAt_pderiv (contDiffAt_pderiv hf (m := 2) (by norm_num)) (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
  have h_eq1 : pderiv i (dx f) =ᶠ[𝓝 z] dx (pderiv i f) := by
    filter_upwards [hf.eventually (by simp)] with w hw using
      pderiv_comm (hw.of_le (by norm_num)) i 1
  have h_eq2 : pderiv i (dy f) =ᶠ[𝓝 z] dy (pderiv i f) := by
    filter_upwards [hf.eventually (by simp)] with w hw using
      pderiv_comm (hw.of_le (by norm_num)) i 2
  rw [show lap f = fun w ↦ dx (dx f) w + dy (dy f) w from rfl, pderiv_add hd_xx hd_yy,
    pderiv_comm hxx i 1, pderiv_comm hyy i 2,
    pderiv_congr_of_eventuallyEq h_eq1, pderiv_congr_of_eventuallyEq h_eq2, lap_def]

theorem dt_lap_eq_lap_dt (hf : ContDiffAt ℝ 3 f z) : dt (lap f) z = lap (dt f) z :=
  pderiv_lap_eq_lap_pderiv hf 0

theorem dx_lap_eq_lap_dx (hf : ContDiffAt ℝ 3 f z) : dx (lap f) z = lap (dx f) z :=
  pderiv_lap_eq_lap_pderiv hf 1

theorem dy_lap_eq_lap_dy (hf : ContDiffAt ℝ 3 f z) : dy (lap f) z = lap (dy f) z :=
  pderiv_lap_eq_lap_pderiv hf 2

/-- Congruence for `dxy` on an open set. -/
theorem dxy_congrOn_of_isOpen (hU : IsOpen U) (h : EqOn f g U) (hz : z ∈ U) :
    dxy f z = dxy g z := by
  apply pderiv_congrOn_of_isOpen hU _ hz
  intro w hw
  exact pderiv_congrOn_of_isOpen hU h hw

/-- Congruence for `lap` on an open set. -/
theorem lap_congrOn_of_isOpen (hU : IsOpen U) (h : EqOn f g U) (hz : z ∈ U) :
    lap f z = lap g z := by
  rw [lap_def, lap_def]
  congr 1
  · exact pderiv_congrOn_of_isOpen hU (fun _ hw ↦ pderiv_congrOn_of_isOpen hU h hw) hz
  · exact pderiv_congrOn_of_isOpen hU (fun _ hw ↦ pderiv_congrOn_of_isOpen hU h hw) hz

/-- Congruence for `jacobi` on an open set. -/
theorem jacobi_congrOn_of_isOpen {a₁ a₂ b₁ b₂ : Spacetime → ℝ} (hU : IsOpen U)
    (ha : EqOn a₁ a₂ U) (hb : EqOn b₁ b₂ U) (hz : z ∈ U) :
    jacobi a₁ b₁ z = jacobi a₂ b₂ z := by
  simp only [jacobi_def, pderiv_congrOn_of_isOpen hU ha hz, pderiv_congrOn_of_isOpen hU hb hz]

/-- `jacobi` is antisymmetric. -/
theorem jacobi_antisymm (a b : Spacetime → ℝ) (z : Spacetime) :
    jacobi a b z = -jacobi b a z := by
  simp only [jacobi_def]
  ring

@[simp]
theorem jacobi_self (a : Spacetime → ℝ) (z : Spacetime) : jacobi a a z = 0 := by
  simp [jacobi_def, mul_comm]

theorem jacobi_add_left (a₁ a₂ b : Spacetime → ℝ)
    (ha₁ : DifferentiableAt ℝ a₁ z) (ha₂ : DifferentiableAt ℝ a₂ z) :
    jacobi (fun w ↦ a₁ w + a₂ w) b z = jacobi a₁ b z + jacobi a₂ b z := by
  simp only [jacobi_def, pderiv_add ha₁ ha₂]
  ring

theorem jacobi_add_right (a b₁ b₂ : Spacetime → ℝ)
    (hb₁ : DifferentiableAt ℝ b₁ z) (hb₂ : DifferentiableAt ℝ b₂ z) :
    jacobi a (fun w ↦ b₁ w + b₂ w) z = jacobi a b₁ z + jacobi a b₂ z := by
  simp only [jacobi_def, pderiv_add hb₁ hb₂]
  ring

theorem jacobi_sub_left (a₁ a₂ b : Spacetime → ℝ)
    (ha₁ : DifferentiableAt ℝ a₁ z) (ha₂ : DifferentiableAt ℝ a₂ z) :
    jacobi (fun w ↦ a₁ w - a₂ w) b z = jacobi a₁ b z - jacobi a₂ b z := by
  simp only [jacobi_def, pderiv_sub ha₁ ha₂]
  ring

theorem jacobi_sub_right (a b₁ b₂ : Spacetime → ℝ)
    (hb₁ : DifferentiableAt ℝ b₁ z) (hb₂ : DifferentiableAt ℝ b₂ z) :
    jacobi a (fun w ↦ b₁ w - b₂ w) z = jacobi a b₁ z - jacobi a b₂ z := by
  simp only [jacobi_def, pderiv_sub hb₁ hb₂]
  ring

theorem jacobi_const_mul_left (c : ℝ) (a b : Spacetime → ℝ) (ha : DifferentiableAt ℝ a z) :
    jacobi (fun w ↦ c * a w) b z = c * jacobi a b z := by
  simp only [jacobi_def, pderiv_const_mul c ha]
  ring

theorem jacobi_const_mul_right (c : ℝ) (a b : Spacetime → ℝ) (hb : DifferentiableAt ℝ b z) :
    jacobi a (fun w ↦ c * b w) z = c * jacobi a b z := by
  simp only [jacobi_def, pderiv_const_mul c hb]
  ring

theorem dxy_add (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) :
    dxy (fun w ↦ f w + g w) z = dxy f z + dxy g z := by
  have h1 : dy (fun w ↦ f w + g w) =ᶠ[𝓝 z] fun w ↦ dy f w + dy g w := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with w hfw hgw
    exact pderiv_add (hfw.differentiableAt (by norm_num)) (hgw.differentiableAt (by norm_num))
  rw [dxy_def]
  change pderiv 1 (dy fun w ↦ f w + g w) z = dxy f z + dxy g z
  rw [pderiv_congr_of_eventuallyEq h1,
    pderiv_add ((contDiffAt_pderiv hf (m := 1) (by norm_num)).differentiableAt one_ne_zero)
      ((contDiffAt_pderiv hg (m := 1) (by norm_num)).differentiableAt one_ne_zero)]
  rfl

theorem dxy_sub (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) :
    dxy (fun w ↦ f w - g w) z = dxy f z - dxy g z := by
  have h1 : dy (fun w ↦ f w - g w) =ᶠ[𝓝 z] fun w ↦ dy f w - dy g w := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with w hfw hgw
    exact pderiv_sub (hfw.differentiableAt (by norm_num)) (hgw.differentiableAt (by norm_num))
  rw [dxy_def]
  change pderiv 1 (dy fun w ↦ f w - g w) z = dxy f z - dxy g z
  rw [pderiv_congr_of_eventuallyEq h1,
    pderiv_sub ((contDiffAt_pderiv hf (m := 1) (by norm_num)).differentiableAt one_ne_zero)
      ((contDiffAt_pderiv hg (m := 1) (by norm_num)).differentiableAt one_ne_zero)]
  rfl

theorem dxy_neg : dxy (fun w ↦ -f w) z = -dxy f z := by
  have h1 : dy (fun w ↦ -f w) = fun w ↦ -dy f w := funext fun _ ↦ pderiv_neg
  rw [dxy_def]
  change pderiv 1 (dy fun w ↦ -f w) z = -dxy f z
  rw [h1, pderiv_neg]
  rfl

theorem dxy_const_mul (c : ℝ) (hf : ContDiffAt ℝ 2 f z) :
    dxy (fun w ↦ c * f w) z = c * dxy f z := by
  have h1 : dy (fun w ↦ c * f w) =ᶠ[𝓝 z] fun w ↦ c * dy f w := by
    filter_upwards [hf.eventually (by simp)] with w hfw
    exact pderiv_const_mul c (hfw.differentiableAt (by norm_num))
  rw [dxy_def]
  change pderiv 1 (dy fun w ↦ c * f w) z = c * dxy f z
  rw [pderiv_congr_of_eventuallyEq h1,
    pderiv_const_mul c ((contDiffAt_pderiv hf (m := 1) (by norm_num)).differentiableAt one_ne_zero)]
  rfl

theorem lap_add (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) :
    lap (fun w ↦ f w + g w) z = lap f z + lap g z := by
  have hx : dx (fun w ↦ f w + g w) =ᶠ[𝓝 z] fun w ↦ dx f w + dx g w := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with w hfw hgw
    exact pderiv_add (hfw.differentiableAt (by norm_num)) (hgw.differentiableAt (by norm_num))
  have hy : dy (fun w ↦ f w + g w) =ᶠ[𝓝 z] fun w ↦ dy f w + dy g w := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with w hfw hgw
    exact pderiv_add (hfw.differentiableAt (by norm_num)) (hgw.differentiableAt (by norm_num))
  rw [lap_def]
  change pderiv 1 (dx fun w ↦ f w + g w) z + pderiv 2 (dy fun w ↦ f w + g w) z = lap f z + lap g z
  rw [pderiv_congr_of_eventuallyEq hx, pderiv_congr_of_eventuallyEq hy,
    pderiv_add ((contDiffAt_pderiv hf (m := 1) (by norm_num)).differentiableAt one_ne_zero)
      ((contDiffAt_pderiv hg (m := 1) (by norm_num)).differentiableAt one_ne_zero),
    pderiv_add ((contDiffAt_pderiv hf (m := 1) (by norm_num)).differentiableAt one_ne_zero)
      ((contDiffAt_pderiv hg (m := 1) (by norm_num)).differentiableAt one_ne_zero),
    lap_def, lap_def]
  ring

theorem lap_sub (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) :
    lap (fun w ↦ f w - g w) z = lap f z - lap g z := by
  have hx : dx (fun w ↦ f w - g w) =ᶠ[𝓝 z] fun w ↦ dx f w - dx g w := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with w hfw hgw
    exact pderiv_sub (hfw.differentiableAt (by norm_num)) (hgw.differentiableAt (by norm_num))
  have hy : dy (fun w ↦ f w - g w) =ᶠ[𝓝 z] fun w ↦ dy f w - dy g w := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with w hfw hgw
    exact pderiv_sub (hfw.differentiableAt (by norm_num)) (hgw.differentiableAt (by norm_num))
  rw [lap_def]
  change pderiv 1 (dx fun w ↦ f w - g w) z + pderiv 2 (dy fun w ↦ f w - g w) z = lap f z - lap g z
  rw [pderiv_congr_of_eventuallyEq hx, pderiv_congr_of_eventuallyEq hy,
    pderiv_sub ((contDiffAt_pderiv hf (m := 1) (by norm_num)).differentiableAt one_ne_zero)
      ((contDiffAt_pderiv hg (m := 1) (by norm_num)).differentiableAt one_ne_zero),
    pderiv_sub ((contDiffAt_pderiv hf (m := 1) (by norm_num)).differentiableAt one_ne_zero)
      ((contDiffAt_pderiv hg (m := 1) (by norm_num)).differentiableAt one_ne_zero),
    lap_def, lap_def]
  ring

theorem lap_const_mul (c : ℝ) (hf : ContDiffAt ℝ 2 f z) :
    lap (fun w ↦ c * f w) z = c * lap f z := by
  have hx : dx (fun w ↦ c * f w) =ᶠ[𝓝 z] fun w ↦ c * dx f w := by
    filter_upwards [hf.eventually (by simp)] with w hfw
    exact pderiv_const_mul c (hfw.differentiableAt (by norm_num))
  have hy : dy (fun w ↦ c * f w) =ᶠ[𝓝 z] fun w ↦ c * dy f w := by
    filter_upwards [hf.eventually (by simp)] with w hfw
    exact pderiv_const_mul c (hfw.differentiableAt (by norm_num))
  rw [lap_def]
  change pderiv 1 (dx fun w ↦ c * f w) z + pderiv 2 (dy fun w ↦ c * f w) z = c * lap f z
  rw [pderiv_congr_of_eventuallyEq hx, pderiv_congr_of_eventuallyEq hy,
    pderiv_const_mul c ((contDiffAt_pderiv hf (m := 1) (by norm_num)).differentiableAt one_ne_zero),
    pderiv_const_mul c ((contDiffAt_pderiv hf (m := 1) (by norm_num)).differentiableAt one_ne_zero),
    lap_def]
  ring

/-- Product rule for `dxy`:
`\mathcal{D}(f g) = \mathcal{D}(f) g + f_x g_y + f_y g_x + f \mathcal{D}(g)`. -/
theorem dxy_mul (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) :
    dxy (fun w ↦ f w * g w) z =
      dxy f z * g z + dx f z * dy g z + dy f z * dx g z + f z * dxy g z := by
  have hy : dy (fun w ↦ f w * g w) =ᶠ[𝓝 z] fun w ↦ dy f w * g w + f w * dy g w := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with w hfw hgw
    simpa [dy] using pderiv_mul (i := 2) (hfw.differentiableAt (by norm_num))
      (hgw.differentiableAt (by norm_num))
  have hf1 : DifferentiableAt ℝ f z := hf.differentiableAt (by norm_num)
  have hg1 : DifferentiableAt ℝ g z := hg.differentiableAt (by norm_num)
  have hfy1 : DifferentiableAt ℝ (dy f) z :=
    (contDiffAt_pderiv hf (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hgy1 : DifferentiableAt ℝ (dy g) z :=
    (contDiffAt_pderiv hg (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [dxy_def]
  change pderiv 1 (dy fun w ↦ f w * g w) z = _
  rw [pderiv_congr_of_eventuallyEq hy,
    pderiv_add (hfy1.fun_mul hg1) (hf1.fun_mul hgy1),
    pderiv_mul hfy1 hg1, pderiv_mul hf1 hgy1]
  simp only [dx, dy, dxy_def]
  ring

/-- Product rule for `lap`: `\Delta(f g) = \Delta(f) g + 2(f_x g_x + f_y g_y) + f \Delta(g)`. -/
theorem lap_mul (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) :
    lap (fun w ↦ f w * g w) z =
      lap f z * g z + 2 * (dx f z * dx g z + dy f z * dy g z) + f z * lap g z := by
  have hx : dx (fun w ↦ f w * g w) =ᶠ[𝓝 z] fun w ↦ dx f w * g w + f w * dx g w := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with w hfw hgw
    simpa [dx] using pderiv_mul (i := 1) (hfw.differentiableAt (by norm_num))
      (hgw.differentiableAt (by norm_num))
  have hy : dy (fun w ↦ f w * g w) =ᶠ[𝓝 z] fun w ↦ dy f w * g w + f w * dy g w := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with w hfw hgw
    simpa [dy] using pderiv_mul (i := 2) (hfw.differentiableAt (by norm_num))
      (hgw.differentiableAt (by norm_num))
  have hf1 : DifferentiableAt ℝ f z := hf.differentiableAt (by norm_num)
  have hg1 : DifferentiableAt ℝ g z := hg.differentiableAt (by norm_num)
  have hfx1 : DifferentiableAt ℝ (dx f) z :=
    (contDiffAt_pderiv hf (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hgx1 : DifferentiableAt ℝ (dx g) z :=
    (contDiffAt_pderiv hg (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hfy1 : DifferentiableAt ℝ (dy f) z :=
    (contDiffAt_pderiv hf (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hgy1 : DifferentiableAt ℝ (dy g) z :=
    (contDiffAt_pderiv hg (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [lap_def]
  change pderiv 1 (dx fun w ↦ f w * g w) z + pderiv 2 (dy fun w ↦ f w * g w) z = _
  rw [pderiv_congr_of_eventuallyEq hx, pderiv_congr_of_eventuallyEq hy,
    pderiv_add (hfx1.fun_mul hg1) (hf1.fun_mul hgx1),
    pderiv_add (hfy1.fun_mul hg1) (hf1.fun_mul hgy1),
    pderiv_mul hfx1 hg1, pderiv_mul hf1 hgx1,
    pderiv_mul hfy1 hg1, pderiv_mul hf1 hgy1]
  simp only [dx, dy, lap_def]
  ring

/-- Derivative of the Jacobian bracket along coordinate `i`. -/
theorem pderiv_jacobi {a b : Spacetime → ℝ} (ha : ContDiffAt ℝ 2 a z) (hb : ContDiffAt ℝ 2 b z)
    (i : Fin 3) :
    pderiv i (jacobi a b) z = jacobi (pderiv i a) b z + jacobi a (pderiv i b) z := by
  have hax : DifferentiableAt ℝ (dx a) z :=
    (contDiffAt_pderiv ha (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hay : DifferentiableAt ℝ (dy a) z :=
    (contDiffAt_pderiv ha (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hbx : DifferentiableAt ℝ (dx b) z :=
    (contDiffAt_pderiv hb (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hby : DifferentiableAt ℝ (dy b) z :=
    (contDiffAt_pderiv hb (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have ha_eq1 : pderiv i (dx a) z = dx (pderiv i a) z := pderiv_comm ha i 1
  have ha_eq2 : pderiv i (dy a) z = dy (pderiv i a) z := pderiv_comm ha i 2
  have hb_eq1 : pderiv i (dx b) z = dx (pderiv i b) z := pderiv_comm hb i 1
  have hb_eq2 : pderiv i (dy b) z = dy (pderiv i b) z := pderiv_comm hb i 2
  rw [show jacobi a b = fun w ↦ dx a w * dy b w - dy a w * dx b w from rfl,
    pderiv_sub (hax.fun_mul hby) (hay.fun_mul hbx), pderiv_mul hax hby, pderiv_mul hay hbx,
    ha_eq1, ha_eq2, hb_eq1, hb_eq2]
  simp only [jacobi_def]
  ring

/-- Jacobi identity for the planar Poisson bracket `jacobi`. -/
theorem jacobi_identity {a b c : Spacetime → ℝ} (ha : ContDiffAt ℝ 2 a z)
    (hb : ContDiffAt ℝ 2 b z) (hc : ContDiffAt ℝ 2 c z) :
    jacobi (jacobi a b) c z + jacobi (jacobi b c) a z + jacobi (jacobi c a) b z = 0 := by
  have hab : pderiv 1 (jacobi a b) z = jacobi (dx a) b z + jacobi a (dx b) z :=
    pderiv_jacobi ha hb 1
  have hab2 : pderiv 2 (jacobi a b) z = jacobi (dy a) b z + jacobi a (dy b) z :=
    pderiv_jacobi ha hb 2
  have hbc : pderiv 1 (jacobi b c) z = jacobi (dx b) c z + jacobi b (dx c) z :=
    pderiv_jacobi hb hc 1
  have hbc2 : pderiv 2 (jacobi b c) z = jacobi (dy b) c z + jacobi b (dy c) z :=
    pderiv_jacobi hb hc 2
  have hca : pderiv 1 (jacobi c a) z = jacobi (dx c) a z + jacobi c (dx a) z :=
    pderiv_jacobi hc ha 1
  have hca2 : pderiv 2 (jacobi c a) z = jacobi (dy c) a z + jacobi c (dy a) z :=
    pderiv_jacobi hc ha 2
  simp only [jacobi_def] at hab hab2 hbc hbc2 hca hca2 ⊢
  change (pderiv 1 (jacobi a b) z * dy c z - pderiv 2 (jacobi a b) z * dx c z) +
      (pderiv 1 (jacobi b c) z * dy a z - pderiv 2 (jacobi b c) z * dx a z) +
      (pderiv 1 (jacobi c a) z * dy b z - pderiv 2 (jacobi c a) z * dx b z) = 0
  rw [hab, hab2, hbc, hbc2, hca, hca2]
  have ha12 : dx (dy a) z = dy (dx a) z := pderiv_comm ha 1 2
  have hb12 : dx (dy b) z = dy (dx b) z := pderiv_comm hb 1 2
  have hc12 : dx (dy c) z = dy (dx c) z := pderiv_comm hc 1 2
  simp only [dx, dy] at ha12 hb12 hc12 ⊢
  rw [ha12, hb12, hc12]
  ring

private lemma pderiv_eulerScale_eq (hf : ContDiffAt ℝ 2 f z) (i : Fin 3) :
    pderiv i (eulerScale f) z =
      (if (1 : Fin 3) = i then 1 else 0) * dx f z + z 1 * pderiv i (dx f) z +
        ((if (2 : Fin 3) = i then 1 else 0) * dy f z + z 2 * pderiv i (dy f) z) -
        2 * pderiv i f z := by
  have hfx : DifferentiableAt ℝ (dx f) z :=
    (contDiffAt_pderiv hf (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hfy : DifferentiableAt ℝ (dy f) z :=
    (contDiffAt_pderiv hf (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hf1 : DifferentiableAt ℝ f z := hf.differentiableAt (by norm_num)
  have hx : DifferentiableAt ℝ (fun v : Spacetime ↦ v 1) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).differentiableAt
  have hy : DifferentiableAt ℝ (fun v : Spacetime ↦ v 2) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).differentiableAt
  rw [show eulerScale f = fun v ↦ v 1 * dx f v + v 2 * dy f v - 2 * f v from rfl,
    pderiv_sub ((hx.fun_mul hfx).fun_add (hy.fun_mul hfy))
      ((differentiableAt_const 2).fun_mul hf1),
    pderiv_add (hx.fun_mul hfx) (hy.fun_mul hfy),
    pderiv_mul hx hfx, pderiv_mul hy hfy, pderiv_const_mul 2 hf1,
    pderiv_coord, pderiv_coord]

private lemma dx_eulerScale_eq (hf : ContDiffAt ℝ 2 f z) :
    dx (eulerScale f) z = z 1 * dx (dx f) z + z 2 * dxy f z - dx f z := by
  rw [dx, pderiv_eulerScale_eq hf 1]
  norm_num
  simp only [dx, dxy_def]
  ring

private lemma dy_eulerScale_eq (hf : ContDiffAt ℝ 2 f z) :
    dy (eulerScale f) z = z 1 * dxy f z + z 2 * dy (dy f) z - dy f z := by
  rw [dy, pderiv_eulerScale_eq hf 2, pderiv_comm hf 2 1]
  norm_num
  simp only [dx, dy, dxy_def]
  ring

/-- Commutator of `dxy` with the scaling operator `eulerScale`:
`\mathcal{D}(E(f)) = E(\mathcal{D}(f)) + 2 \mathcal{D}(f)`. -/
theorem dxy_eulerScale (hf : ContDiffAt ℝ 3 f z) :
    dxy (eulerScale f) z = eulerScale (dxy f) z + 2 * dxy f z := by
  have hy : dy (eulerScale f) =ᶠ[𝓝 z]
      fun w ↦ w 1 * dxy f w + w 2 * dy (dy f) w - dy f w := by
    filter_upwards [hf.eventually (by simp)] with w hw
    exact dy_eulerScale_eq (hw.of_le (by norm_num))
  have hdxy : DifferentiableAt ℝ (dxy f) z :=
    (contDiffAt_dxy hf (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdyy : DifferentiableAt ℝ (dy (dy f)) z :=
    (contDiffAt_pderiv (contDiffAt_pderiv hf (m := 2) (by norm_num)) (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
  have hdy1 : DifferentiableAt ℝ (dy f) z :=
    (contDiffAt_pderiv hf (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have hx : DifferentiableAt ℝ (fun v : Spacetime ↦ v 1) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).differentiableAt
  have hy0 : DifferentiableAt ℝ (fun v : Spacetime ↦ v 2) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).differentiableAt
  rw [dxy_def]
  change pderiv 1 (dy (eulerScale f)) z = _
  rw [pderiv_congr_of_eventuallyEq hy,
    pderiv_sub ((hx.fun_mul hdxy).fun_add (hy0.fun_mul hdyy)) hdy1,
    pderiv_add (hx.fun_mul hdxy) (hy0.fun_mul hdyy),
    pderiv_mul hx hdxy, pderiv_mul hy0 hdyy, pderiv_coord, pderiv_coord]
  have hcomm : dx (dy (dy f)) z = dy (dxy f) z :=
    pderiv_comm (contDiffAt_pderiv hf (by norm_num)) 1 2
  simp only [dx, dy, dxy_def, eulerScale_def] at hcomm ⊢
  rw [hcomm]
  norm_num
  ring

/-- Commutator of `dt` with the scaling operator `eulerScale`:
`D_t(E(f)) = E(f_t)`. -/
theorem dt_eulerScale (hf : ContDiffAt ℝ 2 f z) :
    dt (eulerScale f) z = eulerScale (dt f) z := by
  rw [dt, pderiv_eulerScale_eq hf 0, pderiv_comm hf 0 1, pderiv_comm hf 0 2]
  norm_num
  simp only [dt, dx, dy, eulerScale_def]

/-- Commutator of `lap` with the scaling operator `eulerScale`:
`\Delta(E(f)) = E(\Delta(f)) + 2 \Delta(f)`. -/
theorem lap_eulerScale (hf : ContDiffAt ℝ 3 f z) :
    lap (eulerScale f) z = eulerScale (lap f) z + 2 * lap f z := by
  have hx : dx (eulerScale f) =ᶠ[𝓝 z]
      fun w ↦ w 1 * dx (dx f) w + w 2 * dxy f w - dx f w := by
    filter_upwards [hf.eventually (by simp)] with w hw
    exact dx_eulerScale_eq (hw.of_le (by norm_num))
  have hy : dy (eulerScale f) =ᶠ[𝓝 z]
      fun w ↦ w 1 * dxy f w + w 2 * dy (dy f) w - dy f w := by
    filter_upwards [hf.eventually (by simp)] with w hw
    exact dy_eulerScale_eq (hw.of_le (by norm_num))
  have hdxx : DifferentiableAt ℝ (dx (dx f)) z :=
    (contDiffAt_pderiv (contDiffAt_pderiv hf (m := 2) (by norm_num)) (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
  have hdxy : DifferentiableAt ℝ (dxy f) z :=
    (contDiffAt_dxy hf (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdyy : DifferentiableAt ℝ (dy (dy f)) z :=
    (contDiffAt_pderiv (contDiffAt_pderiv hf (m := 2) (by norm_num)) (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
  have hdx1 : DifferentiableAt ℝ (dx f) z :=
    (contDiffAt_pderiv hf (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have hdy1 : DifferentiableAt ℝ (dy f) z :=
    (contDiffAt_pderiv hf (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have hx0 : DifferentiableAt ℝ (fun v : Spacetime ↦ v 1) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).differentiableAt
  have hy0 : DifferentiableAt ℝ (fun v : Spacetime ↦ v 2) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).differentiableAt
  rw [lap_def]
  change pderiv 1 (dx (eulerScale f)) z + pderiv 2 (dy (eulerScale f)) z = _
  rw [pderiv_congr_of_eventuallyEq hx, pderiv_congr_of_eventuallyEq hy,
    pderiv_sub ((hx0.fun_mul hdxx).fun_add (hy0.fun_mul hdxy)) hdx1,
    pderiv_add (hx0.fun_mul hdxx) (hy0.fun_mul hdxy),
    pderiv_mul hx0 hdxx, pderiv_mul hy0 hdxy,
    pderiv_sub ((hx0.fun_mul hdxy).fun_add (hy0.fun_mul hdyy)) hdy1,
    pderiv_add (hx0.fun_mul hdxy) (hy0.fun_mul hdyy),
    pderiv_mul hx0 hdxy, pderiv_mul hy0 hdyy,
    pderiv_coord, pderiv_coord, pderiv_coord, pderiv_coord]
  have h_lapx : dx (lap f) z = lap (dx f) z := dx_lap_eq_lap_dx hf
  have h_lapy : dy (lap f) z = lap (dy f) z := dy_lap_eq_lap_dy hf
  have h_comm : dy (dy (dx f)) z = dy (dxy f) z := by
    have hdx_eq : dy (dx f) =ᶠ[𝓝 z] dxy f := by
      filter_upwards [hf.eventually (by simp)] with w hw
      exact (dxy_eq_dy_dx (hw.of_le (by norm_num))).symm
    exact pderiv_congr_of_eventuallyEq hdx_eq
  simp only [eulerScale_def, lap_def] at h_lapx h_lapy ⊢
  rw [h_lapx, h_lapy, h_comm]
  simp only [dx, dy, dxy_def]
  norm_num
  ring

end PartialDerivAPI

/-! ### 3. Coordinate 2-Forms and Exterior Derivative -/

/-- A horizontal differential 2-form on `Spacetime`:
`A dx ∧ dy + K₁ dy ∧ dt + K₂ dt ∧ dx`. -/
def twoForm (A K₁ K₂ : Spacetime → ℝ) (z : Spacetime) : Spacetime [⋀^Fin 2]→L[ℝ] ℝ :=
  A z • dxdy + K₁ z • dydt + K₂ z • dtdx

theorem twoForm_def (A K₁ K₂ : Spacetime → ℝ) (z : Spacetime) :
    twoForm A K₁ K₂ z = A z • dxdy + K₁ z • dydt + K₂ z • dtdx := rfl

@[simp]
theorem twoForm_apply_e12 (A K₁ K₂ : Spacetime → ℝ) (z : Spacetime) :
    twoForm A K₁ K₂ z ![basisVec 1, basisVec 2] = A z := by
  simp [twoForm_def, basisVec]

@[simp]
theorem twoForm_apply_e02 (A K₁ K₂ : Spacetime → ℝ) (z : Spacetime) :
    twoForm A K₁ K₂ z ![basisVec 0, basisVec 2] = -K₁ z := by
  simp [twoForm_def, basisVec]

@[simp]
theorem twoForm_apply_e01 (A K₁ K₂ : Spacetime → ℝ) (z : Spacetime) :
    twoForm A K₁ K₂ z ![basisVec 0, basisVec 1] = K₂ z := by
  simp [twoForm_def, basisVec]

/-- Two `twoForm`s agree at `z` iff all three component coefficients agree. -/
theorem twoForm_eq_iff {A₁ K₁₁ K₂₁ A₂ K₁₂ K₂₂ : Spacetime → ℝ} {z : Spacetime} :
    twoForm A₁ K₁₁ K₂₁ z = twoForm A₂ K₁₂ K₂₂ z ↔
      A₁ z = A₂ z ∧ K₁₁ z = K₁₂ z ∧ K₂₁ z = K₂₂ z := by
  constructor
  · intro h
    have h12 := congrFun (congrArg DFunLike.coe h) ![basisVec 1, basisVec 2]
    have h02 := congrFun (congrArg DFunLike.coe h) ![basisVec 0, basisVec 2]
    have h01 := congrFun (congrArg DFunLike.coe h) ![basisVec 0, basisVec 1]
    simp only [twoForm_apply_e12, twoForm_apply_e02, twoForm_apply_e01, neg_inj] at h12 h02 h01
    exact ⟨h12, h02, h01⟩
  · rintro ⟨hA, hK1, hK2⟩
    simp [twoForm_def, hA, hK1, hK2]

/-- A `twoForm` with differentiable coefficients is differentiable as a differential form. -/
theorem differentiableAt_twoForm {A K₁ K₂ : Spacetime → ℝ} {z : Spacetime}
    (hA : DifferentiableAt ℝ A z) (hK₁ : DifferentiableAt ℝ K₁ z)
    (hK₂ : DifferentiableAt ℝ K₂ z) :
    DifferentiableAt ℝ (twoForm A K₁ K₂) z :=
  ((hA.smul_const dxdy).add (hK₁.smul_const dydt)).add (hK₂.smul_const dtdx)

/-- Exterior derivative of `twoForm A K₁ K₂` at a differentiable point `z`:
`d_h (A dx ∧ dy + K₁ dy ∧ dt + K₂ dt ∧ dx) = (D_t A + D_x K₁ + D_y K₂) dt ∧ dx ∧ dy`. -/
theorem extDeriv_twoForm {A K₁ K₂ : Spacetime → ℝ} {z : Spacetime}
    (hA : DifferentiableAt ℝ A z) (hK₁ : DifferentiableAt ℝ K₁ z)
    (hK₂ : DifferentiableAt ℝ K₂ z) :
    extDeriv (twoForm A K₁ K₂) z = (dt A z + dx K₁ z + dy K₂ z) • dtdxdy := by
  have hω : DifferentiableAt ℝ (twoForm A K₁ K₂) z := differentiableAt_twoForm hA hK₁ hK₂
  rw [alternating_fin3_eq_smul_dtdxdy (extDeriv (twoForm A K₁ K₂) z)]
  congr 1
  rw [extDeriv_apply hω ![basisVec 0, basisVec 1, basisVec 2], Fin.sum_univ_three]
  have hrm0 : (0 : Fin 3).removeNth ![basisVec 0, basisVec 1, basisVec 2] =
      ![basisVec 1, basisVec 2] := by
    ext i; fin_cases i <;> rfl
  have hrm1 : (1 : Fin 3).removeNth ![basisVec 0, basisVec 1, basisVec 2] =
      ![basisVec 0, basisVec 2] := by
    ext i; fin_cases i <;> rfl
  have hrm2 : (2 : Fin 3).removeNth ![basisVec 0, basisVec 1, basisVec 2] =
      ![basisVec 0, basisVec 1] := by
    ext i; fin_cases i <;> rfl
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, Fin.val_two,
    show (-1 : ℤ) ^ 2 = 1 by norm_num, hrm0, hrm1, hrm2,
    twoForm_apply_e12, twoForm_apply_e02, twoForm_apply_e01,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp only [fderiv_fun_neg, _root_.neg_apply, dt, dx, dy, pderiv_def]
  ring

/-- A `twoForm` with differentiable coefficients is closed at `z` iff
`D_t A + D_x K₁ + D_y K₂ = 0` at `z`. -/
theorem extDeriv_twoForm_eq_zero_iff {A K₁ K₂ : Spacetime → ℝ} {z : Spacetime}
    (hA : DifferentiableAt ℝ A z) (hK₁ : DifferentiableAt ℝ K₁ z)
    (hK₂ : DifferentiableAt ℝ K₂ z) :
    extDeriv (twoForm A K₁ K₂) z = 0 ↔ dt A z + dx K₁ z + dy K₂ z = 0 := by
  rw [extDeriv_twoForm hA hK₁ hK₂]
  constructor
  · intro h
    have h1 := congrFun (congrArg DFunLike.coe h) ![basisVec 0, basisVec 1, basisVec 2]
    simpa using h1
  · intro h
    simp [h]

/-! ### 4. Euler Equation in Vorticity Form, Linearization, Adjoint, and Coverings -/

/-- The complex-rotated Euler equation operator `F[u] = \mathcal{D}(u_t) - J(u, \mathcal{D}(u))`.
-/
def mainEqOp (u : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  dxy (dt u) z - jacobi u (dxy u) z

theorem mainEqOp_def (u : Spacetime → ℝ) (z : Spacetime) :
    mainEqOp u z = dxy (dt u) z - jacobi u (dxy u) z := rfl

/-- The universal linearization operator
`\ell_F(q) = \mathcal{D}(q_t) - J(q, \mathcal{D}u) - J(u, \mathcal{D}q)`. -/
def linMainOp (u q : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  dxy (dt q) z - jacobi q (dxy u) z - jacobi u (dxy q) z

theorem linMainOp_def (u q : Spacetime → ℝ) (z : Spacetime) :
    linMainOp u q z = dxy (dt q) z - jacobi q (dxy u) z - jacobi u (dxy q) z := rfl

/-- The formal adjoint linearization operator
`\ell^*_F(p) = -\mathcal{D}(p_t - J(u, p)) - J(\mathcal{D}u, p)`. -/
def adjMainOp (u p : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  -dxy (fun w ↦ dt p w - jacobi u p w) z - jacobi (dxy u) p z

theorem adjMainOp_def (u p : Spacetime → ℝ) (z : Spacetime) :
    adjMainOp u p z = -dxy (fun w ↦ dt p w - jacobi u p w) z - jacobi (dxy u) p z := rfl

/-- First equation residual of the differential covering `(s_t) = J(u, s) + \varepsilon E(u)`:
`G_1 = s_t - J(u, s) - \varepsilon E(u)`. -/
def coveringOp₁ (eps : ℝ) (u s : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  dt s z - jacobi u s z - eps * eulerScale u z

theorem coveringOp₁_def (eps : ℝ) (u s : Spacetime → ℝ) (z : Spacetime) :
    coveringOp₁ eps u s z = dt s z - jacobi u s z - eps * eulerScale u z := rfl

/-- Second equation residual of the differential covering:
`G_2 = J(\mathcal{D}u, s) - (\lambda + \mu \mathcal{D}u - \varepsilon E(\mathcal{D}u))`. -/
def coveringOp₂ (lam mu eps : ℝ) (u s : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  jacobi (dxy u) s z - (lam + mu * dxy u z - eps * eulerScale (dxy u) z)

theorem coveringOp₂_def (lam mu eps : ℝ) (u s : Spacetime → ℝ) (z : Spacetime) :
    coveringOp₂ lam mu eps u s z =
      jacobi (dxy u) s z - (lam + mu * dxy u z - eps * eulerScale (dxy u) z) := rfl

/-- Real-variable 2D Euler equation operator in vorticity form: `\Delta u_t - J(u, \Delta u)`. -/
def eulerEqOp (u : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  lap (dt u) z - jacobi u (lap u) z

theorem eulerEqOp_def (u : Spacetime → ℝ) (z : Spacetime) :
    eulerEqOp u z = lap (dt u) z - jacobi u (lap u) z := rfl

/-- Linearization of the real-variable Euler equation:
`\tilde{\ell}(q) = \Delta q_t - J(q, \Delta u) - J(u, \Delta q)`. -/
def linEulerOp (u q : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  lap (dt q) z - jacobi q (lap u) z - jacobi u (lap q) z

theorem linEulerOp_def (u q : Spacetime → ℝ) (z : Spacetime) :
    linEulerOp u q z = lap (dt q) z - jacobi q (lap u) z - jacobi u (lap q) z := rfl

/-- Formal adjoint of the real-variable Euler linearization:
`\tilde{\ell}^*(p) = -\Delta(p_t - J(u, p)) - J(\Delta u, p)`. -/
def adjEulerOp (u p : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  -lap (fun w ↦ dt p w - jacobi u p w) z - jacobi (lap u) p z

theorem adjEulerOp_def (u p : Spacetime → ℝ) (z : Spacetime) :
    adjEulerOp u p z = -lap (fun w ↦ dt p w - jacobi u p w) z - jacobi (lap u) p z := rfl

/-- First equation residual of the real-variable Euler differential covering. -/
def realCoveringOp₁ (eps : ℝ) (u s : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  dt s z - jacobi u s z - eps * eulerScale u z

theorem realCoveringOp₁_def (eps : ℝ) (u s : Spacetime → ℝ) (z : Spacetime) :
    realCoveringOp₁ eps u s z = dt s z - jacobi u s z - eps * eulerScale u z := rfl

/-- Second equation residual of the real-variable Euler differential covering. -/
def realCoveringOp₂ (lam mu eps : ℝ) (u s : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  jacobi (lap u) s z - (lam + mu * lap u z - eps * eulerScale (lap u) z)

theorem realCoveringOp₂_def (lam mu eps : ℝ) (u s : Spacetime → ℝ) (z : Spacetime) :
    realCoveringOp₂ lam mu eps u s z =
      jacobi (lap u) s z - (lam + mu * lap u z - eps * eulerScale (lap u) z) := rfl

section RegularityAndSolutions

variable {U V : Set Spacetime} {u q p s : Spacetime → ℝ} {lam mu eps : ℝ}

theorem contDiffOn_mainEqOp (hU : IsOpen U) (hu : ContDiffOn ℝ 4 u U) :
    ContDiffOn ℝ 1 (mainEqOp u) U :=
  (contDiffOn_dxy (contDiffOn_pderiv hu hU (m := 3) (by norm_num)) hU (by norm_num)).sub
    (contDiffOn_jacobi (hu.of_le (by norm_num)) hU (contDiffOn_dxy hu hU (m := 2)
      (by norm_num)) (by norm_num))

theorem contDiffOn_linMainOp (hU : IsOpen U) (hu : ContDiffOn ℝ 4 u U)
    (hq : ContDiffOn ℝ 4 q U) : ContDiffOn ℝ 1 (linMainOp u q) U :=
  ((contDiffOn_dxy (contDiffOn_pderiv hq hU (m := 3) (by norm_num)) hU (by norm_num)).sub
    (contDiffOn_jacobi (hq.of_le (by norm_num)) hU (contDiffOn_dxy hu hU (m := 2)
      (by norm_num)) (by norm_num))).sub
    (contDiffOn_jacobi (hu.of_le (by norm_num)) hU (contDiffOn_dxy hq hU (m := 2)
      (by norm_num)) (by norm_num))

theorem contDiffOn_adjMainOp (hU : IsOpen U) (hu : ContDiffOn ℝ 4 u U)
    (hp : ContDiffOn ℝ 4 p U) : ContDiffOn ℝ 1 (adjMainOp u p) U := by
  have h1 : ContDiffOn ℝ 3 (fun w ↦ dt p w - jacobi u p w) U :=
    (contDiffOn_pderiv hp hU (by norm_num)).sub (contDiffOn_jacobi hu hU hp (by norm_num))
  exact ((contDiffOn_dxy h1 hU (by norm_num)).neg).sub
    (contDiffOn_jacobi (contDiffOn_dxy hu hU (m := 2) (by norm_num)) hU (hp.of_le
      (by norm_num)) (by norm_num))

theorem contDiffOn_coveringOp₁ (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hs : ContDiffOn ℝ 2 s U) : ContDiffOn ℝ 1 (coveringOp₁ eps u s) U :=
  ((contDiffOn_pderiv hs hU (by norm_num)).sub (contDiffOn_jacobi hu hU hs (by norm_num))).sub
    (contDiffOn_const.mul (contDiffOn_eulerScale hu hU (by norm_num)))

theorem contDiffOn_coveringOp₂ (hU : IsOpen U) (hu : ContDiffOn ℝ 4 u U)
    (hs : ContDiffOn ℝ 2 s U) : ContDiffOn ℝ 1 (coveringOp₂ lam mu eps u s) U := by
  have hdu : ContDiffOn ℝ 2 (dxy u) U := contDiffOn_dxy hu hU (by norm_num)
  exact (contDiffOn_jacobi hdu hU hs (by norm_num)).sub
    ((contDiffOn_const.add (contDiffOn_const.mul (hdu.of_le (by norm_num)))).sub
      (contDiffOn_const.mul (contDiffOn_eulerScale hdu hU (by norm_num))))

/-- `u` is a classical `C^4` solution to the complex-rotated Euler equation on an open set `U`. -/
def IsMainEqSolutionOn (U : Set Spacetime) (u : Spacetime → ℝ) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ 4 u U ∧ ∀ z ∈ U, mainEqOp u z = 0

theorem isMainEqSolutionOn_def (U : Set Spacetime) (u : Spacetime → ℝ) :
    IsMainEqSolutionOn U u =
      (IsOpen U ∧ ContDiffOn ℝ 4 u U ∧ ∀ z ∈ U, mainEqOp u z = 0) := rfl

@[simp, grind =]
theorem isMainEqSolutionOn_iff :
    IsMainEqSolutionOn U u ↔ IsOpen U ∧ ContDiffOn ℝ 4 u U ∧ ∀ z ∈ U, mainEqOp u z = 0 :=
  Iff.rfl

theorem IsMainEqSolutionOn.mono (h : IsMainEqSolutionOn U u) (hV : IsOpen V) (hVU : V ⊆ U) :
    IsMainEqSolutionOn V u :=
  ⟨hV, h.2.1.mono hVU, fun z hz ↦ h.2.2 z (hVU hz)⟩

/-- `q` solves the tangent covering equation `\ell_F(q) = 0` over `u` on `U`. -/
def IsTangentCoveringSolutionOn (U : Set Spacetime) (u q : Spacetime → ℝ) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ 4 u U ∧ ContDiffOn ℝ 4 q U ∧ ∀ z ∈ U, linMainOp u q z = 0

theorem isTangentCoveringSolutionOn_def (U : Set Spacetime) (u q : Spacetime → ℝ) :
    IsTangentCoveringSolutionOn U u q =
      (IsOpen U ∧ ContDiffOn ℝ 4 u U ∧ ContDiffOn ℝ 4 q U ∧ ∀ z ∈ U, linMainOp u q z = 0) :=
  rfl

@[simp, grind =]
theorem isTangentCoveringSolutionOn_iff :
    IsTangentCoveringSolutionOn U u q ↔
      IsOpen U ∧ ContDiffOn ℝ 4 u U ∧ ContDiffOn ℝ 4 q U ∧ ∀ z ∈ U, linMainOp u q z = 0 :=
  Iff.rfl

/-- `p` solves the cotangent covering equation `\ell^*_F(p) = 0` over `u` on `U`. -/
def IsCotangentCoveringSolutionOn (U : Set Spacetime) (u p : Spacetime → ℝ) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ 4 u U ∧ ContDiffOn ℝ 4 p U ∧ ∀ z ∈ U, adjMainOp u p z = 0

theorem isCotangentCoveringSolutionOn_def (U : Set Spacetime) (u p : Spacetime → ℝ) :
    IsCotangentCoveringSolutionOn U u p =
      (IsOpen U ∧ ContDiffOn ℝ 4 u U ∧ ContDiffOn ℝ 4 p U ∧ ∀ z ∈ U, adjMainOp u p z = 0) :=
  rfl

@[simp, grind =]
theorem isCotangentCoveringSolutionOn_iff :
    IsCotangentCoveringSolutionOn U u p ↔
      IsOpen U ∧ ContDiffOn ℝ 4 u U ∧ ContDiffOn ℝ 4 p U ∧ ∀ z ∈ U, adjMainOp u p z = 0 :=
  Iff.rfl

/-- `(u, s)` solves the differential covering system over `mainEqOp u = 0` on `U`. -/
def IsCoveringSolutionOn (U : Set Spacetime) (lam mu eps : ℝ) (u s : Spacetime → ℝ) : Prop :=
  IsMainEqSolutionOn U u ∧ ContDiffOn ℝ 4 s U ∧
    ∀ z ∈ U, coveringOp₁ eps u s z = 0 ∧ coveringOp₂ lam mu eps u s z = 0

theorem isCoveringSolutionOn_def (U : Set Spacetime) (lam mu eps : ℝ) (u s : Spacetime → ℝ) :
    IsCoveringSolutionOn U lam mu eps u s =
      (IsMainEqSolutionOn U u ∧ ContDiffOn ℝ 4 s U ∧
        ∀ z ∈ U, coveringOp₁ eps u s z = 0 ∧ coveringOp₂ lam mu eps u s z = 0) :=
  rfl

@[simp, grind =]
theorem isCoveringSolutionOn_iff :
    IsCoveringSolutionOn U lam mu eps u s ↔
      IsMainEqSolutionOn U u ∧ ContDiffOn ℝ 4 s U ∧
        ∀ z ∈ U, coveringOp₁ eps u s z = 0 ∧ coveringOp₂ lam mu eps u s z = 0 :=
  Iff.rfl

/-- `(u, q, p)` solves the Whitney sum of the tangent and cotangent coverings on `U`. -/
def IsWhitneySumSolutionOn (U : Set Spacetime) (u q p : Spacetime → ℝ) : Prop :=
  IsMainEqSolutionOn U u ∧
    IsTangentCoveringSolutionOn U u q ∧
    IsCotangentCoveringSolutionOn U u p

theorem isWhitneySumSolutionOn_def (U : Set Spacetime) (u q p : Spacetime → ℝ) :
    IsWhitneySumSolutionOn U u q p =
      (IsMainEqSolutionOn U u ∧
        IsTangentCoveringSolutionOn U u q ∧
        IsCotangentCoveringSolutionOn U u p) :=
  rfl

@[simp, grind =]
theorem isWhitneySumSolutionOn_iff :
    IsWhitneySumSolutionOn U u q p ↔
      IsMainEqSolutionOn U u ∧
        IsTangentCoveringSolutionOn U u q ∧
        IsCotangentCoveringSolutionOn U u p :=
  Iff.rfl

/-- `u` solves the real-variable 2D Euler equation in vorticity form on `U`. -/
def IsEulerEqSolutionOn (U : Set Spacetime) (u : Spacetime → ℝ) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ 4 u U ∧ ∀ z ∈ U, eulerEqOp u z = 0

theorem isEulerEqSolutionOn_def (U : Set Spacetime) (u : Spacetime → ℝ) :
    IsEulerEqSolutionOn U u =
      (IsOpen U ∧ ContDiffOn ℝ 4 u U ∧ ∀ z ∈ U, eulerEqOp u z = 0) := rfl

@[simp, grind =]
theorem isEulerEqSolutionOn_iff :
    IsEulerEqSolutionOn U u ↔ IsOpen U ∧ ContDiffOn ℝ 4 u U ∧ ∀ z ∈ U, eulerEqOp u z = 0 :=
  Iff.rfl

/-- `(u, q, p)` solves the Whitney sum of the tangent and cotangent coverings of the real Euler
equation on `U`. -/
def IsEulerWhitneySumSolutionOn (U : Set Spacetime) (u q p : Spacetime → ℝ) : Prop :=
  IsEulerEqSolutionOn U u ∧
    ContDiffOn ℝ 4 q U ∧ (∀ z ∈ U, linEulerOp u q z = 0) ∧
    ContDiffOn ℝ 4 p U ∧ (∀ z ∈ U, adjEulerOp u p z = 0)

theorem isEulerWhitneySumSolutionOn_def (U : Set Spacetime) (u q p : Spacetime → ℝ) :
    IsEulerWhitneySumSolutionOn U u q p =
      (IsEulerEqSolutionOn U u ∧
        ContDiffOn ℝ 4 q U ∧ (∀ z ∈ U, linEulerOp u q z = 0) ∧
        ContDiffOn ℝ 4 p U ∧ (∀ z ∈ U, adjEulerOp u p z = 0)) := rfl

@[simp, grind =]
theorem isEulerWhitneySumSolutionOn_iff :
    IsEulerWhitneySumSolutionOn U u q p ↔
      IsEulerEqSolutionOn U u ∧
        ContDiffOn ℝ 4 q U ∧ (∀ z ∈ U, linEulerOp u q z = 0) ∧
        ContDiffOn ℝ 4 p U ∧ (∀ z ∈ U, adjEulerOp u p z = 0) :=
  Iff.rfl

/-- `(u, s)` solves the real-variable Laplacian covering system over `eulerEqOp u = 0` on `U`. -/
def IsRealCoveringSolutionOn (U : Set Spacetime) (lam mu eps : ℝ) (u s : Spacetime → ℝ) : Prop :=
  IsEulerEqSolutionOn U u ∧ ContDiffOn ℝ 4 s U ∧
    ∀ z ∈ U, realCoveringOp₁ eps u s z = 0 ∧ realCoveringOp₂ lam mu eps u s z = 0

theorem isRealCoveringSolutionOn_def (U : Set Spacetime) (lam mu eps : ℝ) (u s : Spacetime → ℝ) :
    IsRealCoveringSolutionOn U lam mu eps u s =
      (IsEulerEqSolutionOn U u ∧ ContDiffOn ℝ 4 s U ∧
        ∀ z ∈ U, realCoveringOp₁ eps u s z = 0 ∧ realCoveringOp₂ lam mu eps u s z = 0) :=
  rfl

@[simp, grind =]
theorem isRealCoveringSolutionOn_iff :
    IsRealCoveringSolutionOn U lam mu eps u s ↔
      IsEulerEqSolutionOn U u ∧ ContDiffOn ℝ 4 s U ∧
        ∀ z ∈ U, realCoveringOp₁ eps u s z = 0 ∧ realCoveringOp₂ lam mu eps u s z = 0 :=
  Iff.rfl

end RegularityAndSolutions

end EulerVorticity

end Papers.arxiv_2507_22578

end
