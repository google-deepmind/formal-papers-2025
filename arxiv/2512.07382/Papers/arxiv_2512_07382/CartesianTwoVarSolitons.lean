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

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.SpecialFunctions.BesselSecondKind
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Papers.arxiv_2512_07382.Defs
public import Papers.arxiv_2512_07382.PolarTransform

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Order.IntermediateValue

/-!
# Time-Periodic Two-Variable Amplitude Solitons (Section 3.4)

Formalization of Section 3.4 of Andrei D. Polyanin, "Two-dimensional nonlinear Schrödinger
equations with potential and dispersion given by arbitrary functions: Reductions and exact
solutions" (`arXiv:2512.07382v2`), proved under the standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Equations `(eq05*)–(eq05**)`**: Reduction of time-periodic Cartesian solutions
  `r = r₀(x, y)`, `φ = C₁ t + C₂` to `Δ h - C₁ r₀ + r₀ g(r₀) = 0`, `h = r₀ f(r₀)`.
- **Example 6 (`(eq94**)–(eq95**)`)**: Helmholtz reduction (`g = a f + b`, `C₁ = b`), explicit
  trigonometric and hyperbolic separated families (`a = μ₁² + μ₂²`, `μ₁² - μ₂²`, `-μ₁² - μ₂²`),
  radially symmetric Bessel and modified-Bessel solutions (`J₀, Y₀, I₀, K₀`), and 2D polar
  angular-harmonic solutions (`J_n, Y_n, I_n, K_n`) lifted to the punctured Cartesian plane.
- **Examples 7 & 8 (`(nn01)–(nn02)`, `(e100)`)**: Spatial traveling-wave solitons `r = r₀(Ax + By)`
  with `cosh⁻¹` and `cosh⁻²` profiles, implicit solvability under `(eq600)`, and qualitative
  decay and extremum behavior.
- **Remark 5 (`(new05)`)**: General time-periodic ansatz `r = r₀(x, y)`, `φ = A t + ξ(x, y)`.
-/

public section

namespace Papers.arxiv_2512_07382

open Filter Topology
open scoped ContDiff

section Helpers

private lemma hasDerivAt_affine (a b x : ℝ) : HasDerivAt (fun t ↦ a * t + b) a x := by
  simpa using ((hasDerivAt_id x).const_mul a).add_const b

private lemma deriv_affine (a b x : ℝ) : deriv (fun t ↦ a * t + b) x = a :=
  (hasDerivAt_affine a b x).deriv

private lemma hasDerivAt_mul_const (a x : ℝ) : HasDerivAt (fun t ↦ a * t) a x := by
  simpa using (hasDerivAt_id x).const_mul a

private lemma contDiff_affine (a b : ℝ) : ContDiff ℝ 2 (fun t ↦ a * t + b) :=
  (contDiff_const.mul contDiff_id).add contDiff_const

private lemma contDiffOn_open_hasDerivAt_second {I : Set ℝ} {u : ℝ → ℝ} {s₀ : ℝ}
    (hI : IsOpen I) (hu : ContDiffOn ℝ 2 u I) (hs₀ : s₀ ∈ I) :
    (∀ s ∈ I, HasDerivAt u (deriv u s) s) ∧
      HasDerivAt (deriv u) (deriv (deriv u) s₀) s₀ :=
  ⟨fun _ hs ↦ ((hu.differentiableOn (by norm_num)).differentiableAt (hI.mem_nhds hs)).hasDerivAt,
    (((hu.deriv_of_isOpen hI (m := 1) (by norm_num)).differentiableOn
      (by norm_num)).differentiableAt (hI.mem_nhds hs₀)).hasDerivAt⟩

private lemma second_deriv_of_hasDerivAt {U : Set ℝ} {s₀ : ℝ} {F : ℝ → ℂ} {H φ₀ : ℝ → ℝ}
    (hU : IsOpen U) (hs₀ : s₀ ∈ U)
    (hF : ∀ s ∈ U, F s = (H s : ℂ) * Complex.exp ((φ₀ s : ℂ) * Complex.I))
    (hH1 : ∀ s ∈ U, HasDerivAt H (deriv H s) s)
    (hH2 : HasDerivAt (deriv H) (deriv (deriv H) s₀) s₀)
    (hφ1 : ∀ s ∈ U, HasDerivAt φ₀ (deriv φ₀ s) s)
    (hφ2 : HasDerivAt (deriv φ₀) (deriv (deriv φ₀) s₀) s₀) :
    deriv (deriv F) s₀ =
      (Complex.ofReal (deriv (deriv H) s₀ - H s₀ * deriv φ₀ s₀ ^ 2) +
        Complex.I * Complex.ofReal
          (2 * deriv H s₀ * deriv φ₀ s₀ + H s₀ * deriv (deriv φ₀) s₀)) *
        Complex.exp ((φ₀ s₀ : ℂ) * Complex.I) := by
  let G' : ℝ → ℂ := fun s ↦ (Complex.ofReal (deriv H s) +
    Complex.I * (H s : ℂ) * Complex.ofReal (deriv φ₀ s)) * Complex.exp ((φ₀ s : ℂ) * Complex.I)
  have hF'_ev : deriv F =ᶠ[nhds s₀] G' := Filter.eventually_of_mem (hU.mem_nhds hs₀) fun s hs ↦ by
    have hG1 : HasDerivAt (fun t ↦ (H t : ℂ) * Complex.exp ((φ₀ t : ℂ) * Complex.I))
        (G' s) s := by
      convert (hH1 s hs).ofReal_comp.fun_mul
        ((hφ1 s hs).ofReal_comp.mul_const Complex.I).cexp using 1
      simp [G', mul_add, mul_comm, mul_left_comm]
    rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hU.mem_nhds hs) hF), hG1.deriv]
  have hpre : HasDerivAt (fun t ↦ Complex.ofReal (deriv H t) +
        Complex.I * (H t : ℂ) * Complex.ofReal (deriv φ₀ t))
      (Complex.ofReal (deriv (deriv H) s₀) + Complex.I *
        (Complex.ofReal (deriv H s₀) * Complex.ofReal (deriv φ₀ s₀) +
          (H s₀ : ℂ) * Complex.ofReal (deriv (deriv φ₀) s₀))) s₀ := by
    convert hH2.ofReal_comp.fun_add
      (((hH1 s₀ hs₀).ofReal_comp.fun_mul hφ2.ofReal_comp).const_mul Complex.I) using 2; ring
  rw [hF'_ev.deriv_eq, (hpre.fun_mul ((hφ1 s₀ hs₀).ofReal_comp.mul_const Complex.I).cexp).deriv]
  push_cast; linear_combination Complex.I_sq * (H s₀ : ℂ) *
    Complex.ofReal (deriv φ₀ s₀) ^ 2 * Complex.exp ((φ₀ s₀ : ℂ) * Complex.I)

private lemma polarWave_solvesNLSE2DOn_of_system {f g : ℝ → ℝ}
    {Ω : Set (ℝ × ℝ × ℝ)} {r φ : ℝ → ℝ → ℝ → ℝ} (hΩ : IsOpen Ω)
    (hr_nonneg : ∀ x y t, (x, y, t) ∈ Ω → 0 ≤ r x y t)
    (hr_t : ∀ x y t, (x, y, t) ∈ Ω → DifferentiableAt ℝ (fun t' ↦ r x y t') t)
    (hφ_t : ∀ x y t, (x, y, t) ∈ Ω → DifferentiableAt ℝ (fun t' ↦ φ x y t') t)
    (hh_x : ∀ x y t, (x, y, t) ∈ Ω →
      ContDiffOn ℝ 2 (fun x' ↦ r x' y t * f (r x' y t)) {x' | (x', y, t) ∈ Ω})
    (hh_y : ∀ x y t, (x, y, t) ∈ Ω →
      ContDiffOn ℝ 2 (fun y' ↦ r x y' t * f (r x y' t)) {y' | (x, y', t) ∈ Ω})
    (hφ_x : ∀ x y t, (x, y, t) ∈ Ω → ContDiffOn ℝ 2 (fun x' ↦ φ x' y t) {x' | (x', y, t) ∈ Ω})
    (hφ_y : ∀ x y t, (x, y, t) ∈ Ω → ContDiffOn ℝ 2 (fun y' ↦ φ x y' t) {y' | (x, y', t) ∈ Ω})
    (hsys : SolvesCartesianPolarSystemOn f g Ω r φ) :
    SolvesNLSE2DOn f g Ω (polarWave r φ) := by
  rw [solvesNLSE2DOn_iff]; rw [solvesCartesianPolarSystemOn_iff] at hsys; dsimp only at hsys ⊢
  intro x y t hmem
  let h : ℝ → ℝ → ℝ → ℝ := fun x' y' t' ↦ r x' y' t' * f (r x' y' t')
  let E : ℂ := Complex.exp ((φ x y t : ℂ) * Complex.I)
  have h3 : ∀ x y t, (x, y, t) ∈ Ω →
      HasDerivAt (fun t' ↦ polarWave r φ x y t') ((Complex.ofReal (deriv (r x y) t) +
        Complex.I * (r x y t : ℂ) * Complex.ofReal (deriv (φ x y) t)) *
        Complex.exp ((φ x y t : ℂ) * Complex.I)) t := fun x y t hm ↦ by
    convert (hr_t x y t hm).hasDerivAt.ofReal_comp.fun_mul
      ((hφ_t x y t hm).hasDerivAt.ofReal_comp.mul_const Complex.I).cexp using 1
    · ext t'; simp [polarWave_apply]
    · ring
  have hpdt_w : pdt (polarWave r φ) x y t = (Complex.ofReal (pdt r x y t) +
      Complex.I * (r x y t : ℂ) * Complex.ofReal (pdt φ x y t)) * E := by
    rw [pdt_apply, pdt_apply, pdt_apply]
    exact (h3 x y t hmem).deriv
  have hUx : IsOpen {x' | (x', y, t) ∈ Ω} :=
    hΩ.preimage (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  have hUy : IsOpen {y' | (x, y', t) ∈ Ω} :=
    hΩ.preimage (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  have hx_h := contDiffOn_open_hasDerivAt_second hUx (hh_x x y t hmem) hmem
  have hy_h := contDiffOn_open_hasDerivAt_second hUy (hh_y x y t hmem) hmem
  have hx_φ := contDiffOn_open_hasDerivAt_second hUx (hφ_x x y t hmem) hmem
  have hy_φ := contDiffOn_open_hasDerivAt_second hUy (hφ_y x y t hmem) hmem
  have hx_cd : ContDiffAt ℝ 2 (fun x' ↦ (f ‖polarWave r φ x' y t‖ : ℂ) * polarWave r φ x' y t)
      x := by
    have hcd1 : ContDiffAt ℝ 2 (fun x' ↦
        ((r x' y t * f (r x' y t) : ℝ) : ℂ) * Complex.exp ((φ x' y t : ℂ) * Complex.I)) x := by
      have hh_at := (hh_x x y t hmem x hmem).contDiffAt (hUx.mem_nhds hmem)
      have hφ_at := (hφ_x x y t hmem x hmem).contDiffAt (hUx.mem_nhds hmem)
      exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x hh_at).mul
        ((Complex.ofRealCLM.contDiff.contDiffAt.comp x hφ_at).mul contDiffAt_const).cexp
    refine hcd1.congr_of_eventuallyEq (Filter.eventually_of_mem (hUx.mem_nhds hmem) fun x' hx' ↦ ?_)
    dsimp only
    rw [norm_polarWave_of_nonneg (φ := φ) (hr_nonneg x' y t hx'), polarWave_apply]
    push_cast; ring
  have hy_cd : ContDiffAt ℝ 2 (fun y' ↦ (f ‖polarWave r φ x y' t‖ : ℂ) * polarWave r φ x y' t)
      y := by
    have hcd1 : ContDiffAt ℝ 2 (fun y' ↦
        ((r x y' t * f (r x y' t) : ℝ) : ℂ) * Complex.exp ((φ x y' t : ℂ) * Complex.I)) y := by
      have hh_at := (hh_y x y t hmem y hmem).contDiffAt (hUy.mem_nhds hmem)
      have hφ_at := (hφ_y x y t hmem y hmem).contDiffAt (hUy.mem_nhds hmem)
      exact (Complex.ofRealCLM.contDiff.contDiffAt.comp y hh_at).mul
        ((Complex.ofRealCLM.contDiff.contDiffAt.comp y hφ_at).mul contDiffAt_const).cexp
    refine hcd1.congr_of_eventuallyEq (Filter.eventually_of_mem (hUy.mem_nhds hmem) fun y' hy' ↦ ?_)
    dsimp only
    rw [norm_polarWave_of_nonneg (φ := φ) (hr_nonneg x y' t hy'), polarWave_apply]
    push_cast; ring
  have hxx := second_deriv_of_hasDerivAt
    (F := fun x' ↦ (f ‖polarWave r φ x' y t‖ : ℂ) * polarWave r φ x' y t) hUx hmem
    (fun x' hx' ↦ by rw [norm_polarWave_of_nonneg (φ := φ) (hr_nonneg x' y t hx'),
      polarWave_apply]; push_cast; ring) hx_h.1 hx_h.2 hx_φ.1 hx_φ.2
  have hyy := second_deriv_of_hasDerivAt
    (F := fun y' ↦ (f ‖polarWave r φ x y' t‖ : ℂ) * polarWave r φ x y' t) hUy hmem
    (fun y' hy' ↦ by rw [norm_polarWave_of_nonneg (φ := φ) (hr_nonneg x y' t hy'),
      polarWave_apply]; push_cast; ring) hy_h.1 hy_h.2 hy_φ.1 hy_φ.2
  have hlap : laplacian2D
      (fun x' y' t' ↦ (f ‖polarWave r φ x' y' t'‖ : ℂ) * polarWave r φ x' y' t') x y t =
      (Complex.ofReal (laplacian2D h x y t - h x y t * (pdx φ x y t ^ 2 + pdy φ x y t ^ 2)) +
        Complex.I * Complex.ofReal (2 * (pdx h x y t * pdx φ x y t + pdy h x y t * pdy φ x y t) +
          h x y t * laplacian2D φ x y t)) * E := by
    rw [laplacian2D_apply, pdx_apply, pdx_apply, pdy_apply, pdy_apply,
      show (fun x' ↦ pdx (fun x'' y' t' ↦ (f ‖polarWave r φ x'' y' t'‖ : ℂ) *
        polarWave r φ x'' y' t') x' y t) = _ from funext fun x' ↦ pdx_apply _ x' y t,
      show (fun y' ↦ pdy (fun x' y'' t' ↦ (f ‖polarWave r φ x' y'' t'‖ : ℂ) *
        polarWave r φ x' y'' t') x y' t) = _ from funext fun y' ↦ pdy_apply _ x y' t, hxx, hyy]
    simp only [h, E, laplacian2D_apply, pdx_apply, pdy_apply]; push_cast; ring
  obtain ⟨_, _, _, _, _, _, heq1, heq2⟩ := hsys x y t hmem
  refine ⟨(h3 x y t hmem).differentiableAt, hx_cd, hy_cd, ?_⟩
  rw [hpdt_w, hlap, norm_polarWave_of_nonneg (φ := φ) (hr_nonneg x y t hmem), polarWave_apply]
  suffices (((-r x y t * pdt φ x y t + laplacian2D h x y t -
        h x y t * (pdx φ x y t ^ 2 + pdy φ x y t ^ 2) + r x y t * g (r x y t) : ℝ) : ℂ) +
      Complex.I * ((pdt r x y t + 2 * (pdx h x y t * pdx φ x y t + pdy h x y t * pdy φ x y t) +
        h x y t * laplacian2D φ x y t : ℝ) : ℂ)) * E = 0 by
    rw [← this]; push_cast
    linear_combination (r x y t : ℂ) * Complex.ofReal (pdt φ x y t) * E * Complex.I_sq
  rw [heq1, heq2]; simp

private lemma timePeriodic_polarSystemOn_iff (f g : ℝ → ℝ) (Ω : Set (ℝ × ℝ × ℝ))
    (r₀ ξ : ℝ → ℝ → ℝ) (A : ℝ)
    (hh_x : ∀ x y t, (x, y, t) ∈ Ω → ContDiffAt ℝ 2 (fun x' ↦ r₀ x' y * f (r₀ x' y)) x)
    (hh_y : ∀ x y t, (x, y, t) ∈ Ω → ContDiffAt ℝ 2 (fun y' ↦ r₀ x y' * f (r₀ x y')) y)
    (hξ_x : ∀ x y t, (x, y, t) ∈ Ω → ContDiffAt ℝ 2 (fun x' ↦ ξ x' y) x)
    (hξ_y : ∀ x y t, (x, y, t) ∈ Ω → ContDiffAt ℝ 2 (fun y' ↦ ξ x y') y) :
    SolvesCartesianPolarSystemOn f g Ω (fun x y _ ↦ r₀ x y) (fun x y t ↦ A * t + ξ x y) ↔
      ∀ x y t, (x, y, t) ∈ Ω →
        (-r₀ x y * A + laplacian2D (fun x' y' _ ↦ r₀ x' y' * f (r₀ x' y')) x y 0 -
            (r₀ x y * f (r₀ x y)) * (pdx (fun x' y' _ ↦ ξ x' y') x y 0 ^ 2 +
              pdy (fun x' y' _ ↦ ξ x' y') x y 0 ^ 2) + r₀ x y * g (r₀ x y) = 0 ∧
          2 * (pdx (fun x' y' _ ↦ r₀ x' y' * f (r₀ x' y')) x y 0 *
              pdx (fun x' y' _ ↦ ξ x' y') x y 0 +
            pdy (fun x' y' _ ↦ r₀ x' y' * f (r₀ x' y')) x y 0 *
              pdy (fun x' y' _ ↦ ξ x' y') x y 0) +
            (r₀ x y * f (r₀ x y)) * laplacian2D (fun x' y' _ ↦ ξ x' y') x y 0 = 0) := by
  rw [solvesCartesianPolarSystemOn_iff]; dsimp only
  have hpdt : ∀ x y t, pdt (fun x' y' t' ↦ A * t' + ξ x' y') x y t = A :=
    fun x y t ↦ by rw [pdt_apply, deriv_affine]
  have hpdx : ∀ x y t, pdx (fun x' y' t' ↦ A * t' + ξ x' y') x y t =
      pdx (fun x' y' _ ↦ ξ x' y') x y 0 :=
    fun _ _ _ ↦ by rw [pdx_apply, pdx_apply, deriv_const_add]
  have hpdy : ∀ x y t, pdy (fun x' y' t' ↦ A * t' + ξ x' y') x y t =
      pdy (fun x' y' _ ↦ ξ x' y') x y 0 :=
    fun _ _ _ ↦ by rw [pdy_apply, pdy_apply, deriv_const_add]
  have hlap : ∀ x y t, laplacian2D (fun x' y' t' ↦ A * t' + ξ x' y') x y t =
      laplacian2D (fun x' y' _ ↦ ξ x' y') x y 0 := fun x y t ↦ by
    rw [laplacian2D_apply, laplacian2D_apply, pdx_apply, pdx_apply, pdy_apply, pdy_apply]
    simp_rw [hpdx, hpdy]
  have ht0 : ∀ (u : ℝ → ℝ → ℝ) x y t,
      pdx (fun x' y' _ ↦ u x' y') x y t = pdx (fun x' y' _ ↦ u x' y') x y 0 ∧
      pdy (fun x' y' _ ↦ u x' y') x y t = pdy (fun x' y' _ ↦ u x' y') x y 0 ∧
      laplacian2D (fun x' y' _ ↦ u x' y') x y t =
        laplacian2D (fun x' y' _ ↦ u x' y') x y 0 :=
    fun _ _ _ _ ↦ by simp [pdx_apply, pdy_apply, laplacian2D_apply]
  simp only [hpdt, hpdx, hpdy, hlap, (ht0 (fun x' y' ↦ r₀ x' y' * f (r₀ x' y')) _ _ _).1,
    (ht0 (fun x' y' ↦ r₀ x' y' * f (r₀ x' y')) _ _ _).2.1,
    (ht0 (fun x' y' ↦ r₀ x' y' * f (r₀ x' y')) _ _ _).2.2, pdt_only_x_y, zero_add]
  refine forall₃_congr fun x y t ↦ imp_congr_right fun hm ↦ ?_
  refine ⟨fun h ↦ h.2.2.2.2.2.2, fun h ↦ ⟨differentiableAt_const _,
    (hasDerivAt_affine A (ξ x y) t).differentiableAt, hh_x x y t hm, hh_y x y t hm,
    contDiffAt_const.add (hξ_x x y t hm), contDiffAt_const.add (hξ_y x y t hm), h⟩⟩

private lemma timePeriodic_nlseOn_of_system {f g : ℝ → ℝ} {U : Set (ℝ × ℝ)}
    {r₀ ξ : ℝ → ℝ → ℝ} {A : ℝ} (hU : IsOpen U) (hr_nonneg : ∀ x y, (x, y) ∈ U → 0 ≤ r₀ x y)
    (hh_x : ∀ x y, (x, y) ∈ U →
      ContDiffOn ℝ 2 (fun x' ↦ r₀ x' y * f (r₀ x' y)) {x' | (x', y) ∈ U})
    (hh_y : ∀ x y, (x, y) ∈ U →
      ContDiffOn ℝ 2 (fun y' ↦ r₀ x y' * f (r₀ x y')) {y' | (x, y') ∈ U})
    (hξ_x : ∀ x y, (x, y) ∈ U → ContDiffOn ℝ 2 (fun x' ↦ ξ x' y) {x' | (x', y) ∈ U})
    (hξ_y : ∀ x y, (x, y) ∈ U → ContDiffOn ℝ 2 (fun y' ↦ ξ x y') {y' | (x, y') ∈ U})
    (hsys : SolvesCartesianPolarSystemOn f g {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ∈ U}
      (fun x y _ ↦ r₀ x y) (fun x y t ↦ A * t + ξ x y)) :
    SolvesNLSE2DOn f g {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ∈ U}
      (polarWave (fun x y _ ↦ r₀ x y) (fun x y t ↦ A * t + ξ x y)) :=
  polarWave_solvesNLSE2DOn_of_system
    (hU.preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
    (fun x y _ hxy ↦ hr_nonneg x y hxy) (fun x y _ _ ↦ differentiableAt_const (r₀ x y))
    (fun x y t _ ↦ (hasDerivAt_affine A (ξ x y) t).differentiableAt)
    (fun x y _ hxy ↦ by simpa using hh_x x y hxy) (fun x y _ hxy ↦ by simpa using hh_y x y hxy)
    (fun x y _ hxy ↦ by simpa using contDiffOn_const.add (hξ_x x y hxy))
    (fun x y _ hxy ↦ by simpa using contDiffOn_const.add (hξ_y x y hxy)) hsys

private lemma second_deriv_eqOn_of_eqOn {I : Set ℝ} {h₁ h₂ : ℝ → ℝ} {x : ℝ}
    (hI : IsOpen I) (heq : ∀ x' ∈ I, h₁ x' = h₂ x') (hx : x ∈ I) :
    deriv (deriv h₁) x = deriv (deriv h₂) x :=
  Filter.EventuallyEq.deriv_eq <| Filter.eventually_of_mem (hI.mem_nhds hx) fun _ hx' ↦
    Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hI.mem_nhds hx') heq)

private lemma cosh_affine_ne_zero (k q x : ℝ) : Real.cosh (k * x + q) ≠ 0 :=
  (lt_of_lt_of_le zero_lt_one (Real.one_le_cosh _)).ne'

private lemma contDiff_inv_cosh_affine_pow (p k q : ℝ) (m : ℕ) :
    ContDiff ℝ 2 (fun x ↦ (p * Real.cosh (k * x + q) ^ m)⁻¹) := by
  by_cases hp : p = 0
  · subst hp; simp [contDiff_const]
  · exact (contDiff_const.mul ((Real.contDiff_cosh.comp (contDiff_affine k q)).pow m)).inv
      fun x ↦ mul_ne_zero hp (pow_ne_zero m (cosh_affine_ne_zero k q x))

private lemma inv_cosh_pow_second_deriv {p k q x : ℝ} (hp : p ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    deriv (deriv (fun x' ↦ (p * Real.cosh (k * x' + q) ^ m)⁻¹)) x =
      (m : ℝ) ^ 2 * k ^ 2 / (p * Real.cosh (k * x + q) ^ m) -
        (m : ℝ) * ((m : ℝ) + 1) * k ^ 2 / (p * Real.cosh (k * x + q) ^ (m + 2)) := by
  let u : ℝ → ℝ := fun s ↦ Real.cosh (k * s + q)
  let v : ℝ → ℝ := fun s ↦ Real.sinh (k * s + q)
  have hu : ∀ s, HasDerivAt u (v s * k) s := fun s ↦ by
    simpa [Function.comp_def] using (Real.hasDerivAt_cosh _).comp s (hasDerivAt_affine k q s)
  have hv : ∀ s, HasDerivAt v (u s * k) s := fun s ↦ by
    simpa [Function.comp_def] using (Real.hasDerivAt_sinh _).comp s (hasDerivAt_affine k q s)
  have hpu : ∀ (n : ℕ) s, p * u s ^ n ≠ 0 :=
    fun n s ↦ mul_ne_zero hp (pow_ne_zero n (cosh_affine_ne_zero k q s))
  let h' : ℝ → ℝ := fun s ↦ -((m : ℝ) * k) * v s / (p * u s ^ (m + 1))
  have hh1 : ∀ s, HasDerivAt (fun t ↦ (p * u t ^ m)⁻¹) (h' s) s := fun s ↦ by
    refine (((((hu s).fun_pow m).const_mul p).inv (hpu m s))).congr_deriv ?_
    dsimp [h']; rw [neg_mul, neg_div, neg_div]; congr 1
    rw [div_eq_div_iff (pow_ne_zero 2 (hpu m s)) (hpu (m + 1) s)]
    have h1 : u s ^ m = u s ^ (m - 1) * u s := by rw [← pow_succ, Nat.sub_add_cancel hm]
    rw [pow_succ _ m]; nth_rw 2 [h1]; nth_rw 1 [h1]; ring
  have hd_den : HasDerivAt (fun s ↦ p * u s ^ (m + 1))
      (p * (((m : ℝ) + 1) * u x ^ m * (v x * k))) x := by
    simpa [Nat.cast_add, Nat.cast_one, add_tsub_cancel_right] using
      ((hu x).fun_pow (m + 1)).const_mul p
  rw [show deriv (fun t ↦ (p * u t ^ m)⁻¹) = h' from funext fun s ↦ (hh1 s).deriv,
    (((hv x).const_mul (-((m : ℝ) * k))).fun_div hd_den (hpu (m + 1) x)).deriv,
    show (m : ℝ) ^ 2 * k ^ 2 / (p * u x ^ m) -
        (m : ℝ) * ((m : ℝ) + 1) * k ^ 2 / (p * u x ^ (m + 2)) =
        ((m : ℝ) ^ 2 * k ^ 2 * u x ^ 2 - (m : ℝ) * ((m : ℝ) + 1) * k ^ 2) / (p * u x ^ (m + 2))
      by rw [div_sub_div _ _ (hpu m x) (hpu (m + 2) x), div_eq_div_iff
        (mul_ne_zero (hpu m x) (hpu (m + 2) x)) (hpu (m + 2) x), pow_add _ m 2]; ring,
    div_eq_div_iff (pow_ne_zero 2 (hpu (m + 1) x)) (hpu (m + 2) x), pow_succ _ m, pow_add _ m 2]
  linear_combination -(m : ℝ) * ((m : ℝ) + 1) * k ^ 2 * p ^ 2 * (u x ^ m) ^ 2 * u x ^ 2 *
    Real.cosh_sq_sub_sinh_sq (k * x + q)

private lemma tendsto_abs_affine_atTop {k : ℝ} (hk : k ≠ 0) (q : ℝ) :
    Tendsto (fun x : ℝ ↦ |k * x + q|) atTop atTop := by
  have hk_abs : 0 < |k| := abs_pos.mpr hk
  refine Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨(|B| + |q|) / |k| + 1, fun x hx ↦ ?_⟩
  have hx0 : 0 ≤ x := le_trans (by positivity) hx
  have hx1 : |B| + |q| ≤ |k| * x := by
    have := mul_le_mul_of_nonneg_left hx hk_abs.le
    rw [mul_add, mul_div_cancel₀ _ hk_abs.ne'] at this; linarith
  have htri := abs_sub_abs_le_abs_sub (k * x) (-q)
  simp only [sub_neg_eq_add, abs_neg, abs_mul, abs_of_nonneg hx0] at htri
  linarith [le_abs_self B]

private lemma eq600_existsUnique_of_pos {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ici 0)) (hf_nonneg : ∀ r ≥ 0, 0 ≤ f r)
    (hf_mono : MonotoneOn f (Set.Ici 0)) (hf_ne : ∃ r₀ ≥ 0, f r₀ ≠ 0)
    {H : ℝ} (hH : 0 < H) :
    ∃! r, 0 < r ∧ r * f r = H := by
  rcases hf_ne with ⟨r₀, hr₀_nonneg, hr₀_ne⟩
  have hr₀_pos : 0 < f r₀ := lt_of_le_of_ne (hf_nonneg r₀ hr₀_nonneg) hr₀_ne.symm
  let M : ℝ := max r₀ (H / f r₀)
  have hM_nonneg : 0 ≤ M := le_trans hr₀_nonneg (le_max_left _ _)
  have hM_eq : H ≤ M * f M := by
    have h1 : H / f r₀ * f r₀ ≤ M * f M := mul_le_mul (le_max_right r₀ (H / f r₀))
      (hf_mono hr₀_nonneg hM_nonneg (le_max_left _ _)) hr₀_pos.le hM_nonneg
    rwa [div_mul_cancel₀ H hr₀_pos.ne'] at h1
  obtain ⟨r, hr_mem, hr_eq_raw⟩ := intermediate_value_Icc hM_nonneg
    ((continuousOn_id.mul hf_cont).mono Set.Icc_subset_Ici_self)
    ⟨by simpa using hH.le, hM_eq⟩
  have hr_eq : r * f r = H := by simpa using hr_eq_raw
  have hr_pos : 0 < r := lt_of_le_of_ne hr_mem.1 fun h0 ↦ by
    rw [← h0, zero_mul] at hr_eq; exact hH.ne' hr_eq.symm
  refine ⟨r, ⟨hr_pos, hr_eq⟩, fun r' ⟨hr', heq'⟩ ↦ ?_⟩
  rcases lt_trichotomy r' r with hlt | rfl | hlt
  · have hfr' : 0 < f r' := by
      have hnonneg : 0 ≤ f r' := hf_nonneg r' hr'.le
      rcases eq_or_lt_of_le hnonneg with hf0 | hfpos
      · exfalso; rw [← hf0, mul_zero] at heq'; exact hH.ne' heq'.symm
      · exact hfpos
    have hlt_prod : r' * f r' < r * f r :=
      mul_lt_mul hlt (hf_mono hr'.le hr_pos.le hlt.le) hfr' hr_pos.le
    linarith [heq', hr_eq]
  · rfl
  · have hfr : 0 < f r := by
      have hnonneg : 0 ≤ f r := hf_nonneg r hr_pos.le
      rcases eq_or_lt_of_le hnonneg with hf0 | hfpos
      · exfalso; rw [← hf0, mul_zero] at hr_eq; exact hH.ne' hr_eq.symm
      · exact hfpos
    have hlt_prod : r * f r < r' * f r' :=
      mul_lt_mul hlt (hf_mono hr_pos.le hr'.le hlt.le) hfr hr'.le
    linarith [heq', hr_eq]

private lemma cosh_soliton_qualitative {H₀ k q : ℝ} {m : ℕ}
    (hH₀ : 0 < H₀) (hk : k ≠ 0) (hm : 1 ≤ m) {f r₀ : ℝ → ℝ}
    (hf_pos : ∀ r, 0 < r → 0 < f r) (hf_mono : MonotoneOn f (Set.Ici 0))
    (hr₀ : ∀ x, 0 < r₀ x ∧ r₀ x * f (r₀ x) = H₀ / Real.cosh (k * x + q) ^ m) :
    (0 < f 0 → ∀ x, r₀ x ≤ (2 ^ m * H₀ / f 0) * Real.exp (-(m : ℝ) * |k * x + q|)) ∧
      Tendsto r₀ atTop (nhds 0) ∧ Tendsto r₀ atBot (nhds 0) ∧
      r₀ (-q / k) * f (r₀ (-q / k)) = H₀ ∧ (∀ x, x ≠ -q / k → r₀ x < r₀ (-q / k)) := by
  let Φ : ℝ → ℝ := fun r ↦ r * f r
  have hΦ_mono : StrictMonoOn Φ (Set.Ici 0) := fun a ha b hb hab ↦ by
    rcases eq_or_lt_of_le (Set.mem_Ici.mp ha) with rfl | ha_pos
    · simpa [Φ] using mul_pos hab (hf_pos b hab)
    · exact mul_lt_mul hab (hf_mono ha hb hab.le) (hf_pos a ha_pos) (ha_pos.trans hab).le
  have h_inv_le : ∀ x, (Real.cosh (k * x + q) ^ m)⁻¹ ≤
      2 ^ m * Real.exp (-(m : ℝ) * |k * x + q|) := fun x ↦ by
    have hce : Real.exp |k * x + q| ≤ 2 * Real.cosh (k * x + q) := by
      rcases abs_choice (k * x + q) with hu | hu <;> rw [hu, Real.cosh_eq] <;>
        linarith [Real.exp_pos (-(k * x + q)), Real.exp_pos (k * x + q)]
    have hcp : Real.exp ((m : ℝ) * |k * x + q|) ≤ 2 ^ m * Real.cosh (k * x + q) ^ m := by
      simpa [← Real.exp_nat_mul, mul_pow] using pow_le_pow_left₀ (Real.exp_pos _).le hce m
    have hle := inv_anti₀ (div_pos (Real.exp_pos _) (by positivity))
      ((div_le_iff₀' (by positivity : (0 : ℝ) < 2 ^ m)).mpr hcp)
    simpa [inv_div, div_eq_mul_inv, neg_mul, Real.exp_neg] using hle
  have h_bound : 0 < f 0 →
      ∀ x, r₀ x ≤ (2 ^ m * H₀ / f 0) * Real.exp (-(m : ℝ) * |k * x + q|) := fun hf0 x ↦ by
    obtain ⟨hr_pos, hr_eq⟩ := hr₀ x
    have h1 : r₀ x * f 0 ≤ H₀ * (2 ^ m * Real.exp (-(m : ℝ) * |k * x + q|)) :=
      (mul_le_mul_of_nonneg_left (hf_mono le_rfl hr_pos.le hr_pos.le) hr_pos.le).trans <| by
        rw [hr_eq, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (h_inv_le x) hH₀.le
    calc r₀ x ≤ H₀ * (2 ^ m * Real.exp (-(m : ℝ) * |k * x + q|)) / f 0 := (le_div_iff₀ hf0).mpr h1
      _ = (2 ^ m * H₀ / f 0) * Real.exp (-(m : ℝ) * |k * x + q|) := by ring
  have h_lim : ∀ (L : Filter ℝ), Tendsto (fun x ↦ |k * x + q|) L atTop →
      Tendsto r₀ L (nhds 0) := fun L hL ↦ by
    have hneg : Tendsto (fun x ↦ -(m : ℝ) * |k * x + q|) L atBot := by
      simpa [Function.comp_def, neg_mul] using Filter.tendsto_neg_atTop_atBot.comp
        (hL.const_mul_atTop (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hm)))
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [(Metric.tendsto_nhds.mp (by simpa using
      (Real.tendsto_exp_atBot.comp hneg).const_mul (2 ^ m * H₀) :
      Tendsto (fun x ↦ 2 ^ m * H₀ * Real.exp (-(m : ℝ) * |k * x + q|)) L (nhds 0)))
      (ε * f ε) (mul_pos hε (hf_pos ε hε))] with x hx
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hx
    have hΦ_lt : Φ (r₀ x) < Φ ε := by
      dsimp [Φ]; rw [(hr₀ x).2, div_eq_mul_inv]; nlinarith [h_inv_le x]
    rw [Real.dist_eq, sub_zero, abs_of_pos (hr₀ x).1]
    exact (hΦ_mono.lt_iff_lt (hr₀ x).1.le hε.le).mp hΦ_lt
  have h_max_val : r₀ (-q / k) * f (r₀ (-q / k)) = H₀ := by
    simpa [show k * (-q / k) + q = 0 by field_simp [hk]; ring] using (hr₀ (-q / k)).2
  refine ⟨h_bound, h_lim atTop (tendsto_abs_affine_atTop hk q),
    h_lim atBot (((tendsto_abs_affine_atTop hk (-q)).comp Filter.tendsto_neg_atBot_atTop).congr
      fun x ↦ by simp only [Function.comp_def]; rw [← abs_neg]; ring_nf),
    h_max_val, fun x hne ↦ ?_⟩
  have hlt : Φ (r₀ x) < Φ (r₀ (-q / k)) := calc
    Φ (r₀ x) = H₀ / Real.cosh (k * x + q) ^ m := (hr₀ x).2
    _ < H₀ / 1 := div_lt_div_of_pos_left hH₀ zero_lt_one (one_lt_pow₀
        (Real.one_lt_cosh.mpr fun hz ↦ hne (by field_simp [hk]; linarith)) (by omega))
    _ = Φ (r₀ (-q / k)) := by simpa [Φ] using h_max_val.symm
  exact (hΦ_mono.lt_iff_lt (hr₀ x).1.le (hr₀ (-q / k)).1.le).mp hlt

private lemma laplacian2D_sep_eigen {u v : ℝ → ℝ} {α β x y : ℝ}
    (hu1 : ∀ x', DifferentiableAt ℝ u x') (hu2 : deriv (deriv u) x = α * u x)
    (hv1 : ∀ y', DifferentiableAt ℝ v y') (hv2 : deriv (deriv v) y = β * v y) :
    laplacian2D (fun x' y' _ ↦ u x' * v y') x y 0 = (α + β) * (u x * v y) := by
  rw [laplacian2D_apply, pdx_apply, pdy_apply,
    show (fun x' ↦ pdx (fun x'' y' _ ↦ u x'' * v y') x' y 0) = fun x' ↦ deriv u x' * v y from
      funext fun x' ↦ by rw [pdx_apply]; exact ((hu1 x').hasDerivAt.mul_const (v y)).deriv,
    show (fun y' ↦ pdy (fun x' y'' _ ↦ u x' * v y'') x y' 0) = fun y' ↦ u x * deriv v y' from
      funext fun y' ↦ by rw [pdy_apply]; exact ((hv1 y').hasDerivAt.const_mul (u x)).deriv,
    deriv_mul_const_field, deriv_const_mul_field, hu2, hv2]; ring

private lemma contDiff_trigCombo (A B μ : ℝ) :
    ContDiff ℝ 2 (fun s ↦ A * Real.cos (μ * s) + B * Real.sin (μ * s)) :=
  (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).add
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))

private lemma contDiff_hypCombo (A B μ : ℝ) :
    ContDiff ℝ 2 (fun s ↦ A * Real.cosh (μ * s) + B * Real.sinh (μ * s)) :=
  (contDiff_const.mul (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id))).add
    (contDiff_const.mul (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)))

private lemma trig_combo_second_deriv (A B μ x : ℝ) :
    let u := fun s ↦ A * Real.cos (μ * s) + B * Real.sin (μ * s)
    (∀ s, DifferentiableAt ℝ u s) ∧ (∀ s, DifferentiableAt ℝ (deriv u) s) ∧
      deriv (deriv u) x = -(μ ^ 2) * u x := by
  let u' := fun s ↦ -A * μ * Real.sin (μ * s) + B * μ * Real.cos (μ * s)
  have hc := fun s ↦ (Real.hasDerivAt_cos (μ * s)).comp s (hasDerivAt_mul_const μ s)
  have hs := fun s ↦ (Real.hasDerivAt_sin (μ * s)).comp s (hasDerivAt_mul_const μ s)
  have hu1 : ∀ s, HasDerivAt (fun t ↦ A * Real.cos (μ * t) + B * Real.sin (μ * t)) (u' s) s :=
    fun s ↦ (((hc s).const_mul A).fun_add ((hs s).const_mul B)).congr_deriv (by dsimp [u']; ring)
  have hu2 : ∀ s, HasDerivAt u' (-(μ ^ 2) * (A * Real.cos (μ * s) + B * Real.sin (μ * s))) s :=
    fun s ↦ (((hs s).const_mul (-A * μ)).fun_add ((hc s).const_mul (B * μ))).congr_deriv (by ring)
  have heq : deriv (fun t ↦ A * Real.cos (μ * t) + B * Real.sin (μ * t)) = u' :=
    funext fun s ↦ (hu1 s).deriv
  exact ⟨fun s ↦ (hu1 s).differentiableAt, fun s ↦ heq ▸ (hu2 s).differentiableAt,
    by rw [heq]; exact (hu2 x).deriv⟩

private lemma hyp_combo_second_deriv (A B μ x : ℝ) :
    let v := fun s ↦ A * Real.cosh (μ * s) + B * Real.sinh (μ * s)
    (∀ s, DifferentiableAt ℝ v s) ∧ deriv (deriv v) x = μ ^ 2 * v x := by
  let v' := fun s ↦ A * μ * Real.sinh (μ * s) + B * μ * Real.cosh (μ * s)
  have hc := fun s ↦ (Real.hasDerivAt_cosh (μ * s)).comp s (hasDerivAt_mul_const μ s)
  have hs := fun s ↦ (Real.hasDerivAt_sinh (μ * s)).comp s (hasDerivAt_mul_const μ s)
  have hv1 : ∀ s, HasDerivAt (fun t ↦ A * Real.cosh (μ * t) + B * Real.sinh (μ * t)) (v' s) s :=
    fun s ↦ (((hc s).const_mul A).fun_add ((hs s).const_mul B)).congr_deriv (by dsimp [v']; ring)
  exact ⟨fun s ↦ (hv1 s).differentiableAt, by
    rw [show deriv (fun t ↦ A * Real.cosh (μ * t) + B * Real.sinh (μ * t)) = v' from
      funext fun s ↦ (hv1 s).deriv]
    exact ((((hs x).const_mul (A * μ)).fun_add ((hc x).const_mul (B * μ))).congr_deriv
      (by ring)).deriv⟩

private lemma contDiffOn_nat_bessel_step (B : ℝ → ℝ → ℝ) (σ : ℝ) (k : ℕ)
    (hd : ∀ μ : ℝ, ∀ x : ℝ, 0 < x →
      HasDerivAt (B μ) ((B (μ - 1) x + σ * B (μ + 1) x) / 2) x) :
    ∀ μ : ℝ, ContDiffOn ℝ k (B μ) (Set.Ioi 0) := by
  induction k with
  | zero =>
    intro μ
    exact contDiffOn_zero.mpr fun x hx ↦ (hd μ x hx).continuousAt.continuousWithinAt
  | succ k ih =>
    intro μ x (hx : 0 < x)
    refine (contDiffAt_succ_iff_hasFDerivAt.mpr ?_).contDiffWithinAt
    let g : ℝ → ℝ := fun y ↦ (B (μ - 1) y + σ * B (μ + 1) y) / 2
    let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1
    have hg : ContDiffAt ℝ k g x :=
      (((ih (μ - 1)).contDiffAt (isOpen_Ioi.mem_nhds hx)).add
        (contDiffAt_const.mul ((ih (μ + 1)).contDiffAt (isOpen_Ioi.mem_nhds hx)))).div_const 2
    exact ⟨fun y ↦ L (g y), ⟨Set.Ioi 0, isOpen_Ioi.mem_nhds hx, fun y hy ↦
      (hd μ y hy).hasFDerivAt⟩, L.contDiff.contDiffAt.comp x hg⟩

private lemma contDiffOn_besselJ_Ioi (ν : ℝ) : ContDiffOn ℝ 2 (Real.besselJ ν) (Set.Ioi 0) :=
  contDiffOn_nat_bessel_step Real.besselJ (-1) 2 (fun μ x hx ↦ by
    simpa [sub_eq_add_neg, neg_mul] using Real.hasDerivAt_besselJ_div μ hx) ν

private lemma contDiffOn_besselI_Ioi (ν : ℝ) : ContDiffOn ℝ 2 (Real.besselI ν) (Set.Ioi 0) :=
  contDiffOn_nat_bessel_step Real.besselI 1 2 (fun μ x hx ↦ by
    simpa [one_mul] using Real.hasDerivAt_besselI_div μ hx.ne') ν

private lemma linear_bessel_combo_ode {B₁ B₂ : ℝ → ℝ}
    (hB₁ : ContDiffOn ℝ 2 B₁ (Set.Ioi 0)) (hB₂ : ContDiffOn ℝ 2 B₂ (Set.Ioi 0))
    {c ν σ A₁ A₂ ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ)
    (hode₁ : ∀ x, 0 < x → x ^ 2 * deriv (deriv B₁) x + x * deriv B₁ x +
      (σ * x ^ 2 - ν ^ 2) * B₁ x = 0)
    (hode₂ : ∀ x, 0 < x → x ^ 2 * deriv (deriv B₂) x + x * deriv B₂ x +
      (σ * x ^ 2 - ν ^ 2) * B₂ x = 0) :
    ContDiffAt ℝ 2 (fun ρ' ↦ A₁ * B₁ (c * ρ') + A₂ * B₂ (c * ρ')) ρ ∧
      ρ ^ 2 * deriv (deriv fun ρ' ↦ A₁ * B₁ (c * ρ') + A₂ * B₂ (c * ρ')) ρ +
        ρ * deriv (fun ρ' ↦ A₁ * B₁ (c * ρ') + A₂ * B₂ (c * ρ')) ρ +
        (σ * c ^ 2 * ρ ^ 2 - ν ^ 2) * (A₁ * B₁ (c * ρ) + A₂ * B₂ (c * ρ)) = 0 := by
  have hx : 0 < c * ρ := mul_pos hc hρ
  have hd_diff : ∀ {q : ℝ → ℝ} {x : ℝ}, ContDiffAt ℝ 2 q x → DifferentiableAt ℝ (deriv q) x :=
    fun hq ↦ ((hq.fderiv_right (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have h1c : ContDiffAt ℝ 2 (fun ρ' ↦ B₁ (c * ρ')) ρ :=
    (hB₁.contDiffAt (isOpen_Ioi.mem_nhds hx)).comp ρ (contDiffAt_const.mul contDiffAt_id)
  have h2c : ContDiffAt ℝ 2 (fun ρ' ↦ B₂ (c * ρ')) ρ :=
    (hB₂.contDiffAt (isOpen_Ioi.mem_nhds hx)).comp ρ (contDiffAt_const.mul contDiffAt_id)
  have hscale : ∀ {B : ℝ → ℝ}, ContDiffOn ℝ 2 B (Set.Ioi 0) →
      deriv (fun ρ' ↦ B (c * ρ')) ρ = c * deriv B (c * ρ) ∧
        deriv (deriv (fun ρ' ↦ B (c * ρ'))) ρ = c ^ 2 * deriv (deriv B) (c * ρ) := by
    intro B hB
    have hD1 : ∀ ρ' : ℝ, 0 < ρ' →
        HasDerivAt (fun s ↦ B (c * s)) (c * deriv B (c * ρ')) ρ' := fun ρ' hρ' ↦
      (((hB.contDiffAt (isOpen_Ioi.mem_nhds (mul_pos hc hρ'))).differentiableAt
        two_ne_zero).hasDerivAt.comp ρ' ((hasDerivAt_id' ρ').const_mul c)).congr_deriv (by ring)
    have hev : deriv (fun s ↦ B (c * s)) =ᶠ[𝓝 ρ] fun s ↦ c * deriv B (c * s) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hρ) fun s hs ↦ (hD1 s hs).deriv
    have hD2 : HasDerivAt (fun s ↦ c * deriv B (c * s))
        (c ^ 2 * deriv (deriv B) (c * ρ)) ρ :=
      (((hd_diff (hB.contDiffAt (isOpen_Ioi.mem_nhds hx))).hasDerivAt.comp ρ
        ((hasDerivAt_id' ρ).const_mul c)).const_mul c).congr_deriv (by ring)
    exact ⟨(hD1 ρ hρ).deriv, hev.deriv_eq.trans hD2.deriv⟩
  have hs1 := hscale hB₁
  have hs2 := hscale hB₂
  have hd1 : deriv (fun ρ' ↦ A₁ * B₁ (c * ρ') + A₂ * B₂ (c * ρ')) ρ =
      A₁ * (c * deriv B₁ (c * ρ)) + A₂ * (c * deriv B₂ (c * ρ)) := by
    rw [(((h1c.differentiableAt two_ne_zero).hasDerivAt.const_mul A₁).fun_add
      ((h2c.differentiableAt two_ne_zero).hasDerivAt.const_mul A₂)).deriv, hs1.1, hs2.1]
  have hd2 : deriv (deriv (fun ρ' ↦ A₁ * B₁ (c * ρ') + A₂ * B₂ (c * ρ'))) ρ =
      A₁ * (c ^ 2 * deriv (deriv B₁) (c * ρ)) + A₂ * (c ^ 2 * deriv (deriv B₂) (c * ρ)) := by
    have hev : deriv (fun ρ' ↦ A₁ * B₁ (c * ρ') + A₂ * B₂ (c * ρ')) =ᶠ[𝓝 ρ]
        fun ρ' ↦ A₁ * deriv (fun s ↦ B₁ (c * s)) ρ' + A₂ * deriv (fun s ↦ B₂ (c * s)) ρ' := by
      filter_upwards [h1c.eventually (by simp), h2c.eventually (by simp)] with s hs1' hs2'
      exact (((hs1'.differentiableAt two_ne_zero).hasDerivAt.const_mul A₁).fun_add
        ((hs2'.differentiableAt two_ne_zero).hasDerivAt.const_mul A₂)).deriv
    rw [hev.deriv_eq, (((hd_diff h1c).hasDerivAt.const_mul A₁).fun_add
      ((hd_diff h2c).hasDerivAt.const_mul A₂)).deriv, hs1.2, hs2.2]
  refine ⟨(contDiffAt_const.mul h1c).add (contDiffAt_const.mul h2c), ?_⟩
  rw [hd1, hd2]
  linear_combination A₁ * hode₁ (c * ρ) hx + A₂ * hode₂ (c * ρ) hx

private lemma bessel_pos_ode {c : ℝ} (hc : 0 < c) (ν A₁ A₂ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ContDiffAt ℝ 2 (fun ρ' ↦ A₁ * Real.besselJ ν (c * ρ') + A₂ * Real.besselY ν (c * ρ')) ρ ∧
      ρ ^ 2 * deriv (deriv fun ρ' ↦ A₁ * Real.besselJ ν (c * ρ') +
          A₂ * Real.besselY ν (c * ρ')) ρ +
        ρ * deriv (fun ρ' ↦ A₁ * Real.besselJ ν (c * ρ') + A₂ * Real.besselY ν (c * ρ')) ρ +
        (c ^ 2 * ρ ^ 2 - ν ^ 2) *
          (A₁ * Real.besselJ ν (c * ρ) + A₂ * Real.besselY ν (c * ρ)) = 0 := by
  simpa using linear_bessel_combo_ode (contDiffOn_besselJ_Ioi ν)
    ((Real.contDiffOn_besselY_Ioi ν).of_le (by simp))
    (c := c) (ν := ν) (σ := 1) (A₁ := A₁) (A₂ := A₂) hc hρ
    (fun x hx ↦ by simpa using Real.sq_mul_deriv_deriv_besselJ_add ν hx)
    (fun x hx ↦ by simpa using Real.sq_mul_deriv_deriv_besselY_add ν hx)

private lemma bessel_neg_ode {c : ℝ} (hc : 0 < c) (ν A₁ A₂ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ContDiffAt ℝ 2 (fun ρ' ↦ A₁ * Real.besselI ν (c * ρ') + A₂ * Real.besselK ν (c * ρ')) ρ ∧
      ρ ^ 2 * deriv (deriv fun ρ' ↦ A₁ * Real.besselI ν (c * ρ') +
          A₂ * Real.besselK ν (c * ρ')) ρ +
        ρ * deriv (fun ρ' ↦ A₁ * Real.besselI ν (c * ρ') + A₂ * Real.besselK ν (c * ρ')) ρ +
        (-(c ^ 2) * ρ ^ 2 - ν ^ 2) *
          (A₁ * Real.besselI ν (c * ρ) + A₂ * Real.besselK ν (c * ρ)) = 0 := by
  simpa [neg_mul] using linear_bessel_combo_ode (contDiffOn_besselI_Ioi ν)
    ((Real.contDiffOn_besselK_Ioi ν).of_le (by simp))
    (c := c) (ν := ν) (σ := -1) (A₁ := A₁) (A₂ := A₂) hc hρ
    (fun x hx ↦ by have h := Real.sq_mul_deriv_deriv_besselI_sub ν hx.ne'; linear_combination h)
    (fun x hx ↦ by have h := Real.sq_mul_deriv_deriv_besselK_sub ν hx; linear_combination h)

private lemma exists_polar_of_ne_zero {x y : ℝ} (hxy : (x, y) ≠ (0, 0)) :
    ∃ ρ θ : ℝ, 0 < ρ ∧ ρ * Real.cos θ = x ∧ ρ * Real.sin θ = y := by
  let z : ℂ := ⟨x, y⟩
  have hz : z ≠ 0 := fun h ↦ hxy (Prod.ext (congrArg Complex.re h) (congrArg Complex.im h))
  exact ⟨‖z‖, z.arg, norm_pos_iff.mpr hz, Complex.norm_mul_cos_arg z, Complex.norm_mul_sin_arg z⟩

private lemma sqrt_sq_add_sq_polar {ρ θ : ℝ} (hρ : 0 < ρ) :
    Real.sqrt ((ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2) = ρ := by
  rw [show (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2 = ρ ^ 2 from by
    linear_combination ρ ^ 2 * Real.cos_sq_add_sin_sq θ, Real.sqrt_sq hρ.le]

private lemma contDiffAt_sqrt_normSq {x y : ℝ} (hxy : (x, y) ≠ (0, 0)) :
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) (x, y) := by
  have hsq : x ^ 2 + y ^ 2 ≠ 0 := fun h ↦ hxy <| by
    have hx : x ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg y]) (sq_nonneg x)
    have hy : y ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg x]) (sq_nonneg y)
    exact Prod.ext (sq_eq_zero_iff.mp hx) (sq_eq_zero_iff.mp hy)
  exact ((contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2)).sqrt hsq

private lemma cartesian_ang_contDiffAt (n : ℕ) (C D : ℝ) {x y : ℝ} (hxy : (x, y) ≠ (0, 0)) :
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦
      (C * (((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ^ n).re +
        D * (((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ^ n).im) /
        Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ^ n) (x, y) := by
  have hz : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ^ n) :=
    (((Complex.ofRealCLM.contDiff.comp contDiff_fst).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const))).pow n
  have hnum : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦
      C * (((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ^ n).re +
        D * (((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ^ n).im) :=
    (contDiff_const.mul (Complex.reCLM.contDiff.comp hz)).add
      (contDiff_const.mul (Complex.imCLM.contDiff.comp hz))
  have hden_ne : Real.sqrt (x ^ 2 + y ^ 2) ≠ 0 := by
    refine ne_of_gt (Real.sqrt_pos.mpr ?_)
    by_contra hle
    have h0 : x ^ 2 + y ^ 2 = 0 := le_antisymm (not_lt.mp hle) (by positivity)
    exact hxy (Prod.ext (sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg y]) (sq_nonneg x)))
      (sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg x]) (sq_nonneg y))))
  exact hnum.contDiffAt.div ((contDiffAt_sqrt_normSq hxy).pow n) (pow_ne_zero n hden_ne)

private lemma cartesian_polar_ang_eq (n : ℕ) (C D : ℝ) {ρ θ : ℝ} (hρ : 0 < ρ) :
    (C * (((((ρ * Real.cos θ : ℝ) : ℂ) +
        ((ρ * Real.sin θ : ℝ) : ℂ) * Complex.I) ^ n).re) +
      D * (((((ρ * Real.cos θ : ℝ) : ℂ) +
        ((ρ * Real.sin θ : ℝ) : ℂ) * Complex.I) ^ n).im)) /
      Real.sqrt ((ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2) ^ n =
      C * Real.cos (n * θ) + D * Real.sin (n * θ) := by
  have hz : ((ρ * Real.cos θ : ℝ) : ℂ) + ((ρ * Real.sin θ : ℝ) : ℂ) * Complex.I =
      (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  have hzn : (((ρ * Real.cos θ : ℝ) : ℂ) + ((ρ * Real.sin θ : ℝ) : ℂ) * Complex.I) ^ n =
      ((ρ ^ n : ℝ) : ℂ) * Complex.exp ((((n : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    rw [hz, mul_pow, ← Complex.exp_nat_mul]
    congr 1
    · norm_cast
    · congr 1; push_cast; ring
  have hce : Complex.exp ((((n : ℝ) * θ : ℝ) : ℂ) * Complex.I) =
      ((Real.cos ((n : ℝ) * θ) : ℝ) : ℂ) + ((Real.sin ((n : ℝ) * θ) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hre : ((((ρ * Real.cos θ : ℝ) : ℂ) +
      ((ρ * Real.sin θ : ℝ) : ℂ) * Complex.I) ^ n).re = ρ ^ n * Real.cos (n * θ) := by
    rw [hzn, hce]
    simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have him : ((((ρ * Real.cos θ : ℝ) : ℂ) +
      ((ρ * Real.sin θ : ℝ) : ℂ) * Complex.I) ^ n).im = ρ ^ n * Real.sin (n * θ) := by
    rw [hzn, hce]
    simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [sqrt_sq_add_sq_polar hρ, hre, him]
  have hpn : ρ ^ n ≠ 0 := pow_ne_zero n hρ.ne'
  field_simp [hpn]

private lemma helmholtz_polar_of_ode (n : ℕ) (a C D : ℝ) {u : ℝ → ℝ} {ρ θ : ℝ} (hρ : 0 < ρ)
    (hu_reg : ContDiffAt ℝ 2 u ρ)
    (hode : ρ ^ 2 * deriv (deriv u) ρ + ρ * deriv u ρ + (a * ρ ^ 2 - (n : ℝ) ^ 2) * u ρ = 0) :
    let Θ : ℝ → ℝ := fun θ' ↦ C * Real.cos (n * θ') + D * Real.sin (n * θ')
    let h : ℝ → ℝ → ℝ → ℝ := fun ρ' θ' _ ↦ u ρ' * Θ θ'
    radialOp (fun ρ' ↦ h ρ' θ 0) ρ + ρ⁻¹ ^ 2 * pdy (pdy h) ρ θ 0 + a * h ρ θ 0 = 0 := by
  dsimp only
  let Θ : ℝ → ℝ := fun θ' ↦ C * Real.cos (n * θ') + D * Real.sin (n * θ')
  let h : ℝ → ℝ → ℝ → ℝ := fun ρ' θ' _ ↦ u ρ' * Θ θ'
  have hΘ := trig_combo_second_deriv C D n θ
  dsimp only at hΘ
  have hpdy1 : (fun θ' ↦ pdy h ρ θ' 0) = fun θ' ↦ u ρ * deriv Θ θ' := funext fun θ' ↦ by
    rw [pdy_apply]; exact ((hΘ.1 θ').hasDerivAt.const_mul (u ρ)).deriv
  have hpdy2 : pdy (pdy h) ρ θ 0 = u ρ * (-((n : ℝ) ^ 2) * Θ θ) := by
    rw [pdy_apply, hpdy1, ((hΘ.2.1 θ).hasDerivAt.const_mul (u ρ)).deriv, hΘ.2.2]
  have hrad_fun : (fun r ↦ r * deriv (fun ρ' ↦ u ρ' * Θ θ) r) =
      fun r ↦ Θ θ * (r * deriv u r) := funext fun r ↦ by
    rw [deriv_mul_const_field]; ring
  have hu_diff : DifferentiableAt ℝ (deriv u) ρ :=
    ((hu_reg.fderiv_right (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have hrad : radialOp (fun ρ' ↦ u ρ' * Θ θ) ρ =
      (deriv (deriv u) ρ + ρ⁻¹ * deriv u ρ) * Θ θ := by
    rw [radialOp_apply, hrad_fun, deriv_const_mul_field, ← mul_assoc, mul_comm (ρ⁻¹) (Θ θ),
      mul_assoc, ← radialOp_apply, radialOp_eq_add hρ.ne' hu_diff]; ring
  rw [hrad, hpdy2]
  have hmul : (deriv (deriv u) ρ + ρ⁻¹ * deriv u ρ) * Θ θ +
      ρ⁻¹ ^ 2 * (u ρ * (-((n : ℝ) ^ 2) * Θ θ)) + a * (u ρ * Θ θ) =
      ρ⁻¹ ^ 2 * Θ θ *
        (ρ ^ 2 * deriv (deriv u) ρ + ρ * deriv u ρ + (a * ρ ^ 2 - (n : ℝ) ^ 2) * u ρ) := by
    field_simp [hρ.ne']; ring
  rw [hmul, hode, mul_zero]

private lemma helmholtz_cartesian_radial_of_ode {a : ℝ} {u : ℝ → ℝ} {x y : ℝ}
    (hxy : (x, y) ≠ (0, 0))
    (hu : ∀ ρ, 0 < ρ → ContDiffAt ℝ 2 u ρ ∧
      ρ ^ 2 * deriv (deriv u) ρ + ρ * deriv u ρ + a * ρ ^ 2 * u ρ = 0) :
    let h : ℝ → ℝ → ℝ := fun x' y' ↦ u (Real.sqrt (x' ^ 2 + y' ^ 2))
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ h p.1 p.2) (x, y) ∧
      laplacian2D (fun x' y' _ ↦ h x' y') x y 0 + a * h x y = 0 := by
  dsimp only
  obtain ⟨ρ, θ, hρ, hx, hy⟩ := exists_polar_of_ne_zero hxy
  have hrt : Real.sqrt (x ^ 2 + y ^ 2) = ρ := by rw [← hx, ← hy, sqrt_sq_add_sq_polar hρ]
  have hreg : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ u (Real.sqrt (p.1 ^ 2 + p.2 ^ 2))) (x, y) :=
    (hrt ▸ (hu ρ hρ).1).comp (x, y) (contDiffAt_sqrt_normSq hxy)
  refine ⟨hreg, ?_⟩
  have hreg' : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ u (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)))
      (ρ * Real.cos θ, ρ * Real.sin θ) := by rwa [hx, hy]
  have hlap := laplacian2D_polar (t := 0)
    (fun x' y' _ ↦ u (Real.sqrt (x' ^ 2 + y' ^ 2))) hρ.ne' hreg'
  have hrad_ev : (fun ρ' ↦ u (Real.sqrt ((ρ' * Real.cos θ) ^ 2 + (ρ' * Real.sin θ) ^ 2))) =ᶠ[𝓝 ρ]
      u := Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hρ) fun ρ' hρ' ↦ by
    dsimp only; rw [sqrt_sq_add_sq_polar hρ']
  have hrad_eq : radialOp (fun ρ' ↦ u (Real.sqrt ((ρ' * Real.cos θ) ^ 2 +
      (ρ' * Real.sin θ) ^ 2))) ρ = radialOp u ρ := by
    rw [radialOp_apply, radialOp_apply]
    have hdev : (fun r ↦ r * deriv (fun ρ' ↦ u (Real.sqrt ((ρ' * Real.cos θ) ^ 2 +
        (ρ' * Real.sin θ) ^ 2))) r) =ᶠ[𝓝 ρ] fun r ↦ r * deriv u r :=
      (hrad_ev.eventually_nhds).mono fun r hr ↦ congrArg (r * ·) (Filter.EventuallyEq.deriv_eq hr)
    rw [hdev.deriv_eq]
  have hpdy_zero : pdy (pdy (fun ρ' θ' _ ↦ u (Real.sqrt ((ρ' * Real.cos θ') ^ 2 +
      (ρ' * Real.sin θ') ^ 2)))) ρ θ 0 = 0 := by
    rw [pdy_apply, show (fun θ' ↦ pdy (fun ρ' θ'' _ ↦
        u (Real.sqrt ((ρ' * Real.cos θ'') ^ 2 + (ρ' * Real.sin θ'') ^ 2))) ρ θ' 0) =
      fun _ ↦ 0 from funext fun θ' ↦ by
        rw [pdy_apply, show (fun θ'' ↦ u (Real.sqrt ((ρ * Real.cos θ'') ^ 2 +
          (ρ * Real.sin θ'') ^ 2))) = fun _ ↦ u ρ from
            funext fun θ'' ↦ by rw [sqrt_sq_add_sq_polar hρ]]; simp]
    simp
  have hu_diff : DifferentiableAt ℝ (deriv u) ρ :=
    (((hu ρ hρ).1.fderiv_right (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  rw [← hx, ← hy, ← hlap, hrad_eq, hpdy_zero, mul_zero, add_zero, sqrt_sq_add_sq_polar hρ,
    radialOp_eq_add hρ.ne' hu_diff]
  have h_ode : deriv (deriv u) ρ + ρ⁻¹ * deriv u ρ + a * u ρ = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hρ.ne')
    have h1 := (hu ρ hρ).2
    rw [mul_add, mul_add, mul_zero,
      show ρ ^ 2 * (ρ⁻¹ * deriv u ρ) = ρ * deriv u ρ by field_simp [hρ.ne']]
    linear_combination h1
  exact h_ode

private lemma helmholtz_cartesian_polar_of_ode (n : ℕ) (a C D : ℝ) {u : ℝ → ℝ} {x y : ℝ}
    (hxy : (x, y) ≠ (0, 0))
    (hu : ∀ ρ, 0 < ρ → ContDiffAt ℝ 2 u ρ ∧
      ρ ^ 2 * deriv (deriv u) ρ + ρ * deriv u ρ + (a * ρ ^ 2 - (n : ℝ) ^ 2) * u ρ = 0) :
    let h : ℝ → ℝ → ℝ := fun x' y' ↦ u (Real.sqrt (x' ^ 2 + y' ^ 2)) *
      ((C * (((x' : ℂ) + (y' : ℂ) * Complex.I) ^ n).re +
        D * (((x' : ℂ) + (y' : ℂ) * Complex.I) ^ n).im) / Real.sqrt (x' ^ 2 + y' ^ 2) ^ n)
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ h p.1 p.2) (x, y) ∧
      laplacian2D (fun x' y' _ ↦ h x' y') x y 0 + a * h x y = 0 := by
  dsimp only
  obtain ⟨ρ, θ, hρ, hx, hy⟩ := exists_polar_of_ne_zero hxy
  have hrt : Real.sqrt (x ^ 2 + y ^ 2) = ρ := by rw [← hx, ← hy, sqrt_sq_add_sq_polar hρ]
  have hreg : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ u (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) *
      ((C * (((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ^ n).re +
        D * (((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ^ n).im) /
        Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ^ n)) (x, y) :=
    ((hrt ▸ (hu ρ hρ).1).comp (x, y) (contDiffAt_sqrt_normSq hxy)).mul
      (cartesian_ang_contDiffAt n C D hxy)
  refine ⟨hreg, ?_⟩
  let H : ℝ → ℝ → ℝ := fun x' y' ↦ u (Real.sqrt (x' ^ 2 + y' ^ 2)) *
    ((C * (((x' : ℂ) + (y' : ℂ) * Complex.I) ^ n).re +
      D * (((x' : ℂ) + (y' : ℂ) * Complex.I) ^ n).im) / Real.sqrt (x' ^ 2 + y' ^ 2) ^ n)
  let Θ : ℝ → ℝ := fun θ' ↦ C * Real.cos (n * θ') + D * Real.sin (n * θ')
  have hreg' : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ H p.1 p.2) (ρ * Real.cos θ, ρ * Real.sin θ) := by
    rwa [hx, hy]
  have hlap := laplacian2D_polar (t := 0) (fun x' y' _ ↦ H x' y') hρ.ne' hreg'
  have hpolar_eq : ∀ {r θ' : ℝ}, 0 < r →
      H (r * Real.cos θ') (r * Real.sin θ') = u r * Θ θ' := fun {r θ'} hr ↦ by
    dsimp only [H, Θ]
    rw [cartesian_polar_ang_eq n C D hr, sqrt_sq_add_sq_polar hr]
  have hrad_ev : (fun ρ' ↦ H (ρ' * Real.cos θ) (ρ' * Real.sin θ)) =ᶠ[𝓝 ρ]
      fun ρ' ↦ u ρ' * Θ θ :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hρ) fun ρ' hρ' ↦ hpolar_eq hρ'
  have hrad_eq : radialOp (fun ρ' ↦ H (ρ' * Real.cos θ) (ρ' * Real.sin θ)) ρ =
      radialOp (fun ρ' ↦ u ρ' * Θ θ) ρ := by
    rw [radialOp_apply, radialOp_apply]
    have hdev : (fun r ↦ r * deriv (fun ρ' ↦ H (ρ' * Real.cos θ) (ρ' * Real.sin θ)) r) =ᶠ[𝓝 ρ]
        fun r ↦ r * deriv (fun ρ' ↦ u ρ' * Θ θ) r :=
      (hrad_ev.eventually_nhds).mono fun r hr ↦ congrArg (r * ·) (Filter.EventuallyEq.deriv_eq hr)
    rw [hdev.deriv_eq]
  have hpdy_eq : pdy (pdy (fun ρ' θ' _ ↦ H (ρ' * Real.cos θ') (ρ' * Real.sin θ'))) ρ θ 0 =
      pdy (pdy (fun ρ' θ' _ ↦ u ρ' * Θ θ')) ρ θ 0 := by
    rw [pdy_apply, pdy_apply]
    congr 1; ext θ'; rw [pdy_apply, pdy_apply]; congr 1; ext θ''; exact hpolar_eq hρ
  rw [← hx, ← hy, ← hlap, hrad_eq, hpdy_eq]
  change radialOp (fun ρ' ↦ u ρ' * Θ θ) ρ +
      ρ⁻¹ ^ 2 * pdy (pdy (fun ρ' θ' _ ↦ u ρ' * Θ θ')) ρ θ 0 +
      a * H (ρ * Real.cos θ) (ρ * Real.sin θ) = 0
  rw [hpolar_eq hρ]
  exact helmholtz_polar_of_ode n a C D hρ (hu ρ hρ).1 (hu ρ hρ).2

end Helpers

section Section34

/-- Equations `(eq05*)–(eq05**)` (domain form): `r(x, y, t) = r₀(x, y)`, `φ(x, y, t) = C₁ t + C₂`
reduces `SolvesCartesianPolarSystemOn` to `Δ h - C₁ r₀ + r₀ g(r₀) = 0`, `h = r₀ f(r₀)`. -/
theorem stationarySoliton2D_solvesCartesianPolarSystemOn_iff (f g : ℝ → ℝ)
    (Ω : Set (ℝ × ℝ × ℝ)) (r₀ : ℝ → ℝ → ℝ) (C₁ C₂ : ℝ)
    (hh_x : ∀ x y t, (x, y, t) ∈ Ω → ContDiffAt ℝ 2 (fun x' ↦ r₀ x' y * f (r₀ x' y)) x)
    (hh_y : ∀ x y t, (x, y, t) ∈ Ω → ContDiffAt ℝ 2 (fun y' ↦ r₀ x y' * f (r₀ x y')) y) :
    SolvesCartesianPolarSystemOn f g Ω (fun x y _ ↦ r₀ x y) (fun _ _ t ↦ C₁ * t + C₂) ↔
      ∀ x y t, (x, y, t) ∈ Ω →
        laplacian2D (fun x' y' _ ↦ r₀ x' y' * f (r₀ x' y')) x y 0 -
          C₁ * r₀ x y + r₀ x y * g (r₀ x y) = 0 := by
  rw [timePeriodic_polarSystemOn_iff f g Ω r₀ (fun _ _ ↦ C₂) C₁ hh_x hh_y
    (fun _ _ _ _ ↦ contDiffAt_const) (fun _ _ _ _ ↦ contDiffAt_const)]
  simp only [pdx_const, pdy_const, laplacian2D_const]
  exact ⟨fun H x y t h ↦ by linarith [(H x y t h).1],
    fun H x y t h ↦ ⟨by linarith [H x y t h], by ring⟩⟩

/-- Global version of `(eq05*)–(eq05**)` on `ℝ³`. -/
theorem stationarySoliton2D_solvesCartesianPolarSystem_iff (f g : ℝ → ℝ)
    (r₀ : ℝ → ℝ → ℝ) (C₁ C₂ : ℝ)
    (hh_x : ∀ y, ContDiff ℝ 2 (fun x' ↦ r₀ x' y * f (r₀ x' y)))
    (hh_y : ∀ x, ContDiff ℝ 2 (fun y' ↦ r₀ x y' * f (r₀ x y'))) :
    SolvesCartesianPolarSystem f g (fun x y _ ↦ r₀ x y) (fun _ _ t ↦ C₁ * t + C₂) ↔
      ∀ x y, laplacian2D (fun x' y' _ ↦ r₀ x' y' * f (r₀ x' y')) x y 0 -
        C₁ * r₀ x y + r₀ x y * g (r₀ x y) = 0 := by
  rw [solvesCartesianPolarSystem_iff_on_univ,
    stationarySoliton2D_solvesCartesianPolarSystemOn_iff f g Set.univ r₀ C₁ C₂
      (fun _ y _ _ ↦ (hh_x y).contDiffAt) (fun x _ _ _ ↦ (hh_y x).contDiffAt)]
  exact ⟨fun h x y ↦ h x y 0 (Set.mem_univ _), fun h x y _ _ ↦ h x y⟩

/-- Complex NLSE `(eq00b)` solution from a `C^2` solution of `(eq05**)` (`0 ≤ r₀`) on open `U`. -/
theorem stationarySoliton2D_solvesNLSE2DOn_of_pde {f g : ℝ → ℝ} {U : Set (ℝ × ℝ)}
    {r₀ : ℝ → ℝ → ℝ} {C₁ C₂ : ℝ} (hU : IsOpen U) (hr_nonneg : ∀ x y, (x, y) ∈ U → 0 ≤ r₀ x y)
    (hh_x : ∀ x y, (x, y) ∈ U →
      ContDiffOn ℝ 2 (fun x' ↦ r₀ x' y * f (r₀ x' y)) {x' | (x', y) ∈ U})
    (hh_y : ∀ x y, (x, y) ∈ U →
      ContDiffOn ℝ 2 (fun y' ↦ r₀ x y' * f (r₀ x y')) {y' | (x, y') ∈ U})
    (hpde : ∀ x y, (x, y) ∈ U →
      laplacian2D (fun x' y' _ ↦ r₀ x' y' * f (r₀ x' y')) x y 0 -
        C₁ * r₀ x y + r₀ x y * g (r₀ x y) = 0) :
    SolvesNLSE2DOn f g {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ∈ U}
      (polarWave (fun x y _ ↦ r₀ x y) (fun _ _ t ↦ C₁ * t + C₂)) :=
  timePeriodic_nlseOn_of_system hU hr_nonneg hh_x hh_y
    (fun _ _ _ ↦ contDiffOn_const) (fun _ _ _ ↦ contDiffOn_const)
    ((stationarySoliton2D_solvesCartesianPolarSystemOn_iff f g _ r₀ C₁ C₂
      (fun x y _ hxy ↦ (hh_x x y hxy x hxy).contDiffAt
        ((hU.preimage (continuous_id.prodMk continuous_const)).mem_nhds hxy))
      (fun x y _ hxy ↦ (hh_y x y hxy y hxy).contDiffAt
        ((hU.preimage (continuous_const.prodMk continuous_id)).mem_nhds hxy))).mpr
      fun x y _ hxy ↦ hpde x y hxy)

/-- Global version of `stationarySoliton2D_solvesNLSE2DOn_of_pde` on `ℝ³`. -/
theorem stationarySoliton2D_solvesNLSE2D_of_pde {f g : ℝ → ℝ} {r₀ : ℝ → ℝ → ℝ} {C₁ C₂ : ℝ}
    (hr_nonneg : ∀ x y, 0 ≤ r₀ x y)
    (hh_x : ∀ y, ContDiff ℝ 2 (fun x' ↦ r₀ x' y * f (r₀ x' y)))
    (hh_y : ∀ x, ContDiff ℝ 2 (fun y' ↦ r₀ x y' * f (r₀ x y')))
    (hpde : ∀ x y, laplacian2D (fun x' y' _ ↦ r₀ x' y' * f (r₀ x' y')) x y 0 -
      C₁ * r₀ x y + r₀ x y * g (r₀ x y) = 0) :
    SolvesNLSE2D f g (polarWave (fun x y _ ↦ r₀ x y) (fun _ _ t ↦ C₁ * t + C₂)) := by
  rw [solvesNLSE2D_iff_on_univ]
  simpa using stationarySoliton2D_solvesNLSE2DOn_of_pde isOpen_univ (fun x y _ ↦ hr_nonneg x y)
    (fun _ y _ ↦ (hh_x y).contDiffOn) (fun x _ _ ↦ (hh_y x).contDiffOn) (fun x y _ ↦ hpde x y)

/-- Example 6 (`(eq94**)–(eq95**)`): `g(r) = a f(r) + b`, `C₁ = b` reduces `(eq05**)` to
`Δ h + a h = 0`. -/
theorem example6_helmholtz_reduction_iff (f : ℝ → ℝ) (r₀ : ℝ → ℝ → ℝ) (a b x y : ℝ) :
    let h := fun x' y' ↦ r₀ x' y' * f (r₀ x' y')
    (laplacian2D (fun x' y' _ ↦ h x' y') x y 0 - b * r₀ x y + r₀ x y * (a * f (r₀ x y) + b) = 0) ↔
      (laplacian2D (fun x' y' _ ↦ h x' y') x y 0 + a * h x y = 0) := by
  dsimp only; constructor <;> intro h_eq <;> linarith

/-- Any `C^2` solution `h` of `(eq95**)` with `r₀ f(r₀) = h` (`0 ≤ r₀`) solves `(eq94**)`. -/
theorem example6_solvesNLSE2DOn_of_helmholtz {f : ℝ → ℝ} {U : Set (ℝ × ℝ)}
    {r₀ h : ℝ → ℝ → ℝ} {a b C₂ : ℝ} (hU : IsOpen U) (hr_nonneg : ∀ x y, (x, y) ∈ U → 0 ≤ r₀ x y)
    (hr_eq : ∀ x y, (x, y) ∈ U → r₀ x y * f (r₀ x y) = h x y)
    (hh_x : ∀ x y, (x, y) ∈ U → ContDiffOn ℝ 2 (fun x' ↦ h x' y) {x' | (x', y) ∈ U})
    (hh_y : ∀ x y, (x, y) ∈ U → ContDiffOn ℝ 2 (fun y' ↦ h x y') {y' | (x, y') ∈ U})
    (hhelm : ∀ x y, (x, y) ∈ U → laplacian2D (fun x' y' _ ↦ h x' y') x y 0 + a * h x y = 0) :
    SolvesNLSE2DOn f (fun r ↦ a * f r + b) {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ∈ U}
      (polarWave (fun x y _ ↦ r₀ x y) (fun _ _ t ↦ b * t + C₂)) := by
  refine stationarySoliton2D_solvesNLSE2DOn_of_pde hU hr_nonneg
    (fun x y hxy ↦ (hh_x x y hxy).congr fun x' hx' ↦ hr_eq x' y hx')
    (fun x y hxy ↦ (hh_y x y hxy).congr fun y' hy' ↦ hr_eq x y' hy') fun x y hxy ↦ ?_
  have hlap_eq : laplacian2D (fun x' y' _ ↦ r₀ x' y' * f (r₀ x' y')) x y 0 =
      laplacian2D (fun x' y' _ ↦ h x' y') x y 0 := by
    simp only [laplacian2D_apply, pdx_apply, pdy_apply]
    rw [second_deriv_eqOn_of_eqOn (hU.preimage (continuous_id.prodMk continuous_const))
        (fun x' hx' ↦ hr_eq x' y hx') hxy,
      second_deriv_eqOn_of_eqOn (hU.preimage (continuous_const.prodMk continuous_id))
        (fun y' hy' ↦ hr_eq x y' hy') hxy]
  rw [hlap_eq]; linear_combination hhelm x y hxy + a * hr_eq x y hxy

/-- Global version of `example6_solvesNLSE2DOn_of_helmholtz` on `ℝ³`. -/
theorem example6_solvesNLSE2D_of_helmholtz {f : ℝ → ℝ} {r₀ h : ℝ → ℝ → ℝ} {a b C₂ : ℝ}
    (hr_nonneg : ∀ x y, 0 ≤ r₀ x y) (hr_eq : ∀ x y, r₀ x y * f (r₀ x y) = h x y)
    (hh_x : ∀ y, ContDiff ℝ 2 (fun x' ↦ h x' y)) (hh_y : ∀ x, ContDiff ℝ 2 (fun y' ↦ h x y'))
    (hhelm : ∀ x y, laplacian2D (fun x' y' _ ↦ h x' y') x y 0 + a * h x y = 0) :
    SolvesNLSE2D f (fun r ↦ a * f r + b)
      (polarWave (fun x y _ ↦ r₀ x y) (fun _ _ t ↦ b * t + C₂)) := by
  rw [solvesNLSE2D_iff_on_univ]
  simpa using example6_solvesNLSE2DOn_of_helmholtz isOpen_univ (fun x y _ ↦ hr_nonneg x y)
    (fun x y _ ↦ hr_eq x y) (fun _ y _ ↦ (hh_x y).contDiffOn) (fun x _ _ ↦ (hh_y x).contDiffOn)
    (fun x y _ ↦ hhelm x y)

/-- Explicit trigonometric Helmholtz family in Example 6 (`a = μ₁² + μ₂²`). -/
theorem example6_helmholtz_trigTrig (A₁ B₁ A₂ B₂ μ₁ μ₂ x y : ℝ) :
    let h₁ : ℝ → ℝ → ℝ := fun x' y' ↦
      (A₁ * Real.cos (μ₁ * x') + B₁ * Real.sin (μ₁ * x')) *
        (A₂ * Real.cos (μ₂ * y') + B₂ * Real.sin (μ₂ * y'))
    laplacian2D (fun x' y' _ ↦ h₁ x' y') x y 0 + (μ₁ ^ 2 + μ₂ ^ 2) * h₁ x y = 0 := by
  have hu := trig_combo_second_deriv A₁ B₁ μ₁ x
  have hv := trig_combo_second_deriv A₂ B₂ μ₂ y
  dsimp only at hu hv ⊢; rw [laplacian2D_sep_eigen hu.1 hu.2.2 hv.1 hv.2.2]; ring

/-- Explicit trigonometric-hyperbolic Helmholtz family in Example 6 (`a = μ₁² - μ₂²`). -/
theorem example6_helmholtz_trigHyp (A₁ B₁ A₂ B₂ μ₁ μ₂ x y : ℝ) :
    let h₂ : ℝ → ℝ → ℝ := fun x' y' ↦
      (A₁ * Real.cos (μ₁ * x') + B₁ * Real.sin (μ₁ * x')) *
        (A₂ * Real.cosh (μ₂ * y') + B₂ * Real.sinh (μ₂ * y'))
    laplacian2D (fun x' y' _ ↦ h₂ x' y') x y 0 + (μ₁ ^ 2 - μ₂ ^ 2) * h₂ x y = 0 := by
  have hu := trig_combo_second_deriv A₁ B₁ μ₁ x
  have hv := hyp_combo_second_deriv A₂ B₂ μ₂ y
  dsimp only at hu hv ⊢; rw [laplacian2D_sep_eigen hu.1 hu.2.2 hv.1 hv.2]; ring

/-- Explicit hyperbolic-hyperbolic Helmholtz family in Example 6 (`a = -μ₁² - μ₂²`). -/
theorem example6_helmholtz_hypHyp (A₁ B₁ A₂ B₂ μ₁ μ₂ x y : ℝ) :
    let h₃ : ℝ → ℝ → ℝ := fun x' y' ↦
      (A₁ * Real.cosh (μ₁ * x') + B₁ * Real.sinh (μ₁ * x')) *
        (A₂ * Real.cosh (μ₂ * y') + B₂ * Real.sinh (μ₂ * y'))
    laplacian2D (fun x' y' _ ↦ h₃ x' y') x y 0 + (-μ₁ ^ 2 - μ₂ ^ 2) * h₃ x y = 0 := by
  have hu := hyp_combo_second_deriv A₁ B₁ μ₁ x
  have hv := hyp_combo_second_deriv A₂ B₂ μ₂ y
  dsimp only at hu hv ⊢; rw [laplacian2D_sep_eigen hu.1 hu.2 hv.1 hv.2]; ring

/-- Example 6 NLSE solution generated by the trig-trig Helmholtz family on an open set `U`. -/
theorem example6_trigTrig_solvesNLSE2DOn {f : ℝ → ℝ} {U : Set (ℝ × ℝ)} {r₀ : ℝ → ℝ → ℝ}
    (A₁ B₁ A₂ B₂ μ₁ μ₂ b C₂ : ℝ) (hU : IsOpen U) (hr_nonneg : ∀ x y, (x, y) ∈ U → 0 ≤ r₀ x y)
    (hr_eq : ∀ x y, (x, y) ∈ U → r₀ x y * f (r₀ x y) =
      (A₁ * Real.cos (μ₁ * x) + B₁ * Real.sin (μ₁ * x)) *
        (A₂ * Real.cos (μ₂ * y) + B₂ * Real.sin (μ₂ * y))) :
    SolvesNLSE2DOn f (fun r ↦ (μ₁ ^ 2 + μ₂ ^ 2) * f r + b) {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ∈ U}
      (polarWave (fun x y _ ↦ r₀ x y) (fun _ _ t ↦ b * t + C₂)) :=
  example6_solvesNLSE2DOn_of_helmholtz hU hr_nonneg hr_eq
    (fun _ _ _ ↦ ((contDiff_trigCombo A₁ B₁ μ₁).mul contDiff_const).contDiffOn)
    (fun _ _ _ ↦ (contDiff_const.mul (contDiff_trigCombo A₂ B₂ μ₂)).contDiffOn)
    (fun x y _ ↦ example6_helmholtz_trigTrig A₁ B₁ A₂ B₂ μ₁ μ₂ x y)

/-- Global version of `example6_trigTrig_solvesNLSE2DOn` on `ℝ³`. -/
theorem example6_trigTrig_solvesNLSE2D {f : ℝ → ℝ} {r₀ : ℝ → ℝ → ℝ}
    (A₁ B₁ A₂ B₂ μ₁ μ₂ b C₂ : ℝ) (hr_nonneg : ∀ x y, 0 ≤ r₀ x y)
    (hr_eq : ∀ x y, r₀ x y * f (r₀ x y) =
      (A₁ * Real.cos (μ₁ * x) + B₁ * Real.sin (μ₁ * x)) *
        (A₂ * Real.cos (μ₂ * y) + B₂ * Real.sin (μ₂ * y))) :
    SolvesNLSE2D f (fun r ↦ (μ₁ ^ 2 + μ₂ ^ 2) * f r + b)
      (polarWave (fun x y _ ↦ r₀ x y) (fun _ _ t ↦ b * t + C₂)) := by
  rw [solvesNLSE2D_iff_on_univ]
  simpa using example6_trigTrig_solvesNLSE2DOn A₁ B₁ A₂ B₂ μ₁ μ₂ b C₂ isOpen_univ
    (fun x y _ ↦ hr_nonneg x y) (fun x y _ ↦ hr_eq x y)

/-- Example 6 NLSE solution generated by the trig-hyperbolic Helmholtz family on open `U`. -/
theorem example6_trigHyp_solvesNLSE2DOn {f : ℝ → ℝ} {U : Set (ℝ × ℝ)} {r₀ : ℝ → ℝ → ℝ}
    (A₁ B₁ A₂ B₂ μ₁ μ₂ b C₂ : ℝ) (hU : IsOpen U) (hr_nonneg : ∀ x y, (x, y) ∈ U → 0 ≤ r₀ x y)
    (hr_eq : ∀ x y, (x, y) ∈ U → r₀ x y * f (r₀ x y) =
      (A₁ * Real.cos (μ₁ * x) + B₁ * Real.sin (μ₁ * x)) *
        (A₂ * Real.cosh (μ₂ * y) + B₂ * Real.sinh (μ₂ * y))) :
    SolvesNLSE2DOn f (fun r ↦ (μ₁ ^ 2 - μ₂ ^ 2) * f r + b) {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ∈ U}
      (polarWave (fun x y _ ↦ r₀ x y) (fun _ _ t ↦ b * t + C₂)) :=
  example6_solvesNLSE2DOn_of_helmholtz hU hr_nonneg hr_eq
    (fun _ _ _ ↦ ((contDiff_trigCombo A₁ B₁ μ₁).mul contDiff_const).contDiffOn)
    (fun _ _ _ ↦ (contDiff_const.mul (contDiff_hypCombo A₂ B₂ μ₂)).contDiffOn)
    (fun x y _ ↦ example6_helmholtz_trigHyp A₁ B₁ A₂ B₂ μ₁ μ₂ x y)

/-- Global version of `example6_trigHyp_solvesNLSE2DOn` on `ℝ³`. -/
theorem example6_trigHyp_solvesNLSE2D {f : ℝ → ℝ} {r₀ : ℝ → ℝ → ℝ}
    (A₁ B₁ A₂ B₂ μ₁ μ₂ b C₂ : ℝ) (hr_nonneg : ∀ x y, 0 ≤ r₀ x y)
    (hr_eq : ∀ x y, r₀ x y * f (r₀ x y) =
      (A₁ * Real.cos (μ₁ * x) + B₁ * Real.sin (μ₁ * x)) *
        (A₂ * Real.cosh (μ₂ * y) + B₂ * Real.sinh (μ₂ * y))) :
    SolvesNLSE2D f (fun r ↦ (μ₁ ^ 2 - μ₂ ^ 2) * f r + b)
      (polarWave (fun x y _ ↦ r₀ x y) (fun _ _ t ↦ b * t + C₂)) := by
  rw [solvesNLSE2D_iff_on_univ]
  simpa using example6_trigHyp_solvesNLSE2DOn A₁ B₁ A₂ B₂ μ₁ μ₂ b C₂ isOpen_univ
    (fun x y _ ↦ hr_nonneg x y) (fun x y _ ↦ hr_eq x y)

/-- Example 6 NLSE solution generated by the hyperbolic-hyperbolic Helmholtz family on open `U`. -/
theorem example6_hypHyp_solvesNLSE2DOn {f : ℝ → ℝ} {U : Set (ℝ × ℝ)} {r₀ : ℝ → ℝ → ℝ}
    (A₁ B₁ A₂ B₂ μ₁ μ₂ b C₂ : ℝ) (hU : IsOpen U) (hr_nonneg : ∀ x y, (x, y) ∈ U → 0 ≤ r₀ x y)
    (hr_eq : ∀ x y, (x, y) ∈ U → r₀ x y * f (r₀ x y) =
      (A₁ * Real.cosh (μ₁ * x) + B₁ * Real.sinh (μ₁ * x)) *
        (A₂ * Real.cosh (μ₂ * y) + B₂ * Real.sinh (μ₂ * y))) :
    SolvesNLSE2DOn f (fun r ↦ (-μ₁ ^ 2 - μ₂ ^ 2) * f r + b) {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ∈ U}
      (polarWave (fun x y _ ↦ r₀ x y) (fun _ _ t ↦ b * t + C₂)) :=
  example6_solvesNLSE2DOn_of_helmholtz hU hr_nonneg hr_eq
    (fun _ _ _ ↦ ((contDiff_hypCombo A₁ B₁ μ₁).mul contDiff_const).contDiffOn)
    (fun _ _ _ ↦ (contDiff_const.mul (contDiff_hypCombo A₂ B₂ μ₂)).contDiffOn)
    (fun x y _ ↦ example6_helmholtz_hypHyp A₁ B₁ A₂ B₂ μ₁ μ₂ x y)

/-- Global version of `example6_hypHyp_solvesNLSE2DOn` on `ℝ³`. -/
theorem example6_hypHyp_solvesNLSE2D {f : ℝ → ℝ} {r₀ : ℝ → ℝ → ℝ}
    (A₁ B₁ A₂ B₂ μ₁ μ₂ b C₂ : ℝ) (hr_nonneg : ∀ x y, 0 ≤ r₀ x y)
    (hr_eq : ∀ x y, r₀ x y * f (r₀ x y) =
      (A₁ * Real.cosh (μ₁ * x) + B₁ * Real.sinh (μ₁ * x)) *
        (A₂ * Real.cosh (μ₂ * y) + B₂ * Real.sinh (μ₂ * y))) :
    SolvesNLSE2D f (fun r ↦ (-μ₁ ^ 2 - μ₂ ^ 2) * f r + b)
      (polarWave (fun x y _ ↦ r₀ x y) (fun _ _ t ↦ b * t + C₂)) := by
  rw [solvesNLSE2D_iff_on_univ]
  simpa using example6_hypHyp_solvesNLSE2DOn A₁ B₁ A₂ B₂ μ₁ μ₂ b C₂ isOpen_univ
    (fun x y _ ↦ hr_nonneg x y) (fun x y _ ↦ hr_eq x y)

/-- Radially symmetric Helmholtz Bessel solution in Example 6 (`a > 0`):
`h(x, y) = A J₀(√a √(x² + y²)) + B Y₀(√a √(x² + y²))` is `C^2` and satisfies `Δ h + a h = 0`
for all `(x, y) ≠ (0, 0)`. -/
theorem example6_helmholtz_radial_pos {a : ℝ} (ha : 0 < a) (A B : ℝ) {x y : ℝ}
    (hxy : (x, y) ≠ (0, 0)) :
    let h : ℝ → ℝ → ℝ := fun x' y' ↦
      A * Real.besselJ 0 (Real.sqrt a * Real.sqrt (x' ^ 2 + y' ^ 2)) +
        B * Real.besselY 0 (Real.sqrt a * Real.sqrt (x' ^ 2 + y' ^ 2))
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ h p.1 p.2) (x, y) ∧
      laplacian2D (fun x' y' _ ↦ h x' y') x y 0 + a * h x y = 0 :=
  helmholtz_cartesian_radial_of_ode hxy fun ρ hρ ↦ by
    have hb := bessel_pos_ode (Real.sqrt_pos.mpr ha) 0 A B hρ
    rw [Real.sq_sqrt ha.le, zero_pow two_ne_zero, sub_zero] at hb
    exact hb

/-- Radially symmetric Helmholtz modified-Bessel solution in Example 6 (`a < 0`):
`h(x, y) = A I₀(√|a| √(x² + y²)) + B K₀(√|a| √(x² + y²))` is `C^2` and satisfies `Δ h + a h = 0`
for all `(x, y) ≠ (0, 0)`. -/
theorem example6_helmholtz_radial_neg {a : ℝ} (ha : a < 0) (A B : ℝ) {x y : ℝ}
    (hxy : (x, y) ≠ (0, 0)) :
    let h : ℝ → ℝ → ℝ := fun x' y' ↦
      A * Real.besselI 0 (Real.sqrt |a| * Real.sqrt (x' ^ 2 + y' ^ 2)) +
        B * Real.besselK 0 (Real.sqrt |a| * Real.sqrt (x' ^ 2 + y' ^ 2))
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ h p.1 p.2) (x, y) ∧
      laplacian2D (fun x' y' _ ↦ h x' y') x y 0 + a * h x y = 0 :=
  helmholtz_cartesian_radial_of_ode (a := a) hxy fun ρ hρ ↦ by
    have hb := bessel_neg_ode (Real.sqrt_pos.mpr (abs_pos.mpr ha.ne)) 0 A B hρ
    refine ⟨hb.1, ?_⟩
    have hsq : -(Real.sqrt |a| ^ 2) * ρ ^ 2 - (0 : ℝ) ^ 2 = a * ρ ^ 2 := by
      rw [Real.sq_sqrt (abs_nonneg a), abs_of_neg ha]; ring
    have h2 := hb.2
    rw [hsq] at h2
    exact h2

/-- Example 6 NLSE `(eq94**)` solution from the radially symmetric `J₀/Y₀` Helmholtz family
(`a > 0`) on any open punctured set `U`. -/
theorem example6_radial_pos_solvesNLSE2DOn {f : ℝ → ℝ} {U : Set (ℝ × ℝ)} {r₀ : ℝ → ℝ → ℝ}
    {a : ℝ} (ha : 0 < a) (b C₂ A B : ℝ) (hU : IsOpen U)
    (hU_ne : ∀ x y, (x, y) ∈ U → (x, y) ≠ (0, 0))
    (hr_nonneg : ∀ x y, (x, y) ∈ U → 0 ≤ r₀ x y)
    (hr_eq : ∀ x y, (x, y) ∈ U → r₀ x y * f (r₀ x y) =
      A * Real.besselJ 0 (Real.sqrt a * Real.sqrt (x ^ 2 + y ^ 2)) +
        B * Real.besselY 0 (Real.sqrt a * Real.sqrt (x ^ 2 + y ^ 2))) :
    SolvesNLSE2DOn f (fun r ↦ a * f r + b) {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ∈ U}
      (polarWave (fun x y _ ↦ r₀ x y) (fun _ _ t ↦ b * t + C₂)) :=
  example6_solvesNLSE2DOn_of_helmholtz hU hr_nonneg hr_eq
    (fun _ y _ x' hx' ↦ ((example6_helmholtz_radial_pos ha A B (hU_ne x' y hx')).1.comp x'
      (contDiffAt_id.prodMk contDiffAt_const)).contDiffWithinAt)
    (fun x _ _ y' hy' ↦ ((example6_helmholtz_radial_pos ha A B (hU_ne x y' hy')).1.comp y'
      (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt)
    (fun x y hxy ↦ (example6_helmholtz_radial_pos ha A B (hU_ne x y hxy)).2)

/-- Example 6 NLSE `(eq94**)` solution from the radially symmetric `I₀/K₀` Helmholtz family
(`a < 0`) on any open punctured set `U`. -/
theorem example6_radial_neg_solvesNLSE2DOn {f : ℝ → ℝ} {U : Set (ℝ × ℝ)} {r₀ : ℝ → ℝ → ℝ}
    {a : ℝ} (ha : a < 0) (b C₂ A B : ℝ) (hU : IsOpen U)
    (hU_ne : ∀ x y, (x, y) ∈ U → (x, y) ≠ (0, 0))
    (hr_nonneg : ∀ x y, (x, y) ∈ U → 0 ≤ r₀ x y)
    (hr_eq : ∀ x y, (x, y) ∈ U → r₀ x y * f (r₀ x y) =
      A * Real.besselI 0 (Real.sqrt |a| * Real.sqrt (x ^ 2 + y ^ 2)) +
        B * Real.besselK 0 (Real.sqrt |a| * Real.sqrt (x ^ 2 + y ^ 2))) :
    SolvesNLSE2DOn f (fun r ↦ a * f r + b) {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ∈ U}
      (polarWave (fun x y _ ↦ r₀ x y) (fun _ _ t ↦ b * t + C₂)) :=
  example6_solvesNLSE2DOn_of_helmholtz hU hr_nonneg hr_eq
    (fun _ y _ x' hx' ↦ ((example6_helmholtz_radial_neg ha A B (hU_ne x' y hx')).1.comp x'
      (contDiffAt_id.prodMk contDiffAt_const)).contDiffWithinAt)
    (fun x _ _ y' hy' ↦ ((example6_helmholtz_radial_neg ha A B (hU_ne x y' hy')).1.comp y'
      (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt)
    (fun x y hxy ↦ (example6_helmholtz_radial_neg ha A B (hU_ne x y hxy)).2)

/-- Non-vacuous punctured-plane witness for Example 6 radial `I₀/K₀` solutions (`a < 0`,
`f ≡ 1`). -/
theorem example6_radial_neg_witness {a : ℝ} (ha : a < 0) (b C₂ : ℝ)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hsum : 0 < A + B) :
    let r₀ : ℝ → ℝ → ℝ := fun x y ↦
      A * Real.besselI 0 (Real.sqrt |a| * Real.sqrt (x ^ 2 + y ^ 2)) +
        B * Real.besselK 0 (Real.sqrt |a| * Real.sqrt (x ^ 2 + y ^ 2))
    (∀ x y : ℝ, (x, y) ≠ (0, 0) → 0 < r₀ x y) ∧
      SolvesNLSE2DStandardOn (fun _ ↦ a + b) {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ≠ (0, 0)}
        (polarWave (fun x y _ ↦ r₀ x y) (fun _ _ t ↦ b * t + C₂)) := by
  have hpos : ∀ x y : ℝ, (x, y) ≠ (0, 0) →
      0 < A * Real.besselI 0 (Real.sqrt |a| * Real.sqrt (x ^ 2 + y ^ 2)) +
        B * Real.besselK 0 (Real.sqrt |a| * Real.sqrt (x ^ 2 + y ^ 2)) := by
    intro x y hxy
    obtain ⟨ρ, θ, hρ, hx, hy⟩ := exists_polar_of_ne_zero hxy
    have hrt : Real.sqrt (x ^ 2 + y ^ 2) = ρ := by rw [← hx, ← hy, sqrt_sq_add_sq_polar hρ]
    have hI0 : 0 < Real.besselI 0 (Real.sqrt |a| * Real.sqrt (x ^ 2 + y ^ 2)) :=
      Real.besselI_zero_left_pos _
    have hK0 : 0 < Real.besselK 0 (Real.sqrt |a| * Real.sqrt (x ^ 2 + y ^ 2)) :=
      Real.besselK_pos 0 (mul_pos (Real.sqrt_pos.mpr (abs_pos.mpr ha.ne)) (hrt ▸ hρ))
    rcases lt_or_eq_of_le hA with h1 | rfl
    · exact add_pos_of_pos_of_nonneg (mul_pos h1 hI0) (mul_nonneg hB hK0.le)
    · rw [zero_add] at hsum; rw [zero_mul, zero_add]; exact mul_pos hsum hK0
  have hsol := example6_radial_neg_solvesNLSE2DOn (f := fun _ ↦ 1) ha b C₂ A B
    (U := {p : ℝ × ℝ | p ≠ (0, 0)}) isOpen_compl_singleton (fun _ _ hxy ↦ hxy)
    (fun x y hxy ↦ (hpos x y hxy).le) (fun _ _ _ ↦ mul_one _)
  refine ⟨hpos, ?_⟩
  rw [← solvesNLSE2DOn_one_iff]; simpa [one_mul] using hsol

/-- Polar 2D angular Helmholtz Bessel identity in Example 6 (`a = μ² > 0`, `n : ℕ`). -/
theorem example6_helmholtz_polar_pos (n : ℕ) {μ : ℝ} (hμ : 0 < μ) (A B C D : ℝ)
    {ρ θ : ℝ} (hρ : 0 < ρ) :
    let u : ℝ → ℝ := fun ρ' ↦ A * Real.besselJ n (μ * ρ') + B * Real.besselY n (μ * ρ')
    let Θ : ℝ → ℝ := fun θ' ↦ C * Real.cos (n * θ') + D * Real.sin (n * θ')
    let h : ℝ → ℝ → ℝ → ℝ := fun ρ' θ' _ ↦ u ρ' * Θ θ'
    radialOp (fun ρ' ↦ h ρ' θ 0) ρ + ρ⁻¹ ^ 2 * pdy (pdy h) ρ θ 0 + μ ^ 2 * h ρ θ 0 = 0 :=
  have hb := bessel_pos_ode hμ n A B hρ
  helmholtz_polar_of_ode n (μ ^ 2) C D hρ hb.1 hb.2

/-- Polar 2D angular Helmholtz modified-Bessel identity in Example 6 (`a = -μ² < 0`, `n : ℕ`). -/
theorem example6_helmholtz_polar_neg (n : ℕ) {μ : ℝ} (hμ : 0 < μ) (A B C D : ℝ)
    {ρ θ : ℝ} (hρ : 0 < ρ) :
    let u : ℝ → ℝ := fun ρ' ↦ A * Real.besselI n (μ * ρ') + B * Real.besselK n (μ * ρ')
    let Θ : ℝ → ℝ := fun θ' ↦ C * Real.cos (n * θ') + D * Real.sin (n * θ')
    let h : ℝ → ℝ → ℝ → ℝ := fun ρ' θ' _ ↦ u ρ' * Θ θ'
    radialOp (fun ρ' ↦ h ρ' θ 0) ρ + ρ⁻¹ ^ 2 * pdy (pdy h) ρ θ 0 + -(μ ^ 2) * h ρ θ 0 = 0 :=
  have hb := bessel_neg_ode hμ n A B hρ
  helmholtz_polar_of_ode n (-(μ ^ 2)) C D hρ hb.1 hb.2

/-- Punctured-plane Cartesian lift of the `J_n/Y_n` polar Helmholtz family (`a = μ² > 0`). -/
theorem example6_helmholtz_cartesian_polar_pos (n : ℕ) {μ : ℝ} (hμ : 0 < μ) (A B C D : ℝ)
    {x y : ℝ} (hxy : (x, y) ≠ (0, 0)) :
    let h : ℝ → ℝ → ℝ := fun x' y' ↦
      (A * Real.besselJ n (μ * Real.sqrt (x' ^ 2 + y' ^ 2)) +
        B * Real.besselY n (μ * Real.sqrt (x' ^ 2 + y' ^ 2))) *
        ((C * (((x' : ℂ) + (y' : ℂ) * Complex.I) ^ n).re +
          D * (((x' : ℂ) + (y' : ℂ) * Complex.I) ^ n).im) /
          Real.sqrt (x' ^ 2 + y' ^ 2) ^ n)
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ h p.1 p.2) (x, y) ∧
      laplacian2D (fun x' y' _ ↦ h x' y') x y 0 + μ ^ 2 * h x y = 0 :=
  helmholtz_cartesian_polar_of_ode n (μ ^ 2) C D hxy fun _ hρ ↦ bessel_pos_ode hμ n A B hρ

/-- Punctured-plane Cartesian lift of the `I_n/K_n` polar Helmholtz family (`a = -μ² < 0`). -/
theorem example6_helmholtz_cartesian_polar_neg (n : ℕ) {μ : ℝ} (hμ : 0 < μ) (A B C D : ℝ)
    {x y : ℝ} (hxy : (x, y) ≠ (0, 0)) :
    let h : ℝ → ℝ → ℝ := fun x' y' ↦
      (A * Real.besselI n (μ * Real.sqrt (x' ^ 2 + y' ^ 2)) +
        B * Real.besselK n (μ * Real.sqrt (x' ^ 2 + y' ^ 2))) *
        ((C * (((x' : ℂ) + (y' : ℂ) * Complex.I) ^ n).re +
          D * (((x' : ℂ) + (y' : ℂ) * Complex.I) ^ n).im) /
          Real.sqrt (x' ^ 2 + y' ^ 2) ^ n)
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ h p.1 p.2) (x, y) ∧
      laplacian2D (fun x' y' _ ↦ h x' y') x y 0 + -(μ ^ 2) * h x y = 0 :=
  helmholtz_cartesian_polar_of_ode n (-(μ ^ 2)) C D hxy fun _ hρ ↦ bessel_neg_ode hμ n A B hρ

/-- Example 6 NLSE `(eq94**)` solution from the Cartesian lift of the polar `J_n/Y_n` family
(`a = μ² > 0`) on any open punctured set `U`. -/
theorem example6_polar_pos_solvesNLSE2DOn {f : ℝ → ℝ} {U : Set (ℝ × ℝ)} {r₀ : ℝ → ℝ → ℝ}
    (n : ℕ) {μ : ℝ} (hμ : 0 < μ) (b C₂ A B C D : ℝ) (hU : IsOpen U)
    (hU_ne : ∀ x y, (x, y) ∈ U → (x, y) ≠ (0, 0))
    (hr_nonneg : ∀ x y, (x, y) ∈ U → 0 ≤ r₀ x y)
    (hr_eq : ∀ x y, (x, y) ∈ U → r₀ x y * f (r₀ x y) =
      (A * Real.besselJ n (μ * Real.sqrt (x ^ 2 + y ^ 2)) +
        B * Real.besselY n (μ * Real.sqrt (x ^ 2 + y ^ 2))) *
        ((C * (((x : ℂ) + (y : ℂ) * Complex.I) ^ n).re +
          D * (((x : ℂ) + (y : ℂ) * Complex.I) ^ n).im) /
          Real.sqrt (x ^ 2 + y ^ 2) ^ n)) :
    SolvesNLSE2DOn f (fun r ↦ μ ^ 2 * f r + b) {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ∈ U}
      (polarWave (fun x y _ ↦ r₀ x y) (fun _ _ t ↦ b * t + C₂)) :=
  example6_solvesNLSE2DOn_of_helmholtz hU hr_nonneg hr_eq
    (fun _ y _ x' hx' ↦
      ((example6_helmholtz_cartesian_polar_pos n hμ A B C D (hU_ne x' y hx')).1.comp x'
        (contDiffAt_id.prodMk contDiffAt_const)).contDiffWithinAt)
    (fun x _ _ y' hy' ↦
      ((example6_helmholtz_cartesian_polar_pos n hμ A B C D (hU_ne x y' hy')).1.comp y'
        (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt)
    (fun x y hxy ↦ (example6_helmholtz_cartesian_polar_pos n hμ A B C D (hU_ne x y hxy)).2)

/-- Example 6 NLSE `(eq94**)` solution from the Cartesian lift of the polar `I_n/K_n` family
(`a = -μ² < 0`) on any open punctured set `U`. -/
theorem example6_polar_neg_solvesNLSE2DOn {f : ℝ → ℝ} {U : Set (ℝ × ℝ)} {r₀ : ℝ → ℝ → ℝ}
    (n : ℕ) {μ : ℝ} (hμ : 0 < μ) (b C₂ A B C D : ℝ) (hU : IsOpen U)
    (hU_ne : ∀ x y, (x, y) ∈ U → (x, y) ≠ (0, 0))
    (hr_nonneg : ∀ x y, (x, y) ∈ U → 0 ≤ r₀ x y)
    (hr_eq : ∀ x y, (x, y) ∈ U → r₀ x y * f (r₀ x y) =
      (A * Real.besselI n (μ * Real.sqrt (x ^ 2 + y ^ 2)) +
        B * Real.besselK n (μ * Real.sqrt (x ^ 2 + y ^ 2))) *
        ((C * (((x : ℂ) + (y : ℂ) * Complex.I) ^ n).re +
          D * (((x : ℂ) + (y : ℂ) * Complex.I) ^ n).im) /
          Real.sqrt (x ^ 2 + y ^ 2) ^ n)) :
    SolvesNLSE2DOn f (fun r ↦ -(μ ^ 2) * f r + b) {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ∈ U}
      (polarWave (fun x y _ ↦ r₀ x y) (fun _ _ t ↦ b * t + C₂)) :=
  example6_solvesNLSE2DOn_of_helmholtz hU hr_nonneg hr_eq
    (fun _ y _ x' hx' ↦
      ((example6_helmholtz_cartesian_polar_neg n hμ A B C D (hU_ne x' y hx')).1.comp x'
        (contDiffAt_id.prodMk contDiffAt_const)).contDiffWithinAt)
    (fun x _ _ y' hy' ↦
      ((example6_helmholtz_cartesian_polar_neg n hμ A B C D (hU_ne x y' hy')).1.comp y'
        (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt)
    (fun x y hxy ↦ (example6_helmholtz_cartesian_polar_neg n hμ A B C D (hU_ne x y hxy)).2)

/-- Non-vacuous witness for Example 6 polar angular solutions on the open right half-plane
`{p | 0 < p.1}` (`n = 1, μ = 1, A = 0, B = 1, C = 1, D = 0, f ≡ 1`). -/
theorem example6_polar_neg_witness (b C₂ : ℝ) :
    let r₀ : ℝ → ℝ → ℝ := fun x y ↦
      Real.besselK 1 (Real.sqrt (x ^ 2 + y ^ 2)) * (x / Real.sqrt (x ^ 2 + y ^ 2))
    (∀ x y : ℝ, 0 < x → 0 < r₀ x y) ∧
      SolvesNLSE2DStandardOn (fun _ ↦ -1 + b) {p : ℝ × ℝ × ℝ | 0 < p.1}
        (polarWave (fun x y _ ↦ r₀ x y) (fun _ _ t ↦ b * t + C₂)) := by
  have hpos : ∀ x y : ℝ, 0 < x →
      0 < Real.besselK 1 (Real.sqrt (x ^ 2 + y ^ 2)) * (x / Real.sqrt (x ^ 2 + y ^ 2)) := by
    intro x y hx
    have hrt : 0 < Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
    exact mul_pos (Real.besselK_pos 1 hrt) (div_pos hx hrt)
  have hsol := example6_polar_neg_solvesNLSE2DOn (f := fun _ ↦ 1) 1 one_pos b C₂ 0 1 1 0
    (U := {p : ℝ × ℝ | 0 < p.1}) (isOpen_lt continuous_const continuous_fst)
    (fun _ _ (hx : 0 < _) h0 ↦ hx.ne' (Prod.ext_iff.mp h0).1)
    (fun x y hx ↦ (hpos x y hx).le) (fun _ _ _ ↦ by simp)
  refine ⟨hpos, ?_⟩
  rw [← solvesNLSE2DOn_one_iff]; simpa [one_mul] using hsol

/-- Spatial traveling-wave Laplacian `(nn01)–(nn02)`: `Δ[h(A x + B y)] = (A² + B²) h''`. -/
theorem travelingProfile2D_laplacian {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (A B x y : ℝ) :
    laplacian2D (fun x' y' _ ↦ h (A * x' + B * y')) x y 0 =
      (A ^ 2 + B ^ 2) * deriv (deriv h) (A * x + B * y) := by
  have hh1 : ∀ z, HasDerivAt h (deriv h z) z :=
    fun z ↦ (hh.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hh2 : ∀ z, HasDerivAt (deriv h) (deriv (deriv h) z) z :=
    fun z ↦ (contDiffOn_open_hasDerivAt_second isOpen_univ hh.contDiffOn (Set.mem_univ z)).2
  have hl : ∀ y', HasDerivAt (fun s ↦ A * x + B * s) B y' :=
    fun y' ↦ by simpa using (hasDerivAt_const y' (A * x)).fun_add (hasDerivAt_mul_const B y')
  have hpdx : (fun x' ↦ pdx (fun x'' y' _ ↦ h (A * x'' + B * y')) x' y 0) =
      fun x' ↦ A * deriv h (A * x' + B * y) := funext fun x' ↦ by
    rw [pdx_apply]
    simpa [Function.comp_def, mul_comm] using
      ((hh1 _).comp x' (hasDerivAt_affine A (B * y) x')).deriv
  have hpdy : (fun y' ↦ pdy (fun x' y'' _ ↦ h (A * x' + B * y'')) x y' 0) =
      fun y' ↦ B * deriv h (A * x + B * y') := funext fun y' ↦ by
    rw [pdy_apply]; simpa [Function.comp_def, mul_comm] using ((hh1 _).comp y' (hl y')).deriv
  rw [laplacian2D_apply, pdx_apply, pdy_apply, hpdx, hpdy]
  have d1 := (((hh2 _).comp x (hasDerivAt_affine A (B * y) x)).const_mul A).deriv
  have d2 := (((hh2 _).comp y (hl y)).const_mul B).deriv
  dsimp only [Function.comp_def] at d1 d2; rw [d1, d2]; ring

/-- Equations `(nn01)–(nn02)` in Example 7 (`A ≠ 0 ∨ B ≠ 0`): `r = r₀(A x + B y)`,
`φ = C₁ t + C₂` reduces `SolvesCartesianPolarSystem` to `(A² + B²) h'' - C₁ r₀ + r₀ g(r₀) = 0`. -/
theorem travelingProfile2D_solvesCartesianPolarSystem_iff {f g r₀ : ℝ → ℝ}
    (hh : ContDiff ℝ 2 (fun z ↦ r₀ z * f (r₀ z))) (A B C₁ C₂ : ℝ) (hAB : A ≠ 0 ∨ B ≠ 0) :
    SolvesCartesianPolarSystem f g (fun x y _ ↦ r₀ (A * x + B * y)) (fun _ _ t ↦ C₁ * t + C₂) ↔
      ∀ z, (A ^ 2 + B ^ 2) * deriv (deriv (fun z' ↦ r₀ z' * f (r₀ z'))) z -
        C₁ * r₀ z + r₀ z * g (r₀ z) = 0 := by
  rw [stationarySoliton2D_solvesCartesianPolarSystem_iff f g (fun x y ↦ r₀ (A * x + B * y)) C₁ C₂
    (fun y ↦ hh.comp (contDiff_affine A (B * y)))
    (fun x ↦ hh.comp (contDiff_const.add (contDiff_const.mul contDiff_id)))]
  simp_rw [travelingProfile2D_laplacian hh]
  refine ⟨fun h z ↦ ?_, fun h x y ↦ h (A * x + B * y)⟩
  rcases hAB with hA | hB
  · have hz := h (z / A) 0; rwa [mul_div_cancel₀ _ hA, mul_zero, add_zero] at hz
  · have hz := h 0 (z / B); rwa [mul_zero, zero_add, mul_div_cancel₀ _ hB] at hz

private lemma travelingProfile2D_solvesNLSE2D_of_ode {f g r₀ h : ℝ → ℝ} (A B C₁ C₂ : ℝ)
    (hh_smooth : ContDiff ℝ 2 h) (hr_nonneg : ∀ z, 0 ≤ r₀ z) (hr_eq : ∀ z, r₀ z * f (r₀ z) = h z)
    (hode : ∀ z, (A ^ 2 + B ^ 2) * deriv (deriv h) z - C₁ * r₀ z + r₀ z * g (r₀ z) = 0) :
    SolvesNLSE2D f g (polarWave (fun x y _ ↦ r₀ (A * x + B * y)) (fun _ _ t ↦ C₁ * t + C₂)) := by
  refine stationarySoliton2D_solvesNLSE2D_of_pde (fun x y ↦ hr_nonneg (A * x + B * y))
    (fun y ↦ by simp_rw [hr_eq]; exact hh_smooth.comp (contDiff_affine A (B * y)))
    (fun x ↦ by
      simp_rw [hr_eq]
      exact hh_smooth.comp (contDiff_const.add (contDiff_const.mul contDiff_id)))
    fun x y ↦ ?_
  rw [show laplacian2D (fun x' y' _ ↦ r₀ (A * x' + B * y') * f (r₀ (A * x' + B * y'))) x y 0 =
      laplacian2D (fun x' y' _ ↦ h (A * x' + B * y')) x y 0 by simp_rw [hr_eq],
    travelingProfile2D_laplacian hh_smooth A B x y]; exact hode (A * x + B * y)

/-- Example 7: spatial soliton `r₀(z) f(r₀(z)) = (p cosh(k z + q))⁻¹` (`z = A x + B y`)
with `a = C₁`, `b = k² (A² + B²)`, `c = 2 (k p)² (A² + B²)`. -/
theorem example7_solvesNLSE2D {f r₀ : ℝ → ℝ} {A B C₁ C₂ k p q : ℝ} (hp : p ≠ 0)
    (hr_nonneg : ∀ z, 0 ≤ r₀ z) (hr_eq : ∀ z, r₀ z * f (r₀ z) = (p * Real.cosh (k * z + q))⁻¹) :
    SolvesNLSE2D f
      (fun r ↦ C₁ - k ^ 2 * (A ^ 2 + B ^ 2) * f r +
        2 * (k * p) ^ 2 * (A ^ 2 + B ^ 2) * r ^ 2 * f r ^ 3)
      (polarWave (fun x y _ ↦ r₀ (A * x + B * y)) (fun _ _ t ↦ C₁ * t + C₂)) := by
  refine travelingProfile2D_solvesNLSE2D_of_ode A B C₁ C₂
    (by simpa only [pow_one] using contDiff_inv_cosh_affine_pow p k q 1)
    hr_nonneg hr_eq fun z ↦ ?_
  have hd2 : deriv (deriv (fun x' ↦ (p * Real.cosh (k * x' + q))⁻¹)) z =
      k ^ 2 * (p * Real.cosh (k * z + q))⁻¹ -
        2 * (k * p) ^ 2 * ((p * Real.cosh (k * z + q))⁻¹) ^ 3 := by
    have h1 := inv_cosh_pow_second_deriv (k := k) (q := q) (x := z) hp 1 le_rfl
    simp only [pow_one, Nat.cast_one, one_pow, one_mul, show (1 : ℕ) + 2 = 3 by norm_num,
      show ((1 : ℝ) + 1) = 2 by norm_num] at h1
    rw [h1]
    have hc : Real.cosh (k * z + q) ≠ 0 := cosh_affine_ne_zero k q z
    field_simp [hp, hc]
  rw [hd2, ← hr_eq z]; ring

/-- Existence and uniqueness of the positive soliton amplitude `r₀(z)` in `(e100)` under
conditions `(eq600)`. -/
theorem example7_amplitude_exists_unique {f : ℝ → ℝ} {k p q : ℝ}
    (hp : 0 < p) (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_nonneg : ∀ r ≥ 0, 0 ≤ f r) (hf_mono : MonotoneOn f (Set.Ici 0))
    (hf_ne : ∃ r₀ ≥ 0, f r₀ ≠ 0) :
    ∀ z, ∃! r, 0 < r ∧ r * f r = (p * Real.cosh (k * z + q))⁻¹ := fun _ ↦
  eq600_existsUnique_of_pos hf_cont hf_nonneg hf_mono hf_ne
    (inv_pos.mpr (mul_pos hp (lt_of_lt_of_le zero_lt_one (Real.one_le_cosh _))))

/-- Qualitative properties of Example 7 (`(e100)`): decay to `0` at `±∞` and max at `-q / k`. -/
theorem example7_soliton_qualitative {f r₀ : ℝ → ℝ} {k p q : ℝ}
    (hp : 0 < p) (hk : k ≠ 0) (hf_pos : ∀ r, 0 < r → 0 < f r)
    (hf_mono : MonotoneOn f (Set.Ici 0))
    (hr_pos : ∀ z, 0 < r₀ z) (hr_eq : ∀ z, r₀ z * f (r₀ z) = (p * Real.cosh (k * z + q))⁻¹) :
    (0 < f 0 → ∀ z, r₀ z ≤ (2 * p⁻¹ / f 0) * Real.exp (-|k * z + q|)) ∧
      Tendsto r₀ atTop (nhds 0) ∧ Tendsto r₀ atBot (nhds 0) ∧
      r₀ (-q / k) * f (r₀ (-q / k)) = p⁻¹ ∧ (∀ z, z ≠ -q / k → r₀ z < r₀ (-q / k)) := by
  simpa using cosh_soliton_qualitative (inv_pos.mpr hp) hk le_rfl hf_pos hf_mono
    fun z ↦ ⟨hr_pos z, by rw [hr_eq z]; ring⟩

/-- Example 8: spatial soliton `r₀(z) f(r₀(z)) = (p cosh²(k z + q))⁻¹` (`z = A x + B y`)
with `a = C₁`, `b = 4 k² (A² + B²)`, `c = 6 k² p (A² + B²)`. -/
theorem example8_solvesNLSE2D {f r₀ : ℝ → ℝ} {A B C₁ C₂ k p q : ℝ} (hp : p ≠ 0)
    (hr_nonneg : ∀ z, 0 ≤ r₀ z)
    (hr_eq : ∀ z, r₀ z * f (r₀ z) = (p * Real.cosh (k * z + q) ^ 2)⁻¹) :
    SolvesNLSE2D f
      (fun r ↦ C₁ - 4 * k ^ 2 * (A ^ 2 + B ^ 2) * f r +
        6 * k ^ 2 * p * (A ^ 2 + B ^ 2) * r * f r ^ 2)
      (polarWave (fun x y _ ↦ r₀ (A * x + B * y)) (fun _ _ t ↦ C₁ * t + C₂)) := by
  refine travelingProfile2D_solvesNLSE2D_of_ode A B C₁ C₂ (contDiff_inv_cosh_affine_pow p k q 2)
    hr_nonneg hr_eq fun z ↦ ?_
  have hd2 : deriv (deriv (fun x' ↦ (p * Real.cosh (k * x' + q) ^ 2)⁻¹)) z =
      4 * k ^ 2 * (p * Real.cosh (k * z + q) ^ 2)⁻¹ -
        6 * k ^ 2 * p * ((p * Real.cosh (k * z + q) ^ 2)⁻¹) ^ 2 := by
    have h1 := inv_cosh_pow_second_deriv (k := k) (q := q) (x := z) hp 2 (by decide)
    simp only [Nat.cast_ofNat, show (2 : ℕ) + 2 = 4 by norm_num] at h1
    rw [h1]
    have hc : Real.cosh (k * z + q) ≠ 0 := cosh_affine_ne_zero k q z
    field_simp [hp, hc]; ring
  rw [hd2, ← hr_eq z]; ring

/-- Existence and uniqueness of the positive soliton amplitude `r₀(z)` in Example 8 under
conditions `(eq600)`. -/
theorem example8_amplitude_exists_unique {f : ℝ → ℝ} {k p q : ℝ}
    (hp : 0 < p) (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_nonneg : ∀ r ≥ 0, 0 ≤ f r) (hf_mono : MonotoneOn f (Set.Ici 0))
    (hf_ne : ∃ r₀ ≥ 0, f r₀ ≠ 0) :
    ∀ z, ∃! r, 0 < r ∧ r * f r = (p * Real.cosh (k * z + q) ^ 2)⁻¹ := fun _ ↦
  eq600_existsUnique_of_pos hf_cont hf_nonneg hf_mono hf_ne
    (inv_pos.mpr (mul_pos hp (pow_pos (lt_of_lt_of_le zero_lt_one (Real.one_le_cosh _)) 2)))

/-- Qualitative soliton properties for Example 8 (`cosh⁻²` profile in `z = A x + B y`). -/
theorem example8_soliton_qualitative {f r₀ : ℝ → ℝ} {k p q : ℝ}
    (hp : 0 < p) (hk : k ≠ 0) (hf_pos : ∀ r, 0 < r → 0 < f r)
    (hf_mono : MonotoneOn f (Set.Ici 0))
    (hr_pos : ∀ z, 0 < r₀ z) (hr_eq : ∀ z, r₀ z * f (r₀ z) = (p * Real.cosh (k * z + q) ^ 2)⁻¹) :
    (0 < f 0 → ∀ z, r₀ z ≤ (4 * p⁻¹ / f 0) * Real.exp (-2 * |k * z + q|)) ∧
      Tendsto r₀ atTop (nhds 0) ∧ Tendsto r₀ atBot (nhds 0) ∧
      r₀ (-q / k) * f (r₀ (-q / k)) = p⁻¹ ∧ (∀ z, z ≠ -q / k → r₀ z < r₀ (-q / k)) := by
  simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using
    cosh_soliton_qualitative (inv_pos.mpr hp) hk (by decide : 1 ≤ 2) hf_pos hf_mono
      fun z ↦ ⟨hr_pos z, by rw [hr_eq z]; ring⟩

/-- Remark 5 (`(new05)`, domain form): `r(x, y, t) = r₀(x, y)`, `φ(x, y, t) = A t + ξ(x, y)`
reduces `SolvesCartesianPolarSystemOn` to the stationary 2D PDE system for `(r₀, ξ)`. -/
theorem remark5_solvesCartesianPolarSystemOn_iff (f g : ℝ → ℝ) (Ω : Set (ℝ × ℝ × ℝ))
    (r₀ ξ : ℝ → ℝ → ℝ) (A : ℝ)
    (hh_x : ∀ x y t, (x, y, t) ∈ Ω → ContDiffAt ℝ 2 (fun x' ↦ r₀ x' y * f (r₀ x' y)) x)
    (hh_y : ∀ x y t, (x, y, t) ∈ Ω → ContDiffAt ℝ 2 (fun y' ↦ r₀ x y' * f (r₀ x y')) y)
    (hξ_x : ∀ x y t, (x, y, t) ∈ Ω → ContDiffAt ℝ 2 (fun x' ↦ ξ x' y) x)
    (hξ_y : ∀ x y t, (x, y, t) ∈ Ω → ContDiffAt ℝ 2 (fun y' ↦ ξ x y') y) :
    SolvesCartesianPolarSystemOn f g Ω (fun x y _ ↦ r₀ x y) (fun x y t ↦ A * t + ξ x y) ↔
      ∀ x y t, (x, y, t) ∈ Ω →
        (-r₀ x y * A + laplacian2D (fun x' y' _ ↦ r₀ x' y' * f (r₀ x' y')) x y 0 -
            (r₀ x y * f (r₀ x y)) * (pdx (fun x' y' _ ↦ ξ x' y') x y 0 ^ 2 +
              pdy (fun x' y' _ ↦ ξ x' y') x y 0 ^ 2) + r₀ x y * g (r₀ x y) = 0 ∧
          2 * (pdx (fun x' y' _ ↦ r₀ x' y' * f (r₀ x' y')) x y 0 *
              pdx (fun x' y' _ ↦ ξ x' y') x y 0 +
            pdy (fun x' y' _ ↦ r₀ x' y' * f (r₀ x' y')) x y 0 *
              pdy (fun x' y' _ ↦ ξ x' y') x y 0) +
            (r₀ x y * f (r₀ x y)) * laplacian2D (fun x' y' _ ↦ ξ x' y') x y 0 = 0) :=
  timePeriodic_polarSystemOn_iff f g Ω r₀ ξ A hh_x hh_y hξ_x hξ_y

/-- Global version of Remark 5 (`(new05)`) on `ℝ³`. -/
theorem remark5_solvesCartesianPolarSystem_iff (f g : ℝ → ℝ) (r₀ ξ : ℝ → ℝ → ℝ) (A : ℝ)
    (hh_x : ∀ y, ContDiff ℝ 2 (fun x' ↦ r₀ x' y * f (r₀ x' y)))
    (hh_y : ∀ x, ContDiff ℝ 2 (fun y' ↦ r₀ x y' * f (r₀ x y')))
    (hξ_x : ∀ y, ContDiff ℝ 2 (fun x' ↦ ξ x' y))
    (hξ_y : ∀ x, ContDiff ℝ 2 (fun y' ↦ ξ x y')) :
    SolvesCartesianPolarSystem f g (fun x y _ ↦ r₀ x y) (fun x y t ↦ A * t + ξ x y) ↔
      ∀ x y,
        (-r₀ x y * A + laplacian2D (fun x' y' _ ↦ r₀ x' y' * f (r₀ x' y')) x y 0 -
            (r₀ x y * f (r₀ x y)) * (pdx (fun x' y' _ ↦ ξ x' y') x y 0 ^ 2 +
              pdy (fun x' y' _ ↦ ξ x' y') x y 0 ^ 2) + r₀ x y * g (r₀ x y) = 0 ∧
          2 * (pdx (fun x' y' _ ↦ r₀ x' y' * f (r₀ x' y')) x y 0 *
              pdx (fun x' y' _ ↦ ξ x' y') x y 0 +
            pdy (fun x' y' _ ↦ r₀ x' y' * f (r₀ x' y')) x y 0 *
              pdy (fun x' y' _ ↦ ξ x' y') x y 0) +
            (r₀ x y * f (r₀ x y)) * laplacian2D (fun x' y' _ ↦ ξ x' y') x y 0 = 0) := by
  rw [solvesCartesianPolarSystem_iff_on_univ,
    remark5_solvesCartesianPolarSystemOn_iff f g Set.univ r₀ ξ A
      (fun _ y _ _ ↦ (hh_x y).contDiffAt) (fun x _ _ _ ↦ (hh_y x).contDiffAt)
      (fun _ y _ _ ↦ (hξ_x y).contDiffAt) (fun x _ _ _ ↦ (hξ_y x).contDiffAt)]
  exact ⟨fun H x y ↦ H x y 0 (Set.mem_univ _), fun H x y _ _ ↦ H x y⟩

/-- Complex NLSE `(eq00b)` solution on an open spatial set `U` corresponding to Remark 5. -/
theorem remark5_solvesNLSE2DOn_of_system {f g : ℝ → ℝ} {U : Set (ℝ × ℝ)}
    {r₀ ξ : ℝ → ℝ → ℝ} {A : ℝ} (hU : IsOpen U) (hr_nonneg : ∀ x y, (x, y) ∈ U → 0 ≤ r₀ x y)
    (hh_x : ∀ x y, (x, y) ∈ U →
      ContDiffOn ℝ 2 (fun x' ↦ r₀ x' y * f (r₀ x' y)) {x' | (x', y) ∈ U})
    (hh_y : ∀ x y, (x, y) ∈ U →
      ContDiffOn ℝ 2 (fun y' ↦ r₀ x y' * f (r₀ x y')) {y' | (x, y') ∈ U})
    (hξ_x : ∀ x y, (x, y) ∈ U → ContDiffOn ℝ 2 (fun x' ↦ ξ x' y) {x' | (x', y) ∈ U})
    (hξ_y : ∀ x y, (x, y) ∈ U → ContDiffOn ℝ 2 (fun y' ↦ ξ x y') {y' | (x, y') ∈ U})
    (hpde : ∀ x y, (x, y) ∈ U →
      -r₀ x y * A + laplacian2D (fun x' y' _ ↦ r₀ x' y' * f (r₀ x' y')) x y 0 -
          (r₀ x y * f (r₀ x y)) * (pdx (fun x' y' _ ↦ ξ x' y') x y 0 ^ 2 +
            pdy (fun x' y' _ ↦ ξ x' y') x y 0 ^ 2) + r₀ x y * g (r₀ x y) = 0 ∧
        2 * (pdx (fun x' y' _ ↦ r₀ x' y' * f (r₀ x' y')) x y 0 *
            pdx (fun x' y' _ ↦ ξ x' y') x y 0 +
          pdy (fun x' y' _ ↦ r₀ x' y' * f (r₀ x' y')) x y 0 *
            pdy (fun x' y' _ ↦ ξ x' y') x y 0) +
          (r₀ x y * f (r₀ x y)) * laplacian2D (fun x' y' _ ↦ ξ x' y') x y 0 = 0) :
    SolvesNLSE2DOn f g {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ∈ U}
      (polarWave (fun x y _ ↦ r₀ x y) (fun x y t ↦ A * t + ξ x y)) :=
  timePeriodic_nlseOn_of_system hU hr_nonneg hh_x hh_y hξ_x hξ_y
    ((remark5_solvesCartesianPolarSystemOn_iff f g _ r₀ ξ A
      (fun x y _ hxy ↦ (hh_x x y hxy x hxy).contDiffAt
        ((hU.preimage (continuous_id.prodMk continuous_const)).mem_nhds hxy))
      (fun x y _ hxy ↦ (hh_y x y hxy y hxy).contDiffAt
        ((hU.preimage (continuous_const.prodMk continuous_id)).mem_nhds hxy))
      (fun x y _ hxy ↦ (hξ_x x y hxy x hxy).contDiffAt
        ((hU.preimage (continuous_id.prodMk continuous_const)).mem_nhds hxy))
      (fun x y _ hxy ↦ (hξ_y x y hxy y hxy).contDiffAt
        ((hU.preimage (continuous_const.prodMk continuous_id)).mem_nhds hxy))).mpr
      fun x y _ hxy ↦ hpde x y hxy)

/-- Global version of `remark5_solvesNLSE2DOn_of_system` on `ℝ³`. -/
theorem remark5_solvesNLSE2D_of_system {f g : ℝ → ℝ} {r₀ ξ : ℝ → ℝ → ℝ} {A : ℝ}
    (hr_nonneg : ∀ x y, 0 ≤ r₀ x y)
    (hh_x : ∀ y, ContDiff ℝ 2 (fun x' ↦ r₀ x' y * f (r₀ x' y)))
    (hh_y : ∀ x, ContDiff ℝ 2 (fun y' ↦ r₀ x y' * f (r₀ x y')))
    (hξ_x : ∀ y, ContDiff ℝ 2 (fun x' ↦ ξ x' y)) (hξ_y : ∀ x, ContDiff ℝ 2 (fun y' ↦ ξ x y'))
    (hpde : ∀ x y,
      -r₀ x y * A + laplacian2D (fun x' y' _ ↦ r₀ x' y' * f (r₀ x' y')) x y 0 -
          (r₀ x y * f (r₀ x y)) * (pdx (fun x' y' _ ↦ ξ x' y') x y 0 ^ 2 +
            pdy (fun x' y' _ ↦ ξ x' y') x y 0 ^ 2) + r₀ x y * g (r₀ x y) = 0 ∧
        2 * (pdx (fun x' y' _ ↦ r₀ x' y' * f (r₀ x' y')) x y 0 *
            pdx (fun x' y' _ ↦ ξ x' y') x y 0 +
          pdy (fun x' y' _ ↦ r₀ x' y' * f (r₀ x' y')) x y 0 *
            pdy (fun x' y' _ ↦ ξ x' y') x y 0) +
          (r₀ x y * f (r₀ x y)) * laplacian2D (fun x' y' _ ↦ ξ x' y') x y 0 = 0) :
    SolvesNLSE2D f g (polarWave (fun x y _ ↦ r₀ x y) (fun x y t ↦ A * t + ξ x y)) := by
  rw [solvesNLSE2D_iff_on_univ]
  simpa using remark5_solvesNLSE2DOn_of_system isOpen_univ (fun x y _ ↦ hr_nonneg x y)
    (fun _ y _ ↦ (hh_x y).contDiffOn) (fun x _ _ ↦ (hh_y x).contDiffOn)
    (fun _ y _ ↦ (hξ_x y).contDiffOn) (fun x _ _ ↦ (hξ_y x).contDiffOn) (fun x y _ ↦ hpde x y)

end Section34

end Papers.arxiv_2512_07382
