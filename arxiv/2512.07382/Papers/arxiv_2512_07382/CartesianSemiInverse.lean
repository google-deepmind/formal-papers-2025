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

public import Papers.arxiv_2512_07382.Defs
public import PaperLib.Analysis.SpecialFunctions.RealWeierstrass
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Order.IntermediateValue

/-!
# Semi-Inverse Method and Explicit Soliton Families (Section 3.3)

Formalization of Section 3.3 of Polyanin (`arXiv:2512.07382v2`) on the semi-inverse approach
for two-dimensional nonlinear Schrödinger equations with arbitrary dispersion `f` and potential
`g`, together with the implicit solvability analysis under `(eq600)`:

- **Semi-inverse reduction** (`(eq90)–(eq91)`, `(eq200)–(eq201)`): `semiInverse_solvesODEOn`,
  `semiInverse_solvesCartesianPolarSystemOn`, `semiInverse_solvesNLSE2DOn`,
  `semiInverse_solvesNLSE2D`, and differential-constraint variants
  `semiInverse_diffConstraint_solvesODEOn`, `semiInverse_diffConstraint_solvesNLSE2DOn`,
  `semiInverse_diffConstraint_solvesNLSE2D`.
- **Implicit solvability under `(eq600)`**: `eq600_existsUnique_of_pos`,
  `eq600_existsUnique_iff_of_nonneg`, and the `C^2` boundary counterexample
  `eq600_zero_counterexample`.
- **Example 1** (`(eq08aa)–(eq08ad)`, `(eq500)`): hyperbolic-secant soliton family (including
  `example1_profile_second_deriv_frac`), qualitative behavior under `(eq600)` and strict
  positivity, boundary-limit counterexample `example1_eq600_limit_counterexample`, and explicit
  power-law solution `example1_powerLaw_solvesNLSE2D`.
- **Example 2** (`(eq08da)–(eq08dd)`): squared hyperbolic-secant soliton family (including
  `example2_profile_second_deriv_frac`) and qualitative behavior.
- **Example 3** (`(eq400)–(eq420)`): Gaussian soliton family, qualitative behavior, and explicit
  power-law solution `example3_powerLaw_solvesNLSE2D`.
- **Example 4** (`(eq100)–(eq102)`, `(eq51)`): periodic trigonometric family solving the 2D NLSE
  for all `A, B, C`, plus the exact characterization `example4_eq51_iff` and counterexample
  `example4_eq51_counterexample` for the literally printed 1D equation `(eq51)`.
- **Example 5** (`(eq900)`): quadratic differential constraint `h'' = a h²`, Weierstrass
  equianharmonic solution `example5_weierstrass_solvesNLSE2DOn` with non-vacuous witness
  `example5_weierstrass_witness`, and the degenerate `C₂ = 0` rational family
  `example5_degenerate_solvesNLSE2DOn` with witness `example5_degenerate_witness`.
-/

public section

namespace Papers.arxiv_2512_07382

open Filter Topology

section Helpers

private lemma hasDerivAt_affine (a b x : ℝ) : HasDerivAt (fun t ↦ a * t + b) a x := by
  simpa using ((hasDerivAt_id x).const_mul a).add_const b

private lemma deriv_affine (a b x : ℝ) : deriv (fun t ↦ a * t + b) x = a :=
  (hasDerivAt_affine a b x).deriv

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

private lemma oneVar_polarSystemOn_iff (f g : ℝ → ℝ) {I : Set ℝ} (hI : IsOpen I)
    (r₀ : ℝ → ℝ) (A B C : ℝ) (hh_smooth : ContDiffOn ℝ 2 (fun x ↦ r₀ x * f (r₀ x)) I) :
    SolvesCartesianPolarSystemOn f g {p : ℝ × ℝ × ℝ | p.1 ∈ I}
        (fun x _ _ ↦ r₀ x) (fun _ y t ↦ A * t + B * y + C) ↔
      ∀ x ∈ I, deriv (deriv (fun x' ↦ r₀ x' * f (r₀ x'))) x -
        B ^ 2 * (r₀ x * f (r₀ x)) - A * r₀ x + r₀ x * g (r₀ x) = 0 := by
  rw [solvesCartesianPolarSystemOn_iff]; dsimp only
  have hpdt_φ : ∀ x y t, pdt (fun (_ : ℝ) y' t' ↦ A * t' + B * y' + C) x y t = A := fun _ y t ↦ by
    rw [pdt_apply, show (fun t' ↦ A * t' + B * y + C) = fun t' ↦ A * t' + (B * y + C) by ext; ring]
    exact deriv_affine A (B * y + C) t
  have hpdy_φ : ∀ x y t, pdy (fun (_ : ℝ) y' t' ↦ A * t' + B * y' + C) x y t = B := fun _ y t ↦ by
    rw [pdy_apply, show (fun y' ↦ A * t + B * y' + C) = fun y' ↦ B * y' + (A * t + C) by ext; ring]
    exact deriv_affine B (A * t + C) y
  have hlap_φ : ∀ x y t, laplacian2D (fun (_ : ℝ) y' t' ↦ A * t' + B * y' + C) x y t = 0 := by
    intro x y t
    rw [laplacian2D_apply, pdx_apply, pdy_apply]
    simp_rw [pdx_only_y_t, hpdy_φ, deriv_const', add_zero]
  simp_rw [hpdt_φ, hpdy_φ, hlap_φ, pdx_only_y_t, laplacian2D_only_x, pdx_only_x, pdy_only_x_t,
    pdt_only_x_y]
  constructor
  · intro H x hx
    linarith [(H x 0 0 hx).2.2.2.2.2.2.1]
  · intro H x y t hx
    refine ⟨differentiableAt_const _,
      ((differentiableAt_id.const_mul A).add_const (B * y)).add_const C,
      (hh_smooth x hx).contDiffAt (hI.mem_nhds hx), contDiffAt_const, contDiffAt_const,
      ((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).add contDiffAt_const),
      by linarith [H x hx], by ring⟩

private lemma oneVar_nlseOn_of_ode {f g : ℝ → ℝ} {I : Set ℝ} {r₀ : ℝ → ℝ} {A B C : ℝ}
    (hI : IsOpen I) (hr_nonneg : ∀ x ∈ I, 0 ≤ r₀ x)
    (hh_smooth : ContDiffOn ℝ 2 (fun x ↦ r₀ x * f (r₀ x)) I)
    (hode : ∀ x ∈ I, deriv (deriv (fun x' ↦ r₀ x' * f (r₀ x'))) x -
      B ^ 2 * (r₀ x * f (r₀ x)) - A * r₀ x + r₀ x * g (r₀ x) = 0) :
    SolvesNLSE2DOn f g {p : ℝ × ℝ × ℝ | p.1 ∈ I}
      (polarWave (fun x _ _ ↦ r₀ x) (fun _ y t ↦ A * t + B * y + C)) :=
  polarWave_solvesNLSE2DOn_of_system (hI.preimage continuous_fst)
    (fun x _ _ hx ↦ hr_nonneg x hx) (fun x _ _ _ ↦ differentiableAt_const (r₀ x))
    (fun _ y t _ ↦ ((differentiableAt_id.const_mul A).add_const (B * y)).add_const C)
    (fun _ _ _ _ ↦ by simpa using hh_smooth) (fun _ _ _ _ ↦ contDiffOn_const)
    (fun _ _ _ _ ↦ contDiffOn_const)
    (fun _ _ _ _ ↦ (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)).add
      contDiffOn_const)
    ((oneVar_polarSystemOn_iff f g hI r₀ A B C hh_smooth).mpr hode)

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

private lemma inv_cosh_pow_le_exp (k q x : ℝ) (m : ℕ) :
    (Real.cosh (k * x + q) ^ m)⁻¹ ≤ 2 ^ m * Real.exp (-(m : ℝ) * |k * x + q|) := by
  have hce : Real.exp |k * x + q| ≤ 2 * Real.cosh (k * x + q) := by
    rcases abs_choice (k * x + q) with hu | hu <;> rw [hu, Real.cosh_eq] <;>
      linarith [Real.exp_pos (-(k * x + q)), Real.exp_pos (k * x + q)]
  have hcp : Real.exp ((m : ℝ) * |k * x + q|) ≤ 2 ^ m * Real.cosh (k * x + q) ^ m := by
    simpa [← Real.exp_nat_mul, mul_pow] using pow_le_pow_left₀ (Real.exp_pos _).le hce m
  have hle := inv_anti₀ (div_pos (Real.exp_pos _) (by positivity))
    ((div_le_iff₀' (by positivity : (0 : ℝ) < 2 ^ m)).mpr hcp)
  simpa [inv_div, div_eq_mul_inv, neg_mul, Real.exp_neg] using hle

private lemma monotoneOn_mul_self_of_eq600 {f : ℝ → ℝ}
    (hf_nonneg : ∀ r, 0 ≤ r → 0 ≤ f r) (hf_mono : MonotoneOn f (Set.Ici 0)) :
    MonotoneOn (fun r ↦ r * f r) (Set.Ici 0) :=
  fun _ ha _ hb hab ↦ mul_le_mul hab (hf_mono ha hb hab) (hf_nonneg _ ha) hb

private lemma strictMonoOn_mul_self_of_pos {f : ℝ → ℝ}
    (hf_pos : ∀ r, 0 < r → 0 < f r) (hf_mono : MonotoneOn f (Set.Ici 0)) :
    StrictMonoOn (fun r ↦ r * f r) (Set.Ici 0) := fun a ha b hb hab ↦ by
  rcases eq_or_lt_of_le (Set.mem_Ici.mp ha) with rfl | ha_pos
  · simpa using mul_pos hab (hf_pos b hab)
  · exact mul_lt_mul hab (hf_mono ha hb hab.le) (hf_pos a ha_pos) (ha_pos.trans hab).le

private lemma hasDerivAt_max_zero_sub_pow (n : ℕ) (hn : 2 ≤ n) (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (max 0 (t - 1)) ^ n) ((n : ℝ) * (max 0 (r - 1)) ^ (n - 1)) r := by
  rcases lt_trichotomy r 1 with hlt | rfl | hgt
  · have hev : (fun t : ℝ ↦ (max 0 (t - 1)) ^ n) =ᶠ[nhds r] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hlt) fun t ht ↦ by
        dsimp only; rw [max_eq_left (sub_nonpos.mpr ht.le), zero_pow (by omega)]
    rw [max_eq_left (sub_nonpos.mpr hlt.le), zero_pow (by omega), mul_zero]
    exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [sub_self, max_self, zero_pow (by omega), mul_zero, hasDerivAt_iff_tendsto]
    refine squeeze_zero_norm (a := fun t : ℝ ↦ |t - 1| ^ (n - 1)) (fun t ↦ ?_) ?_
    · simp only [sub_self, max_self, zero_pow (by omega : n ≠ 0), sub_zero, smul_zero,
        norm_mul, norm_inv, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg (le_max_left 0 (t - 1)) n)]
      rcases le_or_gt t 1 with hle | hgt
      · rw [max_eq_left (sub_nonpos.mpr hle), zero_pow (by omega), mul_zero]
        exact pow_nonneg (abs_nonneg _) _
      · have hpos : 0 < t - 1 := sub_pos.mpr hgt
        simp only [max_eq_right hpos.le, abs_of_pos hpos]
        rw [show (t - 1) ^ n = (t - 1) * (t - 1) ^ (n - 1) by
            rw [← pow_succ', Nat.sub_add_cancel (by omega)],
          ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    · have h0 : Tendsto (fun t : ℝ ↦ |t - 1| ^ (n - 1)) (nhds 1) (nhds (|1 - 1| ^ (n - 1))) :=
        ((continuous_id.sub continuous_const).abs.pow (n - 1)).tendsto 1
      simpa [zero_pow (by omega : n - 1 ≠ 0)] using h0
  · have hev : (fun t : ℝ ↦ (max 0 (t - 1)) ^ n) =ᶠ[nhds r] fun t ↦ (t - 1) ^ n :=
      Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun t ht ↦ by
        dsimp only; rw [max_eq_right (sub_nonneg.mpr ht.le)]
    rw [max_eq_right (sub_nonneg.mpr hgt.le)]
    have hd : HasDerivAt (fun t : ℝ ↦ (t - 1) ^ n) ((n : ℝ) * (r - 1) ^ (n - 1)) r := by
      simpa using ((hasDerivAt_id r).sub_const 1).fun_pow n
    exact hd.congr_of_eventuallyEq hev

private lemma max_zero_sub_cube_eq600 :
    let f : ℝ → ℝ := fun r ↦ (max 0 (r - 1)) ^ 3
    ContDiff ℝ 2 f ∧ (∀ r, 0 ≤ r → 0 ≤ f r) ∧ MonotoneOn f (Set.Ici 0) ∧
      (∀ r, 0 ≤ deriv f r) ∧ f 2 ≠ 0 := by
  let f : ℝ → ℝ := fun r ↦ (max 0 (r - 1)) ^ 3
  have hf1 : ∀ r, HasDerivAt f (3 * (max 0 (r - 1)) ^ 2) r := fun r ↦ by
    simpa using hasDerivAt_max_zero_sub_pow 3 (by decide) r
  have hf2 : ∀ r, HasDerivAt (deriv f) (6 * max 0 (r - 1)) r := fun r ↦ by
    rw [show deriv f = fun t ↦ 3 * (max 0 (t - 1)) ^ 2 from funext fun t ↦ (hf1 t).deriv]
    exact ((hasDerivAt_max_zero_sub_pow 2 le_rfl r).const_mul 3).congr_deriv (by norm_num; ring)
  have hcd0 : ContDiff ℝ 0 (deriv (deriv f)) := by
    rw [contDiff_zero, show deriv (deriv f) = fun t ↦ 6 * max 0 (t - 1) from
      funext fun t ↦ (hf2 t).deriv]
    exact continuous_const.mul (continuous_const.max (continuous_id.sub continuous_const))
  have hcd1 : ContDiff ℝ 1 (deriv f) :=
    (contDiff_succ_iff_deriv (n := 0)).mpr
      ⟨fun r ↦ (hf2 r).differentiableAt, fun h ↦ by simp at h, hcd0⟩
  have hcd2 : ContDiff ℝ 2 f :=
    (contDiff_succ_iff_deriv (n := 1)).mpr
      ⟨fun r ↦ (hf1 r).differentiableAt, fun h ↦ by simp at h, hcd1⟩
  refine ⟨hcd2, fun r _ ↦ pow_nonneg (le_max_left _ _) 3,
    fun a _ b _ hab ↦ pow_le_pow_left₀ (le_max_left _ _) (max_le_max_left 0 (by linarith)) 3,
    fun r ↦ by rw [(hf1 r).deriv]; positivity, ?_⟩
  dsimp [f]; norm_num

private lemma implicit_cosh_soliton_qualitative_eq600 {H₀ k q : ℝ} {m : ℕ}
    (hH₀ : 0 < H₀) (hk : k ≠ 0) (hm : 1 ≤ m) {f r₀ : ℝ → ℝ}
    (hf_nonneg : ∀ r, 0 ≤ r → 0 ≤ f r) (hf_mono : MonotoneOn f (Set.Ici 0))
    (hr_pos : ∀ x, 0 < r₀ x)
    (hr_eq : ∀ x, r₀ x * f (r₀ x) = H₀ / Real.cosh (k * x + q) ^ m) :
    (0 < f 0 → ∀ x, r₀ x ≤ (2 ^ m * H₀ / f 0) * Real.exp (-(m : ℝ) * |k * x + q|)) ∧
      r₀ (-q / k) * f (r₀ (-q / k)) = H₀ ∧ (∀ x, x ≠ -q / k → r₀ x < r₀ (-q / k)) := by
  have hΦ_mono := monotoneOn_mul_self_of_eq600 hf_nonneg hf_mono
  have h_bound : 0 < f 0 →
      ∀ x, r₀ x ≤ (2 ^ m * H₀ / f 0) * Real.exp (-(m : ℝ) * |k * x + q|) := fun hf0 x ↦ by
    have h1 : r₀ x * f 0 ≤ H₀ * (2 ^ m * Real.exp (-(m : ℝ) * |k * x + q|)) :=
      (mul_le_mul_of_nonneg_left (hf_mono le_rfl (hr_pos x).le (hr_pos x).le)
        (hr_pos x).le).trans <| by
        rw [hr_eq x, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (inv_cosh_pow_le_exp k q x m) hH₀.le
    calc r₀ x ≤ H₀ * (2 ^ m * Real.exp (-(m : ℝ) * |k * x + q|)) / f 0 := (le_div_iff₀ hf0).mpr h1
      _ = (2 ^ m * H₀ / f 0) * Real.exp (-(m : ℝ) * |k * x + q|) := by ring
  have h_max_val : r₀ (-q / k) * f (r₀ (-q / k)) = H₀ := by
    simpa [show k * (-q / k) + q = 0 by field_simp [hk]; ring] using hr_eq (-q / k)
  refine ⟨h_bound, h_max_val, fun x hne ↦ ?_⟩
  have hlt : r₀ x * f (r₀ x) < r₀ (-q / k) * f (r₀ (-q / k)) := calc
    r₀ x * f (r₀ x) = H₀ / Real.cosh (k * x + q) ^ m := hr_eq x
    _ < H₀ / 1 := div_lt_div_of_pos_left hH₀ zero_lt_one (one_lt_pow₀
        (Real.one_lt_cosh.mpr fun hz ↦ hne (by field_simp [hk]; linarith)) (by omega))
    _ = r₀ (-q / k) * f (r₀ (-q / k)) := by simpa using h_max_val.symm
  by_contra hge
  exact hlt.not_ge (hΦ_mono (hr_pos (-q / k)).le (hr_pos x).le (not_lt.mp hge))

private lemma implicit_cosh_soliton_qualitative_pos {H₀ k q : ℝ} {m : ℕ}
    (hH₀ : 0 < H₀) (hk : k ≠ 0) (hm : 1 ≤ m) {f r₀ : ℝ → ℝ}
    (hf_pos : ∀ r, 0 < r → 0 < f r) (hf_mono : MonotoneOn f (Set.Ici 0))
    (hr_pos : ∀ x, 0 < r₀ x)
    (hr_eq : ∀ x, r₀ x * f (r₀ x) = H₀ / Real.cosh (k * x + q) ^ m) :
    (0 < f 0 → ∀ x, r₀ x ≤ (2 ^ m * H₀ / f 0) * Real.exp (-(m : ℝ) * |k * x + q|)) ∧
      Tendsto r₀ atTop (nhds 0) ∧ Tendsto r₀ atBot (nhds 0) ∧
      r₀ (-q / k) * f (r₀ (-q / k)) = H₀ ∧ (∀ x, x ≠ -q / k → r₀ x < r₀ (-q / k)) := by
  have hΦ_mono := strictMonoOn_mul_self_of_pos hf_pos hf_mono
  have h_bound : 0 < f 0 →
      ∀ x, r₀ x ≤ (2 ^ m * H₀ / f 0) * Real.exp (-(m : ℝ) * |k * x + q|) := fun hf0 x ↦ by
    have h1 : r₀ x * f 0 ≤ H₀ * (2 ^ m * Real.exp (-(m : ℝ) * |k * x + q|)) :=
      (mul_le_mul_of_nonneg_left (hf_mono le_rfl (hr_pos x).le (hr_pos x).le)
        (hr_pos x).le).trans <| by
        rw [hr_eq x, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (inv_cosh_pow_le_exp k q x m) hH₀.le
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
    have hΦ_lt : r₀ x * f (r₀ x) < ε * f ε := by
      rw [hr_eq x, div_eq_mul_inv]; nlinarith [inv_cosh_pow_le_exp k q x m]
    rw [Real.dist_eq, sub_zero, abs_of_pos (hr_pos x)]
    exact (hΦ_mono.lt_iff_lt (hr_pos x).le hε.le).mp hΦ_lt
  have h_max_val : r₀ (-q / k) * f (r₀ (-q / k)) = H₀ := by
    simpa [show k * (-q / k) + q = 0 by field_simp [hk]; ring] using hr_eq (-q / k)
  refine ⟨h_bound, h_lim atTop (tendsto_abs_affine_atTop hk q),
    h_lim atBot (((tendsto_abs_affine_atTop hk (-q)).comp Filter.tendsto_neg_atBot_atTop).congr
      fun x ↦ by simp only [Function.comp_def]; rw [← abs_neg]; ring_nf),
    h_max_val, fun x hne ↦ ?_⟩
  have hlt : r₀ x * f (r₀ x) < r₀ (-q / k) * f (r₀ (-q / k)) := calc
    r₀ x * f (r₀ x) = H₀ / Real.cosh (k * x + q) ^ m := hr_eq x
    _ < H₀ / 1 := div_lt_div_of_pos_left hH₀ zero_lt_one (one_lt_pow₀
        (Real.one_lt_cosh.mpr fun hz ↦ hne (by field_simp [hk]; linarith)) (by omega))
    _ = r₀ (-q / k) * f (r₀ (-q / k)) := by simpa using h_max_val.symm
  exact (hΦ_mono.lt_iff_lt (hr_pos x).le (hr_pos (-q / k)).le).mp hlt

end Helpers

section SemiInverse

/-- Equations `(eq90)–(eq91)` (semi-inverse method): if `r₀ f(r₀) = h` and
`g(r₀) = A + r₀⁻¹ (B² h - h'')` on open `I`, then `r₀` solves `(new02)` on `I`. -/
theorem semiInverse_solvesODEOn {f g r₀ h : ℝ → ℝ} {I : Set ℝ} {A B : ℝ}
    (hI : IsOpen I) (hr_ne : ∀ x ∈ I, r₀ x ≠ 0) (hh_eq : ∀ x ∈ I, r₀ x * f (r₀ x) = h x)
    (hg_eq : ∀ x ∈ I, g (r₀ x) = A + (r₀ x)⁻¹ * (B ^ 2 * h x - deriv (deriv h) x)) :
    ∀ x ∈ I, deriv (deriv (fun x' ↦ r₀ x' * f (r₀ x'))) x -
      B ^ 2 * (r₀ x * f (r₀ x)) - A * r₀ x + r₀ x * g (r₀ x) = 0 := fun x hx ↦ by
  rw [second_deriv_eqOn_of_eqOn hI hh_eq hx, hh_eq x hx, hg_eq x hx, mul_add, ← mul_assoc,
    mul_inv_cancel₀ (hr_ne x hx), one_mul]; ring

/-- Equations `(eq90)–(eq91)`: semi-inverse solution of `SolvesCartesianPolarSystemOn`. -/
theorem semiInverse_solvesCartesianPolarSystemOn {f g r₀ h : ℝ → ℝ} {I : Set ℝ} (A B C : ℝ)
    (hI : IsOpen I) (hr_ne : ∀ x ∈ I, r₀ x ≠ 0) (hh_smooth : ContDiffOn ℝ 2 h I)
    (hh_eq : ∀ x ∈ I, r₀ x * f (r₀ x) = h x)
    (hg_eq : ∀ x ∈ I, g (r₀ x) = A + (r₀ x)⁻¹ * (B ^ 2 * h x - deriv (deriv h) x)) :
    SolvesCartesianPolarSystemOn f g {p : ℝ × ℝ × ℝ | p.1 ∈ I}
      (fun x _ _ ↦ r₀ x) (fun _ y t ↦ A * t + B * y + C) :=
  (oneVar_polarSystemOn_iff f g hI r₀ A B C (hh_smooth.congr hh_eq)).mpr
    (semiInverse_solvesODEOn hI hr_ne hh_eq hg_eq)

/-- Equations `(eq90)–(eq91)`: semi-inverse complex solution of `SolvesNLSE2DOn`. -/
theorem semiInverse_solvesNLSE2DOn {f g r₀ h : ℝ → ℝ} {I : Set ℝ} (A B C : ℝ)
    (hI : IsOpen I) (hr_nonneg : ∀ x ∈ I, 0 ≤ r₀ x) (hr_ne : ∀ x ∈ I, r₀ x ≠ 0)
    (hh_smooth : ContDiffOn ℝ 2 h I) (hh_eq : ∀ x ∈ I, r₀ x * f (r₀ x) = h x)
    (hg_eq : ∀ x ∈ I, g (r₀ x) = A + (r₀ x)⁻¹ * (B ^ 2 * h x - deriv (deriv h) x)) :
    SolvesNLSE2DOn f g {p : ℝ × ℝ × ℝ | p.1 ∈ I}
      (polarWave (fun x _ _ ↦ r₀ x) (fun _ y t ↦ A * t + B * y + C)) :=
  oneVar_nlseOn_of_ode hI hr_nonneg (hh_smooth.congr hh_eq)
    (semiInverse_solvesODEOn hI hr_ne hh_eq hg_eq)

/-- Global version of `semiInverse_solvesNLSE2DOn` on `ℝ³`. -/
theorem semiInverse_solvesNLSE2D {f g r₀ h : ℝ → ℝ} (A B C : ℝ)
    (hr_nonneg : ∀ x, 0 ≤ r₀ x) (hr_ne : ∀ x, r₀ x ≠ 0) (hh_smooth : ContDiff ℝ 2 h)
    (hh_eq : ∀ x, r₀ x * f (r₀ x) = h x)
    (hg_eq : ∀ x, g (r₀ x) = A + (r₀ x)⁻¹ * (B ^ 2 * h x - deriv (deriv h) x)) :
    SolvesNLSE2D f g (polarWave (fun x _ _ ↦ r₀ x) (fun _ y t ↦ A * t + B * y + C)) := by
  rw [solvesNLSE2D_iff_on_univ]
  simpa using semiInverse_solvesNLSE2DOn A B C isOpen_univ (fun x _ ↦ hr_nonneg x)
    (fun x _ ↦ hr_ne x) hh_smooth.contDiffOn (fun x _ ↦ hh_eq x) (fun x _ ↦ hg_eq x)

/-- Differential-constraint semi-inverse method `(eq200)–(eq201)`: if `h'' = Q(h)` and
`g(r) = A + B² f(r) - r⁻¹ Q(r f(r))` for `r > 0`, then `r₀` with `r₀ f(r₀) = h` solves `(new02)`. -/
theorem semiInverse_diffConstraint_solvesODEOn {f g r₀ h Q : ℝ → ℝ} {I : Set ℝ} {A B : ℝ}
    (hI : IsOpen I) (hr_pos : ∀ x ∈ I, 0 < r₀ x)
    (hh_eq : ∀ x ∈ I, r₀ x * f (r₀ x) = h x)
    (hQ : ∀ x ∈ I, deriv (deriv h) x = Q (h x))
    (hg : ∀ r, 0 < r → g r = A + B ^ 2 * f r - r⁻¹ * Q (r * f r)) :
    ∀ x ∈ I, deriv (deriv (fun x' ↦ r₀ x' * f (r₀ x'))) x -
      B ^ 2 * (r₀ x * f (r₀ x)) - A * r₀ x + r₀ x * g (r₀ x) = 0 :=
  semiInverse_solvesODEOn hI (fun x hx ↦ (hr_pos x hx).ne') hh_eq fun x hx ↦ by
    rw [hg (r₀ x) (hr_pos x hx), hh_eq x hx, hQ x hx, ← hh_eq x hx]
    field_simp [(hr_pos x hx).ne']; ring

/-- Differential-constraint semi-inverse solution of `SolvesNLSE2DOn` from `(eq200)–(eq201)`. -/
theorem semiInverse_diffConstraint_solvesNLSE2DOn {f g r₀ h Q : ℝ → ℝ} {I : Set ℝ} (A B C : ℝ)
    (hI : IsOpen I) (hr_pos : ∀ x ∈ I, 0 < r₀ x) (hh_smooth : ContDiffOn ℝ 2 h I)
    (hh_eq : ∀ x ∈ I, r₀ x * f (r₀ x) = h x)
    (hQ : ∀ x ∈ I, deriv (deriv h) x = Q (h x))
    (hg : ∀ r, 0 < r → g r = A + B ^ 2 * f r - r⁻¹ * Q (r * f r)) :
    SolvesNLSE2DOn f g {p : ℝ × ℝ × ℝ | p.1 ∈ I}
      (polarWave (fun x _ _ ↦ r₀ x) (fun _ y t ↦ A * t + B * y + C)) :=
  oneVar_nlseOn_of_ode hI (fun x hx ↦ (hr_pos x hx).le) (hh_smooth.congr hh_eq)
    (semiInverse_diffConstraint_solvesODEOn hI hr_pos hh_eq hQ hg)

/-- Global differential-constraint semi-inverse solution of `SolvesNLSE2D`. -/
theorem semiInverse_diffConstraint_solvesNLSE2D {f g r₀ h Q : ℝ → ℝ} (A B C : ℝ)
    (hr_pos : ∀ x, 0 < r₀ x) (hh_smooth : ContDiff ℝ 2 h)
    (hh_eq : ∀ x, r₀ x * f (r₀ x) = h x)
    (hQ : ∀ x, deriv (deriv h) x = Q (h x))
    (hg : ∀ r, 0 < r → g r = A + B ^ 2 * f r - r⁻¹ * Q (r * f r)) :
    SolvesNLSE2D f g (polarWave (fun x _ _ ↦ r₀ x) (fun _ y t ↦ A * t + B * y + C)) := by
  rw [solvesNLSE2D_iff_on_univ]
  simpa using semiInverse_diffConstraint_solvesNLSE2DOn A B C isOpen_univ (fun x _ ↦ hr_pos x)
    hh_smooth.contDiffOn (fun x _ ↦ hh_eq x) (fun x _ ↦ hQ x) hg

/-- Implicit solvability under `(eq600)` for strictly positive right-hand side `H > 0`:
if `f` is continuous, nonnegative, nondecreasing on `[0, ∞)`, and not identically zero,
then `r f(r) = H` has a unique solution `r ≥ 0` (which automatically satisfies `0 < r`). -/
theorem eq600_existsUnique_of_pos {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ici 0)) (hf_nonneg : ∀ r, 0 ≤ r → 0 ≤ f r)
    (hf_mono : MonotoneOn f (Set.Ici 0)) (hf_ne : ∃ r₀, 0 ≤ r₀ ∧ f r₀ ≠ 0)
    {H : ℝ} (hH : 0 < H) :
    ∃! r, 0 ≤ r ∧ r * f r = H := by
  obtain ⟨r₀, hr₀_nonneg, hfr₀_ne⟩ := hf_ne
  have hfr₀_pos : 0 < f r₀ := lt_of_le_of_ne (hf_nonneg r₀ hr₀_nonneg) (Ne.symm hfr₀_ne)
  let M : ℝ := max r₀ (H / f r₀)
  have hM_nonneg : 0 ≤ M := le_trans hr₀_nonneg (le_max_left _ _)
  have hM_ge : H ≤ M * f M := by
    have h1 := mul_le_mul (le_max_right r₀ (H / f r₀))
      (hf_mono hr₀_nonneg hM_nonneg (le_max_left _ _)) hfr₀_pos.le hM_nonneg
    rwa [div_mul_cancel₀ H hfr₀_pos.ne'] at h1
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc hM_nonneg
    ((continuousOn_id.mul hf_cont).mono Set.Icc_subset_Ici_self)
    ⟨by simpa using hH.le, hM_ge⟩
  refine ⟨r, ⟨hr_mem.1, hr_eq⟩, fun r' ⟨hr'_nonneg, hr'_eq⟩ ↦ ?_⟩
  have hlt_absurd : ∀ a b, 0 ≤ a → 0 ≤ b → a * f a = H → b * f b = H → ¬ (a < b) := by
    intro a b ha hb haH hbH hab
    have hfa_pos : 0 < f a := lt_of_le_of_ne (hf_nonneg a ha) fun h0 ↦ by
      rw [← h0, mul_zero] at haH; exact hH.ne haH
    have hb_pos : 0 < b := lt_of_le_of_lt ha hab
    have := mul_lt_mul hab (hf_mono ha hb hab.le) hfa_pos hb_pos.le
    linarith
  rcases lt_trichotomy r' r with h | h | h
  · exact absurd h (hlt_absurd r' r hr'_nonneg hr_mem.1 hr'_eq hr_eq)
  · exact h
  · exact absurd h (hlt_absurd r r' hr_mem.1 hr'_nonneg hr_eq hr'_eq)

/-- Sharp characterization of single-valuedness of `r f(r) = H` for all `H ≥ 0` under `(eq600)`:
uniqueness extends to `H = 0` if and only if `f(r) > 0` for every `r > 0`. -/
theorem eq600_existsUnique_iff_of_nonneg {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ici 0)) (hf_nonneg : ∀ r, 0 ≤ r → 0 ≤ f r)
    (hf_mono : MonotoneOn f (Set.Ici 0)) (hf_ne : ∃ r₀, 0 ≤ r₀ ∧ f r₀ ≠ 0) :
    (∀ H, 0 ≤ H → ∃! r, 0 ≤ r ∧ r * f r = H) ↔ (∀ r, 0 < r → 0 < f r) := by
  constructor
  · intro huniq r hr_pos
    obtain ⟨r₀, _, hr₀_u⟩ := huniq 0 le_rfl
    have h0 : (0 : ℝ) = r₀ := hr₀_u 0 ⟨le_rfl, zero_mul _⟩
    refine lt_of_le_of_ne (hf_nonneg r hr_pos.le) fun hfr ↦ ?_
    have hr_eq : r = r₀ := hr₀_u r ⟨hr_pos.le, by rw [← hfr, mul_zero]⟩
    exact hr_pos.ne' (hr_eq.trans h0.symm)
  · intro hf_pos H hH
    rcases eq_or_lt_of_le hH with rfl | hH_pos
    · refine ⟨0, ⟨le_rfl, zero_mul _⟩, fun r ⟨hr_nonneg, hrz⟩ ↦ ?_⟩
      by_contra hr_ne
      exact (mul_pos (lt_of_le_of_ne hr_nonneg (Ne.symm hr_ne))
        (hf_pos r (lt_of_le_of_ne hr_nonneg (Ne.symm hr_ne)))).ne' hrz
    · exact eq600_existsUnique_of_pos hf_cont hf_nonneg hf_mono hf_ne hH_pos

/-- Boundary counterexample for `(eq600)` at `H = 0`: the `C^2` function `f(r) = (max 0 (r - 1))³`
satisfies all conditions of `(eq600)` (including `f' ≥ 0`), yet `r f(r) = 0` holds for every
`r ∈ [0, 1]`, so `H = 0` does not determine `r` uniquely. -/
theorem eq600_zero_counterexample :
    let f : ℝ → ℝ := fun r ↦ (max 0 (r - 1)) ^ 3
    ContDiff ℝ 2 f ∧ (∀ r, 0 ≤ r → 0 ≤ f r) ∧ MonotoneOn f (Set.Ici 0) ∧
      (∀ r, 0 ≤ deriv f r) ∧ f 2 ≠ 0 ∧
      (∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ r ∧ r * f r = 0) ∧
      ¬∃! r : ℝ, 0 ≤ r ∧ r * f r = 0 := by
  obtain ⟨hcd, hnn, hmono, hd, hne⟩ := max_zero_sub_cube_eq600
  have hIcc : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ r ∧ r * (max 0 (r - 1)) ^ 3 = 0 := fun r ⟨h0, h1⟩ ↦
    ⟨h0, by rw [max_eq_left (sub_nonpos.mpr h1), zero_pow (by decide), mul_zero]⟩
  refine ⟨hcd, hnn, hmono, hd, hne, hIcc, fun ⟨r, _, hu⟩ ↦ ?_⟩
  have h0 : (0 : ℝ) = r := hu 0 (hIcc 0 ⟨le_rfl, zero_le_one⟩)
  have h1 : (1 : ℝ) = r := hu 1 (hIcc 1 ⟨zero_le_one, le_rfl⟩)
  linarith

end SemiInverse

section Examples12

/-- Equation `(eq08ab)` (Example 1): for `h = (p cosh(k x + q))⁻¹`, `h'' = k² h - 2 (k p)² h³`. -/
theorem example1_profile_second_deriv {p k q x : ℝ} (hp : p ≠ 0) :
    deriv (deriv (fun x' ↦ (p * Real.cosh (k * x' + q))⁻¹)) x =
      k ^ 2 * (p * Real.cosh (k * x + q))⁻¹ -
        2 * (k * p) ^ 2 * (p * Real.cosh (k * x + q))⁻¹ ^ 3 := by
  have h := inv_cosh_pow_second_deriv (p := p) (k := k) (q := q) (x := x) hp 1 le_rfl
  simp only [pow_one, Nat.cast_one, one_pow, one_mul] at h
  rw [h]; field_simp [hp, cosh_affine_ne_zero k q x]; ring

/-- Fraction form of `(eq08ab)`: `h'' = k² / (p cosh(k x + q)) - 2 k² / (p cosh³(k x + q))`. -/
theorem example1_profile_second_deriv_frac {p k q x : ℝ} (hp : p ≠ 0) :
    deriv (deriv (fun x' ↦ (p * Real.cosh (k * x' + q))⁻¹)) x =
      k ^ 2 / (p * Real.cosh (k * x + q)) - 2 * k ^ 2 / (p * Real.cosh (k * x + q) ^ 3) := by
  rw [example1_profile_second_deriv hp]; field_simp [hp, cosh_affine_ne_zero k q x]

/-- Example 1 (`(eq08ac)–(eq08ad)`): `r₀(x) f(r₀(x)) = k √(2/c) / cosh(k x + q)` with
`0 ≤ r₀`, `B = ±√(b + k²)` solves `i w_t + Δ[f(|w|)w] + [a + b f + c |w|² f³] w = 0`. -/
theorem example1_solvesNLSE2D {f r₀ : ℝ → ℝ} {a b c k q B C : ℝ}
    (hc : 0 < c) (hk : k ≠ 0) (hb : 0 ≤ b + k ^ 2)
    (hB : B = Real.sqrt (b + k ^ 2) ∨ B = -Real.sqrt (b + k ^ 2))
    (hr_nonneg : ∀ x, 0 ≤ r₀ x)
    (hr_eq : ∀ x, r₀ x * f (r₀ x) = k * Real.sqrt (2 / c) / Real.cosh (k * x + q)) :
    SolvesNLSE2D f (fun r ↦ a + b * f r + c * r ^ 2 * f r ^ 3)
      (polarWave (fun x _ _ ↦ r₀ x) (fun _ y t ↦ a * t + B * y + C)) := by
  let p : ℝ := (k * Real.sqrt (2 / c))⁻¹
  have hs_pos : 0 < Real.sqrt (2 / c) := Real.sqrt_pos.mpr (div_pos two_pos hc)
  have hh_eq : ∀ x, r₀ x * f (r₀ x) = (p * Real.cosh (k * x + q))⁻¹ := fun x ↦ by
    rw [hr_eq x]; dsimp [p]; field_simp [hk, hs_pos.ne', cosh_affine_ne_zero k q x]
  have hr_ne : ∀ x, r₀ x ≠ 0 := fun x h0 ↦ div_ne_zero (mul_ne_zero hk hs_pos.ne')
    (cosh_affine_ne_zero k q x) (by simpa [h0] using (hr_eq x).symm)
  refine semiInverse_solvesNLSE2D a B C hr_nonneg hr_ne
    (by simpa only [pow_one] using contDiff_inv_cosh_affine_pow p k q 1) hh_eq fun x ↦ ?_
  have hB_sq : B ^ 2 = b + k ^ 2 := by rcases hB with rfl | rfl <;> simp [Real.sq_sqrt hb]
  have hc_eq : 2 * (k * p) ^ 2 = c := by
    dsimp [p]; field_simp [hk, hs_pos.ne']; rw [Real.sq_sqrt (div_pos two_pos hc).le]; field_simp
  rw [example1_profile_second_deriv (inv_ne_zero (mul_ne_zero hk hs_pos.ne')),
    hB_sq, hc_eq, ← hh_eq x]; field_simp [hr_ne x]; ring

/-- Existence and uniqueness of the positive soliton amplitude `r₀(x)` in `(eq08ad)` under
the paper's `(eq600)` conditions. -/
theorem example1_amplitude_exists_unique {f : ℝ → ℝ} {c k q : ℝ}
    (hc : 0 < c) (hk : 0 < k) (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_nonneg : ∀ r, 0 ≤ r → 0 ≤ f r) (hf_mono : MonotoneOn f (Set.Ici 0))
    (hf_ne : ∃ r₀, 0 ≤ r₀ ∧ f r₀ ≠ 0) :
    ∀ x, ∃! r, 0 < r ∧ r * f r = k * Real.sqrt (2 / c) / Real.cosh (k * x + q) := fun x ↦ by
  have hH : 0 < k * Real.sqrt (2 / c) / Real.cosh (k * x + q) :=
    div_pos (mul_pos hk (Real.sqrt_pos.mpr (div_pos two_pos hc)))
      (lt_of_lt_of_le zero_lt_one (Real.one_le_cosh _))
  obtain ⟨r, ⟨hr0, hreq⟩, hu⟩ := eq600_existsUnique_of_pos hf_cont hf_nonneg hf_mono hf_ne hH
  have hr_pos : 0 < r := lt_of_le_of_ne hr0 fun h0 ↦ by
    rw [← h0, zero_mul] at hreq; exact hH.ne hreq
  exact ⟨r, ⟨hr_pos, hreq⟩, fun r' ⟨hr', hreq'⟩ ↦ hu r' ⟨hr'.le, hreq'⟩⟩

/-- Qualitative properties of Example 1 under `(eq600)` alone: unique strict maximum at `-q / k`
and exponential decay bound whenever `0 < f 0`. -/
theorem example1_soliton_qualitative_eq600 {f r₀ : ℝ → ℝ} {c k q : ℝ}
    (hc : 0 < c) (hk : 0 < k) (hf_nonneg : ∀ r, 0 ≤ r → 0 ≤ f r)
    (hf_mono : MonotoneOn f (Set.Ici 0)) (hr_pos : ∀ x, 0 < r₀ x)
    (hr_eq : ∀ x, r₀ x * f (r₀ x) = k * Real.sqrt (2 / c) / Real.cosh (k * x + q)) :
    (0 < f 0 → ∀ x, r₀ x ≤ (2 * (k * Real.sqrt (2 / c)) / f 0) * Real.exp (-|k * x + q|)) ∧
      r₀ (-q / k) * f (r₀ (-q / k)) = k * Real.sqrt (2 / c) ∧
      (∀ x, x ≠ -q / k → r₀ x < r₀ (-q / k)) := by
  have hH₀ := mul_pos hk (Real.sqrt_pos.mpr (div_pos two_pos hc))
  simpa using implicit_cosh_soliton_qualitative_eq600 (m := 1) hH₀ hk.ne' le_rfl
    hf_nonneg hf_mono hr_pos (fun x ↦ by simpa using hr_eq x)

/-- Full qualitative properties of Example 1 when `f(r) > 0` for `r > 0`: decay to `0` at `±∞`,
exponential bound when `0 < f 0`, and unique strict maximum at `-q / k`. -/
theorem example1_soliton_qualitative {f r₀ : ℝ → ℝ} {c k q : ℝ}
    (hc : 0 < c) (hk : 0 < k) (hf_pos : ∀ r, 0 < r → 0 < f r)
    (hf_mono : MonotoneOn f (Set.Ici 0)) (hr_pos : ∀ x, 0 < r₀ x)
    (hr_eq : ∀ x, r₀ x * f (r₀ x) = k * Real.sqrt (2 / c) / Real.cosh (k * x + q)) :
    (0 < f 0 → ∀ x, r₀ x ≤ (2 * (k * Real.sqrt (2 / c)) / f 0) * Real.exp (-|k * x + q|)) ∧
      Tendsto r₀ atTop (nhds 0) ∧ Tendsto r₀ atBot (nhds 0) ∧
      r₀ (-q / k) * f (r₀ (-q / k)) = k * Real.sqrt (2 / c) ∧
      (∀ x, x ≠ -q / k → r₀ x < r₀ (-q / k)) := by
  have hH₀ := mul_pos hk (Real.sqrt_pos.mpr (div_pos two_pos hc))
  simpa using implicit_cosh_soliton_qualitative_pos (m := 1) hH₀ hk.ne' le_rfl
    hf_pos hf_mono hr_pos (fun x ↦ by simpa using hr_eq x)

/-- Asymptotic-limit counterexample for Example 1 under `(eq600)` alone: for the `C^2` dispersion
`f(r) = (max 0 (r - 1))³` satisfying `(eq600)`, the unique positive solution `r₀(x)` of `(eq08ad)`
tends to `1` (not `0`) as `x → ±∞`. -/
theorem example1_eq600_limit_counterexample {c k q : ℝ} (hc : 0 < c) (hk : 0 < k) :
    let f : ℝ → ℝ := fun r ↦ (max 0 (r - 1)) ^ 3
    ContDiff ℝ 2 f ∧ (∀ r, 0 ≤ r → 0 ≤ f r) ∧ MonotoneOn f (Set.Ici 0) ∧
      (∀ r, 0 ≤ deriv f r) ∧ f 2 ≠ 0 ∧
      ∃ r₀ : ℝ → ℝ,
        (∀ x, 0 < r₀ x ∧ r₀ x * f (r₀ x) = k * Real.sqrt (2 / c) / Real.cosh (k * x + q)) ∧
        Tendsto r₀ atTop (nhds 1) ∧ Tendsto r₀ atBot (nhds 1) ∧
        ¬Tendsto r₀ atTop (nhds 0) := by
  let f : ℝ → ℝ := fun r ↦ (max 0 (r - 1)) ^ 3
  obtain ⟨hcd, hnn, hmono, hd, hne⟩ := max_zero_sub_cube_eq600
  have hex := example1_amplitude_exists_unique (q := q) hc hk hcd.continuous.continuousOn
    hnn hmono ⟨2, by norm_num, hne⟩
  choose r₀ hr₀ _ using hex
  have hH₀ : 0 < k * Real.sqrt (2 / c) := mul_pos hk (Real.sqrt_pos.mpr (div_pos two_pos hc))
  have hlim : ∀ (L : Filter ℝ), Tendsto (fun x ↦ |k * x + q|) L atTop →
      Tendsto r₀ L (nhds 1) := fun L hL ↦ by
    have hneg : Tendsto (fun x ↦ -|k * x + q|) L atBot :=
      Filter.tendsto_neg_atTop_atBot.comp hL
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [(Metric.tendsto_nhds.mp (by simpa using
      (Real.tendsto_exp_atBot.comp hneg).const_mul (2 * (k * Real.sqrt (2 / c))) :
      Tendsto (fun x ↦ 2 * (k * Real.sqrt (2 / c)) * Real.exp (-|k * x + q|)) L (nhds 0)))
      (ε ^ 3) (pow_pos hε 3)] with x hx
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hx
    have hH_pos : 0 < r₀ x * f (r₀ x) := by
      rw [(hr₀ x).2]
      exact div_pos hH₀ (lt_of_lt_of_le zero_lt_one (Real.one_le_cosh _))
    have hr_gt1 : 1 < r₀ x := by
      by_contra hle
      have hfz : f (r₀ x) = 0 := by
        dsimp [f]; rw [max_eq_left (sub_nonpos.mpr (not_lt.mp hle)), zero_pow (by decide)]
      rw [hfz, mul_zero] at hH_pos
      exact lt_irrefl 0 hH_pos
    have hcube_lt : (r₀ x - 1) ^ 3 < ε ^ 3 := by
      have h1 : (r₀ x - 1) ^ 3 ≤ r₀ x * (r₀ x - 1) ^ 3 :=
        le_mul_of_one_le_left (pow_nonneg (sub_pos.mpr hr_gt1).le 3) hr_gt1.le
      have h2 : r₀ x * (r₀ x - 1) ^ 3 = r₀ x * f (r₀ x) := by
        dsimp [f]; rw [max_eq_right (sub_pos.mpr hr_gt1).le]
      have h3 : r₀ x * f (r₀ x) ≤ 2 * (k * Real.sqrt (2 / c)) * Real.exp (-|k * x + q|) := by
        rw [(hr₀ x).2, div_eq_mul_inv]
        have hle := mul_le_mul_of_nonneg_left (inv_cosh_pow_le_exp k q x 1) hH₀.le
        simpa [mul_comm, mul_left_comm, mul_assoc] using hle
      linarith
    have hsub_lt : r₀ x - 1 < ε := by
      by_contra hge
      have := pow_le_pow_left₀ hε.le (not_lt.mp hge) 3
      linarith
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr_gt1)]
    exact hsub_lt
  have htop : Tendsto r₀ atTop (nhds 1) := hlim atTop (tendsto_abs_affine_atTop hk.ne' q)
  have hbot : Tendsto r₀ atBot (nhds 1) :=
    hlim atBot (((tendsto_abs_affine_atTop hk.ne' (-q)).comp Filter.tendsto_neg_atBot_atTop).congr
      fun x ↦ by simp only [Function.comp_def]; rw [← abs_neg]; ring_nf)
  refine ⟨hcd, hnn, hmono, hd, hne, r₀, hr₀, htop, hbot, fun h0 ↦ ?_⟩
  have := tendsto_nhds_unique htop h0
  norm_num at this

/-- Explicit power-law solution `(eq500)` for Example 1: for `f(r) = β r^σ` (`β > 0`, `σ ≥ 0`),
`r₀(x) = [k √(2/c) / (β cosh(k x + q))]^(1/(σ+1))` globally solves the 2D NLSE `(eq08ac)`. -/
theorem example1_powerLaw_solvesNLSE2D {a b c k q B C β σ : ℝ}
    (hβ : 0 < β) (hσ : 0 ≤ σ) (hc : 0 < c) (hk : 0 < k) (hb : 0 ≤ b + k ^ 2)
    (hB : B = Real.sqrt (b + k ^ 2) ∨ B = -Real.sqrt (b + k ^ 2)) :
    let r₀ : ℝ → ℝ :=
      fun x ↦ (k * Real.sqrt (2 / c) / (β * Real.cosh (k * x + q))) ^ (1 / (σ + 1))
    SolvesNLSE2D (fun r ↦ β * r ^ σ)
      (fun r ↦ a + b * β * r ^ σ + c * β ^ 3 * r ^ (3 * σ + 2))
      (polarWave (fun x _ _ ↦ r₀ x) (fun _ y t ↦ a * t + B * y + C)) := by
  intro r₀
  have hσ1 : 0 < σ + 1 := by linarith
  have hbase_pos : ∀ x, 0 < k * Real.sqrt (2 / c) / (β * Real.cosh (k * x + q)) := fun x ↦
    div_pos (mul_pos hk (Real.sqrt_pos.mpr (div_pos two_pos hc)))
      (mul_pos hβ (lt_of_lt_of_le zero_lt_one (Real.one_le_cosh _)))
  have hr_pos : ∀ x, 0 < r₀ x := fun x ↦ Real.rpow_pos_of_pos (hbase_pos x) _
  have hr_eq : ∀ x, r₀ x * (β * r₀ x ^ σ) = k * Real.sqrt (2 / c) / Real.cosh (k * x + q) := by
    intro x
    have hpow : r₀ x * r₀ x ^ σ = k * Real.sqrt (2 / c) / (β * Real.cosh (k * x + q)) := by
      nth_rw 1 [← Real.rpow_one (r₀ x)]
      rw [← Real.rpow_add (hr_pos x), show (1 : ℝ) + σ = σ + 1 by ring]
      dsimp only [r₀]
      rw [← Real.rpow_mul (hbase_pos x).le, one_div_mul_cancel hσ1.ne', Real.rpow_one]
    calc r₀ x * (β * r₀ x ^ σ) = β * (r₀ x * r₀ x ^ σ) := by ring
      _ = β * (k * Real.sqrt (2 / c) / (β * Real.cosh (k * x + q))) := by rw [hpow]
      _ = k * Real.sqrt (2 / c) / Real.cosh (k * x + q) := by
        field_simp [hβ.ne', cosh_affine_ne_zero k q x]
  have hsol := example1_solvesNLSE2D (f := fun r ↦ β * r ^ σ) (r₀ := r₀) (a := a) (C := C)
    hc hk.ne' hb hB (fun x ↦ (hr_pos x).le) hr_eq
  rw [solvesNLSE2D_iff] at hsol ⊢; dsimp only at hsol ⊢
  intro x y t
  have hspec := hsol x y t
  have hnorm : ‖polarWave (fun x' _ _ ↦ r₀ x') (fun _ y' t' ↦ a * t' + B * y' + C) x y t‖ =
      r₀ x := norm_polarWave_of_nonneg (hr_pos x).le
  have hg_eq : a + b * (β * r₀ x ^ σ) + c * r₀ x ^ 2 * (β * r₀ x ^ σ) ^ 3 =
      a + b * β * r₀ x ^ σ + c * β ^ 3 * r₀ x ^ (3 * σ + 2) := by
    have hrpow : r₀ x ^ 2 * (r₀ x ^ σ) ^ 3 = r₀ x ^ (3 * σ + 2) := by
      rw [← Real.rpow_natCast (r₀ x) 2, ← Real.rpow_natCast (r₀ x ^ σ) 3,
        ← Real.rpow_mul (hr_pos x).le, ← Real.rpow_add (hr_pos x)]
      congr 1; push_cast; ring
    calc a + b * (β * r₀ x ^ σ) + c * r₀ x ^ 2 * (β * r₀ x ^ σ) ^ 3
        = a + b * β * r₀ x ^ σ + c * β ^ 3 * (r₀ x ^ 2 * (r₀ x ^ σ) ^ 3) := by ring
      _ = a + b * β * r₀ x ^ σ + c * β ^ 3 * r₀ x ^ (3 * σ + 2) := by rw [hrpow]
  rw [hnorm]; rwa [hnorm, hg_eq] at hspec

/-- Equation `(eq08db)` (Example 2): for `h = (p cosh²(kx + q))⁻¹`, `h'' = 4 k² h - 6 k² p h²`. -/
theorem example2_profile_second_deriv {p k q x : ℝ} (hp : p ≠ 0) :
    deriv (deriv (fun x' ↦ (p * Real.cosh (k * x' + q) ^ 2)⁻¹)) x =
      4 * k ^ 2 * (p * Real.cosh (k * x + q) ^ 2)⁻¹ -
        6 * k ^ 2 * p * (p * Real.cosh (k * x + q) ^ 2)⁻¹ ^ 2 := by
  have h := inv_cosh_pow_second_deriv (p := p) (k := k) (q := q) (x := x) hp 2 (by decide)
  rw [h]; norm_num; field_simp [hp, cosh_affine_ne_zero k q x]

/-- Fraction form of `(eq08db)`: `h'' = 4 k² / (p cosh²(k x + q)) - 6 k² / (p cosh⁴(k x + q))`. -/
theorem example2_profile_second_deriv_frac {p k q x : ℝ} (hp : p ≠ 0) :
    deriv (deriv (fun x' ↦ (p * Real.cosh (k * x' + q) ^ 2)⁻¹)) x =
      4 * k ^ 2 / (p * Real.cosh (k * x + q) ^ 2) -
        6 * k ^ 2 / (p * Real.cosh (k * x + q) ^ 4) := by
  rw [example2_profile_second_deriv hp]; field_simp [hp, cosh_affine_ne_zero k q x]

/-- Example 2 (`(eq08dc)–(eq08dd)`): `r₀(x) f(r₀(x)) = 6 k² / (c cosh²(k x + q))` with
`0 ≤ r₀`, `B = ±√(b + 4 k²)` solves `i w_t + Δ[f(|w|)w] + [a + b f + c |w| f²] w = 0`. -/
theorem example2_solvesNLSE2D {f r₀ : ℝ → ℝ} {a b c k q B C : ℝ}
    (hc : c ≠ 0) (hk : k ≠ 0) (hb : 0 ≤ b + 4 * k ^ 2)
    (hB : B = Real.sqrt (b + 4 * k ^ 2) ∨ B = -Real.sqrt (b + 4 * k ^ 2))
    (hr_nonneg : ∀ x, 0 ≤ r₀ x)
    (hr_eq : ∀ x, r₀ x * f (r₀ x) = 6 * k ^ 2 / (c * Real.cosh (k * x + q) ^ 2)) :
    SolvesNLSE2D f (fun r ↦ a + b * f r + c * r * f r ^ 2)
      (polarWave (fun x _ _ ↦ r₀ x) (fun _ y t ↦ a * t + B * y + C)) := by
  let p : ℝ := c / (6 * k ^ 2)
  have hh_eq : ∀ x, r₀ x * f (r₀ x) = (p * Real.cosh (k * x + q) ^ 2)⁻¹ := fun x ↦ by
    rw [hr_eq x]; dsimp [p]; field_simp [hc, hk, cosh_affine_ne_zero k q x]
  have hr_ne : ∀ x, r₀ x ≠ 0 := fun x h0 ↦ div_ne_zero
    (mul_ne_zero (by norm_num : (6 : ℝ) ≠ 0) (pow_ne_zero 2 hk))
    (mul_ne_zero hc (pow_ne_zero 2 (cosh_affine_ne_zero k q x)))
    (by simpa [h0] using (hr_eq x).symm)
  refine semiInverse_solvesNLSE2D a B C hr_nonneg hr_ne (contDiff_inv_cosh_affine_pow p k q 2)
    hh_eq fun x ↦ ?_
  have hB_sq : B ^ 2 = b + 4 * k ^ 2 := by rcases hB with rfl | rfl <;> simp [Real.sq_sqrt hb]
  have hc_eq : 6 * k ^ 2 * p = c := by dsimp [p]; field_simp [hk]
  have hp0 : p ≠ 0 := div_ne_zero hc (mul_ne_zero (by norm_num) (pow_ne_zero 2 hk))
  rw [example2_profile_second_deriv hp0, hB_sq, hc_eq, ← hh_eq x]; field_simp [hr_ne x]; ring

/-- Existence and uniqueness of the positive soliton amplitude `r₀(x)` in `(eq08dd)` under
`(eq600)`. -/
theorem example2_amplitude_exists_unique {f : ℝ → ℝ} {c k q : ℝ}
    (hc : 0 < c) (hk : k ≠ 0) (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_nonneg : ∀ r, 0 ≤ r → 0 ≤ f r) (hf_mono : MonotoneOn f (Set.Ici 0))
    (hf_ne : ∃ r₀, 0 ≤ r₀ ∧ f r₀ ≠ 0) :
    ∀ x, ∃! r, 0 < r ∧ r * f r = 6 * k ^ 2 / (c * Real.cosh (k * x + q) ^ 2) := fun x ↦ by
  have hH : 0 < 6 * k ^ 2 / (c * Real.cosh (k * x + q) ^ 2) :=
    div_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hk))
      (mul_pos hc (sq_pos_of_ne_zero (cosh_affine_ne_zero k q x)))
  obtain ⟨r, ⟨hr0, hreq⟩, hu⟩ := eq600_existsUnique_of_pos hf_cont hf_nonneg hf_mono hf_ne hH
  have hr_pos : 0 < r := lt_of_le_of_ne hr0 fun h0 ↦ by
    rw [← h0, zero_mul] at hreq; exact hH.ne hreq
  exact ⟨r, ⟨hr_pos, hreq⟩, fun r' ⟨hr', hreq'⟩ ↦ hu r' ⟨hr'.le, hreq'⟩⟩

/-- Qualitative properties of Example 2: decay to `0` at `±∞`, exponential bound when `0 < f 0`,
and unique strict maximum at `-q / k`. -/
theorem example2_soliton_qualitative {f r₀ : ℝ → ℝ} {c k q : ℝ}
    (hc : 0 < c) (hk : k ≠ 0) (hf_pos : ∀ r, 0 < r → 0 < f r)
    (hf_mono : MonotoneOn f (Set.Ici 0)) (hr_pos : ∀ x, 0 < r₀ x)
    (hr_eq : ∀ x, r₀ x * f (r₀ x) = 6 * k ^ 2 / (c * Real.cosh (k * x + q) ^ 2)) :
    (0 < f 0 → ∀ x, r₀ x ≤ (4 * (6 * k ^ 2 / c) / f 0) * Real.exp (-2 * |k * x + q|)) ∧
      Tendsto r₀ atTop (nhds 0) ∧ Tendsto r₀ atBot (nhds 0) ∧
      r₀ (-q / k) * f (r₀ (-q / k)) = 6 * k ^ 2 / c ∧
      (∀ x, x ≠ -q / k → r₀ x < r₀ (-q / k)) := by
  have hH₀ : 0 < 6 * k ^ 2 / c := div_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hk)) hc
  simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using
    implicit_cosh_soliton_qualitative_pos (m := 2) hH₀ hk (by decide)
      hf_pos hf_mono hr_pos (fun x ↦ by rw [hr_eq x]; ring)

end Examples12

section Example3

/-- Equation `(eq401)` (Example 3, Gaussian profile): for `h(x) = k exp(-λ x²)` with `k > 0`,
`h'' = -h (4 λ log h + 2 λ - 4 λ log k)`. -/
theorem example3_profile_second_deriv {k lam x : ℝ} (hk : 0 < k) :
    deriv (deriv (fun x' ↦ k * Real.exp (-lam * x' ^ 2))) x =
      -(k * Real.exp (-lam * x ^ 2)) *
        (4 * lam * Real.log (k * Real.exp (-lam * x ^ 2)) + 2 * lam - 4 * lam * Real.log k) := by
  have he1 : ∀ s, HasDerivAt (fun t ↦ k * Real.exp (-lam * t ^ 2))
      (k * Real.exp (-lam * s ^ 2) * (-2 * lam * s)) s := fun s ↦ by
    have harg : HasDerivAt (fun t : ℝ ↦ -lam * t ^ 2) (-2 * lam * s) s := by
      simpa [mul_assoc] using (((hasDerivAt_id s).fun_pow 2).const_mul (-lam)).congr_deriv
        (by norm_num; ring)
    exact ((harg.exp).const_mul k).congr_deriv (by ring)
  rw [show deriv (fun t ↦ k * Real.exp (-lam * t ^ 2)) =
      fun s ↦ k * Real.exp (-lam * s ^ 2) * (-2 * lam * s) from funext fun s ↦ (he1 s).deriv]
  have hlin : HasDerivAt (fun s : ℝ ↦ -2 * lam * s) (-2 * lam) x := by
    simpa using (hasDerivAt_id x).const_mul (-2 * lam)
  rw [((he1 x).fun_mul hlin).deriv, Real.log_mul hk.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- Example 3 (`(eq400)–(eq420)`, parametric form): for arbitrary `A, B, C, λ` and `k > 0`,
`r₀(x) f(r₀(x)) = k exp(-λ x²)` globally solves the logarithmic-potential 2D NLSE. -/
theorem example3_solvesNLSE2D_of_params {f r₀ : ℝ → ℝ} {A B C k lam : ℝ}
    (hk : 0 < k) (hr_nonneg : ∀ x, 0 ≤ r₀ x)
    (hr_eq : ∀ x, r₀ x * f (r₀ x) = k * Real.exp (-lam * x ^ 2)) :
    SolvesNLSE2D f
      (fun r ↦ A + (B ^ 2 + 2 * lam - 4 * lam * Real.log k) * f r +
        4 * lam * f r * Real.log (r * f r))
      (polarWave (fun x _ _ ↦ r₀ x) (fun _ y t ↦ A * t + B * y + C)) := by
  have hr_ne : ∀ x, r₀ x ≠ 0 := fun x h0 ↦
    (mul_pos hk (Real.exp_pos (-lam * x ^ 2))).ne' (by simpa [h0] using (hr_eq x).symm)
  have hsmooth : ContDiff ℝ 2 (fun x ↦ k * Real.exp (-lam * x ^ 2)) :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.pow 2)))
  refine semiInverse_solvesNLSE2D A B C hr_nonneg hr_ne hsmooth hr_eq fun x ↦ ?_
  rw [example3_profile_second_deriv hk, ← hr_eq x]
  field_simp [hr_ne x]; ring

/-- Example 3 (`(eq420)`, `(a, b, c)` form): with `λ = c / 4`, `0 < k`, and
`B = ±√(b - 2 λ + 4 λ log k)`, the Gaussian profile solves
`i w_t + Δ[f(|w|)w] + [a + b f(|w|) + c f(|w|) log(|w| f(|w|))] w = 0`. -/
theorem example3_solvesNLSE2D {f r₀ : ℝ → ℝ} {a b c k B C : ℝ}
    (hk : 0 < k) (hb : 0 ≤ b - 2 * (c / 4) + 4 * (c / 4) * Real.log k)
    (hB : B = Real.sqrt (b - 2 * (c / 4) + 4 * (c / 4) * Real.log k) ∨
      B = -Real.sqrt (b - 2 * (c / 4) + 4 * (c / 4) * Real.log k))
    (hr_nonneg : ∀ x, 0 ≤ r₀ x)
    (hr_eq : ∀ x, r₀ x * f (r₀ x) = k * Real.exp (-(c / 4) * x ^ 2)) :
    SolvesNLSE2D f (fun r ↦ a + b * f r + c * f r * Real.log (r * f r))
      (polarWave (fun x _ _ ↦ r₀ x) (fun _ y t ↦ a * t + B * y + C)) := by
  have hB_sq : B ^ 2 = b - 2 * (c / 4) + 4 * (c / 4) * Real.log k := by
    rcases hB with rfl | rfl <;> simp [Real.sq_sqrt hb]
  have hsol := example3_solvesNLSE2D_of_params (A := a) (B := B) (C := C) (lam := c / 4)
    hk hr_nonneg hr_eq
  have hg : (fun r ↦ a + (B ^ 2 + 2 * (c / 4) - 4 * (c / 4) * Real.log k) * f r +
      4 * (c / 4) * f r * Real.log (r * f r)) =
      fun r ↦ a + b * f r + c * f r * Real.log (r * f r) := funext fun r ↦ by
    rw [hB_sq]; ring
  rwa [hg] at hsol

/-- Existence and uniqueness of the positive Gaussian soliton amplitude `r₀(x)` in `(eq420)`
under `(eq600)`. -/
theorem example3_amplitude_exists_unique {f : ℝ → ℝ} {k lam : ℝ}
    (hk : 0 < k) (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_nonneg : ∀ r, 0 ≤ r → 0 ≤ f r) (hf_mono : MonotoneOn f (Set.Ici 0))
    (hf_ne : ∃ r₀, 0 ≤ r₀ ∧ f r₀ ≠ 0) :
    ∀ x, ∃! r, 0 < r ∧ r * f r = k * Real.exp (-lam * x ^ 2) := fun x ↦ by
  have hH : 0 < k * Real.exp (-lam * x ^ 2) := mul_pos hk (Real.exp_pos _)
  obtain ⟨r, ⟨hr0, hreq⟩, hu⟩ := eq600_existsUnique_of_pos hf_cont hf_nonneg hf_mono hf_ne hH
  have hr_pos : 0 < r := lt_of_le_of_ne hr0 fun h0 ↦ by
    rw [← h0, zero_mul] at hreq; exact hH.ne hreq
  exact ⟨r, ⟨hr_pos, hreq⟩, fun r' ⟨hr', hreq'⟩ ↦ hu r' ⟨hr'.le, hreq'⟩⟩

/-- Qualitative properties of Example 3 (`(eq420)`): unique strict maximum at `x = 0`, Gaussian
decay bound when `0 < f 0`, and `r₀(x) → 0` as `x → ±∞` whenever `∀ r > 0, 0 < f r`. -/
theorem example3_soliton_qualitative {f r₀ : ℝ → ℝ} {k lam : ℝ}
    (hk : 0 < k) (hlam : 0 < lam)
    (hf_nonneg : ∀ r, 0 ≤ r → 0 ≤ f r) (hf_mono : MonotoneOn f (Set.Ici 0))
    (hr_pos : ∀ x, 0 < r₀ x) (hr_eq : ∀ x, r₀ x * f (r₀ x) = k * Real.exp (-lam * x ^ 2)) :
    (0 < f 0 → ∀ x, r₀ x ≤ (k / f 0) * Real.exp (-lam * x ^ 2)) ∧
      ((∀ r, 0 < r → 0 < f r) → Tendsto r₀ atTop (nhds 0) ∧ Tendsto r₀ atBot (nhds 0)) ∧
      r₀ 0 * f (r₀ 0) = k ∧ (∀ x, x ≠ 0 → r₀ x < r₀ 0) := by
  have hΦ_mono := monotoneOn_mul_self_of_eq600 hf_nonneg hf_mono
  have h_bound : 0 < f 0 → ∀ x, r₀ x ≤ (k / f 0) * Real.exp (-lam * x ^ 2) := fun hf0 x ↦ by
    have h1 : r₀ x * f 0 ≤ k * Real.exp (-lam * x ^ 2) :=
      (mul_le_mul_of_nonneg_left (hf_mono le_rfl (hr_pos x).le (hr_pos x).le)
        (hr_pos x).le).trans (hr_eq x).le
    calc r₀ x ≤ k * Real.exp (-lam * x ^ 2) / f 0 := (le_div_iff₀ hf0).mpr h1
      _ = (k / f 0) * Real.exp (-lam * x ^ 2) := by ring
  have h_lim : (∀ r, 0 < r → 0 < f r) →
      Tendsto r₀ atTop (nhds 0) ∧ Tendsto r₀ atBot (nhds 0) := fun hf_pos ↦ by
    have hΦ_strict := strictMonoOn_mul_self_of_pos hf_pos hf_mono
    have hsq_top : Tendsto (fun x : ℝ ↦ x ^ 2) atTop atTop :=
      Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)
    have hsq_bot : Tendsto (fun x : ℝ ↦ x ^ 2) atBot atTop := by
      simpa [Function.comp_def, neg_sq] using hsq_top.comp Filter.tendsto_neg_atBot_atTop
    have go : ∀ (L : Filter ℝ), Tendsto (fun x : ℝ ↦ x ^ 2) L atTop →
        Tendsto r₀ L (nhds 0) := fun L hL ↦ by
      have hneg : Tendsto (fun x : ℝ ↦ -lam * x ^ 2) L atBot := by
        simpa [Function.comp_def, neg_mul] using
          Filter.tendsto_neg_atTop_atBot.comp (hL.const_mul_atTop hlam)
      refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      filter_upwards [(Metric.tendsto_nhds.mp (by simpa using
        (Real.tendsto_exp_atBot.comp hneg).const_mul k :
        Tendsto (fun x ↦ k * Real.exp (-lam * x ^ 2)) L (nhds 0)))
        (ε * f ε) (mul_pos hε (hf_pos ε hε))] with x hx
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hx
      rw [Real.dist_eq, sub_zero, abs_of_pos (hr_pos x)]
      exact (hΦ_strict.lt_iff_lt (hr_pos x).le hε.le).mp (by rw [hr_eq x]; exact hx)
    exact ⟨go atTop hsq_top, go atBot hsq_bot⟩
  have h_max0 : r₀ 0 * f (r₀ 0) = k := by simpa using hr_eq 0
  refine ⟨h_bound, h_lim, h_max0, fun x hne ↦ ?_⟩
  have hlt : r₀ x * f (r₀ x) < r₀ 0 * f (r₀ 0) := by
    rw [hr_eq x, h_max0]
    have hexp : Real.exp (-lam * x ^ 2) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_ne_zero hne])
    nlinarith
  by_contra hge
  exact hlt.not_ge (hΦ_mono (hr_pos 0).le (hr_pos x).le (not_lt.mp hge))

/-- Explicit power-law solution for Example 3 (`(eq500)` + `(eq420)`): for `f(r) = β r^σ`
(`β > 0`, `σ ≥ 0`, `k > 0`), `r₀(x) = (k / β)^(1/(σ+1)) exp(-(λ / (σ + 1)) x²)` satisfies
`r₀(x) f(r₀(x)) = k exp(-λ x²)` and globally solves the 2D NLSE of Example 3. -/
theorem example3_powerLaw_solvesNLSE2D {A B C k lam β σ : ℝ}
    (hβ : 0 < β) (hσ : 0 ≤ σ) (hk : 0 < k) :
    let f : ℝ → ℝ := fun r ↦ β * r ^ σ
    let r₀ : ℝ → ℝ :=
      fun x ↦ (k / β) ^ (1 / (σ + 1)) * Real.exp (-(lam / (σ + 1)) * x ^ 2)
    (∀ x, 0 < r₀ x ∧ r₀ x * f (r₀ x) = k * Real.exp (-lam * x ^ 2)) ∧
      SolvesNLSE2D f
        (fun r ↦ A + (B ^ 2 + 2 * lam - 4 * lam * Real.log k) * f r +
          4 * lam * f r * Real.log (r * f r))
        (polarWave (fun x _ _ ↦ r₀ x) (fun _ y t ↦ A * t + B * y + C)) := by
  intro f r₀
  have hσ1 : 0 < σ + 1 := by linarith
  have hr_pos : ∀ x, 0 < r₀ x := fun x ↦
    mul_pos (Real.rpow_pos_of_pos (div_pos hk hβ) _) (Real.exp_pos _)
  have hr_eq : ∀ x, r₀ x * f (r₀ x) = k * Real.exp (-lam * x ^ 2) := fun x ↦ by
    have h1 : r₀ x * r₀ x ^ σ = (k / β) * Real.exp (-lam * x ^ 2) := by
      nth_rw 1 [← Real.rpow_one (r₀ x)]
      rw [← Real.rpow_add (hr_pos x), show (1 : ℝ) + σ = σ + 1 by ring]
      dsimp only [r₀]
      rw [Real.mul_rpow (Real.rpow_pos_of_pos (div_pos hk hβ) _).le (Real.exp_pos _).le,
        ← Real.rpow_mul (div_pos hk hβ).le, one_div_mul_cancel hσ1.ne', Real.rpow_one,
        ← Real.exp_mul]
      congr 2; field_simp [hσ1.ne']
    calc r₀ x * f (r₀ x) = β * (r₀ x * r₀ x ^ σ) := by dsimp [f]; ring
      _ = β * ((k / β) * Real.exp (-lam * x ^ 2)) := by rw [h1]
      _ = k * Real.exp (-lam * x ^ 2) := by field_simp [hβ.ne']
  exact ⟨fun x ↦ ⟨hr_pos x, hr_eq x⟩,
    example3_solvesNLSE2D_of_params hk (fun x ↦ (hr_pos x).le) hr_eq⟩

end Example3

section Example4

/-- Equation `(eq101)` (Example 4, periodic profile): for `h(x) = a + b sin(k x + c)`,
`h''(x) = a k² - k² h(x)`. -/
theorem example4_profile_second_deriv (a b c k x : ℝ) :
    deriv (deriv (fun x' ↦ a + b * Real.sin (k * x' + c))) x =
      a * k ^ 2 - k ^ 2 * (a + b * Real.sin (k * x + c)) := by
  have hs : ∀ s, HasDerivAt (fun t ↦ a + b * Real.sin (k * t + c))
      (b * k * Real.cos (k * s + c)) s := fun s ↦ by
    have h1 := ((Real.hasDerivAt_sin (k * s + c)).comp s (hasDerivAt_affine k c s)).const_mul b
    exact (h1.const_add a).congr_deriv (by ring)
  rw [show deriv (fun t ↦ a + b * Real.sin (k * t + c)) =
      fun s ↦ b * k * Real.cos (k * s + c) from funext fun s ↦ (hs s).deriv]
  have hc : HasDerivAt (fun s ↦ b * k * Real.cos (k * s + c))
      (b * k * (-Real.sin (k * x + c) * k)) x :=
    ((Real.hasDerivAt_cos (k * x + c)).comp x (hasDerivAt_affine k c x)).const_mul (b * k)
  rw [hc.deriv]; ring

/-- Example 4 (`(eq100)–(eq102)`): for `a > b > 0` and `r₀(x) f(r₀(x)) = a + b sin(k x + c)`,
`polarWave` solves the 2D NLSE with `g(r) = A - a k² r⁻¹ + (B² + k²) f(r)` unconditionally for
all `A, B, C`. -/
theorem example4_solvesNLSE2D {f r₀ : ℝ → ℝ} {A B C a b c k : ℝ}
    (hb : 0 < b) (hab : b < a) (hr_nonneg : ∀ x, 0 ≤ r₀ x)
    (hr_eq : ∀ x, r₀ x * f (r₀ x) = a + b * Real.sin (k * x + c)) :
    SolvesNLSE2D f (fun r ↦ A - a * k ^ 2 * r⁻¹ + (B ^ 2 + k ^ 2) * f r)
      (polarWave (fun x _ _ ↦ r₀ x) (fun _ y t ↦ A * t + B * y + C)) := by
  have hh_pos : ∀ x, 0 < a + b * Real.sin (k * x + c) := fun x ↦ by
    nlinarith [Real.neg_one_le_sin (k * x + c)]
  have hr_ne : ∀ x, r₀ x ≠ 0 := fun x h0 ↦
    (hh_pos x).ne' (by simpa [h0] using (hr_eq x).symm)
  have hsmooth : ContDiff ℝ 2 (fun x ↦ a + b * Real.sin (k * x + c)) :=
    contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_affine k c)))
  refine semiInverse_solvesNLSE2D A B C hr_nonneg hr_ne hsmooth hr_eq fun x ↦ ?_
  rw [example4_profile_second_deriv, ← hr_eq x]
  field_simp [hr_ne x]; ring

/-- Existence and uniqueness of the positive periodic amplitude `r₀(x)` in Example 4 under
`(eq600)` when `a > b > 0`. -/
theorem example4_amplitude_exists_unique {f : ℝ → ℝ} {a b c k : ℝ}
    (hb : 0 < b) (hab : b < a) (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_nonneg : ∀ r, 0 ≤ r → 0 ≤ f r) (hf_mono : MonotoneOn f (Set.Ici 0))
    (hf_ne : ∃ r₀, 0 ≤ r₀ ∧ f r₀ ≠ 0) :
    ∀ x, ∃! r, 0 < r ∧ r * f r = a + b * Real.sin (k * x + c) := fun x ↦ by
  have hH : 0 < a + b * Real.sin (k * x + c) := by nlinarith [Real.neg_one_le_sin (k * x + c)]
  obtain ⟨r, ⟨hr0, hreq⟩, hu⟩ := eq600_existsUnique_of_pos hf_cont hf_nonneg hf_mono hf_ne hH
  have hr_pos : 0 < r := lt_of_le_of_ne hr0 fun h0 ↦ by
    rw [← h0, zero_mul] at hreq; exact hH.ne hreq
  exact ⟨r, ⟨hr_pos, hreq⟩, fun r' ⟨hr', hreq'⟩ ↦ hu r' ⟨hr'.le, hreq'⟩⟩

/-- Characterization of the literally printed 1D equation `(eq51)` in Example 4: replacing the
2D Laplacian `Δ` by `[f(|u|) u]_{xx}` omits the `-B² h` contribution from `∂_{yy}`, so `(eq51)`
holds at `(x, y, t)` if and only if `B² (r₀(x) f(r₀(x))) = 0`. -/
theorem example4_eq51_iff {f r₀ : ℝ → ℝ} {A B C a b c k x y t : ℝ}
    (hb : 0 < b) (hab : b < a) (hr_nonneg : ∀ x', 0 ≤ r₀ x')
    (hr_eq : ∀ x', r₀ x' * f (r₀ x') = a + b * Real.sin (k * x' + c)) :
    let u := polarWave (fun x' _ _ ↦ r₀ x') (fun _ y' t' ↦ A * t' + B * y' + C)
    (Complex.I * pdt u x y t +
        pdx (pdx (fun x' y' t' ↦ (f ‖u x' y' t'‖ : ℂ) * u x' y' t')) x y t +
        ((A - a * k ^ 2 * ‖u x y t‖⁻¹ + (B ^ 2 + k ^ 2) * f ‖u x y t‖ : ℝ) : ℂ) *
          u x y t = 0) ↔
      B ^ 2 * (r₀ x * f (r₀ x)) = 0 := by
  intro u
  let E : ℂ := Complex.exp (((A * t + B * y + C : ℝ) : ℂ) * Complex.I)
  have hh_pos : ∀ x', 0 < a + b * Real.sin (k * x' + c) := fun x' ↦ by
    nlinarith [Real.neg_one_le_sin (k * x' + c)]
  have hr_ne : r₀ x ≠ 0 := fun h0 ↦ (hh_pos x).ne' (by simpa [h0] using (hr_eq x).symm)
  have hdt : pdt u x y t = (r₀ x : ℂ) * ((A : ℂ) * Complex.I) * E := by
    rw [pdt_apply]
    have hfun : (fun t' : ℝ ↦ u x y t') =
        fun t' ↦ (r₀ x : ℂ) * Complex.exp (((A * t' + B * y + C : ℝ) : ℂ) * Complex.I) :=
      funext fun t' ↦ polarWave_apply _ _ x y t'
    have h1 : HasDerivAt (fun t' : ℝ ↦ A * t' + B * y + C) A t := by
      simpa [add_assoc] using hasDerivAt_affine A (B * y + C) t
    rw [hfun]
    exact ((((h1.ofReal_comp.mul_const Complex.I).cexp).const_mul (r₀ x : ℂ)).congr_deriv
      (by dsimp [E]; ring)).deriv
  have hxx : pdx (pdx (fun x' y' t' ↦ (f ‖u x' y' t'‖ : ℂ) * u x' y' t')) x y t =
      ((a * k ^ 2 - k ^ 2 * (r₀ x * f (r₀ x)) : ℝ) : ℂ) * E := by
    have hfun : (fun x' ↦ (f ‖u x' y t‖ : ℂ) * u x' y t) =
        fun x' ↦ ((a + b * Real.sin (k * x' + c) : ℝ) : ℂ) * E := funext fun x' ↦ by
      dsimp only [u]
      rw [norm_polarWave_of_nonneg (hr_nonneg x'), polarWave_apply]
      have h1 : (f (r₀ x') : ℂ) * (r₀ x' : ℂ) = ((a + b * Real.sin (k * x' + c) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, mul_comm, hr_eq x']
      rw [← mul_assoc, h1]
    have hsmooth : ContDiff ℝ 2 (fun x' ↦ a + b * Real.sin (k * x' + c)) :=
      contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_affine k c)))
    have hH := contDiffOn_open_hasDerivAt_second isOpen_univ hsmooth.contDiffOn (Set.mem_univ x)
    have h2 : deriv (deriv (fun x' ↦ (f ‖u x' y t‖ : ℂ) * u x' y t)) x =
        ((deriv (deriv (fun x' ↦ a + b * Real.sin (k * x' + c))) x : ℝ) : ℂ) * E := by
      rw [hfun]
      have hd1 : deriv (fun x' ↦ ((a + b * Real.sin (k * x' + c) : ℝ) : ℂ) * E) =
          fun x' ↦ ((deriv (fun s ↦ a + b * Real.sin (k * s + c)) x' : ℝ) : ℂ) * E :=
        funext fun x' ↦ (((hH.1 x' (Set.mem_univ x')).ofReal_comp).mul_const E).deriv
      rw [hd1]
      exact ((hH.2.ofReal_comp).mul_const E).deriv
    rw [pdx_apply, show (fun x' ↦ pdx (fun x'' y' t' ↦ (f ‖u x'' y' t'‖ : ℂ) * u x'' y' t')
      x' y t) = deriv (fun x' ↦ (f ‖u x' y t‖ : ℂ) * u x' y t) from
      funext fun x' ↦ pdx_apply _ x' y t, h2, example4_profile_second_deriv, ← hr_eq x]
  have hnorm : ‖u x y t‖ = r₀ x := norm_polarWave_of_nonneg (hr_nonneg x)
  have hres : Complex.I * pdt u x y t +
      pdx (pdx (fun x' y' t' ↦ (f ‖u x' y' t'‖ : ℂ) * u x' y' t')) x y t +
      ((A - a * k ^ 2 * ‖u x y t‖⁻¹ + (B ^ 2 + k ^ 2) * f ‖u x y t‖ : ℝ) : ℂ) * u x y t =
      ((B ^ 2 * (r₀ x * f (r₀ x)) : ℝ) : ℂ) * E := by
    rw [hdt, hxx, hnorm]; dsimp only [u]; rw [polarWave_apply]
    have hE : Complex.exp (((A * t + B * y + C : ℝ) : ℂ) * Complex.I) = E := rfl
    rw [hE]
    have hcancel : (r₀ x : ℂ)⁻¹ * (r₀ x : ℂ) = 1 :=
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hr_ne)
    push_cast
    linear_combination (A : ℂ) * (r₀ x : ℂ) * E * Complex.I_sq -
      (a : ℂ) * (k : ℂ) ^ 2 * E * hcancel
  rw [hres, mul_eq_zero, Complex.ofReal_eq_zero]
  exact ⟨fun h ↦ h.resolve_right (Complex.exp_ne_zero _), Or.inl⟩

/-- Concrete counterexample to the literally printed 1D equation `(eq51)` in Example 4:
for `f ≡ 1`, `a = 2`, `b = 1`, `c = 0`, `k = 1`, `A = 0`, `B = 1`, `C = 0`, the residual at
`(0, 0, 0)` is nonzero. -/
theorem example4_eq51_counterexample :
    let f : ℝ → ℝ := fun _ ↦ 1
    let r₀ : ℝ → ℝ := fun x ↦ 2 + Real.sin x
    let u := polarWave (fun x _ _ ↦ r₀ x) (fun _ y t ↦ 0 * t + 1 * y + 0)
    (∀ x, 0 ≤ r₀ x ∧ r₀ x * f (r₀ x) = 2 + 1 * Real.sin (1 * x + 0)) ∧
      Complex.I * pdt u 0 0 0 +
        pdx (pdx (fun x' y' t' ↦ (f ‖u x' y' t'‖ : ℂ) * u x' y' t')) 0 0 0 +
        ((0 - 2 * 1 ^ 2 * ‖u 0 0 0‖⁻¹ + (1 ^ 2 + 1 ^ 2) * f ‖u 0 0 0‖ : ℝ) : ℂ) *
          u 0 0 0 ≠ 0 := by
  intro f r₀ u
  have hr : ∀ x, 0 ≤ r₀ x ∧ r₀ x * f (r₀ x) = 2 + 1 * Real.sin (1 * x + 0) := fun x ↦ by
    dsimp [f, r₀]
    exact ⟨by linarith [Real.neg_one_le_sin x], by simp⟩
  refine ⟨hr, ?_⟩
  have hiff := example4_eq51_iff (f := f) (r₀ := r₀) (A := 0) (B := 1) (C := 0)
    (a := 2) (b := 1) (c := 0) (k := 1) (x := 0) (y := 0) (t := 0)
    zero_lt_one (by norm_num) (fun x ↦ (hr x).1) (fun x ↦ (hr x).2)
  dsimp only at hiff
  dsimp only [u]
  rw [ne_eq, hiff]
  dsimp [f, r₀]; norm_num

end Example4

section Example5

/-- Example 5 (`(eq900)`): for `a ≠ 0` and `C₂ ≠ 0`, `h(x) = (6 / a) ℘(x + C₁, 0, C₂)` is `C^2`
and satisfies `h''(x) = a h(x)²` at every point `x` with `x + C₁ ∉ weierstrassPoleSet 0 C₂`. -/
theorem example5_weierstrass_second_deriv {a C₁ C₂ x : ℝ} (ha : a ≠ 0) (hC₂ : C₂ ≠ 0)
    (hx : x + C₁ ∉ Real.weierstrassPoleSet 0 C₂) :
    ContDiffAt ℝ 2 (fun x' ↦ (6 / a) * Real.weierstrassP (x' + C₁) 0 C₂) x ∧
      deriv (deriv (fun x' ↦ (6 / a) * Real.weierstrassP (x' + C₁) 0 C₂)) x =
        a * ((6 / a) * Real.weierstrassP (x + C₁) 0 C₂) ^ 2 := by
  have hΔ : (0 : ℝ) ^ 3 - 27 * C₂ ^ 2 ≠ 0 := Real.equianharmonic_discriminant_ne_zero hC₂
  let P : ℝ → ℝ := fun y ↦ Real.weierstrassP y 0 C₂
  have hcdP : ContDiffAt ℝ ⊤ P (x + C₁) := Real.contDiffAt_weierstrassP hΔ hx
  have hcd : ContDiffAt ℝ 2 (fun x' ↦ (6 / a) * P (x' + C₁)) x := by
    have htop : ContDiffAt ℝ ⊤ (fun x' ↦ (6 / a) * P (x' + C₁)) x :=
      contDiffAt_const.mul (hcdP.comp x (contDiffAt_id.add contDiffAt_const))
    exact htop.of_le le_top
  refine ⟨hcd, ?_⟩
  have hU_open : IsOpen {x' : ℝ | x' + C₁ ∉ Real.weierstrassPoleSet 0 C₂} :=
    (Real.isOpen_compl_weierstrassPoleSet 0 C₂).preimage (continuous_id.add continuous_const)
  have hd1_ev : deriv (fun x' ↦ (6 / a) * P (x' + C₁)) =ᶠ[nhds x]
      fun x' ↦ (6 / a) * deriv P (x' + C₁) :=
    Filter.eventually_of_mem (hU_open.mem_nhds hx) fun x' hx' ↦ by
      have h1 : HasDerivAt (fun t ↦ P (t + C₁)) (deriv P (x' + C₁)) x' := by
        simpa [P, Function.comp_def] using
          (Real.differentiableAt_weierstrassP hΔ hx').hasDerivAt.comp x'
            ((hasDerivAt_id x').add_const C₁)
      exact (h1.const_mul (6 / a)).deriv
  have hd2 : HasDerivAt (fun x' ↦ (6 / a) * deriv P (x' + C₁))
      ((6 / a) * (6 * P (x + C₁) ^ 2 - 0 / 2)) x := by
    have h1 : HasDerivAt (fun x' ↦ deriv P (x' + C₁)) (6 * P (x + C₁) ^ 2 - 0 / 2) x := by
      simpa [P, Function.comp_def] using (Real.hasDerivAt_deriv_weierstrassP hΔ hx).comp x
        ((hasDerivAt_id x).add_const C₁)
    exact h1.const_mul (6 / a)
  rw [hd1_ev.deriv_eq, hd2.deriv]
  field_simp [ha]; ring

/-- Example 5 (`(eq900)`): on any open set `I` avoiding the pole set of `℘(· + C₁, 0, C₂)`,
a positive amplitude `r₀` satisfying `r₀(x) f(r₀(x)) = (6 / a) ℘(x + C₁, 0, C₂)` solves
`SolvesNLSE2DOn` with potential `g(r) = A + B² f(r) - a r f(r)²`. -/
theorem example5_weierstrass_solvesNLSE2DOn {f r₀ : ℝ → ℝ} {I : Set ℝ} {A B C a C₁ C₂ : ℝ}
    (ha : a ≠ 0) (hC₂ : C₂ ≠ 0) (hI : IsOpen I)
    (hI_pole : ∀ x ∈ I, x + C₁ ∉ Real.weierstrassPoleSet 0 C₂)
    (hr_pos : ∀ x ∈ I, 0 < r₀ x)
    (hr_eq : ∀ x ∈ I, r₀ x * f (r₀ x) = (6 / a) * Real.weierstrassP (x + C₁) 0 C₂) :
    SolvesNLSE2DOn f (fun r ↦ A + B ^ 2 * f r - a * r * f r ^ 2)
      {p : ℝ × ℝ × ℝ | p.1 ∈ I}
      (polarWave (fun x _ _ ↦ r₀ x) (fun _ y t ↦ A * t + B * y + C)) :=
  semiInverse_diffConstraint_solvesNLSE2DOn (Q := fun u ↦ a * u ^ 2)
    (h := fun x ↦ (6 / a) * Real.weierstrassP (x + C₁) 0 C₂) A B C hI hr_pos
    (fun x hx ↦ (example5_weierstrass_second_deriv ha hC₂ (hI_pole x hx)).1.contDiffWithinAt)
    hr_eq
    (fun x hx ↦ (example5_weierstrass_second_deriv ha hC₂ (hI_pole x hx)).2)
    (fun r hr ↦ by field_simp [hr.ne'])

/-- Concrete non-vacuous witness for Example 5 using the equianharmonic invariant
`C₂ = Real.equianharmonicG3` on an open interval `I ⊆ (0, 1)` around `1 / 2` with `f ≡ 1`. -/
theorem example5_weierstrass_witness (A B C : ℝ) :
    ∃ (a : ℝ) (I : Set ℝ) (r₀ : ℝ → ℝ),
      a ≠ 0 ∧ IsOpen I ∧ (1 / 2 : ℝ) ∈ I ∧ I ⊆ Set.Ioo 0 1 ∧
      (∀ x ∈ I, x ∉ Real.weierstrassPoleSet 0 Real.equianharmonicG3) ∧
      (∀ x ∈ I, 0 < r₀ x) ∧
      (∀ x ∈ I, r₀ x = (6 / a) * Real.weierstrassP x 0 Real.equianharmonicG3) ∧
      SolvesNLSE2DOn (fun _ ↦ 1) (fun r ↦ A + B ^ 2 - a * r)
        {p : ℝ × ℝ × ℝ | p.1 ∈ I}
        (polarWave (fun x _ _ ↦ r₀ x) (fun _ y t ↦ A * t + B * y + C)) := by
  let C₂ : ℝ := Real.equianharmonicG3
  let p₀ : ℝ := Real.weierstrassP (1 / 2) 0 C₂
  have hp₀ : p₀ ≠ 0 := Real.weierstrassP_equianharmonic_one_half_ne_zero
  let a : ℝ := if 0 < p₀ then 1 else -1
  have ha : a ≠ 0 := by dsimp [a]; split_ifs <;> norm_num
  have hpos_half : 0 < (6 / a) * p₀ := by
    dsimp [a]
    split_ifs with h
    · linarith
    · have : p₀ < 0 := lt_of_le_of_ne (not_lt.mp h) hp₀
      linarith
  let r₀ : ℝ → ℝ := fun x ↦ (6 / a) * Real.weierstrassP (x + 0) 0 C₂
  have hhalf_not_pole : (1 / 2 : ℝ) + 0 ∉ Real.weierstrassPoleSet 0 C₂ := by
    simpa [C₂] using Real.one_half_notMem_weierstrassPoleSet_equianharmonic
  have hcont : ContinuousAt r₀ (1 / 2) :=
    (example5_weierstrass_second_deriv ha
      Real.equianharmonicG3_ne_zero hhalf_not_pole).1.continuousAt
  have hmem : Set.Ioo (0 : ℝ) 1 ∩ {x | 0 < r₀ x} ∈ nhds (1 / 2 : ℝ) :=
    Filter.inter_mem (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩)
      (hcont.eventually (Ioi_mem_nhds (by simpa [r₀, p₀] using hpos_half)))
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hmem
  let I : Set ℝ := Set.Ioo (1 / 2 - δ) (1 / 2 + δ)
  have hI_sub : I ⊆ Metric.ball (1 / 2) δ := fun x ⟨h1, h2⟩ ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
  have hI_Ioo : I ⊆ Set.Ioo 0 1 := fun x hx ↦ (hball (hI_sub hx)).1
  have hI_pos : ∀ x ∈ I, 0 < r₀ x := fun x hx ↦ (hball (hI_sub hx)).2
  have hI_pole : ∀ x ∈ I, x ∉ Real.weierstrassPoleSet 0 C₂ := fun x hx hmem_pole ↦ by
    rw [Real.weierstrassPoleSet_equianharmonic] at hmem_pole
    obtain ⟨n, rfl⟩ := hmem_pole
    obtain ⟨hn0, hn1⟩ := hI_Ioo hx
    have h0 : (0 : ℤ) < n := by exact_mod_cast hn0
    have h1 : n < (1 : ℤ) := by exact_mod_cast hn1
    omega
  have hsol := example5_weierstrass_solvesNLSE2DOn (f := fun _ ↦ 1) (r₀ := r₀) (I := I)
    (A := A) (B := B) (C := C) (a := a) (C₁ := 0) (C₂ := C₂)
    ha Real.equianharmonicG3_ne_zero isOpen_Ioo
    (fun x hx ↦ by simpa using hI_pole x hx) hI_pos (fun x _ ↦ by simp [r₀])
  refine ⟨a, I, r₀, ha, isOpen_Ioo, ⟨by linarith, by linarith⟩, hI_Ioo, hI_pole, hI_pos,
    fun x _ ↦ by simp [r₀, C₂], ?_⟩
  simpa only [mul_one, one_pow] using hsol

/-- Degenerate `C₂ = 0` rational solution of `(eq900)`: for `a ≠ 0` and `x + C₁ ≠ 0`,
`h(x) = 6 / (a (x + C₁)²)` is `C^2` and satisfies `h''(x) = a h(x)²`. -/
theorem example5_degenerate_second_deriv {a C₁ x : ℝ} (ha : a ≠ 0) (hx : x + C₁ ≠ 0) :
    ContDiffAt ℝ 2 (fun x' ↦ 6 / (a * (x' + C₁) ^ 2)) x ∧
      deriv (deriv (fun x' ↦ 6 / (a * (x' + C₁) ^ 2))) x =
        a * (6 / (a * (x + C₁) ^ 2)) ^ 2 := by
  have hcd : ContDiffAt ℝ 2 (fun x' ↦ 6 / (a * (x' + C₁) ^ 2)) x :=
    contDiffAt_const.div (contDiffAt_const.mul ((contDiffAt_id.add contDiffAt_const).pow 2))
      (mul_ne_zero ha (pow_ne_zero 2 hx))
  refine ⟨hcd, ?_⟩
  have hU_open : IsOpen {x' : ℝ | x' + C₁ ≠ 0} :=
    isOpen_ne.preimage (continuous_id.add continuous_const)
  have hd1 : ∀ x' : ℝ, x' + C₁ ≠ 0 →
      HasDerivAt (fun t ↦ 6 / (a * (t + C₁) ^ 2)) (-12 / (a * (x' + C₁) ^ 3)) x' := fun x' hx' ↦ by
    have hden : HasDerivAt (fun t ↦ a * (t + C₁) ^ 2) (2 * a * (x' + C₁)) x' := by
      have h1 := (((hasDerivAt_id x').add_const C₁).fun_pow 2).const_mul a
      exact h1.congr_deriv (by norm_num; ring)
    refine ((hasDerivAt_const x' (6 : ℝ)).fun_div hden
      (mul_ne_zero ha (pow_ne_zero 2 hx'))).congr_deriv ?_
    field_simp [ha, hx']; ring
  have hd1_ev : deriv (fun t ↦ 6 / (a * (t + C₁) ^ 2)) =ᶠ[nhds x]
      fun x' ↦ -12 / (a * (x' + C₁) ^ 3) :=
    Filter.eventually_of_mem (hU_open.mem_nhds hx) fun x' hx' ↦ (hd1 x' hx').deriv
  have hd2 : HasDerivAt (fun x' ↦ -12 / (a * (x' + C₁) ^ 3))
      (a * (6 / (a * (x + C₁) ^ 2)) ^ 2) x := by
    have hden : HasDerivAt (fun t ↦ a * (t + C₁) ^ 3) (3 * a * (x + C₁) ^ 2) x := by
      have h1 := (((hasDerivAt_id x).add_const C₁).fun_pow 3).const_mul a
      exact h1.congr_deriv (by norm_num; ring)
    refine ((hasDerivAt_const x (-12 : ℝ)).fun_div hden
      (mul_ne_zero ha (pow_ne_zero 3 hx))).congr_deriv ?_
    field_simp [ha, hx]; ring
  rw [hd1_ev.deriv_eq, hd2.deriv]

/-- Degenerate `C₂ = 0` rational solution of Example 5 on any open set `I` avoiding `-C₁`. -/
theorem example5_degenerate_solvesNLSE2DOn {f r₀ : ℝ → ℝ} {I : Set ℝ} {A B C a C₁ : ℝ}
    (ha : a ≠ 0) (hI : IsOpen I) (hI_ne : ∀ x ∈ I, x + C₁ ≠ 0)
    (hr_pos : ∀ x ∈ I, 0 < r₀ x)
    (hr_eq : ∀ x ∈ I, r₀ x * f (r₀ x) = 6 / (a * (x + C₁) ^ 2)) :
    SolvesNLSE2DOn f (fun r ↦ A + B ^ 2 * f r - a * r * f r ^ 2)
      {p : ℝ × ℝ × ℝ | p.1 ∈ I}
      (polarWave (fun x _ _ ↦ r₀ x) (fun _ y t ↦ A * t + B * y + C)) :=
  semiInverse_diffConstraint_solvesNLSE2DOn (Q := fun u ↦ a * u ^ 2)
    (h := fun x ↦ 6 / (a * (x + C₁) ^ 2)) A B C hI hr_pos
    (fun x hx ↦ (example5_degenerate_second_deriv ha (hI_ne x hx)).1.contDiffWithinAt)
    hr_eq
    (fun x hx ↦ (example5_degenerate_second_deriv ha (hI_ne x hx)).2)
    (fun r hr ↦ by field_simp [hr.ne'])

/-- Concrete non-vacuous witness for the degenerate `C₂ = 0` rational family of Example 5:
for `a > 0`, `r₀(x) = 6 / (a (x + C₁)²)` is globally positive on `{x | x + C₁ ≠ 0}` and solves
the 2D NLSE with `f ≡ 1` and `g(r) = A + B² - a r`. -/
theorem example5_degenerate_witness {a : ℝ} (ha : 0 < a) (C₁ A B C : ℝ) :
    let I : Set ℝ := {x : ℝ | x + C₁ ≠ 0}
    let r₀ : ℝ → ℝ := fun x ↦ 6 / (a * (x + C₁) ^ 2)
    IsOpen I ∧ (∀ x ∈ I, 0 < r₀ x) ∧
      SolvesNLSE2DOn (fun _ ↦ 1) (fun r ↦ A + B ^ 2 - a * r)
        {p : ℝ × ℝ × ℝ | p.1 ∈ I}
        (polarWave (fun x _ _ ↦ r₀ x) (fun _ y t ↦ A * t + B * y + C)) := by
  intro I r₀
  have hI : IsOpen I := isOpen_ne.preimage (continuous_id.add continuous_const)
  have hpos : ∀ x ∈ I, 0 < r₀ x := fun x hx ↦
    div_pos (by norm_num) (mul_pos ha (sq_pos_of_ne_zero hx))
  have hsol := example5_degenerate_solvesNLSE2DOn (f := fun _ ↦ 1) (r₀ := r₀)
    (I := I) (A := A) (B := B) (C := C) (a := a) (C₁ := C₁)
    ha.ne' hI (fun _ hx ↦ hx) hpos (fun _ _ ↦ by simp [r₀])
  exact ⟨hI, hpos, by simpa using hsol⟩

end Example5

end Papers.arxiv_2512_07382
