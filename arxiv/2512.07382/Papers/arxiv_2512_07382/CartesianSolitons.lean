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
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cartesian Traveling-Wave and Soliton Solutions (Sections 3.1–3.2)

Formalization of Sections 3.1–3.2 of Polyanin (`arXiv:2512.07382v2`) on 2D nonlinear
Schrödinger equations with arbitrary dispersion `f` and potential `g`, proved under the
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 3.1** (`(eq05ab)`): Constant-amplitude traveling-wave solutions.
- **Section 3.2** (`(new01)–(new02)`, `(eq06*****)`, `(eq06******)`): One-coordinate
  stationary solitons, first integrals (including nonnegativity), implicit quadratures,
  power-law explicit elementary solutions (`β B² > γ`, `β B² < γ`, `β B² = γ`), and
  Remarks 3–4 (including `remark4_conservation_deriv`).
-/

public section

namespace Papers.arxiv_2512_07382

open Filter Topology

section Helpers

private lemma hasDerivAt_affine (a b x : ℝ) : HasDerivAt (fun t ↦ a * t + b) a x := by
  simpa using ((hasDerivAt_id x).const_mul a).add_const b

private lemma deriv_affine (a b x : ℝ) : deriv (fun t ↦ a * t + b) x = a :=
  (hasDerivAt_affine a b x).deriv

private lemma hasDerivAt_mul_const (a x : ℝ) : HasDerivAt (fun t ↦ a * t) a x := by
  simpa using (hasDerivAt_id x).const_mul a

private lemma deriv_mul_const (a x : ℝ) : deriv (fun t ↦ a * t) x = a :=
  (hasDerivAt_mul_const a x).deriv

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
  have hpdt_w : pdt (polarWave r φ) x y t = (Complex.ofReal (pdt r x y t) +
      Complex.I * (r x y t : ℂ) * Complex.ofReal (pdt φ x y t)) * E := by
    rw [pdt_apply, pdt_apply, pdt_apply]
    have h3 : HasDerivAt (fun t' ↦ polarWave r φ x y t') ((Complex.ofReal (deriv (r x y) t) +
        Complex.I * (r x y t : ℂ) * Complex.ofReal (deriv (φ x y) t)) * E) t := by
      convert (hr_t x y t hmem).hasDerivAt.ofReal_comp.fun_mul
        ((hφ_t x y t hmem).hasDerivAt.ofReal_comp.mul_const Complex.I).cexp using 1
      · ext t'; simp [polarWave_apply]
      · dsimp [E]; ring
    exact h3.deriv
  have hUx : IsOpen {x' | (x', y, t) ∈ Ω} :=
    hΩ.preimage (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  have hUy : IsOpen {y' | (x, y', t) ∈ Ω} :=
    hΩ.preimage (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  have hx_h := contDiffOn_open_hasDerivAt_second hUx (hh_x x y t hmem) hmem
  have hy_h := contDiffOn_open_hasDerivAt_second hUy (hh_y x y t hmem) hmem
  have hx_φ := contDiffOn_open_hasDerivAt_second hUx (hφ_x x y t hmem) hmem
  have hy_φ := contDiffOn_open_hasDerivAt_second hUy (hφ_y x y t hmem) hmem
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
  have hHx_reg : ContDiffAt ℝ 2
      (fun x' ↦ (f ‖polarWave r φ x' y t‖ : ℂ) * polarWave r φ x' y t) x := by
    have hev : (fun x' ↦ (f ‖polarWave r φ x' y t‖ : ℂ) * polarWave r φ x' y t) =ᶠ[nhds x]
        fun x' ↦ (h x' y t : ℂ) * Complex.exp ((φ x' y t : ℂ) * Complex.I) :=
      Filter.eventually_of_mem (hUx.mem_nhds hmem) fun x' hx' ↦ by
        dsimp only [h]
        rw [norm_polarWave_of_nonneg (φ := φ) (hr_nonneg x' y t hx'), polarWave_apply]
        push_cast; ring
    have hhx_c : ContDiffAt ℝ 2 (fun x' ↦ h x' y t) x :=
      (hh_x x y t hmem).contDiffAt (hUx.mem_nhds hmem)
    have hφx_c : ContDiffAt ℝ 2 (fun x' ↦ φ x' y t) x :=
      (hφ_x x y t hmem).contDiffAt (hUx.mem_nhds hmem)
    have hmul : ContDiffAt ℝ 2
        (fun x' ↦ (h x' y t : ℂ) * Complex.exp ((φ x' y t : ℂ) * Complex.I)) x :=
      (Complex.ofRealCLM.contDiff.contDiffAt.comp x hhx_c).mul
        ((Complex.ofRealCLM.contDiff.contDiffAt.comp x hφx_c).mul contDiffAt_const).cexp
    exact hmul.congr_of_eventuallyEq hev
  have hHy_reg : ContDiffAt ℝ 2
      (fun y' ↦ (f ‖polarWave r φ x y' t‖ : ℂ) * polarWave r φ x y' t) y := by
    have hev : (fun y' ↦ (f ‖polarWave r φ x y' t‖ : ℂ) * polarWave r φ x y' t) =ᶠ[nhds y]
        fun y' ↦ (h x y' t : ℂ) * Complex.exp ((φ x y' t : ℂ) * Complex.I) :=
      Filter.eventually_of_mem (hUy.mem_nhds hmem) fun y' hy' ↦ by
        dsimp only [h]
        rw [norm_polarWave_of_nonneg (φ := φ) (hr_nonneg x y' t hy'), polarWave_apply]
        push_cast; ring
    have hhy_c : ContDiffAt ℝ 2 (fun y' ↦ h x y' t) y :=
      (hh_y x y t hmem).contDiffAt (hUy.mem_nhds hmem)
    have hφy_c : ContDiffAt ℝ 2 (fun y' ↦ φ x y' t) y :=
      (hφ_y x y t hmem).contDiffAt (hUy.mem_nhds hmem)
    have hmul : ContDiffAt ℝ 2
        (fun y' ↦ (h x y' t : ℂ) * Complex.exp ((φ x y' t : ℂ) * Complex.I)) y :=
      (Complex.ofRealCLM.contDiff.contDiffAt.comp y hhy_c).mul
        ((Complex.ofRealCLM.contDiff.contDiffAt.comp y hφy_c).mul contDiffAt_const).cexp
    exact hmul.congr_of_eventuallyEq hev
  obtain ⟨_, _, _, _, _, _, heq1, heq2⟩ := hsys x y t hmem
  refine ⟨?_, hHx_reg, hHy_reg, ?_⟩
  · have ht_d : HasDerivAt (fun t' ↦ polarWave r φ x y t') ((Complex.ofReal (pdt r x y t) +
        Complex.I * (r x y t : ℂ) * Complex.ofReal (pdt φ x y t)) * E) t := by
      rw [pdt_apply, pdt_apply]
      convert (hr_t x y t hmem).hasDerivAt.ofReal_comp.fun_mul
        ((hφ_t x y t hmem).hasDerivAt.ofReal_comp.mul_const Complex.I).cexp using 1
      · ext t'; simp [polarWave_apply]
      · dsimp [E]; ring
    exact ht_d.differentiableAt
  rw [hpdt_w, hlap, norm_polarWave_of_nonneg (φ := φ) (hr_nonneg x y t hmem), polarWave_apply]
  suffices (((-r x y t * pdt φ x y t + laplacian2D h x y t -
        h x y t * (pdx φ x y t ^ 2 + pdy φ x y t ^ 2) + r x y t * g (r x y t) : ℝ) : ℂ) +
      Complex.I * ((pdt r x y t + 2 * (pdx h x y t * pdx φ x y t + pdy h x y t * pdy φ x y t) +
        h x y t * laplacian2D φ x y t : ℝ) : ℂ)) * E = 0 by
    rw [← this]; push_cast
    linear_combination (r x y t : ℂ) * Complex.ofReal (pdt φ x y t) * E * Complex.I_sq
  rw [heq1, heq2]; simp

private lemma timePeriodic_polarSystemOn_iff (f g : ℝ → ℝ) {Ω : Set (ℝ × ℝ × ℝ)}
    {r₀ ξ : ℝ → ℝ → ℝ} (A : ℝ)
    (hh_x : ∀ x y t, (x, y, t) ∈ Ω →
      ContDiffAt ℝ 2 (fun x' ↦ r₀ x' y * f (r₀ x' y)) x)
    (hh_y : ∀ x y t, (x, y, t) ∈ Ω →
      ContDiffAt ℝ 2 (fun y' ↦ r₀ x y' * f (r₀ x y')) y)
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
  refine forall₃_congr fun x y t ↦ imp_congr_right fun hmem ↦ ?_
  have hr_t : DifferentiableAt ℝ (fun _ : ℝ ↦ r₀ x y) t := differentiableAt_const _
  have hφ_t : DifferentiableAt ℝ (fun t' ↦ A * t' + ξ x y) t :=
    (differentiableAt_id.const_mul A).add_const _
  have hφ_x : ContDiffAt ℝ 2 (fun x' ↦ A * t + ξ x' y) x :=
    contDiffAt_const.add (hξ_x x y t hmem)
  have hφ_y : ContDiffAt ℝ 2 (fun y' ↦ A * t + ξ x y') y :=
    contDiffAt_const.add (hξ_y x y t hmem)
  simp only [hr_t, hφ_t, hh_x x y t hmem, hh_y x y t hmem, hφ_x, hφ_y, true_and,
    hpdt, hpdx, hpdy, hlap, (ht0 (fun x' y' ↦ r₀ x' y' * f (r₀ x' y')) _ _ _).1,
    (ht0 (fun x' y' ↦ r₀ x' y' * f (r₀ x' y')) _ _ _).2.1,
    (ht0 (fun x' y' ↦ r₀ x' y' * f (r₀ x' y')) _ _ _).2.2, pdt_only_x_y, zero_add]

private lemma second_deriv_eqOn_of_eqOn {I : Set ℝ} {h₁ h₂ : ℝ → ℝ} {x : ℝ}
    (hI : IsOpen I) (heq : ∀ x' ∈ I, h₁ x' = h₂ x') (hx : x ∈ I) :
    deriv (deriv h₁) x = deriv (deriv h₂) x :=
  Filter.EventuallyEq.deriv_eq <| Filter.eventually_of_mem (hI.mem_nhds hx) fun _ hx' ↦
    Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hI.mem_nhds hx') heq)

private lemma intervalIntegral_rpow_half_hasDerivAt {h R : ℝ → ℝ} {J : Set ℝ} {h₀ x : ℝ}
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hh₀ : h₀ ∈ J) (hhx : h x ∈ J)
    (hR_cont : ContinuousOn R J) (hR_pos : ∀ u ∈ J, 0 < R u) (hh_diff : DifferentiableAt ℝ h x) :
    HasDerivAt (fun x' ↦ ∫ u in h₀..h x', (R u) ^ (-1 / 2 : ℝ))
      ((R (h x)) ^ (-1 / 2 : ℝ) * deriv h x) x ∧
      ((R (h x)) ^ (-1 / 2 : ℝ)) ^ 2 = (R (h x))⁻¹ := by
  let gR : ℝ → ℝ := fun u ↦ (R u) ^ (-1 / 2 : ℝ)
  have hgR : ContinuousOn gR J := hR_cont.rpow_const fun u hu ↦ Or.inl (hR_pos u hu).ne'
  have hQ : HasDerivAt (fun v ↦ ∫ u in h₀..v, gR u) (gR (h x)) (h x) :=
    intervalIntegral.integral_hasDerivAt_right
      (hgR.mono (hJ_conv.ordConnected.uIcc_subset hh₀ hhx)).intervalIntegrable
      (hgR.stronglyMeasurableAtFilter hJ_open (h x) hhx) (hgR.continuousAt (hJ_open.mem_nhds hhx))
  exact ⟨hQ.comp x hh_diff.hasDerivAt, by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hR_pos (h x) hhx).le]
    norm_num [Real.rpow_neg_one]⟩

private lemma second_deriv_sq_rpow {u : ℝ → ℝ} {p x : ℝ}
    (hu : ContDiff ℝ 2 u) (hux : u x ≠ 0) :
    deriv (deriv (fun x' ↦ (u x' ^ 2) ^ p)) x =
      2 * p * (u x ^ 2) ^ (p - 1) *
        ((2 * p - 1) * deriv u x ^ 2 + u x * deriv (deriv u) x) := by
  have hu1 : ∀ x', HasDerivAt u (deriv u x') x' :=
    fun x' ↦ (hu.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hu2 : HasDerivAt (deriv u) (deriv (deriv u) x) x :=
    (contDiffOn_open_hasDerivAt_second isOpen_univ hu.contDiffOn (Set.mem_univ x)).2
  let I : Set ℝ := {x' : ℝ | u x' ≠ 0}
  have hI : IsOpen I := isClosed_singleton.isOpen_compl.preimage hu.continuous
  have hd1 : ∀ x' ∈ I, HasDerivAt (fun t ↦ (u t ^ 2) ^ p)
      (2 * p * ((u x' ^ 2) ^ (p - 1) * u x' * deriv u x')) x' := fun x' hx' ↦ by
    have hw : HasDerivAt (fun t ↦ u t ^ 2) (2 * u x' * deriv u x') x' :=
      ((hu1 x').fun_pow 2).congr_deriv (by ring)
    have hr : HasDerivAt (fun y : ℝ ↦ y ^ p) (p * (u x' ^ 2) ^ (p - 1)) (u x' ^ 2) :=
      Real.hasDerivAt_rpow_const (Or.inl (sq_pos_of_ne_zero hx').ne')
    refine (hr.comp x' hw).congr_deriv ?_; ring
  have hd1_ev : deriv (fun t ↦ (u t ^ 2) ^ p) =ᶠ[nhds x]
      fun t ↦ 2 * p * ((u t ^ 2) ^ (p - 1) * u t * deriv u t) :=
    Filter.eventually_of_mem (hI.mem_nhds hux) fun x' hx' ↦ (hd1 x' hx').deriv
  have hx_sq : 0 < u x ^ 2 := sq_pos_of_ne_zero hux
  have hwx : HasDerivAt (fun t ↦ u t ^ 2) (2 * u x * deriv u x) x :=
    ((hu1 x).fun_pow 2).congr_deriv (by ring)
  have hr1 : HasDerivAt (fun y : ℝ ↦ y ^ (p - 1)) ((p - 1) * (u x ^ 2) ^ (p - 1 - 1)) (u x ^ 2) :=
    Real.hasDerivAt_rpow_const (Or.inl hx_sq.ne')
  have hp1u : HasDerivAt (fun t ↦ (u t ^ 2) ^ (p - 1) * u t)
      ((2 * p - 1) * (u x ^ 2) ^ (p - 1) * deriv u x) x := by
    refine (((hr1.comp x hwx).fun_mul (hu1 x))).congr_deriv ?_
    have hux_sq : u x * u x = (u x ^ 2) ^ (1 : ℝ) := by rw [← sq, Real.rpow_one]
    have hpow : (u x ^ 2) ^ (p - 1 - 1) * (u x * u x) = (u x ^ 2) ^ (p - 1) := by
      rw [hux_sq, ← Real.rpow_add hx_sq, show p - 1 - 1 + 1 = p - 1 by ring]
    dsimp only [Function.comp_def]
    linear_combination 2 * (p - 1) * deriv u x * hpow
  have hd2 : HasDerivAt (fun t ↦ 2 * p * ((u t ^ 2) ^ (p - 1) * u t * deriv u t))
      (2 * p * (u x ^ 2) ^ (p - 1) *
        ((2 * p - 1) * deriv u x ^ 2 + u x * deriv (deriv u) x)) x :=
    ((hp1u.fun_mul hu2).const_mul (2 * p)).congr_deriv (by ring)
  rw [hd1_ev.deriv_eq, hd2.deriv]

private lemma powerLaw_contDiffOn_and_ode {β γ σ K B : ℝ} {u : ℝ → ℝ}
    (hσ : 0 < σ) (hK : 0 < K) (hu : ContDiff ℝ 2 u) :
    let f : ℝ → ℝ := fun r ↦ β * r ^ σ
    let g : ℝ → ℝ := fun r ↦ γ * r ^ σ
    let r₀ : ℝ → ℝ := fun x ↦ (K * u x ^ 2) ^ (1 / σ)
    let I : Set ℝ := {x : ℝ | u x ≠ 0}
    let p : ℝ := (σ + 1) / σ
    IsOpen I ∧ (∀ x ∈ I, 0 < r₀ x) ∧ ContDiffOn ℝ 2 (fun x ↦ r₀ x * f (r₀ x)) I ∧
      (∀ x ∈ I, ∀ A : ℝ,
        2 * p * β * K * ((2 * p - 1) * deriv u x ^ 2 + u x * deriv (deriv u) x) -
            (β * B ^ 2 - γ) * K * u x ^ 2 - A = 0 →
          deriv (deriv (fun x' ↦ r₀ x' * f (r₀ x'))) x -
            B ^ 2 * (r₀ x * f (r₀ x)) - A * r₀ x + r₀ x * g (r₀ x) = 0) := by
  dsimp only
  let f : ℝ → ℝ := fun r ↦ β * r ^ σ
  let r₀ : ℝ → ℝ := fun x ↦ (K * u x ^ 2) ^ (1 / σ)
  let I : Set ℝ := {x : ℝ | u x ≠ 0}
  let p : ℝ := (σ + 1) / σ
  have hI : IsOpen I := isClosed_singleton.isOpen_compl.preimage hu.continuous
  have hp_sub : p - 1 = 1 / σ := by dsimp [p]; field_simp [hσ.ne']; ring
  have hp_mul : (1 / σ) * (1 + σ) = p := by dsimp [p]; field_simp [hσ.ne']; ring
  have hr_pos : ∀ x ∈ I, 0 < r₀ x := fun x hx ↦
    Real.rpow_pos_of_pos (mul_pos hK (sq_pos_of_ne_zero hx)) (1 / σ)
  have hmul_eq : ∀ c : ℝ, ∀ x ∈ I, r₀ x * (c * r₀ x ^ σ) = (c * K ^ p) * (u x ^ 2) ^ p :=
    fun c x hx ↦ by
      have hrp := hr_pos x hx
      have hKu : 0 ≤ K * u x ^ 2 := mul_nonneg hK.le (sq_nonneg (u x))
      calc
        r₀ x * (c * r₀ x ^ σ) = c * (r₀ x ^ (1 : ℝ) * r₀ x ^ σ) := by rw [Real.rpow_one]; ring
        _ = c * r₀ x ^ (1 + σ) := by rw [← Real.rpow_add hrp]
        _ = c * (K * u x ^ 2) ^ ((1 / σ) * (1 + σ)) := by dsimp [r₀]; rw [← Real.rpow_mul hKu]
        _ = (c * K ^ p) * (u x ^ 2) ^ p := by
          rw [hp_mul, Real.mul_rpow hK.le (sq_nonneg (u x)), mul_assoc]
  have hf_eq : ∀ x ∈ I, r₀ x * f (r₀ x) = (β * K ^ p) * (u x ^ 2) ^ p := hmul_eq β
  have hh_smooth : ContDiffOn ℝ 2 (fun x ↦ r₀ x * f (r₀ x)) I := by
    refine ContDiffOn.congr ?_ hf_eq
    intro x (hx : u x ≠ 0)
    have hrp : ContDiffAt ℝ 2 (fun y : ℝ ↦ y ^ p) (u x ^ 2) :=
      Real.contDiffAt_rpow_const_of_ne (sq_pos_of_ne_zero hx).ne'
    exact (contDiffAt_const.mul (hrp.comp x (hu.contDiffAt.pow 2))).contDiffWithinAt
  refine ⟨hI, hr_pos, hh_smooth, fun x hx A hbr ↦ ?_⟩
  have hsd : deriv (deriv (fun x' ↦ r₀ x' * f (r₀ x'))) x =
      (β * K ^ p) * deriv (deriv (fun x' ↦ (u x' ^ 2) ^ p)) x := by
    rw [second_deriv_eqOn_of_eqOn hI hf_eq hx,
      show deriv (fun x' ↦ (β * K ^ p) * (u x' ^ 2) ^ p) =
          fun x' ↦ (β * K ^ p) * deriv (fun t ↦ (u t ^ 2) ^ p) x' from
        funext fun _ ↦ deriv_const_mul_field (β * K ^ p), deriv_const_mul_field]
  have hKp : K ^ p = K * K ^ (p - 1) := by
    conv_lhs => rw [show p = 1 + (p - 1) by ring]
    rw [Real.rpow_add hK, Real.rpow_one]
  have hup : (u x ^ 2) ^ p = u x ^ 2 * (u x ^ 2) ^ (p - 1) := by
    conv_lhs => rw [show p = 1 + (p - 1) by ring]
    rw [Real.rpow_add (sq_pos_of_ne_zero hx), Real.rpow_one]
  have hr_val : (K * u x ^ 2) ^ (1 / σ) = K ^ (p - 1) * (u x ^ 2) ^ (p - 1) := by
    rw [hp_sub, Real.mul_rpow hK.le (sq_nonneg (u x))]
  rw [hsd, second_deriv_sq_rpow hu hx, hf_eq x hx, hmul_eq γ x hx, hr_val, hKp, hup]
  linear_combination (K ^ (p - 1) * (u x ^ 2) ^ (p - 1)) * hbr

private lemma powerLaw_trigHyp_core {β γ σ A B α ε s : ℝ} {T T' : ℝ → ℝ}
    (hβ : 0 < β) (hσ : 0 < σ) (hA : 0 < A) (hα : 0 < α)
    (hcond : β * B ^ 2 - γ = ε * α) (hε : ε = 1 ∨ ε = -1) (hs : s = 1 ∨ s = -1)
    (hT_smooth : ContDiff ℝ 2 T) (hT_deriv : ∀ y, HasDerivAt T (T' y) y)
    (hT'_deriv : ∀ y, HasDerivAt T' (ε * T y) y)
    (hT_sq : ∀ y, T' y ^ 2 = 1 + ε * T y ^ 2) (C₂ : ℝ) :
    let f : ℝ → ℝ := fun r ↦ β * r ^ σ
    let g : ℝ → ℝ := fun r ↦ γ * r ^ σ
    let μ : ℝ := σ * Real.sqrt α / (2 * Real.sqrt β * (σ + 1))
    let r₀ : ℝ → ℝ := fun x ↦
      ((2 * A * (σ + 1) / ((σ + 2) * α)) * T (μ * (C₂ + s * x)) ^ 2) ^ (1 / σ)
    let I : Set ℝ := {x : ℝ | T (μ * (C₂ + s * x)) ≠ 0}
    IsOpen I ∧ (∀ x ∈ I, 0 ≤ r₀ x) ∧ ContDiffOn ℝ 2 (fun x ↦ r₀ x * f (r₀ x)) I ∧
      (∀ x ∈ I, deriv (deriv (fun x' ↦ r₀ x' * f (r₀ x'))) x -
        B ^ 2 * (r₀ x * f (r₀ x)) - A * r₀ x + r₀ x * g (r₀ x) = 0) := by
  let K : ℝ := 2 * A * (σ + 1) / ((σ + 2) * α)
  let μ : ℝ := σ * Real.sqrt α / (2 * Real.sqrt β * (σ + 1))
  let u : ℝ → ℝ := fun x ↦ T (μ * (C₂ + s * x))
  have hK : 0 < K := by positivity
  have hu : ContDiff ℝ 2 u :=
    hT_smooth.comp (contDiff_const.mul (contDiff_const.add (contDiff_const.mul contDiff_id)))
  have hlin : ∀ x', HasDerivAt (fun t ↦ μ * (C₂ + s * t)) (μ * s) x' := fun x' ↦
    ((((hasDerivAt_id x').const_mul s).const_add C₂).const_mul μ).congr_deriv (by ring)
  have hdu : deriv u = fun x' ↦ μ * s * T' (μ * (C₂ + s * x')) := funext fun x' ↦
    (((hT_deriv _).comp x' (hlin x')).congr_deriv (by ring)).deriv
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hm := powerLaw_contDiffOn_and_ode (β := β) (γ := γ) (K := K) (B := B) hσ hK hu
  refine ⟨hm.1, fun x hx ↦ (hm.2.1 x hx).le, hm.2.2.1, fun x hx ↦ hm.2.2.2 x hx A ?_⟩
  have hdu_sq : deriv u x ^ 2 = μ ^ 2 * (1 + ε * u x ^ 2) := by
    rw [hdu, mul_pow, mul_pow, hs_sq, mul_one, hT_sq]
  have hd2 : deriv (deriv u) x = ε * μ ^ 2 * u x := by
    have h2 : HasDerivAt (fun x' ↦ μ * s * T' (μ * (C₂ + s * x')))
        (ε * μ ^ 2 * s ^ 2 * u x) x := by
      refine (((hT'_deriv _).comp x (hlin x)).const_mul (μ * s)).congr_deriv ?_
      dsimp only [Function.comp_def, u]; ring
    rw [hdu, h2.deriv, hs_sq, mul_one]
  rw [hdu_sq, hd2, hcond]
  have hsqβ : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ.le
  have hsqα : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
  dsimp [K, μ]
  field_simp [hσ.ne', hα.ne', hβ.ne', (Real.sqrt_pos.mpr hβ).ne']
  rw [hsqβ, hsqα]
  rcases hε with rfl | rfl <;> ring

private lemma powerLaw_quadratic_core {β γ σ A B s : ℝ}
    (hβ : 0 < β) (hσ : 0 < σ) (hA : 0 < A) (hcond : β * B ^ 2 = γ)
    (hs : s = 1 ∨ s = -1) (C₂ : ℝ) :
    let f : ℝ → ℝ := fun r ↦ β * r ^ σ
    let g : ℝ → ℝ := fun r ↦ γ * r ^ σ
    let r₀ : ℝ → ℝ := fun x ↦
      ((A * σ ^ 2 / (2 * β * (σ + 1) * (σ + 2))) * (C₂ + s * x) ^ 2) ^ (1 / σ)
    let I : Set ℝ := {x : ℝ | C₂ + s * x ≠ 0}
    IsOpen I ∧ (∀ x ∈ I, 0 ≤ r₀ x) ∧ ContDiffOn ℝ 2 (fun x ↦ r₀ x * f (r₀ x)) I ∧
      (∀ x ∈ I, deriv (deriv (fun x' ↦ r₀ x' * f (r₀ x'))) x -
        B ^ 2 * (r₀ x * f (r₀ x)) - A * r₀ x + r₀ x * g (r₀ x) = 0) := by
  dsimp only
  let K : ℝ := A * σ ^ 2 / (2 * β * (σ + 1) * (σ + 2))
  let u : ℝ → ℝ := fun x ↦ C₂ + s * x
  have hu : ContDiff ℝ 2 u := contDiff_const.add (contDiff_const.mul contDiff_id)
  have hdu : deriv u = fun _ ↦ s := funext fun x' ↦
    ((((hasDerivAt_id x').const_mul s).const_add C₂).congr_deriv (mul_one s)).deriv
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hm := powerLaw_contDiffOn_and_ode (β := β) (γ := γ) (K := K) (B := B) hσ (by positivity) hu
  refine ⟨hm.1, fun x hx ↦ (hm.2.1 x hx).le, hm.2.2.1, fun x hx ↦ hm.2.2.2 x hx A ?_⟩
  have hd2 : deriv (deriv u) x = 0 := by rw [hdu, deriv_const']
  rw [hd2, hdu, hs_sq, sub_eq_zero.mpr hcond]
  dsimp [K]; field_simp [hσ.ne', hβ.ne']; ring

end Helpers

section Section31

/-- Equation `(eq05ab)` in Section 3.1: constant-amplitude traveling wave `r = A`,
`φ = B t + C₁ x + C₂ y + C₃` with `B = g(A) - f(A)(C₁² + C₂²)` solves `(eq04)`. -/
theorem travelingWave_solvesCartesianPolarSystem (f g : ℝ → ℝ) (A C₁ C₂ C₃ : ℝ) :
    SolvesCartesianPolarSystem f g
      (fun _ _ _ ↦ A)
      (fun x y t ↦ (g A - f A * (C₁ ^ 2 + C₂ ^ 2)) * t + C₁ * x + C₂ * y + C₃) := by
  rw [solvesCartesianPolarSystem_iff_on_univ,
    show (fun x y t ↦ (g A - f A * (C₁ ^ 2 + C₂ ^ 2)) * t + C₁ * x + C₂ * y + C₃) =
      fun x y t ↦ (g A - f A * (C₁ ^ 2 + C₂ ^ 2)) * t + (C₁ * x + C₂ * y + C₃) by ext; ring]
  rw [timePeriodic_polarSystemOn_iff (r₀ := fun _ _ ↦ A) (ξ := fun x y ↦ C₁ * x + C₂ * y + C₃)
    (hh_x := fun _ _ _ _ ↦ contDiffAt_const)
    (hh_y := fun _ _ _ _ ↦ contDiffAt_const)
    (hξ_x := fun _ _ _ _ ↦
      ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const).add contDiffAt_const)
    (hξ_y := fun _ _ _ _ ↦
      (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).add contDiffAt_const)]
  intro x y _ _
  have hx : ∀ x', pdx (fun x'' y' _ ↦ C₁ * x'' + C₂ * y' + C₃) x' y 0 = C₁ :=
    fun x' ↦ by rw [pdx_apply, deriv_add_const]; exact deriv_affine C₁ (C₂ * y) x'
  have hy : ∀ y', pdy (fun x' y'' _ ↦ C₁ * x' + C₂ * y'' + C₃) x y' 0 = C₂ :=
    fun y' ↦ by rw [pdy_apply, deriv_add_const, deriv_const_add]; exact deriv_mul_const C₂ y'
  rw [laplacian2D_const, pdx_const, pdy_const, hx x, hy y,
    laplacian2D_apply, pdx_apply, pdy_apply]
  simp_rw [hx, hy]; simp; ring

/-- Complex traveling-wave solution `(eq02)` + `(eq05ab)` of `(eq00b)` for `0 ≤ A`. -/
theorem travelingWave_solvesNLSE2D (f g : ℝ → ℝ) {A : ℝ} (hA : 0 ≤ A) (C₁ C₂ C₃ : ℝ) :
    SolvesNLSE2D f g
      (polarWave (fun _ _ _ ↦ A)
        (fun x y t ↦ (g A - f A * (C₁ ^ 2 + C₂ ^ 2)) * t + C₁ * x + C₂ * y + C₃)) :=
  (solvesNLSE2D_iff_on_univ f g _).mpr <| polarWave_solvesNLSE2DOn_of_system isOpen_univ
    (fun _ _ _ _ ↦ hA) (fun _ _ _ _ ↦ differentiableAt_const A)
    (fun x y _ _ ↦ (((differentiableAt_id.const_mul _).add_const (C₁ * x)).add_const
      (C₂ * y)).add_const C₃) (fun _ _ _ _ ↦ contDiffOn_const) (fun _ _ _ _ ↦ contDiffOn_const)
    (fun _ _ _ _ ↦ ((contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)).add
      contDiffOn_const).add contDiffOn_const)
    (fun _ _ _ _ ↦ ((contDiffOn_const.add contDiffOn_const).add
      (contDiffOn_const.mul contDiffOn_id)).add contDiffOn_const)
    ((solvesCartesianPolarSystem_iff_on_univ _ _ _ _).mp
      (travelingWave_solvesCartesianPolarSystem f g A C₁ C₂ C₃))

end Section31

section Section32

/-- Equations `(new01)–(new02)` (domain form): `r(x, y, t) = r₀(x)`, `φ(x, y, t) = A t + B y + C`
reduces `SolvesCartesianPolarSystemOn` on `{p | p.1 ∈ I}` to `(new02)` (`h = r₀ f(r₀)`). -/
theorem oneVar_solvesCartesianPolarSystemOn_iff (f g : ℝ → ℝ) (I : Set ℝ)
    (r₀ : ℝ → ℝ) (A B C : ℝ)
    (hh_reg : ∀ x ∈ I, ContDiffAt ℝ 2 (fun x' ↦ r₀ x' * f (r₀ x')) x) :
    SolvesCartesianPolarSystemOn f g {p : ℝ × ℝ × ℝ | p.1 ∈ I}
        (fun x _ _ ↦ r₀ x) (fun _ y t ↦ A * t + B * y + C) ↔
      ∀ x ∈ I, deriv (deriv (fun x' ↦ r₀ x' * f (r₀ x'))) x -
        B ^ 2 * (r₀ x * f (r₀ x)) - A * r₀ x + r₀ x * g (r₀ x) = 0 := by
  rw [show (fun _ y t ↦ A * t + B * y + C) = fun (_ : ℝ) y t ↦ A * t + (B * y + C) by ext; ring]
  rw [timePeriodic_polarSystemOn_iff (r₀ := fun x _ ↦ r₀ x) (ξ := fun _ y ↦ B * y + C)
    (hh_x := fun x _ _ hx ↦ hh_reg x hx)
    (hh_y := fun _ _ _ _ ↦ contDiffAt_const)
    (hξ_x := fun _ _ _ _ ↦ contDiffAt_const)
    (hξ_y := fun _ _ _ _ ↦ (contDiffAt_const.mul contDiffAt_id).add contDiffAt_const)]
  have h2 : ∀ x y, pdy (fun (_ : ℝ) y' _ ↦ B * y' + C) x y 0 = B :=
    fun x y ↦ by rw [pdy_only_y, deriv_affine]
  have hl : ∀ x y, laplacian2D (fun (_ : ℝ) y' _ ↦ B * y' + C) x y 0 = 0 := fun x y ↦ by
    rw [laplacian2D_only_y, show deriv (fun y' ↦ B * y' + C) = fun _ ↦ B from
      funext (deriv_affine B C), deriv_const']
  simp_rw [laplacian2D_only_x, pdx_only_x, pdy_only_x_t, pdx_only_y_t, h2, hl]
  exact ⟨fun H x hx ↦ by linarith [(H x 0 0 hx).1],
    fun H x _ _ hx ↦ ⟨by linarith [H x hx], by ring⟩⟩

/-- Global version of `(new01)–(new02)` on `ℝ`. -/
theorem oneVar_solvesCartesianPolarSystem_iff (f g : ℝ → ℝ) (r₀ : ℝ → ℝ) (A B C : ℝ)
    (hh_reg : ContDiff ℝ 2 (fun x ↦ r₀ x * f (r₀ x))) :
    SolvesCartesianPolarSystem f g (fun x _ _ ↦ r₀ x) (fun _ y t ↦ A * t + B * y + C) ↔
      ∀ x, deriv (deriv (fun x' ↦ r₀ x' * f (r₀ x'))) x -
        B ^ 2 * (r₀ x * f (r₀ x)) - A * r₀ x + r₀ x * g (r₀ x) = 0 := by
  rw [solvesCartesianPolarSystem_iff_on_univ]
  simpa using oneVar_solvesCartesianPolarSystemOn_iff f g Set.univ r₀ A B C
    (fun _ _ ↦ hh_reg.contDiffAt)

/-- Complex NLSE `(eq00b)` solution from a nonnegative `C^2` solution of `(new02)` on open `I`. -/
theorem oneVar_solvesNLSE2DOn_of_ode {f g : ℝ → ℝ} {I : Set ℝ} {r₀ : ℝ → ℝ} {A B C : ℝ}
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
    ((oneVar_solvesCartesianPolarSystemOn_iff f g I r₀ A B C
      (fun _ hx ↦ hh_smooth.contDiffAt (hI.mem_nhds hx))).mpr hode)

/-- Global version of `oneVar_solvesNLSE2DOn_of_ode` on `ℝ³`. -/
theorem oneVar_solvesNLSE2D_of_ode {f g : ℝ → ℝ} {r₀ : ℝ → ℝ} {A B C : ℝ}
    (hr_nonneg : ∀ x, 0 ≤ r₀ x) (hh_smooth : ContDiff ℝ 2 (fun x ↦ r₀ x * f (r₀ x)))
    (hode : ∀ x, deriv (deriv (fun x' ↦ r₀ x' * f (r₀ x'))) x -
      B ^ 2 * (r₀ x * f (r₀ x)) - A * r₀ x + r₀ x * g (r₀ x) = 0) :
    SolvesNLSE2D f g (polarWave (fun x _ _ ↦ r₀ x) (fun _ y t ↦ A * t + B * y + C)) := by
  rw [solvesNLSE2D_iff_on_univ]
  simpa using oneVar_solvesNLSE2DOn_of_ode isOpen_univ (fun x _ ↦ hr_nonneg x)
    hh_smooth.contDiffOn (fun x _ ↦ hode x)

/-- Equation `(eq06*****)` differential identity: derivative of `(h')² - B² h² - 2 F(h)`. -/
theorem firstIntegral_hasDerivAt {g r₀ h F : ℝ → ℝ} (A B x : ℝ)
    (hh1 : HasDerivAt h (deriv h x) x) (hh2 : HasDerivAt (deriv h) (deriv (deriv h) x) x)
    (hF : HasDerivAt (fun x' ↦ F (h x')) ((A * r₀ x - r₀ x * g (r₀ x)) * deriv h x) x) :
    HasDerivAt (fun x' ↦ deriv h x' ^ 2 - B ^ 2 * h x' ^ 2 - 2 * F (h x'))
      (2 * deriv h x * (deriv (deriv h) x - B ^ 2 * h x - A * r₀ x + r₀ x * g (r₀ x))) x :=
  (((hh2.fun_pow 2).fun_sub ((hh1.fun_pow 2).const_mul (B ^ 2))).fun_sub
    (hF.const_mul 2)).congr_deriv (by norm_num; ring)

/-- Equation `(eq06*****)`: on connected open `I`, `(new02)` gives `(h')² = B² h² + 2 F + C₁`. -/
theorem firstIntegral_of_ode {g r₀ h F : ℝ → ℝ} {I : Set ℝ} {A B : ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (hI_ne : I.Nonempty)
    (hh : ContDiffOn ℝ 2 h I)
    (hF : ∀ x ∈ I, HasDerivAt (fun x' ↦ F (h x'))
      ((A * r₀ x - r₀ x * g (r₀ x)) * deriv h x) x)
    (hode : ∀ x ∈ I, deriv (deriv h) x - B ^ 2 * h x - A * r₀ x + r₀ x * g (r₀ x) = 0) :
    ∃ C₁ : ℝ, ∀ x ∈ I, deriv h x ^ 2 = B ^ 2 * h x ^ 2 + 2 * F (h x) + C₁ := by
  let E : ℝ → ℝ := fun x' ↦ deriv h x' ^ 2 - B ^ 2 * h x' ^ 2 - 2 * F (h x')
  have hE : ∀ x ∈ I, HasDerivAt E 0 x := fun x hx ↦ by
    obtain ⟨hh1, hh2⟩ := contDiffOn_open_hasDerivAt_second hI_open hh hx
    simpa [E, hode x hx] using firstIntegral_hasDerivAt A B x (hh1 x hx) hh2 (hF x hx)
  obtain ⟨x₀, hx₀⟩ := hI_ne; refine ⟨E x₀, fun x hx ↦ ?_⟩
  have hconst := hI_open.is_const_of_deriv_eq_zero hI_conn (fun y hy ↦
    (hE y hy).differentiableAt.differentiableWithinAt) (fun y hy ↦ (hE y hy).deriv) hx hx₀
  dsimp [E] at hconst; linarith

/-- Nonnegativity of the first-integral right-hand side in `(eq06*****)`:
`(h')² = B² h² + 2 F(h) + C₁` implies `0 ≤ B² h² + 2 F(h) + C₁` on `I`. -/
theorem firstIntegral_nonneg_of_ode {g r₀ h F : ℝ → ℝ} {I : Set ℝ} {A B : ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (hI_ne : I.Nonempty)
    (hh : ContDiffOn ℝ 2 h I)
    (hF : ∀ x ∈ I, HasDerivAt (fun x' ↦ F (h x'))
      ((A * r₀ x - r₀ x * g (r₀ x)) * deriv h x) x)
    (hode : ∀ x ∈ I, deriv (deriv h) x - B ^ 2 * h x - A * r₀ x + r₀ x * g (r₀ x) = 0) :
    ∃ C₁ : ℝ, ∀ x ∈ I,
      deriv h x ^ 2 = B ^ 2 * h x ^ 2 + 2 * F (h x) + C₁ ∧
        0 ≤ B ^ 2 * h x ^ 2 + 2 * F (h x) + C₁ := by
  obtain ⟨C₁, hC₁⟩ := firstIntegral_of_ode hI_open hI_conn hI_ne hh hF hode
  exact ⟨C₁, fun x hx ↦ ⟨hC₁ x hx, (hC₁ x hx).symm ▸ sq_nonneg (deriv h x)⟩⟩

/-- Converse to `(eq06*****)`: `(h')² = B² h² + 2 F(h) + C₁` with `h'(x) ≠ 0` gives `(new02)`. -/
theorem ode_of_firstIntegral {g r₀ h F : ℝ → ℝ} {I : Set ℝ} {A B C₁ x : ℝ}
    (hI : IsOpen I) (hx : x ∈ I) (hh : ContDiffOn ℝ 2 h I)
    (hF : HasDerivAt (fun x' ↦ F (h x')) ((A * r₀ x - r₀ x * g (r₀ x)) * deriv h x) x)
    (hfi : ∀ x' ∈ I, deriv h x' ^ 2 = B ^ 2 * h x' ^ 2 + 2 * F (h x') + C₁)
    (hderiv_ne : deriv h x ≠ 0) :
    deriv (deriv h) x - B ^ 2 * h x - A * r₀ x + r₀ x * g (r₀ x) = 0 := by
  obtain ⟨hh1, hh2⟩ := contDiffOn_open_hasDerivAt_second hI hh hx
  have hE_eq : (fun x' ↦ deriv h x' ^ 2 - B ^ 2 * h x' ^ 2 - 2 * F (h x')) =ᶠ[nhds x]
      fun _ ↦ C₁ :=
    Filter.eventually_of_mem (hI.mem_nhds hx) fun x' hx' ↦ by linarith [hfi x' hx']
  have hdz : deriv (fun x' ↦ deriv h x' ^ 2 - B ^ 2 * h x' ^ 2 - 2 * F (h x')) x = 0 := by
    rw [hE_eq.deriv_eq, deriv_const']
  rw [(firstIntegral_hasDerivAt A B x (hh1 x hx) hh2 hF).deriv] at hdz
  exact (mul_eq_zero.mp hdz).resolve_left (mul_ne_zero two_ne_zero hderiv_ne)

/-- Explicit quadrature form of `(eq06*****)` using `dh = [f(r) + r f'(r)] dr`. -/
theorem firstIntegral_intervalIntegral_hasDerivAt {f g r₀ : ℝ → ℝ} (A B r₁ x : ℝ)
    (hg : Continuous g) (hΦ : ContDiff ℝ 2 (fun u ↦ u * f u)) (hr₀ : ContDiff ℝ 2 r₀) :
    let h := fun x' ↦ r₀ x' * f (r₀ x')
    HasDerivAt
      (fun x' ↦ deriv h x' ^ 2 - B ^ 2 * h x' ^ 2 -
        2 * ∫ s in r₁..r₀ x', (A * s - s * g s) * deriv (fun u ↦ u * f u) s)
      (2 * deriv h x *
        (deriv (deriv h) x - B ^ 2 * h x - A * r₀ x + r₀ x * g (r₀ x))) x := by
  let Φ : ℝ → ℝ := fun u ↦ u * f u
  let F : ℝ → ℝ := fun r ↦ ∫ s in r₁..r, (A * s - s * g s) * deriv Φ s
  have hint : Continuous (fun s ↦ (A * s - s * g s) * deriv Φ s) :=
    ((continuous_const.mul continuous_id).sub (continuous_id.mul hg)).mul
      (hΦ.continuous_deriv (by norm_num))
  have hr₀_d := (hr₀.differentiable (by norm_num)).differentiableAt.hasDerivAt (x := x)
  have hΦ_d := (hΦ.differentiable (by norm_num)).differentiableAt.hasDerivAt (x := r₀ x)
  have hFx : HasDerivAt (fun x' ↦ F (r₀ x'))
      ((A * r₀ x - r₀ x * g (r₀ x)) * deriv (fun x' ↦ r₀ x' * f (r₀ x')) x) x := by
    have hF_d := intervalIntegral.integral_hasDerivAt_right (hint.intervalIntegrable r₁ (r₀ x))
      hint.stronglyMeasurable.stronglyMeasurableAtFilter hint.continuousAt
    refine (hF_d.comp x hr₀_d).congr_deriv ?_
    change _ = (A * r₀ x - r₀ x * g (r₀ x)) * deriv (Φ ∘ r₀) x
    rw [(hΦ_d.comp x hr₀_d).deriv, mul_assoc]
  obtain ⟨hh1, hh2⟩ := contDiffOn_open_hasDerivAt_second isOpen_univ
    (u := fun x' ↦ r₀ x' * f (r₀ x')) (hΦ.comp hr₀).contDiffOn (Set.mem_univ x)
  exact (((hh2.fun_pow 2).fun_sub ((hh1 x (Set.mem_univ x)).fun_pow 2 |>.const_mul (B ^ 2))
    ).fun_sub (hFx.const_mul 2)).congr_deriv (by norm_num; ring)

/-- Global first integral `(eq06*****)` in explicit `intervalIntegral` form for `(new02)`. -/
theorem firstIntegral_intervalIntegral_of_ode {f g r₀ : ℝ → ℝ} {A B r₁ : ℝ}
    (hg : Continuous g) (hΦ : ContDiff ℝ 2 (fun u ↦ u * f u)) (hr₀ : ContDiff ℝ 2 r₀)
    (hode : ∀ x, deriv (deriv (fun x' ↦ r₀ x' * f (r₀ x'))) x -
      B ^ 2 * (r₀ x * f (r₀ x)) - A * r₀ x + r₀ x * g (r₀ x) = 0) :
    let h := fun x' ↦ r₀ x' * f (r₀ x')
    ∃ C₁ : ℝ, ∀ x, deriv h x ^ 2 = B ^ 2 * h x ^ 2 +
      2 * (∫ s in r₁..r₀ x, (A * s - s * g s) * deriv (fun u ↦ u * f u) s) + C₁ := by
  let E : ℝ → ℝ := fun x' ↦ deriv (fun x'' ↦ r₀ x'' * f (r₀ x'')) x' ^ 2 -
    B ^ 2 * (r₀ x' * f (r₀ x')) ^ 2 -
    2 * ∫ s in r₁..r₀ x', (A * s - s * g s) * deriv (fun u ↦ u * f u) s
  have hE : ∀ x, HasDerivAt E 0 x := fun x ↦ by
    simpa [E, hode x] using
      firstIntegral_intervalIntegral_hasDerivAt (f := f) (g := g) (r₀ := r₀) A B r₁ x hg hΦ hr₀
  refine ⟨E 0, fun x ↦ ?_⟩
  have hc := is_const_of_deriv_eq_zero (fun y ↦ (hE y).differentiableAt)
    (fun y ↦ (hE y).deriv) x 0
  dsimp [E] at hc; linarith

/-- Equation `(eq06******)` (forward): `d/dx ∫ u in h₀..h x', R u ^ (-1/2) = ±1`
implies `(h'(x))² = R(h(x))`. -/
theorem quadrature_deriv_sq_eq {h R : ℝ → ℝ} {J : Set ℝ} {h₀ x s : ℝ}
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hh₀ : h₀ ∈ J) (hhx : h x ∈ J)
    (hR_cont : ContinuousOn R J) (hR_pos : ∀ u ∈ J, 0 < R u)
    (hh_diff : DifferentiableAt ℝ h x) (hs : s = 1 ∨ s = -1)
    (hquad : deriv (fun x' ↦ ∫ u in h₀..h x', (R u) ^ (-1 / 2 : ℝ)) x = s) :
    deriv h x ^ 2 = R (h x) := by
  obtain ⟨hQ, hgR_sq⟩ :=
    intervalIntegral_rpow_half_hasDerivAt hJ_open hJ_conv hh₀ hhx hR_cont hR_pos hh_diff
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsq : (R (h x))⁻¹ * deriv h x ^ 2 = 1 := by
    rw [← hgR_sq, ← mul_pow, ← hQ.deriv, hquad, hs_sq]
  rw [← one_mul (deriv h x ^ 2), ← mul_inv_cancel₀ (hR_pos (h x) hhx).ne', mul_assoc, hsq,
    mul_one]

/-- Equation `(eq06******)` (converse): `(h')² = R(h)` with `0 < s * h'` yields
`∫ u in h₀..h x, R u ^ (-1/2) = C₂ + s * x`. -/
theorem quadrature_of_deriv_sq_eq {h R : ℝ → ℝ} {I J : Set ℝ} {h₀ s : ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (hI_ne : I.Nonempty)
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hh₀ : h₀ ∈ J)
    (hmaps : Set.MapsTo h I J) (hR_cont : ContinuousOn R J) (hR_pos : ∀ u ∈ J, 0 < R u)
    (hh_diff : DifferentiableOn ℝ h I) (hs : s = 1 ∨ s = -1)
    (hsign : ∀ x ∈ I, 0 < s * deriv h x) (hsq : ∀ x ∈ I, deriv h x ^ 2 = R (h x)) :
    ∃ C₂ : ℝ, ∀ x ∈ I, ∫ u in h₀..h x, (R u) ^ (-1 / 2 : ℝ) = C₂ + s * x := by
  let Φ : ℝ → ℝ := fun x' ↦ (∫ u in h₀..h x', (R u) ^ (-1 / 2 : ℝ)) - s * x'
  have hΦ_deriv : ∀ x ∈ I, HasDerivAt Φ 0 x := fun x hx ↦ by
    have hhx := hmaps hx; have hRx := hR_pos (h x) hhx
    obtain ⟨hQx, hgR_sq⟩ := intervalIntegral_rpow_half_hasDerivAt hJ_open hJ_conv hh₀ hhx
      hR_cont hR_pos (hh_diff.differentiableAt (hI_open.mem_nhds hx))
    have hprod : (R (h x)) ^ (-1 / 2 : ℝ) * deriv h x = s := by
      have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
      have hsq_eq : ((R (h x)) ^ (-1 / 2 : ℝ) * deriv h x) ^ 2 = s ^ 2 := by
        rw [mul_pow, hgR_sq, hsq x hx, inv_mul_cancel₀ hRx.ne', hs_sq]
      refine (sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq).resolve_right fun hneg ↦ ?_
      have hpos' : 0 < s * ((R (h x)) ^ (-1 / 2 : ℝ) * deriv h x) := by
        rw [mul_left_comm]; exact mul_pos (Real.rpow_pos_of_pos hRx _) (hsign x hx)
      rw [hneg, mul_neg, ← sq, hs_sq] at hpos'; linarith
    exact (hQx.fun_sub (hasDerivAt_mul_const s x)).congr_deriv (by rw [hprod, sub_self])
  obtain ⟨x₀, hx₀⟩ := hI_ne
  refine ⟨Φ x₀, fun x hx ↦ ?_⟩
  have hconst := hI_open.is_const_of_deriv_eq_zero hI_conn (fun y hy ↦
    (hΦ_deriv y hy).differentiableAt.differentiableWithinAt) (fun y hy ↦ (hΦ_deriv y hy).deriv)
    hx hx₀
  dsimp [Φ] at hconst ⊢; linarith

/-- Combined `(eq06******)` theorem: an implicit quadrature solution on open `I`
solves `(new02)`. -/
theorem quadrature_solvesODEOn {g r₀ h F : ℝ → ℝ} {I J : Set ℝ} {A B C₁ C₂ h₀ s x : ℝ}
    (hI : IsOpen I) (hx : x ∈ I) (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hh₀ : h₀ ∈ J)
    (hmaps : Set.MapsTo h I J) (hh : ContDiffOn ℝ 2 h I) (hF_cont : ContinuousOn F J)
    (hF : HasDerivAt (fun x' ↦ F (h x')) ((A * r₀ x - r₀ x * g (r₀ x)) * deriv h x) x)
    (hR_pos : ∀ u ∈ J, 0 < B ^ 2 * u ^ 2 + 2 * F u + C₁) (hs : s = 1 ∨ s = -1)
    (hquad : ∀ x' ∈ I, ∫ u in h₀..h x', (B ^ 2 * u ^ 2 + 2 * F u + C₁) ^ (-1 / 2 : ℝ) =
      C₂ + s * x') :
    deriv (deriv h) x - B ^ 2 * h x - A * r₀ x + r₀ x * g (r₀ x) = 0 := by
  let R : ℝ → ℝ := fun u ↦ B ^ 2 * u ^ 2 + 2 * F u + C₁
  have hR_cont : ContinuousOn R J := ((continuousOn_const.mul (continuousOn_id.pow 2)).add
    (continuousOn_const.mul hF_cont)).add continuousOn_const
  have hsq : ∀ x' ∈ I, deriv h x' ^ 2 = R (h x') := fun x' hx' ↦ by
    have hev : (fun y ↦ ∫ u in h₀..h y, (R u) ^ (-1 / 2 : ℝ)) =ᶠ[nhds x'] fun y ↦ C₂ + s * y :=
      Filter.eventually_of_mem (hI.mem_nhds hx') hquad
    exact quadrature_deriv_sq_eq hJ_open hJ_conv hh₀ (hmaps hx') hR_cont hR_pos
      ((hh.differentiableOn (by norm_num)).differentiableAt (hI.mem_nhds hx')) hs
      (by rw [hev.deriv_eq, deriv_const_add, deriv_mul_const s x'])
  exact ode_of_firstIntegral hI hx hh hF hsq fun hz ↦ by
    have := hsq x hx; rw [hz, zero_pow two_ne_zero] at this; linarith [hR_pos (h x) (hmaps hx)]

/-- Power-law explicit hyperbolic solution of `(new02)` in Section 3.2 (`β B² > γ`,
`f(r) = β r^σ`, `g(r) = γ r^σ`). -/
theorem powerLaw_hyperbolic_ode {β γ σ A B s : ℝ}
    (hβ : 0 < β) (hσ : 0 < σ) (hA : 0 < A) (hcond : γ < β * B ^ 2)
    (hs : s = 1 ∨ s = -1) (C₂ : ℝ) :
    let f : ℝ → ℝ := fun r ↦ β * r ^ σ
    let g : ℝ → ℝ := fun r ↦ γ * r ^ σ
    let r₀ : ℝ → ℝ := fun x ↦
      ((2 * A * (σ + 1) / ((σ + 2) * (β * B ^ 2 - γ))) *
        Real.sinh ((σ * Real.sqrt (β * B ^ 2 - γ) / (2 * Real.sqrt β * (σ + 1))) *
          (C₂ + s * x)) ^ 2) ^ (1 / σ)
    let I : Set ℝ :=
      {x : ℝ | Real.sinh ((σ * Real.sqrt (β * B ^ 2 - γ) / (2 * Real.sqrt β * (σ + 1))) *
        (C₂ + s * x)) ≠ 0}
    ∀ x ∈ I, deriv (deriv (fun x' ↦ r₀ x' * f (r₀ x'))) x -
      B ^ 2 * (r₀ x * f (r₀ x)) - A * r₀ x + r₀ x * g (r₀ x) = 0 :=
  (powerLaw_trigHyp_core (B := B) hβ hσ hA (sub_pos.mpr hcond) (one_mul _).symm (Or.inl rfl) hs
    Real.contDiff_sinh Real.hasDerivAt_sinh
    (fun y ↦ (Real.hasDerivAt_cosh y).congr_deriv (one_mul _).symm)
    (fun y ↦ by linarith [Real.cosh_sq_sub_sinh_sq y]) C₂).2.2.2

/-- Power-law explicit hyperbolic 2D NLSE `(eq00b)` solution in Section 3.2 (`β B² > γ`). -/
theorem powerLaw_hyperbolic_solvesNLSE2DOn {β γ σ A B s : ℝ}
    (hβ : 0 < β) (hσ : 0 < σ) (hA : 0 < A) (hcond : γ < β * B ^ 2)
    (hs : s = 1 ∨ s = -1) (C₂ C : ℝ) :
    let μ : ℝ := σ * Real.sqrt (β * B ^ 2 - γ) / (2 * Real.sqrt β * (σ + 1))
    let r₀ : ℝ → ℝ := fun x ↦
      ((2 * A * (σ + 1) / ((σ + 2) * (β * B ^ 2 - γ))) *
        Real.sinh (μ * (C₂ + s * x)) ^ 2) ^ (1 / σ)
    let I : Set ℝ := {x : ℝ | Real.sinh (μ * (C₂ + s * x)) ≠ 0}
    SolvesNLSE2DOn (fun r ↦ β * r ^ σ) (fun r ↦ γ * r ^ σ) {p : ℝ × ℝ × ℝ | p.1 ∈ I}
      (polarWave (fun x _ _ ↦ r₀ x) (fun _ y t ↦ A * t + B * y + C)) := by
  have hc := powerLaw_trigHyp_core (B := B) hβ hσ hA (sub_pos.mpr hcond) (one_mul _).symm
    (Or.inl rfl) hs Real.contDiff_sinh Real.hasDerivAt_sinh
    (fun y ↦ (Real.hasDerivAt_cosh y).congr_deriv (one_mul _).symm)
    (fun y ↦ by linarith [Real.cosh_sq_sub_sinh_sq y]) C₂
  exact oneVar_solvesNLSE2DOn_of_ode hc.1 hc.2.1 hc.2.2.1 hc.2.2.2

/-- Non-vacuous witness for the Section 3.2 power-law hyperbolic family (`β = 2`, `γ = 1`,
`σ = 1`, `A = 1`, `B = 1`, `C₂ = 0`, `C = 0`, `s = 1`, `x = 1`). -/
theorem powerLaw_hyperbolic_witness :
    let μ : ℝ := 1 * Real.sqrt (2 * 1 ^ 2 - 1) / (2 * Real.sqrt 2 * (1 + 1))
    let r₀ : ℝ → ℝ := fun x ↦
      ((2 * 1 * (1 + 1) / ((1 + 2) * (2 * 1 ^ 2 - 1))) *
        Real.sinh (μ * (0 + 1 * x)) ^ 2) ^ ((1 : ℝ) / 1)
    let I : Set ℝ := {x : ℝ | Real.sinh (μ * (0 + 1 * x)) ≠ 0}
    (1 : ℝ) ∈ I ∧ 0 < r₀ 1 ∧
      SolvesNLSE2DOn (fun r ↦ 2 * r ^ (1 : ℝ)) (fun r ↦ 1 * r ^ (1 : ℝ))
        {p : ℝ × ℝ × ℝ | p.1 ∈ I}
        (polarWave (fun x _ _ ↦ r₀ x) (fun _ y t ↦ 1 * t + 1 * y + 0)) := by
  dsimp only
  have hmem : (1 : ℝ) ∈ {x : ℝ | Real.sinh
      ((1 * Real.sqrt (2 * 1 ^ 2 - 1) / (2 * Real.sqrt 2 * (1 + 1))) * (0 + 1 * x)) ≠ 0} := by
    change Real.sinh _ ≠ 0
    exact (Real.sinh_pos_iff.mpr (by positivity)).ne'
  refine ⟨hmem, Real.rpow_pos_of_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hmem)) _, ?_⟩
  exact powerLaw_hyperbolic_solvesNLSE2DOn (β := 2) (γ := 1) (σ := 1) (A := 1) (B := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl) 0 0

/-- Power-law explicit trigonometric solution of `(new02)` in Section 3.2 (`β B² < γ`,
`f(r) = β r^σ`, `g(r) = γ r^σ`). -/
theorem powerLaw_trig_ode {β γ σ A B s : ℝ}
    (hβ : 0 < β) (hσ : 0 < σ) (hA : 0 < A) (hcond : β * B ^ 2 < γ)
    (hs : s = 1 ∨ s = -1) (C₂ : ℝ) :
    let f : ℝ → ℝ := fun r ↦ β * r ^ σ
    let g : ℝ → ℝ := fun r ↦ γ * r ^ σ
    let r₀ : ℝ → ℝ := fun x ↦
      ((2 * A * (σ + 1) / ((σ + 2) * (γ - β * B ^ 2))) *
        Real.sin ((σ * Real.sqrt (γ - β * B ^ 2) / (2 * Real.sqrt β * (σ + 1))) *
          (C₂ + s * x)) ^ 2) ^ (1 / σ)
    let I : Set ℝ :=
      {x : ℝ | Real.sin ((σ * Real.sqrt (γ - β * B ^ 2) / (2 * Real.sqrt β * (σ + 1))) *
        (C₂ + s * x)) ≠ 0}
    ∀ x ∈ I, deriv (deriv (fun x' ↦ r₀ x' * f (r₀ x'))) x -
      B ^ 2 * (r₀ x * f (r₀ x)) - A * r₀ x + r₀ x * g (r₀ x) = 0 :=
  (powerLaw_trigHyp_core (B := B) hβ hσ hA (sub_pos.mpr hcond) (by ring) (Or.inr rfl) hs
    Real.contDiff_sin Real.hasDerivAt_sin
    (fun y ↦ (Real.hasDerivAt_cos y).congr_deriv (by ring))
    (fun y ↦ by linarith [Real.sin_sq_add_cos_sq y]) C₂).2.2.2

/-- Power-law explicit trigonometric 2D NLSE `(eq00b)` solution in Section 3.2 (`β B² < γ`). -/
theorem powerLaw_trig_solvesNLSE2DOn {β γ σ A B s : ℝ}
    (hβ : 0 < β) (hσ : 0 < σ) (hA : 0 < A) (hcond : β * B ^ 2 < γ)
    (hs : s = 1 ∨ s = -1) (C₂ C : ℝ) :
    let μ : ℝ := σ * Real.sqrt (γ - β * B ^ 2) / (2 * Real.sqrt β * (σ + 1))
    let r₀ : ℝ → ℝ := fun x ↦
      ((2 * A * (σ + 1) / ((σ + 2) * (γ - β * B ^ 2))) *
        Real.sin (μ * (C₂ + s * x)) ^ 2) ^ (1 / σ)
    let I : Set ℝ := {x : ℝ | Real.sin (μ * (C₂ + s * x)) ≠ 0}
    SolvesNLSE2DOn (fun r ↦ β * r ^ σ) (fun r ↦ γ * r ^ σ) {p : ℝ × ℝ × ℝ | p.1 ∈ I}
      (polarWave (fun x _ _ ↦ r₀ x) (fun _ y t ↦ A * t + B * y + C)) := by
  have hc := powerLaw_trigHyp_core (γ := γ) (B := B) hβ hσ hA (sub_pos.mpr hcond) (by ring)
    (Or.inr rfl) hs Real.contDiff_sin Real.hasDerivAt_sin
    (fun y ↦ (Real.hasDerivAt_cos y).congr_deriv (by ring))
    (fun y ↦ by linarith [Real.sin_sq_add_cos_sq y]) C₂
  exact oneVar_solvesNLSE2DOn_of_ode hc.1 hc.2.1 hc.2.2.1 hc.2.2.2

/-- Non-vacuous witness for the Section 3.2 power-law trigonometric family (`β = 1`, `γ = 2`,
`σ = 1`, `A = 1`, `B = 1`, `C₂ = 0`, `C = 0`, `s = 1`, `x = 1`). -/
theorem powerLaw_trig_witness :
    let μ : ℝ := 1 * Real.sqrt (2 - 1 * 1 ^ 2) / (2 * Real.sqrt 1 * (1 + 1))
    let r₀ : ℝ → ℝ := fun x ↦
      ((2 * 1 * (1 + 1) / ((1 + 2) * (2 - 1 * 1 ^ 2))) *
        Real.sin (μ * (0 + 1 * x)) ^ 2) ^ ((1 : ℝ) / 1)
    let I : Set ℝ := {x : ℝ | Real.sin (μ * (0 + 1 * x)) ≠ 0}
    (1 : ℝ) ∈ I ∧ 0 < r₀ 1 ∧
      SolvesNLSE2DOn (fun r ↦ 1 * r ^ (1 : ℝ)) (fun r ↦ 2 * r ^ (1 : ℝ))
        {p : ℝ × ℝ × ℝ | p.1 ∈ I}
        (polarWave (fun x _ _ ↦ r₀ x) (fun _ y t ↦ 1 * t + 1 * y + 0)) := by
  dsimp only
  have hmem : (1 : ℝ) ∈ {x : ℝ | Real.sin
      ((1 * Real.sqrt (2 - 1 * 1 ^ 2) / (2 * Real.sqrt 1 * (1 + 1))) * (0 + 1 * x)) ≠ 0} := by
    change Real.sin _ ≠ 0
    have harg : (1 * Real.sqrt (2 - 1 * (1 : ℝ) ^ 2) / (2 * Real.sqrt 1 * (1 + 1))) *
        (0 + 1 * 1) = 1 / 4 := by norm_num
    rw [harg]
    exact (Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])).ne'
  refine ⟨hmem, Real.rpow_pos_of_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hmem)) _, ?_⟩
  exact powerLaw_trig_solvesNLSE2DOn (β := 1) (γ := 2) (σ := 1) (A := 1) (B := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl) 0 0

/-- Power-law explicit quadratic solution of `(new02)` in Section 3.2 (`β B² = γ`,
`f(r) = β r^σ`, `g(r) = γ r^σ`). -/
theorem powerLaw_quadratic_ode {β γ σ A B s : ℝ}
    (hβ : 0 < β) (hσ : 0 < σ) (hA : 0 < A) (hcond : β * B ^ 2 = γ)
    (hs : s = 1 ∨ s = -1) (C₂ : ℝ) :
    let f : ℝ → ℝ := fun r ↦ β * r ^ σ
    let g : ℝ → ℝ := fun r ↦ γ * r ^ σ
    let r₀ : ℝ → ℝ := fun x ↦
      ((A * σ ^ 2 / (2 * β * (σ + 1) * (σ + 2))) * (C₂ + s * x) ^ 2) ^ (1 / σ)
    let I : Set ℝ := {x : ℝ | C₂ + s * x ≠ 0}
    ∀ x ∈ I, deriv (deriv (fun x' ↦ r₀ x' * f (r₀ x'))) x -
      B ^ 2 * (r₀ x * f (r₀ x)) - A * r₀ x + r₀ x * g (r₀ x) = 0 :=
  (powerLaw_quadratic_core hβ hσ hA hcond hs C₂).2.2.2

/-- Power-law explicit quadratic 2D NLSE `(eq00b)` solution in Section 3.2 (`β B² = γ`). -/
theorem powerLaw_quadratic_solvesNLSE2DOn {β γ σ A B s : ℝ}
    (hβ : 0 < β) (hσ : 0 < σ) (hA : 0 < A) (hcond : β * B ^ 2 = γ)
    (hs : s = 1 ∨ s = -1) (C₂ C : ℝ) :
    let r₀ : ℝ → ℝ := fun x ↦
      ((A * σ ^ 2 / (2 * β * (σ + 1) * (σ + 2))) * (C₂ + s * x) ^ 2) ^ (1 / σ)
    let I : Set ℝ := {x : ℝ | C₂ + s * x ≠ 0}
    SolvesNLSE2DOn (fun r ↦ β * r ^ σ) (fun r ↦ γ * r ^ σ) {p : ℝ × ℝ × ℝ | p.1 ∈ I}
      (polarWave (fun x _ _ ↦ r₀ x) (fun _ y t ↦ A * t + B * y + C)) := by
  have hc := powerLaw_quadratic_core hβ hσ hA hcond hs C₂
  exact oneVar_solvesNLSE2DOn_of_ode hc.1 hc.2.1 hc.2.2.1 hc.2.2.2

/-- Non-vacuous witness for the Section 3.2 power-law quadratic family (`β = 1`, `γ = 1`,
`σ = 1`, `A = 1`, `B = 1`, `C₂ = 0`, `C = 0`, `s = 1`, `x = 1`). -/
theorem powerLaw_quadratic_witness :
    let r₀ : ℝ → ℝ := fun x ↦
      ((1 * 1 ^ 2 / (2 * 1 * (1 + 1) * (1 + 2))) * (0 + 1 * x) ^ 2) ^ ((1 : ℝ) / 1)
    let I : Set ℝ := {x : ℝ | (0 : ℝ) + 1 * x ≠ 0}
    (1 : ℝ) ∈ I ∧ 0 < r₀ 1 ∧
      SolvesNLSE2DOn (fun r ↦ 1 * r ^ (1 : ℝ)) (fun r ↦ 1 * r ^ (1 : ℝ))
        {p : ℝ × ℝ × ℝ | p.1 ∈ I}
        (polarWave (fun x _ _ ↦ r₀ x) (fun _ y t ↦ 1 * t + 1 * y + 0)) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, ?_⟩
  exact powerLaw_quadratic_solvesNLSE2DOn (β := 1) (γ := 1) (σ := 1) (A := 1) (B := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl) 0 0


/-- Remark 3 (first part): if `r = r₀(x)`, `φ = A t + θ(y)` solves `SolvesCartesianPolarSystem`
and `r₀ f(r₀)` is not identically zero, then `θ''(y) = 0`. -/
theorem remark3_phase_second_deriv_eq_zero {f g r₀ θ : ℝ → ℝ} {A : ℝ}
    (hne : ∃ x₀, r₀ x₀ * f (r₀ x₀) ≠ 0)
    (hsys : SolvesCartesianPolarSystem f g (fun x _ _ ↦ r₀ x) (fun _ y t ↦ A * t + θ y)) :
    ∀ y, deriv (deriv θ) y = 0 := by
  rw [solvesCartesianPolarSystem_iff] at hsys
  obtain ⟨x₀, hx₀⟩ := hne; intro y
  have h2 := (hsys x₀ y 0).2.2.2.2.2.2.2
  have hlap : laplacian2D (fun _ y' t' ↦ A * t' + θ y') x₀ y 0 = deriv (deriv θ) y := by
    rw [laplacian2D_apply]
    simp [pdx_apply, pdy_apply]
  rw [pdt_only_x_y, pdy_only_x_t, pdx_only_y_t, hlap] at h2
  exact (mul_eq_zero.mp (by linarith :
    (r₀ x₀ * f (r₀ x₀)) * deriv (deriv θ) y = 0)).resolve_left hx₀

/-- Remark 3 (conclusion): for `C^2` `θ`, `θ(y) = B y + C`, reducing to `(new01)`. -/
theorem remark3_phase_affine {f g r₀ θ : ℝ → ℝ} {A : ℝ}
    (hne : ∃ x₀, r₀ x₀ * f (r₀ x₀) ≠ 0) (hθ : ContDiff ℝ 2 θ)
    (hsys : SolvesCartesianPolarSystem f g (fun x _ _ ↦ r₀ x) (fun _ y t ↦ A * t + θ y)) :
    ∃ B C : ℝ, ∀ y, θ y = B * y + C := by
  have h2 := remark3_phase_second_deriv_eq_zero hne hsys
  have hθ1 : Differentiable ℝ θ := hθ.differentiable (by norm_num)
  have hB : ∀ y, deriv θ y = deriv θ 0 := fun y ↦ is_const_of_deriv_eq_zero (fun z ↦
    (contDiffOn_open_hasDerivAt_second isOpen_univ hθ.contDiffOn
      (Set.mem_univ z)).2.differentiableAt) h2 y 0
  refine ⟨deriv θ 0, θ 0, fun y ↦ ?_⟩
  have hc := is_const_of_deriv_eq_zero (hθ1.fun_sub (differentiable_id.const_mul (deriv θ 0)))
    (fun z ↦ by rw [((hθ1 z).hasDerivAt.fun_sub ((hasDerivAt_id z).const_mul _)).deriv, hB z,
      mul_one, sub_self]) y 0
  simp only [id_eq] at hc; linarith

/-- Remark 4: `r = r₀(x)`, `φ = A t + B y + ζ(x)` reduces `SolvesCartesianPolarSystem` to a 1D
coupled ODE system for `h = r₀ f(r₀)` and `ζ`. -/
theorem remark4_solvesCartesianPolarSystem_iff (f g r₀ ζ : ℝ → ℝ) (A B : ℝ)
    (hh_reg : ContDiff ℝ 2 (fun x ↦ r₀ x * f (r₀ x))) (hζ_reg : ContDiff ℝ 2 ζ) :
    let h := fun x ↦ r₀ x * f (r₀ x)
    SolvesCartesianPolarSystem f g (fun x _ _ ↦ r₀ x) (fun x y t ↦ A * t + B * y + ζ x) ↔
      ∀ x, (-r₀ x * A + deriv (deriv h) x - h x * (deriv ζ x ^ 2 + B ^ 2) + r₀ x * g (r₀ x) = 0 ∧
        2 * deriv h x * deriv ζ x + h x * deriv (deriv ζ) x = 0) := by
  rw [solvesCartesianPolarSystem_iff_on_univ,
    show (fun x y t ↦ A * t + B * y + ζ x) = fun x y t ↦ A * t + (B * y + ζ x) by ext; ring]
  rw [timePeriodic_polarSystemOn_iff (r₀ := fun x _ ↦ r₀ x) (ξ := fun x y ↦ B * y + ζ x)
    (hh_x := fun _ _ _ _ ↦ hh_reg.contDiffAt)
    (hh_y := fun _ _ _ _ ↦ contDiffAt_const)
    (hξ_x := fun _ _ _ _ ↦ contDiffAt_const.add hζ_reg.contDiffAt)
    (hξ_y := fun _ _ _ _ ↦ (contDiffAt_const.mul contDiffAt_id).add contDiffAt_const)]
  have h1 : ∀ x y, pdx (fun x' y' _ ↦ B * y' + ζ x') x y 0 = deriv ζ x := fun _ _ ↦ by
    rw [pdx_apply, deriv_const_add]
  have h2 : ∀ x y, pdy (fun x' y' _ ↦ B * y' + ζ x') x y 0 = B := fun _ y ↦ by
    rw [pdy_apply, deriv_add_const]; exact deriv_mul_const B y
  have hl : ∀ x y, laplacian2D (fun x' y' _ ↦ B * y' + ζ x') x y 0 = deriv (deriv ζ) x :=
    fun x y ↦ by rw [laplacian2D_apply, pdx_apply, pdy_apply]; simp_rw [h1, h2]; simp
  simp_rw [laplacian2D_only_x, pdx_only_x, pdy_only_x_t, h1, h2, hl]
  exact ⟨fun H x ↦ by obtain ⟨a, b⟩ := H x 0 0 (Set.mem_univ _); exact ⟨by linarith, by linarith⟩,
    fun H x _ _ _ ↦ by obtain ⟨a, b⟩ := H x; exact ⟨by linarith, by linarith⟩⟩

/-- Remark 4 (integrating-factor identity): `(h² ζ')' = h (2 h' ζ' + h ζ'')`. -/
theorem remark4_conservation_deriv {h ζ : ℝ → ℝ} {x : ℝ}
    (hh : DifferentiableAt ℝ h x) (hζ : DifferentiableAt ℝ (deriv ζ) x) :
    deriv (fun x' ↦ h x' ^ 2 * deriv ζ x') x =
      h x * (2 * deriv h x * deriv ζ x + h x * deriv (deriv ζ) x) := by
  rw [((hh.hasDerivAt.fun_pow 2).fun_mul hζ.hasDerivAt).deriv]; ring

/-- Complex NLSE `(eq00b)` solution corresponding to Remark 4. -/
theorem remark4_solvesNLSE2D_of_system {f g r₀ ζ : ℝ → ℝ} {A B : ℝ}
    (hr_nonneg : ∀ x, 0 ≤ r₀ x) (hh_smooth : ContDiff ℝ 2 (fun x ↦ r₀ x * f (r₀ x)))
    (hζ_smooth : ContDiff ℝ 2 ζ)
    (hode : ∀ x,
      -r₀ x * A + deriv (deriv (fun x' ↦ r₀ x' * f (r₀ x'))) x -
        (r₀ x * f (r₀ x)) * (deriv ζ x ^ 2 + B ^ 2) + r₀ x * g (r₀ x) = 0 ∧
      2 * deriv (fun x' ↦ r₀ x' * f (r₀ x')) x * deriv ζ x +
        (r₀ x * f (r₀ x)) * deriv (deriv ζ) x = 0) :
    SolvesNLSE2D f g (polarWave (fun x _ _ ↦ r₀ x) (fun x y t ↦ A * t + B * y + ζ x)) :=
  (solvesNLSE2D_iff_on_univ f g _).mpr <|
    polarWave_solvesNLSE2DOn_of_system isOpen_univ (fun x _ _ _ ↦ hr_nonneg x)
      (fun x _ _ _ ↦ differentiableAt_const (r₀ x))
      (fun x y _ _ ↦ ((differentiableAt_id.const_mul A).add_const (B * y)).add_const (ζ x))
      (fun _ _ _ _ ↦ hh_smooth.contDiffOn) (fun _ _ _ _ ↦ contDiffOn_const)
      (fun _ _ _ _ ↦ contDiffOn_const.add hζ_smooth.contDiffOn)
      (fun _ _ _ _ ↦ (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)).add
        contDiffOn_const)
      ((solvesCartesianPolarSystem_iff_on_univ _ _ _ _).mp
        ((remark4_solvesCartesianPolarSystem_iff f g r₀ ζ A B hh_smooth hζ_smooth).mpr hode))

end Section32

end Papers.arxiv_2512_07382
