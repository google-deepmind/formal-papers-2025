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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2512_07382.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Symmetries and Amplitude-Phase Transformation for Two-Dimensional NLSE

Formalization of symmetries, parametric semi-inverse elimination, polar-wave transformation, and
conservation law for two-dimensional nonlinear Schrödinger equations with arbitrary dispersion and
potential functions, using only the standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `solvesNLSE2D_euclidean_iff`, `solvesNLSE2DOn_euclidean_iff`,
  `solvesNLSE2DStandard_euclidean_iff`: Bridge between `laplacian2D` and `Δ`.
- `semiInverse_parametric_linear_ansatz`, `semiInverse_parametric_elim`: Parametric semi-inverse
  potential elimination `(eqxx)` and linear ansatz `h(ξ) = ξ`.
- `solvesNLSE2D_phase_reflect_shift`, `rot2D`, `solvesNLSE2D_rotate`,
  `solvesNLSE2DStandard_galileanBoost`: Phase/reflection/shift, rotation, and boost symmetries.
- `pdt_polarWave`, `pdx_polarWave`, `pdy_polarWave`, `pdx_dispersion_polarWave`,
  `pdy_dispersion_polarWave`, `pdx_pdx_dispersion_polarWave`, `pdy_pdy_dispersion_polarWave`,
  `laplacian2D_polarWave`, `laplacian2D_dispersion_polarWave`, `solvesNLSE2DOn_polarWave_iff`,
  `solvesNLSE2DStandardOn_polarWave_iff`: Polar-wave identities and `f ≡ 1` reduction.
- `conservationAntideriv`, `conservationLaw_identity`: Differential conservation law.
- `solvesCartesianPolarSystemOn_conservationLaw`,
  `nonvacuity_cartesianPolarSystem_conservationLaw`: Conservation law for solutions and witness.

## Source correspondence

- Section 2.1 (`(eq00a)`–`(eq00b)`, `(eqxx)`, `(eq00c)`, `(eq00cc)`, Remark 1) and Section 2.2
  (`(eq02)`–`(eq04)`, Remark 2) of
  `Polyanin_arXiv_2026.03.02v2.tex` (`arXiv:2512.07382v2`).
-/

public section

namespace Papers.arxiv_2512_07382

open scoped InnerProductSpace Laplacian ContDiff

section EuclideanFormulation

variable {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]

private theorem contDiff_lineX (y : ℝ) :
    ContDiff ℝ 2 (fun s : ℝ ↦ (!₂[s, y] : EuclideanSpace ℝ (Fin 2))) := by
  have hfn : (fun s : ℝ ↦ (!₂[s, y] : EuclideanSpace ℝ (Fin 2))) =
      fun s : ℝ ↦ s • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) + !₂[0, y] :=
    funext fun s ↦ by ext i; fin_cases i <;> simp
  rw [hfn]
  exact (contDiff_id.smul contDiff_const).add contDiff_const

private theorem contDiff_lineY (x : ℝ) :
    ContDiff ℝ 2 (fun s : ℝ ↦ (!₂[x, s] : EuclideanSpace ℝ (Fin 2))) := by
  have hfn : (fun s : ℝ ↦ (!₂[x, s] : EuclideanSpace ℝ (Fin 2))) =
      fun s : ℝ ↦ !₂[x, 0] + s • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) :=
    funext fun s ↦ by ext i; fin_cases i <;> simp
  rw [hfn]
  exact contDiff_const.add (contDiff_id.smul contDiff_const)

private theorem hasDerivAt_lineX (x y : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (!₂[s, y] : EuclideanSpace ℝ (Fin 2))) !₂[1, 0] x := by
  simpa [show ∀ s : ℝ, s • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) + !₂[0, y] = !₂[s, y] from
    fun s ↦ by ext i; fin_cases i <;> simp] using
    ((hasDerivAt_id x).smul_const (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))).add_const !₂[0, y]

private theorem hasDerivAt_lineY (x y : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (!₂[x, s] : EuclideanSpace ℝ (Fin 2))) !₂[0, 1] y := by
  simpa [show ∀ s : ℝ, !₂[x, 0] + s • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) = !₂[x, s] from
    fun s ↦ by ext i; fin_cases i <;> simp] using
    (((hasDerivAt_id y).smul_const (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))).const_add !₂[x, 0])

/-- Local bridge between `laplacian2D` and `Δ` on `EuclideanSpace ℝ (Fin 2)` at `!₂[x, y]`. -/
theorem laplacian2D_eq_laplacian_of_contDiffAt {U : EuclideanSpace ℝ (Fin 2) → α} {x y : ℝ}
    (hU : ContDiffAt ℝ 2 U !₂[x, y]) :
    laplacian2D (fun x' y' _ ↦ U !₂[x', y']) x y 0 = Δ U !₂[x, y] := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hdiff : DifferentiableAt ℝ (fderiv ℝ U) !₂[x, y] :=
    (hU.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdiff, Fin.sum_univ_two]
  have hb0 : b 0 = !₂[1, 0] := by ext i; fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply]
  have hb1 : b 1 = !₂[0, 1] := by ext i; fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply]
  have hU_ev : ∀ᶠ p in nhds !₂[x, y], ContDiffAt ℝ 2 U p := hU.eventually (by simp)
  have hline0_ev : (fun s : ℝ ↦ deriv (fun s' ↦ U !₂[s', y]) s) =ᶠ[nhds x]
      (fun s : ℝ ↦ fderiv ℝ U !₂[s, y] !₂[1, 0]) := by
    filter_upwards [(by fun_prop : ContinuousAt (fun s : ℝ ↦
      (!₂[s, y] : EuclideanSpace ℝ (Fin 2))) x).preimage_mem_nhds hU_ev] with
      s (hs : ContDiffAt ℝ 2 U !₂[s, y])
    exact ((hs.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_lineX s y)).deriv
  have hline1_ev : (fun s : ℝ ↦ deriv (fun s' ↦ U !₂[x, s']) s) =ᶠ[nhds y]
      (fun s : ℝ ↦ fderiv ℝ U !₂[x, s] !₂[0, 1]) := by
    filter_upwards [(by fun_prop : ContinuousAt (fun s : ℝ ↦
      (!₂[x, s] : EuclideanSpace ℝ (Fin 2))) y).preimage_mem_nhds hU_ev] with
      s (hs : ContDiffAt ℝ 2 U !₂[x, s])
    exact ((hs.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_lineY x s)).deriv
  simp only [laplacian2D_apply, pdx_apply, pdy_apply, hb0, hb1]
  rw [hline0_ev.deriv_eq, hline1_ev.deriv_eq,
    show deriv (fun s ↦ fderiv ℝ U !₂[s, y] !₂[1, 0]) x =
        fderiv ℝ (fun p ↦ fderiv ℝ U p !₂[1, 0]) !₂[x, y] !₂[1, 0] from by
      exact ((hdiff.clm_apply (differentiableAt_const (!₂[1, 0] :
        EuclideanSpace ℝ (Fin 2)))).hasFDerivAt.comp_hasDerivAt x (hasDerivAt_lineX x y)).deriv,
    show deriv (fun s ↦ fderiv ℝ U !₂[x, s] !₂[0, 1]) y =
        fderiv ℝ (fun p ↦ fderiv ℝ U p !₂[0, 1]) !₂[x, y] !₂[0, 1] from by
      exact ((hdiff.clm_apply (differentiableAt_const (!₂[0, 1] :
        EuclideanSpace ℝ (Fin 2)))).hasFDerivAt.comp_hasDerivAt y (hasDerivAt_lineY x y)).deriv]

/-- Local time-slice bridge between `laplacian2D` and `Δ` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem laplacian2D_eq_laplacian_at_time_of_contDiffAt {U : EuclideanSpace ℝ (Fin 2) → ℝ → α}
    {x y t : ℝ} (hU : ContDiffAt ℝ 2 (fun p ↦ U p t) !₂[x, y]) :
    laplacian2D (fun x' y' t' ↦ U !₂[x', y'] t') x y t = Δ (fun p ↦ U p t) !₂[x, y] := by
  simpa [laplacian2D_apply, pdx_apply, pdy_apply] using laplacian2D_eq_laplacian_of_contDiffAt hU

/-- Equivalence between `SolvesNLSE2D` and the Euclidean `Δ` formulation of the general NLSE. -/
theorem solvesNLSE2D_euclidean_iff (f g : ℝ → ℝ) (W : EuclideanSpace ℝ (Fin 2) → ℝ → ℂ)
    (hW : ∀ t : ℝ, ContDiff ℝ 2 (fun p ↦ (f ‖W p t‖ : ℂ) * W p t))
    (hWt : ∀ p : EuclideanSpace ℝ (Fin 2), Differentiable ℝ (W p)) :
    SolvesNLSE2D f g (fun x y t ↦ W !₂[x, y] t) ↔
      ∀ x y t : ℝ,
        Complex.I * pdt (fun x' y' t' ↦ W !₂[x', y'] t') x y t +
          Δ (fun p ↦ (f ‖W p t‖ : ℂ) * W p t) !₂[x, y] +
          (g ‖W !₂[x, y] t‖ : ℂ) * W !₂[x, y] t = 0 := by
  rw [solvesNLSE2D_iff]; exact forall₃_congr fun x y t ↦ by
    have ht : DifferentiableAt ℝ (fun t' ↦ W !₂[x, y] t') t := hWt !₂[x, y] t
    have hx : ContDiffAt ℝ 2 (fun x' ↦ (f ‖W !₂[x', y] t‖ : ℂ) * W !₂[x', y] t) x :=
      (hW t).contDiffAt.comp x (contDiff_lineX y).contDiffAt
    have hy : ContDiffAt ℝ 2 (fun y' ↦ (f ‖W !₂[x, y'] t‖ : ℂ) * W !₂[x, y'] t) y :=
      (hW t).contDiffAt.comp y (contDiff_lineY x).contDiffAt
    rw [laplacian2D_eq_laplacian_at_time (U := fun p t' ↦ (f ‖W p t'‖ : ℂ) * W p t') (hW t) x y]
    exact ⟨fun h ↦ h.2.2.2, fun h ↦ ⟨ht, hx, hy, h⟩⟩

/-- Domain-restricted equivalence between `SolvesNLSE2DOn` and the Euclidean `Δ` formulation. -/
theorem solvesNLSE2DOn_euclidean_iff (f g : ℝ → ℝ) (Ω : Set (ℝ × ℝ × ℝ))
    (W : EuclideanSpace ℝ (Fin 2) → ℝ → ℂ)
    (hW : ∀ x y t : ℝ, (x, y, t) ∈ Ω →
      ContDiffAt ℝ 2 (fun p ↦ (f ‖W p t‖ : ℂ) * W p t) !₂[x, y])
    (hWt : ∀ x y t : ℝ, (x, y, t) ∈ Ω → DifferentiableAt ℝ (fun t' ↦ W !₂[x, y] t') t) :
    SolvesNLSE2DOn f g Ω (fun x y t ↦ W !₂[x, y] t) ↔
      ∀ x y t : ℝ, (x, y, t) ∈ Ω →
        Complex.I * pdt (fun x' y' t' ↦ W !₂[x', y'] t') x y t +
          Δ (fun p ↦ (f ‖W p t‖ : ℂ) * W p t) !₂[x, y] +
          (g ‖W !₂[x, y] t‖ : ℂ) * W !₂[x, y] t = 0 := by
  rw [solvesNLSE2DOn_iff]; exact forall₄_congr fun x y t hm ↦ by
    have ht : DifferentiableAt ℝ (fun t' ↦ W !₂[x, y] t') t := hWt x y t hm
    have hx : ContDiffAt ℝ 2 (fun x' ↦ (f ‖W !₂[x', y] t‖ : ℂ) * W !₂[x', y] t) x := by
      simpa [Function.comp_def] using (hW x y t hm).comp x (contDiff_lineX y).contDiffAt
    have hy : ContDiffAt ℝ 2 (fun y' ↦ (f ‖W !₂[x, y'] t‖ : ℂ) * W !₂[x, y'] t) y := by
      simpa [Function.comp_def] using (hW x y t hm).comp y (contDiff_lineY x).contDiffAt
    rw [laplacian2D_eq_laplacian_at_time_of_contDiffAt
      (U := fun p t' ↦ (f ‖W p t'‖ : ℂ) * W p t') (hW x y t hm)]
    exact ⟨fun h ↦ h.2.2.2, fun h ↦ ⟨ht, hx, hy, h⟩⟩

/-- Equivalence between `SolvesNLSE2DStandard` and the Euclidean `Δ` formulation. -/
theorem solvesNLSE2DStandard_euclidean_iff (g : ℝ → ℝ) (W : EuclideanSpace ℝ (Fin 2) → ℝ → ℂ)
    (hW : ∀ t : ℝ, ContDiff ℝ 2 (fun p ↦ W p t))
    (hWt : ∀ p : EuclideanSpace ℝ (Fin 2), Differentiable ℝ (W p)) :
    SolvesNLSE2DStandard g (fun x y t ↦ W !₂[x, y] t) ↔
      ∀ x y t : ℝ,
        Complex.I * pdt (fun x' y' t' ↦ W !₂[x', y'] t') x y t +
          Δ (fun p ↦ W p t) !₂[x, y] + (g ‖W !₂[x, y] t‖ : ℂ) * W !₂[x, y] t = 0 := by
  simpa [← solvesNLSE2D_one_iff] using
    solvesNLSE2D_euclidean_iff (fun _ ↦ 1) g W (fun t ↦ by simpa using hW t) hWt

/-- Domain-restricted equivalence between `SolvesNLSE2DStandardOn` and the Euclidean `Δ` form. -/
theorem solvesNLSE2DStandardOn_euclidean_iff (g : ℝ → ℝ) (Ω : Set (ℝ × ℝ × ℝ))
    (W : EuclideanSpace ℝ (Fin 2) → ℝ → ℂ)
    (hW : ∀ x y t : ℝ, (x, y, t) ∈ Ω → ContDiffAt ℝ 2 (fun p ↦ W p t) !₂[x, y])
    (hWt : ∀ x y t : ℝ, (x, y, t) ∈ Ω → DifferentiableAt ℝ (fun t' ↦ W !₂[x, y] t') t) :
    SolvesNLSE2DStandardOn g Ω (fun x y t ↦ W !₂[x, y] t) ↔
      ∀ x y t : ℝ, (x, y, t) ∈ Ω →
        Complex.I * pdt (fun x' y' t' ↦ W !₂[x', y'] t') x y t +
          Δ (fun p ↦ W p t) !₂[x, y] + (g ‖W !₂[x, y] t‖ : ℂ) * W !₂[x, y] t = 0 := by
  simpa [← solvesNLSE2DOn_one_iff] using
    solvesNLSE2DOn_euclidean_iff (fun _ ↦ 1) g Ω W (fun x y t hm ↦ by simpa using hW x y t hm) hWt

end EuclideanFormulation

section SemiInverseParametric

/-- Parametric semi-inverse ansatz `(eqxx)` with `h(ξ) = ξ`, yielding
`g(r) = M(r f(r), r, r f(r), 1, 0)`. -/
theorem semiInverse_parametric_linear_ansatz
    {M : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {f g : ℝ → ℝ} {r ξ : ℝ} :
    let h : ℝ → ℝ := fun u ↦ u
    r * f r = h ξ →
    g r = M ξ r (h ξ) (deriv h ξ) (deriv (deriv h) ξ) →
    g r = M (r * f r) r (r * f r) 1 0 := by
  intro h hrf hg
  have h1 : deriv h ξ = 1 := by simp [h]
  have h2 : deriv (deriv h) ξ = 0 := by
    rw [show deriv h = fun _ ↦ (1 : ℝ) from funext fun u ↦ by simp [h]]
    simp
  have hξ : ξ = r * f r := by simpa [h] using hrf.symm
  rw [hg, h1, h2, ← hrf, hξ]

/-- Parametric semi-inverse elimination `(eqxx)`: if `h_inv` is a left inverse of `h` on `I`,
`ξ ∈ I`, `r f(r) = h(ξ)`, and `g(r) = M(ξ, r, h(ξ), h'(ξ), h''(ξ))`, then eliminating `ξ` via
`ξ = h_inv(r f(r))` expresses `g(r)` purely in terms of `r` and `f(r)`. -/
theorem semiInverse_parametric_elim
    {M : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {f g h h_inv : ℝ → ℝ} {I : Set ℝ} {r ξ : ℝ}
    (hinv : ∀ ξ' ∈ I, h_inv (h ξ') = ξ') (hξ : ξ ∈ I)
    (hrf : r * f r = h ξ)
    (hg : g r = M ξ r (h ξ) (deriv h ξ) (deriv (deriv h) ξ)) :
    g r = M (h_inv (r * f r)) r (r * f r) (deriv h (h_inv (r * f r)))
      (deriv (deriv h) (h_inv (r * f r))) := by
  have hback : h_inv (r * f r) = ξ := by rw [hrf, hinv ξ hξ]
  rw [hg, hback, hrf]

end SemiInverseParametric

section Symmetries

private theorem deriv_double_phase_reflect_shift (c : ℂ) (σ C x : ℝ) (hσ : σ ^ 2 = 1)
    (g : ℝ → ℂ) :
    deriv (fun z ↦ deriv (fun s ↦ c * g (σ * s + C)) z) x = c * deriv (deriv g) (σ * x + C) := by
  have h1 : deriv (fun s ↦ c * g (σ * s + C)) =
      fun z ↦ (c * (σ : ℂ)) * deriv g (σ * z + C) := funext fun z ↦ by
    rw [deriv_const_mul_field, deriv_comp_mul_left σ (fun u ↦ g (u + C)) z,
      deriv_comp_add_const g C (σ * z), Complex.real_smul]; ring
  rw [h1, deriv_const_mul_field, deriv_comp_mul_left σ (fun u ↦ deriv g (u + C)) x,
    deriv_comp_add_const (deriv g) C (σ * x), Complex.real_smul]
  linear_combination (c * deriv (deriv g) (σ * x + C)) * (by exact_mod_cast hσ : (σ : ℂ) ^ 2 = 1)

/-- Domain-restricted phase-shift, reflection, and translation invariance of the general NLSE. -/
theorem solvesNLSE2DOn_phase_reflect_shift {f g : ℝ → ℝ} {Ω₁ Ω : Set (ℝ × ℝ × ℝ)}
    {w : ℝ → ℝ → ℝ → ℂ} (A sx sy C₁ C₂ C₃ : ℝ) (hsx : sx ^ 2 = 1) (hsy : sy ^ 2 = 1)
    (hmap : ∀ x y t : ℝ, (x, y, t) ∈ Ω₁ → (sx * x + C₁, sy * y + C₂, t + C₃) ∈ Ω)
    (hw : SolvesNLSE2DOn f g Ω w) :
    SolvesNLSE2DOn f g Ω₁
      (fun x y t ↦
        Complex.exp (-(A : ℂ) * Complex.I) * w (sx * x + C₁) (sy * y + C₂) (t + C₃)) := by
  rw [solvesNLSE2DOn_iff] at hw ⊢
  dsimp only at hw ⊢
  intro x y t hmem
  let c : ℂ := Complex.exp (-(A : ℂ) * Complex.I)
  have hc_norm : ‖c‖ = 1 := by
    simpa [c, Complex.ofReal_neg] using Complex.norm_exp_ofReal_mul_I (-A)
  let F : ℝ → ℝ → ℝ → ℂ := fun x' y' t' ↦ (f ‖w x' y' t'‖ : ℂ) * w x' y' t'
  let w₁ : ℝ → ℝ → ℝ → ℂ := fun x' y' t' ↦ c * w (sx * x' + C₁) (sy * y' + C₂) (t' + C₃)
  have hw' := hw (sx * x + C₁) (sy * y + C₂) (t + C₃) (hmap x y t hmem)
  have hnorm : ∀ x' y' t' : ℝ, ‖w₁ x' y' t'‖ = ‖w (sx * x' + C₁) (sy * y' + C₂) (t' + C₃)‖ :=
    fun x' y' t' ↦ by simp [w₁, hc_norm]
  have hF₁ : (fun x' y' t' ↦ (f ‖w₁ x' y' t'‖ : ℂ) * w₁ x' y' t') =
      fun x' y' t' ↦ c * F (sx * x' + C₁) (sy * y' + C₂) (t' + C₃) := by
    ext x' y' t'; simp only [F, w₁, hnorm x' y' t']; ring
  have ht_reg : DifferentiableAt ℝ (fun t' ↦ w₁ x y t') t :=
    (hw'.1.comp t (differentiableAt_id.add (differentiableAt_const C₃))).const_mul c
  have hx_reg : ContDiffAt ℝ 2 (fun x' ↦ (f ‖w₁ x' y t‖ : ℂ) * w₁ x' y t) x := by
    have hfn : (fun x' ↦ (f ‖w₁ x' y t‖ : ℂ) * w₁ x' y t) =
        fun x' ↦ c * F (sx * x' + C₁) (sy * y + C₂) (t + C₃) :=
      funext fun x' ↦ congrFun (congrFun (congrFun hF₁ x') y) t
    rw [hfn]
    exact contDiffAt_const.mul
      (hw'.2.1.comp x ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const))
  have hy_reg : ContDiffAt ℝ 2 (fun y' ↦ (f ‖w₁ x y' t‖ : ℂ) * w₁ x y' t) y := by
    have hfn : (fun y' ↦ (f ‖w₁ x y' t‖ : ℂ) * w₁ x y' t) =
        fun y' ↦ c * F (sx * x + C₁) (sy * y' + C₂) (t + C₃) :=
      funext fun y' ↦ congrFun (congrFun (congrFun hF₁ x) y') t
    rw [hfn]
    exact contDiffAt_const.mul
      (hw'.2.2.1.comp y ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const))
  have hpdt : pdt w₁ x y t = c * pdt w (sx * x + C₁) (sy * y + C₂) (t + C₃) := by
    rw [pdt_apply]; simp only [w₁]; rw [deriv_const_mul_field, deriv_comp_add_const, pdt_apply]
  have hlap : laplacian2D (fun x' y' t' ↦ (f ‖w₁ x' y' t'‖ : ℂ) * w₁ x' y' t') x y t =
      c * laplacian2D F (sx * x + C₁) (sy * y + C₂) (t + C₃) := by
    rw [hF₁, laplacian2D_apply, laplacian2D_apply,
      show pdx (pdx (fun x' y' t' ↦ c * F (sx * x' + C₁) (sy * y' + C₂) (t' + C₃))) x y t =
          c * pdx (pdx F) (sx * x + C₁) (sy * y + C₂) (t + C₃) from by
        simpa [pdx_apply] using deriv_double_phase_reflect_shift c sx C₁ x hsx
          (fun z ↦ F z (sy * y + C₂) (t + C₃)),
      show pdy (pdy (fun x' y' t' ↦ c * F (sx * x' + C₁) (sy * y' + C₂) (t' + C₃))) x y t =
          c * pdy (pdy F) (sx * x + C₁) (sy * y + C₂) (t + C₃) from by
        simpa [pdy_apply] using deriv_double_phase_reflect_shift c sy C₂ y hsy
          (fun z ↦ F (sx * x + C₁) z (t + C₃))]; ring
  refine ⟨ht_reg, hx_reg, hy_reg, ?_⟩
  change Complex.I * pdt w₁ x y t + laplacian2D (fun x' y' t' ↦
      (f ‖w₁ x' y' t'‖ : ℂ) * w₁ x' y' t') x y t + (g ‖w₁ x y t‖ : ℂ) * w₁ x y t = 0
  rw [hpdt, hlap, hnorm x y t]; dsimp only [w₁]
  linear_combination c * hw'.2.2.2

/-- Global phase-shift, reflection, and translation invariance of the general NLSE. -/
theorem solvesNLSE2D_phase_reflect_shift {f g : ℝ → ℝ} {w : ℝ → ℝ → ℝ → ℂ}
    (A sx sy C₁ C₂ C₃ : ℝ) (hsx : sx ^ 2 = 1) (hsy : sy ^ 2 = 1) (hw : SolvesNLSE2D f g w) :
    SolvesNLSE2D f g
      (fun x y t ↦
        Complex.exp (-(A : ℂ) * Complex.I) * w (sx * x + C₁) (sy * y + C₂) (t + C₃)) :=
  (solvesNLSE2D_iff_on_univ _ _ _).mpr <| solvesNLSE2DOn_phase_reflect_shift A sx sy C₁ C₂ C₃ hsx
    hsy (fun _ _ _ _ ↦ Set.mem_univ _) ((solvesNLSE2D_iff_on_univ _ _ _).mp hw)

/-- Domain-restricted phase, reflection, and translation invariance of the standard NLSE. -/
theorem solvesNLSE2DStandardOn_phase_reflect_shift {g : ℝ → ℝ} {Ω₁ Ω : Set (ℝ × ℝ × ℝ)}
    {w : ℝ → ℝ → ℝ → ℂ} (A sx sy C₁ C₂ C₃ : ℝ) (hsx : sx ^ 2 = 1) (hsy : sy ^ 2 = 1)
    (hmap : ∀ x y t : ℝ, (x, y, t) ∈ Ω₁ → (sx * x + C₁, sy * y + C₂, t + C₃) ∈ Ω)
    (hw : SolvesNLSE2DStandardOn g Ω w) :
    SolvesNLSE2DStandardOn g Ω₁
      (fun x y t ↦
        Complex.exp (-(A : ℂ) * Complex.I) * w (sx * x + C₁) (sy * y + C₂) (t + C₃)) :=
  (solvesNLSE2DOn_one_iff _ _ _).mp <| solvesNLSE2DOn_phase_reflect_shift A sx sy C₁ C₂ C₃ hsx
    hsy hmap ((solvesNLSE2DOn_one_iff _ _ _).mpr hw)

/-- Global phase, reflection, and spacetime translation invariance of the standard NLSE. -/
theorem solvesNLSE2DStandard_phase_reflect_shift {g : ℝ → ℝ} {w : ℝ → ℝ → ℝ → ℂ}
    (A sx sy C₁ C₂ C₃ : ℝ) (hsx : sx ^ 2 = 1) (hsy : sy ^ 2 = 1)
    (hw : SolvesNLSE2DStandard g w) :
    SolvesNLSE2DStandard g
      (fun x y t ↦
        Complex.exp (-(A : ℂ) * Complex.I) * w (sx * x + C₁) (sy * y + C₂) (t + C₃)) :=
  (solvesNLSE2D_one_iff _ _).mp <| solvesNLSE2D_phase_reflect_shift A sx sy C₁ C₂ C₃ hsx hsy
    ((solvesNLSE2D_one_iff _ _).mpr hw)

/-- Planar rotation by angle `β` as a linear isometry on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def rot2D (β : ℝ) : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := !₂[p 0 * Real.cos β - p 1 * Real.sin β, p 0 * Real.sin β + p 1 * Real.cos β]
  invFun p := !₂[p 0 * Real.cos (-β) - p 1 * Real.sin (-β),
    p 0 * Real.sin (-β) + p 1 * Real.cos (-β)]
  map_add' p q := by ext i; fin_cases i <;> simp [PiLp.add_apply] <;> ring
  map_smul' c p := by ext i; fin_cases i <;> simp [PiLp.smul_apply] <;> ring
  left_inv p := by
    ext i; fin_cases i <;> simp [Real.cos_neg, Real.sin_neg]
    · linear_combination (p 0) * Real.sin_sq_add_cos_sq β
    · linear_combination (p 1) * Real.sin_sq_add_cos_sq β
  right_inv p := by
    ext i; fin_cases i <;> simp [Real.cos_neg, Real.sin_neg]
    · linear_combination (p 0) * Real.sin_sq_add_cos_sq β
    · linear_combination (p 1) * Real.sin_sq_add_cos_sq β
  norm_map' p := by
    change ‖(!₂[p 0 * Real.cos β - p 1 * Real.sin β,
      p 0 * Real.sin β + p 1 * Real.cos β] : EuclideanSpace ℝ (Fin 2))‖ = ‖p‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination (p 0 ^ 2 + p 1 ^ 2) * Real.sin_sq_add_cos_sq β

theorem rot2D_def (β : ℝ) :
    ⇑(rot2D β) = fun p : EuclideanSpace ℝ (Fin 2) ↦
      !₂[p 0 * Real.cos β - p 1 * Real.sin β, p 0 * Real.sin β + p 1 * Real.cos β] := by
  unfold rot2D; rfl

@[simp]
theorem rot2D_apply (β : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    rot2D β p =
      !₂[p 0 * Real.cos β - p 1 * Real.sin β, p 0 * Real.sin β + p 1 * Real.cos β] := by
  unfold rot2D; rfl

theorem rot2D_vec (β x y : ℝ) :
    rot2D β !₂[x, y] =
      !₂[x * Real.cos β - y * Real.sin β, x * Real.sin β + y * Real.cos β] := by simp

theorem norm_rot2D (β : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ‖rot2D β p‖ = ‖p‖ :=
  (rot2D β).norm_map p

theorem rot2D_symm (β : ℝ) : (rot2D β).symm = rot2D (-β) := by
  refine LinearIsometryEquiv.ext fun p ↦ ?_
  rw [(rot2D β).symm_apply_eq]; ext i; fin_cases i <;> simp [rot2D_apply]
  · linear_combination -(p 0) * Real.sin_sq_add_cos_sq β
  · linear_combination -(p 1) * Real.sin_sq_add_cos_sq β

/-- Domain-restricted rotational invariance of the general NLSE. -/
theorem solvesNLSE2DOn_rotate {f g : ℝ → ℝ} {Ω₁ Ω : Set (ℝ × ℝ × ℝ)} {w : ℝ → ℝ → ℝ → ℂ}
    (β : ℝ)
    (hmap : ∀ x y t : ℝ, (x, y, t) ∈ Ω₁ →
      (x * Real.cos β - y * Real.sin β, x * Real.sin β + y * Real.cos β, t) ∈ Ω)
    (hw : SolvesNLSE2DOn f g Ω w)
    (hreg : ∀ x y t : ℝ, (x, y, t) ∈ Ω₁ →
      ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) ↦
        (f ‖w (p 0) (p 1) t‖ : ℂ) * w (p 0) (p 1) t)
        !₂[x * Real.cos β - y * Real.sin β, x * Real.sin β + y * Real.cos β]) :
    SolvesNLSE2DOn f g Ω₁
      (fun x y t ↦ w (x * Real.cos β - y * Real.sin β) (x * Real.sin β + y * Real.cos β) t) := by
  rw [solvesNLSE2DOn_iff] at hw ⊢
  dsimp only at hw ⊢
  intro x y t hmem
  let x' := x * Real.cos β - y * Real.sin β; let y' := x * Real.sin β + y * Real.cos β
  let F : EuclideanSpace ℝ (Fin 2) → ℝ → ℂ :=
    fun p τ ↦ (f ‖w (p 0) (p 1) τ‖ : ℂ) * w (p 0) (p 1) τ
  let w₂ : ℝ → ℝ → ℝ → ℂ :=
    fun a b τ ↦ w (a * Real.cos β - b * Real.sin β) (a * Real.sin β + b * Real.cos β) τ
  have hw' := hw x' y' t (hmap x y t hmem)
  have hrot_cd : ContDiffAt ℝ 2 ((fun p ↦ F p t) ∘ rot2D β) !₂[x, y] :=
    (hreg x y t hmem).comp !₂[x, y] (ContinuousLinearMap.contDiff
      (rot2D β).toContinuousLinearEquiv.toContinuousLinearMap).contDiffAt
  have hF₂ : (fun a b τ ↦ (f ‖w₂ a b τ‖ : ℂ) * w₂ a b τ) =
      fun a b τ ↦ ((fun p ↦ F p τ) ∘ rot2D β) !₂[a, b] := by
    ext a b τ; simp [F, w₂]
  have ht_reg : DifferentiableAt ℝ (fun t' ↦ w₂ x y t') t := hw'.1
  have hx_reg : ContDiffAt ℝ 2 (fun a ↦ (f ‖w₂ a y t‖ : ℂ) * w₂ a y t) x := by
    have hfn : (fun a ↦ (f ‖w₂ a y t‖ : ℂ) * w₂ a y t) =
        fun a ↦ ((fun p ↦ F p t) ∘ rot2D β) !₂[a, y] :=
      funext fun a ↦ congrFun (congrFun (congrFun hF₂ a) y) t
    rw [hfn]
    exact hrot_cd.comp x (contDiff_lineX y).contDiffAt
  have hy_reg : ContDiffAt ℝ 2 (fun b ↦ (f ‖w₂ x b t‖ : ℂ) * w₂ x b t) y := by
    have hfn : (fun b ↦ (f ‖w₂ x b t‖ : ℂ) * w₂ x b t) =
        fun b ↦ ((fun p ↦ F p t) ∘ rot2D β) !₂[x, b] :=
      funext fun b ↦ congrFun (congrFun (congrFun hF₂ x) b) t
    rw [hfn]
    exact hrot_cd.comp y (contDiff_lineY x).contDiffAt
  have hlap1 : laplacian2D (fun a b τ ↦ (f ‖w₂ a b τ‖ : ℂ) * w₂ a b τ) x y t =
      Δ ((fun p ↦ F p t) ∘ rot2D β) !₂[x, y] := by
    rw [hF₂]
    exact laplacian2D_eq_laplacian_at_time_of_contDiffAt
      (U := fun p τ ↦ ((fun q ↦ F q τ) ∘ rot2D β) p) hrot_cd
  have hlap2 : Δ ((fun p ↦ F p t) ∘ rot2D β) !₂[x, y] =
      laplacian2D (fun a b τ ↦ (f ‖w a b τ‖ : ℂ) * w a b τ) x' y' t := by
    rw [TauCeti.laplacian_comp_linearIsometryEquiv_right (rot2D β) (fun p ↦ F p t)]
    simp only [Function.comp_apply, rot2D_vec]
    rw [← laplacian2D_eq_laplacian_at_time_of_contDiffAt (U := F) (hreg x y t hmem),
      show (fun a b τ ↦ F !₂[a, b] τ) = fun a b τ ↦ (f ‖w a b τ‖ : ℂ) * w a b τ from by
        ext a b τ; simp [F]]
  refine ⟨ht_reg, hx_reg, hy_reg, ?_⟩
  change Complex.I * pdt w₂ x y t + laplacian2D (fun a b τ ↦
      (f ‖w₂ a b τ‖ : ℂ) * w₂ a b τ) x y t + (g ‖w₂ x y t‖ : ℂ) * w₂ x y t = 0
  rw [hlap1, hlap2, show pdt w₂ x y t = pdt w x' y' t from by simp [pdt_apply, w₂, x', y']]
  exact hw'.2.2.2

/-- Global rotational invariance of the general NLSE. -/
theorem solvesNLSE2D_rotate {f g : ℝ → ℝ} {w : ℝ → ℝ → ℝ → ℂ} (β : ℝ)
    (hw : SolvesNLSE2D f g w)
    (hreg : ∀ t : ℝ, ContDiff ℝ 2
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ (f ‖w (p 0) (p 1) t‖ : ℂ) * w (p 0) (p 1) t)) :
    SolvesNLSE2D f g
      (fun x y t ↦ w (x * Real.cos β - y * Real.sin β) (x * Real.sin β + y * Real.cos β) t) :=
  (solvesNLSE2D_iff_on_univ _ _ _).mpr <| solvesNLSE2DOn_rotate β (fun _ _ _ _ ↦ Set.mem_univ _)
    ((solvesNLSE2D_iff_on_univ _ _ _).mp hw) (fun _ _ t _ ↦ (hreg t).contDiffAt)

/-- Domain-restricted rotational invariance of the standard NLSE. -/
theorem solvesNLSE2DStandardOn_rotate {g : ℝ → ℝ} {Ω₁ Ω : Set (ℝ × ℝ × ℝ)}
    {w : ℝ → ℝ → ℝ → ℂ} (β : ℝ)
    (hmap : ∀ x y t : ℝ, (x, y, t) ∈ Ω₁ →
      (x * Real.cos β - y * Real.sin β, x * Real.sin β + y * Real.cos β, t) ∈ Ω)
    (hw : SolvesNLSE2DStandardOn g Ω w)
    (hreg : ∀ x y t : ℝ, (x, y, t) ∈ Ω₁ →
      ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) ↦ w (p 0) (p 1) t)
        !₂[x * Real.cos β - y * Real.sin β, x * Real.sin β + y * Real.cos β]) :
    SolvesNLSE2DStandardOn g Ω₁
      (fun x y t ↦ w (x * Real.cos β - y * Real.sin β) (x * Real.sin β + y * Real.cos β) t) :=
  (solvesNLSE2DOn_one_iff _ _ _).mp <| solvesNLSE2DOn_rotate β hmap
    ((solvesNLSE2DOn_one_iff _ _ _).mpr hw) (fun x y t hm ↦ by simpa using hreg x y t hm)

/-- Global rotational invariance of the standard NLSE. -/
theorem solvesNLSE2DStandard_rotate {g : ℝ → ℝ} {w : ℝ → ℝ → ℝ → ℂ} (β : ℝ)
    (hw : SolvesNLSE2DStandard g w)
    (hreg : ∀ t : ℝ, ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) ↦ w (p 0) (p 1) t)) :
    SolvesNLSE2DStandard g
      (fun x y t ↦ w (x * Real.cos β - y * Real.sin β) (x * Real.sin β + y * Real.cos β) t) :=
  (solvesNLSE2D_one_iff _ _).mp <| solvesNLSE2D_rotate β
    ((solvesNLSE2D_one_iff _ _).mpr hw) (fun t ↦ by simpa using hreg t)

private theorem deriv_double_exp_mul {w : ℝ → ℂ} {lam x₀ : ℝ}
    (hw : ContDiffAt ℝ 2 w x₀) (c : ℂ) :
    deriv (fun x' : ℝ ↦ deriv (fun s : ℝ ↦
        Complex.exp (-((lam : ℂ) * (s : ℂ) + c) * Complex.I) * w s) x') x₀ =
      Complex.exp (-((lam : ℂ) * (x₀ : ℂ) + c) * Complex.I) *
        (-((lam : ℂ) ^ 2) * w x₀ - 2 * Complex.I * (lam : ℂ) * deriv w x₀ +
          deriv (deriv w) x₀) := by
  have he : ∀ s : ℝ, HasDerivAt
      (fun r : ℝ ↦ Complex.exp (-((lam : ℂ) * (r : ℂ) + c) * Complex.I))
      (Complex.exp (-((lam : ℂ) * (s : ℂ) + c) * Complex.I) * (-(lam : ℂ) * Complex.I)) s :=
    fun s ↦ by simpa using
      ((((hasDerivAt_id s).ofReal_comp.const_mul (lam : ℂ)).add_const c).neg.mul_const
        Complex.I).cexp
  have h1_ev : (fun s : ℝ ↦ deriv (fun r : ℝ ↦
        Complex.exp (-((lam : ℂ) * (r : ℂ) + c) * Complex.I) * w r) s) =ᶠ[nhds x₀]
      (fun s : ℝ ↦ Complex.exp (-((lam : ℂ) * (s : ℂ) + c) * Complex.I) *
        (-(lam : ℂ) * Complex.I * w s + deriv w s)) := by
    filter_upwards [hw.eventually (by simp)] with s hs
    rw [((he s).fun_mul (hs.differentiableAt (by norm_num)).hasDerivAt).deriv]; ring
  rw [h1_ev.deriv_eq, ((he x₀).fun_mul (((hw.differentiableAt (by norm_num)).hasDerivAt.const_mul
    (-(lam : ℂ) * Complex.I)).fun_add ((hw.derivWithin (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasDerivAt)).deriv]
  linear_combination (Complex.exp (-((lam : ℂ) * (x₀ : ℂ) + c) * Complex.I) *
    (lam : ℂ) ^ 2 * w x₀) * Complex.I_mul_I

private theorem deriv_double_exp_shift {w : ℝ → ℂ} {lam shift x₀ : ℝ}
    (hw : ContDiffAt ℝ 2 w (x₀ + shift)) (c : ℂ) :
    deriv (fun x' : ℝ ↦ deriv (fun s : ℝ ↦
        Complex.exp (-((lam : ℂ) * (s : ℂ) + c) * Complex.I) * w (s + shift)) x') x₀ =
      Complex.exp (-((lam : ℂ) * (x₀ : ℂ) + c) * Complex.I) *
        (-((lam : ℂ) ^ 2) * w (x₀ + shift) -
          2 * Complex.I * (lam : ℂ) * deriv w (x₀ + shift) +
          deriv (deriv w) (x₀ + shift)) := by
  have h := deriv_double_exp_mul (w := fun s ↦ w (s + shift)) (lam := lam)
    (hw.comp x₀ (contDiffAt_id.add contDiffAt_const)) c
  rwa [deriv_comp_add_const w shift x₀, show deriv (deriv (fun s ↦ w (s + shift))) x₀ =
    deriv (deriv w) (x₀ + shift) from by
      rw [show deriv (fun s ↦ w (s + shift)) = fun s ↦ deriv w (s + shift) from
        funext fun s ↦ deriv_comp_add_const w shift s, deriv_comp_add_const]] at h

/-- Domain-restricted Galilean boost symmetry for the standard NLSE. -/
theorem solvesNLSE2DStandardOn_galileanBoost {g : ℝ → ℝ} {Ω₁ Ω : Set (ℝ × ℝ × ℝ)}
    {w : ℝ → ℝ → ℝ → ℂ} (lam₁ lam₂ : ℝ)
    (hmap : ∀ x y t : ℝ, (x, y, t) ∈ Ω₁ → (x + 2 * lam₁ * t, y + 2 * lam₂ * t, t) ∈ Ω)
    (hw : SolvesNLSE2DStandardOn g Ω w)
    (hdiff : ∀ x y t : ℝ, (x, y, t) ∈ Ω →
      DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ ↦ w p.1 p.2.1 p.2.2) (x, y, t))
    (hx : ∀ x y t : ℝ, (x, y, t) ∈ Ω → ContDiffAt ℝ 2 (fun x' ↦ w x' y t) x)
    (hy : ∀ x y t : ℝ, (x, y, t) ∈ Ω → ContDiffAt ℝ 2 (fun y' ↦ w x y' t) y) :
    SolvesNLSE2DStandardOn g Ω₁
      (fun x y t ↦
        Complex.exp (-((lam₁ * x + lam₂ * y + (lam₁ ^ 2 + lam₂ ^ 2) * t : ℝ) : ℂ) * Complex.I) *
          w (x + 2 * lam₁ * t) (y + 2 * lam₂ * t) t) := by
  rw [solvesNLSE2DStandardOn_iff] at hw ⊢
  intro x y t hmem
  let u := x + 2 * lam₁ * t; let v := y + 2 * lam₂ * t
  have huv : (u, v, t) ∈ Ω := hmap x y t hmem
  let θ : ℝ → ℝ → ℝ → ℝ := fun a b τ ↦ lam₁ * a + lam₂ * b + (lam₁ ^ 2 + lam₂ ^ 2) * τ
  let e : ℝ → ℝ → ℝ → ℂ := fun a b τ ↦ Complex.exp (-((θ a b τ : ℝ) : ℂ) * Complex.I)
  let w₃ : ℝ → ℝ → ℝ → ℂ := fun a b τ ↦ e a b τ * w (a + 2 * lam₁ * τ) (b + 2 * lam₂ * τ) τ
  have he_norm : ‖e x y t‖ = 1 := by
    simpa [e, Complex.ofReal_neg] using Complex.norm_exp_ofReal_mul_I (-(θ x y t))
  have hW3 : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ ↦ w p.1 p.2.1 p.2.2) (u, v, t) :=
    hdiff u v t huv
  have hw_boost_t : HasDerivAt (fun τ : ℝ ↦ w (x + 2 * lam₁ * τ) (y + 2 * lam₂ * τ) τ)
      ((2 * lam₁ : ℂ) * pdx w u v t + (2 * lam₂ : ℂ) * pdy w u v t + pdt w u v t) t := by
    let L := fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ w p.1 p.2.1 p.2.2) (u, v, t)
    have hpdx : pdx w u v t = L (1, 0, 0) := by
      rw [pdx_apply]; exact (hW3.hasFDerivAt.comp_hasDerivAt u ((hasDerivAt_id u).prodMk
        ((hasDerivAt_const u v).prodMk (hasDerivAt_const u t)))).deriv
    have hpdy : pdy w u v t = L (0, 1, 0) := by
      rw [pdy_apply]; exact (hW3.hasFDerivAt.comp_hasDerivAt v ((hasDerivAt_const v u).prodMk
        ((hasDerivAt_id v).prodMk (hasDerivAt_const v t)))).deriv
    have hpdt : pdt w u v t = L (0, 0, 1) := by
      rw [pdt_apply]; exact (hW3.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t u).prodMk
        ((hasDerivAt_const t v).prodMk (hasDerivAt_id t)))).deriv
    rw [← show L (2 * lam₁, 2 * lam₂, 1) =
        (2 * lam₁ : ℂ) * pdx w u v t + (2 * lam₂ : ℂ) * pdy w u v t + pdt w u v t from by
      rw [show (2 * lam₁, 2 * lam₂, (1 : ℝ)) = (2 * lam₁) • (1, 0, 0) + (2 * lam₂) • (0, 1, 0) +
        (0, 0, (1 : ℝ)) from by ext <;> simp, map_add, map_add, map_smul, map_smul, hpdx, hpdy,
        hpdt]; simp [Complex.real_smul]]
    exact hW3.hasFDerivAt.comp_hasDerivAt t
      (((by simpa using ((hasDerivAt_id t).const_mul (2 * lam₁)).const_add x :
          HasDerivAt (fun τ ↦ x + 2 * lam₁ * τ) (2 * lam₁) t)).prodMk
        ((by simpa using ((hasDerivAt_id t).const_mul (2 * lam₂)).const_add y :
          HasDerivAt (fun τ ↦ y + 2 * lam₂ * τ) (2 * lam₂) t).prodMk (hasDerivAt_id t)))
  have he_t : HasDerivAt (fun τ : ℝ ↦ e x y τ)
      (e x y t * (-((lam₁ ^ 2 + lam₂ ^ 2 : ℝ) : ℂ) * Complex.I)) t := by
    simpa [e] using (by simpa [θ] using ((hasDerivAt_id t).const_mul
      (lam₁ ^ 2 + lam₂ ^ 2)).const_add (lam₁ * x + lam₂ * y) :
        HasDerivAt (fun τ ↦ θ x y τ) (lam₁ ^ 2 + lam₂ ^ 2) t).ofReal_comp.neg.mul_const
          Complex.I |>.cexp
  have hpdt_w₃ : pdt w₃ x y t = e x y t * (-Complex.I * ((lam₁ ^ 2 + lam₂ ^ 2 : ℝ) : ℂ) *
      w u v t + (2 * lam₁ : ℂ) * pdx w u v t + (2 * lam₂ : ℂ) * pdy w u v t + pdt w u v t) := by
    rw [pdt_apply, (he_t.fun_mul hw_boost_t).deriv]; simp only [u, v]; ring
  have hpdx2_w₃ : pdx (pdx w₃) x y t = e x y t * (-((lam₁ : ℂ) ^ 2) * w u v t -
      2 * Complex.I * (lam₁ : ℂ) * pdx w u v t + pdx (pdx w) u v t) := by
    let c₁ : ℂ := ((lam₂ * y + (lam₁ ^ 2 + lam₂ ^ 2) * t : ℝ) : ℂ)
    rw [pdx_apply, show (fun a ↦ pdx w₃ a y t) = fun a ↦ deriv (fun s : ℝ ↦
        Complex.exp (-((lam₁ : ℂ) * (s : ℂ) + c₁) * Complex.I) * w (s + 2 * lam₁ * t) v t) a
      from funext fun a ↦ by
        rw [pdx_apply]; exact congrArg (deriv · a) (funext fun s ↦ by
          dsimp only [w₃, e, θ, v, c₁]; congr 2; push_cast; ring),
      deriv_double_exp_shift (hx u v t huv),
      show Complex.exp (-((lam₁ : ℂ) * (x : ℂ) + c₁) * Complex.I) = e x y t from by
        simp only [e, θ, c₁]; push_cast; ring_nf]; simp only [pdx_apply, u]
  have hpdy2_w₃ : pdy (pdy w₃) x y t = e x y t * (-((lam₂ : ℂ) ^ 2) * w u v t -
      2 * Complex.I * (lam₂ : ℂ) * pdy w u v t + pdy (pdy w) u v t) := by
    let c₂ : ℂ := ((lam₁ * x + (lam₁ ^ 2 + lam₂ ^ 2) * t : ℝ) : ℂ)
    rw [pdy_apply, show (fun b ↦ pdy w₃ x b t) = fun b ↦ deriv (fun s : ℝ ↦
        Complex.exp (-((lam₂ : ℂ) * (s : ℂ) + c₂) * Complex.I) * w u (s + 2 * lam₂ * t) t) b
      from funext fun b ↦ by
        rw [pdy_apply]; exact congrArg (deriv · b) (funext fun s ↦ by
          dsimp only [w₃, e, θ, u, c₂]; congr 2; push_cast; ring),
      deriv_double_exp_shift (hy u v t huv),
      show Complex.exp (-((lam₂ : ℂ) * (y : ℂ) + c₂) * Complex.I) = e x y t from by
        simp only [e, θ, c₂]; push_cast; ring_nf]; simp only [pdy_apply, v]
  have hbase := (hw u v t huv).2.2.2
  have ht_reg : DifferentiableAt ℝ (fun τ ↦ w₃ x y τ) t :=
    (he_t.fun_mul hw_boost_t).differentiableAt
  have hx_reg : ContDiffAt ℝ 2 (fun a ↦ w₃ a y t) x := by
    have he_x : ContDiffAt ℝ 2 (fun a ↦ e a y t) x :=
      Complex.contDiff_exp.contDiffAt.comp _
        (((Complex.ofRealCLM.contDiff.contDiffAt.comp x
          (((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const).add
            contDiffAt_const)).neg).mul contDiffAt_const)
    have hw_x : ContDiffAt ℝ 2 (fun a ↦ w (a + 2 * lam₁ * t) v t) x :=
      (hx u v t huv).comp x (contDiffAt_id.add contDiffAt_const)
    exact he_x.mul hw_x
  have hy_reg : ContDiffAt ℝ 2 (fun b ↦ w₃ x b t) y := by
    have he_y : ContDiffAt ℝ 2 (fun b ↦ e x b t) y :=
      Complex.contDiff_exp.contDiffAt.comp _
        (((Complex.ofRealCLM.contDiff.contDiffAt.comp y
          ((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).add
            contDiffAt_const)).neg).mul contDiffAt_const)
    have hw_y : ContDiffAt ℝ 2 (fun b ↦ w u (b + 2 * lam₂ * t) t) y :=
      (hy u v t huv).comp y (contDiffAt_id.add contDiffAt_const)
    exact he_y.mul hw_y
  refine ⟨ht_reg, hx_reg, hy_reg, ?_⟩
  change Complex.I * pdt w₃ x y t + laplacian2D w₃ x y t + (g ‖w₃ x y t‖ : ℂ) * w₃ x y t = 0
  rw [laplacian2D_apply, hpdt_w₃, hpdx2_w₃, hpdy2_w₃,
    show ‖w₃ x y t‖ = ‖w u v t‖ from by simp [w₃, he_norm, u, v]]
  rw [laplacian2D_apply] at hbase; dsimp only [w₃, u, v]; push_cast
  linear_combination e x y t * hbase -
    (e x y t * ((lam₁ : ℂ) ^ 2 + (lam₂ : ℂ) ^ 2) * w u v t) * Complex.I_mul_I

/-- Global Galilean boost symmetry for the standard NLSE. -/
theorem solvesNLSE2DStandard_galileanBoost {g : ℝ → ℝ} {w : ℝ → ℝ → ℝ → ℂ} (lam₁ lam₂ : ℝ)
    (hw : SolvesNLSE2DStandard g w)
    (hreg : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ w p.1 p.2.1 p.2.2)) :
    SolvesNLSE2DStandard g
      (fun x y t ↦
        Complex.exp (-((lam₁ * x + lam₂ * y + (lam₁ ^ 2 + lam₂ ^ 2) * t : ℝ) : ℂ) * Complex.I) *
          w (x + 2 * lam₁ * t) (y + 2 * lam₂ * t) t) := by
  rw [solvesNLSE2DStandard_iff_on_univ] at hw ⊢
  exact solvesNLSE2DStandardOn_galileanBoost lam₁ lam₂ (fun _ _ _ _ ↦ Set.mem_univ _) hw
    (fun _ _ _ _ ↦ (hreg.differentiable (by norm_num)).differentiableAt)
    (fun _ _ _ _ ↦ (hreg.comp (contDiff_id.prodMk (contDiff_const.prodMk
      contDiff_const))).contDiffAt)
    (fun _ _ _ _ ↦ (hreg.comp (contDiff_const.prodMk (contDiff_id.prodMk
      contDiff_const))).contDiffAt)

end Symmetries

section ExponentialTransform

private theorem hasDerivAt_polar1D {a φ : ℝ → ℝ} {s : ℝ}
    (ha : DifferentiableAt ℝ a s) (hφ : DifferentiableAt ℝ φ s) :
    HasDerivAt (fun u ↦ (a u : ℂ) * Complex.exp ((φ u : ℂ) * Complex.I))
      ((↑(deriv a s) + Complex.I * (a s : ℂ) * ↑(deriv φ s)) *
        Complex.exp ((φ s : ℂ) * Complex.I)) s := by
  convert ha.hasDerivAt.ofReal_comp.fun_mul
    (hφ.hasDerivAt.ofReal_comp.mul_const Complex.I).cexp using 1
  ring

private theorem deriv_double_polar1D {a φ : ℝ → ℝ} {s : ℝ}
    (ha : ContDiffAt ℝ 2 a s) (hφ : ContDiffAt ℝ 2 φ s) :
    deriv (fun u ↦ deriv (fun v ↦ (a v : ℂ) * Complex.exp ((φ v : ℂ) * Complex.I)) u) s =
      (((deriv (deriv a) s - a s * deriv φ s ^ 2 : ℝ) : ℂ) +
        Complex.I * ((2 * (deriv a s * deriv φ s) + a s * deriv (deriv φ) s : ℝ) : ℂ)) *
        Complex.exp ((φ s : ℂ) * Complex.I) := by
  have h1_ev :
      (fun u ↦ deriv (fun v ↦ (a v : ℂ) * Complex.exp ((φ v : ℂ) * Complex.I)) u) =ᶠ[nhds s]
        (fun u ↦ (↑(deriv a u) + Complex.I * (a u : ℂ) * ↑(deriv φ u)) *
          Complex.exp ((φ u : ℂ) * Complex.I)) := by
    filter_upwards [ha.eventually (by simp), hφ.eventually (by simp)] with u hau hφu
    exact (hasDerivAt_polar1D (hau.differentiableAt (by norm_num))
      (hφu.differentiableAt (by norm_num))).deriv
  have hd_a := (ha.differentiableAt (by norm_num)).hasDerivAt.ofReal_comp
  have hd_φ := (hφ.differentiableAt (by norm_num)).hasDerivAt.ofReal_comp
  have hcoeff : HasDerivAt (fun u ↦ ↑(deriv a u) + Complex.I * (a u : ℂ) * ↑(deriv φ u))
      (↑(deriv (deriv a) s) + Complex.I * (↑(deriv a s) * ↑(deriv φ s) +
        (a s : ℂ) * ↑(deriv (deriv φ) s))) s := by
    have hd_da := ((ha.derivWithin (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasDerivAt.ofReal_comp
    have hd_dφ := ((hφ.derivWithin (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasDerivAt.ofReal_comp
    convert hd_da.fun_add ((hd_a.fun_mul hd_dφ).const_mul Complex.I) using 1; ext u; ring
  rw [h1_ev.deriv_eq, (hcoeff.fun_mul (hd_φ.mul_const Complex.I).cexp).deriv]; push_cast
  linear_combination ((a s : ℂ) * ↑(deriv φ s) ^ 2 * Complex.exp ((φ s : ℂ) * Complex.I)) *
    Complex.I_mul_I

/-- Time-derivative identity for `w = r exp(i φ)`: `w_t = (r_t + i r φ_t) exp(i φ)`. -/
theorem pdt_polarWave {r φ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hr : DifferentiableAt ℝ (fun t' ↦ r x y t') t)
    (hφ : DifferentiableAt ℝ (fun t' ↦ φ x y t') t) :
    pdt (polarWave r φ) x y t =
      (↑(pdt r x y t) + Complex.I * (r x y t : ℂ) * ↑(pdt φ x y t)) *
        Complex.exp ((φ x y t : ℂ) * Complex.I) := by
  simp only [pdt_apply, polarWave_apply]; exact (hasDerivAt_polar1D hr hφ).deriv

/-- Spatial `x`-derivative identity for `polarWave r φ`. -/
theorem pdx_polarWave {r φ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hr : DifferentiableAt ℝ (fun x' ↦ r x' y t) x)
    (hφ : DifferentiableAt ℝ (fun x' ↦ φ x' y t) x) :
    pdx (polarWave r φ) x y t =
      (↑(pdx r x y t) + Complex.I * (r x y t : ℂ) * ↑(pdx φ x y t)) *
        Complex.exp ((φ x y t : ℂ) * Complex.I) := by
  simp only [pdx_apply, polarWave_apply]; exact (hasDerivAt_polar1D hr hφ).deriv

/-- Spatial `y`-derivative identity for `polarWave r φ`. -/
theorem pdy_polarWave {r φ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hr : DifferentiableAt ℝ (fun y' ↦ r x y' t) y)
    (hφ : DifferentiableAt ℝ (fun y' ↦ φ x y' t) y) :
    pdy (polarWave r φ) x y t =
      (↑(pdy r x y t) + Complex.I * (r x y t : ℂ) * ↑(pdy φ x y t)) *
        Complex.exp ((φ x y t : ℂ) * Complex.I) := by
  simp only [pdy_apply, polarWave_apply]; exact (hasDerivAt_polar1D hr hφ).deriv

/-- Second `x`-derivative identity for `polarWave a φ`. -/
theorem pdx_pdx_polarWave {a φ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (ha : ContDiffAt ℝ 2 (fun x' ↦ a x' y t) x)
    (hφ : ContDiffAt ℝ 2 (fun x' ↦ φ x' y t) x) :
    pdx (pdx (polarWave a φ)) x y t =
      (((pdx (pdx a) x y t - a x y t * pdx φ x y t ^ 2 : ℝ) : ℂ) +
        Complex.I * ((2 * (pdx a x y t * pdx φ x y t) + a x y t * pdx (pdx φ) x y t : ℝ) : ℂ)) *
        Complex.exp ((φ x y t : ℂ) * Complex.I) := by
  simp only [pdx_apply, polarWave_apply]; exact deriv_double_polar1D ha hφ

/-- Second `y`-derivative identity for `polarWave a φ`. -/
theorem pdy_pdy_polarWave {a φ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (ha : ContDiffAt ℝ 2 (fun y' ↦ a x y' t) y)
    (hφ : ContDiffAt ℝ 2 (fun y' ↦ φ x y' t) y) :
    pdy (pdy (polarWave a φ)) x y t =
      (((pdy (pdy a) x y t - a x y t * pdy φ x y t ^ 2 : ℝ) : ℂ) +
        Complex.I * ((2 * (pdy a x y t * pdy φ x y t) + a x y t * pdy (pdy φ) x y t : ℝ) : ℂ)) *
        Complex.exp ((φ x y t : ℂ) * Complex.I) := by
  simp only [pdy_apply, polarWave_apply]; exact deriv_double_polar1D ha hφ

/-- Two-dimensional Laplacian identity for `polarWave a φ`. -/
theorem laplacian2D_polarWave {a φ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hax : ContDiffAt ℝ 2 (fun x' ↦ a x' y t) x)
    (hay : ContDiffAt ℝ 2 (fun y' ↦ a x y' t) y)
    (hφx : ContDiffAt ℝ 2 (fun x' ↦ φ x' y t) x)
    (hφy : ContDiffAt ℝ 2 (fun y' ↦ φ x y' t) y) :
    laplacian2D (polarWave a φ) x y t =
      (((laplacian2D a x y t - a x y t * (pdx φ x y t ^ 2 + pdy φ x y t ^ 2) : ℝ) : ℂ) +
        Complex.I * ((2 * (pdx a x y t * pdx φ x y t + pdy a x y t * pdy φ x y t) +
          a x y t * laplacian2D φ x y t : ℝ) : ℂ)) *
        Complex.exp ((φ x y t : ℂ) * Complex.I) := by
  rw [laplacian2D_apply, pdx_pdx_polarWave hax hφx, pdy_pdy_polarWave hay hφy,
    laplacian2D_apply, laplacian2D_apply]; push_cast; ring

private theorem eventuallyEq_deriv_polar1D {f : ℝ → ℝ} {r₁ φ₁ : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hr : ∀ s ∈ U, 0 ≤ r₁ s) {s₀ : ℝ} (hs₀ : s₀ ∈ U) :
    (fun s ↦ deriv (fun u ↦ (f ‖(r₁ u : ℂ) * Complex.exp ((φ₁ u : ℂ) * Complex.I)‖ : ℂ) *
        ((r₁ u : ℂ) * Complex.exp ((φ₁ u : ℂ) * Complex.I))) s) =ᶠ[nhds s₀]
      (fun s ↦ deriv (fun u ↦
        ((r₁ u * f (r₁ u) : ℝ) : ℂ) * Complex.exp ((φ₁ u : ℂ) * Complex.I)) s) := by
  refine Filter.eventuallyEq_of_mem (hU.mem_nhds hs₀) fun s hs ↦ Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [hU.mem_nhds hs] with u hu
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hr u hu),
    Complex.norm_exp_ofReal_mul_I, mul_one]; push_cast; ring

private theorem eventuallyEq_pdx_dispersion_polar1D {f : ℝ → ℝ} {Ω : Set (ℝ × ℝ × ℝ)}
    {r φ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ} (hΩ : IsOpen Ω) (hmem : (x, y, t) ∈ Ω)
    (hr_nonneg : ∀ x' y' t' : ℝ, (x', y', t') ∈ Ω → 0 ≤ r x' y' t') :
    (fun x' ↦ pdx (fun a b τ ↦ (f ‖polarWave r φ a b τ‖ : ℂ) * polarWave r φ a b τ) x' y t)
      =ᶠ[nhds x]
      (fun x' ↦ pdx (polarWave (fun a b τ ↦ r a b τ * f (r a b τ)) φ) x' y t) := by
  obtain ⟨U, hU_sub, hU_open, hxU⟩ := mem_nhds_iff.mp
    ((by fun_prop : ContinuousAt (fun x' ↦ (x', y, t)) x).preimage_mem_nhds (hΩ.mem_nhds hmem))
  simpa [pdx_apply, polarWave_apply] using
    eventuallyEq_deriv_polar1D (f := f) hU_open (fun a ha ↦ hr_nonneg a y t (hU_sub ha)) hxU

private theorem eventuallyEq_pdy_dispersion_polar1D {f : ℝ → ℝ} {Ω : Set (ℝ × ℝ × ℝ)}
    {r φ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ} (hΩ : IsOpen Ω) (hmem : (x, y, t) ∈ Ω)
    (hr_nonneg : ∀ x' y' t' : ℝ, (x', y', t') ∈ Ω → 0 ≤ r x' y' t') :
    (fun y' ↦ pdy (fun a b τ ↦ (f ‖polarWave r φ a b τ‖ : ℂ) * polarWave r φ a b τ) x y' t)
      =ᶠ[nhds y]
      (fun y' ↦ pdy (polarWave (fun a b τ ↦ r a b τ * f (r a b τ)) φ) x y' t) := by
  obtain ⟨V, hV_sub, hV_open, hyV⟩ := mem_nhds_iff.mp
    ((by fun_prop : ContinuousAt (fun y' ↦ (x, y', t)) y).preimage_mem_nhds (hΩ.mem_nhds hmem))
  simpa [pdy_apply, polarWave_apply] using
    eventuallyEq_deriv_polar1D (f := f) hV_open (fun b hb ↦ hr_nonneg x b t (hV_sub hb)) hyV

/-- First `x`-derivative identity `(eq02a)–(eq03)` for `f(|w|) w = h exp(i φ)` on open `Ω`. -/
theorem pdx_dispersion_polarWave {f : ℝ → ℝ} {Ω : Set (ℝ × ℝ × ℝ)}
    {r φ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ} (hΩ : IsOpen Ω) (hmem : (x, y, t) ∈ Ω)
    (hr_nonneg : ∀ x' y' t' : ℝ, (x', y', t') ∈ Ω → 0 ≤ r x' y' t')
    (hφx : DifferentiableAt ℝ (fun x' ↦ φ x' y t) x)
    (hhx : DifferentiableAt ℝ (fun x' ↦ r x' y t * f (r x' y t)) x) :
    let h := fun x' y' t' ↦ r x' y' t' * f (r x' y' t')
    pdx (fun x' y' t' ↦ (f ‖polarWave r φ x' y' t'‖ : ℂ) * polarWave r φ x' y' t') x y t =
      (↑(pdx h x y t) + Complex.I * (h x y t : ℂ) * ↑(pdx φ x y t)) *
        Complex.exp ((φ x y t : ℂ) * Complex.I) := by
  rw [(eventuallyEq_pdx_dispersion_polar1D hΩ hmem hr_nonneg).eq_of_nhds]
  exact pdx_polarWave hhx hφx

/-- First `y`-derivative identity `(eq02a)–(eq03)` for `f(|w|) w = h exp(i φ)` on open `Ω`. -/
theorem pdy_dispersion_polarWave {f : ℝ → ℝ} {Ω : Set (ℝ × ℝ × ℝ)}
    {r φ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ} (hΩ : IsOpen Ω) (hmem : (x, y, t) ∈ Ω)
    (hr_nonneg : ∀ x' y' t' : ℝ, (x', y', t') ∈ Ω → 0 ≤ r x' y' t')
    (hφy : DifferentiableAt ℝ (fun y' ↦ φ x y' t) y)
    (hhy : DifferentiableAt ℝ (fun y' ↦ r x y' t * f (r x y' t)) y) :
    let h := fun x' y' t' ↦ r x' y' t' * f (r x' y' t')
    pdy (fun x' y' t' ↦ (f ‖polarWave r φ x' y' t'‖ : ℂ) * polarWave r φ x' y' t') x y t =
      (↑(pdy h x y t) + Complex.I * (h x y t : ℂ) * ↑(pdy φ x y t)) *
        Complex.exp ((φ x y t : ℂ) * Complex.I) := by
  rw [(eventuallyEq_pdy_dispersion_polar1D hΩ hmem hr_nonneg).eq_of_nhds]
  exact pdy_polarWave hhy hφy

/-- Second `x`-derivative identity `(eq02a)–(eq03)` for `f(|w|) w = h exp(i φ)` on open `Ω`. -/
theorem pdx_pdx_dispersion_polarWave {f : ℝ → ℝ} {Ω : Set (ℝ × ℝ × ℝ)}
    {r φ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ} (hΩ : IsOpen Ω) (hmem : (x, y, t) ∈ Ω)
    (hr_nonneg : ∀ x' y' t' : ℝ, (x', y', t') ∈ Ω → 0 ≤ r x' y' t')
    (hφx : ContDiffAt ℝ 2 (fun x' ↦ φ x' y t) x)
    (hhx : ContDiffAt ℝ 2 (fun x' ↦ r x' y t * f (r x' y t)) x) :
    let h := fun x' y' t' ↦ r x' y' t' * f (r x' y' t')
    pdx (pdx (fun x' y' t' ↦
        (f ‖polarWave r φ x' y' t'‖ : ℂ) * polarWave r φ x' y' t')) x y t =
      (((pdx (pdx h) x y t - h x y t * pdx φ x y t ^ 2 : ℝ) : ℂ) +
        Complex.I * ((2 * (pdx h x y t * pdx φ x y t) + h x y t * pdx (pdx φ) x y t : ℝ) : ℂ)) *
        Complex.exp ((φ x y t : ℂ) * Complex.I) := by
  rw [pdx_apply, pdx_apply, (eventuallyEq_pdx_dispersion_polar1D hΩ hmem hr_nonneg).deriv_eq,
    ← pdx_apply, ← pdx_apply]
  exact pdx_pdx_polarWave hhx hφx

/-- Second `y`-derivative identity `(eq02a)–(eq03)` for `f(|w|) w = h exp(i φ)` on open `Ω`. -/
theorem pdy_pdy_dispersion_polarWave {f : ℝ → ℝ} {Ω : Set (ℝ × ℝ × ℝ)}
    {r φ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ} (hΩ : IsOpen Ω) (hmem : (x, y, t) ∈ Ω)
    (hr_nonneg : ∀ x' y' t' : ℝ, (x', y', t') ∈ Ω → 0 ≤ r x' y' t')
    (hφy : ContDiffAt ℝ 2 (fun y' ↦ φ x y' t) y)
    (hhy : ContDiffAt ℝ 2 (fun y' ↦ r x y' t * f (r x y' t)) y) :
    let h := fun x' y' t' ↦ r x' y' t' * f (r x' y' t')
    pdy (pdy (fun x' y' t' ↦
        (f ‖polarWave r φ x' y' t'‖ : ℂ) * polarWave r φ x' y' t')) x y t =
      (((pdy (pdy h) x y t - h x y t * pdy φ x y t ^ 2 : ℝ) : ℂ) +
        Complex.I * ((2 * (pdy h x y t * pdy φ x y t) + h x y t * pdy (pdy φ) x y t : ℝ) : ℂ)) *
        Complex.exp ((φ x y t : ℂ) * Complex.I) := by
  rw [pdy_apply, pdy_apply, (eventuallyEq_pdy_dispersion_polar1D hΩ hmem hr_nonneg).deriv_eq,
    ← pdy_apply, ← pdy_apply]
  exact pdy_pdy_polarWave hhy hφy

/-- Nonlinear-dispersion Laplacian identity for `polarWave r φ` when `0 ≤ r` on open `Ω`. -/
theorem laplacian2D_dispersion_polarWave {f : ℝ → ℝ} {Ω : Set (ℝ × ℝ × ℝ)}
    {r φ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ} (hΩ : IsOpen Ω) (hmem : (x, y, t) ∈ Ω)
    (hr_nonneg : ∀ x' y' t' : ℝ, (x', y', t') ∈ Ω → 0 ≤ r x' y' t')
    (hφx : ContDiffAt ℝ 2 (fun x' ↦ φ x' y t) x)
    (hφy : ContDiffAt ℝ 2 (fun y' ↦ φ x y' t) y)
    (hhx : ContDiffAt ℝ 2 (fun x' ↦ r x' y t * f (r x' y t)) x)
    (hhy : ContDiffAt ℝ 2 (fun y' ↦ r x y' t * f (r x y' t)) y) :
    let h := fun x' y' t' ↦ r x' y' t' * f (r x' y' t')
    laplacian2D (fun x' y' t' ↦
        (f ‖polarWave r φ x' y' t'‖ : ℂ) * polarWave r φ x' y' t') x y t =
      (((laplacian2D h x y t - h x y t * (pdx φ x y t ^ 2 + pdy φ x y t ^ 2) : ℝ) : ℂ) +
        Complex.I * ((2 * (pdx h x y t * pdx φ x y t + pdy h x y t * pdy φ x y t) +
          h x y t * laplacian2D φ x y t : ℝ) : ℂ)) *
        Complex.exp ((φ x y t : ℂ) * Complex.I) := by
  dsimp only
  rw [laplacian2D_apply, pdx_pdx_dispersion_polarWave hΩ hmem hr_nonneg hφx hhx,
    pdy_pdy_dispersion_polarWave hΩ hmem hr_nonneg hφy hhy, laplacian2D_apply, laplacian2D_apply]
  push_cast; ring

private theorem ofReal_add_ofReal_mul_I_eq_zero {a b : ℝ} :
    (a : ℂ) + (b : ℂ) * Complex.I = 0 ↔ a = 0 ∧ b = 0 := by simp [Complex.ext_iff]

/-- Open-domain equivalence between `SolvesNLSE2DOn (polarWave r φ)` and the real system. -/
theorem solvesNLSE2DOn_polarWave_iff {f g : ℝ → ℝ} {Ω : Set (ℝ × ℝ × ℝ)} {r φ : ℝ → ℝ → ℝ → ℝ}
    (hΩ : IsOpen Ω) (hr_nonneg : ∀ x y t : ℝ, (x, y, t) ∈ Ω → 0 ≤ r x y t)
    (hrt : ∀ x y t : ℝ, (x, y, t) ∈ Ω → DifferentiableAt ℝ (fun t' ↦ r x y t') t)
    (hφt : ∀ x y t : ℝ, (x, y, t) ∈ Ω → DifferentiableAt ℝ (fun t' ↦ φ x y t') t)
    (hφx : ∀ x y t : ℝ, (x, y, t) ∈ Ω → ContDiffAt ℝ 2 (fun x' ↦ φ x' y t) x)
    (hφy : ∀ x y t : ℝ, (x, y, t) ∈ Ω → ContDiffAt ℝ 2 (fun y' ↦ φ x y' t) y)
    (hhx : ∀ x y t : ℝ, (x, y, t) ∈ Ω → ContDiffAt ℝ 2 (fun x' ↦ r x' y t * f (r x' y t)) x)
    (hhy : ∀ x y t : ℝ, (x, y, t) ∈ Ω → ContDiffAt ℝ 2 (fun y' ↦ r x y' t * f (r x y' t)) y) :
    SolvesNLSE2DOn f g Ω (polarWave r φ) ↔ SolvesCartesianPolarSystemOn f g Ω r φ := by
  rw [solvesNLSE2DOn_iff, solvesCartesianPolarSystemOn_iff]
  dsimp only
  refine forall₄_congr fun x y t hm ↦ ?_
  let h : ℝ → ℝ → ℝ → ℝ := fun x' y' t' ↦ r x' y' t' * f (r x' y' t')
  have hdecomp : Complex.I * pdt (polarWave r φ) x y t + laplacian2D (fun x' y' t' ↦
      (f ‖polarWave r φ x' y' t'‖ : ℂ) * polarWave r φ x' y' t') x y t +
        (g ‖polarWave r φ x y t‖ : ℂ) * polarWave r φ x y t =
      (((-r x y t * pdt φ x y t + laplacian2D h x y t - h x y t * (pdx φ x y t ^ 2 +
            pdy φ x y t ^ 2) + r x y t * g (r x y t) : ℝ) : ℂ) +
        ((pdt r x y t + 2 * (pdx h x y t * pdx φ x y t + pdy h x y t * pdy φ x y t) +
          h x y t * laplacian2D φ x y t : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((φ x y t : ℂ) * Complex.I) := by
    rw [pdt_polarWave (hrt x y t hm) (hφt x y t hm), laplacian2D_dispersion_polarWave hΩ hm
      hr_nonneg (hφx x y t hm) (hφy x y t hm) (hhx x y t hm) (hhy x y t hm),
      norm_polarWave_of_nonneg (hr_nonneg x y t hm), polarWave_apply]
    simp only [h]; push_cast; linear_combination ((r x y t : ℂ) * ↑(pdt φ x y t) *
      Complex.exp ((φ x y t : ℂ) * Complex.I)) * Complex.I_mul_I
  have ht_lhs : DifferentiableAt ℝ (fun t' ↦ polarWave r φ x y t') t := by
    simpa [polarWave_apply] using
      (hasDerivAt_polar1D (hrt x y t hm) (hφt x y t hm)).differentiableAt
  have hx_eq : (fun x' ↦ (f ‖polarWave r φ x' y t‖ : ℂ) * polarWave r φ x' y t) =ᶠ[nhds x]
      (fun x' ↦ (h x' y t : ℂ) * Complex.exp ((φ x' y t : ℂ) * Complex.I)) := by
    filter_upwards [(by fun_prop : ContinuousAt (fun x' ↦ (x', y, t)) x).preimage_mem_nhds
      (hΩ.mem_nhds hm)] with x' hx'
    rw [norm_polarWave_of_nonneg (hr_nonneg x' y t hx'), polarWave_apply]
    simp only [h]; push_cast; ring
  have hx_cd : ContDiffAt ℝ 2
      (fun x' ↦ (h x' y t : ℂ) * Complex.exp ((φ x' y t : ℂ) * Complex.I)) x :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp x (hhx x y t hm)).mul
      (Complex.contDiff_exp.contDiffAt.comp _
        ((Complex.ofRealCLM.contDiff.contDiffAt.comp x (hφx x y t hm)).mul contDiffAt_const))
  have hx_lhs : ContDiffAt ℝ 2
      (fun x' ↦ (f ‖polarWave r φ x' y t‖ : ℂ) * polarWave r φ x' y t) x :=
    hx_cd.congr_of_eventuallyEq hx_eq
  have hy_eq : (fun y' ↦ (f ‖polarWave r φ x y' t‖ : ℂ) * polarWave r φ x y' t) =ᶠ[nhds y]
      (fun y' ↦ (h x y' t : ℂ) * Complex.exp ((φ x y' t : ℂ) * Complex.I)) := by
    filter_upwards [(by fun_prop : ContinuousAt (fun y' ↦ (x, y', t)) y).preimage_mem_nhds
      (hΩ.mem_nhds hm)] with y' hy'
    rw [norm_polarWave_of_nonneg (hr_nonneg x y' t hy'), polarWave_apply]
    simp only [h]; push_cast; ring
  have hy_cd : ContDiffAt ℝ 2
      (fun y' ↦ (h x y' t : ℂ) * Complex.exp ((φ x y' t : ℂ) * Complex.I)) y :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp y (hhy x y t hm)).mul
      (Complex.contDiff_exp.contDiffAt.comp _
        ((Complex.ofRealCLM.contDiff.contDiffAt.comp y (hφy x y t hm)).mul contDiffAt_const))
  have hy_lhs : ContDiffAt ℝ 2
      (fun y' ↦ (f ‖polarWave r φ x y' t‖ : ℂ) * polarWave r φ x y' t) y :=
    hy_cd.congr_of_eventuallyEq hy_eq
  have hpde : Complex.I * pdt (polarWave r φ) x y t + laplacian2D (fun x' y' t' ↦
      (f ‖polarWave r φ x' y' t'‖ : ℂ) * polarWave r φ x' y' t') x y t +
        (g ‖polarWave r φ x y t‖ : ℂ) * polarWave r φ x y t = 0 ↔
      (-r x y t * pdt φ x y t + laplacian2D h x y t - h x y t * (pdx φ x y t ^ 2 +
          pdy φ x y t ^ 2) + r x y t * g (r x y t) = 0 ∧
        pdt r x y t + 2 * (pdx h x y t * pdx φ x y t + pdy h x y t * pdy φ x y t) +
          h x y t * laplacian2D φ x y t = 0) := by
    rw [hdecomp, mul_eq_zero, or_iff_left (Complex.exp_ne_zero _), ofReal_add_ofReal_mul_I_eq_zero]
  exact ⟨fun ⟨_, _, _, hp⟩ ↦ ⟨hrt x y t hm, hφt x y t hm, hhx x y t hm, hhy x y t hm,
      hφx x y t hm, hφy x y t hm, hpde.mp hp⟩,
    fun ⟨_, _, _, _, _, _, hp⟩ ↦ ⟨ht_lhs, hx_lhs, hy_lhs, hpde.mpr hp⟩⟩

/-- Global equivalence between `SolvesNLSE2D (polarWave r φ)` and `SolvesCartesianPolarSystem`. -/
theorem solvesNLSE2D_polarWave_iff {f g : ℝ → ℝ} {r φ : ℝ → ℝ → ℝ → ℝ}
    (hr_nonneg : ∀ x y t : ℝ, 0 ≤ r x y t)
    (hrt : ∀ x y : ℝ, Differentiable ℝ (fun t ↦ r x y t))
    (hφt : ∀ x y : ℝ, Differentiable ℝ (fun t ↦ φ x y t))
    (hφx : ∀ y t : ℝ, ContDiff ℝ 2 (fun x ↦ φ x y t))
    (hφy : ∀ x t : ℝ, ContDiff ℝ 2 (fun y ↦ φ x y t))
    (hhx : ∀ y t : ℝ, ContDiff ℝ 2 (fun x ↦ r x y t * f (r x y t)))
    (hhy : ∀ x t : ℝ, ContDiff ℝ 2 (fun y ↦ r x y t * f (r x y t))) :
    SolvesNLSE2D f g (polarWave r φ) ↔ SolvesCartesianPolarSystem f g r φ := by
  rw [solvesNLSE2D_iff_on_univ, solvesCartesianPolarSystem_iff_on_univ]
  exact solvesNLSE2DOn_polarWave_iff isOpen_univ (fun x y t _ ↦ hr_nonneg x y t)
    (fun x y t _ ↦ (hrt x y) t) (fun x y t _ ↦ (hφt x y) t)
    (fun x y t _ ↦ (hφx y t).contDiffAt) (fun x y t _ ↦ (hφy x t).contDiffAt)
    (fun x y t _ ↦ (hhx y t).contDiffAt) (fun x y t _ ↦ (hhy x t).contDiffAt)

/-- Reduction of `SolvesCartesianPolarSystemOn` when `f ≡ 1` (`h = r`). -/
theorem solvesCartesianPolarSystemOn_one_iff (g : ℝ → ℝ) (Ω : Set (ℝ × ℝ × ℝ))
    (r φ : ℝ → ℝ → ℝ → ℝ) :
    SolvesCartesianPolarSystemOn (fun _ ↦ 1) g Ω r φ ↔
      ∀ x y t : ℝ, (x, y, t) ∈ Ω →
        DifferentiableAt ℝ (fun t' ↦ r x y t') t ∧
        DifferentiableAt ℝ (fun t' ↦ φ x y t') t ∧
        ContDiffAt ℝ 2 (fun x' ↦ r x' y t) x ∧
        ContDiffAt ℝ 2 (fun y' ↦ r x y' t) y ∧
        ContDiffAt ℝ 2 (fun x' ↦ φ x' y t) x ∧
        ContDiffAt ℝ 2 (fun y' ↦ φ x y' t) y ∧
        -r x y t * pdt φ x y t + laplacian2D r x y t - r x y t * (pdx φ x y t ^ 2 +
            pdy φ x y t ^ 2) + r x y t * g (r x y t) = 0 ∧
          pdt r x y t + 2 * (pdx r x y t * pdx φ x y t + pdy r x y t * pdy φ x y t) +
            r x y t * laplacian2D φ x y t = 0 := by simp [solvesCartesianPolarSystemOn_iff]

/-- Reduction of `SolvesCartesianPolarSystem` when `f ≡ 1` (`h = r`). -/
theorem solvesCartesianPolarSystem_one_iff (g : ℝ → ℝ) (r φ : ℝ → ℝ → ℝ → ℝ) :
    SolvesCartesianPolarSystem (fun _ ↦ 1) g r φ ↔
      ∀ x y t : ℝ,
        DifferentiableAt ℝ (fun t' ↦ r x y t') t ∧
        DifferentiableAt ℝ (fun t' ↦ φ x y t') t ∧
        ContDiffAt ℝ 2 (fun x' ↦ r x' y t) x ∧
        ContDiffAt ℝ 2 (fun y' ↦ r x y' t) y ∧
        ContDiffAt ℝ 2 (fun x' ↦ φ x' y t) x ∧
        ContDiffAt ℝ 2 (fun y' ↦ φ x y' t) y ∧
        -r x y t * pdt φ x y t + laplacian2D r x y t - r x y t * (pdx φ x y t ^ 2 +
            pdy φ x y t ^ 2) + r x y t * g (r x y t) = 0 ∧
          pdt r x y t + 2 * (pdx r x y t * pdx φ x y t + pdy r x y t * pdy φ x y t) +
            r x y t * laplacian2D φ x y t = 0 := by simp [solvesCartesianPolarSystem_iff]

/-- Equivalence for the standard NLSE (`f ≡ 1`) on an open domain `Ω`. -/
theorem solvesNLSE2DStandardOn_polarWave_iff {g : ℝ → ℝ} {Ω : Set (ℝ × ℝ × ℝ)}
    {r φ : ℝ → ℝ → ℝ → ℝ} (hΩ : IsOpen Ω)
    (hr_nonneg : ∀ x y t : ℝ, (x, y, t) ∈ Ω → 0 ≤ r x y t)
    (hrt : ∀ x y t : ℝ, (x, y, t) ∈ Ω → DifferentiableAt ℝ (fun t' ↦ r x y t') t)
    (hφt : ∀ x y t : ℝ, (x, y, t) ∈ Ω → DifferentiableAt ℝ (fun t' ↦ φ x y t') t)
    (hrx : ∀ x y t : ℝ, (x, y, t) ∈ Ω → ContDiffAt ℝ 2 (fun x' ↦ r x' y t) x)
    (hry : ∀ x y t : ℝ, (x, y, t) ∈ Ω → ContDiffAt ℝ 2 (fun y' ↦ r x y' t) y)
    (hφx : ∀ x y t : ℝ, (x, y, t) ∈ Ω → ContDiffAt ℝ 2 (fun x' ↦ φ x' y t) x)
    (hφy : ∀ x y t : ℝ, (x, y, t) ∈ Ω → ContDiffAt ℝ 2 (fun y' ↦ φ x y' t) y) :
    SolvesNLSE2DStandardOn g Ω (polarWave r φ) ↔
      SolvesCartesianPolarSystemOn (fun _ ↦ 1) g Ω r φ :=
  (solvesNLSE2DOn_one_iff g Ω (polarWave r φ)).symm.trans <|
    solvesNLSE2DOn_polarWave_iff hΩ hr_nonneg hrt hφt hφx hφy
      (fun x y t hm ↦ by simpa using hrx x y t hm) (fun x y t hm ↦ by simpa using hry x y t hm)

/-- Global equivalence for the standard NLSE (`f ≡ 1`). -/
theorem solvesNLSE2DStandard_polarWave_iff {g : ℝ → ℝ} {r φ : ℝ → ℝ → ℝ → ℝ}
    (hr_nonneg : ∀ x y t : ℝ, 0 ≤ r x y t)
    (hrt : ∀ x y : ℝ, Differentiable ℝ (fun t ↦ r x y t))
    (hφt : ∀ x y : ℝ, Differentiable ℝ (fun t ↦ φ x y t))
    (hrx : ∀ y t : ℝ, ContDiff ℝ 2 (fun x ↦ r x y t))
    (hry : ∀ x t : ℝ, ContDiff ℝ 2 (fun y ↦ r x y t))
    (hφx : ∀ y t : ℝ, ContDiff ℝ 2 (fun x ↦ φ x y t))
    (hφy : ∀ x t : ℝ, ContDiff ℝ 2 (fun y ↦ φ x y t)) :
    SolvesNLSE2DStandard g (polarWave r φ) ↔ SolvesCartesianPolarSystem (fun _ ↦ 1) g r φ :=
  (solvesNLSE2D_one_iff g (polarWave r φ)).symm.trans <|
    solvesNLSE2D_polarWave_iff hr_nonneg hrt hφt hφx hφy
      (fun y t ↦ by simpa using hrx y t) (fun x t ↦ by simpa using hry x t)

end ExponentialTransform

section ConservationLaw

/-- Canonical antiderivative `H(r) = ∫₀ʳ u f(u) du`. -/
noncomputable def conservationAntideriv (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..s, u * f u

theorem conservationAntideriv_def (f : ℝ → ℝ) :
    conservationAntideriv f = fun s : ℝ ↦ ∫ u in (0 : ℝ)..s, u * f u := by
  unfold conservationAntideriv; rfl

@[simp]
theorem conservationAntideriv_apply (f : ℝ → ℝ) (s : ℝ) :
    conservationAntideriv f s = ∫ u in (0 : ℝ)..s, u * f u := by
  unfold conservationAntideriv; rfl

/-- Fundamental theorem of calculus for `conservationAntideriv`: `H'(s) = s * f(s)`. -/
theorem hasDerivAt_conservationAntideriv {f : ℝ → ℝ} (hf : Continuous f) (s : ℝ) :
    HasDerivAt (conservationAntideriv f) (s * f s) s := by
  have hcont : Continuous (fun u : ℝ ↦ u * f u) := continuous_id.mul hf
  simpa only [conservationAntideriv_def] using
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 s)
      hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt

/-- Differential conservation-law identity for any antiderivative `H` of `s ↦ s f(s)`. -/
theorem conservationLaw_identity {f H : ℝ → ℝ} {r φ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hH : HasDerivAt H (r x y t * f (r x y t)) (r x y t))
    (hrt : DifferentiableAt ℝ (fun t' ↦ r x y t') t)
    (hhx : DifferentiableAt ℝ (fun x' ↦ r x' y t * f (r x' y t)) x)
    (hhy : DifferentiableAt ℝ (fun y' ↦ r x y' t * f (r x y' t)) y)
    (hφx : DifferentiableAt ℝ (fun x' ↦ pdx φ x' y t) x)
    (hφy : DifferentiableAt ℝ (fun y' ↦ pdy φ x y' t) y) :
    let h := fun x' y' t' ↦ r x' y' t' * f (r x' y' t')
    pdt (fun x' y' t' ↦ H (r x' y' t')) x y t +
        pdx (fun x' y' t' ↦ h x' y' t' ^ 2 * pdx φ x' y' t') x y t +
        pdy (fun x' y' t' ↦ h x' y' t' ^ 2 * pdy φ x' y' t') x y t =
      h x y t * (pdt r x y t +
        2 * (pdx h x y t * pdx φ x y t + pdy h x y t * pdy φ x y t) +
        h x y t * laplacian2D φ x y t) := by
  dsimp only; let h : ℝ → ℝ → ℝ → ℝ := fun x' y' t' ↦ r x' y' t' * f (r x' y' t')
  have hHt : pdt (fun x' y' t' ↦ H (r x' y' t')) x y t = h x y t * pdt r x y t := by
    rw [pdt_apply, pdt_apply]; exact (hH.comp t hrt.hasDerivAt).deriv
  have hflux_x : pdx (fun x' y' t' ↦ h x' y' t' ^ 2 * pdx φ x' y' t') x y t =
      2 * h x y t * pdx h x y t * pdx φ x y t + h x y t ^ 2 * pdx (pdx φ) x y t := by
    rw [pdx_apply, pdx_apply (pdx φ), ((hhx.hasDerivAt.fun_pow 2).fun_mul hφx.hasDerivAt).deriv]
    simp only [pdx_apply, h]; ring
  have hflux_y : pdy (fun x' y' t' ↦ h x' y' t' ^ 2 * pdy φ x' y' t') x y t =
      2 * h x y t * pdy h x y t * pdy φ x y t + h x y t ^ 2 * pdy (pdy φ) x y t := by
    rw [pdy_apply, pdy_apply (pdy φ), ((hhy.hasDerivAt.fun_pow 2).fun_mul hφy.hasDerivAt).deriv]
    simp only [pdy_apply, h]; ring
  dsimp only [h] at hHt hflux_x hflux_y ⊢; rw [hHt, hflux_x, hflux_y, laplacian2D_apply]; ring

/-- Any solution of `SolvesCartesianPolarSystemOn` satisfies the divergent conservation law. -/
theorem solvesCartesianPolarSystemOn_conservationLaw {f g H : ℝ → ℝ} {Ω : Set (ℝ × ℝ × ℝ)}
    {r φ : ℝ → ℝ → ℝ → ℝ} (hsys : SolvesCartesianPolarSystemOn f g Ω r φ)
    (hH : ∀ x y t : ℝ, (x, y, t) ∈ Ω → HasDerivAt H (r x y t * f (r x y t)) (r x y t))
    (hrt : ∀ x y t : ℝ, (x, y, t) ∈ Ω → DifferentiableAt ℝ (fun t' ↦ r x y t') t)
    (hhx : ∀ x y t : ℝ, (x, y, t) ∈ Ω → DifferentiableAt ℝ (fun x' ↦ r x' y t * f (r x' y t)) x)
    (hhy : ∀ x y t : ℝ, (x, y, t) ∈ Ω → DifferentiableAt ℝ (fun y' ↦ r x y' t * f (r x y' t)) y)
    (hφx : ∀ x y t : ℝ, (x, y, t) ∈ Ω → DifferentiableAt ℝ (fun x' ↦ pdx φ x' y t) x)
    (hφy : ∀ x y t : ℝ, (x, y, t) ∈ Ω → DifferentiableAt ℝ (fun y' ↦ pdy φ x y' t) y) :
    ∀ x y t : ℝ, (x, y, t) ∈ Ω →
      pdt (fun x' y' t' ↦ H (r x' y' t')) x y t +
        pdx (fun x' y' t' ↦ (r x' y' t' * f (r x' y' t')) ^ 2 * pdx φ x' y' t') x y t +
        pdy (fun x' y' t' ↦ (r x' y' t' * f (r x' y' t')) ^ 2 * pdy φ x' y' t') x y t = 0 := by
  intro x y t hm
  rcases (solvesCartesianPolarSystemOn_iff f g Ω r φ).mp hsys x y t hm with
    ⟨_, _, _, _, _, _, _, h2⟩
  rw [conservationLaw_identity (hH x y t hm) (hrt x y t hm) (hhx x y t hm) (hhy x y t hm)
    (hφx x y t hm) (hφy x y t hm), h2, mul_zero]

/-- Divergent conservation law with `H(s) = ∫₀ˢ u f(u) du` when `f` is continuous. -/
theorem solvesCartesianPolarSystemOn_conservationLaw_of_continuous {f g : ℝ → ℝ}
    {Ω : Set (ℝ × ℝ × ℝ)} {r φ : ℝ → ℝ → ℝ → ℝ} (hf : Continuous f)
    (hsys : SolvesCartesianPolarSystemOn f g Ω r φ)
    (hrt : ∀ x y t : ℝ, (x, y, t) ∈ Ω → DifferentiableAt ℝ (fun t' ↦ r x y t') t)
    (hhx : ∀ x y t : ℝ, (x, y, t) ∈ Ω → DifferentiableAt ℝ (fun x' ↦ r x' y t * f (r x' y t)) x)
    (hhy : ∀ x y t : ℝ, (x, y, t) ∈ Ω → DifferentiableAt ℝ (fun y' ↦ r x y' t * f (r x y' t)) y)
    (hφx : ∀ x y t : ℝ, (x, y, t) ∈ Ω → DifferentiableAt ℝ (fun x' ↦ pdx φ x' y t) x)
    (hφy : ∀ x y t : ℝ, (x, y, t) ∈ Ω → DifferentiableAt ℝ (fun y' ↦ pdy φ x y' t) y) :
    ∀ x y t : ℝ, (x, y, t) ∈ Ω →
      pdt (fun x' y' t' ↦ conservationAntideriv f (r x' y' t')) x y t +
        pdx (fun x' y' t' ↦ (r x' y' t' * f (r x' y' t')) ^ 2 * pdx φ x' y' t') x y t +
        pdy (fun x' y' t' ↦ (r x' y' t' * f (r x' y' t')) ^ 2 * pdy φ x' y' t') x y t = 0 :=
  solvesCartesianPolarSystemOn_conservationLaw hsys
    (fun x y t _ ↦ hasDerivAt_conservationAntideriv hf (r x y t)) hrt hhx hhy hφx hφy

/-- Converse away from `h = 0`: the conservation law implies the second real-system equation. -/
theorem secondEq_of_conservationLaw_of_ne_zero {f H : ℝ → ℝ} {r φ : ℝ → ℝ → ℝ → ℝ}
    {x y t : ℝ} (hh_ne : r x y t * f (r x y t) ≠ 0)
    (hH : HasDerivAt H (r x y t * f (r x y t)) (r x y t))
    (hrt : DifferentiableAt ℝ (fun t' ↦ r x y t') t)
    (hhx : DifferentiableAt ℝ (fun x' ↦ r x' y t * f (r x' y t)) x)
    (hhy : DifferentiableAt ℝ (fun y' ↦ r x y' t * f (r x y' t)) y)
    (hφx : DifferentiableAt ℝ (fun x' ↦ pdx φ x' y t) x)
    (hφy : DifferentiableAt ℝ (fun y' ↦ pdy φ x y' t) y)
    (hcons : pdt (fun x' y' t' ↦ H (r x' y' t')) x y t +
        pdx (fun x' y' t' ↦ (r x' y' t' * f (r x' y' t')) ^ 2 * pdx φ x' y' t') x y t +
        pdy (fun x' y' t' ↦ (r x' y' t' * f (r x' y' t')) ^ 2 * pdy φ x' y' t') x y t = 0) :
    let h := fun x' y' t' ↦ r x' y' t' * f (r x' y' t')
    pdt r x y t + 2 * (pdx h x y t * pdx φ x y t + pdy h x y t * pdy φ x y t) +
      h x y t * laplacian2D φ x y t = 0 := by
  rw [conservationLaw_identity hH hrt hhx hhy hφx hφy, mul_eq_zero] at hcons
  exact hcons.resolve_left hh_ne

/-- Non-vacuity witness for the real amplitude-phase system and its conservation law. -/
theorem nonvacuity_cartesianPolarSystem_conservationLaw :
    ∃ (f g : ℝ → ℝ) (r φ : ℝ → ℝ → ℝ → ℝ),
      Continuous f ∧ (∀ x y t : ℝ, 0 < r x y t) ∧
        (∀ x y t : ℝ, r x y t * f (r x y t) ≠ 0) ∧
        SolvesNLSE2D f g (polarWave r φ) ∧ SolvesCartesianPolarSystem f g r φ ∧
        (∀ x y t : ℝ,
          pdt (fun x' y' t' ↦ conservationAntideriv f (r x' y' t')) x y t +
            pdx (fun x' y' t' ↦ (r x' y' t' * f (r x' y' t')) ^ 2 * pdx φ x' y' t') x y t +
            pdy (fun x' y' t' ↦
              (r x' y' t' * f (r x' y' t')) ^ 2 * pdy φ x' y' t') x y t = 0) := by
  let f : ℝ → ℝ := id; let g : ℝ → ℝ := fun _ ↦ 0
  let r : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 2; let φ : ℝ → ℝ → ℝ → ℝ := fun x y t ↦ x + y - 4 * t
  have hdx : pdx φ = fun _ _ _ ↦ 1 := by ext a b τ; simp [pdx_apply, φ]
  have hdy : pdy φ = fun _ _ _ ↦ 1 := by ext a b τ; simp [pdy_apply, φ]
  have hdt : pdt φ = fun _ _ _ ↦ -4 := by ext a b τ; simp [pdt_apply, φ]
  have hsys : SolvesCartesianPolarSystem f g r φ := by
    rw [solvesCartesianPolarSystem_iff]; dsimp only; intro x y t
    have hΔφ : laplacian2D φ x y t = 0 := by
      rw [laplacian2D_apply, hdx, hdy, pdx_const, pdy_const, add_zero]
    refine ⟨differentiableAt_const _,
      (differentiableAt_const (x + y)).sub (differentiableAt_id.const_mul 4),
      by dsimp only [r, f]; exact contDiffAt_const,
      by dsimp only [r, f]; exact contDiffAt_const,
      (contDiffAt_id.add contDiffAt_const).sub contDiffAt_const,
      (contDiffAt_const.add contDiffAt_id).sub contDiffAt_const, ?_, ?_⟩
    · rw [hdt, hdx, hdy]; simp [f, g, r]; norm_num
    · rw [hdx, hdy, hΔφ]; simp [f, r]
  have hnlse : SolvesNLSE2D f g (polarWave r φ) :=
    (solvesNLSE2D_polarWave_iff (f := f) (g := g) (r := r) (φ := φ)
      (fun _ _ _ ↦ by norm_num) (fun _ _ ↦ differentiable_const _)
      (fun x y ↦ (differentiable_const (x + y)).fun_sub (differentiable_id.const_mul 4))
      (fun _ _ ↦ (contDiff_id.add contDiff_const).sub contDiff_const)
      (fun _ _ ↦ (contDiff_const.add contDiff_id).sub contDiff_const)
      (fun _ _ ↦ by dsimp only [r]; exact contDiff_const)
      (fun _ _ ↦ by dsimp only [r]; exact contDiff_const)).2 hsys
  have hcons := solvesCartesianPolarSystemOn_conservationLaw_of_continuous continuous_id
    ((solvesCartesianPolarSystem_iff_on_univ f g r φ).1 hsys)
    (fun _ _ _ _ ↦ differentiableAt_const _)
    (fun _ _ _ _ ↦ by dsimp only [r]; exact differentiableAt_const _)
    (fun _ _ _ _ ↦ by dsimp only [r]; exact differentiableAt_const _)
    (fun _ _ _ _ ↦ by rw [hdx]; exact differentiableAt_const _)
    (fun _ _ _ _ ↦ by rw [hdy]; exact differentiableAt_const _)
  exact ⟨f, g, r, φ, continuous_id, fun _ _ _ ↦ by norm_num, fun _ _ _ ↦ by
    simp only [f, r, id_eq]; norm_num, hnlse, hsys, fun x y t ↦ hcons x y t (Set.mem_univ _)⟩

end ConservationLaw

end Papers.arxiv_2512_07382
