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
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Papers.arxiv_2512_07382.SymmetriesAndTransform
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Time-Dependent Separable, Functional-Separation, and Traveling-Wave Reductions

Formalization of Sections 3.5, 3.6, and 3.7 of Polyanin (`arXiv:2512.07382v2`) on
two-dimensional nonlinear Schrödinger equations with arbitrary dispersion `f` and potential `g`,
proved under the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Section 3.5 (`(eqq02)`–`(ad06)`): `quadPhase`, `SolvesQuadPhaseODEOn`,
  `quadPhase_solvesCartesianPolarSystemOn`, `quadPhase_solvesCartesianPolarSystemOn_iff`,
  `quadPhase_solvesNLSE2DOn`, `eqq03Star_solvesQuadPhaseODEOn`,
  `eqq03Star_solvesNLSE2DStandardOn`, `ad01_firstIntegrals`, `ad01_elimination`,
  `eqq04_solvesQuadPhaseODEOn`, `eqq04_solvesNLSE2DStandardOn`, `ad02_ad03_solvesQuadPhaseODE`,
  `ad05_firstIntegral`, `ad06_implicitQuadrature`.
- Section 3.6 (`(x02)`–`(x07)`): `funcSep_solvesCartesianPolarSystem_iff`,
  `x07_satisfies_x03_x05`, `x03_x05_iff_exists_x07`, `funcSep_x07_solvesNLSE2DStandard`.
- Section 3.7 (`(new10)`–`(new12)`): `SolvesTravelingWaveODEOn`,
  `travelingWave_solvesCartesianPolarSystemOn_iff`, `travelingWave_solvesNLSE2DOn_iff`,
  `travelingWave_firstIntegral_hasDerivAt`, `travelingWave_firstIntegral`,
  `travelingWave_firstIntegral_intervalIntegral`, `travelingWave_orderReduction_iff`,
  `travelingWave_eliminate_xi_iff`.
-/

public section

namespace Papers.arxiv_2512_07382

open Filter Topology

section Helpers

private lemma hasDerivAt_affine_var (a b x : ℝ) : HasDerivAt (fun t ↦ a * t + b) a x := by
  simpa using ((hasDerivAt_id x).const_mul a).add_const b

private lemma deriv_affine_var (a b x : ℝ) : deriv (fun t ↦ a * t + b) x = a :=
  (hasDerivAt_affine_var a b x).deriv

private lemma hasDerivAt_quad1D (a b c x : ℝ) :
    HasDerivAt (fun s ↦ a * s ^ 2 + b * s + c) (2 * a * x + b) x := by
  have h := (((hasDerivAt_id x).fun_pow 2).const_mul a).fun_add
    ((hasDerivAt_id x).const_mul b) |>.add_const c
  refine h.congr_deriv ?_
  simp; ring

private lemma contDiff_quad1D (a b c : ℝ) :
    ContDiff ℝ 2 (fun s : ℝ ↦ a * s ^ 2 + b * s + c) :=
  ((contDiff_const.mul (contDiff_id.pow 2)).add (contDiff_const.mul contDiff_id)).add
    contDiff_const

private lemma contDiffAt_comp_affine {q : ℝ → ℝ} {a b x z : ℝ} (hz : a * x + b = z)
    (hq : ContDiffAt ℝ 2 q z) :
    ContDiffAt ℝ 2 (fun s ↦ q (a * s + b)) x :=
  (hz ▸ hq).comp x ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const)

private lemma differentiableAt_comp_affine {q : ℝ → ℝ} {a b x z : ℝ} (hz : a * x + b = z)
    (hq : DifferentiableAt ℝ q z) :
    DifferentiableAt ℝ (fun s ↦ q (a * s + b)) x :=
  ((hz ▸ hq).hasDerivAt.comp x (hasDerivAt_affine_var a b x)).differentiableAt

private lemma deriv_comp_affine {q : ℝ → ℝ} {a b x z : ℝ} (hz : a * x + b = z)
    (hq : DifferentiableAt ℝ q z) :
    deriv (fun s ↦ q (a * s + b)) x = a * deriv q z := by
  subst hz
  have hd : HasDerivAt (fun s ↦ q (a * s + b)) (deriv q (a * x + b) * a) x := by
    simpa [Function.comp_def] using hq.hasDerivAt.comp x (hasDerivAt_affine_var a b x)
  rw [hd.deriv]; ring

private lemma deriv_comp_affine_sq {q : ℝ → ℝ} {a b x z : ℝ} (hz : a * x + b = z)
    (hq : ContDiffAt ℝ 2 q z) :
    deriv (fun s ↦ deriv (fun s' ↦ q (a * s' + b)) s) x =
      a ^ 2 * deriv (deriv q) z := by
  subst hz
  by_cases ha : a = 0
  · subst ha; simp
  · have hq1 : ∀ᶠ y in nhds (a * x + b), DifferentiableAt ℝ q y := by
      obtain ⟨s, hs_nhds, hs⟩ := (hq.of_le le_rfl).contDiffOn (m := 2) le_rfl (by simp)
      rcases mem_nhds_iff.1 hs_nhds with ⟨v, hv_sub, hv_open, hv_mem⟩
      filter_upwards [hv_open.mem_nhds hv_mem] with y hy
      exact ((hs.mono hv_sub y hy).contDiffAt (hv_open.mem_nhds hy)).differentiableAt
        two_ne_zero
    have hcont : ContinuousAt (fun s ↦ a * s + b) x :=
      ((continuous_const.mul continuous_id).add continuous_const).continuousAt
    have hev : (fun s ↦ deriv (fun s' ↦ q (a * s' + b)) s) =ᶠ[nhds x]
        fun s ↦ a * deriv q (a * s + b) := by
      filter_upwards [hcont.preimage_mem_nhds hq1] with s hs
      exact deriv_comp_affine rfl hs
    have hdq : DifferentiableAt ℝ (deriv q) (a * x + b) :=
      ((hq.fderiv_right (by norm_num)).differentiableAt one_ne_zero).clm_apply
        (differentiableAt_const _)
    have houter : HasDerivAt (fun s ↦ a * deriv q (a * s + b))
        (a * (deriv (deriv q) (a * x + b) * a)) x := by
      simpa [Function.comp_def] using
        (hdq.hasDerivAt.comp x (hasDerivAt_affine_var a b x)).const_mul a
    rw [hev.deriv_eq, houter.deriv]; ring

private lemma const_of_hasDerivAt_zero {I : Set ℝ} {φ : ℝ → ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (hφ : ∀ t ∈ I, HasDerivAt φ 0 t) :
    ∃ C : ℝ, ∀ t ∈ I, φ t = C := by
  by_cases hne : I.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hne
    refine ⟨φ t₀, fun t ht ↦ hI_open.is_const_of_deriv_eq_zero hI_conn
      (fun y hy ↦ (hφ y hy).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ (hφ y hy).deriv) ht ht₀⟩
  · exact ⟨0, fun t ht ↦ False.elim (hne ⟨t, ht⟩)⟩

private lemma hasDerivAt_integral_on {φ : ℝ → ℝ} {T : Set ℝ} {t₀ t : ℝ}
    (hT_open : IsOpen T) (hT_conv : Convex ℝ T) (ht₀ : t₀ ∈ T) (ht : t ∈ T)
    (hφ : ContinuousOn φ T) :
    HasDerivAt (fun s ↦ ∫ u in t₀..s, φ u) (φ t) t :=
  intervalIntegral.integral_hasDerivAt_right
    (hφ.mono (hT_conv.ordConnected.uIcc_subset ht₀ ht)).intervalIntegrable
    (hφ.stronglyMeasurableAtFilter hT_open t ht)
    (hφ.continuousAt (hT_open.mem_nhds ht))

private lemma hasDerivAt_const_div_affine {C k c t : ℝ} (ht : t + c ≠ 0) (hk : k ≠ 0) :
    HasDerivAt (fun s ↦ C / (k * (s + c))) (-C / (k * (t + c) ^ 2)) t := by
  have h := (((hasDerivAt_id' t).add_const c).const_mul k).fun_inv
    (mul_ne_zero hk ht) |>.const_mul C
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
    simp [div_eq_mul_inv])).congr_deriv ?_
  field_simp [ht, hk]

private lemma differentiableAt_const_div_affine (C k c : ℝ) {t : ℝ}
    (ht : t + c ≠ 0) (hk : k ≠ 0) :
    DifferentiableAt ℝ (fun s ↦ C / (k * (s + c))) t :=
  (hasDerivAt_const_div_affine ht hk).differentiableAt

private lemma ad02_first_five_odes {f : ℝ → ℝ} {r φ : ℝ → ℝ} {A B C₂ C₃ C₄ t : ℝ}
    (hA : A ^ 2 = C₂ - 4 * C₂ ^ 2) (hB : B = 1 / 4 - C₂)
    (hφ : HasDerivAt φ (-φ t ^ 2 * f (r t)) t) :
    let a₁₁ := fun s ↦ C₂ * φ s
    let a₁₂ := fun s ↦ A * φ s
    let a₂₂ := fun s ↦ B * φ s
    let b₁ := fun s ↦ 2 * A * C₃ * φ s + A * C₄
    let b₂ := fun s ↦ (1 - 4 * C₂) * C₃ * φ s - 2 * C₂ * C₄
    deriv a₁₁ t = -(4 * a₁₁ t ^ 2 + a₁₂ t ^ 2) * f (r t) ∧
    deriv a₁₂ t = -4 * a₁₂ t * (a₁₁ t + a₂₂ t) * f (r t) ∧
    deriv a₂₂ t = -(4 * a₂₂ t ^ 2 + a₁₂ t ^ 2) * f (r t) ∧
    deriv b₁ t = -2 * (2 * a₁₁ t * b₁ t + a₁₂ t * b₂ t) * f (r t) ∧
    deriv b₂ t = -2 * (2 * a₂₂ t * b₂ t + a₁₂ t * b₁ t) * f (r t) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [(hφ.const_mul C₂).deriv, mul_pow, mul_pow, hA]; ring
  · rw [(hφ.const_mul A).deriv, hB]; ring
  · rw [(hφ.const_mul B).deriv, mul_pow, mul_pow, hA, hB]; ring
  · rw [((hφ.const_mul (2 * A * C₃)).add_const (A * C₄)).deriv]; ring
  · rw [((hφ.const_mul ((1 - 4 * C₂) * C₃)).sub_const (2 * C₂ * C₄)).deriv, hB,
      show A * φ t * (2 * A * C₃ * φ t + A * C₄) = A ^ 2 * φ t * (2 * C₃ * φ t + C₄) by ring,
      hA]; ring

end Helpers

section Section34QuadPhase

/-- Quadratic spatial phase `(eqq02)`:
`φ(x, y, t) = a₁₁(t) x² + a₁₂(t) x y + a₂₂(t) y² + b₁(t) x + b₂(t) y + c(t)`. -/
noncomputable def quadPhase (a₁₁ a₁₂ a₂₂ b₁ b₂ c : ℝ → ℝ) (x y t : ℝ) : ℝ :=
  a₁₁ t * x ^ 2 + a₁₂ t * x * y + a₂₂ t * y ^ 2 + b₁ t * x + b₂ t * y + c t

theorem quadPhase_def :
    quadPhase = fun a₁₁ a₁₂ a₂₂ b₁ b₂ c x y t ↦
      a₁₁ t * x ^ 2 + a₁₂ t * x * y + a₂₂ t * y ^ 2 + b₁ t * x + b₂ t * y + c t := by
  unfold quadPhase; rfl

@[simp]
theorem quadPhase_apply (a₁₁ a₁₂ a₂₂ b₁ b₂ c : ℝ → ℝ) (x y t : ℝ) :
    quadPhase a₁₁ a₁₂ a₂₂ b₁ b₂ c x y t =
      a₁₁ t * x ^ 2 + a₁₂ t * x * y + a₂₂ t * y ^ 2 + b₁ t * x + b₂ t * y + c t := by
  unfold quadPhase; rfl

/-- First `x`-partial derivative of `quadPhase`. -/
theorem pdx_quadPhase (a₁₁ a₁₂ a₂₂ b₁ b₂ c : ℝ → ℝ) (x y t : ℝ) :
    pdx (quadPhase a₁₁ a₁₂ a₂₂ b₁ b₂ c) x y t = 2 * a₁₁ t * x + a₁₂ t * y + b₁ t := by
  rw [pdx_apply]
  have hfn : (fun x' ↦ quadPhase a₁₁ a₁₂ a₂₂ b₁ b₂ c x' y t) =
      fun x' ↦ a₁₁ t * x' ^ 2 + (a₁₂ t * y + b₁ t) * x' +
        (a₂₂ t * y ^ 2 + b₂ t * y + c t) := by
    ext x'; simp only [quadPhase_apply]; ring
  rw [hfn, (hasDerivAt_quad1D (a₁₁ t) (a₁₂ t * y + b₁ t) _ x).deriv]; ring

/-- First `y`-partial derivative of `quadPhase`. -/
theorem pdy_quadPhase (a₁₁ a₁₂ a₂₂ b₁ b₂ c : ℝ → ℝ) (x y t : ℝ) :
    pdy (quadPhase a₁₁ a₁₂ a₂₂ b₁ b₂ c) x y t = a₁₂ t * x + 2 * a₂₂ t * y + b₂ t := by
  rw [pdy_apply]
  have hfn : (fun y' ↦ quadPhase a₁₁ a₁₂ a₂₂ b₁ b₂ c x y' t) =
      fun y' ↦ a₂₂ t * y' ^ 2 + (a₁₂ t * x + b₂ t) * y' +
        (a₁₁ t * x ^ 2 + b₁ t * x + c t) := by
    ext y'; simp only [quadPhase_apply]; ring
  rw [hfn, (hasDerivAt_quad1D (a₂₂ t) (a₁₂ t * x + b₂ t) _ y).deriv]; ring

/-- Spatial Laplacian of `quadPhase`: `Δφ = 2 (a₁₁(t) + a₂₂(t))`. -/
theorem laplacian2D_quadPhase (a₁₁ a₁₂ a₂₂ b₁ b₂ c : ℝ → ℝ) (x y t : ℝ) :
    laplacian2D (quadPhase a₁₁ a₁₂ a₂₂ b₁ b₂ c) x y t = 2 * (a₁₁ t + a₂₂ t) := by
  rw [laplacian2D_apply, pdx_apply, pdy_apply]
  have hx : (fun x' ↦ pdx (quadPhase a₁₁ a₁₂ a₂₂ b₁ b₂ c) x' y t) =
      fun x' ↦ (2 * a₁₁ t) * x' + (a₁₂ t * y + b₁ t) := by
    ext x'; rw [pdx_quadPhase]; ring
  have hy : (fun y' ↦ pdy (quadPhase a₁₁ a₁₂ a₂₂ b₁ b₂ c) x y' t) =
      fun y' ↦ (2 * a₂₂ t) * y' + (a₁₂ t * x + b₂ t) := by
    ext y'; rw [pdy_quadPhase]; ring
  rw [hx, hy, deriv_affine_var, deriv_affine_var]; ring

/-- Time derivative of `quadPhase` when all six coefficient functions are differentiable. -/
theorem pdt_quadPhase {a₁₁ a₁₂ a₂₂ b₁ b₂ c : ℝ → ℝ} {x y t : ℝ}
    (ha₁₁ : DifferentiableAt ℝ a₁₁ t) (ha₁₂ : DifferentiableAt ℝ a₁₂ t)
    (ha₂₂ : DifferentiableAt ℝ a₂₂ t) (hb₁ : DifferentiableAt ℝ b₁ t)
    (hb₂ : DifferentiableAt ℝ b₂ t) (hc : DifferentiableAt ℝ c t) :
    pdt (quadPhase a₁₁ a₁₂ a₂₂ b₁ b₂ c) x y t =
      deriv a₁₁ t * x ^ 2 + deriv a₁₂ t * x * y + deriv a₂₂ t * y ^ 2 +
        deriv b₁ t * x + deriv b₂ t * y + deriv c t := by
  rw [pdt_apply]
  have h1 : HasDerivAt (fun t' ↦ a₁₁ t' * x ^ 2) (deriv a₁₁ t * x ^ 2) t :=
    ha₁₁.hasDerivAt.mul_const _
  have h2 : HasDerivAt (fun t' ↦ a₁₂ t' * x * y) (deriv a₁₂ t * x * y) t := by
    simpa [mul_assoc] using (ha₁₂.hasDerivAt.mul_const (x * y))
  have h3 : HasDerivAt (fun t' ↦ a₂₂ t' * y ^ 2) (deriv a₂₂ t * y ^ 2) t :=
    ha₂₂.hasDerivAt.mul_const _
  have h4 : HasDerivAt (fun t' ↦ b₁ t' * x) (deriv b₁ t * x) t :=
    hb₁.hasDerivAt.mul_const _
  have h5 : HasDerivAt (fun t' ↦ b₂ t' * y) (deriv b₂ t * y) t :=
    hb₂.hasDerivAt.mul_const _
  have hsum := (((((h1.fun_add h2).fun_add h3).fun_add h4).fun_add h5).fun_add hc.hasDerivAt)
  simpa only [quadPhase_apply] using hsum.deriv

/-- Nonlinear ODE system `(eqq03)` on `T ⊆ ℝ` for the quadratic-phase ansatz `(eqq02)`. -/
def SolvesQuadPhaseODEOn (f g : ℝ → ℝ) (T : Set ℝ)
    (r a₁₁ a₁₂ a₂₂ b₁ b₂ c : ℝ → ℝ) : Prop :=
  ∀ t ∈ T,
    DifferentiableAt ℝ r t ∧ DifferentiableAt ℝ a₁₁ t ∧ DifferentiableAt ℝ a₁₂ t ∧
    DifferentiableAt ℝ a₂₂ t ∧ DifferentiableAt ℝ b₁ t ∧ DifferentiableAt ℝ b₂ t ∧
    DifferentiableAt ℝ c t ∧
    deriv a₁₁ t = -(4 * a₁₁ t ^ 2 + a₁₂ t ^ 2) * f (r t) ∧
    deriv a₁₂ t = -4 * a₁₂ t * (a₁₁ t + a₂₂ t) * f (r t) ∧
    deriv a₂₂ t = -(4 * a₂₂ t ^ 2 + a₁₂ t ^ 2) * f (r t) ∧
    deriv b₁ t = -2 * (2 * a₁₁ t * b₁ t + a₁₂ t * b₂ t) * f (r t) ∧
    deriv b₂ t = -2 * (2 * a₂₂ t * b₂ t + a₁₂ t * b₁ t) * f (r t) ∧
    deriv c t = -(b₁ t ^ 2 + b₂ t ^ 2) * f (r t) + g (r t) ∧
    deriv r t = -2 * (a₁₁ t + a₂₂ t) * r t * f (r t)

theorem solvesQuadPhaseODEOn_iff (f g : ℝ → ℝ) (T : Set ℝ)
    (r a₁₁ a₁₂ a₂₂ b₁ b₂ c : ℝ → ℝ) :
    SolvesQuadPhaseODEOn f g T r a₁₁ a₁₂ a₂₂ b₁ b₂ c ↔
      ∀ t ∈ T,
        DifferentiableAt ℝ r t ∧ DifferentiableAt ℝ a₁₁ t ∧ DifferentiableAt ℝ a₁₂ t ∧
        DifferentiableAt ℝ a₂₂ t ∧ DifferentiableAt ℝ b₁ t ∧ DifferentiableAt ℝ b₂ t ∧
        DifferentiableAt ℝ c t ∧
        deriv a₁₁ t = -(4 * a₁₁ t ^ 2 + a₁₂ t ^ 2) * f (r t) ∧
        deriv a₁₂ t = -4 * a₁₂ t * (a₁₁ t + a₂₂ t) * f (r t) ∧
        deriv a₂₂ t = -(4 * a₂₂ t ^ 2 + a₁₂ t ^ 2) * f (r t) ∧
        deriv b₁ t = -2 * (2 * a₁₁ t * b₁ t + a₁₂ t * b₂ t) * f (r t) ∧
        deriv b₂ t = -2 * (2 * a₂₂ t * b₂ t + a₁₂ t * b₁ t) * f (r t) ∧
        deriv c t = -(b₁ t ^ 2 + b₂ t ^ 2) * f (r t) + g (r t) ∧
        deriv r t = -2 * (a₁₁ t + a₂₂ t) * r t * f (r t) := by
  unfold SolvesQuadPhaseODEOn; rfl

private lemma quadPhase_pde_identities {f g : ℝ → ℝ}
    {r a₁₁ a₁₂ a₂₂ b₁ b₂ c : ℝ → ℝ} {x y t : ℝ}
    (ha₁₁ : DifferentiableAt ℝ a₁₁ t) (ha₁₂ : DifferentiableAt ℝ a₁₂ t)
    (ha₂₂ : DifferentiableAt ℝ a₂₂ t) (hb₁ : DifferentiableAt ℝ b₁ t)
    (hb₂ : DifferentiableAt ℝ b₂ t) (hc : DifferentiableAt ℝ c t) :
    let φ := quadPhase a₁₁ a₁₂ a₂₂ b₁ b₂ c
    let h := fun (_ _ t' : ℝ) ↦ r t' * f (r t')
    (-r t * pdt φ x y t + laplacian2D h x y t -
        h x y t * (pdx φ x y t ^ 2 + pdy φ x y t ^ 2) + r t * g (r t) =
      -r t * (
        (deriv a₁₁ t + (4 * a₁₁ t ^ 2 + a₁₂ t ^ 2) * f (r t)) * x ^ 2 +
        (deriv a₁₂ t + 4 * a₁₂ t * (a₁₁ t + a₂₂ t) * f (r t)) * x * y +
        (deriv a₂₂ t + (4 * a₂₂ t ^ 2 + a₁₂ t ^ 2) * f (r t)) * y ^ 2 +
        (deriv b₁ t + 2 * (2 * a₁₁ t * b₁ t + a₁₂ t * b₂ t) * f (r t)) * x +
        (deriv b₂ t + 2 * (2 * a₂₂ t * b₂ t + a₁₂ t * b₁ t) * f (r t)) * y +
        (deriv c t + (b₁ t ^ 2 + b₂ t ^ 2) * f (r t) - g (r t)))) ∧
    (pdt (fun _ _ t' ↦ r t') x y t + 2 * (pdx h x y t * pdx φ x y t +
        pdy h x y t * pdy φ x y t) + h x y t * laplacian2D φ x y t =
      deriv r t + 2 * (a₁₁ t + a₂₂ t) * r t * f (r t)) := by
  dsimp only
  have hdx : pdx (fun (_ _ t' : ℝ) ↦ r t' * f (r t')) x y t = 0 := by simp [pdx_apply]
  have hdy : pdy (fun (_ _ t' : ℝ) ↦ r t' * f (r t')) x y t = 0 := by simp [pdy_apply]
  have hlap : laplacian2D (fun (_ _ t' : ℝ) ↦ r t' * f (r t')) x y t = 0 := by
    simp [laplacian2D_apply]
  rw [pdt_quadPhase ha₁₁ ha₁₂ ha₂₂ hb₁ hb₂ hc, pdx_quadPhase, pdy_quadPhase,
    laplacian2D_quadPhase, hdx, hdy, hlap, pdt_only_t]
  constructor <;> ring

/-- Forward reduction `(eqq03) → (eq04)`: any differentiable solution of `(eqq03)` on `T`
gives a solution of `SolvesCartesianPolarSystemOn` on `{p | p.2.2 ∈ T}`. -/
theorem quadPhase_solvesCartesianPolarSystemOn {f g : ℝ → ℝ} {T : Set ℝ}
    {r a₁₁ a₁₂ a₂₂ b₁ b₂ c : ℝ → ℝ}
    (hr : ∀ t ∈ T, DifferentiableAt ℝ r t)
    (ha₁₁ : ∀ t ∈ T, DifferentiableAt ℝ a₁₁ t) (ha₁₂ : ∀ t ∈ T, DifferentiableAt ℝ a₁₂ t)
    (ha₂₂ : ∀ t ∈ T, DifferentiableAt ℝ a₂₂ t) (hb₁ : ∀ t ∈ T, DifferentiableAt ℝ b₁ t)
    (hb₂ : ∀ t ∈ T, DifferentiableAt ℝ b₂ t) (hc : ∀ t ∈ T, DifferentiableAt ℝ c t)
    (hode : SolvesQuadPhaseODEOn f g T r a₁₁ a₁₂ a₂₂ b₁ b₂ c) :
    SolvesCartesianPolarSystemOn f g {p : ℝ × ℝ × ℝ | p.2.2 ∈ T}
      (fun _ _ t ↦ r t) (quadPhase a₁₁ a₁₂ a₂₂ b₁ b₂ c) := by
  rw [solvesCartesianPolarSystemOn_iff]; dsimp only
  rw [solvesQuadPhaseODEOn_iff] at hode
  intro x y t ht
  obtain ⟨_, _, _, _, _, _, _, e1, e2, e3, e4, e5, e6, e7⟩ := hode t ht
  obtain ⟨id1, id2⟩ := quadPhase_pde_identities (f := f) (g := g) (r := r)
    (ha₁₁ t ht) (ha₁₂ t ht) (ha₂₂ t ht) (hb₁ t ht) (hb₂ t ht) (hc t ht) (x := x) (y := y)
  dsimp only at id1 id2 ⊢
  refine ⟨hr t ht, ?_, contDiffAt_const, contDiffAt_const, ?_, ?_, ?_, ?_⟩
  · have hd := (((((ha₁₁ t ht).mul_const (x ^ 2)).fun_add
      ((ha₁₂ t ht).mul_const (x * y))).fun_add ((ha₂₂ t ht).mul_const (y ^ 2))).fun_add
      ((hb₁ t ht).mul_const x)).fun_add ((hb₂ t ht).mul_const y) |>.fun_add (hc t ht)
    exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t' ↦ by
      simp only [quadPhase_apply]; ring)
  · exact (contDiff_quad1D (a₁₁ t) (a₁₂ t * y + b₁ t)
      (a₂₂ t * y ^ 2 + b₂ t * y + c t)).contDiffAt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x' ↦ by simp only [quadPhase_apply]; ring)
  · exact (contDiff_quad1D (a₂₂ t) (a₁₂ t * x + b₂ t)
      (a₁₁ t * x ^ 2 + b₁ t * x + c t)).contDiffAt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y' ↦ by simp only [quadPhase_apply]; ring)
  · rw [id1, e1, e2, e3, e4, e5, e6]; ring
  · rw [id2, e7]; ring

/-- Equivalence `(eq04) ↔ (eqq03)` for the quadratic-phase ansatz `(eqq02)` when `r t ≠ 0`
on `T`. -/
theorem quadPhase_solvesCartesianPolarSystemOn_iff {f g : ℝ → ℝ} {T : Set ℝ}
    {r a₁₁ a₁₂ a₂₂ b₁ b₂ c : ℝ → ℝ} (hr_ne : ∀ t ∈ T, r t ≠ 0)
    (hr : ∀ t ∈ T, DifferentiableAt ℝ r t)
    (ha₁₁ : ∀ t ∈ T, DifferentiableAt ℝ a₁₁ t) (ha₁₂ : ∀ t ∈ T, DifferentiableAt ℝ a₁₂ t)
    (ha₂₂ : ∀ t ∈ T, DifferentiableAt ℝ a₂₂ t) (hb₁ : ∀ t ∈ T, DifferentiableAt ℝ b₁ t)
    (hb₂ : ∀ t ∈ T, DifferentiableAt ℝ b₂ t) (hc : ∀ t ∈ T, DifferentiableAt ℝ c t) :
    SolvesCartesianPolarSystemOn f g {p : ℝ × ℝ × ℝ | p.2.2 ∈ T}
        (fun _ _ t ↦ r t) (quadPhase a₁₁ a₁₂ a₂₂ b₁ b₂ c) ↔
      SolvesQuadPhaseODEOn f g T r a₁₁ a₁₂ a₂₂ b₁ b₂ c := by
  refine ⟨fun hsys ↦ ?_,
    quadPhase_solvesCartesianPolarSystemOn hr ha₁₁ ha₁₂ ha₂₂ hb₁ hb₂ hc⟩
  rw [solvesCartesianPolarSystemOn_iff] at hsys; dsimp only at hsys
  rw [solvesQuadPhaseODEOn_iff]
  intro t ht
  have hP : ∀ x y : ℝ,
      (deriv a₁₁ t + (4 * a₁₁ t ^ 2 + a₁₂ t ^ 2) * f (r t)) * x ^ 2 +
      (deriv a₁₂ t + 4 * a₁₂ t * (a₁₁ t + a₂₂ t) * f (r t)) * x * y +
      (deriv a₂₂ t + (4 * a₂₂ t ^ 2 + a₁₂ t ^ 2) * f (r t)) * y ^ 2 +
      (deriv b₁ t + 2 * (2 * a₁₁ t * b₁ t + a₁₂ t * b₂ t) * f (r t)) * x +
      (deriv b₂ t + 2 * (2 * a₂₂ t * b₂ t + a₁₂ t * b₁ t) * f (r t)) * y +
      (deriv c t + (b₁ t ^ 2 + b₂ t ^ 2) * f (r t) - g (r t)) = 0 := fun x y ↦ by
    obtain ⟨id1, _⟩ := quadPhase_pde_identities (f := f) (g := g) (r := r)
      (ha₁₁ t ht) (ha₁₂ t ht) (ha₂₂ t ht) (hb₁ t ht) (hb₂ t ht) (hc t ht) (x := x) (y := y)
    have hpde := (hsys x y t ht).2.2.2.2.2.2.1
    dsimp only at id1 hpde
    rw [hpde] at id1
    exact (mul_eq_zero.mp id1.symm).resolve_left (neg_ne_zero.mpr (hr_ne t ht))
  have h00 := hP 0 0; have h10 := hP 1 0; have hm10 := hP (-1) 0
  have h01 := hP 0 1; have h0m1 := hP 0 (-1); have h11 := hP 1 1
  have h2 := (hsys 0 0 t ht).2.2.2.2.2.2.2
  obtain ⟨_, id2⟩ := quadPhase_pde_identities (f := f) (g := g) (r := r)
    (ha₁₁ t ht) (ha₁₂ t ht) (ha₂₂ t ht) (hb₁ t ht) (hb₂ t ht) (hc t ht) (x := 0) (y := 0)
  dsimp only at id2 h2
  rw [h2] at id2
  refine ⟨hr t ht, ha₁₁ t ht, ha₁₂ t ht, ha₂₂ t ht, hb₁ t ht, hb₂ t ht, hc t ht,
    by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith⟩

/-- Complex NLSE `(eq00b)` solution from a nonnegative solution of `(eqq03)` on open `T`. -/
theorem quadPhase_solvesNLSE2DOn {f g : ℝ → ℝ} {T : Set ℝ}
    {r a₁₁ a₁₂ a₂₂ b₁ b₂ c : ℝ → ℝ} (hT : IsOpen T) (hr_nonneg : ∀ t ∈ T, 0 ≤ r t)
    (hr : ∀ t ∈ T, DifferentiableAt ℝ r t)
    (ha₁₁ : ∀ t ∈ T, DifferentiableAt ℝ a₁₁ t) (ha₁₂ : ∀ t ∈ T, DifferentiableAt ℝ a₁₂ t)
    (ha₂₂ : ∀ t ∈ T, DifferentiableAt ℝ a₂₂ t) (hb₁ : ∀ t ∈ T, DifferentiableAt ℝ b₁ t)
    (hb₂ : ∀ t ∈ T, DifferentiableAt ℝ b₂ t) (hc : ∀ t ∈ T, DifferentiableAt ℝ c t)
    (hode : SolvesQuadPhaseODEOn f g T r a₁₁ a₁₂ a₂₂ b₁ b₂ c) :
    SolvesNLSE2DOn f g {p : ℝ × ℝ × ℝ | p.2.2 ∈ T}
      (polarWave (fun _ _ t ↦ r t) (quadPhase a₁₁ a₁₂ a₂₂ b₁ b₂ c)) := by
  have hΩ : IsOpen {p : ℝ × ℝ × ℝ | p.2.2 ∈ T} :=
    hT.preimage (continuous_snd.comp continuous_snd)
  refine (solvesNLSE2DOn_polarWave_iff hΩ (fun _ _ t ht ↦ hr_nonneg t ht)
    (fun _ _ t ht ↦ hr t ht) ?_ ?_ ?_ ?_ ?_).mpr
    (quadPhase_solvesCartesianPolarSystemOn hr ha₁₁ ha₁₂ ha₂₂ hb₁ hb₂ hc hode)
  · intro x y t ht
    have hd := (((((ha₁₁ t ht).mul_const (x ^ 2)).fun_add
      ((ha₁₂ t ht).mul_const (x * y))).fun_add ((ha₂₂ t ht).mul_const (y ^ 2))).fun_add
      ((hb₁ t ht).mul_const x)).fun_add ((hb₂ t ht).mul_const y) |>.fun_add (hc t ht)
    exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t' ↦ by
      simp only [quadPhase_apply]; ring)
  · intro x y t _
    refine (contDiff_quad1D (a₁₁ t) (a₁₂ t * y + b₁ t)
      (a₂₂ t * y ^ 2 + b₂ t * y + c t)).contDiffAt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x' ↦ by simp only [quadPhase_apply]; ring)
  · intro x y t _
    refine (contDiff_quad1D (a₂₂ t) (a₁₂ t * x + b₂ t)
      (a₁₁ t * x ^ 2 + b₁ t * x + c t)).contDiffAt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y' ↦ by simp only [quadPhase_apply]; ring)
  · intro x y t _; exact contDiffAt_const
  · intro x y t _; exact contDiffAt_const

private lemma eqq03Star_domain_props (C₁ C₂ : ℝ) :
    IsOpen ({t : ℝ | 0 < t + C₁ ∧ 0 < t + C₂} : Set ℝ) ∧
    Convex ℝ ({t : ℝ | 0 < t + C₁ ∧ 0 < t + C₂} : Set ℝ) := by
  refine ⟨(isOpen_lt continuous_const (continuous_id.add continuous_const)).inter
    (isOpen_lt continuous_const (continuous_id.add continuous_const)), ?_⟩
  rw [show ({t : ℝ | 0 < t + C₁ ∧ 0 < t + C₂} : Set ℝ) = Set.Ioi (-C₁) ∩ Set.Ioi (-C₂) from by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ioi]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith]
  exact (convex_Ioi (-C₁)).inter (convex_Ioi (-C₂))

private lemma eqq03Star_g_cont {g : ℝ → ℝ} (hg : Continuous g) (C₁ C₂ C₅ : ℝ) :
    ContinuousOn (fun s ↦ g (C₅ / Real.sqrt ((s + C₁) * (s + C₂))))
      {t : ℝ | 0 < t + C₁ ∧ 0 < t + C₂} :=
  hg.comp_continuousOn fun _ ht ↦
    (continuousAt_const.div
      (((continuousAt_id.add continuousAt_const).mul
        (continuousAt_id.add continuousAt_const)).sqrt)
      (Real.sqrt_pos.mpr (mul_pos ht.1 ht.2)).ne').continuousWithinAt

/-- Item `1°` `(eqq03*)`: explicit 6-parameter solution of `(eqq03)` with `a₁₂ = 0` and
`f ≡ 1` on `T = {t | 0 < t + C₁ ∧ 0 < t + C₂}`. -/
theorem eqq03Star_solvesQuadPhaseODEOn {g : ℝ → ℝ} (hg : Continuous g)
    (C₁ C₂ C₃ C₄ C₅ C₆ t₀ : ℝ)
    (ht₀ : t₀ ∈ ({t : ℝ | 0 < t + C₁ ∧ 0 < t + C₂} : Set ℝ)) :
    let T : Set ℝ := {t : ℝ | 0 < t + C₁ ∧ 0 < t + C₂}
    let a₁₁ : ℝ → ℝ := fun t ↦ 1 / (4 * (t + C₁))
    let a₁₂ : ℝ → ℝ := fun _ ↦ 0
    let a₂₂ : ℝ → ℝ := fun t ↦ 1 / (4 * (t + C₂))
    let b₁ : ℝ → ℝ := fun t ↦ C₃ / (2 * (t + C₁))
    let b₂ : ℝ → ℝ := fun t ↦ C₄ / (2 * (t + C₂))
    let r : ℝ → ℝ := fun t ↦ C₅ / Real.sqrt ((t + C₁) * (t + C₂))
    let c : ℝ → ℝ := fun t ↦
      C₃ ^ 2 / (4 * (t + C₁)) + C₄ ^ 2 / (4 * (t + C₂)) +
        (∫ s in t₀..t, g (r s)) + C₆
    SolvesQuadPhaseODEOn (fun _ ↦ 1) g T r a₁₁ a₁₂ a₂₂ b₁ b₂ c := by
  intro T a₁₁ a₁₂ a₂₂ b₁ b₂ r c
  obtain ⟨hT_open, hT_conv⟩ := eqq03Star_domain_props C₁ C₂
  have hgr_cont := eqq03Star_g_cont hg C₁ C₂ C₅
  rw [solvesQuadPhaseODEOn_iff]
  intro t ht
  have hu1 : 0 < t + C₁ := ht.1; have hu2 : 0 < t + C₂ := ht.2
  have ha11 := hasDerivAt_const_div_affine (C := 1) hu1.ne' four_ne_zero
  have ha22 := hasDerivAt_const_div_affine (C := 1) hu2.ne' four_ne_zero
  have hb1 := hasDerivAt_const_div_affine (C := C₃) hu1.ne' two_ne_zero
  have hb2 := hasDerivAt_const_div_affine (C := C₄) hu2.ne' two_ne_zero
  have hc1 := hasDerivAt_const_div_affine (C := C₃ ^ 2) hu1.ne' four_ne_zero
  have hc2 := hasDerivAt_const_div_affine (C := C₄ ^ 2) hu2.ne' four_ne_zero
  have hcint := hasDerivAt_integral_on hT_open hT_conv ht₀ ht hgr_cont
  have hc : HasDerivAt c (-(C₃ ^ 2 / (4 * (t + C₁) ^ 2)) +
      (-(C₄ ^ 2 / (4 * (t + C₂) ^ 2))) + g (r t)) t := by
    simpa [c, neg_div] using ((hc1.fun_add hc2).fun_add hcint).add_const C₆
  have hprod : HasDerivAt (fun s ↦ (s + C₁) * (s + C₂)) ((t + C₂) + (t + C₁)) t := by
    simpa using ((hasDerivAt_id t).add_const C₁).fun_mul ((hasDerivAt_id t).add_const C₂)
  have hsq : HasDerivAt (fun s ↦ Real.sqrt ((s + C₁) * (s + C₂)))
      (((t + C₂) + (t + C₁)) / (2 * Real.sqrt ((t + C₁) * (t + C₂)))) t :=
    (hprod.sqrt (mul_pos hu1 hu2).ne').congr_deriv (by ring)
  have hsqrt_ne : Real.sqrt ((t + C₁) * (t + C₂)) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hu1 hu2)).ne'
  have hr_deriv : HasDerivAt r (-2 * (a₁₁ t + a₂₂ t) * r t * 1) t := by
    have hinv := (hsq.fun_inv hsqrt_ne).const_mul C₅
    refine hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
      simp [r, div_eq_mul_inv]) |>.congr_deriv ?_
    dsimp only [a₁₁, a₂₂, r]
    rw [show Real.sqrt ((t + C₁) * (t + C₂)) ^ 2 = (t + C₁) * (t + C₂) from
      Real.sq_sqrt (mul_pos hu1 hu2).le]
    field_simp [hu1.ne', hu2.ne', hsqrt_ne]; ring
  rw [ha11.deriv, deriv_const', ha22.deriv, hb1.deriv, hb2.deriv, hc.deriv, hr_deriv.deriv]
  refine ⟨hr_deriv.differentiableAt, ha11.differentiableAt, differentiableAt_const 0,
    ha22.differentiableAt, hb1.differentiableAt, hb2.differentiableAt, hc.differentiableAt,
    ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;> dsimp only [a₁₁, a₁₂, a₂₂, b₁, b₂] <;>
    field_simp [hu1.ne', hu2.ne'] <;> ring

/-- Item `1°` `(eqq03*)`: complex standard NLSE solution `SolvesNLSE2DStandardOn` when
`0 ≤ C₅`. -/
theorem eqq03Star_solvesNLSE2DStandardOn {g : ℝ → ℝ} (hg : Continuous g)
    (C₁ C₂ C₃ C₄ C₅ C₆ t₀ : ℝ) (hC₅ : 0 ≤ C₅)
    (ht₀ : t₀ ∈ ({t : ℝ | 0 < t + C₁ ∧ 0 < t + C₂} : Set ℝ)) :
    let T : Set ℝ := {t : ℝ | 0 < t + C₁ ∧ 0 < t + C₂}
    let a₁₁ : ℝ → ℝ := fun t ↦ 1 / (4 * (t + C₁))
    let a₁₂ : ℝ → ℝ := fun _ ↦ 0
    let a₂₂ : ℝ → ℝ := fun t ↦ 1 / (4 * (t + C₂))
    let b₁ : ℝ → ℝ := fun t ↦ C₃ / (2 * (t + C₁))
    let b₂ : ℝ → ℝ := fun t ↦ C₄ / (2 * (t + C₂))
    let r : ℝ → ℝ := fun t ↦ C₅ / Real.sqrt ((t + C₁) * (t + C₂))
    let c : ℝ → ℝ := fun t ↦
      C₃ ^ 2 / (4 * (t + C₁)) + C₄ ^ 2 / (4 * (t + C₂)) +
        (∫ s in t₀..t, g (r s)) + C₆
    SolvesNLSE2DStandardOn g {p : ℝ × ℝ × ℝ | p.2.2 ∈ T}
      (polarWave (fun _ _ t ↦ r t) (quadPhase a₁₁ a₁₂ a₂₂ b₁ b₂ c)) := by
  intro T a₁₁ a₁₂ a₂₂ b₁ b₂ r c
  rw [← solvesNLSE2DOn_one_iff]
  obtain ⟨hT_open, hT_conv⟩ := eqq03Star_domain_props C₁ C₂
  have hgr_cont := eqq03Star_g_cont hg C₁ C₂ C₅
  have hode := eqq03Star_solvesQuadPhaseODEOn hg C₁ C₂ C₃ C₄ C₅ C₆ t₀ ht₀
  refine quadPhase_solvesNLSE2DOn hT_open (fun t _ ↦ div_nonneg hC₅ (Real.sqrt_nonneg _))
    (fun t ht ↦ (differentiableAt_const C₅).div
      ((((differentiableAt_id.add_const C₁).fun_mul
        (differentiableAt_id.add_const C₂)).sqrt (mul_pos ht.1 ht.2).ne'))
      (Real.sqrt_pos.mpr (mul_pos ht.1 ht.2)).ne')
    (fun t ht ↦ differentiableAt_const_div_affine 1 4 C₁ ht.1.ne' four_ne_zero)
    (fun t _ ↦ differentiableAt_const 0)
    (fun t ht ↦ differentiableAt_const_div_affine 1 4 C₂ ht.2.ne' four_ne_zero)
    (fun t ht ↦ differentiableAt_const_div_affine C₃ 2 C₁ ht.1.ne' two_ne_zero)
    (fun t ht ↦ differentiableAt_const_div_affine C₄ 2 C₂ ht.2.ne' two_ne_zero)
    (fun t ht ↦
      (((differentiableAt_const_div_affine (C₃ ^ 2) 4 C₁ ht.1.ne' four_ne_zero).fun_add
        (differentiableAt_const_div_affine (C₄ ^ 2) 4 C₂ ht.2.ne' four_ne_zero)).fun_add
        (hasDerivAt_integral_on hT_open hT_conv ht₀ ht hgr_cont).differentiableAt).add_const C₆)
    hode

/-- Item `2°` `(ad01)`: when `a₁₂ = 0` on an open interval `I`, any solution of `(eqq03)` with
`a₁₁, a₂₂, r ≠ 0` admits four first integrals `a₁₁⁻¹ - a₂₂⁻¹ = C₁`, `b₁ = C₂ a₁₁`,
`b₂ = C₃ a₂₂`, and `a₁₁ a₂₂ = C₄ r²`. -/
theorem ad01_firstIntegrals {f g : ℝ → ℝ} {I : Set ℝ}
    {r a₁₁ a₁₂ a₂₂ b₁ b₂ c : ℝ → ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (ha₁₁ : ∀ t ∈ I, DifferentiableAt ℝ a₁₁ t) (ha₂₂ : ∀ t ∈ I, DifferentiableAt ℝ a₂₂ t)
    (hb₁ : ∀ t ∈ I, DifferentiableAt ℝ b₁ t) (hb₂ : ∀ t ∈ I, DifferentiableAt ℝ b₂ t)
    (hr : ∀ t ∈ I, DifferentiableAt ℝ r t)
    (ha₁₂ : ∀ t ∈ I, a₁₂ t = 0)
    (ha₁₁_ne : ∀ t ∈ I, a₁₁ t ≠ 0) (ha₂₂_ne : ∀ t ∈ I, a₂₂ t ≠ 0)
    (hr_ne : ∀ t ∈ I, r t ≠ 0)
    (hode : SolvesQuadPhaseODEOn f g I r a₁₁ a₁₂ a₂₂ b₁ b₂ c) :
    ∃ C₁ C₂ C₃ C₄ : ℝ, ∀ t ∈ I,
      (a₁₁ t)⁻¹ = (a₂₂ t)⁻¹ + C₁ ∧ b₁ t = C₂ * a₁₁ t ∧
        b₂ t = C₃ * a₂₂ t ∧ a₁₁ t * a₂₂ t = C₄ * r t ^ 2 := by
  rw [solvesQuadPhaseODEOn_iff] at hode
  have hI1 : ∀ t ∈ I, HasDerivAt (fun s ↦ (a₁₁ s)⁻¹ - (a₂₂ s)⁻¹) 0 t := fun t ht ↦ by
    obtain ⟨_, _, _, _, _, _, _, e1, _, e3, _, _, _, _⟩ := hode t ht
    simp only [ha₁₂ t ht, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero] at e1 e3
    have h := ((ha₁₁ t ht).hasDerivAt.fun_inv (ha₁₁_ne t ht)).fun_sub
      ((ha₂₂ t ht).hasDerivAt.fun_inv (ha₂₂_ne t ht))
    refine h.congr_deriv ?_
    rw [e1, e3]; field_simp [ha₁₁_ne t ht, ha₂₂_ne t ht]; ring
  have hI2 : ∀ t ∈ I, HasDerivAt (fun s ↦ b₁ s / a₁₁ s) 0 t := fun t ht ↦ by
    obtain ⟨_, _, _, _, _, _, _, e1, _, _, e4, _, _, _⟩ := hode t ht
    rw [ha₁₂ t ht] at e1 e4
    have h := (hb₁ t ht).hasDerivAt.fun_div (ha₁₁ t ht).hasDerivAt (ha₁₁_ne t ht)
    refine h.congr_deriv ?_
    rw [e1, e4]; field_simp [ha₁₁_ne t ht]; ring
  have hI3 : ∀ t ∈ I, HasDerivAt (fun s ↦ b₂ s / a₂₂ s) 0 t := fun t ht ↦ by
    obtain ⟨_, _, _, _, _, _, _, _, _, e3, _, e5, _, _⟩ := hode t ht
    rw [ha₁₂ t ht] at e3 e5
    have h := (hb₂ t ht).hasDerivAt.fun_div (ha₂₂ t ht).hasDerivAt (ha₂₂_ne t ht)
    refine h.congr_deriv ?_
    rw [e3, e5]; field_simp [ha₂₂_ne t ht]; ring
  have hI4 : ∀ t ∈ I, HasDerivAt (fun s ↦ a₁₁ s * a₂₂ s / r s ^ 2) 0 t := fun t ht ↦ by
    obtain ⟨_, _, _, _, _, _, _, e1, _, e3, _, _, _, e7⟩ := hode t ht
    rw [ha₁₂ t ht] at e1 e3
    have h := ((ha₁₁ t ht).hasDerivAt.fun_mul (ha₂₂ t ht).hasDerivAt).fun_div
      ((hr t ht).hasDerivAt.fun_pow 2) (pow_ne_zero 2 (hr_ne t ht))
    refine h.congr_deriv ?_
    rw [e1, e3, e7]; field_simp [hr_ne t ht]; ring
  obtain ⟨C₁, hC₁⟩ := const_of_hasDerivAt_zero hI_open hI_conn hI1
  obtain ⟨C₂, hC₂⟩ := const_of_hasDerivAt_zero hI_open hI_conn hI2
  obtain ⟨C₃, hC₃⟩ := const_of_hasDerivAt_zero hI_open hI_conn hI3
  obtain ⟨C₄, hC₄⟩ := const_of_hasDerivAt_zero hI_open hI_conn hI4
  refine ⟨C₁, C₂, C₃, C₄, fun t ht ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · linarith [hC₁ t ht]
  · exact (div_eq_iff (ha₁₁_ne t ht)).mp (hC₂ t ht)
  · exact (div_eq_iff (ha₂₂_ne t ht)).mp (hC₃ t ht)
  · exact (div_eq_iff (pow_ne_zero 2 (hr_ne t ht))).mp (hC₄ t ht)

/-- Item `2°` `(ad01)`: algebraic elimination of `a₁₁` and `a₂₂` in terms of `r`, yielding
`(a₁₁ + a₂₂)² = C₁² C₄² r⁴ + 4 C₄ r²` and the separable ODE for `(r')²`. -/
theorem ad01_elimination {f g : ℝ → ℝ} {I : Set ℝ}
    {r a₁₁ a₁₂ a₂₂ b₁ b₂ c : ℝ → ℝ} {C₁ C₄ : ℝ}
    (ha₁₁_ne : ∀ t ∈ I, a₁₁ t ≠ 0) (ha₂₂_ne : ∀ t ∈ I, a₂₂ t ≠ 0)
    (h1 : ∀ t ∈ I, (a₁₁ t)⁻¹ = (a₂₂ t)⁻¹ + C₁)
    (h4 : ∀ t ∈ I, a₁₁ t * a₂₂ t = C₄ * r t ^ 2)
    (hode : SolvesQuadPhaseODEOn f g I r a₁₁ a₁₂ a₂₂ b₁ b₂ c) :
    ∀ t ∈ I,
      (a₁₁ t + a₂₂ t) ^ 2 = C₁ ^ 2 * C₄ ^ 2 * r t ^ 4 + 4 * C₄ * r t ^ 2 ∧
      deriv r t ^ 2 =
        4 * (C₁ ^ 2 * C₄ ^ 2 * r t ^ 4 + 4 * C₄ * r t ^ 2) * r t ^ 2 * f (r t) ^ 2 := by
  rw [solvesQuadPhaseODEOn_iff] at hode
  intro t ht
  have hdiff : a₂₂ t - a₁₁ t = C₁ * C₄ * r t ^ 2 := by
    have hinv := h1 t ht
    have hprod : a₂₂ t - a₁₁ t = C₁ * (a₁₁ t * a₂₂ t) := by
      field_simp [ha₁₁_ne t ht, ha₂₂_ne t ht] at hinv ⊢; linarith
    rw [hprod, h4 t ht]; ring
  have hsum : (a₁₁ t + a₂₂ t) ^ 2 = C₁ ^ 2 * C₄ ^ 2 * r t ^ 4 + 4 * C₄ * r t ^ 2 := by
    calc (a₁₁ t + a₂₂ t) ^ 2
        = (a₂₂ t - a₁₁ t) ^ 2 + 4 * (a₁₁ t * a₂₂ t) := by ring
      _ = (C₁ * C₄ * r t ^ 2) ^ 2 + 4 * (C₄ * r t ^ 2) := by rw [hdiff, h4 t ht]
      _ = C₁ ^ 2 * C₄ ^ 2 * r t ^ 4 + 4 * C₄ * r t ^ 2 := by ring
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, e7⟩ := hode t ht
  refine ⟨hsum, ?_⟩
  rw [e7]
  calc (-2 * (a₁₁ t + a₂₂ t) * r t * f (r t)) ^ 2
      = 4 * (a₁₁ t + a₂₂ t) ^ 2 * r t ^ 2 * f (r t) ^ 2 := by ring
    _ = 4 * (C₁ ^ 2 * C₄ ^ 2 * r t ^ 4 + 4 * C₄ * r t ^ 2) * r t ^ 2 * f (r t) ^ 2 := by
        rw [hsum]

/-- Item `4°` `(ad02)`–`(ad04)`: for arbitrary `f`, ansatz `(ad02)` with `(ad03)`
`φ' = -φ² f(r)` satisfies the first five ODEs of `(eqq03)` and reduces the seventh ODE
to `r' = -(1/2) φ r f(r)`. -/
theorem ad02_ad03_solvesQuadPhaseODE {f g : ℝ → ℝ} {T : Set ℝ}
    {r φ c : ℝ → ℝ} (A B C₂ C₃ C₄ : ℝ)
    (hA : A ^ 2 = C₂ - 4 * C₂ ^ 2) (hB : B = 1 / 4 - C₂)
    (hφ_diff : ∀ t ∈ T, DifferentiableAt ℝ φ t)
    (hr_diff : ∀ t ∈ T, DifferentiableAt ℝ r t) (hc_diff : ∀ t ∈ T, DifferentiableAt ℝ c t)
    (hφ_ode : ∀ t ∈ T, deriv φ t = -φ t ^ 2 * f (r t))
    (hr_ode : ∀ t ∈ T, deriv r t = -(1 / 2) * φ t * r t * f (r t))
    (hc_ode : ∀ t ∈ T, deriv c t =
      -((2 * A * C₃ * φ t + A * C₄) ^ 2 +
        ((1 - 4 * C₂) * C₃ * φ t - 2 * C₂ * C₄) ^ 2) * f (r t) + g (r t)) :
    SolvesQuadPhaseODEOn f g T r
      (fun t ↦ C₂ * φ t) (fun t ↦ A * φ t) (fun t ↦ B * φ t)
      (fun t ↦ 2 * A * C₃ * φ t + A * C₄)
      (fun t ↦ (1 - 4 * C₂) * C₃ * φ t - 2 * C₂ * C₄) c := by
  rw [solvesQuadPhaseODEOn_iff]
  intro t ht
  have hφd : HasDerivAt φ (-φ t ^ 2 * f (r t)) t := by
    rw [← hφ_ode t ht]; exact (hφ_diff t ht).hasDerivAt
  obtain ⟨e1, e2, e3, e4, e5⟩ := ad02_first_five_odes hA hB hφd
  refine ⟨hr_diff t ht, (hφ_diff t ht).const_mul C₂, (hφ_diff t ht).const_mul A,
    (hφ_diff t ht).const_mul B, ((hφ_diff t ht).const_mul (2 * A * C₃)).add_const _,
    ((hφ_diff t ht).const_mul ((1 - 4 * C₂) * C₃)).sub_const _, hc_diff t ht,
    e1, e2, e3, e4, e5, hc_ode t ht, ?_⟩
  rw [hr_ode t ht, hB]; ring

private lemma eqq04_domain_props (C₁ : ℝ) :
    IsOpen ({t : ℝ | 0 < t + C₁} : Set ℝ) ∧ Convex ℝ ({t : ℝ | 0 < t + C₁} : Set ℝ) := by
  refine ⟨isOpen_lt continuous_const (continuous_id.add continuous_const), ?_⟩
  rw [show ({t : ℝ | 0 < t + C₁} : Set ℝ) = Set.Ioi (-C₁) from by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_Ioi]; constructor <;> intro h <;> linarith]
  exact convex_Ioi (-C₁)

private lemma eqq04_integrand_cont {g : ℝ → ℝ} (hg : Continuous g)
    (C₁ C₂ C₃ C₄ C₅ A : ℝ) :
    ContinuousOn (fun s ↦ (2 * A * C₃ / (s + C₁) + A * C₄) ^ 2 +
      ((1 - 4 * C₂) * C₃ / (s + C₁) - 2 * C₂ * C₄) ^ 2) {t : ℝ | 0 < t + C₁} ∧
    ContinuousOn (fun s ↦ g (C₅ / Real.sqrt (s + C₁))) {t : ℝ | 0 < t + C₁} := by
  refine ⟨?_, hg.comp_continuousOn fun t ht ↦
    (continuousAt_const.div (continuousAt_id.add continuousAt_const).sqrt
      (Real.sqrt_pos.mpr ht).ne').continuousWithinAt⟩
  have hb1 : ContinuousOn (fun s ↦ 2 * A * C₃ / (s + C₁) + A * C₄) {t : ℝ | 0 < t + C₁} :=
    fun t ht ↦ ((continuousAt_const.div (continuousAt_id.add continuousAt_const)
      ht.ne').add continuousAt_const).continuousWithinAt
  have hb2 : ContinuousOn (fun s ↦ (1 - 4 * C₂) * C₃ / (s + C₁) - 2 * C₂ * C₄)
      {t : ℝ | 0 < t + C₁} :=
    fun t ht ↦ ((continuousAt_const.div (continuousAt_id.add continuousAt_const)
      ht.ne').sub continuousAt_const).continuousWithinAt
  exact (hb1.pow 2).add (hb2.pow 2)

/-- Item `3°` `(eqq04)`: explicit 6-parameter solution of `(eqq03)` with `a₁₂ ≠ 0` (generic)
and `f ≡ 1` on `T = {t | 0 < t + C₁}`. -/
theorem eqq04_solvesQuadPhaseODEOn {g : ℝ → ℝ} (hg : Continuous g)
    (C₁ C₂ C₃ C₄ C₅ C₆ A B t₀ : ℝ)
    (hA : A ^ 2 = C₂ - 4 * C₂ ^ 2) (hB : B = 1 / 4 - C₂)
    (ht₀ : t₀ ∈ ({t : ℝ | 0 < t + C₁} : Set ℝ)) :
    let T : Set ℝ := {t : ℝ | 0 < t + C₁}
    let a₁₁ : ℝ → ℝ := fun t ↦ C₂ / (t + C₁)
    let a₁₂ : ℝ → ℝ := fun t ↦ A / (t + C₁)
    let a₂₂ : ℝ → ℝ := fun t ↦ B / (t + C₁)
    let b₁ : ℝ → ℝ := fun t ↦ 2 * A * C₃ / (t + C₁) + A * C₄
    let b₂ : ℝ → ℝ := fun t ↦ (1 - 4 * C₂) * C₃ / (t + C₁) - 2 * C₂ * C₄
    let r : ℝ → ℝ := fun t ↦ C₅ / Real.sqrt (t + C₁)
    let c : ℝ → ℝ := fun t ↦
      -(∫ s in t₀..t, b₁ s ^ 2 + b₂ s ^ 2) + (∫ s in t₀..t, g (r s)) + C₆
    SolvesQuadPhaseODEOn (fun _ ↦ 1) g T r a₁₁ a₁₂ a₂₂ b₁ b₂ c := by
  intro T a₁₁ a₁₂ a₂₂ b₁ b₂ r c
  let φ : ℝ → ℝ := fun t ↦ (t + C₁)⁻¹
  obtain ⟨hT_open, hT_conv⟩ := eqq04_domain_props C₁
  obtain ⟨hb_cont, hgr_cont⟩ := eqq04_integrand_cont hg C₁ C₂ C₃ C₄ C₅ A
  have hmain := ad02_ad03_solvesQuadPhaseODE (f := fun _ ↦ 1) (g := g) (T := T)
    (r := r) (φ := φ) (c := c) A B C₂ C₃ C₄ hA hB ?_ ?_ ?_ ?_ ?_ ?_
  · rw [show a₁₁ = fun t ↦ C₂ * φ t from funext fun _ ↦ div_eq_mul_inv _ _,
      show a₁₂ = fun t ↦ A * φ t from funext fun _ ↦ div_eq_mul_inv _ _,
      show a₂₂ = fun t ↦ B * φ t from funext fun _ ↦ div_eq_mul_inv _ _,
      show b₁ = fun t ↦ 2 * A * C₃ * φ t + A * C₄ from
        funext fun _ ↦ by simp only [b₁, φ, div_eq_mul_inv],
      show b₂ = fun t ↦ (1 - 4 * C₂) * C₃ * φ t - 2 * C₂ * C₄ from
        funext fun _ ↦ by simp only [b₂, φ, div_eq_mul_inv]]
    exact hmain
  · intro t ht; have ht' : 0 < t + C₁ := ht
    exact (differentiableAt_id.add_const C₁).inv ht'.ne'
  · exact fun t ht ↦ (differentiableAt_const C₅).div
      ((differentiableAt_id.add_const C₁).sqrt ht.ne') (Real.sqrt_pos.mpr ht).ne'
  · exact fun t ht ↦
      (((hasDerivAt_integral_on hT_open hT_conv ht₀ ht hb_cont).differentiableAt.neg.fun_add
        (hasDerivAt_integral_on hT_open hT_conv ht₀ ht
          hgr_cont).differentiableAt).add_const C₆)
  · intro t ht; have ht' : 0 < t + C₁ := ht
    have hd := ((hasDerivAt_id' t).add_const C₁).fun_inv ht'.ne'
    rw [hd.deriv]; dsimp [φ]; field_simp [ht'.ne']
  · intro t ht; have ht' : 0 < t + C₁ := ht
    have hsqrt_ne : Real.sqrt (t + C₁) ≠ 0 := (Real.sqrt_pos.mpr ht').ne'
    have hr_hd := (((hasDerivAt_id t).add_const C₁).sqrt ht'.ne').fun_inv hsqrt_ne |>.const_mul C₅
    refine (hr_hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
      simp [r, div_eq_mul_inv])).deriv.trans ?_
    dsimp [φ, r]; rw [show Real.sqrt (t + C₁) ^ 2 = t + C₁ from Real.sq_sqrt ht'.le]
    field_simp [ht'.ne', hsqrt_ne]
  · intro t ht
    have hi1 := hasDerivAt_integral_on hT_open hT_conv ht₀ ht hb_cont
    have hi2 := hasDerivAt_integral_on hT_open hT_conv ht₀ ht hgr_cont
    have hc_hd : HasDerivAt c (-(b₁ t ^ 2 + b₂ t ^ 2) + g (r t)) t := by
      simpa [c] using (hi1.neg.fun_add hi2).add_const C₆
    rw [hc_hd.deriv]; dsimp only [b₁, b₂, φ]; simp [div_eq_mul_inv]

/-- Item `3°` `(eqq04)`: complex standard NLSE solution `SolvesNLSE2DStandardOn` when
`0 ≤ C₅`. -/
theorem eqq04_solvesNLSE2DStandardOn {g : ℝ → ℝ} (hg : Continuous g)
    (C₁ C₂ C₃ C₄ C₅ C₆ A B t₀ : ℝ)
    (hA : A ^ 2 = C₂ - 4 * C₂ ^ 2) (hB : B = 1 / 4 - C₂) (hC₅ : 0 ≤ C₅)
    (ht₀ : t₀ ∈ ({t : ℝ | 0 < t + C₁} : Set ℝ)) :
    let T : Set ℝ := {t : ℝ | 0 < t + C₁}
    let a₁₁ : ℝ → ℝ := fun t ↦ C₂ / (t + C₁)
    let a₁₂ : ℝ → ℝ := fun t ↦ A / (t + C₁)
    let a₂₂ : ℝ → ℝ := fun t ↦ B / (t + C₁)
    let b₁ : ℝ → ℝ := fun t ↦ 2 * A * C₃ / (t + C₁) + A * C₄
    let b₂ : ℝ → ℝ := fun t ↦ (1 - 4 * C₂) * C₃ / (t + C₁) - 2 * C₂ * C₄
    let r : ℝ → ℝ := fun t ↦ C₅ / Real.sqrt (t + C₁)
    let c : ℝ → ℝ := fun t ↦
      -(∫ s in t₀..t, b₁ s ^ 2 + b₂ s ^ 2) + (∫ s in t₀..t, g (r s)) + C₆
    SolvesNLSE2DStandardOn g {p : ℝ × ℝ × ℝ | p.2.2 ∈ T}
      (polarWave (fun _ _ t ↦ r t) (quadPhase a₁₁ a₁₂ a₂₂ b₁ b₂ c)) := by
  intro T a₁₁ a₁₂ a₂₂ b₁ b₂ r c
  rw [← solvesNLSE2DOn_one_iff]
  obtain ⟨hT_open, hT_conv⟩ := eqq04_domain_props C₁
  obtain ⟨hb_cont, hgr_cont⟩ := eqq04_integrand_cont hg C₁ C₂ C₃ C₄ C₅ A
  have hode := eqq04_solvesQuadPhaseODEOn hg C₁ C₂ C₃ C₄ C₅ C₆ A B t₀ hA hB ht₀
  refine quadPhase_solvesNLSE2DOn hT_open (fun t _ ↦ div_nonneg hC₅ (Real.sqrt_nonneg _))
    (fun t ht ↦ (differentiableAt_const C₅).div
      ((differentiableAt_id.add_const C₁).sqrt ht.ne') (Real.sqrt_pos.mpr ht).ne')
    (fun t ht ↦ (differentiableAt_const _).div (differentiableAt_id.add_const C₁) ht.ne')
    (fun t ht ↦ (differentiableAt_const _).div (differentiableAt_id.add_const C₁) ht.ne')
    (fun t ht ↦ (differentiableAt_const _).div (differentiableAt_id.add_const C₁) ht.ne')
    (fun t ht ↦
      ((differentiableAt_const _).div (differentiableAt_id.add_const C₁) ht.ne').add_const _)
    (fun t ht ↦
      ((differentiableAt_const _).div (differentiableAt_id.add_const C₁) ht.ne').sub_const _)
    (fun t ht ↦
      ((hasDerivAt_integral_on hT_open hT_conv ht₀ ht hb_cont).differentiableAt.neg.fun_add
        (hasDerivAt_integral_on hT_open hT_conv ht₀ ht hgr_cont).differentiableAt).add_const C₆)
    hode

/-- Item `4°` `(ad05)`: equations `(ad03)` and `(ad04)` imply `deriv (φ / r²) = 0`, hence
`φ = 2 C₅ r²` and the separable ODE `r' = -C₅ r³ f(r)` on an open interval `I`. -/
theorem ad05_firstIntegral {f : ℝ → ℝ} {I : Set ℝ} {r φ : ℝ → ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (hr_diff : ∀ t ∈ I, DifferentiableAt ℝ r t)
    (hφ_diff : ∀ t ∈ I, DifferentiableAt ℝ φ t)
    (hr_ne : ∀ t ∈ I, r t ≠ 0)
    (hφ_ode : ∀ t ∈ I, deriv φ t = -φ t ^ 2 * f (r t))
    (hr_ode : ∀ t ∈ I, deriv r t = -(1 / 2) * φ t * r t * f (r t)) :
    (∀ t ∈ I, deriv (fun s ↦ φ s / r s ^ 2) t = 0) ∧
    ∃ C₅ : ℝ, ∀ t ∈ I,
      φ t = 2 * C₅ * r t ^ 2 ∧ deriv r t = -C₅ * r t ^ 3 * f (r t) := by
  have hhd : ∀ t ∈ I, HasDerivAt (fun s ↦ φ s / r s ^ 2) 0 t := fun t ht ↦ by
    have h := (hφ_diff t ht).hasDerivAt.fun_div ((hr_diff t ht).hasDerivAt.fun_pow 2)
      (pow_ne_zero 2 (hr_ne t ht))
    refine h.congr_deriv ?_
    rw [hφ_ode t ht, hr_ode t ht]; field_simp [hr_ne t ht]; ring
  obtain ⟨K, hK⟩ := const_of_hasDerivAt_zero hI_open hI_conn hhd
  refine ⟨fun t ht ↦ (hhd t ht).deriv, K / 2, fun t ht ↦ ?_⟩
  have hφ_eq : φ t = 2 * (K / 2) * r t ^ 2 := by
    have h1 := (div_eq_iff (pow_ne_zero 2 (hr_ne t ht))).mp (hK t ht)
    linarith
  exact ⟨hφ_eq, by rw [hr_ode t ht, hφ_eq]; ring⟩

/-- Item `4°` `(ad06)`: implicit quadrature `∫ dr / (r³ f(r)) = C₆ - C₅ t` for the
separable ODE `r' = -C₅ r³ f(r)`. -/
theorem ad06_implicitQuadrature {f : ℝ → ℝ} {I J : Set ℝ} {r : ℝ → ℝ} {C₅ r₀ : ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hr₀ : r₀ ∈ J)
    (hmaps : Set.MapsTo r I J) (hf_cont : ContinuousOn f J)
    (hr_ne : ∀ s ∈ J, s ≠ 0) (hf_ne : ∀ s ∈ J, f s ≠ 0)
    (hr_diff : ∀ t ∈ I, DifferentiableAt ℝ r t)
    (hr_ode : ∀ t ∈ I, deriv r t = -C₅ * r t ^ 3 * f (r t)) :
    (∀ t ∈ I, deriv (fun t' ↦ ∫ s in r₀..r t', (s ^ 3 * f s)⁻¹) t = -C₅) ∧
    ∃ C₆ : ℝ, ∀ t ∈ I, ∫ s in r₀..r t, (s ^ 3 * f s)⁻¹ = C₆ - C₅ * t := by
  have hkern_cont : ContinuousOn (fun s ↦ (s ^ 3 * f s)⁻¹) J :=
    ((continuousOn_id.pow 3).mul hf_cont).inv₀ fun s hs ↦
      mul_ne_zero (pow_ne_zero 3 (hr_ne s hs)) (hf_ne s hs)
  have hhd : ∀ t ∈ I, HasDerivAt (fun t' ↦ ∫ s in r₀..r t', (s ^ 3 * f s)⁻¹) (-C₅) t :=
    fun t ht ↦ by
      have hrt : r t ∈ J := hmaps ht
      have hQ := hasDerivAt_integral_on hJ_open hJ_conv hr₀ hrt hkern_cont
      refine (hQ.comp t (hr_diff t ht).hasDerivAt).congr_deriv ?_
      rw [hr_ode t ht]
      field_simp [hr_ne (r t) hrt, hf_ne (r t) hrt]
  have h0 : ∀ t ∈ I, HasDerivAt (fun t' ↦ (∫ s in r₀..r t', (s ^ 3 * f s)⁻¹) + C₅ * t') 0 t :=
    fun t ht ↦ ((hhd t ht).fun_add ((hasDerivAt_id t).const_mul C₅)).congr_deriv (by ring)
  obtain ⟨C₆, hC₆⟩ := const_of_hasDerivAt_zero hI_open hI_conn h0
  exact ⟨fun t ht ↦ (hhd t ht).deriv, C₆, fun t ht ↦ by linarith [hC₆ t ht]⟩

end Section34QuadPhase

section Section35FuncSep

/-- Equivalence between `SolvesCartesianPolarSystem (fun _ ↦ 1) g` for the functional
separation ansatz `(x02)` and equations `(x04)` and `(x03)`. -/
theorem funcSep_solvesCartesianPolarSystem_iff (g r₀ : ℝ → ℝ) (a₁ a₂ b₁ b₂ c d : ℝ)
    (hr₀ : ContDiff ℝ 2 r₀) :
    let z := fun x y t : ℝ ↦ t ^ 2 + a₁ * x + a₂ * y
    let r := fun x y t : ℝ ↦ r₀ (z x y t)
    let φ := fun x y t : ℝ ↦ c * t ^ 3 + t * (b₁ * x + b₂ * y) + d
    SolvesCartesianPolarSystem (fun _ ↦ 1) g r φ ↔
      ∀ x y t : ℝ,
        (a₁ ^ 2 + a₂ ^ 2) * deriv (deriv r₀) (z x y t) -
            ((3 * c + b₁ ^ 2 + b₂ ^ 2) * t ^ 2 + b₁ * x + b₂ * y) * r₀ (z x y t) +
            r₀ (z x y t) * g (r₀ (z x y t)) = 0 ∧
          2 * t * deriv r₀ (z x y t) * (a₁ * b₁ + a₂ * b₂ + 1) = 0 := by
  intro z r φ
  rw [solvesCartesianPolarSystem_one_iff]
  refine forall₃_congr fun x y t ↦ ?_
  have hr₀_d : ∀ u : ℝ, DifferentiableAt ℝ r₀ u :=
    fun u ↦ (hr₀.differentiable (by norm_num)).differentiableAt
  have hr_x : pdx r x y t = a₁ * deriv r₀ (z x y t) := by
    rw [pdx_apply]
    have hfn : (fun x' ↦ r x' y t) = fun x' ↦ r₀ (a₁ * x' + (t ^ 2 + a₂ * y)) := by
      ext x'; simp only [r, z]; ring_nf
    rw [hfn, deriv_comp_affine (by ring) (hr₀_d (z x y t))]
  have hr_y : pdy r x y t = a₂ * deriv r₀ (z x y t) := by
    rw [pdy_apply]
    have hfn : (fun y' ↦ r x y' t) = fun y' ↦ r₀ (a₂ * y' + (t ^ 2 + a₁ * x)) := by
      ext y'; simp only [r, z]; ring_nf
    rw [hfn, deriv_comp_affine (by ring) (hr₀_d (z x y t))]
  have hr_t : pdt r x y t = 2 * t * deriv r₀ (z x y t) := by
    rw [pdt_apply]
    have hzt : HasDerivAt (fun t' ↦ t' ^ 2 + a₁ * x + a₂ * y) (2 * t) t := by
      simpa using (((hasDerivAt_id t).fun_pow 2).add_const (a₁ * x)).add_const (a₂ * y)
    have hd : HasDerivAt (fun t' ↦ r x y t') (deriv r₀ (z x y t) * (2 * t)) t := by
      simpa [Function.comp_def, r, z] using (hr₀_d (z x y t)).hasDerivAt.comp t hzt
    rw [hd.deriv]; ring
  have hr_lap : laplacian2D r x y t = (a₁ ^ 2 + a₂ ^ 2) * deriv (deriv r₀) (z x y t) := by
    rw [laplacian2D_apply, pdx_apply, pdy_apply]
    have hfx : (fun x' ↦ pdx r x' y t) =
        fun x' ↦ deriv (fun s ↦ r₀ (a₁ * s + (t ^ 2 + a₂ * y))) x' := by
      ext x'; rw [pdx_apply]; congr 1; ext s; simp only [r, z]; ring_nf
    have hfy : (fun y' ↦ pdy r x y' t) =
        fun y' ↦ deriv (fun s ↦ r₀ (a₂ * s + (t ^ 2 + a₁ * x))) y' := by
      ext y'; rw [pdy_apply]; congr 1; ext s; simp only [r, z]; ring_nf
    rw [hfx, hfy, deriv_comp_affine_sq (by ring) (hr₀.contDiffAt (x := z x y t)),
      deriv_comp_affine_sq (by ring) (hr₀.contDiffAt (x := z x y t))]
    ring
  have hφ_x : pdx φ x y t = t * b₁ := by
    rw [pdx_apply]
    have hfn : (fun x' ↦ φ x' y t) = fun x' ↦ (t * b₁) * x' + (c * t ^ 3 + t * b₂ * y + d) := by
      ext x'; simp only [φ]; ring
    rw [hfn, deriv_affine_var]
  have hφ_y : pdy φ x y t = t * b₂ := by
    rw [pdy_apply]
    have hfn : (fun y' ↦ φ x y' t) = fun y' ↦ (t * b₂) * y' + (c * t ^ 3 + t * b₁ * x + d) := by
      ext y'; simp only [φ]; ring
    rw [hfn, deriv_affine_var]
  have hφ_t : pdt φ x y t = 3 * c * t ^ 2 + b₁ * x + b₂ * y := by
    rw [pdt_apply]
    have h1 := ((hasDerivAt_id' t).fun_pow 3).const_mul c
    have h2 := (hasDerivAt_id' t).mul_const (b₁ * x + b₂ * y)
    have h := (h1.fun_add h2).add_const d
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t' ↦ by
      simp only [φ])).deriv.trans ?_
    simp; ring
  have hφ_lap : laplacian2D φ x y t = 0 := by
    rw [laplacian2D_apply, pdx_apply, pdy_apply]
    have hx : (fun x' ↦ pdx φ x' y t) = fun _ ↦ t * b₁ := by
      ext x'; rw [pdx_apply]
      have hfn : (fun s ↦ φ s y t) = fun s ↦ (t * b₁) * s + (c * t ^ 3 + t * b₂ * y + d) := by
        ext s; simp only [φ]; ring
      rw [hfn, deriv_affine_var]
    have hy : (fun y' ↦ pdy φ x y' t) = fun _ ↦ t * b₂ := by
      ext y'; rw [pdy_apply]
      have hfn : (fun s ↦ φ x s t) = fun s ↦ (t * b₂) * s + (c * t ^ 3 + t * b₁ * x + d) := by
        ext s; simp only [φ]; ring
      rw [hfn, deriv_affine_var]
    rw [hx, hy, deriv_const', deriv_const', add_zero]
  rw [hr_x, hr_y, hr_t, hr_lap, hφ_x, hφ_y, hφ_t, hφ_lap]
  dsimp only [r]
  have hrt : DifferentiableAt ℝ (fun t' ↦ r₀ (t' ^ 2 + a₁ * x + a₂ * y)) t :=
    (hr₀.contDiffAt.comp t (((contDiff_id.pow 2).add contDiff_const).add
      contDiff_const).contDiffAt).differentiableAt two_ne_zero
  have hφt : DifferentiableAt ℝ (fun t' ↦ c * t' ^ 3 + t' * (b₁ * x + b₂ * y) + d) t :=
    (((contDiff_const.mul (contDiff_id.pow 3)).add
      (contDiff_id.mul contDiff_const)).add contDiff_const).contDiffAt.differentiableAt two_ne_zero
  have hrx : ContDiffAt ℝ 2 (fun x' ↦ r₀ (t ^ 2 + a₁ * x' + a₂ * y)) x :=
    hr₀.contDiffAt.comp x
      ((contDiff_const.add (contDiff_const.mul contDiff_id)).add contDiff_const).contDiffAt
  have hry : ContDiffAt ℝ 2 (fun y' ↦ r₀ (t ^ 2 + a₁ * x + a₂ * y')) y :=
    hr₀.contDiffAt.comp y (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffAt
  have hφx : ContDiffAt ℝ 2 (fun x' ↦ c * t ^ 3 + t * (b₁ * x' + b₂ * y) + d) x :=
    ((contDiff_const.add (contDiff_const.mul ((contDiff_const.mul contDiff_id).add
      contDiff_const))).add contDiff_const).contDiffAt
  have hφy : ContDiffAt ℝ 2 (fun y' ↦ c * t ^ 3 + t * (b₁ * x + b₂ * y') + d) y :=
    ((contDiff_const.add (contDiff_const.mul (contDiff_const.add
      (contDiff_const.mul contDiff_id)))).add contDiff_const).contDiffAt
  exact ⟨fun ⟨_, _, _, _, _, _, h1, h2⟩ ↦ ⟨by linear_combination h1, by linear_combination h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨hrt, hφt, hrx, hry, hφx, hφy,
      by linear_combination h1, by linear_combination h2⟩⟩

/-- Under `(x03)` and `(x05)`, the reduced equation `(x06)` yields a solution of
`SolvesCartesianPolarSystem (fun _ ↦ 1) g`. -/
theorem funcSep_of_x03_x05_x06 (g r₀ : ℝ → ℝ) (a₁ a₂ b₁ b₂ c lam d : ℝ)
    (hr₀ : ContDiff ℝ 2 r₀)
    (hx03 : a₁ * b₁ + a₂ * b₂ + 1 = 0)
    (hx05_1 : 3 * c + b₁ ^ 2 + b₂ ^ 2 = lam) (hx05_2 : b₁ = lam * a₁)
    (hx05_3 : b₂ = lam * a₂)
    (hx06 : ∀ z : ℝ,
      (a₁ ^ 2 + a₂ ^ 2) * deriv (deriv r₀) z - lam * z * r₀ z + r₀ z * g (r₀ z) = 0) :
    SolvesCartesianPolarSystem (fun _ ↦ 1) g
      (fun x y t ↦ r₀ (t ^ 2 + a₁ * x + a₂ * y))
      (fun x y t ↦ c * t ^ 3 + t * (b₁ * x + b₂ * y) + d) := by
  have hiff := funcSep_solvesCartesianPolarSystem_iff g r₀ a₁ a₂ b₁ b₂ c d hr₀
  dsimp only at hiff
  rw [hiff]
  intro x y t
  refine ⟨?_, by rw [hx03]; ring⟩
  have hlin : (3 * c + b₁ ^ 2 + b₂ ^ 2) * t ^ 2 + b₁ * x + b₂ * y =
      lam * (t ^ 2 + a₁ * x + a₂ * y) := by
    rw [hx05_1, hx05_2, hx05_3]; ring
  rw [hlin]
  exact hx06 (t ^ 2 + a₁ * x + a₂ * y)

/-- Verification that `(x07)` satisfies the algebraic system `(x03) ∧ (x05)` for any
`p ≠ 0` and `q`. -/
theorem x07_satisfies_x03_x05 {p : ℝ} (hp : p ≠ 0) (q : ℝ) :
    let a₁ := p * Real.cos q
    let a₂ := p * Real.sin q
    let b₁ := -p⁻¹ * Real.cos q
    let b₂ := -p⁻¹ * Real.sin q
    let c := -2 / (3 * p ^ 2)
    let lam := -(p ^ 2)⁻¹
    a₁ * b₁ + a₂ * b₂ + 1 = 0 ∧
      3 * c + b₁ ^ 2 + b₂ ^ 2 = lam ∧ b₁ = lam * a₁ ∧ b₂ = lam * a₂ := by
  dsimp only
  have hcs := Real.cos_sq_add_sin_sq q
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (p * Real.cos q) * (-p⁻¹ * Real.cos q) + (p * Real.sin q) * (-p⁻¹ * Real.sin q) + 1
        = -(p * p⁻¹) * (Real.cos q ^ 2 + Real.sin q ^ 2) + 1 := by ring
      _ = -(1 : ℝ) * 1 + 1 := by rw [mul_inv_cancel₀ hp, hcs]
      _ = 0 := by ring
  · calc 3 * (-2 / (3 * p ^ 2)) + (-p⁻¹ * Real.cos q) ^ 2 + (-p⁻¹ * Real.sin q) ^ 2
        = -2 * (p ^ 2)⁻¹ + (p ^ 2)⁻¹ * (Real.cos q ^ 2 + Real.sin q ^ 2) := by
          field_simp [hp]; ring
      _ = -2 * (p ^ 2)⁻¹ + (p ^ 2)⁻¹ * 1 := by rw [hcs]
      _ = -(p ^ 2)⁻¹ := by ring
  · field_simp [hp]
  · field_simp [hp]

/-- Complete algebraic characterization: `(a₁, a₂, b₁, b₂, c, λ)` satisfies `(x03) ∧ (x05)`
if and only if it has the parametric representation `(x07)`. -/
theorem x03_x05_iff_exists_x07 (a₁ a₂ b₁ b₂ c lam : ℝ) :
    (a₁ * b₁ + a₂ * b₂ + 1 = 0 ∧
        3 * c + b₁ ^ 2 + b₂ ^ 2 = lam ∧ b₁ = lam * a₁ ∧ b₂ = lam * a₂) ↔
      ∃ p q : ℝ, p ≠ 0 ∧
        a₁ = p * Real.cos q ∧ a₂ = p * Real.sin q ∧
        b₁ = -p⁻¹ * Real.cos q ∧ b₂ = -p⁻¹ * Real.sin q ∧
        c = -2 / (3 * p ^ 2) ∧ lam = -(p ^ 2)⁻¹ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨h03, h51, h52, h53⟩
    have hlam : lam * (a₁ ^ 2 + a₂ ^ 2) = -1 := by
      have hsub := h03
      rw [h52, h53] at hsub
      linarith
    have ha_ne : a₁ ^ 2 + a₂ ^ 2 ≠ 0 := fun hz ↦ by
      rw [hz, mul_zero] at hlam; norm_num at hlam
    let w : ℂ := ⟨a₁, a₂⟩
    have hw_ne : w ≠ 0 := fun hw ↦ ha_ne <| by
      have hre := congrArg Complex.re hw
      have him := congrArg Complex.im hw
      simp only [w, Complex.zero_re, Complex.zero_im] at hre him
      rw [hre, him]; norm_num
    let p : ℝ := ‖w‖
    let q : ℝ := w.arg
    have hp_pos : 0 < p := norm_pos_iff.mpr hw_ne
    have hp_sq : p ^ 2 = a₁ ^ 2 + a₂ ^ 2 := by
      dsimp [p, w]
      rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sq_sqrt (by positivity)]
    have ha₁_eq : a₁ = p * Real.cos q := (Complex.norm_mul_cos_arg w).symm
    have ha₂_eq : a₂ = p * Real.sin q := (Complex.norm_mul_sin_arg w).symm
    have hlam_eq : lam = -(p ^ 2)⁻¹ := by
      rw [← hp_sq] at hlam
      field_simp [hp_pos.ne']
      linarith
    have hb₁_eq : b₁ = -p⁻¹ * Real.cos q := by
      rw [h52, ha₁_eq, hlam_eq]; field_simp [hp_pos.ne']
    have hb₂_eq : b₂ = -p⁻¹ * Real.sin q := by
      rw [h53, ha₂_eq, hlam_eq]; field_simp [hp_pos.ne']
    have hc_eq : c = -2 / (3 * p ^ 2) := by
      have hcs := Real.cos_sq_add_sin_sq q
      rw [hb₁_eq, hb₂_eq, hlam_eq] at h51
      have hsq : (-p⁻¹ * Real.cos q) ^ 2 + (-p⁻¹ * Real.sin q) ^ 2 = (p ^ 2)⁻¹ := by
        calc (-p⁻¹ * Real.cos q) ^ 2 + (-p⁻¹ * Real.sin q) ^ 2
            = (p ^ 2)⁻¹ * (Real.cos q ^ 2 + Real.sin q ^ 2) := by ring
          _ = (p ^ 2)⁻¹ * 1 := by rw [hcs]
          _ = (p ^ 2)⁻¹ := mul_one _
      rw [add_assoc, hsq] at h51
      field_simp [hp_pos.ne'] at h51 ⊢
      linarith
    exact ⟨p, q, hp_pos.ne', ha₁_eq, ha₂_eq, hb₁_eq, hb₂_eq, hc_eq, hlam_eq⟩
  · rintro ⟨p, q, hp, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact x07_satisfies_x03_x05 hp q

/-- Complex standard NLSE solution from a nonnegative `C^2` solution `r₀` of the
parameterized ODE `(x06)–(x07)`. -/
theorem funcSep_x07_solvesNLSE2DStandard {g r₀ : ℝ → ℝ} {p : ℝ} (hp : p ≠ 0) (q d : ℝ)
    (hr₀_smooth : ContDiff ℝ 2 r₀) (hr₀_nonneg : ∀ z : ℝ, 0 ≤ r₀ z)
    (hode : ∀ z : ℝ,
      p ^ 2 * deriv (deriv r₀) z + (p ^ 2)⁻¹ * z * r₀ z + r₀ z * g (r₀ z) = 0) :
    let z := fun x y t : ℝ ↦ t ^ 2 + p * Real.cos q * x + p * Real.sin q * y
    let r := fun x y t : ℝ ↦ r₀ (z x y t)
    let φ := fun x y t : ℝ ↦
      (-2 / (3 * p ^ 2)) * t ^ 3 + t * (-p⁻¹ * Real.cos q * x + -p⁻¹ * Real.sin q * y) + d
    SolvesNLSE2DStandard g (polarWave r φ) := by
  intro z r φ
  have hx := x07_satisfies_x03_x05 hp q
  have hsys : SolvesCartesianPolarSystem (fun _ ↦ 1) g r φ := by
    refine funcSep_of_x03_x05_x06 g r₀ (p * Real.cos q) (p * Real.sin q)
      (-p⁻¹ * Real.cos q) (-p⁻¹ * Real.sin q) (-2 / (3 * p ^ 2)) (-(p ^ 2)⁻¹) d
      hr₀_smooth hx.1 hx.2.1 hx.2.2.1 hx.2.2.2 fun s ↦ ?_
    have hcs : (p * Real.cos q) ^ 2 + (p * Real.sin q) ^ 2 = p ^ 2 := by
      calc (p * Real.cos q) ^ 2 + (p * Real.sin q) ^ 2
          = p ^ 2 * (Real.cos q ^ 2 + Real.sin q ^ 2) := by ring
        _ = p ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
        _ = p ^ 2 := mul_one _
    rw [hcs]
    simpa [sub_neg_eq_add] using hode s
  refine (solvesNLSE2DStandard_polarWave_iff (fun x y t ↦ hr₀_nonneg (z x y t)) ?_ ?_
    ?_ ?_ ?_ ?_).mpr hsys
  · intro x y
    exact (hr₀_smooth.differentiable (by norm_num)).comp
      (((differentiable_id.pow 2).add_const _).add_const _)
  · intro x y
    exact (((differentiable_id.pow 3).const_mul _).add
      (differentiable_id.mul_const _)).add_const _
  · intro y t
    exact hr₀_smooth.comp
      ((contDiff_const.add (contDiff_const.mul contDiff_id)).add contDiff_const)
  · intro x t
    exact hr₀_smooth.comp
      ((contDiff_const.add contDiff_const).add (contDiff_const.mul contDiff_id))
  · intro y t
    exact ((contDiff_const.add (contDiff_const.mul
      ((contDiff_const.mul contDiff_id).add contDiff_const))).add contDiff_const)
  · intro x t
    exact ((contDiff_const.add (contDiff_const.mul
      (contDiff_const.add (contDiff_const.mul contDiff_id)))).add contDiff_const)

end Section35FuncSep

section Section36TravelingWave

/-- Two-dimensional traveling-wave ODE system `(new11)` on `Z ⊆ ℝ` with
`h(z) = r₀(z) f(r₀(z))`. -/
def SolvesTravelingWaveODEOn (f g : ℝ → ℝ) (a b₁ b₂ c₁ c₂ lam : ℝ)
    (Z : Set ℝ) (r₀ θ : ℝ → ℝ) : Prop :=
  let h := fun z ↦ r₀ z * f (r₀ z)
  ∀ z ∈ Z,
    DifferentiableAt ℝ r₀ z ∧ ContDiffAt ℝ 2 h z ∧ ContDiffAt ℝ 2 θ z ∧
    -r₀ z * (a + lam * deriv θ z) + (c₁ ^ 2 + c₂ ^ 2) * deriv (deriv h) z -
        h z * ((b₁ + c₁ * deriv θ z) ^ 2 + (b₂ + c₂ * deriv θ z) ^ 2) +
        r₀ z * g (r₀ z) = 0 ∧
      lam * deriv r₀ z + 2 * (b₁ * c₁ + b₂ * c₂) * deriv h z +
        (c₁ ^ 2 + c₂ ^ 2) * (2 * deriv h z * deriv θ z + h z * deriv (deriv θ) z) = 0

theorem solvesTravelingWaveODEOn_iff (f g : ℝ → ℝ) (a b₁ b₂ c₁ c₂ lam : ℝ)
    (Z : Set ℝ) (r₀ θ : ℝ → ℝ) :
    SolvesTravelingWaveODEOn f g a b₁ b₂ c₁ c₂ lam Z r₀ θ ↔
      let h := fun z ↦ r₀ z * f (r₀ z)
      ∀ z ∈ Z,
        DifferentiableAt ℝ r₀ z ∧ ContDiffAt ℝ 2 h z ∧ ContDiffAt ℝ 2 θ z ∧
        -r₀ z * (a + lam * deriv θ z) + (c₁ ^ 2 + c₂ ^ 2) * deriv (deriv h) z -
            h z * ((b₁ + c₁ * deriv θ z) ^ 2 + (b₂ + c₂ * deriv θ z) ^ 2) +
            r₀ z * g (r₀ z) = 0 ∧
          lam * deriv r₀ z + 2 * (b₁ * c₁ + b₂ * c₂) * deriv h z +
            (c₁ ^ 2 + c₂ ^ 2) * (2 * deriv h z * deriv θ z + h z * deriv (deriv θ) z) = 0 := by
  unfold SolvesTravelingWaveODEOn; rfl

private lemma deriv_affine_add_comp {θ : ℝ → ℝ} {m n a b x z : ℝ} (hz : a * x + b = z)
    (hθ : DifferentiableAt ℝ θ z) :
    deriv (fun s ↦ m * s + n + θ (a * s + b)) x = m + a * deriv θ z := by
  subst hz
  have h1 := hasDerivAt_affine_var m n x
  have h2 : HasDerivAt (fun s ↦ θ (a * s + b)) (a * deriv θ (a * x + b)) x := by
    simpa [Function.comp_def, mul_comm] using hθ.hasDerivAt.comp x (hasDerivAt_affine_var a b x)
  exact (h1.fun_add h2).deriv

private lemma deriv_affine_add_comp_sq {θ : ℝ → ℝ} {m n a b x z : ℝ} (hz : a * x + b = z)
    (hθ : ContDiffAt ℝ 2 θ z) :
    deriv (fun s ↦ deriv (fun s' ↦ m * s' + n + θ (a * s' + b)) s) x =
      a ^ 2 * deriv (deriv θ) z := by
  subst hz
  by_cases ha : a = 0
  · subst ha
    have hconst : (fun s ↦ deriv (fun s' ↦ m * s' + n + θ (0 * s' + b)) s) = fun _ ↦ m := by
      ext s; simp only [zero_mul, zero_add]
      exact (hasDerivAt_affine_var m n s).add_const (θ b) |>.deriv
    rw [hconst, deriv_const']; ring
  · have hθ1 : ∀ᶠ y in nhds (a * x + b), DifferentiableAt ℝ θ y := by
      obtain ⟨s, hs_nhds, hs⟩ := (hθ.of_le le_rfl).contDiffOn (m := 2) le_rfl (by simp)
      rcases mem_nhds_iff.1 hs_nhds with ⟨v, hv_sub, hv_open, hv_mem⟩
      filter_upwards [hv_open.mem_nhds hv_mem] with y hy
      exact ((hs.mono hv_sub y hy).contDiffAt (hv_open.mem_nhds hy)).differentiableAt
        two_ne_zero
    have hcont : ContinuousAt (fun s ↦ a * s + b) x :=
      ((continuous_const.mul continuous_id).add continuous_const).continuousAt
    have hev : (fun s ↦ deriv (fun s' ↦ m * s' + n + θ (a * s' + b)) s) =ᶠ[nhds x]
        fun s ↦ m + a * deriv θ (a * s + b) := by
      filter_upwards [hcont.preimage_mem_nhds hθ1] with s hs
      exact deriv_affine_add_comp rfl hs
    have hdθ : DifferentiableAt ℝ (deriv θ) (a * x + b) :=
      ((hθ.fderiv_right (by norm_num)).differentiableAt one_ne_zero).clm_apply
        (differentiableAt_const _)
    have houter : HasDerivAt (fun s ↦ m + a * deriv θ (a * s + b))
        (a * (deriv (deriv θ) (a * x + b) * a)) x := by
      simpa [Function.comp_def] using
        ((hdθ.hasDerivAt.comp x (hasDerivAt_affine_var a b x)).const_mul a).const_add m
    rw [hev.deriv_eq, houter.deriv]; ring

private lemma travelingWave_pointwise_identities {f g : ℝ → ℝ}
    {a b₁ b₂ c₁ c₂ lam x y t : ℝ} {r₀ θ : ℝ → ℝ}
    (hr₀ : DifferentiableAt ℝ r₀ (c₁ * x + c₂ * y + lam * t))
    (hh : ContDiffAt ℝ 2 (fun z ↦ r₀ z * f (r₀ z)) (c₁ * x + c₂ * y + lam * t))
    (hθ : ContDiffAt ℝ 2 θ (c₁ * x + c₂ * y + lam * t)) :
    let z := c₁ * x + c₂ * y + lam * t
    let r := fun x' y' t' ↦ r₀ (c₁ * x' + c₂ * y' + lam * t')
    let φ := fun x' y' t' ↦ a * t' + b₁ * x' + b₂ * y' + θ (c₁ * x' + c₂ * y' + lam * t')
    let h₀ := fun s ↦ r₀ s * f (r₀ s)
    let h := fun x' y' t' ↦ r x' y' t' * f (r x' y' t')
    (-r x y t * pdt φ x y t + laplacian2D h x y t -
        h x y t * (pdx φ x y t ^ 2 + pdy φ x y t ^ 2) + r x y t * g (r x y t) =
      -r₀ z * (a + lam * deriv θ z) + (c₁ ^ 2 + c₂ ^ 2) * deriv (deriv h₀) z -
        h₀ z * ((b₁ + c₁ * deriv θ z) ^ 2 + (b₂ + c₂ * deriv θ z) ^ 2) + r₀ z * g (r₀ z)) ∧
    (pdt r x y t + 2 * (pdx h x y t * pdx φ x y t + pdy h x y t * pdy φ x y t) +
        h x y t * laplacian2D φ x y t =
      lam * deriv r₀ z + 2 * (b₁ * c₁ + b₂ * c₂) * deriv h₀ z +
        (c₁ ^ 2 + c₂ ^ 2) * (2 * deriv h₀ z * deriv θ z + h₀ z * deriv (deriv θ) z)) := by
  dsimp only
  set z := c₁ * x + c₂ * y + lam * t
  have hh1 : DifferentiableAt ℝ (fun s ↦ r₀ s * f (r₀ s)) z := hh.differentiableAt two_ne_zero
  have hθ1 : DifferentiableAt ℝ θ z := hθ.differentiableAt two_ne_zero
  have hr_t : pdt (fun x' y' t' ↦ r₀ (c₁ * x' + c₂ * y' + lam * t')) x y t =
      lam * deriv r₀ z := by
    rw [pdt_apply]
    have hfn : (fun t' ↦ r₀ (c₁ * x + c₂ * y + lam * t')) =
        fun t' ↦ r₀ (lam * t' + (c₁ * x + c₂ * y)) := by ext t'; ring_nf
    rw [hfn, deriv_comp_affine (by ring) hr₀]
  have hh_x : pdx (fun x' y' t' ↦ r₀ (c₁ * x' + c₂ * y' + lam * t') *
      f (r₀ (c₁ * x' + c₂ * y' + lam * t'))) x y t = c₁ * deriv (fun s ↦ r₀ s * f (r₀ s)) z := by
    rw [pdx_apply]
    have hfn : (fun x' ↦ r₀ (c₁ * x' + c₂ * y + lam * t) *
        f (r₀ (c₁ * x' + c₂ * y + lam * t))) =
        fun x' ↦ (fun s ↦ r₀ s * f (r₀ s)) (c₁ * x' + (c₂ * y + lam * t)) := by ext x'; ring_nf
    rw [hfn, deriv_comp_affine (by ring) hh1]
  have hh_y : pdy (fun x' y' t' ↦ r₀ (c₁ * x' + c₂ * y' + lam * t') *
      f (r₀ (c₁ * x' + c₂ * y' + lam * t'))) x y t = c₂ * deriv (fun s ↦ r₀ s * f (r₀ s)) z := by
    rw [pdy_apply]
    have hfn : (fun y' ↦ r₀ (c₁ * x + c₂ * y' + lam * t) *
        f (r₀ (c₁ * x + c₂ * y' + lam * t))) =
        fun y' ↦ (fun s ↦ r₀ s * f (r₀ s)) (c₂ * y' + (c₁ * x + lam * t)) := by ext y'; ring_nf
    rw [hfn, deriv_comp_affine (by ring) hh1]
  have hh_lap : laplacian2D (fun x' y' t' ↦ r₀ (c₁ * x' + c₂ * y' + lam * t') *
      f (r₀ (c₁ * x' + c₂ * y' + lam * t'))) x y t =
      (c₁ ^ 2 + c₂ ^ 2) * deriv (deriv (fun s ↦ r₀ s * f (r₀ s))) z := by
    rw [laplacian2D_apply, pdx_apply, pdy_apply]
    have hfx : (fun x' ↦ pdx (fun p q τ ↦ r₀ (c₁ * p + c₂ * q + lam * τ) *
        f (r₀ (c₁ * p + c₂ * q + lam * τ))) x' y t) =
        fun x' ↦ deriv (fun s ↦ (fun u ↦ r₀ u * f (r₀ u)) (c₁ * s + (c₂ * y + lam * t))) x' := by
      ext x'; rw [pdx_apply]; congr 1; ext s; ring_nf
    have hfy : (fun y' ↦ pdy (fun p q τ ↦ r₀ (c₁ * p + c₂ * q + lam * τ) *
        f (r₀ (c₁ * p + c₂ * q + lam * τ))) x y' t) =
        fun y' ↦ deriv (fun s ↦ (fun u ↦ r₀ u * f (r₀ u)) (c₂ * s + (c₁ * x + lam * t))) y' := by
      ext y'; rw [pdy_apply]; congr 1; ext s; ring_nf
    rw [hfx, hfy, deriv_comp_affine_sq (by ring) hh, deriv_comp_affine_sq (by ring) hh]; ring
  have hφ_x : pdx (fun x' y' t' ↦ a * t' + b₁ * x' + b₂ * y' +
      θ (c₁ * x' + c₂ * y' + lam * t')) x y t = b₁ + c₁ * deriv θ z := by
    rw [pdx_apply]
    have hfn : (fun x' ↦ a * t + b₁ * x' + b₂ * y + θ (c₁ * x' + c₂ * y + lam * t)) =
        fun x' ↦ b₁ * x' + (a * t + b₂ * y) + θ (c₁ * x' + (c₂ * y + lam * t)) := by
      ext x'; ring_nf
    rw [hfn, deriv_affine_add_comp (by ring) hθ1]
  have hφ_y : pdy (fun x' y' t' ↦ a * t' + b₁ * x' + b₂ * y' +
      θ (c₁ * x' + c₂ * y' + lam * t')) x y t = b₂ + c₂ * deriv θ z := by
    rw [pdy_apply]
    have hfn : (fun y' ↦ a * t + b₁ * x + b₂ * y' + θ (c₁ * x + c₂ * y' + lam * t)) =
        fun y' ↦ b₂ * y' + (a * t + b₁ * x) + θ (c₂ * y' + (c₁ * x + lam * t)) := by
      ext y'; ring_nf
    rw [hfn, deriv_affine_add_comp (by ring) hθ1]
  have hφ_t : pdt (fun x' y' t' ↦ a * t' + b₁ * x' + b₂ * y' +
      θ (c₁ * x' + c₂ * y' + lam * t')) x y t = a + lam * deriv θ z := by
    rw [pdt_apply]
    have hfn : (fun t' ↦ a * t' + b₁ * x + b₂ * y + θ (c₁ * x + c₂ * y + lam * t')) =
        fun t' ↦ a * t' + (b₁ * x + b₂ * y) + θ (lam * t' + (c₁ * x + c₂ * y)) := by
      ext t'; ring_nf
    rw [hfn, deriv_affine_add_comp (by ring) hθ1]
  have hφ_lap : laplacian2D (fun x' y' t' ↦ a * t' + b₁ * x' + b₂ * y' +
      θ (c₁ * x' + c₂ * y' + lam * t')) x y t = (c₁ ^ 2 + c₂ ^ 2) * deriv (deriv θ) z := by
    rw [laplacian2D_apply, pdx_apply, pdy_apply]
    have hfx : (fun x' ↦ pdx (fun p q τ ↦ a * τ + b₁ * p + b₂ * q +
        θ (c₁ * p + c₂ * q + lam * τ)) x' y t) =
        fun x' ↦ deriv (fun s ↦ b₁ * s + (a * t + b₂ * y) +
          θ (c₁ * s + (c₂ * y + lam * t))) x' := by
      ext x'; rw [pdx_apply]; congr 1; ext s; ring_nf
    have hfy : (fun y' ↦ pdy (fun p q τ ↦ a * τ + b₁ * p + b₂ * q +
        θ (c₁ * p + c₂ * q + lam * τ)) x y' t) =
        fun y' ↦ deriv (fun s ↦ b₂ * s + (a * t + b₁ * x) +
          θ (c₂ * s + (c₁ * x + lam * t))) y' := by
      ext y'; rw [pdy_apply]; congr 1; ext s; ring_nf
    rw [hfx, hfy, deriv_affine_add_comp_sq (by ring) hθ, deriv_affine_add_comp_sq (by ring) hθ]
    ring
  rw [hr_t, hh_x, hh_y, hh_lap, hφ_x, hφ_y, hφ_t, hφ_lap]
  constructor <;> ring

/-- Domain equivalence between `SolvesCartesianPolarSystemOn` for the traveling-wave
ansatz `(new10)` and the ODE system `(new11)` on the image `Z` of `Ω`. -/
theorem travelingWave_solvesCartesianPolarSystemOn_iff (f g : ℝ → ℝ)
    (a b₁ b₂ c₁ c₂ lam : ℝ) (Ω : Set (ℝ × ℝ × ℝ)) (r₀ θ : ℝ → ℝ)
    (hr₀ : ∀ z ∈ (fun p : ℝ × ℝ × ℝ ↦ c₁ * p.1 + c₂ * p.2.1 + lam * p.2.2) '' Ω,
      DifferentiableAt ℝ r₀ z)
    (hh : ∀ z ∈ (fun p : ℝ × ℝ × ℝ ↦ c₁ * p.1 + c₂ * p.2.1 + lam * p.2.2) '' Ω,
      ContDiffAt ℝ 2 (fun s ↦ r₀ s * f (r₀ s)) z)
    (hθ : ∀ z ∈ (fun p : ℝ × ℝ × ℝ ↦ c₁ * p.1 + c₂ * p.2.1 + lam * p.2.2) '' Ω,
      ContDiffAt ℝ 2 θ z) :
    let r := fun x y t ↦ r₀ (c₁ * x + c₂ * y + lam * t)
    let φ := fun x y t ↦ a * t + b₁ * x + b₂ * y + θ (c₁ * x + c₂ * y + lam * t)
    SolvesCartesianPolarSystemOn f g Ω r φ ↔
      SolvesTravelingWaveODEOn f g a b₁ b₂ c₁ c₂ lam
        ((fun p : ℝ × ℝ × ℝ ↦ c₁ * p.1 + c₂ * p.2.1 + lam * p.2.2) '' Ω) r₀ θ := by
  dsimp only
  rw [solvesCartesianPolarSystemOn_iff, solvesTravelingWaveODEOn_iff]; dsimp only
  refine ⟨fun hsys z hz ↦ ?_, fun hode x y t hmem ↦ ?_⟩
  · obtain ⟨⟨x, y, t⟩, hmem, rfl⟩ := hz
    obtain ⟨id1, id2⟩ := travelingWave_pointwise_identities (f := f) (g := g)
      (a := a) (b₁ := b₁) (b₂ := b₂) (c₁ := c₁) (c₂ := c₂) (lam := lam)
      (hr₀ _ ⟨(x, y, t), hmem, rfl⟩) (hh _ ⟨(x, y, t), hmem, rfl⟩)
      (hθ _ ⟨(x, y, t), hmem, rfl⟩)
    obtain ⟨e1, e2⟩ := (hsys x y t hmem).2.2.2.2.2.2
    dsimp only at id1 id2 e1 e2
    rw [← id1, ← id2]
    exact ⟨hr₀ _ ⟨(x, y, t), hmem, rfl⟩, hh _ ⟨(x, y, t), hmem, rfl⟩,
      hθ _ ⟨(x, y, t), hmem, rfl⟩, e1, e2⟩
  · have hm : c₁ * x + c₂ * y + lam * t ∈
        (fun p : ℝ × ℝ × ℝ ↦ c₁ * p.1 + c₂ * p.2.1 + lam * p.2.2) '' Ω :=
      ⟨(x, y, t), hmem, rfl⟩
    obtain ⟨id1, id2⟩ := travelingWave_pointwise_identities (f := f) (g := g)
      (a := a) (b₁ := b₁) (b₂ := b₂) (c₁ := c₁) (c₂ := c₂) (lam := lam)
      (hr₀ _ hm) (hh _ hm) (hθ _ hm)
    obtain ⟨_, _, _, e1, e2⟩ := hode (c₁ * x + c₂ * y + lam * t) hm
    dsimp only at id1 id2 e1 e2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show (fun t' ↦ r₀ (c₁ * x + c₂ * y + lam * t')) =
          fun t' ↦ r₀ (lam * t' + (c₁ * x + c₂ * y)) from funext fun _ ↦ by ring_nf]
      exact differentiableAt_comp_affine (by ring) (hr₀ _ hm)
    · rw [show (fun t' ↦ a * t' + b₁ * x + b₂ * y + θ (c₁ * x + c₂ * y + lam * t')) =
          fun t' ↦ a * t' + (b₁ * x + b₂ * y) + θ (lam * t' + (c₁ * x + c₂ * y)) from
            funext fun _ ↦ by ring_nf]
      exact (hasDerivAt_affine_var a (b₁ * x + b₂ * y) t).differentiableAt.fun_add
        (differentiableAt_comp_affine (by ring) ((hθ _ hm).differentiableAt two_ne_zero))
    · rw [show (fun x' ↦ r₀ (c₁ * x' + c₂ * y + lam * t) *
            f (r₀ (c₁ * x' + c₂ * y + lam * t))) =
          fun x' ↦ (fun s ↦ r₀ s * f (r₀ s)) (c₁ * x' + (c₂ * y + lam * t)) from
            funext fun _ ↦ by ring_nf]
      exact contDiffAt_comp_affine (by ring) (hh _ hm)
    · rw [show (fun y' ↦ r₀ (c₁ * x + c₂ * y' + lam * t) *
            f (r₀ (c₁ * x + c₂ * y' + lam * t))) =
          fun y' ↦ (fun s ↦ r₀ s * f (r₀ s)) (c₂ * y' + (c₁ * x + lam * t)) from
            funext fun _ ↦ by ring_nf]
      exact contDiffAt_comp_affine (by ring) (hh _ hm)
    · rw [show (fun x' ↦ a * t + b₁ * x' + b₂ * y + θ (c₁ * x' + c₂ * y + lam * t)) =
          fun x' ↦ b₁ * x' + (a * t + b₂ * y) + θ (c₁ * x' + (c₂ * y + lam * t)) from
            funext fun _ ↦ by ring_nf]
      exact ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const).add
        (contDiffAt_comp_affine (by ring) (hθ _ hm))
    · rw [show (fun y' ↦ a * t + b₁ * x + b₂ * y' + θ (c₁ * x + c₂ * y' + lam * t)) =
          fun y' ↦ b₂ * y' + (a * t + b₁ * x) + θ (c₂ * y' + (c₁ * x + lam * t)) from
            funext fun _ ↦ by ring_nf]
      exact ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const).add
        (contDiffAt_comp_affine (by ring) (hθ _ hm))
    · rw [id1]; exact e1
    · rw [id2]; exact e2

/-- Complex NLSE `(eq00b)` equivalence for the traveling-wave ansatz `(new10)` on open `I ⊆ ℝ`
when `(c₁, c₂, λ) ≠ (0, 0, 0)` and `r₀ ≥ 0` on `I`. -/
theorem travelingWave_solvesNLSE2DOn_iff (f g : ℝ → ℝ)
    (a b₁ b₂ c₁ c₂ lam : ℝ) (I : Set ℝ) (r₀ θ : ℝ → ℝ)
    (hI : IsOpen I) (hnondeg : c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ lam ≠ 0)
    (hr₀_nonneg : ∀ z ∈ I, 0 ≤ r₀ z)
    (hr₀ : ∀ z ∈ I, DifferentiableAt ℝ r₀ z)
    (hh : ∀ z ∈ I, ContDiffAt ℝ 2 (fun s ↦ r₀ s * f (r₀ s)) z)
    (hθ : ∀ z ∈ I, ContDiffAt ℝ 2 θ z) :
    let Ω : Set (ℝ × ℝ × ℝ) := {p | c₁ * p.1 + c₂ * p.2.1 + lam * p.2.2 ∈ I}
    let r := fun x y t ↦ r₀ (c₁ * x + c₂ * y + lam * t)
    let φ := fun x y t ↦ a * t + b₁ * x + b₂ * y + θ (c₁ * x + c₂ * y + lam * t)
    SolvesNLSE2DOn f g Ω (polarWave r φ) ↔
      SolvesTravelingWaveODEOn f g a b₁ b₂ c₁ c₂ lam I r₀ θ := by
  intro Ω r φ
  have himg : (fun p : ℝ × ℝ × ℝ ↦ c₁ * p.1 + c₂ * p.2.1 + lam * p.2.2) '' Ω = I := by
    ext z
    refine ⟨by rintro ⟨p, hp, rfl⟩; exact hp, fun hz ↦ ?_⟩
    rcases hnondeg with hc1 | hc2 | hlam
    · refine ⟨(z / c₁, 0, 0), ?_, ?_⟩ <;> simp [Ω, mul_div_cancel₀ _ hc1, hz]
    · refine ⟨(0, z / c₂, 0), ?_, ?_⟩ <;> simp [Ω, mul_div_cancel₀ _ hc2, hz]
    · refine ⟨(0, 0, z / lam), ?_, ?_⟩ <;> simp [Ω, mul_div_cancel₀ _ hlam, hz]
  have hΩ : IsOpen Ω := hI.preimage (((continuous_const.mul continuous_fst).add
    (continuous_const.mul (continuous_fst.comp continuous_snd))).add
    (continuous_const.mul (continuous_snd.comp continuous_snd)))
  have hnlse : SolvesNLSE2DOn f g Ω (polarWave r φ) ↔ SolvesCartesianPolarSystemOn f g Ω r φ := by
    refine solvesNLSE2DOn_polarWave_iff hΩ (fun x y t hm ↦ hr₀_nonneg _ hm) ?_ ?_ ?_ ?_ ?_ ?_
    · intro x y t hm
      have hfn : (fun t' ↦ r x y t') = fun t' ↦ r₀ (lam * t' + (c₁ * x + c₂ * y)) := by
        ext t'; simp only [r]; ring_nf
      rw [hfn]
      exact differentiableAt_comp_affine (by ring) (hr₀ _ hm)
    · intro x y t hm
      have hfn : (fun t' ↦ φ x y t') =
          fun t' ↦ a * t' + (b₁ * x + b₂ * y) + θ (lam * t' + (c₁ * x + c₂ * y)) := by
        ext t'; simp only [φ]; ring_nf
      rw [hfn]
      exact (hasDerivAt_affine_var a (b₁ * x + b₂ * y) t).differentiableAt.fun_add
        (differentiableAt_comp_affine (by ring) ((hθ _ hm).differentiableAt two_ne_zero))
    · intro x y t hm
      have hfn : (fun x' ↦ φ x' y t) =
          fun x' ↦ b₁ * x' + (a * t + b₂ * y) + θ (c₁ * x' + (c₂ * y + lam * t)) := by
        ext x'; simp only [φ]; ring_nf
      rw [hfn]
      exact ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const).add
        (contDiffAt_comp_affine (by ring) (hθ _ hm))
    · intro x y t hm
      have hfn : (fun y' ↦ φ x y' t) =
          fun y' ↦ b₂ * y' + (a * t + b₁ * x) + θ (c₂ * y' + (c₁ * x + lam * t)) := by
        ext y'; simp only [φ]; ring_nf
      rw [hfn]
      exact ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const).add
        (contDiffAt_comp_affine (by ring) (hθ _ hm))
    · intro x y t hm
      have hfn : (fun x' ↦ r x' y t * f (r x' y t)) =
          fun x' ↦ (fun s ↦ r₀ s * f (r₀ s)) (c₁ * x' + (c₂ * y + lam * t)) := by
        ext x'; simp only [r]; ring_nf
      rw [hfn]
      exact contDiffAt_comp_affine (by ring) (hh _ hm)
    · intro x y t hm
      have hfn : (fun y' ↦ r x y' t * f (r x y' t)) =
          fun y' ↦ (fun s ↦ r₀ s * f (r₀ s)) (c₂ * y' + (c₁ * x + lam * t)) := by
        ext y'; simp only [r]; ring_nf
      rw [hfn]
      exact contDiffAt_comp_affine (by ring) (hh _ hm)
  have htw := travelingWave_solvesCartesianPolarSystemOn_iff f g a b₁ b₂ c₁ c₂ lam Ω r₀ θ
    (fun z hz ↦ hr₀ z (himg ▸ hz)) (fun z hz ↦ hh z (himg ▸ hz)) (fun z hz ↦ hθ z (himg ▸ hz))
  dsimp only at htw
  rw [hnlse, htw, himg]

/-- Differential identity for the traveling-wave first integral `(new12)`: for any
antiderivative `H` of `s ↦ s * f s`, the derivative of
`λ H(r₀) + (b₁ c₁ + b₂ c₂) h² + (c₁² + c₂²) h² θ'` equals `h` times the second ODE of
`(new11)`. -/
theorem travelingWave_firstIntegral_hasDerivAt {f H r₀ θ : ℝ → ℝ}
    (b₁ b₂ c₁ c₂ lam z : ℝ)
    (hH : HasDerivAt H (r₀ z * f (r₀ z)) (r₀ z))
    (hr₀ : DifferentiableAt ℝ r₀ z)
    (hh : DifferentiableAt ℝ (fun s ↦ r₀ s * f (r₀ s)) z)
    (hdθ : DifferentiableAt ℝ (deriv θ) z) :
    let h := fun s ↦ r₀ s * f (r₀ s)
    HasDerivAt
      (fun s ↦ lam * H (r₀ s) + (b₁ * c₁ + b₂ * c₂) * h s ^ 2 +
        (c₁ ^ 2 + c₂ ^ 2) * h s ^ 2 * deriv θ s)
      (h z * (lam * deriv r₀ z + 2 * (b₁ * c₁ + b₂ * c₂) * deriv h z +
        (c₁ ^ 2 + c₂ ^ 2) * (2 * deriv h z * deriv θ z + h z * deriv (deriv θ) z))) z := by
  dsimp only
  let h : ℝ → ℝ := fun s ↦ r₀ s * f (r₀ s)
  have h1 : HasDerivAt (fun s ↦ lam * H (r₀ s)) (lam * (h z * deriv r₀ z)) z :=
    (hH.comp z hr₀.hasDerivAt).const_mul lam
  have hsq : HasDerivAt (fun s ↦ h s ^ 2) (2 * h z * deriv h z) z := by
    simpa using hh.hasDerivAt.fun_pow 2
  have h2 : HasDerivAt (fun s ↦ (b₁ * c₁ + b₂ * c₂) * h s ^ 2)
      ((b₁ * c₁ + b₂ * c₂) * (2 * h z * deriv h z)) z :=
    hsq.const_mul _
  have h3 : HasDerivAt (fun s ↦ (c₁ ^ 2 + c₂ ^ 2) * h s ^ 2 * deriv θ s)
      (((c₁ ^ 2 + c₂ ^ 2) * (2 * h z * deriv h z)) * deriv θ z +
        ((c₁ ^ 2 + c₂ ^ 2) * h z ^ 2) * deriv (deriv θ) z) z :=
    (hsq.const_mul (c₁ ^ 2 + c₂ ^ 2)).fun_mul hdθ.hasDerivAt
  refine ((h1.fun_add h2).fun_add h3).congr_deriv ?_
  dsimp only [h]; ring

/-- First integral `(new12)` on an open interval `I`: for any antiderivative `H` of
`s ↦ s * f s`, any solution of the second equation of `(new11)` satisfies
`λ H(r₀(z)) + (b₁ c₁ + b₂ c₂) h(z)² + (c₁² + c₂²) h(z)² θ'(z) = C`. -/
theorem travelingWave_firstIntegral {f g H r₀ θ : ℝ → ℝ} {I : Set ℝ}
    (a b₁ b₂ c₁ c₂ lam : ℝ)
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (hH : ∀ z ∈ I, HasDerivAt H (r₀ z * f (r₀ z)) (r₀ z))
    (hr₀ : ∀ z ∈ I, DifferentiableAt ℝ r₀ z)
    (hh : ∀ z ∈ I, DifferentiableAt ℝ (fun s ↦ r₀ s * f (r₀ s)) z)
    (hdθ : ∀ z ∈ I, DifferentiableAt ℝ (deriv θ) z)
    (hode : SolvesTravelingWaveODEOn f g a b₁ b₂ c₁ c₂ lam I r₀ θ) :
    let h := fun s ↦ r₀ s * f (r₀ s)
    ∃ C : ℝ, ∀ z ∈ I,
      lam * H (r₀ z) + (b₁ * c₁ + b₂ * c₂) * h z ^ 2 +
        (c₁ ^ 2 + c₂ ^ 2) * h z ^ 2 * deriv θ z = C := by
  rw [solvesTravelingWaveODEOn_iff] at hode; dsimp only at hode ⊢
  refine const_of_hasDerivAt_zero hI_open hI_conn fun z hz ↦ ?_
  have hd := travelingWave_firstIntegral_hasDerivAt b₁ b₂ c₁ c₂ lam z
    (hH z hz) (hr₀ z hz) (hh z hz) (hdθ z hz)
  dsimp only at hd
  rw [(hode z hz).2.2.2.2, mul_zero] at hd
  exact hd

/-- Explicit `intervalIntegral` realization of `(new12)` with `H(r) = ∫ s₀..r, s f(s) ds`
when `f` is continuous. -/
theorem travelingWave_firstIntegral_intervalIntegral {f g r₀ θ : ℝ → ℝ} {I : Set ℝ}
    (a b₁ b₂ c₁ c₂ lam s₀ : ℝ)
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (hf : Continuous f)
    (hr₀ : ∀ z ∈ I, DifferentiableAt ℝ r₀ z)
    (hh : ∀ z ∈ I, DifferentiableAt ℝ (fun s ↦ r₀ s * f (r₀ s)) z)
    (hdθ : ∀ z ∈ I, DifferentiableAt ℝ (deriv θ) z)
    (hode : SolvesTravelingWaveODEOn f g a b₁ b₂ c₁ c₂ lam I r₀ θ) :
    let h := fun s ↦ r₀ s * f (r₀ s)
    let H := fun r ↦ ∫ s in s₀..r, s * f s
    ∃ C : ℝ, ∀ z ∈ I,
      lam * H (r₀ z) + (b₁ * c₁ + b₂ * c₂) * h z ^ 2 +
        (c₁ ^ 2 + c₂ ^ 2) * h z ^ 2 * deriv θ z = C := by
  have hcont : Continuous (fun s : ℝ ↦ s * f s) := continuous_id.mul hf
  have hfi := travelingWave_firstIntegral a b₁ b₂ c₁ c₂ lam hI_open hI_conn
    (H := fun r ↦ ∫ s in s₀..r, s * f s) (fun z _ ↦
      intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable s₀ (r₀ z))
        hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt)
    hr₀ hh hdθ hode
  dsimp only at hfi ⊢
  exact hfi

/-- Order reduction of `(new11)` via the substitution `ξ = θ'_z`, reducing the second-order
ODE system in `(r₀, θ)` to a system containing only `ξ` and `ξ'`. -/
theorem travelingWave_orderReduction_iff (f g : ℝ → ℝ) (a b₁ b₂ c₁ c₂ lam : ℝ)
    (Z : Set ℝ) (r₀ θ : ℝ → ℝ) :
    let h := fun z ↦ r₀ z * f (r₀ z)
    let ξ := deriv θ
    SolvesTravelingWaveODEOn f g a b₁ b₂ c₁ c₂ lam Z r₀ θ ↔
      ∀ z ∈ Z,
        DifferentiableAt ℝ r₀ z ∧ ContDiffAt ℝ 2 h z ∧ ContDiffAt ℝ 2 θ z ∧
        -r₀ z * (a + lam * ξ z) + (c₁ ^ 2 + c₂ ^ 2) * deriv (deriv h) z -
            h z * ((b₁ + c₁ * ξ z) ^ 2 + (b₂ + c₂ * ξ z) ^ 2) + r₀ z * g (r₀ z) = 0 ∧
          lam * deriv r₀ z + 2 * (b₁ * c₁ + b₂ * c₂) * deriv h z +
            (c₁ ^ 2 + c₂ ^ 2) * (2 * deriv h z * ξ z + h z * deriv ξ z) = 0 :=
  solvesTravelingWaveODEOn_iff f g a b₁ b₂ c₁ c₂ lam Z r₀ θ

/-- Elimination of `ξ = θ'_z` from the first equation of `(new11)` using the first integral
`(new12)` when `(c₁² + c₂²) h(z)² ≠ 0`, yielding an autonomous second-order ODE for `r₀`. -/
theorem travelingWave_eliminate_xi_iff {f g H r₀ θ : ℝ → ℝ}
    {a b₁ b₂ c₁ c₂ lam C z : ℝ}
    (hc_ne : c₁ ^ 2 + c₂ ^ 2 ≠ 0) (hh_ne : r₀ z * f (r₀ z) ≠ 0)
    (hfi : lam * H (r₀ z) + (b₁ * c₁ + b₂ * c₂) * (r₀ z * f (r₀ z)) ^ 2 +
      (c₁ ^ 2 + c₂ ^ 2) * (r₀ z * f (r₀ z)) ^ 2 * deriv θ z = C) :
    let h := fun s ↦ r₀ s * f (r₀ s)
    let D := c₁ ^ 2 + c₂ ^ 2
    let B₀ := b₁ * c₁ + b₂ * c₂
    deriv θ z = (C - lam * H (r₀ z) - B₀ * h z ^ 2) / (D * h z ^ 2) ∧
      ((-r₀ z * (a + lam * deriv θ z) + D * deriv (deriv h) z -
          h z * ((b₁ + c₁ * deriv θ z) ^ 2 + (b₂ + c₂ * deriv θ z) ^ 2) +
          r₀ z * g (r₀ z) = 0) ↔
        (-r₀ z * (a - lam * B₀ / D + lam * (C - lam * H (r₀ z)) / (D * h z ^ 2)) +
          D * deriv (deriv h) z -
          (h z * (b₁ * c₂ - b₂ * c₁) ^ 2 / D + (C - lam * H (r₀ z)) ^ 2 / (D * h z ^ 3)) +
          r₀ z * g (r₀ z) = 0)) := by
  dsimp only
  set h₀ := r₀ z * f (r₀ z)
  set D := c₁ ^ 2 + c₂ ^ 2
  set B₀ := b₁ * c₁ + b₂ * c₂
  have hξ : deriv θ z = (C - lam * H (r₀ z) - B₀ * h₀ ^ 2) / (D * h₀ ^ 2) := by
    field_simp [hc_ne, hh_ne]
    linarith [hfi]
  refine ⟨hξ, ?_⟩
  have hid : -r₀ z * (a + lam * deriv θ z) + D * deriv (deriv (fun s ↦ r₀ s * f (r₀ s))) z -
      h₀ * ((b₁ + c₁ * deriv θ z) ^ 2 + (b₂ + c₂ * deriv θ z) ^ 2) + r₀ z * g (r₀ z) =
      -r₀ z * (a - lam * B₀ / D + lam * (C - lam * H (r₀ z)) / (D * h₀ ^ 2)) +
      D * deriv (deriv (fun s ↦ r₀ s * f (r₀ s))) z -
      (h₀ * (b₁ * c₂ - b₂ * c₁) ^ 2 / D + (C - lam * H (r₀ z)) ^ 2 / (D * h₀ ^ 3)) +
      r₀ z * g (r₀ z) := by
    rw [hξ]
    dsimp only [D, B₀] at hc_ne ⊢
    field_simp [hc_ne, hh_ne]
    ring
  rw [hid]

end Section36TravelingWave

end Papers.arxiv_2512_07382
