module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Cai, Shuixin Fang, Tao Zhou, "Deep
   random difference method for high-dimensional quasilinear parabolic partial differential
   equations", arXiv:2506.20308 (v2), https://arxiv.org/abs/2506.20308v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_20308.Assumptions
public import Papers.arxiv_2506_20308.DiffusionSDE
public import Papers.arxiv_2506_20308.SpaceTimeRegularity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2506_20308.SpaceTimeIto
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.MeasureTheory.Measure.NNReal

/-!
# Error Propagation, Fokker-Planck Adjoint, and Martingale/FBSDE Links (`arXiv:2506.20308v2`)

This module formalizes Sections 2.4–2.6 of `arXiv:2506.20308v2` under standard Lean axioms:
the linearized error PDE, `L^2(ℝ^d)` integration-by-parts duality between the frozen spatial
operator `\mathcal{L}` and its Fokker-Planck formal adjoint `\mathcal{L}^*`, the weighted error
ODE and adjoint error representation at `(0, x₀)`, and exact equivalences between the random
difference formulation, discretized martingale conditions, and the implicit Euler scheme for
forward-backward stochastic differential equations (FBSDEs), together with the continuous-time
Itô martingale property and counterexample for the literal sign in Eq. (33).

## Main declarations

- `Papers.arxiv_2506_20308.linearizedSpatialOp`, `approxError`, `linearizedResidual`,
  `error_pde_eq`: frozen spatial operator `\mathcal{L}`, approximation error `\epsilon`,
  linearized residual `\hat{r}`, and exact error equation `(\partial_t + \mathcal{L})\epsilon =
  \hat{r}`.
- `Papers.arxiv_2506_20308.fokkerPlanckAdjointOp`, `AdjointSpatialIntegrable`,
  `integral_linearizedSpatialOp_mul_eq_adjoint`: Fokker-Planck formal adjoint `\mathcal{L}^*`
  and `L^2(ℝ^d)` integration-by-parts duality.
- `Papers.arxiv_2506_20308.WeightedErrorRegularAt`, `hasDerivAt_weighted_approxError`,
  `fokker_planck_error_repr`, `fokker_planck_error_repr_nonvacuity`: weighted error ODE,
  Fokker-Planck adjoint error representation at `(0, x₀)`, and its concrete 1D heat-kernel joint
  non-vacuity witness.
- `Papers.arxiv_2506_20308.martingaleProcess`, `literalMartingaleProcess`,
  `martingale_increment_integral_eq`, `martingaleProcess_sub_eq_multiLocalItoIntegral`,
  `martingaleProcess_martingale_of_memLp`, `not_martingale_literalMartingaleProcess`,
  `mul_integral_rdmResidual_eq`, `integral_rdmResidual_eq_zero_iff_eulerFBSDE`: repaired
  martingale process, conditional increment identity, continuous-time martingale property via Itô's
  formula, counterexample to the literal `+ \int_0^t f` sign, and equivalences with discretized
  martingale and implicit Euler FBSDE equations.

## Source correspondence

- Section 2.4 (`sec_pathsamp`), equations `(eq_def_rtx)`, `(eq_decompD)`, `(eq_error_eq)`,
  `(eq_dt_vp)`, `(eq_Ladj)`, `(eq_error_eq_lin)`, `(eq_adjpde)`, `(eq_v0x0)`
  (`manuscript_r1.tex:506-594`).
- Section 2.5 (`sec_con_mart`), equations `(eq_mart_cond)`, `(eq_defMt)`, `(eq_mart_cond2)`,
  `(eq0_mart_cond3)`, `(eq_mart_cond3)` (`manuscript_r1.tex:595-631`).
- Section 2.6 (`sec_fbsde`), equation `(eq_EulerFBSDE)` (`manuscript_r1.tex:632-680`).

## Formalization Notes

In `manuscript_r1.tex:604-612`, `(eq_defMt)` and `(eq_mart_cond2)` write
`\mathcal{M}_t := v(t, X_t) + \int_0^t f(s, X_s, v(s, X_s)) \, ds`, which has the opposite sign
on `f` relative to `(eq_pde)` (`\mathcal{D} v = f`), `(eq_bsde)`, `(eq0_mart_cond3)` (`- h f`), and
`(eq_EulerFBSDE)`. `martingaleProcess` and `martingale_increment_integral_eq` use the repaired
`- \int f` sign, while `literalMartingaleProcess` and `not_martingale_literalMartingaleProcess`
preserve and refute the literal `+ \int f` formula; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2506_20308

open MeasureTheory ProbabilityTheory Filter TauCeti TauCeti.Probability
open scoped Topology Interval NNReal ENNReal Matrix.Norms.Frobenius

/-! ### Section 2.4: Linearized Error Equation and Fokker-Planck Adjoint Representation -/

section ErrorPropagation

private lemma contDiff_spatialPartial {d n : ℕ} {G : EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : ContDiff ℝ (n + 1 : ℕ) G) (i : Fin d) : ContDiff ℝ n (spatialPartial i G) := by
  rw [spatialPartial_def]
  exact (hG.fderiv_right (m := n) (by norm_cast)).clm_apply contDiff_const

/-- Linearized spatial convection-diffusion operator `\mathcal{L}` frozen at `v`
(Eq. (23)). -/
noncomputable def linearizedSpatialOp {d q : ℕ}
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (v w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  inner ℝ (μ t x (v t x)) (gradX w t x) +
    (1 / 2 : ℝ) * Matrix.trace (σ t x (v t x) * (σ t x (v t x)).transpose * hessianX w t x)

theorem linearizedSpatialOp_def {d q : ℕ}
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (v w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    linearizedSpatialOp μ σ v w = fun t x ↦
      inner ℝ (μ t x (v t x)) (gradX w t x) +
        (1 / 2 : ℝ) *
          Matrix.trace (σ t x (v t x) * (σ t x (v t x)).transpose * hessianX w t x) := by rfl

@[simp, grind =]
theorem linearizedSpatialOp_apply {d q : ℕ}
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (v w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    linearizedSpatialOp μ σ v w t x =
      inner ℝ (μ t x (v t x)) (gradX w t x) +
        (1 / 2 : ℝ) *
          Matrix.trace (σ t x (v t x) * (σ t x (v t x)).transpose * hessianX w t x) := by rfl

/-- Approximation error `\epsilon(t, x) = \hat{v}(t, x) - v(t, x)` from Eq. (22). -/
def approxError {d : ℕ} (v vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  vHat t x - v t x

theorem approxError_def {d : ℕ} (v vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    approxError v vHat = fun t x ↦ vHat t x - v t x := by rfl

@[simp, grind =]
theorem approxError_apply {d : ℕ} (v vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    approxError v vHat t x = vHat t x - v t x := by rfl

/-- Linearized residual `\hat{r}(t, x) = (\partial_t + \mathcal{L})\hat{v}(t, x) - f(t, x, v(t, x))`
from Eq. (22). -/
noncomputable def linearizedResidual {d q : ℕ}
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (v vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  partialT vHat t x + linearizedSpatialOp μ σ v vHat t x - f t x (v t x)

theorem linearizedResidual_def {d q : ℕ}
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (v vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    linearizedResidual μ σ f v vHat =
      fun t x ↦ partialT vHat t x + linearizedSpatialOp μ σ v vHat t x - f t x (v t x) := by rfl

@[simp, grind =]
theorem linearizedResidual_apply {d q : ℕ}
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (v vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    linearizedResidual μ σ f v vHat t x =
      partialT vHat t x + linearizedSpatialOp μ σ v vHat t x - f t x (v t x) := by rfl

/-- Exact error equation `(\partial_t + \mathcal{L}) \epsilon(t, x) = \hat{r}(t, x)` from
Eq. (24). -/
theorem error_pde_eq {d q : ℕ}
    {μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {v vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hpde : quasilinearOp μ σ v t x = f t x (v t x))
    (hv_t : DifferentiableAt ℝ (fun s ↦ v s x) t)
    (hvHat_t : DifferentiableAt ℝ (fun s ↦ vHat s x) t)
    (hv_x : ContDiff ℝ 2 (v t)) (hvHat_x : ContDiff ℝ 2 (vHat t)) :
    partialT (approxError v vHat) t x + linearizedSpatialOp μ σ v (approxError v vHat) t x =
      linearizedResidual μ σ f v vHat t x := by
  have hpt : partialT (approxError v vHat) t x = partialT vHat t x - partialT v t x := by
    simp only [partialT_apply, approxError_apply]; exact deriv_sub hvHat_t hv_t
  have hdv : Differentiable ℝ (v t) := (hv_x.of_le (by norm_num)).differentiable one_ne_zero
  have hdvH : Differentiable ℝ (vHat t) := (hvHat_x.of_le (by norm_num)).differentiable one_ne_zero
  have hgrad : gradX (approxError v vHat) t x = gradX vHat t x - gradX v t x := by
    ext i; simp only [gradX_apply, PiLp.sub_apply, approxError_def]
    change fderiv ℝ (vHat t - v t) x _ = _
    rw [fderiv_sub (hdvH x) (hdv x), sub_apply]
  have hhess : hessianX (approxError v vHat) t x = hessianX vHat t x - hessianX v t x := by
    ext i j; simp only [hessianX_apply, Matrix.sub_apply]
    have hsub1 : spatialPartial j (approxError v vHat t) =
        spatialPartial j (vHat t) - spatialPartial j (v t) := by
      ext y; simp only [spatialPartial_apply, Pi.sub_apply, approxError_def]
      change fderiv ℝ (vHat t - v t) y _ = _
      rw [fderiv_sub (hdvH y) (hdv y), sub_apply]
    rw [hsub1, spatialPartial_apply, fderiv_sub
      ((contDiff_spatialPartial (n := 1) hvHat_x j).differentiable one_ne_zero x)
      ((contDiff_spatialPartial (n := 1) hv_x j).differentiable one_ne_zero x),
      sub_apply]
    simp only [spatialPartial_apply]
  rw [quasilinearOp_apply, add_assoc] at hpde
  simp only [linearizedSpatialOp_apply, linearizedResidual_apply, hpt, hgrad, hhess,
    inner_sub_right, mul_sub, Matrix.trace_sub]
  linarith

/-- Fokker-Planck formal `L^2(ℝ^d)` adjoint operator `\mathcal{L}^* p(t, x)` from Eq. (26)
and Eq. (28). -/
noncomputable def fokkerPlanckAdjointOp {d q : ℕ}
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (v p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -∑ i : Fin d, spatialPartial i (fun y ↦ μ t y (v t y) i * p t y) x +
    (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
      spatialPartial i (spatialPartial j
        (fun y ↦ (σ t y (v t y) * (σ t y (v t y)).transpose) i j * p t y)) x

theorem fokkerPlanckAdjointOp_def {d q : ℕ}
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (v p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    fokkerPlanckAdjointOp μ σ v p = fun t x ↦
      -∑ i : Fin d, spatialPartial i (fun y ↦ μ t y (v t y) i * p t y) x +
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
          spatialPartial i (spatialPartial j
            (fun y ↦ (σ t y (v t y) * (σ t y (v t y)).transpose) i j * p t y)) x := by rfl

@[simp, grind =]
theorem fokkerPlanckAdjointOp_apply {d q : ℕ}
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (v p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fokkerPlanckAdjointOp μ σ v p t x =
      -∑ i : Fin d, spatialPartial i (fun y ↦ μ t y (v t y) i * p t y) x +
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
          spatialPartial i (spatialPartial j
            (fun y ↦ (σ t y (v t y) * (σ t y (v t y)).transpose) i j * p t y)) x := by rfl

private lemma spatialPartial_ibp_volume {d : ℕ} {w u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : Differentiable ℝ w) (hu : Differentiable ℝ u) (i : Fin d)
    (h_wu : Integrable (fun x ↦ w x * u x))
    (h_dwu : Integrable (fun x ↦ spatialPartial i w x * u x))
    (h_wdu : Integrable (fun x ↦ w x * spatialPartial i u x)) :
    ∫ x, spatialPartial i w x * u x = -∫ x, w x * spatialPartial i u x := by
  rcases d with _ | n
  · exact i.elim0
  let e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵐ ℝ × (Fin n → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i)
  have he_add : ∀ (s : ℝ) (y : Fin n → ℝ),
      e.symm (s, y) = e.symm (0, y) + s • EuclideanSpace.single i 1 := fun s y ↦ by
    ext k
    simp only [e, MeasurableEquiv.trans_symm, MeasurableEquiv.trans_apply,
      MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp,
      MeasurableEquiv.piFinSuccAbove_symm_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
      WithLp.ofLp_toLp, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    obtain rfl | ⟨j, rfl⟩ := i.eq_self_or_eq_succAbove k <;> simp
  have mp : MeasurePreserving e.symm
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)))
      (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) :=
    (PiLp.volume_preserving_toLp (Fin (n + 1))).comp
      ((volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm)
  have emb := e.symm.measurableEmbedding
  have hp_wu := ((mp.integrable_comp_emb emb).mpr h_wu).swap
  have hp_dwu := (mp.integrable_comp_emb emb).mpr h_dwu
  have hp_wdu := (mp.integrable_comp_emb emb).mpr h_wdu
  rw [← mp.integral_comp emb, ← mp.integral_comp emb]
  change (∫ p, ((fun x ↦ spatialPartial i w x * u x) ∘ e.symm) p ∂_) =
    -∫ p, ((fun x ↦ w x * spatialPartial i u x) ∘ e.symm) p ∂_
  rw [integral_prod_symm _ hp_dwu, integral_prod_symm _ hp_wdu, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [hp_wu.prod_right_ae, hp_dwu.swap.prod_right_ae, hp_wdu.swap.prod_right_ae]
    with y hy_wu hy_dwu hy_wdu
  have hd_slice : ∀ (g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ), Differentiable ℝ g → ∀ s : ℝ,
      HasDerivAt (fun r ↦ g (e.symm (r, y)))
        (spatialPartial i g (e.symm (s, y))) s := fun g hg s ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ e.symm (0, y) +
        r • EuclideanSpace.single i 1) (EuclideanSpace.single i 1) s := by
      simpa using ((hasDerivAt_id s).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add
        (e.symm (0, y))
    have hc := (hg (e.symm (s, y))).hasFDerivAt.comp_hasDerivAt s
      (by simpa [← he_add] using hlin)
    simpa [Function.comp_def, spatialPartial_apply] using hc
  have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun r ↦ u (e.symm (r, y)))
    (u' := fun r ↦ spatialPartial i u (e.symm (r, y)))
    (v := fun r ↦ w (e.symm (r, y)))
    (v' := fun r ↦ spatialPartial i w (e.symm (r, y)))
    (fun r _ ↦ hd_slice u hu r) (fun r _ ↦ hd_slice w hw r)
    (by simpa [Pi.mul_def, Function.comp_def, mul_comm] using hy_dwu)
    (by simpa [Pi.mul_def, Function.comp_def, mul_comm] using hy_wdu)
    (by simpa [Pi.mul_def, Function.comp_def, mul_comm] using hy_wu)
  simpa [Pi.mul_def, Function.comp_def, mul_comm] using hibp

/-- Spatial smoothness and `L^1(ℝ^d)` decay ensuring `L^2` integration-by-parts duality between
`\mathcal{L}` and `\mathcal{L}^*` at time `t` (Eq. (26)). -/
structure AdjointSpatialIntegrable {d q : ℕ}
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (v ε p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) : Prop where
  /-- Spatial `C^2` regularity of `ε(t, ·)`. -/
  contDiff_ε : ContDiff ℝ 2 (ε t)
  /-- Differentiability of the drift-weighted density `x ↦ μ_i(t, x, v(t, x)) p(t, x)`. -/
  diff_μp : ∀ i : Fin d, Differentiable ℝ (fun x ↦ μ t x (v t x) i * p t x)
  /-- Spatial `C^2` regularity of the diffusion-weighted density
  `x ↦ (σ σ^\top)_{ij}(t, x, v(t, x)) p(t, x)`. -/
  contDiff_ap : ∀ i j : Fin d,
    ContDiff ℝ 2 (fun x ↦ (σ t x (v t x) * (σ t x (v t x)).transpose) i j * p t x)
  /-- Integrability of `ε(t, ·) μ_i p(t, ·)`. -/
  int_μ0 : ∀ i, Integrable (fun x ↦ ε t x * (μ t x (v t x) i * p t x))
  /-- Integrability of `\partial_{x_i} ε(t, ·) μ_i p(t, ·)`. -/
  int_μ1 : ∀ i, Integrable (fun x ↦ spatialPartial i (ε t) x * (μ t x (v t x) i * p t x))
  /-- Integrability of `ε(t, ·) \partial_{x_i}(μ_i p(t, ·))`. -/
  int_μ2 : ∀ i, Integrable (fun x ↦ ε t x * spatialPartial i (fun y ↦ μ t y (v t y) i * p t y) x)
  /-- Integrability of `\partial_{x_i} ε(t, ·) (σ σ^\top)_{ij} p(t, ·)`. -/
  int_a0 : ∀ i j, Integrable (fun x ↦ spatialPartial i (ε t) x *
    ((σ t x (v t x) * (σ t x (v t x)).transpose) i j * p t x))
  /-- Integrability of `\partial_{x_j} \partial_{x_i} ε(t, ·) (σ σ^\top)_{ij} p(t, ·)`. -/
  int_a1 : ∀ i j, Integrable (fun x ↦ spatialPartial j (spatialPartial i (ε t)) x *
    ((σ t x (v t x) * (σ t x (v t x)).transpose) i j * p t x))
  /-- Integrability of `\partial_{x_i} ε(t, ·) \partial_{x_j}((σ σ^\top)_{ij} p(t, ·))`. -/
  int_a2 : ∀ i j, Integrable (fun x ↦ spatialPartial i (ε t) x *
    spatialPartial j (fun y ↦ (σ t y (v t y) * (σ t y (v t y)).transpose) i j * p t y) x)
  /-- Integrability of `ε(t, ·) \partial_{x_j}((σ σ^\top)_{ij} p(t, ·))`. -/
  int_a3 : ∀ i j, Integrable (fun x ↦ ε t x *
    spatialPartial j (fun y ↦ (σ t y (v t y) * (σ t y (v t y)).transpose) i j * p t y) x)
  /-- Integrability of `ε(t, ·) \partial_{x_i} \partial_{x_j}((σ σ^\top)_{ij} p(t, ·))`. -/
  int_a4 : ∀ i j, Integrable (fun x ↦ ε t x * spatialPartial i (spatialPartial j
    (fun y ↦ (σ t y (v t y) * (σ t y (v t y)).transpose) i j * p t y)) x)

/-- Integration-by-parts duality `\int (\mathcal{L} \epsilon) p \, dx = \int \epsilon
(\mathcal{L}^* p) \, dx` (Eq. (26)). -/
theorem integral_linearizedSpatialOp_mul_eq_adjoint {d q : ℕ}
    {μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ}
    {v ε p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ}
    (h : AdjointSpatialIntegrable μ σ v ε p t) :
    ∫ x, linearizedSpatialOp μ σ v ε t x * p t x =
      ∫ x, ε t x * fokkerPlanckAdjointOp μ σ v p t x := by
  have hε0 : Differentiable ℝ (ε t) := (h.contDiff_ε.of_le (by norm_num)).differentiable one_ne_zero
  have hε1 : ∀ i, Differentiable ℝ (spatialPartial i (ε t)) := fun i ↦
    (contDiff_spatialPartial (n := 1) h.contDiff_ε i).differentiable one_ne_zero
  let dL (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :=
    spatialPartial i (ε t) x * (μ t x (v t x) i * p t x)
  let dR (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :=
    -(ε t x * spatialPartial i (fun y ↦ μ t y (v t y) i * p t y) x)
  let aL (ij : Fin d × Fin d) (x : EuclideanSpace ℝ (Fin d)) :=
    spatialPartial ij.2 (spatialPartial ij.1 (ε t)) x *
      ((σ t x (v t x) * (σ t x (v t x)).transpose) ij.1 ij.2 * p t x)
  let aR (ij : Fin d × Fin d) (x : EuclideanSpace ℝ (Fin d)) :=
    ε t x * spatialPartial ij.1 (spatialPartial ij.2
      (fun y ↦ (σ t y (v t y) * (σ t y (v t y)).transpose) ij.1 ij.2 * p t y)) x
  have hl_eq : (fun x ↦ linearizedSpatialOp μ σ v ε t x * p t x) =
      fun x ↦ (∑ i : Fin d, dL i x) + (1 / 2 : ℝ) * ∑ ij : Fin d × Fin d, aL ij x := by
    ext x
    simp only [linearizedSpatialOp_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, star_trivial, gradX_apply, spatialPartial_apply, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, hessianX_apply, Fintype.sum_prod_type, add_mul, Finset.sum_mul,
      Finset.mul_sum, dL, aL]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by ring
    · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ by ring
  have hr_eq : (fun x ↦ ε t x * fokkerPlanckAdjointOp μ σ v p t x) =
      fun x ↦ (∑ i : Fin d, dR i x) + (1 / 2 : ℝ) * ∑ ij : Fin d × Fin d, aR ij x := by
    ext x
    simp only [fokkerPlanckAdjointOp_apply, Fintype.sum_prod_type, mul_add, mul_neg,
      Finset.mul_sum, Finset.sum_neg_distrib, mul_left_comm, dR, aR]
  have hint_dL : Integrable (fun x ↦ ∑ i : Fin d, dL i x) :=
    integrable_finsetSum _ fun i _ ↦ h.int_μ1 i
  have hint_aL : Integrable (fun x ↦ (1 / 2 : ℝ) * ∑ ij : Fin d × Fin d, aL ij x) :=
    (integrable_finsetSum _ fun ij _ ↦ h.int_a1 ij.1 ij.2).const_mul _
  have hint_dR : Integrable (fun x ↦ ∑ i : Fin d, dR i x) :=
    integrable_finsetSum _ fun i _ ↦ (h.int_μ2 i).neg
  have hint_aR : Integrable (fun x ↦ (1 / 2 : ℝ) * ∑ ij : Fin d × Fin d, aR ij x) :=
    (integrable_finsetSum _ fun ij _ ↦ h.int_a4 ij.1 ij.2).const_mul _
  rw [hl_eq, hr_eq, integral_add hint_dL hint_aL, integral_add hint_dR hint_aR,
    integral_finsetSum _ fun i _ ↦ h.int_μ1 i,
    integral_finsetSum _ fun i _ ↦ by simpa [dR] using (h.int_μ2 i).neg,
    integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun ij _ ↦ h.int_a1 ij.1 ij.2,
    integral_finsetSum _ fun ij _ ↦ h.int_a4 ij.1 ij.2]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [dL, dR]; rw [integral_neg]
    exact spatialPartial_ibp_volume hε0 (h.diff_μp i) i (h.int_μ0 i) (h.int_μ1 i) (h.int_μ2 i)
  · congr 1
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    let aij := fun y ↦ (σ t y (v t y) * (σ t y (v t y)).transpose) ij.1 ij.2 * p t y
    have ha0 : Differentiable ℝ aij :=
      ((h.contDiff_ap ij.1 ij.2).of_le (by norm_num)).differentiable one_ne_zero
    have ha1 : Differentiable ℝ (spatialPartial ij.2 aij) :=
      (contDiff_spatialPartial (n := 1) (h.contDiff_ap ij.1 ij.2) ij.2).differentiable one_ne_zero
    dsimp only [aL, aR]
    rw [spatialPartial_ibp_volume (hε1 ij.1) ha0 ij.2
        (h.int_a0 ij.1 ij.2) (h.int_a1 ij.1 ij.2) (h.int_a2 ij.1 ij.2),
      spatialPartial_ibp_volume hε0 ha1 ij.1
        (h.int_a3 ij.1 ij.2) (h.int_a2 ij.1 ij.2) (h.int_a4 ij.1 ij.2), neg_neg]

/-- Local time-space regularity and dominated-derivative conditions at time `t` for differentiating
`\int \epsilon(t, x) p(t, x) \, dx` under the integral sign (Eq. (25)). -/
structure WeightedErrorRegularAt {d q : ℕ}
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (v vHat p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) : Prop where
  /-- Spatial `C^2` regularity of `v(t, ·)`. -/
  contDiff_v : ContDiff ℝ 2 (v t)
  /-- Spatial `C^2` regularity of `vHat(t, ·)`. -/
  contDiff_vHat : ContDiff ℝ 2 (vHat t)
  /-- Spatial integration-by-parts hypotheses for `approxError v vHat` and `p` at time `t`. -/
  adjoint_int : AdjointSpatialIntegrable μ σ v (approxError v vHat) p t
  /-- Spatial integrability of `ε(t, ·) p(t, ·)`. -/
  int_εp : Integrable (fun x ↦ approxError v vHat t x * p t x)
  /-- Spatial integrability of `(\partial_t ε)(t, ·) p(t, ·)`. -/
  int_dt_ε : Integrable (fun x ↦ partialT (approxError v vHat) t x * p t x)
  /-- Spatial integrability of `ε(t, ·) (\partial_t p)(t, ·)`. -/
  int_dt_p : Integrable (fun x ↦ approxError v vHat t x * partialT p t x)
  /-- Spatial integrability of `\hat{r}(t, ·) p(t, ·)`. -/
  int_rp : Integrable (fun x ↦ linearizedResidual μ σ f v vHat t x * p t x)
  /-- Local integrable dominating function in a neighborhood of `t` for Leibniz differentiation. -/
  dom_deriv : ∃ U ∈ 𝓝 t, ∃ B : EuclideanSpace ℝ (Fin d) → ℝ, Integrable B ∧
    (∀ s ∈ U, AEStronglyMeasurable (fun x ↦ approxError v vHat s x * p s x) volume) ∧
    (∀ s ∈ U, ∀ x, DifferentiableAt ℝ (fun r ↦ v r x) s ∧
      DifferentiableAt ℝ (fun r ↦ vHat r x) s ∧ DifferentiableAt ℝ (fun r ↦ p r x) s) ∧
    (∀ s ∈ U, ∀ x,
      |partialT (approxError v vHat) s x * p s x + approxError v vHat s x * partialT p s x| ≤ B x)

/-- Weighted error ODE `\partial_t \int \epsilon p \, dx = \int \hat{r} p \, dx +
\int \epsilon (\partial_t p - \mathcal{L}^* p) \, dx` (Eq. (25),
Eq. (27)). -/
theorem hasDerivAt_weighted_approxError {d q : ℕ}
    {μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {v vHat p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ}
    (hpde : ∀ x, quasilinearOp μ σ v t x = f t x (v t x))
    (hreg : WeightedErrorRegularAt μ σ f v vHat p t) :
    HasDerivAt (fun s ↦ ∫ x, approxError v vHat s x * p s x)
      ((∫ x, linearizedResidual μ σ f v vHat t x * p t x) +
        ∫ x, approxError v vHat t x * (partialT p t x - fokkerPlanckAdjointOp μ σ v p t x)) t := by
  obtain ⟨U, hU, B, hB, hmeas, hdiff_s, hbound⟩ := hreg.dom_deriv
  have ht_mem : t ∈ U := mem_of_mem_nhds hU
  have hdom := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hU
    (eventually_of_mem hU hmeas) hreg.int_εp
    (hreg.int_dt_ε.add hreg.int_dt_p).aestronglyMeasurable
    (ae_of_all _ fun x s hs ↦ (Real.norm_eq_abs _).trans_le (hbound s hs x)) hB
    (ae_of_all _ fun x s hs ↦ by
      obtain ⟨hv_s, hvH_s, hp_s⟩ := hdiff_s s hs x
      have hsub : HasDerivAt (fun r ↦ approxError v vHat r x)
          (partialT (approxError v vHat) s x) s := by
        rw [partialT_apply]
        change HasDerivAt (fun r ↦ vHat r x - v r x) (deriv (fun r ↦ vHat r x - v r x) s) s
        rw [deriv_fun_sub hvH_s hv_s]
        exact hvH_s.hasDerivAt.sub hv_s.hasDerivAt
      have hp : HasDerivAt (fun r ↦ p r x) (partialT p s x) s := by
        simpa [partialT_apply] using hp_s.hasDerivAt
      exact hsub.mul hp)).2
  have hadj := integral_linearizedSpatialOp_mul_eq_adjoint hreg.adjoint_int
  have hint_Lε : Integrable (fun x ↦
      linearizedSpatialOp μ σ v (approxError v vHat) t x * p t x) := by
    have heq : (fun x ↦ linearizedSpatialOp μ σ v (approxError v vHat) t x * p t x) =
        (fun x ↦ ∑ i : Fin d, spatialPartial i (approxError v vHat t) x *
          (μ t x (v t x) i * p t x)) +
        fun x ↦ (1 / 2 : ℝ) * ∑ ij : Fin d × Fin d,
          spatialPartial ij.2 (spatialPartial ij.1 (approxError v vHat t)) x *
            ((σ t x (v t x) * (σ t x (v t x)).transpose) ij.1 ij.2 * p t x) := by
      ext x
      simp only [linearizedSpatialOp_apply, Pi.add_apply, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, star_trivial, gradX_apply, spatialPartial_apply, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, hessianX_apply, Fintype.sum_prod_type, add_mul, Finset.sum_mul,
        Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ by ring
      · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun k _ ↦ by ring
    rw [heq]
    exact (integrable_finsetSum _ fun i _ ↦ hreg.adjoint_int.int_μ1 i).add
      ((integrable_finsetSum _ fun ij _ ↦ hreg.adjoint_int.int_a1 ij.1 ij.2).const_mul _)
  have hint_εLadj : Integrable (fun x ↦
      approxError v vHat t x * fokkerPlanckAdjointOp μ σ v p t x) := by
    have heq : (fun x ↦ approxError v vHat t x * fokkerPlanckAdjointOp μ σ v p t x) =
        (fun x ↦ ∑ i : Fin d, -(approxError v vHat t x *
          spatialPartial i (fun y ↦ μ t y (v t y) i * p t y) x)) +
        fun x ↦ (1 / 2 : ℝ) * ∑ ij : Fin d × Fin d, approxError v vHat t x *
          spatialPartial ij.1 (spatialPartial ij.2
            (fun y ↦ (σ t y (v t y) * (σ t y (v t y)).transpose) ij.1 ij.2 * p t y)) x := by
      ext x
      simp [fokkerPlanckAdjointOp_apply, Fintype.sum_prod_type, mul_add, mul_neg, Finset.mul_sum,
        mul_left_comm]
    rw [heq]
    exact (integrable_finsetSum _ fun i _ ↦ (hreg.adjoint_int.int_μ2 i).neg).add
      ((integrable_finsetSum _ fun ij _ ↦ hreg.adjoint_int.int_a4 ij.1 ij.2).const_mul _)
  have hpde_err : (fun x ↦ partialT (approxError v vHat) t x * p t x) =
      fun x ↦ linearizedResidual μ σ f v vHat t x * p t x -
        linearizedSpatialOp μ σ v (approxError v vHat) t x * p t x := by
    ext x
    obtain ⟨hv_s, hvH_s, _⟩ := hdiff_s t ht_mem x
    have he := error_pde_eq (hpde x) hv_s hvH_s hreg.contDiff_v hreg.contDiff_vHat
    linear_combination p t x * he
  have hdt_eq : (∫ x, (partialT (approxError v vHat) t x * p t x +
      approxError v vHat t x * partialT p t x)) =
      (∫ x, linearizedResidual μ σ f v vHat t x * p t x) +
        ∫ x, approxError v vHat t x * (partialT p t x - fokkerPlanckAdjointOp μ σ v p t x) := by
    have hadd : ∫ x, (partialT (approxError v vHat) t x * p t x +
        approxError v vHat t x * partialT p t x) =
        (∫ x, partialT (approxError v vHat) t x * p t x) +
          ∫ x, approxError v vHat t x * partialT p t x :=
      integral_add hreg.int_dt_ε hreg.int_dt_p
    have hsub_err : (∫ x, partialT (approxError v vHat) t x * p t x) =
        (∫ x, linearizedResidual μ σ f v vHat t x * p t x) -
          ∫ x, linearizedSpatialOp μ σ v (approxError v vHat) t x * p t x := by
      rw [hpde_err]
      exact integral_sub hreg.int_rp hint_Lε
    have hsub_adj : ∫ x, approxError v vHat t x *
        (partialT p t x - fokkerPlanckAdjointOp μ σ v p t x) =
        (∫ x, approxError v vHat t x * partialT p t x) -
          ∫ x, approxError v vHat t x * fokkerPlanckAdjointOp μ σ v p t x := by
      simp_rw [mul_sub]; exact integral_sub hreg.int_dt_p hint_εLadj
    rw [hadd, hsub_err, hadj, hsub_adj]
    ring
  rwa [hdt_eq] at hdom

/-- Fokker-Planck adjoint error representation at `(0, x₀)` (Eq. (28),
Eq. (29)). -/
theorem fokker_planck_error_repr {d q : ℕ}
    {μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {v vHat p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {T : ℝ} (hT : 0 < T)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (hpde : ∀ t ∈ Set.Ioo 0 T, ∀ x, quasilinearOp μ σ v t x = f t x (v t x))
    (hadj_pde : ∀ t ∈ Set.Ioo 0 T, ∀ x, partialT p t x - fokkerPlanckAdjointOp μ σ v p t x = 0)
    (hdirac : Tendsto (fun t ↦ ∫ x, approxError v vHat t x * p t x)
      (𝓝[>] 0) (𝓝 (approxError v vHat 0 x₀)))
    (hcont_T : ContinuousWithinAt (fun t ↦ ∫ x, approxError v vHat t x * p t x) (Set.Icc 0 T) T)
    (hreg : ∀ t ∈ Set.Ioo 0 T, WeightedErrorRegularAt μ σ f v vHat p t)
    (hint_res : IntervalIntegrable
      (fun s ↦ ∫ x, linearizedResidual μ σ f v vHat s x * p s x) volume 0 T) :
    approxError v vHat 0 x₀ =
      (∫ x, approxError v vHat T x * p T x) -
        ∫ s in (0 : ℝ)..T, ∫ x, linearizedResidual μ σ f v vHat s x * p s x := by
  let W : ℝ → ℝ := fun s ↦ ∫ x, approxError v vHat s x * p s x
  let Φ : ℝ → ℝ := fun s ↦ if s = 0 then approxError v vHat 0 x₀ else W s
  have hΦ_deriv : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt Φ (∫ x, linearizedResidual μ σ f v vHat t x * p t x) t := by
    intro t ht
    have hd := hasDerivAt_weighted_approxError (hpde t ht) (hreg t ht)
    simp only [hadj_pde t ht, mul_zero, integral_zero, add_zero] at hd
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact ite_eq_right hs.1.ne'
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 T) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · have h0_eq : Φ =ᶠ[𝓝[>] (0 : ℝ)] W :=
        eventually_nhdsWithin_of_forall fun s (hs : 0 < s) ↦ ite_eq_right hs.ne'
      have htend_Ioi : Tendsto Φ (𝓝[>] 0) (𝓝 (Φ 0)) := by
        simpa [Φ] using hdirac.congr' h0_eq.symm
      have h_ici : ContinuousWithinAt Φ (Set.Ici 0) 0 :=
        continuousWithinAt_Ioi_iff_Ici.mp htend_Ioi
      exact h_ici.mono Set.Icc_subset_Ici_self
    · rcases eq_or_lt_of_le ht.2 with rfl | htT
      · exact hcont_T.congr_of_eventuallyEq
          (by filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hT)] with s (hs : 0 < s)
              exact ite_eq_right hs.ne')
          (ite_eq_right hT.ne')
      · exact (hΦ_deriv t ⟨ht0, htT⟩).continuousAt.continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT.le hΦ_cont
    (fun t ht ↦ (hΦ_deriv t ht).hasDerivWithinAt) hint_res
  simp only [Φ, ↓reduceIte, ite_eq_right hT.ne', W] at hftc
  linarith

private noncomputable def heatKernel1D (t y : ℝ) : ℝ :=
  Real.exp (-y ^ 2 / (2 * t)) / Real.sqrt (2 * Real.pi * t)

private lemma heatKernel1D_eq_gaussianPDFReal {t : ℝ} (ht : 0 < t) (y : ℝ) :
    heatKernel1D t y = gaussianPDFReal 0 (Real.toNNReal t) y := by
  have hdef := congrFun (gaussianPDFReal_def 0 (Real.toNNReal t)) y
  rw [heatKernel1D, hdef, Real.coe_toNNReal t ht.le, sub_zero, div_eq_inv_mul]

private lemma heatKernel1D_hasDerivAt_time {t : ℝ} (ht : 0 < t) (y : ℝ) :
    HasDerivAt (fun s ↦ heatKernel1D s y)
      ((1 / 2 : ℝ) * (y ^ 2 / t ^ 2 - 1 / t) * heatKernel1D t y) t := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi_ne : 2 * Real.pi * t ≠ 0 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * t) := by positivity
  have hnum := ((hasDerivAt_inv ht.ne').const_mul (-y ^ 2 / 2)).exp
  have hden := ((hasDerivAt_id t).const_mul (2 * Real.pi)).sqrt h2pi_ne
  have hq := hnum.div hden hsqrt_pos.ne'
  have heq : ((fun s : ℝ ↦ Real.exp ((-y ^ 2 / 2) * s⁻¹)) /
      fun s ↦ Real.sqrt (2 * Real.pi * id s)) = fun s ↦ heatKernel1D s y := by
    ext s; simp only [Pi.div_apply, heatKernel1D, id_eq]; congr 2; ring
  rw [heq] at hq
  convert hq using 1
  dsimp only [heatKernel1D, id_eq]
  field_simp [ht.ne', hsqrt_pos.ne', hpi.ne']
  rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * t * Real.pi)]; ring

private lemma heatKernel1D_hasDerivAt_space {t : ℝ} (ht : 0 < t) (y : ℝ) :
    HasDerivAt (fun r ↦ heatKernel1D t r) ((-y / t) * heatKernel1D t y) y := by
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * t) := by positivity
  have hexp := (((hasDerivAt_pow 2 y).const_mul (-(2 * t)⁻¹)).exp).div_const
    (Real.sqrt (2 * Real.pi * t))
  have heq : (fun r ↦ Real.exp (-(2 * t)⁻¹ * r ^ 2) / Real.sqrt (2 * Real.pi * t)) =
      fun r ↦ heatKernel1D t r := by
    ext r; dsimp only [heatKernel1D]; congr 2; ring
  rw [heq] at hexp
  convert hexp using 1
  dsimp only [heatKernel1D]
  field_simp [ht.ne', hsqrt_pos.ne']
  ring

private lemma heatKernel1D_deriv_hasDerivAt_space {t : ℝ} (ht : 0 < t) (y : ℝ) :
    HasDerivAt (fun r ↦ (-r / t) * heatKernel1D t r)
      ((y ^ 2 / t ^ 2 - 1 / t) * heatKernel1D t y) y := by
  have h1 : HasDerivAt (fun r : ℝ ↦ -r / t) (-1 / t) y := by
    simpa [neg_div] using ((hasDerivAt_id y).neg.div_const t)
  convert h1.mul (heatKernel1D_hasDerivAt_space ht y) using 1
  ring

private lemma spatialPartial_coord0_of_hasDerivAt {w : ℝ → ℝ} {w' : ℝ}
    {x : EuclideanSpace ℝ (Fin 1)} (hw : HasDerivAt w w' (x 0)) :
    spatialPartial 0 (fun z : EuclideanSpace ℝ (Fin 1) ↦ w (z 0)) x = w' := by
  let L₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hf := hw.comp_hasFDerivAt x L₀.hasFDerivAt
  rw [spatialPartial_apply, show (fun z : EuclideanSpace ℝ (Fin 1) ↦ w (z 0)) = w ∘ L₀ from rfl,
    hf.fderiv]
  simp [L₀]

private noncomputable def lift1MeasEquiv : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
  (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))

private lemma measurePreserving_lift1MeasEquiv :
    MeasurePreserving lift1MeasEquiv volume volume :=
  (PiLp.volume_preserving_toLp (Fin 1)).comp (volume_preserving_funUnique (Fin 1) ℝ).symm

private lemma integrable_coord0_of_real {g : ℝ → ℝ} (hg : Integrable g) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ g (x 0)) := by
  have hmp := measurePreserving_lift1MeasEquiv
  have hcomp : (fun x : EuclideanSpace ℝ (Fin 1) ↦ g (x 0)) ∘ lift1MeasEquiv = g := by
    ext r; simp [lift1MeasEquiv]
  exact (hmp.integrable_comp_emb lift1MeasEquiv.measurableEmbedding).mp (hcomp ▸ hg)

private lemma integral_coord0_eq_real (g : ℝ → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin 1), g (x 0) = ∫ r : ℝ, g r := by
  have hmp := measurePreserving_lift1MeasEquiv
  rw [← hmp.integral_comp lift1MeasEquiv.measurableEmbedding]
  exact integral_congr_ae (ae_of_all _ fun r ↦ by simp [lift1MeasEquiv])

/-- **Joint Non-Vacuity Theorem**: concrete non-degenerate `d = 1, q = 1, T = 1` heat-kernel
witness (`μ = 0`, `σ = 1`, `f = 0`, `v = 0`, `vHat = 1`, `x₀ = 0`, and 1D Gaussian fundamental
solution `p`) simultaneously satisfying every hypothesis of `fokker_planck_error_repr` and
`WeightedErrorRegularAt`, with non-zero initial error `approxError v vHat 0 x₀ = 1 > 0` and the
exact adjoint representation identity. -/
theorem fokker_planck_error_repr_nonvacuity :
    let μ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) := fun _ _ _ ↦ 0
    let σ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ _ ↦ 1
    let f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun _ _ _ ↦ 0
    let v : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 0
    let vHat : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 1
    let x₀ : EuclideanSpace ℝ (Fin 1) := 0
    let p : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t x ↦
      if 0 < t then Real.exp (-(x 0) ^ 2 / (2 * t)) / Real.sqrt (2 * Real.pi * t) else 0
    (0 : ℝ) < 1 ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x, quasilinearOp μ σ v t x = f t x (v t x)) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x, partialT p t x - fokkerPlanckAdjointOp μ σ v p t x = 0) ∧
      Tendsto (fun t ↦ ∫ x, approxError v vHat t x * p t x)
        (𝓝[>] 0) (𝓝 (approxError v vHat 0 x₀)) ∧
      ContinuousWithinAt (fun t ↦ ∫ x, approxError v vHat t x * p t x) (Set.Icc 0 1) 1 ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, WeightedErrorRegularAt μ σ f v vHat p t) ∧
      IntervalIntegrable
        (fun s ↦ ∫ x, linearizedResidual μ σ f v vHat s x * p s x) volume 0 1 ∧
      0 < approxError v vHat 0 x₀ ∧
      approxError v vHat 0 x₀ =
        (∫ x, approxError v vHat 1 x * p 1 x) -
          ∫ s in (0 : ℝ)..1, ∫ x, linearizedResidual μ σ f v vHat s x * p s x := by
  intro μ σ f v vHat x₀ p
  let L₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hp_eq : ∀ {t : ℝ}, 0 < t → ∀ x : EuclideanSpace ℝ (Fin 1), p t x = heatKernel1D t (x 0) :=
    fun ht x ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h
  have hp_dt : ∀ {t : ℝ}, 0 < t → ∀ x : EuclideanSpace ℝ (Fin 1),
      HasDerivAt (fun s ↦ p s x)
        ((1 / 2 : ℝ) * ((x 0) ^ 2 / t ^ 2 - 1 / t) * heatKernel1D t (x 0)) t := by
    intro t ht x
    refine (heatKernel1D_hasDerivAt_time ht (x 0)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s (hs : 0 < s)
    exact ite_eq_left_iff.mpr fun h ↦ absurd hs h
  have hp_dx1 : ∀ {t : ℝ}, 0 < t → ∀ x : EuclideanSpace ℝ (Fin 1),
      spatialPartial 0 (p t) x = (-(x 0) / t) * heatKernel1D t (x 0) := by
    intro t ht x
    rw [show p t = fun z : EuclideanSpace ℝ (Fin 1) ↦ heatKernel1D t (z 0) from
      funext (hp_eq ht)]
    exact spatialPartial_coord0_of_hasDerivAt (heatKernel1D_hasDerivAt_space ht (x 0))
  have hp_dx2 : ∀ {t : ℝ}, 0 < t → ∀ x : EuclideanSpace ℝ (Fin 1),
      spatialPartial 0 (spatialPartial 0 (p t)) x =
        ((x 0) ^ 2 / t ^ 2 - 1 / t) * heatKernel1D t (x 0) := by
    intro t ht x
    rw [show spatialPartial 0 (p t) = fun z : EuclideanSpace ℝ (Fin 1) ↦
        (-(z 0) / t) * heatKernel1D t (z 0) from funext (hp_dx1 ht)]
    exact spatialPartial_coord0_of_hasDerivAt (heatKernel1D_deriv_hasDerivAt_space ht (x 0))
  have hp_int_eq_one : ∀ {t : ℝ}, 0 < t → ∫ x, approxError v vHat t x * p t x = 1 := by
    intro t ht
    have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ approxError v vHat t x * p t x) =
        fun x ↦ heatKernel1D t (x 0) := by
      ext x; simp [approxError_apply, v, vHat, hp_eq ht x]
    rw [heq, integral_coord0_eq_real]
    simp_rw [heatKernel1D_eq_gaussianPDFReal ht]
    refine integral_gaussianPDFReal_eq_one 0 fun h ↦ ht.ne' ?_
    have h0 := congr_arg (fun r : ℝ≥0 ↦ (r : ℝ)) h
    rw [Real.coe_toNNReal t ht.le, NNReal.coe_zero] at h0
    exact h0
  have hpde : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x, quasilinearOp μ σ v t x = f t x (v t x) := by
    intro t _ x
    have ht0 : partialT v t x = 0 := by rw [partialT_apply]; exact deriv_const _ _
    have hgx : gradX v t x = 0 := by
      ext i; rw [gradX_apply, show v t = fun _ ↦ (0 : ℝ) from rfl, fderiv_const_apply]; simp
    have hhx : hessianX v t x = 0 := by
      ext i j
      rw [hessianX_apply, spatialPartial_apply, show v t = fun _ ↦ (0 : ℝ) from rfl,
        show spatialPartial j (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) = fun _ ↦ 0 from
          funext fun y ↦ by rw [spatialPartial_apply, fderiv_const_apply]; simp,
        fderiv_const_apply]
      simp
    rw [quasilinearOp_apply, ht0, hgx, hhx]
    simp [μ, σ, f]
  have hadj_pde : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x,
      partialT p t x - fokkerPlanckAdjointOp μ σ v p t x = 0 := by
    intro t ht x
    have hpt : partialT p t x =
        (1 / 2 : ℝ) * ((x 0) ^ 2 / t ^ 2 - 1 / t) * heatKernel1D t (x 0) := by
      rw [partialT_apply]; exact (hp_dt ht.1 x).deriv
    have hadj : fokkerPlanckAdjointOp μ σ v p t x =
        (1 / 2 : ℝ) * ((x 0) ^ 2 / t ^ 2 - 1 / t) * heatKernel1D t (x 0) := by
      rw [fokkerPlanckAdjointOp_apply]
      have hμ0 : spatialPartial 0 (fun y : EuclideanSpace ℝ (Fin 1) ↦ μ t y (v t y) 0 * p t y) x =
          0 := by
        simp only [μ, PiLp.zero_apply, zero_mul, spatialPartial_apply, fderiv_const_apply]; simp
      have ha1 : (fun y : EuclideanSpace ℝ (Fin 1) ↦
          (σ t y (v t y) * (σ t y (v t y)).transpose) 0 0 * p t y) = p t := by
        ext y; simp [σ]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        hμ0, neg_zero, zero_add, ha1, hp_dx2 ht.1 x]
      ring
    linarith
  have hdirac : Tendsto (fun t ↦ ∫ x, approxError v vHat t x * p t x)
      (𝓝[>] 0) (𝓝 (approxError v vHat 0 x₀)) := by
    have hev : (fun t ↦ ∫ x, approxError v vHat t x * p t x) =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ 1 :=
      eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ hp_int_eq_one ht
    have h0 : approxError v vHat 0 x₀ = 1 := by simp [approxError_apply, v, vHat]
    rw [h0]
    exact tendsto_const_nhds.congr' hev.symm
  have hcont_T : ContinuousWithinAt (fun t ↦ ∫ x, approxError v vHat t x * p t x)
      (Set.Icc 0 1) 1 := by
    have hev : (fun t ↦ ∫ x, approxError v vHat t x * p t x) =ᶠ[𝓝[Set.Icc (0 : ℝ) 1] 1]
        fun _ ↦ 1 := by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)] with t (ht : 0 < t)
      exact hp_int_eq_one ht
    exact continuousWithinAt_const.congr_of_eventuallyEq hev (hp_int_eq_one zero_lt_one)
  have hreg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, WeightedErrorRegularAt μ σ f v vHat p t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have hpi : 0 < Real.pi := Real.pi_pos
    have hb_pos : 0 < (1 / (2 * t) : ℝ) := by positivity
    have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * t) := by positivity
    have hint_k : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ heatKernel1D t (x 0)) := by
      have hreal : Integrable (fun r : ℝ ↦
          (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-(1 / (2 * t)) * r ^ 2)) :=
        (integrable_exp_neg_mul_sq hb_pos).const_mul _
      have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ heatKernel1D t (x 0)) =
          fun x ↦ (Real.sqrt (2 * Real.pi * t))⁻¹ *
            Real.exp (-(1 / (2 * t)) * (x 0) ^ 2) := by
        ext x; dsimp only [heatKernel1D]; rw [div_eq_inv_mul]; congr 2; ring
      rw [heq]; exact integrable_coord0_of_real hreal
    have hint_rk : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 * heatKernel1D t (x 0)) := by
      have hreal : Integrable (fun r : ℝ ↦
          (Real.sqrt (2 * Real.pi * t))⁻¹ * (r * Real.exp (-(1 / (2 * t)) * r ^ 2))) :=
        (integrable_mul_exp_neg_mul_sq hb_pos).const_mul _
      have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 * heatKernel1D t (x 0)) =
          fun x ↦ (Real.sqrt (2 * Real.pi * t))⁻¹ *
            (x 0 * Real.exp (-(1 / (2 * t)) * (x 0) ^ 2)) := by
        ext x; dsimp only [heatKernel1D]; rw [div_eq_inv_mul, mul_left_comm]; congr 3; ring
      rw [heq]; exact integrable_coord0_of_real hreal
    have hint_r2k : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
        (x 0) ^ 2 * heatKernel1D t (x 0)) := by
      have hreal0 : Integrable (fun r : ℝ ↦ r ^ 2 * Real.exp (-(1 / (2 * t)) * r ^ 2)) := by
        simpa only [Real.rpow_two] using
          integrable_rpow_mul_exp_neg_mul_sq hb_pos (by norm_num : (-1 : ℝ) < 2)
      have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ 2 * heatKernel1D t (x 0)) =
          fun x ↦ (Real.sqrt (2 * Real.pi * t))⁻¹ *
            ((x 0) ^ 2 * Real.exp (-(1 / (2 * t)) * (x 0) ^ 2)) := by
        ext x; dsimp only [heatKernel1D]; rw [div_eq_inv_mul, mul_left_comm]; congr 3; ring
      rw [heq]; exact integrable_coord0_of_real (hreal0.const_mul _)
    have hε_eq : approxError v vHat = fun _ _ ↦ (1 : ℝ) := by
      ext s x; simp [approxError_apply, v, vHat]
    have hsp_ε0 : spatialPartial 0 (approxError v vHat t) = fun _ ↦ 0 := by
      ext y; rw [hε_eq, spatialPartial_apply, fderiv_const_apply]; simp
    have hsp_ε1 : spatialPartial 0 (spatialPartial 0 (approxError v vHat t)) = fun _ ↦ 0 := by
      ext y; rw [hsp_ε0, spatialPartial_apply, fderiv_const_apply]; simp
    have hadj_int : AdjointSpatialIntegrable μ σ v (approxError v vHat) p t := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hε_eq]; exact contDiff_const
      · intro i; simp only [μ, PiLp.zero_apply, zero_mul]; exact differentiable_const 0
      · intro i j
        rw [Fin.eq_zero i, Fin.eq_zero j]
        have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦
            (σ t x (v t x) * (σ t x (v t x)).transpose) 0 0 * p t x) =
            fun x ↦ Real.exp (-(L₀ x) ^ 2 / (2 * t)) / Real.sqrt (2 * Real.pi * t) := by
          ext x; simp [σ, hp_eq ht.1 x, heatKernel1D, L₀]
        rw [heq]
        exact ((L₀.contDiff.pow 2).neg.div_const (2 * t)).exp.div_const _
      · intro i; simp only [μ, PiLp.zero_apply, zero_mul, mul_zero]; exact integrable_zero _ _ _
      · intro i; simp only [μ, PiLp.zero_apply, zero_mul, mul_zero]; exact integrable_zero _ _ _
      · intro i
        have h0 : (fun y : EuclideanSpace ℝ (Fin 1) ↦ μ t y (v t y) i * p t y) = fun _ ↦ 0 := by
          ext y; simp [μ]
        simp_rw [h0, spatialPartial_apply, fderiv_const_apply]; simp
      · intro i j; rw [Fin.eq_zero i, Fin.eq_zero j, hsp_ε0]; simp
      · intro i j; rw [Fin.eq_zero i, Fin.eq_zero j, hsp_ε1]; simp
      · intro i j; rw [Fin.eq_zero i, Fin.eq_zero j, hsp_ε0]; simp
      · intro i j
        rw [Fin.eq_zero i, Fin.eq_zero j]
        have ha : (fun y : EuclideanSpace ℝ (Fin 1) ↦
            (σ t y (v t y) * (σ t y (v t y)).transpose) 0 0 * p t y) = p t := by
          ext y; simp [σ]
        rw [ha]
        have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦
            approxError v vHat t x * spatialPartial 0 (p t) x) =
            fun x ↦ (-1 / t) * (x 0 * heatKernel1D t (x 0)) := by
          ext x; rw [hε_eq, hp_dx1 ht.1 x]; ring
        rw [heq]
        exact hint_rk.const_mul _
      · intro i j
        rw [Fin.eq_zero i, Fin.eq_zero j]
        have ha : (fun y : EuclideanSpace ℝ (Fin 1) ↦
            (σ t y (v t y) * (σ t y (v t y)).transpose) 0 0 * p t y) = p t := by
          ext y; simp [σ]
        rw [ha]
        have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦
            approxError v vHat t x * spatialPartial 0 (spatialPartial 0 (p t)) x) =
            fun x ↦ (1 / t ^ 2) * ((x 0) ^ 2 * heatKernel1D t (x 0)) +
              (-1 / t) * heatKernel1D t (x 0) := by
          ext x; rw [hε_eq, hp_dx2 ht.1 x]; ring
        rw [heq]
        exact (hint_r2k.const_mul _).add (hint_k.const_mul _)
    have hint_εp : Integrable (fun x ↦ approxError v vHat t x * p t x) := by
      have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ approxError v vHat t x * p t x) =
          fun x ↦ heatKernel1D t (x 0) := by
        ext x; rw [hε_eq, one_mul, hp_eq ht.1 x]
      rw [heq]; exact hint_k
    have hint_dt_ε : Integrable (fun x ↦ partialT (approxError v vHat) t x * p t x) := by
      have h0 : ∀ x, partialT (approxError v vHat) t x = 0 := fun x ↦ by
        rw [hε_eq, partialT_apply]; exact deriv_const _ _
      simp_rw [h0, zero_mul]; exact integrable_zero _ _ _
    have hint_dt_p : Integrable (fun x ↦ approxError v vHat t x * partialT p t x) := by
      have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ approxError v vHat t x * partialT p t x) =
          fun x ↦ (1 / (2 * t ^ 2)) * ((x 0) ^ 2 * heatKernel1D t (x 0)) +
            (-1 / (2 * t)) * heatKernel1D t (x 0) := by
        ext x; rw [hε_eq, one_mul, partialT_apply, (hp_dt ht.1 x).deriv]; ring
      rw [heq]
      exact (hint_r2k.const_mul _).add (hint_k.const_mul _)
    have hint_rp : Integrable (fun x ↦ linearizedResidual μ σ f v vHat t x * p t x) := by
      have hr0 : ∀ x, linearizedResidual μ σ f v vHat t x = 0 := fun x ↦ by
        rw [linearizedResidual_apply, linearizedSpatialOp_apply]
        have hpt : partialT vHat t x = 0 := by rw [partialT_apply]; exact deriv_const _ _
        have hgx : gradX vHat t x = 0 := by
          ext i; rw [gradX_apply, show vHat t = fun _ ↦ (1 : ℝ) from rfl, fderiv_const_apply]; simp
        have hhx : hessianX vHat t x = 0 := by
          ext i j
          rw [hessianX_apply, spatialPartial_apply, show vHat t = fun _ ↦ (1 : ℝ) from rfl,
            show spatialPartial j (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)) = fun _ ↦ 0 from
              funext fun y ↦ by rw [spatialPartial_apply, fderiv_const_apply]; simp,
            fderiv_const_apply]
          simp
        rw [hpt, hgx, hhx]; simp [μ, σ, f]
      simp_rw [hr0, zero_mul]; exact integrable_zero _ _ _
    have hdom : ∃ U ∈ 𝓝 t, ∃ B : EuclideanSpace ℝ (Fin 1) → ℝ, Integrable B ∧
        (∀ s ∈ U, AEStronglyMeasurable (fun x ↦ approxError v vHat s x * p s x) volume) ∧
        (∀ s ∈ U, ∀ x, DifferentiableAt ℝ (fun r ↦ v r x) s ∧
          DifferentiableAt ℝ (fun r ↦ vHat r x) s ∧ DifferentiableAt ℝ (fun r ↦ p r x) s) ∧
        (∀ s ∈ U, ∀ x,
          |partialT (approxError v vHat) s x * p s x +
            approxError v vHat s x * partialT p s x| ≤ B x) := by
      let c := (1 / 2 : ℝ) * (Real.sqrt (Real.pi * t))⁻¹
      let B : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦
        c * ((4 / t ^ 2) * (x 0) ^ 2 + 2 / t) * Real.exp (-(1 / 2 : ℝ) * (x 0) ^ 2)
      have hB_int : Integrable B := by
        have h1_base : Integrable (fun r : ℝ ↦ r ^ 2 * Real.exp (-(1 / 2 : ℝ) * r ^ 2)) := by
          simpa only [Real.rpow_two] using
            integrable_rpow_mul_exp_neg_mul_sq (by norm_num) (by norm_num : (-1 : ℝ) < 2)
        have h1 := h1_base.const_mul (c * (4 / t ^ 2))
        have h2 := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
          (c * (2 / t))
        have hsum : Integrable (fun r : ℝ ↦
            c * ((4 / t ^ 2) * r ^ 2 + 2 / t) * Real.exp (-(1 / 2 : ℝ) * r ^ 2)) := by
          refine (h1.add h2).congr (ae_of_all _ fun r ↦ ?_)
          simp only [Pi.add_apply]; ring
        exact integrable_coord0_of_real hsum
      refine ⟨Set.Ioo (t / 2) 1, Ioo_mem_nhds (by linarith [ht.1]) ht.2, B, hB_int,
        ?_, ?_, ?_⟩
      · intro s hs
        have hs0 : 0 < s := by linarith [ht.1, hs.1]
        have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ approxError v vHat s x * p s x) =
            fun x ↦ Real.exp (-(L₀ x) ^ 2 / (2 * s)) / Real.sqrt (2 * Real.pi * s) := by
          ext x; rw [hε_eq, one_mul, hp_eq hs0 x, heatKernel1D]; rfl
        rw [heq]
        exact (Real.continuous_exp.comp
          ((L₀.continuous.pow 2).neg.div_const (2 * s))).div_const _ |>.aestronglyMeasurable
      · intro s hs x
        have hs0 : 0 < s := by linarith [ht.1, hs.1]
        exact ⟨differentiableAt_const 0, differentiableAt_const 1, (hp_dt hs0 x).differentiableAt⟩
      · intro s hs x
        have hs0 : 0 < s := by linarith [ht.1, hs.1]
        have hdt_ε : partialT (approxError v vHat) s x = 0 := by
          rw [hε_eq, partialT_apply]; exact deriv_const _ _
        have hdt_p : partialT p s x =
            (1 / 2 : ℝ) * ((x 0) ^ 2 / s ^ 2 - 1 / s) * heatKernel1D s (x 0) := by
          rw [partialT_apply]; exact (hp_dt hs0 x).deriv
        have hkern_pos : 0 < heatKernel1D s (x 0) := by
          dsimp only [heatKernel1D]; positivity
        rw [hdt_ε, zero_mul, zero_add, hε_eq, one_mul, hdt_p, abs_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos hkern_pos]
        have hs_inv : 1 / s ≤ 2 / t := by
          rw [div_le_div_iff₀ hs0 ht.1]; linarith [hs.1]
        have hs_inv2 : 1 / s ^ 2 ≤ 4 / t ^ 2 := by
          have : (1 / s) ^ 2 ≤ (2 / t) ^ 2 := pow_le_pow_left₀ (by positivity) hs_inv 2
          linarith [show (1 / s) ^ 2 = 1 / s ^ 2 by ring,
            show (2 / t) ^ 2 = 4 / t ^ 2 by ring]
        have hpoly : |(x 0) ^ 2 / s ^ 2 - 1 / s| ≤ (4 / t ^ 2) * (x 0) ^ 2 + 2 / t := by
          calc |(x 0) ^ 2 / s ^ 2 - 1 / s|
              ≤ |(x 0) ^ 2 / s ^ 2| + |1 / s| := abs_sub _ _
            _ = (x 0) ^ 2 * (1 / s ^ 2) + 1 / s := by
                rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]; ring
            _ ≤ (x 0) ^ 2 * (4 / t ^ 2) + 2 / t := by gcongr
            _ = (4 / t ^ 2) * (x 0) ^ 2 + 2 / t := by ring
        have hden_le : (Real.sqrt (2 * Real.pi * s))⁻¹ ≤ (Real.sqrt (Real.pi * t))⁻¹ := by
          have hpit : 0 < Real.pi * t := mul_pos Real.pi_pos ht.1
          exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
            (Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos, hs.1]))
        have hexp_le : Real.exp (-(x 0) ^ 2 / (2 * s)) ≤ Real.exp (-(1 / 2 : ℝ) * (x 0) ^ 2) := by
          apply Real.exp_le_exp.mpr
          have hsub : (x 0) ^ 2 * (1 / 2) ≤ (x 0) ^ 2 * (1 / (2 * s)) := by
            apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
            rw [div_le_div_iff₀ zero_lt_two (by positivity)]
            linarith [hs.2]
          linarith [show -(x 0) ^ 2 / (2 * s) = -((x 0) ^ 2 * (1 / (2 * s))) by ring,
            show -(1 / 2 : ℝ) * (x 0) ^ 2 = -((x 0) ^ 2 * (1 / 2)) by ring]
        have hkern_le : heatKernel1D s (x 0) ≤
            (Real.sqrt (Real.pi * t))⁻¹ * Real.exp (-(1 / 2 : ℝ) * (x 0) ^ 2) := by
          rw [heatKernel1D, div_eq_inv_mul]
          exact mul_le_mul hden_le hexp_le (by positivity) (by positivity)
        have hpoly_nn : 0 ≤ (1 / 2 : ℝ) * ((4 / t ^ 2) * (x 0) ^ 2 + 2 / t) := by positivity
        calc (1 / 2 : ℝ) * |(x 0) ^ 2 / s ^ 2 - 1 / s| * heatKernel1D s (x 0)
            ≤ (1 / 2 : ℝ) * ((4 / t ^ 2) * (x 0) ^ 2 + 2 / t) *
                ((Real.sqrt (Real.pi * t))⁻¹ * Real.exp (-(1 / 2 : ℝ) * (x 0) ^ 2)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hpoly (by norm_num)) hkern_le
                hkern_pos.le hpoly_nn
          _ = B x := by dsimp only [B, c]; ring
    exact ⟨contDiff_const, contDiff_const, hadj_int, hint_εp, hint_dt_ε, hint_dt_p, hint_rp,
      hdom⟩
  have hint_res : IntervalIntegrable
      (fun s ↦ ∫ x, linearizedResidual μ σ f v vHat s x * p s x) volume 0 1 := by
    have hr0 : ∀ s x, linearizedResidual μ σ f v vHat s x = 0 := fun s x ↦ by
      rw [linearizedResidual_apply, linearizedSpatialOp_apply]
      have hpt : partialT vHat s x = 0 := by rw [partialT_apply]; exact deriv_const _ _
      have hgx : gradX vHat s x = 0 := by
        ext i; rw [gradX_apply, show vHat s = fun _ ↦ (1 : ℝ) from rfl, fderiv_const_apply]; simp
      have hhx : hessianX vHat s x = 0 := by
        ext i j
        rw [hessianX_apply, spatialPartial_apply, show vHat s = fun _ ↦ (1 : ℝ) from rfl,
          show spatialPartial j (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)) = fun _ ↦ 0 from
            funext fun y ↦ by rw [spatialPartial_apply, fderiv_const_apply]; simp,
          fderiv_const_apply]
        simp
      rw [hpt, hgx, hhx]; simp [μ, σ, f]
    simp_rw [hr0, zero_mul, integral_zero]
    exact intervalIntegrable_const
  have hpos : 0 < approxError v vHat 0 x₀ := by simp [approxError_apply, v, vHat]
  exact ⟨zero_lt_one, hpde, hadj_pde, hdirac, hcont_T, hreg, hint_res, hpos,
    fokker_planck_error_repr zero_lt_one x₀ hpde hadj_pde hdirac hcont_T hreg hint_res⟩

end ErrorPropagation

/-! ### Sections 2.5 & 2.6: Martingale Formulation and Implicit Euler FBSDE Scheme -/

section MartingaleAndFBSDE

/-- Associated martingale process `\mathcal{M}_t(\omega) = v(t, X_t(\omega)) -
\int_0^t f(s, X_s(\omega), v(s, X_s(\omega))) \, ds` for the PDE `\mathcal{D} v = f`
(Eq. (1)), repairing the `+ \int_0^t f` sign typo in Eq. (33) so it matches
Eq. (37) and Eq. (39). -/
noncomputable def martingaleProcess {Ω : Type*} {d : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (ω : Ω) : ℝ :=
  v t (X t ω) - ∫ s in (0 : ℝ)..t, f s (X s ω) (v s (X s ω))

theorem martingaleProcess_def {Ω : Type*} {d : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) :
    martingaleProcess f v X =
      fun t ω ↦ v t (X t ω) - ∫ s in (0 : ℝ)..t, f s (X s ω) (v s (X s ω)) := by rfl

@[simp, grind =]
theorem martingaleProcess_apply {Ω : Type*} {d : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ) (ω : Ω) :
    martingaleProcess f v X t ω =
      v t (X t ω) - ∫ s in (0 : ℝ)..t, f s (X s ω) (v s (X s ω)) := by rfl

/-- Literal process `v(t, X_t(\omega)) + \int_0^t f(s, X_s(\omega), v(s, X_s(\omega))) \, ds`
written in Eq. (33) (`manuscript_r1.tex:604`), preserved to record the counterexample
showing that the `+` sign fails the martingale condition under `\mathcal{D} v = f`. -/
noncomputable def literalMartingaleProcess {Ω : Type*} {d : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (ω : Ω) : ℝ :=
  v t (X t ω) + ∫ s in (0 : ℝ)..t, f s (X s ω) (v s (X s ω))

theorem literalMartingaleProcess_def {Ω : Type*} {d : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) :
    literalMartingaleProcess f v X =
      fun t ω ↦ v t (X t ω) + ∫ s in (0 : ℝ)..t, f s (X s ω) (v s (X s ω)) := by rfl

@[simp, grind =]
theorem literalMartingaleProcess_apply {Ω : Type*} {d : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ) (ω : Ω) :
    literalMartingaleProcess f v X t ω =
      v t (X t ω) + ∫ s in (0 : ℝ)..t, f s (X s ω) (v s (X s ω)) := by rfl

/-- Repaired martingale increment identity corresponding to Eq. (34) under a
conditioned probability measure `Px` satisfying `X_t = x` a.s. (correcting the `+ \int f`
sign typo in Eq. (33) and Eq. (34) to `- \int f`, consistent with
Eq. (37)). -/
theorem martingale_increment_integral_eq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (Px : Measure Ω) [IsProbabilityMeasure Px]
    (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (t h : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hXt : X t =ᵐ[Px] fun _ ↦ x)
    (hint_v : Integrable (fun ω ↦ v (t + h) (X (t + h) ω)) Px)
    (hint_0t : ∀ᵐ ω ∂Px, IntervalIntegrable (fun s ↦ f s (X s ω) (v s (X s ω))) volume 0 t)
    (hint_th : ∀ᵐ ω ∂Px, IntervalIntegrable (fun s ↦ f s (X s ω) (v s (X s ω))) volume t (t + h))
    (hfub : Integrable (Function.uncurry fun s ω ↦ f s (X s ω) (v s (X s ω)))
      ((volume.restrict (Set.uIoc t (t + h))).prod Px)) :
    ∫ ω, (martingaleProcess f v X (t + h) ω - martingaleProcess f v X t ω) ∂Px =
      (∫ ω, v (t + h) (X (t + h) ω) ∂Px) - v t x -
        ∫ s in t..(t + h), ∫ ω, f s (X s ω) (v s (X s ω)) ∂Px := by
  have hae : (fun ω ↦ martingaleProcess f v X (t + h) ω - martingaleProcess f v X t ω) =ᵐ[Px]
      fun ω ↦ (v (t + h) (X (t + h) ω) - v t x) -
        ∫ s in t..(t + h), f s (X s ω) (v s (X s ω)) := by
    filter_upwards [hXt, hint_0t, hint_th] with ω hω h0 h1
    simp only [martingaleProcess_apply, hω]
    rw [← intervalIntegral.integral_add_adjacent_intervals h0 h1]; ring
  have hint_int : Integrable (fun ω ↦ ∫ s in t..(t + h), f s (X s ω) (v s (X s ω))) Px := by
    rcases le_total t (t + h) with hle | hge
    · simp only [intervalIntegral.integral_of_le hle]
      simp only [Set.uIoc_of_le hle] at hfub
      exact hfub.swap.integral_prod_left
    · simp only [intervalIntegral.integral_of_ge hge]
      simp only [Set.uIoc_of_ge hge] at hfub
      exact hfub.swap.integral_prod_left.neg
  have hsub : Integrable (fun ω ↦ v (t + h) (X (t + h) ω) - v t x) Px :=
    hint_v.sub (integrable_const _)
  have h1 : ∫ ω, (v (t + h) (X (t + h) ω) - v t x) ∂Px =
      (∫ ω, v (t + h) (X (t + h) ω) ∂Px) - v t x := by
    rw [integral_sub hint_v (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [integral_congr_ae hae, integral_sub hsub hint_int, h1, intervalIntegral_integral_swap hfub]

private lemma nnvolume_restrict_Iic_eq_Ioc_err (t : ℝ≥0) :
    nnvolume.restrict (Set.Iic t) = nnvolume.restrict (Set.Ioc 0 t) := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma measurePreserving_coe_Ioc_Icc_err (t : ℝ≥0) :
    MeasurePreserving ((↑) : ℝ≥0 → ℝ)
      (nnvolume.restrict (Set.Ioc 0 t)) (volume.restrict (Set.Icc 0 (t : ℝ))) := by
  refine ⟨NNReal.continuous_coe.measurable, ?_⟩
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (t : ℝ) = Set.Ioc 0 t := by
    ext s; simp [NNReal.coe_pos, NNReal.coe_le_coe]
  have hinter : Set.Ioc (0 : ℝ) (t : ℝ) ∩ Set.Ici 0 = Set.Ioc (0 : ℝ) (t : ℝ) :=
    Set.inter_eq_left.mpr fun _ hx ↦ hx.1.le
  rw [← hpre, ← Measure.restrict_map NNReal.continuous_coe.measurable measurableSet_Ioc,
    TauCeti.map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc, hinter,
    restrict_Ioc_eq_restrict_Icc]

private lemma memLp_predictableLeftSample_grad_err {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {d q : ℕ} {P : Measure Ω} {T₀ : ℝ≥0} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun r ↦ X r ω)) (F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin q) ℝ) {k : Fin q}
    (hH_lp : MemLp (Function.uncurry fun (r : ℝ≥0) ω ↦ (Set.Iic T₀).indicator (fun _ ↦
        ∑ i : Fin d, partialX i F (r : ℝ) (X r ω) * σ (r : ℝ) (X r ω) i k) r)
      2 ((timeMeasure T₀).prod P)) :
    MemLp (Function.uncurry fun (r : ℝ≥0) ω ↦ (Set.Iic T₀).indicator (fun _ ↦
        ∑ i : Fin d, partialX i F (r : ℝ) (predictableLeftSample X r ω) *
          σ (r : ℝ) (X r ω) i k) r)
      2 ((timeMeasure T₀).prod P) := by
  have hae : ∀ᵐ p ∂((timeMeasure T₀).prod P), Continuous (fun r ↦ X r p.2) :=
    Measure.quasiMeasurePreserving_snd.ae hX_cont
  refine hH_lp.ae_eq (hae.mono fun ⟨r, ω⟩ hcX ↦ ?_)
  dsimp only [Function.uncurry_apply_pair]
  simp only [predictableLeftSample_eq_of_continuous hcX r]

/-- Along an `IsDiffusionSDESolution` and an anisotropic `C^{1,2}` solution `v` of the PDE
`\mathcal{D} v = f` (Eq. (1)), the repaired `martingaleProcess` (`- \int_0^t f ds`)
satisfies `M_t - M_0 = \int_0^t \partial_x v(s, X_s) \sigma(s, X_s, v(s, X_s)) dW_s` `P`-a.s.
simultaneously for all `t ≤ T₀`. -/
theorem martingaleProcess_sub_eq_multiLocalItoIntegral {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {d q : ℕ} {ℱ : Filtration ℝ≥0 mΩ} {W : Fin q → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {T₀ : ℝ≥0} {X₀ : Ω → EuclideanSpace ℝ (Fin d)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hX : IsDiffusionSDESolution ℱ W P (fun t x ↦ μ t x (v t x))
      (fun t x ↦ σ t x (v t x)) 0 T₀ X₀ X)
    (hv : IsC12On 0 (T₀ : ℝ) v)
    (hpde : ∀ t ∈ Set.Icc (0 : ℝ) (T₀ : ℝ), ∀ x : EuclideanSpace ℝ (Fin d),
      quasilinearOp μ σ v t x = f t x (v t x)) :
    ∀ᵐ ω ∂P, ∀ t ≤ T₀,
      martingaleProcess f v (fun s ω' ↦ X s.toNNReal ω') (t : ℝ) ω -
        martingaleProcess f v (fun s ω' ↦ X s.toNNReal ω') 0 ω =
      multiLocalItoIntegral hX.isBrownian
        (fun k r ω' ↦ (Set.Iic T₀).indicator (fun _ ↦
          ∑ i : Fin d, partialX i v (r : ℝ) (predictableLeftSample X r ω') *
            σ (r : ℝ) (X r ω') (v (r : ℝ) (X r ω')) i k) r) t ω := by
  have hIto := hX.spacetime_ito (by simpa only [zero_add] using hv)
  filter_upwards [hIto, hX.zero_ae_eq] with ω hω h0 t ht
  have ht_ito := hω t ht
  simp only [zero_add] at ht_ito
  have hdrift :
      ∫ s in Set.Iic t, (partialT v (s : ℝ) (X s ω) +
        inner ℝ (μ (s : ℝ) (X s ω) (v (s : ℝ) (X s ω))) (gradX v (s : ℝ) (X s ω)) +
        (1 / 2 : ℝ) * Matrix.trace (σ (s : ℝ) (X s ω) (v (s : ℝ) (X s ω)) *
          (σ (s : ℝ) (X s ω) (v (s : ℝ) (X s ω))).transpose *
            hessianX v (s : ℝ) (X s ω))) ∂nnvolume =
      ∫ s in (0 : ℝ)..(t : ℝ), f s (X s.toNNReal ω) (v s (X s.toNNReal ω)) := by
    have hcongr :
        ∫ s in Set.Iic t, (partialT v (s : ℝ) (X s ω) +
          inner ℝ (μ (s : ℝ) (X s ω) (v (s : ℝ) (X s ω))) (gradX v (s : ℝ) (X s ω)) +
          (1 / 2 : ℝ) * Matrix.trace (σ (s : ℝ) (X s ω) (v (s : ℝ) (X s ω)) *
            (σ (s : ℝ) (X s ω) (v (s : ℝ) (X s ω))).transpose *
              hessianX v (s : ℝ) (X s ω))) ∂nnvolume =
        ∫ s in Set.Iic t, f (s : ℝ) (X s ω) (v (s : ℝ) (X s ω)) ∂nnvolume := by
      refine setIntegral_congr_fun measurableSet_Iic fun s hs ↦ ?_
      have hsT : (s : ℝ) ∈ Set.Icc (0 : ℝ) (T₀ : ℝ) :=
        ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr (le_trans hs ht)⟩
      simpa only [quasilinearOp_apply, generalizedOp_apply] using hpde (s : ℝ) hsT (X s ω)
    rw [hcongr, nnvolume_restrict_Iic_eq_Ioc_err]
    have hemb : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
      NNReal.isEmbedding_coe.measurableEmbedding (NNReal.range_coe ▸ measurableSet_Ici)
    have hmp := hemb.integral_map (μ := nnvolume.restrict (Set.Ioc 0 t))
      (fun s : ℝ ↦ f s (X s.toNNReal ω) (v s (X s.toNNReal ω)))
    rw [(measurePreserving_coe_Ioc_Icc_err t).map_eq] at hmp
    simp only [Real.toNNReal_coe] at hmp
    rw [← hmp, ← restrict_Ioc_eq_restrict_Icc, intervalIntegral.integral_of_le t.coe_nonneg]
  rw [hdrift] at ht_ito
  simp only [martingaleProcess_apply, Real.toNNReal_coe, Real.toNNReal_zero, h0,
    intervalIntegral.integral_same, sub_zero]
  linarith

/-- Under `L²` integrability of the diffusion integrand, the repaired `martingaleProcess`
(`- \int_0^t f ds`) of a `C^{1,2}` PDE solution `v` is a genuine `(ℱ, P)`-martingale on
`[0, T₀]`. -/
theorem martingaleProcess_martingale_of_memLp {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {d q : ℕ} {ℱ : Filtration ℝ≥0 mΩ} {W : Fin q → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {T₀ : ℝ≥0} {X₀ : Ω → EuclideanSpace ℝ (Fin d)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hX : IsDiffusionSDESolution ℱ W P (fun t x ↦ μ t x (v t x))
      (fun t x ↦ σ t x (v t x)) 0 T₀ X₀ X)
    (hv : IsC12On 0 (T₀ : ℝ) v)
    (hpde : ∀ t ∈ Set.Icc (0 : ℝ) (T₀ : ℝ), ∀ x : EuclideanSpace ℝ (Fin d),
      quasilinearOp μ σ v t x = f t x (v t x))
    (h0_int : Integrable (fun ω ↦ v 0 (X₀ ω)) P)
    (hH_lp : ∀ k : Fin q, MemLp (Function.uncurry fun (r : ℝ≥0) ω ↦
      (Set.Iic T₀).indicator (fun _ ↦
        ∑ i : Fin d, partialX i v (r : ℝ) (X r ω) *
          σ (r : ℝ) (X r ω) (v (r : ℝ) (X r ω)) i k) r)
      2 ((timeMeasure T₀).prod P)) :
    let M : ℝ≥0 → Ω → ℝ := fun t ω ↦ martingaleProcess f v (fun s ω' ↦ X s.toNNReal ω') (t : ℝ) ω
    (∀ t ≤ T₀, Integrable (M t) P) ∧
    (∀ ⦃s t : ℝ≥0⦄, s ≤ t → t ≤ T₀ → ∫ ω, (M t ω - M s ω) ∂P = 0) ∧
    (∀ ⦃s t : ℝ≥0⦄, s ≤ t → t ≤ T₀ → P[M t | ℱ s] =ᵐ[P] M s) := by
  have := hX.isBrownian.isProbabilityMeasure
  let H : Fin q → ℝ≥0 → Ω → ℝ := fun k r ω' ↦ (Set.Iic T₀).indicator (fun _ ↦
    ∑ i : Fin d, partialX i v (r : ℝ) (predictableLeftSample X r ω') *
      σ (r : ℝ) (X r ω') (v (r : ℝ) (X r ω')) i k) r
  have hH_loc (k : Fin q) : LocallyBrownianIntegrable ℱ P (H k) := by
    have heq : H k = fun (r : ℝ≥0) ω' ↦ ∑ i : Fin d, (Set.Iic T₀).indicator (fun _ ↦
        partialX i v (0 + (r : ℝ)) (predictableLeftSample X r ω') *
          ((Set.Iic T₀).indicator (fun _ ↦
            σ (0 + (r : ℝ)) (X r ω') (v (0 + (r : ℝ)) (X r ω')) i k) r)) r := by
      ext r ω'; dsimp only [H]
      by_cases hr : r ≤ T₀ <;> simp [hr, zero_add]
    rw [heq]
    exact locallyBrownianIntegrable_finset_sum Finset.univ fun i _ ↦
      locallyBrownianIntegrable_spacetime_grad (by simpa only [zero_add] using hv)
        hX.adapted_X hX.ae_continuous_X hX.locallyBrownianIntegrable_diff i k
  obtain ⟨hI_int, hI_zero, hI_mart⟩ := multiLocalItoIntegral_indicator_martingale
    hX.isBrownian hX.ae_continuous_W (fun k ↦ (hH_loc k).isStronglyPredictable)
    (fun k r _ hr ↦ Set.indicator_of_notMem (not_le.mpr hr) _)
    (fun k ↦ memLp_predictableLeftSample_grad_err hX.ae_continuous_X v
      (fun t x ↦ σ t x (v t x)) (hH_lp k))
  have hM_ae : ∀ t ≤ T₀,
      (fun ω ↦ martingaleProcess f v (fun s ω' ↦ X s.toNNReal ω') (t : ℝ) ω) =ᵐ[P]
        fun ω ↦ v 0 (X₀ ω) + multiLocalItoIntegral hX.isBrownian H t ω := by
    intro t ht
    filter_upwards [martingaleProcess_sub_eq_multiLocalItoIntegral hX hv hpde,
      hX.zero_ae_eq] with ω hω h0
    have hM0 : martingaleProcess f v (fun s ω' ↦ X s.toNNReal ω') 0 ω = v 0 (X₀ ω) := by
      simp [martingaleProcess_apply, h0]
    linarith [hω t ht]
  have hM_int : ∀ t ≤ T₀,
      Integrable (fun ω ↦ martingaleProcess f v (fun s ω' ↦ X s.toNNReal ω') (t : ℝ) ω) P :=
    fun t ht ↦ (h0_int.add (hI_int t)).congr (hM_ae t ht).symm
  have hM_zero : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → t ≤ T₀ →
      ∫ ω, (martingaleProcess f v (fun s ω' ↦ X s.toNNReal ω') (t : ℝ) ω -
        martingaleProcess f v (fun s ω' ↦ X s.toNNReal ω') (s : ℝ) ω) ∂P = 0 := by
    intro s t hst ht
    have hdiff :
        (fun ω ↦ martingaleProcess f v (fun s ω' ↦ X s.toNNReal ω') (t : ℝ) ω -
          martingaleProcess f v (fun s ω' ↦ X s.toNNReal ω') (s : ℝ) ω) =ᵐ[P]
          fun ω ↦ multiLocalItoIntegral hX.isBrownian H t ω -
            multiLocalItoIntegral hX.isBrownian H s ω := by
      filter_upwards [hM_ae t ht, hM_ae s (hst.trans ht)] with ω h1 h2
      linarith
    rw [integral_congr_ae hdiff, integral_sub (hI_int t) (hI_int s), hI_zero t, hI_zero s,
      sub_zero]
  have hv0_cont : Continuous (v 0) :=
    (hv.spatial_contDiff2 0 ⟨le_rfl, T₀.coe_nonneg⟩).continuous
  have hv0_sm : StronglyMeasurable[ℱ 0] (fun ω ↦ v 0 (X₀ ω)) :=
    hv0_cont.comp_stronglyMeasurable hX.stronglyMeasurable_init
  refine ⟨hM_int, hM_zero, fun s t hst ht ↦ ?_⟩
  have h1 : P[(fun ω ↦ martingaleProcess f v (fun s ω' ↦ X s.toNNReal ω') (t : ℝ) ω) | ℱ s] =ᵐ[P]
      P[(fun ω ↦ v 0 (X₀ ω) + multiLocalItoIntegral hX.isBrownian H t ω) | ℱ s] :=
    condExp_congr_ae (hM_ae t ht)
  have h2 : P[(fun ω ↦ v 0 (X₀ ω) + multiLocalItoIntegral hX.isBrownian H t ω) | ℱ s] =ᵐ[P]
      P[(fun ω ↦ v 0 (X₀ ω)) | ℱ s] + P[multiLocalItoIntegral hX.isBrownian H t | ℱ s] :=
    condExp_add h0_int (hI_int t) (ℱ s)
  have h3 : P[(fun ω ↦ v 0 (X₀ ω)) | ℱ s] =ᵐ[P] fun ω ↦ v 0 (X₀ ω) :=
    EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le s)
      (hv0_sm.mono (ℱ.mono _root_.zero_le)) h0_int)
  exact h1.trans (h2.trans ((h3.add (hI_mart hst)).trans (hM_ae s (hst.trans ht)).symm))

/-- Identity equating the discretized martingale residual Eq. (37) with
`h * 𝔼[R(t, x, ξ; v)]` (Eq. (38)). -/
theorem mul_integral_rdmResidual_eq {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : Ω → EuclideanSpace ℝ (Fin q))
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    {h : ℝ} (hh : h ≠ 0) (t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hint : Integrable (fun ω ↦ v (t + h) (x + rdmShift μ σ v h t x (ξ ω))) P) :
    h * (∫ ω, rdmResidual μ σ f h v t x (ξ ω) ∂P) =
      (∫ ω, v (t + h) (x + rdmShift μ σ v h t x (ξ ω)) ∂P) - v t x - h * f t x (v t x) := by
  simp_rw [rdmResidual_apply]
  have hsub : Integrable (fun ω ↦ v (t + h) (x + rdmShift μ σ v h t x (ξ ω)) - v t x) P :=
    hint.sub (integrable_const _)
  have hdiv : Integrable (fun ω ↦ (v (t + h) (x + rdmShift μ σ v h t x (ξ ω)) - v t x) / h) P :=
    hsub.div_const h
  rw [integral_sub hdiv (integrable_const _), integral_div, integral_sub hint (integrable_const _),
    integral_const, integral_const, probReal_univ, one_smul, smul_eq_mul, one_mul, mul_sub,
    mul_div_cancel₀ _ hh]

/-- Exact equivalence between the RDM equation `𝔼[R(t_n, x, ξ; v)] = 0`, the discretized martingale
condition Eq. (37), and the implicit Euler FBSDE scheme Eq. (39) on
the time grid `t_n = timeGrid T N n` (`h = T / N ≠ 0`). -/
theorem integral_rdmResidual_eq_zero_iff_eulerFBSDE {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : Ω → EuclideanSpace ℝ (Fin q))
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    {T : ℝ} {N : ℕ} (hT : T ≠ 0) (hN : N ≠ 0) (n : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (hint : Integrable (fun ω ↦
      v (timeGrid T N (n + 1)) (x + rdmShift μ σ v (T / (N : ℝ)) (timeGrid T N n) x (ξ ω))) P) :
    (∫ ω, rdmResidual μ σ f (T / (N : ℝ)) v (timeGrid T N n) x (ξ ω) ∂P = 0 ↔
      (∫ ω, v (timeGrid T N (n + 1))
          (x + rdmShift μ σ v (T / (N : ℝ)) (timeGrid T N n) x (ξ ω)) ∂P) -
        v (timeGrid T N n) x - (T / (N : ℝ)) * f (timeGrid T N n) x (v (timeGrid T N n) x) = 0) ∧
    (∫ ω, rdmResidual μ σ f (T / (N : ℝ)) v (timeGrid T N n) x (ξ ω) ∂P = 0 ↔
      v (timeGrid T N n) x =
        (∫ ω, v (timeGrid T N (n + 1))
            (x + rdmShift μ σ v (T / (N : ℝ)) (timeGrid T N n) x (ξ ω)) ∂P) -
          (T / (N : ℝ)) * f (timeGrid T N n) x (v (timeGrid T N n) x)) := by
  have hh : T / (N : ℝ) ≠ 0 := div_ne_zero hT (Nat.cast_ne_zero.mpr hN)
  have hint' : Integrable (fun ω ↦ v (timeGrid T N n + T / (N : ℝ))
      (x + rdmShift μ σ v (T / (N : ℝ)) (timeGrid T N n) x (ξ ω))) P := by
    rwa [← timeGrid_succ]
  have hid := mul_integral_rdmResidual_eq P ξ μ σ f v hh (timeGrid T N n) x hint'
  rw [← timeGrid_succ] at hid
  have hmul0 : ∫ ω, rdmResidual μ σ f (T / (N : ℝ)) v (timeGrid T N n) x (ξ ω) ∂P = 0 ↔
      (T / (N : ℝ)) * ∫ ω, rdmResidual μ σ f (T / (N : ℝ)) v (timeGrid T N n) x (ξ ω) ∂P = 0 :=
    ⟨fun h0 ↦ by rw [h0, mul_zero], fun h0 ↦ (mul_eq_zero.mp h0).resolve_left hh⟩
  rw [hmul0, hid]
  exact ⟨Iff.rfl, ⟨fun h0 ↦ by linarith, fun h0 ↦ by linarith⟩⟩

/-- **Discrepancy 4 (Section 2.5 martingale sign counterexample)**: on `MultiWienerSpace (Fin 1)`
with `d = q = 1`, `T = 1`, `μ = 0`, `σ = 1`, `f = 1`, `g = 1`, and exact `C^{1,2}` PDE solution
`v(t, x) = t` driven by standard 1D Brownian motion `X_t`, the repaired `martingaleProcess`
(`- \int_0^t f ds`) is an exact martingale matching the zero RDM residual expectation (`- h f`),
whereas the literal `literalMartingaleProcess` (`+ \int_0^t f ds` from Eq. (33)) has
increment expectation `2 h ≠ 0` whenever `0 ≤ t`, `0 < h`, `t + h ≤ 1`. -/
theorem not_martingale_literalMartingaleProcess :
    let P := multiWienerMeasure (Fin 1)
    let μ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) := fun _ _ _ ↦ 0
    let σ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ _ ↦ 1
    let f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun _ _ _ ↦ 1
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
    let v : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t _ ↦ t
    let X : ℝ≥0 → MultiWienerSpace (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun t ω ↦ WithLp.toLp 2 fun _ ↦ multiWienerCoord 0 t ω
    let Xr : ℝ → MultiWienerSpace (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun s ω ↦ X s.toNNReal ω
    IsQuasilinearPDESolution μ σ f g 1 v ∧
      IsC12On 0 1 v ∧
      IsDiffusionSDESolution (multiWienerFiltration (Fin 1)) (multiWienerCoord (κ := Fin 1))
        P (fun t x ↦ μ t x (v t x)) (fun t x ↦ σ t x (v t x)) 0 1 (fun _ ↦ 0) X ∧
      (∀ t h : ℝ, 0 ≤ t → 0 < h → t + h ≤ 1 →
        ∫ ω, (martingaleProcess f v Xr (t + h) ω - martingaleProcess f v Xr t ω) ∂P = 0 ∧
        (∀ x : EuclideanSpace ℝ (Fin 1),
          h * ∫ z, rdmResidual μ σ f h v t x z ∂stdGaussian (EuclideanSpace ℝ (Fin 1)) = 0) ∧
        ∫ ω, (literalMartingaleProcess f v Xr (t + h) ω -
          literalMartingaleProcess f v Xr t ω) ∂P = 2 * h ∧
        ∫ ω, (literalMartingaleProcess f v Xr (t + h) ω -
          literalMartingaleProcess f v Xr t ω) ∂P ≠ 0) := by
  let P := multiWienerMeasure (Fin 1)
  let μ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) := fun _ _ _ ↦ 0
  let σ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ _ ↦ 1
  let f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun _ _ _ ↦ 1
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
  let v : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t _ ↦ t
  let X : ℝ≥0 → MultiWienerSpace (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun t ω ↦ WithLp.toLp 2 fun _ ↦ multiWienerCoord 0 t ω
  let Xr : ℝ → MultiWienerSpace (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun s ω ↦ X s.toNNReal ω
  have hpde : IsQuasilinearPDESolution μ σ f g 1 v := by
    refine ⟨fun t _ x ↦ ?_, fun x ↦ rfl⟩
    have hpt : partialT v t x = 1 := by
      rw [partialT_apply]; exact (hasDerivAt_id t).deriv
    have hgx : gradX v t x = 0 := by
      ext i; rw [gradX_apply, show v t = fun _ ↦ t from rfl, fderiv_const_apply]; simp
    have hhx : hessianX v t x = 0 := by
      ext i j
      rw [hessianX_apply, spatialPartial_apply,
        show spatialPartial j (v t) = fun _ ↦ (0 : ℝ) from funext fun y ↦ by
          rw [spatialPartial_apply, show v t = fun _ ↦ t from rfl, fderiv_const_apply]; simp,
        fderiv_const_apply]
      simp
    simp only [quasilinearOp_apply, hpt, hgx, hhx, μ, σ, f]
    simp
  have hv_c12 : IsC12On 0 1 v := IsC12On.of_contDiff 0 1 contDiff_fst
  have hsde : IsDiffusionSDESolution (multiWienerFiltration (Fin 1))
      (multiWienerCoord (κ := Fin 1)) P (fun t x ↦ μ t x (v t x))
      (fun t x ↦ σ t x (v t x)) 0 1 (fun _ ↦ 0) X := by
    let hW := isFilteredIndepPreBrownian_multiWiener (Fin 1)
    have hcW : ∀ k : Fin 1, ∀ᵐ ω ∂P, Continuous (fun r ↦ multiWienerCoord k r ω) :=
      fun k ↦ .of_forall (continuous_multiWienerCoord k)
    have hlin : IsLinearItoSDESolution (multiWienerFiltration (Fin 1))
        (multiWienerCoord (κ := Fin 1)) P hW.coord_isFilteredPreBrownianReal
        0 (fun _ _ ↦ 0) 0 (fun k _ _ ↦ WithLp.toLp 2 fun i ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) i k)
        (fun _ ↦ 0) X := by
      rw [isLinearItoSDESolution_iff]
      intro i
      have hi0 : i = 0 := Subsingleton.elim i 0
      subst hi0
      have hX_eq : (fun (t : ℝ≥0) ω ↦ (X t ω).ofLp 0) = fun t ω ↦ multiWienerCoord 0 t ω := rfl
      have hb_eq : (fun (s : ℝ≥0) ω ↦
          Matrix.mulVec ((0 : ℝ≥0 → Matrix (Fin 1) (Fin 1) ℝ) s) (X s ω).ofLp 0 +
            (0 : EuclideanSpace ℝ (Fin 1)).ofLp 0) = fun _ _ ↦ 0 := by
        ext s ω; simp [Matrix.zero_mulVec]
      have hσ_eq : (fun (k : Fin 1) (s : ℝ≥0) ω ↦
          Matrix.mulVec ((0 : Fin 1 → ℝ≥0 → Matrix (Fin 1) (Fin 1) ℝ) k s) (X s ω).ofLp 0 +
            (WithLp.toLp 2 (fun i' ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) i' k)).ofLp 0) =
          fun _ _ _ ↦ 1 := by
        ext k s ω
        have hk0 : k = 0 := Subsingleton.elim k 0
        subst hk0
        simp [Matrix.zero_mulVec]
      rw [hX_eq, hb_eq, hσ_eq]
      have hcont : ∀ ω : MultiWienerSpace (Fin 1), Continuous (fun t : ℝ≥0 ↦
          multiWienerCoord 0 t ω) := continuous_multiWienerCoord 0
      have had : StronglyAdapted (multiWienerFiltration (Fin 1))
          (fun (t : ℝ≥0) ω ↦ multiWienerCoord 0 t ω) :=
        fun t ↦ (adapted_multiWienerCoord 0 t).stronglyMeasurable
      rw [isMultiItoProcess_iff]
      refine ⟨stronglyMeasurable_const, memLp_const _,
        had.isStronglyPredictable_of_continuous hcont, .of_forall hcont, fun t ↦ ?_,
        TauCeti.brownianIntegrable_const_iff.mpr ⟨stronglyMeasurable_const, memLp_const _⟩,
        fun _ ↦ TauCeti.brownianIntegrable_const_iff.mpr ⟨stronglyMeasurable_const, memLp_const _⟩,
        fun t ↦ ?_⟩
      · have h1 := (hW.coord_isFilteredPreBrownianReal 0).memLp_itoIntegral (.of_forall hcont)
          (TauCeti.brownianIntegrable_const_iff.mpr
            ⟨stronglyMeasurable_const, memLp_const (1 : ℝ)⟩) t
        have h2 := ((hW.coord_isFilteredPreBrownianReal 0).itoIntegral_one_indist
          (.of_forall hcont)).ae_eq_eval t
        exact h1.ae_eq h2
      · have hid := ((hW.coord_isFilteredPreBrownianReal 0).itoIntegral_one_indist
          (.of_forall hcont)).ae_eq_eval t
        filter_upwards [hid] with ω hω
        have h1 : (hW.coord_isFilteredPreBrownianReal 0).itoIntegral (fun _ _ ↦ (1 : ℝ)) t ω =
            multiWienerCoord 0 t ω := hω
        simp [h1]
    exact isDiffusionSDESolution_of_isLinearItoSDESolution hW hcW hlin 0 1
      (by refine .of_forall fun ω r _ i ↦ ?_; simp [μ, Matrix.zero_mulVec])
      (fun r _ ω i k ↦ by simp [σ, Matrix.zero_mulVec])
  refine ⟨hpde, hv_c12, hsde, fun t h _ hh _ ↦ ?_⟩
  refine ⟨by simp [intervalIntegral.integral_const, smul_eq_mul], fun x ↦ ?_, ?_, ?_⟩
  · have hP : IsProbabilityMeasure (stdGaussian (EuclideanSpace ℝ (Fin 1))) := inferInstance
    have hid := mul_integral_rdmResidual_eq (stdGaussian (EuclideanSpace ℝ (Fin 1))) id
      (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 1) (fun t _ ↦ t)
      hh.ne' t x (integrable_const _)
    simp only [id_eq] at hid
    rw [hid]
    simp [probReal_univ]
  · simp [literalMartingaleProcess_apply, intervalIntegral.integral_const, smul_eq_mul,
      probReal_univ]
    ring
  · simp [literalMartingaleProcess_apply, intervalIntegral.integral_const, smul_eq_mul,
      probReal_univ]
    linarith

end MartingaleAndFBSDE

end Papers.arxiv_2506_20308
