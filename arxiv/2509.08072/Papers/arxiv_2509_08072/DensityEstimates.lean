module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Younghun Hong, Stephen Pankavich, "The
   non-relativistic limit of scattering states for the Vlasov equation with short-range
   interaction potentials", arXiv:2509.08072, https://arxiv.org/abs/2509.08072. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.Analysis.KineticTransport.RelativisticDispersion
public import Papers.arxiv_2509_08072.WaveOperators

import PaperLib.Analysis.KineticTransport.KernelInterpolation
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Macroscopic Density Conservation, Decay, and First-Order Gradient Bounds (`arXiv:2509.08072v1`)

Uniform-in-$c$ ($1 \le c \le \infty$) macroscopic spatial density estimates, spatial $C^1$
regularity, joint continuity, and non-extra-decay spatial gradient bounds for perturbed
relativistic and non-relativistic Vlasov characteristic flows.

## Main declarations

- Flow distributions and wave-operator representation: `perturbedFlowDist`, `wavePullbackDist`,
  `wavePullbackDist_eq_perturbedFlowDist`, `perturbedFlowDist_eq_wavePullbackDist`,
  `momentumAverage_perturbedFlowDist_eq`.
- Macroscopic density conservation and $(1 + t)^{-3}$ decay:
  `integrable_jb_neg_rpow_E3`, `integrable_momentumAverage_perturbedFlowDist`,
  `integral_momentumAverage_perturbedFlowDist`,
  `integral_abs_momentumAverage_perturbedFlowDist_le`,
  `integral_abs_momentumAverage_perturbedFlowDist`, `densitySupConst`, `densitySupConst_pos`,
  `abs_momentumAverage_perturbedFlowDist_le`,
  `abs_momentumAverage_perturbedFlowDist_le_of_isSmallInitialData`.
- Spatial $C^1$ regularity, joint continuity, and first-order gradient bounds:
  `contDiff_finiteWaveOpInv_joint`, `contDiff_momentumAverage_perturbedFlowDist`,
  `fderiv_momentumAverage_perturbedFlowDist`,
  `continuous_uncurry_momentumAverage_perturbedFlowDist`,
  `continuous_fderiv_momentumAverage_perturbedFlowDist`,
  `integral_norm_fderiv_momentumAverage_le`, `integral_norm_fderiv_momentumAverage_le_two`,
  `integral_norm_fderiv_momentumAverage_zeroField_le`,
  `integral_norm_fderiv_momentumAverage_top_le`, `norm_fderiv_momentumAverage_le_three_decay`.

## Source correspondence

Specification file `relativistic_Vlasov_equation.tex`:
- Section 3.3 (Proposition 3.8, `(3.11)`--`(3.14)`).
- Section 3.3 (Proposition 3.10, `(3.15)` and `(3.18)`).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_08072

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace NNReal RealInnerProductSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Perturbed Flow Distribution and Wave-Operator Pullback -/

section FlowDistributions

section Defs
variable (c : WithTop ℝ) (E : ℝ → E3 → E3) (f₀ : E3 → E3 → ℝ)

/-- Phase-space distribution $f_c(t, x, p) = f^0(\mathcal{X}_c(0, t, x, p),
\mathcal{P}_c(0, t, x, p))$ transported along the backward characteristic flow. -/
@[expose, nolint defsWithUnderscore] def perturbedFlowDist (t : ℝ) (x p : E3) : ℝ :=
  f₀ (charX c E 0 t x p) (charP c E 0 t x p)

lemma perturbedFlowDist_def :
    perturbedFlowDist c E f₀ = fun t x p ↦ f₀ (charX c E 0 t x p) (charP c E 0 t x p) := rfl

@[simp, grind =] lemma perturbedFlowDist_apply (t : ℝ) (x p : E3) :
    perturbedFlowDist c E f₀ t x p = f₀ (charX c E 0 t x p) (charP c E 0 t x p) := rfl

@[grind =] lemma perturbedFlowDist_zero_time (x p : E3) :
    perturbedFlowDist c E f₀ 0 x p = f₀ x p := by simp

/-- Wave-operator pullback profile $g_c(t, x, p) = f^0(\mathcal{W}_c(t)^{-1}(x, p))$. -/
@[expose, nolint defsWithUnderscore] def wavePullbackDist (t : ℝ) (x p : E3) : ℝ :=
  f₀ (finiteWaveOpInv c E t (x, p)).1 (finiteWaveOpInv c E t (x, p)).2

lemma wavePullbackDist_def : wavePullbackDist c E f₀ =
    fun t x p ↦ f₀ (finiteWaveOpInv c E t (x, p)).1 (finiteWaveOpInv c E t (x, p)).2 := rfl

@[simp, grind =] lemma wavePullbackDist_apply (t : ℝ) (x p : E3) :
    wavePullbackDist c E f₀ t x p =
      f₀ (finiteWaveOpInv c E t (x, p)).1 (finiteWaveOpInv c E t (x, p)).2 := rfl

@[grind =] lemma wavePullbackDist_zero_time (x p : E3) :
    wavePullbackDist c E f₀ 0 x p = f₀ x p := by simp
end Defs

lemma perturbedFlowDist_nonneg {c : WithTop ℝ} {E : ℝ → E3 → E3} {f₀ : E3 → E3 → ℝ}
    (hf₀ : ∀ x p : E3, 0 ≤ f₀ x p) (t : ℝ) (x p : E3) :
    0 ≤ perturbedFlowDist c E f₀ t x p := hf₀ _ _

/-- Forward free-flow relation $g_c(t, x, p) = f_c(t, x + t v_c(p), p)$. -/
theorem wavePullbackDist_eq_perturbedFlowDist (c : WithTop ℝ) (E : ℝ → E3 → E3)
    (f₀ : E3 → E3 → ℝ) (t : ℝ) (x p : E3) :
    wavePullbackDist c E f₀ t x p =
      perturbedFlowDist c E f₀ t (x + t • KineticTransport.relativisticVelocity c p) p := by
  simp [wavePullbackDist_apply, perturbedFlowDist_apply, finiteWaveOpInv_apply, freeFlow_apply]

/-- Backward free-flow relation $f_c(t, x, p) = g_c(t, x - t v_c(p), p)$. -/
theorem perturbedFlowDist_eq_wavePullbackDist (c : WithTop ℝ) (E : ℝ → E3 → E3)
    (f₀ : E3 → E3 → ℝ) (t : ℝ) (x p : E3) :
    perturbedFlowDist c E f₀ t x p =
      wavePullbackDist c E f₀ t (x - t • KineticTransport.relativisticVelocity c p) p := by
  rw [wavePullbackDist_eq_perturbedFlowDist, sub_add_cancel]

/-- Free-flow dispersive representation $\rho_{f_c}(t, x) = T_c^1[g_c(t)](t, x)$ of the
macroscopic density of `perturbedFlowDist`. -/
theorem momentumAverage_perturbedFlowDist_eq (c : WithTop ℝ) (E : ℝ → E3 → E3)
    (f₀ : E3 → E3 → ℝ) (t : ℝ) (x : E3) :
    momentumAverage (perturbedFlowDist c E f₀ t) x =
      KineticTransport.interpFreeFlowIntegral c 1 t (wavePullbackDist c E f₀ t) volume x := by
  rw [momentumAverage_apply, KineticTransport.interpFreeFlowIntegral_apply]
  exact integral_congr_ae (ae_of_all _ fun p ↦ by
    dsimp only; rw [KineticTransport.interpVelocity_one, perturbedFlowDist_eq_wavePullbackDist])

/-- Auxiliary bound/regularity lemma `interpFreeFlowIntegral_one_eq`
for perturbed-flow estimates. -/
lemma interpFreeFlowIntegral_one_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : WithTop ℝ) (t : ℝ) (h : E3 → E3 → F) (x : E3) :
    KineticTransport.interpFreeFlowIntegral c 1 t h volume x =
      ∫ p : E3, h (x - t • KineticTransport.relativisticVelocity c p) p := by
  simp_rw [KineticTransport.interpFreeFlowIntegral_apply, KineticTransport.interpVelocity_one]

end FlowDistributions

/-! ### 2. Macroscopic Density Conservation and $(1 + t)^{-3}$ Dispersive Decay -/

section DensityBounds

private def finiteWaveOpInvMeasurableEquiv {E : ℝ → E3 → E3} (hE : IsCompactBoundedForceField E)
    (c : WithTop ℝ) (t : ℝ) : (E3 × E3) ≃ᵐ (E3 × E3) where
  toFun := finiteWaveOpInv c E t
  invFun := finiteWaveOp c E t
  left_inv := finiteWaveOp_finiteWaveOpInv hE c t
  right_inv := finiteWaveOpInv_finiteWaveOp hE c t
  measurable_toFun := (contDiff_finiteWaveOpInv hE c t).continuous.measurable
  measurable_invFun := (contDiff_finiteWaveOp hE c t).continuous.measurable

/-- Auxiliary bound/regularity lemma `integrable_comp_finiteWaveOpInv_iff`
for perturbed-flow estimates. -/
lemma integrable_comp_finiteWaveOpInv_iff {G : Type*} [NormedAddCommGroup G]
    {E : ℝ → E3 → E3} (hE : IsCompactBoundedForceField E) (c : WithTop ℝ) (t : ℝ)
    (g : E3 × E3 → G) :
    Integrable (fun q : E3 × E3 ↦ g (finiteWaveOpInv c E t q)) volume ↔ Integrable g volume :=
  (measurePreserving_finiteWaveOpInv hE c t).integrable_comp_emb
    (finiteWaveOpInvMeasurableEquiv hE c t).measurableEmbedding

/-- Auxiliary bound/regularity lemma `integral_comp_finiteWaveOpInv`
for perturbed-flow estimates. -/
lemma integral_comp_finiteWaveOpInv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {E : ℝ → E3 → E3} (hE : IsCompactBoundedForceField E) (c : WithTop ℝ) (t : ℝ)
    (g : E3 × E3 → G) :
    ∫ q : E3 × E3, g (finiteWaveOpInv c E t q) = ∫ q : E3 × E3, g q :=
  (measurePreserving_finiteWaveOpInv hE c t).integral_comp'
    (f := finiteWaveOpInvMeasurableEquiv hE c t) g

/-- Spatial $L^1(\mathbb{R}^3)$ integrability of `momentumAverage (perturbedFlowDist c E f₀ t)`
whenever `f₀` is integrable on $\mathbb{R}^3 \times \mathbb{R}^3$. -/
theorem integrable_momentumAverage_perturbedFlowDist {E : ℝ → E3 → E3}
    (hE : IsCompactBoundedForceField E) (c : WithTop ℝ) {f₀ : E3 → E3 → ℝ}
    (hf₀ : Integrable (Function.uncurry f₀) volume) (t : ℝ) :
    Integrable (momentumAverage (perturbedFlowDist c E f₀ t)) volume := by
  rw [funext (momentumAverage_perturbedFlowDist_eq c E f₀ t)]
  exact KineticTransport.integrable_interpFreeFlowIntegral_volume c 1 t
    ((integrable_comp_finiteWaveOpInv_iff hE c t (Function.uncurry f₀)).mpr hf₀)

/-- Exact signed mass conservation
$\int_{\mathbb{R}^3} \rho_{f_c}(t, x)\,dx =
\iint_{\mathbb{R}^3 \times \mathbb{R}^3} f^0(x, p)\,dx\,dp$
for $f^0 \in L^1(\mathbb{R}^3 \times \mathbb{R}^3)$. -/
theorem integral_momentumAverage_perturbedFlowDist {E : ℝ → E3 → E3}
    (hE : IsCompactBoundedForceField E) (c : WithTop ℝ) {f₀ : E3 → E3 → ℝ}
    (hf₀ : Integrable (Function.uncurry f₀) volume) (t : ℝ) :
    ∫ x : E3, momentumAverage (perturbedFlowDist c E f₀ t) x = ∫ q : E3 × E3, f₀ q.1 q.2 := by
  have hg_int := (integrable_comp_finiteWaveOpInv_iff hE c t (Function.uncurry f₀)).mpr hf₀
  simp_rw [momentumAverage_perturbedFlowDist_eq]
  rw [KineticTransport.integral_interpFreeFlowIntegral_volume_eq c 1 t hg_int]
  exact integral_comp_finiteWaveOpInv hE c t (Function.uncurry f₀)

/-- General $L^1_x$ contraction bound
$\int_{\mathbb{R}^3} |\rho_{f_c}(t, x)|\,dx \le
\iint_{\mathbb{R}^3 \times \mathbb{R}^3} |f^0(x, p)|\,dx\,dp$
without sign assumptions on $f^0$. -/
theorem integral_abs_momentumAverage_perturbedFlowDist_le {E : ℝ → E3 → E3}
    (hE : IsCompactBoundedForceField E) (c : WithTop ℝ) {f₀ : E3 → E3 → ℝ}
    (hf₀ : Integrable (Function.uncurry f₀) volume) (t : ℝ) :
    ∫ x : E3, |momentumAverage (perturbedFlowDist c E f₀ t) x| ≤ ∫ q : E3 × E3, |f₀ q.1 q.2| := by
  have hg_int := (integrable_comp_finiteWaveOpInv_iff hE c t (Function.uncurry f₀)).mpr hf₀
  simpa only [momentumAverage_perturbedFlowDist_eq, ← Real.norm_eq_abs] using
    (KineticTransport.integral_norm_interpFreeFlowIntegral_volume_le c 1 t hg_int).trans_eq
      (integral_comp_finiteWaveOpInv hE c t (fun q : E3 × E3 ↦ ‖f₀ q.1 q.2‖))

/-- Exact $L^1$ conservation $\|\rho_{f_c}(t)\|_{L^1_x} = \|f^0\|_{L^1_{x, p}}$ for nonnegative
$f^0 \in L^1(\mathbb{R}^3 \times \mathbb{R}^3)$. -/
theorem integral_abs_momentumAverage_perturbedFlowDist {E : ℝ → E3 → E3}
    (hE : IsCompactBoundedForceField E) (c : WithTop ℝ) {f₀ : E3 → E3 → ℝ}
    (hf₀ : Integrable (Function.uncurry f₀) volume) (hf₀_nn : ∀ x p : E3, 0 ≤ f₀ x p) (t : ℝ) :
    ∫ x : E3, |momentumAverage (perturbedFlowDist c E f₀ t) x| = ∫ q : E3 × E3, |f₀ q.1 q.2| := by
  have h1 : ∀ x : E3, |momentumAverage (perturbedFlowDist c E f₀ t) x| =
      momentumAverage (perturbedFlowDist c E f₀ t) x := fun x ↦
    abs_of_nonneg (momentumAverage_nonneg (perturbedFlowDist_nonneg hf₀_nn t x))
  have h2 : ∀ q : E3 × E3, |f₀ q.1 q.2| = f₀ q.1 q.2 := fun q ↦ abs_of_nonneg (hf₀_nn q.1 q.2)
  simp_rw [h1, h2]
  exact integral_momentumAverage_perturbedFlowDist hE c hf₀ t

private lemma japaneseBracket_le_one_add_norm_sub_mul (q p : E3) :
    TauCeti.PDE.japaneseBracket q ≤ (1 + ‖q - p‖) * TauCeti.PDE.japaneseBracket p := by
  rw [TauCeti.PDE.japaneseBracket_apply,
    Real.sqrt_le_left (mul_nonneg (by positivity) (TauCeti.PDE.japaneseBracket_nonneg p)),
    mul_pow, TauCeti.PDE.japaneseBracket_sq]
  have hsq : ‖q‖ ^ 2 ≤ (‖p‖ + ‖q - p‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
    (by simpa only [add_sub_cancel] using norm_add_le p (q - p)) 2
  nlinarith [norm_nonneg p, norm_nonneg (q - p), sq_nonneg (‖p‖ - 1), sq_nonneg ‖q - p‖,
    sq_nonneg (‖q - p‖ * ‖p‖)]

/-- Auxiliary bound/regularity lemma `norm_comp_waveOp_le_japaneseBracket_neg`
for perturbed-flow estimates. -/
lemma norm_comp_waveOp_le_japaneseBracket_neg {F : Type*} [NormedAddCommGroup F]
    {R s r B : ℝ} (hR : 0 ≤ R) (hs : 0 ≤ s) (hr : 0 ≤ r) {w z : E3 × E3}
    (hwz : ‖w - z‖ ≤ R) {H : E3 → E3 → F}
    (hH : TauCeti.PDE.japaneseBracket w.1 ^ s * TauCeti.PDE.japaneseBracket w.2 ^ r *
      ‖H w.1 w.2‖ ≤ B) :
    TauCeti.PDE.japaneseBracket z.1 ^ s * TauCeti.PDE.japaneseBracket z.2 ^ r * ‖H w.1 w.2‖ ≤
        (1 + R) ^ (s + r) * max B 0 ∧
      ‖H w.1 w.2‖ ≤ (1 + R) ^ (s + r) * max B 0 *
        TauCeti.PDE.japaneseBracket z.1 ^ (-s) * TauCeti.PDE.japaneseBracket z.2 ^ (-r) := by
  have h1R : 0 < 1 + R := by linarith
  have hb : ∀ u v : E3, ‖u - v‖ ≤ R →
      TauCeti.PDE.japaneseBracket u ≤ (1 + R) * TauCeti.PDE.japaneseBracket v := fun u v huv ↦
    (japaneseBracket_le_one_add_norm_sub_mul u v).trans <|
      mul_le_mul_of_nonneg_right (by linarith) (TauCeti.PDE.japaneseBracket_nonneg _)
  have hp1 := (Real.rpow_le_rpow (TauCeti.PDE.japaneseBracket_nonneg _) (hb z.1 w.1
    (by rw [norm_sub_rev, ← Prod.fst_sub w z]; exact (norm_fst_le _).trans hwz)) hs).trans_eq
    (Real.mul_rpow h1R.le (TauCeti.PDE.japaneseBracket_nonneg _))
  have hp2 := (Real.rpow_le_rpow (TauCeti.PDE.japaneseBracket_nonneg _) (hb z.2 w.2
    (by rw [norm_sub_rev, ← Prod.snd_sub w z]; exact (norm_snd_le _).trans hwz)) hr).trans_eq
    (Real.mul_rpow h1R.le (TauCeti.PDE.japaneseBracket_nonneg _))
  have hmul := mul_le_mul hp1 hp2 (Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_nonneg _) r)
    (mul_nonneg (Real.rpow_nonneg h1R.le s)
      (Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_nonneg _) s))
  have htop : TauCeti.PDE.japaneseBracket z.1 ^ s * TauCeti.PDE.japaneseBracket z.2 ^ r *
      ‖H w.1 w.2‖ ≤ (1 + R) ^ (s + r) * max B 0 := calc
    TauCeti.PDE.japaneseBracket z.1 ^ s * TauCeti.PDE.japaneseBracket z.2 ^ r * ‖H w.1 w.2‖
        ≤ ((1 + R) ^ s * TauCeti.PDE.japaneseBracket w.1 ^ s) *
            ((1 + R) ^ r * TauCeti.PDE.japaneseBracket w.2 ^ r) * ‖H w.1 w.2‖ :=
          mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
    _ = (1 + R) ^ (s + r) * (TauCeti.PDE.japaneseBracket w.1 ^ s *
          TauCeti.PDE.japaneseBracket w.2 ^ r * ‖H w.1 w.2‖) := by rw [Real.rpow_add h1R]; ring
    _ ≤ (1 + R) ^ (s + r) * max B 0 :=
          mul_le_mul_of_nonneg_left (hH.trans (le_max_left B 0)) (Real.rpow_nonneg h1R.le _)
  refine ⟨htop, ?_⟩
  have h1 := TauCeti.PDE.japaneseBracket_pos z.1; have h2 := TauCeti.PDE.japaneseBracket_pos z.2
  rw [Real.rpow_neg h1.le, Real.rpow_neg h2.le, mul_assoc _ _ (_ ^ r)⁻¹, ← mul_inv,
    le_mul_inv_iff₀ (mul_pos (Real.rpow_pos_of_pos h1 s) (Real.rpow_pos_of_pos h2 r))]
  linarith [htop]

private lemma waveOpInv_sub_le_alpha_bound {α η₀ : ℝ} (hα : 1 < α) (hη : η₀ ≤ α)
    {E : ℝ → E3 → E3} (hE : IsDecayingForceField α η₀ E) (c : WithTop ℝ) {t : ℝ} (ht : 0 ≤ t)
    (z : E3 × E3) :
    ‖finiteWaveOpInv c E t z - z‖ ≤ 1 + 4 * α / (α - 1) := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  exact (norm_finiteWaveOpInv_sub_le hα hE c ht z).trans <|
    (mul_le_mul_of_nonneg_right hη (by positivity)).trans_eq
      (by field_simp [hα0.ne', hα1.ne']; ring)

/-- Auxiliary bound/regularity lemma `japaneseBracket_mul_wavePullback_le`
for perturbed-flow estimates. -/
lemma japaneseBracket_mul_wavePullback_le {F : Type*} [NormedAddCommGroup F]
    {α η₀ s r M : ℝ} (hα : 1 < α) (hη : η₀ ≤ α) (hs : 0 ≤ s) (hr : 0 ≤ r)
    {E : ℝ → E3 → E3} (hE : IsDecayingForceField α η₀ E) (c : WithTop ℝ) {t : ℝ} (ht : 0 ≤ t)
    {H : E3 → E3 → F}
    (hH : ∀ x p : E3,
      TauCeti.PDE.japaneseBracket x ^ s * TauCeti.PDE.japaneseBracket p ^ r * ‖H x p‖ ≤ M)
    (y p : E3) :
    (TauCeti.PDE.japaneseBracket y ^ s * TauCeti.PDE.japaneseBracket p ^ r *
        ‖H (finiteWaveOpInv c E t (y, p)).1 (finiteWaveOpInv c E t (y, p)).2‖ ≤
      (2 + 4 * α / (α - 1)) ^ (s + r) * max M 0) ∧
    (‖H (finiteWaveOpInv c E t (y, p)).1 (finiteWaveOpInv c E t (y, p)).2‖ ≤
      (2 + 4 * α / (α - 1)) ^ (s + r) * max M 0 *
        TauCeti.PDE.japaneseBracket y ^ (-s) * TauCeti.PDE.japaneseBracket p ^ (-r)) := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  simpa [show 1 + (1 + 4 * α / (α - 1)) = 2 + 4 * α / (α - 1) by ring] using
    norm_comp_waveOp_le_japaneseBracket_neg (by positivity) hs hr
      (waveOpInv_sub_le_alpha_bound hα hη hE c ht (y, p)) (hH _ _)

/-- Auxiliary bound/regularity lemma `integrable_jb_neg_rpow_E3` for perturbed-flow estimates. -/
lemma integrable_jb_neg_rpow_E3 {r : ℝ} (hr : 3 < r) :
    Integrable (fun x : E3 ↦ TauCeti.PDE.japaneseBracket x ^ (-r)) volume :=
  KineticTransport.integrable_japaneseBracket_neg_rpow
    (by rw [finrank_euclideanSpace_fin]; exact_mod_cast hr)

/-- Auxiliary bound/regularity lemma `integral_japaneseBracket_neg_rpow_pos`
for perturbed-flow estimates. -/
lemma integral_japaneseBracket_neg_rpow_pos {s : ℝ} (hs : 3 < s) :
    0 < ∫ y : E3, TauCeti.PDE.japaneseBracket y ^ (-s) := by
  refine (MeasureTheory.integral_pos_iff_support_of_nonneg (fun y ↦ Real.rpow_nonneg
    (TauCeti.PDE.japaneseBracket_pos y).le _) (integrable_jb_neg_rpow_E3 hs)).mpr ?_
  rw [show Function.support (fun y : E3 ↦ TauCeti.PDE.japaneseBracket y ^ (-s)) = Set.univ from
    Set.eq_univ_iff_forall.mpr fun y ↦ (Real.rpow_pos_of_pos
      (TauCeti.PDE.japaneseBracket_pos y) _).ne']
  exact Measure.measure_univ_pos.mpr (NeZero.ne volume)

/-- Explicit positive constant governing the uniform $(1 + t)^{-3}$ spatial $L^\infty$ decay of
`momentumAverage (perturbedFlowDist c E f₀ t)` for $1 < \alpha$ and $s > 3$. -/
@[expose, nolint defsWithUnderscore] def densitySupConst (α s : ℝ) : ℝ :=
  8 * max (∫ p : E3, TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ))
    (∫ y : E3, TauCeti.PDE.japaneseBracket y ^ (-s)) * (2 + 4 * α / (α - 1)) ^ (s + 5)

lemma densitySupConst_def : densitySupConst = fun α s ↦
    8 * max (∫ p : E3, TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ))
      (∫ y : E3, TauCeti.PDE.japaneseBracket y ^ (-s)) * (2 + 4 * α / (α - 1)) ^ (s + 5) := rfl

@[simp, grind =] lemma densitySupConst_apply (α s : ℝ) :
    densitySupConst α s = 8 * max (∫ p : E3, TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ))
      (∫ y : E3, TauCeti.PDE.japaneseBracket y ^ (-s)) * (2 + 4 * α / (α - 1)) ^ (s + 5) := rfl

/-- Strict positivity `0 < densitySupConst α s` for $1 < \alpha$. -/
lemma densitySupConst_pos {α s : ℝ} (hα : 1 < α) : 0 < densitySupConst α s := by
  rw [densitySupConst_apply]
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  exact mul_pos (mul_pos (by norm_num) ((integral_japaneseBracket_neg_rpow_pos (s := 5)
    (by norm_num)).trans_le (le_max_left _ _))) (Real.rpow_pos_of_pos (by positivity) _)

/-- Uniform $(1 + t)^{-3}$ spatial $L^\infty$ decay bound for perturbed relativistic and
non-relativistic Vlasov flows ($1 \le c \le \infty$): under $\langle x \rangle^s \langle p \rangle^5
|f^0(x, p)| \le M$ with $s > 3$, $1 < \alpha$, and $\eta_0 \le \alpha$,
$|\rho_{f_c}(t, x)| \le C(\alpha, s)\,(1 + t)^{-3}\,M$ for all $t \ge 0$ and $x \in \mathbb{R}^3$.
-/
theorem abs_momentumAverage_perturbedFlowDist_le {c : WithTop ℝ} {α η₀ s M : ℝ}
    (hc : (1 : WithTop ℝ) ≤ c) (hα : 1 < α) (hs : 3 < s) (hη : η₀ ≤ α) (hM : 0 ≤ M)
    {E : ℝ → E3 → E3} (hE : IsDecayingForceField α η₀ E) {f₀ : E3 → E3 → ℝ}
    (hf₀ : ∀ x p : E3,
      TauCeti.PDE.japaneseBracket x ^ s * TauCeti.PDE.japaneseBracket p ^ 5 * |f₀ x p| ≤ M)
    {t : ℝ} (ht : 0 ≤ t) (x : E3) :
    |momentumAverage (perturbedFlowDist c E f₀ t) x| ≤ densitySupConst α s * (1 + t)⁻¹ ^ 3 * M := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  rw [momentumAverage_perturbedFlowDist_eq, ← Real.norm_eq_abs]
  have hg_b : ∀ y p : E3, TauCeti.PDE.japaneseBracket y ^ s *
      TauCeti.PDE.japaneseBracket p ^ 5 * ‖wavePullbackDist c E f₀ t y p‖ ≤
      (2 + 4 * α / (α - 1)) ^ (s + 5) * M := fun y p ↦ by
    have hw := (japaneseBracket_mul_wavePullback_le (s := s) (r := 5) hα hη (by linarith)
      (by norm_num) hE c ht (H := f₀)
      (fun x' p' ↦ by simpa [Real.rpow_natCast] using hf₀ x' p') y p).1
    simpa [Real.rpow_natCast, wavePullbackDist_apply, max_eq_left hM] using hw
  exact (KineticTransport.norm_interpFreeFlowIntegral_three_le hc zero_le_one le_rfl hs ht
    (mul_nonneg (Real.rpow_nonneg (by positivity) _) hM) _ hg_b x).trans_eq
    (by rw [densitySupConst_apply]; ring)

/-- Auxiliary bound/regularity lemma `IsSmallInitialData.weighted_eight`
for perturbed-flow estimates. -/
lemma IsSmallInitialData.weighted_eight {s η : ℝ} {f₀ : E3 → E3 → ℝ}
    (hf₀ : IsSmallInitialData s η f₀) (x p : E3) :
    (TauCeti.PDE.japaneseBracket x ^ s * TauCeti.PDE.japaneseBracket p ^ 8 * |f₀ x p| ≤ η) ∧
    (TauCeti.PDE.japaneseBracket x ^ s * TauCeti.PDE.japaneseBracket p ^ 8 *
      ‖fderiv ℝ (Function.uncurry f₀) (x, p)‖ ≤ η) ∧
    (TauCeti.PDE.japaneseBracket x ^ s * TauCeti.PDE.japaneseBracket p ^ 7 * |f₀ x p| ≤ η) := by
  have hx := Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_nonneg x) s
  have hp := TauCeti.PDE.japaneseBracket_nonneg p; have hp1 := TauCeti.PDE.one_le_japaneseBracket p
  have hf8 : TauCeti.PDE.japaneseBracket x ^ s * TauCeti.PDE.japaneseBracket p ^ 8 * |f₀ x p| ≤
      η := by
    linarith [hf₀.2.2 x p, mul_nonneg (mul_nonneg hx (pow_nonneg hp 9))
      (norm_nonneg (fderiv ℝ (Function.uncurry f₀) (x, p)))]
  have hg9 : TauCeti.PDE.japaneseBracket x ^ s * TauCeti.PDE.japaneseBracket p ^ 9 *
      ‖fderiv ℝ (Function.uncurry f₀) (x, p)‖ ≤ η := by
    linarith [hf₀.2.2 x p, mul_nonneg (mul_nonneg hx (pow_nonneg hp 8)) (abs_nonneg (f₀ x p))]
  refine ⟨hf8, (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hp1 (by norm_num : 8 ≤ 9)) hx) (norm_nonneg _)).trans hg9,
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hp1 (by norm_num : 7 ≤ 8)) hx) (abs_nonneg _)).trans hf8⟩

/-- Auxiliary bound/regularity lemma `IsSmallInitialData.five_bounds`
for perturbed-flow estimates. -/
lemma IsSmallInitialData.five_bounds {s η : ℝ} (hs : 0 ≤ s) {f₀ : E3 → E3 → ℝ}
    (hf₀ : IsSmallInitialData s η f₀) :
    ∃ B : ℝ, ∀ x p : E3,
      TauCeti.PDE.japaneseBracket p ^ 5 * |f₀ x p| ≤ B ∧
      TauCeti.PDE.japaneseBracket p ^ 5 * ‖fderiv ℝ (Function.uncurry f₀) (x, p)‖ ≤ B :=
  ⟨η, fun x p ↦ by
    have hmul : TauCeti.PDE.japaneseBracket p ^ 5 ≤
        TauCeti.PDE.japaneseBracket x ^ s * TauCeti.PDE.japaneseBracket p ^ 8 :=
      (pow_le_pow_right₀ (TauCeti.PDE.one_le_japaneseBracket p) (by norm_num)).trans
        (le_mul_of_one_le_left (pow_nonneg (TauCeti.PDE.japaneseBracket_nonneg p) 8)
          (Real.one_le_rpow (TauCeti.PDE.one_le_japaneseBracket x) hs))
    exact ⟨(mul_le_mul_of_nonneg_right hmul (abs_nonneg _)).trans (hf₀.weighted_eight x p).1,
      (mul_le_mul_of_nonneg_right hmul (norm_nonneg _)).trans (hf₀.weighted_eight x p).2.1⟩⟩

/-- Specialization of `abs_momentumAverage_perturbedFlowDist_le` to `IsSmallInitialData s η f₀`. -/
theorem abs_momentumAverage_perturbedFlowDist_le_of_isSmallInitialData {c : WithTop ℝ}
    {α η₀ s η : ℝ} (hc : (1 : WithTop ℝ) ≤ c) (hα : 1 < α) (hs : 3 < s) (hη : η₀ ≤ α)
    {E : ℝ → E3 → E3} (hE : IsDecayingForceField α η₀ E) {f₀ : E3 → E3 → ℝ}
    (hf₀ : IsSmallInitialData s η f₀) {t : ℝ} (ht : 0 ≤ t) (x : E3) :
    |momentumAverage (perturbedFlowDist c E f₀ t) x| ≤ densitySupConst α s * (1 + t)⁻¹ ^ 3 * η :=
  abs_momentumAverage_perturbedFlowDist_le hc hα hs hη hf₀.nonneg hE (fun x' p' ↦
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (TauCeti.PDE.one_le_japaneseBracket p') (by norm_num))
      (Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_nonneg x') s))
      (abs_nonneg _)).trans (hf₀.weighted_eight x' p').1) ht x

end DensityBounds

/-! ### 3. Spatial $C^1$ Regularity, Joint Continuity, and First-Order Gradient Bounds -/

section SpatialGradientFirstOrder

/-- Joint $C^1$ regularity of `(t, z) ↦ finiteWaveOpInv c E t z` on
$\mathbb{R} \times (\mathbb{R}^3 \times \mathbb{R}^3)$. -/
theorem contDiff_finiteWaveOpInv_joint {E : ℝ → E3 → E3} (hE : IsCompactBoundedForceField E)
    (c : WithTop ℝ) :
    ContDiff ℝ 1 (fun q : ℝ × (E3 × E3) ↦ finiteWaveOpInv c E q.1 q.2) :=
  (contDiff_charFlow_joint hE c).comp <| contDiff_fst.prodMk
    ((contDiff_snd.fst.add (contDiff_fst.smul
      (((KineticTransport.contDiff_relativisticVelocity c).of_le (by simp)).comp
        contDiff_snd.snd))).prodMk contDiff_snd.snd)

private lemma norm_relativisticVelocity_sub_le (c : WithTop ℝ) (p₁ p₂ : E3) :
    ‖KineticTransport.relativisticVelocity c p₁ - KineticTransport.relativisticVelocity c p₂‖ ≤
      2 * ‖p₁ - p₂‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun p _ ↦ (KineticTransport.contDiff_relativisticVelocity c).differentiable (by simp) p)
    (fun p _ ↦ by
      rw [(KineticTransport.hasFDerivAt_relativisticVelocity c p).fderiv]
      exact (KineticTransport.norm_relativisticJacobian_le c p).trans (mul_le_of_le_one_right
        zero_le_two (inv_le_one_of_one_le₀ (KineticTransport.one_le_lorentzFactor c p))))
    (mem_univ p₂) (mem_univ p₁)

/-- Auxiliary bound/regularity lemma `exists_compact_finiteWaveOpInv_bounds`
for perturbed-flow estimates. -/
lemma exists_compact_finiteWaveOpInv_bounds {E : ℝ → E3 → E3}
    (hE : IsCompactBoundedForceField E) (c : WithTop ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ R D : ℝ, 0 ≤ R ∧ 0 ≤ D ∧ ∀ t ∈ Set.Icc (-T) T, ∀ z : E3 × E3,
      ‖finiteWaveOpInv c E t z - z‖ ≤ R ∧ ‖fderiv ℝ (finiteWaveOpInv c E t) z‖ ≤ D := by
  obtain ⟨M₀, L₀, hML⟩ := hE.exists_bounds hT
  set M := max M₀ 0; set K := max (2 : ℝ) (max L₀ 0); have hK_nn : 0 ≤ K := by positivity
  have hE_le : ∀ r ∈ Set.Icc (-T) T, ∀ x : E3,
      ‖E (max r 0) x‖ ≤ M ∧ ‖fderiv ℝ (E (max r 0)) x‖ ≤ K := fun r hr x ↦
    ⟨(hML _ ⟨le_max_right r 0, max_le hr.2 hT⟩ x).1.trans (le_max_left _ _),
      (hML _ ⟨le_max_right r 0, max_le hr.2 hT⟩ x).2.trans
        ((le_max_left L₀ 0).trans (le_max_right 2 _))⟩
  have hvf_lip : ∀ r ∈ Set.Icc (-T) T, ∀ z₁ z₂ : E3 × E3,
      ‖charVecField c E r z₁ - charVecField c E r z₂‖ ≤ K * ‖z₁ - z₂‖ := fun r hr z₁ z₂ ↦ by
    have hEl := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ ↦ (hE.contDiff (le_max_right r 0)).differentiable one_ne_zero x)
      (fun x _ ↦ (hE_le r hr x).2) (mem_univ z₂.1) (mem_univ z₁.1)
    rw [charVecField_apply, charVecField_apply, Prod.mk_sub_mk, Prod.norm_def, Prod.norm_def]
    exact max_le ((norm_relativisticVelocity_sub_le c z₁.2 z₂.2).trans
      (mul_le_mul (le_max_left 2 _) (le_max_right _ _) (norm_nonneg _) hK_nn))
      (hEl.trans (mul_le_mul le_rfl (le_max_left _ _) (norm_nonneg _) hK_nn))
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-T) T := ⟨by linarith, hT⟩
  refine ⟨(2 * T + 1) * M * T, (1 + 2 * T) * Real.exp (K * (2 * T)),
    by positivity, by positivity, fun t ht z ↦ ⟨?_, ?_⟩⟩
  · set w := finiteWaveOpInv c E t z
    have hderiv : ∀ r ∈ Set.Icc (-T) T, HasDerivWithinAt (fun s ↦ finiteWaveOp c E s w)
        ((-r • KineticTransport.relativisticJacobian c (charP c E r 0 w.1 w.2)
            (E (max r 0) (charX c E r 0 w.1 w.2)),
          E (max r 0) (charX c E r 0 w.1 w.2))) (Set.Icc (-T) T) r := fun r _ ↦ by
      have hdv := (KineticTransport.hasFDerivAt_relativisticVelocity c _).comp_hasDerivAt r
        (hasDerivAt_charP hE c r 0 w.1 w.2)
      have h1 : HasDerivAt (fun s ↦ charX c E s 0 w.1 w.2 -
          s • KineticTransport.relativisticVelocity c (charP c E s 0 w.1 w.2))
          (-r • KineticTransport.relativisticJacobian c (charP c E r 0 w.1 w.2)
            (E (max r 0) (charX c E r 0 w.1 w.2))) r :=
        ((hasDerivAt_charX hE c r 0 w.1 w.2).sub ((hasDerivAt_id r).smul hdv)).congr_deriv
          (by dsimp only [Function.comp_apply, id_eq]; rw [one_smul]; module)
      have h12 : HasDerivAt (fun s ↦ finiteWaveOp c E s w)
          ((-r • KineticTransport.relativisticJacobian c (charP c E r 0 w.1 w.2)
              (E (max r 0) (charX c E r 0 w.1 w.2)),
            E (max r 0) (charX c E r 0 w.1 w.2))) r :=
        (_root_.HasDerivAt.prodMk h1 (hasDerivAt_charP hE c r 0 w.1 w.2)).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ by simp [finiteWaveOp_apply, freeFlowInv_apply])
      exact h12.hasDerivWithinAt
    have hd_le : ∀ r ∈ Set.Icc (-T) T, ‖(-r • KineticTransport.relativisticJacobian c
        (charP c E r 0 w.1 w.2) (E (max r 0) (charX c E r 0 w.1 w.2)),
        E (max r 0) (charX c E r 0 w.1 w.2))‖ ≤ (2 * T + 1) * M := fun r hr ↦ by
      rw [Prod.norm_def, norm_smul, Real.norm_eq_abs, abs_neg]
      have hJ : ‖KineticTransport.relativisticJacobian c (charP c E r 0 w.1 w.2)‖ ≤ 2 :=
        (KineticTransport.norm_relativisticJacobian_le c _).trans (mul_le_of_le_one_right
          zero_le_two (inv_le_one_of_one_le₀ (KineticTransport.one_le_lorentzFactor c _)))
      have h1 : |r| * ‖KineticTransport.relativisticJacobian c (charP c E r 0 w.1 w.2)
          (E (max r 0) (charX c E r 0 w.1 w.2))‖ ≤ 2 * T * M :=
        (mul_le_mul (abs_le.mpr hr) ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul hJ (hE_le r hr _).1 (norm_nonneg _) zero_le_two))
            (norm_nonneg _) hT).trans_eq (by ring)
      exact max_le (h1.trans (by nlinarith [show 0 ≤ M from le_max_right _ _]))
        ((hE_le r hr _).1.trans (by nlinarith [show 0 ≤ M from le_max_right _ _]))
    have hmv := (convex_Icc (-T) T).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hd_le
      ht h0_mem
    rw [finiteWaveOp_zero, finiteWaveOp_finiteWaveOpInv hE c t z, Real.norm_eq_abs,
      zero_sub, abs_neg] at hmv
    exact hmv.trans (mul_le_mul_of_nonneg_left (abs_le.mpr ht) (by positivity))
  · have hFc : ContinuousOn (uncurry (charVecField c E)) (Set.Icc (-T) T ×ˢ Set.univ) :=
      (continuous_uncurry_charVecField c hE.continuousOn).continuousOn
    have hflow_lip : LipschitzWith (Real.exp (K * (2 * T))).toNNReal
        (fun w : E3 × E3 ↦ charFlow c E 0 t w.1 w.2) := LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ by
      rw [Real.coe_toNNReal _ (Real.exp_pos _).le, charFlow_apply, charFlow_apply,
        ODE.nonautFlowGlobal_eq_nonautFlow ht h0_mem hFc hvf_lip w₁,
        ODE.nonautFlowGlobal_eq_nonautFlow ht h0_mem hFc hvf_lip w₂]
      refine (ODE.dist_nonautFlow_self_le ht h0_mem hFc hvf_lip w₁ w₂).trans ?_
      rw [mul_comm]; gcongr
      rw [zero_sub, abs_neg]; exact (abs_le.mpr ht).trans (by linarith)
    have hfree_lip : LipschitzWith (1 + 2 * T).toNNReal (freeFlow c t) :=
      LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ by
        rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm,
          freeFlow_apply, freeFlow_apply, Prod.mk_sub_mk, Prod.norm_def]
        have hv := (norm_relativisticVelocity_sub_le c w₁.2 w₂.2).trans
          (mul_le_mul_of_nonneg_left (norm_snd_le (w₁ - w₂)) zero_le_two)
        have hfst_le : ‖w₁.1 - w₂.1‖ ≤ ‖w₁ - w₂‖ := norm_fst_le (w₁ - w₂)
        have hfst : ‖(w₁.1 + t • KineticTransport.relativisticVelocity c w₁.2) -
            (w₂.1 + t • KineticTransport.relativisticVelocity c w₂.2)‖ ≤
            (1 + 2 * T) * ‖w₁ - w₂‖ := by
          rw [show (w₁.1 + t • KineticTransport.relativisticVelocity c w₁.2) -
              (w₂.1 + t • KineticTransport.relativisticVelocity c w₂.2) = (w₁.1 - w₂.1) +
              t • (KineticTransport.relativisticVelocity c w₁.2 -
                KineticTransport.relativisticVelocity c w₂.2) by module]
          refine (norm_add_le _ _).trans ?_; rw [norm_smul, Real.norm_eq_abs]
          have hsmul : |t| * ‖KineticTransport.relativisticVelocity c w₁.2 -
              KineticTransport.relativisticVelocity c w₂.2‖ ≤ 2 * T * ‖w₁ - w₂‖ :=
            (mul_le_mul (abs_le.mpr ht) hv (norm_nonneg _) hT).trans_eq (by ring)
          linarith
        exact max_le hfst ((norm_snd_le (w₁ - w₂)).trans
          (le_mul_of_one_le_left (norm_nonneg _) (by linarith)))
    have hcomp := fderiv_comp z
      ((contDiff_charFlow hE c 0 t).differentiable one_ne_zero (freeFlow c t z))
      ((contDiff_freeFlow c t).differentiable (by simp) z)
    change fderiv ℝ (finiteWaveOpInv c E t) z = _ at hcomp; rw [hcomp]
    have h1 := norm_fderiv_le_of_lipschitz ℝ (x₀ := freeFlow c t z) hflow_lip
    have h2 := norm_fderiv_le_of_lipschitz ℝ (x₀ := z) hfree_lip
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le] at h1
    rw [Real.coe_toNNReal _ (by positivity)] at h2
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le).trans_eq (mul_comm _ _))

/-- Auxiliary bound/regularity lemma `norm_comp_waveOp_le_japaneseBracket_neg`
for perturbed-flow estimates. -/
lemma norm_comp_waveOp_le_japaneseBracket_neg_five {F : Type*} [NormedAddCommGroup F]
    {R B₀ : ℝ} (hR_nn : 0 ≤ R) {w : E3 × E3} {y p : E3} (hw_sub : ‖w - (y, p)‖ ≤ R)
    {H : E3 → E3 → F} (hH : TauCeti.PDE.japaneseBracket w.2 ^ 5 * ‖H w.1 w.2‖ ≤ B₀) :
    ‖H w.1 w.2‖ ≤ (1 + R) ^ (5 : ℝ) * max B₀ 0 * TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ) := by
  have h1 : TauCeti.PDE.japaneseBracket w.1 ^ (0 : ℝ) *
      TauCeti.PDE.japaneseBracket w.2 ^ (5 : ℝ) * ‖H w.1 w.2‖ ≤ B₀ := by
    rw [Real.rpow_zero, one_mul, show (5 : ℝ) = (5 : ℕ) from rfl, Real.rpow_natCast]; exact hH
  simpa using (norm_comp_waveOp_le_japaneseBracket_neg hR_nn le_rfl (by norm_num) hw_sub h1).2

private lemma hasFDerivAt_wavePullbackDist_comp {E : ℝ → E3 → E3}
    (hE : IsCompactBoundedForceField E) (c : WithTop ℝ) {f₀ : E3 → E3 → ℝ}
    (hf₀ : ContDiff ℝ 1 (Function.uncurry f₀)) (t : ℝ) (y p : E3) :
    HasFDerivAt (Function.uncurry f₀ ∘ finiteWaveOpInv c E t)
      ((fderiv ℝ (Function.uncurry f₀) (finiteWaveOpInv c E t (y, p))).comp
        (fderiv ℝ (finiteWaveOpInv c E t) (y, p))) (y, p) :=
  (hf₀.differentiable one_ne_zero _).hasFDerivAt.comp (y, p)
    ((contDiff_finiteWaveOpInv hE c t).differentiable one_ne_zero (y, p)).hasFDerivAt

private lemma hasFDerivAt_wavePullbackDist_fst {E : ℝ → E3 → E3}
    (hE : IsCompactBoundedForceField E) (c : WithTop ℝ) {f₀ : E3 → E3 → ℝ}
    (hf₀ : ContDiff ℝ 1 (Function.uncurry f₀)) (t : ℝ) (y p : E3) :
    HasFDerivAt (fun y' ↦ wavePullbackDist c E f₀ t y' p)
      (((fderiv ℝ (Function.uncurry f₀) (finiteWaveOpInv c E t (y, p))).comp
        (fderiv ℝ (finiteWaveOpInv c E t) (y, p))).comp (ContinuousLinearMap.inl ℝ E3 E3)) y :=
  by
    have hc := (hasFDerivAt_wavePullbackDist_comp hE c hf₀ t y p).comp y
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) y p)
    exact hc

/-- Auxiliary bound/regularity lemma `hasFDerivAt_wavePullbackDist_snd`
for perturbed-flow estimates. -/
lemma hasFDerivAt_wavePullbackDist_snd {E : ℝ → E3 → E3}
    (hE : IsCompactBoundedForceField E) (c : WithTop ℝ) {f₀ : E3 → E3 → ℝ}
    (hf₀ : ContDiff ℝ 1 (Function.uncurry f₀)) (t : ℝ) (y p : E3) :
    HasFDerivAt (fun p' ↦ wavePullbackDist c E f₀ t y p')
      (((fderiv ℝ (Function.uncurry f₀) (finiteWaveOpInv c E t (y, p))).comp
        (fderiv ℝ (finiteWaveOpInv c E t) (y, p))).comp (ContinuousLinearMap.inr ℝ E3 E3)) p :=
  by
    have hc := (hasFDerivAt_wavePullbackDist_comp hE c hf₀ t y p).comp p
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) y p)
    exact hc

/-- Auxiliary bound/regularity lemma `norm_fderiv_wavePullbackDist_axis_le`
for perturbed-flow estimates. -/
lemma norm_fderiv_wavePullbackDist_axis_le {E : ℝ → E3 → E3}
    (hE : IsCompactBoundedForceField E) (c : WithTop ℝ) {f₀ : E3 → E3 → ℝ}
    (hf₀ : ContDiff ℝ 1 (Function.uncurry f₀)) {D t : ℝ} (y p : E3)
    (hD : ‖fderiv ℝ (finiteWaveOpInv c E t) (y, p)‖ ≤ D) :
    ‖fderiv ℝ (fun y' ↦ wavePullbackDist c E f₀ t y' p) y‖ ≤
        D * ‖fderiv ℝ (Function.uncurry f₀) (finiteWaveOpInv c E t (y, p))‖ ∧
      ‖fderiv ℝ (fun p' ↦ wavePullbackDist c E f₀ t y p') p‖ ≤
        D * ‖fderiv ℝ (Function.uncurry f₀) (finiteWaveOpInv c E t (y, p))‖ := by
  have hb : ∀ L : E3 →L[ℝ] E3 × E3, ‖L‖ ≤ 1 →
      ‖((fderiv ℝ (Function.uncurry f₀) (finiteWaveOpInv c E t (y, p))).comp
          (fderiv ℝ (finiteWaveOpInv c E t) (y, p))).comp L‖ ≤
        D * ‖fderiv ℝ (Function.uncurry f₀) (finiteWaveOpInv c E t (y, p))‖ := fun L hL ↦
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
      hL)).trans (((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left hD (norm_nonneg _))).trans_eq (mul_comm _ _))
  rw [(hasFDerivAt_wavePullbackDist_fst hE c hf₀ t y p).fderiv,
    (hasFDerivAt_wavePullbackDist_snd hE c hf₀ t y p).fderiv]
  exact ⟨hb _ (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp [Prod.norm_def]),
    hb _ (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp [Prod.norm_def])⟩

/-- Auxiliary bound/regularity lemma `continuous_fderiv_wavePullbackDist_fst_joint`
for perturbed-flow estimates. -/
lemma continuous_fderiv_wavePullbackDist_fst_joint {E : ℝ → E3 → E3}
    (hE : IsCompactBoundedForceField E) (c : WithTop ℝ) {f₀ : E3 → E3 → ℝ}
    (hf₀ : ContDiff ℝ 1 (Function.uncurry f₀)) :
    Continuous (fun q : ℝ × (E3 × E3) ↦
      fderiv ℝ (fun y' ↦ wavePullbackDist c E f₀ q.1 y' q.2.2) q.2.1) := by
  let G : ℝ × (E3 × E3) → ℝ := fun q ↦ (Function.uncurry f₀) (finiteWaveOpInv c E q.1 q.2)
  have hG_cd : ContDiff ℝ 1 G := hf₀.comp (contDiff_finiteWaveOpInv_joint hE c)
  let L_in : E3 →L[ℝ] ℝ × (E3 × E3) :=
    (ContinuousLinearMap.inr ℝ ℝ (E3 × E3)).comp (ContinuousLinearMap.inl ℝ E3 E3)
  have heq : (fun q : ℝ × (E3 × E3) ↦
      fderiv ℝ (fun y' ↦ wavePullbackDist c E f₀ q.1 y' q.2.2) q.2.1) =
      fun q ↦ (fderiv ℝ G q).comp L_in := by
    ext1 q
    exact (((hG_cd.differentiable one_ne_zero q).hasFDerivAt).comp q.2.1
      ((hasFDerivAt_const q.1 q.2.1).prodMk (hasFDerivAt_prodMk_left (𝕜 := ℝ) q.2.1 q.2.2))).fderiv
  rw [heq]
  exact ((ContinuousLinearMap.compL ℝ E3 (ℝ × (E3 × E3)) ℝ).flip L_in).continuous.comp
    (hG_cd.continuous_fderiv one_ne_zero)

private lemma hasFDerivAt_momentumAverage_perturbedFlowDist_aux {E : ℝ → E3 → E3}
    (hE : IsCompactBoundedForceField E) (c : WithTop ℝ) {f₀ : E3 → E3 → ℝ}
    (hf₀ : ContDiff ℝ 1 (Function.uncurry f₀))
    (hB : ∃ B : ℝ, ∀ x p : E3,
      TauCeti.PDE.japaneseBracket p ^ 5 * |f₀ x p| ≤ B ∧
      TauCeti.PDE.japaneseBracket p ^ 5 * ‖fderiv ℝ (Function.uncurry f₀) (x, p)‖ ≤ B)
    (t : ℝ) (x : E3) :
    HasFDerivAt (momentumAverage (perturbedFlowDist c E f₀ t))
      (∫ p : E3, fderiv ℝ (fun y ↦ wavePullbackDist c E f₀ t y p)
        (x - t • KineticTransport.relativisticVelocity c p)) x := by
  obtain ⟨B₀, hB₀⟩ := hB; obtain ⟨R, D, hR_nn, hD_nn, hRD⟩ :=
    exists_compact_finiteWaveOpInv_bounds hE c (abs_nonneg t)
  have ht_mem : t ∈ Set.Icc (-|t|) |t| := ⟨neg_abs_le t, le_abs_self t⟩
  have hp_int := integrable_jb_neg_rpow_E3 (r := 5) (by norm_num)
  have hvel := (KineticTransport.contDiff_relativisticVelocity (E := E3) c).continuous
  let F : E3 → E3 → ℝ := fun x' p ↦
    wavePullbackDist c E f₀ t (x' - t • KineticTransport.relativisticVelocity c p) p
  let F' : E3 → E3 → (E3 →L[ℝ] ℝ) := fun x' p ↦
    fderiv ℝ (fun y ↦ wavePullbackDist c E f₀ t y p)
      (x' - t • KineticTransport.relativisticVelocity c p)
  have hF_cont : ∀ x' : E3, Continuous (F x') := fun x' ↦
    hf₀.continuous.comp ((contDiff_finiteWaveOpInv hE c t).continuous.comp
      ((continuous_const.sub (hvel.const_smul t)).prodMk continuous_id))
  have hF'_cont : Continuous (F' x) := (continuous_fderiv_wavePullbackDist_fst_joint hE c hf₀).comp
    (continuous_const.prodMk ((continuous_const.sub (hvel.const_smul t)).prodMk continuous_id))
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ) Filter.univ_mem
    (Eventually.of_forall fun x' ↦ (hF_cont x').aestronglyMeasurable)
    ((hp_int.const_mul ((1 + R) ^ (5 : ℝ) * max B₀ 0)).mono' (hF_cont x).aestronglyMeasurable
      (ae_of_all _ fun p ↦ norm_comp_waveOp_le_japaneseBracket_neg_five hR_nn (hRD t ht_mem _).1
        (H := f₀) (by rw [Real.norm_eq_abs]; exact (hB₀ _ _).1)))
    hF'_cont.aestronglyMeasurable
    (ae_of_all _ fun p x' _ ↦
      ((norm_fderiv_wavePullbackDist_axis_le hE c hf₀ _ p (hRD t ht_mem _).2).1).trans
        ((mul_le_mul_of_nonneg_left (norm_comp_waveOp_le_japaneseBracket_neg_five hR_nn
          (hRD t ht_mem _).1 (H := fun u v ↦ fderiv ℝ (Function.uncurry f₀) (u, v))
          (hB₀ _ _).2) hD_nn).trans_eq (by ring)))
    (hp_int.const_mul (D * (1 + R) ^ (5 : ℝ) * max B₀ 0))
    (ae_of_all _ fun p x' _ ↦
      (((hasFDerivAt_wavePullbackDist_fst hE c hf₀ t _ p).differentiableAt.hasFDerivAt).comp x'
        ((hasFDerivAt_id x').sub_const _)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]; rfl))
  exact hmain.congr_of_eventuallyEq (Eventually.of_forall fun x' ↦ by
    rw [momentumAverage_perturbedFlowDist_eq, interpFreeFlowIntegral_one_eq])

/-- Explicit differentiation-under-the-integral formula for the spatial Fréchet derivative of
`momentumAverage (perturbedFlowDist c E f₀ t)`. -/
theorem fderiv_momentumAverage_perturbedFlowDist {E : ℝ → E3 → E3}
    (hE : IsCompactBoundedForceField E) (c : WithTop ℝ) {f₀ : E3 → E3 → ℝ}
    (hf₀ : ContDiff ℝ 1 (Function.uncurry f₀))
    (hB : ∃ B : ℝ, ∀ x p : E3,
      TauCeti.PDE.japaneseBracket p ^ 5 * |f₀ x p| ≤ B ∧
      TauCeti.PDE.japaneseBracket p ^ 5 * ‖fderiv ℝ (Function.uncurry f₀) (x, p)‖ ≤ B)
    (t : ℝ) (x : E3) :
    fderiv ℝ (momentumAverage (perturbedFlowDist c E f₀ t)) x =
      ∫ p : E3, fderiv ℝ (fun y ↦ wavePullbackDist c E f₀ t y p)
        (x - t • KineticTransport.relativisticVelocity c p) :=
  (hasFDerivAt_momentumAverage_perturbedFlowDist_aux hE c hf₀ hB t x).fderiv

/-- Auxiliary bound/regularity lemma `mem_Icc_of_mem_ball_fst` for perturbed-flow estimates. -/
lemma mem_Icc_of_mem_ball_fst {q q₀ : ℝ × E3} (hq : q ∈ Metric.ball q₀.1 1 ×ˢ Set.univ) :
    q.1 ∈ Set.Icc (-(|q₀.1| + 1)) (|q₀.1| + 1) := by
  have hlt : |q.1 - q₀.1| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hq.1
  exact ⟨by linarith [(abs_lt.mp hlt).1, neg_abs_le q₀.1],
    by linarith [(abs_lt.mp hlt).2, le_abs_self q₀.1]⟩

private lemma continuous_joint_integral_wavePullback {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {c : WithTop ℝ} {K : ℝ → E3 → E3 → V}
    (hK_joint : Continuous (fun q : (ℝ × E3) × E3 ↦
      K q.1.1 (q.1.2 - q.1.1 • KineticTransport.relativisticVelocity c q.2) q.2))
    (hK_bound : ∀ t₀ : ℝ, ∃ C : ℝ, ∀ q ∈ Metric.ball t₀ 1 ×ˢ (Set.univ : Set E3), ∀ p : E3,
      ‖K q.1 (q.2 - q.1 • KineticTransport.relativisticVelocity c p) p‖ ≤
        C * TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ)) :
    Continuous (fun q : ℝ × E3 ↦
      ∫ p : E3, K q.1 (q.2 - q.1 • KineticTransport.relativisticVelocity c p) p) := by
  have hp_int := integrable_jb_neg_rpow_E3 (r := 5) (by norm_num)
  rw [continuous_iff_continuousAt]; intro q₀
  obtain ⟨C, hC⟩ := hK_bound q₀.1
  have hS_nhds : Metric.ball q₀.1 1 ×ˢ (Set.univ : Set E3) ∈ 𝓝 q₀ :=
    (Metric.isOpen_ball.prod isOpen_univ).mem_nhds ⟨Metric.mem_ball_self zero_lt_one, mem_univ _⟩
  exact (continuousOn_of_dominated (s := Metric.ball q₀.1 1 ×ˢ Set.univ)
    (fun q _ ↦ (hK_joint.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun q hq ↦ ae_of_all _ (hC q hq)) (hp_int.const_mul C)
    (ae_of_all _ fun p ↦ (hK_joint.comp (continuous_id.prodMk
      continuous_const)).continuousOn)).continuousAt hS_nhds

/-- Joint continuity of `(t, x) ↦ momentumAverage (perturbedFlowDist c E f₀ t) x` on
$\mathbb{R} \times \mathbb{R}^3$. -/
theorem continuous_uncurry_momentumAverage_perturbedFlowDist {E : ℝ → E3 → E3}
    (hE : IsCompactBoundedForceField E) (c : WithTop ℝ) {f₀ : E3 → E3 → ℝ}
    (hf₀ : ContDiff ℝ 1 (Function.uncurry f₀))
    (hB : ∃ B : ℝ, ∀ x p : E3, TauCeti.PDE.japaneseBracket p ^ 5 * |f₀ x p| ≤ B) :
    Continuous (fun q : ℝ × E3 ↦ momentumAverage (perturbedFlowDist c E f₀ q.1) q.2) := by
  obtain ⟨B₀, hB₀⟩ := hB
  have hvel := (KineticTransport.contDiff_relativisticVelocity (E := E3) c).continuous
  have hc := continuous_joint_integral_wavePullback (c := c)
    (K := fun t y p ↦ wavePullbackDist c E f₀ t y p)
    (hf₀.continuous.comp ((contDiff_finiteWaveOpInv_joint hE c).continuous.comp
      (continuous_fst.fst.prodMk ((continuous_fst.snd.sub
        (continuous_fst.fst.smul (hvel.comp continuous_snd))).prodMk continuous_snd))))
    fun t₀ ↦ by
      obtain ⟨R, _, hR_nn, _, hRD⟩ :=
        exists_compact_finiteWaveOpInv_bounds hE c (by positivity : 0 ≤ |t₀| + 1)
      exact ⟨(1 + R) ^ (5 : ℝ) * max B₀ 0, fun q hq p ↦
        norm_comp_waveOp_le_japaneseBracket_neg_five hR_nn
          (hRD q.1 (mem_Icc_of_mem_ball_fst (q₀ := (t₀, q.2)) hq) _).1
          (H := f₀) (by rw [Real.norm_eq_abs]; exact hB₀ _ _)⟩
  exact hc.congr fun q ↦ by rw [momentumAverage_perturbedFlowDist_eq, interpFreeFlowIntegral_one_eq]

/-- Joint continuity of `(t, x) ↦ fderiv ℝ (momentumAverage (perturbedFlowDist c E f₀ t)) x` on
$\mathbb{R} \times \mathbb{R}^3$. -/
theorem continuous_fderiv_momentumAverage_perturbedFlowDist {E : ℝ → E3 → E3}
    (hE : IsCompactBoundedForceField E) (c : WithTop ℝ) {f₀ : E3 → E3 → ℝ}
    (hf₀ : ContDiff ℝ 1 (Function.uncurry f₀))
    (hB : ∃ B : ℝ, ∀ x p : E3,
      TauCeti.PDE.japaneseBracket p ^ 5 * |f₀ x p| ≤ B ∧
      TauCeti.PDE.japaneseBracket p ^ 5 * ‖fderiv ℝ (Function.uncurry f₀) (x, p)‖ ≤ B) :
    Continuous (fun q : ℝ × E3 ↦
      fderiv ℝ (momentumAverage (perturbedFlowDist c E f₀ q.1)) q.2) := by
  obtain ⟨B₀, hB₀⟩ := hB
  have hvel := (KineticTransport.contDiff_relativisticVelocity (E := E3) c).continuous
  have hc := continuous_joint_integral_wavePullback (c := c)
    (K := fun t y p ↦ fderiv ℝ (fun y' ↦ wavePullbackDist c E f₀ t y' p) y)
    ((continuous_fderiv_wavePullbackDist_fst_joint hE c hf₀).comp
      (continuous_fst.fst.prodMk ((continuous_fst.snd.sub
        (continuous_fst.fst.smul (hvel.comp continuous_snd))).prodMk continuous_snd)))
    fun t₀ ↦ by
      obtain ⟨R, D, hR_nn, hD_nn, hRD⟩ :=
        exists_compact_finiteWaveOpInv_bounds hE c (by positivity : 0 ≤ |t₀| + 1)
      refine ⟨D * (1 + R) ^ (5 : ℝ) * max B₀ 0, fun q hq p ↦ ?_⟩
      have hq1 := mem_Icc_of_mem_ball_fst (q₀ := (t₀, q.2)) hq
      exact ((norm_fderiv_wavePullbackDist_axis_le hE c hf₀ _ p (hRD q.1 hq1 _).2).1).trans
        ((mul_le_mul_of_nonneg_left (norm_comp_waveOp_le_japaneseBracket_neg_five hR_nn
          (hRD q.1 hq1 _).1 (H := fun u v ↦ fderiv ℝ (Function.uncurry f₀) (u, v))
          (hB₀ _ _).2) hD_nn).trans_eq (by ring))
  exact hc.congr fun q ↦ (fderiv_momentumAverage_perturbedFlowDist hE c hf₀ ⟨B₀, hB₀⟩ q.1 q.2).symm

/-- Spatial $C^1$ regularity (`ContDiff ℝ 1`) of `momentumAverage (perturbedFlowDist c E f₀ t)`
for every $t \in \mathbb{R}$. -/
theorem contDiff_momentumAverage_perturbedFlowDist {E : ℝ → E3 → E3}
    (hE : IsCompactBoundedForceField E) (c : WithTop ℝ) {f₀ : E3 → E3 → ℝ}
    (hf₀ : ContDiff ℝ 1 (Function.uncurry f₀))
    (hB : ∃ B : ℝ, ∀ x p : E3,
      TauCeti.PDE.japaneseBracket p ^ 5 * |f₀ x p| ≤ B ∧
      TauCeti.PDE.japaneseBracket p ^ 5 * ‖fderiv ℝ (Function.uncurry f₀) (x, p)‖ ≤ B)
    (t : ℝ) :
    ContDiff ℝ 1 (momentumAverage (perturbedFlowDist c E f₀ t)) :=
  contDiff_one_iff_fderiv.mpr
    ⟨fun x ↦ (hasFDerivAt_momentumAverage_perturbedFlowDist_aux hE c hf₀ hB t x).differentiableAt,
      (continuous_fderiv_momentumAverage_perturbedFlowDist hE c hf₀ hB).comp
        (continuous_const.prodMk continuous_id)⟩

/-- Auxiliary bound/regularity lemma `norm_fderiv_momentumAverage_pointwise_le`
for perturbed-flow estimates. -/
lemma norm_fderiv_momentumAverage_pointwise_le {c : WithTop ℝ} {α η₀ : ℝ}
    (hc : (1 : WithTop ℝ) ≤ c) (hα : 1 < α) (hη : η₀ ≤ α)
    (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2)
    {E : ℝ → E3 → E3} (hE : IsDecayingForceField α η₀ E) {f₀ : E3 → E3 → ℝ}
    (hf₀ : ContDiff ℝ 1 (Function.uncurry f₀))
    (hB : ∃ B : ℝ, ∀ x p : E3,
      TauCeti.PDE.japaneseBracket p ^ 5 * |f₀ x p| ≤ B ∧
      TauCeti.PDE.japaneseBracket p ^ 5 * ‖fderiv ℝ (Function.uncurry f₀) (x, p)‖ ≤ B)
    {t : ℝ} (ht : 0 ≤ t) (x : E3) :
    ‖fderiv ℝ (momentumAverage (perturbedFlowDist c E f₀ t)) x‖ ≤
      (1 + 2 * waveOpDerivConst α * η₀) * KineticTransport.interpFreeFlowIntegral c 1 t
        (fun y p ↦ ‖fderiv ℝ (Function.uncurry f₀) (finiteWaveOpInv c E t (y, p))‖)
        volume x := by
  have hE_cb := hE.isCompactBoundedForceField; obtain ⟨B₀, hB₀⟩ := hB
  set C₀ := 1 + 2 * waveOpDerivConst α * η₀
  have hop : ∀ y p : E3, ‖fderiv ℝ (finiteWaveOpInv c E t) (y, p)‖ ≤ C₀ := fun y p ↦ by
    rw [show fderiv ℝ (finiteWaveOpInv c E t) (y, p) = ContinuousLinearMap.id ℝ (E3 × E3) +
      (fderiv ℝ (finiteWaveOpInv c E t) (y, p) - ContinuousLinearMap.id ℝ (E3 × E3)) by simp]
    exact (norm_add_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le
      (norm_fderiv_finiteWaveOpInv_sub_id_le hc hα hη hsmall hE ht (y, p)))
  rw [fderiv_momentumAverage_perturbedFlowDist hE_cb c hf₀ ⟨B₀, hB₀⟩ t x]
  have h1 : ∀ p : E3, ‖fderiv ℝ (fun y ↦ wavePullbackDist c E f₀ t y p)
      (x - t • KineticTransport.relativisticVelocity c p)‖ ≤
      C₀ * ‖fderiv ℝ (Function.uncurry f₀)
        (finiteWaveOpInv c E t (x - t • KineticTransport.relativisticVelocity c p, p))‖ :=
    fun p ↦ (norm_fderiv_wavePullbackDist_axis_le hE_cb c hf₀ _ p (hop _ p)).1
  have hp_int := integrable_jb_neg_rpow_E3 (r := 5) (by norm_num)
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hvel := (KineticTransport.contDiff_relativisticVelocity (E := E3) c).continuous
  have hg_p_int : Integrable (fun p : E3 ↦ ‖fderiv ℝ (Function.uncurry f₀)
      (finiteWaveOpInv c E t (x - t • KineticTransport.relativisticVelocity c p, p))‖) volume :=
    (hp_int.const_mul ((1 + (1 + 4 * α / (α - 1))) ^ (5 : ℝ) * max B₀ 0)).mono'
      (((hf₀.continuous_fderiv one_ne_zero).comp ((contDiff_finiteWaveOpInv hE_cb c
        t).continuous.comp ((continuous_const.sub (hvel.const_smul t)).prodMk
          continuous_id))).norm).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact norm_comp_waveOp_le_japaneseBracket_neg_five (by positivity)
          (waveOpInv_sub_le_alpha_bound hα hη hE c ht _)
          (H := fun u v ↦ fderiv ℝ (Function.uncurry f₀) (u, v)) (hB₀ _ _).2)
  have hfd_p_int : Integrable (fun p : E3 ↦ fderiv ℝ (fun y ↦ wavePullbackDist c E f₀ t y p)
      (x - t • KineticTransport.relativisticVelocity c p)) volume :=
    (hg_p_int.const_mul C₀).mono' ((continuous_fderiv_wavePullbackDist_fst_joint hE_cb c hf₀).comp
      (continuous_const.prodMk ((continuous_const.sub
        (hvel.const_smul t)).prodMk continuous_id))).aestronglyMeasurable (ae_of_all _ h1)
  exact (norm_integral_le_integral_norm _).trans <|
    (integral_mono hfd_p_int.norm (hg_p_int.const_mul C₀) h1).trans_eq
      (by rw [integral_const_mul, interpFreeFlowIntegral_one_eq])

/-- Non-extra-decay spatial $L^1$ gradient bound for `momentumAverage (perturbedFlowDist c E f₀ t)`
with exact perturbative factor $1 + 2 C_W(\alpha)\,\eta_0$:
$\int_{\mathbb{R}^3} \|D_x \rho_{f_c}(t, x)\|\,dx \le
(1 + 2 C_W(\alpha)\,\eta_0) \iint_{\mathbb{R}^6} \|D_{(x, p)} f^0(x, p)\|\,dx\,dp$. -/
theorem integral_norm_fderiv_momentumAverage_le {c : WithTop ℝ} {α η₀ : ℝ}
    (hc : (1 : WithTop ℝ) ≤ c) (hα : 1 < α) (hη : η₀ ≤ α)
    (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2)
    {E : ℝ → E3 → E3} (hE : IsDecayingForceField α η₀ E) {f₀ : E3 → E3 → ℝ}
    (hf₀ : ContDiff ℝ 1 (Function.uncurry f₀))
    (hf₀_int : Integrable (fun q : E3 × E3 ↦ ‖fderiv ℝ (Function.uncurry f₀) q‖) volume)
    (hB : ∃ B : ℝ, ∀ x p : E3,
      TauCeti.PDE.japaneseBracket p ^ 5 * |f₀ x p| ≤ B ∧
      TauCeti.PDE.japaneseBracket p ^ 5 * ‖fderiv ℝ (Function.uncurry f₀) (x, p)‖ ≤ B)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ x : E3, ‖fderiv ℝ (momentumAverage (perturbedFlowDist c E f₀ t)) x‖ ≤
      (1 + 2 * waveOpDerivConst α * η₀) *
        ∫ q : E3 × E3, ‖fderiv ℝ (Function.uncurry f₀) q‖ := by
  have hE_cb := hE.isCompactBoundedForceField; set C₀ := 1 + 2 * waveOpDerivConst α * η₀
  let g_grad : E3 → E3 → ℝ := fun y p ↦
    ‖fderiv ℝ (Function.uncurry f₀) (finiteWaveOpInv c E t (y, p))‖
  have hg_int : Integrable (Function.uncurry g_grad) volume :=
    (integrable_comp_finiteWaveOpInv_iff hE_cb c t
      (fun q ↦ ‖fderiv ℝ (Function.uncurry f₀) q‖)).mpr hf₀_int
  have hpt := norm_fderiv_momentumAverage_pointwise_le hc hα hη hsmall hE hf₀ hB ht
  have hrhs_int :=
    (KineticTransport.integrable_interpFreeFlowIntegral_volume c 1 t hg_int).const_mul C₀
  have hlhs_int : Integrable (fun x : E3 ↦
      ‖fderiv ℝ (momentumAverage (perturbedFlowDist c E f₀ t)) x‖) volume :=
    hrhs_int.mono' (((contDiff_momentumAverage_perturbedFlowDist hE_cb c hf₀ hB
      t).continuous_fderiv one_ne_zero).norm).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt x)
  calc ∫ x : E3, ‖fderiv ℝ (momentumAverage (perturbedFlowDist c E f₀ t)) x‖
      ≤ ∫ x : E3, C₀ * KineticTransport.interpFreeFlowIntegral c 1 t g_grad volume x :=
        integral_mono hlhs_int hrhs_int hpt
    _ = C₀ * ∫ q : E3 × E3, ‖fderiv ℝ (Function.uncurry f₀) q‖ := by
        rw [integral_const_mul,
          KineticTransport.integral_interpFreeFlowIntegral_volume_eq c 1 t hg_int]
        congr 1
        exact integral_comp_finiteWaveOpInv hE_cb c t (fun q ↦ ‖fderiv ℝ (Function.uncurry f₀) q‖)

/-- Uniform constant-$2$ corollary of `integral_norm_fderiv_momentumAverage_le` when
`waveOpDerivConst α * η₀ ≤ 1 / 2`. -/
theorem integral_norm_fderiv_momentumAverage_le_two {c : WithTop ℝ} {α η₀ : ℝ}
    (hc : (1 : WithTop ℝ) ≤ c) (hα : 1 < α) (hη : η₀ ≤ α)
    (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2)
    {E : ℝ → E3 → E3} (hE : IsDecayingForceField α η₀ E) {f₀ : E3 → E3 → ℝ}
    (hf₀ : ContDiff ℝ 1 (Function.uncurry f₀))
    (hf₀_int : Integrable (fun q : E3 × E3 ↦ ‖fderiv ℝ (Function.uncurry f₀) q‖) volume)
    (hB : ∃ B : ℝ, ∀ x p : E3,
      TauCeti.PDE.japaneseBracket p ^ 5 * |f₀ x p| ≤ B ∧
      TauCeti.PDE.japaneseBracket p ^ 5 * ‖fderiv ℝ (Function.uncurry f₀) (x, p)‖ ≤ B)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ x : E3, ‖fderiv ℝ (momentumAverage (perturbedFlowDist c E f₀ t)) x‖ ≤
      2 * ∫ q : E3 × E3, ‖fderiv ℝ (Function.uncurry f₀) q‖ :=
  (integral_norm_fderiv_momentumAverage_le hc hα hη hsmall hE hf₀ hf₀_int hB ht).trans <|
    mul_le_mul_of_nonneg_right (by linarith) (integral_nonneg fun _ ↦ norm_nonneg _)

/-- Exact unit constant in the spatial $L^1$ gradient bound for zero force field ($E = 0$):
$\int_{\mathbb{R}^3} \|D_x \rho_{f_c}(t, x)\|\,dx \le
\iint_{\mathbb{R}^6} \|D_{(x, p)} f^0(x, p)\|\,dx\,dp$. -/
theorem integral_norm_fderiv_momentumAverage_zeroField_le {c : WithTop ℝ}
    (hc : (1 : WithTop ℝ) ≤ c) {f₀ : E3 → E3 → ℝ} (hf₀ : ContDiff ℝ 1 (Function.uncurry f₀))
    (hf₀_int : Integrable (fun q : E3 × E3 ↦ ‖fderiv ℝ (Function.uncurry f₀) q‖) volume)
    (hB : ∃ B : ℝ, ∀ x p : E3,
      TauCeti.PDE.japaneseBracket p ^ 5 * |f₀ x p| ≤ B ∧
      TauCeti.PDE.japaneseBracket p ^ 5 * ‖fderiv ℝ (Function.uncurry f₀) (x, p)‖ ≤ B)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ x : E3, ‖fderiv ℝ (momentumAverage (perturbedFlowDist c (fun _ _ ↦ 0) f₀ t)) x‖ ≤
      ∫ q : E3 × E3, ‖fderiv ℝ (Function.uncurry f₀) q‖ := by
  have h0 : IsDecayingForceField (3 / 2) 0 (fun _ _ ↦ 0) :=
    ⟨continuous_const, fun _ ↦ contDiff_const, by
      simpa using (continuous_const : Continuous
        (fun _ : ℝ × E3 ↦ (0 : E3 →L[ℝ] E3))),
      fun _ _ _ _ ↦ by simp⟩
  simpa using integral_norm_fderiv_momentumAverage_le hc (by norm_num : (1 : ℝ) < 3 / 2)
    (by norm_num : (0 : ℝ) ≤ 3 / 2) (by norm_num) h0 hf₀ hf₀_int hB ht

private lemma norm_fderiv_finiteWaveOpInv_sub_id_le_min {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c)
    {α η₀ : ℝ} (hα : 1 < α) (hα2 : α ≤ 2) (hη : η₀ ≤ α)
    (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2) {E : ℝ → E3 → E3}
    (hE : IsDecayingForceField α η₀ E) {t : ℝ} (ht : 0 ≤ t) (z : E3 × E3) :
    ‖fderiv ℝ (finiteWaveOpInv c E t) z - ContinuousLinearMap.id ℝ (E3 × E3)‖ ≤
      2 * waveOpDerivConst α * η₀ * min t 1 := by
  have hE_cb := hE.isCompactBoundedForceField; set w := finiteWaveOpInv c E t z
  have hd_comp : (fderiv ℝ (finiteWaveOp c E t) w).comp (fderiv ℝ (finiteWaveOpInv c E t) z) =
      ContinuousLinearMap.id ℝ (E3 × E3) := by
    have hc' := fderiv_comp z ((contDiff_finiteWaveOp hE_cb c t).differentiable one_ne_zero w)
      ((contDiff_finiteWaveOpInv hE_cb c t).differentiable one_ne_zero z)
    rw [show finiteWaveOp c E t ∘ finiteWaveOpInv c E t = id from
      funext (finiteWaveOp_finiteWaveOpInv hE_cb c t), fderiv_id] at hc'
    exact hc'.symm
  have hB_eq : fderiv ℝ (finiteWaveOpInv c E t) z - ContinuousLinearMap.id ℝ (E3 × E3) =
      (ContinuousLinearMap.id ℝ (E3 × E3) - fderiv ℝ (finiteWaveOp c E t) w).comp
        (fderiv ℝ (finiteWaveOpInv c E t) z) := by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp, hd_comp]
  have hB_norm : ‖fderiv ℝ (finiteWaveOpInv c E t) z‖ ≤ 2 :=
    norm_fderiv_finiteWaveOpInv_le hc hα hη hsmall hE ht z
  rw [hB_eq]; refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_; rw [norm_sub_rev]
  calc ‖fderiv ℝ (finiteWaveOp c E t) w - ContinuousLinearMap.id ℝ (E3 × E3)‖ *
          ‖fderiv ℝ (finiteWaveOpInv c E t) z‖
      ≤ (waveOpDerivConst α * η₀ * min t 1) * 2 :=
        mul_le_mul (norm_fderiv_finiteWaveOp_sub_id_le_min hc hα hα2 hη hE ht w) hB_norm
          (norm_nonneg _)
          (mul_nonneg (mul_nonneg (waveOpDerivConst_pos hα).le hE.nonneg) (le_min ht zero_le_one))
    _ = 2 * waveOpDerivConst α * η₀ * min t 1 := by ring

private lemma integral_fderiv_wavePullback_top_ibp {E : ℝ → E3 → E3}
    (hE : IsCompactBoundedForceField E) {f₀ : E3 → E3 → ℝ}
    (hf₀ : ContDiff ℝ 1 (Function.uncurry f₀))
    (hB : ∃ B : ℝ, ∀ x p : E3,
      TauCeti.PDE.japaneseBracket p ^ 5 * |f₀ x p| ≤ B ∧
      TauCeti.PDE.japaneseBracket p ^ 5 * ‖fderiv ℝ (Function.uncurry f₀) (x, p)‖ ≤ B)
    (t : ℝ) (x : E3) :
    t • (∫ p : E3, fderiv ℝ (fun y' ↦ wavePullbackDist ⊤ E f₀ t y' p) (x - t • p)) =
      ∫ p : E3, fderiv ℝ (fun p' ↦ wavePullbackDist ⊤ E f₀ t (x - t • p) p') p := by
  obtain ⟨B₀, hB₀⟩ := hB
  obtain ⟨R, D, hR_nn, hD_nn, hRD⟩ := exists_compact_finiteWaveOpInv_bounds hE ⊤ (abs_nonneg t)
  have ht_mem : t ∈ Set.Icc (-|t|) |t| := ⟨neg_abs_le t, le_abs_self t⟩
  have hp_int := integrable_jb_neg_rpow_E3 (r := 5) (by norm_num)
  let h_x : E3 → ℝ := fun p ↦ wavePullbackDist ⊤ E f₀ t (x - t • p) p
  let A : E3 → E3 →L[ℝ] ℝ :=
    fun p ↦ fderiv ℝ (fun y' ↦ wavePullbackDist ⊤ E f₀ t y' p) (x - t • p)
  let B_ax : E3 → E3 →L[ℝ] ℝ :=
    fun p ↦ fderiv ℝ (fun p' ↦ wavePullbackDist ⊤ E f₀ t (x - t • p) p') p
  have hderiv : ∀ p : E3, HasFDerivAt h_x ((-t) • A p + B_ax p) p := fun p ↦ by
    have h1 : HasFDerivAt (fun p' : E3 ↦ x - t • p') (-t • ContinuousLinearMap.id ℝ E3) p :=
      ((hasFDerivAt_const x p).sub ((hasFDerivAt_id p).const_smul t)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp)
    have hlin : HasFDerivAt (fun p' : E3 ↦ (x - t • p', p'))
        ((-t) • ContinuousLinearMap.inl ℝ E3 E3 + ContinuousLinearMap.inr ℝ E3 E3) p :=
      (h1.prodMk (hasFDerivAt_id p)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ Prod.ext (by simp) (by simp))
    have hc := (hasFDerivAt_wavePullbackDist_comp hE ⊤ hf₀ t (x - t • p) p).comp
      (f := fun p' : E3 ↦ (x - t • p', p')) p hlin
    have hA_eq := (hasFDerivAt_wavePullbackDist_fst hE ⊤ hf₀ t (x - t • p) p).fderiv
    have hB_eq := (hasFDerivAt_wavePullbackDist_snd hE ⊤ hf₀ t (x - t • p) p).fderiv
    refine hc.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [A, B_ax, hA_eq, hB_eq, ContinuousLinearMap.comp_apply,
      add_apply, smul_apply, map_add, map_smul, smul_eq_mul]
  have harg : Continuous (fun p : E3 ↦ (x - t • p, p)) :=
    (continuous_const.sub (continuous_id.const_smul t)).prodMk continuous_id
  have hx_cont : Continuous h_x :=
    hf₀.continuous.comp ((contDiff_finiteWaveOpInv hE ⊤ t).continuous.comp harg)
  have hx_int : Integrable h_x volume :=
    (hp_int.const_mul ((1 + R) ^ (5 : ℝ) * max B₀ 0)).mono' hx_cont.aestronglyMeasurable
      (ae_of_all _ fun p ↦ norm_comp_waveOp_le_japaneseBracket_neg_five hR_nn
        (hRD t ht_mem _).1 (H := f₀) (by rw [Real.norm_eq_abs]; exact (hB₀ _ _).1))
  have hA_cont : Continuous A :=
    (continuous_fderiv_wavePullbackDist_fst_joint hE ⊤ hf₀).comp
      (continuous_const.prodMk harg)
  have hB_cont : Continuous B_ax := by
    have hB_fn : B_ax = fun p ↦ ((fderiv ℝ (Function.uncurry f₀)
        (finiteWaveOpInv ⊤ E t (x - t • p, p))).comp
        (fderiv ℝ (finiteWaveOpInv ⊤ E t) (x - t • p, p))).comp
        (ContinuousLinearMap.inr ℝ E3 E3) := funext fun p ↦
      (hasFDerivAt_wavePullbackDist_snd hE ⊤ hf₀ t (x - t • p) p).fderiv
    rw [hB_fn]
    exact ((ContinuousLinearMap.compL ℝ E3 (E3 × E3) ℝ).flip
      (ContinuousLinearMap.inr ℝ E3 E3)).continuous.comp
      (((hf₀.continuous_fderiv one_ne_zero).comp
        ((contDiff_finiteWaveOpInv hE ⊤ t).continuous.comp harg)).clm_comp
        (((contDiff_finiteWaveOpInv hE ⊤ t).continuous_fderiv one_ne_zero).comp harg))
  have hdom : Integrable (fun p : E3 ↦
      (D * (1 + R) ^ (5 : ℝ) * max B₀ 0) * TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ)) volume :=
    hp_int.const_mul _
  have hA_int : Integrable A volume := hdom.mono' hA_cont.aestronglyMeasurable
    (ae_of_all _ fun p ↦ ((norm_fderiv_wavePullbackDist_axis_le hE ⊤ hf₀ _ p
      (hRD t ht_mem _).2).1).trans ((mul_le_mul_of_nonneg_left
      (norm_comp_waveOp_le_japaneseBracket_neg_five hR_nn (hRD t ht_mem _).1
        (H := fun u v ↦ fderiv ℝ (Function.uncurry f₀) (u, v)) (hB₀ _ _).2)
      hD_nn).trans_eq (by ring)))
  have hB_int : Integrable B_ax volume := hdom.mono' hB_cont.aestronglyMeasurable
    (ae_of_all _ fun p ↦ ((norm_fderiv_wavePullbackDist_axis_le hE ⊤ hf₀ _ p
      (hRD t ht_mem _).2).2).trans ((mul_le_mul_of_nonneg_left
      (norm_comp_waveOp_le_japaneseBracket_neg_five hR_nn (hRD t ht_mem _).1
        (H := fun u v ↦ fderiv ℝ (Function.uncurry f₀) (u, v)) (hB₀ _ _).2)
      hD_nn).trans_eq (by ring)))
  have hfd_eq : fderiv ℝ h_x = fun p ↦ (-t) • A p + B_ax p :=
    funext fun p ↦ (hderiv p).fderiv
  have hderiv_int : Integrable (fderiv ℝ h_x) volume := by
    rw [hfd_eq]; exact (hA_int.smul (-t)).add hB_int
  have h0 : ∫ p : E3, fderiv ℝ h_x p = 0 := ContinuousLinearMap.ext fun v ↦ by
    have h0v := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume)
      (f := fun _ : E3 ↦ (1 : ℝ)) (g := h_x) (v := v)
      (by simp) (by simpa using (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hderiv_int)
      (by simpa using hx_int) (fun _ _ ↦ differentiableAt_const _)
      (fun p _ ↦ (hderiv p).differentiableAt)
    have happ : (∫ p : E3, fderiv ℝ h_x p) v = ∫ p : E3, (fderiv ℝ h_x p) v := by
      simpa using ((ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hderiv_int).symm
    rw [happ]; simpa using h0v
  have h0' : ∫ p : E3, ((-t) • A p + B_ax p) = 0 := by simpa [hfd_eq] using h0
  have hadd : (∫ p : E3, ((-t) • A p + B_ax p)) =
      (-t) • (∫ p : E3, A p) + ∫ p : E3, B_ax p := by
    simpa only [Pi.smul_apply, integral_smul] using integral_add (hA_int.smul (-t)) hB_int
  rw [hadd, neg_smul] at h0'
  have hres := neg_add_eq_zero.mp h0'
  dsimp only [A, B_ax] at hres
  exact hres

/-- Exact unit constant in the spatial $L^1$ gradient bound for non-relativistic transport
($c = \infty$) with active short-range decaying force field ($1 < \alpha \le 2$) under
`waveOpDerivConst α * η₀ ≤ 1 / 6`:
$\int_{\mathbb{R}^3} \|D_x \rho_{f_\infty}(t, x)\|\,dx \le
\iint_{\mathbb{R}^6} \|D_{(x, p)} f^0(x, p)\|\,dx\,dp$ for all $t \ge 0$. -/
theorem integral_norm_fderiv_momentumAverage_top_le {α η₀ : ℝ}
    (hα : 1 < α) (hα2 : α ≤ 2) (hη : η₀ ≤ α) (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 6)
    {E : ℝ → E3 → E3} (hE : IsDecayingForceField α η₀ E) {f₀ : E3 → E3 → ℝ}
    (hf₀ : ContDiff ℝ 1 (Function.uncurry f₀))
    (hf₀_int : Integrable (fun q : E3 × E3 ↦ ‖fderiv ℝ (Function.uncurry f₀) q‖) volume)
    (hB : ∃ B : ℝ, ∀ x p : E3,
      TauCeti.PDE.japaneseBracket p ^ 5 * |f₀ x p| ≤ B ∧
      TauCeti.PDE.japaneseBracket p ^ 5 * ‖fderiv ℝ (Function.uncurry f₀) (x, p)‖ ≤ B)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ x : E3, ‖fderiv ℝ (momentumAverage (perturbedFlowDist ⊤ E f₀ t)) x‖ ≤
      ∫ q : E3 × E3, ‖fderiv ℝ (Function.uncurry f₀) q‖ := by
  have hE_cb := hE.isCompactBoundedForceField
  have hsmall_half : waveOpDerivConst α * η₀ ≤ 1 / 2 := by linarith
  have hη_nn : 0 ≤ η₀ := hE.nonneg
  let g_grad : E3 → E3 → ℝ := fun y p ↦
    ‖fderiv ℝ (Function.uncurry f₀) (finiteWaveOpInv ⊤ E t (y, p))‖
  have hg_int : Integrable (Function.uncurry g_grad) volume :=
    (integrable_comp_finiteWaveOpInv_iff hE_cb ⊤ t
      (fun q ↦ ‖fderiv ℝ (Function.uncurry f₀) q‖)).mpr hf₀_int
  have hpt : ∀ x : E3,
      ‖fderiv ℝ (momentumAverage (perturbedFlowDist ⊤ E f₀ t)) x‖ ≤
        KineticTransport.interpFreeFlowIntegral ⊤ 1 t g_grad volume x := by
    intro x
    obtain ⟨B₀, hB₀⟩ := hB
    have hp_int := integrable_jb_neg_rpow_E3 (r := 5) (by norm_num)
    obtain ⟨R, D, hR_nn, hD_nn, hRD⟩ := exists_compact_finiteWaveOpInv_bounds hE_cb ⊤ (abs_nonneg t)
    have ht_mem : t ∈ Set.Icc (-|t|) |t| := ⟨neg_abs_le t, le_abs_self t⟩
    have hg_p_int : Integrable (fun p : E3 ↦
        ‖fderiv ℝ (Function.uncurry f₀) (finiteWaveOpInv ⊤ E t (x - t • p, p))‖) volume := by
      have harg : Continuous (fun p : E3 ↦ (x - t • p, p)) :=
        (continuous_const.sub (continuous_id.const_smul t)).prodMk continuous_id
      exact (hp_int.const_mul ((1 + R) ^ (5 : ℝ) * max B₀ 0)).mono'
        (((hf₀.continuous_fderiv one_ne_zero).comp
          ((contDiff_finiteWaveOpInv hE_cb ⊤ t).continuous.comp harg)).norm).aestronglyMeasurable
        (ae_of_all _ fun p ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact norm_comp_waveOp_le_japaneseBracket_neg_five hR_nn (hRD t ht_mem _).1
            (H := fun u v ↦ fderiv ℝ (Function.uncurry f₀) (u, v)) (hB₀ _ _).2)
    rcases eq_or_lt_of_le ht with rfl | ht0
    · simp_rw [zero_smul, sub_zero] at hg_p_int
      rw [fderiv_momentumAverage_perturbedFlowDist hE_cb ⊤ hf₀ ⟨B₀, hB₀⟩ 0 x]
      simp_rw [zero_smul, sub_zero]
      have h1 : ∀ p : E3, ‖fderiv ℝ (fun y' ↦ wavePullbackDist ⊤ E f₀ 0 y' p) x‖ ≤
          ‖fderiv ℝ (Function.uncurry f₀) (finiteWaveOpInv ⊤ E 0 (x, p))‖ := fun p ↦ by
        have h0_id : fderiv ℝ (finiteWaveOpInv ⊤ E 0) (x, p) =
            ContinuousLinearMap.id ℝ (E3 × E3) := by
          rw [show finiteWaveOpInv ⊤ E 0 = id from funext (finiteWaveOpInv_zero ⊤ E), fderiv_id]
        have hle := (norm_fderiv_wavePullbackDist_axis_le (D := 1) hE_cb ⊤ hf₀ x p
          (by rw [h0_id]; exact ContinuousLinearMap.norm_id_le)).1
        simpa using hle
      have hA_int : Integrable (fun p : E3 ↦
          fderiv ℝ (fun y' ↦ wavePullbackDist ⊤ E f₀ 0 y' p) x) volume :=
        (hg_p_int.mono' ((continuous_fderiv_wavePullbackDist_fst_joint hE_cb ⊤ hf₀).comp
          (continuous_const.prodMk (continuous_const.prodMk
            continuous_id))).aestronglyMeasurable (ae_of_all _ fun p ↦ by
          simpa using h1 p))
      exact (norm_integral_le_integral_norm _).trans <|
        (integral_mono hA_int.norm hg_p_int h1).trans_eq <| by
          rw [interpFreeFlowIntegral_one_eq]; simp [g_grad]
    · set s₀ : ℝ := min (t / 2) (1 / 2)
      have hs₀_nn : 0 ≤ s₀ := le_min (by positivity) (by positivity)
      have h1s₀ : 0 ≤ 1 - s₀ := by linarith [min_le_right (t / 2) (1 / 2)]
      have hs₀t : 0 ≤ s₀ / t := div_nonneg hs₀_nn ht0.le
      let A : E3 → E3 →L[ℝ] ℝ :=
        fun p ↦ fderiv ℝ (fun y' ↦ wavePullbackDist ⊤ E f₀ t y' p) (x - t • p)
      let B_ax : E3 → E3 →L[ℝ] ℝ :=
        fun p ↦ fderiv ℝ (fun p' ↦ wavePullbackDist ⊤ E f₀ t (x - t • p) p') p
      have harg : Continuous (fun p : E3 ↦ (x - t • p, p)) :=
        (continuous_const.sub (continuous_id.const_smul t)).prodMk continuous_id
      have hA_cont : Continuous A :=
        (continuous_fderiv_wavePullbackDist_fst_joint hE_cb ⊤ hf₀).comp
          (continuous_const.prodMk harg)
      have hB_cont : Continuous B_ax := by
        have hB_fn : B_ax = fun p ↦ ((fderiv ℝ (Function.uncurry f₀)
            (finiteWaveOpInv ⊤ E t (x - t • p, p))).comp
            (fderiv ℝ (finiteWaveOpInv ⊤ E t) (x - t • p, p))).comp
            (ContinuousLinearMap.inr ℝ E3 E3) := funext fun p ↦
          (hasFDerivAt_wavePullbackDist_snd hE_cb ⊤ hf₀ t (x - t • p) p).fderiv
        rw [hB_fn]
        exact ((ContinuousLinearMap.compL ℝ E3 (E3 × E3) ℝ).flip
          (ContinuousLinearMap.inr ℝ E3 E3)).continuous.comp
          (((hf₀.continuous_fderiv one_ne_zero).comp
            ((contDiff_finiteWaveOpInv hE_cb ⊤ t).continuous.comp harg)).clm_comp
            (((contDiff_finiteWaveOpInv hE_cb ⊤ t).continuous_fderiv one_ne_zero).comp harg))
      have hA_int : Integrable A volume :=
        (hg_p_int.const_mul D).mono' hA_cont.aestronglyMeasurable
          (ae_of_all _ fun p ↦
            (norm_fderiv_wavePullbackDist_axis_le hE_cb ⊤ hf₀ _ p (hRD t ht_mem _).2).1)
      have hB_int : Integrable B_ax volume :=
        (hg_p_int.const_mul D).mono' hB_cont.aestronglyMeasurable
          (ae_of_all _ fun p ↦
            (norm_fderiv_wavePullbackDist_axis_le hE_cb ⊤ hf₀ _ p (hRD t ht_mem _).2).2)
      have hibp := integral_fderiv_wavePullback_top_ibp hE_cb hf₀ ⟨B₀, hB₀⟩ t x
      change t • (∫ p : E3, A p) = ∫ p : E3, B_ax p at hibp
      have hfd_eq : fderiv ℝ (momentumAverage (perturbedFlowDist ⊤ E f₀ t)) x =
          ∫ p : E3, (1 - s₀) • A p + (s₀ / t) • B_ax p := by
        have hadd : (∫ p : E3, (1 - s₀) • A p + (s₀ / t) • B_ax p) =
            (1 - s₀) • (∫ p : E3, A p) + (s₀ / t) • (∫ p : E3, B_ax p) := by
          simpa only [Pi.smul_apply, integral_smul] using
            integral_add (hA_int.smul (1 - s₀)) (hB_int.smul (s₀ / t))
        rw [fderiv_momentumAverage_perturbedFlowDist hE_cb ⊤ hf₀ ⟨B₀, hB₀⟩ t x]
        simp_rw [KineticTransport.relativisticVelocity_top]
        change (∫ p : E3, A p) = _
        rw [hadd, ← hibp, smul_smul, div_mul_cancel₀ _ ht0.ne', ← add_smul,
          sub_add_cancel, one_smul]
      have hpt_p : ∀ p : E3, ‖(1 - s₀) • A p + (s₀ / t) • B_ax p‖ ≤ g_grad (x - t • p) p := by
        intro p
        set z := (x - t • p, p)
        set DW := fderiv ℝ (finiteWaveOpInv ⊤ E t) z
        set Df₀ := fderiv ℝ (Function.uncurry f₀) (finiteWaveOpInv ⊤ E t z)
        let M : E3 →L[ℝ] (E3 × E3) :=
          (1 - s₀) • (DW.comp (ContinuousLinearMap.inl ℝ E3 E3)) +
            (s₀ / t) • (DW.comp (ContinuousLinearMap.inr ℝ E3 E3))
        have hcomp_eq : (1 - s₀) • A p + (s₀ / t) • B_ax p = Df₀.comp M := by
          have hA_eq := (hasFDerivAt_wavePullbackDist_fst hE_cb ⊤ hf₀ t (x - t • p) p).fderiv
          have hB_eq := (hasFDerivAt_wavePullbackDist_snd hE_cb ⊤ hf₀ t (x - t • p) p).fderiv
          exact ContinuousLinearMap.ext fun v ↦ by
            simp only [A, B_ax, hA_eq, hB_eq, Df₀, DW, M, z, ContinuousLinearMap.comp_apply,
              add_apply, smul_apply, map_add, map_smul, smul_eq_mul]
        have hM_le : ‖M‖ ≤ 1 := by
          refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
          rw [one_mul]
          set EW := DW - ContinuousLinearMap.id ℝ (E3 × E3)
          set δ := 2 * waveOpDerivConst α * η₀
          have hδ_le : δ ≤ 1 / 3 := by dsimp only [δ]; linarith
          have hEW_le : ‖EW‖ ≤ δ * min t 1 := by
            simpa only [δ, mul_assoc] using
              norm_fderiv_finiteWaveOpInv_sub_id_le_min (by simp : (1 : WithTop ℝ) ≤ ⊤) hα hα2 hη
                hsmall_half hE ht z
          have hDW_id : ∀ w : E3 × E3, DW w = w + EW w := fun w ↦ by simp [EW]
          have hW1 : ‖EW (u, 0)‖ ≤ δ * min t 1 * ‖u‖ :=
            (ContinuousLinearMap.le_opNorm EW (u, 0)).trans <| by
              simpa [Prod.norm_def] using
                mul_le_mul_of_nonneg_right hEW_le (norm_nonneg (u, (0 : E3)))
          have hW2 : ‖EW (0, u)‖ ≤ δ * min t 1 * ‖u‖ :=
            (ContinuousLinearMap.le_opNorm EW (0, u)).trans <| by
              simpa [Prod.norm_def] using
                mul_le_mul_of_nonneg_right hEW_le (norm_nonneg ((0 : E3), u))
          have hMu : M u = (1 - s₀) • ((u, (0 : E3)) + EW (u, 0)) +
              (s₀ / t) • (((0 : E3), u) + EW (0, u)) := by
            simp only [M, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
              ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, hDW_id]
          have hfst_eq : (M u).1 =
              (1 - s₀) • u + ((1 - s₀) • (EW (u, 0)).1 + (s₀ / t) • (EW (0, u)).1) := by
            rw [hMu]
            change (1 - s₀) • (u + (EW (u, 0)).1) + (s₀ / t) • ((0 : E3) + (EW (0, u)).1) = _
            rw [zero_add, smul_add, add_assoc]
          have hsnd_eq : (M u).2 =
              (s₀ / t) • u + ((1 - s₀) • (EW (u, 0)).2 + (s₀ / t) • (EW (0, u)).2) := by
            rw [hMu]
            change (1 - s₀) • ((0 : E3) + (EW (u, 0)).2) + (s₀ / t) • (u + (EW (0, u)).2) = _
            rw [zero_add, smul_add]; abel
          have hW1_1 : ‖(1 - s₀) • (EW (u, 0)).1‖ ≤ (1 - s₀) * (δ * min t 1 * ‖u‖) := by
            rw [norm_smul, Real.norm_of_nonneg h1s₀]
            exact mul_le_mul_of_nonneg_left ((norm_fst_le _).trans hW1) h1s₀
          have hW2_1 : ‖(s₀ / t) • (EW (0, u)).1‖ ≤ (s₀ / t) * (δ * min t 1 * ‖u‖) := by
            rw [norm_smul, Real.norm_of_nonneg hs₀t]
            exact mul_le_mul_of_nonneg_left ((norm_fst_le _).trans hW2) hs₀t
          have hW1_2 : ‖(1 - s₀) • (EW (u, 0)).2‖ ≤ (1 - s₀) * (δ * min t 1 * ‖u‖) := by
            rw [norm_smul, Real.norm_of_nonneg h1s₀]
            exact mul_le_mul_of_nonneg_left ((norm_snd_le _).trans hW1) h1s₀
          have hW2_2 : ‖(s₀ / t) • (EW (0, u)).2‖ ≤ (s₀ / t) * (δ * min t 1 * ‖u‖) := by
            rw [norm_smul, Real.norm_of_nonneg hs₀t]
            exact mul_le_mul_of_nonneg_left ((norm_snd_le _).trans hW2) hs₀t
          have hfst_le : ‖(M u).1‖ ≤ ((1 - s₀) * (1 + δ * min t 1) + (s₀ / t) * (δ * min t 1)) *
              ‖u‖ := by
            rw [hfst_eq]
            refine (norm_add_le _ _).trans ?_
            have h0 : ‖(1 - s₀) • u‖ = (1 - s₀) * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg h1s₀]
            linarith [norm_add_le ((1 - s₀) • (EW (u, 0)).1) ((s₀ / t) • (EW (0, u)).1),
              hW1_1, hW2_1]
          have hsnd_le : ‖(M u).2‖ ≤ ((s₀ / t) * (1 + δ * min t 1) + (1 - s₀) * (δ * min t 1)) *
              ‖u‖ := by
            rw [hsnd_eq]
            refine (norm_add_le _ _).trans ?_
            have h0 : ‖(s₀ / t) • u‖ = (s₀ / t) * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg hs₀t]
            linarith [norm_add_le ((1 - s₀) • (EW (u, 0)).2) ((s₀ / t) • (EW (0, u)).2),
              hW1_2, hW2_2]
          have hδ0 : 0 ≤ δ :=
            mul_nonneg (mul_nonneg zero_le_two (waveOpDerivConst_pos hα).le) hη_nn
          have hc1 : (1 - s₀) * (1 + δ * min t 1) + (s₀ / t) * (δ * min t 1) ≤ 1 := by
            rcases le_total t 1 with ht1 | ht1
            · have hs₀_eq : s₀ = t / 2 := min_eq_left (by linarith)
              have hm_eq : min t 1 = t := min_eq_left ht1
              have hdiv : s₀ / t = 1 / 2 := by rw [hs₀_eq]; field_simp [ht0.ne']
              rw [hdiv, hs₀_eq, hm_eq]; nlinarith [sq_nonneg t]
            · have hs₀_eq : s₀ = 1 / 2 := min_eq_right (by linarith)
              have hm_eq : min t 1 = 1 := min_eq_right ht1
              have hdiv : s₀ / t ≤ 1 / 2 := by rw [hs₀_eq]; exact div_le_self (by norm_num) ht1
              have hsub : 1 - s₀ = 1 - 1 / 2 := by rw [hs₀_eq]
              have h2 : (s₀ / t) * (δ * 1) ≤ (1 / 2) * (δ * 1) :=
                mul_le_mul_of_nonneg_right hdiv (mul_nonneg hδ0 zero_le_one)
              calc (1 - s₀) * (1 + δ * min t 1) + (s₀ / t) * (δ * min t 1)
                  = (1 - 1 / 2) * (1 + δ * 1) + (s₀ / t) * (δ * 1) := by rw [hm_eq, hsub]
                _ ≤ (1 - 1 / 2) * (1 + δ * 1) + (1 / 2) * (δ * 1) := add_le_add le_rfl h2
                _ ≤ 1 := by linarith
          have hc2 : (s₀ / t) * (1 + δ * min t 1) + (1 - s₀) * (δ * min t 1) ≤ 1 := by
            rcases le_total t 1 with ht1 | ht1
            · have hs₀_eq : s₀ = t / 2 := min_eq_left (by linarith)
              have hm_eq : min t 1 = t := min_eq_left ht1
              have hdiv : s₀ / t = 1 / 2 := by rw [hs₀_eq]; field_simp [ht0.ne']
              rw [hdiv, hs₀_eq, hm_eq]; nlinarith [sq_nonneg t]
            · have hs₀_eq : s₀ = 1 / 2 := min_eq_right (by linarith)
              have hm_eq : min t 1 = 1 := min_eq_right ht1
              have hdiv : s₀ / t ≤ 1 / 2 := by rw [hs₀_eq]; exact div_le_self (by norm_num) ht1
              have hsub : 1 - s₀ = 1 - 1 / 2 := by rw [hs₀_eq]
              have h1_lt : (s₀ / t) * (1 + δ * 1) ≤ (1 / 2) * (1 + δ * 1) :=
                mul_le_mul_of_nonneg_right hdiv (by nlinarith)
              calc (s₀ / t) * (1 + δ * min t 1) + (1 - s₀) * (δ * min t 1)
                  = (s₀ / t) * (1 + δ * 1) + (1 - 1 / 2) * (δ * 1) := by rw [hm_eq, hsub]
                _ ≤ (1 / 2) * (1 + δ * 1) + (1 - 1 / 2) * (δ * 1) := add_le_add h1_lt le_rfl
                _ ≤ 1 := by linarith
          rw [Prod.norm_def]
          exact max_le (hfst_le.trans (mul_le_of_le_one_left (norm_nonneg u) hc1))
            (hsnd_le.trans (mul_le_of_le_one_left (norm_nonneg u) hc2))
        rw [hcomp_eq]
        exact (ContinuousLinearMap.opNorm_comp_le Df₀ M).trans (mul_le_of_le_one_right
          (norm_nonneg _) hM_le)
      have hcomb_int : Integrable (fun p : E3 ↦ (1 - s₀) • A p + (s₀ / t) • B_ax p) volume :=
        (hA_int.smul (1 - s₀)).add (hB_int.smul (s₀ / t))
      rw [hfd_eq]
      exact (norm_integral_le_integral_norm _).trans <|
        (integral_mono hcomb_int.norm hg_p_int hpt_p).trans_eq <| by
          rw [interpFreeFlowIntegral_one_eq]; simp [g_grad]
  have hrhs_int := KineticTransport.integrable_interpFreeFlowIntegral_volume ⊤ 1 t hg_int
  have hlhs_int : Integrable (fun x : E3 ↦
      ‖fderiv ℝ (momentumAverage (perturbedFlowDist ⊤ E f₀ t)) x‖) volume :=
    hrhs_int.mono' (((contDiff_momentumAverage_perturbedFlowDist hE_cb ⊤ hf₀ hB
      t).continuous_fderiv one_ne_zero).norm).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt x)
  calc ∫ x : E3, ‖fderiv ℝ (momentumAverage (perturbedFlowDist ⊤ E f₀ t)) x‖
      ≤ ∫ x : E3, KineticTransport.interpFreeFlowIntegral ⊤ 1 t g_grad volume x :=
        integral_mono hlhs_int hrhs_int hpt
    _ = ∫ q : E3 × E3, ‖fderiv ℝ (Function.uncurry f₀) q‖ := by
        rw [KineticTransport.integral_interpFreeFlowIntegral_volume_eq ⊤ 1 t hg_int]
        exact integral_comp_finiteWaveOpInv hE_cb ⊤ t (fun q ↦ ‖fderiv ℝ (Function.uncurry f₀) q‖)

/-- Non-extra-decay $(1 + t)^{-3}$ spatial $L^\infty$ gradient bound: under
$\langle x \rangle^s \langle p \rangle^5 \|D_{(x, p)} f^0(x, p)\| \le M_{\mathrm{grad}}$ ($s > 3$),
$\|D_x \rho_{f_c}(t, x)\| \le 2\,C(\alpha, s)\,(1 + t)^{-3}\,M_{\mathrm{grad}}$ for all $t \ge 0$.
-/
theorem norm_fderiv_momentumAverage_le_three_decay {c : WithTop ℝ} {α η₀ s M_grad : ℝ}
    (hc : (1 : WithTop ℝ) ≤ c) (hα : 1 < α) (hs : 3 < s) (hη : η₀ ≤ α)
    (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2) (hM : 0 ≤ M_grad)
    {E : ℝ → E3 → E3} (hE : IsDecayingForceField α η₀ E) {f₀ : E3 → E3 → ℝ}
    (hf₀ : ContDiff ℝ 1 (Function.uncurry f₀))
    (hB_val : ∃ B : ℝ, ∀ x p : E3, TauCeti.PDE.japaneseBracket p ^ 5 * |f₀ x p| ≤ B)
    (hf₀_grad : ∀ x p : E3,
      TauCeti.PDE.japaneseBracket x ^ s * TauCeti.PDE.japaneseBracket p ^ 5 *
        ‖fderiv ℝ (Function.uncurry f₀) (x, p)‖ ≤ M_grad)
    {t : ℝ} (ht : 0 ≤ t) (x : E3) :
    ‖fderiv ℝ (momentumAverage (perturbedFlowDist c E f₀ t)) x‖ ≤
      2 * densitySupConst α s * (1 + t)⁻¹ ^ 3 * M_grad := by
  have hE_cb := hE.isCompactBoundedForceField; obtain ⟨B₀, hB₀⟩ := hB_val
  have hB : ∃ B : ℝ, ∀ x' p' : E3,
      TauCeti.PDE.japaneseBracket p' ^ 5 * |f₀ x' p'| ≤ B ∧
      TauCeti.PDE.japaneseBracket p' ^ 5 * ‖fderiv ℝ (Function.uncurry f₀) (x', p')‖ ≤ B :=
    ⟨max B₀ M_grad, fun x' p' ↦ ⟨(hB₀ x' p').trans (le_max_left _ _),
      (le_mul_of_one_le_left (mul_nonneg (pow_nonneg (TauCeti.PDE.japaneseBracket_nonneg p') 5)
        (norm_nonneg _)) (Real.one_le_rpow (TauCeti.PDE.one_le_japaneseBracket x')
          (by linarith))).trans ((hf₀_grad x' p').trans_eq' (mul_assoc _ _ _) |>.trans
            (le_max_right _ _))⟩⟩
  rw [fderiv_momentumAverage_perturbedFlowDist hE_cb c hf₀ hB t x,
    ← interpFreeFlowIntegral_one_eq c t
      (fun y p ↦ fderiv ℝ (fun y' ↦ wavePullbackDist c E f₀ t y' p) y)]
  have hF_b : ∀ y p : E3, TauCeti.PDE.japaneseBracket y ^ s * TauCeti.PDE.japaneseBracket p ^ 5 *
      ‖fderiv ℝ (fun y' ↦ wavePullbackDist c E f₀ t y' p) y‖ ≤
      (2 + 4 * α / (α - 1)) ^ (s + 5) * (2 * M_grad) := fun y p ↦ by
    have h1 := (norm_fderiv_wavePullbackDist_axis_le hE_cb c hf₀ y p
      (norm_fderiv_finiteWaveOpInv_le hc hα hη hsmall hE ht (y, p))).1
    have hw := (japaneseBracket_mul_wavePullback_le (s := s) (r := 5) hα hη (by linarith)
      (by norm_num) hE c ht (H := fun u v ↦ fderiv ℝ (Function.uncurry f₀) (u, v))
      (fun u v ↦ by simpa [Real.rpow_natCast] using hf₀_grad u v) y p).1
    have h5p : TauCeti.PDE.japaneseBracket p ^ (5 : ℝ) = TauCeti.PDE.japaneseBracket p ^ (5 : ℕ) :=
      Real.rpow_natCast _ 5
    rw [Prod.mk.eta, max_eq_left hM] at hw
    calc TauCeti.PDE.japaneseBracket y ^ s * TauCeti.PDE.japaneseBracket p ^ 5 *
          ‖fderiv ℝ (fun y' ↦ wavePullbackDist c E f₀ t y' p) y‖
        ≤ 2 * (TauCeti.PDE.japaneseBracket y ^ s * TauCeti.PDE.japaneseBracket p ^ (5 : ℝ) *
            ‖fderiv ℝ (Function.uncurry f₀) (finiteWaveOpInv c E t (y, p))‖) := by
          rw [h5p]
          exact (mul_le_mul_of_nonneg_left h1 (mul_nonneg (Real.rpow_nonneg
            (TauCeti.PDE.japaneseBracket_nonneg y) s)
            (pow_nonneg (TauCeti.PDE.japaneseBracket_nonneg p) 5))).trans_eq (by ring)
      _ ≤ (2 + 4 * α / (α - 1)) ^ (s + 5) * (2 * M_grad) :=
          (mul_le_mul_of_nonneg_left hw zero_le_two).trans_eq (by ring)
  exact (KineticTransport.norm_interpFreeFlowIntegral_three_le hc zero_le_one le_rfl hs ht
    (mul_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity)) _ hF_b x).trans_eq
    (by rw [densitySupConst_apply]; ring)

end SpatialGradientFirstOrder

end Papers.arxiv_2509_08072
