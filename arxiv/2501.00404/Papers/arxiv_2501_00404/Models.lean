module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Coralia Cartis, Raphael Hauser, Yang Liu,
   Karl Welzel, Wenqi Zhu, "Efficient Implementation of Third-Order Tensor Methods with Adaptive
   Regularization for Unconstrained Optimization", arXiv:2501.00404 (v3),
   https://arxiv.org/abs/2501.00404, DOI: https://doi.org/10.1007/s12532-026-00313-6. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.HighOrder.Taylor
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Adaptive Regularization Models, Termination Criteria, and Initial Regularization

Core definitions and elementary properties for the $p$-th order adaptive regularization (AR$p$)
framework of Cartis, Hauser, Liu, Welzel, and Zhu (`arXiv:2501.00404v3`):

## Main declarations

- `taylorExpansion`, `regModel`, `arpModel`: $p$-th order Taylor model (Eq. (1)) and
  $(p+1)$-st order regularized local model (Eq. (2)).
- `hasFDerivAt_regModel`, `hasGradientAt_regModel`, `gradient_regModel`: exact Fréchet
  derivative and gradient of the regularized model (`p ≥ 1`).
- `SatisfiesAbsTC`, `SatisfiesRelTC`, `SatisfiesGenNormTC`: absolute (`TC.a`), relative (`TC.r`),
  and generalized norm (`TC.g`) subproblem termination criteria, and exact stationary-point
  satisfaction of `TC.g` with `θ = 1`.
- `sigma0Taylor`, `sigma0Taylor_le_of_hasLipschitzIteratedDeriv`: Taylor-based initialization of
  $\sigma_0$ (Eq. (3)) and its Lipschitz upper bound.
- `predictedDecrease_taylor_gt_of_regModel_lt` (Remark 4.12),
  `objective_le_arpModel_of_lipschitz` (Remark 4.13).
- `exAr3CubicPoly`, `exAr3NotDescent_globalMin_lt_zero` (Example 4.1).

## Source correspondence

- `ARp.tex`: Eq. (1) (Taylor model), Eq. (2) (regularized subproblem), Eq. (TC.a) and
  Eq. (TC.r) (termination criteria), Eq. (3) (initial $\sigma_0$), Example 4.1
  (AR3 minimizer not a descent direction), Remark 4.12, Remark 4.13.
- `appendix.tex`: Eq. (TC.g) (generalized norm termination criterion).
-/

public section

open Filter Set Topology
open scoped Gradient RealInnerProductSpace

namespace Papers.arxiv_2501_00404

section TaylorAndRegModel

section BaseModels

variable {E : Type*} [NormedAddCommGroup E]

/-- Regularized model `m_{t, σ}(s) = t(s) + (σ / (p + 1)) * ‖s‖ ^ (p + 1)` associated with a
base model `t : E → ℝ` (Eq. (2), Section 4.2). -/
noncomputable def regModel (t : E → ℝ) (p : ℕ) (σ : ℝ) (s : E) : ℝ :=
  t s + (σ / ((p + 1 : ℕ) : ℝ)) * ‖s‖ ^ (p + 1)

lemma regModel_def (t : E → ℝ) (p : ℕ) (σ : ℝ) (s : E) :
    regModel t p σ s = t s + (σ / ((p + 1 : ℕ) : ℝ)) * ‖s‖ ^ (p + 1) := by
  rw [regModel]

@[simp, grind =]
lemma regModel_zero_step (t : E → ℝ) (p : ℕ) (σ : ℝ) :
    regModel t p σ 0 = t 0 := by
  simp [regModel_def]

@[simp, grind =]
lemma regModel_zero_reg (t : E → ℝ) (p : ℕ) (s : E) :
    regModel t p 0 s = t s := by
  simp [regModel_def]

/-- For `regModel t p σ s < regModel t p σ 0`, the predicted Taylor decrease
`t 0 - t s` exceeds `(σ / (p + 1)) * ‖s‖ ^ (p + 1)` (Remark 4.12). -/
theorem predictedDecrease_taylor_gt_of_regModel_lt {t : E → ℝ} {p : ℕ} {σ : ℝ} {s : E}
    (hlt : regModel t p σ s < regModel t p σ 0) :
    (σ / ((p + 1 : ℕ) : ℝ)) * ‖s‖ ^ (p + 1) < t 0 - t s := by
  rw [regModel_def, regModel_zero_step] at hlt
  linarith

end BaseModels

section NormedModels

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The $p$-th order Taylor expansion of `f : E → ℝ` around `x` evaluated at step `s`
(Eq. (1)). -/
noncomputable def taylorExpansion (f : E → ℝ) (p : ℕ) (x s : E) : ℝ :=
  Optimization.highOrderTaylorPoly f p x (x + s)

lemma taylorExpansion_def (f : E → ℝ) (p : ℕ) (x s : E) :
    taylorExpansion f p x s = Optimization.highOrderTaylorPoly f p x (x + s) := by
  rw [taylorExpansion]

@[simp, grind =]
lemma taylorExpansion_zero_step (f : E → ℝ) (p : ℕ) (x : E) :
    taylorExpansion f p x 0 = f x := by
  simp [taylorExpansion_def]

@[simp]
lemma taylorExpansion_zero_order (f : E → ℝ) (x s : E) :
    taylorExpansion f 0 x s = f x := by
  simp [taylorExpansion_def]

lemma taylorExpansion_eq_sum_range (f : E → ℝ) (p : ℕ) (x s : E) :
    taylorExpansion f p x s =
      ∑ j ∈ Finset.range (p + 1),
        (1 / (j.factorial : ℝ)) * Optimization.iteratedDirectionalDeriv f j x s := by
  simp [taylorExpansion_def, Optimization.highOrderTaylorPoly_eq_sum_range]

/-- The regularized $p$-th order AR$p$ Taylor model `m^p_{x, σ}(s)` of objective `f` at `x`
with regularization parameter `σ` (Eq. (2)). -/
noncomputable def arpModel (f : E → ℝ) (p : ℕ) (x : E) (σ : ℝ) (s : E) : ℝ :=
  regModel (taylorExpansion f p x) p σ s

lemma arpModel_def (f : E → ℝ) (p : ℕ) (x : E) (σ : ℝ) (s : E) :
    arpModel f p x σ s = regModel (taylorExpansion f p x) p σ s := by
  rw [arpModel]

@[simp, grind =]
lemma arpModel_zero_step (f : E → ℝ) (p : ℕ) (x : E) (σ : ℝ) :
    arpModel f p x σ 0 = f x := by
  simp [arpModel_def]

/-- Fréchet derivative of `taylorExpansion f p x` at `s` for `ContDiffAt ℝ p f x`. -/
theorem hasFDerivAt_taylorExpansion {f : E → ℝ} {p : ℕ} {x : E} (hf : ContDiffAt ℝ p f x)
    (s : E) :
    HasFDerivAt (taylorExpansion f p x)
      (∑ j ∈ Finset.range p, (1 / (j.factorial : ℝ)) •
        ((iteratedFDeriv ℝ (j + 1) f x).toContinuousLinearMap (fun _ : Fin (j + 1) ↦ s) 0)) s := by
  have h := (Optimization.hasFDerivAt_highOrderTaylorPoly hf (x + s)).comp s
    ((hasFDerivAt_id s).const_add x)
  rw [show (taylorExpansion f p x) = (fun y ↦ Optimization.highOrderTaylorPoly f p x y) ∘
      (fun y ↦ x + y) from funext fun y ↦ taylorExpansion_def f p x y]
  simpa [ContinuousLinearMap.comp_id] using h

/-- At `s = 0`, for `1 ≤ p` and `ContDiffAt ℝ p f x`, `fderiv ℝ (taylorExpansion f p x) 0`
agrees with `fderiv ℝ f x`. -/
theorem fderiv_taylorExpansion_zero {f : E → ℝ} {p : ℕ} (hp : 1 ≤ p) {x : E}
    (hf : ContDiffAt ℝ p f x) :
    fderiv ℝ (taylorExpansion f p x) 0 = fderiv ℝ f x := by
  rw [(hasFDerivAt_taylorExpansion hf 0).fderiv]
  ext u
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, ContinuousMultilinearMap.toContinuousLinearMap_apply]
  rw [Finset.sum_eq_single 0]
  · simp [iteratedFDeriv_one_apply]
  · intro j hj hne
    have hj0 : 0 < j := Nat.pos_of_ne_zero hne
    have hzero : (Function.update (fun _ : Fin (j + 1) ↦ (0 : E)) 0 u) ⟨1, by omega⟩ = 0 := by
      simp [Function.update]
    rw [(iteratedFDeriv ℝ (j + 1) f x).map_coord_zero ⟨1, by omega⟩ hzero, mul_zero]
  · intro h0
    exact absurd (Finset.mem_range.mpr hp) h0

end NormedModels

section InnerModels

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Fréchet derivative of `s ↦ (σ / (p + 1)) * ‖s‖ ^ (p + 1)` when `1 ≤ p`. -/
theorem hasFDerivAt_regTerm {p : ℕ} (hp : 1 ≤ p) (σ : ℝ) (s : E) :
    HasFDerivAt (fun u : E ↦ (σ / ((p + 1 : ℕ) : ℝ)) * ‖u‖ ^ (p + 1))
      (innerSL ℝ ((σ * ‖s‖ ^ (p - 1)) • s)) s := by
  have hp1 : (1 : ℝ) < ((p + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < p + 1)
  have hpow : HasFDerivAt (fun u : E ↦ ‖u‖ ^ (p + 1))
      ((((p + 1 : ℕ) : ℝ) * ‖s‖ ^ (p - 1)) • innerSL ℝ s) s := by
    convert hasFDerivAt_norm_rpow s hp1 using 1
    · ext u; exact (Real.rpow_natCast ‖u‖ (p + 1)).symm
    · congr 2
      have hcast : (((p + 1 : ℕ) : ℝ) - 2) = ((p - 1 : ℕ) : ℝ) := by
        have h1 : p - 1 + 2 = p + 1 := by omega
        have h2 : ((p - 1 : ℕ) : ℝ) + 2 = ((p + 1 : ℕ) : ℝ) := by exact_mod_cast h1
        linarith
      rw [hcast, Real.rpow_natCast]
  convert hpow.const_mul (σ / ((p + 1 : ℕ) : ℝ)) using 1
  rw [map_smul, smul_smul]
  congr 1
  have hne : ((p + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hne]

/-- Fréchet derivative of the regularized model `regModel t p σ` at `s` when `1 ≤ p`. -/
theorem hasFDerivAt_regModel {t : E → ℝ} {p : ℕ} (hp : 1 ≤ p) (σ : ℝ) {s g : E}
    (ht : HasFDerivAt t (innerSL ℝ g) s) :
    HasFDerivAt (regModel t p σ) (innerSL ℝ (g + (σ * ‖s‖ ^ (p - 1)) • s)) s := by
  have h := ht.add (hasFDerivAt_regTerm hp σ s)
  rw [show regModel t p σ = (fun u ↦ t u + (σ / ((p + 1 : ℕ) : ℝ)) * ‖u‖ ^ (p + 1)) from
    funext fun u ↦ regModel_def t p σ u]
  convert h using 1
  rw [map_add]

/-- Gradient of `regModel t p σ` at `s` on a complete real inner product space (`1 ≤ p`). -/
theorem hasGradientAt_regModel [CompleteSpace E] {t : E → ℝ} {p : ℕ} (hp : 1 ≤ p) (σ : ℝ)
    {s g : E} (ht : HasGradientAt t g s) :
    HasGradientAt (regModel t p σ) (g + (σ * ‖s‖ ^ (p - 1)) • s) s := by
  rw [hasGradientAt_iff_hasFDerivAt] at ht ⊢
  exact hasFDerivAt_regModel hp σ ht

/-- Explicit formula for `gradient (regModel t p σ) s` when `t` is differentiable at `s`. -/
theorem gradient_regModel [CompleteSpace E] {t : E → ℝ} {p : ℕ} (hp : 1 ≤ p) (σ : ℝ) {s : E}
    (ht : DifferentiableAt ℝ t s) :
    ∇ (regModel t p σ) s = ∇ t s + (σ * ‖s‖ ^ (p - 1)) • s :=
  (hasGradientAt_regModel hp σ ht.hasGradientAt).gradient

end InnerModels

end TaylorAndRegModel

section TerminationConditions

section TCDefs

variable {E : Type*} [Norm E]

/-- Absolute subproblem termination condition `‖∇ m(s)‖ ≤ eps_sub` (Eq. (TC.a)). -/
def SatisfiesAbsTC (gradM : E) (epsSub : ℝ) : Prop :=
  ‖gradM‖ ≤ epsSub

lemma satisfiesAbsTC_def (gradM : E) (epsSub : ℝ) :
    SatisfiesAbsTC gradM epsSub = (‖gradM‖ ≤ epsSub) := by
  rw [SatisfiesAbsTC]

@[simp, grind =]
lemma satisfiesAbsTC_iff (gradM : E) (epsSub : ℝ) :
    SatisfiesAbsTC gradM epsSub ↔ ‖gradM‖ ≤ epsSub := by
  rw [satisfiesAbsTC_def]

/-- Relative subproblem termination condition `‖∇ m(s)‖ ≤ θ * ‖s‖ ^ p` (Eq. (TC.r)). -/
def SatisfiesRelTC (gradM : E) (θ : ℝ) (p : ℕ) (s : E) : Prop :=
  ‖gradM‖ ≤ θ * ‖s‖ ^ p

lemma satisfiesRelTC_def (gradM : E) (θ : ℝ) (p : ℕ) (s : E) :
    SatisfiesRelTC gradM θ p s = (‖gradM‖ ≤ θ * ‖s‖ ^ p) := by
  rw [SatisfiesRelTC]

@[simp, grind =]
lemma satisfiesRelTC_iff (gradM : E) (θ : ℝ) (p : ℕ) (s : E) :
    SatisfiesRelTC gradM θ p s ↔ ‖gradM‖ ≤ θ * ‖s‖ ^ p := by
  rw [satisfiesRelTC_def]

/-- Generalized norm subproblem termination condition `‖∇ t(s)‖ ≤ θ * σ * ‖s‖ ^ p`
(Eq. (TC.g)). -/
def SatisfiesGenNormTC (gradT : E) (θ σ : ℝ) (p : ℕ) (s : E) : Prop :=
  ‖gradT‖ ≤ θ * σ * ‖s‖ ^ p

lemma satisfiesGenNormTC_def (gradT : E) (θ σ : ℝ) (p : ℕ) (s : E) :
    SatisfiesGenNormTC gradT θ σ p s = (‖gradT‖ ≤ θ * σ * ‖s‖ ^ p) := by
  rw [SatisfiesGenNormTC]

@[simp, grind =]
lemma satisfiesGenNormTC_iff (gradT : E) (θ σ : ℝ) (p : ℕ) (s : E) :
    SatisfiesGenNormTC gradT θ σ p s ↔ ‖gradT‖ ≤ θ * σ * ‖s‖ ^ p := by
  rw [satisfiesGenNormTC_def]

end TCDefs

section TCTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Any exact local minimizer (or stationary point) of `regModel t p σ` satisfies `TC.g` with
`θ = 1` (in fact `‖∇ t(s)‖ = σ * ‖s‖ ^ p`, `appendix.tex` line 436). -/
theorem norm_grad_eq_of_isLocalMin_regModel {t : E → ℝ} {p : ℕ} (hp : 1 ≤ p)
    {σ : ℝ} (hσ : 0 ≤ σ) {s g : E} (ht : HasGradientAt t g s)
    (hmin : IsLocalMin (regModel t p σ) s) :
    ‖g‖ = σ * ‖s‖ ^ p := by
  have hm : HasGradientAt (regModel t p σ) (g + (σ * ‖s‖ ^ (p - 1)) • s) s :=
    hasGradientAt_regModel hp σ ht
  have hfderiv : fderiv ℝ (regModel t p σ) s = 0 := hmin.fderiv_eq_zero
  have hgrad0 : g + (σ * ‖s‖ ^ (p - 1)) • s = 0 := by
    have hgrad := hm.gradient
    rw [gradient, hfderiv, map_zero] at hgrad
    exact hgrad.symm
  have hg : g = -(σ * ‖s‖ ^ (p - 1)) • s := by
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left hgrad0
  rw [hg, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity), mul_assoc,
    ← pow_succ, Nat.sub_add_cancel hp]

/-- Any exact local minimizer of `regModel t p σ` satisfies `SatisfiesGenNormTC g θ σ p s`
for every `θ ≥ 1` (`appendix.tex` line 436). -/
theorem satisfiesGenNormTC_of_isLocalMin_regModel {t : E → ℝ} {p : ℕ}
    (hp : 1 ≤ p) {σ θ : ℝ} (hσ : 0 ≤ σ) (hθ : 1 ≤ θ) {s g : E} (ht : HasGradientAt t g s)
    (hmin : IsLocalMin (regModel t p σ) s) :
    SatisfiesGenNormTC g θ σ p s := by
  rw [satisfiesGenNormTC_iff, norm_grad_eq_of_isLocalMin_regModel hp hσ ht hmin]
  have hnonneg : 0 ≤ σ * ‖s‖ ^ p := by positivity
  nlinarith

end TCTheory

end TerminationConditions

section Sigma0AndOverestimation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Taylor-based initial regularization parameter (Eq. (3)):
`max ((p + 1) * |f (x₀ + y) - t^p_{x₀}(y)| / ‖y‖ ^ (p + 1)) σ_min`. -/
noncomputable def sigma0Taylor (f : E → ℝ) (p : ℕ) (x₀ y : E) (σMin : ℝ) : ℝ :=
  max (((p + 1 : ℕ) : ℝ) * |f (x₀ + y) - taylorExpansion f p x₀ y| / ‖y‖ ^ (p + 1)) σMin

lemma sigma0Taylor_def (f : E → ℝ) (p : ℕ) (x₀ y : E) (σMin : ℝ) :
    sigma0Taylor f p x₀ y σMin =
      max (((p + 1 : ℕ) : ℝ) * |f (x₀ + y) - taylorExpansion f p x₀ y| / ‖y‖ ^ (p + 1)) σMin := by
  rw [sigma0Taylor]

lemma sigma0Taylor_ge_min (f : E → ℝ) (p : ℕ) (x₀ y : E) (σMin : ℝ) :
    σMin ≤ sigma0Taylor f p x₀ y σMin := by
  rw [sigma0Taylor_def]
  exact le_max_right _ _

/-- Lipschitz upper bound on `sigma0Taylor` (`ARp.tex` line 278): when `1 ≤ p`, `f` is `C^p` with
`L_p`-Lipschitz `p`-th directional derivative, and `y ≠ 0`, then
`sigma0Taylor f p x₀ y σMin ≤ max (L_p / p!) σMin`. In particular, either `sigma0Taylor = σMin`
or `sigma0Taylor ≤ L_p / p!`. -/
theorem sigma0Taylor_le_of_hasLipschitzIteratedDeriv {f : E → ℝ} {p : ℕ} (hp : 1 ≤ p)
    {L_p : ℝ} (hcd : ContDiff ℝ p f) (hg : Optimization.HasLipschitzIteratedDeriv f p L_p)
    (x₀ : E) {y : E} (hy : y ≠ 0) (σMin : ℝ) :
    sigma0Taylor f p x₀ y σMin ≤ max (L_p / (p.factorial : ℝ)) σMin := by
  rw [sigma0Taylor_def]
  refine max_le_max_right σMin ?_
  have hrem := hg.abs_sub_highOrderTaylorPoly_le hp hcd x₀ (x₀ + y)
  have hy_pos : 0 < ‖y‖ ^ (p + 1) := pow_pos (norm_pos_iff.mpr hy) (p + 1)
  rw [taylorExpansion_def]
  have hrem' : |f (x₀ + y) - Optimization.highOrderTaylorPoly f p x₀ (x₀ + y)| ≤
      (L_p / ((p + 1).factorial : ℝ)) * ‖y‖ ^ (p + 1) := by
    simpa [add_sub_cancel_left] using hrem
  rw [div_le_iff₀ hy_pos]
  calc
    ((p + 1 : ℕ) : ℝ) * |f (x₀ + y) - Optimization.highOrderTaylorPoly f p x₀ (x₀ + y)|
        ≤ ((p + 1 : ℕ) : ℝ) * ((L_p / ((p + 1).factorial : ℝ)) * ‖y‖ ^ (p + 1)) := by
          gcongr
    _ = (L_p / (p.factorial : ℝ)) * ‖y‖ ^ (p + 1) := by
          rw [Nat.factorial_succ]
          push_cast
          have hp1 : ((p : ℝ) + 1) ≠ 0 := by positivity
          have hfac : (p.factorial : ℝ) ≠ 0 := by positivity
          field_simp [hp1, hfac]

/-- Global model overestimation (Remark 4.13, `ARp.tex` line 1054): when `1 ≤ p`, `f` is
`C^p` with `L_p`-Lipschitz `p`-th derivative, and `σ ≥ ((p + 1) / p!) * L_p` (in fact `L_p / p!`
already suffices), `arpModel f p x σ s ≥ f (x + s)` for every `s : E`. -/
theorem objective_le_arpModel_of_lipschitz {f : E → ℝ} {p : ℕ} (hp : 1 ≤ p) {L_p σ : ℝ}
    (hcd : ContDiff ℝ p f) (hg : Optimization.HasLipschitzIteratedDeriv f p L_p)
    (hσ : ((p + 1 : ℕ) : ℝ) / (p.factorial : ℝ) * L_p ≤ σ) (x s : E) :
    f (x + s) ≤ arpModel f p x σ s := by
  have hrem := hg.le_highOrderTaylorPoly_add hp hcd x (x + s)
  have hrem' : f (x + s) ≤ taylorExpansion f p x s +
      (L_p / ((p + 1).factorial : ℝ)) * ‖s‖ ^ (p + 1) := by
    simpa [taylorExpansion_def, add_sub_cancel_left] using hrem
  have hL : 0 ≤ L_p := hg.nonneg
  have h1 : L_p / (p.factorial : ℝ) ≤ ((p + 1 : ℕ) : ℝ) / (p.factorial : ℝ) * L_p := by
    have hp1 : (1 : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ p + 1)
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
    nlinarith
  have hcoeff : L_p / ((p + 1).factorial : ℝ) ≤ σ / ((p + 1 : ℕ) : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, ← div_div]
    have h1' : L_p / (p.factorial : ℝ) ≤ σ := h1.trans hσ
    have hdiv : (L_p / (p.factorial : ℝ)) / ((p + 1 : ℕ) : ℝ) ≤
        σ / ((p + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right h1' (by positivity)
    rwa [div_div, mul_comm (p.factorial : ℝ) ((p + 1 : ℕ) : ℝ), ← div_div] at hdiv
  rw [arpModel_def, regModel_def]
  have hpow : 0 ≤ ‖s‖ ^ (p + 1) := pow_nonneg (norm_nonneg s) (p + 1)
  nlinarith [mul_le_mul_of_nonneg_right hcoeff hpow]

end Sigma0AndOverestimation

section Example41

/-- The cubic Taylor polynomial `t(s) = s^3 + s^2 - s` from Example 4.1
(`ARp.tex` lines 650–655). -/
def exAr3CubicPoly (s : ℝ) : ℝ :=
  s ^ 3 + s ^ 2 - s

lemma exAr3CubicPoly_def (s : ℝ) : exAr3CubicPoly s = s ^ 3 + s ^ 2 - s := by
  rw [exAr3CubicPoly]

lemma hasDerivAt_exAr3CubicPoly (s : ℝ) :
    HasDerivAt exAr3CubicPoly (3 * s ^ 2 + 2 * s - 1) s := by
  rw [show exAr3CubicPoly = fun u : ℝ ↦ u ^ 3 + u ^ 2 - u from funext exAr3CubicPoly_def]
  have h := ((hasDerivAt_pow 3 s).add (hasDerivAt_pow 2 s)).sub (hasDerivAt_id s)
  convert h using 1
  · rfl
  · norm_num

/-- At `s = 0`, `t'(0) = -1 < 0`, so every `s > 0` is a descent direction for `exAr3CubicPoly`. -/
theorem exAr3CubicPoly_descent_pos {s : ℝ} (hs : 0 < s) :
    deriv exAr3CubicPoly 0 * s < 0 := by
  rw [(hasDerivAt_exAr3CubicPoly 0).deriv]
  linarith

/-- On `s ≥ 0`, `exAr3CubicPoly` attains its minimum at `s = 1 / 3` with value `-5 / 27`. -/
theorem exAr3CubicPoly_isMinOn_nonneg :
    IsMinOn exAr3CubicPoly (Set.Ici 0) (1 / 3) ∧ exAr3CubicPoly (1 / 3) = -5 / 27 := by
  refine ⟨fun s hs ↦ ?_, by rw [exAr3CubicPoly_def]; norm_num⟩
  simp only [Set.mem_Ici] at hs
  change exAr3CubicPoly (1 / 3) ≤ exAr3CubicPoly s
  rw [exAr3CubicPoly_def, exAr3CubicPoly_def]
  have hid : s ^ 3 + s ^ 2 - s - (-5 / 27 : ℝ) = (s - 1 / 3) ^ 2 * (s + 5 / 3) := by ring
  nlinarith [sq_nonneg (s - 1 / 3), show 0 ≤ s + 5 / 3 by linarith]

/-- For sufficiently small `σ` (`0 < σ < 49 / 108`), `regModel exAr3CubicPoly 3 σ` attains a
global minimum on `ℝ`, and every global minimizer `sMin` is negative (`sMin < 0`) and not a
descent direction (`deriv exAr3CubicPoly 0 * sMin > 0`). -/
theorem exAr3NotDescent_globalMin_lt_zero {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 49 / 108) :
    (∃ sMin : ℝ, IsMinOn (regModel exAr3CubicPoly 3 σ) Set.univ sMin) ∧
      ∀ sMin : ℝ, IsMinOn (regModel exAr3CubicPoly 3 σ) Set.univ sMin →
        sMin < 0 ∧ 0 < deriv exAr3CubicPoly 0 * sMin := by
  have hneg2 : regModel exAr3CubicPoly 3 σ (-2) < -5 / 27 := by
    rw [regModel_def, exAr3CubicPoly_def]
    norm_num
    linarith
  have hge_nonneg : ∀ s : ℝ, 0 ≤ s → -5 / 27 ≤ regModel exAr3CubicPoly 3 σ s := fun s hs ↦ by
    have hmin : exAr3CubicPoly (1 / 3) ≤ exAr3CubicPoly s := exAr3CubicPoly_isMinOn_nonneg.1 hs
    rw [exAr3CubicPoly_isMinOn_nonneg.2] at hmin
    rw [regModel_def]
    have hreg : 0 ≤ σ / ((3 + 1 : ℕ) : ℝ) * ‖s‖ ^ (3 + 1) := by positivity
    linarith
  have hex : ∃ sMin : ℝ, IsMinOn (regModel exAr3CubicPoly 3 σ) Set.univ sMin := by
    let m := regModel exAr3CubicPoly 3 σ
    have hcont : Continuous m := by
      unfold m regModel exAr3CubicPoly
      fun_prop
    have hcoerc : Tendsto m (Filter.cocompact ℝ) atTop := by
      rw [tendsto_atTop]
      intro B
      let R : ℝ := max 1 ((8 * |B| + 24) / σ + 1)
      rw [Filter.eventually_iff_exists_mem]
      refine ⟨(Set.Icc (-R) R)ᶜ, isCompact_Icc.compl_mem_cocompact, fun s hs ↦ ?_⟩
      have hgt : R < |s| := by
        simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hs
        rcases hs with h | h <;> simp only [lt_abs]
        · right; linarith
        · left; exact h
      have hs1 : 1 ≤ |s| := le_trans (le_max_left _ _) hgt.le
      have h2 : |s| ≤ |s| ^ 2 := by nlinarith
      have h3 : |s| ^ 2 ≤ |s| ^ 3 := by nlinarith [abs_nonneg s]
      have h4 : |s| ^ 3 ≤ |s| ^ 4 := by nlinarith [abs_nonneg s, sq_nonneg |s|]
      have h1 : |s| ≤ |s| ^ 4 := h2.trans (h3.trans h4)
      have ht : -3 * |s| ^ 3 ≤ exAr3CubicPoly s := by
        rw [exAr3CubicPoly_def]
        have ha : -|s| ^ 3 ≤ s ^ 3 := by
          have := neg_abs_le (s ^ 3); simpa [abs_pow] using this
        have hb : 0 ≤ s ^ 2 := sq_nonneg s
        have hc : |s| ≤ |s| ^ 3 := h2.trans h3
        linarith [le_abs_self s]
      have hm_low : (σ / 4) * |s| ^ 4 - 3 * |s| ^ 3 ≤ m s := by
        simp only [m, regModel_def, Real.norm_eq_abs]
        norm_num
        linarith
      have hR_prod : 8 * |B| + 24 < σ * |s| := by
        have hlt : (8 * |B| + 24) / σ < |s| :=
          lt_of_le_of_lt (le_trans (by linarith) (le_max_right (1 : ℝ) _)) hgt
        exact (div_lt_iff₀ hσ0).mp hlt |>.trans_eq (mul_comm _ _)
      have hgap : 3 ≤ (σ / 8) * |s| := by linarith [abs_nonneg B]
      have hmul : (σ / 8) * |s| ^ 4 ≤ (σ / 4) * |s| ^ 4 - 3 * |s| ^ 3 := by
        have : 3 * |s| ^ 3 ≤ (σ / 8) * |s| * |s| ^ 3 :=
          mul_le_mul_of_nonneg_right hgap (pow_nonneg (abs_nonneg s) 3)
        nlinarith
      have hbound : B ≤ (σ / 8) * |s| ^ 4 := by
        have h1s : |B| ≤ (σ / 8) * |s| := by linarith
        have hle4 : (σ / 8) * |s| ≤ (σ / 8) * |s| ^ 4 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        linarith [le_abs_self B]
      linarith
    obtain ⟨sMin, hsMin⟩ := hcont.exists_forall_le hcoerc
    exact ⟨sMin, fun x _ ↦ hsMin x⟩
  refine ⟨hex, fun sMin hsMin ↦ ?_⟩
  have hlt : regModel exAr3CubicPoly 3 σ sMin < -5 / 27 :=
    lt_of_le_of_lt (hsMin (Set.mem_univ (-2))) hneg2
  have hs_lt : sMin < 0 := by
    by_contra hge
    push Not at hge
    linarith [hge_nonneg sMin hge]
  refine ⟨hs_lt, ?_⟩
  rw [(hasDerivAt_exAr3CubicPoly 0).deriv]
  linarith

end Example41

end Papers.arxiv_2501_00404

end
