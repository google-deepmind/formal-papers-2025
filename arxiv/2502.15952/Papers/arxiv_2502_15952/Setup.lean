module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshay Kumar, Jarvis Haupt, "Towards
   Understanding Gradient Flow Dynamics of Homogeneous Neural Networks Beyond the Origin",
   arXiv:2502.15952 (v1), https://arxiv.org/abs/2502.15952. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.Homogeneous
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Problem Setup, KKT Conditions, Euler Calculus, and Origin Criticality

Formalization of Section 2 (`sec_ps`), Euler properties (`euler_thm`, `second_kkt`), loss
regularity (`ass_loss`), and origin criticality (`0_crit_lemma`) from Kumar & Haupt,
`arXiv:2502.15952v3`.

## Main declarations

* `trainingLoss`, `trainingLossGrad`, `neuralCorrelation`: empirical loss $\mathcal{L}$, its
  gradient $\nabla \mathcal{L}$, and the neural correlation function $\mathcal{N}$.
* `IsPosHomogNetwork`, `IsSmoothConvexLoss`: network and loss assumptions (`homo_assumption`,
  `ass_loss`).
* `unitSphereProgram`, `ncfProgram`, `IsFirstOrderKKT`, `IsSecondOrderKKT`,
  `isFirstOrderKKT_iff_isKKTPoint`: constrained NCF KKT conditions on
  `Optimization.NonlinearProgram`.
* `euler_gradient_smul`, `euler_inner_gradient_self`, `euler_hessian_self`,
  `secondOrderKKT_gradient_eq`, `secondOrderKKT_hessian_orth_le`,
  `secondOrderKKT_hessian_quad_le`, `secondOrderKKT_norm_hessian_eq_of_nonneg`: Euler's theorem
  and second-order KKT spectral properties (`euler_thm`, `second_kkt`).
* `gradient_trainingLoss_zero_eq_zero`, `inner_neg_trainingLossGrad_le`: origin criticality
  (`0_crit_lemma`) and the fundamental convex radial dissipation bound.

## Source correspondence

* `sample.tex`:
  - Eq. `\label{loss_fn}`, `\label{ncf_gn_const}`.
  - Assump. `\label{homo_assumption}` (`IsPosHomogNetwork`), Assump. `\label{ass_loss}`
    (`IsSmoothConvexLoss`).
  - Lem. `\label{0_crit_lemma}`: `gradient_trainingLoss_zero_eq_zero`.
  - Lem. `\label{euler_thm}`: `euler_gradient_smul`, `euler_inner_gradient_self`,
    `euler_hessian_self`.
  - Lem. `\label{second_kkt}`: `secondOrderKKT_gradient_eq`, `secondOrderKKT_hessian_orth_le`,
    `secondOrderKKT_hessian_quad_le`, `secondOrderKKT_norm_hessian_eq_of_nonneg`.

## Formalization Notes

* Eq. `\label{kkt_op_norm}` of Lemma `\label{second_kkt}` claims
  `‖∇² N(w_*)‖_op ≤ L(L - 1) N(w_*)` without constraining negative tangential eigenvalues of
  `∇² N(w_*)`. `secondOrderKKT_hessian_quad_le` holds unconditionally as an upper bound on
  quadratic forms, and `secondOrderKKT_norm_hessian_eq_of_nonneg` holds under a lower spectral
  bound on `w_*^⊥`.
* Lemma `\label{euler_thm}` item 1 writes `F(x)` for `\nabla F(x)`; `euler_gradient_smul` states
  the homogeneous gradient identity cleanly.
-/

@[expose] public section

namespace Papers.arxiv_2502_15952

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Gradient InnerProductSpace NNReal Topology

/-! ### 1. Core Definitions: Loss, Gradient, and Neural Correlation Function -/

section CoreDefs

variable {d k n : ℕ}

/-- Empirical training loss $\mathcal{L}(w) = \sum_{i=1}^n \ell(\mathcal{H}(x_i; w), y_i)$. -/
noncomputable def trainingLoss
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ)
    (w : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ∑ i : Fin n, ℓ (H (x i) w) (y i)

theorem trainingLoss_def
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ) :
    trainingLoss H x y ℓ = fun w ↦ ∑ i : Fin n, ℓ (H (x i) w) (y i) := rfl

@[simp, grind =]
theorem trainingLoss_apply
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ)
    (w : EuclideanSpace ℝ (Fin k)) :
    trainingLoss H x y ℓ w = ∑ i : Fin n, ℓ (H (x i) w) (y i) := rfl

/-- Explicit gradient formula
$\sum_{i=1}^n \ell'(\mathcal{H}(x_i; w), y_i) \nabla \mathcal{H}(x_i; w)$ of the training
loss. -/
noncomputable def trainingLossGrad
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ)
    (w : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  ∑ i : Fin n, deriv (fun u ↦ ℓ u (y i)) (H (x i) w) • ∇ (H (x i)) w

theorem trainingLossGrad_def
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ) :
    trainingLossGrad H x y ℓ = fun w ↦
      ∑ i : Fin n, deriv (fun u ↦ ℓ u (y i)) (H (x i) w) • ∇ (H (x i)) w := rfl

@[simp, grind =]
theorem trainingLossGrad_apply
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ)
    (w : EuclideanSpace ℝ (Fin k)) :
    trainingLossGrad H x y ℓ w =
      ∑ i : Fin n, deriv (fun u ↦ ℓ u (y i)) (H (x i) w) • ∇ (H (x i)) w := rfl

/-- Neural Correlation Function (NCF)
$\mathcal{N}(u) = \sum_{i=1}^n (-\ell'(0, y_i)) \mathcal{H}(x_i; u)$. -/
noncomputable def neuralCorrelation
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ∑ i : Fin n, (-deriv (fun p ↦ ℓ p (y i)) 0) * H (x i) u

theorem neuralCorrelation_def
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ) :
    neuralCorrelation H x y ℓ = fun u ↦
      ∑ i : Fin n, (-deriv (fun p ↦ ℓ p (y i)) 0) * H (x i) u := rfl

@[simp, grind =]
theorem neuralCorrelation_apply
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin k)) :
    neuralCorrelation H x y ℓ u =
      ∑ i : Fin n, (-deriv (fun p ↦ ℓ p (y i)) 0) * H (x i) u := rfl

end CoreDefs

/-! ### 2. Structural Assumptions: Homogeneous Networks & Smooth Convex Losses -/

section Assumptions

/-- Assumption on the neural network architecture: $\mathcal{H}(x; \cdot)$ is positively
$L$-homogeneous ($L \ge 2$), Fréchet differentiable everywhere, and has locally Lipschitz
gradient. -/
class IsPosHomogNetwork {d k : ℕ}
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ) (L : ℝ) : Prop where
  deg_ge_two : 2 ≤ L
  posHomog : ∀ x, IsPositivelyHomogeneous L (H x)
  differentiable : ∀ x, Differentiable ℝ (H x)
  locallyLipschitz_grad : ∀ x, LocallyLipschitz (fun w ↦ ∇ (H x) w)

/-- Assumption on the loss function along the finite training targets `y`: each
$u \mapsto \ell(u, y_i)$ is $C^1$ with $K$-Lipschitz monotone derivative (equivalent to
convexity and $|\ell''| \le K$ when $C^2$). -/
class IsSmoothConvexLoss {n : ℕ} (ℓ : ℝ → ℝ → ℝ) (y : Fin n → ℝ) : Prop where
  contDiff_one : ∀ i, ContDiff ℝ 1 (fun u ↦ ℓ u (y i))
  smooth_lip : ∃ K > (0 : ℝ), ∀ (i : Fin n) (p q : ℝ),
    |deriv (fun u ↦ ℓ u (y i)) p - deriv (fun u ↦ ℓ u (y i)) q| ≤ K * |p - q|
  monotone_deriv : ∀ (i : Fin n) (p q : ℝ),
    0 ≤ (deriv (fun u ↦ ℓ u (y i)) p - deriv (fun u ↦ ℓ u (y i)) q) * (p - q)

/-- Construct `IsSmoothConvexLoss` from a $C^2$ loss with $|\ell''(p, y_i)| \le K$ and
convexity in the prediction argument. -/
theorem IsSmoothConvexLoss.of_contDiff_two {n : ℕ} {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ} {K : ℝ}
    (hK : 0 < K) (hcd : ∀ i, ContDiff ℝ 2 (fun u ↦ ℓ u (y i)))
    (hsec : ∀ (i : Fin n) (p : ℝ), |deriv (deriv (fun u ↦ ℓ u (y i))) p| ≤ K)
    (hconv : ∀ (i : Fin n) (p q : ℝ),
      0 ≤ (deriv (fun u ↦ ℓ u (y i)) p - deriv (fun u ↦ ℓ u (y i)) q) * (p - q)) :
    IsSmoothConvexLoss ℓ y where
  contDiff_one i := (hcd i).of_le (by norm_num)
  smooth_lip := by
    refine ⟨K, hK, fun i p q ↦ ?_⟩
    wlog hpq : p ≤ q
    · rw [abs_sub_comm (deriv (fun u ↦ ℓ u (y i)) p), abs_sub_comm p q]
      exact this hK hcd hsec hconv i q p (le_of_not_ge hpq)
    have hdiff1 : Differentiable ℝ (deriv fun u ↦ ℓ u (y i)) :=
      ((hcd i).of_le le_rfl |>.deriv' (n := (1 : ℕ))).differentiable one_ne_zero
    simpa only [Real.norm_eq_abs] using
      (convex_Icc p q).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun z _ ↦ (hdiff1 z).hasDerivAt.hasDerivWithinAt)
        (fun z _ ↦ by simpa only [Real.norm_eq_abs] using hsec i z)
        ⟨hpq, le_rfl⟩ ⟨le_rfl, hpq⟩
  monotone_deriv := hconv

theorem IsSmoothConvexLoss.lipschitzConst_pos {n : ℕ} {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y) :
    0 < Classical.choose hℓ.smooth_lip :=
  (Classical.choose_spec hℓ.smooth_lip).1

/-- Pointwise convexity inequality $\ell(q, y_i) + \ell'(q, y_i)(p - q) \le \ell(p, y_i)$ for
`IsSmoothConvexLoss`. -/
theorem IsSmoothConvexLoss.le_sub_deriv_mul {n : ℕ} {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y) (i : Fin n) (p q : ℝ) :
    ℓ q (y i) + deriv (fun u ↦ ℓ u (y i)) q * (p - q) ≤ ℓ p (y i) := by
  let g : ℝ → ℝ := fun u ↦ ℓ u (y i)
  have hg : Differentiable ℝ g := (hℓ.contDiff_one i).differentiable one_ne_zero
  rcases lt_trichotomy p q with hlt | rfl | hlt
  · let k : ℝ → ℝ := fun t ↦ g (q - t) - g q + deriv g q * t
    have hkcont : ContinuousOn k (Icc 0 (q - p)) :=
      (((hg.continuous.comp (continuous_const.sub continuous_id)).sub continuous_const).add
        (continuous_const.mul continuous_id)).continuousOn
    have hkd : ∀ s ∈ Ico 0 (q - p),
        HasDerivWithinAt k (-deriv g (q - s) + deriv g q) (Ici s) s := fun s _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ g (q - t)) (deriv g (q - s) * (-1)) s := by
        simpa only [Function.comp_def] using
          (hg (q - s)).hasDerivAt.comp s ((hasDerivAt_id' s).const_sub q)
      have h2 : HasDerivAt (fun t : ℝ ↦ deriv g q * t) (deriv g q * 1) s :=
        (hasDerivAt_id' s).const_mul (deriv g q)
      have h12 : HasDerivAt k (-deriv g (q - s) + deriv g q) s := by
        convert (h1.sub_const (g q)).add h2 using 1; ring
      exact h12.hasDerivWithinAt
    have hzero := image_le_of_deriv_right_le_deriv_boundary (f := fun _ ↦ (0 : ℝ))
      (f' := fun _ ↦ 0) continuousOn_const (fun _ _ ↦ (hasDerivWithinAt_const _ _ _))
      (by simp [k]) hkcont hkd fun s hs ↦ by
        rcases eq_or_lt_of_le hs.1 with rfl | hs0
        · simp
        · have hmono := hℓ.monotone_deriv i q (q - s)
          rw [show q - (q - s) = s by ring] at hmono
          nlinarith
    have hkp := hzero ⟨sub_nonneg.mpr hlt.le, le_rfl⟩
    simp only [k, sub_sub_cancel] at hkp
    linarith
  · simp
  · let f : ℝ → ℝ := fun t ↦ g q + deriv g q * (t - q)
    have hfcont : ContinuousOn f (Icc q p) :=
      (continuous_const.add
        (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
    have hfd : ∀ s ∈ Ico q p, HasDerivWithinAt f (deriv g q) (Ici s) s := fun s _ ↦ by
      have h := (((hasDerivAt_id' s).sub_const q).const_mul (deriv g q)).const_add (g q)
      simpa only [f, mul_one] using h.hasDerivWithinAt
    have hle := image_le_of_deriv_right_le_deriv_boundary hfcont hfd
      (by simp [f]) hg.continuous.continuousOn
      (fun s _ ↦ (hg s).hasDerivAt.hasDerivWithinAt) fun s hs ↦ by
        rcases eq_or_lt_of_le hs.1 with rfl | hsq
        · simp
        · have hmono := hℓ.monotone_deriv i s q
          have hsq' : 0 < s - q := sub_pos.mpr hsq
          nlinarith
    exact hle ⟨hlt.le, le_rfl⟩

end Assumptions

/-! ### 3. Euler's Homogeneous Function Theorem & Hessian Calculus -/

section EulerCalculus

/-- For `L > 0` and degree-`L` positively homogeneous `F`, `F 0 = 0`. -/
theorem zero_value_of_isPosHomog {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {F : E → ℝ} {L : ℝ} (hL : 0 < L)
    (hF : IsPositivelyHomogeneous L F) : F 0 = 0 := by
  have hhalf : F 0 = (2 : ℝ) ^ (-L) * F 0 := by
    have h := hF zero_lt_two (0 : E)
    rw [smul_zero] at h
    calc F 0 = (2 : ℝ) ^ (-L) * ((2 : ℝ) ^ L * F 0) := by
          rw [← mul_assoc, Real.rpow_neg zero_le_two, inv_mul_cancel₀ (by positivity), one_mul]
      _ = (2 : ℝ) ^ (-L) * F 0 := by rw [← h]
  have hneq : (2 : ℝ) ^ (-L) ≠ 1 := by
    rw [Real.rpow_neg zero_le_two]
    exact ne_of_lt (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two hL))
  have hm : ((2 : ℝ) ^ (-L) - 1) * F 0 = 0 := by linarith
  exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hneq)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Euler's theorem (gradient scaling, `euler_thm` item 1)**: for a differentiable degree-$L$
positively homogeneous function $F : E \to \mathbb{R}$ ($L > 1$ or $c > 0$), $\nabla F(c x) =
c^{L - 1} \nabla F(x)$ for $c > 0$. -/
theorem euler_gradient_smul {F : E → ℝ} {L : ℝ} (hF : IsPositivelyHomogeneous L F)
    {c : ℝ} (hc : 0 < c) (x : E) :
    ∇ F (c • x) = c ^ (L - 1) • ∇ F x :=
  hF.gradient_smul hc x

/-- For `1 < L` and degree-`L` positively homogeneous `F`, `∇ F 0 = 0`. -/
theorem euler_gradient_zero_of_one_lt {F : E → ℝ} {L : ℝ} (hL : 1 < L)
    (hF : IsPositivelyHomogeneous L F) : ∇ F 0 = 0 := by
  have hscale : ∇ F 0 = (2 : ℝ) ^ (L - 1) • ∇ F 0 := by
    simpa [smul_zero] using hF.gradient_smul zero_lt_two (0 : E)
  have h1lt : (1 : ℝ) < (2 : ℝ) ^ (L - 1) := Real.one_lt_rpow one_lt_two (by linarith)
  have hsub : ((2 : ℝ) ^ (L - 1) - 1) • ∇ F 0 = 0 := by
    rw [sub_smul, one_smul]; exact sub_eq_zero.mpr hscale.symm
  exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr h1lt.ne')

/-- Extending `euler_gradient_smul` to all `c ≥ 0` when `1 < L`. -/
theorem euler_gradient_smul_nonneg {F : E → ℝ} {L : ℝ} (hL : 1 < L)
    (hF : IsPositivelyHomogeneous L F) {c : ℝ} (hc : 0 ≤ c) (x : E) :
    ∇ F (c • x) = c ^ (L - 1) • ∇ F x := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · simp [Real.zero_rpow (by linarith : L - 1 ≠ 0), euler_gradient_zero_of_one_lt hL hF]
  · exact hF.gradient_smul hpos x

/-- **Euler's theorem (`euler_thm` item 2)**: `⟪x, ∇ F x⟫_ℝ = L * F x`. -/
theorem euler_inner_gradient_self {F : E → ℝ} {L : ℝ} (hF : IsPositivelyHomogeneous L F)
    {x : E} (hd : DifferentiableAt ℝ F x) : ⟪x, ∇ F x⟫_ℝ = L * F x := by
  rw [real_inner_comm]
  exact hF.inner_gradient_self hd

/-- Positive homogeneity of degree `L - 1` of the gradient `w ↦ ∇ F w` (`t > 0`). -/
theorem euler_gradient_isPosHomog {F : E → ℝ} {L : ℝ} (hF : IsPositivelyHomogeneous L F)
    {t : ℝ} (ht : 0 < t) (x : E) : ∇ F (t • x) = t ^ (L - 1) • ∇ F x :=
  hF.gradient_smul ht x

/-- Second-order Euler identity: for degree-`L` positively homogeneous `F` which is $C^2$ at `x`,
`fderiv ℝ (∇ F) x x = (L - 1) • ∇ F x`. -/
theorem euler_hessian_self {F : E → ℝ} {L : ℝ} (hF : IsPositivelyHomogeneous L F) {x : E}
    (hcd : ContDiffAt ℝ 2 F x) :
    fderiv ℝ (∇ F) x x = (L - 1) • ∇ F x := by
  have hgrad_diff : DifferentiableAt ℝ (∇ F) x :=
    (hcd.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hgd : HasFDerivAt (∇ F) (fderiv ℝ (∇ F) x) ((1 : ℝ) • x) := by
    simpa only [one_smul] using hgrad_diff.hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ ∇ F (t • x)) (fderiv ℝ (∇ F) x x) 1 := by
    have hray : HasDerivAt (fun t : ℝ ↦ t • x) x 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
    simpa only [Function.comp_def] using hgd.comp_hasDerivAt 1 hray
  have hrhs : HasDerivAt (fun t : ℝ ↦ t ^ (L - 1) • ∇ F x) ((L - 1) • ∇ F x) 1 := by
    have hpow := Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := L - 1) (Or.inl one_ne_zero)
    simpa using hpow.smul_const (∇ F x)
  have heq : (fun t : ℝ ↦ t ^ (L - 1) • ∇ F x) =ᶠ[𝓝 (1 : ℝ)] fun t : ℝ ↦ ∇ F (t • x) := by
    filter_upwards [isOpen_Ioi.mem_nhds zero_lt_one] with t ht
    exact (hF.gradient_smul ht x).symm
  exact hline.unique (hrhs.congr_of_eventuallyEq heq.symm)

/-- Bridge identifying the second Fréchet derivative bilinear form with the Hessian inner
product: `fderiv ℝ (fderiv ℝ f) x u v = ⟪fderiv ℝ (∇ f) x u, v⟫_ℝ`. -/
theorem fderiv_two_eq_inner_fderiv_gradient {f : E → ℝ} {x : E}
    (hdiff : DifferentiableAt ℝ (∇ f) x) (u v : E) :
    fderiv ℝ (fderiv ℝ f) x u v = ⟪fderiv ℝ (∇ f) x u, v⟫_ℝ := by
  let toDualCLM : E →L[ℝ] StrongDual ℝ E :=
    (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
  have hcomp : fderiv ℝ f = toDualCLM ∘ (∇ f) := by
    ext y w; simp [toDualCLM, toDual_gradient]
  have hder : fderiv ℝ (fderiv ℝ f) x = toDualCLM.comp (fderiv ℝ (∇ f) x) := by
    rw [hcomp]
    exact (toDualCLM.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv
  rw [hder, ContinuousLinearMap.comp_apply]
  simp [toDualCLM]

/-- Positive homogeneity of degree `L - 2` of the Hessian operator `fderiv ℝ (∇ F)` at points where
`∇ F` is differentiable. -/
theorem euler_fderiv_gradient_smul {F : E → ℝ} {L : ℝ} (hF : IsPositivelyHomogeneous L F)
    {x : E} (hdiff : DifferentiableAt ℝ (∇ F) x) {t : ℝ} (ht : 0 < t) :
    fderiv ℝ (∇ F) (t • x) = t ^ (L - 2) • fderiv ℝ (∇ F) x := by
  have hlin : HasFDerivAt (fun y : E ↦ t⁻¹ • y)
      ((t⁻¹ : ℝ) • ContinuousLinearMap.id ℝ E) (t • x) :=
    (hasFDerivAt_id (t • x)).const_smul t⁻¹
  have hinv : t⁻¹ • (t • x) = x := inv_smul_smul₀ ht.ne' x
  have hx' : HasFDerivAt (∇ F) (fderiv ℝ (∇ F) x) (t⁻¹ • (t • x)) := by
    rw [hinv]; exact hdiff.hasFDerivAt
  have hcomp : HasFDerivAt (fun y : E ↦ t ^ (L - 1) • ∇ F (t⁻¹ • y))
      (t ^ (L - 1) • ((fderiv ℝ (∇ F) x).comp ((t⁻¹ : ℝ) • ContinuousLinearMap.id ℝ E)))
      (t • x) :=
    (hx'.comp (t • x) hlin).const_smul (t ^ (L - 1))
  have hfun : (fun y : E ↦ t ^ (L - 1) • ∇ F (t⁻¹ • y)) = ∇ F := by
    funext y
    rw [hF.gradient_smul (inv_pos.mpr ht) y, smul_smul,
      ← Real.mul_rpow ht.le (inv_nonneg.mpr ht.le), mul_inv_cancel₀ ht.ne', Real.one_rpow,
      one_smul]
  rw [hfun] at hcomp
  refine hcomp.fderiv.trans ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_smul,
    show L - 2 = (L - 1) - 1 by ring, Real.rpow_sub_one ht.ne']
  ring_nf

end EulerCalculus

/-! ### 4. Constrained NCF KKT Conditions & Spectral Bounds (`second_kkt`) -/

section KKTConditions

variable {d k n : ℕ}

/-- Constrained optimization problem $\max_{\|w\| = 1} f(w)$ formulated as minimization
$\min \{ -f(w) \mid \|w\|^2 - 1 = 0 \}$ on `Optimization.NonlinearProgram`. -/
noncomputable def unitSphereProgram (f : EuclideanSpace ℝ (Fin k) → ℝ) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin k)) Unit Empty where
  obj := fun w ↦ -f w
  eqCon := fun _ w ↦ ‖w‖ ^ 2 - 1
  ineqCon := Empty.elim

theorem unitSphereProgram_obj (f : EuclideanSpace ℝ (Fin k) → ℝ)
    (w : EuclideanSpace ℝ (Fin k)) :
    (unitSphereProgram f).obj w = -f w := rfl

@[simp, grind =]
theorem unitSphereProgram_eqCon (f : EuclideanSpace ℝ (Fin k) → ℝ) (u : Unit)
    (w : EuclideanSpace ℝ (Fin k)) :
    (unitSphereProgram f).eqCon u w = ‖w‖ ^ 2 - 1 := rfl

/-- Constrained NCF maximization problem `max N(u) s.t. ‖u‖² = 1` as a `NonlinearProgram`. -/
noncomputable def ncfProgram
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin k)) Unit Empty :=
  unitSphereProgram (neuralCorrelation H x y ℓ)

theorem ncfProgram_def
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ) :
    ncfProgram H x y ℓ = unitSphereProgram (neuralCorrelation H x y ℓ) := rfl

/-- First-order KKT point on the unit sphere `‖w_*‖ = 1` for $\max f(w)$ s.t. $\|w\|^2 = 1$:
there exists $\lambda_*$ such that $\nabla f(w_*) = 2\lambda_* w_*$. -/
def IsFirstOrderKKT (f : EuclideanSpace ℝ (Fin k) → ℝ)
    (wstar : EuclideanSpace ℝ (Fin k)) : Prop :=
  ‖wstar‖ = 1 ∧ ∃ lam : ℝ, ∇ f wstar = (2 * lam) • wstar

theorem isFirstOrderKKT_def (f : EuclideanSpace ℝ (Fin k) → ℝ)
    (wstar : EuclideanSpace ℝ (Fin k)) :
    IsFirstOrderKKT f wstar = (‖wstar‖ = 1 ∧ ∃ lam : ℝ, ∇ f wstar = (2 * lam) • wstar) := rfl

@[simp, grind =]
theorem isFirstOrderKKT_iff (f : EuclideanSpace ℝ (Fin k) → ℝ)
    (wstar : EuclideanSpace ℝ (Fin k)) :
    IsFirstOrderKKT f wstar ↔ ‖wstar‖ = 1 ∧ ∃ lam : ℝ, ∇ f wstar = (2 * lam) • wstar :=
  Iff.rfl

/-- Bridge connecting `IsFirstOrderKKT` to `Optimization.NonlinearProgram.IsKKTPoint`. -/
theorem isFirstOrderKKT_iff_isKKTPoint {f : EuclideanSpace ℝ (Fin k) → ℝ}
    {wstar : EuclideanSpace ℝ (Fin k)} :
    IsFirstOrderKKT f wstar ↔
      ∃ μ : Unit → ℝ, (unitSphereProgram f).IsKKTPoint wstar μ Empty.elim := by
  have hgrad_norm : ∇ (fun w : EuclideanSpace ℝ (Fin k) ↦ ‖w‖ ^ 2 - 1) wstar =
      (2 : ℝ) • wstar := by
    have hcd : HasGradientAt (fun w : EuclideanSpace ℝ (Fin k) ↦ ‖w‖ ^ 2 - 1)
        ((2 : ℝ) • wstar) wstar := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hsq := (hasGradientAt_iff_hasFDerivAt.mp
        (TauCeti.hasGradientAt_norm_sq_sub (0 : EuclideanSpace ℝ (Fin k)) wstar)).sub_const 1
      simpa only [sub_zero] using hsq
    exact hcd.gradient
  rw [isFirstOrderKKT_iff]
  constructor
  · rintro ⟨hw, lam, hlam⟩
    refine ⟨fun _ ↦ -lam,
      (Optimization.NonlinearProgram.isKKTPoint_iff_gradient _ _ _ _).mpr ?_⟩
    refine ⟨⟨fun _ ↦ by simp [hw], fun j ↦ j.elim⟩, fun j ↦ j.elim, fun j ↦ j.elim, ?_⟩
    simp only [unitSphereProgram, Fintype.sum_unique, Fintype.sum_empty, sub_zero]
    rw [show (fun w : EuclideanSpace ℝ (Fin k) ↦ -f w) = -f from rfl, TauCeti.gradient_neg,
      hgrad_norm, hlam, neg_smul, smul_smul]
    simp only [sub_neg_eq_add, neg_add_eq_zero]
    congr 1; ring
  · rintro ⟨μ, hkkt⟩
    rw [Optimization.NonlinearProgram.isKKTPoint_iff_gradient] at hkkt
    rcases hkkt with ⟨⟨heq, _⟩, _, _, hstat⟩
    have hnorm : ‖wstar‖ = 1 := by
      have h0 := heq ()
      simp only [unitSphereProgram_eqCon, sub_eq_zero] at h0
      exact (sq_eq_one_iff.mp h0).resolve_right (by linarith [norm_nonneg wstar])
    refine ⟨hnorm, -μ (), ?_⟩
    simp only [unitSphereProgram, Fintype.sum_unique, Fintype.sum_empty, sub_zero] at hstat
    rw [show (fun w : EuclideanSpace ℝ (Fin k) ↦ -f w) = -f from rfl, TauCeti.gradient_neg,
      hgrad_norm] at hstat
    have hneg : ∇ f wstar + μ () • ((2 : ℝ) • wstar) = 0 := by
      have hd : (default : Unit) = () := Subsingleton.elim _ _
      rw [hd] at hstat
      calc ∇ f wstar + μ () • ((2 : ℝ) • wstar)
          = -(-∇ f wstar - μ () • ((2 : ℝ) • wstar)) := by abel
        _ = -0 := congr_arg Neg.neg hstat
        _ = 0 := neg_zero
    rw [eq_neg_of_add_eq_zero_left hneg, smul_smul, ← neg_smul]
    congr 1; ring

/-- $\Delta$-second-order KKT point for $\max_{\|w\| = 1} f(w)$ (`sec_ps`): `f` is $C^2$ near
$w_*$, `0 < Δ`, $w_*$ is a first-order KKT point with multiplier $\lambda_*$, and
$2\lambda_* - b^\top \nabla^2 f(w_*) b \ge \Delta$ for every unit vector $b \perp w_*$. -/
def IsSecondOrderKKT (f : EuclideanSpace ℝ (Fin k) → ℝ) (Δ : ℝ)
    (wstar : EuclideanSpace ℝ (Fin k)) : Prop :=
  ContDiffAt ℝ 2 f wstar ∧ 0 < Δ ∧ ∃ lam : ℝ,
    ‖wstar‖ = 1 ∧ ∇ f wstar = (2 * lam) • wstar ∧
      ∀ b : EuclideanSpace ℝ (Fin k), ‖b‖ = 1 → ⟪b, wstar⟫_ℝ = 0 →
        Δ ≤ 2 * lam - fderiv ℝ (fderiv ℝ f) wstar b b

theorem isSecondOrderKKT_def (f : EuclideanSpace ℝ (Fin k) → ℝ) (Δ : ℝ)
    (wstar : EuclideanSpace ℝ (Fin k)) :
    IsSecondOrderKKT f Δ wstar = (ContDiffAt ℝ 2 f wstar ∧ 0 < Δ ∧ ∃ lam : ℝ,
      ‖wstar‖ = 1 ∧ ∇ f wstar = (2 * lam) • wstar ∧
        ∀ b : EuclideanSpace ℝ (Fin k), ‖b‖ = 1 → ⟪b, wstar⟫_ℝ = 0 →
          Δ ≤ 2 * lam - fderiv ℝ (fderiv ℝ f) wstar b b) := rfl

@[simp, grind =]
theorem isSecondOrderKKT_iff (f : EuclideanSpace ℝ (Fin k) → ℝ) (Δ : ℝ)
    (wstar : EuclideanSpace ℝ (Fin k)) :
    IsSecondOrderKKT f Δ wstar ↔ ContDiffAt ℝ 2 f wstar ∧ 0 < Δ ∧ ∃ lam : ℝ,
      ‖wstar‖ = 1 ∧ ∇ f wstar = (2 * lam) • wstar ∧
        ∀ b : EuclideanSpace ℝ (Fin k), ‖b‖ = 1 → ⟪b, wstar⟫_ℝ = 0 →
          Δ ≤ 2 * lam - fderiv ℝ (fderiv ℝ f) wstar b b := Iff.rfl

theorem IsSecondOrderKKT.toFirstOrderKKT {f : EuclideanSpace ℝ (Fin k) → ℝ} {Δ : ℝ}
    {wstar : EuclideanSpace ℝ (Fin k)} (h : IsSecondOrderKKT f Δ wstar) :
    IsFirstOrderKKT f wstar := by
  rcases h with ⟨_, _, lam, hw, hgrad, _⟩
  exact ⟨hw, lam, hgrad⟩

/-- **Lemma `second_kkt`, Part 1**: at a first-order KKT point of a differentiable degree-$L$
positively homogeneous function $f$, $\nabla f(w_*) = L f(w_*) w_*$ (i.e. $2\lambda_* = L f(w_*)$).
-/
theorem secondOrderKKT_gradient_eq {f : EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hf : IsPositivelyHomogeneous L f) {wstar : EuclideanSpace ℝ (Fin k)}
    (hd : DifferentiableAt ℝ f wstar) (hkkt : IsFirstOrderKKT f wstar) :
    ∇ f wstar = (L * f wstar) • wstar := by
  rcases hkkt with ⟨hw, lam, hlam⟩
  have heul := hf.inner_gradient_self hd
  rw [hlam, real_inner_smul_left, real_inner_self_eq_norm_sq, hw, one_pow, mul_one] at heul
  rw [hlam, heul]

/-- **Lemma `second_kkt`, Part 2**: at a $\Delta$-second-order KKT point of a degree-$L$
positively homogeneous function $f$, $L f(w_*) - b^\top \nabla^2 f(w_*) b \ge \Delta$ for every unit
vector $b \perp w_*$. -/
theorem secondOrderKKT_hessian_orth_le {f : EuclideanSpace ℝ (Fin k) → ℝ} {L Δ : ℝ}
    (hf : IsPositivelyHomogeneous L f) {wstar : EuclideanSpace ℝ (Fin k)}
    (hkkt : IsSecondOrderKKT f Δ wstar) {b : EuclideanSpace ℝ (Fin k)}
    (hb : ‖b‖ = 1) (hborth : ⟪b, wstar⟫_ℝ = 0) :
    Δ ≤ L * f wstar - fderiv ℝ (fderiv ℝ f) wstar b b := by
  rcases hkkt with ⟨hcd, _, lam, hw, hgrad, hsec⟩
  have hd : DifferentiableAt ℝ f wstar := hcd.differentiableAt (by norm_num)
  have heul := hf.inner_gradient_self hd
  rw [hgrad, real_inner_smul_left, real_inner_self_eq_norm_sq, hw, one_pow, mul_one] at heul
  linarith [hsec b hb hborth]

/-- **Lemma `second_kkt`, Quadratic-Form Bound (Repaired `kkt_op_norm`)**: at a
$\Delta$-second-order positive KKT point of a degree-$L$ ($L \ge 2$) positively homogeneous function
$f$, the Hessian quadratic form satisfies $v^\top \nabla^2 f(w_*) v \le L(L-1)f(w_*) \|v\|^2$
unconditionally for all $v$. -/
theorem secondOrderKKT_hessian_quad_le {f : EuclideanSpace ℝ (Fin k) → ℝ} {L Δ : ℝ}
    (hL : 2 ≤ L) (hf : IsPositivelyHomogeneous L f) {wstar : EuclideanSpace ℝ (Fin k)}
    (hkkt : IsSecondOrderKKT f Δ wstar) (hfpos : 0 ≤ f wstar) (v : EuclideanSpace ℝ (Fin k)) :
    fderiv ℝ (fderiv ℝ f) wstar v v ≤ L * (L - 1) * f wstar * ‖v‖ ^ 2 := by
  rcases hkkt with ⟨hcd, hΔ, lam, hw, hgrad, hsec⟩
  have hd : DifferentiableAt ℝ f wstar := hcd.differentiableAt (by norm_num)
  have hgrad_diff : DifferentiableAt ℝ (∇ f) wstar :=
    (hcd.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hgrad_eq : ∇ f wstar = (L * f wstar) • wstar :=
    secondOrderKKT_gradient_eq hf hd ⟨hw, lam, hgrad⟩
  have heul2 : fderiv ℝ (∇ f) wstar wstar = (L * (L - 1) * f wstar) • wstar := by
    rw [euler_hessian_self hf hcd, hgrad_eq, smul_smul]; congr 1; ring
  have hsymm : (fderiv ℝ (∇ f) wstar : EuclideanSpace ℝ (Fin k) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin k)).IsSymmetric :=
    TauCeti.isSymmetric_of_hasFDerivAt_gradient
      ((hcd.eventually (by norm_num)).mono fun _ hz ↦ hz.differentiableAt (by norm_num))
      hgrad_diff.hasFDerivAt
  let c : ℝ := ⟪v, wstar⟫_ℝ
  let u : EuclideanSpace ℝ (Fin k) := v - c • wstar
  have hu_orth : ⟪u, wstar⟫_ℝ = 0 := by
    dsimp [u, c]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hw]
    ring
  have hnorm_sq : ‖v‖ ^ 2 = c ^ 2 + ‖u‖ ^ 2 := by
    have hv : v = c • wstar + u := by simp [u]
    rw [hv, norm_add_sq_real, real_inner_smul_left, real_inner_comm, hu_orth, mul_zero,
      mul_zero, add_zero, norm_smul, Real.norm_eq_abs, hw, mul_one, sq_abs]
  have hv_eq : v = c • wstar + u := by simp [u]
  have hbil : fderiv ℝ (fderiv ℝ f) wstar v v =
      c ^ 2 * (L * (L - 1) * f wstar) + fderiv ℝ (fderiv ℝ f) wstar u u := by
    rw [fderiv_two_eq_inner_fderiv_gradient hgrad_diff]
    conv_lhs => rw [hv_eq]
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left]
    have hwu : ⟪fderiv ℝ (∇ f) wstar wstar, u⟫_ℝ = 0 := by
      rw [heul2, real_inner_smul_left, real_inner_comm, hu_orth, mul_zero]
    have huw : ⟪fderiv ℝ (∇ f) wstar u, wstar⟫_ℝ = 0 :=
      (hsymm u wstar).trans ((real_inner_comm _ _).trans hwu)
    have hww : ⟪fderiv ℝ (∇ f) wstar wstar, wstar⟫_ℝ = L * (L - 1) * f wstar := by
      rw [heul2, real_inner_smul_left, real_inner_self_eq_norm_sq, hw, one_pow, mul_one]
    rw [hwu, huw, hww, ← fderiv_two_eq_inner_fderiv_gradient hgrad_diff u u]
    ring
  have hu_le : fderiv ℝ (fderiv ℝ f) wstar u u ≤ L * (L - 1) * f wstar * ‖u‖ ^ 2 := by
    by_cases hu0 : u = 0
    · simp [hu0]
    · have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      let b : EuclideanSpace ℝ (Fin k) := ‖u‖⁻¹ • u
      have hb : ‖b‖ = 1 := by
        dsimp [b]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hun.le),
          inv_mul_cancel₀ hun.ne']
      have hborth : ⟪b, wstar⟫_ℝ = 0 := by
        simp [b, real_inner_smul_left, hu_orth]
      have horth := secondOrderKKT_hessian_orth_le hf ⟨hcd, hΔ, lam, hw, hgrad, hsec⟩ hb hborth
      have hscale : fderiv ℝ (fderiv ℝ f) wstar u u =
          ‖u‖ ^ 2 * fderiv ℝ (fderiv ℝ f) wstar b b := by
        rw [fderiv_two_eq_inner_fderiv_gradient hgrad_diff,
          fderiv_two_eq_inner_fderiv_gradient hgrad_diff]
        have hub : u = ‖u‖ • b := by simp [b, smul_smul, mul_inv_cancel₀ hun.ne']
        conv_lhs => rw [hub]
        rw [map_smul, real_inner_smul_left, real_inner_smul_right]; ring
      have hL1 : L * f wstar ≤ L * (L - 1) * f wstar := by
        calc L * f wstar = L * 1 * f wstar := by ring
          _ ≤ L * (L - 1) * f wstar := by gcongr; linarith
      have hb_le : fderiv ℝ (fderiv ℝ f) wstar b b ≤ L * (L - 1) * f wstar := by linarith
      rw [hscale]
      nlinarith [sq_nonneg ‖u‖]
  rw [hbil, hnorm_sq]
  linarith

/-- Symmetric operator norm bound via the parallelogram identity: if `T : E →L[ℝ] E` is symmetric
and `|⟪T v, v⟫| ≤ M * ‖v‖ ^ 2` for all `v`, then `‖T‖ ≤ M`. -/
theorem norm_symm_clm_le_of_abs_inner_le {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] {T : E' →L[ℝ] E'} (hT : (T : E' →ₗ[ℝ] E').IsSymmetric) {M : ℝ}
    (hM : 0 ≤ M) (hquad : ∀ v : E', |⟪T v, v⟫_ℝ| ≤ M * ‖v‖ ^ 2) : ‖T‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound T hM fun v ↦ ?_
  by_cases hTv : T v = 0
  · rw [hTv, norm_zero]; exact mul_nonneg hM (norm_nonneg v)
  · have hTvn : 0 < ‖T v‖ := norm_pos_iff.mpr hTv
    by_cases hv0 : v = 0
    · simp [hv0]
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let u := ‖v‖⁻¹ • v
      let w := ‖T v‖⁻¹ • T v
      have hu : ‖u‖ = 1 := by
        dsimp [u]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hvn.le),
          inv_mul_cancel₀ hvn.ne']
      have hw : ‖w‖ = 1 := by
        dsimp [w]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hTvn.le),
          inv_mul_cancel₀ hTvn.ne']
      have hpol : 4 * ⟪T u, w⟫_ℝ = ⟪T (u + w), u + w⟫_ℝ - ⟪T (u - w), u - w⟫_ℝ := by
        rw [map_add, map_sub, inner_add_left, inner_add_right, inner_add_right, inner_sub_left,
          inner_sub_right, inner_sub_right,
          show ⟪T w, u⟫_ℝ = ⟪T u, w⟫_ℝ from (hT w u).trans (real_inner_comm _ _)]
        ring
      have hpara : ‖u + w‖ ^ 2 + ‖u - w‖ ^ 2 = 2 * ‖u‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
        rw [norm_add_sq_real, norm_sub_sq_real]; ring
      have h4 : 4 * ⟪T u, w⟫_ℝ ≤ 4 * M := by
        have h1 := (abs_le.mp (hquad (u + w))).2
        have h2 := (abs_le.mp (hquad (u - w))).1
        rw [hpol]
        calc ⟪T (u + w), u + w⟫_ℝ - ⟪T (u - w), u - w⟫_ℝ
            ≤ M * ‖u + w‖ ^ 2 + M * ‖u - w‖ ^ 2 := by linarith
          _ = M * (‖u + w‖ ^ 2 + ‖u - w‖ ^ 2) := by ring
          _ = M * (2 * ‖u‖ ^ 2 + 2 * ‖w‖ ^ 2) := by rw [hpara]
          _ = 4 * M := by rw [hu, hw]; ring
      have huw : ⟪T u, w⟫_ℝ = ‖T v‖ / ‖v‖ := by
        simp only [u, w, map_smul, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq]
        field_simp [hTvn.ne', hvn.ne']
      rw [huw] at h4
      have hdiv : ‖T v‖ / ‖v‖ ≤ M := by linarith
      exact (div_le_iff₀ hvn).mp hdiv

/-- **Lemma `second_kkt`, Repaired Spectral Norm Identity**: when tangential Hessian eigenvalues
also satisfy the lower bound `-(L * (L - 1) * f w_*) ≤ b^T ∇² f(w_*) b` for unit `b ⊥ w_*`, the
operator norm equals `‖∇² f(w_*)‖_op = L * (L - 1) * f w_*`. -/
theorem secondOrderKKT_norm_hessian_eq_of_nonneg {f : EuclideanSpace ℝ (Fin k) → ℝ} {L Δ : ℝ}
    (hL : 2 ≤ L) (hf : IsPositivelyHomogeneous L f) {wstar : EuclideanSpace ℝ (Fin k)}
    (hkkt : IsSecondOrderKKT f Δ wstar) (hfpos : 0 ≤ f wstar)
    (hlow : ∀ b : EuclideanSpace ℝ (Fin k), ‖b‖ = 1 → ⟪b, wstar⟫_ℝ = 0 →
      -(L * (L - 1) * f wstar) ≤ fderiv ℝ (fderiv ℝ f) wstar b b) :
    ‖fderiv ℝ (∇ f) wstar‖ = L * (L - 1) * f wstar := by
  have hcd : ContDiffAt ℝ 2 f wstar := hkkt.1
  have hgrad_diff : DifferentiableAt ℝ (∇ f) wstar :=
    (hcd.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd : DifferentiableAt ℝ f wstar := hcd.differentiableAt (by norm_num)
  have heul2 : fderiv ℝ (∇ f) wstar wstar = (L * (L - 1) * f wstar) • wstar := by
    rw [euler_hessian_self hf hcd, secondOrderKKT_gradient_eq hf hd hkkt.toFirstOrderKKT,
      smul_smul]
    congr 1; ring
  have hsymm : (fderiv ℝ (∇ f) wstar : EuclideanSpace ℝ (Fin k) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin k)).IsSymmetric :=
    TauCeti.isSymmetric_of_hasFDerivAt_gradient
      ((hcd.eventually (by norm_num)).mono fun _ hz ↦ hz.differentiableAt (by norm_num))
      hgrad_diff.hasFDerivAt
  have hM : 0 ≤ L * (L - 1) * f wstar := by
    have : 0 ≤ L - 1 := by linarith
    have : 0 ≤ L := by linarith
    positivity
  have hle : ‖fderiv ℝ (∇ f) wstar‖ ≤ L * (L - 1) * f wstar := by
    refine norm_symm_clm_le_of_abs_inner_le hsymm hM fun v ↦ ?_
    rw [← fderiv_two_eq_inner_fderiv_gradient hgrad_diff v v, abs_le]
    refine ⟨?_, secondOrderKKT_hessian_quad_le hL hf hkkt hfpos v⟩
    let c : ℝ := ⟪v, wstar⟫_ℝ
    let u : EuclideanSpace ℝ (Fin k) := v - c • wstar
    have hw : ‖wstar‖ = 1 := hkkt.toFirstOrderKKT.1
    have hu_orth : ⟪u, wstar⟫_ℝ = 0 := by
      dsimp [u, c]
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hw]
      ring
    have hnorm_sq : ‖v‖ ^ 2 = c ^ 2 + ‖u‖ ^ 2 := by
      have hv : v = c • wstar + u := by simp [u]
      rw [hv, norm_add_sq_real, real_inner_smul_left, real_inner_comm, hu_orth, mul_zero,
        mul_zero, add_zero, norm_smul, Real.norm_eq_abs, hw, mul_one, sq_abs]
    have hbil : fderiv ℝ (fderiv ℝ f) wstar v v =
        c ^ 2 * (L * (L - 1) * f wstar) + fderiv ℝ (fderiv ℝ f) wstar u u := by
      rw [fderiv_two_eq_inner_fderiv_gradient hgrad_diff]
      conv_lhs => rw [show v = c • wstar + u by simp [u]]
      rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left]
      have hwu : ⟪fderiv ℝ (∇ f) wstar wstar, u⟫_ℝ = 0 := by
        rw [heul2, real_inner_smul_left, real_inner_comm, hu_orth, mul_zero]
      have huw : ⟪fderiv ℝ (∇ f) wstar u, wstar⟫_ℝ = 0 :=
        (hsymm u wstar).trans ((real_inner_comm _ _).trans hwu)
      have hww : ⟪fderiv ℝ (∇ f) wstar wstar, wstar⟫_ℝ = L * (L - 1) * f wstar := by
        rw [heul2, real_inner_smul_left, real_inner_self_eq_norm_sq, hw, one_pow, mul_one]
      rw [hwu, huw, hww, ← fderiv_two_eq_inner_fderiv_gradient hgrad_diff u u]
      ring
    have hu_ge : -(L * (L - 1) * f wstar) * ‖u‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ f) wstar u u := by
      by_cases hu0 : u = 0
      · simp [hu0]
      · have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu0
        let b : EuclideanSpace ℝ (Fin k) := ‖u‖⁻¹ • u
        have hb : ‖b‖ = 1 := by
          dsimp [b]
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hun.le),
            inv_mul_cancel₀ hun.ne']
        have hborth : ⟪b, wstar⟫_ℝ = 0 := by simp [b, real_inner_smul_left, hu_orth]
        have hscale : fderiv ℝ (fderiv ℝ f) wstar u u =
            ‖u‖ ^ 2 * fderiv ℝ (fderiv ℝ f) wstar b b := by
          rw [fderiv_two_eq_inner_fderiv_gradient hgrad_diff,
            fderiv_two_eq_inner_fderiv_gradient hgrad_diff]
          have hub : u = ‖u‖ • b := by simp [b, smul_smul, mul_inv_cancel₀ hun.ne']
          conv_lhs => rw [hub]
          rw [map_smul, real_inner_smul_left, real_inner_smul_right]; ring
        rw [hscale]
        have hlowb := hlow b hb hborth
        nlinarith [sq_nonneg ‖u‖]
    rw [hbil, hnorm_sq]
    nlinarith [sq_nonneg c]
  have hge : L * (L - 1) * f wstar ≤ ‖fderiv ℝ (∇ f) wstar‖ := by
    have hop := (fderiv ℝ (∇ f) wstar).le_opNorm wstar
    rw [heul2, norm_smul, Real.norm_eq_abs, hkkt.toFirstOrderKKT.1, mul_one,
      abs_of_nonneg hM] at hop
    simpa only [mul_one] using hop
  exact le_antisymm hle hge

end KKTConditions

/-! ### 5. Network & Loss Regularity, Local Lipschitzness, and Origin Criticality -/

section LossRegularity

variable {d k n : ℕ}

private lemma locallyLipschitz_fin_sum {E' F' ι : Type*} [PseudoMetricSpace E']
    [NormedAddCommGroup F'] (f : ι → E' → F') (s : Finset ι)
    (hf : ∀ i ∈ s, LocallyLipschitz (f i)) :
    LocallyLipschitz (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact fun _ ↦ ⟨0, Set.univ, univ_mem, fun _ _ _ _ ↦ by simp⟩
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; rw [Finset.sum_insert ha]
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma locallyLipschitz_smul_real {E' F' : Type*} [NormedAddCommGroup E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {a : E' → ℝ} {v : E' → F'}
    (ha : LocallyLipschitz a) (hv : LocallyLipschitz v) :
    LocallyLipschitz (fun x ↦ a x • v x) := fun x ↦ by
  obtain ⟨Ka, ta, hta, hLa⟩ := ha x
  obtain ⟨Kv, tv, htv, hLv⟩ := hv x
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hta htv)
  have ha_bdd : ∀ y ∈ ball x r, |a y| ≤ |a x| + (Ka : ℝ) * r := fun y hy ↦ by
    have h1 := hLa.dist_le_mul y (hball hy).1 x (hball (mem_ball_self hr)).1
    rw [Real.dist_eq, dist_eq_norm] at h1
    have hxy : ‖y - x‖ < r := by simpa [mem_ball, dist_eq_norm] using hy
    have h2 : |a y| - |a x| ≤ |a y - a x| := abs_sub_abs_le_abs_sub _ _
    have h3 : (Ka : ℝ) * ‖y - x‖ ≤ (Ka : ℝ) * r :=
      mul_le_mul_of_nonneg_left hxy.le Ka.coe_nonneg
    linarith
  have hv_bdd : ∀ y ∈ ball x r, ‖v y‖ ≤ ‖v x‖ + (Kv : ℝ) * r := fun y hy ↦ by
    have h1 := hLv.dist_le_mul y (hball hy).2 x (hball (mem_ball_self hr)).2
    rw [dist_eq_norm, dist_eq_norm] at h1
    have hxy : ‖y - x‖ < r := by simpa [mem_ball, dist_eq_norm] using hy
    have h2 : ‖v y‖ - ‖v x‖ ≤ ‖v y - v x‖ := norm_sub_norm_le _ _
    have h3 : (Kv : ℝ) * ‖y - x‖ ≤ (Kv : ℝ) * r :=
      mul_le_mul_of_nonneg_left hxy.le Kv.coe_nonneg
    linarith
  let M : ℝ := (|a x| + (Ka : ℝ) * r) * (Kv : ℝ) + (‖v x‖ + (Kv : ℝ) * r) * (Ka : ℝ)
  have hM : 0 ≤ M := by positivity
  refine ⟨⟨M, hM⟩, ball x r, ball_mem_nhds x hr, LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have hsplit : a y • v y - a z • v z = a y • (v y - v z) + (a y - a z) • v z := by
    rw [smul_sub, sub_smul]; abel
  have hvyz : ‖v y - v z‖ ≤ (Kv : ℝ) * ‖y - z‖ := by
    simpa [dist_eq_norm] using hLv.dist_le_mul y (hball hy).2 z (hball hz).2
  have hayz : |a y - a z| ≤ (Ka : ℝ) * ‖y - z‖ := by
    simpa [Real.dist_eq, dist_eq_norm] using hLa.dist_le_mul y (hball hy).1 z (hball hz).1
  calc ‖a y • v y - a z • v z‖
      ≤ ‖a y • (v y - v z)‖ + ‖(a y - a z) • v z‖ := hsplit ▸ norm_add_le _ _
    _ = |a y| * ‖v y - v z‖ + |a y - a z| * ‖v z‖ := by simp [norm_smul]
    _ ≤ (|a x| + (Ka : ℝ) * r) * ((Kv : ℝ) * ‖y - z‖) +
          ((Ka : ℝ) * ‖y - z‖) * (‖v x‖ + (Kv : ℝ) * r) := by
        gcongr
        · exact ha_bdd y hy
        · exact hv_bdd z hz
    _ = M * ‖y - z‖ := by dsimp [M]; ring

theorem IsPosHomogNetwork.contDiff_one
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) (z : EuclideanSpace ℝ (Fin d)) : ContDiff ℝ 1 (H z) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨hH.differentiable z, ?_⟩
  let e := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k))).toContinuousLinearEquiv
  have hcomp : fderiv ℝ (H z) = e.toContinuousLinearMap ∘ (fun w ↦ ∇ (H z) w) := by
    ext w v; simp [e, toDual_gradient]
  rw [hcomp]
  exact e.continuous.comp (hH.locallyLipschitz_grad z).continuous

theorem IsPosHomogNetwork.locallyLipschitz
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) (z : EuclideanSpace ℝ (Fin d)) : LocallyLipschitz (H z) :=
  (hH.contDiff_one z).locallyLipschitz

theorem IsPosHomogNetwork.zero_value
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) (z : EuclideanSpace ℝ (Fin d)) : H z 0 = 0 :=
  zero_value_of_isPosHomog (by linarith [hH.deg_ge_two]) (hH.posHomog z)

theorem IsPosHomogNetwork.gradient_zero
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) (z : EuclideanSpace ℝ (Fin d)) : ∇ (H z) 0 = 0 :=
  euler_gradient_zero_of_one_lt (by linarith [hH.deg_ge_two]) (hH.posHomog z)

theorem neuralCorrelation_isPosHomog
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (ℓ : ℝ → ℝ → ℝ) :
    IsPositivelyHomogeneous L (neuralCorrelation H x y ℓ) := fun t ht u ↦ by
  simp only [neuralCorrelation_apply]
  have hterm : ∀ i : Fin n, (-deriv (fun p ↦ ℓ p (y i)) 0) * H (x i) (t • u) =
      t ^ L * ((-deriv (fun p ↦ ℓ p (y i)) 0) * H (x i) u) := fun i ↦ by
    rw [hH.posHomog (x i) ht u]; ring
  simp_rw [hterm, ← Finset.mul_sum]

theorem neuralCorrelation_differentiable
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (ℓ : ℝ → ℝ → ℝ) :
    Differentiable ℝ (neuralCorrelation H x y ℓ) := fun u ↦ by
  rw [neuralCorrelation_def]
  exact DifferentiableAt.fun_sum fun i _ ↦ (hH.differentiable (x i) u).const_mul _

theorem neuralCorrelation_hasGradientAt
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (ℓ : ℝ → ℝ → ℝ) (u : EuclideanSpace ℝ (Fin k)) :
    HasGradientAt (neuralCorrelation H x y ℓ)
      (∑ i : Fin n, (-deriv (fun p ↦ ℓ p (y i)) 0) • ∇ (H (x i)) u) u := by
  rw [neuralCorrelation_def]
  have hsum : HasGradientAt (fun w ↦ ∑ i : Fin n, (-deriv (fun p ↦ ℓ p (y i)) 0) * H (x i) w)
      (∑ i : Fin n, (-deriv (fun p ↦ ℓ p (y i)) 0) • ∇ (H (x i)) u) u := by
    rw [hasGradientAt_iff_hasFDerivAt, map_sum]
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have hi := ((hH.differentiable (x i) u).hasFDerivAt).const_mul (-deriv (fun p ↦ ℓ p (y i)) 0)
    convert hi using 1
    ext v; simp [smul_eq_mul]
  exact hsum

theorem neuralCorrelation_gradient_eq
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (ℓ : ℝ → ℝ → ℝ) (u : EuclideanSpace ℝ (Fin k)) :
    ∇ (neuralCorrelation H x y ℓ) u =
      ∑ i : Fin n, (-deriv (fun p ↦ ℓ p (y i)) 0) • ∇ (H (x i)) u :=
  (neuralCorrelation_hasGradientAt hH x y ℓ u).gradient

theorem neuralCorrelation_locallyLipschitz_grad
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (ℓ : ℝ → ℝ → ℝ) :
    LocallyLipschitz (fun u ↦ ∇ (neuralCorrelation H x y ℓ) u) := by
  have heq : (fun u ↦ ∇ (neuralCorrelation H x y ℓ) u) =
      fun u ↦ ∑ i : Fin n, (-deriv (fun p ↦ ℓ p (y i)) 0) • ∇ (H (x i)) u :=
    funext (neuralCorrelation_gradient_eq hH x y ℓ)
  rw [heq]
  refine locallyLipschitz_fin_sum _ Finset.univ fun i _ ↦ ?_
  refine locallyLipschitz_smul_real ?_ (hH.locallyLipschitz_grad (x i))
  exact fun _ ↦ ⟨0, Set.univ, univ_mem, fun _ _ _ _ ↦ by simp⟩

theorem trainingLoss_hasGradientAt
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin k)) :
    HasGradientAt (trainingLoss H x y ℓ) (trainingLossGrad H x y ℓ w) w := by
  rw [trainingLoss_def, trainingLossGrad_def, hasGradientAt_iff_hasFDerivAt, map_sum]
  refine HasFDerivAt.fun_sum fun i _ ↦ ?_
  have hℓi := ((hℓ.contDiff_one i).differentiable one_ne_zero (H (x i) w)).hasDerivAt
  have hHi := (hH.differentiable (x i) w).hasGradientAt
  have hc := hℓi.comp_hasGradientAt hHi
  exact hasGradientAt_iff_hasFDerivAt.mp hc

theorem trainingLoss_differentiable
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    Differentiable ℝ (trainingLoss H x y ℓ) := fun w ↦
  (trainingLoss_hasGradientAt hH hℓ x w).differentiableAt

theorem trainingLossGrad_eq_gradient
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin k)) :
    ∇ (trainingLoss H x y ℓ) w = trainingLossGrad H x y ℓ w :=
  (trainingLoss_hasGradientAt hH hℓ x w).gradient

theorem trainingLossGrad_locallyLipschitz
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    LocallyLipschitz (trainingLossGrad H x y ℓ) := by
  rw [trainingLossGrad_def]
  refine locallyLipschitz_fin_sum _ Finset.univ fun i _ ↦ ?_
  obtain ⟨K, hK, hKlip⟩ := hℓ.smooth_lip
  have hℓ_lip : LipschitzWith ⟨K, hK.le⟩ (deriv fun u ↦ ℓ u (y i)) :=
    LipschitzWith.of_dist_le_mul fun p q ↦ by
      have h := hKlip i p q
      rw [Real.dist_eq, Real.dist_eq]
      exact h
  exact locallyLipschitz_smul_real (hℓ_lip.locallyLipschitz.comp (hH.locallyLipschitz (x i)))
    (hH.locallyLipschitz_grad (x i))

/-- **Lemma `0_crit_lemma`**: for any $L$-homogeneous neural network with $L \ge 2$, the origin
$0$ is a critical point of the training loss ($\nabla \mathcal{L}(0) = 0$). -/
theorem gradient_trainingLoss_zero_eq_zero
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) (ℓ : ℝ → ℝ → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) :
    trainingLossGrad H x y ℓ 0 = 0 := by
  simp only [trainingLossGrad_apply, hH.gradient_zero, smul_zero, Finset.sum_const_zero]

/-- **Lemma `0_crit_lemma` (`∇` form)**: $\nabla \mathcal{L}(0) = 0$. -/
theorem gradient_trainingLoss_zero_eq_zero'
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∇ (trainingLoss H x y ℓ) 0 = 0 := by
  rw [trainingLossGrad_eq_gradient hH hℓ x 0, gradient_trainingLoss_zero_eq_zero hH ℓ x y]

/-- Decomposition of `-trainingLossGrad` into NCF gradient minus smooth residual, and the radial
inner product identity used throughout the paper. -/
theorem euler_inner_trainingLossGrad_self
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (ℓ : ℝ → ℝ → ℝ) (w : EuclideanSpace ℝ (Fin k)) :
    ⟪w, -trainingLossGrad H x y ℓ w⟫_ℝ =
      L * neuralCorrelation H x y ℓ w -
        L * ∑ i : Fin n, (deriv (fun p ↦ ℓ p (y i)) (H (x i) w) -
          deriv (fun p ↦ ℓ p (y i)) 0) * H (x i) w := by
  rw [inner_neg_right, trainingLossGrad_apply, inner_sum]
  have hterm : ∀ i : Fin n,
      ⟪w, deriv (fun u ↦ ℓ u (y i)) (H (x i) w) • ∇ (H (x i)) w⟫_ℝ =
        L * (deriv (fun u ↦ ℓ u (y i)) (H (x i) w) * H (x i) w) := fun i ↦ by
    rw [real_inner_smul_right,
      euler_inner_gradient_self (hH.posHomog (x i)) (hH.differentiable (x i) w)]
    ring
  simp_rw [hterm, ← Finset.mul_sum, neuralCorrelation_apply]
  have hsum : ∑ i : Fin n, deriv (fun u ↦ ℓ u (y i)) (H (x i) w) * H (x i) w =
      ∑ i : Fin n, (deriv (fun u ↦ ℓ u (y i)) (H (x i) w) -
        deriv (fun p ↦ ℓ p (y i)) 0) * H (x i) w -
        ∑ i : Fin n, (-deriv (fun p ↦ ℓ p (y i)) 0) * H (x i) w := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum]; ring

/-- Fundamental radial inequality along training loss gradient flow: under `IsSmoothConvexLoss`,
`⟪w, -trainingLossGrad H x y ℓ w⟫_ℝ ≤ L * neuralCorrelation H x y ℓ w`. -/
theorem inner_neg_trainingLossGrad_le
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin k)) :
    ⟪w, -trainingLossGrad H x y ℓ w⟫_ℝ ≤ L * neuralCorrelation H x y ℓ w := by
  rw [euler_inner_trainingLossGrad_self hH x y ℓ w]
  have hpos : 0 ≤ ∑ i : Fin n, (deriv (fun p ↦ ℓ p (y i)) (H (x i) w) -
      deriv (fun p ↦ ℓ p (y i)) 0) * H (x i) w :=
    Finset.sum_nonneg fun i _ ↦ by
      simpa only [sub_zero] using hℓ.monotone_deriv i (H (x i) w) 0
  have hL : 0 ≤ L := by linarith [hH.deg_ge_two]
  nlinarith

end LossRegularity

end Papers.arxiv_2502_15952
