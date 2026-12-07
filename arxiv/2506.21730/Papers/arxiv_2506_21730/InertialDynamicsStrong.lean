module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zepeng Wang and Juan Peypouquet, "Fast convex optimization via inertial systems with
asymptotically vanishing viscosity and Hessian-driven damping", arXiv:2506.21730v2 (2025-07-17),
https://arxiv.org/abs/2506.21730. Original paper copyright (c) 2025 Zepeng Wang and Juan
Peypouquet, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements, definitions, and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2506_21730.InertialDynamicsDefs

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Convex.Hessian

/-!
# Inertial Dynamics Under Strong Convexity

Continuous-time mixed exponential–polynomial convergence-rate analysis on an arbitrary real
Hilbert space `H` for the inertial differential equation `(AVD-H)` under strong convexity
(`arXiv:2506.21730v2`, Section 2.2), together with the asymptotic
`O(t ^ (-2 * α) * exp (-(1 / 2) * μ * β * t))` rate for `γ = 1`, an explicit scalar counterexample
to the unscaled energy constant in the strong-convexity bound, and a closed-form non-degenerate
Hilbert-space witness under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2506_21730.inner_hessian_self_ge_of_strongConvexOn`: second-order Hessian
  coercivity `μ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient f) z v, v⟫_ℝ` for `μ`-strongly convex functions.
* `Papers.arxiv_2506_21730.isPolyakLojasiewicz_of_strongConvexOn`: Polyak–Łojasiewicz inequality
  implied by `μ`-strong convexity (`0 < μ`).
* `Papers.arxiv_2506_21730.avdhEnergy_le_of_strongConvexOn`,
  `Papers.arxiv_2506_21730.avdh_suboptimality_le_of_strongConvexOn`,
  `Papers.arxiv_2506_21730.avdh_suboptimality_le_unscaled_of_strongConvexOn`: Lyapunov energy
  decay and mixed exponential–polynomial objective suboptimality bounds for `t ≥ T`.
* `Papers.arxiv_2506_21730.avdh_suboptimality_isBigO_of_strongConvexOn_gamma_one`: asymptotic
  `O((1 / t ^ (2 * α)) * exp (-(1 / 2) * μ * β * t))` convergence rate for `γ = 1` and
  `0 < β < 2 / √μ`.
* `Papers.arxiv_2506_21730.erratum_avdh_strongConvex_unscaled_counterexample`: explicit scalar
  initial-value-problem counterexample demonstrating the missing divisor
  `2 * γ - (1 / 2) * μ * β ^ 2` when `2 * γ - (1 / 2) * μ * β ^ 2 < 1`.
* `Papers.arxiv_2506_21730.exists_nontrivial_avdh_strongConvex_witness`: closed-form
  non-degenerate Hilbert-space witness satisfying all strong-convexity hypotheses.

## Source correspondence

Read against `main.tex` (`arXiv:2506.21730v2`, Section 2.2):

* Section 2.2, Theorem 2.5:
  `Papers.arxiv_2506_21730.inner_hessian_self_ge_of_strongConvexOn`,
  `Papers.arxiv_2506_21730.isPolyakLojasiewicz_of_strongConvexOn`,
  `Papers.arxiv_2506_21730.avdhEnergy_le_of_strongConvexOn`,
  `Papers.arxiv_2506_21730.avdh_suboptimality_le_of_strongConvexOn`,
  `Papers.arxiv_2506_21730.avdh_suboptimality_le_unscaled_of_strongConvexOn`,
  `Papers.arxiv_2506_21730.erratum_avdh_strongConvex_unscaled_counterexample`.
* Section 2.2, Remark 2.6:
  `Papers.arxiv_2506_21730.avdh_suboptimality_isBigO_of_strongConvexOn_gamma_one`.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_21730

open Filter InnerProductSpace Set
open scoped RealInnerProductSpace Topology

/-! ### Strong-convexity convergence rates -/

section StrongConvexity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Second-order Hessian coercivity of `μ`-strongly convex functions on a Hilbert space:**
if `f` is `μ`-strongly convex on `Set.univ`, differentiable everywhere, and `gradient f` is
differentiable at `z`, then `μ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient f) z v, v⟫_ℝ` for all `v : H`. -/
theorem inner_hessian_self_ge_of_strongConvexOn {μ : ℝ} {f : H → ℝ} {z : H}
    (hstrong : StrongConvexOn univ μ f) (hf : Differentiable ℝ f)
    (hgrad : DifferentiableAt ℝ (gradient f) z) (v : H) :
    μ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient f) z v, v⟫_ℝ := by
  let q : H → ℝ := fun y ↦ μ / 2 * ‖y‖ ^ 2 + 0
  let F : H → ℝ := f - q
  have hF_eq : F = fun y ↦ f y - μ / 2 * ‖y‖ ^ 2 := funext fun y ↦ by simp [F, q]
  have hF_conv : ConvexOn ℝ univ F :=
    hF_eq ▸ TauCeti.strongConvexOn_sub_half_norm_sq_convexOn hstrong
  have hq_grad : ∀ y : H, HasGradientAt q (μ • y) y := TauCeti.hasGradientAt_mul_norm_sq_add μ 0
  have hF_grad_eq : gradient F = fun y : H ↦ gradient f y - μ • y := by
    ext y
    rw [TauCeti.gradient_sub (hf y) (hq_grad y).differentiableAt, (hq_grad y).gradient]
  have hF_diff : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ F y :=
    Filter.Eventually.of_forall fun y ↦ (hf y).sub (hq_grad y).differentiableAt
  have hHF : HasFDerivAt (gradient F)
      (fderiv ℝ (gradient f) z - μ • ContinuousLinearMap.id ℝ H) z := by
    rw [hF_grad_eq]
    exact hgrad.hasFDerivAt.sub ((hasFDerivAt_id z).const_smul μ)
  have hpos := hF_conv.isPositive_of_hasFDerivAt_gradient Filter.univ_mem hF_diff hHF
  have hre : 0 ≤ ⟪(fderiv ℝ (gradient f) z - μ • ContinuousLinearMap.id ℝ H) v, v⟫_ℝ := by
    simpa using hpos.re_inner_nonneg_left v
  rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at hre
  linarith

/-- Every differentiable `μ`-strongly convex function (`0 < μ`) with greatest lower bound `fStar`
satisfies `TauCeti.IsPolyakLojasiewicz μ fStar f (gradient f)`. -/
theorem isPolyakLojasiewicz_of_strongConvexOn {μ fStar : ℝ} {f : H → ℝ}
    (hf : Differentiable ℝ f) (hstrong : StrongConvexOn univ μ f)
    (hμ : 0 < μ) (hfStar : IsGLB (range f) fStar) :
    TauCeti.IsPolyakLojasiewicz μ fStar f (gradient f) := by
  rw [TauCeti.isPolyakLojasiewicz_iff]
  refine ⟨hμ, fun z ↦ ⟨hfStar.1 ⟨z, rfl⟩, ?_⟩⟩
  have hlb : f z - 1 / (2 * μ) * ‖gradient f z‖ ^ 2 ∈ lowerBounds (range f) := by
    rintro _ ⟨y, rfl⟩
    have hd : HasFDerivAt f (innerSL ℝ (gradient f z)) z :=
      (hf z).hasGradientAt.hasFDerivAt.congr_fderiv (by ext; simp)
    have hpar := hstrong.add_inner_add_half_le_of_hasFDerivAt hd y
    have hsq : 0 ≤ ‖(y - z) + (1 / μ) • gradient f z‖ ^ 2 := sq_nonneg _
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 hμ.le),
      real_inner_smul_right, real_inner_comm (gradient f z) (y - z), mul_pow] at hsq
    have hmul := mul_le_mul_of_nonneg_left hsq (half_pos hμ).le
    have hexp : μ / 2 * (‖y - z‖ ^ 2 + 2 * (1 / μ * ⟪gradient f z, y - z⟫_ℝ) +
        (1 / μ) ^ 2 * ‖gradient f z‖ ^ 2) =
        ⟪gradient f z, y - z⟫_ℝ + μ / 2 * ‖y - z‖ ^ 2 + 1 / (2 * μ) * ‖gradient f z‖ ^ 2 := by
      have hne : μ ≠ 0 := hμ.ne'; field_simp; ring
    rw [hexp, mul_zero] at hmul
    linarith
  have hm := mul_le_mul_of_nonneg_left (hfStar.2 hlb) (by positivity : (0 : ℝ) ≤ 2 * μ)
  have hlhs : 2 * μ * (f z - 1 / (2 * μ) * ‖gradient f z‖ ^ 2) =
      2 * μ * f z - ‖gradient f z‖ ^ 2 := by
    have hne : μ ≠ 0 := hμ.ne'; field_simp
  rw [hlhs] at hm
  linarith

/-- **Lyapunov energy decay under `μ`-strong convexity.** For `t ≥ avdhStrongTurnTime α β γ μ`,
`avdhEnergy β 1 (2 * γ - (1 / 2) * μ * β ^ 2) fStar f x t` is bounded by
`(Real.exp (-(1 / 2) * μ * β * (t - T)) / (t / T) ^ (2 * α)) * avdhStrongConst β γ μ fStar f x T`
with `T = avdhStrongTurnTime α β γ μ`. -/
theorem avdhEnergy_le_of_strongConvexOn {α β γ r μ fStar : ℝ} {f : H → ℝ} {x : ℝ → H}
    (hf : Differentiable ℝ f) (hgrad : Differentiable ℝ (gradient f))
    (hstrong : StrongConvexOn univ μ f) (hμ : 0 < μ) (hfStar : IsGLB (range f) fStar)
    (hα : 0 < α) (hβ : 0 < β) (hγ : (1 / 4) * μ * β ^ 2 < γ) (hr : r = (1 / 2) * α * β)
    (hx : IsAVDHTrajectoryOnIoi α β γ r f x)
    {t : ℝ} (ht : avdhStrongTurnTime α β γ μ ≤ t) :
    avdhEnergy β 1 (2 * γ - (1 / 2) * μ * β ^ 2) fStar f x t ≤
      (Real.exp (-(1 / 2) * μ * β * (t - avdhStrongTurnTime α β γ μ)) /
        (t / avdhStrongTurnTime α β γ μ) ^ (2 * α)) *
      avdhStrongConst β γ μ fStar f x (avdhStrongTurnTime α β γ μ) := by
  have hpl := isPolyakLojasiewicz_of_strongConvexOn hf hstrong hμ hfStar
  set θ : ℝ := 2 * γ - (1 / 2) * μ * β ^ 2
  have hθ : 0 < θ := by dsimp only [θ]; linarith
  set T : ℝ := avdhStrongTurnTime α β γ μ
  have hT_pos : 0 < T := avdhStrongTurnTime_pos hα hβ hμ hγ
  have ht_pos : 0 < t := hT_pos.trans_le ht
  have hT_eq : T = 4 * α / (μ * β) + 2 * α * β / θ := by
    dsimp only [T, θ]
    rw [avdhStrongTurnTime_def]
    have h1 : 4 * γ - μ * β ^ 2 = 2 * (2 * γ - (1 / 2) * μ * β ^ 2) := by ring
    have hne : 2 * γ - (1 / 2) * μ * β ^ 2 ≠ 0 := hθ.ne'
    rw [h1]; field_simp; ring
  set ε : ℝ → ℝ := avdhEnergy β 1 θ fStar f x
  let ε' : ℝ → ℝ := fun s ↦
    -(2 * α / s) *
        ((1 / 2) * ‖deriv x s + β • gradient f (x s)‖ ^ 2 + (1 / 2) * ‖deriv x s‖ ^ 2) -
      (1 * μ * β / (1 + 1)) *
        ((1 / 2) * ‖deriv x s + β • gradient f (x s)‖ ^ 2 + (1 / 2) * ‖deriv x s‖ ^ 2) -
      (β / (1 + 1)) * (θ + 1 * (1 - 1) / (2 * (1 + 1)) * μ * β ^ 2 - 1 * α * β / s) *
        ‖gradient f (x s)‖ ^ 2 -
      1 * β * ⟪fderiv ℝ (gradient f) (x s) (deriv x s), deriv x s⟫_ℝ +
      (1 * μ * β / 2) * ‖deriv x s‖ ^ 2
  have hε_deriv : ∀ s > 0, HasDerivAt ε (ε' s) s := fun s hs ↦
    hasDerivAt_avdhEnergy (ω := 1) (η := μ) (θ := θ) (fStar := fStar)
      hf hgrad hx (by norm_num) (by linarith [hr]) (by dsimp only [θ]; ring) hs
  have hε'_le : ∀ s ∈ Ici T, ε' s ≤ -(2 * α / s + μ * β / 2) * ε s := fun s hs ↦ by
    have hs_ge : T ≤ s := hs
    have hs_pos : 0 < s := hT_pos.trans_le hs_ge
    have hhess := inner_hessian_self_ge_of_strongConvexOn hstrong hf (hgrad (x s)) (deriv x s)
    have hhess_term : -β * ⟪fderiv ℝ (gradient f) (x s) (deriv x s), deriv x s⟫_ℝ +
        (μ * β / 2) * ‖deriv x s‖ ^ 2 ≤ 0 := by
      have hm := mul_le_mul_of_nonneg_left hhess hβ.le
      have hnn : 0 ≤ μ * β * ‖deriv x s‖ ^ 2 := by positivity
      linarith [show β * (μ * ‖deriv x s‖ ^ 2) = μ * β * ‖deriv x s‖ ^ 2 by ring]
    have hθ_ge : 0 ≤ θ - α * β / s := by
      have hpos1 : 0 < 4 * α / (μ * β) := by positivity
      have hp : 0 < α * β / θ := by positivity
      have hT_gt : α * β / θ < T := by
        rw [hT_eq, show 2 * α * β / θ = 2 * (α * β / θ) by ring]; linarith
      rw [sub_nonneg, div_le_iff₀ hs_pos]
      exact ((div_lt_iff₀ hθ).1 (hT_gt.trans_le hs_ge)).le.trans_eq (mul_comm _ _)
    have hg_term : -(β / 2) * (θ - α * β / s) * ‖gradient f (x s)‖ ^ 2 ≤
        -μ * β * (θ - α * β / s) * (f (x s) - fStar) := by
      linarith [mul_le_mul_of_nonneg_left (hpl.two_mul_sub_le_norm_sq (x s))
        (mul_nonneg (div_nonneg hβ.le zero_le_two) hθ_ge)]
    have hrem_ge : 0 ≤ θ / 2 - (α * β + 2 * α * θ / (μ * β)) / s := by
      rw [sub_nonneg, div_le_iff₀ hs_pos]
      have hmul := mul_le_mul_of_nonneg_left hs_ge (half_pos hθ).le
      have hlhs : θ / 2 * T = α * β + 2 * α * θ / (μ * β) := by
        rw [hT_eq]
        have hne1 : μ * β ≠ 0 := (mul_pos hμ hβ).ne'
        have hne2 : θ ≠ 0 := hθ.ne'
        field_simp; ring
      linarith
    have hrem_term : 0 ≤ μ * β * (θ / 2 - (α * β + 2 * α * θ / (μ * β)) / s) *
        (f (x s) - fStar) :=
      mul_nonneg (mul_nonneg (mul_pos hμ hβ).le hrem_ge) (hpl.sub_nonneg (x s))
    set K : ℝ := (1 / 2 : ℝ) * ‖deriv x s + β • gradient f (x s)‖ ^ 2 +
      (1 / 2 : ℝ) * ‖deriv x s‖ ^ 2
    have hεs_eq : ε s = K + θ * (f (x s) - fStar) := by simp [ε, K]
    have hε's_eq : ε' s = -(2 * α / s + μ * β / 2) * K -
        (β / 2) * (θ - α * β / s) * ‖gradient f (x s)‖ ^ 2 +
        (-β * ⟪fderiv ℝ (gradient f) (x s) (deriv x s), deriv x s⟫_ℝ +
          (μ * β / 2) * ‖deriv x s‖ ^ 2) := by dsimp only [ε', K]; ring
    have halg : -(2 * α / s + μ * β / 2) * K - μ * β * (θ - α * β / s) * (f (x s) - fStar) =
        -(2 * α / s + μ * β / 2) * (K + θ * (f (x s) - fStar)) -
        μ * β * (θ / 2 - (α * β + 2 * α * θ / (μ * β)) / s) * (f (x s) - fStar) := by
      have hs_ne : s ≠ 0 := hs_pos.ne'
      have hμβ_ne : μ * β ≠ 0 := (mul_pos hμ hβ).ne'
      field_simp; ring
    rw [hε's_eq, hεs_eq]; linarith
  let Φ : ℝ → ℝ := fun s ↦ (s ^ (2 * α) * Real.exp ((1 / 2) * μ * β * s)) * ε s
  have hΦ_deriv : ∀ s ∈ Ici T, HasDerivAt Φ
      ((s ^ (2 * α) * Real.exp ((1 / 2) * μ * β * s)) *
        ((2 * α / s + μ * β / 2) * ε s + ε' s)) s := fun s hs ↦ by
    have hs_pos : 0 < s := hT_pos.trans_le hs
    have hrpow : HasDerivAt (fun τ : ℝ ↦ τ ^ (2 * α)) (2 * α * s ^ (2 * α - 1)) s :=
      (Real.hasStrictDerivAt_rpow_const_of_ne hs_pos.ne' (2 * α)).hasDerivAt
    have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp ((1 / 2) * μ * β * τ))
        (Real.exp ((1 / 2) * μ * β * s) * ((1 / 2) * μ * β)) s := by
      simpa using ((hasDerivAt_id' s).const_mul ((1 / 2) * μ * β)).exp
    refine ((hrpow.fun_mul hexp).fun_mul (hε_deriv s hs_pos)).congr_deriv ?_
    rw [Real.rpow_sub_one hs_pos.ne' (2 * α)]; ring
  have hΦ_anti : AntitoneOn Φ (Ici T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici T)
      (fun s hs ↦ (hΦ_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hΦ_deriv s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs ↦ mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (Real.rpow_nonneg (hT_pos.trans_le (interior_subset hs)).le _)
          (Real.exp_pos _).le)
        (by linarith [hε'_le s (interior_subset hs)]))
  have hdiv := (le_div_iff₀' (mul_pos (Real.rpow_pos_of_pos ht_pos _) (Real.exp_pos _))).2
    (hΦ_anti (le_refl T) ht ht)
  refine hdiv.trans_eq ?_
  rw [avdhStrongConst_eq_avdhEnergy]
  dsimp only [Φ, ε, θ, T]
  set T₁ := avdhStrongTurnTime α β γ μ
  have hrpow_div : (t / T₁) ^ (2 * α) = t ^ (2 * α) / T₁ ^ (2 * α) :=
    Real.div_rpow ht_pos.le hT_pos.le (2 * α)
  have hexp_sub : Real.exp (-(1 / 2) * μ * β * (t - T₁)) =
      Real.exp ((1 / 2) * μ * β * T₁) / Real.exp ((1 / 2) * μ * β * t) := by
    rw [← Real.exp_sub]; congr 1; ring
  have ht_rpow_ne : t ^ (2 * α) ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
  have hT_rpow_ne : T₁ ^ (2 * α) ≠ 0 := (Real.rpow_pos_of_pos hT_pos _).ne'
  have hexp_ne : Real.exp ((1 / 2) * μ * β * t) ≠ 0 := (Real.exp_pos _).ne'
  rw [hrpow_div, hexp_sub]; field_simp

/-- **Mixed exponential–polynomial convergence rate for `(AVD-H)` under `μ`-strong convexity.**
For `0 < α`, `0 < β`, `(1 / 4) * μ * β ^ 2 < γ`, `r = (1 / 2) * α * β`, and
`t ≥ T = avdhStrongTurnTime α β γ μ`,
`f (x t) - fStar ≤ (exp (-(1 / 2) * μ * β * (t - T)) / (t / T) ^ (2 * α)) *
  (avdhStrongConst β γ μ fStar f x T / (2 * γ - (1 / 2) * μ * β ^ 2))`. -/
theorem avdh_suboptimality_le_of_strongConvexOn {α β γ r μ fStar : ℝ} {f : H → ℝ} {x : ℝ → H}
    (hf : Differentiable ℝ f) (hgrad : Differentiable ℝ (gradient f))
    (hstrong : StrongConvexOn univ μ f) (hμ : 0 < μ) (hfStar : IsGLB (range f) fStar)
    (hα : 0 < α) (hβ : 0 < β) (hγ : (1 / 4) * μ * β ^ 2 < γ) (hr : r = (1 / 2) * α * β)
    (hx : IsAVDHTrajectoryOnIoi α β γ r f x)
    {t : ℝ} (ht : avdhStrongTurnTime α β γ μ ≤ t) :
    f (x t) - fStar ≤
      (Real.exp (-(1 / 2) * μ * β * (t - avdhStrongTurnTime α β γ μ)) /
        (t / avdhStrongTurnTime α β γ μ) ^ (2 * α)) *
      (avdhStrongConst β γ μ fStar f x (avdhStrongTurnTime α β γ μ) /
        (2 * γ - (1 / 2) * μ * β ^ 2)) := by
  have hθ : 0 < 2 * γ - (1 / 2) * μ * β ^ 2 := by linarith
  have hε := avdhEnergy_le_of_strongConvexOn hf hgrad hstrong hμ hfStar hα hβ hγ hr hx ht
  have hsub := (sub_le_avdhEnergy_div (β := β) (ω := 1) (θ := 2 * γ - (1 / 2) * μ * β ^ 2)
    (fStar := fStar) (f := f) (x := x) hθ zero_le_one t).trans
    (div_le_div_of_nonneg_right hε hθ.le)
  exact hsub.trans_eq (mul_div_assoc _ _ _)

/-- **Unscaled strong-convexity bound when `1 ≤ 2 * γ - (1 / 2) * μ * β ^ 2`.** When the energy
weight `θ = 2 * γ - (1 / 2) * μ * β ^ 2` is at least `1`, the unscaled constant `avdhStrongConst`
bounds `f (x t) - fStar` directly. -/
theorem avdh_suboptimality_le_unscaled_of_strongConvexOn
    {α β γ r μ fStar : ℝ} {f : H → ℝ} {x : ℝ → H}
    (hf : Differentiable ℝ f) (hgrad : Differentiable ℝ (gradient f))
    (hstrong : StrongConvexOn univ μ f) (hμ : 0 < μ) (hfStar : IsGLB (range f) fStar)
    (hα : 0 < α) (hβ : 0 < β) (hθ_ge : 1 ≤ 2 * γ - (1 / 2) * μ * β ^ 2)
    (hr : r = (1 / 2) * α * β) (hx : IsAVDHTrajectoryOnIoi α β γ r f x)
    {t : ℝ} (ht : avdhStrongTurnTime α β γ μ ≤ t) :
    f (x t) - fStar ≤
      (Real.exp (-(1 / 2) * μ * β * (t - avdhStrongTurnTime α β γ μ)) /
        (t / avdhStrongTurnTime α β γ μ) ^ (2 * α)) *
      avdhStrongConst β γ μ fStar f x (avdhStrongTurnTime α β γ μ) := by
  have hγ : (1 / 4) * μ * β ^ 2 < γ := by linarith
  have hscaled := avdh_suboptimality_le_of_strongConvexOn
    hf hgrad hstrong hμ hfStar hα hβ hγ hr hx ht
  set T : ℝ := avdhStrongTurnTime α β γ μ
  have hT_pos : 0 < T := avdhStrongTurnTime_pos hα hβ hμ hγ
  have ht_pos : 0 < t := hT_pos.trans_le ht
  have hC_nn : 0 ≤ avdhStrongConst β γ μ fStar f x T := by
    rw [avdhStrongConst_def]
    have hsub_nn : 0 ≤ f (x T) - fStar := sub_nonneg.2 (hfStar.1 ⟨x T, rfl⟩)
    have hθ_nn : 0 ≤ 2 * γ - (1 / 2) * μ * β ^ 2 := zero_le_one.trans hθ_ge
    positivity
  exact hscaled.trans (mul_le_mul_of_nonneg_left (div_le_self hC_nn hθ_ge)
    (div_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (div_pos ht_pos hT_pos).le _)))

/-- **Asymptotic mixed exponential–polynomial rate for `γ = 1` under `μ`-strong convexity.**
For `0 < α`, `0 < β < 2 / √μ`, `γ = 1`, and `r = (1 / 2) * α * β`, every trajectory of `(AVD-H)`
satisfies `f (x t) - fStar = O((1 / t ^ (2 * α)) * exp (-(1 / 2) * μ * β * t))` as `t → ∞`. -/
theorem avdh_suboptimality_isBigO_of_strongConvexOn_gamma_one
    {α β μ fStar : ℝ} {f : H → ℝ} {x : ℝ → H}
    (hf : Differentiable ℝ f) (hgrad : Differentiable ℝ (gradient f))
    (hstrong : StrongConvexOn univ μ f) (hμ : 0 < μ) (hfStar : IsGLB (range f) fStar)
    (hα : 0 < α) (hβ : 0 < β) (hβ_lt : β < 2 / Real.sqrt μ)
    (hx : IsAVDHTrajectoryOnIoi α β 1 ((1 / 2) * α * β) f x) :
    (fun t : ℝ ↦ f (x t) - fStar) =O[atTop]
      (fun t : ℝ ↦ (1 / t ^ (2 * α)) * Real.exp (-(1 / 2) * μ * β * t)) := by
  have hsqrt_pos : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  have hmul_lt : β * Real.sqrt μ < 2 := (lt_div_iff₀ hsqrt_pos).1 hβ_lt
  have hsq_lt : μ * β ^ 2 < 4 := by
    have h1 : (β * Real.sqrt μ) ^ 2 < 2 ^ 2 :=
      pow_lt_pow_left₀ hmul_lt (mul_pos hβ hsqrt_pos).le two_ne_zero
    have h2 : (β * Real.sqrt μ) ^ 2 = μ * β ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hμ.le]; ring
    linarith
  have hγ : (1 / 4 : ℝ) * μ * β ^ 2 < 1 := by linarith
  set T : ℝ := avdhStrongTurnTime α β 1 μ
  have hT_pos : 0 < T := avdhStrongTurnTime_pos hα hβ hμ hγ
  set C : ℝ := Real.exp ((1 / 2) * μ * β * T) * T ^ (2 * α) *
    (avdhStrongConst β 1 μ fStar f x T / (2 * 1 - (1 / 2) * μ * β ^ 2))
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop T] with t ht
  have ht_pos : 0 < t := hT_pos.trans_le ht
  have hsub_nn : 0 ≤ f (x t) - fStar := sub_nonneg.2 (hfStar.1 ⟨x t, rfl⟩)
  have hrhs_nn : 0 ≤ (1 / t ^ (2 * α)) * Real.exp (-(1 / 2) * μ * β * t) := by positivity
  rw [Real.norm_of_nonneg hsub_nn, Real.norm_of_nonneg hrhs_nn]
  have hbound := avdh_suboptimality_le_of_strongConvexOn
    hf hgrad hstrong hμ hfStar hα hβ hγ rfl hx ht
  refine hbound.trans_eq ?_
  have hrpow_div : (t / T) ^ (2 * α) = t ^ (2 * α) / T ^ (2 * α) :=
    Real.div_rpow ht_pos.le hT_pos.le (2 * α)
  have hexp_split : Real.exp (-(1 / 2) * μ * β * (t - T)) =
      Real.exp ((1 / 2) * μ * β * T) * Real.exp (-(1 / 2) * μ * β * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have ht_rpow_ne : t ^ (2 * α) ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
  have hT_rpow_ne : T ^ (2 * α) ≠ 0 := (Real.rpow_pos_of_pos hT_pos _).ne'
  dsimp only [C]
  rw [hrpow_div, hexp_split]
  field_simp
  rfl

end StrongConvexity

/-! ### Explicit counterexample and non-degenerate Hilbert-space witness -/

section CounterexampleAndWitnesses

private lemma half_lt_sin_eight : (1 / 2 : ℝ) < Real.sin 8 := by
  set δ : ℝ := 8 - 5 * Real.pi / 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith [Real.pi_lt_d2]
  have hδ_lt : δ < Real.pi / 3 := by dsimp only [δ]; linarith [Real.pi_gt_d2]
  have hsin_eq : Real.sin 8 = Real.cos δ := by
    have h8 : (8 : ℝ) = (δ + Real.pi / 2) + 2 * Real.pi := by dsimp only [δ]; ring
    rw [h8, Real.sin_add_two_pi, Real.sin_add_pi_div_two]
  rw [hsin_eq, ← Real.cos_pi_div_three]
  exact Real.strictAntiOn_cos ⟨hδ_pos.le, by linarith [Real.pi_pos]⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩ hδ_lt

private lemma half_norm_sq_hilbert_props
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    let f : H → ℝ := fun z ↦ (1 / 2) * ‖z‖ ^ 2
    gradient f = id ∧
      Differentiable ℝ f ∧
      Differentiable ℝ (gradient f) ∧
      StrongConvexOn univ 1 f ∧
      TauCeti.HasLipschitzGrad 1 f (gradient f) ∧
      TauCeti.IsPolyakLojasiewicz 1 0 f (gradient f) ∧
      IsGLB (range f) 0 := by
  intro f
  have hgrad_eq : gradient f = id := by
    ext z
    simpa [f] using TauCeti.gradient_mul_norm_sq_add (E := H) 1 0 z
  have hf_eq_div : f = fun z : H ↦ ‖z‖ ^ 2 / 2 := funext fun _ ↦ by dsimp only [f]; ring
  have hf_lip : TauCeti.HasLipschitzGrad 1 f (gradient f) := by
    rw [hgrad_eq, hf_eq_div]
    exact TauCeti.hasLipschitzGrad_half_norm_sq
  have hf_diff : Differentiable ℝ f := fun z ↦ (hf_lip.hasFDerivAt z).differentiableAt
  have hgrad_diff : Differentiable ℝ (gradient f) := hgrad_eq ▸ differentiable_id
  have hf_sc : StrongConvexOn univ 1 f := TauCeti.strongConvexOn_half_mul_norm_sq 1
  have hf_glb : IsGLB (range f) 0 :=
    ⟨by rintro _ ⟨z, rfl⟩; dsimp only [f]; positivity, fun b hb ↦ by simpa [f] using hb ⟨0, rfl⟩⟩
  have hf_pl : TauCeti.IsPolyakLojasiewicz 1 0 f (gradient f) :=
    isPolyakLojasiewicz_of_strongConvexOn hf_diff hf_sc one_pos hf_glb
  exact ⟨hgrad_eq, hf_diff, hgrad_diff, hf_sc, hf_lip, hf_pl, hf_glb⟩

private lemma hasDerivAt_two_div_id_smul
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {u u' u'' : ℝ → ℝ} {x : ℝ → H} (x₀ : H)
    (hu : ∀ s : ℝ, HasDerivAt u (u' s) s) (hu' : ∀ s : ℝ, HasDerivAt u' (u'' s) s)
    (hx_pos : ∀ s > 0, x s = (u s / s) • x₀) {t : ℝ} (ht : 0 < t) :
    HasDerivAt x (((u' t * t - u t) / t ^ 2) • x₀) t ∧
      HasDerivAt (deriv x) (((u'' t * t ^ 2 - 2 * u' t * t + 2 * u t) / t ^ 3) • x₀) t := by
  have hx_at : ∀ s > 0, HasDerivAt x (((u' s * s - u s) / s ^ 2) • x₀) s := fun s hs ↦ by
    have hev : x =ᶠ[𝓝 s] fun τ : ℝ ↦ (u τ / τ) • x₀ := by
      filter_upwards [lt_mem_nhds hs] with τ hτ using hx_pos τ hτ
    have hq := ((hu s).fun_div (hasDerivAt_id' s) hs.ne').smul_const x₀
    exact (hq.congr_deriv (by congr 1; ring)).congr_of_eventuallyEq hev
  refine ⟨hx_at t ht, ?_⟩
  have hd_ev : deriv x =ᶠ[𝓝 t] fun τ : ℝ ↦ ((u' τ * τ - u τ) / τ ^ 2) • x₀ := by
    filter_upwards [lt_mem_nhds ht] with τ hτ using (hx_at τ hτ).deriv
  have hnum : HasDerivAt (fun τ : ℝ ↦ u' τ * τ - u τ) (u'' t * t) t := by
    have hm := ((hu' t).fun_mul (hasDerivAt_id' t)).fun_sub (hu t)
    exact hm.congr_deriv (by ring)
  have hden : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  have hq := (hnum.fun_div hden (pow_ne_zero 2 ht.ne')).smul_const x₀
  have hsimp : ((u'' t * t * t ^ 2 - (u' t * t - u t) * (2 * t)) / (t ^ 2) ^ 2) • x₀ =
      ((u'' t * t ^ 2 - 2 * u' t * t + 2 * u t) / t ^ 3) • x₀ := by
    congr 1; have hne : t ≠ 0 := ht.ne'; field_simp; ring
  exact (hq.congr_deriv hsimp).congr_of_eventuallyEq hd_ev

private lemma tendsto_sin_div_twenty_div_self :
    Tendsto (fun t : ℝ ↦ Real.sin (t / 20) / t) (𝓝[>] 0) (𝓝 (1 / 20 : ℝ)) := by
  have hd : HasDerivAt (fun s : ℝ ↦ Real.sin (s / 20)) (1 / 20 : ℝ) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).div_const (20 : ℝ)).sin
  have hslope := (hasDerivAt_iff_tendsto_slope_zero.1 hd).mono_left
    (nhdsWithin_mono (0 : ℝ) (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun _ ht ↦ ht.ne'))
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  simp [div_eq_inv_mul]

private lemma tendsto_cos_sub_twenty_sin_div_sq :
    Tendsto (fun t : ℝ ↦ (t * Real.cos (t / 20) - 20 * Real.sin (t / 20)) / t ^ 2)
      (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
  let g : ℝ → ℝ := fun s ↦ s * Real.cos (s / 20) - 20 * Real.sin (s / 20)
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (-(s / 20) * Real.sin (s / 20)) s := fun s ↦ by
    have h1 := (hasDerivAt_id' s).fun_mul (((hasDerivAt_id' s).div_const (20 : ℝ)).cos)
    have h2 := (((hasDerivAt_id' s).div_const (20 : ℝ)).sin).const_mul (20 : ℝ)
    exact (h1.fun_sub h2).congr_deriv (by ring)
  have hlim : Tendsto (fun t : ℝ ↦ t / 400) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    have hc : Continuous (fun t : ℝ ↦ t / 400) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g
    (fun s ↦ -(s / 20) * Real.sin (s / 20)) ht
    (fun s _ ↦ (hg_deriv s).continuousAt.continuousWithinAt)
    (fun s _ ↦ hg_deriv s)
  have hg0 : g 0 = 0 := by simp [g]
  have hgt : g t / t ^ 2 = -(c / 20) * Real.sin (c / 20) / t := by
    have ht_ne : t ≠ 0 := ht.ne'
    have h1 : g t = t * (-(c / 20) * Real.sin (c / 20)) := by
      rw [hg0, sub_zero, sub_zero] at hc_eq
      field_simp at hc_eq
      linarith
    change g t / t ^ 2 = _
    rw [h1]
    field_simp
  change ‖g t / t ^ 2‖ ≤ t / 400
  rw [hgt, Real.norm_eq_abs, abs_div, abs_mul, abs_neg,
    abs_of_pos (div_pos hc_mem.1 (by norm_num : (0 : ℝ) < 20)), abs_of_pos ht]
  have hsin_le : |Real.sin (c / 20)| ≤ c / 20 := by
    calc
      |Real.sin (c / 20)| ≤ |c / 20| := Real.abs_sin_le_abs
      _ = c / 20 := abs_of_pos (div_pos hc_mem.1 (by norm_num))
  have hc_le : c / 20 ≤ t / 20 := div_le_div_of_nonneg_right hc_mem.2.le (by norm_num)
  have hnum_le : c / 20 * |Real.sin (c / 20)| ≤ t / 20 * (t / 20) :=
    mul_le_mul hc_le (hsin_le.trans hc_le) (abs_nonneg _) (by positivity)
  have hdiv_le : c / 20 * |Real.sin (c / 20)| / t ≤ (t / 20 * (t / 20)) / t :=
    div_le_div_of_nonneg_right hnum_le ht.le
  refine hdiv_le.trans_eq ?_
  have ht_ne : t ≠ 0 := ht.ne'
  field_simp
  ring

/-- **Explicit initial-value-problem counterexample to the unscaled strong-convexity constant
(`H = ℝ`).** For `f(z) = (1 / 2) * z ^ 2` (`μ = L = 1`, `fStar = 0`) and parameters `α = 2`,
`β = 1 / 10`, `γ = 1 / 200`, `r = 1 / 10`, all standing smooth strongly convex hypotheses and
`(AVD-H)` parameter conditions `(1 / 4) * μ * β ^ 2 < γ` and `r = (1 / 2) * α * β` hold, the
explicit curve `x(t) = (20 * sin(t / 20) / t) * exp(-t / 20)` (`t > 0`, `x(0) = 1`) satisfies
`IsAVDHIVPSolution α β γ r f 1 (-1 / 20) x`, and at the turning time
`T = avdhStrongTurnTime α β γ μ = 160` the unscaled bound fails strictly:
`avdhStrongConst β γ μ fStar f x T < f (x T) - fStar`. -/
theorem erratum_avdh_strongConvex_unscaled_counterexample :
    let f : ℝ → ℝ := fun z ↦ (1 / 2) * z ^ 2
    let μ : ℝ := 1
    let α : ℝ := 2
    let β : ℝ := 1 / 10
    let γ : ℝ := 1 / 200
    let r : ℝ := 1 / 10
    let fStar : ℝ := 0
    let x : ℝ → ℝ := fun t ↦
      if t = 0 then 1 else (20 * Real.sin (t / 20) / t) * Real.exp (-t / 20)
    let T : ℝ := avdhStrongTurnTime α β γ μ
    ContDiff ℝ ⊤ f ∧ StrongConvexOn univ μ f ∧ TauCeti.HasLipschitzGrad 1 f (gradient f) ∧
      IsMinOn f univ 0 ∧ IsGLB (range f) fStar ∧ f 0 = fStar ∧ (1 / 4) * μ * β ^ 2 < γ ∧
      r = (1 / 2) * α * β ∧ IsAVDHIVPSolution α β γ r f 1 (-1 / 20) x ∧ T = 160 ∧
      avdhStrongConst β γ μ fStar f x T < f (x T) - fStar := by
  intro f μ α β γ r fStar x T
  have hf_eq_norm : f = fun z : ℝ ↦ (1 / 2) * ‖z‖ ^ 2 := funext fun z ↦ by simp [f]
  obtain ⟨hgrad_norm, _, _, hsc_norm, hlip_norm, _, hglb_norm⟩ :=
    half_norm_sq_hilbert_props (H := ℝ)
  have hgrad_eq : gradient f = id := hf_eq_norm ▸ hgrad_norm
  have hf_cd : ContDiff ℝ ⊤ f := by dsimp only [f]; fun_prop
  have hf_sc : StrongConvexOn univ μ f := hf_eq_norm ▸ hsc_norm
  have hf_lip : TauCeti.HasLipschitzGrad 1 f (gradient f) := hf_eq_norm ▸ hlip_norm
  have hf_min : IsMinOn f univ 0 := fun z _ ↦ by
    change (1 / 2 : ℝ) * 0 ^ 2 ≤ (1 / 2) * z ^ 2; nlinarith [sq_nonneg z]
  have hf_glb : IsGLB (range f) fStar := hf_eq_norm ▸ hglb_norm
  let u : ℝ → ℝ := fun s ↦ 20 * Real.sin (s / 20) * Real.exp (-s / 20)
  let u' : ℝ → ℝ := fun s ↦ (Real.cos (s / 20) - Real.sin (s / 20)) * Real.exp (-s / 20)
  let u'' : ℝ → ℝ := fun s ↦ -(1 / 10 : ℝ) * Real.cos (s / 20) * Real.exp (-s / 20)
  have hu_deriv : ∀ s : ℝ, HasDerivAt u (u' s) s := fun s ↦ by
    have h1 := ((hasDerivAt_id' s).div_const (20 : ℝ)).sin.const_mul (20 : ℝ)
    have h2 := (((hasDerivAt_id' s).fun_neg).div_const (20 : ℝ)).exp
    exact (h1.fun_mul h2).congr_deriv (by dsimp only [u, u']; ring)
  have hu'_deriv : ∀ s : ℝ, HasDerivAt u' (u'' s) s := fun s ↦ by
    have h1 := (((hasDerivAt_id' s).div_const (20 : ℝ)).cos).fun_sub
      (((hasDerivAt_id' s).div_const (20 : ℝ)).sin)
    have h2 := (((hasDerivAt_id' s).fun_neg).div_const (20 : ℝ)).exp
    exact (h1.fun_mul h2).congr_deriv (by dsimp only [u', u'']; ring)
  have hx_pos : ∀ s > 0, x s = (u s / s) • (1 : ℝ) := fun s hs ↦ by
    dsimp only [x, u]
    rw [ite_eq_right_iff.2 fun h ↦ absurd h hs.ne']
    simp [div_mul_eq_mul_div]
  have hx_traj : IsAVDHTrajectoryOnIoi α β γ r f x := by
    rw [isAVDHTrajectoryOnIoi_iff]
    refine ⟨fun t ht ↦
        (hasDerivAt_two_div_id_smul 1 hu_deriv hu'_deriv hx_pos ht).1.differentiableAt,
      fun t ht ↦ (hasDerivAt_two_div_id_smul 1 hu_deriv hu'_deriv hx_pos ht).2.differentiableAt,
      fun t ht ↦ ?_⟩
    obtain ⟨hd1, hd2⟩ := hasDerivAt_two_div_id_smul 1 hu_deriv hu'_deriv hx_pos ht
    rw [hd1.deriv, hd2.deriv, hx_pos t ht, hgrad_eq, fderiv_id, ContinuousLinearMap.id_apply, id_eq]
    dsimp only [α, β, γ, r, u, u', u'']
    have ht_ne : t ≠ 0 := ht.ne'
    simp only [smul_eq_mul, mul_one]; field_simp; ring
  have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (-t / 20)) (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
    have hc : Continuous (fun t : ℝ ↦ Real.exp (-t / 20)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hx_cont : ContinuousWithinAt x (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici]
    have hx_lim : Tendsto (fun t : ℝ ↦ (20 * (Real.sin (t / 20) / t)) * Real.exp (-t / 20))
        (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
      simpa using (tendsto_sin_div_twenty_div_self.const_mul (20 : ℝ)).mul hexp_lim
    change Tendsto x (𝓝[>] 0) (𝓝 (x 0))
    rw [show x 0 = 1 by simp [x]]
    refine hx_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    dsimp only [x]
    rw [ite_eq_right_iff.2 fun h ↦ absurd h ht.ne']
    ring
  have hderiv_lim : Tendsto (deriv x) (𝓝[>] 0) (𝓝 (-1 / 20 : ℝ)) := by
    have hcomb : Tendsto (fun t : ℝ ↦
        ((t * Real.cos (t / 20) - 20 * Real.sin (t / 20)) / t ^ 2 -
          Real.sin (t / 20) / t) * Real.exp (-t / 20)) (𝓝[>] 0) (𝓝 (-1 / 20 : ℝ)) := by
      have h1 := (tendsto_cos_sub_twenty_sin_div_sq.sub tendsto_sin_div_twenty_div_self).mul
        hexp_lim
      have hval : ((0 : ℝ) - 1 / 20) * 1 = -1 / 20 := by norm_num
      rwa [hval] at h1
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [(hasDerivAt_two_div_id_smul 1 hu_deriv hu'_deriv hx_pos ht).1.deriv]
    dsimp only [u, u']
    have ht_ne : t ≠ 0 := ht.ne'
    simp only [smul_eq_mul, mul_one]
    field_simp
    ring
  have hx_ivp : IsAVDHIVPSolution α β γ r f 1 (-1 / 20) x := by
    rw [isAVDHIVPSolution_iff]
    exact ⟨hx_traj, by simp [x], hx_cont, hderiv_lim⟩
  have hT_val : T = 160 := by
    dsimp only [T, α, β, γ, μ]
    rw [avdhStrongTurnTime_def]
    norm_num
  refine ⟨hf_cd, hf_sc, hf_lip, hf_min, hf_glb, by simp [f, fStar], by norm_num [μ, β, γ],
    by norm_num [r, α, β], hx_ivp, hT_val, ?_⟩
  have hd160 :=
    (hasDerivAt_two_div_id_smul 1 hu_deriv hu'_deriv hx_pos (by norm_num : (0 : ℝ) < 160)).1
  rw [avdhStrongConst_def, hgrad_eq, id_eq, hT_val, hd160.deriv, hx_pos 160 (by norm_num)]
  dsimp only [u, u', f, β, γ, μ, fStar]
  have h1 : (160 : ℝ) / 20 = 8 := by norm_num
  have h2 : -(160 : ℝ) / 20 = -8 := by norm_num
  rw [h1, h2]
  set s8 : ℝ := Real.sin 8; set c8 : ℝ := Real.cos 8; set e8 : ℝ := Real.exp (-8)
  simp only [Real.norm_eq_abs, sq_abs, smul_eq_mul, mul_one]
  suffices hcmp : ((128 * c8 ^ 2 - 32 * s8 * c8 + 258 * s8 ^ 2) / (2 * 1280 ^ 2)) * e8 ^ 2 <
      ((25600 * s8 ^ 2) / (2 * 1280 ^ 2)) * e8 ^ 2 by
    linarith [show (1 / 2 : ℝ) * (((c8 - s8) * e8 * 160 - 20 * s8 * e8) / 160 ^ 2 +
          (1 / 10 : ℝ) * (20 * s8 * e8 / 160)) ^ 2 +
        (1 / 2 : ℝ) * (((c8 - s8) * e8 * 160 - 20 * s8 * e8) / 160 ^ 2) ^ 2 +
        (2 * (1 / 200 : ℝ) - (1 / 2 : ℝ) * 1 * (1 / 10 : ℝ) ^ 2) *
          ((1 / 2 : ℝ) * (20 * s8 * e8 / 160) ^ 2 - 0) =
        ((128 * c8 ^ 2 - 32 * s8 * c8 + 258 * s8 ^ 2) / (2 * 1280 ^ 2)) * e8 ^ 2 by ring,
      show (1 / 2 : ℝ) * (20 * s8 * e8 / 160) ^ 2 - 0 =
        ((25600 * s8 ^ 2) / (2 * 1280 ^ 2)) * e8 ^ 2 by ring]
  refine mul_lt_mul_of_pos_right ?_ (sq_pos_of_pos (Real.exp_pos (-8)))
  have hs8_gt : (1 / 2 : ℝ) < s8 := half_lt_sin_eight
  have hs8_sq : (1 / 4 : ℝ) < s8 ^ 2 := by nlinarith
  have hprod : -1 ≤ s8 * c8 := by nlinarith [sq_nonneg (s8 + c8), Real.sin_sq_add_cos_sq 8]
  nlinarith [Real.cos_sq_le_one 8, Real.sin_sq_le_one 8]

/-- **Non-degenerate Hilbert-space witness for the strong-convexity dynamics theorem.**
On any nontrivial real Hilbert space `H`, for `f(z) = (1 / 2) * ‖z‖ ^ 2` (`μ = 1`, `fStar = 0`)
and parameters `α = 2`, `β = 2`, `γ = 2`, `r = 2`, there exists a non-stationary trajectory `x`
(`x (π / 2) ≠ 0`) satisfying all hypotheses of both `avdh_suboptimality_le_of_strongConvexOn` and
`avdh_suboptimality_le_unscaled_of_strongConvexOn`. -/
theorem exists_nontrivial_avdh_strongConvex_witness
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ (f : H → ℝ) (x : ℝ → H),
      Differentiable ℝ f ∧ Differentiable ℝ (gradient f) ∧ StrongConvexOn univ 1 f ∧
        IsGLB (range f) 0 ∧ (1 / 4 : ℝ) * 1 * 2 ^ 2 < 2 ∧ (1 : ℝ) ≤ 2 * 2 - (1 / 2) * 1 * 2 ^ 2 ∧
        x (Real.pi / 2) ≠ 0 ∧ IsAVDHTrajectoryOnIoi 2 2 2 2 f x := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  obtain ⟨hgrad_eq, hf_diff, hgrad_diff, hf_sc, _, _, hf_glb⟩ :=
    half_norm_sq_hilbert_props (H := H)
  let f : H → ℝ := fun z ↦ (1 / 2) * ‖z‖ ^ 2
  let u : ℝ → ℝ := fun s ↦ Real.sin s * Real.exp (-s)
  let u' : ℝ → ℝ := fun s ↦ (Real.cos s - Real.sin s) * Real.exp (-s)
  let u'' : ℝ → ℝ := fun s ↦ -2 * Real.cos s * Real.exp (-s)
  let x : ℝ → H := fun t ↦ if t = 0 then x₀ else (u t / t) • x₀
  have hu_deriv : ∀ s : ℝ, HasDerivAt u (u' s) s := fun s ↦
    ((Real.hasDerivAt_sin s).fun_mul (((hasDerivAt_id' s).fun_neg).exp)).congr_deriv
      (by dsimp only [u']; ring)
  have hu'_deriv : ∀ s : ℝ, HasDerivAt u' (u'' s) s := fun s ↦
    (((Real.hasDerivAt_cos s).fun_sub (Real.hasDerivAt_sin s)).fun_mul
      (((hasDerivAt_id' s).fun_neg).exp)).congr_deriv (by dsimp only [u'']; ring)
  have hx_pos : ∀ s > 0, x s = (u s / s) • x₀ := fun s hs ↦
    ite_eq_right_iff.2 fun h ↦ absurd h hs.ne'
  have hx_traj : IsAVDHTrajectoryOnIoi 2 2 2 2 f x := by
    rw [isAVDHTrajectoryOnIoi_iff]
    refine ⟨fun t ht ↦
        (hasDerivAt_two_div_id_smul x₀ hu_deriv hu'_deriv hx_pos ht).1.differentiableAt,
      fun t ht ↦ (hasDerivAt_two_div_id_smul x₀ hu_deriv hu'_deriv hx_pos ht).2.differentiableAt,
      fun t ht ↦ ?_⟩
    obtain ⟨hd1, hd2⟩ := hasDerivAt_two_div_id_smul x₀ hu_deriv hu'_deriv hx_pos ht
    rw [hd1.deriv, hd2.deriv, hx_pos t ht, hgrad_eq, fderiv_id, ContinuousLinearMap.id_apply, id_eq]
    set x₁ : ℝ := (u' t * t - u t) / t ^ 2
    set x₂ : ℝ := (u'' t * t ^ 2 - 2 * u' t * t + 2 * u t) / t ^ 3
    have hscalar : x₂ + (2 / t) * x₁ + 2 * x₁ + (2 + 2 / t) * (u t / t) = 0 := by
      dsimp only [x₁, x₂, u, u', u'']; have ht_ne : t ≠ 0 := ht.ne'; field_simp; ring
    calc
      x₂ • x₀ + (2 / t) • (x₁ • x₀) + (2 : ℝ) • (x₁ • x₀) + (2 + 2 / t) • ((u t / t) • x₀) =
          (x₂ + (2 / t) * x₁ + 2 * x₁ + (2 + 2 / t) * (u t / t)) • x₀ := by
        simp only [smul_smul, ← add_smul]
      _ = 0 := by rw [hscalar, zero_smul]
  have hx_ne : x (Real.pi / 2) ≠ 0 := by
    have hpi2_pos : 0 < Real.pi / 2 := half_pos Real.pi_pos
    rw [hx_pos (Real.pi / 2) hpi2_pos]
    refine smul_ne_zero ?_ hx₀
    dsimp only [u]; rw [Real.sin_pi_div_two, one_mul]
    exact (div_pos (Real.exp_pos _) hpi2_pos).ne'
  exact ⟨f, x, hf_diff, hgrad_diff, hf_sc, hf_glb, by norm_num, by norm_num, hx_ne, hx_traj⟩

end CounterexampleAndWitnesses

end Papers.arxiv_2506_21730

end
