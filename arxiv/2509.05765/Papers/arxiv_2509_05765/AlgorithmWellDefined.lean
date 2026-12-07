module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqia Wu, Pengcheng Wu, Yaohua Hu, Shaohua
   Pan, Xiaoqi Yang, "A Globalized Semismooth Newton Method for Prox-regular Optimization
   Problems", arXiv:2509.05765, https://arxiv.org/abs/2509.05765v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05765.Preliminaries

import PaperLib.Optimization.VariationalAnalysis.ClarkeInverse
import PaperLib.Optimization.VariationalAnalysis.ForwardBackwardEnvelope
import PaperLib.Optimization.VariationalAnalysis.ProxRegularity
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Algorithm 1 (PGSSN) Generalized Hessian Symmetry and Well-Definedness

This module formalizes the generalized Hessian symmetry and well-definedness results from
Section 3 of Yuqia Wu, Pengcheng Wu, Yaohua Hu, Shaohua Pan, and Xiaoqi Yang, *A Globalized
Semismooth Newton Method for Prox-regular Optimization Problems* (`arXiv:2509.05765v1`), under
standard Lean axioms.

## Main declarations

- `clarkeJacobian_proxSelection_symm`, `fbeGenHessian_symm`, `fbeGenHessian_symm_of_pgMap`,
  `nonempty_fbeGenHessian`: symmetry and nonemptiness of `∂² F_γ(x)`
  (`Final_version.tex:457-462`).
- `forwardBackwardEnvelope_antitone_gamma`, `toReal_forwardBackwardEnvelope_antitone_gamma`,
  `continuousAt_toReal_forwardBackwardEnvelope`: monotonicity in `γ` and continuity of `F_γ`.
- `pgStep_wellDefined`, `exists_least_ssnStepSize_of_nonempty_subdiff`,
  `exists_least_ssnStepSize_of_mem_pgMap`, `counterexample_wellDefined_empty_subdiff`,
  `exists_isMinOn_ssnSubproblemObj`, `exists_least_ssnLineSearch`,
  `exists_least_ssnLineSearch_of_mem_closedBall`, `exists_pgSSNRun`: well-definedness of
  Steps (1a), (2a), (2b), and (2c) of Algorithm 1 and actual recursive construction of an
  infinite `PGSSN` run from any initial point `y₀ ∈ O`.

## Source correspondence

- Generalized Hessian symmetry (`Final_version.tex:457-462`).
- Lemma 3.1 (`Final_version.tex:509-530`).
-/

public section

namespace Papers.arxiv_2509_05765

open Filter Set VariationalAnalysis
open scoped Topology ENNReal NNReal RealInnerProductSpace

variable {n : ℕ}

/-! ### Symmetry and Nonemptiness of the Generalized Hessian `∂² F_γ` -/

private lemma hasFDerivAt_half_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (w : H) :
    HasFDerivAt (fun y : H ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) (innerSL ℝ w) w := by
  have h0 : HasFDerivAt (fun y : H ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 + 0) (innerSL ℝ w) w :=
    (hasGradientAt_iff_hasFDerivAt.1
      (TauCeti.hasGradientAt_mul_norm_sq_add (1 : ℝ) (0 : ℝ) w)).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by simp)
  exact h0.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ (add_zero _).symm)

/-- Symmetry of every element `W ∈ ∂_C 𝒫_γ g(u)` whenever `𝒫_γ g` is locally single-valued
and Lipschitz around `u` and `γ ∈ (0, γ_g)`. -/
theorem clarkeJacobian_proxSelection_symm
    {g : EuclideanSpace ℝ (Fin n) → EReal}
    (hg_prop : IsProperPotential g) (hg_lsc : LowerSemicontinuous g)
    {γ : ℝ} (hγ : 0 < γ) (hγ_lt : ENNReal.ofReal γ < highOrderProxThreshold g 2)
    {u : EuclideanSpace ℝ (Fin n)}
    (hlip : IsLocallySingleValuedLipschitzAt (highOrderProxOp g 2 γ) u) :
    ∀ W ∈ clarkeJacobian (proxSelection g γ) u,
      ∀ a b : EuclideanSpace ℝ (Fin n), ⟪W a, b⟫ = ⟪a, W b⟫ := by
  obtain ⟨V, hV, _, t, ht_eq, _⟩ := isLocallySingleValuedLipschitzAt_iff.1 hlip
  have hprox_V : ∀ w ∈ interior V, highOrderProxOp g 2 γ w = {proxSelection g γ w} :=
    fun w hw ↦ by
      have h1 := ht_eq w (interior_subset hw)
      rwa [proxSelection_eq_of_eq_singleton h1]
  let ψ_pot : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2 - γ * (highOrderMoreauEnv g 2 γ w).toReal
  have hev : ∀ᶠ w in 𝓝 u, HasFDerivAt ψ_pot (innerSL ℝ (proxSelection g γ w)) w := by
    refine Filter.eventually_of_mem (interior_mem_nhds.2 hV) fun w hw ↦ ?_
    have h1 := hasFDerivAt_half_norm_sq w
    have h2 := (hasFDerivAt_toReal_highOrderMoreauEnv_of_singleValued hg_prop hg_lsc hγ hγ_lt
      (isOpen_interior.mem_nhds hw) hprox_V).const_mul γ
    refine (h1.sub h2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [sub_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]
    rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hγ.ne', one_mul, inner_sub_left]
    ring
  exact fun W hW a b ↦ adjoint_eq_self_of_mem_clarkeJacobian_gradient hev hW a b

/-- Symmetry `⟪M u, v⟫ = ⟪u, M v⟫` of every matrix `M ∈ ∂² F_γ(x)` for `x ∈ O`,
`γ ∈ (0, 1 / L)`, when `𝒫_γ g` is locally single-valued and Lipschitz around `x - γ ∇f(x)`. -/
theorem fbeGenHessian_symm
    {O : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EReal} {L L₂ γ : ℝ}
    (hreg : IsCompositeRegular O f g L L₂) (hprox : IsProxRegularObjective g L)
    (hγ : 0 < γ) (hγ_lt_inv : γ < 1 / L) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ O)
    (hlip : IsLocallySingleValuedLipschitzAt (highOrderProxOp g 2 γ)
      (x - γ • gradient f x)) :
    ∀ M ∈ fbeGenHessian f g γ x,
      ∀ u v : EuclideanSpace ℝ (Fin n), ⟪M u, v⟫ = ⟪u, M v⟫ := by
  rw [isCompositeRegular_iff] at hreg; rw [isProxRegularObjective_iff] at hprox
  rcases hreg with ⟨hO, _, _, hL, _, hfc2, _, _, hg_prop, hg_lsc, _⟩
  have hγ_lt : ENNReal.ofReal γ < highOrderProxThreshold g 2 :=
    ((ENNReal.ofReal_lt_ofReal_iff (one_div_pos.2 hL)).2 hγ_lt_inv).trans_le hprox.2
  have hW_sym := clarkeJacobian_proxSelection_symm hg_prop hg_lsc hγ hγ_lt hlip
  have hQ_sym := hessianShift_symm hO hfc2 γ hx
  intro M hM u v
  rw [mem_fbeGenHessian_iff] at hM
  rcases hM with ⟨W, hW, rfl⟩
  simp only [smul_apply, ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
    real_inner_smul_left, real_inner_smul_right]
  congr 1
  calc ⟪hessianShift f γ x (u - W (hessianShift f γ x u)), v⟫
      = ⟪u - W (hessianShift f γ x u), hessianShift f γ x v⟫ := hQ_sym _ v
    _ = ⟪u, hessianShift f γ x v⟫ - ⟪W (hessianShift f γ x u), hessianShift f γ x v⟫ :=
        inner_sub_left _ _ _
    _ = ⟪u, hessianShift f γ x v⟫ - ⟪hessianShift f γ x u, W (hessianShift f γ x v)⟫ := by
        rw [hW_sym W hW]
    _ = ⟪u, hessianShift f γ x v⟫ - ⟪u, hessianShift f γ x (W (hessianShift f γ x v))⟫ := by
        rw [hQ_sym]
    _ = ⟪u, hessianShift f γ x (v - W (hessianShift f γ x v))⟫ := by
        rw [map_sub, inner_sub_right]

/-- Symmetry of every `M ∈ ∂² F_γ(x)` phrased directly in terms of local single-valued Lipschitz
continuity of `𝒯_γ` at `x ∈ O`. -/
theorem fbeGenHessian_symm_of_pgMap
    {O : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EReal} {L L₂ γ : ℝ}
    (hreg : IsCompositeRegular O f g L L₂) (hprox : IsProxRegularObjective g L)
    (hγ : 0 < γ) (hγ_lt_inv : γ < 1 / L) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ O)
    (hlip : IsLocallySingleValuedLipschitzAt (pgMap f g γ) x) :
    ∀ M ∈ fbeGenHessian f g γ x,
      ∀ u v : EuclideanSpace ℝ (Fin n), ⟪M u, v⟫ = ⟪u, M v⟫ := by
  have hL : 0 < L := (isCompositeRegular_iff.1 hreg).2.2.2.1
  have hγL : γ * L < 1 :=
    (mul_lt_mul_of_pos_right hγ_lt_inv hL).trans_eq (one_div_mul_cancel hL.ne')
  exact fbeGenHessian_symm hreg hprox hγ hγ_lt_inv hx
    ((isLocallySingleValuedLipschitzAt_pgMap_iff_proxOp hreg hx hγ hγL).1 hlip)

/-- Nonemptiness of `∂² F_γ(x)` whenever `x ∈ O`, `γ ∈ (0, 1 / L)`, and `𝒯_γ` is locally
single-valued and Lipschitz at `x`. -/
theorem nonempty_fbeGenHessian
    {O : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EReal} {L L₂ γ : ℝ}
    (hreg : IsCompositeRegular O f g L L₂)
    (hγ : 0 < γ) (hγ_lt_inv : γ < 1 / L) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ O)
    (hlip : IsLocallySingleValuedLipschitzAt (pgMap f g γ) x) :
    (fbeGenHessian f g γ x).Nonempty := by
  have hL : 0 < L := (isCompositeRegular_iff.1 hreg).2.2.2.1
  have hγL : γ * L < 1 :=
    (mul_lt_mul_of_pos_right hγ_lt_inv hL).trans_eq (one_div_mul_cancel hL.ne')
  obtain ⟨V, hV, K, t, ht_eq, ht_lip⟩ := isLocallySingleValuedLipschitzAt_iff.1
    ((isLocallySingleValuedLipschitzAt_pgMap_iff_proxOp hreg hx hγ hγL).1 hlip)
  have hsel_lip : LipschitzOnWith K (proxSelection g γ) V := fun a ha b hb ↦ by
    rw [proxSelection_eq_of_eq_singleton (ht_eq a ha),
      proxSelection_eq_of_eq_singleton (ht_eq b hb)]
    exact ht_lip ha hb
  obtain ⟨W, hW⟩ := (hsel_lip.locallyLipschitzAt hV).nonempty_clarkeJacobian
  exact ⟨γ⁻¹ • (hessianShift f γ x).comp
    (ContinuousLinearMap.id ℝ _ - W.comp (hessianShift f γ x)),
    mem_fbeGenHessian_iff.2 ⟨W, hW, rfl⟩⟩

/-! ### Forward-Backward Envelope Monotonicity and Continuity Helpers -/

/-- Extended-real antitonicity `F_{γ₂}(x) ≤ F_{γ₁}(x)` of the forward-backward envelope in
`γ > 0`. -/
theorem forwardBackwardEnvelope_antitone_gamma
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : EuclideanSpace ℝ (Fin n) → EReal)
    {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hle : γ₁ ≤ γ₂) (x : EuclideanSpace ℝ (Fin n)) :
    forwardBackwardEnvelope f g γ₂ x ≤ forwardBackwardEnvelope f g γ₁ x := by
  rw [forwardBackwardEnvelope_eq_iInf, forwardBackwardEnvelope_eq_iInf]
  refine iInf_mono fun z ↦ add_le_add ?_ le_rfl
  rw [EReal.coe_le_coe_iff]
  gcongr

/-- Real-valued antitonicity `(F_{γ₂}(x)).toReal ≤ (F_{γ₁}(x)).toReal` whenever `F_{γ₂}(x)` is
finite from below and `F_{γ₁}(x)` is finite from above. -/
theorem toReal_forwardBackwardEnvelope_antitone_gamma
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : EuclideanSpace ℝ (Fin n) → EReal)
    {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hle : γ₁ ≤ γ₂) {x : EuclideanSpace ℝ (Fin n)}
    (hbot₂ : forwardBackwardEnvelope f g γ₂ x ≠ ⊥)
    (htop₁ : forwardBackwardEnvelope f g γ₁ x ≠ ⊤) :
    (forwardBackwardEnvelope f g γ₂ x).toReal ≤ (forwardBackwardEnvelope f g γ₁ x).toReal :=
  EReal.toReal_le_toReal (forwardBackwardEnvelope_antitone_gamma f g hγ₁ hle x) hbot₂ htop₁

/-- Continuity of `w ↦ (F_γ(w)).toReal` at any point `z ∈ O` for `γ ∈ (0, γ_g)`. -/
theorem continuousAt_toReal_forwardBackwardEnvelope
    {O : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EReal} {L L₂ γ : ℝ}
    (hreg : IsCompositeRegular O f g L L₂)
    (hγ : 0 < γ) (hγ_lt : ENNReal.ofReal γ < highOrderProxThreshold g 2)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ O) :
    ContinuousAt (fun w ↦ (forwardBackwardEnvelope f g γ w).toReal) z := by
  rw [isCompositeRegular_iff] at hreg
  rcases hreg with ⟨hO, _, _, _, _, hfc2, _, _, hg_prop, hg_lsc, _⟩
  have hfun_eq : (fun w ↦ (forwardBackwardEnvelope f g γ w).toReal) = fun w ↦
      (f w - (γ / 2) * ‖gradient f w‖ ^ 2) +
        (highOrderMoreauEnv g 2 γ (w - γ • gradient f w)).toReal := by
    funext w
    have hbot := highOrderMoreauEnv_two_ne_bot hg_prop hγ hγ_lt (w - γ • gradient f w)
    have htop := highOrderMoreauEnv_ne_top hg_prop 2 γ (w - γ • gradient f w)
    conv_lhs =>
      rw [forwardBackwardEnvelope_eq_add_highOrderMoreauEnv f g hγ.ne' w,
        ← EReal.coe_toReal htop hbot, ← EReal.coe_add, EReal.toReal_coe]
  rw [hfun_eq]
  have hfc2_z : ContDiffAt ℝ 2 f z := hfc2.contDiffAt (hO.mem_nhds hz)
  have hf_cont : ContinuousAt f z := hfc2_z.continuousAt
  have hgrad_cont : ContinuousAt (gradient f) z :=
    (hfc2_z.gradient_right (m := 1) le_rfl).continuousAt
  have hmoreau_cont : Continuous (fun u ↦ (highOrderMoreauEnv g 2 γ u).toReal) :=
    continuous_toReal_highOrderMoreauEnv hg_prop hg_lsc one_lt_two hγ hγ_lt
  exact (hf_cont.sub (continuousAt_const.mul (hgrad_cont.norm.pow 2))).add
    (hmoreau_cont.continuousAt.comp (continuousAt_id.sub (hgrad_cont.const_smul γ)))

/-! ### Lemma 3.1: Well-Definedness of Algorithm 1 -/

/-- Part (i) of Lemma 3.1: at any `y ∈ O`, the stepsize
`γ := 1 / (L + α) ∈ [1 / (L + α), γBar]` produces a nonempty proximal-gradient set `𝒯_γ(y)`
whose every point `x` lies in `dom g` with nonempty limiting subdifferential and achieves the
PG decrease `(F(x)).toReal ≤ (F_γ(y)).toReal - (α / 2) ‖x - y‖²`. -/
theorem pgStep_wellDefined
    {O : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EReal}
    {β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh L₂ : ℝ}
    (hreg : IsCompositeRegular O f g L L₂) (hprox : IsProxRegularObjective g L)
    (hconst : IsPGSSNConstants β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ O) :
    let γ : ℝ := 1 / (L + α)
    γ ∈ Icc (1 / (L + α)) γBar ∧ (pgMap f g γ y).Nonempty ∧
      ∀ x ∈ pgMap f g γ y, x ∈ effDom g ∧ (innerLimitingSubdiff g x).Nonempty ∧
        (compositeObj f g x).toReal ≤
          (forwardBackwardEnvelope f g γ y).toReal - (α / 2) * ‖x - y‖ ^ 2 := by
  rw [isCompositeRegular_iff] at hreg; rw [isProxRegularObjective_iff] at hprox
  rw [isPGSSNConstants_iff] at hconst
  rcases hreg with ⟨hO, hconv, hdom, hL, _, hfc2, hlip, _, hg_prop, hg_lsc, _⟩
  rcases hconst with ⟨_, _, hα, hγBar, _, _, _, _, _, _, _, _, _⟩
  let γ : ℝ := 1 / (L + α)
  have hγ_pos : 0 < γ := div_pos one_pos (by linarith)
  have hγ_lt_inv : γ < 1 / L := one_div_lt_one_div_of_lt hL (by linarith)
  have hγ_lt : ENNReal.ofReal γ < highOrderProxThreshold g 2 :=
    ((ENNReal.ofReal_lt_ofReal_iff (one_div_pos.2 hL)).2 hγ_lt_inv).trans_le hprox.2
  have hne : (pgMap f g γ y).Nonempty := by
    rw [pgMap_def]
    exact nonempty_highOrderProxOp hg_prop hg_lsc one_lt_two hγ_pos hγ_lt (y - γ • gradient f y)
  refine ⟨⟨le_rfl, hγBar⟩, hne, fun x hx ↦ ?_⟩
  have hx_prox : x ∈ highOrderProxOp g 2 γ (y - γ • gradient f y) := mem_pgMap_iff.1 hx
  have hx_dom : x ∈ effDom g := mem_effDom_iff.2 (apply_ne_top_of_mem_highOrderProxOp hx_prox)
  have hx_sub : (innerLimitingSubdiff g x).Nonempty := by
    refine ⟨((1 / γ) * ‖(y - γ • gradient f y) - x‖ ^ ((2 : ℝ) - 2)) •
      ((y - γ • gradient f y) - x), ?_⟩
    rw [mem_innerLimitingSubdiff_iff, map_smul]
    exact mem_limitingSubdiff_of_mem_highOrderProxOp one_lt_two hγ_pos hx_prox
  have hdesc := compositeObj_le_forwardBackwardEnvelope_sub hconv hO hdom
    (hfc2.of_le one_le_two) hlip hg_prop hγ_pos hy hx
  have hcoef : (1 - γ * L) / (2 * γ) = α / 2 := by
    dsimp only [γ]; field_simp [show L + α ≠ 0 by linarith]; ring
  rw [hcoef] at hdesc
  exact ⟨hx_dom, hx_sub, hdesc⟩

/-- Part (ii) of Lemma 3.1 at any point `x ∈ dom g` with
`(innerLimitingSubdiff g x).Nonempty`: Step (2a) finds a least integer `m : ℕ` for which
`𝒯_{L̃⁻¹ β^m}` is locally single-valued and Lipschitz at `x`, and `∂² F_{γ̃}(x)` is nonempty. -/
theorem exists_least_ssnStepSize_of_nonempty_subdiff
    {O : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EReal}
    {β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh L₂ : ℝ}
    (hreg : IsCompositeRegular O f g L L₂) (hprox : IsProxRegularObjective g L)
    (hconst : IsPGSSNConstants β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ effDom g)
    (hne : (innerLimitingSubdiff g x).Nonempty) :
    ∃ m : ℕ,
      IsLeast {j : ℕ | IsLocallySingleValuedLipschitzAt (pgMap f g (lTilde⁻¹ * β ^ j)) x} m ∧
      (fbeGenHessian f g (lTilde⁻¹ * β ^ m) x).Nonempty := by
  have hreg_copy := hreg
  rw [isCompositeRegular_iff] at hreg
  rw [isProxRegularObjective_iff] at hprox
  rw [isPGSSNConstants_iff] at hconst
  rcases hreg with ⟨_, _, hdom, hL, _, _, _, _, _, _, _⟩
  rcases hconst with ⟨hβ0, hβ1, hα, _, rfl, _, _, _, _, _, _, _, _⟩
  obtain ⟨γHat, hγHat_pos, _, _, hpg_ball⟩ :=
    exists_pgMap_singleValued_lipschitz_and_fderiv_fbe hreg_copy hx (hprox.1 x hx) hprox.2 hne
  have hlTilde_pos : 0 < L + 2 * α := by linarith
  have hlim : Tendsto (fun j : ℕ ↦ (L + 2 * α)⁻¹ * β ^ j) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).const_mul (L + 2 * α)⁻¹
  obtain ⟨j₀, hj₀⟩ := ((tendsto_order.1 hlim).2 γHat hγHat_pos).exists
  have hγ₀_pos : 0 < (L + 2 * α)⁻¹ * β ^ j₀ := mul_pos (inv_pos.2 hlTilde_pos) (pow_pos hβ0 j₀)
  obtain ⟨δ, hδ, K, _, _, hsingle, hlip, _, _, _⟩ := hpg_ball _ ⟨hγ₀_pos, hj₀⟩
  have hex : ∃ j : ℕ,
      IsLocallySingleValuedLipschitzAt (pgMap f g ((L + 2 * α)⁻¹ * β ^ j)) x :=
    ⟨j₀, isLocallySingleValuedLipschitzAt_iff.2 ⟨Metric.closedBall x δ,
      Metric.closedBall_mem_nhds x hδ, K, pgSelection f g ((L + 2 * α)⁻¹ * β ^ j₀),
      hsingle, hlip⟩⟩
  classical
  let m : ℕ := Nat.find hex
  have hm_mem : IsLocallySingleValuedLipschitzAt (pgMap f g ((L + 2 * α)⁻¹ * β ^ m)) x :=
    Nat.find_spec hex
  have hm_least : IsLeast
      {j : ℕ | IsLocallySingleValuedLipschitzAt (pgMap f g ((L + 2 * α)⁻¹ * β ^ j)) x} m :=
    ⟨hm_mem, fun j hj ↦ not_lt.1 fun hlt ↦ Nat.find_min hex hlt hj⟩
  have hγm_pos : 0 < (L + 2 * α)⁻¹ * β ^ m := mul_pos (inv_pos.2 hlTilde_pos) (pow_pos hβ0 m)
  have hγm_lt : (L + 2 * α)⁻¹ * β ^ m < 1 / L := by
    calc (L + 2 * α)⁻¹ * β ^ m
        ≤ (L + 2 * α)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ hβ0.le hβ1.le) (inv_nonneg.2 hlTilde_pos.le)
      _ < 1 / L := by rw [mul_one, one_div]; exact inv_strictAnti₀ hL (by linarith)
  exact ⟨m, hm_least, nonempty_fbeGenHessian hreg_copy hγm_pos hγm_lt (hdom hx) hm_mem⟩

/-- Part (ii) of Lemma 3.1 at any PG iterate `x ∈ pgMap f g γ y` with
`γ > 0`: `x ∈ effDom g` and `(innerLimitingSubdiff g x).Nonempty` hold automatically, so Step (2a)
and the nonemptiness of `∂² F_{γ̃}(x)` follow without an extra subdifferential assumption. -/
theorem exists_least_ssnStepSize_of_mem_pgMap
    {O : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EReal}
    {β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh L₂ γ : ℝ}
    (hreg : IsCompositeRegular O f g L L₂) (hprox : IsProxRegularObjective g L)
    (hconst : IsPGSSNConstants β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh)
    (hγ : 0 < γ) {y x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ pgMap f g γ y) :
    ∃ m : ℕ,
      IsLeast {j : ℕ | IsLocallySingleValuedLipschitzAt (pgMap f g (lTilde⁻¹ * β ^ j)) x} m ∧
      (fbeGenHessian f g (lTilde⁻¹ * β ^ m) x).Nonempty := by
  have hx_prox : x ∈ highOrderProxOp g 2 γ (y - γ • gradient f y) := mem_pgMap_iff.1 hx
  have hx_dom : x ∈ effDom g := mem_effDom_iff.2 (apply_ne_top_of_mem_highOrderProxOp hx_prox)
  have hx_sub : (innerLimitingSubdiff g x).Nonempty := by
    refine ⟨((1 / γ) * ‖(y - γ • gradient f y) - x‖ ^ ((2 : ℝ) - 2)) •
      ((y - γ • gradient f y) - x), ?_⟩
    rw [mem_innerLimitingSubdiff_iff, map_smul]
    exact mem_limitingSubdiff_of_mem_highOrderProxOp one_lt_two hγ hx_prox
  exact exists_least_ssnStepSize_of_nonempty_subdiff hreg hprox hconst hx_dom hx_sub

private noncomputable def fin1Iso : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ :=
  { toFun := fun x ↦ x 0
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    invFun := EuclideanSpace.single 0
    left_inv := fun x ↦ by ext i; fin_cases i; simp
    right_inv := fun t ↦ by simp
    norm_map' := fun x ↦ by
      dsimp
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
      rfl }

/-- Genuine `ℝ¹` witness showing why `(innerLimitingSubdiff g x).Nonempty` is necessary when
applying Lemma 3.1(ii) at an arbitrary `x ∈ dom g` not known to come from a PG step: for
`f = 0`, `O = ℝ¹`, and `g(u) = -√|u₀| + u₀²`, Assumptions 1 and 2 hold globally and `0 ∈ dom g`,
yet `∂g(0) = ∅` and `𝒯_{3⁻¹ (1/2)^m}(0)` is never a singleton for any `m : ℕ`. -/
theorem counterexample_wellDefined_empty_subdiff :
    let O : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := 0
    let g : EuclideanSpace ℝ (Fin 1) → EReal :=
      fun u ↦ ((-Real.sqrt |u 0| + (u 0) ^ 2 : ℝ) : EReal)
    IsCompositeRegular O f g 1 0 ∧ IsProxRegularObjective g 1 ∧
      IsPGSSNConstants (1 / 2) 1 1 1 3 (1 / 2) (1 / 4) 1 2 1 2 ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ effDom g ∧ innerLimitingSubdiff g 0 = ∅ ∧
      ∀ m : ℕ, ¬ IsLocallySingleValuedLipschitzAt (pgMap f g (3⁻¹ * (1 / 2 : ℝ) ^ m)) 0 := by
  let O : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := 0
  let g : EuclideanSpace ℝ (Fin 1) → EReal :=
    fun u ↦ ((-Real.sqrt |u 0| + (u 0) ^ 2 : ℝ) : EReal)
  let L₁ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := fin1Iso.toContinuousLinearEquiv
  have hL₁_apply : ∀ u : EuclideanSpace ℝ (Fin 1), L₁ u = u 0 := fun _ ↦ rfl
  have hf_grad : ∀ u : EuclideanSpace ℝ (Fin 1), gradient f u = 0 := fun u ↦
    (hasGradientAt_iff_hasFDerivAt.2 (by rw [map_zero]; exact hasFDerivAt_const 0 u)).gradient
  have hf_hess : ∀ u : EuclideanSpace ℝ (Fin 1), fderiv ℝ (gradient f) u = 0 := fun u ↦ by
    rw [show gradient f = fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1)) from funext hf_grad]
    exact fderiv_const_apply 0
  have hg_prop : IsProperPotential g := ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hg_cont : Continuous (fun u : EuclideanSpace ℝ (Fin 1) ↦ -Real.sqrt |u 0| + (u 0) ^ 2) :=
    (Real.continuous_sqrt.comp (continuous_abs.comp L₁.continuous)).neg.add (L₁.continuous.pow 2)
  have hg_lsc : LowerSemicontinuous g :=
    (continuous_coe_real_ereal.comp hg_cont).lowerSemicontinuous
  have hg_low : ∀ u : EuclideanSpace ℝ (Fin 1), ((-1 : ℝ) : EReal) ≤ g u := fun u ↦ by
    rw [EReal.coe_le_coe_iff]
    let s : ℝ := Real.sqrt |u 0|
    have hs : (u 0) ^ 2 = s ^ 4 := by
      calc (u 0) ^ 2 = |u 0| ^ 2 := (sq_abs (u 0)).symm
        _ = (s ^ 2) ^ 2 := by rw [Real.sq_sqrt (abs_nonneg (u 0))]
        _ = s ^ 4 := by ring
    change -1 ≤ -s + (u 0) ^ 2
    rw [hs]
    linarith [show 0 ≤ (s ^ 2 - 1 / 2) ^ 2 + (s - 1 / 2) ^ 2 + 1 / 2 by positivity]
  have hreg : IsCompositeRegular O f g 1 0 := by
    rw [isCompositeRegular_iff]
    refine ⟨isOpen_univ, convex_univ, subset_univ _, zero_lt_one, le_rfl, contDiffOn_const,
      fun u _ v _ ↦ by simp [hf_grad], fun u _ v _ ↦ by simp [hf_hess],
      hg_prop, hg_lsc, -1, fun u ↦ by simpa [compositeObj_apply, f] using hg_low u⟩
  have hthresh : highOrderProxThreshold g 2 = ⊤ :=
    highOrderProxThreshold_eq_top_of_bddBelow two_pos hg_low
  have hsub_empty : innerLimitingSubdiff g 0 = ∅ := by
    let g₀ : EuclideanSpace ℝ (Fin 1) → EReal := fun u ↦ ((-Real.sqrt |u 0| : ℝ) : EReal)
    have hsub0 : innerLimitingSubdiff g₀ 0 = ∅ :=
      counterexample_prop_proxmap_empty_subdiff.2.2.2.2.2.1
    have hsq_c1 : ContDiffAt ℝ 1 (fun u : EuclideanSpace ℝ (Fin 1) ↦ (u 0) ^ 2) 0 :=
      (L₁.contDiff.pow 2).contDiffAt
    have hg_eq : g = fun u ↦ g₀ u + (((u 0) ^ 2 : ℝ) : EReal) := by
      funext u; dsimp only [g, g₀]; rw [← EReal.coe_add]
    have hderiv0 : fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 1) ↦ (u 0) ^ 2) 0 = 0 := by
      have hhas : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 1) ↦ L₁ u ^ 2)
          ((2 • L₁ 0 ^ (2 - 1)) • L₁) 0 := (L₁.hasFDerivAt (x := 0)).pow 2
      have hzero : ((2 • L₁ 0 ^ (2 - 1)) • L₁) = 0 := by simp [hL₁_apply]
      exact (hzero ▸ hhas).fderiv
    ext v
    rw [mem_innerLimitingSubdiff_iff, hg_eq, mem_limitingSubdiff_add_coe_iff_of_contDiffAt hsq_c1,
      hderiv0, sub_zero, ← mem_innerLimitingSubdiff_iff, hsub0]
  have hprox : IsProxRegularObjective g 1 := by
    rw [isProxRegularObjective_iff]
    refine ⟨fun x _ ↦ ?_, by rw [hthresh]; exact le_top⟩
    by_cases hx0 : x 0 = 0
    · have hx_eq0 : x = 0 := by ext i; fin_cases i; exact hx0
      subst hx_eq0
      refine ⟨hg_lsc.isLocallyLowerSemicontinuousAt (hg_prop.ne_bot 0) (EReal.coe_ne_top _),
        fun v hv ↦ False.elim (by rw [hsub_empty] at hv; exact hv)⟩
    · have hsqrt_c2 : ContDiffAt ℝ 2 (fun u : EuclideanSpace ℝ (Fin 1) ↦ Real.sqrt |u 0|) x := by
        rcases lt_or_gt_of_ne hx0 with hlt | hgt
        · have hev : (fun u : EuclideanSpace ℝ (Fin 1) ↦ Real.sqrt |u 0|) =ᶠ[𝓝 x]
              fun u ↦ Real.sqrt (-L₁ u) :=
            Filter.eventually_of_mem ((isOpen_Iio.preimage L₁.continuous).mem_nhds hlt)
              fun u hu ↦ by dsimp only; rw [← hL₁_apply u, abs_of_neg hu]
          exact ((Real.contDiffAt_sqrt (by rw [hL₁_apply]; linarith : (-L₁ x) ≠ 0)).comp x
            L₁.contDiff.neg.contDiffAt).congr_of_eventuallyEq hev
        · have hev : (fun u : EuclideanSpace ℝ (Fin 1) ↦ Real.sqrt |u 0|) =ᶠ[𝓝 x]
              fun u ↦ Real.sqrt (L₁ u) :=
            Filter.eventually_of_mem ((isOpen_Ioi.preimage L₁.continuous).mem_nhds hgt)
              fun u hu ↦ by dsimp only; rw [← hL₁_apply u, abs_of_pos hu]
          exact ((Real.contDiffAt_sqrt hx0).comp x L₁.contDiff.contDiffAt).congr_of_eventuallyEq
            hev
      have hc2 : ContDiffAt ℝ 2
          (fun u : EuclideanSpace ℝ (Fin 1) ↦ -Real.sqrt |u 0| + (u 0) ^ 2) x :=
        hsqrt_c2.neg.add (L₁.contDiff.pow 2).contDiffAt
      exact isProxRegularAt_of_localLipschitz_fderiv
        ((hc2.eventually (by decide)).mono fun _ hz ↦ hz.differentiableAt (by norm_num))
        (hc2.fderiv_right (m := 1) le_rfl).locallyLipschitzAt
  have hconst : IsPGSSNConstants (1 / 2) 1 1 1 3 (1 / 2) (1 / 4) 1 2 1 2 := by
    rw [isPGSSNConstants_iff]; norm_num
  refine ⟨hreg, hprox, hconst, mem_effDom_iff.2 (EReal.coe_ne_top _), hsub_empty,
    fun m hsingle ↦ ?_⟩
  let γ : ℝ := 3⁻¹ * (1 / 2 : ℝ) ^ m
  have hγ_pos : 0 < γ := by positivity
  have hγ_le : γ ≤ 1 / 3 := by
    have hp : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    dsimp only [γ]; linarith
  have hγ_lt : ENNReal.ofReal γ < highOrderProxThreshold g 2 := by
    rw [hthresh]; exact ENNReal.coe_lt_top
  obtain ⟨U, hU, _, t, ht_eq, _⟩ := isLocallySingleValuedLipschitzAt_iff.1 hsingle
  have hsub : (pgMap f g γ 0).Subsingleton := by
    rw [ht_eq 0 (mem_of_mem_nhds hU)]; exact Set.subsingleton_singleton
  obtain ⟨z, hz⟩ := nonempty_highOrderProxOp hg_prop hg_lsc one_lt_two hγ_pos hγ_lt 0
  have hz_pg : z ∈ pgMap f g γ 0 := by simpa [pgMap_def, hf_grad] using hz
  let w : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (γ ^ 2)
  have hw0 : w 0 = γ ^ 2 := by simp [w]
  have hobj_w : highOrderProxObj g 2 γ 0 w < highOrderProxObj g 2 γ 0 0 := by
    rw [highOrderProxObj_apply, highOrderProxObj_apply, zero_sub, norm_neg, Real.rpow_two,
      ← EReal.coe_add, zero_sub, norm_neg, norm_zero, Real.rpow_two, zero_pow two_ne_zero,
      zero_div, EReal.coe_zero, add_zero]
    dsimp only [g]
    rw [EReal.coe_lt_coe_iff]
    have hnorm_w : ‖w‖ = γ ^ 2 := by
      rw [← fin1Iso.norm_map, Real.norm_eq_abs]; change |w 0| = γ ^ 2
      rw [hw0, abs_of_nonneg (sq_nonneg γ)]
    change (-Real.sqrt |w 0| + (w 0) ^ 2) + ‖w‖ ^ 2 / (2 * γ) < -Real.sqrt |0| + (0 : ℝ) ^ 2
    rw [hw0, hnorm_w, abs_zero, Real.sqrt_zero, abs_of_nonneg (sq_nonneg γ),
      Real.sqrt_sq hγ_pos.le, neg_zero, zero_pow two_ne_zero, add_zero]
    have hsimp : (-γ + (γ ^ 2) ^ 2) + (γ ^ 2) ^ 2 / (2 * γ) =
        γ * (-1 + γ ^ 3 + γ ^ 2 / 2) := by field_simp [hγ_pos.ne']
    rw [hsimp]
    exact mul_neg_of_pos_of_neg hγ_pos (by nlinarith)
  have hz_ne0 : z ≠ 0 := fun hz0 ↦
    not_le_of_gt hobj_w (hz0 ▸ hz.2.2.le.trans (highOrderMoreauEnv_le g 2 γ 0 w))
  have hneg_z_prox : -z ∈ highOrderProxOp g 2 γ 0 := by
    have hobj_neg : ∀ u : EuclideanSpace ℝ (Fin 1),
        highOrderProxObj g 2 γ 0 (-u) = highOrderProxObj g 2 γ 0 u := fun u ↦ by
      rw [highOrderProxObj_apply, highOrderProxObj_apply]
      congr 1
      · change ((-Real.sqrt |(-u) 0| + ((-u) 0) ^ 2 : ℝ) : EReal) =
          ((-Real.sqrt |u 0| + (u 0) ^ 2 : ℝ) : EReal)
        simp [abs_neg]
      · simp [zero_sub, norm_neg]
    rw [mem_highOrderProxOp_iff, hobj_neg]; exact mem_highOrderProxOp_iff.1 hz
  have heq : z = -z := hsub hz_pg (by simpa [pgMap_def, hf_grad] using hneg_z_prox)
  have h2z : (2 : ℝ) • z = 0 := by rw [two_smul]; nth_rw 2 [heq]; simp
  exact hz_ne0 ((smul_eq_zero.1 h2z).resolve_left two_ne_zero)

/-- Step (2b) of Algorithm 1: the compact closed-ball quadratic subproblem attains a minimizer
`d` whenever `0 ≤ ς`. -/
theorem exists_isMinOn_ssnSubproblemObj
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : EuclideanSpace ℝ (Fin n) → EReal)
    {γTilde τ σ ϱ ς : ℝ} (hς : 0 ≤ ς) (x : EuclideanSpace ℝ (Fin n))
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    ∃ d ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (ς * ‖pgResidual f g γTilde x‖ ^ ϱ),
      IsMinOn (ssnSubproblemObj f g γTilde τ σ x H)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (ς * ‖pgResidual f g γTilde x‖ ^ ϱ))
        d := by
  let R : ℝ := ς * ‖pgResidual f g γTilde x‖ ^ ϱ
  have hR_nn : 0 ≤ R := mul_nonneg hς (Real.rpow_nonneg (norm_nonneg _) ϱ)
  have hcont : Continuous (ssnSubproblemObj f g γTilde τ σ x H) := by
    rw [show ssnSubproblemObj f g γTilde τ σ x H = fun d ↦
        (1 / 2 : ℝ) * ⟪d, (H + (‖pgResidual f g γTilde x‖ ^ τ * σ) •
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) d⟫ +
        ⟪hessianShift f γTilde x (pgResidual f g γTilde x), d⟫ by
      funext d; exact ssnSubproblemObj_def f g γTilde τ σ x H d]
    exact (continuous_const.mul (continuous_id.inner
      ((H + (‖pgResidual f g γTilde x‖ ^ τ * σ) • ContinuousLinearMap.id ℝ _).continuous))).add
      (continuous_const.inner continuous_id)
  exact (isCompact_closedBall 0 R).exists_isMinOn ⟨0, Metric.mem_closedBall_self hR_nn⟩
    hcont.continuousOn

/-- Part (iii) of Lemma 3.1: Step (2c) terminates at a least integer
`l : ℕ` whenever `pgResidual f g γTilde x = 0 → d = 0` (automatic in Step (2b) since `0 < ϱ`). -/
theorem exists_least_ssnLineSearch
    {O : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EReal} {L L₂ β γTilde : ℝ}
    (hreg : IsCompositeRegular O f g L L₂) (hprox : IsProxRegularObjective g L)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hγTilde : 0 < γTilde) (hγTilde_inv : γTilde < 1 / L)
    {x d : EuclideanSpace ℝ (Fin n)} (hx : x ∈ effDom g)
    (hd : pgResidual f g γTilde x = 0 → d = 0) :
    ∃ l : ℕ, IsLeast {j : ℕ | IsSSNLineSearchAccepted O f g β L γTilde x d j} l := by
  have hreg_copy := hreg
  rw [isCompositeRegular_iff] at hreg; rw [isProxRegularObjective_iff] at hprox
  rcases hreg with ⟨hO, hconv, hdom, hL, _, hfc2, hlip, _, hg_prop, hg_lsc, _⟩
  have hxO : x ∈ O := hdom hx
  have hex : ∃ j : ℕ, IsSSNLineSearchAccepted O f g β L γTilde x d j := by
    by_cases hr0 : pgResidual f g γTilde x = 0
    · refine ⟨0, isSSNLineSearchAccepted_iff.2 ⟨?_, ?_⟩⟩
      · simpa [ssnTrialPoint_zero, hd hr0] using hxO
      · simp [ssnTrialPoint_zero, hd hr0, hr0]
    · have hγ_lt : ENNReal.ofReal γTilde < highOrderProxThreshold g 2 :=
        ((ENNReal.ofReal_lt_ofReal_iff (one_div_pos.2 hL)).2 hγTilde_inv).trans_le hprox.2
      have hne_pg : (highOrderProxOp g 2 γTilde (x - γTilde • gradient f x)).Nonempty :=
        nonempty_highOrderProxOp hg_prop hg_lsc one_lt_two hγTilde hγ_lt
          (x - γTilde • gradient f x)
      let z : EuclideanSpace ℝ (Fin n) := pgSelection f g γTilde x
      have hz_pg : z ∈ pgMap f g γTilde x := mem_pgMap_iff.2 (by
        dsimp only [z]; rw [pgSelection_def]; exact proxSelection_mem hne_pg)
      have hz_dom : z ∈ effDom g :=
        mem_effDom_iff.2 (apply_ne_top_of_mem_highOrderProxOp (mem_pgMap_iff.1 hz_pg))
      have hz_O : z ∈ O := hdom hz_dom
      have hF_z := toReal_forwardBackwardEnvelope_le_compositeObj f hg_prop hγTilde hγ_lt hz_dom
      have hdesc := compositeObj_le_forwardBackwardEnvelope_sub hconv hO hdom
        (hfc2.of_le one_le_two) hlip hg_prop hγTilde hxO hz_pg
      have hz_sub_x : z - x = -(γTilde • pgResidual f g γTilde x) := by
        dsimp only [z]; rw [pgResidual_def, smul_inv_smul₀ hγTilde.ne']; abel
      have hnorm_eq : ‖z - x‖ ^ 2 = γTilde ^ 2 * ‖pgResidual f g γTilde x‖ ^ 2 := by
        rw [hz_sub_x, norm_neg, norm_smul, Real.norm_of_nonneg hγTilde.le, mul_pow]
      have hcoef : ((1 - γTilde * L) / (2 * γTilde)) * ‖z - x‖ ^ 2 =
          ((γTilde - γTilde ^ 2 * L) / 2) * ‖pgResidual f g γTilde x‖ ^ 2 := by
        rw [hnorm_eq]; field_simp [hγTilde.ne']
      have hγL : γTilde * L < 1 :=
        (mul_lt_mul_of_pos_right hγTilde_inv hL).trans_eq (one_div_mul_cancel hL.ne')
      have hdrop_pos : 0 < ((γTilde - γTilde ^ 2 * L) / 4) * ‖pgResidual f g γTilde x‖ ^ 2 := by
        have h1 : 0 < γTilde - γTilde ^ 2 * L := by nlinarith
        have h2 : 0 < ‖pgResidual f g γTilde x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hr0)
        positivity
      have hlt_z : (forwardBackwardEnvelope f g γTilde z).toReal <
          (forwardBackwardEnvelope f g γTilde x).toReal -
            ((γTilde - γTilde ^ 2 * L) / 4) * ‖pgResidual f g γTilde x‖ ^ 2 := by linarith
      have hlim_pow : Tendsto (fun j : ℕ ↦ β ^ j) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1
      have hlim_y : Tendsto (fun j : ℕ ↦ ssnTrialPoint f g β γTilde x d j) atTop (𝓝 z) := by
        rw [show (fun j : ℕ ↦ ssnTrialPoint f g β γTilde x d j) =
            fun j ↦ (β ^ j) • (x + d) + (1 - β ^ j) • z from funext fun j ↦
          ssnTrialPoint_def f g β γTilde x d j]
        simpa using (hlim_pow.smul_const (x + d)).add
          (((tendsto_const_nhds (x := (1 : ℝ))).sub hlim_pow).smul_const z)
      have hev_O := hlim_y.eventually (hO.mem_nhds hz_O)
      have hev_fbe : ∀ᶠ j in atTop,
          (forwardBackwardEnvelope f g γTilde (ssnTrialPoint f g β γTilde x d j)).toReal ≤
            (forwardBackwardEnvelope f g γTilde x).toReal -
              ((γTilde - γTilde ^ 2 * L) / 4) * ‖pgResidual f g γTilde x‖ ^ 2 :=
        (((continuousAt_toReal_forwardBackwardEnvelope hreg_copy hγTilde hγ_lt hz_O).tendsto.comp
          hlim_y).eventually (gt_mem_nhds hlt_z)).mono fun _ hj ↦ hj.le
      obtain ⟨j₀, hj₀_O, hj₀_fbe⟩ := (hev_O.and hev_fbe).exists
      exact ⟨j₀, isSSNLineSearchAccepted_iff.2 ⟨hj₀_O, hj₀_fbe⟩⟩
  classical
  let l : ℕ := Nat.find hex
  exact ⟨l, Nat.find_spec hex, fun j hj ↦ not_lt.1 fun hlt ↦ Nat.find_min hex hlt hj⟩

/-- Corollary of `exists_least_ssnLineSearch` using the Step (2b) trust-region ball hypothesis
`d ∈ closedBall 0 (ς * ‖ℛ_{γ̃}(x)‖^ϱ)` with `ϱ > 0`. -/
theorem exists_least_ssnLineSearch_of_mem_closedBall
    {O : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EReal} {L L₂ β γTilde τ ϱ ς : ℝ}
    (hreg : IsCompositeRegular O f g L L₂) (hprox : IsProxRegularObjective g L)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hγTilde : 0 < γTilde) (hγTilde_inv : γTilde < 1 / L)
    (hϱ : 0 < ϱ) {x d : EuclideanSpace ℝ (Fin n)} (hx : x ∈ effDom g)
    (_hlip : IsLocallySingleValuedLipschitzAt (pgMap f g γTilde) x)
    (hd : d ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n))
      (ς * ‖pgResidual f g γTilde x‖ ^ ϱ)) :
    ∃ l : ℕ, IsLeast {j : ℕ | IsSSNLineSearchAccepted O f g β L γTilde x d j} l := by
  have _ := τ
  exact exists_least_ssnLineSearch hreg hprox hβ0 hβ1 hγTilde hγTilde_inv hx fun hr0 ↦ by
    simpa [hr0, hϱ.ne'] using hd

private structure PGSSNState (n : ℕ) where
  y : EuclideanSpace ℝ (Fin n)
  x : EuclideanSpace ℝ (Fin n)
  yNext : EuclideanSpace ℝ (Fin n)
  d : EuclideanSpace ℝ (Fin n)
  γ : ℝ
  γTilde : ℝ
  σ : ℝ
  ς : ℝ
  H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)
  m : ℕ
  l : ℕ

private lemma exists_pgSSNStep_state
    {O : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EReal}
    {β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh L₂ : ℝ}
    (hreg : IsCompositeRegular O f g L L₂) (hprox : IsProxRegularObjective g L)
    (hconst : IsPGSSNConstants β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh)
    (y : EuclideanSpace ℝ (Fin n)) (hy : y ∈ O) :
    ∃ s : PGSSNState n, s.y = y ∧ s.yNext ∈ O ∧
      IsPGSSNStep O f g β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh
        s.y s.x s.yNext s.d s.γ s.γTilde s.σ s.ς s.H s.m s.l := by
  have hconst_copy := hconst
  rw [isPGSSNConstants_iff] at hconst
  rcases hconst with ⟨hβ0, hβ1, hα, _, rfl, _, _, hϱ, _, hςLow, hςHigh, hσLow, hσHigh⟩
  have hL : 0 < L := (isCompositeRegular_iff.1 hreg).2.2.2.1
  let γ : ℝ := 1 / (L + α)
  obtain ⟨hγ_mem, hpg_ne, hpg_all⟩ := pgStep_wellDefined hreg hprox hconst_copy hy
  let x : EuclideanSpace ℝ (Fin n) := pgSelection f g γ y
  have hx_mem : x ∈ pgMap f g γ y := mem_pgMap_iff.2 (by
    dsimp only [x]; rw [pgSelection_def]
    exact proxSelection_mem (congrFun (pgMap_def f g γ) y ▸ hpg_ne))
  obtain ⟨hx_dom, hx_sub, hx_desc⟩ := hpg_all x hx_mem
  obtain ⟨m, hm_least, hH_ne⟩ :=
    exists_least_ssnStepSize_of_nonempty_subdiff hreg hprox hconst_copy hx_dom hx_sub
  let γTilde : ℝ := (L + 2 * α)⁻¹ * β ^ m
  obtain ⟨H, hH_mem⟩ := hH_ne
  have hγTilde_pos : 0 < γTilde := mul_pos (inv_pos.2 (by linarith)) (pow_pos hβ0 m)
  have hγTilde_inv : γTilde < 1 / L := by
    calc γTilde ≤ (L + 2 * α)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ hβ0.le hβ1.le) (inv_nonneg.2 (by linarith))
      _ < 1 / L := by rw [mul_one, one_div]; exact inv_strictAnti₀ hL (by linarith)
  obtain ⟨d, hd_ball, hd_min⟩ :=
    exists_isMinOn_ssnSubproblemObj f g hςLow.le x H (γTilde := γTilde) (τ := τ) (σ := σLow)
      (ϱ := ϱ)
  obtain ⟨l, hl_least⟩ := exists_least_ssnLineSearch_of_mem_closedBall (τ := τ) hreg hprox hβ0 hβ1
    hγTilde_pos hγTilde_inv hϱ hx_dom hm_least.1 hd_ball
  let yNext : EuclideanSpace ℝ (Fin n) := ssnTrialPoint f g β γTilde x d l
  have hyNext_O : yNext ∈ O := (isSSNLineSearchAccepted_iff.1 hl_least.1).1
  refine ⟨⟨y, x, yNext, d, γ, γTilde, σLow, ςLow, H, m, l⟩, rfl, hyNext_O, ?_⟩
  rw [isPGSSNStep_def]
  exact ⟨hy, hγ_mem, hx_mem, hx_desc, rfl, hm_least, hH_mem,
    ⟨le_rfl, hσHigh.le⟩, ⟨le_rfl, hςHigh.le⟩, hd_ball, hd_min, hl_least, rfl⟩

/-- Complete constructive existence of an infinite `PGSSN` run (Lemma 3.1,
`Final_version.tex:509-530`) starting from any initial point `y₀ ∈ O` under Assumptions 1 and 2. -/
theorem exists_pgSSNRun
    {O : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EReal}
    {β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh L₂ : ℝ}
    (hreg : IsCompositeRegular O f g L L₂) (hprox : IsProxRegularObjective g L)
    (hconst : IsPGSSNConstants β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh)
    {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀ : y₀ ∈ O) :
    ∃ x y d : ℕ → EuclideanSpace ℝ (Fin n),
      ∃ γ γTilde σ ς : ℕ → ℝ,
        ∃ H : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
          ∃ m l : ℕ → ℕ,
            y 0 = y₀ ∧
            IsPGSSNRun O f g β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh
              x y d γ γTilde σ ς H m l := by
  classical
  let nextState : {y : EuclideanSpace ℝ (Fin n) // y ∈ O} → PGSSNState n :=
    fun p ↦ Classical.choose (exists_pgSSNStep_state hreg hprox hconst p.1 p.2)
  have hnext : ∀ p : {y : EuclideanSpace ℝ (Fin n) // y ∈ O},
      (nextState p).y = p.1 ∧ (nextState p).yNext ∈ O ∧
      IsPGSSNStep O f g β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh
        (nextState p).y (nextState p).x (nextState p).yNext (nextState p).d
        (nextState p).γ (nextState p).γTilde (nextState p).σ (nextState p).ς
        (nextState p).H (nextState p).m (nextState p).l :=
    fun p ↦ Classical.choose_spec (exists_pgSSNStep_state hreg hprox hconst p.1 p.2)
  let seq : ℕ → {y : EuclideanSpace ℝ (Fin n) // y ∈ O} :=
    Nat.rec ⟨y₀, hy₀⟩ fun _ p ↦ ⟨(nextState p).yNext, (hnext p).2.1⟩
  refine ⟨fun k ↦ (nextState (seq k)).x, fun k ↦ (seq k).1, fun k ↦ (nextState (seq k)).d,
    fun k ↦ (nextState (seq k)).γ, fun k ↦ (nextState (seq k)).γTilde,
    fun k ↦ (nextState (seq k)).σ, fun k ↦ (nextState (seq k)).ς,
    fun k ↦ (nextState (seq k)).H, fun k ↦ (nextState (seq k)).m, fun k ↦ (nextState (seq k)).l,
    rfl, isPGSSNRun_iff.2 ⟨hconst, fun k ↦ ?_⟩⟩
  have hstep := (hnext (seq k)).2.2
  rw [(hnext (seq k)).1] at hstep
  simpa [show (seq (k + 1)).1 = (nextState (seq k)).yNext from rfl] using hstep

end Papers.arxiv_2509_05765
