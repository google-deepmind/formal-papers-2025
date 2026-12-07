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

public import Papers.arxiv_2509_05765.Defs

import PaperLib.Optimization.VariationalAnalysis.ClarkeInverse
import PaperLib.Optimization.VariationalAnalysis.ForwardBackwardEnvelope
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Variational Preliminaries, Forward-Backward Envelope Calculus, and Metric Subregularity

This module formalizes Section 2 of Yuqia Wu, Pengcheng Wu, Yaohua Hu, Shaohua Pan, and Xiaoqi
Yang, *A Globalized Semismooth Newton Method for Prox-regular Optimization Problems*
(`arXiv:2509.05765v1`), under standard Lean axioms.

## Main declarations

- `hessianShift_symm`, `norm_fderiv_gradient_le`, `norm_hessianShift_le`,
  `one_sub_mul_norm_le_norm_hessianShift_apply`, `bijective_hessianShift`: symmetry, norm bounds,
  coercivity, and invertibility of `Q_γ(x) = I - γ ∇²f(x)` on `O`.
- `isLStationaryPoint_iff_zero_mem_limitingSubdiff`,
  `isLStationaryPoint_iff_zero_mem_innerLimitingSubdiff`: equivalence between `L`-stationarity and
  criticality `0 ∈ ∂F(x)` (`Final_version.tex:182`).
- `isProxRegularAt_iff_uniform_quad_minorant`,
  `exists_proxOp_singleValued_lipschitz_monotone_around`,
  `counterexample_prop_proxmap_empty_subdiff`: uniform minorant characterization and local
  single-valued Lipschitz monotonicity of `𝒫_γ h`, paired with the `-√|x_0|` counterexample when
  `∂h(x̄) = ∅`.
- `forwardBackwardEnvelope_le_compositeObj`, `toReal_forwardBackwardEnvelope_le_compositeObj`,
  `compositeObj_le_forwardBackwardEnvelope_sub`,
  `counterexample_lemma_pgDescent_disconnected_domain`: FBE majorization and proximal-gradient
  decrease on open convex domains, paired with the disconnected-domain counterexample.
- `isLocallySingleValuedLipschitzAt_pgMap_iff_proxOp`,
  `hasStrictFDerivAt_toReal_forwardBackwardEnvelope_of_pgMap_singleValued`,
  `exists_pgMap_singleValued_lipschitz_and_fderiv_fbe`,
  `clarkeJacobian_pgResidual_eq_and_symmetric`: local diffeomorphism transfer, `C¹` smoothness of
  `F_γ`, symmetry of `∂_C 𝒫_γ g`, and Clarke Jacobian of `ℛ_γ`.
- `isMetricallySubregularAt_pgResidual_iff_fbeSubdiff`,
  `exists_quadGrowth_forwardBackwardEnvelope_of_subregular`,
  `vecSupport_toEuclideanLin_eq`, `vecSupport_toEuclideanLin_eq_of_lt_div`: metric subregularity
  equivalence, quadratic growth of `F_γ`, and support stability.
-/

public section

namespace Papers.arxiv_2509_05765

open Filter Set VariationalAnalysis
open scoped Topology ENNReal NNReal RealInnerProductSpace

variable {n : ℕ}

/-! ### Curvature Operator `Q_γ` and `L`-Stationarity Equivalence -/

private lemma fderiv_eq_innerSL_gradient {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {x : H}
    (hf : DifferentiableAt ℝ f x) : fderiv ℝ f x = innerSL ℝ (gradient f x) :=
  ((hasGradientAt_iff_hasFDerivAt.1 hf.hasGradientAt).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ rfl)).fderiv

/-- Symmetry of the curvature operator `Q_γ(x) = I - γ ∇²f(x)` on the open `C²` domain `O`. -/
theorem hessianShift_symm {O : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hO : IsOpen O) (hf : ContDiffOn ℝ 2 f O) (γ : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ O) (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪hessianShift f γ x u, v⟫ = ⟪u, hessianShift f γ x v⟫ := by
  have hfc2 : ContDiffAt ℝ 2 f x := hf.contDiffAt (hO.mem_nhds hx)
  have hf_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hfc2.eventually (by decide)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
  have hH : DifferentiableAt ℝ (gradient f) x :=
    (hfc2.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hsym : ⟪fderiv ℝ (gradient f) x u, v⟫ = ⟪u, fderiv ℝ (gradient f) x v⟫ :=
    TauCeti.isSymmetric_of_hasFDerivAt_gradient hf_ev hH.hasFDerivAt u v
  simp only [hessianShift_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right]
  rw [hsym]

/-- Operator-norm bound `‖∇²f(x)‖ ≤ L` on an open set `O` where `∇f` is `L`-Lipschitz. -/
theorem norm_fderiv_gradient_le {O : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ} (hO : IsOpen O) (hL : 0 ≤ L)
    (hlip : ∀ u ∈ O, ∀ v ∈ O, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ O) : ‖fderiv ℝ (gradient f) x‖ ≤ L := by
  have hlipOn : LipschitzOnWith L.toNNReal (gradient f) O :=
    LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ by
      simpa [dist_eq_norm, Real.coe_toNNReal L hL] using hlip u hu v hv
  simpa [Real.coe_toNNReal L hL] using norm_fderiv_le_of_lipschitzOn ℝ (hO.mem_nhds hx) hlipOn

/-- Operator-norm upper bound `‖Q_γ(x)‖ ≤ 1 + γ L` for `x ∈ O` and `γ ≥ 0`. -/
theorem norm_hessianShift_le {O : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L γ : ℝ} (hO : IsOpen O) (hL : 0 ≤ L) (hγ : 0 ≤ γ)
    (hlip : ∀ u ∈ O, ∀ v ∈ O, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ O) : ‖hessianShift f γ x‖ ≤ 1 + γ * L := by
  rw [hessianShift_def]
  refine (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le ?_)
  rw [norm_smul, Real.norm_of_nonneg hγ]
  exact mul_le_mul_of_nonneg_left (norm_fderiv_gradient_le hO hL hlip hx) hγ

/-- Coercivity lower bound `(1 - γ L) ‖v‖ ≤ ‖Q_γ(x) v‖` for `x ∈ O` and `γ ≥ 0`. -/
theorem one_sub_mul_norm_le_norm_hessianShift_apply {O : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L γ : ℝ} (hO : IsOpen O) (hL : 0 ≤ L) (hγ : 0 ≤ γ)
    (hlip : ∀ u ∈ O, ∀ v ∈ O, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ O) (v : EuclideanSpace ℝ (Fin n)) :
    (1 - γ * L) * ‖v‖ ≤ ‖hessianShift f γ x v‖ := by
  have h1 := norm_sub_norm_le v (γ • fderiv ℝ (gradient f) x v)
  have h2 : ‖γ • fderiv ℝ (gradient f) x v‖ ≤ γ * (L * ‖v‖) := by
    rw [norm_smul, Real.norm_of_nonneg hγ]
    exact mul_le_mul_of_nonneg_left (((fderiv ℝ (gradient f) x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_gradient_le hO hL hlip hx) (norm_nonneg v))) hγ
  rw [hessianShift_apply]; linarith

/-- Bijectivity of `Q_γ(x) = I - γ ∇²f(x)` on `ℝⁿ` whenever `x ∈ O`, `0 ≤ γ`, and `γ * L < 1`. -/
theorem bijective_hessianShift {O : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L γ : ℝ} (hO : IsOpen O) (hL : 0 ≤ L) (hγ : 0 ≤ γ)
    (hγL : γ * L < 1) (hlip : ∀ u ∈ O, ∀ v ∈ O, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ O) : Function.Bijective (hessianShift f γ x) := by
  have hinj : Function.Injective (hessianShift f γ x) := fun u v huv ↦ by
    have h0 : hessianShift f γ x (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have hlb := one_sub_mul_norm_le_norm_hessianShift_apply hO hL hγ hlip hx (u - v)
    rw [h0, norm_zero] at hlb
    exact sub_eq_zero.1 (norm_eq_zero.1
      (le_antisymm (nonpos_of_mul_nonpos_right hlb (sub_pos.2 hγL)) (norm_nonneg _)))
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

/-- Equivalence between `L`-stationarity of `x` and criticality `0 ∈ ∂F(x)` in the dual limiting
subdifferential under standing composite regularity and prox-regularity of `g`. -/
theorem isLStationaryPoint_iff_zero_mem_limitingSubdiff
    {O : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EReal} {L L₂ : ℝ}
    (hreg : IsCompositeRegular O f g L L₂) (hprox : IsProxRegularObjective g L)
    {x : EuclideanSpace ℝ (Fin n)} :
    IsLStationaryPoint f g x ↔
      (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ∈ limitingSubdiff (compositeObj f g) x := by
  rw [isCompositeRegular_iff] at hreg; rw [isProxRegularObjective_iff] at hprox
  rcases hreg with ⟨hO, _, hdom, hL, _, hfc2, _, _, hg_prop, hg_lsc, _⟩
  have hcomp_eq : compositeObj f g = fun y ↦ g y + (f y : EReal) := by
    funext y; simp [compositeObj_apply, add_comm]
  constructor
  · rw [isLStationaryPoint_iff]; rintro ⟨γ, hγ, h0⟩
    have hx_pg : x ∈ highOrderProxOp g 2 γ (x - γ • gradient f x) := by
      simpa using (zero_mem_pgResidualSet_iff hγ.ne').1 h0
    have hx_dom : x ∈ effDom g := mem_effDom_iff.2 (apply_ne_top_of_mem_highOrderProxOp hx_pg)
    have hfc1 : ContDiffAt ℝ 1 f x := (hfc2.contDiffAt (hO.mem_nhds (hdom hx_dom))).of_le one_le_two
    have hmem := mem_limitingSubdiff_of_mem_highOrderProxOp one_lt_two hγ hx_pg
    have hvec : ((1 / γ) * ‖(x - γ • gradient f x) - x‖ ^ ((2 : ℝ) - 2)) •
        innerSL ℝ ((x - γ • gradient f x) - x) = -innerSL ℝ (gradient f x) := by
      rw [sub_self, Real.rpow_zero, mul_one, show (x - γ • gradient f x) - x =
        -(γ • gradient f x) by abel, map_neg, map_smul, smul_neg, smul_smul]
      field_simp [hγ.ne']; exact neg_inj.2 (one_smul _ _)
    rw [hcomp_eq, mem_limitingSubdiff_add_coe_iff_of_contDiffAt hfc1, zero_sub,
      fderiv_eq_innerSL_gradient (hfc1.differentiableAt one_ne_zero)]
    rwa [hvec] at hmem
  · intro h0
    have hx_dom : x ∈ effDom g := compositeObj_ne_top_iff.1 (ne_top_of_mem_limitingSubdiff h0)
    have hx_top : g x ≠ ⊤ := mem_effDom_iff.1 hx_dom
    have hx_bot : g x ≠ ⊥ := hg_prop.ne_bot x
    have hfc1 : ContDiffAt ℝ 1 f x := (hfc2.contDiffAt (hO.mem_nhds (hdom hx_dom))).of_le one_le_two
    rw [hcomp_eq, mem_limitingSubdiff_add_coe_iff_of_contDiffAt hfc1, zero_sub,
      fderiv_eq_innerSL_gradient (hfc1.differentiableAt one_ne_zero)] at h0
    have hv : -gradient f x ∈ innerLimitingSubdiff g x := by
      rw [mem_innerLimitingSubdiff_iff, map_neg]; exact h0
    have hthresh : 0 < highOrderProxThreshold g 2 :=
      (ENNReal.ofReal_pos.2 (one_div_pos.2 hL)).trans_le hprox.2
    let r : ℝ := ‖-gradient f x‖ + 1
    obtain ⟨ε, hε, ρ, hρ, _, hminor⟩ :=
      (isProxRegularAt_iff_uniform_minorant hg_prop hg_lsc hthresh hx_top).1
        (hprox.1 x hx_dom) r (by positivity)
    have hvS : -gradient f x ∈ innerLimitingSubdiff g x ∩ Metric.closedBall 0 r :=
      ⟨hv, by rw [Metric.mem_closedBall, dist_zero_right]; dsimp [r]; linarith⟩
    have hgx_lt : g x < (((g x).toReal + ε : ℝ) : EReal) := by
      conv_lhs => rw [← EReal.coe_toReal hx_top hx_bot]
      exact EReal.coe_lt_coe_iff.2 (by linarith)
    let u : EuclideanSpace ℝ (Fin n) := x - ρ • gradient f x
    have hmin : IsMinOn (highOrderProxObj g 2 ρ u) univ x := isMinOn_univ_iff.2 fun x' ↦ by
      by_cases hx'x : x' = x
      · subst hx'x; exact le_rfl
      · by_cases hx'_top : g x' = ⊤
        · simp [highOrderProxObj_apply, hx'_top]
        · have hx'_bot : g x' ≠ ⊥ := hg_prop.ne_bot x'
          have hlt := hminor x (-gradient f x) hv (by simp [hε])
            ⟨⟨-gradient f x, hvS⟩, by rw [Metric.infDist_zero_of_mem hvS]; exact hε⟩ hgx_lt x' hx'x
          rw [← EReal.coe_toReal hx'_top hx'_bot, EReal.coe_lt_coe_iff] at hlt
          rw [highOrderProxObj_apply, highOrderProxObj_apply, Real.rpow_two, Real.rpow_two,
            ← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_toReal hx'_top hx'_bot,
            ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
          have hnorm : ‖u - x'‖ ^ 2 - ‖u - x‖ ^ 2 =
              -2 * ρ * ⟪-gradient f x, x' - x⟫ + ‖x' - x‖ ^ 2 := by
            rw [show u - x' = (u - x) - (x' - x) by abel, norm_sub_sq_real,
              show u - x = -(ρ • gradient f x) by dsimp [u]; abel,
              inner_neg_left, real_inner_smul_left, inner_neg_left]; ring
          have hpen : ‖u - x'‖ ^ 2 / (2 * ρ) - ‖u - x‖ ^ 2 / (2 * ρ) =
              -⟪-gradient f x, x' - x⟫ + (1 / (2 * ρ)) * ‖x' - x‖ ^ 2 := by
            rw [← sub_div, hnorm]; field_simp [hρ.ne']
          linarith
    have hx_prox := mem_highOrderProxOp_of_isMinOn
      (EReal.add_ne_bot_iff.2 ⟨hx_bot, EReal.coe_ne_bot _⟩)
      (EReal.add_ne_top hx_top (EReal.coe_ne_top _)) hmin
    exact isLStationaryPoint_iff.2 ⟨ρ, hρ, (zero_mem_pgResidualSet_iff hρ.ne').2
      (mem_pgMap_iff.2 hx_prox)⟩

/-- Inner-product subdifferential form of `isLStationaryPoint_iff_zero_mem_limitingSubdiff`. -/
theorem isLStationaryPoint_iff_zero_mem_innerLimitingSubdiff
    {O : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EReal} {L L₂ : ℝ}
    (hreg : IsCompositeRegular O f g L L₂) (hprox : IsProxRegularObjective g L)
    {x : EuclideanSpace ℝ (Fin n)} :
    IsLStationaryPoint f g x ↔
      (0 : EuclideanSpace ℝ (Fin n)) ∈ innerLimitingSubdiff (compositeObj f g) x := by
  rw [isLStationaryPoint_iff_zero_mem_limitingSubdiff hreg hprox, mem_innerLimitingSubdiff_iff,
    map_zero]

/-! ### Uniform Quadratic Minorant and Proximal Mapping Regularity (`§2.2`) -/

/-- Uniform global quadratic minorant characterization of prox-regularity on `ℝⁿ` for proper,
lower semicontinuous, prox-bounded extended-real functions. -/
theorem isProxRegularAt_iff_uniform_quad_minorant
    {h : EuclideanSpace ℝ (Fin n) → EReal} {xBar : EuclideanSpace ℝ (Fin n)}
    (hh : IsProperPotential h) (hlsc : LowerSemicontinuous h)
    (hthresh : 0 < highOrderProxThreshold h 2) (hxBar : xBar ∈ effDom h) :
    IsProxRegularAt h xBar ↔
      ∀ r > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ ρ > (0 : ℝ),
        ENNReal.ofReal ρ < highOrderProxThreshold h 2 ∧
          ∀ x v, v ∈ innerLimitingSubdiff h x → ‖x - xBar‖ < ε →
            ((innerLimitingSubdiff h xBar ∩ Metric.closedBall 0 r).Nonempty ∧
              Metric.infDist v (innerLimitingSubdiff h xBar ∩ Metric.closedBall 0 r) < ε) →
            h x < (((h xBar).toReal + ε : ℝ) : EReal) →
            ∀ x', x' ≠ x →
              (((h x).toReal + ⟪v, x' - x⟫ - (1 / (2 * ρ)) * ‖x' - x‖ ^ 2 : ℝ) : EReal) <
                h x' :=
  isProxRegularAt_iff_uniform_minorant hh hlsc hthresh (mem_effDom_iff.1 hxBar)

/-- Local single-valuedness, Lipschitz continuity, and monotonicity of `𝒫_γ h` around
`xBar ∈ dom h` for sufficiently small `γ > 0` under prox-regularity and
`(innerLimitingSubdiff h xBar).Nonempty`. -/
theorem exists_proxOp_singleValued_lipschitz_monotone_around
    {h : EuclideanSpace ℝ (Fin n) → EReal} {xBar : EuclideanSpace ℝ (Fin n)}
    (hh : IsProperPotential h) (hlsc : LowerSemicontinuous h)
    (hthresh : 0 < highOrderProxThreshold h 2) (hprox : IsProxRegularAt h xBar)
    (hne : (innerLimitingSubdiff h xBar).Nonempty) :
    ∃ γHat > (0 : ℝ), ENNReal.ofReal γHat < highOrderProxThreshold h 2 ∧
      ∀ γ ∈ Ioo (0 : ℝ) γHat, ∃ δ > (0 : ℝ), ∃ K : ℝ≥0,
        (∀ x ∈ Metric.closedBall xBar δ, highOrderProxOp h 2 γ x = {proxSelection h γ x}) ∧
          LipschitzOnWith K (proxSelection h γ) (Metric.closedBall xBar δ) ∧
          (∀ x₁ ∈ Metric.closedBall xBar δ, ∀ x₂ ∈ Metric.closedBall xBar δ,
            0 ≤ ⟪proxSelection h γ x₁ - proxSelection h γ x₂, x₁ - x₂⟫) := by
  obtain ⟨γHat, hγHat, hγHat_lt, hball⟩ :=
    exists_proxOp_singleValued_lipschitz_monotone_of_isProxRegularAt hh hlsc hthresh hprox hne
  refine ⟨γHat, hγHat, hγHat_lt, fun γ hγ ↦ ?_⟩
  obtain ⟨δ, hδ, K, p, hp_eq, hp_lip, hp_mono⟩ := hball γ hγ
  have hsel : ∀ x ∈ Metric.closedBall xBar δ, proxSelection h γ x = p x :=
    fun x hx ↦ proxSelection_eq_of_eq_singleton (hp_eq x hx)
  refine ⟨δ, hδ, K, fun x hx ↦ hsel x hx ▸ hp_eq x hx,
    fun x hx y hy ↦ by rw [hsel x hx, hsel y hy]; exact hp_lip hx hy,
    fun x₁ hx₁ x₂ hx₂ ↦ by rw [hsel x₁ hx₁, hsel x₂ hx₂]; exact hp_mono x₁ hx₁ x₂ hx₂⟩

private noncomputable def fin1LinearIsometryEquiv : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ :=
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

/-- Genuine `ℝ¹` counterexample (`h(x) = -√|x_0|` at `0`) showing that when
`innerLimitingSubdiff h xBar = ∅`, a proper, lower semicontinuous, quadratically prox-bounded
function can be prox-regular at `xBar ∈ effDom h` while `𝒫_γ h(xBar)` fails to be single-valued
for every `γ > 0`. -/
theorem counterexample_prop_proxmap_empty_subdiff :
    let h : EuclideanSpace ℝ (Fin 1) → EReal := fun x ↦ ((-Real.sqrt |x 0| : ℝ) : EReal)
    IsProperPotential h ∧ LowerSemicontinuous h ∧ highOrderProxThreshold h 2 = ⊤ ∧
      IsProxRegularAt h 0 ∧ (0 : EuclideanSpace ℝ (Fin 1)) ∈ effDom h ∧
      innerLimitingSubdiff h 0 = ∅ ∧
      ∀ γ > (0 : ℝ), ¬ (highOrderProxOp h 2 γ 0).Subsingleton := by
  let e := fin1LinearIsometryEquiv
  let h₁ : ℝ → EReal := fun t ↦ ((-Real.sqrt |t| : ℝ) : EReal)
  let h : EuclideanSpace ℝ (Fin 1) → EReal := fun x ↦ ((-Real.sqrt |x 0| : ℝ) : EReal)
  have hh : IsProperPotential h := ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hlsc : LowerSemicontinuous h :=
    (continuous_coe_real_ereal.comp
      (Real.continuous_sqrt.comp (continuous_abs.comp e.continuous)).neg).lowerSemicontinuous
  have hproxObj : ∀ (γ : ℝ) (u z : EuclideanSpace ℝ (Fin 1)),
      highOrderProxObj h 2 γ u z = highOrderProxObj h₁ 2 γ (e u) (e z) := fun γ u z ↦ by
    simp only [highOrderProxObj_apply, h, h₁, ← map_sub, e.norm_map]; rfl
  have hmoreau : ∀ (γ : ℝ) (u : EuclideanSpace ℝ (Fin 1)),
      highOrderMoreauEnv h 2 γ u = highOrderMoreauEnv h₁ 2 γ (e u) := fun γ u ↦ by
    rw [highOrderMoreauEnv_eq_iInf, highOrderMoreauEnv_eq_iInf]
    exact le_antisymm
      (le_iInf fun r ↦ by rw [← e.apply_symm_apply r, ← hproxObj]; exact iInf_le _ _)
      (le_iInf fun z ↦ by rw [hproxObj]; exact iInf_le _ _)
  have hthresh : highOrderProxThreshold h 2 = ⊤ := by
    rw [highOrderProxThreshold_def, sSup_eq_top]; intro b hb
    let γ : ℝ := b.toReal + 1
    have hγ : 0 < γ := by positivity
    refine ⟨ENNReal.ofReal γ, ⟨γ, hγ, rfl, 0, ?_⟩, ?_⟩
    · refine (EReal.bot_lt_coe (-(1 / 4 + γ / 2))).trans_le (le_highOrderMoreauEnv_iff.2 fun y ↦ ?_)
      rw [hproxObj γ 0 y, map_zero, highOrderProxObj_apply, zero_sub, norm_neg, Real.norm_eq_abs,
        Real.rpow_two, sq_abs, ← EReal.coe_add, EReal.coe_le_coe_iff]
      let s : ℝ := Real.sqrt |e y|
      have hy2 : (e y) ^ 2 = s ^ 4 := by rw [← sq_abs, ← Real.sq_sqrt (abs_nonneg (e y))]; ring
      have hsq1 : 0 ≤ (2 * γ) * ((1 / (2 * γ)) * s ^ 2 - 1 / 2) ^ 2 := by positivity
      have hexp : (2 * γ) * ((1 / (2 * γ)) * s ^ 2 - 1 / 2) ^ 2 =
          s ^ 4 / (2 * γ) - s ^ 2 + γ / 2 := by field_simp [hγ.ne']; ring
      change -(1 / 4 + γ / 2) ≤ -s + (e y) ^ 2 / (2 * γ); rw [hy2]; linarith [sq_nonneg (s - 1 / 2)]
    · conv_lhs => rw [← ENNReal.ofReal_toReal hb.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff hγ).2 (by linarith)
  have hsub_empty : innerLimitingSubdiff h 0 = ∅ := by
    refine eq_empty_of_forall_notMem fun v hv ↦ ?_
    rw [mem_innerLimitingSubdiff_iff] at hv
    let ξ₁ : ℝ →L[ℝ] ℝ := (innerSL ℝ v).comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hh_eq : h₁ ∘ e.toContinuousLinearEquiv = h := funext fun _ ↦ rfl
    have hξ_eq : ξ₁.comp (e.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) =
        innerSL ℝ v := ContinuousLinearMap.ext fun y ↦ by
      change (innerSL ℝ v) (e.symm (e y)) = innerSL ℝ v y
      rw [e.symm_apply_apply]
    have hξ₁ : ξ₁ ∈ limitingSubdiff h₁ 0 := by
      rw [← map_zero e.toContinuousLinearEquiv]
      refine (mem_limitingSubdiff_comp_continuousLinearEquiv
        (φ := h₁) e.toContinuousLinearEquiv (x := 0) (ξ := ξ₁)).1 ?_
      rwa [hh_eq, hξ_eq]
    have hv₁ : ξ₁ 1 ∈ innerLimitingSubdiff h₁ 0 := by
      rw [mem_innerLimitingSubdiff_iff]
      convert hξ₁ using 1; refine ContinuousLinearMap.ext fun t ↦ ?_
      rw [innerSL_apply_apply]; change t * ξ₁ 1 = ξ₁ t
      conv_rhs => rw [← mul_one t, ← smul_eq_mul, map_smul, smul_eq_mul]
    rw [neg_sqrt_abs_innerLimitingSubdiff_empty] at hv₁; exact hv₁
  have hprox : IsProxRegularAt h 0 :=
    ⟨hlsc.isLocallyLowerSemicontinuousAt (hh.ne_bot 0) (EReal.coe_ne_top _),
      fun v hv ↦ False.elim (by rw [hsub_empty] at hv; exact hv)⟩
  refine ⟨hh, hlsc, hthresh, hprox, mem_effDom_iff.2 (EReal.coe_ne_top _), hsub_empty,
    fun γ hγ hsub ↦ neg_sqrt_abs_not_subsingleton_highOrderProxOp hγ fun r₁ hr₁ r₂ hr₂ ↦ ?_⟩
  have hmem : ∀ {r : ℝ}, r ∈ highOrderProxOp h₁ 2 γ 0 → e.symm r ∈ highOrderProxOp h 2 γ 0 := by
    intro r hr; rw [mem_highOrderProxOp_iff] at hr ⊢
    rwa [hmoreau γ 0, map_zero, hproxObj γ 0 (e.symm r), map_zero, e.apply_symm_apply]
  exact e.symm.injective (hsub (hmem hr₁) (hmem hr₂))

/-! ### Forward-Backward Envelope Majorization and Descent (`§2.3`) -/

private lemma smooth_descent_bound_on_convex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {O : Set H} (hconv : Convex ℝ O) (hopen : IsOpen O)
    {f : H → ℝ} {L : ℝ} (hf : ContDiffOn ℝ 1 f O)
    (hlip : ∀ u ∈ O, ∀ v ∈ O, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖)
    {x z : H} (hx : x ∈ O) (hz : z ∈ O) :
    f z ≤ f x + ⟪gradient f x, z - x⟫ + (L / 2) * ‖z - x‖ ^ 2 := by
  let seg : ℝ → H := fun t ↦ x + t • (z - x)
  let φ : ℝ → ℝ := fun t ↦ f (seg t)
  let B : ℝ → ℝ := fun t ↦ f x + t * ⟪gradient f x, z - x⟫ + L * ‖z - x‖ ^ 2 * (t * t / 2)
  have hseg_mem : ∀ t ∈ Icc (0 : ℝ) 1, seg t ∈ O := fun t ht ↦ hconv.add_smul_sub_mem hx hz ht
  have hφ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ ⟪gradient f (seg t), z - x⟫ t := fun t ht ↦ by
    have hdiff := (hf.contDiffAt (hopen.mem_nhds (hseg_mem t ht))).differentiableAt one_ne_zero
    have hfderiv := (hasGradientAt_iff_hasFDerivAt.1 hdiff.hasGradientAt).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ rfl)
    exact HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (F := H) (E := ℝ) t hfderiv
      (by simpa [seg, one_smul] using ((hasDerivAt_id' t).smul_const (z - x)).const_add x)
  have hB : ∀ t : ℝ, HasDerivAt B (⟪gradient f x, z - x⟫ + L * ‖z - x‖ ^ 2 * t) t := fun t ↦ by
    have hid := (hasDerivAt_id' t).mul_const ⟪gradient f x, z - x⟫; rw [one_mul] at hid
    have hcm := ((HasDerivAt.mul (hasDerivAt_id' t) (hasDerivAt_id' t)).div_const 2).const_mul
      (L * ‖z - x‖ ^ 2)
    rw [show L * ‖z - x‖ ^ 2 * ((1 * t + t * 1) / 2) = L * ‖z - x‖ ^ 2 * t by ring] at hcm
    exact (hid.const_add (f x)).add hcm
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ⟪gradient f (seg t), z - x⟫ ≤ ⟪gradient f x, z - x⟫ + L * ‖z - x‖ ^ 2 * t := fun t ht ↦ by
    have hcs := real_inner_le_norm (gradient f (seg t) - gradient f x) (z - x)
    rw [inner_sub_left] at hcs
    have hl := hlip (seg t) (hseg_mem t (Ico_subset_Icc_self ht)) x hx
    rw [show seg t - x = t • (z - x) by simp [seg], norm_smul, Real.norm_of_nonneg ht.1] at hl
    nlinarith [mul_le_mul_of_nonneg_right hl (norm_nonneg (z - x))]
  have hle := image_le_of_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hφ t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hφ t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (by simp [φ, seg, B])
    (fun t _ ↦ (hB t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hB t).hasDerivWithinAt) hbound (right_mem_Icc.2 zero_le_one)
  have hφ1 : φ 1 = f z := by simp [φ, seg]
  have hB1 : B 1 = f x + ⟪gradient f x, z - x⟫ + (L / 2) * ‖z - x‖ ^ 2 := by simp [B]; ring
  linarith

/-- Extended-real majorization `F_γ(x) ≤ F(x)` of the forward-backward envelope by the composite
objective. -/
theorem forwardBackwardEnvelope_le_compositeObj
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : EuclideanSpace ℝ (Fin n) → EReal)
    (γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    forwardBackwardEnvelope f g γ x ≤ compositeObj f g x := by
  simpa [compositeObj_apply] using forwardBackwardEnvelope_le f g γ x x

/-- Real-valued majorization `(F_γ(x)).toReal ≤ (F(x)).toReal` for `x ∈ dom g` and `γ ∈ (0, γ_g)`.
-/
theorem toReal_forwardBackwardEnvelope_le_compositeObj
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {g : EuclideanSpace ℝ (Fin n) → EReal}
    (hg : IsProperPotential g) {γ : ℝ} (hγ : 0 < γ)
    (hγ_lt : ENNReal.ofReal γ < highOrderProxThreshold g 2)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ effDom g) :
    (forwardBackwardEnvelope f g γ x).toReal ≤ (compositeObj f g x).toReal :=
  EReal.toReal_le_toReal (forwardBackwardEnvelope_le_compositeObj f g γ x)
    (forwardBackwardEnvelope_ne_bot f hg hγ hγ_lt x) (compositeObj_ne_top_iff.2 hx)

/-- Sufficient decrease `(F(z)).toReal ≤ (F_γ(x)).toReal - ((1 - γ L) / (2 γ)) ‖z - x‖²` for every
proximal-gradient point `z ∈ 𝒯_γ(x)` on an open convex domain `O ⊇ dom g`. -/
theorem compositeObj_le_forwardBackwardEnvelope_sub
    {O : Set (EuclideanSpace ℝ (Fin n))} (hconv : Convex ℝ O) (hopen : IsOpen O)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EReal}
    (hdom : effDom g ⊆ O) {L γ : ℝ} (hf_c1 : ContDiffOn ℝ 1 f O)
    (hf_lip : ∀ u ∈ O, ∀ v ∈ O, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖)
    (hg : IsProperPotential g) (hγ : 0 < γ)
    {x z : EuclideanSpace ℝ (Fin n)} (hx : x ∈ O) (hz : z ∈ pgMap f g γ x) :
    (compositeObj f g z).toReal ≤
      (forwardBackwardEnvelope f g γ x).toReal - ((1 - γ * L) / (2 * γ)) * ‖z - x‖ ^ 2 := by
  have hz_prox : z ∈ highOrderProxOp g 2 γ (x - γ • gradient f x) := mem_pgMap_iff.1 hz
  have hz_dom : z ∈ effDom g := mem_effDom_iff.2 (apply_ne_top_of_mem_highOrderProxOp hz_prox)
  have hF_z := toReal_compositeObj f hg hz_dom
  have hbot_e := highOrderMoreauEnv_ne_bot_of_mem_highOrderProxOp hz_prox
  have htop_e := highOrderMoreauEnv_ne_top_of_mem_highOrderProxOp hz_prox
  have hFBE_x : (forwardBackwardEnvelope f g γ x).toReal =
      f x + ⟪gradient f x, z - x⟫ + ‖z - x‖ ^ 2 / (2 * γ) + (g z).toReal := by
    rw [forwardBackwardEnvelope_eq_add_highOrderMoreauEnv f g hγ.ne' x,
      ← EReal.coe_toReal htop_e hbot_e, ← EReal.coe_add, EReal.toReal_coe,
      toReal_highOrderMoreauEnv_eq_of_mem_highOrderProxOp hz_prox]
    have hnorm : ‖(x - γ • gradient f x) - z‖ ^ (2 : ℝ) =
        ‖z - x‖ ^ 2 + 2 * γ * ⟪gradient f x, z - x⟫ + γ ^ 2 * ‖gradient f x‖ ^ 2 := by
      rw [Real.rpow_two, show (x - γ • gradient f x) - z = -(z - x + γ • gradient f x) by abel,
        norm_neg, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hγ.le,
        mul_pow, real_inner_comm]; ring
    rw [hnorm]; field_simp [hγ.ne']; ring
  have hdesc := smooth_descent_bound_on_convex hconv hopen hf_c1 hf_lip hx (hdom hz_dom)
  have hcoef : ‖z - x‖ ^ 2 / (2 * γ) - (L / 2) * ‖z - x‖ ^ 2 =
      ((1 - γ * L) / (2 * γ)) * ‖z - x‖ ^ 2 := by field_simp [hγ.ne']
  linarith

/-- Genuine `ℝ¹` counterexample on a disconnected open domain `O = (-∞, -1) ∪ (1, ∞)` showing that
when `Convex ℝ O` is omitted, `f` can be `C²` on `O` with `0`-Lipschitz gradient and Hessian on `O`
(hence `L`-Lipschitz for `L = 1/2`), `g` proper, lower semicontinuous, and bounded below with
`effDom g ⊆ O` and `highOrderProxThreshold g 2 = ⊤`, and `z ∈ pgMap f g 1 x`, while the descent
inequality `(F(z)).toReal ≤ (F_1(x)).toReal - ((1 - 1 * (1 / 2)) / 2) ‖z - x‖²` fails. -/
theorem counterexample_lemma_pgDescent_disconnected_domain :
    let O : Set (EuclideanSpace ℝ (Fin 1)) := {u | u 0 < -1 ∨ 1 < u 0}
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun u ↦ if 0 < u 0 then 100 else 0
    let g : EuclideanSpace ℝ (Fin 1) → EReal :=
      fun u ↦ if u 0 = -2 then ((10 : ℝ) : EReal) else if u 0 = 2 then ((0 : ℝ) : EReal) else ⊤
    let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-2)
    let z : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 2
    IsOpen O ∧ ¬ Convex ℝ O ∧ effDom g ⊆ O ∧ ContDiffOn ℝ 2 f O ∧
      (∀ u ∈ O, ∀ v ∈ O, ‖gradient f u - gradient f v‖ ≤ (1 / 2 : ℝ) * ‖u - v‖) ∧
      (∀ u ∈ O, ∀ v ∈ O, ‖fderiv ℝ (gradient f) u - fderiv ℝ (gradient f) v‖ ≤ 0 * ‖u - v‖) ∧
      IsProperPotential g ∧ LowerSemicontinuous g ∧ highOrderProxThreshold g 2 = ⊤ ∧
      (∀ u : EuclideanSpace ℝ (Fin 1), (0 : EReal) ≤ compositeObj f g u) ∧
      x ∈ effDom g ∧ z ∈ pgMap f g 1 x ∧
      (forwardBackwardEnvelope f g 1 x).toReal -
          ((1 - 1 * (1 / 2 : ℝ)) / (2 * 1)) * ‖z - x‖ ^ 2 <
        (compositeObj f g z).toReal := by
  let e := fin1LinearIsometryEquiv
  let O : Set (EuclideanSpace ℝ (Fin 1)) := {u | u 0 < -1 ∨ 1 < u 0}
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun u ↦ if 0 < u 0 then 100 else 0
  let g : EuclideanSpace ℝ (Fin 1) → EReal :=
    fun u ↦ if u 0 = -2 then ((10 : ℝ) : EReal) else if u 0 = 2 then ((0 : ℝ) : EReal) else ⊤
  let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-2)
  let z : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 2
  have hx0 : x 0 = -2 := by simp [x]
  have hz0 : z 0 = 2 := by simp [z]
  have hgx : g x = ((10 : ℝ) : EReal) := by dsimp only [g]; rw [hx0]; norm_num
  have hgz : g z = ((0 : ℝ) : EReal) := by dsimp only [g]; rw [hz0]; norm_num
  have hO_open : IsOpen O := (isOpen_Iio.union isOpen_Ioi).preimage e.continuous
  have hO_not_conv : ¬ Convex ℝ O := fun hconv ↦ by
    have hxO : x ∈ O := Or.inl (by linarith)
    have hzO : z ∈ O := Or.inr (by linarith)
    have hmid : ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • z) 0 < -1 ∨
        1 < ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • z) 0 :=
      hconv hxO hzO (by norm_num) (by norm_num) (by norm_num)
    have hmid0 : ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • z) 0 = 0 := by simp [hx0, hz0]
    rw [hmid0] at hmid; rcases hmid with h | h <;> linarith
  have hdom : effDom g ⊆ O := fun u hu ↦ by
    rw [mem_effDom_iff] at hu; dsimp only [g] at hu
    by_cases h1 : u 0 = -2
    · exact Or.inl (by linarith)
    · by_cases h2 : u 0 = 2
      · exact Or.inr (by linarith)
      · exfalso; apply hu; simp [h1, h2]
  have hf_loc : ∀ u : EuclideanSpace ℝ (Fin 1), u 0 ≠ 0 → ∃ c : ℝ, f =ᶠ[𝓝 u] fun _ ↦ c :=
    fun u hu0 ↦ by
      rcases lt_or_gt_of_ne hu0 with hlt | hgt
      · exact ⟨0, Filter.eventually_of_mem ((isOpen_Iio.preimage e.continuous).mem_nhds hlt)
          fun w hw ↦ ite_eq_right_iff.mpr fun hpos ↦ absurd hpos (not_lt.mpr (le_of_lt hw))⟩
      · exact ⟨100, Filter.eventually_of_mem ((isOpen_Ioi.preimage e.continuous).mem_nhds hgt)
          fun w hw ↦ ite_eq_left_iff.mpr fun hnot ↦ absurd hw hnot⟩
  have hgrad_zero : ∀ u : EuclideanSpace ℝ (Fin 1), u 0 ≠ 0 → gradient f u = 0 := fun u hu0 ↦ by
    obtain ⟨c, hfc⟩ := hf_loc u hu0
    exact (hasGradientAt_iff_hasFDerivAt.2
      (by rw [map_zero]; exact (hasFDerivAt_const c u).congr_of_eventuallyEq hfc)).gradient
  have hu_ne0 : ∀ u ∈ O, u 0 ≠ 0 := fun u hu ↦ by
    change u 0 < -1 ∨ 1 < u 0 at hu; rcases hu with h | h <;> linarith
  have hf_c2 : ContDiffOn ℝ 2 f O := fun u hu ↦ by
    obtain ⟨c, hfc⟩ := hf_loc u (hu_ne0 u hu)
    exact (contDiffAt_const (c := c).congr_of_eventuallyEq hfc).contDiffWithinAt
  have hf_grad_O : ∀ u ∈ O, gradient f u = 0 := fun u hu ↦ hgrad_zero u (hu_ne0 u hu)
  have hf_hess_O : ∀ u ∈ O, fderiv ℝ (gradient f) u = 0 := fun u hu ↦
    ((hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin 1)) u).congr_of_eventuallyEq
      (Filter.eventually_of_mem ((isOpen_ne.preimage e.continuous).mem_nhds
        (show e u ≠ 0 from hu_ne0 u hu)) fun w hw ↦ hgrad_zero w hw)).fderiv
  have hg_nn : ∀ u : EuclideanSpace ℝ (Fin 1), (0 : EReal) ≤ g u := fun u ↦ by
    dsimp only [g]; split_ifs
    · exact EReal.coe_le_coe_iff.2 (by norm_num)
    · exact le_rfl
    · exact le_top
  have hg_prop : IsProperPotential g :=
    ⟨fun u ↦ by dsimp only [g]; split_ifs <;> simp, z, by rw [hgz]; exact EReal.coe_ne_top _⟩
  have hg_lsc : LowerSemicontinuous g := fun u a ha ↦ by
    change a < g u at ha
    by_cases h1 : u 0 = -2
    · have hu_eq : g u = ((10 : ℝ) : EReal) := by dsimp only [g]; rw [h1]; norm_num
      rw [hu_eq] at ha
      refine Filter.eventually_of_mem ((isOpen_ne.preimage e.continuous).mem_nhds
        (show e u ≠ 2 by change u 0 ≠ 2; linarith)) fun w (hw : w 0 ≠ 2) ↦ ?_
      change a < g w; dsimp only [g]
      by_cases hw1 : w 0 = -2
      · simp only [hw1, ↓reduceIte]; exact ha
      · simp only [hw1, hw, ↓reduceIte]; exact lt_top_of_lt ha
    · by_cases h2 : u 0 = 2
      · have hu_eq : g u = 0 := by dsimp only [g]; rw [h2]; norm_num
        rw [hu_eq] at ha; exact Filter.Eventually.of_forall fun w ↦ ha.trans_le (hg_nn w)
      · have hu_eq : g u = ⊤ := by dsimp only [g]; simp [h1, h2]
        rw [hu_eq] at ha
        refine Filter.eventually_of_mem
          (((isOpen_ne.preimage e.continuous).inter (isOpen_ne.preimage e.continuous)).mem_nhds
            (show e u ≠ -2 ∧ e u ≠ 2 from ⟨h1, h2⟩)) fun w (hw : w 0 ≠ -2 ∧ w 0 ≠ 2) ↦ ?_
        change a < g w; dsimp only [g]; simp only [hw.1, hw.2, ↓reduceIte]; exact ha
  have hg_thresh : highOrderProxThreshold g 2 = ⊤ :=
    highOrderProxThreshold_eq_top_of_bddBelow (c := 0) two_pos hg_nn
  have hcomp_nn : ∀ u : EuclideanSpace ℝ (Fin 1), (0 : EReal) ≤ compositeObj f g u := fun u ↦
    compositeObj_apply f g u ▸ add_nonneg
      (EReal.coe_le_coe_iff.2 (by dsimp [f]; split_ifs <;> norm_num)) (hg_nn u)
  have hx_dom : x ∈ effDom g := mem_effDom_iff.2 (by rw [hgx]; exact EReal.coe_ne_top _)
  have hxz_norm : ‖x - z‖ = 4 := by
    rw [← e.norm_map, map_sub, Real.norm_eq_abs]; change |x 0 - z 0| = 4; rw [hx0, hz0]; norm_num
  have hz_pg : z ∈ pgMap f g 1 x := by
    rw [mem_pgMap_iff, hf_grad_O x (hdom hx_dom), smul_zero, sub_zero]
    have hobj_z : highOrderProxObj g 2 1 x z = ((8 : ℝ) : EReal) := by
      rw [highOrderProxObj_apply, hgz, hxz_norm, Real.rpow_two, ← EReal.coe_add]
      exact EReal.coe_eq_coe_iff.2 (by norm_num)
    have hmin : IsMinOn (highOrderProxObj g 2 1 x) univ z := isMinOn_univ_iff.2 fun w ↦ by
      rw [hobj_z]
      by_cases hw1 : w 0 = -2
      · have hgw : g w = ((10 : ℝ) : EReal) := by dsimp only [g]; rw [hw1]; norm_num
        rw [highOrderProxObj_apply, hgw, ← EReal.coe_add, EReal.coe_le_coe_iff]
        linarith [show (0 : ℝ) ≤ ‖x - w‖ ^ (2 : ℝ) / (2 * 1) by positivity]
      · by_cases hw2 : w 0 = 2
        · have hwz : w = z := e.injective (show e w = e z from hw2.trans hz0.symm)
          subst hwz; rw [hobj_z]
        · have hgw : g w = ⊤ := by dsimp only [g]; simp [hw1, hw2]
          rw [highOrderProxObj_apply, hgw]; simp
    exact mem_highOrderProxOp_of_isMinOn
      (by rw [hobj_z]; exact EReal.coe_ne_bot _) (by rw [hobj_z]; exact EReal.coe_ne_top _) hmin
  refine ⟨hO_open, hO_not_conv, hdom, hf_c2,
    fun u hu v hv ↦ by rw [hf_grad_O u hu, hf_grad_O v hv, sub_self, norm_zero]; positivity,
    fun u hu v hv ↦ by rw [hf_hess_O u hu, hf_hess_O v hv, sub_self, norm_zero, zero_mul],
    hg_prop, hg_lsc, hg_thresh, hcomp_nn, hx_dom, hz_pg, ?_⟩
  have hfz : f z = 100 := by dsimp only [f]; rw [hz0]; norm_num
  have hfx : f x = 0 := by dsimp only [f]; rw [hx0]; norm_num
  have hFz : (compositeObj f g z).toReal = 100 := by
    rw [compositeObj_apply, hfz, hgz, ← EReal.coe_add, EReal.toReal_coe]; norm_num
  have hFBEx : (forwardBackwardEnvelope f g 1 x).toReal = 8 := by
    have hz_prox : z ∈ highOrderProxOp g 2 1 x := by
      simpa [hf_grad_O x (hdom hx_dom)] using mem_pgMap_iff.1 hz_pg
    rw [forwardBackwardEnvelope_eq_add_highOrderMoreauEnv f g one_ne_zero x,
      hf_grad_O x (hdom hx_dom), norm_zero, smul_zero, sub_zero,
      ← EReal.coe_toReal (highOrderMoreauEnv_ne_top_of_mem_highOrderProxOp hz_prox)
        (highOrderMoreauEnv_ne_bot_of_mem_highOrderProxOp hz_prox),
      ← EReal.coe_add, EReal.toReal_coe,
      toReal_highOrderMoreauEnv_eq_of_mem_highOrderProxOp hz_prox, hfx, hgz, hxz_norm,
      Real.rpow_two, EReal.toReal_coe]; norm_num
  rw [hFz, hFBEx, show ‖z - x‖ = 4 by rwa [norm_sub_rev]]; norm_num

/-! ### Smoothness of the Forward-Backward Envelope and Clarke Jacobian of `ℛ_γ` (`§2.3`) -/

private lemma hasStrictFDerivAt_id_sub_smul_gradient {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {γ : ℝ} {x : H}
    (hgrad : ContDiffAt ℝ 1 (gradient f) x) :
    HasStrictFDerivAt (fun z ↦ z - γ • gradient f z)
      (ContinuousLinearMap.id ℝ H - γ • fderiv ℝ (gradient f) x) x :=
  (hasStrictFDerivAt_id x).sub ((hgrad.hasStrictFDerivAt_fderiv one_ne_zero).const_smul γ)

private lemma hasStrictFDerivAt_forwardStep {O : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hO : IsOpen O) (hf : ContDiffOn ℝ 2 f O)
    (γ : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ O) :
    HasStrictFDerivAt (fun z ↦ z - γ • gradient f z) (hessianShift f γ x) x := by
  have hgrad : ContDiffAt ℝ 1 (gradient f) x :=
    (hf.contDiffAt (hO.mem_nhds hx)).gradient_right (m := 1) le_rfl
  rw [hessianShift_def]
  exact hasStrictFDerivAt_id_sub_smul_gradient hgrad

private lemma lipschitzOnWith_forwardStep {O : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L γ : ℝ} (hL : 0 ≤ L) (hγ : 0 ≤ γ)
    (hlip : ∀ u ∈ O, ∀ v ∈ O, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖) :
    LipschitzOnWith (1 + γ * L).toNNReal (fun z ↦ z - γ • gradient f z) O :=
  LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity),
      show (u - γ • gradient f u) - (v - γ • gradient f v) =
        (u - v) - γ • (gradient f u - gradient f v) by rw [smul_sub]; abel]
    have h1 := norm_sub_le (u - v) (γ • (gradient f u - gradient f v))
    rw [norm_smul, Real.norm_of_nonneg hγ] at h1
    linarith [mul_le_mul_of_nonneg_left (hlip u hu v hv) hγ]

private lemma lipschitzOnWith_pgResidual {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EReal} {γ : ℝ} (hγ : 0 ≤ γ) {K : ℝ≥0}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : LipschitzOnWith K (pgSelection f g γ) S) :
    LipschitzOnWith (γ⁻¹.toNNReal * (1 + K)) (pgResidual f g γ) S :=
  LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ by
    rw [dist_eq_norm, dist_eq_norm, pgResidual_def, pgResidual_def, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hγ)]
    have hp : ‖pgSelection f g γ u - pgSelection f g γ v‖ ≤ (K : ℝ) * ‖u - v‖ := by
      simpa [dist_eq_norm] using hS.dist_le_mul u hu v hv
    have htri : ‖(u - pgSelection f g γ u) - (v - pgSelection f g γ v)‖ ≤
        (1 + (K : ℝ)) * ‖u - v‖ := by
      rw [show (u - pgSelection f g γ u) - (v - pgSelection f g γ v) =
        (u - v) - (pgSelection f g γ u - pgSelection f g γ v) by abel]
      linarith [norm_sub_le (u - v) (pgSelection f g γ u - pgSelection f g γ v)]
    push_cast [Real.coe_toNNReal _ (inv_nonneg.2 hγ)]
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left htri (inv_nonneg.2 hγ)

private lemma ereal_add_coe_cancel (a : EReal) (C : ℝ) :
    a + (C : EReal) + ((-C : ℝ) : EReal) = a := by
  induction a with
  | bot => simp
  | top => simp
  | coe s => rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring

private lemma moreau_and_proxOp_add_inner (g : EuclideanSpace ℝ (Fin n) → EReal)
    (v : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ0 : γ ≠ 0) (u : EuclideanSpace ℝ (Fin n)) :
    let h := fun z ↦ g z + (⟪v, z⟫ : EReal)
    highOrderMoreauEnv g 2 γ (u - γ • v) =
        highOrderMoreauEnv h 2 γ u + (((-⟪v, u⟫ + (γ / 2) * ‖v‖ ^ 2) : ℝ) : EReal) ∧
      highOrderProxOp h 2 γ u = highOrderProxOp g 2 γ (u - γ • v) := by
  intro h
  let C : ℝ := -⟪v, u⟫ + (γ / 2) * ‖v‖ ^ 2
  have hobj : ∀ z, highOrderProxObj g 2 γ (u - γ • v) z =
      highOrderProxObj h 2 γ u z + (C : EReal) := fun z ↦ by
    rw [highOrderProxObj_apply, highOrderProxObj_apply, Real.rpow_two, Real.rpow_two]
    dsimp only [h, C]
    rw [add_assoc, add_assoc, ← EReal.coe_add, ← EReal.coe_add]
    congr 1; rw [EReal.coe_eq_coe_iff]
    have hsq : ‖(u - γ • v) - z‖ ^ 2 = ‖u - z‖ ^ 2 - 2 * γ * ⟪v, u - z⟫ + γ ^ 2 * ‖v‖ ^ 2 := by
      rw [show (u - γ • v) - z = (u - z) - γ • v by abel, norm_sub_sq_real, inner_smul_right,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_comm]; ring
    rw [hsq, inner_sub_right]; field_simp [hγ0]; ring
  have henv : highOrderMoreauEnv g 2 γ (u - γ • v) = highOrderMoreauEnv h 2 γ u + (C : EReal) := by
    rw [highOrderMoreauEnv_eq_iInf, highOrderMoreauEnv_eq_iInf]
    refine le_antisymm ?_
      (le_iInf fun z ↦ by
        rw [hobj z]
        exact add_le_add (iInf_le (highOrderProxObj h 2 γ u) z) le_rfl)
    have hle : (⨅ z, highOrderProxObj g 2 γ (u - γ • v) z) + ((-C : ℝ) : EReal) ≤
        ⨅ z, highOrderProxObj h 2 γ u z := le_iInf fun z ↦ by
      have hz := add_le_add (iInf_le (highOrderProxObj g 2 γ (u - γ • v)) z)
        (le_refl ((-C : ℝ) : EReal))
      rwa [hobj z, ereal_add_coe_cancel] at hz
    have hle2 := add_le_add hle (le_refl (C : EReal))
    have hcan := ereal_add_coe_cancel (⨅ z, highOrderProxObj g 2 γ (u - γ • v) z) (-C)
    rw [neg_neg] at hcan; rwa [hcan] at hle2
  refine ⟨henv, Set.ext fun z ↦ ?_⟩
  simp only [mem_highOrderProxOp_iff, henv, hobj z]
  have hbot : highOrderMoreauEnv h 2 γ u + (C : EReal) ≠ ⊥ ↔ highOrderMoreauEnv h 2 γ u ≠ ⊥ :=
    ⟨fun hb h0 ↦ hb (by rw [h0, EReal.bot_add]),
      fun hb ↦ EReal.add_ne_bot_iff.2 ⟨hb, EReal.coe_ne_bot C⟩⟩
  have htop : highOrderMoreauEnv h 2 γ u + (C : EReal) ≠ ⊤ ↔ highOrderMoreauEnv h 2 γ u ≠ ⊤ :=
    ⟨fun ht h0 ↦ ht (by rw [h0, EReal.top_add_of_ne_bot (EReal.coe_ne_bot C)]),
      fun ht ↦ EReal.add_ne_top ht (EReal.coe_ne_top C)⟩
  have hinj : ∀ {a b : EReal}, a + (C : EReal) = b + (C : EReal) ↔ a = b := fun {a b} ↦
    ⟨fun heq ↦ by
      have h1 := congrArg (fun t ↦ t + ((-C : ℝ) : EReal)) heq
      rwa [ereal_add_coe_cancel, ereal_add_coe_cancel] at h1, fun heq ↦ heq ▸ rfl⟩
  rw [hbot, htop, hinj]

/-- Equivalence between local single-valued Lipschitz continuity of the proximal-gradient map
`𝒯_γ` around `x ∈ O` and that of `𝒫_γ g` around `x - γ ∇f(x)` for `γ ∈ (0, 1 / L)`. -/
theorem isLocallySingleValuedLipschitzAt_pgMap_iff_proxOp
    {O : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EReal} {L L₂ γ : ℝ}
    (hreg : IsCompositeRegular O f g L L₂) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ O)
    (hγ : 0 < γ) (hγL : γ * L < 1) :
    IsLocallySingleValuedLipschitzAt (pgMap f g γ) x ↔
      IsLocallySingleValuedLipschitzAt (highOrderProxOp g 2 γ) (x - γ • gradient f x) := by
  rw [isCompositeRegular_iff] at hreg
  rcases hreg with ⟨hO, _, _, hL, _, hfc2, hlip, _, _, _, _⟩
  let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z ↦ z - γ • gradient f z
  have hφ_strict := hasStrictFDerivAt_forwardStep hO hfc2 γ hx
  rw [isLocallySingleValuedLipschitzAt_iff, isLocallySingleValuedLipschitzAt_iff]
  constructor
  · rintro ⟨U, hU, K, s, hs_eq, hs_lip⟩
    have hbij := bijective_hessianShift hO hL.le hγ.le hγL hlip hx
    let e := (LinearEquiv.ofBijective (hessianShift f γ x).toLinearMap hbij).toContinuousLinearEquiv
    have hφe : HasStrictFDerivAt φ (e : _ →L[ℝ] _) x := hφ_strict
    let ψ := hφe.localInverse φ e x
    have hψ_at : ψ (φ x) = x := hφe.localInverse_apply_image
    have hψ_strict : HasStrictFDerivAt ψ (e.symm : _ →L[ℝ] _) (φ x) := hφe.to_localInverse
    obtain ⟨Kψ, W₁, hW₁, hψ_lip⟩ := locallyLipschitzAt_iff.1 hψ_strict.locallyLipschitzAt
    let V := W₁ ∩ ψ ⁻¹' U ∩ {y | φ (ψ y) = y}
    have hV : V ∈ 𝓝 (φ x) := Filter.inter_mem
      (Filter.inter_mem hW₁ (hψ_strict.continuousAt.preimage_mem_nhds (hψ_at.symm ▸ hU)))
      hφe.eventually_right_inverse
    refine ⟨V, hV, K * Kψ, s ∘ ψ, fun y hy ↦ ?_,
      hs_lip.comp ((hψ_lip.mono inter_subset_left).mono inter_subset_left) fun y hy ↦ hy.1.2⟩
    calc highOrderProxOp g 2 γ y
        = highOrderProxOp g 2 γ (φ (ψ y)) := by rw [hy.2]
      _ = pgMap f g γ (ψ y) := (congrFun (pgMap_def f g γ) (ψ y)).symm
      _ = {(s ∘ ψ) y} := hs_eq (ψ y) hy.1.2
  · rintro ⟨V, hV, K, t, ht_eq, ht_lip⟩
    have hφ_lip := lipschitzOnWith_forwardStep hL.le hγ.le hlip
    refine ⟨O ∩ φ ⁻¹' V, Filter.inter_mem (hO.mem_nhds hx)
      (hφ_strict.continuousAt.preimage_mem_nhds hV), K * (1 + γ * L).toNNReal, t ∘ φ,
      fun z hz ↦ (congrFun (pgMap_def f g γ) z).trans (ht_eq (φ z) hz.2),
      ht_lip.comp (hφ_lip.mono inter_subset_left) fun z hz ↦ hz.2⟩

private lemma hasStrictFDerivAt_fbe_aux
    {O : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EReal} {L L₂ γ : ℝ}
    (hreg : IsCompositeRegular O f g L L₂) (hγ : 0 < γ) (hγL : γ * L < 1)
    (hγ_lt : ENNReal.ofReal γ < highOrderProxThreshold g 2)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ O) {U : Set (EuclideanSpace ℝ (Fin n))} (hU : U ∈ 𝓝 z)
    (hsingle : ∀ w ∈ U, pgMap f g γ w = {pgSelection f g γ w}) :
    ContinuousAt (pgSelection f g γ) z ∧
      HasStrictFDerivAt (fun w ↦ (forwardBackwardEnvelope f g γ w).toReal)
        (innerSL ℝ (hessianShift f γ z (pgResidual f g γ z))) z := by
  rw [isCompositeRegular_iff] at hreg
  rcases hreg with ⟨hO, _, _, hL, _, hfc2, hlip, _, hg_prop, hg_lsc, _⟩
  let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun w ↦ w - γ • gradient f w
  have hφ_strict := hasStrictFDerivAt_forwardStep hO hfc2 γ hz
  have hbij := bijective_hessianShift hO hL.le hγ.le hγL hlip hz
  let e := (LinearEquiv.ofBijective (hessianShift f γ z).toLinearMap hbij).toContinuousLinearEquiv
  have hφe : HasStrictFDerivAt φ (e : _ →L[ℝ] _) z := hφ_strict
  let ψ := hφe.localInverse φ e z
  have hψ_strict : HasStrictFDerivAt ψ (e.symm : _ →L[ℝ] _) (φ z) := hφe.to_localInverse
  have hψ_at : ψ (φ z) = z := hφe.localInverse_apply_image
  let V := ψ ⁻¹' U ∩ {y | φ (ψ y) = y}
  have hV : V ∈ 𝓝 (φ z) :=
    Filter.inter_mem (hψ_strict.continuousAt.preimage_mem_nhds (hψ_at.symm ▸ hU))
      hφe.eventually_right_inverse
  have hp_V : ∀ y ∈ V, highOrderProxOp g 2 γ y = {proxSelection g γ y} := fun y hy ↦ by
    have h1 : highOrderProxOp g 2 γ y = {pgSelection f g γ (ψ y)} := by
      calc highOrderProxOp g 2 γ y
          = highOrderProxOp g 2 γ (φ (ψ y)) := by rw [hy.2]
        _ = pgMap f g γ (ψ y) := (congrFun (pgMap_def f g γ) (ψ y)).symm
        _ = {pgSelection f g γ (ψ y)} := hsingle (ψ y) hy.1
    rwa [proxSelection_eq_of_eq_singleton h1]
  obtain ⟨hcont_prox, hmoreau_strict⟩ :=
    hasStrictFDerivAt_toReal_highOrderMoreauEnv_of_singleValued hg_prop hg_lsc hγ hγ_lt hV hp_V
  have hcont_pg : ContinuousAt (pgSelection f g γ) z := by
    rw [show pgSelection f g γ = proxSelection g γ ∘ φ by funext w; exact pgSelection_def f g γ w]
    exact hcont_prox.comp hφ_strict.continuousAt
  refine ⟨hcont_pg, ?_⟩
  have hfc2_z : ContDiffAt ℝ 2 f z := hfc2.contDiffAt (hO.mem_nhds hz)
  have hf_strict : HasStrictFDerivAt f (innerSL ℝ (gradient f z)) z := by
    have hs := (hfc2_z.of_le one_le_two).hasStrictFDerivAt_fderiv one_ne_zero
    rwa [fderiv_eq_innerSL_gradient (hfc2_z.differentiableAt (by norm_num))] at hs
  have hnsq_c1 : ContDiffAt ℝ 1 (fun w ↦ (γ / 2) * ‖gradient f w‖ ^ 2) z :=
    contDiffAt_const.mul ((hfc2_z.gradient_right (m := 1) le_rfl).norm_sq ℝ)
  have hnsq_fderiv : fderiv ℝ (fun w ↦ (γ / 2) * ‖gradient f w‖ ^ 2) z =
      innerSL ℝ (γ • fderiv ℝ (gradient f) z (gradient f z)) :=
    ((hasGradientAt_iff_hasFDerivAt.1
      (hasGradientAt_half_mul_norm_sq_gradient hfc2_z γ)).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ rfl)).fderiv
  have hnsq_strict : HasStrictFDerivAt (fun w ↦ (γ / 2) * ‖gradient f w‖ ^ 2)
      (innerSL ℝ (γ • fderiv ℝ (gradient f) z (gradient f z))) z :=
    hnsq_fderiv ▸ hnsq_c1.hasStrictFDerivAt_fderiv one_ne_zero
  have hsum_strict := (hf_strict.sub hnsq_strict).add (hmoreau_strict.comp z hφ_strict)
  have hfun_eq : (fun w ↦ (forwardBackwardEnvelope f g γ w).toReal) =
      fun w ↦ (f w - (γ / 2) * ‖gradient f w‖ ^ 2) + (highOrderMoreauEnv g 2 γ (φ w)).toReal := by
    funext w
    have hbot := highOrderMoreauEnv_two_ne_bot hg_prop hγ hγ_lt (φ w)
    have htop := highOrderMoreauEnv_ne_top hg_prop 2 γ (φ w)
    conv_lhs =>
      rw [forwardBackwardEnvelope_eq_add_highOrderMoreauEnv f g hγ.ne' w,
        ← EReal.coe_toReal htop hbot, ← EReal.coe_add, EReal.toReal_coe]
  rw [hfun_eq]
  refine hsum_strict.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  have hsym := hessianShift_symm hO hfc2 γ hz (γ⁻¹ • (φ z - proxSelection g γ (φ z))) v
  have hres : γ⁻¹ • (φ z - proxSelection g γ (φ z)) = pgResidual f g γ z - gradient f z := by
    rw [pgResidual_def, pgSelection_def]; dsimp only [φ]
    rw [show (z - γ • gradient f z) - proxSelection g γ (z - γ • gradient f z) =
      (z - proxSelection g γ (z - γ • gradient f z)) - γ • gradient f z by abel,
      smul_sub, smul_smul, inv_mul_cancel₀ hγ.ne', one_smul]
  simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  rw [← hsym, hres, map_sub, hessianShift_apply f γ z (gradient f z), inner_sub_left,
    inner_sub_left]; ring

/-- Pointwise strict Fréchet differentiability and limiting subdifferential singleton formula for
the forward-backward envelope wherever `𝒯_γ` is locally single-valued on `O` with `γ * L < 1`. -/
theorem hasStrictFDerivAt_toReal_forwardBackwardEnvelope_of_pgMap_singleValued
    {O : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EReal} {L L₂ γ : ℝ}
    (hreg : IsCompositeRegular O f g L L₂) (hγ : 0 < γ) (hγL : γ * L < 1)
    (hγ_lt : ENNReal.ofReal γ < highOrderProxThreshold g 2)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ O) {U : Set (EuclideanSpace ℝ (Fin n))} (hU : U ∈ 𝓝 z)
    (hsingle : ∀ w ∈ U, pgMap f g γ w = {pgSelection f g γ w}) :
    ContinuousAt (pgSelection f g γ) z ∧
      HasStrictFDerivAt (fun w ↦ (forwardBackwardEnvelope f g γ w).toReal)
        (innerSL ℝ (hessianShift f γ z (pgResidual f g γ z))) z ∧
      ContDiffAt ℝ 1 (fun w ↦ (forwardBackwardEnvelope f g γ w).toReal) z ∧
      innerLimitingSubdiff (forwardBackwardEnvelope f g γ) z =
        {hessianShift f γ z (pgResidual f g γ z)} := by
  have hO : IsOpen O := (isCompositeRegular_iff.1 hreg).1
  have hfc2 : ContDiffOn ℝ 2 f O := (isCompositeRegular_iff.1 hreg).2.2.2.2.2.1
  have hg_prop : IsProperPotential g := (isCompositeRegular_iff.1 hreg).2.2.2.2.2.2.2.2.1
  obtain ⟨hcont_z, hstrict_z⟩ := hasStrictFDerivAt_fbe_aux hreg hγ hγL hγ_lt hz hU hsingle
  let W := interior U ∩ O
  have hW_open : IsOpen W := isOpen_interior.inter hO
  have hc1 : ContDiffAt ℝ 1 (fun w ↦ (forwardBackwardEnvelope f g γ w).toReal) z := by
    rw [contDiffAt_one_iff]
    refine ⟨fun y ↦ innerSL ℝ (hessianShift f γ y (pgResidual f g γ y)), W,
      hW_open.mem_nhds ⟨mem_interior_iff_mem_nhds.2 hU, hz⟩, fun y hy ↦ ?_,
      fun y hy ↦ (hasStrictFDerivAt_fbe_aux hreg hγ hγL hγ_lt hy.2 (hW_open.mem_nhds hy)
        fun w hw ↦ hsingle w (interior_subset hw.1)).2.hasFDerivAt⟩
    have hcont_y := (hasStrictFDerivAt_fbe_aux hreg hγ hγL hγ_lt hy.2 (hW_open.mem_nhds hy)
      fun w hw ↦ hsingle w (interior_subset hw.1)).1
    have hres_cont : ContinuousAt (pgResidual f g γ) y := by
      rw [show pgResidual f g γ = fun w ↦ γ⁻¹ • (w - pgSelection f g γ w) by
        funext w; exact pgResidual_def f g γ w]
      exact (continuousAt_id.sub hcont_y).const_smul γ⁻¹
    have hQ_cont : ContinuousAt (hessianShift f γ) y := by
      rw [show hessianShift f γ = fun w ↦ ContinuousLinearMap.id ℝ _ - γ • fderiv ℝ (gradient f) w
        by funext w; exact hessianShift_def f γ w]
      have hgc1 : ContDiffAt ℝ 1 (gradient f) y :=
        (hfc2.contDiffAt (hO.mem_nhds hy.2)).gradient_right (m := 1) le_rfl
      exact continuousAt_const.sub ((hgc1.continuousAt_fderiv one_ne_zero).const_smul γ)
    exact ((innerSL ℝ).continuous.continuousAt.comp
      (hQ_cont.clm_apply hres_cont)).continuousWithinAt
  refine ⟨hcont_z, hstrict_z, hc1, ?_⟩
  have hfbe_coe : forwardBackwardEnvelope f g γ =
      fun w ↦ (((forwardBackwardEnvelope f g γ w).toReal : ℝ) : EReal) := by
    funext w
    exact (EReal.coe_toReal (forwardBackwardEnvelope_ne_top f hg_prop hγ w)
      (forwardBackwardEnvelope_ne_bot f hg_prop hγ hγ_lt w)).symm
  ext v
  rw [mem_innerLimitingSubdiff_iff, hfbe_coe, limitingSubdiff_coe_eq_singleton_of_contDiffAt hc1,
    hstrict_z.hasFDerivAt.fderiv, mem_singleton_iff, mem_singleton_iff]
  exact ⟨fun h ↦ (InnerProductSpace.toDual ℝ _).injective h, fun h ↦ congrArg _ h⟩

/-- Local single-valuedness and Lipschitz continuity of `𝒯_γ`, together with `C¹` smoothness of
`F_γ` and local Lipschitz continuity of `∇F_γ(z) = Q_γ(z) ℛ_γ(z)` around `xBar ∈ dom g` with
nonempty limiting subdifferential. -/
theorem exists_pgMap_singleValued_lipschitz_and_fderiv_fbe
    {O : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EReal} {L L₂ : ℝ}
    (hreg : IsCompositeRegular O f g L L₂)
    {xBar : EuclideanSpace ℝ (Fin n)} (hxBar : xBar ∈ effDom g)
    (hprox : IsProxRegularAt g xBar)
    (hthresh : ENNReal.ofReal (1 / L) ≤ highOrderProxThreshold g 2)
    (hne : (innerLimitingSubdiff g xBar).Nonempty) :
    ∃ γHat > (0 : ℝ), γHat < 1 / L ∧ ENNReal.ofReal γHat < highOrderProxThreshold g 2 ∧
      ∀ γ ∈ Ioo (0 : ℝ) γHat, ∃ δ > (0 : ℝ), ∃ K KGrad : ℝ≥0,
        Metric.closedBall xBar δ ⊆ O ∧
        (∀ z ∈ Metric.closedBall xBar δ, pgMap f g γ z = {pgSelection f g γ z}) ∧
        LipschitzOnWith K (pgSelection f g γ) (Metric.closedBall xBar δ) ∧
        ContDiffOn ℝ 1 (fun z ↦ (forwardBackwardEnvelope f g γ z).toReal)
          (Metric.ball xBar δ) ∧
        (∀ z ∈ Metric.ball xBar δ,
          HasFDerivAt (fun w ↦ (forwardBackwardEnvelope f g γ w).toReal)
            (innerSL ℝ (hessianShift f γ z (pgResidual f g γ z))) z ∧
          gradient (fun w ↦ (forwardBackwardEnvelope f g γ w).toReal) z =
            hessianShift f γ z (pgResidual f g γ z)) ∧
        LipschitzOnWith KGrad
          (gradient (fun w ↦ (forwardBackwardEnvelope f g γ w).toReal))
          (Metric.closedBall xBar δ) := by
  have hreg_copy := hreg
  rw [isCompositeRegular_iff] at hreg
  rcases hreg with ⟨hO, _, hdom, hL, hL₂, _, hlip, hlipH, hg_prop, hg_lsc, _⟩
  let h : EuclideanSpace ℝ (Fin n) → EReal := fun z ↦ g z + (⟪gradient f xBar, z⟫ : EReal)
  have hh_prop : IsProperPotential h :=
    ⟨fun z ↦ EReal.add_ne_bot_iff.2 ⟨hg_prop.ne_bot z, EReal.coe_ne_bot _⟩,
      xBar, EReal.add_ne_top (mem_effDom_iff.1 hxBar) (EReal.coe_ne_top _)⟩
  have hh_lsc : LowerSemicontinuous h :=
    hg_lsc.add' (continuous_coe_real_ereal.comp
      (innerSL ℝ (gradient f xBar)).continuous).lowerSemicontinuous
      fun z ↦ EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
  have hh_moreau := fun {γ : ℝ} (hγ0 : γ ≠ 0) u ↦
    moreau_and_proxOp_add_inner g (gradient f xBar) hγ0 u
  have hh_thresh_eq : highOrderProxThreshold h 2 = highOrderProxThreshold g 2 := by
    rw [highOrderProxThreshold_def, highOrderProxThreshold_def]; congr 1; ext t; constructor
    · rintro ⟨γ, hγ, rfl, u, hu⟩
      refine ⟨γ, hγ, rfl, u - γ • gradient f xBar, ?_⟩
      rw [(hh_moreau hγ.ne' u).1, bot_lt_iff_ne_bot]
      exact EReal.add_ne_bot_iff.2 ⟨bot_lt_iff_ne_bot.1 hu, EReal.coe_ne_bot _⟩
    · rintro ⟨γ, hγ, rfl, w, hw⟩
      refine ⟨γ, hγ, rfl, w + γ • gradient f xBar, ?_⟩
      have hm := (hh_moreau hγ.ne' (w + γ • gradient f xBar)).1
      rw [add_sub_cancel_right] at hm; rw [bot_lt_iff_ne_bot] at hw ⊢
      intro h0; apply hw; rw [hm, h0, EReal.bot_add]
  have hthresh_g : 0 < highOrderProxThreshold g 2 :=
    (ENNReal.ofReal_pos.2 (one_div_pos.2 hL)).trans_le hthresh
  have hh_prox : IsProxRegularAt h xBar :=
    hprox.add_of_hasLipschitzGrad (L := 0) (grad := fun _ ↦ gradient f xBar)
      ⟨le_rfl, fun z ↦ (innerSL ℝ (gradient f xBar)).hasFDerivAt, fun _ _ ↦ by simp⟩
  have hh_ne : (innerLimitingSubdiff h xBar).Nonempty := by
    obtain ⟨v₀, hv₀⟩ := hne
    refine ⟨v₀ + gradient f xBar, ?_⟩
    rw [mem_innerLimitingSubdiff_iff, map_add]
    have hc1 : ContDiffAt ℝ 1 (innerSL ℝ (gradient f xBar)) xBar :=
      (innerSL ℝ (gradient f xBar)).contDiff.contDiffAt
    change _ ∈ limitingSubdiff (fun z ↦ g z + ((innerSL ℝ (gradient f xBar) z : ℝ) : EReal)) xBar
    rw [mem_limitingSubdiff_add_coe_iff_of_contDiffAt hc1,
      (innerSL ℝ (gradient f xBar)).hasFDerivAt.fderiv, add_sub_cancel_right]
    exact mem_innerLimitingSubdiff_iff.1 hv₀
  obtain ⟨γHat₀, hγHat₀, hγHat₀_lt, hball_h⟩ :=
    exists_proxOp_singleValued_lipschitz_monotone_around hh_prop hh_lsc
      (hh_thresh_eq.symm ▸ hthresh_g) hh_prox hh_ne
  rw [hh_thresh_eq] at hγHat₀_lt
  let γHat : ℝ := min γHat₀ (1 / (2 * L))
  have hγHat_lt_inv : γHat < 1 / L :=
    (min_le_right _ _).trans_lt (by rw [one_div, one_div, inv_lt_inv₀ (by positivity) hL]; linarith)
  have hγHat_lt_thresh : ENNReal.ofReal γHat < highOrderProxThreshold g 2 :=
    (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_lt hγHat₀_lt
  refine ⟨γHat, lt_min hγHat₀ (by positivity), hγHat_lt_inv, hγHat_lt_thresh, fun γ hγ_mem ↦ ?_⟩
  have hγ_pos : 0 < γ := hγ_mem.1
  have hγL : γ * L < 1 :=
    (mul_lt_mul_of_pos_right (hγ_mem.2.trans hγHat_lt_inv) hL).trans_eq (one_div_mul_cancel hL.ne')
  have hγ_lt : ENNReal.ofReal γ < highOrderProxThreshold g 2 :=
    (ENNReal.ofReal_le_ofReal hγ_mem.2.le).trans_lt hγHat_lt_thresh
  obtain ⟨δ_h, hδ_h, Kh, hprox_h, hlip_h, _⟩ :=
    hball_h γ ⟨hγ_pos, hγ_mem.2.trans_le (min_le_left _ _)⟩
  obtain ⟨r_O, hr_O, hball_O⟩ := Metric.mem_nhds_iff.1 (hO.mem_nhds (hdom hxBar))
  let δ₀ : ℝ := min (r_O / 2) (δ_h / (1 + γ * L))
  have hδ₀ : 0 < δ₀ := lt_min (half_pos hr_O) (div_pos hδ_h (by positivity))
  have hcb₀_O : Metric.closedBall xBar δ₀ ⊆ O :=
    (Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hr_O))).trans hball_O
  have hstep_lip₀ := lipschitzOnWith_forwardStep hL.le hγ_pos.le hlip
  have hmap_ball : ∀ z ∈ Metric.closedBall xBar δ₀,
      (z - γ • gradient f z) + γ • gradient f xBar ∈ Metric.closedBall xBar δ_h := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
    have hd := hstep_lip₀.dist_le_mul z (hcb₀_O hz) xBar (hdom hxBar)
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)] at hd
    rw [show (z - γ • gradient f z + γ • gradient f xBar) - xBar =
      (z - γ • gradient f z) - (xBar - γ • gradient f xBar) by abel]
    calc ‖(z - γ • gradient f z) - (xBar - γ • gradient f xBar)‖
        ≤ (1 + γ * L) * ‖z - xBar‖ := hd
      _ ≤ (1 + γ * L) * (δ_h / (1 + γ * L)) :=
          mul_le_mul_of_nonneg_left (hz.trans (min_le_right _ _)) (by positivity)
      _ = δ_h := mul_div_cancel₀ δ_h (by positivity)
  have hpg_eq_h : ∀ z ∈ Metric.closedBall xBar δ₀,
      pgMap f g γ z = {proxSelection h γ ((z - γ • gradient f z) + γ • gradient f xBar)} :=
    fun z hz ↦ by
      let u := (z - γ • gradient f z) + γ • gradient f xBar
      have h1 := hprox_h u (hmap_ball z hz)
      rw [(hh_moreau hγ_pos.ne' u).2, add_sub_cancel_right] at h1
      exact (congrFun (pgMap_def f g γ) z).trans h1
  have hpg_cb₀ : ∀ z ∈ Metric.closedBall xBar δ₀, pgMap f g γ z = {pgSelection f g γ z} :=
    fun z hz ↦ by rw [pgSelection_eq_of_eq_singleton (hpg_eq_h z hz)]; exact hpg_eq_h z hz
  let K : ℝ≥0 := Kh * (1 + γ * L).toNNReal
  have hpg_lip₀ : LipschitzOnWith K (pgSelection f g γ) (Metric.closedBall xBar δ₀) := by
    have hsh_lip : LipschitzOnWith (1 + γ * L).toNNReal
        (fun z ↦ (z - γ • gradient f z) + γ • gradient f xBar) (Metric.closedBall xBar δ₀) :=
      LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ by
        simpa [dist_eq_norm] using hstep_lip₀.dist_le_mul u (hcb₀_O hu) v (hcb₀_O hv)
    have hcomp := hlip_h.comp hsh_lip hmap_ball
    exact fun u hu v hv ↦ by
      rw [pgSelection_eq_of_eq_singleton (hpg_eq_h u hu),
        pgSelection_eq_of_eq_singleton (hpg_eq_h v hv)]
      exact hcomp hu hv
  let δ : ℝ := δ₀ / 2
  have hδ : 0 < δ := half_pos hδ₀
  have hcb_sub_ball₀ : Metric.closedBall xBar δ ⊆ Metric.ball xBar δ₀ :=
    Metric.closedBall_subset_ball (half_lt_self hδ₀)
  have hcb_sub_cb₀ : Metric.closedBall xBar δ ⊆ Metric.closedBall xBar δ₀ :=
    hcb_sub_ball₀.trans Metric.ball_subset_closedBall
  have hfbe_ball₀ : ∀ z ∈ Metric.ball xBar δ₀,
      ContDiffAt ℝ 1 (fun w ↦ (forwardBackwardEnvelope f g γ w).toReal) z ∧
      HasFDerivAt (fun w ↦ (forwardBackwardEnvelope f g γ w).toReal)
        (innerSL ℝ (hessianShift f γ z (pgResidual f g γ z))) z ∧
      gradient (fun w ↦ (forwardBackwardEnvelope f g γ w).toReal) z =
        hessianShift f γ z (pgResidual f g γ z) := fun z hz ↦ by
    have hnhds :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz) Metric.ball_subset_closedBall
    obtain ⟨_, hstr, hc1, _⟩ :=
      hasStrictFDerivAt_toReal_forwardBackwardEnvelope_of_pgMap_singleValued
        hreg_copy hγ_pos hγL hγ_lt (hcb₀_O (Metric.ball_subset_closedBall hz)) hnhds hpg_cb₀
    exact ⟨hc1, hstr.hasFDerivAt, (hasGradientAt_iff_hasFDerivAt.2 hstr.hasFDerivAt).gradient⟩
  let KR : ℝ≥0 := γ⁻¹.toNNReal * (1 + K)
  have hres_lip := (lipschitzOnWith_pgResidual hγ_pos.le hpg_lip₀).mono hcb_sub_cb₀
  let MRes : ℝ := ‖pgResidual f g γ xBar‖ + (KR : ℝ) * δ
  have hres_bdd : ∀ u ∈ Metric.closedBall xBar δ, ‖pgResidual f g γ u‖ ≤ MRes := fun u hu ↦ by
    have h1 : ‖pgResidual f g γ u - pgResidual f g γ xBar‖ ≤ (KR : ℝ) * ‖u - xBar‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm]
      exact hres_lip.dist_le_mul u hu xBar (Metric.mem_closedBall_self hδ.le)
    have h2 : ‖u - xBar‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
    have h3 : ‖pgResidual f g γ u‖ ≤ ‖pgResidual f g γ xBar‖ +
        ‖pgResidual f g γ u - pgResidual f g γ xBar‖ := by
      simpa [add_sub_cancel] using norm_add_le (pgResidual f g γ xBar)
        (pgResidual f g γ u - pgResidual f g γ xBar)
    dsimp only [MRes]; nlinarith [ KR.coe_nonneg ]
  let KGradReal : ℝ := (γ * L₂) * MRes + (1 + γ * L) * (KR : ℝ)
  have hKGrad_nn : 0 ≤ KGradReal := by
    have hMRes_nn : 0 ≤ MRes := by dsimp [MRes]; positivity
    dsimp [KGradReal]; positivity
  refine ⟨δ, hδ, K, KGradReal.toNNReal, hcb_sub_cb₀.trans hcb₀_O,
    fun z hz ↦ hpg_cb₀ z (hcb_sub_cb₀ hz), hpg_lip₀.mono hcb_sub_cb₀,
    fun z hz ↦ (hfbe_ball₀ z (Metric.ball_subset_ball (half_le_self hδ₀.le) hz)).1.contDiffWithinAt,
    fun z hz ↦ (hfbe_ball₀ z (Metric.ball_subset_ball (half_le_self hδ₀.le) hz)).2,
    LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hKGrad_nn,
    (hfbe_ball₀ u (hcb_sub_ball₀ hu)).2.2, (hfbe_ball₀ v (hcb_sub_ball₀ hv)).2.2]
  have hQuv : ‖hessianShift f γ u - hessianShift f γ v‖ ≤ (γ * L₂) * ‖u - v‖ := by
    have hdiff_eq : hessianShift f γ u - hessianShift f γ v =
        -(γ • (fderiv ℝ (gradient f) u - fderiv ℝ (gradient f) v)) :=
      ContinuousLinearMap.ext fun w ↦ by
        simp only [hessianShift_def, sub_apply, neg_apply, smul_apply, smul_sub]; abel
    rw [hdiff_eq, norm_neg, norm_smul, Real.norm_of_nonneg hγ_pos.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (hlipH u (hcb₀_O (hcb_sub_cb₀ hu)) v (hcb₀_O (hcb_sub_cb₀ hv))) hγ_pos.le
  have hQv : ‖hessianShift f γ v‖ ≤ 1 + γ * L :=
    norm_hessianShift_le hO hL.le hγ_pos.le hlip (hcb₀_O (hcb_sub_cb₀ hv))
  have hres_uv : ‖pgResidual f g γ u - pgResidual f g γ v‖ ≤ (KR : ℝ) * ‖u - v‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact hres_lip.dist_le_mul u hu v hv
  have hMRes_nn : 0 ≤ MRes := by dsimp [MRes]; positivity
  calc ‖hessianShift f γ u (pgResidual f g γ u) - hessianShift f γ v (pgResidual f g γ v)‖
      = ‖(hessianShift f γ u - hessianShift f γ v) (pgResidual f g γ u) +
          hessianShift f γ v (pgResidual f g γ u - pgResidual f g γ v)‖ := by
        congr 1; simp only [sub_apply, map_sub]; abel
    _ ≤ ‖hessianShift f γ u - hessianShift f γ v‖ * ‖pgResidual f g γ u‖ +
          ‖hessianShift f γ v‖ * ‖pgResidual f g γ u - pgResidual f g γ v‖ :=
        (norm_add_le _ _).trans (add_le_add ((hessianShift f γ u - hessianShift f γ v).le_opNorm _)
          ((hessianShift f γ v).le_opNorm _))
    _ ≤ ((γ * L₂) * ‖u - v‖) * MRes + (1 + γ * L) * ((KR : ℝ) * ‖u - v‖) :=
        add_le_add (mul_le_mul hQuv (hres_bdd u hu) (norm_nonneg _) (by positivity))
          (mul_le_mul hQv hres_uv (norm_nonneg _) (by positivity))
    _ = KGradReal * ‖u - v‖ := by dsimp [KGradReal]; ring

private lemma hasFDerivAt_half_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (w : H) :
    HasFDerivAt (fun y : H ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) (innerSL ℝ w) w := by
  have h0 : HasFDerivAt (fun y : H ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 + 0) (innerSL ℝ w) w :=
    (hasGradientAt_iff_hasFDerivAt.1
      (TauCeti.hasGradientAt_mul_norm_sq_add (1 : ℝ) (0 : ℝ) w)).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by simp)
  exact h0.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ (add_zero _).symm)

private lemma clarkeJacobian_inv_smul_id_sub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {T : H → H} {γ : ℝ} (hγ : γ ≠ 0)
    {x : H} (hT : LocallyLipschitzAt T x) :
    clarkeJacobian (fun z ↦ γ⁻¹ • (z - T z)) x =
      {M : H →L[ℝ] H | ∃ B ∈ clarkeJacobian T x,
        M = γ⁻¹ • (ContinuousLinearMap.id ℝ H - B)} := by
  have hsub_loc : LocallyLipschitzAt (fun z ↦ -T z + z) x :=
    hT.neg.add (hasStrictFDerivAt_id x).locallyLipschitzAt
  have hfun : (fun z ↦ γ⁻¹ • (z - T z)) = γ⁻¹ • fun z ↦ -T z + z := by
    funext z; simp only [Pi.smul_apply, sub_eq_neg_add, add_comm]
  have hadd : clarkeJacobian (fun z ↦ -T z + z) x =
      (fun M ↦ M + ContinuousLinearMap.id ℝ H) '' clarkeJacobian (-T) x :=
    (hasStrictFDerivAt_id x).clarkeJacobian_add_right hT.neg
  rw [hfun, clarkeJacobian_smul hsub_loc γ⁻¹, hadd, clarkeJacobian_neg]
  ext M
  simp only [mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hγ), inv_inv, mem_image, Set.mem_neg,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨B, hB, hBM⟩
    refine ⟨-B, hB, ?_⟩
    rw [sub_neg_eq_add, add_comm, hBM, smul_smul, inv_mul_cancel₀ hγ, one_smul]
  · rintro ⟨B, hB, rfl⟩
    exact ⟨-B, by simpa using hB, by
      rw [smul_smul, mul_inv_cancel₀ hγ, one_smul, sub_eq_add_neg, add_comm]⟩

/-- Symmetry of every element of `∂_C 𝒫_γ g(x - γ ∇f(x))` and exact representation,
nonemptiness, compactness, and uniform operator-norm bound of the Clarke generalized Jacobian
`∂_C ℛ_γ(x)` around `xBar ∈ dom g` for `γ ∈ (0, 1 / L)`. -/
theorem clarkeJacobian_pgResidual_eq_and_symmetric
    {O : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EReal} {L L₂ γ : ℝ}
    (hreg : IsCompositeRegular O f g L L₂) (hprox : IsProxRegularObjective g L)
    {xBar : EuclideanSpace ℝ (Fin n)} (hxBar : xBar ∈ effDom g)
    (hγ : 0 < γ) (hγ_lt_inv : γ < 1 / L)
    (hlip_prox : IsLocallySingleValuedLipschitzAt (highOrderProxOp g 2 γ)
      (xBar - γ • gradient f xBar)) :
    ∃ δ > (0 : ℝ), ∃ c₀ > (0 : ℝ),
      Metric.closedBall xBar δ ⊆ O ∧
      ∀ x ∈ Metric.closedBall xBar δ,
        (∀ W ∈ clarkeJacobian (proxSelection g γ) (x - γ • gradient f x),
          ∀ u v : EuclideanSpace ℝ (Fin n), ⟪W u, v⟫ = ⟪u, W v⟫) ∧
        (clarkeJacobian (pgResidual f g γ) x).Nonempty ∧
        IsCompact (clarkeJacobian (pgResidual f g γ) x) ∧
        clarkeJacobian (pgResidual f g γ) x =
          {M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) |
            ∃ W ∈ clarkeJacobian (proxSelection g γ) (x - γ • gradient f x),
              M = γ⁻¹ • (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
                W.comp (hessianShift f γ x))} ∧
        ∀ J ∈ clarkeJacobian (pgResidual f g γ) x, ‖J‖ ≤ c₀ := by
  rw [isCompositeRegular_iff] at hreg; rw [isProxRegularObjective_iff] at hprox
  rcases hreg with ⟨hO, _, hdom, hL, _, hfc2, hlip, _, hg_prop, hg_lsc, _⟩
  have hγL : γ * L < 1 :=
    (mul_lt_mul_of_pos_right hγ_lt_inv hL).trans_eq (one_div_mul_cancel hL.ne')
  have hγ_thresh : ENNReal.ofReal γ < highOrderProxThreshold g 2 :=
    ((ENNReal.ofReal_lt_ofReal_iff (one_div_pos.2 hL)).2 hγ_lt_inv).trans_le hprox.2
  obtain ⟨V, hV, Kp, t, ht_eq, ht_lip⟩ := isLocallySingleValuedLipschitzAt_iff.1 hlip_prox
  obtain ⟨r_V, hr_V, hball_V⟩ := Metric.mem_nhds_iff.1 hV
  obtain ⟨r_O, hr_O, hball_O⟩ := Metric.mem_nhds_iff.1 (hO.mem_nhds (hdom hxBar))
  let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z ↦ z - γ • gradient f z
  have hprox_ball : ∀ w ∈ Metric.ball (φ xBar) r_V,
      highOrderProxOp g 2 γ w = {proxSelection g γ w} := fun w hw ↦ by
    have h1 := ht_eq w (hball_V hw)
    rw [proxSelection_eq_of_eq_singleton h1]; exact h1
  have hprox_lip : LipschitzOnWith Kp (proxSelection g γ) (Metric.ball (φ xBar) r_V) :=
    fun u hu v hv ↦ by
      rw [proxSelection_eq_of_eq_singleton (ht_eq u (hball_V hu)),
        proxSelection_eq_of_eq_singleton (ht_eq v (hball_V hv))]
      exact ht_lip (hball_V hu) (hball_V hv)
  let δ : ℝ := min (r_O / 4) (r_V / (4 * (1 + γ * L)))
  have hδ : 0 < δ := lt_min (by positivity) (div_pos hr_V (by positivity))
  have hopen_sub_O : Metric.ball xBar (2 * δ) ⊆ O :=
    (Metric.ball_subset_ball (by linarith [min_le_left (r_O / 4) (r_V / (4 * (1 + γ * L)))])).trans
      hball_O
  have hφ_maps : ∀ z ∈ Metric.ball xBar (2 * δ), φ z ∈ Metric.ball (φ xBar) r_V := fun z hz ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
    have hd := (lipschitzOnWith_forwardStep hL.le hγ.le hlip).dist_le_mul
      z (hopen_sub_O hz) xBar (hdom hxBar)
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)] at hd
    have hbd : (1 + γ * L) * (2 * δ) ≤ r_V / 2 := by
      have hm := mul_le_mul_of_nonneg_left (min_le_right (r_O / 4) (r_V / (4 * (1 + γ * L))))
        (show (0 : ℝ) ≤ 2 * (1 + γ * L) by positivity)
      have heq : 2 * (1 + γ * L) * (r_V / (4 * (1 + γ * L))) = r_V / 2 := by
        field_simp [show (1 + γ * L) ≠ 0 by positivity]; ring
      linarith
    linarith [mul_lt_mul_of_pos_left hz (show (0 : ℝ) < 1 + γ * L by positivity)]
  have hT_lip :
      LipschitzOnWith (Kp * (1 + γ * L).toNNReal) (pgSelection f g γ)
        (Metric.ball xBar (2 * δ)) := by
    rw [show pgSelection f g γ = proxSelection g γ ∘ φ by funext z; exact pgSelection_def f g γ z]
    exact hprox_lip.comp ((lipschitzOnWith_forwardStep hL.le hγ.le hlip).mono hopen_sub_O)
      hφ_maps
  have hR_lip := lipschitzOnWith_pgResidual hγ.le hT_lip
  let KR : ℝ≥0 := γ⁻¹.toNNReal * (1 + Kp * (1 + γ * L).toNNReal)
  refine ⟨δ, hδ, (KR : ℝ) + 1, by positivity,
    (Metric.closedBall_subset_ball (by linarith)).trans hopen_sub_O, fun x hx ↦ ?_⟩
  have hx_ball : x ∈ Metric.ball xBar (2 * δ) := Metric.closedBall_subset_ball (by linarith) hx
  have hx_nhds : Metric.ball xBar (2 * δ) ∈ 𝓝 x := Metric.isOpen_ball.mem_nhds hx_ball
  have hx_O : x ∈ O := hopen_sub_O hx_ball
  have hφx_nhds : Metric.ball (φ xBar) r_V ∈ 𝓝 (φ x) :=
    Metric.isOpen_ball.mem_nhds (hφ_maps x hx_ball)
  have hsym : ∀ W ∈ clarkeJacobian (proxSelection g γ) (φ x),
      ∀ u v : EuclideanSpace ℝ (Fin n), ⟪W u, v⟫ = ⟪u, W v⟫ := by
    let ψ_pot : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2 - γ * (highOrderMoreauEnv g 2 γ w).toReal
    have hev : ∀ᶠ w in 𝓝 (φ x), HasFDerivAt ψ_pot (innerSL ℝ (proxSelection g γ w)) w := by
      refine Filter.eventually_of_mem hφx_nhds fun w hw ↦ ?_
      have h1 := hasFDerivAt_half_norm_sq w
      have h2 := (hasFDerivAt_toReal_highOrderMoreauEnv_of_singleValued hg_prop hg_lsc hγ hγ_thresh
        (Metric.isOpen_ball.mem_nhds hw) hprox_ball).const_mul γ
      refine (h1.sub h2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [sub_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]
      rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hγ.ne', one_mul, inner_sub_left]; ring
    exact fun W hW u v ↦ adjoint_eq_self_of_mem_clarkeJacobian_gradient hev hW u v
  have hφ_strict := hasStrictFDerivAt_forwardStep hO hfc2 γ hx_O
  have hbij := bijective_hessianShift hO hL.le hγ.le hγL hlip hx_O
  have hT_eq : clarkeJacobian (pgSelection f g γ) x =
      (fun W : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦
        W.comp (hessianShift f γ x)) ''
        clarkeJacobian (proxSelection g γ) (φ x) := by
    rw [show pgSelection f g γ = proxSelection g γ ∘ φ by funext z; exact pgSelection_def f g γ z]
    exact clarkeJacobian_comp_eq_of_hasStrictFDerivAt_right hφ_strict hbij
      (hprox_lip.locallyLipschitzAt hφx_nhds)
  have hT_loc : LocallyLipschitzAt (pgSelection f g γ) x := hT_lip.locallyLipschitzAt hx_nhds
  have hR_eq : clarkeJacobian (pgResidual f g γ) x =
      {M | ∃ W ∈ clarkeJacobian (proxSelection g γ) (φ x),
        M = γ⁻¹ • (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
          W.comp (hessianShift f γ x))} := by
    have hfun : pgResidual f g γ = fun z ↦ γ⁻¹ • (z - pgSelection f g γ z) := by
      funext z; exact pgResidual_def f g γ z
    rw [hfun, clarkeJacobian_inv_smul_id_sub hγ.ne' hT_loc, hT_eq]
    ext M
    simp only [Set.mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨B, ⟨W, hW, rfl⟩, rfl⟩; exact ⟨W, hW, rfl⟩
    · rintro ⟨W, hW, rfl⟩; exact ⟨W.comp (hessianShift f γ x), ⟨W, hW, rfl⟩, rfl⟩
  exact ⟨hsym, nonempty_clarkeJacobian hx_nhds hR_lip, isCompact_clarkeJacobian hx_nhds hR_lip,
    hR_eq, fun J hJ ↦ (norm_le_of_mem_clarkeJacobian hx_nhds hR_lip hJ).trans (by linarith)⟩

/-! ### Metric Subregularity, Quadratic Growth, and Matrix Support Stability (`§2.4`) -/

private lemma infDist_eq_of_inter_ball_eq {E : Type*} [PseudoMetricSpace E]
    {S₁ S₂ : Set E} {xBar x : E} {r : ℝ}
    (hxBar : xBar ∈ S₁ ∧ xBar ∈ S₂) (hx : dist x xBar ≤ r / 3) (hr : 0 < r)
    (hinter : S₁ ∩ Metric.ball xBar r = S₂ ∩ Metric.ball xBar r) :
    Metric.infDist x S₁ = Metric.infDist x S₂ := by
  have hle : ∀ {A B : Set E}, xBar ∈ A → xBar ∈ B →
      A ∩ Metric.ball xBar r = B ∩ Metric.ball xBar r → Metric.infDist x A ≤ Metric.infDist x B :=
    fun {A B} hA hB hAB ↦ le_of_forall_pos_le_add fun η hη ↦ by
      obtain ⟨z, hzB, hxz⟩ := (Metric.infDist_lt_iff ⟨xBar, hB⟩).1
        (lt_add_of_pos_right (Metric.infDist x B) (lt_min hη (div_pos hr three_pos : 0 < r / 3)))
      have hinf_le : Metric.infDist x B ≤ r / 3 := (Metric.infDist_le_dist_of_mem hB).trans hx
      have hz_ball : z ∈ Metric.ball xBar r := Metric.mem_ball.2 <| by
        linarith [dist_triangle_left z xBar x, min_le_right η (r / 3)]
      have hzA : z ∈ A := (Set.ext_iff.1 hAB z |>.2 ⟨hzB, hz_ball⟩).1
      exact (Metric.infDist_le_dist_of_mem hzA).trans
        (hxz.le.trans (by linarith [min_le_left η (r / 3)]))
  exact le_antisymm (hle hxBar.1 hxBar.2 hinter) (hle hxBar.2 hxBar.1 hinter.symm)

/-- Equivalence between metric subregularity of `ℛ_γ` at `(xBar, 0)` and metric subregularity of
`∂F_γ` at `(xBar, 0)` for `γ ∈ (0, min {γ_g, 1 / (L + 2 α)}]` when `𝒯_γ` is locally single-valued
around `xBar`. -/
theorem isMetricallySubregularAt_pgResidual_iff_fbeSubdiff
    {O : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EReal} {L L₂ α γ : ℝ}
    (hreg : IsCompositeRegular O f g L L₂) (hα : 0 < α) (hγ : 0 < γ)
    (hγ_le : γ ≤ 1 / (L + 2 * α)) (hγ_lt : ENNReal.ofReal γ < highOrderProxThreshold g 2)
    {xBar : EuclideanSpace ℝ (Fin n)}
    (hxBar0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ pgResidualSet f g γ xBar)
    (hsingle : ∃ U ∈ 𝓝 xBar, ∀ z ∈ U, pgMap f g γ z = {pgSelection f g γ z}) :
    IsMetricallySubregularAt (pgResidualSet f g γ) xBar 0 ↔
      IsMetricallySubregularAt (innerLimitingSubdiff (forwardBackwardEnvelope f g γ)) xBar 0 := by
  have hreg_copy := hreg
  rw [isCompositeRegular_iff] at hreg
  rcases hreg with ⟨hO, _, hdom, hL, _, _, hlip, _, _, _, _⟩
  obtain ⟨U, hU, hU_eq⟩ := hsingle
  have hxBar_pg := mem_pgMap_iff.1 ((zero_mem_pgResidualSet_iff hγ.ne').1 hxBar0)
  have hxBar_O : xBar ∈ O := hdom (mem_effDom_iff.2 (apply_ne_top_of_mem_highOrderProxOp hxBar_pg))
  have h1_sub : 2 * α / (L + 2 * α) ≤ 1 - γ * L := by
    have hpos : 0 < L + 2 * α := by positivity
    have hγL_le : γ * L ≤ L / (L + 2 * α) :=
      (mul_le_mul_of_nonneg_right hγ_le hL.le).trans_eq (one_div_mul_eq_div _ _)
    have hid : 1 - L / (L + 2 * α) = 2 * α / (L + 2 * α) := by field_simp [hpos.ne']; ring
    linarith
  have hγL : γ * L < 1 := by linarith [show 0 < 2 * α / (L + 2 * α) by positivity]
  let W := interior U ∩ O
  have hW_nhds : W ∈ 𝓝 xBar := Filter.inter_mem (interior_mem_nhds.2 hU) (hO.mem_nhds hxBar_O)
  have hres_eq : pgResidualSet f g γ =ᶠ[𝓝 xBar] fun z ↦ {pgResidual f g γ z} :=
    Filter.eventually_of_mem hU fun z hz ↦ pgResidualSet_eq_singleton_pgResidual (hU_eq z hz)
  have hsub_eq : innerLimitingSubdiff (forwardBackwardEnvelope f g γ) =ᶠ[𝓝 xBar]
      fun z ↦ {hessianShift f γ z (pgResidual f g γ z)} :=
    Filter.eventually_of_mem hW_nhds fun z hz ↦
      (hasStrictFDerivAt_toReal_forwardBackwardEnvelope_of_pgMap_singleValued hreg_copy hγ hγL hγ_lt
        hz.2 ((isOpen_interior.inter hO).mem_nhds hz)
        fun w hw ↦ hU_eq w (interior_subset hw.1)).2.2.2
  have hxBar_res0 : pgResidual f g γ xBar = 0 := by
    have h := pgResidualSet_eq_singleton_pgResidual (hU_eq xBar (mem_of_mem_nhds hU))
    rw [h, mem_singleton_iff] at hxBar0; exact hxBar0.symm
  rw [isMetricallySubregularAt_congr_nhds hres_eq, isMetricallySubregularAt_congr_nhds hsub_eq]
  exact isMetricallySubregularAt_comp_clm_iff (R := pgResidual f g γ) (Q := hessianShift f γ)
    hxBar_res0 hW_nhds (c₁ := 2 * α / (L + 2 * α)) (c₂ := 1 + γ * L) (by positivity)
    (fun z hz v ↦ (mul_le_mul_of_nonneg_right h1_sub (norm_nonneg v)).trans
      (one_sub_mul_norm_le_norm_hessianShift_apply hO hL.le hγ.le hlip hz.2 v))
    (fun z hz ↦ norm_hessianShift_le hO hL.le hγ.le hlip hz.2)

private lemma exists_quadGrowth_of_fbe_ball {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {F_real : H → ℝ} {subdiff_F : H → Set H}
    {resSet : H → Set H} {G : H → H} {xBar : H} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hball : ∀ z ∈ Metric.ball xBar r₀,
      HasFDerivAt F_real (innerSL ℝ (G z)) z ∧ subdiff_F z = {G z})
    (hmin : IsLocalMin F_real xBar)
    (hsub : IsMetricallySubregularAt subdiff_F xBar 0)
    (hxBar0 : (0 : H) ∈ resSet xBar)
    (hinter : {z | G z = 0} ∩ Metric.ball xBar r₀ =
      {z | (0 : H) ∈ resSet z} ∩ Metric.ball xBar r₀) :
    ∃ δ > (0 : ℝ), ∃ κ > (0 : ℝ),
      ∀ x ∈ Metric.closedBall xBar δ,
        κ * Metric.infDist x {z | (0 : H) ∈ resSet z} ^ 2 ≤ F_real x - F_real xBar := by
  have hsub_G : IsMetricallySubregularAt (fun z ↦ {G z}) xBar 0 :=
    (isMetricallySubregularAt_congr_nhds
      (Filter.eventually_of_mem (Metric.ball_mem_nhds xBar hr₀) fun z hz ↦ (hball z hz).2)).1
      hsub
  obtain ⟨δ₁, hδ₁, κ, hκ, hqg⟩ := isLocalQuadGrowth_of_isMetricallySubregularAt_fderiv hr₀
    (fun z hz ↦ (hball z hz).1) hmin hsub_G
  have hxBarG : G xBar = 0 :=
    ((Set.ext_iff.1 hinter xBar).2 ⟨hxBar0, Metric.mem_ball_self hr₀⟩).1
  have hxBar_mem : xBar ∈ {z | (0 : H) ∈ resSet z} := hxBar0
  refine ⟨min δ₁ (r₀ / 3), lt_min hδ₁ (div_pos hr₀ three_pos), κ, hκ, fun x hx ↦ ?_⟩
  rw [← infDist_eq_of_inter_ball_eq (S₁ := {z | G z = 0}) (S₂ := {z | (0 : H) ∈ resSet z})
    ⟨hxBarG, hxBar_mem⟩ ((Metric.mem_closedBall.1 hx).trans (min_le_right _ _)) hr₀ hinter]
  exact hqg x (Metric.closedBall_subset_closedBall (min_le_left _ _) hx)

/-- Local quadratic growth `(F_γ(x)).toReal - (F_γ(xBar)).toReal ≥ κ dist(x, ℛ_γ⁻¹(0))²` near a
local minimizer `xBar` of `F_γ` at which `∂F_γ` is metrically subregular for `0`. -/
theorem exists_quadGrowth_forwardBackwardEnvelope_of_subregular
    {O : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EReal} {L L₂ α γ : ℝ}
    (hreg : IsCompositeRegular O f g L L₂) (hα : 0 < α) (hγ : 0 < γ)
    (hγ_le : γ ≤ 1 / (L + 2 * α)) (hγ_lt : ENNReal.ofReal γ < highOrderProxThreshold g 2)
    {xBar : EuclideanSpace ℝ (Fin n)}
    (hxBar0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ pgResidualSet f g γ xBar)
    (hsingle : ∃ U ∈ 𝓝 xBar, ∀ z ∈ U, pgMap f g γ z = {pgSelection f g γ z})
    (hmin : IsLocalMin (forwardBackwardEnvelope f g γ) xBar)
    (hsub : IsMetricallySubregularAt (innerLimitingSubdiff (forwardBackwardEnvelope f g γ))
      xBar 0) :
    ∃ δ > (0 : ℝ), ∃ κ > (0 : ℝ),
      ∀ x ∈ Metric.closedBall xBar δ,
        κ * Metric.infDist x {z | (0 : EuclideanSpace ℝ (Fin n)) ∈ pgResidualSet f g γ z} ^ 2 ≤
          (forwardBackwardEnvelope f g γ x).toReal -
            (forwardBackwardEnvelope f g γ xBar).toReal := by
  have hreg_copy := hreg
  rw [isCompositeRegular_iff] at hreg
  rcases hreg with ⟨hO, _, hdom, hL, _, _, hlip, _, hg_prop, _, _⟩
  obtain ⟨U, hU, hU_eq⟩ := hsingle
  have hxBar_pg := mem_pgMap_iff.1 ((zero_mem_pgResidualSet_iff hγ.ne').1 hxBar0)
  have hxBar_O : xBar ∈ O := hdom (mem_effDom_iff.2 (apply_ne_top_of_mem_highOrderProxOp hxBar_pg))
  have hγL : γ * L < 1 := by
    have hpos : 0 < L + 2 * α := by positivity
    have hγL_le : γ * L ≤ L / (L + 2 * α) :=
      (mul_le_mul_of_nonneg_right hγ_le hL.le).trans_eq (one_div_mul_eq_div _ _)
    have hlt : L / (L + 2 * α) < 1 := (div_lt_one hpos).2 (by linarith)
    linarith
  obtain ⟨r₀, hr₀, hball₀⟩ :=
    Metric.mem_nhds_iff.1 (Filter.inter_mem (interior_mem_nhds.2 hU) (hO.mem_nhds hxBar_O))
  let G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ hessianShift f γ z (pgResidual f g γ z)
  have hfbe_ball : ∀ z ∈ Metric.ball xBar r₀,
      HasFDerivAt (fun w ↦ (forwardBackwardEnvelope f g γ w).toReal) (innerSL ℝ (G z)) z ∧
      innerLimitingSubdiff (forwardBackwardEnvelope f g γ) z = {G z} := fun z hz ↦ by
    have h := hasStrictFDerivAt_toReal_forwardBackwardEnvelope_of_pgMap_singleValued hreg_copy
      hγ hγL hγ_lt (hball₀ hz).2 (Metric.isOpen_ball.mem_nhds hz)
      fun w hw ↦ hU_eq w (interior_subset (hball₀ hw).1)
    exact ⟨h.2.1.hasFDerivAt, h.2.2.2⟩
  have hmin_real : IsLocalMin (fun w ↦ (forwardBackwardEnvelope f g γ w).toReal) xBar :=
    hmin.mono fun w hw ↦ EReal.toReal_le_toReal hw
      (forwardBackwardEnvelope_ne_bot f hg_prop hγ hγ_lt xBar)
      (forwardBackwardEnvelope_ne_top f hg_prop hγ w)
  have hinter : {z | G z = 0} ∩ Metric.ball xBar r₀ =
      {z | (0 : EuclideanSpace ℝ (Fin n)) ∈ pgResidualSet f g γ z} ∩ Metric.ball xBar r₀ := by
    ext z; simp only [mem_inter_iff, Set.mem_ofPred_eq]
    refine and_congr_left fun hz ↦ ?_
    have hz_U : z ∈ U := interior_subset (hball₀ hz).1
    have hbij := bijective_hessianShift hO hL.le hγ.le hγL hlip (hball₀ hz).2
    rw [pgResidualSet_eq_singleton_pgResidual (hU_eq z hz_U), mem_singleton_iff, eq_comm]
    exact ⟨fun h0 ↦ hbij.1 (by dsimp [G] at h0; rwa [map_zero]),
      fun h0 ↦ by dsimp [G]; rw [← h0, map_zero]⟩
  exact exists_quadGrowth_of_fbe_ball hr₀ hfbe_ball hmin_real hsub hxBar0 hinter

/-- Coordinate support stability `supp(C x) = supp(C y)` whenever `|C x|_min ≥ ν`, `|C y|_min ≥ ν`,
and `‖C‖₂ ‖x - y‖ < ν`. -/
theorem vecSupport_toEuclideanLin_eq {l : ℕ} (C : Matrix (Fin l) (Fin n) ℝ) {ν : ℝ}
    {x y : EuclideanSpace ℝ (Fin n)}
    (hx : (ν : EReal) ≤ minSupportAbs (C.toEuclideanLin x))
    (hy : (ν : EReal) ≤ minSupportAbs (C.toEuclideanLin y))
    (hxy : ‖(C.toEuclideanLin).toContinuousLinearMap‖ * ‖x - y‖ < ν) :
    vecSupport (C.toEuclideanLin x) = vecSupport (C.toEuclideanLin y) := by
  have hsub : ∀ {u v : EuclideanSpace ℝ (Fin n)},
      (ν : EReal) ≤ minSupportAbs (C.toEuclideanLin u) →
      ‖(C.toEuclideanLin).toContinuousLinearMap‖ * ‖u - v‖ < ν →
      vecSupport (C.toEuclideanLin u) ⊆ vecSupport (C.toEuclideanLin v) :=
    fun {u v} hu huv j hj ↦ by
      rw [mem_vecSupport_iff] at hj ⊢
      have hge : ν ≤ |(C.toEuclideanLin u) j| := coe_le_minSupportAbs_iff.1 hu j hj
      intro hv0
      have hcoord : |(C.toEuclideanLin u) j - (C.toEuclideanLin v) j| ≤
          ‖(C.toEuclideanLin).toContinuousLinearMap (u - v)‖ := by
        simpa [LinearMap.sub_apply] using
          PiLp.norm_apply_le ((C.toEuclideanLin).toContinuousLinearMap (u - v)) j
      rw [hv0, sub_zero] at hcoord
      linarith [(hcoord.trans ((C.toEuclideanLin).toContinuousLinearMap.le_opNorm (u - v))).trans_lt
        huv]
  exact Subset.antisymm (hsub hx hxy) (hsub hy (by rwa [norm_sub_rev]))

/-- Division-form corollary of `vecSupport_toEuclideanLin_eq` for nonzero `C ∈ ℝ^{l × n}`. -/
theorem vecSupport_toEuclideanLin_eq_of_lt_div {l : ℕ} (C : Matrix (Fin l) (Fin n) ℝ)
    (hC : C ≠ 0) {ν : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : (ν : EReal) ≤ minSupportAbs (C.toEuclideanLin x))
    (hy : (ν : EReal) ≤ minSupportAbs (C.toEuclideanLin y))
    (hxy : ‖x - y‖ < ν / ‖(C.toEuclideanLin).toContinuousLinearMap‖) :
    vecSupport (C.toEuclideanLin x) = vecSupport (C.toEuclideanLin y) := by
  have hnorm_pos : 0 < ‖(C.toEuclideanLin).toContinuousLinearMap‖ := norm_pos_iff.2 fun h0 ↦
    hC (Matrix.toEuclideanLin.injective
      (LinearMap.toContinuousLinearMap.injective (by simpa using h0)))
  exact vecSupport_toEuclideanLin_eq C hx hy ((lt_div_iff₀' hnorm_pos).1 hxy)

end Papers.arxiv_2509_05765
