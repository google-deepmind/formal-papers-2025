module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Nilsson, Anton Åkerman, Pontus Giselsson,
   "Extending Douglas-Rachford Splitting for Convex Optimization", arXiv:2511.19637 (v2),
   https://arxiv.org/abs/2511.19637. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Analysis.InnerProductSpace.MetricProjection
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2511_19637.ConicComposition
public import Papers.arxiv_2511_19637.Foundations

import PaperLib.Optimization.MonotoneOperator.Perturbation
import Papers.arxiv_2511_19637.LyapunovConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Extended Generalized Alternating Projections (Section 6.4 of `arXiv:2511.19637v2`)

Formalization under standard Lean axioms of Section 6.4 (Extending Generalized Alternating
Projections, Algorithm 6) of Max Nilsson, Anton Åkerman, and
Pontus Giselsson, "Extending Douglas-Rachford Splitting for Convex Optimization"
(`arXiv:2511.19637v2`).

## Main declarations

- **Squared-distance penalty and feasibility equivalence**: `invWeight`, `distSqPenalty`,
  `inGamma0_distSqPenalty`, `argminSet_distSqPenalty_add_eq_inter`,
  `zeroSet_opAdd_subdifferential_distSqPenalty_eq_inter`.
- **Proximal and relaxed-projection calculus**: `proximalOp_charIndicator_eq_metricProjection`,
  `proximalOp_distSqPenalty`, `setRelaxedProj`, `relaxedResolvent_subdifferential_distSqPenalty`,
  `exists_distSqPenalty_weight_eq`.
- **Extended Generalized Alternating Projections (Algorithm 6)**: `gapPenaltyWeight₁`,
  `gapPenaltyWeight₂`, `gapStep`, `gapSeq`, `gapStep_eq_extendedDROp`, `gapSeq_eq_edrZSeq`,
  `extendedGAP_param_mem_union_iff`, `extendedGAP_convergence`,
  `extendedGAP_convergence_finiteDimensional`, and the non-vacuity witness
  `exists_nontrivial_extendedGAP_witness` (with step length $\mu_1 > 2$).

## Source correspondence

Anchored to `sections/6_ADMM_and_CP.tex` (lines 331–403):
- Feasibility problem and squared-distance formulation (Eq. (40), Eq. (41)): `distSqPenalty`,
  `inGamma0_distSqPenalty`, `argminSet_distSqPenalty_add_eq_inter`,
  `zeroSet_opAdd_subdifferential_distSqPenalty_eq_inter`.
- Proximal operator and relaxed resolvent of $c \mathrm{dist}_C^2$:
  `proximalOp_distSqPenalty`, `setRelaxedProj`, `relaxedResolvent_subdifferential_distSqPenalty`,
  `exists_distSqPenalty_weight_eq`.
- Algorithm 6, reduction to Algorithm 1, and convergence:
  `gapStep`, `gapSeq`, `gapStep_eq_extendedDROp`, `gapSeq_eq_edrZSeq`,
  `extendedGAP_param_mem_union_iff`, `extendedGAP_convergence`,
  `extendedGAP_convergence_finiteDimensional`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2511_19637

/-! ### Section 6.4: Squared-Distance Penalty and Projection Calculus -/

section ExtendedGeneralizedAlternatingProjections

/-- Extended reciprocal $c^{-1}$ for $c \in \mathbb{R} \cup \{+\infty\}$ with the convention
$(+\infty)^{-1} = 0$. -/
@[expose] noncomputable def invWeight (c : WithTop ℝ) : ℝ :=
  Option.elim c 0 Inv.inv

/-- Definitional unfolding of `invWeight`. -/
theorem invWeight_def (c : WithTop ℝ) : invWeight c = Option.elim c 0 Inv.inv := rfl

/-- At $c = +\infty$, `invWeight ⊤ = 0`. -/
@[simp] theorem invWeight_top : invWeight (⊤ : WithTop ℝ) = 0 := rfl

/-- At a finite real weight $c_0$, `invWeight (c₀ : WithTop ℝ) = c₀⁻¹`. -/
@[simp] theorem invWeight_coe (c₀ : ℝ) : invWeight (c₀ : WithTop ℝ) = c₀⁻¹ := rfl

/-- For `0 < c : WithTop ℝ`, `0 ≤ invWeight c`. -/
theorem invWeight_nonneg {c : WithTop ℝ} (hc : (0 : WithTop ℝ) < c) : 0 ≤ invWeight c := by
  cases c with
  | top => simp
  | coe c₀ =>
    rw [invWeight_coe]
    exact inv_nonneg.mpr (WithTop.coe_lt_coe.mp hc).le

/-- Squared-distance penalty $c \mathrm{dist}_C^2(x)$ for $c \in (0, +\infty]$, with the
convention $(+\infty) \cdot \mathrm{dist}_C^2 = \iota_C$. -/
@[expose] noncomputable def distSqPenalty {H : Type*} [PseudoMetricSpace H] (C : Set H)
    (c : WithTop ℝ) (x : H) : EReal :=
  Option.elim c (VariationalAnalysis.charIndicator C x)
    (fun c₀ ↦ ((c₀ * (Metric.infDist x C) ^ 2 : ℝ) : EReal))

/-- Definitional unfolding of `distSqPenalty`. -/
theorem distSqPenalty_def {H : Type*} [PseudoMetricSpace H] (C : Set H) (c : WithTop ℝ)
    (x : H) :
    distSqPenalty C c x = Option.elim c (VariationalAnalysis.charIndicator C x)
      (fun c₀ ↦ ((c₀ * (Metric.infDist x C) ^ 2 : ℝ) : EReal)) := rfl

/-- For $c = +\infty$, `distSqPenalty C ⊤` is the indicator $\iota_C$. -/
@[simp] theorem distSqPenalty_top {H : Type*} [PseudoMetricSpace H] (C : Set H) :
    distSqPenalty C ⊤ = VariationalAnalysis.charIndicator C := rfl

/-- For finite $c_0 \in \mathbb{R}$, `distSqPenalty C c₀ x = c₀ * dist_C^2(x)`. -/
@[simp] theorem distSqPenalty_coe {H : Type*} [PseudoMetricSpace H] (C : Set H) (c₀ : ℝ)
    (x : H) :
    distSqPenalty C (c₀ : WithTop ℝ) x = ((c₀ * (Metric.infDist x C) ^ 2 : ℝ) : EReal) := rfl

/-- Nonnegativity of `distSqPenalty C c x` whenever `0 < c`. -/
theorem distSqPenalty_nonneg {H : Type*} [PseudoMetricSpace H] {C : Set H} {c : WithTop ℝ}
    (hc : (0 : WithTop ℝ) < c) (x : H) : 0 ≤ distSqPenalty C c x := by
  cases c with
  | top => exact VariationalAnalysis.charIndicator_nonneg C x
  | coe c₀ =>
    have hc₀ : 0 < c₀ := WithTop.coe_lt_coe.mp hc
    rw [distSqPenalty_coe, EReal.coe_nonneg]
    exact mul_nonneg hc₀.le (sq_nonneg _)

/-- Vanishing of `distSqPenalty C c x` characterizes membership in a nonempty closed set `C` when
`0 < c`. -/
theorem distSqPenalty_eq_zero_iff {H : Type*} [PseudoMetricSpace H] {C : Set H}
    (hC_ne : C.Nonempty) (hC_cl : IsClosed C) {c : WithTop ℝ} (hc : (0 : WithTop ℝ) < c)
    {x : H} :
    distSqPenalty C c x = 0 ↔ x ∈ C := by
  cases c with
  | top =>
    rw [distSqPenalty_top]
    by_cases hx : x ∈ C
    · simp [hx]
    · simp [hx]
  | coe c₀ =>
    have hc₀ : 0 < c₀ := WithTop.coe_lt_coe.mp hc
    rw [distSqPenalty_coe, ← EReal.coe_zero, EReal.coe_eq_coe_iff, mul_eq_zero,
      sq_eq_zero_iff, or_iff_right hc₀.ne', hC_cl.mem_iff_infDist_zero hC_ne]

/-- Relaxed projection operator $R_C^\mu := (1 - \mu)\mathrm{Id} + \mu \Pi_C$. -/
@[expose] noncomputable def setRelaxedProj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (C : Set H) (μ : ℝ) (z : H) : H :=
  (1 - μ) • z + μ • Cslib.metricProjection C z

/-- Definitional unfolding of `setRelaxedProj`. -/
theorem setRelaxedProj_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : Set H) (μ : ℝ) :
    setRelaxedProj C μ = fun z ↦ (1 - μ) • z + μ • Cslib.metricProjection C z := rfl

/-- Pointwise evaluation of `setRelaxedProj`. -/
theorem setRelaxedProj_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : Set H) (μ : ℝ) (z : H) :
    setRelaxedProj C μ z = (1 - μ) • z + μ • Cslib.metricProjection C z := rfl

section HilbertGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma infDist_eq_norm_sub_metricProjection {C : Set H} (hC_ne : C.Nonempty)
    (hC_cl : IsClosed C) (hC_conv : Convex ℝ C) (x : H) :
    Metric.infDist x C = ‖x - Cslib.metricProjection C x‖ := by
  rw [Cslib.norm_sub_metricProjection hC_ne hC_cl.isComplete hC_conv x, Metric.infDist_eq_iInf]
  refine iInf_congr fun w ↦ ?_
  rw [dist_eq_norm]

/-- For a nonempty closed convex set $C \subseteq H$ and $c \in (0, +\infty]$, the squared-distance
penalty `distSqPenalty C c` belongs to $\Gamma_0(H)$. -/
theorem inGamma0_distSqPenalty {C : Set H} (hC_ne : C.Nonempty) (hC_cl : IsClosed C)
    (hC_conv : Convex ℝ C) {c : WithTop ℝ} (hc : (0 : WithTop ℝ) < c) :
    VariationalAnalysis.InGamma0 (distSqPenalty C c) := by
  cases c with
  | top =>
    exact VariationalAnalysis.inGamma0_charIndicator_iff.mpr ⟨hC_ne, hC_cl, hC_conv⟩
  | coe c₀ =>
    have hc₀ : 0 < c₀ := WithTop.coe_lt_coe.mp hc
    have hcont : Continuous (fun x : H ↦ c₀ * (Metric.infDist x C) ^ 2) :=
      continuous_const.mul ((Metric.continuous_infDist_pt C).pow 2)
    have hconv : ConvexOn ℝ Set.univ (fun x : H ↦ c₀ * (Metric.infDist x C) ^ 2) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      set px := Cslib.metricProjection C x
      set py := Cslib.metricProjection C y
      have hpx : px ∈ C := Cslib.metricProjection_mem hC_ne hC_cl.isComplete hC_conv x
      have hpy : py ∈ C := Cslib.metricProjection_mem hC_ne hC_cl.isComplete hC_conv y
      have hcomb : a • px + b • py ∈ C := hC_conv hpx hpy ha hb hab
      have hd_le : Metric.infDist (a • x + b • y) C ≤
          a * Metric.infDist x C + b * Metric.infDist y C := by
        calc Metric.infDist (a • x + b • y) C
            ≤ dist (a • x + b • y) (a • px + b • py) := Metric.infDist_le_dist_of_mem hcomb
          _ = ‖a • (x - px) + b • (y - py)‖ := by
              rw [dist_eq_norm]; congr 1; module
          _ ≤ ‖a • (x - px)‖ + ‖b • (y - py)‖ := norm_add_le _ _
          _ = a * ‖x - px‖ + b * ‖y - py‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
          _ = a * Metric.infDist x C + b * Metric.infDist y C := by
              rw [infDist_eq_norm_sub_metricProjection hC_ne hC_cl hC_conv x,
                infDist_eq_norm_sub_metricProjection hC_ne hC_cl hC_conv y]
      have hsq_le : (Metric.infDist (a • x + b • y) C) ^ 2 ≤
          (a * Metric.infDist x C + b * Metric.infDist y C) ^ 2 :=
        pow_le_pow_left₀ Metric.infDist_nonneg hd_le 2
      have hjensen : (a * Metric.infDist x C + b * Metric.infDist y C) ^ 2 ≤
          a * (Metric.infDist x C) ^ 2 + b * (Metric.infDist y C) ^ 2 := by
        have hdiff : a * (Metric.infDist x C) ^ 2 + b * (Metric.infDist y C) ^ 2 -
            (a * Metric.infDist x C + b * Metric.infDist y C) ^ 2 =
            a * b * (Metric.infDist x C - Metric.infDist y C) ^ 2 := by
          calc a * (Metric.infDist x C) ^ 2 + b * (Metric.infDist y C) ^ 2 -
                (a * Metric.infDist x C + b * Metric.infDist y C) ^ 2
              = a * (1 - a) * (Metric.infDist x C) ^ 2 + b * (1 - b) * (Metric.infDist y C) ^ 2 -
                  2 * a * b * Metric.infDist x C * Metric.infDist y C := by ring
            _ = a * b * (Metric.infDist x C) ^ 2 + b * a * (Metric.infDist y C) ^ 2 -
                  2 * a * b * Metric.infDist x C * Metric.infDist y C := by
                rw [show 1 - a = b by linarith, show 1 - b = a by linarith]
            _ = a * b * (Metric.infDist x C - Metric.infDist y C) ^ 2 := by ring
        have hnn : 0 ≤ a * b * (Metric.infDist x C - Metric.infDist y C) ^ 2 := by positivity
        linarith
      have htot := hsq_le.trans hjensen
      calc c₀ * (Metric.infDist (a • x + b • y) C) ^ 2
          ≤ c₀ * (a * (Metric.infDist x C) ^ 2 + b * (Metric.infDist y C) ^ 2) :=
            mul_le_mul_of_nonneg_left htot hc₀.le
        _ = a * (c₀ * (Metric.infDist x C) ^ 2) + b * (c₀ * (Metric.infDist y C) ^ 2) := by ring
    refine VariationalAnalysis.inGamma0_iff.mpr
      ⟨⟨fun x ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
        (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous, ?_⟩
    convert hconv.convex_epigraph using 1
    ext ⟨x, r⟩
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, distSqPenalty_coe, EReal.coe_le_coe_iff]
    simp only [Set.mem_univ, true_and]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- When $C \cap D \neq \emptyset$, global minimizers of $c \mathrm{dist}_C^2 +
d \mathrm{dist}_D^2$ coincide exactly with $C \cap D$. -/
theorem argminSet_distSqPenalty_add_eq_inter {C D : Set H} (hC_ne : C.Nonempty)
    (hC_cl : IsClosed C) (hD_ne : D.Nonempty) (hD_cl : IsClosed D)
    {c d : WithTop ℝ} (hc : (0 : WithTop ℝ) < c) (hd : (0 : WithTop ℝ) < d)
    (hinter : (C ∩ D).Nonempty) :
    argminSet (fun x ↦ distSqPenalty C c x + distSqPenalty D d x) = C ∩ D := by
  obtain ⟨x₀, hx₀C, hx₀D⟩ := hinter
  have h0 : distSqPenalty C c x₀ + distSqPenalty D d x₀ = 0 := by
    rw [(distSqPenalty_eq_zero_iff hC_ne hC_cl hc).mpr hx₀C,
      (distSqPenalty_eq_zero_iff hD_ne hD_cl hd).mpr hx₀D, add_zero]
  ext x
  rw [mem_argminSet_iff_forall_le]
  constructor
  · intro hmin
    have hle : distSqPenalty C c x + distSqPenalty D d x ≤ 0 := h0 ▸ hmin x₀
    have hC0 : distSqPenalty C c x ≤ 0 :=
      (le_add_of_nonneg_right (distSqPenalty_nonneg hd x)).trans hle
    have hD0 : distSqPenalty D d x ≤ 0 :=
      (le_add_of_nonneg_left (distSqPenalty_nonneg hc x)).trans hle
    exact ⟨(distSqPenalty_eq_zero_iff hC_ne hC_cl hc).mp
        (le_antisymm hC0 (distSqPenalty_nonneg hc x)),
      (distSqPenalty_eq_zero_iff hD_ne hD_cl hd).mp
        (le_antisymm hD0 (distSqPenalty_nonneg hd x))⟩
  · rintro ⟨hxC, hxD⟩ z
    rw [(distSqPenalty_eq_zero_iff hC_ne hC_cl hc).mpr hxC,
      (distSqPenalty_eq_zero_iff hD_ne hD_cl hd).mpr hxD, add_zero]
    exact add_nonneg (distSqPenalty_nonneg hc z) (distSqPenalty_nonneg hd z)

/-- When $C \cap D \neq \emptyset$, zeros of $\partial(c\mathrm{dist}_C^2) +
\partial(d\mathrm{dist}_D^2)$ coincide exactly with $C \cap D$. -/
theorem zeroSet_opAdd_subdifferential_distSqPenalty_eq_inter {C D : Set H}
    (hC_ne : C.Nonempty) (hC_cl : IsClosed C) (hC_conv : Convex ℝ C)
    (hD_ne : D.Nonempty) (hD_cl : IsClosed D) (hD_conv : Convex ℝ D)
    {c d : WithTop ℝ} (hc : (0 : WithTop ℝ) < c) (hd : (0 : WithTop ℝ) < d)
    (hinter : (C ∩ D).Nonempty) :
    MonotoneOperator.zeroSet (MonotoneOperator.opAdd
      (TauCeti.subdifferential (innerₗ H) (distSqPenalty C c))
      (TauCeti.subdifferential (innerₗ H) (distSqPenalty D d))) = C ∩ D := by
  have hf := inGamma0_distSqPenalty hC_ne hC_cl hC_conv hc
  have hg := inGamma0_distSqPenalty hD_ne hD_cl hD_conv hd
  obtain ⟨z, hzC, hzD⟩ := hinter
  ext x
  rw [MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff]
  constructor
  · rintro ⟨u, hu, v, hv, huv⟩
    have hv_eq : v = -u := eq_neg_of_add_eq_zero_right huv
    subst hv_eq
    have hu_le := ((TauCeti.mem_subdifferential_iff (innerₗ H)).mp hu).2.2 z
    have hv_le := ((TauCeti.mem_subdifferential_iff (innerₗ H)).mp hv).2.2 z
    rw [(distSqPenalty_eq_zero_iff hC_ne hC_cl hc).mpr hzC] at hu_le
    rw [(distSqPenalty_eq_zero_iff hD_ne hD_cl hd).mpr hzD] at hv_le
    have hsum : distSqPenalty C c x + distSqPenalty D d x ≤ 0 := by
      have hadd := add_le_add hu_le hv_le
      have hcancel : (innerₗ H (z - x) u : EReal) + (innerₗ H (z - x) (-u) : EReal) = 0 := by
        rw [← EReal.coe_add, innerₗ_apply_apply, innerₗ_apply_apply, inner_neg_right,
          add_neg_cancel, EReal.coe_zero]
      calc distSqPenalty C c x + distSqPenalty D d x
          = distSqPenalty C c x + distSqPenalty D d x + 0 := (add_zero _).symm
        _ = (distSqPenalty C c x + (innerₗ H (z - x) u : EReal)) +
              (distSqPenalty D d x + (innerₗ H (z - x) (-u) : EReal)) := by
            rw [← hcancel]; ac_rfl
        _ ≤ 0 + 0 := hadd
        _ = 0 := zero_add 0
    have hC0 : distSqPenalty C c x ≤ 0 :=
      (le_add_of_nonneg_right (distSqPenalty_nonneg hd x)).trans hsum
    have hD0 : distSqPenalty D d x ≤ 0 :=
      (le_add_of_nonneg_left (distSqPenalty_nonneg hc x)).trans hsum
    exact ⟨(distSqPenalty_eq_zero_iff hC_ne hC_cl hc).mp
        (le_antisymm hC0 (distSqPenalty_nonneg hc x)),
      (distSqPenalty_eq_zero_iff hD_ne hD_cl hd).mp
        (le_antisymm hD0 (distSqPenalty_nonneg hd x))⟩
  · rintro ⟨hxC, hxD⟩
    have hxC_min : IsMinOn (distSqPenalty C c) Set.univ x := isMinOn_univ_iff.mpr fun w ↦ by
      rw [(distSqPenalty_eq_zero_iff hC_ne hC_cl hc).mpr hxC]
      exact distSqPenalty_nonneg hc w
    have hxD_min : IsMinOn (distSqPenalty D d) Set.univ x := isMinOn_univ_iff.mpr fun w ↦ by
      rw [(distSqPenalty_eq_zero_iff hD_ne hD_cl hd).mpr hxD]
      exact distSqPenalty_nonneg hd w
    refine ⟨0, (VariationalAnalysis.zero_mem_subdifferential_iff_isMinOn
        (innerₗ H) hf.isProperPotential).mpr hxC_min,
      0, (VariationalAnalysis.zero_mem_subdifferential_iff_isMinOn
        (innerₗ H) hg.isProperPotential).mpr hxD_min, add_zero 0⟩

/-- The proximal operator of the indicator $\iota_C$ of a nonempty closed convex set $C$ is the
orthogonal projection $\Pi_C$. -/
theorem proximalOp_charIndicator_eq_metricProjection {C : Set H} (hC_ne : C.Nonempty)
    (hC_cl : IsClosed C) (hC_conv : Convex ℝ C) {α : ℝ} (hα : 0 < α) (y : H) :
    VariationalAnalysis.proximalOp (VariationalAnalysis.charIndicator C) ⟨α, hα.le⟩ y =
      Cslib.metricProjection C y := by
  have hind := VariationalAnalysis.inGamma0_charIndicator_iff.mpr ⟨hC_ne, hC_cl, hC_conv⟩
  let τ : ℝ≥0 := ⟨α, hα.le⟩
  change VariationalAnalysis.proximalOp (VariationalAnalysis.charIndicator C) τ y =
    Cslib.metricProjection C y
  symm
  rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hind.isProperPotential
    hind.convex_epigraph hind.lowerSemicontinuous (show (0 : ℝ≥0) < τ from hα),
    VariationalAnalysis.mem_subdifferential_charIndicator_iff]
  refine ⟨Cslib.metricProjection_mem hC_ne hC_cl.isComplete hC_conv y, fun z hz ↦ ?_⟩
  rw [innerₗ_apply_apply, inner_smul_right, real_inner_comm]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hα.le)
    (Cslib.inner_sub_metricProjection_le_zero hC_cl.isComplete hC_conv y hz)

/-- Explicit proximal operator of $c \mathrm{dist}_C^2$ for $c \in (0, +\infty]$ and
$\alpha > 0$:
$$\mathrm{prox}_{\alpha c \mathrm{dist}_C^2} =
\frac{c^{-1}}{c^{-1} + 2\alpha} \mathrm{Id} +
\frac{2\alpha}{c^{-1} + 2\alpha} \Pi_C.$$ -/
theorem proximalOp_distSqPenalty {C : Set H} (hC_ne : C.Nonempty) (hC_cl : IsClosed C)
    (hC_conv : Convex ℝ C) {c : WithTop ℝ} (hc : (0 : WithTop ℝ) < c)
    {α : ℝ} (hα : 0 < α) (y : H) :
    VariationalAnalysis.proximalOp (distSqPenalty C c) ⟨α, hα.le⟩ y =
      (invWeight c / (invWeight c + 2 * α)) • y +
        ((2 * α) / (invWeight c + 2 * α)) • Cslib.metricProjection C y := by
  have hden : 0 < invWeight c + 2 * α := by
    have hnn := invWeight_nonneg hc
    linarith
  cases c with
  | top =>
    simp only [distSqPenalty_top, invWeight_top, zero_div, zero_smul, zero_add,
      div_self (by linarith : (2 * α) ≠ 0), one_smul]
    exact proximalOp_charIndicator_eq_metricProjection hC_ne hC_cl hC_conv hα y
  | coe c₀ =>
    have hc₀ : 0 < c₀ := WithTop.coe_lt_coe.mp hc
    have hpen := inGamma0_distSqPenalty hC_ne hC_cl hC_conv hc
    set py := Cslib.metricProjection C y
    set p : H := (c₀⁻¹ / (c₀⁻¹ + 2 * α)) • y + ((2 * α) / (c₀⁻¹ + 2 * α)) • py
    have hpy_mem : py ∈ C := Cslib.metricProjection_mem hC_ne hC_cl.isComplete hC_conv y
    have hden' : c₀⁻¹ + 2 * α ≠ 0 := by positivity
    have hp_sub_py : p - py = (c₀⁻¹ / (c₀⁻¹ + 2 * α)) • (y - py) := by
      have h1 : (2 * α) / (c₀⁻¹ + 2 * α) - 1 = -(c₀⁻¹ / (c₀⁻¹ + 2 * α)) := by
        field_simp [hden']; ring
      calc p - py
          = (c₀⁻¹ / (c₀⁻¹ + 2 * α)) • y + ((2 * α) / (c₀⁻¹ + 2 * α) - 1) • py := by module
        _ = (c₀⁻¹ / (c₀⁻¹ + 2 * α)) • y - (c₀⁻¹ / (c₀⁻¹ + 2 * α)) • py := by
            rw [h1, neg_smul, sub_eq_add_neg]
        _ = (c₀⁻¹ / (c₀⁻¹ + 2 * α)) • (y - py) := by rw [smul_sub]
    have hy_sub_p : y - p = ((2 * α) / (c₀⁻¹ + 2 * α)) • (y - py) := by
      have h1 : 1 - c₀⁻¹ / (c₀⁻¹ + 2 * α) = (2 * α) / (c₀⁻¹ + 2 * α) := by
        field_simp [hden']; ring
      calc y - p
          = (1 - c₀⁻¹ / (c₀⁻¹ + 2 * α)) • y - ((2 * α) / (c₀⁻¹ + 2 * α)) • py := by module
        _ = ((2 * α) / (c₀⁻¹ + 2 * α)) • (y - py) := by rw [h1, smul_sub]
    have hproj_p : Cslib.metricProjection C p = py := by
      rw [Cslib.metricProjection_eq_iff hC_cl.isComplete hC_conv hpy_mem]
      intro z hz
      rw [hp_sub_py, real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (inv_nonneg.mpr hc₀.le) hden.le)
        (Cslib.inner_sub_metricProjection_le_zero hC_cl.isComplete hC_conv y hz)
    have hgrad : α⁻¹ • (y - p) = (2 * c₀) • (p - py) := by
      rw [hy_sub_p, hp_sub_py, smul_smul, smul_smul]
      congr 1
      field_simp [hα.ne', hc₀.ne', hden']
    let τ : ℝ≥0 := ⟨α, hα.le⟩
    symm
    change p = VariationalAnalysis.proximalOp (distSqPenalty C (c₀ : WithTop ℝ)) τ y
    rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hpen.isProperPotential
      hpen.convex_epigraph hpen.lowerSemicontinuous (show (0 : ℝ≥0) < τ from hα),
      TauCeti.mem_subdifferential_iff]
    refine ⟨hpen.ne_bot p, (by rw [distSqPenalty_coe]; exact EReal.coe_ne_top _), fun z ↦ ?_⟩
    rw [distSqPenalty_coe, distSqPenalty_coe, innerₗ_apply_apply, ← EReal.coe_add,
      EReal.coe_le_coe_iff, real_inner_comm]
    set pz := Cslib.metricProjection C z
    have hpz_mem : pz ∈ C := Cslib.metricProjection_mem hC_ne hC_cl.isComplete hC_conv z
    have hdist_p : Metric.infDist p C = ‖p - py‖ := by
      rw [infDist_eq_norm_sub_metricProjection hC_ne hC_cl hC_conv p, hproj_p]
    have hdist_z : Metric.infDist z C = ‖z - pz‖ :=
      infDist_eq_norm_sub_metricProjection hC_ne hC_cl hC_conv z
    have hin_pz : ⟪p - py, pz - py⟫_ℝ ≤ 0 := by
      have h0 := Cslib.inner_sub_metricProjection_le_zero hC_cl.isComplete hC_conv p hpz_mem
      simpa only [hproj_p] using h0
    have hsplit : z - p = (z - pz) + (pz - py) - (p - py) := by abel
    have hcs : ⟪p - py, z - pz⟫_ℝ ≤ ‖p - py‖ * ‖z - pz‖ := real_inner_le_norm _ _
    have hin_bound : ⟪(τ : ℝ)⁻¹ • (y - p), z - p⟫_ℝ ≤
        2 * c₀ * ‖p - py‖ * ‖z - pz‖ - 2 * c₀ * ‖p - py‖ ^ 2 := by
      change ⟪α⁻¹ • (y - p), z - p⟫_ℝ ≤ _
      rw [hgrad, real_inner_smul_left, hsplit, inner_sub_right, inner_add_right,
        real_inner_self_eq_norm_sq]
      nlinarith
    have hsq_gap : 0 ≤ c₀ * (‖z - pz‖ - ‖p - py‖) ^ 2 := by positivity
    rw [hdist_p, hdist_z]
    nlinarith

/-- Relaxed resolvent formula for $\partial(c\mathrm{dist}_C^2)$:
$$R_{\alpha c\mathrm{dist}_C^2}^{\alpha, \beta} = R_C^{\mu} \quad\text{where}\quad
\mu = \frac{2(\alpha + \beta)}{c^{-1} + 2\alpha}.$$ -/
theorem relaxedResolvent_subdifferential_distSqPenalty {C : Set H} (hC_ne : C.Nonempty)
    (hC_cl : IsClosed C) (hC_conv : Convex ℝ C) {c : WithTop ℝ} (hc : (0 : WithTop ℝ) < c)
    {α β : ℝ} (hα : 0 < α) (y : H) :
    relaxedResolvent (TauCeti.subdifferential (innerₗ H) (distSqPenalty C c)) α β y =
      setRelaxedProj C (2 * (α + β) / (invWeight c + 2 * α)) y := by
  have hpen := inGamma0_distSqPenalty hC_ne hC_cl hC_conv hc
  have hden : invWeight c + 2 * α ≠ 0 := by linarith [invWeight_nonneg hc]
  rw [relaxedResolvent_apply, resolvent_subdifferential_eq_proximalOp_of_inGamma0 hpen hα,
    proximalOp_distSqPenalty hC_ne hC_cl hC_conv hc hα y, setRelaxedProj_apply]
  have hc1 : (1 + β / α) * (invWeight c / (invWeight c + 2 * α)) - β / α =
      1 - 2 * (α + β) / (invWeight c + 2 * α) := by
    apply mul_right_cancel₀ hden
    rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hden, sub_mul, one_mul, div_mul_cancel₀ _ hden]
    field_simp [hα.ne']
    ring
  have hc2 : (1 + β / α) * ((2 * α) / (invWeight c + 2 * α)) =
      2 * (α + β) / (invWeight c + 2 * α) := by
    have h1ba : (1 + β / α) * (2 * α) = 2 * (α + β) := by field_simp [hα.ne']
    rw [mul_div_assoc', h1ba]
  calc (1 + β / α) • ((invWeight c / (invWeight c + 2 * α)) • y +
          ((2 * α) / (invWeight c + 2 * α)) • Cslib.metricProjection C y) - (β / α) • y
      = ((1 + β / α) * (invWeight c / (invWeight c + 2 * α)) - β / α) • y +
          ((1 + β / α) * ((2 * α) / (invWeight c + 2 * α))) • Cslib.metricProjection C y := by
        module
    _ = (1 - 2 * (α + β) / (invWeight c + 2 * α)) • y +
          (2 * (α + β) / (invWeight c + 2 * α)) • Cslib.metricProjection C y := by
        rw [hc1, hc2]

/-- Any relaxed-projection weight $\mu \in (0, 1 + \beta/\alpha]$ is realized by
$\frac{2(\alpha + \beta)}{c^{-1} + 2\alpha}$ for an explicit $c \in (0, +\infty]$. -/
theorem exists_distSqPenalty_weight_eq {α β μ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1 + β / α) :
    ∃ c : WithTop ℝ, (0 : WithTop ℝ) < c ∧ 2 * (α + β) / (invWeight c + 2 * α) = μ := by
  rcases eq_or_lt_of_le hμ1 with rfl | hlt
  · refine ⟨⊤, WithTop.coe_lt_top 0, ?_⟩
    rw [invWeight_top, zero_add]
    field_simp [hα.ne']
  · have hden_pos : 0 < 2 * (α + β) - 2 * α * μ := by
      have hmul : 2 * α * μ < 2 * α * (1 + β / α) := mul_lt_mul_of_pos_left hlt (by linarith)
      have hrhs : 2 * α * (1 + β / α) = 2 * (α + β) := by field_simp [hα.ne']
      linarith
    let c₀ : ℝ := μ / (2 * (α + β) - 2 * α * μ)
    have hc₀ : 0 < c₀ := div_pos hμ0 hden_pos
    refine ⟨(c₀ : WithTop ℝ), WithTop.coe_lt_coe.mpr hc₀, ?_⟩
    rw [invWeight_coe]
    dsimp only [c₀]
    have hden' : (2 * (α + β) - 2 * α * μ) ≠ 0 := hden_pos.ne'
    have h_inv_add : (μ / (2 * (α + β) - 2 * α * μ))⁻¹ + 2 * α =
        2 * (α + β) / μ := by
      field_simp [hμ0.ne', hden']
      ring
    rw [h_inv_add]
    field_simp [hμ0.ne', (add_pos hα hβ).ne']

end HilbertGap

/-! ### Section 6.4: Algorithm 6 — Extended Generalized Alternating Projections -/

section Algorithm6

/-- One iteration step of Extended Generalized Alternating Projections (Algorithm 6):
$$z^+ = (1 - \lambda) z + \lambda R_D^{\mu_2} R_C^{\mu_1} z.$$ -/
@[expose] noncomputable def gapStep {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C D : Set H) (μ₁ μ₂ lam : ℝ) (z : H) : H :=
  (1 - lam) • z + lam • setRelaxedProj D μ₂ (setRelaxedProj C μ₁ z)

/-- Definitional unfolding of `gapStep`. -/
theorem gapStep_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (C D : Set H)
    (μ₁ μ₂ lam : ℝ) (z : H) :
    gapStep C D μ₁ μ₂ lam z = (1 - lam) • z + lam • setRelaxedProj D μ₂ (setRelaxedProj C μ₁ z) :=
  rfl

/-- Sequence $(z^k)_{k \in \mathbb{N}}$ generated by Extended Generalized Alternating Projections
(Algorithm 6) from initial point $z^0$. -/
@[expose] noncomputable def gapSeq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C D : Set H) (μ₁ μ₂ lam : ℝ) (z₀ : H) (k : ℕ) : H :=
  (gapStep C D μ₁ μ₂ lam)^[k] z₀

/-- Definitional unfolding of `gapSeq`. -/
theorem gapSeq_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (C D : Set H)
    (μ₁ μ₂ lam : ℝ) (z₀ : H) (k : ℕ) :
    gapSeq C D μ₁ μ₂ lam z₀ k = (gapStep C D μ₁ μ₂ lam)^[k] z₀ := rfl

/-- Initial iterate of `gapSeq` at $k = 0$. -/
@[simp] theorem gapSeq_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C D : Set H) (μ₁ μ₂ lam : ℝ) (z₀ : H) : gapSeq C D μ₁ μ₂ lam z₀ 0 = z₀ := rfl

/-- Recurrence relation for `gapSeq`. -/
@[simp] theorem gapSeq_succ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C D : Set H) (μ₁ μ₂ lam : ℝ) (z₀ : H) (k : ℕ) :
    gapSeq C D μ₁ μ₂ lam z₀ (k + 1) = gapStep C D μ₁ μ₂ lam (gapSeq C D μ₁ μ₂ lam z₀ k) :=
  Function.iterate_succ_apply' (gapStep C D μ₁ μ₂ lam) k z₀

/-- Canonical penalty weight $c \in (0, +\infty]$ realizing $\mu_1 \in (0, 1 + \gamma]$ at
$(\alpha, \beta) = (1, \gamma)$. -/
@[expose] noncomputable def gapPenaltyWeight₁ (γ μ₁ : ℝ) : WithTop ℝ :=
  if μ₁ = 1 + γ then ⊤ else ((μ₁ / (2 * (1 + γ - μ₁)) : ℝ) : WithTop ℝ)

/-- Canonical penalty weight $d \in (0, +\infty]$ realizing $\mu_2 \in (0, 1 + \gamma^{-1}]$ at
$(\alpha, \beta) = (1, \gamma)$. -/
@[expose] noncomputable def gapPenaltyWeight₂ (γ μ₂ : ℝ) : WithTop ℝ :=
  if μ₂ = 1 + γ⁻¹ then ⊤ else ((μ₂ / (2 * (1 + γ - γ * μ₂)) : ℝ) : WithTop ℝ)

/-- Positivity of `gapPenaltyWeight₁ γ μ₁` for $\gamma > 0$ and $\mu_1 \in (0, 1 + \gamma]$. -/
theorem gapPenaltyWeight₁_pos {γ μ₁ : ℝ} (_hγ : 0 < γ) (hμ₁ : μ₁ ∈ Set.Ioc 0 (1 + γ)) :
    (0 : WithTop ℝ) < gapPenaltyWeight₁ γ μ₁ := by
  by_cases htop : μ₁ = 1 + γ
  · simp [gapPenaltyWeight₁, htop]
  · rw [gapPenaltyWeight₁, ite_eq_right_iff.mpr (fun h ↦ (htop h).elim)]
    exact WithTop.coe_lt_coe.mpr (div_pos hμ₁.1 (by linarith [lt_of_le_of_ne hμ₁.2 htop]))

/-- Positivity of `gapPenaltyWeight₂ γ μ₂` for $\gamma > 0$ and $\mu_2 \in (0, 1 + \gamma^{-1}]$. -/
theorem gapPenaltyWeight₂_pos {γ μ₂ : ℝ} (hγ : 0 < γ) (hμ₂ : μ₂ ∈ Set.Ioc 0 (1 + γ⁻¹)) :
    (0 : WithTop ℝ) < gapPenaltyWeight₂ γ μ₂ := by
  by_cases htop : μ₂ = 1 + γ⁻¹
  · simp [gapPenaltyWeight₂, htop]
  · rw [gapPenaltyWeight₂, ite_eq_right_iff.mpr (fun h ↦ (htop h).elim)]
    have hlt : μ₂ < 1 + γ⁻¹ := lt_of_le_of_ne hμ₂.2 htop
    have hmul : γ * μ₂ < γ * (1 + γ⁻¹) := mul_lt_mul_of_pos_left hlt hγ
    have hrhs : γ * (1 + γ⁻¹) = 1 + γ := by field_simp [hγ.ne']; ring
    exact WithTop.coe_lt_coe.mpr (div_pos hμ₂.1 (by linarith))

/-- Weight recovery $\frac{2(1 + \gamma)}{\mathrm{invWeight}(c) + 2} = \mu_1$. -/
theorem gapPenaltyWeight₁_spec {γ μ₁ : ℝ} (hγ : 0 < γ) (hμ₁ : μ₁ ∈ Set.Ioc 0 (1 + γ)) :
    2 * (1 + γ) / (invWeight (gapPenaltyWeight₁ γ μ₁) + 2 * 1) = μ₁ := by
  by_cases htop : μ₁ = 1 + γ
  · simp [gapPenaltyWeight₁, htop]
  · rw [gapPenaltyWeight₁, ite_eq_right_iff.mpr (fun h ↦ (htop h).elim), invWeight_coe]
    have hsub : 1 + γ - μ₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm htop)
    have h1g : (1 : ℝ) + γ ≠ 0 := (by linarith : 0 < 1 + γ).ne'
    field_simp [hμ₁.1.ne', hsub, h1g]
    ring

/-- Weight recovery $\frac{2(\gamma + 1)}{\mathrm{invWeight}(d) + 2\gamma} = \mu_2$. -/
theorem gapPenaltyWeight₂_spec {γ μ₂ : ℝ} (hγ : 0 < γ) (hμ₂ : μ₂ ∈ Set.Ioc 0 (1 + γ⁻¹)) :
    2 * (γ + 1) / (invWeight (gapPenaltyWeight₂ γ μ₂) + 2 * γ) = μ₂ := by
  by_cases htop : μ₂ = 1 + γ⁻¹
  · rw [gapPenaltyWeight₂, ite_eq_left_iff.mpr (fun h ↦ (h htop).elim), invWeight_top, zero_add,
      htop]
    field_simp [hγ.ne']
  · rw [gapPenaltyWeight₂, ite_eq_right_iff.mpr (fun h ↦ (htop h).elim), invWeight_coe]
    have hsub : 1 + γ - γ * μ₂ ≠ 0 := by
      intro heq
      apply htop
      field_simp [hγ.ne']
      linarith
    have h1g : γ + 1 ≠ 0 := (by linarith : 0 < γ + 1).ne'
    have h1g' : 1 + γ ≠ 0 := (by linarith : 0 < 1 + γ).ne'
    field_simp [hγ.ne', hμ₂.1.ne', hsub, h1g, h1g']
    ring

/-- Equivalence between the Algorithm 6 parameter condition
`lam < min (2 / (1 + γ)) (2 / (1 + γ⁻¹))` and `(1, γ, lam * (1 + γ) / γ) ∈ S1 ∪ S2`. -/
theorem extendedGAP_param_mem_union_iff {γ lam : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) :
    ((1 : ℝ), γ, lam * (1 + γ) / γ) ∈ paramRegionS1 ∪ paramRegionS2 ↔
      lam < min (2 / (1 + γ)) (2 / (1 + γ⁻¹)) := by
  rw [mem_paramRegionS1_union_paramRegionS2_iff, lt_min_iff, lt_min_iff]
  have h1g : 0 < 1 + γ := by linarith
  have h1gi : 0 < 1 + γ⁻¹ := add_pos zero_lt_one (inv_pos.mpr hγ)
  have hθ_pos : 0 < lam * (1 + γ) / γ := div_pos (mul_pos hlam h1g) hγ
  have h1 : lam * (1 + γ) / γ < 2 ↔ lam < 2 / (1 + γ⁻¹) := by
    have heq : (1 + γ) / γ = 1 + γ⁻¹ := by field_simp [hγ.ne']; ring
    rw [mul_div_assoc, heq, ← lt_div_iff₀ h1gi]
  have h2 : lam * (1 + γ) / γ < 2 * (1 / γ) ↔ lam < 2 / (1 + γ) := by
    have heq : 2 * (1 / γ) / ((1 + γ) / γ) = 2 / (1 + γ) := by field_simp [hγ.ne']
    rw [mul_div_assoc, ← lt_div_iff₀ (div_pos h1g hγ), heq]
  simp only [zero_lt_one, hγ, hθ_pos, true_and]
  exact ⟨fun ⟨ha, hb⟩ ↦ ⟨h2.mp hb, h1.mp ha⟩, fun ⟨ha, hb⟩ ↦ ⟨h1.mpr hb, h2.mpr ha⟩⟩

section HilbertGapEquivalenceAndConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Exact single-step identity between Algorithm 6 (`gapStep`) and Extended Douglas–Rachford
(`extendedDROp`) applied to `∂(distSqPenalty C c)` and `∂(distSqPenalty D d)`. -/
theorem gapStep_eq_extendedDROp {C D : Set H} (hC_ne : C.Nonempty) (hC_cl : IsClosed C)
    (hC_conv : Convex ℝ C) (hD_ne : D.Nonempty) (hD_cl : IsClosed D) (hD_conv : Convex ℝ D)
    {γ μ₁ μ₂ : ℝ} (hγ : 0 < γ) (hμ₁ : μ₁ ∈ Set.Ioc 0 (1 + γ))
    (hμ₂ : μ₂ ∈ Set.Ioc 0 (1 + γ⁻¹)) (lam : ℝ) :
    let A := TauCeti.subdifferential (innerₗ H) (distSqPenalty C (gapPenaltyWeight₁ γ μ₁))
    let B := TauCeti.subdifferential (innerₗ H) (distSqPenalty D (gapPenaltyWeight₂ γ μ₂))
    gapStep C D μ₁ μ₂ lam = extendedDROp A B 1 γ (lam * (1 + γ) / γ) := by
  intro A B
  have hc := gapPenaltyWeight₁_pos hγ hμ₁
  have hd := gapPenaltyWeight₂_pos hγ hμ₂
  funext z
  rw [extendedDROp_eq_algCompositionOp A B one_ne_zero hγ.ne' (by linarith : (1 + γ) ≠ 0),
    algCompositionOp_apply]
  have hw : (lam * (1 + γ) / γ) * γ / (1 + γ) = lam := by
    field_simp [hγ.ne', (by linarith : (1 + γ) ≠ 0)]
  have hRA : relaxedResolvent A 1 γ z = setRelaxedProj C μ₁ z := by
    rw [relaxedResolvent_subdifferential_distSqPenalty hC_ne hC_cl hC_conv hc zero_lt_one z,
      gapPenaltyWeight₁_spec hγ hμ₁]
  have hRB : relaxedResolvent B γ 1 (setRelaxedProj C μ₁ z) =
      setRelaxedProj D μ₂ (setRelaxedProj C μ₁ z) := by
    rw [relaxedResolvent_subdifferential_distSqPenalty hD_ne hD_cl hD_conv hd hγ
        (setRelaxedProj C μ₁ z),
      gapPenaltyWeight₂_spec hγ hμ₂]
  rw [hw, hRA, hRB, gapStep_def]

/-- Exact iterate identity between Algorithm 6 (`gapSeq`) and Extended Douglas–Rachford
(`edrZSeq`) applied to `∂(distSqPenalty C c)` and `∂(distSqPenalty D d)`. -/
theorem gapSeq_eq_edrZSeq {C D : Set H} (hC_ne : C.Nonempty) (hC_cl : IsClosed C)
    (hC_conv : Convex ℝ C) (hD_ne : D.Nonempty) (hD_cl : IsClosed D) (hD_conv : Convex ℝ D)
    {γ μ₁ μ₂ : ℝ} (hγ : 0 < γ) (hμ₁ : μ₁ ∈ Set.Ioc 0 (1 + γ))
    (hμ₂ : μ₂ ∈ Set.Ioc 0 (1 + γ⁻¹)) (lam : ℝ) (z₀ : H) (k : ℕ) :
    let A := TauCeti.subdifferential (innerₗ H) (distSqPenalty C (gapPenaltyWeight₁ γ μ₁))
    let B := TauCeti.subdifferential (innerₗ H) (distSqPenalty D (gapPenaltyWeight₂ γ μ₂))
    gapSeq C D μ₁ μ₂ lam z₀ k = edrZSeq A B z₀ 1 γ (lam * (1 + γ) / γ) k := by
  intro A B
  rw [gapSeq_def, edrZSeq_def]
  have hstep : gapStep C D μ₁ μ₂ lam = edrStep A B 1 γ (lam * (1 + γ) / γ) := by
    rw [gapStep_eq_extendedDROp hC_ne hC_cl hC_conv hD_ne hD_cl hD_conv hγ hμ₁ hμ₂ lam]
    rfl
  rw [hstep]

private lemma metricProjection_proximalOp_distSqPenalty {C : Set H} (hC_ne : C.Nonempty)
    (hC_cl : IsClosed C) (hC_conv : Convex ℝ C) {c : WithTop ℝ} (hc : (0 : WithTop ℝ) < c)
    {α : ℝ} (hα : 0 < α) (y : H) :
    Cslib.metricProjection C
        (VariationalAnalysis.proximalOp (distSqPenalty C c) ⟨α, hα.le⟩ y) =
      Cslib.metricProjection C y := by
  rw [proximalOp_distSqPenalty hC_ne hC_cl hC_conv hc hα y]
  set py := Cslib.metricProjection C y
  have hpy : py ∈ C := Cslib.metricProjection_mem hC_ne hC_cl.isComplete hC_conv y
  rw [Cslib.metricProjection_eq_iff hC_cl.isComplete hC_conv hpy]
  intro z hz
  have hden : 0 < invWeight c + 2 * α := by linarith [invWeight_nonneg hc]
  have h1 : invWeight c / (invWeight c + 2 * α) + (2 * α) / (invWeight c + 2 * α) = 1 := by
    field_simp [hden.ne']
  have hdiff : (invWeight c / (invWeight c + 2 * α)) • y +
      ((2 * α) / (invWeight c + 2 * α)) • py - py =
      (invWeight c / (invWeight c + 2 * α)) • (y - py) := by
    calc (invWeight c / (invWeight c + 2 * α)) • y +
          ((2 * α) / (invWeight c + 2 * α)) • py - py
        = (invWeight c / (invWeight c + 2 * α)) • y +
            ((2 * α) / (invWeight c + 2 * α) - 1) • py := by module
      _ = (invWeight c / (invWeight c + 2 * α)) • (y - py) := by
          rw [show (2 * α) / (invWeight c + 2 * α) - 1 =
              -(invWeight c / (invWeight c + 2 * α)) by linarith]; module
  rw [hdiff, real_inner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (invWeight_nonneg hc) hden.le)
    (Cslib.inner_sub_metricProjection_le_zero hC_cl.isComplete hC_conv y hz)

/-- **Weak convergence of Extended Generalized Alternating Projections (Algorithm 6)**:
for nonempty closed convex sets $C, D \subseteq H$ with $C \cap D \neq \emptyset$, $\gamma > 0$,
$\mu_1 \in (0, 1 + \gamma]$, $\mu_2 \in (0, 1 + \gamma^{-1}]$, and
$\lambda \in (0, \min\{2/(1 + \gamma), 2/(1 + \gamma^{-1})\})$, the sequence $z^k$ converges weakly
to a fixed point $z^\star$ of Algorithm 6, and the shadow projections $\Pi_C(z^k)$ and
$\Pi_D(R_C^{\mu_1}(z^k))$ converge weakly to $x^\star = \Pi_C(z^\star) \in C \cap D$. -/
theorem extendedGAP_convergence {C D : Set H} (hC_ne : C.Nonempty) (hC_cl : IsClosed C)
    (hC_conv : Convex ℝ C) (hD_ne : D.Nonempty) (hD_cl : IsClosed D) (hD_conv : Convex ℝ D)
    (hinter : (C ∩ D).Nonempty) {γ μ₁ μ₂ lam : ℝ} (hγ : 0 < γ)
    (hμ₁ : μ₁ ∈ Set.Ioc 0 (1 + γ)) (hμ₂ : μ₂ ∈ Set.Ioc 0 (1 + γ⁻¹))
    (hlam : lam ∈ Set.Ioo 0 (min (2 / (1 + γ)) (2 / (1 + γ⁻¹)))) (z₀ : H) :
    ∃ xStar ∈ C ∩ D, ∃ zStar : H,
      zStar ∈ Function.fixedPoints (gapStep C D μ₁ μ₂ lam) ∧
      Cslib.metricProjection C zStar = xStar ∧
      Cslib.metricProjection D (setRelaxedProj C μ₁ zStar) = xStar ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (gapSeq C D μ₁ μ₂ lam z₀ k)) atTop
        (𝓝 (toWeakSpace ℝ H zStar)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (Cslib.metricProjection C (gapSeq C D μ₁ μ₂ lam z₀ k)))
        atTop (𝓝 (toWeakSpace ℝ H xStar)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H
          (Cslib.metricProjection D (setRelaxedProj C μ₁ (gapSeq C D μ₁ μ₂ lam z₀ k))))
        atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  let c := gapPenaltyWeight₁ γ μ₁
  let d := gapPenaltyWeight₂ γ μ₂
  have hc := gapPenaltyWeight₁_pos hγ hμ₁
  have hd := gapPenaltyWeight₂_pos hγ hμ₂
  have hf := inGamma0_distSqPenalty hC_ne hC_cl hC_conv hc
  have hg := inGamma0_distSqPenalty hD_ne hD_cl hD_conv hd
  let A := TauCeti.subdifferential (innerₗ H) (distSqPenalty C c)
  let B := TauCeti.subdifferential (innerₗ H) (distSqPenalty D d)
  let θ : ℝ := lam * (1 + γ) / γ
  have hU : ((1 : ℝ), γ, θ) ∈ paramRegionS1 ∪ paramRegionS2 :=
    (extendedGAP_param_mem_union_iff hγ hlam.1).mpr hlam.2
  have hzer : (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A B)).Nonempty := by
    rw [zeroSet_opAdd_subdifferential_distSqPenalty_eq_inter hC_ne hC_cl hC_conv hD_ne hD_cl hD_conv
      hc hd hinter]
    exact hinter
  have hconv : ((1 : ℝ), γ, θ) ∈
      uncondConvRegion (subdifferentialOpSet H ×ˢ maximalMonotoneSet H) :=
    mem_uncondConvRegion_iff.mpr
      (convergesUnconditionally_subdifferential_maximalMonotone_of_mem_union (H := H) hU)
  rcases uncondConvRegion_anti
      (Set.prod_mono Subset.rfl (subdifferentialOpSet_subset_maximalMonotoneSet H)) hconv with
    ⟨-, -, -, huncond⟩
  obtain ⟨xStar, zStar, hfix, hweak⟩ := huncond z₀ A B
    ⟨⟨distSqPenalty C c, hf, rfl⟩, ⟨distSqPenalty D d, hg, rfl⟩⟩ hzer
  rw [tendstoWeakTriple_iff] at hweak
  obtain ⟨hx1_w, hx2_w, hz_w⟩ := hweak
  dsimp only [edrTripleSeq_def] at hx1_w hx2_w hz_w
  have hxStar_mem : xStar ∈ C ∩ D := by
    rw [← zeroSet_opAdd_subdifferential_distSqPenalty_eq_inter hC_ne hC_cl hC_conv hD_ne hD_cl
      hD_conv hc hd hinter, mem_zeroSet_opAdd_iff_exists_mem_extendedDRFix
      (isMaximalMonotone_subdifferential_of_inGamma0 hf)
      (isMaximalMonotone_subdifferential_of_inGamma0 hg) zero_lt_one hγ xStar]
    exact ⟨zStar, hfix⟩
  have hzStar_fix : zStar ∈ Function.fixedPoints (gapStep C D μ₁ μ₂ lam) := by
    rw [gapStep_eq_extendedDROp hC_ne hC_cl hC_conv hD_ne hD_cl hD_conv hγ hμ₁ hμ₂ lam]
    exact isFixedPt_edrStep_of_mem_extendedDRFix hfix
  have hseq_eq : ∀ k, gapSeq C D μ₁ μ₂ lam z₀ k = edrZSeq A B z₀ 1 γ θ k :=
    gapSeq_eq_edrZSeq hC_ne hC_cl hC_conv hD_ne hD_cl hD_conv hγ hμ₁ hμ₂ lam z₀
  have hz_gap_w : Tendsto (fun k ↦ toWeakSpace ℝ H (gapSeq C D μ₁ μ₂ lam z₀ k)) atTop
      (𝓝 (toWeakSpace ℝ H zStar)) := by
    simpa only [hseq_eq] using hz_w
  have hC_proj_xStar : Cslib.metricProjection C xStar = xStar :=
    Cslib.metricProjection_eq_self hC_cl.isComplete hC_conv hxStar_mem.1
  have hD_proj_xStar : Cslib.metricProjection D xStar = xStar :=
    Cslib.metricProjection_eq_self hD_cl.isComplete hD_conv hxStar_mem.2
  have hx1_star : xStar =
      VariationalAnalysis.proximalOp (distSqPenalty C c) ⟨1, zero_le_one⟩ zStar := by
    have h1 := (mem_extendedDRFix_iff.mp hfix).2.1
    dsimp only at h1
    rwa [resolvent_subdifferential_eq_proximalOp_of_inGamma0 hf zero_lt_one] at h1
  have hprojC_zStar : Cslib.metricProjection C zStar = xStar := by
    rw [← hC_proj_xStar, hx1_star,
      metricProjection_proximalOp_distSqPenalty hC_ne hC_cl hC_conv hc zero_lt_one zStar]
  have hR1_zStar : setRelaxedProj C μ₁ zStar = (1 + γ) • xStar - γ • zStar := by
    rw [← gapPenaltyWeight₁_spec hγ hμ₁,
      ← relaxedResolvent_subdifferential_distSqPenalty hC_ne hC_cl hC_conv hc zero_lt_one zStar,
      relaxedResolvent_apply, div_one, resolvent_subdifferential_eq_proximalOp_of_inGamma0 hf
        zero_lt_one, ← hx1_star]
  have hx2_star : xStar = VariationalAnalysis.proximalOp (distSqPenalty D d) ⟨γ, hγ.le⟩
      (setRelaxedProj C μ₁ zStar) := by
    have h2 := (mem_extendedDRFix_iff.mp hfix).2.2
    dsimp only at h2
    rw [div_one, ← hR1_zStar,
      resolvent_subdifferential_eq_proximalOp_of_inGamma0 hg hγ] at h2
    exact h2
  have hprojD_zStar : Cslib.metricProjection D (setRelaxedProj C μ₁ zStar) = xStar := by
    calc Cslib.metricProjection D (setRelaxedProj C μ₁ zStar)
        = Cslib.metricProjection D (VariationalAnalysis.proximalOp (distSqPenalty D d) ⟨γ, hγ.le⟩
            (setRelaxedProj C μ₁ zStar)) :=
          (metricProjection_proximalOp_distSqPenalty hD_ne hD_cl hD_conv hd hγ _).symm
      _ = Cslib.metricProjection D xStar := by rw [← hx2_star]
      _ = xStar := hD_proj_xStar
  -- Express `Π_C(z^k)` linearly in terms of `x1^k` and `z^k`
  have hw1_pos : (2 : ℝ) / (invWeight c + 2 * 1) ≠ 0 := by
    have hnn := invWeight_nonneg hc
    positivity
  let t₁ : ℝ := 2 / (invWeight c + 2 * 1)
  have hprojC_expr : ∀ y : H, Cslib.metricProjection C y =
      t₁⁻¹ • (edrX1 A 1 y - (1 - t₁) • y) := fun y ↦ by
    have hprox : edrX1 A 1 y = (1 - t₁) • y + t₁ • Cslib.metricProjection C y := by
      rw [edrX1_def, resolvent_subdifferential_eq_proximalOp_of_inGamma0 hf zero_lt_one,
        proximalOp_distSqPenalty hC_ne hC_cl hC_conv hc zero_lt_one y]
      have hsum : invWeight c / (invWeight c + 2 * 1) = 1 - t₁ := by
        dsimp only [t₁]
        have hden : invWeight c + 2 ≠ 0 := by linarith [invWeight_nonneg hc]
        rw [eq_sub_iff_add_eq, ← add_div, mul_one, div_self hden]
      rw [hsum]
      dsimp only [t₁]
      rw [mul_one]
    rw [hprox, add_sub_cancel_left, inv_smul_smul₀ hw1_pos]
  have hprojC_w : Tendsto (fun k ↦ toWeakSpace ℝ H
      (Cslib.metricProjection C (gapSeq C D μ₁ μ₂ lam z₀ k)))
      atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hx1_w hz_w ⊢
    intro φ
    have hcomb := ((hx1_w φ).sub ((hz_w φ).const_mul (1 - t₁))).const_mul t₁⁻¹
    have hfun : ∀ k, t₁⁻¹ * (φ (edrX1Seq A B z₀ 1 γ θ k) -
          (1 - t₁) * φ (edrZSeq A B z₀ 1 γ θ k)) =
        φ (Cslib.metricProjection C (gapSeq C D μ₁ μ₂ lam z₀ k)) := fun k ↦ by
      rw [hseq_eq k, hprojC_expr, map_smul, map_sub, map_smul, smul_eq_mul, smul_eq_mul,
        edrX1Seq_def]
    have hlim : t₁⁻¹ * (φ xStar - (1 - t₁) * φ zStar) = φ xStar := by
      have hx1' : edrX1 A 1 zStar = xStar := by
        rw [edrX1_def, resolvent_subdifferential_eq_proximalOp_of_inGamma0 hf zero_lt_one]
        exact hx1_star.symm
      have hrel : Cslib.metricProjection C zStar = t₁⁻¹ • (xStar - (1 - t₁) • zStar) := by
        rw [hprojC_expr zStar, hx1']
      have hφ := congrArg φ hrel
      rw [hprojC_zStar, map_smul, map_sub, map_smul, smul_eq_mul, smul_eq_mul] at hφ
      exact hφ.symm
    exact hlim ▸ hcomb.congr hfun
  -- Express `Π_D(R_C^{μ₁}(z^k))` linearly in terms of `x2^k` and `R_C^{μ₁}(z^k)`
  have hR1_expr : ∀ k, setRelaxedProj C μ₁ (gapSeq C D μ₁ μ₂ lam z₀ k) =
      (1 + γ) • edrX1Seq A B z₀ 1 γ θ k - γ • edrZSeq A B z₀ 1 γ θ k := fun k ↦ by
    rw [hseq_eq k, ← gapPenaltyWeight₁_spec hγ hμ₁,
      ← relaxedResolvent_subdifferential_distSqPenalty hC_ne hC_cl hC_conv hc zero_lt_one,
      relaxedResolvent_apply, div_one, edrX1Seq_def, edrX1_def]
  have hR1_w : Tendsto (fun k ↦ toWeakSpace ℝ H
      (setRelaxedProj C μ₁ (gapSeq C D μ₁ μ₂ lam z₀ k)))
      atTop (𝓝 (toWeakSpace ℝ H (setRelaxedProj C μ₁ zStar))) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hx1_w hz_w ⊢
    intro φ
    have hcomb := ((hx1_w φ).const_mul (1 + γ)).sub ((hz_w φ).const_mul γ)
    have hfun : ∀ k, (1 + γ) * φ (edrX1Seq A B z₀ 1 γ θ k) -
          γ * φ (edrZSeq A B z₀ 1 γ θ k) =
        φ (setRelaxedProj C μ₁ (gapSeq C D μ₁ μ₂ lam z₀ k)) := fun k ↦ by
      rw [hR1_expr k, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hlim : (1 + γ) * φ xStar - γ * φ zStar = φ (setRelaxedProj C μ₁ zStar) := by
      rw [hR1_zStar, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact hlim ▸ hcomb.congr hfun
  let t₂ : ℝ := (2 * γ) / (invWeight d + 2 * γ)
  have hw2_pos : t₂ ≠ 0 := by
    dsimp only [t₂]
    have hnn := invWeight_nonneg hd
    positivity
  have hprojD_expr : ∀ y : H, Cslib.metricProjection D y =
      t₂⁻¹ • (VariationalAnalysis.proximalOp (distSqPenalty D d) ⟨γ, hγ.le⟩ y - (1 - t₂) • y) :=
    fun y ↦ by
      have hprox : VariationalAnalysis.proximalOp (distSqPenalty D d) ⟨γ, hγ.le⟩ y =
          (1 - t₂) • y + t₂ • Cslib.metricProjection D y := by
        rw [proximalOp_distSqPenalty hD_ne hD_cl hD_conv hd hγ y]
        have hsum : invWeight d / (invWeight d + 2 * γ) = 1 - t₂ := by
          dsimp only [t₂]
          have hden : invWeight d + 2 * γ ≠ 0 := by linarith [invWeight_nonneg hd]
          rw [eq_sub_iff_add_eq, ← add_div, div_self hden]
        rw [hsum]
      rw [hprox, add_sub_cancel_left, inv_smul_smul₀ hw2_pos]
  have hprox2_eq : ∀ k,
      VariationalAnalysis.proximalOp (distSqPenalty D d) ⟨γ, hγ.le⟩
        (setRelaxedProj C μ₁ (gapSeq C D μ₁ μ₂ lam z₀ k)) = edrX2Seq A B z₀ 1 γ θ k := fun k ↦ by
    rw [edrX2Seq_def, edrX2_def, div_one, ← edrX1Seq_def, ← hR1_expr k,
      resolvent_subdifferential_eq_proximalOp_of_inGamma0 hg hγ]
  have hprojD_w : Tendsto (fun k ↦ toWeakSpace ℝ H
      (Cslib.metricProjection D (setRelaxedProj C μ₁ (gapSeq C D μ₁ μ₂ lam z₀ k))))
      atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hx2_w hR1_w ⊢
    intro φ
    have hcomb := ((hx2_w φ).sub ((hR1_w φ).const_mul (1 - t₂))).const_mul t₂⁻¹
    have hfun : ∀ k, t₂⁻¹ * (φ (edrX2Seq A B z₀ 1 γ θ k) -
          (1 - t₂) * φ (setRelaxedProj C μ₁ (gapSeq C D μ₁ μ₂ lam z₀ k))) =
        φ (Cslib.metricProjection D (setRelaxedProj C μ₁ (gapSeq C D μ₁ μ₂ lam z₀ k))) :=
      fun k ↦ by
        rw [hprojD_expr (setRelaxedProj C μ₁ (gapSeq C D μ₁ μ₂ lam z₀ k)), hprox2_eq k,
          map_smul, map_sub, map_smul, smul_eq_mul, smul_eq_mul]
    have hlim : t₂⁻¹ * (φ xStar - (1 - t₂) * φ (setRelaxedProj C μ₁ zStar)) = φ xStar := by
      have hrel : Cslib.metricProjection D (setRelaxedProj C μ₁ zStar) =
          t₂⁻¹ • (xStar - (1 - t₂) • setRelaxedProj C μ₁ zStar) := by
        rw [hprojD_expr (setRelaxedProj C μ₁ zStar), ← hx2_star]
      have hφ := congrArg φ hrel
      rw [hprojD_zStar, map_smul, map_sub, map_smul, smul_eq_mul, smul_eq_mul] at hφ
      exact hφ.symm
    exact hlim ▸ hcomb.congr hfun
  exact ⟨xStar, hxStar_mem, zStar, hzStar_fix, hprojC_zStar, hprojD_zStar,
    hz_gap_w, hprojC_w, hprojD_w⟩

end HilbertGapEquivalenceAndConvergence

/-- **Finite-dimensional strong convergence of Extended Generalized Alternating Projections
(Algorithm 6)**: when $\dim_{\mathbb{R}}(H) < \infty$, the iterates $z^k$ and shadow projections
$\Pi_C(z^k)$, $\Pi_D(R_C^{\mu_1}(z^k))$ converge strongly in norm to $z^\star$ and
$x^\star \in C \cap D$ respectively. -/
theorem extendedGAP_convergence_finiteDimensional {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {C D : Set H}
    (hC_ne : C.Nonempty) (hC_cl : IsClosed C) (hC_conv : Convex ℝ C) (hD_ne : D.Nonempty)
    (hD_cl : IsClosed D) (hD_conv : Convex ℝ D) (hinter : (C ∩ D).Nonempty) {γ μ₁ μ₂ lam : ℝ}
    (hγ : 0 < γ) (hμ₁ : μ₁ ∈ Set.Ioc 0 (1 + γ)) (hμ₂ : μ₂ ∈ Set.Ioc 0 (1 + γ⁻¹))
    (hlam : lam ∈ Set.Ioo 0 (min (2 / (1 + γ)) (2 / (1 + γ⁻¹)))) (z₀ : H) :
    ∃ xStar ∈ C ∩ D, ∃ zStar : H,
      zStar ∈ Function.fixedPoints (gapStep C D μ₁ μ₂ lam) ∧
      Cslib.metricProjection C zStar = xStar ∧
      Cslib.metricProjection D (setRelaxedProj C μ₁ zStar) = xStar ∧
      Tendsto (fun k ↦ gapSeq C D μ₁ μ₂ lam z₀ k) atTop (𝓝 zStar) ∧
      Tendsto (fun k ↦ Cslib.metricProjection C (gapSeq C D μ₁ μ₂ lam z₀ k)) atTop (𝓝 xStar) ∧
      Tendsto (fun k ↦ Cslib.metricProjection D (setRelaxedProj C μ₁
          (gapSeq C D μ₁ μ₂ lam z₀ k))) atTop (𝓝 xStar) := by
  obtain ⟨xStar, hxStar, zStar, hzStar, hpC, hpD, hz_w, hC_w, hD_w⟩ :=
    extendedGAP_convergence hC_ne hC_cl hC_conv hD_ne hD_cl hD_conv hinter hγ hμ₁ hμ₂ hlam z₀
  exact ⟨xStar, hxStar, zStar, hzStar, hpC, hpD,
    MonotoneOperator.tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hz_w,
    MonotoneOperator.tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hC_w,
    MonotoneOperator.tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hD_w⟩

/-- **Non-vacuity witness** for `extendedGAP_convergence` in the super-reflection regime
$\mu_1 = 5/2 > 2$ ($\gamma = 2$, $\mu_2 = 1$, $\lambda = 1/2$) on any nontrivial real Hilbert
space, with distinct nonempty closed convex half-spaces $C \neq D$ and $z_0 \ne 0$. -/
theorem exists_nontrivial_extendedGAP_witness (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ (C D : Set H) (γ μ₁ μ₂ lam : ℝ) (z₀ : H),
      C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧
      D.Nonempty ∧ IsClosed D ∧ Convex ℝ D ∧
      (C ∩ D).Nonempty ∧ C ≠ D ∧ 0 < γ ∧ 2 < μ₁ ∧
      μ₁ ∈ Set.Ioc 0 (1 + γ) ∧ μ₂ ∈ Set.Ioc 0 (1 + γ⁻¹) ∧
      lam ∈ Set.Ioo 0 (min (2 / (1 + γ)) (2 / (1 + γ⁻¹))) ∧ z₀ ≠ 0 := by
  obtain ⟨e, he⟩ := exists_ne (0 : H)
  let C : Set H := {x | 0 ≤ ⟪x, e⟫_ℝ}
  let D : Set H := {x | ⟪x, e⟫_ℝ ≤ 0}
  have hC_ne : C.Nonempty := ⟨0, by simp [C]⟩
  have hD_ne : D.Nonempty := ⟨0, by simp [D]⟩
  have hC_cl : IsClosed C := isClosed_le continuous_const (continuous_id.inner continuous_const)
  have hD_cl : IsClosed D := isClosed_le (continuous_id.inner continuous_const) continuous_const
  have hC_conv : Convex ℝ C := fun x hx y hy a b ha hb _ ↦ by
    change 0 ≤ ⟪a • x + b • y, e⟫_ℝ
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have hD_conv : Convex ℝ D := fun x hx y hy a b ha hb _ ↦ by
    change ⟪a • x + b • y, e⟫_ℝ ≤ 0
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx) (mul_nonpos_of_nonneg_of_nonpos hb hy)
  have hinter : (C ∩ D).Nonempty := ⟨0, by simp [C], by simp [D]⟩
  have hCD : C ≠ D := by
    intro h
    have heC : e ∈ C := real_inner_self_nonneg
    rw [h] at heC
    have he0 : ⟪e, e⟫_ℝ = 0 := le_antisymm heC real_inner_self_nonneg
    exact he (inner_self_eq_zero.mp he0)
  refine ⟨C, D, 2, 5 / 2, 1, 1 / 2, e, hC_ne, hC_cl, hC_conv, hD_ne, hD_cl, hD_conv,
    hinter, hCD, by norm_num, by norm_num, ?_, ?_, ?_, he⟩
  · simp only [Set.mem_Ioc]; norm_num
  · simp only [Set.mem_Ioc]; norm_num
  · simp only [Set.mem_Ioo, lt_min_iff]; norm_num

end Algorithm6

end ExtendedGeneralizedAlternatingProjections

end Papers.arxiv_2511_19637
