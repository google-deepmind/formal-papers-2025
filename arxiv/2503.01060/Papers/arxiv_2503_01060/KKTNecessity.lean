module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lahcen El Bourkhissi, Ion Necoara,
   "Convergence rates for an inexact linearized ADMM for nonsmooth nonconvex optimization with
   nonlinear equality constraints", arXiv:2503.01060v1, https://arxiv.org/abs/2503.01060v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Order.LocalExtr
public import Mathlib.Topology.Semicontinuity.Defs
public import Papers.arxiv_2503_01060.Defs

import PaperLib.Optimization.VariationalAnalysis.AsplundSumRule
import PaperLib.Optimization.VariationalAnalysis.LimitingCoincidence
import PaperLib.Optimization.VariationalAnalysis.MordukhovichSubdiff
import PaperLib.Optimization.VariationalAnalysis.NormalCone
import PaperLib.Optimization.VariationalAnalysis.PreimageNormalCone
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Necessary First-Order Optimality Conditions (KKT) (`arXiv:2503.01060v1`)

First-order Karush–Kuhn–Tucker (KKT) necessity for structured nonsmooth nonconvex optimization
problems `min_{x, y ∈ Y} f(x) + g(x) + h(y)` subject to `F(x) + G y = 0` under Mordukhovich
constraint qualification and joint constraint Jacobian surjectivity, together with the special
case where `G` is surjective.

## Main declarations

- `Papers.arxiv_2503_01060.ConstrainedOptProblem.isKKTPoint_of_isLocalMinOn_of_cq`:
  every local minimizer satisfying joint constraint Jacobian surjectivity and the Mordukhovich
  constraint qualification (`SatisfiesCQ`) is a KKT point (`IsKKTPoint`).
- `Papers.arxiv_2503_01060.ConstrainedOptProblem.isKKTPoint_of_isLocalMinOn_of_cq_of_surjG`:
  corollary assuming surjectivity of `G` instead of joint constraint Jacobian surjectivity.

## Source correspondence

Formalizes Section 2 (`lemma_KKT`) of `arXiv:2503.01060v1`
(`revision1.tex`).

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2503_01060

open Filter Set
open scoped Topology RealInnerProductSpace

public section

/-! ### Private Helpers for Product Spaces, Semicontinuity, and Mordukhovich Calculus -/

private abbrev PrimalPair (n p : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p))

private noncomputable def ppFst {n p : ℕ} :
    PrimalPair n p →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin p))).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin p)) : PrimalPair n p →L[ℝ] _)

private noncomputable def ppSnd {n p : ℕ} :
    PrimalPair n p →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin p))).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin p)) : PrimalPair n p →L[ℝ] _)

private noncomputable def ppInl {n p : ℕ} :
    EuclideanSpace ℝ (Fin n) →L[ℝ] PrimalPair n p :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin p))).symm : _ →L[ℝ] PrimalPair n p).comp
    (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin p)))

private noncomputable def ppInr {n p : ℕ} :
    EuclideanSpace ℝ (Fin p) →L[ℝ] PrimalPair n p :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin p))).symm : _ →L[ℝ] PrimalPair n p).comp
    (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin p)))

private lemma ppInl_norm {n p : ℕ} (dx : EuclideanSpace ℝ (Fin n)) :
    ‖ppInl (p := p) dx‖ = ‖dx‖ := by
  have hsq : ‖ppInl (p := p) dx‖ ^ 2 = ‖dx‖ ^ 2 := by
    change ‖WithLp.toLp 2 (dx, (0 : EuclideanSpace ℝ (Fin p)))‖ ^ 2 = ‖dx‖ ^ 2
    rw [WithLp.prod_norm_sq_eq_of_L2]; simp
  nlinarith [norm_nonneg (ppInl (p := p) dx), norm_nonneg dx]

private lemma ppInr_norm {n p : ℕ} (dy : EuclideanSpace ℝ (Fin p)) :
    ‖ppInr (n := n) dy‖ = ‖dy‖ := by
  have hsq : ‖ppInr (n := n) dy‖ ^ 2 = ‖dy‖ ^ 2 := by
    change ‖WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin n)), dy)‖ ^ 2 = ‖dy‖ ^ 2
    rw [WithLp.prod_norm_sq_eq_of_L2]; simp
  nlinarith [norm_nonneg (ppInr (n := n) dy), norm_nonneg dy]

private lemma innerSL_pp_comp_inl {n p : ℕ} (v : PrimalPair n p) :
    (innerSL ℝ v).comp (ppInl (n := n) (p := p)) = innerSL ℝ (WithLp.ofLp v).1 := by
  ext dx
  change ⟪v, WithLp.toLp 2 (dx, (0 : EuclideanSpace ℝ (Fin p)))⟫ = ⟪(WithLp.ofLp v).1, dx⟫
  rw [WithLp.prod_inner_apply]; simp

private lemma innerSL_pp_comp_inr {n p : ℕ} (v : PrimalPair n p) :
    (innerSL ℝ v).comp (ppInr (n := n) (p := p)) = innerSL ℝ (WithLp.ofLp v).2 := by
  ext dy
  change ⟪v, WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin n)), dy)⟫ = ⟪(WithLp.ofLp v).2, dy⟫
  rw [WithLp.prod_inner_apply]; simp

private lemma toDual_eq_innerSL {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (v : H) :
    InnerProductSpace.toDual ℝ H v = innerSL ℝ v := by
  ext w; rfl

private lemma innerSL_toDual_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (ξ : StrongDual ℝ H) :
    innerSL ℝ ((InnerProductSpace.toDual ℝ H).symm ξ) = ξ := by
  rw [← toDual_eq_innerSL, LinearIsometryEquiv.apply_symm_apply]

private lemma lowerSemicontinuousAt_add_ereal_top_left {E : Type*} [TopologicalSpace E]
    {a b : E → EReal} {x : E}
    (hb_bot : ∀ z, b z ≠ ⊥) (ha : LowerSemicontinuousAt a x)
    (hb : LowerSemicontinuousAt b x) (hax : a x = ⊤) :
    LowerSemicontinuousAt (fun z ↦ a z + b z) x := by
  intro y hy
  have hsum : a x + b x = ⊤ := EReal.top_add_of_ne_bot (hb_bot x) |>.symm ▸ by rw [hax]
  change y < a x + b x at hy
  rw [hsum] at hy
  obtain ⟨r, hyr, _⟩ := EReal.exists_between_coe_real hy
  rcases eq_or_ne (b x) ⊤ with hbx | hbx
  · filter_upwards [ha (r : EReal) (by simp [hax]), hb (0 : EReal) (by simp [hbx])] with z hza hzb
    have h1 : ((r : ℝ) : EReal) + (0 : EReal) ≤ a z + b z := add_le_add hza.le hzb.le
    rw [add_zero] at h1
    exact hyr.trans_le h1
  · set rb : ℝ := (b x).toReal
    have hbx_eq : b x = (rb : EReal) := (EReal.coe_toReal hbx (hb_bot x)).symm
    have hb_lt : ((rb - 1 : ℝ) : EReal) < b x := by
      rw [hbx_eq, EReal.coe_lt_coe_iff]; linarith
    have ha_lt : ((r - rb + 1 : ℝ) : EReal) < a x := by rw [hax]; exact EReal.coe_lt_top _
    filter_upwards [ha _ ha_lt, hb _ hb_lt] with z hza hzb
    have h1 : (((r - rb + 1 : ℝ) : EReal) + ((rb - 1 : ℝ) : EReal)) ≤ a z + b z :=
      add_le_add hza.le hzb.le
    rw [← EReal.coe_add] at h1
    have h2 : (r - rb + 1) + (rb - 1) = r := by ring
    rw [h2] at h1
    exact hyr.trans_le h1

private lemma lowerSemicontinuousAt_add_ereal {E : Type*} [TopologicalSpace E]
    {a b : E → EReal} {x : E}
    (ha_bot : ∀ z, a z ≠ ⊥) (hb_bot : ∀ z, b z ≠ ⊥)
    (ha : LowerSemicontinuousAt a x) (hb : LowerSemicontinuousAt b x) :
    LowerSemicontinuousAt (fun z ↦ a z + b z) x := by
  rcases eq_or_ne (a x) ⊤ with hax | hax
  · exact lowerSemicontinuousAt_add_ereal_top_left hb_bot ha hb hax
  · rcases eq_or_ne (b x) ⊤ with hbx | hbx
    · simpa only [add_comm] using lowerSemicontinuousAt_add_ereal_top_left ha_bot hb ha hbx
    · intro y hy
      set ra : ℝ := (a x).toReal
      set rb : ℝ := (b x).toReal
      have hax_eq : a x = (ra : EReal) := (EReal.coe_toReal hax (ha_bot x)).symm
      have hbx_eq : b x = (rb : EReal) := (EReal.coe_toReal hbx (hb_bot x)).symm
      have hsum : a x + b x = ((ra + rb : ℝ) : EReal) := by
        rw [hax_eq, hbx_eq, ← EReal.coe_add]
      change y < a x + b x at hy
      rw [hsum] at hy
      obtain ⟨r, hyr, hrsum⟩ := EReal.exists_between_coe_real hy
      rw [EReal.coe_lt_coe_iff] at hrsum
      set δ : ℝ := (ra + rb - r) / 2
      have hδ : 0 < δ := by dsimp [δ]; linarith
      have ha_lt : ((ra - δ : ℝ) : EReal) < a x := by
        rw [hax_eq, EReal.coe_lt_coe_iff]; linarith
      have hb_lt : ((rb - δ : ℝ) : EReal) < b x := by
        rw [hbx_eq, EReal.coe_lt_coe_iff]; linarith
      filter_upwards [ha _ ha_lt, hb _ hb_lt] with z hza hzb
      have h1 : (((ra - δ : ℝ) : EReal) + ((rb - δ : ℝ) : EReal)) ≤ a z + b z :=
        add_le_add hza.le hzb.le
      rw [← EReal.coe_add] at h1
      have h2 : (ra - δ) + (rb - δ) = r := by dsimp [δ]; ring
      rw [h2] at h1
      exact hyr.trans_le h1

private lemma isLocallyLowerSemicontinuousAt_of_eventually_lsc {E : Type*}
    [SeminormedAddCommGroup E] {φ : E → EReal} {x : E}
    (hbot : φ x ≠ ⊥) (htop : φ x ≠ ⊤)
    (hlsc : ∀ᶠ z in 𝓝 x, LowerSemicontinuousAt φ z) :
    VariationalAnalysis.IsLocallyLowerSemicontinuousAt φ x := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hlsc
  refine ⟨hbot, htop, δ / 2, half_pos hδ, fun α _ ↦ ?_⟩
  rw [← isSeqClosed_iff_isClosed]
  intro u z hu hlim
  have hz_norm : ‖z - x‖ ≤ δ / 2 := by
    have hcl : IsClosed (Metric.closedBall x (δ / 2)) := Metric.isClosed_closedBall
    have hmem : z ∈ Metric.closedBall x (δ / 2) := hcl.mem_of_tendsto hlim
      (Eventually.of_forall fun k ↦ by
        rw [Metric.mem_closedBall, dist_eq_norm]; exact (hu k).1)
    rwa [Metric.mem_closedBall, dist_eq_norm] at hmem
  refine ⟨hz_norm, ?_⟩
  have hlsc_z : LowerSemicontinuousAt φ z := hball (by rw [dist_eq_norm]; linarith)
  by_contra hnot
  have hlt : (α : EReal) < φ z := not_le.1 hnot
  have hev := hlim.eventually (hlsc_z (α : EReal) hlt)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  exact (hN N le_rfl).not_ge (hu N).2

private lemma epigraphLinear_mem_epsNormalSet {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ε : ℝ} {f : E → EReal} {x : E} {ζ : StrongDual ℝ E}
    (hζ : ζ ∈ VariationalAnalysis.analyticEpsSubdiff ε f x) :
    VariationalAnalysis.epigraphLinear ζ ∈
      VariationalAnalysis.epsNormalSet ε (VariationalAnalysis.epigraph f) (x, (f x).toReal) := by
  have hmem := VariationalAnalysis.mem_analyticEpsSubdiff_iff.1 hζ
  rw [VariationalAnalysis.mem_epsNormalSet_iff_exists_pos]
  refine ⟨hmem.1, by simp [EReal.coe_toReal hmem.2.2.1 hmem.2.1], fun τ hτ ↦ ?_⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hmem.2.2.2 τ hτ)
  refine ⟨δ, hδ, fun p hp hpnorm ↦ ?_⟩
  have hfst : ‖p.1 - x‖ ≤ ‖p - (x, (f x).toReal)‖ := norm_fst_le (p - (x, (f x).toReal))
  have h1 := (hball (y := p.1) (by rw [dist_eq_norm]; exact hfst.trans_lt hpnorm)).trans hp
  rw [EReal.coe_le_coe_iff] at h1
  change ζ (p.1 - x) - (p.2 - (f x).toReal) ≤ (ε + τ) * _
  linarith [mul_le_mul_of_nonneg_left hfst (add_nonneg hmem.1 hτ.le)]

private lemma mordukhovichNormalCone_preimage_of_equiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) {S : Set F} {x : E} {ξ : E →L[ℝ] ℝ}
    (hξ : ξ ∈ VariationalAnalysis.mordukhovichNormalCone (e ⁻¹' S) x) :
    ξ.comp (e.symm : F →L[ℝ] E) ∈ VariationalAnalysis.mordukhovichNormalCone S (e x) := by
  rcases VariationalAnalysis.mem_mordukhovichNormalCone_iff.1 hξ with
    ⟨hx, u, ε, η, hε0, hε, huS, hu, hmem, hweak⟩
  let M : ℝ := ‖(e.symm : F →L[ℝ] E)‖ + 1
  have hM : 0 < M := by positivity
  refine VariationalAnalysis.mem_mordukhovichNormalCone_iff.2 ⟨hx, fun n ↦ e (u n),
    fun n ↦ M * ε n, fun n ↦ (η n).comp (e.symm : F →L[ℝ] E),
    fun n ↦ mul_nonneg hM.le (hε0 n), by simpa using hε.const_mul M, huS,
    (e.continuous.tendsto x).comp hu, fun n ↦ ?_, ?_⟩
  · have hmem_n := VariationalAnalysis.mem_epsNormalSet_iff_exists_pos.1 (hmem n)
    rw [VariationalAnalysis.mem_epsNormalSet_iff_exists_pos]
    refine ⟨mul_nonneg hM.le (hε0 n), huS n, fun τ hτ ↦ ?_⟩
    obtain ⟨δ, hδ, hball⟩ := hmem_n.2.2 (τ / M) (div_pos hτ hM)
    refine ⟨δ / M, div_pos hδ hM, fun y hy hynorm ↦ ?_⟩
    have hsub : e.symm y - u n = e.symm (y - e (u n)) := by rw [map_sub, e.symm_apply_apply]
    have hnorm_le : ‖e.symm y - u n‖ ≤ M * ‖y - e (u n)‖ := by
      rw [hsub]
      exact ((e.symm : F →L[ℝ] E).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (norm_nonneg _))
    have hlt : ‖e.symm y - u n‖ < δ :=
      hnorm_le.trans_lt (by rwa [lt_div_iff₀ hM, mul_comm] at hynorm)
    calc ((η n).comp (e.symm : F →L[ℝ] E)) (y - e (u n)) = η n (e.symm y - u n) := by
          rw [hsub]; rfl
      _ ≤ (ε n + τ / M) * ‖e.symm y - u n‖ := hball (e.symm y) (by simpa using hy) hlt
      _ ≤ (ε n + τ / M) * (M * ‖y - e (u n)‖) :=
          mul_le_mul_of_nonneg_left hnorm_le (add_nonneg (hε0 n) (div_pos hτ hM).le)
      _ = (M * ε n + τ) * ‖y - e (u n)‖ := by field_simp
  · rw [tendsto_iff_forall_eval_tendsto_topDualPairing]
    intro y
    change Tendsto (fun n ↦ η n (e.symm y)) atTop (𝓝 (ξ (e.symm y)))
    exact ((WeakDual.eval_continuous (e.symm y)).tendsto
      (WeakDual.toStrongDual.symm ξ)).comp hweak

private lemma isLocallyClosed_preimage_epigraph {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} {x : H}
    (hf : VariationalAnalysis.IsLocallyLowerSemicontinuousAt f x) :
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ
    ∃ ρ > (0 : ℝ), IsClosed ((e ⁻¹' VariationalAnalysis.epigraph f) ∩
      Metric.closedBall (WithLp.toLp 2 (x, (f x).toReal)) ρ) := by
  intro e
  obtain ⟨_, _, ε₀, hε₀, hcl_prod⟩ :=
    VariationalAnalysis.isLocallyLowerSemicontinuousAt_iff_isClosed_epigraph_inter.1 hf
  refine ⟨ε₀, hε₀, ?_⟩
  have hcb : (e ⁻¹' VariationalAnalysis.epigraph f) ∩
      Metric.closedBall (WithLp.toLp 2 (x, (f x).toReal)) ε₀ =
      (e ⁻¹' (VariationalAnalysis.epigraph f ∩
        (Metric.closedBall x ε₀ ×ˢ Metric.closedBall (f x).toReal ε₀))) ∩
        Metric.closedBall (WithLp.toLp 2 (x, (f x).toReal)) ε₀ := by
    ext p
    simp only [mem_inter_iff, mem_preimage, mem_prod, Metric.mem_closedBall]
    refine ⟨fun ⟨hp1, hp2⟩ ↦ ⟨⟨hp1, ?_, ?_⟩, hp2⟩, fun ⟨⟨hp1, _⟩, hp2⟩ ↦ ⟨hp1, hp2⟩⟩
    · have hfst : ‖(p - WithLp.toLp 2 (x, (f x).toReal)).fst‖ ≤
          ‖p - WithLp.toLp 2 (x, (f x).toReal)‖ := by
        refine le_of_sq_le_sq ?_ (norm_nonneg _)
        rw [WithLp.prod_norm_sq_eq_of_L2]
        linarith [sq_nonneg ‖(p - WithLp.toLp 2 (x, (f x).toReal)).snd‖]
      rw [dist_eq_norm]
      exact hfst.trans (by simpa [dist_eq_norm] using hp2)
    · have hsnd : ‖(p - WithLp.toLp 2 (x, (f x).toReal)).snd‖ ≤
          ‖p - WithLp.toLp 2 (x, (f x).toReal)‖ := by
        refine le_of_sq_le_sq ?_ (norm_nonneg _)
        rw [WithLp.prod_norm_sq_eq_of_L2]
        linarith [sq_nonneg ‖(p - WithLp.toLp 2 (x, (f x).toReal)).fst‖]
      rw [dist_eq_norm]
      exact hsnd.trans (by simpa [dist_eq_norm] using hp2)
  rw [hcb]
  exact (hcl_prod.preimage e.continuous).inter Metric.isClosed_closedBall

private lemma mem_limitingSubdiff_add_charIndicator_decompose {n p : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EReal} {Y : Set (EuclideanSpace ℝ (Fin p))}
    {xStar : EuclideanSpace ℝ (Fin n)} {yStar : EuclideanSpace ℝ (Fin p)}
    {ξ : StrongDual ℝ (PrimalPair n p)}
    (hmem : ξ ∈ VariationalAnalysis.limitingSubdiff
      (fun w : PrimalPair n p ↦ g (ppFst w) + VariationalAnalysis.charIndicator Y (ppSnd w))
      (WithLp.toLp 2 (xStar, yStar))) :
    ξ.comp (ppInl (n := n) (p := p)) ∈ VariationalAnalysis.limitingSubdiff g xStar ∧
      ξ.comp (ppInr (n := n) (p := p)) ∈ VariationalAnalysis.limitingNormalCone Y yStar := by
  rcases hmem with ⟨hbot_sum, htop_sum, u, η, hfre, hu, hval, hη⟩
  have hyStar : yStar ∈ Y := by
    by_contra hy
    apply htop_sum
    have hg_bot : g xStar ≠ ⊥ := fun hb ↦ hbot_sum (by change g xStar + _ = ⊥; simp [hb])
    change g xStar + VariationalAnalysis.charIndicator Y yStar = ⊤
    rw [VariationalAnalysis.charIndicator_of_notMem hy]
    exact EReal.add_top_of_ne_bot hg_bot
  have hg_bot_star : g xStar ≠ ⊥ := fun hb ↦ hbot_sum (by change g xStar + _ = ⊥; simp [hb])
  have hg_top_star : g xStar ≠ ⊤ := fun ht ↦ htop_sum (by
    change g xStar + VariationalAnalysis.charIndicator Y yStar = ⊤
    rw [VariationalAnalysis.charIndicator_of_mem hyStar, add_zero, ht])
  have hu_y : ∀ k, ppSnd (u k) ∈ Y := fun k ↦ by
    by_contra hy
    apply (hfre k).2.1
    have hgb : g (ppFst (u k)) ≠ ⊥ := fun hb ↦ (hfre k).1 (by simp [hb])
    dsimp only
    rw [VariationalAnalysis.charIndicator_of_notMem hy]
    exact EReal.add_top_of_ne_bot hgb
  have hu_g_bot : ∀ k, g (ppFst (u k)) ≠ ⊥ := fun k hb ↦ (hfre k).1 (by simp [hb])
  have hu_g_top : ∀ k, g (ppFst (u k)) ≠ ⊤ := fun k ht ↦ (hfre k).2.1 (by
    dsimp only
    rw [VariationalAnalysis.charIndicator_of_mem (hu_y k), add_zero, ht])
  have hfre_g : ∀ k, (η k).comp (ppInl (n := n) (p := p)) ∈
      VariationalAnalysis.frechetSubdiff g (ppFst (u k)) := fun k ↦ by
    refine ⟨hu_g_bot k, hu_g_top k, fun ε hε ↦ ?_⟩
    have hcont : ContinuousAt (fun x : EuclideanSpace ℝ (Fin n) ↦
        WithLp.toLp 2 (x, ppSnd (u k))) (ppFst (u k)) :=
      ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous.comp
        (continuous_id.prodMk continuous_const)).continuousAt
    filter_upwards [hcont.eventually ((hfre k).2.2 ε hε)] with x hx
    have hdiff : WithLp.toLp 2 (x, ppSnd (u k)) - u k = ppInl (x - ppFst (u k)) := by
      apply WithLp.ofLp_injective
      ext <;> simp [ppInl, ppFst, ppSnd]
    have hsum_k : g (ppFst (u k)) + VariationalAnalysis.charIndicator Y (ppSnd (u k)) =
        g (ppFst (u k)) := by
      rw [VariationalAnalysis.charIndicator_of_mem (hu_y k), add_zero]
    have hsum_x : g (ppFst (WithLp.toLp 2 (x, ppSnd (u k)))) +
        VariationalAnalysis.charIndicator Y (ppSnd (WithLp.toLp 2 (x, ppSnd (u k)))) = g x := by
      change g x + VariationalAnalysis.charIndicator Y (ppSnd (u k)) = g x
      rw [VariationalAnalysis.charIndicator_of_mem (hu_y k), add_zero]
    rw [hdiff, ppInl_norm, hsum_k, hsum_x] at hx
    exact hx
  have hfre_Y : ∀ k, (η k).comp (ppInr (n := n) (p := p)) ∈
      VariationalAnalysis.frechetNormalCone Y (ppSnd (u k)) := fun k ↦ by
    rw [VariationalAnalysis.mem_frechetNormalCone_iff]
    refine ⟨hu_y k, fun ε hε ↦ ?_⟩
    have hcont : ContinuousAt (fun y : EuclideanSpace ℝ (Fin p) ↦
        WithLp.toLp 2 (ppFst (u k), y)) (ppSnd (u k)) :=
      ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous.comp
        (continuous_const.prodMk continuous_id)).continuousAt
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hcont.eventually ((hfre k).2.2 ε hε)] with y hy hyY
    have hdiff : WithLp.toLp 2 (ppFst (u k), y) - u k = ppInr (y - ppSnd (u k)) := by
      apply WithLp.ofLp_injective
      ext <;> simp [ppInr, ppFst, ppSnd]
    have hsum_k : g (ppFst (u k)) + VariationalAnalysis.charIndicator Y (ppSnd (u k)) =
        g (ppFst (u k)) := by
      rw [VariationalAnalysis.charIndicator_of_mem (hu_y k), add_zero]
    have hsum_y : g (ppFst (WithLp.toLp 2 (ppFst (u k), y))) +
        VariationalAnalysis.charIndicator Y (ppSnd (WithLp.toLp 2 (ppFst (u k), y))) =
        ((g (ppFst (u k))).toReal : EReal) := by
      change g (ppFst (u k)) + VariationalAnalysis.charIndicator Y y = _
      rw [VariationalAnalysis.charIndicator_of_mem hyY, add_zero,
        EReal.coe_toReal (hu_g_top k) (hu_g_bot k)]
    rw [hdiff, ppInr_norm, hsum_k, hsum_y, EReal.coe_le_coe_iff] at hy
    change (η k) (ppInr (y - ppSnd (u k))) ≤ ε * ‖y - ppSnd (u k)‖
    linarith
  have hc₁ : Continuous (fun ζ : StrongDual ℝ (PrimalPair n p) ↦
      ζ.comp (ppInl (n := n) (p := p))) :=
    ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (PrimalPair n p) ℝ).flip
      ppInl).continuous
  have hc₂ : Continuous (fun ζ : StrongDual ℝ (PrimalPair n p) ↦
      ζ.comp (ppInr (n := n) (p := p))) :=
    ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin p)) (PrimalPair n p) ℝ).flip
      ppInr).continuous
  constructor
  · refine ⟨hg_bot_star, hg_top_star, fun k ↦ ppFst (u k), fun k ↦ (η k).comp ppInl, hfre_g,
      (ppFst.continuous.tendsto _).comp hu, ?_, (hc₁.tendsto ξ).comp hη⟩
    have hval_star : (g (ppFst (WithLp.toLp 2 (xStar, yStar))) +
        VariationalAnalysis.charIndicator Y (ppSnd (WithLp.toLp 2 (xStar, yStar)))).toReal =
        (g xStar).toReal := by
      change (g xStar + VariationalAnalysis.charIndicator Y yStar).toReal = (g xStar).toReal
      rw [VariationalAnalysis.charIndicator_of_mem hyStar, add_zero]
    rw [hval_star] at hval
    exact hval.congr fun k ↦ by
      dsimp only
      rw [VariationalAnalysis.charIndicator_of_mem (hu_y k), add_zero]
  · exact ⟨fun k ↦ ppSnd (u k), fun k ↦ (η k).comp ppInr, hfre_Y,
      (ppSnd.continuous.tendsto _).comp hu, (hc₂.tendsto ξ).comp hη⟩

private lemma obj_add_charIndicator_mem_Y_and_g_ne_top {n p m : ℕ}
    (P : ConstrainedOptProblem n p m)
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin p)}
    (hg_bot : ∀ z, P.g z ≠ ⊥)
    (htop : P.objVal x y + VariationalAnalysis.charIndicator P.Y y ≠ ⊤) :
    y ∈ P.Y ∧ P.g x ≠ ⊤ := by
  have hy : y ∈ P.Y := by
    by_contra hny
    apply htop
    have hobj_bot : P.objVal x y ≠ ⊥ := by
      rw [ConstrainedOptProblem.objVal_def]
      exact EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, hg_bot x⟩
    rw [VariationalAnalysis.charIndicator_of_notMem hny]
    exact EReal.add_top_of_ne_bot hobj_bot
  refine ⟨hy, fun hgt ↦ htop ?_⟩
  rw [ConstrainedOptProblem.objVal_def, VariationalAnalysis.charIndicator_of_mem hy, add_zero,
    hgt, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]

private lemma obj_add_charIndicator_eq_coe {n p m : ℕ}
    (P : ConstrainedOptProblem n p m)
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin p)}
    (hg_bot : P.g x ≠ ⊥) (hg_top : P.g x ≠ ⊤) (hy : y ∈ P.Y) :
    P.objVal x y + VariationalAnalysis.charIndicator P.Y y =
      ((P.f x + P.h y + (P.g x).toReal : ℝ) : EReal) := by
  rw [ConstrainedOptProblem.objVal_def, VariationalAnalysis.charIndicator_of_mem hy, add_zero]
  have hg_eq : P.g x = ((P.g x).toReal : EReal) := (EReal.coe_toReal hg_top hg_bot).symm
  conv_lhs => rw [hg_eq, ← EReal.coe_add]

private lemma singularSubdiff_obj_fst_mem_horizonSubdiff {n p m : ℕ}
    (P : ConstrainedOptProblem n p m)
    {xStar : EuclideanSpace ℝ (Fin n)} {yStar : EuclideanSpace ℝ (Fin p)}
    (hf : ContDiffAt ℝ 1 P.f xStar) (hh : ContDiffAt ℝ 1 P.h yStar)
    (hg_bot : ∀ x, P.g x ≠ ⊥)
    (hg_lsc : ∀ᶠ x in 𝓝 xStar, LowerSemicontinuousAt P.g x)
    {ξ : StrongDual ℝ (PrimalPair n p)}
    (hξ : ξ ∈ VariationalAnalysis.singularSubdiff
      (fun w : PrimalPair n p ↦ P.objVal (WithLp.ofLp w).1 (WithLp.ofLp w).2 +
        VariationalAnalysis.charIndicator P.Y (WithLp.ofLp w).2)
      (WithLp.toLp 2 (xStar, yStar))) :
    ξ.comp (ppInl (n := n) (p := p)) ∈ VariationalAnalysis.horizonSubdiff P.g xStar := by
  rcases VariationalAnalysis.mem_singularSubdiff_iff.1 hξ with
    ⟨hbot_star, htop_star, u, ε, t, η, hε0, ht0, hε, ht, hu, hφ_val, hmem, hweak⟩
  obtain ⟨hyStar, hg_top_star⟩ :=
    obj_add_charIndicator_mem_Y_and_g_ne_top P hg_bot htop_star
  have hu_props : ∀ k, ppSnd (u k) ∈ P.Y ∧ P.g (ppFst (u k)) ≠ ⊤ := fun k ↦
    obj_add_charIndicator_mem_Y_and_g_ne_top P hg_bot (hmem k).2.2.1
  have hu_y_mem : ∀ k, ppSnd (u k) ∈ P.Y := fun k ↦ (hu_props k).1
  have hu_g_top : ∀ k, P.g (ppFst (u k)) ≠ ⊤ := fun k ↦ (hu_props k).2
  have hu_x_lim : Tendsto (fun k ↦ ppFst (u k)) atTop (𝓝 xStar) :=
    (ppFst.continuous.tendsto _).comp hu
  have hu_y_lim : Tendsto (fun k ↦ ppSnd (u k)) atTop (𝓝 yStar) :=
    (ppSnd.continuous.tendsto _).comp hu
  have hg_toReal_lim :
      Tendsto (fun j ↦ (P.g (ppFst (u j))).toReal) atTop (𝓝 (P.g xStar).toReal) := by
    have hφ_toReal : Tendsto
        (fun j ↦ P.f (ppFst (u j)) + P.h (ppSnd (u j)) + (P.g (ppFst (u j))).toReal)
        atTop (𝓝 (P.f xStar + P.h yStar + (P.g xStar).toReal)) := by
      have hraw := (EReal.tendsto_toReal htop_star hbot_star).comp hφ_val
      have hstar_eq : (P.objVal xStar yStar +
          VariationalAnalysis.charIndicator P.Y yStar).toReal =
          P.f xStar + P.h yStar + (P.g xStar).toReal := by
        rw [obj_add_charIndicator_eq_coe P (hg_bot xStar) hg_top_star hyStar, EReal.toReal_coe]
      rw [hstar_eq] at hraw
      exact hraw.congr fun j ↦ by
        change (P.objVal (ppFst (u j)) (ppSnd (u j)) +
          VariationalAnalysis.charIndicator P.Y (ppSnd (u j))).toReal = _
        rw [obj_add_charIndicator_eq_coe P (hg_bot _) (hu_g_top j) (hu_y_mem j), EReal.toReal_coe]
    have hsm_lim : Tendsto (fun j ↦ P.f (ppFst (u j)) + P.h (ppSnd (u j))) atTop
        (𝓝 (P.f xStar + P.h yStar)) :=
      (hf.continuousAt.tendsto.comp hu_x_lim).add (hh.continuousAt.tendsto.comp hu_y_lim)
    simpa only [add_sub_cancel_left] using hφ_toReal.sub hsm_lim
  have hf_diff_ev : ∀ᶠ x in 𝓝 xStar, DifferentiableAt ℝ P.f x :=
    (hf.eventually (by decide)).mono fun _ hx ↦ hx.differentiableAt one_ne_zero
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu_x_lim.eventually hf_diff_ev)
  let ζ : ℕ → StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := fun k ↦
    (η (k + N)).comp (ppInl (n := n) (p := p)) - fderiv ℝ P.f (ppFst (u (k + N)))
  have heps_g : ∀ k, ζ k ∈ VariationalAnalysis.analyticEpsSubdiff (ε (k + N)) P.g
      (ppFst (u (k + N))) := fun k ↦ by
    set j := k + N
    have hdiff_j : DifferentiableAt ℝ P.f (ppFst (u j)) := hN j (Nat.le_add_left N k)
    rw [VariationalAnalysis.mem_analyticEpsSubdiff_iff]
    refine ⟨hε0 j, hg_bot _, hu_g_top j, fun τ hτ ↦ ?_⟩
    have hτ2 : 0 < τ / 2 := half_pos hτ
    have hcont : ContinuousAt (fun x : EuclideanSpace ℝ (Fin n) ↦
        WithLp.toLp 2 (x, ppSnd (u j))) (ppFst (u j)) :=
      ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous.comp
        (continuous_id.prodMk continuous_const)).continuousAt
    have h1 := hcont.eventually ((hmem j).2.2.2 (τ / 2) hτ2)
    have h2 : ∀ᶠ x in 𝓝 (ppFst (u j)),
        P.f x - P.f (ppFst (u j)) - fderiv ℝ P.f (ppFst (u j)) (x - ppFst (u j)) ≤
          (τ / 2) * ‖x - ppFst (u j)‖ := by
      filter_upwards [hdiff_j.hasFDerivAt.isLittleO.bound hτ2] with x hx
      rw [Real.norm_eq_abs] at hx
      exact (le_abs_self _).trans hx
    filter_upwards [h1, h2] with x hx1 hx2
    by_cases hgt : P.g x = ⊤
    · rw [hgt]; exact le_top
    · have hdiff_w : WithLp.toLp 2 (x, ppSnd (u j)) - u j = ppInl (x - ppFst (u j)) := by
        apply WithLp.ofLp_injective
        ext <;> simp [ppInl, ppFst, ppSnd]
      have hφ_j : (P.objVal (WithLp.ofLp (u j)).1 (WithLp.ofLp (u j)).2 +
          VariationalAnalysis.charIndicator P.Y (WithLp.ofLp (u j)).2).toReal =
          P.f (ppFst (u j)) + P.h (ppSnd (u j)) + (P.g (ppFst (u j))).toReal := by
        change (P.objVal (ppFst (u j)) (ppSnd (u j)) +
          VariationalAnalysis.charIndicator P.Y (ppSnd (u j))).toReal = _
        rw [obj_add_charIndicator_eq_coe P (hg_bot _) (hu_g_top j) (hu_y_mem j), EReal.toReal_coe]
      have hφ_x : P.objVal (WithLp.ofLp (WithLp.toLp 2 (x, ppSnd (u j)))).1
            (WithLp.ofLp (WithLp.toLp 2 (x, ppSnd (u j)))).2 +
          VariationalAnalysis.charIndicator P.Y
            (WithLp.ofLp (WithLp.toLp 2 (x, ppSnd (u j)))).2 =
          ((P.f x + P.h (ppSnd (u j)) + (P.g x).toReal : ℝ) : EReal) := by
        change P.objVal x (ppSnd (u j)) + VariationalAnalysis.charIndicator P.Y (ppSnd (u j)) = _
        exact obj_add_charIndicator_eq_coe P (hg_bot x) hgt (hu_y_mem j)
      rw [hdiff_w, ppInl_norm, hφ_j, hφ_x, EReal.coe_le_coe_iff] at hx1
      have hg_eq : ((P.g x).toReal : EReal) = P.g x := EReal.coe_toReal hgt (hg_bot x)
      rw [← hg_eq, EReal.coe_le_coe_iff]
      change (P.g (ppFst (u j))).toReal +
        ((η j) (ppInl (x - ppFst (u j))) - fderiv ℝ P.f (ppFst (u j)) (x - ppFst (u j))) -
        (ε j + τ) * ‖x - ppFst (u j)‖ ≤ (P.g x).toReal
      linarith
  have hEpi_mord : (ξ.comp ppInl).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ) ∈
      VariationalAnalysis.mordukhovichNormalCone (VariationalAnalysis.epigraph P.g)
        (xStar, (P.g xStar).toReal) := by
    rw [VariationalAnalysis.mem_mordukhovichNormalCone_iff]
    refine ⟨by simp [EReal.coe_toReal hg_top_star (hg_bot xStar)],
      fun k ↦ (ppFst (u (k + N)), (P.g (ppFst (u (k + N)))).toReal),
      fun k ↦ t (k + N) * ε (k + N),
      fun k ↦ t (k + N) • VariationalAnalysis.epigraphLinear (ζ k),
      fun k ↦ mul_nonneg (ht0 (k + N)) (hε0 (k + N)),
      by simpa using (ht.comp (tendsto_add_atTop_nat N)).mul (hε.comp (tendsto_add_atTop_nat N)),
      fun k ↦ by simp [EReal.coe_toReal (hu_g_top (k + N)) (hg_bot _)],
      (hu_x_lim.comp (tendsto_add_atTop_nat N)).prodMk_nhds
        (hg_toReal_lim.comp (tendsto_add_atTop_nat N)),
      fun k ↦ VariationalAnalysis.smul_mem_epsNormalSet (ht0 (k + N))
        (epigraphLinear_mem_epsNormalSet (heps_g k)), ?_⟩
    rw [tendsto_iff_forall_eval_tendsto_topDualPairing]
    rintro ⟨v, s⟩
    change Tendsto (fun k ↦ (t (k + N) • VariationalAnalysis.epigraphLinear (ζ k)) (v, s))
      atTop (𝓝 ((ξ.comp ppInl) v))
    have h1 : Tendsto (fun k ↦ (t (k + N) • η (k + N)) (ppInl v)) atTop (𝓝 (ξ (ppInl v))) :=
      (((WeakDual.eval_continuous (ppInl v)).tendsto
        (WeakDual.toStrongDual.symm ξ)).comp hweak).comp (tendsto_add_atTop_nat N)
    have hfderiv_lim : Tendsto (fun k ↦ fderiv ℝ P.f (ppFst (u (k + N))) v) atTop
        (𝓝 (fderiv ℝ P.f xStar v)) :=
      ((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto _).comp
        ((hf.continuousAt_fderiv one_ne_zero).tendsto.comp
          (hu_x_lim.comp (tendsto_add_atTop_nat N)))
    have h2 : Tendsto (fun k ↦ t (k + N) * fderiv ℝ P.f (ppFst (u (k + N))) v) atTop (𝓝 0) := by
      simpa using (ht.comp (tendsto_add_atTop_nat N)).mul hfderiv_lim
    have h3 : Tendsto (fun k ↦ t (k + N) * s) atTop (𝓝 0) := by
      simpa using (ht.comp (tendsto_add_atTop_nat N)).mul_const s
    have htot := (h1.sub h2).sub h3
    rw [sub_zero, sub_zero] at htot
    exact htot.congr fun k ↦ by
      simp only [smul_apply, VariationalAnalysis.epigraphLinear_apply, sub_apply,
        ContinuousLinearMap.comp_apply, smul_eq_mul, ζ]
      ring
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ
  have hg_loc_lsc : VariationalAnalysis.IsLocallyLowerSemicontinuousAt P.g xStar :=
    isLocallyLowerSemicontinuousAt_of_eventually_lsc (hg_bot xStar) hg_top_star hg_lsc
  have hLp_mord : ((ξ.comp ppInl).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ)).comp (e : _ →L[ℝ] _) ∈
      VariationalAnalysis.mordukhovichNormalCone (e ⁻¹' VariationalAnalysis.epigraph P.g)
        (WithLp.toLp 2 (xStar, (P.g xStar).toReal)) := by
    have hpre_eq : VariationalAnalysis.epigraph P.g =
        e.symm ⁻¹' (e ⁻¹' VariationalAnalysis.epigraph P.g) := by
      ext q; simp
    have h1 := mordukhovichNormalCone_preimage_of_equiv e.symm
      (S := e ⁻¹' VariationalAnalysis.epigraph P.g) (x := (xStar, (P.g xStar).toReal))
      (by simpa [← hpre_eq] using hEpi_mord)
    simpa [e] using h1
  rw [VariationalAnalysis.mordukhovichNormalCone_eq_limitingNormalCone_of_isLocallyClosed
    (by simp [EReal.coe_toReal hg_top_star (hg_bot xStar)])
    (isLocallyClosed_preimage_epigraph hg_loc_lsc)] at hLp_mord
  have hEpi_lim : (ξ.comp ppInl).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ) ∈
      VariationalAnalysis.limitingNormalCone (VariationalAnalysis.epigraph P.g)
        (xStar, (P.g xStar).toReal) := by
    have h1 := (VariationalAnalysis.mem_limitingNormalCone_preimage_iff e
      (S := VariationalAnalysis.epigraph P.g)
      (x := WithLp.toLp 2 (xStar, (P.g xStar).toReal))).1 hLp_mord
    have heq : ((((ξ.comp ppInl).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ)).comp
        e.toContinuousLinearMap).comp e.symm.toContinuousLinearMap) =
        (ξ.comp ppInl).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ) :=
      ContinuousLinearMap.ext fun q ↦ by simp
    simpa [heq, e] using h1
  exact (VariationalAnalysis.mem_horizonSubdiff_iff_comp_fst_mem_limitingNormalCone
    hg_loc_lsc).1 hEpi_lim

private lemma singularSubdiff_obj_snd_mem_mordukhovichNormalCone {n p m : ℕ}
    (P : ConstrainedOptProblem n p m)
    {xStar : EuclideanSpace ℝ (Fin n)} {yStar : EuclideanSpace ℝ (Fin p)}
    (hh : ContDiffAt ℝ 1 P.h yStar)
    (hg_bot : ∀ x, P.g x ≠ ⊥)
    {ξ : StrongDual ℝ (PrimalPair n p)}
    (hξ : ξ ∈ VariationalAnalysis.singularSubdiff
      (fun w : PrimalPair n p ↦ P.objVal (WithLp.ofLp w).1 (WithLp.ofLp w).2 +
        VariationalAnalysis.charIndicator P.Y (WithLp.ofLp w).2)
      (WithLp.toLp 2 (xStar, yStar))) :
    ξ.comp (ppInr (n := n) (p := p)) ∈ VariationalAnalysis.mordukhovichNormalCone P.Y yStar := by
  rcases VariationalAnalysis.mem_singularSubdiff_iff.1 hξ with
    ⟨_, htop_star, u, ε, t, η, hε0, ht0, hε, ht, hu, _, hmem, hweak⟩
  obtain ⟨hyStar, _⟩ := obj_add_charIndicator_mem_Y_and_g_ne_top P hg_bot htop_star
  have hu_y_lim : Tendsto (fun k ↦ ppSnd (u k)) atTop (𝓝 yStar) :=
    (ppSnd.continuous.tendsto _).comp hu
  have hh_diff_ev : ∀ᶠ y in 𝓝 yStar, DifferentiableAt ℝ P.h y :=
    (hh.eventually (by decide)).mono fun _ hy ↦ hy.differentiableAt one_ne_zero
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu_y_lim.eventually hh_diff_ev)
  have hu_props : ∀ k, ppSnd (u k) ∈ P.Y ∧ P.g (ppFst (u k)) ≠ ⊤ := fun k ↦
    obj_add_charIndicator_mem_Y_and_g_ne_top P hg_bot (hmem k).2.2.1
  have hu_y_mem : ∀ k, ppSnd (u k) ∈ P.Y := fun k ↦ (hu_props k).1
  have hu_g_top : ∀ k, P.g (ppFst (u k)) ≠ ⊤ := fun k ↦ (hu_props k).2
  have heps_n : ∀ k, (η (k + N)).comp (ppInr (n := n) (p := p)) -
      fderiv ℝ P.h (ppSnd (u (k + N))) ∈
      VariationalAnalysis.epsNormalSet (ε (k + N)) P.Y (ppSnd (u (k + N))) := fun k ↦ by
    set j := k + N
    have hdiff_j : DifferentiableAt ℝ P.h (ppSnd (u j)) := hN j (Nat.le_add_left N k)
    rw [VariationalAnalysis.mem_epsNormalSet_iff]
    refine ⟨hε0 j, hu_y_mem j, fun τ hτ ↦ ?_⟩
    have hτ2 : 0 < τ / 2 := half_pos hτ
    have hcont : ContinuousAt (fun y : EuclideanSpace ℝ (Fin p) ↦
        WithLp.toLp 2 (ppFst (u j), y)) (ppSnd (u j)) :=
      ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous.comp
        (continuous_const.prodMk continuous_id)).continuousAt
    have h1 := hcont.eventually ((hmem j).2.2.2 (τ / 2) hτ2)
    have h2 : ∀ᶠ y in 𝓝 (ppSnd (u j)),
        P.h y - P.h (ppSnd (u j)) - fderiv ℝ P.h (ppSnd (u j)) (y - ppSnd (u j)) ≤
          (τ / 2) * ‖y - ppSnd (u j)‖ := by
      filter_upwards [hdiff_j.hasFDerivAt.isLittleO.bound hτ2] with y hy
      rw [Real.norm_eq_abs] at hy
      exact (le_abs_self _).trans hy
    rw [eventually_nhdsWithin_iff]
    filter_upwards [h1, h2] with y hy1 hy2 hyY
    have hdiff_w : WithLp.toLp 2 (ppFst (u j), y) - u j = ppInr (y - ppSnd (u j)) := by
      apply WithLp.ofLp_injective
      ext <;> simp [ppInr, ppFst, ppSnd]
    have hφ_j : (P.objVal (WithLp.ofLp (u j)).1 (WithLp.ofLp (u j)).2 +
        VariationalAnalysis.charIndicator P.Y (WithLp.ofLp (u j)).2).toReal =
        P.f (ppFst (u j)) + P.h (ppSnd (u j)) + (P.g (ppFst (u j))).toReal := by
      change (P.objVal (ppFst (u j)) (ppSnd (u j)) +
        VariationalAnalysis.charIndicator P.Y (ppSnd (u j))).toReal = _
      rw [obj_add_charIndicator_eq_coe P (hg_bot _) (hu_g_top j) (hu_y_mem j), EReal.toReal_coe]
    have hφ_y : P.objVal (WithLp.ofLp (WithLp.toLp 2 (ppFst (u j), y))).1
          (WithLp.ofLp (WithLp.toLp 2 (ppFst (u j), y))).2 +
        VariationalAnalysis.charIndicator P.Y
          (WithLp.ofLp (WithLp.toLp 2 (ppFst (u j), y))).2 =
        ((P.f (ppFst (u j)) + P.h y + (P.g (ppFst (u j))).toReal : ℝ) : EReal) := by
      change P.objVal (ppFst (u j)) y + VariationalAnalysis.charIndicator P.Y y = _
      exact obj_add_charIndicator_eq_coe P (hg_bot _) (hu_g_top j) hyY
    rw [hdiff_w, ppInr_norm, hφ_j, hφ_y, EReal.coe_le_coe_iff] at hy1
    change (η j) (ppInr (y - ppSnd (u j))) - fderiv ℝ P.h (ppSnd (u j)) (y - ppSnd (u j)) ≤
      (ε j + τ) * ‖y - ppSnd (u j)‖
    linarith
  rw [VariationalAnalysis.mem_mordukhovichNormalCone_iff]
  refine ⟨hyStar, fun k ↦ ppSnd (u (k + N)), fun k ↦ t (k + N) * ε (k + N),
    fun k ↦ t (k + N) • ((η (k + N)).comp ppInr - fderiv ℝ P.h (ppSnd (u (k + N)))),
    fun k ↦ mul_nonneg (ht0 (k + N)) (hε0 (k + N)),
    by simpa using (ht.comp (tendsto_add_atTop_nat N)).mul (hε.comp (tendsto_add_atTop_nat N)),
    fun k ↦ hu_y_mem (k + N), hu_y_lim.comp (tendsto_add_atTop_nat N),
    fun k ↦ VariationalAnalysis.smul_mem_epsNormalSet (ht0 (k + N)) (heps_n k), ?_⟩
  rw [tendsto_iff_forall_eval_tendsto_topDualPairing]
  intro v
  change Tendsto (fun k ↦ t (k + N) * ((η (k + N)) (ppInr v) -
    fderiv ℝ P.h (ppSnd (u (k + N))) v)) atTop (𝓝 (ξ (ppInr v)))
  have h1 : Tendsto (fun k ↦ (t (k + N) • η (k + N)) (ppInr v)) atTop (𝓝 (ξ (ppInr v))) :=
    (((WeakDual.eval_continuous (ppInr v)).tendsto
      (WeakDual.toStrongDual.symm ξ)).comp hweak).comp (tendsto_add_atTop_nat N)
  have hfderiv_lim : Tendsto (fun k ↦ fderiv ℝ P.h (ppSnd (u (k + N))) v) atTop
      (𝓝 (fderiv ℝ P.h yStar v)) :=
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto _).comp
      ((hh.continuousAt_fderiv one_ne_zero).tendsto.comp
        (hu_y_lim.comp (tendsto_add_atTop_nat N)))
  have h2 : Tendsto (fun k ↦ t (k + N) * fderiv ℝ P.h (ppSnd (u (k + N))) v) atTop (𝓝 0) := by
    simpa using (ht.comp (tendsto_add_atTop_nat N)).mul hfderiv_lim
  have hsub := h1.sub h2
  rw [sub_zero] at hsub
  exact hsub.congr fun k ↦ by
    simp only [smul_apply, smul_eq_mul]
    ring

/-! ### KKT Necessity for Local Minima under Constraint Qualification -/

namespace ConstrainedOptProblem

variable {n p m : ℕ} (P : ConstrainedOptProblem n p m)

/-- Every local minimizer `(x*, y*)` of the structured optimization problem
`min f(x) + g(x) + h(y)` subject to `y ∈ Y`, `F(x) + G y = 0` that satisfies joint Jacobian
surjectivity and the Mordukhovich constraint qualification (`SatisfiesCQ`) is a KKT point
(`IsKKTPoint`). -/
theorem isKKTPoint_of_isLocalMinOn_of_cq
    {xStar : EuclideanSpace ℝ (Fin n)} {yStar : EuclideanSpace ℝ (Fin p)}
    (hmin : IsLocalMinOn (fun w ↦ P.objVal (WithLp.ofLp w).1 (WithLp.ofLp w).2)
      P.feasibleSet (WithLp.toLp 2 (xStar, yStar)))
    (hf : ContDiffAt ℝ 1 P.f xStar) (hh : ContDiffAt ℝ 1 P.h yStar)
    (hF : ContDiffAt ℝ 1 P.F xStar)
    (hg_bot : ∀ x, P.g x ≠ ⊥)
    (hg_lsc : ∀ᶠ x in 𝓝 xStar, LowerSemicontinuousAt P.g x)
    (hY_closed : IsClosed P.Y)
    (hJ_surj : Function.Surjective (fun w : WithLp 2
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p)) ↦
      fderiv ℝ P.F xStar (WithLp.ofLp w).1 + matrixCLM P.G (WithLp.ofLp w).2))
    (hcq : P.SatisfiesCQ xStar yStar) :
    P.IsKKTPoint xStar yStar := by
  rw [satisfiesCQ_iff, isFeasible_iff] at hcq
  have hx_dom : xStar ∈ Convex.effectiveDomain P.g := hcq.1.1
  have hy_Y : yStar ∈ P.Y := hcq.1.2.1
  have hres : P.residual xStar yStar = 0 := hcq.1.2.2
  rw [Convex.mem_effectiveDomain_iff] at hx_dom
  let wStar : PrimalPair n p := WithLp.toLp 2 (xStar, yStar)
  let Φ : PrimalPair n p → EuclideanSpace ℝ (Fin m) :=
    fun w ↦ P.residual (WithLp.ofLp w).1 (WithLp.ofLp w).2
  let Ω : Set (PrimalPair n p) := Φ ⁻¹' {0}
  let φ : PrimalPair n p → EReal :=
    fun w ↦ P.objVal (WithLp.ofLp w).1 (WithLp.ofLp w).2 +
      VariationalAnalysis.charIndicator P.Y (WithLp.ofLp w).2
  have hΦ_eq : Φ = fun w ↦ P.F (ppFst w) + matrixCLM P.G (ppSnd w) := by
    funext w
    exact P.residual_def (WithLp.ofLp w).1 (WithLp.ofLp w).2
  have hΦ_c1 : ContDiffAt ℝ 1 Φ wStar := by
    rw [hΦ_eq]
    exact (hF.comp wStar ppFst.contDiff.contDiffAt).add
      ((matrixCLM P.G).comp ppSnd).contDiff.contDiffAt
  let LΦ : PrimalPair n p →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (fderiv ℝ P.F xStar).comp ppFst + (matrixCLM P.G).comp ppSnd
  have hΦ_deriv : HasFDerivAt Φ LΦ wStar := by
    rw [hΦ_eq]
    have h1 : HasFDerivAt (fun w ↦ P.F (ppFst w)) ((fderiv ℝ P.F xStar).comp ppFst) wStar :=
      (hF.differentiableAt one_ne_zero).hasFDerivAt.comp wStar ppFst.hasFDerivAt
    have h2 : HasFDerivAt (fun w ↦ matrixCLM P.G (ppSnd w)) ((matrixCLM P.G).comp ppSnd) wStar :=
      ((matrixCLM P.G).comp ppSnd).hasFDerivAt
    exact h1.add h2
  have hfderiv_Φ : fderiv ℝ Φ wStar = LΦ := hΦ_deriv.fderiv
  have hLΦ_surj : Function.Surjective (fderiv ℝ Φ wStar) := by
    rw [hfderiv_Φ]
    exact hJ_surj
  have hadj_Φ : ∀ lam : EuclideanSpace ℝ (Fin m),
      ContinuousLinearMap.adjoint (fderiv ℝ Φ wStar) lam =
        WithLp.toLp 2 (ContinuousLinearMap.adjoint (fderiv ℝ P.F xStar) lam,
          matrixCLM P.G.transpose lam) := fun lam ↦ by
    apply ext_inner_right ℝ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_left, hfderiv_Φ, WithLp.prod_inner_apply]
    change ⟪lam, fderiv ℝ P.F xStar (ppFst w) + matrixCLM P.G (ppSnd w)⟫ =
      ⟪ContinuousLinearMap.adjoint (fderiv ℝ P.F xStar) lam, (WithLp.ofLp w).1⟫ +
      ⟪matrixCLM P.G.transpose lam, (WithLp.ofLp w).2⟫
    rw [inner_add_right, ContinuousLinearMap.adjoint_inner_left, ← adjoint_matrixCLM,
      ContinuousLinearMap.adjoint_inner_left]
    rfl
  have hwStar_Ω : wStar ∈ Ω := hres
  have hΩ_loc_closed : ∃ r > (0 : ℝ), IsClosed (Ω ∩ Metric.closedBall wStar r) := by
    have hcont_ev : ∀ᶠ w in 𝓝 wStar, ContinuousAt Φ w :=
      (hΦ_c1.eventually (by decide)).mono fun _ hw ↦ hw.continuousAt
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hcont_ev
    refine ⟨δ / 2, half_pos hδ, ?_⟩
    have hcont_cb : ContinuousOn Φ (Metric.closedBall wStar (δ / 2)) := fun w hw ↦
      (hball (by have hle := Metric.mem_closedBall.1 hw; linarith)).continuousWithinAt
    have heq : Ω ∩ Metric.closedBall wStar (δ / 2) =
        Metric.closedBall wStar (δ / 2) ∩ Φ ⁻¹' {0} := Set.inter_comm _ _
    rw [heq]
    exact hcont_cb.preimage_isClosed_of_isClosed Metric.isClosed_closedBall isClosed_singleton
  have hN_Ω_inner : VariationalAnalysis.innerLimitingNormalCone Ω wStar =
      Set.range (ContinuousLinearMap.adjoint (fderiv ℝ Φ wStar)) := by
    have hpre := VariationalAnalysis.innerLimitingNormalCone_preimage_eq_of_contDiffAt_surjective
      (S := ({0} : Set (EuclideanSpace ℝ (Fin m)))) hΦ_c1 hwStar_Ω
      ⟨Set.univ, Filter.univ_mem, by simp⟩ hLΦ_surj
    have hΦ_star : Φ wStar = 0 := hres
    simpa [hΦ_star, VariationalAnalysis.innerLimitingNormalCone_singleton_self, Set.image_univ]
      using hpre
  have hN_Ω_mord : VariationalAnalysis.mordukhovichNormalCone Ω wStar =
      VariationalAnalysis.limitingNormalCone Ω wStar :=
    VariationalAnalysis.mordukhovichNormalCone_eq_limitingNormalCone_of_isLocallyClosed
      hwStar_Ω hΩ_loc_closed
  have hφ_bot : ∀ w, φ w ≠ ⊥ := fun w ↦ by
    dsimp only [φ]
    rw [objVal_def]
    exact EReal.add_ne_bot_iff.2 ⟨EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, hg_bot _⟩,
      VariationalAnalysis.charIndicator_ne_bot _ _⟩
  have hφ_top : φ wStar ≠ ⊤ := by
    dsimp only [φ]
    rw [objVal_def, VariationalAnalysis.charIndicator_of_mem hy_Y, add_zero]
    exact EReal.add_ne_top (EReal.coe_ne_top _) hx_dom.2
  have hmin_φ : IsLocalMinOn φ Ω wStar := by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin ⊢
    filter_upwards [hmin] with w hw hwΩ
    dsimp only [φ]
    by_cases hy : (WithLp.ofLp w).2 ∈ P.Y
    · by_cases hgt : P.g (WithLp.ofLp w).1 = ⊤
      · have htop_w : P.objVal (WithLp.ofLp w).1 (WithLp.ofLp w).2 +
            VariationalAnalysis.charIndicator P.Y (WithLp.ofLp w).2 = ⊤ := by
          rw [objVal_def, VariationalAnalysis.charIndicator_of_mem hy, add_zero, hgt,
            EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
        rw [htop_w]
        exact le_top
      · have hw_feas : w ∈ P.feasibleSet := by
          rw [mem_feasibleSet_iff, isFeasible_iff, Convex.mem_effectiveDomain_iff]
          exact ⟨⟨hg_bot _, hgt⟩, hy, hwΩ⟩
        have hle := hw hw_feas
        change P.objVal xStar yStar + VariationalAnalysis.charIndicator P.Y yStar ≤
          P.objVal (WithLp.ofLp w).1 (WithLp.ofLp w).2 +
            VariationalAnalysis.charIndicator P.Y (WithLp.ofLp w).2
        rw [VariationalAnalysis.charIndicator_of_mem hy_Y,
          VariationalAnalysis.charIndicator_of_mem hy, add_zero, add_zero]
        exact hle
    · have hobj_bot : P.objVal (WithLp.ofLp w).1 (WithLp.ofLp w).2 ≠ ⊥ := by
        rw [objVal_def]; exact EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, hg_bot _⟩
      rw [VariationalAnalysis.charIndicator_of_notMem hy, EReal.add_top_of_ne_bot hobj_bot]
      exact le_top
  have hsmooth_c1 : ContDiffAt ℝ 1 (fun w : PrimalPair n p ↦ P.f (ppFst w) + P.h (ppSnd w))
      wStar :=
    (hf.comp wStar ppFst.contDiff.contDiffAt).add (hh.comp wStar ppSnd.contDiff.contDiffAt)
  have hφ_lsc : ∀ᶠ w in 𝓝 wStar, LowerSemicontinuousAt φ w := by
    have hsm_cont : ∀ᶠ w in 𝓝 wStar,
        ContinuousAt (fun z : PrimalPair n p ↦ P.f (ppFst z) + P.h (ppSnd z)) w :=
      (hsmooth_c1.eventually (by decide)).mono fun _ hw ↦ hw.continuousAt
    have hg_lsc_w : ∀ᶠ w in 𝓝 wStar, LowerSemicontinuousAt (fun z : PrimalPair n p ↦
        P.g (ppFst z)) w :=
      (ppFst.continuous.continuousAt.eventually hg_lsc).mono fun w hw ↦
        hw.comp ppFst.continuous.continuousAt
    have hY_lsc : LowerSemicontinuous (VariationalAnalysis.charIndicator P.Y) :=
      VariationalAnalysis.isClosed_lowerSemicontinuous_charIndicator hY_closed
    filter_upwards [hsm_cont, hg_lsc_w] with w hwc hwg
    have hsm_lsc : LowerSemicontinuousAt
        (fun z : PrimalPair n p ↦ ((P.f (ppFst z) + P.h (ppSnd z) : ℝ) : EReal)) w :=
      (EReal.continuous_coe_iff.2 continuous_id |>.continuousAt.comp hwc).lowerSemicontinuousAt
    have hobj_lsc : LowerSemicontinuousAt
        (fun z : PrimalPair n p ↦ P.objVal (ppFst z) (ppSnd z)) w := by
      simp_rw [objVal_def]
      exact lowerSemicontinuousAt_add_ereal (fun _ ↦ EReal.coe_ne_bot _)
        (fun _ ↦ hg_bot _) hsm_lsc hwg
    exact lowerSemicontinuousAt_add_ereal
      (fun z ↦ by rw [objVal_def]; exact EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, hg_bot _⟩)
      (fun _ ↦ VariationalAnalysis.charIndicator_ne_bot _ _)
      hobj_lsc ((hY_lsc (ppSnd w)).comp ppSnd.continuous.continuousAt)
  have hqual : ∀ ξ : StrongDual ℝ (PrimalPair n p),
      ξ ∈ VariationalAnalysis.singularSubdiff φ wStar →
      -ξ ∈ VariationalAnalysis.mordukhovichNormalCone Ω wStar → ξ = 0 := by
    intro ξ hξ_sing hneg_N
    rw [hN_Ω_mord] at hneg_N
    let v : PrimalPair n p := (InnerProductSpace.toDual ℝ (PrimalPair n p)).symm ξ
    have hv_eq : innerSL ℝ v = ξ := innerSL_toDual_symm ξ
    have hneg_v_N : -v ∈ VariationalAnalysis.innerLimitingNormalCone Ω wStar := by
      rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff, map_neg, hv_eq]
      exact hneg_N
    rw [hN_Ω_inner] at hneg_v_N
    obtain ⟨lam, hlam⟩ := hneg_v_N
    have hv_form : v = WithLp.toLp 2
        (-ContinuousLinearMap.adjoint (fderiv ℝ P.F xStar) lam,
          -matrixCLM P.G.transpose lam) := by
      have h1 := congrArg Neg.neg hlam.symm
      rw [neg_neg, hadj_Φ lam] at h1
      exact h1
    have hξ_fst : ξ.comp ppInl ∈ VariationalAnalysis.horizonSubdiff P.g xStar :=
      singularSubdiff_obj_fst_mem_horizonSubdiff P hf hh hg_bot hg_lsc hξ_sing
    have hξ_fst_eq : ξ.comp ppInl =
        innerSL ℝ (ContinuousLinearMap.adjoint (fderiv ℝ P.F xStar) (-lam)) := by
      rw [← hv_eq, innerSL_pp_comp_inl, hv_form]
      simp [map_neg]
    have hmem_Hg : ContinuousLinearMap.adjoint (fderiv ℝ P.F xStar) (-lam) ∈
        VariationalAnalysis.innerHorizonSubdiff P.g xStar := by
      rw [VariationalAnalysis.mem_innerHorizonSubdiff_iff, ← hξ_fst_eq]
      exact hξ_fst
    have hFadj_zero : ContinuousLinearMap.adjoint (fderiv ℝ P.F xStar) (-lam) = 0 :=
      hcq.2.2.1 _ hmem_Hg ⟨-lam, rfl⟩
    have hξ_snd : ξ.comp ppInr ∈ VariationalAnalysis.mordukhovichNormalCone P.Y yStar :=
      singularSubdiff_obj_snd_mem_mordukhovichNormalCone P hh hg_bot hξ_sing
    rw [VariationalAnalysis.mordukhovichNormalCone_eq_limitingNormalCone_of_isLocallyClosed hy_Y
      ⟨1, zero_lt_one, hY_closed.inter Metric.isClosed_closedBall⟩] at hξ_snd
    have hξ_snd_eq : ξ.comp ppInr = innerSL ℝ (matrixCLM P.G.transpose (-lam)) := by
      rw [← hv_eq, innerSL_pp_comp_inr, hv_form]
      simp [map_neg]
    have hmem_NY : matrixCLM P.G.transpose (-lam) ∈
        VariationalAnalysis.innerLimitingNormalCone P.Y yStar := by
      rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff, ← hξ_snd_eq]
      exact hξ_snd
    have hGT_zero : matrixCLM P.G.transpose (-lam) = 0 :=
      hcq.2.2.2 _ hmem_NY ⟨-lam, rfl⟩
    have hv1_zero : -ContinuousLinearMap.adjoint (fderiv ℝ P.F xStar) lam = 0 := by
      simpa [map_neg] using hFadj_zero
    have hv2_zero : -matrixCLM P.G.transpose lam = 0 := by
      simpa [map_neg] using hGT_zero
    rw [← hv_eq, hv_form, hv1_zero, hv2_zero,
      show WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin n)), (0 : EuclideanSpace ℝ (Fin p))) = 0 from
        rfl,
      map_zero]
  obtain ⟨ξ, hξ_mord, ζ, hζ_mord, hsum0⟩ := Set.mem_add.1 (
  VariationalAnalysis.zero_mem_mordukhovichSubdiff_add_mordukhovichNormalCone_of_finiteDimensional
    hφ_bot hφ_top hwStar_Ω hmin_φ hφ_lsc hΩ_loc_closed hqual)
  have hφ_loc_lsc : VariationalAnalysis.IsLocallyLowerSemicontinuousAt φ wStar :=
    isLocallyLowerSemicontinuousAt_of_eventually_lsc (hφ_bot wStar) hφ_top hφ_lsc
  rw [VariationalAnalysis.mordukhovichSubdiff_eq_limitingSubdiff_of_isLocallyLowerSemicontinuousAt
    hφ_loc_lsc] at hξ_mord
  rw [hN_Ω_mord] at hζ_mord
  let vζ : PrimalPair n p := (InnerProductSpace.toDual ℝ (PrimalPair n p)).symm ζ
  have hvζ_eq : innerSL ℝ vζ = ζ := innerSL_toDual_symm ζ
  have hvζ_N : vζ ∈ VariationalAnalysis.innerLimitingNormalCone Ω wStar := by
    rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff, hvζ_eq]; exact hζ_mord
  rw [hN_Ω_inner] at hvζ_N
  obtain ⟨lam, hlam⟩ := hvζ_N
  have hvζ_form : vζ = WithLp.toLp 2
      (ContinuousLinearMap.adjoint (fderiv ℝ P.F xStar) lam,
        matrixCLM P.G.transpose lam) := by
    rw [← hlam, hadj_Φ lam]
  have hξ_eq : ξ = -innerSL ℝ vζ := by
    rw [hvζ_eq]; exact eq_neg_of_add_eq_zero_left hsum0
  have hφ_rewrite : φ = fun w : PrimalPair n p ↦
      (P.g (ppFst w) + VariationalAnalysis.charIndicator P.Y (ppSnd w)) +
        ((P.f (ppFst w) + P.h (ppSnd w) : ℝ) : EReal) := by
    ext w
    dsimp only [φ]
    rw [objVal_def, add_assoc]
    exact add_comm _ _
  rw [hφ_rewrite] at hξ_mord
  have hsub_mem := (VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt
    hsmooth_c1).1 hξ_mord
  have hdecomp := mem_limitingSubdiff_add_charIndicator_decompose hsub_mem
  have hf_grad : fderiv ℝ P.f xStar = innerSL ℝ (gradient P.f xStar) := by
    rw [← toDual_eq_innerSL]
    exact (hasGradientAt_iff_hasFDerivAt.1 (hf.differentiableAt one_ne_zero).hasGradientAt).fderiv
  have hh_grad : fderiv ℝ P.h yStar = innerSL ℝ (gradient P.h yStar) := by
    rw [← toDual_eq_innerSL]
    exact (hasGradientAt_iff_hasFDerivAt.1 (hh.differentiableAt one_ne_zero).hasGradientAt).fderiv
  have hfderiv_sm : fderiv ℝ (fun w : PrimalPair n p ↦ P.f (ppFst w) + P.h (ppSnd w)) wStar =
      (innerSL ℝ (gradient P.f xStar)).comp ppFst +
        (innerSL ℝ (gradient P.h yStar)).comp ppSnd := by
    have h1 := ((hf.differentiableAt one_ne_zero).hasFDerivAt.comp wStar
      ppFst.hasFDerivAt).fun_add
      ((hh.differentiableAt one_ne_zero).hasFDerivAt.comp wStar ppSnd.hasFDerivAt)
    exact h1.fderiv.trans (by rw [hf_grad, hh_grad])
  rw [isKKTPoint_iff]
  refine ⟨lam, ?_⟩
  rw [isKKTWith_iff, Convex.mem_effectiveDomain_iff]
  refine ⟨hx_dom, hy_Y, hf.differentiableAt one_ne_zero, hh.differentiableAt one_ne_zero,
    hF.differentiableAt one_ne_zero, ?_, ?_, hres⟩
  · rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff]
    have h1 : (ξ - fderiv ℝ (fun w : PrimalPair n p ↦ P.f (ppFst w) + P.h (ppSnd w)) wStar).comp
        ppInl = innerSL ℝ (-gradient P.f xStar -
          ContinuousLinearMap.adjoint (fderiv ℝ P.F xStar) lam) := by
      rw [hξ_eq, hfderiv_sm]
      ext dx
      simp only [ContinuousLinearMap.comp_apply, sub_apply, neg_apply, add_apply]
      have hfst : ppFst (ppInl (p := p) dx) = dx := rfl
      have hsnd : ppSnd (ppInl (p := p) dx) = 0 := rfl
      rw [hfst, hsnd, map_zero, add_zero]
      have hin := congrArg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) ↦ L dx)
        (innerSL_pp_comp_inl vζ)
      simp only [ContinuousLinearMap.comp_apply] at hin
      rw [hin, hvζ_form]
      change -(⟪ContinuousLinearMap.adjoint (fderiv ℝ P.F xStar) lam, dx⟫) -
          ⟪gradient P.f xStar, dx⟫ =
        ⟪-gradient P.f xStar - ContinuousLinearMap.adjoint (fderiv ℝ P.F xStar) lam, dx⟫
      rw [inner_sub_left, inner_neg_left]
      ring
    rw [← h1]
    exact hdecomp.1
  · rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff]
    have h2 : (ξ - fderiv ℝ (fun w : PrimalPair n p ↦ P.f (ppFst w) + P.h (ppSnd w)) wStar).comp
        ppInr = innerSL ℝ (-gradient P.h yStar - matrixCLM P.G.transpose lam) := by
      rw [hξ_eq, hfderiv_sm]
      ext dy
      simp only [ContinuousLinearMap.comp_apply, sub_apply, neg_apply, add_apply]
      have hfst : ppFst (ppInr (n := n) dy) = 0 := rfl
      have hsnd : ppSnd (ppInr (n := n) dy) = dy := rfl
      rw [hfst, hsnd, map_zero, zero_add]
      have hin := congrArg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin p)) ↦ L dy)
        (innerSL_pp_comp_inr vζ)
      simp only [ContinuousLinearMap.comp_apply] at hin
      rw [hin, hvζ_form]
      change -(⟪matrixCLM P.G.transpose lam, dy⟫) - ⟪gradient P.h yStar, dy⟫ =
        ⟪-gradient P.h yStar - matrixCLM P.G.transpose lam, dy⟫
      rw [inner_sub_left, inner_neg_left]
      ring
    rw [← h2]
    exact hdecomp.2

/-- Corollary of `isKKTPoint_of_isLocalMinOn_of_cq` assuming surjectivity of `G` instead of joint
constraint Jacobian surjectivity. -/
theorem isKKTPoint_of_isLocalMinOn_of_cq_of_surjG
    {xStar : EuclideanSpace ℝ (Fin n)} {yStar : EuclideanSpace ℝ (Fin p)}
    (hmin : IsLocalMinOn (fun w ↦ P.objVal (WithLp.ofLp w).1 (WithLp.ofLp w).2)
      P.feasibleSet (WithLp.toLp 2 (xStar, yStar)))
    (hf : ContDiffAt ℝ 1 P.f xStar) (hh : ContDiffAt ℝ 1 P.h yStar)
    (hF : ContDiffAt ℝ 1 P.F xStar)
    (hg_bot : ∀ x, P.g x ≠ ⊥)
    (hg_lsc : ∀ᶠ x in 𝓝 xStar, LowerSemicontinuousAt P.g x)
    (hY_closed : IsClosed P.Y)
    (hG_surj : Function.Surjective (matrixCLM P.G))
    (hcq : P.SatisfiesCQ xStar yStar) :
    P.IsKKTPoint xStar yStar := by
  refine P.isKKTPoint_of_isLocalMinOn_of_cq hmin hf hh hF hg_bot hg_lsc hY_closed ?_ hcq
  intro z
  obtain ⟨dy, rfl⟩ := hG_surj z
  refine ⟨ppInr dy, ?_⟩
  change fderiv ℝ P.F xStar 0 + matrixCLM P.G dy = matrixCLM P.G dy
  simp

end ConstrainedOptProblem

end

end Papers.arxiv_2503_01060
