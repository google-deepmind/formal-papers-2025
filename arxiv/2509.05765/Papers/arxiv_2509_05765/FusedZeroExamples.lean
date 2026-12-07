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

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Papers.arxiv_2509_05765.FusedZeroUniformBound

import PaperLib.Optimization.VariationalAnalysis.ClarkeJacobian
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Verification of Proposition 5.2(ii) and Conditions `(C1)` and `(C3)` for Fused Zero-Norms

Formalizes Proposition 5.2(ii) and the Section 5 Remark verifying `(C1)`
and `(C3)` for `g(x) = λ ‖x‖₀ + λ₀ ‖B x‖₀ + δ_Ω(x)` (`0 ≤ λ`, `0 ≤ λ₀`, `B ∈ ℝ^{p × n}`,
box `Ω` with `0 ∈ int Ω`) on `EuclideanSpace ℝ (Fin n)` from Yuqia Wu, Pengcheng Wu, Yaohua Hu,
Shaohua Pan, and Xiaoqi Yang, *A Globalized Semismooth Newton Method for Prox-regular Optimization
Problems* (`arXiv:2509.05765v1`), under standard Lean axioms.

## Main declarations

- `proxSelection_fusedZeroMatrixBoxReg_eq_starProjection_nhds`: local stabilization of `𝒮(x)` and
  exact identification of `𝒫_γ g` with orthogonal projection onto `𝒮(x̄)` near interior cluster
  points.
- `prop_exam_proxmap_fusedZeroMatrixBoxReg`, `hasCalmGenHessian_fusedZeroMatrixBoxReg`,
  `hasOrderSemismoothResidual_fusedZeroMatrixBoxReg`: Proposition 5.2(ii)
  and conditions `(C1)` and `(C3)` (`Final_version.tex:908-932`).
- `isProxRegularObjective_fusedZeroBoxReg`, `prop_exam_proxmap_fusedZeroBoxReg`,
  `hasCalmGenHessian_fusedZeroBoxReg`, `hasOrderSemismoothResidual_fusedZeroBoxReg`:
  specializations to `fusedZeroBoxReg` (`Appendix A`, `forwardDiffMatrix n`).
-/

public section

namespace Papers.arxiv_2509_05765

open Filter Set VariationalAnalysis
open scoped Topology ENNReal NNReal RealInnerProductSpace

/-! ### Projection Formula, Proposition 5.2(ii), and Verification of `(C1)` & `(C3)` -/

section PropExamProxmap

variable {p n : ℕ}

private lemma vecSupport_eq_of_norm_sub_lt {a b : EuclideanSpace ℝ (Fin n)} {ν : ℝ}
    (ha : (ν : EReal) ≤ minSupportAbs a) (hb : (ν : EReal) ≤ minSupportAbs b)
    (hab : ‖a - b‖ < ν) : vecSupport a = vecSupport b := by
  have hsub : ∀ {u v : EuclideanSpace ℝ (Fin n)}, (ν : EReal) ≤ minSupportAbs u →
      ‖u - v‖ < ν → vecSupport u ⊆ vecSupport v := fun {u v} hu huv i hi ↦ by
    rw [mem_vecSupport_iff] at hi ⊢
    have hge := coe_le_minSupportAbs_iff.1 hu i hi
    intro hv0
    have hcoord : |u i - v i| ≤ ‖u - v‖ := by
      simpa [PiLp.sub_apply] using PiLp.norm_apply_le (u - v) i
    rw [hv0, sub_zero] at hcoord; linarith
  exact Subset.antisymm (hsub ha hab) (hsub hb (by rwa [norm_sub_rev]))

/-- Local identification of `proxSelection (fusedZeroMatrixBoxReg lam lam₀ B l u) γ` with the
orthogonal projection onto `effSubspace lam lam₀ B xBar` on a ball around `uBar`, whenever
`𝒫_γ g(uBar) = {xBar}` and `xBar ∈ int(boxSet l u)`. -/
theorem proxSelection_fusedZeroMatrixBoxReg_eq_starProjection_nhds {lam lam₀ γ : ℝ}
    (hlam : 0 ≤ lam) (hlam₀ : 0 ≤ lam₀) (hγ : 0 < γ) (B : Matrix (Fin p) (Fin n) ℝ)
    {l u uBar xBar : EuclideanSpace ℝ (Fin n)}
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (boxSet l u))
    (huBar : highOrderProxOp (fusedZeroMatrixBoxReg lam lam₀ B l u) 2 γ uBar = {xBar})
    (hxBar_int : xBar ∈ interior (boxSet l u)) :
    ∃ δ > (0 : ℝ), ∀ w ∈ Metric.ball uBar δ,
      highOrderProxOp (fusedZeroMatrixBoxReg lam lam₀ B l u) 2 γ w =
        {proxSelection (fusedZeroMatrixBoxReg lam lam₀ B l u) γ w} ∧
      proxSelection (fusedZeroMatrixBoxReg lam lam₀ B l u) γ w =
        (effSubspace lam lam₀ B xBar).starProjection w := by
  let g := fusedZeroMatrixBoxReg lam lam₀ B l u
  have hxBar_mem : xBar ∈ boxSet l u := interior_subset hxBar_int
  have hne_box : (boxSet l u).Nonempty := ⟨xBar, hxBar_mem⟩
  obtain ⟨ε₀, hε₀, hmin₀⟩ := zero_modulus_quad_minorant_fusedZeroMatrixBoxReg hlam hlam₀ B l u xBar
    (γ⁻¹ • (uBar - xBar)) hxBar_mem
  have hthresh : ENNReal.ofReal γ < highOrderProxThreshold g 2 := by
    rw [highOrderProxThreshold_fusedZeroMatrixBoxReg hlam hlam₀ B l u]; exact ENNReal.coe_lt_top
  obtain ⟨δ₀, hδ₀, K, q, hq_eq, hq_lip, _⟩ :=
    proxOp_singleValued_lipschitz_monotone_of_proxRegular_modulus_lt
      (isProperPotential_fusedZeroMatrixBoxReg lam lam₀ B hne_box)
      (lowerSemicontinuous_fusedZeroMatrixBoxReg hlam hlam₀ B l u) hγ hthresh huBar hε₀
      (inv_pos.2 hγ) fun z hz z' hz' hgz v hv ↦ by simpa using hmin₀ z hz z' hz' hgz v hv
  have hq_sel : ∀ w ∈ Metric.closedBall uBar δ₀, q w = proxSelection g γ w := fun w hw ↦
    (proxSelection_eq_of_eq_singleton (hq_eq w hw)).symm
  have hq_uBar : proxSelection g γ uBar = xBar := proxSelection_eq_of_eq_singleton huBar
  obtain ⟨ν, hν, hlb⟩ := uniform_lb_fusedZeroMatrixBoxReg_ball hlam hlam₀ hγ
    (show 0 ≤ ‖uBar‖ + δ₀ by positivity) B h0
  obtain ⟨r_int, hr_int, hball_int⟩ := Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds hxBar_int)
  let nB : ℝ := ‖(B.toEuclideanLin).toContinuousLinearMap‖ + 1
  have hnB : 0 < nB := by dsimp [nB]; positivity
  let η₁ : ℝ := min r_int (min ν (ν / nB))
  have hη₁ : 0 < η₁ := lt_min hr_int (lt_min hν (div_pos hν hnB))
  let δ : ℝ := min δ₀ (η₁ / ((K : ℝ) + 1))
  have hδ : 0 < δ := lt_min hδ₀ (div_pos hη₁ (by positivity))
  refine ⟨δ, hδ, fun w hw ↦ ?_⟩
  have hw_cb : w ∈ Metric.closedBall uBar δ₀ :=
    Metric.mem_closedBall.2 ((Metric.mem_ball.1 hw).le.trans (min_le_left _ _))
  have hsing := hq_eq w hw_cb
  rw [hq_sel w hw_cb] at hsing
  refine ⟨hsing, ?_⟩
  let pw := proxSelection g γ w
  have hpw_dist : ‖pw - xBar‖ < η₁ := by
    have hd := hq_lip.dist_le_mul w hw_cb uBar (Metric.mem_closedBall_self hδ₀.le)
    rw [hq_sel w hw_cb, hq_sel uBar (Metric.mem_closedBall_self hδ₀.le), hq_uBar,
      dist_eq_norm, dist_eq_norm] at hd
    have hw_lt : ‖w - uBar‖ < η₁ / ((K : ℝ) + 1) :=
      (Metric.mem_ball.1 hw).trans_le (min_le_right _ _)
    calc ‖pw - xBar‖ ≤ (K : ℝ) * ‖w - uBar‖ := hd
      _ ≤ (K : ℝ) * (η₁ / ((K : ℝ) + 1)) := mul_le_mul_of_nonneg_left hw_lt.le K.coe_nonneg
      _ < ((K : ℝ) + 1) * (η₁ / ((K : ℝ) + 1)) :=
          mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = η₁ := mul_div_cancel₀ _ (by positivity)
  have hpw_int : pw ∈ interior (boxSet l u) :=
    hball_int (Metric.mem_ball.2 (by rw [dist_eq_norm]; exact hpw_dist.trans_le (min_le_left _ _)))
  have hpw_mem : pw ∈ boxSet l u := interior_subset hpw_int
  have hpw_prox : pw ∈ highOrderProxOp g 2 γ w := by rw [hsing]; exact Set.mem_singleton pw
  have hxBar_prox : xBar ∈ highOrderProxOp g 2 γ uBar := by
    rw [huBar]; exact Set.mem_singleton xBar
  have hw_norm : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (‖uBar‖ + δ₀) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have htri : ‖w‖ ≤ ‖uBar‖ + ‖w - uBar‖ := by
      simpa [add_sub_cancel] using norm_add_le uBar (w - uBar)
    have hwu : ‖w - uBar‖ ≤ δ₀ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw_cb
    linarith
  have huBar_norm : uBar ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (‖uBar‖ + δ₀) := by
    rw [Metric.mem_closedBall, dist_zero_right]; linarith
  obtain ⟨hlbp_x, hlbp_B⟩ := hlb w hw_norm pw hpw_prox
  obtain ⟨hlbx_x, hlbx_B⟩ := hlb uBar huBar_norm xBar hxBar_prox
  have heff : effSubspace lam lam₀ B pw = effSubspace lam lam₀ B xBar := by
    have hsupp_x : 0 < lam → vecSupport pw = vecSupport xBar := fun hp ↦
      vecSupport_eq_of_norm_sub_lt (hlbp_x hp) (hlbx_x hp)
        (hpw_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hsupp_B : 0 < lam₀ →
        vecSupport (B.toEuclideanLin pw) = vecSupport (B.toEuclideanLin xBar) := fun hp ↦ by
      refine vecSupport_eq_of_norm_sub_lt (hlbp_B hp) (hlbx_B hp) ?_
      rw [← map_sub]
      have h1 : ‖(B.toEuclideanLin).toContinuousLinearMap (pw - xBar)‖ ≤
          ‖(B.toEuclideanLin).toContinuousLinearMap‖ * ‖pw - xBar‖ :=
        (B.toEuclideanLin).toContinuousLinearMap.le_opNorm _
      have h2 : ‖pw - xBar‖ < ν / nB :=
        hpw_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have h3 : ‖(B.toEuclideanLin).toContinuousLinearMap‖ < nB := by dsimp [nB]; linarith
      calc ‖B.toEuclideanLin (pw - xBar)‖
          ≤ ‖(B.toEuclideanLin).toContinuousLinearMap‖ * ‖pw - xBar‖ := h1
        _ ≤ nB * ‖pw - xBar‖ := mul_le_mul_of_nonneg_right h3.le (norm_nonneg _)
        _ < nB * (ν / nB) := mul_lt_mul_of_pos_left h2 hnB
        _ = ν := mul_div_cancel₀ _ hnB.ne'
    ext z; rw [mem_effSubspace_iff, mem_effSubspace_iff]
    refine ⟨fun ⟨ha, hb⟩ ↦ ⟨fun hp i hi ↦ ha hp i ?_, fun hp j hj ↦ hb hp j ?_⟩,
      fun ⟨ha, hb⟩ ↦ ⟨fun hp i hi ↦ ha hp i ?_, fun hp j hj ↦ hb hp j ?_⟩⟩
    · have hmem := not_iff_not.2 (iff_of_eq (congrArg (fun T : Set (Fin n) ↦ i ∈ T) (hsupp_x hp)))
      simpa [mem_vecSupport_iff] using hmem.2 (by simpa [mem_vecSupport_iff] using hi)
    · have hmem := not_iff_not.2 (iff_of_eq (congrArg (fun T : Set (Fin p) ↦ j ∈ T) (hsupp_B hp)))
      simpa [mem_vecSupport_iff] using hmem.2 (by simpa [mem_vecSupport_iff] using hj)
    · have hmem := not_iff_not.2 (iff_of_eq (congrArg (fun T : Set (Fin n) ↦ i ∈ T) (hsupp_x hp)))
      simpa [mem_vecSupport_iff] using hmem.1 (by simpa [mem_vecSupport_iff] using hi)
    · have hmem := not_iff_not.2 (iff_of_eq (congrArg (fun T : Set (Fin p) ↦ j ∈ T) (hsupp_B hp)))
      simpa [mem_vecSupport_iff] using hmem.1 (by simpa [mem_vecSupport_iff] using hj)
  let S := effSubspace lam lam₀ B xBar
  have hpw_S : pw ∈ S := by
    dsimp only [S]; rw [← heff]; exact mem_effSubspace_iff.2 ⟨fun _ _ h ↦ h, fun _ _ h ↦ h⟩
  obtain ⟨rp, hrp, hball_p⟩ := Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds hpw_int)
  have hinner_zero : ∀ v ∈ S, ⟪w - pw, v⟫ = 0 := by
    have hle : ∀ v ∈ S, ⟪w - pw, v⟫ ≤ 0 := fun v hv ↦ by
      by_cases hv0 : v = 0
      · simp [hv0]
      · have hvp : 0 < ‖v‖ := norm_pos_iff.2 hv0
        have hbd : ∀ t : ℝ, 0 < t → t < rp / ‖v‖ →
            2 * ⟪w - pw, v⟫ ≤ t * ‖v‖ ^ 2 := fun t ht htr ↦ by
          let zt := pw + t • v
          have hzt_mem : zt ∈ boxSet l u := interior_subset (hball_p (Metric.mem_ball.2 <| by
            rw [dist_eq_norm, show zt - pw = t • v by simp [zt], norm_smul,
              Real.norm_of_nonneg ht.le]
            exact (lt_div_iff₀ hvp).1 htr))
          have hzt_sub : zt ∈ effSubspace lam lam₀ B pw := by
            rw [heff]; exact S.add_mem hpw_S (S.smul_mem t hv)
          have hbot1 := fusedZeroMatrixBoxReg_ne_bot lam lam₀ B l u zt
          have htop1 : g zt ≠ ⊤ := by
            rw [← mem_effDom_iff, effDom_fusedZeroMatrixBoxReg]; exact hzt_mem
          have hbot2 := fusedZeroMatrixBoxReg_ne_bot lam lam₀ B l u pw
          have htop2 : g pw ≠ ⊤ := by
            rw [← mem_effDom_iff, effDom_fusedZeroMatrixBoxReg]; exact hpw_mem
          have hg_le : (g zt).toReal ≤ (g pw).toReal := EReal.toReal_le_toReal
            (fusedZeroMatrixBoxReg_le_of_mem_effSubspace hlam hlam₀ hpw_mem hzt_mem hzt_sub)
            hbot1 htop2
          have hmin := isMinOn_univ_iff.1
            (isMinOn_highOrderProxObj_of_mem_highOrderProxOp hpw_prox) zt
          rw [highOrderProxObj_apply, highOrderProxObj_apply, ← EReal.coe_toReal htop1 hbot1,
            ← EReal.coe_toReal htop2 hbot2, ← EReal.coe_add, ← EReal.coe_add,
            EReal.coe_le_coe_iff, Real.rpow_two, Real.rpow_two] at hmin
          have hquad : ‖w - pw‖ ^ 2 ≤ ‖w - zt‖ ^ 2 := by
            have h1 : ‖w - pw‖ ^ 2 / (2 * γ) ≤ ‖w - zt‖ ^ 2 / (2 * γ) := by linarith
            have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * γ)
            rwa [div_mul_cancel₀ _ (by positivity), div_mul_cancel₀ _ (by positivity)] at h2
          rw [show w - zt = (w - pw) - t • v by dsimp [zt]; abel, norm_sub_sq_real (w - pw) (t • v),
            real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht.le, mul_pow] at hquad
          have h3 : t * (2 * ⟪w - pw, v⟫) ≤ t * (t * ‖v‖ ^ 2) := by linarith
          exact le_of_mul_le_mul_left h3 ht
        by_contra hpos; push Not at hpos
        let t := min (rp / (2 * ‖v‖)) (⟪w - pw, v⟫ / ‖v‖ ^ 2)
        have ht_pos : 0 < t := lt_min (by positivity) (div_pos hpos (sq_pos_of_pos hvp))
        have ht_lt : t < rp / ‖v‖ := (min_le_left _ _).trans_lt (by
          rw [div_lt_div_iff₀ (by positivity) hvp]; nlinarith)
        have ht_le2 : t * ‖v‖ ^ 2 ≤ ⟪w - pw, v⟫ :=
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans_eq
            (div_mul_cancel₀ _ (sq_pos_of_pos hvp).ne')
        have := hbd t ht_pos ht_lt
        linarith
    exact fun v hv ↦ le_antisymm (hle v hv) (by
      have hneg := hle (-v) (S.neg_mem hv)
      rw [inner_neg_right] at hneg; linarith)
  exact (S.eq_starProjection_of_mem_of_inner_eq_zero hpw_S hinner_zero).symm

private lemma lipschitzOnWith_clm_comp {E F G X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [PseudoMetricSpace X] {S : Set X} {KA KB : ℝ≥0} {MA MB : ℝ}
    {A : X → F →L[ℝ] G} {B : X → E →L[ℝ] F} (hMA : 0 ≤ MA) (hMB : 0 ≤ MB)
    (hA : LipschitzOnWith KA A S) (hB : LipschitzOnWith KB B S)
    (hA_bd : ∀ z ∈ S, ‖A z‖ ≤ MA) (hB_bd : ∀ z ∈ S, ‖B z‖ ≤ MB) :
    LipschitzOnWith (KA * MB.toNNReal + MA.toNNReal * KB) (fun z ↦ (A z).comp (B z)) S := by
  refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_; rw [dist_eq_norm]
  have hsplit : (A u).comp (B u) - (A v).comp (B v) =
      (A u - A v).comp (B u) + (A v).comp (B u - B v) := by ext w; simp [sub_eq_add_neg]
  calc ‖(A u).comp (B u) - (A v).comp (B v)‖
      ≤ ‖(A u - A v).comp (B u)‖ + ‖(A v).comp (B u - B v)‖ := hsplit ▸ norm_add_le _ _
    _ ≤ ‖A u - A v‖ * ‖B u‖ + ‖A v‖ * ‖B u - B v‖ :=
        add_le_add ((A u - A v).opNorm_comp_le (B u)) ((A v).opNorm_comp_le (B u - B v))
    _ ≤ ((KA : ℝ) * dist u v) * MB + MA * ((KB : ℝ) * dist u v) := add_le_add
        (mul_le_mul (by simpa [dist_eq_norm] using hA.dist_le_mul u hu v hv) (hB_bd u hu)
          (norm_nonneg _) (by positivity))
        (mul_le_mul (hA_bd v hv) (by simpa [dist_eq_norm] using hB.dist_le_mul u hu v hv)
          (norm_nonneg _) hMA)
    _ = ((KA * MB.toNNReal + MA.toNNReal * KB : ℝ≥0) : ℝ) * dist u v := by
        push_cast [Real.coe_toNNReal _ hMA, Real.coe_toNNReal _ hMB]; ring

private lemma lipschitzOnWith_const_smul {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [PseudoMetricSpace X] {S : Set X} {K : ℝ≥0} {c : ℝ} (hc : 0 ≤ c) {F : X → E}
    (hF : LipschitzOnWith K F S) : LipschitzOnWith (c.toNNReal * K) (fun z ↦ c • F z) S := by
  refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc, NNReal.coe_mul,
    Real.coe_toNNReal _ hc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hF.dist_le_mul u hu v hv) hc

/-- Proposition 5.2(ii): around every cluster point
`xBar ∈ ω(x⁰) ∩ int(dom g)` of a bounded `PGSSN` sequence for
`g(x) = λ ‖x‖₀ + λ₀ ‖B x‖₀ + δ_{[l, u]}(x)` (`0 ∈ int [l, u]`), there exists an open ball
`B(xBar, ε) ⊆ O` on which `ℛ_*` is `C¹` with Lipschitz Jacobian and `∂² F_*` is single-valued and
Lipschitz continuous. -/
theorem prop_exam_proxmap_fusedZeroMatrixBoxReg
    {O : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {lam lam₀ β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh L₂ : ℝ}
    {B : Matrix (Fin p) (Fin n) ℝ} {l u : EuclideanSpace ℝ (Fin n)}
    {x y d : ℕ → EuclideanSpace ℝ (Fin n)} {γ γTilde σ ς : ℕ → ℝ}
    {H : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {m lSeq : ℕ → ℕ}
    (hlam : 0 ≤ lam) (hlam₀ : 0 ≤ lam₀)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (boxSet l u))
    (hreg : IsCompositeRegular O f (fusedZeroMatrixBoxReg lam lam₀ B l u) L L₂)
    (hrun : IsPGSSNRun O f (fusedZeroMatrixBoxReg lam lam₀ B l u) β α γBar L lTilde τ ϱ ςLow
      ςHigh σLow σHigh x y d γ γTilde σ ς H m lSeq)
    (hbdd : Bornology.IsBounded (Set.range x)) {xBar : EuclideanSpace ℝ (Fin n)}
    (hxBar : xBar ∈ seqClusterSet x)
    (hxBar_int : xBar ∈ interior (effDom (fusedZeroMatrixBoxReg lam lam₀ B l u))) :
    ∃ ε > (0 : ℝ), ∃ KH : ℝ≥0,
      Metric.ball xBar ε ⊆ O ∧
      ContDiffOn ℝ 1 (pgResidualStar f (fusedZeroMatrixBoxReg lam lam₀ B l u) lTilde)
        (Metric.ball xBar ε) ∧
      (∀ z ∈ Metric.ball xBar ε,
        clarkeJacobian (pgResidualStar f (fusedZeroMatrixBoxReg lam lam₀ B l u) lTilde) z =
          {fderiv ℝ (pgResidualStar f (fusedZeroMatrixBoxReg lam lam₀ B l u) lTilde) z} ∧
        ∃ HStar : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
          fbeGenHessian f (fusedZeroMatrixBoxReg lam lam₀ B l u) lTilde⁻¹ z = {HStar} ∧
          HStar = lTilde • (hessianShift f lTilde⁻¹ z).comp
            (ContinuousLinearMap.id ℝ _ -
              (fderiv ℝ (proxSelection (fusedZeroMatrixBoxReg lam lam₀ B l u) lTilde⁻¹)
                (z - lTilde⁻¹ • gradient f z)).comp (hessianShift f lTilde⁻¹ z))) ∧
      ∃ KJ : ℝ≥0,
        LipschitzOnWith KJ
          (fderiv ℝ (pgResidualStar f (fusedZeroMatrixBoxReg lam lam₀ B l u) lTilde))
          (Metric.ball xBar ε) ∧
        LipschitzOnWith KH
          (fun z ↦ lTilde • (hessianShift f lTilde⁻¹ z).comp
            (ContinuousLinearMap.id ℝ _ -
              (fderiv ℝ (proxSelection (fusedZeroMatrixBoxReg lam lam₀ B l u) lTilde⁻¹)
                (z - lTilde⁻¹ • gradient f z)).comp (hessianShift f lTilde⁻¹ z)))
          (Metric.ball xBar ε) := by
  let g := fusedZeroMatrixBoxReg lam lam₀ B l u
  have hreg_copy := hreg
  have hprox := isProxRegularObjective_fusedZeroMatrixBoxReg hlam hlam₀ B l u L
  rcases isCompositeRegular_iff.1 hreg with ⟨hO, _, hdom, hL, _, hfc2, hlip, hlipH, _, _, _⟩
  rcases isPGSSNConstants_iff.1 (isPGSSNRun_iff.1 hrun).1 with ⟨_, _, hα, _, hlTilde, _⟩
  have hlTilde_pos : 0 < lTilde := by linarith
  have hinv_pos : 0 < lTilde⁻¹ := inv_pos.2 hlTilde_pos
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hstar_pg, _⟩ :=
    exists_ball_locallySingleValued_lipschitz_pgResidualStar_of_mem_seqClusterSet hreg_copy hprox
      hrun hbdd (isClusterProxModulusBounded_fusedZeroMatrixBoxReg hlam hlam₀ hreg_copy hrun hbdd)
      hxBar
  let uBar : EuclideanSpace ℝ (Fin n) := xBar - lTilde⁻¹ • gradient f xBar
  have huBar : highOrderProxOp g 2 lTilde⁻¹ uBar = {xBar} := by
    simpa [pgMapStar_apply, pgMap_def, uBar, g] using hstar_pg
  have hxBar_box_int : xBar ∈ interior (boxSet l u) := by
    simpa [effDom_fusedZeroMatrixBoxReg] using hxBar_int
  obtain ⟨r₁, hr₁, hproj⟩ :=
    proxSelection_fusedZeroMatrixBoxReg_eq_starProjection_nhds hlam hlam₀ hinv_pos B h0 huBar
      hxBar_box_int
  let S := effSubspace lam lam₀ B xBar
  let P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := proxSelection g lTilde⁻¹
  have hP_ball : ∀ w ∈ Metric.ball uBar r₁, P w = S.starProjection w := fun w hw ↦ (hproj w hw).2
  have hP_c2 : ∀ w ∈ Metric.ball uBar r₁, ContDiffAt ℝ 2 P w := fun w hw ↦
    S.starProjection.contDiff.contDiffAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw) hP_ball)
  have hxBar_O : xBar ∈ O := hdom (seqClusterSet_subset_effDom hreg_copy hprox hrun hbdd hxBar)
  obtain ⟨r₀, _, hball_r₀⟩ := Metric.mem_nhds_iff.1 (hO.mem_nhds hxBar_O)
  let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z ↦ z - lTilde⁻¹ • gradient f z
  let Mφ : ℝ := 1 + lTilde⁻¹ * L
  have hMφ_pos : 0 < Mφ := by dsimp [Mφ]; positivity
  let ε : ℝ := min (r₀ / 2) (r₁ / (2 * Mφ))
  have hε : 0 < ε := lt_min (by positivity) (div_pos hr₁ (by positivity))
  have hball_O : Metric.ball xBar ε ⊆ O :=
    (Metric.ball_subset_ball (by linarith [min_le_left (r₀ / 2) (r₁ / (2 * Mφ))])).trans hball_r₀
  have hφ_lip : LipschitzOnWith Mφ.toNNReal φ O := LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hMφ_pos.le,
      show φ a - φ b = (a - b) - lTilde⁻¹ • (gradient f a - gradient f b) by
        dsimp [φ]; rw [smul_sub]; abel]
    have hns := norm_sub_le (a - b) (lTilde⁻¹ • (gradient f a - gradient f b))
    rw [norm_smul, Real.norm_of_nonneg hinv_pos.le] at hns
    linarith [mul_le_mul_of_nonneg_left (hlip a ha b hb) hinv_pos.le]
  have hφ_maps : ∀ z ∈ Metric.ball xBar ε, φ z ∈ Metric.ball uBar r₁ := fun z hz ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
    have hd := hφ_lip.dist_le_mul z (hball_O hz) xBar hxBar_O
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hMφ_pos.le] at hd
    have heq : Mφ * (r₁ / (2 * Mφ)) = r₁ / 2 := by field_simp [hMφ_pos.ne']
    nlinarith [min_le_right (r₀ / 2) (r₁ / (2 * Mφ)), mul_lt_mul_of_pos_left hz hMφ_pos]
  let Q := hessianShift f lTilde⁻¹
  let Wφ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := fun z ↦ fderiv ℝ P (φ z)
  have hW_eq : ∀ z ∈ Metric.ball xBar ε, Wφ z = S.starProjection := fun z hz ↦ by
    have hfd : HasFDerivAt P S.starProjection (φ z) :=
      S.starProjection.hasFDerivAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (hφ_maps z hz)) hP_ball)
    exact hfd.fderiv
  have hR_cd : ∀ z ∈ Metric.ball xBar ε, ContDiffAt ℝ 1 (pgResidualStar f g lTilde) z ∧
      fderiv ℝ (pgResidualStar f g lTilde) z =
        lTilde • (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) - (Wφ z).comp (Q z)) := by
    intro z hz
    have hP_z1 : ContDiffAt ℝ 1 P (φ z) := (hP_c2 (φ z) (hφ_maps z hz)).of_le one_le_two
    have hgc1 := (hfc2.contDiffAt (hO.mem_nhds (hball_O hz))).gradient_right (m := 1) le_rfl
    have hφ_fd : HasFDerivAt φ (Q z) z := by
      dsimp only [Q]; rw [hessianShift_def]
      exact (hasFDerivAt_id z).sub
        (((hgc1.differentiableAt one_ne_zero).hasFDerivAt.const_smul
          lTilde⁻¹).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl))
    have hfun : pgResidualStar f g lTilde = fun w ↦ lTilde • (w - P (φ w)) :=
      funext fun w ↦ by rw [pgResidualStar_apply, pgResidual_def, pgSelection_def, inv_inv]
    rw [hfun]
    exact ⟨(contDiffAt_id.sub (hP_z1.comp z (contDiffAt_id.sub (hgc1.const_smul _)))).const_smul _,
      (((hasFDerivAt_id z).sub (((hP_z1.differentiableAt one_ne_zero).hasFDerivAt).comp z
        hφ_fd)).const_smul lTilde).fderiv⟩
  have hW_lip : LipschitzOnWith 0 Wφ (Metric.ball xBar ε) :=
    LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ by
      rw [hW_eq a ha, hW_eq b hb, dist_self]; positivity
  have hQ_lip : LipschitzOnWith (lTilde⁻¹ * L₂).toNNReal Q (Metric.ball xBar ε) :=
    LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
      have hdiff : Q a - Q b = -(lTilde⁻¹ • (fderiv ℝ (gradient f) a - fderiv ℝ (gradient f) b)) :=
        ContinuousLinearMap.ext fun w ↦ by
          simp only [Q, hessianShift_def, sub_apply, ContinuousLinearMap.id_apply, neg_apply,
            smul_apply]
          module
      rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg hinv_pos.le, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hlipH a (hball_O ha) b (hball_O hb)) hinv_pos.le
  let MW : ℝ := ‖S.starProjection‖; have hMW_nn : 0 ≤ MW := norm_nonneg _
  have hW_bd : ∀ z ∈ Metric.ball xBar ε, ‖Wφ z‖ ≤ MW := fun z hz ↦ (hW_eq z hz) ▸ le_rfl
  have hQ_bd : ∀ z ∈ Metric.ball xBar ε, ‖Q z‖ ≤ Mφ := fun z hz ↦
    norm_hessianShift_le hO hL.le hinv_pos.le hlip (hball_O hz)
  let KWQ : ℝ≥0 := (0 * Mφ.toNNReal) + MW.toNNReal * (lTilde⁻¹ * L₂).toNNReal
  have hWQ_lip : LipschitzOnWith KWQ (fun z ↦ (Wφ z).comp (Q z)) (Metric.ball xBar ε) :=
    lipschitzOnWith_clm_comp hMW_nn hMφ_pos.le hW_lip hQ_lip hW_bd hQ_bd
  let MIWQ : ℝ := 1 + MW * Mφ
  have hIWQ_bd : ∀ z ∈ Metric.ball xBar ε,
      ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) - (Wφ z).comp (Q z)‖ ≤ MIWQ :=
    fun z hz ↦ (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le
      (((Wφ z).opNorm_comp_le (Q z)).trans
        (mul_le_mul (hW_bd z hz) (hQ_bd z hz) (norm_nonneg _) hMW_nn)))
  have hIWQ_lip : LipschitzOnWith KWQ
      (fun z ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) - (Wφ z).comp (Q z))
      (Metric.ball xBar ε) := LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ by
    rw [dist_eq_norm, show (ContinuousLinearMap.id ℝ _ - (Wφ a).comp (Q a)) -
      (ContinuousLinearMap.id ℝ _ - (Wφ b).comp (Q b)) =
      -((Wφ a).comp (Q a) - (Wφ b).comp (Q b)) by abel, norm_neg]
    simpa [dist_eq_norm] using hWQ_lip.dist_le_mul a ha b hb
  have hJ_lip : LipschitzOnWith (lTilde.toNNReal * KWQ)
      (fderiv ℝ (pgResidualStar f g lTilde)) (Metric.ball xBar ε) :=
    LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ by
      rw [dist_eq_norm, (hR_cd a ha).2, (hR_cd b hb).2, ← dist_eq_norm]
      exact (lipschitzOnWith_const_smul hlTilde_pos.le hIWQ_lip).dist_le_mul a ha b hb
  refine ⟨ε, hε, _, hball_O, fun z hz ↦ (hR_cd z hz).1.contDiffWithinAt, fun z hz ↦ ?_, _, hJ_lip,
    lipschitzOnWith_const_smul hlTilde_pos.le (lipschitzOnWith_clm_comp hMφ_pos.le
      (by dsimp [MIWQ]; positivity) hQ_lip hIWQ_lip hQ_bd hIWQ_bd)⟩
  have hP_c1 : ContDiffAt ℝ 1 P (φ z) := (hP_c2 (φ z) (hφ_maps z hz)).of_le one_le_two
  refine ⟨(hR_cd z hz).1.clarkeJacobian_eq_singleton,
    lTilde • (Q z).comp (ContinuousLinearMap.id ℝ _ - (Wφ z).comp (Q z)), ?_, rfl⟩
  ext M; rw [mem_fbeGenHessian_iff, hP_c1.clarkeJacobian_eq_singleton, Set.mem_singleton_iff]
  exact ⟨fun ⟨W, hW, hM⟩ ↦ by rw [Set.mem_singleton_iff] at hW; rw [hM, hW, inv_inv],
    fun hM ↦ ⟨Wφ z, Set.mem_singleton _, by rw [hM, inv_inv]⟩⟩

/-- Condition `(C1)` (`HasCalmGenHessian`, `ρ₁ = 1`) for
`g(x) = λ ‖x‖₀ + λ₀ ‖B x‖₀ + δ_{[l, u]}(x)` at every cluster point `x* ∈ ω(x⁰) ∩ int(dom g)`. -/
theorem hasCalmGenHessian_fusedZeroMatrixBoxReg
    {O : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {lam lam₀ β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh L₂ : ℝ}
    {B : Matrix (Fin p) (Fin n) ℝ} {l u : EuclideanSpace ℝ (Fin n)}
    {x y d : ℕ → EuclideanSpace ℝ (Fin n)} {γ γTilde σ ς : ℕ → ℝ}
    {H : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {m lSeq : ℕ → ℕ}
    (hlam : 0 ≤ lam) (hlam₀ : 0 ≤ lam₀)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (boxSet l u))
    (hreg : IsCompositeRegular O f (fusedZeroMatrixBoxReg lam lam₀ B l u) L L₂)
    (hrun : IsPGSSNRun O f (fusedZeroMatrixBoxReg lam lam₀ B l u) β α γBar L lTilde τ ϱ ςLow
      ςHigh σLow σHigh x y d γ γTilde σ ς H m lSeq)
    (hbdd : Bornology.IsBounded (Set.range x)) {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : xStar ∈ seqClusterSet x)
    (hxStar_int : xStar ∈ interior (effDom (fusedZeroMatrixBoxReg lam lam₀ B l u))) :
    HasCalmGenHessian O f (fusedZeroMatrixBoxReg lam lam₀ B l u) lTilde τ xStar := by
  let g := fusedZeroMatrixBoxReg lam lam₀ B l u
  obtain ⟨ε, hε, KH, _, _, hpt, _, _, hH_lip⟩ :=
    prop_exam_proxmap_fusedZeroMatrixBoxReg hlam hlam₀ h0 hreg hrun hbdd hxStar hxStar_int
  have hxStar_stat : xStar ∈ stationarySetStar f g lTilde := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hstar_pg, _⟩ :=
      exists_ball_locallySingleValued_lipschitz_pgResidualStar_of_mem_seqClusterSet hreg
        (isProxRegularObjective_fusedZeroMatrixBoxReg hlam hlam₀ B l u L) hrun hbdd
        (isClusterProxModulusBounded_fusedZeroMatrixBoxReg hlam hlam₀ hreg hrun hbdd) hxStar
    have hpg : pgMap f g lTilde⁻¹ xStar = {xStar} := by simpa [pgMapStar_apply] using hstar_pg
    rw [mem_stationarySetStar_iff, pgResidualSetStar_apply,
      pgResidualSet_eq_singleton_pgResidual hpg, Set.mem_singleton_iff, pgResidual_def,
      pgSelection_eq_of_eq_singleton hpg, sub_self, smul_zero]
  have hτ_lt : τ < 1 := (isPGSSNConstants_iff.1 (isPGSSNRun_iff.1 hrun).1).2.2.2.2.2.2.1
  rw [hasCalmGenHessian_iff]
  refine ⟨ε / 4, by positivity, (KH : ℝ) + 1, by positivity, 1, ⟨hτ_lt, le_rfl⟩,
    fun z hz zBar hzBar Hz hHz ↦ ?_⟩
  have hzx : dist z xStar ≤ ε / 4 := Metric.mem_closedBall.1 hz.1
  have hz_ball : z ∈ Metric.ball xStar ε := Metric.mem_ball.2 (by linarith)
  have hzBar_ball : zBar ∈ Metric.ball xStar ε := Metric.mem_ball.2 (by
    have hinf : dist z zBar ≤ dist z xStar :=
      (mem_metricProjSet_iff.1 hzBar).2 ▸ Metric.infDist_le_dist_of_mem hxStar_stat
    linarith [dist_comm zBar z ▸ dist_triangle zBar z xStar])
  obtain ⟨_, _, hHz_eq, rfl⟩ := hpt z hz_ball
  obtain ⟨_, _, hHBar_eq, rfl⟩ := hpt zBar hzBar_ball
  rw [hHz_eq, Set.mem_singleton_iff] at hHz; subst hHz
  refine ⟨_, by rw [hHBar_eq, Set.mem_singleton_iff], ?_⟩
  have hdist := hH_lip.dist_le_mul z hz_ball zBar hzBar_ball
  rw [dist_eq_norm, dist_eq_norm] at hdist; rw [Real.rpow_one]; nlinarith [norm_nonneg (z - zBar)]

/-- Condition `(C3)` (`HasOrderSemismoothResidual`, `ρ₂ = 1`) for
`g(x) = λ ‖x‖₀ + λ₀ ‖B x‖₀ + δ_{[l, u]}(x)` at every cluster point `x* ∈ ω(x⁰) ∩ int(dom g)`. -/
theorem hasOrderSemismoothResidual_fusedZeroMatrixBoxReg
    {O : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {lam lam₀ β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh L₂ : ℝ}
    {B : Matrix (Fin p) (Fin n) ℝ} {l u : EuclideanSpace ℝ (Fin n)}
    {x y d : ℕ → EuclideanSpace ℝ (Fin n)} {γ γTilde σ ς : ℕ → ℝ}
    {H : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {m lSeq : ℕ → ℕ}
    (hlam : 0 ≤ lam) (hlam₀ : 0 ≤ lam₀)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (boxSet l u))
    (hreg : IsCompositeRegular O f (fusedZeroMatrixBoxReg lam lam₀ B l u) L L₂)
    (hrun : IsPGSSNRun O f (fusedZeroMatrixBoxReg lam lam₀ B l u) β α γBar L lTilde τ ϱ ςLow
      ςHigh σLow σHigh x y d γ γTilde σ ς H m lSeq)
    (hbdd : Bornology.IsBounded (Set.range x)) {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : xStar ∈ seqClusterSet x)
    (hxStar_int : xStar ∈ interior (effDom (fusedZeroMatrixBoxReg lam lam₀ B l u))) :
    HasOrderSemismoothResidual O f (fusedZeroMatrixBoxReg lam lam₀ B l u) lTilde τ xStar := by
  let g := fusedZeroMatrixBoxReg lam lam₀ B l u
  obtain ⟨ε, hε, _, _, hcd, hpt, KJ, hJ_lip, _⟩ :=
    prop_exam_proxmap_fusedZeroMatrixBoxReg hlam hlam₀ h0 hreg hrun hbdd hxStar hxStar_int
  have hτ_lt : τ < 1 := (isPGSSNConstants_iff.1 (isPGSSNRun_iff.1 hrun).1).2.2.2.2.2.2.1
  let R := pgResidualStar f g lTilde
  rw [hasOrderSemismoothResidual_iff]
  refine ⟨ε / 2, half_pos hε, (KJ : ℝ) + 1, by positivity, 1, ⟨hτ_lt.le, le_rfl⟩,
    fun z hz w hw Jz hJz ↦ ?_⟩
  have hcb_sub : Metric.closedBall xStar (ε / 2) ⊆ Metric.ball xStar ε :=
    Metric.closedBall_subset_ball (by linarith)
  have hz_ball : z ∈ Metric.ball xStar ε := hcb_sub hz.1
  rw [(hpt z hz_ball).1, Set.mem_singleton_iff] at hJz; subst hJz
  let S := Metric.closedBall z ‖w - z‖ ∩ Metric.closedBall xStar (ε / 2)
  have hdiff : ∀ u ∈ S, DifferentiableAt ℝ R u := fun u hu ↦
    (hcd.contDiffAt (Metric.isOpen_ball.mem_nhds (hcb_sub hu.2))).differentiableAt one_ne_zero
  have hbd : ∀ u ∈ S, ‖fderiv ℝ R u - fderiv ℝ R z‖ ≤ (KJ : ℝ) * ‖w - z‖ := fun u hu ↦ by
    have h1 := hJ_lip.dist_le_mul u (hcb_sub hu.2) z hz_ball
    rw [dist_eq_norm, dist_eq_norm] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu.1) KJ.coe_nonneg)
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le' hdiff hbd
    ((convex_closedBall z ‖w - z‖).inter (convex_closedBall xStar (ε / 2)))
    ⟨Metric.mem_closedBall_self (norm_nonneg _), hz.1⟩
    ⟨by simp [Metric.mem_closedBall, dist_eq_norm], hw.1⟩
  rw [show ‖w - z‖ ^ (1 + (1 : ℝ)) = ‖w - z‖ ^ 2 by norm_num]; nlinarith [hmv, sq_nonneg ‖w - z‖]

/-- Specialization of `isProxRegularObjective_fusedZeroMatrixBoxReg` to `fusedZeroBoxReg`
(`forwardDiffMatrix n`). -/
theorem isProxRegularObjective_fusedZeroBoxReg {lam₀ lam : ℝ} (hlam₀ : 0 ≤ lam₀) (hlam : 0 ≤ lam)
    (l u : EuclideanSpace ℝ (Fin n)) (L : ℝ) :
    IsProxRegularObjective (fusedZeroBoxReg lam₀ lam l u) L := by
  rw [fusedZeroBoxReg_eq_fusedZeroMatrixBoxReg]
  exact isProxRegularObjective_fusedZeroMatrixBoxReg hlam hlam₀ (forwardDiffMatrix n) l u L

/-- Specialization of Proposition 5.2(ii) to `fusedZeroBoxReg`. -/
theorem prop_exam_proxmap_fusedZeroBoxReg
    {O : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {lam₀ lam β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh L₂ : ℝ}
    {l u : EuclideanSpace ℝ (Fin n)}
    {x y d : ℕ → EuclideanSpace ℝ (Fin n)} {γ γTilde σ ς : ℕ → ℝ}
    {H : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {m lSeq : ℕ → ℕ}
    (hlam₀ : 0 ≤ lam₀) (hlam : 0 ≤ lam)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (boxSet l u))
    (hreg : IsCompositeRegular O f (fusedZeroBoxReg lam₀ lam l u) L L₂)
    (hrun : IsPGSSNRun O f (fusedZeroBoxReg lam₀ lam l u) β α γBar L lTilde τ ϱ ςLow ςHigh σLow
      σHigh x y d γ γTilde σ ς H m lSeq)
    (hbdd : Bornology.IsBounded (Set.range x)) {xBar : EuclideanSpace ℝ (Fin n)}
    (hxBar : xBar ∈ seqClusterSet x)
    (hxBar_int : xBar ∈ interior (effDom (fusedZeroBoxReg lam₀ lam l u))) :
    ∃ ε > (0 : ℝ), ∃ KH : ℝ≥0,
      Metric.ball xBar ε ⊆ O ∧
      ContDiffOn ℝ 1 (pgResidualStar f (fusedZeroBoxReg lam₀ lam l u) lTilde)
        (Metric.ball xBar ε) ∧
      (∀ z ∈ Metric.ball xBar ε,
        clarkeJacobian (pgResidualStar f (fusedZeroBoxReg lam₀ lam l u) lTilde) z =
          {fderiv ℝ (pgResidualStar f (fusedZeroBoxReg lam₀ lam l u) lTilde) z} ∧
        ∃ HStar : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
          fbeGenHessian f (fusedZeroBoxReg lam₀ lam l u) lTilde⁻¹ z = {HStar} ∧
          HStar = lTilde • (hessianShift f lTilde⁻¹ z).comp
            (ContinuousLinearMap.id ℝ _ -
              (fderiv ℝ (proxSelection (fusedZeroBoxReg lam₀ lam l u) lTilde⁻¹)
                (z - lTilde⁻¹ • gradient f z)).comp (hessianShift f lTilde⁻¹ z))) ∧
      ∃ KJ : ℝ≥0,
        LipschitzOnWith KJ
          (fderiv ℝ (pgResidualStar f (fusedZeroBoxReg lam₀ lam l u) lTilde))
          (Metric.ball xBar ε) ∧
        LipschitzOnWith KH
          (fun z ↦ lTilde • (hessianShift f lTilde⁻¹ z).comp
            (ContinuousLinearMap.id ℝ _ -
              (fderiv ℝ (proxSelection (fusedZeroBoxReg lam₀ lam l u) lTilde⁻¹)
                (z - lTilde⁻¹ • gradient f z)).comp (hessianShift f lTilde⁻¹ z)))
          (Metric.ball xBar ε) := by
  rw [fusedZeroBoxReg_eq_fusedZeroMatrixBoxReg] at hreg hrun hxBar_int ⊢
  exact prop_exam_proxmap_fusedZeroMatrixBoxReg hlam hlam₀ h0 hreg hrun hbdd hxBar hxBar_int

/-- Condition `(C1)` specialized to `fusedZeroBoxReg`. -/
theorem hasCalmGenHessian_fusedZeroBoxReg
    {O : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {lam₀ lam β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh L₂ : ℝ}
    {l u : EuclideanSpace ℝ (Fin n)}
    {x y d : ℕ → EuclideanSpace ℝ (Fin n)} {γ γTilde σ ς : ℕ → ℝ}
    {H : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {m lSeq : ℕ → ℕ}
    (hlam₀ : 0 ≤ lam₀) (hlam : 0 ≤ lam)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (boxSet l u))
    (hreg : IsCompositeRegular O f (fusedZeroBoxReg lam₀ lam l u) L L₂)
    (hrun : IsPGSSNRun O f (fusedZeroBoxReg lam₀ lam l u) β α γBar L lTilde τ ϱ ςLow ςHigh σLow
      σHigh x y d γ γTilde σ ς H m lSeq)
    (hbdd : Bornology.IsBounded (Set.range x)) {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : xStar ∈ seqClusterSet x)
    (hxStar_int : xStar ∈ interior (effDom (fusedZeroBoxReg lam₀ lam l u))) :
    HasCalmGenHessian O f (fusedZeroBoxReg lam₀ lam l u) lTilde τ xStar := by
  rw [fusedZeroBoxReg_eq_fusedZeroMatrixBoxReg] at hreg hrun hxStar_int ⊢
  exact hasCalmGenHessian_fusedZeroMatrixBoxReg hlam hlam₀ h0 hreg hrun hbdd hxStar hxStar_int

/-- Condition `(C3)` specialized to `fusedZeroBoxReg`. -/
theorem hasOrderSemismoothResidual_fusedZeroBoxReg
    {O : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {lam₀ lam β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh L₂ : ℝ}
    {l u : EuclideanSpace ℝ (Fin n)}
    {x y d : ℕ → EuclideanSpace ℝ (Fin n)} {γ γTilde σ ς : ℕ → ℝ}
    {H : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {m lSeq : ℕ → ℕ}
    (hlam₀ : 0 ≤ lam₀) (hlam : 0 ≤ lam)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (boxSet l u))
    (hreg : IsCompositeRegular O f (fusedZeroBoxReg lam₀ lam l u) L L₂)
    (hrun : IsPGSSNRun O f (fusedZeroBoxReg lam₀ lam l u) β α γBar L lTilde τ ϱ ςLow ςHigh σLow
      σHigh x y d γ γTilde σ ς H m lSeq)
    (hbdd : Bornology.IsBounded (Set.range x)) {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : xStar ∈ seqClusterSet x)
    (hxStar_int : xStar ∈ interior (effDom (fusedZeroBoxReg lam₀ lam l u))) :
    HasOrderSemismoothResidual O f (fusedZeroBoxReg lam₀ lam l u) lTilde τ xStar := by
  rw [fusedZeroBoxReg_eq_fusedZeroMatrixBoxReg] at hreg hrun hxStar_int ⊢
  exact hasOrderSemismoothResidual_fusedZeroMatrixBoxReg hlam hlam₀ h0 hreg hrun hbdd hxStar
    hxStar_int

end PropExamProxmap

end Papers.arxiv_2509_05765
