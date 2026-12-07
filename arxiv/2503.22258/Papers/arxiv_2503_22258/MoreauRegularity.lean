/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Habring, Alexander Falk, Martin
   Zach, Thomas Pock, "Diffusion at Absolute Zero: Langevin Sampling using Successive Moreau
   Envelopes [journal paper]", arXiv:2503.22258v3, https://arxiv.org/abs/2503.22258. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import Papers.arxiv_2503_22258.Defs

import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Regularity, Measurability, and Growth of Moreau Envelopes (`arXiv:2503.22258`)

Formalizes the Moreau envelope and proximal regularity results from §3, §4.1, and Appendix A of
Habring, Falk, Zach, and Pock (*Diffusion at Absolute Zero: Langevin Sampling using Successive
Moreau Envelopes*, `arXiv:2503.22258`):

1. **Nonconvexity contraction** (`lemma:non-convexity`, `main.tex:359-385`):
   $\mathrm{NC}(M_H^t) \le \mathrm{NC}(H)$ and $\mathrm{NC}(H) = 0 \iff H$ convex.
2. **Weak convexity implications** (`remark:ass`, `main.tex:411-446`): local Lipschitzness,
   global continuity, local boundedness of $\partial G$ on balls, nonemptiness and closedness of
   $\mathrm{prox}_{tG}(x)$, joint continuity of $(x, t) \mapsto M_G^t(x)$ on
   $\mathbb{R}^d \times (0, \infty)$, convergence $M_G^t(x) \to G(x)$ as $t \to 0^+$, Effros
   measurability of $\mathrm{prox}_{tG}$, and Borel measurability of `proxSel` and `dazDrift`.
3. **Small-$t$ proximal and gradient regularity** (`lemma:prox_time_cont`,
   `lemma:Moreau_diffble_small_t`, `lemma:moreau_nabla_lipschitz`, `main.tex:481-495`,
   `1601-1668`): for $0 < t < 1 / \rho_G$, single-valuedness, Lipschitzness with constant
   $(1 - \rho_G t)^{-1}$, joint continuity in $(x, t)$, Fréchet differentiability of $M_G^t$, and
   gradient Lipschitz constant $(2 - \rho_G t) / (t (1 - \rho_G t))$.
4. **Asymptotic linear growth and proper Gibbs normalization** (`lemma:U_linear_growth`,
   `main.tex:1814-1841`, `remark:ass` item 3): linear lower bound under convexity outside a ball
   and integrability of $\exp(-U^t)$ for all $t \ge 0$.

## Main declarations

* `Papers.«arxiv-2503.22258».nonconvexity_moreauEnv_le`,
  `Papers.«arxiv-2503.22258».nonconvexity_eq_zero_iff` (`lemma:non-convexity`, Remark on p. 6).
* `Papers.«arxiv-2503.22258».locallyLipschitz_of_isWeaklyConvex`,
  `Papers.«arxiv-2503.22258».continuous_of_isWeaklyConvex`,
  `Papers.«arxiv-2503.22258».regSubdiff_bdd_on_closedBall_of_isWeaklyConvex`,
  `Papers.«arxiv-2503.22258».nonempty_proxSet_of_continuous_bddBelow`,
  `Papers.«arxiv-2503.22258».isClosed_proxSet_of_continuous`,
  `Papers.«arxiv-2503.22258».continuousOn_moreauEnv_of_continuous_bddBelow`,
  `Papers.«arxiv-2503.22258».continuous_moreauEnv_of_continuous_bddBelow`,
  `Papers.«arxiv-2503.22258».tendsto_moreauEnv_zero_of_continuous_bddBelow`,
  `Papers.«arxiv-2503.22258».isEffrosMeasurable_proxSet_of_continuous`,
  `Papers.«arxiv-2503.22258».measurable_proxSel`, `Papers.«arxiv-2503.22258».proxSel_mem`,
  `Papers.«arxiv-2503.22258».measurable_dazDrift`.
* `Papers.«arxiv-2503.22258».proxSet_eq_singleton_small_t`,
  `Papers.«arxiv-2503.22258».lipschitzWith_proxSel_small_t`,
  `Papers.«arxiv-2503.22258».continuousOn_proxSel_small_t`,
  `Papers.«arxiv-2503.22258».hasGradientAt_moreauEnv_small_t`,
  `Papers.«arxiv-2503.22258».lipschitzWith_gradient_moreauEnv_small_t`.
* `Papers.«arxiv-2503.22258».linear_growth_of_convexOutsideBall`,
  `Papers.«arxiv-2503.22258».integrable_exp_neg_dazPotential`,
  `Papers.«arxiv-2503.22258».isProbabilityMeasure_gibbsMeasure_dazPotential`,
  `Papers.«arxiv-2503.22258».gibbsNormalizer_dazPotential_pos`.

## Source correspondence

* `main.tex:359-385` (Lemma 4.1 and Remark 4.2)
* `main.tex:411-446` (Remark 4.4)
* `main.tex:481-495`, `1601-1668` (Lemma 4.6, Lemma 4.7, Corollary 4.8)
* `main.tex:1814-1841` (Lemma A.1)
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real RealInnerProductSpace

namespace Papers.arxiv_2503_22258

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-! ### 1. Nonconvexity Contraction (`lemma:non-convexity`) -/

section Nonconvexity

private lemma norm_sq_convex_combo_le {d : ℕ} (u v : Euc(d)) {a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) : ‖a • u + (1 - a) • v‖ ^ 2 ≤ a * ‖u‖ ^ 2 + (1 - a) * ‖v‖ ^ 2 := by
  have hb0 : 0 ≤ 1 - a := sub_nonneg.mpr ha1
  have h1 : ‖a • u + (1 - a) • v‖ ^ 2 =
      a * ‖u‖ ^ 2 + (1 - a) * ‖v‖ ^ 2 - a * (1 - a) * ‖u - v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha0,
      Real.norm_of_nonneg hb0, mul_pow, mul_pow, real_inner_smul_left, real_inner_smul_right,
      norm_sub_sq_real]
    conv_rhs => rw [← mul_one (a * ‖u‖ ^ 2), ← mul_one ((1 - a) * ‖v‖ ^ 2),
      show (1 : ℝ) = a + (1 - a) by ring]
    ring
  nlinarith [mul_nonneg ha0 hb0, sq_nonneg ‖u - v‖]

private lemma moreauEnv_le_add_div_of_nonempty {d : ℕ} {H : Euc(d) → ℝ} {t : ℝ} (ht : 0 < t)
    (hne : ∀ z, (proxSet H t z).Nonempty) (z w : Euc(d)) :
    moreauEnv H t z ≤ H w + ‖z - w‖ ^ 2 / (2 * t) := by
  obtain ⟨p, hp⟩ := hne z
  rw [moreauEnv_eq_of_mem_proxSet ht hp]
  exact add_div_le_of_mem_proxSet ht hp w

/-- **Nonconvexity contraction** (`lemma:non-convexity`, `main.tex:359-380`): if $t > 0$ and
$\mathrm{prox}_{t H}(x)$ is nonempty for all $x \in \mathbb{R}^d$, then
$\mathrm{NC}(M_H^t) \le \mathrm{NC}(H)$. -/
theorem nonconvexity_moreauEnv_le {d : ℕ} {H : Euc(d) → ℝ} {t : ℝ} (ht : 0 < t)
    (hne : ∀ x, (proxSet H t x).Nonempty) : nonconvexity (moreauEnv H t) ≤ nonconvexity H := by
  rw [nonconvexity_def]
  refine iSup_le fun x ↦ iSup_le fun y ↦ iSup_le fun a ↦ ?_
  let p : Euc(d) := (hne x).some
  let q : Euc(d) := (hne y).some
  have hp : p ∈ proxSet H t x := (hne x).some_mem
  have hq : q ∈ proxSet H t y := (hne y).some_mem
  have hmx : moreauEnv H t x = H p + ‖x - p‖ ^ 2 / (2 * t) := moreauEnv_eq_of_mem_proxSet ht hp
  have hmy : moreauEnv H t y = H q + ‖y - q‖ ^ 2 / (2 * t) := moreauEnv_eq_of_mem_proxSet ht hq
  let xa : Euc(d) := (a : ℝ) • x + (1 - (a : ℝ)) • y
  let pa : Euc(d) := (a : ℝ) • p + (1 - (a : ℝ)) • q
  have hma : moreauEnv H t xa ≤ H pa + ‖xa - pa‖ ^ 2 / (2 * t) :=
    moreauEnv_le_add_div_of_nonempty ht hne xa pa
  have hdiff : xa - pa = (a : ℝ) • (x - p) + (1 - (a : ℝ)) • (y - q) := by
    dsimp only [xa, pa]; module
  have hsq : ‖xa - pa‖ ^ 2 ≤ (a : ℝ) * ‖x - p‖ ^ 2 + (1 - (a : ℝ)) * ‖y - q‖ ^ 2 := by
    rw [hdiff]
    exact norm_sq_convex_combo_le (x - p) (y - q) a.2.1 a.2.2
  have hdiv : ‖xa - pa‖ ^ 2 / (2 * t) ≤
      (a : ℝ) * (‖x - p‖ ^ 2 / (2 * t)) + (1 - (a : ℝ)) * (‖y - q‖ ^ 2 / (2 * t)) := by
    have h2t : (0 : ℝ) < 2 * t := by positivity
    calc ‖xa - pa‖ ^ 2 / (2 * t)
        ≤ ((a : ℝ) * ‖x - p‖ ^ 2 + (1 - (a : ℝ)) * ‖y - q‖ ^ 2) / (2 * t) :=
          div_le_div_of_nonneg_right hsq h2t.le
      _ = (a : ℝ) * (‖x - p‖ ^ 2 / (2 * t)) + (1 - (a : ℝ)) * (‖y - q‖ ^ 2 / (2 * t)) := by
          ring
  have hineq :
      moreauEnv H t xa - (a : ℝ) * moreauEnv H t x - (1 - (a : ℝ)) * moreauEnv H t y ≤
        H pa - (a : ℝ) * H p - (1 - (a : ℝ)) * H q := by
    rw [hmx, hmy]; linarith
  have hreal :
      ((moreauEnv H t xa - (a : ℝ) * moreauEnv H t x -
          (1 - (a : ℝ)) * moreauEnv H t y : ℝ) : EReal) ≤
        ((H pa - (a : ℝ) * H p - (1 - (a : ℝ)) * H q : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.2 hineq
  have hsup : ((H pa - (a : ℝ) * H p - (1 - (a : ℝ)) * H q : ℝ) : EReal) ≤ nonconvexity H := by
    rw [nonconvexity_def]
    exact (le_iSup (fun b : Icc (0 : ℝ) 1 ↦
      ((H ((b : ℝ) • p + (1 - (b : ℝ)) • q) - (b : ℝ) * H p -
        (1 - (b : ℝ)) * H q : ℝ) : EReal)) a).trans
      (le_iSup₂ (f := fun u v : Euc(d) ↦ ⨆ b : Icc (0 : ℝ) 1,
        ((H ((b : ℝ) • u + (1 - (b : ℝ)) • v) - (b : ℝ) * H u -
          (1 - (b : ℝ)) * H v : ℝ) : EReal)) p q)
  exact hreal.trans hsup

/-- A function $H : \mathbb{R}^d \to \mathbb{R}$ satisfies $\mathrm{NC}(H) = 0$ if and only if
$H$ is convex on $\mathbb{R}^d$ (Remark, `main.tex:381-385`). -/
theorem nonconvexity_eq_zero_iff {d : ℕ} {H : Euc(d) → ℝ} :
    nonconvexity H = 0 ↔ ConvexOn ℝ Set.univ H := by
  constructor
  · intro h0
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have ha1 : a ≤ 1 := by linarith
    have hb_eq : b = 1 - a := by linarith
    let a₀ : Icc (0 : ℝ) 1 := ⟨a, ha, ha1⟩
    have hle : ((H (a • x + (1 - a) • y) - a * H x - (1 - a) * H y : ℝ) : EReal) ≤
        nonconvexity H := by
      rw [nonconvexity_def]
      exact (le_iSup (fun t : Icc (0 : ℝ) 1 ↦
        ((H ((t : ℝ) • x + (1 - (t : ℝ)) • y) - (t : ℝ) * H x -
          (1 - (t : ℝ)) * H y : ℝ) : EReal)) a₀).trans
        (le_iSup₂ (f := fun u v : Euc(d) ↦ ⨆ t : Icc (0 : ℝ) 1,
          ((H ((t : ℝ) • u + (1 - (t : ℝ)) • v) - (t : ℝ) * H u -
            (1 - (t : ℝ)) * H v : ℝ) : EReal)) x y)
    rw [h0] at hle
    have hreal : H (a • x + (1 - a) • y) - a * H x - (1 - a) * H y ≤ 0 :=
      EReal.coe_le_coe_iff.1 hle
    rw [hb_eq]; linarith
  · intro hconv
    refine le_antisymm ?_ (nonconvexity_nonneg H)
    rw [nonconvexity_def]
    refine iSup_le fun x ↦ iSup_le fun y ↦ iSup_le fun a ↦ ?_
    have hc := hconv.2 (mem_univ x) (mem_univ y) a.2.1 (sub_nonneg.2 a.2.2) (by ring)
    simp only [smul_eq_mul] at hc
    exact EReal.coe_le_coe_iff.2 (by linarith)

end Nonconvexity

/-! ### 2. Weak Convexity, Continuity, Proximal Existence, and Measurability -/

section WeakConvexityAndMeasurability

/-- Any weakly convex function $G : \mathbb{R}^d \to \mathbb{R}$ is locally Lipschitz continuous
(`remark:ass` item 1, `main.tex:424-427`). -/
theorem locallyLipschitz_of_isWeaklyConvex {d : ℕ} {ρG : ℝ} {G : Euc(d) → ℝ}
    (hG : NonsmoothOptimization.IsWeaklyConvex ρG G) : LocallyLipschitz G := by
  have hconv : ConvexOn ℝ Set.univ (fun x ↦ G x + (ρG / 2) * ‖x‖ ^ 2) :=
    NonsmoothOptimization.isWeaklyConvex_iff.1 hG
  have hloc := hconv.locallyLipschitz
  intro x
  obtain ⟨K₁, U, hUx, hLipU⟩ := hloc x
  let K₂ : ℝ≥0 := ⟨|ρG| * (‖x‖ + 1), by positivity⟩
  refine ⟨K₁ + K₂, U ∩ Metric.closedBall x 1,
    Filter.inter_mem hUx (Metric.closedBall_mem_nhds x one_pos),
    lipschitzOnWith_iff_dist_le_mul.2 fun y hy z hz ↦ ?_⟩
  have hU_dist := hLipU.dist_le_mul y hy.1 z hz.1
  have hq_dist : dist ((ρG / 2) * ‖y‖ ^ 2) ((ρG / 2) * ‖z‖ ^ 2) ≤
      (K₂ : ℝ) * dist y z := by
    rw [Real.dist_eq, show (ρG / 2) * ‖y‖ ^ 2 - (ρG / 2) * ‖z‖ ^ 2 =
        (ρG / 2) * ((‖y‖ - ‖z‖) * (‖y‖ + ‖z‖)) by ring,
      abs_mul, abs_mul, abs_div, abs_two]
    have hy_norm : ‖y‖ ≤ ‖x‖ + 1 := by
      have := Metric.mem_closedBall.1 hy.2
      rw [dist_eq_norm] at this
      calc ‖y‖ = ‖(y - x) + x‖ := by abel_nf
        _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
        _ ≤ 1 + ‖x‖ := by linarith
        _ = ‖x‖ + 1 := add_comm _ _
    have hz_norm : ‖z‖ ≤ ‖x‖ + 1 := by
      have := Metric.mem_closedBall.1 hz.2
      rw [dist_eq_norm] at this
      calc ‖z‖ = ‖(z - x) + x‖ := by abel_nf
        _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
        _ ≤ 1 + ‖x‖ := by linarith
        _ = ‖x‖ + 1 := add_comm _ _
    have hsum : |‖y‖ + ‖z‖| ≤ 2 * (‖x‖ + 1) := by
      rw [abs_of_nonneg (add_nonneg (norm_nonneg y) (norm_nonneg z))]
      linarith
    have hsub : |‖y‖ - ‖z‖| ≤ dist y z := by
      rw [dist_eq_norm]; exact abs_norm_sub_norm_le y z
    calc (|ρG| / 2) * (|‖y‖ - ‖z‖| * |‖y‖ + ‖z‖|)
        ≤ (|ρG| / 2) * (dist y z * (2 * (‖x‖ + 1))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hsub hsum (abs_nonneg _) dist_nonneg) (by positivity)
      _ = (K₂ : ℝ) * dist y z := by
          change (|ρG| / 2) * (dist y z * (2 * (‖x‖ + 1))) = (|ρG| * (‖x‖ + 1)) * dist y z
          ring
  have hG_dist : dist (G y) (G z) ≤ ((K₁ + K₂ : ℝ≥0) : ℝ) * dist y z := by
    rw [Real.dist_eq, show G y - G z =
        (G y + (ρG / 2) * ‖y‖ ^ 2 - (G z + (ρG / 2) * ‖z‖ ^ 2)) -
          ((ρG / 2) * ‖y‖ ^ 2 - (ρG / 2) * ‖z‖ ^ 2) by ring]
    refine (abs_sub _ _).trans ?_
    rw [← Real.dist_eq, ← Real.dist_eq, NNReal.coe_add]
    linarith
  exact hG_dist

/-- Every weakly convex function $G : \mathbb{R}^d \to \mathbb{R}$ is globally continuous
(`remark:ass` item 1, `main.tex:426-427`). -/
theorem continuous_of_isWeaklyConvex {d : ℕ} {ρG : ℝ} {G : Euc(d) → ℝ}
    (hG : NonsmoothOptimization.IsWeaklyConvex ρG G) : Continuous G :=
  (locallyLipschitz_of_isWeaklyConvex hG).continuous

/-- Local boundedness of the regular subdifferential $\partial G$ on every closed ball for any
weakly convex function (`remark:ass` item 1, `main.tex:419-428`). -/
theorem regSubdiff_bdd_on_closedBall_of_isWeaklyConvex {d : ℕ} {ρG : ℝ} {G : Euc(d) → ℝ}
    (hG : NonsmoothOptimization.IsWeaklyConvex ρG G) (R : ℝ) :
    ∃ C > (0 : ℝ), ∀ x ∈ Metric.closedBall (0 : Euc(d)) R, ∀ v ∈ regSubdiff G x, ‖v‖ ≤ C := by
  let R' : ℝ := max R 0 + 1
  obtain ⟨L, hLpos, hLip⟩ :=
    PaperLib.Optimization.FirstOrder.exists_lipschitzOnWith_of_locallyLipschitz_of_isCompact
      (locallyLipschitz_of_isWeaklyConvex hG) (isCompact_closedBall (0 : Euc(d)) R')
  refine ⟨(L : ℝ), hLpos, fun x hx v hv ↦ ?_⟩
  by_cases hv0 : v = 0
  · subst hv0; simp [hLpos.le]
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have hxR' : x ∈ Metric.closedBall (0 : Euc(d)) R' :=
    Metric.closedBall_subset_closedBall (by dsimp [R']; linarith [le_max_left R 0]) hx
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [mem_regSubdiff_iff] at hv
  obtain ⟨δ, hδ, hsub⟩ := hv ε hε
  let s : ℝ := min (1 / 2) (δ / 2) / ‖v‖
  have hspos : 0 < s := by positivity
  let y : Euc(d) := x + s • v
  have hyx : y - x = s • v := by simp [y]
  have hnorm_yx : ‖y - x‖ = min (1 / 2) (δ / 2) := by
    rw [hyx, norm_smul, Real.norm_of_nonneg hspos.le]
    dsimp [s]
    exact div_mul_cancel₀ _ hvpos.ne'
  have hy_lt : ‖y - x‖ < δ := by
    rw [hnorm_yx]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ)
  have hy_ball : y ∈ Metric.closedBall (0 : Euc(d)) R' := by
    rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    have hnorm_le1 : ‖y - x‖ ≤ 1 := by
      rw [hnorm_yx]; exact (min_le_left _ _).trans (by norm_num)
    calc ‖y‖ = ‖x + (y - x)‖ := by abel_nf
      _ ≤ ‖x‖ + ‖y - x‖ := norm_add_le _ _
      _ ≤ R + 1 := by linarith
      _ ≤ R' := by dsimp [R']; linarith [le_max_left R 0]
  have hG_lip : G y - G x ≤ (L : ℝ) * ‖y - x‖ := by
    have hd := hLip.dist_le_mul y hy_ball x hxR'
    rw [Real.dist_eq, dist_eq_norm] at hd
    exact (le_abs_self _).trans hd
  have hsub_y := hsub y hy_lt
  have hinner : ⟪v, y - x⟫ = s * ‖v‖ ^ 2 := by
    rw [hyx, inner_smul_right, real_inner_self_eq_norm_sq]
  rw [hinner] at hsub_y
  have hdiv_s : s * ‖v‖ ^ 2 - ε * (s * ‖v‖) ≤ (L : ℝ) * (s * ‖v‖) := by
    have hsv : ‖y - x‖ = s * ‖v‖ := by
      rw [hyx, norm_smul, Real.norm_of_nonneg hspos.le]
    rw [hsv] at hG_lip hsub_y
    linarith
  have hmul : ‖v‖ * (s * ‖v‖) ≤ (L + ε) * (s * ‖v‖) := by linarith
  exact le_of_mul_le_mul_right hmul (mul_pos hspos hvpos)

/-- Nonemptiness of $\mathrm{prox}_{tG}(x)$ for continuous bounded-below $G$ and $t > 0$
(`remark:ass` item 2, `main.tex:429`). -/
theorem nonempty_proxSet_of_continuous_bddBelow {d : ℕ} {G : Euc(d) → ℝ} {c t : ℝ}
    (hG : Continuous G) (hc : ∀ y, c ≤ G y) (ht : 0 < t) (x : Euc(d)) :
    (proxSet G t x).Nonempty := by
  let φ : Euc(d) → ℝ := fun y ↦ G y + ‖x - y‖ ^ 2 / (2 * t)
  have hφ_cont : Continuous φ :=
    hG.add (((continuous_const.sub continuous_id).norm.pow 2).div_const _)
  let R : ℝ := √(2 * t * max 0 (G x - c)) + 1
  have hRpos : 0 < R := by positivity
  obtain ⟨p, hpK, hpmin⟩ := (isCompact_closedBall x R).exists_isMinOn
    ⟨x, Metric.mem_closedBall_self hRpos.le⟩ hφ_cont.continuousOn
  refine ⟨p, (mem_proxSet_iff ht).2 ((isMinOn_univ_iff).2 fun y ↦ ?_)⟩
  by_cases hy : y ∈ Metric.closedBall x R
  · exact hpmin hy
  · have hy_gt : R < ‖x - y‖ := by
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, not_le] at hy
      exact hy
    have hsq_gt : 2 * t * max 0 (G x - c) < ‖x - y‖ ^ 2 := by
      have h1 : √(2 * t * max 0 (G x - c)) < ‖x - y‖ := by dsimp [R] at hy_gt; linarith
      have h0 : 0 ≤ 2 * t * max 0 (G x - c) := by positivity
      calc 2 * t * max 0 (G x - c) = √(2 * t * max 0 (G x - c)) ^ 2 := (Real.sq_sqrt h0).symm
        _ < ‖x - y‖ ^ 2 := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) (by norm_num)
    have hdiv_gt : G x - c < ‖x - y‖ ^ 2 / (2 * t) := by
      have hmax : G x - c < ‖x - y‖ ^ 2 / (2 * t) :=
        (le_max_right 0 (G x - c)).trans_lt ((lt_div_iff₀' (by positivity)).2 hsq_gt)
      exact hmax
    have hpx : φ p ≤ G x := by
      have := hpmin (Metric.mem_closedBall_self hRpos.le)
      simpa [φ] using this
    have hcy : G x < φ y := by
      dsimp [φ]; linarith [hc y]
    exact hpx.trans hcy.le

/-- Closedness of $\mathrm{prox}_{tG}(x)$ for continuous $G$ and $t > 0$. -/
theorem isClosed_proxSet_of_continuous {d : ℕ} {G : Euc(d) → ℝ} {t : ℝ} (hG : Continuous G)
    (ht : 0 < t) (x : Euc(d)) : IsClosed (proxSet G t x) := by
  have heq : proxSet G t x = ⋂ y : Euc(d),
      {p : Euc(d) | G p + ‖x - p‖ ^ 2 / (2 * t) ≤ G y + ‖x - y‖ ^ 2 / (2 * t)} := by
    ext p
    rw [mem_proxSet_iff ht, isMinOn_univ_iff, Set.mem_iInter]
    rfl
  rw [heq]
  refine isClosed_iInter fun y ↦ isClosed_le ?_ continuous_const
  exact hG.add (((continuous_const.sub continuous_id).norm.pow 2).div_const _)

/-- Joint continuity of $(x, t) \mapsto M_G^t(x)$ on $\mathbb{R}^d \times (0, \infty)$ for
continuous bounded-below $G$. -/
theorem continuousOn_moreauEnv_of_continuous_bddBelow {d : ℕ} {G : Euc(d) → ℝ} {c : ℝ}
    (hG : Continuous G) (hc : ∀ y, c ≤ G y) :
    ContinuousOn (fun q : Euc(d) × ℝ ↦ moreauEnv G q.2 q.1) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
  intro q₀ hq₀
  rcases q₀ with ⟨x₀, t₀⟩
  have ht₀ : 0 < t₀ := hq₀.2
  refine ContinuousAt.continuousWithinAt ?_
  let K : Set (Euc(d) × ℝ) := Metric.closedBall x₀ 1 ×ˢ Set.Icc (t₀ / 2) (2 * t₀)
  have hK_nhds : K ∈ 𝓝 (x₀, t₀) :=
    prod_mem_nhds (Metric.closedBall_mem_nhds x₀ one_pos)
      (Icc_mem_nhds (by linarith) (by linarith))
  let R₁ : ℝ := √(2 * (2 * t₀) * max 0 (G x₀ - c + 1 / t₀))
  have hR₁_nn : 0 ≤ R₁ := Real.sqrt_nonneg _
  have hprox_bd : ∀ q ∈ K, ∀ p ∈ proxSet G q.2 q.1, ‖q.1 - p‖ ≤ R₁ := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩ p hp
    have htpos : 0 < t := lt_of_lt_of_le (half_pos ht₀) ht.1
    have hx_norm : ‖x - x₀‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    have hm1 : moreauEnv G t x ≤ G x₀ + ‖x - x₀‖ ^ 2 / (2 * t) :=
      moreauEnv_le_add_div hc htpos x x₀
    have hm2 : c + ‖x - p‖ ^ 2 / (2 * t) ≤ moreauEnv G t x := by
      rw [moreauEnv_eq_of_mem_proxSet htpos hp]
      linarith [hc p]
    have hdiv_le : ‖x - x₀‖ ^ 2 / (2 * t) ≤ 1 / t₀ := by
      calc ‖x - x₀‖ ^ 2 / (2 * t) ≤ 1 ^ 2 / (2 * (t₀ / 2)) :=
            div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hx_norm 2)
              (by positivity) (by linarith [ht.1])
        _ = 1 / t₀ := by field_simp
    have hsq_le : ‖x - p‖ ^ 2 ≤ R₁ ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      have h1 : ‖x - p‖ ^ 2 / (2 * t) ≤ max 0 (G x₀ - c + 1 / t₀) :=
        (by linarith : ‖x - p‖ ^ 2 / (2 * t) ≤ G x₀ - c + 1 / t₀).trans (le_max_right _ _)
      calc ‖x - p‖ ^ 2 = (2 * t) * (‖x - p‖ ^ 2 / (2 * t)) := by field_simp
        _ ≤ (2 * (2 * t₀)) * max 0 (G x₀ - c + 1 / t₀) :=
          mul_le_mul (by linarith [ht.2]) h1 (by positivity) (by positivity)
    exact (abs_le_of_sq_le_sq' hsq_le hR₁_nn).2
  let C : ℝ := (2 + 2 * R₁) / t₀ + 2 * R₁ ^ 2 / t₀ ^ 2
  have hC_nn : 0 ≤ C := by positivity
  have hdiff_le : ∀ q ∈ K, ∀ q' ∈ K,
      moreauEnv G q'.2 q'.1 - moreauEnv G q.2 q.1 ≤
        C * (‖q'.1 - q.1‖ + |q'.2 - q.2|) := by
    intro q hq q' hq'
    have htpos : 0 < q.2 := lt_of_lt_of_le (half_pos ht₀) hq.2.1
    have ht'pos : 0 < q'.2 := lt_of_lt_of_le (half_pos ht₀) hq'.2.1
    obtain ⟨p, hp⟩ := nonempty_proxSet_of_continuous_bddBelow hG hc htpos q.1
    have hm := moreauEnv_eq_of_mem_proxSet htpos hp
    have hm' := moreauEnv_le_add_div hc ht'pos q'.1 p
    have hxp : ‖q.1 - p‖ ≤ R₁ := hprox_bd q hq p hp
    have hxx' : ‖q'.1 - q.1‖ ≤ 2 := by
      have h1 := Metric.mem_closedBall.1 hq.1
      have h2 := Metric.mem_closedBall.1 hq'.1
      rw [dist_eq_norm] at h1 h2
      calc ‖q'.1 - q.1‖ = ‖(q'.1 - x₀) - (q.1 - x₀)‖ := by abel_nf
        _ ≤ ‖q'.1 - x₀‖ + ‖q.1 - x₀‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add h2 h1
        _ = 2 := by norm_num
    have hx'p : ‖q'.1 - p‖ ≤ 2 + R₁ := by
      calc ‖q'.1 - p‖ = ‖(q'.1 - q.1) + (q.1 - p)‖ := by abel_nf
        _ ≤ ‖q'.1 - q.1‖ + ‖q.1 - p‖ := norm_add_le _ _
        _ ≤ 2 + R₁ := add_le_add hxx' hxp
    have hterm1 : (‖q'.1 - p‖ ^ 2 - ‖q.1 - p‖ ^ 2) / (2 * q'.2) ≤
        ((2 + 2 * R₁) / t₀) * ‖q'.1 - q.1‖ := by
      have hnum : ‖q'.1 - p‖ ^ 2 - ‖q.1 - p‖ ^ 2 ≤ (2 + 2 * R₁) * ‖q'.1 - q.1‖ := by
        have hsub : |‖q'.1 - p‖ - ‖q.1 - p‖| ≤ ‖q'.1 - q.1‖ := by
          rw [show q'.1 - q.1 = (q'.1 - p) - (q.1 - p) by abel]
          exact abs_norm_sub_norm_le _ _
        have hdiff_pos : ‖q'.1 - p‖ - ‖q.1 - p‖ ≤ ‖q'.1 - q.1‖ := (le_abs_self _).trans hsub
        have hsum_nn : 0 ≤ ‖q'.1 - p‖ + ‖q.1 - p‖ := by positivity
        calc ‖q'.1 - p‖ ^ 2 - ‖q.1 - p‖ ^ 2
            = (‖q'.1 - p‖ - ‖q.1 - p‖) * (‖q'.1 - p‖ + ‖q.1 - p‖) := by ring
          _ ≤ ‖q'.1 - q.1‖ * (2 + 2 * R₁) := by
              nlinarith [norm_nonneg (q'.1 - q.1)]
          _ = (2 + 2 * R₁) * ‖q'.1 - q.1‖ := mul_comm _ _
      calc (‖q'.1 - p‖ ^ 2 - ‖q.1 - p‖ ^ 2) / (2 * q'.2)
          ≤ ((2 + 2 * R₁) * ‖q'.1 - q.1‖) / (2 * q'.2) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ ((2 + 2 * R₁) * ‖q'.1 - q.1‖) / t₀ := by
            gcongr; linarith [hq'.2.1]
        _ = ((2 + 2 * R₁) / t₀) * ‖q'.1 - q.1‖ := by ring
    have hterm2 : ‖q.1 - p‖ ^ 2 * (q.2 - q'.2) / (2 * q.2 * q'.2) ≤
        (2 * R₁ ^ 2 / t₀ ^ 2) * |q'.2 - q.2| := by
      have hnum : ‖q.1 - p‖ ^ 2 * (q.2 - q'.2) ≤ R₁ ^ 2 * |q'.2 - q.2| := by
        have h1 : q.2 - q'.2 ≤ |q'.2 - q.2| := by rw [abs_sub_comm]; exact le_abs_self _
        have h2 : ‖q.1 - p‖ ^ 2 ≤ R₁ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxp 2
        nlinarith [abs_nonneg (q'.2 - q.2), sq_nonneg ‖q.1 - p‖]
      have hden : t₀ ^ 2 / 2 ≤ 2 * q.2 * q'.2 := by nlinarith [hq.2.1, hq'.2.1]
      calc ‖q.1 - p‖ ^ 2 * (q.2 - q'.2) / (2 * q.2 * q'.2)
          ≤ (R₁ ^ 2 * |q'.2 - q.2|) / (2 * q.2 * q'.2) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ (R₁ ^ 2 * |q'.2 - q.2|) / (t₀ ^ 2 / 2) := by gcongr
        _ = (2 * R₁ ^ 2 / t₀ ^ 2) * |q'.2 - q.2| := by ring
    have hsplit : ‖q'.1 - p‖ ^ 2 / (2 * q'.2) - ‖q.1 - p‖ ^ 2 / (2 * q.2) =
        (‖q'.1 - p‖ ^ 2 - ‖q.1 - p‖ ^ 2) / (2 * q'.2) +
          ‖q.1 - p‖ ^ 2 * (q.2 - q'.2) / (2 * q.2 * q'.2) := by
      field_simp; ring
    calc moreauEnv G q'.2 q'.1 - moreauEnv G q.2 q.1
        ≤ (G p + ‖q'.1 - p‖ ^ 2 / (2 * q'.2)) - (G p + ‖q.1 - p‖ ^ 2 / (2 * q.2)) := by linarith
      _ = ‖q'.1 - p‖ ^ 2 / (2 * q'.2) - ‖q.1 - p‖ ^ 2 / (2 * q.2) := by ring
      _ = (‖q'.1 - p‖ ^ 2 - ‖q.1 - p‖ ^ 2) / (2 * q'.2) +
            ‖q.1 - p‖ ^ 2 * (q.2 - q'.2) / (2 * q.2 * q'.2) := hsplit
      _ ≤ ((2 + 2 * R₁) / t₀) * ‖q'.1 - q.1‖ + (2 * R₁ ^ 2 / t₀ ^ 2) * |q'.2 - q.2| :=
          add_le_add hterm1 hterm2
      _ ≤ C * (‖q'.1 - q.1‖ + |q'.2 - q.2|) := by
          have h_eq : C * (‖q'.1 - q.1‖ + |q'.2 - q.2|) =
              ((2 + 2 * R₁) / t₀ * ‖q'.1 - q.1‖ + (2 * R₁ ^ 2 / t₀ ^ 2) * |q'.2 - q.2|) +
                ((2 + 2 * R₁) / t₀ * |q'.2 - q.2| + (2 * R₁ ^ 2 / t₀ ^ 2) * ‖q'.1 - q.1‖) := by
            dsimp [C]; ring
          have h_rem : 0 ≤ (2 + 2 * R₁) / t₀ * |q'.2 - q.2| +
              (2 * R₁ ^ 2 / t₀ ^ 2) * ‖q'.1 - q.1‖ := by positivity
          linarith
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (g := fun q : Euc(d) × ℝ ↦ C * (‖q.1 - x₀‖ + |q.2 - t₀|))
    (.of_forall fun _ ↦ dist_nonneg) ?_ ?_
  · filter_upwards [hK_nhds] with q hq
    rw [Real.dist_eq, abs_le]
    refine ⟨?_, ?_⟩
    · have h := hdiff_le q hq (x₀, t₀) ⟨Metric.mem_closedBall_self zero_le_one, by linarith,
        by linarith⟩
      dsimp only at h
      rw [norm_sub_rev x₀ q.1, abs_sub_comm t₀ q.2] at h
      linarith
    · exact hdiff_le (x₀, t₀) ⟨Metric.mem_closedBall_self zero_le_one, by linarith,
        by linarith⟩ q hq
  · have hc : Continuous fun q : Euc(d) × ℝ ↦ C * (‖q.1 - x₀‖ + |q.2 - t₀|) := by fun_prop
    simpa using hc.tendsto (x₀, t₀)

/-- Spatial continuity of `moreauEnv G t` for fixed $t > 0$ and continuous bounded-below $G$. -/
theorem continuous_moreauEnv_of_continuous_bddBelow {d : ℕ} {G : Euc(d) → ℝ} {c t : ℝ}
    (hG : Continuous G) (hc : ∀ y, c ≤ G y) (ht : 0 < t) : Continuous (moreauEnv G t) := by
  have hcomp : Continuous (fun x : Euc(d) ↦ (x, t)) := continuous_id.prodMk continuous_const
  exact (continuousOn_moreauEnv_of_continuous_bddBelow hG hc).comp_continuous hcomp
    fun x ↦ ⟨mem_univ x, ht⟩

/-- Zero-$t$ pointwise convergence $\lim_{t \to 0^+} M_G^t(x) = G(x)$ for continuous bounded-below
$G$ (Preliminaries, `main.tex:227`). -/
theorem tendsto_moreauEnv_zero_of_continuous_bddBelow {d : ℕ} {G : Euc(d) → ℝ} {c : ℝ}
    (hG : Continuous G) (hc : ∀ y, c ≤ G y) (x : Euc(d)) :
    Tendsto (fun t ↦ moreauEnv G t x) (𝓝[>] 0) (𝓝 (G x)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hG_bd⟩ := Metric.continuousAt_iff.1 hG.continuousAt ε hε
  let M₀ : ℝ := max 1 (G x - c)
  have hM₀ : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨δ ^ 2 / (2 * M₀), by positivity, fun t ht_pos hdist ↦ ?_⟩
  have ht : 0 < t := mem_Ioi.1 ht_pos
  have ht_lt : t < δ ^ 2 / (2 * M₀) := by simpa [Real.dist_eq, abs_of_pos ht] using hdist
  obtain ⟨p, hp⟩ := nonempty_proxSet_of_continuous_bddBelow hG hc ht x
  have hm := moreauEnv_eq_of_mem_proxSet ht hp
  have hle : moreauEnv G t x ≤ G x := moreauEnv_le_self hc t x
  have hxp_sq : ‖x - p‖ ^ 2 < δ ^ 2 := by
    have h1 : ‖x - p‖ ^ 2 / (2 * t) ≤ M₀ := by
      have : ‖x - p‖ ^ 2 / (2 * t) ≤ G x - c := by linarith [hc p]
      exact this.trans (le_max_right _ _)
    calc ‖x - p‖ ^ 2 = (2 * t) * (‖x - p‖ ^ 2 / (2 * t)) := by field_simp
      _ ≤ (2 * t) * M₀ := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ < 2 * (δ ^ 2 / (2 * M₀)) * M₀ := by gcongr
      _ = δ ^ 2 := by field_simp
  have hp_dist : dist p x < δ := by
    rw [dist_comm, dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hδ.le hxp_sq
  have hGp_gt : G x - ε < G p := by
    have := hG_bd hp_dist
    rw [Real.dist_eq] at this
    linarith [(abs_lt.1 this).1]
  have hm_gt : G x - ε < moreauEnv G t x := by
    have hnn : 0 ≤ ‖x - p‖ ^ 2 / (2 * t) := by positivity
    linarith
  rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by linarith, by linarith⟩

/-- Effros measurability of the set-valued proximal map `proxSet G t` for continuous $G$ and
$t > 0$. -/
theorem isEffrosMeasurable_proxSet_of_continuous {d : ℕ} {G : Euc(d) → ℝ} {t : ℝ}
    (hG : Continuous G) (ht : 0 < t) : IsEffrosMeasurable (proxSet G t) := by
  have hclosed_cpt : ∀ K : Set (Euc(d)), IsCompact K →
      IsClosed {x : Euc(d) | (proxSet G t x ∩ K).Nonempty} := fun K hK ↦ by
    rw [← isSeqClosed_iff_isClosed]
    intro xn pn hx_mem hx_lim
    choose p hp_prox hpK using hx_mem
    obtain ⟨a, haK, φ, hφ_mono, hpφ⟩ := hK.isSeqCompact hpK
    refine ⟨a, ?_, haK⟩
    rw [mem_proxSet_iff ht, isMinOn_univ_iff]
    intro y
    have hle_n : ∀ n : ℕ, G (p (φ n)) + ‖xn (φ n) - p (φ n)‖ ^ 2 / (2 * t) ≤
        G y + ‖xn (φ n) - y‖ ^ 2 / (2 * t) := fun n ↦
      add_div_le_of_mem_proxSet ht (hp_prox (φ n)) y
    have hlhs : Tendsto (fun n ↦ G (p (φ n)) + ‖xn (φ n) - p (φ n)‖ ^ 2 / (2 * t))
        atTop (𝓝 (G a + ‖pn - a‖ ^ 2 / (2 * t))) := by
      have hxφ := hx_lim.comp hφ_mono.tendsto_atTop
      exact (hG.continuousAt.tendsto.comp hpφ).add
        ((((hxφ.sub hpφ).norm.pow 2).div_const _))
    have hrhs : Tendsto (fun n ↦ G y + ‖xn (φ n) - y‖ ^ 2 / (2 * t))
        atTop (𝓝 (G y + ‖pn - y‖ ^ 2 / (2 * t))) := by
      have hxφ := hx_lim.comp hφ_mono.tendsto_atTop
      exact tendsto_const_nhds.add ((((hxφ.sub tendsto_const_nhds).norm.pow 2).div_const _))
    exact le_of_tendsto_of_tendsto hlhs hrhs (.of_forall hle_n)
  rw [MeasureTheory.isEffrosMeasurable_iff]
  intro U hU
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Euc(d))
  have : Countable D := hDc.to_subtype
  let I := {q : D × ℕ | Metric.closedBall q.1.1 ((q.2 + 1 : ℝ)⁻¹) ⊆ U}
  have hU_eq : U = ⋃ q : I, Metric.closedBall q.1.1.1 ((q.1.2 + 1 : ℝ)⁻¹) := by
    ext y
    constructor
    · intro hy
      obtain ⟨r, hrpos, hrU⟩ := Metric.isOpen_iff.1 hU y hy
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hrpos)
      have hn_pos : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
      obtain ⟨z, hzB, hzD⟩ := hDd.inter_open_nonempty (Metric.ball y ((n + 1 : ℝ)⁻¹))
        Metric.isOpen_ball ⟨y, Metric.mem_ball_self hn_pos⟩
      have hsub : Metric.closedBall z ((n + 1 : ℝ)⁻¹) ⊆ U := by
        intro w hw
        refine hrU (Metric.mem_ball.2 ?_)
        have hwy := (dist_triangle w z y).trans_lt
          (add_lt_add_of_le_of_lt (Metric.mem_closedBall.1 hw)
            (by simpa [dist_comm] using Metric.mem_ball.1 hzB))
        have hn' : (n + 1 : ℝ)⁻¹ + (n + 1 : ℝ)⁻¹ < r := by
          have : 1 / ((n : ℝ) + 1) < r / 2 := hn
          linarith [show (n + 1 : ℝ)⁻¹ = 1 / ((n : ℝ) + 1) by ring]
        exact hwy.trans hn'
      refine Set.mem_iUnion.2 ⟨⟨(⟨z, hzD⟩, n), hsub⟩, ?_⟩
      exact Metric.mem_closedBall.2 (by simpa [dist_comm] using (Metric.mem_ball.1 hzB).le)
    · intro hy
      obtain ⟨q, hq⟩ := Set.mem_iUnion.1 hy
      exact q.2 hq
  have hpre : SetValuedMap.preimage (proxSet G t) U =
      ⋃ q : I, SetValuedMap.preimage (proxSet G t)
        (Metric.closedBall q.1.1.1 ((q.1.2 + 1 : ℝ)⁻¹)) := by
    conv_lhs => rw [hU_eq]
    exact SetValuedMap.preimage_iUnion (proxSet G t) _
  rw [hpre]
  refine MeasurableSet.iUnion fun q ↦ (hclosed_cpt _ (isCompact_closedBall _ _)).measurableSet

/-- Borel measurability of `proxSel G t` for continuous bounded-below $G$ and $t > 0$. -/
theorem measurable_proxSel {d : ℕ} {G : Euc(d) → ℝ} {c t : ℝ} (hG : Continuous G)
    (hc : ∀ y, c ≤ G y) (ht : 0 < t) : Measurable (proxSel G t) :=
  (measurable_proxSel_and_mem (nonempty_proxSet_of_continuous_bddBelow hG hc ht)
    (isClosed_proxSet_of_continuous hG ht)
    (isEffrosMeasurable_proxSet_of_continuous hG ht)).1

/-- Pointwise proximal membership `proxSel G t x ∈ proxSet G t x` for continuous bounded-below
$G$ and $t > 0$. -/
theorem proxSel_mem {d : ℕ} {G : Euc(d) → ℝ} {c t : ℝ} (hG : Continuous G)
    (hc : ∀ y, c ≤ G y) (ht : 0 < t) (x : Euc(d)) : proxSel G t x ∈ proxSet G t x :=
  (measurable_proxSel_and_mem (nonempty_proxSet_of_continuous_bddBelow hG hc ht)
    (isClosed_proxSet_of_continuous hG ht)
    (isEffrosMeasurable_proxSet_of_continuous hG ht)).2 x

/-- Borel measurability of the DAZ drift vector field `dazDrift F G t` for any $F$, continuous
bounded-below $G$, and $t > 0$. -/
theorem measurable_dazDrift {d : ℕ} (F : Euc(d) → ℝ) {G : Euc(d) → ℝ} {c t : ℝ}
    (hG : Continuous G) (hc : ∀ y, c ≤ G y) (ht : 0 < t) : Measurable (dazDrift F G t) := by
  have hgF : Measurable (gradient F) := TauCeti.measurable_gradient F
  have hprox : Measurable (proxSel G t) := measurable_proxSel hG hc ht
  change Measurable (fun x ↦ gradient F x + t⁻¹ • (x - proxSel G t x))
  exact hgF.add ((measurable_id.sub hprox).const_smul t⁻¹)

end WeakConvexityAndMeasurability

/-! ### 3. Small-$t$ Proximal and Gradient Regularity (`lemma:prox_time_cont`–`4.8`) -/

section SmallTRegularity

private lemma mem_regSubdiff_add_half_norm_sq {d : ℕ} {G : Euc(d) → ℝ} (ρG : ℝ) {p v : Euc(d)}
    (hv : v ∈ regSubdiff G p) :
    v + ρG • p ∈ regSubdiff (fun z ↦ G z + (ρG / 2) * ‖z‖ ^ 2) p := by
  rw [mem_regSubdiff_iff] at hv ⊢
  intro ε hε
  obtain ⟨δ₁, hδ₁, hsub⟩ := hv (ε / 2) (half_pos hε)
  have hq : HasGradientAt (fun z : Euc(d) ↦ (ρG / 2) * ‖z‖ ^ 2 + (0 : ℝ)) (ρG • p) p :=
    TauCeti.hasGradientAt_mul_norm_sq_add ρG 0 p
  have hq' : HasGradientAt (fun z : Euc(d) ↦ (ρG / 2) * ‖z‖ ^ 2) (ρG • p) p := by
    simpa using hq
  have h_ev := (hasGradientAt_iff_hasFDerivAt.1 hq').isLittleO.bound (half_pos hε)
  obtain ⟨δ₂, hδ₂, hq_bd⟩ := Metric.eventually_nhds_iff.1 h_ev
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy ↦ ?_⟩
  have h1 := hsub y (hy.trans_le (min_le_left _ _))
  have h2 := (neg_le_abs _).trans (hq_bd (by
    rw [dist_eq_norm]; exact hy.trans_le (min_le_right _ _)))
  rw [InnerProductSpace.toDual_apply_apply] at h2
  have hin : ⟪v + ρG • p, y - p⟫ = ⟪v, y - p⟫ + ⟪ρG • p, y - p⟫ := inner_add_left _ _ _
  linarith

private lemma inner_prox_sub_le_of_isWeaklyConvex {d : ℕ} {ρG : ℝ} {G : Euc(d) → ℝ}
    (hG : NonsmoothOptimization.IsWeaklyConvex ρG G) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    {x₁ x₂ p₁ p₂ : Euc(d)} (hp₁ : p₁ ∈ proxSet G t₁ x₁) (hp₂ : p₂ ∈ proxSet G t₂ x₂) :
    0 ≤ ⟪t₁⁻¹ • (x₁ - p₁) - t₂⁻¹ • (x₂ - p₂), p₁ - p₂⟫ + ρG * ‖p₁ - p₂‖ ^ 2 := by
  have hGtilde : ConvexOn ℝ Set.univ (fun z ↦ G z + (ρG / 2) * ‖z‖ ^ 2) :=
    NonsmoothOptimization.isWeaklyConvex_iff.1 hG
  have hv₁ := mem_regSubdiff_add_half_norm_sq ρG (smul_sub_mem_regSubdiff_of_mem_proxSet ht₁ hp₁)
  have hv₂ := mem_regSubdiff_add_half_norm_sq ρG (smul_sub_mem_regSubdiff_of_mem_proxSet ht₂ hp₂)
  have hmono := inner_sub_nonneg_of_convexOutsideBall (ConvexOn.convexOutsideBall hGtilde (-1))
    (by linarith [norm_nonneg p₁]) (by linarith [norm_nonneg p₂]) hv₁ hv₂
  rw [show (t₁⁻¹ • (x₁ - p₁) + ρG • p₁) - (t₂⁻¹ • (x₂ - p₂) + ρG • p₂) =
      (t₁⁻¹ • (x₁ - p₁) - t₂⁻¹ • (x₂ - p₂)) + ρG • (p₁ - p₂) by module,
    inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hmono
  exact hmono

/-- When $G$ is $\rho_G$-weakly convex and $0 < t$ with $\rho_G t < 1$, $\mathrm{prox}_{tG}(x)$
is a singleton `{proxSel G t x}` (`remark:ass` item 1, `main.tex:418-419`). -/
theorem proxSet_eq_singleton_small_t {d : ℕ} {ρG : ℝ} {G : Euc(d) → ℝ}
    (hG : NonsmoothOptimization.IsWeaklyConvex ρG G) {t : ℝ} (ht0 : 0 < t)
    (hρt : 0 < 1 - ρG * t) (x : Euc(d)) : proxSet G t x = {proxSel G t x} := by
  have hcont : Continuous G := continuous_of_isWeaklyConvex hG
  have htnn : 0 < Real.toNNReal t := Real.toNNReal_pos.2 ht0
  have hργ : 0 < 1 - ρG * ((Real.toNNReal t : ℝ≥0) : ℝ) := by
    simpa [Real.coe_toNNReal t ht0.le] using hρt
  obtain ⟨p, hp, huniq⟩ :=
    NonsmoothOptimization.existsUnique_mem_moreauYosidaResolvent_of_isWeaklyConvex
      hG hcont htnn hργ x
  have hsingle : proxSet G t x = {p} := by
    ext q
    rw [mem_singleton_iff]
    exact ⟨fun hq ↦ huniq q hq, fun hq ↦ hq ▸ hp⟩
  rw [proxSel_eq_of_proxSet_eq_singleton hsingle]
  exact hsingle

/-- Identification of `proxSel G t x` with `TauCeti.proximalMap` for $0 < t$ with
$\rho_G t < 1$. -/
theorem proxSel_eq_proximalMap_small_t {d : ℕ} {ρG : ℝ} {G : Euc(d) → ℝ}
    (hG : NonsmoothOptimization.IsWeaklyConvex ρG G) {t : ℝ} (ht0 : 0 < t)
    (hρt : 0 < 1 - ρG * t) (x : Euc(d)) :
    proxSel G t x = TauCeti.proximalMap (fun z ↦ (G z : EReal)) (Real.toNNReal t) x := by
  have hcont : Continuous G := continuous_of_isWeaklyConvex hG
  have htnn : 0 < Real.toNNReal t := Real.toNNReal_pos.2 ht0
  have hργ : 0 < 1 - ρG * ((Real.toNNReal t : ℝ≥0) : ℝ) := by
    simpa [Real.coe_toNNReal t ht0.le] using hρt
  have hmem := NonsmoothOptimization.proximalMap_mem_moreauYosidaResolvent_of_isWeaklyConvex
    hG hcont htnn hργ x
  change TauCeti.proximalMap (fun z ↦ (G z : EReal)) (Real.toNNReal t) x ∈ proxSet G t x at hmem
  rw [proxSet_eq_singleton_small_t hG ht0 hρt x, mem_singleton_iff] at hmem
  exact hmem.symm

/-- For $0 < t$ with $\rho_G t < 1$, `proxSel G t` is globally Lipschitz with constant
$(1 - \rho_G t)^{-1}$ (`lemma:prox_time_cont`, `main.tex:481-484, 1622-1640`). -/
theorem lipschitzWith_proxSel_small_t {d : ℕ} {ρG : ℝ} {G : Euc(d) → ℝ}
    (hG : NonsmoothOptimization.IsWeaklyConvex ρG G) {t : ℝ} (ht0 : 0 < t)
    (hρt : 0 < 1 - ρG * t) :
    LipschitzWith (Real.toNNReal (1 - ρG * t)⁻¹) (proxSel G t) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal _ (inv_nonneg.2 hρt.le), dist_eq_norm, dist_eq_norm]
  have hpx : proxSel G t x ∈ proxSet G t x := by
    rw [proxSet_eq_singleton_small_t hG ht0 hρt x]; exact mem_singleton _
  have hpy : proxSel G t y ∈ proxSet G t y := by
    rw [proxSet_eq_singleton_small_t hG ht0 hρt y]; exact mem_singleton _
  have hineq := inner_prox_sub_le_of_isWeaklyConvex hG ht0 ht0 hpx hpy
  set p := proxSel G t x
  set q := proxSel G t y
  have hcomb :
      0 ≤ t⁻¹ * (⟪x - y, p - q⟫ - ‖p - q‖ ^ 2) + ρG * ‖p - q‖ ^ 2 := by
    have heq : t⁻¹ • (x - p) - t⁻¹ • (y - q) = t⁻¹ • ((x - y) - (p - q)) := by module
    rw [heq, real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq] at hineq
    exact hineq
  have hmul : (1 - ρG * t) * ‖p - q‖ ^ 2 ≤ ⟪x - y, p - q⟫ := by
    have := mul_le_mul_of_nonneg_left hcomb ht0.le
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul] at this
    linarith
  have hcs : (1 - ρG * t) * ‖p - q‖ ^ 2 ≤ ‖x - y‖ * ‖p - q‖ :=
    hmul.trans (real_inner_le_norm (x - y) (p - q))
  by_cases hpq : ‖p - q‖ = 0
  · rw [hpq]; positivity
  have hnorm_pos : 0 < ‖p - q‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hpq)
  have h1 : (1 - ρG * t) * ‖p - q‖ ≤ ‖x - y‖ :=
    le_of_mul_le_mul_right (by linarith [sq ‖p - q‖]) hnorm_pos
  exact (le_inv_mul_iff₀ hρt).2 h1

/-- Joint continuity of $(x, t) \mapsto \mathrm{prox}_{t G}(x)$ on
$\mathbb{R}^d \times (0, 1 / \rho_G)$ (`lemma:prox_time_cont`, `main.tex:481-484, 1605-1620`). -/
theorem continuousOn_proxSel_small_t {d : ℕ} {ρG : ℝ} {G : Euc(d) → ℝ} (hρG : 0 < ρG)
    (hG : NonsmoothOptimization.IsWeaklyConvex ρG G) :
    ContinuousOn (fun q : Euc(d) × ℝ ↦ proxSel G q.2 q.1)
      (Set.univ ×ˢ Set.Ioo (0 : ℝ) (1 / ρG)) := by
  rintro ⟨x₀, t₀⟩ ⟨_, ht₀_pos, ht₀_lt⟩
  dsimp only at ht₀_pos ht₀_lt ⊢
  have ht₀_small : 0 < 1 - ρG * t₀ := by
    have : ρG * t₀ < 1 := (lt_div_iff₀' hρG).1 ht₀_lt
    linarith
  let p₀ := proxSel G t₀ x₀
  have hp₀ : p₀ ∈ proxSet G t₀ x₀ := by
    rw [proxSet_eq_singleton_small_t hG ht₀_pos ht₀_small x₀]; exact mem_singleton _
  refine ContinuousAt.continuousWithinAt ?_
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hmem : ∀ᶠ q : Euc(d) × ℝ in 𝓝 (x₀, t₀),
      q.2 ∈ Set.Ioo (t₀ / 2) ((t₀ + 1 / ρG) / 2) := by
    refine (continuous_snd.continuousAt.eventually ?_)
    exact Ioo_mem_nhds (by linarith) (by linarith)
  let c : ℝ := 1 - ρG * ((t₀ + 1 / ρG) / 2)
  have hc_pos : 0 < c := by
    have : (t₀ + 1 / ρG) / 2 < 1 / ρG := by linarith
    have : ρG * ((t₀ + 1 / ρG) / 2) < 1 := (lt_div_iff₀' hρG).1 this
    dsimp [c]; linarith
  have h_bd : ∀ q : Euc(d) × ℝ, q.2 ∈ Set.Ioo (t₀ / 2) ((t₀ + 1 / ρG) / 2) →
      dist (proxSel G q.2 q.1) p₀ ≤
        c⁻¹ * (‖q.1 - x₀‖ + |q.2 - t₀| / t₀ * ‖x₀ - p₀‖) := by
    rintro ⟨x, t⟩ ⟨ht_lo, ht_hi⟩
    dsimp only at ht_lo ht_hi ⊢
    have ht_pos : 0 < t := (half_pos ht₀_pos).trans ht_lo
    have hc_le : c ≤ 1 - ρG * t := by
      have hmul : ρG * t < ρG * ((t₀ + 1 / ρG) / 2) := mul_lt_mul_of_pos_left ht_hi hρG
      dsimp [c]; linarith
    have hρt : 0 < 1 - ρG * t := hc_pos.trans_le hc_le
    let p := proxSel G t x
    have hp : p ∈ proxSet G t x := by
      rw [proxSet_eq_singleton_small_t hG ht_pos hρt x]; exact mem_singleton _
    have hineq := inner_prox_sub_le_of_isWeaklyConvex hG ht_pos ht₀_pos hp hp₀
    have hmul : 0 ≤ ⟪(x - p) - (t / t₀) • (x₀ - p₀), p - p₀⟫ + ρG * t * ‖p - p₀‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hineq ht_pos.le
      have hvec : t • (t⁻¹ • (x - p) - t₀⁻¹ • (x₀ - p₀)) = (x - p) - (t / t₀) • (x₀ - p₀) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul, smul_smul, div_eq_mul_inv]
      rwa [mul_zero, mul_add, ← real_inner_smul_left, hvec, ← mul_assoc, mul_comm t ρG] at h1
    have hrew : (x - p) - (t / t₀) • (x₀ - p₀) =
        ((x - x₀) + (1 - t / t₀) • (x₀ - p₀)) - (p - p₀) := by module
    rw [hrew, inner_sub_left, real_inner_self_eq_norm_sq] at hmul
    have hquad : (1 - ρG * t) * ‖p - p₀‖ ^ 2 ≤ ⟪(x - x₀) + (1 - t / t₀) • (x₀ - p₀), p - p₀⟫ := by
      linarith
    have hnorm_rhs : ‖(x - x₀) + (1 - t / t₀) • (x₀ - p₀)‖ ≤
        ‖x - x₀‖ + |t - t₀| / t₀ * ‖x₀ - p₀‖ := by
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul, Real.norm_eq_abs, show 1 - t / t₀ = -(t - t₀) / t₀ by field_simp; ring,
        abs_div, abs_neg, abs_of_pos ht₀_pos]
    have hcs : c * ‖p - p₀‖ ^ 2 ≤
        (‖x - x₀‖ + |t - t₀| / t₀ * ‖x₀ - p₀‖) * ‖p - p₀‖ := by
      have hc1 : c * ‖p - p₀‖ ^ 2 ≤ (1 - ρG * t) * ‖p - p₀‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hc_le (sq_nonneg _)
      have h2 := (real_inner_le_norm ((x - x₀) + (1 - t / t₀) • (x₀ - p₀)) (p - p₀)).trans
        (mul_le_mul_of_nonneg_right hnorm_rhs (norm_nonneg (p - p₀)))
      exact hc1.trans (hquad.trans h2)
    rw [dist_eq_norm]
    by_cases hp0 : ‖p - p₀‖ = 0
    · rw [hp0]; positivity
    have hpos : 0 < ‖p - p₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hp0)
    have h1 : c * ‖p - p₀‖ ≤ ‖x - x₀‖ + |t - t₀| / t₀ * ‖x₀ - p₀‖ :=
      le_of_mul_le_mul_right (by linarith [sq ‖p - p₀‖]) hpos
    exact (le_inv_mul_iff₀ hc_pos).2 h1
  have h_tend : Tendsto (fun q : Euc(d) × ℝ ↦ c⁻¹ * (‖q.1 - x₀‖ + |q.2 - t₀| / t₀ * ‖x₀ - p₀‖))
      (𝓝 (x₀, t₀)) (𝓝 0) := by
    have hc0 : Continuous fun q : Euc(d) × ℝ ↦
        c⁻¹ * (‖q.1 - x₀‖ + |q.2 - t₀| / t₀ * ‖x₀ - p₀‖) := by fun_prop
    simpa using hc0.tendsto (x₀, t₀)
  exact ((h_tend.eventually (gt_mem_nhds hε)).and hmem).mono fun q ⟨hqε, hqI⟩ ↦
    (h_bd q hqI).trans_lt hqε

/-- Fréchet differentiability and gradient identity for `moreauEnv G t` when $0 < t$ and
$\rho_G t < 1$ (`lemma:Moreau_diffble_small_t`, `main.tex:485-488, 1641-1668`). -/
theorem hasGradientAt_moreauEnv_small_t {d : ℕ} {ρG : ℝ} {G : Euc(d) → ℝ}
    (hG : NonsmoothOptimization.IsWeaklyConvex ρG G) {t : ℝ} (ht0 : 0 < t)
    (hρt : 0 < 1 - ρG * t) (x : Euc(d)) :
    HasGradientAt (moreauEnv G t) (t⁻¹ • (x - proxSel G t x)) x := by
  have hcont : Continuous G := continuous_of_isWeaklyConvex hG
  have htnn : 0 < Real.toNNReal t := Real.toNNReal_pos.2 ht0
  have hργ : 0 < 1 - ρG * ((Real.toNNReal t : ℝ≥0) : ℝ) := by
    simpa [Real.coe_toNNReal t ht0.le] using hρt
  have hg := NonsmoothOptimization.hasGradientAt_moreauEnvelope_of_isWeaklyConvex
    hG hcont htnn hργ x
  rw [← proxSel_eq_proximalMap_small_t hG ht0 hρt x, Real.coe_toNNReal t ht0.le] at hg
  exact hg

/-- Gradient Lipschitz continuity of `moreauEnv G t` with constant
$\frac{2 - \rho_G t}{t (1 - \rho_G t)}$ for $0 < t$ with $\rho_G t < 1$
(`lemma:moreau_nabla_lipschitz`, `main.tex:489-495`). -/
theorem lipschitzWith_gradient_moreauEnv_small_t {d : ℕ} {ρG : ℝ} {G : Euc(d) → ℝ}
    (hG : NonsmoothOptimization.IsWeaklyConvex ρG G) {t : ℝ} (ht0 : 0 < t)
    (hρt : 0 < 1 - ρG * t) :
    LipschitzWith (Real.toNNReal ((2 - ρG * t) / (t * (1 - ρG * t))))
      (gradient (moreauEnv G t)) := by
  have h2_pos : 0 < 2 - ρG * t := by linarith
  have hL_nn : 0 ≤ (2 - ρG * t) / (t * (1 - ρG * t)) := by positivity
  have hprox_lip := lipschitzWith_proxSel_small_t hG ht0 hρt
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal _ hL_nn, dist_eq_norm, dist_eq_norm,
    (hasGradientAt_moreauEnv_small_t hG ht0 hρt x).gradient,
    (hasGradientAt_moreauEnv_small_t hG ht0 hρt y).gradient]
  have hprox_dist : ‖proxSel G t x - proxSel G t y‖ ≤ (1 - ρG * t)⁻¹ * ‖x - y‖ := by
    have := hprox_lip.dist_le_mul x y
    rwa [Real.coe_toNNReal _ (inv_nonneg.2 hρt.le), dist_eq_norm, dist_eq_norm] at this
  have hrew : t⁻¹ • (x - proxSel G t x) - t⁻¹ • (y - proxSel G t y) =
      t⁻¹ • ((x - y) - (proxSel G t x - proxSel G t y)) := by module
  rw [hrew, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht0.le)]
  have htri : ‖(x - y) - (proxSel G t x - proxSel G t y)‖ ≤
      (1 + (1 - ρG * t)⁻¹) * ‖x - y‖ := by
    calc ‖(x - y) - (proxSel G t x - proxSel G t y)‖
        ≤ ‖x - y‖ + ‖proxSel G t x - proxSel G t y‖ := norm_sub_le _ _
      _ ≤ ‖x - y‖ + (1 - ρG * t)⁻¹ * ‖x - y‖ := add_le_add le_rfl hprox_dist
      _ = (1 + (1 - ρG * t)⁻¹) * ‖x - y‖ := by ring
  have hcoef : t⁻¹ * (1 + (1 - ρG * t)⁻¹) = (2 - ρG * t) / (t * (1 - ρG * t)) := by
    have hden : t * (1 - ρG * t) ≠ 0 := mul_ne_zero ht0.ne' hρt.ne'
    rw [eq_div_iff hden]
    calc t⁻¹ * (1 + (1 - ρG * t)⁻¹) * (t * (1 - ρG * t))
        = (t⁻¹ * t) * ((1 + (1 - ρG * t)⁻¹) * (1 - ρG * t)) := by ring
      _ = 1 * (1 * (1 - ρG * t) + (1 - ρG * t)⁻¹ * (1 - ρG * t)) := by
          rw [inv_mul_cancel₀ ht0.ne', add_mul, one_mul]
      _ = 2 - ρG * t := by rw [inv_mul_cancel₀ hρt.ne']; ring
  calc t⁻¹ * ‖(x - y) - (proxSel G t x - proxSel G t y)‖
      ≤ t⁻¹ * ((1 + (1 - ρG * t)⁻¹) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left htri (inv_nonneg.2 ht0.le)
    _ = ((2 - ρG * t) / (t * (1 - ρG * t))) * ‖x - y‖ := by rw [← mul_assoc, hcoef]

end SmallTRegularity

/-! ### 4. Asymptotic Linear Growth and Proper Gibbs Normalization -/

section LinearGrowthAndGibbs

/-- **Asymptotic linear growth** (`lemma:U_linear_growth`, `main.tex:1814-1841`): if
$H : \mathbb{R}^d \to \mathbb{R}$ is bounded above on every closed ball, convex outside $B_M(0)$
($M > 0$), and satisfies $\int_{\mathbb{R}^d} \exp(-H(x))\,\mathrm{d}x < \infty$, then there exist
$C > 0$ and $R > 2 M$ such that $C \|x\| \le H(x)$ whenever $R \le \|x\|$. -/
theorem linear_growth_of_convexOutsideBall {d : ℕ} {H : Euc(d) → ℝ} {M : ℝ} (hM : 0 < M)
    (hbdd : ∀ r : ℝ, BddAbove (H '' Metric.closedBall (0 : Euc(d)) r))
    (hconv : ConvexOutsideBall M H)
    (hInt : Integrable (fun x : Euc(d) ↦ Real.exp (-H x)) volume) :
    ∃ C > (0 : ℝ), ∃ R > 2 * M, ∀ x : Euc(d), R ≤ ‖x‖ → C * ‖x‖ ≤ H x := by
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨1, one_pos, 2 * M + 1, by linarith, fun x hx ↦ ?_⟩
    have hx0 : ‖x‖ = 0 := by simp [Subsingleton.elim x 0]
    linarith
  let m : ℝ := max 0 (sSup (H '' Metric.closedBall (0 : Euc(d)) (2 * M)))
  have hm_nn : 0 ≤ m := le_max_left _ _
  have hm_ge : ∀ z ∈ Metric.closedBall (0 : Euc(d)) (2 * M), H z ≤ m := fun z hz ↦
    (le_csSup (hbdd (2 * M)) (mem_image_of_mem H hz)).trans (le_max_right _ _)
  have hsub_bdd : ∃ R > 2 * M, ∀ x : Euc(d), R ≤ ‖x‖ → m + 1 < H x := by
    by_contra hnot
    push Not at hnot
    have hvol_ball_pos : 0 < volume (Metric.ball (0 : Euc(d)) (M / 4)) :=
      Metric.measure_ball_pos volume 0 (by positivity)
    have hvol_ball_ne_top : volume (Metric.ball (0 : Euc(d)) (M / 4)) ≠ ⊤ :=
      MeasureTheory.measure_ball_lt_top.ne
    let I_int : ℝ := ∫ x : Euc(d), Real.exp (-H x)
    have hI_nn : 0 ≤ I_int := integral_nonneg fun _ ↦ (Real.exp_pos _).le
    let c₀ : ℝ := Real.exp (-(m + 1)) * (volume (Metric.ball (0 : Euc(d)) (M / 4))).toReal
    have hc₀_pos : 0 < c₀ :=
      mul_pos (Real.exp_pos _) (ENNReal.toReal_pos hvol_ball_pos.ne' hvol_ball_ne_top)
    obtain ⟨N : ℕ, hN⟩ := exists_nat_gt (I_int / c₀)
    let R₀ : ℝ := max (6 * M) (2 * (3 * M + M / 4 + ((N : ℝ) + 1) * (M / 2)))
    have hR₀_ge : 6 * M ≤ R₀ := le_max_left _ _
    obtain ⟨y, hy_norm, hy_le⟩ := hnot R₀ (by linarith)
    have hy_pos : 0 < ‖y‖ := by linarith
    let u : Euc(d) := ‖y‖⁻¹ • y
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hy_pos.le), inv_mul_cancel₀ hy_pos.ne']
    have hu_y : ‖y‖ • u = y := by
      simp [u, smul_smul, hy_pos.ne']
    let center : ℕ → Euc(d) := fun k ↦ (3 * M + M / 4 + (k : ℝ) * (M / 2)) • u
    let B : ℕ → Set (Euc(d)) := fun k ↦ Metric.ball (center k) (M / 4)
    have hB_meas : ∀ k, MeasurableSet (B k) := fun _ ↦ measurableSet_ball
    have hB_disj : Pairwise (fun j k ↦ Disjoint (B j) (B k)) := by
      intro j k hjk
      refine Metric.ball_disjoint_ball ?_
      rw [dist_eq_norm, show center j - center k = (((j : ℝ) - (k : ℝ)) * (M / 2)) • u by
        dsimp [center]; rw [← sub_smul]; congr 1; ring,
        norm_smul, hu_norm, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity :
        0 < M / 2)]
      have hjk_ge : (1 : ℝ) ≤ |(j : ℝ) - (k : ℝ)| := by
        rcases lt_or_gt_of_ne hjk with hlt | hgt
        · have hk1 : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]; linarith
        · have hj1 : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
          rw [abs_of_nonneg (by linarith)]; linarith
      have hmul : M / 2 ≤ |(j : ℝ) - (k : ℝ)| * (M / 2) :=
        le_mul_of_one_le_left (by positivity) hjk_ge
      linarith
    have hB_val : ∀ k ∈ Finset.range N, ∀ z ∈ B k, H z ≤ m + 1 := by
      intro k hk z hz
      have hk_lt : (k : ℝ) < N := by exact_mod_cast Finset.mem_range.1 hk
      let rk : ℝ := 3 * M + M / 4 + (k : ℝ) * (M / 2)
      have hz_dist : ‖z - rk • u‖ < M / 4 := by
        simpa [B, center, rk, Metric.mem_ball, dist_eq_norm] using hz
      let s : ℝ := ⟪z, u⟫
      let w : Euc(d) := z - s • u
      have hw_orth : ⟪w, u⟫ = 0 := by
        dsimp [w, s]
        rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm]
        ring
      have hw_orth' : ⟪u, w⟫ = 0 := by
        rw [real_inner_comm]
        exact hw_orth
      have h_pyth : ‖z - rk • u‖ ^ 2 = (s - rk) ^ 2 + ‖w‖ ^ 2 := by
        have hdecomp : z - rk • u = (s - rk) • u + w := by dsimp [w]; module
        rw [hdecomp, norm_add_sq_real, norm_smul, hu_norm, mul_one, real_inner_smul_left,
          hw_orth', mul_zero, mul_zero, add_zero, Real.norm_eq_abs, sq_abs]
      have hs_rk : |s - rk| < M / 4 := by
        have hsq : (s - rk) ^ 2 < (M / 4) ^ 2 := by
          have : ‖z - rk • u‖ ^ 2 < (M / 4) ^ 2 :=
            pow_lt_pow_left₀ hz_dist (norm_nonneg _) (by norm_num)
          linarith [sq_nonneg ‖w‖]
        exact abs_lt.2 (abs_lt_of_sq_lt_sq' hsq (by positivity))
      have hw_norm : ‖w‖ < M / 4 := by
        have hsq : ‖w‖ ^ 2 < (M / 4) ^ 2 := by
          have : ‖z - rk • u‖ ^ 2 < (M / 4) ^ 2 :=
            pow_lt_pow_left₀ hz_dist (norm_nonneg _) (by norm_num)
          linarith [sq_nonneg (s - rk)]
        exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
      have hs_lo : 3 * M < s := by
        have h1 : rk - M / 4 < s := by linarith [(abs_lt.1 hs_rk).1]
        have hk0 : (0 : ℝ) ≤ (k : ℝ) * (M / 2) := by positivity
        dsimp [rk] at h1; linarith
      have hy_R₀ : R₀ ≤ ‖y‖ := hy_norm
      have hs_hi : s < ‖y‖ / 2 := by
        have h1 : s < rk + M / 4 := by linarith [(abs_lt.1 hs_rk).2]
        have h2 : rk + M / 4 ≤ R₀ / 2 := by
          have hle_R₀ : 2 * (3 * M + M / 4 + ((N : ℝ) + 1) * (M / 2)) ≤ R₀ := le_max_right _ _
          have hk_le : (k : ℝ) * (M / 2) ≤ (N : ℝ) * (M / 2) :=
            mul_le_mul_of_nonneg_right hk_lt.le (by positivity)
          dsimp [rk]
          linarith
        linarith
      have hden_pos : 0 < ‖y‖ - 3 / 2 * M := by
        have : 6 * M ≤ ‖y‖ := (le_max_left _ _).trans hy_R₀
        linarith
      let t : ℝ := (s - 3 / 2 * M) / (‖y‖ - 3 / 2 * M)
      have ht_pos : 0 < t := div_pos (by linarith) hden_pos
      have ht_half : t < 1 / 2 := by
        rw [div_lt_iff₀ hden_pos]
        linarith [hs_hi]
      have h1t_gt : 1 / 2 < 1 - t := by linarith
      have h1t_pos : 0 < 1 - t := by linarith
      let a : Euc(d) := (3 / 2 * M) • u + (1 - t)⁻¹ • w
      have ha_inner : ⟪a, u⟫ = 3 / 2 * M := by
        simp only [a, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
          hu_norm, hw_orth]
        ring
      have ha_lo : M < ‖a‖ := by
        have hcs : |⟪a, u⟫| ≤ ‖a‖ * ‖u‖ := abs_real_inner_le_norm a u
        rw [hu_norm, mul_one, ha_inner, abs_of_pos (by positivity)] at hcs
        linarith
      have ha_hi : ‖a‖ ≤ 2 * M := by
        have hinv : (1 - t)⁻¹ < 2 := by rw [inv_lt_iff_one_lt_mul₀ h1t_pos]; linarith
        have hnu1 : ‖(3 / 2 * M) • u‖ = 3 / 2 * M := by
          rw [norm_smul, hu_norm, mul_one, Real.norm_of_nonneg (by positivity)]
        have hnu2 : ‖(1 - t)⁻¹ • w‖ = (1 - t)⁻¹ * ‖w‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h1t_pos.le)]
        calc ‖a‖ ≤ ‖(3 / 2 * M) • u‖ + ‖(1 - t)⁻¹ • w‖ := norm_add_le _ _
          _ = 3 / 2 * M + (1 - t)⁻¹ * ‖w‖ := by rw [hnu1, hnu2]
          _ ≤ 3 / 2 * M + 2 * (M / 4) := by nlinarith [hw_norm, norm_nonneg w]
          _ = 2 * M := by ring
      have hz_combo : z = (1 - t) • a + t • y := by
        have hcoef : (1 - t) * (3 / 2 * M) + t * ‖y‖ = s := by
          dsimp [t]
          have hden : ‖y‖ - 3 / 2 * M ≠ 0 := hden_pos.ne'
          calc (1 - (s - 3 / 2 * M) / (‖y‖ - 3 / 2 * M)) * (3 / 2 * M) +
                (s - 3 / 2 * M) / (‖y‖ - 3 / 2 * M) * ‖y‖
              = (((‖y‖ - 3 / 2 * M) - (s - 3 / 2 * M)) * (3 / 2 * M) +
                  (s - 3 / 2 * M) * ‖y‖) / (‖y‖ - 3 / 2 * M) := by
                rw [one_sub_div hden]; ring
            _ = s * (‖y‖ - 3 / 2 * M) / (‖y‖ - 3 / 2 * M) := by ring
            _ = s := mul_div_cancel_right₀ s hden
        dsimp [a]
        rw [← hu_y]
        calc z = s • u + w := by dsimp [w]; abel
          _ = ((1 - t) * (3 / 2 * M) + t * ‖y‖) • u + ((1 - t) * (1 - t)⁻¹) • w := by
              rw [hcoef, mul_inv_cancel₀ h1t_pos.ne', one_smul]
          _ = (1 - t) • ((3 / 2 * M) • u + (1 - t)⁻¹ • w) + t • (‖y‖ • u) := by module
      have hy_M : M < ‖y‖ := by
        have : 6 * M ≤ ‖y‖ := (le_max_left _ _).trans hy_R₀
        linarith
      have ha_ball : a ∈ Metric.closedBall (0 : Euc(d)) (2 * M) := by
        rwa [Metric.mem_closedBall, dist_zero_right]
      have hconv_z := hconv ha_lo hy_M h1t_pos.le ht_pos.le (by ring)
      rw [← hz_combo] at hconv_z
      have hHa : H a ≤ m + 1 := (hm_ge a ha_ball).trans (by linarith)
      nlinarith
    have hvol_eq : ∀ k, volume (B k) = volume (Metric.ball (0 : Euc(d)) (M / 4)) := fun k ↦ by
      have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd0⟩⟩
      dsimp [B]
      rw [EuclideanSpace.volume_ball, EuclideanSpace.volume_ball]
    have hUnion_le : ∑ k ∈ Finset.range N, Real.exp (-(m + 1)) * (volume (B k)).toReal ≤ I_int := by
      have hsub_le : ∀ k ∈ Finset.range N,
          Real.exp (-(m + 1)) * (volume (B k)).toReal ≤ ∫ x in B k, Real.exp (-H x) := by
        intro k hk
        have hint_k : IntegrableOn (fun x ↦ Real.exp (-H x)) (B k) volume := hInt.integrableOn
        have hconst_le : ∫ _ in B k, Real.exp (-(m + 1)) ≤ ∫ x in B k, Real.exp (-H x) := by
          refine MeasureTheory.setIntegral_mono_on
            (integrableOn_const (by rw [hvol_eq k]; exact hvol_ball_ne_top)) hint_k (hB_meas k)
            fun z hz ↦ ?_
          exact Real.exp_le_exp.2 (neg_le_neg (hB_val k hk z hz))
        simpa [integral_const, smul_eq_mul, Measure.real, mul_comm] using hconst_le
      have hsum_int : ∑ k ∈ Finset.range N, ∫ x in B k, Real.exp (-H x) =
          ∫ x in (⋃ k ∈ Finset.range N, B k), Real.exp (-H x) :=
        (MeasureTheory.integral_biUnion_finset (Finset.range N) (fun k _ ↦ hB_meas k)
          (fun j _ k _ hjk ↦ hB_disj hjk) (fun _ _ ↦ hInt.integrableOn)).symm
      have hset_le : ∫ x in (⋃ k ∈ Finset.range N, B k), Real.exp (-H x) ≤ I_int :=
        setIntegral_le_integral hInt (.of_forall fun _ ↦ (Real.exp_pos _).le)
      exact (Finset.sum_le_sum hsub_le).trans (hsum_int ▸ hset_le)
    have hN_le : (N : ℝ) * c₀ ≤ I_int := by
      have hsum_eq : ∑ k ∈ Finset.range N, Real.exp (-(m + 1)) * (volume (B k)).toReal =
          (N : ℝ) * c₀ := by
        simp only [hvol_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rfl
      linarith
    have hN_lt : I_int < (N : ℝ) * c₀ := (div_lt_iff₀ hc₀_pos).1 hN
    linarith
  obtain ⟨R, hR2M, hHR⟩ := hsub_bdd
  have hR_pos : 0 < R := by linarith
  refine ⟨R⁻¹, inv_pos.2 hR_pos, R, hR2M, fun x hx ↦ ?_⟩
  rcases eq_or_lt_of_le hx with h_eq | h_lt
  · rw [← h_eq, inv_mul_cancel₀ hR_pos.ne']
    linarith [hHR x hx]
  · have hx_pos : 0 < ‖x‖ := hR_pos.trans h_lt
    let u : Euc(d) := ‖x‖⁻¹ • x
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
    let yR : Euc(d) := R • u
    let yM : Euc(d) := (2 * M) • u
    have hyR_norm : ‖yR‖ = R := by
      rw [norm_smul, hu_norm, mul_one, Real.norm_of_nonneg hR_pos.le]
    have hyM_norm : ‖yM‖ = 2 * M := by
      rw [norm_smul, hu_norm, mul_one, Real.norm_of_nonneg (by positivity)]
    have hden_pos : 0 < ‖x‖ - 2 * M := by linarith
    let lam : ℝ := (R - 2 * M) / (‖x‖ - 2 * M)
    have hlam_pos : 0 < lam := div_pos (by linarith) hden_pos
    have hlam_lt : lam < 1 := (div_lt_one hden_pos).2 (by linarith)
    have hyR_combo : yR = (1 - lam) • yM + lam • x := by
      have hx_u : x = ‖x‖ • u := by simp [u, smul_smul, hx_pos.ne']
      have hcoef : (1 - lam) * (2 * M) + lam * ‖x‖ = R := by
        dsimp [lam]; field_simp [hden_pos.ne']; ring
      calc yR = R • u := rfl
        _ = ((1 - lam) * (2 * M) + lam * ‖x‖) • u := by rw [hcoef]
        _ = (1 - lam) • ((2 * M) • u) + lam • (‖x‖ • u) := by module
        _ = (1 - lam) • yM + lam • x := by rw [← hx_u]
    have hyM_M : M < ‖yM‖ := by linarith
    have hx_M : M < ‖x‖ := by linarith
    have hconv_yR := hconv hyM_M hx_M (sub_nonneg.2 hlam_lt.le) hlam_pos.le (by ring)
    rw [← hyR_combo] at hconv_yR
    have hHyR : m + 1 < H yR := hHR yR hyR_norm.ge
    have hHyM : H yM ≤ m := hm_ge yM (by rw [Metric.mem_closedBall, dist_zero_right, hyM_norm])
    have hlam_Hx : 1 < lam * (H x - m) := by nlinarith
    have hHx_lb : (‖x‖ - 2 * M) / (R - 2 * M) < H x - m := by
      have h1 : lam⁻¹ < H x - m := (inv_lt_iff_one_lt_mul₀ hlam_pos).2 (by linarith)
      dsimp [lam] at h1
      rwa [inv_div] at h1
    have hratio : R⁻¹ * ‖x‖ ≤ (‖x‖ - 2 * M) / (R - 2 * M) := by
      rw [inv_mul_eq_div, div_le_div_iff₀ hR_pos (by linarith)]
      nlinarith
    linarith

/-- Under `StandingPotential F G` and `RegularAssumptions F G ρG M tmax`, the Gibbs density
$\exp(-U^t(x))$ is integrable over $\mathbb{R}^d$ for every $t \ge 0$ (`remark:ass` item 3,
`main.tex:430-431`). -/
theorem integrable_exp_neg_dazPotential {d : ℕ} {F G : Euc(d) → ℝ} {ρG M tmax : ℝ}
    (hStand : StandingPotential F G) (hAss : RegularAssumptions F G ρG M tmax)
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x : Euc(d) ↦ Real.exp (-dazPotential F G t x)) volume := by
  rcases hStand with ⟨hF0, hG0, hU_int⟩
  rcases hAss with ⟨⟨_, hF_grad, _⟩, ⟨_, hG_wc⟩, hG_case, ⟨hM, _, hG_conv⟩, _⟩
  have hG_cont : Continuous G := continuous_of_isWeaklyConvex hG_wc
  have hF_cont : Continuous F := continuous_iff_continuousAt.2 fun x ↦ (hF_grad x).continuousAt
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simpa [dazPotential_of_nonpos F G le_rfl] using hU_int
  have hU_cont : Continuous (dazPotential F G t) :=
    hF_cont.add (continuous_moreauEnv_of_continuous_bddBelow hG_cont hG0 ht_pos)
  have hmeas : AEStronglyMeasurable (fun x : Euc(d) ↦ Real.exp (-dazPotential F G t x)) volume :=
    (Real.continuous_exp.comp hU_cont.neg).aestronglyMeasurable
  rcases hG_case with ⟨LG, hG_lip⟩ | hG_int
  · refine (hU_int.const_mul (Real.exp (t * (LG : ℝ) ^ 2 / 2))).mono' hmeas (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    obtain ⟨p, hp⟩ := nonempty_proxSet_of_continuous_bddBelow hG_cont hG0 ht_pos x
    have hm := moreauEnv_eq_of_mem_proxSet ht_pos hp
    have hGx_Gp : G x - G p ≤ (LG : ℝ) * ‖x - p‖ := by
      have hd := hG_lip.dist_le_mul x p
      rw [Real.dist_eq, dist_eq_norm] at hd
      exact (le_abs_self _).trans hd
    have hsq_comp : (LG : ℝ) * ‖x - p‖ - ‖x - p‖ ^ 2 / (2 * t) ≤ t * (LG : ℝ) ^ 2 / 2 := by
      have h0 : 0 ≤ (‖x - p‖ - t * (LG : ℝ)) ^ 2 / (2 * t) := by positivity
      linarith [show (‖x - p‖ - t * (LG : ℝ)) ^ 2 / (2 * t) =
        t * (LG : ℝ) ^ 2 / 2 - ((LG : ℝ) * ‖x - p‖ - ‖x - p‖ ^ 2 / (2 * t)) by field_simp; ring]
    have hle : F x + G x - t * (LG : ℝ) ^ 2 / 2 ≤ dazPotential F G t x := by
      rw [dazPotential_def, hm]; linarith
    calc Real.exp (-dazPotential F G t x)
        ≤ Real.exp (-(F x + G x - t * (LG : ℝ) ^ 2 / 2)) := Real.exp_le_exp.2 (by linarith)
      _ = Real.exp (t * (LG : ℝ) ^ 2 / 2) * Real.exp (-(F x + G x)) := by
          rw [← Real.exp_add]; ring_nf
  · have hG_bdd : ∀ r : ℝ, BddAbove (G '' Metric.closedBall (0 : Euc(d)) r) := fun r ↦
      (isCompact_closedBall (0 : Euc(d)) r).bddAbove_image hG_cont.continuousOn
    obtain ⟨C, hC, R, _, hGR⟩ := linear_growth_of_convexOutsideBall hM hG_bdd hG_conv hG_int
    let R' : ℝ := max (2 * R) (4 * t * C)
    have hR'_pos : 0 < R' := by positivity
    have hlin : ∀ x : Euc(d), R' ≤ ‖x‖ → (C / 2) * ‖x‖ ≤ dazPotential F G t x := by
      intro x hx
      obtain ⟨p, hp⟩ := nonempty_proxSet_of_continuous_bddBelow hG_cont hG0 ht_pos x
      have hm := moreauEnv_eq_of_mem_proxSet ht_pos hp
      have hm_ge : (C / 2) * ‖x‖ ≤ moreauEnv G t x := by
        rw [hm]
        by_cases hpn : ‖p‖ ≤ ‖x‖ / 2
        · have hxp : ‖x‖ / 2 ≤ ‖x - p‖ := by
            have := norm_sub_norm_le x p
            linarith
          have hsq : (‖x‖ / 2) ^ 2 ≤ ‖x - p‖ ^ 2 :=
            pow_le_pow_left₀ (by positivity) hxp 2
          have hdiv : ‖x‖ ^ 2 / (8 * t) ≤ ‖x - p‖ ^ 2 / (2 * t) := by
            rw [show ‖x‖ ^ 2 / (8 * t) = (‖x‖ / 2) ^ 2 / (2 * t) by ring]
            exact div_le_div_of_nonneg_right hsq (by positivity)
          have hquad : (C / 2) * ‖x‖ ≤ ‖x‖ ^ 2 / (8 * t) := by
            have : 4 * t * C ≤ ‖x‖ := (le_max_right _ _).trans hx
            rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * t)]
            nlinarith [norm_nonneg x]
          linarith [hG0 p]
        · push Not at hpn
          have hp_ge : R ≤ ‖p‖ := by
            have : 2 * R ≤ ‖x‖ := (le_max_left _ _).trans hx
            linarith
          have hGp := hGR p hp_ge
          have h1 : (C / 2) * ‖x‖ ≤ C * ‖p‖ := by nlinarith
          linarith [show 0 ≤ ‖x - p‖ ^ 2 / (2 * t) by positivity]
      rw [dazPotential_def]
      linarith [hF0 x]
    have hexp_int : Integrable (fun x : Euc(d) ↦ Real.exp (-((C / 2) * ‖x‖))) volume :=
      TauCeti.integrable_exp_neg_mul_norm volume (half_pos hC)
    have hdom : Integrable (fun x : Euc(d) ↦
        Real.exp ((C / 2) * R') * Real.exp (-((C / 2) * ‖x‖))) volume :=
      hexp_int.const_mul _
    refine hdom.mono' hmeas (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    by_cases hx : R' ≤ ‖x‖
    · calc Real.exp (-dazPotential F G t x)
          ≤ Real.exp (-((C / 2) * ‖x‖)) := Real.exp_le_exp.2 (neg_le_neg (hlin x hx))
        _ = 1 * Real.exp (-((C / 2) * ‖x‖)) := (one_mul _).symm
        _ ≤ Real.exp ((C / 2) * R') * Real.exp (-((C / 2) * ‖x‖)) :=
            mul_le_mul_of_nonneg_right (Real.one_le_exp (by positivity)) (Real.exp_pos _).le
    · push Not at hx
      have hU_nn : 0 ≤ dazPotential F G t x := by
        rw [dazPotential_def]
        exact add_nonneg (hF0 x) (le_moreauEnv hG0 t x)
      calc Real.exp (-dazPotential F G t x)
          ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hU_nn)
        _ = Real.exp ((C / 2) * ‖x‖) * Real.exp (-((C / 2) * ‖x‖)) := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        _ ≤ Real.exp ((C / 2) * R') * Real.exp (-((C / 2) * ‖x‖)) := by gcongr

/-- `gibbsMeasure (dazPotential F G t)` is a probability measure for every $t \ge 0$ under
`StandingPotential F G` and `RegularAssumptions F G ρG M tmax`. -/
theorem isProbabilityMeasure_gibbsMeasure_dazPotential {d : ℕ} {F G : Euc(d) → ℝ}
    {ρG M tmax : ℝ} (hStand : StandingPotential F G) (hAss : RegularAssumptions F G ρG M tmax)
    {t : ℝ} (ht : 0 ≤ t) : IsProbabilityMeasure (gibbsMeasure (dazPotential F G t)) := by
  have hU_int := integrable_exp_neg_dazPotential hStand hAss ht
  rcases hStand with ⟨_, hG0, _⟩
  rcases hAss with ⟨⟨_, hF_grad, _⟩, ⟨_, hG_wc⟩, _, _, _⟩
  have hF_cont : Continuous F := continuous_iff_continuousAt.2 fun x ↦ (hF_grad x).continuousAt
  have hG_cont : Continuous G := continuous_of_isWeaklyConvex hG_wc
  have hU_cont : Continuous (dazPotential F G t) := by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · convert hF_cont.add hG_cont using 1
      ext x; exact dazPotential_of_nonpos F G le_rfl x
    · exact hF_cont.add (continuous_moreauEnv_of_continuous_bddBelow hG_cont hG0 ht_pos)
  exact isProbabilityMeasure_gibbsMeasure hU_cont hU_int

/-- Strict positivity of `gibbsNormalizer (dazPotential F G t)` for every $t \ge 0$ under
`StandingPotential F G` and `RegularAssumptions F G ρG M tmax`. -/
theorem gibbsNormalizer_dazPotential_pos {d : ℕ} {F G : Euc(d) → ℝ} {ρG M tmax : ℝ}
    (hStand : StandingPotential F G) (hAss : RegularAssumptions F G ρG M tmax)
    {t : ℝ} (ht : 0 ≤ t) : 0 < gibbsNormalizer (dazPotential F G t) := by
  have hU_int := integrable_exp_neg_dazPotential hStand hAss ht
  rcases hStand with ⟨_, hG0, _⟩
  rcases hAss with ⟨⟨_, hF_grad, _⟩, ⟨_, hG_wc⟩, _, _, _⟩
  have hF_cont : Continuous F := continuous_iff_continuousAt.2 fun x ↦ (hF_grad x).continuousAt
  have hG_cont : Continuous G := continuous_of_isWeaklyConvex hG_wc
  have hU_cont : Continuous (dazPotential F G t) := by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · convert hF_cont.add hG_cont using 1
      ext x; exact dazPotential_of_nonpos F G le_rfl x
    · exact hF_cont.add (continuous_moreauEnv_of_continuous_bddBelow hG_cont hG0 ht_pos)
  exact gibbsNormalizer_pos hU_cont hU_int

end LinearGrowthAndGibbs

end Papers.arxiv_2503_22258
