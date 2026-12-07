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

public import Papers.arxiv_2503_22258.MoreauRegularity

/-!
# Asymptotic Regularity, Coercivity, and Superexponentiality of Moreau Envelopes

Formalizes the large-$t$ / exterior-ball Moreau regularity and superexponentiality results from
§4.1 and Appendix A of Habring, Falk, Zach, and Pock (*Diffusion at Absolute Zero: Langevin
Sampling using Successive Moreau Envelopes*, `arXiv:2503.22258`):

1. **Proximal coercivity** (`lemma:prox_coercive`, `main.tex:499-505, 1669-1686`):
   $\|\mathrm{prox}_{tG}(x)\| \to \infty$ as $\|x\| \to \infty$ for every $t > 0$.
2. **Exterior differentiability, $1$-Lipschitzness, and convexity outside a ball**
   (`Moreau_diffble_outside`, `cor:moreau_convex_outside`, `main.tex:506-527, 1687-1723`).
3. **Preservation of superexponentiality** (`lemma:superexp_M`, `main.tex:537-544, 1724-1779`):
   $\langle \nabla M_G^t(x), x - x^* \rangle \ge \min(\rho/4, 1/(2t)) \|x - x^*\|^2$ outside a
   ball, and superexponentiality of the composite potential $U^t = F + M_G^t$ when either $G$ or
   $F$ is superexponential.
4. **Linear growth of the proximal map and boundedness of $\phi$** (`lem:prox_growth_bound`,
   `remark:ass` item 5, `main.tex:436-445, 1843-1858`).

## Main declarations

* `Papers.«arxiv-2503.22258».prox_coercive`,
  `Papers.«arxiv-2503.22258».tendsto_sInf_norm_proxSet_atTop`.
* `Papers.«arxiv-2503.22258».moreau_diffble_outside`,
  `Papers.«arxiv-2503.22258».convexOutsideBall_moreauEnv`,
  `Papers.«arxiv-2503.22258».convexOutsideBall_dazPotential`.
* `Papers.«arxiv-2503.22258».isSuperexponentialWith_moreauEnv`,
  `Papers.«arxiv-2503.22258».isSuperexponential_dazPotential`.
* `Papers.«arxiv-2503.22258».prox_growth_bound`,
  `Papers.«arxiv-2503.22258».prox_growth_bound_of_convexOutsideBall`,
  `Papers.«arxiv-2503.22258».bddAbove_phiBound`,
  `Papers.«arxiv-2503.22258».phiBound_le_of_lipschitzWith`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real RealInnerProductSpace

namespace Papers.arxiv_2503_22258

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-! ### 1. Proximal Coercivity and Exterior Differentiability (`lemma:prox_coercive`–`4.11`) -/

section ProxCoercivityAndExterior

/-- **Proximal coercivity** (`lemma:prox_coercive`, `main.tex:499-505, 1669-1686`): for any
weakly convex, bounded-below potential $G : \mathbb{R}^d \to \mathbb{R}$ and $t > 0$,
all proximal points $p \in \mathrm{prox}_{tG}(x)$ satisfy $\|p\| \to \infty$ as
$\|x\| \to \infty$. -/
theorem prox_coercive {d : ℕ} {ρG t : ℝ} {G : Euc(d) → ℝ}
    (hG : NonsmoothOptimization.IsWeaklyConvex ρG G) (ht : 0 < t) (C : ℝ) :
    ∃ R > (0 : ℝ), ∀ x : Euc(d), R < ‖x‖ → ∀ p ∈ proxSet G t x, C < ‖p‖ := by
  obtain ⟨B, hBpos, hB⟩ := regSubdiff_bdd_on_closedBall_of_isWeaklyConvex hG (max C 0)
  refine ⟨max C 0 + t * B + 1, by positivity, fun x hx p hp ↦ ?_⟩
  by_contra hpC
  push Not at hpC
  have hp_ball : p ∈ Metric.closedBall (0 : Euc(d)) (max C 0) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hpC.trans (le_max_left C 0)
  have hv_mem : t⁻¹ • (x - p) ∈ regSubdiff G p :=
    smul_sub_mem_regSubdiff_of_mem_proxSet ht hp
  have hv_bd : ‖t⁻¹ • (x - p)‖ ≤ B := hB p hp_ball _ hv_mem
  have hx_le : ‖x‖ ≤ ‖p‖ + t * ‖t⁻¹ • (x - p)‖ := by
    have hxp : ‖x - p‖ = t * ‖t⁻¹ • (x - p)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le), ← mul_assoc,
        mul_inv_cancel₀ ht.ne', one_mul]
    calc ‖x‖ = ‖p + (x - p)‖ := by abel_nf
      _ ≤ ‖p‖ + ‖x - p‖ := norm_add_le _ _
      _ = ‖p‖ + t * ‖t⁻¹ • (x - p)‖ := by rw [hxp]
  have hB_mul : t * ‖t⁻¹ • (x - p)‖ ≤ t * B := mul_le_mul_of_nonneg_left hv_bd ht.le
  linarith [le_max_left C 0]

/-- Filter-limit formulation of `lemma:prox_coercive` (`eq:prox_coercive`, `main.tex:503`) for
nonempty positive-dimensional Euclidean space `0 < d`:
$$\lim_{R \to \infty} \inf_{x \in B_R^c(0)} \inf_{p \in \mathrm{prox}_{tG}(x)} \|p\| = \infty.$$ -/
theorem tendsto_sInf_norm_proxSet_atTop {d : ℕ} (hd : 0 < d) {ρG c t : ℝ} {G : Euc(d) → ℝ}
    (hG : NonsmoothOptimization.IsWeaklyConvex ρG G) (hc : ∀ y, c ≤ G y) (ht : 0 < t) :
    Tendsto (fun R : ℝ ↦
      sInf ((fun p : Euc(d) ↦ ‖p‖) '' (⋃ x ∈ {x : Euc(d) | R < ‖x‖}, proxSet G t x)))
      atTop atTop := by
  have hG_cont : Continuous G := continuous_of_isWeaklyConvex hG
  rw [tendsto_atTop_atTop]
  intro C
  obtain ⟨R₀, _, hR₀⟩ := prox_coercive hG ht C
  refine ⟨R₀, fun R hR ↦ ?_⟩
  let x₀ : Euc(d) := EuclideanSpace.single ⟨0, hd⟩ (|R| + 1)
  have hx₀_norm : ‖x₀‖ = |R| + 1 := by
    simp [x₀, EuclideanSpace.single, PiLp.norm_single,
      abs_of_pos (by positivity : 0 < |R| + 1)]
  have hx₀_mem : R < ‖x₀‖ := by
    rw [hx₀_norm]
    linarith [le_abs_self R]
  obtain ⟨p₀, hp₀⟩ := nonempty_proxSet_of_continuous_bddBelow hG_cont hc ht x₀
  have hne : ((fun p : Euc(d) ↦ ‖p‖) ''
      (⋃ x ∈ {x : Euc(d) | R < ‖x‖}, proxSet G t x)).Nonempty :=
    ⟨‖p₀‖, ⟨p₀, mem_biUnion hx₀_mem hp₀, rfl⟩⟩
  refine le_csInf hne ?_
  rintro r ⟨p, hpU, rfl⟩
  rw [mem_iUnion₂] at hpU
  obtain ⟨x, hxR, hpx⟩ := hpU
  exact (hR₀ x (hR.trans_lt hxR) p hpx).le

private lemma proxSet_eq_singleton_and_outside {d : ℕ} {M ρG c t : ℝ} {G : Euc(d) → ℝ}
    (hconv : ConvexOutsideBall M G) (hG : NonsmoothOptimization.IsWeaklyConvex ρG G)
    (hc : ∀ y, c ≤ G y) (ht : 0 < t) :
    ∃ R > (0 : ℝ), ∀ x : Euc(d), R < ‖x‖ →
      M < ‖proxSel G t x‖ ∧ proxSet G t x = {proxSel G t x} := by
  have hG_cont : Continuous G := continuous_of_isWeaklyConvex hG
  obtain ⟨R, hRpos, hR⟩ := prox_coercive hG ht (max M 0)
  refine ⟨R, hRpos, fun x hx ↦ ?_⟩
  have h_subsingleton : (proxSet G t x).Subsingleton := by
    intro p₁ hp₁ p₂ hp₂
    by_contra hne
    have hp₁M : M < ‖p₁‖ := (le_max_left M 0).trans_lt (hR x hx p₁ hp₁)
    have hp₂M : M < ‖p₂‖ := (le_max_left M 0).trans_lt (hR x hx p₂ hp₂)
    let m : Euc(d) := (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂
    have hGm : G m ≤ (1 / 2 : ℝ) * G p₁ + (1 / 2 : ℝ) * G p₂ :=
      hconv hp₁M hp₂M (by norm_num) (by norm_num) (by norm_num)
    have hsq_m : ‖x - m‖ ^ 2 =
        (1 / 2 : ℝ) * ‖x - p₁‖ ^ 2 + (1 / 2 : ℝ) * ‖x - p₂‖ ^ 2 -
          (1 / 4 : ℝ) * ‖p₁ - p₂‖ ^ 2 := by
      have hdiff : x - m = (1 / 2 : ℝ) • (x - p₁) + (1 / 2 : ℝ) • (x - p₂) := by
        dsimp only [m]; module
      have hsub : (x - p₁) - (x - p₂) = -(p₁ - p₂) := by abel
      rw [hdiff, norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num),
        real_inner_smul_left, real_inner_smul_right]
      have hpol : 2 * ⟪x - p₁, x - p₂⟫ =
          ‖x - p₁‖ ^ 2 + ‖x - p₂‖ ^ 2 - ‖p₁ - p₂‖ ^ 2 := by
        have h1 := norm_sub_sq_real (x - p₁) (x - p₂)
        rw [hsub, norm_neg] at h1
        linarith
      linarith
    have hpos_diff : 0 < ‖p₁ - p₂‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
    have hm_lt : G m + ‖x - m‖ ^ 2 / (2 * t) <
        (1 / 2 : ℝ) * (G p₁ + ‖x - p₁‖ ^ 2 / (2 * t)) +
          (1 / 2 : ℝ) * (G p₂ + ‖x - p₂‖ ^ 2 / (2 * t)) := by
      have hdiv_lt : ‖x - m‖ ^ 2 / (2 * t) <
          (1 / 2 : ℝ) * (‖x - p₁‖ ^ 2 / (2 * t)) +
            (1 / 2 : ℝ) * (‖x - p₂‖ ^ 2 / (2 * t)) := by
        rw [hsq_m]
        have hpos_t : 0 < (1 / 4 : ℝ) * ‖p₁ - p₂‖ ^ 2 / (2 * t) := by positivity
        linarith [show ((1 / 2 : ℝ) * ‖x - p₁‖ ^ 2 + (1 / 2 : ℝ) * ‖x - p₂‖ ^ 2 -
          (1 / 4 : ℝ) * ‖p₁ - p₂‖ ^ 2) / (2 * t) =
          (1 / 2 : ℝ) * (‖x - p₁‖ ^ 2 / (2 * t)) + (1 / 2 : ℝ) * (‖x - p₂‖ ^ 2 / (2 * t)) -
            (1 / 4 : ℝ) * ‖p₁ - p₂‖ ^ 2 / (2 * t) by ring]
      linarith
    have h1 := add_div_le_of_mem_proxSet ht hp₁ m
    have h2 := add_div_le_of_mem_proxSet ht hp₂ m
    linarith
  obtain ⟨p₀, hp₀⟩ := nonempty_proxSet_of_continuous_bddBelow hG_cont hc ht x
  have hsingle : proxSet G t x = {p₀} := by
    ext q
    rw [mem_singleton_iff]
    exact ⟨fun hq ↦ h_subsingleton hq hp₀, fun hq ↦ hq ▸ hp₀⟩
  rw [proxSel_eq_of_proxSet_eq_singleton hsingle]
  exact ⟨(le_max_left M 0).trans_lt (hR x hx p₀ hp₀), hsingle⟩

/-- **Exterior differentiability and $1$-Lipschitzness** (`Moreau_diffble_outside`,
`main.tex:506-520, 1687-1709`): for any $t > 0$, weak convexity and boundedness below of $G$,
and convexity outside $B_M(0)$, there exists $R > 0$ such that on $B_R^c(0) = \{x \mid R < \|x\|\}$:
1. $\mathrm{prox}_{tG}(x) = \{\mathrm{proxSel}\,G\,t\,x\}$ with $M < \|\mathrm{proxSel}\,G\,t\,x\|$;
2. $\mathrm{proxSel}\,G\,t$ is $1$-Lipschitz on $B_R^c(0)$;
3. $M_G^t$ is Fréchet differentiable at every $x \in B_R^c(0)$ with gradient
   $\frac{1}{t}(x - \mathrm{proxSel}\,G\,t\,x)$;
4. $\nabla M_G^t$ is $\frac{1}{t}$-Lipschitz on $B_R^c(0)$. -/
theorem moreau_diffble_outside {d : ℕ} {M ρG c t : ℝ} {G : Euc(d) → ℝ}
    (hconv : ConvexOutsideBall M G) (hG : NonsmoothOptimization.IsWeaklyConvex ρG G)
    (hc : ∀ y, c ≤ G y) (ht : 0 < t) :
    ∃ R > (0 : ℝ),
      (∀ x : Euc(d), R < ‖x‖ →
        M < ‖proxSel G t x‖ ∧ proxSet G t x = {proxSel G t x}) ∧
      LipschitzOnWith 1 (proxSel G t) {x : Euc(d) | R < ‖x‖} ∧
      (∀ x : Euc(d), R < ‖x‖ →
        HasGradientAt (moreauEnv G t) (t⁻¹ • (x - proxSel G t x)) x) ∧
      LipschitzOnWith (Real.toNNReal t⁻¹) (gradient (moreauEnv G t)) {x : Euc(d) | R < ‖x‖} := by
  have hG_cont : Continuous G := continuous_of_isWeaklyConvex hG
  obtain ⟨R, hRpos, hR_single⟩ := proxSet_eq_singleton_and_outside hconv hG hc ht
  have hprox_lip : LipschitzOnWith 1 (proxSel G t) {x : Euc(d) | R < ‖x‖} := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have hpx_mem : proxSel G t x ∈ proxSet G t x := proxSel_mem hG_cont hc ht x
    have hpy_mem : proxSel G t y ∈ proxSet G t y := proxSel_mem hG_cont hc ht y
    have hpx_M : M < ‖proxSel G t x‖ := (hR_single x hx).1
    have hpy_M : M < ‖proxSel G t y‖ := (hR_single y hy).1
    have hvx := smul_sub_mem_regSubdiff_of_mem_proxSet ht hpx_mem
    have hvy := smul_sub_mem_regSubdiff_of_mem_proxSet ht hpy_mem
    have hmono := inner_sub_nonneg_of_convexOutsideBall hconv hpx_M hpy_M hvx hvy
    set p := proxSel G t x
    set q := proxSel G t y
    have hmul : 0 ≤ ⟪(x - p) - (y - q), p - q⟫ := by
      have h1 := mul_le_mul_of_nonneg_left hmono ht.le
      simp only [mul_zero, ← real_inner_smul_left, smul_sub, smul_smul,
        mul_inv_cancel₀ ht.ne', one_smul] at h1
      exact h1
    have heq : ⟪(x - p) - (y - q), p - q⟫ = ⟪x - y, p - q⟫ - ‖p - q‖ ^ 2 := by
      rw [show (x - p) - (y - q) = (x - y) - (p - q) by module, inner_sub_left,
        real_inner_self_eq_norm_sq]
    rw [heq] at hmul
    have hcs : ‖p - q‖ ^ 2 ≤ ‖x - y‖ * ‖p - q‖ := by
      linarith [real_inner_le_norm (x - y) (p - q)]
    by_cases hpq : ‖p - q‖ = 0
    · rw [hpq]; exact norm_nonneg _
    · have hpq_pos : 0 < ‖p - q‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hpq)
      exact le_of_mul_le_mul_right (by linarith [sq ‖p - q‖]) hpq_pos
  have hgrad : ∀ x : Euc(d), R < ‖x‖ →
      HasGradientAt (moreauEnv G t) (t⁻¹ • (x - proxSel G t x)) x := by
    intro x hx
    rw [hasGradientAt_iff_isLittleO_nhds_zero]
    have hopen : IsOpen {z : Euc(d) | R < ‖z‖} := isOpen_lt continuous_const continuous_norm
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.1 hopen x hx
    refine Asymptotics.isLittleO_iff.2 fun ε hε ↦ ?_
    let r : ℝ := min δ (ε / (t⁻¹ + (2 * t)⁻¹ + 1))
    have hr_pos : 0 < r := lt_min hδ_pos (by positivity)
    filter_upwards [Metric.ball_mem_nhds (0 : Euc(d)) hr_pos] with v hv
    rw [mem_ball_zero_iff] at hv
    have hxv_mem : x + v ∈ {z : Euc(d) | R < ‖z‖} := hδ_sub (Metric.mem_ball.2 (by
      rw [dist_eq_norm, add_sub_cancel_left]
      exact hv.trans_le (min_le_left _ _)))
    let p := proxSel G t x
    let pv := proxSel G t (x + v)
    have hp_mem : p ∈ proxSet G t x := proxSel_mem hG_cont hc ht x
    have hpv_mem : pv ∈ proxSet G t (x + v) := proxSel_mem hG_cont hc ht (x + v)
    have hmx := moreauEnv_eq_of_mem_proxSet ht hp_mem
    have hmxv := moreauEnv_eq_of_mem_proxSet ht hpv_mem
    have hup : moreauEnv G t (x + v) - moreauEnv G t x ≤
        ⟪t⁻¹ • (x - p), v⟫ + ‖v‖ ^ 2 / (2 * t) := by
      have hle := moreauEnv_le_add_div hc ht (x + v) p
      have hsq : ‖x + v - p‖ ^ 2 - ‖x - p‖ ^ 2 = 2 * ⟪x - p, v⟫ + ‖v‖ ^ 2 := by
        rw [show x + v - p = (x - p) + v by abel, norm_add_sq_real]; ring
      have hdiv : (‖x + v - p‖ ^ 2 - ‖x - p‖ ^ 2) / (2 * t) =
          ⟪t⁻¹ • (x - p), v⟫ + ‖v‖ ^ 2 / (2 * t) := by
        rw [hsq, real_inner_smul_left]; field_simp
      have hsplit : ‖x + v - p‖ ^ 2 / (2 * t) - ‖x - p‖ ^ 2 / (2 * t) =
          (‖x + v - p‖ ^ 2 - ‖x - p‖ ^ 2) / (2 * t) := by ring
      linarith [hmx]
    have hlo : ⟪t⁻¹ • (x - pv), v⟫ + ‖v‖ ^ 2 / (2 * t) ≤
        moreauEnv G t (x + v) - moreauEnv G t x := by
      have hle := moreauEnv_le_add_div hc ht x pv
      have hsq : ‖x + v - pv‖ ^ 2 - ‖x - pv‖ ^ 2 = 2 * ⟪x - pv, v⟫ + ‖v‖ ^ 2 := by
        rw [show x + v - pv = (x - pv) + v by abel, norm_add_sq_real]; ring
      have hdiv : (‖x + v - pv‖ ^ 2 - ‖x - pv‖ ^ 2) / (2 * t) =
          ⟪t⁻¹ • (x - pv), v⟫ + ‖v‖ ^ 2 / (2 * t) := by
        rw [hsq, real_inner_smul_left]; field_simp
      have hsplit : ‖x + v - pv‖ ^ 2 / (2 * t) - ‖x - pv‖ ^ 2 / (2 * t) =
          (‖x + v - pv‖ ^ 2 - ‖x - pv‖ ^ 2) / (2 * t) := by ring
      linarith [hmxv]
    have hppv_le : ‖p - pv‖ ≤ ‖v‖ := by
      have h1 := hprox_lip.dist_le_mul x hx (x + v) hxv_mem
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
        show x - (x + v) = -v by abel, norm_neg] at h1
      exact h1
    have hinner_diff : |⟪t⁻¹ • (x - pv), v⟫ - ⟪t⁻¹ • (x - p), v⟫| ≤ t⁻¹ * ‖v‖ ^ 2 := by
      have hrew : ⟪t⁻¹ • (x - pv), v⟫ - ⟪t⁻¹ • (x - p), v⟫ = t⁻¹ * ⟪p - pv, v⟫ := by
        rw [← inner_sub_left, ← smul_sub, real_inner_smul_left]
        congr 1; abel_nf
      rw [hrew, abs_mul, abs_of_nonneg (inv_nonneg.2 ht.le)]
      calc t⁻¹ * |⟪p - pv, v⟫| ≤ t⁻¹ * (‖p - pv‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (inv_nonneg.2 ht.le)
        _ ≤ t⁻¹ * (‖v‖ * ‖v‖) := by gcongr
        _ = t⁻¹ * ‖v‖ ^ 2 := by ring
    have hnorm_err : ‖moreauEnv G t (x + v) - moreauEnv G t x - ⟪t⁻¹ • (x - p), v⟫‖ ≤
        (t⁻¹ + (2 * t)⁻¹) * ‖v‖ ^ 2 := by
      rw [Real.norm_eq_abs, abs_le]
      have hab := abs_le.1 hinner_diff
      have h_eq : (t⁻¹ + (2 * t)⁻¹) * ‖v‖ ^ 2 = t⁻¹ * ‖v‖ ^ 2 + ‖v‖ ^ 2 / (2 * t) := by ring
      constructor <;> linarith [hab.1, hab.2, h_eq, sq_nonneg ‖v‖,
        show (0 : ℝ) ≤ t⁻¹ * ‖v‖ ^ 2 by positivity,
        show (0 : ℝ) ≤ ‖v‖ ^ 2 / (2 * t) by positivity]
    have hv_bd : (t⁻¹ + (2 * t)⁻¹) * ‖v‖ ≤ ε := by
      have hv_lt : ‖v‖ ≤ ε / (t⁻¹ + (2 * t)⁻¹ + 1) := (hv.le).trans (min_le_right _ _)
      have hden_pos : 0 < t⁻¹ + (2 * t)⁻¹ + 1 := by positivity
      calc (t⁻¹ + (2 * t)⁻¹) * ‖v‖ ≤ (t⁻¹ + (2 * t)⁻¹ + 1) * ‖v‖ := by
            nlinarith [norm_nonneg v]
        _ ≤ (t⁻¹ + (2 * t)⁻¹ + 1) * (ε / (t⁻¹ + (2 * t)⁻¹ + 1)) :=
            mul_le_mul_of_nonneg_left hv_lt hden_pos.le
        _ = ε := mul_div_cancel₀ ε hden_pos.ne'
    calc ‖moreauEnv G t (x + v) - moreauEnv G t x - ⟪t⁻¹ • (x - p), v⟫‖
        ≤ (t⁻¹ + (2 * t)⁻¹) * ‖v‖ ^ 2 := hnorm_err
      _ = ((t⁻¹ + (2 * t)⁻¹) * ‖v‖) * ‖v‖ := by ring
      _ ≤ ε * ‖v‖ := mul_le_mul_of_nonneg_right hv_bd (norm_nonneg v)
  have hgrad_lip : LipschitzOnWith (Real.toNNReal t⁻¹) (gradient (moreauEnv G t))
      {x : Euc(d) | R < ‖x‖} := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [Real.coe_toNNReal _ (inv_nonneg.2 ht.le), dist_eq_norm, dist_eq_norm,
      (hgrad x hx).gradient, (hgrad y hy).gradient]
    have hpx_mem : proxSel G t x ∈ proxSet G t x := proxSel_mem hG_cont hc ht x
    have hpy_mem : proxSel G t y ∈ proxSet G t y := proxSel_mem hG_cont hc ht y
    have hvx := smul_sub_mem_regSubdiff_of_mem_proxSet ht hpx_mem
    have hvy := smul_sub_mem_regSubdiff_of_mem_proxSet ht hpy_mem
    have hmono := inner_sub_nonneg_of_convexOutsideBall hconv (hR_single x hx).1
      (hR_single y hy).1 hvx hvy
    set qx := x - proxSel G t x
    set qy := y - proxSel G t y
    have hmul : 0 ≤ ⟪(x - qx) - (y - qy), qx - qy⟫ := by
      have h1 := mul_le_mul_of_nonneg_left hmono ht.le
      simp only [mul_zero, ← real_inner_smul_left, smul_sub, smul_smul,
        mul_inv_cancel₀ ht.ne', one_smul] at h1
      rw [real_inner_comm] at h1
      simpa [qx, qy] using h1
    have heq : ⟪(x - qx) - (y - qy), qx - qy⟫ = ⟪x - y, qx - qy⟫ - ‖qx - qy‖ ^ 2 := by
      rw [show (x - qx) - (y - qy) = (x - y) - (qx - qy) by module, inner_sub_left,
        real_inner_self_eq_norm_sq]
    rw [heq] at hmul
    have hq_le : ‖qx - qy‖ ≤ ‖x - y‖ := by
      have hcs : ‖qx - qy‖ ^ 2 ≤ ‖x - y‖ * ‖qx - qy‖ := by
        linarith [real_inner_le_norm (x - y) (qx - qy)]
      by_cases hq0 : ‖qx - qy‖ = 0
      · rw [hq0]; exact norm_nonneg _
      · have hq_pos : 0 < ‖qx - qy‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hq0)
        exact le_of_mul_le_mul_right (by linarith [sq ‖qx - qy‖]) hq_pos
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le)]
    exact mul_le_mul_of_nonneg_left hq_le (inv_nonneg.2 ht.le)
  exact ⟨R, hRpos, hR_single, hprox_lip, hgrad, hgrad_lip⟩

/-- **Convexity of `moreauEnv G t` outside a ball** (`cor:moreau_convex_outside`,
`main.tex:521-527, 1710-1723`). -/
theorem convexOutsideBall_moreauEnv {d : ℕ} {M ρG c t : ℝ} {G : Euc(d) → ℝ}
    (hconv : ConvexOutsideBall M G) (hG : NonsmoothOptimization.IsWeaklyConvex ρG G)
    (hc : ∀ y, c ≤ G y) (ht : 0 < t) :
    ∃ R > (0 : ℝ), ConvexOutsideBall R (moreauEnv G t) := by
  have hG_cont : Continuous G := continuous_of_isWeaklyConvex hG
  obtain ⟨R, hRpos, hR⟩ := prox_coercive hG ht (max M 0)
  refine ⟨R, hRpos, fun x y hx hy a b ha hb hab ↦ ?_⟩
  obtain ⟨px, hpx⟩ := nonempty_proxSet_of_continuous_bddBelow hG_cont hc ht x
  obtain ⟨py, hpy⟩ := nonempty_proxSet_of_continuous_bddBelow hG_cont hc ht y
  have hpxM : M < ‖px‖ := (le_max_left M 0).trans_lt (hR x hx px hpx)
  have hpyM : M < ‖py‖ := (le_max_left M 0).trans_lt (hR y hy py hpy)
  let xab : Euc(d) := a • x + b • y
  let pab : Euc(d) := a • px + b • py
  have hm_le : moreauEnv G t xab ≤ G pab + ‖xab - pab‖ ^ 2 / (2 * t) :=
    moreauEnv_le_add_div hc ht xab pab
  have hG_conv : G pab ≤ a * G px + b * G py := hconv hpxM hpyM ha hb hab
  have hsq : ‖xab - pab‖ ^ 2 ≤ a * ‖x - px‖ ^ 2 + b * ‖y - py‖ ^ 2 := by
    have hdiff : xab - pab = a • (x - px) + b • (y - py) := by dsimp [xab, pab]; module
    have hb1 : b = 1 - a := by linarith
    have ha1 : a ≤ 1 := by linarith
    rw [hdiff, hb1]
    have hnsq := norm_add_sq_real (a • (x - px)) ((1 - a) • (y - py))
    have h2 := two_mul_le_add_sq ‖x - px‖ ‖y - py‖
    have hinner_bd : 2 * ⟪x - px, y - py⟫ ≤ ‖x - px‖ ^ 2 + ‖y - py‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left (real_inner_le_norm (x - px) (y - py)) zero_le_two
      linarith [h1, h2]
    have hinner : 2 * ⟪a • (x - px), (1 - a) • (y - py)⟫ ≤
        a * (1 - a) * (‖x - px‖ ^ 2 + ‖y - py‖ ^ 2) := by
      rw [real_inner_smul_left, real_inner_smul_right]
      have hcs := mul_le_mul_of_nonneg_left hinner_bd (mul_nonneg ha (sub_nonneg.2 ha1))
      nlinarith
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg (sub_nonneg.2 ha1),
      mul_pow, mul_pow] at hnsq
    nlinarith
  have hdiv : ‖xab - pab‖ ^ 2 / (2 * t) ≤
      a * (‖x - px‖ ^ 2 / (2 * t)) + b * (‖y - py‖ ^ 2 / (2 * t)) := by
    calc ‖xab - pab‖ ^ 2 / (2 * t)
        ≤ (a * ‖x - px‖ ^ 2 + b * ‖y - py‖ ^ 2) / (2 * t) :=
          div_le_div_of_nonneg_right hsq (by positivity)
      _ = a * (‖x - px‖ ^ 2 / (2 * t)) + b * (‖y - py‖ ^ 2 / (2 * t)) := by ring
  rw [moreauEnv_eq_of_mem_proxSet ht hpx, moreauEnv_eq_of_mem_proxSet ht hpy]
  linarith

/-- Under `RegularAssumptions F G ρG M tmax` and `StandingPotential F G`, `dazPotential F G t`
is convex outside a ball of radius `R ≥ M` for every `0 < t`. -/
theorem convexOutsideBall_dazPotential {d : ℕ} {F G : Euc(d) → ℝ} {ρG M tmax t : ℝ}
    (hStand : StandingPotential F G) (hAss : RegularAssumptions F G ρG M tmax) (ht : 0 < t) :
    ∃ R ≥ M, ConvexOutsideBall R (dazPotential F G t) := by
  rcases hStand with ⟨_, hG0, _⟩
  rcases hAss with ⟨_, ⟨_, hG_wc⟩, _, ⟨hM, hF_conv, hG_conv⟩, _⟩
  obtain ⟨RG, _, hM_conv⟩ := convexOutsideBall_moreauEnv hG_conv hG_wc hG0 ht
  refine ⟨max M RG, le_max_left M RG, fun x y hx hy a b ha hb hab ↦ ?_⟩
  have h1 := hF_conv ((le_max_left M RG).trans_lt hx) ((le_max_left M RG).trans_lt hy) ha hb hab
  have h2 := hM_conv ((le_max_right M RG).trans_lt hx) ((le_max_right M RG).trans_lt hy) ha hb hab
  rw [dazPotential_def, dazPotential_def, dazPotential_def]
  linarith

end ProxCoercivityAndExterior

/-! ### 2. Superexponentiality Preservation (`lemma:superexp_M`, `prop:ergodic1` prep) -/

section Superexponentiality

/-- Any global minimizer `xStar` of `G` is also a global minimizer of `moreauEnv G t` for all
`t : ℝ`, with `moreauEnv G t xStar = G xStar` (`main.tex:1730`). -/
theorem isMinOn_moreauEnv_of_isMinOn {d : ℕ} {G : Euc(d) → ℝ} {xStar : Euc(d)}
    (hxStar : IsMinOn G Set.univ xStar) (t : ℝ) :
    IsMinOn (moreauEnv G t) Set.univ xStar ∧ moreauEnv G t xStar = G xStar := by
  have hc : ∀ y : Euc(d), G xStar ≤ G y := fun y ↦ hxStar (mem_univ y)
  have heq : moreauEnv G t xStar = G xStar :=
    le_antisymm (moreauEnv_le_self hc t xStar) (le_moreauEnv hc t xStar)
  refine ⟨(isMinOn_univ_iff).2 fun y ↦ ?_, heq⟩
  rw [heq]
  exact le_moreauEnv hc t y

/-- **Preservation of superexponentiality under Moreau smoothing** (`lemma:superexp_M`,
`main.tex:537-544, 1724-1779`): if $G$ is convex outside $B_M(0)$, $\rho_G$-weakly convex, and
superexponential with `(xStar, ρ, Mρ)`, then for every $t > 0$ there exists $M_\rho' > 0$ such that
`moreauEnv G t` is superexponential with `(xStar, min (ρ / 4) (1 / (2 * t)), Mρ')` and satisfies
the gradient inner-product coercivity inequality outside $B_{M_\rho'}(x^*)$. -/
theorem isSuperexponentialWith_moreauEnv {d : ℕ} {M ρG t : ℝ} {G : Euc(d) → ℝ}
    (hconv : ConvexOutsideBall M G) (hG : NonsmoothOptimization.IsWeaklyConvex ρG G) (ht : 0 < t)
    {xStar : Euc(d)} {ρ Mρ : ℝ} (hsG : IsSuperexponentialWith G xStar ρ Mρ) :
    ∃ Mρ' > (0 : ℝ),
      IsSuperexponentialWith (moreauEnv G t) xStar (min (ρ / 4) (1 / (2 * t))) Mρ' ∧
      ∀ x : Euc(d), Mρ' < ‖x - xStar‖ →
        HasGradientAt (moreauEnv G t) (t⁻¹ • (x - proxSel G t x)) x ∧
        min (ρ / 4) (1 / (2 * t)) * ‖x - xStar‖ ^ 2 ≤
          ⟪gradient (moreauEnv G t) x, x - xStar⟫ := by
  rcases hsG with ⟨hminG, hρ_pos, hMρ_pos, hsup⟩
  have hG_cont : Continuous G := continuous_of_isWeaklyConvex hG
  have hc : ∀ y : Euc(d), G xStar ≤ G y := fun y ↦ hminG (mem_univ y)
  obtain ⟨R, _, _, _, hgrad_out, _⟩ := moreau_diffble_outside hconv hG hc ht
  let Mρ' : ℝ := max (2 * Mρ) (R + ‖xStar‖)
  have hMρ'_pos : 0 < Mρ' := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hminM : IsMinOn (moreauEnv G t) Set.univ xStar :=
    (isMinOn_moreauEnv_of_isMinOn hminG t).1
  have hρM_pos : 0 < min (ρ / 4) (1 / (2 * t)) := lt_min (by positivity) (by positivity)
  have hcore : ∀ x : Euc(d), Mρ' < ‖x - xStar‖ →
      HasGradientAt (moreauEnv G t) (t⁻¹ • (x - proxSel G t x)) x ∧
      min (ρ / 4) (1 / (2 * t)) * ‖x - xStar‖ ^ 2 ≤
        ⟪gradient (moreauEnv G t) x, x - xStar⟫ := by
    intro x hx
    have hx_norm : R < ‖x‖ := by
      have h1 : R + ‖xStar‖ < ‖x - xStar‖ := (le_max_right _ _).trans_lt hx
      have h2 := norm_sub_le x xStar
      linarith
    have hg := hgrad_out x hx_norm
    refine ⟨hg, ?_⟩
    rw [hg.gradient]
    let p : Euc(d) := proxSel G t x
    have hp_mem : p ∈ proxSet G t x := proxSel_mem hG_cont hc ht x
    by_cases hp_half : ‖p - xStar‖ ≤ ‖x - xStar‖ / 2
    · have hinner : ⟪t⁻¹ • (x - p), x - xStar⟫ =
          t⁻¹ * (‖x - xStar‖ ^ 2 - ⟪p - xStar, x - xStar⟫) := by
        rw [real_inner_smul_left, show x - p = (x - xStar) - (p - xStar) by abel,
          inner_sub_left, real_inner_self_eq_norm_sq]
      have hcs : ⟪p - xStar, x - xStar⟫ ≤ ‖p - xStar‖ * ‖x - xStar‖ :=
        real_inner_le_norm _ _
      have hcs2 : ‖p - xStar‖ * ‖x - xStar‖ ≤ (‖x - xStar‖ / 2) * ‖x - xStar‖ :=
        mul_le_mul_of_nonneg_right hp_half (norm_nonneg _)
      have hge1 : (1 / (2 * t)) * ‖x - xStar‖ ^ 2 ≤ ⟪t⁻¹ • (x - p), x - xStar⟫ := by
        rw [hinner]
        have heq : t⁻¹ * (‖x - xStar‖ ^ 2 - (‖x - xStar‖ / 2) * ‖x - xStar‖) =
            (1 / (2 * t)) * ‖x - xStar‖ ^ 2 := by ring
        have hle := mul_le_mul_of_nonneg_left (by linarith :
          ‖x - xStar‖ ^ 2 - (‖x - xStar‖ / 2) * ‖x - xStar‖ ≤
            ‖x - xStar‖ ^ 2 - ⟪p - xStar, x - xStar⟫) (inv_nonneg.2 ht.le)
        linarith
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans hge1
    · push Not at hp_half
      have hp_Mρ : Mρ < ‖p - xStar‖ := by
        have h1 : 2 * Mρ < ‖x - xStar‖ := (le_max_left _ _).trans_lt hx
        linarith
      let v : Euc(d) := t⁻¹ • (x - p)
      have hv_mem : v ∈ regSubdiff G p := smul_sub_mem_regSubdiff_of_mem_proxSet ht hp_mem
      have hx_eq : x - xStar = (p - xStar) + t • v := by
        dsimp [v]
        rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
        abel
      have hinner : ⟪v, x - xStar⟫ = ⟪v, p - xStar⟫ + t * ‖v‖ ^ 2 := by
        rw [hx_eq, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hv_ge : ρ * ‖p - xStar‖ ^ 2 ≤ ⟪v, p - xStar⟫ := hsup p hp_Mρ v hv_mem
      have hp_sq : ‖x - xStar‖ ^ 2 / 4 ≤ ‖p - xStar‖ ^ 2 := by
        have h1 : (‖x - xStar‖ / 2) ^ 2 ≤ ‖p - xStar‖ ^ 2 :=
          pow_le_pow_left₀ (by positivity) hp_half.le 2
        linarith
      have hge1 : (ρ / 4) * ‖x - xStar‖ ^ 2 ≤ ⟪v, x - xStar⟫ := by
        have htv : 0 ≤ t * ‖v‖ ^ 2 := by positivity
        nlinarith
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans hge1
  refine ⟨Mρ', hMρ'_pos, ⟨hminM, hρM_pos, hMρ'_pos, fun x hx v hv ↦ ?_⟩, hcore⟩
  obtain ⟨hg, hge⟩ := hcore x hx
  rw [regSubdiff_eq_singleton_of_hasGradientAt hg, mem_singleton_iff] at hv
  rw [hv]
  rwa [hg.gradient] at hge

private lemma isMinOn_of_convexOutsideBall_integrable_aux {d : ℕ} {H : Euc(d) → ℝ} {M : ℝ}
    (hM : 0 < M) (hH_cont : Continuous H) (hconv : ConvexOutsideBall M H)
    (hInt : Integrable (fun x : Euc(d) ↦ Real.exp (-H x)) volume) :
    ∃ xStar : Euc(d), IsMinOn H Set.univ xStar := by
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨0, (isMinOn_univ_iff).2 fun y ↦ ?_⟩
    rw [Subsingleton.elim y 0]
  have hbdd : ∀ r : ℝ, BddAbove (H '' Metric.closedBall (0 : Euc(d)) r) := fun r ↦
    (isCompact_closedBall (0 : Euc(d)) r).bddAbove_image hH_cont.continuousOn
  obtain ⟨C, hC, R, _, hlin⟩ := linear_growth_of_convexOutsideBall hM hbdd hconv hInt
  let R' : ℝ := max R (|H 0| / C + 1)
  have hR'_pos : 0 < R' := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  obtain ⟨xStar, _, hxStar⟩ := (isCompact_closedBall (0 : Euc(d)) R').exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hR'_pos.le⟩ hH_cont.continuousOn
  refine ⟨xStar, (isMinOn_univ_iff).2 fun y ↦ ?_⟩
  by_cases hy : y ∈ Metric.closedBall (0 : Euc(d)) R'
  · exact hxStar hy
  · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
    have hRy : R ≤ ‖y‖ := ((le_max_left _ _).trans_lt hy).le
    have hy_gt : H 0 ≤ C * ‖y‖ := by
      have h1 : |H 0| / C + 1 < ‖y‖ := (le_max_right _ _).trans_lt hy
      have h2 : |H 0| < C * ‖y‖ := by
        have := mul_lt_mul_of_pos_left h1 hC
        rw [mul_add, mul_div_cancel₀ _ hC.ne'] at this
        linarith
      exact (le_abs_self (H 0)).trans h2.le
    exact (hxStar (Metric.mem_closedBall_self hR'_pos.le)).trans (hy_gt.trans (hlin y hRy))

/-- Every composite potential `dazPotential F G t` under `StandingPotential F G` and
`RegularAssumptions F G ρG M tmax` attains a global minimum on $\mathbb{R}^d$ for every
`t ≥ 0` (`main.tex:560-561`). -/
theorem exists_isMinOn_dazPotential {d : ℕ} {F G : Euc(d) → ℝ} {ρG M tmax t : ℝ}
    (hStand : StandingPotential F G) (hAss : RegularAssumptions F G ρG M tmax) (ht : 0 ≤ t) :
    ∃ xStar : Euc(d), IsMinOn (dazPotential F G t) Set.univ xStar := by
  have hStand' := hStand
  have hAss' := hAss
  rcases hStand with ⟨_, hG0, _⟩
  have hInt := integrable_exp_neg_dazPotential hStand' hAss' ht
  rcases hAss with ⟨⟨_, hF_grad, _⟩, ⟨_, hG_wc⟩, _, ⟨hM, hF_conv, hG_conv⟩, _⟩
  have hF_cont : Continuous F := continuous_iff_continuousAt.2 fun x ↦ (hF_grad x).continuousAt
  have hG_cont : Continuous G := continuous_of_isWeaklyConvex hG_wc
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hU_cont : Continuous (dazPotential F G 0) := by
      convert hF_cont.add hG_cont using 1
      ext x; exact dazPotential_of_nonpos F G le_rfl x
    have hU_conv : ConvexOutsideBall M (dazPotential F G 0) := by
      intro x y hx hy a b ha hb hab
      rw [dazPotential_of_nonpos F G le_rfl, dazPotential_of_nonpos F G le_rfl,
        dazPotential_of_nonpos F G le_rfl]
      linarith [hF_conv hx hy ha hb hab, hG_conv hx hy ha hb hab]
    exact isMinOn_of_convexOutsideBall_integrable_aux hM hU_cont hU_conv hInt
  · have hU_cont : Continuous (dazPotential F G t) :=
      hF_cont.add (continuous_moreauEnv_of_continuous_bddBelow hG_cont hG0 ht_pos)
    obtain ⟨RU, hRUM, hU_conv⟩ := convexOutsideBall_dazPotential hStand' hAss' ht_pos
    exact isMinOn_of_convexOutsideBall_integrable_aux (hM.trans_le hRUM) hU_cont hU_conv hInt

private lemma superexp_tail_quadratic_aux {ρ C1 C2 u : ℝ} (hρ : 0 < ρ) (hC1 : 0 ≤ C1)
    (hu : (4 * C1 + √(4 * ρ * max C2 0) + 1) / ρ < u) :
    C1 * u + C2 ≤ (ρ / 2) * u ^ 2 := by
  have hu_pos : 0 < u := lt_trans (by positivity) hu
  have hmul : 4 * C1 + √(4 * ρ * max C2 0) + 1 < ρ * u := (div_lt_iff₀' hρ).1 hu
  have hsq : 4 * ρ * max C2 0 ≤ (ρ * u) ^ 2 := by
    have hrt : √(4 * ρ * max C2 0) ≤ ρ * u := by linarith
    calc 4 * ρ * max C2 0 = √(4 * ρ * max C2 0) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ (ρ * u) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt 2
  have hC2_bd : C2 ≤ (ρ / 4) * u ^ 2 := by
    have hmax : max C2 0 ≤ (ρ / 4) * u ^ 2 := by nlinarith
    exact (le_max_left C2 0).trans hmax
  have hC1_bd : C1 * u ≤ (ρ / 4) * u ^ 2 := by
    have hrt_nn : 0 ≤ √(4 * ρ * max C2 0) := Real.sqrt_nonneg _
    have h4 : 4 * C1 ≤ ρ * u := by linarith
    nlinarith
  linarith

private lemma convexOutsideBall_inner_lower_aux {d : ℕ} {Rdiff L : ℝ} {H : Euc(d) → ℝ}
    {g : Euc(d) → Euc(d)} {x xRef xStar : Euc(d)} (hL : 0 ≤ L)
    (hconv : ConvexOutsideBall Rdiff H) (hx : Rdiff < ‖x‖) (hxRef : Rdiff < ‖xRef‖)
    (hgx : HasGradientAt H (g x) x) (hgRef : HasGradientAt H (g xRef) xRef)
    (hlip : ‖g x - g xRef‖ ≤ L * ‖x - xRef‖) :
    -((‖g xRef‖ + L * ‖xRef - xStar‖) * ‖x - xStar‖) -
      (‖g xRef‖ * ‖xRef - xStar‖ +
        (‖g xRef‖ + L * ‖xRef - xStar‖) * ‖xRef - xStar‖) ≤
      ⟪g x, x - xStar⟫ := by
  have hmono : 0 ≤ ⟪g x - g xRef, x - xRef⟫ :=
    inner_sub_nonneg_of_convexOutsideBall hconv hx hxRef
      (by rw [regSubdiff_eq_singleton_of_hasGradientAt hgx]; exact mem_singleton _)
      (by rw [regSubdiff_eq_singleton_of_hasGradientAt hgRef]; exact mem_singleton _)
  have hrew : ⟪g x, x - xStar⟫ =
      ⟪g x - g xRef, x - xRef⟫ + ⟪g xRef, x - xRef⟫ + ⟪g x, xRef - xStar⟫ := by
    simp only [inner_sub_left, inner_sub_right]
    ring
  have hxref_le : ‖x - xRef‖ ≤ ‖x - xStar‖ + ‖xRef - xStar‖ := by
    calc ‖x - xRef‖ = ‖(x - xStar) - (xRef - xStar)‖ := by abel_nf
      _ ≤ ‖x - xStar‖ + ‖xRef - xStar‖ := norm_sub_le _ _
  have hgx_bd : ‖g x‖ ≤ ‖g xRef‖ + L * (‖x - xStar‖ + ‖xRef - xStar‖) := by
    calc ‖g x‖ = ‖g xRef + (g x - g xRef)‖ := by abel_nf
      _ ≤ ‖g xRef‖ + ‖g x - g xRef‖ := norm_add_le _ _
      _ ≤ ‖g xRef‖ + L * ‖x - xRef‖ := add_le_add le_rfl hlip
      _ ≤ ‖g xRef‖ + L * (‖x - xStar‖ + ‖xRef - xStar‖) := by gcongr
  have ht2 : -(‖g xRef‖ * (‖x - xStar‖ + ‖xRef - xStar‖)) ≤ ⟪g xRef, x - xRef⟫ := by
    have hcs := (abs_le.1 (abs_real_inner_le_norm (g xRef) (x - xRef))).1
    have hbd : ‖g xRef‖ * ‖x - xRef‖ ≤ ‖g xRef‖ * (‖x - xStar‖ + ‖xRef - xStar‖) :=
      mul_le_mul_of_nonneg_left hxref_le (norm_nonneg _)
    linarith
  have ht3 : -((‖g xRef‖ + L * (‖x - xStar‖ + ‖xRef - xStar‖)) * ‖xRef - xStar‖) ≤
      ⟪g x, xRef - xStar⟫ := by
    have hcs := (abs_le.1 (abs_real_inner_le_norm (g x) (xRef - xStar))).1
    have hbd : ‖g x‖ * ‖xRef - xStar‖ ≤
        (‖g xRef‖ + L * (‖x - xStar‖ + ‖xRef - xStar‖)) * ‖xRef - xStar‖ :=
      mul_le_mul_of_nonneg_right hgx_bd (norm_nonneg _)
    linarith
  linarith

private lemma superexp_core_inner_lower_aux {d : ℕ} {ρ₁ M₁ L₁ : ℝ} {g₁ : Euc(d) → Euc(d)}
    {x xRef x₁ xStar : Euc(d)} (hρ₁ : 0 < ρ₁) (hM₁ : 0 < M₁) (hL₁ : 0 ≤ L₁)
    (hx_far : ‖xStar - x₁‖ + M₁ + 1 < ‖x - xStar‖)
    (hsup : ρ₁ * ‖x - x₁‖ ^ 2 ≤ ⟪g₁ x, x - x₁⟫)
    (hlip : ‖g₁ x - g₁ xRef‖ ≤ L₁ * ‖x - xRef‖) :
    ρ₁ * ‖x - xStar‖ ^ 2 -
      (2 * ρ₁ * ‖xStar - x₁‖ + L₁ * ‖x₁ - xStar‖) * ‖x - xStar‖ -
      (‖g₁ xRef‖ + L₁ * ‖xRef - xStar‖) * ‖x₁ - xStar‖ ≤
      ⟪g₁ x, x - xStar⟫ := by
  have hrew : ⟪g₁ x, x - xStar⟫ = ⟪g₁ x, x - x₁⟫ + ⟪g₁ x, x₁ - xStar⟫ := by
    rw [show x - xStar = (x - x₁) + (x₁ - xStar) by abel, inner_add_right]
  have htri : ‖x - xStar‖ - ‖xStar - x₁‖ ≤ ‖x - x₁‖ := by
    have hsub := norm_sub_le (x - x₁) (xStar - x₁)
    rw [show (x - x₁) - (xStar - x₁) = x - xStar by abel] at hsub
    linarith
  have hdiff_nn : 0 ≤ ‖x - xStar‖ - ‖xStar - x₁‖ := by linarith
  have hsq : ‖x - xStar‖ ^ 2 - 2 * ‖xStar - x₁‖ * ‖x - xStar‖ ≤ ‖x - x₁‖ ^ 2 := by
    have hpow := pow_le_pow_left₀ hdiff_nn htri 2
    rw [sub_sq] at hpow
    linarith [sq_nonneg ‖xStar - x₁‖]
  have h1 : ρ₁ * ‖x - xStar‖ ^ 2 - 2 * ρ₁ * ‖xStar - x₁‖ * ‖x - xStar‖ ≤ ⟪g₁ x, x - x₁⟫ := by
    nlinarith
  have hxref_le : ‖x - xRef‖ ≤ ‖x - xStar‖ + ‖xRef - xStar‖ := by
    calc ‖x - xRef‖ = ‖(x - xStar) - (xRef - xStar)‖ := by abel_nf
      _ ≤ ‖x - xStar‖ + ‖xRef - xStar‖ := norm_sub_le _ _
  have hgx_bd : ‖g₁ x‖ ≤ ‖g₁ xRef‖ + L₁ * (‖x - xStar‖ + ‖xRef - xStar‖) := by
    calc ‖g₁ x‖ = ‖g₁ xRef + (g₁ x - g₁ xRef)‖ := by abel_nf
      _ ≤ ‖g₁ xRef‖ + ‖g₁ x - g₁ xRef‖ := norm_add_le _ _
      _ ≤ ‖g₁ xRef‖ + L₁ * ‖x - xRef‖ := add_le_add le_rfl hlip
      _ ≤ ‖g₁ xRef‖ + L₁ * (‖x - xStar‖ + ‖xRef - xStar‖) := by gcongr
  have h2 : -((‖g₁ xRef‖ + L₁ * (‖x - xStar‖ + ‖xRef - xStar‖)) * ‖x₁ - xStar‖) ≤
      ⟪g₁ x, x₁ - xStar⟫ := by
    have hcs := (abs_le.1 (abs_real_inner_le_norm (g₁ x) (x₁ - xStar))).1
    have hbd : ‖g₁ x‖ * ‖x₁ - xStar‖ ≤
        (‖g₁ xRef‖ + L₁ * (‖x - xStar‖ + ‖xRef - xStar‖)) * ‖x₁ - xStar‖ :=
      mul_le_mul_of_nonneg_right hgx_bd (norm_nonneg _)
    linarith
  linarith [norm_nonneg (xStar - x₁)]

private lemma superexp_add_convexOutsideBall_aux {d : ℕ} {Rdiff L₁ L₂ ρ₁ M₁ : ℝ}
    {H₂ : Euc(d) → ℝ} {g₁ g₂ : Euc(d) → Euc(d)} {xRef x₁ xStar : Euc(d)}
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hρ₁ : 0 < ρ₁) (hM₁ : 0 < M₁)
    (hxRef : Rdiff < ‖xRef‖) (hconv₂ : ConvexOutsideBall Rdiff H₂)
    (hgrad₂ : ∀ x, Rdiff < ‖x‖ → HasGradientAt H₂ (g₂ x) x)
    (hlip₁ : ∀ x y, Rdiff < ‖x‖ → Rdiff < ‖y‖ → ‖g₁ x - g₁ y‖ ≤ L₁ * ‖x - y‖)
    (hlip₂ : ∀ x y, Rdiff < ‖x‖ → Rdiff < ‖y‖ → ‖g₂ x - g₂ y‖ ≤ L₂ * ‖x - y‖)
    (hsup₁ : ∀ x, Rdiff < ‖x‖ → M₁ < ‖x - x₁‖ → ρ₁ * ‖x - x₁‖ ^ 2 ≤ ⟪g₁ x, x - x₁⟫) :
    ∃ MρU > (0 : ℝ), Rdiff + ‖xStar‖ ≤ MρU ∧
      ∀ x : Euc(d), MρU < ‖x - xStar‖ →
        Rdiff < ‖x‖ ∧ (ρ₁ / 2) * ‖x - xStar‖ ^ 2 ≤ ⟪g₁ x + g₂ x, x - xStar⟫ := by
  let C1 : ℝ := 2 * ρ₁ * ‖xStar - x₁‖ + L₁ * ‖x₁ - xStar‖ + ‖g₂ xRef‖ + L₂ * ‖xRef - xStar‖
  let C2 : ℝ := (‖g₁ xRef‖ + L₁ * ‖xRef - xStar‖) * ‖x₁ - xStar‖ +
    (2 * ‖g₂ xRef‖ + L₂ * ‖xRef - xStar‖) * ‖xRef - xStar‖
  let MρU : ℝ := max (Rdiff + ‖xStar‖)
    (max (‖xStar - x₁‖ + M₁ + 1) ((4 * C1 + √(4 * ρ₁ * max C2 0) + 1) / ρ₁))
  have hMρU_pos : 0 < MρU := lt_of_lt_of_le (by positivity)
    ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨MρU, hMρU_pos, le_max_left _ _, fun x hxU ↦ ?_⟩
  have hxR : Rdiff < ‖x‖ := by
    have h1 : Rdiff + ‖xStar‖ < ‖x - xStar‖ := (le_max_left _ _).trans_lt hxU
    have h2 := norm_sub_le x xStar
    linarith
  have hx_far : ‖xStar - x₁‖ + M₁ + 1 < ‖x - xStar‖ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hxU
  have hx₁ : M₁ < ‖x - x₁‖ := by
    have htri : ‖x - xStar‖ ≤ ‖x - x₁‖ + ‖x₁ - xStar‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    rw [norm_sub_rev x₁ xStar] at htri
    linarith
  have h₁ := superexp_core_inner_lower_aux hρ₁ hM₁ hL₁ hx_far (hsup₁ x hxR hx₁)
    (hlip₁ x xRef hxR hxRef)
  have h₂ := convexOutsideBall_inner_lower_aux (xStar := xStar) hL₂ hconv₂ hxR hxRef
    (hgrad₂ x hxR) (hgrad₂ xRef hxRef) (hlip₂ x xRef hxR hxRef)
  have htail := superexp_tail_quadratic_aux hρ₁ (by dsimp [C1]; positivity)
    (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hxU)
  refine ⟨hxR, ?_⟩
  rw [inner_add_left]
  dsimp [C1, C2] at htail
  linarith [show ‖g₂ xRef‖ * ‖xRef - xStar‖ + (‖g₂ xRef‖ + L₂ * ‖xRef - xStar‖) * ‖xRef - xStar‖ =
    (2 * ‖g₂ xRef‖ + L₂ * ‖xRef - xStar‖) * ‖xRef - xStar‖ by ring]

/-- **Superexponentiality of the regularized DAZ potential** (`prop:ergodic1` prep,
`main.tex:558-603`): under `StandingPotential F G` and `RegularAssumptions F G ρG M tmax`, if
either $G$ or $F$ is superexponential, then for every $t > 0$ there exist a global minimizer
$x_U^*$ of $U^t$, radius $M_U > 0$, modulus $\rho_U > 0$, exterior differentiability radius
$R_{\mathrm{diff}} > 0$, and Lipschitz gradient bound $L_U = L_F + t^{-1}$ on
$B_{R_{\mathrm{diff}}}^c(0)$ such that on $\|x - x_U^*\| > M_U$, `dazPotential F G t` has
gradient `dazDrift F G t x`, $\rho_U \|x - x_U^*\|^2 \le \langle \mathrm{dazDrift}\,F\,G\,t\,x,
x - x_U^* \rangle$, and `IsSuperexponentialWith (dazPotential F G t) x_U^* ρ_U M_U`. -/
theorem isSuperexponential_dazPotential {d : ℕ} {F G : Euc(d) → ℝ} {ρG M tmax t : ℝ}
    (hStand : StandingPotential F G) (hAss : RegularAssumptions F G ρG M tmax) (ht : 0 < t)
    (hs : IsSuperexponential G ∨ IsSuperexponential F) :
    ∃ (xStar : Euc(d)) (ρU MρU Rdiff : ℝ) (LU : ℝ≥0),
      0 < ρU ∧ 0 < MρU ∧ 0 < Rdiff ∧
      IsMinOn (dazPotential F G t) Set.univ xStar ∧
      IsSuperexponentialWith (dazPotential F G t) xStar ρU MρU ∧
      LipschitzOnWith LU (dazDrift F G t) {x : Euc(d) | Rdiff < ‖x‖} ∧
      ∀ x : Euc(d), Rdiff < ‖x‖ →
        HasGradientAt (dazPotential F G t) (dazDrift F G t x) x ∧
        (MρU < ‖x - xStar‖ →
          ρU * ‖x - xStar‖ ^ 2 ≤ ⟪dazDrift F G t x, x - xStar⟫) := by
  have hStand' := hStand
  have hAss' := hAss
  rcases hStand with ⟨_, hG0, _⟩
  rcases hAss with ⟨⟨LF, hF_grad, hF_lip⟩, ⟨_, hG_wc⟩, _, ⟨hM, hF_conv, hG_conv⟩, _⟩
  obtain ⟨xStar, hxStar⟩ := exists_isMinOn_dazPotential hStand' hAss' ht.le
  obtain ⟨RG, _, _, _, hM_grad, hM_grad_lip⟩ := moreau_diffble_outside hG_conv hG_wc hG0 ht
  obtain ⟨RM, _, hM_conv⟩ := convexOutsideBall_moreauEnv hG_conv hG_wc hG0 ht
  let Rdiff : ℝ := max (max M RG) RM
  have hRdiff_pos : 0 < Rdiff := by positivity
  have hxRG_of : ∀ {x : Euc(d)}, Rdiff < ‖x‖ → RG < ‖x‖ := fun hx ↦
    ((le_max_right M RG).trans (le_max_left _ _)).trans_lt hx
  have hxM_of : ∀ {x : Euc(d)}, Rdiff < ‖x‖ → M < ‖x‖ := fun hx ↦
    ((le_max_left M RG).trans (le_max_left _ _)).trans_lt hx
  have hxRM_of : ∀ {x : Euc(d)}, Rdiff < ‖x‖ → RM < ‖x‖ := fun hx ↦
    (le_max_right _ _).trans_lt hx
  have hdrift_grad : ∀ x : Euc(d), Rdiff < ‖x‖ →
      HasGradientAt (dazPotential F G t) (dazDrift F G t x) x := fun x hx ↦ by
    rw [show dazPotential F G t = fun z ↦ F z + moreauEnv G t z from rfl, dazDrift_def,
      hasGradientAt_iff_hasFDerivAt, map_add]
    exact (hF_grad x).hasFDerivAt.add (hM_grad x (hxRG_of hx)).hasFDerivAt
  let gM : Euc(d) → Euc(d) := fun x ↦ t⁻¹ • (x - proxSel G t x)
  have hM_lip : ∀ x y : Euc(d), Rdiff < ‖x‖ → Rdiff < ‖y‖ → ‖gM x - gM y‖ ≤ t⁻¹ * ‖x - y‖ := by
    intro x y hx hy
    have hd := hM_grad_lip.dist_le_mul x (hxRG_of hx) y (hxRG_of hy)
    rw [Real.coe_toNNReal _ (inv_nonneg.2 ht.le), dist_eq_norm, dist_eq_norm,
      (hM_grad x (hxRG_of hx)).gradient, (hM_grad y (hxRG_of hy)).gradient] at hd
    exact hd
  have hF_lip_bd : ∀ x y : Euc(d), Rdiff < ‖x‖ → Rdiff < ‖y‖ →
      ‖gradient F x - gradient F y‖ ≤ (LF : ℝ) * ‖x - y‖ := fun x y _ _ ↦ by
    simpa [dist_eq_norm] using hF_lip.dist_le_mul x y
  have hdrift_lip :
      LipschitzOnWith (LF + Real.toNNReal t⁻¹) (dazDrift F G t) {x : Euc(d) | Rdiff < ‖x‖} := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_add, Real.coe_toNNReal _ (inv_nonneg.2 ht.le),
      dazDrift_def, dazDrift_def, add_mul]
    rw [show (gradient F x + gM x) - (gradient F y + gM y) =
      (gradient F x - gradient F y) + (gM x - gM y) by abel]
    exact (norm_add_le _ _).trans (add_le_add (hF_lip_bd x y hx hy) (hM_lip x y hx hy))
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨xStar, 1, 1, Rdiff, LF + Real.toNNReal t⁻¹, one_pos, one_pos, hRdiff_pos,
      hxStar, ⟨hxStar, one_pos, one_pos, fun x hx ↦ ?_⟩, hdrift_lip, fun x hx ↦ ?_⟩
    · exfalso
      have hx0 : ‖x - xStar‖ = 0 := by simp [Subsingleton.elim x xStar]
      linarith
    · exfalso
      have hx0 : ‖x‖ = 0 := by simp [Subsingleton.elim x 0]
      linarith
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
  let xRef : Euc(d) := EuclideanSpace.single ⟨0, hd_pos⟩ (Rdiff + 1)
  have hxRef_Rdiff : Rdiff < ‖xRef‖ := by
    have hn : ‖xRef‖ = Rdiff + 1 := by
      simp [xRef, EuclideanSpace.single, PiLp.norm_single,
        abs_of_pos (by positivity : 0 < Rdiff + 1)]
    linarith
  have hF_conv' : ConvexOutsideBall Rdiff F := fun x y hx hy ↦
    hF_conv (hxM_of hx) (hxM_of hy)
  have hM_conv' : ConvexOutsideBall Rdiff (moreauEnv G t) := fun x y hx hy ↦
    hM_conv (hxRM_of hx) (hxRM_of hy)
  obtain ⟨ρU, MρU, hρU, hMρU, hbound⟩ : ∃ ρU MρU : ℝ, 0 < ρU ∧ 0 < MρU ∧
      (∀ x : Euc(d), MρU < ‖x - xStar‖ →
        Rdiff < ‖x‖ ∧ ρU * ‖x - xStar‖ ^ 2 ≤ ⟪dazDrift F G t x, x - xStar⟫) := by
    rcases hs with ⟨xG, ρG', MρG, hsG⟩ | ⟨xF, ρF, MρF, hsF⟩
    · obtain ⟨MρM, hMρM, _, hM_sup⟩ := isSuperexponentialWith_moreauEnv hG_conv hG_wc ht hsG
      let ρM : ℝ := min (ρG' / 4) (1 / (2 * t))
      have hρM : 0 < ρM := lt_min (by linarith [hsG.2.1]) (by positivity)
      obtain ⟨MρU, hMρU, _, haux⟩ := superexp_add_convexOutsideBall_aux
        (inv_nonneg.2 ht.le) (NNReal.coe_nonneg LF) hρM hMρM hxRef_Rdiff hF_conv'
        (fun x _ ↦ hF_grad x) hM_lip hF_lip_bd fun x hx hxM ↦ by
          have hg := hM_sup x hxM
          rw [hg.1.gradient] at hg
          exact hg.2
      refine ⟨ρM / 2, MρU, half_pos hρM, hMρU, fun x hx ↦ ?_⟩
      obtain ⟨hxR, hle⟩ := haux x hx
      refine ⟨hxR, ?_⟩
      rwa [show gM x + gradient F x = dazDrift F G t x by rw [dazDrift_def, add_comm]] at hle
    · obtain ⟨_, hρF, hMρF, hF_sup⟩ := hsF
      obtain ⟨MρU, hMρU, _, haux⟩ := superexp_add_convexOutsideBall_aux
        (NNReal.coe_nonneg LF) (inv_nonneg.2 ht.le) hρF hMρF hxRef_Rdiff hM_conv'
        (fun x hx ↦ hM_grad x (hxRG_of hx)) hF_lip_bd hM_lip fun x _ hxF ↦
          hF_sup x hxF (gradient F x) (by
            rw [regSubdiff_eq_singleton_of_hasGradientAt (hF_grad x)]; exact mem_singleton _)
      exact ⟨ρF / 2, MρU, half_pos hρF, hMρU, haux⟩
  refine ⟨xStar, ρU, MρU, Rdiff, LF + Real.toNNReal t⁻¹, hρU, hMρU, hRdiff_pos, hxStar,
    ⟨hxStar, hρU, hMρU, fun x hxU v hv ↦ ?_⟩, hdrift_lip,
    fun x hxR ↦ ⟨hdrift_grad x hxR, fun hxU ↦ (hbound x hxU).2⟩⟩
  obtain ⟨hxR, hge⟩ := hbound x hxU
  rw [regSubdiff_eq_singleton_of_hasGradientAt (hdrift_grad x hxR), mem_singleton_iff] at hv
  exact hv ▸ hge

end Superexponentiality

/-! ### 3. Proximal Growth Bounds and `phiBound` Estimates (`lem:prox_growth_bound`) -/

section ProxGrowthAndPhiBound

/-- **Proximal growth bound** (`lem:prox_growth_bound`, `main.tex:1843-1858`): if $G$ is weakly
convex and superexponential, then for every $t > 0$ there exist $R > 0$ and
$c > 0$ such that $\|p\| \le \|x\| + c$ for all $\|x\| > R$ and $p \in \mathrm{prox}_{tG}(x)$. -/
theorem prox_growth_bound {d : ℕ} {ρG t : ℝ} {G : Euc(d) → ℝ}
    (hG : NonsmoothOptimization.IsWeaklyConvex ρG G) (ht : 0 < t)
    (hsG : IsSuperexponential G) :
    ∃ (R c : ℝ), 0 < R ∧ 0 < c ∧ ∀ x : Euc(d), R < ‖x‖ → ∀ p ∈ proxSet G t x, ‖p‖ ≤ ‖x‖ + c := by
  obtain ⟨xStar, ρ, Mρ, _, _, _, hsup⟩ := hsG
  obtain ⟨R, hRpos, hR⟩ := prox_coercive hG ht (Mρ + ‖xStar‖)
  refine ⟨R, 2 * ‖xStar‖ + 1, hRpos, by positivity, fun x hx p hp ↦ ?_⟩
  have hp_gt : Mρ < ‖p - xStar‖ := by
    have h1 : Mρ + ‖xStar‖ < ‖p‖ := hR x hx p hp
    have h2 : ‖p‖ ≤ ‖p - xStar‖ + ‖xStar‖ := by
      calc ‖p‖ = ‖(p - xStar) + xStar‖ := by abel_nf
        _ ≤ ‖p - xStar‖ + ‖xStar‖ := norm_add_le _ _
    linarith
  let v : Euc(d) := t⁻¹ • (x - p)
  have hv : v ∈ regSubdiff G p := smul_sub_mem_regSubdiff_of_mem_proxSet ht hp
  have hv_ge : 0 ≤ ⟪p - xStar, v⟫ := by
    rw [real_inner_comm]
    exact le_trans (by positivity) (hsup p hp_gt v hv)
  have hx_eq : x - xStar = (p - xStar) + t • v := by
    dsimp [v]
    rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    abel
  have hsq : ‖p - xStar‖ ^ 2 ≤ ‖x - xStar‖ ^ 2 := by
    rw [hx_eq, norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht.le, real_inner_smul_right]
    have h1 : 0 ≤ 2 * (t * ⟪p - xStar, v⟫) := by positivity
    have h2 : 0 ≤ (t * ‖v‖) ^ 2 := sq_nonneg _
    linarith
  have hpx_norm : ‖p - xStar‖ ≤ ‖x - xStar‖ :=
    le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg _) hsq
  calc ‖p‖ = ‖(p - xStar) + xStar‖ := by abel_nf
    _ ≤ ‖p - xStar‖ + ‖xStar‖ := norm_add_le _ _
    _ ≤ ‖x - xStar‖ + ‖xStar‖ := add_le_add hpx_norm le_rfl
    _ ≤ (‖x‖ + ‖xStar‖) + ‖xStar‖ := add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ ‖x‖ + (2 * ‖xStar‖ + 1) := by linarith

/-- General proximal growth bound under convexity outside a ball (`remark:ass` item 5,
`main.tex:441`): if $G$ is $\rho_G$-weakly convex, bounded below, and convex outside $B_M(0)$,
then $\|p\| \le \|x\| + c$ for sufficiently large $\|x\|$ and $p \in \mathrm{prox}_{tG}(x)$. -/
theorem prox_growth_bound_of_convexOutsideBall {d : ℕ} {M ρG c₀ t : ℝ} {G : Euc(d) → ℝ}
    (hconv : ConvexOutsideBall M G) (hG : NonsmoothOptimization.IsWeaklyConvex ρG G)
    (hc₀ : ∀ y, c₀ ≤ G y) (ht : 0 < t) :
    ∃ (R c : ℝ), 0 < R ∧ 0 < c ∧ ∀ x : Euc(d), R < ‖x‖ → ∀ p ∈ proxSet G t x, ‖p‖ ≤ ‖x‖ + c := by
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨1, 1, one_pos, one_pos, fun x hx ↦ ?_⟩
    exfalso
    have hx0 : ‖x‖ = 0 := by simp [Subsingleton.elim x 0]
    linarith
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
  have hM' : max M 1 > 0 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  let M' : ℝ := max M 1 + 1
  let y₀ : Euc(d) := EuclideanSpace.single ⟨0, hd_pos⟩ M'
  have hy₀_norm : ‖y₀‖ = M' := by
    simp [y₀, EuclideanSpace.single, PiLp.norm_single, abs_of_pos (by positivity : 0 < M')]
  obtain ⟨R, hRpos, hR⟩ := prox_coercive hG ht M'
  let c : ℝ := √(max 0 (4 * M' ^ 2 + 2 * t * (G y₀ - c₀))) + 1
  refine ⟨R, c, hRpos, by positivity, fun x hx p hp ↦ ?_⟩
  have hp_M : M < ‖p‖ := by
    have : M < M' := by dsimp [M']; linarith [le_max_left M 1]
    exact this.trans (hR x hx p hp)
  have hy₀_M : M < ‖y₀‖ := by rw [hy₀_norm]; dsimp [M']; linarith [le_max_left M 1]
  have hG_cont : Continuous G := continuous_of_isWeaklyConvex hG
  have hG_sub : ∀ a ∈ Ioo (0 : ℝ) 1,
      G ((1 - a) • p + a • y₀) ≤ (1 - a) * G p + a * G y₀ := fun a ha ↦
    hconv hp_M hy₀_M (sub_nonneg.2 ha.2.le) ha.1.le (by ring)
  let v : Euc(d) := t⁻¹ • (x - p)
  have hv_mem : v ∈ regSubdiff G p := smul_sub_mem_regSubdiff_of_mem_proxSet ht hp
  have hv_ineq : ⟪v, y₀ - p⟫ ≤ G y₀ - G p := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    by_cases hpy : y₀ = p
    · subst hpy; simp [hε.le]
    have hnorm_pos : 0 < ‖y₀ - p‖ := norm_sub_pos_iff.mpr hpy
    rw [mem_regSubdiff_iff] at hv_mem
    obtain ⟨δ, hδ, hsub⟩ := hv_mem (ε / (2 * ‖y₀ - p‖)) (by positivity)
    let a : ℝ := min (1 / 2) (δ / (2 * ‖y₀ - p‖))
    have ha_pos : 0 < a := lt_min (by norm_num) (by positivity)
    have ha_lt1 : a < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let z : Euc(d) := (1 - a) • p + a • y₀
    have hzp : z - p = a • (y₀ - p) := by dsimp [z]; module
    have hzp_lt : ‖z - p‖ < δ := by
      rw [hzp, norm_smul, Real.norm_of_nonneg ha_pos.le]
      have h1 : a ≤ δ / (2 * ‖y₀ - p‖) := min_le_right _ _
      have h2 : a * ‖y₀ - p‖ ≤ δ / 2 := by
        calc a * ‖y₀ - p‖ ≤ (δ / (2 * ‖y₀ - p‖)) * ‖y₀ - p‖ :=
              mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
          _ = δ / 2 := by field_simp
      exact h2.trans_lt (half_lt_self hδ)
    have h1 := hsub z hzp_lt
    have h2 := hG_sub a ⟨ha_pos, ha_lt1⟩
    rw [hzp, norm_smul, Real.norm_of_nonneg ha_pos.le, inner_smul_right] at h1
    have h_mul : a * ⟪v, y₀ - p⟫ - a * (ε / (2 * ‖y₀ - p‖) * ‖y₀ - p‖) ≤ a * (G y₀ - G p) := by
      linarith
    have h_div := le_of_mul_le_mul_left (by
      have heq : ε / (2 * ‖y₀ - p‖) * ‖y₀ - p‖ = ε / 2 := by field_simp
      rw [heq] at h_mul
      linarith : a * ⟪v, y₀ - p⟫ ≤ a * (G y₀ - G p + ε / 2)) ha_pos
    linarith
  have hx_eq : x = p + t • v := by
    dsimp [v]; rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]; abel
  have hsq : ‖x‖ ^ 2 = ‖p‖ ^ 2 + 2 * t * ⟪v, p⟫ + t ^ 2 * ‖v‖ ^ 2 := by
    rw [hx_eq, norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht.le, real_inner_smul_right,
      real_inner_comm]
    ring
  have hinner_p : -(‖v‖ * M') - (G y₀ - c₀) ≤ ⟪v, p⟫ := by
    have h1 : ⟪v, y₀⟫ - (G y₀ - c₀) ≤ ⟪v, p⟫ := by
      have : ⟪v, y₀ - p⟫ = ⟪v, y₀⟫ - ⟪v, p⟫ := inner_sub_right _ _ _
      linarith [hc₀ p]
    have h2 : -(‖v‖ * M') ≤ ⟪v, y₀⟫ := by
      have hcs := abs_real_inner_le_norm v y₀
      rw [hy₀_norm] at hcs
      linarith [(abs_le.1 hcs).1]
    linarith
  have hsq_p : ‖p‖ ^ 2 ≤ ‖x‖ ^ 2 + (4 * M' ^ 2 + 2 * t * (G y₀ - c₀)) := by
    have hquad : 0 ≤ (t * ‖v‖ - M') ^ 2 := sq_nonneg _
    nlinarith [ht.le]
  have hc_ge : √(max 0 (4 * M' ^ 2 + 2 * t * (G y₀ - c₀))) ≤ c := by dsimp [c]; linarith
  have hsq_rhs : ‖p‖ ^ 2 ≤ (‖x‖ + c) ^ 2 := by
    have h1 : 4 * M' ^ 2 + 2 * t * (G y₀ - c₀) ≤ c ^ 2 := by
      have hmax : max 0 (4 * M' ^ 2 + 2 * t * (G y₀ - c₀)) =
          √(max 0 (4 * M' ^ 2 + 2 * t * (G y₀ - c₀))) ^ 2 :=
        (Real.sq_sqrt (le_max_left _ _)).symm
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hc_ge 2
      exact (le_max_right _ _).trans (hmax.trans_le h2)
    have h2 : 0 ≤ 2 * ‖x‖ * c := by positivity
    nlinarith
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq_rhs

/-- Boundedness of the defining set of `phiBound G tmax s` whenever `G` is $\rho_G$-weakly
convex and bounded below. -/
theorem bddAbove_phiBound {d : ℕ} {ρG c : ℝ} {G : Euc(d) → ℝ}
    (hG : NonsmoothOptimization.IsWeaklyConvex ρG G) (hc : ∀ y, c ≤ G y) (tmax s : ℝ) :
    BddAbove {r : ℝ | ∃ (x : Euc(d)) (t : ℝ) (q p : Euc(d)),
      ‖x‖ ≤ s ∧ 0 < t ∧ t ≤ tmax ∧ q ∈ proxSet G t x ∧ p ∈ regSubdiff G q ∧ r = ‖p‖} := by
  have hG_cont : Continuous G := continuous_of_isWeaklyConvex hG
  have hbddG : BddAbove (G '' Metric.closedBall (0 : Euc(d)) (max s 0)) :=
    (isCompact_closedBall (0 : Euc(d)) (max s 0)).bddAbove_image hG_cont.continuousOn
  let MG : ℝ := max (sSup (G '' Metric.closedBall (0 : Euc(d)) (max s 0))) c
  let Rq : ℝ := max s 0 + √(2 * tmax * (MG - c))
  obtain ⟨C, hC, hC_bd⟩ := regSubdiff_bdd_on_closedBall_of_isWeaklyConvex hG Rq
  refine ⟨C, ?_⟩
  rintro r ⟨x, t, q, p, hx, ht0, htt, hq, hp, rfl⟩
  have hx_ball : x ∈ Metric.closedBall (0 : Euc(d)) (max s 0) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hx.trans (le_max_left s 0)
  have hGx_le : G x ≤ MG :=
    (le_csSup hbddG (mem_image_of_mem G hx_ball)).trans (le_max_left _ c)
  have hxq_sq : ‖x - q‖ ^ 2 ≤ 2 * tmax * (MG - c) := by
    have hmin := add_div_le_of_mem_proxSet ht0 hq x
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, add_zero] at hmin
    have h1 : ‖x - q‖ ^ 2 / (2 * t) ≤ MG - c := by linarith [hc q]
    have h2 : ‖x - q‖ ^ 2 ≤ (2 * t) * (MG - c) := by
      rw [div_le_iff₀ (by positivity)] at h1
      linarith
    have hMGc : 0 ≤ MG - c := sub_nonneg.2 (le_max_right _ _)
    exact h2.trans (mul_le_mul_of_nonneg_right (by linarith) hMGc)
  have hxq_le : ‖x - q‖ ≤ √(2 * tmax * (MG - c)) := by
    calc ‖x - q‖ = √(‖x - q‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √(2 * tmax * (MG - c)) := Real.sqrt_le_sqrt hxq_sq
  have hq_ball : q ∈ Metric.closedBall (0 : Euc(d)) Rq := by
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖q‖ = ‖x - (x - q)‖ := by abel_nf
      _ ≤ ‖x‖ + ‖x - q‖ := norm_sub_le _ _
      _ ≤ max s 0 + √(2 * tmax * (MG - c)) := add_le_add (hx.trans (le_max_left s 0)) hxq_le
  exact hC_bd q hq_ball p hp

/-- For `G` globally `LG`-Lipschitz, `phiBound G tmax s ≤ LG` (`remark:ass` item 5,
`main.tex:437`). -/
theorem phiBound_le_of_lipschitzWith {d : ℕ} {LG : ℝ≥0} {G : Euc(d) → ℝ}
    (hG : LipschitzWith LG G) (tmax s : ℝ) : phiBound G tmax s ≤ (LG : ℝ) := by
  rw [phiBound_def]
  refine Real.sSup_le ?_ (NNReal.coe_nonneg LG)
  rintro r ⟨x, t, q, p, _, _, _, _, hp, rfl⟩
  by_cases hp0 : p = 0
  · subst hp0; simp
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.2 hp0
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [mem_regSubdiff_iff] at hp
  obtain ⟨δ, hδ, hsub⟩ := hp ε hε
  let α : ℝ := min 1 (δ / (2 * ‖p‖))
  have hα_pos : 0 < α := lt_min one_pos (by positivity)
  let y : Euc(d) := q + α • p
  have hyq : y - q = α • p := by dsimp [y]; abel
  have hyq_norm : ‖y - q‖ = α * ‖p‖ := by
    rw [hyq, norm_smul, Real.norm_of_nonneg hα_pos.le]
  have hyq_lt : ‖y - q‖ < δ := by
    rw [hyq_norm]
    have h1 : α ≤ δ / (2 * ‖p‖) := min_le_right _ _
    have h2 : α * ‖p‖ ≤ δ / 2 := by
      calc α * ‖p‖ ≤ (δ / (2 * ‖p‖)) * ‖p‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ = δ / 2 := by field_simp
    exact h2.trans_lt (half_lt_self hδ)
  have hsub_y := hsub y hyq_lt
  have hG_lip : G y - G q ≤ (LG : ℝ) * ‖y - q‖ := by
    have hd := hG.dist_le_mul y q
    rw [Real.dist_eq, dist_eq_norm] at hd
    exact (le_abs_self _).trans hd
  have hinner : ⟪p, y - q⟫ = α * ‖p‖ ^ 2 := by
    rw [hyq, inner_smul_right, real_inner_self_eq_norm_sq]
  rw [hinner, hyq_norm] at hsub_y
  rw [hyq_norm] at hG_lip
  have hmul : ‖p‖ * (α * ‖p‖) ≤ ((LG : ℝ) + ε) * (α * ‖p‖) := by linarith
  exact le_of_mul_le_mul_right hmul (mul_pos hα_pos hp_pos)

/-- Measurability of `x ↦ phiBound G tmax ‖x‖`: `s ↦ phiBound G tmax s` is monotone under weak
convexity + boundedness below (`bddAbove_phiBound`), hence Borel measurable. -/
theorem measurable_phiBound_norm {d : ℕ} {ρG c : ℝ} {G : Euc(d) → ℝ}
    (hG : NonsmoothOptimization.IsWeaklyConvex ρG G) (hc : ∀ y, c ≤ G y) (tmax : ℝ) :
    Measurable (fun x : Euc(d) ↦ phiBound G tmax ‖x‖) := by
  have hmono : Monotone (fun s : ℝ ↦ phiBound G tmax s) := fun s₁ s₂ hs ↦
    phiBound_mono hs (bddAbove_phiBound hG hc tmax s₂)
  exact hmono.measurable.comp continuous_norm.measurable

/-- Under `LipschitzWith LG G` and `Integrable (exp ∘ (-dazPotential F G tmax))`, item 4 of
`RegularAssumptions` follows automatically (`remark:ass` item 5, `main.tex:437`). -/
theorem integrable_phiBound_sq_of_lipschitzWith {d : ℕ} {F G : Euc(d) → ℝ} {ρG c tmax : ℝ}
    {LG : ℝ≥0} (hG : NonsmoothOptimization.IsWeaklyConvex ρG G) (hc : ∀ y, c ≤ G y)
    (hLip : LipschitzWith LG G)
    (hInt : Integrable (fun x : Euc(d) ↦ Real.exp (-dazPotential F G tmax x)) volume) :
    Integrable (fun x : Euc(d) ↦ phiBound G tmax ‖x‖ ^ 2 *
      Real.exp (-dazPotential F G tmax x)) volume := by
  have hmeas : AEStronglyMeasurable (fun x : Euc(d) ↦ phiBound G tmax ‖x‖ ^ 2 *
      Real.exp (-dazPotential F G tmax x)) volume :=
    ((measurable_phiBound_norm hG hc tmax).pow_const 2).aestronglyMeasurable.mul
      hInt.aestronglyMeasurable
  refine (hInt.const_mul ((LG : ℝ) ^ 2)).mono' hmeas (.of_forall fun x ↦ ?_)
  have hphi_nn : 0 ≤ phiBound G tmax ‖x‖ := phiBound_nonneg G tmax ‖x‖
  have hphi_le : phiBound G tmax ‖x‖ ≤ (LG : ℝ) := phiBound_le_of_lipschitzWith hLip tmax ‖x‖
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hphi_nn hphi_le 2) (Real.exp_pos _).le

/-- Linear upper bound on `dazDrift F G t` and uniform boundedness on closed balls (`main.tex:579`,
`1140`): for any $t > 0$ under `StandingPotential F G` and `RegularAssumptions F G ρG M tmax`,
`dazDrift F G t` is bounded on every closed ball. -/
theorem norm_dazDrift_le_on_closedBall {d : ℕ} {F G : Euc(d) → ℝ} {ρG M tmax t : ℝ}
    (hStand : StandingPotential F G) (hAss : RegularAssumptions F G ρG M tmax) (ht : 0 < t)
    (R : ℝ) :
    ∃ B > (0 : ℝ), ∀ x ∈ Metric.closedBall (0 : Euc(d)) R, ‖dazDrift F G t x‖ ≤ B := by
  rcases hStand with ⟨_, hG0, _⟩
  rcases hAss with ⟨⟨LF, _, hF_lip⟩, ⟨_, hG_wc⟩, _, _⟩
  have hG_cont : Continuous G := continuous_of_isWeaklyConvex hG_wc
  have hbddG : BddAbove (G '' Metric.closedBall (0 : Euc(d)) (max R 0)) :=
    (isCompact_closedBall (0 : Euc(d)) (max R 0)).bddAbove_image hG_cont.continuousOn
  let MG : ℝ := max (sSup (G '' Metric.closedBall (0 : Euc(d)) (max R 0))) 0
  let BF : ℝ := ‖gradient F 0‖ + (LF : ℝ) * max R 0
  let B : ℝ := BF + t⁻¹ * √(2 * t * MG) + 1
  refine ⟨B, by positivity, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  have hx_ball : x ∈ Metric.closedBall (0 : Euc(d)) (max R 0) := by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hx.trans (le_max_left R 0)
  have hGx_le : G x ≤ MG :=
    (le_csSup hbddG (mem_image_of_mem G hx_ball)).trans (le_max_left _ 0)
  let p : Euc(d) := proxSel G t x
  have hp : p ∈ proxSet G t x := proxSel_mem hG_cont hG0 ht x
  have hxp_sq : ‖x - p‖ ^ 2 ≤ 2 * t * MG := by
    have hmin := add_div_le_of_mem_proxSet ht hp x
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, add_zero] at hmin
    have h1 : ‖x - p‖ ^ 2 / (2 * t) ≤ MG := by linarith [hG0 p]
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  have hxp_le : ‖x - p‖ ≤ √(2 * t * MG) := by
    calc ‖x - p‖ = √(‖x - p‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √(2 * t * MG) := Real.sqrt_le_sqrt hxp_sq
  have hFx_le : ‖gradient F x‖ ≤ BF := by
    have hd := hF_lip.dist_le_mul x 0
    rw [dist_eq_norm, dist_zero_right] at hd
    calc ‖gradient F x‖ ≤ ‖gradient F 0‖ + ‖gradient F x - gradient F 0‖ := by
          calc ‖gradient F x‖ = ‖gradient F 0 + (gradient F x - gradient F 0)‖ := by abel_nf
            _ ≤ ‖gradient F 0‖ + ‖gradient F x - gradient F 0‖ := norm_add_le _ _
      _ ≤ ‖gradient F 0‖ + (LF : ℝ) * ‖x‖ := add_le_add le_rfl hd
      _ ≤ ‖gradient F 0‖ + (LF : ℝ) * max R 0 := by
          gcongr; exact hx.trans (le_max_left R 0)
  rw [dazDrift_def]
  calc ‖gradient F x + t⁻¹ • (x - p)‖
      ≤ ‖gradient F x‖ + ‖t⁻¹ • (x - p)‖ := norm_add_le _ _
    _ = ‖gradient F x‖ + t⁻¹ * ‖x - p‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le)]
    _ ≤ BF + t⁻¹ * √(2 * t * MG) := add_le_add hFx_le (mul_le_mul_of_nonneg_left hxp_le
        (inv_nonneg.2 ht.le))
    _ ≤ B := by dsimp [B]; linarith

/-- Global affine bound on `‖dazDrift F G t x‖` centered at any basepoint `x₀ : Euc(d)` for any
`t > 0` (`main.tex:579`): `∃ C > 0, ∀ x, ‖dazDrift F G t x‖ ≤ L * ‖x - x₀‖ + C`. -/
theorem norm_dazDrift_le_linear {d : ℕ} {F G : Euc(d) → ℝ} {ρG M tmax t : ℝ}
    (hStand : StandingPotential F G) (hAss : RegularAssumptions F G ρG M tmax) (ht : 0 < t)
    (x₀ : Euc(d)) :
    ∃ (L C : ℝ), 0 < L ∧ 0 < C ∧ ∀ x : Euc(d), ‖dazDrift F G t x‖ ≤ L * ‖x - x₀‖ + C := by
  have hStand' := hStand
  have hAss' := hAss
  rcases hStand with ⟨_, hG0, _⟩
  rcases hAss with ⟨⟨LF, _, hF_lip⟩, ⟨_, hG_wc⟩, _, ⟨_, _, hG_conv⟩, _⟩
  obtain ⟨R, hR_pos, _, _, hM_grad, hM_grad_lip⟩ :=
    moreau_diffble_outside hG_conv hG_wc hG0 ht
  obtain ⟨B, hB_pos, hB⟩ := norm_dazDrift_le_on_closedBall hStand' hAss' ht R
  let L : ℝ := (LF : ℝ) + t⁻¹ + 1
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨L, B + 1, by positivity, by positivity, fun x ↦ ?_⟩
    have hx_ball : x ∈ Metric.closedBall (0 : Euc(0)) R := by
      rw [Metric.mem_closedBall, dist_zero_right, Subsingleton.elim x 0, norm_zero]
      exact hR_pos.le
    have hBx := hB x hx_ball
    have h0 : 0 ≤ L * ‖x - x₀‖ := by positivity
    linarith
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
  let xRef : Euc(d) := EuclideanSpace.single ⟨0, hd_pos⟩ (R + 1)
  have hxRef_R : R < ‖xRef‖ := by
    simp [xRef, EuclideanSpace.single, PiLp.norm_single, abs_of_pos (by positivity : 0 < R + 1)]
  let C : ℝ := max B (‖dazDrift F G t xRef‖ + L * ‖x₀ - xRef‖) + 1
  refine ⟨L, C, by positivity, by positivity, fun x ↦ ?_⟩
  by_cases hx : ‖x‖ ≤ R
  · have hx_ball : x ∈ Metric.closedBall (0 : Euc(d)) R := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hx
    have h1 := hB x hx_ball
    have h2 : 0 ≤ L * ‖x - x₀‖ := by positivity
    have h3 : B ≤ C := by
      dsimp [C]; linarith [le_max_left B (‖dazDrift F G t xRef‖ + L * ‖x₀ - xRef‖)]
    linarith
  · push Not at hx
    have hdiff_F : ‖gradient F x - gradient F xRef‖ ≤ (LF : ℝ) * ‖x - xRef‖ := by
      simpa [dist_eq_norm] using hF_lip.dist_le_mul x xRef
    have hdiff_M : ‖gradient (moreauEnv G t) x - gradient (moreauEnv G t) xRef‖ ≤
        t⁻¹ * ‖x - xRef‖ := by
      have hd := hM_grad_lip.dist_le_mul x hx xRef hxRef_R
      rwa [Real.coe_toNNReal _ (inv_nonneg.2 ht.le), dist_eq_norm, dist_eq_norm] at hd
    have hd_x : dazDrift F G t x = gradient F x + gradient (moreauEnv G t) x := by
      rw [dazDrift_def, (hM_grad x hx).gradient]
    have hd_ref : dazDrift F G t xRef = gradient F xRef + gradient (moreauEnv G t) xRef := by
      rw [dazDrift_def, (hM_grad xRef hxRef_R).gradient]
    have hdiff : ‖dazDrift F G t x - dazDrift F G t xRef‖ ≤ L * ‖x - xRef‖ := by
      rw [hd_x, hd_ref]
      have hrew : (gradient F x + gradient (moreauEnv G t) x) -
          (gradient F xRef + gradient (moreauEnv G t) xRef) =
          (gradient F x - gradient F xRef) +
            (gradient (moreauEnv G t) x - gradient (moreauEnv G t) xRef) := by abel
      rw [hrew]
      have htri := (norm_add_le _ _).trans (add_le_add hdiff_F hdiff_M)
      have hle : ((LF : ℝ) + t⁻¹) * ‖x - xRef‖ ≤ L * ‖x - xRef‖ := by
        dsimp [L]; nlinarith [norm_nonneg (x - xRef)]
      linarith
    have htri_x : ‖x - xRef‖ ≤ ‖x - x₀‖ + ‖x₀ - xRef‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hdrift_tri : ‖dazDrift F G t x‖ ≤
        ‖dazDrift F G t xRef‖ + ‖dazDrift F G t x - dazDrift F G t xRef‖ := by
      calc ‖dazDrift F G t x‖ =
            ‖dazDrift F G t xRef + (dazDrift F G t x - dazDrift F G t xRef)‖ := by abel_nf
        _ ≤ _ := norm_add_le _ _
    have hC_ge : ‖dazDrift F G t xRef‖ + L * ‖x₀ - xRef‖ ≤ C := by
      dsimp [C]; linarith [le_max_right B (‖dazDrift F G t xRef‖ + L * ‖x₀ - xRef‖)]
    have hmul_L : L * ‖x - xRef‖ ≤ L * ‖x - x₀‖ + L * ‖x₀ - xRef‖ := by
      have hL_nn : 0 ≤ L := by positivity
      linarith [mul_le_mul_of_nonneg_left htri_x hL_nn]
    linarith

end ProxGrowthAndPhiBound

end Papers.arxiv_2503_22258
