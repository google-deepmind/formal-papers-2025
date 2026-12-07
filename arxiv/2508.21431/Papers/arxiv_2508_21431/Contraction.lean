module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Huang, Jinming Xu, Jiming Chen, Karl
   Henrik Johansson, "An Optimistic Gradient Tracking Method for Distributed Minimax
   Optimization", arXiv:2508.21431 (v1), https://arxiv.org/abs/2508.21431. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21431.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Repaired Supporting Lemmas, Linear Contraction, and Iteration Complexity of DOGT

This module formalizes the repaired one-step error bounds, Lyapunov linear contraction analysis,
and explicit iteration-complexity bounds for the Distributed Optimistic Gradient Tracking (DOGT)
method from Yan Huang, Jinming Xu, Jiming Chen, and Karl Henrik Johansson, *An Optimistic Gradient
Tracking Method for Distributed Minimax Optimization* (`arXiv:2508.21431v1`), proved under standard
Lean axioms.

All contraction results are stated for general balanced consensus matrices `W` with
`spectralGapSq W < 1` (generalizing `HasConsensusGap W` so they apply directly to accelerated
gossip operators) and hold on arbitrary real inner product spaces without nontriviality
assumptions.

## Main declarations

- **One-step supporting bounds**: `lem_z_iter_gap`, `lem_cons`, `lem_track`, `lem_opt_pre`,
  `lem_opt`.
- **Lyapunov function and linear contraction**: `lyapC0`, `lyapC1`, `lyapC2`, `dogtLyapunov`,
  `norm_nodeAvg_dogtZ_sub_sq_le`, `norm_dogtZ_sub_constVec_sq_le_dogtLyapunov`,
  `dogtContractionRate`, `IsValidDOGTStepsize`, `thm_dogt_step`, `thm_dogt`,
  `norm_dogtZ_sub_constVec_sq_le`, `thm_dogt_of_hasConsensusGap`.
- **Iteration complexity**: `one_div_dogtContractionRate_le`, `rem_iter_complexity_dogt`,
  `dogtMaxStepsize`, `isValidDOGTStepsize_dogtMaxStepsize`,
  `one_div_dogtContractionRate_dogtMaxStepsize_le`, `rem_iter_complexity_dogt_explicit`.
-/

public section

namespace Papers.arxiv_2508_21431

open scoped BigOperators InnerProductSpace

/-! ### 1. Inner-Product, Kronecker, and Algebraic Helpers -/

section Helpers

private lemma norm_add_sq_le_two_mul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v : H) : ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  linarith only [norm_add_sq_real u v, norm_sub_sq_real u v, sq_nonneg ‖u - v‖]

private lemma norm_sub_sq_le_two_mul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v : H) : ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  linarith only [norm_add_sq_real u v, norm_sub_sq_real u v, sq_nonneg ‖u + v‖]

private lemma two_mul_inner_le_young {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {t : ℝ} (ht : 0 < t) (u v : H) : 2 * ⟪u, v⟫_ℝ ≤ t * ‖u‖ ^ 2 + t⁻¹ * ‖v‖ ^ 2 := by
  have hmul : t * (t * ‖u‖ ^ 2 + t⁻¹ * ‖v‖ ^ 2 - 2 * (‖u‖ * ‖v‖)) = (t * ‖u‖ - ‖v‖) ^ 2 := by
    field_simp [ht.ne']; ring
  have hdiv : 0 ≤ t * ‖u‖ ^ 2 + t⁻¹ * ‖v‖ ^ 2 - 2 * (‖u‖ * ‖v‖) := by
    nlinarith only [ht, hmul, sq_nonneg (t * ‖u‖ - ‖v‖)]
  linarith only [real_inner_le_norm u v, hdiv]

private lemma l2OpNorm_sub_completeConsensus_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hρ : spectralGapSq W < 1) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - Matrix.completeConsensus ι)‖ < 1 := by
  rw [spectralGapSq_def] at hρ
  nlinarith only [hρ,
    norm_nonneg (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - Matrix.completeConsensus ι))]

private lemma norm_kronIdMap_sub_completeConsensus_sq_le {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (W : Matrix ι ι ℝ) (X : PiLp 2 fun _ : ι ↦ E) :
    ‖Matrix.kronIdMap (W - Matrix.completeConsensus ι) X‖ ^ 2 ≤ spectralGapSq W * ‖X‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _)
    (Matrix.norm_kronIdMap_le_l2OpNorm_mul_norm (W - Matrix.completeConsensus ι) X) 2
  rwa [mul_pow, ← spectralGapSq_def] at h

private lemma kronIdMap_sub_constVec_nodeAvg_eq {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {W : Matrix ι ι ℝ}
    (hW : W.IsBalancedConsensus) (X : PiLp 2 fun _ : ι ↦ E) :
    Matrix.kronIdMap W X - constVec (nodeAvg (Matrix.kronIdMap W X)) =
      Matrix.kronIdMap (W - Matrix.completeConsensus ι) X := by
  rw [nodeAvg_kronIdMap_of_isBalancedConsensus hW,
    ← kronIdMap_completeConsensus_eq_constVec_nodeAvg, Matrix.kronIdMap_sub, LinearMap.sub_apply]

private lemma kronIdMap_sub_completeConsensus_self_sub_constVec {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {W : Matrix ι ι ℝ}
    (hW : W.IsBalancedConsensus) (X : PiLp 2 fun _ : ι ↦ E) :
    Matrix.kronIdMap (W - Matrix.completeConsensus ι) X =
      Matrix.kronIdMap (W - Matrix.completeConsensus ι) (X - constVec (nodeAvg X)) := by
  rw [← kronIdMap_completeConsensus_eq_constVec_nodeAvg,
    Matrix.kronIdMap_sub_completeConsensus_eq hW, Matrix.kronIdMap_sub, LinearMap.sub_apply]

private lemma kronIdMap_sub_one_eq_sub_constVec {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {W : Matrix ι ι ℝ}
    (hW : W.IsBalancedConsensus) (X : PiLp 2 fun _ : ι ↦ E) :
    Matrix.kronIdMap W X - X = Matrix.kronIdMap (W - 1) (X - constVec (nodeAvg X)) := by
  have h0 : Matrix.kronIdMap (W - 1) (Matrix.kronIdMap (Matrix.completeConsensus ι) X) = 0 := by
    rw [← LinearMap.comp_apply, ← Matrix.kronIdMap_mul, sub_mul, one_mul,
      hW.mul_completeConsensus, sub_self, Matrix.kronIdMap_zero, LinearMap.zero_apply]
  rw [← kronIdMap_completeConsensus_eq_constVec_nodeAvg, map_sub, h0, sub_zero,
    Matrix.kronIdMap_sub, LinearMap.sub_apply, Matrix.kronIdMap_id, LinearMap.id_apply]

private lemma norm_kronIdMap_sub_avg_add_sq_le {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {W : Matrix ι ι ℝ}
    (hW : W.IsBalancedConsensus) (hρ : spectralGapSq W < 1) (U V : PiLp 2 fun _ : ι ↦ E) :
    ‖Matrix.kronIdMap (W - Matrix.completeConsensus ι) (U + V)‖ ^ 2 ≤
      (1 + spectralGapSq W) / 2 * ‖U - constVec (nodeAvg U)‖ ^ 2 +
        (1 + spectralGapSq W) / (1 - spectralGapSq W) *
          ‖Matrix.kronIdMap (W - Matrix.completeConsensus ι) V‖ ^ 2 := by
  have hρ0 : 0 ≤ spectralGapSq W := spectralGapSq_nonneg W
  have hq : 0 < 1 - spectralGapSq W := sub_pos.mpr hρ
  rcases eq_or_lt_of_le hρ0 with hρ_zero | hρ_pos
  · have hle := norm_kronIdMap_sub_completeConsensus_sq_le W (U + V)
    rw [← hρ_zero, zero_mul] at hle
    rw [le_antisymm hle (sq_nonneg _)]; positivity
  · set t := (1 - spectralGapSq W) / (2 * spectralGapSq W)
    have ht : 0 < t := div_pos hq (by positivity)
    rw [map_add, kronIdMap_sub_completeConsensus_self_sub_constVec hW U]
    set A := Matrix.kronIdMap (W - Matrix.completeConsensus ι) (U - constVec (nodeAvg U))
    set B := Matrix.kronIdMap (W - Matrix.completeConsensus ι) V
    have hy : ‖A + B‖ ^ 2 ≤ (1 + t) * ‖A‖ ^ 2 + (1 + t⁻¹) * ‖B‖ ^ 2 := by
      linarith only [norm_add_sq_real A B, two_mul_inner_le_young ht A B]
    have hA : (1 + t) * ‖A‖ ^ 2 ≤ (1 + spectralGapSq W) / 2 * ‖U - constVec (nodeAvg U)‖ ^ 2 := by
      calc (1 + t) * ‖A‖ ^ 2
          ≤ (1 + t) * (spectralGapSq W * ‖U - constVec (nodeAvg U)‖ ^ 2) := by
            gcongr; exact norm_kronIdMap_sub_completeConsensus_sq_le W _
        _ = (1 + spectralGapSq W) / 2 * ‖U - constVec (nodeAvg U)‖ ^ 2 := by
            dsimp only [t]; field_simp [hρ_pos.ne']; ring
    have hc2 : 1 + t⁻¹ = (1 + spectralGapSq W) / (1 - spectralGapSq W) := by
      dsimp only [t]; field_simp [hρ_pos.ne', hq.ne']; ring
    rw [hc2] at hy; linarith only [hy, hA]

private lemma norm_zero_of_subsingleton {H : Type*} [NormedAddCommGroup H] [Subsingleton H]
    (u : H) : ‖u‖ = 0 := by rw [Subsingleton.elim u 0, norm_zero]

private lemma norm_piLp_zero_of_subsingleton {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [Subsingleton H] (X : PiLp 2 fun _ : ι ↦ H) : ‖X‖ = 0 := by
  have hX : X = 0 := by ext i; exact Subsingleton.elim _ _
  rw [hX, norm_zero]

private lemma combine_lyap_step {X' G' C' T' X G C T D a b c x0 xC xG xC0 xD
    gG gC gT gD cC cT cG tT tG tC tD αX αG αC αT αD : ℝ}
    (hXnn : 0 ≤ X) (hGnn : 0 ≤ G) (hCnn : 0 ≤ C) (hTnn : 0 ≤ T) (hDnn : 0 ≤ D)
    (ha : 0 ≤ a + xG) (hb : 0 ≤ b + xC) (hc : 0 ≤ c)
    (h1 : X' ≤ x0 * X + xC * C' + xG * G' + xC0 * C - xD * D)
    (h2 : G' ≤ gG * G + gC * C + gT * T + gD * D)
    (h3 : C' ≤ cC * C + cT * T + cG * G)
    (h4 : T' ≤ tT * T + tG * G + tC * C + tD * D)
    (hX : x0 ≤ αX) (hG : (a + xG) * gG + (b + xC) * cG + c * tG ≤ αG)
    (hC : (b + xC) * cC + xC0 + (a + xG) * gC + c * tC ≤ αC)
    (hT : (a + xG) * gT + (b + xC) * cT + c * tT ≤ αT)
    (hD : (a + xG) * gD + c * tD - xD ≤ αD) :
    X' + a * G' + b * C' + c * T' ≤ αX * X + αG * G + αC * C + αT * T + αD * D := by
  have hsum := add_le_add (add_le_add (add_le_add h1 (mul_le_mul_of_nonneg_left h2 ha))
    (mul_le_mul_of_nonneg_left h3 hb)) (mul_le_mul_of_nonneg_left h4 hc)
  have heq : (X' + (a + xG) * G' + (b + xC) * C' + c * T') -
      ((x0 * X + xC * C' + xG * G' + xC0 * C - xD * D) +
        (a + xG) * (gG * G + gC * C + gT * T + gD * D) +
        (b + xC) * (cC * C + cT * T + cG * G) + c * (tT * T + tG * G + tC * C + tD * D)) =
      (X' + a * G' + b * C' + c * T') - (x0 * X + ((a + xG) * gG + (b + xC) * cG + c * tG) * G +
        ((b + xC) * cC + xC0 + (a + xG) * gC + c * tC) * C +
        ((a + xG) * gT + (b + xC) * cT + c * tT) * T + ((a + xG) * gD + c * tD - xD) * D) := by
    ring
  linarith only [hsum, heq, mul_le_mul_of_nonneg_right hX hXnn, mul_le_mul_of_nonneg_right hG hGnn,
    mul_le_mul_of_nonneg_right hC hCnn, mul_le_mul_of_nonneg_right hT hTnn,
    mul_le_mul_of_nonneg_right hD hDnn]

end Helpers

/-! ### 2. Repaired One-Step Supporting Lemmas -/

section SupportingLemmas

variable {ι E₁ E₂ : Type*} [Fintype ι]
variable [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
variable [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- Repaired one-step iterate-gap bound for DOGT under balanced consensus mixing with spectral gap
`spectralGapSq W < 1` and nodewise joint `L`-smoothness. -/
theorem lem_z_iter_gap [Nonempty ι] [DecidableEq ι] {L γ : ℝ} {W : Matrix ι ι ℝ}
    {f : ι → E₁ → E₂ → ℝ} {gx : ι → E₁ → E₂ → E₁} {gy : ι → E₁ → E₂ → E₂}
    (hLip : ∀ i, HasJointLipschitzGrad L (f i) (gx i) (gy i))
    (hW : W.IsBalancedConsensus) (hρ : spectralGapSq W < 1) (hγ : 0 < γ)
    (z0 : PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂) (k : ℕ) :
    ‖dogtZ W gx gy γ z0 (k + 1) - dogtZ W gx gy γ z0 k‖ ^ 2 ≤
      8 * γ ^ 2 * L ^ 2 * ‖dogtZ W gx gy γ z0 k - dogtZPrev W gx gy γ z0 k‖ ^ 2 +
        (8 + 16 * γ ^ 2 * L ^ 2) *
          ‖dogtZ W gx gy γ z0 k - constVec (nodeAvg (dogtZ W gx gy γ z0 k))‖ ^ 2 +
        4 * γ ^ 2 * spectralGapSq W *
          ‖dogtR W gx gy γ z0 k - constVec (nodeAvg (dogtR W gx gy γ z0 k))‖ ^ 2 +
        8 * (Fintype.card ι : ℝ) * γ ^ 2 *
          ‖avgSaddleGrad gx gy (nodeAvg (dogtZ W gx gy γ z0 k))‖ ^ 2 := by
  set Zk := dogtZ W gx gy γ z0 k
  set Zp := dogtZPrev W gx gy γ z0 k
  set Rk := dogtR W gx gy γ z0 k
  set ΔF := stackedGrad gx gy Zk - stackedGrad gx gy Zp
  have hσ := (l2OpNorm_sub_completeConsensus_lt_one hρ).le
  have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hstep1 : ‖dogtZ W gx gy γ z0 (k + 1) - Zk‖ ^ 2 ≤
      2 * ‖Matrix.kronIdMap (W - 1) (Zk - constVec (nodeAvg Zk))‖ ^ 2 +
        2 * γ ^ 2 * ‖Matrix.kronIdMap W (Rk + ΔF)‖ ^ 2 := by
    have hdiff : dogtZ W gx gy γ z0 (k + 1) - Zk =
        Matrix.kronIdMap (W - 1) (Zk - constVec (nodeAvg Zk)) -
          γ • Matrix.kronIdMap W (Rk + ΔF) := by
      rw [dogtZ_succ, map_sub, map_smul, sub_right_comm, kronIdMap_sub_one_eq_sub_constVec hW]
      simp only [Zk, Zp, Rk, ΔF, add_sub_assoc]
    have h2 := norm_sub_sq_le_two_mul
      (Matrix.kronIdMap (W - 1) (Zk - constVec (nodeAvg Zk)))
      (γ • Matrix.kronIdMap W (Rk + ΔF))
    rw [← hdiff, norm_smul, Real.norm_of_nonneg hγ.le, mul_pow] at h2
    linarith only [h2]
  have htermA : ‖Matrix.kronIdMap (W - 1) (Zk - constVec (nodeAvg Zk))‖ ^ 2 ≤
      4 * ‖Zk - constVec (nodeAvg Zk)‖ ^ 2 := by
    have hle := Matrix.norm_kronIdMap_sub_one_le W Zk
    rw [kronIdMap_completeConsensus_eq_constVec_nodeAvg] at hle
    have h2 :
        1 + ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - Matrix.completeConsensus ι)‖ ≤ 2 := by
      linarith only [hσ]
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      (hle.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))) 2
    linarith only [hsq]
  have htermDF : ‖Matrix.kronIdMap W ΔF‖ ^ 2 ≤ 2 * L ^ 2 * ‖Zk - Zp‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _)
      (Matrix.norm_kronIdMap_le_of_isBalancedConsensus hW hσ ΔF) 2).trans
      (norm_stackedGrad_sub_sq_le hLip Zk Zp)
  have havgR : (Fintype.card ι : ℝ) * ‖nodeAvg Rk‖ ^ 2 ≤
      4 * L ^ 2 * ‖Zk - constVec (nodeAvg Zk)‖ ^ 2 +
        2 * (Fintype.card ι : ℝ) * ‖avgSaddleGrad gx gy (nodeAvg Zk)‖ ^ 2 := by
    rw [show nodeAvg Rk = nodeAvg (stackedGrad gx gy Zk) from nodeAvg_dogtR hW k]
    have h2 : ‖nodeAvg (stackedGrad gx gy Zk)‖ ^ 2 ≤
        2 * (2 * L ^ 2 / (Fintype.card ι : ℝ) * ‖Zk - constVec (nodeAvg Zk)‖ ^ 2) +
          2 * ‖avgSaddleGrad gx gy (nodeAvg Zk)‖ ^ 2 := by
      have hs : ‖nodeAvg (stackedGrad gx gy Zk)‖ ^ 2 ≤
          2 * ‖nodeAvg (stackedGrad gx gy Zk) - avgSaddleGrad gx gy (nodeAvg Zk)‖ ^ 2 +
            2 * ‖avgSaddleGrad gx gy (nodeAvg Zk)‖ ^ 2 := by
        conv_lhs => rw [← sub_add_cancel (nodeAvg (stackedGrad gx gy Zk))
          (avgSaddleGrad gx gy (nodeAvg Zk))]
        exact norm_add_sq_le_two_mul _ _
      linarith only [hs, norm_nodeAvg_stackedGrad_sub_avgSaddleGrad_sq_le hLip Zk]
    calc (Fintype.card ι : ℝ) * ‖nodeAvg (stackedGrad gx gy Zk)‖ ^ 2
        ≤ (Fintype.card ι : ℝ) * (2 * (2 * L ^ 2 / (Fintype.card ι : ℝ) *
            ‖Zk - constVec (nodeAvg Zk)‖ ^ 2) + 2 * ‖avgSaddleGrad gx gy (nodeAvg Zk)‖ ^ 2) := by
          gcongr
      _ = 4 * L ^ 2 * ‖Zk - constVec (nodeAvg Zk)‖ ^ 2 +
            2 * (Fintype.card ι : ℝ) * ‖avgSaddleGrad gx gy (nodeAvg Zk)‖ ^ 2 := by
          field_simp [hcard_ne]; ring
  have htermR : ‖Matrix.kronIdMap W Rk‖ ^ 2 ≤
      4 * L ^ 2 * ‖Zk - constVec (nodeAvg Zk)‖ ^ 2 +
        2 * (Fintype.card ι : ℝ) * ‖avgSaddleGrad gx gy (nodeAvg Zk)‖ ^ 2 +
        spectralGapSq W * ‖Rk - constVec (nodeAvg Rk)‖ ^ 2 := by
    have h1 := Matrix.norm_kronIdMap_sq_le_of_isBalancedConsensus hW Rk
    rw [kronIdMap_completeConsensus_eq_constVec_nodeAvg, norm_constVec_sq,
      ← spectralGapSq_def] at h1
    linarith only [h1, havgR]
  calc ‖dogtZ W gx gy γ z0 (k + 1) - Zk‖ ^ 2
      ≤ 2 * (4 * ‖Zk - constVec (nodeAvg Zk)‖ ^ 2) +
          2 * γ ^ 2 * (2 * (4 * L ^ 2 * ‖Zk - constVec (nodeAvg Zk)‖ ^ 2 +
              2 * (Fintype.card ι : ℝ) * ‖avgSaddleGrad gx gy (nodeAvg Zk)‖ ^ 2 +
              spectralGapSq W * ‖Rk - constVec (nodeAvg Rk)‖ ^ 2) +
            2 * (2 * L ^ 2 * ‖Zk - Zp‖ ^ 2)) := by
        have hB : ‖Matrix.kronIdMap W (Rk + ΔF)‖ ^ 2 ≤
            2 * (4 * L ^ 2 * ‖Zk - constVec (nodeAvg Zk)‖ ^ 2 +
                2 * (Fintype.card ι : ℝ) * ‖avgSaddleGrad gx gy (nodeAvg Zk)‖ ^ 2 +
                spectralGapSq W * ‖Rk - constVec (nodeAvg Rk)‖ ^ 2) +
              2 * (2 * L ^ 2 * ‖Zk - Zp‖ ^ 2) := by
          rw [map_add]; linarith only [norm_add_sq_le_two_mul (Matrix.kronIdMap W Rk)
            (Matrix.kronIdMap W ΔF), htermR, htermDF]
        linarith only [hstep1, htermA,
          mul_le_mul_of_nonneg_left hB (show 0 ≤ 2 * γ ^ 2 by positivity)]
    _ = _ := by ring

/-- Repaired one-step consensus-error contraction bound for DOGT, valid for every positive step
size `γ > 0` and balanced consensus matrix `W` with `spectralGapSq W < 1`. -/
theorem lem_cons [DecidableEq ι] {L γ : ℝ} {W : Matrix ι ι ℝ}
    {f : ι → E₁ → E₂ → ℝ} {gx : ι → E₁ → E₂ → E₁} {gy : ι → E₁ → E₂ → E₂}
    (hLip : ∀ i, HasJointLipschitzGrad L (f i) (gx i) (gy i))
    (hW : W.IsBalancedConsensus) (hρ : spectralGapSq W < 1) (hγ : 0 < γ)
    (z0 : PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂) (k : ℕ) :
    ‖dogtZ W gx gy γ z0 (k + 1) - constVec (nodeAvg (dogtZ W gx gy γ z0 (k + 1)))‖ ^ 2 ≤
      (1 + spectralGapSq W) / 2 *
        ‖dogtZ W gx gy γ z0 k - constVec (nodeAvg (dogtZ W gx gy γ z0 k))‖ ^ 2 +
      2 * γ ^ 2 * (1 + spectralGapSq W) * spectralGapSq W / (1 - spectralGapSq W) *
        ‖dogtR W gx gy γ z0 k - constVec (nodeAvg (dogtR W gx gy γ z0 k))‖ ^ 2 +
      4 * γ ^ 2 * (1 + spectralGapSq W) * spectralGapSq W * L ^ 2 / (1 - spectralGapSq W) *
        ‖dogtZ W gx gy γ z0 k - dogtZPrev W gx gy γ z0 k‖ ^ 2 := by
  set Zk := dogtZ W gx gy γ z0 k
  set Zp := dogtZPrev W gx gy γ z0 k
  set Rk := dogtR W gx gy γ z0 k
  set ΔF := stackedGrad gx gy Zk - stackedGrad gx gy Zp
  have hρ0 : 0 ≤ spectralGapSq W := spectralGapSq_nonneg W
  have hq : 0 < 1 - spectralGapSq W := sub_pos.mpr hρ
  have hexpr : dogtZ W gx gy γ z0 (k + 1) - constVec (nodeAvg (dogtZ W gx gy γ z0 (k + 1))) =
      Matrix.kronIdMap (W - Matrix.completeConsensus ι) (Zk + -(γ • (Rk + ΔF))) := by
    rw [dogtZ_succ, kronIdMap_sub_constVec_nodeAvg_eq hW]
    congr 1; dsimp only [Zk, Zp, Rk, ΔF]; rw [sub_eq_add_neg, add_sub_assoc]
  have hV : ‖Matrix.kronIdMap (W - Matrix.completeConsensus ι) (-(γ • (Rk + ΔF)))‖ ^ 2 ≤
      γ ^ 2 * (2 * spectralGapSq W * ‖Rk - constVec (nodeAvg Rk)‖ ^ 2 +
        4 * spectralGapSq W * L ^ 2 * ‖Zk - Zp‖ ^ 2) := by
    rw [map_neg, norm_neg, map_smul, norm_smul, Real.norm_of_nonneg hγ.le, mul_pow, map_add,
      kronIdMap_sub_completeConsensus_self_sub_constVec hW Rk]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg γ)
    linarith only [norm_add_sq_le_two_mul
      (Matrix.kronIdMap (W - Matrix.completeConsensus ι) (Rk - constVec (nodeAvg Rk)))
      (Matrix.kronIdMap (W - Matrix.completeConsensus ι) ΔF),
      norm_kronIdMap_sub_completeConsensus_sq_le W (Rk - constVec (nodeAvg Rk)),
      norm_kronIdMap_sub_completeConsensus_sq_le W ΔF,
      mul_le_mul_of_nonneg_left (norm_stackedGrad_sub_sq_le hLip Zk Zp) hρ0]
  calc ‖dogtZ W gx gy γ z0 (k + 1) - constVec (nodeAvg (dogtZ W gx gy γ z0 (k + 1)))‖ ^ 2
      ≤ (1 + spectralGapSq W) / 2 * ‖Zk - constVec (nodeAvg Zk)‖ ^ 2 +
          (1 + spectralGapSq W) / (1 - spectralGapSq W) *
            (γ ^ 2 * (2 * spectralGapSq W * ‖Rk - constVec (nodeAvg Rk)‖ ^ 2 +
              4 * spectralGapSq W * L ^ 2 * ‖Zk - Zp‖ ^ 2)) := by
        rw [hexpr]
        linarith only [norm_kronIdMap_sub_avg_add_sq_le hW hρ Zk (-(γ • (Rk + ΔF))),
          mul_le_mul_of_nonneg_left hV
            (show 0 ≤ (1 + spectralGapSq W) / (1 - spectralGapSq W) by positivity)]
    _ = _ := by ring

/-- Repaired one-step gradient-tracking error contraction bound for DOGT. -/
theorem lem_track [Nonempty ι] [DecidableEq ι] {L γ : ℝ} {W : Matrix ι ι ℝ}
    {f : ι → E₁ → E₂ → ℝ} {gx : ι → E₁ → E₂ → E₁} {gy : ι → E₁ → E₂ → E₂}
    (hLip : ∀ i, HasJointLipschitzGrad L (f i) (gx i) (gy i))
    (hW : W.IsBalancedConsensus) (hρ : spectralGapSq W < 1) (hγ : 0 < γ)
    (hγ1 : γ ≤ 1 / (4 * L))
    (hγ2 : γ * L * Real.sqrt (spectralGapSq W) ≤ (1 - spectralGapSq W) / 8)
    (z0 : PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂) (k : ℕ) :
    ‖dogtR W gx gy γ z0 (k + 1) - constVec (nodeAvg (dogtR W gx gy γ z0 (k + 1)))‖ ^ 2 ≤
      (3 + spectralGapSq W) / 4 *
        ‖dogtR W gx gy γ z0 k - constVec (nodeAvg (dogtR W gx gy γ z0 k))‖ ^ 2 +
      32 * γ ^ 2 * L ^ 4 * spectralGapSq W / (1 - spectralGapSq W) *
        ‖dogtZ W gx gy γ z0 k - dogtZPrev W gx gy γ z0 k‖ ^ 2 +
      36 * L ^ 2 * spectralGapSq W / (1 - spectralGapSq W) *
        ‖dogtZ W gx gy γ z0 k - constVec (nodeAvg (dogtZ W gx gy γ z0 k))‖ ^ 2 +
      32 * (Fintype.card ι : ℝ) * γ ^ 2 * L ^ 2 * spectralGapSq W / (1 - spectralGapSq W) *
        ‖avgSaddleGrad gx gy (nodeAvg (dogtZ W gx gy γ z0 k))‖ ^ 2 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hL : 0 < L := (hLip i₀).pos
  have hρ0 : 0 ≤ spectralGapSq W := spectralGapSq_nonneg W
  have hq : 0 < 1 - spectralGapSq W := sub_pos.mpr hρ
  set Zk := dogtZ W gx gy γ z0 k
  set Zp := dogtZPrev W gx gy γ z0 k
  set Znext := dogtZ W gx gy γ z0 (k + 1)
  set Rk := dogtR W gx gy γ z0 k
  have hstage1 : ‖dogtR W gx gy γ z0 (k + 1) -
      constVec (nodeAvg (dogtR W gx gy γ z0 (k + 1)))‖ ^ 2 ≤
      (1 + spectralGapSq W) / 2 * ‖Rk - constVec (nodeAvg Rk)‖ ^ 2 +
        4 * spectralGapSq W * L ^ 2 / (1 - spectralGapSq W) * ‖Znext - Zk‖ ^ 2 := by
    have hexpr : dogtR W gx gy γ z0 (k + 1) - constVec (nodeAvg (dogtR W gx gy γ z0 (k + 1))) =
        Matrix.kronIdMap (W - Matrix.completeConsensus ι)
          (Rk + (stackedGrad gx gy Znext - stackedGrad gx gy Zk)) := by
      rw [dogtR_succ, kronIdMap_sub_constVec_nodeAvg_eq hW]
      simp only [Zk, Znext, Rk, add_sub_assoc]
    have hV : (1 + spectralGapSq W) / (1 - spectralGapSq W) *
        ‖Matrix.kronIdMap (W - Matrix.completeConsensus ι)
          (stackedGrad gx gy Znext - stackedGrad gx gy Zk)‖ ^ 2 ≤
        4 * spectralGapSq W * L ^ 2 / (1 - spectralGapSq W) * ‖Znext - Zk‖ ^ 2 := by
      calc (1 + spectralGapSq W) / (1 - spectralGapSq W) *
            ‖Matrix.kronIdMap (W - Matrix.completeConsensus ι)
              (stackedGrad gx gy Znext - stackedGrad gx gy Zk)‖ ^ 2
          ≤ (1 + spectralGapSq W) / (1 - spectralGapSq W) *
              (spectralGapSq W * (2 * L ^ 2 * ‖Znext - Zk‖ ^ 2)) := by
            gcongr
            exact (norm_kronIdMap_sub_completeConsensus_sq_le W _).trans
              (mul_le_mul_of_nonneg_left (norm_stackedGrad_sub_sq_le hLip Znext Zk) hρ0)
        _ = (1 + spectralGapSq W) * (2 * spectralGapSq W * L ^ 2 * ‖Znext - Zk‖ ^ 2) /
              (1 - spectralGapSq W) := by ring
        _ ≤ 2 * (2 * spectralGapSq W * L ^ 2 * ‖Znext - Zk‖ ^ 2) / (1 - spectralGapSq W) := by
            gcongr; linarith only [hρ]
        _ = 4 * spectralGapSq W * L ^ 2 / (1 - spectralGapSq W) * ‖Znext - Zk‖ ^ 2 := by ring
    rw [hexpr]
    linarith only [norm_kronIdMap_sub_avg_add_sq_le hW hρ Rk
      (stackedGrad gx gy Znext - stackedGrad gx gy Zk), hV]
  have hγL_sq : 16 * γ ^ 2 * L ^ 2 ≤ 1 := by
    have hγL : γ * L ≤ 1 / 4 := by
      calc γ * L ≤ 1 / (4 * L) * L := by gcongr
        _ = 1 / 4 := by field_simp [hL.ne']
    nlinarith only [pow_le_pow_left₀ (by positivity) hγL 2]
  have hcoeff_C : 4 * spectralGapSq W * L ^ 2 / (1 - spectralGapSq W) *
      (8 + 16 * γ ^ 2 * L ^ 2) ≤ 36 * L ^ 2 * spectralGapSq W / (1 - spectralGapSq W) := by
    calc 4 * spectralGapSq W * L ^ 2 / (1 - spectralGapSq W) * (8 + 16 * γ ^ 2 * L ^ 2)
        ≤ 4 * spectralGapSq W * L ^ 2 / (1 - spectralGapSq W) * 9 := by
            gcongr; linarith only [hγL_sq]
      _ = 36 * L ^ 2 * spectralGapSq W / (1 - spectralGapSq W) := by ring
  have hcoeff_R : (1 + spectralGapSq W) / 2 +
      4 * spectralGapSq W * L ^ 2 / (1 - spectralGapSq W) * (4 * γ ^ 2 * spectralGapSq W) ≤
      (3 + spectralGapSq W) / 4 := by
    have hsq := pow_le_pow_left₀ (by positivity) hγ2 2
    have hlsq : (γ * L * Real.sqrt (spectralGapSq W)) ^ 2 = γ ^ 2 * L ^ 2 * spectralGapSq W := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hρ0]
    have hρsq : spectralGapSq W ^ 2 ≤ spectralGapSq W := by nlinarith only [hρ0, hρ]
    have hterm : 4 * spectralGapSq W * L ^ 2 / (1 - spectralGapSq W) *
        (4 * γ ^ 2 * spectralGapSq W) ≤ (1 - spectralGapSq W) / 4 := by
      calc 4 * spectralGapSq W * L ^ 2 / (1 - spectralGapSq W) * (4 * γ ^ 2 * spectralGapSq W)
          = 16 * γ ^ 2 * L ^ 2 * spectralGapSq W ^ 2 / (1 - spectralGapSq W) := by ring
        _ ≤ 16 * γ ^ 2 * L ^ 2 * spectralGapSq W / (1 - spectralGapSq W) := by gcongr
        _ ≤ (1 - spectralGapSq W) ^ 2 / 4 / (1 - spectralGapSq W) := by
            gcongr; linarith only [hsq, hlsq]
        _ = (1 - spectralGapSq W) / 4 := by field_simp [hq.ne']
    linarith only [hterm]
  have hmul_gap := mul_le_mul_of_nonneg_left (lem_z_iter_gap hLip hW hρ hγ z0 k)
    (show 0 ≤ 4 * spectralGapSq W * L ^ 2 / (1 - spectralGapSq W) by positivity)
  have hrew : 4 * spectralGapSq W * L ^ 2 / (1 - spectralGapSq W) *
      (8 * γ ^ 2 * L ^ 2 * ‖Zk - Zp‖ ^ 2 +
        (8 + 16 * γ ^ 2 * L ^ 2) * ‖Zk - constVec (nodeAvg Zk)‖ ^ 2 +
        4 * γ ^ 2 * spectralGapSq W * ‖Rk - constVec (nodeAvg Rk)‖ ^ 2 +
        8 * (Fintype.card ι : ℝ) * γ ^ 2 * ‖avgSaddleGrad gx gy (nodeAvg Zk)‖ ^ 2) =
      32 * γ ^ 2 * L ^ 4 * spectralGapSq W / (1 - spectralGapSq W) * ‖Zk - Zp‖ ^ 2 +
        (4 * spectralGapSq W * L ^ 2 / (1 - spectralGapSq W) * (8 + 16 * γ ^ 2 * L ^ 2)) *
          ‖Zk - constVec (nodeAvg Zk)‖ ^ 2 +
        (4 * spectralGapSq W * L ^ 2 / (1 - spectralGapSq W) * (4 * γ ^ 2 * spectralGapSq W)) *
          ‖Rk - constVec (nodeAvg Rk)‖ ^ 2 +
        32 * (Fintype.card ι : ℝ) * γ ^ 2 * L ^ 2 * spectralGapSq W / (1 - spectralGapSq W) *
          ‖avgSaddleGrad gx gy (nodeAvg Zk)‖ ^ 2 := by ring
  linarith only [hstage1, hmul_gap, hrew,
    mul_le_mul_of_nonneg_right hcoeff_C (sq_nonneg ‖Zk - constVec (nodeAvg Zk)‖),
    mul_le_mul_of_nonneg_right hcoeff_R (sq_nonneg ‖Rk - constVec (nodeAvg Rk)‖)]

private lemma lem_opt_with_coeff [Nonempty ι] {μ L γ c : ℝ} {W : Matrix ι ι ℝ}
    {f : ι → E₁ → E₂ → ℝ} {gx : ι → E₁ → E₂ → E₁} {gy : ι → E₁ → E₂ → E₂}
    (hSC : ∀ i, IsStronglyConvexConcave μ (f i))
    (hLip : ∀ i, HasJointLipschitzGrad L (f i) (gx i) (gy i))
    (hW : W.IsBalancedConsensus) {zStar : JointSpace E₁ E₂}
    (hzStar : avgSaddleGrad gx gy zStar = 0) (hγ : 0 < γ)
    (hc0 : 0 ≤ c) (hc : c ≤ 1 - 3 * γ * μ / 2)
    (z0 : PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂) (k : ℕ) :
    ‖xiGap W gx gy γ z0 zStar (k + 1)‖ ^ 2 ≤
      (1 - 3 * γ * μ / 4) * ‖xiGap W gx gy γ z0 zStar k‖ ^ 2 +
      4 * γ * L ^ 2 / (μ * (Fintype.card ι : ℝ)) *
        ‖dogtZ W gx gy γ z0 (k + 1) - constVec (nodeAvg (dogtZ W gx gy γ z0 (k + 1)))‖ ^ 2 +
      2 * γ ^ 2 * L ^ 2 / (Fintype.card ι : ℝ) *
        ‖dogtZ W gx gy γ z0 (k + 1) - dogtZ W gx gy γ z0 k‖ ^ 2 +
      2 * c * γ ^ 2 * L ^ 2 / (Fintype.card ι : ℝ) *
        ‖dogtZ W gx gy γ z0 k - constVec (nodeAvg (dogtZ W gx gy γ z0 k))‖ ^ 2 -
      c / 2 * γ ^ 2 * ‖avgSaddleGrad gx gy (nodeAvg (dogtZ W gx gy γ z0 k))‖ ^ 2 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hμ : 0 < μ := (hSC i₀).pos
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  set Zk := dogtZ W gx gy γ z0 k
  set Znext := dogtZ W gx gy γ z0 (k + 1)
  set gk := nodeAvg (stackedGrad gx gy Zk)
  set gnext := nodeAvg (stackedGrad gx gy Znext)
  set Ξk := xiGap W gx gy γ z0 zStar k
  set Ξnext := xiGap W gx gy γ z0 zStar (k + 1)
  have hstep : Ξnext = Ξk - γ • gnext :=
    xiGap_succ (gx := gx) (gy := gy) (γ := γ) (z0 := z0) hW zStar k
  have hXi_eq : Ξk = (nodeAvg Znext - zStar) + γ • gk := by
    calc Ξk = Ξnext + γ • gnext := by rw [hstep]; abel
      _ = (nodeAvg Znext - zStar) + γ • gk := xiGap_succ_add_grad_eq W gx gy γ z0 zStar k
  have hexpand : ‖Ξnext‖ ^ 2 =
      ‖Ξk‖ ^ 2 - 2 * γ * ⟪gnext, nodeAvg Znext - zStar⟫_ℝ +
        γ ^ 2 * ‖gnext - gk‖ ^ 2 - γ ^ 2 * ‖gk‖ ^ 2 := by
    have hinner : ⟪Ξk, γ • gnext⟫_ℝ =
        γ * ⟪gnext, nodeAvg Znext - zStar⟫_ℝ + γ ^ 2 * ⟪gnext, gk⟫_ℝ := by
      rw [hXi_eq, inner_add_left, real_inner_smul_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_comm (nodeAvg Znext - zStar) gnext,
        real_inner_comm gk gnext]; ring
    have hng : ‖γ • gnext‖ ^ 2 = γ ^ 2 * ‖gnext‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hγ.le, mul_pow]
    have hdg : γ ^ 2 * ‖gnext - gk‖ ^ 2 =
        γ ^ 2 * ‖gnext‖ ^ 2 - 2 * γ ^ 2 * ⟪gnext, gk⟫_ℝ + γ ^ 2 * ‖gk‖ ^ 2 := by
      rw [norm_sub_sq_real gnext gk]; ring
    rw [hstep, norm_sub_sq_real, hinner, hng]; linarith only [hdg]
  have hdiff_bound : γ ^ 2 * ‖gnext - gk‖ ^ 2 ≤
      2 * γ ^ 2 * L ^ 2 / (Fintype.card ι : ℝ) * ‖Znext - Zk‖ ^ 2 := by
    calc γ ^ 2 * ‖gnext - gk‖ ^ 2
        ≤ γ ^ 2 * ((Fintype.card ι : ℝ)⁻¹ * (2 * L ^ 2 * ‖Znext - Zk‖ ^ 2)) := by
          gcongr
          rw [show gnext - gk = nodeAvg (stackedGrad gx gy Znext - stackedGrad gx gy Zk) from
            (nodeAvg_sub _ _).symm]
          exact (norm_nodeAvg_sq_le _).trans (mul_le_mul_of_nonneg_left
            (norm_stackedGrad_sub_sq_le hLip Znext Zk) (inv_nonneg.mpr hn.le))
      _ = 2 * γ ^ 2 * L ^ 2 / (Fintype.card ι : ℝ) * ‖Znext - Zk‖ ^ 2 := by
          rw [div_eq_mul_inv]; ring
  have hinner_bound : -2 * γ * ⟪gnext, nodeAvg Znext - zStar⟫_ℝ ≤
      -(3 * γ * μ / 2) * ‖nodeAvg Znext - zStar‖ ^ 2 +
        4 * γ * L ^ 2 / (μ * (Fintype.card ι : ℝ)) * ‖Znext - constVec (nodeAvg Znext)‖ ^ 2 := by
    have hmono : μ * ‖nodeAvg Znext - zStar‖ ^ 2 ≤
        ⟪avgSaddleGrad gx gy (nodeAvg Znext), nodeAvg Znext - zStar⟫_ℝ := by
      have hm := (GameTheory.isStronglyMonotoneOperatorOn_iff.mp
        (isStronglyMonotone_saddleGrad (isStronglyConvexConcave_avgObj hSC)
          (hasJointLipschitzGrad_avgObj hLip)))
        (nodeAvg Znext) (Set.mem_univ _) zStar (Set.mem_univ _)
      simpa only [← avgSaddleGrad_apply, hzStar, sub_zero] using hm
    have herr := two_mul_inner_le_young (show 0 < μ / 2 by positivity)
      (nodeAvg Znext - zStar) (-(gnext - avgSaddleGrad gx gy (nodeAvg Znext)))
    rw [inner_neg_right, real_inner_comm (gnext - avgSaddleGrad gx gy (nodeAvg Znext)),
      norm_neg, show (μ / 2)⁻¹ = 2 / μ by field_simp [hμ.ne']] at herr
    have hsp : ⟪gnext, nodeAvg Znext - zStar⟫_ℝ =
        ⟪avgSaddleGrad gx gy (nodeAvg Znext), nodeAvg Znext - zStar⟫_ℝ +
          ⟪gnext - avgSaddleGrad gx gy (nodeAvg Znext), nodeAvg Znext - zStar⟫_ℝ := by
      rw [← inner_add_left, add_sub_cancel]
    have hcons : 2 / μ * ‖gnext - avgSaddleGrad gx gy (nodeAvg Znext)‖ ^ 2 ≤
        4 * L ^ 2 / (μ * (Fintype.card ι : ℝ)) * ‖Znext - constVec (nodeAvg Znext)‖ ^ 2 := by
      calc 2 / μ * ‖gnext - avgSaddleGrad gx gy (nodeAvg Znext)‖ ^ 2
          ≤ 2 / μ * (2 * L ^ 2 / (Fintype.card ι : ℝ) *
              ‖Znext - constVec (nodeAvg Znext)‖ ^ 2) := by
            gcongr; exact norm_nodeAvg_stackedGrad_sub_avgSaddleGrad_sq_le hLip Znext
        _ = 4 * L ^ 2 / (μ * (Fintype.card ι : ℝ)) * ‖Znext - constVec (nodeAvg Znext)‖ ^ 2 := by
            field_simp [hμ.ne', hn.ne']; ring
    calc -2 * γ * ⟪gnext, nodeAvg Znext - zStar⟫_ℝ
        = γ * (-2 * ⟪gnext, nodeAvg Znext - zStar⟫_ℝ) := by ring
      _ ≤ γ * (-(3 * μ / 2) * ‖nodeAvg Znext - zStar‖ ^ 2 +
            4 * L ^ 2 / (μ * (Fintype.card ι : ℝ)) * ‖Znext - constVec (nodeAvg Znext)‖ ^ 2) := by
          gcongr; linarith only [hmono, herr, hsp, hcons]
      _ = _ := by ring
  have hrev : -(3 * γ * μ / 2) * ‖nodeAvg Znext - zStar‖ ^ 2 ≤
      -(3 * γ * μ / 4) * ‖Ξk‖ ^ 2 + (3 * γ ^ 3 * μ / 2) * ‖gk‖ ^ 2 := by
    have h2 := norm_add_sq_le_two_mul (nodeAvg Znext - zStar) (γ • gk)
    rw [← hXi_eq, norm_smul, Real.norm_of_nonneg hγ.le, mul_pow] at h2
    calc -(3 * γ * μ / 2) * ‖nodeAvg Znext - zStar‖ ^ 2
        = (3 * γ * μ / 2) * -‖nodeAvg Znext - zStar‖ ^ 2 := by ring
      _ ≤ (3 * γ * μ / 2) * (-(1 / 2) * ‖Ξk‖ ^ 2 + γ ^ 2 * ‖gk‖ ^ 2) := by
          gcongr; linarith only [h2]
      _ = _ := by ring
  have hg_drop : (3 * γ ^ 3 * μ / 2) * ‖gk‖ ^ 2 - γ ^ 2 * ‖gk‖ ^ 2 ≤
      2 * c * γ ^ 2 * L ^ 2 / (Fintype.card ι : ℝ) * ‖Zk - constVec (nodeAvg Zk)‖ ^ 2 -
        c / 2 * γ ^ 2 * ‖avgSaddleGrad gx gy (nodeAvg Zk)‖ ^ 2 := by
    have hsplit : ‖avgSaddleGrad gx gy (nodeAvg Zk)‖ ^ 2 ≤
        2 * ‖gk‖ ^ 2 + 2 * ‖gk - avgSaddleGrad gx gy (nodeAvg Zk)‖ ^ 2 := by
      conv_lhs => rw [show avgSaddleGrad gx gy (nodeAvg Zk) =
        gk - (gk - avgSaddleGrad gx gy (nodeAvg Zk)) by abel]
      exact norm_sub_sq_le_two_mul _ _
    calc (3 * γ ^ 3 * μ / 2) * ‖gk‖ ^ 2 - γ ^ 2 * ‖gk‖ ^ 2
        = -(γ ^ 2 * (1 - 3 * γ * μ / 2) * ‖gk‖ ^ 2) := by ring
      _ ≤ -(γ ^ 2 * c * ‖gk‖ ^ 2) := by gcongr
      _ = c * γ ^ 2 * -‖gk‖ ^ 2 := by ring
      _ ≤ c * γ ^ 2 * (2 * L ^ 2 / (Fintype.card ι : ℝ) * ‖Zk - constVec (nodeAvg Zk)‖ ^ 2 -
            1 / 2 * ‖avgSaddleGrad gx gy (nodeAvg Zk)‖ ^ 2) := by
          gcongr; linarith only [hsplit, norm_nodeAvg_stackedGrad_sub_avgSaddleGrad_sq_le hLip Zk]
      _ = _ := by ring
  have hxi : ‖Ξk‖ ^ 2 + -(3 * γ * μ / 4) * ‖Ξk‖ ^ 2 = (1 - 3 * γ * μ / 4) * ‖Ξk‖ ^ 2 := by ring
  linarith only [hexpand, hdiff_bound, hinner_bound, hrev, hg_drop, hxi]

/-- Repaired pre-substitution one-step optimality-gap contraction bound for DOGT under step size
`γ * L ≤ 1 / 3`. -/
theorem lem_opt_pre [Nonempty ι] {μ L γ : ℝ} {W : Matrix ι ι ℝ}
    {f : ι → E₁ → E₂ → ℝ} {gx : ι → E₁ → E₂ → E₁} {gy : ι → E₁ → E₂ → E₂}
    (hSC : ∀ i, IsStronglyConvexConcave μ (f i))
    (hLip : ∀ i, HasJointLipschitzGrad L (f i) (gx i) (gy i))
    (hW : W.IsBalancedConsensus) {zStar : JointSpace E₁ E₂}
    (hzStar : avgSaddleGrad gx gy zStar = 0) (hγ : 0 < γ) (hγL : γ * L ≤ 1 / 3)
    (z0 : PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂) (k : ℕ) :
    ‖xiGap W gx gy γ z0 zStar (k + 1)‖ ^ 2 ≤
      (1 - 3 * γ * μ / 4) * ‖xiGap W gx gy γ z0 zStar k‖ ^ 2 +
      4 * γ * L ^ 2 / (μ * (Fintype.card ι : ℝ)) *
        ‖dogtZ W gx gy γ z0 (k + 1) - constVec (nodeAvg (dogtZ W gx gy γ z0 (k + 1)))‖ ^ 2 +
      2 * γ ^ 2 * L ^ 2 / (Fintype.card ι : ℝ) *
        ‖dogtZ W gx gy γ z0 (k + 1) - dogtZ W gx gy γ z0 k‖ ^ 2 +
      γ ^ 2 * L ^ 2 / (Fintype.card ι : ℝ) *
        ‖dogtZ W gx gy γ z0 k - constVec (nodeAvg (dogtZ W gx gy γ z0 k))‖ ^ 2 -
      γ ^ 2 / 4 * ‖avgSaddleGrad gx gy (nodeAvg (dogtZ W gx gy γ z0 k))‖ ^ 2 := by
  by_cases hsub : Subsingleton (JointSpace E₁ E₂)
  · simp [norm_zero_of_subsingleton, norm_piLp_zero_of_subsingleton]
  · have : Nontrivial (JointSpace E₁ E₂) := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hγμ : γ * μ ≤ 1 / 3 :=
      (mul_le_mul_of_nonneg_left (mu_le_L_of_nontrivial (hSC i₀) (hLip i₀)) hγ.le).trans hγL
    have h := lem_opt_with_coeff (c := 1 / 2) hSC hLip hW hzStar hγ (by norm_num)
      (by linarith only [hγμ]) z0 k
    have hr1 : 2 * (1 / 2 : ℝ) * γ ^ 2 * L ^ 2 / (Fintype.card ι : ℝ) =
        γ ^ 2 * L ^ 2 / (Fintype.card ι : ℝ) := by ring
    have hr2 : (1 / 2 : ℝ) / 2 * γ ^ 2 = γ ^ 2 / 4 := by ring
    rwa [hr1, hr2] at h

private lemma lem_opt_coeff_bounds {n μ L γ ρ : ℝ} (hn : 0 < n) (hμ : 0 < μ) (hL : 0 < L)
    (hμL : μ ≤ L) (hγ : 0 < γ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hγL : γ * L ≤ 1 / 8) (hγρ : γ * L * ρ ≤ (1 - ρ) / 8) :
    (2 * γ ^ 2 * L ^ 2 / n * (8 * γ ^ 2 * L ^ 2) +
        4 * γ * L ^ 2 / (μ * n) * (4 * γ ^ 2 * (1 + ρ) * ρ * L ^ 2 / (1 - ρ)) ≤
        5 * γ ^ 2 * L ^ 3 / (μ * n)) ∧
    (4 * γ * L ^ 2 / (μ * n) * ((1 + ρ) / 2) + 2 * (3 / 4) * γ ^ 2 * L ^ 2 / n +
        2 * γ ^ 2 * L ^ 2 / n * (8 + 16 * γ ^ 2 * L ^ 2) ≤ 7 * γ * L ^ 2 / (μ * n)) ∧
    (2 * γ ^ 2 * L ^ 2 / n * (4 * γ ^ 2 * ρ) +
        4 * γ * L ^ 2 / (μ * n) * (2 * γ ^ 2 * (1 + ρ) * ρ / (1 - ρ)) ≤
        17 * γ ^ 3 * L ^ 2 * ρ / (μ * n * (1 - ρ))) ∧
    (2 * γ ^ 2 * L ^ 2 / n * (8 * n * γ ^ 2) - (3 / 4) / 2 * γ ^ 2 ≤ -(γ ^ 2 / 8)) := by
  have hq : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hγμ : γ * μ ≤ 1 / 8 := (mul_le_mul_of_nonneg_left hμL hγ.le).trans hγL
  have hγL2 : (γ * L) ^ 2 ≤ 1 / 64 := by
    have h := pow_le_pow_left₀ (by positivity) hγL 2; norm_num at h; exact h
  refine ⟨?_, ?_, ?_, ?_⟩
  · have ha : 4 * γ * L ^ 2 / (μ * n) * (4 * γ ^ 2 * (1 + ρ) * ρ * L ^ 2 / (1 - ρ)) ≤
        4 * γ ^ 2 * L ^ 3 / (μ * n) := by
      have hnonneg : 0 ≤ γ * L * ρ := by positivity
      calc _ = (16 * (1 + ρ) * (γ * L * ρ)) * (γ ^ 2 * L ^ 3) / (μ * n * (1 - ρ)) := by
              field_simp [hμ.ne', hn.ne', hq.ne']; ring
        _ ≤ (4 * (1 - ρ)) * (γ ^ 2 * L ^ 3) / (μ * n * (1 - ρ)) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right (by nlinarith only [hρ0, hρ1, hγρ, hnonneg])
                  (by positivity))
                (by positivity)
        _ = 4 * γ ^ 2 * L ^ 3 / (μ * n) := by field_simp [hμ.ne', hn.ne', hq.ne']
    have hb : 2 * γ ^ 2 * L ^ 2 / n * (8 * γ ^ 2 * L ^ 2) ≤ γ ^ 2 * L ^ 3 / (μ * n) := by
      calc _ = 16 * (γ * L) ^ 2 * μ * (γ ^ 2 * L ^ 2) / (μ * n) := by
              field_simp [hμ.ne', hn.ne']; ring
        _ ≤ L * (γ ^ 2 * L ^ 2) / (μ * n) := by gcongr; nlinarith only [hγL2, hμ, hμL]
        _ = γ ^ 2 * L ^ 3 / (μ * n) := by ring
    linarith only [ha, hb, show γ ^ 2 * L ^ 3 / (μ * n) + 4 * γ ^ 2 * L ^ 3 / (μ * n) =
      5 * γ ^ 2 * L ^ 3 / (μ * n) by ring]
  · have ha : 4 * γ * L ^ 2 / (μ * n) * ((1 + ρ) / 2) ≤ 4 * γ * L ^ 2 / (μ * n) := by
      calc _ ≤ 4 * γ * L ^ 2 / (μ * n) * 1 := by gcongr; linarith only [hρ1]
        _ = _ := mul_one _
    have hb : 2 * (3 / 4) * γ ^ 2 * L ^ 2 / n +
        2 * γ ^ 2 * L ^ 2 / n * (8 + 16 * γ ^ 2 * L ^ 2) ≤ 3 * γ * L ^ 2 / (μ * n) := by
      calc _ = (16 + 32 * (γ * L) ^ 2 + 3 / 2) * (γ * μ) * (γ * L ^ 2 / (μ * n)) := by
              field_simp [hμ.ne', hn.ne']; ring
        _ ≤ 3 * (γ * L ^ 2 / (μ * n)) := by gcongr; nlinarith only [hγL2, hγμ, hγ, hμ]
        _ = 3 * γ * L ^ 2 / (μ * n) := by ring
    linarith only [ha, hb, show 4 * γ * L ^ 2 / (μ * n) + 3 * γ * L ^ 2 / (μ * n) =
      7 * γ * L ^ 2 / (μ * n) by ring]
  · have ha : 4 * γ * L ^ 2 / (μ * n) * (2 * γ ^ 2 * (1 + ρ) * ρ / (1 - ρ)) ≤
        16 * γ ^ 3 * L ^ 2 * ρ / (μ * n * (1 - ρ)) := by
      calc _ = (1 + ρ) * (8 * γ ^ 3 * L ^ 2 * ρ / (μ * n * (1 - ρ))) := by
              field_simp [hμ.ne', hn.ne', hq.ne']; ring
        _ ≤ 2 * (8 * γ ^ 3 * L ^ 2 * ρ / (μ * n * (1 - ρ))) := by gcongr; linarith only [hρ1]
        _ = 16 * γ ^ 3 * L ^ 2 * ρ / (μ * n * (1 - ρ)) := by ring
    have hb : 2 * γ ^ 2 * L ^ 2 / n * (4 * γ ^ 2 * ρ) ≤
        γ ^ 3 * L ^ 2 * ρ / (μ * n * (1 - ρ)) := by
      calc _ = 8 * (γ * μ) * (1 - ρ) * (γ ^ 3 * L ^ 2 * ρ / (μ * n * (1 - ρ))) := by
              field_simp [hμ.ne', hn.ne', hq.ne']; ring
        _ ≤ 1 * (γ ^ 3 * L ^ 2 * ρ / (μ * n * (1 - ρ))) := by
              gcongr; nlinarith only [hγμ, hγ, hμ, hρ0, hq]
        _ = _ := one_mul _
    linarith only [ha, hb, show γ ^ 3 * L ^ 2 * ρ / (μ * n * (1 - ρ)) +
      16 * γ ^ 3 * L ^ 2 * ρ / (μ * n * (1 - ρ)) =
      17 * γ ^ 3 * L ^ 2 * ρ / (μ * n * (1 - ρ)) by ring]
  · have hl : 2 * γ ^ 2 * L ^ 2 / n * (8 * n * γ ^ 2) - (3 / 4) / 2 * γ ^ 2 =
        (16 * (γ * L) ^ 2 - 3 / 8) * γ ^ 2 := by field_simp [hn.ne']; ring
    rw [hl]; nlinarith only [hγL2, sq_nonneg γ]

/-- Repaired step-`k` optimality-gap contraction bound for DOGT obtained by substituting the
consensus and iterate-gap bounds into the optimality-gap recursion. -/
theorem lem_opt [Nonempty ι] [DecidableEq ι] {μ L γ : ℝ} {W : Matrix ι ι ℝ}
    {f : ι → E₁ → E₂ → ℝ} {gx : ι → E₁ → E₂ → E₁} {gy : ι → E₁ → E₂ → E₂}
    (hSC : ∀ i, IsStronglyConvexConcave μ (f i))
    (hLip : ∀ i, HasJointLipschitzGrad L (f i) (gx i) (gy i))
    (hW : W.IsBalancedConsensus) (hρ : spectralGapSq W < 1)
    {zStar : JointSpace E₁ E₂} (hzStar : avgSaddleGrad gx gy zStar = 0)
    (hγ : 0 < γ) (hγL : γ * L ≤ 1 / 8)
    (hγρ : γ * L * spectralGapSq W ≤ (1 - spectralGapSq W) / 8)
    (z0 : PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂) (k : ℕ) :
    ‖xiGap W gx gy γ z0 zStar (k + 1)‖ ^ 2 ≤
      (1 - 3 * γ * μ / 4) * ‖xiGap W gx gy γ z0 zStar k‖ ^ 2 +
      5 * γ ^ 2 * L ^ 3 / (μ * (Fintype.card ι : ℝ)) *
        ‖dogtZ W gx gy γ z0 k - dogtZPrev W gx gy γ z0 k‖ ^ 2 +
      7 * γ * L ^ 2 / (μ * (Fintype.card ι : ℝ)) *
        ‖dogtZ W gx gy γ z0 k - constVec (nodeAvg (dogtZ W gx gy γ z0 k))‖ ^ 2 +
      17 * γ ^ 3 * L ^ 2 * spectralGapSq W /
          (μ * (Fintype.card ι : ℝ) * (1 - spectralGapSq W)) *
        ‖dogtR W gx gy γ z0 k - constVec (nodeAvg (dogtR W gx gy γ z0 k))‖ ^ 2 -
      γ ^ 2 / 8 * ‖avgSaddleGrad gx gy (nodeAvg (dogtZ W gx gy γ z0 k))‖ ^ 2 := by
  by_cases hsub : Subsingleton (JointSpace E₁ E₂)
  · simp [norm_zero_of_subsingleton, norm_piLp_zero_of_subsingleton]
  · have : Nontrivial (JointSpace E₁ E₂) := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hμ : 0 < μ := (hSC i₀).pos
    have hL : 0 < L := (hLip i₀).pos
    have hμL : μ ≤ L := mu_le_L_of_nontrivial (hSC i₀) (hLip i₀)
    have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    have hγμ : γ * μ ≤ 1 / 8 := (mul_le_mul_of_nonneg_left hμL hγ.le).trans hγL
    obtain ⟨hG, hC, hT, hD⟩ :=
      lem_opt_coeff_bounds hn hμ hL hμL hγ (spectralGapSq_nonneg W) hρ hγL hγρ
    have hcomb := combine_lyap_step (a := 0) (b := 0) (c := 0)
      (tT := 0) (tG := 0) (tC := 0) (tD := 0) (T' := 0)
      (αX := 1 - 3 * γ * μ / 4) (αG := 5 * γ ^ 2 * L ^ 3 / (μ * (Fintype.card ι : ℝ)))
      (αC := 7 * γ * L ^ 2 / (μ * (Fintype.card ι : ℝ)))
      (αT := 17 * γ ^ 3 * L ^ 2 * spectralGapSq W /
        (μ * (Fintype.card ι : ℝ) * (1 - spectralGapSq W)))
      (αD := -(γ ^ 2 / 8))
      (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
      (by positivity) (by positivity) le_rfl
      (lem_opt_with_coeff (c := 3 / 4) hSC hLip hW hzStar hγ (by norm_num)
        (by linarith only [hγμ]) z0 k)
      (lem_z_iter_gap hLip hW hρ hγ z0 k) (lem_cons hLip hW hρ hγ z0 k) (by simp) le_rfl
      (by simpa only [zero_add, zero_mul, add_zero] using hG)
      (by simpa only [zero_add, zero_mul, add_zero] using hC)
      (by simpa only [zero_add, zero_mul, add_zero] using hT)
      (by simpa only [zero_add, zero_mul, add_zero] using hD)
    linarith only [hcomb]

end SupportingLemmas

/-! ### 3. Repaired Lyapunov Function and Linear Contraction -/

section LyapunovWeights

/-- Lyapunov weight `c₀ = 1 / (128 * n)` on the squared iterate difference `‖Z_k - Z_{k-1}‖ ^ 2`. -/
@[expose] noncomputable def lyapC0 (ι : Type*) [Fintype ι] : ℝ :=
  1 / (128 * (Fintype.card ι : ℝ))

/-- Definitional expansion of `lyapC0`. -/
theorem lyapC0_def {ι : Type*} [Fintype ι] : lyapC0 ι = 1 / (128 * (Fintype.card ι : ℝ)) := rfl

/-- Positivity of `lyapC0` on any nonempty finite node set. -/
theorem lyapC0_pos {ι : Type*} [Fintype ι] [Nonempty ι] : 0 < lyapC0 ι := by
  rw [lyapC0_def]
  have : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  positivity

/-- Repaired Lyapunov weight `c₁ = (16 * γ * L ^ 2 / μ + 1) / (n * (1 - spectralGapSq W))` on the
squared consensus error. -/
@[expose] noncomputable def lyapC1 (ι : Type*) [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (μ L γ : ℝ) : ℝ :=
  (16 * γ * L ^ 2 / μ + 1) / ((Fintype.card ι : ℝ) * (1 - spectralGapSq W))

/-- Definitional expansion of `lyapC1`. -/
theorem lyapC1_def {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ) (μ L γ : ℝ) :
    lyapC1 ι W μ L γ =
      (16 * γ * L ^ 2 / μ + 1) / ((Fintype.card ι : ℝ) * (1 - spectralGapSq W)) := rfl

/-- Positivity of `lyapC1` under `spectralGapSq W < 1`, `μ > 0`, and `γ > 0`. -/
theorem lyapC1_pos {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] {W : Matrix ι ι ℝ}
    {μ L γ : ℝ} (hρ : spectralGapSq W < 1) (hμ : 0 < μ) (hγ : 0 < γ) : 0 < lyapC1 ι W μ L γ := by
  rw [lyapC1_def]
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hq : 0 < 1 - spectralGapSq W := sub_pos.mpr hρ
  have hnn : 0 ≤ 16 * γ * L ^ 2 / μ := by positivity
  exact div_pos (by linarith only [hnn]) (mul_pos hcard hq)

/-- Repaired Lyapunov weight
`c₂ = 32 * γ ^ 2 * spectralGapSq W * (20 * γ * L ^ 2 / μ + 2) / (n * (1 - spectralGapSq W) ^ 3)`
on the squared gradient-tracking error. -/
@[expose] noncomputable def lyapC2 (ι : Type*) [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (μ L γ : ℝ) : ℝ :=
  32 * γ ^ 2 * spectralGapSq W * (20 * γ * L ^ 2 / μ + 2) /
    ((Fintype.card ι : ℝ) * (1 - spectralGapSq W) ^ 3)

/-- Definitional expansion of `lyapC2`. -/
theorem lyapC2_def {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ) (μ L γ : ℝ) :
    lyapC2 ι W μ L γ =
      32 * γ ^ 2 * spectralGapSq W * (20 * γ * L ^ 2 / μ + 2) /
        ((Fintype.card ι : ℝ) * (1 - spectralGapSq W) ^ 3) := rfl

/-- Nonnegativity of `lyapC2` under `spectralGapSq W < 1`, `μ > 0`, and `γ > 0`. -/
theorem lyapC2_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Matrix ι ι ℝ} {μ L γ : ℝ}
    (hρ : spectralGapSq W < 1) (hμ : 0 < μ) (hγ : 0 < γ) : 0 ≤ lyapC2 ι W μ L γ := by
  rw [lyapC2_def]
  have hρ0 : 0 ≤ spectralGapSq W := spectralGapSq_nonneg W
  have hq : 0 < 1 - spectralGapSq W := sub_pos.mpr hρ
  have hnum : 0 ≤ 20 * γ * L ^ 2 / μ + 2 := by
    have : 0 ≤ 20 * γ * L ^ 2 / μ := by positivity
    linarith only [this]
  positivity

variable {ι : Type*} [Fintype ι]

/-- Linear contraction rate `min (3 * γ * μ / 4) ((1 - spectralGapSq W) / 8)` of DOGT. -/
@[expose] noncomputable def dogtContractionRate [DecidableEq ι] (W : Matrix ι ι ℝ) (μ γ : ℝ) : ℝ :=
  min (3 * γ * μ / 4) ((1 - spectralGapSq W) / 8)

/-- Definitional expansion of `dogtContractionRate`. -/
theorem dogtContractionRate_def [DecidableEq ι] (W : Matrix ι ι ℝ) (μ γ : ℝ) :
    dogtContractionRate W μ γ = min (3 * γ * μ / 4) ((1 - spectralGapSq W) / 8) := rfl

/-- Strict positivity of `dogtContractionRate` under `spectralGapSq W < 1`, `μ > 0`, and
`γ > 0`. -/
theorem dogtContractionRate_pos [DecidableEq ι] {W : Matrix ι ι ℝ} {μ γ : ℝ}
    (hρ : spectralGapSq W < 1) (hμ : 0 < μ) (hγ : 0 < γ) : 0 < dogtContractionRate W μ γ :=
  lt_min (by positivity) (by linarith only [hρ])

/-- Universal upper bound `dogtContractionRate W μ γ ≤ 1 / 8`. -/
theorem dogtContractionRate_le_one_div_eight [DecidableEq ι] (W : Matrix ι ι ℝ) (μ γ : ℝ) :
    dogtContractionRate W μ γ ≤ 1 / 8 :=
  (min_le_right _ _).trans (by linarith only [spectralGapSq_nonneg W])

/-- Repaired step-size admissibility condition guaranteeing linear contraction of `dogtLyapunov`,
combining the smoothness, consensus-gap, and condition-number coupled mixing bounds. -/
@[expose] def IsValidDOGTStepsize [DecidableEq ι] (W : Matrix ι ι ℝ) (μ L γ : ℝ) : Prop :=
  0 < γ ∧
    γ * L ≤ 1 / 64 ∧
    γ * L * Real.sqrt (spectralGapSq W) ≤ (1 - spectralGapSq W) ^ 2 / 144 ∧
    (γ * L) ^ 3 * (L / μ) * spectralGapSq W ≤ (1 - spectralGapSq W) ^ 4 / 524288

/-- Definitional equality for `IsValidDOGTStepsize`. -/
theorem isValidDOGTStepsize_def [DecidableEq ι] (W : Matrix ι ι ℝ) (μ L γ : ℝ) :
    IsValidDOGTStepsize W μ L γ =
      (0 < γ ∧
        γ * L ≤ 1 / 64 ∧
        γ * L * Real.sqrt (spectralGapSq W) ≤ (1 - spectralGapSq W) ^ 2 / 144 ∧
        (γ * L) ^ 3 * (L / μ) * spectralGapSq W ≤ (1 - spectralGapSq W) ^ 4 / 524288) := rfl

/-- Characterization of `IsValidDOGTStepsize`. -/
@[simp] theorem isValidDOGTStepsize_iff [DecidableEq ι] {W : Matrix ι ι ℝ} {μ L γ : ℝ} :
    IsValidDOGTStepsize W μ L γ ↔
      0 < γ ∧
        γ * L ≤ 1 / 64 ∧
        γ * L * Real.sqrt (spectralGapSq W) ≤ (1 - spectralGapSq W) ^ 2 / 144 ∧
        (γ * L) ^ 3 * (L / μ) * spectralGapSq W ≤ (1 - spectralGapSq W) ^ 4 / 524288 := Iff.rfl

end LyapunovWeights

section LyapunovContraction

variable {ι E₁ E₂ : Type*} [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
variable [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- Repaired DOGT Lyapunov potential combining the optimality gap, iterate gap, consensus error,
and gradient-tracking error. -/
@[expose]
noncomputable def dogtLyapunov (W : Matrix ι ι ℝ) (gx : ι → E₁ → E₂ → E₁) (gy : ι → E₁ → E₂ → E₂)
    (μ L γ : ℝ) (z0 : PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂)
    (zStar : JointSpace E₁ E₂) (k : ℕ) : ℝ :=
  ‖xiGap W gx gy γ z0 zStar k‖ ^ 2 +
    lyapC0 ι * ‖dogtZ W gx gy γ z0 k - dogtZPrev W gx gy γ z0 k‖ ^ 2 +
    lyapC1 ι W μ L γ *
      ‖dogtZ W gx gy γ z0 k - constVec (nodeAvg (dogtZ W gx gy γ z0 k))‖ ^ 2 +
    lyapC2 ι W μ L γ *
      ‖dogtR W gx gy γ z0 k - constVec (nodeAvg (dogtR W gx gy γ z0 k))‖ ^ 2

/-- Definitional expansion of `dogtLyapunov`. -/
theorem dogtLyapunov_def (W : Matrix ι ι ℝ) (gx : ι → E₁ → E₂ → E₁) (gy : ι → E₁ → E₂ → E₂)
    (μ L γ : ℝ) (z0 : PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂)
    (zStar : JointSpace E₁ E₂) (k : ℕ) :
    dogtLyapunov W gx gy μ L γ z0 zStar k =
      ‖xiGap W gx gy γ z0 zStar k‖ ^ 2 +
        lyapC0 ι * ‖dogtZ W gx gy γ z0 k - dogtZPrev W gx gy γ z0 k‖ ^ 2 +
        lyapC1 ι W μ L γ *
          ‖dogtZ W gx gy γ z0 k - constVec (nodeAvg (dogtZ W gx gy γ z0 k))‖ ^ 2 +
        lyapC2 ι W μ L γ *
          ‖dogtR W gx gy γ z0 k - constVec (nodeAvg (dogtR W gx gy γ z0 k))‖ ^ 2 := rfl

/-- Nonnegativity of `dogtLyapunov`. -/
theorem dogtLyapunov_nonneg [Nonempty ι] {W : Matrix ι ι ℝ}
    {gx : ι → E₁ → E₂ → E₁} {gy : ι → E₁ → E₂ → E₂} {μ L γ : ℝ}
    (hρ : spectralGapSq W < 1) (hμ : 0 < μ) (hγ : 0 < γ)
    (z0 : PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂) (zStar : JointSpace E₁ E₂) (k : ℕ) :
    0 ≤ dogtLyapunov W gx gy μ L γ z0 zStar k := by
  rw [dogtLyapunov_def]
  have h0 : 0 ≤ lyapC0 ι := (lyapC0_pos (ι := ι)).le
  have h1 : 0 ≤ lyapC1 ι W μ L γ := (lyapC1_pos hρ hμ hγ).le
  have h2 : 0 ≤ lyapC2 ι W μ L γ := lyapC2_nonneg hρ hμ hγ
  positivity

/-- The squared optimality gap `‖xiGap ... k‖ ^ 2` is bounded above by `dogtLyapunov`. -/
theorem norm_xiGap_sq_le_dogtLyapunov [Nonempty ι] {W : Matrix ι ι ℝ}
    {gx : ι → E₁ → E₂ → E₁} {gy : ι → E₁ → E₂ → E₂} {μ L γ : ℝ}
    (hρ : spectralGapSq W < 1) (hμ : 0 < μ) (hγ : 0 < γ)
    (z0 : PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂) (zStar : JointSpace E₁ E₂) (k : ℕ) :
    ‖xiGap W gx gy γ z0 zStar k‖ ^ 2 ≤ dogtLyapunov W gx gy μ L γ z0 zStar k := by
  rw [dogtLyapunov_def]
  have h0 : 0 ≤ lyapC0 ι * ‖dogtZ W gx gy γ z0 k - dogtZPrev W gx gy γ z0 k‖ ^ 2 :=
    mul_nonneg (lyapC0_pos (ι := ι)).le (sq_nonneg _)
  have h1 : 0 ≤ lyapC1 ι W μ L γ *
      ‖dogtZ W gx gy γ z0 k - constVec (nodeAvg (dogtZ W gx gy γ z0 k))‖ ^ 2 :=
    mul_nonneg (lyapC1_pos hρ hμ hγ).le (sq_nonneg _)
  have h2 : 0 ≤ lyapC2 ι W μ L γ *
      ‖dogtR W gx gy γ z0 k - constVec (nodeAvg (dogtR W gx gy γ z0 k))‖ ^ 2 :=
    mul_nonneg (lyapC2_nonneg hρ hμ hγ) (sq_nonneg _)
  linarith only [h0, h1, h2]

/-- The weighted squared consensus error is bounded above by `dogtLyapunov`. -/
theorem norm_cons_sq_le_dogtLyapunov [Nonempty ι] {W : Matrix ι ι ℝ}
    {gx : ι → E₁ → E₂ → E₁} {gy : ι → E₁ → E₂ → E₂} {μ L γ : ℝ}
    (hρ : spectralGapSq W < 1) (hμ : 0 < μ) (hγ : 0 < γ)
    (z0 : PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂) (zStar : JointSpace E₁ E₂) (k : ℕ) :
    lyapC1 ι W μ L γ *
        ‖dogtZ W gx gy γ z0 k - constVec (nodeAvg (dogtZ W gx gy γ z0 k))‖ ^ 2 ≤
      dogtLyapunov W gx gy μ L γ z0 zStar k := by
  rw [dogtLyapunov_def]
  have h0 : 0 ≤ lyapC0 ι * ‖dogtZ W gx gy γ z0 k - dogtZPrev W gx gy γ z0 k‖ ^ 2 :=
    mul_nonneg (lyapC0_pos (ι := ι)).le (sq_nonneg _)
  have h2 : 0 ≤ lyapC2 ι W μ L γ *
      ‖dogtR W gx gy γ z0 k - constVec (nodeAvg (dogtR W gx gy γ z0 k))‖ ^ 2 :=
    mul_nonneg (lyapC2_nonneg hρ hμ hγ) (sq_nonneg _)
  linarith only [sq_nonneg ‖xiGap W gx gy γ z0 zStar k‖, h0, h2]

omit [DecidableEq ι] in
/-- Squared distance from `nodeAvg (dogtZ W gx gy γ z0 k)` to `zStar` is bounded in terms of
`‖xiGap W gx gy γ z0 zStar k‖ ^ 2` and `‖dogtZ W gx gy γ z0 k - dogtZPrev W gx gy γ z0 k‖ ^ 2`. -/
theorem norm_nodeAvg_dogtZ_sub_sq_le [Nonempty ι] {L γ : ℝ} (W : Matrix ι ι ℝ)
    {f : ι → E₁ → E₂ → ℝ} {gx : ι → E₁ → E₂ → E₁} {gy : ι → E₁ → E₂ → E₂}
    (hLip : ∀ i, HasJointLipschitzGrad L (f i) (gx i) (gy i))
    (z0 : PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂) (zStar : JointSpace E₁ E₂) (k : ℕ) :
    ‖nodeAvg (dogtZ W gx gy γ z0 k) - zStar‖ ^ 2 ≤
      2 * ‖xiGap W gx gy γ z0 zStar k‖ ^ 2 +
        4 * γ ^ 2 * L ^ 2 / (Fintype.card ι : ℝ) *
          ‖dogtZ W gx gy γ z0 k - dogtZPrev W gx gy γ z0 k‖ ^ 2 := by
  set Zk := dogtZ W gx gy γ z0 k
  set Zp := dogtZPrev W gx gy γ z0 k
  set gdiff := nodeAvg (stackedGrad gx gy Zk) - nodeAvg (stackedGrad gx gy Zp)
  have hsplit : nodeAvg Zk - zStar = xiGap W gx gy γ z0 zStar k + γ • gdiff := by
    rw [xiGap_def]; dsimp only [Zk, Zp, gdiff]; module
  have h2 := norm_add_sq_le_two_mul (xiGap W gx gy γ z0 zStar k) (γ • gdiff)
  rw [← hsplit, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h2
  have hg_le : ‖gdiff‖ ^ 2 ≤ 2 * L ^ 2 / (Fintype.card ι : ℝ) * ‖Zk - Zp‖ ^ 2 := by
    rw [show gdiff = nodeAvg (stackedGrad gx gy Zk - stackedGrad gx gy Zp) from
      (nodeAvg_sub _ _).symm]
    calc ‖nodeAvg (stackedGrad gx gy Zk - stackedGrad gx gy Zp)‖ ^ 2
        ≤ (Fintype.card ι : ℝ)⁻¹ * ‖stackedGrad gx gy Zk - stackedGrad gx gy Zp‖ ^ 2 :=
          norm_nodeAvg_sq_le _
      _ ≤ (Fintype.card ι : ℝ)⁻¹ * (2 * L ^ 2 * ‖Zk - Zp‖ ^ 2) := by
          gcongr; exact norm_stackedGrad_sub_sq_le hLip Zk Zp
      _ = 2 * L ^ 2 / (Fintype.card ι : ℝ) * ‖Zk - Zp‖ ^ 2 := by rw [div_eq_mul_inv]; ring
  have hmul : 2 * (γ ^ 2 * ‖gdiff‖ ^ 2) ≤
      4 * γ ^ 2 * L ^ 2 / (Fintype.card ι : ℝ) * ‖Zk - Zp‖ ^ 2 := by
    calc 2 * (γ ^ 2 * ‖gdiff‖ ^ 2)
        ≤ 2 * (γ ^ 2 * (2 * L ^ 2 / (Fintype.card ι : ℝ) * ‖Zk - Zp‖ ^ 2)) := by gcongr
      _ = 4 * γ ^ 2 * L ^ 2 / (Fintype.card ι : ℝ) * ‖Zk - Zp‖ ^ 2 := by ring
  linarith only [h2, hmul]

/-- The full stacked iterate residual `‖dogtZ W gx gy γ z0 k - constVec zStar‖ ^ 2` is
controlled by `4 * (Fintype.card ι : ℝ) * dogtLyapunov W gx gy μ L γ z0 zStar k` whenever
`spectralGapSq W < 1` and `γ * L ≤ 1 / 64`. -/
theorem norm_dogtZ_sub_constVec_sq_le_dogtLyapunov [Nonempty ι] {μ L γ : ℝ}
    {W : Matrix ι ι ℝ} {f : ι → E₁ → E₂ → ℝ}
    {gx : ι → E₁ → E₂ → E₁} {gy : ι → E₁ → E₂ → E₂}
    (hLip : ∀ i, HasJointLipschitzGrad L (f i) (gx i) (gy i))
    (hρ : spectralGapSq W < 1) (hμ : 0 < μ) (hγ : 0 < γ) (hγL : γ * L ≤ 1 / 64)
    (z0 : PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂) (zStar : JointSpace E₁ E₂) (k : ℕ) :
    ‖dogtZ W gx gy γ z0 k - constVec zStar‖ ^ 2 ≤
      4 * (Fintype.card ι : ℝ) * dogtLyapunov W gx gy μ L γ z0 zStar k := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hL : 0 < L := (hLip i₀).pos
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hρ0 : 0 ≤ spectralGapSq W := spectralGapSq_nonneg W
  have hq : 0 < 1 - spectralGapSq W := sub_pos.mpr hρ
  set Zk := dogtZ W gx gy γ z0 k
  set Zp := dogtZPrev W gx gy γ z0 k
  set Rk := dogtR W gx gy γ z0 k
  set Ξk := xiGap W gx gy γ z0 zStar k
  have havg_eq : nodeAvg (Zk - constVec zStar) = nodeAvg Zk - zStar := by
    rw [nodeAvg_sub, nodeAvg_constVec]
  have hrem_eq : Zk - constVec zStar - constVec (nodeAvg Zk - zStar) =
      Zk - constVec (nodeAvg Zk) := by rw [constVec_sub]; abel
  have hsplit := norm_sub_constVec_nodeAvg_sq (Zk - constVec zStar)
  rw [havg_eq, hrem_eq] at hsplit
  have havg_bound : (Fintype.card ι : ℝ) * ‖nodeAvg Zk - zStar‖ ^ 2 ≤
      2 * (Fintype.card ι : ℝ) * ‖Ξk‖ ^ 2 + 4 * γ ^ 2 * L ^ 2 * ‖Zk - Zp‖ ^ 2 := by
    calc (Fintype.card ι : ℝ) * ‖nodeAvg Zk - zStar‖ ^ 2
        ≤ (Fintype.card ι : ℝ) * (2 * ‖Ξk‖ ^ 2 +
            4 * γ ^ 2 * L ^ 2 / (Fintype.card ι : ℝ) * ‖Zk - Zp‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (norm_nodeAvg_dogtZ_sub_sq_le W hLip z0 zStar k) hn.le
      _ = 2 * (Fintype.card ι : ℝ) * ‖Ξk‖ ^ 2 + 4 * γ ^ 2 * L ^ 2 * ‖Zk - Zp‖ ^ 2 := by
          field_simp [hn.ne']
  have hterm_xi : 2 * (Fintype.card ι : ℝ) * ‖Ξk‖ ^ 2 ≤ 4 * (Fintype.card ι : ℝ) * ‖Ξk‖ ^ 2 := by
    have hnn : 0 ≤ (Fintype.card ι : ℝ) * ‖Ξk‖ ^ 2 := by positivity
    linarith only [hnn]
  have hterm_gap : 4 * γ ^ 2 * L ^ 2 * ‖Zk - Zp‖ ^ 2 ≤
      4 * (Fintype.card ι : ℝ) * (lyapC0 ι * ‖Zk - Zp‖ ^ 2) := by
    have hγL2 : (γ * L) ^ 2 ≤ 1 / 4096 := by
      have h := pow_le_pow_left₀ (by positivity) hγL 2; norm_num at h; exact h
    have hcoeff : 4 * γ ^ 2 * L ^ 2 ≤ 4 * (Fintype.card ι : ℝ) * lyapC0 ι := by
      rw [lyapC0_def]
      calc 4 * γ ^ 2 * L ^ 2 = 4 * (γ * L) ^ 2 := by ring
        _ ≤ 1 / 32 := by linarith only [hγL2]
        _ = 4 * (Fintype.card ι : ℝ) * (1 / (128 * (Fintype.card ι : ℝ))) := by
          field_simp [hn.ne']; ring
    calc 4 * γ ^ 2 * L ^ 2 * ‖Zk - Zp‖ ^ 2
        ≤ (4 * (Fintype.card ι : ℝ) * lyapC0 ι) * ‖Zk - Zp‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
      _ = 4 * (Fintype.card ι : ℝ) * (lyapC0 ι * ‖Zk - Zp‖ ^ 2) := by ring
  have hterm_cons : ‖Zk - constVec (nodeAvg Zk)‖ ^ 2 ≤
      4 * (Fintype.card ι : ℝ) * (lyapC1 ι W μ L γ * ‖Zk - constVec (nodeAvg Zk)‖ ^ 2) := by
    have hcoeff : 1 ≤ 4 * (Fintype.card ι : ℝ) * lyapC1 ι W μ L γ := by
      rw [lyapC1_def]
      have hnum : 1 ≤ 16 * γ * L ^ 2 / μ + 1 := by
        have : 0 ≤ 16 * γ * L ^ 2 / μ := by positivity
        linarith only [this]
      calc (1 : ℝ) = (1 - spectralGapSq W) / (1 - spectralGapSq W) := (div_self hq.ne').symm
        _ ≤ 4 * (16 * γ * L ^ 2 / μ + 1) / (1 - spectralGapSq W) :=
          div_le_div_of_nonneg_right (by linarith only [hρ0, hnum]) hq.le
        _ = 4 * (Fintype.card ι : ℝ) *
            ((16 * γ * L ^ 2 / μ + 1) / ((Fintype.card ι : ℝ) * (1 - spectralGapSq W))) := by
          field_simp [hn.ne', hq.ne']
    calc ‖Zk - constVec (nodeAvg Zk)‖ ^ 2
        = 1 * ‖Zk - constVec (nodeAvg Zk)‖ ^ 2 := (one_mul _).symm
      _ ≤ (4 * (Fintype.card ι : ℝ) * lyapC1 ι W μ L γ) * ‖Zk - constVec (nodeAvg Zk)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
      _ = 4 * (Fintype.card ι : ℝ) *
            (lyapC1 ι W μ L γ * ‖Zk - constVec (nodeAvg Zk)‖ ^ 2) := by ring
  have hterm_track : 0 ≤
      4 * (Fintype.card ι : ℝ) * (lyapC2 ι W μ L γ * ‖Rk - constVec (nodeAvg Rk)‖ ^ 2) :=
    mul_nonneg (by positivity) (mul_nonneg (lyapC2_nonneg hρ hμ hγ) (sq_nonneg _))
  rw [dogtLyapunov_def]
  change ‖Zk - constVec zStar‖ ^ 2 ≤
    4 * (Fintype.card ι : ℝ) *
      (‖Ξk‖ ^ 2 + lyapC0 ι * ‖Zk - Zp‖ ^ 2 +
        lyapC1 ι W μ L γ * ‖Zk - constVec (nodeAvg Zk)‖ ^ 2 +
        lyapC2 ι W μ L γ * ‖Rk - constVec (nodeAvg Rk)‖ ^ 2)
  linarith only [hsplit, havg_bound, hterm_xi, hterm_gap, hterm_cons, hterm_track]

private lemma lyap_coeff_bounds {n μ L γ ρ : ℝ} (hn : 0 < n) (hμ : 0 < μ) (hL : 0 < L)
    (hγ : 0 < γ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hg : γ * L ≤ 1 / 64)
    (hgρ : γ * L * Real.sqrt ρ ≤ (1 - ρ) ^ 2 / 144)
    (hgκ : (γ * L) ^ 3 * (L / μ) * ρ ≤ (1 - ρ) ^ 4 / 524288) :
    let q := 1 - ρ
    let c0 := 1 / (128 * n)
    let c1 := (16 * γ * L ^ 2 / μ + 1) / (n * q)
    let c2 := 32 * γ ^ 2 * ρ * (20 * γ * L ^ 2 / μ + 2) / (n * q ^ 3)
    ((c1 + 4 * γ * L ^ 2 / (μ * n)) * ((1 + ρ) / 2) + γ ^ 2 * L ^ 2 / n +
        (c0 + 2 * γ ^ 2 * L ^ 2 / n) * (8 + 16 * γ ^ 2 * L ^ 2) +
        c2 * (36 * L ^ 2 * ρ / q) ≤ (1 - q / 8) * c1) ∧
    ((c0 + 2 * γ ^ 2 * L ^ 2 / n) * (4 * γ ^ 2 * ρ) +
        (c1 + 4 * γ * L ^ 2 / (μ * n)) * (2 * γ ^ 2 * (1 + ρ) * ρ / q) +
        c2 * ((3 + ρ) / 4) ≤ (1 - q / 8) * c2) ∧
    ((c0 + 2 * γ ^ 2 * L ^ 2 / n) * (8 * γ ^ 2 * L ^ 2) +
        (c1 + 4 * γ * L ^ 2 / (μ * n)) * (4 * γ ^ 2 * (1 + ρ) * ρ * L ^ 2 / q) +
        c2 * (32 * γ ^ 2 * L ^ 4 * ρ / q) ≤ (7 / 8) * c0) ∧
    ((c0 + 2 * γ ^ 2 * L ^ 2 / n) * (8 * n * γ ^ 2) +
        c2 * (32 * n * γ ^ 2 * L ^ 2 * ρ / q) ≤ γ ^ 2 / 4) := by
  intro q c0 c1 c2
  have hq : 0 < q := sub_pos.mpr hρ1
  have hq2 : q ^ 2 ≤ 1 := by nlinarith only [hρ0, hq]
  have hg2 : (γ * L) ^ 2 ≤ 1 / 4096 := by
    have h := pow_le_pow_left₀ (by positivity) hg 2; norm_num at h; exact h
  have hgρ2 : (γ * L) ^ 2 * ρ ≤ q ^ 4 / 20736 := by
    have h := pow_le_pow_left₀ (by positivity) hgρ 2
    have hl : (γ * L * Real.sqrt ρ) ^ 2 = (γ * L) ^ 2 * ρ := by rw [mul_pow, Real.sq_sqrt hρ0]
    have hr : (q ^ 2 / 144) ^ 2 = q ^ 4 / 20736 := by ring
    linarith only [h, hl, hr]
  have hgκ' : (γ * L) ^ 3 * (L / μ) * ρ ≤ q ^ 4 / 524288 := hgκ
  have haG : c0 + 2 * γ ^ 2 * L ^ 2 / n ≤ (17 / 2048) / n := by
    calc c0 + 2 * γ ^ 2 * L ^ 2 / n = (1 / 128 + 2 * (γ * L) ^ 2) / n := by
            dsimp only [c0]; field_simp [hn.ne']
      _ ≤ (17 / 2048) / n := by gcongr; linarith only [hg2]
  have haC : c1 + 4 * γ * L ^ 2 / (μ * n) ≤ (20 * γ * L ^ 2 / μ + 1) / (n * q) := by
    calc c1 + 4 * γ * L ^ 2 / (μ * n)
        = (16 * γ * L ^ 2 / μ + 1 + 4 * γ * L ^ 2 / μ * q) / (n * q) := by
            dsimp only [c1]; field_simp [hn.ne', hμ.ne', hq.ne']
      _ ≤ (16 * γ * L ^ 2 / μ + 1 + 4 * γ * L ^ 2 / μ * 1) / (n * q) := by
            gcongr; dsimp only [q]; linarith only [hρ0]
      _ = (20 * γ * L ^ 2 / μ + 1) / (n * q) := by ring
  have hc2m : c2 * (L ^ 2 * ρ / q) ≤ (1 / 200) / n := by
    calc c2 * (L ^ 2 * ρ / q)
        = 32 * ρ * (20 * ((γ * L) ^ 3 * (L / μ) * ρ) + 2 * ((γ * L) ^ 2 * ρ)) / (n * q ^ 4) := by
            dsimp only [c2]; field_simp [hn.ne', hμ.ne', hq.ne']
      _ ≤ 32 * 1 * ((20 / 524288 + 2 / 20736) * q ^ 4) / (n * q ^ 4) := by
            gcongr; linarith only [hgκ', hgρ2]
      _ = (32 * (20 / 524288 + 2 / 20736)) * q ^ 4 / (n * q ^ 4) := by ring
      _ ≤ (1 / 200) * q ^ 4 / (n * q ^ 4) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hq.le 4)) (by positivity)
      _ = (1 / 200) / n := by field_simp [hn.ne', hq.ne']
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hslack : (3 / 8) / n ≤
        (1 - q / 8) * c1 - (c1 + 4 * γ * L ^ 2 / (μ * n)) * ((1 + ρ) / 2) := by
      have hid : (1 - q / 8) * c1 - (c1 + 4 * γ * L ^ 2 / (μ * n)) * ((1 + ρ) / 2) =
          (3 / 8 + 2 * (γ * L ^ 2 / μ) + 2 * (γ * L ^ 2 / μ) * q) / n := by
        dsimp only [c1, q]; field_simp [hn.ne', hμ.ne', hq.ne']; ring
      rw [hid]; gcongr
      have : 0 ≤ 2 * (γ * L ^ 2 / μ) + 2 * (γ * L ^ 2 / μ) * q := by positivity
      linarith only [this]
    have hp1 : γ ^ 2 * L ^ 2 / n ≤ (1 / 4096) / n := by
      calc γ ^ 2 * L ^ 2 / n = (γ * L) ^ 2 / n := by ring
        _ ≤ (1 / 4096) / n := by gcongr
    have hp2 : (c0 + 2 * γ ^ 2 * L ^ 2 / n) * (8 + 16 * γ ^ 2 * L ^ 2) ≤ (1 / 12) / n := by
      calc _ ≤ (17 / 2048) / n * 9 := by gcongr; nlinarith only [hg2]
        _ = (17 / 2048 * 9) / n := by ring
        _ ≤ (1 / 12) / n := by gcongr; norm_num
    have hp3 : c2 * (36 * L ^ 2 * ρ / q) ≤ (36 / 200) / n := by
      calc _ = 36 * (c2 * (L ^ 2 * ρ / q)) := by ring
        _ ≤ 36 * ((1 / 200) / n) := by gcongr
        _ = (36 / 200) / n := by ring
    have hsum : (1 / 4096) / n + (1 / 12) / n + (36 / 200) / n ≤ (3 / 8) / n := by
      calc _ = (1 / 4096 + 1 / 12 + 36 / 200) / n := by ring
        _ ≤ (3 / 8) / n := by gcongr; norm_num
    linarith only [hslack, hp1, hp2, hp3, hsum]
  · have hslack : (1 - q / 8) * c2 - c2 * ((3 + ρ) / 4) =
        4 * γ ^ 2 * ρ * (20 * γ * L ^ 2 / μ + 2) / (n * q ^ 2) := by
      dsimp only [c2, q]; field_simp [hn.ne', hμ.ne', hq.ne']; ring
    have hp1 : (c0 + 2 * γ ^ 2 * L ^ 2 / n) * (4 * γ ^ 2 * ρ) ≤ 4 * γ ^ 2 * ρ / (n * q ^ 2) := by
      calc _ ≤ (17 / 2048) / n * (4 * γ ^ 2 * ρ) := by gcongr
        _ = (17 / 2048) * q ^ 2 * (4 * γ ^ 2 * ρ) / (n * q ^ 2) := by field_simp [hn.ne', hq.ne']
        _ ≤ 1 * (4 * γ ^ 2 * ρ) / (n * q ^ 2) := by gcongr; nlinarith only [hq2]
        _ = 4 * γ ^ 2 * ρ / (n * q ^ 2) := by ring
    have hp2 : (c1 + 4 * γ * L ^ 2 / (μ * n)) * (2 * γ ^ 2 * (1 + ρ) * ρ / q) ≤
        4 * γ ^ 2 * ρ * (20 * γ * L ^ 2 / μ + 1) / (n * q ^ 2) := by
      calc _ ≤ (20 * γ * L ^ 2 / μ + 1) / (n * q) * (2 * γ ^ 2 * 2 * ρ / q) := by
              gcongr; linarith only [hρ1]
        _ = 4 * γ ^ 2 * ρ * (20 * γ * L ^ 2 / μ + 1) / (n * q ^ 2) := by
              field_simp [hn.ne', hμ.ne', hq.ne']; ring
    linarith only [hslack, hp1, hp2, show 4 * γ ^ 2 * ρ / (n * q ^ 2) +
      4 * γ ^ 2 * ρ * (20 * γ * L ^ 2 / μ + 1) / (n * q ^ 2) =
      4 * γ ^ 2 * ρ * (20 * γ * L ^ 2 / μ + 2) / (n * q ^ 2) by ring]
  · have hp1 : (c0 + 2 * γ ^ 2 * L ^ 2 / n) * (8 * γ ^ 2 * L ^ 2) ≤ (1 / 1000) / n := by
      calc _ ≤ (17 / 2048) / n * (8 / 4096) := by gcongr; nlinarith only [hg2]
        _ = (17 / 2048 * (8 / 4096)) / n := by ring
        _ ≤ (1 / 1000) / n := by gcongr; norm_num
    have hp2 : (c1 + 4 * γ * L ^ 2 / (μ * n)) * (4 * γ ^ 2 * (1 + ρ) * ρ * L ^ 2 / q) ≤
        (1 / 1000) / n := by
      have hq4 : q ^ 4 ≤ q ^ 2 := by nlinarith only [hq2, sq_nonneg q]
      calc _ ≤ (20 * γ * L ^ 2 / μ + 1) / (n * q) * (4 * γ ^ 2 * 2 * ρ * L ^ 2 / q) := by
              gcongr; linarith only [hρ1]
        _ = (160 * ((γ * L) ^ 3 * (L / μ) * ρ) + 8 * ((γ * L) ^ 2 * ρ)) / (n * q ^ 2) := by
              field_simp [hn.ne', hμ.ne', hq.ne']; ring
        _ ≤ ((160 / 524288 + 8 / 20736) * q ^ 4) / (n * q ^ 2) := by
              gcongr; linarith only [hgκ', hgρ2]
        _ ≤ ((1 / 1000) * q ^ 2) / (n * q ^ 2) := by
              gcongr; nlinarith only [hq4, pow_nonneg hq.le 4]
        _ = (1 / 1000) / n := by field_simp [hn.ne', hq.ne']
    have hp3 : c2 * (32 * γ ^ 2 * L ^ 4 * ρ / q) ≤ (1 / 1000) / n := by
      calc _ = 32 * (γ * L) ^ 2 * (c2 * (L ^ 2 * ρ / q)) := by ring
        _ ≤ (32 / 4096) * ((1 / 200) / n) := by gcongr; nlinarith only [hg2]
        _ = (32 / 4096 * (1 / 200)) / n := by ring
        _ ≤ (1 / 1000) / n := by gcongr; norm_num
    have hsum : (1 / 1000) / n + (1 / 1000) / n + (1 / 1000) / n ≤ (7 / 8) * c0 := by
      calc _ = (3 / 1000 : ℝ) / n := by ring
        _ ≤ (7 / 1024 : ℝ) / n := div_le_div_of_nonneg_right (by norm_num) hn.le
        _ = (7 / 8) * c0 := by dsimp only [c0]; ring
    linarith only [hp1, hp2, hp3, hsum]
  · have hp1 : (c0 + 2 * γ ^ 2 * L ^ 2 / n) * (8 * n * γ ^ 2) ≤ (17 / 256) * γ ^ 2 := by
      calc _ ≤ (17 / 2048) / n * (8 * n * γ ^ 2) := by gcongr
        _ = (17 / 256) * γ ^ 2 := by field_simp [hn.ne']; ring
    have hp2 : c2 * (32 * n * γ ^ 2 * L ^ 2 * ρ / q) ≤ (32 / 200) * γ ^ 2 := by
      calc _ = 32 * n * γ ^ 2 * (c2 * (L ^ 2 * ρ / q)) := by ring
        _ ≤ 32 * n * γ ^ 2 * ((1 / 200) / n) := by gcongr
        _ = (32 / 200) * γ ^ 2 := by field_simp [hn.ne']
    nlinarith only [hp1, hp2, sq_nonneg γ]

/-- One-step linear contraction of the repaired DOGT Lyapunov function for any balanced consensus
matrix `W` with `spectralGapSq W < 1` and admissible step size `IsValidDOGTStepsize W μ L γ`. -/
theorem thm_dogt_step [Nonempty ι] {μ L γ : ℝ} {W : Matrix ι ι ℝ}
    {f : ι → E₁ → E₂ → ℝ} {gx : ι → E₁ → E₂ → E₁} {gy : ι → E₁ → E₂ → E₂}
    (hSC : ∀ i, IsStronglyConvexConcave μ (f i))
    (hLip : ∀ i, HasJointLipschitzGrad L (f i) (gx i) (gy i))
    (hW : W.IsBalancedConsensus) (hρ : spectralGapSq W < 1)
    {zStar : JointSpace E₁ E₂} (hzStar : avgSaddleGrad gx gy zStar = 0)
    (hstep : IsValidDOGTStepsize W μ L γ)
    (z0 : PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂) (k : ℕ) :
    dogtLyapunov W gx gy μ L γ z0 zStar (k + 1) ≤
      (1 - dogtContractionRate W μ γ) * dogtLyapunov W gx gy μ L γ z0 zStar k := by
  obtain ⟨hγ, hg, hgρ, hgκ⟩ := isValidDOGTStepsize_iff.mp hstep
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hμ : 0 < μ := (hSC i₀).pos
  have hL : 0 < L := (hLip i₀).pos
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hρ0 : 0 ≤ spectralGapSq W := spectralGapSq_nonneg W
  have hq : 0 < 1 - spectralGapSq W := sub_pos.mpr hρ
  have hγ1 : γ ≤ 1 / (4 * L) :=
    (le_div_iff₀ (show 0 < 4 * L by positivity)).mpr (by linarith only [hg])
  have hγ2 : γ * L * Real.sqrt (spectralGapSq W) ≤ (1 - spectralGapSq W) / 8 := by
    have hqsq : (1 - spectralGapSq W) ^ 2 ≤ 1 - spectralGapSq W := by nlinarith only [hρ0, hρ]
    linarith only [hgρ, hqsq, hq]
  have hα_mu : dogtContractionRate W μ γ ≤ 3 * γ * μ / 4 := min_le_left _ _
  have hα_q : dogtContractionRate W μ γ ≤ (1 - spectralGapSq W) / 8 := min_le_right _ _
  have hα_18 := dogtContractionRate_le_one_div_eight W μ γ
  have hc0_nn : 0 ≤ lyapC0 ι := (lyapC0_pos (ι := ι)).le
  have hc1_nn : 0 ≤ lyapC1 ι W μ L γ := (lyapC1_pos hρ hμ hγ).le
  have hc2_nn : 0 ≤ lyapC2 ι W μ L γ := lyapC2_nonneg hρ hμ hγ
  obtain ⟨hC, hT, hG, hD⟩ := lyap_coeff_bounds hn hμ hL hγ hρ0 hρ hg hgρ hgκ
  rw [dogtLyapunov_def, dogtLyapunov_def, dogtZPrev_succ]
  have hcomb := combine_lyap_step (a := lyapC0 ι) (b := lyapC1 ι W μ L γ) (c := lyapC2 ι W μ L γ)
    (αX := 1 - dogtContractionRate W μ γ)
    (αG := (1 - dogtContractionRate W μ γ) * lyapC0 ι)
    (αC := (1 - dogtContractionRate W μ γ) * lyapC1 ι W μ L γ)
    (αT := (1 - dogtContractionRate W μ γ) * lyapC2 ι W μ L γ) (αD := 0)
    (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
    (by positivity) (by positivity) hc2_nn
    (lem_opt_pre hSC hLip hW hzStar hγ (by linarith only [hg]) z0 k)
    (lem_z_iter_gap hLip hW hρ hγ z0 k) (lem_cons hLip hW hρ hγ z0 k)
    (lem_track hLip hW hρ hγ hγ1 hγ2 z0 k) (by linarith only [hα_mu])
    (by
      rw [lyapC0_def, lyapC1_def, lyapC2_def]
      exact hG.trans (mul_le_mul_of_nonneg_right (by linarith only [hα_18])
        (by rw [← lyapC0_def]; exact hc0_nn)))
    (by
      rw [lyapC0_def, lyapC1_def, lyapC2_def]
      exact hC.trans (mul_le_mul_of_nonneg_right (by linarith only [hα_q])
        (by rw [← lyapC1_def]; exact hc1_nn)))
    (by
      rw [lyapC0_def, lyapC1_def, lyapC2_def]
      exact hT.trans (mul_le_mul_of_nonneg_right (by linarith only [hα_q])
        (by rw [← lyapC2_def]; exact hc2_nn)))
    (by rw [lyapC0_def, lyapC2_def]; linarith only [hD])
  linarith only [hcomb]

/-- Global linear convergence of the repaired DOGT Lyapunov function for any balanced consensus
matrix `W` with `spectralGapSq W < 1`. -/
theorem thm_dogt [Nonempty ι] {μ L γ : ℝ} {W : Matrix ι ι ℝ}
    {f : ι → E₁ → E₂ → ℝ} {gx : ι → E₁ → E₂ → E₁} {gy : ι → E₁ → E₂ → E₂}
    (hSC : ∀ i, IsStronglyConvexConcave μ (f i))
    (hLip : ∀ i, HasJointLipschitzGrad L (f i) (gx i) (gy i))
    (hW : W.IsBalancedConsensus) (hρ : spectralGapSq W < 1)
    {zStar : JointSpace E₁ E₂} (hzStar : avgSaddleGrad gx gy zStar = 0)
    (hstep : IsValidDOGTStepsize W μ L γ)
    (z0 : PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂) (k : ℕ) :
    dogtLyapunov W gx gy μ L γ z0 zStar k ≤
      (1 - dogtContractionRate W μ γ) ^ k * dogtLyapunov W gx gy μ L γ z0 zStar 0 := by
  have hbase_nn : 0 ≤ 1 - dogtContractionRate W μ γ := by
    linarith only [dogtContractionRate_le_one_div_eight W μ γ]
  induction k with
  | zero => simp
  | succ k ih =>
    calc dogtLyapunov W gx gy μ L γ z0 zStar (k + 1)
        ≤ (1 - dogtContractionRate W μ γ) * dogtLyapunov W gx gy μ L γ z0 zStar k :=
          thm_dogt_step hSC hLip hW hρ hzStar hstep z0 k
      _ ≤ (1 - dogtContractionRate W μ γ) *
            ((1 - dogtContractionRate W μ γ) ^ k * dogtLyapunov W gx gy μ L γ z0 zStar 0) :=
          mul_le_mul_of_nonneg_left ih hbase_nn
      _ = (1 - dogtContractionRate W μ γ) ^ (k + 1) * dogtLyapunov W gx gy μ L γ z0 zStar 0 := by
          rw [pow_succ']; ring

/-- Linear convergence of the full stacked DOGT iterates `dogtZ W gx gy γ z0 k` to
`constVec zStar`. -/
theorem norm_dogtZ_sub_constVec_sq_le [Nonempty ι] {μ L γ : ℝ} {W : Matrix ι ι ℝ}
    {f : ι → E₁ → E₂ → ℝ} {gx : ι → E₁ → E₂ → E₁} {gy : ι → E₁ → E₂ → E₂}
    (hSC : ∀ i, IsStronglyConvexConcave μ (f i))
    (hLip : ∀ i, HasJointLipschitzGrad L (f i) (gx i) (gy i))
    (hW : W.IsBalancedConsensus) (hρ : spectralGapSq W < 1)
    {zStar : JointSpace E₁ E₂} (hzStar : avgSaddleGrad gx gy zStar = 0)
    (hstep : IsValidDOGTStepsize W μ L γ)
    (z0 : PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂) (k : ℕ) :
    ‖dogtZ W gx gy γ z0 k - constVec zStar‖ ^ 2 ≤
      4 * (Fintype.card ι : ℝ) * (1 - dogtContractionRate W μ γ) ^ k *
        dogtLyapunov W gx gy μ L γ z0 zStar 0 := by
  obtain ⟨hγ, hγL, -, -⟩ := isValidDOGTStepsize_iff.mp hstep
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hμ : 0 < μ := (hSC i₀).pos
  calc ‖dogtZ W gx gy γ z0 k - constVec zStar‖ ^ 2
      ≤ 4 * (Fintype.card ι : ℝ) * dogtLyapunov W gx gy μ L γ z0 zStar k :=
        norm_dogtZ_sub_constVec_sq_le_dogtLyapunov hLip hρ hμ hγ hγL z0 zStar k
    _ ≤ 4 * (Fintype.card ι : ℝ) *
          ((1 - dogtContractionRate W μ γ) ^ k * dogtLyapunov W gx gy μ L γ z0 zStar 0) :=
        mul_le_mul_of_nonneg_left (thm_dogt hSC hLip hW hρ hzStar hstep z0 k) (by positivity)
    _ = 4 * (Fintype.card ι : ℝ) * (1 - dogtContractionRate W μ γ) ^ k *
          dogtLyapunov W gx gy μ L γ z0 zStar 0 := by ring

/-- Specialization of `thm_dogt` to doubly stochastic mixing matrices satisfying
`HasConsensusGap W`. -/
theorem thm_dogt_of_hasConsensusGap [Nonempty ι] {μ L γ : ℝ} {W : Matrix ι ι ℝ}
    {f : ι → E₁ → E₂ → ℝ} {gx : ι → E₁ → E₂ → E₁} {gy : ι → E₁ → E₂ → E₂}
    (hSC : ∀ i, IsStronglyConvexConcave μ (f i))
    (hLip : ∀ i, HasJointLipschitzGrad L (f i) (gx i) (gy i))
    (hW : HasConsensusGap W)
    {zStar : JointSpace E₁ E₂} (hzStar : avgSaddleGrad gx gy zStar = 0)
    (hstep : IsValidDOGTStepsize W μ L γ)
    (z0 : PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂) (k : ℕ) :
    dogtLyapunov W gx gy μ L γ z0 zStar k ≤
      (1 - dogtContractionRate W μ γ) ^ k * dogtLyapunov W gx gy μ L γ z0 zStar 0 :=
  thm_dogt hSC hLip hW.isBalancedConsensus hW.spectralGapSq_lt_one hzStar hstep z0 k

end LyapunovContraction

/-! ### 4. Repaired Iteration Complexity -/

section IterationComplexity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Reciprocal bound on the DOGT contraction rate separating the optimization and network terms. -/
theorem one_div_dogtContractionRate_le {W : Matrix ι ι ℝ} {μ γ : ℝ}
    (hρ : spectralGapSq W < 1) (hμ : 0 < μ) (hγ : 0 < γ) :
    1 / dogtContractionRate W μ γ ≤ 4 / (3 * γ * μ) + 8 / (1 - spectralGapSq W) := by
  have hq : 0 < 1 - spectralGapSq W := sub_pos.mpr hρ
  rw [dogtContractionRate_def]
  rcases le_total (3 * γ * μ / 4) ((1 - spectralGapSq W) / 8) with hle | hle
  · rw [min_eq_left hle]
    have h1 : 1 / (3 * γ * μ / 4) = 4 / (3 * γ * μ) := by field_simp [hγ.ne', hμ.ne']
    linarith only [h1, show 0 ≤ 8 / (1 - spectralGapSq W) by positivity]
  · rw [min_eq_right hle]
    have h1 : 1 / ((1 - spectralGapSq W) / 8) = 8 / (1 - spectralGapSq W) := by field_simp [hq.ne']
    linarith only [h1, show 0 ≤ 4 / (3 * γ * μ) by positivity]

/-- Explicit maximal admissible DOGT step size achieving `IsValidDOGTStepsize W μ L γ` for any
balanced consensus matrix with `spectralGapSq W < 1`, handling `spectralGapSq W = 0` without
zero division. -/
@[expose] noncomputable def dogtMaxStepsize (W : Matrix ι ι ℝ) (μ L : ℝ) : ℝ :=
  if spectralGapSq W = 0 then
    1 / (64 * L)
  else
    min (1 / (64 * L))
      (min ((1 - spectralGapSq W) ^ 2 / (144 * L * Real.sqrt (spectralGapSq W)))
        ((1 - spectralGapSq W) ^ ((4 : ℝ) / 3) /
          (81 * L * (L / μ) ^ ((1 : ℝ) / 3) * (spectralGapSq W) ^ ((1 : ℝ) / 3))))

/-- Definitional expansion of `dogtMaxStepsize`. -/
theorem dogtMaxStepsize_def (W : Matrix ι ι ℝ) (μ L : ℝ) :
    dogtMaxStepsize W μ L =
      if spectralGapSq W = 0 then
        1 / (64 * L)
      else
        min (1 / (64 * L))
          (min ((1 - spectralGapSq W) ^ 2 / (144 * L * Real.sqrt (spectralGapSq W)))
            ((1 - spectralGapSq W) ^ ((4 : ℝ) / 3) /
              (81 * L * (L / μ) ^ ((1 : ℝ) / 3) * (spectralGapSq W) ^ ((1 : ℝ) / 3)))) := rfl

/-- Strict positivity of `dogtMaxStepsize` under `spectralGapSq W < 1`, `μ > 0`, and `L > 0`. -/
theorem dogtMaxStepsize_pos {W : Matrix ι ι ℝ} {μ L : ℝ}
    (hρ : spectralGapSq W < 1) (hμ : 0 < μ) (hL : 0 < L) : 0 < dogtMaxStepsize W μ L := by
  rw [dogtMaxStepsize_def]; split_ifs with h0
  · positivity
  · have hρ_pos : 0 < spectralGapSq W := lt_of_le_of_ne (spectralGapSq_nonneg W) (Ne.symm h0)
    have hq : 0 < 1 - spectralGapSq W := sub_pos.mpr hρ
    refine lt_min (by positivity) (lt_min ?_ ?_)
    · have := Real.sqrt_pos.mpr hρ_pos; positivity
    · have := Real.rpow_pos_of_pos hq ((4 : ℝ) / 3)
      have := Real.rpow_pos_of_pos (div_pos hL hμ) ((1 : ℝ) / 3)
      have := Real.rpow_pos_of_pos hρ_pos ((1 : ℝ) / 3)
      positivity

/-- The explicit maximal step size `dogtMaxStepsize W μ L` satisfies `IsValidDOGTStepsize`. -/
theorem isValidDOGTStepsize_dogtMaxStepsize {W : Matrix ι ι ℝ} {μ L : ℝ}
    (hρ : spectralGapSq W < 1) (hμ : 0 < μ) (hL : 0 < L) :
    IsValidDOGTStepsize W μ L (dogtMaxStepsize W μ L) := by
  have hpos := dogtMaxStepsize_pos hρ hμ hL
  have hq : 0 < 1 - spectralGapSq W := sub_pos.mpr hρ
  rw [isValidDOGTStepsize_iff, dogtMaxStepsize_def]; split_ifs with h0
  · refine ⟨by positivity, ?_, ?_, ?_⟩
    · have : 1 / (64 * L) * L = 1 / 64 := by field_simp [hL.ne']
      linarith only [this]
    · rw [h0, Real.sqrt_zero, mul_zero]; positivity
    · rw [h0, mul_zero]; positivity
  · have hρ_pos : 0 < spectralGapSq W := lt_of_le_of_ne (spectralGapSq_nonneg W) (Ne.symm h0)
    set γ1 := 1 / (64 * L)
    set γ2 := (1 - spectralGapSq W) ^ 2 / (144 * L * Real.sqrt (spectralGapSq W))
    set γ3 := (1 - spectralGapSq W) ^ ((4 : ℝ) / 3) /
      (81 * L * (L / μ) ^ ((1 : ℝ) / 3) * (spectralGapSq W) ^ ((1 : ℝ) / 3))
    set γ := min γ1 (min γ2 γ3)
    have hγ_pos : 0 < γ := by
      rw [dogtMaxStepsize_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (h0 h))] at hpos; exact hpos
    refine ⟨hγ_pos, ?_, ?_, ?_⟩
    · calc γ * L ≤ γ1 * L := by gcongr; exact min_le_left _ _
        _ = 1 / 64 := by dsimp only [γ1]; field_simp [hL.ne']
    · have hsq := Real.sqrt_pos.mpr hρ_pos
      calc γ * L * Real.sqrt (spectralGapSq W) ≤ γ2 * L * Real.sqrt (spectralGapSq W) := by
            gcongr; exact (min_le_right _ _).trans (min_le_left _ _)
        _ = (1 - spectralGapSq W) ^ 2 / 144 := by dsimp only [γ2]; field_simp [hL.ne', hsq.ne']
    · have hκ_pos : 0 < L / μ := div_pos hL hμ
      have h13_q : ((1 - spectralGapSq W) ^ ((4 : ℝ) / 3)) ^ 3 = (1 - spectralGapSq W) ^ 4 := by
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hq.le]; norm_num
      have h13_κ : ((L / μ) ^ ((1 : ℝ) / 3)) ^ 3 = L / μ := by
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hκ_pos.le]; norm_num
      have h13_ρ : ((spectralGapSq W) ^ ((1 : ℝ) / 3)) ^ 3 = spectralGapSq W := by
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hρ_pos.le]; norm_num
      have hγ3L : (γ3 * L) ^ 3 =
          (1 - spectralGapSq W) ^ 4 / (531441 * (L / μ) * spectralGapSq W) := by
        have h1 : γ3 * L = (1 - spectralGapSq W) ^ ((4 : ℝ) / 3) /
            (81 * (L / μ) ^ ((1 : ℝ) / 3) * (spectralGapSq W) ^ ((1 : ℝ) / 3)) := by
          dsimp only [γ3]; field_simp [hL.ne']
        rw [h1, div_pow, mul_pow, mul_pow, h13_q, h13_κ, h13_ρ]; norm_num
      calc (γ * L) ^ 3 * (L / μ) * spectralGapSq W
          ≤ (γ3 * L) ^ 3 * (L / μ) * spectralGapSq W := by
            gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
        _ = (1 - spectralGapSq W) ^ 4 / 531441 := by
            rw [hγ3L]; field_simp [hκ_pos.ne', hρ_pos.ne']
        _ ≤ (1 - spectralGapSq W) ^ 4 / 524288 := by gcongr; norm_num

/-- Explicit reciprocal contraction-rate upper bound for `dogtMaxStepsize W μ L`, showing the
repaired `κ`, `κ √ρ / (1 - ρ)²`, `κ^(4/3) ρ^(1/3) / (1 - ρ)^(4/3)`, and `1 / (1 - ρ)` terms. -/
theorem one_div_dogtContractionRate_dogtMaxStepsize_le {W : Matrix ι ι ℝ} {μ L : ℝ}
    (hρ : spectralGapSq W < 1) (hμ : 0 < μ) (hL : 0 < L) :
    1 / dogtContractionRate W μ (dogtMaxStepsize W μ L) ≤
      256 / 3 * (L / μ) +
        192 * (L / μ) * Real.sqrt (spectralGapSq W) / (1 - spectralGapSq W) ^ 2 +
        108 * (L / μ) ^ ((4 : ℝ) / 3) * (spectralGapSq W) ^ ((1 : ℝ) / 3) /
          (1 - spectralGapSq W) ^ ((4 : ℝ) / 3) +
        8 / (1 - spectralGapSq W) := by
  have hbase := one_div_dogtContractionRate_le hρ hμ (dogtMaxStepsize_pos hρ hμ hL)
  have hq : 0 < 1 - spectralGapSq W := sub_pos.mpr hρ
  have hκ_pos : 0 < L / μ := div_pos hL hμ
  have hstep : 4 / (3 * dogtMaxStepsize W μ L * μ) ≤
      256 / 3 * (L / μ) +
        192 * (L / μ) * Real.sqrt (spectralGapSq W) / (1 - spectralGapSq W) ^ 2 +
        108 * (L / μ) ^ ((4 : ℝ) / 3) * (spectralGapSq W) ^ ((1 : ℝ) / 3) /
          (1 - spectralGapSq W) ^ ((4 : ℝ) / 3) := by
    rw [dogtMaxStepsize_def]; split_ifs with h0
    · have h1 : 4 / (3 * (1 / (64 * L)) * μ) = 256 / 3 * (L / μ) := by
        field_simp [hL.ne', hμ.ne']; ring
      rw [h1, h0, Real.sqrt_zero, Real.zero_rpow (by norm_num : ((1 : ℝ) / 3) ≠ 0)]; simp
    · have hρ_pos : 0 < spectralGapSq W := lt_of_le_of_ne (spectralGapSq_nonneg W) (Ne.symm h0)
      have hsq_pos := Real.sqrt_pos.mpr hρ_pos
      have hq43 := Real.rpow_pos_of_pos hq ((4 : ℝ) / 3)
      have hκ13 := Real.rpow_pos_of_pos hκ_pos ((1 : ℝ) / 3)
      have hρ13 := Real.rpow_pos_of_pos hρ_pos ((1 : ℝ) / 3)
      set γ1 := 1 / (64 * L)
      set γ2 := (1 - spectralGapSq W) ^ 2 / (144 * L * Real.sqrt (spectralGapSq W))
      set γ3 := (1 - spectralGapSq W) ^ ((4 : ℝ) / 3) /
        (81 * L * (L / μ) ^ ((1 : ℝ) / 3) * (spectralGapSq W) ^ ((1 : ℝ) / 3))
      have hinv1 : 4 / (3 * γ1 * μ) = 256 / 3 * (L / μ) := by
        dsimp only [γ1]; field_simp [hL.ne', hμ.ne']; ring
      have hinv2 : 4 / (3 * γ2 * μ) =
          192 * (L / μ) * Real.sqrt (spectralGapSq W) / (1 - spectralGapSq W) ^ 2 := by
        dsimp only [γ2]; field_simp [hL.ne', hμ.ne', hq.ne', hsq_pos.ne']; ring
      have hinv3 : 4 / (3 * γ3 * μ) =
          108 * (L / μ) ^ ((4 : ℝ) / 3) * (spectralGapSq W) ^ ((1 : ℝ) / 3) /
            (1 - spectralGapSq W) ^ ((4 : ℝ) / 3) := by
        have hκ43 : (L / μ) ^ ((4 : ℝ) / 3) = (L / μ) * (L / μ) ^ ((1 : ℝ) / 3) := by
          conv_lhs => rw [show ((4 : ℝ) / 3) = 1 + (1 : ℝ) / 3 by norm_num]
          rw [Real.rpow_add hκ_pos, Real.rpow_one]
        dsimp only [γ3]; rw [hκ43]
        field_simp [hL.ne', hμ.ne', hq43.ne', hκ13.ne', hρ13.ne']; ring
      have hnn1 : 0 ≤ 256 / 3 * (L / μ) := by positivity
      have hnn2 : 0 ≤ 192 * (L / μ) * Real.sqrt (spectralGapSq W) /
          (1 - spectralGapSq W) ^ 2 := by positivity
      have hnn3 : 0 ≤ 108 * (L / μ) ^ ((4 : ℝ) / 3) * (spectralGapSq W) ^ ((1 : ℝ) / 3) /
          (1 - spectralGapSq W) ^ ((4 : ℝ) / 3) := by positivity
      rcases le_total γ1 (min γ2 γ3) with h1 | h1
      · rw [min_eq_left h1]; linarith only [hinv1, hnn2, hnn3]
      · rw [min_eq_right h1]
        rcases le_total γ2 γ3 with h2 | h2
        · rw [min_eq_left h2]; linarith only [hinv2, hnn1, hnn3]
        · rw [min_eq_right h2]; linarith only [hinv3, hnn1, hnn2]
  linarith only [hbase, hstep]

variable {E₁ E₂ : Type*}
variable [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
variable [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- General iteration-complexity bound for DOGT: reaching Lyapunov suboptimality `ε > 0` requires
at most `log (Ψ₀ / ε) / dogtContractionRate W μ γ` iterations. -/
theorem rem_iter_complexity_dogt [Nonempty ι] {μ L γ ε : ℝ} {W : Matrix ι ι ℝ}
    {f : ι → E₁ → E₂ → ℝ} {gx : ι → E₁ → E₂ → E₁} {gy : ι → E₁ → E₂ → E₂}
    (hSC : ∀ i, IsStronglyConvexConcave μ (f i))
    (hLip : ∀ i, HasJointLipschitzGrad L (f i) (gx i) (gy i))
    (hW : W.IsBalancedConsensus) (hρ : spectralGapSq W < 1)
    {zStar : JointSpace E₁ E₂} (hzStar : avgSaddleGrad gx gy zStar = 0)
    (hstep : IsValidDOGTStepsize W μ L γ) (hε : 0 < ε)
    (z0 : PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂) (k : ℕ)
    (hk : Real.log (dogtLyapunov W gx gy μ L γ z0 zStar 0 / ε) /
        dogtContractionRate W μ γ ≤ (k : ℝ)) :
    dogtLyapunov W gx gy μ L γ z0 zStar k ≤ ε := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hμ : 0 < μ := (hSC i₀).pos
  have hγ : 0 < γ := (isValidDOGTStepsize_iff.mp hstep).1
  have hΨ0_nn := dogtLyapunov_nonneg (gx := gx) (gy := gy) (L := L) hρ hμ hγ z0 zStar 0
  have hα_pos := dogtContractionRate_pos hρ hμ hγ
  have h1α_nn : 0 ≤ 1 - dogtContractionRate W μ γ := by
    linarith only [dogtContractionRate_le_one_div_eight W μ γ]
  have hlin := thm_dogt hSC hLip hW hρ hzStar hstep z0 k
  rcases eq_or_lt_of_le hΨ0_nn with hΨ0_zero | hΨ0_pos
  · rw [← hΨ0_zero, mul_zero] at hlin; linarith only [hlin, hε]
  · have hlog_le : Real.log (dogtLyapunov W gx gy μ L γ z0 zStar 0 / ε) ≤
        dogtContractionRate W μ γ * (k : ℝ) := (div_le_iff₀' hα_pos).mp hk
    have hexp_le : (1 - dogtContractionRate W μ γ) ^ k ≤
        ε / dogtLyapunov W gx gy μ L γ z0 zStar 0 := by
      have h1 : 1 - dogtContractionRate W μ γ ≤ Real.exp (-dogtContractionRate W μ γ) := by
        simpa only [neg_add_eq_sub] using Real.add_one_le_exp (-dogtContractionRate W μ γ)
      calc (1 - dogtContractionRate W μ γ) ^ k
          ≤ (Real.exp (-dogtContractionRate W μ γ)) ^ k := pow_le_pow_left₀ h1α_nn h1 k
        _ = Real.exp (-(dogtContractionRate W μ γ * (k : ℝ))) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-Real.log (dogtLyapunov W gx gy μ L γ z0 zStar 0 / ε)) :=
            Real.exp_le_exp.mpr (by linarith only [hlog_le])
        _ = ε / dogtLyapunov W gx gy μ L γ z0 zStar 0 := by
            rw [Real.exp_neg, Real.exp_log (div_pos hΨ0_pos hε), inv_div]
    calc dogtLyapunov W gx gy μ L γ z0 zStar k
        ≤ (1 - dogtContractionRate W μ γ) ^ k * dogtLyapunov W gx gy μ L γ z0 zStar 0 := hlin
      _ ≤ (ε / dogtLyapunov W gx gy μ L γ z0 zStar 0) * dogtLyapunov W gx gy μ L γ z0 zStar 0 :=
          mul_le_mul_of_nonneg_right hexp_le hΨ0_pos.le
      _ = ε := div_mul_cancel₀ ε hΨ0_pos.ne'

/-- Explicit repaired iteration-complexity bound for DOGT at the maximal admissible step size
`dogtMaxStepsize W μ L`. -/
theorem rem_iter_complexity_dogt_explicit [Nonempty ι] {μ L ε : ℝ} {W : Matrix ι ι ℝ}
    {f : ι → E₁ → E₂ → ℝ} {gx : ι → E₁ → E₂ → E₁} {gy : ι → E₁ → E₂ → E₂}
    (hSC : ∀ i, IsStronglyConvexConcave μ (f i))
    (hLip : ∀ i, HasJointLipschitzGrad L (f i) (gx i) (gy i))
    (hW : W.IsBalancedConsensus) (hρ : spectralGapSq W < 1)
    {zStar : JointSpace E₁ E₂} (hzStar : avgSaddleGrad gx gy zStar = 0)
    (hε : 0 < ε) (z0 : PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂) (k : ℕ)
    (hk : (256 / 3 * (L / μ) +
        192 * (L / μ) * Real.sqrt (spectralGapSq W) / (1 - spectralGapSq W) ^ 2 +
        108 * (L / μ) ^ ((4 : ℝ) / 3) * (spectralGapSq W) ^ ((1 : ℝ) / 3) /
          (1 - spectralGapSq W) ^ ((4 : ℝ) / 3) +
        8 / (1 - spectralGapSq W)) *
        Real.log (dogtLyapunov W gx gy μ L (dogtMaxStepsize W μ L) z0 zStar 0 / ε) ≤ (k : ℝ)) :
    dogtLyapunov W gx gy μ L (dogtMaxStepsize W μ L) z0 zStar k ≤ ε := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hμ : 0 < μ := (hSC i₀).pos
  have hL : 0 < L := (hLip i₀).pos
  have hstep := isValidDOGTStepsize_dogtMaxStepsize hρ hμ hL
  have hα_pos := dogtContractionRate_pos hρ hμ (dogtMaxStepsize_pos hρ hμ hL)
  refine rem_iter_complexity_dogt hSC hLip hW hρ hzStar hstep hε z0 k ?_
  by_cases hlog : 0 ≤ Real.log (dogtLyapunov W gx gy μ L (dogtMaxStepsize W μ L) z0 zStar 0 / ε)
  · calc Real.log (dogtLyapunov W gx gy μ L (dogtMaxStepsize W μ L) z0 zStar 0 / ε) /
            dogtContractionRate W μ (dogtMaxStepsize W μ L)
        = (1 / dogtContractionRate W μ (dogtMaxStepsize W μ L)) *
            Real.log (dogtLyapunov W gx gy μ L (dogtMaxStepsize W μ L) z0 zStar 0 / ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
            (one_div_dogtContractionRate_dogtMaxStepsize_le hρ hμ hL) hlog
      _ ≤ (k : ℝ) := hk
  · exact (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hlog) hα_pos.le).trans (Nat.cast_nonneg k)

end IterationComplexity

end Papers.arxiv_2508_21431

end
