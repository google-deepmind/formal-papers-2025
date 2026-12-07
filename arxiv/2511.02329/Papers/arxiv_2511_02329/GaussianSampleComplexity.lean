module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaohan Li, Yunpeng Shi, Gilad Lerman,
   "Cycle-Sync: Robust Global Camera Pose Estimation through Enhanced Cycle-Consistent
   Synchronization", arXiv:2511.02329 (v1), https://arxiv.org/abs/2511.02329. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02329.GaussianPairMeasure

import Papers.arxiv_2511_02329.ExactRecovery
import Papers.arxiv_2511_02329.PoseAndObjective
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Gaussian Erdős–Rényi Sample Complexity Without Assumed Clean-Wedge Separation

This module completes the Appendix Section B sample-complexity proof of `arXiv:2511.02329v1`
(`main.tex:631–735`) on un-truncated common-neighbor sets `N_{ij}/G_{ij}` without assuming
$\mu \ge c_\mu / \sqrt{\log n}$ as an exogenous hypothesis. On the joint probability space
`gaussianErMeasure n p q` of i.i.d. standard 3D Gaussian camera locations
$\mathbf{t}_i^* \sim \mathcal{N}(0, I_3)$ and the Erdős–Rényi + independent edge-corruption model
`erMeasure n p q`:

1. `gaussian_er_minCleanWedgeRatio_ge`: combines camera-norm tails, zero collision probability,
   clean-triangle lower tails, and the $\epsilon$-net union bound (`GaussianPairMeasure.lean`)
   with the four-case geometric analysis of `eq:c-well` (`GaussianComplexity.lean`) to prove
   `minCleanWedgeRatio ≥ (1 / 300000) / Real.sqrt (Real.log n)` with high probability.
2. `gaussian_er_taab_exact_recovery_sample_complexity`: combines `gaussian_er_minCleanWedgeRatio_ge`
   with `taab_erdos_renyi_sample_complexity` to establish the Appendix B threshold conditions
   $\mu \ge c_\mu / \sqrt{\log n}$ and $\lambda < \text{recoveryThreshold}(C_\alpha, \mu)$
   (`eq:lambda_mu`) directly from Gaussian camera locations and Erdős–Rényi sampling alone (note
   that Appendix B does not analyze T-AAB's truncated `wellShapedNeighborsFinset`, while the
   un-truncated angle condition of `exact_location_recovery_taab` fails w.h.p. for i.i.d. Gaussian
   camera locations).
3. `gaussian_er_complexity_nonvacuity_witness`: explicit joint witness proving that all hypotheses
   of `gaussian_er_taab_exact_recovery_sample_complexity` are simultaneously satisfiable with a
   strictly positive high-probability guarantee.
-/

public section

namespace Papers.arxiv_2511_02329

open MeasureTheory ProbabilityTheory Real
open scoped InnerProductSpace

/-! ### 1. Four-Case Geometric Lower Bound from Net Witnesses -/

private lemma cleanWedge_lower_bound_of_witnesses {n : ℕ} (hn : 4 ≤ n)
    {tStar : Fin n → EuclideanSpace ℝ (Fin 3)} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {Eg : Finset (Sym2 (Fin n))} {γ : Fin n → Fin n → EuclideanSpace ℝ (Fin 3)}
    (htStar_inj : ∀ u v : Fin n, u ≠ v → tStar u ≠ tStar v)
    (hnorm_le : ∀ u : Fin n, ‖tStar u‖ ≤ 6 * Real.sqrt (Real.log (n : ℝ)))
    {i j : Fin n} (hij : i ≠ j)
    (hγ_norm : ‖γ i j‖ = 1) (hγ_bad : γ i j ≠ groundTruthDir tStar i j)
    (hγ_good : ∀ u v, s(u, v) ∈ Eg → γ u v = groundTruthDir tStar u v)
    (hK_ne : (goodCommonNeighborsFinset G Eg i j).Nonempty)
    (hnet : ∀ ℓ : Fin (Nat.ceil (8 * Real.pi * (6 * Real.sqrt (Real.log (n : ℝ)) + 4))),
      ((goodCommonNeighborsFinset G Eg i j).card : ℝ) / 4 <
        (((goodCommonNeighborsFinset G Eg i j).filter fun k ↦
          let b := pairOrthoBasis (tStar i) (tStar j)
          let φ : ℝ := 2 * Real.pi * (ℓ : ℝ) /
            ((Nat.ceil (8 * Real.pi * (6 * Real.sqrt (Real.log (n : ℝ)) + 4)) : ℕ) : ℝ)
          Real.sqrt (⟪tStar k, b 1⟫_ℝ ^ 2 + ⟪tStar k, b 2⟫_ℝ ^ 2) ≤ 4 ∧
          1 / 4 ≤ |⟪tStar k - tStar i, Real.sin φ • b 1 - Real.cos φ • b 2⟫_ℝ|).card : ℝ)) :
    (1 / 300000 : ℝ) / Real.sqrt (Real.log (n : ℝ)) ≤
      (∑ k ∈ goodCommonNeighborsFinset G Eg i j, aabEdgeInconsistency γ i j k) /
        (((goodCommonNeighborsFinset G Eg i j).card : ℝ) *
          angularCorruption (γ i j) (groundTruthDir tStar i j)) := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
  have h1_lt_log : 1 < Real.log (n : ℝ) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn3
  have hS_gt1 : 1 < Real.sqrt (Real.log (n : ℝ)) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one h1_lt_log
  set S : ℝ := Real.sqrt (Real.log (n : ℝ))
  set R : ℝ := 6 * S
  have hS_pos : 0 < S := zero_lt_one.trans hS_gt1
  have hR_ge6 : 6 ≤ R := by dsimp [R]; linarith only [hS_gt1]
  have hR_pos : 0 < R := by linarith only [hR_ge6]
  let N : ℕ := Nat.ceil (8 * Real.pi * (R + 4))
  have hN_ge1 : 1 ≤ N := Nat.ceil_pos.mpr (by positivity)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_ge1
  have hpiN_le : Real.pi / (N : ℝ) ≤ 1 / (8 * (R + 4)) := by
    have hceil : 8 * Real.pi * (R + 4) ≤ (N : ℝ) := Nat.le_ceil _
    rw [div_le_div_iff₀ hN_pos (by positivity), one_mul]
    linarith only [hceil]
  let b := pairOrthoBasis (tStar i) (tStar j)
  have hij_t : tStar i ≠ tStar j := htStar_inj i j hij
  have hb0 : b 0 = groundTruthDir tStar i j := by
    rw [groundTruthDir_def]; exact pairOrthoBasis_first hij_t
  have h0_norm : ‖b 0‖ = 1 := b.orthonormal.1 0
  have h1_norm : ‖b 1‖ = 1 := b.orthonormal.1 1
  have h2_norm : ‖b 2‖ = 1 := b.orthonormal.1 2
  have h01 : ⟪b 0, b 1⟫_ℝ = 0 := b.orthonormal.2 (by decide)
  have h02 : ⟪b 0, b 2⟫_ℝ = 0 := b.orthonormal.2 (by decide)
  have h12 : ⟪b 1, b 2⟫_ℝ = 0 := b.orthonormal.2 (by decide)
  let c₀ : ℝ := ⟪γ i j, b 0⟫_ℝ
  let c₁ : ℝ := ⟪γ i j, b 1⟫_ℝ
  let c₂ : ℝ := ⟪γ i j, b 2⟫_ℝ
  let s₁ : ℝ := Real.sqrt (c₁ ^ 2 + c₂ ^ 2)
  have hnorm_decomp : c₀ ^ 2 + (c₁ ^ 2 + c₂ ^ 2) = 1 := by
    have hsum := b.sum_inner_mul_inner (γ i j) (γ i j)
    rw [real_inner_self_eq_norm_sq, hγ_norm, one_pow, Fin.sum_univ_three] at hsum
    simp only [real_inner_comm (γ i j)] at *
    dsimp [c₀, c₁, c₂]; linarith only [hsum]
  have hs1_sq : s₁ ^ 2 = c₁ ^ 2 + c₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hs1_nn : 0 ≤ s₁ := Real.sqrt_nonneg _
  have hs1_eq_proj : s₁ = ‖γ i j - c₀ • b 0‖ := by
    have hdecomp : γ i j - c₀ • b 0 = c₁ • b 1 + c₂ • b 2 := by
      have hrepr := (b.sum_repr' (γ i j)).symm
      rw [Fin.sum_univ_three, real_inner_comm (γ i j) (b 0), real_inner_comm (γ i j) (b 1),
        real_inner_comm (γ i j) (b 2)] at hrepr
      dsimp [c₀, c₁, c₂]; conv_lhs => arg 1; rw [hrepr]
      abel
    have hsq : ‖γ i j - c₀ • b 0‖ ^ 2 = c₁ ^ 2 + c₂ ^ 2 := by
      rw [hdecomp, norm_add_sq_real]
      simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real, h12, mul_zero,
        norm_smul, h1_norm, h2_norm, mul_one, Real.norm_eq_abs, sq_abs]
      ring
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  let sStar : ℝ := angularCorruption (γ i j) (b 0)
  have hsStar_eq : angularCorruption (γ i j) (groundTruthDir tStar i j) = sStar := by
    rw [← hb0]
  rw [hsStar_eq]
  have hsStar_pos : 0 < sStar := by
    dsimp [sStar]
    rw [angularCorruption_def]
    have hne : γ i j ≠ b 0 := by rwa [hb0]
    have hnz : InnerProductGeometry.angle (γ i j) (b 0) ≠ 0 := by
      intro h0
      apply hne
      have hcos := InnerProductGeometry.cos_angle (γ i j) (b 0)
      rw [h0, Real.cos_zero, hγ_norm, h0_norm, mul_one, div_one] at hcos
      have hsub0 : ‖γ i j - b 0‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hγ_norm, h0_norm, ← hcos]; norm_num
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub0))
    have hnn := InnerProductGeometry.angle_nonneg (γ i j) (b 0)
    exact div_pos (lt_of_le_of_ne hnn (Ne.symm hnz)) Real.pi_pos
  have hsStar_le1 : sStar ≤ 1 := by
    dsimp [sStar]; rw [angularCorruption_def]
    exact (div_le_one Real.pi_pos).mpr (InnerProductGeometry.angle_le_pi _ _)
  let A : ℝ := Real.sqrt (⟪tStar i, b 1⟫_ℝ ^ 2 + ⟪tStar i, b 2⟫_ℝ ^ 2)
  have hA_nn : 0 ≤ A := Real.sqrt_nonneg _
  have hA_le_R : A ≤ R := by
    have hsq_le : ⟪tStar i, b 1⟫_ℝ ^ 2 + ⟪tStar i, b 2⟫_ℝ ^ 2 ≤ ‖tStar i‖ ^ 2 := by
      have hnorm := b.sum_inner_mul_inner (tStar i) (tStar i)
      rw [real_inner_self_eq_norm_sq, Fin.sum_univ_three] at hnorm
      have h0' : ⟪tStar i, b 0⟫_ℝ = ⟪b 0, tStar i⟫_ℝ := real_inner_comm _ _
      have h1' : ⟪tStar i, b 1⟫_ℝ = ⟪b 1, tStar i⟫_ℝ := real_inner_comm _ _
      have h2' : ⟪tStar i, b 2⟫_ℝ = ⟪b 2, tStar i⟫_ℝ := real_inner_comm _ _
      rw [h0', h1', h2'] at hnorm
      rw [h1', h2']
      nlinarith only [hnorm, sq_nonneg ⟪b 0, tStar i⟫_ℝ]
    calc A ≤ ‖tStar i‖ := by
          rw [← Real.sqrt_sq (norm_nonneg (tStar i))]
          exact Real.sqrt_le_sqrt hsq_le
      _ ≤ R := hnorm_le i
  let K := goodCommonNeighborsFinset G Eg i j
  have hclean_dir : ∀ k ∈ K,
      aabEdgeInconsistency γ i j k = aabInconsistency (γ i j)
        (groundTruthDir tStar j k) (groundTruthDir tStar k i) := by
    intro k hk
    have hm := (mem_goodCommonNeighborsFinset G Eg i j k).mp hk
    rw [aabEdgeInconsistency_def, hγ_good j k hm.2.2.2, hγ_good k i (by
      rw [Sym2.eq_swap]; exact hm.2.2.1)]
  have hsum_ge_of_witness : ∀ (ℓ : Fin N) (c_row : ℝ), 0 ≤ c_row →
      (∀ k ∈ K,
        let φ : ℝ := 2 * Real.pi * (ℓ : ℝ) / (N : ℝ)
        Real.sqrt (⟪tStar k, b 1⟫_ℝ ^ 2 + ⟪tStar k, b 2⟫_ℝ ^ 2) ≤ 4 →
        1 / 4 ≤ |⟪tStar k - tStar i, Real.sin φ • b 1 - Real.cos φ • b 2⟫_ℝ| →
        c_row * sStar ≤ aabEdgeInconsistency γ i j k) →
      (c_row / 4) ≤
        (∑ k ∈ K, aabEdgeInconsistency γ i j k) / ((K.card : ℝ) * sStar) := by
    intro ℓ c_row hc_nn hk_bd
    let W := K.filter fun k ↦
      let φ : ℝ := 2 * Real.pi * (ℓ : ℝ) / (N : ℝ)
      Real.sqrt (⟪tStar k, b 1⟫_ℝ ^ 2 + ⟪tStar k, b 2⟫_ℝ ^ 2) ≤ 4 ∧
      1 / 4 ≤ |⟪tStar k - tStar i, Real.sin φ • b 1 - Real.cos φ • b 2⟫_ℝ|
    have hW_sub : W ⊆ K := Finset.filter_subset _ _
    have hW_card : (K.card : ℝ) / 4 ≤ (W.card : ℝ) := (hnet ℓ).le
    have hsum1 : ∑ k ∈ W, aabEdgeInconsistency γ i j k ≤
        ∑ k ∈ K, aabEdgeInconsistency γ i j k :=
      Finset.sum_le_sum_of_subset_of_nonneg hW_sub fun k _ _ ↦ aabEdgeInconsistency_nonneg γ i j k
    have hsum2 : (W.card : ℝ) * (c_row * sStar) ≤ ∑ k ∈ W, aabEdgeInconsistency γ i j k := by
      calc (W.card : ℝ) * (c_row * sStar)
          = ∑ _k ∈ W, (c_row * sStar) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ W, aabEdgeInconsistency γ i j k := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hf := Finset.mem_filter.mp hk
            exact hk_bd k hf.1 hf.2.1 hf.2.2
    have hsum3 : ((K.card : ℝ) / 4) * (c_row * sStar) ≤
        ∑ k ∈ K, aabEdgeInconsistency γ i j k := by
      have hmul := mul_le_mul_of_nonneg_right hW_card (mul_nonneg hc_nn hsStar_pos.le)
      exact (hmul.trans hsum2).trans hsum1
    have hK_pos : (0 : ℝ) < (K.card : ℝ) := by exact_mod_cast hK_ne.card_pos
    have hden_pos : 0 < (K.card : ℝ) * sStar := mul_pos hK_pos hsStar_pos
    rw [le_div_iff₀ hden_pos]
    calc (c_row / 4) * ((K.card : ℝ) * sStar)
        = ((K.card : ℝ) / 4) * (c_row * sStar) := by ring
      _ ≤ ∑ k ∈ K, aabEdgeInconsistency γ i j k := hsum3
  have hcase1_of_s1 : ∀ {δ : ℝ} (hδ : 0 ≤ δ) (hAδ : A ≤ δ) (hδR : δ ≤ R) (hs1_pos : 0 < s₁),
      ∃ ℓ : Fin N, ∀ k ∈ K,
        let φ : ℝ := 2 * Real.pi * (ℓ : ℝ) / (N : ℝ)
        Real.sqrt (⟪tStar k, b 1⟫_ℝ ^ 2 + ⟪tStar k, b 2⟫_ℝ ^ 2) ≤ 4 →
        1 / 4 ≤ |⟪tStar k - tStar i, Real.sin φ • b 1 - Real.cos φ • b 2⟫_ℝ| →
        (s₁ / (8 * Real.pi * (δ + 4))) ≤ aabEdgeInconsistency γ i j k := by
    intro δ hδ hAδ hδR hs1_pos
    let d₁ : ℝ := c₁ / s₁
    let d₂ : ℝ := c₂ / s₁
    have hd_sq : d₁ ^ 2 + d₂ ^ 2 = 1 := by
      dsimp [d₁, d₂]
      rw [div_pow, div_pow, ← add_div, ← hs1_sq, div_self (pow_ne_zero 2 hs1_pos.ne')]
    obtain ⟨ℓ, hnet_ℓ⟩ := unit_perp_net_approx b hN_ge1 hd_sq
    refine ⟨ℓ, fun k hk hk_perp hk_anti ↦ ?_⟩
    let φ : ℝ := 2 * Real.pi * (ℓ : ℝ) / (N : ℝ)
    let u : EuclideanSpace ℝ (Fin 3) := d₁ • b 1 + d₂ • b 2
    let uℓ : EuclideanSpace ℝ (Fin 3) := Real.cos φ • b 1 + Real.sin φ • b 2
    have hclean := cleanPlaneNormal_inner_ge b hij_t hb0 hδ hk_perp hAδ hk_anti
    rcases hclean with ⟨hik_t, hjk_t, hcross_ne, huℓ_ge⟩
    have horth := cleanPlaneNormal_orth_cone hcross_ne
    rcases horth with ⟨hn_norm, hb0_orth, hcone_orth⟩
    rw [← hb0] at hb0_orth
    have hcone_ne : (aabConeSet (groundTruthDir tStar j k) (groundTruthDir tStar k i)).Nonempty :=
      aabConeSet_nonempty_of_norm_one (norm_groundTruthDir_of_ne hik_t.symm)
    have hdiff_le : |⟪u, cleanPlaneNormal tStar i j k⟫_ℝ| ≥ 1 / (8 * (δ + 4)) := by
      have h1 : |⟪uℓ, cleanPlaneNormal tStar i j k⟫_ℝ - ⟪u, cleanPlaneNormal tStar i j k⟫_ℝ| ≤
          ‖u - uℓ‖ := by
        calc |⟪uℓ, cleanPlaneNormal tStar i j k⟫_ℝ - ⟪u, cleanPlaneNormal tStar i j k⟫_ℝ|
            = |⟪uℓ - u, cleanPlaneNormal tStar i j k⟫_ℝ| := by rw [inner_sub_left]
          _ ≤ ‖uℓ - u‖ * ‖cleanPlaneNormal tStar i j k‖ := abs_real_inner_le_norm _ _
          _ = ‖u - uℓ‖ := by rw [hn_norm, mul_one, norm_sub_rev]
      have h2 : ‖u - uℓ‖ ≤ 1 / (8 * (R + 4)) := hnet_ℓ.trans hpiN_le
      have h3 : 1 / (8 * (R + 4)) ≤ 1 / (8 * (δ + 4)) :=
        one_div_le_one_div_of_le (by linarith only [hδ]) (by linarith only [hδR])
      have hhalf : 1 / (4 * (δ + 4)) - 1 / (8 * (δ + 4)) = 1 / (8 * (δ + 4)) := by
        have hδ4 : (0 : ℝ) < δ + 4 := by linarith only [hδ]
        field_simp [hδ4.ne']; ring
      change 1 / (4 * (δ + 4)) ≤ |⟪uℓ, cleanPlaneNormal tStar i j k⟫_ℝ| at huℓ_ge
      linarith only [h1, h2, h3, huℓ_ge, hhalf,
        abs_sub_abs_le_abs_sub ⟪uℓ, cleanPlaneNormal tStar i j k⟫_ℝ
          ⟪u, cleanPlaneNormal tStar i j k⟫_ℝ]
    have hγ_decomp : γ i j = c₀ • b 0 + s₁ • u := by
      have hrepr := (b.sum_repr' (γ i j)).symm
      rw [Fin.sum_univ_three, real_inner_comm (γ i j) (b 0), real_inner_comm (γ i j) (b 1),
        real_inner_comm (γ i j) (b 2)] at hrepr
      dsimp [c₀, c₁, c₂, u, d₁, d₂]
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs1_pos.ne',
        mul_div_cancel₀ _ hs1_pos.ne', ← add_assoc, ← hrepr]
    have hγ_inner : |⟪γ i j, cleanPlaneNormal tStar i j k⟫_ℝ| =
        s₁ * |⟪u, cleanPlaneNormal tStar i j k⟫_ℝ| := by
      rw [hγ_decomp, inner_add_left, inner_smul_left, inner_smul_left, hb0_orth, mul_zero,
        zero_add, RCLike.conj_to_real, abs_mul, abs_of_pos hs1_pos]
    have hlower_aab := aabInconsistency_ge_inv_pi_abs_inner hγ_norm hn_norm hcone_ne hcone_orth
    rw [hclean_dir k hk]
    calc s₁ / (8 * Real.pi * (δ + 4))
        = (1 / Real.pi) * (s₁ * (1 / (8 * (δ + 4)))) := by
          field_simp [Real.pi_ne_zero, (by linarith only [hδ] : δ + 4 ≠ 0)]
      _ ≤ (1 / Real.pi) * (s₁ * |⟪u, cleanPlaneNormal tStar i j k⟫_ℝ|) := by gcongr
      _ = (1 / Real.pi) * |⟪γ i j, cleanPlaneNormal tStar i j k⟫_ℝ| := by rw [← hγ_inner]
      _ ≤ aabInconsistency (γ i j) (groundTruthDir tStar j k) (groundTruthDir tStar k i) :=
          hlower_aab
  have hpi4 : Real.pi < 4 := by linarith only [Real.pi_lt_four]
  by_cases hc0_gt : -(Real.sqrt 3 / 2) < c₀
  · have hs1_ge : sStar / 2 ≤ s₁ := by
      by_cases hs_half : sStar ≤ 1 / 2
      · have h2 := two_mul_angularCorruption_le_norm_orthProj hγ_norm h0_norm hs_half
        rw [← hs1_eq_proj] at h2
        change 2 * sStar ≤ s₁ at h2
        linarith only [h2, hsStar_pos]
      · push Not at hs_half
        have hcos : c₀ = Real.cos (Real.pi * sStar) := by
          dsimp [c₀, sStar]
          rw [angularCorruption_def, mul_div_cancel₀ _ Real.pi_ne_zero]
          have hca := InnerProductGeometry.cos_angle (γ i j) (b 0)
          rw [hγ_norm, h0_norm, mul_one, div_one] at hca
          exact hca.symm
        have hangle_lo : Real.pi / 2 ≤ Real.pi * sStar := by nlinarith only [Real.pi_pos, hs_half]
        have hangle_hi : Real.pi * sStar ≤ Real.pi := by nlinarith only [Real.pi_pos, hsStar_le1]
        have hc0_nonpos : c₀ ≤ 0 := by
          rw [hcos]
          exact Real.cos_nonpos_of_pi_div_two_le_of_le hangle_lo
            (by linarith only [hangle_hi, Real.pi_pos])
        have hc0_sq : c₀ ^ 2 < 3 / 4 := by
          have hs3 : 0 < Real.sqrt 3 := by positivity
          have hsq := sq_lt_sq' hc0_gt (by linarith only [hc0_nonpos, hs3])
          rw [div_pow, Real.sq_sqrt (by norm_num)] at hsq
          norm_num at hsq; exact hsq
        have hs1_sq_gt : (1 / 2 : ℝ) ^ 2 < s₁ ^ 2 := by
          linarith only [hnorm_decomp, hs1_sq, hc0_sq]
        have hs1_gt : 1 / 2 < s₁ := by nlinarith only [hs1_nn, hs1_sq_gt]
        linarith only [hs1_gt, hsStar_le1]
    have hs1_pos : 0 < s₁ := by linarith only [hsStar_pos, hs1_ge]
    obtain ⟨ℓ, hk_bd⟩ := hcase1_of_s1 hR_pos.le hA_le_R (le_refl R) hs1_pos
    let c_row : ℝ := 1 / (16 * Real.pi * (R + 4))
    have hc_nn : 0 ≤ c_row := by positivity
    have hsum := hsum_ge_of_witness ℓ c_row hc_nn fun k hk hk_p hk_a ↦ by
      have h1 := hk_bd k hk hk_p hk_a
      have h2 : c_row * sStar ≤ s₁ / (8 * Real.pi * (R + 4)) := by
        dsimp [c_row]
        calc (1 / (16 * Real.pi * (R + 4))) * sStar
            = (sStar / 2) / (8 * Real.pi * (R + 4)) := by
              field_simp [Real.pi_ne_zero, (by linarith only [hR_pos] : R + 4 ≠ 0)]; ring
          _ ≤ s₁ / (8 * Real.pi * (R + 4)) := div_le_div_of_nonneg_right hs1_ge (by positivity)
      exact h2.trans h1
    have hconst : (1 / 300000 : ℝ) / S ≤ c_row / 4 := by
      dsimp [c_row]
      have hR4 : R + 4 ≤ 10 * S := by dsimp [R]; linarith only [hS_gt1]
      have h1 : 64 * Real.pi * (R + 4) ≤ 64 * 4 * (10 * S) := by
        nlinarith only [Real.pi_pos, hpi4, hS_pos, hR4]
      rw [div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [h1, hS_pos]
    exact hconst.trans hsum
  · push Not at hc0_gt
    have heventB_base : ∀ (ℓ : Fin N) (k : Fin n), k ∈ K →
        let φ : ℝ := 2 * Real.pi * (ℓ : ℝ) / (N : ℝ)
        Real.sqrt (⟪tStar k, b 1⟫_ℝ ^ 2 + ⟪tStar k, b 2⟫_ℝ ^ 2) ≤ 4 →
        1 / 4 ≤ |⟪tStar k - tStar i, Real.sin φ • b 1 - Real.cos φ • b 2⟫_ℝ| →
        tStar i ≠ tStar k ∧ tStar j ≠ tStar k ∧
          1 / 4 ≤ ‖(tStar k - tStar i) - ⟪tStar k - tStar i, b 0⟫_ℝ • b 0‖ ∧
          (8 < A → A / 2 ≤ ‖(tStar k - tStar i) - ⟪tStar k - tStar i, b 0⟫_ℝ • b 0‖) ∧
          ‖tStar i - tStar k‖ ≤ 2 * R ∧
          ‖tStar k - tStar j‖ ≤ 2 * R := by
      intro ℓ k _ φ hk_perp hk_anti
      let uPerp := Real.sin φ • b 1 - Real.cos φ • b 2
      have huPerp_norm : ‖uPerp‖ = 1 := by
        have hsq : ‖uPerp‖ ^ 2 = 1 := by
          dsimp only [uPerp]
          rw [norm_sub_sq_real, inner_smul_left, inner_smul_right, RCLike.conj_to_real, h12,
            mul_zero, mul_zero, mul_zero, sub_zero, norm_smul, norm_smul, h1_norm, h2_norm,
            mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
          exact Real.sin_sq_add_cos_sq φ
        rw [← Real.sqrt_sq (norm_nonneg uPerp), hsq, Real.sqrt_one]
      have hik : tStar i ≠ tStar k := by
        intro heq
        have h0 : ⟪tStar k - tStar i, uPerp⟫_ℝ = 0 := by rw [heq, sub_self, inner_zero_left]
        rw [h0, abs_zero] at hk_anti
        linarith only [hk_anti]
      have h0u : ⟪b 0, uPerp⟫_ℝ = 0 := by
        dsimp only [uPerp]
        rw [inner_sub_right, inner_smul_right, inner_smul_right, h01, h02, mul_zero, mul_zero,
          sub_zero]
      have hdiff_ij_orth : ⟪tStar i - tStar j, uPerp⟫_ℝ = 0 := by
        have hij_smul : tStar i - tStar j = ‖tStar i - tStar j‖ • b 0 := by
          rw [hb0, groundTruthDir_def, smul_smul,
            mul_inv_cancel₀ (norm_sub_pos_iff.mpr hij_t).ne', one_smul]
        rw [hij_smul, inner_smul_left, h0u, mul_zero]
      have hjk : tStar j ≠ tStar k := by
        intro heq
        have heq2 : ⟪tStar k - tStar j, uPerp⟫_ℝ = 0 := by rw [heq, sub_self, inner_zero_left]
        have hsub : tStar k - tStar j = (tStar k - tStar i) + (tStar i - tStar j) := by abel
        rw [hsub, inner_add_left, hdiff_ij_orth, add_zero] at heq2
        rw [heq2, abs_zero] at hk_anti
        linarith only [hk_anti]
      have hv_inner : ⟪(tStar k - tStar i) - ⟪tStar k - tStar i, b 0⟫_ℝ • b 0, uPerp⟫_ℝ =
          ⟪tStar k - tStar i, uPerp⟫_ℝ := by
        rw [inner_sub_left, inner_smul_left, h0u, mul_zero, sub_zero]
      have hv_ge : 1 / 4 ≤ ‖(tStar k - tStar i) - ⟪tStar k - tStar i, b 0⟫_ℝ • b 0‖ := by
        have hcs := abs_real_inner_le_norm
          ((tStar k - tStar i) - ⟪tStar k - tStar i, b 0⟫_ℝ • b 0) uPerp
        rw [huPerp_norm, mul_one, hv_inner] at hcs
        exact hk_anti.trans hcs
      have hv_A : 8 < A → A / 2 ≤ ‖(tStar k - tStar i) - ⟪tStar k - tStar i, b 0⟫_ℝ • b 0‖ := by
        intro hA8
        let pk := ⟪tStar k, b 1⟫_ℝ • b 1 + ⟪tStar k, b 2⟫_ℝ • b 2
        let pi := ⟪tStar i, b 1⟫_ℝ • b 1 + ⟪tStar i, b 2⟫_ℝ • b 2
        have hpk : ‖pk‖ = Real.sqrt (⟪tStar k, b 1⟫_ℝ ^ 2 + ⟪tStar k, b 2⟫_ℝ ^ 2) := by
          have hsq : ‖pk‖ ^ 2 = ⟪tStar k, b 1⟫_ℝ ^ 2 + ⟪tStar k, b 2⟫_ℝ ^ 2 := by
            dsimp only [pk]
            rw [norm_add_sq_real]
            simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real, h12, mul_zero,
              norm_smul, h1_norm, h2_norm, mul_one, Real.norm_eq_abs, sq_abs]
            ring
          rw [← Real.sqrt_sq (norm_nonneg pk), hsq]
        have hpi : ‖pi‖ = A := by
          have hsq : ‖pi‖ ^ 2 = ⟪tStar i, b 1⟫_ℝ ^ 2 + ⟪tStar i, b 2⟫_ℝ ^ 2 := by
            dsimp only [pi]
            rw [norm_add_sq_real]
            simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real, h12, mul_zero,
              norm_smul, h1_norm, h2_norm, mul_one, Real.norm_eq_abs, sq_abs]
            ring
          rw [← Real.sqrt_sq (norm_nonneg pi), hsq]
        have hv_eq : (tStar k - tStar i) - ⟪tStar k - tStar i, b 0⟫_ℝ • b 0 = pk - pi := by
          have hrepr := (b.sum_repr' (tStar k - tStar i)).symm
          rw [Fin.sum_univ_three, real_inner_comm (tStar k - tStar i) (b 0),
            real_inner_comm (tStar k - tStar i) (b 1),
            real_inner_comm (tStar k - tStar i) (b 2)] at hrepr
          dsimp only [pk, pi]
          conv_lhs => arg 1; rw [hrepr]
          simp only [inner_sub_left]
          ext idx
          simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        rw [hv_eq]
        have htri : ‖pi‖ ≤ ‖pk - pi‖ + ‖pk‖ := by
          have h := norm_add_le (pi - pk) pk
          rw [sub_add_cancel, norm_sub_rev] at h
          exact h
        rw [hpi, hpk] at htri
        linarith only [hA8, hk_perp, htri]
      have htik : ‖tStar i - tStar k‖ ≤ 2 * R := by
        calc ‖tStar i - tStar k‖ ≤ ‖tStar i‖ + ‖tStar k‖ := norm_sub_le _ _
          _ ≤ R + R := add_le_add (hnorm_le i) (hnorm_le k)
          _ = 2 * R := by ring
      have htkj : ‖tStar k - tStar j‖ ≤ 2 * R := by
        calc ‖tStar k - tStar j‖ ≤ ‖tStar k‖ + ‖tStar j‖ := norm_sub_le _ _
          _ ≤ R + R := add_le_add (hnorm_le k) (hnorm_le j)
          _ = 2 * R := by ring
      exact ⟨hik, hjk, hv_ge, hv_A, htik, htkj⟩
    have heventB_aab : ∀ {δ : ℝ} (hδ_pos : 0 < δ) (hs1_le : s₁ ≤ δ / 4)
        (k : Fin n) (hk : k ∈ K),
        tStar i ≠ tStar k → tStar j ≠ tStar k →
        δ * ‖tStar i - tStar k‖ ≤ ‖(tStar k - tStar i) - ⟪tStar k - tStar i, b 0⟫_ℝ • b 0‖ →
        δ * ‖tStar k - tStar j‖ ≤ ‖(tStar k - tStar i) - ⟪tStar k - tStar i, b 0⟫_ℝ • b 0‖ →
        min (Real.sqrt 3 / 2) (δ / 4) / Real.pi ≤ aabEdgeInconsistency γ i j k := by
      intro δ hδ_pos hs1_le k hk hik hjk htik_ge htkj_ge
      have hik_norm : ‖groundTruthDir tStar i k‖ = 1 := norm_groundTruthDir_of_ne hik
      have hkj_norm : ‖groundTruthDir tStar k j‖ = 1 := norm_groundTruthDir_of_ne hjk.symm
      have hcone : b 0 ∈ aabConeSet (-groundTruthDir tStar k j) (-groundTruthDir tStar i k) := by
        rw [hb0, ← groundTruthDir_symm tStar k j, ← groundTruthDir_symm tStar i k]
        exact groundTruthDir_mem_aabConeSet hij_t hjk hik.symm
      have hik_pos : 0 < ‖tStar i - tStar k‖ := norm_sub_pos_iff.mpr hik
      have hkj_pos : 0 < ‖tStar k - tStar j‖ := norm_sub_pos_iff.mpr hjk.symm
      have hik_proj : δ ≤ ‖groundTruthDir tStar i k - ⟪groundTruthDir tStar i k, b 0⟫_ℝ • b 0‖ := by
        have hproj_eq : groundTruthDir tStar i k - ⟪groundTruthDir tStar i k, b 0⟫_ℝ • b 0 =
            (-(‖tStar i - tStar k‖⁻¹)) •
              ((tStar k - tStar i) - ⟪tStar k - tStar i, b 0⟫_ℝ • b 0) := by
          rw [groundTruthDir_def, inner_smul_left, RCLike.conj_to_real]
          rw [show ⟪tStar i - tStar k, b 0⟫_ℝ = -⟪tStar k - tStar i, b 0⟫_ℝ by
            rw [← inner_neg_left, neg_sub]]
          ext idx
          simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        rw [hproj_eq, norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr hik_pos.le),
          inv_mul_eq_div]
        exact (le_div_iff₀ hik_pos).mpr htik_ge
      have hkj_proj : δ ≤ ‖groundTruthDir tStar k j - ⟪groundTruthDir tStar k j, b 0⟫_ℝ • b 0‖ := by
        have hij_smul : tStar i - tStar j = ‖tStar i - tStar j‖ • b 0 := by
          rw [hb0, groundTruthDir_def, smul_smul,
            mul_inv_cancel₀ (norm_sub_pos_iff.mpr hij_t).ne', one_smul]
        have hdiff_kj : (tStar k - tStar j) - ⟪tStar k - tStar j, b 0⟫_ℝ • b 0 =
            (tStar k - tStar i) - ⟪tStar k - tStar i, b 0⟫_ℝ • b 0 := by
          have hsub : tStar k - tStar j = (tStar k - tStar i) + (tStar i - tStar j) := by abel
          rw [hij_smul] at hsub
          ext idx
          rw [hsub]
          simp only [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, h0_norm,
            one_pow, mul_one, RCLike.conj_to_real, PiLp.sub_apply, PiLp.add_apply,
            PiLp.smul_apply, smul_eq_mul]
          ring
        have hproj_eq : groundTruthDir tStar k j - ⟪groundTruthDir tStar k j, b 0⟫_ℝ • b 0 =
            ‖tStar k - tStar j‖⁻¹ • ((tStar k - tStar i) - ⟪tStar k - tStar i, b 0⟫_ℝ • b 0) := by
          rw [groundTruthDir_def, inner_smul_left, RCLike.conj_to_real, ← hdiff_kj]
          ext idx
          simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        rw [hproj_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hkj_pos.le), inv_mul_eq_div]
        exact (le_div_iff₀ hkj_pos).mpr htkj_ge
      have hij_proj : ‖γ i j - ⟪γ i j, b 0⟫_ℝ • b 0‖ ≤ δ / 4 := by
        rwa [← hs1_eq_proj]
      have hbd := aabInconsistency_ge_of_orthProj_neg hγ_norm h0_norm hik_norm hkj_norm
        hcone hc0_gt hik_proj hkj_proj hij_proj
      rw [hclean_dir k hk, groundTruthDir_symm tStar k j, groundTruthDir_symm tStar i k]
      simpa using hbd
    by_cases hA8 : A ≤ 8
    · by_cases hs1_bd : 1 / (32 * R) ≤ s₁
      · have hs1_pos : 0 < s₁ := lt_of_lt_of_le (by positivity) hs1_bd
        obtain ⟨ℓ, hk_bd⟩ := hcase1_of_s1 hA_nn (le_refl A) hA_le_R hs1_pos
        let c_row : ℝ := 1 / (3072 * Real.pi * R)
        have hc_nn : 0 ≤ c_row := by positivity
        have hsum := hsum_ge_of_witness ℓ c_row hc_nn fun k hk hk_p hk_a ↦ by
          have h1 := hk_bd k hk hk_p hk_a
          have h2 : c_row * sStar ≤ s₁ / (8 * Real.pi * (A + 4)) := by
            dsimp [c_row]
            have hA4 : A + 4 ≤ 12 := by linarith only [hA8]
            calc (1 / (3072 * Real.pi * R)) * sStar
                ≤ 1 / (3072 * Real.pi * R) := mul_le_of_le_one_right (by positivity) hsStar_le1
              _ = (1 / (32 * R)) / (8 * Real.pi * 12) := by ring
              _ ≤ s₁ / (8 * Real.pi * 12) := div_le_div_of_nonneg_right hs1_bd (by positivity)
              _ ≤ s₁ / (8 * Real.pi * (A + 4)) :=
                  div_le_div_of_nonneg_left hs1_nn (by positivity)
                    (mul_le_mul_of_nonneg_left hA4 (by positivity))
          exact h2.trans h1
        have hconst : (1 / 300000 : ℝ) / S ≤ c_row / 4 := by
          dsimp [c_row, R]
          rw [div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [Real.pi_pos, hpi4, hS_pos]
        exact hconst.trans hsum
      · push Not at hs1_bd
        let ℓ : Fin N := ⟨0, hN_ge1⟩
        let δ : ℝ := 1 / (8 * R)
        have hδ_pos : 0 < δ := by positivity
        have hmin_eq : min (Real.sqrt 3 / 2) (δ / 4) = δ / 4 := by
          refine min_eq_right ?_
          have h1 : δ / 4 ≤ 1 / 192 := by
            dsimp [δ]; rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith only [hR_ge6]
          have hsq : (1 / 96 : ℝ) ^ 2 ≤ (Real.sqrt 3) ^ 2 := by
            rw [Real.sq_sqrt (by norm_num)]; norm_num
          nlinarith only [h1, Real.sqrt_nonneg 3, hsq]
        let c_row : ℝ := (δ / 4) / Real.pi
        have hc_nn : 0 ≤ c_row := by positivity
        have hsum := hsum_ge_of_witness ℓ c_row hc_nn fun k hk hk_p hk_a ↦ by
          rcases heventB_base ℓ k hk hk_p hk_a with ⟨hik, hjk, hv_ge, _, htik, htkj⟩
          have htik_ge : δ * ‖tStar i - tStar k‖ ≤
              ‖(tStar k - tStar i) - ⟪tStar k - tStar i, b 0⟫_ℝ • b 0‖ := by
            have hm : (1 / (8 * R)) * ‖tStar i - tStar k‖ ≤ (1 / (8 * R)) * (2 * R) :=
              mul_le_mul_of_nonneg_left htik (by positivity)
            have heq : (1 / (8 * R)) * (2 * R) = 1 / 4 := by field_simp [hR_pos.ne']; ring
            dsimp [δ]; linarith only [hm, heq, hv_ge]
          have htkj_ge : δ * ‖tStar k - tStar j‖ ≤
              ‖(tStar k - tStar i) - ⟪tStar k - tStar i, b 0⟫_ℝ • b 0‖ := by
            have hm : (1 / (8 * R)) * ‖tStar k - tStar j‖ ≤ (1 / (8 * R)) * (2 * R) :=
              mul_le_mul_of_nonneg_left htkj (by positivity)
            have heq : (1 / (8 * R)) * (2 * R) = 1 / 4 := by field_simp [hR_pos.ne']; ring
            dsimp [δ]; linarith only [hm, heq, hv_ge]
          have hs1_le : s₁ ≤ δ / 4 := by
            have hdiv : (1 : ℝ) / (32 * R) = δ / 4 := by dsimp [δ]; ring
            linarith only [hs1_bd, hdiv]
          have hbd := heventB_aab hδ_pos hs1_le k hk hik hjk htik_ge htkj_ge
          rw [hmin_eq] at hbd
          have h1 : c_row * sStar ≤ c_row := mul_le_of_le_one_right hc_nn hsStar_le1
          exact h1.trans hbd
        have hconst : (1 / 300000 : ℝ) / S ≤ c_row / 4 := by
          dsimp [c_row, δ, R]
          rw [div_div, div_div, div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [Real.pi_pos, hpi4, hS_pos]
        exact hconst.trans hsum
    · push Not at hA8
      by_cases hs1_bd : A / (16 * R) ≤ s₁
      · have hs1_pos : 0 < s₁ := lt_of_lt_of_le (by positivity) hs1_bd
        obtain ⟨ℓ, hk_bd⟩ := hcase1_of_s1 hA_nn (le_refl A) hA_le_R hs1_pos
        let c_row : ℝ := 1 / (192 * Real.pi * R)
        have hc_nn : 0 ≤ c_row := by positivity
        have hsum := hsum_ge_of_witness ℓ c_row hc_nn fun k hk hk_p hk_a ↦ by
          have h1 := hk_bd k hk hk_p hk_a
          have h2 : c_row * sStar ≤ s₁ / (8 * Real.pi * (A + 4)) := by
            dsimp [c_row]
            have hA_ratio : (2 / 3 : ℝ) * (A + 4) ≤ A := by linarith only [hA8]
            have h3 : 1 / (192 * Real.pi * R) ≤ (A / (16 * R)) / (8 * Real.pi * (A + 4)) := by
              rw [div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
              have hnum : 128 * (A + 4) ≤ 192 * A := by linarith only [hA_ratio]
              have hpiR : 0 < Real.pi * R := mul_pos Real.pi_pos hR_pos
              nlinarith only [hnum, hpiR]
            have h4 : (A / (16 * R)) / (8 * Real.pi * (A + 4)) ≤
                s₁ / (8 * Real.pi * (A + 4)) :=
              div_le_div_of_nonneg_right hs1_bd (by positivity)
            exact (mul_le_of_le_one_right (by positivity) hsStar_le1).trans (h3.trans h4)
          exact h2.trans h1
        have hconst : (1 / 300000 : ℝ) / S ≤ c_row / 4 := by
          dsimp [c_row, R]
          rw [div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [Real.pi_pos, hpi4, hS_pos]
        exact hconst.trans hsum
      · push Not at hs1_bd
        let ℓ : Fin N := ⟨0, hN_ge1⟩
        let δ : ℝ := A / (4 * R)
        have hδ_pos : 0 < δ := by positivity
        have hmin_eq : min (Real.sqrt 3 / 2) (δ / 4) = δ / 4 := by
          refine min_eq_right ?_
          have h1 : δ / 4 ≤ 1 / 16 := by
            dsimp [δ]
            rw [div_div, div_le_iff₀ (by positivity)]
            linarith only [hA_le_R]
          have h2 : (1 / 16 : ℝ) ≤ Real.sqrt 3 / 2 := by
            have hsq : (1 / 8 : ℝ) ^ 2 ≤ (Real.sqrt 3) ^ 2 := by
              rw [Real.sq_sqrt (by norm_num)]; norm_num
            nlinarith only [Real.sqrt_nonneg 3, hsq]
          linarith only [h1, h2]
        let c_row : ℝ := (δ / 4) / Real.pi
        have hc_nn : 0 ≤ c_row := by positivity
        have hsum := hsum_ge_of_witness ℓ c_row hc_nn fun k hk hk_p hk_a ↦ by
          rcases heventB_base ℓ k hk hk_p hk_a with ⟨hik, hjk, _, hv_A, htik, htkj⟩
          have hv_ge' := hv_A hA8
          have htik_ge : δ * ‖tStar i - tStar k‖ ≤
              ‖(tStar k - tStar i) - ⟪tStar k - tStar i, b 0⟫_ℝ • b 0‖ := by
            dsimp [δ]
            calc (A / (4 * R)) * ‖tStar i - tStar k‖
                ≤ (A / (4 * R)) * (2 * R) := mul_le_mul_of_nonneg_left htik (by positivity)
              _ = A / 2 := by field_simp [hR_pos.ne']; ring
              _ ≤ _ := hv_ge'
          have htkj_ge : δ * ‖tStar k - tStar j‖ ≤
              ‖(tStar k - tStar i) - ⟪tStar k - tStar i, b 0⟫_ℝ • b 0‖ := by
            dsimp [δ]
            calc (A / (4 * R)) * ‖tStar k - tStar j‖
                ≤ (A / (4 * R)) * (2 * R) := mul_le_mul_of_nonneg_left htkj (by positivity)
              _ = A / 2 := by field_simp [hR_pos.ne']; ring
              _ ≤ _ := hv_ge'
          have hs1_le : s₁ ≤ δ / 4 := by
            have hdiv : A / (16 * R) = δ / 4 := by dsimp [δ]; ring
            linarith only [hs1_bd, hdiv]
          have hbd := heventB_aab hδ_pos hs1_le k hk hik hjk htik_ge htkj_ge
          rw [hmin_eq] at hbd
          have h1 : c_row * sStar ≤ c_row := mul_le_of_le_one_right hc_nn hsStar_le1
          exact h1.trans hbd
        have hconst : (1 / 300000 : ℝ) / S ≤ c_row / 4 := by
          dsimp [c_row, δ, R]
          have h1 : (1 / 300000 : ℝ) / S ≤ (8 / (16 * R)) / (4 * Real.pi) / 4 := by
            rw [div_div, div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
            nlinarith only [Real.pi_pos, hpi4, hS_pos]
          have h2 : (8 / (16 * R)) / (4 * Real.pi) / 4 ≤ (A / (4 * R) / 4) / Real.pi / 4 := by
            have hdiv : 8 / (16 * R) ≤ A / (4 * R) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith only [hA8, hR_pos]
            calc (8 / (16 * R)) / (4 * Real.pi) / 4
                = (8 / (16 * R) / 4) / Real.pi / 4 := by ring
              _ ≤ (A / (4 * R) / 4) / Real.pi / 4 := by gcongr
          exact h1.trans h2
        exact hconst.trans hsum

/-! ### 2. Measurable Witness Set and High-Probability Clean-Wedge Lower Bound -/

private noncomputable def gaussianErWitnessSet (n : ℕ) (p : unitInterval) :
    Set ((Fin n → EuclideanSpace ℝ (Fin 3)) × erOmega n) :=
  let S : ℝ := Real.sqrt (Real.log (n : ℝ))
  let R : ℝ := 6 * S
  let N : ℕ := Nat.ceil (8 * Real.pi * (R + 4))
  let E_coll : Set ((Fin n → EuclideanSpace ℝ (Fin 3)) × erOmega n) :=
    {s | ∃ u v : Fin n, u ≠ v ∧ s.1 u = s.1 v}
  let E_norm : Set ((Fin n → EuclideanSpace ℝ (Fin 3)) × erOmega n) :=
    {s | ∃ u : Fin n, R < ‖s.1 u‖}
  let E_deg : Set ((Fin n → EuclideanSpace ℝ (Fin 3)) × erOmega n) :=
    {s | ∃ u v : Fin n, u ≠ v ∧
      ((goodCommonNeighborsFinset (erGraph s.2) (erGoodEdges s.2) u v).card : ℝ) ≤
        ((n : ℝ) / 16) * (p : ℝ) ^ 2}
  let E_net : Set ((Fin n → EuclideanSpace ℝ (Fin 3)) × erOmega n) :=
    {s | ∃ u v : Fin n, u ≠ v ∧ s.1 u ≠ s.1 v ∧
      ((n : ℝ) / 16) * (p : ℝ) ^ 2 <
        ((goodCommonNeighborsFinset (erGraph s.2) (erGoodEdges s.2) u v).card : ℝ) ∧
      ∃ ℓ : Fin N,
        (((goodCommonNeighborsFinset (erGraph s.2) (erGoodEdges s.2) u v).filter fun k ↦
          let b := pairOrthoBasis (s.1 u) (s.1 v)
          let φ : ℝ := 2 * Real.pi * (ℓ : ℝ) / (N : ℝ)
          Real.sqrt (⟪s.1 k, b 1⟫_ℝ ^ 2 + ⟪s.1 k, b 2⟫_ℝ ^ 2) ≤ 4 ∧
          1 / 4 ≤ |⟪s.1 k - s.1 u, Real.sin φ • b 1 - Real.cos φ • b 2⟫_ℝ|).card : ℝ) ≤
          ((goodCommonNeighborsFinset (erGraph s.2) (erGoodEdges s.2) u v).card : ℝ) / 4}
  (E_coll ∪ (E_norm ∪ (E_deg ∪ E_net)))ᶜ

private lemma gaussian_er_witnessSet_spec {n : ℕ} (hn : 4 ≤ n) (p q : unitInterval)
    {c₀ : ℝ} (hc0 : 0 < c₀)
    (hp_lb : c₀ * (Real.log (n : ℝ)) ^ (3 / 4 : ℝ) / Real.sqrt (n : ℝ) ≤ (p : ℝ))
    (hq_ub : (q : ℝ) ≤ 1 / 2) :
    MeasurableSet (gaussianErWitnessSet n p) ∧
      1 - 6 * (n : ℝ) ^ (-5 : ℝ) - (n : ℝ) ^ (2 - c₀ ^ 2 / 64) -
          253 * (n : ℝ) ^ (5 / 2 - c₀ ^ 2 / 256) ≤
        (gaussianErMeasure n p q).real (gaussianErWitnessSet n p) ∧
      gaussianErWitnessSet n p ⊆
        {s | (∀ u v : Fin n, u ≠ v → s.1 u ≠ s.1 v) ∧
          (∀ u v : Fin n, u ≠ v →
            (goodCommonNeighborsFinset (erGraph s.2) (erGoodEdges s.2) u v).Nonempty) ∧
          ∀ (γ : Fin n → Fin n → EuclideanSpace ℝ (Fin 3))
            (hγ_symm : ∀ u v, γ v u = -γ u v),
            (∀ u v, (erGraph s.2).Adj u v → ‖γ u v‖ = 1) →
            (∀ u v, s(u, v) ∈ erGoodEdges s.2 → γ u v = groundTruthDir s.1 u v) →
            (∀ u v, s(u, v) ∈ (erGraph s.2).edgeFinset \ erGoodEdges s.2 →
              γ u v ≠ groundTruthDir s.1 u v) →
            ((erGraph s.2).edgeFinset \ erGoodEdges s.2).Nonempty →
            (1 / 300000 : ℝ) / Real.sqrt (Real.log (n : ℝ)) ≤
              minCleanWedgeRatio (erGraph s.2) (erGoodEdges s.2)
                ((erGraph s.2).edgeFinset \ erGoodEdges s.2) s.1 γ hγ_symm} := by
  have hn3 : 3 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h3_le : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have h1_lt_log : 1 < Real.log (n : ℝ) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) h3_le
  have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans h1_lt_log
  set S : ℝ := Real.sqrt (Real.log (n : ℝ))
  have hS_gt1 : 1 < S := by
    dsimp [S]
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one h1_lt_log
  have hS_pos : 0 < S := zero_lt_one.trans hS_gt1
  set R : ℝ := 6 * S
  have hR_nn : 0 ≤ R := by positivity
  let N : ℕ := Nat.ceil (8 * Real.pi * (R + 4))
  have hnp2_ge : c₀ ^ 2 * Real.log (n : ℝ) ≤ (n : ℝ) * (p : ℝ) ^ 2 := by
    have hp_sq : c₀ ^ 2 * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) / (n : ℝ) ≤ (p : ℝ) ^ 2 := by
      have h1 : (c₀ * (Real.log (n : ℝ)) ^ (3 / 4 : ℝ) / Real.sqrt (n : ℝ)) ^ 2 ≤ (p : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hp_lb 2
      have h2 : (c₀ * (Real.log (n : ℝ)) ^ (3 / 4 : ℝ) / Real.sqrt (n : ℝ)) ^ 2 =
          c₀ ^ 2 * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) / (n : ℝ) := by
        have hrp : ((Real.log (n : ℝ)) ^ (3 / 4 : ℝ)) ^ 2 = (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlog_pos.le]; norm_num
        rw [div_pow, mul_pow, Real.sq_sqrt hn_pos.le, hrp]
      linarith only [h1, h2]
    have hmul : c₀ ^ 2 * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) ≤ (n : ℝ) * (p : ℝ) ^ 2 := by
      calc c₀ ^ 2 * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ)
          = (n : ℝ) * (c₀ ^ 2 * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) / (n : ℝ)) := by
            field_simp [hn_pos.ne']
        _ ≤ (n : ℝ) * (p : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hp_sq hn_pos.le
    have hrpow : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) := by
      calc Real.log (n : ℝ) = (Real.log (n : ℝ)) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h1_lt_log.le (by norm_num)
    nlinarith only [sq_nonneg c₀, hmul, hrpow]
  let E_coll : Set ((Fin n → EuclideanSpace ℝ (Fin 3)) × erOmega n) :=
    {s | ∃ u v : Fin n, u ≠ v ∧ s.1 u = s.1 v}
  let E_norm : Set ((Fin n → EuclideanSpace ℝ (Fin 3)) × erOmega n) :=
    {s | ∃ u : Fin n, R < ‖s.1 u‖}
  let E_deg : Set ((Fin n → EuclideanSpace ℝ (Fin 3)) × erOmega n) :=
    {s | ∃ u v : Fin n, u ≠ v ∧
      ((goodCommonNeighborsFinset (erGraph s.2) (erGoodEdges s.2) u v).card : ℝ) ≤
        ((n : ℝ) / 16) * (p : ℝ) ^ 2}
  let E_net : Set ((Fin n → EuclideanSpace ℝ (Fin 3)) × erOmega n) :=
    {s | ∃ u v : Fin n, u ≠ v ∧ s.1 u ≠ s.1 v ∧
      ((n : ℝ) / 16) * (p : ℝ) ^ 2 <
        ((goodCommonNeighborsFinset (erGraph s.2) (erGoodEdges s.2) u v).card : ℝ) ∧
      ∃ ℓ : Fin N,
        (((goodCommonNeighborsFinset (erGraph s.2) (erGoodEdges s.2) u v).filter fun k ↦
          let b := pairOrthoBasis (s.1 u) (s.1 v)
          let φ : ℝ := 2 * Real.pi * (ℓ : ℝ) / (N : ℝ)
          Real.sqrt (⟪s.1 k, b 1⟫_ℝ ^ 2 + ⟪s.1 k, b 2⟫_ℝ ^ 2) ≤ 4 ∧
          1 / 4 ≤ |⟪s.1 k - s.1 u, Real.sin φ • b 1 - Real.cos φ • b 2⟫_ℝ|).card : ℝ) ≤
          ((goodCommonNeighborsFinset (erGraph s.2) (erGoodEdges s.2) u v).card : ℝ) / 4}
  have hw_eq : gaussianErWitnessSet n p = (E_coll ∪ (E_norm ∪ (E_deg ∪ E_net)))ᶜ := rfl
  have hE_coll_meas : MeasurableSet E_coll := by
    have heq : E_coll = ⋃ p ∈ (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
        {s : (Fin n → EuclideanSpace ℝ (Fin 3)) × erOmega n | s.1 p.1 = s.1 p.2} := by
      ext s
      simp only [E_coll, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
        Finset.mem_univ, true_and, Prod.exists, exists_prop]
    rw [heq]
    refine Finset.measurableSet_biUnion _ fun p _ ↦ ?_
    have hdiff : Measurable (fun s : (Fin n → EuclideanSpace ℝ (Fin 3)) × erOmega n ↦
        s.1 p.1 - s.1 p.2) :=
      ((measurable_pi_apply p.1).comp measurable_fst).sub
        ((measurable_pi_apply p.2).comp measurable_fst)
    have hpre : (fun s : (Fin n → EuclideanSpace ℝ (Fin 3)) × erOmega n ↦
        s.1 p.1 - s.1 p.2) ⁻¹' {0} = {s | s.1 p.1 = s.1 p.2} := by
      ext s; simp [sub_eq_zero]
    rw [← hpre]
    exact hdiff (measurableSet_singleton 0)
  have hE_norm_meas : MeasurableSet E_norm := by
    have heq : E_norm = ⋃ u : Fin n,
        {s : (Fin n → EuclideanSpace ℝ (Fin 3)) × erOmega n | R < ‖s.1 u‖} := by
      ext s; simp [E_norm]
    rw [heq]
    refine MeasurableSet.iUnion fun u ↦ ?_
    exact measurableSet_lt measurable_const (((measurable_pi_apply u).comp measurable_fst).norm)
  have hE_deg_meas : MeasurableSet E_deg := by
    have heq : E_deg = Set.univ ×ˢ
        {ω : erOmega n | ∃ u v : Fin n, u ≠ v ∧
          ((goodCommonNeighborsFinset (erGraph ω) (erGoodEdges ω) u v).card : ℝ) ≤
            ((n : ℝ) / 16) * (p : ℝ) ^ 2} := by
      ext s; simp [E_deg]
    rw [heq]
    exact MeasurableSet.univ.prod MeasurableSet.of_discrete
  have hE_net_meas : MeasurableSet E_net := by
    have heq : E_net =
        ⋃ (qp : Fin n × Fin n) (_ : qp.1 ≠ qp.2) (ℓ : Fin N) (K : Finset (Fin n))
          (_ : qp.1 ∉ K ∧ qp.2 ∉ K ∧ ((n : ℝ) / 16) * (p : ℝ) ^ 2 < (K.card : ℝ)),
          ({tStar : Fin n → EuclideanSpace ℝ (Fin 3) | tStar qp.1 ≠ tStar qp.2 ∧
            ((K.filter fun k ↦
              let b := pairOrthoBasis (tStar qp.1) (tStar qp.2)
              let φ : ℝ := 2 * Real.pi * (ℓ : ℝ) / (N : ℝ)
              Real.sqrt (⟪tStar k, b 1⟫_ℝ ^ 2 + ⟪tStar k, b 2⟫_ℝ ^ 2) ≤ 4 ∧
              1 / 4 ≤ |⟪tStar k - tStar qp.1, Real.sin φ • b 1 - Real.cos φ • b 2⟫_ℝ|).card : ℝ) ≤
              (K.card : ℝ) / 4} ×ˢ
          {ω : erOmega n |
            goodCommonNeighborsFinset (erGraph ω) (erGoodEdges ω) qp.1 qp.2 = K}) := by
      ext s
      simp only [E_net, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Prod.exists]
      constructor
      · rintro ⟨u, v, huv, htuv, hK_gt, ℓ, hℓ⟩
        refine ⟨u, v, huv, ℓ, goodCommonNeighborsFinset (erGraph s.2) (erGoodEdges s.2) u v,
          ⟨fun hu ↦ (mem_goodCommonNeighborsFinset _ _ _ _ _).mp hu |>.1.ne rfl,
            fun hv ↦ (mem_goodCommonNeighborsFinset _ _ _ _ _).mp hv |>.2.1.ne rfl, hK_gt⟩,
          ⟨htuv, hℓ⟩, rfl⟩
      · rintro ⟨u, v, huv, ℓ, K, ⟨_, _, hK_gt⟩, ⟨htuv, hℓ⟩, hK_eq⟩
        refine ⟨u, v, huv, htuv, by rwa [hK_eq], ℓ, by rwa [hK_eq]⟩
    rw [heq]
    refine MeasurableSet.iUnion fun ⟨u, v⟩ ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iUnion fun ℓ ↦ MeasurableSet.iUnion fun K ↦ MeasurableSet.iUnion fun _ ↦ ?_
    refine MeasurableSet.prod ?_ MeasurableSet.of_discrete
    have hm_ne : MeasurableSet {tStar : Fin n → EuclideanSpace ℝ (Fin 3) | tStar u ≠ tStar v} := by
      have hdiff : Measurable (fun tStar : Fin n → EuclideanSpace ℝ (Fin 3) ↦
          tStar u - tStar v) := (measurable_pi_apply u).sub (measurable_pi_apply v)
      have h0 : MeasurableSet
          ((fun tStar : Fin n → EuclideanSpace ℝ (Fin 3) ↦ tStar u - tStar v) ⁻¹' {0}) :=
        hdiff (measurableSet_singleton 0)
      have hcompl : {tStar : Fin n → EuclideanSpace ℝ (Fin 3) | tStar u ≠ tStar v} =
          ((fun tStar ↦ tStar u - tStar v) ⁻¹' {0})ᶜ := by ext; simp [sub_eq_zero]
      rw [hcompl]
      exact h0.compl
    have hm_sum : Measurable (fun tStar : Fin n → EuclideanSpace ℝ (Fin 3) ↦
        ∑ k ∈ K,
          let b := pairOrthoBasis (tStar u) (tStar v)
          let φ : ℝ := 2 * Real.pi * (ℓ : ℝ) / (N : ℝ)
          if Real.sqrt (⟪tStar k, b 1⟫_ℝ ^ 2 + ⟪tStar k, b 2⟫_ℝ ^ 2) ≤ 4 ∧
            1 / 4 ≤ |⟪tStar k - tStar u, Real.sin φ • b 1 - Real.cos φ • b 2⟫_ℝ|
          then (1 : ℝ) else 0) := by
      refine Finset.measurable_sum K fun k _ ↦ ?_
      have hb1 := measurable_pairOrthoBasis_apply u v 1
      have hb2 := measurable_pairOrthoBasis_apply u v 2
      have hmk : Measurable (fun tStar : Fin n → EuclideanSpace ℝ (Fin 3) ↦ tStar k) :=
        measurable_pi_apply k
      have hmu : Measurable (fun tStar : Fin n → EuclideanSpace ℝ (Fin 3) ↦ tStar u) :=
        measurable_pi_apply u
      have hin1 := (continuous_inner (𝕜 := ℝ)).measurable.comp (hmk.prodMk hb1)
      have hin2 := (continuous_inner (𝕜 := ℝ)).measurable.comp (hmk.prodMk hb2)
      have hsqrt : MeasurableSet {tStar : Fin n → EuclideanSpace ℝ (Fin 3) |
          Real.sqrt (⟪tStar k, pairOrthoBasis (tStar u) (tStar v) 1⟫_ℝ ^ 2 +
            ⟪tStar k, pairOrthoBasis (tStar u) (tStar v) 2⟫_ℝ ^ 2) ≤ 4} :=
        measurableSet_le (((hin1.pow_const 2).add (hin2.pow_const 2)).sqrt) measurable_const
      have huPerp : Measurable (fun tStar : Fin n → EuclideanSpace ℝ (Fin 3) ↦
          Real.sin (2 * Real.pi * (ℓ : ℝ) / (N : ℝ)) • pairOrthoBasis (tStar u) (tStar v) 1 -
            Real.cos (2 * Real.pi * (ℓ : ℝ) / (N : ℝ)) • pairOrthoBasis (tStar u) (tStar v) 2) :=
        (Measurable.const_smul hb1 (Real.sin (2 * Real.pi * (ℓ : ℝ) / (N : ℝ)))).sub
          (Measurable.const_smul hb2 (Real.cos (2 * Real.pi * (ℓ : ℝ) / (N : ℝ))))
      have hanti : MeasurableSet {tStar : Fin n → EuclideanSpace ℝ (Fin 3) | (1 / 4 : ℝ) ≤
          |⟪tStar k - tStar u,
            Real.sin (2 * Real.pi * (ℓ : ℝ) / (N : ℝ)) • pairOrthoBasis (tStar u) (tStar v) 1 -
              Real.cos (2 * Real.pi * (ℓ : ℝ) / (N : ℝ)) •
                pairOrthoBasis (tStar u) (tStar v) 2⟫_ℝ|} :=
        measurableSet_le measurable_const
          (continuous_abs.measurable.comp
            ((continuous_inner (𝕜 := ℝ)).measurable.comp ((hmk.sub hmu).prodMk huPerp)))
      exact Measurable.ite (hsqrt.inter hanti) measurable_const measurable_const
    have hset_eq : {tStar : Fin n → EuclideanSpace ℝ (Fin 3) | tStar u ≠ tStar v ∧
        ((K.filter fun k ↦
          let b := pairOrthoBasis (tStar u) (tStar v)
          let φ : ℝ := 2 * Real.pi * (ℓ : ℝ) / (N : ℝ)
          Real.sqrt (⟪tStar k, b 1⟫_ℝ ^ 2 + ⟪tStar k, b 2⟫_ℝ ^ 2) ≤ 4 ∧
          1 / 4 ≤ |⟪tStar k - tStar u, Real.sin φ • b 1 - Real.cos φ • b 2⟫_ℝ|).card : ℝ) ≤
          (K.card : ℝ) / 4} =
        {tStar | tStar u ≠ tStar v} ∩
          {tStar | (∑ k ∈ K,
            let b := pairOrthoBasis (tStar u) (tStar v)
            let φ : ℝ := 2 * Real.pi * (ℓ : ℝ) / (N : ℝ)
            if Real.sqrt (⟪tStar k, b 1⟫_ℝ ^ 2 + ⟪tStar k, b 2⟫_ℝ ^ 2) ≤ 4 ∧
              1 / 4 ≤ |⟪tStar k - tStar u, Real.sin φ • b 1 - Real.cos φ • b 2⟫_ℝ|
            then (1 : ℝ) else 0) ≤ (K.card : ℝ) / 4} := by
      ext tStar
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      refine and_congr_right fun _ ↦ ?_
      rw [Finset.card_filter, Nat.cast_sum]
      simp [Nat.cast_ite]
    rw [hset_eq]
    exact hm_ne.inter (measurableSet_le hm_sum measurable_const)
  have hcoll_zero : (gaussianErMeasure n p q).real E_coll = 0 := by
    have heq : E_coll = {tStar : Fin n → EuclideanSpace ℝ (Fin 3) |
        ∃ u v : Fin n, u ≠ v ∧ tStar u = tStar v} ×ˢ (Set.univ : Set (erOmega n)) := by
      ext s; simp [E_coll]
    rw [heq, measureReal_def, gaussianErMeasure_eq_prod, Measure.prod_prod, measure_univ, mul_one,
      ← measureReal_def]
    exact gaussian_collision_prob_zero n
  have hnorm_le_prob : (gaussianErMeasure n p q).real E_norm ≤ 6 * (n : ℝ) ^ (-5 : ℝ) := by
    have hsub : E_norm ⊆ ⋃ u : Fin n,
        ({tStar : Fin n → EuclideanSpace ℝ (Fin 3) | R < ‖tStar u‖} ×ˢ
          (Set.univ : Set (erOmega n))) := by
      intro s ⟨u, hu⟩
      exact Set.mem_iUnion.mpr ⟨u, hu, Set.mem_univ _⟩
    have hterm : ∀ u : Fin n,
        (gaussianErMeasure n p q).real
            ({tStar : Fin n → EuclideanSpace ℝ (Fin 3) | R < ‖tStar u‖} ×ˢ
              (Set.univ : Set (erOmega n))) ≤ 6 * (n : ℝ) ^ (-6 : ℝ) := fun u ↦ by
      rw [measureReal_def, gaussianErMeasure_eq_prod, Measure.prod_prod, measure_univ, mul_one,
        ← measureReal_def]
      have hev := measurePreserving_eval (fun _ : Fin n ↦
        stdGaussian (EuclideanSpace ℝ (Fin 3))) u
      have hS_meas : MeasurableSet {v : EuclideanSpace ℝ (Fin 3) | R < ‖v‖} :=
        measurableSet_lt measurable_const continuous_norm.measurable
      have hpre : (fun tStar : Fin n → EuclideanSpace ℝ (Fin 3) ↦ tStar u) ⁻¹'
          {v | R < ‖v‖} = {tStar | R < ‖tStar u‖} := rfl
      rw [← hpre, measureReal_def, gaussianCameraMeasure_eq_pi,
        hev.measure_preimage hS_meas.nullMeasurableSet, ← measureReal_def]
      have hbd := stdGaussian_norm_gt_le hR_nn
      have hexp_eq : Real.exp (-R ^ 2 / 6) = (n : ℝ) ^ (-6 : ℝ) := by
        have hR2 : -R ^ 2 / 6 = Real.log (n : ℝ) * (-6 : ℝ) := by
          dsimp [R, S]
          rw [mul_pow, Real.sq_sqrt hlog_pos.le]
          ring
        rw [hR2, ← Real.rpow_def_of_pos hn_pos]
      rwa [hexp_eq] at hbd
    calc (gaussianErMeasure n p q).real E_norm
        ≤ (gaussianErMeasure n p q).real
            (⋃ u ∈ (Finset.univ : Finset (Fin n)),
              ({tStar : Fin n → EuclideanSpace ℝ (Fin 3) | R < ‖tStar u‖} ×ˢ
                (Set.univ : Set (erOmega n)))) := by
          refine measureReal_mono (hsub.trans ?_) (measure_ne_top _ _)
          simp only [Finset.mem_univ, Set.iUnion_true, subset_rfl]
      _ ≤ ∑ u ∈ (Finset.univ : Finset (Fin n)), (gaussianErMeasure n p q).real
            ({tStar : Fin n → EuclideanSpace ℝ (Fin 3) | R < ‖tStar u‖} ×ˢ
              (Set.univ : Set (erOmega n))) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _u ∈ (Finset.univ : Finset (Fin n)), 6 * (n : ℝ) ^ (-6 : ℝ) :=
          Finset.sum_le_sum fun u _ ↦ hterm u
      _ = (n : ℝ) * (6 * (n : ℝ) ^ (-6 : ℝ)) := by simp [Finset.card_univ]
      _ = 6 * (n : ℝ) ^ (-5 : ℝ) := by
          have hrp : (n : ℝ) * (n : ℝ) ^ (-6 : ℝ) = (n : ℝ) ^ (-5 : ℝ) := by
            conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
            rw [← Real.rpow_add hn_pos]; congr 1; norm_num
          rw [mul_left_comm, hrp]
  have hdeg_le_prob : (gaussianErMeasure n p q).real E_deg ≤ (n : ℝ) ^ (2 - c₀ ^ 2 / 64) := by
    let P_off : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
    have hP_card : (P_off.card : ℝ) ≤ (n : ℝ) ^ 2 := by
      have h1 : P_off.card ≤ (Finset.univ : Finset (Fin n × Fin n)).card :=
        Finset.card_filter_le _ _
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h1
      have h1R : (P_off.card : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at h1R
      rwa [← sq] at h1R
    have hsub : E_deg ⊆ ⋃ qPair ∈ P_off,
        (Set.univ ×ˢ
          {ω : erOmega n |
            ((goodCommonNeighborsFinset (erGraph ω) (erGoodEdges ω) qPair.1 qPair.2).card : ℝ) ≤
              ((n : ℝ) / 16) * (p : ℝ) ^ 2}) := by
      intro s ⟨u, v, huv, hle⟩
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ (u, v), huv⟩)
        ⟨Set.mem_univ _, hle⟩
    have hexp_le : Real.exp (-((n : ℝ) / 64) * (p : ℝ) ^ 2) ≤ (n : ℝ) ^ (-c₀ ^ 2 / 64) := by
      rw [Real.rpow_def_of_pos hn_pos, Real.exp_le_exp]
      linarith only [hnp2_ge]
    calc (gaussianErMeasure n p q).real E_deg
        ≤ (gaussianErMeasure n p q).real
            (⋃ qPair ∈ P_off, (Set.univ ×ˢ
              {ω : erOmega n |
                ((goodCommonNeighborsFinset (erGraph ω) (erGoodEdges ω) qPair.1 qPair.2).card : ℝ) ≤
                  ((n : ℝ) / 16) * (p : ℝ) ^ 2})) :=
            measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ ∑ qPair ∈ P_off, (gaussianErMeasure n p q).real
            (Set.univ ×ˢ
              {ω : erOmega n |
                ((goodCommonNeighborsFinset (erGraph ω) (erGoodEdges ω) qPair.1 qPair.2).card : ℝ) ≤
                  ((n : ℝ) / 16) * (p : ℝ) ^ 2}) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _qPair ∈ P_off, (n : ℝ) ^ (-c₀ ^ 2 / 64) := by
          refine Finset.sum_le_sum fun qPair hqPair ↦ ?_
          rw [measureReal_def, gaussianErMeasure_eq_prod, Measure.prod_prod, measure_univ, one_mul,
            ← measureReal_def]
          exact (gaussian_er_goodCommonNeighbors_lower_tail hn p q hq_ub
            (Finset.mem_filter.mp hqPair).2).trans hexp_le
      _ = (P_off.card : ℝ) * (n : ℝ) ^ (-c₀ ^ 2 / 64) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ (-c₀ ^ 2 / 64) :=
          mul_le_mul_of_nonneg_right hP_card (Real.rpow_pos_of_pos hn_pos _).le
      _ = (n : ℝ) ^ (2 - c₀ ^ 2 / 64) := by
          rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]
          congr 1; ring
  have hnet_le_prob : (gaussianErMeasure n p q).real E_net ≤
      253 * (n : ℝ) ^ (5 / 2 - c₀ ^ 2 / 256) := by
    let P_off : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
    have hP_card : (P_off.card : ℝ) ≤ (n : ℝ) ^ 2 := by
      have h1 : P_off.card ≤ (Finset.univ : Finset (Fin n × Fin n)).card :=
        Finset.card_filter_le _ _
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h1
      have h1R : (P_off.card : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at h1R
      rwa [← sq] at h1R
    have hN_le : (N : ℝ) ≤ 253 * Real.sqrt (n : ℝ) := by
      have hceil_lt : (N : ℝ) < 8 * Real.pi * (R + 4) + 1 := Nat.ceil_lt_add_one (by positivity)
      have hpi_lt : Real.pi < 315 / 100 := by linarith only [Real.pi_lt_d2]
      have hR4 : R + 4 ≤ 10 * S := by dsimp [R]; linarith only [hS_gt1]
      have hNS : (N : ℝ) ≤ 253 * S := by
        have h1 : 8 * Real.pi * (R + 4) < 252 * S := by
          nlinarith only [Real.pi_pos, hpi_lt, hR4, hS_pos]
        linarith only [hceil_lt, h1, hS_gt1]
      have hS_le_sqrtN : S ≤ Real.sqrt (n : ℝ) := by
        dsimp [S]
        exact Real.sqrt_le_sqrt (Real.log_le_sub_one_of_pos hn_pos |>.trans (by linarith only []))
      exact hNS.trans (mul_le_mul_of_nonneg_left hS_le_sqrtN (by norm_num))
    let PairEv : (Fin n × Fin n) → Fin N → Set ((Fin n → EuclideanSpace ℝ (Fin 3)) × erOmega n) :=
      fun qp ℓ ↦
        ⋃ K ∈ (Finset.univ.filter fun K : Finset (Fin n) ↦
          qp.1 ∉ K ∧ qp.2 ∉ K ∧ ((n : ℝ) / 16) * (p : ℝ) ^ 2 < (K.card : ℝ)),
          ({tStar : Fin n → EuclideanSpace ℝ (Fin 3) | tStar qp.1 ≠ tStar qp.2 ∧
            ((K.filter fun k ↦
              let b := pairOrthoBasis (tStar qp.1) (tStar qp.2)
              let φ : ℝ := 2 * Real.pi * (ℓ : ℝ) / (N : ℝ)
              Real.sqrt (⟪tStar k, b 1⟫_ℝ ^ 2 + ⟪tStar k, b 2⟫_ℝ ^ 2) ≤ 4 ∧
              1 / 4 ≤ |⟪tStar k - tStar qp.1, Real.sin φ • b 1 - Real.cos φ • b 2⟫_ℝ|).card : ℝ) ≤
              (K.card : ℝ) / 4} ×ˢ
          {ω : erOmega n | goodCommonNeighborsFinset (erGraph ω) (erGoodEdges ω) qp.1 qp.2 = K})
    have hsub_net : E_net ⊆ ⋃ qp ∈ P_off, ⋃ ℓ : Fin N, PairEv qp ℓ := by
      intro s ⟨u, v, huv, htuv, hK_gt, ℓ, hℓ⟩
      refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ (u, v), huv⟩) ?_
      refine Set.mem_iUnion.mpr ⟨ℓ, ?_⟩
      let K := goodCommonNeighborsFinset (erGraph s.2) (erGoodEdges s.2) u v
      refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ K,
        fun hu ↦ (mem_goodCommonNeighborsFinset _ _ _ _ _).mp hu |>.1.ne rfl,
        fun hv ↦ (mem_goodCommonNeighborsFinset _ _ _ _ _).mp hv |>.2.1.ne rfl, hK_gt⟩) ?_
      exact ⟨⟨htuv, hℓ⟩, rfl⟩
    have hPair_le : ∀ qp ∈ P_off, ∀ ℓ : Fin N,
        (gaussianErMeasure n p q).real (PairEv qp ℓ) ≤ (n : ℝ) ^ (-c₀ ^ 2 / 256) := by
      intro qp hqp ℓ
      have hqne : qp.1 ≠ qp.2 := (Finset.mem_filter.mp hqp).2
      let BigKs : Finset (Finset (Fin n)) := Finset.univ.filter fun K : Finset (Fin n) ↦
        qp.1 ∉ K ∧ qp.2 ∉ K ∧ ((n : ℝ) / 16) * (p : ℝ) ^ 2 < (K.card : ℝ)
      have hexp_K : ∀ K ∈ BigKs, Real.exp (-(K.card : ℝ) / 16) ≤ (n : ℝ) ^ (-c₀ ^ 2 / 256) := by
        intro K hK
        have hK_gt := (Finset.mem_filter.mp hK).2.2.2
        rw [Real.rpow_def_of_pos hn_pos, Real.exp_le_exp]
        linarith only [hnp2_ge, hK_gt]
      have hdisj_er : Set.PairwiseDisjoint (BigKs : Set (Finset (Fin n)))
          (fun K ↦ {ω : erOmega n |
            goodCommonNeighborsFinset (erGraph ω) (erGoodEdges ω) qp.1 qp.2 = K}) := by
        intro K₁ _ K₂ _ hne
        rw [Function.onFun, Set.disjoint_left]
        intro ω h1 h2
        exact hne (h1.symm.trans h2)
      have hsum_er_le1 : ∑ K ∈ BigKs, (erMeasure n p q).real
          {ω : erOmega n | goodCommonNeighborsFinset (erGraph ω) (erGoodEdges ω) qp.1 qp.2 = K} ≤
          1 := by
        rw [← measureReal_biUnion_finset hdisj_er (fun _ _ ↦ MeasurableSet.of_discrete)]
        calc (erMeasure n p q).real _ ≤ (erMeasure n p q).real Set.univ :=
              measureReal_mono (Set.subset_univ _)
          _ = 1 := by rw [measureReal_def, measure_univ, ENNReal.toReal_one]
      calc (gaussianErMeasure n p q).real (PairEv qp ℓ)
          ≤ ∑ K ∈ BigKs, (gaussianErMeasure n p q).real
              ({tStar : Fin n → EuclideanSpace ℝ (Fin 3) | tStar qp.1 ≠ tStar qp.2 ∧
                ((K.filter fun k ↦
                  let b := pairOrthoBasis (tStar qp.1) (tStar qp.2)
                  let φ : ℝ := 2 * Real.pi * (ℓ : ℝ) / (N : ℝ)
                  Real.sqrt (⟪tStar k, b 1⟫_ℝ ^ 2 + ⟪tStar k, b 2⟫_ℝ ^ 2) ≤ 4 ∧
                  1 / 4 ≤ |⟪tStar k - tStar qp.1,
                    Real.sin φ • b 1 - Real.cos φ • b 2⟫_ℝ|).card : ℝ) ≤
                  (K.card : ℝ) / 4} ×ˢ
              {ω : erOmega n |
                goodCommonNeighborsFinset (erGraph ω) (erGoodEdges ω) qp.1 qp.2 = K}) :=
              measureReal_biUnion_finset_le BigKs _
        _ = ∑ K ∈ BigKs, (gaussianCameraMeasure n).real
              {tStar : Fin n → EuclideanSpace ℝ (Fin 3) | tStar qp.1 ≠ tStar qp.2 ∧
                ((K.filter fun k ↦
                  let b := pairOrthoBasis (tStar qp.1) (tStar qp.2)
                  let φ : ℝ := 2 * Real.pi * (ℓ : ℝ) / (N : ℝ)
                  Real.sqrt (⟪tStar k, b 1⟫_ℝ ^ 2 + ⟪tStar k, b 2⟫_ℝ ^ 2) ≤ 4 ∧
                  1 / 4 ≤ |⟪tStar k - tStar qp.1,
                    Real.sin φ • b 1 - Real.cos φ • b 2⟫_ℝ|).card : ℝ) ≤
                  (K.card : ℝ) / 4} *
              (erMeasure n p q).real {ω : erOmega n |
                goodCommonNeighborsFinset (erGraph ω) (erGoodEdges ω) qp.1 qp.2 = K} := by
              refine Finset.sum_congr rfl fun K _ ↦ ?_
              rw [measureReal_def, gaussianErMeasure_eq_prod, Measure.prod_prod, ENNReal.toReal_mul,
                ← measureReal_def, ← measureReal_def]
        _ ≤ ∑ K ∈ BigKs, (n : ℝ) ^ (-c₀ ^ 2 / 256) *
              (erMeasure n p q).real {ω : erOmega n |
                goodCommonNeighborsFinset (erGraph ω) (erGoodEdges ω) qp.1 qp.2 = K} := by
              refine Finset.sum_le_sum fun K hK ↦ mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
              have hKm := (Finset.mem_filter.mp hK).2
              exact (pair_fixed_basis_prob_le K qp.1 qp.2 hqne hKm.1 hKm.2.1
                (2 * Real.pi * (ℓ : ℝ) / (N : ℝ))).trans (hexp_K K hK)
        _ = (n : ℝ) ^ (-c₀ ^ 2 / 256) * ∑ K ∈ BigKs,
              (erMeasure n p q).real {ω : erOmega n |
                goodCommonNeighborsFinset (erGraph ω) (erGoodEdges ω) qp.1 qp.2 = K} :=
              (Finset.mul_sum _ _ _).symm
        _ ≤ (n : ℝ) ^ (-c₀ ^ 2 / 256) * 1 :=
              mul_le_mul_of_nonneg_left hsum_er_le1 (Real.rpow_pos_of_pos hn_pos _).le
        _ = (n : ℝ) ^ (-c₀ ^ 2 / 256) := mul_one _
    calc (gaussianErMeasure n p q).real E_net
        ≤ (gaussianErMeasure n p q).real (⋃ qp ∈ P_off, ⋃ ℓ : Fin N, PairEv qp ℓ) :=
          measureReal_mono hsub_net (measure_ne_top _ _)
      _ ≤ ∑ qp ∈ P_off, (gaussianErMeasure n p q).real (⋃ ℓ : Fin N, PairEv qp ℓ) :=
          measureReal_biUnion_finset_le P_off _
      _ ≤ ∑ qp ∈ P_off, ∑ ℓ : Fin N, (gaussianErMeasure n p q).real (PairEv qp ℓ) :=
          Finset.sum_le_sum fun qp _ ↦ by
            simpa only [Finset.mem_univ, Set.iUnion_true] using
              measureReal_biUnion_finset_le (Finset.univ : Finset (Fin N)) (PairEv qp)
      _ ≤ ∑ qp ∈ P_off, ∑ _ℓ : Fin N, (n : ℝ) ^ (-c₀ ^ 2 / 256) :=
          Finset.sum_le_sum fun qp hqp ↦ Finset.sum_le_sum fun ℓ _ ↦ hPair_le qp hqp ℓ
      _ = (P_off.card : ℝ) * ((N : ℝ) * (n : ℝ) ^ (-c₀ ^ 2 / 256)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ 2 * ((253 * Real.sqrt (n : ℝ)) * (n : ℝ) ^ (-c₀ ^ 2 / 256)) := by
          refine mul_le_mul hP_card (mul_le_mul_of_nonneg_right hN_le
            (Real.rpow_pos_of_pos hn_pos _).le) (by positivity) (by positivity)
      _ = 253 * (n : ℝ) ^ (5 / 2 - c₀ ^ 2 / 256) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (n : ℝ) 2]
          have hadd : (n : ℝ) ^ (2 : ℝ) * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-c₀ ^ 2 / 256)) =
              (n : ℝ) ^ (5 / 2 - c₀ ^ 2 / 256) := by
            rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1; ring
          linarith only [hadd]
  let E_all := E_coll ∪ (E_norm ∪ (E_deg ∪ E_net))
  have hE_all_meas : MeasurableSet E_all :=
    hE_coll_meas.union (hE_norm_meas.union (hE_deg_meas.union hE_net_meas))
  have hE_all_le : (gaussianErMeasure n p q).real E_all ≤
      6 * (n : ℝ) ^ (-5 : ℝ) + (n : ℝ) ^ (2 - c₀ ^ 2 / 64) +
        253 * (n : ℝ) ^ (5 / 2 - c₀ ^ 2 / 256) := by
    have hu1 := measureReal_union_le (μ := gaussianErMeasure n p q)
      E_coll (E_norm ∪ (E_deg ∪ E_net))
    have hu2 := measureReal_union_le (μ := gaussianErMeasure n p q) E_norm (E_deg ∪ E_net)
    have hu3 := measureReal_union_le (μ := gaussianErMeasure n p q) E_deg E_net
    linarith only [hu1, hu2, hu3, hcoll_zero, hnorm_le_prob, hdeg_le_prob, hnet_le_prob]
  have hcompl_eq : (gaussianErMeasure n p q).real E_allᶜ =
      1 - (gaussianErMeasure n p q).real E_all := by
    rw [measureReal_compl hE_all_meas, measureReal_def, measure_univ, ENNReal.toReal_one]
  have hcompl_ge : 1 - 6 * (n : ℝ) ^ (-5 : ℝ) - (n : ℝ) ^ (2 - c₀ ^ 2 / 64) -
      253 * (n : ℝ) ^ (5 / 2 - c₀ ^ 2 / 256) ≤
      (gaussianErMeasure n p q).real E_allᶜ := by linarith only [hE_all_le, hcompl_eq]
  refine ⟨hw_eq ▸ hE_all_meas.compl, hw_eq ▸ hcompl_ge, ?_⟩
  intro s hs
  rw [hw_eq] at hs
  have hnot_coll : ∀ u v : Fin n, u ≠ v → s.1 u ≠ s.1 v := fun u v huv heq ↦
    hs (Or.inl ⟨u, v, huv, heq⟩)
  have hnorm_ok : ∀ u : Fin n, ‖s.1 u‖ ≤ R := fun u ↦ by
    by_contra hlt
    exact hs (Or.inr (Or.inl ⟨u, lt_of_not_ge hlt⟩))
  have hK_gt : ∀ u v : Fin n, u ≠ v →
      ((n : ℝ) / 16) * (p : ℝ) ^ 2 <
        ((goodCommonNeighborsFinset (erGraph s.2) (erGoodEdges s.2) u v).card : ℝ) := by
    intro u v huv
    by_contra hle
    exact hs (Or.inr (Or.inr (Or.inl ⟨u, v, huv, le_of_not_gt hle⟩)))
  have hK_ne : ∀ u v : Fin n, u ≠ v →
      (goodCommonNeighborsFinset (erGraph s.2) (erGoodEdges s.2) u v).Nonempty := by
    intro u v huv
    have hgt := hK_gt u v huv
    have hpos : (0 : ℝ) <
        ((goodCommonNeighborsFinset (erGraph s.2) (erGoodEdges s.2) u v).card : ℝ) :=
      lt_of_le_of_lt (by positivity) hgt
    exact Finset.card_pos.mp (by exact_mod_cast hpos)
  refine ⟨hnot_coll, hK_ne, fun γ hγ_symm hγ_norm hγ_good hγ_bad hEb_ne ↦ ?_⟩
  refine le_minCleanWedgeRatio_of_forall (erGraph s.2) (erGoodEdges s.2)
    ((erGraph s.2).edgeFinset \ erGoodEdges s.2) s.1 γ hγ_symm hEb_ne fun u v huv_eb ↦ ?_
  have huv_adj : (erGraph s.2).Adj u v :=
    (erGraph s.2).mem_edgeFinset.mp (Finset.mem_sdiff.mp huv_eb).1
  have huv_ne : u ≠ v := huv_adj.ne
  have hnet_uv : ∀ ℓ : Fin N,
      ((goodCommonNeighborsFinset (erGraph s.2) (erGoodEdges s.2) u v).card : ℝ) / 4 <
        (((goodCommonNeighborsFinset (erGraph s.2) (erGoodEdges s.2) u v).filter fun k ↦
          let b := pairOrthoBasis (s.1 u) (s.1 v)
          let φ : ℝ := 2 * Real.pi * (ℓ : ℝ) / (N : ℝ)
          Real.sqrt (⟪s.1 k, b 1⟫_ℝ ^ 2 + ⟪s.1 k, b 2⟫_ℝ ^ 2) ≤ 4 ∧
          1 / 4 ≤ |⟪s.1 k - s.1 u, Real.sin φ • b 1 - Real.cos φ • b 2⟫_ℝ|).card : ℝ) := by
    intro ℓ
    by_contra hle
    exact hs (Or.inr (Or.inr (Or.inr ⟨u, v, huv_ne, hnot_coll u v huv_ne, hK_gt u v huv_ne, ℓ,
      le_of_not_gt hle⟩)))
  exact cleanWedge_lower_bound_of_witnesses hn hnot_coll hnorm_ok huv_ne
    (hγ_norm u v huv_adj) (hγ_bad u v huv_eb) hγ_good (hK_ne u v huv_ne) hnet_uv

/-- **Derived Gaussian Clean-Wedge Separation Bound (`eq:c-well`, `main.tex:631–645`)**:
on the joint product space `gaussianErMeasure n p q` of i.i.d. standard 3D Gaussian camera
locations $\mathbf{t}_i^* \sim \mathcal{N}(0, I_3)$ and the Erdős–Rényi + independent
edge-corruption graph `erMeasure n p q`, assuming `4 ≤ n`, `0 < c₀`,
`c₀ * (Real.log n) ^ (3 / 4) / Real.sqrt n ≤ p`, and `q ≤ 1 / 2`: with probability at least
`1 - 6 * n ^ (-5 : ℝ) - n ^ (2 - c₀ ^ 2 / 64) - 253 * n ^ (5 / 2 - c₀ ^ 2 / 256)`:
- all camera centers are pairwise distinct,
- every distinct pair has nonempty clean common neighbors `goodCommonNeighborsFinset`, and
- every compatible direction assignment `γ` satisfies
  `(1 / 300000 : ℝ) / Real.sqrt (Real.log n) ≤ minCleanWedgeRatio ...`. -/
theorem gaussian_er_minCleanWedgeRatio_ge {n : ℕ} (hn : 4 ≤ n) (p q : unitInterval)
    {c₀ : ℝ} (hc0 : 0 < c₀)
    (hp_lb : c₀ * (Real.log (n : ℝ)) ^ (3 / 4 : ℝ) / Real.sqrt (n : ℝ) ≤ (p : ℝ))
    (hq_ub : (q : ℝ) ≤ 1 / 2) :
    1 - 6 * (n : ℝ) ^ (-5 : ℝ) - (n : ℝ) ^ (2 - c₀ ^ 2 / 64) -
        253 * (n : ℝ) ^ (5 / 2 - c₀ ^ 2 / 256) ≤
      (gaussianErMeasure n p q).real
        {s | (∀ u v : Fin n, u ≠ v → s.1 u ≠ s.1 v) ∧
          (∀ u v : Fin n, u ≠ v →
            (goodCommonNeighborsFinset (erGraph s.2) (erGoodEdges s.2) u v).Nonempty) ∧
          ∀ (γ : Fin n → Fin n → EuclideanSpace ℝ (Fin 3))
            (hγ_symm : ∀ u v, γ v u = -γ u v),
            (∀ u v, (erGraph s.2).Adj u v → ‖γ u v‖ = 1) →
            (∀ u v, s(u, v) ∈ erGoodEdges s.2 → γ u v = groundTruthDir s.1 u v) →
            (∀ u v, s(u, v) ∈ (erGraph s.2).edgeFinset \ erGoodEdges s.2 →
              γ u v ≠ groundTruthDir s.1 u v) →
            ((erGraph s.2).edgeFinset \ erGoodEdges s.2).Nonempty →
            (1 / 300000 : ℝ) / Real.sqrt (Real.log (n : ℝ)) ≤
              minCleanWedgeRatio (erGraph s.2) (erGoodEdges s.2)
                ((erGraph s.2).edgeFinset \ erGoodEdges s.2) s.1 γ hγ_symm} := by
  have hspec := gaussian_er_witnessSet_spec hn p q hc0 hp_lb hq_ub
  exact hspec.2.1.trans (measureReal_mono hspec.2.2)

private lemma recoveryThreshold_mono_right' {C μ₁ μ₂ : ℝ} (hC : 0 < C) (hμ₁ : 0 < μ₁)
    (hμ : μ₁ ≤ μ₂) :
    recoveryThreshold C μ₁ ≤ recoveryThreshold C μ₂ := by
  have hμ₂ : 0 < μ₂ := lt_of_lt_of_le hμ₁ hμ
  rw [recoveryThreshold_eq_inv hC hμ₁, recoveryThreshold_eq_inv hC hμ₂]
  have hdiv : Real.exp 1 * C / μ₂ ≤ Real.exp 1 * C / μ₁ :=
    div_le_div_of_nonneg_left (by positivity) hμ₁ hμ
  have hprod : Real.exp 1 * C / μ₂ * (2 + Real.exp 1 * C / μ₂) ≤
      Real.exp 1 * C / μ₁ * (2 + Real.exp 1 * C / μ₁) :=
    mul_le_mul hdiv (by linarith only [hdiv]) (by positivity) (by positivity)
  have hden₂ : 0 < 1 + Real.exp 1 * C / μ₂ +
      Real.sqrt (Real.exp 1 * C / μ₂ * (2 + Real.exp 1 * C / μ₂)) := by positivity
  exact one_div_le_one_div_of_le hden₂ (by gcongr)

/-- **Gaussian + Erdős–Rényi Sample Complexity Recovery Threshold (Appendix B,
`main.tex:631–735`)**:
combines `gaussian_er_minCleanWedgeRatio_ge` (deriving $\mu \ge (1 / 300000) / \sqrt{\log n}$
directly from i.i.d. standard Gaussian camera locations $\mathbf{t}_i^* \sim \mathcal{N}(0, I_3)$,
without an exogenous lower bound on $\mu$) with `taab_erdos_renyi_sample_complexity` on the joint
product space `gaussianErMeasure n p q` to establish the Appendix B un-truncated $N_{ij}/G_{ij}$
recovery-threshold inequalities `eq:lambda_mu` ($\lambda \le 4 c_1 / \sqrt{\log n} <
\text{recoveryThreshold}(C_\alpha, \mu)$).

Note: Appendix B (`main.tex:631–735`) analyzes un-truncated `commonNeighborsFinset` ($N_{ij}$)
rather than T-AAB's truncated `wellShapedNeighborsFinset` ($C_{ij}(\alpha)$), while the un-truncated
clean-triangle angle condition of `exact_location_recovery_taab` fails with high probability under
i.i.d. standard Gaussian camera locations; accordingly, this theorem stops at the non-vacuous
probabilistic recovery-threshold guarantee established in Appendix B. -/
theorem gaussian_er_taab_exact_recovery_sample_complexity {n : ℕ} (hn : 4 ≤ n)
    (p q : unitInterval) {α c₀ c₁ : ℝ}
    (hα0 : 0 < α) (hαpi : α < Real.pi / 2)
    (hc0 : 0 < c₀)
    (hc1_lt : c₁ < (1 / 300000 : ℝ) / (12 * Real.exp 1 * stabilityConst α))
    (hp_lb : c₀ * (Real.log (n : ℝ)) ^ (3 / 4 : ℝ) / Real.sqrt (n : ℝ) ≤ (p : ℝ))
    (hq_ub : (q : ℝ) ≤ c₁ / Real.sqrt (Real.log (n : ℝ))) :
    1 - 6 * (n : ℝ) ^ (-5 : ℝ) - (n : ℝ) ^ (2 - c₀ ^ 2 / 64) -
        253 * (n : ℝ) ^ (5 / 2 - c₀ ^ 2 / 256) -
        3 * (n : ℝ) ^ (2 - min (c₁ / 6) (1 / 24) * c₀ ^ 2) ≤
      (gaussianErMeasure n p q).real
        {s | (∀ u v : Fin n, u ≠ v → s.1 u ≠ s.1 v) ∧
          (∀ u v : Fin n, u ≠ v → (commonNeighborsFinset (erGraph s.2) u v).Nonempty) ∧
          (∀ u v : Fin n, u ≠ v →
            (goodCommonNeighborsFinset (erGraph s.2) (erGoodEdges s.2) u v).Nonempty) ∧
          maxBadNeighborRatio (erGraph s.2) (erGoodEdges s.2) ≤
            4 * c₁ / Real.sqrt (Real.log (n : ℝ)) ∧
          maxBadNeighborRatio (erGraph s.2) (erGoodEdges s.2) <
            recoveryThreshold (stabilityConst α)
              ((1 / 300000 : ℝ) / Real.sqrt (Real.log (n : ℝ))) ∧
          ∀ (γ : Fin n → Fin n → EuclideanSpace ℝ (Fin 3))
            (hγ_symm : ∀ u v, γ v u = -γ u v),
            (∀ u v, (erGraph s.2).Adj u v → ‖γ u v‖ = 1) →
            (∀ u v, s(u, v) ∈ erGoodEdges s.2 → γ u v = groundTruthDir s.1 u v) →
            (∀ u v, s(u, v) ∈ (erGraph s.2).edgeFinset \ erGoodEdges s.2 →
              γ u v ≠ groundTruthDir s.1 u v) →
            ((erGraph s.2).edgeFinset \ erGoodEdges s.2).Nonempty →
            ((1 / 300000 : ℝ) / Real.sqrt (Real.log (n : ℝ)) ≤
                minCleanWedgeRatio (erGraph s.2) (erGoodEdges s.2)
                  ((erGraph s.2).edgeFinset \ erGoodEdges s.2) s.1 γ hγ_symm ∧
              maxBadNeighborRatio (erGraph s.2) (erGoodEdges s.2) <
                recoveryThreshold (stabilityConst α)
                  (minCleanWedgeRatio (erGraph s.2) (erGoodEdges s.2)
                    ((erGraph s.2).edgeFinset \ erGoodEdges s.2) s.1 γ hγ_symm))} := by
  have h1_lt_log : 1 < Real.log (n : ℝ) := by
    have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) h3
  have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans h1_lt_log
  have hsqrt_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlog_pos
  have hsqrt_gt1 : 1 < Real.sqrt (Real.log (n : ℝ)) :=
    (Real.sqrt_one.symm ▸ Real.sqrt_lt_sqrt zero_le_one h1_lt_log)
  have hc1_nn : 0 ≤ c₁ :=
    (mul_nonneg q.2.1 hsqrt_pos.le).trans ((le_div_iff₀ hsqrt_pos).mp hq_ub)
  have hC_pos : 0 < stabilityConst α :=
    stabilityConst_pos hα0 (by linarith only [Real.pi_pos, hαpi])
  have hc1_ub : c₁ < 1 / 2 := by
    have hC2 : 2 < stabilityConst α := stabilityConst_gt_two hα0 hαpi
    have hexp1 : 2 < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    have hden : 1 < 12 * Real.exp 1 * stabilityConst α := by nlinarith only [hC2, hexp1]
    have h1 : (1 / 300000 : ℝ) / (12 * Real.exp 1 * stabilityConst α) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hden]
    exact hc1_lt.trans h1
  have hq_half : (q : ℝ) ≤ 1 / 2 := by
    calc (q : ℝ) ≤ c₁ / Real.sqrt (Real.log (n : ℝ)) := hq_ub
      _ ≤ c₁ / 1 := div_le_div_of_nonneg_left hc1_nn zero_lt_one hsqrt_gt1.le
      _ = c₁ := div_one _
      _ ≤ 1 / 2 := hc1_ub.le
  let cμ : ℝ := 1 / 300000
  let μ₀ : ℝ := cμ / Real.sqrt (Real.log (n : ℝ))
  have hcμ_pos : 0 < cμ := by norm_num
  have hμ₀_pos : 0 < μ₀ := div_pos hcμ_pos hsqrt_pos
  have hμ₀_high : μ₀ ≤ 1 := by
    dsimp [μ₀, cμ]; rw [div_le_one hsqrt_pos]; linarith only [hsqrt_gt1]
  obtain ⟨hW_meas, hW_prob, hW_sub⟩ := gaussian_er_witnessSet_spec hn p q hc0 hp_lb hq_half
  obtain ⟨hthr_lt, hER⟩ := taab_erdos_renyi_sample_complexity hn p q hα0 hαpi hcμ_pos (le_refl μ₀)
    hμ₀_high hc1_lt hc0.le hp_lb hq_ub
  let B_ER_snd : Set (erOmega n) :=
    {ω | ∀ u v : Fin n, u ≠ v →
      ((badCommonNeighborsFinset (erGraph ω) (erGoodEdges ω) u v).card : ℝ) <
        (4 * c₁ / Real.sqrt (Real.log (n : ℝ))) *
          ((commonNeighborsFinset (erGraph ω) u v).card : ℝ)}
  let B_ER : Set ((Fin n → EuclideanSpace ℝ (Fin 3)) × erOmega n) := Set.univ ×ˢ B_ER_snd
  have hB_ER_meas : MeasurableSet B_ER := MeasurableSet.univ.prod MeasurableSet.of_discrete
  have hB_ER_prob : 1 - 3 * (n : ℝ) ^ (2 - min (c₁ / 6) (1 / 24) * c₀ ^ 2) ≤
      (gaussianErMeasure n p q).real B_ER := by
    rw [measureReal_def, gaussianErMeasure_eq_prod, Measure.prod_prod, measure_univ, one_mul,
      ← measureReal_def]
    exact hER
  have hinter_prob :
      (gaussianErMeasure n p q).real (gaussianErWitnessSet n p) +
          (gaussianErMeasure n p q).real B_ER - 1 ≤
        (gaussianErMeasure n p q).real (gaussianErWitnessSet n p ∩ B_ER) := by
    have hunion := measureReal_union_le (μ := gaussianErMeasure n p q)
      (gaussianErWitnessSet n p)ᶜ B_ERᶜ
    have hABc : (gaussianErWitnessSet n p ∩ B_ER)ᶜ = (gaussianErWitnessSet n p)ᶜ ∪ B_ERᶜ :=
      Set.compl_inter _ _
    have hc_AB := measureReal_compl (μ := gaussianErMeasure n p q)
      (s := gaussianErWitnessSet n p ∩ B_ER) (hW_meas.inter hB_ER_meas)
    have hc_W := measureReal_compl (μ := gaussianErMeasure n p q)
      (s := gaussianErWitnessSet n p) hW_meas
    have hc_B := measureReal_compl (μ := gaussianErMeasure n p q) (s := B_ER) hB_ER_meas
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one] at hc_AB hc_W hc_B
    have hABc_m : (gaussianErMeasure n p q).real (gaussianErWitnessSet n p ∩ B_ER)ᶜ ≤
        (gaussianErMeasure n p q).real (gaussianErWitnessSet n p)ᶜ +
          (gaussianErMeasure n p q).real B_ERᶜ := by rwa [hABc]
    rw [measureReal_def, measureReal_def, measureReal_def] at hABc_m ⊢
    linarith only [hc_AB, hc_W, hc_B, hABc_m]
  have hinter_ge :
      1 - 6 * (n : ℝ) ^ (-5 : ℝ) - (n : ℝ) ^ (2 - c₀ ^ 2 / 64) -
          253 * (n : ℝ) ^ (5 / 2 - c₀ ^ 2 / 256) -
          3 * (n : ℝ) ^ (2 - min (c₁ / 6) (1 / 24) * c₀ ^ 2) ≤
        (gaussianErMeasure n p q).real (gaussianErWitnessSet n p ∩ B_ER) := by
    linarith only [hW_prob, hB_ER_prob, hinter_prob]
  refine hinter_ge.trans (measureReal_mono (fun s ⟨hsW, hsB⟩ ↦ ?_) (measure_ne_top _ _))
  have hsG := hW_sub hsW
  rcases hsG with ⟨htStar_inj, hgoodCN, hminCW⟩
  have hB_snd : ∀ u v : Fin n, u ≠ v →
      ((badCommonNeighborsFinset (erGraph s.2) (erGoodEdges s.2) u v).card : ℝ) <
        (4 * c₁ / Real.sqrt (Real.log (n : ℝ))) *
          ((commonNeighborsFinset (erGraph s.2) u v).card : ℝ) := hsB.2
  have hCN_ne : ∀ u v : Fin n, u ≠ v →
      (commonNeighborsFinset (erGraph s.2) u v).Nonempty := by
    intro u v huv
    have hlt := hB_snd u v huv
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    simp only [h_empty, Finset.card_empty, Nat.cast_zero, mul_zero] at hlt
    have h0 : (0 : ℝ) ≤
        ((badCommonNeighborsFinset (erGraph s.2) (erGoodEdges s.2) u v).card : ℝ) :=
      Nat.cast_nonneg _
    linarith only [hlt, h0]
  have hlam_ub : maxBadNeighborRatio (erGraph s.2) (erGoodEdges s.2) ≤
      4 * c₁ / Real.sqrt (Real.log (n : ℝ)) := by
    let u₀ : Fin n := ⟨0, by omega⟩
    let v₀ : Fin n := ⟨1, by omega⟩
    have h01 : u₀ ≠ v₀ := by simp [u₀, v₀, Fin.ext_iff]
    obtain ⟨k, hk⟩ := hCN_ne u₀ v₀ h01
    have hE : (erGraph s.2).edgeFinset.Nonempty :=
      ⟨s(u₀, k), (erGraph s.2).mem_edgeFinset.mpr ((mem_commonNeighborsFinset _ _ _ _).mp hk).1⟩
    refine maxBadNeighborRatio_le_of_forall (erGraph s.2) (erGoodEdges s.2) hE fun u v huv ↦ ?_
    have hne : u ≠ v := huv.ne
    have hcard_pos : (0 : ℝ) < ((commonNeighborsFinset (erGraph s.2) u v).card : ℝ) := by
      exact_mod_cast (hCN_ne u v hne).card_pos
    exact (div_le_iff₀ hcard_pos).mpr (hB_snd u v hne).le
  have hlam_lt : maxBadNeighborRatio (erGraph s.2) (erGoodEdges s.2) <
      recoveryThreshold (stabilityConst α) μ₀ :=
    lt_of_le_of_lt hlam_ub hthr_lt
  refine ⟨htStar_inj, hCN_ne, hgoodCN, hlam_ub, hlam_lt,
    fun γ hγ_symm hγ_norm hγ_good hγ_bad hEb_ne ↦ ?_⟩
  have hμ_ge := hminCW γ hγ_symm hγ_norm hγ_good hγ_bad hEb_ne
  have hthr_le : recoveryThreshold (stabilityConst α) μ₀ ≤
      recoveryThreshold (stabilityConst α)
        (minCleanWedgeRatio (erGraph s.2) (erGoodEdges s.2)
          ((erGraph s.2).edgeFinset \ erGoodEdges s.2) s.1 γ hγ_symm) :=
    recoveryThreshold_mono_right' hC_pos hμ₀_pos hμ_ge
  exact ⟨hμ_ge, lt_of_lt_of_le hlam_lt hthr_le⟩

/-- **Joint Non-Vacuity Witness for `gaussian_er_taab_exact_recovery_sample_complexity`**:
there exist explicit `n ≥ 4`, `p q : unitInterval`, `α ∈ (0, π / 2)`, `c₀ > 0`, and `c₁ > 0`
satisfying all hypotheses simultaneously with strictly positive joint success probability
`0 < 1 - 6 n^(-5) - n^(2 - c₀^2/64) - 253 n^(5/2 - c₀^2/256) - 3 n^(2 - min(c₁/6, 1/24) c₀^2)`. -/
theorem gaussian_er_complexity_nonvacuity_witness :
    ∃ (n : ℕ) (p q : unitInterval) (α c₀ c₁ : ℝ),
      4 ≤ n ∧
      0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧
      0 < (q : ℝ) ∧ (q : ℝ) < 1 ∧
      0 < α ∧ α < Real.pi / 2 ∧
      0 < c₀ ∧
      c₁ < (1 / 300000 : ℝ) / (12 * Real.exp 1 * stabilityConst α) ∧
      c₀ * (Real.log (n : ℝ)) ^ (3 / 4 : ℝ) / Real.sqrt (n : ℝ) ≤ (p : ℝ) ∧
      (q : ℝ) ≤ c₁ / Real.sqrt (Real.log (n : ℝ)) ∧
      0 < 1 - 6 * (n : ℝ) ^ (-5 : ℝ) - (n : ℝ) ^ (2 - c₀ ^ 2 / 64) -
          253 * (n : ℝ) ^ (5 / 2 - c₀ ^ 2 / 256) -
          3 * (n : ℝ) ^ (2 - min (c₁ / 6) (1 / 24) * c₀ ^ 2) ∧
      1 - 6 * (n : ℝ) ^ (-5 : ℝ) - (n : ℝ) ^ (2 - c₀ ^ 2 / 64) -
          253 * (n : ℝ) ^ (5 / 2 - c₀ ^ 2 / 256) -
          3 * (n : ℝ) ^ (2 - min (c₁ / 6) (1 / 24) * c₀ ^ 2) ≤
        (gaussianErMeasure n p q).real
          {s | (∀ u v : Fin n, u ≠ v → s.1 u ≠ s.1 v) ∧
            (∀ u v : Fin n, u ≠ v → (commonNeighborsFinset (erGraph s.2) u v).Nonempty) ∧
            (∀ u v : Fin n, u ≠ v →
              (goodCommonNeighborsFinset (erGraph s.2) (erGoodEdges s.2) u v).Nonempty) ∧
            maxBadNeighborRatio (erGraph s.2) (erGoodEdges s.2) ≤
              4 * c₁ / Real.sqrt (Real.log (n : ℝ)) ∧
            maxBadNeighborRatio (erGraph s.2) (erGoodEdges s.2) <
              recoveryThreshold (stabilityConst α)
                ((1 / 300000 : ℝ) / Real.sqrt (Real.log (n : ℝ))) ∧
            ∀ (γ : Fin n → Fin n → EuclideanSpace ℝ (Fin 3))
              (hγ_symm : ∀ u v, γ v u = -γ u v),
              (∀ u v, (erGraph s.2).Adj u v → ‖γ u v‖ = 1) →
              (∀ u v, s(u, v) ∈ erGoodEdges s.2 → γ u v = groundTruthDir s.1 u v) →
              (∀ u v, s(u, v) ∈ (erGraph s.2).edgeFinset \ erGoodEdges s.2 →
                γ u v ≠ groundTruthDir s.1 u v) →
              ((erGraph s.2).edgeFinset \ erGoodEdges s.2).Nonempty →
              ((1 / 300000 : ℝ) / Real.sqrt (Real.log (n : ℝ)) ≤
                  minCleanWedgeRatio (erGraph s.2) (erGoodEdges s.2)
                    ((erGraph s.2).edgeFinset \ erGoodEdges s.2) s.1 γ hγ_symm ∧
                maxBadNeighborRatio (erGraph s.2) (erGoodEdges s.2) <
                  recoveryThreshold (stabilityConst α)
                    (minCleanWedgeRatio (erGraph s.2) (erGoodEdges s.2)
                      ((erGraph s.2).edgeFinset \ erGoodEdges s.2) s.1 γ hγ_symm))} := by
  let n : ℕ := 2 ^ 60; let α : ℝ := Real.pi / 3
  let c₀ : ℝ := 60000; let c₁ : ℝ := 1 / (10 ^ 8 : ℝ)
  have hn4 : 4 ≤ n := by norm_num [n]
  have hα0 : 0 < α := by positivity
  have hαpi : α < Real.pi / 2 := by dsimp [α]; linarith only [Real.pi_pos]
  have hC_eq : stabilityConst α = 20 / 3 := by
    rw [stabilityConst_def]; dsimp [α]
    rw [Real.sin_pi_div_three, Real.cos_pi_div_three,
      show 5 - 4 * (1 / 2 : ℝ) ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hlog2_lo : (1 / 2 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 < (4 / 5 : ℝ) := by linarith only [Real.log_two_lt_d9]
  have hn_cast : (n : ℝ) = (2 : ℝ) ^ 60 := by dsimp [n]; norm_num
  have hL_eq : Real.log (n : ℝ) = 60 * Real.log 2 := by rw [hn_cast, Real.log_pow]; norm_num
  set L : ℝ := Real.log (n : ℝ)
  have hL_lo : (30 : ℝ) < L := by rw [hL_eq]; linarith only [hlog2_lo]
  have hL_hi : L < 48 := by rw [hL_eq]; linarith only [hlog2_hi]
  set S : ℝ := Real.sqrt L
  have hS_lo : (5 : ℝ) < S := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith only [hL_lo])
  set R : ℝ := L ^ (3 / 4 : ℝ)
  let pVal : ℝ := c₀ * R / Real.sqrt (n : ℝ)
  have hsqrt_n_eq : Real.sqrt (n : ℝ) = (2 : ℝ) ^ 30 := by
    rw [hn_cast, show (2 : ℝ) ^ 60 = ((2 : ℝ) ^ 30) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hp_pos : 0 < pVal := by dsimp [pVal, R, c₀]; positivity
  have hp_lt_one : pVal < 1 := by
    have hR_le_L : R ≤ L := (Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_lo])
      (by norm_num : (3 / 4 : ℝ) ≤ 1)).trans (Real.rpow_one L).le
    have hnum_lt : c₀ * R < (2 : ℝ) ^ 30 := by
      have h230 : (60000 : ℝ) * 48 < (2 : ℝ) ^ 30 := by norm_num
      dsimp [c₀]; nlinarith only [hR_le_L, hL_hi, h230]
    dsimp [pVal]; rw [hsqrt_n_eq, div_lt_one (by positivity)]; exact hnum_lt
  let p : unitInterval := ⟨pVal, ⟨hp_pos.le, hp_lt_one.le⟩⟩
  let qVal : ℝ := c₁ / S
  have hq_pos : 0 < qVal := by dsimp [qVal, c₁, S]; positivity
  have hq_lt_one : qVal < 1 := by
    have hq_lt : (1 / 10 ^ 8 : ℝ) < S := by linarith only [hS_lo]
    dsimp [qVal, c₁]; exact (div_lt_one (by linarith only [hS_lo])).mpr hq_lt
  let q : unitInterval := ⟨qVal, ⟨hq_pos.le, hq_lt_one.le⟩⟩
  have hc0 : 0 < c₀ := by norm_num [c₀]
  have hc1_lt : c₁ < (1 / 300000 : ℝ) / (12 * Real.exp 1 * stabilityConst α) := by
    rw [hC_eq, lt_div_iff₀ (by positivity : 0 < 12 * Real.exp 1 * (20 / 3 : ℝ))]
    dsimp [c₁]; linarith only [Real.exp_one_lt_three]
  have hp_lb : c₀ * (Real.log (n : ℝ)) ^ (3 / 4 : ℝ) / Real.sqrt (n : ℝ) ≤ (p : ℝ) := le_rfl
  have hq_ub : (q : ℝ) ≤ c₁ / Real.sqrt (Real.log (n : ℝ)) := le_rfl
  have hsample := gaussian_er_taab_exact_recovery_sample_complexity hn4 p q hα0 hαpi hc0
    hc1_lt hp_lb hq_ub
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by rw [hn_cast]; norm_num
  have hrp5 : (n : ℝ) ^ (-5 : ℝ) ≤ (n : ℝ) ^ (-4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
  have hrp64 : (n : ℝ) ^ (2 - c₀ ^ 2 / 64) ≤ (n : ℝ) ^ (-4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn_ge1 (by dsimp [c₀]; norm_num)
  have hrp256 : (n : ℝ) ^ (5 / 2 - c₀ ^ 2 / 256) ≤ (n : ℝ) ^ (-4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn_ge1 (by dsimp [c₀]; norm_num)
  have hrp_min : (n : ℝ) ^ (2 - min (c₁ / 6) (1 / 24) * c₀ ^ 2) = (n : ℝ) ^ (-4 : ℝ) := by
    rw [show (2 : ℝ) - min (c₁ / 6) (1 / 24) * c₀ ^ 2 = (-4 : ℝ) by dsimp [c₁, c₀]; norm_num]
  have hn_neg4 : (263 : ℝ) * (n : ℝ) ^ (-4 : ℝ) < 1 := by
    rw [show (-4 : ℝ) = ((-4 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg]
    dsimp [n]; norm_num
  have hpos_prob : 0 < 1 - 6 * (n : ℝ) ^ (-5 : ℝ) - (n : ℝ) ^ (2 - c₀ ^ 2 / 64) -
      253 * (n : ℝ) ^ (5 / 2 - c₀ ^ 2 / 256) -
      3 * (n : ℝ) ^ (2 - min (c₁ / 6) (1 / 24) * c₀ ^ 2) := by
    linarith only [hrp5, hrp64, hrp256, hrp_min, hn_neg4]
  exact ⟨n, p, q, α, c₀, c₁, hn4, hp_pos, hp_lt_one, hq_pos, hq_lt_one, hα0, hαpi, hc0,
    hc1_lt, hp_lb, hq_ub, hpos_prob, hsample⟩

end Papers.arxiv_2511_02329

end
