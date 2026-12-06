module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaegeun Song, Zhong Zheng, Bing Li,
   Lingzhou Xue, "Collapsing Categories for Regression with Mixed Predictors", arXiv:2511.06542
   (v1), https://arxiv.org/abs/2511.06542. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Moments.Covariance
public import Papers.arxiv_2511_06542.LinearIrrepresentable

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Moments.Variance

/-!
# Category Collapsing Consistency for Linear PVF-LASSO

Deterministic KKT recovery, finite-variance score bounds, and asymptotic category collapsing
consistency for pairwise vector fused LASSO (PVF-LASSO) in linear regression.

## Main declarations

- **Deterministic KKT recovery**:
  `pvfLinearEst_eq_collapseOp_of_kkt`, `kkt_mem_smul_sameGroupSubdiffSum_of_irrep`,
  `norm_reducedPvfEst_sub_le`, `deterministic_pvf_recovery`.
- **Asymptotic category collapsing consistency**:
  `totalSampleSize`, `prob_norm_adjoint_blockDesignOp_ge_le`,
  `tendsto_prob_norm_adjoint_blockDesignOp_gt_zero`,
  `theorem_category_collapsing_linear_case`, `theorem_category_collapsing_linear_case_iid`.
- **Non-vacuity benchmark witness**: `linearRecovery_benchmark_witness`.

## Source correspondence

Formalizes Section 2.4 of `arXiv:2511.06542`
(`Collapsing_Categories_for_Regression_with_Mixed_Predictors.tex`):
- Theorem 2.7 (Section 2.4): `deterministic_pvf_recovery`,
  `tendsto_prob_norm_adjoint_blockDesignOp_gt_zero`,
  `theorem_category_collapsing_linear_case`, `theorem_category_collapsing_linear_case_iid`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators InnerProductSpace Matrix.Norms.Frobenius NNReal Pointwise

namespace Papers.arxiv_2511_06542

/-! ### 0. Probability and linear-algebra helpers -/

section Helpers

private lemma tendsto_probReal_one_of_tendsto_compl_zero {Ω α : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {l : Filter α} {S : α → Set Ω}
    (ht : Tendsto (fun a ↦ P.real (S a)ᶜ) l (𝓝 0)) : Tendsto (fun a ↦ P.real (S a)) l (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun a ↦ 1 - P.real (S a)ᶜ) (h := fun _ ↦ (1 : ℝ)) ?_ tendsto_const_nhds ?_ ?_
  · simpa using tendsto_const_nhds.sub ht
  · intro a; have h := le_measureReal_sdiff (μ := P) (s₁ := Set.univ) (s₂ := (S a)ᶜ)
    rwa [probReal_univ, Set.sdiff_compl, Set.univ_inter] at h
  · intro a; exact (measureReal_mono (subset_univ (S a))).trans_eq probReal_univ

private lemma real_sq_le_of_coerc_and_bilinear {c s a b d : ℝ}
    (hc : 0 < c) (hs : 0 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hcoerc : c * a ^ 2 ≤ b ^ 2) (hbilin : b ^ 2 ≤ √s * a * d) : b ≤ √(s / c) * d := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · exact (le_antisymm (by nlinarith) hb).trans_le (by positivity)
  · have ha_le : a ≤ (√s / c) * d := by
      have h1 : c * a * a ≤ √s * d * a := by
        calc c * a * a = c * a ^ 2 := by ring
          _ ≤ b ^ 2 := hcoerc
          _ ≤ √s * a * d := hbilin
          _ = √s * d * a := by ring
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      linarith [mul_comm c a, le_of_mul_le_mul_right h1 ha_pos]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (div_nonneg hs hc.le)]
    calc b ^ 2 ≤ √s * a * d := hbilin
      _ ≤ √s * ((√s / c) * d) * d :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_le (Real.sqrt_nonneg s)) hd
      _ = (√s * √s / c) * d ^ 2 := by ring
      _ = (s / c) * d ^ 2 := by rw [Real.mul_self_sqrt hs]

private lemma norm_collapseOp_le {m s p : ℕ} (sizes : Fin s → ℕ) (hsum : ∑ u, sizes u = m)
    (γ : BlockVec s p) : ‖collapseOp (m := m) sizes γ‖ ≤ √(m : ℝ) * ‖γ‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), PiLp.norm_sq_eq_of_L2]
  calc ∑ i : Fin m, ‖collapseOp (m := m) sizes γ i‖ ^ 2
      = ∑ i : Fin m, ‖γ (groupIdx sizes hsum i)‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [collapseOp_apply sizes hsum]
    _ ≤ ∑ _ : Fin m, ‖γ‖ ^ 2 := Finset.sum_le_sum fun i _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (p := 2) γ _) 2
    _ = (m : ℝ) * ‖γ‖ ^ 2 := by simp

end Helpers

/-! ### 4. Deterministic KKT recovery -/

section DeterministicRecovery

private lemma neg_mem_sameGroupSubdiffSum {m s p : ℕ} {sizes : Fin s → ℕ} {z : BlockVec m p}
    (hz : z ∈ sameGroupSubdiffSum sizes) : -z ∈ sameGroupSubdiffSum sizes := by
  obtain ⟨α, hα, rfl⟩ := mem_sameGroupSubdiffSum_iff.1 hz
  refine mem_sameGroupSubdiffSum_iff.2 ⟨fun q ↦ -α q, fun q hq ↦ by simpa using hα q hq, ?_⟩
  rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun q _ ↦ by simp only [map_neg]; abel

private lemma neg_mem_smul_sameGroupSubdiffSum {m s p : ℕ} {sizes : Fin s → ℕ} {a : ℝ}
    {z : BlockVec m p} (hz : z ∈ a • sameGroupSubdiffSum sizes) :
    -z ∈ a • sameGroupSubdiffSum sizes := by
  obtain ⟨w, hw, rfl⟩ := hz
  exact ⟨-w, neg_mem_sameGroupSubdiffSum hw, by dsimp only; rw [← smul_neg]⟩

private lemma add₃_mem_sameGroupSubdiffSum {m s p : ℕ} {sizes : Fin s → ℕ}
    {a₁ a₂ a₃ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃) (hsum : a₁ + a₂ + a₃ ≤ 1)
    {z₁ z₂ z₃ : BlockVec m p} (hz₁ : z₁ ∈ a₁ • sameGroupSubdiffSum sizes)
    (hz₂ : z₂ ∈ a₂ • sameGroupSubdiffSum sizes) (hz₃ : z₃ ∈ a₃ • sameGroupSubdiffSum sizes) :
    z₁ + z₂ + z₃ ∈ sameGroupSubdiffSum sizes := by
  obtain ⟨w₁, hw₁, rfl⟩ := hz₁; obtain ⟨w₂, hw₂, rfl⟩ := hz₂; obtain ⟨w₃, hw₃, rfl⟩ := hz₃
  obtain ⟨α₁, hα₁, rfl⟩ := mem_sameGroupSubdiffSum_iff.1 hw₁
  obtain ⟨α₂, hα₂, rfl⟩ := mem_sameGroupSubdiffSum_iff.1 hw₂
  obtain ⟨α₃, hα₃, rfl⟩ := mem_sameGroupSubdiffSum_iff.1 hw₃
  refine mem_sameGroupSubdiffSum_iff.2
    ⟨fun q ↦ a₁ • α₁ q + a₂ • α₂ q + a₃ • α₃ q, fun q hq ↦ ?_, ?_⟩
  · calc ‖a₁ • α₁ q + a₂ • α₂ q + a₃ • α₃ q‖
        ≤ ‖a₁ • α₁ q + a₂ • α₂ q‖ + ‖a₃ • α₃ q‖ := norm_add_le _ _
      _ ≤ (‖a₁ • α₁ q‖ + ‖a₂ • α₂ q‖) + ‖a₃ • α₃ q‖ := add_le_add (norm_add_le _ _) le_rfl
      _ = a₁ * ‖α₁ q‖ + a₂ * ‖α₂ q‖ + a₃ * ‖α₃ q‖ := by
          rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg ha₁,
            Real.norm_of_nonneg ha₂, Real.norm_of_nonneg ha₃]
      _ ≤ a₁ * 1 + a₂ * 1 + a₃ * 1 := by nlinarith [hα₁ q hq, hα₂ q hq, hα₃ q hq]
      _ ≤ 1 := by linarith
  · simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by simp only [map_add, map_smul, smul_sub]; abel

/-- If `collapseOp sizes γHat` satisfies the KKT condition for the full unweighted PVF-LASSO
objective and `γHat` has pairwise distinct entries, then
`pvfLinearEst X Y l = collapseOp sizes γHat`. -/
theorem pvfLinearEst_eq_collapseOp_of_kkt {m s p : ℕ} {n : Fin m → ℕ} {sizes : Fin s → ℕ}
    (hsum : ∑ u, sizes u = m) {X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ}
    (hX : ∀ u, Function.Injective (X u).mulVec) (Y : RespVec n) {l : ℝ} (hl : 0 < l)
    {γHat : BlockVec s p} (hγHat : Pairwise (fun k r ↦ γHat k ≠ γHat r))
    (hkkt : 2 • (gramOp X (collapseOp sizes γHat) - (blockDesignOp X).adjoint Y) +
      l • betweenSubgrad sizes γHat ∈ l • sameGroupSubdiffSum sizes) :
    pvfLinearEst X Y l = collapseOp sizes γHat := by
  obtain ⟨z, hz, hz_eq⟩ := neg_mem_smul_sameGroupSubdiffSum hkkt; dsimp only at hz_eq
  obtain ⟨α, hα, rfl⟩ := mem_sameGroupSubdiffSum_iff.1 hz
  have hsub : -(2 • (gramOp X (collapseOp sizes γHat) - (blockDesignOp X).adjoint Y)) ∈
      TauCeti.subdifferential (innerₗ (BlockVec m p))
        (fun β ↦ (pairPenalty (fun _ _ ↦ l) β : EReal)) (collapseOp sizes γHat) := by
    rw [mem_subdifferential_pairPenalty_iff (fun _ _ _ ↦ hl.le)]
    let ξ : Fin m × Fin m → BlockVec m p := fun q ↦ if q ∈ activePairs sizes then
        blockEmbed q.1 (‖collapseOp sizes γHat q.1 - collapseOp sizes γHat q.2‖⁻¹ •
            (collapseOp sizes γHat q.1 - collapseOp sizes γHat q.2)) -
          blockEmbed q.2 (‖collapseOp sizes γHat q.1 - collapseOp sizes γHat q.2‖⁻¹ •
            (collapseOp sizes γHat q.1 - collapseOp sizes γHat q.2))
      else blockEmbed q.1 (α q) - blockEmbed q.2 (α q)
    refine ⟨ξ, fun q hq ↦ ?_, ?_⟩
    · by_cases hact : q ∈ activePairs sizes
      · have hne : collapseOp sizes γHat q.1 ≠ collapseOp sizes γHat q.2 := by
          rw [collapseOp_apply sizes hsum, collapseOp_apply sizes hsum]
          exact hγHat ((mem_activePairs_iff sizes hsum).1 hact).2
        rw [lemma_subdifferential_vecfuse, ite_eq_right hne]; dsimp only [ξ]; split_ifs; rfl
      · have hinact : q ∈ inactivePairs sizes :=
          (Finset.mem_union.1
            (activePairs_union_inactivePairs (m := m) sizes ▸ hq)).resolve_left hact
        have heq : collapseOp sizes γHat q.1 = collapseOp sizes γHat q.2 := by
          rw [collapseOp_apply sizes hsum, collapseOp_apply sizes hsum,
            ((mem_inactivePairs_iff sizes hsum).1 hinact).2]
        rw [lemma_subdifferential_vecfuse, ite_eq_left heq]
        have hξ_eq : ξ q = blockEmbed q.1 (α q) - blockEmbed q.2 (α q) := by
          dsimp only [ξ]; split_ifs; rfl
        rw [hξ_eq, mem_activeSubdiffSet_iff]; exact ⟨α q, hα q hinact, rfl⟩
    · rw [← activePairs_union_inactivePairs (m := m) sizes,
        Finset.sum_union (disjoint_activePairs_inactivePairs sizes)]
      have hsum_act : ∑ q ∈ activePairs sizes, l • ξ q = l • betweenSubgrad sizes γHat := by
        rw [betweenSubgrad_def, Finset.smul_sum]
        refine Finset.sum_congr rfl fun q hq ↦ ?_; dsimp only [ξ]; split_ifs; rfl
      have hsum_inact : ∑ q ∈ inactivePairs sizes, l • ξ q =
          l • ∑ q ∈ inactivePairs sizes, (blockEmbed q.1 (α q) - blockEmbed q.2 (α q)) := by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hnot : q ∉ activePairs sizes := fun h ↦
          Finset.disjoint_left.1 (disjoint_activePairs_inactivePairs sizes) h hq
        dsimp only [ξ]; split_ifs; rfl
      rw [hsum_act, hsum_inact, hz_eq]; abel
  exact (eq_pvfLinearEst_of_isMinOn hX Y hl.le
    ((isMinOn_unweightedPvfObj_iff X Y hl.le).2 hsub)).symm

/-- Decomposition of the KKT residual into the irrepresentable vector, subgradient perturbation,
and noise score terms. -/
theorem kkt_mem_smul_sameGroupSubdiffSum_of_irrep {m s p : ℕ} {n : Fin m → ℕ} {sizes : Fin s → ℕ}
    (hpos : ∀ u, 0 < sizes u) (hsum : ∑ u, sizes u = m)
    {X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ}
    (hX : ∀ u, Function.Injective (X u).mulVec) {β₀ : BlockVec m p} {γ₀ : BlockVec s p}
    (hβ₀ : β₀ = collapseOp sizes γ₀) {ε : RespVec n} {Y : RespVec n}
    (hY : Y = blockDesignOp X β₀ + ε) {l : ℝ} (hl : 0 < l) {η : ℝ}
    (hη_pos : 0 < η) (hη_lt : η < 1)
    (hirrep : irrepVector X sizes γ₀ ∈ (1 - η) • sameGroupSubdiffSum sizes)
    (hγHat : Pairwise (fun k r ↦ reducedPvfEst sizes X Y l k ≠ reducedPvfEst sizes X Y l r))
    (hnoise : ‖(2 / l) • (gramOp X (collapseOp sizes (linMapInv (reducedGramOp X sizes)
        ((collapseOp (m := m) sizes).adjoint ((blockDesignOp X).adjoint ε)))) -
      (blockDesignOp X).adjoint ε)‖ ≤ η / 2)
    (hdiff : ‖gramOp X (collapseOp sizes (linMapInv (reducedGramOp X sizes)
        ((collapseOp (m := m) sizes).adjoint
          (betweenSubgrad (m := m) sizes (reducedPvfEst sizes X Y l) -
            betweenSubgrad (m := m) sizes γ₀)))) -
      (betweenSubgrad (m := m) sizes (reducedPvfEst sizes X Y l) -
        betweenSubgrad (m := m) sizes γ₀)‖ ≤ η / 2) :
    2 • (gramOp X (collapseOp sizes (reducedPvfEst sizes X Y l)) - (blockDesignOp X).adjoint Y) +
      l • betweenSubgrad sizes (reducedPvfEst sizes X Y l) ∈ l • sameGroupSubdiffSum sizes := by
  let γHat := reducedPvfEst sizes X Y l; let A := collapseOp (m := m) (p := p) sizes
  let M := reducedGramOp X sizes; let M_inv := linMapInv M
  let vHat := betweenSubgrad (m := m) sizes γHat; let v₀ := betweenSubgrad (m := m) sizes γ₀
  let s_ε := (blockDesignOp X).adjoint ε; have hM_bij := bijective_reducedGramOp hpos hsum hX
  have hnorm_eq := reducedPvfEst_normal_eq hpos hsum hX Y hl.le hγHat
  have hY_rew : gramOp X (A γHat) - (blockDesignOp X).adjoint Y =
      gramOp X (A (γHat - γ₀)) - s_ε := by
    rw [hY, hβ₀, map_add, sub_add_eq_sub_sub, map_sub, map_sub, gramOp_def]
    simp only [LinearMap.comp_apply]; abel
  have hM_app : ∀ v, A.adjoint (gramOp X (A v)) = M v := fun v ↦ by
    dsimp only [M, A]; rw [reducedGramOp_def]; rfl
  have hM_diff : (2 : ℝ) • M (γHat - γ₀) = (2 : ℝ) • A.adjoint s_ε - l • A.adjoint vHat := by
    have h1 : A.adjoint (2 • (gramOp X (A γHat) - (blockDesignOp X).adjoint Y) + l • vHat) = 0 := by
      simpa [A, vHat, γHat] using hnorm_eq
    rw [hY_rew, map_add, map_nsmul, map_smul, map_sub, hM_app] at h1
    simp only [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, smul_sub] at h1
    exact eq_of_sub_eq_zero (by rw [← h1]; abel)
  have hγ_diff : (2 : ℝ) • (γHat - γ₀) =
      (2 : ℝ) • M_inv (A.adjoint s_ε) - l • M_inv (A.adjoint vHat) := by
    have h1 := congrArg M_inv hM_diff
    rw [map_smul, linMapInv_apply_apply hM_bij, map_sub, map_smul, map_smul] at h1; exact h1
  let z_noise := (2 / l) • (gramOp X (A (M_inv (A.adjoint s_ε))) - s_ε)
  let z_diff := gramOp X (A (M_inv (A.adjoint (vHat - v₀)))) - (vHat - v₀)
  have hker_noise : A.adjoint z_noise = 0 := by
    dsimp only [z_noise]; rw [map_smul, map_sub, hM_app]
    rw [apply_linMapInv_apply hM_bij, sub_self, smul_zero]
  have hker_diff : A.adjoint z_diff = 0 := by
    dsimp only [z_diff]; rw [map_sub, hM_app]
    rw [apply_linMapInv_apply hM_bij, sub_self]
  have hsum_mem : -(irrepVector X sizes γ₀) + (-z_diff) + z_noise ∈ sameGroupSubdiffSum sizes :=
    add₃_mem_sameGroupSubdiffSum (by linarith) (by linarith) (by linarith) (by linarith)
      (neg_mem_smul_sameGroupSubdiffSum hirrep)
      (neg_mem_smul_sameGroupSubdiffSum
        (closedBall_inter_orth_subset_sameGroupSubdiffSum sizes hsum (by linarith) hker_diff hdiff))
      (closedBall_inter_orth_subset_sameGroupSubdiffSum sizes hsum (by linarith) hker_noise hnoise)
  have hW_eq : 2 • (gramOp X (A γHat) - (blockDesignOp X).adjoint Y) + l • vHat =
      l • (-(irrepVector X sizes γ₀) + (-z_diff) + z_noise) := by
    have hA2 : (2 : ℝ) • gramOp X (A (γHat - γ₀)) =
        gramOp X (A ((2 : ℝ) • (γHat - γ₀))) := by rw [map_smul, map_smul]
    have hv_split : M_inv (A.adjoint vHat) =
        M_inv (A.adjoint v₀) + M_inv (A.adjoint (vHat - v₀)) := by
      rw [← map_add, ← map_add, add_sub_cancel]
    have hv_eq : vHat = v₀ + (vHat - v₀) := (add_sub_cancel v₀ vHat).symm
    rw [hY_rew, ← Nat.cast_smul_eq_nsmul ℝ 2, Nat.cast_ofNat, smul_sub, hA2, hγ_diff,
      map_sub, map_smul, map_smul, map_sub, map_smul, map_smul, hv_split, map_add, map_add]
    nth_rw 2 [hv_eq]; rw [irrepVector_def]
    simp only [z_diff, z_noise, smul_add, smul_neg, smul_sub, smul_smul,
      mul_div_cancel₀ _ hl.ne', irrepProj_def]; module
  rw [hW_eq]; exact Set.smul_mem_smul_set hsum_mem

/-- Estimation error bound for the reduced PVF-LASSO estimator `reducedPvfEst sizes X Y l`. -/
theorem norm_reducedPvfEst_sub_le {m s p : ℕ} {n : Fin m → ℕ} {sizes : Fin s → ℕ}
    (hpos : ∀ u, 0 < sizes u) (hsum : ∑ u, sizes u = m)
    {X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ}
    (hX : ∀ u, Function.Injective (X u).mulVec) {β₀ : BlockVec m p} {γ₀ : BlockVec s p}
    (hβ₀ : β₀ = collapseOp sizes γ₀) {ε : RespVec n} {Y : RespVec n}
    (hY : Y = blockDesignOp X β₀ + ε) {l : ℝ} (hl : 0 ≤ l)
    {c_gram : ℝ} (hc_gram : 0 < c_gram)
    (hcoerc : ∀ γ : BlockVec s p, c_gram * ‖γ‖ ^ 2 ≤ ‖blockDesignOp X (collapseOp sizes γ)‖ ^ 2) :
    ‖reducedPvfEst sizes X Y l - γ₀‖ ≤
      (2 * √(m : ℝ) * ‖(blockDesignOp X).adjoint ε‖ +
        2 * ((orderedPairs m).card : ℝ) * l) / c_gram := by
  let γHat := reducedPvfEst sizes X Y l
  have hmin : unweightedPvfObj X Y l (collapseOp (m := m) sizes γHat) ≤
      unweightedPvfObj X Y l (collapseOp (m := m) sizes γ₀) :=
    reducedPvfEst_isMinOn hpos hsum hX Y hl (Set.mem_univ γ₀)
  rw [unweightedPvfObj_eq_norm_sq_add, unweightedPvfObj_eq_norm_sq_add] at hmin
  have hy0 : Y - blockDesignOp X (collapseOp (m := m) sizes γ₀) = ε := by rw [hY, hβ₀]; abel
  have hyHat : Y - blockDesignOp X (collapseOp (m := m) sizes γHat) =
      ε - blockDesignOp X (collapseOp (m := m) sizes (γHat - γ₀)) := by
    rw [hY, hβ₀, map_sub, map_sub]; abel
  rw [hy0, hyHat, norm_sub_sq_real] at hmin
  have hinner : ⟪ε, blockDesignOp X (collapseOp (m := m) sizes (γHat - γ₀))⟫_ℝ ≤
      √(m : ℝ) * ‖(blockDesignOp X).adjoint ε‖ * ‖γHat - γ₀‖ := by
    rw [← LinearMap.adjoint_inner_left]
    calc ⟪(blockDesignOp X).adjoint ε, collapseOp (m := m) sizes (γHat - γ₀)⟫_ℝ
        ≤ ‖(blockDesignOp X).adjoint ε‖ * ‖collapseOp (m := m) sizes (γHat - γ₀)‖ :=
          real_inner_le_norm _ _
      _ ≤ ‖(blockDesignOp X).adjoint ε‖ * (√(m : ℝ) * ‖γHat - γ₀‖) :=
          mul_le_mul_of_nonneg_left (norm_collapseOp_le sizes hsum _) (norm_nonneg _)
      _ = √(m : ℝ) * ‖(blockDesignOp X).adjoint ε‖ * ‖γHat - γ₀‖ := by ring
  have hpen : pairPenalty (fun _ _ ↦ l) (collapseOp (m := m) sizes γ₀) -
      pairPenalty (fun _ _ ↦ l) (collapseOp (m := m) sizes γHat) ≤
      2 * ((orderedPairs m).card : ℝ) * l * ‖γHat - γ₀‖ := by
    rw [pairPenalty_def, pairPenalty_def, ← Finset.sum_sub_distrib]
    calc ∑ q ∈ orderedPairs m,
          (l * pairNorm q.1 q.2 (collapseOp (m := m) sizes γ₀) -
            l * pairNorm q.1 q.2 (collapseOp (m := m) sizes γHat))
        ≤ ∑ _ ∈ orderedPairs m, (2 * l * ‖γHat - γ₀‖) := by
          refine Finset.sum_le_sum fun q _ ↦ ?_
          rw [← mul_sub, pairNorm_apply, pairNorm_apply]
          have htri : ‖collapseOp (m := m) sizes γ₀ q.1 - collapseOp sizes γ₀ q.2‖ -
              ‖collapseOp (m := m) sizes γHat q.1 - collapseOp sizes γHat q.2‖ ≤
              2 * ‖γHat - γ₀‖ := by
            have heq : (collapseOp (m := m) sizes γ₀ q.1 - collapseOp sizes γ₀ q.2) -
                (collapseOp (m := m) sizes γHat q.1 - collapseOp sizes γHat q.2) =
                collapseOp (m := m) sizes (γ₀ - γHat) q.1 - collapseOp sizes (γ₀ - γHat) q.2 := by
              simp only [map_sub, PiLp.sub_apply]; abel
            calc _ ≤ ‖(collapseOp (m := m) sizes γ₀ q.1 - collapseOp sizes γ₀ q.2) -
                    (collapseOp (m := m) sizes γHat q.1 - collapseOp sizes γHat q.2)‖ :=
                  norm_sub_norm_le _ _
              _ = ‖collapseOp (m := m) sizes (γ₀ - γHat) q.1 -
                    collapseOp sizes (γ₀ - γHat) q.2‖ := by rw [heq]
              _ ≤ ‖collapseOp (m := m) sizes (γ₀ - γHat) q.1‖ +
                    ‖collapseOp (m := m) sizes (γ₀ - γHat) q.2‖ := norm_sub_le _ _
              _ = ‖(γ₀ - γHat) (groupIdx sizes hsum q.1)‖ +
                    ‖(γ₀ - γHat) (groupIdx sizes hsum q.2)‖ := by
                  rw [collapseOp_apply sizes hsum, collapseOp_apply sizes hsum]
              _ ≤ ‖γ₀ - γHat‖ + ‖γ₀ - γHat‖ :=
                  add_le_add (PiLp.norm_apply_le (p := 2) _ _) (PiLp.norm_apply_le (p := 2) _ _)
              _ = 2 * ‖γHat - γ₀‖ := by rw [norm_sub_rev]; ring
          calc l * (‖collapseOp (m := m) sizes γ₀ q.1 - collapseOp sizes γ₀ q.2‖ -
                ‖collapseOp (m := m) sizes γHat q.1 - collapseOp sizes γHat q.2‖)
              ≤ l * (2 * ‖γHat - γ₀‖) := mul_le_mul_of_nonneg_left htri hl
            _ = 2 * l * ‖γHat - γ₀‖ := by ring
      _ = 2 * ((orderedPairs m).card : ℝ) * l * ‖γHat - γ₀‖ := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hquad := hcoerc (γHat - γ₀)
  have hcomb : c_gram * ‖γHat - γ₀‖ ^ 2 ≤
      (2 * √(m : ℝ) * ‖(blockDesignOp X).adjoint ε‖ +
        2 * ((orderedPairs m).card : ℝ) * l) * ‖γHat - γ₀‖ := by linarith
  by_cases h0 : γHat - γ₀ = 0
  · rw [h0, norm_zero]; positivity
  · have hpos_norm : 0 < ‖γHat - γ₀‖ := norm_pos_iff.2 h0
    rw [le_div_iff₀ hc_gram]
    exact le_of_mul_le_mul_right (by linarith [sq (‖γHat - γ₀‖)]) hpos_norm

private lemma norm_gramOp_le_of_op_bound {m p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) {C_op : ℝ} (hC_op : 0 ≤ C_op)
    (hop : ∀ β : BlockVec m p, ‖blockDesignOp X β‖ ≤ C_op * ‖β‖) (β : BlockVec m p) :
    ‖gramOp X β‖ ≤ C_op * ‖blockDesignOp X β‖ := by
  by_cases hw : gramOp X β = 0
  · rw [hw, norm_zero]; exact mul_nonneg hC_op (norm_nonneg _)
  · have hw_pos : 0 < ‖gramOp X β‖ := norm_pos_iff.2 hw
    have hsq : ‖gramOp X β‖ * ‖gramOp X β‖ ≤ (C_op * ‖blockDesignOp X β‖) * ‖gramOp X β‖ := by
      calc ‖gramOp X β‖ * ‖gramOp X β‖ = ‖gramOp X β‖ ^ 2 := (sq _).symm
        _ = ⟪gramOp X β, gramOp X β⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
        _ = ⟪blockDesignOp X (gramOp X β), blockDesignOp X β⟫_ℝ := by
            rw [gramOp_def, LinearMap.comp_apply, LinearMap.adjoint_inner_right]
        _ ≤ ‖blockDesignOp X (gramOp X β)‖ * ‖blockDesignOp X β‖ := real_inner_le_norm _ _
        _ ≤ (C_op * ‖gramOp X β‖) * ‖blockDesignOp X β‖ :=
            mul_le_mul_of_nonneg_right (hop (gramOp X β)) (norm_nonneg _)
        _ = (C_op * ‖blockDesignOp X β‖) * ‖gramOp X β‖ :=
            mul_right_comm C_op ‖gramOp X β‖ ‖blockDesignOp X β‖
    exact le_of_mul_le_mul_right hsq hw_pos

private lemma norm_blockDesignOp_collapseOp_sq_le {m s p : ℕ} {n : Fin m → ℕ} {sizes : Fin s → ℕ}
    (hsum : ∑ u, sizes u = m) (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ)
    (z : BlockVec m p) (ξ : BlockVec s p)
    (hξ : reducedGramOp X sizes ξ = (collapseOp (m := m) sizes).adjoint z) :
    ‖blockDesignOp X (collapseOp (m := m) sizes ξ)‖ ^ 2 ≤ √(m : ℝ) * ‖ξ‖ * ‖z‖ := by
  calc ‖blockDesignOp X (collapseOp (m := m) sizes ξ)‖ ^ 2
      = ⟪blockDesignOp X (collapseOp (m := m) sizes ξ),
          blockDesignOp X (collapseOp (m := m) sizes ξ)⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
    _ = ⟪ξ, reducedGramOp X sizes ξ⟫_ℝ := by
        simp only [reducedGramOp_def, gramOp_def, LinearMap.comp_apply,
          LinearMap.adjoint_inner_right]
    _ = ⟪ξ, (collapseOp (m := m) sizes).adjoint z⟫_ℝ := by rw [hξ]
    _ = ⟪collapseOp (m := m) sizes ξ, z⟫_ℝ :=
        LinearMap.adjoint_inner_right (collapseOp (m := m) sizes) ξ z
    _ ≤ ‖collapseOp (m := m) sizes ξ‖ * ‖z‖ := real_inner_le_norm _ _
    _ ≤ (√(m : ℝ) * ‖ξ‖) * ‖z‖ :=
        mul_le_mul_of_nonneg_right (norm_collapseOp_le sizes hsum ξ) (norm_nonneg z)

private lemma norm_gramOp_collapseOp_sub_le_of_eq {m s p : ℕ} {n : Fin m → ℕ} {sizes : Fin s → ℕ}
    (hsum : ∑ u, sizes u = m) {X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ}
    {c_gram C_op : ℝ} (hc_gram : 0 < c_gram) (hC_op : 0 ≤ C_op)
    (hcoerc : ∀ γ : BlockVec s p, c_gram * ‖γ‖ ^ 2 ≤ ‖blockDesignOp X (collapseOp sizes γ)‖ ^ 2)
    (hop : ∀ β : BlockVec m p, ‖blockDesignOp X β‖ ≤ C_op * ‖β‖)
    (z : BlockVec m p) (ξ : BlockVec s p)
    (hξ : reducedGramOp X sizes ξ = (collapseOp (m := m) sizes).adjoint z) :
    ‖gramOp X (collapseOp (m := m) sizes ξ) - z‖ ≤ (C_op * √((m : ℝ) / c_gram) + 1) * ‖z‖ := by
  have hTξ_le : ‖blockDesignOp X (collapseOp (m := m) sizes ξ)‖ ≤ √((m : ℝ) / c_gram) * ‖z‖ :=
    real_sq_le_of_coerc_and_bilinear hc_gram (Nat.cast_nonneg m) (norm_nonneg ξ)
      (norm_nonneg _) (norm_nonneg z) (hcoerc ξ)
      (norm_blockDesignOp_collapseOp_sq_le hsum X z ξ hξ)
  have hgram : ‖gramOp X (collapseOp (m := m) sizes ξ)‖ ≤ C_op * √((m : ℝ) / c_gram) * ‖z‖ := by
    calc ‖gramOp X (collapseOp (m := m) sizes ξ)‖
        ≤ C_op * ‖blockDesignOp X (collapseOp (m := m) sizes ξ)‖ :=
          norm_gramOp_le_of_op_bound X hC_op hop _
      _ ≤ C_op * (√((m : ℝ) / c_gram) * ‖z‖) := mul_le_mul_of_nonneg_left hTξ_le hC_op
      _ = C_op * √((m : ℝ) / c_gram) * ‖z‖ := (mul_assoc _ _ _).symm
  have hsub : ‖gramOp X (collapseOp (m := m) sizes ξ) - z‖ ≤
      ‖gramOp X (collapseOp (m := m) sizes ξ)‖ + ‖z‖ := norm_sub_le _ _
  have hadd : C_op * √((m : ℝ) / c_gram) * ‖z‖ + ‖z‖ =
      (C_op * √((m : ℝ) / c_gram) + 1) * ‖z‖ := by rw [add_mul, one_mul]
  linarith

private lemma norm_gramOp_collapseOp_inv_sub_le {m s p : ℕ} {n : Fin m → ℕ} {sizes : Fin s → ℕ}
    (hpos : ∀ u, 0 < sizes u) (hsum : ∑ u, sizes u = m)
    {X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ}
    (hX : ∀ u, Function.Injective (X u).mulVec)
    {c_gram C_op : ℝ} (hc_gram : 0 < c_gram) (hC_op : 0 ≤ C_op)
    (hcoerc : ∀ γ : BlockVec s p, c_gram * ‖γ‖ ^ 2 ≤ ‖blockDesignOp X (collapseOp sizes γ)‖ ^ 2)
    (hop : ∀ β : BlockVec m p, ‖blockDesignOp X β‖ ≤ C_op * ‖β‖) (z : BlockVec m p) :
    ‖gramOp X (collapseOp (m := m) sizes (linMapInv (reducedGramOp X sizes)
        ((collapseOp (m := m) sizes).adjoint z))) - z‖ ≤
      (C_op * √((m : ℝ) / c_gram) + 1) * ‖z‖ :=
  norm_gramOp_collapseOp_sub_le_of_eq hsum hc_gram hC_op hcoerc hop z _
    (apply_linMapInv_apply (bijective_reducedGramOp hpos hsum hX) _)

/-- **Deterministic KKT Recovery Theorem**: under full column rank of each `X u`, coercivity on
`range (collapseOp sizes)`, operator norm bound on `blockDesignOp X`, strict interior
irrepresentable condition, and small score/perturbation bounds, `pvfLinearEst X Y l` equals
`collapseOp sizes (reducedPvfEst sizes X Y l)` and recovers the exact true partition. -/
theorem deterministic_pvf_recovery {m s p s₀ : ℕ} {n : Fin m → ℕ} {sizes : Fin s → ℕ}
    (hpart : IsContiguousPartition (m := m) s₀ sizes)
    {X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ}
    (hX : ∀ u, Function.Injective (X u).mulVec)
    {β₀ : BlockVec m p} {γ₀ : BlockVec s p}
    (hβ₀ : β₀ = collapseOp sizes γ₀) (hγ₀ : Pairwise (fun k r ↦ γ₀ k ≠ γ₀ r))
    {ε : RespVec n} {Y : RespVec n} (hY : Y = blockDesignOp X β₀ + ε)
    {l : ℝ} (hl : 0 < l)
    {c_gram C_op : ℝ} (hc_gram : 0 < c_gram) (hC_op : 0 ≤ C_op)
    (hcoerc : ∀ γ : BlockVec s p, c_gram * ‖γ‖ ^ 2 ≤ ‖blockDesignOp X (collapseOp sizes γ)‖ ^ 2)
    (hop : ‖(blockDesignOp X).toContinuousLinearMap‖ ≤ C_op)
    {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1)
    (hirrep : irrepVector X sizes γ₀ ∈ (1 - η) • sameGroupSubdiffSum sizes)
    {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ k r : Fin s, k ≠ r → δ ≤ ‖γ₀ k - γ₀ r‖)
    (hclose : ‖reducedPvfEst sizes X Y l - γ₀‖ < δ / 3)
    (hnoise_bound : (2 / l) * (C_op * √((m : ℝ) / c_gram) + 1) *
      ‖(blockDesignOp X).adjoint ε‖ ≤ η / 2)
    (hdiff_bound : (C_op * √((m : ℝ) / c_gram) + 1) *
      (8 * ((activePairs (m := m) sizes).card : ℝ) / δ) *
      ‖reducedPvfEst sizes X Y l - γ₀‖ ≤ η / 2) :
    pvfLinearEst X Y l = collapseOp sizes (reducedPvfEst sizes X Y l) ∧
      ∀ i j : Fin m, i < j →
        (pvfLinearEst X Y l i = pvfLinearEst X Y l j ↔ β₀ i = β₀ j) := by
  obtain ⟨hγHat, hsubgrad_pert⟩ := norm_betweenSubgrad_sub_le sizes hpart.sum_eq hδ hsep hclose
  have hop_vec : ∀ β : BlockVec m p, ‖blockDesignOp X β‖ ≤ C_op * ‖β‖ := fun β ↦
    ((blockDesignOp X).toContinuousLinearMap.le_opNorm β).trans
      (mul_le_mul_of_nonneg_right hop (norm_nonneg β))
  have hnoise_op := norm_gramOp_collapseOp_inv_sub_le hpart.pos hpart.sum_eq hX
    hc_gram hC_op hcoerc hop_vec ((blockDesignOp X).adjoint ε)
  have hnoise : ‖(2 / l) • (gramOp X (collapseOp sizes (linMapInv (reducedGramOp X sizes)
      ((collapseOp (m := m) sizes).adjoint ((blockDesignOp X).adjoint ε)))) -
    (blockDesignOp X).adjoint ε)‖ ≤ η / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hnoise_op (by positivity : 0 ≤ 2 / l); linarith
  have hdiff_op := norm_gramOp_collapseOp_inv_sub_le hpart.pos hpart.sum_eq hX
    hc_gram hC_op hcoerc hop_vec
    (betweenSubgrad (m := m) sizes (reducedPvfEst sizes X Y l) - betweenSubgrad (m := m) sizes γ₀)
  have hdiff : ‖gramOp X (collapseOp sizes (linMapInv (reducedGramOp X sizes)
      ((collapseOp (m := m) sizes).adjoint
        (betweenSubgrad (m := m) sizes (reducedPvfEst sizes X Y l) -
          betweenSubgrad (m := m) sizes γ₀)))) -
    (betweenSubgrad (m := m) sizes (reducedPvfEst sizes X Y l) -
      betweenSubgrad (m := m) sizes γ₀)‖ ≤ η / 2 := by
    calc _ ≤ (C_op * √((m : ℝ) / c_gram) + 1) *
            ‖betweenSubgrad (m := m) sizes (reducedPvfEst sizes X Y l) -
              betweenSubgrad (m := m) sizes γ₀‖ := hdiff_op
      _ ≤ (C_op * √((m : ℝ) / c_gram) + 1) *
            (8 * ((activePairs (m := m) sizes).card : ℝ) / δ *
              ‖reducedPvfEst sizes X Y l - γ₀‖) :=
          mul_le_mul_of_nonneg_left hsubgrad_pert (by positivity)
      _ ≤ η / 2 := by linarith
  have hkkt := kkt_mem_smul_sameGroupSubdiffSum_of_irrep hpart.pos hpart.sum_eq hX hβ₀ hY hl
    hη.1 hη.2 hirrep hγHat hnoise hdiff
  have hest := pvfLinearEst_eq_collapseOp_of_kkt hpart.sum_eq hX Y hl hγHat hkkt
  exact ⟨hest, (lemma_A_hat_gamma sizes hpart.pos hpart.sum_eq hβ₀ hγ₀).2 ⟨_, hest, hγHat⟩⟩

end DeterministicRecovery

/-! ### 5. Finite-variance score bound and asymptotic category collapsing consistency -/

section AsymptoticConsistency

/-- Total sample size `∑ u, n u` across all `m` categories. -/
def totalSampleSize {m : ℕ} (n : Fin m → ℕ) : ℕ := ∑ u : Fin m, n u
theorem totalSampleSize_def {m : ℕ} (n : Fin m → ℕ) : totalSampleSize n = ∑ u : Fin m, n u := by rfl

private lemma memLp_finsetSum_local {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_finset_sum_local {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_local {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    rw [integral_add (hf a (Finset.mem_insert_self a t))
      (integrable_finset_sum_local P t f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma markov_probReal_ge_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {g : Ω → ℝ}
    (hg_meas : Measurable g) (hg_nonneg : ∀ ω, 0 ≤ g ω) (hg_int : Integrable g P)
    {c : ℝ} (hc : 0 < c) : P.real {ω | c ≤ g ω} ≤ (∫ ω, g ω ∂P) / c := by
  let S := {ω | c ≤ g ω}; have hS : MeasurableSet S := measurableSet_le measurable_const hg_meas
  rw [le_div_iff₀ hc, mul_comm]
  calc c * P.real S
      = ∫ _ in S, c ∂P := by rw [setIntegral_const, Measure.real, smul_eq_mul, mul_comm]
    _ ≤ ∫ ω in S, g ω ∂P :=
        setIntegral_mono_on (integrableOn_const (by finiteness)) hg_int.integrableOn hS
          fun ω hω ↦ hω
    _ ≤ ∫ ω, g ω ∂P := setIntegral_le_integral hg_int (Eventually.of_forall hg_nonneg)

private lemma frobenius_norm_sq_eq {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin r, ∑ j : Fin c, (A i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast,
    ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  norm_num

private lemma opNorm_blockDesignOp_le_sqrt_sum_frobenius {m p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hfrob : ∑ u : Fin m, ‖X u‖ ^ 2 ≤ B ^ 2) :
    ‖(blockDesignOp X).toContinuousLinearMap‖ ≤ B := by
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun β ↦ ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, PiLp.norm_sq_eq_of_L2]
  have hu_le : ∀ u : Fin m, ‖(X u).toEuclideanLin (β u)‖ ^ 2 ≤ ‖X u‖ ^ 2 * ‖β u‖ ^ 2 := by
    intro u
    rw [PiLp.norm_sq_eq_of_L2, frobenius_norm_sq_eq, PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (X u i) (fun j ↦ β u j)
  calc ∑ u : Fin m, ‖(blockDesignOp X β) u‖ ^ 2
      = ∑ u : Fin m, ‖(X u).toEuclideanLin (β u)‖ ^ 2 := by simp only [blockDesignOp_apply]
    _ ≤ ∑ u : Fin m, ‖X u‖ ^ 2 * ‖β u‖ ^ 2 := Finset.sum_le_sum fun u _ ↦ hu_le u
    _ ≤ ∑ u : Fin m, ‖X u‖ ^ 2 * ‖β‖ ^ 2 := Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (p := 2) β u) 2) (sq_nonneg _)
    _ = (∑ u : Fin m, ‖X u‖ ^ 2) * ‖β‖ ^ 2 := (Finset.sum_mul _ _ _).symm
    _ ≤ B ^ 2 * ‖β‖ ^ 2 := mul_le_mul_of_nonneg_right hfrob (sq_nonneg _)

/-- Finite-sample Chebyshev tail bound for the score vector
`(blockDesignOp (X N)).adjoint (ε N)`. -/
theorem prob_norm_adjoint_blockDesignOp_ge_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {m p : ℕ} (n : ℕ → Fin m → ℕ)
    (hn : ∀ N, 0 < totalSampleSize (n N))
    (X : ∀ N : ℕ, ∀ u : Fin m, Matrix (Fin (n N u)) (Fin p) ℝ)
    (ε : ∀ N : ℕ, Ω → RespVec (n N))
    (hmeas : ∀ N u i, Measurable (fun ω ↦ ε N ω u i))
    (hint : ∀ N u i, Integrable (fun ω ↦ (ε N ω u i) ^ 2) P)
    (hmean : ∀ N u i, ∫ ω, ε N ω u i ∂P = 0)
    (hcov : ∀ N (u₁ : Fin m) (i₁ : Fin (n N u₁)) (u₂ : Fin m) (i₂ : Fin (n N u₂)),
      (u₁ = u₂ → i₁.val ≠ i₂.val) →
      ProbabilityTheory.covariance (fun ω ↦ ε N ω u₁ i₁) (fun ω ↦ ε N ω u₂ i₂) P = 0)
    {σ C : ℝ} (hvar : ∀ N u i, ∫ ω, (ε N ω u i) ^ 2 ∂P ≤ σ ^ 2)
    (hfrob : ∀ N, ∑ u : Fin m, ‖X N u‖ ^ 2 ≤ C * (totalSampleSize (n N) : ℝ))
    {B : ℝ} (hB : 0 < B) (N : ℕ) :
    P.real {ω | B * √(totalSampleSize (n N) : ℝ) ≤ ‖(blockDesignOp (X N)).adjoint (ε N ω)‖} ≤
      C * σ ^ 2 / B ^ 2 := by
  have hN_pos : (0 : ℝ) < totalSampleSize (n N) := by exact_mod_cast hn N
  have hmem : ∀ u i, MemLp (fun ω ↦ ε N ω u i) 2 P := fun u i ↦
    (memLp_two_iff_integrable_sq (hmeas N u i).aestronglyMeasurable).2 (hint N u i)
  let Z : Fin m → Fin p → Ω → ℝ := fun u j ω ↦ ∑ i : Fin (n N u), X N u i j * ε N ω u i
  have hZ_meas : ∀ u j, Measurable (Z u j) := fun u j ↦
    Finset.measurable_sum _ fun i _ ↦ (hmeas N u i).const_mul _
  have hZ_mem : ∀ u j, MemLp (Z u j) 2 P := fun u j ↦
    memLp_finsetSum_local P _ _ fun i _ ↦ (hmem u i).const_mul _
  have hZ_mean : ∀ u j, ∫ ω, Z u j ω ∂P = 0 := fun u j ↦ by
    simp only [Z]
    rw [integral_finset_sum_local P _ _ fun i _ ↦ ((hmem u i).integrable one_le_two).const_mul _]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [integral_const_mul, hmean N u i, mul_zero]
  have hZ_sq : ∀ u j, ∫ ω, (Z u j ω) ^ 2 ∂P ≤ (∑ i : Fin (n N u), (X N u i j) ^ 2) * σ ^ 2 := by
    intro u j; rw [← variance_of_integral_eq_zero (hZ_meas u j).aemeasurable (hZ_mean u j)]
    have hvar_sum := variance_fun_sum (μ := P)
      (X := fun i : Fin (n N u) ↦ fun ω ↦ X N u i j * ε N ω u i)
      (fun i ↦ (hmem u i).const_mul _)
    change Var[fun ω ↦ ∑ i : Fin (n N u), X N u i j * ε N ω u i; P] ≤ _
    rw [hvar_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i₁ _ ↦ ?_
    rw [Finset.sum_eq_single i₁]
    · rw [covariance_const_mul_left, covariance_const_mul_right,
        covariance_self (hmeas N u i₁).aemeasurable,
        variance_of_integral_eq_zero (hmeas N u i₁).aemeasurable (hmean N u i₁)]
      calc X N u i₁ j * (X N u i₁ j * ∫ ω, (ε N ω u i₁) ^ 2 ∂P)
          = (X N u i₁ j) ^ 2 * ∫ ω, (ε N ω u i₁) ^ 2 ∂P := by ring
        _ ≤ (X N u i₁ j) ^ 2 * σ ^ 2 := mul_le_mul_of_nonneg_left (hvar N u i₁) (sq_nonneg _)
    · intro i₂ _ hi₂
      rw [covariance_const_mul_left, covariance_const_mul_right,
        hcov N u i₁ u i₂ (fun _ hval ↦ hi₂ (Fin.ext hval).symm)]
      ring
    · intro hi₁; exact (hi₁ (Finset.mem_univ i₁)).elim
  let G : Ω → ℝ := fun ω ↦ ‖(blockDesignOp (X N)).adjoint (ε N ω)‖ ^ 2
  have hG_eq : G = fun ω ↦ ∑ u : Fin m, ∑ j : Fin p, (Z u j ω) ^ 2 := by
    funext ω; simp only [G, Z, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [adjoint_blockDesignOp_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
  have hG_meas : Measurable G := by
    rw [hG_eq]
    exact Finset.measurable_sum _ fun u _ ↦ Finset.measurable_sum _ fun j _ ↦
      (hZ_meas u j).pow_const 2
  have hG_int : Integrable G P := by
    rw [hG_eq]
    exact integrable_finset_sum_local P _ _ fun u _ ↦
      integrable_finset_sum_local P _ _ fun j _ ↦ (hZ_mem u j).integrable_sq
  have hG_expect : ∫ ω, G ω ∂P ≤ C * σ ^ 2 * (totalSampleSize (n N) : ℝ) := by
    rw [hG_eq, integral_finset_sum_local P _ _ fun u _ ↦
      integrable_finset_sum_local P _ _ fun j _ ↦ (hZ_mem u j).integrable_sq]
    calc ∑ u : Fin m, ∫ ω, ∑ j : Fin p, (Z u j ω) ^ 2 ∂P
        = ∑ u : Fin m, ∑ j : Fin p, ∫ ω, (Z u j ω) ^ 2 ∂P :=
          Finset.sum_congr rfl fun u _ ↦
            integral_finset_sum_local P _ _ fun j _ ↦ (hZ_mem u j).integrable_sq
      _ ≤ ∑ u : Fin m, ∑ j : Fin p, (∑ i : Fin (n N u), (X N u i j) ^ 2) * σ ^ 2 :=
          Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun j _ ↦ hZ_sq u j
      _ = (∑ u : Fin m, ‖X N u‖ ^ 2) * σ ^ 2 := by
          simp_rw [← Finset.sum_mul, frobenius_norm_sq_eq]
          congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [Finset.sum_comm]
      _ ≤ (C * (totalSampleSize (n N) : ℝ)) * σ ^ 2 :=
          mul_le_mul_of_nonneg_right (hfrob N) (sq_nonneg σ)
      _ = C * σ ^ 2 * (totalSampleSize (n N) : ℝ) := by ring
  let thr := B * √(totalSampleSize (n N) : ℝ)
  have hthr_pos : 0 < thr := by positivity
  calc P.real {ω | thr ≤ ‖(blockDesignOp (X N)).adjoint (ε N ω)‖}
      ≤ P.real {ω | thr ^ 2 ≤ G ω} :=
        measureReal_mono fun _ hω ↦ pow_le_pow_left₀ hthr_pos.le hω 2
    _ ≤ (∫ ω, G ω ∂P) / thr ^ 2 :=
        markov_probReal_ge_le P hG_meas (fun _ ↦ sq_nonneg _) hG_int (sq_pos_of_pos hthr_pos)
    _ ≤ (C * σ ^ 2 * (totalSampleSize (n N) : ℝ)) / (B ^ 2 * (totalSampleSize (n N) : ℝ)) := by
        have hthr_sq : thr ^ 2 = B ^ 2 * (totalSampleSize (n N) : ℝ) := by
          simp only [thr, mul_pow, Real.sq_sqrt hN_pos.le]
        rw [hthr_sq]; exact div_le_div_of_nonneg_right hG_expect (by positivity)
    _ = C * σ ^ 2 / B ^ 2 := by field_simp [hN_pos.ne', hB.ne']

/-- Finite-variance mean-zero score bound: for any sequence `b N → ∞`,
`P.real {ω | b N * √(totalSampleSize (n N) : ℝ) ≤ ‖(blockDesignOp (X N)).adjoint (ε N ω)‖} → 0`. -/
theorem tendsto_prob_norm_adjoint_blockDesignOp_gt_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {m p : ℕ} (n : ℕ → Fin m → ℕ)
    (hn : ∀ N, 0 < totalSampleSize (n N))
    (X : ∀ N : ℕ, ∀ u : Fin m, Matrix (Fin (n N u)) (Fin p) ℝ)
    (ε : ∀ N : ℕ, Ω → RespVec (n N))
    (hmeas : ∀ N u i, Measurable (fun ω ↦ ε N ω u i))
    (hint : ∀ N u i, Integrable (fun ω ↦ (ε N ω u i) ^ 2) P)
    (hmean : ∀ N u i, ∫ ω, ε N ω u i ∂P = 0)
    (hcov : ∀ N (u₁ : Fin m) (i₁ : Fin (n N u₁)) (u₂ : Fin m) (i₂ : Fin (n N u₂)),
      (u₁ = u₂ → i₁.val ≠ i₂.val) →
      ProbabilityTheory.covariance (fun ω ↦ ε N ω u₁ i₁) (fun ω ↦ ε N ω u₂ i₂) P = 0)
    {σ C : ℝ} (hvar : ∀ N u i, ∫ ω, (ε N ω u i) ^ 2 ∂P ≤ σ ^ 2)
    (hfrob : ∀ N, ∑ u : Fin m, ‖X N u‖ ^ 2 ≤ C * (totalSampleSize (n N) : ℝ))
    {b : ℕ → ℝ} (hb : Tendsto b atTop atTop) :
    Tendsto (fun N ↦
        P.real {ω | b N * √(totalSampleSize (n N) : ℝ) ≤ ‖(blockDesignOp (X N)).adjoint (ε N ω)‖})
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun N ↦ C * σ ^ 2 * ((b N)⁻¹) ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C * σ ^ 2)).mul ((tendsto_inv_atTop_zero.comp hb).pow 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [tendsto_atTop.1 hb 1] with N hN
  calc P.real {ω | b N * √(totalSampleSize (n N) : ℝ) ≤ ‖(blockDesignOp (X N)).adjoint (ε N ω)‖}
      ≤ C * σ ^ 2 / (b N) ^ 2 :=
        prob_norm_adjoint_blockDesignOp_ge_le P n hn X ε hmeas hint hmean hcov hvar hfrob
          (zero_lt_one.trans_le hN) N
    _ = C * σ ^ 2 * ((b N)⁻¹) ^ 2 := by rw [div_eq_mul_inv, inv_pow]

/-- **Theorem 2.7 (Category Collapsing Consistency in Linear Regression)**: under asymptotic
design conditioning, the strict interior irrepresentable condition, an $O_P(\sqrt{n})$ score bound,
and tuning rates `√n / λ → 0` and `λ / n → 0`, the unweighted PVF-LASSO estimator recovers the
exact true category partition with probability tending to `1`. -/
theorem theorem_category_collapsing_linear_case {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {m s p s₀ : ℕ} {sizes : Fin s → ℕ}
    (hpart : IsContiguousPartition (m := m) s₀ sizes)
    {β₀ : BlockVec m p} {γ₀ : BlockVec s p}
    (hβ₀ : β₀ = collapseOp sizes γ₀) (hγ₀ : Pairwise (fun k r ↦ γ₀ k ≠ γ₀ r))
    (n : ℕ → Fin m → ℕ) (hn : ∀ N, 0 < totalSampleSize (n N))
    (lam : ℕ → ℝ) (hlam_pos : ∀ N, 0 < lam N)
    (hlam_lower : Tendsto (fun N ↦ √(totalSampleSize (n N) : ℝ) / lam N) atTop (𝓝 0))
    (hlam_upper : Tendsto (fun N ↦ lam N / (totalSampleSize (n N) : ℝ)) atTop (𝓝 0))
    (X : ∀ N : ℕ, Ω → ∀ u : Fin m, Matrix (Fin (n N u)) (Fin p) ℝ)
    (ε : ∀ N : ℕ, Ω → RespVec (n N))
    {c₁ C₂ : ℝ} (hc₁ : 0 < c₁) (hC₂ : 0 < C₂)
    (ha : Tendsto (fun N ↦ P.real {ω | ¬ (
        (∀ u, Function.Injective (X N ω u).mulVec) ∧
        (∀ γ : BlockVec s p,
          c₁ * (totalSampleSize (n N) : ℝ) * ‖γ‖ ^ 2 ≤
            ‖blockDesignOp (X N ω) (collapseOp sizes γ)‖ ^ 2) ∧
        ‖(blockDesignOp (X N ω)).toContinuousLinearMap‖ ≤
          C₂ * √(totalSampleSize (n N) : ℝ))}) atTop (𝓝 0))
    {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1)
    (hb : Tendsto (fun N ↦
        P.real {ω | irrepVector (X N ω) sizes γ₀ ∉ (1 - η) • sameGroupSubdiffSum sizes})
      atTop (𝓝 0))
    (hc : ∀ δ > 0, ∃ B > 0, ∀ᶠ N in atTop,
      P.real {ω | B * √(totalSampleSize (n N) : ℝ) <
        ‖(blockDesignOp (X N ω)).adjoint (ε N ω)‖} < δ) :
    Tendsto (fun N ↦ P.real {ω | ∀ i j : Fin m, i < j →
        (pvfLinearEst (X N ω) (blockDesignOp (X N ω) β₀ + ε N ω) (lam N) i =
          pvfLinearEst (X N ω) (blockDesignOp (X N ω) β₀ + ε N ω) (lam N) j ↔
          β₀ i = β₀ j)})
      atTop (𝓝 1) := by
  refine tendsto_probReal_one_of_tendsto_compl_zero ?_
  have hsep_ex : ∃ δ > 0, ∀ k r : Fin s, k ≠ r → δ ≤ ‖γ₀ k - γ₀ r‖ := by
    let S := (Finset.univ : Finset (Fin s × Fin s)).filter (fun kr ↦ kr.1 ≠ kr.2)
    by_cases hS : S.Nonempty
    · obtain ⟨⟨k₀, r₀⟩, hk₀r₀, hmin⟩ :=
        Finset.exists_min_image S (fun kr : Fin s × Fin s ↦ ‖γ₀ kr.1 - γ₀ kr.2‖) hS
      exact ⟨‖γ₀ k₀ - γ₀ r₀‖,
        norm_pos_iff.2 (sub_ne_zero.2 (hγ₀ (Finset.mem_filter.1 hk₀r₀).2)),
        fun k r hkr ↦ hmin (k, r) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hkr⟩)⟩
    · refine ⟨1, zero_lt_one, fun k r hkr ↦ ?_⟩
      exact absurd ⟨(k, r), Finset.mem_filter.2 ⟨Finset.mem_univ _, hkr⟩⟩ hS
  obtain ⟨δ, hδ_pos, hsep⟩ := hsep_ex
  have hinv_sqrt : Tendsto (fun N ↦ (√(totalSampleSize (n N) : ℝ))⁻¹) atTop (𝓝 0) := by
    have hprod := hlam_lower.mul hlam_upper; rw [zero_mul] at hprod
    refine hprod.congr fun N ↦ ?_
    have hN_pos : (0 : ℝ) < totalSampleSize (n N) := by exact_mod_cast hn N
    have hsqrt_pos : 0 < √(totalSampleSize (n N) : ℝ) := Real.sqrt_pos.2 hN_pos
    have hsq : √(totalSampleSize (n N) : ℝ) * √(totalSampleSize (n N) : ℝ) =
        (totalSampleSize (n N) : ℝ) := Real.mul_self_sqrt hN_pos.le
    calc √(totalSampleSize (n N) : ℝ) / lam N * (lam N / (totalSampleSize (n N) : ℝ))
        = √(totalSampleSize (n N) : ℝ) / lam N *
            (lam N / (√(totalSampleSize (n N) : ℝ) * √(totalSampleSize (n N) : ℝ))) := by
          rw [hsq]
      _ = (√(totalSampleSize (n N) : ℝ))⁻¹ := by field_simp [(hlam_pos N).ne', hsqrt_pos.ne']
  rw [Metric.tendsto_atTop]; intro τ hτ; obtain ⟨B, hB_pos, hB_ev⟩ := hc (τ / 3) (by positivity)
  let K_op := C₂ * √((m : ℝ) / c₁) + 1
  have hK_op_pos : 0 < K_op := by positivity
  let K_diff := K_op * (8 * ((activePairs (m := m) sizes).card : ℝ) / δ)
  let K_est₁ := 2 * √(m : ℝ) / c₁ * B; let K_est₂ := 2 * ((orderedPairs m).card : ℝ) / c₁
  let rate_est : ℕ → ℝ := fun N ↦
    K_est₁ * (√(totalSampleSize (n N) : ℝ))⁻¹ + K_est₂ * (lam N / (totalSampleSize (n N) : ℝ))
  have hrate_est : Tendsto rate_est atTop (𝓝 0) := by
    simpa [rate_est] using
      ((tendsto_const_nhds (x := K_est₁)).mul hinv_sqrt).add
        ((tendsto_const_nhds (x := K_est₂)).mul hlam_upper)
  have ha_ev := (tendsto_order.1 ha).2 (τ / 3) (by positivity)
  have hb_ev := (tendsto_order.1 hb).2 (τ / 3) (by positivity)
  have hdet₁ := (tendsto_order.1 hrate_est).2 (δ / 3) (by positivity)
  have hdet₂ := (tendsto_order.1 ((tendsto_const_nhds (x := K_diff)).mul hrate_est)).2
    (η / 2) (by linarith [hη.1])
  have hdet₃ := (tendsto_order.1
    ((tendsto_const_nhds (x := 2 * K_op * B)).mul hlam_lower)).2 (η / 2) (by linarith [hη.1])
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1
    (ha_ev.and (hb_ev.and (hB_ev.and (hdet₁.and (hdet₂.and hdet₃)))))
  refine ⟨N₀, fun N hNN ↦ ?_⟩
  obtain ⟨haN, hbN, hBN, hd1, hd2, hd3⟩ := hN₀ N hNN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  let E₁ := {ω | ¬ ((∀ u, Function.Injective (X N ω u).mulVec) ∧
    (∀ γ : BlockVec s p, c₁ * (totalSampleSize (n N) : ℝ) * ‖γ‖ ^ 2 ≤
      ‖blockDesignOp (X N ω) (collapseOp sizes γ)‖ ^ 2) ∧
    ‖(blockDesignOp (X N ω)).toContinuousLinearMap‖ ≤ C₂ * √(totalSampleSize (n N) : ℝ))}
  let E₂ := {ω | irrepVector (X N ω) sizes γ₀ ∉ (1 - η) • sameGroupSubdiffSum sizes}
  let E₃ := {ω | B * √(totalSampleSize (n N) : ℝ) < ‖(blockDesignOp (X N ω)).adjoint (ε N ω)‖}
  have hsub : {ω | ∀ i j : Fin m, i < j →
      (pvfLinearEst (X N ω) (blockDesignOp (X N ω) β₀ + ε N ω) (lam N) i =
        pvfLinearEst (X N ω) (blockDesignOp (X N ω) β₀ + ε N ω) (lam N) j ↔
        β₀ i = β₀ j)}ᶜ ⊆ E₁ ∪ (E₂ ∪ E₃) := by
    intro ω hω; by_contra hnot
    simp only [E₁, E₂, E₃, Set.mem_union, not_or, Set.mem_ofPred_eq, not_not, not_lt] at hnot
    obtain ⟨⟨hX_inj, hcoerc, hop⟩, hirrep_ω, hscore_ω⟩ := hnot
    have hN_pos : (0 : ℝ) < totalSampleSize (n N) := by exact_mod_cast hn N
    have hsqrt_pos : 0 < √(totalSampleSize (n N) : ℝ) := Real.sqrt_pos.2 hN_pos
    have hc_gram : 0 < c₁ * (totalSampleSize (n N) : ℝ) := mul_pos hc₁ hN_pos
    have hC_op : 0 ≤ C₂ * √(totalSampleSize (n N) : ℝ) := by positivity
    have hKop_eq : C₂ * √(totalSampleSize (n N) : ℝ) *
        √((m : ℝ) / (c₁ * (totalSampleSize (n N) : ℝ))) + 1 = K_op := by
      dsimp only [K_op]; congr 1; rw [mul_assoc, ← Real.sqrt_mul hN_pos.le]; congr 2
      field_simp [hN_pos.ne', hc₁.ne']
    have hest_bound := norm_reducedPvfEst_sub_le hpart.pos hpart.sum_eq hX_inj hβ₀ rfl
      (hlam_pos N).le hc_gram hcoerc (ε := ε N ω)
    have hratio : √(totalSampleSize (n N) : ℝ) / (totalSampleSize (n N) : ℝ) =
        (√(totalSampleSize (n N) : ℝ))⁻¹ := by
      calc √(totalSampleSize (n N) : ℝ) / (totalSampleSize (n N) : ℝ)
          = √(totalSampleSize (n N) : ℝ) /
              (√(totalSampleSize (n N) : ℝ) * √(totalSampleSize (n N) : ℝ)) := by
            rw [Real.mul_self_sqrt hN_pos.le]
        _ = (√(totalSampleSize (n N) : ℝ))⁻¹ := by
            rw [div_mul_eq_div_div, div_self hsqrt_pos.ne', one_div]
    have hest_le : ‖reducedPvfEst sizes (X N ω) (blockDesignOp (X N ω) β₀ + ε N ω) (lam N) - γ₀‖ ≤
        rate_est N := by
      refine hest_bound.trans ?_
      calc (2 * √(m : ℝ) * ‖(blockDesignOp (X N ω)).adjoint (ε N ω)‖ +
            2 * ((orderedPairs m).card : ℝ) * lam N) / (c₁ * (totalSampleSize (n N) : ℝ))
          ≤ (2 * √(m : ℝ) * (B * √(totalSampleSize (n N) : ℝ)) +
              2 * ((orderedPairs m).card : ℝ) * lam N) / (c₁ * (totalSampleSize (n N) : ℝ)) := by
            refine div_le_div_of_nonneg_right ?_ hc_gram.le
            have := mul_le_mul_of_nonneg_left hscore_ω (by positivity : 0 ≤ 2 * √(m : ℝ))
            linarith
        _ = K_est₁ * (√(totalSampleSize (n N) : ℝ) / (totalSampleSize (n N) : ℝ)) +
              K_est₂ * (lam N / (totalSampleSize (n N) : ℝ)) := by dsimp only [K_est₁, K_est₂]; ring
        _ = rate_est N := by dsimp only [rate_est]; rw [hratio]
    have hnoise_ω : (2 / lam N) * (C₂ * √(totalSampleSize (n N) : ℝ) *
        √((m : ℝ) / (c₁ * (totalSampleSize (n N) : ℝ))) + 1) *
        ‖(blockDesignOp (X N ω)).adjoint (ε N ω)‖ ≤ η / 2 := by
      rw [hKop_eq]
      have h2lam : 0 ≤ (2 / lam N) * K_op :=
        mul_nonneg (div_nonneg (by norm_num) (hlam_pos N).le) hK_op_pos.le
      calc (2 / lam N) * K_op * ‖(blockDesignOp (X N ω)).adjoint (ε N ω)‖
          ≤ (2 / lam N) * K_op * (B * √(totalSampleSize (n N) : ℝ)) :=
            mul_le_mul_of_nonneg_left hscore_ω h2lam
        _ = 2 * K_op * B * (√(totalSampleSize (n N) : ℝ) / lam N) := by ring
        _ ≤ η / 2 := hd3.le
    have hdiff_ω : (C₂ * √(totalSampleSize (n N) : ℝ) *
        √((m : ℝ) / (c₁ * (totalSampleSize (n N) : ℝ))) + 1) *
        (8 * ((activePairs (m := m) sizes).card : ℝ) / δ) *
        ‖reducedPvfEst sizes (X N ω) (blockDesignOp (X N ω) β₀ + ε N ω) (lam N) - γ₀‖ ≤ η / 2 := by
      rw [hKop_eq]
      exact (mul_le_mul_of_nonneg_left hest_le (by positivity)).trans hd2.le
    exact hω (deterministic_pvf_recovery hpart hX_inj hβ₀ hγ₀ rfl (hlam_pos N) hc_gram hC_op
      hcoerc hop hη hirrep_ω hδ_pos hsep (hest_le.trans_lt hd1) hnoise_ω hdiff_ω).2
  calc P.real _ ≤ P.real (E₁ ∪ (E₂ ∪ E₃)) := measureReal_mono hsub
    _ ≤ P.real E₁ + P.real (E₂ ∪ E₃) := measureReal_union_le E₁ (E₂ ∪ E₃)
    _ ≤ P.real E₁ + (P.real E₂ + P.real E₃) :=
        add_le_add (le_refl (P.real E₁)) (measureReal_union_le E₂ E₃)
    _ < τ / 3 + (τ / 3 + τ / 3) := add_lt_add haN (add_lt_add hbN hBN)
    _ = τ := by ring

/-- Category collapsing consistency for deterministic designs with mean-zero, uncorrelated,
bounded-variance errors. -/
theorem theorem_category_collapsing_linear_case_iid {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {m s p s₀ : ℕ} {sizes : Fin s → ℕ}
    (hpart : IsContiguousPartition (m := m) s₀ sizes)
    {β₀ : BlockVec m p} {γ₀ : BlockVec s p}
    (hβ₀ : β₀ = collapseOp sizes γ₀) (hγ₀ : Pairwise (fun k r ↦ γ₀ k ≠ γ₀ r))
    (n : ℕ → Fin m → ℕ) (hn : ∀ N, 0 < totalSampleSize (n N))
    (lam : ℕ → ℝ) (hlam_pos : ∀ N, 0 < lam N)
    (hlam_lower : Tendsto (fun N ↦ √(totalSampleSize (n N) : ℝ) / lam N) atTop (𝓝 0))
    (hlam_upper : Tendsto (fun N ↦ lam N / (totalSampleSize (n N) : ℝ)) atTop (𝓝 0))
    (X : ∀ N : ℕ, ∀ u : Fin m, Matrix (Fin (n N u)) (Fin p) ℝ)
    (hX_inj : ∀ N u, Function.Injective (X N u).mulVec)
    {c₁ C : ℝ} (hc₁ : 0 < c₁)
    (hcoerc : ∀ N, ∀ γ : BlockVec s p,
      c₁ * (totalSampleSize (n N) : ℝ) * ‖γ‖ ^ 2 ≤
        ‖blockDesignOp (X N) (collapseOp sizes γ)‖ ^ 2)
    (hfrob : ∀ N, ∑ u : Fin m, ‖X N u‖ ^ 2 ≤ C * (totalSampleSize (n N) : ℝ))
    {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1)
    (hirrep : ∀ N, irrepVector (X N) sizes γ₀ ∈ (1 - η) • sameGroupSubdiffSum sizes)
    (ε : ∀ N : ℕ, Ω → RespVec (n N))
    (hmeas : ∀ N u i, Measurable (fun ω ↦ ε N ω u i))
    (hint : ∀ N u i, Integrable (fun ω ↦ (ε N ω u i) ^ 2) P)
    (hmean : ∀ N u i, ∫ ω, ε N ω u i ∂P = 0)
    (hcov : ∀ N (u₁ : Fin m) (i₁ : Fin (n N u₁)) (u₂ : Fin m) (i₂ : Fin (n N u₂)),
      (u₁ = u₂ → i₁.val ≠ i₂.val) →
      ProbabilityTheory.covariance (fun ω ↦ ε N ω u₁ i₁) (fun ω ↦ ε N ω u₂ i₂) P = 0)
    {σ : ℝ} (hvar : ∀ N u i, ∫ ω, (ε N ω u i) ^ 2 ∂P ≤ σ ^ 2) :
    Tendsto (fun N ↦ P.real {ω | ∀ i j : Fin m, i < j →
        (pvfLinearEst (X N) (blockDesignOp (X N) β₀ + ε N ω) (lam N) i =
          pvfLinearEst (X N) (blockDesignOp (X N) β₀ + ε N ω) (lam N) j ↔
          β₀ i = β₀ j)})
      atTop (𝓝 1) := by
  have hC_nonneg : 0 ≤ C := by
    have h0 := hfrob 0; have hN0 : (0 : ℝ) < totalSampleSize (n 0) := by exact_mod_cast hn 0
    have hsum_nonneg : 0 ≤ ∑ u : Fin m, ‖X 0 u‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith
  let C₂ := √C + 1
  have ha : Tendsto (fun N ↦ P.real {ω | ¬ (
      (∀ u, Function.Injective (X N u).mulVec) ∧
      (∀ γ : BlockVec s p,
        c₁ * (totalSampleSize (n N) : ℝ) * ‖γ‖ ^ 2 ≤
          ‖blockDesignOp (X N) (collapseOp sizes γ)‖ ^ 2) ∧
      ‖(blockDesignOp (X N)).toContinuousLinearMap‖ ≤
        C₂ * √(totalSampleSize (n N) : ℝ))}) atTop (𝓝 0) := by
    have hemp : ∀ N, {ω : Ω | ¬ (
        (∀ u, Function.Injective (X N u).mulVec) ∧
        (∀ γ : BlockVec s p,
          c₁ * (totalSampleSize (n N) : ℝ) * ‖γ‖ ^ 2 ≤
            ‖blockDesignOp (X N) (collapseOp sizes γ)‖ ^ 2) ∧
        ‖(blockDesignOp (X N)).toContinuousLinearMap‖ ≤
          C₂ * √(totalSampleSize (n N) : ℝ))} = ∅ := by
      intro N; ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      refine ⟨hX_inj N, hcoerc N,
        opNorm_blockDesignOp_le_sqrt_sum_frobenius (X N) (by positivity) ?_⟩
      have hN_pos : (0 : ℝ) < totalSampleSize (n N) := by exact_mod_cast hn N
      calc ∑ u : Fin m, ‖X N u‖ ^ 2
          ≤ C * (totalSampleSize (n N) : ℝ) := hfrob N
        _ = (√C) ^ 2 * (√(totalSampleSize (n N) : ℝ)) ^ 2 := by
            rw [Real.sq_sqrt hC_nonneg, Real.sq_sqrt hN_pos.le]
        _ ≤ (√C + 1) ^ 2 * (√(totalSampleSize (n N) : ℝ)) ^ 2 := mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (Real.sqrt_nonneg C) (by linarith) 2) (sq_nonneg _)
        _ = (C₂ * √(totalSampleSize (n N) : ℝ)) ^ 2 := by simp only [C₂, mul_pow]
    simp_rw [hemp, measureReal_empty]; exact tendsto_const_nhds
  have hb : Tendsto (fun N ↦
      P.real {ω | irrepVector (X N) sizes γ₀ ∉ (1 - η) • sameGroupSubdiffSum sizes})
    atTop (𝓝 0) := by
    have hemp : ∀ N,
        {ω : Ω | irrepVector (X N) sizes γ₀ ∉ (1 - η) • sameGroupSubdiffSum sizes} = ∅ := by
      intro N; ext ω; simp [hirrep N]
    simp_rw [hemp, measureReal_empty]; exact tendsto_const_nhds
  have hc : ∀ δ > 0, ∃ B > 0, ∀ᶠ N in atTop,
      P.real {ω | B * √(totalSampleSize (n N) : ℝ) <
        ‖(blockDesignOp (X N)).adjoint (ε N ω)‖} < δ := by
    intro δ hδ; let B := √((C * σ ^ 2 + 1) / δ)
    have hnum_pos : 0 < C * σ ^ 2 + 1 := by positivity
    have hB_pos : 0 < B := Real.sqrt_pos.2 (div_pos hnum_pos hδ)
    refine ⟨B, hB_pos, Eventually.of_forall fun N ↦ ?_⟩
    calc P.real {ω | B * √(totalSampleSize (n N) : ℝ) < ‖(blockDesignOp (X N)).adjoint (ε N ω)‖}
        ≤ P.real {ω | B * √(totalSampleSize (n N) : ℝ) ≤ ‖(blockDesignOp (X N)).adjoint (ε N ω)‖} :=
          measureReal_mono (Set.ofPred_subset_ofPred.2 fun _ ↦ le_of_lt)
      _ ≤ C * σ ^ 2 / B ^ 2 :=
          prob_norm_adjoint_blockDesignOp_ge_le P n hn X ε hmeas hint hmean hcov hvar hfrob hB_pos N
      _ = δ * (C * σ ^ 2 / (C * σ ^ 2 + 1)) := by
          rw [Real.sq_sqrt (div_nonneg hnum_pos.le hδ.le)]; field_simp [hδ.ne', hnum_pos.ne']
      _ < δ * 1 := mul_lt_mul_of_pos_left ((div_lt_one hnum_pos).2 (by linarith)) hδ
      _ = δ := mul_one δ
  exact theorem_category_collapsing_linear_case P hpart hβ₀ hγ₀ n hn lam hlam_pos hlam_lower
    hlam_upper (fun N _ ↦ X N) ε hc₁ (by positivity) ha hη hb hc

end AsymptoticConsistency

/-! ### 6. Non-vacuity benchmark witness -/

section BenchmarkWitness

/-- Non-degenerate 3-category, 2-group, `p = 1` benchmark witness showing joint satisfiability
of the hypotheses of `irrepVector_mem_smul_sameGroupSubdiffSum_of_le_one_sub` and
`deterministic_pvf_recovery` on a concrete design with identity blocks. -/
theorem linearRecovery_benchmark_witness : let sizes : Fin 2 → ℕ := fun u ↦ if u = 0 then 2 else 1
    let X : ∀ _ : Fin 3, Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let γ₀ : BlockVec 2 1 := WithLp.toLp 2 ![WithLp.toLp 2 ![1], WithLp.toLp 2 ![-1]]
    let β₀ : BlockVec 3 1 := collapseOp sizes γ₀
    let Y : RespVec (fun _ : Fin 3 ↦ 1) := blockDesignOp X β₀; let l : ℝ := 1 / 20000
    IsContiguousPartition (m := 3) 1 sizes ∧
      (∀ u, Function.Injective (X u).mulVec) ∧
      irrepVector X sizes γ₀ ∈ (1 - (1 / 2 : ℝ)) • sameGroupSubdiffSum sizes ∧
      pvfLinearEst X Y l = collapseOp sizes (reducedPvfEst sizes X Y l) ∧
      ∀ i j : Fin 3, i < j → (pvfLinearEst X Y l i = pvfLinearEst X Y l j ↔ β₀ i = β₀ j) := by
  intro sizes X γ₀ β₀ Y l
  have hpart : IsContiguousPartition (m := 3) 1 sizes := by
    rw [isContiguousPartition_def]
    exact ⟨fun u ↦ by fin_cases u <;> decide, by decide, by decide,
      fun u ↦ by fin_cases u <;> decide⟩
  have hX : ∀ u : Fin 3, Function.Injective (X u).mulVec := fun u v₁ v₂ hv ↦ by
    ext j; fin_cases j; simpa [X, Matrix.mulVec, dotProduct] using congrFun hv 0
  have hγ₀ : Pairwise (fun k r : Fin 2 ↦ γ₀ k ≠ γ₀ r) := by
    intro k r hkr heq; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    fin_cases k <;> fin_cases r
    · exact absurd rfl hkr
    · dsimp only [γ₀] at h0; norm_num at h0
    · dsimp only [γ₀] at h0; norm_num at h0
    · exact absurd rfl hkr
  have hg0 : groupIdx sizes hpart.sum_eq 0 = 0 :=
    groupIdx_mk_groupStart sizes hpart.sum_eq (hpart.pos 0)
  have hg1 : groupIdx sizes hpart.sum_eq 1 = 0 := by
    rw [← mem_groupMembers_iff_groupIdx_eq sizes hpart.sum_eq, mem_groupMembers]; decide
  have hg2 : groupIdx sizes hpart.sum_eq 2 = 1 :=
    groupIdx_mk_groupStart sizes hpart.sum_eq (hpart.pos 1)
  have hgs0 : groupStart sizes 0 = 0 := rfl
  have hirrep : irrepVector X sizes γ₀ ∈ (1 - (1 / 2 : ℝ)) • sameGroupSubdiffSum sizes := by
    refine irrepVector_mem_smul_sameGroupSubdiffSum_of_le_one_sub hpart.pos hpart.sum_eq hX γ₀
      (by norm_num) fun u a ↦ ?_
    rcases Fin.exists_fin_two.1 ⟨u, rfl⟩ with rfl | rfl
    · have ha0 : a = ⟨0, by decide⟩ := by
        ext; obtain ⟨aval, haval⟩ := a; dsimp only [sizes] at haval ⊢
        simp only [↓reduceIte] at haval; omega
      rw [ha0]
      have h0 : irrepContrast X sizes γ₀ 0 ⟨0, by decide⟩ = 0 := by
        rw [irrepContrast_def]
        refine ext_inner_right ℝ fun w ↦ ?_
        let e0 : PiLp 2 (fun _ : Fin (sizes 0 - 1) ↦ EuclideanSpace ℝ (Fin 1)) :=
          WithLp.toLp 2 (fun _ ↦ w)
        have hs0 : sizes 0 = 2 := rfl
        have hadj : ⟪(blockContrastOp (m := 3) sizes 0).adjoint
            (gramOp X (collapseOp sizes (irrepProj X sizes γ₀))) ⟨0, by decide⟩, w⟫_ℝ =
            ⟪gramOp X (collapseOp sizes (irrepProj X sizes γ₀)),
              blockContrastOp (m := 3) sizes 0 e0⟫_ℝ := by
          have hfin1 : ∀ f : Fin (sizes 0 - 1) → ℝ,
              ∑ a, f a = f (⟨0, by decide⟩ : Fin (sizes 0 - 1)) := fun f ↦
            Finset.sum_eq_single (⟨0, by decide⟩ : Fin (sizes 0 - 1)) (fun b _ hb ↦ by
              exfalso; apply hb; refine Fin.ext ?_; obtain ⟨bv, hbv⟩ := b
              simp only [hs0] at hbv; omega)
              fun h0 ↦ (h0 (Finset.mem_univ _)).elim
          rw [← LinearMap.adjoint_inner_left]
          symm
          rw [PiLp.inner_apply, hfin1]
        have heq_bc : blockContrastOp (m := 3) sizes 0 e0 = blockEmbed 0 w - blockEmbed 1 w := by
          rw [blockContrastOp_apply sizes 0 (by decide : groupStart sizes 0 + sizes 0 ≤ 3),
            Finset.sum_eq_single (⟨0, by decide⟩ : Fin (sizes 0 - 1))]
          · simp only [e0, hgs0, Nat.zero_add]; rfl
          · intro b _ hb; exfalso; apply hb; refine Fin.ext ?_; obtain ⟨bv, hbv⟩ := b
            simp only [hs0] at hbv; omega
          · intro h0'; exact (h0' (Finset.mem_univ _)).elim
        rw [hadj, heq_bc, inner_sub_right, inner_blockEmbed_right, inner_blockEmbed_right]
        have hgram01 : gramOp X (collapseOp sizes (irrepProj X sizes γ₀)) 0 =
            gramOp X (collapseOp sizes (irrepProj X sizes γ₀)) 1 := by
          simp [gramOp_apply, X, Matrix.toEuclideanLin,
            collapseOp_apply sizes hpart.sum_eq, hg0, hg1]
        rw [hgram01, sub_self, inner_zero_left]
      rw [h0, norm_zero]; norm_num
    · obtain ⟨aval, haval⟩ := a; exfalso; dsimp only [sizes] at haval
      simp only [one_ne_zero, ↓reduceIte] at haval; omega
  have hcoerc : ∀ γ : BlockVec 2 1, 1 * ‖γ‖ ^ 2 ≤ ‖blockDesignOp X (collapseOp sizes γ)‖ ^ 2 := by
    intro γ; rw [one_mul, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    have hb : ∀ u : Fin 3, ‖blockDesignOp X (collapseOp sizes γ) u‖ ^ 2 =
        ‖γ (groupIdx sizes hpart.sum_eq u)‖ ^ 2 := fun u ↦ by
      rw [blockDesignOp_apply, collapseOp_apply sizes hpart.sum_eq, PiLp.norm_sq_eq_of_L2,
        PiLp.norm_sq_eq_of_L2]; simp [X, Matrix.toEuclideanLin]
    rw [Fin.sum_univ_three, hb 0, hb 1, hb 2, hg0, hg1, hg2, Fin.sum_univ_two]
    nlinarith [sq_nonneg ‖γ 0‖]
  have hop : ‖(blockDesignOp X).toContinuousLinearMap‖ ≤ 2 := by
    refine opNorm_blockDesignOp_le_sqrt_sum_frobenius X (by norm_num) ?_
    rw [Fin.sum_univ_three]; norm_num [frobenius_norm_sq_eq, X]
  have hY : Y = blockDesignOp X β₀ + 0 := (add_zero _).symm
  have hsep : ∀ k r : Fin 2, k ≠ r → 2 ≤ ‖γ₀ k - γ₀ r‖ := by
    intro k r hkr; fin_cases k <;> fin_cases r
    · exact absurd rfl hkr
    · have hcomp : |(γ₀ 0 - γ₀ 1) 0| ≤ ‖γ₀ 0 - γ₀ 1‖ :=
        (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (p := 2) (γ₀ 0 - γ₀ 1) 0)
      have hval : (γ₀ 0 - γ₀ 1) 0 = 2 := by dsimp [γ₀]; norm_num
      rwa [hval, abs_of_pos (by norm_num)] at hcomp
    · have hcomp : |(γ₀ 1 - γ₀ 0) 0| ≤ ‖γ₀ 1 - γ₀ 0‖ :=
        (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (p := 2) (γ₀ 1 - γ₀ 0) 0)
      have hval : (γ₀ 1 - γ₀ 0) 0 = -2 := by dsimp [γ₀]; norm_num
      rwa [hval, abs_neg, abs_of_pos (by norm_num)] at hcomp
    · exact absurd rfl hkr
  have hcard_ord : (orderedPairs 3).card ≤ 9 :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
  have hcard_act : (activePairs (m := 3) sizes).card ≤ 9 :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans hcard_ord
  have hest_le : ‖reducedPvfEst sizes X Y l - γ₀‖ ≤ 18 / 20000 := by
    have hb := norm_reducedPvfEst_sub_le hpart.pos hpart.sum_eq hX rfl hY
      (by norm_num : (0 : ℝ) ≤ l) zero_lt_one hcoerc
    simp only [map_zero, norm_zero, mul_zero, zero_add, div_one] at hb
    have hcard_r : ((orderedPairs 3).card : ℝ) ≤ 9 := by exact_mod_cast hcard_ord
    calc ‖reducedPvfEst sizes X Y l - γ₀‖ ≤ 2 * ((orderedPairs 3).card : ℝ) * l := hb
      _ ≤ 2 * 9 * (1 / 20000) := by nlinarith
      _ = 18 / 20000 := by norm_num
  have hsqrt3 : √(3 : ℝ) ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  have hclose : ‖reducedPvfEst sizes X Y l - γ₀‖ < (2 : ℝ) / 3 := by linarith
  have hnoise_bound : (2 / l) * (2 * √((3 : ℝ) / 1) + 1) *
      ‖(blockDesignOp X).adjoint (0 : RespVec (fun _ : Fin 3 ↦ 1))‖ ≤ (1 / 2 : ℝ) / 2 := by
    simp; norm_num
  have hdiff_bound : (2 * √((3 : ℝ) / 1) + 1) *
      (8 * ((activePairs (m := 3) sizes).card : ℝ) / 2) *
      ‖reducedPvfEst sizes X Y l - γ₀‖ ≤ (1 / 2 : ℝ) / 2 := by
    rw [div_one]
    have hcard_r : ((activePairs (m := 3) sizes).card : ℝ) ≤ 9 := by exact_mod_cast hcard_act
    have h1 : 2 * √(3 : ℝ) + 1 ≤ 5 := by linarith
    have h2 : 8 * ((activePairs (m := 3) sizes).card : ℝ) / 2 ≤ 36 := by linarith
    have h3 : (2 * √(3 : ℝ) + 1) * (8 * ((activePairs (m := 3) sizes).card : ℝ) / 2) ≤ 180 := by
      nlinarith [Real.sqrt_nonneg 3]
    have hprod : (2 * √(3 : ℝ) + 1) * (8 * ((activePairs (m := 3) sizes).card : ℝ) / 2) *
        ‖reducedPvfEst sizes X Y l - γ₀‖ ≤ 180 * (18 / 20000) :=
      mul_le_mul h3 hest_le (norm_nonneg _) (by positivity)
    linarith
  obtain ⟨hrec₁, hrec₂⟩ := deterministic_pvf_recovery hpart hX rfl hγ₀ hY
    (by norm_num : (0 : ℝ) < l) zero_lt_one (by norm_num) hcoerc hop
    ⟨by norm_num, by norm_num⟩ hirrep zero_lt_two hsep hclose hnoise_bound hdiff_bound
  exact ⟨hpart, hX, hirrep, hrec₁, hrec₂⟩

end BenchmarkWitness

end Papers.arxiv_2511_06542
