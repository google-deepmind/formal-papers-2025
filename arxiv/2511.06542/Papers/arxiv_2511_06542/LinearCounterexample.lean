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

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2511_06542.ConsistencyLinear

import Mathlib.Analysis.Matrix.Normed

/-!
# Counterexamples to Closed Contrast-Ball Assumption 1 in Linear Regression

Explicit asymptotic counterexamples demonstrating why the literal closed contrast-ball condition in
Assumption 1 and Theorem 2.7 requires both the sharp group-size contrast radius and a strict
interior margin:
1. `theorem_linear_irrep_r3_counterexample`: for group size `r_u = 3`, literal contrast bounds
   `‖irrepContrast X sizes γ₀ u a‖ < 3` can hold strictly while `irrepVector X sizes γ₀` lies
   outside `sameGroupSubdiffSum sizes` and PVF-LASSO fails category collapsing for all `N ≥ 90`.
2. `theorem_linear_irrep_boundary_noise_counterexample`: for `r_u = 2` on the closed boundary
   (`‖irrepContrast X sizes γ₀ 0 0‖ = 2`, `irrepVector X sizes γ₀ ∈ sameGroupSubdiffSum sizes`
   with zero interior margin), mean-zero `O_P(√n)` Rademacher score perturbations keep category
   collapsing probability `≤ 1 / 2` for all `N ≥ 32`.

## Main declarations

- `theorem_linear_irrep_r3_counterexample`
- `theorem_linear_irrep_boundary_noise_counterexample`

## Source correspondence

Counterexamples to the closed contrast-ball formulation of Assumption 1 and Theorem 2.7
(Section 2.3–2.4 of `Collapsing_Categories_for_Regression_with_Mixed_Predictors.tex`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix.Norms.Frobenius NNReal Pointwise

namespace Papers.arxiv_2511_06542

section LinearCounterexamples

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

private lemma kkt_residual_mem_sameGroupSubdiffSum_of_collapsed {m s p : ℕ} {n : Fin m → ℕ}
    {sizes : Fin s → ℕ} (hpos : ∀ u, 0 < sizes u) (hsum : ∑ u, sizes u = m)
    {X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ}
    (hX : ∀ u, Function.Injective (X u).mulVec) {β₀ : BlockVec m p} {γ₀ : BlockVec s p}
    (hβ₀ : β₀ = collapseOp sizes γ₀) {ε Y : RespVec n}
    (hY : Y = blockDesignOp X β₀ + ε) {l : ℝ} (hl : 0 < l)
    {βHat : BlockVec m p} (hmin : IsMinOn (unweightedPvfObj X Y l) Set.univ βHat)
    {γHat : BlockVec s p} (hβHat : βHat = collapseOp sizes γHat)
    (hγHat : Pairwise (fun k r ↦ γHat k ≠ γHat r))
    (hv_eq : betweenSubgrad (m := m) sizes γHat = betweenSubgrad sizes γ₀) :
    irrepVector X sizes γ₀ -
      (2 / l) • (gramOp X (collapseOp sizes (linMapInv (reducedGramOp X sizes)
          ((collapseOp (m := m) sizes).adjoint ((blockDesignOp X).adjoint ε)))) -
        (blockDesignOp X).adjoint ε) ∈
      sameGroupSubdiffSum sizes := by
  let A := collapseOp (m := m) (p := p) sizes
  let M := reducedGramOp X sizes
  let M_inv := linMapInv M
  let v₀ := betweenSubgrad (m := m) sizes γ₀
  let s_ε := (blockDesignOp X).adjoint ε
  have hM_bij := bijective_reducedGramOp hpos hsum hX
  obtain ⟨ξ, hξ_mem, hξ_sum⟩ :=
    (mem_subdifferential_pairPenalty_iff (fun _ _ _ ↦ hl.le)).1
      ((isMinOn_unweightedPvfObj_iff X Y hl.le).1 (hβHat ▸ hmin))
  have hinact_mem : ∀ q ∈ inactivePairs sizes, ξ q ∈ activeSubdiffSet q.1 q.2 := fun q hq ↦ by
    have hmem := hξ_mem q
      ((activePairs_union_inactivePairs (m := m) sizes).symm ▸ Finset.mem_union_right _ hq)
    have heq : A γHat q.1 = A γHat q.2 := by
      dsimp [A]; rw [collapseOp_apply sizes hsum, collapseOp_apply sizes hsum,
        ((mem_inactivePairs_iff sizes hsum).1 hq).2]
    rwa [lemma_subdifferential_vecfuse, ite_eq_left heq] at hmem
  let α : Fin m × Fin m → EuclideanSpace ℝ (Fin p) := fun q ↦
    if hq : q ∈ inactivePairs sizes then
      Classical.choose (mem_activeSubdiffSet_iff.1 (hinact_mem q hq))
    else 0
  have hα_spec : ∀ q ∈ inactivePairs sizes,
      ‖α q‖ ≤ 1 ∧ ξ q = blockEmbed q.1 (α q) - blockEmbed q.2 (α q) := fun q hq ↦ by
    have hs := Classical.choose_spec (mem_activeSubdiffSet_iff.1 (hinact_mem q hq))
    have hα_eq : α q = Classical.choose (mem_activeSubdiffSet_iff.1 (hinact_mem q hq)) := by
      simp only [α, hq, ↓reduceDIte]
    exact ⟨hα_eq ▸ hs.1, (hα_eq ▸ hs.2).symm⟩
  let z_inact : BlockVec m p :=
    ∑ q ∈ inactivePairs sizes, (blockEmbed q.1 (α q) - blockEmbed q.2 (α q))
  have hz_mem : z_inact ∈ sameGroupSubdiffSum sizes :=
    mem_sameGroupSubdiffSum_iff.2 ⟨α, fun q hq ↦ (hα_spec q hq).1, rfl⟩
  have hkkt_eq : -(2 • (gramOp X (A γHat) - (blockDesignOp X).adjoint Y)) =
      l • v₀ + l • z_inact := by
    have hact : ∑ q ∈ activePairs sizes, l • ξ q = l • v₀ := by
      dsimp only [v₀]
      rw [← hv_eq, betweenSubgrad_def, Finset.smul_sum]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hmem := hξ_mem q
        ((activePairs_union_inactivePairs (m := m) sizes).symm ▸ Finset.mem_union_left _ hq)
      have hne : A γHat q.1 ≠ A γHat q.2 := by
        dsimp [A]; rw [collapseOp_apply sizes hsum, collapseOp_apply sizes hsum]
        exact hγHat ((mem_activePairs_iff sizes hsum).1 hq).2
      rw [lemma_subdifferential_vecfuse, ite_eq_right hne, Set.mem_singleton_iff] at hmem
      rw [hmem]
    have hin : ∑ q ∈ inactivePairs sizes, l • ξ q = l • z_inact := by
      dsimp [z_inact]; rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun q hq ↦ by rw [(hα_spec q hq).2]
    rw [hξ_sum, ← activePairs_union_inactivePairs (m := m) sizes,
      Finset.sum_union (disjoint_activePairs_inactivePairs sizes), hact, hin]
  have hY_rew : gramOp X (A γHat) - (blockDesignOp X).adjoint Y =
      gramOp X (A (γHat - γ₀)) - s_ε := by
    rw [hY, hβ₀, map_add, sub_add_eq_sub_sub, map_sub, map_sub, gramOp_def]
    simp only [LinearMap.comp_apply]; abel
  have hadj_inact : A.adjoint z_inact = 0 := by
    have him : A.adjoint z_inact ∈ A.adjoint '' sameGroupSubdiffSum (m := m) (p := p) sizes :=
      ⟨z_inact, hz_mem, rfl⟩
    rwa [lemma_remove_sets_vecfuse sizes, Set.mem_singleton_iff] at him
  have hM_app : ∀ v, A.adjoint (gramOp X (A v)) = M v := fun v ↦ by
    dsimp only [M, A]; rw [reducedGramOp_def]; rfl
  have hγ_eq : (2 : ℝ) • (γHat - γ₀) =
      (2 : ℝ) • M_inv (A.adjoint s_ε) - l • M_inv (A.adjoint v₀) := by
    have h1 := congrArg A.adjoint hkkt_eq
    rw [hY_rew, map_neg, map_nsmul, map_sub, hM_app, map_add, map_smul, map_smul,
      hadj_inact, smul_zero, add_zero] at h1
    simp only [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, smul_sub] at h1
    have hM_eq : (2 : ℝ) • M (γHat - γ₀) = (2 : ℝ) • A.adjoint s_ε - l • A.adjoint v₀ := by
      have h1' := neg_eq_iff_eq_neg.1 h1
      calc (2 : ℝ) • M (γHat - γ₀)
          = ((2 : ℝ) • M (γHat - γ₀) - (2 : ℝ) • A.adjoint s_ε) + (2 : ℝ) • A.adjoint s_ε := by
              abel
        _ = -(l • A.adjoint v₀) + (2 : ℝ) • A.adjoint s_ε := by rw [h1']
        _ = (2 : ℝ) • A.adjoint s_ε - l • A.adjoint v₀ := by abel
    have h2 := congrArg M_inv hM_eq
    rwa [map_smul, linMapInv_apply_apply hM_bij, map_sub, map_smul, map_smul] at h2
  have hz_eq : irrepVector X sizes γ₀ -
      (2 / l) • (gramOp X (A (M_inv (A.adjoint s_ε))) - s_ε) = z_inact := by
    have hk1 := congrArg (l⁻¹ • ·) hkkt_eq
    simp only [smul_add, smul_smul, inv_mul_cancel₀ hl.ne', one_smul] at hk1
    rw [hY_rew, smul_neg, ← Nat.cast_smul_eq_nsmul ℝ 2, Nat.cast_ofNat, smul_smul] at hk1
    have hA2 : (l⁻¹ * 2) • (gramOp X (A (γHat - γ₀)) - s_ε) =
        (1 / l) • gramOp X (A ((2 : ℝ) • (γHat - γ₀))) - (2 / l) • s_ε := by
      rw [smul_sub, map_smul, map_smul, smul_smul]
      congr 1
      · rw [show l⁻¹ * 2 = (1 / l) * 2 by ring]
      · rw [show l⁻¹ * 2 = 2 / l by ring]
    rw [hA2, hγ_eq, map_sub, map_smul, map_smul, map_sub, map_smul, map_smul] at hk1
    rw [irrepVector_def, irrepProj_def]
    let u₁ := gramOp X (A (M_inv (A.adjoint s_ε)))
    let u₂ := gramOp X (A (M_inv (A.adjoint v₀)))
    have hk2 : -((2 / l) • u₁ - u₂ - (2 / l) • s_ε) = v₀ + z_inact := by
      simpa [u₁, u₂, smul_sub, smul_smul, show l⁻¹ * 2 = 2 / l by ring,
        show l⁻¹ * l = 1 by field_simp [hl.ne'], one_smul] using hk1
    calc (u₂ - v₀) - (2 / l) • (u₁ - s_ε)
        = -((2 / l) • u₁ - u₂ - (2 / l) • s_ε) - v₀ := by rw [smul_sub]; abel
      _ = (v₀ + z_inact) - v₀ := by rw [hk2]
      _ = z_inact := by abel
  rwa [hz_eq]

private lemma betweenSubgrad_eq_of_strictAnti {m s : ℕ} (sizes : Fin s → ℕ)
    (hsum : ∑ u, sizes u = m) {γ : BlockVec s 1} (hdesc : ∀ k r : Fin s, k < r → γ r 0 < γ k 0) :
    betweenSubgrad (m := m) sizes γ =
      ∑ q ∈ activePairs (m := m) sizes,
        (blockEmbed q.1 (EuclideanSpace.single 0 1) -
          blockEmbed q.2 (EuclideanSpace.single 0 1)) := by
  rw [betweenSubgrad_def]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  obtain ⟨hq_ord, hq_ne⟩ := (mem_activePairs_iff sizes hsum).1 hq
  have hgi_lt : groupIdx sizes hsum q.1 < groupIdx sizes hsum q.2 := by
    rcases lt_trichotomy (groupIdx sizes hsum q.1) (groupIdx sizes hsum q.2) with hlt | heq | hgt
    · exact hlt
    · exact (hq_ne heq).elim
    · exfalso
      have h1 := (mem_groupMembers sizes _ q.1).1 (mem_groupMembers_groupIdx sizes hsum q.1)
      have h2 := (mem_groupMembers sizes _ q.2).1 (mem_groupMembers_groupIdx sizes hsum q.2)
      have hgs := groupStart_add_le_groupStart sizes hgt
      have hord : q.1.val < q.2.val := mem_orderedPairs.1 hq_ord
      omega
  have hpos : 0 < collapseOp sizes γ q.1 0 - collapseOp sizes γ q.2 0 := by
    rw [collapseOp_apply sizes hsum, collapseOp_apply sizes hsum]
    exact sub_pos.2 (hdesc _ _ hgi_lt)
  have hvec : collapseOp sizes γ q.1 - collapseOp sizes γ q.2 =
      EuclideanSpace.single (0 : Fin 1) (collapseOp sizes γ q.1 0 - collapseOp sizes γ q.2 0) := by
    ext j; fin_cases j; simp
  have hs1 : (collapseOp sizes γ q.1 0 - collapseOp sizes γ q.2 0)⁻¹ •
      EuclideanSpace.single (0 : Fin 1) (collapseOp sizes γ q.1 0 - collapseOp sizes γ q.2 0) =
      EuclideanSpace.single (0 : Fin 1) 1 := by
    ext j; fin_cases j; simp [inv_mul_cancel₀ hpos.ne']
  rw [hvec, PiLp.norm_single, Real.norm_of_nonneg hpos.le, hs1]

private lemma constScaled_rates {m : ℕ} (c : ℕ) (hc : 0 < c) (n : ℕ → Fin m → ℕ)
    (htot : ∀ N, totalSampleSize (n N) = c * (N + 1) ^ 4) :
    Tendsto (fun N ↦ √(totalSampleSize (n N) : ℝ) / ((N + 1 : ℕ) : ℝ) ^ 3) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ ((N + 1 : ℕ) : ℝ) ^ 3 / (totalSampleSize (n N) : ℝ)) atTop (𝓝 0) := by
  have hc_r : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
  have heq1 : (fun N : ℕ ↦ √(totalSampleSize (n N) : ℝ) / ((N + 1 : ℕ) : ℝ) ^ 3) =
      fun N : ℕ ↦ √(c : ℝ) * (((N : ℝ) + 1)⁻¹) := funext fun N ↦ by
    rw [htot]; push_cast
    have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hsq : √((c : ℝ) * ((N : ℝ) + 1) ^ 4) = √(c : ℝ) * ((N : ℝ) + 1) ^ 2 := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _),
        show ((N : ℝ) + 1) ^ 4 = (((N : ℝ) + 1) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rw [hsq]; field_simp [hN.ne']
  have heq2 : (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) ^ 3 / (totalSampleSize (n N) : ℝ)) =
      fun N : ℕ ↦ (1 / (c : ℝ)) * (((N : ℝ) + 1)⁻¹) := funext fun N ↦ by
    rw [htot]; push_cast
    have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    field_simp [hN.ne', hc_r]
  have hinv := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  exact ⟨by rw [heq1]; simpa using (tendsto_const_nhds (x := √(c : ℝ))).mul hinv,
    by rw [heq2]; simpa using (tendsto_const_nhds (x := (1 / (c : ℝ)))).mul hinv⟩

private lemma constScaled_op_props {m : ℕ} (base : Fin m → ℕ) (hbase : ∀ u, 0 < base u) (N : ℕ) :
    let n : Fin m → ℕ := fun u ↦ base u * (N + 1) ^ 4
    let X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin 1) ℝ := fun _ _ _ ↦ 1
    (∀ u, Function.Injective (X u).mulVec) ∧
      ‖(blockDesignOp X).toContinuousLinearMap‖ ≤ 1 * √(totalSampleSize n : ℝ) ∧
      (∀ z : BlockVec m 1, ∀ u : Fin m,
        gramOp X z u 0 = ((base u : ℝ) * (N + 1 : ℝ) ^ 4) * z u 0) ∧
      (∀ β : BlockVec m 1, ‖blockDesignOp X β‖ ^ 2 =
        ((N + 1 : ℝ) ^ 4) * ∑ u : Fin m, (base u : ℝ) * (β u 0) ^ 2) := by
  intro n X
  have hX_app : ∀ (u : Fin m) (v : EuclideanSpace ℝ (Fin 1)) (i : Fin (n u)),
      (X u).toEuclideanLin v i = v 0 := fun u v i ↦ by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      PiLp.toLp_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
    simp [X]
  have hX_gram : ∀ (u : Fin m) (v : EuclideanSpace ℝ (Fin 1)),
      ((X u).transpose * X u).toEuclideanLin v 0 = (n u : ℝ) * v 0 := fun u v ↦ by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      PiLp.toLp_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.mul_apply,
      Matrix.transpose_apply]
    simp [X, Finset.sum_const]
  refine ⟨fun u v₁ v₂ hv ↦ ?_, ?_, fun z u ↦ ?_, fun β ↦ ?_⟩
  · ext j; fin_cases j
    have h0 := congrFun hv ⟨0, by dsimp [n]; exact mul_pos (hbase u) (by positivity)⟩
    simpa [X, Matrix.mulVec, dotProduct] using h0
  · rw [one_mul]
    refine opNorm_blockDesignOp_le_sqrt_sum_frobenius X (Real.sqrt_nonneg _) ?_
    rw [Real.sq_sqrt (Nat.cast_nonneg _), totalSampleSize_def, Nat.cast_sum]
    refine le_of_eq (Finset.sum_congr rfl fun u _ ↦ ?_)
    rw [frobenius_norm_sq_eq]; simp [X]
  · rw [gramOp_apply, hX_gram]
    dsimp [n]; push_cast; ring
  · rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [blockDesignOp_apply, PiLp.norm_sq_eq_of_L2]
    have ht : ∀ i : Fin (n u), ‖(X u).toEuclideanLin (β u) i‖ ^ 2 = (β u 0) ^ 2 := fun i ↦ by
      rw [hX_app, Real.norm_eq_abs, sq_abs]
    simp_rw [ht, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul, n]
    push_cast; ring

private lemma irrepVector_constScaled {m s : ℕ} {sizes : Fin s → ℕ}
    (hpos : ∀ u, 0 < sizes u) (hsum : ∑ u, sizes u = m) (base : Fin m → ℕ)
    (hbase : ∀ u, 0 < base u) (N : ℕ) (γ₀ γ_ir : BlockVec s 1)
    (hdiag : ∀ u : Fin s,
      (∑ j ∈ groupMembers sizes u, (base j : ℝ)) * γ_ir u 0 =
        ∑ j ∈ groupMembers sizes u, betweenSubgrad (m := m) sizes γ₀ j 0) :
    let X : ∀ u : Fin m, Matrix (Fin (base u * (N + 1) ^ 4)) (Fin 1) ℝ := fun _ _ _ ↦ 1
    let γ_sc : BlockVec s 1 := ((N + 1 : ℝ) ^ 4)⁻¹ • γ_ir
    irrepProj X sizes γ₀ = γ_sc ∧
      ∀ k : Fin m, irrepVector X sizes γ₀ k 0 =
        (base k : ℝ) * γ_ir (groupIdx sizes hsum k) 0 - betweenSubgrad (m := m) sizes γ₀ k 0 := by
  intro X γ_sc
  obtain ⟨hX, _, hgram, _⟩ := constScaled_op_props base hbase N
  have hN4 : ((N : ℝ) + 1) ^ 4 ≠ 0 := by positivity
  have hpi : ∀ (t : Finset (Fin m)) (f : Fin m → EuclideanSpace ℝ (Fin 1)),
      (∑ x ∈ t, f x) 0 = ∑ x ∈ t, f x 0 := fun t f ↦ by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have hred : reducedGramOp X sizes γ_sc =
      (collapseOp (m := m) sizes).adjoint (betweenSubgrad (m := m) sizes γ₀) := by
    rw [reducedGramOp_def]
    ext u i; fin_cases i
    rw [LinearMap.comp_apply, LinearMap.comp_apply, adjoint_collapseOp_apply,
      adjoint_collapseOp_apply]
    have hlhs : ∑ x ∈ groupMembers sizes u, gramOp X (collapseOp sizes γ_sc) x 0 =
        (∑ x ∈ groupMembers sizes u, (base x : ℝ)) * γ_ir u 0 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      dsimp only [X]
      rw [hgram, collapseOp_apply sizes hsum,
        (mem_groupMembers_iff_groupIdx_eq sizes hsum).1 hx]
      simp [γ_sc]; field_simp [hN4]
    change (∑ x ∈ groupMembers sizes u, gramOp X (collapseOp sizes γ_sc) x) 0 =
      (∑ x ∈ groupMembers sizes u, betweenSubgrad (m := m) sizes γ₀ x) 0
    rw [hpi, hpi]
    exact hlhs.trans (hdiag u)
  have hinv : irrepProj X sizes γ₀ = γ_sc := by
    rw [irrepProj_def, ← hred]
    exact linMapInv_apply_apply (bijective_reducedGramOp hpos hsum hX) γ_sc
  refine ⟨hinv, fun k ↦ ?_⟩
  rw [irrepVector_def, hinv, PiLp.sub_apply, PiLp.sub_apply]
  dsimp only [X]
  rw [hgram, collapseOp_apply sizes hsum]
  simp [γ_sc]; field_simp [hN4]

/-- **Counterexample to closed contrast-ball Assumption 1 for group size `r_u ≥ 3` (Assumption 1
& Theorem 2.7)**:
On `m = 6`, `p = 1`, `sizes = ![3, 1, 1, 1]`, `γ₀ = (3, 2, 1, 0)`, `n N u = base_n u * (N + 1) ^ 4`
with `base_n = ![16, 9, 1, 1, 1, 1]`, constant-`1` block designs `X N`, tuning
`lam N = (N + 1) ^ 3`, and noiseless responses `Y N = X N β₀`:
1. Full design conditioning, coercivity, operator norm, and `√n_N ≪ lam N ≪ n_N` rates hold.
2. Literal closed contrast-ball Assumption 1 holds **strictly** for all `N`
   (`‖irrepContrast (X N) sizes γ₀ u a‖ ≤ 72 / 26 < 3 = sizes 0`).
3. Yet `irrepVector (X N) sizes γ₀ ∉ sameGroupSubdiffSum sizes` (`irrepVector 0 0 = 33 / 13 > 2`),
   and for every `N ≥ 90`, `pvfLinearEst (X N) (X N β₀) (lam N)` fails category collapsing. -/
theorem theorem_linear_irrep_r3_counterexample :
    let sizes : Fin 4 → ℕ := ![3, 1, 1, 1]
    let γ₀ : BlockVec 4 1 := WithLp.toLp 2
      ![EuclideanSpace.single 0 3, EuclideanSpace.single 0 2,
        EuclideanSpace.single 0 1, EuclideanSpace.single 0 0]
    let β₀ : BlockVec 6 1 := collapseOp sizes γ₀
    let base_n : Fin 6 → ℕ := ![16, 9, 1, 1, 1, 1]
    let n : ℕ → Fin 6 → ℕ := fun N u ↦ base_n u * (N + 1) ^ 4
    let X : ∀ N : ℕ, ∀ u : Fin 6, Matrix (Fin (n N u)) (Fin 1) ℝ := fun _ _ _ _ ↦ 1
    let lam : ℕ → ℝ := fun N ↦ ((N + 1 : ℕ) : ℝ) ^ 3
    IsContiguousPartition (m := 6) 1 sizes ∧
      (∀ N, 0 < totalSampleSize (n N)) ∧ (∀ N, 0 < lam N) ∧
      Tendsto (fun N ↦ √(totalSampleSize (n N) : ℝ) / lam N) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ lam N / (totalSampleSize (n N) : ℝ)) atTop (𝓝 0) ∧
      (∀ N u, Function.Injective (X N u).mulVec) ∧
      (∀ N (γ : BlockVec 4 1),
        (1 / 29 : ℝ) * (totalSampleSize (n N) : ℝ) * ‖γ‖ ^ 2 ≤
          ‖blockDesignOp (X N) (collapseOp sizes γ)‖ ^ 2) ∧
      (∀ N, ‖(blockDesignOp (X N)).toContinuousLinearMap‖ ≤
        1 * √(totalSampleSize (n N) : ℝ)) ∧
      (∀ N (u : Fin 4) (a : Fin (sizes u - 1)),
        ‖irrepContrast (X N) sizes γ₀ u a‖ < (sizes u : ℝ)) ∧
      (∀ N, irrepVector (X N) sizes γ₀ ∉ sameGroupSubdiffSum sizes) ∧
      ∀ N, 90 ≤ N →
        ¬ ∀ i j : Fin 6, i < j →
          (pvfLinearEst (X N) (blockDesignOp (X N) β₀) (lam N) i =
            pvfLinearEst (X N) (blockDesignOp (X N) β₀) (lam N) j ↔ β₀ i = β₀ j) := by
  intro sizes γ₀ β₀ base_n n X lam
  have hpart : IsContiguousPartition (m := 6) 1 sizes := by
    rw [isContiguousPartition_def]
    exact ⟨fun u ↦ by fin_cases u <;> decide, by decide, by decide,
      fun u ↦ by fin_cases u <;> decide⟩
  have hbase : ∀ u : Fin 6, 0 < base_n u := fun u ↦ by fin_cases u <;> decide
  have htot : ∀ N, totalSampleSize (n N) = 29 * (N + 1) ^ 4 := fun N ↦ by
    rw [totalSampleSize_def, Fin.sum_univ_six]; dsimp [n, base_n]; ring
  obtain ⟨hlam_lo, hlam_hi⟩ := constScaled_rates 29 (by norm_num) n htot
  have hgi0 : groupIdx sizes hpart.sum_eq 0 = 0 :=
    groupIdx_mk_groupStart sizes hpart.sum_eq (hpart.pos 0)
  have hgi1 : groupIdx sizes hpart.sum_eq 1 = 0 := by
    rw [← mem_groupMembers_iff_groupIdx_eq sizes hpart.sum_eq, mem_groupMembers]; decide
  have hgi2 : groupIdx sizes hpart.sum_eq 2 = 0 := by
    rw [← mem_groupMembers_iff_groupIdx_eq sizes hpart.sum_eq, mem_groupMembers]; decide
  have hgi3 : groupIdx sizes hpart.sum_eq 3 = 1 :=
    groupIdx_mk_groupStart sizes hpart.sum_eq (hpart.pos 1)
  have hgi4 : groupIdx sizes hpart.sum_eq 4 = 2 :=
    groupIdx_mk_groupStart sizes hpart.sum_eq (hpart.pos 2)
  have hgi5 : groupIdx sizes hpart.sum_eq 5 = 3 :=
    groupIdx_mk_groupStart sizes hpart.sum_eq (hpart.pos 3)
  have hbd_sq : ∀ N (γ : BlockVec 4 1),
      ‖blockDesignOp (X N) (collapseOp sizes γ)‖ ^ 2 =
        ((N + 1 : ℝ) ^ 4) * (26 * (γ 0 0) ^ 2 + (γ 1 0) ^ 2 + (γ 2 0) ^ 2 + (γ 3 0) ^ 2) := by
    intro N γ
    rw [(constScaled_op_props base_n hbase N).2.2.2 (collapseOp sizes γ), Fin.sum_univ_six]
    simp only [collapseOp_apply sizes hpart.sum_eq, hgi0, hgi1, hgi2, hgi3, hgi4, hgi5, base_n]
    push_cast; ring
  have hcoerc : ∀ N (γ : BlockVec 4 1),
      (1 / 29 : ℝ) * (totalSampleSize (n N) : ℝ) * ‖γ‖ ^ 2 ≤
        ‖blockDesignOp (X N) (collapseOp sizes γ)‖ ^ 2 := fun N γ ↦ by
    rw [htot, hbd_sq, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]
    have hgn : ∀ u : Fin 4, ‖γ u‖ ^ 2 = (γ u 0) ^ 2 := fun u ↦ by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]; simp [Real.norm_eq_abs, sq_abs]
    rw [hgn 0, hgn 1, hgn 2, hgn 3]
    push_cast
    calc (1 / 29 : ℝ) * (29 * ((N : ℝ) + 1) ^ 4) *
            ((γ 0 0) ^ 2 + (γ 1 0) ^ 2 + (γ 2 0) ^ 2 + (γ 3 0) ^ 2)
        = ((N + 1 : ℝ) ^ 4) * ((γ 0 0) ^ 2 + (γ 1 0) ^ 2 + (γ 2 0) ^ 2 + (γ 3 0) ^ 2) := by ring
      _ ≤ ((N + 1 : ℝ) ^ 4) *
            (26 * (γ 0 0) ^ 2 + (γ 1 0) ^ 2 + (γ 2 0) ^ 2 + (γ 3 0) ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (γ 0 0)]) (by positivity)
  have hγ₀_desc : ∀ k r : Fin 4, k < r → γ₀ r 0 < γ₀ k 0 := by
    intro k r hkr; fin_cases k <;> fin_cases r <;> first | exact absurd hkr (by decide) |
      (dsimp [γ₀]; norm_num)
  have hbt0 : betweenSubgrad (m := 6) sizes γ₀ = WithLp.toLp 2
      ![EuclideanSpace.single 0 3, EuclideanSpace.single 0 3, EuclideanSpace.single 0 3,
        EuclideanSpace.single 0 (-1), EuclideanSpace.single 0 (-3),
        EuclideanSpace.single 0 (-5)] := by
    rw [betweenSubgrad_eq_of_strictAnti sizes hpart.sum_eq hγ₀_desc]
    have hact : activePairs (m := 6) sizes =
        {(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5),
          (3, 4), (3, 5), (4, 5)} := by decide
    rw [hact]
    ext u i; fin_cases i
    fin_cases u <;> simp [blockEmbed_apply_self, blockEmbed_apply_of_ne] <;> norm_num
  have hir_coord : ∀ N (k : Fin 6), irrepVector (X N) sizes γ₀ k 0 =
      (![33 / 13, 3 / 26, -69 / 26, 0, 0, 0] : Fin 6 → ℝ) k := by
    intro N k
    let γ_ir : BlockVec 4 1 := WithLp.toLp 2
      ![EuclideanSpace.single 0 (9 / 26), EuclideanSpace.single 0 (-1),
        EuclideanSpace.single 0 (-3), EuclideanSpace.single 0 (-5)]
    have hir := (irrepVector_constScaled hpart.pos hpart.sum_eq base_n hbase N γ₀ γ_ir (fun u ↦ by
      have hgm0 : groupMembers (m := 6) sizes 0 = {0, 1, 2} := by decide
      have hgm1 : groupMembers (m := 6) sizes 1 = {3} := by decide
      have hgm2 : groupMembers (m := 6) sizes 2 = {4} := by decide
      have hgm3 : groupMembers (m := 6) sizes 3 = {5} := by decide
      rw [hbt0]
      fin_cases u <;> simp [hgm0, hgm1, hgm2, hgm3, base_n, γ_ir]; norm_num)).2 k
    rw [hir, hbt0]
    fin_cases k <;> simp [base_n, γ_ir, hgi0, hgi1, hgi2, hgi3, hgi4, hgi5] <;> norm_num
  have hcont_lt : ∀ N (u : Fin 4) (a : Fin (sizes u - 1)),
      ‖irrepContrast (X N) sizes γ₀ u a‖ < (sizes u : ℝ) := by
    intro N u a
    have hu4 : ∀ w : Fin 4, w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by decide
    rcases hu4 u with rfl | rfl | rfl | rfl
    · have hcon : irrepContrast (X N) sizes γ₀ 0 a =
          irrepVector (X N) sizes γ₀ ⟨a.val, by have := a.isLt; simp [sizes] at this; omega⟩ -
          irrepVector (X N) sizes γ₀ ⟨a.val + 1, by
            have := a.isLt; simp [sizes] at this; omega⟩ := by
        rw [← adjoint_blockContrastOp_irrepVector sizes hpart.sum_eq (X N) γ₀ 0]
        refine ext_inner_right ℝ fun w ↦ ?_
        let δ : PiLp 2 (fun _ : Fin (sizes 0 - 1) ↦ EuclideanSpace ℝ (Fin 1)) := PiLp.single 2 a w
        have h1 : ⟪(blockContrastOp sizes 0).adjoint (irrepVector (X N) sizes γ₀), δ⟫_ℝ =
            ⟪(blockContrastOp sizes 0).adjoint (irrepVector (X N) sizes γ₀) a, w⟫_ℝ := by
          rw [PiLp.inner_apply, Finset.sum_eq_single a]
          · simp [δ]
          · intro b _ hba; simp [δ, hba]
          · intro ha'; exact (ha' (Finset.mem_univ _)).elim
        have h2 : ⟪(blockContrastOp sizes 0).adjoint (irrepVector (X N) sizes γ₀), δ⟫_ℝ =
            ⟪irrepVector (X N) sizes γ₀ ⟨a.val, by have := a.isLt; simp [sizes] at this; omega⟩ -
              irrepVector (X N) sizes γ₀ ⟨a.val + 1, by
                have := a.isLt; simp [sizes] at this; omega⟩, w⟫_ℝ := by
          have hgs0 : groupStart sizes 0 = 0 := rfl
          rw [LinearMap.adjoint_inner_left,
            blockContrastOp_apply sizes 0 (by decide : groupStart sizes 0 + sizes 0 ≤ 6),
            inner_sum, Finset.sum_eq_single a]
          · simp [δ, hgs0, inner_sub_right, inner_blockEmbed_right, inner_sub_left]
          · intro b _ hba; simp [δ, hba]
          · intro ha'; exact (ha' (Finset.mem_univ _)).elim
        rw [← h1, h2]
      rw [hcon]
      have hsub_norm : ∀ i j : Fin 6,
          ‖irrepVector (X N) sizes γ₀ i - irrepVector (X N) sizes γ₀ j‖ =
            |irrepVector (X N) sizes γ₀ i 0 - irrepVector (X N) sizes γ₀ j 0| := fun i j ↦ by
        rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]
        simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
      have ha2 : ∀ b : Fin (sizes 0 - 1),
          b = ⟨0, by simp [sizes]⟩ ∨ b = ⟨1, by simp [sizes]⟩ := by decide
      rcases ha2 a with rfl | rfl
      · rw [hsub_norm, hir_coord, hir_coord]; dsimp [sizes]; norm_num
      · rw [hsub_norm, hir_coord, hir_coord]; dsimp [sizes]; norm_num
    · exfalso; have := a.isLt; simp [sizes] at this
    · exfalso; have := a.isLt; simp [sizes] at this
    · exfalso; have := a.isLt; simp [sizes] at this
  have hnot_mem : ∀ N, irrepVector (X N) sizes γ₀ ∉ sameGroupSubdiffSum sizes := by
    intro N hmem
    obtain ⟨α, hα_le, hα_sum⟩ := mem_sameGroupSubdiffSum_iff.1 hmem
    have hinact : inactivePairs (m := 6) sizes = {(0, 1), (0, 2), (1, 2)} := by decide
    rw [hinact] at hα_sum
    have hc0 := congrArg (fun z : BlockVec 6 1 ↦ z 0 0) hα_sum
    simp only [Finset.sum_insert (by decide : (0, 1) ∉ ({(0, 2), (1, 2)} :
        Finset (Fin 6 × Fin 6))),
      Finset.sum_insert (by decide : (0, 2) ∉ ({(1, 2)} : Finset (Fin 6 × Fin 6))),
      Finset.sum_singleton, PiLp.add_apply, PiLp.sub_apply, blockEmbed_apply_self,
      blockEmbed_apply_of_ne (by decide : (0 : Fin 6) ≠ 1),
      blockEmbed_apply_of_ne (by decide : (0 : Fin 6) ≠ 2), sub_zero, add_zero] at hc0
    rw [hir_coord N 0] at hc0
    have h1 : |α (0, 1) 0| ≤ 1 := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (p := 2) (α (0, 1)) 0).trans
        (hα_le (0, 1) (by decide))
    have h2 : |α (0, 2) 0| ≤ 1 := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (p := 2) (α (0, 2)) 0).trans
        (hα_le (0, 2) (by decide))
    have htri := abs_add_le (α (0, 1) 0) (α (0, 2) 0)
    rw [hc0] at htri; norm_num at htri; linarith
  have hfail : ∀ N, 90 ≤ N →
      ¬ ∀ i j : Fin 6, i < j →
        (pvfLinearEst (X N) (blockDesignOp (X N) β₀) (lam N) i =
          pvfLinearEst (X N) (blockDesignOp (X N) β₀) (lam N) j ↔ β₀ i = β₀ j) := by
    intro N hN90 hrec
    have hγ₀_pw : Pairwise (fun k r : Fin 4 ↦ γ₀ k ≠ γ₀ r) := fun k r hkr heq ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
      fin_cases k <;> fin_cases r <;> first | exact hkr rfl | norm_num [γ₀] at h0
    obtain ⟨γHat, hβHat, hγHat_pw⟩ :=
      (lemma_A_hat_gamma sizes hpart.pos hpart.sum_eq rfl hγ₀_pw).1 hrec
    have hmin := pvfLinearEst_isMinOn
      (constScaled_op_props base_n hbase N).1 (blockDesignOp (X N) β₀) (by positivity : 0 ≤ lam N)
    have hle_obj : unweightedPvfObj (X N) (blockDesignOp (X N) β₀) (lam N) (collapseOp sizes γHat) ≤
        unweightedPvfObj (X N) (blockDesignOp (X N) β₀) (lam N) β₀ := by
      rw [← hβHat]; exact hmin (Set.mem_univ β₀)
    rw [hβHat] at hmin
    rw [unweightedPvfObj_eq_norm_sq_add, unweightedPvfObj_eq_norm_sq_add] at hle_obj
    have hpen_β₀ : pairPenalty (fun _ _ ↦ lam N) β₀ = 22 * lam N := by
      let v6 : Fin 6 → ℝ := fun k ↦ if k.val < 3 then 3 else 5 - (k.val : ℝ)
      have hβ₀_0 : ∀ k : Fin 6, β₀ k 0 = v6 k := fun k ↦ by
        fin_cases k <;> simp [v6, β₀, collapseOp_apply sizes hpart.sum_eq,
          hgi0, hgi1, hgi2, hgi3, hgi4, hgi5, γ₀] <;> norm_num
      have hpn_val : ∀ i j : Fin 6, pairNorm i j β₀ = |v6 i - v6 j| := fun i j ↦ by
        rw [pairNorm_apply, PiLp.norm_eq_of_L2, Fin.sum_univ_one]
        simp [PiLp.sub_apply, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, hβ₀_0 i, hβ₀_0 j]
      rw [pairPenalty_def, orderedPairs_def, Finset.sum_filter, Fintype.sum_prod_type,
        Fin.sum_univ_six]
      simp_rw [Fin.sum_univ_six, hpn_val, v6]
      norm_num [Fin.lt_def]; ring
    have hpen_nn : 0 ≤ pairPenalty (fun _ _ ↦ lam N) (collapseOp sizes γHat) :=
      pairPenalty_nonneg (m := 6) (fun _ _ _ ↦ by positivity) _
    have hdiff_sq : ‖blockDesignOp (X N) (collapseOp sizes (γHat - γ₀))‖ ^ 2 ≤ 22 * lam N := by
      have heq_y : blockDesignOp (X N) β₀ - blockDesignOp (X N) (collapseOp sizes γHat) =
          -blockDesignOp (X N) (collapseOp sizes (γHat - γ₀)) := by
        dsimp only [β₀]; rw [map_sub, map_sub, neg_sub]
      rw [heq_y, norm_neg] at hle_obj
      simp only [sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add] at hle_obj
      linarith
    have hbd_lo : ((N + 1 : ℝ) ^ 4) * ‖γHat - γ₀‖ ^ 2 ≤
        ‖blockDesignOp (X N) (collapseOp sizes (γHat - γ₀))‖ ^ 2 := by
      rw [hbd_sq, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]
      have hgn : ∀ u : Fin 4, ‖(γHat - γ₀) u‖ ^ 2 = ((γHat - γ₀) u 0) ^ 2 := fun u ↦ by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]; simp [Real.norm_eq_abs, sq_abs]
      rw [hgn 0, hgn 1, hgn 2, hgn 3]
      exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ((γHat - γ₀) 0 0)]) (by positivity)
    have hnorm_lt : ‖γHat - γ₀‖ < 1 / 2 := by
      have hpos4 : (0 : ℝ) < (N + 1 : ℝ) ^ 4 := by positivity
      have h91 : (91 : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hN90
      have hdiv : 22 * lam N / (N + 1 : ℝ) ^ 4 < 1 / 4 := by
        dsimp [lam]; push_cast
        rw [div_lt_div_iff₀ hpos4 (by norm_num : (0 : ℝ) < 4)]
        nlinarith [sq_nonneg ((N : ℝ) + 1)]
      have hsq_lt : ‖γHat - γ₀‖ ^ 2 < (1 / 2 : ℝ) ^ 2 :=
        ((le_div_iff₀' hpos4).2 (hbd_lo.trans hdiff_sq)).trans_lt (by linarith)
      nlinarith [norm_nonneg (γHat - γ₀)]
    have hcomp_lt : ∀ k : Fin 4, |γHat k 0 - γ₀ k 0| < 1 / 2 := fun k ↦ by
      have h1 : |γHat k 0 - γ₀ k 0| ≤ ‖(γHat - γ₀) k‖ := by
        simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (p := 2) ((γHat - γ₀) k) 0
      exact (h1.trans (PiLp.norm_apply_le (p := 2) (γHat - γ₀) k)).trans_lt hnorm_lt
    have hv_eq : betweenSubgrad (m := 6) sizes γHat = betweenSubgrad sizes γ₀ := by
      rw [betweenSubgrad_eq_of_strictAnti sizes hpart.sum_eq hγ₀_desc]
      refine betweenSubgrad_eq_of_strictAnti sizes hpart.sum_eq fun k r hkr ↦ ?_
      have hk := abs_lt.1 (hcomp_lt k)
      have hr := abs_lt.1 (hcomp_lt r)
      have hgap : γ₀ r 0 + 1 ≤ γ₀ k 0 := by
        fin_cases k <;> fin_cases r <;> first | exact absurd hkr (by decide) |
          (dsimp [γ₀]; norm_num)
      linarith
    have hY0 : blockDesignOp (X N) β₀ = blockDesignOp (X N) β₀ + 0 := (add_zero _).symm
    have hres := kkt_residual_mem_sameGroupSubdiffSum_of_collapsed hpart.pos hpart.sum_eq
      (constScaled_op_props base_n hbase N).1 rfl hY0 (by positivity : 0 < lam N)
      hmin rfl hγHat_pw hv_eq
    simp only [map_zero, sub_zero, smul_zero] at hres
    exact hnot_mem N hres
  exact ⟨hpart, fun N ↦ by rw [htot]; positivity, fun N ↦ by dsimp [lam]; positivity,
    hlam_lo, hlam_hi, fun N ↦ (constScaled_op_props base_n hbase N).1, hcoerc,
    fun N ↦ (constScaled_op_props base_n hbase N).2.1, hcont_lt, hnot_mem, hfail⟩

/-- **Closed-boundary noise counterexample (Assumption 1 & Theorem 2.7)**:
On `m = 4`, `p = 1`, `sizes = ![2, 1, 1]`, `γ₀ = (2, 1, 0)`, `n N u = base_n u * (N + 1) ^ 4`
with `base_n = ![3, 1, 1, 1]`, constant-`1` block designs `X N`, tuning `lam N = (N + 1) ^ 3`,
and Rademacher noise `ε N` on `(N + 1) ^ 2` rows of category `0`
(`‖X_Nᵀ ε_N‖ = (N + 1) ^ 2 ≤ √n_N`):
1. Design conditioning, coercivity, operator norm, mean-zero `O_P(√n)` score, and `√n ≪ λ ≪ n`
   hold.
2. Literal closed contrast-ball Assumption 1 holds on the boundary
   (`‖irrepContrast‖ = 2 = sizes 0`), and `irrepVector (X N) sizes γ₀ ∈ sameGroupSubdiffSum sizes`
   (with zero interior margin).
3. Yet for every `N ≥ 32`, category collapsing holds with probability at most `1 / 2`, so recovery
   probability does **not** tend to `1`. -/
theorem theorem_linear_irrep_boundary_noise_counterexample :
    let sizes : Fin 3 → ℕ := ![2, 1, 1]
    let γ₀ : BlockVec 3 1 := WithLp.toLp 2
      ![EuclideanSpace.single 0 2, EuclideanSpace.single 0 1, EuclideanSpace.single 0 0]
    let β₀ : BlockVec 4 1 := collapseOp sizes γ₀
    let base_n : Fin 4 → ℕ := ![3, 1, 1, 1]
    let n : ℕ → Fin 4 → ℕ := fun N u ↦ base_n u * (N + 1) ^ 4
    let X : ∀ N : ℕ, ∀ u : Fin 4, Matrix (Fin (n N u)) (Fin 1) ℝ := fun _ _ _ _ ↦ 1
    let lam : ℕ → ℝ := fun N ↦ ((N + 1 : ℕ) : ℝ) ^ 3
    let P : Measure Bool := ((1 / 2 : ℝ≥0∞)) • (Measure.dirac true + Measure.dirac false)
    let ε : ∀ N : ℕ, Bool → RespVec (n N) := fun N ω ↦ WithLp.toLp 2 fun u ↦ WithLp.toLp 2 fun i ↦
      if u = 0 ∧ i.val < (N + 1) ^ 2 then (if ω then 1 else -1) else 0
    IsProbabilityMeasure P ∧ IsContiguousPartition (m := 4) 1 sizes ∧
      (∀ N, 0 < totalSampleSize (n N)) ∧ (∀ N, 0 < lam N) ∧
      Tendsto (fun N ↦ √(totalSampleSize (n N) : ℝ) / lam N) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ lam N / (totalSampleSize (n N) : ℝ)) atTop (𝓝 0) ∧
      (∀ N u, Function.Injective (X N u).mulVec) ∧
      (∀ N (γ : BlockVec 3 1),
        (1 / 6 : ℝ) * (totalSampleSize (n N) : ℝ) * ‖γ‖ ^ 2 ≤
          ‖blockDesignOp (X N) (collapseOp sizes γ)‖ ^ 2) ∧
      (∀ N, ‖(blockDesignOp (X N)).toContinuousLinearMap‖ ≤
        1 * √(totalSampleSize (n N) : ℝ)) ∧
      (∀ N u i, ∫ ω, ε N ω u i ∂P = 0) ∧
      (∀ N ω, ‖(blockDesignOp (X N)).adjoint (ε N ω)‖ ≤ 1 * √(totalSampleSize (n N) : ℝ)) ∧
      (∀ N, (∀ (u : Fin 3) (a : Fin (sizes u - 1)),
        ‖irrepContrast (X N) sizes γ₀ u a‖ ≤ (sizes u : ℝ)) ∧
        irrepVector (X N) sizes γ₀ ∈ sameGroupSubdiffSum sizes) ∧
      (∀ N, 32 ≤ N →
        P.real {ω | ∀ i j : Fin 4, i < j →
          (pvfLinearEst (X N) (blockDesignOp (X N) β₀ + ε N ω) (lam N) i =
            pvfLinearEst (X N) (blockDesignOp (X N) β₀ + ε N ω) (lam N) j ↔ β₀ i = β₀ j)} ≤
          1 / 2) ∧
      ¬ Tendsto (fun N ↦ P.real {ω | ∀ i j : Fin 4, i < j →
          (pvfLinearEst (X N) (blockDesignOp (X N) β₀ + ε N ω) (lam N) i =
            pvfLinearEst (X N) (blockDesignOp (X N) β₀ + ε N ω) (lam N) j ↔ β₀ i = β₀ j)})
        atTop (𝓝 1) := by
  intro sizes γ₀ β₀ base_n n X lam P ε
  have hP : IsProbabilityMeasure P := ⟨by
    dsimp [P]
    rw [smul_apply, add_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, one_div,
      show (1 : ℝ≥0∞) + 1 = 2 by norm_num, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩
  have hpart : IsContiguousPartition (m := 4) 1 sizes := by
    rw [isContiguousPartition_def]
    exact ⟨fun u ↦ by fin_cases u <;> decide, by decide, by decide,
      fun u ↦ by fin_cases u <;> decide⟩
  have hbase : ∀ u : Fin 4, 0 < base_n u := fun u ↦ by fin_cases u <;> decide
  have htot : ∀ N, totalSampleSize (n N) = 6 * (N + 1) ^ 4 := fun N ↦ by
    rw [totalSampleSize_def, Fin.sum_univ_four]; dsimp [n, base_n]; ring
  obtain ⟨hlam_lo, hlam_hi⟩ := constScaled_rates 6 (by norm_num) n htot
  have hgi0 : groupIdx sizes hpart.sum_eq 0 = 0 :=
    groupIdx_mk_groupStart sizes hpart.sum_eq (hpart.pos 0)
  have hgi1 : groupIdx sizes hpart.sum_eq 1 = 0 := by
    rw [← mem_groupMembers_iff_groupIdx_eq sizes hpart.sum_eq, mem_groupMembers]; decide
  have hgi2 : groupIdx sizes hpart.sum_eq 2 = 1 :=
    groupIdx_mk_groupStart sizes hpart.sum_eq (hpart.pos 1)
  have hgi3 : groupIdx sizes hpart.sum_eq 3 = 2 :=
    groupIdx_mk_groupStart sizes hpart.sum_eq (hpart.pos 2)
  have hbd_sq : ∀ N (γ : BlockVec 3 1),
      ‖blockDesignOp (X N) (collapseOp sizes γ)‖ ^ 2 =
        ((N + 1 : ℝ) ^ 4) * (4 * (γ 0 0) ^ 2 + (γ 1 0) ^ 2 + (γ 2 0) ^ 2) := by
    intro N γ
    rw [(constScaled_op_props base_n hbase N).2.2.2 (collapseOp sizes γ), Fin.sum_univ_four]
    simp only [collapseOp_apply sizes hpart.sum_eq, hgi0, hgi1, hgi2, hgi3, base_n]
    push_cast; ring
  have hcoerc : ∀ N (γ : BlockVec 3 1),
      (1 / 6 : ℝ) * (totalSampleSize (n N) : ℝ) * ‖γ‖ ^ 2 ≤
        ‖blockDesignOp (X N) (collapseOp sizes γ)‖ ^ 2 := fun N γ ↦ by
    rw [htot, hbd_sq, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    have hgn : ∀ u : Fin 3, ‖γ u‖ ^ 2 = (γ u 0) ^ 2 := fun u ↦ by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]; simp [Real.norm_eq_abs, sq_abs]
    rw [hgn 0, hgn 1, hgn 2]
    push_cast
    calc (1 / 6 : ℝ) * (6 * ((N : ℝ) + 1) ^ 4) * ((γ 0 0) ^ 2 + (γ 1 0) ^ 2 + (γ 2 0) ^ 2)
        = ((N + 1 : ℝ) ^ 4) * ((γ 0 0) ^ 2 + (γ 1 0) ^ 2 + (γ 2 0) ^ 2) := by ring
      _ ≤ ((N + 1 : ℝ) ^ 4) * (4 * (γ 0 0) ^ 2 + (γ 1 0) ^ 2 + (γ 2 0) ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (γ 0 0)]) (by positivity)
  have hmean : ∀ N u i, ∫ ω, ε N ω u i ∂P = 0 := fun N u i ↦ by
    dsimp [P]
    rw [integral_smul_measure,
      integral_add_measure (MeasureTheory.integrable_dirac (by simp))
        (MeasureTheory.integrable_dirac (by simp)),
      integral_dirac, integral_dirac]
    by_cases hc : u = 0 ∧ i.val < (N + 1) ^ 2
    · simp only [ε, hc, ↓reduceIte, smul_eq_mul, Bool.false_eq_true]; norm_num
    · simp only [ε, hc, ↓reduceIte, add_zero, mul_zero, smul_eq_mul]
  have h_adj_eps : ∀ N ω,
      (blockDesignOp (X N)).adjoint (ε N ω) = WithLp.toLp 2
        ![EuclideanSpace.single 0 (if ω then ((N + 1 : ℝ) ^ 2) else -((N + 1 : ℝ) ^ 2)),
          EuclideanSpace.single 0 0, EuclideanSpace.single 0 0,
          EuclideanSpace.single 0 0] := by
    intro N ω
    have hX_adj : ∀ (u : Fin 4) (y : EuclideanSpace ℝ (Fin (n N u))),
        (X N u).transpose.toEuclideanLin y 0 = ∑ i : Fin (n N u), y i := fun u y ↦ by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        PiLp.toLp_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      simp [X]
    have hcard_lt : (Finset.univ.filter (fun i : Fin (n N 0) ↦ i.val < (N + 1) ^ 2)).card =
        (N + 1) ^ 2 := by
      have hle : (N + 1) ^ 2 ≤ n N 0 := by
        dsimp [n, base_n]
        have h1 : 1 ≤ (N + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos N)
        nlinarith [show (N + 1) ^ 4 = ((N + 1) ^ 2) * ((N + 1) ^ 2) by ring]
      have hbij : Finset.univ.filter (fun i : Fin (n N 0) ↦ i.val < (N + 1) ^ 2) =
          Finset.univ.image (fun j : Fin ((N + 1) ^ 2) ↦ ⟨j.val, j.isLt.trans_le hle⟩) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun h ↦ ⟨⟨i.val, h⟩, Fin.ext rfl⟩,
          fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
      rw [hbij, Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ Fin.ext (Fin.mk.inj h)),
        Finset.card_fin]
    ext u j
    have hj0 : j = 0 := Subsingleton.elim _ _; subst hj0
    rw [adjoint_blockDesignOp_apply, hX_adj]
    have hu4 : ∀ w : Fin 4, w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by decide
    rcases hu4 u with rfl | rfl | rfl | rfl
    · simp only [ε, true_and]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, hcard_lt, nsmul_eq_mul]
      cases ω <;> simp
    · simp [ε]
    · simp [ε]
    · simp [ε]
  have hscore_le : ∀ N ω, ‖(blockDesignOp (X N)).adjoint (ε N ω)‖ ≤
      1 * √(totalSampleSize (n N) : ℝ) := fun N ω ↦ by
    rw [one_mul, h_adj_eps]
    have hnorm : ‖(WithLp.toLp 2 ![EuclideanSpace.single (0 : Fin 1)
        (if ω then ((N + 1 : ℝ) ^ 2) else -((N + 1 : ℝ) ^ 2)),
        EuclideanSpace.single 0 0, EuclideanSpace.single 0 0,
        EuclideanSpace.single 0 0] : BlockVec 4 1)‖ = (N + 1 : ℝ) ^ 2 := by
      rw [PiLp.norm_eq_of_L2, Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, PiLp.single_apply,
        ↓reduceIte, Real.norm_eq_abs, sq_abs]
      cases ω <;> simp [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (N + 1 : ℝ) ^ 2)]
    rw [hnorm, htot]; push_cast
    rw [Real.sqrt_mul (by norm_num),
      show ((N : ℝ) + 1) ^ 4 = (((N : ℝ) + 1) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have h1 : (1 : ℝ) ≤ √6 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    exact le_mul_of_one_le_left (by positivity) h1
  have hγ₀_desc : ∀ k r : Fin 3, k < r → γ₀ r 0 < γ₀ k 0 := fun k r hkr ↦ by
    fin_cases k <;> fin_cases r <;> first | exact absurd hkr (by decide) | (dsimp [γ₀]; norm_num)
  have hbt0 : betweenSubgrad (m := 4) sizes γ₀ = WithLp.toLp 2
      ![EuclideanSpace.single 0 2, EuclideanSpace.single 0 2,
        EuclideanSpace.single 0 (-1), EuclideanSpace.single 0 (-3)] := by
    rw [betweenSubgrad_eq_of_strictAnti sizes hpart.sum_eq hγ₀_desc]
    have hact : activePairs (m := 4) sizes = {(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
    rw [hact]
    ext u i; fin_cases i
    fin_cases u <;> simp [blockEmbed_apply_self, blockEmbed_apply_of_ne] <;> norm_num
  have hir_val : ∀ N, irrepVector (X N) sizes γ₀ = WithLp.toLp 2
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 0 (-1),
        EuclideanSpace.single 0 0, EuclideanSpace.single 0 0] := fun N ↦ by
    let γ_ir : BlockVec 3 1 := WithLp.toLp 2
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 0 (-1), EuclideanSpace.single 0 (-3)]
    have hir := (irrepVector_constScaled hpart.pos hpart.sum_eq base_n hbase N γ₀ γ_ir (fun u ↦ by
      have hgm0 : groupMembers (m := 4) sizes 0 = {0, 1} := by decide
      have hgm1 : groupMembers (m := 4) sizes 1 = {2} := by decide
      have hgm2 : groupMembers (m := 4) sizes 2 = {3} := by decide
      rw [hbt0]
      fin_cases u <;> simp [hgm0, hgm1, hgm2, base_n, γ_ir]; norm_num)).2
    ext k i
    have hi0 : i = 0 := Subsingleton.elim _ _; subst hi0
    dsimp only [X]
    rw [hir k, hbt0]
    fin_cases k <;> simp [base_n, γ_ir, hgi0, hgi1, hgi2, hgi3] <;> norm_num
  have hirrep_cond : ∀ N, (∀ (u : Fin 3) (a : Fin (sizes u - 1)),
      ‖irrepContrast (X N) sizes γ₀ u a‖ ≤ (sizes u : ℝ)) ∧
      irrepVector (X N) sizes γ₀ ∈ sameGroupSubdiffSum sizes := fun N ↦ by
    refine ⟨fun u a ↦ ?_, ?_⟩
    · have hu3 : ∀ w : Fin 3, w = 0 ∨ w = 1 ∨ w = 2 := by decide
      rcases hu3 u with rfl | rfl | rfl
      · have hcon : irrepContrast (X N) sizes γ₀ 0 a =
            irrepVector (X N) sizes γ₀ 0 - irrepVector (X N) sizes γ₀ 1 := by
          rw [← adjoint_blockContrastOp_irrepVector sizes hpart.sum_eq (X N) γ₀ 0]
          have ha0 : a = ⟨0, by decide⟩ := by
            ext; obtain ⟨aval, haval⟩ := a; simp [sizes] at haval; omega
          rw [ha0]; refine ext_inner_right ℝ fun w ↦ ?_
          let δ : PiLp 2 (fun _ : Fin (sizes 0 - 1) ↦ EuclideanSpace ℝ (Fin 1)) :=
            PiLp.single 2 ⟨0, by decide⟩ w
          have h1 : ⟪(blockContrastOp sizes 0).adjoint (irrepVector (X N) sizes γ₀), δ⟫_ℝ =
              ⟪(blockContrastOp sizes 0).adjoint (irrepVector (X N) sizes γ₀) ⟨0, by decide⟩,
                w⟫_ℝ := by
            rw [PiLp.inner_apply, Finset.sum_eq_single ⟨0, by decide⟩]
            · simp [δ]
            · intro b _ hba; simp [δ, hba]
            · intro ha'; exact (ha' (Finset.mem_univ _)).elim
          have h2 : ⟪(blockContrastOp sizes 0).adjoint (irrepVector (X N) sizes γ₀), δ⟫_ℝ =
              ⟪irrepVector (X N) sizes γ₀ 0 - irrepVector (X N) sizes γ₀ 1, w⟫_ℝ := by
            have hgs0 : groupStart sizes 0 = 0 := rfl
            rw [LinearMap.adjoint_inner_left,
              blockContrastOp_apply sizes 0 (by decide : groupStart sizes 0 + sizes 0 ≤ 4),
              inner_sum, Finset.sum_eq_single ⟨0, by decide⟩]
            · simp [δ, hgs0, inner_sub_right, inner_blockEmbed_right, inner_sub_left]
            · intro b _ hba; simp [δ, hba]
            · intro ha'; exact (ha' (Finset.mem_univ _)).elim
          rw [← h1, h2]
        rw [hcon, hir_val]
        simp [← PiLp.single_sub, PiLp.norm_single, Real.norm_eq_abs, sizes]
        norm_num
      · exfalso; have := a.isLt; simp [sizes] at this
      · exfalso; have := a.isLt; simp [sizes] at this
    · rw [hir_val, mem_sameGroupSubdiffSum_iff]
      refine ⟨fun q ↦ if q = (0, 1) then EuclideanSpace.single 0 1 else 0,
        fun q _ ↦ by by_cases hq : q = (0, 1) <;> simp [hq], ?_⟩
      have hinact : inactivePairs (m := 4) sizes = {(0, 1)} := by decide
      rw [hinact, Finset.sum_singleton]
      simp only [↓reduceIte]
      ext u i; fin_cases i
      fin_cases u <;> simp [blockEmbed_apply_self, blockEmbed_apply_of_ne]
  have hfail_true : ∀ N, 32 ≤ N → ¬ ∀ i j : Fin 4, i < j →
      (pvfLinearEst (X N) (blockDesignOp (X N) β₀ + ε N true) (lam N) i =
        pvfLinearEst (X N) (blockDesignOp (X N) β₀ + ε N true) (lam N) j ↔ β₀ i = β₀ j) := by
    intro N hN32 hrec
    have hγ₀_pw : Pairwise (fun k r : Fin 3 ↦ γ₀ k ≠ γ₀ r) := fun k r hkr heq ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
      fin_cases k <;> fin_cases r <;> first | exact hkr rfl | norm_num [γ₀] at h0
    obtain ⟨γHat, hβHat, hγHat_pw⟩ :=
      (lemma_A_hat_gamma sizes hpart.pos hpart.sum_eq rfl hγ₀_pw).1 hrec
    have hmin := pvfLinearEst_isMinOn
      (constScaled_op_props base_n hbase N).1
      (blockDesignOp (X N) β₀ + ε N true) (by positivity : 0 ≤ lam N)
    have hle_obj : unweightedPvfObj (X N) (blockDesignOp (X N) β₀ + ε N true) (lam N)
        (collapseOp sizes γHat) ≤
        unweightedPvfObj (X N) (blockDesignOp (X N) β₀ + ε N true) (lam N) β₀ := by
      rw [← hβHat]; exact hmin (Set.mem_univ β₀)
    rw [hβHat] at hmin
    rw [unweightedPvfObj_eq_norm_sq_add, unweightedPvfObj_eq_norm_sq_add] at hle_obj
    have hpen_β₀ : pairPenalty (fun _ _ ↦ lam N) β₀ = 7 * lam N := by
      let v4 : Fin 4 → ℝ := fun k ↦ if k.val < 2 then 2 else 3 - (k.val : ℝ)
      have hβ₀_0 : ∀ k : Fin 4, β₀ k 0 = v4 k := fun k ↦ by
        fin_cases k <;> simp [v4, β₀, collapseOp_apply sizes hpart.sum_eq,
          hgi0, hgi1, hgi2, hgi3, γ₀]; norm_num
      have hpn_val : ∀ i j : Fin 4, pairNorm i j β₀ = |v4 i - v4 j| := fun i j ↦ by
        rw [pairNorm_apply, PiLp.norm_eq_of_L2, Fin.sum_univ_one]
        simp [PiLp.sub_apply, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, hβ₀_0 i, hβ₀_0 j]
      rw [pairPenalty_def, orderedPairs_def, Finset.sum_filter, Fintype.sum_prod_type,
        Fin.sum_univ_four]
      simp_rw [Fin.sum_univ_four, hpn_val, v4]
      norm_num [Fin.lt_def]; ring
    have hpen_nn : 0 ≤ pairPenalty (fun _ _ ↦ lam N) (collapseOp sizes γHat) :=
      pairPenalty_nonneg (m := 4) (fun _ _ _ ↦ by positivity) _
    have hdiff_exp :
        ‖blockDesignOp (X N) β₀ + ε N true - blockDesignOp (X N) (collapseOp sizes γHat)‖ ^ 2 =
          ‖blockDesignOp (X N) (collapseOp sizes (γ₀ - γHat))‖ ^ 2 +
            2 * ⟪γ₀ - γHat, (collapseOp (m := 4) sizes).adjoint
              ((blockDesignOp (X N)).adjoint (ε N true))⟫_ℝ +
            ‖ε N true‖ ^ 2 := by
      have hsplit : blockDesignOp (X N) β₀ + ε N true -
          blockDesignOp (X N) (collapseOp sizes γHat) =
          blockDesignOp (X N) (collapseOp sizes (γ₀ - γHat)) + ε N true := by
        dsimp only [β₀]; rw [map_sub, map_sub]; abel
      rw [hsplit, norm_add_sq_real, LinearMap.adjoint_inner_right, LinearMap.adjoint_inner_right]
    have hres_eps : ‖blockDesignOp (X N) β₀ + ε N true - blockDesignOp (X N) β₀‖ ^ 2 =
        ‖ε N true‖ ^ 2 := by simp
    have hnorm_adj : ‖(collapseOp (m := 4) sizes).adjoint
        ((blockDesignOp (X N)).adjoint (ε N true))‖ = (N + 1 : ℝ) ^ 2 := by
      rw [h_adj_eps]
      have hgm0 : groupMembers (m := 4) sizes 0 = {0, 1} := by decide
      have hgm1 : groupMembers (m := 4) sizes 1 = {2} := by decide
      have hgm2 : groupMembers (m := 4) sizes 2 = {3} := by decide
      have hvec : (collapseOp (m := 4) sizes).adjoint
          (WithLp.toLp 2 ![EuclideanSpace.single (0 : Fin 1) ((N + 1 : ℝ) ^ 2),
            EuclideanSpace.single 0 0, EuclideanSpace.single 0 0,
            EuclideanSpace.single 0 0] : BlockVec 4 1) =
          WithLp.toLp 2 ![EuclideanSpace.single (0 : Fin 1) ((N + 1 : ℝ) ^ 2),
            EuclideanSpace.single 0 0, EuclideanSpace.single 0 0] := by
        ext u i; fin_cases i; rw [adjoint_collapseOp_apply]
        fin_cases u <;> simp [hgm0, hgm1, hgm2]
      simp only [↓reduceIte, hvec, PiLp.norm_eq_of_L2, Fin.sum_univ_three,
        Real.norm_eq_abs, sq_abs]
      simpa using Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (N + 1 : ℝ) ^ 2)
    have hbd_lo : ((N + 1 : ℝ) ^ 4) * ‖γHat - γ₀‖ ^ 2 ≤
        ‖blockDesignOp (X N) (collapseOp sizes (γ₀ - γHat))‖ ^ 2 := by
      rw [← neg_sub γHat γ₀, map_neg, map_neg, norm_neg, hbd_sq, PiLp.norm_sq_eq_of_L2,
        Fin.sum_univ_three]
      have hgn : ∀ u : Fin 3, ‖(γHat - γ₀) u‖ ^ 2 = ((γHat - γ₀) u 0) ^ 2 := fun u ↦ by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]; simp [Real.norm_eq_abs, sq_abs]
      rw [hgn 0, hgn 1, hgn 2]
      exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ((γHat - γ₀) 0 0)]) (by positivity)
    have hcs : -⟪γ₀ - γHat, (collapseOp (m := 4) sizes).adjoint
        ((blockDesignOp (X N)).adjoint (ε N true))⟫_ℝ ≤
        ‖γHat - γ₀‖ * (N + 1 : ℝ) ^ 2 := by
      rw [← hnorm_adj, ← inner_neg_left, neg_sub]; exact real_inner_le_norm _ _
    have hquad_ineq : ((N + 1 : ℝ) ^ 4) * ‖γHat - γ₀‖ ^ 2 ≤
        2 * ‖γHat - γ₀‖ * (N + 1 : ℝ) ^ 2 + 7 * lam N := by
      rw [hdiff_exp, hres_eps, hpen_β₀] at hle_obj
      linarith only [hle_obj, hbd_lo, hcs, hpen_nn]
    have hnorm_lt : ‖γHat - γ₀‖ < 1 / 2 := by
      by_contra hge; push Not at hge
      have hN33 : (33 : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hN32
      have hpos_r : 0 < ‖γHat - γ₀‖ := by linarith only [hge]
      have hpos2 : (0 : ℝ) < ((N : ℝ) + 1) ^ 2 := by positivity
      have hpos3 : (0 : ℝ) < ((N : ℝ) + 1) ^ 3 := by positivity
      have hpos4 : (0 : ℝ) < ((N : ℝ) + 1) ^ 4 := by positivity
      have h2_sq : (2 : ℝ) < (1 / 100 : ℝ) * ((N : ℝ) + 1) ^ 2 := by nlinarith only [hN33]
      have h1 : 2 * ‖γHat - γ₀‖ * ((N + 1 : ℝ) ^ 2) <
          (1 / 100 : ℝ) * ‖γHat - γ₀‖ * ((N + 1 : ℝ) ^ 4) := by
        calc 2 * ‖γHat - γ₀‖ * ((N + 1 : ℝ) ^ 2)
            = 2 * (‖γHat - γ₀‖ * ((N + 1 : ℝ) ^ 2)) := by ring
          _ < ((1 / 100 : ℝ) * ((N : ℝ) + 1) ^ 2) * (‖γHat - γ₀‖ * ((N + 1 : ℝ) ^ 2)) :=
              mul_lt_mul_of_pos_right h2_sq (mul_pos hpos_r hpos2)
          _ = (1 / 100 : ℝ) * ‖γHat - γ₀‖ * ((N + 1 : ℝ) ^ 4) := by ring
      have h7_lin : (7 : ℝ) < (49 / 200 : ℝ) * ((N : ℝ) + 1) := by linarith only [hN33]
      have h2 : 7 * lam N < (49 / 100 : ℝ) * ‖γHat - γ₀‖ * ((N + 1 : ℝ) ^ 4) := by
        dsimp [lam]; push_cast
        calc 7 * ((N : ℝ) + 1) ^ 3
            < ((49 / 200 : ℝ) * ((N : ℝ) + 1)) * ((N : ℝ) + 1) ^ 3 :=
              mul_lt_mul_of_pos_right h7_lin hpos3
          _ = (49 / 100 : ℝ) * (1 / 2 : ℝ) * ((N : ℝ) + 1) ^ 4 := by ring
          _ ≤ (49 / 100 : ℝ) * ‖γHat - γ₀‖ * ((N : ℝ) + 1) ^ 4 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hge (by norm_num)) hpos4.le
      exact lt_irrefl _ <|
        calc (1 / 2 : ℝ) * ‖γHat - γ₀‖ * ((N + 1 : ℝ) ^ 4)
            ≤ ((N + 1 : ℝ) ^ 4) * ‖γHat - γ₀‖ ^ 2 := by
                rw [mul_comm ((N + 1 : ℝ) ^ 4)]
                exact mul_le_mul_of_nonneg_right (by nlinarith only [hge]) hpos4.le
          _ ≤ 2 * ‖γHat - γ₀‖ * (N + 1 : ℝ) ^ 2 + 7 * lam N := hquad_ineq
          _ < (1 / 100 : ℝ) * ‖γHat - γ₀‖ * ((N + 1 : ℝ) ^ 4) +
                (49 / 100 : ℝ) * ‖γHat - γ₀‖ * ((N + 1 : ℝ) ^ 4) := add_lt_add h1 h2
          _ = (1 / 2 : ℝ) * ‖γHat - γ₀‖ * ((N + 1 : ℝ) ^ 4) := by ring
    have hcomp_lt : ∀ k : Fin 3, |γHat k 0 - γ₀ k 0| < 1 / 2 := fun k ↦ by
      have h1 : |γHat k 0 - γ₀ k 0| ≤ ‖(γHat - γ₀) k‖ := by
        simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (p := 2) ((γHat - γ₀) k) 0
      exact (h1.trans (PiLp.norm_apply_le (p := 2) (γHat - γ₀) k)).trans_lt hnorm_lt
    have hv_eq : betweenSubgrad (m := 4) sizes γHat = betweenSubgrad sizes γ₀ := by
      rw [betweenSubgrad_eq_of_strictAnti sizes hpart.sum_eq hγ₀_desc]
      refine betweenSubgrad_eq_of_strictAnti sizes hpart.sum_eq fun k r hkr ↦ ?_
      have hk := abs_lt.1 (hcomp_lt k)
      have hr := abs_lt.1 (hcomp_lt r)
      have hgap : γ₀ r 0 + 1 ≤ γ₀ k 0 := by
        fin_cases k <;> fin_cases r <;> first | exact absurd hkr (by decide) |
          (dsimp [γ₀]; norm_num)
      linarith only [hk.1, hk.2, hr.1, hr.2, hgap]
    have hX_N : ∀ u, Function.Injective (X N u).mulVec :=
      (constScaled_op_props base_n hbase N).1
    have hres := kkt_residual_mem_sameGroupSubdiffSum_of_collapsed hpart.pos hpart.sum_eq
      hX_N rfl rfl (by positivity : 0 < lam N)
      hmin rfl hγHat_pw hv_eq
    have hN4 : ((N : ℝ) + 1) ^ 4 ≠ 0 := by positivity
    have hN3 : ((N : ℝ) + 1) ^ 3 ≠ 0 := by positivity
    let γ_e : BlockVec 3 1 := WithLp.toLp 2
      ![EuclideanSpace.single 0 (1 / (4 * ((N : ℝ) + 1) ^ 2)),
        EuclideanSpace.single 0 0, EuclideanSpace.single 0 0]
    have hgram : ∀ (z : BlockVec 4 1) (u : Fin 4),
        gramOp (X N) z u 0 = (base_n u : ℝ) * ((N + 1 : ℝ) ^ 4) * z u 0 :=
      (constScaled_op_props base_n hbase N).2.2.1
    have hgm0 : groupMembers (m := 4) sizes 0 = {0, 1} := by decide
    have hgm1 : groupMembers (m := 4) sizes 1 = {2} := by decide
    have hgm2 : groupMembers (m := 4) sizes 2 = {3} := by decide
    have hred_e : reducedGramOp (X N) sizes γ_e =
        (collapseOp (m := 4) sizes).adjoint ((blockDesignOp (X N)).adjoint (ε N true)) := by
      rw [reducedGramOp_def, h_adj_eps]
      ext u i
      have hi0 : i = 0 := Subsingleton.elim _ _; subst hi0
      rw [LinearMap.comp_apply, LinearMap.comp_apply,
        adjoint_collapseOp_apply, adjoint_collapseOp_apply]
      have hu3 : ∀ w : Fin 3, w = 0 ∨ w = 1 ∨ w = 2 := by decide
      rcases hu3 u with rfl | rfl | rfl
      · rw [hgm0, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1),
          Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1), PiLp.add_apply, PiLp.add_apply,
          hgram, hgram, collapseOp_apply sizes hpart.sum_eq,
          collapseOp_apply sizes hpart.sum_eq, hgi0, hgi1]
        simp [γ_e, base_n]
        field_simp [hN4]; ring
      · rw [hgm1, Finset.sum_singleton, Finset.sum_singleton, hgram,
          collapseOp_apply sizes hpart.sum_eq, hgi2]
        simp [γ_e]
      · rw [hgm2, Finset.sum_singleton, Finset.sum_singleton, hgram,
          collapseOp_apply sizes hpart.sum_eq, hgi3]
        simp [γ_e]
    have hinv_e : linMapInv (reducedGramOp (X N) sizes)
        ((collapseOp (m := 4) sizes).adjoint ((blockDesignOp (X N)).adjoint (ε N true))) = γ_e := by
      rw [← hred_e]
      exact linMapInv_apply_apply (bijective_reducedGramOp hpart.pos hpart.sum_eq hX_N) γ_e
    have hir_diff0 : (irrepVector (X N) sizes γ₀ - (2 / lam N) • (gramOp (X N) (collapseOp sizes
        (linMapInv (reducedGramOp (X N) sizes) ((collapseOp (m := 4) sizes).adjoint
          ((blockDesignOp (X N)).adjoint (ε N true))))) -
        (blockDesignOp (X N)).adjoint (ε N true))) 0 0 = 1 + 1 / (2 * ((N : ℝ) + 1)) := by
      rw [hinv_e, hir_val, h_adj_eps]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hgram,
        collapseOp_apply sizes hpart.sum_eq, hgi0]
      simp [γ_e, base_n, lam]
      field_simp [hN4, hN3]; ring
    obtain ⟨α, hα_le, hα_sum⟩ := mem_sameGroupSubdiffSum_iff.1 hres
    have hinact : inactivePairs (m := 4) sizes = {(0, 1)} := by decide
    rw [hinact, Finset.sum_singleton] at hα_sum
    have hcoord0 := congrArg (fun z : BlockVec 4 1 ↦ z 0 0) hα_sum
    rw [hir_diff0] at hcoord0
    simp only [PiLp.sub_apply, blockEmbed_apply_self,
      blockEmbed_apply_of_ne (by decide : (0 : Fin 4) ≠ 1), sub_zero] at hcoord0
    have h1 : |α (0, 1) 0| ≤ 1 := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (p := 2) (α (0, 1)) 0).trans
        (hα_le (0, 1) (by decide))
    rw [hcoord0, abs_of_pos (by positivity)] at h1
    have hpos_inv : (0 : ℝ) < 1 / (2 * ((N : ℝ) + 1)) := by positivity
    linarith only [h1, hpos_inv]
  have hprob_le : ∀ N, 32 ≤ N →
      P.real {ω | ∀ i j : Fin 4, i < j →
        (pvfLinearEst (X N) (blockDesignOp (X N) β₀ + ε N ω) (lam N) i =
          pvfLinearEst (X N) (blockDesignOp (X N) β₀ + ε N ω) (lam N) j ↔ β₀ i = β₀ j)} ≤
        1 / 2 := by
    intro N hN32
    have hsub : {ω : Bool | ∀ i j : Fin 4, i < j →
        (pvfLinearEst (X N) (blockDesignOp (X N) β₀ + ε N ω) (lam N) i =
          pvfLinearEst (X N) (blockDesignOp (X N) β₀ + ε N ω) (lam N) j ↔ β₀ i = β₀ j)} ⊆
        ({false} : Set Bool) := fun ω hω ↦ by
      cases ω
      · exact Set.mem_singleton _
      · exact absurd hω (hfail_true N hN32)
    refine (measureReal_mono hsub).trans_eq ?_
    dsimp [P]
    rw [Measure.real, smul_apply, add_apply,
      Measure.dirac_apply_of_mem (Set.mem_singleton _),
      Measure.dirac_apply' _ (MeasurableSet.singleton _),
      Set.indicator_of_notMem (by simp)]
    norm_num
  have hnot_tend : ¬ Tendsto (fun N ↦ P.real {ω | ∀ i j : Fin 4, i < j →
      (pvfLinearEst (X N) (blockDesignOp (X N) β₀ + ε N ω) (lam N) i =
        pvfLinearEst (X N) (blockDesignOp (X N) β₀ + ε N ω) (lam N) j ↔ β₀ i = β₀ j)})
      atTop (𝓝 1) := by
    intro ht
    have h1 : (1 : ℝ) ≤ 1 / 2 := le_of_tendsto' (ht.comp (tendsto_add_atTop_nat 32))
      fun N ↦ hprob_le (N + 32) (by omega)
    norm_num at h1
  exact ⟨hP, hpart, fun N ↦ by rw [htot]; positivity, fun N ↦ by dsimp [lam]; positivity,
    hlam_lo, hlam_hi, fun N ↦ (constScaled_op_props base_n hbase N).1, hcoerc,
    fun N ↦ (constScaled_op_props base_n hbase N).2.1, hmean, hscore_le, hirrep_cond,
    hprob_le, hnot_tend⟩

end LinearCounterexamples

end Papers.arxiv_2511_06542
