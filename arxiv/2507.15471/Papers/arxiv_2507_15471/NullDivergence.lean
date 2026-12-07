module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chetkar Jha, Mingyao Li, Ian Barnett,
   "Multiple Hypothesis Testing To Estimate The Number Of Communities in Stochastic Block
   Models", arXiv:2507.15471 (v2), https://arxiv.org/abs/2507.15471. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15471.NullBlockHelpers

/-!
# Shared Null Divergence Theorem for Equi-Assortative SBMs

General null-divergence theorems for balanced equi-assortative SBMs `(modBlockPartition,
equiAssortativeMatrix)` with growing number of communities `K n` (`(n + 1) / K n → ∞`):

* Under any consistent community estimator `gHat`, the empirical diagonal density `p̂_{00}`
  concentrates around `1 / 2` (and hence stays above `((n + 1) / K n)^(-2/3)` with probability
  tending to `1`), while `estNullBlockStat` diverges to `-∞` in probability and cannot converge
  in distribution to any probability measure (`estScaledAdjMatrix_block_tendsto_atBot`).
* When additionally `(K n)^3 / (n + 1)^2 → 0`, all `K n` empirical diagonal edge densities
  uniformly lie in `[1 / 4, 3 / 4]` with probability tending to `1`
  (`estBlockProbMatrix_forall_mem_Icc_tendsto_one`).

## Main declarations

* `Papers.arxiv_2507_15471.estScaledAdjMatrix_block_tendsto_atBot`: shared null divergence
  theorem for balanced equi-assortative SBMs.
* `Papers.arxiv_2507_15471.estBlockProbMatrix_forall_mem_Icc_tendsto_one`: uniform `[1/4, 3/4]`
  empirical block-density concentration under `K^3 / (n + 1)^2 → 0`.

## Source correspondence

* `main.tex` (`arXiv:2507.15471v2`):
  Theorem `\label{est.TW.thm}` (lines 348–356) and Corollary `\label{cor.est.TW}`
  (lines 364–371).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval

namespace Papers.arxiv_2507_15471

private lemma tendsto_prob_ne_zero_of_consistent {K : ℕ → ℕ}
    {P : ∀ n, Measure (SimpleGraph (Fin (n + 1)))}
    [∀ n, IsProbabilityMeasure (P n)]
    {g : ∀ n, Fin (n + 1) → Fin (K n)}
    {gHat : ∀ n, SimpleGraph (Fin (n + 1)) → Fin (n + 1) → Fin (K n)}
    (hcons : IsConsistentCommunityEstimator P K g gHat) :
    Tendsto (fun n ↦ (P n).real {A | gHat n A ≠ g n}) atTop (𝓝 0) := by
  have h1 := (isConsistentCommunityEstimator_iff _ _ _ _).mp hcons
  have heq : (fun n ↦ (P n).real {A | gHat n A ≠ g n}) =
      fun n ↦ 1 - (P n).real {A | gHat n A = g n} := by
    ext n
    have hc : {A : SimpleGraph (Fin (n + 1)) | gHat n A ≠ g n} =
        {A : SimpleGraph (Fin (n + 1)) | gHat n A = g n}ᶜ := rfl
    rw [hc, measureReal_compl MeasurableSet.of_discrete, probReal_univ]
  rw [heq]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1

private lemma chebyshev_bad_dens_preimage_le {n N₀ : ℕ}
    (P : Measure (SimpleGraph (Fin (n + 1))))
    (φ : SimpleGraph (Fin (n + 1)) → SimpleGraph (Fin N₀))
    (hP_map : P.map φ = SimpleGraph.binomialRandom (Fin N₀) halfUnitProb)
    (hN0 : 1 ≤ N₀) :
    let bad_dens : Set (SimpleGraph (Fin N₀)) :=
      {H | (N₀ : ℝ) ^ (-(3 : ℝ) / 4) ≤
        |edgeSum (fun _ : Sym2 (Fin N₀) ↦ 2 / (N₀ : ℝ) ^ 2) H -
          (1 / 2 - 1 / (2 * (N₀ : ℝ)))|}
    P.real (φ ⁻¹' bad_dens) ≤ (1 / 2 : ℝ) * (N₀ : ℝ) ^ (-(1 : ℝ) / 2) := by
  intro bad_dens
  have hN0_pos : (0 : ℝ) < N₀ := Nat.cast_pos.mpr hN0
  have hmap_apply : P.real (φ ⁻¹' bad_dens) = (P.map φ).real bad_dens := by
    rw [measureReal_def, measureReal_def,
      Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  rw [hmap_apply, hP_map]
  have hcheb := binomialRandom_edgeSum_chebyshev hN0
    (Real.rpow_pos_of_pos hN0_pos (-(3 : ℝ) / 4))
  have h_rhs : (1 / (2 * (N₀ : ℝ) ^ 2)) / ((N₀ : ℝ) ^ (-(3 : ℝ) / 4)) ^ 2 =
      (1 / 2 : ℝ) * (N₀ : ℝ) ^ (-(1 : ℝ) / 2) := by
    have h1 : ((N₀ : ℝ) ^ (-(3 : ℝ) / 4)) ^ 2 = (N₀ : ℝ) ^ (-(3 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0_pos.le]
      norm_num
    have h2 : (N₀ : ℝ) ^ (2 : ℕ) = (N₀ : ℝ) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
    rw [h1, h2, div_eq_mul_inv, ← Real.rpow_neg hN0_pos.le,
      show 1 / (2 * (N₀ : ℝ) ^ (2 : ℝ)) = (1 / 2 : ℝ) * ((N₀ : ℝ) ^ (2 : ℝ))⁻¹ by ring,
      ← Real.rpow_neg hN0_pos.le, mul_assoc, ← Real.rpow_add hN0_pos]
    norm_num
  exact hcheb.trans_eq h_rhs

/-- Shared null divergence theorem for balanced assortative SBMs with `G k k = 1 / 2` and
`G k k' = 1 / 4` (`k ≠ k'`): whenever `(n + 1) / K n → ∞` and `gHat` is a consistent community
estimator, the empirical diagonal density on block `0` concentrates around `1 / 2` (exceeding
`((n + 1) / K n)^(-2/3)` with probability tending to `1`), while the `((n + 1) / K n)^(2/3)`-
rescaled second eigenvalue statistic `estNullBlockStat` diverges to `-∞` in probability and cannot
converge in distribution to any probability measure. -/
theorem estScaledAdjMatrix_block_tendsto_atBot
    (K : ℕ → ℕ) (hK1 : ∀ n, 1 ≤ K n) (hKn : ∀ n, K n ≤ n + 1)
    (hK_ratio : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) / (K n : ℝ))) atTop atTop) :
    let g : ∀ n, Fin (n + 1) → Fin (K n) := fun n ↦ modBlockPartition n (K n) (hK1 n)
    let G : ∀ n, Matrix (Fin (K n)) (Fin (K n)) ℝ := fun n ↦ equiAssortativeMatrix (K n)
    have hG : ∀ n, IsBlockProbMatrix (G n) :=
      fun n ↦ equiAssortativeMatrix_isBlockProbMatrix (K n)
    (∀ n, IsAssortative (G n)) ∧
      (∀ n k k', G n k k' ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ n, IsBalancedPartition (1 / 2) 2 (g n)) ∧
      (∀ (gHat : ∀ n, SimpleGraph (Fin (n + 1)) → Fin (n + 1) → Fin (K n)),
        IsConsistentCommunityEstimator
          (fun n ↦ sbmMeasure (g n) (G n) (hG n)) K g gHat →
        let P : ∀ n, Measure (SimpleGraph (Fin (n + 1))) :=
          fun n ↦ sbmMeasure (g n) (G n) (hG n)
        let T_est : ∀ n, SimpleGraph (Fin (n + 1)) → ℝ := fun n A ↦
          let _ := Classical.decRel A.Adj
          estNullBlockStat n (K n) A (gHat n A) ⟨0, hK1 n⟩
        (∀ t : ℝ, Tendsto (fun n ↦ (P n).real {A | T_est n A ≤ t}) atTop (𝓝 1)) ∧
          Tendsto (fun n ↦ (P n).real
            {A | let _ := Classical.decRel A.Adj
              ((n + 1 : ℝ) / (K n : ℝ)) ^ (-(2 : ℝ) / 3) ≤
                estBlockProbMatrix A (gHat n A) ⟨0, hK1 n⟩ ⟨0, hK1 n⟩}) atTop (𝓝 1) ∧
          (∀ {Ω' : Type*} [MeasurableSpace Ω'] (ν : Measure Ω') [IsProbabilityMeasure ν]
            (Z : Ω' → ℝ), ¬ TendstoInDistribution T_est atTop Z P ν)) := by
  intro g G hG
  have hAssort : ∀ n, IsAssortative (G n) := fun n ↦ equiAssortativeMatrix_isAssortative (K n)
  have hIoo : ∀ n k k', G n k k' ∈ Set.Ioo (0 : ℝ) 1 :=
    fun _ k k' ↦ equiAssortativeMatrix_mem_Ioo k k'
  have hBal : ∀ n, IsBalancedPartition (1 / 2) 2 (g n) :=
    fun n ↦ modBlockPartition_isBalanced (hK1 n) (hKn n)
  refine ⟨hAssort, hIoo, hBal, fun gHat hcons ↦ ?_⟩
  intro P T_est
  let k₀ : ∀ n, Fin (K n) := fun n ↦ ⟨0, hK1 n⟩
  let N₀ : ℕ → ℕ := fun n ↦ Fintype.card {v : Fin (n + 1) // g n v = k₀ n}
  have hN0_bal : ∀ n : ℕ, (1 / 2 : ℝ) * (((n : ℝ) + 1) / (K n : ℝ)) ≤ N₀ n ∧
      (N₀ n : ℝ) ≤ 2 * (((n : ℝ) + 1) / (K n : ℝ)) := by
    intro n
    have hb := ((isBalancedPartition_iff (1 / 2) 2 (g n)).mp (hBal n)).2.2 (k₀ n)
    simpa [N₀, Fintype.card_subtype] using hb
  have hN0_atTop : Tendsto N₀ atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    have hM_ev := eventually_atTop.mp (tendsto_atTop.mp hK_ratio (2 * (b : ℝ)))
    obtain ⟨M, hM⟩ := hM_ev
    refine ⟨M, fun n hn ↦ ?_⟩
    have hr := hM n hn
    have hb := (hN0_bal n).1
    exact_mod_cast (by linarith : (b : ℝ) ≤ N₀ n)
  have hN0_atTop_r : Tendsto (fun n ↦ (N₀ n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN0_atTop
  have hcons_fail : Tendsto (fun n ↦ (P n).real {A | gHat n A ≠ g n}) atTop (𝓝 0) :=
    tendsto_prob_ne_zero_of_consistent hcons
  let e : ∀ n, {v : Fin (n + 1) // g n v = k₀ n} ≃ Fin (N₀ n) :=
    fun n ↦ Fintype.equivFin _
  let φ : ∀ n, SimpleGraph (Fin (n + 1)) → SimpleGraph (Fin (N₀ n)) :=
    fun n A ↦ (blockSubgraph A (g n) (k₀ n)).comap (e n).symm
  have hP_map : ∀ n, (P n).map (φ n) = SimpleGraph.binomialRandom (Fin (N₀ n)) halfUnitProb := by
    intro n
    have hφ_comp :
        φ n = SimpleGraph.comap (e n).symm ∘ (fun A ↦ blockSubgraph A (g n) (k₀ n)) := rfl
    rw [hφ_comp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    have hsub := map_blockSubgraph_sbmMeasure (g n) (hG n) (k₀ n)
    have hG_half :
        (⟨G n (k₀ n) (k₀ n), (((isBlockProbMatrix_iff (G n)).mp (hG n)).2 (k₀ n) (k₀ n)).1,
          (((isBlockProbMatrix_iff (G n)).mp (hG n)).2 (k₀ n) (k₀ n)).2⟩ : unitInterval) =
          halfUnitProb := by
      ext; simp [G, coe_halfUnitProb]
    rw [hG_half] at hsub
    change ((P n).map (fun A ↦ blockSubgraph A (g n) (k₀ n))).map (SimpleGraph.comap (e n).symm) =
      SimpleGraph.binomialRandom (Fin (N₀ n)) halfUnitProb
    rw [hsub, SimpleGraph.map_comap_binomialRandom (e n).symm.injective halfUnitProb]
  have h_dens : Tendsto (fun n ↦ (P n).real
      {A | let _ := Classical.decRel A.Adj
        ((n + 1 : ℝ) / (K n : ℝ)) ^ (-(2 : ℝ) / 3) ≤
          estBlockProbMatrix A (gHat n A) (k₀ n) (k₀ n)}) atTop (𝓝 1) := by
    have hfail_dens : Tendsto (fun n ↦ (1 / 2 : ℝ) * (N₀ n : ℝ) ^ (-(1 : ℝ) / 2)) atTop (𝓝 0) := by
      have ht := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hN0_atTop_r
      simpa [neg_div] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul ht
    have h8_ev : ∀ᶠ n : ℕ in atTop, (8 : ℝ) ≤ ((n : ℝ) + 1) / (K n : ℝ) :=
      hK_ratio.eventually_ge_atTop 8
    have h16_ev : ∀ᶠ n in atTop, 16 ≤ N₀ n := hN0_atTop.eventually_ge_atTop 16
    have hle : ∀ᶠ n in atTop,
        1 - ((P n).real {A | gHat n A ≠ g n} +
          (1 / 2 : ℝ) * (N₀ n : ℝ) ^ (-(1 : ℝ) / 2)) ≤
        (P n).real {A | let _ := Classical.decRel A.Adj
          ((n + 1 : ℝ) / (K n : ℝ)) ^ (-(2 : ℝ) / 3) ≤
            estBlockProbMatrix A (gHat n A) (k₀ n) (k₀ n)} := by
      filter_upwards [h8_ev, h16_ev] with n h8 h16
      have hN01 : 1 ≤ N₀ n := by omega
      let bad_dens : Set (SimpleGraph (Fin (N₀ n))) :=
        {H | (N₀ n : ℝ) ^ (-(3 : ℝ) / 4) ≤
          |edgeSum (fun _ : Sym2 (Fin (N₀ n)) ↦ 2 / (N₀ n : ℝ) ^ 2) H -
            (1 / 2 - 1 / (2 * (N₀ n : ℝ)))|}
      let bad1 : Set (SimpleGraph (Fin (n + 1))) := {A | gHat n A ≠ g n}
      let bad2 : Set (SimpleGraph (Fin (n + 1))) := (φ n) ⁻¹' bad_dens
      have hsub : (bad1 ∪ bad2)ᶜ ⊆ {A | let _ := Classical.decRel A.Adj
          ((n + 1 : ℝ) / (K n : ℝ)) ^ (-(2 : ℝ) / 3) ≤
            estBlockProbMatrix A (gHat n A) (k₀ n) (k₀ n)} := by
        intro A hA
        simp only [Set.mem_compl_iff, Set.mem_union, not_or, Set.mem_ofPred_eq, not_ne_iff,
          not_le, bad1, bad2, bad_dens, Set.mem_preimage] at hA ⊢
        let _ := Classical.decRel A.Adj
        have hg_eq : gHat n A = g n := hA.1
        have hp_congr := (estBlock_congr A hg_eq (k₀ n)).2.1
        have hp_reind := estBlockProbMatrix_reindex_eq A (g n) (k₀ n) (e n)
        have hIcc := (gamma_bounds_of_density h16 (by
          rw [← hp_reind] at hA
          exact hA.2.le)).1
        have hp_quarter : 1 / 4 ≤ estBlockProbMatrix A (gHat n A) (k₀ n) (k₀ n) := by
          rw [hp_congr]; exact hIcc.1
        have h8_pow : ((n + 1 : ℝ) / (K n : ℝ)) ^ (-(2 : ℝ) / 3) ≤ 1 / 4 := by
          have h8_eq : (8 : ℝ) ^ (-(2 : ℝ) / 3) = 1 / 4 := by
            rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
              show (3 : ℝ) * (-(2 : ℝ) / 3) = -2 by norm_num, Real.rpow_neg (by norm_num)]
            norm_num
          calc ((n + 1 : ℝ) / (K n : ℝ)) ^ (-(2 : ℝ) / 3) ≤ (8 : ℝ) ^ (-(2 : ℝ) / 3) :=
                Real.rpow_le_rpow_of_nonpos (by norm_num) h8 (by norm_num)
            _ = 1 / 4 := h8_eq
        exact h8_pow.trans hp_quarter
      have hbad2_le : (P n).real bad2 ≤ (1 / 2 : ℝ) * (N₀ n : ℝ) ^ (-(1 : ℝ) / 2) :=
        chebyshev_bad_dens_preimage_le (P n) (φ n) (hP_map n) hN01
      have hunion : (P n).real (bad1 ∪ bad2) ≤ (P n).real bad1 + (P n).real bad2 :=
        measureReal_union_le bad1 bad2
      have hcomp : (P n).real (bad1 ∪ bad2)ᶜ ≤ (P n).real _ :=
        measureReal_mono hsub (measure_ne_top _ _)
      rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ] at hcomp
      linarith
    have hlow : Tendsto (fun n ↦ 1 - ((P n).real {A | gHat n A ≠ g n} +
        (1 / 2 : ℝ) * (N₀ n : ℝ) ^ (-(1 : ℝ) / 2))) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hcons_fail.add hfail_dens)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds hle
      (Eventually.of_forall fun _ ↦
        (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ)
  have h_atBot : ∀ t : ℝ, Tendsto (fun n ↦ (P n).real {A | T_est n A ≤ t}) atTop (𝓝 1) := by
    intro t
    obtain ⟨N_edge, hEdge⟩ := exists_N0_spectral_edge_half
    have h4096_ev : ∀ᶠ n in atTop, max N_edge 4096 ≤ N₀ n :=
      hN0_atTop.eventually_ge_atTop (max N_edge 4096)
    have h_t_ev : ∀ᶠ n in atTop, max 1 (-8 * t) ≤ (N₀ n : ℝ) ^ ((1 : ℝ) / 6) := by
      have ht : Tendsto (fun n ↦ (N₀ n : ℝ) ^ ((1 : ℝ) / 6)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num)).comp hN0_atTop_r
      exact ht.eventually_ge_atTop (max 1 (-8 * t))
    have hfail_dens : Tendsto (fun n ↦ (1 / 2 : ℝ) * (N₀ n : ℝ) ^ (-(1 : ℝ) / 2)) atTop (𝓝 0) := by
      have ht := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hN0_atTop_r
      simpa [neg_div] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul ht
    have hfail_edge : Tendsto (fun n ↦ (N₀ n : ℝ) ^ (-1 : ℝ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop zero_lt_one).comp hN0_atTop_r
    have hle : ∀ᶠ n in atTop,
        1 - ((P n).real {A | gHat n A ≠ g n} +
          (1 / 2 : ℝ) * (N₀ n : ℝ) ^ (-(1 : ℝ) / 2) + (N₀ n : ℝ) ^ (-1 : ℝ)) ≤
        (P n).real {A | T_est n A ≤ t} := by
      filter_upwards [h4096_ev, h_t_ev] with n h4096 ht_pow
      have hN_edge : N_edge ≤ N₀ n := le_trans (le_max_left _ _) h4096
      have hN4096 : 4096 ≤ N₀ n := le_trans (le_max_right _ _) h4096
      have hN16 : 16 ≤ N₀ n := by omega
      have hN2 : 2 ≤ N₀ n := by omega
      have hN1 : 1 ≤ N₀ n := by omega
      have hN0_pos : (0 : ℝ) < N₀ n := Nat.cast_pos.mpr hN1
      let bad_dens : Set (SimpleGraph (Fin (N₀ n))) :=
        {H | (N₀ n : ℝ) ^ (-(3 : ℝ) / 4) ≤
          |edgeSum (fun _ : Sym2 (Fin (N₀ n)) ↦ 2 / (N₀ n : ℝ) ^ 2) H -
            (1 / 2 - 1 / (2 * (N₀ n : ℝ)))|}
      let bad_edge : Set (SimpleGraph (Fin (N₀ n))) :=
        {H | ∃ j : Fin (Fintype.card (Fin (N₀ n))),
          2 + (N₀ n : ℝ) ^ (-(7 : ℝ) / 12) <
            |(isHermitian_centeredWignerMatrix (fun _ _ ↦ halfUnitProb) (fun _ ↦ 1 / 4)
              (N₀ n) H).eigenvalues₀ j|}
      let bad1 : Set (SimpleGraph (Fin (n + 1))) := {A | gHat n A ≠ g n}
      let bad2 : Set (SimpleGraph (Fin (n + 1))) := (φ n) ⁻¹' bad_dens
      let bad3 : Set (SimpleGraph (Fin (n + 1))) := (φ n) ⁻¹' bad_edge
      have hsub : (bad1 ∪ (bad2 ∪ bad3))ᶜ ⊆ {A | T_est n A ≤ t} := by
        intro A hA
        simp only [Set.mem_compl_iff, Set.mem_union, not_or, Set.mem_ofPred_eq, not_ne_iff,
          not_le, not_exists, bad1, bad2, bad3, bad_dens, bad_edge, Set.mem_preimage] at hA
        rcases hA with ⟨hg_eq, hdens_ok, hedge_ok⟩
        let _ := Classical.decRel A.Adj
        have hcongr := estBlock_congr A hg_eq (k₀ n)
        have hN_k_eq : Fintype.card {v : Fin (n + 1) // gHat n A v = k₀ n} = N₀ n := by
          rw [Fintype.card_subtype, hcongr.1, ← Fintype.card_subtype]
        have hp_reind := estBlockProbMatrix_reindex_eq A (g n) (k₀ n) (e n)
        have hγ_bd := gamma_bounds_of_density hN16 (by
          rw [← hp_reind] at hdens_ok
          exact hdens_ok.le)
        have hp_Ioo : estBlockProbMatrix A (g n) (k₀ n) (k₀ n) ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨by linarith [hγ_bd.1.1], by linarith [hγ_bd.1.2]⟩
        have hsc := secondEigenvalue_estScaled_eq_smul A (g n) (k₀ n) hN1 (e n) hp_Ioo
        let H := (blockSubgraph A (g n) (k₀ n)).comap (e n).symm
        let _ := Classical.decRel H.Adj
        have hW0 := hedge_ok ⟨0, by simpa using Nat.zero_lt_of_lt hN2⟩
        have hW_le : (isHermitian_centeredWignerMatrix (fun _ _ ↦ halfUnitProb) (fun _ ↦ 1 / 4)
            (N₀ n) H).eigenvalues₀ ⟨0, by simpa using Nat.zero_lt_of_lt hN2⟩ ≤
            2 + (N₀ n : ℝ) ^ (-(7 : ℝ) / 12) := (le_abs_self _).trans (not_lt.mp hW0)
        have hlam2 := secondEigenvalue_scaledAdjMatrix_half_le hN2 H
        have hinv : 1 / Real.sqrt (N₀ n : ℝ) = (N₀ n : ℝ) ^ (-(1 : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hN0_pos.le]
          norm_num
        have hlam2_bd : secondEigenvalue (scaledAdjMatrix H (1 / 2))
            (isHermitian_scaledAdjMatrix H (1 / 2)) ≤
            2 + (N₀ n : ℝ) ^ (-(7 : ℝ) / 12) - (N₀ n : ℝ) ^ (-(1 : ℝ) / 2) := by
          linarith
        have halg := gamma_edge_algebra hN4096 (by linarith [hγ_bd.2.1]) hγ_bd.2.2 hlam2_bd
          hp_Ioo.1
        have hinner : secondEigenvalue (estScaledAdjMatrix A (gHat n A) (k₀ n))
            (isHermitian_estScaledAdjMatrix A (gHat n A) (k₀ n)) - 2 -
            1 / ((Fintype.card {v : Fin (n + 1) // gHat n A v = k₀ n} : ℝ) *
              estBlockProbMatrix A (gHat n A) (k₀ n) (k₀ n)) ≤
            -(1 / 4 : ℝ) * (N₀ n : ℝ) ^ (-(1 : ℝ) / 2) := by
          rw [hcongr.2.2, hcongr.2.1, hN_k_eq]
          have hsc2 : secondEigenvalue (estScaledAdjMatrix A (g n) (k₀ n))
              (isHermitian_estScaledAdjMatrix A (g n) (k₀ n)) =
              Real.sqrt ((1 / 4 : ℝ) / (estBlockProbMatrix A (g n) (k₀ n) (k₀ n) *
                (1 - estBlockProbMatrix A (g n) (k₀ n) (k₀ n)))) *
                secondEigenvalue (scaledAdjMatrix H (1 / 2))
                  (isHermitian_scaledAdjMatrix H (1 / 2)) := hsc.2
          rw [hsc2]
          exact halg
        have hratio_ge : (1 / 2 : ℝ) * (N₀ n : ℝ) ≤ ((n + 1 : ℝ) / (K n : ℝ)) := by
          linarith [(hN0_bal n).2]
        have hratio_pow : (1 / 2 : ℝ) * (N₀ n : ℝ) ^ ((2 : ℝ) / 3) ≤
            ((n + 1 : ℝ) / (K n : ℝ)) ^ ((2 : ℝ) / 3) := by
          have hhalf_pow : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ ((2 : ℝ) / 3) := by
            have h := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2)
              (by norm_num : (1 / 2 : ℝ) ≤ 1) (by norm_num : (2 : ℝ) / 3 ≤ 1)
            simpa using h
          calc (1 / 2 : ℝ) * (N₀ n : ℝ) ^ ((2 : ℝ) / 3)
              ≤ (1 / 2 : ℝ) ^ ((2 : ℝ) / 3) * (N₀ n : ℝ) ^ ((2 : ℝ) / 3) :=
                mul_le_mul_of_nonneg_right hhalf_pow (Real.rpow_nonneg hN0_pos.le _)
            _ = ((1 / 2 : ℝ) * (N₀ n : ℝ)) ^ ((2 : ℝ) / 3) := by
                rw [Real.mul_rpow (by norm_num) hN0_pos.le]
            _ ≤ ((n + 1 : ℝ) / (K n : ℝ)) ^ ((2 : ℝ) / 3) :=
                Real.rpow_le_rpow (by positivity) hratio_ge (by norm_num)
        have hratio_nn : 0 ≤ ((n + 1 : ℝ) / (K n : ℝ)) ^ ((2 : ℝ) / 3) :=
          Real.rpow_nonneg (by positivity) _
        have hneg : -(1 / 4 : ℝ) * (N₀ n : ℝ) ^ (-(1 : ℝ) / 2) ≤ 0 := by
          have := Real.rpow_nonneg hN0_pos.le (-(1 : ℝ) / 2)
          linarith
        have ht_bound : -(1 / 8 : ℝ) * (N₀ n : ℝ) ^ ((1 : ℝ) / 6) ≤ t := by
          linarith [le_trans (le_max_right _ _) ht_pow]
        change T_est n A ≤ t
        dsimp only [T_est]
        rw [estNullBlockStat_def]
        calc ((n + 1 : ℝ) / (K n : ℝ)) ^ ((2 : ℝ) / 3) *
              (secondEigenvalue (estScaledAdjMatrix A (gHat n A) (k₀ n))
                (isHermitian_estScaledAdjMatrix A (gHat n A) (k₀ n)) - 2 -
                1 / ((Fintype.card {v : Fin (n + 1) // gHat n A v = k₀ n} : ℝ) *
                  estBlockProbMatrix A (gHat n A) (k₀ n) (k₀ n)))
            ≤ ((n + 1 : ℝ) / (K n : ℝ)) ^ ((2 : ℝ) / 3) *
                (-(1 / 4 : ℝ) * (N₀ n : ℝ) ^ (-(1 : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_left hinner hratio_nn
          _ ≤ ((1 / 2 : ℝ) * (N₀ n : ℝ) ^ ((2 : ℝ) / 3)) *
                (-(1 / 4 : ℝ) * (N₀ n : ℝ) ^ (-(1 : ℝ) / 2)) :=
              mul_le_mul_of_nonpos_right hratio_pow hneg
          _ = -(1 / 8 : ℝ) * ((N₀ n : ℝ) ^ ((2 : ℝ) / 3) * (N₀ n : ℝ) ^ (-(1 : ℝ) / 2)) := by
              ring
          _ = -(1 / 8 : ℝ) * (N₀ n : ℝ) ^ ((1 : ℝ) / 6) := by
              rw [← Real.rpow_add hN0_pos]
              norm_num
          _ ≤ t := ht_bound
      have hbad2_le : (P n).real bad2 ≤ (1 / 2 : ℝ) * (N₀ n : ℝ) ^ (-(1 : ℝ) / 2) :=
        chebyshev_bad_dens_preimage_le (P n) (φ n) (hP_map n) hN1
      have hbad3_le : (P n).real bad3 ≤ (N₀ n : ℝ) ^ (-1 : ℝ) := by
        have hmap_apply : (P n).real bad3 = ((P n).map (φ n)).real bad_edge := by
          rw [measureReal_def, measureReal_def,
            Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
        rw [hmap_apply, hP_map n]
        exact hEdge (N₀ n) hN_edge hN1
      have hunion : (P n).real (bad1 ∪ (bad2 ∪ bad3)) ≤
          (P n).real bad1 + ((P n).real bad2 + (P n).real bad3) :=
        (measureReal_union_le bad1 (bad2 ∪ bad3)).trans
          (add_le_add le_rfl (measureReal_union_le bad2 bad3))
      have hcomp : (P n).real (bad1 ∪ (bad2 ∪ bad3))ᶜ ≤ (P n).real {A | T_est n A ≤ t} :=
        measureReal_mono hsub (measure_ne_top _ _)
      rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ] at hcomp
      linarith
    have hlow : Tendsto (fun n ↦ 1 - ((P n).real {A | gHat n A ≠ g n} +
        (1 / 2 : ℝ) * (N₀ n : ℝ) ^ (-(1 : ℝ) / 2) + (N₀ n : ℝ) ^ (-1 : ℝ))) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((hcons_fail.add hfail_dens).add hfail_edge)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds hle
      (Eventually.of_forall fun _ ↦
        (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ)
  refine ⟨h_atBot, h_dens, fun {Ω'} _ ν _ Z ↦ ?_⟩
  exact not_tendstoInDistribution_of_tendsto_prob_atBot h_atBot ν Z

/-- When `(K n)^3 / (n + 1)^2 → 0` and `(n + 1) / K n → ∞`, all `K n` empirical block edge
densities `estBlockProbMatrix A (gHat n A) k k` lie uniformly in `[1 / 4, 3 / 4]` with probability
tending to `1`. -/
theorem estBlockProbMatrix_forall_mem_Icc_tendsto_one
    (K : ℕ → ℕ) (hK1 : ∀ n, 1 ≤ K n) (hKn : ∀ n, K n ≤ n + 1)
    (hK_ratio : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) / (K n : ℝ))) atTop atTop)
    (hK_cube : Tendsto (fun n : ℕ ↦ ((K n : ℝ) ^ 3 / ((n + 1 : ℝ) ^ 2))) atTop (𝓝 0))
    (gHat : ∀ n, SimpleGraph (Fin (n + 1)) → Fin (n + 1) → Fin (K n))
    (hcons : IsConsistentCommunityEstimator
      (fun n ↦ sbmMeasure (modBlockPartition n (K n) (hK1 n)) (equiAssortativeMatrix (K n))
        (equiAssortativeMatrix_isBlockProbMatrix (K n)))
      K (fun n ↦ modBlockPartition n (K n) (hK1 n)) gHat) :
    let g : ∀ n, Fin (n + 1) → Fin (K n) := fun n ↦ modBlockPartition n (K n) (hK1 n)
    let G : ∀ n, Matrix (Fin (K n)) (Fin (K n)) ℝ := fun n ↦ equiAssortativeMatrix (K n)
    let P : ∀ n, Measure (SimpleGraph (Fin (n + 1))) :=
      fun n ↦ sbmMeasure (g n) (G n) (equiAssortativeMatrix_isBlockProbMatrix (K n))
    Tendsto (fun n ↦ (P n).real
      {A | let _ := Classical.decRel A.Adj
        ∀ k : Fin (K n), estBlockProbMatrix A (gHat n A) k k ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)})
      atTop (𝓝 1) := by
  intro g G P
  have hcons_fail : Tendsto (fun n ↦ (P n).real {A | gHat n A ≠ g n}) atTop (𝓝 0) :=
    tendsto_prob_ne_zero_of_consistent hcons
  have h32_ev : ∀ᶠ n : ℕ in atTop, (32 : ℝ) ≤ ((n : ℝ) + 1) / (K n : ℝ) :=
    hK_ratio.eventually_ge_atTop 32
  have hle : ∀ᶠ n in atTop,
      1 - ((P n).real {A | gHat n A ≠ g n} +
        128 * ((K n : ℝ) ^ 3 / ((n + 1 : ℝ) ^ 2))) ≤
      (P n).real {A | let _ := Classical.decRel A.Adj
        ∀ k : Fin (K n), estBlockProbMatrix A (gHat n A) k k ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)} := by
    filter_upwards [h32_ev] with n h32
    have h32' : (32 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / (K n : ℝ) := by
      push_cast; exact h32
    have hBal := modBlockPartition_isBalanced (hK1 n) (hKn n)
    let bad1 : Set (SimpleGraph (Fin (n + 1))) := {A | gHat n A ≠ g n}
    let bad_k : Fin (K n) → Set (SimpleGraph (Fin (n + 1))) := fun k ↦
      {A | let _ := Classical.decRel A.Adj
        (1 / 8 : ℝ) ≤
          |estBlockProbMatrix A (g n) k k -
            (1 / 2 - 1 / (2 * ((Fintype.card {v : Fin (n + 1) // g n v = k} : ℕ) : ℝ)))|}
    let bad2 : Set (SimpleGraph (Fin (n + 1))) := ⋃ k : Fin (K n), bad_k k
    have hsub : (bad1 ∪ bad2)ᶜ ⊆ {A | let _ := Classical.decRel A.Adj
        ∀ k : Fin (K n), estBlockProbMatrix A (gHat n A) k k ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)} := by
      intro A hA k
      simp only [Set.mem_compl_iff, Set.mem_union, not_or, Set.mem_iUnion, not_exists,
        Set.mem_ofPred_eq, not_ne_iff, not_le, bad1, bad2, bad_k] at hA
      let _ := Classical.decRel A.Adj
      have hg_eq : gHat n A = g n := hA.1
      rw [(estBlock_congr A hg_eq k).2.1]
      have hb := ((isBalancedPartition_iff (1 / 2) 2 (g n)).mp hBal).2.2 k
      rw [← Fintype.card_subtype] at hb
      have hcard16 : (16 : ℝ) ≤ (Fintype.card {v : Fin (n + 1) // g n v = k} : ℝ) := by
        linarith [hb.1]
      have h_off : 1 / (2 * (Fintype.card {v : Fin (n + 1) // g n v = k} : ℝ)) ≤ 1 / 8 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      have htri := abs_add_le
        (estBlockProbMatrix A (g n) k k -
          (1 / 2 - 1 / (2 * (Fintype.card {v : Fin (n + 1) // g n v = k} : ℝ))))
        (-(1 / (2 * (Fintype.card {v : Fin (n + 1) // g n v = k} : ℝ))))
      have hdiff : estBlockProbMatrix A (g n) k k - 1 / 2 =
          (estBlockProbMatrix A (g n) k k -
            (1 / 2 - 1 / (2 * (Fintype.card {v : Fin (n + 1) // g n v = k} : ℝ)))) +
          (-(1 / (2 * (Fintype.card {v : Fin (n + 1) // g n v = k} : ℝ)))) := by ring
      have h1 : |estBlockProbMatrix A (g n) k k -
          (1 / 2 - 1 / (2 * (Fintype.card {v : Fin (n + 1) // g n v = k} : ℝ)))| ≤ 1 / 8 :=
        (hA.2 k).le
      have h2 : |(-(1 / (2 * (Fintype.card {v : Fin (n + 1) // g n v = k} : ℝ))))| ≤ 1 / 8 := by
        rw [abs_neg, abs_of_nonneg (by positivity)]
        exact h_off
      have habs : |estBlockProbMatrix A (g n) k k - 1 / 2| ≤ 1 / 4 := by
        rw [hdiff]
        exact htri.trans (by linarith)
      have hq := abs_le.mp habs
      exact ⟨by linarith, by linarith⟩
    have hbad_k_le : ∀ k : Fin (K n),
        (P n).real (bad_k k) ≤ 128 * ((K n : ℝ) ^ 2 / ((n + 1 : ℝ) ^ 2)) := by
      intro k
      let Nk := Fintype.card {v : Fin (n + 1) // g n v = k}
      have hb := ((isBalancedPartition_iff (1 / 2) 2 (g n)).mp hBal).2.2 k
      rw [← Fintype.card_subtype] at hb
      have hNk16 : 16 ≤ Nk := by
        have hr : (16 : ℝ) ≤ (Nk : ℝ) := by linarith [hb.1]
        exact_mod_cast hr
      have hNk1 : 1 ≤ Nk := by omega
      let ek : {v : Fin (n + 1) // g n v = k} ≃ Fin Nk := Fintype.equivFin _
      let φk : SimpleGraph (Fin (n + 1)) → SimpleGraph (Fin Nk) :=
        fun A ↦ (blockSubgraph A (g n) k).comap ek.symm
      have hP_map : (P n).map φk = SimpleGraph.binomialRandom (Fin Nk) halfUnitProb := by
        have hcomp : φk = SimpleGraph.comap ek.symm ∘ (fun A ↦ blockSubgraph A (g n) k) := rfl
        rw [hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete]
        have hsub' := map_blockSubgraph_sbmMeasure (g n)
          (equiAssortativeMatrix_isBlockProbMatrix (K n)) k
        have hG_half : (⟨G n k k, (((isBlockProbMatrix_iff (G n)).mp
            (equiAssortativeMatrix_isBlockProbMatrix (K n))).2 k k).1,
            (((isBlockProbMatrix_iff (G n)).mp
            (equiAssortativeMatrix_isBlockProbMatrix (K n))).2 k k).2⟩ : unitInterval) =
            halfUnitProb := by
          ext; simp [G, coe_halfUnitProb]
        rw [hG_half] at hsub'
        change ((P n).map (fun A ↦ blockSubgraph A (g n) k)).map (SimpleGraph.comap ek.symm) =
          SimpleGraph.binomialRandom (Fin Nk) halfUnitProb
        rw [hsub', SimpleGraph.map_comap_binomialRandom ek.symm.injective halfUnitProb]
      let bad_H : Set (SimpleGraph (Fin Nk)) :=
        {H | (1 / 8 : ℝ) ≤
          |edgeSum (fun _ : Sym2 (Fin Nk) ↦ 2 / (Nk : ℝ) ^ 2) H -
            (1 / 2 - 1 / (2 * (Nk : ℝ)))|}
      have hbad_eq : bad_k k = φk ⁻¹' bad_H := by
        ext A
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, bad_k, bad_H]
        let _ := Classical.decRel A.Adj
        rw [estBlockProbMatrix_reindex_eq A (g n) k ek]
      rw [hbad_eq, show (P n).real (φk ⁻¹' bad_H) = ((P n).map φk).real bad_H by
        rw [measureReal_def, measureReal_def,
          Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete],
        hP_map]
      have hcheb := binomialRandom_edgeSum_chebyshev hNk1 (ε := 1 / 8) (by norm_num)
      have hNk_lo : ((n + 1 : ℝ) / (2 * (K n : ℝ))) ≤ (Nk : ℝ) := by
        push_cast at hb
        dsimp only [Nk]
        calc ((n + 1 : ℝ) / (2 * (K n : ℝ)))
            = (1 / 2 : ℝ) * (((n : ℝ) + 1) / (K n : ℝ)) := by ring
          _ ≤ (Fintype.card {v : Fin (n + 1) // g n v = k} : ℝ) := hb.1
      have hK_pos : (0 : ℝ) < K n := Nat.cast_pos.mpr (hK1 n)
      calc (SimpleGraph.binomialRandom (Fin Nk) halfUnitProb).real bad_H
          ≤ (1 / (2 * (Nk : ℝ) ^ 2)) / (1 / 8 : ℝ) ^ 2 := hcheb
        _ = 32 / (Nk : ℝ) ^ 2 := by ring
        _ ≤ 32 / ((n + 1 : ℝ) / (2 * (K n : ℝ))) ^ 2 := by
            gcongr
        _ = 128 * ((K n : ℝ) ^ 2 / ((n + 1 : ℝ) ^ 2)) := by
            field_simp [hK_pos.ne']
            ring
    have hbad2_le : (P n).real bad2 ≤ 128 * ((K n : ℝ) ^ 3 / ((n + 1 : ℝ) ^ 2)) := by
      calc (P n).real bad2
          ≤ ∑ k : Fin (K n), (P n).real (bad_k k) := by
            rw [show bad2 = ⋃ k ∈ (Finset.univ : Finset (Fin (K n))), bad_k k by
              ext A; simp [bad2]]
            exact measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _ : Fin (K n), 128 * ((K n : ℝ) ^ 2 / ((n + 1 : ℝ) ^ 2)) :=
            Finset.sum_le_sum fun k _ ↦ hbad_k_le k
        _ = 128 * ((K n : ℝ) ^ 3 / ((n + 1 : ℝ) ^ 2)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hunion : (P n).real (bad1 ∪ bad2) ≤ (P n).real bad1 + (P n).real bad2 :=
      measureReal_union_le bad1 bad2
    have hcomp : (P n).real (bad1 ∪ bad2)ᶜ ≤ (P n).real _ :=
      measureReal_mono hsub (measure_ne_top _ _)
    rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ] at hcomp
    linarith
  have hlow : Tendsto (fun n ↦ 1 - ((P n).real {A | gHat n A ≠ g n} +
      128 * ((K n : ℝ) ^ 3 / ((n + 1 : ℝ) ^ 2)))) atTop (𝓝 1) := by
    have h128 : Tendsto (fun n ↦ 128 * ((K n : ℝ) ^ 3 / ((n + 1 : ℝ) ^ 2))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (128 : ℝ))).mul hK_cube
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hcons_fail.add h128)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds hle
    (Eventually.of_forall fun _ ↦
      (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ)

end Papers.arxiv_2507_15471
