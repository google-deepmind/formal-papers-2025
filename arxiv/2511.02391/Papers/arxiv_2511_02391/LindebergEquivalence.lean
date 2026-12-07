module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. T. Dung, H. T. P. Thao, "Total variation
   bounds in the Lindeberg central limit theorem", arXiv:2511.02391v2,
   https://arxiv.org/abs/2511.02391. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2511_02391.TotalVariationBound

import PaperLib.Probability.CentralLimitTheorem.FellerConverse

/-!
# Lindeberg Total Variation Equivalence (Corollary 1.1)

Formalization of Corollary 1.1 from *Total variation bounds in the Lindeberg central limit theorem*
(`arXiv:2511.02391v2` by N. T. Dung and H. T. P. Thao) under standard Lean axioms: under uniformly
bounded standardized Fisher information `sup_k J(X_k) < ∞`, Lindeberg's condition is equivalent to
`d_TV(S_n, N) → 0` together with the Feller–Lévy variance-ratio decay condition.

## Main declarations

- `Papers.arxiv_2511_02391.lindeberg_iff_tendsto_totalVariationDist_and_feller`
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_02391

/-! ### Auxiliary Truncation and Maximum-Scaling Lemmas -/

private lemma inv_mul_fold_max_eq (S : Finset ℕ) (f : ℕ → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    c * S.fold max 0 f = S.fold max 0 (fun k ↦ c * f k) := by
  induction S using Finset.induction with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.fold_insert_idem, Finset.fold_insert_idem, mul_max_of_nonneg _ _ hc, ih]

private lemma sum_integral_sq_min_abs_div_cube_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hmem : ∀ i, MemLp (X i) 2 P) (hpos : ∀ i, 0 < ∫ ω, X i ω ^ 2 ∂P)
    {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (_hε1 : ε < 1) :
    let b : ℝ := partialNormStd P X n
    (∑ k ∈ Finset.range n, ∫ ω, |X k ω| ^ 2 * min b |X k ω| ∂P) / b ^ 3 ≤
      (b ^ 2)⁻¹ *
        (∑ k ∈ Finset.range n, ∫ ω in {ω | ε * b < |X k ω|}, X k ω ^ 2 ∂P) + ε := by
  intro b
  have hb_pos : 0 < b := partialNormStd_pos P X hn (fun i _ ↦ hpos i)
  have h_term (k : ℕ) :
      ∫ ω, |X k ω| ^ 2 * min b |X k ω| ∂P ≤
        b * ((∫ ω in {ω | ε * b < |X k ω|}, X k ω ^ 2 ∂P) + ε * ∫ ω, X k ω ^ 2 ∂P) := by
    let Xk : Ω → ℝ := (hmem k).aestronglyMeasurable.mk (X k)
    have hXk_meas : Measurable Xk := (hmem k).aestronglyMeasurable.measurable_mk
    have hXXk : X k =ᵐ[P] Xk := (hmem k).aestronglyMeasurable.ae_eq_mk
    let A : Set Ω := {ω | ε * b < |X k ω|}
    let A' : Set Ω := {ω | ε * b < |Xk ω|}
    have hA'_meas : MeasurableSet A' := measurableSet_lt measurable_const hXk_meas.norm
    have hA_ae : A =ᵐ[P] A' := by
      filter_upwards [hXXk] with ω hω
      simp [A, A', hω]
    have h_set_eq : (∫ ω in A, X k ω ^ 2 ∂P) = ∫ ω in A', Xk ω ^ 2 ∂P := by
      rw [Measure.restrict_congr_set hA_ae]
      exact setIntegral_congr_ae hA'_meas (hXXk.mono fun ω hω _ ↦ by rw [hω])
    have hsq_int : Integrable (fun ω ↦ X k ω ^ 2) P := (hmem k).integrable_sq
    have hXk_sq_int : Integrable (fun ω ↦ Xk ω ^ 2) P :=
      hsq_int.congr (hXXk.mono fun ω hω ↦ by dsimp only; rw [hω])
    have h_lhs_int : Integrable (fun ω ↦ |X k ω| ^ 2 * min b |X k ω|) P := by
      refine hsq_int.const_mul b |>.mono'
        (((hmem k).aestronglyMeasurable.norm.pow 2).mul
          (Continuous.comp_aestronglyMeasurable₂ continuous_min
            aestronglyMeasurable_const (hmem k).aestronglyMeasurable.norm))
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (le_min hb_pos.le (abs_nonneg _))),
        sq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    have h_rhs_int : Integrable (fun ω ↦ b * (A'.indicator (fun ω ↦ Xk ω ^ 2) ω +
        ε * Xk ω ^ 2)) P :=
      ((hXk_sq_int.indicator hA'_meas).add (hXk_sq_int.const_mul ε)).const_mul b
    have h_pt : ∀ᵐ ω ∂P, |X k ω| ^ 2 * min b |X k ω| ≤
        b * (A'.indicator (fun ω ↦ Xk ω ^ 2) ω + ε * Xk ω ^ 2) := by
      filter_upwards [hXXk] with ω hω
      rw [hω, sq_abs]
      by_cases hω' : ω ∈ A'
      · have h_ind : A'.indicator (fun ω ↦ Xk ω ^ 2) ω = Xk ω ^ 2 := Set.indicator_of_mem hω' _
        rw [h_ind]
        have h1 : Xk ω ^ 2 * min b |Xk ω| ≤ Xk ω ^ 2 * b :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg _)
        have h2 : 0 ≤ b * (ε * Xk ω ^ 2) := by positivity
        linarith
      · have h_not : |Xk ω| ≤ ε * b := not_lt.mp hω'
        have h_ind : A'.indicator (fun ω ↦ Xk ω ^ 2) ω = 0 := Set.indicator_of_notMem hω' _
        rw [h_ind, zero_add]
        have h1 : min b |Xk ω| ≤ ε * b := (min_le_right _ _).trans h_not
        calc Xk ω ^ 2 * min b |Xk ω|
            ≤ Xk ω ^ 2 * (ε * b) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
          _ = b * (ε * Xk ω ^ 2) := by ring
    calc ∫ ω, |X k ω| ^ 2 * min b |X k ω| ∂P
        ≤ ∫ ω, b * (A'.indicator (fun ω ↦ Xk ω ^ 2) ω + ε * Xk ω ^ 2) ∂P :=
          integral_mono_ae h_lhs_int h_rhs_int h_pt
      _ = b * ∫ ω, (A'.indicator (fun ω ↦ Xk ω ^ 2) ω + ε * Xk ω ^ 2) ∂P :=
          integral_const_mul _ _
      _ = b * ((∫ ω in A, X k ω ^ 2 ∂P) + ε * ∫ ω, X k ω ^ 2 ∂P) := by
          rw [integral_add (hXk_sq_int.indicator hA'_meas) (hXk_sq_int.const_mul ε),
            integral_indicator hA'_meas, integral_const_mul, ← h_set_eq]
          congr 2
          congr 1
          exact integral_congr_ae (hXXk.symm.mono fun _ h ↦ by simp [h])
  have h_sum : ∑ k ∈ Finset.range n, ∫ ω, |X k ω| ^ 2 * min b |X k ω| ∂P ≤
      b * ((∑ k ∈ Finset.range n, ∫ ω in {ω | ε * b < |X k ω|}, X k ω ^ 2 ∂P) +
        ε * ∑ k ∈ Finset.range n, ∫ ω, X k ω ^ 2 ∂P) := by
    calc ∑ k ∈ Finset.range n, ∫ ω, |X k ω| ^ 2 * min b |X k ω| ∂P
        ≤ ∑ k ∈ Finset.range n,
            b * ((∫ ω in {ω | ε * b < |X k ω|}, X k ω ^ 2 ∂P) + ε * ∫ ω, X k ω ^ 2 ∂P) :=
          Finset.sum_le_sum fun k _ ↦ h_term k
      _ = b * ∑ k ∈ Finset.range n,
            ((∫ ω in {ω | ε * b < |X k ω|}, X k ω ^ 2 ∂P) + ε * ∫ ω, X k ω ^ 2 ∂P) := by
          rw [← Finset.mul_sum]
      _ = b * ((∑ k ∈ Finset.range n, ∫ ω in {ω | ε * b < |X k ω|}, X k ω ^ 2 ∂P) +
            ε * ∑ k ∈ Finset.range n, ∫ ω, X k ω ^ 2 ∂P) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hb_sq : ∑ k ∈ Finset.range n, ∫ ω, X k ω ^ 2 ∂P = b ^ 2 :=
    (partialNormStd_sq P X n).symm
  rw [hb_sq] at h_sum
  have hb_ne : b ≠ 0 := hb_pos.ne'
  calc (∑ k ∈ Finset.range n, ∫ ω, |X k ω| ^ 2 * min b |X k ω| ∂P) / b ^ 3
      ≤ (b * ((∑ k ∈ Finset.range n, ∫ ω in {ω | ε * b < |X k ω|}, X k ω ^ 2 ∂P) +
          ε * b ^ 2)) / b ^ 3 :=
        div_le_div_of_nonneg_right h_sum (pow_nonneg hb_pos.le 3)
    _ = (b ^ 2)⁻¹ *
          (∑ k ∈ Finset.range n, ∫ ω in {ω | ε * b < |X k ω|}, X k ω ^ 2 ∂P) + ε := by
        field_simp [hb_ne]

/-! ### Corollary 1.1: Lindeberg–Total-Variation Equivalence -/

/-- **Corollary 1.1 (`arXiv:2511.02391`)**: For a sequence `(X_k)_{k ≥ 0}` of independent centered
`L²` random variables with positive variances, locally absolutely continuous densities, and
uniformly bounded standardized Fisher information `sup_k J(X_k) < ∞`, Lindeberg's condition is
equivalent to `d_TV(S_n, N) → 0` together with the Feller–Lévy condition
`max_{k < n} (σ_k² / b_n²) → 0`. -/
theorem lindeberg_iff_tendsto_totalVariationDist_and_feller
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {p : ℕ → ℝ → ℝ}
    (hindep : iIndepFun X P) (hmem : ∀ i, MemLp (X i) 2 P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) (hpos : ∀ i, 0 < ∫ ω, X i ω ^ 2 ∂P)
    (hmap : ∀ i, P.map (X i) = volume.withDensity fun x ↦ ENNReal.ofReal (p i x))
    (hp_ac : ∀ i, InformationTheory.IsLocallyAC (p i))
    (hp_nn : ∀ i x, 0 ≤ p i x) (hp_mass : ∀ i, ∫ x, p i x = 1)
    (hJ_int : ∀ i, Integrable (fun x ↦ (deriv (p i) x) ^ 2 / p i x) volume)
    (hJ_bdd : BddAbove (Set.range fun k ↦ fisherInfoIndex (P.map (X k)))) :
    let b : ℕ → ℝ := partialNormStd P X
    (∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (b n ^ 2)⁻¹ *
        ∑ k ∈ Finset.range n, ∫ ω in {ω | ε * b n < |X k ω|}, X k ω ^ 2 ∂P)
        atTop (𝓝 0)) ↔
      (Tendsto (fun n ↦ totalVariationDist (P.map (partialNormSum P X n)) (gaussianReal 0 1))
          atTop (𝓝 0) ∧
        Tendsto (fun n ↦ (Finset.range n).fold max (0 : ℝ)
          (fun k ↦ (∫ ω, X k ω ^ 2 ∂P) / b n ^ 2)) atTop (𝓝 0)) := by
  intro b
  let Y : ℕ → ℕ → Ω → ℝ := fun n k ω ↦ if 0 < n then X k ω / b n else 0
  have hX_aem : ∀ i, AEMeasurable (X i) P := fun i ↦ (hmem i).aestronglyMeasurable.aemeasurable
  constructor
  · intro h_lind
    have h_arr : ProbabilityTheory.IsLindebergArray Y (fun n ↦ n) (fun _ ↦ P) := by
      simpa only [Y, b, partialNormStd_eq] using
        (ProbabilityTheory.isLindebergArray_div_iff hmem hpos).mpr
          (by simpa only [b, partialNormStd_eq] using h_lind)
    have hfeller_Y :
        Tendsto (fun n ↦ (Finset.range n).fold max (0 : ℝ) (fun k ↦ ∫ ω, Y n k ω ^ 2 ∂P))
          atTop (𝓝 0) :=
      h_arr.tendsto_fold_max_integral_sq
    have hfeller : Tendsto (fun n ↦ (Finset.range n).fold max (0 : ℝ)
        (fun k ↦ (∫ ω, X k ω ^ 2 ∂P) / b n ^ 2)) atTop (𝓝 0) := by
      refine hfeller_Y.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      refine Finset.fold_congr fun k _ ↦ ?_
      have hsq : (fun ω ↦ Y n k ω ^ 2) = fun ω ↦ (X k ω ^ 2) / b n ^ 2 := by
        ext ω; dsimp only [Y]; rw [ite_eq_left (Nat.zero_lt_of_lt hn), div_pow]
      rw [hsq, integral_div]
    refine ⟨?_, hfeller⟩
    rcases hJ_bdd with ⟨C0, hC0⟩
    let J_sup : ℝ := max 1 C0
    have hJ_sup_pos : 0 < J_sup := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hJ_le (k : ℕ) : fisherInfoIndex (P.map (X k)) ≤ J_sup :=
      (hC0 ⟨k, rfl⟩).trans (le_max_right _ _)
    let K : ℝ := √(16 * Real.pi * J_sup)
    have hK_pos : 0 < K := Real.sqrt_pos.mpr (by positivity)
    rw [Metric.tendsto_atTop]
    intro η hη
    let ε : ℝ := min (1 / 2) (η / (2 * K))
    have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hη (by positivity))
    have hε_lt_one : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have h_ev_feller : ∀ᶠ n in atTop,
        (Finset.range n).fold max (0 : ℝ) (fun k ↦ (∫ ω, X k ω ^ 2 ∂P) / b n ^ 2) < 1 / 2 :=
      hfeller.eventually (gt_mem_nhds (by norm_num))
    have h_ev_lind : ∀ᶠ n in atTop,
        (b n ^ 2)⁻¹ * ∑ k ∈ Finset.range n, ∫ ω in {ω | ε * b n < |X k ω|}, X k ω ^ 2 ∂P < ε :=
      (h_lind ε hε_pos).eventually (gt_mem_nhds hε_pos)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_ge_atTop 2 |>.and (h_ev_feller.and h_ev_lind))
    refine ⟨N, fun n hn ↦ ?_⟩
    rcases hN n hn with ⟨hn2, h_max_lt, h_lind_lt⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (totalVariationDist_nonneg _ _)]
    have h_tv_bound := totalVariationDist_partialNormSum_le hindep hmem hmean hpos hmap
      hp_ac hp_nn hp_mass hJ_int hn2
    dsimp only at h_tv_bound
    let maxJ : ℝ := (Finset.range n).fold max 0 (fun k ↦ fisherInfoIndex (P.map (X k)))
    let maxRatio : ℝ := (Finset.range n).fold max 0 (fun k ↦ (∫ ω, X k ω ^ 2 ∂P) / b n ^ 2)
    have hmaxJ_le : maxJ ≤ J_sup := by
      dsimp only [maxJ]
      induction Finset.range n using Finset.induction with
      | empty => simp [hJ_sup_pos.le]
      | insert a s _ ih =>
        rw [Finset.fold_insert_idem]
        exact max_le (hJ_le a) ih
    have hden_gt : (1 / 2 : ℝ) < 1 - maxRatio := by linarith
    have hsqrt_le : √((8 * Real.pi * maxJ) / (1 - maxRatio)) ≤ K := by
      dsimp only [K]
      refine Real.sqrt_le_sqrt ?_
      have hnum_le : 8 * Real.pi * maxJ ≤ 8 * Real.pi * J_sup :=
        mul_le_mul_of_nonneg_left hmaxJ_le (by positivity)
      calc (8 * Real.pi * maxJ) / (1 - maxRatio)
          ≤ (8 * Real.pi * J_sup) / (1 / 2) :=
            div_le_div₀ (by positivity) hnum_le (by norm_num) hden_gt.le
        _ = 16 * Real.pi * J_sup := by ring
    have htrunc_le := sum_integral_sq_min_abs_div_cube_le (n := n) hmem hpos
      (by omega) hε_pos hε_lt_one
    dsimp only at htrunc_le
    have htrunc_lt : (∑ k ∈ Finset.range n, ∫ ω, |X k ω| ^ 2 * min (b n) |X k ω| ∂P) / b n ^ 3 <
        2 * ε := by
      linarith
    calc totalVariationDist (P.map (partialNormSum P X n)) (gaussianReal 0 1)
        ≤ √((8 * Real.pi * maxJ) / (1 - maxRatio)) *
            ((∑ k ∈ Finset.range n, ∫ ω, |X k ω| ^ 2 * min (b n) |X k ω| ∂P) / b n ^ 3) :=
          h_tv_bound
      _ ≤ K * ((∑ k ∈ Finset.range n, ∫ ω, |X k ω| ^ 2 * min (b n) |X k ω| ∂P) / b n ^ 3) :=
          mul_le_mul_of_nonneg_right hsqrt_le
            (div_nonneg (Finset.sum_nonneg fun k _ ↦ integral_nonneg fun ω ↦
              mul_nonneg (sq_nonneg _) (le_min (partialNormStd_nonneg P X n) (abs_nonneg _)))
              (pow_nonneg (partialNormStd_nonneg P X n) 3))
      _ < K * (2 * ε) := mul_lt_mul_of_pos_left htrunc_lt hK_pos
      _ ≤ K * (2 * (η / (2 * K))) := by
          gcongr
          exact min_le_right _ _
      _ = η := by field_simp [hK_pos.ne']
  · rintro ⟨h_tv, hfeller⟩
    have hZ : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) :=
      ⟨aemeasurable_id, Measure.map_id⟩
    have h_tv' : Tendsto (fun n ↦ tvDist (P.map (partialNormSum P X n)) (gaussianReal 0 1))
        atTop (𝓝 0) := by
      simpa [totalVariationDist_eq] using h_tv.const_mul 2
    have h_dist :
        TendstoInDistribution (partialNormSum P X) atTop id (fun _ ↦ P) (gaussianReal 0 1) :=
      MeasureTheory.tendstoInDistribution_of_tendsto_tvDist
        (fun n ↦ aemeasurable_partialNormSum (fun i _ ↦ hX_aem i)) hZ h_tv'
    have hfeller' : Tendsto (fun n ↦ (b n ^ 2)⁻¹ *
        (Finset.range n).fold max (0 : ℝ) (fun k ↦ ∫ ω, X k ω ^ 2 ∂P)) atTop (𝓝 0) := by
      refine hfeller.congr fun n ↦ ?_
      rw [inv_mul_fold_max_eq (Finset.range n) _ (inv_nonneg.mpr (sq_nonneg _))]
      refine Finset.fold_congr fun k _ ↦ ?_
      rw [div_eq_inv_mul]
    have h_dist' :
        TendstoInDistribution
          (fun n ω ↦ (∑ k ∈ Finset.range n, X k ω) / √(∑ k ∈ Finset.range n, ∫ ω, X k ω ^ 2 ∂P))
          atTop id (fun _ ↦ P) (gaussianReal 0 1) := by
      have heq : partialNormSum P X =
          fun n ω ↦ (∑ k ∈ Finset.range n, X k ω) / √(∑ k ∈ Finset.range n, ∫ ω, X k ω ^ 2 ∂P) := by
        ext n ω
        rw [partialNormSum_eq, partialNormStd_eq]
      exact heq ▸ h_dist
    have h_arr : ProbabilityTheory.IsLindebergArray Y (fun n ↦ n) (fun _ ↦ P) := by
      simpa only [Y, b, partialNormStd_eq] using
        ProbabilityTheory.isLindebergArray_div_of_tendstoInDistribution_of_feller
          hmem hindep hmean hpos hZ
          (by simpa only [b, partialNormStd_eq] using hfeller') h_dist'
    simpa only [b, partialNormStd_eq] using
      (ProbabilityTheory.isLindebergArray_div_iff hmem hpos).mp
        (by simpa only [Y, b, partialNormStd_eq] using h_arr)

end Papers.arxiv_2511_02391
