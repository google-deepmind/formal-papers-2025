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

public import Papers.arxiv_2511_02391.ConnectedSupportBound

import PaperLib.InformationTheory.FisherInformation.StamInequality
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Total Variation Bound in the Lindeberg Central Limit Theorem (Theorem 1.1)

Formalization of Step 2 and the full quantitative total variation estimate (Theorem 1.1) from
*Total variation bounds in the Lindeberg central limit theorem* (`arXiv:2511.02391v2` by N. T. Dung
and H. T. P. Thao), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_02391.totalVariationDist_partialNormSum_le`
- `Papers.arxiv_2511_02391.totalVariationDist_partialNormSum_le_of_locationFisherInfo_ne_top`
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_02391

/-! ### Removal of Connected-Support via Gaussian Smoothing (`Step 2`, Theorem 1.1) -/

section MainTheorem

/-- **Theorem 1.1 (`arXiv:2511.02391v2`)**: Quantitative total variation distance bound between the
normalized partial sum `S_n = (∑_{k < n} X_k) / b_n` and the standard normal distribution
`gaussianReal 0 1` for independent zero-mean `L²` random variables `(X_k)_{k ≥ 0}` with positive
variances `σ_k² = E[X_k²] > 0` and locally absolutely continuous densities `p_k` having finite
Fisher information (`n ≥ 2`):
`d_TV(S_n, N) ≤ ((8π max_{k < n} J(X_k)) / (1 - max_{k < n} (σ_k² / b_n²)))^{1/2} *
  (∑_{k < n} E[|X_k|² (b_n ∧ |X_k|)]) / b_n³`. -/
theorem totalVariationDist_partialNormSum_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {p : ℕ → ℝ → ℝ}
    (hindep : iIndepFun X P) (hmem : ∀ i, MemLp (X i) 2 P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) (hpos : ∀ i, 0 < ∫ ω, X i ω ^ 2 ∂P)
    (hmap : ∀ i, P.map (X i) = volume.withDensity fun x ↦ ENNReal.ofReal (p i x))
    (hp_ac : ∀ i, InformationTheory.IsLocallyAC (p i))
    (hp_nn : ∀ i x, 0 ≤ p i x) (hp_mass : ∀ i, ∫ x, p i x = 1)
    (hJ_int : ∀ i, Integrable (fun x ↦ (deriv (p i) x) ^ 2 / p i x) volume)
    {n : ℕ} (hn : 2 ≤ n) :
    let b : ℝ := partialNormStd P X n
    let maxJ : ℝ := (Finset.range n).fold max 0 (fun k ↦ fisherInfoIndex (P.map (X k)))
    let maxRatio : ℝ :=
      (Finset.range n).fold max 0 (fun k ↦ (∫ ω, X k ω ^ 2 ∂P) / b ^ 2)
    totalVariationDist (P.map (partialNormSum P X n)) (gaussianReal 0 1) ≤
      √((8 * Real.pi * maxJ) / (1 - maxRatio)) *
        ((∑ k ∈ Finset.range n, ∫ ω, |X k ω| ^ 2 * min b |X k ω| ∂P) / b ^ 3) := by
  intro b maxJ maxRatio
  have hX : ∀ i, AEMeasurable (X i) P := fun i ↦ (hmem i).aestronglyMeasurable.aemeasurable
  have hb_pos : 0 < b := partialNormStd_pos P X (by omega) (fun i _ ↦ hpos i)
  have hS_aem : AEMeasurable (partialNormSum P X n) P :=
    aemeasurable_partialNormSum (fun i _ ↦ hX i)
  have : IsProbabilityMeasure (P.map (partialNormSum P X n)) :=
    (Measure.isProbabilityMeasure_map_iff hS_aem).mpr inferInstance
  have hmaxRatio_lt : maxRatio < 1 := by
    have hlt : ∀ k ∈ Finset.range n, (∫ ω, X k ω ^ 2 ∂P) / b ^ 2 < 1 := fun k hk ↦ by
      rw [div_lt_one (sq_pos_of_pos hb_pos)]
      have hdecomp := partialNormStd_sq_eq_leaveOneOutStd_sq_add P X (Finset.mem_range.mp hk)
      have hb_kn_pos := leaveOneOutStd_pos P X hn (Finset.mem_range.mp hk) (fun i _ ↦ hpos i)
      nlinarith [sq_pos_of_pos hb_kn_pos]
    have h_ind (S : Finset ℕ) (hS : ∀ k ∈ S, (∫ ω, X k ω ^ 2 ∂P) / b ^ 2 < 1) :
        S.fold max 0 (fun k ↦ (∫ ω, X k ω ^ 2 ∂P) / b ^ 2) < 1 := by
      induction S using Finset.induction with
      | empty => simp
      | insert a s _ ih =>
        rw [Finset.fold_insert_idem]
        exact max_lt (hS a (Finset.mem_insert_self a s))
          (ih fun k hk ↦ hS k (Finset.mem_insert_of_mem hk))
    exact h_ind (Finset.range n) hlt
  have hden_pos : 0 < 1 - maxRatio := sub_pos.mpr hmaxRatio_lt
  have hmaxJ_nn : 0 ≤ maxJ := by
    dsimp only [maxJ]
    induction Finset.range n using Finset.induction with
    | empty => simp
    | insert a s _ ih =>
      rw [Finset.fold_insert_idem]
      exact le_max_of_le_right ih
  have hrhs_nn : 0 ≤ √((8 * Real.pi * maxJ) / (1 - maxRatio)) *
      ((∑ k ∈ Finset.range n, ∫ ω, |X k ω| ^ 2 * min b |X k ω| ∂P) / b ^ 3) := by
    refine mul_nonneg (Real.sqrt_nonneg _) (div_nonneg ?_ (pow_nonneg hb_pos.le 3))
    exact Finset.sum_nonneg fun k _ ↦
      integral_nonneg fun ω ↦ mul_nonneg (sq_nonneg _) (le_min hb_pos.le (abs_nonneg _))
  refine totalVariationDist_le_of_forall_continuous hrhs_nn fun h hcont hb ↦ ?_
  let μN : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  let P' : Measure (Ω × (Fin n → ℝ)) := P.prod μN
  let Xδ : ℝ → ℕ → Ω × (Fin n → ℝ) → ℝ := fun δ k q ↦
    if hk : k < n then X k q.1 + δ * q.2 ⟨k, hk⟩ else X k q.1
  let pδ : ℝ → ℕ → ℝ → ℝ := fun δ k x ↦
    if _ : k < n then
      InformationTheory.gaussianConvPDF (P.map (X k)) ⟨δ ^ 2, sq_nonneg δ⟩ x
    else p k x
  have hN_coord_law (j : Fin n) : HasLaw (fun z : Fin n → ℝ ↦ z j) (gaussianReal 0 1) μN :=
    ⟨measurable_pi_apply j |>.aemeasurable, (measurePreserving_eval _ j).map_eq⟩
  have hN_coord_mem (j : Fin n) : MemLp (fun z : Fin n → ℝ ↦ z j) 2 μN :=
    (memLp_map_measure_iff aestronglyMeasurable_id (hN_coord_law j).aemeasurable).mp
      ((hN_coord_law j).map_eq ▸ memLp_id_gaussianReal 2)
  have hN_coord_mean (j : Fin n) : ∫ z : Fin n → ℝ, z j ∂μN = 0 := by
    have h1 := integral_map (φ := fun z : Fin n → ℝ ↦ z j) (f := fun x : ℝ ↦ x)
      (hN_coord_law j).aemeasurable aestronglyMeasurable_id
    rw [(hN_coord_law j).map_eq] at h1
    simpa [integral_id_gaussianReal] using h1.symm
  have hN_coord_sq (j : Fin n) : ∫ z : Fin n → ℝ, z j ^ 2 ∂μN = 1 := by
    have h1 := integral_map (φ := fun z : Fin n → ℝ ↦ z j) (f := fun x : ℝ ↦ x ^ 2)
      (hN_coord_law j).aemeasurable (continuous_id.pow 2).aestronglyMeasurable
    rw [(hN_coord_law j).map_eq] at h1
    have hvar := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_sub (memLp_id_gaussianReal 2)] at hvar
    simp only [id_eq, integral_id_gaussianReal, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero, NNReal.coe_one] at hvar
    exact h1.symm.trans hvar
  have h_fst_int (g : Ω → ℝ) : ∫ q : Ω × (Fin n → ℝ), g q.1 ∂P' = ∫ ω, g ω ∂P := by
    dsimp only [P']
    simpa [mul_one, integral_const, probReal_univ] using
      integral_prod_mul (μ := P) (ν := μN) g (fun _ : Fin n → ℝ ↦ (1 : ℝ))
  have h_snd_int (g : (Fin n → ℝ) → ℝ) : ∫ q : Ω × (Fin n → ℝ), g q.2 ∂P' = ∫ z, g z ∂μN := by
    dsimp only [P']
    simpa [one_mul, integral_const, probReal_univ] using
      integral_prod_mul (μ := P) (ν := μN) (fun _ : Ω ↦ (1 : ℝ)) g
  have hXδ_mem (δ : ℝ) (k : ℕ) : MemLp (Xδ δ k) 2 P' := by
    dsimp only [Xδ]
    split_ifs with hk
    · have h1 : MemLp (fun q : Ω × (Fin n → ℝ) ↦ X k q.1) 2 P' :=
        (hmem k).comp_measurePreserving measurePreserving_fst
      have h2 : MemLp (fun q : Ω × (Fin n → ℝ) ↦ q.2 ⟨k, hk⟩) 2 P' :=
        (hN_coord_mem ⟨k, hk⟩).comp_measurePreserving measurePreserving_snd
      exact h1.add (h2.const_mul δ)
    · exact (hmem k).comp_measurePreserving measurePreserving_fst
  have hXδ_mean (δ : ℝ) (k : ℕ) : ∫ q, Xδ δ k q ∂P' = 0 := by
    dsimp only [Xδ]
    split_ifs with hk
    · have h1 : MemLp (fun q : Ω × (Fin n → ℝ) ↦ X k q.1) 2 P' :=
        (hmem k).comp_measurePreserving measurePreserving_fst
      have h2 : MemLp (fun q : Ω × (Fin n → ℝ) ↦ q.2 ⟨k, hk⟩) 2 P' :=
        (hN_coord_mem ⟨k, hk⟩).comp_measurePreserving measurePreserving_snd
      rw [integral_add (h1.integrable one_le_two) ((h2.integrable one_le_two).const_mul δ),
        integral_const_mul, h_fst_int (X k), h_snd_int (fun z : Fin n → ℝ ↦ z ⟨k, hk⟩),
        hmean k, hN_coord_mean ⟨k, hk⟩]
      ring
    · rw [h_fst_int (X k), hmean k]
  have hXδ_sq (δ : ℝ) (k : ℕ) :
      ∫ q, Xδ δ k q ^ 2 ∂P' =
        if k < n then (∫ ω, X k ω ^ 2 ∂P) + δ ^ 2 else ∫ ω, X k ω ^ 2 ∂P := by
    dsimp only [Xδ]
    split_ifs with hk
    · have h1 : MemLp (fun q : Ω × (Fin n → ℝ) ↦ X k q.1) 2 P' :=
        (hmem k).comp_measurePreserving measurePreserving_fst
      have h2 : MemLp (fun q : Ω × (Fin n → ℝ) ↦ q.2 ⟨k, hk⟩) 2 P' :=
        (hN_coord_mem ⟨k, hk⟩).comp_measurePreserving measurePreserving_snd
      have hexp : (fun q : Ω × (Fin n → ℝ) ↦ (X k q.1 + δ * q.2 ⟨k, hk⟩) ^ 2) =
          fun q ↦ X k q.1 ^ 2 + (2 * δ) * (X k q.1 * q.2 ⟨k, hk⟩) + δ ^ 2 * q.2 ⟨k, hk⟩ ^ 2 := by
        ext q; ring
      have hcross : ∫ q, X k q.1 * q.2 ⟨k, hk⟩ ∂P' = 0 := by
        dsimp only [P']
        rw [integral_prod_mul (X k) (fun z : Fin n → ℝ ↦ z ⟨k, hk⟩),
          hmean k, zero_mul]
      have hcross_int : Integrable (fun q : Ω × (Fin n → ℝ) ↦ X k q.1 * q.2 ⟨k, hk⟩) P' :=
        ((hmem k).integrable one_le_two).mul_prod ((hN_coord_mem ⟨k, hk⟩).integrable one_le_two)
      have hint1 : Integrable (fun q : Ω × (Fin n → ℝ) ↦ X k q.1 ^ 2) P' := h1.integrable_sq
      have hint2 : Integrable (fun q : Ω × (Fin n → ℝ) ↦ 2 * δ * (X k q.1 * q.2 ⟨k, hk⟩)) P' :=
        hcross_int.const_mul (2 * δ)
      have hint12 : Integrable
          (fun q : Ω × (Fin n → ℝ) ↦ X k q.1 ^ 2 + 2 * δ * (X k q.1 * q.2 ⟨k, hk⟩)) P' :=
        hint1.add hint2
      have hint3 : Integrable (fun q : Ω × (Fin n → ℝ) ↦ δ ^ 2 * q.2 ⟨k, hk⟩ ^ 2) P' :=
        h2.integrable_sq.const_mul (δ ^ 2)
      rw [hexp, integral_add hint12 hint3, integral_add hint1 hint2,
        integral_const_mul, integral_const_mul, hcross,
        h_fst_int (fun ω ↦ X k ω ^ 2), h_snd_int (fun z : Fin n → ℝ ↦ z ⟨k, hk⟩ ^ 2),
        hN_coord_sq ⟨k, hk⟩]
      ring
    · rw [h_fst_int (fun ω ↦ X k ω ^ 2)]
  have hXδ_pos (δ : ℝ) (k : ℕ) : 0 < ∫ q, Xδ δ k q ^ 2 ∂P' := by
    rw [hXδ_sq]; split_ifs <;> linarith [hpos k, sq_nonneg δ]
  have hXδ_indep (δ : ℝ) : iIndepFun (Xδ δ) P' := by
    let Y : ℕ → Ω → ℝ := fun i ↦ (hX i).mk (X i)
    have hY_meas : ∀ i, Measurable (Y i) := fun i ↦ (hX i).measurable_mk
    have hXY : ∀ i, X i =ᵐ[P] Y i := fun i ↦ (hX i).ae_eq_mk
    have hindepY : iIndepFun Y P := hindep.congr hXY
    have hindepN : iIndepFun (fun (j : Fin n) (z : Fin n → ℝ) ↦ z j) μN :=
      ProbabilityTheory.iIndepFun_pi fun j ↦ aemeasurable_id
    let Zall : ℕ ⊕ Fin n → Ω × (Fin n → ℝ) → ℝ :=
      Sum.elim (fun i q ↦ Y i q.1) (fun j q ↦ q.2 j)
    have hZall_meas : ∀ u, Measurable (Zall u) := fun u ↦ by
      cases u with
      | inl i => exact (hY_meas i).comp measurable_fst
      | inr j => exact (measurable_pi_apply j).comp measurable_snd
    have hZall_indep : iIndepFun Zall P' := by
      rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
      intro S sets hsets
      let S₁ : Finset ℕ := S.preimage Sum.inl Sum.inl_injective.injOn
      let S₂ : Finset (Fin n) := S.preimage Sum.inr Sum.inr_injective.injOn
      have hS_split : S = S₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
          S₂.map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext u; cases u <;> simp [S₁, S₂]
      have hdisj : Disjoint (S₁.map ⟨Sum.inl, Sum.inl_injective⟩)
          (S₂.map ⟨Sum.inr, Sum.inr_injective⟩) := by
        rw [Finset.disjoint_left]; intro u hu1 hu2
        rcases Finset.mem_map.mp hu1 with ⟨i, _, rfl⟩
        rcases Finset.mem_map.mp hu2 with ⟨j, _, h⟩
        cases h
      have hset1 : MeasurableSet (⋂ i ∈ S₁, Y i ⁻¹' sets (Sum.inl i)) :=
        Finset.measurableSet_biInter S₁ fun i hi ↦
          hY_meas i (hsets (Sum.inl i) (Finset.mem_preimage.mp hi))
      have hset2 : MeasurableSet (⋂ j ∈ S₂, (fun z : Fin n → ℝ ↦ z j) ⁻¹' sets (Sum.inr j)) :=
        Finset.measurableSet_biInter S₂ fun j hj ↦
          measurable_pi_apply j (hsets (Sum.inr j) (Finset.mem_preimage.mp hj))
      have hinter_eq : (⋂ u ∈ S, Zall u ⁻¹' sets u) =
          (⋂ i ∈ S₁, Y i ⁻¹' sets (Sum.inl i)) ×ˢ
            (⋂ j ∈ S₂, (fun z : Fin n → ℝ ↦ z j) ⁻¹' sets (Sum.inr j)) := by
        ext q
        simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_prod, S₁, S₂, Finset.mem_preimage]
        exact ⟨fun h ↦ ⟨fun i hi ↦ h (Sum.inl i) hi, fun j hj ↦ h (Sum.inr j) hj⟩,
          fun ⟨h1, h2⟩ u hu ↦ by cases u with | inl i => exact h1 i hu | inr j => exact h2 j hu⟩
      have hP1 : ∀ i ∈ S₁,
          P' (Zall (Sum.inl i) ⁻¹' sets (Sum.inl i)) = P (Y i ⁻¹' sets (Sum.inl i)) := by
        intro i hi
        have hm : MeasurableSet (Y i ⁻¹' sets (Sum.inl i)) :=
          hY_meas i (hsets (Sum.inl i) (Finset.mem_preimage.mp hi))
        exact measurePreserving_fst.measure_preimage hm.nullMeasurableSet
      have hP2 : ∀ j ∈ S₂,
          P' (Zall (Sum.inr j) ⁻¹' sets (Sum.inr j)) =
            μN ((fun z : Fin n → ℝ ↦ z j) ⁻¹' sets (Sum.inr j)) := by
        intro j hj
        have hm : MeasurableSet ((fun z : Fin n → ℝ ↦ z j) ⁻¹' sets (Sum.inr j)) :=
          measurable_pi_apply j (hsets (Sum.inr j) (Finset.mem_preimage.mp hj))
        exact measurePreserving_snd.measure_preimage hm.nullMeasurableSet
      rw [hinter_eq, Measure.prod_prod,
        hindepY.measure_inter_preimage_eq_mul S₁ (fun i hi ↦
          hsets (Sum.inl i) (Finset.mem_preimage.mp hi)),
        hindepN.measure_inter_preimage_eq_mul S₂ (fun j hj ↦
          hsets (Sum.inr j) (Finset.mem_preimage.mp hj)),
        hS_split, Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map,
        Finset.prod_congr rfl fun i hi ↦ (hP1 i hi).symm,
        Finset.prod_congr rfl fun j hj ↦ (hP2 j hj).symm]
      rfl
    let Yδ : ℕ → Ω × (Fin n → ℝ) → ℝ := fun k q ↦
      if hk : k < n then Y k q.1 + δ * q.2 ⟨k, hk⟩ else Y k q.1
    have hYδ_indep : iIndepFun Yδ P' := by
      let B : ℕ → Set (ℕ ⊕ Fin n) := fun k ↦
        if hk : k < n then {Sum.inl k, Sum.inr ⟨k, hk⟩} else {Sum.inl k}
      have hB_disj : Pairwise (Function.onFun Disjoint B) := fun i j hij ↦ by
        dsimp only [Function.onFun, B]
        split_ifs with hi hj hj <;> simp [hij, hij.symm]
      have hYδ_meas (k : ℕ) :
          Measurable[TauCeti.Probability.blockSigma Zall (B k)] (Yδ k) := by
        dsimp only [Yδ]
        split_ifs with hk
        · have hB_eq : B k = {Sum.inl k, Sum.inr ⟨k, hk⟩} := by dsimp only [B]; rw [dite_eq_left hk]
          rw [hB_eq]
          have h1 : Measurable[TauCeti.Probability.blockSigma Zall {Sum.inl k, Sum.inr ⟨k, hk⟩}]
              (Zall (Sum.inl k)) :=
            TauCeti.Probability.measurable_blockSigma_of_mem (by simp)
          have h2 : Measurable[TauCeti.Probability.blockSigma Zall {Sum.inl k, Sum.inr ⟨k, hk⟩}]
              (Zall (Sum.inr ⟨k, hk⟩)) :=
            TauCeti.Probability.measurable_blockSigma_of_mem (by simp)
          have h_eq : (fun q : Ω × (Fin n → ℝ) ↦ Y k q.1 + δ * q.2 ⟨k, hk⟩) =
              Zall (Sum.inl k) + fun x : Ω × (Fin n → ℝ) ↦ δ * Zall (Sum.inr ⟨k, hk⟩) x := by
            ext q; rfl
          rw [h_eq]
          exact h1.add (h2.const_mul δ)
        · have hB_eq : B k = {Sum.inl k} := by dsimp only [B]; rw [dite_eq_right hk]
          rw [hB_eq]
          exact TauCeti.Probability.measurable_blockSigma_of_mem (Z := Zall)
            (Set.mem_singleton (Sum.inl k))
      rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
      intro S sets hsets
      induction S using Finset.induction with
      | empty => simp
      | insert k s hk_notin ih =>
        have hdisj_union : Disjoint (B k) (⋃ i ∈ s, B i) :=
          Set.disjoint_iUnion₂_right.mpr fun i hi ↦
            hB_disj (ne_of_mem_of_not_mem hi hk_notin).symm
        have h_rest_meas :
            Measurable[TauCeti.Probability.blockSigma Zall (⋃ i ∈ s, B i)]
              (fun q (i : s) ↦ Yδ i.1 q) :=
          @Measurable.of_eval _ _ _
            (TauCeti.Probability.blockSigma Zall (⋃ i ∈ s, B i)) _
            (fun q (i : s) ↦ Yδ i.1 q) fun i : s ↦
              (hYδ_meas i.1).mono
                (TauCeti.Probability.blockSigma_mono (Set.subset_biUnion_of_mem (u := B) i.2))
                (le_refl _)
        have hZ_sub :
            iIndepFun (fun u : ↥(B k ∪ ⋃ i ∈ s, B i) ↦ Zall u.1) P' := by
          refine iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun T t ht ↦ ?_
          let fsets : ℕ ⊕ Fin n → Set ℝ := Function.extend Subtype.val t (fun _ ↦ Set.univ)
          have hfsets_app (u : ↥(B k ∪ ⋃ i ∈ s, B i)) : fsets u.1 = t u :=
            Subtype.val_injective.extend_apply t (fun _ ↦ Set.univ) u
          have h1 := hZall_indep.measure_inter_preimage_eq_mul
            (T.map ⟨Subtype.val, Subtype.val_injective⟩) (sets := fsets)
            (fun x hx ↦ by
              rcases Finset.mem_map.mp hx with ⟨u, hu, rfl⟩
              simpa [hfsets_app u] using ht u hu)
          have hpre : (⋂ u ∈ T, (fun u : ↥(B k ∪ ⋃ i ∈ s, B i) ↦ Zall u.1) u ⁻¹' t u) =
              ⋂ x ∈ T.map ⟨Subtype.val, Subtype.val_injective⟩, Zall x ⁻¹' fsets x := by
            ext q
            simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Set.mem_iInter,
              Set.mem_preimage]
            exact ⟨fun h x ⟨u, hu, hxu⟩ ↦ by rw [← hxu, hfsets_app u]; exact h u hu,
              fun h u hu ↦ by rw [← hfsets_app u]; exact h u.1 ⟨u, hu, rfl⟩⟩
          have hprod :
              (∏ x ∈ T.map ⟨Subtype.val, Subtype.val_injective⟩, P' (Zall x ⁻¹' fsets x)) =
                ∏ u ∈ T, P' ((fun u : ↥(B k ∪ ⋃ i ∈ s, B i) ↦ Zall u.1) u ⁻¹' t u) := by
            rw [Finset.prod_map]
            refine Finset.prod_congr rfl fun u _ ↦ ?_
            simp only [Function.Embedding.coeFn_mk, hfsets_app u]
          rw [hpre, h1, hprod]
        have hind_pair : IndepFun (Yδ k) (fun q (i : s) ↦ Yδ i.1 q) P' :=
          TauCeti.Probability.indepFun_of_measurable_blockSigma hZ_sub
            (fun u _ ↦ hZall_meas u) hdisj_union (hYδ_meas k) h_rest_meas
        have hpi_eq : (fun q (i : s) ↦ Yδ i.1 q) ⁻¹' (Set.pi Set.univ fun i : s ↦ sets i.1) =
            ⋂ i ∈ s, Yδ i ⁻¹' sets i := by
          ext q; simp
        rw [Finset.set_biInter_insert, Finset.prod_insert hk_notin, ← hpi_eq,
          hind_pair.measure_inter_preimage_eq_mul (sets k) (Set.pi Set.univ fun i : s ↦ sets i.1)
            (hsets k (Finset.mem_insert_self k s))
            (MeasurableSet.univ_pi fun i ↦ hsets i.1 (Finset.mem_insert_of_mem i.2)),
          hpi_eq, ih fun i hi ↦ hsets i (Finset.mem_insert_of_mem hi)]
    refine hYδ_indep.congr fun k ↦ ?_
    have hae : (fun q : Ω × (Fin n → ℝ) ↦ Y k q.1) =ᵐ[P'] fun q ↦ X k q.1 :=
      measurePreserving_fst.quasiMeasurePreserving.ae_eq_comp (hXY k).symm
    filter_upwards [hae] with q hq
    dsimp only [Yδ, Xδ]
    split_ifs <;> simp [hq]
  have hXδ_map {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
      P'.map (Xδ δ k) = volume.withDensity fun x ↦ ENNReal.ofReal (pδ δ k x) := by
    dsimp only [Xδ, pδ]
    split_ifs with hk
    · let vδ : ℝ≥0 := ⟨δ ^ 2, sq_nonneg δ⟩
      have hv : vδ ≠ 0 := by
        intro h
        exact pow_ne_zero 2 hδ.ne' (congrArg Subtype.val h)
      let j : Fin n := ⟨k, hk⟩
      let Yk : Ω → ℝ := (hX k).mk (X k)
      have hYk_meas : Measurable Yk := (hX k).measurable_mk
      have hXY : X k =ᵐ[P] Yk := (hX k).ae_eq_mk
      have hmap_Yk : P.map Yk = P.map (X k) := Measure.map_congr hXY.symm
      have hproj_meas : Measurable (fun z : Fin n → ℝ ↦ z j) := measurable_pi_apply j
      have hmul_meas : Measurable (fun x : ℝ ↦ δ * x) := measurable_const_mul δ
      have hlin_meas : Measurable (fun z : Fin n → ℝ ↦ δ * z j) := hmul_meas.comp hproj_meas
      have h1 : P'.map (fun q : Ω × (Fin n → ℝ) ↦ Yk q.1) = P.map (X k) := by
        have hcomp : P'.map (fun q : Ω × (Fin n → ℝ) ↦ Yk q.1) = (P'.map Prod.fst).map Yk :=
          (Measure.map_map hYk_meas measurable_fst).symm
        rw [hcomp, (measurePreserving_fst (μ := P) (ν := μN)).map_eq, hmap_Yk]
      have h2 : P'.map (fun q : Ω × (Fin n → ℝ) ↦ δ * q.2 j) = gaussianReal 0 vδ := by
        have hcomp1 : P'.map (fun q : Ω × (Fin n → ℝ) ↦ δ * q.2 j) =
            (P'.map Prod.snd).map (fun z : Fin n → ℝ ↦ δ * z j) :=
          (Measure.map_map hlin_meas measurable_snd).symm
        have hcomp2 : μN.map (fun z : Fin n → ℝ ↦ δ * z j) =
            (μN.map (fun z : Fin n → ℝ ↦ z j)).map (fun x ↦ δ * x) :=
          (Measure.map_map hmul_meas hproj_meas).symm
        rw [hcomp1, (measurePreserving_snd (μ := P) (ν := μN)).map_eq, hcomp2,
          (hN_coord_law j).map_eq,
          gaussianReal_map_const_mul (c := δ) (μ := 0) (v := 1)]
        congr 1
        · simp
        · exact mul_one _
      have hind12 : IndepFun (fun q : Ω × (Fin n → ℝ) ↦ Yk q.1)
          (fun q : Ω × (Fin n → ℝ) ↦ δ * q.2 j) P' := by
        rw [indepFun_iff_measure_inter_preimage_eq_mul]
        intro s t hs ht
        have hinter : ((fun q : Ω × (Fin n → ℝ) ↦ Yk q.1) ⁻¹' s) ∩
            ((fun q : Ω × (Fin n → ℝ) ↦ δ * q.2 j) ⁻¹' t) =
            (Yk ⁻¹' s) ×ˢ ((fun z : Fin n → ℝ ↦ δ * z j) ⁻¹' t) := by
          ext q; simp
        have h_snd_map : P'.map (fun q : Ω × (Fin n → ℝ) ↦ δ * q.2 j) =
            μN.map (fun z : Fin n → ℝ ↦ δ * z j) := by
          have hcomp1 : P'.map (fun q : Ω × (Fin n → ℝ) ↦ δ * q.2 j) =
              (P'.map Prod.snd).map (fun z : Fin n → ℝ ↦ δ * z j) :=
            (Measure.map_map hlin_meas measurable_snd).symm
          rw [hcomp1, (measurePreserving_snd (μ := P) (ν := μN)).map_eq]
        have h_m1 : Measurable (fun q : Ω × (Fin n → ℝ) ↦ Yk q.1) :=
          hYk_meas.comp measurable_fst
        have h_m2 : Measurable (fun q : Ω × (Fin n → ℝ) ↦ δ * q.2 j) :=
          hlin_meas.comp measurable_snd
        calc P' (((fun q : Ω × (Fin n → ℝ) ↦ Yk q.1) ⁻¹' s) ∩
              ((fun q : Ω × (Fin n → ℝ) ↦ δ * q.2 j) ⁻¹' t))
            = P' ((Yk ⁻¹' s) ×ˢ ((fun z : Fin n → ℝ ↦ δ * z j) ⁻¹' t)) := by
              rw [hinter]
          _ = P (Yk ⁻¹' s) * μN ((fun z : Fin n → ℝ ↦ δ * z j) ⁻¹' t) := by
              dsimp only [P']; exact Measure.prod_prod _ _
          _ = (P.map Yk) s * (μN.map (fun z : Fin n → ℝ ↦ δ * z j)) t := by
              rw [Measure.map_apply hYk_meas hs, Measure.map_apply hlin_meas ht]
          _ = (P'.map (fun q : Ω × (Fin n → ℝ) ↦ Yk q.1)) s *
                (P'.map (fun q : Ω × (Fin n → ℝ) ↦ δ * q.2 j)) t := by
              rw [h1, hmap_Yk, h_snd_map]
          _ = P' ((fun q : Ω × (Fin n → ℝ) ↦ Yk q.1) ⁻¹' s) *
                P' ((fun q : Ω × (Fin n → ℝ) ↦ δ * q.2 j) ⁻¹' t) := by
              rw [Measure.map_apply h_m1 hs, Measure.map_apply h_m2 ht]
      have hae_sum : (fun q : Ω × (Fin n → ℝ) ↦ X k q.1 + δ * q.2 j) =ᵐ[P']
          fun q ↦ Yk q.1 + δ * q.2 j := by
        have hae1 : (fun q : Ω × (Fin n → ℝ) ↦ X k q.1) =ᵐ[P'] fun q ↦ Yk q.1 :=
          measurePreserving_fst.quasiMeasurePreserving.ae_eq_comp hXY
        filter_upwards [hae1] with q hq
        simp [hq]
      have hconv_eq : P'.map (fun q : Ω × (Fin n → ℝ) ↦ Yk q.1 + δ * q.2 j) =
          P'.map (fun q : Ω × (Fin n → ℝ) ↦ Yk q.1) ∗
            P'.map (fun q : Ω × (Fin n → ℝ) ↦ δ * q.2 j) := by
        have h_eq : (fun q : Ω × (Fin n → ℝ) ↦ Yk q.1 + δ * q.2 j) =
            ((fun q : Ω × (Fin n → ℝ) ↦ Yk q.1) + fun q : Ω × (Fin n → ℝ) ↦ δ * q.2 j) := by
          ext q; rfl
        rw [h_eq]
        exact IndepFun.map_add_eq_map_conv_map
          (f := fun q : Ω × (Fin n → ℝ) ↦ Yk q.1)
          (g := fun q : Ω × (Fin n → ℝ) ↦ δ * q.2 j)
          (hYk_meas.comp measurable_fst)
          (hlin_meas.comp measurable_snd)
          hind12
      rw [Measure.map_congr hae_sum, hconv_eq, h1, h2]
      exact InformationTheory.conv_gaussianReal_eq_withDensity (P.map (X k)) hv
    · have h_mp := @measurePreserving_fst _ _ _ _ P μN (Measure.pi.instIsProbabilityMeasure _)
      have hX_fst : AEMeasurable (X k) (P'.map Prod.fst) :=
        h_mp.map_eq.symm ▸ hX k
      have hcomp : P'.map (fun q : Ω × (Fin n → ℝ) ↦ X k q.1) = (P'.map Prod.fst).map (X k) :=
        (AEMeasurable.map_map_of_aemeasurable hX_fst h_mp.aemeasurable).symm
      rw [hcomp, h_mp.map_eq, hmap k]
  have hXδ_ac (δ : ℝ) (k : ℕ) : InformationTheory.IsLocallyAC (pδ δ k) := by
    dsimp only [pδ]
    split_ifs with hk
    · exact InformationTheory.isLocallyAC_gaussianConvPDF (P.map (X k)) ⟨δ ^ 2, sq_nonneg δ⟩
    · exact hp_ac k
  have hXδ_nn (δ : ℝ) (k : ℕ) (x : ℝ) : 0 ≤ pδ δ k x := by
    dsimp only [pδ]
    split_ifs with hk
    · exact InformationTheory.gaussianConvPDF_nonneg (P.map (X k)) ⟨δ ^ 2, sq_nonneg δ⟩ x
    · exact hp_nn k x
  have hXδ_mass {δ : ℝ} (hδ : 0 < δ) (k : ℕ) : ∫ x, pδ δ k x = 1 := by
    dsimp only [pδ]
    split_ifs with hk
    · have hv : (⟨δ ^ 2, sq_nonneg δ⟩ : ℝ≥0) ≠ 0 := by
        intro h
        exact pow_ne_zero 2 hδ.ne' (congrArg Subtype.val h)
      exact InformationTheory.integral_gaussianConvPDF_eq_one (P.map (X k)) hv
    · exact hp_mass k
  have hXδ_J_int {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
      Integrable (fun x ↦ (deriv (pδ δ k) x) ^ 2 / pδ δ k x) volume := by
    dsimp only [pδ]
    split_ifs with hk
    · have hv : (⟨δ ^ 2, sq_nonneg δ⟩ : ℝ≥0) ≠ 0 := by
        intro h
        exact pow_ne_zero 2 hδ.ne' (congrArg Subtype.val h)
      exact InformationTheory.integrable_sq_deriv_div_gaussianConvPDF (P.map (X k)) hv
    · exact hJ_int k
  have hXδ_conn {δ : ℝ} (hδ : 0 < δ) (k : ℕ) (hk : k < n) :
      Set.OrdConnected {x : ℝ | 0 < pδ δ k x} := by
    have hv : (⟨δ ^ 2, sq_nonneg δ⟩ : ℝ≥0) ≠ 0 := by
      intro h
      exact pow_ne_zero 2 hδ.ne' (congrArg Subtype.val h)
    have huniv : {x : ℝ | 0 < pδ δ k x} = Set.univ := by
      ext x
      simp only [pδ, dite_eq_left hk, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact InformationTheory.gaussianConvPDF_pos (P.map (X k)) hv x
    rw [huniv]
    exact Set.ordConnected_univ
  have h_step1_bound {δ : ℝ} (hδ : 0 < δ) :
      |∫ q, h (partialNormSum P' (Xδ δ) n q) ∂P' - ∫ z, h z ∂gaussianReal 0 1| ≤
        2 * (√((8 * Real.pi *
            ((Finset.range n).fold max 0 (fun k ↦ fisherInfoIndex (P'.map (Xδ δ k))))) /
            (1 - ((Finset.range n).fold max 0 (fun k ↦
              (∫ q, Xδ δ k q ^ 2 ∂P') / partialNormStd P' (Xδ δ) n ^ 2)))) *
          ((∑ k ∈ Finset.range n,
              ∫ q, |Xδ δ k q| ^ 2 * min (partialNormStd P' (Xδ δ) n) |Xδ δ k q| ∂P') /
            partialNormStd P' (Xδ δ) n ^ 3)) := by
    have htv := totalVariationDist_partialNormSum_le_of_ordConnected
      (hXδ_indep δ) (hXδ_mem δ) (hXδ_mean δ) (hXδ_pos δ) (hXδ_map hδ)
      (hXδ_ac δ) (hXδ_nn δ) (hXδ_mass hδ) (hXδ_J_int hδ) hn (hXδ_conn hδ)
    dsimp only at htv
    have hSδ_aem := aemeasurable_partialNormSum (n := n)
      (fun i _ ↦ (hXδ_mem δ i).aestronglyMeasurable.aemeasurable)
    have : IsProbabilityMeasure (P'.map (partialNormSum P' (Xδ δ) n)) :=
      (Measure.isProbabilityMeasure_map_iff hSδ_aem).mpr inferInstance
    have hdual := MeasureTheory.abs_integral_sub_integral_le_tvDist
      (μ := P'.map (partialNormSum P' (Xδ δ) n)) (ν := gaussianReal 0 1)
      hcont.aestronglyMeasurable hb
    rw [integral_map hSδ_aem hcont.aestronglyMeasurable] at hdual
    rw [totalVariationDist_eq] at htv
    linarith
  have hJδ_le {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (hk : k < n) :
      fisherInfoIndex (P'.map (Xδ δ k)) ≤
        (1 + δ ^ 2 / (∫ ω, X k ω ^ 2 ∂P)) * fisherInfoIndex (P.map (X k)) := by
    let vδ : ℝ≥0 := ⟨δ ^ 2, sq_nonneg δ⟩
    have hv : vδ ≠ 0 := by
      intro h
      exact pow_ne_zero 2 hδ.ne' (congrArg Subtype.val h)
    have hmap_conv : P'.map (Xδ δ k) = (P.map (X k)) ∗ gaussianReal 0 vδ := by
      rw [hXδ_map hδ k, InformationTheory.conv_gaussianReal_eq_withDensity (P.map (X k)) hv]
      simp [pδ, vδ, hk]
    have hfin_k : InformationTheory.locationFisherInfo (P.map (X k)) ≠ ∞ := by
      rw [hmap k, InformationTheory.locationFisherInfo_withDensity_of_isLocallyAC
        (hp_ac k) (hp_nn k) (hp_mass k) (hJ_int k)]
      exact ENNReal.ofReal_ne_top
    have hmono : (InformationTheory.locationFisherInfo (P'.map (Xδ δ k))).toReal ≤
        (InformationTheory.locationFisherInfo (P.map (X k))).toReal := by
      rw [hmap_conv]
      exact ENNReal.toReal_mono hfin_k
        (InformationTheory.locationFisherInfo_conv_le_left (P.map (X k)) (gaussianReal 0 vδ))
    have hvar_k : ProbabilityTheory.variance id (P.map (X k)) = ∫ ω, X k ω ^ 2 ∂P := by
      rw [ProbabilityTheory.variance_map aemeasurable_id (hX k), Function.id_comp,
        ProbabilityTheory.variance_eq_sub (hmem k), hmean k]
      simp
    have hvar_δ : ProbabilityTheory.variance id (P'.map (Xδ δ k)) =
        (∫ ω, X k ω ^ 2 ∂P) + δ ^ 2 := by
      rw [ProbabilityTheory.variance_map aemeasurable_id
          (hXδ_mem δ k).aestronglyMeasurable.aemeasurable, Function.id_comp,
        ProbabilityTheory.variance_eq_sub (hXδ_mem δ k), hXδ_mean δ k]
      simp only [Pi.pow_apply, hXδ_sq δ k, ite_eq_left hk]
      ring
    rw [fisherInfoIndex_eq, fisherInfoIndex_eq, hvar_δ, hvar_k]
    have hσ_pos := hpos k
    have hI_nn : 0 ≤ (InformationTheory.locationFisherInfo (P.map (X k))).toReal :=
      ENNReal.toReal_nonneg
    calc ((∫ ω, X k ω ^ 2 ∂P) + δ ^ 2) *
            (InformationTheory.locationFisherInfo (P'.map (Xδ δ k))).toReal
        ≤ ((∫ ω, X k ω ^ 2 ∂P) + δ ^ 2) *
            (InformationTheory.locationFisherInfo (P.map (X k))).toReal :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = (1 + δ ^ 2 / (∫ ω, X k ω ^ 2 ∂P)) *
            ((∫ ω, X k ω ^ 2 ∂P) *
              (InformationTheory.locationFisherInfo (P.map (X k))).toReal) := by
          field_simp [hσ_pos.ne']
  let c_min : ℝ := (Finset.range n).fold max 0 (fun k ↦ (∫ ω, X k ω ^ 2 ∂P)⁻¹)
  have hc_min_nn : 0 ≤ c_min := by
    dsimp only [c_min]
    induction Finset.range n using Finset.induction with
    | empty => simp
    | insert a s _ ih =>
      rw [Finset.fold_insert_idem]; exact le_max_of_le_right ih
  have hbδ_sq (δ : ℝ) : partialNormStd P' (Xδ δ) n ^ 2 = b ^ 2 + (n : ℝ) * δ ^ 2 := by
    rw [partialNormStd_sq, partialNormStd_sq]
    have h_eq : ∑ k ∈ Finset.range n, ∫ q, Xδ δ k q ^ 2 ∂P' =
        ∑ k ∈ Finset.range n, ((∫ ω, X k ω ^ 2 ∂P) + δ ^ 2) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hXδ_sq δ k, ite_eq_left (Finset.mem_range.mp hk)]
    rw [h_eq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hbδ_tendsto : Tendsto (fun δ : ℝ ↦ partialNormStd P' (Xδ δ) n) (𝓝[>] 0) (𝓝 b) := by
    have h1 : Tendsto (fun δ : ℝ ↦ √(b ^ 2 + (n : ℝ) * δ ^ 2)) (𝓝 0)
        (𝓝 √(b ^ 2 + (n : ℝ) * 0 ^ 2)) :=
      ((continuous_const.add (continuous_const.mul (continuous_pow 2))).sqrt).tendsto 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
      Real.sqrt_sq hb_pos.le] at h1
    exact (h1.mono_left nhdsWithin_le_nhds).congr fun δ ↦ by
      rw [← Real.sqrt_sq (partialNormStd_nonneg P' (Xδ δ) n), hbδ_sq δ]
  have h_finset_tendsto (S : Finset ℕ) (f : ℕ → ℝ → ℝ) (g : ℕ → ℝ)
      (hf : ∀ k ∈ S, Tendsto (f k) (𝓝[>] 0) (𝓝 (g k))) :
      Tendsto (fun δ : ℝ ↦ ∑ k ∈ S, f k δ) (𝓝[>] 0) (𝓝 (∑ k ∈ S, g k)) := by
    induction S using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))
  have hLHS_tendsto :
      Tendsto (fun δ : ℝ ↦ |∫ q, h (partialNormSum P' (Xδ δ) n q) ∂P' - ∫ z, h z ∂gaussianReal 0 1|)
        (𝓝[>] 0) (𝓝 |∫ ω, h (partialNormSum P X n ω) ∂P - ∫ z, h z ∂gaussianReal 0 1|) := by
    have hb0 : partialNormStd P' (Xδ 0) n = b := by
      rw [← Real.sqrt_sq (partialNormStd_nonneg P' (Xδ 0) n), hbδ_sq 0]
      simp [Real.sqrt_sq hb_pos.le]
    have h_base :
        ∫ q, h (partialNormSum P' (Xδ 0) n q) ∂P' = ∫ ω, h (partialNormSum P X n ω) ∂P := by
      have hS0 : partialNormSum P' (Xδ 0) n = fun q ↦ partialNormSum P X n q.1 := by
        ext q
        simp only [partialNormSum_eq]
        rw [hb0]
        simp only [Xδ, zero_mul, add_zero, dite_eq_ite, ite_self, b]
      rw [hS0, h_fst_int (fun ω ↦ h (partialNormSum P X n ω))]
    rw [← h_base]
    refine Continuous.tendsto continuous_abs _ |>.comp ((Tendsto.sub_const ?_ _))
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1)
      (Eventually.of_forall fun δ ↦ (hcont.aestronglyMeasurable.comp_aemeasurable
        (aemeasurable_partialNormSum (n := n)
          (fun i _ ↦ (hXδ_mem δ i).aestronglyMeasurable.aemeasurable))))
      (Eventually.of_forall fun δ ↦ ae_of_all _ fun q ↦ by rw [Real.norm_eq_abs]; exact hb _)
      (integrable_const (1 : ℝ))
      (ae_of_all _ fun q ↦ ?_)
    refine hcont.continuousAt.tendsto.comp ?_
    have hnum_tendsto : Tendsto (fun δ : ℝ ↦ ∑ k ∈ Finset.range n, Xδ δ k q) (𝓝[>] 0)
        (𝓝 (∑ k ∈ Finset.range n, Xδ 0 k q)) := by
      refine h_finset_tendsto (Finset.range n) (fun k δ ↦ Xδ δ k q) (fun k ↦ Xδ 0 k q) fun k hk ↦ ?_
      simp only [Xδ, dite_eq_left (Finset.mem_range.mp hk), zero_mul, add_zero]
      have hc : Continuous (fun δ : ℝ ↦ X k q.1 + δ * q.2 ⟨k, Finset.mem_range.mp hk⟩) := by
        fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hbδ_tendsto0 : Tendsto (fun δ : ℝ ↦ partialNormStd P' (Xδ δ) n) (𝓝[>] 0)
        (𝓝 (partialNormStd P' (Xδ 0) n)) := hb0.symm ▸ hbδ_tendsto
    simp only [partialNormSum_eq]
    exact hnum_tendsto.div hbδ_tendsto0 (hb0 ▸ hb_pos.ne')
  have h_upper (δ : ℝ) (hδ : 0 < δ) (hδ_small : δ ^ 2 < b ^ 2 * (1 - maxRatio)) :
      2 * (√((8 * Real.pi *
          ((Finset.range n).fold max 0 (fun k ↦ fisherInfoIndex (P'.map (Xδ δ k))))) /
          (1 - ((Finset.range n).fold max 0 (fun k ↦
            (∫ q, Xδ δ k q ^ 2 ∂P') / partialNormStd P' (Xδ δ) n ^ 2)))) *
        ((∑ k ∈ Finset.range n,
            ∫ q, |Xδ δ k q| ^ 2 * min (partialNormStd P' (Xδ δ) n) |Xδ δ k q| ∂P') /
          partialNormStd P' (Xδ δ) n ^ 3)) ≤
      2 * (√((8 * Real.pi * ((1 + δ ^ 2 * c_min) * maxJ)) /
          (1 - (maxRatio + δ ^ 2 / b ^ 2))) *
        ((∑ k ∈ Finset.range n,
            ∫ q, |Xδ δ k q| ^ 2 * min (partialNormStd P' (Xδ δ) n) |Xδ δ k q| ∂P') /
          partialNormStd P' (Xδ δ) n ^ 3)) := by
    have hJ_bound : (Finset.range n).fold max 0 (fun k ↦ fisherInfoIndex (P'.map (Xδ δ k))) ≤
        (1 + δ ^ 2 * c_min) * maxJ := by
      have h_all : ∀ k ∈ Finset.range n,
          fisherInfoIndex (P'.map (Xδ δ k)) ≤ (1 + δ ^ 2 * c_min) * maxJ := fun k hk ↦ by
        have hk' := Finset.mem_range.mp hk
        have h1 := hJδ_le hδ hk'
        have h2 : δ ^ 2 / (∫ ω, X k ω ^ 2 ∂P) ≤ δ ^ 2 * c_min := by
          rw [div_eq_mul_inv]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg δ)
          exact (Finset.le_fold_max (b := 0) (f := fun i ↦ (∫ ω, X i ω ^ 2 ∂P)⁻¹)
            (s := Finset.range n) (c := (∫ ω, X k ω ^ 2 ∂P)⁻¹)).mpr (Or.inr ⟨k, hk, le_rfl⟩)
        have h3 : fisherInfoIndex (P.map (X k)) ≤ maxJ :=
          (Finset.le_fold_max (b := 0) (f := fun i ↦ fisherInfoIndex (P.map (X i)))
            (s := Finset.range n) (c := fisherInfoIndex (P.map (X k)))).mpr (Or.inr ⟨k, hk, le_rfl⟩)
        calc fisherInfoIndex (P'.map (Xδ δ k))
            ≤ (1 + δ ^ 2 / (∫ ω, X k ω ^ 2 ∂P)) * fisherInfoIndex (P.map (X k)) := h1
          _ ≤ (1 + δ ^ 2 * c_min) * maxJ :=
              mul_le_mul (by linarith) h3 (fisherInfoIndex_nonneg _) (by positivity)
      have h_indJ (S : Finset ℕ) (hS : ∀ k ∈ S,
          fisherInfoIndex (P'.map (Xδ δ k)) ≤ (1 + δ ^ 2 * c_min) * maxJ) :
          S.fold max 0 (fun k ↦ fisherInfoIndex (P'.map (Xδ δ k))) ≤
            (1 + δ ^ 2 * c_min) * maxJ := by
        induction S using Finset.induction with
        | empty =>
          rw [Finset.fold_empty]
          exact mul_nonneg (by positivity) hmaxJ_nn
        | insert a s _ ih =>
          rw [Finset.fold_insert_idem]
          exact max_le (hS a (Finset.mem_insert_self a s))
            (ih fun k hk ↦ hS k (Finset.mem_insert_of_mem hk))
      exact h_indJ (Finset.range n) h_all
    have hR_bound : (Finset.range n).fold max 0 (fun k ↦
          (∫ q, Xδ δ k q ^ 2 ∂P') / partialNormStd P' (Xδ δ) n ^ 2) ≤
        maxRatio + δ ^ 2 / b ^ 2 := by
      have h_all : ∀ k ∈ Finset.range n,
          (∫ q, Xδ δ k q ^ 2 ∂P') / partialNormStd P' (Xδ δ) n ^ 2 ≤
            maxRatio + δ ^ 2 / b ^ 2 := fun k hk ↦ by
        have hk' := Finset.mem_range.mp hk
        rw [hXδ_sq δ k, ite_eq_left hk', hbδ_sq δ]
        have hden_ge : b ^ 2 ≤ b ^ 2 + (n : ℝ) * δ ^ 2 := by nlinarith [sq_nonneg δ]
        have h1 : ((∫ ω, X k ω ^ 2 ∂P) + δ ^ 2) / (b ^ 2 + (n : ℝ) * δ ^ 2) ≤
            ((∫ ω, X k ω ^ 2 ∂P) + δ ^ 2) / b ^ 2 :=
          div_le_div_of_nonneg_left (by linarith [hpos k, sq_nonneg δ]) (sq_pos_of_pos hb_pos)
            hden_ge
        have h2 : (∫ ω, X k ω ^ 2 ∂P) / b ^ 2 ≤ maxRatio :=
          (Finset.le_fold_max (b := 0) (f := fun i ↦ (∫ ω, X i ω ^ 2 ∂P) / b ^ 2)
            (s := Finset.range n) (c := (∫ ω, X k ω ^ 2 ∂P) / b ^ 2)).mpr (Or.inr ⟨k, hk, le_rfl⟩)
        calc ((∫ ω, X k ω ^ 2 ∂P) + δ ^ 2) / (b ^ 2 + (n : ℝ) * δ ^ 2)
            ≤ ((∫ ω, X k ω ^ 2 ∂P) + δ ^ 2) / b ^ 2 := h1
          _ = (∫ ω, X k ω ^ 2 ∂P) / b ^ 2 + δ ^ 2 / b ^ 2 := add_div _ _ _
          _ ≤ maxRatio + δ ^ 2 / b ^ 2 := add_le_add_left h2 _
      have hmaxR_nn : 0 ≤ maxRatio := by
        dsimp only [maxRatio]
        induction Finset.range n using Finset.induction with
        | empty => simp
        | insert a s _ ih => rw [Finset.fold_insert_idem]; exact le_max_of_le_right ih
      have h_indR (S : Finset ℕ) (hS : ∀ k ∈ S,
          (∫ q, Xδ δ k q ^ 2 ∂P') / partialNormStd P' (Xδ δ) n ^ 2 ≤
            maxRatio + δ ^ 2 / b ^ 2) :
          S.fold max 0 (fun k ↦
            (∫ q, Xδ δ k q ^ 2 ∂P') / partialNormStd P' (Xδ δ) n ^ 2) ≤
            maxRatio + δ ^ 2 / b ^ 2 := by
        induction S using Finset.induction with
        | empty =>
          rw [Finset.fold_empty]
          exact add_nonneg hmaxR_nn (div_nonneg (sq_nonneg δ) (sq_nonneg b))
        | insert a s _ ih =>
          rw [Finset.fold_insert_idem]
          exact max_le (hS a (Finset.mem_insert_self a s))
            (ih fun k hk ↦ hS k (Finset.mem_insert_of_mem hk))
      exact h_indR (Finset.range n) h_all
    have hden2 : 0 < 1 - (maxRatio + δ ^ 2 / b ^ 2) := by
      rw [sub_pos, add_comm, ← lt_sub_iff_add_lt, div_lt_iff₀ (sq_pos_of_pos hb_pos)]
      linarith
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ ?_) (by positivity)
    · refine Real.sqrt_le_sqrt (div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left hJ_bound (by positivity)) hden2 (by linarith))
    · exact div_nonneg (Finset.sum_nonneg fun k _ ↦ integral_nonneg fun q ↦
        mul_nonneg (sq_nonneg _) (le_min (partialNormStd_nonneg _ _ _) (abs_nonneg _)))
        (pow_nonneg (partialNormStd_nonneg _ _ _) 3)
  have hmom_tendsto (k : ℕ) (hk : k ∈ Finset.range n) :
      Tendsto (fun δ : ℝ ↦ ∫ q, |Xδ δ k q| ^ 2 * min (partialNormStd P' (Xδ δ) n) |Xδ δ k q| ∂P')
        (𝓝[>] 0) (𝓝 (∫ ω, |X k ω| ^ 2 * min b |X k ω| ∂P)) := by
    have hk' := Finset.mem_range.mp hk
    have hb0 : partialNormStd P' (Xδ 0) n = b := by
      rw [← Real.sqrt_sq (partialNormStd_nonneg P' (Xδ 0) n), hbδ_sq 0]
      simp [Real.sqrt_sq hb_pos.le]
    have h_base : (∫ q, |Xδ 0 k q| ^ 2 * min (partialNormStd P' (Xδ 0) n) |Xδ 0 k q| ∂P') =
        ∫ ω, |X k ω| ^ 2 * min b |X k ω| ∂P := by
      have h_eq : (fun q : Ω × (Fin n → ℝ) ↦
            |Xδ 0 k q| ^ 2 * min (partialNormStd P' (Xδ 0) n) |Xδ 0 k q|) =
          fun q ↦ |X k q.1| ^ 2 * min b |X k q.1| := by
        ext q
        rw [hb0]
        simp only [Xδ, dite_eq_left hk', zero_mul, add_zero]
      rw [h_eq, h_fst_int (fun ω ↦ |X k ω| ^ 2 * min b |X k ω|)]
    rw [← h_base]
    let B_dom : ℝ := √(b ^ 2 + (n : ℝ))
    let dom : Ω × (Fin n → ℝ) → ℝ := fun q ↦ B_dom * (2 * (X k q.1 ^ 2 + q.2 ⟨k, hk'⟩ ^ 2))
    have hdom_int : Integrable dom P' := by
      have h1 : MemLp (fun q : Ω × (Fin n → ℝ) ↦ X k q.1) 2 P' :=
        (hmem k).comp_measurePreserving measurePreserving_fst
      have h2 : MemLp (fun q : Ω × (Fin n → ℝ) ↦ q.2 ⟨k, hk'⟩) 2 P' :=
        (hN_coord_mem ⟨k, hk'⟩).comp_measurePreserving measurePreserving_snd
      exact ((h1.integrable_sq.add h2.integrable_sq).const_mul 2).const_mul B_dom
    have h_ev_mem : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Set.Ioo (0 : ℝ) 1 :=
      Ioo_mem_nhdsGT zero_lt_one
    refine tendsto_integral_filter_of_dominated_convergence dom
      (Eventually.of_forall fun δ ↦ ?_)
      (h_ev_mem.mono fun δ hδ ↦ ae_of_all _ fun q ↦ ?_)
      hdom_int
      (ae_of_all _ fun q ↦ ?_)
    · have hm := (hXδ_mem δ k).aestronglyMeasurable
      exact (hm.norm.pow 2).mul
        (Continuous.comp_aestronglyMeasurable₂ continuous_min aestronglyMeasurable_const hm.norm)
    · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
        (le_min (partialNormStd_nonneg _ _ _) (abs_nonneg _)))]
      have hb_le : partialNormStd P' (Xδ δ) n ≤ B_dom := by
        rw [← Real.sqrt_sq (partialNormStd_nonneg P' (Xδ δ) n), hbδ_sq δ]
        refine Real.sqrt_le_sqrt ?_
        nlinarith [sq_nonneg δ, show δ ^ 2 ≤ 1 by nlinarith [hδ.1, hδ.2]]
      have hx_sq : |Xδ δ k q| ^ 2 ≤ 2 * (X k q.1 ^ 2 + q.2 ⟨k, hk'⟩ ^ 2) := by
        simp only [Xδ, dite_eq_left hk', sq_abs]
        have hδ1 : δ ^ 2 ≤ 1 := by nlinarith [hδ.1, hδ.2]
        nlinarith [sq_nonneg (X k q.1 - δ * q.2 ⟨k, hk'⟩), sq_nonneg (q.2 ⟨k, hk'⟩)]
      calc |Xδ δ k q| ^ 2 * min (partialNormStd P' (Xδ δ) n) |Xδ δ k q|
          ≤ |Xδ δ k q| ^ 2 * B_dom :=
            mul_le_mul_of_nonneg_left
              ((min_le_left _ _).trans hb_le) (sq_nonneg _)
        _ ≤ (2 * (X k q.1 ^ 2 + q.2 ⟨k, hk'⟩ ^ 2)) * B_dom :=
            mul_le_mul_of_nonneg_right hx_sq (Real.sqrt_nonneg _)
        _ = dom q := by dsimp only [dom]; ring
    · have hx_tendsto : Tendsto (fun δ : ℝ ↦ Xδ δ k q) (𝓝[>] 0) (𝓝 (Xδ 0 k q)) := by
        simp only [Xδ, dite_eq_left hk', zero_mul, add_zero]
        have hc : Continuous (fun δ : ℝ ↦ X k q.1 + δ * q.2 ⟨k, hk'⟩) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      rw [hb0]
      exact (hx_tendsto.abs.pow 2).mul (hbδ_tendsto.min hx_tendsto.abs)
  have h_surr_tendsto :
      Tendsto (fun δ : ℝ ↦
        2 * (√((8 * Real.pi * ((1 + δ ^ 2 * c_min) * maxJ)) /
            (1 - (maxRatio + δ ^ 2 / b ^ 2))) *
          ((∑ k ∈ Finset.range n,
              ∫ q, |Xδ δ k q| ^ 2 * min (partialNormStd P' (Xδ δ) n) |Xδ δ k q| ∂P') /
            partialNormStd P' (Xδ δ) n ^ 3)))
        (𝓝[>] 0)
        (𝓝 (2 * (√((8 * Real.pi * maxJ) / (1 - maxRatio)) *
          ((∑ k ∈ Finset.range n, ∫ ω, |X k ω| ^ 2 * min b |X k ω| ∂P) / b ^ 3)))) := by
    have h1 : Tendsto (fun δ : ℝ ↦ (1 + δ ^ 2 * c_min) * maxJ) (𝓝[>] 0) (𝓝 maxJ) := by
      have hc : Continuous (fun δ : ℝ ↦ (1 + δ ^ 2 * c_min) * maxJ) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun δ : ℝ ↦ 1 - (maxRatio + δ ^ 2 / b ^ 2)) (𝓝[>] 0) (𝓝 (1 - maxRatio)) := by
      have hc : Continuous (fun δ : ℝ ↦ 1 - (maxRatio + δ ^ 2 / b ^ 2)) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hsqrt : Tendsto (fun δ : ℝ ↦
        √((8 * Real.pi * ((1 + δ ^ 2 * c_min) * maxJ)) /
          (1 - (maxRatio + δ ^ 2 / b ^ 2))))
        (𝓝[>] 0) (𝓝 √((8 * Real.pi * maxJ) / (1 - maxRatio))) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp
        (((tendsto_const_nhds.mul h1).div h2 hden_pos.ne'))
    have hsum : Tendsto (fun δ : ℝ ↦ ∑ k ∈ Finset.range n,
        ∫ q, |Xδ δ k q| ^ 2 * min (partialNormStd P' (Xδ δ) n) |Xδ δ k q| ∂P')
        (𝓝[>] 0) (𝓝 (∑ k ∈ Finset.range n, ∫ ω, |X k ω| ^ 2 * min b |X k ω| ∂P)) :=
      h_finset_tendsto (Finset.range n) _ _ hmom_tendsto
    exact tendsto_const_nhds.mul
      (hsqrt.mul (hsum.div (hbδ_tendsto.pow 3) (pow_ne_zero 3 hb_pos.ne')))
  have h_le_surr : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      |∫ q, h (partialNormSum P' (Xδ δ) n q) ∂P' - ∫ z, h z ∂gaussianReal 0 1| ≤
        2 * (√((8 * Real.pi * ((1 + δ ^ 2 * c_min) * maxJ)) /
            (1 - (maxRatio + δ ^ 2 / b ^ 2))) *
          ((∑ k ∈ Finset.range n,
              ∫ q, |Xδ δ k q| ^ 2 * min (partialNormStd P' (Xδ δ) n) |Xδ δ k q| ∂P') /
            partialNormStd P' (Xδ δ) n ^ 3)) := by
    have h_ev_small : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ^ 2 < b ^ 2 * (1 - maxRatio) := by
      have hc : Continuous (fun δ : ℝ ↦ δ ^ 2) := by fun_prop
      have ht : Tendsto (fun δ : ℝ ↦ δ ^ 2) (𝓝[>] 0) (𝓝 0) := by
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      exact ht.eventually (gt_mem_nhds (mul_pos (sq_pos_of_pos hb_pos) hden_pos))
    filter_upwards [self_mem_nhdsWithin, h_ev_small] with δ hδ hδ_small
    exact (h_step1_bound hδ).trans (h_upper δ hδ hδ_small)
  rw [integral_map hS_aem hcont.aestronglyMeasurable]
  exact le_of_tendsto_of_tendsto hLHS_tendsto h_surr_tendsto h_le_surr

/-- **Theorem 1.1 (finite location Fisher information form, `arXiv:2511.02391v2`)**:
equivalence-preserving variant of `totalVariationDist_partialNormSum_le` assuming only finite
nonparametric location Fisher information `InformationTheory.locationFisherInfo (P.map (X i)) ≠ ∞`
(`J(X_k) < ∞`), without passing an explicit density family `p` or `IsLocallyAC` hypothesis. -/
theorem totalVariationDist_partialNormSum_le_of_locationFisherInfo_ne_top
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hmem : ∀ i, MemLp (X i) 2 P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) (hpos : ∀ i, 0 < ∫ ω, X i ω ^ 2 ∂P)
    (hJ_fin : ∀ i, InformationTheory.locationFisherInfo (P.map (X i)) ≠ ∞)
    {n : ℕ} (hn : 2 ≤ n) :
    let b : ℝ := partialNormStd P X n
    let maxJ : ℝ := (Finset.range n).fold max 0 (fun k ↦ fisherInfoIndex (P.map (X k)))
    let maxRatio : ℝ :=
      (Finset.range n).fold max 0 (fun k ↦ (∫ ω, X k ω ^ 2 ∂P) / b ^ 2)
    totalVariationDist (P.map (partialNormSum P X n)) (gaussianReal 0 1) ≤
      √((8 * Real.pi * maxJ) / (1 - maxRatio)) *
        ((∑ k ∈ Finset.range n, ∫ ω, |X k ω| ^ 2 * min b |X k ω| ∂P) / b ^ 3) := by
  have hX : ∀ i, AEMeasurable (X i) P := fun i ↦ (hmem i).aestronglyMeasurable.aemeasurable
  have hprob : ∀ i, IsProbabilityMeasure (P.map (X i)) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff (hX i)).mpr inferInstance
  have hρ_ex : ∀ i, ∃ ρ : Lp ℝ 2 (P.map (X i)),
      InformationTheory.HasLocationScore (P.map (X i)) ρ := fun i ↦
    InformationTheory.locationFisherInfo_ne_top_iff.mp (hJ_fin i)
  choose ρ hρ using hρ_ex
  let p : ℕ → ℝ → ℝ := fun i ↦ InformationTheory.steinDensity (P.map (X i)) id (ρ i)
  have hH_int (i : ℕ) : Integrable (ρ i) (P.map (X i)) := (Lp.memLp (ρ i)).integrable one_le_two
  have hstein (i : ℕ) : ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∃ A, ∀ x, |f x| ≤ A) →
      (∃ B, ∀ x, |deriv f x| ≤ B) →
      ∫ x, deriv f (id x) ∂(P.map (X i)) = ∫ x, f (id x) * ρ i x ∂(P.map (X i)) :=
    fun f hf hA hB ↦ (hρ i).integral_deriv_eq hf hA hB
  have hmap (i : ℕ) : P.map (X i) = volume.withDensity fun x ↦ ENNReal.ofReal (p i x) := by
    have h := InformationTheory.map_eq_withDensity_steinDensity (P := P.map (X i))
      aemeasurable_id (hH_int i) (hstein i)
    rwa [Measure.map_id] at h
  have hp_ac (i : ℕ) : InformationTheory.IsLocallyAC (p i) :=
    InformationTheory.isLocallyAC_steinDensity aemeasurable_id (hH_int i) (hstein i)
  have hp_nn (i : ℕ) (x : ℝ) : 0 ≤ p i x :=
    InformationTheory.steinDensity_nonneg aemeasurable_id (hH_int i) (hstein i) x
  have hp_mass (i : ℕ) : ∫ x, p i x = 1 :=
    InformationTheory.integral_steinDensity_eq_one aemeasurable_id (hH_int i) (hstein i)
  have hJ_int (i : ℕ) : Integrable (fun x ↦ (deriv (p i) x) ^ 2 / p i x) volume := by
    have hρ' : ∃ ρ' : Lp ℝ 2 (volume.withDensity fun x ↦ ENNReal.ofReal (p i x)),
        InformationTheory.HasLocationScore (volume.withDensity fun x ↦ ENNReal.ofReal (p i x))
          ρ' := by
      rw [← hmap i]
      exact ⟨ρ i, hρ i⟩
    rcases hρ' with ⟨ρ', hρ'⟩
    exact InformationTheory.integrable_sq_deriv_div_of_hasLocationScore (hp_ac i) (hp_nn i)
      (hp_mass i) hρ'
  exact totalVariationDist_partialNormSum_le hindep hmem hmean hpos hmap hp_ac hp_nn hp_mass
    hJ_int hn

end MainTheorem

end Papers.arxiv_2511_02391
