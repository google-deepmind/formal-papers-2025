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

public import Papers.arxiv_2511_02391.LindebergEquivalence
public import Mathlib.MeasureTheory.Measure.LevyConvergence

import PaperLib.InformationTheory.FisherInformation.StamInequality
import PaperLib.Probability.CentralLimitTheorem.FellerConverse
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Classical Lindeberg Central Limit Theorem Recovery (Corollary 1.2)

Formalization of Corollary 1.2 from *Total variation bounds in the Lindeberg central limit
theorem* (`arXiv:2511.02391v2` by N. T. Dung and H. T. P. Thao) under standard Lean axioms,
recovering the classical Lindeberg central limit theorem via independent Gaussian perturbation and
Lévy's continuity theorem.

## Main declarations

- `Papers.arxiv_2511_02391.lindeberg_clt_of_totalVariationBound`
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_02391

private lemma fold_max_zero_nonneg_aux (S : Finset ℕ) (f : ℕ → ℝ) : 0 ≤ S.fold max 0 f := by
  induction S using Finset.induction with
  | empty => simp
  | insert a s _ ih => rw [Finset.fold_insert_idem]; exact le_max_of_le_right ih

private lemma iIndepFun_fst_add_snd_infinitePi
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} (hindep : iIndepFun Y P) (hY : ∀ i, AEMeasurable (Y i) P)
    (ν : ℕ → Measure ℝ) [∀ k, IsProbabilityMeasure (ν k)] :
    iIndepFun (fun (k : ℕ) (q : Ω × (ℕ → ℝ)) ↦ Y k q.1 + q.2 k)
      (P.prod (Measure.infinitePi ν)) := by
  let μN : Measure (ℕ → ℝ) := Measure.infinitePi ν
  let P' : Measure (Ω × (ℕ → ℝ)) := P.prod μN
  let Y' : ℕ → Ω → ℝ := fun i ↦ (hY i).mk (Y i)
  have hY'_meas : ∀ i, Measurable (Y' i) := fun i ↦ (hY i).measurable_mk
  have hYY' : ∀ i, Y i =ᵐ[P] Y' i := fun i ↦ (hY i).ae_eq_mk
  have hindepY' : iIndepFun Y' P := hindep.congr hYY'
  have hindepN : iIndepFun (fun (j : ℕ) (z : ℕ → ℝ) ↦ z j) μN :=
    TauCeti.Probability.iIndepFun_eval_infinitePi ν
  let Zall : ℕ ⊕ ℕ → Ω × (ℕ → ℝ) → ℝ := Sum.elim (fun i q ↦ Y' i q.1) (fun j q ↦ q.2 j)
  have hZall_meas : ∀ u, Measurable (Zall u) := fun u ↦ by
    cases u with
    | inl i => exact (hY'_meas i).comp measurable_fst
    | inr j => exact (measurable_pi_apply j).comp measurable_snd
  have hZall_indep : iIndepFun Zall P' := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    let S₁ : Finset ℕ := S.preimage Sum.inl Sum.inl_injective.injOn
    let S₂ : Finset ℕ := S.preimage Sum.inr Sum.inr_injective.injOn
    have hS_split :
        S = S₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ S₂.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext u; cases u <;> simp [S₁, S₂]
    have hdisj :
        Disjoint (S₁.map ⟨Sum.inl, Sum.inl_injective⟩) (S₂.map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]; intro u hu1 hu2
      rcases Finset.mem_map.mp hu1 with ⟨i, _, rfl⟩
      rcases Finset.mem_map.mp hu2 with ⟨j, _, h⟩; cases h
    have hset1 : MeasurableSet (⋂ i ∈ S₁, Y' i ⁻¹' sets (Sum.inl i)) :=
      Finset.measurableSet_biInter S₁ fun i hi ↦
        hY'_meas i (hsets (Sum.inl i) (Finset.mem_preimage.mp hi))
    have hset2 : MeasurableSet (⋂ j ∈ S₂, (fun z : ℕ → ℝ ↦ z j) ⁻¹' sets (Sum.inr j)) :=
      Finset.measurableSet_biInter S₂ fun j hj ↦
        measurable_pi_apply j (hsets (Sum.inr j) (Finset.mem_preimage.mp hj))
    have hinter_eq : (⋂ u ∈ S, Zall u ⁻¹' sets u) =
        (⋂ i ∈ S₁, Y' i ⁻¹' sets (Sum.inl i)) ×ˢ
          (⋂ j ∈ S₂, (fun z : ℕ → ℝ ↦ z j) ⁻¹' sets (Sum.inr j)) := by
      ext q
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_prod, S₁, S₂, Finset.mem_preimage]
      exact ⟨fun h ↦ ⟨fun i hi ↦ h (Sum.inl i) hi, fun j hj ↦ h (Sum.inr j) hj⟩,
        fun ⟨h1, h2⟩ u hu ↦ by cases u with | inl i => exact h1 i hu | inr j => exact h2 j hu⟩
    have hP1 : ∀ i ∈ S₁,
        P' (Zall (Sum.inl i) ⁻¹' sets (Sum.inl i)) = P (Y' i ⁻¹' sets (Sum.inl i)) := fun i hi ↦
      measurePreserving_fst.measure_preimage
        (hY'_meas i (hsets (Sum.inl i) (Finset.mem_preimage.mp hi))).nullMeasurableSet
    have hP2 : ∀ j ∈ S₂, P' (Zall (Sum.inr j) ⁻¹' sets (Sum.inr j)) =
        μN ((fun z : ℕ → ℝ ↦ z j) ⁻¹' sets (Sum.inr j)) := fun j hj ↦
      measurePreserving_snd.measure_preimage
        (measurable_pi_apply j (hsets (Sum.inr j) (Finset.mem_preimage.mp hj))).nullMeasurableSet
    rw [hinter_eq, Measure.prod_prod,
      hindepY'.measure_inter_preimage_eq_mul S₁ (fun i hi ↦
        hsets (Sum.inl i) (Finset.mem_preimage.mp hi)),
      hindepN.measure_inter_preimage_eq_mul S₂ (fun j hj ↦
        hsets (Sum.inr j) (Finset.mem_preimage.mp hj)),
      hS_split, Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map,
      Finset.prod_congr rfl fun i hi ↦ (hP1 i hi).symm,
      Finset.prod_congr rfl fun j hj ↦ (hP2 j hj).symm]; rfl
  let B : ℕ → Set (ℕ ⊕ ℕ) := fun k ↦ {Sum.inl k, Sum.inr k}
  have hB_disj : Pairwise (Function.onFun Disjoint B) := fun i j hij ↦ by
    dsimp only [Function.onFun, B]; simp [hij.symm]
  have hX'_meas (k : ℕ) :
      Measurable[TauCeti.Probability.blockSigma Zall (B k)]
        (fun q : Ω × (ℕ → ℝ) ↦ Y' k q.1 + q.2 k) := by
    have h1 : Measurable[TauCeti.Probability.blockSigma Zall {Sum.inl k, Sum.inr k}]
        (Zall (Sum.inl k)) := TauCeti.Probability.measurable_blockSigma_of_mem (by simp)
    have h2 : Measurable[TauCeti.Probability.blockSigma Zall {Sum.inl k, Sum.inr k}]
        (Zall (Sum.inr k)) := TauCeti.Probability.measurable_blockSigma_of_mem (by simp)
    have h_eq : (fun q : Ω × (ℕ → ℝ) ↦ Y' k q.1 + q.2 k) =
        Zall (Sum.inl k) + Zall (Sum.inr k) := by ext q; rfl
    rw [h_eq]; exact h1.add h2
  have hX'_indep : iIndepFun (fun (k : ℕ) (q : Ω × (ℕ → ℝ)) ↦ Y' k q.1 + q.2 k) P' := by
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
            (fun q (i : s) ↦ Y' i.1 q.1 + q.2 i.1) :=
        @Measurable.of_eval _ _ _ (TauCeti.Probability.blockSigma Zall (⋃ i ∈ s, B i)) _
          (fun q (i : s) ↦ Y' i.1 q.1 + q.2 i.1) fun i : s ↦
            (hX'_meas i.1).mono
              (TauCeti.Probability.blockSigma_mono (Set.subset_biUnion_of_mem (u := B) i.2))
              (le_refl _)
      have hZ_sub : iIndepFun (fun u : ↥(B k ∪ ⋃ i ∈ s, B i) ↦ Zall u.1) P' := by
        refine iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun T t ht ↦ ?_
        let fsets : ℕ ⊕ ℕ → Set ℝ := Function.extend Subtype.val t (fun _ ↦ Set.univ)
        have hfsets_app (u : ↥(B k ∪ ⋃ i ∈ s, B i)) : fsets u.1 = t u :=
          Subtype.val_injective.extend_apply t (fun _ ↦ Set.univ) u
        have h1 := hZall_indep.measure_inter_preimage_eq_mul
          (T.map ⟨Subtype.val, Subtype.val_injective⟩) (sets := fsets) fun x hx ↦ by
            rcases Finset.mem_map.mp hx with ⟨u, hu, rfl⟩
            simpa [hfsets_app u] using ht u hu
        have hpre : (⋂ u ∈ T, (fun u : ↥(B k ∪ ⋃ i ∈ s, B i) ↦ Zall u.1) u ⁻¹' t u) =
            ⋂ x ∈ T.map ⟨Subtype.val, Subtype.val_injective⟩, Zall x ⁻¹' fsets x := by
          ext q
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Set.mem_iInter, Set.mem_preimage]
          exact ⟨fun h x ⟨u, hu, hxu⟩ ↦ by rw [← hxu, hfsets_app u]; exact h u hu,
            fun h u hu ↦ by rw [← hfsets_app u]; exact h u.1 ⟨u, hu, rfl⟩⟩
        have hprod :
            (∏ x ∈ T.map ⟨Subtype.val, Subtype.val_injective⟩, P' (Zall x ⁻¹' fsets x)) =
              ∏ u ∈ T, P' ((fun u : ↥(B k ∪ ⋃ i ∈ s, B i) ↦ Zall u.1) u ⁻¹' t u) := by
          rw [Finset.prod_map]; refine Finset.prod_congr rfl fun u _ ↦ ?_
          simp only [Function.Embedding.coeFn_mk, hfsets_app u]
        rw [hpre, h1, hprod]
      have hind_pair : IndepFun (fun q : Ω × (ℕ → ℝ) ↦ Y' k q.1 + q.2 k)
            (fun q (i : s) ↦ Y' i.1 q.1 + q.2 i.1) P' :=
        TauCeti.Probability.indepFun_of_measurable_blockSigma hZ_sub
          (fun u _ ↦ hZall_meas u) hdisj_union (hX'_meas k) h_rest_meas
      have hpi_eq : (fun q (i : s) ↦ Y' i.1 q.1 + q.2 i.1) ⁻¹'
          (Set.pi Set.univ fun i : s ↦ sets i.1) =
          ⋂ i ∈ s, (fun q : Ω × (ℕ → ℝ) ↦ Y' i q.1 + q.2 i) ⁻¹' sets i := by ext q; simp
      rw [Finset.set_biInter_insert, Finset.prod_insert hk_notin, ← hpi_eq,
        hind_pair.measure_inter_preimage_eq_mul (sets k) (Set.pi Set.univ fun i : s ↦ sets i.1)
          (hsets k (Finset.mem_insert_self k s))
          (MeasurableSet.univ_pi fun i ↦ hsets i.1 (Finset.mem_insert_of_mem i.2)),
        hpi_eq, ih fun i hi ↦ hsets i (Finset.mem_insert_of_mem hi)]
  refine hX'_indep.congr fun k ↦ ?_
  have hae : (fun q : Ω × (ℕ → ℝ) ↦ Y' k q.1) =ᵐ[P'] fun q ↦ Y k q.1 :=
    measurePreserving_fst.quasiMeasurePreserving.ae_eq_comp (hYY' k).symm
  filter_upwards [hae] with q hq; simp [hq]

private lemma gaussian_tail_sq_tendsto_zero {h : ℕ → ℝ} (hh : Tendsto h atTop atTop) :
    Tendsto (fun n ↦ ∫ z in {z : ℝ | h n < |z|}, z ^ 2 ∂gaussianReal 0 1) atTop (𝓝 0) := by
  have hmeas (n : ℕ) : MeasurableSet {z : ℝ | h n < |z|} :=
    measurableSet_lt measurable_const measurable_norm
  have hdom : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq
  have h_rew : (fun n ↦ ∫ z in {z : ℝ | h n < |z|}, z ^ 2 ∂gaussianReal 0 1) =
      fun n ↦ ∫ z, {z : ℝ | h n < |z|}.indicator (fun x ↦ x ^ 2) z ∂gaussianReal 0 1 := by
    ext n; rw [integral_indicator (hmeas n)]
  have h_nhds : (𝓝 (0 : ℝ)) = 𝓝 (∫ z : ℝ, (0 : ℝ) ∂gaussianReal 0 1) := by
    rw [integral_zero ℝ ℝ]
  rw [h_rew, h_nhds]
  refine tendsto_integral_of_dominated_convergence (fun z : ℝ ↦ z ^ 2)
    (fun n ↦ hdom.aestronglyMeasurable.indicator (hmeas n)) hdom
    (fun n ↦ ae_of_all _ fun z ↦ ?_) (ae_of_all _ fun z ↦ ?_)
  · rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)]
    exact Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ sq_nonneg _)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hh.eventually_gt_atTop |z|] with n hn
    exact (Set.indicator_of_notMem (not_lt.mpr hn.le) _).symm

/-- **Corollary 1.2 (`arXiv:2511.02391`)**: Classical Lindeberg central limit theorem recovered
from the total variation bound via independent Gaussian smoothing (`X_k = Y_k + N_k` with
`N_k ~ N(0, α_k²)`) and Lévy's continuity theorem. -/
theorem lindeberg_clt_of_totalVariationBound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ}
    (hindep : iIndepFun Y P) (hmem : ∀ i, MemLp (Y i) 2 P)
    (hmean : ∀ i, ∫ ω, Y i ω ∂P = 0) (hpos : ∀ i, 0 < ∫ ω, Y i ω ^ 2 ∂P)
    (h_lind : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (partialNormStd P Y n ^ 2)⁻¹ *
        ∑ k ∈ Finset.range n,
          ∫ ω in {ω | ε * partialNormStd P Y n < |Y k ω|}, Y k ω ^ 2 ∂P)
        atTop (𝓝 0)) :
    TendstoInDistribution (partialNormSum P Y) atTop id (fun _ ↦ P) (gaussianReal 0 1) := by
  let α2 : ℕ → ℝ≥0 := fun k ↦ ⟨∫ ω, Y k ω ^ 2 ∂P, integral_nonneg fun ω ↦ sq_nonneg (Y k ω)⟩
  have hα2_ne (k : ℕ) : α2 k ≠ 0 := by
    intro h
    exact (hpos k).ne' (congrArg Subtype.val h)
  let ν : ℕ → Measure ℝ := fun k ↦ gaussianReal 0 (α2 k)
  let μN : Measure (ℕ → ℝ) := Measure.infinitePi ν
  let P' : Measure (Ω × (ℕ → ℝ)) := P.prod μN
  let X : ℕ → Ω × (ℕ → ℝ) → ℝ := fun k q ↦ Y k q.1 + q.2 k
  let p : ℕ → ℝ → ℝ := fun k x ↦ InformationTheory.gaussianConvPDF (P.map (Y k)) (α2 k) x
  have hY_aem : ∀ i, AEMeasurable (Y i) P := fun i ↦ (hmem i).aestronglyMeasurable.aemeasurable
  have hN_law (k : ℕ) : HasLaw (fun z : ℕ → ℝ ↦ z k) (gaussianReal 0 (α2 k)) μN :=
    ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval ν k⟩
  have hN_mem (k : ℕ) : MemLp (fun z : ℕ → ℝ ↦ z k) 2 μN :=
    (hN_law k).memLp (memLp_id_gaussianReal' 2 (by norm_num))
  have hN_mean (k : ℕ) : ∫ z : ℕ → ℝ, z k ∂μN = 0 := by
    rw [(hN_law k).integral_eq, integral_id_gaussianReal]
  have hN_sq (k : ℕ) : ∫ z : ℕ → ℝ, z k ^ 2 ∂μN = ∫ ω, Y k ω ^ 2 ∂P := by
    let evalk : (ℕ → ℝ) → ℝ := fun z ↦ z k
    have hevalk : Measurable evalk := measurable_pi_apply k
    have h_eq : ∫ z : ℕ → ℝ, z k ^ 2 ∂μN = ∫ x : ℝ, x ^ 2 ∂Measure.map evalk μN :=
      (integral_map hevalk.aemeasurable (continuous_pow 2).aestronglyMeasurable).symm
    rw [h_eq, (hN_law k).map_eq, TauCeti.Probability.integral_sq_gaussianReal 0 (α2 k)]
    simp only [zero_pow (two_ne_zero), add_zero]
    rfl
  have h_fst_int (g : Ω → ℝ) (_hg : AEStronglyMeasurable g P) :
      ∫ q : Ω × (ℕ → ℝ), g q.1 ∂P' = ∫ ω, g ω ∂P := by
    dsimp only [P']
    have h := integral_prod_mul (μ := P) (ν := μN) g (fun _ : ℕ → ℝ ↦ (1 : ℝ))
    simpa using h
  have h_snd_int (g : (ℕ → ℝ) → ℝ) (_hg : AEStronglyMeasurable g μN) :
      ∫ q : Ω × (ℕ → ℝ), g q.2 ∂P' = ∫ z, g z ∂μN := by
    dsimp only [P']
    have h := integral_prod_mul (μ := P) (ν := μN) (fun _ : Ω ↦ (1 : ℝ)) g
    simpa using h
  have hX_mem (k : ℕ) : MemLp (X k) 2 P' :=
    ((hmem k).comp_measurePreserving measurePreserving_fst).add
      ((hN_mem k).comp_measurePreserving measurePreserving_snd)
  have hX_mean (k : ℕ) : ∫ q, X k q ∂P' = 0 := by
    have h1 : MemLp (fun q : Ω × (ℕ → ℝ) ↦ Y k q.1) 2 P' :=
      (hmem k).comp_measurePreserving measurePreserving_fst
    have h2 : MemLp (fun q : Ω × (ℕ → ℝ) ↦ q.2 k) 2 P' :=
      (hN_mem k).comp_measurePreserving measurePreserving_snd
    rw [integral_add (h1.integrable one_le_two) (h2.integrable one_le_two),
      h_fst_int (Y k) (hY_aem k).aestronglyMeasurable,
      h_snd_int (fun z : ℕ → ℝ ↦ z k) (measurable_pi_apply k).aestronglyMeasurable,
      hmean k, hN_mean k, add_zero]
  have hX_sq (k : ℕ) : ∫ q, X k q ^ 2 ∂P' = 2 * ∫ ω, Y k ω ^ 2 ∂P := by
    have h1 : MemLp (fun q : Ω × (ℕ → ℝ) ↦ Y k q.1) 2 P' :=
      (hmem k).comp_measurePreserving measurePreserving_fst
    have h2 : MemLp (fun q : Ω × (ℕ → ℝ) ↦ q.2 k) 2 P' :=
      (hN_mem k).comp_measurePreserving measurePreserving_snd
    have hexp : (fun q : Ω × (ℕ → ℝ) ↦ (Y k q.1 + q.2 k) ^ 2) =
        fun q ↦ Y k q.1 ^ 2 + 2 * (Y k q.1 * q.2 k) + q.2 k ^ 2 := by
      ext q; ring
    have hcross_int : Integrable (fun q : Ω × (ℕ → ℝ) ↦ Y k q.1 * q.2 k) P' :=
      ((hmem k).integrable one_le_two).mul_prod ((hN_mem k).integrable one_le_two)
    have hcross : ∫ q, Y k q.1 * q.2 k ∂P' = 0 := by
      dsimp only [P']
      rw [integral_prod_mul (Y k) (fun z : ℕ → ℝ ↦ z k), hmean k, zero_mul]
    have hint1 : Integrable (fun q : Ω × (ℕ → ℝ) ↦ Y k q.1 ^ 2) P' := h1.integrable_sq
    have hint2 : Integrable (fun q : Ω × (ℕ → ℝ) ↦ 2 * (Y k q.1 * q.2 k)) P' :=
      hcross_int.const_mul 2
    have hint12 : Integrable (fun q : Ω × (ℕ → ℝ) ↦ Y k q.1 ^ 2 + 2 * (Y k q.1 * q.2 k)) P' :=
      hint1.add hint2
    rw [hexp, integral_add hint12 h2.integrable_sq, integral_add hint1 hint2,
      integral_const_mul, hcross,
      h_fst_int (fun ω ↦ Y k ω ^ 2) ((hY_aem k).pow_const 2).aestronglyMeasurable,
      h_snd_int (fun z : ℕ → ℝ ↦ z k ^ 2)
        ((measurable_pi_apply k).pow_const 2).aestronglyMeasurable,
      hN_sq k]
    ring
  have hX_pos (k : ℕ) : 0 < ∫ q, X k q ^ 2 ∂P' := by
    rw [hX_sq k]; linarith [hpos k]
  have hX_indep : iIndepFun X P' := iIndepFun_fst_add_snd_infinitePi hindep hY_aem ν
  have hX_map_conv (k : ℕ) : P'.map (X k) = (P.map (Y k)) ∗ gaussianReal 0 (α2 k) := by
    let Yk : Ω → ℝ := (hY_aem k).mk (Y k)
    have hYk_meas : Measurable Yk := (hY_aem k).measurable_mk
    have hYYk : Y k =ᵐ[P] Yk := (hY_aem k).ae_eq_mk
    have hmap_Yk : P.map Yk = P.map (Y k) := Measure.map_congr hYYk.symm
    have hproj_meas : Measurable (fun z : ℕ → ℝ ↦ z k) := measurable_pi_apply k
    have h1 : P'.map (fun q : Ω × (ℕ → ℝ) ↦ Yk q.1) = P.map (Y k) := by
      have hcomp : P'.map (fun q : Ω × (ℕ → ℝ) ↦ Yk q.1) = (P'.map Prod.fst).map Yk :=
        (Measure.map_map hYk_meas measurable_fst).symm
      rw [hcomp, (measurePreserving_fst (μ := P) (ν := μN)).map_eq, hmap_Yk]
    have h2 : P'.map (fun q : Ω × (ℕ → ℝ) ↦ q.2 k) = gaussianReal 0 (α2 k) := by
      have hcomp : P'.map (fun q : Ω × (ℕ → ℝ) ↦ q.2 k) = (P'.map Prod.snd).map (fun z ↦ z k) :=
        (Measure.map_map hproj_meas measurable_snd).symm
      rw [hcomp, (measurePreserving_snd (μ := P) (ν := μN)).map_eq, (hN_law k).map_eq]
    have hind12 : IndepFun (fun q : Ω × (ℕ → ℝ) ↦ Yk q.1) (fun q : Ω × (ℕ → ℝ) ↦ q.2 k) P' := by
      rw [indepFun_iff_measure_inter_preimage_eq_mul]
      intro s t hs ht
      have hinter : ((fun q : Ω × (ℕ → ℝ) ↦ Yk q.1) ⁻¹' s) ∩
          ((fun q : Ω × (ℕ → ℝ) ↦ q.2 k) ⁻¹' t) =
          (Yk ⁻¹' s) ×ˢ ((fun z : ℕ → ℝ ↦ z k) ⁻¹' t) := by
        ext q; simp
      calc P' (((fun q : Ω × (ℕ → ℝ) ↦ Yk q.1) ⁻¹' s) ∩
            ((fun q : Ω × (ℕ → ℝ) ↦ q.2 k) ⁻¹' t))
          = P' ((Yk ⁻¹' s) ×ˢ ((fun z : ℕ → ℝ ↦ z k) ⁻¹' t)) := by rw [hinter]
        _ = P (Yk ⁻¹' s) * μN ((fun z : ℕ → ℝ ↦ z k) ⁻¹' t) := by
            dsimp only [P']; exact Measure.prod_prod _ _
        _ = P' ((fun q : Ω × (ℕ → ℝ) ↦ Yk q.1) ⁻¹' s) *
              P' ((fun q : Ω × (ℕ → ℝ) ↦ q.2 k) ⁻¹' t) := by
            have h_meas_fst : Measurable (fun q : Ω × (ℕ → ℝ) ↦ Yk q.1) :=
              hYk_meas.comp measurable_fst
            have h_meas_snd : Measurable (fun q : Ω × (ℕ → ℝ) ↦ q.2 k) :=
              hproj_meas.comp measurable_snd
            have h_s : P (Yk ⁻¹' s) = P' ((fun q : Ω × (ℕ → ℝ) ↦ Yk q.1) ⁻¹' s) := by
              rw [← Measure.map_apply hYk_meas hs, hmap_Yk, ← h1,
                Measure.map_apply h_meas_fst hs]
            have h_t : μN ((fun z : ℕ → ℝ ↦ z k) ⁻¹' t) =
                P' ((fun q : Ω × (ℕ → ℝ) ↦ q.2 k) ⁻¹' t) := by
              rw [← Measure.map_apply hproj_meas ht, (hN_law k).map_eq, ← h2,
                Measure.map_apply h_meas_snd ht]
            rw [h_s, h_t]
    have hae_sum : (fun q : Ω × (ℕ → ℝ) ↦ Y k q.1 + q.2 k) =ᵐ[P'] fun q ↦ Yk q.1 + q.2 k := by
      have hae1 : (fun q : Ω × (ℕ → ℝ) ↦ Y k q.1) =ᵐ[P'] fun q ↦ Yk q.1 :=
        measurePreserving_fst.quasiMeasurePreserving.ae_eq_comp hYYk
      filter_upwards [hae1] with q hq
      simp [hq]
    have hconv_eq : P'.map (fun q : Ω × (ℕ → ℝ) ↦ Yk q.1 + q.2 k) =
        P'.map (fun q : Ω × (ℕ → ℝ) ↦ Yk q.1) ∗ P'.map (fun q : Ω × (ℕ → ℝ) ↦ q.2 k) := by
      have h_eq : (fun q : Ω × (ℕ → ℝ) ↦ Yk q.1 + q.2 k) =
          ((fun q : Ω × (ℕ → ℝ) ↦ Yk q.1) + fun q : Ω × (ℕ → ℝ) ↦ q.2 k) := by ext q; rfl
      rw [h_eq]
      exact IndepFun.map_add_eq_map_conv_map
        (f := fun q : Ω × (ℕ → ℝ) ↦ Yk q.1) (g := fun q : Ω × (ℕ → ℝ) ↦ q.2 k)
        (hYk_meas.comp measurable_fst) (hproj_meas.comp measurable_snd) hind12
    rw [Measure.map_congr hae_sum, hconv_eq, h1, h2]
  have hX_map (k : ℕ) : P'.map (X k) = volume.withDensity fun x ↦ ENNReal.ofReal (p k x) := by
    rw [hX_map_conv k, InformationTheory.conv_gaussianReal_eq_withDensity (P.map (Y k)) (hα2_ne k)]
  have hJ_le_two (k : ℕ) : fisherInfoIndex (P'.map (X k)) ≤ 2 := by
    have hvar : ProbabilityTheory.variance id (P'.map (X k)) = 2 * (α2 k : ℝ) := by
      rw [ProbabilityTheory.variance_map aemeasurable_id
          (hX_mem k).aestronglyMeasurable.aemeasurable, Function.id_comp,
        ProbabilityTheory.variance_eq_sub (hX_mem k), hX_mean k]
      simp only [Pi.pow_apply, hX_sq k, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, sub_zero]
      rfl
    have hI_le : InformationTheory.locationFisherInfo (P'.map (X k)) ≤ ((α2 k : ℝ≥0∞))⁻¹ := by
      rw [hX_map_conv k]
      exact InformationTheory.locationFisherInfo_conv_gaussianReal_le (P.map (Y k)) (α2 k)
    have hI_toReal : (InformationTheory.locationFisherInfo (P'.map (X k))).toReal ≤
        ((α2 k : ℝ))⁻¹ := by
      have hne : ((α2 k : ℝ≥0∞))⁻¹ ≠ ∞ :=
        ENNReal.inv_ne_top.mpr (ENNReal.coe_ne_zero.mpr (hα2_ne k))
      have h1 := ENNReal.toReal_mono hne hI_le
      rwa [ENNReal.toReal_inv, ENNReal.coe_toReal] at h1
    rw [fisherInfoIndex_eq, hvar]
    have hα_pos : 0 < (α2 k : ℝ) := hpos k
    calc (2 * (α2 k : ℝ)) * (InformationTheory.locationFisherInfo (P'.map (X k))).toReal
        ≤ (2 * (α2 k : ℝ)) * ((α2 k : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left hI_toReal (by positivity)
      _ = 2 := by field_simp [hα_pos.ne']
  have hbX_eq (n : ℕ) : partialNormStd P' X n = √2 * partialNormStd P Y n := by
    rw [partialNormStd_eq, partialNormStd_eq]
    have hsum : ∑ k ∈ Finset.range n, ∫ q, X k q ^ 2 ∂P' =
        2 * ∑ k ∈ Finset.range n, ∫ ω, Y k ω ^ 2 ∂P := by
      simp_rw [hX_sq, ← Finset.mul_sum]
    rw [hsum, Real.sqrt_mul (by norm_num)]
  have hbX_sq (n : ℕ) : partialNormStd P' X n ^ 2 = 2 * partialNormStd P Y n ^ 2 := by
    rw [hbX_eq n, mul_pow, Real.sq_sqrt (by norm_num)]
  have h_arrY : ProbabilityTheory.IsLindebergArray
      (fun n k ω ↦ if 0 < n then Y k ω / partialNormStd P Y n else 0)
      (fun n ↦ n) (fun _ ↦ P) := by
    simpa only [partialNormStd_eq] using
      (ProbabilityTheory.isLindebergArray_div_iff hmem hpos).mpr
        (by simpa only [partialNormStd_eq] using h_lind)
  have hfeller_Y : Tendsto (fun n ↦ (Finset.range n).fold max (0 : ℝ)
      (fun k ↦ (∫ ω, Y k ω ^ 2 ∂P) / partialNormStd P Y n ^ 2)) atTop (𝓝 0) := by
    refine h_arrY.tendsto_fold_max_integral_sq.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine Finset.fold_congr fun k _ ↦ ?_
    have hsq : (fun ω ↦ (if 0 < n then Y k ω / partialNormStd P Y n else 0) ^ 2) =
        fun ω ↦ (Y k ω ^ 2) / partialNormStd P Y n ^ 2 := by
      ext ω; rw [ite_eq_left (Nat.zero_lt_of_lt hn), div_pow]
    rw [hsq, integral_div]
  have hX_lind : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (partialNormStd P' X n ^ 2)⁻¹ *
        ∑ k ∈ Finset.range n,
          ∫ q in {q | ε * partialNormStd P' X n < |X k q|}, X k q ^ 2 ∂P')
        atTop (𝓝 0) := by
    intro ε hε
    let ε' : ℝ := ε * √2 / 2
    have hε' : 0 < ε' := by positivity
    let r : ℕ → ℝ := fun n ↦
      (Finset.range n).fold max (0 : ℝ) (fun k ↦ (∫ ω, Y k ω ^ 2 ∂P) / partialNormStd P Y n ^ 2)
    have hr_nn (n : ℕ) : 0 ≤ r n := fold_max_zero_nonneg_aux _ _
    have h_dom_bound : ∀ᶠ n in atTop,
        (partialNormStd P' X n ^ 2)⁻¹ *
          ∑ k ∈ Finset.range n,
            ∫ q in {q | ε * partialNormStd P' X n < |X k q|}, X k q ^ 2 ∂P' ≤
        (1 + (ε')⁻¹ ^ 2) *
          ((partialNormStd P Y n ^ 2)⁻¹ *
            ∑ k ∈ Finset.range n,
              ∫ ω in {ω | ε' * partialNormStd P Y n < |Y k ω|}, Y k ω ^ 2 ∂P) +
        (ε')⁻¹ ^ 2 * r n +
        ∫ z in {z : ℝ | ε' / √(r n) < |z|}, z ^ 2 ∂gaussianReal 0 1 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      let a : ℝ := partialNormStd P Y n
      have ha_pos : 0 < a := partialNormStd_pos P Y hn (fun i _ ↦ hpos i)
      have ha_sq : ∑ k ∈ Finset.range n, ∫ ω, Y k ω ^ 2 ∂P = a ^ 2 :=
        (partialNormStd_sq P Y n).symm
      have h_each (k : ℕ) (hk : k ∈ Finset.range n) :
          ∫ q in {q | ε * partialNormStd P' X n < |X k q|}, X k q ^ 2 ∂P' ≤
            2 * (∫ ω in {ω | ε' * a < |Y k ω|}, Y k ω ^ 2 ∂P) +
            2 * (∫ ω, Y k ω ^ 2 ∂P) *
              (μN.real {z : ℕ → ℝ | ε' * a < |z k|}) +
            2 * (∫ z in {z : ℕ → ℝ | ε' * a < |z k|}, z k ^ 2 ∂μN) +
            2 * (∫ ω, Y k ω ^ 2 ∂P) *
              (P.real {ω | ε' * a < |Y k ω|}) := by
        let Yk : Ω → ℝ := (hY_aem k).mk (Y k)
        have hYk_meas : Measurable Yk := (hY_aem k).measurable_mk
        have hYYk : Y k =ᵐ[P] Yk := (hY_aem k).ae_eq_mk
        let Xk : Ω × (ℕ → ℝ) → ℝ := fun q ↦ Yk q.1 + q.2 k
        have hXk_meas : Measurable Xk :=
          (hYk_meas.comp measurable_fst).add ((measurable_pi_apply k).comp measurable_snd)
        have hXXk : X k =ᵐ[P'] Xk := by
          have hae1 : (fun q : Ω × (ℕ → ℝ) ↦ Y k q.1) =ᵐ[P'] fun q ↦ Yk q.1 :=
            measurePreserving_fst.quasiMeasurePreserving.ae_eq_comp hYYk
          filter_upwards [hae1] with q hq
          simp [X, Xk, hq]
        let EX : Set (Ω × (ℕ → ℝ)) := {q | ε * partialNormStd P' X n < |X k q|}
        let EX' : Set (Ω × (ℕ → ℝ)) := {q | ε * partialNormStd P' X n < |Xk q|}
        let EY : Set Ω := {ω | ε' * a < |Y k ω|}
        let EY' : Set Ω := {ω | ε' * a < |Yk ω|}
        let EN : Set (ℕ → ℝ) := {z : ℕ → ℝ | ε' * a < |z k|}
        have hEX'_meas : MeasurableSet EX' := measurableSet_lt measurable_const hXk_meas.norm
        have hEY'_meas : MeasurableSet EY' := measurableSet_lt measurable_const hYk_meas.norm
        have hEN_meas : MeasurableSet EN :=
          measurableSet_lt measurable_const (measurable_pi_apply k).norm
        have hEX_ae : EX =ᵐ[P'] EX' := by
          filter_upwards [hXXk] with q hq; simp [EX, EX', hq]
        have hEY_ae : EY =ᵐ[P] EY' := by
          filter_upwards [hYYk] with ω hω; simp [EY, EY', hω]
        have h_set_EX : (∫ q in EX, X k q ^ 2 ∂P') = ∫ q in EX', Xk q ^ 2 ∂P' := by
          rw [Measure.restrict_congr_set hEX_ae]
          exact setIntegral_congr_ae hEX'_meas (hXXk.mono fun q hq _ ↦ by rw [hq])
        have h_set_EY : (∫ ω in EY, Y k ω ^ 2 ∂P) = ∫ ω in EY', Yk ω ^ 2 ∂P := by
          rw [Measure.restrict_congr_set hEY_ae]
          exact setIntegral_congr_ae hEY'_meas (hYYk.mono fun ω hω _ ↦ by rw [hω])
        have hP_EY : P.real EY = P.real EY' := by
          simp only [Measure.real, measure_congr hEY_ae]
        have hYk_sq_int : Integrable (fun ω ↦ Yk ω ^ 2) P :=
          (hmem k).integrable_sq.congr (hYYk.mono fun ω hω ↦ by dsimp only; rw [hω])
        have hXk_sq_int : Integrable (fun q ↦ Xk q ^ 2) P' :=
          (hX_mem k).integrable_sq.congr (hXXk.mono fun q hq ↦ by dsimp only; rw [hq])
        have hsub : EX' ⊆ (EY' ×ˢ Set.univ) ∪ (Set.univ ×ˢ EN) := by
          intro q hq
          simp only [EX', Set.mem_ofPred_eq, hbX_eq n] at hq
          have h_sum_half : ε * (√2 * a) = ε' * a + ε' * a := by
            dsimp only [ε']; ring
          have htri : |Xk q| ≤ |Yk q.1| + |q.2 k| := abs_add_le _ _
          by_cases h1 : ε' * a < |Yk q.1|
          · exact Or.inl ⟨h1, trivial⟩
          · refine Or.inr ⟨trivial, ?_⟩
            have h1' : |Yk q.1| ≤ ε' * a := not_lt.mp h1
            change ε' * a < |q.2 k|
            have hq' : ε' * a + ε' * a < |Xk q| := by
              change ε * (√2 * a) < |Xk q| at hq
              rwa [h_sum_half] at hq
            linarith
        have h_pt : ∀ q, EX'.indicator (fun q ↦ Xk q ^ 2) q ≤
            2 * (EY'.indicator (fun ω ↦ Yk ω ^ 2) q.1 +
              (Yk q.1 ^ 2) * (EN.indicator (fun _ ↦ (1 : ℝ)) q.2) +
              EN.indicator (fun z ↦ z k ^ 2) q.2 +
              (EY'.indicator (fun _ ↦ (1 : ℝ)) q.1) * (q.2 k ^ 2)) := fun q ↦ by
          by_cases hq : q ∈ EX'
          · rw [Set.indicator_of_mem hq]
            have hsq_le : Xk q ^ 2 ≤ 2 * (Yk q.1 ^ 2 + q.2 k ^ 2) := by
              dsimp only [Xk]; nlinarith [sq_nonneg (Yk q.1 - q.2 k)]
            rcases hsub hq with ⟨hY_in, _⟩ | ⟨_, hN_in⟩
            · rw [Set.indicator_of_mem hY_in, Set.indicator_of_mem hY_in]
              have hnn1 : 0 ≤ Yk q.1 ^ 2 * EN.indicator (fun _ ↦ (1 : ℝ)) q.2 :=
                mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
              have hnn2 : 0 ≤ EN.indicator (fun z ↦ z k ^ 2) q.2 :=
                Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
              linarith
            · rw [Set.indicator_of_mem hN_in, Set.indicator_of_mem hN_in]
              have hnn1 : 0 ≤ EY'.indicator (fun ω ↦ Yk ω ^ 2) q.1 :=
                Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
              have hnn2 : 0 ≤ EY'.indicator (fun _ ↦ (1 : ℝ)) q.1 * q.2 k ^ 2 :=
                mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) (sq_nonneg _)
              linarith
          · rw [Set.indicator_of_notMem hq]
            have hnn1 : 0 ≤ EY'.indicator (fun ω ↦ Yk ω ^ 2) q.1 :=
              Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
            have hnn2 : 0 ≤ Yk q.1 ^ 2 * EN.indicator (fun _ ↦ (1 : ℝ)) q.2 :=
              mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
            have hnn3 : 0 ≤ EN.indicator (fun z ↦ z k ^ 2) q.2 :=
              Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
            have hnn4 : 0 ≤ EY'.indicator (fun _ ↦ (1 : ℝ)) q.1 * q.2 k ^ 2 :=
              mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) (sq_nonneg _)
            linarith
        have hint_t1_0 : Integrable (EY'.indicator (fun ω ↦ Yk ω ^ 2)) P :=
          hYk_sq_int.indicator hEY'_meas
        have hint_t1 : Integrable (fun q : Ω × (ℕ → ℝ) ↦ EY'.indicator (fun ω ↦ Yk ω ^ 2) q.1) P' :=
          memLp_one_iff_integrable.mp
            ((memLp_one_iff_integrable.mpr hint_t1_0).comp_measurePreserving
              (measurePreserving_fst (μ := P) (ν := μN)))
        have hint_t2 : Integrable (fun q : Ω × (ℕ → ℝ) ↦
            (Yk q.1 ^ 2) * (EN.indicator (fun _ ↦ (1 : ℝ)) q.2)) P' :=
          hYk_sq_int.mul_prod (μ := P) (ν := μN) ((integrable_const (1 : ℝ)).indicator hEN_meas)
        have hint_t3_0 : Integrable (EN.indicator (fun z : ℕ → ℝ ↦ z k ^ 2)) μN :=
          (hN_mem k).integrable_sq.indicator hEN_meas
        have hint_t3 : Integrable (fun q : Ω × (ℕ → ℝ) ↦ EN.indicator (fun z ↦ z k ^ 2) q.2) P' :=
          memLp_one_iff_integrable.mp
            ((memLp_one_iff_integrable.mpr hint_t3_0).comp_measurePreserving
              (measurePreserving_snd (μ := P) (ν := μN)))
        have hint_t4 : Integrable (fun q : Ω × (ℕ → ℝ) ↦
            (EY'.indicator (fun _ ↦ (1 : ℝ)) q.1) * (q.2 k ^ 2)) P' :=
          ((integrable_const (1 : ℝ)).indicator hEY'_meas).mul_prod (μ := P) (ν := μN)
            (hN_mem k).integrable_sq
        have h_int_le := integral_mono (hXk_sq_int.indicator hEX'_meas)
          (((hint_t1.add hint_t2).add hint_t3 |>.add hint_t4).const_mul 2) h_pt
        have h_sum12 : ∫ q,
            (EY'.indicator (fun ω ↦ Yk ω ^ 2) q.1 +
              Yk q.1 ^ 2 * EN.indicator (fun _ ↦ (1 : ℝ)) q.2) ∂P' =
            (∫ q, EY'.indicator (fun ω ↦ Yk ω ^ 2) q.1 ∂P') +
              ∫ q, Yk q.1 ^ 2 * EN.indicator (fun _ ↦ (1 : ℝ)) q.2 ∂P' :=
          integral_add hint_t1 hint_t2
        have h_sum123 : ∫ q,
            (EY'.indicator (fun ω ↦ Yk ω ^ 2) q.1 +
              Yk q.1 ^ 2 * EN.indicator (fun _ ↦ (1 : ℝ)) q.2 +
              EN.indicator (fun z ↦ z k ^ 2) q.2) ∂P' =
            (∫ q, (EY'.indicator (fun ω ↦ Yk ω ^ 2) q.1 +
              Yk q.1 ^ 2 * EN.indicator (fun _ ↦ (1 : ℝ)) q.2) ∂P') +
              ∫ q, EN.indicator (fun z ↦ z k ^ 2) q.2 ∂P' :=
          integral_add (hint_t1.add hint_t2) hint_t3
        have h_sum1234 : ∫ q,
            (EY'.indicator (fun ω ↦ Yk ω ^ 2) q.1 +
              Yk q.1 ^ 2 * EN.indicator (fun _ ↦ (1 : ℝ)) q.2 +
              EN.indicator (fun z ↦ z k ^ 2) q.2 +
              EY'.indicator (fun _ ↦ (1 : ℝ)) q.1 * q.2 k ^ 2) ∂P' =
            (∫ q, (EY'.indicator (fun ω ↦ Yk ω ^ 2) q.1 +
              Yk q.1 ^ 2 * EN.indicator (fun _ ↦ (1 : ℝ)) q.2 +
              EN.indicator (fun z ↦ z k ^ 2) q.2) ∂P') +
              ∫ q, EY'.indicator (fun _ ↦ (1 : ℝ)) q.1 * q.2 k ^ 2 ∂P' :=
          integral_add ((hint_t1.add hint_t2).add hint_t3) hint_t4
        simp only [Pi.add_apply] at h_int_le
        rw [integral_indicator hEX'_meas, integral_const_mul,
          h_sum1234, h_sum123, h_sum12] at h_int_le
        have h_v1 : ∫ q, EY'.indicator (fun ω ↦ Yk ω ^ 2) q.1 ∂P' =
            ∫ ω in EY', Yk ω ^ 2 ∂P := by
          rw [h_fst_int _ ((hYk_meas.pow_const 2).indicator hEY'_meas).aestronglyMeasurable,
            integral_indicator hEY'_meas]
        have h_v2 : ∫ q, (Yk q.1 ^ 2) * (EN.indicator (fun _ ↦ (1 : ℝ)) q.2) ∂P' =
            (∫ ω, Y k ω ^ 2 ∂P) * μN.real EN := by
          dsimp only [P']
          rw [integral_prod_mul (fun ω ↦ Yk ω ^ 2) (EN.indicator (fun _ ↦ (1 : ℝ))),
            integral_indicator hEN_meas, setIntegral_const, smul_eq_mul, mul_one]
          congr 1
          exact integral_congr_ae (hYYk.symm.mono fun ω hω ↦ by dsimp only; rw [hω])
        have h_v3 : ∫ q, EN.indicator (fun z ↦ z k ^ 2) q.2 ∂P' =
            ∫ z in EN, z k ^ 2 ∂μN := by
          rw [h_snd_int _
              (((measurable_pi_apply k).pow_const 2).indicator hEN_meas).aestronglyMeasurable,
            integral_indicator hEN_meas]
        have h_v4 : ∫ q, (EY'.indicator (fun _ ↦ (1 : ℝ)) q.1) * (q.2 k ^ 2) ∂P' =
            (∫ ω, Y k ω ^ 2 ∂P) * P.real EY' := by
          dsimp only [P']
          rw [integral_prod_mul (EY'.indicator (fun _ ↦ (1 : ℝ))) (fun z : ℕ → ℝ ↦ z k ^ 2),
            integral_indicator hEY'_meas, setIntegral_const, smul_eq_mul, mul_one, hN_sq k,
            mul_comm]
        rw [h_v1, h_v2, h_v3, h_v4, ← h_set_EX, ← h_set_EY, ← hP_EY] at h_int_le
        linarith
      have h_markov_Y (k : ℕ) (hk : k ∈ Finset.range n) :
          (∫ ω, Y k ω ^ 2 ∂P) * P.real {ω | ε' * a < |Y k ω|} ≤
            (ε')⁻¹ ^ 2 * ∫ ω in {ω | ε' * a < |Y k ω|}, Y k ω ^ 2 ∂P := by
        let Yk : Ω → ℝ := (hY_aem k).mk (Y k)
        have hYk_meas : Measurable Yk := (hY_aem k).measurable_mk
        have hYYk : Y k =ᵐ[P] Yk := (hY_aem k).ae_eq_mk
        let EY : Set Ω := {ω | ε' * a < |Y k ω|}
        let EY' : Set Ω := {ω | ε' * a < |Yk ω|}
        have hEY'_meas : MeasurableSet EY' := measurableSet_lt measurable_const hYk_meas.norm
        have hEY_ae : EY =ᵐ[P] EY' := by
          filter_upwards [hYYk] with ω hω; simp [EY, EY', hω]
        have h_set_EY : (∫ ω in EY, Y k ω ^ 2 ∂P) = ∫ ω in EY', Yk ω ^ 2 ∂P := by
          rw [Measure.restrict_congr_set hEY_ae]
          exact setIntegral_congr_ae hEY'_meas (hYYk.mono fun ω hω _ ↦ by rw [hω])
        have hP_EY : P.real EY = P.real EY' := by
          simp only [Measure.real, measure_congr hEY_ae]
        have hYk_sq_int : Integrable (fun ω ↦ Yk ω ^ 2) P :=
          (hmem k).integrable_sq.congr (hYYk.mono fun ω hω ↦ by dsimp only; rw [hω])
        have h_prob_le : (ε' * a) ^ 2 * P.real EY' ≤ ∫ ω in EY', Yk ω ^ 2 ∂P := by
          have h1 : ∫ ω in EY', (ε' * a) ^ 2 ∂P ≤ ∫ ω in EY', Yk ω ^ 2 ∂P := by
            refine setIntegral_mono_on (integrableOn_const (by simp))
              hYk_sq_int.integrableOn hEY'_meas fun ω hω ↦ ?_
            have hlt : ε' * a < |Yk ω| := hω
            have hsq : (ε' * a) ^ 2 ≤ |Yk ω| ^ 2 :=
              sq_le_sq.mpr (by rw [abs_of_pos (mul_pos hε' ha_pos), abs_abs]; exact hlt.le)
            rwa [sq_abs] at hsq
          rwa [setIntegral_const, smul_eq_mul, mul_comm] at h1
        have hσ_le : ∫ ω, Y k ω ^ 2 ∂P ≤ a ^ 2 := by
          rw [← ha_sq]
          exact Finset.single_le_sum (fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg (Y i ω)) hk
        have hε'a_pos : 0 < ε' * a := mul_pos hε' ha_pos
        have h_div : P.real EY' ≤ (∫ ω in EY', Yk ω ^ 2 ∂P) / (ε' * a) ^ 2 :=
          (le_div_iff₀' (sq_pos_of_pos hε'a_pos)).mpr h_prob_le
        rw [hP_EY, h_set_EY]
        calc (∫ ω, Y k ω ^ 2 ∂P) * P.real EY'
            ≤ a ^ 2 * ((∫ ω in EY', Yk ω ^ 2 ∂P) / (ε' * a) ^ 2) :=
              mul_le_mul hσ_le h_div ENNReal.toReal_nonneg (sq_nonneg a)
          _ = (ε')⁻¹ ^ 2 * ∫ ω in EY', Yk ω ^ 2 ∂P := by
              field_simp [hε'.ne', ha_pos.ne']
      have h_markov_N (k : ℕ) (hk : k ∈ Finset.range n) :
          (∫ ω, Y k ω ^ 2 ∂P) * μN.real {z : ℕ → ℝ | ε' * a < |z k|} ≤
            ((ε')⁻¹ ^ 2 * r n) * ∫ ω, Y k ω ^ 2 ∂P := by
        let EN : Set (ℕ → ℝ) := {z : ℕ → ℝ | ε' * a < |z k|}
        have hEN_meas : MeasurableSet EN :=
          measurableSet_lt measurable_const (measurable_pi_apply k).norm
        have h_prob_le : (ε' * a) ^ 2 * μN.real EN ≤ ∫ ω, Y k ω ^ 2 ∂P := by
          have h1 : ∫ z in EN, (ε' * a) ^ 2 ∂μN ≤ ∫ z in EN, z k ^ 2 ∂μN := by
            refine setIntegral_mono_on (integrableOn_const (by simp))
              (hN_mem k).integrable_sq.integrableOn hEN_meas fun z hz ↦ ?_
            have hlt : ε' * a < |z k| := hz
            have hsq : (ε' * a) ^ 2 ≤ |z k| ^ 2 :=
              sq_le_sq.mpr (by rw [abs_of_pos (mul_pos hε' ha_pos), abs_abs]; exact hlt.le)
            rwa [sq_abs] at hsq
          rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
          calc (ε' * a) ^ 2 * μN.real EN
              ≤ ∫ z in EN, z k ^ 2 ∂μN := h1
            _ ≤ ∫ z, z k ^ 2 ∂μN :=
              setIntegral_le_integral (hN_mem k).integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _)
            _ = ∫ ω, Y k ω ^ 2 ∂P := hN_sq k
        have hratio_le : (∫ ω, Y k ω ^ 2 ∂P) / a ^ 2 ≤ r n :=
          (Finset.le_fold_max (b := 0) (f := fun i ↦ (∫ ω, Y i ω ^ 2 ∂P) / a ^ 2)
            (s := Finset.range n) (c := (∫ ω, Y k ω ^ 2 ∂P) / a ^ 2)).mpr (Or.inr ⟨k, hk, le_rfl⟩)
        have hε'a_pos : 0 < ε' * a := mul_pos hε' ha_pos
        have h_div : μN.real EN ≤ (∫ ω, Y k ω ^ 2 ∂P) / (ε' * a) ^ 2 :=
          (le_div_iff₀' (sq_pos_of_pos hε'a_pos)).mpr h_prob_le
        calc (∫ ω, Y k ω ^ 2 ∂P) * μN.real EN
            ≤ (∫ ω, Y k ω ^ 2 ∂P) * ((∫ ω, Y k ω ^ 2 ∂P) / (ε' * a) ^ 2) :=
              mul_le_mul_of_nonneg_left h_div (hpos k).le
          _ = (ε')⁻¹ ^ 2 * ((∫ ω, Y k ω ^ 2 ∂P) / a ^ 2) * ∫ ω, Y k ω ^ 2 ∂P := by
              field_simp [hε'.ne', ha_pos.ne']
          _ ≤ ((ε')⁻¹ ^ 2 * r n) * ∫ ω, Y k ω ^ 2 ∂P :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hratio_le (sq_nonneg _)) (hpos k).le
      have h_gauss_tail_N (k : ℕ) (hk : k ∈ Finset.range n) :
          ∫ z in {z : ℕ → ℝ | ε' * a < |z k|}, z k ^ 2 ∂μN ≤
            (∫ ω, Y k ω ^ 2 ∂P) *
              ∫ u in {u : ℝ | ε' / √(r n) < |u|}, u ^ 2 ∂gaussianReal 0 1 := by
        let σ : ℝ := √(∫ ω, Y k ω ^ 2 ∂P)
        have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (hpos k)
        have hσ_sq : σ ^ 2 = ∫ ω, Y k ω ^ 2 ∂P := Real.sq_sqrt (hpos k).le
        have hscale : gaussianReal 0 (α2 k) = (gaussianReal 0 1).map (fun u : ℝ ↦ σ * u) := by
          rw [gaussianReal_map_const_mul (c := σ) (μ := 0) (v := 1)]
          congr 1
          · simp
          · apply NNReal.eq; rw [mul_one]; exact hσ_sq.symm
        let EN : Set (ℕ → ℝ) := {z : ℕ → ℝ | ε' * a < |z k|}
        let EU : Set ℝ := {u : ℝ | ε' * a < |σ * u|}
        have hEN_meas : MeasurableSet EN :=
          measurableSet_lt measurable_const (measurable_pi_apply k).norm
        have hEU_meas : MeasurableSet EU :=
          measurableSet_lt measurable_const ((measurable_const_mul σ).norm)
        have h_set_int : ∫ z in EN, z k ^ 2 ∂μN =
            ∫ u in EU, (σ * u) ^ 2 ∂gaussianReal 0 1 := by
          rw [← integral_indicator hEN_meas, ← integral_indicator hEU_meas]
          let EX_R : Set ℝ := {x : ℝ | ε' * a < |x|}
          have hEX_R_meas : MeasurableSet EX_R := measurableSet_lt measurable_const measurable_norm
          have h_ind_eq : EN.indicator (fun z : ℕ → ℝ ↦ z k ^ 2) =
              fun z : ℕ → ℝ ↦ EX_R.indicator (fun y : ℝ ↦ y ^ 2) (z k) := by
            ext z; simp [EN, EX_R, Set.indicator_apply]
          have h_map1 : ∫ x : ℝ, EX_R.indicator (fun y : ℝ ↦ y ^ 2) x ∂
                Measure.map (fun z : ℕ → ℝ ↦ z k) μN =
              ∫ z : ℕ → ℝ, EX_R.indicator (fun y : ℝ ↦ y ^ 2) (z k) ∂μN :=
            integral_map (measurable_pi_apply k).aemeasurable
              ((stronglyMeasurable_id.pow 2).indicator hEX_R_meas).aestronglyMeasurable
          have h_map2 : ∫ x : ℝ, EX_R.indicator (fun y : ℝ ↦ y ^ 2) x ∂
                Measure.map (fun u : ℝ ↦ σ * u) (gaussianReal 0 1) =
              ∫ u : ℝ, EX_R.indicator (fun y : ℝ ↦ y ^ 2) (σ * u) ∂gaussianReal 0 1 :=
            integral_map (measurable_const_mul σ).aemeasurable
              ((stronglyMeasurable_id.pow 2).indicator hEX_R_meas).aestronglyMeasurable
          rw [h_ind_eq, ← h_map1, (hN_law k).map_eq, hscale, h_map2]
          refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
          simp [EU, EX_R, Set.indicator_apply]
        have hEU_sub : EU ⊆ {u : ℝ | ε' / √(r n) < |u|} := by
          intro u hu
          simp only [EU, Set.mem_ofPred_eq, abs_mul, abs_of_pos hσ_pos] at hu
          have hratio_le : (∫ ω, Y k ω ^ 2 ∂P) / a ^ 2 ≤ r n :=
            (Finset.le_fold_max (b := 0) (f := fun i ↦ (∫ ω, Y i ω ^ 2 ∂P) / a ^ 2)
              (s := Finset.range n) (c := (∫ ω, Y k ω ^ 2 ∂P) / a ^ 2)).mpr (Or.inr ⟨k, hk, le_rfl⟩)
          have hσ_le_r : σ ≤ √(r n) * a := by
            rw [← Real.sqrt_sq ha_pos.le, ← Real.sqrt_mul (hr_nn n)]
            refine Real.sqrt_le_sqrt ?_
            exact (div_le_iff₀ (sq_pos_of_pos ha_pos)).mp hratio_le
          have hr_pos : 0 < √(r n) := by
            by_contra h0
            have h0' : √(r n) = 0 := le_antisymm (not_lt.mp h0) (Real.sqrt_nonneg _)
            rw [h0', zero_mul] at hσ_le_r
            linarith
          have hu_pos : 0 < |u| := by
            by_contra h0
            have h0' : |u| = 0 := le_antisymm (not_lt.mp h0) (abs_nonneg _)
            rw [h0', mul_zero] at hu
            linarith [mul_pos hε' ha_pos]
          have h1 : ε' * a < (√(r n) * a) * |u| :=
            lt_of_lt_of_le hu (mul_le_mul_of_nonneg_right hσ_le_r (abs_nonneg _))
          rw [Set.mem_ofPred_eq, div_lt_iff₀ hr_pos]
          nlinarith
        rw [h_set_int]
        have h_pull : ∫ u in EU, (σ * u) ^ 2 ∂gaussianReal 0 1 =
            (∫ ω, Y k ω ^ 2 ∂P) * ∫ u in EU, u ^ 2 ∂gaussianReal 0 1 := by
          have h_eq : (fun u : ℝ ↦ (σ * u) ^ 2) = fun u ↦ (∫ ω, Y k ω ^ 2 ∂P) * u ^ 2 := by
            ext u; rw [mul_pow, hσ_sq]
          rw [h_eq, integral_const_mul]
        rw [h_pull]
        refine mul_le_mul_of_nonneg_left ?_ (hpos k).le
        exact setIntegral_mono_set
          ((memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq.integrableOn)
          (ae_of_all _ fun _ ↦ sq_nonneg _)
          (Eventually.of_forall hEU_sub)
      have h_sum_all : ∑ k ∈ Finset.range n,
          ∫ q in {q | ε * partialNormStd P' X n < |X k q|}, X k q ^ 2 ∂P' ≤
          2 * (1 + (ε')⁻¹ ^ 2) *
            (∑ k ∈ Finset.range n, ∫ ω in {ω | ε' * a < |Y k ω|}, Y k ω ^ 2 ∂P) +
          2 * ((ε')⁻¹ ^ 2 * r n) * a ^ 2 +
          2 * (∫ u in {u : ℝ | ε' / √(r n) < |u|}, u ^ 2 ∂gaussianReal 0 1) * a ^ 2 := by
        have h_term_sum (k : ℕ) (hk : k ∈ Finset.range n) :
            ∫ q in {q | ε * partialNormStd P' X n < |X k q|}, X k q ^ 2 ∂P' ≤
              2 * (1 + (ε')⁻¹ ^ 2) * (∫ ω in {ω | ε' * a < |Y k ω|}, Y k ω ^ 2 ∂P) +
              2 * ((ε')⁻¹ ^ 2 * r n) * (∫ ω, Y k ω ^ 2 ∂P) +
              2 * (∫ u in {u : ℝ | ε' / √(r n) < |u|}, u ^ 2 ∂gaussianReal 0 1) *
                (∫ ω, Y k ω ^ 2 ∂P) := by
          have h1 := h_each k hk
          have h2 := h_markov_Y k hk
          have h3 := h_markov_N k hk
          have h4 := h_gauss_tail_N k hk
          linarith
        calc ∑ k ∈ Finset.range n,
              ∫ q in {q | ε * partialNormStd P' X n < |X k q|}, X k q ^ 2 ∂P'
            ≤ ∑ k ∈ Finset.range n,
                (2 * (1 + (ε')⁻¹ ^ 2) * (∫ ω in {ω | ε' * a < |Y k ω|}, Y k ω ^ 2 ∂P) +
                  2 * ((ε')⁻¹ ^ 2 * r n) * (∫ ω, Y k ω ^ 2 ∂P) +
                  2 * (∫ u in {u : ℝ | ε' / √(r n) < |u|}, u ^ 2 ∂gaussianReal 0 1) *
                    (∫ ω, Y k ω ^ 2 ∂P)) :=
              Finset.sum_le_sum h_term_sum
          _ = 2 * (1 + (ε')⁻¹ ^ 2) *
                (∑ k ∈ Finset.range n, ∫ ω in {ω | ε' * a < |Y k ω|}, Y k ω ^ 2 ∂P) +
              2 * ((ε')⁻¹ ^ 2 * r n) * (∑ k ∈ Finset.range n, ∫ ω, Y k ω ^ 2 ∂P) +
              2 * (∫ u in {u : ℝ | ε' / √(r n) < |u|}, u ^ 2 ∂gaussianReal 0 1) *
                (∑ k ∈ Finset.range n, ∫ ω, Y k ω ^ 2 ∂P) := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          _ = _ := by rw [ha_sq]
      rw [hbX_sq n]
      have ha_ne : a ≠ 0 := ha_pos.ne'
      calc (2 * a ^ 2)⁻¹ *
            ∑ k ∈ Finset.range n,
              ∫ q in {q | ε * partialNormStd P' X n < |X k q|}, X k q ^ 2 ∂P'
          ≤ (2 * a ^ 2)⁻¹ *
              (2 * (1 + (ε')⁻¹ ^ 2) *
                (∑ k ∈ Finset.range n, ∫ ω in {ω | ε' * a < |Y k ω|}, Y k ω ^ 2 ∂P) +
              2 * ((ε')⁻¹ ^ 2 * r n) * a ^ 2 +
              2 * (∫ u in {u : ℝ | ε' / √(r n) < |u|}, u ^ 2 ∂gaussianReal 0 1) * a ^ 2) :=
            mul_le_mul_of_nonneg_left h_sum_all (by positivity)
        _ = (1 + (ε')⁻¹ ^ 2) *
              ((a ^ 2)⁻¹ *
                ∑ k ∈ Finset.range n, ∫ ω in {ω | ε' * a < |Y k ω|}, Y k ω ^ 2 ∂P) +
            (ε')⁻¹ ^ 2 * r n +
            ∫ u in {u : ℝ | ε' / √(r n) < |u|}, u ^ 2 ∂gaussianReal 0 1 := by
            field_simp [ha_ne]
    have h_lim1 : Tendsto (fun n ↦ (1 + (ε')⁻¹ ^ 2) *
        ((partialNormStd P Y n ^ 2)⁻¹ *
          ∑ k ∈ Finset.range n,
            ∫ ω in {ω | ε' * partialNormStd P Y n < |Y k ω|}, Y k ω ^ 2 ∂P))
        atTop (𝓝 0) := by
      have h1 := (h_lind ε' hε').const_mul (1 + (ε')⁻¹ ^ 2)
      rwa [mul_zero] at h1
    have h_lim2 : Tendsto (fun n ↦ (ε')⁻¹ ^ 2 * r n) atTop (𝓝 0) := by
      have h2 := hfeller_Y.const_mul ((ε')⁻¹ ^ 2)
      rwa [mul_zero] at h2
    have h_sqrt_r : Tendsto (fun n ↦ √(r n)) atTop (𝓝 0) := by
      have h3 : Tendsto (fun n ↦ √(r n)) atTop (𝓝 √0) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp hfeller_Y
      rwa [Real.sqrt_zero] at h3
    have h_div_tendsto : Tendsto (fun n ↦ ε' / √(r n)) atTop atTop := by
      have h_inv : Tendsto (fun n ↦ (√(r n))⁻¹) atTop atTop := by
        refine tendsto_inv_nhdsGT_zero.comp
          (tendsto_nhdsWithin_iff.mpr ⟨h_sqrt_r, ?_⟩)
        filter_upwards [eventually_ge_atTop 1] with n hn
        have ha_pos : 0 < partialNormStd P Y n := partialNormStd_pos P Y hn (fun i _ ↦ hpos i)
        have hratio_pos : 0 < (∫ ω, Y 0 ω ^ 2 ∂P) / partialNormStd P Y n ^ 2 :=
          div_pos (hpos 0) (sq_pos_of_pos ha_pos)
        have hle : (∫ ω, Y 0 ω ^ 2 ∂P) / partialNormStd P Y n ^ 2 ≤ r n :=
          (Finset.le_fold_max (b := 0)
            (f := fun i ↦ (∫ ω, Y i ω ^ 2 ∂P) / partialNormStd P Y n ^ 2)
            (s := Finset.range n)
            (c := (∫ ω, Y 0 ω ^ 2 ∂P) / partialNormStd P Y n ^ 2)).mpr
            (Or.inr ⟨0, Finset.mem_range.mpr hn, le_rfl⟩)
        exact Real.sqrt_pos.mpr (lt_of_lt_of_le hratio_pos hle)
      simpa [div_eq_mul_inv] using h_inv.const_mul_atTop hε'
    have h_lim3 : Tendsto (fun n ↦
        ∫ z in {z : ℝ | ε' / √(r n) < |z|}, z ^ 2 ∂gaussianReal 0 1) atTop (𝓝 0) :=
      gaussian_tail_sq_tendsto_zero h_div_tendsto
    have h_sum_lim : Tendsto (fun n ↦
        (1 + (ε')⁻¹ ^ 2) *
          ((partialNormStd P Y n ^ 2)⁻¹ *
            ∑ k ∈ Finset.range n,
              ∫ ω in {ω | ε' * partialNormStd P Y n < |Y k ω|}, Y k ω ^ 2 ∂P) +
        (ε')⁻¹ ^ 2 * r n +
        ∫ z in {z : ℝ | ε' / √(r n) < |z|}, z ^ 2 ∂gaussianReal 0 1) atTop (𝓝 0) := by
      simpa using (h_lim1.add h_lim2).add h_lim3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_sum_lim
      (Eventually.of_forall fun n ↦ mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _))
      h_dom_bound
  have hX_ac (k : ℕ) : InformationTheory.IsLocallyAC (p k) :=
    InformationTheory.isLocallyAC_gaussianConvPDF (P.map (Y k)) (α2 k)
  have hX_nn (k : ℕ) (x : ℝ) : 0 ≤ p k x :=
    InformationTheory.gaussianConvPDF_nonneg (P.map (Y k)) (α2 k) x
  have hX_mass (k : ℕ) : ∫ x, p k x = 1 :=
    InformationTheory.integral_gaussianConvPDF_eq_one (P.map (Y k)) (hα2_ne k)
  have hX_J_int (k : ℕ) : Integrable (fun x ↦ (deriv (p k) x) ^ 2 / p k x) volume :=
    InformationTheory.integrable_sq_deriv_div_gaussianConvPDF (P.map (Y k)) (hα2_ne k)
  have hX_J_bdd : BddAbove (Set.range fun k ↦ fisherInfoIndex (P'.map (X k))) :=
    ⟨2, by rintro _ ⟨k, rfl⟩; exact hJ_le_two k⟩
  have h_tv_X : Tendsto (fun n ↦
      totalVariationDist (P'.map (partialNormSum P' X n)) (gaussianReal 0 1)) atTop (𝓝 0) :=
    ((lindeberg_iff_tendsto_totalVariationDist_and_feller hX_indep hX_mem hX_mean hX_pos
      hX_map hX_ac hX_nn hX_mass hX_J_int hX_J_bdd).mp hX_lind).1
  have hZ_law : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have h_tv_X' : Tendsto (fun n ↦
      tvDist (P'.map (partialNormSum P' X n)) (gaussianReal 0 1)) atTop (𝓝 0) := by
    simpa [totalVariationDist_eq] using h_tv_X.const_mul 2
  have h_dist_X : TendstoInDistribution (partialNormSum P' X) atTop id (fun _ ↦ P')
      (gaussianReal 0 1) :=
    MeasureTheory.tendstoInDistribution_of_tendsto_tvDist
      (fun n ↦ aemeasurable_partialNormSum (fun i _ ↦ (hX_mem i).aestronglyMeasurable.aemeasurable))
      hZ_law h_tv_X'
  refine MeasureTheory.TendstoInDistribution.of_tendsto_charFun
    (fun n ↦ aemeasurable_partialNormSum (fun i _ ↦ hY_aem i))
    aemeasurable_id fun t ↦ ?_
  rw [Measure.map_id]
  have hchar_X : Tendsto (fun n ↦ charFun (P'.map (partialNormSum P' X n)) (t * √2))
      atTop (𝓝 (charFun (gaussianReal 0 1) (t * √2))) := by
    simpa [Measure.map_id] using h_dist_X.tendsto_charFun (t * √2)
  have hchar_factor : ∀ᶠ n in atTop,
      charFun (P.map (partialNormSum P Y n)) t =
        Complex.exp ((t : ℂ) ^ 2 / 2) * charFun (P'.map (partialNormSum P' X n)) (t * √2) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    let a : ℝ := partialNormStd P Y n
    have ha_pos : 0 < a := partialNormStd_pos P Y hn (fun i _ ↦ hpos i)
    have ha_ne : a ≠ 0 := ha_pos.ne'
    have hsqrt2_ne : (√2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have h_char_map_div (μ : Measure ℝ) [IsProbabilityMeasure μ] (c s : ℝ) :
        charFun (μ.map (fun y : ℝ ↦ y / c)) s = charFun μ (s / c) := by
      rw [charFun_apply_real, charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      congr 2
      simp only [div_eq_mul_inv]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1; ring
    have hX_char : charFun (P'.map (partialNormSum P' X n)) (t * √2) =
        charFun (P'.map (fun q ↦ ∑ k ∈ Finset.range n, X k q)) (t / a) := by
      have h_eq : partialNormSum P' X n =
          (fun y : ℝ ↦ y / partialNormStd P' X n) ∘ (fun q ↦ ∑ k ∈ Finset.range n, X k q) := by
        ext q; rw [partialNormSum_eq]; rfl
      rw [h_eq, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop)
        (Finset.aemeasurable_fun_sum _ fun k _ ↦ (hX_mem k).aestronglyMeasurable.aemeasurable)]
      have h1 := h_char_map_div
        (P'.map (fun q ↦ ∑ k ∈ Finset.range n, X k q)) (partialNormStd P' X n) (t * √2)
      have hratio : (t * √2) / partialNormStd P' X n = t / a := by
        rw [hbX_eq n]; dsimp only [a]; field_simp [ha_ne, hsqrt2_ne]
      rwa [hratio] at h1
    have hY_char : charFun (P.map (partialNormSum P Y n)) t =
        charFun (P.map (fun ω ↦ ∑ k ∈ Finset.range n, Y k ω)) (t / a) := by
      have h_eq : partialNormSum P Y n =
          (fun y : ℝ ↦ y / a) ∘ (fun ω ↦ ∑ k ∈ Finset.range n, Y k ω) := by
        ext ω; rw [partialNormSum_eq]; rfl
      rw [h_eq, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop)
        (Finset.aemeasurable_fun_sum _ fun k _ ↦ hY_aem k)]
      exact h_char_map_div (P.map (fun ω ↦ ∑ k ∈ Finset.range n, Y k ω)) a t
    have hprod_X : charFun (P'.map (fun q ↦ ∑ k ∈ Finset.range n, X k q)) (t / a) =
        ∏ k ∈ Finset.range n, charFun (P'.map (X k)) (t / a) := by
      simpa [Finset.prod_apply] using congr_fun
        ((hX_indep.precomp Subtype.val_injective).charFun_map_fun_finsetSum_eq_prod
          fun k _ ↦ (hX_mem k).aestronglyMeasurable.aemeasurable) (t / a)
    have hprod_Y : charFun (P.map (fun ω ↦ ∑ k ∈ Finset.range n, Y k ω)) (t / a) =
        ∏ k ∈ Finset.range n, charFun (P.map (Y k)) (t / a) := by
      simpa [Finset.prod_apply] using congr_fun
        ((hindep.precomp Subtype.val_injective).charFun_map_fun_finsetSum_eq_prod
          fun k _ ↦ hY_aem k) (t / a)
    have hterm_conv (k : ℕ) :
        charFun (P'.map (X k)) (t / a) =
          charFun (P.map (Y k)) (t / a) *
            Complex.exp (-((α2 k : ℝ) : ℂ) * ((t / a : ℝ) : ℂ) ^ 2 / 2) := by
      rw [hX_map_conv k, charFun_conv, charFun_gaussianReal]
      congr 1
      simp [neg_div]
    rw [hX_char, hprod_X, hY_char, hprod_Y]
    simp_rw [hterm_conv, Finset.prod_mul_distrib, ← Complex.exp_sum]
    have hsum_exp : ∑ k ∈ Finset.range n,
          (-((α2 k : ℝ) : ℂ) * ((t / a : ℝ) : ℂ) ^ 2 / 2) =
        -((t : ℂ) ^ 2 / 2) := by
      have ha_sq : ∑ k ∈ Finset.range n, (α2 k : ℝ) = a ^ 2 := (partialNormStd_sq P Y n).symm
      have ha_sq_c : ∑ k ∈ Finset.range n, ((α2 k : ℝ) : ℂ) = (a : ℂ) ^ 2 := by
        exact_mod_cast ha_sq
      calc ∑ k ∈ Finset.range n, (-((α2 k : ℝ) : ℂ) * ((t / a : ℝ) : ℂ) ^ 2 / 2)
          = (∑ k ∈ Finset.range n, ((α2 k : ℝ) : ℂ)) * (-(((t / a : ℝ) : ℂ) ^ 2 / 2)) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              ring
        _ = (a : ℂ) ^ 2 * (-(((t / a : ℝ) : ℂ) ^ 2 / 2)) := by rw [ha_sq_c]
        _ = -((t : ℂ) ^ 2 / 2) := by
              push_cast
              have ha_c_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_ne
              field_simp [ha_c_ne]
    rw [hsum_exp, mul_left_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  have h_lim_prod : Tendsto (fun n ↦
      Complex.exp ((t : ℂ) ^ 2 / 2) * charFun (P'.map (partialNormSum P' X n)) (t * √2))
      atTop (𝓝 (Complex.exp ((t : ℂ) ^ 2 / 2) * charFun (gaussianReal 0 1) (t * √2))) :=
    hchar_X.const_mul _
  have h_target : Complex.exp ((t : ℂ) ^ 2 / 2) * charFun (gaussianReal 0 1) (t * √2) =
      charFun (gaussianReal 0 1) t := by
    rw [charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]
    congr 1
    push_cast
    have hsq2 : (√2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    calc (t : ℂ) ^ 2 / 2 + ((t : ℂ) * (√2 : ℂ) * (0 : ℂ) * Complex.I -
          (1 : ℝ≥0) * ((t : ℂ) * (√2 : ℂ)) ^ 2 / 2)
        = (t : ℂ) ^ 2 / 2 - (t : ℂ) ^ 2 * (√2 : ℂ) ^ 2 / 2 := by simp; ring
      _ = (t : ℂ) ^ 2 / 2 - (t : ℂ) ^ 2 * 2 / 2 := by rw [hsq2]
      _ = (t : ℂ) * (0 : ℂ) * Complex.I - (1 : ℝ≥0) * (t : ℂ) ^ 2 / 2 := by simp; ring
  rw [h_target] at h_lim_prod
  exact h_lim_prod.congr' (hchar_factor.mono fun _ h ↦ h.symm)

end Papers.arxiv_2511_02391
