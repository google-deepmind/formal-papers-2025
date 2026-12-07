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

public import Papers.arxiv_2511_02391.ClassicalCLT
public import Papers.arxiv_2511_02391.LindebergEquivalence

import PaperLib.InformationTheory.FisherInformation.StamInequality
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Main Theorems, Joint Non-Vacuity Witness, and `n ≥ 2` Domain Sharpness (`arXiv:2511.02391v2`)

Formalization of Corollaries 1.1 (`LindebergEquivalence`) and 1.2 (`ClassicalCLT`) from *Total
variation bounds in the Lindeberg central limit theorem* (`arXiv:2511.02391v2` by N. T. Dung and
H. T. P. Thao), establishing an explicit joint non-vacuity witness on Gaussian-smoothed Rademacher
random variables and denominator-nonvanishing domain-singularity theorems at `n = 1` vs. `2 ≤ n`
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_02391.lindeberg_iff_tendsto_totalVariationDist_and_feller` (re-exported)
- `Papers.arxiv_2511_02391.lindeberg_clt_of_totalVariationBound` (re-exported)
- `Papers.arxiv_2511_02391.exists_nonvacuous_totalVariationBound_witness`
- `Papers.arxiv_2511_02391.theorem1_1_domain_singularity`
- `Papers.arxiv_2511_02391.lemma2_2_domain_singularity`
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_02391

/-! ### Product-Space Independence Helper and Joint Non-Vacuity Witness -/

section NonVacuityWitness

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
    have hS_split : S = S₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        S₂.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext u; cases u <;> simp [S₁, S₂]
    have hdisj : Disjoint (S₁.map ⟨Sum.inl, Sum.inl_injective⟩)
        (S₂.map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]; intro u hu1 hu2
      rcases Finset.mem_map.mp hu1 with ⟨i, _, rfl⟩
      rcases Finset.mem_map.mp hu2 with ⟨j, _, h⟩
      cases h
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
        P' (Zall (Sum.inl i) ⁻¹' sets (Sum.inl i)) = P (Y' i ⁻¹' sets (Sum.inl i)) := by
      intro i hi
      have hm : MeasurableSet (Y' i ⁻¹' sets (Sum.inl i)) :=
        hY'_meas i (hsets (Sum.inl i) (Finset.mem_preimage.mp hi))
      exact measurePreserving_fst.measure_preimage hm.nullMeasurableSet
    have hP2 : ∀ j ∈ S₂,
        P' (Zall (Sum.inr j) ⁻¹' sets (Sum.inr j)) =
          μN ((fun z : ℕ → ℝ ↦ z j) ⁻¹' sets (Sum.inr j)) := by
      intro j hj
      have hm : MeasurableSet ((fun z : ℕ → ℝ ↦ z j) ⁻¹' sets (Sum.inr j)) :=
        measurable_pi_apply j (hsets (Sum.inr j) (Finset.mem_preimage.mp hj))
      exact measurePreserving_snd.measure_preimage hm.nullMeasurableSet
    rw [hinter_eq, Measure.prod_prod,
      hindepY'.measure_inter_preimage_eq_mul S₁ (fun i hi ↦
        hsets (Sum.inl i) (Finset.mem_preimage.mp hi)),
      hindepN.measure_inter_preimage_eq_mul S₂ (fun j hj ↦
        hsets (Sum.inr j) (Finset.mem_preimage.mp hj)),
      hS_split, Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map,
      Finset.prod_congr rfl fun i hi ↦ (hP1 i hi).symm,
      Finset.prod_congr rfl fun j hj ↦ (hP2 j hj).symm]
    rfl
  let B : ℕ → Set (ℕ ⊕ ℕ) := fun k ↦ {Sum.inl k, Sum.inr k}
  have hB_disj : Pairwise (Function.onFun Disjoint B) := fun i j hij ↦ by
    dsimp only [Function.onFun, B]
    simp [hij.symm]
  have hX'_meas (k : ℕ) :
      Measurable[TauCeti.Probability.blockSigma Zall (B k)]
        (fun q : Ω × (ℕ → ℝ) ↦ Y' k q.1 + q.2 k) := by
    have h1 : Measurable[TauCeti.Probability.blockSigma Zall {Sum.inl k, Sum.inr k}]
        (Zall (Sum.inl k)) :=
      TauCeti.Probability.measurable_blockSigma_of_mem (by simp)
    have h2 : Measurable[TauCeti.Probability.blockSigma Zall {Sum.inl k, Sum.inr k}]
        (Zall (Sum.inr k)) :=
      TauCeti.Probability.measurable_blockSigma_of_mem (by simp)
    have h_eq : (fun q : Ω × (ℕ → ℝ) ↦ Y' k q.1 + q.2 k) =
        Zall (Sum.inl k) + Zall (Sum.inr k) := by
      ext q; rfl
    rw [h_eq]
    exact h1.add h2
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
        @Measurable.of_eval _ _ _
          (TauCeti.Probability.blockSigma Zall (⋃ i ∈ s, B i)) _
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
      have hind_pair :
          IndepFun (fun q : Ω × (ℕ → ℝ) ↦ Y' k q.1 + q.2 k)
            (fun q (i : s) ↦ Y' i.1 q.1 + q.2 i.1) P' :=
        TauCeti.Probability.indepFun_of_measurable_blockSigma hZ_sub
          (fun u _ ↦ hZall_meas u) hdisj_union (hX'_meas k) h_rest_meas
      have hpi_eq : (fun q (i : s) ↦ Y' i.1 q.1 + q.2 i.1) ⁻¹'
          (Set.pi Set.univ fun i : s ↦ sets i.1) =
          ⋂ i ∈ s, (fun q : Ω × (ℕ → ℝ) ↦ Y' i q.1 + q.2 i) ⁻¹' sets i := by
        ext q; simp
      rw [Finset.set_biInter_insert, Finset.prod_insert hk_notin, ← hpi_eq,
        hind_pair.measure_inter_preimage_eq_mul (sets k) (Set.pi Set.univ fun i : s ↦ sets i.1)
          (hsets k (Finset.mem_insert_self k s))
          (MeasurableSet.univ_pi fun i ↦ hsets i.1 (Finset.mem_insert_of_mem i.2)),
        hpi_eq, ih fun i hi ↦ hsets i (Finset.mem_insert_of_mem hi)]
  refine hX'_indep.congr fun k ↦ ?_
  have hae : (fun q : Ω × (ℕ → ℝ) ↦ Y' k q.1) =ᵐ[P'] fun q ↦ Y k q.1 :=
    measurePreserving_fst.quasiMeasurePreserving.ae_eq_comp (hYY' k).symm
  filter_upwards [hae] with q hq
  simp [hq]

private noncomputable def smoothedRademacherMeasure : Measure ((ℕ → ℝ) × (ℕ → ℝ)) :=
  (Measure.infinitePi (fun _ ↦ TauCeti.Probability.rademacherMeasure)).prod
    (Measure.infinitePi (fun _ ↦ gaussianReal 0 1))

private instance : IsProbabilityMeasure smoothedRademacherMeasure := by
  dsimp only [smoothedRademacherMeasure]
  infer_instance

private noncomputable def smoothedRademacherVar (k : ℕ) (q : (ℕ → ℝ) × (ℕ → ℝ)) : ℝ :=
  q.1 k + q.2 k

private noncomputable def smoothedRademacherDensity (_ : ℕ) (x : ℝ) : ℝ :=
  InformationTheory.gaussianConvPDF TauCeti.Probability.rademacherMeasure 1 x

private lemma smoothedRademacher_facts :
    let P := smoothedRademacherMeasure
    let X := smoothedRademacherVar
    let p := smoothedRademacherDensity
    iIndepFun X P ∧
    (∀ i, MemLp (X i) 2 P) ∧
    (∀ i, ∫ ω, X i ω ∂P = 0) ∧
    (∀ i, ∫ ω, X i ω ^ 2 ∂P = 2) ∧
    (∀ i, 0 < ∫ ω, X i ω ^ 2 ∂P) ∧
    (∀ i, P.map (X i) = TauCeti.Probability.rademacherMeasure ∗ gaussianReal 0 1) ∧
    (∀ i, P.map (X i) = volume.withDensity fun x ↦ ENNReal.ofReal (p i x)) ∧
    (∀ i, InformationTheory.IsLocallyAC (p i)) ∧
    (∀ i x, 0 ≤ p i x) ∧
    (∀ i, Set.OrdConnected {x : ℝ | 0 < p i x}) ∧
    (∀ i, ∫ x, p i x = 1) ∧
    (∀ i, Integrable (fun x ↦ (deriv (p i) x) ^ 2 / p i x) volume) ∧
    (∀ i, 0 < fisherInfoIndex (P.map (X i))) ∧
    (∀ i, fisherInfoIndex (P.map (X i)) ≤ 2) ∧
    BddAbove (Set.range fun k ↦ fisherInfoIndex (P.map (X k))) := by
  let μR : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ ↦ TauCeti.Probability.rademacherMeasure)
  let μN : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ ↦ gaussianReal 0 1)
  let P : Measure ((ℕ → ℝ) × (ℕ → ℝ)) := μR.prod μN
  let X : ℕ → (ℕ → ℝ) × (ℕ → ℝ) → ℝ := smoothedRademacherVar
  let p : ℕ → ℝ → ℝ := smoothedRademacherDensity
  have hR_law (k : ℕ) : HasLaw (fun z : ℕ → ℝ ↦ z k) TauCeti.Probability.rademacherMeasure μR :=
    ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval _ k⟩
  have hN_law (k : ℕ) : HasLaw (fun z : ℕ → ℝ ↦ z k) (gaussianReal 0 1) μN :=
    ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval _ k⟩
  have hR_mem (k : ℕ) : MemLp (fun z : ℕ → ℝ ↦ z k) 2 μR :=
    (hR_law k).memLp <| (memLp_two_iff_integrable_sq (by fun_prop)).mpr
      (TauCeti.Probability.integrable_rademacherMeasure _)
  have hN_mem (k : ℕ) : MemLp (fun z : ℕ → ℝ ↦ z k) 2 μN :=
    (hN_law k).memLp (memLp_id_gaussianReal' 2 (by norm_num))
  have hR_mean (k : ℕ) : ∫ z : ℕ → ℝ, z k ∂μR = 0 := by
    rw [(hR_law k).integral_eq, TauCeti.Probability.integral_id_rademacherMeasure]
  have hN_mean (k : ℕ) : ∫ z : ℕ → ℝ, z k ∂μN = 0 := by
    rw [(hN_law k).integral_eq, integral_id_gaussianReal]
  have hproj_meas : ∀ j : ℕ, Measurable (fun z : ℕ → ℝ ↦ z j) :=
    fun j ↦ measurable_pi_apply j
  have hmap1 (k : ℕ) :
      P.map (fun q : (ℕ → ℝ) × (ℕ → ℝ) ↦ q.1 k) = TauCeti.Probability.rademacherMeasure := by
    have hcomp : P.map (fun q : (ℕ → ℝ) × (ℕ → ℝ) ↦ q.1 k) = (P.map Prod.fst).map (fun z ↦ z k) :=
      (Measure.map_map (hproj_meas k) measurable_fst).symm
    rw [hcomp, (measurePreserving_fst (μ := μR) (ν := μN)).map_eq, (hR_law k).map_eq]
  have hmap2 (k : ℕ) : P.map (fun q : (ℕ → ℝ) × (ℕ → ℝ) ↦ q.2 k) = gaussianReal 0 1 := by
    have hcomp : P.map (fun q : (ℕ → ℝ) × (ℕ → ℝ) ↦ q.2 k) = (P.map Prod.snd).map (fun z ↦ z k) :=
      (Measure.map_map (hproj_meas k) measurable_snd).symm
    rw [hcomp, (measurePreserving_snd (μ := μR) (ν := μN)).map_eq, (hN_law k).map_eq]
  have hX_mem (k : ℕ) : MemLp (X k) 2 P :=
    ((hR_mem k).comp_measurePreserving measurePreserving_fst).add
      ((hN_mem k).comp_measurePreserving measurePreserving_snd)
  have hX_mean (k : ℕ) : ∫ q, X k q ∂P = 0 := by
    have h1_int : ∫ q : (ℕ → ℝ) × (ℕ → ℝ), q.1 k ∂P = 0 := by
      have h_eq : ∫ q : (ℕ → ℝ) × (ℕ → ℝ), q.1 k ∂P =
          ∫ x : ℝ, x ∂P.map (fun q : (ℕ → ℝ) × (ℕ → ℝ) ↦ q.1 k) :=
        (integral_map ((hproj_meas k).comp measurable_fst).aemeasurable
          aestronglyMeasurable_id).symm
      rw [h_eq, hmap1 k, TauCeti.Probability.integral_id_rademacherMeasure]
    have h2_int : ∫ q : (ℕ → ℝ) × (ℕ → ℝ), q.2 k ∂P = 0 := by
      have h_eq : ∫ q : (ℕ → ℝ) × (ℕ → ℝ), q.2 k ∂P =
          ∫ x : ℝ, x ∂P.map (fun q : (ℕ → ℝ) × (ℕ → ℝ) ↦ q.2 k) :=
        (integral_map ((hproj_meas k).comp measurable_snd).aemeasurable
          aestronglyMeasurable_id).symm
      rw [h_eq, hmap2 k, integral_id_gaussianReal]
    have h1_int_m : Integrable (fun q : (ℕ → ℝ) × (ℕ → ℝ) ↦ q.1 k) P :=
      (hR_mem k).comp_measurePreserving measurePreserving_fst |>.integrable one_le_two
    have h2_int_m : Integrable (fun q : (ℕ → ℝ) × (ℕ → ℝ) ↦ q.2 k) P :=
      (hN_mem k).comp_measurePreserving measurePreserving_snd |>.integrable one_le_two
    have hsum_fn : X k = fun q : (ℕ → ℝ) × (ℕ → ℝ) ↦ q.1 k + q.2 k := rfl
    rw [hsum_fn, integral_add h1_int_m h2_int_m, h1_int, h2_int, add_zero]
  have hX_sq (k : ℕ) : ∫ q, X k q ^ 2 ∂P = 2 := by
    have h1 : MemLp (fun q : (ℕ → ℝ) × (ℕ → ℝ) ↦ q.1 k) 2 P :=
      (hR_mem k).comp_measurePreserving measurePreserving_fst
    have h2 : MemLp (fun q : (ℕ → ℝ) × (ℕ → ℝ) ↦ q.2 k) 2 P :=
      (hN_mem k).comp_measurePreserving measurePreserving_snd
    have h1_sq : ∫ q : (ℕ → ℝ) × (ℕ → ℝ), q.1 k ^ 2 ∂P = 1 := by
      have h_eq : ∫ q : (ℕ → ℝ) × (ℕ → ℝ), q.1 k ^ 2 ∂P =
          ∫ x : ℝ, x ^ 2 ∂P.map (fun q : (ℕ → ℝ) × (ℕ → ℝ) ↦ q.1 k) :=
        (integral_map ((hproj_meas k).comp measurable_fst).aemeasurable
          (continuous_pow 2).aestronglyMeasurable).symm
      rw [h_eq, hmap1 k, TauCeti.Probability.integral_pow_rademacherMeasure 2,
        ite_eq_left even_two]
    have h2_sq : ∫ q : (ℕ → ℝ) × (ℕ → ℝ), q.2 k ^ 2 ∂P = 1 := by
      have h_eq : ∫ q : (ℕ → ℝ) × (ℕ → ℝ), q.2 k ^ 2 ∂P =
          ∫ x : ℝ, x ^ 2 ∂P.map (fun q : (ℕ → ℝ) × (ℕ → ℝ) ↦ q.2 k) :=
        (integral_map ((hproj_meas k).comp measurable_snd).aemeasurable
          (continuous_pow 2).aestronglyMeasurable).symm
      rw [h_eq, hmap2 k, TauCeti.Probability.integral_sq_gaussianReal 0 1]
      simp
    have hexp : (fun q : (ℕ → ℝ) × (ℕ → ℝ) ↦ (q.1 k + q.2 k) ^ 2) =
        fun q ↦ q.1 k ^ 2 + 2 * (q.1 k * q.2 k) + q.2 k ^ 2 := by ext q; ring
    have hcross_int : Integrable (fun q : (ℕ → ℝ) × (ℕ → ℝ) ↦ q.1 k * q.2 k) P :=
      ((hR_mem k).integrable one_le_two).mul_prod ((hN_mem k).integrable one_le_two)
    have hcross : ∫ q : (ℕ → ℝ) × (ℕ → ℝ), q.1 k * q.2 k ∂P = 0 := by
      dsimp only [P]
      rw [integral_prod_mul (fun z : ℕ → ℝ ↦ z k) (fun z : ℕ → ℝ ↦ z k), hR_mean k, zero_mul]
    have hint1 : Integrable (fun q : (ℕ → ℝ) × (ℕ → ℝ) ↦ q.1 k ^ 2) P := h1.integrable_sq
    have hint2 : Integrable (fun q : (ℕ → ℝ) × (ℕ → ℝ) ↦ 2 * (q.1 k * q.2 k)) P :=
      hcross_int.const_mul 2
    have hint12 : Integrable (fun q : (ℕ → ℝ) × (ℕ → ℝ) ↦ q.1 k ^ 2 + 2 * (q.1 k * q.2 k)) P :=
      hint1.add hint2
    have hsum_sq : (fun q : (ℕ → ℝ) × (ℕ → ℝ) ↦ X k q ^ 2) =
        fun q ↦ (q.1 k + q.2 k) ^ 2 := rfl
    rw [hsum_sq, hexp, integral_add hint12 h2.integrable_sq, integral_add hint1 hint2,
      integral_const_mul, hcross, h1_sq, h2_sq]
    norm_num
  have hX_pos (k : ℕ) : 0 < ∫ q, X k q ^ 2 ∂P := by rw [hX_sq k]; norm_num
  have hX_indep : iIndepFun X P :=
    iIndepFun_fst_add_snd_infinitePi (TauCeti.Probability.iIndepFun_eval_infinitePi _)
      (fun k ↦ (hproj_meas k).aemeasurable) _
  have hX_map_conv (k : ℕ) :
      P.map (X k) = TauCeti.Probability.rademacherMeasure ∗ gaussianReal 0 1 := by
    have hind12 : IndepFun (fun q : (ℕ → ℝ) × (ℕ → ℝ) ↦ q.1 k)
        (fun q : (ℕ → ℝ) × (ℕ → ℝ) ↦ q.2 k) P := by
      rw [indepFun_iff_measure_inter_preimage_eq_mul]
      intro s t hs ht
      have hinter : ((fun q : (ℕ → ℝ) × (ℕ → ℝ) ↦ q.1 k) ⁻¹' s) ∩
          ((fun q : (ℕ → ℝ) × (ℕ → ℝ) ↦ q.2 k) ⁻¹' t) =
          ((fun z : ℕ → ℝ ↦ z k) ⁻¹' s) ×ˢ ((fun z : ℕ → ℝ ↦ z k) ⁻¹' t) := by ext q; simp
      have h_meas_fst : Measurable (fun q : (ℕ → ℝ) × (ℕ → ℝ) ↦ q.1 k) :=
        (hproj_meas k).comp measurable_fst
      have h_meas_snd : Measurable (fun q : (ℕ → ℝ) × (ℕ → ℝ) ↦ q.2 k) :=
        (hproj_meas k).comp measurable_snd
      have h_s : μR ((fun z : ℕ → ℝ ↦ z k) ⁻¹' s) =
          P ((fun q : (ℕ → ℝ) × (ℕ → ℝ) ↦ q.1 k) ⁻¹' s) := by
        rw [← Measure.map_apply (hproj_meas k) hs, (hR_law k).map_eq, ← hmap1 k,
          Measure.map_apply h_meas_fst hs]
      have h_t : μN ((fun z : ℕ → ℝ ↦ z k) ⁻¹' t) =
          P ((fun q : (ℕ → ℝ) × (ℕ → ℝ) ↦ q.2 k) ⁻¹' t) := by
        rw [← Measure.map_apply (hproj_meas k) ht, (hN_law k).map_eq, ← hmap2 k,
          Measure.map_apply h_meas_snd ht]
      calc P (((fun q : (ℕ → ℝ) × (ℕ → ℝ) ↦ q.1 k) ⁻¹' s) ∩
            ((fun q : (ℕ → ℝ) × (ℕ → ℝ) ↦ q.2 k) ⁻¹' t))
          = P (((fun z : ℕ → ℝ ↦ z k) ⁻¹' s) ×ˢ ((fun z : ℕ → ℝ ↦ z k) ⁻¹' t)) := by rw [hinter]
        _ = μR ((fun z : ℕ → ℝ ↦ z k) ⁻¹' s) * μN ((fun z : ℕ → ℝ ↦ z k) ⁻¹' t) := by
            dsimp only [P]; exact Measure.prod_prod _ _
        _ = P ((fun q : (ℕ → ℝ) × (ℕ → ℝ) ↦ q.1 k) ⁻¹' s) *
              P ((fun q : (ℕ → ℝ) × (ℕ → ℝ) ↦ q.2 k) ⁻¹' t) := by rw [h_s, h_t]
    have h_eq : X k = ((fun q : (ℕ → ℝ) × (ℕ → ℝ) ↦ q.1 k) + fun q ↦ q.2 k) := by ext q; rfl
    rw [h_eq, IndepFun.map_add_eq_map_conv_map
      (f := fun q : (ℕ → ℝ) × (ℕ → ℝ) ↦ q.1 k) (g := fun q : (ℕ → ℝ) × (ℕ → ℝ) ↦ q.2 k)
      ((hproj_meas k).comp measurable_fst) ((hproj_meas k).comp measurable_snd) hind12,
      hmap1 k, hmap2 k]
  have hX_map (k : ℕ) : P.map (X k) = volume.withDensity fun x ↦ ENNReal.ofReal (p k x) := by
    rw [hX_map_conv k,
      InformationTheory.conv_gaussianReal_eq_withDensity _ (one_ne_zero : (1 : ℝ≥0) ≠ 0)]
    rfl
  have hJ_le_two (k : ℕ) : fisherInfoIndex (P.map (X k)) ≤ 2 := by
    have hvar : ProbabilityTheory.variance id (P.map (X k)) = 2 := by
      rw [ProbabilityTheory.variance_map aemeasurable_id
          (hX_mem k).aestronglyMeasurable.aemeasurable, Function.id_comp,
        ProbabilityTheory.variance_eq_sub (hX_mem k), hX_mean k]
      simp [hX_sq k]
    have hI_le : InformationTheory.locationFisherInfo (P.map (X k)) ≤ ((1 : ℝ≥0∞))⁻¹ := by
      rw [hX_map_conv k]
      exact InformationTheory.locationFisherInfo_conv_gaussianReal_le _ 1
    have hI_toReal : (InformationTheory.locationFisherInfo (P.map (X k))).toReal ≤ 1 := by
      have h1 := ENNReal.toReal_mono (by simp) hI_le
      simpa using h1
    rw [fisherInfoIndex_eq, hvar]
    linarith
  have hJ_pos (k : ℕ) : 0 < fisherInfoIndex (P.map (X k)) := by
    have hvar : ProbabilityTheory.variance id (P.map (X k)) = 2 := by
      rw [ProbabilityTheory.variance_map aemeasurable_id
          (hX_mem k).aestronglyMeasurable.aemeasurable, Function.id_comp,
        ProbabilityTheory.variance_eq_sub (hX_mem k), hX_mean k]
      simp [hX_sq k]
    have hscore : ∃ s, InformationTheory.HasLocationScore (P.map (X k)) s := by
      rw [hX_map_conv k]
      exact ⟨_, InformationTheory.hasLocationScore_gaussianSmoothedScore
        TauCeti.Probability.rademacherMeasure (one_ne_zero : (1 : ℝ≥0) ≠ 0)⟩
    rcases hscore with ⟨s, hs⟩
    have hmem_id : MemLp id 2 (P.map (X k)) :=
      (memLp_map_measure_iff aestronglyMeasurable_id
        (hX_mem k).aestronglyMeasurable.aemeasurable).mpr (hX_mem k)
    have hcr := hs.one_le_locationFisherInfo_mul_variance hmem_id
    rw [fisherInfoIndex_eq, mul_comm]
    linarith
  refine ⟨hX_indep, hX_mem, hX_mean, hX_sq, hX_pos, hX_map_conv, hX_map,
    fun _ ↦ InformationTheory.isLocallyAC_gaussianConvPDF _ 1,
    fun _ x ↦ InformationTheory.gaussianConvPDF_nonneg _ 1 x,
    fun i ↦ by
      have huniv : {x : ℝ | 0 < p i x} = Set.univ := by
        ext x
        simp only [p, smoothedRademacherDensity, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact InformationTheory.gaussianConvPDF_pos _ (one_ne_zero : (1 : ℝ≥0) ≠ 0) x
      rw [huniv]
      exact Set.ordConnected_univ,
    fun _ ↦ InformationTheory.integral_gaussianConvPDF_eq_one _ (one_ne_zero : (1 : ℝ≥0) ≠ 0),
    fun _ ↦
      InformationTheory.integrable_sq_deriv_div_gaussianConvPDF _ (one_ne_zero : (1 : ℝ≥0) ≠ 0),
    hJ_pos, hJ_le_two, ⟨2, by rintro _ ⟨k, rfl⟩; exact hJ_le_two k⟩⟩

/-- **Joint non-vacuity witness**: there exists a probability space `(Ω, P)` and an i.i.d.
sequence `X : ℕ → Ω → ℝ` of Gaussian-smoothed Rademacher random variables (`X_k = R_k + N_k`,
`R_k ~ Rademacher`, `N_k ~ N(0, 1)`) satisfying every hypothesis of Step 1
(`totalVariationDist_partialNormSum_le_of_ordConnected`), Theorem 1.1
(`totalVariationDist_partialNormSum_le`), and Corollary 1.1
(`lindeberg_iff_tendsto_totalVariationDist_and_feller`) jointly, with strictly positive upper bound
in Theorem 1.1 at `n = 2`. -/
theorem exists_nonvacuous_totalVariationBound_witness :
    ∃ (Ω : Type) (_mΩ : MeasurableSpace Ω) (P : Measure Ω) (_hP : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ) (p : ℕ → ℝ → ℝ),
      iIndepFun X P ∧
      (∀ i, MemLp (X i) 2 P) ∧
      (∀ i, ∫ ω, X i ω ∂P = 0) ∧
      (∀ i, 0 < ∫ ω, X i ω ^ 2 ∂P) ∧
      (∀ i, P.map (X i) = volume.withDensity fun x ↦ ENNReal.ofReal (p i x)) ∧
      (∀ i, InformationTheory.IsLocallyAC (p i)) ∧
      (∀ i x, 0 ≤ p i x) ∧
      (∀ i, Set.OrdConnected {x : ℝ | 0 < p i x}) ∧
      (∀ i, ∫ x, p i x = 1) ∧
      (∀ i, Integrable (fun x ↦ (deriv (p i) x) ^ 2 / p i x) volume) ∧
      BddAbove (Set.range fun k ↦ fisherInfoIndex (P.map (X k))) ∧
      (let b : ℝ := partialNormStd P X 2
       let maxJ : ℝ := (Finset.range 2).fold max 0 (fun k ↦ fisherInfoIndex (P.map (X k)))
       let maxRatio : ℝ :=
         (Finset.range 2).fold max 0 (fun k ↦ (∫ ω, X k ω ^ 2 ∂P) / b ^ 2)
       0 < √((8 * Real.pi * maxJ) / (1 - maxRatio)) *
         ((∑ k ∈ Finset.range 2, ∫ ω, |X k ω| ^ 2 * min b |X k ω| ∂P) / b ^ 3)) := by
  let P := smoothedRademacherMeasure
  let X := smoothedRademacherVar
  let p := smoothedRademacherDensity
  rcases smoothedRademacher_facts with
    ⟨hX_indep, hX_mem, hX_mean, hX_sq, hX_pos, _, hX_map, hp_ac, hp_nn, hp_conn, hp_mass,
      hJ_int, hJ_pos, _, hJ_bdd⟩
  refine ⟨(ℕ → ℝ) × (ℕ → ℝ), inferInstance, P, inferInstance, X, p,
    hX_indep, hX_mem, hX_mean, hX_pos, hX_map, hp_ac, hp_nn, hp_conn, hp_mass, hJ_int,
    hJ_bdd, ?_⟩
  dsimp only
  have hb2 : partialNormStd P X 2 = 2 := by
    rw [partialNormStd_eq, Finset.sum_range_succ, Finset.sum_range_one, hX_sq 0, hX_sq 1,
      show (2 : ℝ) + 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hmaxJ_pos : 0 < (Finset.range 2).fold max 0 (fun k ↦ fisherInfoIndex (P.map (X k))) := by
    have hle : fisherInfoIndex (P.map (X 0)) ≤
        (Finset.range 2).fold max 0 (fun k ↦ fisherInfoIndex (P.map (X k))) :=
      (Finset.le_fold_max (b := 0) (f := fun k ↦ fisherInfoIndex (P.map (X k)))
        (s := Finset.range 2) (c := fisherInfoIndex (P.map (X 0)))).mpr
        (Or.inr ⟨0, by decide, le_rfl⟩)
    exact lt_of_lt_of_le (hJ_pos 0) hle
  have hmaxRatio_eq : (Finset.range 2).fold max 0
      (fun k ↦ (∫ ω, X k ω ^ 2 ∂P) / partialNormStd P X 2 ^ 2) = 1 / 2 := by
    rw [hb2, show Finset.range 2 = insert 1 (Finset.range 1) by decide,
      Finset.fold_insert (by simp), Finset.range_one,
      Finset.fold_singleton, hX_sq 0, hX_sq 1]
    norm_num
  rw [hmaxRatio_eq, hb2]
  have hmom_pos : 0 < ∫ ω, |X 0 ω| ^ 2 * min (2 : ℝ) |X 0 ω| ∂P := by
    have hint_nn : 0 ≤ ∫ ω, |X 0 ω| ^ 2 * min (2 : ℝ) |X 0 ω| ∂P :=
      integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (le_min (by norm_num) (abs_nonneg _))
    by_contra h0
    have heq0 : ∫ ω, |X 0 ω| ^ 2 * min (2 : ℝ) |X 0 ω| ∂P = 0 :=
      le_antisymm (not_lt.mp h0) hint_nn
    have hint_m : Integrable (fun ω ↦ |X 0 ω| ^ 2 * min (2 : ℝ) |X 0 ω|) P := by
      refine (hX_mem 0).integrable_sq.const_mul 2 |>.mono'
        (((hX_mem 0).aestronglyMeasurable.norm.pow 2).mul
          (Continuous.comp_aestronglyMeasurable₂ continuous_min
            aestronglyMeasurable_const (hX_mem 0).aestronglyMeasurable.norm))
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (le_min (by norm_num) (abs_nonneg _))),
        sq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    have hae0 := (integral_eq_zero_iff_of_nonneg
      (fun _ ↦ mul_nonneg (sq_nonneg _) (le_min (by norm_num) (abs_nonneg _))) hint_m).mp heq0
    have hX0_ae : ∀ᵐ ω ∂P, X 0 ω = 0 := by
      filter_upwards [hae0] with ω hω
      rcases mul_eq_zero.mp hω with hsq0 | hmin0
      · exact abs_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      · have h2 : (2 : ℝ) ≠ 0 := by norm_num
        rcases min_eq_iff.mp hmin0 with ⟨habs0, _⟩ | ⟨habs0, _⟩
        · exact False.elim (h2 habs0)
        · exact abs_eq_zero.mp habs0
    have h0_int : ∫ ω : (ℕ → ℝ) × (ℕ → ℝ), (0 : ℝ) ∂P = 0 := integral_zero _ _
    have hsq0 : ∫ ω, X 0 ω ^ 2 ∂P = 0 :=
      (integral_congr_ae (hX0_ae.mono fun ω hω ↦ by simp [hω])).trans h0_int
    linarith [hX_sq 0]
  have hsum_pos : 0 < ∑ k ∈ Finset.range 2,
      ∫ ω, |X k ω| ^ 2 * min (2 : ℝ) |X k ω| ∂P := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have h1_nn : 0 ≤ ∫ ω, |X 1 ω| ^ 2 * min (2 : ℝ) |X 1 ω| ∂P :=
      integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (le_min (by norm_num) (abs_nonneg _))
    linarith
  have hsqrt_pos : 0 < √((8 * Real.pi *
      (Finset.range 2).fold max 0 (fun k ↦ fisherInfoIndex (P.map (X k)))) / (1 - 1 / 2)) :=
    Real.sqrt_pos.mpr (by positivity)
  exact mul_pos hsqrt_pos (div_pos hsum_pos (by norm_num))

/-- **Domain-singularity and sharpness (`n = 1` vs. `2 ≤ n`, Theorem 1.1, `EntTV.tex:104-106`)**:
for every measure space `(Ω, P)` and sequence `X` satisfying the `L²`, positive-variance, and
finite location Fisher information hypotheses of Theorem 1.1, at `n = 1` the denominator
`1 - max_{k < 1} (σ_k² / b_1²)` vanishes while the numerator `8π max_{k < 1} J(X_k)` is strictly
positive, whereas for every `n ≥ 2` the denominator `1 - max_{k < n} (σ_k² / b_n²)` is strictly
positive. -/
theorem theorem1_1_domain_singularity
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ}
    (hmem : ∀ i, MemLp (X i) 2 P)
    (hpos : ∀ i, 0 < ∫ ω, X i ω ^ 2 ∂P)
    (hJ_fin : ∀ i, InformationTheory.locationFisherInfo (P.map (X i)) ≠ ∞) :
    (let b₁ : ℝ := partialNormStd P X 1
     let maxJ₁ : ℝ := (Finset.range 1).fold max 0 (fun k ↦ fisherInfoIndex (P.map (X k)))
     let maxRatio₁ : ℝ :=
       (Finset.range 1).fold max 0 (fun k ↦ (∫ ω, X k ω ^ 2 ∂P) / b₁ ^ 2)
     1 - maxRatio₁ = 0 ∧ 0 < 8 * Real.pi * maxJ₁) ∧
    (∀ {n : ℕ}, 2 ≤ n →
      let b : ℝ := partialNormStd P X n
      let maxRatio : ℝ :=
        (Finset.range n).fold max 0 (fun k ↦ (∫ ω, X k ω ^ 2 ∂P) / b ^ 2)
      0 < 1 - maxRatio) := by
  refine ⟨?_, ?_⟩
  · dsimp only
    have hb₁_sq : partialNormStd P X 1 ^ 2 = ∫ ω, X 0 ω ^ 2 ∂P := by
      rw [partialNormStd_sq, Finset.sum_range_one]
    have hmaxRatio₁_eq : (Finset.range 1).fold max 0
        (fun k ↦ (∫ ω, X k ω ^ 2 ∂P) / partialNormStd P X 1 ^ 2) = 1 := by
      rw [Finset.range_one, Finset.fold_singleton, hb₁_sq, div_self (hpos 0).ne',
        max_eq_left zero_le_one]
    have hden0 : 1 - (Finset.range 1).fold max 0
        (fun k ↦ (∫ ω, X k ω ^ 2 ∂P) / partialNormStd P X 1 ^ 2) = 0 := by
      rw [hmaxRatio₁_eq, sub_self]
    have hmem_id : MemLp id 2 (P.map (X 0)) :=
      (memLp_map_measure_iff aestronglyMeasurable_id
        (hmem 0).aestronglyMeasurable.aemeasurable).mpr (hmem 0)
    have hJ0_pos : 0 < fisherInfoIndex (P.map (X 0)) :=
      fisherInfoIndex_pos (hJ_fin 0) hmem_id
    have hmaxJ₁_pos : 0 < (Finset.range 1).fold max 0
        (fun k ↦ fisherInfoIndex (P.map (X k))) := by
      rw [Finset.range_one, Finset.fold_singleton]
      exact lt_max_of_lt_left hJ0_pos
    exact ⟨hden0, by positivity⟩
  · intro n hn
    dsimp only
    have hb_pos : 0 < partialNormStd P X n :=
      partialNormStd_pos P X (by omega) (fun i _ ↦ hpos i)
    have hlt : ∀ k ∈ Finset.range n,
        (∫ ω, X k ω ^ 2 ∂P) / partialNormStd P X n ^ 2 < 1 := fun k hk ↦ by
      rw [div_lt_one (sq_pos_of_pos hb_pos)]
      have hdecomp := partialNormStd_sq_eq_leaveOneOutStd_sq_add P X (Finset.mem_range.mp hk)
      have hb_kn_pos := leaveOneOutStd_pos P X hn (Finset.mem_range.mp hk) (fun i _ ↦ hpos i)
      nlinarith [sq_pos_of_pos hb_kn_pos]
    have h_ind (S : Finset ℕ)
        (hS : ∀ k ∈ S, (∫ ω, X k ω ^ 2 ∂P) / partialNormStd P X n ^ 2 < 1) :
        S.fold max 0 (fun k ↦ (∫ ω, X k ω ^ 2 ∂P) / partialNormStd P X n ^ 2) < 1 := by
      induction S using Finset.induction with
      | empty => simp
      | insert a s _ ih =>
        rw [Finset.fold_insert_idem]
        exact max_lt (hS a (Finset.mem_insert_self a s))
          (ih fun k hk ↦ hS k (Finset.mem_insert_of_mem hk))
    exact sub_pos.mpr (h_ind (Finset.range n) hlt)

/-- **Domain-singularity and sharpness (`n = 1` vs. `2 ≤ n`, Lemma 2.2, `EntTV.tex:142-150`)**:
for every measure space `(Ω, P)` and sequence `X` with positive second moments, at `n = 1` and
`k = 0` the leave-one-out standard deviation `leaveOneOutStd P X 1 0` vanishes, whereas for all
`2 ≤ n` and `k < n` the leave-one-out standard deviation `leaveOneOutStd P X n k` is strictly
positive. -/
theorem lemma2_2_domain_singularity
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hpos : ∀ i, 0 < ∫ ω, X i ω ^ 2 ∂P) :
    leaveOneOutStd P X 1 0 = 0 ∧
    ∀ {n k : ℕ}, 2 ≤ n → k < n → 0 < leaveOneOutStd P X n k := by
  refine ⟨?_, fun {n k} hn hk ↦ leaveOneOutStd_pos P X hn hk (fun i _ ↦ hpos i)⟩
  rw [leaveOneOutStd_eq, partialNormStd_sq, Finset.sum_range_one, sub_self, Real.sqrt_zero]

end NonVacuityWitness

end Papers.arxiv_2511_02391
