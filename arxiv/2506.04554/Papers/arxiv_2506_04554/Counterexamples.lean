module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Huang, Zelda B. Zabinsky, "Non-linear
   Multi-objective Optimization with Probabilistic Branch and Bound", arXiv:2506.04554 (v1),
   https://arxiv.org/abs/2506.04554. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Sequential.TwoStageNormal
public import Papers.arxiv_2506_04554.Defs
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Independence.InfinitePi

/-!
# Genuine-Carrier Counterexamples for Unamended Statement Boundaries

Genuine-carrier counterexamples on `MixedSpace n₁ n₂` satisfying all standing compactness,
positive-measure, slice-continuity, uniform-sampling, and noise assumptions of `arXiv:2506.04554v1`,
demonstrating the necessity of each explicit boundary hypothesis in the repaired statements.

## Main declarations

- `Papers.arxiv_2506_04554.counterexample_remark1_zero_quantile`: on `[0, 1] ⊆ MixedSpace 1 0`,
  when the Pareto set has uniform measure at least `δ`, `qualityQuantile 1 0 S f δ = 0` so no
  strictly positive `ε > 0` satisfies `√(m * ε ^ 2) = qualityQuantile 1 0 S f δ`.
- `Papers.arxiv_2506_04554.counterexample_theorem1_nonMonotone_frontierDist`: on a 20-point
  domain in `MixedSpace 0 1` with `m = 2`, `B = 2`, `K = 1`, when `highQualitySet` is not
  downward-closed under Pareto dominance, exact `detSampleSize` uniform subregion sampling retains
  `highQualitySet` with probability `9 / 25 < 1 - α`.
- `Papers.arxiv_2506_04554.counterexample_theorem2_zeroGap_twoStage`: on `{0, 1} ⊆
  MixedSpace 0 1` with `m = 1`, `B = 2`, `K = 1` under `IsCommonVarNormalNoise`, for any fixed
  `r₀ ≥ 2`, `Δ > 0`, and `h > 0`, a sufficiently small positive objective gap `0 < η` yields
  retention probability strictly below `(1 - α) * (1 - m * α)` under
  `ProbabilityTheory.twoStageSampleMean`.
- `Papers.arxiv_2506_04554.counterexample_theorem3_unseparated_pareto`: on `{0, 1} ⊆
  MixedSpace 0 1` with constant objective `f ≡ 0` violating objective separation on
  `closure (S \ σ₁)`, all single-observation noise and shrinking-ball schedules hold while `σ₁` is
  pruned infinitely often with probability `1`.

## Source correspondence

Anchored to `MCDA-articleMOPBnB_FINAL.tex` (`arXiv:2506.04554v1`):

- Remark 1 (lines 610--614): `counterexample_remark1_zero_quantile`.
- Theorem 1 (lines 645--651): `counterexample_theorem1_nonMonotone_frontierDist`.
- Theorem 2 (lines 700--706): `counterexample_theorem2_zeroGap_twoStage`.
- Theorem 3 (lines 826--831; Appendix lines 1309--1394):
  `counterexample_theorem3_unseparated_pareto`.

## Formalization Notes

Documents four statement discrepancies recorded in `README.md#formalization-notes` for
`arXiv:2506.04554v1` (positivity of `qualityQuantile` in Remark 1, dominance-closure of
`highQualitySet` for `m ≥ 2` in Theorem 1, indifference-zone calibration in Theorem 2, and
strict objective separation outside `σ` in Theorem 3; the Theorem 4 quantiles counterexample
lives in `Papers/arxiv_2506_04554/CounterexamplesAsymptotic.lean`).
-/

public section

namespace Papers.arxiv_2506_04554

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal

/-! ### Private `MixedSpace` and probability helpers -/

private noncomputable def realPt (u : ℝ) : MixedSpace 1 0 :=
  WithLp.toLp 2 (WithLp.toLp 2 (fun _ : Fin 1 ↦ u), 0)

@[simp]
private lemma realPt_fst (u : ℝ) : (realPt u).fst 0 = u := rfl

private lemma realPt_eta (p : MixedSpace 1 0) : realPt (p.fst 0) = p := by
  apply WithLp.ofLp_injective 2; ext1 <;> apply WithLp.ofLp_injective 2 <;> ext i
  · fin_cases i; rfl
  · exact Fin.elim0 i

private lemma dist_mixed10 (p q : MixedSpace 1 0) : dist p q = |p.fst 0 - q.fst 0| := by
  have hsnd : (p - q).snd = 0 := by apply WithLp.ofLp_injective 2; ext i; exact Fin.elim0 i
  rw [dist_eq_norm, WithLp.prod_norm_eq_add (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := rfl
  rw [h2, hsnd, norm_zero, Real.zero_rpow two_ne_zero, add_zero,
    ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel two_ne_zero, Real.rpow_one]
  change ‖p.fst - q.fst‖ = |p.fst 0 - q.fst 0|
  rw [← dist_eq_norm, EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.dist_eq, Real.sqrt_sq_eq_abs,
    abs_abs]

private lemma isometry_realPt : Isometry realPt :=
  Isometry.of_dist_eq fun u v ↦ by rw [dist_mixed10, realPt_fst, realPt_fst, Real.dist_eq]

private lemma isometry_mixed10_fst : Isometry (fun p : MixedSpace 1 0 ↦ p.fst 0) :=
  Isometry.of_dist_eq fun p q ↦ by rw [Real.dist_eq, dist_mixed10]

private lemma isCompact_mixed10_Icc (a b : ℝ) :
    IsCompact {p : MixedSpace 1 0 | p.fst 0 ∈ Set.Icc a b} := by
  have heq : {p : MixedSpace 1 0 | p.fst 0 ∈ Set.Icc a b} = realPt '' Set.Icc a b := by
    ext p; simp only [Set.mem_ofPred, Set.mem_image]
    exact ⟨fun hp ↦ ⟨p.fst 0, hp, realPt_eta p⟩, fun ⟨u, hu, hup⟩ ↦ hup ▸ hu⟩
  rw [heq]; exact isCompact_Icc.image isometry_realPt.continuous

private lemma mixedRefMeasure_10_set {A : Set ℝ} (hA : MeasurableSet A) :
    mixedRefMeasure 1 0 {p : MixedSpace 1 0 | p.fst 0 ∈ A} = volume A := by
  have heq : {p : MixedSpace 1 0 | p.fst 0 ∈ A} =
      {p | p.fst ∈ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ A} ∧ p.snd ∈ Set.univ} := by ext p; simp
  rw [heq, mixedRefMeasure_prod]
  have huniv : (Set.univ : Set (PiLp 2 (fun _ : Fin 0 ↦ ℤ))) = {0} := by
    ext z; simp only [Set.mem_univ, Set.mem_singleton_iff, true_iff]
    apply WithLp.ofLp_injective 2; ext i; exact Fin.elim0 i
  have hB_ms : MeasurableSet {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ A} :=
    hA.preimage ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).measurable
  have hpre : WithLp.toLp 2 ⁻¹' {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ A} =
      Set.univ.pi (fun _ : Fin 1 ↦ A) := by ext v; simp
  rw [huniv, Measure.count_singleton, mul_one,
    ← (PiLp.volume_preserving_toLp (Fin 1)).measure_preimage hB_ms.nullMeasurableSet,
    hpre, MeasureTheory.volume_pi_pi, Fin.prod_univ_one]

private def intPt (n : ℤ) : MixedSpace 0 1 :=
  WithLp.toLp 2 (0, WithLp.toLp 2 (fun _ : Fin 1 ↦ n))

@[simp]
private lemma intPt_snd (n : ℤ) : (intPt n).snd 0 = n := rfl

private lemma intPt_eta (p : MixedSpace 0 1) : intPt (p.snd 0) = p := by
  apply WithLp.ofLp_injective 2; ext1 <;> apply WithLp.ofLp_injective 2 <;> ext i
  · exact Fin.elim0 i
  · fin_cases i; rfl

private lemma dist_mixed01 (p q : MixedSpace 0 1) :
    dist p q = |(p.snd 0 : ℝ) - (q.snd 0 : ℝ)| := by
  have hfst : (p - q).fst = 0 := by apply WithLp.ofLp_injective 2; ext i; exact Fin.elim0 i
  rw [dist_eq_norm, WithLp.prod_norm_eq_add (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := rfl
  rw [h2, hfst, norm_zero, Real.zero_rpow two_ne_zero, zero_add,
    ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel two_ne_zero, Real.rpow_one]
  change ‖p.snd - q.snd‖ = |(p.snd 0 : ℝ) - (q.snd 0 : ℝ)|
  rw [← dist_eq_norm, PiLp.dist_eq_of_L2, Fin.sum_univ_one, Int.dist_eq, Real.sqrt_sq_eq_abs,
    abs_abs]

private lemma discreteTopology_mixed01 : DiscreteTopology (MixedSpace 0 1) :=
  (Isometry.of_dist_eq fun p q : MixedSpace 0 1 ↦ by
    rw [Int.dist_eq, dist_mixed01]).isEmbedding.discreteTopology

private lemma isContinuousOnMixedSlices_01 {m : ℕ} (S : Set (MixedSpace 0 1))
    (f : MixedSpace 0 1 → Fin m → ℝ) : IsContinuousOnMixedSlices S f := by
  rw [isContinuousOnMixedSlices_iff]; intro ℓ z
  have heq : (fun x : EuclideanSpace ℝ (Fin 0) ↦ f (WithLp.toLp 2 (x, z)) ℓ) =
      fun _ ↦ f (WithLp.toLp 2 (0, z)) ℓ := by
    ext x; congr 3; apply WithLp.ofLp_injective 2; ext i; exact Fin.elim0 i
  rw [heq]; exact continuousOn_const

private lemma isCompact_mixed01_finset (F : Finset ℤ) :
    IsCompact {p : MixedSpace 0 1 | p.snd 0 ∈ (F : Set ℤ)} := by
  have heq : {p : MixedSpace 0 1 | p.snd 0 ∈ (F : Set ℤ)} = intPt '' (F : Set ℤ) := by
    ext p; simp only [Set.mem_ofPred, Set.mem_image, Finset.mem_coe]
    exact ⟨fun hp ↦ ⟨p.snd 0, hp, intPt_eta p⟩, fun ⟨n, hn, hnp⟩ ↦ hnp ▸ hn⟩
  rw [heq]; exact (F.finite_toSet.image intPt).isCompact

private lemma mixedRefMeasure_01_finset (F : Finset ℤ) :
    mixedRefMeasure 0 1 {p : MixedSpace 0 1 | p.snd 0 ∈ (F : Set ℤ)} = F.card := by
  let emb : ℤ ↪ PiLp 2 (fun _ : Fin 1 ↦ ℤ) :=
    ⟨fun n ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ n), fun a b h ↦ by
      simpa using congrArg (fun z : PiLp 2 (fun _ : Fin 1 ↦ ℤ) ↦ z 0) h⟩
  have heq : {p : MixedSpace 0 1 | p.snd 0 ∈ (F : Set ℤ)} =
      {p | p.fst ∈ Set.univ ∧ p.snd ∈ ((F.map emb : Finset _) : Set _)} := by
    ext p; simp only [Set.mem_ofPred, Set.mem_univ, true_and, Finset.coe_map, Set.mem_image,
      Finset.mem_coe]
    exact ⟨fun hp ↦ ⟨p.snd 0, hp, by apply WithLp.ofLp_injective 2; ext i; fin_cases i; rfl⟩,
      fun ⟨n, hn, hnp⟩ ↦ by rw [← hnp]; exact hn⟩
  rw [heq, mixedRefMeasure_prod]
  have huniv0 : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ ↦ Set.univ) := by ext; simp
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 0))) Set.univ = 1 := by
    rw [← (PiLp.volume_preserving_toLp (Fin 0)).measure_preimage
      MeasurableSet.univ.nullMeasurableSet]
    change (volume : Measure (Fin 0 → ℝ)) Set.univ = 1
    rw [huniv0, MeasureTheory.volume_pi_pi]; simp
  rw [hvol, one_mul, Measure.count_apply_finset, Finset.card_map]

private lemma uniformOnSubregion_01_finset (F : Finset ℤ) (A : Set (MixedSpace 0 1))
    [DecidablePred (fun n : ℤ ↦ intPt n ∈ A)] :
    uniformOnSubregion 0 1 {p : MixedSpace 0 1 | p.snd 0 ∈ (F : Set ℤ)} A =
      (F.card : ℝ≥0∞)⁻¹ * ((F.filter fun n ↦ intPt n ∈ A).card : ℝ≥0∞) := by
  let : DiscreteTopology (MixedSpace 0 1) := discreteTopology_mixed01
  rw [uniformOnSubregion_apply 0 1 (isOpen_discrete _).measurableSet]
  have hinter : {p : MixedSpace 0 1 | p.snd 0 ∈ (F : Set ℤ)} ∩ A =
      {p : MixedSpace 0 1 | p.snd 0 ∈ ((F.filter fun n ↦ intPt n ∈ A) : Set ℤ)} := by
    ext p; simp only [Set.mem_inter_iff, Set.mem_ofPred, Finset.mem_coe, Finset.mem_filter]
    exact ⟨fun ⟨hF, hA⟩ ↦ ⟨hF, by rwa [intPt_eta]⟩, fun ⟨hF, hA⟩ ↦ ⟨hF, by rwa [intPt_eta] at hA⟩⟩
  rw [hinter, mixedRefMeasure_01_finset, mixedRefMeasure_01_finset]

private lemma isProbabilityMeasure_uniform01 {F : Finset ℤ} (hF : F.Nonempty) :
    IsProbabilityMeasure
      (uniformOnSubregion 0 1 {p : MixedSpace 0 1 | p.snd 0 ∈ (F : Set ℤ)}) := by
  refine isProbabilityMeasure_uniformOnSubregion ?_ ?_ <;> rw [mixedRefMeasure_01_finset]
  · exact Nat.cast_ne_zero.mpr hF.card_pos.ne'
  · exact ENNReal.natCast_ne_top _

private lemma uniformOnSubregion_01_singleton (n : ℤ) :
    uniformOnSubregion 0 1 {p : MixedSpace 0 1 | p.snd 0 = n} = Measure.dirac (intPt n) := by
  have hcoe : {p : MixedSpace 0 1 | p.snd 0 = n} =
      {p | p.snd 0 ∈ (({n} : Finset ℤ) : Set ℤ)} := by ext p; simp
  ext B hB; classical
  rw [hcoe, uniformOnSubregion_01_finset, Measure.dirac_apply' _ hB]
  by_cases hm : intPt n ∈ B
  · simp [hm, Finset.filter_singleton]
  · simp [hm]

private lemma qualityQuantile_eq_zero_of_le {n₁ n₂ m : ℕ} {S : Set (MixedSpace n₁ n₂)}
    {f : MixedSpace n₁ n₂ → Fin m → ℝ} {δ : ℝ} {xStar : MixedSpace n₁ n₂}
    (hxStar : xStar ∈ Multiobjective.paretoSet S f)
    (hge : δ ≤ (uniformOnSubregion n₁ n₂ S).real {x ∈ S | frontierDist S f x = 0}) :
    qualityQuantile n₁ n₂ S f δ = 0 := by
  have hfin : (uniformOnSubregion n₁ n₂ S) {x ∈ S | frontierDist S f x ≤ 0} ≠ ⊤ := by
    rw [uniformOnSubregion_def]
    exact measure_ne_top (ProbabilityTheory.cond (mixedRefMeasure n₁ n₂) S) _
  have h0_mem : (0 : ℝ) ∈ {y ∈ frontierDist S f '' S |
      δ ≤ (uniformOnSubregion n₁ n₂ S).real {x ∈ S | frontierDist S f x ≤ y}} :=
    ⟨⟨xStar, hxStar.mem, frontierDist_eq_zero_of_mem_paretoSet hxStar⟩,
      hge.trans (measureReal_mono (fun _ hx ↦ ⟨hx.1, hx.2.le⟩) hfin)⟩
  have hbdd : BddBelow {y ∈ frontierDist S f '' S |
      δ ≤ (uniformOnSubregion n₁ n₂ S).real {x ∈ S | frontierDist S f x ≤ y}} := by
    refine ⟨0, fun y hy ↦ ?_⟩; rcases hy with ⟨⟨x, _, rfl⟩, _⟩; exact frontierDist_nonneg S f x
  exact le_antisymm (qualityQuantile_apply n₁ n₂ S f δ ▸ csInf_le hbdd h0_mem)
    (qualityQuantile_nonneg n₁ n₂ S f δ)

private lemma iIndepFun_precomp_inj {α β Ω γ : Type*} [MeasurableSpace Ω] [MeasurableSpace γ]
    {P : Measure Ω} {f : β → Ω → γ} (hf : ProbabilityTheory.iIndepFun f P) {g : α → β}
    (hg : Function.Injective g) : ProbabilityTheory.iIndepFun (fun a ↦ f (g a)) P := by
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul] at hf ⊢
  intro T sets hsets; classical
  let sets' : β → Set γ := fun b ↦ if hb : ∃ a ∈ T, g a = b then sets hb.choose else Set.univ
  have hd : ∀ a ∈ T, sets' (g a) = sets a := fun a ha ↦ by
    have hex : ∃ a' ∈ T, g a' = g a := ⟨a, ha, rfl⟩
    simp only [sets', hex, ↓reduceDIte]; exact congrArg sets (hg hex.choose_spec.2)
  have heq : (⋂ a ∈ T, f (g a) ⁻¹' sets a) = ⋂ b ∈ T.image g, f b ⁻¹' sets' b := by
    ext ω; simp only [Set.mem_iInter, Finset.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    exact forall_congr' fun a ↦ imp_congr_right fun ha ↦ by rw [hd a ha]
  have hsets' : ∀ b ∈ T.image g, MeasurableSet (sets' b) := fun b hb ↦ by
    rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩; rw [hd a ha]; exact hsets a ha
  rw [heq, hf (T.image g) hsets', Finset.prod_image fun _ _ _ _ h ↦ hg h]
  exact Finset.prod_congr rfl fun a ha ↦ by rw [hd a ha]

private noncomputable def uniformBool : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)

private instance instIsProbUniformBool : IsProbabilityMeasure uniformBool := by
  refine ⟨?_⟩
  simp only [uniformBool, smul_apply, add_apply, Measure.dirac_apply_of_mem
    (Set.mem_univ _), smul_eq_mul, one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

private lemma uniformBool_singleton (b : Bool) : uniformBool {b} = (2 : ℝ≥0∞)⁻¹ := by
  cases b <;> simp [uniformBool]

private noncomputable def radProb (m : ℕ) (κ : ℕ → Type) [∀ k, Fintype (κ k)] :
    Measure (∀ k : ℕ, (Fin m × κ k → Bool)) :=
  Measure.infinitePi fun k ↦ Measure.pi fun _ : Fin m × κ k ↦ uniformBool

private instance instIsProbRadProb (m : ℕ) (κ : ℕ → Type) [∀ k, Fintype (κ k)] :
    IsProbabilityMeasure (radProb m κ) := by
  dsimp only [radProb]; infer_instance

private def radNoise {m : ℕ} {κ : ℕ → Type} (s : ℕ → ℝ) (k : ℕ) (ℓ : Fin m) (p : κ k)
    (ω : ∀ n : ℕ, (Fin m × κ n → Bool)) : ℝ :=
  if ω k (ℓ, p) then s k else -s k

private lemma isUniformlyBoundedStageNoise_rad {m : ℕ} {κ : ℕ → Type} [∀ k, Fintype (κ k)]
    {s : ℕ → ℝ} (hs : ∀ k, |s k| < 1) :
    IsUniformlyBoundedStageNoise (radProb m κ) (radNoise (m := m) (κ := κ) s) := by
  rw [isUniformlyBoundedStageNoise_iff]
  refine ⟨1, one_pos, fun k ℓ ↦ ⟨?_, fun p ↦ ?_, fun p ↦ Filter.Eventually.of_forall fun ω ↦ ?_⟩⟩
  · let μ_k : Measure (Fin m × κ k → Bool) := Measure.pi fun _ ↦ uniformBool
    have hmp := measurePreserving_eval_infinitePi
      (fun n ↦ Measure.pi fun _ : Fin m × κ n ↦ uniformBool) k
    have hind_k : ProbabilityTheory.iIndepFun
        (fun p (v : Fin m × κ k → Bool) ↦ if v (ℓ, p) then s k else -s k) μ_k :=
      (iIndepFun_precomp_inj (ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id)
        (fun _ _ h ↦ (Prod.mk.inj h).2)).comp
          (fun _ (b : Bool) ↦ if b then s k else -s k)
          (fun _ ↦ by classical exact measurable_of_finite _)
    rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul] at hind_k ⊢
    intro T sets hsets
    have hpre : (⋂ p ∈ T, radNoise s k ℓ p ⁻¹' sets p) =
        Function.eval k ⁻¹' ⋂ p ∈ T, (fun v : Fin m × κ k → Bool ↦
          if v (ℓ, p) then s k else -s k) ⁻¹' sets p := by ext ω; simp [radNoise]
    have hms_inter : MeasurableSet (⋂ p ∈ T, (fun v : Fin m × κ k → Bool ↦
        if v (ℓ, p) then s k else -s k) ⁻¹' sets p) :=
      MeasurableSet.biInter T.countable_toSet fun p hp ↦ (measurable_of_finite _) (hsets p hp)
    rw [hpre]; dsimp only [radProb]
    rw [hmp.measure_preimage hms_inter.nullMeasurableSet, hind_k T hsets]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    exact (hmp.measure_preimage ((measurable_of_finite _) (hsets p hp)).nullMeasurableSet).symm
  · have hmp_b : MeasurePreserving (fun ω : ∀ n : ℕ, (Fin m × κ n → Bool) ↦ ω k (ℓ, p))
        (radProb m κ) uniformBool :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin m × κ k ↦ uniformBool) (ℓ, p)).comp
        (measurePreserving_eval_infinitePi _ k)
    let g : Bool → ℝ := fun b ↦ if b then s k else -s k
    have hg_int : Integrable g uniformBool := Integrable.of_finite
    have hm_rad : Measurable (radNoise s k ℓ p) :=
      (measurable_of_finite g).comp ((measurable_pi_apply (ℓ, p)).comp (measurable_pi_apply k))
    refine ⟨Integrable.of_bound hm_rad.aestronglyMeasurable |s k|
      (Filter.Eventually.of_forall fun ω ↦ by
        dsimp only [radNoise]; split_ifs <;> simp), ?_⟩
    change ∫ ω, g (ω k (ℓ, p)) ∂radProb m κ = 0
    rw [← integral_map hmp_b.measurable.aemeasurable
      (measurable_of_finite g).aestronglyMeasurable, hmp_b.map_eq, integral_fintype hg_int]
    simp [Measure.real, uniformBool_singleton, g]
  · dsimp only [radNoise]; split_ifs <;> simp [hs k]

private lemma shrinkingBallSchedules_of_sq {X Ω : Type*} [PseudoMetricSpace X] [MeasurableSpace Ω]
    {P : Measure Ω} {κ : ℕ → Type*} [∀ k, Fintype (κ k)] {r : ℕ → ℝ} (hr : IsShrinkingRadiusSeq r)
    {pts : ∀ k : ℕ, κ k → Ω → X} {z₀ : X}
    (hcard : ∀ k : ℕ, Fintype.card (κ k) ≤ 4 * 2 ^ k * (k + 1) ^ 2)
    (hz₀ : ∀ (k : ℕ) (ω : Ω),
      (k + 1) ^ 2 ≤ ∑ i : κ k, (Metric.ball z₀ (r k)).indicator (1 : X → ℕ) (pts k i ω))
    (hunif : ∀ (k : ℕ) (ω : Ω) (j : κ k),
      (k + 1) ^ 2 ≤ ∑ i : κ k, (Metric.ball (pts k j ω) (r k)).indicator (1 : X → ℕ) (pts k i ω)) :
    IsShrinkingBallSchedule P r pts z₀ ∧ IsUniformShrinkingBallSchedule P r pts := by
  have hsum_unif : ∀ γ : ℝ, 0 < γ →
      Summable (fun k : ℕ ↦ (Fintype.card (κ k) : ℝ) * Real.exp (-γ * (((k + 1) ^ 2 : ℕ) : ℝ))) :=
    fun γ hγ ↦ by
      let K₀ : ℕ := ⌈4 / γ⌉₊
      rw [← summable_nat_add_iff K₀]
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hgeom : Summable (fun n : ℕ ↦ (32 / γ) * (Real.exp (-1)) ^ (n + K₀)) :=
        (((summable_geometric_of_lt_one (Real.exp_nonneg _)
          (Real.exp_lt_one_iff.mpr (by norm_num))).comp_injective
            (add_left_injective K₀)).mul_left (32 / γ))
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hgeom
      set k := n + K₀
      have hk_ge : 4 / γ ≤ (k : ℝ) :=
        (Nat.le_ceil (4 / γ)).trans (by exact_mod_cast Nat.le_add_left K₀ n)
      have hx_le : ((k + 1 : ℝ) ^ 2) * Real.exp (-(γ / 2) * (k + 1 : ℝ) ^ 2) ≤ 2 / γ := by
        have hexp := Real.add_one_le_exp ((γ / 2) * (k + 1 : ℝ) ^ 2)
        have hpos_e : 0 < Real.exp ((γ / 2) * (k + 1 : ℝ) ^ 2) := Real.exp_pos _
        have hmul_le : (γ / 2) * (k + 1 : ℝ) ^ 2 ≤ Real.exp ((γ / 2) * (k + 1 : ℝ) ^ 2) := by
          linarith
        have h1 : (k + 1 : ℝ) ^ 2 ≤ (2 / γ) * Real.exp ((γ / 2) * (k + 1 : ℝ) ^ 2) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
        calc
          (k + 1 : ℝ) ^ 2 * Real.exp (-(γ / 2) * (k + 1 : ℝ) ^ 2) ≤
              (2 / γ) * Real.exp ((γ / 2) * (k + 1 : ℝ) ^ 2) *
                Real.exp (-(γ / 2) * (k + 1 : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
          _ = 2 / γ := by rw [mul_assoc, ← Real.exp_add]; ring_nf; simp
      have h2k : (2 : ℝ) ^ k ≤ Real.exp (k : ℝ) :=
        (pow_le_pow_left₀ (by norm_num) h2e k).trans_eq (by rw [← Real.exp_nat_mul, mul_one])
      have hexp_tail : Real.exp (-(γ / 2) * (k + 1 : ℝ) ^ 2) ≤ Real.exp (-2 * (k : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have hsq_ge : (k : ℝ) * (4 / γ) ≤ (k + 1 : ℝ) ^ 2 := by
          have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          nlinarith
        have hmul := mul_le_mul_of_nonneg_left hsq_ge (by positivity : 0 ≤ γ / 2)
        have hsimp : (γ / 2) * ((k : ℝ) * (4 / γ)) = 2 * (k : ℝ) := by field_simp; ring
        linarith
      have hcard_r : (Fintype.card (κ k) : ℝ) ≤ 4 * (2 : ℝ) ^ k * (k + 1 : ℝ) ^ 2 := by
        exact_mod_cast hcard k
      have hsplit : Real.exp (-γ * (((k + 1) ^ 2 : ℕ) : ℝ)) =
          Real.exp (-(γ / 2) * (k + 1 : ℝ) ^ 2) * Real.exp (-(γ / 2) * (k + 1 : ℝ) ^ 2) := by
        push_cast; rw [← Real.exp_add]; congr 1; ring
      calc
        (Fintype.card (κ k) : ℝ) * Real.exp (-γ * (((k + 1) ^ 2 : ℕ) : ℝ))
            ≤ (4 * (2 : ℝ) ^ k) * (((k + 1 : ℝ) ^ 2) * Real.exp (-(γ / 2) * (k + 1 : ℝ) ^ 2)) *
                Real.exp (-(γ / 2) * (k + 1 : ℝ) ^ 2) := by
              rw [hsplit]
              have := mul_le_mul_of_nonneg_right hcard_r
                (by positivity : 0 ≤ Real.exp (-(γ / 2) * (k + 1 : ℝ) ^ 2) *
                  Real.exp (-(γ / 2) * (k + 1 : ℝ) ^ 2))
              linarith
        _ ≤ (4 * Real.exp (k : ℝ)) * (2 / γ) * Real.exp (-2 * (k : ℝ)) := by
              gcongr
        _ ≤ (32 / γ) * (Real.exp (-1)) ^ k := by
              have hpow : Real.exp (k : ℝ) * Real.exp (-2 * (k : ℝ)) = (Real.exp (-1)) ^ k := by
                rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; ring
              have h8_32 : (8 / γ) * (Real.exp (-1)) ^ k ≤ (32 / γ) * (Real.exp (-1)) ^ k := by
                gcongr; norm_num
              calc
                (4 * Real.exp (k : ℝ)) * (2 / γ) * Real.exp (-2 * (k : ℝ)) =
                    (8 / γ) * (Real.exp (k : ℝ) * Real.exp (-2 * (k : ℝ))) := by ring
                _ = (8 / γ) * (Real.exp (-1)) ^ k := by rw [hpow]
                _ ≤ (32 / γ) * (Real.exp (-1)) ^ k := h8_32
  refine ⟨isShrinkingBallSchedule_iff.mpr ⟨hr, ⟨fun k ↦ (k + 1) ^ 2, fun γ hγ ↦ ?_,
      Filter.Eventually.of_forall fun ω ↦ Filter.Eventually.of_forall fun k ↦ hz₀ k ω⟩⟩,
    isUniformShrinkingBallSchedule_iff.mpr ⟨hr, ⟨fun k ↦ (k + 1) ^ 2, hsum_unif,
      Filter.Eventually.of_forall fun ω ↦ Filter.Eventually.of_forall fun k j ↦ hunif k ω j⟩⟩⟩
  have h1 : Summable (fun k : ℕ ↦ (Real.exp (-γ)) ^ k) :=
    summable_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (by linarith))
  refine Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) (fun k ↦ ?_) h1
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.mpr ?_
  have hle : (k : ℝ) ≤ (((k + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : k ≤ (k + 1) ^ 2)
  nlinarith

/-! ### Counterexample 1: Zero quantile threshold -/

/-- Counterexample showing that without assuming `(uniformOnSubregion 1 0 S).real {x ∈ S |
frontierDist S f x = 0} < δ` (equivalently `0 < qualityQuantile 1 0 S f δ`), the strict positivity
assertion `∃ ε > 0, √(m * ε ^ 2) = qualityQuantile 1 0 S f δ` does not hold: on `[0, 1] ⊆
MixedSpace 1 0` with `m = 2`, `δ = 1 / 2`, and `f(u) = (max(u - 1 / 2, 0), max(u - 1 / 2, 0))`,
the Pareto set `[0, 1 / 2]` has uniform measure `1 / 2 = δ`, giving `qualityQuantile = 0`. -/
theorem counterexample_remark1_zero_quantile :
    let S : Set (MixedSpace 1 0) := {p | p.fst 0 ∈ Set.Icc (0 : ℝ) 1}
    let f : MixedSpace 1 0 → Fin 2 → ℝ :=
      fun p ↦ ![max (p.fst 0 - 1 / 2) 0, max (p.fst 0 - 1 / 2) 0]
    (1 / 2 : ℝ) ∈ Set.Ioo 0 1 ∧
      IsCompact S ∧
      0 < mixedRefMeasure 1 0 S ∧
      IsContinuousOnMixedSlices S f ∧
      IsProbabilityMeasure (uniformOnSubregion 1 0 S) ∧
      qualityQuantile 1 0 S f (1 / 2) = 0 ∧
      ¬ ∃ ε > 0, √((2 : ℝ) * ε ^ 2) = qualityQuantile 1 0 S f (1 / 2) := by
  dsimp only
  let S : Set (MixedSpace 1 0) := {p | p.fst 0 ∈ Set.Icc (0 : ℝ) 1}
  let f : MixedSpace 1 0 → Fin 2 → ℝ :=
    fun p ↦ ![max (p.fst 0 - 1 / 2) 0, max (p.fst 0 - 1 / 2) 0]
  have hS_meas_val : mixedRefMeasure 1 0 S = 1 := by
    rw [mixedRefMeasure_10_set measurableSet_Icc, Real.volume_Icc]; norm_num
  have hS_prob : IsProbabilityMeasure (uniformOnSubregion 1 0 S) :=
    isProbabilityMeasure_uniformOnSubregion (by rw [hS_meas_val]; exact one_ne_zero)
      (by rw [hS_meas_val]; exact ENNReal.one_ne_top)
  have hf_slices : IsContinuousOnMixedSlices S f :=
    isContinuousOnMixedSlices_iff_isContinuousObjectiveOn.mpr
      (isContinuousObjectiveOn_iff.mpr fun ℓ ↦ by
        fin_cases ℓ <;>
          exact ((isometry_mixed10_fst.continuous.sub continuous_const).max
            continuous_const).continuousOn)
  have hpareto_sub : {p : MixedSpace 1 0 | p.fst 0 ∈ Set.Icc (0 : ℝ) (1 / 2)} ⊆
      Multiobjective.paretoSet S f := fun p hp ↦ by
    have hp0 : f p 0 = 0 := max_eq_right (by linarith [hp.2])
    have hp1 : f p 1 = 0 := max_eq_right (by linarith [hp.2])
    rw [Multiobjective.mem_paretoSet_iff, Multiobjective.isEfficient_iff]
    refine ⟨⟨hp.1, hp.2.trans (by norm_num)⟩, fun q _ hlt ↦ ?_⟩
    have hq0 : 0 ≤ f q 0 := le_max_right _ _
    have hq1 : 0 ≤ f q 1 := le_max_right _ _
    rcases Pi.lt_def.mp hlt with ⟨_, i, hi⟩
    fin_cases i <;> dsimp at hi <;> linarith
  have hq_zero : qualityQuantile 1 0 S f (1 / 2) = 0 := by
    let A : Set (MixedSpace 1 0) := {p | p.fst 0 ∈ Set.Icc (0 : ℝ) (1 / 2)}
    have hA_val : (uniformOnSubregion 1 0 S).real A = 1 / 2 := by
      have hinter : S ∩ A = A := Set.inter_eq_right.mpr fun _ hp ↦ ⟨hp.1, hp.2.trans (by norm_num)⟩
      rw [Measure.real,
        uniformOnSubregion_apply 1 0 (isCompact_mixed10_Icc 0 1).isClosed.measurableSet,
        hinter, hS_meas_val, inv_one, one_mul, mixedRefMeasure_10_set measurableSet_Icc,
        Real.volume_Icc]
      norm_num
    refine qualityQuantile_eq_zero_of_le (xStar := realPt 0)
      (hpareto_sub (show (realPt 0).fst 0 ∈ Set.Icc (0 : ℝ) (1 / 2) by simp)) ?_
    rw [← hA_val]
    exact measureReal_mono (fun p hp ↦ ⟨⟨hp.1, hp.2.trans (by norm_num)⟩,
      frontierDist_eq_zero_of_mem_paretoSet (hpareto_sub hp)⟩) (measure_ne_top _ _)
  refine ⟨⟨by norm_num, by norm_num⟩, isCompact_mixed10_Icc 0 1,
    by rw [hS_meas_val]; exact zero_lt_one, hf_slices, hS_prob, hq_zero, ?_⟩
  rintro ⟨ε, hε, heq⟩; rw [hq_zero] at heq
  linarith [Real.sqrt_pos.mpr (by positivity : 0 < (2 : ℝ) * ε ^ 2)]

/-! ### Counterexample 2: Non-dominance-closed `highQualitySet` -/

/-- Counterexample showing that for `m = 2` objectives without dominance-closure of
`highQualitySet`, the finite-horizon `1 - α` retention bound need not hold even at `K = 1` under
exact `detSampleSize α δ B 1` independent `uniformOnSubregion` sampling: on `{0, ..., 19} ⊆
MixedSpace 0 1` partitioned into equal-measure subregions `σ₁ = {0, ..., 9}` and `σ₂ = {10, ...,
19}` (`B = 2`, `δ = 1 / 2`, `α = 1 / 2`), points in `σ₂` outside `highQualitySet = σ₁` strictly
Pareto-dominate `{2, ..., 9} ⊆ σ₁`, yielding retention probability `9 / 25 < 1 - α`. -/
theorem counterexample_theorem1_nonMonotone_frontierDist :
    let S : Set (MixedSpace 0 1) := {p | p.snd 0 ∈ Set.Icc (0 : ℤ) 19}
    let σ₁ : Set (MixedSpace 0 1) := {p | p.snd 0 ∈ Set.Icc (0 : ℤ) 9}
    let σ₂ : Set (MixedSpace 0 1) := {p | p.snd 0 ∈ Set.Icc (10 : ℤ) 19}
    let f : MixedSpace 0 1 → Fin 2 → ℝ := fun p ↦
      if p.snd 0 = 0 then ![9 / 10, 1]
      else if p.snd 0 = 1 then ![1, 0]
      else if p.snd 0 ≤ 9 then ![21 / 20, 1]
      else ![51 / 50, 1 / 2]
    ∃ (branch : Set (MixedSpace 0 1) → List (Set (MixedSpace 0 1)))
      (isBranchable : Set (MixedSpace 0 1) → Prop)
      (P : Measure (Fin 2 × Fin (detSampleSize (1 / 2) (1 / 2) 2 1) → MixedSpace 0 1))
      (_ : IsProbabilityMeasure P),
      let X : Fin 2 × Fin (detSampleSize (1 / 2) (1 / 2) 2 1) →
          (Fin 2 × Fin (detSampleSize (1 / 2) (1 / 2) 2 1) → MixedSpace 0 1) → MixedSpace 0 1 :=
        fun p ω ↦ ω p
      (1 / 2 : ℝ) ∈ Set.Ioo 0 1 ∧
      IsCompact S ∧
      0 < mixedRefMeasure 0 1 S ∧
      mixedRefMeasure 0 1 σ₁ = mixedRefMeasure 0 1 σ₂ ∧
      IsContinuousOnMixedSlices S f ∧
      IsSubregionPartition S [σ₁, σ₂] ∧
      IsPartitionBranching branch isBranchable ∧
      (∀ τ, isBranchable τ → (branch τ).length = 2) ∧
      highQualitySet 0 1 S f (1 / 2) = σ₁ ∧
      (∃ x ∈ highQualitySet 0 1 S f (1 / 2), ∃ y ∈ S \ highQualitySet 0 1 S f (1 / 2),
        f y < f x) ∧
      ProbabilityTheory.iIndepFun X P ∧
      (∀ p, ProbabilityTheory.HasLaw (X p)
        (uniformOnSubregion 0 1 (if p.1 = 0 then σ₁ else σ₂)) P) ∧
      let S_seq : ℕ → (Fin 2 × Fin (detSampleSize (1 / 2) (1 / 2) 2 1) → MixedSpace 0 1) →
          Finset (MixedSpace 0 1) :=
        fun _ ω ↦ nonDominatedSamples (Finset.univ.image fun p ↦ X p ω) f
      P.real {ω | ((S \ ⋃ k < 1, wrStepPrunedUnion branch isBranchable
          [σ₁, σ₂] (fun k ↦ S_seq k ω) k) ∩ highQualitySet 0 1 S f (1 / 2)).Nonempty} <
        1 - 1 / 2 ∧
      P.real {ω | ((S \ ⋃ k < 1, soStepPrunedUnion branch isBranchable
          [σ₁, σ₂] (fun k ↦ S_seq k ω) k) ∩ highQualitySet 0 1 S f (1 / 2)).Nonempty} <
        1 - 1 / 2 := by
  dsimp only
  let : DiscreteTopology (MixedSpace 0 1) := discreteTopology_mixed01
  let F_S : Finset ℤ := Finset.Icc 0 19
  let F₁ : Finset ℤ := Finset.Icc 0 9
  let F₂ : Finset ℤ := Finset.Icc 10 19
  let S : Set (MixedSpace 0 1) := {p | p.snd 0 ∈ Set.Icc (0 : ℤ) 19}
  let σ₁ : Set (MixedSpace 0 1) := {p | p.snd 0 ∈ Set.Icc (0 : ℤ) 9}
  let σ₂ : Set (MixedSpace 0 1) := {p | p.snd 0 ∈ Set.Icc (10 : ℤ) 19}
  let f : MixedSpace 0 1 → Fin 2 → ℝ := fun p ↦
    if p.snd 0 = 0 then ![9 / 10, 1]
    else if p.snd 0 = 1 then ![1, 0]
    else if p.snd 0 ≤ 9 then ![21 / 20, 1]
    else ![51 / 50, 1 / 2]
  have hS_coe : S = {p | p.snd 0 ∈ (F_S : Set ℤ)} := by simp [S, F_S]
  have hσ₁_coe : σ₁ = {p | p.snd 0 ∈ (F₁ : Set ℤ)} := by simp [σ₁, F₁]
  have hσ₂_coe : σ₂ = {p | p.snd 0 ∈ (F₂ : Set ℤ)} := by simp [σ₂, F₂]
  have hFS_card : F_S.card = 20 := by decide
  have hF₁_card : F₁.card = 10 := by decide
  have hF₂_card : F₂.card = 10 := by decide
  have hS_meas : mixedRefMeasure 0 1 S = 20 := by
    rw [hS_coe, mixedRefMeasure_01_finset, hFS_card]; rfl
  have hσ₁_meas : mixedRefMeasure 0 1 σ₁ = 10 := by
    rw [hσ₁_coe, mixedRefMeasure_01_finset, hF₁_card]; rfl
  have hσ₂_meas : mixedRefMeasure 0 1 σ₂ = 10 := by
    rw [hσ₂_coe, mixedRefMeasure_01_finset, hF₂_card]; rfl
  let τ₁₁ : Set (MixedSpace 0 1) := {p | p.snd 0 ∈ Set.Icc (0 : ℤ) 4}
  let τ₁₂ : Set (MixedSpace 0 1) := {p | p.snd 0 ∈ Set.Icc (5 : ℤ) 9}
  let τ₂₁ : Set (MixedSpace 0 1) := {p | p.snd 0 ∈ Set.Icc (10 : ℤ) 14}
  let τ₂₂ : Set (MixedSpace 0 1) := {p | p.snd 0 ∈ Set.Icc (15 : ℤ) 19}
  let isBranchable : Set (MixedSpace 0 1) → Prop := fun τ ↦ τ = σ₁ ∨ τ = σ₂
  let branch : Set (MixedSpace 0 1) → List (Set (MixedSpace 0 1)) := fun τ ↦ by
    classical exact if τ = σ₁ then [τ₁₁, τ₁₂] else [τ₂₁, τ₂₂]
  have hpart_init : IsSubregionPartition S [σ₁, σ₂] := by
    rw [isSubregionPartition_iff]; refine ⟨?_, by simp [Set.disjoint_left, σ₁, σ₂]; omega⟩
    ext p; simp only [mem_regionListUnion_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, S, σ₁, σ₂, Set.mem_ofPred, Set.mem_Icc]; omega
  have hσ₁_ne_σ₂ : σ₁ ≠ σ₂ := fun h ↦ by
    have h0 : intPt 0 ∈ σ₁ := by simp [σ₁]
    rw [h] at h0; simp [σ₂] at h0
  have hpart_branch : IsPartitionBranching branch isBranchable := by
    rw [isPartitionBranching_iff]; rintro τ (rfl | rfl)
    · simp only [branch, ↓reduceIte, isSubregionPartition_iff]
      refine ⟨?_, by simp [Set.disjoint_left, τ₁₁, τ₁₂]; omega⟩
      ext p; simp only [mem_regionListUnion_iff, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_or_imp, exists_eq_left, σ₁, τ₁₁, τ₁₂, Set.mem_ofPred, Set.mem_Icc]; omega
    · rw [show branch σ₂ = [τ₂₁, τ₂₂] from ite_eq_right_iff.mpr fun h ↦ absurd h.symm hσ₁_ne_σ₂,
        isSubregionPartition_iff]
      refine ⟨?_, by simp [Set.disjoint_left, τ₂₁, τ₂₂]; omega⟩
      ext p; simp only [mem_regionListUnion_iff, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_or_imp, exists_eq_left, σ₂, τ₂₁, τ₂₂, Set.mem_ofPred, Set.mem_Icc]; omega
  have hpareto : Multiobjective.paretoSet S f = {intPt 0, intPt 1} := by
    ext p; rw [Multiobjective.mem_paretoSet_iff, Multiobjective.isEfficient_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
    · rintro ⟨_, hnd⟩
      by_cases h0 : p.snd 0 = 0; · exact Or.inl (by rw [← intPt_eta p, h0])
      by_cases h1 : p.snd 0 = 1; · exact Or.inr (by rw [← intPt_eta p, h1])
      by_cases h9 : p.snd 0 ≤ 9
      · exact False.elim (hnd (intPt 0) (by simp [S]) (Pi.lt_def.mpr
          ⟨fun i ↦ by fin_cases i <;> simp [f, h0, h1, h9]; norm_num, 0,
            by simp [f, h0, h1, h9]; norm_num⟩))
      · exact False.elim (hnd (intPt 1) (by simp [S]) (Pi.lt_def.mpr
          ⟨fun i ↦ by fin_cases i <;> simp [f, h0, h1, h9]; norm_num, 0,
            by simp [f, h0, h1, h9]; norm_num⟩))
    · rintro (rfl | rfl)
      · refine ⟨by simp [S], fun q _ hlt ↦ ?_⟩
        have hle := (Pi.lt_def.mp hlt).1 0
        by_cases hq0 : q.snd 0 = 0
        · exact lt_irrefl _ ((by rw [← intPt_eta q, hq0] : q = intPt 0) ▸ hlt)
        · by_cases hq1 : q.snd 0 = 1 <;> by_cases hq9 : q.snd 0 ≤ 9 <;>
            simp [f, hq0, hq1, hq9] at hle <;> norm_num at hle
      · refine ⟨by simp [S], fun q _ hlt ↦ ?_⟩
        have hle := (Pi.lt_def.mp hlt).1 1
        by_cases hq0 : q.snd 0 = 0; · simp [f, hq0] at hle; norm_num at hle
        by_cases hq1 : q.snd 0 = 1
        · exact lt_irrefl _ ((by rw [← intPt_eta q, hq1] : q = intPt 1) ▸ hlt)
        · by_cases hq9 : q.snd 0 ≤ 9 <;> simp [f, hq0, hq1, hq9] at hle <;> norm_num at hle
  have hdist_mid : ∀ p ∈ S, p.snd 0 ≠ 0 → p.snd 0 ≠ 1 → p.snd 0 ≤ 9 →
      frontierDist S f p = 3 / 20 := fun p _ h0 h1 h9 ↦ by
    rw [frontierDist_apply, hpareto, Set.image_pair, csInf_pair]
    have hd0 : √(∑ ℓ : Fin 2, (f p ℓ - f (intPt 0) ℓ) ^ 2) = 3 / 20 := by
      rw [Fin.sum_univ_two]
      simp only [f, h0, h1, h9, ↓reduceIte, intPt_snd, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show (21 / 20 - 9 / 10 : ℝ) ^ 2 + (1 - 1) ^ 2 = (3 / 20 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hd1 : 3 / 20 ≤ √(∑ ℓ : Fin 2, (f p ℓ - f (intPt 1) ℓ) ^ 2) := by
      rw [Fin.sum_univ_two, show (3 / 20 : ℝ) = √((3 / 20 : ℝ) ^ 2) from
        (Real.sqrt_sq (by norm_num)).symm]
      refine Real.sqrt_le_sqrt ?_
      simp only [f, h0, h1, h9, ↓reduceIte, intPt_snd, one_ne_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one]; norm_num
    rw [hd0, inf_eq_left.mpr hd1]
  have hdist_hi : ∀ p ∈ S, ¬ p.snd 0 ≤ 9 → 1 / 2 ≤ frontierDist S f p := fun p _ h9 ↦ by
    have h0 : p.snd 0 ≠ 0 := fun h ↦ h9 (by linarith)
    have h1 : p.snd 0 ≠ 1 := fun h ↦ h9 (by linarith)
    rw [frontierDist_apply, hpareto, Set.image_pair, csInf_pair]
    have hsq : (1 / 2 : ℝ) = √((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    refine le_inf ?_ ?_ <;> (rw [Fin.sum_univ_two, hsq]; refine Real.sqrt_le_sqrt ?_)
    · simp only [f, h0, h1, h9, ↓reduceIte, intPt_snd, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    · simp only [f, h0, h1, h9, ↓reduceIte, intPt_snd, one_ne_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one]; norm_num
  have hsub_320 : {x ∈ S | frontierDist S f x ≤ 3 / 20} = σ₁ := by
    ext p; refine ⟨fun ⟨hpS, hd⟩ ↦ ⟨hpS.1, ?_⟩, fun hpσ ↦ ?_⟩
    · by_contra h9; linarith [hdist_hi p hpS h9]
    · have hpS : p ∈ S := ⟨hpσ.1, hpσ.2.trans (by norm_num)⟩
      refine ⟨hpS, ?_⟩
      by_cases h0 : p.snd 0 = 0
      · rw [frontierDist_eq_zero_of_mem_paretoSet (by rw [hpareto, ← intPt_eta p, h0]; simp)]
        norm_num
      by_cases h1 : p.snd 0 = 1
      · rw [frontierDist_eq_zero_of_mem_paretoSet (by rw [hpareto, ← intPt_eta p, h1]; simp)]
        norm_num
      rw [hdist_mid p hpS h0 h1 hpσ.2]
  have hhq : highQualitySet 0 1 S f (1 / 2) = σ₁ := by
    have hσ₁_prob : (uniformOnSubregion 0 1 S).real σ₁ = 1 / 2 := by
      classical
      rw [Measure.real, hS_coe, uniformOnSubregion_01_finset]
      have heq : (F_S.filter fun n : ℤ ↦ intPt n ∈ σ₁) = F₁ := by ext n; simp [F_S, F₁, σ₁]; omega
      rw [heq, hF₁_card, hFS_card]; norm_num
    have hmem : (3 / 20 : ℝ) ∈ {y ∈ frontierDist S f '' S |
        (1 / 2 : ℝ) ≤ (uniformOnSubregion 0 1 S).real {x ∈ S | frontierDist S f x ≤ y}} :=
      ⟨⟨intPt 2, by simp [S], hdist_mid (intPt 2) (by simp [S]) (by decide) (by decide)
        (by decide)⟩, by rw [hsub_320, hσ₁_prob]⟩
    have hbdd : BddBelow {y ∈ frontierDist S f '' S |
        (1 / 2 : ℝ) ≤ (uniformOnSubregion 0 1 S).real {x ∈ S | frontierDist S f x ≤ y}} := by
      refine ⟨0, fun y hy ↦ ?_⟩; rcases hy with ⟨⟨x, _, rfl⟩, _⟩; exact frontierDist_nonneg S f x
    have hq_val : qualityQuantile 0 1 S f (1 / 2) = 3 / 20 := by
      refine le_antisymm (qualityQuantile_apply 0 1 S f (1 / 2) ▸ csInf_le hbdd hmem) ?_
      rw [qualityQuantile_apply]; refine le_csInf ⟨3 / 20, hmem⟩ fun y hy ↦ ?_
      by_contra hlt; push Not at hlt
      have hsub_01 : {x ∈ S | frontierDist S f x ≤ y} ⊆
          {p : MixedSpace 0 1 | p.snd 0 ∈ (({0, 1} : Finset ℤ) : Set ℤ)} := fun p ⟨hpS, hpy⟩ ↦ by
        simp only [Set.mem_ofPred, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
        by_contra hnot; push Not at hnot
        by_cases h9 : p.snd 0 ≤ 9
        · rw [hdist_mid p hpS hnot.1 hnot.2 h9] at hpy; linarith
        · linarith [hdist_hi p hpS h9]
      have hS_prob : IsProbabilityMeasure (uniformOnSubregion 0 1 S) := by
        rw [hS_coe]; exact isProbabilityMeasure_uniform01 ⟨0, by simp [F_S]⟩
      have hle_prob := hy.2.trans (measureReal_mono hsub_01 (measure_ne_top _ _))
      have h01_prob : (uniformOnSubregion 0 1 S).real
          {p : MixedSpace 0 1 | p.snd 0 ∈ (({0, 1} : Finset ℤ) : Set ℤ)} = 1 / 10 := by
        classical
        rw [Measure.real, hS_coe, uniformOnSubregion_01_finset]
        have heq : (F_S.filter fun n : ℤ ↦
            intPt n ∈ {p : MixedSpace 0 1 | p.snd 0 ∈ (({0, 1} : Finset ℤ) : Set ℤ)}) = {0, 1} := by
          ext n; simp [F_S]; omega
        rw [heq, show ({0, 1} : Finset ℤ).card = 2 by decide, hFS_card]; norm_num
      linarith
    rw [highQualitySet_def, hq_val, hsub_320]
  have hN1 : detSampleSize (1 / 2) (1 / 2) 2 1 = 2 := by
    rw [detSampleSize_apply, alphaSchedule_one]
    have hlog_ne : Real.log (1 / 2 : ℝ) ≠ 0 := (Real.log_neg (by norm_num) (by norm_num)).ne
    rw [show (1 / 2 : ℝ) / ((2 : ℕ) : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.log_pow, Nat.cast_two,
      mul_div_cancel_right₀ _ hlog_ne]
    exact Nat.ceil_natCast 2
  let μ_factor : Fin 2 × Fin (detSampleSize (1 / 2) (1 / 2) 2 1) → Measure (MixedSpace 0 1) :=
    fun p ↦ uniformOnSubregion 0 1 (if p.1 = 0 then σ₁ else σ₂)
  have hμ_prob : ∀ p, IsProbabilityMeasure (μ_factor p) := fun p ↦ by
    dsimp only [μ_factor]; split_ifs
    · rw [hσ₁_coe]; exact isProbabilityMeasure_uniform01 ⟨0, by simp [F₁]⟩
    · rw [hσ₂_coe]; exact isProbabilityMeasure_uniform01 ⟨10, by simp [F₂]⟩
  let P : Measure (Fin 2 × Fin (detSampleSize (1 / 2) (1 / 2) 2 1) → MixedSpace 0 1) :=
    Measure.pi μ_factor
  refine ⟨branch, isBranchable, P, inferInstance, ?_⟩
  let X : Fin 2 × Fin (detSampleSize (1 / 2) (1 / 2) 2 1) →
      (Fin 2 × Fin (detSampleSize (1 / 2) (1 / 2) 2 1) → MixedSpace 0 1) → MixedSpace 0 1 :=
    fun p ω ↦ ω p
  let Bad₁ : Set (MixedSpace 0 1) := {p | p.snd 0 ∈ Set.Icc (2 : ℤ) 9}
  let E : Set (Fin 2 × Fin (detSampleSize (1 / 2) (1 / 2) 2 1) → MixedSpace 0 1) :=
    Set.univ.pi fun p ↦ if p.1 = 0 then Bad₁ else σ₂
  have hBad₁_real : (uniformOnSubregion 0 1 σ₁).real Bad₁ = 4 / 5 := by
    classical
    rw [Measure.real, hσ₁_coe, uniformOnSubregion_01_finset]
    have heq : (F₁.filter fun n : ℤ ↦ intPt n ∈ Bad₁) = Finset.Icc 2 9 := by
      ext n; simp [F₁, Bad₁]; omega
    rw [heq, show (Finset.Icc (2 : ℤ) 9).card = 8 by decide, hF₁_card]; norm_num
  have hσ₂_real : (uniformOnSubregion 0 1 σ₂).real σ₂ = 1 := by
    have : IsProbabilityMeasure (uniformOnSubregion 0 1 σ₂) := by
      rw [hσ₂_coe]; exact isProbabilityMeasure_uniform01 ⟨10, by simp [F₂]⟩
    exact uniformOnSubregion_real_self (n₁ := 0) (n₂ := 1) (σ := σ₂)
  have hPEc_real : P.real Eᶜ = 9 / 25 := by
    have hPE_real : P.real E = 16 / 25 := by
      rw [Measure.real, Measure.pi_pi, ENNReal.toReal_prod, Fintype.prod_prod_type,
        Fin.prod_univ_two]
      simp only [μ_factor, ↓reduceIte, one_ne_zero, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, hN1]
      change (uniformOnSubregion 0 1 σ₁).real Bad₁ ^ 2 *
        (uniformOnSubregion 0 1 σ₂).real σ₂ ^ 2 = 16 / 25
      rw [hBad₁_real, hσ₂_real]; norm_num
    have hE_ms : MeasurableSet E := MeasurableSet.univ_pi fun _ ↦ (isOpen_discrete _).measurableSet
    rw [Measure.real, prob_compl_eq_one_sub hE_ms,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    change 1 - P.real E = 9 / 25; rw [hPE_real]; norm_num
  let S_seq : ℕ → (Fin 2 × Fin (detSampleSize (1 / 2) (1 / 2) 2 1) → MixedSpace 0 1) →
      Finset (MixedSpace 0 1) :=
    fun _ ω ↦ nonDominatedSamples (Finset.univ.image fun p ↦ X p ω) f
  have hdisj_on_E : ∀ ω ∈ E, ∀ y ∈ S_seq 0 ω, y ∉ σ₁ := by
    intro ω hω y hy hσ₁y
    rw [mem_nonDominatedSamples_iff] at hy
    rcases Finset.mem_image.mp hy.1 with ⟨⟨i, j⟩, _, rfl⟩
    dsimp only [X] at hy hσ₁y ⊢
    by_cases hi0 : i = 0
    · subst hi0
      have hpE : (ω (0, j)).snd 0 ∈ Set.Icc (2 : ℤ) 9 := by
        simpa [E, Bad₁] using hω (0, j) (Set.mem_univ _)
      let q_idx : Fin 2 × Fin (detSampleSize (1 / 2) (1 / 2) 2 1) := (1, ⟨0, by omega⟩)
      have hqE : (ω q_idx).snd 0 ∈ Set.Icc (10 : ℤ) 19 := by
        simpa [E, q_idx, σ₂] using hω q_idx (Set.mem_univ _)
      have hp_ne0 : (ω (0, j)).snd 0 ≠ 0 := fun h ↦ by linarith [hpE.1]
      have hp_ne1 : (ω (0, j)).snd 0 ≠ 1 := fun h ↦ by linarith [hpE.1]
      have hq_ne0 : (ω q_idx).snd 0 ≠ 0 := fun h ↦ by linarith [hqE.1]
      have hq_ne1 : (ω q_idx).snd 0 ≠ 1 := fun h ↦ by linarith [hqE.1]
      have hq_not9 : ¬ (ω q_idx).snd 0 ≤ 9 := fun h ↦ by linarith [hqE.1]
      refine hy.2 (ω q_idx) (Finset.mem_image.mpr ⟨q_idx, Finset.mem_univ _, rfl⟩)
        (Pi.lt_def.mpr ⟨fun ℓ ↦ ?_, 0, ?_⟩)
      · fin_cases ℓ <;> simp [f, hp_ne0, hp_ne1, hpE.2, hq_ne0, hq_ne1, hq_not9] <;> norm_num
      · simp [f, hp_ne0, hp_ne1, hpE.2, hq_ne0, hq_ne1, hq_not9]; norm_num
    · have hi1 : i = 1 := by omega
      subst hi1
      have hpE : (ω (1, j)).snd 0 ∈ Set.Icc (10 : ℤ) 19 := by
        simpa [E, σ₂] using hω (1, j) (Set.mem_univ _)
      have hpσ₁ : (ω (1, j)).snd 0 ∈ Set.Icc (0 : ℤ) 9 := hσ₁y
      linarith [hpE.1, hpσ₁.2]
  have hS_comp : IsCompact S := by rw [hS_coe]; exact isCompact_mixed01_finset F_S
  have hsub_wr : {ω | ((S \ ⋃ k < 1, wrStepPrunedUnion branch isBranchable
      [σ₁, σ₂] (fun k ↦ S_seq k ω) k) ∩ σ₁).Nonempty} ⊆ Eᶜ := fun ω ⟨z, hz_sdiff, hzσ₁⟩ hωE ↦
    hz_sdiff.2 (Set.mem_iUnion₂.mpr ⟨0, Nat.zero_lt_one,
      mem_wrStepPrunedUnion_iff.mpr ⟨σ₁, by simp, hdisj_on_E ω hωE, hzσ₁⟩⟩)
  have hsub_so : {ω | ((S \ ⋃ k < 1, soStepPrunedUnion branch isBranchable
      [σ₁, σ₂] (fun k ↦ S_seq k ω) k) ∩ σ₁).Nonempty} ⊆ Eᶜ := fun ω ⟨z, hz_sdiff, hzσ₁⟩ hωE ↦
    hz_sdiff.2 (Set.mem_iUnion₂.mpr ⟨0, Nat.zero_lt_one,
      mem_soStepPrunedUnion_iff.mpr ⟨σ₁, by simp, hdisj_on_E ω hωE, hzσ₁⟩⟩)
  refine ⟨⟨by norm_num, by norm_num⟩, hS_comp, by rw [hS_meas]; norm_num,
    by rw [hσ₁_meas, hσ₂_meas], isContinuousOnMixedSlices_01 S f, hpart_init, hpart_branch,
    fun τ _ ↦ by dsimp only [branch]; split_ifs <;> rfl, hhq,
    ⟨intPt 2, by rw [hhq]; simp [σ₁], intPt 10, ⟨by simp, by rw [hhq]; simp [σ₁]⟩,
      Pi.lt_def.mpr ⟨fun i ↦ by fin_cases i <;> simp <;> norm_num, 0, by simp; norm_num⟩⟩,
    ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id,
    fun p ↦ (MeasureTheory.measurePreserving_eval μ_factor p).hasLaw, ?_, ?_⟩
  · rw [hhq]; exact (measureReal_mono hsub_wr (measure_ne_top P _)).trans_lt
      (by rw [hPEc_real]; norm_num)
  · rw [hhq]; exact (measureReal_mono hsub_so (measure_ne_top P _)).trans_lt
      (by rw [hPEc_real]; norm_num)

/-! ### Counterexample 3: Uncalibrated indifference-zone gap -/

private lemma measurable_natCeil : Measurable (Nat.ceil : ℝ → ℕ) :=
  measurable_to_countable' fun n ↦ by
    have heq : (Nat.ceil : ℝ → ℕ) ⁻¹' {n} =
        Set.Iic (n : ℝ) \ ⋃ m ∈ Finset.range n, Set.Iic (m : ℝ) := by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_Iic,
        ← Nat.ceil_le, Set.mem_iUnion, Finset.mem_range, not_exists]
      exact ⟨fun h ↦ ⟨h.le, fun _ _ _ ↦ by omega⟩,
        fun ⟨hle, hall⟩ ↦ le_antisymm hle <| by by_contra hlt; exact hall ⌈x⌉₊ (by omega) le_rfl⟩
    exact heq ▸ measurableSet_Iic.diff
      (Finset.measurableSet_biUnion (Finset.range n) fun _ _ ↦ measurableSet_Iic)

private lemma twoStageSampleMean_unit_shift {r₀ : ℕ} (hr₀ : 1 ≤ r₀) (h Δ : ℝ) (μ : Fin 2 → ℝ)
    (y : Fin 2 → ℕ → ℝ) (j : Fin 2) :
    ProbabilityTheory.twoStageSampleMean r₀ h Δ (fun _ : Fin 2 ↦ 1) (fun i r ↦ μ i + y i r) j =
      μ j + ProbabilityTheory.twoStageSampleMean r₀ h Δ (fun _ : Fin 2 ↦ 1) y j := by
  have hr₀_ne : (r₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1 : ∀ i : Fin 2, ProbabilityTheory.stageOneSampleMean r₀ (fun k r ↦ μ k + y k r) i =
      μ i + ProbabilityTheory.stageOneSampleMean r₀ y i := fun i ↦ by
    simp only [ProbabilityTheory.stageOneSampleMean_apply, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hr₀_ne]
  have hsSq : ProbabilityTheory.pooledWeightedSampleVar r₀ (fun _ : Fin 2 ↦ 1)
      (fun i r ↦ μ i + y i r) =
      ProbabilityTheory.pooledWeightedSampleVar r₀ (fun _ : Fin 2 ↦ 1) y := by
    simp only [PaperLib.ProbabilityTheory.pooledWeightedSampleVar_apply, hm1]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦
      congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
  rw [ProbabilityTheory.twoStageSampleMean_apply, ProbabilityTheory.twoStageSampleMean_apply, hsSq]
  set R := ProbabilityTheory.twoStageRepCount r₀ h Δ (fun _ : Fin 2 ↦ 1)
    (ProbabilityTheory.pooledWeightedSampleVar r₀ (fun _ : Fin 2 ↦ 1) y) j
  have hR_le := ProbabilityTheory.le_twoStageRepCount r₀ h Δ (fun _ : Fin 2 ↦ 1)
    (ProbabilityTheory.pooledWeightedSampleVar r₀ (fun _ : Fin 2 ↦ 1) y) j
  have hR_ne : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hR_ne]

/-- Counterexample showing that under `IsCommonVarNormalNoise`, even for `m = 1` where
`highQualitySet` is dominance-closed, no fixed two-stage configuration `(r₀, Δ, h)` with `r₀ ≥ 2`,
`Δ > 0`, and `h > 0` achieves the `(1 - α) * (1 - m * α)` retention bound across all continuous
objectives when the objective gap between subregions is positive but smaller than `Δ`: on `S =
{0, 1} ⊆ MixedSpace 0 1` (`B = 2`, `K = 1`, `δ = 1 / 2`, `α = 1 / 10`), some `η > 0` yields
retention probability strictly below `(1 - α) * (1 - α)`. -/
theorem counterexample_theorem2_zeroGap_twoStage {r₀ : ℕ} (hr₀ : 2 ≤ r₀) {Δ h : ℝ}
    (_hΔ : 0 < Δ) (_hh : 0 < h) :
    let S : Set (MixedSpace 0 1) := {p | p.snd 0 ∈ ({0, 1} : Set ℤ)}
    let σ₁ : Set (MixedSpace 0 1) := {p | p.snd 0 = 0}
    let σ₂ : Set (MixedSpace 0 1) := {p | p.snd 0 = 1}
    let P : Measure (Fin 2 × ℕ → ℝ) :=
      Measure.infinitePi (fun _ : Fin 2 × ℕ ↦ ProbabilityTheory.gaussianReal 0 1)
    ∃ η > 0,
      let f : MixedSpace 0 1 → Fin 1 → ℝ := fun p ↦ if p.snd 0 = 0 then ![0] else ![η]
      ∃ (x : Fin 2 → MixedSpace 0 1) (Y : Fin 1 → Fin 2 → ℕ → (Fin 2 × ℕ → ℝ) → ℝ),
        (1 / 2 : ℝ) ∈ Set.Ioo 0 1 ∧
        (1 / 10 : ℝ) ∈ Set.Ioo 0 1 ∧
        IsCompact S ∧
        0 < mixedRefMeasure 0 1 S ∧
        IsContinuousOnMixedSlices S f ∧
        IsSubregionPartition S [σ₁, σ₂] ∧
        IsProbabilityMeasure P ∧
        x 0 ∈ σ₁ ∧ x 1 ∈ σ₂ ∧
        ProbabilityTheory.HasLaw (fun _ : Fin 2 × ℕ → ℝ ↦ x 0) (uniformOnSubregion 0 1 σ₁) P ∧
        ProbabilityTheory.HasLaw (fun _ : Fin 2 × ℕ → ℝ ↦ x 1) (uniformOnSubregion 0 1 σ₂) P ∧
        highQualitySet 0 1 S f (1 / 2) = σ₁ ∧
        IsCommonVarNormalNoise P f x (fun _ ↦ 1) Y ∧
        let fHat : (Fin 2 × ℕ → ℝ) → MixedSpace 0 1 → Fin 1 → ℝ := fun ω p ℓ ↦
          ProbabilityTheory.twoStageSampleMean r₀ h Δ (fun _ : Fin 2 ↦ 1)
            (fun j r ↦ Y ℓ j r ω) (if p.snd 0 = 0 then 0 else 1)
        let S_seq : ℕ → (Fin 2 × ℕ → ℝ) → Finset (MixedSpace 0 1) :=
          fun _ ω ↦ nonDominatedSamples {x 0, x 1} (fHat ω)
        P.real {ω | ((S \ wrStepPrunedUnion (fun τ ↦ [τ]) (fun _ ↦ False)
            [σ₁, σ₂] (fun k ↦ S_seq k ω) 0) ∩ highQualitySet 0 1 S f (1 / 2)).Nonempty} <
          (1 - 1 / 10) * (1 - (1 : ℝ) * (1 / 10)) := by
  dsimp only
  let : DiscreteTopology (MixedSpace 0 1) := discreteTopology_mixed01
  let Ω := Fin 2 × ℕ → ℝ
  let P : Measure Ω := Measure.infinitePi (fun _ : Fin 2 × ℕ ↦ ProbabilityTheory.gaussianReal 0 1)
  let a : Fin 2 → ℝ := fun _ ↦ 1
  let M₀ : Ω → Fin 2 → ℝ :=
    fun ω j ↦ ProbabilityTheory.twoStageSampleMean r₀ h Δ a (fun i r ↦ ω (i, r)) j
  let W : Ω → ℝ := fun ω ↦ M₀ ω 0 - M₀ ω 1
  let sSqFun : Ω → ℝ :=
    fun ω ↦ ProbabilityTheory.pooledWeightedSampleVar r₀ a (fun i r ↦ ω (i, r))
  let RFun : Ω → ℕ := fun ω ↦ ProbabilityTheory.twoStageRepCount r₀ h Δ a (sSqFun ω) 0
  have hsSq_meas : Measurable sSqFun :=
    PaperLib.ProbabilityTheory.measurable_pooledWeightedSampleVar r₀ a
      fun j r ↦ measurable_pi_apply (j, r)
  have hRFun_meas : Measurable RFun := by
    simp only [RFun, ProbabilityTheory.twoStageRepCount_apply]
    exact measurable_const.max (measurable_natCeil.comp
      (((measurable_const.mul (measurable_const.mul (hsSq_meas.max measurable_const)))).div_const
        _))
  have hM₀_meas : ∀ j : Fin 2, Measurable (fun ω ↦ M₀ ω j) := fun j B hB ↦ by
    have heq : (fun ω ↦ M₀ ω j) ⁻¹' B =
        ⋃ m : ℕ, {ω | RFun ω = m} ∩
          (fun ω : Ω ↦ (m : ℝ)⁻¹ * ∑ r ∈ Finset.range m, ω (j, r)) ⁻¹' B := by
      ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred, M₀,
        RFun, ProbabilityTheory.twoStageSampleMean_apply, ProbabilityTheory.twoStageRepCount_apply,
        a]
      exact ⟨fun hm ↦ ⟨_, rfl, hm⟩, fun ⟨_, h1, h2⟩ ↦ h1.symm ▸ h2⟩
    rw [heq]; exact MeasurableSet.iUnion fun m ↦ (hRFun_meas (measurableSet_singleton m)).inter
      ((by fun_prop : Measurable fun ω : Ω ↦ (m : ℝ)⁻¹ * ∑ r ∈ Finset.range m, ω (j, r)) hB)
  have hW_meas : Measurable W := (hM₀_meas 0).sub (hM₀_meas 1)
  have hZ_indep : ProbabilityTheory.iIndepFun (fun p (ω : Ω) ↦ ω p) P :=
    ProbabilityTheory.iIndepFun_infinitePi fun _ ↦ measurable_id
  have hZ_law : ∀ p : Fin 2 × ℕ,
      ProbabilityTheory.HasLaw (fun ω : Ω ↦ ω p) (ProbabilityTheory.gaussianReal 0 1) P :=
    fun p ↦ (measurePreserving_eval_infinitePi
      (fun _ : Fin 2 × ℕ ↦ ProbabilityTheory.gaussianReal 0 1) p).hasLaw
  have hW_zero : P {ω | W ω = 0} = 0 := by
    have hsub : {ω : Ω | W ω = 0} ⊆
        ⋃ k : ℕ, {ω : Ω | ∑ r ∈ Finset.range (k + 1), (ω (0, r) - ω (1, r)) = 0} := by
      intro ω hω
      simp only [Set.mem_ofPred, W, M₀, ProbabilityTheory.twoStageSampleMean_apply,
        ProbabilityTheory.twoStageRepCount_apply, a] at hω
      set m := max r₀ ⌈1 * (h ^ 2 * max (sSqFun ω) 0) / Δ ^ 2⌉₊
      have hm_pos : 1 ≤ m := le_trans (by omega) (le_max_left r₀ _)
      rw [← mul_sub, mul_eq_zero] at hω
      have hdiff := hω.resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
      rw [← Finset.sum_sub_distrib] at hdiff
      exact Set.mem_iUnion.mpr ⟨m - 1, by rwa [Nat.sub_add_cancel hm_pos]⟩
    refine measure_mono_null hsub (measure_iUnion_null fun k ↦ ?_)
    let A : Set (Fin 2 × ℕ) := {(0, 0)}
    let B : Set (Fin 2 × ℕ) := Aᶜ
    have hind_AB := hZ_indep.indepFun_set A B disjoint_compl_right (fun p ↦ measurable_pi_apply p)
    have hne10 : ((1 : Fin 2), 0) ∈ B := by simp [B, A]
    have hne_Ico : ∀ r ∈ Finset.Ico 1 (k + 1),
        ((0 : Fin 2), r) ∈ B ∧ ((1 : Fin 2), r) ∈ B := fun r hr ↦ by
      have hr0 : r ≠ 0 := by linarith [Finset.mem_Ico.mp hr]
      simp [B, A, hr0]
    let ψ : (B → ℝ) → ℝ := fun v ↦ -v ⟨(1, 0), hne10⟩ +
      ∑ r ∈ (Finset.Ico 1 (k + 1)).attach,
        (v ⟨(0, r.1), (hne_Ico r.1 r.2).1⟩ - v ⟨(1, r.1), (hne_Ico r.1 r.2).2⟩)
    let rest : Ω → ℝ := fun ω ↦ ψ (fun b ↦ ω b.1)
    have hψ_m : Measurable ψ := (measurable_pi_apply _).neg.add
      (Finset.measurable_sum _ fun r _ ↦ (measurable_pi_apply _).sub (measurable_pi_apply _))
    have hind : ProbabilityTheory.IndepFun (fun ω : Ω ↦ ω (0, 0)) rest P := by
      have h00 : ((0 : Fin 2), 0) ∈ A := rfl
      exact hind_AB.comp (measurable_pi_apply (⟨((0 : Fin 2), 0), h00⟩ : A)) hψ_m
    have hrest_m : Measurable rest :=
      hψ_m.comp (Measurable.of_eval (f := fun (ω : Ω) (b : B) ↦ ω b.1)
        fun b ↦ measurable_pi_apply b.1)
    have hX_m : Measurable (fun ω : Ω ↦ ω (0, 0)) := measurable_pi_apply _
    have hprod : P.map (fun ω : Ω ↦ (ω (0, 0), rest ω)) =
        (ProbabilityTheory.gaussianReal 0 1).prod (P.map rest) := by
      rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
        hX_m.aemeasurable hrest_m.aemeasurable).mp hind, (hZ_law (0, 0)).map_eq]
    have heq_set : {ω : Ω | ∑ r ∈ Finset.range (k + 1), (ω (0, r) - ω (1, r)) = 0} =
        (fun ω : Ω ↦ (ω (0, 0), rest ω)) ⁻¹' {q : ℝ × ℝ | q.1 + q.2 = 0} := by
      ext ω
      have hIco : Finset.range (k + 1) = insert 0 (Finset.Ico 1 (k + 1)) := by
        ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      have hsplit : ∑ r ∈ Finset.range (k + 1), (ω (0, r) - ω (1, r)) = ω (0, 0) + rest ω := by
        rw [hIco, Finset.sum_insert (by simp)]; dsimp only [rest, ψ]
        rw [Finset.sum_attach (Finset.Ico 1 (k + 1)) (fun r ↦ ω (0, r) - ω (1, r))]; ring
      change ∑ r ∈ Finset.range (k + 1), (ω (0, r) - ω (1, r)) = 0 ↔ ω (0, 0) + rest ω = 0
      rw [hsplit]
    have hD_ms : MeasurableSet {q : ℝ × ℝ | q.1 + q.2 = 0} :=
      (isClosed_eq (continuous_fst.add continuous_snd) continuous_const).measurableSet
    rw [heq_set, ← Measure.map_apply (hX_m.prodMk hrest_m) hD_ms, hprod,
      Measure.prod_apply_symm hD_ms]
    have hslice : ∀ y : ℝ, (ProbabilityTheory.gaussianReal 0 1) {a : ℝ | a + y = 0} = 0 :=
      fun y ↦ by
        rw [show {a : ℝ | a + y = 0} = {-y} from Set.ext fun x ↦ add_eq_zero_iff_eq_neg,
          ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
          MeasureTheory.withDensity_apply _ (measurableSet_singleton (-y)),
          MeasureTheory.setLIntegral_measure_zero {-y} _ (MeasureTheory.measure_singleton (-y))]
    simp [hslice]
  let swapIdx : Fin 2 × ℕ ≃ Fin 2 × ℕ := Equiv.prodCongr (Equiv.swap 0 1) (Equiv.refl ℕ)
  let swapΩ : Ω → Ω := fun ω p ↦ ω (swapIdx p)
  have hswap_meas : Measurable swapΩ := Measurable.of_eval fun p ↦ measurable_pi_apply (swapIdx p)
  have hswap_map : P.map swapΩ = P := by
    rw [(iIndepFun_precomp_inj hZ_indep swapIdx.injective).map_fun_eq_infinitePi_map
      (fun p ↦ measurable_pi_apply (swapIdx p))]
    congr 1; funext p; exact (hZ_law (swapIdx p)).map_eq
  have hW_swap : ∀ ω : Ω, W (swapΩ ω) = - W ω := fun ω ↦ by
    have hsSq_sw : ProbabilityTheory.pooledWeightedSampleVar r₀ a (fun i r ↦ swapΩ ω (i, r)) =
        ProbabilityTheory.pooledWeightedSampleVar r₀ a (fun i r ↦ ω (i, r)) := by
      simp only [PaperLib.ProbabilityTheory.pooledWeightedSampleVar_apply, a]
      congr 1; exact Equiv.sum_comp (Equiv.swap (0 : Fin 2) 1) fun j ↦
        (1 : ℝ)⁻¹ * ∑ r ∈ Finset.range r₀,
          (ω (j, r) - ProbabilityTheory.stageOneSampleMean r₀ (fun i s ↦ ω (i, s)) j) ^ 2
    have hM0 : M₀ (swapΩ ω) 0 = M₀ ω 1 := by
      simp only [M₀, ProbabilityTheory.twoStageSampleMean_apply,
        ProbabilityTheory.twoStageRepCount_apply, hsSq_sw, a]; rfl
    have hM1 : M₀ (swapΩ ω) 1 = M₀ ω 0 := by
      simp only [M₀, ProbabilityTheory.twoStageSampleMean_apply,
        ProbabilityTheory.twoStageRepCount_apply, hsSq_sw, a]; rfl
    dsimp only [W]; rw [hM0, hM1]; ring
  have hW_pos_half : P.real {ω | 0 < W ω} = 1 / 2 := by
    have hm_pos : MeasurableSet {ω : Ω | 0 < W ω} := measurableSet_Ioi.preimage hW_meas
    have hm_neg : MeasurableSet {ω : Ω | W ω < 0} := measurableSet_Iio.preimage hW_meas
    have hm_zero : MeasurableSet {ω : Ω | W ω = 0} := (measurableSet_singleton 0).preimage hW_meas
    have hneg_eq : P.real {ω | W ω < 0} = P.real {ω | 0 < W ω} := by
      have hpre : swapΩ ⁻¹' {ω | 0 < W ω} = {ω | W ω < 0} := by
        ext ω; change 0 < W (swapΩ ω) ↔ W ω < 0; rw [hW_swap]; exact neg_pos
      rw [Measure.real, Measure.real, ← hpre, ← Measure.map_apply hswap_meas hm_pos, hswap_map]
    have hunion1 : ({ω : Ω | 0 < W ω} ∪ {ω | W ω < 0}) ∪ {ω | W ω = 0} = Set.univ := by
      ext ω; simp only [Set.mem_union, Set.mem_ofPred, Set.mem_univ, iff_true]
      rcases lt_trichotomy 0 (W ω) with h1 | h2 | h3
      · exact Or.inl (Or.inl h1)
      · exact Or.inr h2.symm
      · exact Or.inl (Or.inr h3)
    have hdisj1 : Disjoint {ω : Ω | 0 < W ω} {ω | W ω < 0} :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ by dsimp at h1 h2; linarith
    have hdisj2 : Disjoint ({ω : Ω | 0 < W ω} ∪ {ω | W ω < 0}) {ω | W ω = 0} :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ by
        dsimp at h2; rcases h1 with h1 | h1 <;> dsimp at h1 <;> linarith
    have h1 : P.real Set.univ = 1 := by simp [Measure.real]
    rw [← hunion1, measureReal_union hdisj2 hm_zero, measureReal_union hdisj1 hm_neg] at h1
    have hzw : P.real {ω | W ω = 0} = 0 := by simp [Measure.real, hW_zero]
    linarith
  have htend : Tendsto (fun k : ℕ ↦ P.real {ω | 1 / ((k : ℝ) + 1) < W ω}) atTop (𝓝 (1 / 2)) := by
    rw [← hW_pos_half, show {ω : Ω | 0 < W ω} = ⋃ k : ℕ, {ω | 1 / ((k : ℝ) + 1) < W ω} by
      ext ω; simp only [Set.mem_ofPred, Set.mem_iUnion]
      exact ⟨exists_nat_one_div_lt,
        fun ⟨k, hk⟩ ↦ (one_div_pos.mpr (Nat.cast_add_one_pos k)).trans hk⟩]
    exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp
      (MeasureTheory.tendsto_measure_iUnion_atTop fun i j hij ω (hω : 1 / ((i : ℝ) + 1) < W ω) ↦
        show 1 / ((j : ℝ) + 1) < W ω from
          lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by gcongr)) hω)
  obtain ⟨k₀, hk₀⟩ := (htend.eventually (Ioi_mem_nhds (by norm_num : (1 / 3 : ℝ) < 1 / 2))).exists
  let η : ℝ := 1 / ((k₀ : ℝ) + 1)
  have hη_pos : 0 < η := one_div_pos.mpr (Nat.cast_add_one_pos k₀)
  refine ⟨η, hη_pos, ?_⟩
  let S : Set (MixedSpace 0 1) := {p | p.snd 0 ∈ ({0, 1} : Set ℤ)}
  let σ₁ : Set (MixedSpace 0 1) := {p | p.snd 0 = 0}
  let σ₂ : Set (MixedSpace 0 1) := {p | p.snd 0 = 1}
  let f : MixedSpace 0 1 → Fin 1 → ℝ := fun p ↦ if p.snd 0 = 0 then ![0] else ![η]
  let x : Fin 2 → MixedSpace 0 1 := ![intPt 0, intPt 1]
  let Y : Fin 1 → Fin 2 → ℕ → Ω → ℝ := fun ℓ j r ω ↦ f (x j) ℓ + ω (j, r)
  refine ⟨x, Y, ?_⟩
  have hS_coe : S = {p | p.snd 0 ∈ (({0, 1} : Finset ℤ) : Set ℤ)} := by ext p; simp [S]
  have hpareto : Multiobjective.paretoSet S f = {intPt 0} := by
    ext p; rw [Multiobjective.mem_paretoSet_iff, Multiobjective.isEfficient_iff]
    simp only [Set.mem_singleton_iff]; constructor
    · rintro ⟨hpS, hnd⟩
      rcases hpS with h0 | h1
      · rw [← intPt_eta p, h0]
      · have hp1 : p.snd 0 = 1 := h1
        exact False.elim (hnd (intPt 0) (by simp [S]) (Pi.lt_def.mpr
          ⟨fun i ↦ by fin_cases i; simp [f, hp1, hη_pos.le], 0, by simp [f, hp1, hη_pos]⟩))
    · rintro rfl; refine ⟨by simp [S], fun q _ hlt ↦ ?_⟩
      have hle := (Pi.lt_def.mp hlt).1 0
      by_cases hq0 : q.snd 0 = 0
      · exact lt_irrefl _ ((by rw [← intPt_eta q, hq0] : q = intPt 0) ▸ hlt)
      · simp [f, hq0] at hle; linarith
  have hhq : highQualitySet 0 1 S f (1 / 2) = σ₁ := by
    have hσ₁_prob : (uniformOnSubregion 0 1 S).real σ₁ = 1 / 2 := by
      classical
      rw [Measure.real, hS_coe, uniformOnSubregion_01_finset]
      have hflt : (({0, 1} : Finset ℤ).filter fun n ↦ intPt n ∈ σ₁) = {0} := by
        ext n; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, σ₁,
          Set.mem_ofPred, intPt_snd]; omega
      rw [hflt]; norm_num
    have hd1 : frontierDist S f (intPt 1) = η := by
      rw [frontierDist_apply, hpareto, Set.image_singleton, csInf_singleton, Fin.sum_univ_one]
      simp only [f, intPt_snd, one_ne_zero, ↓reduceIte, Matrix.cons_val_zero, sub_zero]
      exact Real.sqrt_sq hη_pos.le
    have hsub0 : {p ∈ S | frontierDist S f p ≤ 0} = σ₁ := by
      ext p; refine ⟨fun ⟨hpS, hd⟩ ↦ ?_, fun hpσ ↦ ?_⟩
      · rcases hpS with h0 | h1; · exact h0
        rw [show p = intPt 1 by rw [← intPt_eta p, h1], hd1] at hd; linarith
      · rw [show p = intPt 0 by rw [← intPt_eta p, hpσ]]
        exact ⟨by simp [S], (frontierDist_eq_zero_of_mem_paretoSet (by rw [hpareto]; rfl)).le⟩
    have hq0 : qualityQuantile 0 1 S f (1 / 2) = 0 := by
      refine qualityQuantile_eq_zero_of_le (xStar := intPt 0) (by rw [hpareto]; rfl) ?_
      rw [show {p ∈ S | frontierDist S f p = 0} = σ₁ from Set.ext fun p ↦
        ⟨fun h ↦ hsub0 ▸ ⟨h.1, h.2.le⟩, fun h ↦
          let ⟨h1, h2⟩ := hsub0.symm ▸ h; ⟨h1, le_antisymm h2 (frontierDist_nonneg S f p)⟩⟩,
        hσ₁_prob]
    rw [highQualitySet_def, hq0, hsub0]
  let fHat : Ω → MixedSpace 0 1 → Fin 1 → ℝ := fun ω p ℓ ↦
    ProbabilityTheory.twoStageSampleMean r₀ h Δ (fun _ : Fin 2 ↦ 1)
      (fun j r ↦ Y ℓ j r ω) (if p.snd 0 = 0 then 0 else 1)
  let S_seq : ℕ → Ω → Finset (MixedSpace 0 1) :=
    fun _ ω ↦ nonDominatedSamples {x 0, x 1} (fHat ω)
  let E_η : Set Ω := {ω | η < W ω}
  have hsub_compl : {ω | ((S \ wrStepPrunedUnion (fun τ ↦ [τ]) (fun _ ↦ False)
      [σ₁, σ₂] (fun k ↦ S_seq k ω) 0) ∩ highQualitySet 0 1 S f (1 / 2)).Nonempty} ⊆ E_ηᶜ := by
    rintro ω ⟨z, hz_sdiff, hz_hq⟩ hωE; rw [hhq] at hz_hq
    refine hz_sdiff.2 (mem_wrStepPrunedUnion_iff.mpr ⟨σ₁, by simp, fun y hy hyσ₁ ↦ ?_, hz_hq⟩)
    rw [mem_nonDominatedSamples_iff] at hy
    have hy0 : y = intPt 0 := by rw [← intPt_eta y, hyσ₁]
    subst hy0
    have hf0 : fHat ω (intPt 0) 0 = M₀ ω 0 := by
      dsimp only [fHat, Y]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (by simp : (intPt 0).snd 0 = 0) h,
        twoStageSampleMean_unit_shift (by omega) h Δ (fun i ↦ f (x i) 0) (fun i r ↦ ω (i, r)) 0]
      simp [f, x, M₀, a]
    have hf1 : fHat ω (intPt 1) 0 = η + M₀ ω 1 := by
      dsimp only [fHat, Y]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by simp),
        twoStageSampleMean_unit_shift (by omega) h Δ (fun i ↦ f (x i) 0) (fun i r ↦ ω (i, r)) 1]
      simp [f, x, M₀, a]
    refine hy.2 (intPt 1) (by simp [x]) (Pi.lt_def.mpr ⟨fun i ↦ ?_, 0, ?_⟩)
    · fin_cases i
      change fHat ω (intPt 1) 0 ≤ fHat ω (intPt 0) 0
      rw [hf0, hf1]; dsimp [E_η, W] at hωE; linarith
    · change fHat ω (intPt 1) 0 < fHat ω (intPt 0) 0
      rw [hf0, hf1]; dsimp [E_η, W] at hωE; linarith
  have hcompl_lt : P.real E_ηᶜ < (1 - 1 / 10) * (1 - (1 : ℝ) * (1 / 10)) := by
    have hcompl_eq : P.real E_ηᶜ = 1 - P.real E_η := by
      have hmE : MeasurableSet E_η := measurableSet_Ioi.preimage hW_meas
      rw [Measure.real, prob_compl_eq_one_sub hmE,
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
      rfl
    dsimp [E_η, η] at hcompl_eq hk₀ ⊢; linarith
  have hS_comp : IsCompact S := by rw [hS_coe]; exact isCompact_mixed01_finset {0, 1}
  have hS_meas : 0 < mixedRefMeasure 0 1 S := by
    rw [hS_coe, mixedRefMeasure_01_finset]; norm_num
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    hS_comp, hS_meas, isContinuousOnMixedSlices_01 S f,
    isSubregionPartition_iff.mpr ⟨by ext p; simp,
      List.pairwise_cons.mpr ⟨fun _ h' ↦ List.mem_singleton.mp h' ▸
        Set.disjoint_left.mpr fun _ h0 h1 ↦ by dsimp [σ₁, σ₂] at h0 h1; omega, by simp⟩⟩,
    inferInstance, by simp [x], by simp [x],
    ⟨measurable_const.aemeasurable, by
      rw [Measure.map_const, measure_univ, one_smul, uniformOnSubregion_01_singleton]; rfl⟩,
    ⟨measurable_const.aemeasurable, by
      rw [Measure.map_const, measure_univ, one_smul, uniformOnSubregion_01_singleton]; rfl⟩,
    hhq,
    isCommonVarNormalNoise_iff.mpr ⟨fun _ ↦ one_pos, 1, zero_le_one, fun ℓ ↦
      ⟨hZ_indep.comp (fun p u ↦ f (x p.1) ℓ + u) fun _ ↦ measurable_const_add _,
        fun j r ↦ by simpa [Y, add_comm] using
          ProbabilityTheory.gaussianReal_const_add (hZ_law (j, r)) (f (x j) ℓ)⟩⟩,
    (measureReal_mono hsub_compl (measure_ne_top P _)).trans_lt hcompl_lt⟩

/-! ### Counterexample 4: Unseparated Pareto ties -/

private def bitSignSum {M : ℕ} (v : Fin M → Bool) : ℤ :=
  ∑ j : Fin M, if v j then 1 else -1

private lemma bitSignSum_odd_ne_zero (n : ℕ) (v : Fin ((2 * n + 1) ^ 2) → Bool) :
    bitSignSum v ≠ 0 := by
  have hrew : bitSignSum v =
      2 * (∑ j : Fin ((2 * n + 1) ^ 2), if v j then (1 : ℤ) else 0) - ((2 * n + 1) ^ 2 : ℤ) := by
    dsimp only [bitSignSum]
    have hterm : ∀ j : Fin ((2 * n + 1) ^ 2),
        (if v j then (1 : ℤ) else -1) = 2 * (if v j then (1 : ℤ) else 0) - 1 := fun j ↦ by
      cases v j <;> rfl
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; rfl
  have hodd : ((2 * n + 1 : ℤ) ^ 2) = 2 * (2 * (n : ℤ) ^ 2 + 2 * (n : ℤ)) + 1 := by ring
  intro h0; rw [hrew, hodd] at h0; omega

private lemma prob_bitSignSum_pos_and_neg (n : ℕ) :
    let M := (2 * n + 1) ^ 2
    let μ_M : Measure (Fin M → Bool) := Measure.pi fun _ ↦ uniformBool
    μ_M {v | 0 < bitSignSum v} = (2 : ℝ≥0∞)⁻¹ ∧ μ_M {v | bitSignSum v < 0} = (2 : ℝ≥0∞)⁻¹ := by
  intro M μ_M; classical
  let flip : (Fin M → Bool) → (Fin M → Bool) := fun v j ↦ !v j
  have hnot_map : uniformBool.map Bool.not = uniformBool := by
    ext s hs; simp only [uniformBool, Measure.map_apply (measurable_of_finite _) hs,
      smul_apply, add_apply, Measure.dirac_apply' _ (hs.preimage (measurable_of_finite _)),
      Measure.dirac_apply' _ hs]
    by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;>
      simp [ht, hf, Bool.not_true, Bool.not_false, add_comm]
  have hflip_law : ProbabilityTheory.HasLaw flip μ_M μ_M := by
    refine ProbabilityTheory.iIndepFun.hasLaw_pi (fun j ↦ ?_)
      ((ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id).comp
        (fun _ ↦ Bool.not) (fun _ ↦ measurable_of_finite _))
    refine ⟨(measurable_of_finite _).aemeasurable, ?_⟩
    have hcomp : (fun v : Fin M → Bool ↦ !v j) = Bool.not ∘ (fun v : Fin M → Bool ↦ v j) := rfl
    rw [hcomp, ← Measure.map_map (g := Bool.not) (f := fun v : Fin M → Bool ↦ v j)
        (measurable_of_finite _) (measurable_pi_apply j),
      (MeasureTheory.measurePreserving_eval (fun _ : Fin M ↦ uniformBool) j).map_eq, hnot_map]
  have hflip_sign : ∀ v : Fin M → Bool, bitSignSum (flip v) = - bitSignSum v := fun v ↦ by
    dsimp only [bitSignSum, flip]; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      by_cases hj : v j = true <;> simp [hj]
  have hpre : flip ⁻¹' {v | 0 < bitSignSum v} = {v | bitSignSum v < 0} := by
    ext v; simp only [Set.mem_preimage, Set.mem_ofPred, hflip_sign]; omega
  have heq : μ_M {v | bitSignSum v < 0} = μ_M {v | 0 < bitSignSum v} := by
    rw [← hpre, ← Measure.map_apply (measurable_of_finite _) (MeasurableSet.of_discrete),
      hflip_law.map_eq]
  have hunion : {v : Fin M → Bool | 0 < bitSignSum v} ∪ {v | bitSignSum v < 0} = Set.univ := by
    ext v; simp only [Set.mem_union, Set.mem_ofPred, Set.mem_univ, iff_true]
    have hne := bitSignSum_odd_ne_zero n v
    omega
  have hdisj : Disjoint {v : Fin M → Bool | 0 < bitSignSum v} {v | bitSignSum v < 0} :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by dsimp at h1 h2; omega
  have hsum_real : μ_M.real {v | 0 < bitSignSum v} + μ_M.real {v | bitSignSum v < 0} = 1 := by
    rw [← measureReal_union hdisj MeasurableSet.of_discrete, hunion]; simp [Measure.real]
  have heq_real : μ_M.real {v | bitSignSum v < 0} = μ_M.real {v | 0 < bitSignSum v} := by
    simp [Measure.real, heq]
  have hpos_real : μ_M.real {v | 0 < bitSignSum v} = 1 / 2 := by linarith
  have hpos_enn : μ_M {v | 0 < bitSignSum v} = (2 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ_M _), ← Measure.real, hpos_real]
    rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  exact ⟨hpos_enn, heq.trans hpos_enn⟩

/-- Counterexample showing that without strict objective separation `∀ y ∈ closure (S \ σ₁),
f y ≠ f z₀`, an unbranchable subregion `σ₁` containing a Pareto-optimal solution `z₀` can be pruned
infinitely often with probability `1` under all domain, continuity, uniform-sampling, bounded-noise,
and shrinking-ball assumptions of `MOPBnB(so)`: on `S = {0, 1} ⊆ MixedSpace 0 1` with `f ≡ 0`,
radii `r k = 1 / (k + 2)`, and centered Rademacher noise `± 1 / 2`, `σ₁ = {0}` enters the pruned
list infinitely often almost surely. -/
theorem counterexample_theorem3_unseparated_pareto :
    let S : Set (MixedSpace 0 1) := {p | p.snd 0 ∈ ({0, 1} : Set ℤ)}
    let σ₁ : Set (MixedSpace 0 1) := {p | p.snd 0 = 0}
    let σ₂ : Set (MixedSpace 0 1) := {p | p.snd 0 = 1}
    let f : MixedSpace 0 1 → Fin 1 → ℝ := fun _ ↦ ![0]
    let r : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
    let κ : ℕ → Type := fun k ↦ Fin 2 × Fin ((k + 1) ^ 2)
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (pts : ∀ k : ℕ, κ k → Ω → MixedSpace 0 1)
      (ε : ∀ k : ℕ, Fin 1 → κ k → Ω → ℝ) (z₀ : MixedSpace 0 1),
      z₀ ∈ σ₁ ∩ Multiobjective.paretoSet S f ∧
      (∃ y ∈ closure (S \ σ₁), f y = f z₀) ∧
      IsCompact S ∧
      0 < mixedRefMeasure 0 1 S ∧
      IsContinuousOnMixedSlices S f ∧
      IsSubregionPartition S [σ₁, σ₂] ∧
      IsPartitionBranching (fun τ : Set (MixedSpace 0 1) ↦ [τ]) (fun _ ↦ False) ∧
      (∀ k : ℕ, ProbabilityTheory.iIndepFun (pts k) P ∧
        ∀ p : κ k, ProbabilityTheory.HasLaw (pts k p)
          (uniformOnSubregion 0 1 (if p.1 = 0 then σ₁ else σ₂)) P) ∧
      (∀ (k : ℕ) (activeCount : ℕ) (i : Fin 2),
        soSubregionSampleTarget ((k + 1) ^ 2) 1 (k + 1) activeCount i ≤ (k + 1) ^ 2) ∧
      IsUniformlyBoundedStageNoise P ε ∧
      IsShrinkingBallSchedule P r pts z₀ ∧
      IsUniformShrinkingBallSchedule P r pts ∧
      let S_seq : ℕ → Ω → Finset (MixedSpace 0 1) := fun k ω ↦
        nonDominatedSamples (Finset.univ.image fun p : κ k ↦ pts k p ω)
          (fun z ℓ ↦ singleObsBallEstimate (r k) (fun p ↦ pts k p ω)
            (fun p ↦ f (pts k p ω) ℓ + ε k ℓ p ω) z)
      P {ω | ∃ᶠ k in atTop, σ₁ ∈ (mopbnbSoRunRegions (fun τ ↦ [τ]) (fun _ ↦ False)
          [σ₁, σ₂] [] (fun k ↦ S_seq k ω) k).2} = 1 ∧
      P {ω | ∀ᶠ k in atTop, σ₁ ∈ (mopbnbSoRunRegions (fun τ ↦ [τ]) (fun _ ↦ False)
          [σ₁, σ₂] [] (fun k ↦ S_seq k ω) k).1} = 0 := by
  dsimp only
  let : DiscreteTopology (MixedSpace 0 1) := discreteTopology_mixed01
  let S : Set (MixedSpace 0 1) := {p | p.snd 0 ∈ ({0, 1} : Set ℤ)}
  let σ₁ : Set (MixedSpace 0 1) := {p | p.snd 0 = 0}
  let σ₂ : Set (MixedSpace 0 1) := {p | p.snd 0 = 1}
  let f : MixedSpace 0 1 → Fin 1 → ℝ := fun _ ↦ ![0]
  let r : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
  let κ : ℕ → Type := fun k ↦ Fin 2 × Fin ((k + 1) ^ 2)
  let Ω := ∀ k : ℕ, (Fin 1 × κ k → Bool)
  let P : Measure Ω := radProb 1 κ
  let pts : ∀ k : ℕ, κ k → Ω → MixedSpace 0 1 :=
    fun _ p _ ↦ if p.1 = 0 then intPt 0 else intPt 1
  let ε : ∀ k : ℕ, Fin 1 → κ k → Ω → ℝ := radNoise (fun _ ↦ 1 / 2)
  refine ⟨Ω, inferInstance, P, inferInstance, pts, ε, intPt 0, ?_⟩
  have hS_coe : S = {p | p.snd 0 ∈ (({0, 1} : Finset ℤ) : Set ℤ)} := by ext p; simp [S]
  have hr_pos : ∀ k : ℕ, 0 < r k := fun k ↦ one_div_pos.mpr (by positivity)
  have hr_lt1 : ∀ k : ℕ, r k < 1 := fun k ↦ div_lt_one (by positivity) |>.mpr (by linarith)
  have hr_seq : IsShrinkingRadiusSeq r := by
    rw [isShrinkingRadiusSeq_iff]
    refine ⟨hr_pos, fun i j hij ↦ one_div_lt_one_div_of_lt (by positivity) (by
      exact_mod_cast Nat.add_lt_add_right hij 2), ?_⟩
    have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    exact ht.congr fun k ↦ by
      dsimp only [r, Function.comp_apply]
      rw [Nat.cast_add, Nat.cast_one, add_assoc]; norm_num
  have hball_iff : ∀ (k : ℕ) (b : Fin 2) (p : κ k) (ω : Ω),
      pts k p ω ∈ Metric.ball (if b = 0 then intPt 0 else intPt 1) (r k) ↔ p.1 = b := by
    intro k b p ω; rw [Metric.mem_ball, dist_mixed01]
    fin_cases b <;> rcases p with ⟨i, j⟩ <;> fin_cases i <;>
      simp [pts, hr_pos k, not_lt_of_ge (hr_lt1 k).le]
  have hball_cnt : ∀ (k : ℕ) (b : Fin 2) (ω : Ω),
      ∑ p : κ k, (Metric.ball (if b = 0 then intPt 0 else intPt 1) (r k)).indicator
        (1 : MixedSpace 0 1 → ℕ) (pts k p ω) = (k + 1) ^ 2 := fun k b ω ↦ by
    rw [Fintype.sum_prod_type]
    have hrow : ∀ i : Fin 2, ∑ j : Fin ((k + 1) ^ 2),
        (Metric.ball (if b = 0 then intPt 0 else intPt 1) (r k)).indicator
          (1 : MixedSpace 0 1 → ℕ) (pts k (i, j) ω) = if i = b then (k + 1) ^ 2 else 0 :=
      fun i ↦ by
        by_cases hib : i = b
        · subst hib; simp [Set.indicator_of_mem ((hball_iff k i (i, _) ω).mpr rfl)]
        · simp [hib, Set.indicator_of_notMem (mt (hball_iff k b (i, _) ω).mp hib)]
    simp_rw [hrow]; simp
  have hsched := shrinkingBallSchedules_of_sq (P := P) hr_seq
    (z₀ := intPt 0)
    (fun k ↦ by simp [κ, Fintype.card_prod]; nlinarith [Nat.one_le_two_pow (n := k)])
    (fun k ω ↦ (hball_cnt k 0 ω).ge)
    (fun k ω j ↦ by
      have heq : pts k j ω = if j.1 = 0 then intPt 0 else intPt 1 := rfl
      rw [heq]; exact (hball_cnt k j.1 ω).ge)
  let S_seq : ℕ → Ω → Finset (MixedSpace 0 1) := fun k ω ↦
    nonDominatedSamples (Finset.univ.image fun p : κ k ↦ pts k p ω)
      (fun z ℓ ↦ singleObsBallEstimate (r k) (fun p ↦ pts k p ω)
        (fun p ↦ f (pts k p ω) ℓ + ε k ℓ p ω) z)
  let st : Ω → ℕ → List (Set (MixedSpace 0 1)) × List (Set (MixedSpace 0 1)) :=
    fun ω k ↦ mopbnbSoRunRegions (fun τ ↦ [τ]) (fun _ ↦ False) [σ₁, σ₂] [] (fun n ↦ S_seq n ω) k
  have hpart_init : IsSubregionPartition S [σ₁, σ₂] := isSubregionPartition_iff.mpr
    ⟨by ext p; simp [S, σ₁, σ₂],
      List.pairwise_cons.mpr ⟨fun _ h' ↦ List.mem_singleton.mp h' ▸
        Set.disjoint_left.mpr fun _ h0 h1 ↦ by dsimp [σ₁, σ₂] at h0 h1; omega, by simp⟩⟩
  have hbranch_p : IsPartitionBranching (fun τ : Set (MixedSpace 0 1) ↦ [τ]) (fun _ ↦ False) :=
    isPartitionBranching_iff.mpr fun _ h ↦ False.elim h
  have hσ₁_mem_all : ∀ (ω : Ω) (k : ℕ), σ₁ ∈ (st ω k).1 ++ (st ω k).2 := fun ω k ↦ by
    induction k with
    | zero => simp [st]
    | succ k ih =>
      simp only [st, mopbnbSoRunRegions_succ, List.mem_append, mem_mopbnbSoStepRegions_fst_iff,
        mem_mopbnbSoStepRegions_snd_iff]
      by_cases hex : ∃ x ∈ S_seq k ω, x ∈ σ₁
      · exact Or.inl ⟨σ₁, List.mem_append.mp ih, hex,
          by rw [branchOrKeep_of_not_branchable _ not_false]; simp⟩
      · push Not at hex; exact Or.inr ⟨List.mem_append.mp ih, hex⟩
  let stageGood (n : ℕ) : Set (Fin 1 × κ (2 * n) → Bool) :=
    {w | 0 < bitSignSum (fun j ↦ w (0, (0, j))) ∧ bitSignSum (fun j ↦ w (0, (1, j))) < 0}
  have hstageGood_prob : ∀ n : ℕ,
      (Measure.pi fun _ : Fin 1 × κ (2 * n) ↦ uniformBool) (stageGood n) = 1 / 4 := fun n ↦ by
    classical
    let ν := Measure.pi fun _ : Fin 1 × κ (2 * n) ↦ uniformBool
    let M := (2 * n + 1) ^ 2
    let A0 : Set (Fin 1 × κ (2 * n)) := {q | q.2.1 = 0}
    let A1 : Set (Fin 1 × κ (2 * n)) := {q | q.2.1 = 1}
    have hdisj : Disjoint A0 A1 := Set.disjoint_left.mpr fun _ h0 h1 ↦ by dsimp [A0, A1] at *; omega
    have hind_coord := ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin 1 × κ (2 * n) ↦ uniformBool)
      fun _ ↦ aemeasurable_id
    have hind_01 := hind_coord.indepFun_set A0 A1 hdisj (fun q ↦ measurable_pi_apply q)
    let φ0 : (A0 → Bool) → (Fin M → Bool) := fun u j ↦ u ⟨(0, (0, j)), rfl⟩
    let φ1 : (A1 → Bool) → (Fin M → Bool) := fun u j ↦ u ⟨(0, (1, j)), rfl⟩
    have hind_proj : ProbabilityTheory.IndepFun
        (fun w : Fin 1 × κ (2 * n) → Bool ↦ fun j : Fin M ↦ w (0, (0, j)))
        (fun w : Fin 1 × κ (2 * n) → Bool ↦ fun j : Fin M ↦ w (0, (1, j))) ν :=
      hind_01.comp (measurable_of_finite φ0) (measurable_of_finite φ1)
    have hlaw0 : ProbabilityTheory.HasLaw
        (fun w : Fin 1 × κ (2 * n) → Bool ↦ fun j : Fin M ↦ w (0, (0, j)))
        (Measure.pi fun _ : Fin M ↦ uniformBool) ν :=
      ProbabilityTheory.iIndepFun.hasLaw_pi
        (fun j ↦ (MeasureTheory.measurePreserving_eval
          (fun _ : Fin 1 × κ (2 * n) ↦ uniformBool) (0, (0, j))).hasLaw)
        (iIndepFun_precomp_inj hind_coord fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).2)
    have hlaw1 : ProbabilityTheory.HasLaw
        (fun w : Fin 1 × κ (2 * n) → Bool ↦ fun j : Fin M ↦ w (0, (1, j)))
        (Measure.pi fun _ : Fin M ↦ uniformBool) ν :=
      ProbabilityTheory.iIndepFun.hasLaw_pi
        (fun j ↦ (MeasureTheory.measurePreserving_eval
          (fun _ : Fin 1 × κ (2 * n) ↦ uniformBool) (0, (1, j))).hasLaw)
        (iIndepFun_precomp_inj hind_coord fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).2)
    have hprod_map : ν.map (fun w ↦ (fun j : Fin M ↦ w (0, (0, j)),
        fun j : Fin M ↦ w (0, (1, j)))) =
        (Measure.pi fun _ : Fin M ↦ uniformBool).prod (Measure.pi fun _ : Fin M ↦ uniformBool) := by
      rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
        (measurable_of_finite _).aemeasurable (measurable_of_finite _).aemeasurable).mp hind_proj,
        hlaw0.map_eq, hlaw1.map_eq]
    have hpre : stageGood n = (fun w : Fin 1 × κ (2 * n) → Bool ↦
        (fun j : Fin M ↦ w (0, (0, j)), fun j : Fin M ↦ w (0, (1, j)))) ⁻¹'
        ({v : Fin M → Bool | 0 < bitSignSum v} ×ˢ {v : Fin M → Bool | bitSignSum v < 0}) := rfl
    rw [hpre, ← Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete,
      hprod_map, Measure.prod_prod, (prob_bitSignSum_pos_and_neg n).1,
      (prob_bitSignSum_pos_and_neg n).2, ← ENNReal.mul_inv (Or.inl two_ne_zero)
        (Or.inl ENNReal.ofNat_ne_top)]
    norm_num
  let E : ℕ → Set Ω := fun n ↦ {ω | ω (2 * n) ∈ stageGood n}
  have hE_compl_null : P ({ω : Ω | ∃ᶠ n in atTop, ω ∈ E n}ᶜ) = 0 := by
    classical
    have hrew : ({ω : Ω | ∃ᶠ n in atTop, ω ∈ E n}ᶜ) = ⋃ N : ℕ, ⋂ n ≥ N, (E n)ᶜ := by
      ext ω; simp [Filter.frequently_atTop]
    rw [hrew]; refine measure_iUnion_null fun N ↦ ?_
    have hind_even : ProbabilityTheory.iIndepFun (fun n (ω : Ω) ↦
        (decide (ω (2 * n) ∈ stageGood n) : Bool)) P := by
      let ev : ∀ k : ℕ, (Fin 1 × κ k → Bool) → Bool := fun k w ↦
        decide ((0 < bitSignSum (fun j : Fin ((k + 1) ^ 2) ↦ w (0, (0, j)))) ∧
          (bitSignSum (fun j : Fin ((k + 1) ^ 2) ↦ w (0, (1, j))) < 0))
      have hev_eq : (fun n (ω : Ω) ↦ ev (2 * n) (ω (2 * n))) =
          fun n (ω : Ω) ↦ decide (ω (2 * n) ∈ stageGood n) := rfl
      have hind_all : ProbabilityTheory.iIndepFun (fun k (ω : Ω) ↦ ev k (ω k)) P := by
        dsimp only [P, radProb]
        exact (ProbabilityTheory.iIndepFun_infinitePi
          (X := fun k (x : Fin 1 × κ k → Bool) ↦ x)
          (P := fun k ↦ Measure.pi fun _ : Fin 1 × κ k ↦ uniformBool)
          fun _ ↦ measurable_id).comp ev (fun _ ↦ measurable_of_finite _)
      rw [← hev_eq]
      exact iIndepFun_precomp_inj hind_all (fun a b (h : 2 * a = 2 * b) ↦ by omega)
    have hle_pow : ∀ K : ℕ, P (⋂ n ≥ N, (E n)ᶜ) ≤ (3 / 4 : ℝ≥0∞) ^ K := fun K ↦ by
      have hsub : (⋂ n ≥ N, (E n)ᶜ) ⊆ ⋂ m ∈ Finset.range K, (E (N + m))ᶜ := by
        intro ω hω; simp only [Set.mem_iInter, Finset.mem_range] at hω ⊢
        exact fun m _ ↦ hω (N + m) (Nat.le_add_right N m)
      refine (measure_mono hsub).trans_eq ?_
      have hpre_f : ∀ n : ℕ, (E n)ᶜ = (fun ω : Ω ↦
          (decide (ω (2 * n) ∈ stageGood n) : Bool)) ⁻¹' {false} := by
        intro n; ext ω; simp [E]
      have hinter_eq : (⋂ m ∈ Finset.range K, (E (N + m))ᶜ) =
          ⋂ n ∈ (Finset.range K).image (N + ·), (fun ω : Ω ↦
            (decide (ω (2 * n) ∈ stageGood n) : Bool)) ⁻¹' {false} := by
        ext ω; simp [hpre_f]
      rw [hinter_eq, ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind_even
        ((Finset.range K).image (N + ·)) (fun _ _ ↦ measurableSet_singleton false),
        Finset.prod_image (fun _ _ _ _ h ↦ Nat.add_left_cancel h)]
      have hterm : ∀ m : ℕ, P ((fun ω : Ω ↦
          (decide (ω (2 * (N + m)) ∈ stageGood (N + m)) : Bool)) ⁻¹' {false}) = 3 / 4 := fun m ↦ by
        rw [← hpre_f (N + m)]
        have hmp := measurePreserving_eval_infinitePi
          (fun k ↦ Measure.pi fun _ : Fin 1 × κ k ↦ uniformBool) (2 * (N + m))
        have hEn : P (E (N + m)) = 1 / 4 := by
          change P (Function.eval (2 * (N + m)) ⁻¹' stageGood (N + m)) = 1 / 4
          dsimp only [P, radProb]
          rw [hmp.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet, hstageGood_prob]
        have hEn_ms : MeasurableSet (E (N + m)) :=
          MeasurableSet.of_discrete.preimage (measurable_pi_apply _)
        rw [prob_compl_eq_one_sub hEn_ms, hEn]
        exact ENNReal.sub_eq_of_eq_add (by norm_num)
          (by rw [← ENNReal.add_div, show (3 : ℝ≥0∞) + 1 = 4 by norm_num,
            ENNReal.div_self (by norm_num) (by norm_num)])
      simp [hterm]
    have hlt_34 : (3 / 4 : ℝ≥0∞) < 1 := by
      rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      norm_num
    exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt_34)
      (Filter.Eventually.of_forall hle_pow)) (by positivity)
  have hpruned_on_E : ∀ (ω : Ω) (n : ℕ), ω ∈ E n →
      σ₁ ∈ (st ω (2 * n + 1)).2 ∧ σ₁ ∉ (st ω (2 * n + 1)).1 := by
    intro ω n hω
    let k := 2 * n
    have hfHat_val : ∀ b : Fin 2, singleObsBallEstimate (r k) (fun p ↦ pts k p ω)
        (fun p ↦ f (pts k p ω) 0 + ε k 0 p ω) (if b = 0 then intPt 0 else intPt 1) =
        ((bitSignSum (fun j ↦ ω k (0, (b, j))) : ℝ) / 2) / (((k + 1) ^ 2 : ℕ) : ℝ) := fun b ↦ by
      classical
      rw [singleObsBallEstimate_eq_filter_div (hr_pos k)]
      let embB : Fin ((k + 1) ^ 2) ↪ κ k :=
        ⟨fun j ↦ (b, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩
      have hemb : ∀ j, embB j = (b, j) := fun _ ↦ rfl
      have hflt : (Finset.univ.filter fun p : κ k ↦
          pts k p ω ∈ Metric.ball (if b = 0 then intPt 0 else intPt 1) (r k)) =
          Finset.univ.map embB := by
        ext ⟨i, j⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, embB]
        rw [hball_iff k b (i, j) ω]
        exact ⟨fun h ↦ ⟨j, h ▸ rfl⟩, fun ⟨j', hj'⟩ ↦ by cases hj'; rfl⟩
      rw [hflt, Finset.card_map, Finset.card_univ, Fintype.card_fin, Finset.sum_map]
      congr 1; simp only [f, Matrix.cons_val_zero, zero_add, ε, radNoise, bitSignSum, Int.cast_sum,
        Finset.sum_div, hemb]
      exact Finset.sum_congr rfl fun j _ ↦ by
        by_cases hj : ω k (0, (b, j)) = true
        · simp [hj]
        · simp [hj]; norm_num
    have hlt_est : singleObsBallEstimate (r k) (fun p ↦ pts k p ω)
        (fun p ↦ f (pts k p ω) 0 + ε k 0 p ω) (intPt 1) <
        singleObsBallEstimate (r k) (fun p ↦ pts k p ω)
          (fun p ↦ f (pts k p ω) 0 + ε k 0 p ω) (intPt 0) := by
      have h0 := hfHat_val 0; have h1 := hfHat_val 1
      simp only [↓reduceIte, one_ne_zero] at h0 h1
      rw [h0, h1]
      have hb0 : (0 : ℝ) < (bitSignSum (fun j ↦ ω k (0, (0, j))) : ℝ) := by exact_mod_cast hω.1
      have hb1 : (bitSignSum (fun j ↦ ω k (0, (1, j))) : ℝ) < 0 := by exact_mod_cast hω.2
      have hden : (0 : ℝ) < (((k + 1) ^ 2 : ℕ) : ℝ) := by positivity
      exact div_lt_div_of_pos_right (by linarith) hden
    have hdisj_S : ∀ x ∈ S_seq k ω, x ∉ σ₁ := by
      intro x hx hxσ₁
      rw [mem_nonDominatedSamples_iff] at hx
      have hx0 : x = intPt 0 := by rw [← intPt_eta x, hxσ₁]
      subst hx0
      have h1_mem : intPt 1 ∈ Finset.univ.image (fun p : κ k ↦ pts k p ω) :=
        Finset.mem_image.mpr ⟨(1, ⟨0, by positivity⟩), Finset.mem_univ _, by simp [pts]⟩
      exact hx.2 (intPt 1) h1_mem (Pi.lt_def.mpr
        ⟨fun i ↦ by fin_cases i; exact hlt_est.le, 0, hlt_est⟩)
    have hpr : σ₁ ∈ (st ω (k + 1)).2 := by
      simp only [st, mopbnbSoRunRegions_succ, mem_mopbnbSoStepRegions_snd_iff]
      exact ⟨hσ₁_mem_all ω k, hdisj_S⟩
    refine ⟨hpr, fun hact ↦ ?_⟩
    have hpart_k1 := (mopbnbSoRunRegions_sdiff_subset_unpruned hpart_init hbranch_p
      (fun m ↦ S_seq m ω) (k + 1)).1
    rw [isSubregionPartition_iff, List.pairwise_append] at hpart_k1
    exact Set.disjoint_left.mp (hpart_k1.2.2.2 σ₁ hact σ₁ hpr) (by simp [σ₁] : intPt 0 ∈ σ₁)
      (by simp [σ₁] : intPt 0 ∈ σ₁)
  have hfreq_sub : {ω : Ω | ∃ᶠ n in atTop, ω ∈ E n} ⊆ {ω : Ω | ∃ᶠ k in atTop, σ₁ ∈ (st ω k).2} := by
    intro ω hω; rw [Set.mem_ofPred_eq, Filter.frequently_atTop] at hω ⊢
    intro N; obtain ⟨n, hn, hωn⟩ := hω N
    exact ⟨2 * n + 1, by omega, (hpruned_on_E ω n hωn).1⟩
  have hev_sub : {ω : Ω | ∀ᶠ k in atTop, σ₁ ∈ (st ω k).1} ⊆ {ω : Ω | ∃ᶠ n in atTop, ω ∈ E n}ᶜ := by
    intro ω hω hfreq
    rw [Set.mem_ofPred_eq, Filter.eventually_atTop] at hω
    rw [Set.mem_ofPred_eq, Filter.frequently_atTop] at hfreq
    obtain ⟨N, hN⟩ := hω; obtain ⟨n, hn, hωn⟩ := hfreq N
    exact (hpruned_on_E ω n hωn).2 (hN (2 * n + 1) (by omega))
  have hS_comp : IsCompact S := by rw [hS_coe]; exact isCompact_mixed01_finset {0, 1}
  have hS_meas : 0 < mixedRefMeasure 0 1 S := by
    rw [hS_coe, mixedRefMeasure_01_finset]; norm_num
  refine ⟨⟨by simp, Multiobjective.mem_paretoSet_iff.mpr
      (Multiobjective.isEfficient_iff.mpr ⟨by simp, fun _ _ hlt ↦ lt_irrefl _ hlt⟩)⟩,
    ⟨intPt 1, subset_closure ⟨by simp, by simp⟩, rfl⟩,
    hS_comp, hS_meas, isContinuousOnMixedSlices_01 S f,
    hpart_init, hbranch_p,
    fun k ↦ ⟨ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun T sets _ ↦ by
      let ω₀ : Ω := fun _ _ ↦ false
      by_cases hall : ∀ p ∈ T, pts k p ω₀ ∈ sets p
      · have h1 : ∀ p ∈ T, pts k p ⁻¹' sets p = Set.univ := fun p hp ↦
          Set.eq_univ_of_forall fun _ ↦ hall p hp
        have hinter_u : (⋂ p ∈ T, pts k p ⁻¹' sets p) = Set.univ :=
          Set.eq_univ_of_forall fun ω ↦ Set.mem_iInter₂.mpr fun p hp ↦ hall p hp
        rw [hinter_u, measure_univ, Finset.prod_congr rfl fun p hp ↦ by rw [h1 p hp, measure_univ],
          Finset.prod_const_one]
      · push Not at hall; rcases hall with ⟨p₀, hp₀, hnot⟩
        have h0 : pts k p₀ ⁻¹' sets p₀ = ∅ := Set.eq_empty_of_forall_notMem fun _ ↦ hnot
        have hinter0 : (⋂ p ∈ T, pts k p ⁻¹' sets p) = ∅ :=
          Set.eq_empty_of_subset_empty ((Set.biInter_subset_of_mem hp₀).trans_eq h0)
        rw [hinter0, measure_empty, eq_comm]
        exact Finset.prod_eq_zero hp₀ (by rw [h0, measure_empty]),
      fun p ↦ by
        rcases p with ⟨i, j⟩; fin_cases i
        · exact ⟨measurable_const.aemeasurable, by
            rw [Measure.map_const, measure_univ, one_smul]; dsimp [pts, σ₁]
            exact (uniformOnSubregion_01_singleton 0).symm⟩
        · exact ⟨measurable_const.aemeasurable, by
            rw [Measure.map_const, measure_univ, one_smul]; dsimp [pts, σ₂]
            exact (uniformOnSubregion_01_singleton 1).symm⟩⟩,
    fun k activeCount _ ↦ by
      rw [soSubregionSampleTarget_apply]; split_ifs
      · exact le_rfl
      · nlinarith,
    isUniformlyBoundedStageNoise_rad (fun _ ↦ by norm_num),
    hsched.1, hsched.2, ?_, measure_mono_null hev_sub hE_compl_null⟩
  have hfreq_ae : ∀ᵐ ω ∂P, ∃ᶠ k in atTop, σ₁ ∈ (st ω k).2 :=
    (ae_iff.mpr hE_compl_null).mono fun ω hω ↦ hfreq_sub hω
  exact le_antisymm prob_le_one <| by
    have h0 : P {ω : Ω | ∃ᶠ k in atTop, σ₁ ∈ (st ω k).2}ᶜ = 0 := ae_iff.mp hfreq_ae
    calc (1 : ℝ≥0∞) = P ({ω : Ω | ∃ᶠ k in atTop, σ₁ ∈ (st ω k).2} ∪
          {ω : Ω | ∃ᶠ k in atTop, σ₁ ∈ (st ω k).2}ᶜ) := by rw [Set.union_compl_self, measure_univ]
      _ ≤ P {ω : Ω | ∃ᶠ k in atTop, σ₁ ∈ (st ω k).2} +
            P {ω : Ω | ∃ᶠ k in atTop, σ₁ ∈ (st ω k).2}ᶜ := measure_union_le _ _
      _ = P {ω : Ω | ∃ᶠ k in atTop, σ₁ ∈ (st ω k).2} := by rw [h0, add_zero]

end Papers.arxiv_2506_04554
