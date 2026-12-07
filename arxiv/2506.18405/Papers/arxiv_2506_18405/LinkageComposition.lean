module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind Rameshwar, Anshoo Tandon,
   "$(\ell,δ)$-Diversity: Linkage-Robustness via a Composition Theorem", arXiv:2506.18405 (v2),
   https://arxiv.org/abs/2506.18405. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Papers.arxiv_2506_18405.Mechanism
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Post-Linkage $(\ell,\delta)$-Diversity Composition Theorem

This module formalizes the degradation of approximate $(\ell,\delta)$-diversity upon adversarial
linkage across $t$ anonymized datasets in `arXiv:2506.18405v2`, establishing linear
$(\ell, t\delta)$-diversity composition under arbitrary marginal-preserving couplings,
independent dataset sampling, and common-user couplings, together with a standing-assumption
variant requiring no separate $p < 1$ hypothesis and a non-degenerate common-user linkage
witness. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2506.18405».postLinkageClass_eq_part_of_classes_eq`,
  `Papers.«arxiv-2506.18405».postLinkage_same_or_disjoint_of_classes_eq`: equality and
  disjointness of post-linkage equivalence classes under a shared partition `Qbar`.
* `Papers.«arxiv-2506.18405».thm_linkage_l_delta_diverse`,
  `Papers.«arxiv-2506.18405».thm_linkage_of_nontrivial`,
  `Papers.«arxiv-2506.18405».thm_linkage_independent`: post-linkage $(\ell, t\delta)$-diversity
  composition under marginal-preserving couplings, full-support nontrivial sensitive marginals,
  and independent $t$-dataset sampling.
* `Papers.«arxiv-2506.18405».commonUserCoupledPMF`,
  `Papers.«arxiv-2506.18405».map_eval_commonUserCoupledPMF`,
  `Papers.«arxiv-2506.18405».hasCommonUser_of_mem_support_commonUserCoupledPMF`,
  `Papers.«arxiv-2506.18405».thm_linkage_commonUserCoupled`: coupled $t$-dataset law enforcing
  `HasCommonUser` on every supported realization with exact `PMF.iidPMF` marginals.
* `Papers.«arxiv-2506.18405».exists_nondegenerate_commonUser_linkage_witness`: concrete
  non-degenerate two-class partition witness on `Fin 4 × Fin 3`.

## Source correspondence

* `approx-anon.tex` (`sec:approx`, `lem:linkage-l-div`) in `arXiv:2506.18405v2`.
-/

public section

namespace Papers.arxiv_2506_18405

open scoped BigOperators ENNReal

/-! ### Shared-partition post-linkage equivalence classes -/

private lemma toOuterMeasure_ne_top {α : Type*} (μ : PMF α) (E : Set α) :
    μ.toOuterMeasure E ≠ ⊤ := by
  rw [PMF.toOuterMeasure_apply]; exact PMF.tsum_indicator_ne_top μ E

private lemma toOuterMeasure_compl_toReal {α : Type*} (μ : PMF α) (E : Set α) :
    (μ.toOuterMeasure E).toReal = 1 - (μ.toOuterMeasure Eᶜ).toReal := by
  have hsum : μ.toOuterMeasure E + μ.toOuterMeasure Eᶜ = 1 := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply,
      ← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
    have hpt : ∀ x, E.indicator μ x + Eᶜ.indicator μ x = μ x :=
      fun x ↦ congr_fun (Set.indicator_self_add_compl E μ) x
    simp_rw [hpt]; exact PMF.tsum_coe μ
  have hreal := congr_arg ENNReal.toReal hsum
  rw [ENNReal.toReal_add (toOuterMeasure_ne_top μ E) (toOuterMeasure_ne_top μ Eᶜ),
    ENNReal.toReal_one] at hreal
  linarith

private lemma toOuterMeasure_mono_toReal {α : Type*} (μ : PMF α) {E₁ E₂ : Set α} (h : E₁ ⊆ E₂) :
    (μ.toOuterMeasure E₁).toReal ≤ (μ.toOuterMeasure E₂).toReal :=
  ENNReal.toReal_mono (toOuterMeasure_ne_top μ E₂) (μ.toOuterMeasure.mono h)

private lemma toOuterMeasure_biUnion_finset_toReal_le {α ι : Type*} (μ : PMF α)
    (s : Finset ι) (E : ι → Set α) :
    (μ.toOuterMeasure (⋃ i ∈ s, E i)).toReal ≤ ∑ i ∈ s, (μ.toOuterMeasure (E i)).toReal := by
  have htop : (∑ i ∈ s, μ.toOuterMeasure (E i)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ ↦ toOuterMeasure_ne_top μ (E i)
  exact (ENNReal.toReal_mono htop
    (MeasureTheory.measure_biUnion_finset_le (μ := μ.toOuterMeasure) s E)).trans_eq
    (ENNReal.toReal_sum fun i _ ↦ toOuterMeasure_ne_top μ (E i))

/-- When all $t$ anonymized datasets share the same equivalence-class partition `Qbar`, the
post-linkage equivalence class of `q` equals `Qbar.part q`. -/
theorem postLinkageClass_eq_part_of_classes_eq {Q S : Type*} [Fintype Q] [DecidableEq Q]
    {t : ℕ} [NeZero t] {Dbar : Fin t → AnonymizedDataset Q S}
    {Qbar : Finpartition (Finset.univ : Finset Q)}
    (hclasses : ∀ i : Fin t, (Dbar i).classes = Qbar) (q : Q) :
    postLinkageClass Dbar q = Qbar.part q := by
  ext x; rw [mem_postLinkageClass_iff]; simp_rw [hclasses]; exact ⟨fun h ↦ h 0, fun hx _ ↦ hx⟩

/-- When all $t$ anonymized datasets share the partition `Qbar`, two quasi-identifiers `q₁, q₂`
lying in the same `Qbar` part yield identical post-linkage classes, counts, linkage sets,
attribute counts, and active target-dataset counts, whereas distinct `Qbar` parts yield disjoint
post-linkage classes. -/
theorem postLinkage_same_or_disjoint_of_classes_eq {Q S : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype S] {t : ℕ} [NeZero t] {Dbar : Fin t → AnonymizedDataset Q S}
    {Qbar : Finpartition (Finset.univ : Finset Q)}
    (hclasses : ∀ i : Fin t, (Dbar i).classes = Qbar) (q₁ q₂ : Q) :
    (Qbar.part q₁ = Qbar.part q₂ →
      postLinkageClass Dbar q₁ = postLinkageClass Dbar q₂ ∧
        postLinkageCount Dbar q₁ = postLinkageCount Dbar q₂ ∧
        linkageSet Dbar q₁ = linkageSet Dbar q₂ ∧
        postLinkageAttrCount Dbar q₁ = postLinkageAttrCount Dbar q₂ ∧
        (targetPostLinkageDataset Dbar q₁).count (postLinkageClass Dbar q₁) =
          (targetPostLinkageDataset Dbar q₂).count (postLinkageClass Dbar q₂)) ∧
      (Qbar.part q₁ ≠ Qbar.part q₂ →
        Disjoint (postLinkageClass Dbar q₁) (postLinkageClass Dbar q₂)) := by
  refine ⟨fun hpart ↦ ?_, fun hne ↦ ?_⟩
  · have hcls : postLinkageClass Dbar q₁ = postLinkageClass Dbar q₂ := by
      rw [postLinkageClass_eq_part_of_classes_eq hclasses,
        postLinkageClass_eq_part_of_classes_eq hclasses, hpart]
    have hcnt : postLinkageCount Dbar q₁ = postLinkageCount Dbar q₂ := by
      ext s; refine postLinkageCount_eq_of_same_parts Dbar (fun j ↦ ?_) s; rw [hclasses, hpart]
    refine ⟨hcls, hcnt, by rw [linkageSet_def, linkageSet_def, hcnt],
      by rw [postLinkageAttrCount_def, postLinkageAttrCount_def, hcnt], ?_⟩
    ext s; rw [targetPostLinkageDataset_count_self, targetPostLinkageDataset_count_self, hcnt]
  · rw [postLinkageClass_eq_part_of_classes_eq hclasses,
      postLinkageClass_eq_part_of_classes_eq hclasses]
    exact Qbar.disjoint (Qbar.part_mem.mpr (Finset.mem_univ q₁))
      (Qbar.part_mem.mpr (Finset.mem_univ q₂)) hne

/-! ### Linear $(\ell, t\delta)$-diversity composition under linkage -/

/-- Composition theorem for linkage across $t$ datasets: under any joint sample distribution `μ`
whose $t$ dataset marginals each follow `PMF.iidPMF N P` at mechanism sample size, (1) the
$t$-tuple of anonymized datasets obeys collection $(\ell, t\delta)$-diversity, (2) every
quasi-identifier has at least $\ell$ distinct post-linkage sensitive attributes simultaneously
with probability at least $1 - t\delta$, and (3) the overall post-linkage dataset obeys
$(\ell, t\delta)$-diversity. -/
theorem thm_linkage_l_delta_diverse {Q S : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    [Fintype S] {t N : ℕ} [NeZero t] (P : PMF (Q × S)) {l : ℕ} (hl₁ : 1 ≤ l)
    (hl₂ : l ≤ Fintype.card S) {δ : ℝ} (hδ₀ : 0 < δ) {p : ℝ} (hp₀ : 0 < p)
    (hp : p ≤ sortedMarginalProb P l) (hp₁ : p < 1)
    {Qbar : Finpartition (Finset.univ : Finset Q)} (hQbar : IsAdmissiblePartition P l p Qbar)
    (hN : mechSampleThreshold P l p δ ≤ (N : ℝ)) {μ : PMF (Fin t → Fin N → Q × S)}
    (hmarg : ∀ i : Fin t, μ.map (fun X ↦ X i) = PMF.iidPMF N P) :
    IsApproxCollectionLDiverse (μ.map fun X i ↦ anonymizeSamples (X i) Qbar) l ((t : ℝ) * δ) ∧
      1 - (t : ℝ) * δ ≤ (μ.toOuterMeasure {X : Fin t → Fin N → Q × S |
        ∀ q : Q, l ≤ postLinkageAttrCount (fun i ↦ anonymizeSamples (X i) Qbar) q}).toReal ∧
      IsApproxLDiverse
        (μ.map fun X ↦ overallPostLinkage fun i ↦ anonymizeSamples (X i) Qbar) l ((t : ℝ) * δ) := by
  let Bad₁ : Set (Fin N → Q × S) :=
    {Y | ∃ qbar ∈ Qbar.parts, ∃ s ∈ topHeavySensAttrs P p qbar l, sampleClassCount Y qbar s = 0}
  let Good : Set (Fin t → Fin N → Q × S) := {X | ∀ i : Fin t, X i ∉ Bad₁}
  have hGood_prob : 1 - (t : ℝ) * δ ≤ (μ.toOuterMeasure Good).toReal := by
    have hcompl_eq : Goodᶜ = ⋃ i ∈ (Finset.univ : Finset (Fin t)), {X | X i ∈ Bad₁} := by
      ext X; simp [Good]
    have hbad_le : (μ.toOuterMeasure Goodᶜ).toReal ≤ (t : ℝ) * δ := calc
      (μ.toOuterMeasure Goodᶜ).toReal
        = (μ.toOuterMeasure (⋃ i ∈ (Finset.univ : Finset (Fin t)), {X | X i ∈ Bad₁})).toReal := by
            rw [hcompl_eq]
      _ ≤ ∑ i : Fin t, (μ.toOuterMeasure {X | X i ∈ Bad₁}).toReal :=
            toOuterMeasure_biUnion_finset_toReal_le μ Finset.univ _
      _ = ∑ _i : Fin t, ((PMF.iidPMF N P).toOuterMeasure Bad₁).toReal :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [show {X : Fin t → Fin N → Q × S | X i ∈ Bad₁} = (fun X ↦ X i) ⁻¹' Bad₁ from rfl,
                ← PMF.toOuterMeasure_map_apply, hmarg i]
      _ ≤ ∑ _i : Fin t, δ := Finset.sum_le_sum fun _ _ ↦
            prob_exists_missing_topHeavy_le P hl₁ hl₂ hδ₀ hp₀ hp hp₁ hQbar hN
      _ = (t : ℝ) * δ := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [toOuterMeasure_compl_toReal]; linarith
  have hcoll :
      IsApproxCollectionLDiverse
        (μ.map fun X i ↦ anonymizeSamples (X i) Qbar) l ((t : ℝ) * δ) := by
    rw [isApproxCollectionLDiverse_def, PMF.toOuterMeasure_map_apply]
    refine hGood_prob.trans (toOuterMeasure_mono_toReal μ fun X hX i ↦ ?_)
    exact isLDiverse_anonymizeSamples_of_topHeavy P hl₁ hl₂ hQbar (by simpa [Bad₁] using hX i)
  have hGood_sub_attr : Good ⊆ {X : Fin t → Fin N → Q × S |
      ∀ q : Q, l ≤ postLinkageAttrCount (fun i ↦ anonymizeSamples (X i) Qbar) q} := by
    intro X hX q
    let qbar := Qbar.part q
    have hqbar : qbar ∈ Qbar.parts := Qbar.part_mem.mpr (Finset.mem_univ q)
    rw [postLinkageAttrCount_def, distinctSensCount_def,
      ← card_topHeavySensAttrs_of_le P p qbar (isAdmissiblePartition_iff.mp hQbar qbar hqbar)]
    refine Finset.card_le_card fun s hs ↦ ?_
    rw [mem_distinctSensAttrs_iff, postLinkageCount_pos_iff]; intro i
    have hXi : ∀ qbar' ∈ Qbar.parts, ∀ s' ∈ topHeavySensAttrs P p qbar' l,
        sampleClassCount (X i) qbar' s' ≠ 0 := by simpa [Bad₁] using hX i
    simp only [anonymizeSamples_classes]
    rw [anonymizeSamples_count_eq_sampleClassCount (X i) hqbar]
    exact Nat.pos_of_ne_zero (hXi qbar hqbar s hs)
  have hattr_prob := hGood_prob.trans (toOuterMeasure_mono_toReal μ hGood_sub_attr)
  refine ⟨hcoll, hattr_prob, ?_⟩
  rw [isApproxLDiverse_iff, PMF.toOuterMeasure_map_apply]
  refine hattr_prob.trans (toOuterMeasure_mono_toReal μ fun X hX ↦ ?_)
  let Dbar := fun i : Fin t ↦ anonymizeSamples (X i) Qbar
  change (overallPostLinkage Dbar).IsLDiverse l
  rw [AnonymizedDataset.isLDiverse_def]; refine ⟨hl₁, hl₂, fun c hc _ ↦ ?_⟩
  obtain ⟨q, hq⟩ := (overallPostLinkage Dbar).classes.nonempty_of_mem_parts hc
  have hcnt_eq : (overallPostLinkage Dbar).count c = postLinkageCount Dbar q := by
    ext s; exact overallPostLinkage_count_of_mem Dbar hc hq s
  rw [hcnt_eq, ← postLinkageAttrCount_def]; exact hX q

/-- On a nontrivial sensitive-attribute alphabet `S` with full marginal support, $p < 1$ holds
automatically from $p \le p_\ell$, yielding the post-linkage $(\ell, t\delta)$-diversity
composition guarantee directly under the standing distribution assumptions without assuming
$p < 1$ separately. -/
theorem thm_linkage_of_nontrivial {Q S : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    [Fintype S] [Nontrivial S] {t N : ℕ} [NeZero t] (P : PMF (Q × S))
    (hsupp : ∀ s : S, s ∈ (P.map Prod.snd).support) {l : ℕ} (hl₁ : 1 ≤ l)
    (hl₂ : l ≤ Fintype.card S) {δ : ℝ} (hδ₀ : 0 < δ) {p : ℝ} (hp₀ : 0 < p)
    (hp : p ≤ sortedMarginalProb P l) {Qbar : Finpartition (Finset.univ : Finset Q)}
    (hQbar : IsAdmissiblePartition P l p Qbar) (hN : mechSampleThreshold P l p δ ≤ (N : ℝ))
    {μ : PMF (Fin t → Fin N → Q × S)}
    (hmarg : ∀ i : Fin t, μ.map (fun X ↦ X i) = PMF.iidPMF N P) :
    IsApproxCollectionLDiverse (μ.map fun X i ↦ anonymizeSamples (X i) Qbar) l ((t : ℝ) * δ) ∧
      1 - (t : ℝ) * δ ≤ (μ.toOuterMeasure {X : Fin t → Fin N → Q × S |
        ∀ q : Q, l ≤ postLinkageAttrCount (fun i ↦ anonymizeSamples (X i) Qbar) q}).toReal ∧
      IsApproxLDiverse
        (μ.map fun X ↦ overallPostLinkage fun i ↦ anonymizeSamples (X i) Qbar) l ((t : ℝ) * δ) :=
  thm_linkage_l_delta_diverse P hl₁ hl₂ hδ₀ hp₀ hp
    (lt_of_le_of_lt hp (sortedMarginalProb_lt_one_of_nontrivial P hsupp hl₁ hl₂)) hQbar hN hmarg

/-! ### Independent and common-user multi-dataset couplings -/

private lemma pi_const_eq_iidPMF {α : Type*} (t : ℕ) (ν : PMF α) :
    PMF.pi (fun _ : Fin t ↦ ν) = PMF.iidPMF t ν := by ext X; rw [PMF.pi_apply, PMF.iidPMF_apply]

private lemma map_eval_pi_const {α : Type*} {t : ℕ} (ν : PMF α) (i : Fin t) :
    (PMF.pi fun _ : Fin t ↦ ν).map (fun X ↦ X i) = ν := by
  rw [pi_const_eq_iidPMF, PMF.map_eval_iidPMF]

/-- Specialization of the linkage composition theorem to $t$ independently sampled datasets
`PMF.pi (fun _ : Fin t ↦ PMF.iidPMF N P)`. -/
theorem thm_linkage_independent {Q S : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    [Fintype S] {t N : ℕ} [NeZero t] (P : PMF (Q × S)) {l : ℕ} (hl₁ : 1 ≤ l)
    (hl₂ : l ≤ Fintype.card S) {δ : ℝ} (hδ₀ : 0 < δ) {p : ℝ} (hp₀ : 0 < p)
    (hp : p ≤ sortedMarginalProb P l) (hp₁ : p < 1)
    {Qbar : Finpartition (Finset.univ : Finset Q)} (hQbar : IsAdmissiblePartition P l p Qbar)
    (hN : mechSampleThreshold P l p δ ≤ (N : ℝ)) :
    let μ := PMF.pi fun _ : Fin t ↦ PMF.iidPMF N P
    IsApproxCollectionLDiverse (μ.map fun X i ↦ anonymizeSamples (X i) Qbar) l ((t : ℝ) * δ) ∧
      1 - (t : ℝ) * δ ≤ (μ.toOuterMeasure {X : Fin t → Fin N → Q × S |
        ∀ q : Q, l ≤ postLinkageAttrCount (fun i ↦ anonymizeSamples (X i) Qbar) q}).toReal ∧
      IsApproxLDiverse
        (μ.map fun X ↦ overallPostLinkage fun i ↦ anonymizeSamples (X i) Qbar) l ((t : ℝ) * δ) :=
  thm_linkage_l_delta_diverse P hl₁ hl₂ hδ₀ hp₀ hp hp₁ hQbar hN
    (fun i ↦ map_eval_pi_const (PMF.iidPMF N P) i)

/-- Coupled $t$-dataset distribution sharing a single common draw from `P` at record `0` across
all $t$ datasets while sampling the remaining records independently from `P`, so every single
dataset has exact `PMF.iidPMF M P` law and every realization for $M \ge 1$ satisfies
`HasCommonUser`. -/
noncomputable def commonUserCoupledPMF {Q S : Type*} (P : PMF (Q × S)) (t : ℕ) :
    (M : ℕ) → PMF (Fin t → Fin M → Q × S)
  | 0 => PMF.pi fun _ : Fin t ↦ PMF.iidPMF 0 P
  | N + 1 =>
      P.bind fun x₀ ↦ (PMF.pi fun _ : Fin t ↦ PMF.iidPMF N P).map fun Y j ↦ Fin.cons x₀ (Y j)

@[simp]
lemma commonUserCoupledPMF_zero {Q S : Type*} (P : PMF (Q × S)) (t : ℕ) :
    commonUserCoupledPMF P t 0 = PMF.pi fun _ : Fin t ↦ PMF.iidPMF 0 P := by rfl

@[simp]
lemma commonUserCoupledPMF_succ {Q S : Type*} (P : PMF (Q × S)) (t N : ℕ) :
    commonUserCoupledPMF P t (N + 1) =
      P.bind fun x₀ ↦
        (PMF.pi fun _ : Fin t ↦ PMF.iidPMF N P).map fun Y j ↦ Fin.cons x₀ (Y j) := by
  rfl

/-- Every coordinate marginal `i : Fin t` of `commonUserCoupledPMF P t M` equals
`PMF.iidPMF M P`. -/
theorem map_eval_commonUserCoupledPMF {Q S : Type*} (P : PMF (Q × S)) {t : ℕ} (M : ℕ)
    (i : Fin t) : (commonUserCoupledPMF P t M).map (fun X ↦ X i) = PMF.iidPMF M P := by
  cases M with
  | zero => rw [commonUserCoupledPMF_zero]; exact map_eval_pi_const (PMF.iidPMF 0 P) i
  | succ N =>
    rw [commonUserCoupledPMF_succ, PMF.map_bind]
    have hinner : (fun x₀ : Q × S ↦
        ((PMF.pi fun _ : Fin t ↦ PMF.iidPMF N P).map fun Y j ↦ Fin.cons x₀ (Y j)).map
          (fun X : Fin t → Fin (N + 1) → Q × S ↦ X i)) =
        fun x₀ : Q × S ↦ (PMF.iidPMF N P).map (@Fin.cons N (fun _ ↦ Q × S) x₀) := by
      ext x₀ : 1
      let cons₀ : (Fin N → Q × S) → Fin (N + 1) → Q × S := @Fin.cons N (fun _ ↦ Q × S) x₀
      calc ((PMF.pi fun _ : Fin t ↦ PMF.iidPMF N P).map fun Y j ↦ cons₀ (Y j)).map (fun X ↦ X i)
        _ = (PMF.pi fun _ : Fin t ↦ PMF.iidPMF N P).map (cons₀ ∘ fun Y ↦ Y i) := PMF.map_comp _ _ _
        _ = ((PMF.pi fun _ : Fin t ↦ PMF.iidPMF N P).map (fun Y ↦ Y i)).map cons₀ :=
          (PMF.map_comp (fun Y : Fin t → Fin N → Q × S ↦ Y i) _ cons₀).symm
        _ = (PMF.iidPMF N P).map cons₀ := by rw [map_eval_pi_const]
    rw [hinner, ← PMF.iidPMF_succ]

/-- Every realization in the support of `commonUserCoupledPMF P t (N + 1)` satisfies the
standing `HasCommonUser` assumption when viewed as a $t$-tuple of raw datasets via
`RawDataset.ofSamples`. -/
theorem hasCommonUser_of_mem_support_commonUserCoupledPMF {Q S : Type*} (P : PMF (Q × S))
    (t N : ℕ) {X : Fin t → Fin (N + 1) → Q × S}
    (hX : X ∈ (commonUserCoupledPMF P t (N + 1)).support) :
    HasCommonUser fun j ↦ RawDataset.ofSamples (X j) := by
  rw [commonUserCoupledPMF_succ, PMF.mem_support_bind_iff] at hX
  obtain ⟨x₀, -, hX_map⟩ := hX; rw [PMF.mem_support_map_iff] at hX_map
  obtain ⟨Y, -, rfl⟩ := hX_map; rw [hasCommonUser_def]; refine ⟨0, x₀.1, x₀.2, ?_⟩
  rw [hasCommonUserAt_def]; exact fun _ ↦ ⟨0, by simp, by simp, by simp⟩

/-- Specialization of the linkage composition theorem to `commonUserCoupledPMF P t (N + 1)`,
simultaneously guaranteeing `HasCommonUser` on every supported realization and post-linkage
$(\ell, t\delta)$-diversity. -/
theorem thm_linkage_commonUserCoupled {Q S : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    [Fintype S] {t N : ℕ} [NeZero t] (P : PMF (Q × S)) {l : ℕ} (hl₁ : 1 ≤ l)
    (hl₂ : l ≤ Fintype.card S) {δ : ℝ} (hδ₀ : 0 < δ) {p : ℝ} (hp₀ : 0 < p)
    (hp : p ≤ sortedMarginalProb P l) (hp₁ : p < 1)
    {Qbar : Finpartition (Finset.univ : Finset Q)} (hQbar : IsAdmissiblePartition P l p Qbar)
    (hN : mechSampleThreshold P l p δ ≤ ((N + 1 : ℕ) : ℝ)) :
    let μ := commonUserCoupledPMF P t (N + 1)
    (∀ X ∈ μ.support, HasCommonUser fun j ↦ RawDataset.ofSamples (X j)) ∧
      IsApproxCollectionLDiverse (μ.map fun X i ↦ anonymizeSamples (X i) Qbar) l ((t : ℝ) * δ) ∧
      1 - (t : ℝ) * δ ≤ (μ.toOuterMeasure {X : Fin t → Fin (N + 1) → Q × S |
        ∀ q : Q, l ≤ postLinkageAttrCount (fun i ↦ anonymizeSamples (X i) Qbar) q}).toReal ∧
      IsApproxLDiverse
        (μ.map fun X ↦ overallPostLinkage fun i ↦ anonymizeSamples (X i) Qbar) l ((t : ℝ) * δ) :=
  ⟨fun _ hX ↦ hasCommonUser_of_mem_support_commonUserCoupledPMF P t N hX,
    thm_linkage_l_delta_diverse P hl₁ hl₂ hδ₀ hp₀ hp hp₁ hQbar hN
      (fun i ↦ map_eval_commonUserCoupledPMF P (N + 1) i)⟩

/-- Concrete non-degenerate joint satisfiability witness on `Q = Fin 4`, `S = Fin 3`, $t = 2$,
$\ell = 2$, and $\delta = 1/10$ using a genuine two-class partition `{{0, 1}, {2, 3}}` (neither
`⊤` nor `⊥`) and `commonUserCoupledPMF`, achieving post-linkage $(2, 1/5)$-diversity with
probability at least $4/5$ while enforcing full marginal support and `HasCommonUser`. -/
theorem exists_nondegenerate_commonUser_linkage_witness :
    let P : PMF (Fin 4 × Fin 3) := PMF.uniformFintype (Fin 4 × Fin 3)
    (∀ q : Fin 4, q ∈ (P.map Prod.fst).support) ∧
      (∀ s : Fin 3, s ∈ (P.map Prod.snd).support) ∧
      ∃ (Qbar : Finpartition (Finset.univ : Finset (Fin 4))) (N : ℕ),
        Qbar ≠ ⊤ ∧ Qbar ≠ ⊥ ∧ Qbar.parts.card = 2 ∧ IsAdmissiblePartition P 2 (1 / 6) Qbar ∧
        let μ := commonUserCoupledPMF P 2 (N + 1)
        (∀ X ∈ μ.support, HasCommonUser fun j ↦ RawDataset.ofSamples (X j)) ∧
          IsApproxCollectionLDiverse (μ.map fun X i ↦ anonymizeSamples (X i) Qbar) 2 (1 / 5) ∧
          (4 / 5 : ℝ) ≤ (μ.toOuterMeasure {X : Fin 2 → Fin (N + 1) → Fin 4 × Fin 3 |
            ∀ q : Fin 4,
              2 ≤ postLinkageAttrCount (fun i ↦ anonymizeSamples (X i) Qbar) q}).toReal ∧
          IsApproxLDiverse
            (μ.map fun X ↦ overallPostLinkage fun i ↦ anonymizeSamples (X i) Qbar) 2 (1 / 5) := by
  let P : PMF (Fin 4 × Fin 3) := PMF.uniformFintype (Fin 4 × Fin 3)
  have hsupp_fst : ∀ q : Fin 4, q ∈ (P.map Prod.fst).support := fun q ↦
    (PMF.mem_support_map_iff _ _ _).mpr ⟨(q, 0), by simp [P, PMF.support_uniformFintype], rfl⟩
  have hsupp_snd : ∀ s : Fin 3, s ∈ (P.map Prod.snd).support := fun s ↦
    (PMF.mem_support_map_iff _ _ _).mpr ⟨(0, s), by simp [P, PMF.support_uniformFintype], rfl⟩
  let c₀ : Finset (Fin 4) := {0, 1}
  let Qbar : Finpartition (Finset.univ : Finset (Fin 4)) :=
    (Finpartition.indiscrete (by decide : c₀ ≠ ∅)).extendOfLE (Finset.subset_univ c₀)
  have hparts : Qbar.parts = {{0, 1}, {2, 3}} := by decide
  have hcard : Qbar.parts.card = 2 := by rw [hparts]; decide
  have hne_top : Qbar ≠ ⊤ := fun h ↦ by
    have htop : (⊤ : Finpartition (Finset.univ : Finset (Fin 4))).parts.card = 1 := by decide
    rw [h, htop] at hcard; omega
  have hne_bot : Qbar ≠ ⊥ := fun h ↦ by
    have hbot : (⊥ : Finpartition (Finset.univ : Finset (Fin 4))).parts.card = 4 := by decide
    rw [h, hbot] at hcard; omega
  have hP_val : ∀ x : Fin 4 × Fin 3, (P x).toReal = 1 / 12 := fun x ↦ by
    rw [PMF.uniformFintype_apply, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; norm_num
  have hmarg_snd : ∀ s : Fin 3, ((P.map Prod.snd) s).toReal = 1 / 3 := fun s ↦ by
    rw [← classJointProb_univ, classJointProb_def,
      Finset.sum_congr rfl fun q _ ↦ hP_val (q, s), Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]; norm_num
  have hp_le : (1 / 6 : ℝ) ≤ sortedMarginalProb P 2 := by
    rw [sortedMarginalProb_of_mem P (by decide) (by simp), sortedMarginalTuple_apply_eq_equiv,
      hmarg_snd]; norm_num
  have hadm : IsAdmissiblePartition P 2 (1 / 6) Qbar := by
    rw [isAdmissiblePartition_iff]; intro qbar hqbar; rw [hparts] at hqbar
    have hqcard : qbar.card = 2 := by fin_cases hqbar <;> decide
    have hheavy : heavySensAttrs P (1 / 6) qbar = Finset.univ := by
      ext s; rw [mem_heavySensAttrs_iff, classJointProb_def,
        Finset.sum_congr rfl fun q _ ↦ hP_val (q, s), Finset.sum_const, hqcard, nsmul_eq_mul]
      norm_num
    rw [hheavy]; decide
  let N := mechSampleSize P 2 (1 / 6) (1 / 10)
  have hN : mechSampleThreshold P 2 (1 / 6) (1 / 10) ≤ ((N + 1 : ℕ) : ℝ) := by
    have hceil : mechSampleThreshold P 2 (1 / 6) (1 / 10) ≤ (N : ℝ) := by
      dsimp [N]; rw [mechSampleSize_def]; exact Nat.le_ceil _
    push_cast; linarith
  have hmain := thm_linkage_commonUserCoupled (t := 2) (N := N) P (by decide) (by simp)
    (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num) hp_le (by norm_num) hadm hN
  refine ⟨hsupp_fst, hsupp_snd, Qbar, N, hne_top, hne_bot, hcard, hadm, ?_⟩
  have h15 : ((2 : ℕ) : ℝ) * (1 / 10 : ℝ) = 1 / 5 := by norm_num
  have h45 : (1 : ℝ) - 1 / 5 = 4 / 5 := by norm_num
  rw [h15, h45] at hmain; exact hmain

end Papers.arxiv_2506_18405
