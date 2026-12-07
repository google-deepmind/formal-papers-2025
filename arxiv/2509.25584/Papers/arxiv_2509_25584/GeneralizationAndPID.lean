module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Hartman, Vidhata Jayaraman, Moulik
   Choraria, Akhil Bhimaraju, Lav R. Varshney, "Skip-It? Theoretical Conditions for Layer
   Skipping in Vision-Language Models", arXiv:2509.25584 (v2), https://arxiv.org/abs/2509.25584.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_25584.Definitions

import Mathlib.Probability.Moments.SubGaussian

/-!
# Generalization Bound and Partial Information Decomposition for Redundancy

Formalization of the finite-sample Hoeffding generalization bound for empirical functional
redundancy and the partial information decomposition (PID) / BROJA unique-information identities
connecting unique information and informational redundancy from Hartman, Jayaraman, Choraria,
Bhimaraju, and Varshney, "Skip-It? Theoretical Conditions for Layer Skipping in Vision-Language
Models" (`arXiv:2509.25584v2`).

## Main declarations

- `Papers.arxiv_2509_25584.hoeffding_abs_mean_sub_ge_le`: two-sided Hoeffding concentration
  bound for independent bounded random variables taking values almost surely in `[0, B]`.
- `Papers.arxiv_2509_25584.functionalRedundancy_generalization_bound`: specialization of the
  Hoeffding concentration bound to i.i.d. samples of the squared conditional-expectation difference
  defining functional redundancy.
- `Papers.arxiv_2509_25584.pidDecomposition_uniZ_self_eq_zero`,
  `Papers.arxiv_2509_25584.pidDecomposition_syn_self_eq_zero`,
  `Papers.arxiv_2509_25584.pidDecomposition_uniY_self_eq_condEntropyRVReal`: vanishing of the
  complementary unique and synergistic PID atoms and equality `Uni(X : X \ Y) = H(X | Y)` for
  any nonnegative partial information decomposition of `(X, X, Y)`.
- `Papers.arxiv_2509_25584.brojaUni_self_eq_condEntropyRVReal`: explicit identification
  `brojaUni X X Y P = condEntropyRVReal X Y P` for the BROJA optimization problem.
- `Papers.arxiv_2509_25584.pidDecomposition_uniY_self_lt_iff_isInformationalRedundant`,
  `Papers.arxiv_2509_25584.brojaUni_self_lt_iff_isInformationalRedundant`: recovery of
  informational redundancy from self-unique information.

## Source correspondence

- Theorem 7 (`example_paper.tex:939–947`, `arXiv:2509.25584v2`): `hoeffding_abs_mean_sub_ge_le`,
  `functionalRedundancy_generalization_bound`, `isFunctionalRedundant_generalization_bound`.
- Lemma 6 (`example_paper.tex:967–973`, `arXiv:2509.25584v2`): `pidDecomposition_uniZ_self_eq_zero`,
  `pidDecomposition_syn_self_eq_zero`, `pidDecomposition_uniY_self_eq_condEntropyRVReal`.
- Appendix A.3 (`example_paper.tex:950–984`, BROJA unique information in `arXiv:2509.25584v2`):
  `brojaUni_self_eq_condEntropyRVReal`, `brojaSelfPidDecomposition`,
  `pidDecomposition_uniY_self_lt_iff_isInformationalRedundant`,
  `brojaUni_self_lt_iff_isInformationalRedundant`,
  `exists_brojaSelfPidDecomposition_pos`.

## Formalization notes

None.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2509_25584

/-! ### Hoeffding generalization bound for functional redundancy -/

section GeneralizationBound

/-- Two-sided **Hoeffding concentration inequality** for independent real-valued random variables
taking values almost surely in `[0, B]` with common expectation `μ`:
`P(|n⁻¹ ∑ i, R i - μ| ≥ t) ≤ 2 exp(-2 n t² / B²)`. -/
theorem hoeffding_abs_mean_sub_ge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {R : Fin n → Ω → ℝ}
    (h_indep : iIndepFun R P) (h_meas : ∀ i, AEMeasurable (R i) P)
    {B : ℝ} (hB : 0 < B) (h_bdd : ∀ i, ∀ᵐ ω ∂P, R i ω ∈ Set.Icc 0 B)
    {μ : ℝ} (h_mean : ∀ i, ∫ ω, R i ω ∂P = μ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |((n : ℝ)⁻¹ * ∑ i : Fin n, R i ω) - μ|} ≤
      2 * Real.exp (-2 * (n : ℝ) * t ^ 2 / B ^ 2) := by
  let X : Fin n → Ω → ℝ := fun i ω ↦ R i ω - μ
  let c : ℝ≥0 := (‖B - 0‖₊ / 2) ^ 2
  have hc_val : (c : ℝ) = B ^ 2 / 4 := by
    simp only [c, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm, sub_zero,
      Real.norm_of_nonneg hB.le]
    ring
  have hX_subG : ∀ i : Fin n, HasSubgaussianMGF (X i) c P := fun i ↦ by
    have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (h_meas i) (h_bdd i)
    rwa [h_mean i] at hsg
  have hX_indep : iIndepFun X P :=
    h_indep.comp (fun _ r ↦ r - μ) fun _ ↦ measurable_id.sub_const μ
  have hnegX_indep : iIndepFun (fun i ω ↦ -(X i ω)) P :=
    h_indep.comp (fun _ r ↦ -(r - μ)) fun _ ↦ (measurable_id.sub_const μ).neg
  have hε_nn : 0 ≤ (n : ℝ) * t := mul_nonneg (Nat.cast_nonneg n) ht
  have h_tail : ∀ {Y : Fin n → Ω → ℝ}, iIndepFun Y P →
      (∀ i, HasSubgaussianMGF (Y i) c P) →
      P.real {ω | (n : ℝ) * t ≤ ∑ i : Fin n, Y i ω} ≤
        Real.exp (-2 * (n : ℝ) * t ^ 2 / B ^ 2) := fun {Y} hY_indep hY_subG ↦ by
    refine (HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hY_indep
      (c := fun _ ↦ c) (s := Finset.univ) (fun i _ ↦ hY_subG i) hε_nn).trans_eq ?_
    have hsum_c : ((∑ _i : Fin n, c : ℝ≥0) : ℝ) = (n : ℝ) * (B ^ 2 / 4) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul,
        NNReal.coe_natCast, hc_val]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have hB_ne : B ≠ 0 := hB.ne'
    rw [hsum_c]
    congr 1
    field_simp
    ring
  have h_right :
      P.real {ω | (n : ℝ) * t ≤ ∑ i : Fin n, X i ω} ≤
        Real.exp (-2 * (n : ℝ) * t ^ 2 / B ^ 2) :=
    h_tail hX_indep hX_subG
  have h_left :
      P.real {ω | (n : ℝ) * t ≤ ∑ i : Fin n, -(X i ω)} ≤
        Real.exp (-2 * (n : ℝ) * t ^ 2 / B ^ 2) :=
    h_tail hnegX_indep fun i ↦ (hX_subG i).neg
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h_set :
      {ω | t ≤ |((n : ℝ)⁻¹ * ∑ i : Fin n, R i ω) - μ|} =
        {ω | (n : ℝ) * t ≤ ∑ i : Fin n, X i ω} ∪
          {ω | (n : ℝ) * t ≤ ∑ i : Fin n, -(X i ω)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    have h_diff :
        ((n : ℝ)⁻¹ * ∑ i : Fin n, R i ω) - μ = (n : ℝ)⁻¹ * ∑ i : Fin n, X i ω := by
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      simp only [X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp
    rw [h_diff, abs_mul, abs_of_nonneg (inv_nonneg.2 hn_pos.le),
      ← mul_le_mul_iff_right₀ hn_pos, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul,
      le_abs, Finset.sum_neg_distrib]
  calc
    P.real {ω | t ≤ |((n : ℝ)⁻¹ * ∑ i : Fin n, R i ω) - μ|}
      = P.real ({ω | (n : ℝ) * t ≤ ∑ i : Fin n, X i ω} ∪
          {ω | (n : ℝ) * t ≤ ∑ i : Fin n, -(X i ω)}) := by rw [h_set]
    _ ≤ P.real {ω | (n : ℝ) * t ≤ ∑ i : Fin n, X i ω} +
          P.real {ω | (n : ℝ) * t ≤ ∑ i : Fin n, -(X i ω)} := measureReal_union_le _ _
    _ ≤ Real.exp (-2 * (n : ℝ) * t ^ 2 / B ^ 2) +
          Real.exp (-2 * (n : ℝ) * t ^ 2 / B ^ 2) := add_le_add h_right h_left
    _ = 2 * Real.exp (-2 * (n : ℝ) * t ^ 2 / B ^ 2) := by ring

/-- **Generalization bound for empirical functional redundancy**: for
measurable representations `Xprev, Xcurr` and i.i.d. samples `sample 0, ..., sample (n - 1)` drawn
from `P₀`, if the pointwise squared conditional-expectation difference
`R₀(ω₀) = ‖E[Z | Xcurr](ω₀) - E[Z | Xprev](ω₀)‖²` lies in `[0, B]` almost surely, then the
empirical average concentrates around `E[R₀]` with Hoeffding rate `2 exp(-2 n t² / B²)`. -/
theorem functionalRedundancy_generalization_bound
    {Ω₀ Ω E 𝓧₁ 𝓧₂ : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω]
    [MeasurableSpace 𝓧₁] [MeasurableSpace 𝓧₂]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P₀ : Measure Ω₀} {P : Measure Ω} [IsProbabilityMeasure P]
    {Xprev : Ω₀ → 𝓧₁} {Xcurr : Ω₀ → 𝓧₂} (hXprev : Measurable Xprev) (hXcurr : Measurable Xcurr)
    (Z : Ω₀ → E) {n : ℕ} (hn : 0 < n) (sample : Fin n → Ω → Ω₀)
    (h_indep : iIndepFun sample P) (h_mp : ∀ i, MeasurePreserving (sample i) P P₀)
    {B : ℝ} (hB : 0 < B)
    (h_bdd : ∀ᵐ ω₀ ∂P₀, ‖P₀[Z | MeasurableSpace.comap Xcurr inferInstance] ω₀ -
      P₀[Z | MeasurableSpace.comap Xprev inferInstance] ω₀‖ ^ 2 ∈ Set.Icc 0 B)
    {t : ℝ} (ht : 0 ≤ t) :
    let R₀ := fun ω₀ ↦ ‖P₀[Z | MeasurableSpace.comap Xcurr inferInstance] ω₀ -
      P₀[Z | MeasurableSpace.comap Xprev inferInstance] ω₀‖ ^ 2
    P.real {ω | t ≤ |((n : ℝ)⁻¹ * ∑ i : Fin n, R₀ (sample i ω)) - ∫ ω₀, R₀ ω₀ ∂P₀|} ≤
      2 * Real.exp (-2 * (n : ℝ) * t ^ 2 / B ^ 2) := by
  intro R₀
  have hR₀_sm : StronglyMeasurable R₀ := by
    have h_diff : StronglyMeasurable
        (fun ω₀ ↦ P₀[Z | MeasurableSpace.comap Xcurr inferInstance] ω₀ -
          P₀[Z | MeasurableSpace.comap Xprev inferInstance] ω₀) :=
      (stronglyMeasurable_condExp.mono hXcurr.comap_le).sub
        (stronglyMeasurable_condExp.mono hXprev.comap_le)
    exact (h_diff.norm).pow 2
  have hR₀_meas : Measurable R₀ := hR₀_sm.measurable
  have h_indep' : iIndepFun (fun i ω ↦ R₀ (sample i ω)) P :=
    h_indep.comp (fun _ ↦ R₀) fun _ ↦ hR₀_meas
  have h_meas' : ∀ i, AEMeasurable (fun ω ↦ R₀ (sample i ω)) P := fun i ↦
    (hR₀_meas.comp (h_mp i).measurable).aemeasurable
  have h_bdd' : ∀ i, ∀ᵐ ω ∂P, R₀ (sample i ω) ∈ Set.Icc 0 B := fun i ↦
    (h_mp i).quasiMeasurePreserving.ae h_bdd
  have h_mean' : ∀ i, ∫ ω, R₀ (sample i ω) ∂P = ∫ ω₀, R₀ ω₀ ∂P₀ := fun i ↦ by
    rw [← integral_map_of_stronglyMeasurable (h_mp i).measurable hR₀_sm, (h_mp i).map_eq]
  exact hoeffding_abs_mean_sub_ge_le hn h_indep' h_meas' hB h_bdd' h_mean' ht

/-- High-probability certification of `IsFunctionalRedundant` from the empirical calibration mean:
if `Z` is `P₀`-integrable, then the probability that the empirical average of `R₀` falls strictly
below `ε - t` while `IsFunctionalRedundant Z Xprev Xcurr P₀ ε` fails is at most
`2 exp(-2 n t² / B²)`. -/
theorem isFunctionalRedundant_generalization_bound
    {Ω₀ Ω E 𝓧₁ 𝓧₂ : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω]
    [MeasurableSpace 𝓧₁] [MeasurableSpace 𝓧₂]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {P : Measure Ω} [IsProbabilityMeasure P]
    {Xprev : Ω₀ → 𝓧₁} {Xcurr : Ω₀ → 𝓧₂} (hXprev : Measurable Xprev) (hXcurr : Measurable Xcurr)
    {Z : Ω₀ → E} (hZ : Integrable Z P₀) {n : ℕ} (hn : 0 < n) (sample : Fin n → Ω → Ω₀)
    (h_indep : iIndepFun sample P) (h_mp : ∀ i, MeasurePreserving (sample i) P P₀)
    {B : ℝ} (hB : 0 < B)
    (h_bdd : ∀ᵐ ω₀ ∂P₀, ‖P₀[Z | MeasurableSpace.comap Xcurr inferInstance] ω₀ -
      P₀[Z | MeasurableSpace.comap Xprev inferInstance] ω₀‖ ^ 2 ∈ Set.Icc 0 B)
    {t ε : ℝ} (ht : 0 ≤ t) :
    let R₀ := fun ω₀ ↦ ‖P₀[Z | MeasurableSpace.comap Xcurr inferInstance] ω₀ -
      P₀[Z | MeasurableSpace.comap Xprev inferInstance] ω₀‖ ^ 2
    P.real {ω | ((n : ℝ)⁻¹ * ∑ i : Fin n, R₀ (sample i ω)) < ε - t ∧
      ¬ IsFunctionalRedundant Z Xprev Xcurr P₀ ε} ≤
      2 * Real.exp (-2 * (n : ℝ) * t ^ 2 / B ^ 2) := by
  intro R₀
  have hR₀_sm : StronglyMeasurable R₀ := by
    have h_diff : StronglyMeasurable
        (fun ω₀ ↦ P₀[Z | MeasurableSpace.comap Xcurr inferInstance] ω₀ -
          P₀[Z | MeasurableSpace.comap Xprev inferInstance] ω₀) :=
      (stronglyMeasurable_condExp.mono hXcurr.comap_le).sub
        (stronglyMeasurable_condExp.mono hXprev.comap_le)
    exact (h_diff.norm).pow 2
  have hR₀_int : Integrable R₀ P₀ := by
    refine Integrable.of_bound hR₀_sm.aestronglyMeasurable B ?_
    filter_upwards [h_bdd] with ω₀ hω₀
    rw [Real.norm_of_nonneg hω₀.1]
    exact hω₀.2
  have hsub : {ω | ((n : ℝ)⁻¹ * ∑ i : Fin n, R₀ (sample i ω)) < ε - t ∧
      ¬ IsFunctionalRedundant Z Xprev Xcurr P₀ ε} ⊆
      {ω | t ≤ |((n : ℝ)⁻¹ * ∑ i : Fin n, R₀ (sample i ω)) - ∫ ω₀, R₀ ω₀ ∂P₀|} := by
    intro ω ⟨havg, hnot⟩
    rw [isFunctionalRedundant_iff] at hnot
    push Not at hnot
    have hge : ε ≤ ∫ ω₀, R₀ ω₀ ∂P₀ := hnot hZ hR₀_int
    rw [Set.mem_ofPred_eq]
    have hneg : t ≤ -(((n : ℝ)⁻¹ * ∑ i : Fin n, R₀ (sample i ω)) - ∫ ω₀, R₀ ω₀ ∂P₀) := by
      linarith
    exact hneg.trans (neg_le_abs _)
  exact (measureReal_mono hsub).trans
    (functionalRedundancy_generalization_bound hXprev hXcurr Z hn sample h_indep h_mp hB h_bdd ht)

end GeneralizationBound

/-! ### Partial Information Decomposition and BROJA unique information -/

section PIDAndBROJA

private lemma toReal_mutualInfoRV_self_prod {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [Finite β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    (mutualInfoRV X (fun ω ↦ (X ω, Y ω)) P).toReal = shannonEntropyRVReal X P := by
  let _ : Fintype β := Fintype.ofFinite β
  rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hX (hX.prodMk hY)]
  have h0 : condEntropyRVReal X (fun ω ↦ (X ω, Y ω)) P = 0 := by
    change condEntropyRVReal (Prod.fst ∘ fun ω ↦ (X ω, Y ω)) (fun ω ↦ (X ω, Y ω)) P = 0
    exact condEntropyRVReal_comp_self measurable_fst (hX.prodMk hY)
  rw [h0, sub_zero]

private lemma toReal_mutualInfoRV_self {Ω α : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {X : Ω → α} {P : Measure Ω} [IsProbabilityMeasure P] (hX : AEMeasurable X P) :
    (mutualInfoRV X X P).toReal = shannonEntropyRVReal X P := by
  rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hX hX]
  have h0 : condEntropyRVReal X X P = 0 := by
    change condEntropyRVReal (id ∘ X) X P = 0
    exact condEntropyRVReal_comp_self measurable_id hX
  rw [h0, sub_zero]

/-- In any partial information decomposition of `(X, X, Y)`, the unique information `Uni(X : Y \ X)`
vanishes. -/
theorem pidDecomposition_uniZ_self_eq_zero {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (d : PidDecomposition X X Y P) : d.uniZ = 0 := by
  have h_joint := d.joint_eq
  have h_fst := d.fst_eq
  rw [toReal_mutualInfoRV_self_prod hX hY] at h_joint
  rw [toReal_mutualInfoRV_self hX] at h_fst
  linarith [d.uniZ_nonneg, d.syn_nonneg]

/-- In any partial information decomposition of `(X, X, Y)`, the synergistic information
`Syn(X : X, Y)` vanishes. -/
theorem pidDecomposition_syn_self_eq_zero {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (d : PidDecomposition X X Y P) : d.syn = 0 := by
  have h_joint := d.joint_eq
  have h_fst := d.fst_eq
  rw [toReal_mutualInfoRV_self_prod hX hY] at h_joint
  rw [toReal_mutualInfoRV_self hX] at h_fst
  linarith [d.uniZ_nonneg, d.syn_nonneg]

/-- In any partial information decomposition of `(X, X, Y)`, the self-unique information
`Uni(X : X \ Y)` equals the conditional Shannon entropy `H(X | Y)`. -/
theorem pidDecomposition_uniY_self_eq_condEntropyRVReal {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (d : PidDecomposition X X Y P) : d.uniY = condEntropyRVReal X Y P := by
  have h_uniZ : d.uniZ = 0 := pidDecomposition_uniZ_self_eq_zero hX hY d
  have h_fst := d.fst_eq
  have h_snd := d.snd_eq
  rw [toReal_mutualInfoRV_self hX] at h_fst
  rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hX hY, h_uniZ, zero_add] at h_snd
  linarith

/-- Under any `PidDecomposition Xcurr Xcurr Xprev P`, a bound `Uni(Xcurr : Xcurr \ Xprev) < ε`
is equivalent to informational `ε`-redundancy `H(Xcurr | Xprev) < ε`. -/
theorem pidDecomposition_uniY_self_lt_iff_isInformationalRedundant {Ω α β : Type*}
    [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {Xprev : Ω → β} {Xcurr : Ω → α} {P : Measure Ω} [IsProbabilityMeasure P]
    (hXcurr : AEMeasurable Xcurr P) (hXprev : AEMeasurable Xprev P)
    (d : PidDecomposition Xcurr Xcurr Xprev P) (ε : ℝ) :
    d.uniY < ε ↔ IsInformationalRedundant Xprev Xcurr P ε := by
  rw [pidDecomposition_uniY_self_eq_condEntropyRVReal hXcurr hXprev d, isInformationalRedundant_iff]

/-- In the **BROJA** formulation of partial information decomposition, every marginal-preserving
distribution for `(X, X, Y)` collapses the first two coordinates almost surely, so
`brojaUni X X Y P = condEntropyRVReal X Y P`. -/
theorem brojaUni_self_eq_condEntropyRVReal {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    brojaUni X X Y P = condEntropyRVReal X Y P := by
  have hXXY : AEMeasurable (fun ω ↦ (X ω, X ω, Y ω)) P := hX.prodMk (hX.prodMk hY)
  have hP_map : IsProbabilityMeasure (P.map fun ω ↦ (X ω, X ω, Y ω)) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hXXY MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have h_eval : ∀ (Q : Measure (α × α × β)) (hQ : Q ∈ brojaMarginals X X Y P),
      @InformationTheory.condMutualInfoMeasure α α β _ _ _ _ _ _ _ Q
        (by have := (InformationTheory.mem_brojaCouplings_iff.mp hQ).1; infer_instance) =
        ENNReal.ofReal (condEntropyRVReal X Y P) := by
    intro Q hQ
    rw [brojaMarginals_def, InformationTheory.mem_brojaCouplings_iff] at hQ
    have hQ_prob : IsProbabilityMeasure Q := hQ.1
    have h1 : Measurable (Prod.fst : α × α × β → α) := measurable_fst
    have h2 : Measurable (fun q : α × α × β ↦ q.2.1) := measurable_fst.comp measurable_snd
    have h3 : Measurable (fun q : α × α × β ↦ q.2.2) := measurable_snd.comp measurable_snd
    have h12 : Measurable (fun q : α × α × β ↦ (q.1, q.2.1)) := h1.prodMk h2
    have h13 : Measurable (fun q : α × α × β ↦ (q.1, q.2.2)) := h1.prodMk h3
    have hQ12 : Q.map (fun q ↦ (q.1, q.2.1)) = P.map (fun ω ↦ (X ω, X ω)) := by
      rw [hQ.2.1, AEMeasurable.map_map_of_aemeasurable h12.aemeasurable hXXY]; rfl
    have hQ13 : Q.map (fun q ↦ (q.1, q.2.2)) = P.map (fun ω ↦ (X ω, Y ω)) := by
      rw [hQ.2.2, AEMeasurable.map_map_of_aemeasurable h13.aemeasurable hXXY]; rfl
    have h_null : Q {q : α × α × β | q.1 ≠ q.2.1} = 0 := by
      change Q ((fun q : α × α × β ↦ (q.1, q.2.1)) ⁻¹' {p : α × α | p.1 ≠ p.2}) = 0
      rw [← Measure.map_apply h12 MeasurableSet.of_discrete, hQ12,
        Measure.map_apply_of_aemeasurable (hX.prodMk hX) MeasurableSet.of_discrete]
      have h_pre : (fun ω ↦ (X ω, X ω)) ⁻¹' {p : α × α | p.1 ≠ p.2} = ∅ := by
        ext ω; simp
      rw [h_pre, measure_empty]
    have h_ae : (Prod.fst : α × α × β → α) =ᵐ[Q] fun q ↦ q.2.1 := ae_iff.2 h_null
    have h_ae_pair :
        (fun q : α × α × β ↦ (q.1, (q.2.1, q.2.2))) =ᵐ[Q] fun q ↦ (q.2.1, (q.2.1, q.2.2)) :=
      h_ae.mono fun q hq ↦ by simp [hq]
    have hcond_zero :
        condEntropyRVReal Prod.fst (fun q : α × α × β ↦ (q.2.1, q.2.2)) Q = 0 := by
      rw [condEntropyRVReal_def, Measure.map_congr h_ae_pair, ← condEntropyRVReal_def]
      change condEntropyRVReal (Prod.fst ∘ fun q : α × α × β ↦ (q.2.1, q.2.2))
        (fun q : α × α × β ↦ (q.2.1, q.2.2)) Q = 0
      exact condEntropyRVReal_comp_self measurable_fst (h2.prodMk h3).aemeasurable
    have h_real :
        condMutualInfoRVReal Prod.fst (fun q ↦ q.2.1) (fun q ↦ q.2.2) Q =
          condEntropyRVReal X Y P := by
      rw [condMutualInfoRVReal_eq_cond_sub h1.aemeasurable h2.aemeasurable h3.aemeasurable,
        hcond_zero, sub_zero, condEntropyRVReal_def, hQ13, ← condEntropyRVReal_def]
    rw [InformationTheory.condMutualInfoMeasure_eq_ofReal_condMutualInfoRVReal, h_real]
  have h_inf :
      InformationTheory.brojaUniqueInfo (P.map fun ω ↦ (X ω, X ω, Y ω)) =
        ENNReal.ofReal (condEntropyRVReal X Y P) := by
    rw [InformationTheory.brojaUniqueInfo_def]
    refine le_antisymm ?_ ?_
    · have hself := InformationTheory.self_mem_brojaCouplings (P.map fun ω ↦ (X ω, X ω, Y ω))
      exact (iInf₂_le _ hself).trans_eq (h_eval _ hself)
    · exact le_iInf₂ fun Q hQ ↦ (h_eval Q hQ).ge
  rw [brojaUni_def, InformationTheory.brojaUniqueInfoRVReal_def,
    InformationTheory.brojaUniqueInfoRV_def, h_inf,
    ENNReal.toReal_ofReal (condEntropyRVReal_nonneg (U := X) (V := Y) (P := P))]

/-- Under the BROJA formulation, `brojaUni Xcurr Xcurr Xprev P < ε` is equivalent to
informational `ε`-redundancy `H(Xcurr | Xprev) < ε`. -/
theorem brojaUni_self_lt_iff_isInformationalRedundant {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {Xprev : Ω → β} {Xcurr : Ω → α} {P : Measure Ω} [IsProbabilityMeasure P]
    (hXcurr : AEMeasurable Xcurr P) (hXprev : AEMeasurable Xprev P) (ε : ℝ) :
    brojaUni Xcurr Xcurr Xprev P < ε ↔ IsInformationalRedundant Xprev Xcurr P ε := by
  rw [brojaUni_self_eq_condEntropyRVReal hXcurr hXprev, isInformationalRedundant_iff]

/-- Canonical BROJA partial information decomposition of `(X, X, Y)` assigning
`Uni(X : X \ Y) = brojaUni X X Y P = H(X | Y)`, `Uni(X : Y \ X) = 0`, `Red(X : X, Y) = I(X; Y)`,
and `Syn(X : X, Y) = 0`. -/
@[nolint defsWithUnderscore]
noncomputable def brojaSelfPidDecomposition {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    PidDecomposition X X Y P where
  uniY := brojaUni X X Y P
  uniZ := 0
  red := (mutualInfoRV X Y P).toReal
  syn := 0
  uniY_nonneg := InformationTheory.brojaUniqueInfoRVReal_nonneg X X Y P
  uniZ_nonneg := le_rfl
  red_nonneg := ENNReal.toReal_nonneg
  syn_nonneg := le_rfl
  joint_eq := by
    rw [toReal_mutualInfoRV_self_prod hX hY, brojaUni_self_eq_condEntropyRVReal hX hY,
      toReal_mutualInfoRV_eq_sub_condEntropyRVReal hX hY]
    ring
  fst_eq := by
    rw [toReal_mutualInfoRV_self hX, brojaUni_self_eq_condEntropyRVReal hX hY,
      toReal_mutualInfoRV_eq_sub_condEntropyRVReal hX hY]
    ring
  snd_eq := by ring

@[simp, grind =]
theorem brojaSelfPidDecomposition_uniY {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    (brojaSelfPidDecomposition hX hY).uniY = brojaUni X X Y P := by
  rfl

@[simp, grind =]
theorem brojaSelfPidDecomposition_red {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    (brojaSelfPidDecomposition hX hY).red = (mutualInfoRV X Y P).toReal := by
  rfl

/-- Non-vacuity check for `PidDecomposition` and `brojaUni`: on `Bool × Bool` equipped with the
product of two uniform `Bool` measures, `X = id` and `Y = Prod.fst` satisfy
`brojaUni X X Y P = log 2 > 0` and `(brojaSelfPidDecomposition ...).red = log 2 > 0`. -/
theorem exists_brojaSelfPidDecomposition_pos :
    ∃ (P : Measure (Bool × Bool)) (X : Bool × Bool → Bool × Bool) (Y : Bool × Bool → Bool)
      (_ : IsProbabilityMeasure P) (hX : AEMeasurable X P) (hY : AEMeasurable Y P),
      0 < (brojaSelfPidDecomposition hX hY).uniY ∧
        0 < (brojaSelfPidDecomposition hX hY).red := by
  let P : Measure (Bool × Bool) := uniformBoolMeasure.prod uniformBoolMeasure
  have hP : IsProbabilityMeasure P := inferInstance
  let X : Bool × Bool → Bool × Bool := fun ω ↦ (ω.1, ω.2)
  let Y : Bool × Bool → Bool := Prod.fst
  have hX : AEMeasurable X P := (measurable_fst.prodMk measurable_snd).aemeasurable
  have hY : AEMeasurable Y P := measurable_fst.aemeasurable
  refine ⟨P, X, Y, hP, hX, hY, ?_, ?_⟩
  · rw [brojaSelfPidDecomposition_uniY, brojaUni_self_eq_condEntropyRVReal hX hY]
    have hswap : condEntropyRVReal X Y P =
        condEntropyRVReal Prod.snd Prod.fst P := by
      have hprod := condEntropyRVReal_prod_left (U := Prod.fst) (V := Prod.snd) (W := Prod.fst)
        (P := P) measurable_fst.aemeasurable measurable_snd.aemeasurable
        measurable_fst.aemeasurable
      have h0 : condEntropyRVReal
          ((Prod.snd : Bool × Bool → Bool) ∘ fun ω : Bool × Bool ↦ (ω.2, ω.1))
          (fun ω : Bool × Bool ↦ (ω.2, ω.1)) P = 0 :=
        condEntropyRVReal_comp_self measurable_snd
          (measurable_snd.prodMk measurable_fst).aemeasurable
      have h0' : condEntropyRVReal Prod.fst (fun ω : Bool × Bool ↦ (ω.2, ω.1)) P = 0 := h0
      dsimp only [X, Y]
      linarith
    have hprod_ent : condEntropyRVReal Prod.snd Prod.fst P =
        shannonEntropyReal uniformBoolMeasure := by
      rw [condEntropyRVReal_def]
      have hmap : P.map (fun ω : Bool × Bool ↦ (ω.2, ω.1)) =
          uniformBoolMeasure.prod uniformBoolMeasure := Measure.prod_swap
      rw [hmap, condEntropyReal_prod]
    have hbool_eq : shannonEntropyReal uniformBoolMeasure = Real.log 2 := by
      have hdiag := toReal_mutualInfo_eq diagonalBoolMeasure
      rw [fst_diagonalBoolMeasure, snd_diagonalBoolMeasure, mutualInfo_diagonalBoolMeasure,
        ENNReal.toReal_ofReal (Real.log_pos one_lt_two).le] at hdiag
      have hce_diag : condEntropyReal diagonalBoolMeasure = 0 := by
        have h0 := condEntropyRVReal_comp_self (g := id) (V := id) (P := uniformBoolMeasure)
          measurable_id measurable_id.aemeasurable
        rw [condEntropyRVReal_def] at h0
        simpa [diagonalBoolMeasure_def] using h0
      have hsh_diag := shannonEntropyReal_eq_snd_add_condEntropyReal diagonalBoolMeasure
      rw [snd_diagonalBoolMeasure, hce_diag, add_zero] at hsh_diag
      linarith
    rw [hswap, hprod_ent, hbool_eq]
    exact Real.log_pos one_lt_two
  · rw [brojaSelfPidDecomposition_red]
    have hle : mutualInfo diagonalBoolMeasure ≤ mutualInfoRV X Y P := by
      have hcomp := mutualInfoRV_comp_le (f := Prod.fst) (g := id) hX hY
        measurable_fst measurable_id
      have hdiag_eq : mutualInfoRV (Prod.fst ∘ X) (id ∘ Y) P =
          mutualInfo diagonalBoolMeasure := by
        rw [mutualInfoRV_def, diagonalBoolMeasure_def]
        have hmap : P.map (fun ω : Bool × Bool ↦ (ω.1, ω.1)) =
            uniformBoolMeasure.map (fun b : Bool ↦ (b, b)) := by
          have hcomp' : (fun ω : Bool × Bool ↦ (ω.1, ω.1)) =
              (fun b : Bool ↦ (b, b)) ∘ Prod.fst := rfl
          have hfst : P.map Prod.fst = uniformBoolMeasure := by
            change P.fst = uniformBoolMeasure
            exact Measure.fst_prod
          rw [hcomp', ← Measure.map_map Measurable.of_discrete measurable_fst, hfst]
        exact congrArg mutualInfo hmap
      rwa [hdiag_eq] at hcomp
    rw [mutualInfo_diagonalBoolMeasure] at hle
    have hreal := ENNReal.toReal_mono (mutualInfoRV_ne_top_of_fintype X Y P) hle
    rw [ENNReal.toReal_ofReal (Real.log_pos one_lt_two).le] at hreal
    exact lt_of_lt_of_le (Real.log_pos one_lt_two) hreal

end PIDAndBROJA

end Papers.arxiv_2509_25584
