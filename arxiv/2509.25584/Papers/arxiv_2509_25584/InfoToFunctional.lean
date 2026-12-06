module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Hartman, Vidhata Jayaraman, Moulik
   Choraria, Akhil Bhimaraju, Lav R. Varshney, "Skip-It? Theoretical Conditions for Layer
   Skipping in Vision-Language Models", arXiv:2509.25584 (v1), https://arxiv.org/abs/2509.25584.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Differential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Kernel.Composition.CompProd
public import Papers.arxiv_2509_25584.LayerSkipping

import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
import Papers.arxiv_2509_25584.MarkovKLAndPinsker
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Informational-to-Functional Redundancy Bridge

Formalization of the discrete and continuous (differential-entropy) forms of Theorem 5
(`example_paper.tex:239–242`, Appendix A.2 `789–815`) and domain-authentic non-vacuity witnesses
on `VlmLayer` and coupled Markov chains from Hartman, Jayaraman, Choraria, Bhimaraju, and
Varshney, "Skip-It? Theoretical Conditions for Layer Skipping in Vision-Language Models"
(`arXiv:2509.25584v1`), proved under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2509_25584.functionalRedundant_le_two_mul_sq_mul_condMutualInfo_discrete`,
  `Papers.arxiv_2509_25584.functionalRedundant_le_two_mul_sq_mul_condEntropy_discrete`,
  `Papers.arxiv_2509_25584.functionalRedundant_le_two_mul_sq_mul_condEntropy_add_log_discrete`,
  `Papers.arxiv_2509_25584.functionalRedundant_of_isInformationalRedundant_discrete`: discrete
  conditional mutual information and Shannon entropy bounds (`C = 0` and `C = log M`).
- `Papers.arxiv_2509_25584.condRelDiffEntropy`,
  `Papers.arxiv_2509_25584.functionalRedundant_le_two_mul_sq_mul_condMutualInfo_kernel`,
  `Papers.arxiv_2509_25584.integral_klDiv_kernel_eq_condRelDiffEntropy_sub`,
  `Papers.arxiv_2509_25584.functionalRedundant_le_two_mul_sq_mul_condRelDiffEntropy_add`,
  `Papers.arxiv_2509_25584.functionalRedundant_le_two_mul_sq_mul_condRelDiffEntropy_add_log`:
  continuous conditional differential-entropy chain rule and `-C` / `C = log M` bounds.
- `Papers.arxiv_2509_25584.vlmLayer_redundancy_nonvacuous_witness`: non-trivial `VlmLayer`
  (`lam = 1 / 2 ≠ 1`) and coupled `Bool × Bool × Bool` Markov chain witness.

## Source correspondence
- Theorem 5 (`example_paper.tex:239–242`, Section 3.3 and Appendix A.2 `789–815`,
  `arXiv:2509.25584v1`): redundancy bounds and `neg_log_le_neg_integral_density_mul_log`. Note
  Appendix A.2's final display omits parentheses around `H(X_ℓ | X_{ℓ-1}) + C`; the theorem
  statements give `2 B² (H(X_ℓ | X_{ℓ-1}) + C)`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2509_25584

/-! ### Discrete Informational-to-Functional Redundancy Bounds -/

/-- Discrete conditional mutual information bound on functional discrepancy: for finite-alphabet
representations `Xprev, Xcurr` and task variable `Z = φ ∘ Z_disc` with `‖Z ω‖ ≤ B` a.s., if
`Xprev - Xcurr - Z_disc` is a Markov chain, then
`E[‖E[Z | Xcurr] - E[Z | Xprev]‖²] ≤ 2 B² I(Z_disc; Xcurr | Xprev)`. -/
theorem functionalRedundant_le_two_mul_sq_mul_condMutualInfo_discrete
    {Ω α β γ E : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [MeasurableSingletonClass β] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {P : Measure Ω} [IsProbabilityMeasure P]
    {Xprev : Ω → β} {Xcurr : Ω → α} {Z_disc : Ω → γ} (hXprev : Measurable Xprev)
    (hXcurr : Measurable Xcurr) (hZ : Measurable Z_disc) (φ : γ → E) {B : ℝ}
    (hZ_bdd : ∀ᵐ ω ∂P, ‖φ (Z_disc ω)‖ ≤ B)
    (hmarkov : condMutualInfoRVReal Z_disc Xprev Xcurr P = 0) :
    ∫ ω, ‖P[fun ω' ↦ φ (Z_disc ω') | MeasurableSpace.comap Xcurr inferInstance] ω -
      P[fun ω' ↦ φ (Z_disc ω') | MeasurableSpace.comap Xprev inferInstance] ω‖ ^ 2 ∂P ≤
      2 * B ^ 2 * condMutualInfoRVReal Z_disc Xcurr Xprev P := by
  let Z : Ω → E := fun ω ↦ φ (Z_disc ω)
  have hZ_meas : Measurable Z := Measurable.of_discrete.comp hZ
  have hZ_int : Integrable Z P := Integrable.of_bound hZ_meas.aestronglyMeasurable B hZ_bdd
  let f_pair : α × β → ℝ := fun p ↦
    2 * B ^ 2 * (klDiv (condProbLaw Z_disc Xcurr P p.1) (condProbLaw Z_disc Xprev P p.2)).toReal
  let g : Ω → ℝ := fun ω ↦ f_pair (Xcurr ω, Xprev ω)
  have hg_int : Integrable g P := Integrable.of_bound
    ((Measurable.of_discrete (f := f_pair)).comp (hXcurr.prodMk hXprev)).aestronglyMeasurable
    (∑ p : α × β, ‖f_pair p‖) (Filter.Eventually.of_forall fun ω ↦
      Finset.single_le_sum (f := fun p : α × β ↦ ‖f_pair p‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_univ (Xcurr ω, Xprev ω)))
  have hmem : MemLp Z 2 P := MemLp.of_bound hZ_meas.aestronglyMeasurable B hZ_bdd
  have hdiff_int : Integrable (fun ω ↦
      ‖P[Z | MeasurableSpace.comap Xcurr inferInstance] ω -
        P[Z | MeasurableSpace.comap Xprev inferInstance] ω‖ ^ 2) P :=
    ((MemLp.condExp (m := MeasurableSpace.comap Xcurr inferInstance) one_le_two hmem).sub
      (MemLp.condExp (m := MeasurableSpace.comap Xprev inferInstance) one_le_two
        hmem)).integrable_norm_pow two_ne_zero
  have hae_le : (fun ω ↦ ‖P[Z | MeasurableSpace.comap Xcurr inferInstance] ω -
      P[Z | MeasurableSpace.comap Xprev inferInstance] ω‖ ^ 2) ≤ᵐ[P] g := by
    filter_upwards [condExp_discrete_ae_eq hXcurr hZ_int, condExp_discrete_ae_eq hXprev hZ_int,
      ae_pos_inter_fibers hXcurr hXprev] with ω hc hp hxy_pos
    dsimp only [g, f_pair]; rw [hc, hp]
    have hx_pos := lt_of_lt_of_le hxy_pos (measureReal_mono Set.inter_subset_left)
    have hy_pos := lt_of_lt_of_le hxy_pos (measureReal_mono Set.inter_subset_right)
    have hnc : P (Xcurr ⁻¹' {Xcurr ω}) ≠ 0 := fun h0 ↦ by simp [Measure.real, h0] at hx_pos
    have hnp : P (Xprev ⁻¹' {Xprev ω}) ≠ 0 := fun h0 ↦ by simp [Measure.real, h0] at hy_pos
    have _ := isProbabilityMeasure_condProbLaw hZ hnc
    have _ := isProbabilityMeasure_condProbLaw hZ hnp
    have hfin : klDiv (condProbLaw Z_disc Xcurr P (Xcurr ω))
        (condProbLaw Z_disc Xprev P (Xprev ω)) ≠ ∞ :=
      klDiv_ne_top_iff.2 ⟨condProbLaw_ac_of_markov hXcurr hXprev hZ hmarkov hxy_pos,
        Integrable.of_finite⟩
    have _ : IsProbabilityMeasure ((condProbLaw Z_disc Xcurr P (Xcurr ω)).map φ) :=
      (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).2 inferInstance
    have _ : IsProbabilityMeasure ((condProbLaw Z_disc Xprev P (Xprev ω)).map φ) :=
      (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).2 inferInstance
    obtain ⟨hμE_bdd, h1⟩ := condProbLaw_map_bdd_and_integral hZ φ hZ_bdd hnc
    obtain ⟨hνE_bdd, h2⟩ := condProbLaw_map_bdd_and_integral hZ φ hZ_bdd hnp
    have hkl_dp := klDiv_map_le (condProbLaw Z_disc Xcurr P (Xcurr ω))
      (condProbLaw Z_disc Xprev P (Xprev ω)) (g := φ) Measurable.of_discrete
    rw [← h1, ← h2]
    exact (norm_integral_sub_integral_sq_le_two_mul_toReal_klDiv hμE_bdd hνE_bdd
      (ne_top_of_le_ne_top hfin hkl_dp)).trans
      (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hfin hkl_dp) (by positivity))
  have hint_g : ∫ ω, g ω ∂P = 2 * B ^ 2 * expectedCondKL Xcurr Xprev Z_disc P := by
    rw [← integral_map (f := f_pair) (hXcurr.prodMk hXprev).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable, integral_fintype Integrable.of_finite,
      Fintype.sum_prod_type, expectedCondKL_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hp_real : (P.map fun ω ↦ (Xcurr ω, Xprev ω)).real {(x, y)} =
        P.real (Xcurr ⁻¹' {x} ∩ Xprev ⁻¹' {y}) := by
      rw [Measure.real, Measure.map_apply (hXcurr.prodMk hXprev) (measurableSet_singleton _),
        ← Set.singleton_prod_singleton, Set.mk_preimage_prod, Measure.real]
    simp only [f_pair, smul_eq_mul, hp_real]; ring
  exact (integral_mono_ae hdiff_int hg_int hae_le).trans_eq
    (hint_g.trans (by rw [expectedCondKL_eq_condMutualInfoRVReal hXcurr hXprev hZ hmarkov]))

/-- Discrete `C = 0` conditional Shannon entropy bound on functional discrepancy: since
`H(Xcurr | Z_disc, Xprev) ≥ 0` for discrete `Xcurr`, `Xprev - Xcurr - Z_disc` implies
`E[‖E[Z | Xcurr] - E[Z | Xprev]‖²] ≤ 2 B² H(Xcurr | Xprev)`. -/
theorem functionalRedundant_le_two_mul_sq_mul_condEntropy_discrete
    {Ω α β γ E : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [MeasurableSingletonClass β] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {P : Measure Ω} [IsProbabilityMeasure P]
    {Xprev : Ω → β} {Xcurr : Ω → α} {Z_disc : Ω → γ} (hXprev : Measurable Xprev)
    (hXcurr : Measurable Xcurr) (hZ : Measurable Z_disc) (φ : γ → E) {B : ℝ}
    (hZ_bdd : ∀ᵐ ω ∂P, ‖φ (Z_disc ω)‖ ≤ B)
    (hmarkov : condMutualInfoRVReal Z_disc Xprev Xcurr P = 0) :
    ∫ ω, ‖P[fun ω' ↦ φ (Z_disc ω') | MeasurableSpace.comap Xcurr inferInstance] ω -
      P[fun ω' ↦ φ (Z_disc ω') | MeasurableSpace.comap Xprev inferInstance] ω‖ ^ 2 ∂P ≤
      2 * B ^ 2 * condEntropyRVReal Xcurr Xprev P := by
  have h1 := functionalRedundant_le_two_mul_sq_mul_condMutualInfo_discrete hXprev hXcurr hZ φ
    hZ_bdd hmarkov
  have hmi : condMutualInfoRVReal Z_disc Xcurr Xprev P = condEntropyRVReal Xcurr Xprev P -
      condEntropyRVReal Xcurr (fun ω ↦ (Z_disc ω, Xprev ω)) P := by
    rw [condMutualInfoRVReal_comm (P := P) hZ.aemeasurable hXcurr.aemeasurable hXprev.aemeasurable,
      condMutualInfoRVReal_eq_cond_sub (P := P) hXcurr.aemeasurable hZ.aemeasurable
        hXprev.aemeasurable]
  have hnn : 0 ≤ condEntropyRVReal Xcurr (fun ω ↦ (Z_disc ω, Xprev ω)) P :=
    condEntropyRVReal_nonneg _ _ _
  exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

/-- Discrete `C = log M` conditional probability bound on functional discrepancy: if
`P(Xcurr = x, Z_disc = z, Xprev = y) ≤ M * P(Z_disc = z, Xprev = y)` for all `(x, z, y)` with
`0 < M`, then `H(Xcurr | Z_disc, Xprev) ≥ -log M` and
`E[‖E[Z | Xcurr] - E[Z | Xprev]‖²] ≤ 2 B² (H(Xcurr | Xprev) + log M)`. -/
theorem functionalRedundant_le_two_mul_sq_mul_condEntropy_add_log_discrete
    {Ω α β γ E : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [MeasurableSingletonClass β] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {P : Measure Ω} [IsProbabilityMeasure P]
    {Xprev : Ω → β} {Xcurr : Ω → α} {Z_disc : Ω → γ} (hXprev : Measurable Xprev)
    (hXcurr : Measurable Xcurr) (hZ : Measurable Z_disc) (φ : γ → E) {B M : ℝ} (hM : 0 < M)
    (hZ_bdd : ∀ᵐ ω ∂P, ‖φ (Z_disc ω)‖ ≤ B) (hmarkov : condMutualInfoRVReal Z_disc Xprev Xcurr P = 0)
    (hcond_bdd : ∀ (x : α) (z : γ) (y : β),
      P.real (Xcurr ⁻¹' {x} ∩ (Z_disc ⁻¹' {z} ∩ Xprev ⁻¹' {y})) ≤
        M * P.real (Z_disc ⁻¹' {z} ∩ Xprev ⁻¹' {y})) :
    ∫ ω, ‖P[fun ω' ↦ φ (Z_disc ω') | MeasurableSpace.comap Xcurr inferInstance] ω -
      P[fun ω' ↦ φ (Z_disc ω') | MeasurableSpace.comap Xprev inferInstance] ω‖ ^ 2 ∂P ≤
      2 * B ^ 2 * (condEntropyRVReal Xcurr Xprev P + Real.log M) := by
  have h1 := functionalRedundant_le_two_mul_sq_mul_condMutualInfo_discrete hXprev hXcurr hZ φ
    hZ_bdd hmarkov
  have hmi : condMutualInfoRVReal Z_disc Xcurr Xprev P = condEntropyRVReal Xcurr Xprev P -
      condEntropyRVReal Xcurr (fun ω ↦ (Z_disc ω, Xprev ω)) P := by
    rw [condMutualInfoRVReal_comm (P := P) hZ.aemeasurable hXcurr.aemeasurable hXprev.aemeasurable,
      condMutualInfoRVReal_eq_cond_sub (P := P) hXcurr.aemeasurable hZ.aemeasurable
        hXprev.aemeasurable]
  have hcond_ge : -Real.log M ≤ condEntropyRVReal Xcurr (fun ω ↦ (Z_disc ω, Xprev ω)) P := by
    let W : Ω → γ × β := fun ω ↦ (Z_disc ω, Xprev ω)
    have hW : Measurable W := hZ.prodMk hXprev
    rw [condEntropyRVReal_def, condEntropyReal_def, Measure.snd_map_prodMk hXcurr hW,
      Fintype.sum_prod_type]
    have hsum_prob : (∑ z : γ, ∑ y : β, ∑ x : α,
        P.real (Xcurr ⁻¹' {x} ∩ (Z_disc ⁻¹' {z} ∩ Xprev ⁻¹' {y}))) = 1 := by
      have htot := congrArg (fun s : Set Ω ↦ P.real s) (show (Set.univ : Set Ω) =
          ⋃ p : (γ × β) × α, Xcurr ⁻¹' {p.2} ∩ (Z_disc ⁻¹' {p.1.1} ∩ Xprev ⁻¹' {p.1.2}) by
        ext ω; simp)
      rw [probReal_univ, measureReal_iUnion_fintype, Fintype.sum_prod_type] at htot
      · simp_rw [Fintype.sum_prod_type] at htot; exact htot.symm
      · intro p₁ p₂ hne; change Disjoint _ _; rw [Set.disjoint_left]; intro ω h1 h2
        exact hne (Prod.ext (Prod.ext (h1.2.1.symm.trans h2.2.1) (h1.2.2.symm.trans h2.2.2))
          (h1.1.symm.trans h2.1))
      · exact fun p ↦ (hXcurr (measurableSet_singleton p.2)).inter
          ((hZ (measurableSet_singleton p.1.1)).inter (hXprev (measurableSet_singleton p.1.2)))
    rw [show -Real.log M = ∑ z : γ, ∑ y : β, ∑ x : α,
        P.real (Xcurr ⁻¹' {x} ∩ (Z_disc ⁻¹' {z} ∩ Xprev ⁻¹' {y})) * (-Real.log M) by
      simp_rw [← Finset.sum_mul]; rw [hsum_prob, one_mul]]
    refine Finset.sum_le_sum fun z _ ↦ Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun x _ ↦ ?_
    have hW_pre : W ⁻¹' {(z, y)} = Z_disc ⁻¹' {z} ∩ Xprev ⁻¹' {y} := by ext ω; simp [W]
    have hnum : (P.map fun ω ↦ (Xcurr ω, W ω)).real {(x, (z, y))} =
        P.real (Xcurr ⁻¹' {x} ∩ (Z_disc ⁻¹' {z} ∩ Xprev ⁻¹' {y})) := by
      rw [Measure.real, Measure.map_apply (hXcurr.prodMk hW) (measurableSet_singleton _),
        ← Set.singleton_prod_singleton, Set.mk_preimage_prod, hW_pre, Measure.real]
    have hden : (P.map W).real {(z, y)} = P.real (Z_disc ⁻¹' {z} ∩ Xprev ⁻¹' {y}) := by
      rw [Measure.real, Measure.map_apply hW (measurableSet_singleton _), hW_pre, Measure.real]
    rw [hnum, hden]
    by_cases h0 : P.real (Xcurr ⁻¹' {x} ∩ (Z_disc ⁻¹' {z} ∩ Xprev ⁻¹' {y})) = 0
    · simp [h0]
    · have hpos := lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
      have hinv_le : M⁻¹ ≤ P.real (Z_disc ⁻¹' {z} ∩ Xprev ⁻¹' {y}) /
          P.real (Xcurr ⁻¹' {x} ∩ (Z_disc ⁻¹' {z} ∩ Xprev ⁻¹' {y})) := by
        rw [le_div_iff₀ hpos, inv_mul_le_iff₀ hM]; exact hcond_bdd x z y
      rw [← Real.log_inv]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (inv_pos.2 hM) hinv_le) hpos.le
  exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

/-- Strict informational-to-functional redundancy implication (`IsFunctionalRedundant`) for
discrete representations when `0 < B`. -/
theorem functionalRedundant_of_isInformationalRedundant_discrete
    {Ω α β γ E : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [MeasurableSingletonClass β] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {P : Measure Ω} [IsProbabilityMeasure P]
    {Xprev : Ω → β} {Xcurr : Ω → α} {Z_disc : Ω → γ} (hXprev : Measurable Xprev)
    (hXcurr : Measurable Xcurr) (hZ : Measurable Z_disc) (φ : γ → E) {B ε : ℝ} (hB : 0 < B)
    (hZ_bdd : ∀ᵐ ω ∂P, ‖φ (Z_disc ω)‖ ≤ B) (hmarkov : condMutualInfoRVReal Z_disc Xprev Xcurr P = 0)
    (hinfo : IsInformationalRedundant Xprev Xcurr P ε) :
    IsFunctionalRedundant (fun ω ↦ φ (Z_disc ω)) Xprev Xcurr P (2 * B ^ 2 * ε) := by
  rw [isFunctionalRedundant_iff]; rw [isInformationalRedundant_iff] at hinfo
  let Z : Ω → E := fun ω ↦ φ (Z_disc ω)
  have hZ_meas : Measurable Z := Measurable.of_discrete.comp hZ
  have hmem : MemLp Z 2 P := MemLp.of_bound hZ_meas.aestronglyMeasurable B hZ_bdd
  refine ⟨Integrable.of_bound hZ_meas.aestronglyMeasurable B hZ_bdd,
    ((MemLp.condExp (m := MeasurableSpace.comap Xcurr inferInstance) one_le_two hmem).sub
      (MemLp.condExp (m := MeasurableSpace.comap Xprev inferInstance) one_le_two
        hmem)).integrable_norm_pow two_ne_zero, ?_⟩
  exact lt_of_le_of_lt (functionalRedundant_le_two_mul_sq_mul_condEntropy_discrete hXprev hXcurr hZ
    φ hZ_bdd hmarkov) (mul_lt_mul_of_pos_left hinfo (by positivity))

/-! ### Continuous / Differential-Entropy Informational-to-Functional Redundancy Bounds -/

/-- Conditional differential entropy `h_ν(X | W) = ∫ ω, (relDiffEntropy ν (η (W ω))).toReal ∂P`
of a conditional probability kernel `η : Kernel α 𝓧` along `W : Ω → α` relative to `ν`. -/
@[nolint defsWithUnderscore]
noncomputable def condRelDiffEntropy {Ω α 𝓧 : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace 𝓧] (ν : Measure 𝓧) (W : Ω → α) (η : Kernel α 𝓧) (P : Measure Ω) : ℝ :=
  ∫ ω, (relDiffEntropy ν (η (W ω))).toReal ∂P

/-- Definitional unfolding of `condRelDiffEntropy`. -/
theorem condRelDiffEntropy_def {Ω α 𝓧 : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace 𝓧] (ν : Measure 𝓧) (W : Ω → α) (η : Kernel α 𝓧) (P : Measure Ω) :
    condRelDiffEntropy ν W η P = ∫ ω, (relDiffEntropy ν (η (W ω))).toReal ∂P := by rfl

/-- General Markov-kernel conditional mutual information bound on functional discrepancy: for
`Z : Ω → E` (`‖Z ω‖ ≤ B` a.s.) and regular conditional Markov kernels `κCurr`, `κPrev`, `κZXY`
satisfying `Xprev - Xcurr - Z`, `E[‖E[Z | Xcurr] - E[Z | Xprev]‖²] ≤ 2 B² I(Z; Xcurr | Xprev)`. -/
theorem functionalRedundant_le_two_mul_sq_mul_condMutualInfo_kernel
    {Ω 𝓧₁ 𝓧₂ E : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧₁] [MeasurableSpace 𝓧₂]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {P : Measure Ω} [IsProbabilityMeasure P]
    (Xprev : Ω → 𝓧₁) (Xcurr : Ω → 𝓧₂) {Z : Ω → E} (hZ_meas : AEStronglyMeasurable Z P) {B : ℝ}
    (hZ_bdd : ∀ᵐ ω ∂P, ‖Z ω‖ ≤ B) (κCurr : Kernel 𝓧₂ E) (κPrev : Kernel 𝓧₁ E)
    (κZXY : Kernel (𝓧₂ × 𝓧₁) E) [IsMarkovKernel κCurr] [IsMarkovKernel κPrev]
    (hce_curr : P[Z | MeasurableSpace.comap Xcurr inferInstance] =ᵐ[P]
      fun ω ↦ ∫ z, z ∂(κCurr (Xcurr ω)))
    (hce_prev : P[Z | MeasurableSpace.comap Xprev inferInstance] =ᵐ[P]
      fun ω ↦ ∫ z, z ∂(κPrev (Xprev ω)))
    (hκCurr_bdd : ∀ x, ∀ᵐ z ∂(κCurr x), ‖z‖ ≤ B) (hκPrev_bdd : ∀ y, ∀ᵐ z ∂(κPrev y), ‖z‖ ≤ B)
    (hfin_ae : ∀ᵐ ω ∂P, klDiv (κCurr (Xcurr ω)) (κPrev (Xprev ω)) ≠ ∞)
    (hmarkov : ∀ᵐ ω ∂P, κZXY (Xcurr ω, Xprev ω) = κCurr (Xcurr ω))
    (hkl_int : Integrable (fun ω ↦ (klDiv (κZXY (Xcurr ω, Xprev ω)) (κPrev (Xprev ω))).toReal) P) :
    ∫ ω, ‖P[Z | MeasurableSpace.comap Xcurr inferInstance] ω -
      P[Z | MeasurableSpace.comap Xprev inferInstance] ω‖ ^ 2 ∂P ≤
      2 * B ^ 2 * ∫ ω, (klDiv (κZXY (Xcurr ω, Xprev ω)) (κPrev (Xprev ω))).toReal ∂P := by
  have hmem : MemLp Z 2 P := MemLp.of_bound hZ_meas B hZ_bdd
  have hdiff_int : Integrable (fun ω ↦
      ‖P[Z | MeasurableSpace.comap Xcurr inferInstance] ω -
        P[Z | MeasurableSpace.comap Xprev inferInstance] ω‖ ^ 2) P :=
    ((MemLp.condExp (m := MeasurableSpace.comap Xcurr inferInstance) one_le_two hmem).sub
      (MemLp.condExp (m := MeasurableSpace.comap Xprev inferInstance) one_le_two
        hmem)).integrable_norm_pow two_ne_zero
  have hkl_int' : Integrable (fun ω ↦
      2 * B ^ 2 * (klDiv (κCurr (Xcurr ω)) (κPrev (Xprev ω))).toReal) P :=
    (hkl_int.const_mul (2 * B ^ 2)).congr (hmarkov.mono fun _ hω ↦ by dsimp only; rw [hω])
  have hae_le : (fun ω ↦ ‖P[Z | MeasurableSpace.comap Xcurr inferInstance] ω -
      P[Z | MeasurableSpace.comap Xprev inferInstance] ω‖ ^ 2) ≤ᵐ[P]
      fun ω ↦ 2 * B ^ 2 * (klDiv (κCurr (Xcurr ω)) (κPrev (Xprev ω))).toReal := by
    filter_upwards [hce_curr, hce_prev, hfin_ae] with ω hc hp hfin
    rw [hc, hp]
    exact norm_integral_sub_integral_sq_le_two_mul_toReal_klDiv
      (hκCurr_bdd (Xcurr ω)) (hκPrev_bdd (Xprev ω)) hfin
  exact (integral_mono_ae hdiff_int hkl_int' hae_le).trans_eq ((integral_const_mul _ _).trans
    (by rw [integral_klDiv_kernel_eq_condMutualInfo Xcurr Xprev κCurr κPrev κZXY hmarkov]))

private lemma condRelDiffEntropy_eq_log_sub_toReal_lintegral {Ω α 𝓧 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace 𝓧]
    [MeasurableSpace.CountablyGenerated 𝓧] {P : Measure Ω} [IsProbabilityMeasure P]
    (ν : Measure 𝓧) [IsFiniteMeasure ν] [NeZero ν] {W : Ω → α} (hW : Measurable W)
    (η : Kernel α 𝓧) [IsMarkovKernel η]
    (hfin : (∫⁻ ω, klDiv (η (W ω)) ((ν Set.univ)⁻¹ • ν) ∂P) ≠ ∞) :
    condRelDiffEntropy ν W η P = Real.log (ν.real Set.univ) -
      (∫⁻ ω, klDiv (η (W ω)) ((ν Set.univ)⁻¹ • ν) ∂P).toReal := by
  let u : Measure 𝓧 := (ν Set.univ)⁻¹ • ν
  have _ : IsProbabilityMeasure u := ⟨by
    rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel (NeZero.ne _) (measure_ne_top ν _)]⟩
  have hmeas : Measurable fun ω ↦ klDiv (η (W ω)) u :=
    (Kernel.measurable_klDiv η (Kernel.const α u)).comp hW
  have hae_lt : ∀ᵐ ω ∂P, klDiv (η (W ω)) u < ∞ := ae_lt_top hmeas hfin
  have hae_eq : (fun ω ↦ (relDiffEntropy ν (η (W ω))).toReal) =ᵐ[P]
      fun ω ↦ Real.log (ν.real Set.univ) - (klDiv (η (W ω)) u).toReal := by
    filter_upwards [hae_lt] with ω hω
    rw [relDiffEntropy_eq_log_measureReal_univ_sub_klDiv ν (η (W ω)),
      ← EReal.coe_ennreal_toReal hω.ne, ← EReal.coe_sub, EReal.toReal_coe]
  rw [condRelDiffEntropy_def, integral_congr_ae hae_eq,
    integral_sub (integrable_const _)
      (integrable_toReal_of_lintegral_ne_top hmeas.aemeasurable hfin),
    integral_const, probReal_univ, one_smul, integral_toReal hmeas.aemeasurable hae_lt]

/-- Conditional differential-entropy chain rule along a Markov chain `Xprev - Xcurr - Z` relative
to a finite nonzero reference measure `ν` on `𝓧₂` (such as surface measure on the compact unit
sphere): `E[D(P_{Z | Xcurr} ‖ P_{Z | Xprev})] = h_ν(Xcurr | Xprev) - h_ν(Xcurr | Z, Xprev)`. -/
theorem integral_klDiv_kernel_eq_condRelDiffEntropy_sub {Ω 𝓧₁ 𝓧₂ E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝓧₁] [MeasurableSpace 𝓧₂]
    [MeasurableSpace.CountablyGenerated 𝓧₂] [MeasurableSpace E]
    [MeasurableSpace.CountablyGenerated E] {P : Measure Ω} [IsProbabilityMeasure P]
    (ν : Measure 𝓧₂) [IsFiniteMeasure ν] [NeZero ν] {Xprev : Ω → 𝓧₁} {Xcurr : Ω → 𝓧₂} {Z : Ω → E}
    (hXprev : Measurable Xprev) (hXcurr : Measurable Xcurr) (hZ : Measurable Z)
    (κCurr : Kernel 𝓧₂ E) [IsMarkovKernel κCurr] (κPrev : Kernel 𝓧₁ E) [IsMarkovKernel κPrev]
    (ηXY : Kernel 𝓧₁ 𝓧₂) [IsMarkovKernel ηXY] (ηXZY : Kernel (E × 𝓧₁) 𝓧₂) [IsMarkovKernel ηXZY]
    (hXY_law : P.map (fun ω ↦ (Xprev ω, Xcurr ω)) = (P.map Xprev) ⊗ₘ ηXY)
    (hXZ_law : P.map (fun ω ↦ (Xprev ω, Z ω)) = (P.map Xprev) ⊗ₘ κPrev)
    (hbayes : ∀ᵐ y ∂(P.map Xprev), ((κPrev y) ⊗ₘ (ηXZY.comap (fun z ↦ (z, y))
      (measurable_id.prodMk measurable_const))).map Prod.swap = (ηXY y) ⊗ₘ κCurr)
    (hkl_fin : (∫⁻ ω, klDiv (ηXZY (Z ω, Xprev ω)) ((ν Set.univ)⁻¹ • ν) ∂P) ≠ ∞) :
    ∫ ω, (klDiv (κCurr (Xcurr ω)) (κPrev (Xprev ω))).toReal ∂P =
      condRelDiffEntropy ν Xprev ηXY P - condRelDiffEntropy ν (fun ω ↦ (Z ω, Xprev ω)) ηXZY P := by
  let u : Measure 𝓧₂ := (ν Set.univ)⁻¹ • ν
  have _ : IsProbabilityMeasure u := ⟨by
    rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel (NeZero.ne _) (measure_ne_top ν _)]⟩
  have hl_eq := lintegral_klDiv_bayes_markov_joint u hXprev hXcurr hZ κCurr κPrev ηXY ηXZY
    hXY_law hXZ_law hbayes
  have hZ_fin : (∫⁻ ω, klDiv (κCurr (Xcurr ω)) (κPrev (Xprev ω)) ∂P) ≠ ∞ :=
    fun h ↦ hkl_fin (by rw [hl_eq, h, top_add])
  have hXY_fin : (∫⁻ ω, klDiv (ηXY (Xprev ω)) u ∂P) ≠ ∞ :=
    fun h ↦ hkl_fin (by rw [hl_eq, h, add_top])
  have hmZ : Measurable fun ω ↦ klDiv (κCurr (Xcurr ω)) (κPrev (Xprev ω)) :=
    (Kernel.measurable_klDiv (κCurr.comap Prod.fst measurable_fst)
      (κPrev.comap Prod.snd measurable_snd)).comp (hXcurr.prodMk hXprev)
  have htoReal_eq := congrArg ENNReal.toReal hl_eq
  rw [ENNReal.toReal_add hZ_fin hXY_fin] at htoReal_eq
  rw [integral_toReal hmZ.aemeasurable (ae_lt_top hmZ hZ_fin),
    condRelDiffEntropy_eq_log_sub_toReal_lintegral ν hXprev ηXY hXY_fin,
    condRelDiffEntropy_eq_log_sub_toReal_lintegral ν (hZ.prodMk hXprev) ηXZY hkl_fin]
  linarith

/-- Continuous conditional differential-entropy bound (`-C` regime): on a finite nonzero reference
measure `ν`, if `Xprev - Xcurr - Z` holds via regular conditional Markov kernels and
`condRelDiffEntropy ν (fun ω ↦ (Z ω, Xprev ω)) ηXZY P ≥ -C`, then
`E[‖E[Z | Xcurr] - E[Z | Xprev]‖²] ≤ 2 B² (h_ν(Xcurr | Xprev) + C)`. -/
theorem functionalRedundant_le_two_mul_sq_mul_condRelDiffEntropy_add
    {Ω 𝓧₁ 𝓧₂ E : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧₁] [MeasurableSpace 𝓧₂]
    [MeasurableSpace.CountablyGenerated 𝓧₂] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsProbabilityMeasure P] (ν : Measure 𝓧₂) [IsFiniteMeasure ν] [NeZero ν]
    {Xprev : Ω → 𝓧₁} {Xcurr : Ω → 𝓧₂} {Z : Ω → E} (hXprev : Measurable Xprev)
    (hXcurr : Measurable Xcurr) (hZ : Measurable Z) {B C : ℝ} (hZ_bdd : ∀ᵐ ω ∂P, ‖Z ω‖ ≤ B)
    (κCurr : Kernel 𝓧₂ E) [IsMarkovKernel κCurr] (κPrev : Kernel 𝓧₁ E) [IsMarkovKernel κPrev]
    (ηXY : Kernel 𝓧₁ 𝓧₂) [IsMarkovKernel ηXY] (ηXZY : Kernel (E × 𝓧₁) 𝓧₂) [IsMarkovKernel ηXZY]
    (hce_curr : P[Z | MeasurableSpace.comap Xcurr inferInstance] =ᵐ[P]
      fun ω ↦ ∫ z, z ∂(κCurr (Xcurr ω)))
    (hce_prev : P[Z | MeasurableSpace.comap Xprev inferInstance] =ᵐ[P]
      fun ω ↦ ∫ z, z ∂(κPrev (Xprev ω)))
    (hκCurr_bdd : ∀ x, ∀ᵐ z ∂(κCurr x), ‖z‖ ≤ B) (hκPrev_bdd : ∀ y, ∀ᵐ z ∂(κPrev y), ‖z‖ ≤ B)
    (hXY_law : P.map (fun ω ↦ (Xprev ω, Xcurr ω)) = (P.map Xprev) ⊗ₘ ηXY)
    (hXZ_law : P.map (fun ω ↦ (Xprev ω, Z ω)) = (P.map Xprev) ⊗ₘ κPrev)
    (hbayes : ∀ᵐ y ∂(P.map Xprev), ((κPrev y) ⊗ₘ (ηXZY.comap (fun z ↦ (z, y))
      (measurable_id.prodMk measurable_const))).map Prod.swap = (ηXY y) ⊗ₘ κCurr)
    (hkl_fin : (∫⁻ ω, klDiv (ηXZY (Z ω, Xprev ω)) ((ν Set.univ)⁻¹ • ν) ∂P) ≠ ∞)
    (h_lower : -C ≤ condRelDiffEntropy ν (fun ω ↦ (Z ω, Xprev ω)) ηXZY P) :
    ∫ ω, ‖P[Z | MeasurableSpace.comap Xcurr inferInstance] ω -
      P[Z | MeasurableSpace.comap Xprev inferInstance] ω‖ ^ 2 ∂P ≤
      2 * B ^ 2 * (condRelDiffEntropy ν Xprev ηXY P + C) := by
  let u : Measure 𝓧₂ := (ν Set.univ)⁻¹ • ν
  have _ : IsProbabilityMeasure u := ⟨by
    rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel (NeZero.ne _) (measure_ne_top ν _)]⟩
  have hl_eq := lintegral_klDiv_bayes_markov_joint u hXprev hXcurr hZ κCurr κPrev ηXY ηXZY
    hXY_law hXZ_law hbayes
  have hZ_fin : (∫⁻ ω, klDiv (κCurr (Xcurr ω)) (κPrev (Xprev ω)) ∂P) ≠ ∞ :=
    fun h ↦ hkl_fin (by rw [hl_eq, h, top_add])
  have hmZ : Measurable fun ω ↦ klDiv (κCurr (Xcurr ω)) (κPrev (Xprev ω)) :=
    (Kernel.measurable_klDiv (κCurr.comap Prod.fst measurable_fst)
      (κPrev.comap Prod.snd measurable_snd)).comp (hXcurr.prodMk hXprev)
  have hcmi := functionalRedundant_le_two_mul_sq_mul_condMutualInfo_kernel Xprev Xcurr
    hZ.aestronglyMeasurable hZ_bdd κCurr κPrev (κCurr.comap Prod.fst measurable_fst)
    hce_curr hce_prev hκCurr_bdd hκPrev_bdd ((ae_lt_top hmZ hZ_fin).mono fun _ h ↦ h.ne)
    (Filter.Eventually.of_forall fun _ ↦ rfl)
    (integrable_toReal_of_lintegral_ne_top hmZ.aemeasurable hZ_fin)
  have hchain := integral_klDiv_kernel_eq_condRelDiffEntropy_sub ν hXprev hXcurr hZ
    κCurr κPrev ηXY ηXZY hXY_law hXZ_law hbayes hkl_fin
  change ∫ ω, ‖P[Z | MeasurableSpace.comap Xcurr inferInstance] ω -
      P[Z | MeasurableSpace.comap Xprev inferInstance] ω‖ ^ 2 ∂P ≤
      2 * B ^ 2 * ∫ ω, (klDiv (κCurr (Xcurr ω)) (κPrev (Xprev ω))).toReal ∂P at hcmi
  rw [hchain] at hcmi
  exact hcmi.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

/-- A probability density `p` wrt `ν` bounded `ν`-almost everywhere by `M` satisfies
`-Real.log M ≤ -∫ x, p x * Real.log (p x) ∂ν`. -/
theorem neg_log_le_neg_integral_density_mul_log {𝓧 : Type*} [MeasurableSpace 𝓧]
    {ν : Measure 𝓧} {p : 𝓧 → ℝ} {M : ℝ} (hp_nn : ∀ᵐ x ∂ν, 0 ≤ p x) (hp_le : ∀ᵐ x ∂ν, p x ≤ M)
    (hp_int : Integrable p ν) (hp_one : ∫ x, p x ∂ν = 1)
    (hplog_int : Integrable (fun x ↦ p x * Real.log (p x)) ν) :
    -Real.log M ≤ -∫ x, p x * Real.log (p x) ∂ν := by
  have hint_le : ∫ x, p x * Real.log (p x) ∂ν ≤ Real.log M := by
    refine (integral_mono_ae hplog_int (hp_int.mul_const (Real.log M)) ?_).trans_eq
      ((integral_mul_const _ _).trans (by rw [hp_one, one_mul]))
    filter_upwards [hp_nn, hp_le] with x hx_nn hx_le
    rcases hx_nn.eq_or_lt with h0 | hpos
    · simp [← h0]
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos hx_le) hx_nn
  linarith

private lemma neg_log_le_relDiffEntropy_and_klDiv_le_of_rnDeriv_le {𝓧 : Type*} [MeasurableSpace 𝓧]
    {ν μ : Measure 𝓧} [IsFiniteMeasure ν] [NeZero ν] [IsProbabilityMeasure μ] {M : ℝ} (hM : 0 < M)
    (hac : μ ≪ ν) (hle : ∀ᵐ x ∂ν, (μ.rnDeriv ν x).toReal ≤ M) :
    -Real.log M ≤ (relDiffEntropy ν μ).toReal ∧ klDiv μ ((ν Set.univ)⁻¹ • ν) ≤
      ENNReal.ofReal (Real.log (ν.real Set.univ) + Real.log M) := by
  let p : 𝓧 → ℝ := fun x ↦ (μ.rnDeriv ν x).toReal
  let K : ℝ := max 1 M
  have hlogK_nn : 0 ≤ Real.log K := Real.log_nonneg (le_max_left 1 M)
  have hMK_nn : 0 ≤ M * Real.log K := mul_nonneg hM.le hlogK_nn
  have hplog_meas : AEStronglyMeasurable (fun x ↦ p x * Real.log (p x)) ν :=
    ((Measure.measurable_rnDeriv μ ν).ennreal_toReal.mul (Real.measurable_log.comp
      (Measure.measurable_rnDeriv μ ν).ennreal_toReal)).aestronglyMeasurable
  have hplog_int : Integrable (fun x ↦ p x * Real.log (p x)) ν := by
    refine Integrable.of_bound hplog_meas (1 + M * Real.log K) ?_
    filter_upwards [hle] with x hx_le
    have hx_nn : 0 ≤ p x := ENNReal.toReal_nonneg
    have hlow : -1 ≤ p x * Real.log (p x) := by
      have hk := klFun_nonneg hx_nn; rw [klFun] at hk; linarith
    have hhigh : p x * Real.log (p x) ≤ M * Real.log K := by
      rcases hx_nn.eq_or_lt with h0 | hpos
      · rw [← h0, zero_mul]; exact hMK_nn
      · exact (mul_le_mul_of_nonneg_left
          (Real.log_le_log hpos (hx_le.trans (le_max_right 1 M))) hx_nn).trans
          (mul_le_mul_of_nonneg_right hx_le hlogK_nn)
    rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith, by linarith⟩
  have hp_one : ∫ x, p x ∂ν = 1 := by rw [Measure.integral_toReal_rnDeriv hac, probReal_univ]
  have hlow_int := neg_log_le_neg_integral_density_mul_log (Filter.Eventually.of_forall fun _ ↦
    ENNReal.toReal_nonneg) hle Measure.integrable_toReal_rnDeriv hp_one hplog_int
  have hrel_coe : relDiffEntropy ν μ = ((-∫ x, p x * Real.log (p x) ∂ν : ℝ) : EReal) :=
    relDiffEntropy_of_integrable hac hplog_int
  have hbridge := relDiffEntropy_eq_log_measureReal_univ_sub_klDiv ν μ
  rw [hrel_coe] at hbridge
  set D := klDiv μ ((ν Set.univ)⁻¹ • ν)
  have hD_fin : D ≠ ∞ := fun htop ↦ by
    rw [htop, EReal.coe_ennreal_top, EReal.sub_top] at hbridge; exact EReal.coe_ne_bot _ hbridge
  rw [← EReal.coe_ennreal_toReal hD_fin, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at hbridge
  exact ⟨by rw [hrel_coe, EReal.toReal_coe]; exact hlow_int,
    ENNReal.ofReal_toReal hD_fin ▸ ENNReal.ofReal_le_ofReal (by linarith)⟩

/-- Continuous conditional differential-entropy bound (`C = log M` bounded conditional density
regime): if `ηXZY w ≪ ν` and `((ηXZY w).rnDeriv ν x).toReal ≤ M` (`0 < M`) `ν`-a.e. for all `w`,
then `-Real.log M ≤ h_ν(Xcurr | Z, Xprev)` and
`E[‖E[Z | Xcurr] - E[Z | Xprev]‖²] ≤ 2 B² (h_ν(Xcurr | Xprev) + log M)`. -/
theorem functionalRedundant_le_two_mul_sq_mul_condRelDiffEntropy_add_log
    {Ω 𝓧₁ 𝓧₂ E : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧₁] [MeasurableSpace 𝓧₂]
    [MeasurableSpace.CountablyGenerated 𝓧₂] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsProbabilityMeasure P] (ν : Measure 𝓧₂) [IsFiniteMeasure ν] [NeZero ν]
    {Xprev : Ω → 𝓧₁} {Xcurr : Ω → 𝓧₂} {Z : Ω → E} (hXprev : Measurable Xprev)
    (hXcurr : Measurable Xcurr) (hZ : Measurable Z) {B M : ℝ} (hM : 0 < M)
    (hZ_bdd : ∀ᵐ ω ∂P, ‖Z ω‖ ≤ B) (κCurr : Kernel 𝓧₂ E) [IsMarkovKernel κCurr]
    (κPrev : Kernel 𝓧₁ E) [IsMarkovKernel κPrev] (ηXY : Kernel 𝓧₁ 𝓧₂) [IsMarkovKernel ηXY]
    (ηXZY : Kernel (E × 𝓧₁) 𝓧₂) [IsMarkovKernel ηXZY]
    (hce_curr : P[Z | MeasurableSpace.comap Xcurr inferInstance] =ᵐ[P]
      fun ω ↦ ∫ z, z ∂(κCurr (Xcurr ω)))
    (hce_prev : P[Z | MeasurableSpace.comap Xprev inferInstance] =ᵐ[P]
      fun ω ↦ ∫ z, z ∂(κPrev (Xprev ω)))
    (hκCurr_bdd : ∀ x, ∀ᵐ z ∂(κCurr x), ‖z‖ ≤ B) (hκPrev_bdd : ∀ y, ∀ᵐ z ∂(κPrev y), ‖z‖ ≤ B)
    (hXY_law : P.map (fun ω ↦ (Xprev ω, Xcurr ω)) = (P.map Xprev) ⊗ₘ ηXY)
    (hXZ_law : P.map (fun ω ↦ (Xprev ω, Z ω)) = (P.map Xprev) ⊗ₘ κPrev)
    (hbayes : ∀ᵐ y ∂(P.map Xprev), ((κPrev y) ⊗ₘ (ηXZY.comap (fun z ↦ (z, y))
      (measurable_id.prodMk measurable_const))).map Prod.swap = (ηXY y) ⊗ₘ κCurr)
    (hac : ∀ w, ηXZY w ≪ ν) (hcond_bdd : ∀ w, ∀ᵐ x ∂ν, ((ηXZY w).rnDeriv ν x).toReal ≤ M) :
    -Real.log M ≤ condRelDiffEntropy ν (fun ω ↦ (Z ω, Xprev ω)) ηXZY P ∧
      ∫ ω, ‖P[Z | MeasurableSpace.comap Xcurr inferInstance] ω -
        P[Z | MeasurableSpace.comap Xprev inferInstance] ω‖ ^ 2 ∂P ≤
        2 * B ^ 2 * (condRelDiffEntropy ν Xprev ηXY P + Real.log M) := by
  let u : Measure 𝓧₂ := (ν Set.univ)⁻¹ • ν
  have _ : IsProbabilityMeasure u := ⟨by
    rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel (NeZero.ne _) (measure_ne_top ν _)]⟩
  have hpt := fun w ↦ neg_log_le_relDiffEntropy_and_klDiv_le_of_rnDeriv_le hM (hac w) (hcond_bdd w)
  have hkl_fin : (∫⁻ ω, klDiv (ηXZY (Z ω, Xprev ω)) u ∂P) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (lintegral_mono fun ω ↦ (hpt (Z ω, Xprev ω)).2)
    rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_ne_top
  have hmXZY : Measurable fun ω ↦ klDiv (ηXZY (Z ω, Xprev ω)) u :=
    (Kernel.measurable_klDiv ηXZY (Kernel.const (E × 𝓧₁) u)).comp (hZ.prodMk hXprev)
  have hrel_int : Integrable (fun ω ↦ (relDiffEntropy ν (ηXZY (Z ω, Xprev ω))).toReal) P := by
    refine ((integrable_const (Real.log (ν.real Set.univ))).sub
      (integrable_toReal_of_lintegral_ne_top hmXZY.aemeasurable hkl_fin)).congr ?_
    filter_upwards [ae_lt_top hmXZY hkl_fin] with ω hω
    rw [relDiffEntropy_eq_log_measureReal_univ_sub_klDiv ν (ηXZY (Z ω, Xprev ω)),
      ← EReal.coe_ennreal_toReal hω.ne, ← EReal.coe_sub, EReal.toReal_coe]; rfl
  have h_lower : -Real.log M ≤ condRelDiffEntropy ν (fun ω ↦ (Z ω, Xprev ω)) ηXZY P := by
    rw [condRelDiffEntropy_def, show -Real.log M = ∫ _, -Real.log M ∂P by
      rw [integral_const, probReal_univ, one_smul]]
    exact integral_mono (integrable_const _) hrel_int fun ω ↦ (hpt (Z ω, Xprev ω)).1
  exact ⟨h_lower, functionalRedundant_le_two_mul_sq_mul_condRelDiffEntropy_add ν hXprev hXcurr hZ
    hZ_bdd κCurr κPrev ηXY ηXZY hce_curr hce_prev hκCurr_bdd hκPrev_bdd hXY_law hXZ_law hbayes
    hkl_fin h_lower⟩

/-! ### Domain-authentic non-vacuity witness -/

private lemma norm_withLp_bounds {V T : Type*} [SeminormedAddCommGroup V]
    [SeminormedAddCommGroup T] (w : WithLp 2 (V × T)) :
    ‖w‖ ≤ ‖w.fst‖ + ‖w.snd‖ ∧ ‖w.fst‖ ≤ ‖w‖ ∧ ‖w.snd‖ ≤ ‖w‖ := by
  rw [WithLp.prod_norm_eq_of_L2]
  exact ⟨Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [norm_nonneg w.fst, norm_nonneg w.snd]⟩,
    Real.le_sqrt_of_sq_le (by nlinarith), Real.le_sqrt_of_sq_le (by nlinarith)⟩

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` and a coupled 3-state discrete Markov chain:
1. A non-identity 3-layer `VlmLayer` with `lam = 1 / 2 ≠ 1`, `ε = 1 > 0`, and `δ = 1 > 0`
   satisfies the closed-form Late Entry (`L = 2, n = 3`) and Early Exit (`L = 1, n = 3`) bounds on
   a nonzero input state `x₀` with `vlmForward layers x₀ 3 ≠ x₀`.
2. On `Bool × Bool × Bool`, a coupled Markov chain `Xprev - Xcurr - Z` with `‖Z ω‖ ≤ 1` achieves
   strictly positive functional discrepancy `0 < E[‖E[Z | Xcurr] - E[Z | Xprev]‖²]` bounded above
   by `2 * 1² * H(Xcurr | Xprev)`. -/
theorem vlmLayer_redundancy_nonvacuous_witness :
    (∃ (layers : ℕ → VlmLayer (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
       (x₀ : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))),
       x₀.fst ≠ 0 ∧ vlmForward layers x₀ 3 ≠ x₀ ∧
       ‖vlmForward layers x₀ 3 - vlmLateEntryOutput layers 2 3 x₀‖ ≤
         (3 / 2 : ℝ) * (((2 - 1 : ℕ) : ℝ) * 1 + 1 * (((1 / 2 : ℝ) ^ 2 - 1) / (1 / 2 - 1))) ∧
       ‖vlmForward layers x₀ 3 - vlmEarlyExitOutput layers 1 3 x₀‖ ≤
         ((3 - 1 : ℕ) : ℝ) * 1 + 1 * (((1 / 2 : ℝ) ^ (3 - 1 - 1) - 1) / (1 / 2 - 1))) ∧
    (∃ (P : Measure (Bool × Bool × Bool)) (Xprev Xcurr Z_disc : Bool × Bool × Bool → Bool)
       (φ : Bool → EuclideanSpace ℝ (Fin 2)),
       IsProbabilityMeasure P ∧ Measurable Xprev ∧ Measurable Xcurr ∧ Measurable Z_disc ∧
       (∀ ω, ‖φ (Z_disc ω)‖ ≤ 1) ∧ condMutualInfoRVReal Z_disc Xprev Xcurr P = 0 ∧
       0 < ∫ ω, ‖P[fun ω' ↦ φ (Z_disc ω') | MeasurableSpace.comap Xcurr inferInstance] ω -
         P[fun ω' ↦ φ (Z_disc ω') | MeasurableSpace.comap Xprev inferInstance] ω‖ ^ 2 ∂P ∧
       ∫ ω, ‖P[fun ω' ↦ φ (Z_disc ω') | MeasurableSpace.comap Xcurr inferInstance] ω -
         P[fun ω' ↦ φ (Z_disc ω') | MeasurableSpace.comap Xprev inferInstance] ω‖ ^ 2 ∂P ≤
         2 * 1 ^ 2 * condEntropyRVReal Xcurr Xprev P) := by
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let e₀ : E₂ := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]; simp [e₀]
  refine ⟨?_, ?_⟩
  · let layer : VlmLayer E₂ E₂ :=
      { vis := fun v _ ↦ (2⁻¹ : ℝ) • v, text := fun v t ↦ (2⁻¹ : ℝ) • v + (2⁻¹ : ℝ) • t }
    let layers : ℕ → VlmLayer E₂ E₂ := fun _ ↦ layer
    let x₀ : WithLp 2 (E₂ × E₂) := WithLp.toLp 2 (e₀, e₀)
    have hfst : ∀ k : ℕ, ‖(vlmForward layers x₀ k).fst‖ = (2⁻¹ : ℝ) ^ k := fun k ↦ by
      induction k with
      | zero => simp [x₀, he₀_norm]
      | succ k ih =>
        rw [vlmForward_succ, VlmLayer.step_fst]; dsimp only [layers, layer]
        rw [norm_smul, Real.norm_of_nonneg (by positivity), ih, pow_succ']
    have hfst1 : ∀ k : ℕ, ‖(vlmForward layers x₀ k).fst‖ ≤ 1 := fun k ↦
      (hfst k).trans_le (pow_le_one₀ (by positivity) (by norm_num))
    have hlip : ∀ v t₁ t₂ : E₂, ‖layer.text v t₁ - layer.text v t₂‖ ≤ (1 / 2 : ℝ) * ‖t₁ - t₂‖ :=
      fun v t₁ t₂ ↦ by
        rw [show layer.text v t₁ - layer.text v t₂ = (2⁻¹ : ℝ) • (t₁ - t₂) by
          simp [layer, smul_sub], norm_smul, Real.norm_of_nonneg (by positivity)]; linarith
    refine ⟨layers, x₀, fun h0 ↦ by have hc := congrArg (fun v : E₂ ↦ v 0) h0; simp [x₀, e₀] at hc,
      fun heq ↦ by
        have hn := congrArg (fun u : WithLp 2 (E₂ × E₂) ↦ ‖u.fst‖) heq
        rw [hfst 3] at hn; simp [x₀, he₀_norm] at hn; norm_num at hn, ?_, ?_⟩
    · refine lateEntry_error_le_of_ne_one layers x₀ (by omega) (by omega) (by positivity)
        (by positivity) (by norm_num) (fun u v ↦ ?_) (fun _ _ ↦ hlip) (fun k hk ↦ ?_)
        (fun k _ t ↦ ?_)
      · rw [vlmTail_succ_of_le layers le_rfl, vlmTail_succ_of_le layers le_rfl,
          vlmTail_le layers le_rfl, vlmTail_le layers le_rfl]
        obtain ⟨h_sum, _, _⟩ := norm_withLp_bounds (layer.step u - layer.step v)
        obtain ⟨_, h_u1, h_u2⟩ := norm_withLp_bounds (u - v)
        have h1 : ‖(layer.step u - layer.step v).fst‖ = (2⁻¹ : ℝ) * ‖(u - v).fst‖ := by
          simp [WithLp.sub_fst, layer, ← smul_sub, norm_smul]
        have h2 : ‖(layer.step u - layer.step v).snd‖ ≤
            (2⁻¹ : ℝ) * ‖(u - v).fst‖ + (2⁻¹ : ℝ) * ‖(u - v).snd‖ := by
          rw [show (layer.step u - layer.step v).snd =
              (2⁻¹ : ℝ) • (u - v).fst + (2⁻¹ : ℝ) • (u - v).snd by
            simp [WithLp.sub_snd, WithLp.sub_fst, layer, smul_sub, add_sub_add_comm]]
          exact (norm_add_le _ _).trans_eq (by simp [norm_smul])
        linarith
      · have hk1 : k = 1 := by simp at hk; omega
        subst hk1; exact (norm_sub_le _ _).trans (by rw [hfst 1, hfst 2]; norm_num)
      · rw [show layer.text 0 t - layer.text (vlmForward layers x₀ k).fst t =
            -((2⁻¹ : ℝ) • (vlmForward layers x₀ k).fst) by simp [layer],
          norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]; linarith [hfst1 k]
    · refine earlyExit_error_le_of_ne_one layers x₀ (by omega) (by positivity) (by norm_num)
        (fun _ _ ↦ hlip) (fun k hk ↦ ?_) (fun k _ t ↦ ?_)
      · have hk_ge : 1 ≤ k := (Finset.mem_Ico.1 hk).1
        have h1 := pow_le_pow_of_le_one (a := (2⁻¹ : ℝ)) (by positivity) (by norm_num)
          (show 1 ≤ k + 1 by omega)
        have h2 := pow_le_pow_of_le_one (a := (2⁻¹ : ℝ)) (by positivity) (by norm_num) hk_ge
        exact (norm_sub_le _ _).trans (by rw [hfst (k + 1), hfst k]; linarith)
      · rw [show layer.text (vlmForward layers x₀ k).fst t -
            layer.text (vlmForward layers x₀ 1).fst t =
            (2⁻¹ : ℝ) • (vlmForward layers x₀ k).fst - (2⁻¹ : ℝ) • (vlmForward layers x₀ 1).fst by
          simp [layer]]
        exact (norm_sub_le _ _).trans (by
          simp only [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹)]
          linarith [hfst1 k, hfst1 1])
  · classical
    let P : Measure (Bool × Bool × Bool) := uniformBoolMeasure.prod diagonalBoolMeasure
    let Xprev : Bool × Bool × Bool → Bool := fun ω ↦ ω.1
    let Xcurr : Bool × Bool × Bool → Bool := fun ω ↦ ω.2.1
    let Z_disc : Bool × Bool × Bool → Bool := fun ω ↦ ω.2.2
    let φ : Bool → E₂ := fun b ↦ if b then e₀ else 0
    have hP_atom : ∀ a b c : Bool, P {(a, (b, c))} = if b = c then (4 : ℝ≥0∞)⁻¹ else 0 :=
      fun a b c ↦ by
        rw [← Set.singleton_prod_singleton, Measure.prod_prod, uniformBoolMeasure_singleton,
          diagonalBoolMeasure_singleton]
        split_ifs with h
        · rw [← ENNReal.mul_inv (by simp) (by simp)]; norm_num
        · simp
    have hP_real : ∀ a b c : Bool, P.real {(a, (b, c))} = if b = c then (4 : ℝ)⁻¹ else 0 :=
      fun a b c ↦ by rw [Measure.real, hP_atom]; split_ifs <;> norm_num
    have hP_set : ∀ s : Set (Bool × Bool × Bool), P.real s = ∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
        if (a, (b, c)) ∈ s then P.real {(a, (b, c))} else 0 := fun s ↦ by
      rw [show P.real s = ∫ ω, s.indicator (fun _ ↦ (1 : ℝ)) ω ∂P by
        rw [integral_indicator MeasurableSet.of_discrete, setIntegral_const, smul_eq_mul, mul_one],
        integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Set.indicator_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    have hZ_bdd : ∀ ω, ‖φ (Z_disc ω)‖ ≤ 1 := fun ω ↦ by dsimp [φ]; split_ifs <;> simp [he₀_norm]
    have hmarkov : condMutualInfoRVReal Z_disc Xprev Xcurr P = 0 := by
      rw [condMutualInfoRVReal_eq_zero_iff (P := P) measurable_snd.snd.aemeasurable
        measurable_fst.aemeasurable measurable_snd.fst.aemeasurable]
      intro z y x; rw [hP_set, hP_set, hP_set, hP_set]
      cases z <;> cases y <;> cases x <;>
        simp only [Fintype.sum_bool, hP_real, Set.mem_inter_iff, Set.mem_preimage,
          Set.mem_singleton_iff] <;> norm_num
    have hpos_err : 0 < ∫ ω,
        ‖P[fun ω' ↦ φ (Z_disc ω') | MeasurableSpace.comap Xcurr inferInstance] ω -
          P[fun ω' ↦ φ (Z_disc ω') | MeasurableSpace.comap Xprev inferInstance] ω‖ ^ 2 ∂P := by
      let Z : Bool × Bool × Bool → E₂ := fun ω ↦ φ (Z_disc ω)
      have hc := condExp_discrete_ae_eq measurable_snd.fst (Integrable.of_finite (μ := P) (f := Z))
      have hp := condExp_discrete_ae_eq measurable_fst (Integrable.of_finite (μ := P) (f := Z))
      let ω₀ : Bool × Bool × Bool := (true, (true, true))
      have hP_ω₀_ne : P {ω₀} ≠ 0 := by rw [hP_atom]; simp
      have hc_ω₀ : P[Z | MeasurableSpace.comap Xcurr inferInstance] ω₀ =
          (P.real (Xcurr ⁻¹' {true}))⁻¹ • ∫ ω' in Xcurr ⁻¹' {true}, Z ω' ∂P := by
        by_contra hne; exact hP_ω₀_ne (measure_mono_null (Set.singleton_subset_iff.2 hne) hc)
      have hp_ω₀ : P[Z | MeasurableSpace.comap Xprev inferInstance] ω₀ =
          (P.real (Xprev ⁻¹' {true}))⁻¹ • ∫ ω' in Xprev ⁻¹' {true}, Z ω' ∂P := by
        by_contra hne; exact hP_ω₀_ne (measure_mono_null (Set.singleton_subset_iff.2 hne) hp)
      have hXc_p : P.real (Xcurr ⁻¹' {true}) = 2⁻¹ := by
        rw [hP_set]; simp only [Fintype.sum_bool, hP_real, Set.mem_preimage,
          Set.mem_singleton_iff, Xcurr]; norm_num
      have hXp_p : P.real (Xprev ⁻¹' {true}) = 2⁻¹ := by
        rw [hP_set]; simp only [Fintype.sum_bool, hP_real, Set.mem_preimage,
          Set.mem_singleton_iff, Xprev]; norm_num
      have hint_c : ∫ ω' in Xcurr ⁻¹' {true}, Z ω' ∂P = (2⁻¹ : ℝ) • e₀ := by
        rw [← integral_indicator MeasurableSet.of_discrete, integral_fintype Integrable.of_finite,
          Fintype.sum_prod_type]
        suffices (2 : ℕ) • (4 : ℝ)⁻¹ • e₀ = (2⁻¹ : ℝ) • e₀ by
          simpa [Fintype.sum_prod_type, hP_real, Z, φ, Xcurr, Z_disc] using this
        rw [two_nsmul, ← add_smul]; congr 1; norm_num
      have hint_p : ∫ ω' in Xprev ⁻¹' {true}, Z ω' ∂P = (4⁻¹ : ℝ) • e₀ := by
        rw [← integral_indicator MeasurableSet.of_discrete, integral_fintype Integrable.of_finite,
          Fintype.sum_prod_type]
        simp [Fintype.sum_prod_type, hP_real, Z, φ, Xprev, Z_disc]
      have hdiff_ne : P[Z | MeasurableSpace.comap Xcurr inferInstance] ω₀ -
          P[Z | MeasurableSpace.comap Xprev inferInstance] ω₀ ≠ 0 := by
        rw [hc_ω₀, hp_ω₀, hXc_p, hXp_p, hint_c, hint_p, smul_smul, smul_smul, ← sub_smul]
        exact smul_ne_zero (by norm_num) fun he ↦ by simp [he] at he₀_norm
      have hterm_pos : 0 < P.real {ω₀} * ‖P[Z | MeasurableSpace.comap Xcurr inferInstance] ω₀ -
          P[Z | MeasurableSpace.comap Xprev inferInstance] ω₀‖ ^ 2 :=
        mul_pos (by dsimp [ω₀]; rw [hP_real]; norm_num) (pow_pos (norm_pos_iff.2 hdiff_ne) 2)
      rw [integral_fintype Integrable.of_finite]
      exact hterm_pos.trans_le (by
        simpa only [smul_eq_mul] using Finset.single_le_sum
          (f := fun ω ↦ P.real {ω} * ‖P[Z | MeasurableSpace.comap Xcurr inferInstance] ω -
            P[Z | MeasurableSpace.comap Xprev inferInstance] ω‖ ^ 2)
          (fun _ _ ↦ by positivity) (Finset.mem_univ ω₀))
    exact ⟨P, Xprev, Xcurr, Z_disc, φ, inferInstance, measurable_fst, measurable_snd.fst,
      measurable_snd.snd, hZ_bdd, hmarkov, hpos_err,
      functionalRedundant_le_two_mul_sq_mul_condEntropy_discrete measurable_fst measurable_snd.fst
        measurable_snd.snd φ (Filter.Eventually.of_forall hZ_bdd) hmarkov⟩

end Papers.arxiv_2509_25584
