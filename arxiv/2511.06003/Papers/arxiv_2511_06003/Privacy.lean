module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsushi Miki, Toshiyasu Matsushima,
   "Necessary and Sufficient Conditions for Capacity-Achieving Private Information Retrieval
   with Adversarial Servers", arXiv:2511.06003 (v4), https://arxiv.org/abs/2511.06003. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import Papers.arxiv_2511_06003.Defs

import Mathlib.Tactic

/-!
# Necessary and Sufficient Conditions for Robust, Byzantine, and Colluding PIR Privacy

Formalizes Section 3 (information-theoretic correctness and privacy definitions, Eqs. (4)–(5),
(8)–(9)), Section 5.2 (Lemmas 1–3 and Theorem 2: conditions for robust and Byzantine privacy), and
Section 5.4 (Lemmas 5–6 and Theorem 4: conditions for colluding privacy) of Miki–Matsushima
(`arXiv:2511.06003v4`).

## Main declarations

- `Papers.arxiv_2511_06003.condEntropyRVReal_message_eq_zero_of_isCorrectDecoder`:
  information-theoretic correctness $H(\mathcal{W}_m \mid \mathcal{X}_{1:S}^{(m)},
  \mathcal{Q}_{1:S}^{(m)}) = 0$ (Eq. (4)) from linear decoding (Theorem 1).
- `Papers.arxiv_2511_06003.singleQuery`, `Papers.arxiv_2511_06003.subsetQuery`,
  `Papers.arxiv_2511_06003.feasibleFactorsSingle`, `Papers.arxiv_2511_06003.feasibleFactors`:
  query projections $\mathcal{Q}_j^{(m)}$, $\mathcal{Q}_{\mathcal{T}}^{(m)}$ and feasible
  random-factor sets $\{F \mid \mathcal{Q}_j^{(m)} = q_j\}$,
  $\{F \mid \mathcal{Q}_{\mathcal{T}}^{(m)} = q_{\mathcal{T}}\}$.
- `Papers.arxiv_2511_06003.singleQueryProb`, `Papers.arxiv_2511_06003.subsetQueryProb`:
  query marginal probabilities $\mathrm{Pr}\{\mathcal{Q}_j^{(m)} = q_j\}$ and
  $\mathrm{Pr}\{\mathcal{Q}_{\mathcal{T}}^{(m)} = q_{\mathcal{T}}\}$ under uniform
  $F \in \mathcal{F}$.
- `Papers.arxiv_2511_06003.mutualInfoRV_singleQuery_eq_zero_of_singleQueryProb_eq`,
  `Papers.arxiv_2511_06003.mutualInfoRV_singleQuery_eq_zero_iff`:
  Lemma 1 (Sufficient Condition for Robust and Byzantine Privacy).
- `Papers.arxiv_2511_06003.condEntropyRVReal_theta_fullQuery_eq_zero`:
  Lemma 2 (Uniqueness of the Desired Index):
  $H(\theta \mid \mathcal{Q}_{1:S}^{(\theta)}) = 0$.
- `Papers.arxiv_2511_06003.fiberEntropy_fullQuery_given_singleQuery_eq`,
  `Papers.arxiv_2511_06003.condEntropyRVReal_fullQuery_given_singleQuery_eq`:
  Lemma 3 (Entropy of the Query for Unresponsive or Byzantine Servers).
- `Papers.arxiv_2511_06003.singleQueryProb_eq_iff_card_feasibleFactorsSingle_eq`,
  `Papers.arxiv_2511_06003.measureReal_singleQuery_eq_iff_card_feasibleFactorsSingle_eq`:
  Theorem 2 (Conditions for Robust and Byzantine Privacy).
- `Papers.arxiv_2511_06003.mutualInfoRV_subsetQuery_eq_zero_of_subsetQueryProb_eq`,
  `Papers.arxiv_2511_06003.mutualInfoRV_subsetQuery_eq_zero_iff`:
  Lemma 5 (Sufficient Condition for Colluding Privacy).
- `Papers.arxiv_2511_06003.fiberEntropy_fullQuery_given_subsetQuery_eq`,
  `Papers.arxiv_2511_06003.condEntropyRVReal_fullQuery_given_subsetQuery_eq`:
  Lemma 6 (Entropy of the Query for Colluding Servers).
- `Papers.arxiv_2511_06003.subsetQueryProb_eq_iff_card_feasibleFactors_eq`,
  `Papers.arxiv_2511_06003.measureReal_subsetQuery_eq_iff_card_feasibleFactors_eq`:
  Theorem 4 (Conditions for Colluding Privacy).

## Source correspondence

- Section 3:
  - Eq. (4) (`arxiv.tex:152`): `condEntropyRVReal_message_eq_zero_of_isCorrectDecoder`.
  - Eq. (5) (`arxiv.tex:168`): `IsColludingPrivate`, `mutualInfoRV_subsetQuery_eq_zero_iff`.
  - Eqs. (8)–(9) (`arxiv.tex:184–187`): `IsSingleServerPrivate`,
    `mutualInfoRV_singleQuery_eq_zero_iff`.
- Section 5.2 (`arxiv.tex:486–599`):
  - Lemma 1:
    `mutualInfoRV_singleQuery_eq_zero_of_singleQueryProb_eq`.
  - Lemma 2: `condEntropyRVReal_theta_fullQuery_eq_zero`.
  - Lemma 3: `fiberEntropy_fullQuery_given_singleQuery_eq`,
    `condEntropyRVReal_fullQuery_given_singleQuery_eq`.
  - Theorem 2:
    `singleQueryProb_eq_iff_card_feasibleFactorsSingle_eq`,
    `measureReal_singleQuery_eq_iff_card_feasibleFactorsSingle_eq`,
    `posteriorThetaEntropy_eq_log_iff_forall_card_feasibleFactors_eq`.
- Section 5.4 (`arxiv.tex:738–815`):
  - Lemma 5:
    `mutualInfoRV_subsetQuery_eq_zero_of_subsetQueryProb_eq`.
  - Lemma 6: `fiberEntropy_fullQuery_given_subsetQuery_eq`,
    `condEntropyRVReal_fullQuery_given_subsetQuery_eq`.
  - Theorem 4: `subsetQueryProb_eq_iff_card_feasibleFactors_eq`,
    `measureReal_subsetQuery_eq_iff_card_feasibleFactors_eq`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Matrix
open MeasureTheory ProbabilityTheory InformationTheory Matrix

namespace Papers.arxiv_2511_06003

/-! ### Section 3 & Section 5.1: Information-Theoretic Correctness from Linear Decoding -/

section CorrectnessEntropy

variable {Ω : Type*} [MeasurableSpace Ω] {S M Lw : ℕ} {ℓ : Fin S → ℕ} {R : Type*}
  [CommSemiring R] [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
  {F : Type*} [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]

/-- **Information-theoretic correctness (Eq. (4), `arxiv.tex:152`) from Theorem 1**:
If for every query realization $f \in F$, the linear PIR query $Q(f)$ admits a decoding matrix
$D_m(f)$ satisfying $D_m(f) Q_{1:S}^{(m)}(f) = \mathrm{targetBlockMatrix}\ m$, then the desired
message $\mathcal{W}_m$ has zero conditional Shannon entropy given the server responses
$\mathcal{X}_{1:S}^{(m)}$ and the query realization $F_{\mathrm{rv}}$:
$H(\mathcal{W}_m \mid \mathcal{X}_{1:S}^{(m)}, \mathcal{Q}_{1:S}^{(m)}) = 0$. -/
theorem condEntropyRVReal_message_eq_zero_of_isCorrectDecoder
    {P : Measure Ω} [IsProbabilityMeasure P]
    (Q : F → LinearPIRQuery S M Lw ℓ R)
    (Dm : F → Matrix (Fin Lw) (LinearPIRQuery.StackedRow S ℓ) R)
    (m : Fin M)
    (hdec : ∀ f : F, (Q f).IsCorrectDecoder m (Dm f))
    {Wrv : Ω → Fin M → Fin Lw → R} {Frv : Ω → F}
    (hW : AEMeasurable Wrv P) (hF : AEMeasurable Frv P) :
    let Xrv : Ω → LinearPIRQuery.StackedRow S ℓ → R :=
      fun ω ↦ (Q (Frv ω)).stackedResponse (Wrv ω)
    condEntropyRVReal (fun ω ↦ Wrv ω m) (fun ω ↦ (Xrv ω, Frv ω)) P = 0 := by
  intro Xrv
  let g : (LinearPIRQuery.StackedRow S ℓ → R) × F → (Fin Lw → R) :=
    fun xf ↦ Dm xf.2 *ᵥ xf.1
  have hg_eq : (fun ω ↦ Wrv ω m) = g ∘ (fun ω ↦ (Xrv ω, Frv ω)) := by
    funext ω
    exact (hdec (Frv ω) (Wrv ω)).symm
  have hXF : AEMeasurable (fun ω ↦ (Xrv ω, Frv ω)) P := by
    let hresp : (Fin M → Fin Lw → R) × F → (LinearPIRQuery.StackedRow S ℓ → R) × F :=
      fun wf ↦ ((Q wf.2).stackedResponse wf.1, wf.2)
    change AEMeasurable (hresp ∘ fun ω ↦ (Wrv ω, Frv ω)) P
    exact Measurable.of_discrete.comp_aemeasurable (hW.prodMk hF)
  rw [hg_eq]
  exact condEntropyRVReal_comp_self Measurable.of_discrete hXF

omit [Fintype F] in
/-- **Information-theoretic correctness (Eq. (4), `arxiv.tex:152`) conditioned directly on
$(\mathcal{X}_{1:S}^{(m)}, Q_{1:S}^{(m)})$**:
If the decoding matrix depends on the realized stacked query matrix $Q_{1:S}^{(m)}$ and recovers
$W_m$ for every realization $f \in F$, then
$H(\mathcal{W}_m \mid \mathcal{X}_{1:S}^{(m)}, Q_{1:S}^{(m)}) = 0$. -/
theorem condEntropyRVReal_message_eq_zero_of_isCorrectDecoder_query
    [Finite F] {P : Measure Ω} [IsProbabilityMeasure P]
    (Q : F → LinearPIRQuery S M Lw ℓ R)
    (Dm : (LinearPIRQuery.StackedRow S ℓ → LinearPIRQuery.MessageCol M Lw → R) →
      Matrix (Fin Lw) (LinearPIRQuery.StackedRow S ℓ) R)
    (m : Fin M)
    (hdec : ∀ f : F, (Q f).IsCorrectDecoder m (Dm (fun jr kc ↦ (Q f).stackedMatrix jr kc)))
    {Wrv : Ω → Fin M → Fin Lw → R} {Frv : Ω → F}
    (hW : AEMeasurable Wrv P) (hF : AEMeasurable Frv P) :
    let Xrv : Ω → LinearPIRQuery.StackedRow S ℓ → R :=
      fun ω ↦ (Q (Frv ω)).stackedResponse (Wrv ω)
    condEntropyRVReal (fun ω ↦ Wrv ω m)
        (fun ω ↦ (Xrv ω, fun jr kc ↦ (Q (Frv ω)).stackedMatrix jr kc)) P = 0 := by
  intro Xrv
  let g : (LinearPIRQuery.StackedRow S ℓ → R) ×
      (LinearPIRQuery.StackedRow S ℓ → LinearPIRQuery.MessageCol M Lw → R) →
      (Fin Lw → R) :=
    fun xq ↦ Dm xq.2 *ᵥ xq.1
  have hg_eq :
      (fun ω ↦ Wrv ω m) =
        g ∘ (fun ω ↦ (Xrv ω, fun jr kc ↦ (Q (Frv ω)).stackedMatrix jr kc)) := by
    funext ω
    exact (hdec (Frv ω) (Wrv ω)).symm
  have hXQ : AEMeasurable
      (fun ω ↦ (Xrv ω, fun jr kc ↦ (Q (Frv ω)).stackedMatrix jr kc)) P := by
    let hresp : (Fin M → Fin Lw → R) × F →
        (LinearPIRQuery.StackedRow S ℓ → R) ×
          (LinearPIRQuery.StackedRow S ℓ → LinearPIRQuery.MessageCol M Lw → R) :=
      fun wf ↦ ((Q wf.2).stackedResponse wf.1, fun jr kc ↦ (Q wf.2).stackedMatrix jr kc)
    change AEMeasurable (hresp ∘ fun ω ↦ (Wrv ω, Frv ω)) P
    exact Measurable.of_discrete.comp_aemeasurable (hW.prodMk hF)
  rw [hg_eq]
  exact condEntropyRVReal_comp_self Measurable.of_discrete hXQ

/-- **Equivalence between information-theoretic correctness (Eq. (4), `arxiv.tex:152`) and
Theorem 1**:
Over a finite field $K$, under the uniform product distribution on $(F, \mathcal{W}_{1:M})$,
$H(\mathcal{W}_m \mid \mathcal{X}_{1:S}^{(m)}, Q_{1:S}^{(m)}) = 0$ holds if and only if every
query realization $Q(f)$ satisfies the matrix correctness condition of Theorem 1
($\exists D_m, D_m Q_{1:S}^{(m)}(f) = \mathrm{targetBlockMatrix}\ m$). -/
theorem condEntropyRVReal_message_eq_zero_iff_satisfiesCorrectnessCondition
    {K : Type*} [Field K] [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]
    [Nonempty F]
    (Q : F → LinearPIRQuery S M Lw ℓ K) (m : Fin M) :
    let P : Measure (F × (Fin M → Fin Lw → K)) :=
      ((PMF.uniformFintype F).toMeasure).prod
        (PMF.uniformFintype (Fin M → Fin Lw → K)).toMeasure
    condEntropyRVReal (fun ω : F × (Fin M → Fin Lw → K) ↦ ω.2 m)
        (fun ω ↦ ((Q ω.1).stackedResponse ω.2, fun jr kc ↦ (Q ω.1).stackedMatrix jr kc)) P = 0 ↔
      ∀ f : F, (Q f).SatisfiesCorrectnessCondition m := by
  classical
  intro P
  constructor
  · intro h0 f
    let U : F × (Fin M → Fin Lw → K) → (Fin Lw → K) := fun ω ↦ ω.2 m
    let V : F × (Fin M → Fin Lw → K) →
        (LinearPIRQuery.StackedRow S ℓ → K) ×
          (LinearPIRQuery.StackedRow S ℓ → LinearPIRQuery.MessageCol M Lw → K) :=
      fun ω ↦ ((Q ω.1).stackedResponse ω.2, fun jr kc ↦ (Q ω.1).stackedMatrix jr kc)
    have hU : AEMeasurable U P := Measurable.of_discrete.aemeasurable
    have hV : AEMeasurable V P := Measurable.of_discrete.aemeasurable
    have hsingleton_ne : ∀ ω : F × (Fin M → Fin Lw → K), P {ω} ≠ 0 := by
      intro ⟨f₀, W₀⟩
      have hprod : ({(f₀, W₀)} : Set (F × (Fin M → Fin Lw → K))) = {f₀} ×ˢ {W₀} :=
        (Set.singleton_prod_singleton).symm
      rw [hprod, show P = ((PMF.uniformFintype F).toMeasure).prod
        (PMF.uniformFintype (Fin M → Fin Lw → K)).toMeasure from rfl, Measure.prod_prod,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        PMF.uniformFintype_apply, PMF.uniformFintype_apply]
      exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
        (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
    let y₀ : (LinearPIRQuery.StackedRow S ℓ → K) ×
        (LinearPIRQuery.StackedRow S ℓ → LinearPIRQuery.MessageCol M Lw → K) :=
      (0, fun jr kc ↦ (Q f).stackedMatrix jr kc)
    have hV_zero : V (f, 0) = y₀ := by
      refine Prod.ext ?_ rfl
      ext ⟨j, r⟩
      simp [V, y₀, LinearPIRQuery.serverResponse_eq_sum_block_mulVec]
    have hy₀_ne : P.map V {y₀} ≠ 0 := by
      rw [Measure.map_apply_of_aemeasurable hV (measurableSet_singleton y₀)]
      intro hemp
      apply hsingleton_ne (f, 0)
      have hle : P {(f, 0)} ≤ P (V ⁻¹' {y₀}) :=
        measure_mono (Set.singleton_subset_iff.mpr (by simpa using hV_zero))
      exact le_antisymm (hemp ▸ hle) bot_le
    rcases (condEntropyRVReal_eq_zero_iff hU hV).mp h0 y₀ hy₀_ne with ⟨w₀, hw₀⟩
    have hEq_meas : P (U ⁻¹' {w₀} ∩ V ⁻¹' {y₀}) = P (V ⁻¹' {y₀}) := by
      rw [← Set.singleton_prod_singleton,
        Measure.map_apply_of_aemeasurable (hU.prodMk hV)
          ((measurableSet_singleton w₀).prod (measurableSet_singleton y₀)),
        Set.mk_preimage_prod,
        Measure.map_apply_of_aemeasurable hV (measurableSet_singleton y₀)] at hw₀
      exact hw₀
    have hconst : ∀ ω, V ω = y₀ → U ω = w₀ := by
      intro ω hVω
      by_contra hne
      have hsub : U ⁻¹' {w₀} ∩ V ⁻¹' {y₀} ⊆ V ⁻¹' {y₀} \ {ω} := by
        intro ω' hω'
        refine ⟨hω'.2, ?_⟩
        intro hEq
        subst hEq
        exact hne hω'.1
      have hle : P (V ⁻¹' {y₀}) ≤ P (V ⁻¹' {y₀} \ {ω}) := by
        rw [← hEq_meas]
        exact measure_mono hsub
      have hsplit : P (V ⁻¹' {y₀} \ {ω}) + P {ω} = P (V ⁻¹' {y₀}) := by
        have hmem : {ω} ⊆ V ⁻¹' {y₀} := Set.singleton_subset_iff.mpr hVω
        have hdiff := measure_inter_add_sdiff (μ := P) (V ⁻¹' {y₀}) (measurableSet_singleton ω)
        rw [Set.inter_eq_right.mpr hmem, add_comm] at hdiff
        exact hdiff
      have hfin : P (V ⁻¹' {y₀} \ {ω}) ≠ ⊤ := measure_ne_top P _
      have hzero : P {ω} = 0 := by
        have hle' : P (V ⁻¹' {y₀} \ {ω}) + P {ω} ≤ P (V ⁻¹' {y₀} \ {ω}) + 0 := by
          simpa [hsplit] using hle
        exact le_antisymm ((ENNReal.add_le_add_iff_left hfin).mp hle') bot_le
      exact hsingleton_ne ω hzero
    have hw₀_zero : w₀ = 0 := (hconst (f, 0) hV_zero).symm
    let A : (LinearPIRQuery.MessageCol M Lw → K) →ₗ[K] (LinearPIRQuery.StackedRow S ℓ → K) :=
      (Q f).stackedMatrix.mulVecLin
    let B : (LinearPIRQuery.MessageCol M Lw → K) →ₗ[K] (Fin Lw → K) :=
      (targetBlockMatrix m : Matrix (Fin Lw) (LinearPIRQuery.MessageCol M Lw) K).mulVecLin
    have hker : LinearMap.ker A ≤ LinearMap.ker B := by
      intro v hv
      let W : Fin M → Fin Lw → K := fun k c ↦ v (k, c)
      have hv_eq : LinearPIRQuery.flattenMessages W = v := rfl
      have hV_W : V (f, W) = y₀ := by
        refine Prod.ext ?_ rfl
        simpa [V, y₀, LinearPIRQuery.stackedResponse_def, A, hv_eq] using hv
      have hWm : W m = 0 := by
        simpa [U, hw₀_zero] using hconst (f, W) hV_W
      change (targetBlockMatrix m : Matrix _ _ K) *ᵥ v = 0
      rw [← hv_eq, targetBlockMatrix_mulVec_flattenMessages, hWm]
    let Bq := (LinearMap.ker A).liftQ B hker
    let e := A.quotKerEquivRange
    obtain ⟨Scomp, hScomp⟩ := Submodule.exists_isCompl (LinearMap.range A)
    let proj := Submodule.projectionOnto (LinearMap.range A) Scomp hScomp
    let D : (LinearPIRQuery.StackedRow S ℓ → K) →ₗ[K] (Fin Lw → K) :=
      (Bq.comp e.symm.toLinearMap).comp proj
    have hDA : D.comp A = B := by
      apply LinearMap.ext
      intro v
      have hmem : A v ∈ LinearMap.range A := ⟨v, rfl⟩
      have hproj : proj (A v) = ⟨A v, hmem⟩ :=
        Submodule.projectionOnto_apply_left hScomp ⟨A v, hmem⟩
      have he_eq : e ((LinearMap.ker A).mkQ v) = ⟨A v, hmem⟩ := rfl
      have hsymm : e.symm ⟨A v, hmem⟩ = (LinearMap.ker A).mkQ v := by
        rw [← he_eq, LinearEquiv.symm_apply_apply]
      change Bq (e.symm (proj (A v))) = B v
      rw [hproj, hsymm]
      rfl
    refine ⟨LinearMap.toMatrix' D, ?_⟩
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
    exact hDA
  · intro hcorr
    let Dm : (LinearPIRQuery.StackedRow S ℓ → LinearPIRQuery.MessageCol M Lw → K) →
        Matrix (Fin Lw) (LinearPIRQuery.StackedRow S ℓ) K :=
      fun Mq ↦ if h : ∃ D, D * Matrix.of Mq = targetBlockMatrix m then h.choose else 0
    have hdec : ∀ f : F, (Q f).IsCorrectDecoder m
        (Dm (fun jr kc ↦ (Q f).stackedMatrix jr kc)) := by
      intro f
      rw [(Q f).isCorrectDecoder_iff_mul_stackedMatrix_eq]
      have hex : ∃ D, D * Matrix.of (fun jr kc ↦ (Q f).stackedMatrix jr kc) =
          targetBlockMatrix m := hcorr f
      simp only [Dm, hex, ↓reduceDIte]
      exact hex.choose_spec
    exact condEntropyRVReal_message_eq_zero_of_isCorrectDecoder_query Q Dm m hdec
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable

end CorrectnessEntropy

/-! ### Section 5.2 & Section 5.4: Query Generation, Feasible Factor Fibers, and Probabilities -/

section QueryFibers

variable {M N : ℕ} {F Q : Type*}

/-- Full query tuple $\mathcal{Q}_{1:N}^{(m)}(f) = \psi(m, f)$ sent to all $N$ servers when the
desired message index is $m$ and the random query factor is $f \in F$ (Section 5.2, line 488). -/
@[expose] def fullQuery (ψ : Fin M × F → (Fin N → Q)) (m : Fin M) (f : F) : Fin N → Q :=
  ψ (m, f)

@[simp]
theorem fullQuery_apply (ψ : Fin M × F → (Fin N → Q)) (m : Fin M) (f : F) (j : Fin N) :
    fullQuery ψ m f j = ψ (m, f) j := rfl

/-- Single-server query $\mathcal{Q}_j^{(m)}(f) = \psi(m, f)_j$ sent to server $j \in [1:N]$
(Section 5.2, line 491). -/
@[expose] def singleQuery (ψ : Fin M × F → (Fin N → Q)) (m : Fin M) (j : Fin N) (f : F) : Q :=
  ψ (m, f) j

@[simp]
theorem singleQuery_apply (ψ : Fin M × F → (Fin N → Q)) (m : Fin M) (j : Fin N) (f : F) :
    singleQuery ψ m j f = ψ (m, f) j := rfl

/-- Colluding server-subset query $\mathcal{Q}_{\mathcal{T}}^{(m)}(f) =
(\psi(m, f)_j)_{j \in \mathcal{T}}$ sent to a subset of servers $\mathcal{T} \subseteq [1:N]$
(Section 5.4, line 737). -/
@[expose] def subsetQuery (ψ : Fin M × F → (Fin N → Q)) (m : Fin M) (T : Finset (Fin N)) (f : F) :
    T → Q :=
  fun j ↦ ψ (m, f) j.1

@[simp]
theorem subsetQuery_apply (ψ : Fin M × F → (Fin N → Q)) (m : Fin M) (T : Finset (Fin N))
    (f : F) (j : T) : subsetQuery ψ m T f j = ψ (m, f) j.1 := rfl

/-- Restricts a full query tuple $q : \mathrm{Fin}\ N \to Q$ to a server subset
$\mathcal{T} \subseteq [1:N]$. -/
@[expose] def restrictQuery (T : Finset (Fin N)) (q : Fin N → Q) : T → Q :=
  fun j ↦ q j.1

@[simp]
theorem restrictQuery_apply (T : Finset (Fin N)) (q : Fin N → Q) (j : T) :
    restrictQuery T q j = q j.1 := rfl

@[simp]
theorem restrictQuery_fullQuery (ψ : Fin M × F → (Fin N → Q)) (m : Fin M)
    (T : Finset (Fin N)) (f : F) :
    restrictQuery T (fullQuery ψ m f) = subsetQuery ψ m T f := rfl

variable [Fintype F] [DecidableEq Q]

/-- The feasible random-factor set $\{F \mid \mathcal{Q}_j^{(m)} = q_j\}$ producing single-server
query realization $q_j$ at server $j$ for desired message $m$
(Section 5.2, Theorem 2, Eq. (43), `arxiv.tex:568`). -/
@[expose] def feasibleFactorsSingle (ψ : Fin M × F → (Fin N → Q)) (m : Fin M) (j : Fin N) (qj : Q) :
    Finset F :=
  Finset.univ.filter fun f : F ↦ singleQuery ψ m j f = qj

@[simp]
theorem mem_feasibleFactorsSingle_iff {ψ : Fin M × F → (Fin N → Q)} {m : Fin M} {j : Fin N}
    {qj : Q} {f : F} :
    f ∈ feasibleFactorsSingle ψ m j qj ↔ singleQuery ψ m j f = qj := by
  simp only [feasibleFactorsSingle, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The feasible random-factor set $\{F \mid \mathcal{Q}_{\mathcal{T}}^{(m)} = q_{\mathcal{T}}\}$
producing subset query realization $q_{\mathcal{T}}$ on colluding servers $\mathcal{T}$ for desired
message $m$ (Section 5.4, Theorem 4, Eq. (94), `arxiv.tex:786`). -/
@[expose] def feasibleFactors (ψ : Fin M × F → (Fin N → Q)) (m : Fin M) (T : Finset (Fin N))
    (qT : T → Q) : Finset F :=
  Finset.univ.filter fun f : F ↦ subsetQuery ψ m T f = qT

@[simp]
theorem mem_feasibleFactors_iff {ψ : Fin M × F → (Fin N → Q)} {m : Fin M}
    {T : Finset (Fin N)} {qT : T → Q} {f : F} :
    f ∈ feasibleFactors ψ m T qT ↔ subsetQuery ψ m T f = qT := by
  simp only [feasibleFactors, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The probability $\mathrm{Pr}\{\mathcal{Q}_j^{(m)} = q_j\} =
\frac{|\{F \mid \mathcal{Q}_j^{(m)} = q_j\}|}{|\mathcal{F}|}$ under uniform $F \in \mathcal{F}$
(Section 5.2, Lemma 1 & Theorem 2, Eq. (32), `arxiv.tex:499`). -/
@[expose] def singleQueryProb (ψ : Fin M × F → (Fin N → Q)) (m : Fin M) (j : Fin N) (qj : Q) : ℝ :=
  ((feasibleFactorsSingle ψ m j qj).card : ℝ) / (Fintype.card F : ℝ)

theorem singleQueryProb_def (ψ : Fin M × F → (Fin N → Q)) (m : Fin M) (j : Fin N) (qj : Q) :
    singleQueryProb ψ m j qj =
      ((feasibleFactorsSingle ψ m j qj).card : ℝ) / (Fintype.card F : ℝ) := rfl

/-- The probability $\mathrm{Pr}\{\mathcal{Q}_{\mathcal{T}}^{(m)} = q_{\mathcal{T}}\} =
\frac{|\{F \mid \mathcal{Q}_{\mathcal{T}}^{(m)} = q_{\mathcal{T}}\}|}{|\mathcal{F}|}$ under uniform
$F \in \mathcal{F}$ (Section 5.4, Lemma 5 & Theorem 4, Eq. (87), `arxiv.tex:747`). -/
@[expose] def subsetQueryProb (ψ : Fin M × F → (Fin N → Q)) (m : Fin M) (T : Finset (Fin N))
    (qT : T → Q) : ℝ :=
  ((feasibleFactors ψ m T qT).card : ℝ) / (Fintype.card F : ℝ)

theorem subsetQueryProb_def (ψ : Fin M × F → (Fin N → Q)) (m : Fin M) (T : Finset (Fin N))
    (qT : T → Q) :
    subsetQueryProb ψ m T qT =
      ((feasibleFactors ψ m T qT).card : ℝ) / (Fintype.card F : ℝ) := rfl

/-- Pushforward measure identity for `singleQueryProb` under `(PMF.uniformFintype F).toMeasure`. -/
theorem measureReal_map_singleQuery_eq_singleQueryProb [Nonempty F]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    [MeasurableSpace Q] [MeasurableSingletonClass Q]
    (ψ : Fin M × F → (Fin N → Q)) (m : Fin M) (j : Fin N) (qj : Q) :
    (((PMF.uniformFintype F).toMeasure).map (singleQuery ψ m j)).real {qj} =
      singleQueryProb ψ m j qj := by
  rw [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton qj)]
  have hpre : singleQuery ψ m j ⁻¹' ({qj} : Set Q) =
      ((feasibleFactorsSingle ψ m j qj : Finset F) : Set F) := by
    ext f
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe,
      mem_feasibleFactorsSingle_iff]
  rw [hpre, (PMF.uniformFintype F).toMeasure_apply_finset]
  simp only [PMF.uniformFintype_apply]
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ← div_eq_mul_inv, singleQueryProb]

/-- Pushforward measure identity for `subsetQueryProb` under `(PMF.uniformFintype F).toMeasure`. -/
theorem measureReal_map_subsetQuery_eq_subsetQueryProb [Nonempty F]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    (ψ : Fin M × F → (Fin N → Q)) (m : Fin M) (T : Finset (Fin N))
    [MeasurableSpace (T → Q)] [MeasurableSingletonClass (T → Q)] (qT : T → Q) :
    (((PMF.uniformFintype F).toMeasure).map (subsetQuery ψ m T)).real {qT} =
      subsetQueryProb ψ m T qT := by
  rw [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton qT)]
  have hpre : subsetQuery ψ m T ⁻¹' ({qT} : Set (T → Q)) =
      ((feasibleFactors ψ m T qT : Finset F) : Set F) := by
    ext f
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe, mem_feasibleFactors_iff]
  rw [hpre, (PMF.uniformFintype F).toMeasure_apply_finset]
  simp only [PMF.uniformFintype_apply]
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ← div_eq_mul_inv, subsetQueryProb]

/-- **Theorem 2 (Conditions for Robust and Byzantine Privacy, Section 5.2)**:
For any $m, m' \in [1:M]$, server $j \in [1:N]$, and query realization $q_j$,
$\mathrm{Pr}\{\mathcal{Q}_j^{(m)} = q_j\} = \mathrm{Pr}\{\mathcal{Q}_j^{(m')} = q_j\} \iff
|\{F \mid \mathcal{Q}_j^{(m)} = q_j\}| = |\{F \mid \mathcal{Q}_j^{(m')} = q_j\}|$. -/
theorem singleQueryProb_eq_iff_card_feasibleFactorsSingle_eq [Nonempty F]
    (ψ : Fin M × F → (Fin N → Q)) (m m' : Fin M) (j : Fin N) (qj : Q) :
    singleQueryProb ψ m j qj = singleQueryProb ψ m' j qj ↔
      (feasibleFactorsSingle ψ m j qj).card = (feasibleFactorsSingle ψ m' j qj).card := by
  have hcard : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [singleQueryProb, singleQueryProb, div_left_inj₀ hcard, Nat.cast_inj]

/-- Measure-level statement of **Theorem 2**:
equality of single-server query pushforward probabilities holds if and only if the feasible
random-factor counts coincide. -/
theorem measureReal_singleQuery_eq_iff_card_feasibleFactorsSingle_eq [Nonempty F]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    [MeasurableSpace Q] [MeasurableSingletonClass Q]
    (ψ : Fin M × F → (Fin N → Q)) (m m' : Fin M) (j : Fin N) (qj : Q) :
    (((PMF.uniformFintype F).toMeasure).map (singleQuery ψ m j)).real {qj} =
      (((PMF.uniformFintype F).toMeasure).map (singleQuery ψ m' j)).real {qj} ↔
      (feasibleFactorsSingle ψ m j qj).card = (feasibleFactorsSingle ψ m' j qj).card := by
  rw [measureReal_map_singleQuery_eq_singleQueryProb,
    measureReal_map_singleQuery_eq_singleQueryProb,
    singleQueryProb_eq_iff_card_feasibleFactorsSingle_eq]

/-- **Theorem 4 (Conditions for Colluding Privacy, Section 5.4)**:
For any $m, m' \in [1:M]$, colluding server set $\mathcal{T} \subseteq [1:N]$, and query
realization $q_{\mathcal{T}}$,
$\mathrm{Pr}\{\mathcal{Q}_{\mathcal{T}}^{(m)} = q_{\mathcal{T}}\} =
\mathrm{Pr}\{\mathcal{Q}_{\mathcal{T}}^{(m')} = q_{\mathcal{T}}\} \iff
|\{F \mid \mathcal{Q}_{\mathcal{T}}^{(m)} = q_{\mathcal{T}}\}| =
|\{F \mid \mathcal{Q}_{\mathcal{T}}^{(m')} = q_{\mathcal{T}}\}|$. -/
theorem subsetQueryProb_eq_iff_card_feasibleFactors_eq [Nonempty F]
    (ψ : Fin M × F → (Fin N → Q)) (m m' : Fin M) (T : Finset (Fin N)) (qT : T → Q) :
    subsetQueryProb ψ m T qT = subsetQueryProb ψ m' T qT ↔
      (feasibleFactors ψ m T qT).card = (feasibleFactors ψ m' T qT).card := by
  have hcard : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [subsetQueryProb, subsetQueryProb, div_left_inj₀ hcard, Nat.cast_inj]

/-- Measure-level statement of **Theorem 4**:
equality of colluding-subset query pushforward probabilities holds if and only if the feasible
random-factor counts coincide. -/
theorem measureReal_subsetQuery_eq_iff_card_feasibleFactors_eq [Nonempty F]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    (ψ : Fin M × F → (Fin N → Q)) (m m' : Fin M) (T : Finset (Fin N))
    [MeasurableSpace (T → Q)] [MeasurableSingletonClass (T → Q)] (qT : T → Q) :
    (((PMF.uniformFintype F).toMeasure).map (subsetQuery ψ m T)).real {qT} =
      (((PMF.uniformFintype F).toMeasure).map (subsetQuery ψ m' T)).real {qT} ↔
      (feasibleFactors ψ m T qT).card = (feasibleFactors ψ m' T qT).card := by
  rw [measureReal_map_subsetQuery_eq_subsetQueryProb,
    measureReal_map_subsetQuery_eq_subsetQueryProb,
    subsetQueryProb_eq_iff_card_feasibleFactors_eq]

/-! ### Proof Intermediate Equivalences in Theorem 2 (lines 582–585) and Theorem 4 -/

/-- Set of full query realizations
$\{\psi(m, F) \mid \mathcal{Q}_{\mathcal{T}}^{(m)} = q_{\mathcal{T}}\}$
for fixed desired index $m$ (Section 5.2, line 584 & Section 5.4, line 803). -/
def feasibleFullQueries (ψ : Fin M × F → (Fin N → Q)) (m : Fin M) (T : Finset (Fin N))
    (qT : T → Q) : Finset (Fin N → Q) :=
  (feasibleFactors ψ m T qT).image (fullQuery ψ m)

/-- Bijectivity of $\psi$ implies
$|\{\psi(m, F) \mid \mathcal{Q}_{\mathcal{T}}^{(m)} = q_{\mathcal{T}}\}| =
|\{F \mid \mathcal{Q}_{\mathcal{T}}^{(m)} = q_{\mathcal{T}}\}|$
(Section 5.2, Eq. (55), `arxiv.tex:585–586` & Section 5.4, Eq. (106), `arxiv.tex:806–807`). -/
theorem card_feasibleFullQueries_eq_card_feasibleFactors
    {ψ : Fin M × F → (Fin N → Q)} (hψ : Function.Injective ψ)
    (m : Fin M) (T : Finset (Fin N)) (qT : T → Q) :
    (feasibleFullQueries ψ m T qT).card = (feasibleFactors ψ m T qT).card := by
  refine Finset.card_image_of_injective _ fun f₁ f₂ h ↦ ?_
  exact (Prod.mk.inj (hψ h)).2

/-- Set of all full query realizations $\{\mathcal{Q}_{1:N}^{(\theta)} \mid
\mathcal{Q}_{\mathcal{T}}^{(\theta)} = q_{\mathcal{T}}\}$ across all $\theta \in [1:M]$
(Section 5.2, Eq. (52), `arxiv.tex:583` & Section 5.4, Eq. (103), `arxiv.tex:804`). -/
def totalFeasibleFullQueries (ψ : Fin M × F → (Fin N → Q)) (T : Finset (Fin N))
    (qT : T → Q) : Finset (Fin N → Q) :=
  (Finset.univ.filter fun mf : Fin M × F ↦ subsetQuery ψ mf.1 T mf.2 = qT).image ψ

/-- Total feasible full query count across all $\theta \in [1:M]$ equals
$\sum_{m=1}^M |\{F \mid \mathcal{Q}_{\mathcal{T}}^{(m)} = q_{\mathcal{T}}\}|$. -/
theorem card_totalFeasibleFullQueries_eq_sum
    {ψ : Fin M × F → (Fin N → Q)} (hψ : Function.Injective ψ)
    (T : Finset (Fin N)) (qT : T → Q) :
    (totalFeasibleFullQueries ψ T qT).card =
      ∑ m : Fin M, (feasibleFactors ψ m T qT).card := by
  rw [totalFeasibleFullQueries, Finset.card_image_of_injective _ hψ]
  simp only [feasibleFactors, Finset.card_filter]
  rw [Fintype.sum_prod_type]

/-- Equivalence between Eq. (52) / Eq. (103)
($\forall m, |\{\mathcal{Q}_{1:N}^{(\theta)} \mid
\mathcal{Q}_{\mathcal{T}}^{(\theta)} = q_{\mathcal{T}}\}| =
M |\{\mathcal{Q}_{1:N}^{(m)} \mid \mathcal{Q}_{\mathcal{T}}^{(m)} = q_{\mathcal{T}}\}|$) and
equal feasible random-factor counts across $m, m' \in [1:M]$
(Section 5.2, `arxiv.tex:583–586` & Section 5.4, `arxiv.tex:804–807`). -/
theorem forall_card_totalFeasibleFullQueries_eq_mul_iff
    {ψ : Fin M × F → (Fin N → Q)} (hψ : Function.Injective ψ)
    (T : Finset (Fin N)) (qT : T → Q) :
    (∀ m : Fin M,
      (totalFeasibleFullQueries ψ T qT).card = M * (feasibleFullQueries ψ m T qT).card) ↔
      ∀ m m' : Fin M,
        (feasibleFactors ψ m T qT).card = (feasibleFactors ψ m' T qT).card := by
  simp_rw [card_totalFeasibleFullQueries_eq_sum hψ,
    card_feasibleFullQueries_eq_card_feasibleFactors hψ]
  constructor
  · intro h m m'
    have hm := h m
    have hm' := h m'
    by_cases hM : M = 0
    · subst hM
      exact Fin.elim0 m
    · exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hM) (hm.symm.trans hm')
  · intro h m
    calc ∑ m' : Fin M, (feasibleFactors ψ m' T qT).card
        = ∑ _m' : Fin M, (feasibleFactors ψ m T qT).card :=
          Finset.sum_congr rfl fun m' _ ↦ h m' m
      _ = M * (feasibleFactors ψ m T qT).card := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end QueryFibers

/-! ### Lemma 2: Uniqueness of the Desired Index -/

section UniquenessOfDesiredIndex

variable {M N : ℕ} {F Q : Type*} [Fintype Q]

/-- **Lemma 2 (Uniqueness of the Desired Index, Section 5.2, lines 510–534)**:
When the query constructor $\psi : \mathrm{Fin}\ M \times F \to (\mathrm{Fin}\ N \to Q)$ is
injective (bijective onto the query realization set), the desired message index $\theta$ has zero
conditional Shannon entropy given the full query tuple $\mathcal{Q}_{1:N}^{(\theta)}$:
$H(\theta \mid \mathcal{Q}_{1:N}^{(\theta)}) = 0$. -/
theorem condEntropyRVReal_theta_fullQuery_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace (Fin M)] [MeasurableSingletonClass (Fin M)]
    [MeasurableSpace (Fin N → Q)] [MeasurableSingletonClass (Fin N → Q)]
    {ψ : Fin M × F → (Fin N → Q)} (hψ : Function.Injective ψ)
    {θ : Ω → Fin M} {Frv : Ω → F}
    (hθ : AEMeasurable θ P) (hQ : AEMeasurable (fun ω ↦ ψ (θ ω, Frv ω)) P) :
    condEntropyRVReal θ (fun ω ↦ ψ (θ ω, Frv ω)) P = 0 := by
  classical
  rw [condEntropyRVReal_eq_zero_iff hθ hQ]
  intro q hq
  have hpre_ne : ((fun ω ↦ ψ (θ ω, Frv ω)) ⁻¹' {q}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    apply hq
    rw [Measure.map_apply_of_aemeasurable hQ (measurableSet_singleton q), hemp, measure_empty]
  rcases hpre_ne with ⟨ω₀, hω₀⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω₀
  refine ⟨θ ω₀, ?_⟩
  rw [Measure.map_apply_of_aemeasurable (hθ.prodMk hQ) (measurableSet_singleton _),
    Measure.map_apply_of_aemeasurable hQ (measurableSet_singleton q)]
  congr 1
  ext ω
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  have hEq : ψ (θ ω, Frv ω) = ψ (θ ω₀, Frv ω₀) := h.trans hω₀.symm
  exact (Prod.mk.inj (hψ hEq)).1

end UniquenessOfDesiredIndex

/-! ### Lemmas 3, 6 and Posterior Entropy Steps of Theorems 2 and 4 -/

section EntropyLemmas

variable {M N : ℕ} {F Q : Type*} [Fintype F] [Nonempty F] [DecidableEq Q]

/-- The posterior probability mass function $\mathrm{Pr}\{\theta = m \mid
\mathcal{Q}_{\mathcal{T}}^{(\theta)} = q_{\mathcal{T}}\}$ of the desired message index $\theta$
given a received colluding-server query realization $q_{\mathcal{T}}$
(Section 5.2, Eq. (48), `arxiv.tex:575–577` & Section 5.4, Eq. (98), `arxiv.tex:794–796`). -/
def posteriorThetaPMF [NeZero M] (ψ : Fin M × F → (Fin N → Q)) (T : Finset (Fin N))
    (qT : T → Q)
    (hqT : (PMF.uniformFintype (Fin M × F)).map (fun mf ↦ subsetQuery ψ mf.1 T mf.2) qT ≠ 0) :
    PMF (Fin M) :=
  ((PMF.uniformFintype (Fin M × F)).fiberCond
    (fun mf ↦ subsetQuery ψ mf.1 T mf.2) qT hqT).map Prod.fst

/-- **Posterior entropy equivalence in Theorems 2 and 4 (Eqs. (48), (98))**:
For any received query realization $q_{\mathcal{T}}$ in the support, the posterior Shannon entropy
$H(\theta \mid \mathcal{Q}_{\mathcal{T}}^{(\theta)} = q_{\mathcal{T}})$ equals $\log M$ if and only
if the posterior distribution is uniform ($\forall m, \mathrm{Pr}\{\theta = m \mid
\mathcal{Q}_{\mathcal{T}}^{(\theta)} = q_{\mathcal{T}}\} = 1/M$), which holds if and only if
$|\{F \mid \mathcal{Q}_{\mathcal{T}}^{(m)} = q_{\mathcal{T}}\}| =
|\{F \mid \mathcal{Q}_{\mathcal{T}}^{(m')} = q_{\mathcal{T}}\}|$ for all $m, m' \in [1:M]$. -/
theorem posteriorThetaEntropy_eq_log_iff_forall_card_feasibleFactors_eq [NeZero M]
    (ψ : Fin M × F → (Fin N → Q)) (T : Finset (Fin N)) (qT : T → Q)
    (hqT : (PMF.uniformFintype (Fin M × F)).map (fun mf ↦ subsetQuery ψ mf.1 T mf.2) qT ≠ 0) :
    pmfShannonEntropyReal (posteriorThetaPMF ψ T qT hqT) = Real.log (M : ℝ) ↔
      ∀ m m' : Fin M,
        (feasibleFactors ψ m T qT).card = (feasibleFactors ψ m' T qT).card := by
  have hcardM : (Fintype.card (Fin M) : ℝ) = (M : ℝ) := by simp
  rw [← hcardM, pmfShannonEntropyReal_eq_log_card_iff, PMF.ext_iff]
  let P₀ := PMF.uniformFintype (Fin M × F)
  let g : Fin M × F → (T → Q) := fun mf ↦ subsetQuery ψ mf.1 T mf.2
  have hpost_apply (m : Fin M) :
      posteriorThetaPMF ψ T qT hqT m =
        ((feasibleFactors ψ m T qT).card : ℝ≥0∞) *
          (Fintype.card (Fin M × F) : ℝ≥0∞)⁻¹ * (P₀.map g qT)⁻¹ := by
    rw [posteriorThetaPMF, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single m]
    · simp only [↓reduceIte]
      have hsum_eq :
          (∑ f : F, P₀.fiberCond g qT hqT (m, f)) =
            ∑ f ∈ feasibleFactors ψ m T qT,
              (Fintype.card (Fin M × F) : ℝ≥0∞)⁻¹ * (P₀.map g qT)⁻¹ := by
        rw [← Finset.sum_subset (Finset.subset_univ (feasibleFactors ψ m T qT))]
        · refine Finset.sum_congr rfl fun f hf ↦ ?_
          have hmem : (m, f) ∈ g ⁻¹' {qT} := by
            simpa [g, feasibleFactors] using hf
          rw [PMF.fiberCond_apply, Set.indicator_of_mem hmem, PMF.uniformFintype_apply]
        · intro f _ hf
          have hmem : (m, f) ∉ g ⁻¹' {qT} := by
            simpa [g, feasibleFactors] using hf
          rw [PMF.fiberCond_apply, Set.indicator_of_notMem hmem, zero_mul]
      rw [hsum_eq, Finset.sum_const, nsmul_eq_mul, mul_assoc]
    · intro m' _ hm'
      refine Finset.sum_eq_zero fun f _ ↦ ?_
      simp [hm'.symm]
    · intro hm
      exact (hm (Finset.mem_univ m)).elim
  have hmap_ne_top : P₀.map g qT ≠ ⊤ := (P₀.map g).apply_ne_top qT
  have hinv_ne_zero : (P₀.map g qT)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hmap_ne_top
  have hinv_ne_top : (P₀.map g qT)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hqT
  have hcard_ne_zero : (Fintype.card (Fin M × F) : ℝ≥0∞)⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  have hcard_ne_top : (Fintype.card (Fin M × F) : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  constructor
  · intro hunif m m'
    have hEq : posteriorThetaPMF ψ T qT hqT m = posteriorThetaPMF ψ T qT hqT m' := by
      rw [hunif m, hunif m']
      rfl
    rw [hpost_apply m, hpost_apply m'] at hEq
    have h1 := (ENNReal.mul_left_inj hinv_ne_zero hinv_ne_top).mp hEq
    have h2 := (ENNReal.mul_left_inj hcard_ne_zero hcard_ne_top).mp h1
    exact Nat.cast_inj.mp h2
  · intro hcards
    have hEq_all (m m' : Fin M) :
        posteriorThetaPMF ψ T qT hqT m = posteriorThetaPMF ψ T qT hqT m' := by
      rw [hpost_apply m, hpost_apply m', hcards m m']
    intro m
    have hsum1 : ∑ m' : Fin M, posteriorThetaPMF ψ T qT hqT m' = 1 := by
      rw [← (posteriorThetaPMF ψ T qT hqT).tsum_coe, tsum_fintype]
    have hsum_const : (∑ m' : Fin M, posteriorThetaPMF ψ T qT hqT m') =
        (Fintype.card (Fin M) : ℝ≥0∞) * posteriorThetaPMF ψ T qT hqT m := by
      rw [Finset.sum_congr rfl fun m' _ ↦ hEq_all m' m, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    rw [hsum1] at hsum_const
    have hM_ne_zero : (Fintype.card (Fin M) : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hM_ne_top : (Fintype.card (Fin M) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [PMF.uniformFintype_apply]
    calc posteriorThetaPMF ψ T qT hqT m
        = 1 * posteriorThetaPMF ψ T qT hqT m := (one_mul _).symm
      _ = ((Fintype.card (Fin M) : ℝ≥0∞)⁻¹ * (Fintype.card (Fin M) : ℝ≥0∞)) *
          posteriorThetaPMF ψ T qT hqT m := by
          rw [ENNReal.inv_mul_cancel hM_ne_zero hM_ne_top]
      _ = (Fintype.card (Fin M) : ℝ≥0∞)⁻¹ *
          ((Fintype.card (Fin M) : ℝ≥0∞) * posteriorThetaPMF ψ T qT hqT m) := mul_assoc _ _ _
      _ = (Fintype.card (Fin M) : ℝ≥0∞)⁻¹ := by rw [← hsum_const, mul_one]

variable [Fintype Q]

/-- The conditional probability mass function of the full query $\mathcal{Q}_{1:N}^{(m)}$ given
$\mathcal{Q}_{\mathcal{T}}^{(m)} = q_{\mathcal{T}}$ when $q_{\mathcal{T}}$ is in the support of
$\mathcal{Q}_{\mathcal{T}}^{(m)}$. -/
def fullQueryGivenSubsetPMF (ψ : Fin M × F → (Fin N → Q)) (m : Fin M) (T : Finset (Fin N))
    (qT : T → Q)
    (hqT : (PMF.uniformFintype F).map (subsetQuery ψ m T) qT ≠ 0) : PMF (Fin N → Q) :=
  ((PMF.uniformFintype F).fiberCond (subsetQuery ψ m T) qT hqT).map (fullQuery ψ m)

/-- The conditional Shannon entropy $H(\mathcal{Q}_{1:N}^{(m)} \mid
\mathcal{Q}_{\mathcal{T}}^{(m)} = q_{\mathcal{T}})$ of the full query given the colluding servers'
query realization $q_{\mathcal{T}}$ equals
$\log |\{F \mid \mathcal{Q}_{\mathcal{T}}^{(m)} = q_{\mathcal{T}}\}|$. -/
theorem pmfShannonEntropyReal_fullQueryGivenSubsetPMF_eq_log_card
    {ψ : Fin M × F → (Fin N → Q)} (hψ : Function.Injective ψ)
    (m : Fin M) (T : Finset (Fin N)) (qT : T → Q)
    (hqT : (PMF.uniformFintype F).map (subsetQuery ψ m T) qT ≠ 0) :
    pmfShannonEntropyReal (fullQueryGivenSubsetPMF ψ m T qT hqT) =
      Real.log ((feasibleFactors ψ m T qT).card : ℝ) := by
  classical
  have hinj_m : Function.Injective (fullQuery ψ m) := fun f₁ f₂ h ↦
    (Prod.mk.inj (hψ h)).2
  rw [fullQueryGivenSubsetPMF, pmfShannonEntropyReal_map_of_injective _ hinj_m]
  set p := (PMF.uniformFintype F).fiberCond (subsetQuery ψ m T) qT hqT
  let S := feasibleFactors ψ m T qT
  have hmap_val : (PMF.uniformFintype F).map (subsetQuery ψ m T) qT =
      (S.card : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ := by
    rw [PMF.map_apply, tsum_fintype]
    simp only [PMF.uniformFintype_apply]
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · trans (∑ _x ∈ S, (Fintype.card F : ℝ≥0∞)⁻¹)
      · refine Finset.sum_congr rfl fun f hf ↦ ?_
        have hq : qT = subsetQuery ψ m T f := by
          simpa [S, feasibleFactors, eq_comm] using hf
        simp [hq]
      · rw [Finset.sum_const, nsmul_eq_mul]
    · intro f _ hf
      have hq : ¬(qT = subsetQuery ψ m T f) := by
        simpa [S, feasibleFactors, eq_comm] using hf
      simp [hq]
  have hS_ne : S.card ≠ 0 := by
    intro h0
    apply hqT
    rw [hmap_val, h0, Nat.cast_zero, zero_mul]
  have hp_apply (f : F) : (p f).toReal = if f ∈ S then (S.card : ℝ)⁻¹ else 0 := by
    rw [PMF.fiberCond_apply, hmap_val]
    by_cases hf : f ∈ S
    · have hf' : f ∈ subsetQuery ψ m T ⁻¹' {qT} := by
        simpa [S, feasibleFactors] using hf
      have hF_real : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [Set.indicator_of_mem hf', ite_eq_left_iff.mpr fun h ↦ (h hf).elim,
        PMF.uniformFintype_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_mul,
        ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        mul_inv, inv_inv]
      calc (Fintype.card F : ℝ)⁻¹ * ((S.card : ℝ)⁻¹ * (Fintype.card F : ℝ))
          = ((Fintype.card F : ℝ)⁻¹ * (Fintype.card F : ℝ)) * (S.card : ℝ)⁻¹ := by ring
        _ = (S.card : ℝ)⁻¹ := by rw [inv_mul_cancel₀ hF_real, one_mul]
    · have hf' : f ∉ subsetQuery ψ m T ⁻¹' {qT} := by
        simpa [S, feasibleFactors] using hf
      rw [Set.indicator_of_notMem hf', ite_eq_right_iff.mpr fun h ↦ (hf h).elim,
        zero_mul, ENNReal.toReal_zero]
  rw [pmfShannonEntropyReal_def]
  simp_rw [hp_apply]
  have hsum : (∑ x : F, Real.negMulLog (if x ∈ S then (S.card : ℝ)⁻¹ else 0)) =
      ∑ x ∈ S, Real.negMulLog (S.card : ℝ)⁻¹ := by
    have hite : ∀ x : F,
        Real.negMulLog (if x ∈ S then (S.card : ℝ)⁻¹ else 0) =
          if x ∈ S then Real.negMulLog (S.card : ℝ)⁻¹ else 0 := fun x ↦ by
      by_cases hx : x ∈ S
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hx).elim,
          ite_eq_left_iff.mpr fun h ↦ (h hx).elim]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hx h).elim,
          ite_eq_right_iff.mpr fun h ↦ (hx h).elim, Real.negMulLog_zero]
    simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, Real.negMulLog, Real.log_inv]
  have hS_real : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS_ne
  ring_nf
  rw [mul_inv_cancel₀ hS_real, one_mul]

/-- **Lemma 6 (Entropy of the Query for the Colluding Servers, Section 5.4,
lines 758–775)**:
Under the colluding privacy condition
$\mathrm{Pr}\{\mathcal{Q}_{\mathcal{T}}^{(m)} = q_{\mathcal{T}}\} =
\mathrm{Pr}\{\mathcal{Q}_{\mathcal{T}}^{(m')} = q_{\mathcal{T}}\}$, the conditional Shannon entropy
$H(\mathcal{Q}_{1:N}^{(m)} \mid \mathcal{Q}_{\mathcal{T}}^{(m)} = q_{\mathcal{T}})$ equals
$H(\mathcal{Q}_{1:N}^{(m')} \mid \mathcal{Q}_{\mathcal{T}}^{(m')} = q_{\mathcal{T}})$. -/
theorem fiberEntropy_fullQuery_given_subsetQuery_eq
    {ψ : Fin M × F → (Fin N → Q)} (hψ : Function.Injective ψ)
    (m m' : Fin M) (T : Finset (Fin N)) (qT : T → Q)
    (hqT : (PMF.uniformFintype F).map (subsetQuery ψ m T) qT ≠ 0)
    (hqT' : (PMF.uniformFintype F).map (subsetQuery ψ m' T) qT ≠ 0)
    (hprob : subsetQueryProb ψ m T qT = subsetQueryProb ψ m' T qT) :
    pmfShannonEntropyReal (fullQueryGivenSubsetPMF ψ m T qT hqT) =
      pmfShannonEntropyReal (fullQueryGivenSubsetPMF ψ m' T qT hqT') := by
  rw [pmfShannonEntropyReal_fullQueryGivenSubsetPMF_eq_log_card hψ m T qT hqT,
    pmfShannonEntropyReal_fullQueryGivenSubsetPMF_eq_log_card hψ m' T qT hqT',
    (subsetQueryProb_eq_iff_card_feasibleFactors_eq ψ m m' T qT).mp hprob]

/-- **Lemma 3 (Entropy of the Query for Unresponsive or Byzantine Servers, Section 5.2, lines
540–559)**:
Under $\mathrm{Pr}\{\mathcal{Q}_j^{(m)} = q_j\} = \mathrm{Pr}\{\mathcal{Q}_j^{(m')} = q_j\}$, the
conditional Shannon entropy $H(\mathcal{Q}_{1:N}^{(m)} \mid \mathcal{Q}_j^{(m)} = q_j)$ equals
$H(\mathcal{Q}_{1:N}^{(m')} \mid \mathcal{Q}_j^{(m')} = q_j)$. -/
theorem fiberEntropy_fullQuery_given_singleQuery_eq
    {ψ : Fin M × F → (Fin N → Q)} (hψ : Function.Injective ψ)
    (m m' : Fin M) (j : Fin N) (qj : Q)
    (hqj : (PMF.uniformFintype F).map (subsetQuery ψ m {j}) (fun _ ↦ qj) ≠ 0)
    (hqj' : (PMF.uniformFintype F).map (subsetQuery ψ m' {j}) (fun _ ↦ qj) ≠ 0)
    (hprob : singleQueryProb ψ m j qj = singleQueryProb ψ m' j qj) :
    pmfShannonEntropyReal (fullQueryGivenSubsetPMF ψ m {j} (fun _ ↦ qj) hqj) =
      pmfShannonEntropyReal (fullQueryGivenSubsetPMF ψ m' {j} (fun _ ↦ qj) hqj') := by
  apply fiberEntropy_fullQuery_given_subsetQuery_eq hψ m m' {j} (fun _ ↦ qj) hqj hqj'
  rw [subsetQueryProb_eq_iff_card_feasibleFactors_eq]
  have hsingle := (singleQueryProb_eq_iff_card_feasibleFactorsSingle_eq ψ m m' j qj).mp hprob
  have hfeq (m₀ : Fin M) :
      feasibleFactors ψ m₀ {j} (fun _ ↦ qj) = feasibleFactorsSingle ψ m₀ j qj := by
    ext f
    simp only [mem_feasibleFactors_iff, mem_feasibleFactorsSingle_iff, funext_iff,
      subsetQuery, singleQuery, Subtype.forall, Finset.mem_singleton]
    exact ⟨fun h ↦ h j rfl, fun h k hk ↦ hk ▸ h⟩
  rw [hfeq m, hfeq m', hsingle]

/-- Average conditional entropy formulation of **Lemma 6**:
If $\mathrm{Pr}\{\mathcal{Q}_{\mathcal{T}}^{(m)} = q_{\mathcal{T}}\} =
\mathrm{Pr}\{\mathcal{Q}_{\mathcal{T}}^{(m')} = q_{\mathcal{T}}\}$ for all $q_{\mathcal{T}}$, then
$H(\mathcal{Q}_{1:N}^{(m)} \mid \mathcal{Q}_{\mathcal{T}}^{(m)}) =
H(\mathcal{Q}_{1:N}^{(m')} \mid \mathcal{Q}_{\mathcal{T}}^{(m')})$. -/
theorem condEntropyRVReal_fullQuery_given_subsetQuery_eq
    [MeasurableSpace F] [MeasurableSingletonClass F]
    [MeasurableSpace (Fin N → Q)] [MeasurableSingletonClass (Fin N → Q)]
    {ψ : Fin M × F → (Fin N → Q)} (hψ : Function.Injective ψ)
    (m m' : Fin M) (T : Finset (Fin N))
    [MeasurableSpace (T → Q)] [MeasurableSingletonClass (T → Q)]
    (hprob : ∀ qT : T → Q, subsetQueryProb ψ m T qT = subsetQueryProb ψ m' T qT) :
    let μF := (PMF.uniformFintype F).toMeasure
    condEntropyRVReal (fullQuery ψ m) (subsetQuery ψ m T) μF =
      condEntropyRVReal (fullQuery ψ m') (subsetQuery ψ m' T) μF := by
  intro μF
  have hfull (m₀ : Fin M) :
      shannonEntropyRVReal (fun f : F ↦ (fullQuery ψ m₀ f, subsetQuery ψ m₀ T f)) μF =
        Real.log (Fintype.card F : ℝ) := by
    have hinj : Function.Injective (fun f : F ↦ (fullQuery ψ m₀ f, subsetQuery ψ m₀ T f)) :=
      fun f₁ f₂ h ↦ (Prod.mk.inj (hψ (congr_arg Prod.fst h))).2
    dsimp only [μF]
    rw [shannonEntropyRVReal_def,
      (PMF.uniformFintype F).toMeasure_map _ Measurable.of_discrete,
      shannonEntropyReal_toMeasure,
      pmfShannonEntropyReal_map_of_injective _ hinj,
      (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype F)).mpr rfl]
  have hsub : shannonEntropyRVReal (subsetQuery ψ m T) μF =
      shannonEntropyRVReal (subsetQuery ψ m' T) μF := by
    rw [shannonEntropyRVReal_def, shannonEntropyRVReal_def,
      shannonEntropyReal_def, shannonEntropyReal_def]
    refine Finset.sum_congr rfl fun qT _ ↦ ?_
    rw [measureReal_map_subsetQuery_eq_subsetQueryProb,
      measureReal_map_subsetQuery_eq_subsetQueryProb, hprob qT]
  have hchain (m₀ : Fin M) :=
    shannonEntropyRVReal_prod_eq_right (P := μF)
      (U := fullQuery ψ m₀) (V := subsetQuery ψ m₀ T)
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  linarith [hchain m, hchain m', hfull m, hfull m', hsub]

/-- Average conditional entropy formulation of **Lemma 3**:
If $\mathrm{Pr}\{\mathcal{Q}_j^{(m)} = q_j\} = \mathrm{Pr}\{\mathcal{Q}_j^{(m')} = q_j\}$ for all
$q_j$, then $H(\mathcal{Q}_{1:N}^{(m)} \mid \mathcal{Q}_j^{(m)}) =
H(\mathcal{Q}_{1:N}^{(m')} \mid \mathcal{Q}_j^{(m')})$. -/
theorem condEntropyRVReal_fullQuery_given_singleQuery_eq
    [MeasurableSpace F] [MeasurableSingletonClass F]
    [MeasurableSpace (Fin N → Q)] [MeasurableSingletonClass (Fin N → Q)]
    [MeasurableSpace Q] [MeasurableSingletonClass Q]
    {ψ : Fin M × F → (Fin N → Q)} (hψ : Function.Injective ψ)
    (m m' : Fin M) (j : Fin N)
    (hprob : ∀ qj : Q, singleQueryProb ψ m j qj = singleQueryProb ψ m' j qj) :
    let μF := (PMF.uniformFintype F).toMeasure
    condEntropyRVReal (fullQuery ψ m) (singleQuery ψ m j) μF =
      condEntropyRVReal (fullQuery ψ m') (singleQuery ψ m' j) μF := by
  intro μF
  have hfull (m₀ : Fin M) :
      shannonEntropyRVReal (fun f : F ↦ (fullQuery ψ m₀ f, singleQuery ψ m₀ j f)) μF =
        Real.log (Fintype.card F : ℝ) := by
    have hinj : Function.Injective (fun f : F ↦ (fullQuery ψ m₀ f, singleQuery ψ m₀ j f)) :=
      fun f₁ f₂ h ↦ (Prod.mk.inj (hψ (congr_arg Prod.fst h))).2
    dsimp only [μF]
    rw [shannonEntropyRVReal_def,
      (PMF.uniformFintype F).toMeasure_map _ Measurable.of_discrete,
      shannonEntropyReal_toMeasure,
      pmfShannonEntropyReal_map_of_injective _ hinj,
      (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype F)).mpr rfl]
  have hsub : shannonEntropyRVReal (singleQuery ψ m j) μF =
      shannonEntropyRVReal (singleQuery ψ m' j) μF := by
    rw [shannonEntropyRVReal_def, shannonEntropyRVReal_def,
      shannonEntropyReal_def, shannonEntropyReal_def]
    refine Finset.sum_congr rfl fun qj _ ↦ ?_
    rw [measureReal_map_singleQuery_eq_singleQueryProb,
      measureReal_map_singleQuery_eq_singleQueryProb, hprob qj]
  have hchain (m₀ : Fin M) :=
    shannonEntropyRVReal_prod_eq_right (P := μF)
      (U := fullQuery ψ m₀) (V := singleQuery ψ m₀ j)
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  linarith [hchain m, hchain m', hfull m, hfull m', hsub]

end EntropyLemmas

/-! ### Lemmas 1 and 5: Joint Model $(\theta, F, \mathcal{W}_{1:M})$ and Mutual Information -/

section MutualInformationPrivacy

variable {M N : ℕ} [NeZero M] {F Q W : Type*} [Fintype F] [Nonempty F] [DecidableEq Q]
  [MeasurableSpace (Fin M)] [MeasurableSingletonClass (Fin M)]
  [MeasurableSpace F] [MeasurableSingletonClass F]
  [MeasurableSpace Q] [MeasurableSingletonClass Q]
  [MeasurableSpace W] [MeasurableSingletonClass W]

/-- Canonical probability space $\Omega = (\mathrm{Fin}\ M \times F) \times W$ where the desired
message index $\theta$ is chosen uniformly over $[1:M]$, the query random factor $F$ is chosen
uniformly over $\mathcal{F}$, and $(\theta, F)$ is independent of the message tuple
$\mathcal{W}_{1:M} \in W$ (Section 3, line 163 & Section 5.2, line 487). -/
abbrev PIRProbSpace (M : ℕ) (F W : Type*) : Type _ :=
  (Fin M × F) × W

/-- Canonical joint probability measure on `PIRProbSpace M F W` with uniform $(\theta, F)$
independent of $\mu_W$. -/
@[expose] def pirJointMeasure (μW : Measure W) : Measure (PIRProbSpace M F W) :=
  ((PMF.uniformFintype (Fin M × F)).toMeasure).prod μW

instance instIsProbabilityMeasurePirJointMeasure (μW : Measure W) [IsProbabilityMeasure μW] :
    IsProbabilityMeasure (pirJointMeasure (M := M) (F := F) μW) :=
  Measure.prod.instIsProbabilityMeasure _ _

/-- The desired message index random variable $\theta : \Omega \to \mathrm{Fin}\ M$. -/
@[expose] def thetaRV : PIRProbSpace M F W → Fin M :=
  fun ω ↦ ω.1.1

/-- The query random factor random variable $F_{\mathrm{rv}} : \Omega \to F$. -/
@[expose] def factorRV : PIRProbSpace M F W → F :=
  fun ω ↦ ω.1.2

/-- The message tuple random variable $\mathcal{W}_{1:M} : \Omega \to W$. -/
@[expose] def messagesRV : PIRProbSpace M F W → W :=
  fun ω ↦ ω.2

/-- The single-server query random variable $\mathcal{Q}_j^{(\theta)} : \Omega \to Q$ received by
server $j$. -/
@[expose] def singleQueryRV (ψ : Fin M × F → (Fin N → Q)) (j : Fin N) : PIRProbSpace M F W → Q :=
  fun ω ↦ singleQuery ψ ω.1.1 j ω.1.2

/-- The colluding-subset query random variable
$\mathcal{Q}_{\mathcal{T}}^{(\theta)} : \Omega \to (\mathcal{T} \to Q)$ received by servers in
$\mathcal{T}$. -/
@[expose] def subsetQueryRV (ψ : Fin M × F → (Fin N → Q)) (T : Finset (Fin N)) :
    PIRProbSpace M F W → (T → Q) :=
  fun ω ↦ subsetQuery ψ ω.1.1 T ω.1.2

/-- Information-theoretic colluding privacy predicate (Section 3, Eq. (5), `arxiv.tex:168`):
$I(\theta; \mathcal{Q}_{\mathcal{T}}^{(\theta)}, \mathcal{W}_{1:M}) = 0$. -/
@[expose] def IsColludingPrivate (ψ : Fin M × F → (Fin N → Q)) (T : Finset (Fin N))
    [MeasurableSpace (T → Q)] (μW : Measure W) : Prop :=
  mutualInfoRV thetaRV (fun ω ↦ (subsetQueryRV ψ T ω, messagesRV ω))
    (pirJointMeasure (M := M) (F := F) μW) = 0

/-- Information-theoretic single-server privacy predicate for robust PIR ($N = S + U$, Eq. (8),
`arxiv.tex:184`) and Byzantine PIR ($N = S + 2B$, Eq. (9), `arxiv.tex:187`):
$I(\theta; \mathcal{Q}_j^{(\theta)}, \mathcal{W}_{1:M}) = 0$. -/
@[expose] def IsSingleServerPrivate (ψ : Fin M × F → (Fin N → Q))
    (j : Fin N) (μW : Measure W) : Prop :=
  mutualInfoRV thetaRV (fun ω ↦ (singleQueryRV ψ j ω, messagesRV ω))
    (pirJointMeasure (M := M) (F := F) μW) = 0

omit [MeasurableSingletonClass W] in
private lemma thetaRV_prob_singleton (μW : Measure W) [IsProbabilityMeasure μW] (m : Fin M) :
    (pirJointMeasure (M := M) (F := F) μW).real (thetaRV ⁻¹' {m}) = (M : ℝ)⁻¹ := by
  have hpre : (thetaRV ⁻¹' ({m} : Set (Fin M)) : Set (PIRProbSpace M F W)) =
      (((({m} : Finset (Fin M)) ×ˢ (Finset.univ : Finset F) : Finset (Fin M × F)) :
        Set (Fin M × F))) ×ˢ (Set.univ : Set W) := by
    ext ⟨⟨m', f⟩, w⟩
    simp [thetaRV, eq_comm]
  rw [pirJointMeasure, hpre, Measure.real, Measure.prod_prod, measure_univ, mul_one,
    (PMF.uniformFintype (Fin M × F)).toMeasure_apply_finset]
  simp only [PMF.uniformFintype_apply]
  rw [Finset.sum_const, Finset.card_product, Finset.card_singleton, one_mul, Finset.card_univ,
    nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Nat.cast_mul, mul_inv]
  have hF : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← mul_assoc, mul_comm (Fintype.card F : ℝ) (M : ℝ)⁻¹, mul_assoc,
    mul_inv_cancel₀ hF, mul_one]

omit [MeasurableSpace Q] [MeasurableSingletonClass Q] [MeasurableSingletonClass W] in
private lemma thetaRV_subsetQueryRV_messagesRV_prob_inter
    (ψ : Fin M × F → (Fin N → Q)) (T : Finset (Fin N))
    (μW : Measure W) [IsProbabilityMeasure μW] (m : Fin M) (qT : T → Q) (w : W) :
    (pirJointMeasure (M := M) (F := F) μW).real
      (thetaRV ⁻¹' {m} ∩ (fun ω ↦ (subsetQueryRV ψ T ω, messagesRV ω)) ⁻¹' {(qT, w)}) =
      (M : ℝ)⁻¹ * subsetQueryProb ψ m T qT * μW.real {w} := by
  have hpre : (thetaRV ⁻¹' ({m} : Set (Fin M)) ∩
      (fun ω ↦ (subsetQueryRV ψ T ω, messagesRV ω)) ⁻¹' {(qT, w)} :
        Set (PIRProbSpace M F W)) =
      (((({m} : Finset (Fin M)) ×ˢ feasibleFactors ψ m T qT : Finset (Fin M × F)) :
        Set (Fin M × F))) ×ˢ ({w} : Set W) := by
    ext ⟨⟨m', f⟩, w'⟩
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
      Set.mem_prod, Finset.mem_coe, Finset.mem_product, Finset.mem_singleton,
      mem_feasibleFactors_iff, thetaRV, subsetQueryRV, messagesRV]
    constructor
    · rintro ⟨rfl, hq, rfl⟩
      exact ⟨⟨rfl, hq⟩, rfl⟩
    · rintro ⟨⟨rfl, hq⟩, rfl⟩
      exact ⟨rfl, hq, rfl⟩
  rw [pirJointMeasure, hpre, Measure.real, Measure.prod_prod,
    (PMF.uniformFintype (Fin M × F)).toMeasure_apply_finset]
  simp only [PMF.uniformFintype_apply]
  rw [Finset.sum_const, Finset.card_product, Finset.card_singleton, one_mul, nsmul_eq_mul,
    Fintype.card_prod, Fintype.card_fin,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_mul, mul_inv,
    subsetQueryProb, div_eq_mul_inv, Measure.real]
  ring

omit [MeasurableSpace Q] [MeasurableSingletonClass Q] [MeasurableSingletonClass W] in
private lemma subsetQueryRV_messagesRV_prob_singleton
    (ψ : Fin M × F → (Fin N → Q)) (T : Finset (Fin N))
    (μW : Measure W) [IsProbabilityMeasure μW] (qT : T → Q) (w : W) :
    (pirJointMeasure (M := M) (F := F) μW).real
      ((fun ω ↦ (subsetQueryRV ψ T ω, messagesRV ω)) ⁻¹' {(qT, w)}) =
      (M : ℝ)⁻¹ * (∑ m : Fin M, subsetQueryProb ψ m T qT) * μW.real {w} := by
  let S : Finset (Fin M × F) :=
    Finset.univ.filter fun mf : Fin M × F ↦ subsetQuery ψ mf.1 T mf.2 = qT
  have hpre : ((fun ω ↦ (subsetQueryRV ψ T ω, messagesRV ω)) ⁻¹' {(qT, w)} :
      Set (PIRProbSpace M F W)) = ((S : Set (Fin M × F))) ×ˢ ({w} : Set W) := by
    ext ⟨⟨m', f⟩, w'⟩
    simp [S, subsetQueryRV, messagesRV]
  have hScard : (S.card : ℝ) = ∑ m : Fin M, ((feasibleFactors ψ m T qT).card : ℝ) := by
    have hnat : S.card = ∑ m : Fin M, (feasibleFactors ψ m T qT).card := by
      simp only [S, feasibleFactors, Finset.card_filter]
      rw [Fintype.sum_prod_type]
    exact_mod_cast hnat
  rw [pirJointMeasure, hpre, Measure.real, Measure.prod_prod,
    (PMF.uniformFintype (Fin M × F)).toMeasure_apply_finset]
  simp only [PMF.uniformFintype_apply]
  rw [Finset.sum_const, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_mul, mul_inv,
    hScard, Measure.real]
  simp only [subsetQueryProb, div_eq_mul_inv, ← Finset.sum_mul]
  ring

omit [MeasurableSpace Q] [MeasurableSingletonClass Q] in
/-- **Lemma 5 (Sufficient Condition for Colluding Privacy, Section 5.4)**:
If $\mathrm{Pr}\{\mathcal{Q}_{\mathcal{T}}^{(m)} = q_{\mathcal{T}}\} =
\mathrm{Pr}\{\mathcal{Q}_{\mathcal{T}}^{(m')} = q_{\mathcal{T}}\}$ for all $m, m' \in [1:M]$ and
$q_{\mathcal{T}}$, then $I(\theta; \mathcal{Q}_{\mathcal{T}}^{(\theta)}, \mathcal{W}_{1:M}) = 0$. -/
theorem mutualInfoRV_subsetQuery_eq_zero_of_subsetQueryProb_eq
    [Finite Q] [Finite W]
    (ψ : Fin M × F → (Fin N → Q)) (T : Finset (Fin N))
    [MeasurableSpace (T → Q)] [MeasurableSingletonClass (T → Q)]
    (μW : Measure W) [IsProbabilityMeasure μW]
    (hprob : ∀ (m m' : Fin M) (qT : T → Q),
      subsetQueryProb ψ m T qT = subsetQueryProb ψ m' T qT) :
    IsColludingPrivate ψ T μW := by
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype W := Fintype.ofFinite W
  let P := pirJointMeasure (M := M) (F := F) μW
  let U := thetaRV (M := M) (F := F) (W := W)
  let V := fun ω : PIRProbSpace M F W ↦ (subsetQueryRV ψ T ω, messagesRV ω)
  have hU : AEMeasurable U P := Measurable.of_discrete.aemeasurable
  have hV : AEMeasurable V P := Measurable.of_discrete.aemeasurable
  rw [IsColludingPrivate, mutualInfoRV_def, mutualInfo_eq_zero_iff]
  set ρ := P.map fun ω ↦ (U ω, V ω)
  have hpmf : ρ.toPMF = (ρ.fst.prod ρ.snd).toPMF := by
    ext ⟨m, ⟨qT, w⟩⟩
    rw [← ENNReal.toReal_eq_toReal_iff' (ρ.toPMF.apply_ne_top _)
      ((ρ.fst.prod ρ.snd).toPMF.apply_ne_top _),
      Measure.toPMF_apply, Measure.toPMF_apply,
      ← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul,
      Measure.fst_map_prodMk₀ hU hV, Measure.snd_map_prodMk₀ hU hV,
      Measure.map_apply_of_aemeasurable (hU.prodMk hV)
        ((measurableSet_singleton _).prod (measurableSet_singleton _)),
      Set.mk_preimage_prod,
      Measure.map_apply_of_aemeasurable hU (measurableSet_singleton _),
      Measure.map_apply_of_aemeasurable hV (measurableSet_singleton _),
      ← Measure.real, ← Measure.real, ← Measure.real,
      thetaRV_subsetQueryRV_messagesRV_prob_inter,
      thetaRV_prob_singleton,
      subsetQueryRV_messagesRV_prob_singleton]
    have hsum : (∑ m' : Fin M, subsetQueryProb ψ m' T qT) =
        (M : ℝ) * subsetQueryProb ψ m T qT := by
      rw [Finset.sum_congr rfl fun m' _ ↦ hprob m' m qT, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
    rw [hsum, inv_mul_cancel_left₀ hM]
    ring
  have hρ : ρ = ρ.fst.prod ρ.snd := by
    calc ρ = ρ.toPMF.toMeasure := ρ.toPMF_toMeasure.symm
      _ = (ρ.fst.prod ρ.snd).toPMF.toMeasure := by rw [hpmf]
      _ = ρ.fst.prod ρ.snd := (ρ.fst.prod ρ.snd).toPMF_toMeasure
  exact hρ

omit [MeasurableSpace Q] [MeasurableSingletonClass Q] in
/-- **Necessary and sufficient characterization of Colluding Privacy (Section 5.4, Lemma 5 &
Theorem 4, Eq. (5), `arxiv.tex:168`)**:
$I(\theta; \mathcal{Q}_{\mathcal{T}}^{(\theta)}, \mathcal{W}_{1:M}) = 0$ holds if and only if
$|\{F \mid \mathcal{Q}_{\mathcal{T}}^{(m)} = q_{\mathcal{T}}\}| =
|\{F \mid \mathcal{Q}_{\mathcal{T}}^{(m')} = q_{\mathcal{T}}\}|$ for all $m, m' \in [1:M]$ and
$q_{\mathcal{T}}$. -/
theorem mutualInfoRV_subsetQuery_eq_zero_iff
    [Finite Q] [Finite W]
    (ψ : Fin M × F → (Fin N → Q)) (T : Finset (Fin N))
    [MeasurableSpace (T → Q)] [MeasurableSingletonClass (T → Q)]
    (μW : Measure W) [IsProbabilityMeasure μW] :
    IsColludingPrivate ψ T μW ↔
      ∀ (m m' : Fin M) (qT : T → Q),
        (feasibleFactors ψ m T qT).card = (feasibleFactors ψ m' T qT).card := by
  simp_rw [← subsetQueryProb_eq_iff_card_feasibleFactors_eq]
  refine ⟨fun hpriv m m' qT ↦ ?_,
    mutualInfoRV_subsetQuery_eq_zero_of_subsetQueryProb_eq ψ T μW⟩
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype W := Fintype.ofFinite W
  let P := pirJointMeasure (M := M) (F := F) μW
  have hindep : IndepFun thetaRV (fun ω ↦ (subsetQueryRV ψ T ω, messagesRV ω)) P :=
    (mutualInfoRV_eq_zero_iff_indepFun Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable).mp hpriv
  have hsumW : ∑ w : W, μW.real {w} = 1 := by
    have h1 : μW.real Set.univ = 1 := probReal_univ
    rw [show (Set.univ : Set W) = ((Finset.univ : Finset W) : Set W) by simp,
      Measure.real, ← sum_measure_singleton,
      ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μW _] at h1
    exact h1
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : W, μW.real {w₀} ≠ 0 := by
    by_contra h0
    push Not at h0
    have : (∑ w : W, μW.real {w}) = 0 := Finset.sum_eq_zero fun w _ ↦ h0 w
    linarith
  have hprod (m₀ : Fin M) :
      P.real (thetaRV ⁻¹' {m₀} ∩
        (fun ω ↦ (subsetQueryRV ψ T ω, messagesRV ω)) ⁻¹' {(qT, w₀)}) =
      P.real (thetaRV ⁻¹' {m₀}) *
        P.real ((fun ω ↦ (subsetQueryRV ψ T ω, messagesRV ω)) ⁻¹' {(qT, w₀)}) := by
    have hE := (indepFun_iff_measure_inter_preimage_eq_mul.mp hindep)
      {m₀} {(qT, w₀)} (measurableSet_singleton _) (measurableSet_singleton _)
    simpa [Measure.real, ENNReal.toReal_mul] using congr_arg ENNReal.toReal hE
  have hm := hprod m
  have hm' := hprod m'
  rw [thetaRV_subsetQueryRV_messagesRV_prob_inter, thetaRV_prob_singleton] at hm hm'
  have hEq : (M : ℝ)⁻¹ * subsetQueryProb ψ m T qT * μW.real {w₀} =
      (M : ℝ)⁻¹ * subsetQueryProb ψ m' T qT * μW.real {w₀} := hm.trans hm'.symm
  have hM : (M : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne M))
  exact mul_left_cancel₀ hM (mul_right_cancel₀ hw₀ hEq)

/-- **Lemma 1 (Sufficient Condition for Robust and Byzantine Privacy, Section 5.2)**:
If $\mathrm{Pr}\{\mathcal{Q}_j^{(m)} = q_j\} = \mathrm{Pr}\{\mathcal{Q}_j^{(m')} = q_j\}$ for all
$m, m' \in [1:M]$ and $q_j \in Q$, then
$I(\theta; \mathcal{Q}_j^{(\theta)}, \mathcal{W}_{1:M}) = 0$. -/
theorem mutualInfoRV_singleQuery_eq_zero_of_singleQueryProb_eq
    [Finite Q] [Finite W]
    (ψ : Fin M × F → (Fin N → Q)) (j : Fin N)
    (μW : Measure W) [IsProbabilityMeasure μW]
    (hprob : ∀ (m m' : Fin M) (qj : Q),
      singleQueryProb ψ m j qj = singleQueryProb ψ m' j qj) :
    IsSingleServerPrivate ψ j μW := by
  let e : (({j} : Finset (Fin N)) → Q) × W ≃ᵐ Q × W :=
    { toFun := fun qw ↦ (qw.1 ⟨j, Finset.mem_singleton_self j⟩, qw.2)
      invFun := fun qw ↦ (fun _ ↦ qw.1, qw.2)
      left_inv := fun qw ↦ by
        ext ⟨k, hk⟩
        · have hkj : k = j := Finset.mem_singleton.mp hk
          subst hkj
          rfl
        · rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := Measurable.of_discrete
      measurable_invFun := Measurable.of_discrete }
  have hcoll : IsColludingPrivate ψ {j} μW := by
    apply mutualInfoRV_subsetQuery_eq_zero_of_subsetQueryProb_eq
    intro m m' qT
    rw [subsetQueryProb_eq_iff_card_feasibleFactors_eq]
    have hfeq (m₀ : Fin M) :
        feasibleFactors ψ m₀ {j} qT =
          feasibleFactorsSingle ψ m₀ j (qT ⟨j, Finset.mem_singleton_self j⟩) := by
      ext f
      simp only [mem_feasibleFactors_iff, mem_feasibleFactorsSingle_iff, funext_iff,
        subsetQuery, singleQuery, Subtype.forall, Finset.mem_singleton]
      exact ⟨fun h ↦ h j rfl, fun h k hk ↦ hk ▸ h⟩
    rw [hfeq m, hfeq m']
    exact (singleQueryProb_eq_iff_card_feasibleFactorsSingle_eq ψ m m' j _).mp (hprob m m' _)
  rw [IsSingleServerPrivate,
    mutualInfoRV_eq_zero_iff_indepFun Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable]
  have hindep := (mutualInfoRV_eq_zero_iff_indepFun Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable).mp hcoll
  exact hindep.comp measurable_id e.measurable

/-- **Necessary and sufficient characterization of Robust and Byzantine Single-Server Privacy
(Section 5.2, Lemma 1 & Theorem 2, Eqs. (8)–(9), `arxiv.tex:184–187`)**:
$I(\theta; \mathcal{Q}_j^{(\theta)}, \mathcal{W}_{1:M}) = 0$ holds if and only if
$|\{F \mid \mathcal{Q}_j^{(m)} = q_j\}| = |\{F \mid \mathcal{Q}_j^{(m')} = q_j\}|$ for all
$m, m' \in [1:M]$ and $q_j \in Q$. -/
theorem mutualInfoRV_singleQuery_eq_zero_iff
    [Finite Q] [Finite W]
    (ψ : Fin M × F → (Fin N → Q)) (j : Fin N)
    (μW : Measure W) [IsProbabilityMeasure μW] :
    IsSingleServerPrivate ψ j μW ↔
      ∀ (m m' : Fin M) (qj : Q),
        (feasibleFactorsSingle ψ m j qj).card = (feasibleFactorsSingle ψ m' j qj).card := by
  simp_rw [← singleQueryProb_eq_iff_card_feasibleFactorsSingle_eq]
  refine ⟨fun hpriv m m' qj ↦ ?_,
    mutualInfoRV_singleQuery_eq_zero_of_singleQueryProb_eq ψ j μW⟩
  let e : Q × W → (({j} : Finset (Fin N)) → Q) × W := fun qw ↦ (fun _ ↦ qw.1, qw.2)
  have hcoll : IsColludingPrivate ψ {j} μW := by
    rw [IsColludingPrivate,
      mutualInfoRV_eq_zero_iff_indepFun Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable]
    have hindep := (mutualInfoRV_eq_zero_iff_indepFun Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable).mp hpriv
    have hcomp := hindep.comp measurable_id (Measurable.of_discrete (f := e))
    have hfun : (fun ω : PIRProbSpace M F W ↦ (subsetQueryRV ψ {j} ω, messagesRV ω)) =
        e ∘ (fun ω : PIRProbSpace M F W ↦ (singleQueryRV ψ j ω, messagesRV ω)) := by
      funext ω
      refine Prod.ext (funext fun ⟨k, hk⟩ ↦ ?_) rfl
      have hkj : k = j := Finset.mem_singleton.mp hk
      subst hkj
      rfl
    simpa [hfun] using hcomp
  have hcards := (mutualInfoRV_subsetQuery_eq_zero_iff ψ {j} μW).mp hcoll m m' (fun _ ↦ qj)
  have hfeq (m₀ : Fin M) :
      feasibleFactors ψ m₀ {j} (fun _ ↦ qj) = feasibleFactorsSingle ψ m₀ j qj := by
    ext f
    simp only [mem_feasibleFactors_iff, mem_feasibleFactorsSingle_iff, funext_iff,
      subsetQuery, singleQuery, Subtype.forall, Finset.mem_singleton]
    exact ⟨fun h ↦ h j rfl, fun h k hk ↦ hk ▸ h⟩
  rw [hfeq m, hfeq m'] at hcards
  exact (singleQueryProb_eq_iff_card_feasibleFactorsSingle_eq ψ m m' j qj).mpr hcards

end MutualInformationPrivacy

end Papers.arxiv_2511_06003
