module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqian Qin, Yuchao Tang, Jigen Peng,
   "Nonlinear forward-backward-half forward splitting with momentum for monotone inclusions",
   arXiv:2510.24489 (arXiv:2510.24489v2), https://arxiv.org/abs/2510.24489. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2510_24489.StochasticRegularity

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Canonical Product-Measure Realization and Non-Degenerate Stochastic Witness

Constructs the canonical infinite-horizon product probability space `ℕ → (Fin N × Bool)` for
Section 4 of Qin, Tang, and Peng (`arXiv:2510.24489v2`, L646–708) via `Measure.infinitePi` and
instantiates `StochAssumption4_1` on an explicit non-degenerate finite-sum inclusion.

## Main declarations

* `StochSampleSpace`, `stochProdMeasure`, `stochProdXi`, `stochProdDelta`: canonical infinite
  product space with i.i.d. sampling index `ξ_k` and Bernoulli(`p`) coin flip `δ_k`.
* `stochProdFiltration`, `stochProdHalfFiltration`: canonical filtrations `ℱ_k` and `ℱ_{k+1/2}`.
* `StochAssumption4_1.of_finiteSum`: general realization of `StochAssumption4_1` for finite sums.
* `exists_nondegenerate_stochAssumption4_1`: non-degenerate witness on `H = ℝ` with `S = 2 • Id`,
  `p = 1/2`, `N = 2`, set-valued `A = N_{[0,∞)}`, and nonzero `L_k, θ`.
-/

public section

namespace Papers.arxiv_2510_24489

open Bornology Filter Finset MeasureTheory ProbabilityTheory Set Topology
open MonotoneOperator VariationalAnalysis
open scoped ENNReal InnerProductSpace NNReal

section CanonicalProductSpace

/-- Product state type `ℕ → (Fin N × Bool)` for the infinite-horizon stochastic finite-sum
process, where coordinate `k` holds `(ξ_k, δ_k)`. -/
abbrev StochSampleSpace (N : ℕ) : Type := ℕ → Fin N × Bool

private noncomputable def bernoulliBool (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨p, hp0, hp1⟩

private instance instIsProbBernoulliBool (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernoulliBool p hp0 hp1) := by
  dsimp only [bernoulliBool]
  infer_instance

private noncomputable def prodStepMeasure {N : ℕ} (qPMF : PMF (Fin N)) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Measure (Fin N × Bool) :=
  qPMF.toMeasure.prod (bernoulliBool p hp0 hp1)

private instance instIsProbProdStepMeasure {N : ℕ} (qPMF : PMF (Fin N)) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (prodStepMeasure qPMF p hp0 hp1) := by
  dsimp only [prodStepMeasure]
  infer_instance

/-- Canonical infinite-product probability measure on `ℕ → (Fin N × Bool)` with i.i.d. index
distribution `qPMF` and i.i.d. Bernoulli(`p`) anchor flips. -/
noncomputable def stochProdMeasure {N : ℕ} (qPMF : PMF (Fin N)) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Measure (StochSampleSpace N) :=
  Measure.infinitePi (fun _ : ℕ ↦ prodStepMeasure qPMF p hp0 hp1)

/-- `stochProdMeasure` is a probability measure. -/
instance instIsProbStochProdMeasure {N : ℕ} (qPMF : PMF (Fin N)) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (stochProdMeasure qPMF p hp0 hp1) := by
  dsimp only [stochProdMeasure]
  infer_instance

/-- Coordinate index process `ξ_k(ω) = (ω k).1`. -/
def stochProdXi (N k : ℕ) (ω : StochSampleSpace N) : Fin N := (ω k).1

/-- Coordinate Bernoulli coin process `δ_k(ω) = (ω k).2`. -/
def stochProdDelta (N k : ℕ) (ω : StochSampleSpace N) : Bool := (ω k).2

@[instance_reducible]
private def stochStepMS (N k : ℕ) : MeasurableSpace (StochSampleSpace N) :=
  (inferInstance : MeasurableSpace (Fin N × Bool)).comap (fun ω ↦ ω k)

@[instance_reducible]
private def stochXiMS (N k : ℕ) : MeasurableSpace (StochSampleSpace N) :=
  (inferInstance : MeasurableSpace (Fin N)).comap (stochProdXi N k)

@[instance_reducible]
private def stochDeltaMS (N k : ℕ) : MeasurableSpace (StochSampleSpace N) :=
  (inferInstance : MeasurableSpace Bool).comap (stochProdDelta N k)

private lemma stochStepMS_eq_sup (N k : ℕ) :
    stochStepMS N k = stochXiMS N k ⊔ stochDeltaMS N k := by
  apply le_antisymm
  · rw [stochStepMS, MeasurableSpace.comap_le_iff_le_map]
    intro s hs
    change MeasurableSet[stochXiMS N k ⊔ stochDeltaMS N k] ((fun ω ↦ ω k) ⁻¹' s)
    rw [← @Set.biUnion_of_singleton _ s, Set.preimage_iUnion₂]
    refine MeasurableSet.biUnion (Set.to_countable s) fun x _ ↦ ?_
    have hpre : (fun ω : StochSampleSpace N ↦ ω k) ⁻¹' {x} =
        ((stochProdXi N k ⁻¹' {x.1}) ∩ (stochProdDelta N k ⁻¹' {x.2})) := by
      ext ω
      simp [stochProdXi, stochProdDelta, Prod.ext_iff]
    rw [hpre]
    exact MeasurableSet.inter
      ((le_sup_left : stochXiMS N k ≤ stochXiMS N k ⊔ stochDeltaMS N k) _
        ⟨{x.1}, measurableSet_singleton _, rfl⟩)
      ((le_sup_right : stochDeltaMS N k ≤ stochXiMS N k ⊔ stochDeltaMS N k) _
        ⟨{x.2}, measurableSet_singleton _, rfl⟩)
  · refine sup_le ?_ ?_
    · rw [stochXiMS, MeasurableSpace.comap_le_iff_le_map]
      intro s hs
      exact ⟨Prod.fst ⁻¹' s, measurable_fst hs, rfl⟩
    · rw [stochDeltaMS, MeasurableSpace.comap_le_iff_le_map]
      intro s hs
      exact ⟨Prod.snd ⁻¹' s, measurable_snd hs, rfl⟩

private lemma stochStepMS_le_pi (N k : ℕ) :
    stochStepMS N k ≤ (MeasurableSpace.pi : MeasurableSpace (StochSampleSpace N)) :=
  (measurable_pi_apply k).comap_le

private lemma stochXiMS_le_step (N k : ℕ) : stochXiMS N k ≤ stochStepMS N k :=
  (stochStepMS_eq_sup N k).symm ▸ le_sup_left

private lemma stochDeltaMS_le_step (N k : ℕ) : stochDeltaMS N k ≤ stochStepMS N k :=
  (stochStepMS_eq_sup N k).symm ▸ le_sup_right

/-- Pre-step filtration `ℱ_k = σ(ξ_0, δ_0, ..., ξ_{k-1}, δ_{k-1})` on `StochSampleSpace N`. -/
def stochProdFiltration (N : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (StochSampleSpace N)) where
  seq k := ⨆ j : Fin k, stochStepMS N j.1
  mono' k m hkm := by
    refine iSup_le fun j ↦ ?_
    exact le_iSup_of_le ⟨j.1, lt_of_lt_of_le j.2 hkm⟩ le_rfl
  le' k := iSup_le fun j ↦ stochStepMS_le_pi N j.1

/-- Mid-step filtration `ℱ_{k+1/2} = ℱ_k ⊔ σ(ξ_k)` on `StochSampleSpace N`. -/
def stochProdHalfFiltration (N : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (StochSampleSpace N)) where
  seq k := stochProdFiltration N k ⊔ stochXiMS N k
  mono' k m hkm := by
    rcases Nat.eq_or_lt_of_le hkm with rfl | hlt
    · exact le_rfl
    · refine sup_le ((stochProdFiltration N).mono hkm |>.trans le_sup_left) ?_
      refine le_sup_of_le_left ?_
      exact (stochXiMS_le_step N k).trans
        (le_iSup (fun j : Fin m ↦ stochStepMS N j.1) ⟨k, hlt⟩)
  le' k := sup_le ((stochProdFiltration N).le k)
    ((stochXiMS_le_step N k).trans (stochStepMS_le_pi N k))

private lemma stochProdFiltration_le_half (N k : ℕ) :
    stochProdFiltration N k ≤ stochProdHalfFiltration N k :=
  le_sup_left

private lemma stochProdHalfFiltration_le_succ (N k : ℕ) :
    stochProdHalfFiltration N k ≤ stochProdFiltration N (k + 1) := by
  refine sup_le ((stochProdFiltration N).mono (Nat.le_succ k)) ?_
  exact (stochXiMS_le_step N k).trans
    (le_iSup (fun j : Fin (k + 1) ↦ stochStepMS N j.1) ⟨k, Nat.lt_succ_self k⟩)

private lemma stochProd_iIndep_step {N : ℕ} (qPMF : PMF (Fin N)) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    iIndep (stochStepMS N) (stochProdMeasure qPMF p hp0 hp1) := by
  have hi := iIndepFun_infinitePi
    (P := fun _ : ℕ ↦ prodStepMeasure qPMF p hp0 hp1)
    (X := fun _ (x : Fin N × Bool) ↦ x) (fun _ ↦ measurable_id)
  exact (iIndepFun_iff_iIndep _ _ _).mp hi

private lemma stochProd_indep_step_filtration {N : ℕ} (qPMF : PMF (Fin N)) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    Indep (stochStepMS N k) (stochProdFiltration N k) (stochProdMeasure qPMF p hp0 hp1) := by
  have hi := stochProd_iIndep_step qPMF p hp0 hp1
  have hdisj : Disjoint ({k} : Set ℕ) {j : ℕ | j < k} := by
    rw [Set.disjoint_singleton_left]
    exact lt_irrefl k
  have hind := indep_iSup_of_disjoint (stochStepMS_le_pi N) hi hdisj
  have hleft : (⨆ i ∈ ({k} : Set ℕ), stochStepMS N i) = stochStepMS N k := by
    simp
  have hright : (⨆ i ∈ ({j : ℕ | j < k} : Set ℕ), stochStepMS N i) = stochProdFiltration N k := by
    apply le_antisymm
    · refine iSup₂_le fun i hi ↦ ?_
      exact le_iSup (fun j : Fin k ↦ stochStepMS N j.1) ⟨i, hi⟩
    · refine iSup_le fun j ↦ ?_
      exact le_iSup₂ (f := fun i (_ : i ∈ {j : ℕ | j < k}) ↦ stochStepMS N i) j.1 j.2
  rwa [hleft, hright] at hind

private lemma stochProd_indep_xi_filtration {N : ℕ} (qPMF : PMF (Fin N)) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    Indep (stochXiMS N k) (stochProdFiltration N k) (stochProdMeasure qPMF p hp0 hp1) :=
  indep_of_indep_of_le_left (stochProd_indep_step_filtration qPMF p hp0 hp1 k)
    (stochXiMS_le_step N k)

private lemma stochProd_indep_delta_xi {N : ℕ} (qPMF : PMF (Fin N)) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    Indep (stochDeltaMS N k) (stochXiMS N k) (stochProdMeasure qPMF p hp0 hp1) := by
  set P := stochProdMeasure qPMF p hp0 hp1
  have hmp : (P.map (fun ω ↦ ω k)) = prodStepMeasure qPMF p hp0 hp1 :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ prodStepMeasure qPMF p hp0 hp1) k
  have hcoord : IndepFun (fun ω : StochSampleSpace N ↦ (ω k).2)
      (fun ω : StochSampleSpace N ↦ (ω k).1) P := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    have hpre₁ : (fun ω : StochSampleSpace N ↦ (ω k).2) ⁻¹' s =
        (fun ω ↦ ω k) ⁻¹' (Set.univ ×ˢ s) := by ext ω; simp
    have hpre₂ : (fun ω : StochSampleSpace N ↦ (ω k).1) ⁻¹' t =
        (fun ω ↦ ω k) ⁻¹' (t ×ˢ Set.univ) := by ext ω; simp
    have hint : ((fun ω : StochSampleSpace N ↦ ω k) ⁻¹' (Set.univ ×ˢ s)) ∩
        ((fun ω ↦ ω k) ⁻¹' (t ×ˢ Set.univ)) = (fun ω ↦ ω k) ⁻¹' (t ×ˢ s) := by
      ext ω; simp [and_comm]
    rw [hpre₁, hpre₂, hint, ← Measure.map_apply (measurable_pi_apply k) (ht.prod hs),
      ← Measure.map_apply (measurable_pi_apply k) (MeasurableSet.univ.prod hs),
      ← Measure.map_apply (measurable_pi_apply k) (ht.prod MeasurableSet.univ), hmp,
      prodStepMeasure, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
    simp only [measure_univ, one_mul, mul_comm]
  exact (IndepFun_iff_Indep _ _ P).mp hcoord

private lemma stochProd_indep_delta_halfFiltration {N : ℕ} (qPMF : PMF (Fin N)) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    Indep (stochDeltaMS N k) (stochProdHalfFiltration N k) (stochProdMeasure qPMF p hp0 hp1) := by
  set P := stochProdMeasure qPMF p hp0 hp1
  have hstep_ind := stochProd_indep_step_filtration qPMF p hp0 hp1 k
  have hdx := stochProd_indep_delta_xi qPMF p hp0 hp1 k
  have hpi : IsPiSystem {t : Set (StochSampleSpace N) |
      ∃ s₁ s₂, MeasurableSet[stochXiMS N k] s₁ ∧
        MeasurableSet[stochProdFiltration N k] s₂ ∧ t = s₁ ∩ s₂} := by
    rintro _ ⟨a₁, a₂, ha₁, ha₂, rfl⟩ _ ⟨b₁, b₂, hb₁, hb₂, rfl⟩ _
    refine ⟨a₁ ∩ b₁, a₂ ∩ b₂, ha₁.inter hb₁, ha₂.inter hb₂, ?_⟩
    ext ω; simp only [Set.mem_inter_iff]; tauto
  have hgen : (stochProdHalfFiltration N k) = MeasurableSpace.generateFrom
      {t : Set (StochSampleSpace N) | ∃ s₁ s₂, MeasurableSet[stochXiMS N k] s₁ ∧
        MeasurableSet[stochProdFiltration N k] s₂ ∧ t = s₁ ∩ s₂} := by
    apply le_antisymm
    · refine sup_le ?_ ?_
      · intro s hs
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨Set.univ, s, MeasurableSet.univ, hs, (Set.univ_inter s).symm⟩
      · intro s hs
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨s, Set.univ, hs, MeasurableSet.univ, (Set.inter_univ s).symm⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨s₁, s₂, hs₁, hs₂, rfl⟩
      exact MeasurableSet.inter
        ((le_sup_right : stochXiMS N k ≤ stochProdHalfFiltration N k) s₁ hs₁)
        ((le_sup_left : stochProdFiltration N k ≤ stochProdHalfFiltration N k) s₂ hs₂)
  refine IndepSets.indep (m1 := stochDeltaMS N k) (m2 := stochProdHalfFiltration N k)
    ((stochDeltaMS_le_step N k).trans (stochStepMS_le_pi N k))
    ((stochProdHalfFiltration N).le k)
    (@MeasurableSpace.isPiSystem_measurableSet (StochSampleSpace N) (stochDeltaMS N k)) hpi
    (@MeasurableSpace.generateFrom_measurableSet (StochSampleSpace N) (stochDeltaMS N k)).symm
    hgen (IndepSets_iff _ _ _ |>.mpr ?_)
  rintro t₀ _ ht₀ ⟨s₁, s₂, hs₁, hs₂, rfl⟩
  have h01_step : MeasurableSet[stochStepMS N k] (t₀ ∩ s₁) :=
    MeasurableSet.inter ((stochDeltaMS_le_step N k) _ ht₀) ((stochXiMS_le_step N k) _ hs₁)
  have h0_dx : P (t₀ ∩ s₁) = P t₀ * P s₁ :=
    (Indep_iff _ _ P |>.mp hdx) t₀ s₁ ht₀ hs₁
  have h01_filt : P ((t₀ ∩ s₁) ∩ s₂) = P (t₀ ∩ s₁) * P s₂ :=
    (Indep_iff _ _ P |>.mp hstep_ind) (t₀ ∩ s₁) s₂ h01_step hs₂
  have h1_filt : P (s₁ ∩ s₂) = P s₁ * P s₂ :=
    (Indep_iff _ _ P |>.mp hstep_ind) s₁ s₂ ((stochXiMS_le_step N k) _ hs₁) hs₂
  rw [← Set.inter_assoc, h01_filt, h0_dx, h1_filt, mul_assoc]

private lemma stochProd_map_xi {N : ℕ} (qPMF : PMF (Fin N)) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    (stochProdMeasure qPMF p hp0 hp1).map (stochProdXi N k) = qPMF.toMeasure := by
  have hmp : (stochProdMeasure qPMF p hp0 hp1).map (fun ω ↦ ω k) =
      prodStepMeasure qPMF p hp0 hp1 :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ prodStepMeasure qPMF p hp0 hp1) k
  have hcomp : stochProdXi N k = Prod.fst ∘ (fun ω : StochSampleSpace N ↦ ω k) := rfl
  rw [hcomp, ← Measure.map_map measurable_fst (measurable_pi_apply k), hmp, prodStepMeasure,
    Measure.map_fst_prod]
  simp only [measure_univ, one_smul]

private lemma stochProd_map_delta {N : ℕ} (qPMF : PMF (Fin N)) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    (stochProdMeasure qPMF p hp0 hp1).map (stochProdDelta N k) = bernoulliBool p hp0 hp1 := by
  have hmp : (stochProdMeasure qPMF p hp0 hp1).map (fun ω ↦ ω k) =
      prodStepMeasure qPMF p hp0 hp1 :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ prodStepMeasure qPMF p hp0 hp1) k
  have hcomp : stochProdDelta N k = Prod.snd ∘ (fun ω : StochSampleSpace N ↦ ω k) := rfl
  rw [hcomp, ← Measure.map_map measurable_snd (measurable_pi_apply k), hmp, prodStepMeasure,
    Measure.map_snd_prod]
  simp only [measure_univ, one_smul]

private lemma integrable_metricNorm_sq_prod {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) {Y : Ω → H} (hY : MemLp Y 2 P) :
    Integrable (fun ω ↦ metricNorm T (Y ω) ^ 2) P := by
  have hnorm_sq : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hY.aestronglyMeasurable).mp hY
  have hsm : AEStronglyMeasurable (fun ω ↦ metricNorm T (Y ω) ^ 2) P :=
    ((continuous_pow 2).comp (continuous_metricNorm T)).comp_aestronglyMeasurable
      hY.aestronglyMeasurable
  refine (hnorm_sq.const_mul ‖T‖).mono' hsm (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), metricNorm_def]
  have hle_max : ⟪Y ω, T (Y ω)⟫_ℝ ≤ ‖T‖ * ‖Y ω‖ ^ 2 := by
    calc
      ⟪Y ω, T (Y ω)⟫_ℝ ≤ ‖Y ω‖ * ‖T (Y ω)‖ := real_inner_le_norm _ _
      _ ≤ ‖Y ω‖ * (‖T‖ * ‖Y ω‖) := mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
      _ = ‖T‖ * ‖Y ω‖ ^ 2 := by ring
  calc
    Real.sqrt ⟪Y ω, T (Y ω)⟫_ℝ ^ 2 ≤ max 0 ⟪Y ω, T (Y ω)⟫_ℝ := by
      rcases le_total 0 ⟪Y ω, T (Y ω)⟫_ℝ with h0 | h0
      · rw [Real.sq_sqrt h0, max_eq_right h0]
      · rw [Real.sqrt_eq_zero_of_nonpos h0, sq, mul_zero, max_eq_left h0]
    _ ≤ ‖T‖ * ‖Y ω‖ ^ 2 := max_le (mul_nonneg (norm_nonneg T) (sq_nonneg _)) hle_max

private lemma memLp_two_of_lipschitzWith_comp_prod {α E F : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedAddCommGroup F]
    {K : ℝ≥0} {g : E → F} (hg : LipschitzWith K g) {f : α → E} (hf : MemLp f 2 μ) :
    MemLp (fun a ↦ g (f a)) 2 μ := by
  have h0 : MemLp (fun _ : α ↦ g 0) 2 μ := memLp_const (g 0)
  have hg0 : LipschitzWith K (fun x ↦ g x - g 0) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa only [dist_eq_norm, sub_sub_sub_cancel_right] using hg.norm_sub_le x y
  have hcomp : MemLp (fun a ↦ g (f a) - g 0) 2 μ := hg0.comp_memLp (sub_self _) hf
  have heq : (fun a ↦ g (f a) - g 0) + (fun _ : α ↦ g 0) = fun a ↦ g (f a) := by
    ext a; exact sub_add_cancel (g (f a)) (g 0)
  exact heq ▸ hcomp.add h0

/-- Canonical infinite-product probability space realization of `StochAssumption4_1` for any
finite-sum inclusion `0 ∈ A + ∑_{i : Fin N} B_i + C` with positive sampling weights `q_i > 0`,
`∑ i, q_i = 1`, oracle Lipschitz constant `θ > 0`, and Bernoulli probability `p ∈ (0, 1]`. -/
theorem StochAssumption4_1.of_finiteSum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    {S : H →L[ℝ] H} {A : H → Set H} {N : ℕ}
    {B_i : Fin N → H → H} {C : H → H} {q : Fin N → ℝ} {M : ℕ → H → H} {LSeq : ℕ → ℝ}
    {θ β γ p : ℝ} (hS : IsStronglyPositiveSelfAdjoint S) (hA : IsMaximalMonotone A)
    (hB_mono : ∀ i : Fin N, IsMonotoneOperator (B_i i))
    (hB_lip_i : ∃ L_i : Fin N → ℝ, ∀ i : Fin N, IsMetricLipschitz S (L_i i) (B_i i))
    (hq_pos : ∀ i : Fin N, 0 < q i) (hq_sum : ∑ i : Fin N, q i = 1)
    (hθ_pos : 0 < θ)
    (hθ_bd : ∀ u v : H,
      ∑ i : Fin N, q i * metricNorm (metricInv S)
        (discreteSamplingOracle q B_i i u - discreteSamplingOracle q B_i i v) ^ 2 ≤
        θ ^ 2 * metricNorm S (u - v) ^ 2)
    (hC : IsMetricCocoercive S β C)
    (hSol : (zeroSet (finiteSumThreeOp A B_i C)).Nonempty)
    (hLipK : ∀ k : ℕ, IsMetricLipschitz S (LSeq k) (fun x ↦ γ • M k x - S x))
    (hL_nn : ∀ k : ℕ, 0 ≤ LSeq k) (hL_lt : ∀ k : ℕ, LSeq k < 1)
    (hγ : 0 < γ) (hp_pos : 0 < p) (hp_le : p ≤ 1) :
    let qPMF : PMF (Fin N) :=
      PMF.ofFintype (fun i ↦ ENNReal.ofReal (q i)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ (hq_pos i).le), hq_sum, ENNReal.ofReal_one])
    StochAssumption4_1 (stochProdMeasure qPMF p hp_pos.le hp_le)
      (stochProdFiltration N) (stochProdHalfFiltration N)
      S A (fun x ↦ ∑ i : Fin N, B_i i x) C (discreteSamplingOracle q B_i) M LSeq θ β γ p
      (stochProdXi N) (stochProdDelta N) := by
  classical
  dsimp only
  set qPMF : PMF (Fin N) :=
    PMF.ofFintype (fun i ↦ ENNReal.ofReal (q i)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ (hq_pos i).le), hq_sum, ENNReal.ofReal_one])
  set P := stochProdMeasure qPMF p hp_pos.le hp_le
  set ℱ := stochProdFiltration N
  set ℱ_half := stochProdHalfFiltration N
  set B : H → H := fun x ↦ ∑ i : Fin N, B_i i x
  set B_ξ := discreteSamplingOracle q B_i
  obtain ⟨L_i, hL_i⟩ := hB_lip_i
  have hBξ_cont : ∀ i : Fin N, Continuous (B_ξ i) := fun i ↦ by
    have hLip_i : IsMetricLipschitz S ((q i)⁻¹ * L_i i) (B_ξ i) :=
      isMetricLipschitz_iff.mpr ⟨mul_nonneg (inv_pos.mpr (hq_pos i)).le (hL_i i).nonneg,
        fun u v ↦ by
          dsimp only [B_ξ]
          rw [discreteSamplingOracle_apply, discreteSamplingOracle_apply, ← smul_sub,
            metricNorm_smul, abs_of_pos (inv_pos.mpr (hq_pos i)), mul_assoc]
          exact mul_le_mul_of_nonneg_left ((hL_i i).bound u v) (inv_pos.mpr (hq_pos i)).le⟩
    exact (hLip_i.exists_lipschitzWith hS).choose_spec.continuous
  have hxi_m_step : ∀ k : ℕ, Measurable[stochXiMS N k] (stochProdXi N k) := fun _ ↦
    measurable_iff_comap_le.mpr le_rfl
  have hxi_m_pi : ∀ k : ℕ, Measurable (stochProdXi N k) := fun k ↦
    measurable_fst.comp (measurable_pi_apply k)
  have hδ_m_pi : ∀ k : ℕ, Measurable (stochProdDelta N k) := fun k ↦
    measurable_snd.comp (measurable_pi_apply k)
  have hBξ_sm : ∀ (k : ℕ) (x : H),
      StronglyMeasurable[ℱ_half k] (fun ω ↦ B_ξ (stochProdXi N k ω) x) := fun k x ↦ by
    have hm : Measurable[ℱ_half k] (stochProdXi N k) :=
      (hxi_m_step k).mono le_sup_right le_rfl
    exact (continuous_of_discreteTopology (f := fun i : Fin N ↦ B_ξ i x)).comp_stronglyMeasurable
      hm.stronglyMeasurable
  have hδ_m : ∀ k : ℕ, Measurable[ℱ (k + 1)] (stochProdDelta N k) := fun k ↦
    (measurable_iff_comap_le.mpr le_rfl).mono
      ((stochDeltaMS_le_step N k).trans
        (le_iSup (fun j : Fin (k + 1) ↦ stochStepMS N j.1) ⟨k, Nat.lt_succ_self k⟩)) le_rfl
  have hLip_Bξ : ∀ i : Fin N, ∃ Ki : ℝ≥0, LipschitzWith Ki (B_ξ i) := fun i ↦
    (isMetricLipschitz_iff.mpr ⟨mul_nonneg (inv_pos.mpr (hq_pos i)).le (hL_i i).nonneg,
      fun u v ↦ by
        dsimp only [B_ξ]
        rw [discreteSamplingOracle_apply, discreteSamplingOracle_apply, ← smul_sub,
          metricNorm_smul, abs_of_pos (inv_pos.mpr (hq_pos i)), mul_assoc]
        exact mul_le_mul_of_nonneg_left ((hL_i i).bound u v)
          (inv_pos.mpr (hq_pos i)).le⟩).exists_lipschitzWith hS
  have horacle_L2 : ∀ (k : ℕ) {Y : StochSampleSpace N → H},
      StronglyMeasurable[ℱ k] Y → MemLp Y 2 P →
      MemLp (fun ω ↦ B_ξ (stochProdXi N k ω) (Y ω)) 2 P := fun k Y hY_m hY_L2 ↦ by
    have hLip_oracle : ∃ K : ℝ≥0, ∀ i : Fin N, LipschitzWith K (B_ξ i) := by
      choose Ki hKi using hLip_Bξ
      set Kmax : ℝ≥0 := Finset.univ.sup Ki
      have hKmax : ∀ i : Fin N, Ki i ≤ Kmax := fun i ↦ Finset.le_sup (Finset.mem_univ i)
      exact ⟨Kmax, fun i ↦ (hKi i).weaken (hKmax i)⟩
    obtain ⟨K, hK⟩ := hLip_oracle
    have hsm : AEStronglyMeasurable (fun ω ↦ B_ξ (stochProdXi N k ω) (Y ω)) P := by
      have hsm_half : StronglyMeasurable[ℱ_half k]
          (fun ω ↦ B_ξ (stochProdXi N k ω) (Y ω)) := by
        refine @StronglyMeasurable.induction' (StochSampleSpace N) H (ℱ k) _ _
          (fun f _ ↦ StronglyMeasurable[ℱ_half k] (fun ω ↦ B_ξ (stochProdXi N k ω) (f ω)))
          (fun c ↦ hBξ_sm k c) (fun f₁ f₂ s _ _ hs h₁ h₂ ↦ ?_)
          (fun fn g _ _ hih hlim ↦ ?_) Y hY_m
        · have hs' : MeasurableSet[ℱ_half k] s := stochProdFiltration_le_half N k s hs
          have hpc : (fun ω ↦ B_ξ (stochProdXi N k ω) (s.piecewise f₁ f₂ ω)) =
              s.piecewise (fun ω ↦ B_ξ (stochProdXi N k ω) (f₁ ω))
                (fun ω ↦ B_ξ (stochProdXi N k ω) (f₂ ω)) := by
            ext ω; by_cases hω : ω ∈ s <;> simp [Set.piecewise, hω]
          rw [hpc]
          exact StronglyMeasurable.piecewise (m := ℱ_half k) hs' h₁ h₂
        · have hlim' : Tendsto (fun n ω ↦ B_ξ (stochProdXi N k ω) (fn n ω)) atTop
              (𝓝 fun ω ↦ B_ξ (stochProdXi N k ω) (g ω)) := by
            rw [tendsto_pi_nhds]; intro ω
            exact (hBξ_cont _).continuousAt.tendsto.comp (hlim ω)
          exact @stronglyMeasurable_of_tendsto (StochSampleSpace N) H ℕ (ℱ_half k) _ _
            (atTop : Filter ℕ) _ _ _ _ hih hlim'
      exact (hsm_half.mono (ℱ_half.le k)).aestronglyMeasurable
    have hsum0 : MemLp (fun _ : StochSampleSpace N ↦ ∑ i : Fin N, ‖B_ξ i 0‖) 2 P := memLp_const _
    have hbd_L2 : MemLp (fun ω ↦ (K : ℝ) * ‖Y ω‖ + ∑ i : Fin N, ‖B_ξ i 0‖) 2 P :=
      (hY_L2.norm.const_mul (K : ℝ)).add hsum0
    refine hbd_L2.mono' hsm (ae_of_all P fun ω ↦ ?_)
    have h1 := norm_sub_le (B_ξ (stochProdXi N k ω) (Y ω)) (B_ξ (stochProdXi N k ω) 0)
    have h2 := (hK (stochProdXi N k ω)).norm_sub_le (Y ω) 0
    have h3 : ‖B_ξ (stochProdXi N k ω) 0‖ ≤ ∑ i : Fin N, ‖B_ξ i 0‖ :=
      Finset.single_le_sum (f := fun i : Fin N ↦ ‖B_ξ i 0‖)
        (fun i _ ↦ norm_nonneg (B_ξ i 0)) (Finset.mem_univ (stochProdXi N k ω))
    have h4 : ‖B_ξ (stochProdXi N k ω) (Y ω)‖ ≤ (K : ℝ) * ‖Y ω‖ + ∑ i : Fin N, ‖B_ξ i 0‖ := by
      have htri : ‖B_ξ (stochProdXi N k ω) (Y ω)‖ ≤
          ‖B_ξ (stochProdXi N k ω) (Y ω) - B_ξ (stochProdXi N k ω) 0‖ +
            ‖B_ξ (stochProdXi N k ω) 0‖ := by
        simpa [sub_add_cancel] using
          norm_add_le (B_ξ (stochProdXi N k ω) (Y ω) - B_ξ (stochProdXi N k ω) 0)
            (B_ξ (stochProdXi N k ω) 0)
      simp only [sub_zero] at h2
      linarith [htri, h2, h3]
    exact h4
  have hxi_ind_cond : ∀ (k : ℕ) (i : Fin N) {g : StochSampleSpace N → ℝ},
      StronglyMeasurable[ℱ k] g → Integrable g P →
      P[fun ω ↦ (stochProdXi N k ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ)) ω * g ω | ℱ k] =ᵐ[P]
        fun ω ↦ q i * g ω := fun k i g hg_m hg_int ↦ by
    have hset_xi : MeasurableSet[stochXiMS N k] (stochProdXi N k ⁻¹' {i}) :=
      ⟨{i}, measurableSet_singleton i, rfl⟩
    have hset : MeasurableSet (stochProdXi N k ⁻¹' {i}) :=
      (hxi_m_pi k) (measurableSet_singleton i)
    have hind_sm : StronglyMeasurable[stochXiMS N k]
        (fun ω ↦ (stochProdXi N k ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ)) ω) :=
      stronglyMeasurable_const.indicator hset_xi
    have hprod_int : Integrable
        (fun ω ↦ (stochProdXi N k ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ)) ω * g ω) P := by
      refine hg_int.norm.mono' ?_ (ae_of_all P fun ω ↦ ?_)
      · exact ((hind_sm.mono ((stochXiMS_le_step N k).trans (stochStepMS_le_pi N k))).mul
          (hg_m.mono (ℱ.le k))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, Set.indicator_apply]
        split_ifs
        · simp
        · simp
    have hpull := condExp_mul_of_stronglyMeasurable_right hg_m hprod_int
      ((integrable_const (1 : ℝ)).indicator hset)
    have hindep := condExp_indep_eq ((stochXiMS_le_step N k).trans (stochStepMS_le_pi N k))
      (ℱ.le k) hind_sm (stochProd_indep_xi_filtration qPMF p hp_pos.le hp_le k)
    have hint_val : ∫ ω : StochSampleSpace N,
        (stochProdXi N k ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ)) ω ∂P = q i := by
      rw [integral_indicator hset, setIntegral_const, smul_eq_mul, mul_one,
        measureReal_def, ← Measure.map_apply (hxi_m_pi k) (measurableSet_singleton i),
        stochProd_map_xi, PMF.toMeasure_apply_singleton qPMF i (measurableSet_singleton i)]
      simp [qPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hq_pos i).le]
    filter_upwards [hpull, hindep] with ω hp hi_eq
    have hp' : P[fun ω' ↦ (stochProdXi N k ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ)) ω' * g ω' |
        ℱ k] ω = (P[(stochProdXi N k ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ)) | ℱ k] * g) ω := hp
    rw [hp']
    dsimp only [Pi.mul_apply]
    rw [hi_eq, hint_val]
  have hcond_inner : ∀ (k : ℕ) {Y Z : StochSampleSpace N → H},
      StronglyMeasurable[ℱ k] Y → StronglyMeasurable[ℱ k] Z → MemLp Y 2 P → MemLp Z 2 P →
      P[fun ω ↦ ⟪B_ξ (stochProdXi N k ω) (Y ω), Z ω⟫_ℝ | ℱ k] =ᵐ[P]
        fun ω ↦ ⟪B (Y ω), Z ω⟫_ℝ := fun k Y Z hY_m hZ_m hY_L2 hZ_L2 ↦ by
    have hsum_eq : (fun ω ↦ ⟪B_ξ (stochProdXi N k ω) (Y ω), Z ω⟫_ℝ) =
        ∑ i : Fin N, (fun ω ↦ (stochProdXi N k ⁻¹' {i}).indicator
          (fun _ ↦ (1 : ℝ)) ω * ⟪B_ξ i (Y ω), Z ω⟫_ℝ) := by
      ext ω
      simp only [Finset.sum_apply, Set.indicator_apply, Set.mem_preimage,
        Set.mem_singleton_iff, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq Finset.univ (stochProdXi N k ω)]
      simp
    have hterm : ∀ i : Fin N,
        P[fun ω ↦ (stochProdXi N k ⁻¹' {i}).indicator
            (fun _ ↦ (1 : ℝ)) ω * ⟪B_ξ i (Y ω), Z ω⟫_ℝ | ℱ k] =ᵐ[P]
          fun ω ↦ q i * ⟪B_ξ i (Y ω), Z ω⟫_ℝ := fun i ↦ by
      have hind_pi : StronglyMeasurable[ℱ k] (fun ω ↦ ⟪B_ξ i (Y ω), Z ω⟫_ℝ) :=
        @StronglyMeasurable.inner (StochSampleSpace N) ℝ H _ _ _ (ℱ k) _ _
          ((hBξ_cont i).comp_stronglyMeasurable hY_m) hZ_m
      have hBiY_L2 : MemLp (fun ω ↦ B_ξ i (Y ω)) 2 P := by
        obtain ⟨Ki, hKi⟩ := hLip_Bξ i
        exact memLp_two_of_lipschitzWith_comp_prod hKi hY_L2
      have hXZ_int : Integrable (fun ω ↦ ⟪B_ξ i (Y ω), Z ω⟫_ℝ) P :=
        hBiY_L2.integrable_inner hZ_L2
      exact hxi_ind_cond k i hind_pi hXZ_int
    have hsum_int : ∀ i ∈ Finset.univ, Integrable (fun ω ↦
        (stochProdXi N k ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ)) ω *
          ⟪B_ξ i (Y ω), Z ω⟫_ℝ) P := fun i _ ↦ by
      have hset : MeasurableSet (stochProdXi N k ⁻¹' {i}) :=
        (hxi_m_pi k) (measurableSet_singleton i)
      have hind_pi : StronglyMeasurable[ℱ k] (fun ω ↦ ⟪B_ξ i (Y ω), Z ω⟫_ℝ) :=
        @StronglyMeasurable.inner (StochSampleSpace N) ℝ H _ _ _ (ℱ k) _ _
          ((hBξ_cont i).comp_stronglyMeasurable hY_m) hZ_m
      have hBiY_L2 : MemLp (fun ω ↦ B_ξ i (Y ω)) 2 P := by
        obtain ⟨Ki, hKi⟩ := hLip_Bξ i
        exact memLp_two_of_lipschitzWith_comp_prod hKi hY_L2
      have hXZ_int : Integrable (fun ω ↦ ⟪B_ξ i (Y ω), Z ω⟫_ℝ) P :=
        hBiY_L2.integrable_inner hZ_L2
      refine hXZ_int.norm.mono' ?_ (ae_of_all P fun ω ↦ ?_)
      · exact ((aestronglyMeasurable_const.indicator hset).mul
          (hind_pi.mono (ℱ.le k)).aestronglyMeasurable)
      · rw [Real.norm_eq_abs, abs_mul, Set.indicator_apply]
        split_ifs
        · simp
        · simp
    have hcond_sum := condExp_finsetSum hsum_int (ℱ k)
    have hterm_all : ∀ᵐ ω ∂P, ∀ i : Fin N,
        P[fun ω' ↦ (stochProdXi N k ⁻¹' {i}).indicator
            (fun _ ↦ (1 : ℝ)) ω' * ⟪B_ξ i (Y ω'), Z ω'⟫_ℝ | ℱ k] ω =
          q i * ⟪B_ξ i (Y ω), Z ω⟫_ℝ := ae_all_iff.mpr hterm
    filter_upwards [hcond_sum, hterm_all] with ω hcs ht
    rw [hsum_eq, hcs]
    simp only [Finset.sum_apply, ht]
    dsimp only [B]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← real_inner_smul_left]
    dsimp only [B_ξ]
    rw [discreteSamplingOracle_apply, smul_smul, mul_inv_cancel₀ (hq_pos i).ne', one_smul]
  have hcond_sq : ∀ (k : ℕ) {Y W : StochSampleSpace N → H},
      StronglyMeasurable[ℱ k] Y → StronglyMeasurable[ℱ k] W → MemLp Y 2 P → MemLp W 2 P →
      P[fun ω ↦ metricNorm (metricInv S) (B_ξ (stochProdXi N k ω) (Y ω) -
          B_ξ (stochProdXi N k ω) (W ω)) ^ 2 | ℱ k] ≤ᵐ[P]
        fun ω ↦ θ ^ 2 * metricNorm S (Y ω - W ω) ^ 2 := fun k Y W hY_m hW_m hY_L2 hW_L2 ↦ by
    have hsum_eq : (fun ω ↦ metricNorm (metricInv S)
          (B_ξ (stochProdXi N k ω) (Y ω) - B_ξ (stochProdXi N k ω) (W ω)) ^ 2) =
        ∑ i : Fin N, (fun ω ↦
          (stochProdXi N k ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ)) ω *
            metricNorm (metricInv S) (B_ξ i (Y ω) - B_ξ i (W ω)) ^ 2) := by
      ext ω
      simp only [Finset.sum_apply, Set.indicator_apply, Set.mem_preimage,
        Set.mem_singleton_iff, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq Finset.univ (stochProdXi N k ω)]
      simp
    have hL2_i : ∀ i : Fin N,
        MemLp (fun ω ↦ B_ξ i (Y ω) - B_ξ i (W ω)) 2 P := fun i ↦ by
      obtain ⟨Ki, hKi⟩ := hLip_Bξ i
      exact (memLp_two_of_lipschitzWith_comp_prod hKi hY_L2).sub
        (memLp_two_of_lipschitzWith_comp_prod hKi hW_L2)
    have hsum_int : ∀ i ∈ Finset.univ, Integrable (fun ω ↦
        (stochProdXi N k ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ)) ω *
          metricNorm (metricInv S) (B_ξ i (Y ω) - B_ξ i (W ω)) ^ 2) P := fun i _ ↦ by
      have hset : MeasurableSet (stochProdXi N k ⁻¹' {i}) :=
        (hxi_m_pi k) (measurableSet_singleton i)
      have hind_pi : StronglyMeasurable[ℱ k]
          (fun ω ↦ metricNorm (metricInv S) (B_ξ i (Y ω) - B_ξ i (W ω)) ^ 2) :=
        ((continuous_pow 2).comp (continuous_metricNorm (metricInv S))).comp_stronglyMeasurable
          (((hBξ_cont i).comp_stronglyMeasurable hY_m).sub
            ((hBξ_cont i).comp_stronglyMeasurable hW_m))
      refine (integrable_metricNorm_sq_prod (metricInv S) (hL2_i i)).norm.mono' ?_
        (ae_of_all P fun ω ↦ ?_)
      · exact ((aestronglyMeasurable_const.indicator hset).mul
          (hind_pi.mono (ℱ.le k)).aestronglyMeasurable)
      · rw [Real.norm_eq_abs, abs_mul, Set.indicator_apply]
        split_ifs
        · simp [Real.norm_eq_abs]
        · rw [abs_zero, zero_mul]
          exact norm_nonneg _
    have hterm : ∀ i : Fin N,
        P[fun ω ↦ (stochProdXi N k ⁻¹' {i}).indicator
            (fun _ ↦ (1 : ℝ)) ω *
            metricNorm (metricInv S) (B_ξ i (Y ω) - B_ξ i (W ω)) ^ 2 | ℱ k] =ᵐ[P]
          fun ω ↦ q i * metricNorm (metricInv S) (B_ξ i (Y ω) - B_ξ i (W ω)) ^ 2 := fun i ↦ by
      have hind_pi : StronglyMeasurable[ℱ k]
          (fun ω ↦ metricNorm (metricInv S) (B_ξ i (Y ω) - B_ξ i (W ω)) ^ 2) :=
        ((continuous_pow 2).comp (continuous_metricNorm (metricInv S))).comp_stronglyMeasurable
          (((hBξ_cont i).comp_stronglyMeasurable hY_m).sub
            ((hBξ_cont i).comp_stronglyMeasurable hW_m))
      exact hxi_ind_cond k i hind_pi (integrable_metricNorm_sq_prod (metricInv S) (hL2_i i))
    have hcond_sum := condExp_finsetSum hsum_int (ℱ k)
    have hterm_all := ae_all_iff.mpr hterm
    filter_upwards [hcond_sum, hterm_all] with ω hcs ht
    change P[fun ω' ↦ metricNorm (metricInv S)
        (B_ξ (stochProdXi N k ω') (Y ω') - B_ξ (stochProdXi N k ω') (W ω')) ^ 2 | ℱ k] ω ≤ _
    rw [hsum_eq, hcs]
    simp only [Finset.sum_apply, ht]
    exact hθ_bd (Y ω) (W ω)
  have hbern : ∀ (k : ℕ) {f g : StochSampleSpace N → ℝ},
      StronglyMeasurable[ℱ_half k] f → StronglyMeasurable[ℱ_half k] g →
      Integrable f P → Integrable g P →
      P[fun ω ↦ if stochProdDelta N k ω then f ω else g ω | ℱ_half k] =ᵐ[P]
        fun ω ↦ p * f ω + (1 - p) * g ω := fun k f g hf_m hg_m hf_int hg_int ↦ by
    have hsplit : (fun ω ↦ if stochProdDelta N k ω then f ω else g ω) =
        (fun ω ↦ ((stochProdDelta N k ⁻¹' {true}).indicator (fun _ ↦ (1 : ℝ)) ω * f ω) +
          ((stochProdDelta N k ⁻¹' {false}).indicator (fun _ ↦ (1 : ℝ)) ω * g ω)) := by
      ext ω; cases hδ : stochProdDelta N k ω <;> simp [Set.indicator, hδ]
    have hsm_true : StronglyMeasurable[stochDeltaMS N k]
        (fun ω : StochSampleSpace N ↦
          (stochProdDelta N k ⁻¹' {true}).indicator (fun _ ↦ (1 : ℝ)) ω) :=
      stronglyMeasurable_const.indicator ⟨{true}, measurableSet_singleton true, rfl⟩
    have hsm_false : StronglyMeasurable[stochDeltaMS N k]
        (fun ω : StochSampleSpace N ↦
          (stochProdDelta N k ⁻¹' {false}).indicator (fun _ ↦ (1 : ℝ)) ω) :=
      stronglyMeasurable_const.indicator ⟨{false}, measurableSet_singleton false, rfl⟩
    have hset_true : MeasurableSet (stochProdDelta N k ⁻¹' {true}) :=
      (hδ_m_pi k) (measurableSet_singleton true)
    have hset_false : MeasurableSet (stochProdDelta N k ⁻¹' {false}) :=
      (hδ_m_pi k) (measurableSet_singleton false)
    have hint₁ : Integrable (fun ω ↦
        (stochProdDelta N k ⁻¹' {true}).indicator (fun _ ↦ (1 : ℝ)) ω * f ω) P := by
      refine hf_int.norm.mono' ?_ (ae_of_all P fun ω ↦ ?_)
      · exact ((hsm_true.mono ((stochDeltaMS_le_step N k).trans (stochStepMS_le_pi N k))).mul
          (hf_m.mono (ℱ_half.le k))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, Set.indicator_apply]
        split_ifs <;> simp
    have hint₂ : Integrable (fun ω ↦
        (stochProdDelta N k ⁻¹' {false}).indicator (fun _ ↦ (1 : ℝ)) ω * g ω) P := by
      refine hg_int.norm.mono' ?_ (ae_of_all P fun ω ↦ ?_)
      · exact ((hsm_false.mono ((stochDeltaMS_le_step N k).trans (stochStepMS_le_pi N k))).mul
          (hg_m.mono (ℱ_half.le k))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, Set.indicator_apply]
        split_ifs <;> simp
    have hpull₁ := condExp_mul_of_stronglyMeasurable_right hf_m hint₁
      ((integrable_const (1 : ℝ)).indicator hset_true)
    have hpull₂ := condExp_mul_of_stronglyMeasurable_right hg_m hint₂
      ((integrable_const (1 : ℝ)).indicator hset_false)
    have hind₁ := condExp_indep_eq ((stochDeltaMS_le_step N k).trans (stochStepMS_le_pi N k))
      (ℱ_half.le k) hsm_true (stochProd_indep_delta_halfFiltration qPMF p hp_pos.le hp_le k)
    have hind₂ := condExp_indep_eq ((stochDeltaMS_le_step N k).trans (stochStepMS_le_pi N k))
      (ℱ_half.le k) hsm_false (stochProd_indep_delta_halfFiltration qPMF p hp_pos.le hp_le k)
    have hval₁ : ∫ ω : StochSampleSpace N,
        (stochProdDelta N k ⁻¹' {true}).indicator (fun _ ↦ (1 : ℝ)) ω ∂P = p := by
      rw [integral_indicator hset_true, setIntegral_const, smul_eq_mul, mul_one,
        measureReal_def, ← Measure.map_apply (hδ_m_pi k) (measurableSet_singleton true),
        stochProd_map_delta, bernoulliBool]
      simp
    have hval₂ : ∫ ω : StochSampleSpace N,
        (stochProdDelta N k ⁻¹' {false}).indicator (fun _ ↦ (1 : ℝ)) ω ∂P = 1 - p := by
      rw [integral_indicator hset_false, setIntegral_const, smul_eq_mul, mul_one,
        measureReal_def, ← Measure.map_apply (hδ_m_pi k) (measurableSet_singleton false),
        stochProd_map_delta, bernoulliBool]
      simp
    rw [hsplit]
    filter_upwards [condExp_add hint₁ hint₂ (ℱ_half k), hpull₁, hpull₂, hind₁, hind₂] with
      ω hadd hp₁ hp₂ hi₁ hi₂
    change P[(fun ω' ↦ (stochProdDelta N k ⁻¹' {true}).indicator (fun _ ↦ (1 : ℝ)) ω' * f ω') +
        (fun ω' ↦ (stochProdDelta N k ⁻¹' {false}).indicator (fun _ ↦ (1 : ℝ)) ω' * g ω') |
        ℱ_half k] ω = _
    rw [hadd]
    dsimp only [Pi.add_apply]
    have hp₁' : P[fun ω' ↦ (stochProdDelta N k ⁻¹' {true}).indicator (fun _ ↦ (1 : ℝ)) ω' * f ω' |
        ℱ_half k] ω =
        (P[(stochProdDelta N k ⁻¹' {true}).indicator (fun _ ↦ (1 : ℝ)) | ℱ_half k] * f) ω := hp₁
    have hp₂' : P[fun ω' ↦ (stochProdDelta N k ⁻¹' {false}).indicator (fun _ ↦ (1 : ℝ)) ω' * g ω' |
        ℱ_half k] ω =
        (P[(stochProdDelta N k ⁻¹' {false}).indicator (fun _ ↦ (1 : ℝ)) | ℱ_half k] * g) ω := hp₂
    rw [hp₁', hp₂']
    dsimp only [Pi.mul_apply]
    rw [hi₁, hi₂, hval₁, hval₂]
  refine ⟨hS, hA, isMonotoneOperator_finSum hB_mono, hθ_pos, hC, ?_, hLipK, hL_nn, hL_lt,
    hγ, hp_pos, hp_le, stochProdFiltration_le_half N, stochProdHalfFiltration_le_succ N,
    hBξ_cont, hBξ_sm, hδ_m, horacle_L2, hcond_inner, hcond_sq, hbern⟩
  simpa [finiteSumThreeOp_def] using hSol

/-- Non-degenerate intended-domain witness of `StochAssumption4_1` on `H = ℝ` with non-identity
preconditioning `S = 2 • Id`, nontrivial nonlinear kernel `M_k`, finite sum `N = 2` (`B₁ = x/4`,
`B₂ = x/4`), cocoercive `C x = x / 2`, set-valued `A = N_{[0,∞)}`, `p = 1/2`, and uniform sampling
over `ℕ → Fin 2 × Bool`. -/
theorem exists_nondegenerate_stochAssumption4_1 :
    ∃ (N : ℕ) (qPMF : PMF (Fin N)) (S : ℝ →L[ℝ] ℝ) (A : ℝ → Set ℝ)
      (B C : ℝ → ℝ) (B_ξ : Fin N → ℝ → ℝ) (M : ℕ → ℝ → ℝ) (LSeq : ℕ → ℝ)
      (θ β γ p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
      0 < θ ∧ 0 < p ∧ p < 1 ∧ (∀ k, 0 < LSeq k) ∧ S ≠ ContinuousLinearMap.id ℝ ℝ ∧
      StochAssumption4_1 (stochProdMeasure qPMF p hp0 hp1)
        (stochProdFiltration N) (stochProdHalfFiltration N)
        S A B C B_ξ M LSeq θ β γ p (stochProdXi N) (stochProdDelta N) := by
  let S : ℝ →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  let A : ℝ → Set ℝ := convexNormalCone (Set.Ici (0 : ℝ))
  let B_i : Fin 2 → ℝ → ℝ := fun _ x ↦ (1 / 4 : ℝ) * x
  let C : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x
  let M : ℕ → ℝ → ℝ := fun _ x ↦ (22 : ℝ) * x
  let LSeq : ℕ → ℝ := fun _ ↦ (1 / 10 : ℝ)
  let q : Fin 2 → ℝ := uniformSamplingWeights 2
  have h_in : ∀ a b : ℝ, ⟪a, b⟫_ℝ = a * b := fun a b ↦ by
    rw [RCLike.inner_apply, conj_trivial]
    ring
  have hS_ne : S ≠ ContinuousLinearMap.id ℝ ℝ := by
    intro h
    have h1 := congrArg (fun T : ℝ →L[ℝ] ℝ ↦ T 1) h
    norm_num [S] at h1
  have hS : IsStronglyPositiveSelfAdjoint S := by
    refine isStronglyPositiveSelfAdjoint_iff.mpr ⟨fun x y ↦ ?_, 2, by norm_num, fun x ↦ ?_⟩
    · simp only [S, h_in]
      change ((2 : ℝ) * x) * y = x * ((2 : ℝ) * y)
      ring
    · simp only [S, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, h_in, Real.norm_eq_abs,
        sq_abs]; nlinarith [sq_nonneg x]
  have hinv : ∀ z : ℝ, metricInv S z = (1 / 2 : ℝ) * z := fun z ↦ by
    have hSinv := apply_metricInv_self hS z
    simp only [S, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] at hSinv
    linarith
  have hmS_sq : ∀ z : ℝ, metricNorm S z ^ 2 = 2 * z ^ 2 := fun z ↦ by
    rw [hS.metricNorm_sq]
    simp only [S, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, h_in]; ring
  have hmS_norm : ∀ z : ℝ, metricNorm S z = Real.sqrt 2 * |z| := fun z ↦ by
    rw [← Real.sqrt_sq (metricNorm_nonneg S z), hmS_sq z, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq_eq_abs]
  have hmInv_sq : ∀ z : ℝ, metricNorm (metricInv S) z ^ 2 = (1 / 2 : ℝ) * z ^ 2 := fun z ↦ by
    rw [hS.metricInv.metricNorm_sq, hinv z, h_in]; ring
  have hmInv_norm : ∀ z : ℝ, metricNorm (metricInv S) z = Real.sqrt (1 / 2) * |z| := fun z ↦ by
    rw [← Real.sqrt_sq (metricNorm_nonneg (metricInv S) z), hmInv_sq z, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq_eq_abs]
  have hA : IsMaximalMonotone A :=
    isMaximalMonotone_convexNormalCone ⟨0, Set.self_mem_Ici⟩ isClosed_Ici (convex_Ici 0)
  have hB_mono : ∀ i : Fin 2, IsMonotoneOperator (B_i i) := fun _ x y ↦ by
    simp only [B_i, h_in]
    nlinarith [sq_nonneg (x - y)]
  have hB_lip_i : ∀ i : Fin 2, IsMetricLipschitz S (1 / 8 : ℝ) (B_i i) := fun i ↦
    isMetricLipschitz_iff.mpr ⟨by norm_num, fun x y ↦ by
      rw [show B_i i x - B_i i y = (1 / 4 : ℝ) * (x - y) by simp [B_i]; ring,
        hmInv_norm, hmS_norm, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      have hrt : Real.sqrt (1 / 2 : ℝ) * (1 / 4) = (1 / 8) * Real.sqrt 2 := by
        rw [show (1 / 2 : ℝ) = (1 / 2) ^ 2 * 2 by norm_num,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
        ring
      rw [← mul_assoc, hrt, mul_assoc]⟩
  have hC : IsMetricCocoercive S (1 / 4 : ℝ) C := by
    refine isMetricCocoercive_iff.mpr ⟨by norm_num, fun x y ↦ ?_⟩
    rw [show C x - C y = (1 / 2 : ℝ) * (x - y) by simp [C]; ring, hmInv_sq, h_in]
    norm_num
    nlinarith [sq_nonneg (x - y)]
  have hSol : (zeroSet (finiteSumThreeOp A B_i C)).Nonempty := by
    refine ⟨0, ?_⟩
    rw [mem_zeroSet_finiteSumThreeOp_iff]
    simp only [B_i, C, mul_zero, Finset.sum_const_zero, add_zero, neg_zero]
    dsimp only [A]
    rw [convexNormalCone_def]
    exact ⟨Set.self_mem_Ici, fun _ _ ↦ by simp⟩
  have hLipK : ∀ k : ℕ, IsMetricLipschitz S (LSeq k) (fun x ↦ (1 / 10 : ℝ) • M k x - S x) :=
    fun k ↦ isMetricLipschitz_iff.mpr ⟨by norm_num [LSeq], fun x y ↦ by
      have hker : ∀ z : ℝ, (1 / 10 : ℝ) • M k z - S z = (1 / 5 : ℝ) * z := fun z ↦ by
        simp [M, S]; ring
      rw [hker x, hker y, show (1 / 5 : ℝ) * x - (1 / 5 : ℝ) * y = (1 / 5 : ℝ) * (x - y) by ring,
        hmInv_norm, hmS_norm, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)]
      have hrt : Real.sqrt (1 / 2 : ℝ) * (1 / 5) = (1 / 10 : ℝ) * Real.sqrt 2 := by
        rw [show (1 / 2 : ℝ) = (1 / 2) ^ 2 * 2 by norm_num,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
        ring
      rw [← mul_assoc, hrt, mul_assoc]⟩
  have hUnif := remark_4_1_i_uniform_sampling (S := S) (N := 2) (by norm_num) hB_lip_i
  have hθ_pos : 0 < uniformSamplingLip (fun _ : Fin 2 ↦ (1 / 8 : ℝ)) := by
    rw [uniformSamplingLip_def]
    positivity
  have hAssump := StochAssumption4_1.of_finiteSum (H := ℝ) (N := 2) (S := S) (A := A)
    (B_i := B_i) (C := C) (q := q) (M := M) (LSeq := LSeq)
    (θ := uniformSamplingLip (fun _ : Fin 2 ↦ (1 / 8 : ℝ))) (β := 1 / 4) (γ := 1 / 10)
    (p := 1 / 2) hS hA hB_mono ⟨_, hB_lip_i⟩ hUnif.1 hUnif.2.1 hθ_pos hUnif.2.2.2.2 hC hSol
    hLipK (fun _ ↦ by norm_num [LSeq]) (fun _ ↦ by norm_num [LSeq])
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨2, _, S, A, fun x ↦ ∑ i : Fin 2, B_i i x, C, discreteSamplingOracle q B_i, M, LSeq,
    uniformSamplingLip (fun _ : Fin 2 ↦ (1 / 8 : ℝ)), 1 / 4, 1 / 10, 1 / 2,
    by norm_num, by norm_num, hθ_pos, by norm_num, by norm_num, fun _ ↦ by norm_num [LSeq],
    hS_ne, hAssump⟩

/-! ### Joint Stochastic Non-Degenerate Witness (`Theorem 4.1` & `Theorem 4.2`) -/

/-- Non-degenerate intended-domain joint witness on `(H = ℝ, StochSampleSpace 2)` with
`S = 2 • Id ≠ Id`, set-valued `A = N_{[0, ∞)}`, `B = B₁ + B₂` (`B_i x = x / 4`, `B x = x / 2`),
`C x = x / 2`, nonzero kernel Lipschitz constant `L₀ > 0`, `θ > 0`, `ρ > 0`, `β > 0`, and `p = 1/4`,
simultaneously satisfying all hypotheses of **Theorem 4.1** (`stochX_weak_ae_convergence`) and
**Theorem 4.2** (`stochX_rLinear_convergence`). -/
theorem exists_joint_stoch_thm_4_1_and_4_2_witness :
    ∃ (N : ℕ) (qPMF : PMF (Fin N)) (S : ℝ →L[ℝ] ℝ) (A : ℝ → Set ℝ)
      (B C : ℝ → ℝ) (B_ξ : Fin N → ℝ → ℝ) (M : ℕ → ℝ → ℝ) (LSeq : ℕ → ℝ)
      (θ β γ p ρ L₀ α L ε₃ ε : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
      S ≠ ContinuousLinearMap.id ℝ ℝ ∧
      0 < θ ∧ 0 < ρ ∧ 0 < L₀ ∧ (∀ k, LSeq k ≤ L₀) ∧
      StochAssumption4_1 (stochProdMeasure qPMF p hp0 hp1)
        (stochProdFiltration N) (stochProdHalfFiltration N)
        S A B C B_ξ M LSeq θ β γ p (stochProdXi N) (stochProdDelta N) ∧
      IsStronglyMonotoneWrt S ρ (ofFun B) ∧
      p < 1 ∧ 0 < α ∧ L₀ + α < (1 - Real.sqrt p) / 4 ∧
      0 < ε₃ ∧ (3 - p) / 2 ≤ L ∧
      γ = min (Real.sqrt p / (2 * θ)) (min (p / β) (α / (L₀ * θ))) ∧
      (0 ≤ 1 - p ∧ 1 - p ≤ 1) ∧
      0 < ε ∧ ∀ k : ℕ, 1 ≤ k →
        ε ≤ (1 - p) - LSeq (k - 1) - (1 - p) * (γ * LSeq k * θ + LSeq k) ∧
        ε ≤ 1 - (1 - p) - γ ^ 2 * θ ^ 2 - γ * β / 2 - γ * LSeq k * θ -
          (1 - (1 - p)) * (γ * LSeq k * θ + LSeq k) := by
  let S : ℝ →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  let A : ℝ → Set ℝ := convexNormalCone (Set.Ici (0 : ℝ))
  let B_i : Fin 2 → ℝ → ℝ := fun _ x ↦ (1 / 4 : ℝ) * x
  let C : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x
  let q : Fin 2 → ℝ := uniformSamplingWeights 2
  let θ : ℝ := 1 / 4
  let β : ℝ := 1 / 4
  let ρ : ℝ := 1 / 4
  let p : ℝ := 1 / 4
  let L₀ : ℝ := 1 / 100
  let α : ℝ := 1 / 100
  let L : ℝ := 2
  let ε₃ : ℝ := 1
  let γ : ℝ := min (Real.sqrt p / (2 * θ)) (min (p / β) (α / (L₀ * θ)))
  let M : ℕ → ℝ → ℝ := fun _ x ↦ ((201 / 100) / γ : ℝ) * x
  let LSeq : ℕ → ℝ := fun _ ↦ L₀
  have h_in : ∀ a b : ℝ, ⟪a, b⟫_ℝ = a * b := fun a b ↦ by
    rw [RCLike.inner_apply, conj_trivial]; ring
  have hsqp : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hγ_eq : γ = 1 := by
    dsimp only [γ, p, θ, β, α, L₀]
    rw [hsqp]
    norm_num
  have hS_ne : S ≠ ContinuousLinearMap.id ℝ ℝ := by
    intro h
    have h1 := congrArg (fun T : ℝ →L[ℝ] ℝ ↦ T 1) h
    norm_num [S] at h1
  have hS : IsStronglyPositiveSelfAdjoint S := by
    refine isStronglyPositiveSelfAdjoint_iff.mpr ⟨fun x y ↦ ?_, 2, by norm_num, fun x ↦ ?_⟩
    · simp only [S, h_in]
      change ((2 : ℝ) * x) * y = x * ((2 : ℝ) * y)
      ring
    · simp only [S, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
        smul_eq_mul, h_in, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg x]
  have hinv : ∀ z : ℝ, metricInv S z = (1 / 2 : ℝ) * z := fun z ↦ by
    have hSinv := apply_metricInv_self hS z
    simp only [S, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul] at hSinv
    linarith
  have hmS_sq : ∀ z : ℝ, metricNorm S z ^ 2 = 2 * z ^ 2 := fun z ↦ by
    rw [hS.metricNorm_sq]
    simp only [S, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, h_in]
    ring
  have hmS_norm : ∀ z : ℝ, metricNorm S z = Real.sqrt 2 * |z| := fun z ↦ by
    rw [← Real.sqrt_sq (metricNorm_nonneg S z), hmS_sq z, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq_eq_abs]
  have hmInv_sq : ∀ z : ℝ, metricNorm (metricInv S) z ^ 2 = (1 / 2 : ℝ) * z ^ 2 := fun z ↦ by
    rw [hS.metricInv.metricNorm_sq, hinv z, h_in]
    ring
  have hmInv_norm : ∀ z : ℝ, metricNorm (metricInv S) z = Real.sqrt (1 / 2) * |z| := fun z ↦ by
    rw [← Real.sqrt_sq (metricNorm_nonneg (metricInv S) z), hmInv_sq z, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq_eq_abs]
  have hA : IsMaximalMonotone A :=
    isMaximalMonotone_convexNormalCone ⟨0, Set.self_mem_Ici⟩ isClosed_Ici (convex_Ici 0)
  have hB_i : ∀ i : Fin 2, IsMonotoneOperator (B_i i) := fun _ x y ↦ by
    simp only [B_i, h_in]
    nlinarith [sq_nonneg (x - y)]
  have hB_lip_i : ∀ i : Fin 2, IsMetricLipschitz S θ (B_i i) := fun i ↦
    isMetricLipschitz_iff.mpr ⟨by norm_num [θ], fun x y ↦ by
      rw [show B_i i x - B_i i y = (1 / 4 : ℝ) * (x - y) by simp [B_i]; ring,
        hmInv_norm, hmS_norm, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      have hrt : Real.sqrt (1 / 2 : ℝ) * (1 / 4) = (1 / 8) * Real.sqrt 2 := by
        rw [show (1 / 2 : ℝ) = (1 / 2) ^ 2 * 2 by norm_num,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
        ring
      have hnn : 0 ≤ Real.sqrt 2 * |x - y| := by positivity
      rw [← mul_assoc, hrt, mul_assoc]
      dsimp only [θ]
      linarith⟩
  have hB_lip_i' : ∀ i : Fin 2, IsMetricLipschitz S (1 / 8 : ℝ) (B_i i) := fun i ↦
    isMetricLipschitz_iff.mpr ⟨by norm_num, fun x y ↦ by
      rw [show B_i i x - B_i i y = (1 / 4 : ℝ) * (x - y) by simp [B_i]; ring,
        hmInv_norm, hmS_norm, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      have hrt : Real.sqrt (1 / 2 : ℝ) * (1 / 4) = (1 / 8) * Real.sqrt 2 := by
        rw [show (1 / 2 : ℝ) = (1 / 2) ^ 2 * 2 by norm_num,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
        ring
      rw [← mul_assoc, hrt, mul_assoc]⟩
  have hUnif := remark_4_1_i_uniform_sampling (S := S) (N := 2) (by norm_num) hB_lip_i'
  have hθ_eq : uniformSamplingLip (fun _ : Fin 2 ↦ (1 / 8 : ℝ)) = θ := by
    rw [uniformSamplingLip_def]
    simp only [Finset.sum_const, Finset.card_fin]
    norm_num [θ]
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hC : IsMetricCocoercive S β C := by
    refine isMetricCocoercive_iff.mpr ⟨by norm_num [β], fun x y ↦ ?_⟩
    rw [show C x - C y = (1 / 2 : ℝ) * (x - y) by simp [C]; ring, hmInv_sq, h_in]
    norm_num [β]
    nlinarith [sq_nonneg (x - y)]
  have hSol : (zeroSet (finiteSumThreeOp (N := 1) A (fun _ x ↦ (1 / 2 : ℝ) * x) C)).Nonempty := by
    refine ⟨0, ?_⟩
    rw [mem_zeroSet_finiteSumThreeOp_iff]
    simp only [C, mul_zero, Finset.sum_const_zero, add_zero, neg_zero]
    dsimp only [A]
    rw [convexNormalCone_def]
    exact ⟨Set.self_mem_Ici, fun _ _ ↦ by simp⟩
  have hSol2 : (zeroSet (finiteSumThreeOp A B_i C)).Nonempty := by
    refine ⟨0, ?_⟩
    rw [mem_zeroSet_finiteSumThreeOp_iff]
    simp only [B_i, C, mul_zero, Finset.sum_const_zero, add_zero, neg_zero]
    dsimp only [A]
    rw [convexNormalCone_def]
    exact ⟨Set.self_mem_Ici, fun _ _ ↦ by simp⟩
  have hLipK : ∀ k : ℕ, IsMetricLipschitz S (LSeq k) (fun x ↦ γ • M k x - S x) := fun k ↦
    isMetricLipschitz_iff.mpr ⟨by norm_num [LSeq, L₀], fun x y ↦ by
      have hker : ∀ z : ℝ, γ • M k z - S z = (1 / 100 : ℝ) * z := fun z ↦ by
        dsimp only [M, S]
        rw [hγ_eq]
        simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, div_one]
        ring
      rw [hker x, hker y, show (1 / 100 : ℝ) * x - (1 / 100 : ℝ) * y =
          (1 / 100 : ℝ) * (x - y) by ring,
        hmInv_norm, hmS_norm, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100)]
      have hrt : Real.sqrt (1 / 2 : ℝ) * (1 / 100 : ℝ) = (1 / 200 : ℝ) * Real.sqrt 2 := by
        rw [show (1 / 2 : ℝ) = (1 / 2) ^ 2 * 2 by norm_num,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
        ring
      rw [← mul_assoc, hrt, mul_assoc]
      dsimp only [LSeq, L₀]
      have hnn : 0 ≤ Real.sqrt 2 * |x - y| := mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
      linarith⟩
  have hAssump := StochAssumption4_1.of_finiteSum (H := ℝ) (N := 2) (S := S) (A := A)
    (B_i := B_i) (C := C) (q := q) (M := M) (LSeq := LSeq) (θ := θ) (β := β) (γ := γ) (p := p)
    hS hA hB_i ⟨_, hB_lip_i'⟩ hUnif.1 hUnif.2.1 (by norm_num [θ])
    (fun u v ↦ by simpa only [hθ_eq] using hUnif.2.2.2.2 u v)
    hC hSol2 hLipK (fun _ ↦ by norm_num [LSeq, L₀]) (fun _ ↦ by norm_num [LSeq, L₀])
    (by rw [hγ_eq]; norm_num) (by norm_num [p]) (by norm_num [p])
  have hB_str : IsStronglyMonotoneWrt S ρ (ofFun fun x ↦ ∑ i : Fin 2, B_i i x) := by
    refine isStronglyMonotoneWrt_iff.mpr ⟨by norm_num [ρ], ?_⟩
    rintro x y _ _ rfl rfl
    rw [hmS_sq]
    simp only [B_i, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_ofNat, h_in]
    dsimp only [ρ]
    nlinarith [sq_nonneg (x - y)]
  exact ⟨2, _, S, A, fun x ↦ ∑ i : Fin 2, B_i i x, C, discreteSamplingOracle q B_i, M, LSeq,
    θ, β, γ, p, ρ, L₀, α, L, ε₃, 1 / 100, by norm_num [p], by norm_num [p], hS_ne,
    by norm_num [θ], by norm_num [ρ], by norm_num [L₀], fun _ ↦ le_rfl,
    hAssump, hB_str, by norm_num [p], by norm_num [α],
    by dsimp only [p, α, L₀]; rw [hsqp]; norm_num,
    by norm_num [ε₃], by norm_num [p, L], rfl, ⟨by norm_num [p], by norm_num [p]⟩,
    by norm_num, fun _ _ ↦ ⟨by rw [hγ_eq]; norm_num [p, LSeq, L₀, θ],
      by rw [hγ_eq]; norm_num [p, θ, β, LSeq, L₀]⟩⟩

end CanonicalProductSpace

end Papers.arxiv_2510_24489
