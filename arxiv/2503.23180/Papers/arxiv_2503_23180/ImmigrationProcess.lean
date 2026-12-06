module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maroussia Slavtchova-Bojkova, Penka
   Mayster, "Transformation of the discrete stable process via branching reproduction
   environment", arXiv:2503.23180, https://arxiv.org/abs/2503.23180. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import PaperLib.Probability.BranchingProcess.BellmanHarrisMarkov
public import Papers.arxiv_2503_23180.Components
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Renewal.Count

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Renewal.Exponential.Basic

/-!
# Canonical Sample-Space Realization of the Branching-Immigration Process

This module constructs under standard Lean axioms a canonical probability space
`(ModelSpace, modelMeasure)` realizing the continuous-time Markov branching process with
homogeneous discrete-stable compound Poisson immigration studied by Maroussia Slavtchova-Bojkova
and Penka Mayster, *"Transformation of the discrete stable process via branching reproduction
environment"*, `arXiv:2503.23180v1`:

1. **Canonical product probability space**: `ModelSpace` and `modelMeasure`, formed as the product
   of independent rate-$\theta$ exponential inter-arrival increments (`arrivalSeqMeasure`),
   independent Sibuya($\gamma$) immigrant batch sizes (`batchSeqMeasure`), and independent
   node-indexed uniform seed pairs on $[0, 1)^2$ across Ulam–Harris trees (`seedSeqMeasure`).
2. **Arrival process $N(t)$ and discrete-stable compound Poisson flux $S(t)$**: inter-arrival
   intervals `interarrival`, arrival epochs `arrivalTime` ($\tau_i$) with exponential inter-arrival
   differences $\tau_{n+1} - \tau_n \sim \mathrm{Exp}(\theta)$, Poisson counting process
   `arrivalCount` ($N(t) \sim \mathrm{Po}(\theta t)$) with generating function
   $\mathbb{E}[s^{N(t)}] = \exp(-\theta t (1 - s))$, i.i.d. Sibuya batch sizes `immigrantBatch`
   ($I_i$), and the compound Poisson immigration flux `immigrationProcess`
   ($S(t) = \sum_{i=1}^{N(t)} I_i$) with marginal law `discreteStableLaw` and generating function
   $\mathbb{E}[s^{S(t)}] = \exp(-\theta t (1 - s)^\gamma)$.
3. **Independent continuous-time MBP copies $X_{i,j}(u)$ and process $Y(t)$**: discrete and
   exponential inverse-CDF quantile maps `natQuantile` and `expQuantile` pushing uniform seeds on
   $[0, 1)$ forward to `PMF ℕ` and `nnrealExpMeasure K`, realizing each branching tree `mbpTree`
   with exact Bellman–Harris Markov law `bhTreeMeasure (offspringLaw β) (nnrealExpMeasure K)`,
   independent continuous-time single-ancestor Markov branching copies
   `mbpCopy β K ... i j u ω = bhPopSize (mbpTree ... i j ω) u` with right-continuous nonexplosive
   sample paths and exact marginal law `mbpLaw`, and the population process
   $Y(t) = \sum_{i=1}^{N(t)} \sum_{j=1}^{I_i} X_{i,j}(t - \tau_i)$ (`branchingImmProcess`).

## Main declarations

- `Papers.arxiv_2503_23180.ModelSpace`, `Papers.arxiv_2503_23180.arrivalSeqMeasure`,
  `Papers.arxiv_2503_23180.batchSeqMeasure`, `Papers.arxiv_2503_23180.seedSeqMeasure`,
  `Papers.arxiv_2503_23180.modelMeasure`
- `Papers.arxiv_2503_23180.interarrival`, `Papers.arxiv_2503_23180.arrivalTime`,
  `Papers.arxiv_2503_23180.hasLaw_interarrival`,
  `Papers.arxiv_2503_23180.iIndepFun_interarrival`,
  `Papers.arxiv_2503_23180.hasLaw_arrivalTime_sub`, `Papers.arxiv_2503_23180.arrivalCount`,
  `Papers.arxiv_2503_23180.hasLaw_arrivalCount`, `Papers.arxiv_2503_23180.pgf_arrivalCount`
- `Papers.arxiv_2503_23180.immigrantBatch`, `Papers.arxiv_2503_23180.iIndepFun_immigrantBatch`,
  `Papers.arxiv_2503_23180.hasLaw_immigrantBatch`, `Papers.arxiv_2503_23180.pgf_immigrantBatch`,
  `Papers.arxiv_2503_23180.immigrationProcess`,
  `Papers.arxiv_2503_23180.hasLaw_immigrationProcess`,
  `Papers.arxiv_2503_23180.pgf_immigrationProcess`
- `Papers.arxiv_2503_23180.natQuantile`, `Papers.arxiv_2503_23180.hasLaw_natQuantile`,
  `Papers.arxiv_2503_23180.expQuantile`, `Papers.arxiv_2503_23180.hasLaw_expQuantile`,
  `Papers.arxiv_2503_23180.bhPGF_offspringLaw_nnrealExpMeasure`,
  `Papers.arxiv_2503_23180.hasLaw_bhPopSize_offspringLaw_nnrealExpMeasure`,
  `Papers.arxiv_2503_23180.mbpTreeConfig`, `Papers.arxiv_2503_23180.mbpTree`,
  `Papers.arxiv_2503_23180.hasLaw_mbpTree`, `Papers.arxiv_2503_23180.iIndepFun_mbpTree`,
  `Papers.arxiv_2503_23180.mbpCopy`, `Papers.arxiv_2503_23180.measurable_mbpCopy_uncurry`,
  `Papers.arxiv_2503_23180.hasLaw_mbpCopy`, `Papers.arxiv_2503_23180.pgf_mbpCopy`,
  `Papers.arxiv_2503_23180.iIndepFun_mbpCopy`,
  `Papers.arxiv_2503_23180.ae_forall_mbpTree_nonexplosive`,
  `Papers.arxiv_2503_23180.ae_continuousWithinAt_mbpCopy_Ici`
- `Papers.arxiv_2503_23180.branchingImmProcess`,
  `Papers.arxiv_2503_23180.measurable_branchingImmProcess`,
  `Papers.arxiv_2503_23180.pgf_branchingImmProcess_zero_time`

## Source correspondence

- `main.tex`, Section 1.1–1.2 (lines 75–105): compound Poisson
  immigration flux $S(t)$ (Eq. (1)) and branching process with immigration
  $Y(t) = \sum_{i=1}^{N(t)} \sum_{j=1}^{I_i} X_{i,j}(t - \tau_i)$.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology intervalIntegral

namespace Papers.arxiv_2503_23180

/-! ### 1. Canonical product probability space `(ModelSpace, modelMeasure)` -/

section ProbabilitySpace

/-- Canonical sample space carrying the exponential inter-arrival increments
$\omega_1 : \mathbb{N} \to \mathbb{R}_{\ge 0}$, the immigrant batch sizes
$\omega_{2,1} : \mathbb{N} \to \mathbb{N}$, and the doubly-indexed Ulam–Harris tree uniform seed
pairs $\omega_{2,2} : \mathbb{N} \times \mathbb{N} \to (\mathrm{List}\,\mathbb{N} \to
\mathbb{R} \times \mathbb{R})$. -/
@[nolint defsWithUnderscore]
abbrev ModelSpace : Type := (ℕ → ℝ≥0) × (ℕ → ℕ) × (ℕ × ℕ → (List ℕ → ℝ × ℝ))

/-- Product law on $\mathbb{N} \to \mathbb{R}_{\ge 0}$ of i.i.d. rate-$\theta$ exponential
inter-arrival increments. -/
@[nolint defsWithUnderscore]
def arrivalSeqMeasure (θ : ℝ) : Measure (ℕ → ℝ≥0) :=
  Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure θ

/-- Definitional unfolding of `arrivalSeqMeasure`. -/
theorem arrivalSeqMeasure_def (θ : ℝ) :
    arrivalSeqMeasure θ =
      Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure θ := (rfl)

/-- For $\theta > 0$, `arrivalSeqMeasure θ` is a probability measure. -/
theorem isProbabilityMeasure_arrivalSeqMeasure {θ : ℝ} (hθ : 0 < θ) :
    IsProbabilityMeasure (arrivalSeqMeasure θ) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hθ
  rw [arrivalSeqMeasure_def]; infer_instance

/-- Product law on $\mathbb{N} \to \mathbb{N}$ of i.i.d. Sibuya($\gamma$) immigrant batch sizes. -/
@[nolint defsWithUnderscore]
def batchSeqMeasure (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) : Measure (ℕ → ℕ) :=
  Measure.infinitePi fun _ : ℕ ↦ sibuyaLaw γ hγ0 hγ1

/-- Definitional unfolding of `batchSeqMeasure`. -/
theorem batchSeqMeasure_def (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    batchSeqMeasure γ hγ0 hγ1 = Measure.infinitePi fun _ : ℕ ↦ sibuyaLaw γ hγ0 hγ1 := (rfl)

/-- `batchSeqMeasure` is a probability measure on $\mathbb{N} \to \mathbb{N}$. -/
instance instIsProbabilityMeasureBatchSeqMeasure (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    IsProbabilityMeasure (batchSeqMeasure γ hγ0 hγ1) := by
  rw [batchSeqMeasure_def]; infer_instance

private def unitUniformMeasure : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)

private instance instIsProbabilityMeasureUnitUniformMeasure :
    IsProbabilityMeasure unitUniformMeasure := by
  refine ⟨?_⟩
  rw [unitUniformMeasure, Measure.restrict_apply_univ, Real.volume_Ico]; norm_num

private def unitUniformProdMeasure : Measure (ℝ × ℝ) :=
  unitUniformMeasure.prod unitUniformMeasure

private instance instIsProbabilityMeasureUnitUniformProdMeasure :
    IsProbabilityMeasure unitUniformProdMeasure := by
  rw [unitUniformProdMeasure]; infer_instance

private def treeSeedMeasure : Measure (List ℕ → ℝ × ℝ) :=
  Measure.infinitePi fun _ : List ℕ ↦ unitUniformProdMeasure

private instance instIsProbabilityMeasureTreeSeedMeasure :
    IsProbabilityMeasure treeSeedMeasure := by
  rw [treeSeedMeasure]; infer_instance

/-- Product law on $\mathbb{N} \times \mathbb{N} \to (\mathrm{List}\,\mathbb{N} \to
\mathbb{R} \times \mathbb{R})$ of i.i.d. node-indexed uniform $[0, 1)^2$ seed pairs driving
the continuous-time Markov branching trees. -/
@[nolint defsWithUnderscore]
def seedSeqMeasure : Measure (ℕ × ℕ → (List ℕ → ℝ × ℝ)) :=
  Measure.infinitePi fun _ : ℕ × ℕ ↦
    Measure.infinitePi fun _ : List ℕ ↦
      (volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict (Ico (0 : ℝ) 1))

/-- Definitional unfolding of `seedSeqMeasure`. -/
theorem seedSeqMeasure_def :
    seedSeqMeasure =
      Measure.infinitePi fun _ : ℕ × ℕ ↦
        Measure.infinitePi fun _ : List ℕ ↦
          (volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict (Ico (0 : ℝ) 1)) := (rfl)

/-- `seedSeqMeasure` is a probability measure on
$\mathbb{N} \times \mathbb{N} \to (\mathrm{List}\,\mathbb{N} \to \mathbb{R} \times \mathbb{R})$.
-/
instance instIsProbabilityMeasureSeedSeqMeasure : IsProbabilityMeasure seedSeqMeasure := by
  change IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ × ℕ ↦ treeSeedMeasure)
  infer_instance

/-- Canonical product probability measure on `ModelSpace` for immigration intensity $\theta > 0$
and Sibuya stability index $0 < \gamma \le 1$. -/
@[nolint defsWithUnderscore]
def modelMeasure (θ γ : ℝ) (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) : Measure ModelSpace :=
  have _ := isProbabilityMeasure_arrivalSeqMeasure hθ
  (arrivalSeqMeasure θ).prod ((batchSeqMeasure γ hγ0 hγ1).prod seedSeqMeasure)

/-- Definitional unfolding of `modelMeasure`. -/
theorem modelMeasure_def (θ γ : ℝ) (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    modelMeasure θ γ hθ hγ0 hγ1 =
      (arrivalSeqMeasure θ).prod ((batchSeqMeasure γ hγ0 hγ1).prod seedSeqMeasure) := (rfl)

/-- `modelMeasure` is a probability measure on `ModelSpace`. -/
instance instIsProbabilityMeasureModelMeasure (θ γ : ℝ) (hθ : 0 < θ) (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1) : IsProbabilityMeasure (modelMeasure θ γ hθ hγ0 hγ1) := by
  let _ := isProbabilityMeasure_arrivalSeqMeasure hθ
  rw [modelMeasure_def]; infer_instance

private theorem map_fst_prod_prob {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure ν] :
    (μ.prod ν).map Prod.fst = μ := by simp [Measure.map_fst_prod]

private theorem map_snd_prod_prob {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (μ.prod ν).map Prod.snd = ν := by simp [Measure.map_snd_prod]

private theorem map_fst_modelMeasure {θ γ : ℝ} (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (modelMeasure θ γ hθ hγ0 hγ1).map Prod.fst = arrivalSeqMeasure θ := by
  let _ := isProbabilityMeasure_arrivalSeqMeasure hθ
  rw [modelMeasure_def]; exact map_fst_prod_prob _ _

private theorem map_snd_fst_modelMeasure {θ γ : ℝ} (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (modelMeasure θ γ hθ hγ0 hγ1).map (fun ω : ModelSpace ↦ ω.2.1) = batchSeqMeasure γ hγ0 hγ1 := by
  let _ := isProbabilityMeasure_arrivalSeqMeasure hθ
  have hcomp : (fun ω : ModelSpace ↦ ω.2.1) = Prod.fst ∘ Prod.snd := rfl
  rw [modelMeasure_def, hcomp, ← Measure.map_map measurable_fst measurable_snd,
    map_snd_prod_prob, map_fst_prod_prob]

private theorem map_snd_snd_modelMeasure {θ γ : ℝ} (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (modelMeasure θ γ hθ hγ0 hγ1).map (fun ω : ModelSpace ↦ ω.2.2) = seedSeqMeasure := by
  let _ := isProbabilityMeasure_arrivalSeqMeasure hθ
  have hcomp : (fun ω : ModelSpace ↦ ω.2.2) = Prod.snd ∘ Prod.snd := rfl
  rw [modelMeasure_def, hcomp, ← Measure.map_map measurable_snd measurable_snd,
    map_snd_prod_prob, map_snd_prod_prob]

private theorem iIndepFun_precomp_map {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)] {P : Measure Ω} {Q : Measure Ω'}
    {π : Ω → Ω'} {X : ∀ i, Ω' → β i} (hπ : Measurable π) (hmap : P.map π = Q)
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X Q) :
    iIndepFun (fun i ω ↦ X i (π ω)) P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind ⊢
  intro S sets hsets
  have hpre : (⋂ i ∈ S, (fun ω ↦ X i (π ω)) ⁻¹' sets i) =
      π ⁻¹' (⋂ i ∈ S, X i ⁻¹' sets i) := by ext ω; simp
  have hm : MeasurableSet (⋂ i ∈ S, X i ⁻¹' sets i) :=
    MeasurableSet.biInter S.countable_toSet fun i hi ↦ hX i (hsets i hi)
  rw [hpre, ← Measure.map_apply hπ hm, hmap, hind S hsets]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  change Q (X i ⁻¹' sets i) = P (π ⁻¹' (X i ⁻¹' sets i))
  rw [← Measure.map_apply hπ (hX i (hsets i hi)), hmap]

private theorem measurable_comp_nat {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {N : Ω → ℕ} {g : ℕ → Ω → α} (hN : Measurable N) (hg : ∀ n, Measurable (g n)) :
    Measurable fun ω ↦ g (N ω) ω := by
  intro A hA
  have hpre : (fun ω ↦ g (N ω) ω) ⁻¹' A = ⋃ n : ℕ, N ⁻¹' {n} ∩ g n ⁻¹' A := by ext ω; simp
  rw [hpre]
  exact MeasurableSet.iUnion fun n ↦ (hN (measurableSet_singleton n)).inter (hg n hA)

end ProbabilitySpace

/-! ### 2. Arrival epochs $\tau_i$, counting process $N(t)$, batches $I_i$, and flux $S(t)$ -/

section ArrivalAndImmigration

/-- The $n$-th inter-arrival waiting time $T_n(\omega) = \omega_1(n) \in \mathbb{R}_{\ge 0}$. -/
@[nolint defsWithUnderscore]
def interarrival (n : ℕ) (ω : ModelSpace) : ℝ≥0 := ω.1 n

/-- Definitional unfolding of `interarrival`. -/
theorem interarrival_def (n : ℕ) (ω : ModelSpace) : interarrival n ω = ω.1 n := (rfl)

/-- Coordinate measurability of `interarrival n`. -/
@[fun_prop]
theorem measurable_interarrival (n : ℕ) : Measurable (interarrival n) :=
  (measurable_pi_apply n).comp measurable_fst

private theorem map_toReal_nnrealExpMeasure (θ : ℝ) :
    (TauCeti.Probability.nnrealExpMeasure θ).map NNReal.toReal = expMeasure θ := by
  rw [TauCeti.Probability.nnrealExpMeasure_def,
    Measure.map_map measurable_coe_nnreal_real measurable_real_toNNReal]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [TauCeti.Probability.ae_pos_expMeasure θ] with x hx
  exact Real.coe_toNNReal x hx.le

/-- Each `interarrival n` has the nonnegative rate-$\theta$ exponential law on $\mathbb{R}_{\ge 0}$.
-/
theorem hasLaw_interarrival_nnreal {θ γ : ℝ} (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (n : ℕ) :
    HasLaw (interarrival n) (TauCeti.Probability.nnrealExpMeasure θ)
      (modelMeasure θ γ hθ hγ0 hγ1) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hθ
  refine ⟨(measurable_interarrival n).aemeasurable, ?_⟩
  have hcomp : interarrival n = (fun x : ℕ → ℝ≥0 ↦ x n) ∘ Prod.fst := rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_apply n) measurable_fst,
    map_fst_modelMeasure hθ hγ0 hγ1, arrivalSeqMeasure_def, Measure.infinitePi_map_eval]

/-- Each real-cast inter-arrival waiting time $(T_n : \mathbb{R})$ is exponentially distributed with
rate parameter $\theta > 0$. -/
theorem hasLaw_interarrival {θ γ : ℝ} (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (n : ℕ) :
    HasLaw (fun ω ↦ (interarrival n ω : ℝ)) (expMeasure θ)
      (modelMeasure θ γ hθ hγ0 hγ1) := by
  have hcomp := (hasLaw_map (P := TauCeti.Probability.nnrealExpMeasure θ)
    (X := NNReal.toReal) measurable_coe_nnreal_real.aemeasurable).fun_comp
    (hasLaw_interarrival_nnreal hθ hγ0 hγ1 n)
  simpa only [map_toReal_nnrealExpMeasure] using hcomp

/-- Mutual independence of the inter-arrival waiting times $(T_n)_{n \in \mathbb{N}}$ under
`modelMeasure`. -/
theorem iIndepFun_interarrival {θ γ : ℝ} (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    iIndepFun interarrival (modelMeasure θ γ hθ hγ0 hγ1) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hθ
  refine iIndepFun_precomp_map (π := Prod.fst) measurable_fst (map_fst_modelMeasure hθ hγ0 hγ1)
    (fun n ↦ measurable_pi_apply n) ?_
  rw [arrivalSeqMeasure_def]
  exact TauCeti.Probability.iIndepFun_eval_infinitePi _

/-- Almost surely under `modelMeasure`, every inter-arrival time is strictly positive. -/
theorem ae_interarrival_pos {θ γ : ℝ} (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ∀ᵐ ω ∂modelMeasure θ γ hθ hγ0 hγ1, ∀ n : ℕ, 0 < interarrival n ω := by
  rw [ae_all_iff]
  intro n
  filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure
    (hasLaw_interarrival hθ hγ0 hγ1 n)] with ω hω
  exact NNReal.coe_pos.mp hω

/-- The $i$-th immigrant arrival epoch $\tau_i = \sum_{k=0}^{i-1} T_k$ on `ModelSpace`, with
artificial origin $\tau_0 = 0$. -/
@[nolint defsWithUnderscore]
def arrivalTime (i : ℕ) (ω : ModelSpace) : ℝ≥0 :=
  TauCeti.Probability.arrival interarrival i ω

/-- Definitional unfolding of `arrivalTime`. -/
theorem arrivalTime_def (i : ℕ) (ω : ModelSpace) :
    arrivalTime i ω = TauCeti.Probability.arrival interarrival i ω := (rfl)

/-- At index $0$, $\tau_0(\omega) = 0$. -/
@[simp, grind =]
theorem arrivalTime_zero (ω : ModelSpace) : arrivalTime 0 ω = 0 := by simp [arrivalTime_def]

/-- Successor recursion $\tau_{n+1}(\omega) = \tau_n(\omega) + T_n(\omega)$. -/
theorem arrivalTime_succ (n : ℕ) (ω : ModelSpace) :
    arrivalTime (n + 1) ω = arrivalTime n ω + interarrival n ω :=
  TauCeti.Probability.arrival_succ interarrival n ω

/-- Nonnegative difference identity $\tau_{n+1}(\omega) - \tau_n(\omega) = T_n(\omega)$. -/
@[simp, grind =]
theorem arrivalTime_succ_sub (n : ℕ) (ω : ModelSpace) :
    arrivalTime (n + 1) ω - arrivalTime n ω = interarrival n ω := by
  rw [arrivalTime_succ, add_tsub_cancel_left]

/-- Monotonicity of the arrival epochs $i \mapsto \tau_i(\omega)$. -/
theorem monotone_arrivalTime (ω : ModelSpace) : Monotone fun i ↦ arrivalTime i ω :=
  TauCeti.Probability.monotone_arrival interarrival ω

/-- Measurability of the $i$-th arrival epoch `arrivalTime i`. -/
@[fun_prop]
theorem measurable_arrivalTime (i : ℕ) : Measurable (arrivalTime i) :=
  TauCeti.Probability.measurable_arrival measurable_interarrival i

/-- Every consecutive inter-arrival interval $\tau_{n+1} - \tau_n$ (for $n \ge 0$, in particular
$\tau_m - \tau_{m-1}$ for $m \ge 2$) is exponentially distributed with parameter $\theta > 0$. -/
theorem hasLaw_arrivalTime_sub {θ γ : ℝ} (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (n : ℕ) :
    HasLaw (fun ω ↦ (arrivalTime (n + 1) ω : ℝ) - (arrivalTime n ω : ℝ)) (expMeasure θ)
      (modelMeasure θ γ hθ hγ0 hγ1) := by
  refine (hasLaw_interarrival hθ hγ0 hγ1 n).congr (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [arrivalTime_succ, NNReal.coe_add, add_sub_cancel_left]

/-- The homogeneous Poisson arrival counting process $N(t)$ on `ModelSpace`. -/
@[nolint defsWithUnderscore]
def arrivalCount (t : ℝ≥0) (ω : ModelSpace) : ℕ :=
  TauCeti.Probability.renewalCountNat interarrival t ω

/-- Definitional unfolding of `arrivalCount`. -/
theorem arrivalCount_def (t : ℝ≥0) (ω : ModelSpace) :
    arrivalCount t ω = TauCeti.Probability.renewalCountNat interarrival t ω := (rfl)

/-- Measurability of `arrivalCount t`. -/
@[fun_prop]
theorem measurable_arrivalCount (t : ℝ≥0) : Measurable (arrivalCount t) :=
  TauCeti.Probability.measurable_renewalCountNat measurable_interarrival t

/-- Monotonicity in time of every sample path $t \mapsto N(t)(\omega)$. -/
theorem monotone_arrivalCount (ω : ModelSpace) : Monotone fun t ↦ arrivalCount t ω :=
  TauCeti.Probability.monotone_renewalCountNat interarrival ω

/-- Deterministically on every sample path, any arrival index $i \le N(t)(\omega)$ satisfies
$\tau_i(\omega) \le t$. -/
theorem arrivalTime_le_of_le_arrivalCount {t : ℝ≥0} {ω : ModelSpace} {i : ℕ}
    (hi : i ≤ arrivalCount t ω) : arrivalTime i ω ≤ t := by
  rw [arrivalCount_def] at hi
  by_cases hω : Tendsto (fun n ↦ TauCeti.Probability.arrival interarrival n ω) atTop atTop
  · exact (TauCeti.Probability.le_renewalCountNat_iff hω).mp hi
  · rw [TauCeti.Probability.renewalCountNat_eq_zero_of_not_tendsto interarrival hω] at hi
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
    simp

/-- Whenever the initial waiting time $T_0(\omega)$ is strictly positive, $N(0)(\omega) = 0$. -/
theorem arrivalCount_zero_of_pos {ω : ModelSpace} (h0 : 0 < interarrival 0 ω) :
    arrivalCount 0 ω = 0 := by
  rw [arrivalCount_def]
  by_cases hω : Tendsto (fun n ↦ TauCeti.Probability.arrival interarrival n ω) atTop atTop
  · refine (TauCeti.Probability.renewalCountNat_eq_iff hω).mpr ⟨by simp, ?_⟩
    simpa [TauCeti.Probability.arrival_succ] using h0
  · exact TauCeti.Probability.renewalCountNat_eq_zero_of_not_tendsto interarrival hω 0

/-- Under `modelMeasure`, the counting process $N(t)$ has the Poisson distribution with parameter
$\theta t$. -/
theorem hasLaw_arrivalCount {θ γ : ℝ} (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (t : ℝ≥0) :
    HasLaw (arrivalCount t) (poissonMeasure (Real.toNNReal (θ * (t : ℝ))))
      (modelMeasure θ γ hθ hγ0 hγ1) := by
  have hlaw_r : ∀ n, HasLaw (fun ω ↦ (interarrival n ω : ℝ))
      (expMeasure ((Real.toNNReal θ : ℝ≥0) : ℝ)) (modelMeasure θ γ hθ hγ0 hγ1) := fun n ↦ by
    simpa only [Real.coe_toNNReal θ hθ.le] using hasLaw_interarrival hθ hγ0 hγ1 n
  have hraw := TauCeti.Probability.hasLaw_renewalCountNat_poissonMeasure
    (iIndepFun_interarrival hθ hγ0 hγ1) hlaw_r t
  have hrate : Real.toNNReal θ * t = Real.toNNReal (θ * (t : ℝ)) := by
    rw [Real.toNNReal_mul hθ.le, Real.toNNReal_coe]
  rw [hrate] at hraw
  exact hraw

/-- Almost surely under `modelMeasure`, $N(0) = 0$. -/
theorem ae_arrivalCount_zero {θ γ : ℝ} (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ∀ᵐ ω ∂modelMeasure θ γ hθ hγ0 hγ1, arrivalCount 0 ω = 0 := by
  filter_upwards [ae_interarrival_pos hθ hγ0 hγ1] with ω hω
  exact arrivalCount_zero_of_pos (hω 0)

/-- Probability generating function of the arrival counting process $N(t)$:
$\mathbb{E}[s^{N(t)}] = \exp(-\theta t (1 - s))$ for all $s \in \mathbb{R}$. -/
theorem pgf_arrivalCount {θ γ : ℝ} (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (t : ℝ≥0) (s : ℝ) :
    TauCeti.Probability.pgf (arrivalCount t) (modelMeasure θ γ hθ hγ0 hγ1) s =
      Real.exp (-θ * (t : ℝ) * (1 - s)) := by
  rw [TauCeti.Probability.HasLaw.pgf_eq (hasLaw_arrivalCount hθ hγ0 hγ1 t),
    TauCeti.Probability.pgf_poissonMeasure,
    Real.coe_toNNReal _ (mul_nonneg hθ.le t.coe_nonneg)]
  congr 1; ring

/-- The $i$-th immigrant batch size $I_i(\omega) = \omega_{2,1}(i) \in \mathbb{N}$. -/
@[nolint defsWithUnderscore]
def immigrantBatch (i : ℕ) (ω : ModelSpace) : ℕ := ω.2.1 i

/-- Definitional unfolding of `immigrantBatch`. -/
theorem immigrantBatch_def (i : ℕ) (ω : ModelSpace) : immigrantBatch i ω = ω.2.1 i := (rfl)

/-- Measurability of `immigrantBatch i`. -/
@[fun_prop]
theorem measurable_immigrantBatch (i : ℕ) : Measurable (immigrantBatch i) :=
  (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)

/-- Mutual independence of the immigrant batch sizes $(I_i)_{i \in \mathbb{N}}$ under
`modelMeasure`. -/
theorem iIndepFun_immigrantBatch {θ γ : ℝ} (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    iIndepFun immigrantBatch (modelMeasure θ γ hθ hγ0 hγ1) := by
  refine iIndepFun_precomp_map (π := fun ω : ModelSpace ↦ ω.2.1)
    (measurable_fst.comp measurable_snd) (map_snd_fst_modelMeasure hθ hγ0 hγ1)
    (fun i ↦ measurable_pi_apply i) ?_
  rw [batchSeqMeasure_def]
  exact TauCeti.Probability.iIndepFun_eval_infinitePi _

/-- Each immigrant batch size $I_i$ follows the Sibuya distribution `sibuyaLaw γ hγ0 hγ1`. -/
theorem hasLaw_immigrantBatch {θ γ : ℝ} (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (i : ℕ) :
    HasLaw (immigrantBatch i) (sibuyaLaw γ hγ0 hγ1) (modelMeasure θ γ hθ hγ0 hγ1) := by
  refine ⟨(measurable_immigrantBatch i).aemeasurable, ?_⟩
  have hm : Measurable fun ω : ModelSpace ↦ ω.2.1 := measurable_fst.comp measurable_snd
  have hcomp : immigrantBatch i = (fun y : ℕ → ℕ ↦ y i) ∘ (fun ω : ModelSpace ↦ ω.2.1) := rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_apply i) hm,
    map_snd_fst_modelMeasure hθ hγ0 hγ1, batchSeqMeasure_def, Measure.infinitePi_map_eval]

/-- Any two immigrant batch sizes $I_i$ and $I_j$ are identically distributed under
`modelMeasure`. -/
theorem identDistrib_immigrantBatch {θ γ : ℝ} (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (i j : ℕ) :
    IdentDistrib (immigrantBatch i) (immigrantBatch j)
      (modelMeasure θ γ hθ hγ0 hγ1) (modelMeasure θ γ hθ hγ0 hγ1) :=
  (hasLaw_immigrantBatch hθ hγ0 hγ1 i).identDistrib (hasLaw_immigrantBatch hθ hγ0 hγ1 j)

/-- Probability generating function of each immigrant batch size $I_i$ on $[-1, 1]$:
$\mathbb{E}[s^{I_i}] = g(s) = 1 - (1 - s)^\gamma$. -/
theorem pgf_immigrantBatch {θ γ : ℝ} (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (i : ℕ) {s : ℝ}
    (hs : s ∈ Icc (-1) 1) :
    TauCeti.Probability.pgf (immigrantBatch i) (modelMeasure θ γ hθ hγ0 hγ1) s =
      sibuyaPGF γ s := by
  rw [TauCeti.Probability.HasLaw.pgf_eq (hasLaw_immigrantBatch hθ hγ0 hγ1 i),
    pgf_sibuyaLaw hγ0 hγ1 hs]

/-- The compound Poisson immigration flux $S(t) = \sum_{i=1}^{N(t)} I_i$ counting the total
number of immigrating individuals up to time $t$. -/
@[nolint defsWithUnderscore]
def immigrationProcess (t : ℝ≥0) (ω : ModelSpace) : ℕ :=
  ∑ i ∈ Finset.Icc 1 (arrivalCount t ω), immigrantBatch i ω

/-- Definitional unfolding of `immigrationProcess`. -/
theorem immigrationProcess_def (t : ℝ≥0) (ω : ModelSpace) :
    immigrationProcess t ω = ∑ i ∈ Finset.Icc 1 (arrivalCount t ω), immigrantBatch i ω := (rfl)

/-- Measurability of `immigrationProcess t`. -/
@[fun_prop]
theorem measurable_immigrationProcess (t : ℝ≥0) : Measurable (immigrationProcess t) :=
  measurable_comp_nat (α := ℕ) (measurable_arrivalCount t) fun n ↦
    Finset.measurable_fun_sum (Finset.Icc 1 n) fun i _ ↦ measurable_immigrantBatch i

/-- Whenever $T_0(\omega) > 0$, $S(0)(\omega) = 0$. -/
theorem immigrationProcess_zero_time_of_pos {ω : ModelSpace} (h0 : 0 < interarrival 0 ω) :
    immigrationProcess 0 ω = 0 := by
  simp [immigrationProcess_def, arrivalCount_zero_of_pos h0]

/-- Probability generating function of the discrete-stable compound Poisson immigration process
$S(t)$ on $[-1, 1]$: $\mathbb{E}[s^{S(t)}] = G(t, s) = \exp(-\theta t (1 - s)^\gamma)$. -/
theorem pgf_immigrationProcess {θ γ : ℝ} (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (t : ℝ≥0)
    {s : ℝ} (hs : s ∈ Icc (-1) 1) :
    TauCeti.Probability.pgf (immigrationProcess t) (modelMeasure θ γ hθ hγ0 hγ1) s =
      discreteStablePGF θ γ (t : ℝ) s := by
  let _ := isProbabilityMeasure_arrivalSeqMeasure hθ
  have hs_abs : |s| ≤ 1 := abs_le.mpr hs
  have hint : Integrable (fun ω ↦ s ^ immigrationProcess t ω)
      (modelMeasure θ γ hθ hγ0 hγ1) :=
    TauCeti.Probability.integrable_pow_of_abs_le_one
      (measurable_immigrationProcess t).aemeasurable hs_abs
  rw [modelMeasure_def] at hint
  rw [TauCeti.Probability.pgf_def, modelMeasure_def, integral_prod _ hint]
  let ν₂₃ := (batchSeqMeasure γ hγ0 hγ1).prod seedSeqMeasure
  have hinner (x : ℕ → ℝ≥0) :
      (∫ yz : (ℕ → ℕ) × (ℕ × ℕ → (List ℕ → ℝ × ℝ)), s ^ immigrationProcess t (x, yz) ∂ν₂₃) =
        (sibuyaPGF γ s) ^
          (TauCeti.Probability.renewalCountNat (fun k (w : ℕ → ℝ≥0) ↦ w k) t x) := by
    let n := TauCeti.Probability.renewalCountNat (fun k (w : ℕ → ℝ≥0) ↦ w k) t x
    have hind_y : iIndepFun (fun i (yz : (ℕ → ℕ) × (ℕ × ℕ → (List ℕ → ℝ × ℝ))) ↦ yz.1 i) ν₂₃ := by
      refine iIndepFun_precomp_map (π := Prod.fst) measurable_fst (map_fst_prod_prob _ _)
        (fun i ↦ measurable_pi_apply i) ?_
      rw [batchSeqMeasure_def]; exact TauCeti.Probability.iIndepFun_eval_infinitePi _
    have hlaw_y (i : ℕ) : HasLaw (fun yz : (ℕ → ℕ) × (ℕ × ℕ → (List ℕ → ℝ × ℝ)) ↦ yz.1 i)
        (sibuyaLaw γ hγ0 hγ1) ν₂₃ := by
      refine ⟨((measurable_pi_apply i).comp measurable_fst).aemeasurable, ?_⟩
      have hcomp : (fun yz : (ℕ → ℕ) × (ℕ × ℕ → (List ℕ → ℝ × ℝ)) ↦ yz.1 i) =
          (fun y : ℕ → ℕ ↦ y i) ∘ Prod.fst := rfl
      rw [hcomp, ← Measure.map_map (measurable_pi_apply i) measurable_fst,
        map_fst_prod_prob, batchSeqMeasure_def, Measure.infinitePi_map_eval]
    have hrewrite :
        (fun yz : (ℕ → ℕ) × (ℕ × ℕ → (List ℕ → ℝ × ℝ)) ↦ s ^ immigrationProcess t (x, yz)) =
          fun yz ↦ s ^ ((∑ i ∈ Finset.Icc 1 n,
            fun yz' : (ℕ → ℕ) × (ℕ × ℕ → (List ℕ → ℝ × ℝ)) ↦ yz'.1 i) yz) := by
      ext yz
      have hrc : arrivalCount t (x, yz) = n :=
        TauCeti.Probability.renewalCountNat_comp (fun k (w : ℕ → ℝ≥0) ↦ w k) Prod.fst t (x, yz)
      simp only [immigrationProcess_def, hrc, immigrantBatch_def, Finset.sum_apply]
    rw [hrewrite, ← TauCeti.Probability.pgf_def,
      TauCeti.Probability.iIndepFun.pgf_sum_of_abs_le_one hind_y (Finset.Icc 1 n)
        (fun i _ ↦ ((measurable_pi_apply i).comp measurable_fst).aemeasurable) hs_abs]
    have hterm : ∀ i ∈ Finset.Icc 1 n,
        TauCeti.Probability.pgf (fun yz : (ℕ → ℕ) × (ℕ × ℕ → (List ℕ → ℝ × ℝ)) ↦ yz.1 i) ν₂₃ s =
          sibuyaPGF γ s := fun i _ ↦ by
      rw [TauCeti.Probability.HasLaw.pgf_eq (hlaw_y i), pgf_sibuyaLaw hγ0 hγ1 hs]
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
  have houter : (∫ x : ℕ → ℝ≥0,
      (∫ yz : (ℕ → ℕ) × (ℕ × ℕ → (List ℕ → ℝ × ℝ)), s ^ immigrationProcess t (x, yz) ∂ν₂₃)
        ∂arrivalSeqMeasure θ) =
      TauCeti.Probability.pgf (arrivalCount t) (modelMeasure θ γ hθ hγ0 hγ1)
        (sibuyaPGF γ s) := by
    simp_rw [hinner]
    have hmeas_rc : Measurable
        (TauCeti.Probability.renewalCountNat (fun k (w : ℕ → ℝ≥0) ↦ w k) t) :=
      TauCeti.Probability.measurable_renewalCountNat (fun k ↦ measurable_pi_apply k) t
    rw [TauCeti.Probability.pgf_def, ← map_fst_modelMeasure hθ hγ0 hγ1,
      integral_map measurable_fst.aemeasurable (hmeas_rc.const_pow _).aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only [Function.comp_def]
    congr 1
    exact (TauCeti.Probability.renewalCountNat_comp
      (fun k (w : ℕ → ℝ≥0) ↦ w k) Prod.fst t ω).symm
  change (∫ x : ℕ → ℝ≥0, (∫ yz, s ^ immigrationProcess t (x, yz) ∂ν₂₃) ∂arrivalSeqMeasure θ) = _
  rw [houter, pgf_arrivalCount hθ hγ0 hγ1 t (sibuyaPGF γ s), sibuyaPGF_def, discreteStablePGF_def]
  congr 1; ring

/-- Compound Poisson generating-function relation
$\mathbb{E}[s^{S(t)}] = \exp\bigl(-\theta t (1 - \mathbb{E}[s^{I_1}])\bigr)$ on $[-1, 1]$. -/
theorem pgf_immigrationProcess_eq_exp {θ γ : ℝ} (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (t : ℝ≥0) {s : ℝ} (hs : s ∈ Icc (-1) 1) :
    TauCeti.Probability.pgf (immigrationProcess t) (modelMeasure θ γ hθ hγ0 hγ1) s =
      Real.exp (-θ * (t : ℝ) *
        (1 - TauCeti.Probability.pgf (immigrantBatch 1) (modelMeasure θ γ hθ hγ0 hγ1) s)) := by
  rw [pgf_immigrationProcess hθ hγ0 hγ1 t hs, pgf_immigrantBatch hθ hγ0 hγ1 1 hs,
    discreteStablePGF_eq_exp_neg_mul_immInfGen, immInfGen_def]
  congr 1; ring

/-- Marginal law of the compound Poisson immigration process $S(t)$ under `modelMeasure`:
`immigrationProcess t` has law `discreteStableLaw θ γ hγ0 hγ1 t`. -/
theorem hasLaw_immigrationProcess {θ γ : ℝ} (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (t : ℝ≥0) :
    HasLaw (immigrationProcess t) (discreteStableLaw θ γ hγ0 hγ1 (t : ℝ))
      (modelMeasure θ γ hθ hγ0 hγ1) := by
  have hm := measurable_immigrationProcess t
  let _ := (modelMeasure θ γ hθ hγ0 hγ1).isFiniteMeasure_map (immigrationProcess t)
  refine ⟨hm.aemeasurable, TauCeti.Probability.measure_eq_of_pgf_eqOn fun s hs ↦ ?_⟩
  have hs_Icc : s ∈ Icc (-1) 1 := ⟨hs.1.le, hs.2.le⟩
  rw [TauCeti.Probability.pgf_map hm.aemeasurable, pgf_immigrationProcess hθ hγ0 hγ1 t hs_Icc,
    pgf_discreteStableLaw hθ.le hγ0 hγ1 t.coe_nonneg (abs_le.mpr hs_Icc)]

end ArrivalAndImmigration

/-! ### 3. Discrete quantile map, independent MBP copies $X_{i,j}(u)$, and process $Y(t)$ -/

section QuantileAndBranching

private def pmfCDF (p : PMF ℕ) (n : ℕ) : ℝ := ∑ m ∈ Finset.range n, (p m).toReal

private theorem pmfCDF_zero (p : PMF ℕ) : pmfCDF p 0 = 0 := by simp [pmfCDF]

private theorem pmfCDF_succ (p : PMF ℕ) (n : ℕ) :
    pmfCDF p (n + 1) = pmfCDF p n + (p n).toReal := Finset.sum_range_succ _ n

private theorem monotone_pmfCDF (p : PMF ℕ) : Monotone (pmfCDF p) :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [pmfCDF_succ]; exact le_add_of_nonneg_right ENNReal.toReal_nonneg

private theorem hasSum_pmf_toReal (p : PMF ℕ) : HasSum (fun m : ℕ ↦ (p m).toReal) 1 := by
  have h := ENNReal.hasSum_toReal (f := fun m : ℕ ↦ p m) (by rw [p.tsum_coe]; norm_num)
  rw [← ENNReal.tsum_toReal_eq p.apply_ne_top, p.tsum_coe, ENNReal.toReal_one] at h
  exact h

private theorem pmfCDF_le_one (p : PMF ℕ) (n : ℕ) : pmfCDF p n ≤ 1 := by
  rw [← (hasSum_pmf_toReal p).tsum_eq]
  exact (hasSum_pmf_toReal p).summable.sum_le_tsum (Finset.range n)
    fun _ _ ↦ ENNReal.toReal_nonneg

private theorem exists_lt_pmfCDF_succ (p : PMF ℕ) {u : ℝ} (hu : u < 1) :
    ∃ k : ℕ, u < pmfCDF p (k + 1) := by
  have hlim : Tendsto (pmfCDF p) atTop (𝓝 1) :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) 1).mp (hasSum_pmf_toReal p)
  obtain ⟨m, hm⟩ := (hlim.eventually (Ioi_mem_nhds hu)).exists
  exact ⟨m, lt_of_lt_of_le hm (monotone_pmfCDF p (Nat.le_succ m))⟩

/-- Discrete inverse-CDF quantile map sending a real seed $u \in [0, 1)$ to a sample from a
discrete probability mass function `p : PMF ℕ`. -/
@[nolint defsWithUnderscore]
def natQuantile (p : PMF ℕ) (u : ℝ) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, u < ∑ m ∈ Finset.range (k + 1), (p m).toReal then Nat.find h else 0

/-- Characterization of `natQuantile` via cumulative probabilities: for every
$p : \mathrm{PMF}\,\mathbb{N}$, $u \in \mathbb{R}$, and $n \in \mathbb{N}$,
`natQuantile p u ≤ n` holds iff $1 \le u$ or $u < \sum_{m < n + 1} p(m)$. -/
theorem natQuantile_le_iff (p : PMF ℕ) (u : ℝ) (n : ℕ) :
    natQuantile p u ≤ n ↔ 1 ≤ u ∨ u < ∑ m ∈ Finset.range (n + 1), (p m).toReal := by
  classical
  change (if h : ∃ k : ℕ, u < pmfCDF p (k + 1) then Nat.find h else 0) ≤ n ↔
    1 ≤ u ∨ u < pmfCDF p (n + 1)
  rcases lt_or_ge u 1 with hu | hu
  · have hex : ∃ k : ℕ, u < pmfCDF p (k + 1) := exists_lt_pmfCDF_succ p hu
    rw [dite_eq_left hex, Nat.find_le_iff]
    refine ⟨fun ⟨k, hkn, hk⟩ ↦ Or.inr (lt_of_lt_of_le hk
      (monotone_pmfCDF p (Nat.succ_le_succ hkn))), fun h ↦ ?_⟩
    rcases h with hge | hlt
    · exact absurd hu (not_lt.mpr hge)
    · exact ⟨n, le_rfl, hlt⟩
  · have hno : ¬ ∃ k : ℕ, u < pmfCDF p (k + 1) := fun ⟨k, hk⟩ ↦
      not_le_of_gt hk ((pmfCDF_le_one p (k + 1)).trans hu)
    rw [dite_eq_right hno]
    exact ⟨fun _ ↦ Or.inl hu, fun _ ↦ Nat.zero_le n⟩

private theorem natQuantile_preimage_singleton_inter_Ico (p : PMF ℕ) (k : ℕ) :
    {u : ℝ | natQuantile p u = k} ∩ Ico 0 1 = Ico (pmfCDF p k) (pmfCDF p (k + 1)) := by
  ext u
  simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_Ico]
  constructor
  · rintro ⟨rfl, hu0, hu1⟩
    have hlt : u < pmfCDF p (natQuantile p u + 1) := by
      rcases (natQuantile_le_iff p u (natQuantile p u)).mp le_rfl with hge | h
      · exact absurd hu1 (not_lt.mpr hge)
      · exact h
    refine ⟨?_, hlt⟩
    rcases eq_zero_or_pos (natQuantile p u) with h0 | hpos
    · rw [h0, pmfCDF_zero]; exact hu0
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_one.mpr hpos
      rw [hm]
      by_contra! hlt'
      have hle : natQuantile p u ≤ m := (natQuantile_le_iff p u m).mpr (Or.inr hlt')
      omega
  · rintro ⟨hlo, hhi⟩
    have hu0 : 0 ≤ u := (pmfCDF_zero p ▸ monotone_pmfCDF p (Nat.zero_le k)).trans hlo
    have hu1 : u < 1 := lt_of_lt_of_le hhi (pmfCDF_le_one p (k + 1))
    refine ⟨le_antisymm ((natQuantile_le_iff p u k).mpr (Or.inr hhi)) ?_, hu0, hu1⟩
    cases k with
    | zero => exact Nat.zero_le _
    | succ m =>
      by_contra! hlt'
      rcases (natQuantile_le_iff p u m).mp (Nat.lt_succ_iff.mp hlt') with hge | hlt_m
      · exact not_lt_of_ge hge hu1
      · exact not_lt_of_ge hlo hlt_m

/-- Joint measurability of `a ↦ natQuantile (P a) (U a)` whenever every real mass
`a ↦ (P a m).toReal` and the seed `U` are measurable. -/
theorem measurable_natQuantile_comp {α : Type*} [MeasurableSpace α] {P : α → PMF ℕ} {U : α → ℝ}
    (hP : ∀ m : ℕ, Measurable fun a ↦ (P a m).toReal) (hU : Measurable U) :
    Measurable fun a ↦ natQuantile (P a) (U a) := by
  have hle (n : ℕ) : MeasurableSet {a | natQuantile (P a) (U a) ≤ n} := by
    have hset : {a | natQuantile (P a) (U a) ≤ n} =
        {a | 1 ≤ U a} ∪ {a | U a < ∑ m ∈ Finset.range (n + 1), (P a m).toReal} := by
      ext a; exact natQuantile_le_iff (P a) (U a) n
    rw [hset]
    exact (measurableSet_le measurable_const hU).union
      (measurableSet_lt hU (Finset.measurable_fun_sum _ fun m _ ↦ hP m))
  have hsing (k : ℕ) : MeasurableSet {a | natQuantile (P a) (U a) = k} := by
    cases k with
    | zero =>
      have : {a | natQuantile (P a) (U a) = 0} = {a | natQuantile (P a) (U a) ≤ 0} := by
        ext a; simp
      rw [this]; exact hle 0
    | succ m =>
      have : {a | natQuantile (P a) (U a) = m + 1} =
          {a | natQuantile (P a) (U a) ≤ m + 1} \ {a | natQuantile (P a) (U a) ≤ m} := by
        ext a; simp only [Set.mem_ofPred_eq, Set.mem_sdiff]; omega
      rw [this]; exact (hle (m + 1)).diff (hle m)
  intro S _
  have hpre : (fun a ↦ natQuantile (P a) (U a)) ⁻¹' S =
      ⋃ k ∈ S, {a | natQuantile (P a) (U a) = k} := by ext a; simp
  rw [hpre]
  exact MeasurableSet.biUnion S.to_countable fun k _ ↦ hsing k

/-- Measurability of `natQuantile p : ℝ → ℕ` for any fixed `p : PMF ℕ`. -/
@[fun_prop]
theorem measurable_natQuantile (p : PMF ℕ) : Measurable (natQuantile p) :=
  measurable_natQuantile_comp (fun _ ↦ measurable_const) measurable_id

/-- Pushing the uniform measure on $[0, 1)$ forward by `natQuantile p` yields `p.toMeasure`. -/
theorem hasLaw_natQuantile (p : PMF ℕ) :
    HasLaw (natQuantile p) p.toMeasure (volume.restrict (Ico (0 : ℝ) 1)) := by
  refine ⟨(measurable_natQuantile p).aemeasurable, Measure.ext_of_singleton fun k ↦ ?_⟩
  have hpre : natQuantile p ⁻¹' {k} = {u : ℝ | natQuantile p u = k} := rfl
  rw [Measure.map_apply (measurable_natQuantile p) (measurableSet_singleton k),
    Measure.restrict_apply ((measurable_natQuantile p) (measurableSet_singleton k)),
    hpre, natQuantile_preimage_singleton_inter_Ico, Real.volume_Ico, pmfCDF_succ,
    add_sub_cancel_left, ENNReal.ofReal_toReal (PMF.apply_ne_top p k),
    PMF.toMeasure_apply_singleton p k (measurableSet_singleton k)]

/-- Exponential inverse-CDF quantile map sending a uniform seed $u \in [0, 1)$ to a sample from
the rate-$K$ nonnegative exponential distribution `nnrealExpMeasure K`. -/
@[nolint defsWithUnderscore]
def expQuantile (K : ℝ) (u : ℝ) : ℝ≥0 :=
  Real.toNNReal (-Real.log (1 - u) / K)

/-- Definitional unfolding of `expQuantile`. -/
theorem expQuantile_def (K u : ℝ) :
    expQuantile K u = Real.toNNReal (-Real.log (1 - u) / K) := (rfl)

/-- Measurability of `expQuantile K : ℝ → ℝ≥0`. -/
@[fun_prop]
theorem measurable_expQuantile (K : ℝ) : Measurable (expQuantile K) :=
  ((Real.measurable_log.comp (measurable_const.sub measurable_id)).neg.div_const K).real_toNNReal

/-- Pushing the uniform measure on $[0, 1)$ forward by `expQuantile K` yields
`TauCeti.Probability.nnrealExpMeasure K` for $K > 0$. -/
theorem hasLaw_expQuantile {K : ℝ} (hK : 0 < K) :
    HasLaw (expQuantile K) (TauCeti.Probability.nnrealExpMeasure K)
      (volume.restrict (Ico (0 : ℝ) 1)) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hK
  let _ := isProbabilityMeasure_expMeasure hK
  refine ⟨(measurable_expQuantile K).aemeasurable, ?_⟩
  have hemb : MeasurableEmbedding (NNReal.toReal : ℝ≥0 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ici
  apply hemb.map_injective
  rw [Measure.map_map measurable_coe_nnreal_real (measurable_expQuantile K),
    map_toReal_nnrealExpMeasure K]
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply (measurable_coe_nnreal_real.comp (measurable_expQuantile K))
      measurableSet_Iic,
    Measure.restrict_apply ((measurable_coe_nnreal_real.comp (measurable_expQuantile K))
      measurableSet_Iic)]
  by_cases ht : t < 0
  · have hpre : NNReal.toReal ∘ expQuantile K ⁻¹' Iic t = ∅ := by
      ext u
      simp only [Function.comp_apply, mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le ht (expQuantile K u).coe_nonneg
    have hnull : expMeasure K (Iic t) = 0 := by
      refine measure_mono_null (fun x (hx : x ≤ t) ↦ ?_) (TauCeti.Probability.ae_pos_expMeasure K)
      change ¬ (0 < x)
      linarith
    rw [hpre, empty_inter, measure_empty, hnull]
  · have ht0 : 0 ≤ t := not_lt.mp ht
    have hpre : NNReal.toReal ∘ expQuantile K ⁻¹' Iic t ∩ Ico 0 1 =
        Icc 0 (1 - Real.exp (-(K * t))) := by
      ext u
      simp only [mem_inter_iff, Function.comp_apply, mem_preimage, mem_Iic, mem_Ico, mem_Icc,
        expQuantile_def]
      constructor
      · rintro ⟨hle, hu0, hu1⟩
        have h1u : 0 < 1 - u := sub_pos.mpr hu1
        have hlog_le : Real.log (1 - u) ≤ 0 := Real.log_nonpos h1u.le (by linarith)
        have hnonneg : 0 ≤ -Real.log (1 - u) / K :=
          div_nonneg (neg_nonneg.mpr hlog_le) hK.le
        rw [Real.coe_toNNReal _ hnonneg, div_le_iff₀ hK] at hle
        have hlexp : Real.exp (-(K * t)) ≤ 1 - u := by
          calc
            Real.exp (-(K * t)) ≤ Real.exp (Real.log (1 - u)) :=
              Real.exp_le_exp.mpr (by linarith)
            _ = 1 - u := Real.exp_log h1u
        exact ⟨hu0, by linarith⟩
      · rintro ⟨hu0, hu_le⟩
        have hexp_pos : 0 < Real.exp (-(K * t)) := Real.exp_pos _
        have h1u : 0 < 1 - u := by linarith
        have hlog_le : Real.log (1 - u) ≤ 0 := Real.log_nonpos h1u.le (by linarith)
        have hnonneg : 0 ≤ -Real.log (1 - u) / K :=
          div_nonneg (neg_nonneg.mpr hlog_le) hK.le
        have hu1 : u < 1 := by linarith
        refine ⟨?_, hu0, hu1⟩
        rw [Real.coe_toNNReal _ hnonneg, div_le_iff₀ hK]
        have hlog_ge : -(K * t) ≤ Real.log (1 - u) :=
          (Real.le_log_iff_exp_le h1u).mpr (by linarith)
        linarith
    have hexp_le1 : Real.exp (-(K * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hvol : volume (Icc 0 (1 - Real.exp (-(K * t)))) =
        ENNReal.ofReal (1 - Real.exp (-(K * t))) := by
      rw [Real.volume_Icc, sub_zero]
    have hIic : expMeasure K (Iic t) = ENNReal.ofReal (1 - Real.exp (-(K * t))) := by
      have hcompl : (Iic t)ᶜ = Ioi t := compl_Iic
      have hsum : expMeasure K (Iic t) + expMeasure K (Ioi t) = 1 := by
        rw [← hcompl, measure_add_measure_compl measurableSet_Iic, measure_univ]
      have hIoi : expMeasure K (Ioi t) = ENNReal.ofReal (Real.exp (-(K * t))) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top (expMeasure K) (Ioi t))]
        change ENNReal.ofReal ((expMeasure K).real (Ioi t)) = ENNReal.ofReal (Real.exp (-(K * t)))
        rw [TauCeti.Probability.measureReal_Ioi_expMeasure hK t, ite_eq_left ht0]
      have hsub := ENNReal.eq_sub_of_add_eq (measure_ne_top _ _) hsum
      rw [hsub, hIoi, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_pos _).le]
    rw [hpre, hvol, hIic]

private theorem ode_eqOn_Icc_of_hasDerivWithinAt {T L : ℝ} (hT : 0 ≤ T)
    {f g f' g' : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc 0 T)) (hg_cont : ContinuousOn g (Icc 0 T))
    (hf' : ∀ t ∈ Ioo 0 T, HasDerivWithinAt f (f' t) (Ioo 0 T) t)
    (hg' : ∀ t ∈ Ioo 0 T, HasDerivWithinAt g (g' t) (Ioo 0 T) t)
    (hlip : ∀ t ∈ Ioo 0 T, |f' t - g' t| ≤ L * |f t - g t|) (h0 : f 0 = g 0) :
    EqOn f g (Icc 0 T) := by
  let E : ℝ → ℝ := fun t ↦ Real.exp (-2 * L * t) * (f t - g t) ^ 2
  have hE_cont : ContinuousOn E (Icc 0 T) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      ((hf_cont.sub hg_cont).pow 2)
  have hE_deriv : ∀ t ∈ interior (Icc 0 T),
      HasDerivWithinAt E
        (Real.exp (-2 * L * t) * (2 * (f t - g t) * (f' t - g' t) - 2 * L * (f t - g t) ^ 2))
        (interior (Icc 0 T)) t := fun t ht ↦ by
    rw [interior_Icc] at ht ⊢
    have hd_exp : HasDerivWithinAt (fun x : ℝ ↦ Real.exp (-2 * L * x))
        ((-2 * L) * Real.exp (-2 * L * t)) (Ioo 0 T) t :=
      (((hasDerivAt_id' t).const_mul (-2 * L)).exp).hasDerivWithinAt.congr_deriv (by ring)
    have hd_diff : HasDerivWithinAt (fun x ↦ f x - g x) (f' t - g' t) (Ioo 0 T) t :=
      (hf' t ht).sub (hg' t ht)
    have hd_sq : HasDerivWithinAt (fun x ↦ (f x - g x) ^ 2)
        (2 * (f t - g t) * (f' t - g' t)) (Ioo 0 T) t :=
      (hd_diff.pow 2).congr_deriv (by ring)
    exact (hd_exp.mul hd_sq).congr_deriv (by ring)
  have hE_nonpos : ∀ t ∈ interior (Icc 0 T),
      Real.exp (-2 * L * t) * (2 * (f t - g t) * (f' t - g' t) - 2 * L * (f t - g t) ^ 2) ≤ 0 := by
    intro t ht
    rw [interior_Icc] at ht
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    have h1 : 2 * (f t - g t) * (f' t - g' t) ≤ 2 * |f t - g t| * |f' t - g' t| := by
      calc 2 * (f t - g t) * (f' t - g' t)
          ≤ |2 * (f t - g t) * (f' t - g' t)| := le_abs_self _
        _ = 2 * |f t - g t| * |f' t - g' t| := by
            rw [abs_mul, abs_mul, abs_of_pos two_pos]
    have h2 : 2 * |f t - g t| * |f' t - g' t| ≤ 2 * L * (f t - g t) ^ 2 := by
      calc 2 * |f t - g t| * |f' t - g' t|
          ≤ 2 * |f t - g t| * (L * |f t - g t|) :=
            mul_le_mul_of_nonneg_left (hlip t ht) (mul_nonneg two_pos.le (abs_nonneg _))
        _ = 2 * L * (f t - g t) ^ 2 := by rw [← sq_abs (f t - g t)]; ring
    linarith
  have hanti : AntitoneOn E (Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hE_cont hE_deriv hE_nonpos
  intro t ht
  have hE_le : E t ≤ E 0 := hanti (left_mem_Icc.mpr hT) ht ht.1
  have hE0 : E 0 = 0 := by simp [E, h0]
  rw [hE0] at hE_le
  have hsq : (f t - g t) ^ 2 ≤ 0 :=
    (mul_nonpos_iff.mp hE_le).elim (fun ⟨_, h⟩ ↦ h)
      (fun ⟨h, _⟩ ↦ absurd h (Real.exp_pos _).not_ge)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))

/-- Exact identification of the continuous-time Bellman–Harris Markov generating function
`bhPGF (offspringLaw β) (nnrealExpMeasure K) u s` with `mbpPGF β K u s` on `|s| ≤ 1` via
backward Kolmogorov ODE uniqueness. -/
theorem bhPGF_offspringLaw_nnrealExpMeasure {β K : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hK : 0 < K) (u : ℝ≥0) {s : ℝ} (hs : |s| ≤ 1) :
    ProbabilityTheory.bhPGF (offspringLaw β hβ0 hβ1)
      (TauCeti.Probability.nnrealExpMeasure K) u s = mbpPGF β K (u : ℝ) s := by
  let ν := offspringLaw β hβ0 hβ1
  let μ := TauCeti.Probability.nnrealExpMeasure K
  let _ := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hK
  let f : ℝ → ℝ := fun t ↦ ProbabilityTheory.bhPGF ν μ t.toNNReal s
  let g : ℝ → ℝ := fun t ↦ mbpPGF β K t s
  have hf_cont : Continuous f := ProbabilityTheory.continuous_bhPGF_nnrealExpMeasure ν hK hs
  have hg_cont : ContinuousOn g (Icc 0 (u : ℝ)) := fun t ht ↦
    (hasDerivAt_time_mbpPGF hβ0 hK ht.1 (abs_le.mp hs).2).continuousAt.continuousWithinAt
  have hf' : ∀ t ∈ Ioo 0 (u : ℝ),
      HasDerivWithinAt f (K * (TauCeti.Probability.pgf id ν (f t) - f t))
        (Ioo 0 (u : ℝ)) t := fun t ht ↦
    (ProbabilityTheory.hasDerivAt_bhPGF_nnrealExpMeasure ν hK hs ht.1).hasDerivWithinAt
  have hg' : ∀ t ∈ Ioo 0 (u : ℝ),
      HasDerivWithinAt g (K * (TauCeti.Probability.pgf id ν (g t) - g t))
        (Ioo 0 (u : ℝ)) t := fun t ht ↦ by
    have hgt_mem : g t ∈ Icc (-1) 1 := mbpPGF_mem_Icc hβ0 hK ht.1.le (abs_le.mp hs)
    have hpgf : TauCeti.Probability.pgf id ν (g t) = offspringPGF β (g t) :=
      pgf_offspringLaw hβ0 hβ1 (abs_le.mpr hgt_mem)
    have hrhs : K * (TauCeti.Probability.pgf id ν (g t) - g t) =
        K / (1 + β) * (1 - g t) ^ (1 + β) := by
      rw [hpgf, offspringPGF_def]; ring
    rw [hrhs]
    exact (hasDerivAt_time_mbpPGF hβ0 hK ht.1.le (abs_le.mp hs).2).hasDerivWithinAt
  have h0 : f 0 = g 0 := by
    have hμ0 : μ {0} = 0 := measure_singleton 0
    have hf0 : f 0 = s := by
      simpa [f] using ProbabilityTheory.bhPGF_zero_of_null_zero ν μ hμ0 hs
    rw [hf0, show g 0 = s from mbpPGF_zero_time β K s]
  have hlip : ∀ t ∈ Ioo 0 (u : ℝ),
      |K * (TauCeti.Probability.pgf id ν (f t) - f t) -
        K * (TauCeti.Probability.pgf id ν (g t) - g t)| ≤
        (K * (ProbabilityTheory.offspringMean ν + 1)) * |f t - g t| := fun t ht ↦ by
    have hf_le : |f t| ≤ 1 := ProbabilityTheory.abs_bhPGF_le_one ν μ _ hs
    have hg_le : |g t| ≤ 1 := abs_mbpPGF_le_one hβ0 hK ht.1.le (abs_le.mp hs)
    have hdiff : K * (TauCeti.Probability.pgf id ν (f t) - f t) -
        K * (TauCeti.Probability.pgf id ν (g t) - g t) =
        K * ((TauCeti.Probability.pgf id ν (f t) - TauCeti.Probability.pgf id ν (g t)) -
          (f t - g t)) := by ring
    rw [hdiff, abs_mul, abs_of_pos hK]
    calc
      K * |(TauCeti.Probability.pgf id ν (f t) - TauCeti.Probability.pgf id ν (g t)) -
            (f t - g t)|
          ≤ K * (|TauCeti.Probability.pgf id ν (f t) - TauCeti.Probability.pgf id ν (g t)| +
              |f t - g t|) := mul_le_mul_of_nonneg_left (abs_sub _ _) hK.le
      _ ≤ K * (ProbabilityTheory.offspringMean ν * |f t - g t| + |f t - g t|) := by
          gcongr; exact ProbabilityTheory.abs_pgf_sub_pgf_le ν hf_le hg_le
      _ = K * (ProbabilityTheory.offspringMean ν + 1) * |f t - g t| := by ring
  have heq := ode_eqOn_Icc_of_hasDerivWithinAt u.coe_nonneg hf_cont.continuousOn hg_cont
    hf' hg' hlip h0 (right_mem_Icc.mpr u.coe_nonneg)
  simpa only [f, g, Real.toNNReal_coe] using heq

/-- Pushing the Bellman–Harris Markov tree measure
`bhTreeMeasure (offspringLaw β) (nnrealExpMeasure K)` forward by `bhPopSize · u` yields
`mbpLaw β K ... u`. -/
theorem hasLaw_bhPopSize_offspringLaw_nnrealExpMeasure {β K : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hK : 0 < K) (u : ℝ≥0) :
    HasLaw (fun tr : List ℕ → ℕ × ℝ≥0 ↦ ProbabilityTheory.bhPopSize tr u)
      (mbpLaw β K hβ0 hβ1 hK (u : ℝ) u.coe_nonneg)
      (ProbabilityTheory.bhTreeMeasure (offspringLaw β hβ0 hβ1)
        (TauCeti.Probability.nnrealExpMeasure K)) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hK
  have hm := ProbabilityTheory.measurable_bhPopSize u
  let P := ProbabilityTheory.bhTreeMeasure (offspringLaw β hβ0 hβ1)
    (TauCeti.Probability.nnrealExpMeasure K)
  let _ := P.isFiniteMeasure_map (fun tr ↦ ProbabilityTheory.bhPopSize tr u)
  refine ⟨hm.aemeasurable, TauCeti.Probability.measure_eq_of_pgf_eqOn fun s hs ↦ ?_⟩
  have hs_Icc : s ∈ Icc (-1) 1 := ⟨hs.1.le, hs.2.le⟩
  rw [TauCeti.Probability.pgf_map hm.aemeasurable,
    ← ProbabilityTheory.bhPGF_def,
    bhPGF_offspringLaw_nnrealExpMeasure hβ0 hβ1 hK u (abs_le.mpr hs_Icc),
    pgf_mbpLaw hβ0 hβ1 hK u.coe_nonneg hs_Icc]

/-- Nodewise Ulam–Harris tree realization sending a configuration of uniform $[0, 1)^2$ seed pairs
`z : List ℕ → ℝ × ℝ` to offspring counts sampled from `offspringPMF β` and exponential lifetimes
sampled from `nnrealExpMeasure K`. -/
@[nolint defsWithUnderscore]
def mbpTreeConfig (β K : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (_hK : 0 < K)
    (z : List ℕ → ℝ × ℝ) : List ℕ → ℕ × ℝ≥0 :=
  fun v ↦ (natQuantile (offspringPMF β hβ0 hβ1) (z v).1, expQuantile K (z v).2)

/-- Definitional unfolding of `mbpTreeConfig`. -/
theorem mbpTreeConfig_def (β K : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hK : 0 < K)
    (z : List ℕ → ℝ × ℝ) (v : List ℕ) :
    mbpTreeConfig β K hβ0 hβ1 hK z v =
      (natQuantile (offspringPMF β hβ0 hβ1) (z v).1, expQuantile K (z v).2) := (rfl)

/-- Measurability of `mbpTreeConfig`. -/
@[fun_prop]
theorem measurable_mbpTreeConfig (β K : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hK : 0 < K) :
    Measurable (mbpTreeConfig β K hβ0 hβ1 hK) :=
  measurable_pi_iff.mpr fun v ↦
    ((measurable_natQuantile _).comp (measurable_fst.comp (measurable_pi_apply v))).prodMk
      ((measurable_expQuantile K).comp (measurable_snd.comp (measurable_pi_apply v)))

/-- Pushing i.i.d. uniform $[0, 1)^2$ node seeds forward by `mbpTreeConfig` yields the
canonical Bellman–Harris Markov tree measure `bhTreeMeasure (offspringLaw β) (nnrealExpMeasure K)`.
-/
theorem hasLaw_mbpTreeConfig (β K : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hK : 0 < K) :
    HasLaw (mbpTreeConfig β K hβ0 hβ1 hK)
      (ProbabilityTheory.bhTreeMeasure (offspringLaw β hβ0 hβ1)
        (TauCeti.Probability.nnrealExpMeasure K))
      (Measure.infinitePi fun _ : List ℕ ↦
        (volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict (Ico (0 : ℝ) 1))) := by
  change HasLaw (mbpTreeConfig β K hβ0 hβ1 hK)
    (ProbabilityTheory.bhTreeMeasure (offspringLaw β hβ0 hβ1)
      (TauCeti.Probability.nnrealExpMeasure K))
    treeSeedMeasure
  let _ := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hK
  refine ⟨(measurable_mbpTreeConfig β K hβ0 hβ1 hK).aemeasurable, ?_⟩
  have hcoord :
      MeasurePreserving
        (fun p : ℝ × ℝ ↦ (natQuantile (offspringPMF β hβ0 hβ1) p.1, expQuantile K p.2))
        unitUniformProdMeasure
        ((offspringLaw β hβ0 hβ1).prod (TauCeti.Probability.nnrealExpMeasure K)) := by
    have h1 : MeasurePreserving (natQuantile (offspringPMF β hβ0 hβ1))
        unitUniformMeasure (offspringLaw β hβ0 hβ1) := by
      refine ⟨measurable_natQuantile _, ?_⟩
      rw [unitUniformMeasure, offspringLaw_def]
      exact (hasLaw_natQuantile _).map_eq
    have h2 : MeasurePreserving (expQuantile K) unitUniformMeasure
        (TauCeti.Probability.nnrealExpMeasure K) := by
      refine ⟨measurable_expQuantile K, ?_⟩
      rw [unitUniformMeasure]
      exact (hasLaw_expQuantile hK).map_eq
    exact h1.prod h2
  rw [treeSeedMeasure, ProbabilityTheory.bhTreeMeasure_def,
    show mbpTreeConfig β K hβ0 hβ1 hK = fun z v ↦
        (natQuantile (offspringPMF β hβ0 hβ1) (z v).1, expQuantile K (z v).2) from rfl,
    Measure.infinitePi_map_pi (fun _ : List ℕ ↦ unitUniformProdMeasure)
      (f := fun _ p ↦ (natQuantile (offspringPMF β hβ0 hβ1) p.1, expQuantile K p.2))
      (fun _ ↦ ((measurable_natQuantile _).comp measurable_fst).prodMk
        ((measurable_expQuantile K).comp measurable_snd))]
  simp_rw [hcoord.map_eq]

/-- The $(i, j)$-th continuous-time Markov branching Ulam–Harris tree realized on `ModelSpace`
from the seed tree $\omega_{2,2}(i, j)$. -/
@[nolint defsWithUnderscore]
def mbpTree (β K : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hK : 0 < K) (i j : ℕ)
    (ω : ModelSpace) : List ℕ → ℕ × ℝ≥0 :=
  mbpTreeConfig β K hβ0 hβ1 hK (ω.2.2 (i, j))

/-- Definitional unfolding of `mbpTree`. -/
theorem mbpTree_def (β K : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hK : 0 < K) (i j : ℕ)
    (ω : ModelSpace) :
    mbpTree β K hβ0 hβ1 hK i j ω = mbpTreeConfig β K hβ0 hβ1 hK (ω.2.2 (i, j)) := (rfl)

/-- Measurability of `mbpTree`. -/
@[fun_prop]
theorem measurable_mbpTree (β K : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hK : 0 < K) (i j : ℕ) :
    Measurable (mbpTree β K hβ0 hβ1 hK i j) :=
  (measurable_mbpTreeConfig β K hβ0 hβ1 hK).comp
    ((measurable_pi_apply (i, j)).comp (measurable_snd.comp measurable_snd))

private theorem hasLaw_seed_eval {θ γ : ℝ} (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (ij : ℕ × ℕ) :
    HasLaw (fun ω : ModelSpace ↦ ω.2.2 ij) treeSeedMeasure
      (modelMeasure θ γ hθ hγ0 hγ1) := by
  have hm2 : Measurable fun ω : ModelSpace ↦ ω.2.2 := measurable_snd.comp measurable_snd
  have hm : Measurable fun ω : ModelSpace ↦ ω.2.2 ij := (measurable_pi_apply ij).comp hm2
  refine ⟨hm.aemeasurable, ?_⟩
  have hcomp : (fun ω : ModelSpace ↦ ω.2.2 ij) =
      (fun z : ℕ × ℕ → (List ℕ → ℝ × ℝ) ↦ z ij) ∘ (fun ω : ModelSpace ↦ ω.2.2) := rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_apply ij) hm2, map_snd_snd_modelMeasure hθ hγ0 hγ1]
  change (Measure.infinitePi fun _ : ℕ × ℕ ↦ treeSeedMeasure).map (fun z ↦ z ij) =
    treeSeedMeasure
  exact Measure.infinitePi_map_eval _ ij

/-- Each `mbpTree β K ... i j` has the canonical Bellman–Harris Markov tree law
`bhTreeMeasure (offspringLaw β) (nnrealExpMeasure K)` under `modelMeasure`. -/
theorem hasLaw_mbpTree {θ γ β K : ℝ} (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hK : 0 < K) (i j : ℕ) :
    HasLaw (mbpTree β K hβ0 hβ1 hK i j)
      (ProbabilityTheory.bhTreeMeasure (offspringLaw β hβ0 hβ1)
        (TauCeti.Probability.nnrealExpMeasure K))
      (modelMeasure θ γ hθ hγ0 hγ1) :=
  (hasLaw_mbpTreeConfig β K hβ0 hβ1 hK).comp (hasLaw_seed_eval hθ hγ0 hγ1 (i, j))

/-- The branching trees `(mbpTree β K ... i j)_{(i, j) ∈ ℕ × ℕ}` are mutually independent under
`modelMeasure`. -/
theorem iIndepFun_mbpTree {θ γ β K : ℝ} (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hK : 0 < K) :
    iIndepFun (fun ij : ℕ × ℕ ↦ mbpTree β K hβ0 hβ1 hK ij.1 ij.2)
      (modelMeasure θ γ hθ hγ0 hγ1) := by
  have hind_seed : iIndepFun (fun (ij : ℕ × ℕ) (z : ℕ × ℕ → (List ℕ → ℝ × ℝ)) ↦
      mbpTreeConfig β K hβ0 hβ1 hK (z ij)) seedSeqMeasure := by
    have heval : iIndepFun (fun (ij : ℕ × ℕ) (z : ℕ × ℕ → (List ℕ → ℝ × ℝ)) ↦ z ij)
        seedSeqMeasure := by
      change iIndepFun (fun (ij : ℕ × ℕ) (z : ℕ × ℕ → (List ℕ → ℝ × ℝ)) ↦ z ij)
        (Measure.infinitePi fun _ : ℕ × ℕ ↦ treeSeedMeasure)
      exact TauCeti.Probability.iIndepFun_eval_infinitePi _
    exact heval.comp (fun _ ↦ mbpTreeConfig β K hβ0 hβ1 hK)
      fun _ ↦ measurable_mbpTreeConfig β K hβ0 hβ1 hK
  exact iIndepFun_precomp_map (π := fun ω : ModelSpace ↦ ω.2.2)
    (measurable_snd.comp measurable_snd) (map_snd_snd_modelMeasure hθ hγ0 hγ1)
    (fun ij ↦ (measurable_mbpTreeConfig β K hβ0 hβ1 hK).comp (measurable_pi_apply ij)) hind_seed

/-- The $(i, j)$-th single-ancestor continuous-time Markov branching process copy $X_{i,j}(u)$
evaluated at nonnegative age $u \in \mathbb{R}_{\ge 0}$, realized as the live population count
`bhPopSize` of the Ulam–Harris tree `mbpTree β K ... i j ω`. -/
@[nolint defsWithUnderscore]
def mbpCopy (β K : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hK : 0 < K) (i j : ℕ) (u : ℝ≥0)
    (ω : ModelSpace) : ℕ :=
  ProbabilityTheory.bhPopSize (mbpTree β K hβ0 hβ1 hK i j ω) u

/-- Definitional unfolding of `mbpCopy`. -/
theorem mbpCopy_def (β K : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hK : 0 < K) (i j : ℕ) (u : ℝ≥0)
    (ω : ModelSpace) :
    mbpCopy β K hβ0 hβ1 hK i j u ω =
      ProbabilityTheory.bhPopSize (mbpTree β K hβ0 hβ1 hK i j ω) u := (rfl)

/-- Joint measurability of $(u, \omega) \mapsto X_{i,j}(u)(\omega)$ on
$\mathbb{R}_{\ge 0} \times \mathrm{ModelSpace}$. -/
theorem measurable_mbpCopy_uncurry (β K : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hK : 0 < K)
    (i j : ℕ) :
    Measurable fun p : ℝ≥0 × ModelSpace ↦ mbpCopy β K hβ0 hβ1 hK i j p.1 p.2 := by
  have hg : Measurable fun p : ℝ≥0 × ModelSpace ↦ (mbpTree β K hβ0 hβ1 hK i j p.2, p.1) :=
    ((measurable_mbpTree β K hβ0 hβ1 hK i j).comp measurable_snd).prodMk measurable_fst
  have hm := ProbabilityTheory.measurable_uncurry_bhPopSize.comp hg
  simpa only [Function.comp_def, mbpCopy_def] using hm

/-- Sample-space measurability of `mbpCopy` at any fixed age $u \in \mathbb{R}_{\ge 0}$. -/
@[fun_prop]
theorem measurable_mbpCopy (β K : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hK : 0 < K) (i j : ℕ)
    (u : ℝ≥0) : Measurable (mbpCopy β K hβ0 hβ1 hK i j u) := by
  have hg : Measurable fun ω : ModelSpace ↦ (u, ω) :=
    (measurable_const (a := u)).prodMk measurable_id
  have hm := (measurable_mbpCopy_uncurry β K hβ0 hβ1 hK i j).comp hg
  simpa only [Function.comp_def] using hm

/-- Marginal law of each copy $X_{i,j}(u)$ under `modelMeasure`: `mbpCopy` has law `mbpLaw`. -/
theorem hasLaw_mbpCopy {θ γ β K : ℝ} (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hK : 0 < K) (i j : ℕ) (u : ℝ≥0) :
    HasLaw (mbpCopy β K hβ0 hβ1 hK i j u) (mbpLaw β K hβ0 hβ1 hK (u : ℝ) u.coe_nonneg)
      (modelMeasure θ γ hθ hγ0 hγ1) :=
  (hasLaw_bhPopSize_offspringLaw_nnrealExpMeasure hβ0 hβ1 hK u).comp
    (hasLaw_mbpTree hθ hγ0 hγ1 hβ0 hβ1 hK i j)

/-- Any two copies $X_{i,j}(u)$ and $X_{i',j'}(u)$ at the same age $u$ are identically
distributed under `modelMeasure`. -/
theorem identDistrib_mbpCopy {θ γ β K : ℝ} (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hK : 0 < K) (i j i' j' : ℕ) (u : ℝ≥0) :
    IdentDistrib (mbpCopy β K hβ0 hβ1 hK i j u) (mbpCopy β K hβ0 hβ1 hK i' j' u)
      (modelMeasure θ γ hθ hγ0 hγ1) (modelMeasure θ γ hθ hγ0 hγ1) :=
  (hasLaw_mbpCopy hθ hγ0 hγ1 hβ0 hβ1 hK i j u).identDistrib
    (hasLaw_mbpCopy hθ hγ0 hγ1 hβ0 hβ1 hK i' j' u)

/-- Probability generating function of each branching copy $X_{i,j}(u)$ on $[-1, 1]$:
$\mathbb{E}[s^{X_{i,j}(u)}] = F(u, s)$. -/
theorem pgf_mbpCopy {θ γ β K : ℝ} (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hK : 0 < K) (i j : ℕ) (u : ℝ≥0) {s : ℝ} (hs : s ∈ Icc (-1) 1) :
    TauCeti.Probability.pgf (mbpCopy β K hβ0 hβ1 hK i j u) (modelMeasure θ γ hθ hγ0 hγ1) s =
      mbpPGF β K (u : ℝ) s := by
  rw [TauCeti.Probability.HasLaw.pgf_eq (hasLaw_mbpCopy hθ hγ0 hγ1 hβ0 hβ1 hK i j u),
    pgf_mbpLaw hβ0 hβ1 hK u.coe_nonneg hs]

/-- For any family of deterministic ages $u : \mathbb{N} \times \mathbb{N} \to \mathbb{R}_{\ge 0}$,
the copies $(X_{i,j}(u_{i,j}))_{(i,j) \in \mathbb{N} \times \mathbb{N}}$ are mutually independent
under `modelMeasure`. -/
theorem iIndepFun_mbpCopy {θ γ β K : ℝ} (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hK : 0 < K) (u : ℕ × ℕ → ℝ≥0) :
    iIndepFun (fun ij : ℕ × ℕ ↦ mbpCopy β K hβ0 hβ1 hK ij.1 ij.2 (u ij))
      (modelMeasure θ γ hθ hγ0 hγ1) :=
  (iIndepFun_mbpTree hθ hγ0 hγ1 hβ0 hβ1 hK).comp
    (fun ij tr ↦ ProbabilityTheory.bhPopSize tr (u ij))
    fun ij ↦ ProbabilityTheory.measurable_bhPopSize (u ij)

/-- Almost surely under `modelMeasure`, the branching tree `mbpTree β K ... i j ω` is
nonexplosive at all ages $u \ge 0$. -/
theorem ae_forall_mbpTree_nonexplosive {θ γ β K : ℝ} (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hK : 0 < K) (i j : ℕ) :
    ∀ᵐ ω ∂modelMeasure θ γ hθ hγ0 hγ1,
      ∀ u : ℝ≥0, ProbabilityTheory.bhPopCount (mbpTree β K hβ0 hβ1 hK i j ω) u < ⊤ := by
  let _ := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hK
  have h0 : ProbabilityTheory.offspringMean (offspringLaw β hβ0 hβ1) *
      (TauCeti.Probability.nnrealExpMeasure K).real {0} < 1 := by
    simp [measureReal_def]
  have hae := ProbabilityTheory.ae_forall_bhPopCount_lt_top
    (offspringLaw β hβ0 hβ1) (TauCeti.Probability.nnrealExpMeasure K) h0
  rw [← (hasLaw_mbpTree hθ hγ0 hγ1 hβ0 hβ1 hK i j).map_eq] at hae
  exact ae_of_ae_map (measurable_mbpTree β K hβ0 hβ1 hK i j).aemeasurable hae

/-- Almost surely under `modelMeasure`, every sample path $u \mapsto X_{i,j}(u)(\omega)$ is
right-continuous (càdlàg) at all ages $u \ge 0$. -/
theorem ae_continuousWithinAt_mbpCopy_Ici {θ γ β K : ℝ} (hθ : 0 < θ) (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hK : 0 < K) (i j : ℕ) :
    ∀ᵐ ω ∂modelMeasure θ γ hθ hγ0 hγ1,
      ∀ u : ℝ≥0, ContinuousWithinAt (fun t ↦ mbpCopy β K hβ0 hβ1 hK i j t ω) (Ici u) u := by
  let _ := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hK
  have h0 : ProbabilityTheory.offspringMean (offspringLaw β hβ0 hβ1) *
      (TauCeti.Probability.nnrealExpMeasure K).real {0} < 1 := by
    simp [measureReal_def]
  have hae := ProbabilityTheory.ae_continuousWithinAt_bhPopSize_Ici
    (offspringLaw β hβ0 hβ1) (TauCeti.Probability.nnrealExpMeasure K) h0
  rw [← (hasLaw_mbpTree hθ hγ0 hγ1 hβ0 hβ1 hK i j).map_eq] at hae
  exact ae_of_ae_map (measurable_mbpTree β K hβ0 hβ1 hK i j).aemeasurable hae

/-- The continuous-time Markov branching process with homogeneous discrete-stable immigration:
$Y(t) = \sum_{i=1}^{N(t)} \sum_{j=1}^{I_i} X_{i,j}(t - \tau_i)$. -/
@[nolint defsWithUnderscore]
def branchingImmProcess (β K : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hK : 0 < K) (t : ℝ≥0)
    (ω : ModelSpace) : ℕ :=
  ∑ i ∈ Finset.Icc 1 (arrivalCount t ω),
    ∑ j ∈ Finset.Icc 1 (immigrantBatch i ω),
      mbpCopy β K hβ0 hβ1 hK i j (t - arrivalTime i ω) ω

/-- Definitional unfolding of `branchingImmProcess`. -/
theorem branchingImmProcess_def (β K : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hK : 0 < K) (t : ℝ≥0)
    (ω : ModelSpace) :
    branchingImmProcess β K hβ0 hβ1 hK t ω =
      ∑ i ∈ Finset.Icc 1 (arrivalCount t ω),
        ∑ j ∈ Finset.Icc 1 (immigrantBatch i ω),
          mbpCopy β K hβ0 hβ1 hK i j (t - arrivalTime i ω) ω := (rfl)

/-- Measurability of `branchingImmProcess` at every time $t \in \mathbb{R}_{\ge 0}$. -/
@[fun_prop]
theorem measurable_branchingImmProcess (β K : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hK : 0 < K)
    (t : ℝ≥0) : Measurable (branchingImmProcess β K hβ0 hβ1 hK t) := by
  have hfun : branchingImmProcess β K hβ0 hβ1 hK t =
      fun ω ↦ ∑ i ∈ Finset.Icc 1 (arrivalCount t ω),
        ∑ j ∈ Finset.Icc 1 (immigrantBatch i ω),
          mbpCopy β K hβ0 hβ1 hK i j (t - arrivalTime i ω) ω := by
    ext ω; exact branchingImmProcess_def β K hβ0 hβ1 hK t ω
  rw [hfun]
  refine measurable_comp_nat
    (g := fun n ω ↦ ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 (immigrantBatch i ω),
      mbpCopy β K hβ0 hβ1 hK i j (t - arrivalTime i ω) ω)
    (measurable_arrivalCount t) fun n ↦ ?_
  refine Finset.measurable_fun_sum (Finset.Icc 1 n) fun i _ ↦ ?_
  refine measurable_comp_nat
    (g := fun m ω ↦ ∑ j ∈ Finset.Icc 1 m,
      mbpCopy β K hβ0 hβ1 hK i j (t - arrivalTime i ω) ω)
    (measurable_immigrantBatch i) fun m ↦ ?_
  refine Finset.measurable_fun_sum (Finset.Icc 1 m) fun j _ ↦ ?_
  have hg : Measurable fun ω : ModelSpace ↦ (t - arrivalTime i ω, ω) :=
    (measurable_const.sub (measurable_arrivalTime i)).prodMk measurable_id
  simpa only [Function.comp_def] using (measurable_mbpCopy_uncurry β K hβ0 hβ1 hK i j).comp hg

/-- Whenever $T_0(\omega) > 0$, the population process starts at $Y(0)(\omega) = 0$. -/
theorem branchingImmProcess_zero_time_of_pos (β K : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hK : 0 < K)
    {ω : ModelSpace} (h0 : 0 < interarrival 0 ω) :
    branchingImmProcess β K hβ0 hβ1 hK 0 ω = 0 := by
  simp [branchingImmProcess_def, arrivalCount_zero_of_pos h0]

/-- Almost surely under `modelMeasure`, $Y(0) = 0$. -/
theorem ae_branchingImmProcess_zero_time {θ γ β K : ℝ} (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hK : 0 < K) :
    ∀ᵐ ω ∂modelMeasure θ γ hθ hγ0 hγ1, branchingImmProcess β K hβ0 hβ1 hK 0 ω = 0 := by
  filter_upwards [ae_interarrival_pos hθ hγ0 hγ1] with ω hω
  exact branchingImmProcess_zero_time_of_pos β K hβ0 hβ1 hK (hω 0)

/-- At time $t = 0$, the population size $Y(0)$ has the Dirac law $\delta_0$ under `modelMeasure`.
-/
theorem hasLaw_branchingImmProcess_zero_time {θ γ β K : ℝ} (hθ : 0 < θ) (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hK : 0 < K) :
    HasLaw (branchingImmProcess β K hβ0 hβ1 hK 0) (Measure.dirac 0)
      (modelMeasure θ γ hθ hγ0 hγ1) := by
  have hconst : HasLaw (fun _ : ModelSpace ↦ (0 : ℕ)) (Measure.dirac 0)
      (modelMeasure θ γ hθ hγ0 hγ1) := ⟨measurable_const.aemeasurable, by simp⟩
  exact hconst.congr (ae_branchingImmProcess_zero_time hθ hγ0 hγ1 hβ0 hβ1 hK)

/-- Initial generating-function value $\mathbb{E}[s^{Y(0)}] = 1$ at $t = 0$ for all
$s \in \mathbb{R}$. -/
@[simp, grind =]
theorem pgf_branchingImmProcess_zero_time {θ γ β K : ℝ} (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hK : 0 < K) (s : ℝ) :
    TauCeti.Probability.pgf (branchingImmProcess β K hβ0 hβ1 hK 0)
      (modelMeasure θ γ hθ hγ0 hγ1) s = 1 := by
  rw [TauCeti.Probability.HasLaw.pgf_eq
    (hasLaw_branchingImmProcess_zero_time hθ hγ0 hγ1 hβ0 hβ1 hK), TauCeti.Probability.pgf_def]
  simp

end QuantileAndBranching


end Papers.arxiv_2503_23180

end

end
