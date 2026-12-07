module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yves Le Jan, "Loop clusters on complete
   graphs", arXiv:2504.16976 (v2), https://arxiv.org/abs/2504.16976. Original copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_16976.NormalizedLoopMeasure

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Conditional Vertex Coverage and Macroscopic Clusters (`> n^(1 - ε)`)

Macroscopic loop-cluster existence and intended-domain non-vacuity theorems in Lean with standard
axioms for Poisson ensembles of Markov loops on complete graphs `K_n` with unit conductances and
constant killing rate `κ > 0`:

1. **Conditional vertex coverage and existence of clusters of size `> n^(1 - ε)`**
   (`integral_card_vertices_length_eq`, `condExp_card_vertices_length_eq`,
   `condExp_card_vertices_two_two_ne_iidFormula`, `tendsto_prob_exists_large_cluster`): exact
   conditional expectation of the number of distinct vertices visited by a loop of length `k` via
   induced-subgraph spatial restriction to `Finset.univ.erase v`, finite-`n` discrepancy with the
   i.i.d.-vertex formula at `(n, k) = (2, 2)`, Markov self-intersection control on intermediate
   scales, Poisson void decay, and convergence `P(∃ B ∈ C_α, n^(1 - ε) < |B|) → 1` for every
   `α > 0`, `κ > 0`, and `0 < ε < 1`.
2. **Intended-domain benchmark non-vacuity** (`completeGraph_benchmark_nonvacuous`,
   `completeGraph_largeCluster_benchmark_nonvacuous`): joint verification on `K_4` (`n = 4`,
   `α = 1`, `κ = 1`, `ε = 1 / 2`) of graph connectivity, positive Green determinant, positive
   total loop mass, and strictly non-degenerate cluster probabilities in `(0, 1)`.

## Main declarations

* `Papers.«arxiv-2504.16976».integral_card_vertices_length_eq`,
  `Papers.«arxiv-2504.16976».condExp_card_vertices_length_eq`,
  `Papers.«arxiv-2504.16976».condExp_normalizedCompleteLoopMeasure_eq`,
  `Papers.«arxiv-2504.16976».completeLoopMeasure_length_eq_pos_of_three_le`,
  `Papers.«arxiv-2504.16976».condExp_card_vertices_two_two_ne_iidFormula`,
  `Papers.«arxiv-2504.16976».tendsto_prob_exists_large_cluster`.
* `Papers.«arxiv-2504.16976».completeGraph_benchmark_nonvacuous`,
  `Papers.«arxiv-2504.16976».completeGraph_largeCluster_benchmark_nonvacuous`.

## Source correspondence

Corresponds to Section 4 of `completeloops3-1.tex`
(`arXiv:2504.16976v2`, lines 249–276):
* Lines 251–255 (Proposition 6): asymptotic probability `1` of the existence of a cluster of size
  larger than `n^(1 - ε)` for every `0 < ε < 1`.
* Lines 263–268: conditional vertex-coverage expectation given loop length, Markov self-intersection
  bound, and deduction of Proposition 6 from single-loop vertex coverage.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat Topology Matrix

namespace Papers.arxiv_2504_16976

private lemma measureReal_le_one_of_prob {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (s : Set Ω) : μ.real s ≤ 1 := by
  calc
    μ.real s ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ s)
    _ = 1 := probReal_univ

/-! ### 3. Conditional Vertex Coverage and Existence of Clusters of Size `> n^(1 - ε)` -/

section LargeClusters

private lemma integrable_sum_indicator_const {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (S : Finset ι) {E : ι → Set Ω} (hE : ∀ i ∈ S, MeasurableSet (E i)) :
    Integrable (fun ω ↦ ∑ i ∈ S, (E i).indicator (fun _ ↦ (1 : ℝ)) ω) μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i₀ S hi₀ ih =>
    simp_rw [Finset.sum_insert hi₀]
    exact ((integrable_const (1 : ℝ)).indicator (hE i₀ (Finset.mem_insert_self i₀ S))).add
      (ih fun i hi ↦ hE i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_indicator_const {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (S : Finset ι) {E : ι → Set Ω} (hE : ∀ i ∈ S, MeasurableSet (E i)) :
    ∫ ω, (∑ i ∈ S, (E i).indicator (fun _ ↦ (1 : ℝ)) ω) ∂μ = ∑ i ∈ S, μ.real (E i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i₀ S hi₀ ih =>
    have hm₀ : MeasurableSet (E i₀) := hE i₀ (Finset.mem_insert_self i₀ S)
    have hmS : ∀ i ∈ S, MeasurableSet (E i) := fun i hi ↦ hE i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert hi₀]
    rw [integral_add ((integrable_const (1 : ℝ)).indicator hm₀)
      (integrable_sum_indicator_const S hmS), ih hmS]
    congr 1
    exact integral_indicator_one hm₀

private lemma loopMeasure_length_eq_and_notMem_vertices {n : ℕ} (hn : 2 ≤ n) {κ : ℝ} (hκ : 0 < κ)
    {k : ℕ} (hk : 2 ≤ k) (v : Fin n) :
    (completeLoopMeasure n κ {ξ | ξ.length = k ∧ v ∉ ξ.vertices}).toReal =
      (((n : ℝ) - 2) ^ k + ((n : ℝ) - 2) * (-1 : ℝ) ^ k) /
        ((k : ℝ) * ((n : ℝ) - 1 + κ) ^ k) := by
  let D : Finset (Fin n) := Finset.univ.erase v
  have hD_card : D.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]
  have _ : Nonempty D := (Finset.card_pos.mp (by omega : 0 < D.card)).to_subtype
  have hset : {ξ : DiscreteLoop (SimpleGraph.completeGraph (Fin n)) |
      ξ.length = k ∧ v ∉ ξ.vertices} =
      {ξ | ξ.length = k} ∩ {ξ | ξ.vertices ⊆ D} := by
    ext ξ
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, D, Finset.subset_erase,
      and_iff_right (Finset.subset_univ _)]
  have hmap := congrArg (fun μ ↦ (μ {ξ | ξ.length = k}).toReal)
    (map_ofInduce_loopMeasure (SimpleGraph.completeGraph (Fin n))
      (unitConductance (Fin n)) (constKilling (Fin n) κ) D)
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    Measure.restrict_apply MeasurableSet.of_discrete] at hmap
  have hpre : DiscreteLoop.ofInduce ⁻¹'
      {ξ : DiscreteLoop (SimpleGraph.completeGraph (Fin n)) | ξ.length = k} =
      {ζ : DiscreteLoop ((SimpleGraph.completeGraph (Fin n)).induce (D : Set (Fin n))) |
        ζ.length = k} := by ext ζ; simp
  rw [hpre] at hmap
  rw [hset, completeLoopMeasure_def, ← hmap]
  change (fun G₁ : SimpleGraph D ↦
      (loopMeasure G₁ (restrictedConductance (unitConductance (Fin n)) D)
        (restrictedKilling (unitConductance (Fin n)) (constKilling (Fin n) κ) D)
        {ζ : DiscreteLoop G₁ | ζ.length = k}).toReal)
    ((SimpleGraph.completeGraph (Fin n)).induce (D : Set (Fin n))) = _
  rw [induce_completeGraph (Fin n) D, restrictedConductance_unitConductance,
    restrictedKilling_constKilling]
  dsimp only
  have hD_real : (D.card : ℝ) = (n : ℝ) - 1 := by
    rw [hD_card, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hκ' : 0 < (Fintype.card (Fin n) : ℝ) - (D.card : ℝ) + κ := by
    rw [Fintype.card_fin, hD_real]; linarith
  rw [loopMeasure_completeGraph_length_eq hκ' (by omega : 1 ≤ k), Fintype.card_coe,
    Fintype.card_fin, hD_real]
  ring_nf

/-- Exact integral of the vertex count `|ξ.vertices|` over loops of length `k` (`2 ≤ k`) under
`completeLoopMeasure n κ` (`2 ≤ n`, `0 < κ`). -/
theorem integral_card_vertices_length_eq {n : ℕ} (hn : 2 ≤ n) {κ : ℝ} (hκ : 0 < κ)
    {k : ℕ} (hk : 2 ≤ k) :
    ∫ ξ in {ξ | ξ.length = k}, (ξ.vertices.card : ℝ) ∂(completeLoopMeasure n κ) =
      (n : ℝ) * ((completeLoopMeasure n κ {ξ | ξ.length = k}).toReal -
        (((n : ℝ) - 2) ^ k + ((n : ℝ) - 2) * (-1 : ℝ) ^ k) /
          ((k : ℝ) * ((n : ℝ) - 1 + κ) ^ k)) := by
  let ν := completeLoopMeasure n κ
  have _ : IsFiniteMeasure ν := isFiniteMeasure_completeLoopMeasure (by omega) hκ
  let L : Set (DiscreteLoop (SimpleGraph.completeGraph (Fin n))) := {ξ | ξ.length = k}
  let μ := ν.restrict L
  let Ev : Fin n → Set (DiscreteLoop (SimpleGraph.completeGraph (Fin n))) :=
    fun v ↦ {ξ | v ∈ ξ.vertices}
  have hcard_fn : (fun ξ : DiscreteLoop (SimpleGraph.completeGraph (Fin n)) ↦
      (ξ.vertices.card : ℝ)) =
      fun ξ ↦ ∑ v : Fin n, (Ev v).indicator (fun _ ↦ (1 : ℝ)) ξ := by
    ext ξ
    have hfilt : ξ.vertices = Finset.univ.filter (fun v : Fin n ↦ v ∈ ξ.vertices) := by
      ext v; simp
    conv_lhs => rw [hfilt]
    rw [Finset.card_filter]
    push_cast
    exact Finset.sum_congr rfl fun v _ ↦ by simp [Ev, Set.indicator_apply]
  change ∫ ξ, (ξ.vertices.card : ℝ) ∂μ = _
  rw [hcard_fn, integral_sum_indicator_const Finset.univ (fun _ _ ↦ MeasurableSet.of_discrete)]
  have hterm : ∀ v ∈ (Finset.univ : Finset (Fin n)),
      μ.real (Ev v) = (completeLoopMeasure n κ L).toReal -
        (((n : ℝ) - 2) ^ k + ((n : ℝ) - 2) * (-1 : ℝ) ^ k) /
          ((k : ℝ) * ((n : ℝ) - 1 + κ) ^ k) := by
    intro v _
    have hrestrict : μ.real (Ev v) = ν.real (L ∩ Ev v) := by
      rw [Measure.real, Measure.real, Measure.restrict_apply MeasurableSet.of_discrete,
        Set.inter_comm]
    have hdiff : L ∩ Ev v = L \ {ξ | ξ.length = k ∧ v ∉ ξ.vertices} := by
      ext ξ
      simp only [L, Ev, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_sdiff, not_and, not_not]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ ↦ h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2 h1⟩⟩
    have hsub : {ξ : DiscreteLoop (SimpleGraph.completeGraph (Fin n)) |
        ξ.length = k ∧ v ∉ ξ.vertices} ⊆ L := fun _ h ↦ h.1
    rw [hrestrict, hdiff, measureReal_sdiff hsub MeasurableSet.of_discrete, Measure.real,
      Measure.real, loopMeasure_length_eq_and_notMem_vertices hn hκ hk v]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- Exact conditional expectation of the number of distinct visited vertices `|ξ.vertices|` given
loop length `ξ.length = k` on `K_n` (`2 ≤ n`, `0 < κ`, `2 ≤ k`, whenever `ν_n({|ξ| = k}) > 0`):
`n * (1 - ((n - 2)^k + (n - 2) (-1)^k) / ((n - 1)^k + (n - 1) (-1)^k))`. -/
theorem condExp_card_vertices_length_eq {n : ℕ} (hn : 2 ≤ n) {κ : ℝ} (hκ : 0 < κ)
    {k : ℕ} (hk : 2 ≤ k)
    (hpos : 0 < (completeLoopMeasure n κ {ξ | ξ.length = k}).toReal) :
    (∫ ξ in {ξ | ξ.length = k}, (ξ.vertices.card : ℝ) ∂(completeLoopMeasure n κ)) /
        (completeLoopMeasure n κ {ξ | ξ.length = k}).toReal =
      (n : ℝ) *
        (1 - (((n : ℝ) - 2) ^ k + ((n : ℝ) - 2) * (-1 : ℝ) ^ k) /
          (((n : ℝ) - 1) ^ k + ((n : ℝ) - 1) * (-1 : ℝ) ^ k)) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hd_pos : 0 < (n : ℝ) - 1 + κ := by linarith
  have hden_pos : 0 < (k : ℝ) * ((n : ℝ) - 1 + κ) ^ k := by positivity
  rw [integral_card_vertices_length_eq hn hκ hk, mul_div_assoc, sub_div, div_self hpos.ne']
  congr 2
  rw [completeLoopMeasure_length_eq (by omega) hκ hk, div_div_div_cancel_right₀ hden_pos.ne']

/-- Conditional expectation of `|ξ.vertices|` given `ξ.length = k` under
`normalizedCompleteLoopMeasure n κ` coincides with the unnormalized ratio under
`completeLoopMeasure n κ` (`2 ≤ n`, `0 < κ`). -/
theorem condExp_normalizedCompleteLoopMeasure_eq {n : ℕ} (hn : 2 ≤ n) {κ : ℝ} (hκ : 0 < κ)
    (k : ℕ) :
    (∫ ξ in {ξ | ξ.length = k}, (ξ.vertices.card : ℝ) ∂(normalizedCompleteLoopMeasure n κ)) /
        (normalizedCompleteLoopMeasure n κ).real {ξ | ξ.length = k} =
      (∫ ξ in {ξ | ξ.length = k}, (ξ.vertices.card : ℝ) ∂(completeLoopMeasure n κ)) /
        (completeLoopMeasure n κ {ξ | ξ.length = k}).toReal := by
  have huniv_pos : 0 < (completeLoopMeasure n κ Set.univ).toReal :=
    completeLoopMeasure_univ_pos hn hκ
  rw [normalizedCompleteLoopMeasure_real_apply n κ, normalizedCompleteLoopMeasure_def,
    Measure.restrict_smul, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, inv_mul_eq_div,
    div_div_div_cancel_right₀ huniv_pos.ne']

/-- Strict positivity of `(completeLoopMeasure n κ {ξ | ξ.length = k}).toReal` for all `3 ≤ n`,
`0 < κ`, and `2 ≤ k`. -/
theorem completeLoopMeasure_length_eq_pos_of_three_le {n : ℕ} (hn : 3 ≤ n) {κ : ℝ} (hκ : 0 < κ)
    {k : ℕ} (hk : 2 ≤ k) :
    0 < (completeLoopMeasure n κ {ξ | ξ.length = k}).toReal := by
  rw [completeLoopMeasure_length_eq (by omega) hκ hk]
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hd_pos : 0 < (n : ℝ) - 1 + κ := by linarith
  have hpow : ((n : ℝ) - 1) ^ 2 ≤ ((n : ℝ) - 1) ^ k := pow_le_pow_right₀ (by linarith) hk
  have hneg1 : -1 ≤ (-1 : ℝ) ^ k := neg_le_of_abs_le (by rw [abs_pow, abs_neg, abs_one, one_pow])
  have hmul : -((n : ℝ) - 1) ≤ ((n : ℝ) - 1) * (-1 : ℝ) ^ k := by nlinarith
  exact div_pos (by nlinarith) (by positivity)

/-- Explicit finite-`n` witness at `n = 2`, `k = 2`, `κ = 1`: every length-`2` loop on `K_2`
visits `2` distinct vertices, so the conditional expectation equals `2` and differs from the
with-replacement occupancy expression `2 * (1 - (1 - 1 / 2) ^ 2) = 3 / 2`. -/
theorem condExp_card_vertices_two_two_ne_iidFormula :
    (∫ ξ in {ξ | ξ.length = 2}, (ξ.vertices.card : ℝ) ∂(completeLoopMeasure 2 1)) /
        (completeLoopMeasure 2 1 {ξ | ξ.length = 2}).toReal = 2 ∧
      (∫ ξ in {ξ | ξ.length = 2}, (ξ.vertices.card : ℝ) ∂(completeLoopMeasure 2 1)) /
        (completeLoopMeasure 2 1 {ξ | ξ.length = 2}).toReal ≠
          (2 : ℝ) * (1 - (1 - 1 / (2 : ℝ)) ^ 2) := by
  have hpos : 0 < (completeLoopMeasure 2 1 {ξ | ξ.length = 2}).toReal := by
    rw [completeLoopMeasure_length_eq (by decide : 1 ≤ 2) one_pos le_rfl]; norm_num
  have hexact :
      (∫ ξ in {ξ | ξ.length = 2}, (ξ.vertices.card : ℝ) ∂(completeLoopMeasure 2 1)) /
          (completeLoopMeasure 2 1 {ξ | ξ.length = 2}).toReal = 2 := by
    rw [condExp_card_vertices_length_eq (by decide : 2 ≤ 2) one_pos le_rfl hpos]; norm_num
  exact ⟨hexact, by rw [hexact]; norm_num⟩

private lemma good_vertices_mass_ge_half {n : ℕ} (hn : 32 ≤ n) {κ : ℝ} (hκ : 0 < κ)
    {k : ℕ} (hk_low : 3 ≤ k) (hk_high : (k : ℝ) ≤ (n : ℝ) / 8) :
    (1 / 2 : ℝ) * (completeLoopMeasure n κ {ξ | ξ.length = k}).toReal ≤
      (completeLoopMeasure n κ
        {ξ | ξ.length = k ∧ (k : ℝ) / 2 < (ξ.vertices.card : ℝ)}).toReal := by
  let ν := completeLoopMeasure n κ
  have _ : IsFiniteMeasure ν := isFiniteMeasure_completeLoopMeasure (by omega) hκ
  let L : Set (DiscreteLoop (SimpleGraph.completeGraph (Fin n))) := {ξ | ξ.length = k}
  let Bad : Set (DiscreteLoop (SimpleGraph.completeGraph (Fin n))) :=
    {ξ | ξ.length = k ∧ (ξ.vertices.card : ℝ) ≤ (k : ℝ) / 2}
  let Good : Set (DiscreteLoop (SimpleGraph.completeGraph (Fin n))) :=
    {ξ | ξ.length = k ∧ (k : ℝ) / 2 < (ξ.vertices.card : ℝ)}
  have hn32 : (32 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk_low
  have hk_pos : 0 < (k : ℝ) := by linarith
  have hn_pos : 0 < (n : ℝ) := by linarith
  have hn1_pos : 0 < (n : ℝ) - 1 := by linarith
  have hn2_pos : 0 < (n : ℝ) - 2 := by linarith
  have hpL_pos : 0 < (ν L).toReal :=
    completeLoopMeasure_length_eq_pos_of_three_le (by omega) hκ (by omega)
  let q : ℝ := (((n : ℝ) - 2) ^ k + ((n : ℝ) - 2) * (-1 : ℝ) ^ k) /
    (((n : ℝ) - 1) ^ k + ((n : ℝ) - 1) * (-1 : ℝ) ^ k)
  have hD_ge : (1 / 2 : ℝ) * ((n : ℝ) - 1) ^ k ≤
      ((n : ℝ) - 1) ^ k + ((n : ℝ) - 1) * (-1 : ℝ) ^ k := by
    have hpow_ge : 2 * ((n : ℝ) - 1) ≤ ((n : ℝ) - 1) ^ k :=
      (by nlinarith : 2 * ((n : ℝ) - 1) ≤ ((n : ℝ) - 1) ^ 2).trans
        (pow_le_pow_right₀ (by linarith) (by omega : 2 ≤ k))
    have hneg1 : -1 ≤ (-1 : ℝ) ^ k := neg_le_of_abs_le (by rw [abs_pow, abs_neg, abs_one, one_pow])
    linarith [show -((n : ℝ) - 1) ≤ ((n : ℝ) - 1) * (-1 : ℝ) ^ k by nlinarith]
  have hD_pos : 0 < ((n : ℝ) - 1) ^ k + ((n : ℝ) - 1) * (-1 : ℝ) ^ k :=
    lt_of_lt_of_le (by positivity) hD_ge
  have hq_diff : q - (((n : ℝ) - 2) / ((n : ℝ) - 1)) ^ k ≤ 2 / ((n : ℝ) - 1) ^ 2 := by
    have hnum_id : q - (((n : ℝ) - 2) / ((n : ℝ) - 1)) ^ k =
        ((-1 : ℝ) ^ k * (((n : ℝ) - 2) * ((n : ℝ) - 1) ^ k - ((n : ℝ) - 2) ^ k * ((n : ℝ) - 1))) /
          ((((n : ℝ) - 1) ^ k + ((n : ℝ) - 1) * (-1 : ℝ) ^ k) * ((n : ℝ) - 1) ^ k) := by
      dsimp [q]
      rw [div_pow, div_sub_div _ _ hD_pos.ne' (pow_ne_zero _ hn1_pos.ne')]
      congr 1; ring
    have hpow_cmp : ((n : ℝ) - 2) ^ k * ((n : ℝ) - 1) ≤ ((n : ℝ) - 2) * ((n : ℝ) - 1) ^ k := by
      have hk_sub : k - 1 + 1 = k := by omega
      calc
        ((n : ℝ) - 2) ^ k * ((n : ℝ) - 1)
          = ((n : ℝ) - 2) * (((n : ℝ) - 2) ^ (k - 1) * ((n : ℝ) - 1)) := by
            conv_lhs => rw [← hk_sub, pow_succ]
            ring
        _ ≤ ((n : ℝ) - 2) * (((n : ℝ) - 1) ^ (k - 1) * ((n : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn2_pos.le (by linarith) _) hn1_pos.le)
              hn2_pos.le
        _ = ((n : ℝ) - 2) * ((n : ℝ) - 1) ^ k := by rw [← pow_succ, hk_sub]
    have hdiff_nn : 0 ≤ ((n : ℝ) - 2) * ((n : ℝ) - 1) ^ k - ((n : ℝ) - 2) ^ k * ((n : ℝ) - 1) :=
      sub_nonneg.mpr hpow_cmp
    have hnum_le : (-1 : ℝ) ^ k *
        (((n : ℝ) - 2) * ((n : ℝ) - 1) ^ k - ((n : ℝ) - 2) ^ k * ((n : ℝ) - 1)) ≤
        ((n : ℝ) - 1) * ((n : ℝ) - 1) ^ k := by
      have habs := le_abs_self ((-1 : ℝ) ^ k *
        (((n : ℝ) - 2) * ((n : ℝ) - 1) ^ k - ((n : ℝ) - 2) ^ k * ((n : ℝ) - 1)))
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hdiff_nn] at habs
      have hnn : 0 ≤ ((n : ℝ) - 2) ^ k * ((n : ℝ) - 1) := by positivity
      have h1 : ((n : ℝ) - 2) * ((n : ℝ) - 1) ^ k ≤ ((n : ℝ) - 1) * ((n : ℝ) - 1) ^ k :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have hden_ge : ((1 / 2 : ℝ) * ((n : ℝ) - 1) ^ k) * ((n : ℝ) - 1) ^ k ≤
        (((n : ℝ) - 1) ^ k + ((n : ℝ) - 1) * (-1 : ℝ) ^ k) * ((n : ℝ) - 1) ^ k :=
      mul_le_mul_of_nonneg_right hD_ge (by positivity)
    have hpow3 : ((n : ℝ) - 1) ^ 3 ≤ ((n : ℝ) - 1) ^ k := pow_le_pow_right₀ (by linarith) hk_low
    rw [hnum_id]
    calc
      ((-1 : ℝ) ^ k * (((n : ℝ) - 2) * ((n : ℝ) - 1) ^ k - ((n : ℝ) - 2) ^ k * ((n : ℝ) - 1))) /
          ((((n : ℝ) - 1) ^ k + ((n : ℝ) - 1) * (-1 : ℝ) ^ k) * ((n : ℝ) - 1) ^ k)
        ≤ (((n : ℝ) - 1) * ((n : ℝ) - 1) ^ k) /
            (((1 / 2 : ℝ) * ((n : ℝ) - 1) ^ k) * ((n : ℝ) - 1) ^ k) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ = 2 * ((n : ℝ) - 1) / ((n : ℝ) - 1) ^ k := by
          field_simp [pow_ne_zero k hn1_pos.ne']
      _ ≤ 2 * ((n : ℝ) - 1) / ((n : ℝ) - 1) ^ 3 := by gcongr
      _ = 2 / ((n : ℝ) - 1) ^ 2 := by field_simp [hn1_pos.ne']
  have hbern_ratio : (((n : ℝ) - 2) / ((n : ℝ) - 1)) ^ k ≤
      ((n : ℝ) - 2) / ((n : ℝ) - 2 + (k : ℝ)) := by
    have hinv_bern : 1 + (k : ℝ) * (1 / ((n : ℝ) - 2)) ≤ (1 + 1 / ((n : ℝ) - 2)) ^ k :=
      one_add_mul_le_pow (by linarith [div_pos one_pos hn2_pos]) k
    have hrew1 : 1 + 1 / ((n : ℝ) - 2) = ((n : ℝ) - 1) / ((n : ℝ) - 2) := by
      field_simp [hn2_pos.ne']; ring
    have hrew2 : 1 + (k : ℝ) * (1 / ((n : ℝ) - 2)) =
        ((n : ℝ) - 2 + (k : ℝ)) / ((n : ℝ) - 2) := by field_simp [hn2_pos.ne']
    rw [hrew1, hrew2] at hinv_bern
    have hinv := inv_anti₀ (by positivity) hinv_bern
    rwa [inv_div, ← inv_pow, inv_div] at hinv
  have hgap : (k : ℝ) - (n : ℝ) * (1 - q) ≤ (k : ℝ) ^ 2 / (n : ℝ) + 4 / (n : ℝ) := by
    have hden_pos : 0 < (n : ℝ) - 2 + (k : ℝ) := by linarith
    have h1_sub_q : (k : ℝ) / ((n : ℝ) - 2 + (k : ℝ)) - 2 / ((n : ℝ) - 1) ^ 2 ≤ 1 - q := by
      have h1 : 1 - ((n : ℝ) - 2) / ((n : ℝ) - 2 + (k : ℝ)) =
          (k : ℝ) / ((n : ℝ) - 2 + (k : ℝ)) := by field_simp [hden_pos.ne']; ring
      linarith
    have hmul_n := mul_le_mul_of_nonneg_left h1_sub_q hn_pos.le
    have hterm1 : (k : ℝ) - (n : ℝ) * ((k : ℝ) / ((n : ℝ) - 2 + (k : ℝ))) ≤
        (k : ℝ) ^ 2 / (n : ℝ) := by
      have hident : (k : ℝ) - (n : ℝ) * ((k : ℝ) / ((n : ℝ) - 2 + (k : ℝ))) =
          ((k : ℝ) * ((k : ℝ) - 2)) / ((n : ℝ) - 2 + (k : ℝ)) := by field_simp [hden_pos.ne']; ring
      rw [hident]
      exact (div_le_div_of_nonneg_right (by nlinarith) hden_pos.le).trans
        (div_le_div_of_nonneg_left (sq_nonneg _) hn_pos (by linarith))
    have hterm2 : (n : ℝ) * (2 / ((n : ℝ) - 1) ^ 2) ≤ 4 / (n : ℝ) := by
      rw [mul_div_assoc', div_le_div_iff₀ (pow_pos hn1_pos 2) hn_pos]; nlinarith
    linarith
  have hbad_le : (ν Bad).toReal ≤ (1 / 2 : ℝ) * (ν L).toReal := by
    let μ := ν.restrict L
    have hint_v : Integrable (fun ξ : DiscreteLoop (SimpleGraph.completeGraph (Fin n)) ↦
        (ξ.vertices.card : ℝ)) μ :=
      Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable (n : ℝ)
        (.of_forall fun ξ ↦ by
          rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
          exact (Nat.cast_le.mpr (Finset.card_le_univ ξ.vertices)).trans_eq (by simp))
    have hpw : ∀ ξ : DiscreteLoop (SimpleGraph.completeGraph (Fin n)),
        ξ ∈ L → ((k : ℝ) / 2) * Bad.indicator (fun _ ↦ (1 : ℝ)) ξ ≤
          (k : ℝ) - (ξ.vertices.card : ℝ) := by
      intro ξ hξL
      by_cases hbad : ξ ∈ Bad
      · rw [Set.indicator_of_mem hbad, mul_one]; linarith [hbad.2]
      · rw [Set.indicator_of_notMem hbad, mul_zero]
        have hle_len : (ξ.vertices.card : ℝ) ≤ (k : ℝ) := by
          have h1 := ξ.card_vertices_le_length
          have h2 : ξ.length = k := hξL
          exact_mod_cast (h2 ▸ h1)
        linarith
    have hmarkov : ∫ ξ, ((k : ℝ) / 2) * Bad.indicator (fun _ ↦ (1 : ℝ)) ξ ∂μ ≤
        ∫ ξ, ((k : ℝ) - (ξ.vertices.card : ℝ)) ∂μ :=
      integral_mono_ae
        (((integrable_const (1 : ℝ)).indicator MeasurableSet.of_discrete).const_mul ((k : ℝ) / 2))
        ((integrable_const (k : ℝ)).sub hint_v)
        ((ae_restrict_iff' MeasurableSet.of_discrete).mpr (.of_forall hpw))
    have hlhs : ∫ ξ, ((k : ℝ) / 2) * Bad.indicator (fun _ ↦ (1 : ℝ)) ξ ∂μ =
        ((k : ℝ) / 2) * (ν Bad).toReal := by
      rw [integral_const_mul]
      congr 1
      change ∫ ξ, Bad.indicator 1 ξ ∂μ = _
      rw [integral_indicator_one MeasurableSet.of_discrete, Measure.real,
        Measure.restrict_apply MeasurableSet.of_discrete,
        Set.inter_eq_left.mpr fun _ (h : _ ∈ Bad) ↦ h.1]
    have hrhs : ∫ ξ, ((k : ℝ) - (ξ.vertices.card : ℝ)) ∂μ =
        ((k : ℝ) - (n : ℝ) * (1 - q)) * (ν L).toReal := by
      rw [integral_sub (integrable_const (k : ℝ)) hint_v, integral_const, smul_eq_mul,
        Measure.real, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      have hcond := condExp_card_vertices_length_eq (by omega : 2 ≤ n) hκ (by omega : 2 ≤ k) hpL_pos
      rw [(div_eq_iff hpL_pos.ne').mp hcond]; ring
    rw [hlhs, hrhs] at hmarkov
    have hcoef_le : (2 / (k : ℝ)) * ((k : ℝ) - (n : ℝ) * (1 - q)) ≤ 1 / 2 := by
      have h1 := mul_le_mul_of_nonneg_left hgap (by positivity : 0 ≤ 2 / (k : ℝ))
      have h2 : (2 / (k : ℝ)) * ((k : ℝ) ^ 2 / (n : ℝ) + 4 / (n : ℝ)) =
          2 * (k : ℝ) / (n : ℝ) + 8 / ((k : ℝ) * (n : ℝ)) := by
        field_simp [hk_pos.ne', hn_pos.ne']; ring
      have h3 : 2 * (k : ℝ) / (n : ℝ) ≤ 1 / 4 := by rw [div_le_iff₀ hn_pos]; linarith
      have h4 : 8 / ((k : ℝ) * (n : ℝ)) ≤ 1 / 4 := by rw [div_le_iff₀ (by positivity)]; nlinarith
      linarith
    have hmul_markov := mul_le_mul_of_nonneg_left hmarkov (by positivity : 0 ≤ 2 / (k : ℝ))
    have hcancel : (2 / (k : ℝ)) * (((k : ℝ) / 2) * (ν Bad).toReal) = (ν Bad).toReal := by
      field_simp [hk_pos.ne']
    rw [hcancel, ← mul_assoc] at hmul_markov
    exact hmul_markov.trans (mul_le_mul_of_nonneg_right hcoef_le hpL_pos.le)
  have hGood_eq : Good = L \ Bad := by
    ext ξ
    simp only [Good, L, Bad, Set.mem_ofPred_eq, Set.mem_sdiff, not_and, not_le]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ ↦ h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2 h1⟩⟩
  have hBad_sub : Bad ⊆ L := fun _ h ↦ h.1
  have hGood_real : ν.real Good = ν.real L - ν.real Bad := by
    rw [hGood_eq, measureReal_sdiff hBad_sub MeasurableSet.of_discrete]
  rw [Measure.real, Measure.real, Measure.real] at hGood_real
  linarith

private lemma tendsto_completeLoopMeasure_large_vertices_atTop {κ ε : ℝ}
    (hκ : 0 < κ) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    Tendsto (fun n : ℕ ↦ (completeLoopMeasure n κ
        {ξ | (n : ℝ) ^ (1 - ε) < (ξ.vertices.card : ℝ)}).toReal)
      atTop atTop := by
  let t₁ : ℝ := 1 - 3 * ε / 4
  let t₂ : ℝ := 1 - ε / 2
  have ht₁_pos : 0 < t₁ := by dsimp [t₁]; linarith
  have ht₁_lt : t₁ < 1 := by dsimp [t₁]; linarith
  have ht₂_pos : 0 < t₂ := by dsimp [t₂]; linarith
  have ht₂_lt : t₂ < 1 := by dsimp [t₂]; linarith
  have ht₁₂ : t₁ ≤ t₂ := by dsimp [t₁, t₂]; linarith
  let M₁ : ℕ → ℕ := fun n ↦ ⌊(n : ℝ) ^ t₁⌋₊
  let M₂ : ℕ → ℕ := fun n ↦ ⌊(n : ℝ) ^ t₂⌋₊
  let Gε : ∀ n : ℕ, Set (DiscreteLoop (SimpleGraph.completeGraph (Fin n))) :=
    fun n ↦ {ξ | (n : ℝ) ^ (1 - ε) < (ξ.vertices.card : ℝ)}
  have hdiff_div : Tendsto (fun n : ℕ ↦
      ((completeLoopMeasure n κ {ξ | ξ.length ≤ M₂ n}).toReal -
        (completeLoopMeasure n κ {ξ | ξ.length ≤ M₁ n}).toReal) / Real.log (n : ℝ))
      atTop (𝓝 (t₂ - t₁)) := by
    simpa [sub_div] using
      (tendsto_completeLoopMeasure_length_le_floor_div_log hκ ht₂_pos ht₂_lt).sub
        (tendsto_completeLoopMeasure_length_le_floor_div_log hκ ht₁_pos ht₁_lt)
  have hgap_pos : 0 < t₂ - t₁ := by dsimp [t₁, t₂]; linarith
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdiff_top : Tendsto (fun n : ℕ ↦
      (1 / 2 : ℝ) * ((completeLoopMeasure n κ {ξ | ξ.length ≤ M₂ n}).toReal -
        (completeLoopMeasure n κ {ξ | ξ.length ≤ M₁ n}).toReal)) atTop atTop := by
    have hprod := Tendsto.pos_mul_atTop (mul_pos (by norm_num) hgap_pos)
      (hdiff_div.const_mul (1 / 2 : ℝ)) hlog_top
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    have hln_ne : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
    rw [mul_assoc, div_mul_cancel₀ _ hln_ne]
  have hrpow_quarter : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (ε / 4)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  have hrpow_half : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (ε / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  have hrpow_t1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ t₁) atTop atTop :=
    (tendsto_rpow_atTop ht₁_pos).comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono' atTop ?_ hdiff_top
  filter_upwards [eventually_ge_atTop 32, hrpow_quarter.eventually_gt_atTop 2,
    hrpow_half.eventually_ge_atTop 8, hrpow_t1.eventually_ge_atTop 3]
    with n hn hq4 hq2 ht1_ge
  let ν := completeLoopMeasure n κ
  have _ : IsFiniteMeasure ν := isFiniteMeasure_completeLoopMeasure (by omega) hκ
  have hn32 : (32 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_pos : 0 < (n : ℝ) := by linarith
  have hM1_ge3 : 3 ≤ M₁ n := Nat.le_floor ht1_ge
  have hM12 : M₁ n ≤ M₂ n :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by linarith) ht₁₂)
  have hM2_le : (M₂ n : ℝ) ≤ (n : ℝ) / 8 := by
    have hsplit : (n : ℝ) ^ t₂ * (n : ℝ) ^ (ε / 2) = (n : ℝ) := by
      dsimp [t₂]; rw [← Real.rpow_add hn_pos]; norm_num
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
    exact (mul_le_mul (Nat.floor_le (by positivity)) hq2 (by norm_num) (by positivity)).trans_eq
      hsplit
  let Good : ℕ → Set (DiscreteLoop (SimpleGraph.completeGraph (Fin n))) :=
    fun k ↦ {ξ | ξ.length = k ∧ (k : ℝ) / 2 < (ξ.vertices.card : ℝ)}
  have hdisj : ((Finset.Ioc (M₁ n) (M₂ n) : Finset ℕ) : Set ℕ).PairwiseDisjoint Good := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Set.disjoint_iff]
    rintro ξ ⟨⟨h1, _⟩, ⟨h2, _⟩⟩; exact hne (h1.symm.trans h2)
  have hsub_Gε : (⋃ k ∈ Finset.Ioc (M₁ n) (M₂ n), Good k) ⊆ Gε n := by
    intro ξ hξ
    simp only [Set.mem_iUnion, Finset.mem_Ioc, Good, Set.mem_ofPred_eq] at hξ
    obtain ⟨k, ⟨hk1, _⟩, -, hk_card⟩ := hξ
    have hk_gt_t1 : (n : ℝ) ^ t₁ < (k : ℝ) := by
      have hlt_succ := Nat.lt_floor_add_one ((n : ℝ) ^ t₁)
      have hle_k : ((M₁ n : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast (show M₁ n + 1 ≤ k from hk1)
      exact hlt_succ.trans_le hle_k
    have ht1_split : (n : ℝ) ^ t₁ = (n : ℝ) ^ (ε / 4) * (n : ℝ) ^ (1 - ε) := by
      dsimp [t₁]; rw [← Real.rpow_add hn_pos]; congr 1; ring
    have hgt_two : 2 * (n : ℝ) ^ (1 - ε) < (k : ℝ) :=
      (mul_lt_mul_of_pos_right hq4 (Real.rpow_pos_of_pos hn_pos _)).trans
        (ht1_split.symm ▸ hk_gt_t1)
    change (n : ℝ) ^ (1 - ε) < (ξ.vertices.card : ℝ)
    linarith
  have hlength_le_sum : ∀ M : ℕ, (ν {ξ | ξ.length ≤ M}).toReal =
      ∑ k ∈ Finset.Icc 2 M, (ν {ξ | ξ.length = k}).toReal := by
    intro M
    let S : ℕ → Set (DiscreteLoop (SimpleGraph.completeGraph (Fin n))) := fun k ↦ {ξ | ξ.length = k}
    have hset : {ξ : DiscreteLoop (SimpleGraph.completeGraph (Fin n)) | ξ.length ≤ M} =
        ⋃ k ∈ Finset.Icc 2 M, S k := by
      ext ξ
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc, S]
      exact ⟨fun hle ↦ ⟨ξ.length, ⟨ξ.two_le_length, hle⟩, rfl⟩,
        fun ⟨k, ⟨_, hkM⟩, hlen⟩ ↦ hlen ▸ hkM⟩
    have hdisj_S : ((Finset.Icc 2 M : Finset ℕ) : Set ℕ).PairwiseDisjoint S := by
      intro k₁ _ k₂ _ hne
      rw [Function.onFun, Set.disjoint_iff]
      rintro ξ ⟨h1, h2⟩; exact hne (h1.symm.trans h2)
    rw [hset, measure_biUnion_finset hdisj_S (fun _ _ ↦ MeasurableSet.of_discrete),
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  have hsum_Ioc : (ν {ξ | ξ.length ≤ M₂ n}).toReal - (ν {ξ | ξ.length ≤ M₁ n}).toReal =
      ∑ k ∈ Finset.Ioc (M₁ n) (M₂ n), (ν {ξ | ξ.length = k}).toReal := by
    rw [hlength_le_sum (M₂ n), hlength_le_sum (M₁ n)]
    have hunion : Finset.Icc 2 (M₂ n) = Finset.Icc 2 (M₁ n) ∪ Finset.Ioc (M₁ n) (M₂ n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj_fin : Disjoint (Finset.Icc 2 (M₁ n)) (Finset.Ioc (M₁ n) (M₂ n)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hk1 hk2
      omega
    rw [hunion, Finset.sum_union hdisj_fin, add_sub_cancel_left]
  calc
    (1 / 2 : ℝ) * ((ν {ξ | ξ.length ≤ M₂ n}).toReal - (ν {ξ | ξ.length ≤ M₁ n}).toReal)
      = ∑ k ∈ Finset.Ioc (M₁ n) (M₂ n), (1 / 2 : ℝ) * (ν {ξ | ξ.length = k}).toReal := by
        rw [hsum_Ioc, Finset.mul_sum]
    _ ≤ ∑ k ∈ Finset.Ioc (M₁ n) (M₂ n), (ν (Good k)).toReal := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        obtain ⟨hk1, hk2⟩ := Finset.mem_Ioc.mp hk
        exact good_vertices_mass_ge_half hn hκ (by omega) ((Nat.cast_le.mpr hk2).trans hM2_le)
    _ = (ν (⋃ k ∈ Finset.Ioc (M₁ n) (M₂ n), Good k)).toReal := by
        rw [measure_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete),
          ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    _ ≤ (ν (Gε n)).toReal := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub_Gε)

/-- For every `α > 0`, `κ > 0`, and `0 < ε < 1`, the probability under `completeLoopEnsemble n κ α`
that `clusterPartition` contains a cluster of cardinality strictly larger than `n ^ (1 - ε)`
converges to `1` as `n → ∞`. -/
theorem tendsto_prob_exists_large_cluster {α κ ε : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    Tendsto (fun n : ℕ ↦ (completeLoopEnsemble n κ α).real
      {ω | ∃ B ∈ (clusterPartition (SimpleGraph.completeGraph (Fin n)) ω).parts,
        (n : ℝ) ^ (1 - ε) < (B.card : ℝ)}) atTop (𝓝 1) := by
  let Gε : ∀ n : ℕ, Set (DiscreteLoop (SimpleGraph.completeGraph (Fin n))) :=
    fun n ↦ {ξ | (n : ℝ) ^ (1 - ε) < (ξ.vertices.card : ℝ)}
  let E_zero : ∀ n : ℕ, Set (LoopConfig (SimpleGraph.completeGraph (Fin n))) :=
    fun n ↦ {ω | ∀ ξ ∈ Gε n, ω ξ = 0}
  let E_large : ∀ n : ℕ, Set (LoopConfig (SimpleGraph.completeGraph (Fin n))) :=
    fun n ↦ {ω | ∃ B ∈ (clusterPartition (SimpleGraph.completeGraph (Fin n)) ω).parts,
      (n : ℝ) ^ (1 - ε) < (B.card : ℝ)}
  have hmass_top := tendsto_completeLoopMeasure_large_vertices_atTop (κ := κ) hκ hε₀ hε₁
  have hexp_zero : Tendsto (fun n : ℕ ↦ Real.exp (-α * (completeLoopMeasure n κ (Gε n)).toReal))
      atTop (𝓝 0) := by
    have hbot : Tendsto (fun n : ℕ ↦ -(α * (completeLoopMeasure n κ (Gε n)).toReal))
        atTop atBot :=
      tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hα hmass_top)
    have hcomp : Tendsto (fun n : ℕ ↦ Real.exp (-(α * (completeLoopMeasure n κ (Gε n)).toReal)))
        atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hbot
    simpa [neg_mul] using hcomp
  have hlow : Tendsto (fun n : ℕ ↦ 1 - Real.exp (-α * (completeLoopMeasure n κ (Gε n)).toReal))
      atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub hexp_zero
  rw [sub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    have hm_zero : MeasurableSet (E_zero n) := by
      have heq : E_zero n = ⋂ ξ ∈ Gε n, {ω | ω ξ = 0} := by ext ω; simp [E_zero]
      rw [heq]
      exact MeasurableSet.biInter (Set.to_countable _) fun ξ _ ↦
        (measurable_pi_apply ξ) (MeasurableSet.singleton 0)
    have hprob_zero : (completeLoopEnsemble n κ α).real (E_zero n) =
        Real.exp (-α * (completeLoopMeasure n κ (Gε n)).toReal) := by
      rw [completeLoopEnsemble_def, completeLoopMeasure_def]
      exact prob_all_zero_poissonLoopEnsemble (SimpleGraph.completeGraph (Fin n)) hα.le
        (connected_completeGraph (Fin n)) (unitConductance_symm (Fin n))
        (unitConductance_nonneg (Fin n)) (unitConductance_pos_iff_adj (Fin n))
        (constKilling_nonneg (Fin n) hκ.le) (exists_constKilling_pos (Fin n) hκ) (Gε n)
    have hcompl_sub : (E_zero n)ᶜ ⊆ E_large n := by
      intro ω hω
      simp only [E_zero, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hω
      obtain ⟨ξ, hξG, hne⟩ := hω
      obtain ⟨x₀, hx₀⟩ := ξ.vertices_nonempty
      let B := (clusterPartition (SimpleGraph.completeGraph (Fin n)) ω).part x₀
      have hB_mem : B ∈ (clusterPartition (SimpleGraph.completeGraph (Fin n)) ω).parts :=
        (clusterPartition (SimpleGraph.completeGraph (Fin n)) ω).part_mem.mpr (Finset.mem_univ x₀)
      have hsub : ξ.vertices ⊆ B := fun y hy ↦
        (mem_part_clusterPartition_iff _ _ _ _).mpr
          (reachable_occupiedEdgeGraph_of_mem_vertices (Nat.pos_of_ne_zero hne) hx₀ hy)
      exact ⟨B, hB_mem, lt_of_lt_of_le hξG (Nat.cast_le.mpr (Finset.card_le_card hsub))⟩
    rw [show 1 - Real.exp (-α * (completeLoopMeasure n κ (Gε n)).toReal) =
        (completeLoopEnsemble n κ α).real (E_zero n)ᶜ by
      rw [measureReal_compl hm_zero, probReal_univ, hprob_zero]]
    exact measureReal_mono hcompl_sub
  · filter_upwards [] with n
    exact measureReal_le_one_of_prob _ _

end LargeClusters

/-! ### 4. Intended-Domain Non-Vacuity and Benchmark Verification on `K_4` -/

section BenchmarkNonvacuous

private def hamiltonianFourLoop : DiscreteLoop (SimpleGraph.completeGraph (Fin 4)) :=
  DiscreteLoop.mk (([0, 1, 2, 3] : List (Fin 4)) : Cycle (Fin 4))
    ⟨by simp, by rw [Cycle.chain_coe_cons]; decide⟩

private lemma mem_vertices_hamiltonianFourLoop (x : Fin 4) :
    x ∈ hamiltonianFourLoop.vertices := by
  rw [DiscreteLoop.mem_vertices_iff]
  change x ∈ (([0, 1, 2, 3] : List (Fin 4)) : Cycle (Fin 4))
  rw [Cycle.mem_coe_iff]
  fin_cases x <;> decide

private lemma reachable_eq_of_forall_zero {X : Type*} {G : SimpleGraph X} {ω : LoopConfig G}
    (h0 : ∀ ξ : DiscreteLoop G, ω ξ = 0) {x y : X}
    (hr : (occupiedEdgeGraph G ω).Reachable x y) : x = y := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => rfl
  | tail _ hab _ =>
    obtain ⟨_, ξ, hpos, _⟩ := hab
    exact False.elim (hpos.ne' (h0 ξ))

/-- Concrete non-vacuity and non-degeneracy benchmark on `K_4` (`n = 4`, `α = 1`, `κ = 1`):
`SimpleGraph.completeGraph (Fin 4)` is connected, its Green matrix has strictly positive
determinant, its Markov loop measure has strictly positive finite total mass, and the single-cluster
event `{ω | clusterPartition (completeGraph (Fin 4)) ω = ⊤}` has probability strictly in `(0, 1)`.
-/
theorem completeGraph_benchmark_nonvacuous :
    (SimpleGraph.completeGraph (Fin 4)).Connected ∧
      0 < (greenMatrix (unitConductance (Fin 4)) (constKilling (Fin 4) 1)).det ∧
      0 < (completeLoopMeasure 4 1 Set.univ).toReal ∧
      0 < (completeLoopEnsemble 4 1 1).real
        {ω | clusterPartition (SimpleGraph.completeGraph (Fin 4)) ω = ⊤} ∧
      (completeLoopEnsemble 4 1 1).real
        {ω | clusterPartition (SimpleGraph.completeGraph (Fin 4)) ω = ⊤} < 1 := by
  refine ⟨connected_completeGraph (Fin 4), ?_, completeLoopMeasure_univ_pos (by decide) one_pos,
    ?_, ?_⟩
  · rw [det_greenMatrix_completeGraph_fin (by decide : 1 ≤ 4) 1]; norm_num
  · let E₀ : Set (LoopConfig (SimpleGraph.completeGraph (Fin 4))) :=
      {ω | ∀ ξ ∈ ({hamiltonianFourLoop} : Set _), ω ξ = 0}
    have hm₀ : MeasurableSet E₀ := by
      have heq : E₀ = {ω | ω hamiltonianFourLoop = 0} := by ext ω; simp [E₀]
      rw [heq]
      exact (measurable_pi_apply hamiltonianFourLoop) (MeasurableSet.singleton 0)
    have hsub : E₀ᶜ ⊆ {ω | clusterPartition (SimpleGraph.completeGraph (Fin 4)) ω = ⊤} := by
      intro ω hω
      simp only [E₀, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
        forall_eq] at hω
      rw [Set.mem_ofPred_eq, clusterPartition_eq_top_iff]
      intro x y
      exact reachable_occupiedEdgeGraph_of_mem_vertices (Nat.pos_of_ne_zero hω)
        (mem_vertices_hamiltonianFourLoop x) (mem_vertices_hamiltonianFourLoop y)
    have hw_pos : 0 < loopWeight (unitConductance (Fin 4)) (constKilling (Fin 4) 1)
        hamiltonianFourLoop :=
      loopWeight_pos (unitConductance_pos_iff_adj (Fin 4))
        (vertexWeight_pos (SimpleGraph.completeGraph (Fin 4)) (connected_completeGraph (Fin 4))
          (unitConductance_nonneg (Fin 4)) (unitConductance_pos_iff_adj (Fin 4))
          (constKilling_nonneg (Fin 4) zero_le_one) (exists_constKilling_pos (Fin 4) one_pos))
        hamiltonianFourLoop
    have hsing : (completeLoopMeasure 4 1 {hamiltonianFourLoop}).toReal =
        loopWeight (unitConductance (Fin 4)) (constKilling (Fin 4) 1) hamiltonianFourLoop := by
      rw [completeLoopMeasure_def, loopMeasure_singleton, ENNReal.toReal_ofReal hw_pos.le]
    have hprob₀ : (completeLoopEnsemble 4 1 1).real E₀ =
        Real.exp (-loopWeight (unitConductance (Fin 4)) (constKilling (Fin 4) 1)
          hamiltonianFourLoop) := by
      rw [completeLoopEnsemble_def]
      have hp := prob_all_zero_poissonLoopEnsemble (SimpleGraph.completeGraph (Fin 4))
        zero_le_one (connected_completeGraph (Fin 4)) (unitConductance_symm (Fin 4))
        (unitConductance_nonneg (Fin 4)) (unitConductance_pos_iff_adj (Fin 4))
        (constKilling_nonneg (Fin 4) zero_le_one) (exists_constKilling_pos (Fin 4) one_pos)
        {hamiltonianFourLoop}
      rw [← completeLoopMeasure_def, hsing, neg_one_mul] at hp
      exact hp
    have hcompl_pos : 0 < (completeLoopEnsemble 4 1 1).real E₀ᶜ := by
      rw [measureReal_compl hm₀, probReal_univ, hprob₀]
      linarith [Real.exp_lt_one_iff.mpr (by linarith :
        -loopWeight (unitConductance (Fin 4)) (constKilling (Fin 4) 1) hamiltonianFourLoop < 0)]
    exact hcompl_pos.trans_le (measureReal_mono hsub)
  · let E_empty : Set (LoopConfig (SimpleGraph.completeGraph (Fin 4))) :=
      {ω | ∀ ξ ∈ (Set.univ : Set _), ω ξ = 0}
    have hm_empty : MeasurableSet E_empty := by
      have heq : E_empty = ⋂ ξ : DiscreteLoop (SimpleGraph.completeGraph (Fin 4)),
          {ω | ω ξ = 0} := by ext ω; simp [E_empty]
      rw [heq]
      exact MeasurableSet.iInter fun ξ ↦ (measurable_pi_apply ξ) (MeasurableSet.singleton 0)
    have hsub_compl : {ω | clusterPartition (SimpleGraph.completeGraph (Fin 4)) ω = ⊤} ⊆
        E_emptyᶜ := by
      intro ω htop hempty
      simp only [Set.mem_ofPred_eq, clusterPartition_eq_top_iff] at htop
      simp only [E_empty, Set.mem_ofPred_eq, Set.mem_univ, forall_true_left] at hempty
      exact absurd (reachable_eq_of_forall_zero hempty (htop 0 1)) (by decide)
    have hprob_empty : 0 < (completeLoopEnsemble 4 1 1).real E_empty := by
      rw [completeLoopEnsemble_def, prob_all_zero_poissonLoopEnsemble
        (SimpleGraph.completeGraph (Fin 4)) zero_le_one (connected_completeGraph (Fin 4))
        (unitConductance_symm (Fin 4)) (unitConductance_nonneg (Fin 4))
        (unitConductance_pos_iff_adj (Fin 4)) (constKilling_nonneg (Fin 4) zero_le_one)
        (exists_constKilling_pos (Fin 4) one_pos) Set.univ]
      exact Real.exp_pos _
    calc
      (completeLoopEnsemble 4 1 1).real
          {ω | clusterPartition (SimpleGraph.completeGraph (Fin 4)) ω = ⊤}
        ≤ (completeLoopEnsemble 4 1 1).real E_emptyᶜ := measureReal_mono hsub_compl
      _ = 1 - (completeLoopEnsemble 4 1 1).real E_empty := by
          rw [measureReal_compl hm_empty, probReal_univ]
      _ < 1 := by linarith

/-- Benchmark verification on `K_4` (`n = 4`, `α = 1`, `κ = 1`, `ε = 1 / 2`): the large-cluster
event `{ω | ∃ B ∈ (clusterPartition (completeGraph (Fin 4)) ω).parts, 4^(1 - 1/2) < |B|}` has
probability strictly in `(0, 1)`. -/
theorem completeGraph_largeCluster_benchmark_nonvacuous :
    0 < (completeLoopEnsemble 4 1 1).real
        {ω | ∃ B ∈ (clusterPartition (SimpleGraph.completeGraph (Fin 4)) ω).parts,
          (4 : ℝ) ^ (1 - (1 / 2 : ℝ)) < (B.card : ℝ)} ∧
      (completeLoopEnsemble 4 1 1).real
        {ω | ∃ B ∈ (clusterPartition (SimpleGraph.completeGraph (Fin 4)) ω).parts,
          (4 : ℝ) ^ (1 - (1 / 2 : ℝ)) < (B.card : ℝ)} < 1 := by
  have hbench := completeGraph_benchmark_nonvacuous
  have hrpow4 : (4 : ℝ) ^ (1 - (1 / 2 : ℝ)) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  constructor
  · refine hbench.2.2.2.1.trans_le (measureReal_mono fun ω htop ↦ ?_)
    simp only [Set.mem_ofPred_eq] at htop ⊢
    let B := (clusterPartition (SimpleGraph.completeGraph (Fin 4)) ω).part 0
    refine ⟨B, (clusterPartition (SimpleGraph.completeGraph (Fin 4)) ω).part_mem.mpr
      (Finset.mem_univ 0), ?_⟩
    have hB_univ : B = Finset.univ := by
      ext x
      simp only [Finset.mem_univ, iff_true, B, mem_part_clusterPartition_iff]
      exact (clusterPartition_eq_top_iff _ _).mp htop 0 x
    rw [hrpow4, hB_univ, Finset.card_fin]; norm_num
  · let E_empty : Set (LoopConfig (SimpleGraph.completeGraph (Fin 4))) :=
      {ω | ∀ ξ ∈ (Set.univ : Set _), ω ξ = 0}
    have hm_empty : MeasurableSet E_empty := by
      have heq : E_empty = ⋂ ξ : DiscreteLoop (SimpleGraph.completeGraph (Fin 4)),
          {ω | ω ξ = 0} := by ext ω; simp [E_empty]
      rw [heq]
      exact MeasurableSet.iInter fun ξ ↦ (measurable_pi_apply ξ) (MeasurableSet.singleton 0)
    have hsub : {ω | ∃ B ∈ (clusterPartition (SimpleGraph.completeGraph (Fin 4)) ω).parts,
        (4 : ℝ) ^ (1 - (1 / 2 : ℝ)) < (B.card : ℝ)} ⊆ E_emptyᶜ := by
      rintro ω ⟨B, hB, hcard⟩ hempty
      simp only [E_empty, Set.mem_ofPred_eq, Set.mem_univ, forall_true_left] at hempty
      obtain ⟨x₀, hx₀⟩ :=
        (clusterPartition (SimpleGraph.completeGraph (Fin 4)) ω).nonempty_of_mem_parts hB
      have hB_eq : B = (clusterPartition (SimpleGraph.completeGraph (Fin 4)) ω).part x₀ :=
        ((clusterPartition (SimpleGraph.completeGraph (Fin 4)) ω).part_eq_of_mem hB hx₀).symm
      have hB_sub : B ⊆ {x₀} := fun y hy ↦ Finset.mem_singleton.mpr
        (reachable_eq_of_forall_zero hempty
          ((mem_part_clusterPartition_iff _ _ _ _).mp (hB_eq ▸ hy)).symm)
      have hle1 : (B.card : ℝ) ≤ 1 := by
        exact_mod_cast (Finset.card_le_card hB_sub).trans (by simp)
      linarith [hrpow4]
    have hprob_empty : 0 < (completeLoopEnsemble 4 1 1).real E_empty := by
      rw [completeLoopEnsemble_def, prob_all_zero_poissonLoopEnsemble
        (SimpleGraph.completeGraph (Fin 4)) zero_le_one (connected_completeGraph (Fin 4))
        (unitConductance_symm (Fin 4)) (unitConductance_nonneg (Fin 4))
        (unitConductance_pos_iff_adj (Fin 4)) (constKilling_nonneg (Fin 4) zero_le_one)
        (exists_constKilling_pos (Fin 4) one_pos) Set.univ]
      exact Real.exp_pos _
    calc
      (completeLoopEnsemble 4 1 1).real
          {ω | ∃ B ∈ (clusterPartition (SimpleGraph.completeGraph (Fin 4)) ω).parts,
            (4 : ℝ) ^ (1 - (1 / 2 : ℝ)) < (B.card : ℝ)}
        ≤ (completeLoopEnsemble 4 1 1).real E_emptyᶜ := measureReal_mono hsub
      _ = 1 - (completeLoopEnsemble 4 1 1).real E_empty := by
          rw [measureReal_compl hm_empty, probReal_univ]
      _ < 1 := by linarith

end BenchmarkNonvacuous

end Papers.arxiv_2504_16976
