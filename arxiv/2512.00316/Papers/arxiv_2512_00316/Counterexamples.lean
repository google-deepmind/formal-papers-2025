module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Onrina Chandra, Min-ge Xie, "Finite-Sample
   Valid Rank Confidence Sets for a Broad Class of Statistical and Machine Learning Models",
   arXiv:2512.00316 (v2), https://arxiv.org/abs/2512.00316. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_00316.CaseStudies
public import Papers.arxiv_2512_00316.Coverage
public import Papers.arxiv_2512_00316.Defs
public import Papers.arxiv_2512_00316.ExpectedSize
public import Papers.arxiv_2512_00316.ExpectedSizeHelpers
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.Probability.RandomMatrix.SpectralConcentration
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.Moments.Covariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Statement Discrepancies and Intended-Domain Joint Witness

Concrete probabilistic models on `TauCeti.Probability.uniformMeasure`,
`TauCeti.Probability.rademacherMeasure`, and finite product measures `Measure.pi`:

- **Part A (Discrepancy counterexamples)**:
  1. `counterexample_lemma1a_biased_variance`: continuous `K = 2` model on
     `TauCeti.Probability.uniformMeasure 0 1` with injective `θ₀`, `H (d ω) (U ω) = θ₀`,
     and `0 < variance (δ i j) P ≤ (1 / 2) ^ 2` violating Chebyshev and Markov bounds when
     `E[δ_{ij}] = 0` is omitted.
  2. `counterexample_lemma2_unconditional_A1` and `counterexample_corollary1_unconditional_A1`:
     continuous `K = 2` model satisfying exact recovery, `q_n = 1`, exact Borel coverage, and
     unconditional `\eqref{A1}` with `c_n = 1 / 2`, yet missing `candidateRankSet` with
     probability at least `1 / 2` for every `V ≥ 1`.
  3. `counterexample_lemma3_combinatorial_empty` and `counterexample_lemma3_small_budget`:
     non-constant Rademacher `±1` sub-Gaussian model (`K = 2`, `V = 1`) at
     `c = 2 * Real.exp (-6) ∈ (0, 2)` with negative `expectedSizeCutoff` and
     `expectedSizeBoundRHS < 1 = E[#candidateRankSet]` for `w₀ ∈ {1, 2}`.
- **Part B (`K = 4` joint witness)**:
  `intended_domain_joint_witness_fin_four`: `4`-population (`24` rankings) heteroscedastic
  continuous-noise model on `Measure.pi (fun _ : Fin 4 ↦ uniformMeasure (-1) 1)` applying
  `coverage_rankConfidenceSet`, `prob_discordanceCount_ge_le_of_variance`,
  `prob_discordanceCount_ge_le_of_subgaussian_uniform`, `prob_not_mem_candidateRankSet_exp_le`,
  `coverage_refinedRankConfidenceSet`, `expected_card_candidateRankSet_le`, and
  `expected_card_candidateRankSet_appendix_le` on an explicit `w₀ = 3` `1`-factorization.

## Source correspondence

- `\label{thm:disc-markov-ordered}`: `counterexample_lemma1a_biased_variance`.
- `\label{coverage-disc}` and `\label{subsec:refinedset}`:
  `counterexample_lemma2_unconditional_A1`, `counterexample_corollary1_unconditional_A1`.
- `\label{expectsize}` and `\eqref{eq:expected_size_bound_subg_sharp}`:
  `counterexample_lemma3_combinatorial_empty`, `counterexample_lemma3_small_budget`.
- Joint satisfiability across `\label{thm_rank_confidence_jrssb}`,
  and `\label{expectsize}`: `intended_domain_joint_witness_fin_four`.

## Formalization Notes

Certifies on genuine probability spaces with `Function.Injective θ₀` three statement discrepancies
in `arXiv:2512.00316v2`: (1) omission of `E[δ_{ij}] = 0` in `\label{thm:disc-markov-ordered}`(a),
(2) unconditional `\eqref{A1}` versus conditional neighborhood mass in `\label{coverage-disc}` and
Corollary 1, and (3) small discordance budgets `0 < c < 2` in `\label{expectsize}` where
`(c / 2 + 1) * (c / 2) ^ (c / 2) < 1` at `M(R) = ∅`.
-/

public section

namespace Papers.arxiv_2512_00316

open Finset MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-! ### Private measure, sub-Gaussian, and finite-ranking helpers -/

section PrivateHelpers

private lemma uniformMeasure_singleton_eq_zero (a b x : ℝ) :
    TauCeti.Probability.uniformMeasure a b {x} = 0 := by
  rw [TauCeti.Probability.uniformMeasure_apply]
  simp [measure_mono_null Set.inter_subset_left Real.volume_singleton]

private lemma uniformMeasure_Ioc_eq {a b c d : ℝ} (hab : a < b) (hac : a ≤ c) (hdb : d ≤ b) :
    TauCeti.Probability.uniformMeasure a b (Set.Ioc c d) =
      ENNReal.ofReal ((d - c) / (b - a)) := by
  have hinter : Set.Ioc c d ∩ Set.Ioc a b = Set.Ioc c d := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc]
    exact ⟨fun h ↦ h.1, fun ⟨hcx, hxd⟩ ↦ ⟨⟨hcx, hxd⟩, hac.trans_lt hcx, hxd.trans hdb⟩⟩
  rw [TauCeti.Probability.uniformMeasure_apply, hinter, Real.volume_Ioc,
    ENNReal.ofReal_div_of_pos (sub_pos.mpr hab), ENNReal.div_eq_inv_mul]

private lemma uniformMeasure_real_Ioc_eq {a b c d : ℝ} (hab : a < b) (hac : a ≤ c)
    (hcd : c ≤ d) (hdb : d ≤ b) :
    (TauCeti.Probability.uniformMeasure a b).real (Set.Ioc c d) = (d - c) / (b - a) := by
  rw [measureReal_def, uniformMeasure_Ioc_eq hab hac hdb]
  exact ENNReal.toReal_ofReal (div_nonneg (sub_nonneg.mpr hcd) (sub_nonneg.mpr hab.le))

private lemma probReal_eq_one_of_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : Set Ω} (h : ∀ᵐ ω ∂P, ω ∈ s) : P.real s = 1 := by
  refine le_antisymm measureReal_le_one ?_
  have hle : P.real Set.univ ≤ P.real s :=
    ENNReal.toReal_mono (measure_ne_top P s)
      (measure_mono_ae (by filter_upwards [h] with ω hω _ using hω))
  simpa [probReal_univ] using hle

private lemma identDistrib_eval_comp {ι α β : Type*} [Fintype ι] [MeasurableSpace α]
    [MeasurableSpace β] (ν : Measure α) [IsProbabilityMeasure ν] (i : ι) {g : α → β}
    (hg : Measurable g) :
    IdentDistrib (fun ω : ι → α ↦ g (ω i)) g (Measure.pi fun _ : ι ↦ ν) ν := by
  have hid0 : IdentDistrib (Function.eval i) id (Measure.pi fun _ : ι ↦ ν) ν :=
    { aemeasurable_fst := (measurable_pi_apply i).aemeasurable
      aemeasurable_snd := measurable_id.aemeasurable
      map_eq := by rw [Measure.map_id]; exact (measurePreserving_eval (fun _ : ι ↦ ν) i).map_eq }
  exact hid0.comp hg

private lemma exists_nat_exp_neg_mul_le {c₀ B : ℝ} (hc₀ : 0 < c₀) (hB : 0 ≤ B) :
    ∃ V : ℕ, 1 ≤ V ∧ Real.exp (-c₀ * (V : ℝ)) ≤ 1 / (B + 1) := by
  let V : ℕ := max 1 ⌈B / c₀⌉₊
  refine ⟨V, le_max_left 1 _, ?_⟩
  have hdiv : B / c₀ ≤ (V : ℝ) :=
    (Nat.le_ceil (B / c₀)).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have hB_le : B ≤ c₀ * (V : ℝ) := by
    simpa [mul_div_cancel₀ B hc₀.ne'] using mul_le_mul_of_nonneg_left hdiv hc₀.le
  have hexp : B + 1 ≤ Real.exp (c₀ * (V : ℝ)) := by linarith [Real.add_one_le_exp (c₀ * (V : ℝ))]
  rw [show -c₀ * (V : ℝ) = -(c₀ * (V : ℝ)) by ring, Real.exp_neg, one_div]
  exact inv_anti₀ (by linarith) hexp

private lemma hasSubgaussianMGF_id_rademacher :
    HasSubgaussianMGF (fun x : ℝ ↦ x) 1 TauCeti.Probability.rademacherMeasure where
  integrable_exp_mul t := TauCeti.Probability.integrable_exp_mul_id_rademacherMeasure t
  mgf_le t := by
    rw [show (fun x : ℝ ↦ x) = id from rfl, TauCeti.Probability.mgf_id_rademacherMeasure]
    simpa using Real.cosh_le_exp_half_sq t

private lemma ae_rademacher_eq_neg_one_or_one :
    ∀ᵐ x ∂TauCeti.Probability.rademacherMeasure, x = -1 ∨ x = 1 := by
  rw [ae_iff, TauCeti.Probability.rademacherMeasure_eq]; simp

private lemma iIndepFun_of_subsingleton {Ω ι : Type*} [MeasurableSpace Ω] [Subsingleton ι]
    {β : ι → Type*} [m : ∀ i, MeasurableSpace (β i)] (f : ∀ i, Ω → β i) (μ : Measure Ω)
    [IsProbabilityMeasure μ] : iIndepFun f μ := by
  rw [iIndepFun_iff]
  intro s f_sets _
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp
      (s.card_le_one.mpr fun a _ b _ ↦ Subsingleton.elim a b) with h0 | h1
  · rw [Finset.card_eq_zero.mp h0]; simp
  · obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp h1; simp

private lemma isPairMatching_subsingleton_fin2
    {M : Finset (Fin 2 × Fin 2)} (hM : IsPairMatching M) : Subsingleton M := by
  refine ⟨fun a b ↦ Subtype.ext ?_⟩
  have hord := isOrderedEdgeSet_iff.mp hM.isOrderedEdgeSet
  have ha := hord a.1 a.2; have hb := hord b.1 b.2
  rcases a with ⟨⟨a1, a2⟩, _⟩; rcases b with ⟨⟨b1, b2⟩, _⟩
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;> simp_all

private lemma injective_vec2 {a b : ℝ} (hab : a ≠ b) :
    Function.Injective (![a, b] : Fin 2 → ℝ) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

private lemma rankVector_vec2_of_lt {θ : Fin 2 → ℝ} (hlt : θ 0 < θ 1) :
    rankVector θ = ![1, 2] := by
  have := one_le_rankValue θ 0; have := rankValue_lt_of_lt hlt; have := rankValue_le θ 1
  ext k; rw [rankVector_apply]; fin_cases k <;> dsimp <;> omega

private lemma rankPermFinset_two_eq :
    rankPermFinset 2 = ({![1, 2], ![2, 1]} : Finset (Fin 2 → ℕ)) := by
  ext R
  rw [mem_rankPermFinset_iff, isRankPerm_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨σ, hσ⟩
    have hne : (σ 0 : ℕ) ≠ (σ 1 : ℕ) := Fin.val_ne_of_ne (σ.injective.ne (by decide))
    have := (σ 0).2; have := (σ 1).2
    have hcases : ((σ 0 : ℕ) = 0 ∧ (σ 1 : ℕ) = 1) ∨ ((σ 0 : ℕ) = 1 ∧ (σ 1 : ℕ) = 0) := by omega
    rcases hcases with ⟨c0, c1⟩ | ⟨c0, c1⟩
    · left; ext k; fin_cases k <;> [simpa [c0] using hσ 0; simpa [c1] using hσ 1]
    · right; ext k; fin_cases k <;> [simpa [c0] using hσ 0; simpa [c1] using hσ 1]
  · rintro (rfl | rfl)
    · have hperm :=
        isRankPerm_rankVector_of_injective (injective_vec2 (a := 0) (b := 1) (by norm_num))
      rwa [rankVector_vec2_of_lt (by norm_num), isRankPerm_iff] at hperm
    · have hperm :=
        isRankPerm_rankVector_of_injective (injective_vec2 (a := 1) (b := 0) (by norm_num))
      have hr : rankVector (![1, 0] : Fin 2 → ℝ) = ![2, 1] := by
        have := one_le_rankValue (![1, 0] : Fin 2 → ℝ) 1
        have := rankValue_lt_of_lt (θ := (![1, 0] : Fin 2 → ℝ)) (i := 1) (j := 0) (by norm_num)
        have := rankValue_le (![1, 0] : Fin 2 → ℝ) 0
        ext k; rw [rankVector_apply]; fin_cases k <;> dsimp <;> omega
      rwa [hr, isRankPerm_iff] at hperm

private lemma discordanceCount_fin2_eq_zero {D : Type*} (θhat : D → Fin 2 → ℝ) (d : D)
    (θ : Fin 2 → ℝ) (hnonneg : 0 ≤ (θhat d 0 - θhat d 1) * (θ 0 - θ 1)) :
    discordanceCount θhat d θ = 0 := by
  rw [discordanceCount_eq_two_mul_card_mismatchSet]
  have hempty : mismatchSet θhat d (rankVector θ) = ∅ := by
    ext ⟨i, j⟩
    simp only [mem_mismatchSet_rankVector_iff, Finset.notMem_empty, iff_false, not_and]
    intro hlt
    have hp : (i, j) = (0, 1) := by fin_cases i <;> fin_cases j <;> simp_all
    rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; linarith
  simp [hempty]

private lemma discordanceCount_fin2_eq_two {D : Type*} (θhat : D → Fin 2 → ℝ) (d : D)
    (θ : Fin 2 → ℝ) (hneg : (θhat d 0 - θhat d 1) * (θ 0 - θ 1) < 0) :
    discordanceCount θhat d θ = 2 := by
  rw [discordanceCount_eq_two_mul_card_mismatchSet]
  have hsing : mismatchSet θhat d (rankVector θ) = {(0, 1)} := by
    ext ⟨i, j⟩
    rw [mem_mismatchSet_rankVector_iff, Finset.mem_singleton]
    exact ⟨fun ⟨hlt, _⟩ ↦ by fin_cases i <;> fin_cases j <;> simp_all,
      fun h ↦ by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact ⟨by decide, hneg⟩⟩
  simp [hsing]

end PrivateHelpers

/-! ### Part A.1: Biased-contrast counterexample for Lemma 1(a) -/

section CounterexampleLemma1a

/-- On the continuous probability space `P = TauCeti.Probability.uniformMeasure 0 1` with
distinct true scores `θ₀ = ![0, 1]` and exact model recovery `H (d ω) (U ω) = θ₀`, the biased
estimator `θhat y = ![y + 2, 0]` has strictly positive bounded pairwise contrast variance
`0 < variance (δ i j) P = 1 / 12 ≤ (1 / 2) ^ 2` for all `i ≠ j`, yet violates both the pairwise
Chebyshev tail bound and the summed discordance Markov bound when the zero-mean hypothesis
`E[δ_{ij}] = 0` is omitted. -/
theorem counterexample_lemma1a_biased_variance :
    let P : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
    let θ₀ : Fin 2 → ℝ := ![0, 1]
    let H : ℝ → ℝ → Fin 2 → ℝ := fun y u ↦ ![y - u, 1 + y - u]
    let d : ℝ → ℝ := id
    let U : ℝ → ℝ := id
    let θhat : ℝ → Fin 2 → ℝ := fun y ↦ ![y + 2, 0]
    let m : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
    let c : ℝ := 1
    Function.Injective θ₀ ∧
      (∀ ω : ℝ, H (d ω) (U ω) = θ₀) ∧
      0 < c ∧ (∀ i j : Fin 2, 0 < m i j) ∧
      (∀ i j : Fin 2, i ≠ j →
        MemLp (fun ω ↦ (θhat (d ω) i - θhat (d ω) j) - (θ₀ i - θ₀ j)) 2 P) ∧
      (∀ i j : Fin 2, i ≠ j →
        0 < variance (fun ω ↦ (θhat (d ω) i - θhat (d ω) j) - (θ₀ i - θ₀ j)) P ∧
          variance (fun ω ↦ (θhat (d ω) i - θhat (d ω) j) - (θ₀ i - θ₀ j)) P ≤ (m i j) ^ 2) ∧
      (m 0 1) ^ 2 / (θ₀ 0 - θ₀ 1) ^ 2 <
        P.real {ω | |θ₀ 0 - θ₀ 1| ≤ |(θhat (d ω) 0 - θhat (d ω) 1) - (θ₀ 0 - θ₀ 1)|} ∧
      (∑ p ∈ Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ p.1 ≠ p.2),
          (m p.1 p.2) ^ 2 / (θ₀ p.1 - θ₀ p.2) ^ 2) / c <
        P.real {ω | c ≤ (discordanceCount θhat (d ω) θ₀ : ℝ)} := by
  dsimp only [id]
  have hmem_id : MemLp (fun ω : ℝ ↦ ω) 2 (TauCeti.Probability.uniformMeasure 0 1) := by
    refine MemLp.of_bound measurable_id.aestronglyMeasurable 1 ?_
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos hω.1]; exact hω.2
  have hmem_pos : MemLp (fun ω : ℝ ↦ ω + 3) 2 (TauCeti.Probability.uniformMeasure 0 1) :=
    hmem_id.add (memLp_const 3)
  have hvar_pos :
      variance (fun ω : ℝ ↦ ω + 3) (TauCeti.Probability.uniformMeasure 0 1) = 1 / 12 := by
    rw [variance_add_const (X := fun ω : ℝ ↦ ω) measurable_id.aestronglyMeasurable 3]
    change variance id (TauCeti.Probability.uniformMeasure 0 1) = 1 / 12
    rw [TauCeti.Probability.variance_id_uniformMeasure zero_lt_one]; norm_num
  have hvar_neg :
      variance (fun ω : ℝ ↦ -(ω + 3)) (TauCeti.Probability.uniformMeasure 0 1) = 1 / 12 := by
    change variance (-(fun ω : ℝ ↦ ω + 3)) (TauCeti.Probability.uniformMeasure 0 1) = 1 / 12
    rw [variance_neg, hvar_pos]
  have hfn01 : (fun ω : ℝ ↦ ((![ω + 2, 0] : Fin 2 → ℝ) 0 - (![ω + 2, 0] : Fin 2 → ℝ) 1) -
      ((![0, 1] : Fin 2 → ℝ) 0 - (![0, 1] : Fin 2 → ℝ) 1)) = fun ω ↦ ω + 3 := by
    ext ω; simp; ring
  have hfn10 : (fun ω : ℝ ↦ ((![ω + 2, 0] : Fin 2 → ℝ) 1 - (![ω + 2, 0] : Fin 2 → ℝ) 0) -
      ((![0, 1] : Fin 2 → ℝ) 1 - (![0, 1] : Fin 2 → ℝ) 0)) = fun ω ↦ -(ω + 3) := by
    ext ω; simp; ring
  refine ⟨injective_vec2 (by norm_num), fun ω ↦ by ext k; fin_cases k <;> simp, by norm_num,
    fun _ _ ↦ by norm_num, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · exact absurd rfl hij
    · rw [hfn01]; exact hmem_pos
    · rw [hfn10]; exact hmem_pos.neg
    · exact absurd rfl hij
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · exact absurd rfl hij
    · rw [hfn01, hvar_pos]; norm_num
    · rw [hfn10, hvar_neg]; norm_num
    · exact absurd rfl hij
  · have hp1 : (TauCeti.Probability.uniformMeasure 0 1).real
        {ω : ℝ | |(![0, 1] : Fin 2 → ℝ) 0 - (![0, 1] : Fin 2 → ℝ) 1| ≤
          |((![ω + 2, 0] : Fin 2 → ℝ) 0 - (![ω + 2, 0] : Fin 2 → ℝ) 1) -
            ((![0, 1] : Fin 2 → ℝ) 0 - (![0, 1] : Fin 2 → ℝ) 1)|} = 1 := by
      refine probReal_eq_one_of_ae ?_
      filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with ω hω
      change |(0 : ℝ) - 1| ≤ |(ω + 2 - 0) - (0 - 1)|
      rw [show (0 : ℝ) - 1 = -1 by ring, abs_neg, abs_one,
        show (ω + 2 - 0) - -1 = ω + 3 by ring, abs_of_pos (by linarith [hω.1])]
      linarith [hω.1]
    rw [hp1]; norm_num
  · have hdisc1 : (TauCeti.Probability.uniformMeasure 0 1).real
        {ω : ℝ | (1 : ℝ) ≤ (discordanceCount
          (fun y : ℝ ↦ (![y + 2, 0] : Fin 2 → ℝ)) ω (![0, 1] : Fin 2 → ℝ) : ℝ)} = 1 := by
      refine probReal_eq_one_of_ae ?_
      filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with ω hω
      have h2 := discordanceCount_fin2_eq_two (fun y : ℝ ↦ (![y + 2, 0] : Fin 2 → ℝ)) ω
        (![0, 1] : Fin 2 → ℝ) (by simp; linarith [hω.1])
      rw [h2]; norm_num
    have hset : Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ p.1 ≠ p.2) = {(0, 1), (1, 0)} := by
      decide
    rw [hdisc1, hset, Finset.sum_pair (by decide)]; norm_num

end CounterexampleLemma1a

/-! ### Part A.2: Reversed-Jensen counterexamples for Lemma 2 and Corollary 1 -/

section CounterexampleLemma2AndCorollary1

private lemma uniform_miss_set_measure_eq_half (V : ℕ) :
    let μU : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
    let μV : Measure (Fin V → ℝ) := Measure.pi fun _ : Fin V ↦ μU
    let F : Set (ℝ × (Fin V → ℝ)) :=
      (Set.Ioc 0 (1 / 2) ×ˢ Set.univ) \ ⋃ b : Fin V, {p : ℝ × (Fin V → ℝ) | p.2 b = p.1}
    MeasurableSet F ∧ (μU.prod μV).real F = 1 / 2 := by
  dsimp only
  let μU : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  let μV : Measure (Fin V → ℝ) := Measure.pi fun _ : Fin V ↦ μU
  let diag : Fin V → Set (ℝ × (Fin V → ℝ)) := fun b ↦ {p | p.2 b = p.1}
  have hdiag_meas : ∀ b : Fin V, MeasurableSet (diag b) := fun b ↦
    measurableSet_eq_fun ((measurable_pi_apply b).comp measurable_snd) measurable_fst
  have hF_meas : MeasurableSet ((Set.Ioc 0 (1 / 2) ×ˢ (Set.univ : Set (Fin V → ℝ))) \
      ⋃ b : Fin V, diag b) :=
    (measurableSet_Ioc.prod MeasurableSet.univ).diff (MeasurableSet.iUnion hdiag_meas)
  have hdiag_zero : ∀ b : Fin V, (μU.prod μV) (diag b) = 0 := by
    intro b; rw [Measure.prod_apply (hdiag_meas b)]
    have hsec : ∀ u : ℝ, μV (Prod.mk u ⁻¹' diag b) = 0 := fun u ↦ by
      change μV (Function.eval b ⁻¹' ({u} : Set ℝ)) = 0
      rw [(measurePreserving_eval (fun _ : Fin V ↦ μU) b).measure_preimage
        (measurableSet_singleton u).nullMeasurableSet]
      exact uniformMeasure_singleton_eq_zero 0 1 u
    simp [hsec]
  refine ⟨hF_meas, ?_⟩
  rw [measureReal_def, measure_sdiff_null (measure_iUnion_null hdiag_zero), Measure.prod_prod,
    measure_univ, mul_one, ← measureReal_def,
    uniformMeasure_real_Ioc_eq zero_lt_one le_rfl (by norm_num) (by norm_num)]
  norm_num

/-- Two-population score map `H y u' = if 1 / 2 < y ∨ u' = y then ![0, 1] else ![1, 0]` for the
continuous uniform counterexamples under an unconditional joint neighborhood mass bound. -/
noncomputable def uncondScoreH (y u' : ℝ) : Fin 2 → ℝ :=
  @ite _ (1 / 2 < y ∨ u' = y) (Classical.propDecidable _) ![0, 1] ![1, 0]

/-- Definitional expansion of `uncondScoreH`. -/
lemma uncondScoreH_def (y u' : ℝ) [Decidable (1 / 2 < y ∨ u' = y)] :
    uncondScoreH y u' = if 1 / 2 < y ∨ u' = y then ![0, 1] else ![1, 0] :=
  congrArg (fun d ↦ @ite _ (1 / 2 < y ∨ u' = y) d (![0, 1] : Fin 2 → ℝ) ![1, 0])
    (Subsingleton.elim _ _)

/-- Neighborhood map `Q u = if 1 / 2 < u then Set.univ else {u}` achieving unconditional product
probability `1 / 2` on `TauCeti.Probability.uniformMeasure 0 1` while assigning zero conditional
probability on `Set.Ioc 0 (1 / 2)`. -/
noncomputable def uncondNeighborhoodQ (u : ℝ) : Set ℝ :=
  @ite _ (1 / 2 < u) (Classical.propDecidable _) Set.univ {u}

/-- Definitional expansion of `uncondNeighborhoodQ`. -/
lemma uncondNeighborhoodQ_def (u : ℝ) [Decidable (1 / 2 < u)] :
    uncondNeighborhoodQ u = if 1 / 2 < u then Set.univ else {u} :=
  congrArg (fun d ↦ @ite _ (1 / 2 < u) d (Set.univ : Set ℝ) {u}) (Subsingleton.elim _ _)

private lemma not_mem_candidate_of_miss {V : ℕ} {u : ℝ} {ωV : Fin V → ℝ}
    (hu : u ≤ 1 / 2) (hmiss : ∀ b : Fin V, ωV b ≠ u) :
    rankVector (![0, 1] : Fin 2 → ℝ) ∉
      candidateRankSet uncondScoreH (fun _ : ℝ ↦ (![0, 1] : Fin 2 → ℝ)) 1 u ωV := by
  classical
  rw [mem_candidateRankSet_iff]
  rintro ⟨b, hrank, _⟩
  have hcond : ¬ ((1 : ℝ) / 2 < u ∨ ωV b = u) := by
    rintro (hlt | heq)
    · linarith
    · exact hmiss b heq
  rw [uncondScoreH_def, ite_eq_right_iff.mpr fun h ↦ absurd h hcond] at hrank
  have hord := (strictOrder_iff_of_rankVector_eq hrank 0 1).mpr (by norm_num)
  norm_num at hord

/-- On `μU = TauCeti.Probability.uniformMeasure 0 1` and its `V`-fold product measure
`Measure.pi (fun _ : Fin V ↦ μU)`, `uncondScoreH` and `uncondNeighborhoodQ` satisfy exact model
recovery everywhere, zero discordance probability `q_n = 1`, and unconditional joint neighborhood
mass `c_n = 1 / 2`, yet `R₀` misses `candidateRankSet` with probability at least `1 / 2` for
every `V ≥ 1`, ruling out exponential decay `(1 - q_n) + exp (-c₀ * V)` without conditional
neighborhood mass. -/
theorem counterexample_lemma2_unconditional_A1 :
    let μU : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
    let θ₀ : Fin 2 → ℝ := ![0, 1]
    let R₀ : Fin 2 → ℕ := rankVector θ₀
    let θhat : ℝ → Fin 2 → ℝ := fun _ ↦ ![0, 1]
    let c : ℝ := 1
    let c_n : ℝ := 1 / 2
    Function.Injective θ₀ ∧ 0 < c ∧ 0 < c_n ∧ c_n ≤ 1 ∧
      (∀ V : ℕ, (∀ b : Fin V, Measurable (fun ωV : Fin V → ℝ ↦ ωV b)) ∧
        iIndepFun (fun (b : Fin V) (ωV : Fin V → ℝ) ↦ ωV b)
          (Measure.pi fun _ : Fin V ↦ μU)) ∧
      MeasurableSet {q : ℝ × ℝ | q.2 ∈ uncondNeighborhoodQ q.1} ∧
      (∀ u : ℝ, rankVector (uncondScoreH u u) = R₀) ∧
      (∀ u ustar : ℝ, ustar ∈ uncondNeighborhoodQ u → rankVector (uncondScoreH u ustar) = R₀) ∧
      μU.real {u : ℝ | (discordanceCount θhat u θ₀ : ℝ) < c} = 1 ∧
      c_n ≤ (μU.prod μU).real {q : ℝ × ℝ | q.2 ∈ uncondNeighborhoodQ q.1} ∧
      (∀ V : ℕ, 1 ≤ V →
        1 / 2 ≤ (μU.prod (Measure.pi fun _ : Fin V ↦ μU)).real
          {p : ℝ × (Fin V → ℝ) | R₀ ∉ candidateRankSet uncondScoreH θhat c p.1 p.2}) ∧
      ¬ ∃ c₀ > 0, ∀ V : ℕ, 1 ≤ V →
        (μU.prod (Measure.pi fun _ : Fin V ↦ μU)).real
          {p : ℝ × (Fin V → ℝ) | R₀ ∉ candidateRankSet uncondScoreH θhat c p.1 p.2} ≤
          (1 - μU.real {u : ℝ | (discordanceCount θhat u θ₀ : ℝ) < c}) +
            Real.exp (-c₀ * (V : ℝ)) := by
  classical
  dsimp only
  let μU : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  have hQ_meas : MeasurableSet {q : ℝ × ℝ | q.2 ∈ uncondNeighborhoodQ q.1} := by
    have hset : {q : ℝ × ℝ | q.2 ∈ uncondNeighborhoodQ q.1} =
        (Prod.fst ⁻¹' Set.Ioi (1 / 2)) ∪ {q : ℝ × ℝ | q.2 = q.1} := by
      ext ⟨u, u'⟩
      change u' ∈ uncondNeighborhoodQ u ↔ (1 : ℝ) / 2 < u ∨ u' = u
      rw [uncondNeighborhoodQ_def]
      by_cases h : (1 : ℝ) / 2 < u
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
        exact ⟨fun _ ↦ Or.inl h, fun _ ↦ Set.mem_univ u'⟩
      · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h, Set.mem_singleton_iff]
        exact ⟨Or.inr, fun hor ↦ hor.resolve_left h⟩
    rw [hset]
    exact (measurable_fst measurableSet_Ioi).union
      (measurableSet_eq_fun measurable_snd measurable_fst)
  have hqn : μU.real {u : ℝ |
      (discordanceCount (fun _ : ℝ ↦ (![0, 1] : Fin 2 → ℝ)) u (![0, 1] : Fin 2 → ℝ) : ℝ) < 1} =
      1 :=
    probReal_eq_one_of_ae (Filter.Eventually.of_forall fun u ↦ by
      simp [discordanceCount_fin2_eq_zero (fun _ : ℝ ↦ (![0, 1] : Fin 2 → ℝ)) u
        (![0, 1] : Fin 2 → ℝ) (by norm_num)])
  have hA1 : (1 / 2 : ℝ) ≤ (μU.prod μU).real {q : ℝ × ℝ | q.2 ∈ uncondNeighborhoodQ q.1} := by
    have hsub : Set.Ioc (1 / 2) 1 ×ˢ (Set.univ : Set ℝ) ⊆
        {q : ℝ × ℝ | q.2 ∈ uncondNeighborhoodQ q.1} := by
      rintro ⟨u, u'⟩ ⟨hu, _⟩
      change u' ∈ uncondNeighborhoodQ u
      rw [uncondNeighborhoodQ_def, ite_eq_left_iff.mpr fun hn ↦ absurd hu.1 hn]
      exact Set.mem_univ u'
    have hprod_eq : (μU.prod μU).real (Set.Ioc (1 / 2) 1 ×ˢ (Set.univ : Set ℝ)) = 1 / 2 := by
      rw [measureReal_prod_prod,
        uniformMeasure_real_Ioc_eq zero_lt_one (by norm_num) (by norm_num) le_rfl, probReal_univ]
      norm_num
    exact hprod_eq ▸ measureReal_mono hsub
  have hmiss : ∀ V : ℕ, 1 / 2 ≤ (μU.prod (Measure.pi fun _ : Fin V ↦ μU)).real
      {p : ℝ × (Fin V → ℝ) | rankVector (![0, 1] : Fin 2 → ℝ) ∉
        candidateRankSet uncondScoreH (fun _ : ℝ ↦ (![0, 1] : Fin 2 → ℝ)) 1 p.1 p.2} := by
    intro V
    obtain ⟨_, hF_eq⟩ := uniform_miss_set_measure_eq_half V
    rw [← hF_eq]
    refine measureReal_mono fun ⟨u, ωV⟩ ⟨⟨hu, _⟩, hnot⟩ ↦ ?_
    exact not_mem_candidate_of_miss hu.2 fun b hb ↦ hnot (Set.mem_iUnion.mpr ⟨b, hb⟩)
  refine ⟨injective_vec2 (by norm_num), by norm_num, by norm_num, by norm_num,
    fun V ↦ ⟨fun b ↦ measurable_pi_apply b, iIndepFun_pi fun _ ↦ aemeasurable_id⟩,
    hQ_meas, fun u ↦ by
      rw [uncondScoreH_def, ite_eq_left_iff.mpr fun hn ↦ absurd (Or.inr rfl) hn],
    ?_, hqn, hA1, fun V _ ↦ hmiss V, ?_⟩
  · intro u ustar hu
    rw [uncondNeighborhoodQ_def] at hu
    by_cases h : (1 : ℝ) / 2 < u
    · rw [uncondScoreH_def, ite_eq_left_iff.mpr fun hn ↦ absurd (Or.inl h) hn]
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h, Set.mem_singleton_iff] at hu
      rw [hu, uncondScoreH_def, ite_eq_left_iff.mpr fun hn ↦ absurd (Or.inr rfl) hn]
  · rintro ⟨c₀, hc₀, hbound⟩
    obtain ⟨V, hV1, hexp_le⟩ := exists_nat_exp_neg_mul_le hc₀ (B := 2) (by norm_num)
    have hle := hbound V hV1
    rw [hqn] at hle
    linarith [hmiss V]

/-- Under the continuous uniform model on `TauCeti.Probability.uniformMeasure 0 1` with exact
Borel pivot coverage `1 - α = 3 / 4` for every `θ`, discordance slack `ζ = 0`, and unconditional
joint neighborhood mass `1 / 2`, the refined rank confidence set coverage stays at most `1 / 2`
for every `V ≥ 1`, ruling out `1 - α - ζ - exp (-c₀ * V)` coverage without conditional
neighborhood mass. -/
theorem counterexample_corollary1_unconditional_A1 :
    let μU : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
    let θ₀ : Fin 2 → ℝ := ![0, 1]
    let S_param : (Fin 2 → ℝ) → Fin 2 → ℝ := id
    let T : ℝ → (Fin 2 → ℝ) → ℝ := fun u _ ↦ u
    let B : (Fin 2 → ℝ) → Set ℝ := fun _ ↦ Set.Ioc (1 / 4) 1
    let θhat : ℝ → Fin 2 → ℝ := fun _ ↦ ![0, 1]
    let I : Finset (Fin 2) := Finset.univ
    let c : ℝ := 1
    let α : ℝ := 1 / 4
    let ζ : ℝ := 0
    Function.Injective θ₀ ∧ 0 < α ∧ α < 1 ∧ 0 ≤ ζ ∧
      (∀ u : ℝ, rankVector (uncondScoreH u u) = rankVector (S_param θ₀)) ∧
      (∀ θ : Fin 2 → ℝ, μU.real {u : ℝ | T u θ ∈ B θ} = 1 - α) ∧
      1 - μU.real {u : ℝ | (discordanceCount θhat u (S_param θ₀) : ℝ) < c} ≤ ζ ∧
      (1 / 2 : ℝ) ≤ (μU.prod μU).real {q : ℝ × ℝ | q.2 ∈ uncondNeighborhoodQ q.1} ∧
      (∀ u ustar : ℝ, ustar ∈ uncondNeighborhoodQ u →
        rankVector (uncondScoreH u ustar) = rankVector (S_param θ₀)) ∧
      (∀ V : ℕ, 1 ≤ V →
        (μU.prod (Measure.pi fun _ : Fin V ↦ μU)).real {p : ℝ × (Fin V → ℝ) |
          rankSubset (rankVector (S_param θ₀)) I ∈
            refinedRankConfidenceSet uncondScoreH S_param T B θhat c I p.1 p.2} ≤ 1 / 2) ∧
      ¬ ∃ c₀ > 0, ∀ V : ℕ, 1 ≤ V →
        1 - α - ζ - Real.exp (-c₀ * (V : ℝ)) ≤
          (μU.prod (Measure.pi fun _ : Fin V ↦ μU)).real {p : ℝ × (Fin V → ℝ) |
            rankSubset (rankVector (S_param θ₀)) I ∈
              refinedRankConfidenceSet uncondScoreH S_param T B θhat c I p.1 p.2} := by
  dsimp only
  obtain ⟨hinj, _, _, _, _, _, hmod, hQrank, hqn, hA1, _, _⟩ :=
    counterexample_lemma2_unconditional_A1
  let μU : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  have hcov_le : ∀ V : ℕ,
      (μU.prod (Measure.pi fun _ : Fin V ↦ μU)).real {p : ℝ × (Fin V → ℝ) |
        rankSubset (rankVector (id (![0, 1] : Fin 2 → ℝ))) Finset.univ ∈
          refinedRankConfidenceSet uncondScoreH id (fun u _ ↦ u) (fun _ ↦ Set.Ioc (1 / 4) 1)
            (fun _ : ℝ ↦ (![0, 1] : Fin 2 → ℝ)) 1 Finset.univ p.1 p.2} ≤ 1 / 2 := by
    intro V
    let F : Set (ℝ × (Fin V → ℝ)) :=
      (Set.Ioc 0 (1 / 2) ×ˢ Set.univ) \ ⋃ b : Fin V, {p : ℝ × (Fin V → ℝ) | p.2 b = p.1}
    obtain ⟨hF_meas, hF_eq⟩ := uniform_miss_set_measure_eq_half V
    have hsub : {p : ℝ × (Fin V → ℝ) |
        rankSubset (rankVector (id (![0, 1] : Fin 2 → ℝ))) Finset.univ ∈
          refinedRankConfidenceSet uncondScoreH id (fun u _ ↦ u) (fun _ ↦ Set.Ioc (1 / 4) 1)
            (fun _ : ℝ ↦ (![0, 1] : Fin 2 → ℝ)) 1 Finset.univ p.1 p.2} ⊆ Fᶜ := by
      rintro ⟨u, ωV⟩ href ⟨⟨hu, _⟩, hnot⟩
      obtain ⟨_, R, hRcand, hRsub⟩ := mem_refinedRankConfidenceSet_iff.mp href
      have hReq : R = rankVector (![0, 1] : Fin 2 → ℝ) := by
        ext k; simpa [rankSubset_apply] using congrFun hRsub ⟨k, Finset.mem_univ k⟩
      rw [hReq] at hRcand
      exact not_mem_candidate_of_miss hu.2 (fun b hb ↦ hnot (Set.mem_iUnion.mpr ⟨b, hb⟩)) hRcand
    calc (μU.prod (Measure.pi fun _ : Fin V ↦ μU)).real _
        ≤ (μU.prod (Measure.pi fun _ : Fin V ↦ μU)).real Fᶜ := measureReal_mono hsub
      _ = 1 - (μU.prod (Measure.pi fun _ : Fin V ↦ μU)).real F :=
          probReal_compl_eq_one_sub hF_meas
      _ = 1 / 2 := by rw [hF_eq]; norm_num
  refine ⟨hinj, by norm_num, by norm_num, by norm_num, hmod, ?_, ?_, hA1, hQrank,
    fun V _ ↦ hcov_le V, ?_⟩
  · intro _
    have heq := uniformMeasure_real_Ioc_eq (a := 0) (b := 1) (c := 1 / 4) (d := 1)
      zero_lt_one (by norm_num) (by norm_num) le_rfl
    simpa [Set.Ioc] using heq.trans (by norm_num)
  · rw [show id (![0, 1] : Fin 2 → ℝ) = (![0, 1] : Fin 2 → ℝ) from rfl, hqn]; norm_num
  · rintro ⟨c₀, hc₀, hbound⟩
    obtain ⟨V, hV1, hexp_le⟩ := exists_nat_exp_neg_mul_le hc₀ (B := 4) (by norm_num)
    linarith [hbound V hV1, hcov_le V]

end CounterexampleLemma2AndCorollary1

/-! ### Part A.3: Small-budget counterexamples for Lemma 3 -/

section CounterexampleLemma3

private lemma exp_neg_six_bounds :
    (1 / 4096 : ℝ) ≤ Real.exp (-6) ∧ Real.exp (-6) ≤ 1 / 7 ∧ Real.exp (-6) < 1 := by
  refine ⟨?_, ?_, Real.exp_lt_one_iff.mpr (by norm_num)⟩
  · have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2)]
    have hpow : (1 / 2 : ℝ) ^ 12 ≤ (Real.exp (-1 / 2)) ^ 12 :=
      pow_le_pow_left₀ (by norm_num) hhalf 12
    rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; exact hpow
  · rw [Real.exp_neg]
    have hinv := inv_anti₀ (by norm_num) (show (7 : ℝ) ≤ Real.exp 6 by
      linarith [Real.add_one_le_exp 6])
    linarith

private lemma rpow_exp_neg_six :
    (Real.exp (-6)) ^ (Real.exp (-6)) = Real.exp (-6 * Real.exp (-6)) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos (-6)), Real.log_exp]

/-- For the empty mismatch set `M = ∅` and small positive discordance budget
`c = 2 * Real.exp (-6) ∈ (0, 2)`, `#M = 0 < c / 2` and the subset/binomial sum
`∑_{t = 0}^{⌊c / 2⌋} (#M).choose t` equals `1`, whereas both `(c / 2 + 1) * (#M) ^ (c / 2) = 0`
and `(c / 2 + 1) * (c / 2) ^ (c / 2)` are strictly less than `1`. -/
theorem counterexample_lemma3_combinatorial_empty :
    let M : Finset (Fin 2 × Fin 2) := ∅
    let c : ℝ := 2 * Real.exp (-6)
    0 < c ∧ c < 2 ∧ (#M : ℝ) < c / 2 ∧
      (#(M.powerset.filter fun T ↦ (#T : ℝ) ≤ c / 2) : ℝ) = 1 ∧
      (∑ t ∈ Finset.range (⌊c / 2⌋₊ + 1), ((#M).choose t : ℝ)) = 1 ∧
      (c / 2 + 1) * (#M : ℝ) ^ (c / 2) <
        ∑ t ∈ Finset.range (⌊c / 2⌋₊ + 1), ((#M).choose t : ℝ) ∧
      (c / 2 + 1) * (c / 2) ^ (c / 2) <
        ∑ t ∈ Finset.range (⌊c / 2⌋₊ + 1), ((#M).choose t : ℝ) := by
  dsimp only
  let x : ℝ := Real.exp (-6)
  have hx_pos : 0 < x := Real.exp_pos (-6)
  have hx_lt1 : x < 1 := exp_neg_six_bounds.2.2
  have hcdiv : 2 * Real.exp (-6) / 2 = x := by dsimp [x]; ring
  have hfloor : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr hx_lt1
  have hpowset : ((∅ : Finset (Fin 2 × Fin 2)).powerset.filter fun T ↦ (#T : ℝ) ≤ x) = {∅} := by
    ext T; simp only [Finset.powerset_empty, Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simp [h, hx_pos.le]⟩⟩
  have hcomb : (x + 1) * x ^ x < 1 := by
    have h1 : x + 1 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    calc (x + 1) * x ^ x
        = (x + 1) * Real.exp (-6 * x) := by rw [rpow_exp_neg_six]
      _ ≤ Real.exp x * Real.exp (-6 * x) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (-5 * x) := by rw [← Real.exp_add]; ring_nf
      _ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine ⟨mul_pos zero_lt_two (Real.exp_pos (-6)), by linarith,
    by rw [hcdiv, Finset.card_empty, Nat.cast_zero]; exact hx_pos,
    by rw [hcdiv, hpowset, Finset.card_singleton, Nat.cast_one],
    by rw [hcdiv, hfloor]; simp,
    by rw [hcdiv, hfloor, Finset.card_empty, Nat.cast_zero, Real.zero_rpow hx_pos.ne']; simp,
    by rw [hcdiv, hfloor]; simpa using hcomb⟩

private lemma lemma3_small_budget_rhs_lt_one {w₀ : ℕ} (hw1 : 1 ≤ w₀) (hw2 : w₀ ≤ 2) :
    let clamp : ℝ → ℝ := fun u ↦ max (-1) (min 1 u)
    let d : ℝ → Fin 2 → ℝ := fun ωU ↦ ![clamp ωU, 200]
    let c : ℝ := 2 * Real.exp (-6)
    let rate : ℝ := (200 : ℝ) ^ 2 * (pairCount 2 : ℝ) / ((w₀ : ℝ) * ((1 : ℝ≥0) : ℝ))
    let gtilde : ℝ :=
      (c / 2 +
        Real.log ((c / 2 + 1) * (c / 2) ^ (c / 2) *
          (1 + c + c ^ 2 * Real.exp (-(200 : ℝ) ^ 2 / (8 * ((1 : ℝ≥0) : ℝ))))) +
        Real.log ((1 : ℕ) : ℝ)) / rate
    gtilde < 0 ∧
      ∀ ωU : ℝ,
        (#((rankPermFinset 2).filter fun R ↦
            normalizedDiscordance id (d ωU) R ≤ gtilde) : ℝ) +
          ∑ R ∈ (rankPermFinset 2).filter (fun R ↦
            gtilde < normalizedDiscordance id (d ωU) R),
            Real.exp (-rate * (normalizedDiscordance id (d ωU) R - gtilde)) < 1 := by
  dsimp only
  let clamp : ℝ → ℝ := fun u ↦ max (-1) (min 1 u)
  let d : ℝ → Fin 2 → ℝ := fun ωU ↦ ![clamp ωU, 200]
  let x : ℝ := Real.exp (-6)
  let c : ℝ := 2 * x
  have hclamp_le : ∀ u : ℝ, clamp u ≤ 1 := fun u ↦ max_le (by norm_num) (min_le_left 1 u)
  have hx_bounds := exp_neg_six_bounds
  have hx_pos : 0 < x := Real.exp_pos (-6)
  have hpc2 : (pairCount 2 : ℝ) = 1 := by rw [pairCount_def]; norm_num
  let rate : ℝ := (200 : ℝ) ^ 2 * (pairCount 2 : ℝ) / ((w₀ : ℝ) * ((1 : ℝ≥0) : ℝ))
  have hrate_ge : 20000 ≤ rate := by
    dsimp [rate]; rw [hpc2]
    have hw_pos : (0 : ℝ) < (w₀ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hw_le : (w₀ : ℝ) ≤ 2 := Nat.cast_le.mpr hw2
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hrate_pos : 0 < rate := by linarith
  let arg : ℝ := (c / 2 + 1) * (c / 2) ^ (c / 2) *
    (1 + c + c ^ 2 * Real.exp (-(200 : ℝ) ^ 2 / (8 * ((1 : ℝ≥0) : ℝ))))
  let num : ℝ := c / 2 + Real.log arg + Real.log ((1 : ℕ) : ℝ)
  have hcdiv : c / 2 = x := by dsimp [c, x]; ring
  have hnum_le : num ≤ -1 / 4096 := by
    have hf1_pos : 0 < x + 1 := by linarith
    have hf2_pos : 0 < x ^ x := Real.rpow_pos_of_pos hx_pos x
    have hf3_pos : 0 < 1 + c + c ^ 2 *
        Real.exp (-(200 : ℝ) ^ 2 / (8 * ((1 : ℝ≥0) : ℝ))) := by positivity
    have hlog_split : Real.log arg = Real.log (x + 1) + Real.log (x ^ x) +
        Real.log (1 + c + c ^ 2 * Real.exp (-(200 : ℝ) ^ 2 / (8 * ((1 : ℝ≥0) : ℝ)))) := by
      dsimp only [arg]
      rw [hcdiv, Real.log_mul (mul_pos hf1_pos hf2_pos).ne' hf3_pos.ne',
        Real.log_mul hf1_pos.ne' hf2_pos.ne']
    have hlog1 : Real.log (x + 1) ≤ x :=
      (Real.log_le_iff_le_exp hf1_pos).mpr (by linarith [Real.add_one_le_exp x])
    have hlog2 : Real.log (x ^ x) = -6 * x := by rw [rpow_exp_neg_six, Real.log_exp]
    have hexp_le1 : Real.exp (-(200 : ℝ) ^ 2 / (8 * ((1 : ℝ≥0) : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by norm_num)
    have hlog3 : Real.log (1 + c + c ^ 2 *
        Real.exp (-(200 : ℝ) ^ 2 / (8 * ((1 : ℝ≥0) : ℝ)))) ≤ 2 * x + 4 * x ^ 2 := by
      refine (Real.log_le_iff_le_exp hf3_pos).mpr ?_
      have hc2 : c = 2 * x := rfl
      exact (show 1 + c + c ^ 2 * Real.exp (-(200 : ℝ) ^ 2 / (8 * ((1 : ℝ≥0) : ℝ))) ≤
        (2 * x + 4 * x ^ 2) + 1 by nlinarith).trans (Real.add_one_le_exp _)
    have hnum_alg : num ≤ -2 * x + 4 * x ^ 2 := by
      dsimp [num]; rw [hcdiv, hlog_split, hlog2, Nat.cast_one, Real.log_one]; linarith
    nlinarith [hx_bounds.1, hx_bounds.2.1]
  let gtilde : ℝ := num / rate
  have hgtilde_neg : gtilde < 0 := div_neg_of_neg_of_pos (by linarith) hrate_pos
  refine ⟨hgtilde_neg, fun ωU ↦ ?_⟩
  have hfilt_le : ((rankPermFinset 2).filter fun R ↦
      normalizedDiscordance id (d ωU) R ≤ gtilde) = ∅ := by
    ext R; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro _; linarith [normalizedDiscordance_nonneg id (d ωU) R]
  have hfilt_gt : ((rankPermFinset 2).filter fun R ↦
      gtilde < normalizedDiscordance id (d ωU) R) = {![1, 2], ![2, 1]} := by
    rw [rankPermFinset_two_eq]; ext R; simp only [Finset.mem_filter]
    exact ⟨fun h ↦ h.1,
      fun h ↦ ⟨h, hgtilde_neg.trans_le (normalizedDiscordance_nonneg id (d ωU) R)⟩⟩
  have hne12 : (![1, 2] : Fin 2 → ℕ) ≠ ![2, 1] := fun heq ↦ by
    have h0 := congrFun heq 0; norm_num at h0
  have hg12 : normalizedDiscordance id (d ωU) ![1, 2] = 0 := by
    rw [normalizedDiscordance_def]
    have hempty : mismatchSet id (d ωU) ![1, 2] = ∅ := by
      ext ⟨i, j⟩
      simp only [mem_mismatchSet_iff, Finset.notMem_empty, iff_false, not_and]
      intro hlt
      have hp : (i, j) = (0, 1) := by fin_cases i <;> fin_cases j <;> simp_all
      rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      dsimp [d]; norm_num; linarith [hclamp_le ωU]
    simp [hempty]
  have hg21 : normalizedDiscordance id (d ωU) ![2, 1] = 1 / 2 := by
    rw [normalizedDiscordance_def, hpc2]
    have hsing : mismatchSet id (d ωU) ![2, 1] = {(0, 1)} := by
      ext ⟨i, j⟩; rw [mem_mismatchSet_iff, Finset.mem_singleton]
      exact ⟨fun ⟨hlt, _⟩ ↦ by fin_cases i <;> fin_cases j <;> simp_all, fun h ↦ by
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact ⟨by decide, by dsimp [d]; norm_num; linarith [hclamp_le ωU]⟩⟩
    rw [hsing, Finset.card_singleton]; norm_num
  change (#((rankPermFinset 2).filter fun R ↦
        normalizedDiscordance id (d ωU) R ≤ gtilde) : ℝ) +
      ∑ R ∈ (rankPermFinset 2).filter (fun R ↦
        gtilde < normalizedDiscordance id (d ωU) R),
        Real.exp (-rate * (normalizedDiscordance id (d ωU) R - gtilde)) < 1
  rw [hfilt_le, hfilt_gt, Finset.card_empty, Nat.cast_zero, zero_add,
    Finset.sum_pair hne12, hg12, hg21]
  have hexp_term1 : Real.exp (-rate * (0 - gtilde)) ≤ 4096 / 4097 := by
    rw [show -rate * (0 - gtilde) = num by dsimp [gtilde]; field_simp [hrate_pos.ne']; ring]
    have hinv := inv_anti₀ (by norm_num)
      (show (4097 / 4096 : ℝ) ≤ Real.exp (-num) by linarith [Real.add_one_le_exp (-num)])
    rw [Real.exp_neg, inv_inv] at hinv; linarith
  have hexp_term2 : Real.exp (-rate * (1 / 2 - gtilde)) ≤ 1 / 10001 := by
    have harg_le : -rate * (1 / 2 - gtilde) ≤ -10000 := by
      rw [show -rate * (1 / 2 - gtilde) = -rate / 2 + num by
        dsimp [gtilde]; field_simp [hrate_pos.ne']; ring]
      linarith
    have hinv : Real.exp (-10000) ≤ 1 / 10001 := by
      rw [Real.exp_neg]
      have h := inv_anti₀ (by norm_num)
        (show (10001 : ℝ) ≤ Real.exp 10000 by linarith [Real.add_one_le_exp 10000])
      linarith
    exact (Real.exp_le_exp.mpr harg_le).trans hinv
  linarith

/-- On a `K = 2`, `V = 1` non-constant Rademacher `±1` sub-Gaussian model
(`μU = TauCeti.Probability.rademacherMeasure`,
`μV = Measure.pi fun _ : Fin 1 ↦ TauCeti.Probability.rademacherMeasure`) with injective true
scores `θ₀ = ![0, 200]`, minimum gap `Δmin = 200 > 0`, unit contrast variances, sub-Gaussian
proxies `vBarSq = 1` and `τBarSq = 1`, and independent disjoint-pair repro contrasts, setting
`c = 2 * Real.exp (-6) ∈ (0, 2)` yields expected candidate set size `1`, whereas for every
`w₀ ∈ {1, 2}` the un-clamped cutoff `gtilde` is strictly negative and the plausible-plus-
implausible upper-bound expression is strictly less than `1`. -/
theorem counterexample_lemma3_small_budget :
    let μU : Measure ℝ := TauCeti.Probability.rademacherMeasure
    let μV : Measure (Fin 1 → ℝ) :=
      Measure.pi fun _ : Fin 1 ↦ TauCeti.Probability.rademacherMeasure
    let clamp : ℝ → ℝ := fun u ↦ max (-1) (min 1 u)
    let θ₀ : Fin 2 → ℝ := ![0, 200]
    let d : ℝ → Fin 2 → ℝ := fun ωU ↦ ![clamp ωU, 200]
    let U : ℝ → ℝ := id
    let H : (Fin 2 → ℝ) → ℝ → Fin 2 → ℝ := fun _ u ↦ ![clamp u, 200]
    let θhat : (Fin 2 → ℝ) → Fin 2 → ℝ := id
    let Δmin : ℝ := 200
    let vBarSq : ℝ≥0 := 1
    let τBarSq : ℝ≥0 := 1
    let c : ℝ := 2 * Real.exp (-6)
    Function.Injective θ₀ ∧ 0 < Δmin ∧
      (∀ i j : Fin 2, i ≠ j → Δmin ≤ |θ₀ i - θ₀ j|) ∧ 0 < c ∧ c < 2 ∧
      (∀ ωU : ℝ, rankVector (H (d ωU) (U ωU)) = rankVector θ₀) ∧
      (∀ i j : Fin 2, i ≠ j →
        ∫ ωU, ((θhat (d ωU) i - θhat (d ωU) j) - (θ₀ i - θ₀ j)) ∂μU = 0 ∧
          variance (fun ωU ↦ (θhat (d ωU) i - θhat (d ωU) j) - (θ₀ i - θ₀ j)) μU = 1 ∧
          HasSubgaussianMGF (fun ωU ↦ (θhat (d ωU) i - θhat (d ωU) j) - (θ₀ i - θ₀ j))
            vBarSq μU) ∧
      (∀ ωU : ℝ, ∀ b : Fin 1, ∀ i j : Fin 2, i ≠ j →
        ∫ ωV, ((H (d ωU) (ωV b) i - H (d ωU) (ωV b) j) - (θ₀ i - θ₀ j)) ∂μV = 0 ∧
          variance (fun ωV ↦ (H (d ωU) (ωV b) i - H (d ωU) (ωV b) j) - (θ₀ i - θ₀ j)) μV = 1 ∧
          HasSubgaussianMGF
            (fun ωV ↦ (H (d ωU) (ωV b) i - H (d ωU) (ωV b) j) - (θ₀ i - θ₀ j)) τBarSq μV) ∧
      (∀ ωU : ℝ, ∀ b : Fin 1, ∀ M : Finset (Fin 2 × Fin 2), IsPairMatching M →
        iIndepFun (fun (p : M) ωV ↦
          (H (d ωU) (ωV b) p.1.1 - H (d ωU) (ωV b) p.1.2) - (θ₀ p.1.1 - θ₀ p.1.2)) μV) ∧
      ∫ p, (#(candidateRankSet H θhat c (d p.1) p.2) : ℝ) ∂(μU.prod μV) = 1 ∧
      ∀ w₀ : ℕ, 1 ≤ w₀ → w₀ ≤ 2 →
        let rate : ℝ := Δmin ^ 2 * (pairCount 2 : ℝ) / ((w₀ : ℝ) * (τBarSq : ℝ))
        let gtilde : ℝ :=
          (c / 2 +
            Real.log ((c / 2 + 1) * (c / 2) ^ (c / 2) *
              (1 + c + c ^ 2 * Real.exp (-Δmin ^ 2 / (8 * (vBarSq : ℝ))))) +
            Real.log ((1 : ℕ) : ℝ)) / rate
        gtilde < 0 ∧
          ∀ ωU : ℝ,
            (#((rankPermFinset 2).filter fun R ↦
                normalizedDiscordance θhat (d ωU) R ≤ gtilde) : ℝ) +
              ∑ R ∈ (rankPermFinset 2).filter (fun R ↦
                gtilde < normalizedDiscordance θhat (d ωU) R),
                Real.exp (-rate * (normalizedDiscordance θhat (d ωU) R - gtilde)) <
              ∫ p, (#(candidateRankSet H θhat c (d p.1) p.2) : ℝ) ∂(μU.prod μV) := by
  dsimp only
  let μU : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let μV : Measure (Fin 1 → ℝ) := Measure.pi fun _ : Fin 1 ↦ μU
  let clamp : ℝ → ℝ := fun u ↦ max (-1) (min 1 u)
  let θ₀ : Fin 2 → ℝ := ![0, 200]
  let d : ℝ → Fin 2 → ℝ := fun ωU ↦ ![clamp ωU, 200]
  let H : (Fin 2 → ℝ) → ℝ → Fin 2 → ℝ := fun _ u ↦ ![clamp u, 200]
  let c : ℝ := 2 * Real.exp (-6)
  have hclamp_le : ∀ u : ℝ, clamp u ≤ 1 := fun u ↦ max_le (by norm_num) (min_le_left 1 u)
  have hclamp_ae : clamp =ᵐ[μU] fun u : ℝ ↦ u := by
    filter_upwards [ae_rademacher_eq_neg_one_or_one] with u hu
    rcases hu with rfl | rfl <;> dsimp [clamp] <;> norm_num
  have hclamp_int : ∫ u, clamp u ∂μU = 0 :=
    (integral_congr_ae hclamp_ae).trans TauCeti.Probability.integral_id_rademacherMeasure
  have hclamp_var : variance clamp μU = 1 :=
    (variance_congr hclamp_ae).trans TauCeti.Probability.variance_id_rademacherMeasure
  have hclamp_subg : HasSubgaussianMGF clamp 1 μU :=
    hasSubgaussianMGF_id_rademacher.congr hclamp_ae.symm
  have hcand_card : ∀ p : ℝ × (Fin 1 → ℝ), #(candidateRankSet H id c (d p.1) p.2) = 1 := by
    intro ⟨ωU, ωV⟩
    have heq : candidateRankSet H id c (d ωU) ωV = {rankVector θ₀} := by
      ext R; rw [mem_candidateRankSet_iff, Finset.mem_singleton]
      have hrank : ∀ b : Fin 1, rankVector (H (d ωU) (ωV b)) = rankVector θ₀ := fun b ↦ by
        rw [rankVector_vec2_of_lt (by dsimp [H]; linarith [hclamp_le (ωV b)]),
          rankVector_vec2_of_lt (by dsimp [θ₀]; norm_num)]
      have hdisc0 : ∀ b : Fin 1, discordanceCount id (d ωU) (H (d ωU) (ωV b)) = 0 := fun b ↦
        discordanceCount_fin2_eq_zero id (d ωU) (H (d ωU) (ωV b))
          (by dsimp [d, H]; nlinarith [hclamp_le ωU, hclamp_le (ωV b)])
      exact ⟨fun ⟨b, hRb, _⟩ ↦ hRb.symm.trans (hrank b),
        fun hR ↦ ⟨0, (hrank 0).trans hR.symm, by rw [hdisc0 0]; simp [c, Real.exp_pos (-6)]⟩⟩
    rw [heq, Finset.card_singleton]
  have hint_cand : ∫ p, (#(candidateRankSet H id c (d p.1) p.2) : ℝ) ∂(μU.prod μV) = 1 := by
    rw [show (fun p : ℝ × (Fin 1 → ℝ) ↦ (#(candidateRankSet H id c (d p.1) p.2) : ℝ)) =
      fun _ ↦ (1 : ℝ) by ext p; simp [hcand_card p], integral_const]; simp
  refine ⟨injective_vec2 (by norm_num), by norm_num,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
    by positivity, by linarith [exp_neg_six_bounds.2.2],
    fun ωU ↦ by rw [rankVector_vec2_of_lt (by dsimp [H]; linarith [hclamp_le ωU]),
      rankVector_vec2_of_lt (by dsimp [θ₀]; norm_num)],
    ?_, ?_, ?_, hint_cand, fun w₀ hw1 hw2 ↦ ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only
    · exact absurd rfl hij
    · have hfn : (fun ωU : ℝ ↦ (id (d ωU) 0 - id (d ωU) 1) - (θ₀ 0 - θ₀ 1)) = clamp := by
        ext ωU; dsimp [d, θ₀]; ring
      change ∫ ωU, ((id (d ωU) 0 - id (d ωU) 1) - (θ₀ 0 - θ₀ 1)) ∂μU = 0 ∧
        variance (fun ωU ↦ (id (d ωU) 0 - id (d ωU) 1) - (θ₀ 0 - θ₀ 1)) μU = 1 ∧
        HasSubgaussianMGF (fun ωU ↦ (id (d ωU) 0 - id (d ωU) 1) - (θ₀ 0 - θ₀ 1)) 1 μU
      rw [hfn]; exact ⟨hclamp_int, hclamp_var, hclamp_subg⟩
    · have hfn : (fun ωU : ℝ ↦ (id (d ωU) 1 - id (d ωU) 0) - (θ₀ 1 - θ₀ 0)) = -clamp := by
        ext ωU; dsimp [d, θ₀]; ring
      change ∫ ωU, ((id (d ωU) 1 - id (d ωU) 0) - (θ₀ 1 - θ₀ 0)) ∂μU = 0 ∧
        variance (fun ωU ↦ (id (d ωU) 1 - id (d ωU) 0) - (θ₀ 1 - θ₀ 0)) μU = 1 ∧
        HasSubgaussianMGF (fun ωU ↦ (id (d ωU) 1 - id (d ωU) 0) - (θ₀ 1 - θ₀ 0)) 1 μU
      rw [hfn]
      exact ⟨by change ∫ ωU, -(clamp ωU) ∂μU = 0; rw [integral_neg, hclamp_int, neg_zero],
        by rw [variance_neg, hclamp_var], hclamp_subg.neg⟩
    · exact absurd rfl hij
  · intro ωU b i j hij
    have hid : IdentDistrib (fun ωV : Fin 1 → ℝ ↦ clamp (ωV b)) clamp μV μU :=
      identDistrib_eval_comp μU b (measurable_const.max (measurable_const.min measurable_id))
    have hint_V : ∫ ωV, clamp (ωV b) ∂μV = 0 := hid.integral_eq.trans hclamp_int
    have hvar_V : variance (fun ωV : Fin 1 → ℝ ↦ clamp (ωV b)) μV = 1 :=
      hid.variance_eq.trans hclamp_var
    have hsubg_V : HasSubgaussianMGF (fun ωV : Fin 1 → ℝ ↦ clamp (ωV b)) 1 μV :=
      hclamp_subg.congr_identDistrib hid.symm
    fin_cases i <;> fin_cases j <;> dsimp only
    · exact absurd rfl hij
    · have hfn : (fun ωV : Fin 1 → ℝ ↦ (H (d ωU) (ωV b) 0 - H (d ωU) (ωV b) 1) -
          (θ₀ 0 - θ₀ 1)) = fun ωV ↦ clamp (ωV b) := by ext ωV; dsimp [H, θ₀]; ring
      change ∫ ωV, ((H (d ωU) (ωV b) 0 - H (d ωU) (ωV b) 1) - (θ₀ 0 - θ₀ 1)) ∂μV = 0 ∧
        variance (fun ωV ↦ (H (d ωU) (ωV b) 0 - H (d ωU) (ωV b) 1) - (θ₀ 0 - θ₀ 1)) μV = 1 ∧
        HasSubgaussianMGF
          (fun ωV ↦ (H (d ωU) (ωV b) 0 - H (d ωU) (ωV b) 1) - (θ₀ 0 - θ₀ 1)) 1 μV
      rw [hfn]; exact ⟨hint_V, hvar_V, hsubg_V⟩
    · have hfn : (fun ωV : Fin 1 → ℝ ↦ (H (d ωU) (ωV b) 1 - H (d ωU) (ωV b) 0) -
          (θ₀ 1 - θ₀ 0)) = -(fun ωV : Fin 1 → ℝ ↦ clamp (ωV b)) := by ext ωV; dsimp [H, θ₀]; ring
      change ∫ ωV, ((H (d ωU) (ωV b) 1 - H (d ωU) (ωV b) 0) - (θ₀ 1 - θ₀ 0)) ∂μV = 0 ∧
        variance (fun ωV ↦ (H (d ωU) (ωV b) 1 - H (d ωU) (ωV b) 0) - (θ₀ 1 - θ₀ 0)) μV = 1 ∧
        HasSubgaussianMGF
          (fun ωV ↦ (H (d ωU) (ωV b) 1 - H (d ωU) (ωV b) 0) - (θ₀ 1 - θ₀ 0)) 1 μV
      rw [hfn]
      exact ⟨by change ∫ ωV, -(clamp (ωV b)) ∂μV = 0; rw [integral_neg, hint_V, neg_zero],
        by rw [variance_neg, hvar_V], hsubg_V.neg⟩
    · exact absurd rfl hij
  · intro ωU b M hM
    have _ : Subsingleton M := isPairMatching_subsingleton_fin2 hM
    exact iIndepFun_of_subsingleton _ μV
  · rw [hint_cand]; exact lemma3_small_budget_rhs_lt_one hw1 hw2

end CounterexampleLemma3

/-! ### Part B: Non-degenerate `K = 4` continuous-noise intended-domain joint witness -/

section JointIntendedDomainWitness

private instance instIsProbUniformNegOneOne :
    IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-1) 1) :=
  TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)

private def clampUnit (x : ℝ) : ℝ := max (-1) (min 1 x)

private lemma continuous_clampUnit : Continuous clampUnit :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma clampUnit_bounds (x : ℝ) : -1 ≤ clampUnit x ∧ clampUnit x ≤ 1 :=
  ⟨le_max_left (-1) _, max_le (by norm_num) (min_le_left 1 x)⟩

/-- Heteroscedastic positive scale `1 + clamp (y k - θ₀ k) / 2 ∈ [1 / 2, 3 / 2]` for the
four-population continuous-noise joint witness. -/
noncomputable def heteroScale (θ₀ y : Fin 4 → ℝ) (k : Fin 4) : ℝ :=
  1 + clampUnit (y k - θ₀ k) / 2

private lemma heteroScale_bounds (θ₀ y : Fin 4 → ℝ) (k : Fin 4) :
    1 / 2 ≤ heteroScale θ₀ y k ∧ heteroScale θ₀ y k ≤ 3 / 2 := by
  have hb := clampUnit_bounds (y k - θ₀ k)
  dsimp [heteroScale]
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

/-- Four-population heteroscedastic score map `θ₀ k + heteroScale θ₀ y k * clamp (u k)` preserving
strict coordinate ordering everywhere while keeping conditional repro contrasts mean-zero with
data-dependent positive variance. -/
noncomputable def heteroScoreH (θ₀ y u : Fin 4 → ℝ) (k : Fin 4) : ℝ :=
  θ₀ k + heteroScale θ₀ y k * clampUnit (u k)

private lemma heteroScoreH_sub_bounds (θ₀ y u : Fin 4 → ℝ) (k : Fin 4) :
    |heteroScoreH θ₀ y u k - θ₀ k| ≤ 3 / 2 := by
  have hs := heteroScale_bounds θ₀ y k
  have hc := clampUnit_bounds (u k)
  dsimp [heteroScoreH]
  rw [add_sub_cancel_left, abs_le]
  exact ⟨by nlinarith [hs.1, hs.2, hc.1, hc.2], by nlinarith [hs.1, hs.2, hc.1, hc.2]⟩

private lemma rankVector_vec4_of_lt {θ : Fin 4 → ℝ} (h01 : θ 0 < θ 1) (h12 : θ 1 < θ 2)
    (h23 : θ 2 < θ 3) : rankVector θ = ![1, 2, 3, 4] := by
  have := one_le_rankValue θ 0; have := rankValue_lt_of_lt h01
  have := rankValue_lt_of_lt h12; have := rankValue_lt_of_lt h23
  have := rankValue_le θ 3
  ext k; rw [rankVector_apply]; fin_cases k <;> dsimp <;> omega

private lemma heteroScoreH_strict_and_rank (y u : Fin 4 → ℝ) :
    let θ₀ : Fin 4 → ℝ := ![0, 6, 12, 18]
    Function.Injective (heteroScoreH θ₀ y u) ∧
      rankVector (heteroScoreH θ₀ y u) = rankVector θ₀ := by
  dsimp only
  let θ₀ : Fin 4 → ℝ := ![0, 6, 12, 18]
  have hb0 := abs_le.mp (heteroScoreH_sub_bounds θ₀ y u 0)
  have hb1 := abs_le.mp (heteroScoreH_sub_bounds θ₀ y u 1)
  have hb2 := abs_le.mp (heteroScoreH_sub_bounds θ₀ y u 2)
  have hb3 := abs_le.mp (heteroScoreH_sub_bounds θ₀ y u 3)
  have h01 : heteroScoreH θ₀ y u 0 < heteroScoreH θ₀ y u 1 := by dsimp [θ₀] at hb0 hb1; linarith
  have h12 : heteroScoreH θ₀ y u 1 < heteroScoreH θ₀ y u 2 := by dsimp [θ₀] at hb1 hb2; linarith
  have h23 : heteroScoreH θ₀ y u 2 < heteroScoreH θ₀ y u 3 := by dsimp [θ₀] at hb2 hb3; linarith
  have hrank : rankVector (heteroScoreH θ₀ y u) = rankVector θ₀ :=
    (rankVector_vec4_of_lt h01 h12 h23).trans
      (rankVector_vec4_of_lt (by dsimp [θ₀]; norm_num) (by dsimp [θ₀]; norm_num)
        (by dsimp [θ₀]; norm_num)).symm
  refine ⟨fun i j hij ↦ ?_, hrank⟩
  fin_cases i <;> fin_cases j <;> simp_all <;> linarith

private lemma coord_uniform_fin4_props (k : Fin 4) :
    let ν : Measure ℝ := TauCeti.Probability.uniformMeasure (-1) 1
    let μU : Measure (Fin 4 → ℝ) := Measure.pi fun _ : Fin 4 ↦ ν
    MemLp (fun ωU : Fin 4 → ℝ ↦ ωU k) 2 μU ∧
      ∫ ωU, ωU k ∂μU = 0 ∧
      variance (fun ωU : Fin 4 → ℝ ↦ ωU k) μU = 1 / 3 ∧
      HasSubgaussianMGF (fun ωU : Fin 4 → ℝ ↦ ωU k) 1 μU ∧
      (fun ωU : Fin 4 → ℝ ↦ clampUnit (ωU k)) =ᵐ[μU] (fun ωU : Fin 4 → ℝ ↦ ωU k) := by
  dsimp only
  let ν : Measure ℝ := TauCeti.Probability.uniformMeasure (-1) 1
  let μU : Measure (Fin 4 → ℝ) := Measure.pi fun _ : Fin 4 ↦ ν
  have hid_dist : IdentDistrib (fun ωU : Fin 4 → ℝ ↦ ωU k) id μU ν :=
    identDistrib_eval_comp ν k measurable_id
  have hae_Ioc : ∀ᵐ ωU ∂μU, ωU k ∈ Set.Ioc (-1 : ℝ) 1 :=
    (measurePreserving_eval (fun _ : Fin 4 ↦ ν) k).quasiMeasurePreserving.ae
      TauCeti.Probability.ae_mem_Ioc_uniformMeasure
  have hae_Icc : ∀ᵐ ωU ∂μU, ωU k ∈ Set.Icc (-1 : ℝ) 1 := by
    filter_upwards [hae_Ioc] with ωU hωU using ⟨hωU.1.le, hωU.2⟩
  have hae_clamp :
      (fun ωU : Fin 4 → ℝ ↦ clampUnit (ωU k)) =ᵐ[μU] (fun ωU : Fin 4 → ℝ ↦ ωU k) := by
    filter_upwards [hae_Icc] with ωU hωU
    dsimp [clampUnit]
    rw [min_eq_right hωU.2, max_eq_right hωU.1]
  have hint : ∫ ωU, ωU k ∂μU = 0 := by
    rw [hid_dist.integral_eq]
    simpa [id] using
      (TauCeti.Probability.integral_id_uniformMeasure (a := -1) (b := 1) (by norm_num)).trans
        (by norm_num)
  have hsubg : HasSubgaussianMGF (fun ωU : Fin 4 → ℝ ↦ ωU k) 1 μU := by
    have hraw := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (μ := μU) (X := fun ωU : Fin 4 → ℝ ↦ ωU k) (a := -1) (b := 1)
      (measurable_pi_apply k).aemeasurable hae_Icc hint
    have hparam : ((‖(1 : ℝ) - (-1)‖₊ / 2) ^ 2 : ℝ≥0) = 1 := by
      ext; simp; norm_num
    rwa [hparam] at hraw
  have hvar : variance (fun ωU : Fin 4 → ℝ ↦ ωU k) μU = 1 / 3 := by
    rw [hid_dist.variance_eq,
      TauCeti.Probability.variance_id_uniformMeasure (a := -1) (b := 1) (by norm_num)]
    norm_num
  exact ⟨hsubg.memLp 2, hint, hvar, hsubg, hae_clamp⟩

private lemma pair_diff_uniform_fin4_props {i j : Fin 4} (hij : i ≠ j) :
    let ν : Measure ℝ := TauCeti.Probability.uniformMeasure (-1) 1
    let μU : Measure (Fin 4 → ℝ) := Measure.pi fun _ : Fin 4 ↦ ν
    MemLp (fun ωU : Fin 4 → ℝ ↦ ωU i - ωU j) 2 μU ∧
      ∫ ωU, (ωU i - ωU j) ∂μU = 0 ∧
      variance (fun ωU : Fin 4 → ℝ ↦ ωU i - ωU j) μU = 2 / 3 ∧
      HasSubgaussianMGF (fun ωU : Fin 4 → ℝ ↦ ωU i - ωU j) 2 μU := by
  dsimp only
  let ν : Measure ℝ := TauCeti.Probability.uniformMeasure (-1) 1
  let μU : Measure (Fin 4 → ℝ) := Measure.pi fun _ : Fin 4 ↦ ν
  obtain ⟨hmem_i, hint_i, hvar_i, hsubg_i, _⟩ := coord_uniform_fin4_props i
  obtain ⟨hmem_j, hint_j, hvar_j, hsubg_j, _⟩ := coord_uniform_fin4_props j
  have hindep : IndepFun (fun ωU : Fin 4 → ℝ ↦ ωU i) (fun ωU : Fin 4 → ℝ ↦ ωU j) μU :=
    (iIndepFun_pi (μ := fun _ : Fin 4 ↦ ν) fun _ ↦ aemeasurable_id).indepFun hij
  have hint_sub : ∫ ωU, (ωU i - ωU j) ∂μU = 0 := by
    rw [integral_sub hsubg_i.integrable hsubg_j.integrable, hint_i, hint_j, sub_zero]
  have hvar_sub : variance (fun ωU : Fin 4 → ℝ ↦ ωU i - ωU j) μU = 2 / 3 := by
    change Var[(fun ωU : Fin 4 → ℝ ↦ ωU i) - (fun ωU : Fin 4 → ℝ ↦ ωU j); μU] = 2 / 3
    rw [variance_sub hmem_i hmem_j, hindep.covariance_eq_zero hmem_i hmem_j, hvar_i, hvar_j]
    norm_num
  have hsubg_sub : HasSubgaussianMGF (fun ωU : Fin 4 → ℝ ↦ ωU i - ωU j) 2 μU := by
    simpa [show (1 : ℝ≥0) + 1 = 2 by norm_num] using hsubg_i.sub_of_indepFun hsubg_j hindep
  exact ⟨hmem_i.sub hmem_j, hint_sub, hvar_sub, hsubg_sub⟩

private lemma scaled_coord_repro_props {V : ℕ} (b : Fin V) (k : Fin 4) {s : ℝ}
    (hs0 : 1 / 2 ≤ s) (hs1 : s ≤ 3 / 2) :
    let ν : Measure ℝ := TauCeti.Probability.uniformMeasure (-1) 1
    let μU : Measure (Fin 4 → ℝ) := Measure.pi fun _ : Fin 4 ↦ ν
    let μV : Measure (Fin V → Fin 4 → ℝ) := Measure.pi fun _ : Fin V ↦ μU
    MemLp (fun ωV : Fin V → Fin 4 → ℝ ↦ s * clampUnit (ωV b k)) 2 μV ∧
      ∫ ωV, s * clampUnit (ωV b k) ∂μV = 0 ∧
      variance (fun ωV : Fin V → Fin 4 → ℝ ↦ s * clampUnit (ωV b k)) μV = s ^ 2 / 3 ∧
      HasSubgaussianMGF (fun ωV : Fin V → Fin 4 → ℝ ↦ s * clampUnit (ωV b k)) (9 / 4) μV := by
  dsimp only
  let ν : Measure ℝ := TauCeti.Probability.uniformMeasure (-1) 1
  let μU : Measure (Fin 4 → ℝ) := Measure.pi fun _ : Fin 4 ↦ ν
  let μV : Measure (Fin V → Fin 4 → ℝ) := Measure.pi fun _ : Fin V ↦ μU
  obtain ⟨_, hint_k, hvar_k, _, hae_k⟩ := coord_uniform_fin4_props k
  have hmeas_clamp : Measurable fun u : Fin 4 → ℝ ↦ s * clampUnit (u k) :=
    measurable_const.mul (continuous_clampUnit.measurable.comp (measurable_pi_apply k))
  have hid_V : IdentDistrib (fun ωV : Fin V → Fin 4 → ℝ ↦ s * clampUnit (ωV b k))
      (fun u : Fin 4 → ℝ ↦ s * clampUnit (u k)) μV μU :=
    identDistrib_eval_comp μU b hmeas_clamp
  have hae_mul : (fun u : Fin 4 → ℝ ↦ s * clampUnit (u k)) =ᵐ[μU] fun u : Fin 4 → ℝ ↦ s * u k := by
    filter_upwards [hae_k] with u hu; rw [hu]
  have hint_V : ∫ ωV, s * clampUnit (ωV b k) ∂μV = 0 := by
    rw [hid_V.integral_eq, integral_congr_ae hae_mul, integral_const_mul, hint_k, mul_zero]
  have hvar_V : variance (fun ωV : Fin V → Fin 4 → ℝ ↦ s * clampUnit (ωV b k)) μV = s ^ 2 / 3 := by
    rw [hid_V.variance_eq, variance_congr hae_mul]
    change Var[s • (fun u : Fin 4 → ℝ ↦ u k); μU] = s ^ 2 / 3
    rw [variance_smul, hvar_k]; ring
  have hae_Icc : ∀ᵐ ωV ∂μV, s * clampUnit (ωV b k) ∈ Set.Icc (-(3 / 2 : ℝ)) (3 / 2) :=
    Filter.Eventually.of_forall fun ωV ↦ by
      have hc := clampUnit_bounds (ωV b k)
      exact ⟨by nlinarith [hc.1, hc.2], by nlinarith [hc.1, hc.2]⟩
  have hsubg_raw := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (μ := μV) (X := fun ωV : Fin V → Fin 4 → ℝ ↦ s * clampUnit (ωV b k))
    (a := -(3 / 2 : ℝ)) (b := 3 / 2)
    (hmeas_clamp.comp (measurable_pi_apply b)).aemeasurable hae_Icc hint_V
  have hparam : ((‖(3 / 2 : ℝ) - -(3 / 2)‖₊ / 2) ^ 2 : ℝ≥0) = 9 / 4 := by ext; simp; norm_num
  rw [hparam] at hsubg_raw
  exact ⟨hsubg_raw.memLp 2, hint_V, hvar_V, hsubg_raw⟩

private lemma hetero_repro_pair_props {V : ℕ} (y : Fin 4 → ℝ) (b : Fin V) {i j : Fin 4}
    (hij : i ≠ j) :
    let ν : Measure ℝ := TauCeti.Probability.uniformMeasure (-1) 1
    let μU : Measure (Fin 4 → ℝ) := Measure.pi fun _ : Fin 4 ↦ ν
    let μV : Measure (Fin V → Fin 4 → ℝ) := Measure.pi fun _ : Fin V ↦ μU
    let θ₀ : Fin 4 → ℝ := ![0, 6, 12, 18]
    let δstar : (Fin V → Fin 4 → ℝ) → ℝ := fun ωV ↦
      (heteroScoreH θ₀ y (ωV b) i - heteroScoreH θ₀ y (ωV b) j) - (θ₀ i - θ₀ j)
    ∫ ωV, δstar ωV ∂μV = 0 ∧
      1 / 6 ≤ variance δstar μV ∧
      HasSubgaussianMGF δstar (9 / 2) μV := by
  dsimp only
  let ν : Measure ℝ := TauCeti.Probability.uniformMeasure (-1) 1
  let μU : Measure (Fin 4 → ℝ) := Measure.pi fun _ : Fin 4 ↦ ν
  let μV : Measure (Fin V → Fin 4 → ℝ) := Measure.pi fun _ : Fin V ↦ μU
  let θ₀ : Fin 4 → ℝ := ![0, 6, 12, 18]
  let si : ℝ := heteroScale θ₀ y i
  let sj : ℝ := heteroScale θ₀ y j
  have hsi := heteroScale_bounds θ₀ y i
  have hsj := heteroScale_bounds θ₀ y j
  obtain ⟨hmem_i, hint_i, hvar_i, hsubg_i⟩ := scaled_coord_repro_props b i hsi.1 hsi.2
  obtain ⟨hmem_j, hint_j, hvar_j, hsubg_j⟩ := scaled_coord_repro_props b j hsj.1 hsj.2
  have hindep_coord : iIndepFun (fun (k : Fin 4) (u : Fin 4 → ℝ) ↦ u k) μU :=
    iIndepFun_pi (μ := fun _ : Fin 4 ↦ ν) fun _ ↦ aemeasurable_id
  have hindep_u : IndepFun (fun u : Fin 4 → ℝ ↦ si * clampUnit (u i))
      (fun u : Fin 4 → ℝ ↦ sj * clampUnit (u j)) μU :=
    (hindep_coord.indepFun hij).comp
      (measurable_const.mul continuous_clampUnit.measurable)
      (measurable_const.mul continuous_clampUnit.measurable)
  have hmp_b : MeasurePreserving (Function.eval b) μV μU :=
    measurePreserving_eval (fun _ : Fin V ↦ μU) b
  have hindep_V : IndepFun (fun ωV : Fin V → Fin 4 → ℝ ↦ si * clampUnit (ωV b i))
      (fun ωV : Fin V → Fin 4 → ℝ ↦ sj * clampUnit (ωV b j)) μV := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul] at hindep_u ⊢
    intro s₁ s₂ hs₁ hs₂
    have hm1 : MeasurableSet ((fun u : Fin 4 → ℝ ↦ si * clampUnit (u i)) ⁻¹' s₁) :=
      (measurable_const.mul (continuous_clampUnit.measurable.comp (measurable_pi_apply i))) hs₁
    have hm2 : MeasurableSet ((fun u : Fin 4 → ℝ ↦ sj * clampUnit (u j)) ⁻¹' s₂) :=
      (measurable_const.mul (continuous_clampUnit.measurable.comp (measurable_pi_apply j))) hs₂
    change μV (Function.eval b ⁻¹' (((fun u : Fin 4 → ℝ ↦ si * clampUnit (u i)) ⁻¹' s₁) ∩
        ((fun u : Fin 4 → ℝ ↦ sj * clampUnit (u j)) ⁻¹' s₂))) =
      μV (Function.eval b ⁻¹' ((fun u : Fin 4 → ℝ ↦ si * clampUnit (u i)) ⁻¹' s₁)) *
      μV (Function.eval b ⁻¹' ((fun u : Fin 4 → ℝ ↦ sj * clampUnit (u j)) ⁻¹' s₂))
    rw [hmp_b.measure_preimage (hm1.inter hm2).nullMeasurableSet,
      hmp_b.measure_preimage hm1.nullMeasurableSet,
      hmp_b.measure_preimage hm2.nullMeasurableSet, hindep_u s₁ s₂ hs₁ hs₂]
  have hfn_eq : (fun ωV : Fin V → Fin 4 → ℝ ↦
      (heteroScoreH θ₀ y (ωV b) i - heteroScoreH θ₀ y (ωV b) j) - (θ₀ i - θ₀ j)) =
      fun ωV ↦ si * clampUnit (ωV b i) - sj * clampUnit (ωV b j) := by
    ext ωV; dsimp [heteroScoreH, si, sj]; ring
  rw [hfn_eq]
  have hint_sub : ∫ ωV, (si * clampUnit (ωV b i) - sj * clampUnit (ωV b j)) ∂μV = 0 := by
    rw [integral_sub hsubg_i.integrable hsubg_j.integrable, hint_i, hint_j, sub_zero]
  have hvar_ge : 1 / 6 ≤
      variance (fun ωV : Fin V → Fin 4 → ℝ ↦
        si * clampUnit (ωV b i) - sj * clampUnit (ωV b j)) μV := by
    have hveq : variance (fun ωV : Fin V → Fin 4 → ℝ ↦
        si * clampUnit (ωV b i) - sj * clampUnit (ωV b j)) μV = (si ^ 2 + sj ^ 2) / 3 := by
      change Var[(fun ωV : Fin V → Fin 4 → ℝ ↦ si * clampUnit (ωV b i)) -
        (fun ωV : Fin V → Fin 4 → ℝ ↦ sj * clampUnit (ωV b j)); μV] = (si ^ 2 + sj ^ 2) / 3
      rw [variance_sub hmem_i hmem_j, hindep_V.covariance_eq_zero hmem_i hmem_j, hvar_i, hvar_j]
      ring
    rw [hveq]; nlinarith [hsi.1, hsj.1]
  have hsubg_sub : HasSubgaussianMGF (fun ωV : Fin V → Fin 4 → ℝ ↦
      si * clampUnit (ωV b i) - sj * clampUnit (ωV b j)) (9 / 2) μV := by
    simpa [show (9 / 4 : ℝ≥0) + 9 / 4 = 9 / 2 by norm_num] using
      hsubg_i.sub_of_indepFun hsubg_j hindep_V
  exact ⟨hint_sub, hvar_ge, hsubg_sub⟩

private lemma hetero_repro_matching_indep {V : ℕ} (y : Fin 4 → ℝ) (b : Fin V)
    {M : Finset (Fin 4 × Fin 4)} (hM : IsPairMatching M) :
    let ν : Measure ℝ := TauCeti.Probability.uniformMeasure (-1) 1
    let μU : Measure (Fin 4 → ℝ) := Measure.pi fun _ : Fin 4 ↦ ν
    let μV : Measure (Fin V → Fin 4 → ℝ) := Measure.pi fun _ : Fin V ↦ μU
    let θ₀ : Fin 4 → ℝ := ![0, 6, 12, 18]
    iIndepFun (fun (p : M) (ωV : Fin V → Fin 4 → ℝ) ↦
      (heteroScoreH θ₀ y (ωV b) p.1.1 - heteroScoreH θ₀ y (ωV b) p.1.2) -
        (θ₀ p.1.1 - θ₀ p.1.2)) μV := by
  dsimp only
  let ν : Measure ℝ := TauCeti.Probability.uniformMeasure (-1) 1
  let μU : Measure (Fin 4 → ℝ) := Measure.pi fun _ : Fin 4 ↦ ν
  let μV : Measure (Fin V → Fin 4 → ℝ) := Measure.pi fun _ : Fin V ↦ μU
  let θ₀ : Fin 4 → ℝ := ![0, 6, 12, 18]
  have hmp_b : MeasurePreserving (Function.eval b) μV μU :=
    measurePreserving_eval (fun _ : Fin V ↦ μU) b
  have hZ_indep : iIndepFun (fun (k : Fin 4) (ωV : Fin V → Fin 4 → ℝ) ↦ ωV b k) μV := by
    have hu_indep : iIndepFun (fun (k : Fin 4) (u : Fin 4 → ℝ) ↦ u k) μU :=
      iIndepFun_pi (μ := fun _ : Fin 4 ↦ ν) fun _ ↦ aemeasurable_id
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hu_indep ⊢
    intro S sets hsets
    have hpre : (⋂ i ∈ S, (fun ωV : Fin V → Fin 4 → ℝ ↦ ωV b i) ⁻¹' sets i) =
        Function.eval b ⁻¹' (⋂ i ∈ S, (fun u : Fin 4 → ℝ ↦ u i) ⁻¹' sets i) := by
      ext ωV; simp
    have hm_inter : MeasurableSet (⋂ i ∈ S, (fun u : Fin 4 → ℝ ↦ u i) ⁻¹' sets i) :=
      MeasurableSet.biInter S.countable_toSet fun i hi ↦ measurable_pi_apply i (hsets i hi)
    rw [hpre, hmp_b.measure_preimage hm_inter.nullMeasurableSet, hu_indep S hsets]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    exact (hmp_b.measure_preimage (measurable_pi_apply i (hsets i hi)).nullMeasurableSet).symm
  let S_edge : M → Finset (Fin 4) := fun p ↦ {p.1.1, p.1.2}
  have hdisj : Pairwise (Function.onFun Disjoint S_edge) := by
    intro a c hac
    obtain ⟨_, hM_disj⟩ := isPairMatching_iff.mp hM
    obtain ⟨h1, h2, h3, h4⟩ := hM_disj a.1 a.2 c.1 c.2 (Subtype.coe_ne_coe.mpr hac)
    rw [Function.onFun, Finset.disjoint_left]; intro x hxa hxc
    simp only [S_edge, Finset.mem_insert, Finset.mem_singleton] at hxa hxc
    rcases hxa with rfl | rfl <;> rcases hxc with h | h
    · exact h1 h
    · exact h2 h
    · exact h3 h
    · exact h4 h
  have hblocks := ProbabilityTheory.iIndepFun.finsets_comp
    (P := μV) (Z := fun (k : Fin 4) (ωV : Fin V → Fin 4 → ℝ) ↦ ωV b k)
    (fun k ↦ ((measurable_pi_apply k).comp (measurable_pi_apply b)).aemeasurable) hZ_indep
    S_edge hdisj
  let g : ∀ p : M, (S_edge p → ℝ) → ℝ := fun p tup ↦
    heteroScale θ₀ y p.1.1 * clampUnit (tup ⟨p.1.1, by simp [S_edge]⟩) -
      heteroScale θ₀ y p.1.2 * clampUnit (tup ⟨p.1.2, by simp [S_edge]⟩)
  have hg_meas : ∀ p : M, Measurable (g p) := fun _ ↦
    (measurable_const.mul (continuous_clampUnit.measurable.comp (measurable_pi_apply _))).sub
      (measurable_const.mul (continuous_clampUnit.measurable.comp (measurable_pi_apply _)))
  refine (hblocks.comp g hg_meas).congr fun _ ↦ Filter.Eventually.of_forall fun _ ↦ ?_
  dsimp [Function.comp, g, heteroScoreH]; ring

/-- Explicit `1`-factorization of `orderedPairFinset 4` into three `2`-edge matchings. -/
def fin4MatchingPartition : Fin 3 → Finset (Fin 4 × Fin 4)
  | 0 => {(0, 1), (2, 3)}
  | 1 => {(0, 2), (1, 3)}
  | 2 => {(0, 3), (1, 2)}

private lemma fin4MatchingPartition_props :
    (∀ l : Fin 3, #(fin4MatchingPartition l) = 2) ∧
      (∀ l : Fin 3, IsPairMatching (fin4MatchingPartition l)) ∧
      (∀ l₁ l₂ : Fin 3, l₁ ≠ l₂ → Disjoint (fin4MatchingPartition l₁) (fin4MatchingPartition l₂)) ∧
      Finset.univ.biUnion fin4MatchingPartition = orderedPairFinset 4 := by
  refine ⟨by decide, fun l ↦ by rw [isPairMatching_iff, isOrderedEdgeSet_iff]; revert l; decide,
    by decide, ?_⟩
  ext p; rw [mem_orderedPairFinset_iff]; revert p; decide

private lemma uniform_fin4_neighborhood_props (V : ℕ) :
    let ν : Measure ℝ := TauCeti.Probability.uniformMeasure (-1) 1
    let μU : Measure (Fin 4 → ℝ) := Measure.pi fun _ : Fin 4 ↦ ν
    let μV : Measure (Fin V → Fin 4 → ℝ) := Measure.pi fun _ : Fin V ↦ μU
    let Q : (Fin 4 → ℝ) → Set (Fin 4 → ℝ) := fun u ↦ {ustar | ∀ k : Fin 4, |ustar k - u k| < 1}
    MeasurableSet {q : (Fin 4 → ℝ) × (Fin 4 → ℝ) | q.2 ∈ Q q.1} ∧
      (∀ᵐ ωU ∂μU, ∀ b : Fin V, (1 / 256 : ℝ) ≤ μV.real {ωV | ωV b ∈ Q ωU}) := by
  dsimp only
  let ν : Measure ℝ := TauCeti.Probability.uniformMeasure (-1) 1
  let μU : Measure (Fin 4 → ℝ) := Measure.pi fun _ : Fin 4 ↦ ν
  let μV : Measure (Fin V → Fin 4 → ℝ) := Measure.pi fun _ : Fin V ↦ μU
  let Q : (Fin 4 → ℝ) → Set (Fin 4 → ℝ) := fun u ↦ {ustar | ∀ k : Fin 4, |ustar k - u k| < 1}
  refine ⟨?_, ?_⟩
  · have hset : {q : (Fin 4 → ℝ) × (Fin 4 → ℝ) | q.2 ∈ Q q.1} =
        ⋂ k : Fin 4,
          (fun q : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ |q.2 k - q.1 k|) ⁻¹' Set.Iio 1 := by
      ext q; simp [Q]
    rw [hset]
    exact MeasurableSet.iInter fun k ↦ (continuous_abs.measurable.comp
      (((measurable_pi_apply k).comp measurable_snd).sub
        ((measurable_pi_apply k).comp measurable_fst))) measurableSet_Iio
  · have hae_box : ∀ᵐ ωU ∂μU, ∀ k : Fin 4, ωU k ∈ Set.Ioc (-1 : ℝ) 1 :=
      ae_all_iff.mpr fun k ↦
        (measurePreserving_eval (fun _ : Fin 4 ↦ ν) k).quasiMeasurePreserving.ae
          TauCeti.Probability.ae_mem_Ioc_uniformMeasure
    filter_upwards [hae_box] with ωU hωU b
    let subIoc : Fin 4 → Set ℝ :=
      fun k ↦ if ωU k ≤ 0 then Set.Ioc (-1 / 2) 0 else Set.Ioc (1 / 2) 1
    let box : Set (Fin 4 → ℝ) := Set.univ.pi subIoc
    have hbox_meas : MeasurableSet box :=
      MeasurableSet.univ_pi fun k ↦ by dsimp [subIoc]; split_ifs <;> exact measurableSet_Ioc
    have hbox_sub : box ⊆ Q ωU := by
      intro ustar hustar k
      have hk := hustar k (Set.mem_univ k); have hωk := hωU k
      dsimp [subIoc] at hk; rw [abs_lt]
      split_ifs at hk with hle0
      · exact ⟨by linarith [hk.1], by linarith [hk.2, hωk.1]⟩
      · exact ⟨by linarith [hk.1, hωk.2], by linarith [hk.2, hle0]⟩
    have hbox_mass : μU.real box = 1 / 256 := by
      rw [measureReal_def, Measure.pi_pi]
      have hcoord : ∀ k : Fin 4, ν (subIoc k) = ENNReal.ofReal (1 / 4) := fun k ↦ by
        dsimp [subIoc]; split_ifs <;>
          [rw [uniformMeasure_Ioc_eq (by norm_num) (by norm_num) (by norm_num)];
           rw [uniformMeasure_Ioc_eq (by norm_num) (by norm_num) (by norm_num)]] <;> norm_num
      simp only [hcoord, Finset.prod_const, Finset.card_fin,
        ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      rw [ENNReal.toReal_ofReal (by positivity)]; norm_num
    have hpre_mass : μV.real (Function.eval b ⁻¹' box) = 1 / 256 := by
      rw [measureReal_def, (measurePreserving_eval (fun _ : Fin V ↦ μU) b).measure_preimage
        hbox_meas.nullMeasurableSet, ← measureReal_def, hbox_mass]
    exact hpre_mass ▸ measureReal_mono fun ωV hωV ↦ hbox_sub hωV

private lemma hetero_expected_size_bounds {V : ℕ} (hV : 1 ≤ V) :
    let ν : Measure ℝ := TauCeti.Probability.uniformMeasure (-1) 1
    let μU : Measure (Fin 4 → ℝ) := Measure.pi fun _ : Fin 4 ↦ ν
    let μV : Measure (Fin V → Fin 4 → ℝ) := Measure.pi fun _ : Fin V ↦ μU
    let θ₀ : Fin 4 → ℝ := ![0, 6, 12, 18]
    let H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ := heteroScoreH θ₀
    let d : (Fin 4 → ℝ) → Fin 4 → ℝ := fun ωU k ↦ θ₀ k + ωU k
    0 < expectedSizeCutoff 4 V 3 4 6 2 (9 / 2) ∧
      0 < expectedSizeCutoffAppendix 4 V 3 4 6 2 (9 / 2) ∧
      ∫ p, (#(candidateRankSet H id 4 (d p.1) p.2) : ℝ) ∂(μU.prod μV) ≤
        ∫ ωU, expectedSizeBoundRHS 4 id (d ωU) (expectedSizeRate 4 3 6 (9 / 2))
          (expectedSizeCutoff 4 V 3 4 6 2 (9 / 2)) ∂μU ∧
      ∫ p, (#(candidateRankSet H id 4 (d p.1) p.2) : ℝ) ∂(μU.prod μV) ≤
        ∫ ωU, expectedSizeBoundRHS 4 id (d ωU) (expectedSizeRate 4 3 6 (9 / 2))
          (expectedSizeCutoffAppendix 4 V 3 4 6 2 (9 / 2)) ∂μU := by
  dsimp only
  let ν : Measure ℝ := TauCeti.Probability.uniformMeasure (-1) 1
  let μU : Measure (Fin 4 → ℝ) := Measure.pi fun _ : Fin 4 ↦ ν
  let μV : Measure (Fin V → Fin 4 → ℝ) := Measure.pi fun _ : Fin V ↦ μU
  let θ₀ : Fin 4 → ℝ := ![0, 6, 12, 18]
  let H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ := heteroScoreH θ₀
  let d : (Fin 4 → ℝ) → Fin 4 → ℝ := fun ωU k ↦ θ₀ k + ωU k
  let v_id : (Fin V → Fin 4 → ℝ) → Fin V → Fin 4 → ℝ := fun ωV ↦ ωV
  have hgap : ∀ i j : Fin 4, i ≠ j → (6 : ℝ) ≤ |θ₀ i - θ₀ j| :=
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [θ₀] <;> norm_num
  have hd_meas : Measurable d :=
    measurable_pi_iff.mpr fun k ↦ measurable_const.add (measurable_pi_apply k)
  have hH_meas : ∀ b : Fin V,
      Measurable fun p : (Fin 4 → ℝ) × (Fin V → Fin 4 → ℝ) ↦ H (d p.1) (v_id p.2 b) := fun b ↦ by
    refine measurable_pi_iff.mpr fun k ↦ measurable_const.add ?_
    have hsc : Measurable fun p : (Fin 4 → ℝ) × (Fin V → Fin 4 → ℝ) ↦ heteroScale θ₀ (d p.1) k :=
      measurable_const.add ((continuous_clampUnit.measurable.comp
        (((measurable_pi_apply k).comp (hd_meas.comp measurable_fst)).sub
          measurable_const)).div_const 2)
    have hcl : Measurable fun p : (Fin 4 → ℝ) × (Fin V → Fin 4 → ℝ) ↦ clampUnit (p.2 b k) :=
      continuous_clampUnit.measurable.comp
        ((measurable_pi_apply k).comp ((measurable_pi_apply b).comp measurable_snd))
    exact hsc.mul hcl
  have hInj_prod : ∀ᵐ p ∂(μU.prod μV), ∀ b : Fin V, Function.Injective (H (d p.1) (v_id p.2 b)) :=
    Filter.Eventually.of_forall fun p b ↦ (heteroScoreH_strict_and_rank (d p.1) (p.2 b)).1
  have hB2_ae : ∀ᵐ ωU ∂μU, ∀ (b : Fin V) (i j : Fin 4), i ≠ j →
      HasSubgaussianMGF
        (fun ωV ↦ (H (d ωU) (v_id ωV b) i - H (d ωU) (v_id ωV b) j) - (θ₀ i - θ₀ j))
        (9 / 2) μV :=
    Filter.Eventually.of_forall fun ωU b i j hij ↦ (hetero_repro_pair_props (d ωU) b hij).2.2
  have hB3_ae : ∀ᵐ ωU ∂μU, ∀ (b : Fin V) (M : Finset (Fin 4 × Fin 4)), IsPairMatching M →
      iIndepFun (fun (p : M) ωV ↦
        (H (d ωU) (v_id ωV b) p.1.1 - H (d ωU) (v_id ωV b) p.1.2) - (θ₀ p.1.1 - θ₀ p.1.2)) μV :=
    Filter.Eventually.of_forall fun ωU b M hM ↦ hetero_repro_matching_indep (d ωU) b hM
  obtain ⟨_, hM_match, hM_disj, hM_union⟩ := fin4MatchingPartition_props
  exact ⟨expectedSizeCutoff_pos (by norm_num) hV (by decide) (by decide) (by norm_num)
      (by norm_num),
    expectedSizeCutoffAppendix_pos (by norm_num) hV (by decide) (by decide) (by norm_num)
      (by norm_num),
    expected_card_candidateRankSet_le (K := 4) (V := V) (w₀ := 3) μU μV (by decide) hV
      (by decide) H id d v_id θ₀ (c := 4) (Δmin := 6) (by norm_num) (by norm_num) hgap 2
      (fun _ _ ↦ 9 / 2) (9 / 2) (by norm_num) hH_meas hd_meas hInj_prod hB2_ae
      (fun _ _ _ ↦ le_rfl) hB3_ae,
    expected_card_candidateRankSet_appendix_le (K := 4) (V := V) (w₀ := 3) μU μV (by decide) hV
      (by decide) fin4MatchingPartition hM_match hM_disj hM_union H id d v_id θ₀ (c := 4)
      (Δmin := 6) (by norm_num) (by norm_num) hgap 2 (fun _ _ ↦ 9 / 2) (9 / 2) (by norm_num)
      hH_meas hd_meas hInj_prod hB2_ae (fun _ _ _ ↦ le_rfl) hB3_ae⟩

/-- Non-degenerate `4`-population (`24` rankings) heteroscedastic continuous-noise model on
`μU = Measure.pi (fun _ : Fin 4 ↦ TauCeti.Probability.uniformMeasure (-1) 1)` and its `V`-fold
repro product measure `μV = Measure.pi (fun _ : Fin V ↦ μU)`, simultaneously instantiating and
applying on one common object: `coverage_rankConfidenceSet` (`1 - α = 81 / 256`),
`prob_discordanceCount_ge_le_of_variance` (`variance = 2 / 3`),
`prob_discordanceCount_ge_le_of_subgaussian_uniform`, uniform-in-`V`
`prob_not_mem_candidateRankSet_exp_le` (`c_n = 1 / 256`) and `coverage_refinedRankConfidenceSet`
(`0 < 1 - α - ζ`), and both `expected_card_candidateRankSet_le` and
`expected_card_candidateRankSet_appendix_le` across all `1 ≤ V` on an explicit `w₀ = 3`
`1`-factorization into `2`-edge matchings with positive conditional repro contrast variance
`≥ 1 / 6` and mutual independence across disjoint pairs. -/
theorem intended_domain_joint_witness_fin_four :
    let ν : Measure ℝ := TauCeti.Probability.uniformMeasure (-1) 1
    let μU : Measure (Fin 4 → ℝ) := Measure.pi fun _ : Fin 4 ↦ ν
    let μV : ∀ V : ℕ, Measure (Fin V → Fin 4 → ℝ) := fun V ↦ Measure.pi fun _ : Fin V ↦ μU
    let θ₀ : Fin 4 → ℝ := ![0, 6, 12, 18]
    let H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ := heteroScoreH θ₀
    let d : (Fin 4 → ℝ) → Fin 4 → ℝ := fun ωU k ↦ θ₀ k + ωU k
    let U : (Fin 4 → ℝ) → Fin 4 → ℝ := id
    let θhat : (Fin 4 → ℝ) → Fin 4 → ℝ := id
    let T : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ := fun u _ ↦ u
    let B : (Fin 4 → ℝ) → Set (Fin 4 → ℝ) :=
      fun _ ↦ Set.univ.pi fun _ : Fin 4 ↦ Set.Ioc (-3 / 4) (3 / 4)
    let Q : (Fin 4 → ℝ) → Set (Fin 4 → ℝ) :=
      fun u ↦ {ustar | ∀ k : Fin 4, |ustar k - u k| < 1}
    let I : Finset (Fin 4) := Finset.univ
    let α : ℝ := 175 / 256; let c : ℝ := 4; let Δmin : ℝ := 6
    let vBarSq : ℝ≥0 := 2; let τBarSq : ℝ≥0 := 9 / 2; let ζ : ℝ := 6 * Real.exp (-9)
    let M_all : Fin 3 → Finset (Fin 4 × Fin 4) := fin4MatchingPartition
    #(rankPermFinset 4) = 24 ∧ Function.Injective θ₀ ∧ (∀ x : Fin 4 → ℝ, μU {x} = 0) ∧
      (∀ y u : Fin 4 → ℝ,
        Function.Injective (H y u) ∧ rankVector (H y u) = rankVector θ₀) ∧
      0 < α ∧ α < 1 ∧ μU.real {ωU | T (U ωU) θ₀ ∈ B θ₀} = 1 - α ∧
      1 - α ≤ μU.real {ωU | rankSubset (rankVector θ₀) I ∈
        rankConfidenceSet H id T B I (d ωU)} ∧
      (∀ i j : Fin 4, i ≠ j →
        variance (fun ωU ↦ (θhat (d ωU) i - θhat (d ωU) j) - (θ₀ i - θ₀ j)) μU = 2 / 3 ∧
          HasSubgaussianMGF
            (fun ωU ↦ (θhat (d ωU) i - θhat (d ωU) j) - (θ₀ i - θ₀ j)) vBarSq μU) ∧
      μU.real {ωU | c ≤ (discordanceCount θhat (d ωU) θ₀ : ℝ)} ≤
        (∑ p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 ↦ p.1 ≠ p.2),
          (1 : ℝ) ^ 2 / (θ₀ p.1 - θ₀ p.2) ^ 2) / c ∧
      μU.real {ωU | c ≤ (discordanceCount θhat (d ωU) θ₀ : ℝ)} ≤ ζ ∧ 0 < 1 - α - ζ ∧
      (∀ V : ℕ,
        ∀ᵐ ωU ∂μU, ∀ b : Fin V, (1 / 256 : ℝ) ≤ (μV V).real {ωV | ωV b ∈ Q (U ωU)}) ∧
      (∃ c₀ > 0, ∀ V : ℕ,
        (μU.prod (μV V)).real {p | rankVector θ₀ ∉ candidateRankSet H θhat c (d p.1) p.2} ≤
          (1 - μU.real {ωU | (discordanceCount θhat (d ωU) θ₀ : ℝ) < c}) +
            Real.exp (-c₀ * (V : ℝ))) ∧
      (∃ c₀ > 0, ∀ V : ℕ,
        1 - α - ζ - Real.exp (-c₀ * (V : ℝ)) ≤
          (μU.prod (μV V)).real {p | rankSubset (rankVector θ₀) I ∈
            refinedRankConfidenceSet H id T B θhat c I (d p.1) p.2}) ∧
      (∀ l : Fin 3, #(M_all l) = 2 ∧ IsPairMatching (M_all l)) ∧
      (∀ l₁ l₂ : Fin 3, l₁ ≠ l₂ → Disjoint (M_all l₁) (M_all l₂)) ∧
      Finset.univ.biUnion M_all = orderedPairFinset 4 ∧
      (∀ (V : ℕ) (ωU : Fin 4 → ℝ) (b : Fin V) (i j : Fin 4), i ≠ j →
        ∫ ωV, ((H (d ωU) (ωV b) i - H (d ωU) (ωV b) j) - (θ₀ i - θ₀ j)) ∂(μV V) = 0 ∧
          1 / 6 ≤
            variance (fun ωV ↦ (H (d ωU) (ωV b) i - H (d ωU) (ωV b) j) - (θ₀ i - θ₀ j))
              (μV V) ∧
          HasSubgaussianMGF
            (fun ωV ↦ (H (d ωU) (ωV b) i - H (d ωU) (ωV b) j) - (θ₀ i - θ₀ j))
            τBarSq (μV V)) ∧
      (∀ (V : ℕ) (ωU : Fin 4 → ℝ) (b : Fin V) (M : Finset (Fin 4 × Fin 4)),
        IsPairMatching M →
        iIndepFun (fun (p : M) ωV ↦
          (H (d ωU) (ωV b) p.1.1 - H (d ωU) (ωV b) p.1.2) - (θ₀ p.1.1 - θ₀ p.1.2))
          (μV V)) ∧
      (∀ V : ℕ, 1 ≤ V →
        0 < expectedSizeCutoff 4 V 3 c Δmin vBarSq τBarSq ∧
          0 < expectedSizeCutoffAppendix 4 V 3 c Δmin vBarSq τBarSq ∧
          ∫ p, (#(candidateRankSet H θhat c (d p.1) p.2) : ℝ) ∂(μU.prod (μV V)) ≤
            ∫ ωU, expectedSizeBoundRHS 4 θhat (d ωU) (expectedSizeRate 4 3 Δmin τBarSq)
              (expectedSizeCutoff 4 V 3 c Δmin vBarSq τBarSq) ∂μU ∧
          ∫ p, (#(candidateRankSet H θhat c (d p.1) p.2) : ℝ) ∂(μU.prod (μV V)) ≤
            ∫ ωU, expectedSizeBoundRHS 4 θhat (d ωU) (expectedSizeRate 4 3 Δmin τBarSq)
              (expectedSizeCutoffAppendix 4 V 3 c Δmin vBarSq τBarSq) ∂μU) := by
  dsimp only
  let ν : Measure ℝ := TauCeti.Probability.uniformMeasure (-1) 1
  let μU : Measure (Fin 4 → ℝ) := Measure.pi fun _ : Fin 4 ↦ ν
  let μV : ∀ V : ℕ, Measure (Fin V → Fin 4 → ℝ) := fun V ↦ Measure.pi fun _ : Fin V ↦ μU
  let θ₀ : Fin 4 → ℝ := ![0, 6, 12, 18]
  let H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ := heteroScoreH θ₀
  let d : (Fin 4 → ℝ) → Fin 4 → ℝ := fun ωU k ↦ θ₀ k + ωU k
  let T : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ := fun u _ ↦ u
  let B : (Fin 4 → ℝ) → Set (Fin 4 → ℝ) :=
    fun _ ↦ Set.univ.pi fun _ : Fin 4 ↦ Set.Ioc (-3 / 4) (3 / 4)
  let Q : (Fin 4 → ℝ) → Set (Fin 4 → ℝ) := fun u ↦ {ustar | ∀ k : Fin 4, |ustar k - u k| < 1}
  have hinj : Function.Injective θ₀ :=
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [θ₀]
  have hgap : ∀ i j : Fin 4, i ≠ j → (6 : ℝ) ≤ |θ₀ i - θ₀ j| :=
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [θ₀] <;> norm_num
  have hnonatomic : ∀ x : Fin 4 → ℝ, μU {x} = 0 := fun x ↦ by
    refine measure_mono_null (t := Function.eval 0 ⁻¹' ({x 0} : Set ℝ))
      (fun y hy ↦ by rw [Set.mem_singleton_iff] at hy; simp [hy]) ?_
    rw [(measurePreserving_eval (fun _ : Fin 4 ↦ ν) 0).measure_preimage
      (measurableSet_singleton (x 0)).nullMeasurableSet]
    exact uniformMeasure_singleton_eq_zero (-1) 1 (x 0)
  have hmodel_ae : ∀ᵐ ωU ∂μU, rankVector (H (d ωU) ωU) = rankVector (id θ₀) :=
    Filter.Eventually.of_forall fun ωU ↦ (heteroScoreH_strict_and_rank (d ωU) ωU).2
  have hQ_rank : ∀ᵐ ωU ∂μU,
      ∀ ustar ∈ Q ωU, rankVector (H (d ωU) ustar) = rankVector (H (d ωU) ωU) :=
    Filter.Eventually.of_forall fun ωU ustar _ ↦
      (heteroScoreH_strict_and_rank (d ωU) ustar).2.trans
        (heteroScoreH_strict_and_rank (d ωU) ωU).2.symm
  have hborel_eq : μU.real {ωU : Fin 4 → ℝ | T ωU θ₀ ∈ B θ₀} = 1 - 175 / 256 := by
    change μU.real (Set.univ.pi fun _ : Fin 4 ↦ Set.Ioc (-3 / 4 : ℝ) (3 / 4)) = 1 - 175 / 256
    rw [measureReal_def, Measure.pi_pi]
    have h1 : ν (Set.Ioc (-3 / 4 : ℝ) (3 / 4)) = ENNReal.ofReal (3 / 4) := by
      rw [uniformMeasure_Ioc_eq (by norm_num) (by norm_num) (by norm_num)]; norm_num
    simp only [h1, Finset.prod_const, Finset.card_fin,
      ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    rw [ENNReal.toReal_ofReal (by positivity)]; norm_num
  have hcontrast_eq : ∀ i j : Fin 4,
      (fun ωU : Fin 4 → ℝ ↦ (id (d ωU) i - id (d ωU) j) - (θ₀ i - θ₀ j)) =
        fun ωU ↦ ωU i - ωU j := fun i j ↦ by ext ωU; dsimp [d]; ring
  have hlem1a := prob_discordanceCount_ge_le_of_variance (P := μU) (θhat := id) (d := d)
    (θ₀ := θ₀) (m := fun _ _ ↦ 1) (c := 4) (by norm_num) (fun i j hij h ↦ hij (hinj h))
    (fun i j hij ↦ by rw [hcontrast_eq]; exact (pair_diff_uniform_fin4_props hij).1)
    (fun i j hij ↦ by rw [hcontrast_eq]; exact (pair_diff_uniform_fin4_props hij).2.1)
    (fun i j hij ↦ by rw [hcontrast_eq, (pair_diff_uniform_fin4_props hij).2.2.1]; norm_num)
  have hsubg_pair : ∀ i j : Fin 4, i ≠ j →
      HasSubgaussianMGF (fun ωU ↦ (id (d ωU) i - id (d ωU) j) - (θ₀ i - θ₀ j)) 2 μU :=
    fun i j hij ↦ by rw [hcontrast_eq]; exact (pair_diff_uniform_fin4_props hij).2.2.2
  have hlem1b : μU.real {ωU | (4 : ℝ) ≤ (discordanceCount id (d ωU) θ₀ : ℝ)} ≤
      6 * Real.exp (-9) :=
    (prob_discordanceCount_ge_le_of_subgaussian_uniform (P := μU) (θhat := id) (d := d)
      (θ₀ := θ₀) (τSq := fun _ _ ↦ 2) (τMaxSq := 2) (Δmin := 6) (c := 4) (by norm_num)
      (by norm_num) hgap (fun _ _ _ ↦ le_rfl) hsubg_pair).trans_eq (by norm_num)
  have hpos_cov : 0 < 1 - (175 / 256 : ℝ) - 6 * Real.exp (-9) := by
    have hp : (4 : ℝ) ^ 3 ≤ (Real.exp 3) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 3]) 3
    rw [← Real.exp_nat_mul] at hp; norm_num at hp
    have hexp9 : Real.exp (-9) ≤ 1 / 64 := by
      rw [Real.exp_neg]; linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 64) hp]
    linarith
  have hQ_meas : MeasurableSet {q : (Fin 4 → ℝ) × (Fin 4 → ℝ) | q.2 ∈ Q q.1} :=
    (uniform_fin4_neighborhood_props 0).1
  have hA1_all :
      ∀ V : ℕ, ∀ᵐ ωU ∂μU, ∀ b : Fin V, (1 / 256 : ℝ) ≤ (μV V).real {ωV | ωV b ∈ Q ωU} :=
    fun V ↦ (uniform_fin4_neighborhood_props V).2
  have hB_null : NullMeasurableSet {ωU | (discordanceCount id (d ωU) θ₀ : ℝ) < 4} μU :=
    nullMeasurableSet_discordanceCount_lt 4 fun i j _ ↦
      ((((measurable_const.add (measurable_pi_apply i)).sub
        (measurable_const.add (measurable_pi_apply j))).mul_const _)
        measurableSet_Iio).nullMeasurableSet
  have hζ_le : 1 - μU.real {ωU | (discordanceCount id (d ωU) (id θ₀) : ℝ) < 4} ≤
      6 * Real.exp (-9) := by
    have hcompl : {ωU | (discordanceCount id (d ωU) θ₀ : ℝ) < 4} =
        {ωU | (4 : ℝ) ≤ (discordanceCount id (d ωU) θ₀ : ℝ)}ᶜ := by ext ωU; simp [not_le]
    have hge_null :
        NullMeasurableSet {ωU | (4 : ℝ) ≤ (discordanceCount id (d ωU) θ₀ : ℝ)} μU := by
      rw [show {ωU | (4 : ℝ) ≤ (discordanceCount id (d ωU) θ₀ : ℝ)} =
        {ωU | (discordanceCount id (d ωU) θ₀ : ℝ) < 4}ᶜ by ext ωU; simp [not_lt]]
      exact hB_null.compl
    rw [show id θ₀ = θ₀ from rfl, hcompl, probReal_compl_eq_one_sub₀ hge_null]; linarith
  have hcov_base := coverage_rankConfidenceSet (P := μU) (H := H) (S_param := id) (T := T)
    (B := B) (I := Finset.univ) (d := d) (U := id) (θ₀ := θ₀) (α := 175 / 256)
    hmodel_ae hborel_eq.ge
  obtain ⟨c₀_lem2, hc₀_lem2, hlem2_gen⟩ :=
    prob_not_mem_candidateRankSet_exp_le (μU := μU) (H := H) (θhat := id) (c := 4) (d := d)
      (U := id) (Q := Q) (θ₀ := θ₀) (R₀ := rankVector θ₀) (c_n := 1 / 256) measurable_id
      hQ_meas hB_null hmodel_ae hQ_rank rfl (by norm_num) (by norm_num)
  obtain ⟨c₀_cor1, hc₀_cor1, hcor1_gen⟩ :=
    coverage_refinedRankConfidenceSet (μU := μU) (H := H) (S_param := id) (T := T) (B := B)
      (θhat := id) (c := 4) (I := Finset.univ) (d := d) (U := id) (Q := Q) (θ₀ := θ₀)
      (α := 175 / 256) (ζ := 6 * Real.exp (-9)) (c_n := 1 / 256) hmodel_ae hborel_eq.ge
      measurable_id hQ_meas hB_null hQ_rank (by norm_num) (by norm_num) hζ_le
  obtain ⟨hM_card, hM_match, hM_disj, hM_union⟩ := fin4MatchingPartition_props
  refine ⟨by rw [card_rankPermFinset]; decide, hinj, hnonatomic, heteroScoreH_strict_and_rank,
    by norm_num, by norm_num, hborel_eq, hcov_base, ?_, hlem1a, hlem1b, hpos_cov, hA1_all,
    ⟨c₀_lem2, hc₀_lem2, fun V ↦ hlem2_gen (μV := μV V) (v := fun ωV ↦ ωV)
      (fun b ↦ measurable_pi_apply b) (iIndepFun_pi fun _ ↦ aemeasurable_id) (hA1_all V)⟩,
    ⟨c₀_cor1, hc₀_cor1, fun V ↦ hcor1_gen (μV := μV V) (v := fun ωV ↦ ωV)
      (fun b ↦ measurable_pi_apply b) (iIndepFun_pi fun _ ↦ aemeasurable_id) (hA1_all V)⟩,
    fun l ↦ ⟨hM_card l, hM_match l⟩, hM_disj, hM_union,
    fun V ωU b i j hij ↦ hetero_repro_pair_props (d ωU) b hij,
    fun V ωU b M hM ↦ hetero_repro_matching_indep (d ωU) b hM,
    fun V hV ↦ hetero_expected_size_bounds hV⟩
  intro i j hij
  exact ⟨by rw [hcontrast_eq]; exact (pair_diff_uniform_fin4_props hij).2.2.1, hsubg_pair i j hij⟩

end JointIntendedDomainWitness

end Papers.arxiv_2512_00316
