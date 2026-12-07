module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Luxembourg, Haim Permuter, Eliya
   Nachmani, "Plan for Speed: Dilated Scheduling for Masked Diffusion Language Models",
   arXiv:2506.19037 (v5), https://arxiv.org/abs/2506.19037v5. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.MarkovChain
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2506_19037.MarkovMixingLaw
public import TauCeti.Probability.Process.MarkovChain

import PaperLib.InformationTheory.Entropy.Conditional
import PaperLib.InformationTheory.Entropy.Shannon
import PaperLib.Probability.MarkovChain.FiniteMixing
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.Probability.Kernel.Matrix.Basic

/-!
# Mutual Information Decay and Fast-Mixing VLMC Assumption

This module formalizes Assumption `assump:fast_mixing_vlmc` and Lemma `lemma:mi_bound`
(`eq:mi_sparse_block_main`, Appendix `app:mi_decay`) from Luxembourg, Permuter, and Nachmani
(`arXiv:2506.19037v5`):

1. **One-sided and two-sided Markov mutual information decay**: uniform geometric decay of
   `I(C_j ; C_W)` for right, left, and arbitrary two-sided separated finite blocks `W : Finset ℤ`
   via KL-divergence/log-ratio bounds and a uniform finite-alphabet entropy cutoff for small `d`.
2. **Fast-mixing VLMC (`assump:fast_mixing_vlmc`) & `lemma:mi_bound`**: `contextWindow`,
   `IsFastMixingVLMC`, constructive inhabitation `exists_isFastMixingVLMC_of_matrix`,
   `IsFastMixingVLMC.exists_block_mi_bound`, and `mi_decay_sparse_block`.

## Main declarations

- `mutualInfoRV_markov_twoSided_le`, `mutualInfoRV_markov_right_le`,
  `mutualInfoRV_markov_left_le`: uniform geometric MI decay for separated Markov blocks.
- `contextWindow`, `contextWindow_def`, `contextWindow_apply`, `measurable_contextWindow`:
  sliding context window random variables.
- `IsFastMixingVLMC`, `isFastMixingVLMC_iff`, `exists_isFastMixingVLMC_of_matrix`,
  `IsFastMixingVLMC.exists_block_mi_bound`, `mi_decay_sparse_block`: fast-mixing VLMC assumption,
  canonical path-space realization, and sparse/block MI decay bounds.

## Source correspondence

- `assump:fast_mixing_vlmc`, `lemma:mi_bound` (`eq:mi_sparse_block_main`), and Appendix
  `app:mi_decay` (`arXiv:2506.19037v5`, lines 473–480, 917–977).

## Formalization Notes

- Appendix `app:mi_decay` derives a TV-to-MI bound with an explicit factor `(M + 1)` in the block
  length, whereas the main statement `lemma:mi_bound` (`eq:mi_sparse_block_main`) asserts a
  uniform bound `C * ρ ^ d` independent of `M`. Under `IsFastMixingVLMC`, the Markov property
  on `L`-contexts reduces two-sided and sparse-block likelihood ratios directly to boundary
  transitions across distance `≥ d`, yielding the exact uniform `C * ρ ^ d` bound of
  `lemma:mi_bound`.
-/

public section

namespace Papers.arxiv_2506_19037

open MeasureTheory ProbabilityTheory Set Filter TauCeti TauCeti.Probability InformationTheory
open scoped BigOperators Matrix ENNReal NNReal

/-! ### 1. Mutual Information Bounds via Log-Ratio and Cardinality -/

section MutualInfoDecay

private lemma prob_finset_eq {S Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (C : ℤ → Ω → S) (W : Finset ℤ) (w : W → S) (c : ℤ → S)
    (hc : ∀ i : W, c i.1 = w i) :
    P.real {ω | coordBlock C W ω = w} =
      P.real {ω | ∀ t ∈ W.sort (· ≤ ·), C t ω = c t} := by
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, funext_iff, coordBlock_apply, Finset.mem_sort]
  exact ⟨fun h t ht ↦ (h ⟨t, ht⟩).trans (hc ⟨t, ht⟩).symm,
    fun h ⟨t, ht⟩ ↦ (h t ht).trans (hc ⟨t, ht⟩)⟩

private lemma mutualInfoRV_le_sum_log_ratio {Ω X Y : Type*} [MeasurableSpace Ω]
    [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : Measurable U) (hV : Measurable V) {η : ℝ}
    (hbound : ∀ x y, P.real {ω | U ω = x ∧ V ω = y} ≠ 0 →
      P.real {ω | U ω = x ∧ V ω = y} / (P.real {ω | U ω = x} * P.real {ω | V ω = y}) ≤ 1 + η) :
    (mutualInfoRV U V P).toReal ≤ η := by
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  let _ : DiscreteMeasurableSpace X := MeasurableSingletonClass.toDiscreteMeasurableSpace
  let _ : DiscreteMeasurableSpace Y := MeasurableSingletonClass.toDiscreteMeasurableSpace
  let ρ : Measure (X × Y) := P.map fun ω ↦ (U ω, V ω)
  have hρ_meas : Measurable fun ω ↦ (U ω, V ω) := hU.prodMk hV
  have hfin : mutualInfo ρ ≠ ∞ := mutualInfo_ne_top_of_fintype ρ
  have hac : ρ ≪ ρ.fst.prod ρ.snd := (klDiv_ne_top_iff.mp (mutualInfo_def ρ ▸ hfin)).1
  have huni : ρ Set.univ = (ρ.fst.prod ρ.snd) Set.univ := by simp
  rw [mutualInfoRV_def]
  change (mutualInfo ρ).toReal ≤ η
  rw [mutualInfo_def, toReal_klDiv_of_measure_eq hac huni,
    integral_fintype (f := llr ρ (ρ.fst.prod ρ.snd)) (μ := ρ) Integrable.of_finite]
  have hterm : ∀ z : X × Y,
      ρ.real {z} • llr ρ (ρ.fst.prod ρ.snd) z ≤ ρ.real {z} * η := fun ⟨x, y⟩ ↦ by
    simp only [smul_eq_mul]
    by_cases hxy : ρ {(x, y)} = 0
    · have hxy_real : ρ.real {(x, y)} = 0 := by simp [Measure.real, hxy]
      rw [hxy_real, zero_mul, zero_mul]
    · have hprod_ne : (ρ.fst.prod ρ.snd) {(x, y)} ≠ 0 := fun h0 ↦ hxy (hac h0)
      have hρ_eq : ρ.real {(x, y)} = P.real {ω | U ω = x ∧ V ω = y} := by
        simp only [ρ, Measure.real]
        rw [Measure.map_apply hρ_meas (measurableSet_singleton (x, y))]
        congr 2; ext ω; simp [Prod.ext_iff]
      have hxy_real_ne : P.real {ω | U ω = x ∧ V ω = y} ≠ 0 := by
        rw [← hρ_eq]
        exact (ENNReal.toReal_pos hxy (measure_ne_top ρ _)).ne'
      have hfst_eq : ρ.fst.real {x} = P.real {ω | U ω = x} := by
        simp only [ρ, Measure.real]
        rw [Measure.fst_apply (measurableSet_singleton x),
          Measure.map_apply hρ_meas (measurable_fst (measurableSet_singleton x))]
        rfl
      have hsnd_eq : ρ.snd.real {y} = P.real {ω | V ω = y} := by
        simp only [ρ, Measure.real]
        rw [Measure.snd_apply (measurableSet_singleton y),
          Measure.map_apply hρ_meas (measurable_snd (measurableSet_singleton y))]
        rfl
      have hprod_real : (ρ.fst.prod ρ.snd).real {(x, y)} = ρ.fst.real {x} * ρ.snd.real {y} := by
        rw [Measure.real, ← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul,
          Measure.real, Measure.real]
      have hxy_pos : 0 < ρ.real {(x, y)} := ENNReal.toReal_pos hxy (measure_ne_top ρ _)
      have hprod_pos : 0 < (ρ.fst.prod ρ.snd).real {(x, y)} :=
        ENNReal.toReal_pos hprod_ne (measure_ne_top _ _)
      rw [Measure.llr_eq_log_real_div_real_singleton ρ (ρ.fst.prod ρ.snd) (x, y)
        hprod_ne (measure_ne_top _ _)]
      have hdiv_pos : 0 < ρ.real {(x, y)} / (ρ.fst.prod ρ.snd).real {(x, y)} :=
        div_pos hxy_pos hprod_pos
      have hratio : ρ.real {(x, y)} / (ρ.fst.prod ρ.snd).real {(x, y)} ≤ 1 + η := by
        rw [hprod_real, hρ_eq, hfst_eq, hsnd_eq]
        exact hbound x y hxy_real_ne
      have hlog1 : Real.log (ρ.real {(x, y)} / (ρ.fst.prod ρ.snd).real {(x, y)}) ≤
          Real.log (1 + η) := Real.log_le_log hdiv_pos hratio
      have hlog2 : Real.log (1 + η) ≤ (1 + η) - 1 :=
        Real.log_le_sub_one_of_pos (hdiv_pos.trans_le hratio)
      exact mul_le_mul_of_nonneg_left (hlog1.trans (by linarith)) hxy_pos.le
  calc ∑ z : X × Y, ρ.real {z} • llr ρ (ρ.fst.prod ρ.snd) z
      ≤ ∑ z : X × Y, ρ.real {z} * η := Finset.sum_le_sum fun z _ ↦ hterm z
    _ = (∑ z : X × Y, ρ.real {z}) * η := (Finset.sum_mul _ _ _).symm
    _ = 1 * η := by
        congr 1
        simp_rw [Measure.real]
        rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top ρ _),
          sum_measure_singleton (s := (Finset.univ : Finset (X × Y))),
          Finset.coe_univ, measure_univ, ENNReal.toReal_one]
    _ = η := one_mul η

private lemma mutualInfoRV_le_log_card {Ω X Y : Type*} [MeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : Measurable U) (hV : Measurable V) :
    (mutualInfoRV U V P).toReal ≤ Real.log (Fintype.card X) := by
  let _ : Fintype Y := Fintype.ofFinite Y
  rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU.aemeasurable hV.aemeasurable]
  have h1 : shannonEntropyRVReal U P ≤ Real.log (Fintype.card X) := by
    rw [shannonEntropyRVReal_def]
    exact shannonEntropyReal_le_log_card (P.map U)
  have h2 : 0 ≤ condEntropyRVReal U V P := condEntropyRVReal_nonneg U V P
  linarith

/-! ### 2. Sorted List Splitting and Two-Sided Likelihood-Ratio Bounds -/

private def zipProd (f : ℤ → ℤ → ℝ) (l : List ℤ) : ℝ :=
  (l.zipWith f l.tail).prod

private lemma zipProd_singleton (f : ℤ → ℤ → ℝ) (a : ℤ) : zipProd f [a] = 1 := by rfl

private lemma zipProd_cons_cons (f : ℤ → ℤ → ℝ) (a b : ℤ) (t : List ℤ) :
    zipProd f (a :: b :: t) = f a b * zipProd f (b :: t) := by rfl

private lemma zipProd_append_singleton (f : ℤ → ℤ → ℝ) :
    ∀ (l : List ℤ) (hne : l ≠ []) (y : ℤ),
      zipProd f (l ++ [y]) = zipProd f l * f (l.getLast hne) y
  | [], hne, _ => False.elim (hne rfl)
  | [a], _, y => by simp [zipProd_cons_cons, zipProd_singleton]
  | a :: b :: t, _, y => by
    have hbt : b :: t ≠ [] := List.cons_ne_nil b t
    have ih := zipProd_append_singleton f (b :: t) hbt y
    calc zipProd f ((a :: b :: t) ++ [y])
        = zipProd f (a :: b :: (t ++ [y])) := by simp [List.cons_append]
      _ = f a b * zipProd f ((b :: t) ++ [y]) := by rw [zipProd_cons_cons, List.cons_append]
      _ = f a b * (zipProd f (b :: t) * f ((b :: t).getLast hbt) y) := by rw [ih]
      _ = (f a b * zipProd f (b :: t)) * f ((a :: b :: t).getLast (List.cons_ne_nil _ _)) y := by
          rw [List.getLast_cons hbt]; ring
      _ = zipProd f (a :: b :: t) * f ((a :: b :: t).getLast (List.cons_ne_nil _ _)) y := by
          rw [zipProd_cons_cons]

private lemma zipProd_append (f : ℤ → ℤ → ℝ) :
    ∀ (l₁ : List ℤ) (l₂ : List ℤ) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []),
      zipProd f (l₁ ++ l₂) = zipProd f l₁ * f (l₁.getLast h₁) (l₂.head h₂) * zipProd f l₂
  | [], _, h₁, _ => False.elim (h₁ rfl)
  | [a], b :: t₂, _, _ => by
    simp [zipProd_cons_cons, zipProd_singleton]
  | a :: c :: t₁, l₂, _, h₂ => by
    have hct : c :: t₁ ≠ [] := List.cons_ne_nil c t₁
    have ih := zipProd_append f (c :: t₁) l₂ hct h₂
    calc zipProd f ((a :: c :: t₁) ++ l₂)
        = zipProd f (a :: c :: (t₁ ++ l₂)) := by simp [List.cons_append]
      _ = f a c * zipProd f ((c :: t₁) ++ l₂) := by rw [zipProd_cons_cons, List.cons_append]
      _ = f a c * (zipProd f (c :: t₁) * f ((c :: t₁).getLast hct) (l₂.head h₂) *
            zipProd f l₂) := by
          rw [ih]
      _ = (f a c * zipProd f (c :: t₁)) *
            f ((a :: c :: t₁).getLast (List.cons_ne_nil _ _)) (l₂.head h₂) * zipProd f l₂ := by
          rw [List.getLast_cons hct]; ring
      _ = zipProd f (a :: c :: t₁) *
            f ((a :: c :: t₁).getLast (List.cons_ne_nil _ _)) (l₂.head h₂) * zipProd f l₂ := by
          rw [zipProd_cons_cons]

private lemma zipProd_append_cons (f : ℤ → ℤ → ℝ) (l₁ : List ℤ) (y : ℤ) (l₂ : List ℤ)
    (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    zipProd f (l₁ ++ (y :: l₂)) =
      zipProd f l₁ * f (l₁.getLast h₁) y * f y (l₂.head h₂) * zipProd f l₂ := by
  have hy : y :: l₂ ≠ [] := List.cons_ne_nil y l₂
  rw [zipProd_append f l₁ (y :: l₂) h₁ hy, List.head_cons]
  cases l₂ with
  | nil => exact False.elim (h₂ rfl)
  | cons b t₂ => rw [zipProd_cons_cons, List.head_cons]; ring

private lemma prob_list_eq_zipProd {S Ω : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
    {T : Matrix S S ℝ} (hP : IsStochasticMatrix T) {π : S → ℝ} (hπ_prob : IsProbDist π)
    (hπ_stat : IsStationaryMeasure T π) {P : Measure Ω}
    {C : ℤ → Ω → S} (hC : ∀ t, Measurable (C t))
    (hLaw : ∀ t₀ : ℤ, HasLaw (fun ω (n : ℕ) ↦ C (t₀ + n) ω)
      (markovChainLaw hπ_prob.toPMF.toMeasure (Matrix.rowStochastic.toKernel hP.toRowStochastic)) P)
    (c : ℤ → S) {l : List ℤ} (hne : l ≠ []) (hsort : l.SortedLT) :
    P.real {ω | ∀ t ∈ l, C t ω = c t} =
      π (c (l.head hne)) * zipProd (fun a b ↦ (T ^ (b - a).toNat) (c a) (c b)) l := by
  cases l with
  | nil => exact False.elim (hne rfl)
  | cons t₀ ts =>
    exact prob_list_eq hP hπ_prob hπ_stat hC hLaw c hsort

private lemma finset_sort_eq_append {A B : Finset ℤ}
    (hlt : ∀ a ∈ A, ∀ b ∈ B, a < b) :
    (A ∪ B).sort (· ≤ ·) = A.sort (· ≤ ·) ++ B.sort (· ≤ ·) := by
  have hnodupA : (A.sort (· ≤ ·)).Nodup := A.sort_nodup _
  have hnodupB : (B.sort (· ≤ ·)).Nodup := B.sort_nodup _
  have hdisj : ∀ a ∈ A.sort (· ≤ ·), ∀ b ∈ B.sort (· ≤ ·), a ≠ b := fun a ha b hb ↦
    ne_of_lt (hlt a ((A.mem_sort _).mp ha) b ((B.mem_sort _).mp hb))
  have hnodupAB : (A.sort (· ≤ ·) ++ B.sort (· ≤ ·)).Nodup :=
    List.nodup_append.mpr ⟨hnodupA, hnodupB, hdisj⟩
  have hperm : ((A ∪ B).sort (· ≤ ·)).Perm (A.sort (· ≤ ·) ++ B.sort (· ≤ ·)) := by
    rw [List.perm_ext_iff_of_nodup ((A ∪ B).sort_nodup _) hnodupAB]
    intro x
    simp [Finset.mem_sort, Finset.mem_union]
  have hp1 : ((A ∪ B).sort (· ≤ ·)).Pairwise (· ≤ ·) := (A ∪ B).pairwise_sort _
  have hp2 : (A.sort (· ≤ ·) ++ B.sort (· ≤ ·)).Pairwise (· ≤ ·) :=
    List.pairwise_append.mpr ⟨A.pairwise_sort _, B.pairwise_sort _,
      fun a ha b hb ↦ (hlt a ((A.mem_sort _).mp ha) b ((B.mem_sort _).mp hb)).le⟩
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2) hp1 hp2

private lemma twoSided_block_ratio_le {S Ω : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
    {T : Matrix S S ℝ} (hP : IsStochasticMatrix T) {π : S → ℝ} (hπ_prob : IsProbDist π)
    (hπ_stat : IsStationaryMeasure T π) (hπ_pos : ∀ y, 0 < π y)
    {P : Measure Ω} [IsProbabilityMeasure P] {C : ℤ → Ω → S} (hC : ∀ t, Measurable (C t))
    (hLaw : ∀ t₀ : ℤ, HasLaw (fun ω (n : ℕ) ↦ C (t₀ + n) ω)
      (markovChainLaw hπ_prob.toPMF.toMeasure (Matrix.rowStochastic.toKernel hP.toRowStochastic)) P)
    {C₀ ρ : ℝ} (hC₀ : 0 ≤ C₀) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hmix : ∀ (n : ℕ) (x y : S), |(T ^ n) x y / π y - 1| ≤ C₀ * ρ ^ n)
    {W : Finset ℤ} {j : ℤ} {d : ℕ} (hd1 : 1 ≤ d)
    (hsep : ∀ w ∈ W, d ≤ Int.natAbs (w - j))
    (hδ : C₀ * ρ ^ d ≤ 1 / 2)
    (x : S) (w : W → S)
    (hpos : P.real {ω | C j ω = x ∧ coordBlock C W ω = w} ≠ 0) :
    P.real {ω | C j ω = x ∧ coordBlock C W ω = w} /
        (P.real {ω | C j ω = x} * P.real {ω | coordBlock C W ω = w}) ≤
      1 + 7 * (C₀ * ρ ^ d) := by
  classical
  let δ : ℝ := C₀ * ρ ^ d
  have hδ_nn : 0 ≤ δ := mul_nonneg hC₀ (pow_nonneg hρ.1.le d)
  have hmix_up : ∀ {n : ℕ} (_ : d ≤ n) (a b : S), (T ^ n) a b / π b ≤ 1 + δ := by
    intro n hn a b
    have hpow : ρ ^ n ≤ ρ ^ d := pow_le_pow_of_le_one hρ.1.le hρ.2.le hn
    have h1 := (abs_le.mp (hmix n a b)).2
    have h2 : C₀ * ρ ^ n ≤ δ := mul_le_mul_of_nonneg_left hpow hC₀
    linarith
  have hmix_lo : ∀ {n : ℕ} (_ : d ≤ n) (a b : S), 1 - δ ≤ (T ^ n) a b / π b := by
    intro n hn a b
    have hpow : ρ ^ n ≤ ρ ^ d := pow_le_pow_of_le_one hρ.1.le hρ.2.le hn
    have h1 := (abs_le.mp (hmix n a b)).1
    have h2 : C₀ * ρ ^ n ≤ δ := mul_le_mul_of_nonneg_left hpow hC₀
    linarith
  have hj_not : j ∉ W := fun hj ↦ by
    have := hsep j hj
    simp only [sub_self, Int.natAbs_zero] at this
    omega
  let WL : Finset ℤ := W.filter (· < j)
  let WR : Finset ℤ := W.filter (j < ·)
  have hW_eq : W = WL ∪ WR := by
    ext t
    simp only [WL, WR, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro ht
      have htd := hsep t ht
      rcases lt_trichotomy t j with hlt | rfl | hgt
      · exact Or.inl ⟨ht, hlt⟩
      · simp only [sub_self, Int.natAbs_zero] at htd; omega
      · exact Or.inr ⟨ht, hgt⟩
    · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
  have hins_eq : insert j W = (WL ∪ {j}) ∪ WR := by
    ext t
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, WL, WR, Finset.mem_filter]
    constructor
    · rintro (rfl | ht)
      · exact Or.inl (Or.inr rfl)
      · have htd := hsep t ht
        rcases lt_trichotomy t j with hlt | rfl | hgt
        · exact Or.inl (Or.inl ⟨ht, hlt⟩)
        · simp only [sub_self, Int.natAbs_zero] at htd; omega
        · exact Or.inr ⟨ht, hgt⟩
    · rintro ((⟨ht, _⟩ | rfl) | ⟨ht, _⟩) <;> [exact Or.inr ht; exact Or.inl rfl; exact Or.inr ht]
  let c : ℤ → S := fun t ↦ if t = j then x else if ht : t ∈ W then w ⟨t, ht⟩ else x
  have hcj : c j = x := by simp [c]
  have hcW : ∀ i : W, c i.1 = w i := fun ⟨t, ht⟩ ↦ by
    have hne : t ≠ j := fun h ↦ hj_not (h ▸ ht)
    simp [c, hne, ht]
  have hjW_set : {ω | C j ω = x ∧ coordBlock C W ω = w} =
      {ω | ∀ t ∈ (insert j W).sort (· ≤ ·), C t ω = c t} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.mem_sort, Finset.mem_insert, funext_iff, coordBlock_apply]
    constructor
    · rintro ⟨hjω, hWω⟩ t (rfl | ht)
      · exact hjω.trans hcj.symm
      · exact (hWω ⟨t, ht⟩).trans (hcW ⟨t, ht⟩).symm
    · intro h
      refine ⟨(h j (Or.inl rfl)).trans hcj, fun ⟨t, ht⟩ ↦ ?_⟩
      exact (h t (Or.inr ht)).trans (hcW ⟨t, ht⟩)
  let f : ℤ → ℤ → ℝ := fun a b ↦ (T ^ (b - a).toNat) (c a) (c b)
  have hP_j : P.real {ω | C j ω = x} = π x := prob_singleton_eq hP hπ_prob hπ_stat hC hLaw j x
  have hP_W_pos : P.real {ω | coordBlock C W ω = w} ≠ 0 := by
    intro h0
    have hle : P.real {ω | C j ω = x ∧ coordBlock C W ω = w} ≤
        P.real {ω | coordBlock C W ω = w} := measureReal_mono fun _ h ↦ h.2
    have hnn : 0 ≤ P.real {ω | C j ω = x ∧ coordBlock C W ω = w} := measureReal_nonneg
    exact hpos (le_antisymm (hle.trans_eq h0) hnn)
  rcases WL.eq_empty_or_nonempty with hWL_empty | hWL_ne <;>
    rcases WR.eq_empty_or_nonempty with hWR_empty | hWR_ne
  · have hW_empty : W = ∅ := by rw [hW_eq, hWL_empty, hWR_empty, Finset.empty_union]
    have hmem : ∀ ω, coordBlock C W ω = w := fun ω ↦ funext fun ⟨t, ht⟩ ↦
      False.elim (Finset.notMem_empty t (hW_empty ▸ ht))
    have hset_W : {ω | coordBlock C W ω = w} = Set.univ := by ext ω; simp [hmem ω]
    have hset_jW : {ω | C j ω = x ∧ coordBlock C W ω = w} = {ω | C j ω = x} := by
      ext ω; simp [hmem ω]
    have huniv : P.real Set.univ = 1 := by rw [Measure.real, measure_univ, ENNReal.toReal_one]
    rw [hset_jW, hset_W, huniv, mul_one, div_self (by rwa [hset_jW] at hpos)]
    linarith
  · have hW_WR : W = WR := by rw [hW_eq, hWL_empty, Finset.empty_union]
    let lR : List ℤ := WR.sort (· ≤ ·)
    have hlR_ne : lR ≠ [] := List.ne_nil_of_length_pos (by
      rw [Finset.length_sort]; exact Finset.card_pos.mpr hWR_ne)
    have hj_lt_WR : ∀ a ∈ ({j} : Finset ℤ), ∀ b ∈ WR, a < b := fun a ha b hb ↦ by
      rw [Finset.mem_singleton] at ha
      rw [ha]
      exact (Finset.mem_filter.mp hb).2
    have hsort_jW : (insert j W).sort (· ≤ ·) = j :: lR := by
      rw [hins_eq, hWL_empty, Finset.empty_union, finset_sort_eq_append hj_lt_WR,
        Finset.sort_singleton, List.singleton_append]
    have hP_W : P.real {ω | coordBlock C W ω = w} = π (c (lR.head hlR_ne)) * zipProd f lR := by
      rw [prob_finset_eq C W w c hcW, hW_WR]
      exact prob_list_eq_zipProd hP hπ_prob hπ_stat hC hLaw c hlR_ne (WR.sortedLT_sort)
    have hP_jW : P.real {ω | C j ω = x ∧ coordBlock C W ω = w} =
        π x * f j (lR.head hlR_ne) * zipProd f lR := by
      rw [hjW_set, hsort_jW]
      have hzip_j : zipProd f (j :: lR) = f j (lR.head hlR_ne) * zipProd f lR := by
        obtain ⟨u, rs, hlr⟩ := List.exists_cons_of_ne_nil hlR_ne
        rw [show lR.head hlR_ne = u by simp [hlr]]
        conv_lhs => rw [hlr, zipProd_cons_cons]
        rw [hlr]
      have heq := prob_list_eq_zipProd hP hπ_prob hπ_stat hC hLaw c
        (List.cons_ne_nil j lR) ((hsort_jW ▸ (insert j W).sortedLT_sort))
      rw [List.head_cons, hcj, hzip_j] at heq
      rw [heq, mul_assoc]
    have hu_mem : lR.head hlR_ne ∈ W := by
      rw [hW_WR, ← Finset.mem_sort (· ≤ ·)]
      exact List.head_mem hlR_ne
    have hju_dist : d ≤ (lR.head hlR_ne - j).toNat := by
      have h1 := hsep (lR.head hlR_ne) hu_mem
      have h2 := (Finset.mem_filter.mp (hW_WR ▸ hu_mem)).2
      omega
    have hzipR_ne : zipProd f lR ≠ 0 := by
      intro h0
      rw [hP_jW, h0, mul_zero] at hpos
      exact hpos rfl
    have hratio_eq : P.real {ω | C j ω = x ∧ coordBlock C W ω = w} /
        (P.real {ω | C j ω = x} * P.real {ω | coordBlock C W ω = w}) =
        (T ^ (lR.head hlR_ne - j).toNat) x (c (lR.head hlR_ne)) / π (c (lR.head hlR_ne)) := by
      rw [hP_jW, hP_j, hP_W]
      have hπx : π x ≠ 0 := (hπ_pos x).ne'
      have hπu : π (c (lR.head hlR_ne)) ≠ 0 := (hπ_pos _).ne'
      have hcancel : (π x * f j (lR.head hlR_ne) * zipProd f lR) /
          (π x * (π (c (lR.head hlR_ne)) * zipProd f lR)) =
          f j (lR.head hlR_ne) / π (c (lR.head hlR_ne)) := by
        field_simp [hπx, hπu, hzipR_ne]
      rw [hcancel]
      simp only [f, hcj]
    rw [hratio_eq]
    exact (hmix_up hju_dist x (c (lR.head hlR_ne))).trans (by linarith)
  · have hW_WL : W = WL := by rw [hW_eq, hWR_empty, Finset.union_empty]
    let lL : List ℤ := WL.sort (· ≤ ·)
    have hlL_ne : lL ≠ [] := List.ne_nil_of_length_pos (by
      rw [Finset.length_sort]; exact Finset.card_pos.mpr hWL_ne)
    have hWL_lt_j : ∀ a ∈ WL, ∀ b ∈ ({j} : Finset ℤ), a < b := fun a ha b hb ↦ by
      rw [Finset.mem_singleton] at hb
      rw [hb]
      exact (Finset.mem_filter.mp ha).2
    have hsort_jW : (insert j W).sort (· ≤ ·) = lL ++ [j] := by
      rw [hins_eq, hWR_empty, Finset.union_empty, finset_sort_eq_append hWL_lt_j,
        Finset.sort_singleton]
    have hP_W : P.real {ω | coordBlock C W ω = w} = π (c (lL.head hlL_ne)) * zipProd f lL := by
      rw [prob_finset_eq C W w c hcW, hW_WL]
      exact prob_list_eq_zipProd hP hπ_prob hπ_stat hC hLaw c hlL_ne (WL.sortedLT_sort)
    have hP_jW : P.real {ω | C j ω = x ∧ coordBlock C W ω = w} =
        π (c (lL.head hlL_ne)) * zipProd f lL * f (lL.getLast hlL_ne) j := by
      rw [hjW_set, hsort_jW]
      have heq := prob_list_eq_zipProd hP hπ_prob hπ_stat hC hLaw c
        (List.append_ne_nil_of_left_ne_nil hlL_ne [j])
        ((hsort_jW ▸ (insert j W).sortedLT_sort))
      rw [List.head_append_of_ne_nil hlL_ne, zipProd_append_singleton f lL hlL_ne j] at heq
      rw [heq, mul_assoc]
    have hv_mem : lL.getLast hlL_ne ∈ W := by
      rw [hW_WL, ← Finset.mem_sort (· ≤ ·)]
      exact List.getLast_mem hlL_ne
    have hvj_dist : d ≤ (j - lL.getLast hlL_ne).toNat := by
      have h1 := hsep (lL.getLast hlL_ne) hv_mem
      have h2 := (Finset.mem_filter.mp (hW_WL ▸ hv_mem)).2
      omega
    have hzipL_ne : zipProd f lL ≠ 0 := by
      intro h0
      rw [hP_jW, h0, mul_zero, zero_mul] at hpos
      exact hpos rfl
    have hratio_eq : P.real {ω | C j ω = x ∧ coordBlock C W ω = w} /
        (P.real {ω | C j ω = x} * P.real {ω | coordBlock C W ω = w}) =
        (T ^ (j - lL.getLast hlL_ne).toNat) (c (lL.getLast hlL_ne)) x / π x := by
      rw [hP_jW, hP_j, hP_W]
      have hπx : π x ≠ 0 := (hπ_pos x).ne'
      have hπhead : π (c (lL.head hlL_ne)) ≠ 0 := (hπ_pos _).ne'
      have hcancel : (π (c (lL.head hlL_ne)) * zipProd f lL * f (lL.getLast hlL_ne) j) /
          (π x * (π (c (lL.head hlL_ne)) * zipProd f lL)) =
          f (lL.getLast hlL_ne) j / π x := by
        field_simp [hπx, hπhead, hzipL_ne]
      rw [hcancel]
      simp only [f, hcj]
    rw [hratio_eq]
    exact (hmix_up hvj_dist (c (lL.getLast hlL_ne)) x).trans (by linarith)
  · let lL : List ℤ := WL.sort (· ≤ ·)
    let lR : List ℤ := WR.sort (· ≤ ·)
    have hlL_ne : lL ≠ [] := List.ne_nil_of_length_pos (by
      rw [Finset.length_sort]; exact Finset.card_pos.mpr hWL_ne)
    have hlR_ne : lR ≠ [] := List.ne_nil_of_length_pos (by
      rw [Finset.length_sort]; exact Finset.card_pos.mpr hWR_ne)
    have hWL_lt_WR : ∀ a ∈ WL, ∀ b ∈ WR, a < b := fun a ha b hb ↦
      lt_trans (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    have hWL_lt_j : ∀ a ∈ WL, ∀ b ∈ ({j} : Finset ℤ), a < b := fun a ha b hb ↦ by
      rw [Finset.mem_singleton] at hb
      exact hb ▸ (Finset.mem_filter.mp ha).2
    have hWLj_lt_WR : ∀ a ∈ WL ∪ {j}, ∀ b ∈ WR, a < b := fun a ha b hb ↦ by
      rcases Finset.mem_union.mp ha with haL | haJ
      · exact hWL_lt_WR a haL b hb
      · rw [Finset.mem_singleton] at haJ
        exact haJ ▸ (Finset.mem_filter.mp hb).2
    have hsort_W : W.sort (· ≤ ·) = lL ++ lR := by
      rw [hW_eq, finset_sort_eq_append hWL_lt_WR]
    have hsort_jW : (insert j W).sort (· ≤ ·) = lL ++ (j :: lR) := by
      rw [hins_eq, finset_sort_eq_append hWLj_lt_WR, finset_sort_eq_append hWL_lt_j,
        Finset.sort_singleton, List.append_assoc, List.singleton_append]
    let v : ℤ := lL.getLast hlL_ne
    let u : ℤ := lR.head hlR_ne
    have hP_W : P.real {ω | coordBlock C W ω = w} =
        π (c (lL.head hlL_ne)) * (zipProd f lL * f v u * zipProd f lR) := by
      rw [prob_finset_eq C W w c hcW, hsort_W]
      have heq := prob_list_eq_zipProd hP hπ_prob hπ_stat hC hLaw c
        (List.append_ne_nil_of_left_ne_nil hlL_ne lR) (hsort_W ▸ W.sortedLT_sort)
      rw [List.head_append_of_ne_nil hlL_ne, zipProd_append f lL lR hlL_ne hlR_ne] at heq
      exact heq
    have hP_jW : P.real {ω | C j ω = x ∧ coordBlock C W ω = w} =
        π (c (lL.head hlL_ne)) * (zipProd f lL * f v j * f j u * zipProd f lR) := by
      rw [hjW_set, hsort_jW]
      have heq := prob_list_eq_zipProd hP hπ_prob hπ_stat hC hLaw c
        (List.append_ne_nil_of_left_ne_nil hlL_ne (j :: lR))
        (hsort_jW ▸ (insert j W).sortedLT_sort)
      rw [List.head_append_of_ne_nil hlL_ne, zipProd_append_cons f lL j lR hlL_ne hlR_ne] at heq
      exact heq
    have hv_mem : v ∈ WL := (WL.mem_sort (· ≤ ·)).mp (List.getLast_mem hlL_ne)
    have hu_mem : u ∈ WR := (WR.mem_sort (· ≤ ·)).mp (List.head_mem hlR_ne)
    have hv_sep := hsep v (hW_eq ▸ Finset.mem_union_left WR hv_mem)
    have hu_sep := hsep u (hW_eq ▸ Finset.mem_union_right WL hu_mem)
    have hv_lt : v < j := (Finset.mem_filter.mp hv_mem).2
    have hu_gt : j < u := (Finset.mem_filter.mp hu_mem).2
    have hvj_dist : d ≤ (j - v).toNat := by omega
    have hju_dist : d ≤ (u - j).toNat := by omega
    have hvu_dist : d ≤ (u - v).toNat := by omega
    have hzipL_ne : zipProd f lL ≠ 0 := by
      intro h0
      rw [hP_jW, h0, zero_mul, zero_mul, zero_mul, mul_zero] at hpos
      exact hpos rfl
    have hzipR_ne : zipProd f lR ≠ 0 := by
      intro h0
      rw [hP_jW, h0, mul_zero, mul_zero] at hpos
      exact hpos rfl
    have hfvu_ne : f v u ≠ 0 := by
      intro h0
      rw [hP_W, h0, mul_zero, zero_mul, mul_zero] at hP_W_pos
      exact hP_W_pos rfl
    have hratio_eq : P.real {ω | C j ω = x ∧ coordBlock C W ω = w} /
        (P.real {ω | C j ω = x} * P.real {ω | coordBlock C W ω = w}) =
        ((f v j / π x) * (f j u / π (c u))) / (f v u / π (c u)) := by
      rw [hP_jW, hP_j, hP_W]
      have hπhead : π (c (lL.head hlL_ne)) ≠ 0 := (hπ_pos _).ne'
      have hπx : π x ≠ 0 := (hπ_pos x).ne'
      have hπu : π (c u) ≠ 0 := (hπ_pos _).ne'
      field_simp [hπhead, hπx, hπu, hzipL_ne, hzipR_ne, hfvu_ne]
    rw [hratio_eq]
    have h1 : f v j / π x ≤ 1 + δ := by
      simpa [f, hcj] using hmix_up hvj_dist (c v) x
    have h2 : f j u / π (c u) ≤ 1 + δ := by
      simpa [f, hcj] using hmix_up hju_dist x (c u)
    have h3 : 1 - δ ≤ f v u / π (c u) := hmix_lo hvu_dist (c v) (c u)
    have h1_nn : 0 ≤ f v j / π x :=
      div_nonneg ((hP.pow _).nonneg _ _) (hπ_pos x).le
    have h2_nn : 0 ≤ f j u / π (c u) :=
      div_nonneg ((hP.pow _).nonneg _ _) (hπ_pos (c u)).le
    have hden_pos : 0 < 1 - δ := by linarith
    have hnum_le : (f v j / π x) * (f j u / π (c u)) ≤ (1 + δ) * (1 + δ) :=
      mul_le_mul h1 h2 h2_nn (by linarith)
    have hdiv1 : ((f v j / π x) * (f j u / π (c u))) / (f v u / π (c u)) ≤
        ((1 + δ) * (1 + δ)) / (1 - δ) :=
      div_le_div₀ (by positivity) hnum_le hden_pos h3
    have hdiv2 : ((1 + δ) * (1 + δ)) / (1 - δ) ≤ 1 + 7 * δ := by
      rw [div_le_iff₀ hden_pos]
      nlinarith
    exact hdiv1.trans hdiv2

/-- Uniform geometric mutual information decay between `C j` and any separated finite block
`coordBlock C W` (`∀ w ∈ W, d ≤ |w - j|`, `1 ≤ d`) under a stationary primitive Markov law. -/
theorem mutualInfoRV_markov_twoSided_le {S Ω : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
    {T : Matrix S S ℝ} (hP : IsStochasticMatrix T) (hPrim : T.IsPrimitive)
    {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure T π)
    {P : Measure Ω} [IsProbabilityMeasure P] {C : ℤ → Ω → S} (hC : ∀ t, Measurable (C t))
    (hLaw : ∀ t₀ : ℤ, HasLaw (fun ω (n : ℕ) ↦ C (t₀ + n) ω)
      (markovChainLaw hπ_prob.toPMF.toMeasure
        (Matrix.rowStochastic.toKernel hP.toRowStochastic)) P) :
    ∃ C_const ≥ 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (j : ℤ) (W : Finset ℤ) (d : ℕ), 1 ≤ d →
        (∀ w ∈ W, d ≤ Int.natAbs (w - j)) →
          (mutualInfoRV (C j) (coordBlock C W) P).toReal ≤ C_const * ρ ^ d := by
  have hπ_pos : ∀ y : S, 0 < π y :=
    (exists_stationary_pos_of_isPrimitive hP hPrim).2 hπ_prob hπ_stat
  obtain ⟨C₀, hC₀, ρ, hρ, hmix⟩ := isPrimitive_exists_psiMixing hP hPrim hπ_prob hπ_stat
  let C_const : ℝ := max (7 * C₀) (2 * C₀ * Real.log (Fintype.card S))
  have hC_nn : 0 ≤ C_const := le_max_of_le_left (mul_nonneg (by norm_num) hC₀)
  refine ⟨C_const, hC_nn, ρ, hρ, fun j W d hd1 hsep ↦ ?_⟩
  let _ : DiscreteMeasurableSpace S := MeasurableSingletonClass.toDiscreteMeasurableSpace
  have hCW : Measurable (coordBlock C W) := measurable_coordBlock hC W
  by_cases hδ : C₀ * ρ ^ d ≤ 1 / 2
  · have hmi := mutualInfoRV_le_sum_log_ratio (hC j) hCW (η := 7 * (C₀ * ρ ^ d))
      (fun x w hpos ↦ twoSided_block_ratio_le hP hπ_prob hπ_stat hπ_pos hC hLaw hC₀ hρ hmix
        hd1 hsep hδ x w hpos)
    have hle : 7 * (C₀ * ρ ^ d) ≤ C_const * ρ ^ d := by
      have : 7 * C₀ ≤ C_const := le_max_left _ _
      have := mul_le_mul_of_nonneg_right this (pow_nonneg hρ.1.le d)
      linarith
    exact hmi.trans hle
  · have hlt : 1 / 2 < C₀ * ρ ^ d := lt_of_not_ge hδ
    have hcard_pos : (1 : ℝ) ≤ Fintype.card S := by exact_mod_cast Fintype.card_pos (α := S)
    have hlog_nn : 0 ≤ Real.log (Fintype.card S) := Real.log_nonneg hcard_pos
    have hmi := mutualInfoRV_le_log_card (P := P) (hC j) hCW
    have hle1 : Real.log (Fintype.card S) ≤ (2 * C₀ * ρ ^ d) * Real.log (Fintype.card S) := by
      have h2 : 1 ≤ 2 * C₀ * ρ ^ d := by linarith
      calc Real.log (Fintype.card S)
          = 1 * Real.log (Fintype.card S) := (one_mul _).symm
        _ ≤ (2 * C₀ * ρ ^ d) * Real.log (Fintype.card S) := mul_le_mul_of_nonneg_right h2 hlog_nn
    have hle2 : (2 * C₀ * Real.log (Fintype.card S)) * ρ ^ d ≤ C_const * ρ ^ d :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hρ.1.le d)
    calc (mutualInfoRV (C j) (coordBlock C W) P).toReal
        ≤ Real.log (Fintype.card S) := hmi
      _ ≤ (2 * C₀ * Real.log (Fintype.card S)) * ρ ^ d := by linarith
      _ ≤ C_const * ρ ^ d := hle2

/-- One-sided right-block geometric mutual information decay for `W ⊆ [j + d, ∞)` (`1 ≤ d`). -/
theorem mutualInfoRV_markov_right_le {S Ω : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
    {T : Matrix S S ℝ} (hP : IsStochasticMatrix T) (hPrim : T.IsPrimitive)
    {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure T π)
    {P : Measure Ω} [IsProbabilityMeasure P] {C : ℤ → Ω → S} (hC : ∀ t, Measurable (C t))
    (hLaw : ∀ t₀ : ℤ, HasLaw (fun ω (n : ℕ) ↦ C (t₀ + n) ω)
      (markovChainLaw hπ_prob.toPMF.toMeasure
        (Matrix.rowStochastic.toKernel hP.toRowStochastic)) P) :
    ∃ C_const ≥ 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (j : ℤ) (W : Finset ℤ) (d : ℕ), 1 ≤ d →
        (∀ w ∈ W, j + d ≤ w) →
          (mutualInfoRV (C j) (coordBlock C W) P).toReal ≤ C_const * ρ ^ d := by
  obtain ⟨C_const, hC_nn, ρ, hρ, hbound⟩ :=
    mutualInfoRV_markov_twoSided_le hP hPrim hπ_prob hπ_stat hC hLaw
  exact ⟨C_const, hC_nn, ρ, hρ, fun j W d hd1 hR ↦
    hbound j W d hd1 fun w hw ↦ by have := hR w hw; omega⟩

/-- One-sided left-block geometric mutual information decay for `W ⊆ (-∞, j - d]` (`1 ≤ d`). -/
theorem mutualInfoRV_markov_left_le {S Ω : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
    {T : Matrix S S ℝ} (hP : IsStochasticMatrix T) (hPrim : T.IsPrimitive)
    {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure T π)
    {P : Measure Ω} [IsProbabilityMeasure P] {C : ℤ → Ω → S} (hC : ∀ t, Measurable (C t))
    (hLaw : ∀ t₀ : ℤ, HasLaw (fun ω (n : ℕ) ↦ C (t₀ + n) ω)
      (markovChainLaw hπ_prob.toPMF.toMeasure
        (Matrix.rowStochastic.toKernel hP.toRowStochastic)) P) :
    ∃ C_const ≥ 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (j : ℤ) (W : Finset ℤ) (d : ℕ), 1 ≤ d →
        (∀ w ∈ W, w + d ≤ j) →
          (mutualInfoRV (C j) (coordBlock C W) P).toReal ≤ C_const * ρ ^ d := by
  obtain ⟨C_const, hC_nn, ρ, hρ, hbound⟩ :=
    mutualInfoRV_markov_twoSided_le hP hPrim hπ_prob hπ_stat hC hLaw
  exact ⟨C_const, hC_nn, ρ, hρ, fun j W d hd1 hL ↦
    hbound j W d hd1 fun w hw ↦ by have := hL w hw; omega⟩

end MutualInfoDecay

/-! ### 3. Fast-Mixing VLMC Assumption and `lemma:mi_bound` -/

section FastMixingVLMC

/-- Length-`L` sliding context window `C_i = (X_i, X_{i+1}, ..., X_{i + L - 1})`. -/
def contextWindow {Ω V : Type*} (X : ℤ → Ω → V) (L : ℕ) (i : ℤ) (ω : Ω) : Fin L → V :=
  fun r ↦ X (i + (r.1 : ℤ)) ω

lemma contextWindow_def {Ω V : Type*} (X : ℤ → Ω → V) (L : ℕ) (i : ℤ) :
    contextWindow X L i = fun ω (r : Fin L) ↦ X (i + (r.1 : ℤ)) ω := by rfl

@[simp, grind =] lemma contextWindow_apply {Ω V : Type*} (X : ℤ → Ω → V) (L : ℕ) (i : ℤ)
    (ω : Ω) (r : Fin L) :
    contextWindow X L i ω r = X (i + (r.1 : ℤ)) ω := by rfl

/-- Measurability of the sliding `L`-context window `contextWindow X L i`. -/
lemma measurable_contextWindow {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
    {X : ℤ → Ω → V} (hX : ∀ t, Measurable (X t)) (L : ℕ) (i : ℤ) :
    Measurable (contextWindow X L i) :=
  Measurable.of_eval fun r ↦ hX (i + (r.1 : ℤ))

/-- Fast-mixing VLMC hypothesis (`assump:fast_mixing_vlmc`): the process `(X_i)_{i ∈ ℤ}` has
finite context length `1 ≤ L`, and its induced `L`-context sequence `contextWindow X L` evolves as
a stationary finite-state Markov chain whose transition matrix is irreducible and aperiodic. -/
def IsFastMixingVLMC {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    (X : ℤ → Ω → V) (P : Measure Ω) (L : ℕ) : Prop :=
  1 ≤ L ∧
    ∃ (T : Matrix (Fin L → V) (Fin L → V) ℝ) (π : (Fin L → V) → ℝ)
      (hP : IsStochasticMatrix T),
      T.IsIrreducible ∧ T.IsAperiodic ∧
        ∃ (hπ_prob : IsProbDist π), IsStationaryMeasure T π ∧
          ∀ t₀ : ℤ,
            HasLaw (fun ω (n : ℕ) ↦ contextWindow X L (t₀ + (n : ℤ)) ω)
              (markovChainLaw hπ_prob.toPMF.toMeasure
                (Matrix.rowStochastic.toKernel hP.toRowStochastic)) P

lemma isFastMixingVLMC_iff {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    (X : ℤ → Ω → V) (P : Measure Ω) (L : ℕ) :
    IsFastMixingVLMC X P L ↔
      1 ≤ L ∧
        ∃ (T : Matrix (Fin L → V) (Fin L → V) ℝ) (π : (Fin L → V) → ℝ)
          (hP : IsStochasticMatrix T),
          T.IsIrreducible ∧ T.IsAperiodic ∧
            ∃ (hπ_prob : IsProbDist π), IsStationaryMeasure T π ∧
              ∀ t₀ : ℤ,
                HasLaw (fun ω (n : ℕ) ↦ contextWindow X L (t₀ + (n : ℤ)) ω)
                  (markovChainLaw hπ_prob.toPMF.toMeasure
                    (Matrix.rowStochastic.toKernel hP.toRowStochastic)) P := Iff.rfl

/-- Canonical path-space realization of `IsFastMixingVLMC` on `ℤ → V`: any shift-compatible,
irreducible, aperiodic stochastic transition matrix on `Fin L → V` (`1 ≤ L`) induces a
probability measure `P` on `ℤ → V` satisfying `IsFastMixingVLMC (fun t ω ↦ ω t) P L`. -/
theorem exists_isFastMixingVLMC_of_matrix {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    {L : ℕ} (hL : 1 ≤ L)
    {T : Matrix (Fin L → V) (Fin L → V) ℝ} (hP : IsStochasticMatrix T)
    (hIrr : T.IsIrreducible) (hAp : T.IsAperiodic)
    (hcompat : ∀ c c' : Fin L → V, T c c' ≠ 0 →
      ∀ (r : ℕ) (hr : r + 1 < L), c' ⟨r, by omega⟩ = c ⟨r + 1, hr⟩) :
    ∃ P : Measure (ℤ → V), IsProbabilityMeasure P ∧
      IsFastMixingVLMC (fun t (ω : ℤ → V) ↦ ω t) P L := by
  classical
  let _ : DiscreteMeasurableSpace V := MeasurableSingletonClass.toDiscreteMeasurableSpace
  let S := Fin L → V
  have hPrim : T.IsPrimitive :=
    (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic T).mpr ⟨hIrr, hAp⟩
  obtain ⟨⟨π, ⟨hπ_prob, hπ_stat⟩, _⟩, _⟩ := exists_stationary_pos_of_isPrimitive hP hPrim
  let μ : Measure (ℤ → S) := stationaryZMarkovLaw T hP π hπ_prob hπ_stat
  let idx0 : Fin L := ⟨0, hL⟩
  let Φ : (ℤ → S) → (ℤ → V) := fun η t ↦ η t idx0
  have hΦ : Measurable Φ := Measurable.of_eval fun t ↦
    (measurable_pi_apply idx0).comp (measurable_pi_apply t)
  let P : Measure (ℤ → V) := μ.map Φ
  have hP_prob : IsProbabilityMeasure P :=
    ⟨by rw [Measure.map_apply hΦ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine ⟨P, hP_prob, hL, T, π, hP, hIrr, hAp, hπ_prob, hπ_stat, fun t₀ ↦ ?_⟩
  let C_src : ℤ → (ℤ → S) → S := fun t η ↦ η t
  have hC_src : ∀ t, Measurable (C_src t) := fun t ↦ measurable_pi_apply t
  have hLaw_src : ∀ t : ℤ, HasLaw (fun (η : ℤ → S) (n : ℕ) ↦ C_src (t + n) η)
      (markovChainLaw hπ_prob.toPMF.toMeasure
        (Matrix.rowStochastic.toKernel hP.toRowStochastic)) μ :=
    hasLaw_stationaryZMarkovLaw_shift T hP π hπ_prob hπ_stat
  have hstep_ae : ∀ m : ℤ, ∀ᵐ η ∂μ,
      ∀ (r : ℕ) (hr : r + 1 < L), η (m + 1) ⟨r, by omega⟩ = η m ⟨r + 1, hr⟩ := by
    intro m
    let bad : Set (ℤ → S) :=
      {η | ∃ (r : ℕ) (hr : r + 1 < L), η (m + 1) ⟨r, by omega⟩ ≠ η m ⟨r + 1, hr⟩}
    let badPairs : Finset (S × S) :=
      Finset.univ.filter fun p ↦ ∃ (r : ℕ) (hr : r + 1 < L), p.2 ⟨r, by omega⟩ ≠ p.1 ⟨r + 1, hr⟩
    have hsub : bad ⊆ ⋃ p ∈ badPairs, {η | η m = p.1 ∧ η (m + 1) = p.2} := by
      intro η ⟨r, hr, hne⟩
      refine Set.mem_iUnion₂.mpr ⟨(η m, η (m + 1)), ?_, rfl, rfl⟩
      dsimp only [badPairs]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, hr, hne⟩
    have hzero : ∀ p ∈ badPairs, μ {η | η m = p.1 ∧ η (m + 1) = p.2} = 0 := by
      intro p hp
      dsimp only [badPairs] at hp
      have hp_bad := (Finset.mem_filter.mp hp).2
      have hT0 : T p.1 p.2 = 0 := by
        by_contra hne
        obtain ⟨r, hr, hdiff⟩ := hp_bad
        exact hdiff (hcompat p.1 p.2 hne r hr)
      have hreal : μ.real {η | η m = p.1 ∧ η (m + 1) = p.2} = 0 := by
        have hpair := sorted_pair_prob_eq_two hP hπ_prob hπ_stat hC_src hLaw_src
          (lt_add_one m) p.1 p.2
        have hm1 : (m + 1 - m).toNat = 1 := by omega
        simpa [C_src, hm1, hT0] using hpair
      rw [Measure.real] at hreal
      exact ((ENNReal.toReal_eq_zero_iff _).mp hreal).resolve_right (measure_ne_top μ _)
    have hnull_union : μ (⋃ p ∈ badPairs, {η | η m = p.1 ∧ η (m + 1) = p.2}) = 0 :=
      (measure_biUnion_null_iff (Finset.countable_toSet badPairs)).mpr hzero
    have hnull : μ bad = 0 := measure_mono_null hsub hnull_union
    exact ae_iff.mpr (by simpa [bad] using hnull)
  have hall_ae : ∀ᵐ η ∂μ, ∀ m : ℤ,
      ∀ (r : ℕ) (hr : r + 1 < L), η (m + 1) ⟨r, by omega⟩ = η m ⟨r + 1, hr⟩ :=
    ae_all_iff.mpr hstep_ae
  have hwin_ae : ∀ᵐ η ∂μ,
      ((fun (ω : ℤ → V) (n : ℕ) ↦ contextWindow (fun t η ↦ η t) L (t₀ + (n : ℤ)) ω) ∘ Φ) η =
        (fun (n : ℕ) ↦ η (t₀ + (n : ℤ))) := by
    refine hall_ae.mono fun η hη ↦ ?_
    have hind : ∀ (r : ℕ) (hr : r < L) (k : ℤ), η (k + (r : ℤ)) idx0 = η k ⟨r, hr⟩ := by
      intro r
      induction r with
      | zero =>
        intro hr k
        simp only [Nat.cast_zero, add_zero]
        rfl
      | succ r ih =>
        intro hr k
        have h1 : η (k + ((r + 1 : ℕ) : ℤ)) idx0 = η ((k + 1) + (r : ℤ)) idx0 := by
          congr 1; omega
        rw [h1, ih (by omega) (k + 1)]
        exact hη k r hr
    funext n r
    exact hind r.1 r.2 (t₀ + (n : ℤ))
  have hf_meas : Measurable (fun (ω : ℤ → V) (n : ℕ) ↦
      contextWindow (fun t η ↦ η t) L (t₀ + (n : ℤ)) ω) :=
    Measurable.of_eval fun n ↦ measurable_contextWindow measurable_pi_apply L (t₀ + (n : ℤ))
  refine ⟨hf_meas.aemeasurable, ?_⟩
  change P.map (fun (ω : ℤ → V) (n : ℕ) ↦ contextWindow (fun t η ↦ η t) L (t₀ + (n : ℤ)) ω) = _
  rw [show P = μ.map Φ from rfl, Measure.map_map hf_meas hΦ, Measure.map_congr hwin_ae]
  exact (hLaw_src t₀).map_eq

/-- Under `IsFastMixingVLMC X P L`, mutual information between `X j` and any finite separated
block `coordBlock (fun t ↦ X t) W` (`∀ w ∈ W, d ≤ |w - j|`, `1 ≤ d`) decays uniformly as
`C * ρ ^ d`, independently of the size and layout of `W`. -/
theorem IsFastMixingVLMC.exists_block_mi_bound {Ω V : Type*} [MeasurableSpace Ω]
    [Fintype V] [DecidableEq V] [Nonempty V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {X : ℤ → Ω → V} {P : Measure Ω} [IsProbabilityMeasure P] {L : ℕ}
    (hX : ∀ t, Measurable (X t)) (hVLMC : IsFastMixingVLMC X P L) :
    ∃ C ≥ 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (j : ℤ) (W : Finset ℤ) (d : ℕ), 1 ≤ d →
        (∀ w ∈ W, d ≤ Int.natAbs (w - j)) →
          (mutualInfoRV (X j) (coordBlock (fun t ↦ X t) W) P).toReal ≤ C * ρ ^ d := by
  let _ : DiscreteMeasurableSpace V := MeasurableSingletonClass.toDiscreteMeasurableSpace
  rcases hVLMC with ⟨hL, T, π, hP, hIrr, hAp, hπ_prob, hπ_stat, hLaw⟩
  have hPrim : T.IsPrimitive :=
    (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic T).mpr ⟨hIrr, hAp⟩
  let C_win : ℤ → Ω → (Fin L → V) := contextWindow X L
  have hC_win : ∀ t, Measurable (C_win t) := fun t ↦ measurable_contextWindow hX L t
  obtain ⟨C_const, hC_nn, ρ, hρ, hbound⟩ :=
    mutualInfoRV_markov_twoSided_le hP hPrim hπ_prob hπ_stat hC_win hLaw
  refine ⟨C_const, hC_nn, ρ, hρ, fun j W d hd1 hsep ↦ ?_⟩
  let idx0 : Fin L := ⟨0, hL⟩
  let f₁ : (Fin L → V) → V := fun c ↦ c idx0
  let f₂ : (∀ _ : W, Fin L → V) → (∀ _ : W, V) := fun y i ↦ y i idx0
  have hf₁ : Measurable f₁ := measurable_pi_apply idx0
  have hf₂ : Measurable f₂ := Measurable.of_eval fun i ↦ (measurable_pi_apply idx0).comp
    (measurable_pi_apply i)
  have hcomp₁ : f₁ ∘ C_win j = X j := by
    funext ω; simp [f₁, C_win, contextWindow_apply]
  have hcomp₂ : f₂ ∘ coordBlock C_win W = coordBlock (fun t ↦ X t) W := by
    funext ω i; simp [f₂, C_win, coordBlock_apply, contextWindow_apply]
  have hDPI := mutualInfoRV_comp_le (P := P) (hC_win j).aemeasurable
    (measurable_coordBlock hC_win W).aemeasurable hf₁ hf₂
  rw [hcomp₁, hcomp₂] at hDPI
  have hne_top : mutualInfoRV (C_win j) (coordBlock C_win W) P ≠ ∞ := by
    rw [mutualInfoRV_def]
    exact mutualInfo_ne_top_of_fintype _
  exact (ENNReal.toReal_mono hne_top hDPI).trans (hbound j W d hd1 hsep)

/-- Geometric mutual information decay (`lemma:mi_bound`, `eq:mi_sparse_block_main`):
under `IsFastMixingVLMC X P L`, there exist `C ≥ 0` and `ρ ∈ (0, 1)` such that for every
`i : ℤ`, spacing `d ≥ 1`, and finite length `M : ℕ`,
`I(X_i; X_{i+d}, X_{i+2d}, ..., X_{i+(M+1)d}) ≤ C * ρ ^ d` independently of `M`. -/
theorem mi_decay_sparse_block {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V]
    [Nonempty V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {X : ℤ → Ω → V} {P : Measure Ω} [IsProbabilityMeasure P] {L : ℕ}
    (hX : ∀ t, Measurable (X t)) (hVLMC : IsFastMixingVLMC X P L) :
    ∃ C ≥ 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ (i : ℤ) (d M : ℕ), 1 ≤ d →
      (mutualInfoRV (X i)
        (fun ω (m : Fin (M + 1)) ↦ X (i + ((m.1 + 1 : ℕ) : ℤ) * (d : ℤ)) ω) P).toReal ≤
        C * ρ ^ d := by
  let _ : DiscreteMeasurableSpace V := MeasurableSingletonClass.toDiscreteMeasurableSpace
  obtain ⟨C, hC_nn, ρ, hρ, hblock⟩ := hVLMC.exists_block_mi_bound hX
  refine ⟨C, hC_nn, ρ, hρ, fun i d M hd1 ↦ ?_⟩
  let W : Finset ℤ := Finset.univ.image (fun m : Fin (M + 1) ↦ i + ((m.1 + 1 : ℕ) : ℤ) * (d : ℤ))
  have hsep : ∀ w ∈ W, d ≤ Int.natAbs (w - i) := by
    intro w hw
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hw
    have hmul : (d : ℤ) ≤ ((m.1 + 1 : ℕ) : ℤ) * (d : ℤ) := by
      have : (1 : ℤ) ≤ ((m.1 + 1 : ℕ) : ℤ) := by omega
      nlinarith
    omega
  let g : (∀ _ : W, V) → (Fin (M + 1) → V) := fun y m ↦
    y ⟨i + ((m.1 + 1 : ℕ) : ℤ) * (d : ℤ), Finset.mem_image_of_mem _ (Finset.mem_univ m)⟩
  have hg : Measurable g := Measurable.of_eval fun m ↦ measurable_pi_apply _
  have hcomp : g ∘ coordBlock (fun t ↦ X t) W =
      (fun ω (m : Fin (M + 1)) ↦ X (i + ((m.1 + 1 : ℕ) : ℤ) * (d : ℤ)) ω) := by
    funext ω m; rfl
  have hDPI := mutualInfoRV_comp_le (P := P) (hX i).aemeasurable
    (measurable_coordBlock hX W).aemeasurable measurable_id hg
  rw [Function.id_comp, hcomp] at hDPI
  have hne_top : mutualInfoRV (X i) (coordBlock (fun t ↦ X t) W) P ≠ ∞ := by
    rw [mutualInfoRV_def]
    exact mutualInfo_ne_top_of_fintype _
  exact (ENNReal.toReal_mono hne_top hDPI).trans (hblock i W d hd1 hsep)

end FastMixingVLMC

end Papers.arxiv_2506_19037
