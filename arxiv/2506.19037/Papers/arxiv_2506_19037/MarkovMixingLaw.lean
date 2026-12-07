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

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.Unichain
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Data.List.Sort
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Process.MarkovChain

import PaperLib.Probability.Coupling.DoeblinMinorization
import PaperLib.Probability.MarkovChain.DoeblinCLT
import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Extension
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Probability.Kernel.Matrix.Basic
import TauCeti.Probability.Kernel.Matrix.Invariance
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.MarkovChain.Stationary

/-!
# Primitive Finite Markov Mixing, Bi-Infinite Stationary Laws, and Cylinder Factorization

This module establishes the finite-state Markov chain foundations needed for Assumption
`assump:fast_mixing_vlmc` and Lemma `lemma:mi_bound` (`arXiv:2506.19037v5`):

1. **Finite primitive Markov geometric & ψ-mixing**: strict positivity and uniqueness of the
   stationary distribution, Doeblin minorization of a strictly positive power `T ^ K`, and
   uniform exponential relative entrywise mixing `|(T ^ n) x y / π y - 1| ≤ C₀ * ρ ^ n`.
2. **Bi-infinite stationary Markov law on `ℤ → S` and sorted-cylinder factorization**:
   shift-invariance of `markovChainLaw`, Kolmogorov projective extension `stationaryZMarkovLaw`,
   Chapman–Kolmogorov matrix power summation `sum_prod_matrix_pow_eq`, and the exact strictly
   sorted cylinder probability product formula `prob_list_eq`.

## Main declarations

- `exists_stationary_pos_of_isPrimitive`, `isPrimitive_exists_psiMixing`: finite primitive
  Markov stationary positivity, uniqueness, and geometric ψ-mixing.
- `markovChainLaw_shift_invariant`, `stationaryZMarkovLaw`,
  `isProbabilityMeasure_stationaryZMarkovLaw`, `hasLaw_stationaryZMarkovLaw_shift`: bi-infinite
  stationary Markov law on `ℤ → S`.
- `sum_prod_matrix_pow_eq`, `prob_list_eq`: Chapman–Kolmogorov matrix power sum and exact
  finite-dimensional factorization on strictly increasing time lists.

## Source correspondence

- `assump:fast_mixing_vlmc`, `lemma:mi_bound`, and Appendix `app:mi_decay`
  (`arXiv:2506.19037v5`, lines 473–480, 917–977).
-/

public section

namespace Papers.arxiv_2506_19037

open MeasureTheory ProbabilityTheory Set Filter TauCeti TauCeti.Probability
open scoped BigOperators Matrix ENNReal NNReal

/-! ### 1. Finite Primitive Markov Geometric and ψ-Mixing -/

section PrimitivePsiMixing

private lemma probDist_measure_eq_pi {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {π : S → ℝ} (hπ_prob : IsProbDist π) (y : S) :
    hπ_prob.toPMF.toMeasure.real {y} = π y := by
  rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
    hπ_prob.toReal_toPMF_apply]

private lemma probDist_invariant_toKernel {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {T : Matrix S S ℝ}
    (hP : IsStochasticMatrix T) {π : S → ℝ} (hπ_prob : IsProbDist π)
    (hπ_stat : IsStationaryMeasure T π) :
    (Matrix.rowStochastic.toKernel hP.toRowStochastic).Invariant hπ_prob.toPMF.toMeasure := by
  rw [Matrix.rowStochastic.invariant_toKernel_toMeasure_iff_vecMul]
  ext y
  simp only [Matrix.vecMul, dotProduct, IsProbDist.toPMF_apply,
    IsStochasticMatrix.coe_toRowStochastic_apply hP, NNReal.coe_sum, NNReal.coe_mul]
  have hof (x : S) : (((ENNReal.ofReal (π x)).toNNReal : ℝ≥0) : ℝ) = π x := by
    rw [← ENNReal.coe_toReal, ENNReal.coe_toNNReal ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (hπ_prob.nonneg x)]
  simp_rw [hof]
  exact congrFun hπ_stat y

private lemma kernel_pow_apply_singleton_real {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {T : Matrix S S ℝ}
    (hP : IsStochasticMatrix T) (n : ℕ) (x y : S) :
    (((Matrix.rowStochastic.toKernel hP.toRowStochastic) ^ n) x).real {y} = (T ^ n) x y := by
  rw [Measure.real, ← Matrix.rowStochastic.toKernel_pow,
    Matrix.rowStochastic.toKernel_apply_singleton, SubmonoidClass.coe_pow, ENNReal.coe_toReal,
    IsStochasticMatrix.coe_toRowStochastic_pow_apply hP]

/-- Any primitive row-stochastic matrix has a unique stationary probability distribution, and
every stationary probability distribution is strictly positive everywhere. -/
theorem exists_stationary_pos_of_isPrimitive {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {T : Matrix S S ℝ} (hP : IsStochasticMatrix T) (hPrim : T.IsPrimitive) :
    (∃! π : S → ℝ, IsProbDist π ∧ IsStationaryMeasure T π) ∧
      ∀ {π : S → ℝ}, IsProbDist π → IsStationaryMeasure T π → ∀ y : S, 0 < π y := by
  have hIrr : T.IsIrreducible := hPrim.isIrreducible
  have hUni : T.IsUnichain := hIrr.isUnichain hP
  refine ⟨(Matrix.isUnichain_iff_existsUnique_stationary hP).mp hUni, fun {π} hp hs y ↦ ?_⟩
  rw [hUni.eq_stationary hp hs, hUni.stationary_pos_iff_mem_uniqueClosedClass,
    hIrr.uniqueClosedClass_eq_univ hUni]
  trivial

/-- Quantitative geometric ψ-mixing for a finite primitive stochastic matrix: there exist
`C₀ ≥ 0` and `ρ ∈ (0, 1)` such that `|(T ^ n) x y / π y - 1| ≤ C₀ * ρ ^ n` for all `n, x, y`. -/
theorem isPrimitive_exists_psiMixing {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {T : Matrix S S ℝ} (hP : IsStochasticMatrix T) (hPrim : T.IsPrimitive)
    {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure T π) :
    ∃ C₀ ≥ 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ (n : ℕ) (x y : S),
      |(T ^ n) x y / π y - 1| ≤ C₀ * ρ ^ n := by
  classical
  let _ : MeasurableSpace S := ⊤
  have _ : DiscreteMeasurableSpace S := ⟨fun _ ↦ trivial⟩
  have hπ_pos : ∀ y : S, 0 < π y :=
    (exists_stationary_pos_of_isPrimitive hP hPrim).2 hπ_prob hπ_stat
  obtain ⟨K, hK_pos, hTK_pos⟩ := hPrim.exists_pos_pow
  let κ := Matrix.rowStochastic.toKernel hP.toRowStochastic
  let πM := hπ_prob.toPMF.toMeasure
  have hinv : κ.Invariant πM := probDist_invariant_toKernel hP hπ_prob hπ_stat
  let ε : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun p : S × S ↦ (T ^ K) p.1 p.2 / π p.2)
  have hε_pos : 0 < ε := by
    rw [Finset.lt_inf'_iff]
    intro p _
    exact div_pos (hTK_pos p.1 p.2) (hπ_pos p.2)
  have hε_le : ∀ x y : S, ε * π y ≤ (T ^ K) x y := fun x y ↦ by
    have hle : ε ≤ (T ^ K) x y / π y := Finset.inf'_le _ (Finset.mem_univ (x, y))
    exact (le_div_iff₀ (hπ_pos y)).mp hle
  have hDoeb : IsDoeblinMinorized (κ ^ K) ε πM := by
    rw [isDoeblinMinorized_iff]
    refine ⟨hε_pos.le, inferInstance, fun x B _ ↦ ?_⟩
    have hBfin : (B : Set S) = (Finset.univ.filter (· ∈ B) : Finset S) := by ext z; simp
    have h_eq_sum (μ : Measure S) : μ B = ∑ y ∈ Finset.univ.filter (· ∈ B), μ {y} := by
      conv_lhs => rw [hBfin, ← MeasureTheory.sum_measure_singleton]
    rw [h_eq_sum πM, h_eq_sum ((κ ^ K) x), Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    have h1 : πM {y} = ENNReal.ofReal (π y) := by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y), hπ_prob.toPMF_apply]
    have h2 : ((κ ^ K) x) {y} = ENNReal.ofReal ((T ^ K) x y) := by
      rw [← Matrix.rowStochastic.toKernel_pow, Matrix.rowStochastic.toKernel_apply_singleton,
        SubmonoidClass.coe_pow, ← IsStochasticMatrix.coe_toRowStochastic_pow_apply hP K x y,
        ENNReal.ofReal_coe_nnreal]
    rw [h1, h2, ← ENNReal.ofReal_mul hε_pos.le]
    exact ENNReal.ofReal_le_ofReal (hε_le x y)
  obtain ⟨β₀, hβ₀, β₁, hβ₁, htv⟩ :=
    hDoeb.exists_exp_tvDist_pow_apply_invariant_le hK_pos hε_pos hinv
  let mπ : ℝ := Finset.univ.inf' Finset.univ_nonempty π
  have hmπ_pos : 0 < mπ := by
    rw [Finset.lt_inf'_iff]
    intro y _
    exact hπ_pos y
  let ρ : ℝ := Real.exp (-β₁)
  have hρ_pos : 0 < ρ := Real.exp_pos _
  have hρ_lt : ρ < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hβ₁)
  refine ⟨β₀ / mπ, div_nonneg hβ₀.le hmπ_pos.le, ρ, ⟨hρ_pos, hρ_lt⟩, fun n x y ↦ ?_⟩
  have htv_n : |((κ ^ n) x).real {y} - πM.real {y}| ≤ β₀ * ρ ^ n := by
    refine (abs_measureReal_sub_le_tvDist (measurableSet_singleton y)).trans ?_
    refine (htv n x).trans_eq ?_
    congr 1
    rw [← Real.rpow_natCast ρ n, Real.exp_mul]
  rw [kernel_pow_apply_singleton_real hP n x y, probDist_measure_eq_pi hπ_prob y] at htv_n
  have hdiv_eq : |(T ^ n) x y / π y - 1| = |(T ^ n) x y - π y| / π y := by
    rw [show (T ^ n) x y / π y - 1 = ((T ^ n) x y - π y) / π y by
      field_simp [(hπ_pos y).ne'], abs_div, abs_of_pos (hπ_pos y)]
  rw [hdiv_eq]
  have hmπ_le : mπ ≤ π y := Finset.inf'_le _ (Finset.mem_univ y)
  calc |(T ^ n) x y - π y| / π y
      ≤ (β₀ * ρ ^ n) / π y := div_le_div_of_nonneg_right htv_n (hπ_pos y).le
    _ ≤ (β₀ * ρ ^ n) / mπ := div_le_div_of_nonneg_left (mul_nonneg hβ₀.le (pow_nonneg hρ_pos.le n))
        hmπ_pos hmπ_le
    _ = (β₀ / mπ) * ρ ^ n := by ring

end PrimitivePsiMixing

/-! ### 2. Bi-Infinite Stationary Markov Law and Sorted-Cylinder Factorization -/

section StationaryZLaw

/-- Shifting a stationary `markovChainLaw` by any `s : ℕ` preserves its law. -/
theorem markovChainLaw_shift_invariant {S : Type*} [MeasurableSpace S]
    (πM : Measure S) [IsFiniteMeasure πM] (κ : Kernel S S) [IsMarkovKernel κ]
    (hinv : κ.Invariant πM) (s : ℕ) :
    (markovChainLaw πM κ).map (fun ω (n : ℕ) ↦ ω (n + s)) = markovChainLaw πM κ := by
  have hshift : (fun (ω : ℕ → S) (n : ℕ) ↦ ω (n + s)) = (TauCeti.Probability.shift S)^[s] := by
    funext ω n
    exact (TauCeti.Probability.shift_iterate_apply s n ω).symm
  rw [hshift, Measure.markovChainLaw_map_shift_iterate πM κ s, hinv.pow_comp s]

private noncomputable def markovFinFamily {S : Type*} [MeasurableSpace S]
    (πM : Measure S) (κ : Kernel S S) [IsMarkovKernel κ]
    (I : Finset ℤ) : Measure (∀ _ : I, S) := by
  classical
  exact if hI : I.Nonempty then
    (markovChainLaw πM κ).map (fun (ω : ℕ → S) (i : I) ↦ ω (i.1 - I.min' hI).toNat)
  else
    (markovChainLaw πM κ).map (fun _ (i : I) ↦ False.elim (hI ⟨i.1, i.2⟩))

private lemma isProbabilityMeasure_markovFinFamily {S : Type*} [MeasurableSpace S]
    (πM : Measure S) [IsProbabilityMeasure πM] (κ : Kernel S S) [IsMarkovKernel κ]
    (I : Finset ℤ) : IsProbabilityMeasure (markovFinFamily πM κ I) := by
  classical
  rw [markovFinFamily]
  split_ifs <;> infer_instance

private lemma markovFinFamily_shift_eq {S : Type*} [MeasurableSpace S]
    (πM : Measure S) [IsFiniteMeasure πM] (κ : Kernel S S) [IsMarkovKernel κ]
    (hinv : κ.Invariant πM) (I : Finset ℤ) (t₀ : ℤ) (ht₀ : ∀ i ∈ I, t₀ ≤ i) :
    markovFinFamily πM κ I =
      (markovChainLaw πM κ).map (fun (ω : ℕ → S) (i : I) ↦ ω (i.1 - t₀).toNat) := by
  classical
  rw [markovFinFamily]
  split_ifs with hI
  · have hm : t₀ ≤ I.min' hI := ht₀ _ (I.min'_mem hI)
    let s : ℕ := (I.min' hI - t₀).toNat
    have hcomp : (fun (ω : ℕ → S) (i : I) ↦ ω (i.1 - t₀).toNat) =
        (fun (ω : ℕ → S) (i : I) ↦ ω (i.1 - I.min' hI).toNat) ∘
          (fun (ω : ℕ → S) (n : ℕ) ↦ ω (n + s)) := by
      funext ω i
      have hi1 : I.min' hI ≤ i.1 := I.min'_le i.1 i.2
      have hi2 : t₀ ≤ i.1 := ht₀ i.1 i.2
      dsimp only [Function.comp_apply]
      congr 1
      omega
    have hm1 : Measurable (fun (ω : ℕ → S) (i : I) ↦ ω (i.1 - I.min' hI).toNat) :=
      Measurable.of_eval fun _ ↦ measurable_pi_apply _
    have hm2 : Measurable (fun (ω : ℕ → S) (n : ℕ) ↦ ω (n + s)) :=
      Measurable.of_eval fun _ ↦ measurable_pi_apply _
    rw [hcomp, ← Measure.map_map hm1 hm2, markovChainLaw_shift_invariant πM κ hinv s]
  · refine congrArg (fun f ↦ (markovChainLaw πM κ).map f) ?_
    funext _ i
    exact False.elim (hI ⟨i.1, i.2⟩)

private lemma isProjectiveMeasureFamily_markovFinFamily {S : Type*} [MeasurableSpace S]
    (πM : Measure S) [IsFiniteMeasure πM] (κ : Kernel S S) [IsMarkovKernel κ]
    (hinv : κ.Invariant πM) :
    IsProjectiveMeasureFamily (α := fun _ : ℤ ↦ S) (markovFinFamily πM κ) := by
  intro I J hJI
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · classical
    rw [markovFinFamily]
    simp only [Finset.not_nonempty_empty, ↓reduceDIte]
    have hm2 : Measurable (Finset.restrict₂ (π := fun _ : ℤ ↦ S) hJI) :=
      Finset.measurable_restrict₂ hJI
    rcases I.eq_empty_or_nonempty with rfl | hI
    · rw [markovFinFamily_shift_eq πM κ hinv ∅ 0 (fun _ hx ↦ by simp at hx)]
      rw [Measure.map_map hm2
        (Measurable.of_eval fun i ↦ False.elim (Finset.notMem_empty i.1 i.2))]
      refine congrArg (fun f ↦ (markovChainLaw πM κ).map f) ?_
      funext _ j
      exact False.elim (Finset.notMem_empty j.1 j.2)
    · rw [markovFinFamily_shift_eq πM κ hinv I (I.min' hI) (fun _ hx ↦ I.min'_le _ hx)]
      rw [Measure.map_map hm2 (Measurable.of_eval fun _ ↦ measurable_pi_apply _)]
      refine congrArg (fun f ↦ (markovChainLaw πM κ).map f) ?_
      funext _ j
      exact False.elim (Finset.notMem_empty j.1 j.2)
  · have hI : I.Nonempty := hJ.mono hJI
    let t₀ : ℤ := I.min' hI
    have htI : ∀ i ∈ I, t₀ ≤ i := fun _ hi ↦ I.min'_le _ hi
    have htJ : ∀ j ∈ J, t₀ ≤ j := fun j hj ↦ htI j (hJI hj)
    have hm2 : Measurable (Finset.restrict₂ (π := fun _ : ℤ ↦ S) hJI) :=
      Finset.measurable_restrict₂ hJI
    have hm1 : Measurable (fun (ω : ℕ → S) (i : I) ↦ ω (i.1 - t₀).toNat) :=
      Measurable.of_eval fun _ ↦ measurable_pi_apply _
    rw [markovFinFamily_shift_eq πM κ hinv J t₀ htJ,
      markovFinFamily_shift_eq πM κ hinv I t₀ htI,
      Measure.map_map hm2 hm1]
    rfl

/-- Canonical bi-infinite stationary Markov law on `ℤ → S` constructed via Kolmogorov's projective
extension of the shifted finite-dimensional laws of `markovChainLaw`. -/
noncomputable def stationaryZMarkovLaw {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (T : Matrix S S ℝ) (hP : IsStochasticMatrix T)
    (π : S → ℝ) (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure T π) :
    Measure (ℤ → S) :=
  let _ : DiscreteMeasurableSpace S := MeasurableSingletonClass.toDiscreteMeasurableSpace
  let κ := Matrix.rowStochastic.toKernel hP.toRowStochastic
  let πM := hπ_prob.toPMF.toMeasure
  have _ : ∀ J : Finset ℤ, IsProbabilityMeasure (markovFinFamily πM κ J) :=
    isProbabilityMeasure_markovFinFamily πM κ
  MeasureTheory.projectiveLimitExtension (α := fun _ : ℤ ↦ S) (markovFinFamily πM κ)
    (isProjectiveMeasureFamily_markovFinFamily πM κ
      (probDist_invariant_toKernel hP hπ_prob hπ_stat))

/-- `stationaryZMarkovLaw` is a probability measure on `ℤ → S`. -/
instance isProbabilityMeasure_stationaryZMarkovLaw {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (T : Matrix S S ℝ) (hP : IsStochasticMatrix T)
    (π : S → ℝ) (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure T π) :
    IsProbabilityMeasure (stationaryZMarkovLaw T hP π hπ_prob hπ_stat) := by
  let _ : DiscreteMeasurableSpace S := MeasurableSingletonClass.toDiscreteMeasurableSpace
  let κ := Matrix.rowStochastic.toKernel hP.toRowStochastic
  let πM := hπ_prob.toPMF.toMeasure
  have _ : ∀ J : Finset ℤ, IsProbabilityMeasure (markovFinFamily πM κ J) :=
    isProbabilityMeasure_markovFinFamily πM κ
  dsimp [stationaryZMarkovLaw]
  infer_instance

/-- Every forward half-line `n ↦ ω (t₀ + n)` (`t₀ : ℤ`) under `stationaryZMarkovLaw` has law
`markovChainLaw hπ_prob.toPMF.toMeasure (Matrix.rowStochastic.toKernel hP.toRowStochastic)`. -/
theorem hasLaw_stationaryZMarkovLaw_shift {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (T : Matrix S S ℝ) (hP : IsStochasticMatrix T)
    (π : S → ℝ) (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure T π) (t₀ : ℤ) :
    HasLaw (fun (ω : ℤ → S) (n : ℕ) ↦ ω (t₀ + n))
      (markovChainLaw hπ_prob.toPMF.toMeasure (Matrix.rowStochastic.toKernel hP.toRowStochastic))
      (stationaryZMarkovLaw T hP π hπ_prob hπ_stat) := by
  let _ : DiscreteMeasurableSpace S := MeasurableSingletonClass.toDiscreteMeasurableSpace
  let κ := Matrix.rowStochastic.toKernel hP.toRowStochastic
  let πM := hπ_prob.toPMF.toMeasure
  have _ : ∀ J : Finset ℤ, IsProbabilityMeasure (markovFinFamily πM κ J) :=
    isProbabilityMeasure_markovFinFamily πM κ
  have hinv := probDist_invariant_toKernel hP hπ_prob hπ_stat
  have hm_shift : Measurable (fun (ω : ℤ → S) (n : ℕ) ↦ ω (t₀ + (n : ℤ))) :=
    Measurable.of_eval fun n ↦ measurable_pi_apply (t₀ + (n : ℤ))
  refine ⟨hm_shift.aemeasurable, ?_⟩
  refine measure_eq_of_prefixProj_map_eq fun m ↦ ?_
  let J : Finset ℤ := (Finset.range m).image (fun n : ℕ ↦ t₀ + (n : ℤ))
  let g : (∀ _ : J, S) → (Fin m → S) := fun y i ↦ y ⟨t₀ + (i.1 : ℤ), Finset.mem_image.mpr
    ⟨i.1, Finset.mem_range.mpr i.2, rfl⟩⟩
  have hg : Measurable g := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hcomp : (prefixProj S m) ∘ (fun (ω : ℤ → S) (n : ℕ) ↦ ω (t₀ + (n : ℤ))) =
      g ∘ J.restrict := by
    funext ω i; rfl
  rw [Measure.map_map (measurable_prefixProj m) hm_shift, hcomp,
    ← Measure.map_map hg (Finset.measurable_restrict J)]
  have hproj : (stationaryZMarkovLaw T hP π hπ_prob hπ_stat).map J.restrict =
      markovFinFamily πM κ J := by
    dsimp [stationaryZMarkovLaw]
    exact MeasureTheory.map_restrict_projectiveLimit (α := fun _ : ℤ ↦ S)
      (markovFinFamily πM κ) (isProjectiveMeasureFamily_markovFinFamily πM κ hinv) J
  rw [hproj, markovFinFamily_shift_eq πM κ hinv J t₀ (fun j hj ↦ by
      obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hj
      omega),
    Measure.map_map hg (Measurable.of_eval fun _ ↦ measurable_pi_apply _)]
  refine congrArg (fun f ↦ (markovChainLaw πM κ).map f) ?_
  funext ω i
  dsimp [Function.comp_apply, g, prefixProj_apply]
  congr 1
  omega

/-- Chapman–Kolmogorov matrix power sum over intermediate state sequences `Fin (d + 1) → S`:
summing `∏ i : Fin d, T (v i.castSucc) (v i.succ)` over intermediate paths from `x` to `y` equals
`(T ^ d) x y`. -/
theorem sum_prod_matrix_pow_eq {S : Type*} [Fintype S] [DecidableEq S]
    (T : Matrix S S ℝ) :
    ∀ (d : ℕ) (x y : S),
      ∑ v ∈ (Finset.univ : Finset (Fin (d + 1) → S)).filter
        (fun v ↦ v 0 = x ∧ v (Fin.last d) = y),
          ∏ i : Fin d, T (v i.castSucc) (v i.succ) = (T ^ d) x y := by
  intro d
  induction d with
  | zero =>
    intro x y
    rw [pow_zero, Matrix.one_apply]
    have hfilt : (Finset.univ : Finset (Fin 1 → S)).filter (fun v ↦ v 0 = x ∧ v (Fin.last 0) = y) =
        if x = y then {fun _ ↦ x} else ∅ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with hxy
      · subst hxy
        simp only [Finset.mem_singleton]
        constructor
        · rintro ⟨hv0, _⟩; funext i; rw [Fin.fin_one_eq_zero i, hv0]
        · intro hv; subst hv; exact ⟨rfl, rfl⟩
      · simp only [Finset.notMem_empty, iff_false]
        rintro ⟨h0, hl⟩
        exact hxy (h0.symm.trans hl)
    rw [hfilt]
    split_ifs <;> simp
  | succ d ih =>
    intro x y
    rw [pow_succ, Matrix.mul_apply]
    let e : (Fin (d + 2) → S) ≃ (Fin (d + 1) → S) × S :=
      { toFun := fun v ↦ (fun i ↦ v i.castSucc, v (Fin.last (d + 1)))
        invFun := fun p k ↦ if hk : k.1 < d + 1 then p.1 ⟨k.1, hk⟩ else p.2
        left_inv := fun v ↦ by
          funext k
          dsimp only
          by_cases hk : k.1 < d + 1
          · rw [dite_eq_left hk]; rfl
          · have hk_eq : k = Fin.last (d + 1) := by
              ext
              have hk_lt : k.1 < d + 2 := k.isLt
              simp only [Fin.val_last]
              omega
            rw [dite_eq_right hk, hk_eq]
        right_inv := fun ⟨u, z⟩ ↦ Prod.ext
          (funext fun i ↦ by dsimp only; exact dite_eq_left i.isLt)
          (by dsimp only; exact dite_eq_right (Nat.lt_irrefl (d + 1))) }
    have hsum_e : ∑ v ∈ (Finset.univ : Finset (Fin (d + 2) → S)).filter
          (fun v ↦ v 0 = x ∧ v (Fin.last (d + 1)) = y),
          ∏ i : Fin (d + 1), T (v i.castSucc) (v i.succ) =
        ∑ p ∈ (Finset.univ : Finset ((Fin (d + 1) → S) × S)).filter
          (fun p ↦ p.1 0 = x ∧ p.2 = y),
          (∏ i : Fin d, T (p.1 i.castSucc) (p.1 i.succ)) * T (p.1 (Fin.last d)) p.2 := by
      refine Finset.sum_bij (fun v _ ↦ e v) ?_ ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        exact hv
      · intro v₁ _ v₂ _ h; exact e.injective h
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have he0 : e.symm p 0 = p.1 0 := by
          change (if hk : (0 : Fin (d + 2)).1 < d + 1 then p.1 ⟨(0 : Fin (d + 2)).1, hk⟩ else p.2) =
            p.1 0
          simp
        have hel : e.symm p (Fin.last (d + 1)) = p.2 := by
          change (if hk : (Fin.last (d + 1)).1 < d + 1 then
            p.1 ⟨(Fin.last (d + 1)).1, hk⟩ else p.2) = p.2
          exact dite_eq_right (Nat.lt_irrefl (d + 1))
        exact ⟨he0.trans hp.1, hel.trans hp.2⟩
      · intro v _
        rw [Fin.prod_univ_castSucc]
        rfl
    rw [hsum_e]
    have hprod_filt :
        (Finset.univ : Finset ((Fin (d + 1) → S) × S)).filter (fun p ↦ p.1 0 = x ∧ p.2 = y) =
          (Finset.univ.filter (fun u : Fin (d + 1) → S ↦ u 0 = x)) ×ˢ {y} := by
      ext ⟨u, z⟩
      simp [eq_comm]
    rw [hprod_filt, Finset.sum_product_right, Finset.sum_singleton]
    have hpart :
        (∑ u ∈ Finset.univ.filter (fun u : Fin (d + 1) → S ↦ u 0 = x),
            (∏ i : Fin d, T (u i.castSucc) (u i.succ)) * T (u (Fin.last d)) y) =
          ∑ z : S, (∑ u ∈ Finset.univ.filter
              (fun u : Fin (d + 1) → S ↦ u 0 = x ∧ u (Fin.last d) = z),
            ∏ i : Fin d, T (u i.castSucc) (u i.succ)) * T z y := by
      have hbi : (Finset.univ.filter (fun u : Fin (d + 1) → S ↦ u 0 = x)) =
          (Finset.univ : Finset S).biUnion
            (fun z ↦ Finset.univ.filter
              (fun u : Fin (d + 1) → S ↦ u 0 = x ∧ u (Fin.last d) = z)) := by
        ext u; simp [and_comm]
      rw [hbi, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [(Finset.mem_filter.mp hu).2.2]
      · intro z₁ _ z₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        exact hne ((Finset.mem_filter.mp hu1).2.2.symm.trans (Finset.mem_filter.mp hu2).2.2)
    rw [hpart]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [ih x z]

private lemma prod_ennreal_ofReal_eq {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, ENNReal.ofReal (f i)) = ENNReal.ofReal (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ← ENNReal.ofReal_mul (hf a (Finset.mem_insert_self a s))]

private lemma prefix_cylinder_prob_real {S Ω : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
    {T : Matrix S S ℝ} (hP : IsStochasticMatrix T) {π : S → ℝ} (hπ_prob : IsProbDist π)
    {P : Measure Ω} {C : ℤ → Ω → S} (hC : ∀ t, Measurable (C t))
    (hLaw : ∀ t₀ : ℤ, HasLaw (fun ω (n : ℕ) ↦ C (t₀ + n) ω)
      (markovChainLaw hπ_prob.toPMF.toMeasure (Matrix.rowStochastic.toKernel hP.toRowStochastic)) P)
    (t₀ : ℤ) (N : ℕ) (A : Finset (Fin (N + 1) → S)) :
    P.real {ω | (fun k : Fin (N + 1) ↦ C (t₀ + k.1) ω) ∈ (A : Set (Fin (N + 1) → S))} =
      ∑ w ∈ A, π (w 0) * ∏ i : Fin N, T (w i.castSucc) (w i.succ) := by
  let _ : DiscreteMeasurableSpace S := MeasurableSingletonClass.toDiscreteMeasurableSpace
  let κ := Matrix.rowStochastic.toKernel hP.toRowStochastic
  let πM := hπ_prob.toPMF.toMeasure
  let f : Ω → (Fin (N + 1) → S) := fun ω k ↦ C (t₀ + (k.1 : ℤ)) ω
  have hf_meas : Measurable f := Measurable.of_eval fun k ↦ hC (t₀ + (k.1 : ℤ))
  have hA_meas : MeasurableSet (A : Set (Fin (N + 1) → S)) := MeasurableSet.of_discrete
  have hmap : P.map f = (markovChainLaw πM κ).map (fun x (i : Fin (N + 1)) ↦ x i.1) := by
    have hm1 : Measurable (fun (x : ℕ → S) (i : Fin (N + 1)) ↦ x i.1) :=
      Measurable.of_eval fun _ ↦ measurable_pi_apply _
    have hm2 : Measurable (fun ω (n : ℕ) ↦ C (t₀ + (n : ℤ)) ω) :=
      Measurable.of_eval fun n ↦ hC (t₀ + (n : ℤ))
    have hcomp : f = (fun (x : ℕ → S) (i : Fin (N + 1)) ↦ x i.1) ∘
        (fun ω (n : ℕ) ↦ C (t₀ + (n : ℤ)) ω) := rfl
    rw [hcomp, ← Measure.map_map hm1 hm2, (hLaw t₀).map_eq]
  have hf_pre : {ω | f ω ∈ (A : Set (Fin (N + 1) → S))} =
      f ⁻¹' (A : Set (Fin (N + 1) → S)) := rfl
  rw [hf_pre, Measure.real, ← Measure.map_apply hf_meas hA_meas, hmap]
  conv_lhs => rw [← MeasureTheory.sum_measure_singleton]
  rw [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [markovChainLaw_map_prefix_apply_singleton πM κ N w]
  have h0 : πM {w 0} = ENNReal.ofReal (π (w 0)) := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hπ_prob.toPMF_apply]
  have hstep : (∏ i : Fin N, κ (w i.castSucc) {w i.succ}) =
      ENNReal.ofReal (∏ i : Fin N, T (w i.castSucc) (w i.succ)) := by
    have hterm : ∀ i : Fin N, κ (w i.castSucc) {w i.succ} =
        ENNReal.ofReal (T (w i.castSucc) (w i.succ)) := fun i ↦ by
      rw [Matrix.rowStochastic.toKernel_apply_singleton,
        ← IsStochasticMatrix.coe_toRowStochastic_apply hP, ENNReal.ofReal_coe_nnreal]
    simp_rw [hterm]
    exact prod_ennreal_ofReal_eq Finset.univ (fun i _ ↦ hP.nonneg _ _)
  rw [h0, hstep, ← ENNReal.ofReal_mul (hπ_prob.nonneg _),
    ENNReal.toReal_ofReal (mul_nonneg (hπ_prob.nonneg _)
      (Finset.prod_nonneg fun i _ ↦ hP.nonneg _ _))]

private lemma le_getLast_of_sortedLT {l : List ℤ} (h : l.SortedLT) (hne : l ≠ []) :
    ∀ t ∈ l, t ≤ l.getLast hne := by
  intro t ht
  induction l with
  | nil => exact False.elim (hne rfl)
  | cons a l' ih =>
    cases l' with
    | nil =>
      simp only [List.mem_singleton] at ht
      subst ht
      simp
    | cons b l'' =>
      have hne' : b :: l'' ≠ [] := List.cons_ne_nil b l''
      have htail : (b :: l'').SortedLT := (List.sortedLT_cons.mp h).2
      rw [List.getLast_cons hne']
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact ((List.sortedLT_cons.mp h).1 ((b :: l'').getLast hne') (List.getLast_mem hne')).le
      · exact ih htail hne' ht'

private lemma le_of_sortedLT_cons {a : ℤ} {l : List ℤ} (h : (a :: l).SortedLT) :
    ∀ t ∈ a :: l, a ≤ t := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht'
  · exact le_rfl
  · exact ((List.sortedLT_cons.mp h).1 t ht').le

private lemma prob_list_eq_aux {S Ω : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
    {T : Matrix S S ℝ} (hP : IsStochasticMatrix T) {π : S → ℝ} (hπ_prob : IsProbDist π)
    (hπ_stat : IsStationaryMeasure T π) {P : Measure Ω}
    {C : ℤ → Ω → S} (hC : ∀ t, Measurable (C t))
    (hLaw : ∀ t₀ : ℤ, HasLaw (fun ω (n : ℕ) ↦ C (t₀ + n) ω)
      (markovChainLaw hπ_prob.toPMF.toMeasure (Matrix.rowStochastic.toKernel hP.toRowStochastic)) P)
    (c : ℤ → S) :
    ∀ (ts : List ℤ) (t₀ : ℤ), (t₀ :: ts).SortedLT →
      P.real {ω | ∀ t ∈ t₀ :: ts, C t ω = c t} =
        π (c t₀) * ((t₀ :: ts).zipWith (fun a b ↦ (T ^ (b - a).toNat) (c a) (c b)) ts).prod := by
  classical
  intro ts
  induction ts with
  | nil =>
    intro t₀ _
    simp only [List.mem_singleton, forall_eq, List.zipWith_nil_right, List.prod_nil, mul_one]
    have hset : {ω | C t₀ ω = c t₀} =
        {ω | (fun k : Fin 1 ↦ C (t₀ + (k.1 : ℤ)) ω) ∈
          (({fun _ ↦ c t₀} : Finset (Fin 1 → S)) : Set (Fin 1 → S))} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Finset.coe_singleton, Set.mem_singleton_iff]
      constructor
      · intro h; funext k; rw [Fin.fin_one_eq_zero k]; simpa using h
      · intro h; have h0 := congrFun h 0; simpa using h0
    rw [hset, prefix_cylinder_prob_real hP hπ_prob hC hLaw t₀ 0 ({fun _ ↦ c t₀})]
    simp
  | cons t₁ ts ih =>
    intro t₀ hsort
    have hsort_un := List.sortedLT_cons.mp hsort
    have ht₀₁ : t₀ < t₁ := hsort_un.1 t₁ List.mem_cons_self
    have hts_sort : (t₁ :: ts).SortedLT := hsort_un.2
    let d : ℕ := (t₁ - t₀).toNat
    have hd : (d : ℤ) = t₁ - t₀ := by dsimp [d]; omega
    let lastT : ℤ := (t₁ :: ts).getLast (List.cons_ne_nil t₁ ts)
    have hle_last : ∀ t ∈ t₁ :: ts, t ≤ lastT :=
      le_getLast_of_sortedLT hts_sort (List.cons_ne_nil t₁ ts)
    have hge_t₁ : ∀ t ∈ t₁ :: ts, t₁ ≤ t := le_of_sortedLT_cons hts_sort
    have ht₁_le_last : t₁ ≤ lastT := hle_last t₁ List.mem_cons_self
    let N : ℕ := (lastT - t₀).toNat
    let M : ℕ := (lastT - t₁).toNat
    have hdM : d + M = N := by dsimp [d, M, N]; omega
    have hidx_mem (t : ℤ) (ht : t ∈ t₀ :: t₁ :: ts) : (t - t₀).toNat < N + 1 := by
      have ht_ge : t₀ ≤ t := le_of_sortedLT_cons hsort t ht
      have ht_le : t ≤ lastT := by
        rcases List.mem_cons.mp ht with rfl | ht'
        · omega
        · exact hle_last t ht'
      dsimp [N]; omega
    have hidx_mem₁ (t : ℤ) (ht : t ∈ t₁ :: ts) : (t - t₁).toNat < M + 1 := by
      have := hge_t₁ t ht
      have := hle_last t ht
      dsimp [M]; omega
    let A : Finset (Fin (N + 1) → S) :=
      Finset.univ.filter fun w ↦ ∀ (t : ℤ) (ht : t ∈ t₀ :: t₁ :: ts),
        w ⟨(t - t₀).toNat, hidx_mem t ht⟩ = c t
    let B : Finset (Fin (M + 1) → S) :=
      Finset.univ.filter fun u ↦ ∀ (t : ℤ) (ht : t ∈ t₁ :: ts),
        u ⟨(t - t₁).toNat, hidx_mem₁ t ht⟩ = c t
    have hsetA : {ω | ∀ t ∈ t₀ :: t₁ :: ts, C t ω = c t} =
        {ω | (fun k : Fin (N + 1) ↦ C (t₀ + (k.1 : ℤ)) ω) ∈ (A : Set (Fin (N + 1) → S))} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, A, Finset.mem_filter, Finset.mem_univ,
        true_and]
      refine forall₂_congr fun t ht ↦ ?_
      have ht_ge : t₀ ≤ t := le_of_sortedLT_cons hsort t ht
      rw [show t₀ + ↑(t - t₀).toNat = t by omega]
    have hsetB : {ω | ∀ t ∈ t₁ :: ts, C t ω = c t} =
        {ω | (fun k : Fin (M + 1) ↦ C (t₁ + (k.1 : ℤ)) ω) ∈ (B : Set (Fin (M + 1) → S))} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, B, Finset.mem_filter, Finset.mem_univ,
        true_and]
      refine forall₂_congr fun t ht ↦ ?_
      have ht_ge : t₁ ≤ t := hge_t₁ t ht
      rw [show t₁ + ↑(t - t₁).toNat = t by omega]
    rw [hsetA, prefix_cylinder_prob_real hP hπ_prob hC hLaw t₀ N A]
    let splitW (w : Fin (N + 1) → S) : (Fin (d + 1) → S) × (Fin (M + 1) → S) :=
      (fun i ↦ w ⟨i.1, by omega⟩, fun j ↦ w ⟨d + j.1, by omega⟩)
    let joinUV (u : Fin (d + 1) → S) (v : Fin (M + 1) → S) (k : Fin (N + 1)) : S :=
      if hk : k.1 ≤ d then u ⟨k.1, by omega⟩ else v ⟨k.1 - d, by omega⟩
    let U₀ : Finset (Fin (d + 1) → S) :=
      Finset.univ.filter fun u ↦ u 0 = c t₀ ∧ u (Fin.last d) = c t₁
    have hbij :
        (∑ w ∈ A, π (w 0) * ∏ i : Fin N, T (w i.castSucc) (w i.succ)) =
          ∑ p ∈ U₀ ×ˢ B,
            π (p.1 0) * ((∏ i : Fin d, T (p.1 i.castSucc) (p.1 i.succ)) *
              ∏ j : Fin M, T (p.2 j.castSucc) (p.2 j.succ)) := by
      refine Finset.sum_bij (fun w _ ↦ splitW w) ?_ ?_ ?_ ?_
      · intro w hw
        dsimp only [A, B, U₀] at hw ⊢
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
        rw [Finset.mem_filter] at hw
        have hw0 : w 0 = c t₀ := by simpa using hw.2 t₀ List.mem_cons_self
        have hw1 : w ⟨d, by omega⟩ = c t₁ := by
          simpa [d] using hw.2 t₁ (List.mem_cons_of_mem t₀ List.mem_cons_self)
        refine ⟨⟨Finset.mem_univ _, hw0, hw1⟩, Finset.mem_univ _, fun t ht ↦ ?_⟩
        have hsub : d + (t - t₁).toNat = (t - t₀).toNat := by
          have := hge_t₁ t ht; omega
        have hwt := hw.2 t (List.mem_cons_of_mem t₀ ht)
        simpa [splitW, hsub] using hwt
      · intro w₁ _ w₂ _ h
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        funext k
        by_cases hk : k.1 ≤ d
        · exact congrFun h1 ⟨k.1, by omega⟩
        · have hk' := congrFun h2 ⟨k.1 - d, by omega⟩
          simpa [splitW, Nat.add_sub_cancel' (le_of_not_ge hk)] using hk'
      · intro ⟨u, v⟩ hp
        dsimp only [B, U₀] at hp
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
        rcases hp with ⟨⟨_, hu0, hu1⟩, ⟨_, hvB⟩⟩
        dsimp only at hu0 hu1 hvB
        have huv : u (Fin.last d) = v 0 := by
          have hv0 : v 0 = c t₁ := by simpa using hvB t₁ List.mem_cons_self
          exact hu1.trans hv0.symm
        refine ⟨joinUV u v, ?_, ?_⟩
        · dsimp only [A]
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, fun t ht ↦ ?_⟩
          rcases List.mem_cons.mp ht with ht0 | ht'
          · have hidx0 : (⟨(t - t₀).toNat, hidx_mem t ht⟩ : Fin (N + 1)) = 0 := by
              ext; simp [ht0]
            rw [hidx0, ht0]
            simp [joinUV, hu0]
          · by_cases ht1 : t = t₁
            · have hidxd : (⟨(t - t₀).toNat, hidx_mem t ht⟩ : Fin (N + 1)) = ⟨d, by omega⟩ := by
                ext; simp [ht1, d]
              rw [hidxd, (congrArg c ht1 : c t = c t₁)]
              dsimp only [joinUV]
              rw [dite_eq_left le_rfl]
              simpa [Fin.last] using hu1
            · have ht_gt : t₁ < t := by
                rcases List.mem_cons.mp ht' with h_eq | ht''
                · exact False.elim (ht1 h_eq)
                · exact (List.sortedLT_cons.mp hts_sort).1 t ht''
              have hnot : ¬ (t - t₀).toNat ≤ d := by omega
              have hsub : (t - t₀).toNat - d = (t - t₁).toNat := by omega
              dsimp [joinUV]
              rw [dite_eq_right hnot]
              simpa [hsub] using hvB t ht'
        · ext1
          · funext i
            dsimp only [splitW, joinUV]
            exact dite_eq_left (Nat.le_of_lt_succ i.2)
          · funext j
            dsimp only [splitW, joinUV]
            rcases j with ⟨j, hj⟩
            cases j with
            | zero =>
              have hle_d : d + (⟨0, hj⟩ : Fin (M + 1)).1 ≤ d := by dsimp only; omega
              rw [dite_eq_left hle_d]
              simpa [Fin.last] using huv
            | succ j' =>
              have hnot_d : ¬ d + (⟨j' + 1, hj⟩ : Fin (M + 1)).1 ≤ d := by dsimp only; omega
              rw [dite_eq_right hnot_d]
              congr 1; ext; dsimp only; omega
      · intro w _
        congr 1
        have hcast := Fin.prod_univ_add (a := d) (b := M)
          (fun k ↦ T (w (Fin.cast hdM k).castSucc) (w (Fin.cast hdM k).succ))
        have hL : (∏ i : Fin N, T (w i.castSucc) (w i.succ)) =
            ∏ k : Fin (d + M), T (w (Fin.cast hdM k).castSucc) (w (Fin.cast hdM k).succ) :=
          (Equiv.prod_comp (Fin.castOrderIso hdM).toEquiv
            (fun i : Fin N ↦ T (w i.castSucc) (w i.succ))).symm
        rw [hL, hcast]
        congr 1
    rw [hbij, Finset.sum_product]
    have hfactor :
        (∑ u ∈ U₀, ∑ v ∈ B, π (u 0) * ((∏ i : Fin d, T (u i.castSucc) (u i.succ)) *
            ∏ j : Fin M, T (v j.castSucc) (v j.succ))) =
          π (c t₀) * (∑ u ∈ U₀, ∏ i : Fin d, T (u i.castSucc) (u i.succ)) *
            (∑ v ∈ B, ∏ j : Fin M, T (v j.castSucc) (v j.succ)) := by
      have hU_mul : ∀ u ∈ U₀, (∑ v ∈ B, π (u 0) * ((∏ i : Fin d, T (u i.castSucc) (u i.succ)) *
          ∏ j : Fin M, T (v j.castSucc) (v j.succ))) =
          π (c t₀) * (∏ i : Fin d, T (u i.castSucc) (u i.succ)) *
            (∑ v ∈ B, ∏ j : Fin M, T (v j.castSucc) (v j.succ)) := fun u hu ↦ by
        dsimp only [U₀] at hu
        rw [(Finset.mem_filter.mp hu).2.1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ by ring
      rw [Finset.sum_congr rfl hU_mul, ← Finset.sum_mul]
      congr 1
      rw [← Finset.mul_sum]
    rw [hfactor, sum_prod_matrix_pow_eq T d (c t₀) (c t₁)]
    have hIH := ih t₁ hts_sort
    rw [hsetB, prefix_cylinder_prob_real hP hπ_prob hC hLaw t₁ M B] at hIH
    have hB_factor : (∑ v ∈ B, π (v 0) * ∏ j : Fin M, T (v j.castSucc) (v j.succ)) =
        π (c t₁) * ∑ v ∈ B, ∏ j : Fin M, T (v j.castSucc) (v j.succ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      dsimp only [B] at hv
      have hv0 : v 0 = c t₁ := by simpa using (Finset.mem_filter.mp hv).2 t₁ List.mem_cons_self
      rw [hv0]
    rw [hB_factor] at hIH
    have hzip : ((t₀ :: t₁ :: ts).zipWith (fun a b ↦ (T ^ (b - a).toNat) (c a) (c b))
        (t₁ :: ts)).prod = (T ^ d) (c t₀) (c t₁) *
          ((t₁ :: ts).zipWith (fun a b ↦ (T ^ (b - a).toNat) (c a) (c b)) ts).prod := rfl
    rw [hzip]
    by_cases hπ₁ : π (c t₁) = 0
    · have hstat_d : ∑ x : S, π x * (T ^ d) x (c t₁) = π (c t₁) :=
        congrFun (hπ_stat.pow d) (c t₁)
      have hterm_le : π (c t₀) * (T ^ d) (c t₀) (c t₁) ≤ ∑ x : S, π x * (T ^ d) x (c t₁) :=
        Finset.single_le_sum (f := fun x ↦ π x * (T ^ d) x (c t₁))
          (fun x _ ↦ mul_nonneg (hπ_prob.nonneg x) ((hP.pow d).nonneg x (c t₁)))
          (Finset.mem_univ (c t₀))
      have hnn : 0 ≤ π (c t₀) * (T ^ d) (c t₀) (c t₁) :=
        mul_nonneg (hπ_prob.nonneg _) ((hP.pow d).nonneg _ _)
      have hzero : π (c t₀) * (T ^ d) (c t₀) (c t₁) = 0 := by linarith
      rw [hzero, zero_mul, ← mul_assoc, hzero, zero_mul]
    · have hB_sum : ∑ v ∈ B, ∏ j : Fin M, T (v j.castSucc) (v j.succ) =
          ((t₁ :: ts).zipWith (fun a b ↦ (T ^ (b - a).toNat) (c a) (c b)) ts).prod :=
        mul_left_cancel₀ hπ₁ hIH
      rw [hB_sum]
      ring

/-- Exact product formula for the probability of a finite assignment along any nonempty strictly
increasing list of integer times under a stationary Markov chain. -/
theorem prob_list_eq {S Ω : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
    {T : Matrix S S ℝ} (hP : IsStochasticMatrix T) {π : S → ℝ} (hπ_prob : IsProbDist π)
    (hπ_stat : IsStationaryMeasure T π) {P : Measure Ω}
    {C : ℤ → Ω → S} (hC : ∀ t, Measurable (C t))
    (hLaw : ∀ t₀ : ℤ, HasLaw (fun ω (n : ℕ) ↦ C (t₀ + n) ω)
      (markovChainLaw hπ_prob.toPMF.toMeasure (Matrix.rowStochastic.toKernel hP.toRowStochastic)) P)
    (c : ℤ → S) {t₀ : ℤ} {ts : List ℤ} (hsort : (t₀ :: ts).SortedLT) :
    P.real {ω | ∀ t ∈ t₀ :: ts, C t ω = c t} =
      π (c t₀) * ((t₀ :: ts).zipWith (fun a b ↦ (T ^ (b - a).toNat) (c a) (c b)) ts).prod :=
  prob_list_eq_aux hP hπ_prob hπ_stat hC hLaw c ts t₀ hsort

/-- Single-time marginal probability `P.real {ω | C t ω = x} = π x`. -/
theorem prob_singleton_eq {S Ω : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
    {T : Matrix S S ℝ} (hP : IsStochasticMatrix T) {π : S → ℝ} (hπ_prob : IsProbDist π)
    (hπ_stat : IsStationaryMeasure T π) {P : Measure Ω}
    {C : ℤ → Ω → S} (hC : ∀ t, Measurable (C t))
    (hLaw : ∀ t₀ : ℤ, HasLaw (fun ω (n : ℕ) ↦ C (t₀ + n) ω)
      (markovChainLaw hπ_prob.toPMF.toMeasure (Matrix.rowStochastic.toKernel hP.toRowStochastic)) P)
    (t : ℤ) (x : S) :
    P.real {ω | C t ω = x} = π x := by
  have h := prob_list_eq hP hπ_prob hπ_stat hC hLaw (fun _ ↦ x) (t₀ := t) (ts := [])
    (List.sortedLT_iff_pairwise.mpr (List.pairwise_singleton _ t))
  simpa using h

/-- Two-time joint probability `P.real {ω | C a ω = x ∧ C b ω = y}` for `a < b`. -/
theorem sorted_pair_prob_eq_two {S Ω : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
    {T : Matrix S S ℝ} (hP : IsStochasticMatrix T) {π : S → ℝ} (hπ_prob : IsProbDist π)
    (hπ_stat : IsStationaryMeasure T π) {P : Measure Ω}
    {C : ℤ → Ω → S} (hC : ∀ t, Measurable (C t))
    (hLaw : ∀ t₀ : ℤ, HasLaw (fun ω (n : ℕ) ↦ C (t₀ + n) ω)
      (markovChainLaw hπ_prob.toPMF.toMeasure (Matrix.rowStochastic.toKernel hP.toRowStochastic)) P)
    {a b : ℤ} (hab : a < b) (x y : S) :
    P.real {ω | C a ω = x ∧ C b ω = y} = π x * (T ^ (b - a).toNat) x y := by
  let c : ℤ → S := fun t ↦ if t = a then x else y
  have hca : c a = x := by simp [c]
  have hcb : c b = y := by simp [c, hab.ne']
  have hset : {ω | C a ω = x ∧ C b ω = y} = {ω | ∀ t ∈ [a, b], C t ω = c t} := by
    ext ω; simp [hca, hcb]
  have hsort : ([a, b] : List ℤ).SortedLT :=
    List.sortedLT_cons.mpr ⟨by simp [hab],
      List.sortedLT_iff_pairwise.mpr (List.pairwise_singleton _ b)⟩
  rw [hset, prob_list_eq hP hπ_prob hπ_stat hC hLaw c hsort]
  simp [hca, hcb]

end StationaryZLaw

end Papers.arxiv_2506_19037
