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
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2506_19037.FastMixingMI
public import Papers.arxiv_2506_19037.JointEntropyGap
public import Papers.arxiv_2506_19037.MarkovMixingLaw
public import TauCeti.Probability.Process.MarkovChain

import Papers.arxiv_2506_19037.PlannerObjective
import Papers.arxiv_2506_19037.Schedule
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import TauCeti.Probability.Kernel.Matrix.Basic

/-!
# Genuine Order-2 VLMC Witness and Joint Non-Vacuity for DUS + Fast Mixing

Constructs an explicit order-2 (`L = 2`) stationary, irreducible, aperiodic XOR variable-length
Markov chain over `Bool`, proves genuine order-2 conditional dependence (`P(X_2 = xor X_0 X_1) =
3 / 4` despite uniform marginals and adjacent pairs), and verifies that all hypotheses of
`IsFastMixingVLMC`, `IsOptimalEstimator`, `parallel_bounds_lower`/`upper`,
`dus_round_entropyGap_le`, and `dus_round_surrogate_excess_le` are jointly satisfiable on this
non-degenerate stochastic process.

## Main declarations

- `pairVec`, `stationaryZWordLaw`, `hasLaw_contextWindow_stationaryZWordLaw`,
  `isFastMixingVLMC_stationaryZWordLaw`: concrete bi-infinite word law induced by any
  shift-compatible finite-order transition matrix on `Fin L → V`.
- `xorTransition`, `xorStationary`, `xorVLMCMeasure`: explicit order-2 (`L = 2`) XOR VLMC.
- `xorVLMCMeasure_coord_prob`, `xorVLMCMeasure_pair_prob`, `xorVLMCMeasure_xor_prob`: marginal,
  pairwise, and order-2 XOR dependency probabilities.
- `joint_nonVacuity_dus_fastMixing_xor`: simultaneous inhabitation of DUS schedule partition,
  `IsFastMixingVLMC`, `IsOptimalEstimator`, `parallel_bounds`, and DUS entropy-gap/surrogate bounds.
-/

public section

namespace Papers.arxiv_2506_19037

open MeasureTheory ProbabilityTheory InformationTheory TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal

/-! ### 1. Bi-Infinite Word Law from a Shift-Compatible Context Transition Matrix -/

section StationaryZWord

/-- Two-element vector `(a, b) : Fin 2 → V`. -/
def pairVec {V : Type*} (a b : V) : Fin 2 → V := fun i ↦ if i = 0 then a else b

@[simp] lemma pairVec_zero {V : Type*} (a b : V) : pairVec a b 0 = a := by rfl

@[simp] lemma pairVec_one {V : Type*} (a b : V) : pairVec a b 1 = b := by rfl

/-- Rewrites a sum over `Fin 2 → V` as a double sum over `pairVec a b`. -/
lemma sum_finTwoArrow {α V : Type*} [AddCommMonoid α] [Fintype V] (f : (Fin 2 → V) → α) :
    ∑ c : Fin 2 → V, f c = ∑ a : V, ∑ b : V, f (pairVec a b) := by
  let e : (Fin 2 → V) ≃ V × V :=
    { toFun := fun c ↦ (c 0, c 1)
      invFun := fun p ↦ pairVec p.1 p.2
      left_inv := fun c ↦ by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [← Fintype.sum_prod_type' (fun a b ↦ f (pairVec a b))]
  exact Fintype.sum_equiv e f (fun p ↦ f (pairVec p.1 p.2)) fun c ↦
    congrArg f (by funext i; fin_cases i <;> rfl)

private noncomputable def zProj0 {V : Type*} {L : ℕ} (hL : 1 ≤ L) : (ℤ → Fin L → V) → (ℤ → V) :=
  fun η t ↦ η t ⟨0, hL⟩

private lemma measurable_zProj0 {V : Type*} [MeasurableSpace V] {L : ℕ} (hL : 1 ≤ L) :
    Measurable (zProj0 (V := V) hL) := by
  let idx0 : Fin L := ⟨0, hL⟩
  exact Measurable.of_eval fun t ↦ (measurable_pi_apply idx0).comp (measurable_pi_apply t)

/-- Concrete probability measure on `ℤ → V` obtained by projecting coordinate `0` of
`stationaryZMarkovLaw T hP π hπ_prob hπ_stat` on `ℤ → (Fin L → V)`. -/
noncomputable def stationaryZWordLaw {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {L : ℕ} (hL : 1 ≤ L)
    (T : Matrix (Fin L → V) (Fin L → V) ℝ) (hP : IsStochasticMatrix T)
    (π : (Fin L → V) → ℝ) (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure T π) :
    Measure (ℤ → V) :=
  (stationaryZMarkovLaw T hP π hπ_prob hπ_stat).map (zProj0 hL)

/-- `stationaryZWordLaw` is a probability measure on `ℤ → V`. -/
instance isProbabilityMeasure_stationaryZWordLaw {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {L : ℕ} (hL : 1 ≤ L)
    (T : Matrix (Fin L → V) (Fin L → V) ℝ) (hP : IsStochasticMatrix T)
    (π : (Fin L → V) → ℝ) (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure T π) :
    IsProbabilityMeasure (stationaryZWordLaw hL T hP π hπ_prob hπ_stat) :=
  let _ := isProbabilityMeasure_stationaryZMarkovLaw T hP π hπ_prob hπ_stat
  ⟨by rw [stationaryZWordLaw, Measure.map_apply (measurable_zProj0 hL) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- When `T` is shift-compatible (`T c c' ≠ 0 → c' r = c (r + 1)`), every forward half-line
of sliding `L`-windows under `stationaryZWordLaw` obeys the `markovChainLaw` of `(π, T)`. -/
theorem hasLaw_contextWindow_stationaryZWordLaw {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {L : ℕ} (hL : 1 ≤ L)
    (T : Matrix (Fin L → V) (Fin L → V) ℝ) (hP : IsStochasticMatrix T)
    (π : (Fin L → V) → ℝ) (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure T π)
    (hcompat : ∀ c c' : Fin L → V, T c c' ≠ 0 →
      ∀ (r : ℕ) (hr : r + 1 < L), c' ⟨r, by omega⟩ = c ⟨r + 1, hr⟩) (t₀ : ℤ) :
    HasLaw (fun (ω : ℤ → V) (n : ℕ) ↦ contextWindow (fun t η ↦ η t) L (t₀ + (n : ℤ)) ω)
      (markovChainLaw hπ_prob.toPMF.toMeasure (Matrix.rowStochastic.toKernel hP.toRowStochastic))
      (stationaryZWordLaw hL T hP π hπ_prob hπ_stat) := by
  classical
  let _ : DiscreteMeasurableSpace V := MeasurableSingletonClass.toDiscreteMeasurableSpace
  let S := Fin L → V
  let μ : Measure (ℤ → S) := stationaryZMarkovLaw T hP π hπ_prob hπ_stat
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
      exact Set.mem_iUnion₂.mpr
        ⟨(η m, η (m + 1)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, hr, hne⟩, rfl, rfl⟩
    have hzero : ∀ p ∈ badPairs, μ {η | η m = p.1 ∧ η (m + 1) = p.2} = 0 := by
      intro p hp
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
    exact ae_iff.mpr (by simpa [bad] using measure_mono_null hsub hnull_union)
  have hall_ae : ∀ᵐ η ∂μ, ∀ m : ℤ,
      ∀ (r : ℕ) (hr : r + 1 < L), η (m + 1) ⟨r, by omega⟩ = η m ⟨r + 1, hr⟩ :=
    ae_all_iff.mpr hstep_ae
  have hwin_ae : ∀ᵐ η ∂μ,
      ((fun (ω : ℤ → V) (n : ℕ) ↦ contextWindow (fun t η ↦ η t) L (t₀ + (n : ℤ)) ω) ∘
          zProj0 hL) η =
        (fun (n : ℕ) ↦ η (t₀ + (n : ℤ))) := by
    refine hall_ae.mono fun η hη ↦ ?_
    have hind : ∀ (r : ℕ) (hr : r < L) (k : ℤ), η (k + (r : ℤ)) ⟨0, hL⟩ = η k ⟨r, hr⟩ := by
      intro r
      induction r with
      | zero => intro hr k; simp only [Nat.cast_zero, add_zero]
      | succ r ih =>
        intro hr k
        have h1 : η (k + ((r + 1 : ℕ) : ℤ)) ⟨0, hL⟩ = η ((k + 1) + (r : ℤ)) ⟨0, hL⟩ := by
          congr 1; omega
        rw [h1, ih (by omega) (k + 1)]
        exact hη k r hr
    funext n r
    rw [Function.comp_apply, contextWindow_apply]
    exact hind r.1 r.2 (t₀ + (n : ℤ))
  have hf_meas : Measurable (fun (ω : ℤ → V) (n : ℕ) ↦
      contextWindow (fun t η ↦ η t) L (t₀ + (n : ℤ)) ω) :=
    Measurable.of_eval fun n ↦ measurable_contextWindow measurable_pi_apply L (t₀ + (n : ℤ))
  refine ⟨hf_meas.aemeasurable, ?_⟩
  change (stationaryZWordLaw hL T hP π hπ_prob hπ_stat).map
    (fun (ω : ℤ → V) (n : ℕ) ↦ contextWindow (fun t η ↦ η t) L (t₀ + (n : ℤ)) ω) = _
  rw [stationaryZWordLaw, Measure.map_map hf_meas (measurable_zProj0 hL), Measure.map_congr hwin_ae]
  exact (hLaw_src t₀).map_eq

/-- Under additional irreducibility and aperiodicity, `stationaryZWordLaw` satisfies
`IsFastMixingVLMC (fun t ω ↦ ω t) _ L`. -/
theorem isFastMixingVLMC_stationaryZWordLaw {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {L : ℕ} (hL : 1 ≤ L)
    (T : Matrix (Fin L → V) (Fin L → V) ℝ) (hP : IsStochasticMatrix T)
    (hIrr : T.IsIrreducible) (hAp : T.IsAperiodic)
    (π : (Fin L → V) → ℝ) (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure T π)
    (hcompat : ∀ c c' : Fin L → V, T c c' ≠ 0 →
      ∀ (r : ℕ) (hr : r + 1 < L), c' ⟨r, by omega⟩ = c ⟨r + 1, hr⟩) :
    IsFastMixingVLMC (fun t (ω : ℤ → V) ↦ ω t)
      (stationaryZWordLaw hL T hP π hπ_prob hπ_stat) L :=
  (isFastMixingVLMC_iff _ _ _).mpr ⟨hL, T, π, hP, hIrr, hAp, hπ_prob, hπ_stat,
    hasLaw_contextWindow_stationaryZWordLaw hL T hP π hπ_prob hπ_stat hcompat⟩

end StationaryZWord

/-! ### 2. Genuine Order-2 (`L = 2`) XOR VLMC Witness and Joint Non-Vacuity -/

section XORWitness

/-- Order-2 (`L = 2`) XOR context transition matrix on `Fin 2 → Bool`: from `(a, b)`, advances to
`(b, xor a b)` with probability `3 / 4` and `(b, !(xor a b))` with probability `1 / 4`. -/
noncomputable def xorTransition : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℝ :=
  Matrix.of fun c c' ↦
    if c' 0 = c 1 then (if c' 1 = Bool.xor (c 0) (c 1) then 3 / 4 else 1 / 4) else 0

/-- Uniform stationary distribution `1 / 4` on `Fin 2 → Bool`. -/
noncomputable def xorStationary : (Fin 2 → Bool) → ℝ := fun _ ↦ 1 / 4

/-- `xorTransition` is a row-stochastic matrix on `Fin 2 → Bool`. -/
theorem xorTransition_isStochasticMatrix : IsStochasticMatrix xorTransition := by
  refine ⟨fun c c' ↦ ?_, fun c ↦ ?_⟩
  · dsimp [xorTransition]; split_ifs <;> norm_num
  · rw [sum_finTwoArrow]
    simp only [Fintype.sum_bool, xorTransition, Matrix.of_apply, pairVec_zero, pairVec_one]
    cases h0 : c 0 <;> cases h1 : c 1 <;> norm_num [h0, h1]

/-- `xorStationary` is a probability distribution on `Fin 2 → Bool`. -/
theorem xorStationary_isProbDist : IsProbDist xorStationary := by
  refine ⟨fun _ ↦ by norm_num [xorStationary], ?_⟩
  rw [sum_finTwoArrow]
  simp only [xorStationary, Fintype.sum_bool]
  norm_num

/-- `xorStationary` is stationary for `xorTransition`. -/
theorem xorStationary_isStationary : IsStationaryMeasure xorTransition xorStationary := by
  ext c'
  dsimp [Matrix.vecMul, dotProduct]
  rw [sum_finTwoArrow]
  simp only [Fintype.sum_bool, xorStationary, xorTransition, Matrix.of_apply, pairVec_zero,
    pairVec_one]
  cases h0 : c' 0 <;> cases h1 : c' 1 <;> norm_num [h0, h1]

/-- Every entry of `xorTransition ^ 2` is strictly positive. -/
theorem xorTransition_pow_two_pos (c c'' : Fin 2 → Bool) :
    0 < (xorTransition ^ 2) c c'' := by
  rw [pow_two, Matrix.mul_apply]
  let mid : Fin 2 → Bool := pairVec (c 1) (c'' 0)
  have hterm : (1 / 16 : ℝ) ≤ xorTransition c mid * xorTransition mid c'' := by
    have h1 : (1 / 4 : ℝ) ≤ xorTransition c mid := by
      dsimp [xorTransition, mid]
      simp only [pairVec_zero, ↓reduceIte]
      split_ifs <;> norm_num
    have h2 : (1 / 4 : ℝ) ≤ xorTransition mid c'' := by
      dsimp [xorTransition, mid]
      simp only [pairVec_one, ↓reduceIte]
      split_ifs <;> norm_num
    nlinarith
  have hle : xorTransition c mid * xorTransition mid c'' ≤
      ∑ c' : Fin 2 → Bool, xorTransition c c' * xorTransition c' c'' :=
    Finset.single_le_sum
      (fun c' _ ↦ mul_nonneg (xorTransition_isStochasticMatrix.1 c c')
        (xorTransition_isStochasticMatrix.1 c' c''))
      (Finset.mem_univ mid)
  linarith

/-- `xorTransition` is primitive (`IsPrimitive` with exponent `2`). -/
theorem xorTransition_isPrimitive : xorTransition.IsPrimitive :=
  ⟨xorTransition_isStochasticMatrix.1, ⟨2, by decide, xorTransition_pow_two_pos⟩⟩

/-- `xorTransition` is irreducible. -/
theorem xorTransition_isIrreducible : xorTransition.IsIrreducible :=
  ((Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic xorTransition).mp
    xorTransition_isPrimitive).1

/-- `xorTransition` is aperiodic. -/
theorem xorTransition_isAperiodic : xorTransition.IsAperiodic :=
  ((Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic xorTransition).mp
    xorTransition_isPrimitive).2

/-- Every positive transition of `xorTransition` obeys context-window shift compatibility. -/
theorem xorTransition_compat (c c' : Fin 2 → Bool) (hne : xorTransition c c' ≠ 0) :
    ∀ (r : ℕ) (hr : r + 1 < 2), c' ⟨r, by omega⟩ = c ⟨r + 1, hr⟩ := by
  intro r hr
  obtain rfl : r = 0 := by omega
  by_contra hdiff
  dsimp [xorTransition] at hne
  exact hne (ite_eq_right hdiff)

/-- Canonical bi-infinite probability measure on `ℤ → Bool` for the order-2 XOR VLMC. -/
noncomputable def xorVLMCMeasure : Measure (ℤ → Bool) :=
  stationaryZWordLaw (by decide : 1 ≤ 2) xorTransition xorTransition_isStochasticMatrix
    xorStationary xorStationary_isProbDist xorStationary_isStationary

/-- `xorVLMCMeasure` is a probability measure on `ℤ → Bool`. -/
instance isProbabilityMeasure_xorVLMCMeasure : IsProbabilityMeasure xorVLMCMeasure :=
  isProbabilityMeasure_stationaryZWordLaw (by decide : 1 ≤ 2) xorTransition
    xorTransition_isStochasticMatrix xorStationary xorStationary_isProbDist
    xorStationary_isStationary

/-- `xorVLMCMeasure` satisfies the fast-mixing order-2 VLMC hypothesis `IsFastMixingVLMC`. -/
theorem isFastMixingVLMC_xorVLMCMeasure :
    IsFastMixingVLMC (fun t (ω : ℤ → Bool) ↦ ω t) xorVLMCMeasure 2 :=
  isFastMixingVLMC_stationaryZWordLaw (by decide : 1 ≤ 2) xorTransition
    xorTransition_isStochasticMatrix xorTransition_isIrreducible xorTransition_isAperiodic
    xorStationary xorStationary_isProbDist xorStationary_isStationary xorTransition_compat

private noncomputable def xorC : ℤ → (ℤ → Bool) → (Fin 2 → Bool) :=
  contextWindow (fun t ω ↦ ω t) 2

private lemma measurable_xorC (s : ℤ) : Measurable (xorC s) :=
  measurable_contextWindow measurable_pi_apply 2 s

private lemma hasLaw_xorC (t₀ : ℤ) :
    HasLaw (fun (ω : ℤ → Bool) (n : ℕ) ↦ xorC (t₀ + (n : ℤ)) ω)
      (markovChainLaw xorStationary_isProbDist.toPMF.toMeasure
        (Matrix.rowStochastic.toKernel xorTransition_isStochasticMatrix.toRowStochastic))
      xorVLMCMeasure :=
  hasLaw_contextWindow_stationaryZWordLaw (by decide : 1 ≤ 2) xorTransition
    xorTransition_isStochasticMatrix xorStationary xorStationary_isProbDist
    xorStationary_isStationary xorTransition_compat t₀

/-- Every single-coordinate marginal of `xorVLMCMeasure` is uniform (`1 / 2`). -/
theorem xorVLMCMeasure_coord_prob (t : ℤ) (b : Bool) :
    xorVLMCMeasure.real {ω : ℤ → Bool | ω t = b} = 1 / 2 := by
  have hunion : {ω : ℤ → Bool | ω t = b} =
      ⋃ a ∈ (Finset.univ : Finset Bool), {ω : ℤ → Bool | xorC t ω = pairVec b a} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion₂, Finset.mem_univ, exists_prop, true_and]
    constructor
    · intro hb
      refine ⟨ω (t + 1), funext fun i ↦ ?_⟩
      dsimp only [xorC]; rw [contextWindow_apply]
      fin_cases i <;> simp [hb]
    · rintro ⟨a, ha⟩
      have h0 := congrFun ha 0
      simpa [xorC, contextWindow_apply] using h0
  have hdisj : (↑(Finset.univ : Finset Bool) : Set Bool).PairwiseDisjoint
      (fun a ↦ {ω : ℤ → Bool | xorC t ω = pairVec b a}) := by
    intro a₁ _ a₂ _ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro ω h1 h2
    have heq := h1.symm.trans h2
    exact hne (by simpa using congrFun heq 1)
  have hm : ∀ a ∈ (Finset.univ : Finset Bool),
      MeasurableSet {ω : ℤ → Bool | xorC t ω = pairVec b a} :=
    fun a _ ↦ measurable_xorC t (measurableSet_singleton _)
  rw [hunion, measureReal_biUnion_finset hdisj hm]
  have hterm : ∀ a : Bool, xorVLMCMeasure.real {ω : ℤ → Bool | xorC t ω = pairVec b a} = 1 / 4 := by
    intro a
    rw [prob_singleton_eq xorTransition_isStochasticMatrix xorStationary_isProbDist
      xorStationary_isStationary measurable_xorC hasLaw_xorC t (pairVec b a)]
    rfl
  simp [hterm]
  norm_num

/-- Every adjacent two-coordinate pair `(ω t, ω (t + 1))` under `xorVLMCMeasure` is uniform
(`1 / 4`). -/
theorem xorVLMCMeasure_pair_prob (t : ℤ) (a b : Bool) :
    xorVLMCMeasure.real {ω : ℤ → Bool | ω t = a ∧ ω (t + 1) = b} = 1 / 4 := by
  have hset : {ω : ℤ → Bool | ω t = a ∧ ω (t + 1) = b} =
      {ω : ℤ → Bool | xorC t ω = pairVec a b} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨ha, hb⟩
      funext i; dsimp only [xorC]; rw [contextWindow_apply]; fin_cases i <;> simp [ha, hb]
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp only [xorC, contextWindow_apply, Fin.val_zero, Nat.cast_zero, add_zero, pairVec_zero,
        Fin.val_one, Nat.cast_one, pairVec_one] at h0 h1
      exact ⟨h0, h1⟩
  rw [hset, prob_singleton_eq xorTransition_isStochasticMatrix xorStationary_isProbDist
    xorStationary_isStationary measurable_xorC hasLaw_xorC t (pairVec a b)]
  rfl

/-- Genuine order-2 correlation witness: under `xorVLMCMeasure`,
`P(X_2 = xor X_0 X_1) = 3 / 4` (even though all singletons and adjacent pairs are uniform). -/
theorem xorVLMCMeasure_xor_prob :
    xorVLMCMeasure.real {ω : ℤ → Bool | ω 2 = Bool.xor (ω 0) (ω 1)} = 3 / 4 := by
  have hunion : {ω : ℤ → Bool | ω 2 = Bool.xor (ω 0) (ω 1)} =
      ⋃ p ∈ (Finset.univ : Finset (Bool × Bool)),
        {ω : ℤ → Bool | xorC 0 ω = pairVec p.1 p.2 ∧
          xorC 1 ω = pairVec p.2 (Bool.xor p.1 p.2)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion₂, Finset.mem_univ, exists_prop, true_and]
    constructor
    · intro h
      refine ⟨(ω 0, ω 1), funext fun i ↦ ?_, funext fun i ↦ ?_⟩
      · dsimp only [xorC]; rw [contextWindow_apply]; fin_cases i <;> rfl
      · dsimp only [xorC]; rw [contextWindow_apply]; fin_cases i
        · rfl
        · simpa [show (1 : ℤ) + 1 = 2 by norm_num] using h
    · rintro ⟨⟨a, b⟩, ⟨h0, h1⟩⟩
      have ha : ω 0 = a := by simpa [xorC, contextWindow_apply] using congrFun h0 0
      have hb : ω 1 = b := by simpa [xorC, contextWindow_apply] using congrFun h0 1
      have hc : ω 2 = Bool.xor a b := by
        simpa [xorC, contextWindow_apply, show (1 : ℤ) + 1 = 2 by norm_num] using congrFun h1 1
      rw [ha, hb, hc]
  have hdisj : (↑(Finset.univ : Finset (Bool × Bool)) : Set (Bool × Bool)).PairwiseDisjoint
      (fun p ↦ {ω : ℤ → Bool | xorC 0 ω = pairVec p.1 p.2 ∧
        xorC 1 ω = pairVec p.2 (Bool.xor p.1 p.2)}) := by
    intro p₁ _ p₂ _ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro ω h1 h2
    have heq := h1.1.symm.trans h2.1
    exact hne (Prod.ext (by simpa using congrFun heq 0) (by simpa using congrFun heq 1))
  have hm : ∀ p ∈ (Finset.univ : Finset (Bool × Bool)), MeasurableSet
      {ω : ℤ → Bool | xorC 0 ω = pairVec p.1 p.2 ∧
        xorC 1 ω = pairVec p.2 (Bool.xor p.1 p.2)} :=
    fun _ _ ↦ (measurable_xorC 0 (measurableSet_singleton _)).inter
      (measurable_xorC 1 (measurableSet_singleton _))
  rw [hunion, measureReal_biUnion_finset hdisj hm]
  have hterm : ∀ p : Bool × Bool,
      xorVLMCMeasure.real
        {ω : ℤ → Bool | xorC 0 ω = pairVec p.1 p.2 ∧
          xorC 1 ω = pairVec p.2 (Bool.xor p.1 p.2)} = 3 / 16 := by
    intro ⟨a, b⟩
    have h := sorted_pair_prob_eq_two xorTransition_isStochasticMatrix xorStationary_isProbDist
      xorStationary_isStationary measurable_xorC hasLaw_xorC (by decide : (0 : ℤ) < 1)
      (pairVec a b) (pairVec b (Bool.xor a b))
    have hpow : (xorTransition ^ (1 - 0 : ℤ).toNat) (pairVec a b) (pairVec b (Bool.xor a b)) =
        3 / 4 := by
      simp [xorTransition]
    rw [h, hpow]
    change (1 / 4 : ℝ) * (3 / 4) = 3 / 16
    norm_num
  simp [hterm]
  norm_num

/-- **Joint non-vacuity witness**: on the genuine order-2 XOR VLMC `xorVLMCMeasure` and DUS
schedule `B = 8, a = 2` (`R = 3`), all hypotheses of `IsFastMixingVLMC`, `IsOptimalEstimator`,
`parallel_bounds_lower`/`upper`, `dus_round_entropyGap_le`, and `dus_round_surrogate_excess_le`
are simultaneously satisfied across every round `t ∈ {1, 2, 3}` for any past prompt `U₀`. -/
theorem joint_nonVacuity_dus_fastMixing_xor (U₀ : Finset ℤ) (hU₀ : ∀ p ∈ U₀, p < 1) :
    let X : ℤ → (ℤ → Bool) → Bool := fun t ω ↦ ω t
    let hX : ∀ t, Measurable (X t) := fun t ↦ measurable_pi_apply t
    let hXa : ∀ t, AEMeasurable (X t) xorVLMCMeasure := fun t ↦ (hX t).aemeasurable
    let B_all : Finset ℤ := (Finset.Icc 1 8).image (Nat.cast : ℕ → ℤ)
    let I_part : Fin 3 → Finset ℤ := fun t ↦ (dusBatch 8 2 (t.1 + 1)).image (Nat.cast : ℕ → ℤ)
    let S₀ := coordBlock X U₀
    let hS₀ : AEMeasurable S₀ xorVLMCMeasure := aemeasurable_coordBlock hXa U₀
    IsFastMixingVLMC X xorVLMCMeasure 2 ∧
      (Finset.univ.biUnion I_part = B_all ∧
        ∀ t₁ t₂ : Fin 3, t₁ ≠ t₂ → Disjoint (I_part t₁) (I_part t₂)) ∧
      (condEntropyRVReal (coordBlock X B_all) S₀ xorVLMCMeasure ≤
          ∑ t : Fin 3, parallelMarginalsLoss X xorVLMCMeasure hXa
            (hS₀.prodMk (aemeasurable_coordBlock hXa (prefixUnion I_part t))) (I_part t) ∧
        (∑ t : Fin 3, parallelMarginalsLoss X xorVLMCMeasure hXa
            (hS₀.prodMk (aemeasurable_coordBlock hXa (prefixUnion I_part t))) (I_part t)) ≤
          ∑ i ∈ B_all, condEntropyRVReal (X i) S₀ xorVLMCMeasure) ∧
      (∃ C ≥ 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ t : ℕ, 1 ≤ t → t ≤ 3 →
          let U_t := U₀ ∪ (dusUnmasked 8 2 (t - 1)).image (Nat.cast : ℕ → ℤ)
          let hUt : AEMeasurable (coordBlock X U_t) xorVLMCMeasure :=
            aemeasurable_coordBlock hXa U_t
          let B_t := (dusBatch 8 2 t).image (Nat.cast : ℕ → ℤ)
          (∀ i : ℤ, ∃ q_opt,
            IsOptimalEstimator (X i) (coordBlock X U_t) xorVLMCMeasure (hXa i) hUt q_opt ∧
            expectedCondCrossEntropy (X i) (coordBlock X U_t) xorVLMCMeasure (hXa i) hUt q_opt =
              condEntropyRVReal (X i) (coordBlock X U_t) xorVLMCMeasure) ∧
          entropyGap X xorVLMCMeasure B_t (coordBlock X U_t) ≤
            (((dusBatch 8 2 t).card - 1 : ℕ) : ℝ) * C * ρ ^ (2 ^ (3 - t)) ∧
          parallelMarginalsLoss X xorVLMCMeasure hXa hUt B_t -
            idealJointLoss X xorVLMCMeasure B_t (coordBlock X U_t) ≤
            (((dusBatch 8 2 t).card - 1 : ℕ) : ℝ) * C * ρ ^ (2 ^ (3 - t))) := by
  intro X hX hXa B_all I_part S₀ hS₀
  have hVLMC := isFastMixingVLMC_xorVLMCMeasure
  have hpart_disj : ∀ t₁ t₂ : Fin 3, t₁ ≠ t₂ → Disjoint (I_part t₁) (I_part t₂) := by
    intro t₁ t₂ hne
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hi₁
    obtain ⟨x₂, hx₂, hcast⟩ := Finset.mem_image.mp hi₂
    obtain rfl : x₁ = x₂ := Nat.cast_injective hcast.symm
    have hbatch_disj := pairwiseDisjoint_dusBatchBy 8 (dusStepSize 8 2)
      (Set.mem_univ (t₁.1 + 1)) (Set.mem_univ (t₂.1 + 1))
      (fun heq ↦ hne (Fin.ext (by omega)))
    rw [dusBatch_def] at hx₁ hx₂
    exact (Finset.disjoint_left.mp hbatch_disj) hx₁ hx₂
  have hpart_cov : Finset.univ.biUnion I_part = B_all := by
    have hbi : (Finset.Icc 1 3).biUnion (dusBatch 8 2) = Finset.Icc 1 8 := by
      have h1 := biUnion_dusBatchBy_eq_dusUnmaskedBy 8 (dusStepSize 8 2) 3
      have h2 := dusUnmasked_eight_two_three
      rw [dusUnmasked_def] at h2
      rw [Finset.biUnion_congr rfl fun t _ ↦ dusBatch_def 8 2 t]
      exact h1.trans h2
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, I_part, B_all, Finset.mem_image]
    constructor
    · rintro ⟨t, x, hx, rfl⟩
      refine ⟨x, ?_, rfl⟩
      rw [← hbi]
      exact Finset.mem_biUnion.mpr ⟨t.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hx⟩
    · rintro ⟨x, hx, rfl⟩
      rw [← hbi] at hx
      obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp hx
      have hs_icc := Finset.mem_Icc.mp hs
      exact ⟨⟨s - 1, by omega⟩, x, by simpa [Nat.sub_add_cancel hs_icc.1] using hxs, rfl⟩
  have hlow := parallel_bounds_lower X S₀ xorVLMCMeasure hXa hS₀ B_all 3 I_part hpart_disj hpart_cov
  have hup := parallel_bounds_upper X S₀ xorVLMCMeasure hXa hS₀ B_all 3 I_part hpart_disj hpart_cov
  obtain ⟨C, hC, ρ, hρ, hround⟩ := dus_round_entropyGap_pow_le hX hVLMC
  refine ⟨hVLMC, ⟨hpart_cov, hpart_disj⟩, ⟨hlow, hup⟩, C, hC, ρ, hρ, fun t ht1 ht3 ↦ ?_⟩
  let U_t := U₀ ∪ (dusUnmasked 8 2 (t - 1)).image (Nat.cast : ℕ → ℤ)
  let hUt : AEMeasurable (coordBlock X U_t) xorVLMCMeasure := aemeasurable_coordBlock hXa U_t
  let B_t := (dusBatch 8 2 t).image (Nat.cast : ℕ → ℤ)
  have hgap_t : entropyGap X xorVLMCMeasure B_t (coordBlock X U_t) ≤
      (((dusBatch 8 2 t).card - 1 : ℕ) : ℝ) * C * ρ ^ (2 ^ (3 - t)) := by
    have hr := hround 2 3 t U₀ (by decide) ht1 ht3 hU₀
    norm_num at hr
    exact hr
  have hsurr_t : parallelMarginalsLoss X xorVLMCMeasure hXa hUt B_t -
      idealJointLoss X xorVLMCMeasure B_t (coordBlock X U_t) ≤
      (((dusBatch 8 2 t).card - 1 : ℕ) : ℝ) * C * ρ ^ (2 ^ (3 - t)) := by
    rw [← entropyGap_eq_parallelMarginalsLoss_sub_idealJointLoss X xorVLMCMeasure hXa hUt B_t]
    exact hgap_t
  refine ⟨fun i ↦ ?_, hgap_t, hsurr_t⟩
  classical
  let q_opt : (∀ _ : U_t, Bool) → PMF Bool := fun s ↦
    if hs : (xorVLMCMeasure.map (coordBlock X U_t)) {s} ≠ 0 then
      condMarginPMF (X i) (coordBlock X U_t) xorVLMCMeasure (hXa i) hUt hs
    else PMF.pure true
  have hopt : IsOptimalEstimator (X i) (coordBlock X U_t) xorVLMCMeasure (hXa i) hUt q_opt :=
    (isOptimalEstimator_iff _ _ _ _ _ _).mpr fun s hs ↦ by simp [q_opt, hs]
  exact ⟨q_opt, hopt, expectedCondCrossEntropy_eq_of_optimal (X i) (coordBlock X U_t)
    xorVLMCMeasure (hXa i) hUt q_opt hopt⟩

end XORWitness

end Papers.arxiv_2506_19037
