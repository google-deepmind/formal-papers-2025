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
public import Papers.arxiv_2506_19037.MarkovMixingLaw
public import Papers.arxiv_2506_19037.NonVacuityWitness
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import TauCeti.Probability.Kernel.Matrix.Basic

/-!
# Order-2 `Fin 4` Channel VLMC Witness for Conditional Realization Analysis

Constructs the stationary, irreducible, aperiodic order-2 (`L = 2`) VLMC `channel4Measure` over
`Fin 4` whose transitions remember bit `1` (resp. `2`) deterministically across steps `c 0 ∈ {1, 2}`
when followed by `0`, and act uniformly otherwise. Exact multi-step probabilities on the revealed
even-position event `evenCtxEvent n = {ω | ∀ k ≤ n, ω (2k + 2) = 0}` are derived here for use in
`ErrataWitnesses.lean`.

## Main declarations

- `channel4Kernel`, `channel4Stationary`, `channel4Measure`: stochastic kernel, stationary
  distribution, and bi-infinite fast-mixing VLMC law.
- `evenCtxEvent`, `evenCtxIndices`, `mem_evenCtxEvent_iff_coordBlock`, `measurableSet_evenCtxEvent`.
- `channel4_start_even_prob`, `channel4_even_prob`, `channel4_bad_end_prob`,
  `channel4_good_end_prob`: exact cylinder probabilities on `evenCtxEvent n`.
-/

public section

namespace Papers.arxiv_2506_19037

open MeasureTheory ProbabilityTheory InformationTheory TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal

/-- Order-2 (`L = 2`) VLMC transition matrix over `Fin 4`:
- from `(1, 0)`, emits `1` deterministically (`(1, 0) → (0, 1)`);
- from `(2, 0)`, emits `2` deterministically (`(2, 0) → (0, 2)`);
- from any other state `(a, b)`, emits each symbol in `Fin 4` uniformly with probability `1 / 4`. -/
noncomputable def channel4Kernel : Matrix (Fin 2 → Fin 4) (Fin 2 → Fin 4) ℝ :=
  Matrix.of fun c c' ↦
    if c' 0 = c 1 then
      if c 0 = 1 ∧ c 1 = 0 then (if c' 1 = 1 then 1 else 0)
      else if c 0 = 2 ∧ c 1 = 0 then (if c' 1 = 2 then 1 else 0)
      else 1 / 4
    else 0

/-- `channel4Kernel` is a row-stochastic transition matrix on `Fin 2 → Fin 4`. -/
theorem channel4Kernel_isStochasticMatrix : IsStochasticMatrix channel4Kernel := by
  refine ⟨fun c c' ↦ ?_, fun c ↦ ?_⟩
  · dsimp [channel4Kernel]; split_ifs <;> norm_num
  · rw [sum_finTwoArrow]
    simp only [channel4Kernel, Matrix.of_apply, pairVec_zero, pairVec_one]
    by_cases h10 : c 0 = 1 ∧ c 1 = 0
    · simp [h10]
    · by_cases h20 : c 0 = 2 ∧ c 1 = 0
      · simp [h20]
      · simp only [h10, h20, ↓reduceIte]
        rw [Finset.sum_eq_single (c 1) (fun a _ ha ↦ by simp [ha]) (by simp)]
        simp

private lemma channel4_nonSpecial_apply {c c' : Fin 2 → Fin 4}
    (h1 : ¬ (c 0 = 1 ∧ c 1 = 0)) (h2 : ¬ (c 0 = 2 ∧ c 1 = 0)) (hshift : c' 0 = c 1) :
    channel4Kernel c c' = 1 / 4 := by
  simp [channel4Kernel, hshift, h1, h2]

/-- Every entry of `channel4Kernel ^ 4` is at least `1 / 256`. -/
theorem channel4Kernel_pow_four_pos (c c'' : Fin 2 → Fin 4) :
    (1 / 256 : ℝ) ≤ (channel4Kernel ^ 4) c c'' := by
  let z₁ : Fin 4 := if c 0 = 1 ∧ c 1 = 0 then 1 else if c 0 = 2 ∧ c 1 = 0 then 2 else 3
  let w₁ : Fin 2 → Fin 4 := pairVec (c 1) z₁
  let w₂ : Fin 2 → Fin 4 := pairVec z₁ 3
  let w₃ : Fin 2 → Fin 4 := pairVec 3 (c'' 0)
  have hw₁_ns : ¬ (w₁ 0 = 1 ∧ w₁ 1 = 0) ∧ ¬ (w₁ 0 = 2 ∧ w₁ 1 = 0) := by
    dsimp [w₁, z₁]; split_ifs <;> simp
  have hw₂_ns : ¬ (w₂ 0 = 1 ∧ w₂ 1 = 0) ∧ ¬ (w₂ 0 = 2 ∧ w₂ 1 = 0) := by simp [w₂]
  have hw₃_ns : ¬ (w₃ 0 = 1 ∧ w₃ 1 = 0) ∧ ¬ (w₃ 0 = 2 ∧ w₃ 1 = 0) := by simp [w₃]
  have hp1 : (1 / 4 : ℝ) ≤ channel4Kernel c w₁ := by
    dsimp [channel4Kernel, w₁, z₁]
    simp only [pairVec_zero, pairVec_one, ↓reduceIte]
    split_ifs <;> simp_all <;> norm_num
  have hp2 : channel4Kernel w₁ w₂ = 1 / 4 :=
    channel4_nonSpecial_apply hw₁_ns.1 hw₁_ns.2 (by simp [w₁, w₂])
  have hp3 : channel4Kernel w₂ w₃ = 1 / 4 :=
    channel4_nonSpecial_apply hw₂_ns.1 hw₂_ns.2 (by simp [w₂, w₃])
  have hp4 : channel4Kernel w₃ c'' = 1 / 4 :=
    channel4_nonSpecial_apply hw₃_ns.1 hw₃_ns.2 (by simp [w₃])
  have h2 : (1 / 16 : ℝ) ≤ (channel4Kernel ^ 2) c w₂ := by
    rw [pow_two, Matrix.mul_apply]
    have hle : channel4Kernel c w₁ * channel4Kernel w₁ w₂ ≤
        ∑ x, channel4Kernel c x * channel4Kernel x w₂ :=
      Finset.single_le_sum (fun x _ ↦ mul_nonneg (channel4Kernel_isStochasticMatrix.1 c x)
        (channel4Kernel_isStochasticMatrix.1 x w₂)) (Finset.mem_univ w₁)
    nlinarith
  have h3 : (1 / 64 : ℝ) ≤ (channel4Kernel ^ 3) c w₃ := by
    rw [pow_succ, Matrix.mul_apply]
    have hle : (channel4Kernel ^ 2) c w₂ * channel4Kernel w₂ w₃ ≤
        ∑ x, (channel4Kernel ^ 2) c x * channel4Kernel x w₃ :=
      Finset.single_le_sum (fun x _ ↦ mul_nonneg
        ((channel4Kernel_isStochasticMatrix.pow 2).1 c x)
        (channel4Kernel_isStochasticMatrix.1 x w₃)) (Finset.mem_univ w₂)
    nlinarith
  rw [pow_succ, Matrix.mul_apply]
  have hle : (channel4Kernel ^ 3) c w₃ * channel4Kernel w₃ c'' ≤
      ∑ x, (channel4Kernel ^ 3) c x * channel4Kernel x c'' :=
    Finset.single_le_sum (fun x _ ↦ mul_nonneg
      ((channel4Kernel_isStochasticMatrix.pow 3).1 c x)
      (channel4Kernel_isStochasticMatrix.1 x c'')) (Finset.mem_univ w₃)
  nlinarith

/-- `channel4Kernel` is primitive (`IsPrimitive` with exponent `4`). -/
theorem channel4Kernel_isPrimitive : channel4Kernel.IsPrimitive :=
  ⟨channel4Kernel_isStochasticMatrix.1, ⟨4, by decide, fun c c' ↦
    by have := channel4Kernel_pow_four_pos c c'; linarith⟩⟩

/-- Every positive transition of `channel4Kernel` obeys context-window shift compatibility. -/
theorem channel4Kernel_compat (c c' : Fin 2 → Fin 4) (hne : channel4Kernel c c' ≠ 0) :
    ∀ (r : ℕ) (hr : r + 1 < 2), c' ⟨r, by omega⟩ = c ⟨r + 1, hr⟩ := by
  intro r hr
  obtain rfl : r = 0 := by omega
  by_contra hdiff
  dsimp [channel4Kernel] at hne
  exact hne (ite_eq_right hdiff)

/-- Stationary distribution for `channel4Kernel`, guaranteed unique and everywhere positive by
primitivity. -/
noncomputable def channel4Stationary : (Fin 2 → Fin 4) → ℝ :=
  Classical.choose (exists_stationary_pos_of_isPrimitive
    channel4Kernel_isStochasticMatrix channel4Kernel_isPrimitive).1.exists

/-- `channel4Stationary` is a probability distribution on `Fin 2 → Fin 4`. -/
theorem channel4Stationary_isProbDist : IsProbDist channel4Stationary :=
  (Classical.choose_spec (exists_stationary_pos_of_isPrimitive
    channel4Kernel_isStochasticMatrix channel4Kernel_isPrimitive).1.exists).1

/-- `channel4Stationary` is stationary for `channel4Kernel`. -/
theorem channel4Stationary_isStationary :
    IsStationaryMeasure channel4Kernel channel4Stationary :=
  (Classical.choose_spec (exists_stationary_pos_of_isPrimitive
    channel4Kernel_isStochasticMatrix channel4Kernel_isPrimitive).1.exists).2

/-- `channel4Stationary` is strictly positive on every context window `c : Fin 2 → Fin 4`. -/
theorem channel4Stationary_pos (c : Fin 2 → Fin 4) : 0 < channel4Stationary c :=
  (exists_stationary_pos_of_isPrimitive channel4Kernel_isStochasticMatrix
    channel4Kernel_isPrimitive).2 channel4Stationary_isProbDist
    channel4Stationary_isStationary c

/-- Canonical bi-infinite measure on `ℤ → Fin 4` for the order-2 `channel4Kernel` VLMC. -/
noncomputable def channel4Measure : Measure (ℤ → Fin 4) :=
  stationaryZWordLaw (by decide : 1 ≤ 2) channel4Kernel channel4Kernel_isStochasticMatrix
    channel4Stationary channel4Stationary_isProbDist channel4Stationary_isStationary

/-- `channel4Measure` is a probability measure on `ℤ → Fin 4`. -/
instance isProbabilityMeasure_channel4Measure : IsProbabilityMeasure channel4Measure :=
  isProbabilityMeasure_stationaryZWordLaw (by decide : 1 ≤ 2) channel4Kernel
    channel4Kernel_isStochasticMatrix channel4Stationary channel4Stationary_isProbDist
    channel4Stationary_isStationary

/-- `channel4Measure` satisfies the fast-mixing order-2 VLMC hypothesis `IsFastMixingVLMC`. -/
theorem isFastMixingVLMC_channel4Measure :
    IsFastMixingVLMC (fun t (ω : ℤ → Fin 4) ↦ ω t) channel4Measure 2 :=
  isFastMixingVLMC_stationaryZWordLaw (by decide : 1 ≤ 2) channel4Kernel
    channel4Kernel_isStochasticMatrix
    ((Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic channel4Kernel).mp
      channel4Kernel_isPrimitive).1
    ((Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic channel4Kernel).mp
      channel4Kernel_isPrimitive).2
    channel4Stationary channel4Stationary_isProbDist channel4Stationary_isStationary
    channel4Kernel_compat

private noncomputable def chC : ℤ → (ℤ → Fin 4) → (Fin 2 → Fin 4) :=
  contextWindow (fun t ω ↦ ω t) 2

private lemma measurable_chC (s : ℤ) : Measurable (chC s) :=
  measurable_contextWindow measurable_pi_apply 2 s

private lemma hasLaw_chC (t₀ : ℤ) :
    HasLaw (fun (ω : ℤ → Fin 4) (n : ℕ) ↦ chC (t₀ + (n : ℤ)) ω)
      (markovChainLaw channel4Stationary_isProbDist.toPMF.toMeasure
        (Matrix.rowStochastic.toKernel channel4Kernel_isStochasticMatrix.toRowStochastic))
      channel4Measure :=
  hasLaw_contextWindow_stationaryZWordLaw (by decide : 1 ≤ 2) channel4Kernel
    channel4Kernel_isStochasticMatrix channel4Stationary channel4Stationary_isProbDist
    channel4Stationary_isStationary channel4Kernel_compat t₀

private lemma channel4Kernel_sq_zero_row_sum (x : Fin 4) :
    ∑ y : Fin 4, (channel4Kernel ^ 2) (pairVec x 0) (pairVec y 0) = 1 / 4 := by
  have hentry : ∀ y : Fin 4,
      (channel4Kernel ^ 2) (pairVec x 0) (pairVec y 0) =
        ∑ b : Fin 4, channel4Kernel (pairVec x 0) (pairVec 0 b) *
          channel4Kernel (pairVec 0 b) (pairVec y 0) := fun y ↦ by
    rw [pow_two, Matrix.mul_apply, sum_finTwoArrow, Fin.sum_univ_four]
    simp [channel4Kernel, pairVec_zero, pairVec_one]
  simp_rw [hentry, Fin.sum_univ_four]
  fin_cases x <;> simp [channel4Kernel] <;> norm_num

private lemma channel4_sq_special {a y : Fin 4} (ha : a = 1 ∨ a = 2)
    (hne : (channel4Kernel ^ 2) (pairVec a 0) (pairVec y 0) ≠ 0) : y = a := by
  rw [pow_two, Matrix.mul_apply, sum_finTwoArrow] at hne
  simp only [Fin.sum_univ_four, channel4Kernel, Matrix.of_apply, pairVec_zero, pairVec_one] at hne
  rcases ha with rfl | rfl <;> fin_cases y <;> simp at hne ⊢

private lemma channel4_path_sum :
    ∀ (n : ℕ) (x₀ : Fin 4),
      ∑ q : Fin n → Fin 4,
        ∏ j : Fin n,
          (channel4Kernel ^ 2)
            (pairVec (Fin.cons (α := fun _ ↦ Fin 4) x₀ q j.castSucc) 0)
            (pairVec (Fin.cons (α := fun _ ↦ Fin 4) x₀ q j.succ) 0) = (1 / 4 : ℝ) ^ n := by
  intro n
  induction n with
  | zero => intro x₀; simp
  | succ n ih =>
    intro x₀
    let e : (Fin (n + 1) → Fin 4) ≃ Fin 4 × (Fin n → Fin 4) :=
      { toFun := fun q ↦ (q 0, Fin.tail q)
        invFun := fun p ↦ Fin.cons (α := fun _ ↦ Fin 4) p.1 p.2
        left_inv := fun q ↦ funext fun i ↦ by cases i using Fin.cases <;> rfl
        right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun _ ↦ rfl) }
    rw [Fintype.sum_equiv e _ (fun p ↦ ∏ j : Fin (n + 1),
        (channel4Kernel ^ 2)
          (pairVec (Fin.cons (α := fun _ ↦ Fin 4) x₀
            (Fin.cons (α := fun _ ↦ Fin 4) p.1 p.2) j.castSucc) 0)
          (pairVec (Fin.cons (α := fun _ ↦ Fin 4) x₀
            (Fin.cons (α := fun _ ↦ Fin 4) p.1 p.2) j.succ) 0))
      (fun q ↦ congrArg (fun t ↦ ∏ j : Fin (n + 1),
        (channel4Kernel ^ 2)
          (pairVec (Fin.cons (α := fun _ ↦ Fin 4) x₀ t j.castSucc) 0)
          (pairVec (Fin.cons (α := fun _ ↦ Fin 4) x₀ t j.succ) 0)) (e.left_inv q).symm)]
    rw [Fintype.sum_prod_type]
    have hsplit : ∀ (y : Fin 4) (t : Fin n → Fin 4),
        (∏ j : Fin (n + 1),
          (channel4Kernel ^ 2)
            (pairVec (Fin.cons (α := fun _ ↦ Fin 4) x₀
              (Fin.cons (α := fun _ ↦ Fin 4) y t) j.castSucc) 0)
            (pairVec (Fin.cons (α := fun _ ↦ Fin 4) x₀
              (Fin.cons (α := fun _ ↦ Fin 4) y t) j.succ) 0)) =
        (channel4Kernel ^ 2) (pairVec x₀ 0) (pairVec y 0) *
          ∏ j : Fin n,
            (channel4Kernel ^ 2)
              (pairVec (Fin.cons (α := fun _ ↦ Fin 4) y t j.castSucc) 0)
              (pairVec (Fin.cons (α := fun _ ↦ Fin 4) y t j.succ) 0) := fun y t ↦ by
      rw [Fin.prod_univ_succ]
      rfl
    simp_rw [hsplit, ← Finset.mul_sum, ih, ← Finset.sum_mul, channel4Kernel_sq_zero_row_sum x₀,
      pow_succ']

/-- Positive-probability realization event `{ω | ∀ k ≤ n, ω (2k + 2) = 0}` corresponding to
revealing `0` at every even position in `{2, 4, ..., 2(n + 1)}`. -/
def evenCtxEvent (n : ℕ) : Set (ℤ → Fin 4) :=
  {ω | ∀ k : Fin (n + 1), ω (2 * (k.1 : ℤ) + 2) = 0}

/-- Index finset `{2, 4, ..., 2(n + 1)}` matching `evenCtxEvent n`. -/
def evenCtxIndices (n : ℕ) : Finset ℤ :=
  (Finset.Icc 1 (n + 1)).image (fun k : ℕ ↦ 2 * (k : ℤ))

/-- Characterizes `evenCtxEvent n` as the cylinder event `coordBlock ω (evenCtxIndices n) = 0`. -/
theorem mem_evenCtxEvent_iff_coordBlock (n : ℕ) (ω : ℤ → Fin 4) :
    ω ∈ evenCtxEvent n ↔
      coordBlock (fun t (η : ℤ → Fin 4) ↦ η t) (evenCtxIndices n) ω = (fun _ ↦ 0) := by
  simp only [evenCtxEvent, evenCtxIndices, Set.mem_ofPred_eq]
  constructor
  · intro h
    funext ⟨i, hi⟩
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
    have hk_icc := Finset.mem_Icc.mp hk
    rw [coordBlock_apply]
    have heq : 2 * (k : ℤ) = 2 * (((k - 1 : ℕ) : ℤ)) + 2 := by omega
    simpa [heq] using h ⟨k - 1, by omega⟩
  · intro h k
    have hk_mem : 2 * (k.1 : ℤ) + 2 ∈ evenCtxIndices n := Finset.mem_image.mpr
      ⟨k.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    simpa [coordBlock_apply] using congrFun h ⟨2 * (k.1 : ℤ) + 2, hk_mem⟩

/-- Measurability of the positive-probability even-position cylinder event `evenCtxEvent n`. -/
lemma measurableSet_evenCtxEvent (n : ℕ) : MeasurableSet (evenCtxEvent n) := by
  have heq : evenCtxEvent n = ⋂ k : Fin (n + 1),
      (fun ω : ℤ → Fin 4 ↦ ω (2 * (k.1 : ℤ) + 2)) ⁻¹' {0} := by
    ext ω; simp [evenCtxEvent]
  rw [heq]
  exact MeasurableSet.iInter fun k ↦ (measurable_pi_apply _) (measurableSet_singleton 0)

private lemma oddTimes_sorted (n : ℕ) :
    (List.ofFn (fun k : Fin (n + 1) ↦ 2 * (k.1 : ℤ) + 1)).SortedLT := by
  rw [List.sortedLT_iff_pairwise, List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.length_ofFn, List.getElem_ofFn] at hi hj ⊢
  omega

private lemma oddTimes_zipProd_eq (n : ℕ) (x₀ : Fin 4) (q : Fin n → Fin 4) :
    let ts := List.ofFn (fun k : Fin (n + 1) ↦ 2 * (k.1 : ℤ) + 1)
    let c : ℤ → (Fin 2 → Fin 4) := fun t ↦
      if ht : ∃ k : Fin (n + 1), 2 * (k.1 : ℤ) + 1 = t then
        pairVec (Fin.cons (α := fun _ ↦ Fin 4) x₀ q (Classical.choose ht)) 0
      else pairVec 0 0
    (ts.zipWith (fun a b ↦ (channel4Kernel ^ (b - a).toNat) (c a) (c b)) ts.tail).prod =
      ∏ j : Fin n,
        (channel4Kernel ^ 2)
          (pairVec (Fin.cons (α := fun _ ↦ Fin 4) x₀ q j.castSucc) 0)
          (pairVec (Fin.cons (α := fun _ ↦ Fin 4) x₀ q j.succ) 0) := by
  classical
  intro ts c
  have hc : ∀ k : Fin (n + 1), c (2 * (k.1 : ℤ) + 1) =
      pairVec (Fin.cons (α := fun _ ↦ Fin 4) x₀ q k) 0 := by
    intro k
    have hex : ∃ m : Fin (n + 1), 2 * (m.1 : ℤ) + 1 = 2 * (k.1 : ℤ) + 1 := ⟨k, rfl⟩
    dsimp only [c]
    rw [dite_eq_left hex]
    have hch : Classical.choose hex = k := Fin.ext (by have := Classical.choose_spec hex; omega)
    rw [hch]
  have hzip : ts.zipWith (fun a b ↦ (channel4Kernel ^ (b - a).toNat) (c a) (c b)) ts.tail =
      List.ofFn (fun j : Fin n ↦
        (channel4Kernel ^ 2)
          (pairVec (Fin.cons (α := fun _ ↦ Fin 4) x₀ q j.castSucc) 0)
          (pairVec (Fin.cons (α := fun _ ↦ Fin 4) x₀ q j.succ) 0)) := by
    refine List.ext_getElem ?_ fun i hi1 hi2 ↦ ?_
    · simp [ts]
    · simp only [List.getElem_zipWith, List.getElem_tail, List.getElem_ofFn, ts]
      rw [hc ⟨i, by simp [ts] at hi1; omega⟩, hc ⟨i + 1, by simp [ts] at hi1; omega⟩]
      have h2 : (2 * ((i + 1 : ℕ) : ℤ) + 1 - (2 * ((i : ℕ) : ℤ) + 1)).toNat = 2 := by omega
      rw [h2]
      rfl
  rw [hzip, List.prod_ofFn]

/-- Exact probability of `{ω | ω 1 = x₀ ∧ ω ∈ evenCtxEvent n}` under `channel4Measure`. -/
theorem channel4_start_even_prob (n : ℕ) (x₀ : Fin 4) :
    channel4Measure.real {ω : ℤ → Fin 4 | ω 1 = x₀ ∧ ω ∈ evenCtxEvent n} =
      channel4Stationary (pairVec x₀ 0) * (1 / 4 : ℝ) ^ n := by
  let S_path := fun (q : Fin n → Fin 4) ↦
    {ω : ℤ → Fin 4 | ∀ k : Fin (n + 1),
      chC (2 * (k.1 : ℤ) + 1) ω = pairVec (Fin.cons (α := fun _ ↦ Fin 4) x₀ q k) 0}
  have hunion : {ω : ℤ → Fin 4 | ω 1 = x₀ ∧ ω ∈ evenCtxEvent n} =
      ⋃ q ∈ (Finset.univ : Finset (Fin n → Fin 4)), S_path q := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion₂, Finset.mem_univ, exists_prop, true_and,
      evenCtxEvent, S_path]
    constructor
    · rintro ⟨hx0, hev⟩
      refine ⟨fun j : Fin n ↦ ω (2 * (j.1 : ℤ) + 3), fun k ↦ funext fun i ↦ ?_⟩
      dsimp only [chC]; rw [contextWindow_apply]
      fin_cases i
      · simp only [Nat.cast_zero, add_zero]
        cases k using Fin.cases with
        | zero => simpa using hx0
        | succ j =>
          simp only [Fin.cons_succ, Fin.val_succ, Nat.cast_add, Nat.cast_one]
          change ω (2 * (j.1 : ℤ) + 3) = pairVec (ω (2 * (j.1 : ℤ) + 3)) 0 0
          rw [pairVec_zero]
      · simpa [show 2 * (k.1 : ℤ) + 1 + 1 = 2 * (k.1 : ℤ) + 2 by ring] using hev k
    · rintro ⟨q, hq⟩
      refine ⟨by simpa [chC, contextWindow_apply] using congrFun (hq 0) 0, fun k ↦ ?_⟩
      simpa [chC, contextWindow_apply, show 2 * (k.1 : ℤ) + 1 + 1 = 2 * (k.1 : ℤ) + 2 by ring]
        using congrFun (hq k) 1
  have hdisj : (↑(Finset.univ : Finset (Fin n → Fin 4)) : Set (Fin n → Fin 4)).PairwiseDisjoint
      S_path := by
    intro q₁ _ q₂ _ hne
    dsimp only [Function.onFun, S_path]
    rw [Set.disjoint_left]
    intro ω h1 h2
    exact hne (funext fun j ↦ by
      have h := congrFun ((h1 j.succ).symm.trans (h2 j.succ)) 0
      simpa using h)
  have hm : ∀ q ∈ (Finset.univ : Finset (Fin n → Fin 4)), MeasurableSet (S_path q) := fun q _ ↦ by
    have heq : S_path q = ⋂ k : Fin (n + 1),
        (chC (2 * (k.1 : ℤ) + 1)) ⁻¹'
          {pairVec (Fin.cons (α := fun _ ↦ Fin 4) x₀ q k) 0} := by
      ext ω; simp [S_path]
    rw [heq]
    exact MeasurableSet.iInter fun k ↦ measurable_chC _ (measurableSet_singleton _)
  rw [hunion, measureReal_biUnion_finset hdisj hm]
  have hterm : ∀ q : Fin n → Fin 4,
      channel4Measure.real (S_path q) =
        channel4Stationary (pairVec x₀ 0) * ∏ j : Fin n,
          (channel4Kernel ^ 2)
            (pairVec (Fin.cons (α := fun _ ↦ Fin 4) x₀ q j.castSucc) 0)
            (pairVec (Fin.cons (α := fun _ ↦ Fin 4) x₀ q j.succ) 0) := by
    intro q
    classical
    let ts := List.ofFn (fun k : Fin (n + 1) ↦ 2 * (k.1 : ℤ) + 1)
    let c : ℤ → (Fin 2 → Fin 4) := fun t ↦
      if ht : ∃ k : Fin (n + 1), 2 * (k.1 : ℤ) + 1 = t then
        pairVec (Fin.cons (α := fun _ ↦ Fin 4) x₀ q (Classical.choose ht)) 0
      else pairVec 0 0
    have hc : ∀ k : Fin (n + 1), c (2 * (k.1 : ℤ) + 1) =
        pairVec (Fin.cons (α := fun _ ↦ Fin 4) x₀ q k) 0 := by
      intro k
      have hex : ∃ m : Fin (n + 1), 2 * (m.1 : ℤ) + 1 = 2 * (k.1 : ℤ) + 1 := ⟨k, rfl⟩
      dsimp only [c]; rw [dite_eq_left hex]
      have hch : Classical.choose hex = k := Fin.ext (by have := Classical.choose_spec hex; omega)
      rw [hch]
    have hc0 : c 1 = pairVec x₀ 0 := by simpa using hc 0
    have hts_eq : 1 :: ts.tail = ts := by simp [ts, List.ofFn_succ]
    have hset : S_path q = {ω | ∀ t ∈ 1 :: ts.tail, chC t ω = c t} := by
      rw [hts_eq]
      ext ω
      simp only [S_path, Set.mem_ofPred_eq, ts, List.mem_ofFn]
      constructor
      · intro h t ⟨k, hk⟩; subst hk; rw [hc k]; exact h k
      · intro h k; rw [← hc k]; exact h _ ⟨k, rfl⟩
    have hsort : (1 :: ts.tail).SortedLT := by rw [hts_eq]; exact oddTimes_sorted n
    rw [hset, prob_list_eq channel4Kernel_isStochasticMatrix channel4Stationary_isProbDist
      channel4Stationary_isStationary measurable_chC hasLaw_chC c hsort,
      hc0, hts_eq, oddTimes_zipProd_eq n x₀ q]
  simp_rw [hterm, ← Finset.mul_sum, channel4_path_sum n x₀]

/-- Exact probability of the revealed even-context event `evenCtxEvent n`. -/
theorem channel4_even_prob (n : ℕ) :
    channel4Measure.real (evenCtxEvent n) =
      (∑ x₀ : Fin 4, channel4Stationary (pairVec x₀ 0)) * (1 / 4 : ℝ) ^ n := by
  have hunion : evenCtxEvent n =
      ⋃ x₀ ∈ (Finset.univ : Finset (Fin 4)),
        {ω : ℤ → Fin 4 | ω 1 = x₀ ∧ ω ∈ evenCtxEvent n} := by
    ext ω; simp [evenCtxEvent]
  have hdisj : (↑(Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint
      (fun x₀ ↦ {ω : ℤ → Fin 4 | ω 1 = x₀ ∧ ω ∈ evenCtxEvent n}) := by
    intro a₁ _ a₂ _ hne
    dsimp only [Function.onFun]; rw [Set.disjoint_left]
    intro ω h1 h2; exact hne (h1.1.symm.trans h2.1)
  have hm : ∀ x₀ ∈ (Finset.univ : Finset (Fin 4)),
      MeasurableSet {ω : ℤ → Fin 4 | ω 1 = x₀ ∧ ω ∈ evenCtxEvent n} := fun x₀ _ ↦ by
    have heq : {ω : ℤ → Fin 4 | ω 1 = x₀ ∧ ω ∈ evenCtxEvent n} =
        ((fun ω : ℤ → Fin 4 ↦ ω 1) ⁻¹' {x₀}) ∩ evenCtxEvent n := by ext ω; simp
    rw [heq]
    exact (measurable_pi_apply (1 : ℤ) (measurableSet_singleton x₀)).inter
      (measurableSet_evenCtxEvent n)
  rw [hunion, measureReal_biUnion_finset hdisj hm]
  simp_rw [channel4_start_even_prob n, ← Finset.sum_mul]

/-- Zero-probability law for mismatched terminal bit `ω (2n + 3) ≠ a` on `evenCtxEvent n`
when `a ∈ {1, 2}`. -/
theorem channel4_bad_end_prob (n : ℕ) {a b : Fin 4} (ha : a = 1 ∨ a = 2) (hne : b ≠ a) :
    channel4Measure.real
        {ω : ℤ → Fin 4 | ω 1 = a ∧ ω ∈ evenCtxEvent n ∧ ω (2 * (n : ℤ) + 3) = b} = 0 := by
  let S_path := fun (q : Fin n → Fin 4) ↦
    {ω : ℤ → Fin 4 |
      (∀ k : Fin (n + 1), chC (2 * (k.1 : ℤ) + 1) ω =
          pairVec (Fin.cons (α := fun _ ↦ Fin 4) a q k) 0) ∧
        chC (2 * (n : ℤ) + 2) ω = pairVec 0 b}
  have hunion :
      {ω : ℤ → Fin 4 | ω 1 = a ∧ ω ∈ evenCtxEvent n ∧ ω (2 * (n : ℤ) + 3) = b} =
        ⋃ q ∈ (Finset.univ : Finset (Fin n → Fin 4)), S_path q := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion₂, Finset.mem_univ, exists_prop, true_and,
      evenCtxEvent, S_path]
    constructor
    · rintro ⟨ha1, hev, hb⟩
      refine ⟨fun j : Fin n ↦ ω (2 * (j.1 : ℤ) + 3), ⟨fun k ↦ funext fun i ↦ ?_,
        funext fun i ↦ ?_⟩⟩
      · dsimp only [chC]; rw [contextWindow_apply]
        fin_cases i
        · cases k using Fin.cases with
          | zero => simpa using ha1
          | succ j =>
            simp only [Fin.cons_succ, Fin.val_succ, Nat.cast_add, Nat.cast_one]
            change ω (2 * (j.1 : ℤ) + 3) = pairVec (ω (2 * (j.1 : ℤ) + 3)) 0 0
            rw [pairVec_zero]
        · simpa [show 2 * (k.1 : ℤ) + 1 + 1 = 2 * (k.1 : ℤ) + 2 by ring] using hev k
      · dsimp only [chC]; rw [contextWindow_apply]
        fin_cases i
        · simpa using hev ⟨n, Nat.lt_succ_self n⟩
        · simpa [show 2 * (n : ℤ) + 2 + 1 = 2 * (n : ℤ) + 3 by ring] using hb
    · rintro ⟨q, ⟨hq, hlast⟩⟩
      refine ⟨by simpa [chC, contextWindow_apply] using congrFun (hq 0) 0,
        fun k ↦ by
          simpa [chC, contextWindow_apply, show 2 * (k.1 : ℤ) + 1 + 1 = 2 * (k.1 : ℤ) + 2 by ring]
            using congrFun (hq k) 1,
        by
          simpa [chC, contextWindow_apply, show 2 * (n : ℤ) + 2 + 1 = 2 * (n : ℤ) + 3 by ring]
            using congrFun hlast 1⟩
  have hdisj : (↑(Finset.univ : Finset (Fin n → Fin 4)) : Set (Fin n → Fin 4)).PairwiseDisjoint
      S_path := by
    intro q₁ _ q₂ _ hne_q
    dsimp only [Function.onFun, S_path]; rw [Set.disjoint_left]
    intro ω h1 h2
    exact hne_q (funext fun j ↦ by
      have h := congrFun ((h1.1 j.succ).symm.trans (h2.1 j.succ)) 0
      simpa using h)
  have hm : ∀ q ∈ (Finset.univ : Finset (Fin n → Fin 4)), MeasurableSet (S_path q) := fun q _ ↦ by
    have heq : S_path q =
        (⋂ k : Fin (n + 1), (chC (2 * (k.1 : ℤ) + 1)) ⁻¹'
            {pairVec (Fin.cons (α := fun _ ↦ Fin 4) a q k) 0}) ∩
          ((chC (2 * (n : ℤ) + 2)) ⁻¹' {pairVec 0 b}) := by
      ext ω; simp [S_path]
    rw [heq]
    exact (MeasurableSet.iInter fun k ↦ measurable_chC _ (measurableSet_singleton _)).inter
      (measurable_chC _ (measurableSet_singleton _))
  rw [hunion, measureReal_biUnion_finset hdisj hm]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  classical
  let ts0 := List.ofFn (fun k : Fin (n + 1) ↦ 2 * (k.1 : ℤ) + 1)
  let ts := ts0 ++ [2 * (n : ℤ) + 2]
  let c : ℤ → (Fin 2 → Fin 4) := fun t ↦
    if t = 2 * (n : ℤ) + 2 then pairVec 0 b
    else if ht : ∃ k : Fin (n + 1), 2 * (k.1 : ℤ) + 1 = t then
      pairVec (Fin.cons (α := fun _ ↦ Fin 4) a q (Classical.choose ht)) 0
    else pairVec 0 0
  have hc_odd : ∀ k : Fin (n + 1),
      c (2 * (k.1 : ℤ) + 1) = pairVec (Fin.cons (α := fun _ ↦ Fin 4) a q k) 0 := by
    intro k
    have hnot : (2 * (k.1 : ℤ) + 1) ≠ 2 * (n : ℤ) + 2 := by omega
    have hex : ∃ m : Fin (n + 1), 2 * (m.1 : ℤ) + 1 = 2 * (k.1 : ℤ) + 1 := ⟨k, rfl⟩
    dsimp only [c]; rw [ite_eq_right hnot, dite_eq_left hex]
    have hch : Classical.choose hex = k := Fin.ext (by have := Classical.choose_spec hex; omega)
    rw [hch]
  have hc_last : c (2 * (n : ℤ) + 2) = pairVec 0 b := by dsimp [c]; simp
  have hts_eq : 1 :: ts.tail = ts := by simp [ts, ts0, List.ofFn_succ]
  have hset : S_path q = {ω | ∀ t ∈ 1 :: ts.tail, chC t ω = c t} := by
    rw [hts_eq]
    ext ω
    simp only [S_path, Set.mem_ofPred_eq, ts, List.mem_append, List.mem_singleton, ts0,
      List.mem_ofFn]
    constructor
    · rintro ⟨hq, hlast⟩ t (⟨k, rfl⟩ | rfl)
      · rw [hc_odd k]; exact hq k
      · rw [hc_last]; exact hlast
    · intro h
      exact ⟨fun k ↦ by rw [← hc_odd k]; exact h _ (Or.inl ⟨k, rfl⟩),
        by rw [← hc_last]; exact h _ (Or.inr rfl)⟩
  have hsort : (1 :: ts.tail).SortedLT := by
    rw [hts_eq, List.sortedLT_iff_pairwise, List.pairwise_append]
    refine ⟨List.sortedLT_iff_pairwise.mp (oddTimes_sorted n), List.pairwise_singleton _ _, ?_⟩
    intro t ht y hy
    rw [List.mem_ofFn] at ht
    rw [List.mem_singleton] at hy
    obtain ⟨k, rfl⟩ := ht
    subst hy
    omega
  rw [hset, prob_list_eq channel4Kernel_isStochasticMatrix channel4Stationary_isProbDist
    channel4Stationary_isStationary measurable_chC hasLaw_chC c hsort, hts_eq]
  have hget_odd : ∀ (m : ℕ) (hm : m < n + 1) (hlen : m < ts.length),
      ts[m]'hlen = 2 * (m : ℤ) + 1 := fun m hm _ ↦ by
    dsimp only [ts, ts0]
    rw [List.getElem_append_left (by simp [hm]), List.getElem_ofFn]
  have hget_last : ∀ (hlen : n + 1 < ts.length), ts[n + 1]'hlen = 2 * (n : ℤ) + 2 :=
    fun _ ↦ by dsimp only [ts, ts0]; rw [List.getElem_append_right (by simp)]; simp
  have hzip_prod :
      (ts.zipWith (fun u v ↦ (channel4Kernel ^ (v - u).toNat) (c u) (c v)) ts.tail).prod = 0 := by
    by_cases hall : ∀ j : Fin (n + 1), Fin.cons (α := fun _ ↦ Fin 4) a q j = a
    · have hzip_mem :
          (channel4Kernel ^ (1 : ℕ)) (pairVec a 0) (pairVec 0 b) ∈
            ts.zipWith (fun u v ↦ (channel4Kernel ^ (v - u).toNat) (c u) (c v)) ts.tail := by
        have hidx : n < (ts.zipWith (fun u v ↦
            (channel4Kernel ^ (v - u).toNat) (c u) (c v)) ts.tail).length := by
          simp [ts, ts0]
        refine List.mem_iff_getElem.mpr ⟨n, hidx, ?_⟩
        rw [List.getElem_zipWith, List.getElem_tail,
          hget_odd n (Nat.lt_succ_self n), hget_last,
          show 2 * (n : ℤ) + 1 = 2 * ((⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).1 : ℤ) + 1 by rfl,
          hc_odd ⟨n, Nat.lt_succ_self n⟩, hall ⟨n, Nat.lt_succ_self n⟩, hc_last]
        have h1 : (2 * (n : ℤ) + 2 -
            (2 * ((⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).1 : ℤ) + 1)).toNat = 1 := by
          dsimp; omega
        rw [h1]
      have hT0 : (channel4Kernel ^ (1 : ℕ)) (pairVec a 0) (pairVec 0 b) = 0 := by
        rw [pow_one]
        rcases ha with rfl | rfl <;> simp [channel4Kernel, hne]
      exact List.prod_eq_zero (hT0 ▸ hzip_mem)
    · push Not at hall
      obtain ⟨j₀, hj₀⟩ := hall
      have hbad : ∃ j : Fin n, Fin.cons (α := fun _ ↦ Fin 4) a q j.castSucc = a ∧
          Fin.cons (α := fun _ ↦ Fin 4) a q j.succ ≠ a := by
        by_contra hnone
        push Not at hnone
        have hind : ∀ (m : ℕ) (hm : m < n + 1),
            Fin.cons (α := fun _ ↦ Fin 4) a q ⟨m, hm⟩ = a := by
          intro m
          induction m with
          | zero => intro hm; rfl
          | succ m ih => intro hm; exact hnone ⟨m, by omega⟩ (ih (by omega))
        exact hj₀ (hind j₀.1 j₀.2)
      obtain ⟨j, hj1, hj2⟩ := hbad
      have hidx : j.1 < (ts.zipWith (fun u v ↦
          (channel4Kernel ^ (v - u).toNat) (c u) (c v)) ts.tail).length := by
        simp [ts, ts0]
      have hzero : (channel4Kernel ^ 2) (pairVec a 0)
          (pairVec (Fin.cons (α := fun _ ↦ Fin 4) a q j.succ) 0) = 0 := by
        by_contra hnz
        exact hj2 (channel4_sq_special ha hnz)
      have hmem : (0 : ℝ) ∈
          ts.zipWith (fun u v ↦ (channel4Kernel ^ (v - u).toNat) (c u) (c v)) ts.tail := by
        refine List.mem_iff_getElem.mpr ⟨j.1, hidx, ?_⟩
        rw [List.getElem_zipWith, List.getElem_tail,
          hget_odd j.1 (by omega), hget_odd (j.1 + 1) (by omega),
          show (j.1 : ℤ) = (j.castSucc.1 : ℤ) from rfl, hc_odd j.castSucc, hj1,
          show ((j.1 + 1 : ℕ) : ℤ) = (j.succ.1 : ℤ) from rfl, hc_odd j.succ]
        have h2 : (2 * (j.succ.1 : ℤ) + 1 - (2 * (j.castSucc.1 : ℤ) + 1)).toNat = 2 := by
          simp; omega
        rw [h2]
        exact hzero
      exact List.prod_eq_zero hmem
  rw [hzip_prod, mul_zero]

/-- Exact persistent-channel probability `P(X_1 = a, ω ∈ evenCtxEvent n, X_{2n+3} = a)`
when `a ∈ {1, 2}`. -/
theorem channel4_good_end_prob (n : ℕ) {a : Fin 4} (ha : a = 1 ∨ a = 2) :
    channel4Measure.real
        {ω : ℤ → Fin 4 | ω 1 = a ∧ ω ∈ evenCtxEvent n ∧ ω (2 * (n : ℤ) + 3) = a} =
      channel4Stationary (pairVec a 0) * (1 / 4 : ℝ) ^ n := by
  have hunion : {ω : ℤ → Fin 4 | ω 1 = a ∧ ω ∈ evenCtxEvent n} =
      ⋃ b ∈ (Finset.univ : Finset (Fin 4)),
        {ω : ℤ → Fin 4 | ω 1 = a ∧ ω ∈ evenCtxEvent n ∧ ω (2 * (n : ℤ) + 3) = b} := by
    ext ω; simp
  have hdisj : (↑(Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint
      (fun b ↦ {ω : ℤ → Fin 4 | ω 1 = a ∧ ω ∈ evenCtxEvent n ∧ ω (2 * (n : ℤ) + 3) = b}) := by
    intro b₁ _ b₂ _ hne
    dsimp only [Function.onFun]; rw [Set.disjoint_left]
    intro ω h1 h2; exact hne (h1.2.2.symm.trans h2.2.2)
  have hm : ∀ b ∈ (Finset.univ : Finset (Fin 4)), MeasurableSet
      {ω : ℤ → Fin 4 | ω 1 = a ∧ ω ∈ evenCtxEvent n ∧ ω (2 * (n : ℤ) + 3) = b} := fun b _ ↦ by
    have heq : {ω : ℤ → Fin 4 | ω 1 = a ∧ ω ∈ evenCtxEvent n ∧ ω (2 * (n : ℤ) + 3) = b} =
        ((fun ω : ℤ → Fin 4 ↦ ω 1) ⁻¹' {a}) ∩ (evenCtxEvent n ∩
          ((fun ω : ℤ → Fin 4 ↦ ω (2 * (n : ℤ) + 3)) ⁻¹' {b})) := by
      ext ω; simp
    rw [heq]
    exact (measurable_pi_apply (1 : ℤ) (measurableSet_singleton a)).inter
      ((measurableSet_evenCtxEvent n).inter
        (measurable_pi_apply (2 * (n : ℤ) + 3) (measurableSet_singleton b)))
  have hsum :
      channel4Measure.real {ω : ℤ → Fin 4 | ω 1 = a ∧ ω ∈ evenCtxEvent n} =
        ∑ b : Fin 4, channel4Measure.real
          {ω : ℤ → Fin 4 | ω 1 = a ∧ ω ∈ evenCtxEvent n ∧ ω (2 * (n : ℤ) + 3) = b} := by
    rw [hunion, measureReal_biUnion_finset hdisj hm]
  rw [channel4_start_even_prob n a] at hsum
  have hsingle : (∑ b : Fin 4, channel4Measure.real
      {ω : ℤ → Fin 4 | ω 1 = a ∧ ω ∈ evenCtxEvent n ∧ ω (2 * (n : ℤ) + 3) = b}) =
      channel4Measure.real
        {ω : ℤ → Fin 4 | ω 1 = a ∧ ω ∈ evenCtxEvent n ∧ ω (2 * (n : ℤ) + 3) = a} := by
    rw [Finset.sum_eq_single a]
    · intro b _ hb; exact channel4_bad_end_prob n ha hb
    · intro h; exact False.elim (h (Finset.mem_univ a))
  rw [hsingle] at hsum
  exact hsum.symm

end Papers.arxiv_2506_19037
