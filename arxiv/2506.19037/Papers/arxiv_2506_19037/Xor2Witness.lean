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

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.MarkovChain
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Papers.arxiv_2506_19037.FastMixingMI
public import Papers.arxiv_2506_19037.MarkovMixingLaw
public import Papers.arxiv_2506_19037.NonVacuityWitness

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Papers.arxiv_2506_19037.PlannerObjective
import TauCeti.Probability.Kernel.Matrix.Basic

/-!
# Order-2 `Bool × Bool` XOR2 VLMC Witness for Masked-Sequence Context Analysis

Constructs the stationary, primitive (exact 4-step mixing, `T ^ 4 ≡ 1 / 16`), order-2 (`L = 2`)
VLMC `xor2VLMCMeasure` over `Bool × Bool`, where `X_t = (A_t, B_t)` with `A_t ~ Unif(Bool)` i.i.d.
and `B_t = Bool.xor B_{t-2} A_{t-1}`. Proves exact conditional entropies for `I_n = {3, 2n + 3}`
conditioned on the disjoint masked-sequence context `U_n = U₀ ∪ {4, 6, ..., 2n + 2}`
(`U₀ ⊆ (-∞, 0]`, `n ≥ 1`) for use in `ErrataWitnesses.lean`.

## Main declarations

- `xor2Transition`, `xor2Stationary`, `xor2VLMCMeasure`: stochastic kernel, stationary
  distribution, and bi-infinite fast-mixing VLMC law.
- `xor2Transition_pow_four_eq`, `xor2Transition_isPrimitive`, `isFastMixingVLMC_xor2VLMCMeasure`.
- `xor2_condEntropies_eq`: exact joint (`3 log 2`) and single-site (`2 log 2`) conditional entropies
  for `I_n = {3, 2n + 3}` given `coordBlock X U_n`.
-/

public section

namespace Papers.arxiv_2506_19037

open MeasureTheory ProbabilityTheory InformationTheory TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal

/-- Order-2 (`L = 2`) VLMC transition matrix over `Bool × Bool`: at each step, `A_t` is uniform
i.i.d. `Bool` and `B_t = Bool.xor B_{t-2} A_{t-1}`. -/
noncomputable def xor2Transition : Matrix (Fin 2 → Bool × Bool) (Fin 2 → Bool × Bool) ℝ :=
  Matrix.of fun c c' ↦
    if c' 0 = c 1 ∧ (c' 1).2 = Bool.xor (c 0).2 (c 1).1 then 1 / 2 else 0

/-- Uniform stationary distribution `1 / 16` on `Fin 2 → Bool × Bool`. -/
noncomputable def xor2Stationary : (Fin 2 → Bool × Bool) → ℝ := fun _ ↦ 1 / 16

/-- `xor2Transition` is row-stochastic. -/
theorem xor2Transition_isStochasticMatrix : IsStochasticMatrix xor2Transition := by
  refine ⟨fun _ _ ↦ by dsimp [xor2Transition]; split_ifs <;> norm_num, fun c ↦ ?_⟩
  rw [sum_finTwoArrow]
  rw [Finset.sum_eq_single (c 1)
    (fun x _ hx ↦ Finset.sum_eq_zero fun y _ ↦ by
      dsimp [xor2Transition]
      rw [ite_eq_right (fun h ↦ absurd (by simpa [pairVec_zero] using h.1) hx)])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [xor2Transition, Matrix.of_apply, pairVec_zero, pairVec_one, true_and]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  cases Bool.xor (c 0).2 (c 1).1 <;> norm_num

/-- `xor2Stationary` is a probability distribution on `Fin 2 → Bool × Bool`. -/
theorem xor2Stationary_isProbDist : IsProbDist xor2Stationary := by
  refine ⟨fun _ ↦ by norm_num [xor2Stationary], ?_⟩
  simp [xor2Stationary]

/-- `xor2Stationary` is stationary for `xor2Transition`. -/
theorem xor2Stationary_isStationary :
    IsStationaryMeasure xor2Transition xor2Stationary := by
  ext c'
  dsimp [Matrix.vecMul, dotProduct]
  rw [sum_finTwoArrow]
  have hswap : ∀ x₀ : Bool × Bool, ∑ x₁ : Bool × Bool,
      xor2Stationary (pairVec x₀ x₁) * xor2Transition (pairVec x₀ x₁) c' =
        xor2Stationary (pairVec x₀ (c' 0)) * xor2Transition (pairVec x₀ (c' 0)) c' := by
    intro x₀
    refine Finset.sum_eq_single (c' 0) (fun x₁ _ hx ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
    dsimp [xor2Transition]
    rw [ite_eq_right (fun h ↦ absurd (by simpa [pairVec_one] using h.1.symm) hx), mul_zero]
  simp_rw [hswap]
  rw [Fintype.sum_prod_type]
  simp only [xor2Stationary, xor2Transition, Matrix.of_apply, pairVec_zero, pairVec_one,
    true_and, Fintype.sum_bool]
  cases (c' 1).2 <;> cases (c' 0).1 <;> norm_num

private lemma xor2Transition_pow_two_eq (c w : Fin 2 → Bool × Bool) :
    (xor2Transition ^ 2) c w =
      if (w 0).2 = Bool.xor (c 0).2 (c 1).1 ∧ (w 1).2 = Bool.xor (c 1).2 (w 0).1 then
        1 / 4
      else 0 := by
  rw [sq, Matrix.mul_apply]
  rw [Finset.sum_eq_single (pairVec (c 1) (w 0))
    (fun m _ hm ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)]
  · simp only [xor2Transition, Matrix.of_apply, pairVec_zero, pairVec_one, true_and]
    by_cases h1 : (w 0).2 = Bool.xor (c 0).2 (c 1).1 <;>
      by_cases h2 : (w 1).2 = Bool.xor (c 1).2 (w 0).1 <;>
      simp [h1, h2]; norm_num
  · by_cases h0 : m 0 = c 1
    · by_cases h1 : m 1 = w 0
      · exact False.elim (hm (funext fun i ↦ by
          fin_cases i
          · simpa [pairVec_zero] using h0
          · simpa [pairVec_one] using h1))
      · dsimp [xor2Transition]
        rw [ite_eq_right (show ¬ (w 0 = m 1 ∧ (w 1).2 = Bool.xor (m 0).2 (m 1).1)
          from fun h ↦ absurd h.1.symm h1), mul_zero]
    · dsimp [xor2Transition]
      rw [ite_eq_right (fun h ↦ absurd h.1 h0), zero_mul]

/-- Every entry of `xor2Transition ^ 4` equals `1 / 16`. -/
theorem xor2Transition_pow_four_eq (c c'' : Fin 2 → Bool × Bool) :
    (xor2Transition ^ 4) c c'' = 1 / 16 := by
  rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, Matrix.mul_apply]
  let b₂ : Bool := Bool.xor (c 0).2 (c 1).1
  let a₃ : Bool := Bool.xor (c'' 0).2 b₂
  let b₃ : Bool := Bool.xor (c'' 1).2 (c'' 0).1
  let a₂ : Bool := Bool.xor b₃ (c 1).2
  let w₀ : Fin 2 → Bool × Bool := pairVec (a₂, b₂) (a₃, b₃)
  rw [Finset.sum_eq_single w₀]
  · simp only [xor2Transition_pow_two_eq, w₀, pairVec_zero, pairVec_one]
    have h1 : b₂ = Bool.xor (c 0).2 (c 1).1 := rfl
    have h2 : b₃ = Bool.xor (c 1).2 a₂ := by
      dsimp [a₂]; cases b₃ <;> cases (c 1).2 <;> rfl
    have h3 : (c'' 0).2 = Bool.xor b₂ a₃ := by
      dsimp [a₃, b₂]; cases (c'' 0).2 <;> cases (c 0).2 <;> cases (c 1).1 <;> rfl
    have h4 : (c'' 1).2 = Bool.xor b₃ (c'' 0).1 := by
      dsimp [b₃]; cases (c'' 1).2 <;> cases (c'' 0).1 <;> rfl
    rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left ⟨h3, h4⟩]
    norm_num
  · intro w _ hw
    by_cases hA : (w 0).2 = Bool.xor (c 0).2 (c 1).1 ∧ (w 1).2 = Bool.xor (c 1).2 (w 0).1
    · by_cases hB : (c'' 0).2 = Bool.xor (w 0).2 (w 1).1 ∧
          (c'' 1).2 = Bool.xor (w 1).2 (c'' 0).1
      · exfalso; apply hw; funext i; fin_cases i
        · simp only [w₀, Fin.zero_eta, Fin.isValue, pairVec_zero]
          ext
          · have hA2 := hA.2; have hB2 := hB.2
            dsimp [a₂, b₃]
            rw [hA2] at hB2
            cases e1 : (w 0).1 <;> cases e2 : (c 1).2 <;>
              cases e3 : (c'' 1).2 <;> cases e4 : (c'' 0).1 <;>
              simp only [e1, e2, e3, e4] at hB2 ⊢ <;>
              first | rfl | exact absurd hB2 (by decide)
          · exact hA.1
        · simp only [w₀, Fin.mk_one, Fin.isValue, pairVec_one]
          ext
          · have hA1 := hA.1; have hB1 := hB.1
            dsimp [a₃, b₂]
            rw [hA1] at hB1
            cases e1 : (w 1).1 <;> cases e2 : (c 0).2 <;>
              cases e3 : (c 1).1 <;> cases e4 : (c'' 0).2 <;>
              simp only [e1, e2, e3, e4] at hB1 ⊢ <;>
              first | rfl | exact absurd hB1 (by decide)
          · have hB2 := hB.2
            dsimp [b₃]
            cases e1 : (w 1).2 <;> cases e2 : (c'' 1).2 <;> cases e3 : (c'' 0).1 <;>
              simp only [e1, e2, e3] at hB2 ⊢ <;>
              first | rfl | exact absurd hB2 (by decide)
      · rw [xor2Transition_pow_two_eq w c'', ite_eq_right hB, mul_zero]
    · rw [xor2Transition_pow_two_eq c w, ite_eq_right hA, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `xor2Transition` is primitive (`IsPrimitive` with exponent `4`). -/
theorem xor2Transition_isPrimitive : xor2Transition.IsPrimitive :=
  ⟨xor2Transition_isStochasticMatrix.1, ⟨4, by decide, fun c c' ↦ by
    rw [xor2Transition_pow_four_eq c c']; norm_num⟩⟩

/-- Canonical bi-infinite measure on `ℤ → Bool × Bool` for the order-2 XOR2 VLMC (`L = 2`). -/
noncomputable def xor2VLMCMeasure : Measure (ℤ → Bool × Bool) :=
  stationaryZWordLaw (by decide : 1 ≤ 2) xor2Transition xor2Transition_isStochasticMatrix
    xor2Stationary xor2Stationary_isProbDist xor2Stationary_isStationary

/-- `xor2VLMCMeasure` is a probability measure on `ℤ → Bool × Bool`. -/
instance isProbabilityMeasure_xor2VLMCMeasure : IsProbabilityMeasure xor2VLMCMeasure :=
  isProbabilityMeasure_stationaryZWordLaw (by decide : 1 ≤ 2) xor2Transition
    xor2Transition_isStochasticMatrix xor2Stationary xor2Stationary_isProbDist
    xor2Stationary_isStationary

/-- `xor2VLMCMeasure` satisfies the fast-mixing order-2 VLMC hypothesis `IsFastMixingVLMC`. -/
theorem isFastMixingVLMC_xor2VLMCMeasure :
    IsFastMixingVLMC (fun t (ω : ℤ → Bool × Bool) ↦ ω t) xor2VLMCMeasure 2 :=
  isFastMixingVLMC_stationaryZWordLaw (by decide : 1 ≤ 2) xor2Transition
    xor2Transition_isStochasticMatrix
    ((Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic xor2Transition).mp
      xor2Transition_isPrimitive).1
    ((Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic xor2Transition).mp
      xor2Transition_isPrimitive).2
    xor2Stationary xor2Stationary_isProbDist xor2Stationary_isStationary
    (fun c c' hne r hr ↦ by
      have hr0 : r = 0 := by omega
      subst hr0
      dsimp [xor2Transition] at hne
      by_contra h0
      exact hne (ite_eq_right (fun h ↦ h0 h.1)))

private noncomputable def xor2C : ℤ → (ℤ → Bool × Bool) → (Fin 2 → Bool × Bool) :=
  contextWindow (fun t ω ↦ ω t) 2

private lemma measurable_xor2C (s : ℤ) : Measurable (xor2C s) :=
  measurable_contextWindow measurable_pi_apply 2 s

private lemma hasLaw_xor2C (t₀ : ℤ) :
    HasLaw (fun (ω : ℤ → Bool × Bool) (n : ℕ) ↦ xor2C (t₀ + (n : ℤ)) ω)
      (markovChainLaw xor2Stationary_isProbDist.toPMF.toMeasure
        (Matrix.rowStochastic.toKernel xor2Transition_isStochasticMatrix.toRowStochastic))
      xor2VLMCMeasure :=
  hasLaw_contextWindow_stationaryZWordLaw (by decide : 1 ≤ 2) xor2Transition
    xor2Transition_isStochasticMatrix xor2Stationary xor2Stationary_isProbDist
    xor2Stationary_isStationary (fun c c' hne r hr ↦ by
      have hr0 : r = 0 := by omega
      subst hr0
      dsimp [xor2Transition] at hne
      by_contra h0
      exact hne (ite_eq_right (fun h ↦ h0 h.1))) t₀

private def ValidWord (M : ℕ) (x : Fin (M + 2) → Bool × Bool) : Prop :=
  ∀ k : Fin M, (x ⟨k.1 + 2, by omega⟩).2 =
    Bool.xor (x ⟨k.1, by omega⟩).2 (x ⟨k.1 + 1, by omega⟩).1

private instance decidableValidWord (M : ℕ) (x : Fin (M + 2) → Bool × Bool) :
    Decidable (ValidWord M x) :=
  inferInstanceAs (Decidable (∀ k : Fin M, (x ⟨k.1 + 2, by omega⟩).2 =
    Bool.xor (x ⟨k.1, by omega⟩).2 (x ⟨k.1 + 1, by omega⟩).1))

private lemma zipWith_prod_ofFn_add (M : ℕ) (f : ℤ → ℤ → ℝ) :
    ∀ t₀ : ℤ,
      ((List.ofFn fun k : Fin (M + 1) ↦ t₀ + (k.1 : ℤ)).zipWith f
        (List.ofFn fun k : Fin M ↦ t₀ + ((k.1 + 1 : ℕ) : ℤ))).prod =
        ∏ k : Fin M, f (t₀ + (k.1 : ℤ)) (t₀ + ((k.1 + 1 : ℕ) : ℤ)) := by
  induction M with
  | zero => intro t₀; simp
  | succ M ih =>
    intro t₀
    have ha : (List.ofFn fun k : Fin (M + 1 + 1) ↦ t₀ + (k.1 : ℤ)) =
        t₀ :: List.ofFn fun k : Fin (M + 1) ↦ (t₀ + 1) + (k.1 : ℤ) := by
      rw [List.ofFn_succ]
      simp only [Fin.val_zero, Nat.cast_zero, add_zero, Fin.val_succ]
      congr 1; exact congrArg List.ofFn (funext fun k ↦ by push_cast; ring)
    have hb : (List.ofFn fun k : Fin (M + 1) ↦ t₀ + ((k.1 + 1 : ℕ) : ℤ)) =
        (t₀ + 1) :: List.ofFn fun k : Fin M ↦ (t₀ + 1) + ((k.1 + 1 : ℕ) : ℤ) := by
      rw [List.ofFn_succ]
      simp only [Fin.val_zero, zero_add, Nat.cast_one, Fin.val_succ]
      congr 1; exact congrArg List.ofFn (funext fun k ↦ by push_cast; ring)
    rw [ha, hb, List.zipWith_cons_cons, List.prod_cons, Fin.prod_univ_succ, ih (t₀ + 1)]
    simp only [Fin.val_zero, Nat.cast_zero, add_zero, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    congr 1 <;> [ring; (push_cast; ring)]

private lemma xor2_word_prob (t₀ : ℤ) (M : ℕ) (x : Fin (M + 2) → Bool × Bool) :
    xor2VLMCMeasure.real
        {ω : ℤ → Bool × Bool | ∀ j : Fin (M + 2), ω (t₀ + (j.1 : ℤ)) = x j} =
      if ValidWord M x then (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ M else 0 := by
  classical
  let ts : List ℤ := List.ofFn fun k : Fin (M + 1) ↦ t₀ + (k.1 : ℤ)
  let c : ℤ → (Fin 2 → Bool × Bool) := fun t ↦
    if ht : ∃ k : Fin (M + 1), t₀ + (k.1 : ℤ) = t then
      let k := Classical.choose ht
      pairVec (x ⟨k.1, by omega⟩) (x ⟨k.1 + 1, by omega⟩)
    else pairVec (false, false) (false, false)
  have hc : ∀ k : Fin (M + 1), c (t₀ + (k.1 : ℤ)) =
      pairVec (x ⟨k.1, by omega⟩) (x ⟨k.1 + 1, by omega⟩) := by
    intro k
    have hex : ∃ m : Fin (M + 1), t₀ + (m.1 : ℤ) = t₀ + (k.1 : ℤ) := ⟨k, rfl⟩
    dsimp only [c]; rw [dite_eq_left hex]
    have hch : (Classical.choose hex).1 = k.1 := by have := Classical.choose_spec hex; omega
    congr 1 <;> exact congrArg x (Fin.ext (by dsimp; omega))
  have hts_eq : t₀ :: ts.tail = ts := by
    simp only [ts, List.ofFn_succ, Fin.val_zero, Nat.cast_zero, add_zero, List.tail_cons]
  have hts_tail : ts.tail = List.ofFn fun k : Fin M ↦ t₀ + ((k.1 + 1 : ℕ) : ℤ) := by
    simp [ts, List.ofFn_succ]
  have hsort : (t₀ :: ts.tail).SortedLT := by
    rw [hts_eq]
    exact List.sortedLT_ofFn_iff.mpr fun i j hij ↦ by
      have : (i.1 : ℤ) < (j.1 : ℤ) := Nat.cast_lt.mpr hij
      omega
  have hset : {ω : ℤ → Bool × Bool | ∀ j : Fin (M + 2), ω (t₀ + (j.1 : ℤ)) = x j} =
      {ω : ℤ → Bool × Bool | ∀ t ∈ t₀ :: ts.tail, xor2C t ω = c t} := by
    rw [hts_eq]
    ext ω
    simp only [Set.mem_ofPred_eq, ts, List.mem_ofFn]
    constructor
    · intro h t ⟨k, hk⟩
      subst hk; rw [hc k]
      funext i; fin_cases i
      · simpa [xor2C, contextWindow_apply] using h ⟨k.1, by omega⟩
      · simpa [xor2C, contextWindow_apply, show t₀ + (k.1 : ℤ) + 1 = t₀ + ((k.1 + 1 : ℕ) : ℤ) by
          push_cast; ring] using h ⟨k.1 + 1, by omega⟩
    · intro h j
      by_cases hj : j.1 = M + 1
      · have hm := h (t₀ + (M : ℤ)) ⟨⟨M, by omega⟩, rfl⟩
        rw [hc ⟨M, by omega⟩] at hm
        have hm1 := congrFun hm 1
        simp only [xor2C, contextWindow_apply, Fin.val_one, Nat.cast_one, pairVec_one] at hm1
        convert hm1 using 2
        · push_cast [hj]; ring
        · ext; exact hj
      · have hj' : j.1 < M + 1 := by omega
        have hm := h (t₀ + (j.1 : ℤ)) ⟨⟨j.1, hj'⟩, rfl⟩
        rw [hc ⟨j.1, hj'⟩] at hm
        have hm0 := congrFun hm 0
        simpa [xor2C, contextWindow_apply] using hm0
  rw [hset, prob_list_eq xor2Transition_isStochasticMatrix xor2Stationary_isProbDist
    xor2Stationary_isStationary measurable_xor2C hasLaw_xor2C c hsort]
  have hpi : xor2Stationary (c t₀) = 1 / 16 := rfl
  rw [hpi, hts_eq, hts_tail, zipWith_prod_ofFn_add M
    (fun a b ↦ (xor2Transition ^ (b - a).toNat) (c a) (c b))]
  have hprod : (∏ k : Fin M, (xor2Transition ^
      ((t₀ + ((k.1 + 1 : ℕ) : ℤ)) - (t₀ + (k.1 : ℤ))).toNat)
      (c (t₀ + (k.1 : ℤ))) (c (t₀ + ((k.1 + 1 : ℕ) : ℤ)))) =
      if ValidWord M x then (1 / 2 : ℝ) ^ M else 0 := by
    have hterm : ∀ k : Fin M,
        (xor2Transition ^ ((t₀ + ((k.1 + 1 : ℕ) : ℤ)) - (t₀ + (k.1 : ℤ))).toNat)
          (c (t₀ + (k.1 : ℤ))) (c (t₀ + ((k.1 + 1 : ℕ) : ℤ))) =
          if (x ⟨k.1 + 2, by omega⟩).2 =
            Bool.xor (x ⟨k.1, by omega⟩).2 (x ⟨k.1 + 1, by omega⟩).1 then 1 / 2 else 0 := by
      intro k
      have hexp : ((t₀ + ((k.1 + 1 : ℕ) : ℤ)) - (t₀ + (k.1 : ℤ))).toNat = 1 := by omega
      rw [hexp, pow_one, hc ⟨k.1, by omega⟩, hc ⟨k.1 + 1, by omega⟩]
      simp [xor2Transition]
    simp_rw [hterm]
    by_cases hv : ValidWord M x
    · rw [ite_eq_left hv]
      rw [Finset.prod_congr rfl fun k _ ↦ ite_eq_left (hv k)]
      simp
    · rw [ite_eq_right hv]
      have hnot : ∃ k : Fin M, ¬ ((x ⟨k.1 + 2, by omega⟩).2 =
          Bool.xor (x ⟨k.1, by omega⟩).2 (x ⟨k.1 + 1, by omega⟩).1) := by
        by_contra hall; apply hv; intro k; by_contra hnk; exact hall ⟨k, hnk⟩
      obtain ⟨k₀, hk₀⟩ := hnot
      exact Finset.prod_eq_zero (Finset.mem_univ k₀) (ite_eq_right hk₀)
  rw [hprod]
  split_ifs <;> ring

private lemma xor2_cylinder_prob (t₀ : ℤ) (M : ℕ) (S : Finset (Fin (M + 2) → Bool × Bool)) :
    xor2VLMCMeasure.real
        {ω : ℤ → Bool × Bool | (fun j : Fin (M + 2) ↦ ω (t₀ + (j.1 : ℤ))) ∈ (S : Set _)} =
      ((S.filter (ValidWord M)).card : ℝ) * ((1 / 16 : ℝ) * (1 / 2 : ℝ) ^ M) := by
  have hunion : {ω : ℤ → Bool × Bool |
      (fun j : Fin (M + 2) ↦ ω (t₀ + (j.1 : ℤ))) ∈ (S : Set _)} =
      ⋃ x ∈ S, {ω : ℤ → Bool × Bool | ∀ j : Fin (M + 2), ω (t₀ + (j.1 : ℤ)) = x j} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Set.mem_iUnion, exists_prop]
    exact ⟨fun h ↦ ⟨_, h, fun _ ↦ rfl⟩, fun ⟨i, hi, heq⟩ ↦ by
      rwa [show (fun j : Fin (M + 2) ↦ ω (t₀ + (j.1 : ℤ))) = i from funext heq]⟩
  have hdisj : (↑S : Set (Fin (M + 2) → Bool × Bool)).PairwiseDisjoint
      (fun x ↦ {ω : ℤ → Bool × Bool | ∀ j : Fin (M + 2), ω (t₀ + (j.1 : ℤ)) = x j}) := by
    intro x₁ _ x₂ _ hne
    dsimp only [Function.onFun]; rw [Set.disjoint_left]
    intro ω h1 h2; exact hne (funext fun j ↦ (h1 j).symm.trans (h2 j))
  have hm : ∀ x ∈ S, MeasurableSet
      {ω : ℤ → Bool × Bool | ∀ j : Fin (M + 2), ω (t₀ + (j.1 : ℤ)) = x j} := fun x _ ↦ by
    have heq : {ω : ℤ → Bool × Bool | ∀ j : Fin (M + 2), ω (t₀ + (j.1 : ℤ)) = x j} =
        ⋂ j : Fin (M + 2), (fun ω : ℤ → Bool × Bool ↦ ω (t₀ + (j.1 : ℤ))) ⁻¹' {x j} := by
      ext ω; simp
    rw [heq]
    exact MeasurableSet.iInter fun j ↦ measurable_pi_apply _ (measurableSet_singleton _)
  rw [hunion, measureReal_biUnion_finset hdisj hm]
  simp_rw [xor2_word_prob]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

private lemma condEntropy_eq_of_fiber_const {Ω X Z : Type*} [MeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (U : Ω → X) (S : Ω → Z) (P : Measure Ω) [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hS : Measurable S) (c : ℝ)
    (hfiber : ∀ (s : Z) (hs : (P.map S) {s} ≠ 0),
      pmfShannonEntropyReal (condMarginPMF U S P hU hS.aemeasurable hs) = c) :
    condEntropyRVReal U S P = c := by
  rw [condEntropyRVReal_eq_sum_pmfShannonEntropyReal U S P hU hS.aemeasurable]
  have hsum1 : ∑ s : Z, (P.map S).real {s} = 1 := by
    rw [← measureReal_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun s _ ↦ measurableSet_singleton s)]
    have huniv : (⋃ s ∈ (Finset.univ : Finset Z), ({s} : Set Z)) = Set.univ := by
      ext z; simp
    rw [huniv, Measure.real, Measure.map_apply hS MeasurableSet.univ, Set.preimage_univ,
      measure_univ, ENNReal.toReal_one]
  calc
    (∑ s : Z, if hs : (P.map S) {s} ≠ 0 then
        (P.map S).real {s} * pmfShannonEntropyReal (condMarginPMF U S P hU hS.aemeasurable hs)
      else 0)
      = ∑ s : Z, (P.map S).real {s} * c := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        by_cases hs : (P.map S) {s} ≠ 0
        · rw [dite_eq_left hs, hfiber s hs]
        · rw [dite_eq_right hs]; push Not at hs; simp [Measure.real, hs]
    _ = (∑ s : Z, (P.map S).real {s}) * c := (Finset.sum_mul _ _ _).symm
    _ = c := by rw [hsum1, one_mul]

private def flipA3 (m M : ℕ) (x : Fin (M + 2) → Bool × Bool) : Fin (M + 2) → Bool × Bool :=
  fun j ↦ if j.1 = m + 1 ∨ j.1 = m + 3 then (!(x j).1, (x j).2)
    else if j.1 = m + 2 then ((x j).1, !(x j).2) else x j

private lemma flipA3_invol (m M : ℕ) (x : Fin (M + 2) → Bool × Bool) :
    flipA3 m M (flipA3 m M x) = x := by
  funext j
  dsimp [flipA3]
  by_cases h1 : j.1 = m + 1 ∨ j.1 = m + 3
  · simp [h1]
  · by_cases h2 : j.1 = m + 2 <;> simp [h1, h2]

private lemma flipA3_valid (m M : ℕ) (x : Fin (M + 2) → Bool × Bool) (hx : ValidWord M x) :
    ValidWord M (flipA3 m M x) := by
  intro k
  dsimp [flipA3]
  have hk := hx k
  by_cases hkm : k.1 = m
  · split_ifs <;> try omega
    rw [hk]; cases (x ⟨k.1, by omega⟩).2 <;> cases (x ⟨k.1 + 1, by omega⟩).1 <;> rfl
  · by_cases hkm2 : k.1 = m + 2
    · split_ifs <;> try omega
      rw [hk]; cases (x ⟨k.1, by omega⟩).2 <;> cases (x ⟨k.1 + 1, by omega⟩).1 <;> rfl
    · split_ifs <;> omega

private def flipB3 (m M : ℕ) (x : Fin (M + 2) → Bool × Bool) : Fin (M + 2) → Bool × Bool :=
  fun j ↦ if j.1 = m + 2 then (!(x j).1, (x j).2)
    else if m + 3 ≤ j.1 ∧ j.1 % 2 = (m + 3) % 2 then ((x j).1, !(x j).2) else x j

private lemma flipB3_invol (m M : ℕ) (x : Fin (M + 2) → Bool × Bool) :
    flipB3 m M (flipB3 m M x) = x := by
  funext j
  dsimp [flipB3]
  by_cases h1 : j.1 = m + 2
  · simp [h1]
  · by_cases h2 : m + 3 ≤ j.1 ∧ j.1 % 2 = (m + 3) % 2 <;> simp [h1, h2]

private lemma flipB3_valid (m M : ℕ) (x : Fin (M + 2) → Bool × Bool) (hx : ValidWord M x) :
    ValidWord M (flipB3 m M x) := by
  intro k
  dsimp [flipB3]
  have hk := hx k
  by_cases hk1 : k.1 + 2 < m + 3
  · split_ifs <;> omega
  · by_cases hk2 : k.1 + 2 = m + 3
    · split_ifs <;> try omega
      rw [hk]; cases (x ⟨k.1, by omega⟩).2 <;> cases (x ⟨k.1 + 1, by omega⟩).1 <;> rfl
    · by_cases hk4 : k.1 + 2 = m + 4
      · split_ifs <;> omega
      · split_ifs <;> try omega
        rw [hk]; cases (x ⟨k.1, by omega⟩).2 <;> cases (x ⟨k.1 + 1, by omega⟩).1 <;> rfl

private def flipAEnd (M : ℕ) (x : Fin (M + 2) → Bool × Bool) : Fin (M + 2) → Bool × Bool :=
  fun j ↦ if j.1 = M + 1 then (!(x j).1, (x j).2) else x j

private lemma flipAEnd_invol (M : ℕ) (x : Fin (M + 2) → Bool × Bool) :
    flipAEnd M (flipAEnd M x) = x := by
  funext j; dsimp [flipAEnd]; split_ifs <;> simp

private lemma flipAEnd_valid (M : ℕ) (x : Fin (M + 2) → Bool × Bool) (hx : ValidWord M x) :
    ValidWord M (flipAEnd M x) := by
  intro k
  dsimp [flipAEnd]
  have h1 : k.1 ≠ M + 1 := by omega
  have h2 : k.1 + 1 ≠ M + 1 := by omega
  have hlhs : (if k.1 + 2 = M + 1 then (!(x ⟨k.1 + 2, by omega⟩).1, (x ⟨k.1 + 2, by omega⟩).2)
      else x ⟨k.1 + 2, by omega⟩).2 = (x ⟨k.1 + 2, by omega⟩).2 := by split_ifs <;> rfl
  simp only [h1, h2, ↓reduceIte]
  rw [hlhs]
  exact hx k

private lemma card_filter_eq_of_invol {α : Type*} (F : Finset α)
    (P₁ P₂ : α → Prop) [DecidablePred P₁] [DecidablePred P₂] (f : α → α)
    (hinvol : ∀ x, f (f x) = x) (hF : ∀ x ∈ F, f x ∈ F)
    (hiff : ∀ x, P₁ x ↔ P₂ (f x)) :
    (F.filter P₁).card = (F.filter P₂).card := by
  refine Finset.card_bij (fun x _ ↦ f x) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hF x hx.1, (hiff x).mp hx.2⟩
  · intro x₁ _ x₂ _ heq
    have := congrArg f heq
    rwa [hinvol, hinvol] at this
  · intro y hy
    rw [Finset.mem_filter] at hy
    refine ⟨f y, Finset.mem_filter.mpr ⟨hF y hy.1, (hiff (f y)).mpr (by rw [hinvol]; exact hy.2)⟩,
      hinvol y⟩

private def uEvenXor (n : ℕ) (U₀ : Finset ℤ)
    (u : ↥(U₀ ∪ (Finset.Icc 2 (n + 1)).image (fun k : ℕ ↦ 2 * (k : ℤ))) → Bool × Bool) :
    ℕ → Bool
  | 0 => false
  | r + 1 =>
    if hr : r < n then
      have hmem : 2 * ((r + 2 : ℕ) : ℤ) ∈
          U₀ ∪ (Finset.Icc 2 (n + 1)).image (fun k : ℕ ↦ 2 * (k : ℤ)) :=
        Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨r + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩)
      Bool.xor (uEvenXor n U₀ u r) (u ⟨2 * ((r + 2 : ℕ) : ℤ), hmem⟩).1
    else false

private lemma validWord_evenXor_eq (m n M : ℕ) (hM : M = m + 2 * n + 2) (U₀ : Finset ℤ)
    (u : ↥(U₀ ∪ (Finset.Icc 2 (n + 1)).image (fun k : ℕ ↦ 2 * (k : ℤ))) → Bool × Bool)
    (x : Fin (M + 2) → Bool × Bool) (hx : ValidWord M x)
    (hu : ∀ p : ↥(U₀ ∪ (Finset.Icc 2 (n + 1)).image (fun k : ℕ ↦ 2 * (k : ℤ))),
      ∀ hp : (p.1 + (m : ℤ)).toNat < M + 2, x ⟨(p.1 + (m : ℤ)).toNat, hp⟩ = u p) :
    ∀ r ≤ n, ∀ hr : m + 3 + 2 * r < M + 2,
      (x ⟨m + 3 + 2 * r, hr⟩).2 = Bool.xor (x ⟨m + 3, by omega⟩).2 (uEvenXor n U₀ u r) := by
  intro r
  induction r with
  | zero =>
    intro _ hr
    simp [uEvenXor]
  | succ r ih =>
    intro hrn hr
    have hrn' : r < n := by omega
    have ih' := ih (by omega) (by omega)
    have hstep := hx ⟨m + 3 + 2 * r, by omega⟩
    have hidx : (⟨m + 3 + 2 * r + 2, by omega⟩ : Fin (M + 2)) = ⟨m + 3 + 2 * (r + 1), hr⟩ := by
      ext; dsimp; omega
    have hmem : 2 * ((r + 2 : ℕ) : ℤ) ∈
        U₀ ∪ (Finset.Icc 2 (n + 1)).image (fun k : ℕ ↦ 2 * (k : ℤ)) :=
      Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨r + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩)
    have hup : (x ⟨m + 3 + 2 * r + 1, by omega⟩).1 =
        (u ⟨2 * ((r + 2 : ℕ) : ℤ), hmem⟩).1 := by
      have hp : ((2 * ((r + 2 : ℕ) : ℤ) + (m : ℤ)).toNat) < M + 2 := by omega
      have heq := hu ⟨2 * ((r + 2 : ℕ) : ℤ), hmem⟩ hp
      have hidx2 : (⟨m + 3 + 2 * r + 1, by omega⟩ : Fin (M + 2)) =
          ⟨(2 * ((r + 2 : ℕ) : ℤ) + (m : ℤ)).toNat, hp⟩ := by
        ext; dsimp; omega
      rw [hidx2, heq]
    rw [← hidx, hstep, ih', hup]
    simp only [uEvenXor, dite_eq_left hrn']
    cases (x ⟨m + 3, by omega⟩).2 <;> cases uEvenXor n U₀ u r <;>
      cases (u ⟨2 * ((r + 2 : ℕ) : ℤ), hmem⟩).1 <;> rfl

private lemma negMulLog_quarter : Real.negMulLog (1 / 4) = Real.log 2 / 2 := by
  rw [Real.negMulLog_def, show (1 / 4 : ℝ) = (2 : ℝ) ^ (-(2 : ℤ)) by norm_num]
  dsimp only
  rw [Real.log_zpow]
  push_cast
  ring

private lemma negMulLog_eighth : Real.negMulLog (1 / 8) = 3 * Real.log 2 / 8 := by
  rw [Real.negMulLog_def, show (1 / 8 : ℝ) = (2 : ℝ) ^ (-(3 : ℤ)) by norm_num]
  dsimp only
  rw [Real.log_zpow]
  push_cast
  ring

/-- Exact conditional entropies for `I_n = {3, 2n + 3}` given the disjoint revealed context
`U_n = U₀ ∪ {4, 6, ..., 2n + 2}` under `xor2VLMCMeasure` (`U₀ ⊆ (-∞, 0]`, `n ≥ 1`):
the joint conditional entropy is `3 log 2` while each single-site conditional entropy is
`2 log 2`. -/
theorem xor2_condEntropies_eq (n : ℕ) (U₀ : Finset ℤ) (hn : 1 ≤ n) (hU₀ : ∀ p ∈ U₀, p ≤ 0) :
    let X : ℤ → (ℤ → Bool × Bool) → Bool × Bool := fun t ω ↦ ω t
    let I_n : Finset ℤ := {3, 2 * (n : ℤ) + 3}
    let U_n : Finset ℤ := U₀ ∪ (Finset.Icc 2 (n + 1)).image (fun k : ℕ ↦ 2 * (k : ℤ))
    condEntropyRVReal (coordBlock X I_n) (coordBlock X U_n) xor2VLMCMeasure = 3 * Real.log 2 ∧
      (∀ i ∈ I_n, condEntropyRVReal (X i) (coordBlock X U_n) xor2VLMCMeasure = 2 * Real.log 2) := by
  intro X I_n U_n
  have hne_3 : (3 : ℤ) ≠ 2 * (n : ℤ) + 3 := by omega
  let m : ℕ := 1 + U₀.sup (fun p : ℤ ↦ Int.natAbs p)
  have hm_lo : ∀ p ∈ U₀, -(m : ℤ) ≤ p := by
    intro p hp
    have h1 : Int.natAbs p ≤ U₀.sup (fun p : ℤ ↦ Int.natAbs p) :=
      Finset.le_sup (f := fun p : ℤ ↦ Int.natAbs p) hp
    have h2 := hU₀ p hp
    omega
  have hm_pos : 1 ≤ m := by dsimp [m]; omega
  let t₀ : ℤ := -(m : ℤ)
  let M : ℕ := m + 2 * n + 2
  have hM : M = m + 2 * n + 2 := rfl
  have ht₀_le : ∀ p ∈ U_n, t₀ ≤ p ∧ p ≤ t₀ + (M : ℤ) := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpU₀ | hpEv
    · have := hm_lo p hpU₀; have := hU₀ p hpU₀; dsimp [t₀, M]; omega
    · rcases Finset.mem_image.mp hpEv with ⟨k, hk, rfl⟩
      rw [Finset.mem_Icc] at hk
      dsimp [t₀, M]; omega
  have hX_meas : ∀ t : ℤ, Measurable (X t) := fun t ↦ measurable_pi_apply t
  have hS_meas : Measurable (coordBlock X U_n) := measurable_coordBlock hX_meas U_n
  have hI_meas : Measurable (coordBlock X I_n) := measurable_coordBlock hX_meas I_n
  let c : ℝ := (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ M
  have hc_pos : 0 < c := by positivity
  have hfiber_counts : ∀ (u : ↥U_n → Bool × Bool),
      let S_u : Finset (Fin (M + 2) → Bool × Bool) :=
        Finset.univ.filter fun x ↦ ∀ p : ↥U_n,
          x ⟨(p.1 + (m : ℤ)).toNat, by
            have h1 := (ht₀_le p.1 p.2).1; have h2 := (ht₀_le p.1 p.2).2
            dsimp [t₀] at h1 h2; omega⟩ = u p
      let F : Finset (Fin (M + 2) → Bool × Bool) := S_u.filter (ValidWord M)
      let N : ℕ := (F.filter fun x ↦
        (x ⟨m + 3, by omega⟩).1 = false ∧
        (x ⟨m + 3, by omega⟩).2 = false ∧
        (x ⟨M + 1, by omega⟩).1 = false).card
      ∀ a₁ b₁ a₂ : Bool,
        (F.filter fun x ↦
          (x ⟨m + 3, by omega⟩).1 = a₁ ∧
          (x ⟨m + 3, by omega⟩).2 = b₁ ∧
          (x ⟨M + 1, by omega⟩).1 = a₂).card = N := by
    intro u S_u F N
    let Ft := fun a₁ b₁ a₂ : Bool ↦ F.filter fun x ↦
      (x ⟨m + 3, by omega⟩).1 = a₁ ∧
      (x ⟨m + 3, by omega⟩).2 = b₁ ∧
      (x ⟨M + 1, by omega⟩).1 = a₂
    have hU_unmodified_A3 : ∀ x (p : ↥U_n) (hp : (p.1 + (m : ℤ)).toNat < M + 2),
        flipA3 m M x ⟨(p.1 + (m : ℤ)).toNat, hp⟩ = x ⟨(p.1 + (m : ℤ)).toNat, hp⟩ := by
      intro x p hp
      dsimp [flipA3]
      rcases Finset.mem_union.mp p.2 with hpU₀ | hpEv
      · have hle := hU₀ p.1 hpU₀
        have h1 : ¬ ((p.1 + (m : ℤ)).toNat = m + 1 ∨ (p.1 + (m : ℤ)).toNat = m + 3) := by omega
        have h2 : (p.1 + (m : ℤ)).toNat ≠ m + 2 := by omega
        simp [h1, h2]
      · rcases Finset.mem_image.mp hpEv with ⟨k, hk, hkeq⟩
        rw [Finset.mem_Icc] at hk
        have h1 : ¬ ((p.1 + (m : ℤ)).toNat = m + 1 ∨
            (p.1 + (m : ℤ)).toNat = m + 3) := by omega
        have h2 : (p.1 + (m : ℤ)).toNat ≠ m + 2 := by omega
        simp [h1, h2]
    have hU_unmodified_B3 : ∀ x (p : ↥U_n) (hp : (p.1 + (m : ℤ)).toNat < M + 2),
        flipB3 m M x ⟨(p.1 + (m : ℤ)).toNat, hp⟩ = x ⟨(p.1 + (m : ℤ)).toNat, hp⟩ := by
      intro x p hp
      dsimp [flipB3]
      rcases Finset.mem_union.mp p.2 with hpU₀ | hpEv
      · have hle := hU₀ p.1 hpU₀
        have h1 : (p.1 + (m : ℤ)).toNat ≠ m + 2 := by omega
        have h2 : ¬ (m + 3 ≤ (p.1 + (m : ℤ)).toNat ∧
            (p.1 + (m : ℤ)).toNat % 2 = (m + 3) % 2) := by omega
        simp [h1, h2]
      · rcases Finset.mem_image.mp hpEv with ⟨k, hk, hkeq⟩
        rw [Finset.mem_Icc] at hk
        have h1 : (p.1 + (m : ℤ)).toNat ≠ m + 2 := by omega
        have h2 : ¬ (m + 3 ≤ (p.1 + (m : ℤ)).toNat ∧
            (p.1 + (m : ℤ)).toNat % 2 = (m + 3) % 2) := by omega
        simp [h1, h2]
    have hU_unmodified_AEnd : ∀ x (p : ↥U_n) (hp : (p.1 + (m : ℤ)).toNat < M + 2),
        flipAEnd M x ⟨(p.1 + (m : ℤ)).toNat, hp⟩ = x ⟨(p.1 + (m : ℤ)).toNat, hp⟩ := by
      intro x p hp
      dsimp [flipAEnd]
      have hle := (ht₀_le p.1 p.2).2
      have h1 : (p.1 + (m : ℤ)).toNat ≠ M + 1 := by dsimp [t₀] at hle; omega
      simp [h1]
    have hF_A3 : ∀ x ∈ F, flipA3 m M x ∈ F := by
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun p ↦ ?_⟩, flipA3_valid m M x hx.2⟩
      rw [hU_unmodified_A3 x p _]
      exact (Finset.mem_filter.mp hx.1).2 p
    have hF_B3 : ∀ x ∈ F, flipB3 m M x ∈ F := by
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun p ↦ ?_⟩, flipB3_valid m M x hx.2⟩
      rw [hU_unmodified_B3 x p _]
      exact (Finset.mem_filter.mp hx.1).2 p
    have hF_AEnd : ∀ x ∈ F, flipAEnd M x ∈ F := by
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun p ↦ ?_⟩, flipAEnd_valid M x hx.2⟩
      rw [hU_unmodified_AEnd x p _]
      exact (Finset.mem_filter.mp hx.1).2 p
    have hcardA3 : ∀ a₁ b₁ a₂ : Bool, (Ft a₁ b₁ a₂).card = (Ft (!a₁) b₁ a₂).card := by
      intro a₁ b₁ a₂
      refine card_filter_eq_of_invol F _ _ (flipA3 m M) (flipA3_invol m M) hF_A3 fun x ↦ ?_
      have ha : flipA3 m M x ⟨m + 3, by omega⟩ =
          (!(x ⟨m + 3, by omega⟩).1, (x ⟨m + 3, by omega⟩).2) := by
        dsimp [flipA3]; split_ifs <;> first | rfl | omega
      have hb : flipA3 m M x ⟨M + 1, by omega⟩ = x ⟨M + 1, by omega⟩ := by
        dsimp [flipA3, M]; split_ifs <;> first | rfl | omega
      rw [ha, hb]
      simp [Bool.not_eq_eq_eq_not]
    have hcardB3 : ∀ a₁ b₁ a₂ : Bool, (Ft a₁ b₁ a₂).card = (Ft a₁ (!b₁) a₂).card := by
      intro a₁ b₁ a₂
      refine card_filter_eq_of_invol F _ _ (flipB3 m M) (flipB3_invol m M) hF_B3 fun x ↦ ?_
      have ha : flipB3 m M x ⟨m + 3, by omega⟩ =
          ((x ⟨m + 3, by omega⟩).1, !(x ⟨m + 3, by omega⟩).2) := by
        dsimp [flipB3]; split_ifs <;> first | rfl | omega
      have hb : flipB3 m M x ⟨M + 1, by omega⟩ =
          ((x ⟨M + 1, by omega⟩).1, !(x ⟨M + 1, by omega⟩).2) := by
        dsimp [flipB3, M]; split_ifs <;> first | rfl | omega
      rw [ha, hb]
      simp [Bool.not_eq_eq_eq_not]
    have hcardAEnd : ∀ a₁ b₁ a₂ : Bool, (Ft a₁ b₁ a₂).card = (Ft a₁ b₁ (!a₂)).card := by
      intro a₁ b₁ a₂
      refine card_filter_eq_of_invol F _ _ (flipAEnd M) (flipAEnd_invol M) hF_AEnd fun x ↦ ?_
      have h1 : m + 3 ≠ M + 1 := by dsimp [M]; omega
      simp only [flipAEnd, h1, ↓reduceIte, Bool.not_eq_eq_eq_not, Bool.not_not]
    have h000 : (Ft false false false).card = N := rfl
    have h001 : (Ft false false true).card = N := (hcardAEnd false false false).symm.trans h000
    have h010 : (Ft false true false).card = N := (hcardB3 false false false).symm.trans h000
    have h011 : (Ft false true true).card = N := (hcardAEnd false true false).symm.trans h010
    have h100 : (Ft true false false).card = N := (hcardA3 false false false).symm.trans h000
    have h101 : (Ft true false true).card = N := (hcardAEnd true false false).symm.trans h100
    have h110 : (Ft true true false).card = N := (hcardB3 true false false).symm.trans h100
    have h111 : (Ft true true true).card = N := (hcardAEnd true true false).symm.trans h110
    intro a₁ b₁ a₂
    cases a₁ <;> cases b₁ <;> cases a₂
    · exact h000
    · exact h001
    · exact h010
    · exact h011
    · exact h100
    · exact h101
    · exact h110
    · exact h111
  have hidx_fn : ∀ (ω : ℤ → Bool × Bool) (p : ℤ), t₀ ≤ p →
      ω (t₀ + ((p + (m : ℤ)).toNat : ℤ)) = ω p := by
    intro ω p hp
    have hnn : 0 ≤ p + (m : ℤ) := by dsimp [t₀] at hp; omega
    have heq : t₀ + ((p + (m : ℤ)).toNat : ℤ) = p := by
      rw [Int.toNat_of_nonneg hnn]; dsimp [t₀]; ring
    rw [heq]
  have hidx_3 : ∀ ω : ℤ → Bool × Bool, ω (t₀ + (((m + 3 : ℕ) : ℤ))) = ω 3 := by
    intro ω
    have heq : t₀ + ((m + 3 : ℕ) : ℤ) = 3 := by dsimp [t₀]; ring
    rw [heq]
  have hidx_E : ∀ ω : ℤ → Bool × Bool, ω (t₀ + (((M + 1 : ℕ) : ℤ))) = ω (2 * (n : ℤ) + 3) := by
    intro ω
    have heq : t₀ + ((M + 1 : ℕ) : ℤ) = 2 * (n : ℤ) + 3 := by dsimp [t₀, M]; ring
    rw [heq]
  have hu_set : ∀ (u : ↥U_n → Bool × Bool),
      (coordBlock X U_n) ⁻¹' {u} =
        {ω : ℤ → Bool × Bool | (fun j : Fin (M + 2) ↦ ω (t₀ + (j.1 : ℤ))) ∈
          (Finset.univ.filter fun x : Fin (M + 2) → Bool × Bool ↦ ∀ p : ↥U_n,
            x ⟨(p.1 + (m : ℤ)).toNat, by
              have h1 := (ht₀_le p.1 p.2).1; have h2 := (ht₀_le p.1 p.2).2
              dsimp [t₀] at h1 h2; omega⟩ = u p : Set (Fin (M + 2) → Bool × Bool))} := by
    intro u
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and, Set.mem_ofPred_eq, funext_iff, Subtype.forall, coordBlock_apply]
    constructor
    · intro h p hp
      change ω (t₀ + (((p + (m : ℤ)).toNat : ℕ) : ℤ)) = u ⟨p, hp⟩
      rw [hidx_fn ω p (ht₀_le p hp).1]
      exact h p hp
    · intro h p hp
      change X p ω = u ⟨p, hp⟩
      dsimp [X]
      rw [← hidx_fn ω p (ht₀_le p hp).1]
      exact h p hp
  have h1_mem : (3 : ℤ) ∈ I_n := Finset.mem_insert_self _ _
  have h2_mem : (2 * (n : ℤ) + 3) ∈ I_n := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hjoint : condEntropyRVReal (coordBlock X I_n) (coordBlock X U_n) xor2VLMCMeasure =
      3 * Real.log 2 := by
    refine condEntropy_eq_of_fiber_const (coordBlock X I_n) (coordBlock X U_n) xor2VLMCMeasure
      hI_meas.aemeasurable hS_meas (3 * Real.log 2) fun u hu ↦ ?_
    let S_u : Finset (Fin (M + 2) → Bool × Bool) := Finset.univ.filter fun x ↦ ∀ p : ↥U_n,
      x ⟨(p.1 + (m : ℤ)).toNat, by
        have h1 := (ht₀_le p.1 p.2).1; have h2 := (ht₀_le p.1 p.2).2
        dsimp [t₀] at h1 h2; omega⟩ = u p
    let F := S_u.filter (ValidWord M)
    let Ft := fun a₁ b₁ a₂ : Bool ↦ F.filter fun x ↦
      (x ⟨m + 3, by omega⟩).1 = a₁ ∧
      (x ⟨m + 3, by omega⟩).2 = b₁ ∧
      (x ⟨M + 1, by omega⟩).1 = a₂
    let N := (Ft false false false).card
    have hFt_card : ∀ a₁ b₁ a₂ : Bool, (Ft a₁ b₁ a₂).card = N := hfiber_counts u
    have hF_card : F.card = 8 * N := by
      have hunion : F = Finset.univ.biUnion fun t : Bool × Bool × Bool ↦ Ft t.1 t.2.1 t.2.2 := by
        ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Ft, Finset.mem_filter]
        exact ⟨fun hx ↦ ⟨((x ⟨m + 3, by omega⟩).1, (x ⟨m + 3, by omega⟩).2,
          (x ⟨M + 1, by omega⟩).1), hx, rfl, rfl, rfl⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
      have hdisj : (↑(Finset.univ : Finset (Bool × Bool × Bool)) : Set _).PairwiseDisjoint
          fun t : Bool × Bool × Bool ↦ Ft t.1 t.2.1 t.2.2 := by
        intro t₁ _ t₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_filter] at hx1 hx2
        exact hne (Prod.ext (hx1.2.1.symm.trans hx2.2.1)
          (Prod.ext (hx1.2.2.1.symm.trans hx2.2.2.1) (hx1.2.2.2.symm.trans hx2.2.2.2)))
      rw [hunion, Finset.card_biUnion hdisj]
      simp [hFt_card]
    have hS_prob : xor2VLMCMeasure.real ((coordBlock X U_n) ⁻¹' {u}) = (8 * N : ℝ) * c := by
      rw [hu_set u, xor2_cylinder_prob]
      change (F.card : ℝ) * c = (8 * N : ℝ) * c
      rw [hF_card]; push_cast; ring
    have hS_ne0 : xor2VLMCMeasure.real ((coordBlock X U_n) ⁻¹' {u}) ≠ 0 := by
      intro h0
      have hm0 : xor2VLMCMeasure ((coordBlock X U_n) ⁻¹' {u}) = 0 := by
        rw [Measure.real, ENNReal.toReal_eq_zero_iff] at h0
        exact h0.resolve_right (measure_ne_top _ _)
      rw [Measure.map_apply hS_meas (measurableSet_singleton u)] at hu
      exact hu hm0
    have hN_ne0 : (N : ℝ) ≠ 0 := fun h0 ↦ by
      rw [hS_prob, h0] at hS_ne0; simp at hS_ne0
    let cU : Bool := uEvenXor n U₀ u n
    have hpair_prob : ∀ p₁ p₂ : Bool × Bool,
        xor2VLMCMeasure.real
            ({ω : ℤ → Bool × Bool | X 3 ω = p₁ ∧ X (2 * (n : ℤ) + 3) ω = p₂} ∩
              (coordBlock X U_n) ⁻¹' {u}) =
          if p₂.2 = Bool.xor p₁.2 cU then (N : ℝ) * c else 0 := by
      intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      let Tv : Finset (Fin (M + 2) → Bool × Bool) := S_u.filter fun x ↦
        x ⟨m + 3, by omega⟩ = (a₁, b₁) ∧ x ⟨M + 1, by omega⟩ = (a₂, b₂)
      have hinter_set :
          {ω : ℤ → Bool × Bool | X 3 ω = (a₁, b₁) ∧ X (2 * (n : ℤ) + 3) ω = (a₂, b₂)} ∩
            (coordBlock X U_n) ⁻¹' {u} =
            {ω : ℤ → Bool × Bool | (fun j : Fin (M + 2) ↦ ω (t₀ + (j.1 : ℤ))) ∈
              (Tv : Set (Fin (M + 2) → Bool × Bool))} := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe,
          Tv, S_u, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, funext_iff,
          coordBlock_apply, Subtype.forall]
        constructor
        · rintro ⟨⟨h3, hE⟩, hu'⟩
          refine ⟨fun p hp ↦ ?_, ?_, ?_⟩
          · change ω (t₀ + (((p + (m : ℤ)).toNat : ℕ) : ℤ)) = u ⟨p, hp⟩
            rw [hidx_fn ω p (ht₀_le p hp).1]; exact hu' p hp
          · rw [hidx_3 ω]; exact h3
          · rw [hidx_E ω]; exact hE
        · rintro ⟨hu', h3, hE⟩
          refine ⟨⟨?_, ?_⟩, fun p hp ↦ ?_⟩
          · change ω 3 = (a₁, b₁); rw [← hidx_3 ω]; exact h3
          · change ω (2 * (n : ℤ) + 3) = (a₂, b₂); rw [← hidx_E ω]; exact hE
          · change ω p = u ⟨p, hp⟩
            rw [← hidx_fn ω p (ht₀_le p hp).1]; exact hu' p hp
      rw [hinter_set, xor2_cylinder_prob]
      have hTv_valid : ∀ x ∈ Tv.filter (ValidWord M),
          (x ⟨M + 1, by omega⟩).2 = Bool.xor (x ⟨m + 3, by omega⟩).2 cU := by
        intro x hx
        rw [Finset.mem_filter] at hx
        have hS_x := (Finset.mem_filter.mp (Finset.mem_filter.mp hx.1).1).2
        have hxor := validWord_evenXor_eq m n M hM U₀ u x hx.2 (fun p hp ↦ hS_x p) n le_rfl
          (by omega)
        have hidxE : (⟨m + 3 + 2 * n, by omega⟩ : Fin (M + 2)) = ⟨M + 1, by omega⟩ := by
          ext; dsimp [M]; omega
        rwa [hidxE] at hxor
      by_cases hb : b₂ = Bool.xor b₁ cU
      · rw [ite_eq_left hb]
        have hfilt : Tv.filter (ValidWord M) = Ft a₁ b₁ a₂ := by
          ext x
          simp only [Finset.mem_filter, Tv, Ft, F]
          constructor
          · rintro ⟨⟨hxS, hx3, hxE⟩, hxv⟩
            refine ⟨⟨hxS, hxv⟩, ?_, ?_, ?_⟩
            · exact congrArg Prod.fst hx3
            · exact congrArg Prod.snd hx3
            · exact congrArg Prod.fst hxE
          · rintro ⟨⟨hxS, hxv⟩, ha1, hb1, ha2⟩
            refine ⟨⟨hxS, Prod.ext ha1 hb1, Prod.ext ha2 ?_⟩, hxv⟩
            have hxor := validWord_evenXor_eq m n M hM U₀ u x hxv
              (fun p hp ↦ (Finset.mem_filter.mp hxS).2 p) n le_rfl (by omega)
            have hidxE : (⟨m + 3 + 2 * n, by omega⟩ : Fin (M + 2)) = ⟨M + 1, by omega⟩ := by
              ext; dsimp [M]; omega
            rw [hidxE] at hxor
            rw [hxor, hb1, hb]
        rw [hfilt, hFt_card]
      · rw [ite_eq_right hb]
        have hfilt : Tv.filter (ValidWord M) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx
          have hxor := hTv_valid x hx
          rw [Finset.mem_filter] at hx
          have hxTv := (Finset.mem_filter.mp hx.1).2
          rw [hxTv.1, hxTv.2] at hxor
          exact hb hxor
        rw [hfilt, Finset.card_empty, Nat.cast_zero, zero_mul]
    have hprob : ∀ v : I_n → Bool × Bool,
        (condMarginPMF (coordBlock X I_n) (coordBlock X U_n) xor2VLMCMeasure
          hI_meas.aemeasurable hS_meas.aemeasurable hu v).toReal =
          if (v ⟨2 * (n : ℤ) + 3, h2_mem⟩).2 = Bool.xor (v ⟨3, h1_mem⟩).2 cU then
            1 / 8 else 0 := by
      intro v
      rw [condMarginPMF_apply_toReal]
      have hinter_eq : (coordBlock X I_n) ⁻¹' {v} ∩ (coordBlock X U_n) ⁻¹' {u} =
          {ω : ℤ → Bool × Bool | X 3 ω = v ⟨3, h1_mem⟩ ∧
            X (2 * (n : ℤ) + 3) ω = v ⟨2 * (n : ℤ) + 3, h2_mem⟩} ∩
            (coordBlock X U_n) ⁻¹' {u} := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq,
          funext_iff, coordBlock_apply, Subtype.forall]
        constructor
        · rintro ⟨hv, hu'⟩; exact ⟨⟨hv 3 h1_mem, hv _ h2_mem⟩, hu'⟩
        · rintro ⟨⟨h3, hE⟩, hu'⟩
          refine ⟨fun i hi ↦ ?_, hu'⟩
          rcases Finset.mem_insert.mp hi with rfl | hi2
          · exact h3
          · obtain rfl := Finset.mem_singleton.mp hi2; exact hE
      rw [hinter_eq, hpair_prob (v ⟨3, h1_mem⟩) (v ⟨2 * (n : ℤ) + 3, h2_mem⟩), hS_prob]
      split_ifs
      · field_simp [hN_ne0, hc_pos.ne']
      · rw [zero_div]
    rw [pmfShannonEntropyReal_def]
    let e : (I_n → Bool × Bool) ≃ (Bool × Bool) × (Bool × Bool) :=
      { toFun := fun v ↦ (v ⟨3, h1_mem⟩, v ⟨2 * (n : ℤ) + 3, h2_mem⟩)
        invFun := fun p i ↦ if i.1 = 3 then p.1 else p.2
        left_inv := fun v ↦ funext fun ⟨i, hi⟩ ↦ by
          rcases Finset.mem_insert.mp hi with rfl | hi2
          · simp
          · obtain rfl := Finset.mem_singleton.mp hi2; simp [hne_3.symm]
        right_inv := fun ⟨p₁, p₂⟩ ↦ by simp [hne_3.symm] }
    rw [Fintype.sum_equiv e _ (fun p : (Bool × Bool) × (Bool × Bool) ↦
      Real.negMulLog (if p.2.2 = Bool.xor p.1.2 cU then (1 / 8 : ℝ) else 0)) (fun v ↦ by
        dsimp [e]; rw [hprob v])]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    cases cU <;>
      simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
        Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte,
        Real.negMulLog_zero, add_zero, zero_add, negMulLog_eighth] <;>
      ring
  have hsingle : ∀ i ∈ I_n,
      condEntropyRVReal (X i) (coordBlock X U_n) xor2VLMCMeasure = 2 * Real.log 2 := by
    intro i hiI
    have hi : i = 3 ∨ i = 2 * (n : ℤ) + 3 := by simpa [I_n] using hiI
    refine condEntropy_eq_of_fiber_const (X i) (coordBlock X U_n) xor2VLMCMeasure
      (hX_meas i).aemeasurable hS_meas (2 * Real.log 2) fun u hu ↦ ?_
    let S_u : Finset (Fin (M + 2) → Bool × Bool) := Finset.univ.filter fun x ↦ ∀ p : ↥U_n,
      x ⟨(p.1 + (m : ℤ)).toNat, by
        have h1 := (ht₀_le p.1 p.2).1; have h2 := (ht₀_le p.1 p.2).2
        dsimp [t₀] at h1 h2; omega⟩ = u p
    let F := S_u.filter (ValidWord M)
    let Ft := fun a₁ b₁ a₂ : Bool ↦ F.filter fun x ↦
      (x ⟨m + 3, by omega⟩).1 = a₁ ∧
      (x ⟨m + 3, by omega⟩).2 = b₁ ∧
      (x ⟨M + 1, by omega⟩).1 = a₂
    let N := (Ft false false false).card
    have hFt_card : ∀ a₁ b₁ a₂ : Bool, (Ft a₁ b₁ a₂).card = N := hfiber_counts u
    have hF_card : F.card = 8 * N := by
      have hunion : F = Finset.univ.biUnion fun t : Bool × Bool × Bool ↦ Ft t.1 t.2.1 t.2.2 := by
        ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Ft, Finset.mem_filter]
        exact ⟨fun hx ↦ ⟨((x ⟨m + 3, by omega⟩).1, (x ⟨m + 3, by omega⟩).2,
          (x ⟨M + 1, by omega⟩).1), hx, rfl, rfl, rfl⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
      have hdisj : (↑(Finset.univ : Finset (Bool × Bool × Bool)) : Set _).PairwiseDisjoint
          fun t : Bool × Bool × Bool ↦ Ft t.1 t.2.1 t.2.2 := by
        intro t₁ _ t₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_filter] at hx1 hx2
        exact hne (Prod.ext (hx1.2.1.symm.trans hx2.2.1)
          (Prod.ext (hx1.2.2.1.symm.trans hx2.2.2.1) (hx1.2.2.2.symm.trans hx2.2.2.2)))
      rw [hunion, Finset.card_biUnion hdisj]
      simp [hFt_card]
    have hS_prob : xor2VLMCMeasure.real ((coordBlock X U_n) ⁻¹' {u}) = (8 * N : ℝ) * c := by
      rw [hu_set u, xor2_cylinder_prob]
      change (F.card : ℝ) * c = (8 * N : ℝ) * c
      rw [hF_card]; push_cast; ring
    have hS_ne0 : xor2VLMCMeasure.real ((coordBlock X U_n) ⁻¹' {u}) ≠ 0 := by
      intro h0
      have hm0 : xor2VLMCMeasure ((coordBlock X U_n) ⁻¹' {u}) = 0 := by
        rw [Measure.real, ENNReal.toReal_eq_zero_iff] at h0
        exact h0.resolve_right (measure_ne_top _ _)
      rw [Measure.map_apply hS_meas (measurableSet_singleton u)] at hu
      exact hu hm0
    have hN_ne0 : (N : ℝ) ≠ 0 := fun h0 ↦ by
      rw [hS_prob, h0] at hS_ne0; simp at hS_ne0
    let cU : Bool := uEvenXor n U₀ u n
    have hprob : ∀ p : Bool × Bool,
        (condMarginPMF (X i) (coordBlock X U_n) xor2VLMCMeasure
          (hX_meas i).aemeasurable hS_meas.aemeasurable hu p).toReal = 1 / 4 := by
      intro ⟨a, b⟩
      rw [condMarginPMF_apply_toReal]
      rcases hi with rfl | rfl
      · let S_pair := S_u.filter fun x ↦
          (x ⟨m + 3, by omega⟩).1 = a ∧ (x ⟨m + 3, by omega⟩).2 = b
        have hinter_set : (X 3) ⁻¹' {(a, b)} ∩ (coordBlock X U_n) ⁻¹' {u} =
            {ω : ℤ → Bool × Bool | (fun j : Fin (M + 2) ↦ ω (t₀ + (j.1 : ℤ))) ∈
              (S_pair : Set (Fin (M + 2) → Bool × Bool))} := by
          ext ω
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe,
            S_pair, S_u, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
            funext_iff, coordBlock_apply, Subtype.forall]
          constructor
          · rintro ⟨h3, hu'⟩
            refine ⟨fun p hp ↦ ?_, ?_, ?_⟩
            · change ω (t₀ + (((p + (m : ℤ)).toNat : ℕ) : ℤ)) = u ⟨p, hp⟩
              rw [hidx_fn ω p (ht₀_le p hp).1]; exact hu' p hp
            · rw [hidx_3 ω]; exact congrArg Prod.fst h3
            · rw [hidx_3 ω]; exact congrArg Prod.snd h3
          · rintro ⟨hu', ha1, hb1⟩
            refine ⟨?_, fun p hp ↦ ?_⟩
            · change ω 3 = (a, b); rw [← hidx_3 ω]; exact Prod.ext ha1 hb1
            · change ω p = u ⟨p, hp⟩; rw [← hidx_fn ω p (ht₀_le p hp).1]; exact hu' p hp
        have hS_pair_card : (S_pair.filter (ValidWord M)).card = 2 * N := by
          have hunion : S_pair.filter (ValidWord M) = Ft a b false ∪ Ft a b true := by
            ext x; simp only [Finset.mem_union, Finset.mem_filter, S_pair, Ft, F]
            constructor
            · rintro ⟨⟨hxS, ha1, hb1⟩, hxv⟩
              cases hxa : (x ⟨M + 1, by omega⟩).1
              · left; exact ⟨⟨hxS, hxv⟩, ha1, hb1, rfl⟩
              · right; exact ⟨⟨hxS, hxv⟩, ha1, hb1, rfl⟩
            · rintro (⟨⟨hxS, hxv⟩, ha1, hb1, _⟩ | ⟨⟨hxS, hxv⟩, ha1, hb1, _⟩) <;>
                exact ⟨⟨hxS, ha1, hb1⟩, hxv⟩
          have hdisj_ab : Disjoint (Ft a b false) (Ft a b true) := by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            rw [Finset.mem_filter] at hx1 hx2
            exact Bool.false_ne_true (hx1.2.2.2.symm.trans hx2.2.2.2)
          rw [hunion, Finset.card_union_of_disjoint hdisj_ab, hFt_card, hFt_card]
          omega
        rw [hinter_set, xor2_cylinder_prob, hS_pair_card, hS_prob]
        dsimp only [c]
        push_cast; field_simp [hN_ne0, hc_pos.ne']; ring
      · let b₁ := Bool.xor b cU
        let S_pair := S_u.filter fun x ↦ x ⟨M + 1, by omega⟩ = (a, b)
        have hinter_set : (X (2 * (n : ℤ) + 3)) ⁻¹' {(a, b)} ∩ (coordBlock X U_n) ⁻¹' {u} =
            {ω : ℤ → Bool × Bool | (fun j : Fin (M + 2) ↦ ω (t₀ + (j.1 : ℤ))) ∈
              (S_pair : Set (Fin (M + 2) → Bool × Bool))} := by
          ext ω
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe,
            S_pair, S_u, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
            funext_iff, coordBlock_apply, Subtype.forall]
          constructor
          · rintro ⟨hE, hu'⟩
            refine ⟨fun p hp ↦ ?_, ?_⟩
            · change ω (t₀ + (((p + (m : ℤ)).toNat : ℕ) : ℤ)) = u ⟨p, hp⟩
              rw [hidx_fn ω p (ht₀_le p hp).1]; exact hu' p hp
            · rw [hidx_E ω]; exact hE
          · rintro ⟨hu', hE⟩
            refine ⟨?_, fun p hp ↦ ?_⟩
            · change ω (2 * (n : ℤ) + 3) = (a, b); rw [← hidx_E ω]; exact hE
            · change ω p = u ⟨p, hp⟩; rw [← hidx_fn ω p (ht₀_le p hp).1]; exact hu' p hp
        have hS_pair_card : (S_pair.filter (ValidWord M)).card = 2 * N := by
          have hunion : S_pair.filter (ValidWord M) = Ft false b₁ a ∪ Ft true b₁ a := by
            ext x; simp only [Finset.mem_union, Finset.mem_filter, S_pair, Ft, F]
            constructor
            · rintro ⟨⟨hxS, hxE⟩, hxv⟩
              have hxor := validWord_evenXor_eq m n M hM U₀ u x hxv
                (fun p hp ↦ (Finset.mem_filter.mp hxS).2 p) n le_rfl (by omega)
              have hidxE : (⟨m + 3 + 2 * n, by omega⟩ : Fin (M + 2)) = ⟨M + 1, by omega⟩ := by
                ext; dsimp [M]; omega
              rw [hidxE, hxE] at hxor
              have hb1 : (x ⟨m + 3, by omega⟩).2 = b₁ := by
                dsimp [b₁, cU]; dsimp only at hxor; rw [hxor]
                cases (x ⟨m + 3, by omega⟩).2 <;> cases uEvenXor n U₀ u n <;> rfl
              cases hxa : (x ⟨m + 3, by omega⟩).1
              · left; exact ⟨⟨hxS, hxv⟩, rfl, hb1, congrArg Prod.fst hxE⟩
              · right; exact ⟨⟨hxS, hxv⟩, rfl, hb1, congrArg Prod.fst hxE⟩
            · rintro (⟨⟨hxS, hxv⟩, _, hb1, ha2⟩ | ⟨⟨hxS, hxv⟩, _, hb1, ha2⟩)
              · refine ⟨⟨hxS, Prod.ext ha2 ?_⟩, hxv⟩
                have hxor := validWord_evenXor_eq m n M hM U₀ u x hxv
                  (fun p hp ↦ (Finset.mem_filter.mp hxS).2 p) n le_rfl (by omega)
                have hidxE : (⟨m + 3 + 2 * n, by omega⟩ : Fin (M + 2)) = ⟨M + 1, by omega⟩ := by
                  ext; dsimp [M]; omega
                rw [hidxE] at hxor; rw [hxor, hb1]
                dsimp [b₁, cU]; cases b <;> cases uEvenXor n U₀ u n <;> rfl
              · refine ⟨⟨hxS, Prod.ext ha2 ?_⟩, hxv⟩
                have hxor := validWord_evenXor_eq m n M hM U₀ u x hxv
                  (fun p hp ↦ (Finset.mem_filter.mp hxS).2 p) n le_rfl (by omega)
                have hidxE : (⟨m + 3 + 2 * n, by omega⟩ : Fin (M + 2)) = ⟨M + 1, by omega⟩ := by
                  ext; dsimp [M]; omega
                rw [hidxE] at hxor; rw [hxor, hb1]
                dsimp [b₁, cU]; cases b <;> cases uEvenXor n U₀ u n <;> rfl
          have hdisj_ft : Disjoint (Ft false b₁ a) (Ft true b₁ a) := by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            rw [Finset.mem_filter] at hx1 hx2
            exact Bool.false_ne_true (hx1.2.1.symm.trans hx2.2.1)
          rw [hunion, Finset.card_union_of_disjoint hdisj_ft, hFt_card, hFt_card]
          omega
        rw [hinter_set, xor2_cylinder_prob, hS_pair_card, hS_prob]
        dsimp only [c]
        push_cast; field_simp [hN_ne0, hc_pos.ne']; ring
    rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Fintype.sum_bool, hprob]
    rw [negMulLog_quarter]; ring
  exact ⟨hjoint, hsingle⟩

end Papers.arxiv_2506_19037
