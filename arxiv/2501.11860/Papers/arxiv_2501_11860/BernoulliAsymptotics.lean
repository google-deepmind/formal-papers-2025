module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Zafari, Shirin Jalali,
"Bayesian Despeckling of Structured Sources", arXiv:2501.11860 (v2),
https://arxiv.org/abs/2501.11860. Original paper copyright (c) 2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2501_11860.PrefixRenewal

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Bernoulli Run-MSE Subadditivity, Renewal Limit, and `O(n^{-1/4})` Asymptotics

This module formalizes subadditivity of `speckleSegmentMSE`, the Fekete renewal lower bound for
finite `Bernoulli(q_0)` coin-flip runs, the finite-sample error `upsilonTerm` and its
`O(n^{-1/4})` convergence rate, and exact constant comparisons for Theorem 1 and Corollary 1 of
*Bayesian Despeckling of Structured Sources* (`arXiv:2501.11860v2`).

## Main declarations

* `Papers.arxiv_2501_11860.speckleSegmentMSE_subadditive`, `bernoulli_segMSE_ge_limit`:
  segment-MSE subadditivity and Fekete block-splitting renewal lower bound.
* `Papers.arxiv_2501_11860.cor_log_bound`, `upsilonTerm`, `upsilonTerm_guards_and_nonneg`,
  `cor_omega1_bound`, `cor_omega2_bound`, `cor_omega1`, `cor_omega2`, `upsilonTerm_isBigO`:
  exact error sequence `υ_n` and its `O(n^{-1/4})` asymptotics at `ε_n = (n q_0)^{-1/4}`.
* `Papers.arxiv_2501_11860.c1_paper_lt_sharp`, `cor1_paper_lt_sharp`,
  `literal_thm1_bracket_pos_at_milli`: constant comparisons and explicit positivity at
  `q_0 = 1 / 1000`.

## Source correspondence

* Section 3.2, Theorem 1 & Corollary 1 (lines 346–365, 400–408).
* Section 4 (Eq. (31)–Eq. (33), lines 615–811).

## Formalization notes

None.
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal unitInterval

namespace Papers.arxiv_2501_11860

/-! ### Section 1: Subadditivity of `speckleSegmentMSE` and Fekete renewal lower bound -/

private theorem seg_loss_expand {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) :
    a * (1 - √(s / a)) ^ 2 = a + s - 2 * √(a * s) := by
  rw [Real.sqrt_div hs]
  have hsq : (√s / √a) ^ 2 = s / a := by rw [div_pow, Real.sq_sqrt hs, Real.sq_sqrt ha.le]
  have hne : √a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have ha_sqrt : a * (√s / √a) = √(a * s) :=
    (congrArg (· * (√s / √a)) (Real.mul_self_sqrt ha.le).symm).trans
      ((by field_simp [hne] : (√a * √a) * (√s / √a) = √a * √s).trans (Real.sqrt_mul ha.le s).symm)
  calc a * (1 - √s / √a) ^ 2 = a + a * (√s / √a) ^ 2 - 2 * (a * (√s / √a)) := by ring
    _ = a + s - 2 * √(a * s) := by rw [hsq, ha_sqrt, mul_div_cancel₀ s ha.ne']
private theorem sqrt_mul_add_le {a₁ a₂ s₁ s₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) :
    √(a₁ * s₁) + √(a₂ * s₂) ≤ √((a₁ + a₂) * (s₁ + s₂)) := by
  refine Real.le_sqrt_of_sq_le ?_
  have h3 : √(a₁ * s₁) * √(a₂ * s₂) = √(a₁ * s₂) * √(a₂ * s₁) := by
    rw [← Real.sqrt_mul (mul_nonneg ha₁ hs₁), ← Real.sqrt_mul (mul_nonneg ha₁ hs₂)]; congr 1; ring
  nlinarith [sq_nonneg (√(a₁ * s₂) - √(a₂ * s₁)), Real.sq_sqrt (mul_nonneg ha₁ hs₁),
    Real.sq_sqrt (mul_nonneg ha₂ hs₂), Real.sq_sqrt (mul_nonneg ha₁ hs₂),
    Real.sq_sqrt (mul_nonneg ha₂ hs₁)]
private theorem integrable_seg_loss {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (hm : 1 ≤ m) {W : Fin m → Ω → ℝ} (hindep : iIndepFun W P)
    (hlaw : ∀ j, HasLaw (W j) (gaussianReal 0 1) P) :
    Integrable (fun ω ↦ (m : ℝ) * (1 - √((∑ j : Fin m, W j ω ^ 2) / (m : ℝ))) ^ 2) P := by
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hint_sum : Integrable (fun ω ↦ ∑ j : Fin m, W j ω ^ 2) P :=
    integrable_finsetSum Finset.univ fun j _ ↦
      (hlaw j).integrable_comp (memLp_id_gaussianReal' 2 (by simp)).integrable_sq
  have hW : ∀ j, AEMeasurable (W j) P := fun j ↦ (hlaw j).aemeasurable
  refine ((integrable_const (m : ℝ)).add hint_sum).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Pi.add_apply]
  have hS : 0 ≤ ∑ j : Fin m, W j ω ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg (W j ω)
  rw [Real.norm_of_nonneg (mul_nonneg hm_pos.le (sq_nonneg _)), seg_loss_expand hm_pos hS]
  linarith [Real.sqrt_nonneg ((m : ℝ) * ∑ j : Fin m, W j ω ^ 2)]

/-- Subadditivity of the per-segment normalized speckle MSE across segment splits:
`speckleSegmentMSE (m₁ + m₂) ≤ speckleSegmentMSE m₁ + speckleSegmentMSE m₂`. -/
theorem speckleSegmentMSE_subadditive (m₁ m₂ : ℕ) :
    speckleSegmentMSE (m₁ + m₂) ≤ speckleSegmentMSE m₁ + speckleSegmentMSE m₂ := by
  rcases Nat.eq_zero_or_pos m₁ with rfl | hm₁; · simp
  rcases Nat.eq_zero_or_pos m₂ with rfl | hm₂; · simp
  have hm : 1 ≤ m₁ + m₂ := by omega
  let P : Measure (Fin (m₁ + m₂) → ℝ) := Measure.pi fun _ : Fin (m₁ + m₂) ↦ gaussianReal 0 1
  let W : Fin (m₁ + m₂) → (Fin (m₁ + m₂) → ℝ) → ℝ := fun k ω ↦ ω k
  let W₁ : Fin m₁ → (Fin (m₁ + m₂) → ℝ) → ℝ := fun i ω ↦ ω (finSumFinEquiv (Sum.inl i))
  let W₂ : Fin m₂ → (Fin (m₁ + m₂) → ℝ) → ℝ := fun j ω ↦ ω (finSumFinEquiv (Sum.inr j))
  have hindep : iIndepFun W P := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hlaw : ∀ k, HasLaw (W k) (gaussianReal 0 1) P :=
    fun k ↦ (measurePreserving_eval (fun _ : Fin (m₁ + m₂) ↦ gaussianReal 0 1) k).hasLaw
  have hinj := (finSumFinEquiv (m := m₁) (n := m₂)).injective
  have hindep₁ : iIndepFun W₁ P := hindep.precomp (hinj.comp Sum.inl_injective)
  have hindep₂ : iIndepFun W₂ P := hindep.precomp (hinj.comp Sum.inr_injective)
  have hint₁ := integrable_seg_loss hm₁ hindep₁ fun i ↦ hlaw _
  have hint₂ := integrable_seg_loss hm₂ hindep₂ fun j ↦ hlaw _
  rw [← speckleSegmentMSE_eq hm hindep hlaw, ← speckleSegmentMSE_eq hm₁ hindep₁ fun i ↦ hlaw _,
    ← speckleSegmentMSE_eq hm₂ hindep₂ fun j ↦ hlaw _, ← integral_add hint₁ hint₂]
  refine integral_mono (integrable_seg_loss hm hindep hlaw) (hint₁.add hint₂) fun ω ↦ ?_
  dsimp only [Pi.add_apply]
  have hS_split : (∑ k : Fin (m₁ + m₂), W k ω ^ 2) =
      (∑ i : Fin m₁, W₁ i ω ^ 2) + ∑ j : Fin m₂, W₂ j ω ^ 2 := by
    rw [← Fintype.sum_equiv finSumFinEquiv (fun s ↦ ω (finSumFinEquiv s) ^ 2)
      (fun k ↦ ω k ^ 2) (fun _ ↦ rfl), Fintype.sum_sum_type]
  have hS₁ : 0 ≤ ∑ i : Fin m₁, W₁ i ω ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (W₁ i ω)
  have hS₂ : 0 ≤ ∑ j : Fin m₂, W₂ j ω ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg (W₂ j ω)
  rw [hS_split, Nat.cast_add, seg_loss_expand (add_pos (Nat.cast_pos.mpr hm₁)
    (Nat.cast_pos.mpr hm₂)) (add_nonneg hS₁ hS₂), seg_loss_expand (Nat.cast_pos.mpr hm₁) hS₁,
    seg_loss_expand (Nat.cast_pos.mpr hm₂) hS₂]
  linarith [sqrt_mul_add_le (Nat.cast_nonneg m₁) (Nat.cast_nonneg m₂) hS₁ hS₂]

private def runsOfList : List Bool → List ℕ
  | [] => [1]
  | b :: bs => match runsOfList bs with
    | [] => [1] | l :: ls => if b then 1 :: l :: ls else (l + 1) :: ls
private theorem runsOfList_ne_nil : ∀ L : List Bool, runsOfList L ≠ []
  | [] => by simp [runsOfList]
  | b :: bs => by
    dsimp only [runsOfList]; rcases h : runsOfList bs with _ | ⟨l, ls⟩
    · exact False.elim (runsOfList_ne_nil bs h)
    · split_ifs <;> simp
private theorem boolRuns_eq_runsOfList :
    ∀ {m : ℕ} (b : Fin m → Bool), boolRuns b = runsOfList (List.ofFn b)
  | 0, b => by
    have hsum := boolRuns_sum b; rcases h : boolRuns b with _ | ⟨x, _ | ⟨y, ys⟩⟩
    · exact False.elim (boolRuns_ne_nil b h)
    · rw [h] at hsum; simp only [List.sum_cons, List.sum_nil, add_zero, zero_add] at hsum
      subst hsum; simp [runsOfList]
    · have := boolRuns_pos b x (by simp [h]); have := boolRuns_pos b y (by simp [h])
      rw [h] at hsum; simp only [List.sum_cons, zero_add] at hsum; omega
  | m + 1, b => by
    have hfn : List.ofFn b = b 0 :: List.ofFn (fun i ↦ b i.succ) := List.ofFn_succ
    have ih := boolRuns_eq_runsOfList (fun i ↦ b i.succ)
    rcases hruns : runsOfList (List.ofFn (fun i ↦ b i.succ)) with _ | ⟨l, ls⟩
    · exact False.elim (runsOfList_ne_nil _ hruns)
    · rcases boolRuns_succ_cases b with ⟨hb0, hb_eq⟩ | ⟨hb0, l', ls', htail, hb_eq⟩
      · rw [hb_eq, ih, hruns, hfn, hb0]; simp [runsOfList, hruns]
      · rw [ih, hruns] at htail; injection htail with hl hls; subst hl hls
        rw [hb_eq, hfn, hb0]; simp [runsOfList, hruns]
private theorem runsOfList_append_true :
    ∀ (L₁ L₂ : List Bool), runsOfList (L₁ ++ true :: L₂) = runsOfList L₁ ++ runsOfList L₂
  | [], L₂ => by
    rcases h : runsOfList L₂ with _ | ⟨l, ls⟩
    · exact False.elim (runsOfList_ne_nil L₂ h)
    · simp [runsOfList, h]
  | x :: xs, L₂ => by
    have ih := runsOfList_append_true xs L₂
    rcases hxs : runsOfList xs with _ | ⟨l, ls⟩
    · exact False.elim (runsOfList_ne_nil xs hxs)
    · have happ : runsOfList (xs ++ true :: L₂) = l :: (ls ++ runsOfList L₂) := by
        rw [ih, hxs]; rfl
      cases x <;> simp [runsOfList, hxs, happ]
private theorem runsOfList_append_false :
    ∀ (L₁ L₂ : List Bool), ∃ init₁ last₁ first₂ tail₂,
      runsOfList L₁ = init₁ ++ [last₁] ∧ runsOfList L₂ = first₂ :: tail₂ ∧
      runsOfList (L₁ ++ false :: L₂) = init₁ ++ (last₁ + first₂) :: tail₂
  | [], L₂ => by
    rcases h₂ : runsOfList L₂ with _ | ⟨first₂, tail₂⟩
    · exact False.elim (runsOfList_ne_nil L₂ h₂)
    · exact ⟨[], 1, first₂, tail₂, rfl, rfl, by simp [runsOfList, h₂, Nat.add_comm]⟩
  | x :: xs, L₂ => by
    obtain ⟨init₁, last₁, first₂, tail₂, h₁, h₂, happ⟩ := runsOfList_append_false xs L₂
    rcases init₁ with _ | ⟨a, as⟩ <;> simp only [List.nil_append, List.cons_append] at h₁ happ
    · cases x
      · exact ⟨[], last₁ + 1, first₂, tail₂, by simp [runsOfList, h₁], h₂,
          by simp [runsOfList, happ, Nat.add_right_comm]⟩
      · exact ⟨[1], last₁, first₂, tail₂, by simp [runsOfList, h₁], h₂,
          by simp [runsOfList, happ]⟩
    · cases x
      · exact ⟨(a + 1) :: as, last₁, first₂, tail₂, by simp [runsOfList, h₁], h₂,
          by simp [runsOfList, happ]⟩
      · exact ⟨1 :: a :: as, last₁, first₂, tail₂, by simp [runsOfList, h₁], h₂,
          by simp [runsOfList, happ]⟩
private theorem runsOfList_mse_subadditive (L₁ L₂ : List Bool) (mid : Bool) :
    ((runsOfList (L₁ ++ mid :: L₂)).map speckleSegmentMSE).sum ≤
      ((runsOfList L₁).map speckleSegmentMSE).sum +
        ((runsOfList L₂).map speckleSegmentMSE).sum := by
  cases mid
  · obtain ⟨init₁, last₁, first₂, tail₂, h₁, h₂, happ⟩ := runsOfList_append_false L₁ L₂
    rw [happ, h₁, h₂]
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_nil,
      List.sum_nil]
    linarith [speckleSegmentMSE_subadditive last₁ first₂]
  · rw [runsOfList_append_true L₁ L₂, List.map_append, List.sum_append]
private def joinBools {m₁ m₂ : ℕ} (b₁ : Fin m₁ → Bool) (mid : Bool) (b₂ : Fin m₂ → Bool)
    (i : Fin (m₁ + 1 + m₂)) : Bool :=
  if h₁ : i.1 < m₁ then b₁ ⟨i.1, h₁⟩ else if _ : i.1 = m₁ then mid
  else b₂ ⟨i.1 - (m₁ + 1), by have := i.2; omega⟩
private def splitBoolEquiv (m₁ m₂ : ℕ) :
    ((Fin m₁ → Bool) × Bool × (Fin m₂ → Bool)) ≃ (Fin (m₁ + 1 + m₂) → Bool) where
  toFun p := joinBools p.1 p.2.1 p.2.2
  invFun b := (fun i ↦ b ⟨i.1, by have := i.2; omega⟩, b ⟨m₁, by omega⟩,
    fun j ↦ b ⟨m₁ + 1 + j.1, by have := j.2; omega⟩)
  left_inv := by
    rintro ⟨b₁, mid, b₂⟩; ext i
    · simp [joinBools, i.2]
    · simp [joinBools]
    · simp [joinBools, show ¬ m₁ + 1 + i.1 < m₁ by omega, show m₁ + 1 + i.1 ≠ m₁ by omega,
        show m₁ + 1 + i.1 - (m₁ + 1) = i.1 by omega]
  right_inv b := by
    ext i; dsimp only [joinBools]; split_ifs with h₁ h₂
    · rfl
    · congr 1; ext; exact h₂.symm
    · congr 1; ext; simp only; omega
private theorem ofFn_joinBools {m₁ m₂ : ℕ} (b₁ : Fin m₁ → Bool) (mid : Bool)
    (b₂ : Fin m₂ → Bool) :
    List.ofFn (joinBools b₁ mid b₂) = List.ofFn b₁ ++ mid :: List.ofFn b₂ := by
  refine List.ext_getElem (by simp; omega) fun k hk1 hk2 ↦ ?_
  rw [List.getElem_ofFn]; dsimp only [joinBools]; split_ifs with h₁ h₂
  · rw [List.getElem_append_left (by simp [h₁]), List.getElem_ofFn]
  · subst h₂; rw [List.getElem_append_right (by simp)]; simp
  · rw [List.getElem_append_right (by simp; omega)]
    have hidx : k - m₁ = (k - (m₁ + 1)) + 1 := by omega
    simp only [List.length_ofFn, hidx, List.getElem_cons_succ, List.getElem_ofFn]
private noncomputable def listWeight (q₀ : unitInterval) (bs : List Bool) : ℝ :=
  (bs.map fun b ↦ if b then (q₀ : ℝ) else 1 - (q₀ : ℝ)).prod
private theorem weightBool_joinBools {m₁ m₂ : ℕ} (q₀ : unitInterval) (b₁ : Fin m₁ → Bool)
    (mid : Bool) (b₂ : Fin m₂ → Bool) :
    weightBool q₀ (joinBools b₁ mid b₂) =
      weightBool q₀ b₁ * (if mid then (q₀ : ℝ) else 1 - (q₀ : ℝ)) * weightBool q₀ b₂ := by
  have hfn : ∀ {m : ℕ} (b : Fin m → Bool), listWeight q₀ (List.ofFn b) = weightBool q₀ b :=
    fun b ↦ weightList_ofFn q₀ b
  rw [← hfn, ← hfn b₁, ← hfn b₂, ofFn_joinBools]
  simp only [listWeight, List.map_append, List.prod_append, List.map_cons, List.prod_cons]; ring
private noncomputable def expectedRunMSE (q₀ : unitInterval) (N : ℕ) : ℝ :=
  ∑ b : Fin (N - 1) → Bool, weightBool q₀ b * ((boolRuns b).map speckleSegmentMSE).sum
private theorem expectedRunMSE_subadditive (q₀ : unitInterval) {N₁ N₂ : ℕ}
    (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) :
    expectedRunMSE q₀ (N₁ + N₂) ≤ expectedRunMSE q₀ N₁ + expectedRunMSE q₀ N₂ := by
  obtain ⟨m₁, rfl⟩ : ∃ m₁, N₁ = m₁ + 1 := ⟨N₁ - 1, (Nat.sub_add_cancel hN₁).symm⟩
  obtain ⟨m₂, rfl⟩ : ∃ m₂, N₂ = m₂ + 1 := ⟨N₂ - 1, (Nat.sub_add_cancel hN₂).symm⟩
  change (∑ b : Fin (m₁ + 1 + m₂) → Bool,
      weightBool q₀ b * ((boolRuns b).map speckleSegmentMSE).sum) ≤
    (∑ b₁ : Fin m₁ → Bool, weightBool q₀ b₁ * ((boolRuns b₁).map speckleSegmentMSE).sum) +
    (∑ b₂ : Fin m₂ → Bool, weightBool q₀ b₂ * ((boolRuns b₂).map speckleSegmentMSE).sum)
  rw [← Fintype.sum_equiv (splitBoolEquiv m₁ m₂)
    (fun p ↦ weightBool q₀ (splitBoolEquiv m₁ m₂ p) *
      ((boolRuns (splitBoolEquiv m₁ m₂ p)).map speckleSegmentMSE).sum)
    (fun b ↦ weightBool q₀ b * ((boolRuns b).map speckleSegmentMSE).sum) (fun _ ↦ rfl)]
  have hpt : ∀ p : (Fin m₁ → Bool) × Bool × (Fin m₂ → Bool),
      weightBool q₀ (splitBoolEquiv m₁ m₂ p) *
          ((boolRuns (splitBoolEquiv m₁ m₂ p)).map speckleSegmentMSE).sum ≤
        weightBool q₀ p.1 * (if p.2.1 then (q₀ : ℝ) else 1 - (q₀ : ℝ)) * weightBool q₀ p.2.2 *
          (((boolRuns p.1).map speckleSegmentMSE).sum +
            ((boolRuns p.2.2).map speckleSegmentMSE).sum) := by
    rintro ⟨b₁, mid, b₂⟩
    change weightBool q₀ (joinBools b₁ mid b₂) *
        ((boolRuns (joinBools b₁ mid b₂)).map speckleSegmentMSE).sum ≤ _
    rw [weightBool_joinBools, boolRuns_eq_runsOfList (joinBools b₁ mid b₂),
      ofFn_joinBools, boolRuns_eq_runsOfList b₁, boolRuns_eq_runsOfList b₂]
    have hw_mid : 0 ≤ (if mid then (q₀ : ℝ) else 1 - (q₀ : ℝ)) := by
      split_ifs; · exact q₀.2.1
      · exact sub_nonneg.mpr q₀.2.2
    exact mul_le_mul_of_nonneg_left (runsOfList_mse_subadditive _ _ _)
      (mul_nonneg (mul_nonneg (weightBool_nonneg q₀ b₁) hw_mid) (weightBool_nonneg q₀ b₂))
  refine (Finset.sum_le_sum fun p _ ↦ hpt p).trans_eq ?_
  rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, mul_add]
  simp only [Finset.sum_add_distrib]
  have hmid : ∑ mid : Bool, (if mid then (q₀ : ℝ) else 1 - (q₀ : ℝ)) = 1 := by simp
  have ht₁ : (∑ b₁ : Fin m₁ → Bool, ∑ mid : Bool, ∑ b₂ : Fin m₂ → Bool,
      weightBool q₀ b₁ * (if mid then (q₀ : ℝ) else 1 - (q₀ : ℝ)) * weightBool q₀ b₂ *
        ((boolRuns b₁).map speckleSegmentMSE).sum) =
      ∑ b₁ : Fin m₁ → Bool, weightBool q₀ b₁ * ((boolRuns b₁).map speckleSegmentMSE).sum := by
    refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum, sum_weightBool_eq_one m₂ q₀, mul_one]
    rw [← Finset.mul_sum, hmid, mul_one]
  have ht₂ : (∑ b₁ : Fin m₁ → Bool, ∑ mid : Bool, ∑ b₂ : Fin m₂ → Bool,
      weightBool q₀ b₁ * (if mid then (q₀ : ℝ) else 1 - (q₀ : ℝ)) * weightBool q₀ b₂ *
        ((boolRuns b₂).map speckleSegmentMSE).sum) =
      ∑ b₂ : Fin m₂ → Bool, weightBool q₀ b₂ * ((boolRuns b₂).map speckleSegmentMSE).sum := by
    simp_rw [mul_assoc (weightBool q₀ _ * _), ← Finset.mul_sum, mul_assoc (weightBool q₀ _),
      ← Finset.mul_sum, ← Finset.sum_mul, sum_weightBool_eq_one m₁ q₀, hmid, one_mul]
  rw [ht₁, ht₂]
private theorem expectedRunMSE_mul_le (q₀ : unitInterval) {n : ℕ} (hn : 1 ≤ n) :
    ∀ k : ℕ, expectedRunMSE q₀ ((k + 1) * n) ≤ ((k + 1 : ℕ) : ℝ) * expectedRunMSE q₀ n
  | 0 => by simp
  | k + 1 => by
    have ih := expectedRunMSE_mul_le q₀ hn k
    have hkn : 1 ≤ (k + 1) * n := hn.trans (Nat.le_mul_of_pos_left n (Nat.succ_pos k))
    have hmul : (k + 1 + 1) * n = (k + 1) * n + n := by ring
    calc expectedRunMSE q₀ ((k + 1 + 1) * n)
        ≤ expectedRunMSE q₀ ((k + 1) * n) + expectedRunMSE q₀ n :=
          hmul ▸ expectedRunMSE_subadditive q₀ hkn hn
      _ ≤ ((k + 1 + 1 : ℕ) : ℝ) * expectedRunMSE q₀ n := by push_cast at ih ⊢; linarith

/-- Rational lower bound `x^2 / (2 x + 6) ≤ x - log (1 + x)` for all `x ≥ 0`. -/
theorem cor_log_bound {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 / (2 * x + 6) ≤ x - Real.log (1 + x) :=
  (div_le_div_of_nonneg_left (sq_nonneg x) (by linarith : 0 < 2 * (1 + x))
    (by linarith)).trans (log_sub_quad_le hx)

private theorem rate_lb_of_ge {v₀ w : ℝ} (hv₀ : 0 < v₀) (hw : v₀ ≤ w) :
    v₀ ^ 2 / (2 * v₀ + 6) ≤ w + Real.log (1 / (1 + w)) := by
  have hw_pos : 0 < w := hv₀.trans_le hw
  rw [Real.log_div one_ne_zero (by linarith), Real.log_one, zero_sub, ← sub_eq_add_neg]
  refine (show v₀ ^ 2 / (2 * v₀ + 6) ≤ w ^ 2 / (2 * w + 6) by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have : w ^ 2 * (2 * v₀ + 6) - v₀ ^ 2 * (2 * w + 6) =
        (w - v₀) * (2 * w * v₀ + 6 * (w + v₀)) := by ring
    linarith [mul_nonneg (by linarith : 0 ≤ w - v₀)
      (by positivity : 0 ≤ 2 * w * v₀ + 6 * (w + v₀))]).trans (cor_log_bound hw_pos.le)
private theorem exp_neg_le_factorial_div {y A : ℝ} (hy : 0 < y) (hA : y ≤ A) (k : ℕ) :
    Real.exp (-A) ≤ (k.factorial : ℝ) / y ^ k :=
  (Real.exp_neg y ▸ Real.exp_le_exp.mpr (by linarith) : Real.exp (-A) ≤ (Real.exp y)⁻¹).trans
    ((inv_anti₀ (div_pos (pow_pos hy k) (Nat.cast_pos.mpr (Nat.factorial_pos k)))
      (Real.pow_div_factorial_le_exp y hy.le k)).trans_eq (inv_div _ _))

private theorem exists_chernoff_tail_const {q₀ : unitInterval} (hq₀ : 0 < (q₀ : ℝ))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C_δ : ℝ, 0 < C_δ ∧ ∀ {N : ℕ}, 1 ≤ N → 2 ≤ (1 - δ) * (N : ℝ) * (q₀ : ℝ) →
      let M : ℕ := ⌊(1 - δ) * (N : ℝ) * (q₀ : ℝ)⌋₊
      let t₂ : ℝ := (N : ℝ) / (M : ℝ) - 1 / (q₀ : ℝ)
      2 * ((N : ℝ) + (1 + (q₀ : ℝ) * t₂) / ((q₀ : ℝ) ^ 2 * t₂)) *
          Real.exp (-(M : ℝ) * ((q₀ : ℝ) * t₂ + Real.log (1 / (1 + (q₀ : ℝ) * t₂)))) ≤ C_δ := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  let u₀ : ℝ := δ / (1 - δ)
  have hu₀ : 0 < u₀ := div_pos hδ0 h1δ
  let c_δ : ℝ := u₀ ^ 2 / (2 * u₀ + 6)
  let α_δ : ℝ := (1 / 2) * (1 - δ) * (q₀ : ℝ) * c_δ
  have hα_δ : 0 < α_δ := by positivity
  let B_δ : ℝ := (1 + u₀) / ((q₀ : ℝ) * u₀)
  refine ⟨4 * (1 + B_δ) / α_δ ^ 2, by positivity, fun {N} hN hNq ↦ ?_⟩; intro M t₂
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hM_le : (M : ℝ) ≤ (1 - δ) * (N : ℝ) * (q₀ : ℝ) := Nat.floor_le (by linarith)
  have hM_half : (1 / 2) * (1 - δ) * (N : ℝ) * (q₀ : ℝ) ≤ (M : ℝ) :=
    by linarith [Nat.sub_one_lt_floor ((1 - δ) * (N : ℝ) * (q₀ : ℝ))]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  set u : ℝ := (q₀ : ℝ) * t₂
  have hu_ge : u₀ ≤ u := by
    have hu_eq : 1 + u = (N : ℝ) * (q₀ : ℝ) / (M : ℝ) := by
      dsimp only [u, t₂]; field_simp [hq₀.ne', hM_pos.ne']; ring
    have h1u : 1 / (1 - δ) ≤ 1 + u := by rw [hu_eq, div_le_div_iff₀ h1δ hM_pos, one_mul]; linarith
    linarith [show 1 / (1 - δ) - 1 = u₀ by dsimp only [u₀]; field_simp [h1δ.ne']; ring]
  have hu_pos : 0 < u := hu₀.trans_le hu_ge
  have hexp_arg : α_δ * (N : ℝ) ≤ (M : ℝ) * (u + Real.log (1 / (1 + u))) := by
    rw [show α_δ * (N : ℝ) = ((1 / 2) * (1 - δ) * (N : ℝ) * (q₀ : ℝ)) * c_δ by
      dsimp only [α_δ]; ring]
    exact mul_le_mul hM_half (rate_lb_of_ge hu₀ hu_ge) (by positivity) hM_pos.le
  have hexp_le :
      Real.exp (-(M : ℝ) * (u + Real.log (1 / (1 + u)))) ≤ 2 / (α_δ ^ 2 * (N : ℝ) ^ 2) := by
    rw [neg_mul]
    exact (exp_neg_le_factorial_div (by positivity) hexp_arg 2).trans_eq
      (by norm_num [Nat.factorial]; ring)
  have hcoef_le : (1 + u) / ((q₀ : ℝ) ^ 2 * t₂) ≤ B_δ := by
    rw [show (q₀ : ℝ) ^ 2 * t₂ = (q₀ : ℝ) * u by dsimp only [u]; ring]
    dsimp only [B_δ]; rw [div_le_div_iff₀ (mul_pos hq₀ hu_pos) (mul_pos hq₀ hu₀)]
    linarith [show (1 + u₀) * ((q₀ : ℝ) * u) - (1 + u) * ((q₀ : ℝ) * u₀) =
      (q₀ : ℝ) * (u - u₀) by ring, mul_nonneg hq₀.le (by linarith : 0 ≤ u - u₀)]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  exact (mul_le_mul (by linarith [le_mul_of_one_le_right (by positivity : 0 ≤ B_δ) hN1] :
      2 * ((N : ℝ) + (1 + u) / ((q₀ : ℝ) ^ 2 * t₂)) ≤ 2 * ((1 + B_δ) * (N : ℝ)))
    hexp_le (Real.exp_pos _).le (by positivity)).trans
    ((show (2 * ((1 + B_δ) * (N : ℝ))) * (2 / (α_δ ^ 2 * (N : ℝ) ^ 2)) =
        (4 * (1 + B_δ) / α_δ ^ 2) / (N : ℝ) by field_simp [hα_δ.ne', hN_pos.ne']; ring).trans_le
      (div_le_self (by positivity) hN1))

/-- Exact finite-horizon Fekete renewal lower bound for `Bernoulli(q_0)` coin-flip segment runs:
`q_0 E_{T ~ Geom(q_0)}[speckleSegmentMSE T] ≤ (1 / n) ∑_b weightBool q_0 b ∑_r MSE_r`. -/
theorem bernoulli_segMSE_ge_limit {q₀ : unitInterval} (hq₀ : 0 < (q₀ : ℝ))
    {n : ℕ} (hn : 1 ≤ n) :
    (q₀ : ℝ) * (∑' m : ℕ,
        if 1 ≤ m then speckleSegmentMSE m * ((1 - (q₀ : ℝ)) ^ (m - 1) * (q₀ : ℝ)) else 0) ≤
      (1 / (n : ℝ)) * ∑ b : Fin (n - 1) → Bool,
        weightBool q₀ b * ((boolRuns b).map speckleSegmentMSE).sum := by
  set μ_seg : ℝ := ∑' m : ℕ,
    if 1 ≤ m then speckleSegmentMSE m * ((1 - (q₀ : ℝ)) ^ (m - 1) * (q₀ : ℝ)) else 0
  have h1q : 0 ≤ 1 - (q₀ : ℝ) := sub_nonneg.mpr q₀.2.2
  have hμ_nonneg : 0 ≤ μ_seg := tsum_nonneg fun m ↦ by
    split_ifs; · exact mul_nonneg (speckleSegmentMSE_nonneg m) (by positivity)
    · exact le_rfl
  change (q₀ : ℝ) * μ_seg ≤ (1 / (n : ℝ)) * expectedRunMSE q₀ n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdelta_bound : ∀ {δ : ℝ}, 0 < δ → δ < 1 →
      (1 - δ) * (q₀ : ℝ) * μ_seg ≤ (1 / (n : ℝ)) * expectedRunMSE q₀ n := by
    intro δ hδ0 hδ1
    have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
    obtain ⟨C_δ, hC_δ, htail_fn⟩ := exists_chernoff_tail_const hq₀ hδ0 hδ1
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    obtain ⟨K₀, hK₀⟩ := exists_nat_ge
      (max (2 / ((1 - δ) * (n : ℝ) * (q₀ : ℝ))) ((μ_seg + C_δ) / (η * (n : ℝ))))
    set N : ℕ := (K₀ + 1) * n
    have hN_pos : 1 ≤ N := hn.trans (Nat.le_mul_of_pos_left n (Nat.succ_pos K₀))
    have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have hK_gt : max (2 / ((1 - δ) * (n : ℝ) * (q₀ : ℝ)))
        ((μ_seg + C_δ) / (η * (n : ℝ))) ≤ ((K₀ + 1 : ℕ) : ℝ) := hK₀.trans (by push_cast; linarith)
    have hN_eq : (N : ℝ) = ((K₀ + 1 : ℕ) : ℝ) * (n : ℝ) := by dsimp only [N]; push_cast; rfl
    have hNq_ge2 : 2 ≤ (1 - δ) * (N : ℝ) * (q₀ : ℝ) := by
      linarith [(div_le_iff₀ (by positivity)).mp ((le_max_left _ _).trans hK_gt),
        show ((K₀ + 1 : ℕ) : ℝ) * ((1 - δ) * (n : ℝ) * (q₀ : ℝ)) =
          (1 - δ) * (N : ℝ) * (q₀ : ℝ) by rw [hN_eq]; ring]
    have hrem_le_η : (μ_seg + C_δ) / (N : ℝ) ≤ η := (div_le_iff₀ hN_real_pos).mpr
      (by linarith [(div_le_iff₀ (by positivity)).mp ((le_max_right _ _).trans hK_gt),
        show ((K₀ + 1 : ℕ) : ℝ) * (η * (n : ℝ)) = η * (N : ℝ) by rw [hN_eq]; ring])
    set M : ℕ := ⌊(1 - δ) * (N : ℝ) * (q₀ : ℝ)⌋₊
    have hM_gt : (1 - δ) * (N : ℝ) * (q₀ : ℝ) - 1 < (M : ℝ) := Nat.sub_one_lt_floor _
    have hM_pos : 1 ≤ M := (Nat.le_floor_iff (by linarith)).mpr (by norm_num; linarith)
    have hM_lt : (M : ℝ) < (N : ℝ) * (q₀ : ℝ) := by
      linarith [Nat.floor_le (by linarith : 0 ≤ (1 - δ) * (N : ℝ) * (q₀ : ℝ)),
        mul_lt_mul_of_pos_right (sub_lt_self 1 hδ0) (by positivity : 0 < (N : ℝ) * q₀)]
    obtain ⟨m, hm_eq⟩ : ∃ m, N = m + 1 := ⟨N - 1, (Nat.sub_add_cancel hN_pos).symm⟩
    have hE_eq : expectedRunMSE q₀ N =
        ∑ b : Fin m → Bool, weightBool q₀ b * ((boolRuns b).map speckleSegmentMSE).sum := by
      rw [hm_eq]; rfl
    have hcomb := (truncated_geom_segMSE_sum_ge hq₀ hM_pos (by omega : 1 ≤ m + 1)
      (by rwa [← hm_eq])).trans (hE_eq ▸ bernoulli_segMSE_sum_ge q₀ M m)
    rw [← hm_eq] at hcomb
    have hdiv := div_le_div_of_nonneg_right
      (by linarith [htail_fn hN_pos hNq_ge2, mul_le_mul_of_nonneg_right hM_gt.le hμ_nonneg,
        expectedRunMSE_mul_le q₀ hn K₀] :
        ((1 - δ) * (N : ℝ) * (q₀ : ℝ) - 1) * μ_seg - C_δ ≤
          ((K₀ + 1 : ℕ) : ℝ) * expectedRunMSE q₀ n) hN_real_pos.le
    have hK_ne : ((K₀ + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero K₀)
    have hlhs : (((1 - δ) * (N : ℝ) * (q₀ : ℝ) - 1) * μ_seg - C_δ) / (N : ℝ) =
        (1 - δ) * (q₀ : ℝ) * μ_seg - (μ_seg + C_δ) / (N : ℝ) := by
      field_simp [hN_real_pos.ne']; ring
    have hrhs : (((K₀ + 1 : ℕ) : ℝ) * expectedRunMSE q₀ n) / (N : ℝ) =
        (1 / (n : ℝ)) * expectedRunMSE q₀ n := by rw [hN_eq]; field_simp [hK_ne, hn_pos.ne']
    rw [hlhs, hrhs] at hdiv; linarith
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ : ℝ := min (1 / 2) (ε / ((q₀ : ℝ) * μ_seg + 1))
  have hδ_le : δ * ((q₀ : ℝ) * μ_seg) ≤ ε :=
    (mul_le_mul (min_le_right _ _) (by linarith) (by positivity) (by positivity)).trans_eq
      (div_mul_cancel₀ ε (by positivity))
  have hdb := hdelta_bound (δ := δ) (lt_min (by norm_num) (by positivity))
    (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
  linarith [show (1 - δ) * (q₀ : ℝ) * μ_seg =
    (q₀ : ℝ) * μ_seg - δ * ((q₀ : ℝ) * μ_seg) by ring]

/-! ### Section 2: Finite-sample concentration penalty `υ_n` and `O(n^{-1/4})` convergence rate -/

/-- Finite-sample concentration penalty `υ_n` for bounded-support `[x_m, x_M]` Markov sources. -/
noncomputable def upsilonTerm (q₀ : unitInterval) (xM ε : ℝ) (n : ℕ) : ℝ :=
  let M₁ : ℕ := ⌊(n : ℝ) * (q₀ : ℝ) * (1 + ε)⌋₊
  let M₂ : ℕ := ⌊(n : ℝ) * (q₀ : ℝ) * (1 - ε)⌋₊
  let t₁ : ℝ := 1 / (q₀ : ℝ) - (n : ℝ) / (M₁ : ℝ)
  let t₂ : ℝ := (n : ℝ) / (M₂ : ℝ) - 1 / (q₀ : ℝ)
  2 * xM ^ 2 * (ε / (1 - ε) +
    (n : ℝ) * (q₀ : ℝ) *
      Real.exp (-(M₁ : ℝ) * ((q₀ : ℝ) * t₁ + Real.log (1 / (1 + (q₀ : ℝ) * t₁)))) +
    (n : ℝ) * (q₀ : ℝ) *
      Real.exp (-(M₂ : ℝ) * ((q₀ : ℝ) * t₂ + Real.log (1 / (1 + (q₀ : ℝ) * t₂)))))

/-- Explicit unfolding of `upsilonTerm`. -/
theorem upsilonTerm_def (q₀ : unitInterval) (xM ε : ℝ) (n : ℕ) :
    upsilonTerm q₀ xM ε n =
      let M₁ : ℕ := ⌊(n : ℝ) * (q₀ : ℝ) * (1 + ε)⌋₊
      let M₂ : ℕ := ⌊(n : ℝ) * (q₀ : ℝ) * (1 - ε)⌋₊
      let t₁ : ℝ := 1 / (q₀ : ℝ) - (n : ℝ) / (M₁ : ℝ)
      let t₂ : ℝ := (n : ℝ) / (M₂ : ℝ) - 1 / (q₀ : ℝ)
      2 * xM ^ 2 * (ε / (1 - ε) + (n : ℝ) * (q₀ : ℝ) *
          Real.exp (-(M₁ : ℝ) * ((q₀ : ℝ) * t₁ + Real.log (1 / (1 + (q₀ : ℝ) * t₁)))) +
        (n : ℝ) * (q₀ : ℝ) *
          Real.exp (-(M₂ : ℝ) * ((q₀ : ℝ) * t₂ + Real.log (1 / (1 + (q₀ : ℝ) * t₂))))) := by rfl

/-- Domain positivity guards for `M_1, M_2, t_1, t_2` and nonnegativity of `upsilonTerm`. -/
theorem upsilonTerm_guards_and_nonneg {q₀ : unitInterval} (hq₀ : 0 < (q₀ : ℝ))
    {xM ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {n : ℕ}
    (hM₂ : 1 ≤ (n : ℝ) * (q₀ : ℝ) * (1 - ε)) (hM₁ : 1 ≤ (n : ℝ) * (q₀ : ℝ) * ε) :
    1 ≤ ⌊(n : ℝ) * (q₀ : ℝ) * (1 + ε)⌋₊ ∧ 1 ≤ ⌊(n : ℝ) * (q₀ : ℝ) * (1 - ε)⌋₊ ∧
      0 < 1 / (q₀ : ℝ) - (n : ℝ) / (⌊(n : ℝ) * (q₀ : ℝ) * (1 + ε)⌋₊ : ℝ) ∧
      0 < (n : ℝ) / (⌊(n : ℝ) * (q₀ : ℝ) * (1 - ε)⌋₊ : ℝ) - 1 / (q₀ : ℝ) ∧
      0 ≤ upsilonTerm q₀ xM ε n := by
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
  have hnq_pos : 0 < (n : ℝ) * (q₀ : ℝ) := by
    by_contra! hle; linarith [mul_nonpos_of_nonpos_of_nonneg hle h1ε_pos.le]
  have hf₁ : 1 ≤ ⌊(n : ℝ) * (q₀ : ℝ) * (1 + ε)⌋₊ :=
    (Nat.le_floor_iff (by nlinarith)).mpr (by norm_num; nlinarith)
  have hf₂ : 1 ≤ ⌊(n : ℝ) * (q₀ : ℝ) * (1 - ε)⌋₊ :=
    (Nat.le_floor_iff (by linarith)).mpr (by norm_num; linarith)
  refine ⟨hf₁, hf₂, ?_, ?_, by rw [upsilonTerm_def]; positivity⟩
  · rw [sub_pos, div_lt_div_iff₀ (Nat.cast_pos.mpr hf₁) hq₀, one_mul]
    linarith [Nat.sub_one_lt_floor ((n : ℝ) * (q₀ : ℝ) * (1 + ε))]
  · rw [sub_pos, div_lt_div_iff₀ hq₀ (Nat.cast_pos.mpr hf₂), one_mul]
    nlinarith [Nat.floor_le (by linarith : 0 ≤ (n : ℝ) * (q₀ : ℝ) * (1 - ε))]
private theorem rpow_quarter_props {x : ℝ} (hx : 16 ≤ x) :
    ∃ u : ℝ, 2 ≤ u ∧ 8 ≤ u ^ 3 ∧ u ^ 4 = x ∧ x ^ (-(1 / 4 : ℝ)) = 1 / u := by
  let u : ℝ := x ^ (1 / 4 : ℝ)
  have hx_pos : 0 < x := by linarith
  have hu2 : 2 ≤ u := (show (2 : ℝ) = (16 : ℝ) ^ (1 / 4 : ℝ) by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 4,
        ← Real.rpow_mul (by norm_num)]; norm_num) ▸
      Real.rpow_le_rpow (by norm_num) hx (by norm_num)
  have hu2_sq : 4 ≤ u ^ 2 := by nlinarith
  refine ⟨u, hu2, by nlinarith, ?_, ?_⟩
  · dsimp only [u]; rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hx_pos.le]; norm_num
  · dsimp only [u]
    rw [show -(1 / 4 : ℝ) = -(1 / 4) by rfl, Real.rpow_neg hx_pos.le, inv_eq_one_div]

/-- Quantitative lower bound `(1 / 4) x^{-1/4} ≤ 1 - x / ⌊x (1 + x^{-1/4})⌋₊` for `x ≥ 16`. -/
theorem cor_omega1_bound {x : ℝ} (hx : 16 ≤ x) :
    (1 / 4 : ℝ) * x ^ (-(1 / 4 : ℝ)) ≤ 1 - x / (⌊x * (1 + x ^ (-(1 / 4 : ℝ)))⌋₊ : ℝ) := by
  obtain ⟨u, hu2, hu3, hu4, hneg⟩ := rpow_quarter_props hx
  have hu_pos : 0 < u := by linarith
  have harg : x * (1 + x ^ (-(1 / 4 : ℝ))) = u ^ 4 + u ^ 3 := by
    rw [hneg, ← hu4]; field_simp [hu_pos.ne']
  set M₁ : ℕ := ⌊x * (1 + x ^ (-(1 / 4 : ℝ)))⌋₊
  have hM₁_gt : u ^ 4 + u ^ 3 - 1 < (M₁ : ℝ) := harg ▸ Nat.sub_one_lt_floor _
  have hden_pos : 0 < u ^ 4 + u ^ 3 - 1 := by nlinarith
  have hdiv_le : x / (M₁ : ℝ) ≤ u ^ 4 / (u ^ 4 + u ^ 3 - 1) :=
    hu4 ▸ div_le_div_of_nonneg_left (by positivity) hden_pos hM₁_gt.le
  rw [hneg]
  have hrat : (1 / 4 : ℝ) * (1 / u) ≤ 1 - u ^ 4 / (u ^ 4 + u ^ 3 - 1) := by
    rw [show 1 - u ^ 4 / (u ^ 4 + u ^ 3 - 1) = (u ^ 3 - 1) / (u ^ 4 + u ^ 3 - 1) by
        rw [one_sub_div hden_pos.ne']; ring,
      show (1 / 4 : ℝ) * (1 / u) = 1 / (4 * u) by ring,
      div_le_div_iff₀ (by positivity) hden_pos, one_mul]
    linarith [show (u ^ 3 - 1) * (4 * u) - (u ^ 4 + u ^ 3 - 1) =
        (u - 2) * (3 * u ^ 3 + 5 * u ^ 2 + 10 * u + 16) + 33 by ring,
      mul_nonneg (by linarith : 0 ≤ u - 2)
        (by positivity : 0 ≤ 3 * u ^ 3 + 5 * u ^ 2 + 10 * u + 16)]
  linarith

/-- Quantitative lower bound `x^{-1/4} ≤ x / ⌊x (1 - x^{-1/4})⌋₊ - 1` for `x ≥ 16`. -/
theorem cor_omega2_bound {x : ℝ} (hx : 16 ≤ x) :
    x ^ (-(1 / 4 : ℝ)) ≤ x / (⌊x * (1 - x ^ (-(1 / 4 : ℝ)))⌋₊ : ℝ) - 1 := by
  obtain ⟨u, hu2, hu3, hu4, hneg⟩ := rpow_quarter_props hx
  have hu_pos : 0 < u := by linarith
  have harg : x * (1 - x ^ (-(1 / 4 : ℝ))) = u ^ 4 - u ^ 3 := by
    rw [hneg, ← hu4]; field_simp [hu_pos.ne']
  have hdiff_ge : 8 ≤ u ^ 4 - u ^ 3 := by nlinarith [show u ^ 4 - u ^ 3 = u ^ 3 * (u - 1) by ring]
  set M₂ : ℕ := ⌊x * (1 - x ^ (-(1 / 4 : ℝ)))⌋₊
  have hM₂_le : (M₂ : ℝ) ≤ u ^ 4 - u ^ 3 := harg ▸ Nat.floor_le (by rw [harg]; linarith)
  have hM₂_ge1 : 1 ≤ M₂ :=
    (Nat.le_floor_iff (by rw [harg]; linarith)).mpr (by rw [harg]; norm_num; linarith)
  have hdiv_ge : u ^ 4 / (u ^ 4 - u ^ 3) ≤ x / (M₂ : ℝ) :=
    hu4 ▸ div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hM₂_ge1) hM₂_le
  have hu1_pos : 0 < u - 1 := by linarith
  rw [hneg]; linarith [show u ^ 4 / (u ^ 4 - u ^ 3) - 1 = 1 / (u - 1) by
    rw [sub_eq_iff_eq_add, div_eq_iff (by linarith)]; field_simp [hu1_pos.ne']; ring,
    one_div_le_one_div_of_le hu1_pos (by linarith : u - 1 ≤ u)]

/-- Explicit `x^{-1/3}` lower bound and `Ω(x^{-1/3})` order for `1 - x / ⌊x (1 + x^{-1/4})⌋₊`. -/
theorem cor_omega1 :
    (∀ x : ℝ, (4 : ℝ) ^ (12 : ℕ) ≤ x →
      x ^ (-(1 / 3 : ℝ)) ≤ 1 - x / (⌊x * (1 + x ^ (-(1 / 4 : ℝ)))⌋₊ : ℝ)) ∧
    (fun x : ℝ ↦ x ^ (-(1 / 3 : ℝ))) =O[atTop]
      (fun x : ℝ ↦ 1 - x / (⌊x * (1 + x ^ (-(1 / 4 : ℝ)))⌋₊ : ℝ)) := by
  have hpt : ∀ x : ℝ, (4 : ℝ) ^ (12 : ℕ) ≤ x →
      x ^ (-(1 / 3 : ℝ)) ≤ 1 - x / (⌊x * (1 + x ^ (-(1 / 4 : ℝ)))⌋₊ : ℝ) := fun x hx ↦ by
    have hx16 : 16 ≤ x := by norm_num at hx; linarith
    have hx_pos : 0 < x := by linarith
    have h4 : (4 : ℝ) ≤ x ^ (1 / 12 : ℝ) :=
      (show (4 : ℝ) = ((4 : ℝ) ^ (12 : ℕ)) ^ (1 / 12 : ℝ) by
        rw [← Real.rpow_natCast (4 : ℝ) 12, ← Real.rpow_mul (by norm_num)]; norm_num) ▸
        Real.rpow_le_rpow (by positivity) hx (by norm_num)
    have hexp : x ^ (-(1 / 4 : ℝ)) = x ^ (-(1 / 3 : ℝ)) * x ^ (1 / 12 : ℝ) := by
      rw [← Real.rpow_add hx_pos]; congr 1; norm_num
    have hpos3 : 0 < x ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hx_pos _
    exact (show x ^ (-(1 / 3 : ℝ)) ≤ (1 / 4 : ℝ) * x ^ (-(1 / 4 : ℝ)) by
      rw [hexp]; nlinarith).trans (cor_omega1_bound hx16)
  refine ⟨hpt, Asymptotics.IsBigO.of_bound 1
    (Filter.eventually_atTop.mpr ⟨4 ^ 12, fun x hx ↦ ?_⟩)⟩
  have hb := hpt x hx
  have hpos3 : 0 ≤ x ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg (by norm_num at hx; linarith) _
  rw [Real.norm_of_nonneg hpos3, Real.norm_of_nonneg (by linarith), one_mul]; exact hb

/-- Explicit `x^{-1/3}` lower bound and `Ω(x^{-1/3})` order for `x / ⌊x (1 - x^{-1/4})⌋₊ - 1`. -/
theorem cor_omega2 :
    (∀ x : ℝ, 16 ≤ x →
      x ^ (-(1 / 3 : ℝ)) ≤ x / (⌊x * (1 - x ^ (-(1 / 4 : ℝ)))⌋₊ : ℝ) - 1) ∧
    (fun x : ℝ ↦ x ^ (-(1 / 3 : ℝ))) =O[atTop]
      (fun x : ℝ ↦ x / (⌊x * (1 - x ^ (-(1 / 4 : ℝ)))⌋₊ : ℝ) - 1) := by
  have hpt : ∀ x : ℝ, 16 ≤ x →
      x ^ (-(1 / 3 : ℝ)) ≤ x / (⌊x * (1 - x ^ (-(1 / 4 : ℝ)))⌋₊ : ℝ) - 1 := fun x hx ↦
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans (cor_omega2_bound hx)
  refine ⟨hpt, Asymptotics.IsBigO.of_bound 1 (Filter.eventually_atTop.mpr ⟨16, fun x hx ↦ ?_⟩)⟩
  have hb := hpt x hx
  have hpos3 : 0 ≤ x ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_of_nonneg hpos3, Real.norm_of_nonneg (by linarith), one_mul]; exact hb

private theorem u_pow4_exp_bound {u A : ℝ} (hu : 2 ≤ u) (hA : u ^ 2 / 128 ≤ A) :
    u ^ 4 * Real.exp (-A) ≤ 12582912 * (1 / u) := by
  have hu_pos : 0 < u := by linarith
  have h1 := mul_le_mul_of_nonneg_left
    (exp_neg_le_factorial_div (by positivity : 0 < u ^ 2 / 128) hA 3) (by positivity : 0 ≤ u ^ 4)
  have h2 : u ^ 4 * ((Nat.factorial 3 : ℝ) / (u ^ 2 / 128) ^ 3) = 12582912 * (1 / u ^ 2) := by
    rw [show (Nat.factorial 3 : ℝ) = 6 by norm_num]; field_simp [hu_pos.ne']; norm_num
  exact (h1.trans_eq h2).trans
    (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hu_pos (by nlinarith)) (by norm_num))

private theorem upsilonTerm_le_of_ge_16 {q₀ : unitInterval} (hq₀ : 0 < (q₀ : ℝ))
    (xM : ℝ) {n : ℕ} (hx16 : 16 ≤ (n : ℝ) * (q₀ : ℝ)) :
    0 ≤ upsilonTerm q₀ xM (((n : ℝ) * (q₀ : ℝ)) ^ (-(1 / 4 : ℝ))) n ∧
      upsilonTerm q₀ xM (((n : ℝ) * (q₀ : ℝ)) ^ (-(1 / 4 : ℝ))) n ≤
        (2 * xM ^ 2 * 25165826 * (q₀ : ℝ) ^ (-(1 / 4 : ℝ))) * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
  set x : ℝ := (n : ℝ) * (q₀ : ℝ)
  obtain ⟨u, hu2, hu3_ge8, hu4, hneg⟩ := rpow_quarter_props hx16
  have hu_pos : 0 < u := by linarith
  set ε : ℝ := x ^ (-(1 / 4 : ℝ))
  have hε0 : 0 < ε := by rw [hneg]; positivity
  have hε_half : ε ≤ 1 / 2 := hneg ▸ one_div_le_one_div_of_le (by norm_num) hu2
  have hxε : x * ε = u ^ 3 := by rw [hneg, ← hu4]; field_simp [hu_pos.ne']
  obtain ⟨hf₁, hf₂, _, _, hups_nonneg⟩ := upsilonTerm_guards_and_nonneg (xM := xM) hq₀ hε0
    (by linarith) (by nlinarith) (by linarith)
  refine ⟨hups_nonneg, ?_⟩
  rw [upsilonTerm_def]; dsimp only
  set M₁ : ℕ := ⌊x * (1 + ε)⌋₊
  set M₂ : ℕ := ⌊x * (1 - ε)⌋₊
  set t₁ : ℝ := 1 / (q₀ : ℝ) - (n : ℝ) / (M₁ : ℝ)
  set t₂ : ℝ := (n : ℝ) / (M₂ : ℝ) - 1 / (q₀ : ℝ)
  have hM₁_pos : 0 < (M₁ : ℝ) := Nat.cast_pos.mpr hf₁
  have hM₂_pos : 0 < (M₂ : ℝ) := Nat.cast_pos.mpr hf₂
  have hw₁_ge : 1 / (4 * u) ≤ (q₀ : ℝ) * t₁ := by
    have heq : (q₀ : ℝ) * t₁ = 1 - x / (M₁ : ℝ) := by
      dsimp only [t₁, x]; field_simp [hq₀.ne', hM₁_pos.ne']
    rw [heq, show 1 / (4 * u) = (1 / 4 : ℝ) * ε by rw [hneg]; ring]; exact cor_omega1_bound hx16
  have hw₂_ge : 1 / u ≤ (q₀ : ℝ) * t₂ := by
    have heq : (q₀ : ℝ) * t₂ = x / (M₂ : ℝ) - 1 := by
      dsimp only [t₂, x]; field_simp [hq₀.ne', hM₂_pos.ne']
    rw [heq, ← hneg]; exact cor_omega2_bound hx16
  have hrate₁ : 1 / (128 * u ^ 2) ≤ (q₀ : ℝ) * t₁ + Real.log (1 / (1 + (q₀ : ℝ) * t₁)) := by
    have h8 : (8 : ℝ) ≤ 4 * u := by linarith
    have hden : 2 * (1 / (4 * u)) + 6 ≤ 8 := by
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 8) h8]
    have heq : 1 / (128 * u ^ 2) = (1 / (4 * u)) ^ 2 / 8 := by field_simp [hu_pos.ne']; ring
    exact (heq.trans_le (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden)).trans
      (rate_lb_of_ge (by positivity) hw₁_ge)
  have hrate₂ : 1 / (7 * u ^ 2) ≤ (q₀ : ℝ) * t₂ + Real.log (1 / (1 + (q₀ : ℝ) * t₂)) := by
    have hden : 2 * (1 / u) + 6 ≤ 7 := by linarith [one_div_le_one_div_of_le (by norm_num) hu2]
    have heq : 1 / (7 * u ^ 2) = (1 / u) ^ 2 / 7 := by field_simp [hu_pos.ne']
    exact (heq.trans_le (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden)).trans
      (rate_lb_of_ge (by positivity) hw₂_ge)
  have hM₁_ge_u4 : u ^ 4 ≤ (M₁ : ℝ) := by linarith [Nat.sub_one_lt_floor (x * (1 + ε)), hu4, hxε]
  have hM₂_ge_u4_4 : u ^ 4 / 4 ≤ (M₂ : ℝ) := by
    have : u ^ 4 - u ^ 3 - 1 - u ^ 4 / 4 =
        (1 / 4 : ℝ) * ((u - 2) * (3 * u ^ 3 + 2 * u ^ 2 + 4 * u + 8) + 12) := by ring
    linarith [Nat.sub_one_lt_floor (x * (1 - ε)), hu4, hxε, mul_nonneg (by linarith : 0 ≤ u - 2)
      (by positivity : 0 ≤ 3 * u ^ 3 + 2 * u ^ 2 + 4 * u + 8)]
  have hA₁ : u ^ 2 / 128 ≤ (M₁ : ℝ) * ((q₀ : ℝ) * t₁ + Real.log (1 / (1 + (q₀ : ℝ) * t₁))) := by
    rw [show u ^ 2 / 128 = u ^ 4 * (1 / (128 * u ^ 2)) by field_simp [hu_pos.ne']]
    exact mul_le_mul hM₁_ge_u4 hrate₁ (by positivity) hM₁_pos.le
  have hA₂ : u ^ 2 / 128 ≤ (M₂ : ℝ) * ((q₀ : ℝ) * t₂ + Real.log (1 / (1 + (q₀ : ℝ) * t₂))) := by
    refine (by linarith [sq_nonneg u] : u ^ 2 / 128 ≤ u ^ 2 / 28).trans ?_
    rw [show u ^ 2 / 28 = (u ^ 4 / 4) * (1 / (7 * u ^ 2)) by field_simp [hu_pos.ne']; ring]
    exact mul_le_mul hM₂_ge_u4_4 hrate₂ (by positivity) hM₂_pos.le
  have hb₁ : x * Real.exp (-(M₁ : ℝ) * ((q₀ : ℝ) * t₁ + Real.log (1 / (1 + (q₀ : ℝ) * t₁)))) ≤
      12582912 * ε := by rw [← hu4, hneg, neg_mul]; exact u_pow4_exp_bound hu2 hA₁
  have hb₂ : x * Real.exp (-(M₂ : ℝ) * ((q₀ : ℝ) * t₂ + Real.log (1 / (1 + (q₀ : ℝ) * t₂)))) ≤
      12582912 * ε := by rw [← hu4, hneg, neg_mul]; exact u_pow4_exp_bound hu2 hA₂
  have hb₀ : ε / (1 - ε) ≤ 2 * ε := by rw [div_le_iff₀ (by linarith)]; nlinarith
  have hε_split : ε = (q₀ : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
    dsimp only [ε, x]; rw [Real.mul_rpow (Nat.cast_nonneg n) hq₀.le, mul_comm]
  exact (mul_le_mul_of_nonneg_left (show _ ≤ 25165826 * ε by linarith)
    (by positivity : 0 ≤ 2 * xM ^ 2)).trans_eq (by rw [hε_split]; ring)

/-- Asymptotic `O(n^{-1/4})` convergence rate of `upsilonTerm` at `ε = (n q_0)^{-1/4}`. -/
theorem upsilonTerm_isBigO {q₀ : unitInterval} (hq₀ : 0 < (q₀ : ℝ)) (xM : ℝ) :
    (fun n : ℕ ↦ upsilonTerm q₀ xM (((n : ℝ) * (q₀ : ℝ)) ^ (-(1 / 4 : ℝ))) n) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 4 : ℝ))) := by
  refine Asymptotics.IsBigO.of_bound (2 * xM ^ 2 * 25165826 * (q₀ : ℝ) ^ (-(1 / 4 : ℝ))) ?_
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (16 / (q₀ : ℝ))
  refine Filter.eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩
  obtain ⟨hnonneg, hub⟩ := upsilonTerm_le_of_ge_16 hq₀ xM
    ((div_le_iff₀ hq₀).mp (hN₀.trans (Nat.cast_le.mpr hn)))
  rwa [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]

/-! ### Section 3: Constant comparisons and counterexample bracket positivity -/

/-- Strict inequality `3 - √(2 / π) - 2 √π < 3 - √(2 / π) - √π`. -/
theorem c1_paper_lt_sharp :
    3 - √(2 / Real.pi) - 2 * √Real.pi < 3 - √(2 / Real.pi) - √Real.pi := by
  linarith [Real.sqrt_pos.mpr Real.pi_pos]
private theorem sqrt_pi_bounds : (17 / 10 : ℝ) < √Real.pi ∧ √Real.pi < 2 :=
  ⟨(Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17 / 10)) ▸
      Real.sqrt_lt_sqrt (by norm_num) (by linarith [Real.pi_gt_three]),
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)) ▸
      Real.sqrt_lt_sqrt Real.pi_pos.le (by linarith [Real.pi_lt_four])⟩

/-- Strict inequality between the polynomial `q_0` expression with `- 2 √π` and `- q_0^2 (√π - 2)`
and the repaired expression with `- √π` and `+ q_0^2 (√π - 2)` for all `q_0 ∈ (0, 1]`. -/
theorem cor1_paper_lt_sharp {q₀ : unitInterval} (hq₀ : 0 < (q₀ : ℝ)) :
    (q₀ : ℝ) * (3 - √(2 / Real.pi) - 2 * √Real.pi) - (q₀ : ℝ) ^ 2 * (√Real.pi - 2) <
      (q₀ : ℝ) * (3 - √(2 / Real.pi) - √Real.pi) + (q₀ : ℝ) ^ 2 * (√Real.pi - 2) := by
  obtain ⟨hsqrt_gt, hsqrt_lt⟩ := sqrt_pi_bounds
  have hinner : 0 < √Real.pi - 2 * (q₀ : ℝ) * (2 - √Real.pi) := by nlinarith [q₀.2.2]
  have hdiff : ((q₀ : ℝ) * (3 - √(2 / Real.pi) - √Real.pi) + (q₀ : ℝ) ^ 2 * (√Real.pi - 2)) -
      ((q₀ : ℝ) * (3 - √(2 / Real.pi) - 2 * √Real.pi) - (q₀ : ℝ) ^ 2 * (√Real.pi - 2)) =
      (q₀ : ℝ) * (√Real.pi - 2 * (q₀ : ℝ) * (2 - √Real.pi)) := by ring
  linarith [mul_pos hq₀ hinner]

private theorem robbinsTailTerm_eq (T : ℕ) :
    robbinsTailTerm T = (T : ℝ) * (1 - (1 / √(Real.exp 1)) *
      (1 - 1 / (T : ℝ)) ^ ((T : ℝ) / 2) / (1 - 2 / (T : ℝ)) ^ (((T : ℝ) - 1) / 2)) := rfl
private theorem robbinsTailTerm_nonneg_small {m : ℕ} (hm3 : 3 ≤ m) (hm6 : m < 6) :
    0 ≤ robbinsTailTerm m := by
  rw [robbinsTailTerm_eq]; refine mul_nonneg (Nat.cast_nonneg m) (sub_nonneg.mpr ?_)
  have h1m : 0 < 1 - 1 / (m : ℝ) := by
    rw [sub_pos, div_lt_one (Nat.cast_pos.mpr (by omega))]; exact_mod_cast (by omega : 1 < m)
  have h2m : 0 < 1 - 2 / (m : ℝ) := by
    rw [sub_pos, div_lt_one (Nat.cast_pos.mpr (by omega))]; exact_mod_cast (by omega : 2 < m)
  have hnonneg : 0 ≤ (1 / √(Real.exp 1)) * (1 - 1 / (m : ℝ)) ^ ((m : ℝ) / 2) /
      (1 - 2 / (m : ℝ)) ^ (((m : ℝ) - 1) / 2) := by positivity
  rw [← abs_of_nonneg hnonneg, ← sq_le_one_iff_abs_le_one]
  have hpow1 : ((1 - 1 / (m : ℝ)) ^ ((m : ℝ) / 2)) ^ 2 = (1 - 1 / (m : ℝ)) ^ m := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul h1m.le, ← Real.rpow_natCast _ m]; congr 1; ring
  have hpow2 :
      ((1 - 2 / (m : ℝ)) ^ (((m : ℝ) - 1) / 2)) ^ 2 = (1 - 2 / (m : ℝ)) ^ (m - 1) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul h2m.le, ← Real.rpow_natCast _ (m - 1)]
    congr 1; rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
  rw [div_pow, mul_pow, one_div, inv_pow, Real.sq_sqrt (Real.exp_pos 1).le, hpow1, hpow2,
    show (Real.exp 1)⁻¹ * (1 - 1 / (m : ℝ)) ^ m / (1 - 2 / (m : ℝ)) ^ (m - 1) =
      ((1 - 1 / (m : ℝ)) ^ m / (1 - 2 / (m : ℝ)) ^ (m - 1)) / Real.exp 1 by ring,
    div_le_one (Real.exp_pos 1)]
  have hexp_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  rcases (by omega : m = 3 ∨ m = 4 ∨ m = 5) with rfl | rfl | rfl <;> norm_num <;> linarith
private theorem one_sub_mul_le_pow_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∀ k : ℕ, 1 - (k : ℝ) * t ≤ (1 - t) ^ k
  | 0 => by simp
  | k + 1 =>
    (le_add_of_nonneg_right (by positivity : 0 ≤ (k : ℝ) * t ^ 2)).trans
      ((show 1 - ((k + 1 : ℕ) : ℝ) * t + (k : ℝ) * t ^ 2 = (1 - (k : ℝ) * t) * (1 - t) by
        push_cast; ring).trans_le ((mul_le_mul_of_nonneg_right
          (one_sub_mul_le_pow_nonneg ht0 ht1 k) (sub_nonneg.mpr ht1)).trans_eq
            (pow_succ (1 - t) k).symm))

/-- Strict lower bound `1 / 20 < q_0 c_{1,paper} + q_0^2 c_2 + E[robbinsTailTerm T · 1_{T ≥ 3}]`
at `q_0 = 1 / 1000`. -/
theorem literal_thm1_bracket_pos_at_milli :
    let q₀ : unitInterval := ⟨1 / 1000, by norm_num⟩
    (1 / 20 : ℝ) < (q₀ : ℝ) * (3 - √(2 / Real.pi) - 2 * √Real.pi) +
      (q₀ : ℝ) ^ 2 * (√Real.pi - 2) + ∑' m : ℕ,
        if 3 ≤ m then robbinsTailTerm m * ((1 - (q₀ : ℝ)) ^ (m - 1) * (q₀ : ℝ)) else 0 := by
  intro q₀
  have hq_val : (q₀ : ℝ) = 1 / 1000 := rfl
  have hq₀ : 0 < (q₀ : ℝ) := by rw [hq_val]; norm_num
  have h1q_val : 1 - (q₀ : ℝ) = 999 / 1000 := by rw [hq_val]; norm_num
  obtain ⟨hpi_gt, hpi_lt2⟩ := sqrt_pi_bounds
  have h2pi_lt1 : √(2 / Real.pi) < 1 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt (by positivity)
    ((div_lt_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three]))
  have hhead : -3 / 1000 < (q₀ : ℝ) * (3 - √(2 / Real.pi) - 2 * √Real.pi) +
      (q₀ : ℝ) ^ 2 * (√Real.pi - 2) := by rw [hq_val]; nlinarith
  let g : ℕ → ℝ := fun m ↦
    if 3 ≤ m then robbinsTailTerm m * ((1 - (q₀ : ℝ)) ^ (m - 1) * (q₀ : ℝ)) else 0
  have hg : Summable g := summable_robbinsTailTerm_geom hq₀
  have hrobbins_ge : ∀ m : ℕ, 6 ≤ m → 1 / 4 - 14 / (m : ℝ) ≤ robbinsTailTerm m := fun m hm ↦ by
    rw [robbinsTailTerm_eq]
    linarith [(abs_sub_le_iff.mp (robbins_asymptotic_quarter.1 (m : ℝ) (Nat.cast_le.mpr hm))).2]
  have hprob_le : ∀ m : ℕ, (1 - (q₀ : ℝ)) ^ (m - 1) * (q₀ : ℝ) ≤ 1 / 1000 := fun m ↦
    (mul_le_mul_of_nonneg_right (pow_le_one₀ (by rw [h1q_val]; norm_num)
      (by rw [h1q_val]; norm_num)) hq₀.le).trans_eq (by rw [one_mul, hq_val])
  have hprob_nonneg : ∀ m : ℕ, 0 ≤ (1 - (q₀ : ℝ)) ^ (m - 1) * (q₀ : ℝ) := fun m ↦ by
    rw [h1q_val, hq_val]; positivity
  have hIco_lb : ∀ {a b : ℕ} {c : ℝ}, 6 ≤ a → c ≤ 0 → c ≤ 1 / 4 - 14 / (a : ℝ) →
      ((b - a : ℕ) : ℝ) * (c / 1000) ≤ ∑ m ∈ Finset.Ico a b, g m := by
    intro a b c ha6 hc0 hca
    have hpt : ∀ m ∈ Finset.Ico a b, c / 1000 ≤ g m := fun m hm ↦ by
      simp only [Finset.mem_Ico] at hm; dsimp only [g]
      simp only [show 3 ≤ m by omega, ↓reduceIte]
      have hdiv : 14 / (m : ℝ) ≤ 14 / (a : ℝ) := div_le_div_of_nonneg_left (by norm_num)
        (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hm.1)
      exact (show c / 1000 = c * (1 / 1000) by ring).trans_le
        ((mul_le_mul_of_nonpos_left (hprob_le m) hc0).trans
          (mul_le_mul_of_nonneg_right (by linarith [hrobbins_ge m (by omega)]) (hprob_nonneg m)))
    simpa [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] using Finset.sum_le_sum hpt
  have hfin_eq : ∑ m ∈ Finset.range 224, g m = (∑ m ∈ Finset.Ico 0 6, g m) +
      (∑ m ∈ Finset.Ico 6 16, g m) + (∑ m ∈ Finset.Ico 16 56, g m) +
      ∑ m ∈ Finset.Ico 56 224, g m := by
    rw [Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive g (by norm_num : 0 ≤ 56) (by norm_num : 56 ≤ 224),
      ← Finset.sum_Ico_consecutive g (by norm_num : 0 ≤ 16) (by norm_num : 16 ≤ 56),
      ← Finset.sum_Ico_consecutive g (by norm_num : 0 ≤ 6) (by norm_num : 6 ≤ 16)]
  have hs1 : 0 ≤ ∑ m ∈ Finset.Ico 0 6, g m := Finset.sum_nonneg fun m hm ↦ by
    simp only [Finset.mem_Ico] at hm; dsimp only [g]; split_ifs with h3
    · exact mul_nonneg (robbinsTailTerm_nonneg_small h3 hm.2) (hprob_nonneg m)
    · exact le_rfl
  have hs2 := hIco_lb (a := 6) (b := 16) (c := -3) (by norm_num) (by norm_num) (by norm_num)
  have hs3 := hIco_lb (a := 16) (b := 56) (c := -5 / 8) (by norm_num) (by norm_num) (by norm_num)
  have hs4 := hIco_lb (a := 56) (b := 224) (c := 0) (by norm_num) (by norm_num) (by norm_num)
  norm_num at hs2 hs3 hs4
  have htail_ge : 2331 / 16000 ≤ ∑' k : ℕ, g (k + 224) := by
    let r : ℝ := 1 - (q₀ : ℝ)
    have hr0 : 0 ≤ r := by dsimp only [r]; rw [h1q_val]; norm_num
    have hr1 : r < 1 := by dsimp only [r]; rw [h1q_val]; norm_num
    have hgeom : Summable fun k : ℕ ↦ (3 / 16 : ℝ) * (r ^ 223 * (q₀ : ℝ)) * r ^ k :=
      (summable_geometric_of_lt_one hr0 hr1).mul_left _
    have hle_tsum : (∑' k : ℕ, (3 / 16 : ℝ) * (r ^ 223 * (q₀ : ℝ)) * r ^ k) ≤
        ∑' k : ℕ, g (k + 224) := by
      refine hgeom.tsum_le_tsum (fun k ↦ ?_) ((summable_nat_add_iff 224).mpr hg)
      dsimp only [g]; simp only [show 3 ≤ k + 224 by omega, ↓reduceIte]
      have hdiv : 14 / ((k + 224 : ℕ) : ℝ) ≤ 14 / 224 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast (by omega))
      change (3 / 16 : ℝ) * (r ^ 223 * (q₀ : ℝ)) * r ^ k ≤
        robbinsTailTerm (k + 224) * (r ^ (k + 224 - 1) * (q₀ : ℝ))
      rw [show r ^ (k + 224 - 1) * (q₀ : ℝ) = (r ^ 223 * (q₀ : ℝ)) * r ^ k by
        rw [show k + 224 - 1 = 223 + k by omega, pow_add]; ring, mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith [hrobbins_ge (k + 224) (by omega)])
        (by positivity)
    have hval : (∑' k : ℕ, (3 / 16 : ℝ) * (r ^ 223 * (q₀ : ℝ)) * r ^ k) =
        (3 / 16 : ℝ) * r ^ 223 := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1,
        show (1 - r)⁻¹ = 1 / (q₀ : ℝ) by dsimp only [r]; ring]; field_simp [hq₀.ne']
    linarith [(show (777 / 1000 : ℝ) = 1 - ((223 : ℕ) : ℝ) * (q₀ : ℝ) by
      rw [hq_val]; norm_num).trans_le
        (one_sub_mul_le_pow_nonneg (by rw [hq_val]; norm_num) (by rw [hq_val]; norm_num) 223)]
  change (1 / 20 : ℝ) < (q₀ : ℝ) * (3 - √(2 / Real.pi) - 2 * √Real.pi) +
      (q₀ : ℝ) ^ 2 * (√Real.pi - 2) + ∑' m : ℕ, g m
  rw [← hg.sum_add_tsum_nat_add 224, hfin_eq]; linarith

end Papers.arxiv_2501_11860
