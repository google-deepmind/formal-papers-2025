module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marco Sangalli, Rick Reubsaet, Erik Quaeghebeur, and Thomas Krak, "Computing Lower and Upper
Hitting Probabilities for Imprecise Markov Chains", arXiv:2512.16696 (v2, 2026-03-17),
https://arxiv.org/abs/2512.16696. Original paper copyright (c) 2025-2026 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2512_16696.LowerAlgorithm
public import Papers.arxiv_2512_16696.UpperAlgorithm

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Contamination Models and Backward Information Propagation

This module formalizes linear-vacuous `ε`-contamination Markov credal models (both unconstrained
and with absorbing sink states) and the `(N + 2)`-state backward information propagation family
under standard Lean axioms:

## Main declarations

- `Papers.«arxiv-2512.16696».epsContamination`, `Papers.«arxiv-2512.16696».epsTargetMatrix`,
  `Papers.«arxiv-2512.16696».isCredalMarkovSet_epsContamination`,
  `Papers.«arxiv-2512.16696».epsContamination_eq_interval`,
  `Papers.«arxiv-2512.16696».epsTargetMatrix_mem_extremePoints`,
  `Papers.«arxiv-2512.16696».epsTargetMatrix_mulVec_eq_upperTransOp`,
  `Papers.«arxiv-2512.16696».IsUpperAlgoSeq.eq_upperHitProb_epsContamination`.
- `Papers.«arxiv-2512.16696».epsSinkContamination`,
  `Papers.«arxiv-2512.16696».isCredalMarkovSet_epsSinkContamination`,
  `Papers.«arxiv-2512.16696».nonUpperReach_epsSinkContamination`,
  `Papers.«arxiv-2512.16696».IsUpperAlgoSeq.eq_upperHitProb_epsSinkContamination`,
  `Papers.«arxiv-2512.16696».nonLowerReach_epsSinkContamination_eq_nonReachSet`,
  `Papers.«arxiv-2512.16696».nonLowerReach_epsSinkContamination`,
  `Papers.«arxiv-2512.16696».IsLowerAlgoSeq.eq_lowerHitProb_epsSinkContamination`.
- `Papers.«arxiv-2512.16696».infoPropMatrix`, `Papers.«arxiv-2512.16696».infoPropCredal`,
  `Papers.«arxiv-2512.16696».isCredalMarkovSet_infoPropCredal`,
  `Papers.«arxiv-2512.16696».nonUpperReach_infoPropCredal`,
  `Papers.«arxiv-2512.16696».infoPropCounterexampleParams`,
  `Papers.«arxiv-2512.16696».infoPropCounterexampleInit`,
  `Papers.«arxiv-2512.16696».infoPropCounterexample_stabilizes_early`,
  `Papers.«arxiv-2512.16696».infoProp_backward_propagation_of_zero_suffix`,
  `Papers.«arxiv-2512.16696».infoProp_backward_propagation`,
  `Papers.«arxiv-2512.16696».infoProp_backward_propagation_of_eq_zero`.

## Source correspondence

- `main.tex` (`arXiv:2512.16696v2`), Section 6.1–6.2 (lines 1580,
  1588–1592, 1619–1637) and Example 6.1 (lines 1655–1728).
-/

public section

namespace Papers.arxiv_2512_16696

open Set
open scoped Matrix Papers.arxiv_2512_16696

/-! ### 1. Linear-vacuous `ε`-contamination and absorbing-sink `ε`-contamination -/

section ContaminationModels

variable {X : Type*} [Fintype X] [DecidableEq X]

private lemma isCompact_rowStochastic :
    IsCompact (Matrix.rowStochastic ℝ X : Set (Matrix X X ℝ)) := by
  have hcube : IsCompact (Set.univ.pi fun _ : X ↦ Set.univ.pi fun _ : X ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  let ofMat : Matrix X X ℝ → (X → X → ℝ) := fun M i j ↦ M i j
  have hof_cont : Continuous ofMat := continuous_id
  refine IsCompact.of_isClosed_subset hcube ?_ fun M hM _ _ _ _ ↦
    ⟨Matrix.nonneg_of_mem_rowStochastic hM, Matrix.le_one_of_mem_rowStochastic hM⟩
  have heq : (Matrix.rowStochastic ℝ X : Set (Matrix X X ℝ)) =
      (⋂ (i : X) (j : X), {M | 0 ≤ ofMat M i j}) ∩ ⋂ i : X, {M | ∑ j : X, ofMat M i j = 1} := by
    ext M; simp [Matrix.mem_rowStochastic_iff_sum, ofMat]
  rw [heq]
  refine (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
    (isClosed_Ici (a := (0 : ℝ))).preimage ?_).inter
    (isClosed_iInter fun i ↦ isClosed_eq ?_
      (continuous_const : Continuous fun _ : Matrix X X ℝ ↦ (1 : ℝ)))
  · exact (by fun_prop : Continuous fun F : X → X → ℝ ↦ F i j).comp hof_cont
  · exact (by fun_prop : Continuous fun F : X → X → ℝ ↦ ∑ j : X, F i j).comp hof_cont

/-- Linear-vacuous `ε`-contamination credal set `{(1 - ε) • T₀ + ε • S | S row-stochastic}` around
a nominal transition matrix `T₀`. -/
def epsContamination (T₀ : Matrix X X ℝ) (ε : ℝ) : Set (Matrix X X ℝ) :=
  {(1 - ε) • T₀ + ε • S | S ∈ Matrix.rowStochastic ℝ X}

/-- Definitional unfolding of `epsContamination`. -/
theorem epsContamination_def (T₀ : Matrix X X ℝ) (ε : ℝ) :
    epsContamination T₀ ε = {(1 - ε) • T₀ + ε • S | S ∈ Matrix.rowStochastic ℝ X} := by rfl

/-- Membership characterization for `epsContamination`. -/
@[simp, grind =]
theorem mem_epsContamination_iff {T₀ : Matrix X X ℝ} {ε : ℝ} {T : Matrix X X ℝ} :
    T ∈ epsContamination T₀ ε ↔ ∃ S ∈ Matrix.rowStochastic ℝ X, (1 - ε) • T₀ + ε • S = T := by rfl

/-- Transition matrix obtained from `(1 - ε) • T₀` by concentrating all `ε` contamination mass in
every row onto a single target state `a₀`. -/
noncomputable def epsTargetMatrix {Y : Type*} [DecidableEq Y] (T₀ : Matrix Y Y ℝ) (ε : ℝ)
    (a₀ : Y) : Matrix Y Y ℝ :=
  Matrix.of fun x y ↦ if y = a₀ then (1 - ε) * T₀ x a₀ + ε else (1 - ε) * T₀ x y

/-- Definitional unfolding of `epsTargetMatrix`. -/
theorem epsTargetMatrix_def {Y : Type*} [DecidableEq Y] (T₀ : Matrix Y Y ℝ) (ε : ℝ) (a₀ : Y) :
    epsTargetMatrix T₀ ε a₀ =
      Matrix.of fun x y ↦ if y = a₀ then (1 - ε) * T₀ x a₀ + ε else (1 - ε) * T₀ x y := by rfl

/-- Entrywise evaluation of `epsTargetMatrix`. -/
@[simp, grind =]
theorem epsTargetMatrix_apply {Y : Type*} [DecidableEq Y] (T₀ : Matrix Y Y ℝ) (ε : ℝ)
    (a₀ x y : Y) :
    epsTargetMatrix T₀ ε a₀ x y =
      if y = a₀ then (1 - ε) * T₀ x a₀ + ε else (1 - ε) * T₀ x y := by rfl

/-- Absorbing-sink `ε`-contamination credal set around `T₀`: states in `B` remain absorbing
self-loops while every row outside `B` is `ε`-contaminated across the simplex on `X`. -/
def epsSinkContamination (T₀ : Matrix X X ℝ) (ε : ℝ) (B : Set X) : Set (Matrix X X ℝ) :=
  {T ∈ Matrix.rowStochastic ℝ X |
    (∀ z ∈ B, ∀ y : X, T z y = if y = z then 1 else 0) ∧
    ∀ x ∉ B, ∃ v : X → ℝ, (∀ y, 0 ≤ v y) ∧ ∑ y, v y = 1 ∧ T x = (1 - ε) • T₀ x + ε • v}

/-- Definitional unfolding of `epsSinkContamination`. -/
theorem epsSinkContamination_def (T₀ : Matrix X X ℝ) (ε : ℝ) (B : Set X) :
    epsSinkContamination T₀ ε B =
      {T ∈ Matrix.rowStochastic ℝ X |
        (∀ z ∈ B, ∀ y : X, T z y = if y = z then 1 else 0) ∧
        ∀ x ∉ B, ∃ v : X → ℝ, (∀ y, 0 ≤ v y) ∧ ∑ y, v y = 1 ∧ T x = (1 - ε) • T₀ x + ε • v} := by
  rfl

/-- Membership characterization for `epsSinkContamination`. -/
@[simp, grind =]
theorem mem_epsSinkContamination_iff {T₀ : Matrix X X ℝ} {ε : ℝ} {B : Set X} {T : Matrix X X ℝ} :
    T ∈ epsSinkContamination T₀ ε B ↔
      T ∈ Matrix.rowStochastic ℝ X ∧
        (∀ z ∈ B, ∀ y : X, T z y = if y = z then 1 else 0) ∧
        ∀ x ∉ B, ∃ v : X → ℝ, (∀ y, 0 ≤ v y) ∧ ∑ y, v y = 1 ∧ T x = (1 - ε) • T₀ x + ε • v := by
  rfl

private lemma epsContamination_eq_epsSinkContamination_empty {T₀ : Matrix X X ℝ}
    (hT₀ : T₀ ∈ Matrix.rowStochastic ℝ X) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    epsContamination T₀ ε = epsSinkContamination T₀ ε ∅ := by
  ext T; rw [mem_epsContamination_iff, mem_epsSinkContamination_iff]
  refine ⟨fun ⟨S, hS, hEq⟩ ↦ hEq ▸ ⟨Matrix.convex_rowStochastic hT₀ hS (by linarith) hε0
      (by ring), (by simp), fun x _ ↦ ⟨S x, fun _ ↦ Matrix.nonneg_of_mem_rowStochastic hS,
      Matrix.sum_row_of_mem_rowStochastic hS x, by ext y; simp⟩⟩, fun ⟨_, _, hrows⟩ ↦ ?_⟩
  choose v hv0 hv1 hv_eq using fun x : X ↦ hrows x (notMem_empty x)
  exact ⟨Matrix.of v, Matrix.mem_rowStochastic_iff_sum.mpr ⟨hv0, hv1⟩,
    by ext x y; simpa using (congrFun (hv_eq x) y).symm⟩

/-- For `0 ≤ ε ≤ 1` and row-stochastic `T₀` with absorbing self-loops on `B`,
`epsSinkContamination T₀ ε B` is a credal Markov set. -/
theorem isCredalMarkovSet_epsSinkContamination {T₀ : Matrix X X ℝ}
    (hT₀ : T₀ ∈ Matrix.rowStochastic ℝ X) {B : Set X}
    (hB₀ : ∀ z ∈ B, ∀ y : X, T₀ z y = if y = z then 1 else 0)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IsCredalMarkovSet (epsSinkContamination T₀ ε B) := by
  let _ : DecidablePred (· ∈ B) := Classical.decPred _
  let Φ : Matrix X X ℝ → Matrix X X ℝ := fun S ↦
    Matrix.of fun x y ↦ if x ∈ B then (if y = x then 1 else 0) else (1 - ε) * T₀ x y + ε * S x y
  have hΦ_stoch : ∀ S ∈ Matrix.rowStochastic ℝ X, Φ S ∈ Matrix.rowStochastic ℝ X := fun S hS ↦ by
    rw [Matrix.mem_rowStochastic_iff_sum]; refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · dsimp only [Φ, Matrix.of_apply]; by_cases hx : x ∈ B
      · simp only [hx, ↓reduceIte]; split_ifs <;> norm_num
      · simp only [hx, ↓reduceIte]
        exact add_nonneg (mul_nonneg (by linarith) (Matrix.nonneg_of_mem_rowStochastic hT₀))
          (mul_nonneg hε0 (Matrix.nonneg_of_mem_rowStochastic hS))
    · dsimp only [Φ, Matrix.of_apply]; by_cases hx : x ∈ B
      · simp [hx]
      · simp only [hx, ↓reduceIte, Finset.sum_add_distrib, ← Finset.mul_sum,
          Matrix.sum_row_of_mem_rowStochastic hT₀ x, Matrix.sum_row_of_mem_rowStochastic hS x]
        ring
  have himg : epsSinkContamination T₀ ε B =
      Φ '' (Matrix.rowStochastic ℝ X : Set (Matrix X X ℝ)) := by
    ext T; rw [mem_epsSinkContamination_iff, mem_image]
    refine ⟨fun ⟨_, hTB, hrows⟩ ↦ ?_, fun ⟨S, hS, hEq⟩ ↦ hEq ▸
      ⟨hΦ_stoch S hS, fun z hz y ↦ by simp [Φ, hz], fun x hx ↦ ⟨S x,
        fun _ ↦ Matrix.nonneg_of_mem_rowStochastic hS, Matrix.sum_row_of_mem_rowStochastic hS x,
        by ext y; simp [Φ, hx]⟩⟩⟩
    choose v hv0 hv1 hv_eq using fun x (hx : x ∉ B) ↦ hrows x hx
    let S : Matrix X X ℝ := Matrix.of fun x y ↦ if hx : x ∈ B then T₀ x y else v x hx y
    refine ⟨S, Matrix.mem_rowStochastic_iff_sum.mpr
      ⟨fun x y ↦ by dsimp [S]; by_cases hx : x ∈ B <;>
          simp [hx, Matrix.nonneg_of_mem_rowStochastic hT₀, hv0],
        fun x ↦ by dsimp [S]; by_cases hx : x ∈ B <;>
          simp [hx, Matrix.sum_row_of_mem_rowStochastic hT₀ x, hv1]⟩, ?_⟩
    ext x y; dsimp only [Φ, S, Matrix.of_apply]
    by_cases hx : x ∈ B
    · simp [hx, hTB x hx y]
    · simpa [hx] using (congrFun (hv_eq x hx) y).symm
  have hΦ_cont : Continuous Φ := by
    let toPi : Matrix X X ℝ → (X → X → ℝ) := fun M x y ↦ M x y
    let fromPi : (X → X → ℝ) → Matrix X X ℝ := Matrix.of
    have hmid : Continuous (fun F : X → X → ℝ ↦ fun x y ↦
        if x ∈ B then (if y = x then (1 : ℝ) else 0) else (1 - ε) * T₀ x y + ε * F x y) := by
      refine continuous_pi fun x ↦ continuous_pi fun y ↦ ?_
      by_cases hx : x ∈ B
      · simp only [hx, ↓reduceIte]; exact continuous_const
      · simp only [hx, ↓reduceIte]
        exact continuous_const.add
          (continuous_const.mul ((continuous_apply y).comp (continuous_apply x)))
    exact (continuous_id : Continuous fromPi).comp (hmid.comp (continuous_id : Continuous toPi))
  have hT₀_mem : T₀ ∈ epsSinkContamination T₀ ε B := by
    rw [himg]; refine ⟨T₀, hT₀, ?_⟩; ext x y; dsimp [Φ]
    by_cases hx : x ∈ B <;> [simp [hx, hB₀ x hx y]; (simp [hx]; ring)]
  rw [isCredalMarkovSet_iff]
  refine ⟨fun _ h ↦ h.1, ⟨T₀, hT₀_mem⟩, by rw [himg]; exact isCompact_rowStochastic.image hΦ_cont,
    ?_, ?_⟩
  · rw [himg]; rintro _ ⟨S₁, hS₁, rfl⟩ _ ⟨S₂, hS₂, rfl⟩ a b ha hb hab
    refine ⟨a • S₁ + b • S₂, Matrix.convex_rowStochastic hS₁ hS₂ ha hb hab, ?_⟩
    ext x y; dsimp only [Φ, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hx : x ∈ B
    · simp only [hx, ↓reduceIte]; split_ifs <;> linarith
    · simp only [hx, ↓reduceIte]; linear_combination (1 - ε) * T₀ x y * hab.symm
  · rw [hasSeparatelySpecifiedRows_def, himg]; intro F hF
    choose S hS hFS using hF
    refine ⟨Matrix.of fun x y ↦ S x x y, Matrix.mem_rowStochastic_iff_sum.mpr
      ⟨fun x _ ↦ Matrix.nonneg_of_mem_rowStochastic (hS x),
        fun x ↦ Matrix.sum_row_of_mem_rowStochastic (hS x) x⟩, ?_⟩
    ext x y; exact congrFun (congrFun (hFS x) x) y

/-- For `0 ≤ ε ≤ 1` and row-stochastic `T₀`, `epsContamination T₀ ε` is a credal Markov set. -/
theorem isCredalMarkovSet_epsContamination {T₀ : Matrix X X ℝ}
    (hT₀ : T₀ ∈ Matrix.rowStochastic ℝ X) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IsCredalMarkovSet (epsContamination T₀ ε) := by
  rw [epsContamination_eq_epsSinkContamination_empty hT₀ hε0 hε1]
  exact isCredalMarkovSet_epsSinkContamination hT₀ (by simp) hε0 hε1

/-- For `0 < ε ≤ 1` and row-stochastic `T₀`, `epsContamination T₀ ε` coincides with the set of
row-stochastic matrices satisfying the entrywise probability intervals
`[(1 - ε) * T₀ x y, (1 - ε) * T₀ x y + ε]` of width `ε`. -/
theorem epsContamination_eq_interval {T₀ : Matrix X X ℝ} (hT₀ : T₀ ∈ Matrix.rowStochastic ℝ X)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    epsContamination T₀ ε =
      {T ∈ Matrix.rowStochastic ℝ X |
        ∀ x y : X, (1 - ε) * T₀ x y ≤ T x y ∧ T x y ≤ (1 - ε) * T₀ x y + ε} := by
  ext T; rw [mem_epsContamination_iff, mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨S, hS, rfl⟩
    refine ⟨Matrix.convex_rowStochastic hT₀ hS (by linarith) hε0.le (by ring), fun x y ↦ ?_⟩
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hS0 : 0 ≤ S x y := Matrix.nonneg_of_mem_rowStochastic hS
    have hS1 : S x y ≤ 1 := Matrix.le_one_of_mem_rowStochastic hS
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨hT, hbounds⟩
    let S : Matrix X X ℝ := Matrix.of fun x y ↦ (T x y - (1 - ε) * T₀ x y) / ε
    refine ⟨S, Matrix.mem_rowStochastic_iff_sum.mpr
      ⟨fun x y ↦ div_nonneg (sub_nonneg.mpr (hbounds x y).1) hε0.le, fun x ↦ ?_⟩, ?_⟩
    · simp only [S, Matrix.of_apply, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Matrix.sum_row_of_mem_rowStochastic hT x, Matrix.sum_row_of_mem_rowStochastic hT₀ x,
        mul_one]
      field_simp [hε0.ne']; ring
    · ext x y; simp only [S, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      field_simp [hε0.ne']; ring

private lemma targetDeterministic_mem_rowStochastic (a₀ : X) :
    (Matrix.of fun _ y : X ↦ if y = a₀ then (1 : ℝ) else 0) ∈ Matrix.rowStochastic ℝ X :=
  Matrix.mem_rowStochastic_iff_sum.mpr
    ⟨fun _ _ ↦ by dsimp; split_ifs <;> norm_num, fun _ ↦ by simp⟩

omit [Fintype X] in
private lemma epsTargetMatrix_eq_comb (T₀ : Matrix X X ℝ) (ε : ℝ) (a₀ : X) :
    epsTargetMatrix T₀ ε a₀ =
      (1 - ε) • T₀ + ε • Matrix.of fun _ y : X ↦ if y = a₀ then (1 : ℝ) else 0 := by
  ext x y; by_cases hy : y = a₀ <;> simp [hy]

/-- For any matrix `T₀` and parameter `ε`, `epsTargetMatrix T₀ ε a₀` is an extreme point of
`epsContamination T₀ ε`. -/
theorem epsTargetMatrix_mem_extremePoints (T₀ : Matrix X X ℝ) (ε : ℝ) (a₀ : X) :
    epsTargetMatrix T₀ ε a₀ ∈ (epsContamination T₀ ε).extremePoints ℝ := by
  let D : Matrix X X ℝ := Matrix.of fun _ y : X ↦ if y = a₀ then (1 : ℝ) else 0
  refine ⟨⟨D, targetDeterministic_mem_rowStochastic a₀, (epsTargetMatrix_eq_comb T₀ ε a₀).symm⟩,
    fun M₁ hM₁ M₂ hM₂ hseg ↦ ?_⟩
  obtain ⟨S₁, hS₁, rfl⟩ := mem_epsContamination_iff.mp hM₁
  obtain ⟨S₂, hS₂, rfl⟩ := mem_epsContamination_iff.mp hM₂
  by_cases hε_zero : ε = 0
  · subst hε_zero; simp [epsTargetMatrix_eq_comb]
  · rw [openSegment_eq_image] at hseg; obtain ⟨t, ⟨ht0, ht1⟩, hcomb⟩ := hseg
    ext x y; have hij := congrFun (congrFun hcomb x) y
    rw [epsTargetMatrix_eq_comb] at hij ⊢
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply] at hij ⊢
    have hS₁0 : 0 ≤ S₁ x y := Matrix.nonneg_of_mem_rowStochastic hS₁
    have hS₂0 : 0 ≤ S₂ x y := Matrix.nonneg_of_mem_rowStochastic hS₂
    have hS₁1 : S₁ x y ≤ 1 := Matrix.le_one_of_mem_rowStochastic hS₁
    have hS₂1 : S₂ x y ≤ 1 := Matrix.le_one_of_mem_rowStochastic hS₂
    have hlin : (1 - t) * S₁ x y + t * S₂ x y = if y = a₀ then 1 else 0 :=
      mul_left_cancel₀ hε_zero (by linear_combination hij)
    have hS₁_eq : S₁ x y = if y = a₀ then 1 else 0 := by split_ifs at hlin ⊢ <;> nlinarith
    rw [hS₁_eq]

/-- For `0 ≤ ε ≤ 1`, row-stochastic `T₀`, and any `p : X → ℝ` bounded above by `1` with
`p a₀ = 1`, `epsTargetMatrix T₀ ε a₀` attains `upperTransOp (epsContamination T₀ ε) p`. -/
theorem epsTargetMatrix_mulVec_eq_upperTransOp {T₀ : Matrix X X ℝ}
    (hT₀ : T₀ ∈ Matrix.rowStochastic ℝ X) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {p : X → ℝ} {a₀ : X} (hp_le : ∀ y : X, p y ≤ 1) (hp_a₀ : p a₀ = 1) :
    epsTargetMatrix T₀ ε a₀ *ᵥ p = upperTransOp (epsContamination T₀ ε) p := by
  have hC := isCredalMarkovSet_epsContamination hT₀ hε0 hε1
  have hmem : epsTargetMatrix T₀ ε a₀ ∈ epsContamination T₀ ε :=
    extremePoints_subset (epsTargetMatrix_mem_extremePoints T₀ ε a₀)
  refine le_antisymm (mulVec_le_upperTransOp hC.subset_rowStochastic hmem p) fun x ↦ ?_
  rw [upperTransOp_apply]; refine csSup_le (hC.nonempty.image _) ?_
  rintro _ ⟨M, ⟨S, hS, rfl⟩, rfl⟩
  have hSp : (S *ᵥ p) x ≤ 1 := (Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hp_le y)
    (Matrix.nonneg_of_mem_rowStochastic hS)).trans_eq
    (by simp [Matrix.sum_row_of_mem_rowStochastic hS x])
  have hDp : ((Matrix.of fun _ y : X ↦ if y = a₀ then (1 : ℝ) else 0) *ᵥ p) x = 1 := by
    simp [Matrix.mulVec, dotProduct, hp_a₀]
  rw [epsTargetMatrix_eq_comb]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hDp]
  nlinarith

private lemma sinkAbsorbing_mem_nonReachSet {M : Matrix X X ℝ} (hM : M ∈ Matrix.rowStochastic ℝ X)
    {B A : Set X} (hBA : Disjoint B A) {z : X} (hzB : z ∈ B)
    (hloop : ∀ y : X, M z y = if y = z then 1 else 0) :
    z ∈ nonReachSet M A := by
  have hzA : z ∉ A := Disjoint.notMem_of_mem_left hBA hzB
  rw [mem_nonReachSet_iff_forall_pow_eq_zero hM]; refine ⟨hzA, fun y hyA n ↦ ?_⟩
  have hpow : ∀ (k : ℕ) (w : X), (M ^ k) z w = if w = z then 1 else 0 := fun k ↦ by
    induction k with
    | zero => intro w; by_cases h : z = w <;> simp [h, eq_comm]
    | succ k ih => intro w; rw [pow_succ, Matrix.mul_apply]; simp [ih, hloop w]
  simp [hpow n y, show y ≠ z from fun h ↦ hzA (h ▸ hyA)]

omit [Fintype X] in
private noncomputable def epsSinkTargetMatrix (T₀ : Matrix X X ℝ) (B : Set X) (ε : ℝ) (a₀ : X) :
    Matrix X X ℝ :=
  let _ : DecidablePred (· ∈ B) := Classical.decPred _
  Matrix.of fun x y ↦ if x ∈ B then (if y = x then 1 else 0) else epsTargetMatrix T₀ ε a₀ x y

private lemma epsSinkTargetMatrix_mem {T₀ : Matrix X X ℝ} (hT₀ : T₀ ∈ Matrix.rowStochastic ℝ X)
    (B : Set X) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (a₀ : X) :
    epsSinkTargetMatrix T₀ B ε a₀ ∈ epsSinkContamination T₀ ε B := by
  let _ : DecidablePred (· ∈ B) := Classical.decPred _
  have hEt_stoch : epsTargetMatrix T₀ ε a₀ ∈ Matrix.rowStochastic ℝ X := by
    rw [epsTargetMatrix_eq_comb]
    exact Matrix.convex_rowStochastic hT₀ (targetDeterministic_mem_rowStochastic a₀)
      (by linarith) hε0 (by ring)
  rw [mem_epsSinkContamination_iff]
  refine ⟨Matrix.mem_rowStochastic_iff_sum.mpr ⟨fun x y ↦ ?_, fun x ↦ ?_⟩,
    fun z hz y ↦ by simp [epsSinkTargetMatrix, hz], fun x hx ↦ ?_⟩
  · dsimp only [epsSinkTargetMatrix, Matrix.of_apply]; by_cases hx : x ∈ B
    · simp only [hx, ↓reduceIte]; split_ifs <;> norm_num
    · simp only [hx, ↓reduceIte]; exact Matrix.nonneg_of_mem_rowStochastic hEt_stoch
  · dsimp only [epsSinkTargetMatrix, Matrix.of_apply]; by_cases hx : x ∈ B
    · simp [hx]
    · simp only [hx, ↓reduceIte]; exact Matrix.sum_row_of_mem_rowStochastic hEt_stoch x
  · refine ⟨fun y ↦ if y = a₀ then 1 else 0,
      fun y ↦ by dsimp; split_ifs <;> norm_num, by simp, ?_⟩
    ext y; dsimp [epsSinkTargetMatrix]; by_cases hy : y = a₀ <;> simp [hx, hy]

/-- For `0 < ε ≤ 1`, disjoint `B` and `A`, and `A.Nonempty`, the non-upper-reaching set of
`epsSinkContamination T₀ ε B` equals the absorbing sink set `B`. -/
theorem nonUpperReach_epsSinkContamination {T₀ : Matrix X X ℝ}
    (hT₀ : T₀ ∈ Matrix.rowStochastic ℝ X) {B A : Set X}
    (hB₀ : ∀ z ∈ B, ∀ y : X, T₀ z y = if y = z then 1 else 0)
    (hBA : Disjoint B A) (hA : A.Nonempty) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    nonUpperReach (epsSinkContamination T₀ ε B) A = B := by
  have hC := isCredalMarkovSet_epsSinkContamination hT₀ hB₀ hε0.le hε1
  obtain ⟨a₀, ha₀⟩ := hA
  refine Subset.antisymm (fun x hx ↦ ?_) (fun z hz ↦ ?_)
  · by_contra hxB
    have hM := epsSinkTargetMatrix_mem hT₀ B hε0.le hε1 a₀
    have hx_nr := nonUpperReach_subset_nonReachSet hC.subset_rowStochastic hM A hx
    have hzero := ((mem_nonReachSet_iff_forall_pow_eq_zero hM.1).mp hx_nr).2 a₀ ha₀ 1
    have h0 : 0 ≤ (1 - ε) * T₀ x a₀ :=
      mul_nonneg (by linarith) (Matrix.nonneg_of_mem_rowStochastic hT₀)
    have hpos : 0 < (epsSinkTargetMatrix T₀ B ε a₀ ^ 1) x a₀ := by
      simp only [pow_one, epsSinkTargetMatrix, Matrix.of_apply, hxB, ↓reduceIte,
        epsTargetMatrix_apply]
      linarith
    exact hpos.ne' hzero
  · rw [hC.nonUpperReach_eq_biInter_nonReachSet, mem_iInter₂]
    exact fun M hM ↦ sinkAbsorbing_mem_nonReachSet hM.1 hBA hz (hM.2.1 z hz)

private lemma upperTransOp_epsSinkContamination_eq {T₀ : Matrix X X ℝ}
    (hT₀ : T₀ ∈ Matrix.rowStochastic ℝ X) {B : Set X}
    (hB₀ : ∀ z ∈ B, ∀ y : X, T₀ z y = if y = z then 1 else 0)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {p : X → ℝ} {a₀ : X}
    (hp_le : ∀ y : X, p y ≤ 1) (hp_a₀ : p a₀ = 1) (x : X) (hx : x ∉ B) :
    upperTransOp (epsSinkContamination T₀ ε B) p x = (1 - ε) * (T₀ *ᵥ p) x + ε := by
  have hC := isCredalMarkovSet_epsSinkContamination hT₀ hB₀ hε0 hε1
  have hM := epsSinkTargetMatrix_mem hT₀ B hε0 hε1 a₀
  have hMp : (epsSinkTargetMatrix T₀ B ε a₀ *ᵥ p) x = (1 - ε) * (T₀ *ᵥ p) x + ε := by
    have hrow : epsSinkTargetMatrix T₀ B ε a₀ x =
        (1 - ε) • T₀ x + ε • fun y : X ↦ if y = a₀ then (1 : ℝ) else 0 := by
      ext y; dsimp [epsSinkTargetMatrix]; by_cases hy : y = a₀ <;> simp [hx, hy]
    change epsSinkTargetMatrix T₀ B ε a₀ x ⬝ᵥ p = (1 - ε) * (T₀ x ⬝ᵥ p) + ε
    rw [hrow, add_dotProduct, smul_dotProduct, smul_dotProduct]; simp [dotProduct, hp_a₀]
  refine le_antisymm ?_ (hMp ▸ mulVec_le_upperTransOp hC.subset_rowStochastic hM p x)
  rw [upperTransOp_apply]; refine csSup_le (hC.nonempty.image _) ?_
  rintro _ ⟨N, hN, rfl⟩; obtain ⟨v, hv0, hv1, hNx⟩ := hN.2.2 x hx
  have hvp : v ⬝ᵥ p ≤ 1 := (Finset.sum_le_sum fun y _ ↦
    mul_le_mul_of_nonneg_left (hp_le y) (hv0 y)).trans_eq (by simp [hv1])
  change N x ⬝ᵥ p ≤ (1 - ε) * (T₀ x ⬝ᵥ p) + ε
  rw [hNx, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]; nlinarith

/-- Two-iteration convergence of the upper hitting-probability algorithm on
`epsSinkContamination T₀ ε B`: when `0 < ε ≤ 1` and `A.Nonempty`, every `IsUpperAlgoSeq` reaches
`upperHitProb` at index `1` (`p k = upperHitProb` for all `k ≥ 1`). -/
theorem IsUpperAlgoSeq.eq_upperHitProb_epsSinkContamination {T₀ : Matrix X X ℝ}
    (hT₀ : T₀ ∈ Matrix.rowStochastic ℝ X) {B A : Set X}
    (hB₀ : ∀ z ∈ B, ∀ y : X, T₀ z y = if y = z then 1 else 0)
    (hA : A.Nonempty) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {T : ℕ → Matrix X X ℝ} {p : ℕ → X → ℝ}
    (hseq : IsUpperAlgoSeq (epsSinkContamination T₀ ε B) A T p) :
    ∀ k ≥ 1, p k = upperHitProb (epsSinkContamination T₀ ε B) A := by
  have hC := isCredalMarkovSet_epsSinkContamination hT₀ hB₀ hε0.le hε1
  obtain ⟨a₀, ha₀⟩ := hA
  have hp0_hit := hseq.apply_eq_hitProb hC.subset_rowStochastic 0
  have hp1_hit := hseq.apply_eq_hitProb hC.subset_rowStochastic 1
  have hp0_le : ∀ y : X, p 0 y ≤ 1 := fun y ↦ hp0_hit ▸ (hitProb_mem_Icc (T 0) A y).2
  have hp1_le : ∀ y : X, p 1 y ≤ 1 := fun y ↦ hp1_hit ▸ (hitProb_mem_Icc (T 1) A y).2
  have hp0_a₀ : p 0 a₀ = 1 := hp0_hit ▸ hitProb_eq_one_of_mem (T 0) ha₀
  have hp1_a₀ : p 1 a₀ = 1 := hp1_hit ▸ hitProb_eq_one_of_mem (T 1) ha₀
  have hmono : p 0 ≤ p 1 := hseq.monotone hC.subset_rowStochastic (Nat.zero_le 1)
  have hT1_mem : T 1 ∈ epsSinkContamination T₀ ε B := hseq.mem_credal 1
  have hT1_opt0 := (isUpperAlgoSeq_iff.mp hseq).2.2.2.2.1 0
  have hT1_opt1 : T 1 *ᵥ p 1 = upperTransOp (epsSinkContamination T₀ ε B) (p 1) := by
    ext x; by_cases hx : x ∈ B
    · refine le_antisymm (mulVec_le_upperTransOp hC.subset_rowStochastic hT1_mem (p 1) x) ?_
      rw [upperTransOp_apply]; refine csSup_le (hC.nonempty.image _) ?_
      rintro _ ⟨N, hN, rfl⟩
      have hrow_eq : N x = T 1 x := by ext y; rw [hN.2.1 x hx y, hT1_mem.2.1 x hx y]
      change N x ⬝ᵥ p 1 ≤ T 1 x ⬝ᵥ p 1; rw [hrow_eq]
    · obtain ⟨v, hv0, hv1, hT1x⟩ := hT1_mem.2.2 x hx
      have h0x := congrFun hT1_opt0 x
      rw [upperTransOp_epsSinkContamination_eq hT₀ hB₀ hε0.le hε1 hp0_le hp0_a₀ x hx] at h0x
      change T 1 x ⬝ᵥ p 0 = (1 - ε) * (T₀ x ⬝ᵥ p 0) + ε at h0x
      rw [hT1x, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h0x
      have hvp0 : v ⬝ᵥ p 0 = 1 := mul_left_cancel₀ hε0.ne' (by linarith)
      have hsum_zero : ∑ y : X, v y * (1 - p 0 y) = 0 := by
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hv1]
        change 1 - v ⬝ᵥ p 0 = 0; linarith
      have hvp1 : v ⬝ᵥ p 1 = 1 := by
        refine (Finset.sum_congr rfl fun y _ ↦ ?_).trans hv1
        have hy0 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦
          mul_nonneg (hv0 w) (sub_nonneg.mpr (hp0_le w))).mp hsum_zero y (Finset.mem_univ y)
        rcases mul_eq_zero.mp hy0 with hvz | hpz
        · simp [hvz]
        · simp [le_antisymm (hp1_le y) (by linarith [hmono y] : 1 ≤ p 1 y)]
      rw [upperTransOp_epsSinkContamination_eq hT₀ hB₀ hε0.le hε1 hp1_le hp1_a₀ x hx]
      change T 1 x ⬝ᵥ p 1 = (1 - ε) * (T₀ x ⬝ᵥ p 1) + ε
      rw [hT1x, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, hvp1,
        mul_one]
  have hp1_bell : p 1 =
      A.indicator 1 + Aᶜ.indicator 1 * upperTransOp (epsSinkContamination T₀ ε B) (p 1) := by
    have hb := hitProb_eq_bellman (hC.subset_rowStochastic hT1_mem) A
    rwa [← hp1_hit, hT1_opt1] at hb
  have hp1_eq : p 1 = upperHitProb (epsSinkContamination T₀ ε B) A :=
    le_antisymm (hp1_hit ▸ hitProb_le_upperHitProb hT1_mem A)
      ((hC.isLeast_upperHitProb A).2 ⟨fun x ↦ hp1_hit ▸ (hitProb_mem_Icc (T 1) A x).1, hp1_bell⟩)
  exact fun k hk ↦ le_antisymm
    (hseq.apply_eq_hitProb hC.subset_rowStochastic k ▸
      hitProb_le_upperHitProb (hseq.mem_credal k) A)
    (hp1_eq ▸ hseq.monotone hC.subset_rowStochastic hk)

/-- Two-iteration convergence of the upper hitting-probability algorithm on the unconstrained
`ε`-contamination credal set `epsContamination T₀ ε` (`0 < ε ≤ 1`, `A.Nonempty`). -/
theorem IsUpperAlgoSeq.eq_upperHitProb_epsContamination {T₀ : Matrix X X ℝ}
    (hT₀ : T₀ ∈ Matrix.rowStochastic ℝ X) {A : Set X} (hA : A.Nonempty)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {T : ℕ → Matrix X X ℝ} {p : ℕ → X → ℝ}
    (hseq : IsUpperAlgoSeq (epsContamination T₀ ε) A T p) :
    ∀ k ≥ 1, p k = upperHitProb (epsContamination T₀ ε) A := by
  have heq := epsContamination_eq_epsSinkContamination_empty hT₀ hε0.le hε1
  rw [heq] at hseq ⊢
  exact hseq.eq_upperHitProb_epsSinkContamination hT₀ (by simp) hA hε0 hε1

/-- For `0 ≤ ε < 1` and row-stochastic `T₀` with absorbing self-loops on `B`, `nonLowerReach` on
`epsSinkContamination T₀ ε B` equals `nonReachSet T₀ A`. -/
theorem nonLowerReach_epsSinkContamination_eq_nonReachSet {T₀ : Matrix X X ℝ}
    (hT₀ : T₀ ∈ Matrix.rowStochastic ℝ X) {B : Set X}
    (hB₀ : ∀ z ∈ B, ∀ y : X, T₀ z y = if y = z then 1 else 0)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (A : Set X) :
    nonLowerReach (epsSinkContamination T₀ ε B) A = nonReachSet T₀ A := by
  have hC := isCredalMarkovSet_epsSinkContamination hT₀ hB₀ hε0 hε1.le
  have hT₀_mem : T₀ ∈ epsSinkContamination T₀ ε B :=
    ⟨hT₀, hB₀, fun x _ ↦ ⟨T₀ x, fun _ ↦ Matrix.nonneg_of_mem_rowStochastic hT₀,
      Matrix.sum_row_of_mem_rowStochastic hT₀ x, by ext y; simp; ring⟩⟩
  refine Subset.antisymm ?_ (nonReachSet_subset_nonLowerReach hC.subset_rowStochastic hT₀_mem A)
  rw [nonLowerReach_eq_biUnion_nonReachSet hC.subset_rowStochastic A, iUnion₂_subset_iff]
  intro M hM x hx; rw [mem_nonReachSet_iff] at hx ⊢
  refine ⟨hx.1, fun y hyA hreach ↦ hx.2 y hyA ?_⟩
  rw [simpleReaches_def] at hreach ⊢; obtain ⟨n, γ, h0, hlast, hinj, hstep⟩ := hreach
  refine ⟨n, γ, h0, hlast, hinj, fun k ↦ ?_⟩
  by_cases hu : γ k.castSucc ∈ B
  · rw [hM.2.1 _ hu _, ← hB₀ _ hu _]; exact hstep k
  · obtain ⟨v, hv0, -, hMu⟩ := hM.2.2 _ hu
    have hval := congrFun hMu (γ k.succ)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hval
    linarith [mul_pos (by linarith : 0 < 1 - ε) (hstep k), mul_nonneg hε0 (hv0 (γ k.succ))]

/-- On a complete-graph nominal chain outside `B` (`0 < T₀ x y` for all `x ∉ B`),
`nonLowerReach (epsSinkContamination T₀ ε B) A = B` for `0 ≤ ε < 1`, `Disjoint B A`, `A.Nonempty`.
-/
theorem nonLowerReach_epsSinkContamination {T₀ : Matrix X X ℝ}
    (hT₀ : T₀ ∈ Matrix.rowStochastic ℝ X) {B A : Set X}
    (hB₀ : ∀ z ∈ B, ∀ y : X, T₀ z y = if y = z then 1 else 0)
    (hBA : Disjoint B A) (hA : A.Nonempty)
    (hpos : ∀ x ∉ B, ∀ y : X, 0 < T₀ x y) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    nonLowerReach (epsSinkContamination T₀ ε B) A = B := by
  rw [nonLowerReach_epsSinkContamination_eq_nonReachSet hT₀ hB₀ hε0 hε1 A]
  obtain ⟨a₀, ha₀⟩ := hA
  refine Subset.antisymm (fun x hx ↦ ?_)
    (fun z hz ↦ sinkAbsorbing_mem_nonReachSet hT₀ hBA hz (hB₀ z hz))
  by_contra hxB
  have hzero := ((mem_nonReachSet_iff_forall_pow_eq_zero hT₀).mp hx).2 a₀ ha₀ 1
  rw [pow_one] at hzero; exact (hpos x hxB a₀).ne' hzero

/-- Two-iteration convergence of the lower hitting-probability algorithm on
`epsSinkContamination T₀ ε B`: when `0 < ε ≤ 1`, `Disjoint B A`, and `B.Nonempty`, every
`IsLowerAlgoSeq` reaches `lowerHitProb` at index `1` (`p k = lowerHitProb` for all `k ≥ 1`). -/
theorem IsLowerAlgoSeq.eq_lowerHitProb_epsSinkContamination {T₀ : Matrix X X ℝ}
    (hT₀ : T₀ ∈ Matrix.rowStochastic ℝ X) {B A : Set X}
    (hB₀ : ∀ z ∈ B, ∀ y : X, T₀ z y = if y = z then 1 else 0)
    (hBA : Disjoint B A) (hB : B.Nonempty) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {T : ℕ → Matrix X X ℝ} {p : ℕ → X → ℝ}
    (hseq : IsLowerAlgoSeq (epsSinkContamination T₀ ε B) A T p) :
    ∀ k ≥ 1, p k = lowerHitProb (epsSinkContamination T₀ ε B) A := by
  have hC := isCredalMarkovSet_epsSinkContamination hT₀ hB₀ hε0.le hε1
  obtain ⟨b₀, hb₀⟩ := hB
  have hNsink := epsSinkTargetMatrix_mem hT₀ B hε0.le hε1 b₀
  have hlower_op : ∀ (f : X → ℝ), (∀ y, 0 ≤ f y) → f b₀ = 0 → ∀ x ∉ B,
      lowerTransOp (epsSinkContamination T₀ ε B) f x = (1 - ε) * (T₀ *ᵥ f) x := by
    intro f hf0 hfb₀ x hx
    have hNf : (epsSinkTargetMatrix T₀ B ε b₀ *ᵥ f) x = (1 - ε) * (T₀ *ᵥ f) x := by
      have hrow : epsSinkTargetMatrix T₀ B ε b₀ x =
          (1 - ε) • T₀ x + ε • fun y : X ↦ if y = b₀ then (1 : ℝ) else 0 := by
        ext y; dsimp [epsSinkTargetMatrix]; by_cases hy : y = b₀ <;> simp [hx, hy]
      change epsSinkTargetMatrix T₀ B ε b₀ x ⬝ᵥ f = (1 - ε) * (T₀ x ⬝ᵥ f)
      rw [hrow, add_dotProduct, smul_dotProduct, smul_dotProduct]; simp [dotProduct, hfb₀]
    refine le_antisymm (hNf ▸ lowerTransOp_le_mulVec hC.subset_rowStochastic hNsink f x) ?_
    rw [lowerTransOp_apply]; refine le_csInf (hC.nonempty.image _) ?_
    rintro _ ⟨M, hM, rfl⟩; obtain ⟨v, hv0, -, hMx⟩ := hM.2.2 x hx
    have hvf : 0 ≤ v ⬝ᵥ f := Finset.sum_nonneg fun y _ ↦ mul_nonneg (hv0 y) (hf0 y)
    change (1 - ε) * (T₀ x ⬝ᵥ f) ≤ M x ⬝ᵥ f
    rw [hMx, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    nlinarith
  have hp0_hit := hseq.apply_eq_hitProb hC.subset_rowStochastic 0
  have hp1_hit := hseq.apply_eq_hitProb hC.subset_rowStochastic 1
  have hT0_mem := hseq.mem_credal 0
  have hT1_mem := hseq.mem_credal 1
  have hp0_nn : ∀ y : X, 0 ≤ p 0 y := fun y ↦ hp0_hit ▸ (hitProb_mem_Icc (T 0) A y).1
  have hp1_nn : ∀ y : X, 0 ≤ p 1 y := fun y ↦ hp1_hit ▸ (hitProb_mem_Icc (T 1) A y).1
  have hp0_b₀ : p 0 b₀ = 0 := by
    rw [hp0_hit, hitProb_eq_zero_iff_mem_nonReachSet hT0_mem.1]
    exact sinkAbsorbing_mem_nonReachSet hT0_mem.1 hBA hb₀ (hT0_mem.2.1 b₀ hb₀)
  have hp1_b₀ : p 1 b₀ = 0 := by
    rw [hp1_hit, hitProb_eq_zero_iff_mem_nonReachSet hT1_mem.1]
    exact sinkAbsorbing_mem_nonReachSet hT1_mem.1 hBA hb₀ (hT1_mem.2.1 b₀ hb₀)
  have hanti : p 1 ≤ p 0 := hseq.antitone hC (Nat.zero_le 1)
  have hT1_opt0 := (isLowerAlgoSeq_iff.mp hseq).2.2.2.2 0
  have hT1_opt1 : T 1 *ᵥ p 1 = lowerTransOp (epsSinkContamination T₀ ε B) (p 1) := by
    ext x; by_cases hx : x ∈ B
    · refine le_antisymm ?_ (lowerTransOp_le_mulVec hC.subset_rowStochastic hT1_mem (p 1) x)
      rw [lowerTransOp_apply]; refine le_csInf (hC.nonempty.image _) ?_
      rintro _ ⟨M, hM, rfl⟩
      have hrow_eq : M x = T 1 x := by ext y; rw [hM.2.1 x hx y, hT1_mem.2.1 x hx y]
      change T 1 x ⬝ᵥ p 1 ≤ M x ⬝ᵥ p 1; rw [hrow_eq]
    · obtain ⟨v, hv0, -, hT1x⟩ := hT1_mem.2.2 x hx
      have h0x := congrFun hT1_opt0 x
      rw [hlower_op (p 0) hp0_nn hp0_b₀ x hx] at h0x
      change T 1 x ⬝ᵥ p 0 = (1 - ε) * (T₀ x ⬝ᵥ p 0) at h0x
      rw [hT1x, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h0x
      have hvp0 : v ⬝ᵥ p 0 = 0 := mul_left_cancel₀ hε0.ne' (by linarith)
      change ∑ y : X, v y * p 0 y = 0 at hvp0
      have hvp1 : v ⬝ᵥ p 1 = 0 := Finset.sum_eq_zero fun y _ ↦ by
        have hy0 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦
          mul_nonneg (hv0 w) (hp0_nn w)).mp hvp0 y (Finset.mem_univ y)
        rcases mul_eq_zero.mp hy0 with hvz | hpz
        · simp [hvz]
        · simp [le_antisymm ((hanti y).trans_eq hpz) (hp1_nn y)]
      rw [hlower_op (p 1) hp1_nn hp1_b₀ x hx]
      change T 1 x ⬝ᵥ p 1 = (1 - ε) * (T₀ x ⬝ᵥ p 1)
      rw [hT1x, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, hvp1,
        mul_zero, add_zero]
  have hp1_bell : p 1 =
      A.indicator 1 + Aᶜ.indicator 1 * lowerTransOp (epsSinkContamination T₀ ε B) (p 1) := by
    have hb := hitProb_eq_bellman hT1_mem.1 A; rwa [← hp1_hit, hT1_opt1] at hb
  have hp1_eq : p 1 = lowerHitProb (epsSinkContamination T₀ ε B) A :=
    hC.eq_lowerHitProb_of_bellman hp1_bell
      (fun x hx ↦ hp1_hit ▸ hitProb_eq_one_of_mem (T 1) hx)
      (fun x hx ↦ by
        rw [hp1_hit, hitProb_eq_zero_iff_mem_nonReachSet hT1_mem.1,
          hseq.nonReachSet_eq_nonLowerReach hC 1]
        exact hx)
  exact fun k hk ↦ le_antisymm
    ((hseq.antitone hC hk).trans_eq hp1_eq)
    (hseq.apply_eq_hitProb hC.subset_rowStochastic k ▸
      lowerHitProb_le_hitProb (hseq.mem_credal k) A)

end ContaminationModels

/-! ### 2. Backward information propagation on `Fin (N + 2)` -/

section InfoPropagation

/-- Parameterized `(N + 2) × (N + 2)` transition matrix on `Fin (N + 2)` for backward information
propagation toward target `0`: states `0` and `Fin.last (N + 1)` are absorbing, state `N`
transitions equally to `0` and `Fin.last (N + 1)`, state `1` transitions with `q 1` to `0` and
`1 - q 1` to `Fin.last (N + 1)`, and each state `i` (`2 ≤ i.1 < N`) transitions with `q i` to
`i.1 - 1` and `1 - q i` to `N`. -/
noncomputable def infoPropMatrix (N : ℕ) (q : Fin (N + 2) → ℝ) :
    Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 then (if j.1 = 0 then 1 else 0)
    else if i.1 = N then (if j.1 = 0 then 1 / 2 else if j.1 = N + 1 then 1 / 2 else 0)
    else if i.1 = N + 1 then (if j.1 = N + 1 then 1 else 0)
    else if i.1 = 1 then (if j.1 = 0 then q i else if j.1 = N + 1 then 1 - q i else 0)
    else (if j.1 = i.1 - 1 then q i else if j.1 = N then 1 - q i else 0)

/-- Definitional unfolding of `infoPropMatrix`. -/
theorem infoPropMatrix_def (N : ℕ) (q : Fin (N + 2) → ℝ) :
    infoPropMatrix N q =
      Matrix.of fun i j ↦
        if i.1 = 0 then (if j.1 = 0 then 1 else 0)
        else if i.1 = N then (if j.1 = 0 then 1 / 2 else if j.1 = N + 1 then 1 / 2 else 0)
        else if i.1 = N + 1 then (if j.1 = N + 1 then 1 else 0)
        else if i.1 = 1 then (if j.1 = 0 then q i else if j.1 = N + 1 then 1 - q i else 0)
        else (if j.1 = i.1 - 1 then q i else if j.1 = N then 1 - q i else 0) := by rfl

/-- Entrywise evaluation of `infoPropMatrix`. -/
@[simp, grind =]
theorem infoPropMatrix_apply (N : ℕ) (q : Fin (N + 2) → ℝ) (i j : Fin (N + 2)) :
    infoPropMatrix N q i j =
      if i.1 = 0 then (if j.1 = 0 then 1 else 0)
      else if i.1 = N then (if j.1 = 0 then 1 / 2 else if j.1 = N + 1 then 1 / 2 else 0)
      else if i.1 = N + 1 then (if j.1 = N + 1 then 1 else 0)
      else if i.1 = 1 then (if j.1 = 0 then q i else if j.1 = N + 1 then 1 - q i else 0)
      else (if j.1 = i.1 - 1 then q i else if j.1 = N then 1 - q i else 0) := by rfl

/-- Credal set of `(N + 2) × (N + 2)` backward information propagation matrices whose free row
parameters `q i` (`1 ≤ i.1 < N`) range independently over `[0, b]`. -/
def infoPropCredal (N : ℕ) (b : ℝ) : Set (Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ) :=
  {M | ∃ q : Fin (N + 2) → ℝ,
    (∀ i : Fin (N + 2), 1 ≤ i.1 → i.1 < N → q i ∈ Set.Icc 0 b) ∧ infoPropMatrix N q = M}

/-- Definitional unfolding of `infoPropCredal`. -/
theorem infoPropCredal_def (N : ℕ) (b : ℝ) :
    infoPropCredal N b =
      {M | ∃ q : Fin (N + 2) → ℝ,
        (∀ i : Fin (N + 2), 1 ≤ i.1 → i.1 < N → q i ∈ Set.Icc 0 b) ∧ infoPropMatrix N q = M} := by
  rfl

/-- Membership characterization for `infoPropCredal`. -/
@[simp, grind =]
theorem mem_infoPropCredal_iff {N : ℕ} {b : ℝ} {M : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ} :
    M ∈ infoPropCredal N b ↔
      ∃ q : Fin (N + 2) → ℝ,
        (∀ i : Fin (N + 2), 1 ≤ i.1 → i.1 < N → q i ∈ Set.Icc 0 b) ∧ infoPropMatrix N q = M := by
  rfl

private lemma val_one_fin (N : ℕ) : (1 : Fin (N + 2)).1 = 1 :=
  Fin.val_one N

private lemma sum_ite_val_one {m : ℕ} {u : Fin m} (c : ℝ) (f : Fin m → ℝ) :
    (∑ j : Fin m, (if j.1 = u.1 then c else 0) * f j) = c * f u := by
  have h : ∀ j : Fin m, (if j.1 = u.1 then c else 0) * f j = if j = u then c * f j else 0 :=
    fun j ↦ by
      by_cases hj : j = u
      · subst hj; simp
      · simp [hj, Fin.ext_iff.not.mp hj]
  simp [h]

private lemma sum_ite_val_two {m : ℕ} {u v : Fin m} (huv : u.1 ≠ v.1) (c₁ c₂ : ℝ)
    (f : Fin m → ℝ) :
    (∑ j : Fin m, (if j.1 = u.1 then c₁ else if j.1 = v.1 then c₂ else 0) * f j) =
      c₁ * f u + c₂ * f v := by
  have h : ∀ j : Fin m, (if j.1 = u.1 then c₁ else if j.1 = v.1 then c₂ else 0) * f j =
      (if j = u then c₁ * f j else 0) + (if j = v then c₂ * f j else 0) := fun j ↦ by
    by_cases hju : j = u
    · subst hju; have hne : j ≠ v := fun he ↦ huv (he ▸ rfl); simp [hne]
    · have hju' : j.1 ≠ u.1 := Fin.ext_iff.not.mp hju
      by_cases hjv : j = v
      · subst hjv; simp [hju, hju']
      · simp [hju, hju', hjv, Fin.ext_iff.not.mp hjv]
  simp [h, Finset.sum_add_distrib]

private lemma infoPropMatrix_mulVec_zero (N : ℕ) (q : Fin (N + 2) → ℝ) (f : Fin (N + 2) → ℝ) :
    (infoPropMatrix N q *ᵥ f) 0 = f 0 := by
  have h := sum_ite_val_one (u := (0 : Fin (N + 2))) 1 f
  rw [Fin.val_zero, one_mul] at h
  simp only [Matrix.mulVec, dotProduct, infoPropMatrix_apply, Fin.val_zero, ↓reduceIte]
  exact h

private lemma infoPropMatrix_mulVec_last (N : ℕ) (q : Fin (N + 2) → ℝ) (f : Fin (N + 2) → ℝ) :
    (infoPropMatrix N q *ᵥ f) (Fin.last (N + 1)) = f (Fin.last (N + 1)) := by
  have h := sum_ite_val_one (u := Fin.last (N + 1)) 1 f
  rw [Fin.val_last, one_mul] at h
  have h1 : N + 1 ≠ 0 := by omega
  have h2 : N + 1 ≠ N := by omega
  simp only [Matrix.mulVec, dotProduct, infoPropMatrix_apply, Fin.val_last, h1, h2, ↓reduceIte]
  exact h

private lemma infoPropMatrix_mulVec_penult {N : ℕ} (hN : 1 ≤ N) (q : Fin (N + 2) → ℝ)
    (f : Fin (N + 2) → ℝ) :
    (infoPropMatrix N q *ᵥ f) ⟨N, by omega⟩ =
      (1 / 2) * f 0 + (1 / 2) * f (Fin.last (N + 1)) := by
  have h := sum_ite_val_two (u := (0 : Fin (N + 2))) (v := Fin.last (N + 1)) (by simp)
    (1 / 2) (1 / 2) f
  rw [Fin.val_zero, Fin.val_last] at h
  have hN0 : N ≠ 0 := by omega
  simp only [Matrix.mulVec, dotProduct, infoPropMatrix_apply, hN0, ↓reduceIte]
  exact h

private lemma infoPropMatrix_mulVec_one {N : ℕ} (hN : 2 ≤ N) (q : Fin (N + 2) → ℝ)
    (f : Fin (N + 2) → ℝ) :
    (infoPropMatrix N q *ᵥ f) 1 = q 1 * f 0 + (1 - q 1) * f (Fin.last (N + 1)) := by
  have h := sum_ite_val_two (u := (0 : Fin (N + 2))) (v := Fin.last (N + 1)) (by simp)
    (q 1) (1 - q 1) f
  rw [Fin.val_zero, Fin.val_last] at h
  have h1v := val_one_fin N
  have h1_0 : (1 : ℕ) ≠ 0 := by omega
  have h1_N : (1 : ℕ) ≠ N := by omega
  have h1_N1 : (1 : ℕ) ≠ N + 1 := by omega
  simp only [Matrix.mulVec, dotProduct, infoPropMatrix_apply, h1v, h1_0, h1_N, h1_N1, ↓reduceIte]
  exact h

private lemma infoPropMatrix_mulVec_mid (N : ℕ) (q : Fin (N + 2) → ℝ) (f : Fin (N + 2) → ℝ)
    {i : Fin (N + 2)} (hi2 : 2 ≤ i.1) (hiN : i.1 < N) :
    (infoPropMatrix N q *ᵥ f) i =
      q i * f ⟨i.1 - 1, by omega⟩ + (1 - q i) * f ⟨N, by omega⟩ := by
  have h := sum_ite_val_two (u := (⟨i.1 - 1, by omega⟩ : Fin (N + 2)))
    (v := (⟨N, by omega⟩ : Fin (N + 2))) (by simp; omega) (q i) (1 - q i) f
  have hi0 : i.1 ≠ 0 := by omega
  have hiN_ne : i.1 ≠ N := by omega
  have hiN1 : i.1 ≠ N + 1 := by omega
  have hi1 : i.1 ≠ 1 := by omega
  simp only [Matrix.mulVec, dotProduct, infoPropMatrix_apply, hi0, hiN_ne, hiN1, hi1, ↓reduceIte]
  exact h

private lemma infoPropMatrix_mem_rowStochastic {N : ℕ} {q : Fin (N + 2) → ℝ}
    (hq : ∀ i : Fin (N + 2), 1 ≤ i.1 → i.1 < N → q i ∈ Set.Icc 0 1) :
    infoPropMatrix N q ∈ Matrix.rowStochastic ℝ (Fin (N + 2)) := by
  rw [Matrix.mem_rowStochastic_iff_sum]; refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [infoPropMatrix_apply]
    by_cases hi0 : i.1 = 0
    · simp only [hi0, ↓reduceIte]; split_ifs <;> norm_num
    · simp only [hi0, ↓reduceIte]
      by_cases hiN : i.1 = N
      · simp only [hiN, ↓reduceIte]; split_ifs <;> norm_num
      · simp only [hiN, ↓reduceIte]
        by_cases hiN1 : i.1 = N + 1
        · simp only [hiN1, ↓reduceIte]; split_ifs <;> norm_num
        · simp only [hiN1, ↓reduceIte]
          have hlt := i.2
          obtain ⟨hq0, hq1⟩ := hq i (by omega) (by omega)
          by_cases hi1 : i.1 = 1 <;> simp only [hi1, ↓reduceIte] <;> split_ifs <;> linarith
  · have hmul1 : ∑ j : Fin (N + 2), infoPropMatrix N q i j = (infoPropMatrix N q *ᵥ 1) i := by
      simp [Matrix.mulVec, dotProduct]
    rw [hmul1]; have hlt := i.2
    by_cases hi0 : i.1 = 0
    · rw [show i = 0 from Fin.ext hi0, infoPropMatrix_mulVec_zero]; rfl
    · by_cases hiN1 : i.1 = N + 1
      · rw [show i = Fin.last (N + 1) from Fin.ext hiN1, infoPropMatrix_mulVec_last]; rfl
      · by_cases hiN : i.1 = N
        · rw [show i = ⟨N, by omega⟩ from Fin.ext hiN, infoPropMatrix_mulVec_penult (by omega)]
          norm_num
        · by_cases hi1 : i.1 = 1
          · have hN2 : 2 ≤ N := by omega
            rw [show i = 1 from Fin.ext (hi1.trans (val_one_fin N).symm),
              infoPropMatrix_mulVec_one hN2]
            simp
          · rw [infoPropMatrix_mulVec_mid N q 1 (by omega) (by omega)]; simp

/-- For `0 ≤ b ≤ 1`, `infoPropCredal N b` is a credal Markov set on `Fin (N + 2)`. -/
theorem isCredalMarkovSet_infoPropCredal (N : ℕ) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    IsCredalMarkovSet (infoPropCredal N b) := by
  let Q₀ : Set (Fin (N + 2) → ℝ) :=
    Set.univ.pi fun i : Fin (N + 2) ↦ if 1 ≤ i.1 ∧ i.1 < N then Set.Icc 0 b else {0}
  have himg : infoPropCredal N b = infoPropMatrix N '' Q₀ := by
    ext M; rw [mem_infoPropCredal_iff, mem_image]
    refine ⟨fun ⟨q, hq, hEq⟩ ↦ ?_, fun ⟨q, hq, hEq⟩ ↦ ⟨q, fun i hi1 hiN ↦ ?_, hEq⟩⟩
    · subst hEq
      refine ⟨fun i ↦ if 1 ≤ i.1 ∧ i.1 < N then q i else 0, fun i _ ↦ ?_, ?_⟩
      · by_cases hi : 1 ≤ i.1 ∧ i.1 < N <;> simp [hi, hq]
      · ext i j; simp only [infoPropMatrix_apply]; have hlt := i.2
        by_cases hi0 : i.1 = 0
        · simp [hi0]
        · by_cases hiN : i.1 = N
          · simp [hiN]
          · by_cases hiN1 : i.1 = N + 1
            · simp [hiN1]
            · have hmid : 1 ≤ i.1 ∧ i.1 < N := ⟨by omega, by omega⟩
              simp [hi0, hiN, hiN1, hmid]
    · simpa [hi1, hiN] using hq i (mem_univ i)
  have hQ₀_compact : IsCompact Q₀ := isCompact_univ_pi fun i ↦ by
    by_cases hi : 1 ≤ i.1 ∧ i.1 < N <;> simp [hi, isCompact_Icc]
  have hcont : Continuous (infoPropMatrix N) := by
    have hite : ∀ (P : Prop) [Decidable P] {f g : (Fin (N + 2) → ℝ) → ℝ},
        Continuous f → Continuous g → Continuous (fun q ↦ if P then f q else g q) := by
      intro P _ f g hf hg
      by_cases h : P <;> [simp_rw [h, ite_true]; simp_rw [h, ite_false]] <;> assumption
    refine (continuous_id : Continuous (Matrix.of :
      (Fin (N + 2) → Fin (N + 2) → ℝ) → Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ)).comp
      (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
    repeat' first | apply hite | fun_prop
  rw [isCredalMarkovSet_iff]
  refine ⟨fun _ ⟨q, hq, hEq⟩ ↦ hEq ▸ infoPropMatrix_mem_rowStochastic fun i h1 h2 ↦
      ⟨(hq i h1 h2).1, (hq i h1 h2).2.trans hb1⟩,
    ⟨infoPropMatrix N 0, 0, fun _ _ _ ↦ ⟨le_rfl, hb0⟩, rfl⟩,
    by rw [himg]; exact hQ₀_compact.image hcont, ?_, ?_⟩
  · rintro _ ⟨q₁, hq₁, rfl⟩ _ ⟨q₂, hq₂, rfl⟩ a c ha hc hac
    refine ⟨a • q₁ + c • q₂, fun i h1 h2 ↦ (convex_Icc 0 b) (hq₁ i h1 h2) (hq₂ i h1 h2) ha hc hac,
      ?_⟩
    ext i j
    simp only [infoPropMatrix_apply, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    split_ifs <;> linarith
  · rw [hasSeparatelySpecifiedRows_def]; intro F hF
    have hex : ∀ x : Fin (N + 2), ∃ q : Fin (N + 2) → ℝ,
        (∀ i : Fin (N + 2), 1 ≤ i.1 → i.1 < N → q i ∈ Set.Icc 0 b) ∧
          infoPropMatrix N q = F x := fun x ↦ mem_infoPropCredal_iff.mp (hF x)
    choose q hq hFq using hex
    refine ⟨fun i ↦ q i i, fun i hi1 hiN ↦ hq i i hi1 hiN, ?_⟩
    ext i j; exact congrFun (congrFun (hFq i) i) j

private lemma hitProb_infoPropMatrix_vals {N : ℕ} (hN : 2 ≤ N) {q : Fin (N + 2) → ℝ}
    (hq : ∀ i : Fin (N + 2), 1 ≤ i.1 → i.1 < N → q i ∈ Set.Icc 0 1) :
    hitProb (infoPropMatrix N q) {0} 0 = 1 ∧
      hitProb (infoPropMatrix N q) {0} (Fin.last (N + 1)) = 0 ∧
      hitProb (infoPropMatrix N q) {0} ⟨N, by omega⟩ = 1 / 2 ∧
      hitProb (infoPropMatrix N q) {0} 1 = q 1 ∧
      ∀ i : Fin (N + 2), 2 ≤ i.1 → i.1 < N →
        hitProb (infoPropMatrix N q) {0} i =
          q i * hitProb (infoPropMatrix N q) {0} ⟨i.1 - 1, by omega⟩ + (1 - q i) * (1 / 2) := by
  have hst := infoPropMatrix_mem_rowStochastic hq
  have hp0 : hitProb (infoPropMatrix N q) {0} 0 = 1 := hitProb_eq_one_of_mem _ (mem_singleton 0)
  have hlast_nr : Fin.last (N + 1) ∈ nonReachSet (infoPropMatrix N q) {0} := by
    refine sinkAbsorbing_mem_nonReachSet (B := {Fin.last (N + 1)}) hst ?_
      (mem_singleton _) fun y ↦ ?_
    · rw [disjoint_singleton]; exact Fin.ext_iff.not.mpr (by simp)
    · have h1 : N + 1 ≠ 0 := by omega
      have h2 : N + 1 ≠ N := by omega
      simp only [infoPropMatrix_apply, Fin.val_last, h1, h2, ↓reduceIte]
      by_cases hy : y = Fin.last (N + 1)
      · subst hy; simp
      · simp [hy, show y.1 ≠ N + 1 from fun h ↦ hy (Fin.ext h)]
  have hplast : hitProb (infoPropMatrix N q) {0} (Fin.last (N + 1)) = 0 :=
    (hitProb_eq_zero_iff_mem_nonReachSet hst).mpr hlast_nr
  have hpN : hitProb (infoPropMatrix N q) {0} ⟨N, by omega⟩ = 1 / 2 := by
    have hnot0 : (⟨N, by omega⟩ : Fin (N + 2)) ∉ ({0} : Set (Fin (N + 2))) := by
      rw [mem_singleton_iff]; exact Fin.ext_iff.not.mpr (by simp; omega)
    rw [hitProb_apply_of_notMem hst hnot0, infoPropMatrix_mulVec_penult (by omega), hp0, hplast]
    ring
  have hp1 : hitProb (infoPropMatrix N q) {0} 1 = q 1 := by
    have hnot0 : (1 : Fin (N + 2)) ∉ ({0} : Set (Fin (N + 2))) := by
      rw [mem_singleton_iff]; exact Fin.ext_iff.not.mpr (by rw [val_one_fin]; simp)
    rw [hitProb_apply_of_notMem hst hnot0, infoPropMatrix_mulVec_one hN, hp0, hplast]; ring
  refine ⟨hp0, hplast, hpN, hp1, fun i hi2 hiN ↦ ?_⟩
  have hnot0 : i ∉ ({0} : Set (Fin (N + 2))) := by
    rw [mem_singleton_iff]; exact Fin.ext_iff.not.mpr (by rw [Fin.val_zero]; omega)
  rw [hitProb_apply_of_notMem hst hnot0, infoPropMatrix_mulVec_mid N q _ hi2 hiN, hpN]

private lemma nonReachSet_infoPropMatrix_eq_last {N : ℕ} (hN : 2 ≤ N) {b : ℝ} (hb1 : b < 1)
    {q : Fin (N + 2) → ℝ} (hq : ∀ i : Fin (N + 2), 1 ≤ i.1 → i.1 < N → q i ∈ Set.Icc 0 b)
    (hq1 : 0 < q 1) :
    nonReachSet (infoPropMatrix N q) {0} = {Fin.last (N + 1)} := by
  have hq01 : ∀ i : Fin (N + 2), 1 ≤ i.1 → i.1 < N → q i ∈ Set.Icc 0 1 :=
    fun i h1 h2 ↦ ⟨(hq i h1 h2).1, (hq i h1 h2).2.trans hb1.le⟩
  have hst := infoPropMatrix_mem_rowStochastic hq01
  obtain ⟨hp0, hplast, hpN, hp1, hpmid⟩ := hitProb_infoPropMatrix_vals hN hq01
  ext x; rw [← hitProb_eq_zero_iff_mem_nonReachSet hst, mem_singleton_iff]
  refine ⟨fun hzero ↦ ?_, fun h ↦ h ▸ hplast⟩
  by_contra hne_last
  have hlt := x.2
  have hx_le : x.1 ≤ N := by
    have : x.1 ≠ N + 1 := fun hv ↦ hne_last (Fin.ext hv)
    omega
  by_cases hx0 : x.1 = 0
  · rw [show x = 0 from Fin.ext hx0, hp0] at hzero; norm_num at hzero
  · by_cases hx1 : x.1 = 1
    · rw [show x = 1 from Fin.ext (hx1.trans (val_one_fin N).symm), hp1] at hzero; linarith
    · by_cases hxN : x.1 = N
      · rw [show x = ⟨N, by omega⟩ from Fin.ext hxN, hpN] at hzero; norm_num at hzero
      · have hrec := hpmid x (by omega) (by omega)
        obtain ⟨hqx0, hqxb⟩ := hq x (by omega) (by omega)
        have hnn :=
          mul_nonneg hqx0 (hitProb_mem_Icc (infoPropMatrix N q) {0} ⟨x.1 - 1, by omega⟩).1
        linarith

/-- For `2 ≤ N` and `0 < b < 1`, the non-upper-reaching state set of `infoPropCredal N b` toward
target `{0}` is `{Fin.last (N + 1)}`. -/
theorem nonUpperReach_infoPropCredal {N : ℕ} (hN : 2 ≤ N) {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    nonUpperReach (infoPropCredal N b) {0} = {Fin.last (N + 1)} := by
  have hC := isCredalMarkovSet_infoPropCredal N hb0.le hb1.le
  have hMb : infoPropMatrix N (fun _ ↦ b) ∈ infoPropCredal N b :=
    ⟨fun _ ↦ b, fun _ _ _ ↦ ⟨hb0.le, le_rfl⟩, rfl⟩
  refine Subset.antisymm
    ((nonUpperReach_subset_nonReachSet hC.subset_rowStochastic hMb {0}).trans_eq
      (nonReachSet_infoPropMatrix_eq_last hN hb1 (fun _ _ _ ↦ ⟨hb0.le, le_rfl⟩) hb0)) ?_
  rw [singleton_subset_iff, hC.nonUpperReach_eq_biInter_nonReachSet, mem_iInter₂]
  rintro _ ⟨q, hq, rfl⟩
  have hq01 : ∀ i : Fin (N + 2), 1 ≤ i.1 → i.1 < N → q i ∈ Set.Icc 0 1 :=
    fun i h1 h2 ↦ ⟨(hq i h1 h2).1, (hq i h1 h2).2.trans hb1.le⟩
  exact (hitProb_eq_zero_iff_mem_nonReachSet (infoPropMatrix_mem_rowStochastic hq01)).mp
    (hitProb_infoPropMatrix_vals hN hq01).2.1

private lemma infoPropMatrix_entry_param_mid (N : ℕ) (q : Fin (N + 2) → ℝ) {i : Fin (N + 2)}
    (hi2 : 2 ≤ i.1) (hiN : i.1 < N) :
    infoPropMatrix N q i ⟨i.1 - 1, by omega⟩ = q i := by
  simp [infoPropMatrix_apply, show i.1 ≠ 0 by omega, show i.1 ≠ N by omega,
    show i.1 ≠ N + 1 by omega, show i.1 ≠ 1 by omega]

private lemma upperTransOp_infoPropCredal_fixed {N : ℕ} (hN : 2 ≤ N) {b : ℝ}
    (hb0 : 0 < b) (hb1 : b < 1) {f : Fin (N + 2) → ℝ}
    (hf0 : f 0 = 1) (hflast : f (Fin.last (N + 1)) = 0) :
    upperTransOp (infoPropCredal N b) f 0 = 1 ∧
      upperTransOp (infoPropCredal N b) f (Fin.last (N + 1)) = 0 ∧
      upperTransOp (infoPropCredal N b) f ⟨N, by omega⟩ = 1 / 2 ∧
      upperTransOp (infoPropCredal N b) f 1 = b := by
  have hC := isCredalMarkovSet_infoPropCredal N hb0.le hb1.le
  have hM0 : infoPropMatrix N 0 ∈ infoPropCredal N b := ⟨0, fun _ _ _ ↦ ⟨le_rfl, hb0.le⟩, rfl⟩
  have hMb : infoPropMatrix N (fun _ ↦ b) ∈ infoPropCredal N b :=
    ⟨fun _ ↦ b, fun _ _ _ ↦ ⟨hb0.le, le_rfl⟩, rfl⟩
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · rw [upperTransOp_apply]; refine csSup_le (hC.nonempty.image _) ?_
    rintro _ ⟨_, ⟨q, -, rfl⟩, rfl⟩; simp [infoPropMatrix_mulVec_zero, hf0]
  · simpa [infoPropMatrix_mulVec_zero, hf0] using
      mulVec_le_upperTransOp hC.subset_rowStochastic hM0 f 0
  · rw [upperTransOp_apply]; refine csSup_le (hC.nonempty.image _) ?_
    rintro _ ⟨_, ⟨q, -, rfl⟩, rfl⟩; simp [infoPropMatrix_mulVec_last, hflast]
  · simpa [infoPropMatrix_mulVec_last, hflast] using
      mulVec_le_upperTransOp hC.subset_rowStochastic hM0 f (Fin.last (N + 1))
  · rw [upperTransOp_apply]; refine csSup_le (hC.nonempty.image _) ?_
    rintro _ ⟨_, ⟨q, -, rfl⟩, rfl⟩; dsimp only
    rw [infoPropMatrix_mulVec_penult (by omega), hf0, hflast]; norm_num
  · have h := mulVec_le_upperTransOp hC.subset_rowStochastic hM0 f ⟨N, by omega⟩
    rw [infoPropMatrix_mulVec_penult (by omega), hf0, hflast] at h; linarith
  · rw [upperTransOp_apply]; refine csSup_le (hC.nonempty.image _) ?_
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩; dsimp only
    rw [infoPropMatrix_mulVec_one hN, hf0, hflast]
    have h1b := (hq 1 (by rw [val_one_fin]) (by rw [val_one_fin]; omega)).2
    linarith
  · have h := mulVec_le_upperTransOp hC.subset_rowStochastic hMb f 1
    rw [infoPropMatrix_mulVec_one hN, hf0, hflast] at h; linarith

private lemma upperTransOp_infoPropCredal_mid_of_le {N : ℕ} {b : ℝ}
    (hb0 : 0 < b) (hb1 : b < 1) {f : Fin (N + 2) → ℝ} (hfN : f ⟨N, by omega⟩ = 1 / 2)
    {i : Fin (N + 2)} (hi2 : 2 ≤ i.1) (hiN : i.1 < N) (hle : f ⟨i.1 - 1, by omega⟩ ≤ 1 / 2) :
    upperTransOp (infoPropCredal N b) f i = 1 / 2 := by
  have hC := isCredalMarkovSet_infoPropCredal N hb0.le hb1.le
  have hM0 : infoPropMatrix N 0 ∈ infoPropCredal N b := ⟨0, fun _ _ _ ↦ ⟨le_rfl, hb0.le⟩, rfl⟩
  refine le_antisymm ?_ ?_
  · rw [upperTransOp_apply]; refine csSup_le (hC.nonempty.image _) ?_
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩; dsimp only
    rw [infoPropMatrix_mulVec_mid N q f hi2 hiN, hfN]
    nlinarith [(hq i (by omega) hiN).1]
  · have h := mulVec_le_upperTransOp hC.subset_rowStochastic hM0 f i
    rw [infoPropMatrix_mulVec_mid N 0 f hi2 hiN, hfN] at h; simpa using h

private lemma upperTransOp_infoPropCredal_mid_of_gt {N : ℕ} {b : ℝ}
    (hb0 : 0 < b) (hb1 : b < 1) {f : Fin (N + 2) → ℝ} (hfN : f ⟨N, by omega⟩ = 1 / 2)
    {i : Fin (N + 2)} (hi2 : 2 ≤ i.1) (hiN : i.1 < N) (hgt : 1 / 2 < f ⟨i.1 - 1, by omega⟩) :
    upperTransOp (infoPropCredal N b) f i = 1 / 2 + b * (f ⟨i.1 - 1, by omega⟩ - 1 / 2) := by
  have hC := isCredalMarkovSet_infoPropCredal N hb0.le hb1.le
  have hMb : infoPropMatrix N (fun _ ↦ b) ∈ infoPropCredal N b :=
    ⟨fun _ ↦ b, fun _ _ _ ↦ ⟨hb0.le, le_rfl⟩, rfl⟩
  refine le_antisymm ?_ ?_
  · rw [upperTransOp_apply]; refine csSup_le (hC.nonempty.image _) ?_
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩; dsimp only
    rw [infoPropMatrix_mulVec_mid N q f hi2 hiN, hfN]
    nlinarith [(hq i (by omega) hiN).2]
  · have h := mulVec_le_upperTransOp hC.subset_rowStochastic hMb f i
    rw [infoPropMatrix_mulVec_mid N (fun _ ↦ b) f hi2 hiN, hfN] at h; linarith

private lemma eq_b_of_opt_one {N : ℕ} (hN : 2 ≤ N) {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    {q' : Fin (N + 2) → ℝ} {f : Fin (N + 2) → ℝ} (hf0 : f 0 = 1)
    (hflast : f (Fin.last (N + 1)) = 0)
    (hopt : (infoPropMatrix N q' *ᵥ f) 1 = upperTransOp (infoPropCredal N b) f 1) :
    q' 1 = b := by
  rw [infoPropMatrix_mulVec_one hN, hf0, hflast,
    (upperTransOp_infoPropCredal_fixed hN hb0 hb1 hf0 hflast).2.2.2] at hopt
  linarith

private lemma eq_b_of_opt_mid {N : ℕ} {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    {q' : Fin (N + 2) → ℝ} {f : Fin (N + 2) → ℝ} (hfN : f ⟨N, by omega⟩ = 1 / 2)
    {i : Fin (N + 2)} (hi2 : 2 ≤ i.1) (hiN : i.1 < N) (hgt : 1 / 2 < f ⟨i.1 - 1, by omega⟩)
    (hopt : (infoPropMatrix N q' *ᵥ f) i = upperTransOp (infoPropCredal N b) f i) :
    q' i = b := by
  rw [infoPropMatrix_mulVec_mid N q' f hi2 hiN, hfN,
    upperTransOp_infoPropCredal_mid_of_gt hb0 hb1 hfN hi2 hiN hgt] at hopt
  exact mul_right_cancel₀ (sub_pos.mpr hgt).ne' (by linarith)

private lemma eq_zero_of_opt_mid {N : ℕ} {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    {q' : Fin (N + 2) → ℝ} {f : Fin (N + 2) → ℝ} (hfN : f ⟨N, by omega⟩ = 1 / 2)
    {i : Fin (N + 2)} (hi2 : 2 ≤ i.1) (hiN : i.1 < N) (hlt : f ⟨i.1 - 1, by omega⟩ < 1 / 2)
    (hopt : (infoPropMatrix N q' *ᵥ f) i = upperTransOp (infoPropCredal N b) f i) :
    q' i = 0 := by
  rw [infoPropMatrix_mulVec_mid N q' f hi2 hiN, hfN,
    upperTransOp_infoPropCredal_mid_of_le hb0 hb1 hfN hi2 hiN hlt.le] at hopt
  exact mul_right_cancel₀ (sub_neg.mpr hlt).ne (by linarith)

private lemma eq_prev_of_tie_mid {N : ℕ} {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    {q q' : Fin (N + 2) → ℝ} {f : Fin (N + 2) → ℝ} (hfN : f ⟨N, by omega⟩ = 1 / 2)
    {i : Fin (N + 2)} (hi2 : 2 ≤ i.1) (hiN : i.1 < N) (heq : f ⟨i.1 - 1, by omega⟩ = 1 / 2)
    (htie : (infoPropMatrix N q *ᵥ f) i = upperTransOp (infoPropCredal N b) f i →
      infoPropMatrix N q' i = infoPropMatrix N q i) :
    q' i = q i := by
  have hcur : (infoPropMatrix N q *ᵥ f) i = upperTransOp (infoPropCredal N b) f i := by
    rw [infoPropMatrix_mulVec_mid N q f hi2 hiN, hfN, heq,
      upperTransOp_infoPropCredal_mid_of_le hb0 hb1 hfN hi2 hiN heq.le]; ring
  have hent := congrFun (htie hcur) ⟨i.1 - 1, by omega⟩
  rwa [infoPropMatrix_entry_param_mid N q' hi2 hiN,
    infoPropMatrix_entry_param_mid N q hi2 hiN] at hent

private lemma hitProb_prefix_b_formula {N : ℕ} (hN : 2 ≤ N) {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k < N) {q : Fin (N + 2) → ℝ}
    (hq_b : ∀ i : Fin (N + 2), 1 ≤ i.1 → i.1 ≤ k → q i = b)
    (hq_0 : ∀ i : Fin (N + 2), k < i.1 → i.1 < N → q i = 0) :
    (∀ i : Fin (N + 2), 1 ≤ i.1 → i.1 ≤ k →
      hitProb (infoPropMatrix N q) {0} i = 1 / 2 + b ^ (i.1 - 1) * (b - 1 / 2)) ∧
    (∀ i : Fin (N + 2), k < i.1 → i.1 < N →
      hitProb (infoPropMatrix N q) {0} i = 1 / 2) := by
  have hq01 : ∀ i : Fin (N + 2), 1 ≤ i.1 → i.1 < N → q i ∈ Set.Icc 0 1 := fun i hi1 hiN ↦ by
    by_cases hik : i.1 ≤ k
    · rw [hq_b i hi1 hik]; exact ⟨hb0.le, hb1.le⟩
    · rw [hq_0 i (by omega) hiN]; exact ⟨le_rfl, zero_le_one⟩
  obtain ⟨-, -, -, hp1, hpmid⟩ := hitProb_infoPropMatrix_vals hN hq01
  have hpref : ∀ (d : ℕ) (_ : d + 1 ≤ k),
      hitProb (infoPropMatrix N q) {0} ⟨d + 1, by omega⟩ = 1 / 2 + b ^ d * (b - 1 / 2) := by
    intro d hdk; induction d with
    | zero =>
      rw [show (⟨1, by omega⟩ : Fin (N + 2)) = 1 from Fin.ext (val_one_fin N).symm, hp1,
        hq_b 1 (by rw [val_one_fin]) (by rw [val_one_fin]; exact hk1)]
      norm_num
    | succ s ih =>
      have hstep := hpmid ⟨s + 2, by omega⟩ (by simp) (by simp; omega)
      have hqb := hq_b ⟨s + 2, by omega⟩ (by simp) hdk
      have hidx : (⟨(⟨s + 2, by omega⟩ : Fin (N + 2)).1 - 1, by omega⟩ : Fin (N + 2)) =
          ⟨s + 1, by omega⟩ := Fin.ext (by simp)
      rw [hidx] at hstep
      rw [hstep, hqb, ih (by omega), pow_succ']; ring
  refine ⟨fun i hi1 hik ↦ ?_, fun i hik hiN ↦ ?_⟩
  · have h := hpref (i.1 - 1) (by omega)
    have heqi : (⟨i.1 - 1 + 1, by omega⟩ : Fin (N + 2)) = i := Fin.ext (by simp; omega)
    rwa [heqi] at h
  · rw [hpmid i (by omega) hiN, hq_0 i hik hiN]; ring

private lemma hitProb_all_b_eq_upperHitProb {N : ℕ} (hN : 2 ≤ N) {b : ℝ}
    (hb_half : 1 / 2 < b) (hb1 : b < 1) {q : Fin (N + 2) → ℝ}
    (hq_b : ∀ i : Fin (N + 2), 1 ≤ i.1 → i.1 < N → q i = b) :
    hitProb (infoPropMatrix N q) {0} = upperHitProb (infoPropCredal N b) {0} := by
  have hb0 : 0 < b := by linarith
  have hC := isCredalMarkovSet_infoPropCredal N hb0.le hb1.le
  have hM : infoPropMatrix N q ∈ infoPropCredal N b :=
    ⟨q, fun i hi1 hiN ↦ by rw [hq_b i hi1 hiN]; exact ⟨hb0.le, le_rfl⟩, rfl⟩
  have hq01 : ∀ i : Fin (N + 2), 1 ≤ i.1 → i.1 < N → q i ∈ Set.Icc 0 1 :=
    fun i hi1 hiN ↦ by rw [hq_b i hi1 hiN]; exact ⟨hb0.le, hb1.le⟩
  obtain ⟨hp0, hplast, hpN, -, -⟩ := hitProb_infoPropMatrix_vals hN hq01
  obtain ⟨hpref, -⟩ := hitProb_prefix_b_formula hN hb0 hb1 (k := N - 1) (by omega) (by omega)
    (fun i hi1 hik ↦ hq_b i hi1 (by omega)) (fun _ hik hiN ↦ by omega)
  obtain ⟨hu0, hulast, huN, hu1⟩ := upperTransOp_infoPropCredal_fixed hN hb0 hb1 hp0 hplast
  have hopt : infoPropMatrix N q *ᵥ hitProb (infoPropMatrix N q) {0} =
      upperTransOp (infoPropCredal N b) (hitProb (infoPropMatrix N q) {0}) := by
    ext i; have hlt := i.2
    by_cases hi0 : i.1 = 0
    · rw [show i = 0 from Fin.ext hi0, infoPropMatrix_mulVec_zero, hp0, hu0]
    · by_cases hiN1 : i.1 = N + 1
      · rw [show i = Fin.last (N + 1) from Fin.ext hiN1, infoPropMatrix_mulVec_last, hplast,
          hulast]
      · by_cases hiN : i.1 = N
        · rw [show i = ⟨N, by omega⟩ from Fin.ext hiN, infoPropMatrix_mulVec_penult (by omega),
            hp0, hplast, huN]
          ring
        · by_cases hi1 : i.1 = 1
          · rw [show i = 1 from Fin.ext (hi1.trans (val_one_fin N).symm),
              infoPropMatrix_mulVec_one hN, hp0, hplast,
              hq_b 1 (by rw [val_one_fin]) (by rw [val_one_fin]; omega), hu1]
            ring
          · have hi2 : 2 ≤ i.1 := by omega
            have hiltN : i.1 < N := by omega
            have hprev_gt : 1 / 2 < hitProb (infoPropMatrix N q) {0} ⟨i.1 - 1, by omega⟩ := by
              rw [hpref ⟨i.1 - 1, by omega⟩ (by simp; omega) (by simp; omega)]
              nlinarith [pow_pos hb0 (i.1 - 1 - 1)]
            rw [upperTransOp_infoPropCredal_mid_of_gt hb0 hb1 hpN hi2 hiltN hprev_gt,
              infoPropMatrix_mulVec_mid N q _ hi2 hiltN, hq_b i (by omega) hiltN, hpN]
            ring
  have hbell := hitProb_eq_bellman (infoPropMatrix_mem_rowStochastic hq01) {0}
  rw [hopt] at hbell
  exact le_antisymm (hitProb_le_upperHitProb hM {0})
    ((hC.isLeast_upperHitProb {0}).2 ⟨fun x ↦ (hitProb_mem_Icc _ _ x).1, hbell⟩)

/-! ### 3. Counterexample at `N = 4`, `b = 9 / 10` stabilizing in three iterations -/

/-- Parameter vector `![0, 1 / 4, 0, 9 / 10, 0, 0]` on `Fin 6` (`N = 4`, `b = 9 / 10`) with
`q₀ 1 = 1 / 4 ∈ (0, 1 / 2)`, `q₀ 2 = 0`, and `q₀ 3 = 9 / 10`. -/
noncomputable def infoPropCounterexampleParams : Fin 6 → ℝ :=
  ![0, 1 / 4, 0, 9 / 10, 0, 0]

/-- Definitional unfolding of `infoPropCounterexampleParams`. -/
theorem infoPropCounterexampleParams_def :
    infoPropCounterexampleParams = ![0, 1 / 4, 0, 9 / 10, 0, 0] := by rfl

/-- Initial `6 × 6` transition matrix `infoPropMatrix 4 infoPropCounterexampleParams` in
`infoPropCredal 4 (9 / 10)`. -/
noncomputable def infoPropCounterexampleInit : Matrix (Fin 6) (Fin 6) ℝ :=
  infoPropMatrix 4 infoPropCounterexampleParams

/-- Definitional unfolding of `infoPropCounterexampleInit`. -/
theorem infoPropCounterexampleInit_def :
    infoPropCounterexampleInit = infoPropMatrix 4 infoPropCounterexampleParams := by rfl

/-- At `N = 4` and `b = 9 / 10` (`1 / 2 < b ^ 4` and `b < 1`), initializing at
`infoPropCounterexampleInit` satisfies `q₀ 1 ∈ (0, 1 / 2)` and `nonReachSet T₀ {0} =
nonUpperReach (infoPropCredal 4 (9 / 10)) {0}`, yet every `IsUpperAlgoSeq` starting at `T 0 = T₀`
preserves `q 3 = 9 / 10` by row-wise tiebreaking, stabilizes early at `p 2 = upperHitProb` (three
iterations instead of `N = 4`), and has `p 2 2 = (9 / 10) ^ 2 + (1 - 9 / 10) / 2 ≠ (9 / 10) ^ 2`.
-/
theorem infoPropCounterexample_stabilizes_early :
    ((1 / 2 : ℝ) < (9 / 10 : ℝ) ^ 4 ∧ (9 / 10 : ℝ) < 1) ∧
    infoPropCounterexampleInit ∈ infoPropCredal 4 (9 / 10) ∧
    infoPropCounterexampleParams 1 ∈ Set.Ioo 0 (1 / 2) ∧
    nonReachSet infoPropCounterexampleInit {0} = nonUpperReach (infoPropCredal 4 (9 / 10)) {0} ∧
    (∃ (T : ℕ → Matrix (Fin 6) (Fin 6) ℝ) (p : ℕ → Fin 6 → ℝ),
      T 0 = infoPropCounterexampleInit ∧ IsUpperAlgoSeq (infoPropCredal 4 (9 / 10)) {0} T p) ∧
    ∀ (T : ℕ → Matrix (Fin 6) (Fin 6) ℝ) (p : ℕ → Fin 6 → ℝ),
      IsUpperAlgoSeq (infoPropCredal 4 (9 / 10)) {0} T p →
      T 0 = infoPropCounterexampleInit →
      p 2 = upperHitProb (infoPropCredal 4 (9 / 10)) {0} ∧
      p 2 2 = (9 / 10 : ℝ) ^ 2 + (1 - 9 / 10) / 2 ∧
      p 2 2 ≠ (9 / 10 : ℝ) ^ 2 := by
  have hN : (2 : ℕ) ≤ 4 := by decide
  have hb0 : (0 : ℝ) < 9 / 10 := by norm_num
  have hb_half : (1 / 2 : ℝ) < 9 / 10 := by norm_num
  have hb1 : (9 / 10 : ℝ) < 1 := by norm_num
  have hC := isCredalMarkovSet_infoPropCredal 4 hb0.le hb1.le
  have hq0_mem : ∀ i : Fin 6, 1 ≤ i.1 → i.1 < 4 →
      infoPropCounterexampleParams i ∈ Set.Icc 0 (9 / 10) := by
    intro i hi1 hi4; fin_cases i <;> simp [infoPropCounterexampleParams] at hi1 hi4 ⊢ <;> norm_num
  have hinit_mem : infoPropCounterexampleInit ∈ infoPropCredal 4 (9 / 10) :=
    ⟨infoPropCounterexampleParams, hq0_mem, rfl⟩
  have hq0_1 : infoPropCounterexampleParams 1 ∈ Set.Ioo 0 (1 / 2) := by
    simp [infoPropCounterexampleParams]; norm_num
  have hnr_init : nonReachSet infoPropCounterexampleInit {0} =
      nonUpperReach (infoPropCredal 4 (9 / 10)) {0} := by
    rw [infoPropCounterexampleInit_def,
      nonReachSet_infoPropMatrix_eq_last hN hb1 hq0_mem hq0_1.1,
      nonUpperReach_infoPropCredal hN hb0 hb1]
  refine ⟨⟨by norm_num, hb1⟩, hinit_mem, hq0_1, hnr_init,
    hC.exists_isUpperAlgoSeq hinit_mem hnr_init, fun T p hseq hT0 ↦ ?_⟩
  have hseq_iff := isUpperAlgoSeq_iff.mp hseq
  have hq0_01 : ∀ i : Fin 6, 1 ≤ i.1 → i.1 < 4 → infoPropCounterexampleParams i ∈ Set.Icc 0 1 :=
    fun i h1 h4 ↦ ⟨(hq0_mem i h1 h4).1, (hq0_mem i h1 h4).2.trans hb1.le⟩
  have hp0_eq : p 0 = hitProb (infoPropMatrix 4 infoPropCounterexampleParams) {0} :=
    (hseq.apply_eq_hitProb hC.subset_rowStochastic 0).trans
      (by rw [hT0, infoPropCounterexampleInit_def])
  obtain ⟨hp0_0, hp0_last, hp0_4, hp0_1, hp0_mid⟩ := hitProb_infoPropMatrix_vals hN hq0_01
  rw [← hp0_eq] at hp0_0 hp0_last hp0_4 hp0_1 hp0_mid
  have hp0_v1 : p 0 1 = 1 / 4 := hp0_1.trans (by simp [infoPropCounterexampleParams_def])
  have hp0_v2 : p 0 2 = 1 / 2 := by
    have h := hp0_mid 2 (by decide) (by decide)
    change p 0 2 = infoPropCounterexampleParams 2 * p 0 1 +
      (1 - infoPropCounterexampleParams 2) * (1 / 2) at h
    rw [h, infoPropCounterexampleParams_def]; norm_num
  obtain ⟨q₁, hq₁_mem, hT1_eq⟩ := mem_infoPropCredal_iff.mp (hseq.mem_credal 1)
  have hq₁_1 : q₁ 1 = 9 / 10 := eq_b_of_opt_one hN hb0 hb1 hp0_0 hp0_last
    (by rw [hT1_eq]; exact congrFun (hseq_iff.2.2.2.2.1 0) 1)
  have hq₁_2 : q₁ 2 = 0 := eq_zero_of_opt_mid hb0 hb1 hp0_4 (i := 2) (by decide) (by decide)
    (by change p 0 1 < 1 / 2; linarith) (by rw [hT1_eq]; exact congrFun (hseq_iff.2.2.2.2.1 0) 2)
  have hq₁_3 : q₁ 3 = 9 / 10 := by
    have heq := eq_prev_of_tie_mid hb0 hb1 hp0_4 (q := infoPropCounterexampleParams) (q' := q₁)
      (i := 3) (by decide) (by decide) (by change p 0 2 = 1 / 2; exact hp0_v2)
      (fun hcur ↦ by
        rw [hT1_eq, ← infoPropCounterexampleInit_def, ← hT0]
        exact hseq_iff.2.2.2.2.2 0 3 (by rwa [hT0, infoPropCounterexampleInit_def]))
    exact heq.trans (by simp [infoPropCounterexampleParams_def])
  have hq₁_01 : ∀ i : Fin 6, 1 ≤ i.1 → i.1 < 4 → q₁ i ∈ Set.Icc 0 1 :=
    fun i h1 h4 ↦ ⟨(hq₁_mem i h1 h4).1, (hq₁_mem i h1 h4).2.trans hb1.le⟩
  have hp1_eq : p 1 = hitProb (infoPropMatrix 4 q₁) {0} :=
    (hseq.apply_eq_hitProb hC.subset_rowStochastic 1).trans (by rw [hT1_eq])
  obtain ⟨hp1_0, hp1_last, hp1_4, hp1_1, hp1_mid⟩ := hitProb_infoPropMatrix_vals hN hq₁_01
  rw [← hp1_eq] at hp1_0 hp1_last hp1_4 hp1_1 hp1_mid
  have hp1_v1 : p 1 1 = 9 / 10 := hp1_1.trans hq₁_1
  have hp1_v2 : p 1 2 = 1 / 2 := by
    have h := hp1_mid 2 (by decide) (by decide)
    change p 1 2 = q₁ 2 * p 1 1 + (1 - q₁ 2) * (1 / 2) at h
    rw [h, hq₁_2]; norm_num
  obtain ⟨q₂, -, hT2_eq⟩ := mem_infoPropCredal_iff.mp (hseq.mem_credal 2)
  have hq₂_1 : q₂ 1 = 9 / 10 := eq_b_of_opt_one hN hb0 hb1 hp1_0 hp1_last
    (by rw [hT2_eq]; exact congrFun (hseq_iff.2.2.2.2.1 1) 1)
  have hq₂_2 : q₂ 2 = 9 / 10 := eq_b_of_opt_mid hb0 hb1 hp1_4 (i := 2) (by decide) (by decide)
    (by change 1 / 2 < p 1 1; linarith) (by rw [hT2_eq]; exact congrFun (hseq_iff.2.2.2.2.1 1) 2)
  have hq₂_3 : q₂ 3 = 9 / 10 := (eq_prev_of_tie_mid hb0 hb1 hp1_4 (q := q₁) (q' := q₂)
    (i := 3) (by decide) (by decide) (by change p 1 2 = 1 / 2; exact hp1_v2)
    (fun hcur ↦ by rw [hT2_eq, hT1_eq]; exact hseq_iff.2.2.2.2.2 1 3 (by rwa [← hT1_eq]))).trans
    hq₁_3
  have hq₂_all : ∀ i : Fin 6, 1 ≤ i.1 → i.1 < 4 → q₂ i = 9 / 10 := by
    intro i hi1 hi4; fin_cases i <;> simp at hi1 hi4; exacts [hq₂_1, hq₂_2, hq₂_3]
  have hp2_hit : p 2 = hitProb (infoPropMatrix 4 q₂) {0} :=
    (hseq.apply_eq_hitProb hC.subset_rowStochastic 2).trans (by rw [hT2_eq])
  have hp2_upper : p 2 = upperHitProb (infoPropCredal 4 (9 / 10)) {0} :=
    hp2_hit.trans (hitProb_all_b_eq_upperHitProb hN hb_half hb1 hq₂_all)
  obtain ⟨hpref2, -⟩ := hitProb_prefix_b_formula hN hb0 hb1 (k := 3) (by decide) (by decide)
    (fun i hi1 hi3 ↦ hq₂_all i hi1 (by omega)) (fun _ hi3 hi4 ↦ by omega)
  have hp2_2 : p 2 2 = (9 / 10 : ℝ) ^ 2 + (1 - 9 / 10) / 2 := by
    have h := hpref2 2 (by decide) (by decide); rw [← hp2_hit] at h
    change p 2 2 = 1 / 2 + (9 / 10) ^ 1 * (9 / 10 - 1 / 2) at h; linarith
  exact ⟨hp2_upper, hp2_2, by rw [hp2_2]; norm_num⟩

/-! ### 4. Repaired exact `N`-iteration backward information propagation -/

/-- Exact `N`-iteration backward information propagation on `infoPropCredal N b` (`2 ≤ N`,
`1 / 2 < b < 1`): if `q₀` has `q₀ i ∈ [0, b]` (`1 ≤ i.1 < N`), `q₀ 1 ∈ (0, 1 / 2)`, and no zero
entry preceding a nonzero entry on `{2, ..., N - 1}`, then along every `IsUpperAlgoSeq` starting
at `T 0 = infoPropMatrix N q₀`, information propagates backward one state per step, `(p n)`
increases strictly for `n < N - 1`, and `p k = upperHitProb` iff `k ≥ N - 1`. -/
theorem infoProp_backward_propagation_of_zero_suffix {N : ℕ} (hN : 2 ≤ N) {b : ℝ}
    (hb_half : 1 / 2 < b) (hb1 : b < 1) {q₀ : Fin (N + 2) → ℝ}
    (hq₀_mem : ∀ i : Fin (N + 2), 1 ≤ i.1 → i.1 < N → q₀ i ∈ Set.Icc 0 b)
    (hq₀_1 : q₀ 1 ∈ Set.Ioo 0 (1 / 2))
    (hq₀_zero : ∀ i j : Fin (N + 2), 2 ≤ i.1 → i.1 < j.1 → j.1 < N → q₀ i = 0 → q₀ j = 0) :
    infoPropMatrix N q₀ ∈ infoPropCredal N b ∧
    nonReachSet (infoPropMatrix N q₀) {0} = nonUpperReach (infoPropCredal N b) {0} ∧
    (∃ (T : ℕ → Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ) (p : ℕ → Fin (N + 2) → ℝ),
      T 0 = infoPropMatrix N q₀ ∧ IsUpperAlgoSeq (infoPropCredal N b) {0} T p) ∧
    ∀ (T : ℕ → Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ) (p : ℕ → Fin (N + 2) → ℝ),
      IsUpperAlgoSeq (infoPropCredal N b) {0} T p →
      T 0 = infoPropMatrix N q₀ →
      (∀ k : ℕ, 1 ≤ k → k ≤ N - 1 →
        (∀ i : Fin (N + 2), 1 ≤ i.1 → i.1 ≤ k →
          p k i = 1 / 2 + b ^ (i.1 - 1) * (b - 1 / 2)) ∧
        (∀ i : Fin (N + 2), k < i.1 → i.1 < N → p k i = 1 / 2)) ∧
      (∀ n < N - 1, p n < p (n + 1)) ∧
      (∀ n < N - 1, p n ≠ upperHitProb (infoPropCredal N b) {0}) ∧
      ∀ k ≥ N - 1, p k = upperHitProb (infoPropCredal N b) {0} := by
  have hb0 : 0 < b := by linarith
  have hC := isCredalMarkovSet_infoPropCredal N hb0.le hb1.le
  have hT₀_mem : infoPropMatrix N q₀ ∈ infoPropCredal N b := ⟨q₀, hq₀_mem, rfl⟩
  have hnr₀ : nonReachSet (infoPropMatrix N q₀) {0} = nonUpperReach (infoPropCredal N b) {0} := by
    rw [nonReachSet_infoPropMatrix_eq_last hN hb1 hq₀_mem hq₀_1.1,
      nonUpperReach_infoPropCredal hN hb0 hb1]
  refine ⟨hT₀_mem, hnr₀, hC.exists_isUpperAlgoSeq hT₀_mem hnr₀, fun T p hseq hT0 ↦ ?_⟩
  have hseq_iff := isUpperAlgoSeq_iff.mp hseq
  have hq₀_01 : ∀ i : Fin (N + 2), 1 ≤ i.1 → i.1 < N → q₀ i ∈ Set.Icc 0 1 :=
    fun i h1 h2 ↦ ⟨(hq₀_mem i h1 h2).1, (hq₀_mem i h1 h2).2.trans hb1.le⟩
  have hp0_hit : p 0 = hitProb (infoPropMatrix N q₀) {0} :=
    (hseq.apply_eq_hitProb hC.subset_rowStochastic 0).trans (by rw [hT0])
  obtain ⟨hp0_0, hp0_last, hp0_N, hp0_1, hp0_mid⟩ := hitProb_infoPropMatrix_vals hN hq₀_01
  rw [← hp0_hit] at hp0_0 hp0_last hp0_N hp0_1 hp0_mid
  have hp0_le_half : ∀ (d : ℕ) (_ : d + 1 < N),
      p 0 ⟨d + 1, by omega⟩ ≤ 1 / 2 ∧
      (p 0 ⟨d + 1, by omega⟩ = 1 / 2 → ∀ j : Fin (N + 2), d + 1 < j.1 → j.1 < N → q₀ j = 0) := by
    intro d hdN; induction d with
    | zero =>
      rw [show (⟨1, by omega⟩ : Fin (N + 2)) = 1 from Fin.ext (val_one_fin N).symm, hp0_1]
      exact ⟨hq₀_1.2.le, fun heq ↦ absurd heq hq₀_1.2.ne⟩
    | succ r ih =>
      obtain ⟨ih_le, ih_eq⟩ := ih (by omega)
      have hrec := hp0_mid ⟨r + 2, by omega⟩ (by simp) (by simp; omega)
      have hidx : (⟨(⟨r + 2, by omega⟩ : Fin (N + 2)).1 - 1, by omega⟩ : Fin (N + 2)) =
          ⟨r + 1, by omega⟩ := Fin.ext (by simp)
      rw [hidx] at hrec
      have hqr0 : 0 ≤ q₀ ⟨r + 2, by omega⟩ := (hq₀_mem ⟨r + 2, by omega⟩ (by simp) hdN).1
      refine ⟨by nlinarith, fun heq j hj hjN ↦ ?_⟩
      have hprod : q₀ ⟨r + 2, by omega⟩ * (p 0 ⟨r + 1, by omega⟩ - 1 / 2) = 0 := by linarith
      rcases mul_eq_zero.mp hprod with hq_z | hp_eq
      · exact hq₀_zero ⟨r + 2, by omega⟩ j (by simp) hj hjN hq_z
      · exact ih_eq (by linarith) j (by omega) hjN
  have hTk_shape : ∀ k : ℕ, 1 ≤ k → k < N →
      ∃ qk : Fin (N + 2) → ℝ, T k = infoPropMatrix N qk ∧
        (∀ i : Fin (N + 2), 1 ≤ i.1 → i.1 ≤ k → qk i = b) ∧
        (∀ i : Fin (N + 2), k < i.1 → i.1 < N → qk i = 0) := by
    intro k hk1 hkN; induction k with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · obtain ⟨q₁, _, hT1_eq⟩ := mem_infoPropCredal_iff.mp (hseq.mem_credal 1)
        refine ⟨q₁, hT1_eq.symm, fun i hi1 hi_le1 ↦ ?_, fun i hi_gt1 hiN ↦ ?_⟩
        · rw [show i = 1 from Fin.ext ((show i.1 = 1 by omega).trans (val_one_fin N).symm)]
          exact eq_b_of_opt_one hN hb0 hb1 hp0_0 hp0_last
            (by rw [hT1_eq]; exact congrFun (hseq_iff.2.2.2.2.1 0) 1)
        · have hi2 : 2 ≤ i.1 := by omega
          obtain ⟨hprev_le, hprev_eq⟩ := hp0_le_half (i.1 - 2) (by omega)
          have heq_idx : (⟨i.1 - 2 + 1, by omega⟩ : Fin (N + 2)) = ⟨i.1 - 1, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [heq_idx] at hprev_le hprev_eq
          rcases lt_or_eq_of_le hprev_le with hlt | heq_half
          · exact eq_zero_of_opt_mid hb0 hb1 hp0_N hi2 hiN hlt
              (by rw [hT1_eq]; exact congrFun (hseq_iff.2.2.2.2.1 0) i)
          · exact (eq_prev_of_tie_mid hb0 hb1 hp0_N (q := q₀) (q' := q₁) hi2 hiN heq_half
              fun hcur ↦ by rw [hT1_eq, ← hT0]; exact hseq_iff.2.2.2.2.2 0 i (by rwa [hT0])).trans
              (hprev_eq heq_half i (by omega) hiN)
      · obtain ⟨qm, hTm, hqm_b, hqm_0⟩ := ih hm_pos (by omega)
        have hqm_01 : ∀ i : Fin (N + 2), 1 ≤ i.1 → i.1 < N → qm i ∈ Set.Icc 0 1 :=
          fun i h1 h2 ↦ by
            by_cases him : i.1 ≤ m
            · rw [hqm_b i h1 him]; exact ⟨hb0.le, hb1.le⟩
            · rw [hqm_0 i (by omega) h2]; exact ⟨le_rfl, zero_le_one⟩
        have hpm_hit : p m = hitProb (infoPropMatrix N qm) {0} :=
          (hseq.apply_eq_hitProb hC.subset_rowStochastic m).trans (by rw [hTm])
        obtain ⟨hpm_0, hpm_last, hpm_N, -, -⟩ := hitProb_infoPropMatrix_vals hN hqm_01
        obtain ⟨hpm_pref, hpm_suff⟩ := hitProb_prefix_b_formula hN hb0 hb1 hm_pos (by omega)
          hqm_b hqm_0
        rw [← hpm_hit] at hpm_0 hpm_last hpm_N hpm_pref hpm_suff
        obtain ⟨qsucc, -, hTsucc_eq⟩ := mem_infoPropCredal_iff.mp (hseq.mem_credal (m + 1))
        refine ⟨qsucc, hTsucc_eq.symm, fun i hi1 hi_le ↦ ?_, fun i hi_gt hiN ↦ ?_⟩
        · by_cases hi_eq1 : i.1 = 1
          · rw [show i = 1 from Fin.ext (hi_eq1.trans (val_one_fin N).symm)]
            exact eq_b_of_opt_one hN hb0 hb1 hpm_0 hpm_last
              (by rw [hTsucc_eq]; exact congrFun (hseq_iff.2.2.2.2.1 m) 1)
          · have hi2 : 2 ≤ i.1 := by omega
            have hprev_gt : 1 / 2 < p m ⟨i.1 - 1, by omega⟩ := by
              rw [hpm_pref ⟨i.1 - 1, by omega⟩ (by simp; omega) (by simp; omega)]
              nlinarith [pow_pos hb0 (i.1 - 1 - 1)]
            exact eq_b_of_opt_mid hb0 hb1 hpm_N hi2 (by omega) hprev_gt
              (by rw [hTsucc_eq]; exact congrFun (hseq_iff.2.2.2.2.1 m) i)
        · have hi2 : 2 ≤ i.1 := by omega
          have hprev_half := hpm_suff ⟨i.1 - 1, by omega⟩ (by simp; omega) (by simp; omega)
          refine (eq_prev_of_tie_mid hb0 hb1 hpm_N (q := qm) (q' := qsucc) hi2 hiN hprev_half
            fun _ ↦ ?_).trans (hqm_0 i (by omega) hiN)
          rw [hTsucc_eq, ← hTm]; exact hseq_iff.2.2.2.2.2 m i (by rwa [hTm])
  have hp_formula : ∀ k : ℕ, 1 ≤ k → k ≤ N - 1 →
      (∀ i : Fin (N + 2), 1 ≤ i.1 → i.1 ≤ k → p k i = 1 / 2 + b ^ (i.1 - 1) * (b - 1 / 2)) ∧
      (∀ i : Fin (N + 2), k < i.1 → i.1 < N → p k i = 1 / 2) := by
    intro k hk1 hkN
    have hk_lt : k < N := by omega
    obtain ⟨qk, hTk, hqk_b, hqk_0⟩ := hTk_shape k hk1 hk_lt
    rw [(hseq.apply_eq_hitProb hC.subset_rowStochastic k).trans (by rw [hTk])]
    exact hitProb_prefix_b_formula hN hb0 hb1 hk1 hk_lt hqk_b hqk_0
  have hmono : Monotone p := hseq.monotone hC.subset_rowStochastic
  have hp_strict : ∀ n < N - 1, p n < p (n + 1) := by
    intro n hn; refine lt_of_le_of_ne (hmono (Nat.le_succ n)) fun heq ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have h1v := val_one_fin N
      have hp1_1 := (hp_formula 1 le_rfl (by omega)).1 1 (by rw [h1v]) (by rw [h1v])
      rw [h1v] at hp1_1
      have heq1 := congrFun heq 1; rw [hp0_1] at heq1; norm_num at hp1_1; linarith [hq₀_1.2]
    · let idx : Fin (N + 2) := ⟨n + 1, by omega⟩
      have hpn := (hp_formula n hn_pos (by omega)).2 idx (by simp [idx]) (by simp [idx]; omega)
      have hps := (hp_formula (n + 1) (by omega) (by omega)).1 idx (by simp [idx]) (by simp [idx])
      have heqi := congrFun heq idx
      simp only [idx, Nat.add_sub_cancel] at hps
      rw [hpn, hps] at heqi; nlinarith [pow_pos hb0 n]
  have hp_stab : ∀ k ≥ N - 1, p k = upperHitProb (infoPropCredal N b) {0} := by
    obtain ⟨qlast, hTlast, hqlast_b, -⟩ := hTk_shape (N - 1) (by omega) (by omega)
    have hplast_eq : p (N - 1) = upperHitProb (infoPropCredal N b) {0} := by
      rw [hseq.apply_eq_hitProb hC.subset_rowStochastic (N - 1), hTlast]
      exact hitProb_all_b_eq_upperHitProb hN hb_half hb1 fun i hi1 hiN ↦ hqlast_b i hi1 (by omega)
    exact fun k hk ↦ le_antisymm
      (hseq.apply_eq_hitProb hC.subset_rowStochastic k ▸
        hitProb_le_upperHitProb (hseq.mem_credal k) {0})
      (hplast_eq ▸ hmono hk)
  refine ⟨hp_formula, hp_strict, fun n hn heq ↦ ?_, hp_stab⟩
  exact (lt_of_lt_of_le (hp_strict n hn) (hmono (by omega))).ne
    (heq.trans (hp_stab (N - 1) le_rfl).symm)

/-- Repaired exact `N`-iteration backward propagation under `q₀ i ∈ (0, b]` (`2 ≤ i.1 < N`) and
`(1 / 2) ^ (1 / N) < b < 1` (including every relative-interior starting matrix with
`q₀ 1 < 1 / 2`). -/
theorem infoProp_backward_propagation {N : ℕ} (hN : 2 ≤ N) {b : ℝ}
    (hb_root : (1 / 2 : ℝ) ^ (1 / (N : ℝ)) < b) (hb1 : b < 1) {q₀ : Fin (N + 2) → ℝ}
    (hq₀_1 : q₀ 1 ∈ Set.Ioo 0 (1 / 2))
    (hq₀_pos : ∀ i : Fin (N + 2), 2 ≤ i.1 → i.1 < N → q₀ i ∈ Set.Ioc 0 b) :
    infoPropMatrix N q₀ ∈ infoPropCredal N b ∧
    nonReachSet (infoPropMatrix N q₀) {0} = nonUpperReach (infoPropCredal N b) {0} ∧
    ∀ (T : ℕ → Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ) (p : ℕ → Fin (N + 2) → ℝ),
      IsUpperAlgoSeq (infoPropCredal N b) {0} T p →
      T 0 = infoPropMatrix N q₀ →
      (∀ k : ℕ, 1 ≤ k → k ≤ N - 1 →
        (∀ i : Fin (N + 2), 1 ≤ i.1 → i.1 ≤ k →
          p k i = 1 / 2 + b ^ (i.1 - 1) * (b - 1 / 2)) ∧
        (∀ i : Fin (N + 2), k < i.1 → i.1 < N → p k i = 1 / 2)) ∧
      (∀ n < N - 1, p n < p (n + 1)) ∧
      (∀ n < N - 1, p n ≠ upperHitProb (infoPropCredal N b) {0}) ∧
      ∀ k ≥ N - 1, p k = upperHitProb (infoPropCredal N b) {0} := by
  have hN_gt1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hhalf_lt_root : (1 / 2 : ℝ) < (1 / 2 : ℝ) ^ (1 / (N : ℝ)) := by
    simpa using Real.rpow_lt_rpow_of_exponent_gt (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      ((div_lt_one (by linarith)).mpr hN_gt1)
  have hb_half : 1 / 2 < b := hhalf_lt_root.trans hb_root
  have hq₀_mem : ∀ i : Fin (N + 2), 1 ≤ i.1 → i.1 < N → q₀ i ∈ Set.Icc 0 b := fun i hi1 hiN ↦ by
    by_cases hi_eq1 : i.1 = 1
    · rw [show i = 1 from Fin.ext (hi_eq1.trans (val_one_fin N).symm)]
      exact ⟨hq₀_1.1.le, hq₀_1.2.le.trans hb_half.le⟩
    · exact ⟨(hq₀_pos i (by omega) hiN).1.le, (hq₀_pos i (by omega) hiN).2⟩
  have hres := infoProp_backward_propagation_of_zero_suffix hN hb_half hb1 hq₀_mem hq₀_1
    fun i _ hi2 hij hjN hzero ↦ absurd hzero (hq₀_pos i hi2 (hij.trans hjN)).1.ne'
  exact ⟨hres.1, hres.2.1, hres.2.2.2⟩

/-- Repaired exact `N`-iteration backward propagation when `q₀ 1 ∈ (0, 1 / 2)` and `q₀ i = 0` for
all `2 ≤ i.1 < N` under `1 / 2 < b ^ N`, `0 ≤ b`, and `b < 1`. -/
theorem infoProp_backward_propagation_of_eq_zero {N : ℕ} (hN : 2 ≤ N) {b : ℝ}
    (hb0 : 0 ≤ b) (hb_pow : (1 / 2 : ℝ) < b ^ N) (hb1 : b < 1) {q₀ : Fin (N + 2) → ℝ}
    (hq₀_1 : q₀ 1 ∈ Set.Ioo 0 (1 / 2))
    (hq₀_zero : ∀ i : Fin (N + 2), 2 ≤ i.1 → i.1 < N → q₀ i = 0) :
    infoPropMatrix N q₀ ∈ infoPropCredal N b ∧
    nonReachSet (infoPropMatrix N q₀) {0} = nonUpperReach (infoPropCredal N b) {0} ∧
    ∀ (T : ℕ → Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ) (p : ℕ → Fin (N + 2) → ℝ),
      IsUpperAlgoSeq (infoPropCredal N b) {0} T p →
      T 0 = infoPropMatrix N q₀ →
      (∀ k : ℕ, 1 ≤ k → k ≤ N - 1 →
        (∀ i : Fin (N + 2), 1 ≤ i.1 → i.1 ≤ k →
          p k i = 1 / 2 + b ^ (i.1 - 1) * (b - 1 / 2)) ∧
        (∀ i : Fin (N + 2), k < i.1 → i.1 < N → p k i = 1 / 2)) ∧
      (∀ n < N - 1, p n < p (n + 1)) ∧
      (∀ n < N - 1, p n ≠ upperHitProb (infoPropCredal N b) {0}) ∧
      ∀ k ≥ N - 1, p k = upperHitProb (infoPropCredal N b) {0} := by
  have hb_half : 1 / 2 < b := hb_pow.trans_le <| calc
    b ^ N = b ^ (N - 1) * b := by rw [← pow_succ, show N - 1 + 1 = N by omega]
    _ ≤ 1 * b := mul_le_mul_of_nonneg_right (pow_le_one₀ hb0 hb1.le) hb0
    _ = b := one_mul b
  have hq₀_mem : ∀ i : Fin (N + 2), 1 ≤ i.1 → i.1 < N → q₀ i ∈ Set.Icc 0 b := fun i hi1 hiN ↦ by
    by_cases hi_eq1 : i.1 = 1
    · rw [show i = 1 from Fin.ext (hi_eq1.trans (val_one_fin N).symm)]
      exact ⟨hq₀_1.1.le, hq₀_1.2.le.trans hb_half.le⟩
    · rw [hq₀_zero i (by omega) hiN]; exact ⟨le_rfl, hb0⟩
  have hres := infoProp_backward_propagation_of_zero_suffix hN hb_half hb1 hq₀_mem hq₀_1
    fun _ j _ _ hjN _ ↦ hq₀_zero j (by omega) hjN
  exact ⟨hres.1, hres.2.1, hres.2.2.2⟩

end InfoPropagation

end Papers.arxiv_2512_16696
