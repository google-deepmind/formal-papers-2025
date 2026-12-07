module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loic Foissy, Xiao-Song Peng, Yunzhou Xie,
   Yi Zhang, "Moerdijk Hopf algebras of decorated rooted forests: an operated algebra approach",
   arXiv:2508.18658 (v1), https://arxiv.org/abs/2508.18658. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_18658.DualProductExamples

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# `(2, 2)`-Shuffle Matrices and Dual Product Examples

This module formalizes in Lean with standard axioms the complete `(2, 2)`-shuffle matrix sets
across all six shuffles (`1 + 1 + 4 + 1 + 5 + 6 = 18` matrices) for `F = leafΩForest α * leafXForest
x` and `G = graftForest β (leafΩForest γ)` (`examproduct3`), the corrected `18`-term dual product
expansion of `F ⋆ G`, and formal refutations of the compiled `(2, 2)` source discrepancies.

## Main declarations

- `Papers.«arxiv-2508.18658».example_forestMatrix_leafΩ_mul_leafX_relAt`: proof that
  `relAt M(leafΩForest α * leafXForest x) 0 1 = .rightR ≠ .ancH`.
- `Papers.«arxiv-2508.18658».example_shuffleMatrices_two_two_1234`,
  `example_shuffleMatrices_two_two_1324`, `example_shuffleMatrices_two_two_1423`,
  `example_shuffleMatrices_two_two_2314`, `example_shuffleMatrices_two_two_2413`,
  `example_shuffleMatrices_two_two_3412`: exact shuffle-matrix characterizations across all six
  elements of `shuffles 2 2` (including `.card = 5 ∧ .card ≠ 4` for `perm2413`).
- `Papers.«arxiv-2508.18658».example_dualMul_leafΩ_mul_leafX_graft_leafΩ`: corrected `18`-term
  dual product expansion of `(leafΩForest α * leafXForest x) ⋆ graftForest β (leafΩForest γ)`.
- `Papers.«arxiv-2508.18658».example_dualMul_two_two_erratum_ne`: proof over every nontrivial
  commutative ring that the printed `17`-term expansion differs from `dualMul`.

## Source correspondence

- `MHopfalgebra-26Aug26.tex` (`arXiv:2508.18658v1`):
  - Section 2.5, Example 2.21 (lines 1530–1666):
    `example_forestMatrix_leafΩ_mul_leafX_relAt` and `example_shuffleMatrices_two_two_*`.
  - Section 2.5, Example 2.23 (lines 1726–1740): `example_dualMul_leafΩ_mul_leafX_graft_leafΩ` and
    `example_dualMul_two_two_erratum_ne`.

## Formalization notes

All compiled source discrepancies below refer to `MHopfalgebra-26Aug26.tex` (`arXiv:2508.18658v1`):

1. Example 2.21 (lines 1534–1537): prints row `1` of
   $M(\bullet_\alpha \bullet_x)$ as `(\alpha, =, h)` instead of `(\alpha, =, r)`.
2. Example 2.21 (lines 1593–1621): $\mathcal{FM}_{(2413)}(A, B)$ omits the
   fifth matrix (representing $B_\beta^+(\bullet_\alpha B_\gamma^+(\bullet_x))$) and mislabels the
   second and third trees at lines 1618–1619.
3. Example 2.21 (line 1622): prints `\mathcal{FM}_{()}(A, B)` as an
   empty-subscript typo for $\sigma = (3412)$.
4. Example 2.23 (lines 1726–1740): prints a `17`-term sum (also omitting `+` between lines
   1728–1729), missing $B_\beta^+(\bullet_\alpha \bullet_\gamma) \bullet_x$ from the true
   `18`-term expansion.
-/

public section

namespace Papers.arxiv_2508_18658

/-! ### 1. Matrix Check for `leafΩForest α * leafXForest x` and `(2, 2)`-Shuffle Sets -/

section TwoTwoShuffleMatrices

/-- The `(0, 1)` relation entry of `toForestMatrixN (leafΩForest α * leafXForest x)` is `.rightR`
rather than `.ancH`, refuting an `(\alpha, =, h)` first row. -/
theorem example_forestMatrix_leafΩ_mul_leafX_relAt {X Ω : Type*} (α : Ω) (x : X) :
    let F : DecoratedForest X Ω := leafΩForest α * leafXForest x
    let A : ForestRepMatrixN X Ω 2 := (toForestMatrixN F).castWeight (by simp [F])
    decorAt A 0 = .inr α ∧ decorAt A 1 = .inl x ∧
      relAt A 0 1 = .rightR ∧ relAt A 0 1 ≠ .ancH := by
  intro F A
  refine ⟨rfl, rfl, rfl, ?_⟩
  rw [show relAt A 0 1 = .rightR from rfl]
  decide

private def relTuple4Local {X Ω : Type*} (C : ForestRepMatrixN X Ω (2 + 2)) :
    ForestRelSym × ForestRelSym × ForestRelSym × ForestRelSym × ForestRelSym × ForestRelSym :=
  (relAt C 0 1, relAt C 0 2, relAt C 0 3, relAt C 1 2, relAt C 1 3, relAt C 2 3)

private lemma ext_relTuple4Local {X Ω : Type*} {C₁ C₂ : ForestRepMatrixN X Ω (2 + 2)}
    (hd : ∀ i : Fin (2 + 2), decorAt C₁ i = decorAt C₂ i)
    (hr : relTuple4Local C₁ = relTuple4Local C₂) : C₁ = C₂ := by
  refine ForestRepMatrixN.ext_decorAt_relAt hd fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (relAt_diag C₁ _).trans (relAt_diag C₂ _).symm
    | exact (relAt_of_gt C₁ (by decide)).trans (relAt_of_gt C₂ (by decide)).symm
    | exact congrArg Prod.fst hr
    | exact congrArg (fun p ↦ p.2.1) hr
    | exact congrArg (fun p ↦ p.2.2.1) hr
    | exact congrArg (fun p ↦ p.2.2.2.1) hr
    | exact congrArg (fun p ↦ p.2.2.2.2.1) hr
    | exact congrArg (fun p ↦ p.2.2.2.2.2) hr

/-- Exact `1`-matrix characterization of `shuffleMatrices perm1234 A B` for
`F = leafΩForest α * leafXForest x` and `G = graftForest β (leafΩForest γ)`. -/
theorem example_shuffleMatrices_two_two_1234 {X Ω : Type*} (α β γ : Ω) (x : X) :
    let A : ForestRepMatrixN X Ω 2 :=
      (toForestMatrixN (leafΩForest α * leafXForest x)).castWeight (by simp)
    let B : ForestRepMatrixN X Ω 2 :=
      (toForestMatrixN (graftForest β (leafΩForest γ))).castWeight (by simp)
    let H₁ := leafΩForest α * leafXForest x * graftForest β (leafΩForest γ)
    (shuffleMatrices perm1234 A B : Set (ForestRepMatrixN X Ω (2 + 2))) =
      {(toForestMatrixN H₁).castWeight (by simp [H₁])} := by
  intro A B H₁
  ext C
  simp only [Finset.mem_coe, mem_shuffleMatrices_two_two_iff isShuffle_perm1234,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hd0, hd1, hd2, hd3, h01, h23⟩
    have hd0' : decorAt C 0 = .inr α := hd0
    have hd1' : decorAt C 1 = .inl x := hd1
    have hd2' : decorAt C 2 = .inr β := hd2
    have hd3' : decorAt C 3 = .inr γ := hd3
    have h01' : relAt C 0 1 = .rightR := h01
    have h23' : relAt C 2 3 = .ancH := h23
    have h02 : relAt C 0 2 = .rightR :=
      relAt_rightR_right C (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 2) h01'
    have h03 : relAt C 0 3 = .rightR :=
      relAt_rightR_right C (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 3) h01'
    have h12 : relAt C 1 2 = .rightR :=
      relAt_leafX_rightR C hd1' (by decide : (1 : Fin 4) < 2)
    have h13 : relAt C 1 3 = .rightR :=
      relAt_leafX_rightR C hd1' (by decide : (1 : Fin 4) < 3)
    refine ext_relTuple4Local
      (fun i ↦ by fin_cases i <;> first | exact hd0' | exact hd1' | exact hd2' | exact hd3') ?_
    simp only [relTuple4Local, h01', h02, h03, h12, h13, h23']; rfl
  · rintro rfl; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact `1`-matrix characterization of `shuffleMatrices perm1324 A B` for
`F = leafΩForest α * leafXForest x` and `G = graftForest β (leafΩForest γ)`. -/
theorem example_shuffleMatrices_two_two_1324 {X Ω : Type*} (α β γ : Ω) (x : X) :
    let A : ForestRepMatrixN X Ω 2 :=
      (toForestMatrixN (leafΩForest α * leafXForest x)).castWeight (by simp)
    let B : ForestRepMatrixN X Ω 2 :=
      (toForestMatrixN (graftForest β (leafΩForest γ))).castWeight (by simp)
    let H₁ := leafΩForest α * graftForest β (leafXForest x * leafΩForest γ)
    (shuffleMatrices perm1324 A B : Set (ForestRepMatrixN X Ω (2 + 2))) =
      {(toForestMatrixN H₁).castWeight (by simp [H₁])} := by
  intro A B H₁
  ext C
  simp only [Finset.mem_coe, mem_shuffleMatrices_two_two_iff isShuffle_perm1324,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hd0, hd1, hd2, hd3, h02, h13⟩
    have hd0' : decorAt C 0 = .inr α := hd0
    have hd1' : decorAt C 2 = .inl x := hd1
    have hd2' : decorAt C 1 = .inr β := hd2
    have hd3' : decorAt C 3 = .inr γ := hd3
    have h02' : relAt C 0 2 = .rightR := h02
    have h13' : relAt C 1 3 = .ancH := h13
    have h23 : relAt C 2 3 = .rightR :=
      relAt_leafX_rightR C hd1' (by decide : (2 : Fin 4) < 3)
    have h01 : relAt C 0 1 = .rightR := by
      rcases relAt_of_lt C (by decide : (0 : Fin 4) < 1) with h | h
      · exfalso
        have h03 := relAt_ancH_trans C (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 3)
          h h13'
        have hbad := relAt_rightR_right C (by decide : (0 : Fin 4) < 2)
          (by decide : (2 : Fin 4) < 3) h02'
        rw [h03] at hbad; cases hbad
      · exact h
    have h03 : relAt C 0 3 = .rightR :=
      relAt_rightR_right C (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 3) h01
    have h12 : relAt C 1 2 = .ancH := by
      rcases relAt_of_lt C (by decide : (1 : Fin 4) < 2) with h | h
      · exact h
      · exfalso
        have hbad := relAt_rightR_right C (by decide : (1 : Fin 4) < 2)
          (by decide : (2 : Fin 4) < 3) h
        rw [h13'] at hbad; cases hbad
    refine ext_relTuple4Local
      (fun i ↦ by fin_cases i <;> first | exact hd0' | exact hd2' | exact hd1' | exact hd3') ?_
    simp only [relTuple4Local, h01, h02', h03, h12, h13', h23]; rfl
  · rintro rfl; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact `4`-matrix characterization of `shuffleMatrices perm1423 A B` for
`F = leafΩForest α * leafXForest x` and `G = graftForest β (leafΩForest γ)`. -/
theorem example_shuffleMatrices_two_two_1423 {X Ω : Type*} (α β γ : Ω) (x : X) :
    let A : ForestRepMatrixN X Ω 2 :=
      (toForestMatrixN (leafΩForest α * leafXForest x)).castWeight (by simp)
    let B : ForestRepMatrixN X Ω 2 :=
      (toForestMatrixN (graftForest β (leafΩForest γ))).castWeight (by simp)
    let H₁ := graftForest α (graftForest β (leafΩForest γ)) * leafXForest x
    let H₂ : DecoratedForest X Ω :=
      leafΩForest α * graftForest β (leafΩForest γ) * leafXForest x
    let H₃ : DecoratedForest X Ω :=
      leafΩForest α * graftForest β (leafΩForest γ * leafXForest x)
    let H₄ : DecoratedForest X Ω :=
      leafΩForest α * graftForest β (graftForest γ (leafXForest x))
    (shuffleMatrices perm1423 A B : Set (ForestRepMatrixN X Ω (2 + 2))) =
      {(toForestMatrixN H₁).castWeight (by simp [H₁]),
        (toForestMatrixN H₂).castWeight (by simp [H₂]),
        (toForestMatrixN H₃).castWeight (by simp [H₃]),
        (toForestMatrixN H₄).castWeight (by simp [H₄])} := by
  intro A B H₁ H₂ H₃ H₄
  ext C
  simp only [Finset.mem_coe, mem_shuffleMatrices_two_two_iff isShuffle_perm1423,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hd0, hd1, hd2, hd3, h03, h12⟩
    have hd0' : decorAt C 0 = .inr α := hd0
    have hd1' : decorAt C 3 = .inl x := hd1
    have hd2' : decorAt C 1 = .inr β := hd2
    have hd3' : decorAt C 2 = .inr γ := hd3
    have h03' : relAt C 0 3 = .rightR := h03
    have h12' : relAt C 1 2 = .ancH := h12
    rcases relAt_of_lt C (by decide : (0 : Fin 4) < 1) with h01 | h01
    · have h02 : relAt C 0 2 = .ancH :=
        relAt_ancH_trans C (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 2) h01 h12'
      have h13 : relAt C 1 3 = .rightR := by
        rcases relAt_of_lt C (by decide : (1 : Fin 4) < 3) with h | h
        · exfalso
          have hbad := relAt_ancH_trans C (by decide : (0 : Fin 4) < 1)
            (by decide : (1 : Fin 4) < 3) h01 h
          rw [h03'] at hbad; cases hbad
        · exact h
      have h23 : relAt C 2 3 = .rightR := by
        rcases relAt_of_lt C (by decide : (2 : Fin 4) < 3) with h | h
        · exfalso
          have hbad := relAt_ancH_trans C (by decide : (1 : Fin 4) < 2)
            (by decide : (2 : Fin 4) < 3) h12' h
          rw [h13] at hbad; cases hbad
        · exact h
      left
      refine ext_relTuple4Local
        (fun i ↦ by fin_cases i <;> first | exact hd0' | exact hd2' | exact hd3' | exact hd1') ?_
      simp only [relTuple4Local, h01, h02, h03', h12', h13, h23]; rfl
    · have h02 : relAt C 0 2 = .rightR :=
        relAt_rightR_right C (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 2) h01
      rcases relAt_of_lt C (by decide : (1 : Fin 4) < 3) with h13 | h13
      · rcases relAt_of_lt C (by decide : (2 : Fin 4) < 3) with h23 | h23
        · right; right; right
          refine ext_relTuple4Local
            (fun i ↦ by fin_cases i <;> first | exact hd0' | exact hd2' | exact hd3' | exact hd1')
            ?_
          simp only [relTuple4Local, h01, h02, h03', h12', h13, h23]; rfl
        · right; right; left
          refine ext_relTuple4Local
            (fun i ↦ by fin_cases i <;> first | exact hd0' | exact hd2' | exact hd3' | exact hd1')
            ?_
          simp only [relTuple4Local, h01, h02, h03', h12', h13, h23]; rfl
      · have h23 : relAt C 2 3 = .rightR := by
          rcases relAt_of_lt C (by decide : (2 : Fin 4) < 3) with h | h
          · exfalso
            have hbad := relAt_ancH_trans C (by decide : (1 : Fin 4) < 2)
              (by decide : (2 : Fin 4) < 3) h12' h
            rw [h13] at hbad; cases hbad
          · exact h
        right; left
        refine ext_relTuple4Local
          (fun i ↦ by fin_cases i <;> first | exact hd0' | exact hd2' | exact hd3' | exact hd1') ?_
        simp only [relTuple4Local, h01, h02, h03', h12', h13, h23]; rfl
  · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact `1`-matrix characterization of `shuffleMatrices perm2314 A B` for
`F = leafΩForest α * leafXForest x` and `G = graftForest β (leafΩForest γ)`. -/
theorem example_shuffleMatrices_two_two_2314 {X Ω : Type*} (α β γ : Ω) (x : X) :
    let A : ForestRepMatrixN X Ω 2 :=
      (toForestMatrixN (leafΩForest α * leafXForest x)).castWeight (by simp)
    let B : ForestRepMatrixN X Ω 2 :=
      (toForestMatrixN (graftForest β (leafΩForest γ))).castWeight (by simp)
    let H₁ := graftForest β (leafΩForest α * leafXForest x * leafΩForest γ)
    (shuffleMatrices perm2314 A B : Set (ForestRepMatrixN X Ω (2 + 2))) =
      {(toForestMatrixN H₁).castWeight (by simp [H₁])} := by
  intro A B H₁
  ext C
  simp only [Finset.mem_coe, mem_shuffleMatrices_two_two_iff isShuffle_perm2314,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hd0, hd1, hd2, hd3, h12, h03⟩
    have hd0' : decorAt C 1 = .inr α := hd0
    have hd1' : decorAt C 2 = .inl x := hd1
    have hd2' : decorAt C 0 = .inr β := hd2
    have hd3' : decorAt C 3 = .inr γ := hd3
    have h12' : relAt C 1 2 = .rightR := h12
    have h03' : relAt C 0 3 = .ancH := h03
    have h23 : relAt C 2 3 = .rightR :=
      relAt_leafX_rightR C hd1' (by decide : (2 : Fin 4) < 3)
    have h13 : relAt C 1 3 = .rightR :=
      relAt_rightR_right C (by decide : (1 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3) h12'
    have h01 : relAt C 0 1 = .ancH := by
      rcases relAt_of_lt C (by decide : (0 : Fin 4) < 1) with h | h
      · exact h
      · exfalso
        have hbad := relAt_rightR_right C (by decide : (0 : Fin 4) < 1)
          (by decide : (1 : Fin 4) < 3) h
        rw [h03'] at hbad; cases hbad
    have h02 : relAt C 0 2 = .ancH := by
      rcases relAt_of_lt C (by decide : (0 : Fin 4) < 2) with h | h
      · exact h
      · exfalso
        have hbad := relAt_rightR_right C (by decide : (0 : Fin 4) < 2)
          (by decide : (2 : Fin 4) < 3) h
        rw [h03'] at hbad; cases hbad
    refine ext_relTuple4Local
      (fun i ↦ by fin_cases i <;> first | exact hd2' | exact hd0' | exact hd1' | exact hd3') ?_
    simp only [relTuple4Local, h01, h02, h03', h12', h13, h23]; rfl
  · rintro rfl; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact `5`-matrix characterization of `shuffleMatrices perm2413 A B` for
`F = leafΩForest α * leafXForest x` and `G = graftForest β (leafΩForest γ)`, establishing
cardinality `5 ≠ 4`. -/
theorem example_shuffleMatrices_two_two_2413 {X Ω : Type*} (α β γ : Ω) (x : X) :
    let A : ForestRepMatrixN X Ω 2 :=
      (toForestMatrixN (leafΩForest α * leafXForest x)).castWeight (by simp)
    let B : ForestRepMatrixN X Ω 2 :=
      (toForestMatrixN (graftForest β (leafΩForest γ))).castWeight (by simp)
    let H₁ := graftForest β (graftForest α (leafΩForest γ)) * leafXForest x
    let H₂ : DecoratedForest X Ω :=
      graftForest β (graftForest α (leafΩForest γ) * leafXForest x)
    let H₃ : DecoratedForest X Ω :=
      graftForest β (leafΩForest α * leafΩForest γ) * leafXForest x
    let H₄ : DecoratedForest X Ω :=
      graftForest β (leafΩForest α * leafΩForest γ * leafXForest x)
    let H₅ : DecoratedForest X Ω :=
      graftForest β (leafΩForest α * graftForest γ (leafXForest x))
    (shuffleMatrices perm2413 A B : Set (ForestRepMatrixN X Ω (2 + 2))) =
      {(toForestMatrixN H₁).castWeight (by simp [H₁]),
        (toForestMatrixN H₂).castWeight (by simp [H₂]),
        (toForestMatrixN H₃).castWeight (by simp [H₃]),
        (toForestMatrixN H₄).castWeight (by simp [H₄]),
        (toForestMatrixN H₅).castWeight (by simp [H₅])} ∧
    (shuffleMatrices perm2413 A B).card = 5 ∧ (shuffleMatrices perm2413 A B).card ≠ 4 := by
  intro A B H₁ H₂ H₃ H₄ H₅
  have hset :
      (shuffleMatrices perm2413 A B : Set (ForestRepMatrixN X Ω (2 + 2))) =
        {(toForestMatrixN H₁).castWeight (by simp [H₁]),
          (toForestMatrixN H₂).castWeight (by simp [H₂]),
          (toForestMatrixN H₃).castWeight (by simp [H₃]),
          (toForestMatrixN H₄).castWeight (by simp [H₄]),
          (toForestMatrixN H₅).castWeight (by simp [H₅])} := by
    ext C
    simp only [Finset.mem_coe, mem_shuffleMatrices_two_two_iff isShuffle_perm2413,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hd0, hd1, hd2, hd3, h13, h02⟩
      have hd0' : decorAt C 1 = .inr α := hd0
      have hd1' : decorAt C 3 = .inl x := hd1
      have hd2' : decorAt C 0 = .inr β := hd2
      have hd3' : decorAt C 2 = .inr γ := hd3
      have h13' : relAt C 1 3 = .rightR := h13
      have h02' : relAt C 0 2 = .ancH := h02
      have h01 : relAt C 0 1 = .ancH := by
        rcases relAt_of_lt C (by decide : (0 : Fin 4) < 1) with h | h
        · exact h
        · exfalso
          have hbad := relAt_rightR_right C (by decide : (0 : Fin 4) < 1)
            (by decide : (1 : Fin 4) < 2) h
          rw [h02'] at hbad; cases hbad
      rcases relAt_of_lt C (by decide : (1 : Fin 4) < 2) with h12 | h12
      · have h23 : relAt C 2 3 = .rightR := by
          rcases relAt_of_lt C (by decide : (2 : Fin 4) < 3) with h | h
          · exfalso
            have hbad := relAt_ancH_trans C (by decide : (1 : Fin 4) < 2)
              (by decide : (2 : Fin 4) < 3) h12 h
            rw [h13'] at hbad; cases hbad
          · exact h
        rcases relAt_of_lt C (by decide : (0 : Fin 4) < 3) with h03 | h03
        · right; left
          refine ext_relTuple4Local
            (fun i ↦ by fin_cases i <;> first | exact hd2' | exact hd0' | exact hd3' | exact hd1')
            ?_
          simp only [relTuple4Local, h01, h02', h03, h12, h13', h23]; rfl
        · left
          refine ext_relTuple4Local
            (fun i ↦ by fin_cases i <;> first | exact hd2' | exact hd0' | exact hd3' | exact hd1')
            ?_
          simp only [relTuple4Local, h01, h02', h03, h12, h13', h23]; rfl
      · rcases relAt_of_lt C (by decide : (2 : Fin 4) < 3) with h23 | h23
        · have h03 : relAt C 0 3 = .ancH :=
            relAt_ancH_trans C (by decide : (0 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3) h02' h23
          right; right; right; right
          refine ext_relTuple4Local
            (fun i ↦ by fin_cases i <;> first | exact hd2' | exact hd0' | exact hd3' | exact hd1')
            ?_
          simp only [relTuple4Local, h01, h02', h03, h12, h13', h23]; rfl
        · rcases relAt_of_lt C (by decide : (0 : Fin 4) < 3) with h03 | h03
          · right; right; right; left
            refine ext_relTuple4Local
              (fun i ↦ by
                fin_cases i <;> first | exact hd2' | exact hd0' | exact hd3' | exact hd1') ?_
            simp only [relTuple4Local, h01, h02', h03, h12, h13', h23]; rfl
          · right; right; left
            refine ext_relTuple4Local
              (fun i ↦ by
                fin_cases i <;> first | exact hd2' | exact hd0' | exact hd3' | exact hd1') ?_
            simp only [relTuple4Local, h01, h02', h03, h12, h13', h23]; rfl
    · rintro (rfl | rfl | rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hcard : (shuffleMatrices perm2413 A B).card = 5 := by
    classical
    let C₁ : ForestRepMatrixN X Ω (2 + 2) := (toForestMatrixN H₁).castWeight (by simp [H₁])
    let C₂ : ForestRepMatrixN X Ω (2 + 2) := (toForestMatrixN H₂).castWeight (by simp [H₂])
    let C₃ : ForestRepMatrixN X Ω (2 + 2) := (toForestMatrixN H₃).castWeight (by simp [H₃])
    let C₄ : ForestRepMatrixN X Ω (2 + 2) := (toForestMatrixN H₄).castWeight (by simp [H₄])
    let C₅ : ForestRepMatrixN X Ω (2 + 2) := (toForestMatrixN H₅).castWeight (by simp [H₅])
    have hs' : shuffleMatrices perm2413 A B = {C₁, C₂, C₃, C₄, C₅} := by
      ext C
      simpa only [Finset.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff,
        Finset.mem_insert, Finset.mem_singleton] using Set.ext_iff.mp hset C
    have hn1 : C₁ ∉ ({C₂, C₃, C₄, C₅} : Finset (ForestRepMatrixN X Ω (2 + 2))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h | h)
      · exact absurd h (ne_of_relAt_ne 0 3 .rightR .ancH rfl rfl (by decide))
      · exact absurd h (ne_of_relAt_ne 1 2 .ancH .rightR rfl rfl (by decide))
      · exact absurd h (ne_of_relAt_ne 1 2 .ancH .rightR rfl rfl (by decide))
      · exact absurd h (ne_of_relAt_ne 1 2 .ancH .rightR rfl rfl (by decide))
    have hn2 : C₂ ∉ ({C₃, C₄, C₅} : Finset (ForestRepMatrixN X Ω (2 + 2))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h)
      · exact absurd h (ne_of_relAt_ne 0 3 .ancH .rightR rfl rfl (by decide))
      · exact absurd h (ne_of_relAt_ne 1 2 .ancH .rightR rfl rfl (by decide))
      · exact absurd h (ne_of_relAt_ne 1 2 .ancH .rightR rfl rfl (by decide))
    have hn3 : C₃ ∉ ({C₄, C₅} : Finset (ForestRepMatrixN X Ω (2 + 2))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h)
      · exact absurd h (ne_of_relAt_ne 0 3 .rightR .ancH rfl rfl (by decide))
      · exact absurd h (ne_of_relAt_ne 0 3 .rightR .ancH rfl rfl (by decide))
    have hn4 : C₄ ≠ C₅ := ne_of_relAt_ne 2 3 .rightR .ancH rfl rfl (by decide)
    rw [hs', Finset.card_insert_of_notMem hn1, Finset.card_insert_of_notMem hn2,
      Finset.card_insert_of_notMem hn3, Finset.card_insert_of_notMem (by simp [hn4]),
      Finset.card_singleton]
  exact ⟨hset, hcard, by omega⟩

/-- Exact `6`-matrix characterization of `shuffleMatrices perm3412 A B` for
`F = leafΩForest α * leafXForest x` and `G = graftForest β (leafΩForest γ)`. -/
theorem example_shuffleMatrices_two_two_3412 {X Ω : Type*} (α β γ : Ω) (x : X) :
    let A : ForestRepMatrixN X Ω 2 :=
      (toForestMatrixN (leafΩForest α * leafXForest x)).castWeight (by simp)
    let B : ForestRepMatrixN X Ω 2 :=
      (toForestMatrixN (graftForest β (leafΩForest γ))).castWeight (by simp)
    let H₁ := graftForest β (graftForest γ (leafΩForest α * leafXForest x))
    let H₂ : DecoratedForest X Ω :=
      graftForest β (leafΩForest γ * leafΩForest α * leafXForest x)
    let H₃ : DecoratedForest X Ω :=
      graftForest β (leafΩForest γ * leafΩForest α) * leafXForest x
    let H₄ : DecoratedForest X Ω :=
      graftForest β (leafΩForest γ) * leafΩForest α * leafXForest x
    let H₅ : DecoratedForest X Ω :=
      graftForest β (graftForest γ (leafΩForest α) * leafXForest x)
    let H₆ : DecoratedForest X Ω :=
      graftForest β (graftForest γ (leafΩForest α)) * leafXForest x
    (shuffleMatrices perm3412 A B : Set (ForestRepMatrixN X Ω (2 + 2))) =
      {(toForestMatrixN H₁).castWeight (by simp [H₁]),
        (toForestMatrixN H₂).castWeight (by simp [H₂]),
        (toForestMatrixN H₃).castWeight (by simp [H₃]),
        (toForestMatrixN H₄).castWeight (by simp [H₄]),
        (toForestMatrixN H₅).castWeight (by simp [H₅]),
        (toForestMatrixN H₆).castWeight (by simp [H₆])} := by
  intro A B H₁ H₂ H₃ H₄ H₅ H₆
  ext C
  simp only [Finset.mem_coe, mem_shuffleMatrices_two_two_iff isShuffle_perm3412,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hd0, hd1, hd2, hd3, h23, h01⟩
    have hd0' : decorAt C 2 = .inr α := hd0
    have hd1' : decorAt C 3 = .inl x := hd1
    have hd2' : decorAt C 0 = .inr β := hd2
    have hd3' : decorAt C 1 = .inr γ := hd3
    have h23' : relAt C 2 3 = .rightR := h23
    have h01' : relAt C 0 1 = .ancH := h01
    rcases relAt_of_lt C (by decide : (0 : Fin 4) < 2) with h02 | h02
    · rcases relAt_of_lt C (by decide : (1 : Fin 4) < 2) with h12 | h12
      · rcases relAt_of_lt C (by decide : (1 : Fin 4) < 3) with h13 | h13
        · have h03 : relAt C 0 3 = .ancH :=
            relAt_ancH_trans C (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 3) h01' h13
          left
          refine ext_relTuple4Local
            (fun i ↦ by fin_cases i <;> first | exact hd2' | exact hd3' | exact hd0' | exact hd1')
            ?_
          simp only [relTuple4Local, h01', h02, h03, h12, h13, h23']; rfl
        · rcases relAt_of_lt C (by decide : (0 : Fin 4) < 3) with h03 | h03
          · right; right; right; right; left
            refine ext_relTuple4Local
              (fun i ↦ by
                fin_cases i <;> first | exact hd2' | exact hd3' | exact hd0' | exact hd1') ?_
            simp only [relTuple4Local, h01', h02, h03, h12, h13, h23']; rfl
          · right; right; right; right; right
            refine ext_relTuple4Local
              (fun i ↦ by
                fin_cases i <;> first | exact hd2' | exact hd3' | exact hd0' | exact hd1') ?_
            simp only [relTuple4Local, h01', h02, h03, h12, h13, h23']; rfl
      · have h13 : relAt C 1 3 = .rightR :=
          relAt_rightR_right C (by decide : (1 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3) h12
        rcases relAt_of_lt C (by decide : (0 : Fin 4) < 3) with h03 | h03
        · right; left
          refine ext_relTuple4Local
            (fun i ↦ by fin_cases i <;> first | exact hd2' | exact hd3' | exact hd0' | exact hd1')
            ?_
          simp only [relTuple4Local, h01', h02, h03, h12, h13, h23']; rfl
        · right; right; left
          refine ext_relTuple4Local
            (fun i ↦ by fin_cases i <;> first | exact hd2' | exact hd3' | exact hd0' | exact hd1')
            ?_
          simp only [relTuple4Local, h01', h02, h03, h12, h13, h23']; rfl
    · have h03 : relAt C 0 3 = .rightR :=
        relAt_rightR_right C (by decide : (0 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3) h02
      have h12 : relAt C 1 2 = .rightR := by
        rcases relAt_of_lt C (by decide : (1 : Fin 4) < 2) with h | h
        · exfalso
          have hbad := relAt_ancH_trans C (by decide : (0 : Fin 4) < 1)
            (by decide : (1 : Fin 4) < 2) h01' h
          rw [h02] at hbad; cases hbad
        · exact h
      have h13 : relAt C 1 3 = .rightR :=
        relAt_rightR_right C (by decide : (1 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3) h12
      right; right; right; left
      refine ext_relTuple4Local
        (fun i ↦ by fin_cases i <;> first | exact hd2' | exact hd3' | exact hd0' | exact hd1') ?_
      simp only [relTuple4Local, h01', h02, h03, h12, h13, h23']; rfl
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end TwoTwoShuffleMatrices

/-! ### 2. `18`-Term Dual Product Expansion and Printed `17`-Term Disproof -/

section TwoTwoDualProduct

private noncomputable def sumShuffle22 {R X Ω : Type*} [CommSemiring R] {k l : ℕ}
    (A : ForestRepMatrixN X Ω k) (B : ForestRepMatrixN X Ω l)
    (σ : Equiv.Perm (Fin (k + l))) : MoerdijkBialg R (0 : R) X Ω :=
  ∑ C ∈ shuffleMatrices σ A B, basisForest R (0 : R) (ofForestMatrixN C)

private lemma sumShuffle22_coe_1 {R X Ω : Type*} [CommSemiring R] {k l : ℕ}
    {A : ForestRepMatrixN X Ω k} {B : ForestRepMatrixN X Ω l} {σ : Equiv.Perm (Fin (k + l))}
    {C₁ : ForestRepMatrixN X Ω (k + l)}
    (hs : (shuffleMatrices σ A B : Set (ForestRepMatrixN X Ω (k + l))) = {C₁}) :
    sumShuffle22 A B σ = basisForest R (0 : R) (ofForestMatrixN C₁) := by
  classical
  have hs' : shuffleMatrices σ A B = {C₁} := by
    ext C; simpa only [Finset.mem_coe, Set.mem_singleton_iff, Finset.mem_singleton] using
      Set.ext_iff.mp hs C
  rw [sumShuffle22, hs', Finset.sum_singleton]

private lemma sumShuffle22_coe_4 {R X Ω : Type*} [CommSemiring R]
    {A B : ForestRepMatrixN X Ω 2} {σ : Equiv.Perm (Fin (2 + 2))}
    {C₁ C₂ C₃ C₄ : ForestRepMatrixN X Ω (2 + 2)}
    (hs : (shuffleMatrices σ A B : Set (ForestRepMatrixN X Ω (2 + 2))) = {C₁, C₂, C₃, C₄})
    (hn1 : C₁ ≠ C₂ ∧ C₁ ≠ C₃ ∧ C₁ ≠ C₄) (hn2 : C₂ ≠ C₃ ∧ C₂ ≠ C₄) (hn3 : C₃ ≠ C₄) :
    sumShuffle22 A B σ =
      basisForest R (0 : R) (ofForestMatrixN C₁) +
      basisForest R (0 : R) (ofForestMatrixN C₂) +
      basisForest R (0 : R) (ofForestMatrixN C₃) +
      basisForest R (0 : R) (ofForestMatrixN C₄) := by
  classical
  have hs' : shuffleMatrices σ A B = {C₁, C₂, C₃, C₄} := by
    ext C
    simpa only [Finset.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff,
      Finset.mem_insert, Finset.mem_singleton] using Set.ext_iff.mp hs C
  rw [sumShuffle22, hs',
    Finset.sum_insert (by simp [hn1.1, hn1.2.1, hn1.2.2]),
    Finset.sum_insert (by simp [hn2.1, hn2.2]),
    Finset.sum_pair hn3]
  simp only [add_assoc]

private lemma sumShuffle22_coe_5 {R X Ω : Type*} [CommSemiring R]
    {A B : ForestRepMatrixN X Ω 2} {σ : Equiv.Perm (Fin (2 + 2))}
    {C₁ C₂ C₃ C₄ C₅ : ForestRepMatrixN X Ω (2 + 2)}
    (hs : (shuffleMatrices σ A B : Set (ForestRepMatrixN X Ω (2 + 2))) =
      {C₁, C₂, C₃, C₄, C₅})
    (hn1 : C₁ ≠ C₂ ∧ C₁ ≠ C₃ ∧ C₁ ≠ C₄ ∧ C₁ ≠ C₅)
    (hn2 : C₂ ≠ C₃ ∧ C₂ ≠ C₄ ∧ C₂ ≠ C₅)
    (hn3 : C₃ ≠ C₄ ∧ C₃ ≠ C₅) (hn4 : C₄ ≠ C₅) :
    sumShuffle22 A B σ =
      basisForest R (0 : R) (ofForestMatrixN C₁) +
      basisForest R (0 : R) (ofForestMatrixN C₂) +
      basisForest R (0 : R) (ofForestMatrixN C₃) +
      basisForest R (0 : R) (ofForestMatrixN C₄) +
      basisForest R (0 : R) (ofForestMatrixN C₅) := by
  classical
  have hs' : shuffleMatrices σ A B = {C₁, C₂, C₃, C₄, C₅} := by
    ext C
    simpa only [Finset.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff,
      Finset.mem_insert, Finset.mem_singleton] using Set.ext_iff.mp hs C
  rw [sumShuffle22, hs',
    Finset.sum_insert (by simp [hn1.1, hn1.2.1, hn1.2.2.1, hn1.2.2.2]),
    Finset.sum_insert (by simp [hn2.1, hn2.2.1, hn2.2.2]),
    Finset.sum_insert (by simp [hn3.1, hn3.2]),
    Finset.sum_pair hn4]
  simp only [add_assoc]

private lemma sumShuffle22_coe_6 {R X Ω : Type*} [CommSemiring R]
    {A B : ForestRepMatrixN X Ω 2} {σ : Equiv.Perm (Fin (2 + 2))}
    {C₁ C₂ C₃ C₄ C₅ C₆ : ForestRepMatrixN X Ω (2 + 2)}
    (hs : (shuffleMatrices σ A B : Set (ForestRepMatrixN X Ω (2 + 2))) =
      {C₁, C₂, C₃, C₄, C₅, C₆})
    (hn1 : C₁ ≠ C₂ ∧ C₁ ≠ C₃ ∧ C₁ ≠ C₄ ∧ C₁ ≠ C₅ ∧ C₁ ≠ C₆)
    (hn2 : C₂ ≠ C₃ ∧ C₂ ≠ C₄ ∧ C₂ ≠ C₅ ∧ C₂ ≠ C₆)
    (hn3 : C₃ ≠ C₄ ∧ C₃ ≠ C₅ ∧ C₃ ≠ C₆)
    (hn4 : C₄ ≠ C₅ ∧ C₄ ≠ C₆) (hn5 : C₅ ≠ C₆) :
    sumShuffle22 A B σ =
      basisForest R (0 : R) (ofForestMatrixN C₁) +
      basisForest R (0 : R) (ofForestMatrixN C₂) +
      basisForest R (0 : R) (ofForestMatrixN C₃) +
      basisForest R (0 : R) (ofForestMatrixN C₄) +
      basisForest R (0 : R) (ofForestMatrixN C₅) +
      basisForest R (0 : R) (ofForestMatrixN C₆) := by
  classical
  have hs' : shuffleMatrices σ A B = {C₁, C₂, C₃, C₄, C₅, C₆} := by
    ext C
    simpa only [Finset.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff,
      Finset.mem_insert, Finset.mem_singleton] using Set.ext_iff.mp hs C
  rw [sumShuffle22, hs',
    Finset.sum_insert (by simp [hn1.1, hn1.2.1, hn1.2.2.1, hn1.2.2.2.1, hn1.2.2.2.2]),
    Finset.sum_insert (by simp [hn2.1, hn2.2.1, hn2.2.2.1, hn2.2.2.2]),
    Finset.sum_insert (by simp [hn3.1, hn3.2.1, hn3.2.2]),
    Finset.sum_insert (by simp [hn4.1, hn4.2]),
    Finset.sum_pair hn5]
  simp only [add_assoc]

private lemma sum_shuffles_two_two_add {M : Type*} [AddCommMonoid M]
    (g : Equiv.Perm (Fin (2 + 2)) → M) :
    ∑ σ ∈ shuffles 2 2, g σ =
      g perm1234 + g perm1324 + g perm1423 + g perm2314 + g perm2413 + g perm3412 := by
  have h1 : perm1234 ∉ ({perm1324, perm1423, perm2314, perm2413, perm3412} :
      Finset (Equiv.Perm (Fin (2 + 2)))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h | h | h) <;>
      first | exact absurd (congrArg (· 0) h) (by decide)
            | exact absurd (congrArg (· 1) h) (by decide)
  have h2 : perm1324 ∉ ({perm1423, perm2314, perm2413, perm3412} :
      Finset (Equiv.Perm (Fin (2 + 2)))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h | h) <;>
      first | exact absurd (congrArg (· 0) h) (by decide)
            | exact absurd (congrArg (· 1) h) (by decide)
  have h3 : perm1423 ∉ ({perm2314, perm2413, perm3412} :
      Finset (Equiv.Perm (Fin (2 + 2)))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h) <;> exact absurd (congrArg (· 0) h) (by decide)
  have h4 : perm2314 ∉ ({perm2413, perm3412} : Finset (Equiv.Perm (Fin (2 + 2)))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h) <;>
      first | exact absurd (congrArg (· 0) h) (by decide)
            | exact absurd (congrArg (· 1) h) (by decide)
  have h5 : perm2413 ≠ perm3412 := fun h ↦ absurd (congrArg (· 0) h) (by decide)
  rw [shuffles_two_two, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
    Finset.sum_insert h4, Finset.sum_pair h5]
  simp only [add_assoc]

private lemma dualMul_basisForest_eq_sum_shuffles_two_two (R : Type*) [CommSemiring R]
    {X Ω : Type*} {F G : DecoratedForest X Ω} (hF : F.weight = 2) (hG : G.weight = 2) :
    dualMul R (basisForest R (0 : R) F) (basisForest R (0 : R) G) =
      sumShuffle22 (R := R) ((toForestMatrixN F).castWeight hF)
          ((toForestMatrixN G).castWeight hG) perm1234 +
      sumShuffle22 (R := R) ((toForestMatrixN F).castWeight hF)
          ((toForestMatrixN G).castWeight hG) perm1324 +
      sumShuffle22 (R := R) ((toForestMatrixN F).castWeight hF)
          ((toForestMatrixN G).castWeight hG) perm1423 +
      sumShuffle22 (R := R) ((toForestMatrixN F).castWeight hF)
          ((toForestMatrixN G).castWeight hG) perm2314 +
      sumShuffle22 (R := R) ((toForestMatrixN F).castWeight hF)
          ((toForestMatrixN G).castWeight hG) perm2413 +
      sumShuffle22 (R := R) ((toForestMatrixN F).castWeight hF)
          ((toForestMatrixN G).castWeight hG) perm3412 := by
  rw [dualMul_basisForest_eq_sum_shuffles, sum_shuffles_castWeight (0 : R) hF hG]
  exact sum_shuffles_two_two_add
    (sumShuffle22 (R := R) ((toForestMatrixN F).castWeight hF) ((toForestMatrixN G).castWeight hG))

/-- Explicit `18`-term dual product expansion of
`(leafΩForest α * leafXForest x) ⋆ graftForest β (leafΩForest γ)`, including
`graftForest β (leafΩForest α * leafΩForest γ) * leafXForest x`. -/
theorem example_dualMul_leafΩ_mul_leafX_graft_leafΩ (R : Type*) [CommSemiring R] {X Ω : Type*}
    (α β γ : Ω) (x : X) :
    dualMul R (basisForest R (0 : R) (leafΩForest α * leafXForest x))
        (basisForest R (0 : R) (graftForest β (leafΩForest γ))) =
      basisForest R (0 : R) (leafΩForest α * leafXForest x * graftForest β (leafΩForest γ)) +
      basisForest R (0 : R) (leafΩForest α * graftForest β (leafXForest x * leafΩForest γ)) +
      basisForest R (0 : R) (graftForest α (graftForest β (leafΩForest γ)) * leafXForest x) +
      basisForest R (0 : R) (leafΩForest α * graftForest β (leafΩForest γ) * leafXForest x) +
      basisForest R (0 : R) (leafΩForest α * graftForest β (leafΩForest γ * leafXForest x)) +
      basisForest R (0 : R) (leafΩForest α * graftForest β (graftForest γ (leafXForest x))) +
      basisForest R (0 : R) (graftForest β (leafΩForest α * leafXForest x * leafΩForest γ)) +
      basisForest R (0 : R) (graftForest β (graftForest α (leafΩForest γ)) * leafXForest x) +
      basisForest R (0 : R) (graftForest β (graftForest α (leafΩForest γ) * leafXForest x)) +
      basisForest R (0 : R) (graftForest β (leafΩForest α * leafΩForest γ) * leafXForest x) +
      basisForest R (0 : R) (graftForest β (leafΩForest α * leafΩForest γ * leafXForest x)) +
      basisForest R (0 : R) (graftForest β (leafΩForest α * graftForest γ (leafXForest x))) +
      basisForest R (0 : R) (graftForest β (graftForest γ (leafΩForest α * leafXForest x))) +
      basisForest R (0 : R) (graftForest β (leafΩForest γ * leafΩForest α * leafXForest x)) +
      basisForest R (0 : R) (graftForest β (leafΩForest γ * leafΩForest α) * leafXForest x) +
      basisForest R (0 : R) (graftForest β (leafΩForest γ) * leafΩForest α * leafXForest x) +
      basisForest R (0 : R) (graftForest β (graftForest γ (leafΩForest α) * leafXForest x)) +
      basisForest R (0 : R) (graftForest β (graftForest γ (leafΩForest α)) * leafXForest x) := by
  have hs1 := example_shuffleMatrices_two_two_1234 (X := X) α β γ x
  have hs2 := example_shuffleMatrices_two_two_1324 (X := X) α β γ x
  have hs3 := example_shuffleMatrices_two_two_1423 (X := X) α β γ x
  have hs4 := example_shuffleMatrices_two_two_2314 (X := X) α β γ x
  have ⟨hs5, _, _⟩ := example_shuffleMatrices_two_two_2413 (X := X) α β γ x
  have hs6 := example_shuffleMatrices_two_two_3412 (X := X) α β γ x
  rw [dualMul_basisForest_eq_sum_shuffles_two_two R
      (show (leafΩForest (X := X) α * leafXForest x).weight = 2 by simp)
      (show (graftForest β (leafΩForest (X := X) γ)).weight = 2 by simp),
    sumShuffle22_coe_1 hs1,
    sumShuffle22_coe_1 hs2,
    sumShuffle22_coe_4 hs3
      ⟨ne_of_relAt_ne 0 1 .ancH .rightR rfl rfl (by decide),
        ne_of_relAt_ne 0 1 .ancH .rightR rfl rfl (by decide),
        ne_of_relAt_ne 0 1 .ancH .rightR rfl rfl (by decide)⟩
      ⟨ne_of_relAt_ne 1 3 .rightR .ancH rfl rfl (by decide),
        ne_of_relAt_ne 1 3 .rightR .ancH rfl rfl (by decide)⟩
      (ne_of_relAt_ne 2 3 .rightR .ancH rfl rfl (by decide)),
    sumShuffle22_coe_1 hs4,
    sumShuffle22_coe_5 hs5
      ⟨ne_of_relAt_ne 0 3 .rightR .ancH rfl rfl (by decide),
        ne_of_relAt_ne 1 2 .ancH .rightR rfl rfl (by decide),
        ne_of_relAt_ne 1 2 .ancH .rightR rfl rfl (by decide),
        ne_of_relAt_ne 1 2 .ancH .rightR rfl rfl (by decide)⟩
      ⟨ne_of_relAt_ne 0 3 .ancH .rightR rfl rfl (by decide),
        ne_of_relAt_ne 1 2 .ancH .rightR rfl rfl (by decide),
        ne_of_relAt_ne 1 2 .ancH .rightR rfl rfl (by decide)⟩
      ⟨ne_of_relAt_ne 0 3 .rightR .ancH rfl rfl (by decide),
        ne_of_relAt_ne 0 3 .rightR .ancH rfl rfl (by decide)⟩
      (ne_of_relAt_ne 2 3 .rightR .ancH rfl rfl (by decide)),
    sumShuffle22_coe_6 hs6
      ⟨ne_of_relAt_ne 1 2 .ancH .rightR rfl rfl (by decide),
        ne_of_relAt_ne 1 2 .ancH .rightR rfl rfl (by decide),
        ne_of_relAt_ne 0 2 .ancH .rightR rfl rfl (by decide),
        ne_of_relAt_ne 1 3 .ancH .rightR rfl rfl (by decide),
        ne_of_relAt_ne 1 3 .ancH .rightR rfl rfl (by decide)⟩
      ⟨ne_of_relAt_ne 0 3 .ancH .rightR rfl rfl (by decide),
        ne_of_relAt_ne 0 2 .ancH .rightR rfl rfl (by decide),
        ne_of_relAt_ne 1 2 .rightR .ancH rfl rfl (by decide),
        ne_of_relAt_ne 1 2 .rightR .ancH rfl rfl (by decide)⟩
      ⟨ne_of_relAt_ne 0 2 .ancH .rightR rfl rfl (by decide),
        ne_of_relAt_ne 1 2 .rightR .ancH rfl rfl (by decide),
        ne_of_relAt_ne 1 2 .rightR .ancH rfl rfl (by decide)⟩
      ⟨ne_of_relAt_ne 0 2 .rightR .ancH rfl rfl (by decide),
        ne_of_relAt_ne 0 2 .rightR .ancH rfl rfl (by decide)⟩
      (ne_of_relAt_ne 0 3 .ancH .rightR rfl rfl (by decide))]
  simp only [ofForestMatrixN_castWeight, ofForestMatrixN_toForestMatrixN]
  abel

/-- Over every nontrivial commutative ring `R`, omitting
`graftForest β (leafΩForest α * leafΩForest γ) * leafXForest x` from the `18`-term dual product
expansion yields a `17`-term sum distinct from `dualMul R`. -/
theorem example_dualMul_two_two_erratum_ne (R : Type*) [CommRing R] [Nontrivial R]
    {X Ω : Type*} (α β γ : Ω) (x : X) :
    basisForest R (0 : R) (leafΩForest α * leafXForest x * graftForest β (leafΩForest γ)) +
      basisForest R (0 : R) (leafΩForest α * graftForest β (leafXForest x * leafΩForest γ)) +
      basisForest R (0 : R) (graftForest α (graftForest β (leafΩForest γ)) * leafXForest x) +
      basisForest R (0 : R) (leafΩForest α * graftForest β (leafΩForest γ) * leafXForest x) +
      basisForest R (0 : R) (leafΩForest α * graftForest β (leafΩForest γ * leafXForest x)) +
      basisForest R (0 : R) (leafΩForest α * graftForest β (graftForest γ (leafXForest x))) +
      basisForest R (0 : R) (graftForest β (leafΩForest α * leafXForest x * leafΩForest γ)) +
      basisForest R (0 : R) (graftForest β (graftForest α (leafΩForest γ)) * leafXForest x) +
      basisForest R (0 : R) (graftForest β (graftForest α (leafΩForest γ) * leafXForest x)) +
      basisForest R (0 : R) (graftForest β (leafΩForest α * leafΩForest γ * leafXForest x)) +
      basisForest R (0 : R) (graftForest β (leafΩForest α * graftForest γ (leafXForest x))) +
      basisForest R (0 : R) (graftForest β (graftForest γ (leafΩForest α * leafXForest x))) +
      basisForest R (0 : R) (graftForest β (leafΩForest γ * leafΩForest α * leafXForest x)) +
      basisForest R (0 : R) (graftForest β (leafΩForest γ * leafΩForest α) * leafXForest x) +
      basisForest R (0 : R) (graftForest β (leafΩForest γ) * leafΩForest α * leafXForest x) +
      basisForest R (0 : R) (graftForest β (graftForest γ (leafΩForest α) * leafXForest x)) +
      basisForest R (0 : R) (graftForest β (graftForest γ (leafΩForest α)) * leafXForest x) ≠
      dualMul R (basisForest R (0 : R) (leafΩForest α * leafXForest x))
        (basisForest R (0 : R) (graftForest β (leafΩForest γ))) := by
  intro h
  have hdiff :
      dualMul R (basisForest R (0 : R) (leafΩForest α * leafXForest x))
          (basisForest R (0 : R) (graftForest β (leafΩForest γ))) -
        (basisForest R (0 : R) (leafΩForest α * leafXForest x * graftForest β (leafΩForest γ)) +
          basisForest R (0 : R) (leafΩForest α * graftForest β (leafXForest x * leafΩForest γ)) +
          basisForest R (0 : R) (graftForest α (graftForest β (leafΩForest γ)) * leafXForest x) +
          basisForest R (0 : R) (leafΩForest α * graftForest β (leafΩForest γ) * leafXForest x) +
          basisForest R (0 : R) (leafΩForest α * graftForest β (leafΩForest γ * leafXForest x)) +
          basisForest R (0 : R) (leafΩForest α * graftForest β (graftForest γ (leafXForest x))) +
          basisForest R (0 : R) (graftForest β (leafΩForest α * leafXForest x * leafΩForest γ)) +
          basisForest R (0 : R) (graftForest β (graftForest α (leafΩForest γ)) * leafXForest x) +
          basisForest R (0 : R) (graftForest β (graftForest α (leafΩForest γ) * leafXForest x)) +
          basisForest R (0 : R) (graftForest β (leafΩForest α * leafΩForest γ * leafXForest x)) +
          basisForest R (0 : R) (graftForest β (leafΩForest α * graftForest γ (leafXForest x))) +
          basisForest R (0 : R) (graftForest β (graftForest γ (leafΩForest α * leafXForest x))) +
          basisForest R (0 : R) (graftForest β (leafΩForest γ * leafΩForest α * leafXForest x)) +
          basisForest R (0 : R) (graftForest β (leafΩForest γ * leafΩForest α) * leafXForest x) +
          basisForest R (0 : R) (graftForest β (leafΩForest γ) * leafΩForest α * leafXForest x) +
          basisForest R (0 : R) (graftForest β (graftForest γ (leafΩForest α) * leafXForest x)) +
          basisForest R (0 : R) (graftForest β (graftForest γ (leafΩForest α)) * leafXForest x)) =
        basisForest R (0 : R) (graftForest β (leafΩForest α * leafΩForest γ) * leafXForest x) := by
    rw [example_dualMul_leafΩ_mul_leafX_graft_leafΩ R α β γ x]
    abel
  rw [← h, sub_self] at hdiff
  have hc := congrArg
    (coeffForest R (0 : R) (graftForest β (leafΩForest α * leafΩForest γ) * leafXForest x))
    hdiff
  simp only [map_zero, coeffForest_basisForest_self] at hc
  exact zero_ne_one hc

end TwoTwoDualProduct

end Papers.arxiv_2508_18658
