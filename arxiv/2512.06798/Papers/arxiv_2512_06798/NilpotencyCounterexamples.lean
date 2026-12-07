module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imed Basdouri, Mariem Jendoubi, Ahmed
   Zahari Abdou Damdji, "Related Hom-rhizaform algebras and Rota-Baxter Operators, Hom-Rhizaform
   Family Algebras", arXiv:2512.06798, https://arxiv.org/abs/2512.06798. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06798.Nilpotency

import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.FinCases

/-!
# Counterexamples for Section 5 Nilpotency Claims

This module provides compiling `ℚ`-algebra counterexamples to the unguarded nilpotency claims in
Section 5 of Basdouri, Jendoubi, and Damdji (`arXiv:2512.06798`), complementing
`Papers.arxiv_2512_06798.Nilpotency`.

## Main declarations

- `nilpotencyRightCounterexample`, `not_diamond_rightSeries_le`, `not_leftSeries_le_rightSeries`:
  4-dimensional untwisted multiplicative Hom-rhizaform `ℚ`-algebra where `A^⟨3⟩ = ⊥` while
  `A^⟨1⟩ ◇ A^⟨2⟩ ≠ ⊥` and `A^{3} ≠ ⊥`.
- `nilpotencyLeftCounterexample`, `not_rightSeries_le_leftSeries`:
  4-dimensional untwisted multiplicative Hom-rhizaform `ℚ`-algebra where `A^{3} = ⊥` while
  `A^⟨3⟩ ≠ ⊥`.
- `rightNilpotentNotLeftCounterexample`, `not_isLeftNilpotent_of_isRightNilpotent`,
  `leftNilpotentNotRightCounterexample`, `not_isRightNilpotent_of_isLeftNilpotent`:
  2-dimensional multiplicative Hom-rhizaform `ℚ`-algebras demonstrating that right nilpotency,
  left nilpotency, and overall nilpotency are not equivalent in general.
- `nilpotencyZeroTwistCounterexample`, `not_isNilpotent_of_succ_prec_nilpotent`:
  2-dimensional multiplicative Hom-rhizaform `ℚ`-algebra with `α = 0` where `(A, ≻, α)` and
  `(A, ≺, α)` are nilpotent of index `3`, yet `A^k = ⊤` for all `k ≥ 1`.
-/

public section

namespace Papers.arxiv_2512_06798

section SeriesInclusionsCounterexamples

/-- 4-dimensional untwisted multiplicative Hom-rhizaform `ℚ`-algebra with
`e₀ ≻ e₀ = e₁`, `e₀ ≺ e₀ = e₂`, `e₀ ≺ e₁ = e₃`, `e₀ ≺ e₂ = -e₃`, and `α = id`.
Its right series vanishes at index `3`, whereas `A^⟨1⟩ ◇ A^⟨2⟩` and `A^{3}` contain `e₃`. -/
def nilpotencyRightCounterexample : HomSplitAlgebra ℚ (Fin 4 → ℚ) where
  twist := LinearMap.id
  prec :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ![0, 0, x 0 * y 0, x 0 * y 1 - x 0 * y 2]
          map_add' := fun y₁ y₂ ↦ by ext i; fin_cases i <;> simp <;> ring
          map_smul' := fun r y ↦ by ext i; fin_cases i <;> simp <;> ring }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp <;> ring }
  succ :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ![0, x 0 * y 0, 0, 0]
          map_add' := fun y₁ y₂ ↦ by ext i; fin_cases i <;> simp [mul_add]
          map_smul' := fun r y ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp [add_mul]
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp [mul_assoc] }

/-- `nilpotencyRightCounterexample` is a genuine multiplicative Hom-rhizaform algebra over `ℚ`. -/
instance instIsHomRhizaform_nilpotencyRightCounterexample :
    nilpotencyRightCounterexample.IsHomRhizaform where
  map_prec _ _ := rfl
  map_succ _ _ := rfl
  total_succ x y z := by ext i; fin_cases i <;> simp [nilpotencyRightCounterexample]
  prec_total x y z := by ext i; fin_cases i <;> simp [nilpotencyRightCounterexample]
  succ_prec x y z := by ext i; fin_cases i <;> simp [nilpotencyRightCounterexample]

private theorem nilpotencyRightCounterexample_rightSeries_three :
    nilpotencyRightCounterexample.rightSeries 3 = ⊥ := by
  have h2 : nilpotencyRightCounterexample.rightSeries 2 ≤
      LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 4 ↦ ℚ) 0) := by
    rw [HomSplitAlgebra.rightSeries_add_two, HomSplitAlgebra.diamond_le]
    constructor <;> intro x _ y _ <;> simp [nilpotencyRightCounterexample]
  rw [eq_bot_iff, HomSplitAlgebra.rightSeries_add_two, HomSplitAlgebra.diamond_le]
  constructor
  · intro x hx y _
    have hx0 : x 0 = 0 := h2 hx
    rw [Submodule.mem_bot]; ext i; fin_cases i <;> simp [nilpotencyRightCounterexample, hx0]
  · intro x hx y _
    have hx0 : x 0 = 0 := h2 hx
    rw [Submodule.mem_bot]; ext i; fin_cases i <;> simp [nilpotencyRightCounterexample, hx0]

private theorem nilpotencyRightCounterexample_e3_mem_leftThree :
    (![0, 0, 0, 1] : Fin 4 → ℚ) ∈
      nilpotencyRightCounterexample.diamond (nilpotencyRightCounterexample.rightSeries 1)
        (nilpotencyRightCounterexample.rightSeries 2) ∧
    (![0, 0, 0, 1] : Fin 4 → ℚ) ∈ nilpotencyRightCounterexample.leftSeries 3 := by
  have he1 : (![0, 1, 0, 0] : Fin 4 → ℚ) ∈ nilpotencyRightCounterexample.rightSeries 2 := by
    have hs : nilpotencyRightCounterexample.succ ![1, 0, 0, 0] ![1, 0, 0, 0] =
        (![0, 1, 0, 0] : Fin 4 → ℚ) := by
      ext i; fin_cases i <;> simp [nilpotencyRightCounterexample]
    rw [← hs]
    exact HomSplitAlgebra.succ_mem_diamond Submodule.mem_top Submodule.mem_top
  have hp : nilpotencyRightCounterexample.prec ![1, 0, 0, 0] ![0, 1, 0, 0] =
      (![0, 0, 0, 1] : Fin 4 → ℚ) := by
    ext i; fin_cases i <;> simp [nilpotencyRightCounterexample]
  have hmem : (![0, 0, 0, 1] : Fin 4 → ℚ) ∈
      nilpotencyRightCounterexample.diamond (nilpotencyRightCounterexample.rightSeries 1)
        (nilpotencyRightCounterexample.rightSeries 2) := by
    rw [← hp]
    exact HomSplitAlgebra.prec_mem_diamond Submodule.mem_top he1
  refine ⟨hmem, ?_⟩
  simpa [HomSplitAlgebra.leftSeries_add_two, HomSplitAlgebra.rightSeries_add_two] using hmem

private theorem fin4_e3_not_mem_bot
    (h : (![0, 0, 0, 1] : Fin 4 → ℚ) ∈ (⊥ : Submodule ℚ (Fin 4 → ℚ))) : False := by
  rw [Submodule.mem_bot] at h
  exact one_ne_zero (congrFun h 3)

/-- Counterexample refuting `A^⟨g⟩ ◇ A^⟨h⟩ ≤ A^⟨g+h⟩`: on `nilpotencyRightCounterexample`,
`A^⟨3⟩ = ⊥` whereas `A^⟨1⟩ ◇ A^⟨2⟩ ≠ ⊥`. -/
theorem not_diamond_rightSeries_le :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : Module ℚ A) (D : HomSplitAlgebra ℚ A),
      D.IsHomRhizaform ∧ D.rightSeries 3 = ⊥ ∧
      D.diamond (D.rightSeries 1) (D.rightSeries 2) ≠ ⊥ ∧
      ¬ (∀ g h : ℕ, 1 ≤ g → 1 ≤ h →
          D.diamond (D.rightSeries g) (D.rightSeries h) ≤ D.rightSeries (g + h)) := by
  refine ⟨Fin 4 → ℚ, inferInstance, inferInstance, nilpotencyRightCounterexample,
    instIsHomRhizaform_nilpotencyRightCounterexample,
    nilpotencyRightCounterexample_rightSeries_three, ?_, ?_⟩
  · intro hbot
    exact fin4_e3_not_mem_bot (hbot ▸ nilpotencyRightCounterexample_e3_mem_leftThree.1)
  · intro hle
    exact fin4_e3_not_mem_bot (nilpotencyRightCounterexample_rightSeries_three ▸
      hle 1 2 le_rfl (by decide) nilpotencyRightCounterexample_e3_mem_leftThree.1)

/-- Counterexample refuting `A^{g} ≤ A^⟨g⟩` and `A^g ≤ A^⟨g⟩`: on
`nilpotencyRightCounterexample`, `A^{3} ≠ ⊥ = A^⟨3⟩`. -/
theorem not_leftSeries_le_rightSeries :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : Module ℚ A) (D : HomSplitAlgebra ℚ A),
      D.IsHomRhizaform ∧ D.rightSeries 3 = ⊥ ∧ D.leftSeries 3 ≠ ⊥ ∧
      ¬ (∀ g : ℕ, 1 ≤ g → D.leftSeries g ≤ D.rightSeries g) ∧
      ¬ (∀ g : ℕ, 1 ≤ g → D.powerSeries g ≤ D.rightSeries g) := by
  refine ⟨Fin 4 → ℚ, inferInstance, inferInstance, nilpotencyRightCounterexample,
    instIsHomRhizaform_nilpotencyRightCounterexample,
    nilpotencyRightCounterexample_rightSeries_three, ?_, ?_, ?_⟩
  · intro hbot
    exact fin4_e3_not_mem_bot (hbot ▸ nilpotencyRightCounterexample_e3_mem_leftThree.2)
  · intro hle
    exact fin4_e3_not_mem_bot (nilpotencyRightCounterexample_rightSeries_three ▸
      hle 3 (by decide) nilpotencyRightCounterexample_e3_mem_leftThree.2)
  · intro hle
    exact fin4_e3_not_mem_bot (nilpotencyRightCounterexample_rightSeries_three ▸
      hle 3 (by decide) (nilpotencyRightCounterexample.leftSeries_le_powerSeries 3 (by decide)
        nilpotencyRightCounterexample_e3_mem_leftThree.2))

/-- Flipped 4-dimensional untwisted multiplicative Hom-rhizaform `ℚ`-algebra with
`e₀ ≻ e₀ = e₁`, `e₀ ≺ e₀ = e₂`, `e₁ ≻ e₀ = e₃`, `e₂ ≻ e₀ = -e₃`, and `α = id`.
Its left series vanishes at index `3`, whereas its right series contains `e₃` at index `3`. -/
def nilpotencyLeftCounterexample : HomSplitAlgebra ℚ (Fin 4 → ℚ) where
  twist := LinearMap.id
  prec :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ![0, 0, x 0 * y 0, 0]
          map_add' := fun y₁ y₂ ↦ by ext i; fin_cases i <;> simp [mul_add]
          map_smul' := fun r y ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp [add_mul]
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp [mul_assoc] }
  succ :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ![0, x 0 * y 0, 0, x 1 * y 0 - x 2 * y 0]
          map_add' := fun y₁ y₂ ↦ by ext i; fin_cases i <;> simp <;> ring
          map_smul' := fun r y ↦ by ext i; fin_cases i <;> simp <;> ring }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp <;> ring }

/-- `nilpotencyLeftCounterexample` is a genuine multiplicative Hom-rhizaform algebra over `ℚ`. -/
instance instIsHomRhizaform_nilpotencyLeftCounterexample :
    nilpotencyLeftCounterexample.IsHomRhizaform where
  map_prec _ _ := rfl
  map_succ _ _ := rfl
  total_succ x y z := by ext i; fin_cases i <;> simp [nilpotencyLeftCounterexample]
  prec_total x y z := by ext i; fin_cases i <;> simp [nilpotencyLeftCounterexample]
  succ_prec x y z := by ext i; fin_cases i <;> simp [nilpotencyLeftCounterexample]

private theorem nilpotencyLeftCounterexample_leftSeries_three :
    nilpotencyLeftCounterexample.leftSeries 3 = ⊥ := by
  have h2 : nilpotencyLeftCounterexample.leftSeries 2 ≤
      LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 4 ↦ ℚ) 0) := by
    rw [HomSplitAlgebra.leftSeries_add_two, HomSplitAlgebra.diamond_le]
    constructor <;> intro x _ y _ <;> simp [nilpotencyLeftCounterexample]
  rw [eq_bot_iff, HomSplitAlgebra.leftSeries_add_two, HomSplitAlgebra.diamond_le]
  constructor <;> intro x _ y hy
  · have hy0 : y 0 = 0 := h2 hy
    rw [Submodule.mem_bot]; ext i; fin_cases i <;> simp [nilpotencyLeftCounterexample, hy0]
  · have hy0 : y 0 = 0 := h2 hy
    rw [Submodule.mem_bot]; ext i; fin_cases i <;> simp [nilpotencyLeftCounterexample, hy0]

private theorem nilpotencyLeftCounterexample_e3_mem_rightThree :
    (![0, 0, 0, 1] : Fin 4 → ℚ) ∈ nilpotencyLeftCounterexample.rightSeries 3 := by
  have he1 : (![0, 1, 0, 0] : Fin 4 → ℚ) ∈ nilpotencyLeftCounterexample.rightSeries 2 := by
    have hs : nilpotencyLeftCounterexample.succ ![1, 0, 0, 0] ![1, 0, 0, 0] = ![0, 1, 0, 0] := by
      ext i; fin_cases i <;> simp [nilpotencyLeftCounterexample]
    rw [← hs]; exact HomSplitAlgebra.succ_mem_diamond Submodule.mem_top Submodule.mem_top
  have hs3 : nilpotencyLeftCounterexample.succ ![0, 1, 0, 0] ![1, 0, 0, 0] = ![0, 0, 0, 1] := by
    ext i; fin_cases i <;> simp [nilpotencyLeftCounterexample]
  rw [← hs3]; exact HomSplitAlgebra.succ_mem_diamond he1 Submodule.mem_top

/-- Counterexample refuting `A^⟨g⟩ ≤ A^{g}` and `A^g ≤ A^{g}`: on
`nilpotencyLeftCounterexample`, `A^⟨3⟩ ≠ ⊥ = A^{3}`. -/
theorem not_rightSeries_le_leftSeries :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : Module ℚ A) (D : HomSplitAlgebra ℚ A),
      D.IsHomRhizaform ∧ D.leftSeries 3 = ⊥ ∧ D.rightSeries 3 ≠ ⊥ ∧
      ¬ (∀ g : ℕ, 1 ≤ g → D.rightSeries g ≤ D.leftSeries g) ∧
      ¬ (∀ g : ℕ, 1 ≤ g → D.powerSeries g ≤ D.leftSeries g) := by
  refine ⟨Fin 4 → ℚ, inferInstance, inferInstance, nilpotencyLeftCounterexample,
    instIsHomRhizaform_nilpotencyLeftCounterexample,
    nilpotencyLeftCounterexample_leftSeries_three, ?_, ?_, ?_⟩
  · intro hbot
    exact fin4_e3_not_mem_bot (hbot ▸ nilpotencyLeftCounterexample_e3_mem_rightThree)
  · intro hle
    exact fin4_e3_not_mem_bot (nilpotencyLeftCounterexample_leftSeries_three ▸
      hle 3 (by decide) nilpotencyLeftCounterexample_e3_mem_rightThree)
  · intro hle
    exact fin4_e3_not_mem_bot (nilpotencyLeftCounterexample_leftSeries_three ▸
      hle 3 (by decide) (nilpotencyLeftCounterexample.rightSeries_le_powerSeries 3 (by decide)
        nilpotencyLeftCounterexample_e3_mem_rightThree))

end SeriesInclusionsCounterexamples

section NilpotencyEquivalenceCounterexamples

/-- 2-dimensional multiplicative Hom-rhizaform `ℚ`-algebra with `α = 0`, `≻ = 0`,
`e₀ ≺ e₀ = e₁`, and `e₀ ≺ e₁ = e₁`. Its right series vanishes at index `3`, whereas `e₁ ∈ A^{k}`
for every `k ≥ 1`, so it is right nilpotent without being left nilpotent or nilpotent. -/
def rightNilpotentNotLeftCounterexample : HomSplitAlgebra ℚ (Fin 2 → ℚ) where
  twist := 0
  prec :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ![0, x 0 * (y 0 + y 1)]
          map_add' := fun y₁ y₂ ↦ by
            ext i; fin_cases i <;> simp [mul_add, add_left_comm, add_assoc]
          map_smul' := fun r y ↦ by
            ext i; fin_cases i <;> simp [mul_add, mul_left_comm] }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp [add_mul]
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by
        ext i; fin_cases i <;> simp [mul_add, mul_assoc] }
  succ := 0

/-- `rightNilpotentNotLeftCounterexample` is a multiplicative Hom-rhizaform algebra over `ℚ`. -/
instance instIsHomRhizaform_rightNilpotentNotLeftCounterexample :
    rightNilpotentNotLeftCounterexample.IsHomRhizaform where
  map_prec _ _ := by ext i; fin_cases i <;> simp [rightNilpotentNotLeftCounterexample]
  map_succ _ _ := rfl
  total_succ _ _ _ := rfl
  prec_total _ _ _ := by ext i; fin_cases i <;> simp [rightNilpotentNotLeftCounterexample]
  succ_prec _ _ _ := by ext i; fin_cases i <;> simp [rightNilpotentNotLeftCounterexample]

private theorem rightNilpotentNotLeftCounterexample_rightSeries_three :
    rightNilpotentNotLeftCounterexample.rightSeries 3 = ⊥ := by
  have h2 : rightNilpotentNotLeftCounterexample.rightSeries 2 ≤
      LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 0) := by
    rw [HomSplitAlgebra.rightSeries_add_two, HomSplitAlgebra.diamond_le]
    constructor <;> intro x _ y _ <;> simp [rightNilpotentNotLeftCounterexample]
  rw [eq_bot_iff, HomSplitAlgebra.rightSeries_add_two, HomSplitAlgebra.diamond_le]
  constructor
  · intro x _ y _
    rw [Submodule.mem_bot]; ext i; fin_cases i <;> simp [rightNilpotentNotLeftCounterexample]
  · intro x hx y _
    have hx0 : x 0 = 0 := h2 hx
    rw [Submodule.mem_bot]; ext i; fin_cases i <;> simp [rightNilpotentNotLeftCounterexample, hx0]

private theorem rightNilpotentNotLeftCounterexample_e1_mem_leftSeries :
    ∀ k : ℕ, 1 ≤ k → (![0, 1] : Fin 2 → ℚ) ∈ rightNilpotentNotLeftCounterexample.leftSeries k
  | 0, hk => absurd hk (by decide)
  | 1, _ => Submodule.mem_top
  | n + 2, _ => by
      have ih := rightNilpotentNotLeftCounterexample_e1_mem_leftSeries (n + 1) (Nat.succ_pos n)
      have hp : rightNilpotentNotLeftCounterexample.prec ![1, 0] ![0, 1] =
          (![0, 1] : Fin 2 → ℚ) := by
        ext i; fin_cases i <;> simp [rightNilpotentNotLeftCounterexample]
      rw [HomSplitAlgebra.leftSeries_add_two, ← hp]
      exact HomSplitAlgebra.prec_mem_diamond Submodule.mem_top ih

/-- Counterexample showing that right nilpotency does not imply left nilpotency or overall
nilpotency in general Hom-rhizaform algebras. -/
theorem not_isLeftNilpotent_of_isRightNilpotent :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : Module ℚ A) (D : HomSplitAlgebra ℚ A),
      D.IsHomRhizaform ∧ D.IsRightNilpotent ∧ ¬ D.IsLeftNilpotent ∧ ¬ D.IsNilpotent := by
  refine ⟨Fin 2 → ℚ, inferInstance, inferInstance, rightNilpotentNotLeftCounterexample,
    instIsHomRhizaform_rightNilpotentNotLeftCounterexample,
    ⟨3, by decide, rightNilpotentNotLeftCounterexample_rightSeries_three⟩, ?_, ?_⟩
  · rintro ⟨p, hp, hbot⟩
    have hmem := rightNilpotentNotLeftCounterexample_e1_mem_leftSeries p hp
    rw [hbot, Submodule.mem_bot] at hmem
    exact one_ne_zero (congrFun hmem 1)
  · intro hnil
    obtain ⟨p, hp, hbot⟩ := hnil.isLeftNilpotent
    have hmem := rightNilpotentNotLeftCounterexample_e1_mem_leftSeries p hp
    rw [hbot, Submodule.mem_bot] at hmem
    exact one_ne_zero (congrFun hmem 1)

/-- Dual 2-dimensional multiplicative Hom-rhizaform `ℚ`-algebra with `α = 0`, `≻ = 0`,
`e₀ ≺ e₀ = e₁`, and `e₁ ≺ e₀ = e₁`. Its left series vanishes at index `3`, whereas `e₁ ∈ A^⟨k⟩`
for every `k ≥ 1`, so it is left nilpotent without being right nilpotent or nilpotent. -/
def leftNilpotentNotRightCounterexample : HomSplitAlgebra ℚ (Fin 2 → ℚ) where
  twist := 0
  prec :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ![0, (x 0 + x 1) * y 0]
          map_add' := fun y₁ y₂ ↦ by ext i; fin_cases i <;> simp [mul_add]
          map_smul' := fun r y ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by
        ext i; fin_cases i <;> simp [add_mul, add_left_comm, add_assoc]
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by
        ext i; fin_cases i <;> simp [add_mul, mul_add, mul_assoc] }
  succ := 0

/-- `leftNilpotentNotRightCounterexample` is a multiplicative Hom-rhizaform algebra over `ℚ`. -/
instance instIsHomRhizaform_leftNilpotentNotRightCounterexample :
    leftNilpotentNotRightCounterexample.IsHomRhizaform where
  map_prec _ _ := by ext i; fin_cases i <;> simp [leftNilpotentNotRightCounterexample]
  map_succ _ _ := rfl
  total_succ _ _ _ := rfl
  prec_total _ _ _ := by ext i; fin_cases i <;> simp [leftNilpotentNotRightCounterexample]
  succ_prec _ _ _ := by ext i; fin_cases i <;> simp [leftNilpotentNotRightCounterexample]

private theorem leftNilpotentNotRightCounterexample_leftSeries_three :
    leftNilpotentNotRightCounterexample.leftSeries 3 = ⊥ := by
  have h2 : leftNilpotentNotRightCounterexample.leftSeries 2 ≤
      LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 0) := by
    rw [HomSplitAlgebra.leftSeries_add_two, HomSplitAlgebra.diamond_le]
    constructor <;> intro x _ y _ <;> simp [leftNilpotentNotRightCounterexample]
  rw [eq_bot_iff, HomSplitAlgebra.leftSeries_add_two, HomSplitAlgebra.diamond_le]
  constructor
  · intro x _ y _
    rw [Submodule.mem_bot]; ext i; fin_cases i <;> simp [leftNilpotentNotRightCounterexample]
  · intro x _ y hy
    have hy0 : y 0 = 0 := h2 hy
    rw [Submodule.mem_bot]; ext i; fin_cases i <;> simp [leftNilpotentNotRightCounterexample, hy0]

private theorem leftNilpotentNotRightCounterexample_e1_mem_rightSeries :
    ∀ k : ℕ, 1 ≤ k → (![0, 1] : Fin 2 → ℚ) ∈ leftNilpotentNotRightCounterexample.rightSeries k
  | 0, hk => absurd hk (by decide)
  | 1, _ => Submodule.mem_top
  | n + 2, _ => by
      have ih := leftNilpotentNotRightCounterexample_e1_mem_rightSeries (n + 1) (Nat.succ_pos n)
      have hp : leftNilpotentNotRightCounterexample.prec ![0, 1] ![1, 0] =
          (![0, 1] : Fin 2 → ℚ) := by
        ext i; fin_cases i <;> simp [leftNilpotentNotRightCounterexample]
      rw [HomSplitAlgebra.rightSeries_add_two, ← hp]
      exact HomSplitAlgebra.prec_mem_diamond ih Submodule.mem_top

/-- Counterexample showing that left nilpotency does not imply right nilpotency or overall
nilpotency in general Hom-rhizaform algebras. -/
theorem not_isRightNilpotent_of_isLeftNilpotent :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : Module ℚ A) (D : HomSplitAlgebra ℚ A),
      D.IsHomRhizaform ∧ D.IsLeftNilpotent ∧ ¬ D.IsRightNilpotent ∧ ¬ D.IsNilpotent := by
  refine ⟨Fin 2 → ℚ, inferInstance, inferInstance, leftNilpotentNotRightCounterexample,
    instIsHomRhizaform_leftNilpotentNotRightCounterexample,
    ⟨3, by decide, leftNilpotentNotRightCounterexample_leftSeries_three⟩, ?_, ?_⟩
  · rintro ⟨k, hk, hbot⟩
    have hmem := leftNilpotentNotRightCounterexample_e1_mem_rightSeries k hk
    rw [hbot, Submodule.mem_bot] at hmem
    exact one_ne_zero (congrFun hmem 1)
  · intro hnil
    obtain ⟨k, hk, hbot⟩ := hnil.isRightNilpotent
    have hmem := leftNilpotentNotRightCounterexample_e1_mem_rightSeries k hk
    rw [hbot, Submodule.mem_bot] at hmem
    exact one_ne_zero (congrFun hmem 1)

/-- 2-dimensional multiplicative Hom-rhizaform `ℚ`-algebra with `α = 0`,
`e₀ ≻ e₀ = e₁`, and `e₁ ≺ e₁ = e₀` (all other products `0`). Both `(A, ≻, α)` and `(A, ≺, α)`
are nilpotent of index `3`, yet `A^k = ⊤` for every `k ≥ 1`. -/
def nilpotencyZeroTwistCounterexample : HomSplitAlgebra ℚ (Fin 2 → ℚ) where
  twist := 0
  prec :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ![x 1 * y 1, 0]
          map_add' := fun y₁ y₂ ↦ by ext i; fin_cases i <;> simp [mul_add]
          map_smul' := fun r y ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp [add_mul]
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp [mul_assoc] }
  succ :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ![0, x 0 * y 0]
          map_add' := fun y₁ y₂ ↦ by ext i; fin_cases i <;> simp [mul_add]
          map_smul' := fun r y ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp [add_mul]
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp [mul_assoc] }

/-- `nilpotencyZeroTwistCounterexample` is a multiplicative Hom-rhizaform algebra over `ℚ`. -/
instance instIsHomRhizaform_nilpotencyZeroTwistCounterexample :
    nilpotencyZeroTwistCounterexample.IsHomRhizaform where
  map_prec _ _ := by ext i; fin_cases i <;> simp [nilpotencyZeroTwistCounterexample]
  map_succ _ _ := by ext i; fin_cases i <;> simp [nilpotencyZeroTwistCounterexample]
  total_succ _ _ _ := by ext i; fin_cases i <;> simp [nilpotencyZeroTwistCounterexample]
  prec_total _ _ _ := by ext i; fin_cases i <;> simp [nilpotencyZeroTwistCounterexample]
  succ_prec _ _ _ := by ext i; fin_cases i <;> simp [nilpotencyZeroTwistCounterexample]

private theorem nilpotencyZeroTwistCounterexample_succ_three :
    nilpotencyZeroTwistCounterexample.succMagma.powerSeries 3 = ⊥ := by
  have h2 : nilpotencyZeroTwistCounterexample.succMagma.powerSeries 2 ≤
      LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 0) := by
    rw [HomMagma.powerSeries_add_two]
    exact iSup_le fun _ ↦ Submodule.map₂_le.2 fun _ _ _ _ ↦ by
      simp [nilpotencyZeroTwistCounterexample]
  rw [eq_bot_iff, HomMagma.powerSeries_add_two]
  refine iSup_le fun i ↦ Submodule.map₂_le.2 fun x hx y hy ↦ ?_
  rw [Submodule.mem_bot]
  fin_cases i
  · have hy0 : y 0 = 0 := h2 hy
    ext k; fin_cases k <;> simp [nilpotencyZeroTwistCounterexample, hy0]
  · have hx0 : x 0 = 0 := h2 hx
    ext k; fin_cases k <;> simp [nilpotencyZeroTwistCounterexample, hx0]

private theorem nilpotencyZeroTwistCounterexample_prec_three :
    nilpotencyZeroTwistCounterexample.precMagma.powerSeries 3 = ⊥ := by
  have h2 : nilpotencyZeroTwistCounterexample.precMagma.powerSeries 2 ≤
      LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 1) := by
    rw [HomMagma.powerSeries_add_two]
    exact iSup_le fun _ ↦ Submodule.map₂_le.2 fun _ _ _ _ ↦ by
      simp [nilpotencyZeroTwistCounterexample]
  rw [eq_bot_iff, HomMagma.powerSeries_add_two]
  refine iSup_le fun i ↦ Submodule.map₂_le.2 fun x hx y hy ↦ ?_
  rw [Submodule.mem_bot]
  fin_cases i
  · have hy1 : y 1 = 0 := h2 hy
    ext k; fin_cases k <;> simp [nilpotencyZeroTwistCounterexample, hy1]
  · have hx1 : x 1 = 0 := h2 hx
    ext k; fin_cases k <;> simp [nilpotencyZeroTwistCounterexample, hx1]

private theorem nilpotencyZeroTwistCounterexample_powerSeries_eq_top :
    ∀ k : ℕ, 1 ≤ k → nilpotencyZeroTwistCounterexample.powerSeries k = ⊤
  | 0, hk => absurd hk (by decide)
  | 1, _ => HomSplitAlgebra.powerSeries_one _
  | n + 2, _ => by
      have ih := nilpotencyZeroTwistCounterexample_powerSeries_eq_top (n + 1) (Nat.succ_pos n)
      have hdiam : nilpotencyZeroTwistCounterexample.diamond ⊤ ⊤ = ⊤ := by
        rw [eq_top_iff]
        intro v _
        have hv : v = v 0 • (![1, 0] : Fin 2 → ℚ) + v 1 • (![0, 1] : Fin 2 → ℚ) := by
          ext i; fin_cases i <;> simp
        have h01 : (![0, 1] : Fin 2 → ℚ) ∈ nilpotencyZeroTwistCounterexample.diamond ⊤ ⊤ := by
          have hs : nilpotencyZeroTwistCounterexample.succ ![1, 0] ![1, 0] = ![0, 1] := by
            ext i; fin_cases i <;> simp [nilpotencyZeroTwistCounterexample]
          rw [← hs]; exact HomSplitAlgebra.succ_mem_diamond Submodule.mem_top Submodule.mem_top
        have h10 : (![1, 0] : Fin 2 → ℚ) ∈ nilpotencyZeroTwistCounterexample.diamond ⊤ ⊤ := by
          have hp : nilpotencyZeroTwistCounterexample.prec ![0, 1] ![0, 1] = ![1, 0] := by
            ext i; fin_cases i <;> simp [nilpotencyZeroTwistCounterexample]
          rw [← hp]; exact HomSplitAlgebra.prec_mem_diamond Submodule.mem_top Submodule.mem_top
        rw [hv]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ h10) (Submodule.smul_mem _ _ h01)
      rw [eq_top_iff, ← hdiam]
      refine le_trans ?_ (nilpotencyZeroTwistCounterexample.diamond_powerSeries_le
        le_rfl (Nat.succ_pos n) |>.trans (by rw [Nat.add_comm 1 (n + 1)]))
      rw [HomSplitAlgebra.powerSeries_one, ih]

/-- Counterexample showing that nilpotency of `(A, ≻, α)` and `(A, ≺, α)` does not imply
nilpotency of `(A, ≻, ≺, α)` when `α` fails to be surjective (`α = 0`). -/
theorem not_isNilpotent_of_succ_prec_nilpotent :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : Module ℚ A) (D : HomSplitAlgebra ℚ A),
      D.IsHomRhizaform ∧ D.succMagma.IsNilpotent ∧ D.precMagma.IsNilpotent ∧
      (∀ k : ℕ, 1 ≤ k → D.powerSeries k = ⊤) ∧ ¬ D.IsNilpotent := by
  refine ⟨Fin 2 → ℚ, inferInstance, inferInstance, nilpotencyZeroTwistCounterexample,
    instIsHomRhizaform_nilpotencyZeroTwistCounterexample,
    ⟨3, by decide, nilpotencyZeroTwistCounterexample_succ_three⟩,
    ⟨3, by decide, nilpotencyZeroTwistCounterexample_prec_three⟩,
    nilpotencyZeroTwistCounterexample_powerSeries_eq_top, ?_⟩
  rintro ⟨s, hs, hbot⟩
  have hmem : (![1, 0] : Fin 2 → ℚ) ∈ (⊥ : Submodule ℚ (Fin 2 → ℚ)) := by
    rw [← hbot, nilpotencyZeroTwistCounterexample_powerSeries_eq_top s hs]
    exact Submodule.mem_top
  rw [Submodule.mem_bot] at hmem
  exact one_ne_zero (congrFun hmem 0)

end NilpotencyEquivalenceCounterexamples

end Papers.arxiv_2512_06798
