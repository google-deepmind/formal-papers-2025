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

public import Papers.arxiv_2512_06798.Basic
public import Mathlib.Algebra.Module.Submodule.Bilinear

import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.FinCases

/-!
# Nilpotent Hom-Rhizaform Algebras

This module formalizes the positive results of Section 5 of Basdouri, Jendoubi, and Damdji
(`arXiv:2512.06798`), developing descending nilpotency series for Hom-magmas and split
Hom-algebras, valid series inclusions, the repaired nilpotency characterization under surjective
twisting maps, and 2-nilpotent Hom-rhizaform algebras. Counterexamples to the unguarded claims of
Section 5 are formalized in `Papers.arxiv_2512_06798.NilpotencyCounterexamples`.

## Main declarations

- `HomMagma.powerSeries`, `HomMagma.powerSeries_antitone`, `HomMagma.IsNilpotent`:
  power series and nilpotency for general Hom-magmas.
- `HomSplitAlgebra.diamond`, `HomSplitAlgebra.rightSeries`, `HomSplitAlgebra.leftSeries`,
  `HomSplitAlgebra.powerSeries`, `HomSplitAlgebra.succMagma`, `HomSplitAlgebra.precMagma`,
  `HomSplitAlgebra.IsRightNilpotent`, `HomSplitAlgebra.IsLeftNilpotent`,
  `HomSplitAlgebra.IsNilpotent`: descending series and nilpotency notions for split Hom-algebras.
- `HomSplitAlgebra.diamond_powerSeries_le`, `HomSplitAlgebra.rightSeries_le_powerSeries`,
  `HomSplitAlgebra.leftSeries_le_powerSeries`, `HomSplitAlgebra.IsNilpotent.isRightNilpotent`,
  `HomSplitAlgebra.IsNilpotent.isLeftNilpotent`: valid inclusions among descending series.
- `HomSplitAlgebra.IsNilpotent.succ_and_prec`, `HomSplitAlgebra.leftPrecPower`,
  `HomSplitAlgebra.powerSeries_eq_bot_of_surjective`,
  `HomSplitAlgebra.isNilpotent_iff_succ_and_prec_of_surjective`:
  nilpotency characterization for surjective twisting maps.
- `HomSplitAlgebra.IsTwoNilpotent`, `HomSplitAlgebra.isTwoNilpotent_of_total_eq_zero`:
  2-nilpotency and its proof when `x ≻ y + x ≺ y = 0`.
-/

public section

namespace Papers.arxiv_2512_06798

universe u v

/-! ### 1. Hom-Magma and Split Hom-Algebra Descending Series -/

section DescendingSeries

variable {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]

namespace HomMagma

/-- The 1-indexed power series `H^n` of a Hom-magma `(A, *, α)`:
`H^0 = H^1 = ⊤` and `H^(n+2) = ⨆ i : Fin (n + 1), H^(i+1) * H^(n+1-i)`. -/
@[expose] def powerSeries (H : HomMagma R A) : ℕ → Submodule R A
  | 0 => ⊤
  | 1 => ⊤
  | n + 2 =>
      ⨆ i : Fin (n + 1),
        Submodule.map₂ H.mul (powerSeries H (i.1 + 1)) (powerSeries H (n + 1 - i.1))

@[simp]
theorem powerSeries_zero (H : HomMagma R A) : H.powerSeries 0 = ⊤ := by rw [powerSeries]

@[simp]
theorem powerSeries_one (H : HomMagma R A) : H.powerSeries 1 = ⊤ := by rw [powerSeries]

theorem powerSeries_add_two (H : HomMagma R A) (n : ℕ) :
    H.powerSeries (n + 2) =
      ⨆ i : Fin (n + 1),
        Submodule.map₂ H.mul (H.powerSeries (i.1 + 1)) (H.powerSeries (n + 1 - i.1)) := by
  rw [powerSeries]

/-- Step inclusion `H^(n+1) ≤ H^n` for the power series of a Hom-magma. -/
theorem powerSeries_succ_le (H : HomMagma R A) :
    ∀ n : ℕ, H.powerSeries (n + 1) ≤ H.powerSeries n
  | 0 => by simp
  | 1 => by simp
  | m + 2 => by
      rw [powerSeries_add_two, powerSeries_add_two]
      refine iSup_le fun ⟨iVal, hi⟩ ↦ ?_
      cases iVal with
      | zero =>
          exact (Submodule.map₂_le_map₂_right (H.powerSeries_succ_le (m + 1))).trans (le_iSup
            (fun j : Fin (m + 1) ↦
              Submodule.map₂ H.mul (H.powerSeries (j.1 + 1)) (H.powerSeries (m + 1 - j.1)))
            ⟨0, Nat.succ_pos m⟩)
      | succ j =>
          rw [show m + 2 - (j + 1) = m + 1 - j by omega]
          exact (Submodule.map₂_le_map₂_left (H.powerSeries_succ_le (j + 1))).trans (le_iSup
            (fun k : Fin (m + 1) ↦
              Submodule.map₂ H.mul (H.powerSeries (k.1 + 1)) (H.powerSeries (m + 1 - k.1)))
            ⟨j, Nat.lt_of_succ_lt_succ hi⟩)

/-- The power series of a Hom-magma is antitone: `m ≤ n → H^n ≤ H^m`. -/
theorem powerSeries_antitone (H : HomMagma R A) : Antitone H.powerSeries :=
  antitone_nat_of_succ_le H.powerSeries_succ_le

/-- Submultiplicativity `H^g * H^h ≤ H^(g + h)` for `1 ≤ g, 1 ≤ h`. -/
theorem map₂_powerSeries_le (H : HomMagma R A) {g h : ℕ} (hg : 1 ≤ g) (hh : 1 ≤ h) :
    Submodule.map₂ H.mul (H.powerSeries g) (H.powerSeries h) ≤ H.powerSeries (g + h) := by
  rw [show g + h = (g + h - 2) + 2 by omega, powerSeries_add_two]
  have hi : g - 1 < (g + h - 2) + 1 := by omega
  refine le_trans ?_ (le_iSup (fun i : Fin ((g + h - 2) + 1) ↦
    Submodule.map₂ H.mul (H.powerSeries (i.1 + 1)) (H.powerSeries ((g + h - 2) + 1 - i.1)))
    ⟨g - 1, hi⟩)
  rw [show (⟨g - 1, hi⟩ : Fin ((g + h - 2) + 1)).1 + 1 = g by dsimp; omega,
    show (g + h - 2) + 1 - (⟨g - 1, hi⟩ : Fin ((g + h - 2) + 1)).1 = h by dsimp; omega]

/-- A Hom-magma `H` is *nilpotent* if `H^k = ⊥` for some `k ≥ 1`. -/
@[expose] def IsNilpotent (H : HomMagma R A) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ H.powerSeries k = ⊥

theorem isNilpotent_def (H : HomMagma R A) :
    H.IsNilpotent = (∃ k : ℕ, 1 ≤ k ∧ H.powerSeries k = ⊥) := rfl

@[simp, grind =]
theorem isNilpotent_iff (H : HomMagma R A) :
    H.IsNilpotent ↔ ∃ k : ℕ, 1 ≤ k ∧ H.powerSeries k = ⊥ := Iff.rfl

end HomMagma

namespace HomSplitAlgebra

/-- The diamond product `M ◇ N = (M ≻ N) + (M ≺ N)` of two submodules of a split Hom-algebra. -/
@[expose] def diamond (D : HomSplitAlgebra R A) (M N : Submodule R A) : Submodule R A :=
  Submodule.map₂ D.succ M N ⊔ Submodule.map₂ D.prec M N

theorem diamond_def (D : HomSplitAlgebra R A) (M N : Submodule R A) :
    D.diamond M N = Submodule.map₂ D.succ M N ⊔ Submodule.map₂ D.prec M N := rfl

theorem succ_mem_diamond {D : HomSplitAlgebra R A} {M N : Submodule R A} {x y : A}
    (hx : x ∈ M) (hy : y ∈ N) : D.succ x y ∈ D.diamond M N :=
  Submodule.mem_sup_left (Submodule.apply_mem_map₂ D.succ hx hy)

theorem prec_mem_diamond {D : HomSplitAlgebra R A} {M N : Submodule R A} {x y : A}
    (hx : x ∈ M) (hy : y ∈ N) : D.prec x y ∈ D.diamond M N :=
  Submodule.mem_sup_right (Submodule.apply_mem_map₂ D.prec hx hy)

theorem diamond_le {D : HomSplitAlgebra R A} {M N P : Submodule R A} :
    D.diamond M N ≤ P ↔
      (∀ x ∈ M, ∀ y ∈ N, D.succ x y ∈ P) ∧ (∀ x ∈ M, ∀ y ∈ N, D.prec x y ∈ P) := by
  simp only [diamond_def, sup_le_iff, Submodule.map₂_le]

@[gcongr, mono]
theorem diamond_mono {D : HomSplitAlgebra R A} {M₁ M₂ N₁ N₂ : Submodule R A}
    (hM : M₁ ≤ M₂) (hN : N₁ ≤ N₂) : D.diamond M₁ N₁ ≤ D.diamond M₂ N₂ :=
  sup_le_sup (Submodule.map₂_le_map₂ hM hN) (Submodule.map₂_le_map₂ hM hN)

@[simp]
theorem diamond_bot_left (D : HomSplitAlgebra R A) (N : Submodule R A) :
    D.diamond ⊥ N = ⊥ := by
  simp [D.diamond_def]

@[simp]
theorem diamond_bot_right (D : HomSplitAlgebra R A) (M : Submodule R A) :
    D.diamond M ⊥ = ⊥ := by
  simp [D.diamond_def]

theorem diamond_sup_left (D : HomSplitAlgebra R A) (M₁ M₂ N : Submodule R A) :
    D.diamond (M₁ ⊔ M₂) N = D.diamond M₁ N ⊔ D.diamond M₂ N := by
  simp only [D.diamond_def, Submodule.map₂_sup_left]
  exact sup_sup_sup_comm _ _ _ _

theorem diamond_sup_right (D : HomSplitAlgebra R A) (M N₁ N₂ : Submodule R A) :
    D.diamond M (N₁ ⊔ N₂) = D.diamond M N₁ ⊔ D.diamond M N₂ := by
  simp only [D.diamond_def, Submodule.map₂_sup_right]
  exact sup_sup_sup_comm _ _ _ _

theorem diamond_iSup_left {ι : Sort*} (D : HomSplitAlgebra R A)
    (M : ι → Submodule R A) (N : Submodule R A) :
    D.diamond (⨆ i, M i) N = ⨆ i, D.diamond (M i) N := by
  simp only [D.diamond_def, Submodule.map₂_iSup_left, iSup_sup_eq]

theorem diamond_iSup_right {ι : Sort*} (D : HomSplitAlgebra R A)
    (M : Submodule R A) (N : ι → Submodule R A) :
    D.diamond M (⨆ i, N i) = ⨆ i, D.diamond M (N i) := by
  simp only [D.diamond_def, Submodule.map₂_iSup_right, iSup_sup_eq]

/-- The 1-indexed right descending series `A^⟨k⟩`: `A^⟨0⟩ = A^⟨1⟩ = ⊤`,
`A^⟨n+2⟩ = A^⟨n+1⟩ ◇ ⊤`. -/
@[expose] def rightSeries (D : HomSplitAlgebra R A) : ℕ → Submodule R A
  | 0 => ⊤
  | 1 => ⊤
  | n + 2 => D.diamond (rightSeries D (n + 1)) ⊤

@[simp]
theorem rightSeries_zero (D : HomSplitAlgebra R A) : D.rightSeries 0 = ⊤ := rfl

@[simp]
theorem rightSeries_one (D : HomSplitAlgebra R A) : D.rightSeries 1 = ⊤ := rfl

theorem rightSeries_add_two (D : HomSplitAlgebra R A) (n : ℕ) :
    D.rightSeries (n + 2) = D.diamond (D.rightSeries (n + 1)) ⊤ := rfl

theorem rightSeries_succ_of_pos (D : HomSplitAlgebra R A) {k : ℕ} (hk : 1 ≤ k) :
    D.rightSeries (k + 1) = D.diamond (D.rightSeries k) ⊤ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- Step inclusion `A^⟨n+1⟩ ≤ A^⟨n⟩` for the right series. -/
theorem rightSeries_succ_le (D : HomSplitAlgebra R A) :
    ∀ n : ℕ, D.rightSeries (n + 1) ≤ D.rightSeries n :=
  Nat.rec le_rfl fun m ih ↦ by
    cases m with
    | zero => exact le_top
    | succ k =>
        rw [D.rightSeries_add_two, D.rightSeries_add_two]
        exact diamond_mono ih le_rfl

/-- The right descending series is antitone. -/
theorem rightSeries_antitone (D : HomSplitAlgebra R A) : Antitone D.rightSeries :=
  antitone_nat_of_succ_le D.rightSeries_succ_le

/-- The 1-indexed left descending series `A^{k}`: `A^{0} = A^{1} = ⊤`,
`A^{n+2} = ⊤ ◇ A^{n+1}`. -/
@[expose] def leftSeries (D : HomSplitAlgebra R A) : ℕ → Submodule R A
  | 0 => ⊤
  | 1 => ⊤
  | n + 2 => D.diamond ⊤ (leftSeries D (n + 1))

@[simp]
theorem leftSeries_zero (D : HomSplitAlgebra R A) : D.leftSeries 0 = ⊤ := rfl

@[simp]
theorem leftSeries_one (D : HomSplitAlgebra R A) : D.leftSeries 1 = ⊤ := rfl

theorem leftSeries_add_two (D : HomSplitAlgebra R A) (n : ℕ) :
    D.leftSeries (n + 2) = D.diamond ⊤ (D.leftSeries (n + 1)) := rfl

theorem leftSeries_succ_of_pos (D : HomSplitAlgebra R A) {k : ℕ} (hk : 1 ≤ k) :
    D.leftSeries (k + 1) = D.diamond ⊤ (D.leftSeries k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- Step inclusion `A^{n+1} ≤ A^{n}` for the left series. -/
theorem leftSeries_succ_le (D : HomSplitAlgebra R A) :
    ∀ n : ℕ, D.leftSeries (n + 1) ≤ D.leftSeries n :=
  Nat.rec le_rfl fun m ih ↦ by
    cases m with
    | zero => exact le_top
    | succ k =>
        rw [D.leftSeries_add_two, D.leftSeries_add_two]
        exact diamond_mono le_rfl ih

/-- The left descending series is antitone. -/
theorem leftSeries_antitone (D : HomSplitAlgebra R A) : Antitone D.leftSeries :=
  antitone_nat_of_succ_le D.leftSeries_succ_le

/-- The 1-indexed power series `A^n` of a split Hom-algebra: `A^0 = A^1 = ⊤` and
`A^(n+2) = ⨆ i : Fin (n + 1), A^(i+1) ◇ A^(n+1-i)`. -/
@[expose] def powerSeries (D : HomSplitAlgebra R A) : ℕ → Submodule R A
  | 0 => ⊤
  | 1 => ⊤
  | n + 2 =>
      ⨆ i : Fin (n + 1),
        D.diamond (powerSeries D (i.1 + 1)) (powerSeries D (n + 1 - i.1))

@[simp]
theorem powerSeries_zero (D : HomSplitAlgebra R A) : D.powerSeries 0 = ⊤ := by
  cases D
  rw [powerSeries]

@[simp]
theorem powerSeries_one (D : HomSplitAlgebra R A) : D.powerSeries 1 = ⊤ := by
  cases D
  rw [powerSeries]

theorem powerSeries_add_two (D : HomSplitAlgebra R A) (n : ℕ) :
    D.powerSeries (n + 2) =
      ⨆ i : Fin (n + 1),
        D.diamond (D.powerSeries (i.1 + 1)) (D.powerSeries (n + 1 - i.1)) := by
  cases D
  rw [powerSeries]

/-- Step inclusion `A^(n+1) ≤ A^n` for the power series of a split Hom-algebra. -/
theorem powerSeries_succ_le (D : HomSplitAlgebra R A) :
    ∀ n : ℕ, D.powerSeries (n + 1) ≤ D.powerSeries n :=
  fun n ↦ Nat.strongRecOn n fun k ih ↦ by
    cases k with
    | zero => simp
    | succ m =>
      cases m with
      | zero => simp
      | succ m =>
        rw [D.powerSeries_add_two, D.powerSeries_add_two]
        refine iSup_le fun ⟨iVal, hi⟩ ↦ ?_
        cases iVal with
        | zero =>
            exact (diamond_mono le_rfl (ih (m + 1) (by omega))).trans (le_iSup (fun
              j : Fin (m + 1) ↦
                D.diamond (D.powerSeries (j.1 + 1)) (D.powerSeries (m + 1 - j.1)))
              ⟨0, Nat.succ_pos m⟩)
        | succ j =>
            rw [show m + 2 - (j + 1) = m + 1 - j by omega]
            exact (diamond_mono (ih (j + 1) (by omega)) le_rfl).trans (le_iSup (fun
              l : Fin (m + 1) ↦ D.diamond (D.powerSeries (l.1 + 1)) (D.powerSeries (m + 1 - l.1)))
              ⟨j, Nat.lt_of_succ_lt_succ hi⟩)

/-- The power series of a split Hom-algebra is antitone. -/
theorem powerSeries_antitone (D : HomSplitAlgebra R A) : Antitone D.powerSeries :=
  antitone_nat_of_succ_le D.powerSeries_succ_le

/-- The Hom-magma `(A, ≻, α)` extracted from a split Hom-algebra. -/
@[expose] def succMagma (D : HomSplitAlgebra R A) : HomMagma R A where
  toHomModule := D.toHomModule
  mul := D.succ

@[simp, grind =]
theorem succMagma_twist (D : HomSplitAlgebra R A) (x : A) :
    D.succMagma.twist x = D.twist x := rfl

@[simp, grind =]
theorem succMagma_mul (D : HomSplitAlgebra R A) (x y : A) :
    D.succMagma.mul x y = D.succ x y := rfl

/-- The Hom-magma `(A, ≺, α)` extracted from a split Hom-algebra. -/
@[expose] def precMagma (D : HomSplitAlgebra R A) : HomMagma R A where
  toHomModule := D.toHomModule
  mul := D.prec

@[simp, grind =]
theorem precMagma_twist (D : HomSplitAlgebra R A) (x : A) :
    D.precMagma.twist x = D.twist x := rfl

@[simp, grind =]
theorem precMagma_mul (D : HomSplitAlgebra R A) (x y : A) :
    D.precMagma.mul x y = D.prec x y := rfl

/-- The `≻` power series is contained in the split Hom-algebra power series. -/
theorem succMagma_powerSeries_le (D : HomSplitAlgebra R A) :
    ∀ n : ℕ, D.succMagma.powerSeries n ≤ D.powerSeries n :=
  fun n ↦ Nat.strongRecOn n fun k ih ↦ by
    cases k with
    | zero => simp
    | succ m =>
      cases m with
      | zero => simp
      | succ n =>
        rw [HomMagma.powerSeries_add_two, D.powerSeries_add_two]
        refine iSup_le fun i ↦ ?_
        exact (Submodule.map₂_le_map₂ (ih (i.1 + 1) (by omega))
          (ih (n + 1 - i.1) (by omega))).trans (le_sup_left.trans (le_iSup
            (fun j : Fin (n + 1) ↦
              D.diamond (D.powerSeries (j.1 + 1)) (D.powerSeries (n + 1 - j.1)))
            i))

/-- The `≺` power series is contained in the split Hom-algebra power series. -/
theorem precMagma_powerSeries_le (D : HomSplitAlgebra R A) :
    ∀ n : ℕ, D.precMagma.powerSeries n ≤ D.powerSeries n :=
  fun n ↦ Nat.strongRecOn n fun k ih ↦ by
    cases k with
    | zero => simp
    | succ m =>
      cases m with
      | zero => simp
      | succ n =>
        rw [HomMagma.powerSeries_add_two, D.powerSeries_add_two]
        refine iSup_le fun i ↦ ?_
        exact (Submodule.map₂_le_map₂ (ih (i.1 + 1) (by omega))
          (ih (n + 1 - i.1) (by omega))).trans (le_sup_right.trans (le_iSup
            (fun j : Fin (n + 1) ↦
              D.diamond (D.powerSeries (j.1 + 1)) (D.powerSeries (n + 1 - j.1)))
            i))

/-- A split Hom-algebra `D` is *right nilpotent* if `D.rightSeries k = ⊥` for some `k ≥ 1`. -/
@[expose] def IsRightNilpotent (D : HomSplitAlgebra R A) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ D.rightSeries k = ⊥

theorem isRightNilpotent_def (D : HomSplitAlgebra R A) :
    D.IsRightNilpotent = (∃ k : ℕ, 1 ≤ k ∧ D.rightSeries k = ⊥) := rfl

@[simp, grind =]
theorem isRightNilpotent_iff (D : HomSplitAlgebra R A) :
    D.IsRightNilpotent ↔ ∃ k : ℕ, 1 ≤ k ∧ D.rightSeries k = ⊥ := by
  cases D
  exact Iff.rfl

/-- A split Hom-algebra `D` is *left nilpotent* if `D.leftSeries p = ⊥` for some `p ≥ 1`. -/
@[expose] def IsLeftNilpotent (D : HomSplitAlgebra R A) : Prop :=
  ∃ p : ℕ, 1 ≤ p ∧ D.leftSeries p = ⊥

theorem isLeftNilpotent_def (D : HomSplitAlgebra R A) :
    D.IsLeftNilpotent = (∃ p : ℕ, 1 ≤ p ∧ D.leftSeries p = ⊥) := rfl

@[simp, grind =]
theorem isLeftNilpotent_iff (D : HomSplitAlgebra R A) :
    D.IsLeftNilpotent ↔ ∃ p : ℕ, 1 ≤ p ∧ D.leftSeries p = ⊥ := by
  cases D
  exact Iff.rfl

/-- A split Hom-algebra `D` is *nilpotent* if `D.powerSeries s = ⊥` for some `s ≥ 1`. -/
@[expose] def IsNilpotent (D : HomSplitAlgebra R A) : Prop :=
  ∃ s : ℕ, 1 ≤ s ∧ D.powerSeries s = ⊥

theorem isNilpotent_def (D : HomSplitAlgebra R A) :
    D.IsNilpotent = (∃ s : ℕ, 1 ≤ s ∧ D.powerSeries s = ⊥) := rfl

@[simp, grind =]
theorem isNilpotent_iff (D : HomSplitAlgebra R A) :
    D.IsNilpotent ↔ ∃ s : ℕ, 1 ≤ s ∧ D.powerSeries s = ⊥ := by
  cases D
  exact Iff.rfl

end HomSplitAlgebra

end DescendingSeries

/-! ### 2. Series Inclusions and 4-Dimensional Counterexamples -/

section SeriesInclusions

variable {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]

namespace HomSplitAlgebra

/-- Valid inclusion of power series products: `A^g ◇ A^h ≤ A^(g + h)` for all `1 ≤ g, 1 ≤ h`. -/
theorem diamond_powerSeries_le (D : HomSplitAlgebra R A) {g h : ℕ} (hg : 1 ≤ g) (hh : 1 ≤ h) :
    D.diamond (D.powerSeries g) (D.powerSeries h) ≤ D.powerSeries (g + h) := by
  rw [show g + h = (g + h - 2) + 2 by omega, powerSeries_add_two]
  have hi : g - 1 < (g + h - 2) + 1 := by omega
  refine le_trans ?_ (le_iSup (fun i : Fin ((g + h - 2) + 1) ↦
    D.diamond (D.powerSeries (i.1 + 1)) (D.powerSeries ((g + h - 2) + 1 - i.1))) ⟨g - 1, hi⟩)
  rw [show (⟨g - 1, hi⟩ : Fin ((g + h - 2) + 1)).1 + 1 = g by dsimp; omega,
    show (g + h - 2) + 1 - (⟨g - 1, hi⟩ : Fin ((g + h - 2) + 1)).1 = h by dsimp; omega]

/-- The right descending series is contained in the power series: `A^⟨g⟩ ≤ A^g` for `g ≥ 1`. -/
theorem rightSeries_le_powerSeries (D : HomSplitAlgebra R A) :
    ∀ g : ℕ, 1 ≤ g → D.rightSeries g ≤ D.powerSeries g
  | 0, hg => absurd hg (by decide)
  | 1, _ => by simp
  | n + 2, _ => by
      have hn : 1 ≤ n + 1 := Nat.succ_pos n
      refine le_trans ?_ (D.diamond_powerSeries_le (g := n + 1) (h := 1) hn le_rfl)
      rw [rightSeries_add_two, powerSeries_one]
      exact diamond_mono (D.rightSeries_le_powerSeries (n + 1) hn) le_rfl

/-- The left descending series is contained in the power series: `A^{g} ≤ A^g` for `g ≥ 1`. -/
theorem leftSeries_le_powerSeries (D : HomSplitAlgebra R A) :
    ∀ g : ℕ, 1 ≤ g → D.leftSeries g ≤ D.powerSeries g
  | 0, hg => absurd hg (by decide)
  | 1, _ => by simp
  | n + 2, _ => by
      have hn : 1 ≤ n + 1 := Nat.succ_pos n
      refine le_trans ?_ ((D.diamond_powerSeries_le (g := 1) (h := n + 1) le_rfl hn).trans
        (by rw [Nat.add_comm 1 (n + 1)]))
      rw [leftSeries_add_two, powerSeries_one]
      exact diamond_mono le_rfl (D.leftSeries_le_powerSeries (n + 1) hn)

/-- Every nilpotent split Hom-algebra is right nilpotent. -/
theorem IsNilpotent.isRightNilpotent {D : HomSplitAlgebra R A} (hD : D.IsNilpotent) :
    D.IsRightNilpotent := by
  obtain ⟨s, hs, hbot⟩ := hD
  exact ⟨s, hs, le_bot_iff.mp ((D.rightSeries_le_powerSeries s hs).trans hbot.le)⟩

/-- Every nilpotent split Hom-algebra is left nilpotent. -/
theorem IsNilpotent.isLeftNilpotent {D : HomSplitAlgebra R A} (hD : D.IsNilpotent) :
    D.IsLeftNilpotent := by
  obtain ⟨s, hs, hbot⟩ := hD
  exact ⟨s, hs, le_bot_iff.mp ((D.leftSeries_le_powerSeries s hs).trans hbot.le)⟩

end HomSplitAlgebra

end SeriesInclusions

/-! ### 3. Nilpotency Equivalence under Surjective Twist -/

section NilpotencyEquivalence

variable {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]

namespace HomSplitAlgebra

/-- Unconditional forward direction: nilpotency of a split Hom-algebra implies nilpotency of
both extracted Hom-magmas `(A, ≻, α)` and `(A, ≺, α)`. -/
theorem IsNilpotent.succ_and_prec {D : HomSplitAlgebra R A} (hD : D.IsNilpotent) :
    D.succMagma.IsNilpotent ∧ D.precMagma.IsNilpotent := by
  obtain ⟨s, hs, hbot⟩ := hD
  exact ⟨⟨s, hs, le_bot_iff.mp ((D.succMagma_powerSeries_le s).trans hbot.le)⟩,
    ⟨s, hs, le_bot_iff.mp ((D.precMagma_powerSeries_le s).trans hbot.le)⟩⟩

/-- The auxiliary iterated left-`≺` power series `L_≺(M, m)` starting from a submodule `M`:
`L_≺(M, 0) = L_≺(M, 1) = M` and
`L_≺(M, n + 2) = ⨆ i : Fin (n + 1), L_≺(M, i + 1) ≺ P^(n + 1 - i)`, where `P` is the
power series of `(A, ≺, α)`. -/
@[expose] def leftPrecPower (D : HomSplitAlgebra R A) (M : Submodule R A) : ℕ → Submodule R A
  | 0 => M
  | 1 => M
  | n + 2 =>
      ⨆ i : Fin (n + 1),
        Submodule.map₂ D.prec (leftPrecPower D M (i.1 + 1)) (D.precMagma.powerSeries (n + 1 - i.1))

@[simp]
theorem leftPrecPower_zero (D : HomSplitAlgebra R A) (M : Submodule R A) :
    D.leftPrecPower M 0 = M := by
  cases D
  rw [leftPrecPower]

@[simp]
theorem leftPrecPower_one (D : HomSplitAlgebra R A) (M : Submodule R A) :
    D.leftPrecPower M 1 = M := by
  cases D
  rw [leftPrecPower]

theorem leftPrecPower_add_two (D : HomSplitAlgebra R A) (M : Submodule R A) (n : ℕ) :
    D.leftPrecPower M (n + 2) =
      ⨆ i : Fin (n + 1),
        Submodule.map₂ D.prec (D.leftPrecPower M (i.1 + 1))
          (D.precMagma.powerSeries (n + 1 - i.1)) := by
  cases D
  rw [leftPrecPower]

theorem leftPrecPower_mono (D : HomSplitAlgebra R A) {M₁ M₂ : Submodule R A} (hM : M₁ ≤ M₂) :
    ∀ m : ℕ, D.leftPrecPower M₁ m ≤ D.leftPrecPower M₂ m :=
  fun m ↦ Nat.strongRecOn m fun k ih ↦ by
    cases k with
    | zero => simp [hM]
    | succ m =>
      cases m with
      | zero => simp [hM]
      | succ n =>
        rw [D.leftPrecPower_add_two, D.leftPrecPower_add_two]
        exact iSup_le fun i ↦ (Submodule.map₂_le_map₂_left
          (ih (i.1 + 1) (by omega))).trans (le_iSup (fun j : Fin (n + 1) ↦
            Submodule.map₂ D.prec (D.leftPrecPower M₂ (j.1 + 1))
              (D.precMagma.powerSeries (n + 1 - j.1))) i)

@[simp]
theorem leftPrecPower_bot (D : HomSplitAlgebra R A) :
    ∀ m : ℕ, D.leftPrecPower ⊥ m = ⊥ :=
  fun m ↦ Nat.strongRecOn m fun k ih ↦ by
    cases k with
    | zero => simp
    | succ m =>
      cases m with
      | zero => simp
      | succ n =>
        rw [D.leftPrecPower_add_two, eq_bot_iff]
        exact iSup_le fun i ↦ by rw [ih (i.1 + 1) (by omega), Submodule.map₂_bot_left]

theorem leftPrecPower_top (D : HomSplitAlgebra R A) :
    ∀ m : ℕ, D.leftPrecPower ⊤ m = D.precMagma.powerSeries m :=
  fun m ↦ Nat.strongRecOn m fun k ih ↦ by
    cases k with
    | zero => simp
    | succ m =>
      cases m with
      | zero => simp
      | succ n =>
        rw [D.leftPrecPower_add_two, HomMagma.powerSeries_add_two]
        exact iSup_congr fun i ↦ by rw [ih (i.1 + 1) (by omega)]; rfl

theorem leftPrecPower_le_precMagma (D : HomSplitAlgebra R A) (M : Submodule R A) (m : ℕ) :
    D.leftPrecPower M m ≤ D.precMagma.powerSeries m :=
  (D.leftPrecPower_mono le_top m).trans (D.leftPrecPower_top m).le

theorem leftPrecPower_map₂_prec_le (D : HomSplitAlgebra R A) (M : Submodule R A) {m q : ℕ}
    (hm : 1 ≤ m) (hq : 1 ≤ q) :
    Submodule.map₂ D.prec (D.leftPrecPower M m) (D.precMagma.powerSeries q) ≤
      D.leftPrecPower M (m + q) := by
  rw [show m + q = (m + q - 2) + 2 by omega, leftPrecPower_add_two]
  have hi : m - 1 < (m + q - 2) + 1 := by omega
  refine le_trans ?_ (le_iSup (fun i : Fin ((m + q - 2) + 1) ↦ Submodule.map₂ D.prec
    (D.leftPrecPower M (i.1 + 1)) (D.precMagma.powerSeries ((m + q - 2) + 1 - i.1))) ⟨m - 1, hi⟩)
  rw [show (⟨m - 1, hi⟩ : Fin ((m + q - 2) + 1)).1 + 1 = m by dsimp; omega,
    show (m + q - 2) + 1 - (⟨m - 1, hi⟩ : Fin ((m + q - 2) + 1)).1 = q by dsimp; omega]

theorem leftPrecPower_iSup {ι : Sort*} (D : HomSplitAlgebra R A) (M : ι → Submodule R A) :
    ∀ m : ℕ, D.leftPrecPower (⨆ j, M j) m = ⨆ j, D.leftPrecPower (M j) m
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
      rw [leftPrecPower_add_two]
      have hcongr : (⨆ i : Fin (n + 1),
          Submodule.map₂ D.prec (D.leftPrecPower (⨆ j, M j) (i.1 + 1))
            (D.precMagma.powerSeries (n + 1 - i.1))) =
          ⨆ i : Fin (n + 1), ⨆ j, Submodule.map₂ D.prec (D.leftPrecPower (M j) (i.1 + 1))
            (D.precMagma.powerSeries (n + 1 - i.1)) :=
        iSup_congr fun i ↦ by rw [D.leftPrecPower_iSup M (i.1 + 1), Submodule.map₂_iSup_left]
      rw [hcongr, iSup_comm]
      exact iSup_congr fun j ↦ (leftPrecPower_add_two D (M j) n).symm

section TwistInvariance

private theorem map_twist_top_of_surjective (D : HomSplitAlgebra R A)
    (hsurj : Function.Surjective D.twist) :
    Submodule.map D.twist (⊤ : Submodule R A) = ⊤ := by
  rw [Submodule.map_top, LinearMap.range_eq_top.mpr hsurj]

private theorem map_twist_map₂_succ (D : HomSplitAlgebra R A) [D.IsMultiplicativeSplit]
    {M N : Submodule R A} (hM : Submodule.map D.twist M = M)
    (hN : Submodule.map D.twist N = N) :
    Submodule.map D.twist (Submodule.map₂ D.succ M N) = Submodule.map₂ D.succ M N := by
  have hcomp : D.succ.compr₂ D.twist = D.succ.compl₁₂ D.twist D.twist := by
    ext x y
    exact IsMultiplicativeSplit.map_succ x y
  rw [Submodule.map_map₂, hcomp, ← Submodule.map₂_map_map, hM, hN]

private theorem map_twist_map₂_prec (D : HomSplitAlgebra R A) [D.IsMultiplicativeSplit]
    {M N : Submodule R A} (hM : Submodule.map D.twist M = M)
    (hN : Submodule.map D.twist N = N) :
    Submodule.map D.twist (Submodule.map₂ D.prec M N) = Submodule.map₂ D.prec M N := by
  have hcomp : D.prec.compr₂ D.twist = D.prec.compl₁₂ D.twist D.twist := by
    ext x y
    exact IsMultiplicativeSplit.map_prec x y
  rw [Submodule.map_map₂, hcomp, ← Submodule.map₂_map_map, hM, hN]

private theorem map_twist_iSup {ι : Sort*} (D : HomSplitAlgebra R A)
    (M : ι → Submodule R A) (hM : ∀ i, Submodule.map D.twist (M i) = M i) :
    Submodule.map D.twist (⨆ i, M i) = ⨆ i, M i := by
  rw [Submodule.map_iSup]
  exact iSup_congr hM

private theorem map_twist_succMagma_powerSeries (D : HomSplitAlgebra R A)
    [D.IsMultiplicativeSplit] (hsurj : Function.Surjective D.twist) :
    ∀ k : ℕ, Submodule.map D.twist (D.succMagma.powerSeries k) = D.succMagma.powerSeries k
  | 0 => by simp [map_twist_top_of_surjective D hsurj]
  | 1 => by simp [map_twist_top_of_surjective D hsurj]
  | n + 2 => by
      rw [HomMagma.powerSeries_add_two]
      exact map_twist_iSup D _ fun i ↦ map_twist_map₂_succ D
        (map_twist_succMagma_powerSeries D hsurj (i.1 + 1))
        (map_twist_succMagma_powerSeries D hsurj (n + 1 - i.1))

private theorem map_twist_precMagma_powerSeries (D : HomSplitAlgebra R A)
    [D.IsMultiplicativeSplit] (hsurj : Function.Surjective D.twist) :
    ∀ k : ℕ, Submodule.map D.twist (D.precMagma.powerSeries k) = D.precMagma.powerSeries k
  | 0 => by simp [map_twist_top_of_surjective D hsurj]
  | 1 => by simp [map_twist_top_of_surjective D hsurj]
  | n + 2 => by
      rw [HomMagma.powerSeries_add_two]
      exact map_twist_iSup D _ fun i ↦ map_twist_map₂_prec D
        (map_twist_precMagma_powerSeries D hsurj (i.1 + 1))
        (map_twist_precMagma_powerSeries D hsurj (n + 1 - i.1))

private theorem map_twist_leftPrecPower (D : HomSplitAlgebra R A)
    [D.IsMultiplicativeSplit] (hsurj : Function.Surjective D.twist)
    {M : Submodule R A} (hM : Submodule.map D.twist M = M) :
    ∀ m : ℕ, Submodule.map D.twist (D.leftPrecPower M m) = D.leftPrecPower M m
  | 0 => by simp [hM]
  | 1 => by simp [hM]
  | n + 2 => by
      rw [leftPrecPower_add_two]
      exact map_twist_iSup D _ fun i ↦ map_twist_map₂_prec D
        (map_twist_leftPrecPower D hsurj hM (i.1 + 1))
        (map_twist_precMagma_powerSeries D hsurj (n + 1 - i.1))

private theorem mem_of_map_twist_eq {D : HomSplitAlgebra R A} {M : Submodule R A}
    (hM : Submodule.map D.twist M = M) {x : A} (hx : x ∈ M) : D.twist x ∈ M := by
  rw [← hM]; exact Submodule.mem_map_of_mem hx

private theorem exists_twist_eq {D : HomSplitAlgebra R A} {M : Submodule R A}
    (hM : Submodule.map D.twist M = M) {x : A} (hx : x ∈ M) :
    ∃ x' ∈ M, D.twist x' = x := by
  rw [← hM] at hx; exact hx

private theorem map₂_prec_map₂_succ (D : HomSplitAlgebra R A) [D.IsWeakHomRhizaform]
    {X Y Z : Submodule R A} (hX : Submodule.map D.twist X = X)
    (hZ : Submodule.map D.twist Z = Z) :
    Submodule.map₂ D.prec (Submodule.map₂ D.succ X Y) Z =
      Submodule.map₂ D.succ X (Submodule.map₂ D.prec Y Z) := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.map₂_le]
    intro u hu z hz
    obtain ⟨z', hz', rfl⟩ := exists_twist_eq hZ hz
    change u ∈ (Submodule.map₂ D.succ X (Submodule.map₂ D.prec Y Z)).comap
      (D.prec.flip (D.twist z'))
    refine (Submodule.map₂_le.2 fun x hx y hy ↦ ?_) hu
    rw [Submodule.mem_comap, LinearMap.flip_apply]
    rw [show D.prec (D.succ x y) (D.twist z') = -D.succ (D.twist x) (D.prec y z') by
      rw [IsWeakHomRhizaform.succ_prec, neg_neg]]
    exact Submodule.neg_mem _ (Submodule.apply_mem_map₂ D.succ (mem_of_map_twist_eq hX hx)
      (Submodule.apply_mem_map₂ D.prec hy hz'))
  · rw [Submodule.map₂_le]
    intro x hx v hv
    obtain ⟨x', hx', rfl⟩ := exists_twist_eq hX hx
    change v ∈ (Submodule.map₂ D.prec (Submodule.map₂ D.succ X Y) Z).comap
      (D.succ (D.twist x'))
    refine (Submodule.map₂_le.2 fun y hy z hz ↦ ?_) hv
    rw [Submodule.mem_comap, IsWeakHomRhizaform.succ_prec]
    exact Submodule.neg_mem _ (Submodule.apply_mem_map₂ D.prec
      (Submodule.apply_mem_map₂ D.succ hx' hy) (mem_of_map_twist_eq hZ hz))

private theorem map₂_prec_map₂_succ_le (D : HomSplitAlgebra R A) [D.IsWeakHomRhizaform]
    {X Y Z : Submodule R A} (hY : Submodule.map D.twist Y = Y)
    (hZ : Submodule.map D.twist Z = Z) :
    Submodule.map₂ D.prec Z (Submodule.map₂ D.succ X Y) ≤
      Submodule.map₂ D.prec (Submodule.map₂ D.prec Z X) Y ⊔
        Submodule.map₂ D.prec Z (Submodule.map₂ D.prec X Y) := by
  rw [Submodule.map₂_le]
  intro z hz u hu
  obtain ⟨z', hz', rfl⟩ := exists_twist_eq hZ hz
  change u ∈ (Submodule.map₂ D.prec (Submodule.map₂ D.prec Z X) Y ⊔
    Submodule.map₂ D.prec Z (Submodule.map₂ D.prec X Y)).comap (D.prec (D.twist z'))
  refine (Submodule.map₂_le.2 fun x hx y hy ↦ ?_) hu
  rw [Submodule.mem_comap]
  have hrel : D.prec (D.twist z') (D.succ x y) =
      -D.prec (D.prec z' x) (D.twist y) - D.prec (D.twist z') (D.prec x y) := by
    have h := IsWeakHomRhizaform.prec_total (D := D) z' x y
    rw [map_add] at h; exact eq_sub_of_add_eq h
  rw [hrel]
  exact Submodule.sub_mem _
    (Submodule.mem_sup_left (Submodule.neg_mem _ (Submodule.apply_mem_map₂ D.prec
      (Submodule.apply_mem_map₂ D.prec hz' hx) (mem_of_map_twist_eq hY hy))))
    (Submodule.mem_sup_right (Submodule.apply_mem_map₂ D.prec hz
      (Submodule.apply_mem_map₂ D.prec hx hy)))

private theorem map₂_succ_map₂_prec_le (D : HomSplitAlgebra R A) [D.IsWeakHomRhizaform]
    {X Y Z : Submodule R A} (hX : Submodule.map D.twist X = X)
    (hZ : Submodule.map D.twist Z = Z) :
    Submodule.map₂ D.succ (Submodule.map₂ D.prec X Y) Z ≤
      Submodule.map₂ D.succ X (Submodule.map₂ D.succ Y Z) ⊔
        Submodule.map₂ D.succ (Submodule.map₂ D.succ X Y) Z := by
  rw [Submodule.map₂_le]
  intro u hu z hz
  obtain ⟨z', hz', rfl⟩ := exists_twist_eq hZ hz
  change u ∈ (Submodule.map₂ D.succ X (Submodule.map₂ D.succ Y Z) ⊔
    Submodule.map₂ D.succ (Submodule.map₂ D.succ X Y) Z).comap (D.succ.flip (D.twist z'))
  refine (Submodule.map₂_le.2 fun x hx y hy ↦ ?_) hu
  rw [Submodule.mem_comap, LinearMap.flip_apply]
  have hrel : D.succ (D.prec x y) (D.twist z') =
      -D.succ (D.twist x) (D.succ y z') - D.succ (D.succ x y) (D.twist z') := by
    have h := IsWeakHomRhizaform.total_succ (D := D) x y z'
    rw [map_add, LinearMap.add_apply, add_comm] at h; exact eq_sub_of_add_eq h
  rw [hrel]
  exact Submodule.sub_mem _
    (Submodule.mem_sup_left (Submodule.neg_mem _ (Submodule.apply_mem_map₂ D.succ
      (mem_of_map_twist_eq hX hx) (Submodule.apply_mem_map₂ D.succ hy hz'))))
    (Submodule.mem_sup_right (Submodule.apply_mem_map₂ D.succ
      (Submodule.apply_mem_map₂ D.succ hx hy) hz))

private theorem leftPrecPower_map₂_succ_le (D : HomSplitAlgebra R A) [D.IsHomRhizaform]
    (hsurj : Function.Surjective D.twist) {X Y : Submodule R A}
    (hX : Submodule.map D.twist X = X) :
    ∀ m : ℕ, D.leftPrecPower (Submodule.map₂ D.succ X Y) m ≤
      Submodule.map₂ D.succ X (D.leftPrecPower Y m)
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
      rw [leftPrecPower_add_two]
      refine iSup_le fun i ↦ ?_
      have ih := D.leftPrecPower_map₂_succ_le hsurj hX (Y := Y) (i.1 + 1)
      calc
        Submodule.map₂ D.prec (D.leftPrecPower (Submodule.map₂ D.succ X Y) (i.1 + 1))
            (D.precMagma.powerSeries (n + 1 - i.1))
            ≤ Submodule.map₂ D.prec (Submodule.map₂ D.succ X (D.leftPrecPower Y (i.1 + 1)))
                (D.precMagma.powerSeries (n + 1 - i.1)) := Submodule.map₂_le_map₂_left ih
        _ = Submodule.map₂ D.succ X (Submodule.map₂ D.prec (D.leftPrecPower Y (i.1 + 1))
              (D.precMagma.powerSeries (n + 1 - i.1))) :=
          map₂_prec_map₂_succ D hX (map_twist_precMagma_powerSeries D hsurj (n + 1 - i.1))
        _ ≤ Submodule.map₂ D.succ X (D.leftPrecPower Y (n + 2)) := by
          refine Submodule.map₂_le_map₂_right ?_
          rw [leftPrecPower_add_two]
          exact le_iSup (fun j : Fin (n + 1) ↦ Submodule.map₂ D.prec
            (D.leftPrecPower Y (j.1 + 1)) (D.precMagma.powerSeries (n + 1 - j.1))) i

private theorem fin_split_bounds {n : ℕ} (i : Fin (n + 1)) :
    1 ≤ i.1 + 1 ∧ 1 ≤ n + 1 - i.1 ∧ i.1 + 1 < n + 2 ∧ n + 1 - i.1 < n + 2 := by
  omega

private theorem map₂_prec_leftPrecPower_le (D : HomSplitAlgebra R A) [D.IsHomRhizaform]
    (hsurj : Function.Surjective D.twist) :
    ∀ k' : ℕ, 1 ≤ k' → ∀ k m m' : ℕ, 1 ≤ k → 1 ≤ m → 1 ≤ m' →
      Submodule.map₂ D.prec (D.leftPrecPower (D.succMagma.powerSeries k) m)
        (D.leftPrecPower (D.succMagma.powerSeries k') m') ≤
        D.leftPrecPower (D.succMagma.powerSeries k) (m + k' + m' - 1) := by
  intro k'
  refine Nat.strong_induction_on k' ?_
  intro k' ih hk' k m m' hk hm hm'
  rcases Nat.eq_or_lt_of_le hk' with rfl | hk2
  · rw [HomMagma.powerSeries_one, leftPrecPower_top, show m + 1 + m' - 1 = m + m' by omega]
    exact D.leftPrecPower_map₂_prec_le (D.succMagma.powerSeries k) hm hm'
  · obtain ⟨n, rfl⟩ : ∃ n, k' = n + 2 := ⟨k' - 2, by omega⟩
    rw [HomMagma.powerSeries_add_two, leftPrecPower_iSup, Submodule.map₂_iSup_right]
    refine iSup_le fun i ↦ ?_
    obtain ⟨ha1, hb1, ha_lt, hb_lt⟩ := fin_split_bounds i
    set a := i.1 + 1
    set b := n + 1 - i.1
    have htwSa := map_twist_succMagma_powerSeries D hsurj a
    have htwSb := map_twist_succMagma_powerSeries D hsurj b
    have htwSk := map_twist_succMagma_powerSeries D hsurj k
    refine le_trans (Submodule.map₂_le_map₂_right
      (D.leftPrecPower_map₂_succ_le hsurj htwSa m')) ?_
    refine le_trans (map₂_prec_map₂_succ_le D (map_twist_leftPrecPower D hsurj htwSb m')
      (map_twist_leftPrecPower D hsurj htwSk m)) ?_
    refine sup_le ?_ ?_
    · have h1 : Submodule.map₂ D.prec (D.leftPrecPower (D.succMagma.powerSeries k) m)
          (D.succMagma.powerSeries a) ≤
          D.leftPrecPower (D.succMagma.powerSeries k) (m + a) := by
        simpa [Nat.add_assoc] using ih a ha_lt ha1 k m 1 hk hm le_rfl
      have h2 := ih b hb_lt hb1 k (m + a) m' hk (by omega) hm'
      rw [show m + a + b + m' - 1 = m + (n + 2) + m' - 1 by dsimp [a, b]; omega] at h2
      exact (Submodule.map₂_le_map₂_left h1).trans h2
    · have h1 := ih b hb_lt hb1 a 1 m' ha1 le_rfl hm'
      simp only [leftPrecPower_one] at h1
      have h2 := ih a ha_lt ha1 k m (1 + b + m' - 1) hk hm (by omega)
      rw [show m + a + (1 + b + m' - 1) - 1 = m + (n + 2) + m' - 1 by dsimp [a, b]; omega] at h2
      exact (Submodule.map₂_le_map₂_right h1).trans h2

private def succPrecBound (D : HomSplitAlgebra R A) (kMin N : ℕ) : Submodule R A :=
  ⨆ p : { rl : ℕ × ℕ // kMin ≤ rl.1 ∧ 1 ≤ rl.2 ∧ rl.1 + rl.2 = N },
    D.leftPrecPower (D.succMagma.powerSeries p.1.1) p.1.2

private theorem le_succPrecBound {D : HomSplitAlgebra R A} {kMin N r l : ℕ}
    (hr : kMin ≤ r) (hl : 1 ≤ l) (hsum : r + l = N) :
    D.leftPrecPower (D.succMagma.powerSeries r) l ≤ succPrecBound D kMin N :=
  le_iSup (fun p : { rl : ℕ × ℕ // kMin ≤ rl.1 ∧ 1 ≤ rl.2 ∧ rl.1 + rl.2 = N } ↦
    D.leftPrecPower (D.succMagma.powerSeries p.1.1) p.1.2) ⟨(r, l), hr, hl, hsum⟩

private theorem succPrecBound_le {D : HomSplitAlgebra R A} {kMin N : ℕ} {P : Submodule R A}
    (h : ∀ r l, kMin ≤ r → 1 ≤ l → r + l = N →
      D.leftPrecPower (D.succMagma.powerSeries r) l ≤ P) :
    succPrecBound D kMin N ≤ P :=
  iSup_le fun ⟨⟨r, l⟩, hr, hl, hsum⟩ ↦ h r l hr hl hsum

private theorem succPrecBound_mono_kMin {D : HomSplitAlgebra R A} {kMin₁ kMin₂ N : ℕ}
    (h : kMin₁ ≤ kMin₂) :
    succPrecBound D kMin₂ N ≤ succPrecBound D kMin₁ N :=
  succPrecBound_le fun _ _ hr hl hsum ↦ le_succPrecBound (h.trans hr) hl hsum

private theorem map₂_prec_succPrecBound_le (D : HomSplitAlgebra R A)
    {kMin N b : ℕ} (hb : 1 ≤ b) :
    Submodule.map₂ D.prec (succPrecBound D kMin N) (D.precMagma.powerSeries b) ≤
      succPrecBound D kMin (N + b) := by
  rw [succPrecBound, Submodule.map₂_iSup_left]
  refine iSup_le fun ⟨⟨r, l⟩, hr, hl, hsum⟩ ↦ ?_
  exact (D.leftPrecPower_map₂_prec_le (D.succMagma.powerSeries r) hl hb).trans
    (le_succPrecBound hr (by omega) (by omega))

private theorem map₂_succ_leftPrecPower_one_le (D : HomSplitAlgebra R A) [D.IsHomRhizaform]
    (hsurj : Function.Surjective D.twist) :
    ∀ m' : ℕ, 1 ≤ m' → ∀ k k' : ℕ, 1 ≤ k → 1 ≤ k' →
      Submodule.map₂ D.succ (D.succMagma.powerSeries k)
        (D.leftPrecPower (D.succMagma.powerSeries k') m') ≤
        succPrecBound D (k + 1) (k + 1 + k' + m' - 1) := by
  intro m'
  refine Nat.strong_induction_on m' ?_
  intro m' ih hm' k k' hk hk'
  rcases Nat.eq_or_lt_of_le hm' with rfl | hm2
  · rw [leftPrecPower_one]
    refine le_trans (D.succMagma.map₂_powerSeries_le hk hk') ?_
    rw [← leftPrecPower_one D (D.succMagma.powerSeries (k + k'))]
    exact le_succPrecBound (by omega) le_rfl (by omega)
  · obtain ⟨n, rfl⟩ : ∃ n, m' = n + 2 := ⟨m' - 2, by omega⟩
    rw [leftPrecPower_add_two, Submodule.map₂_iSup_right]
    refine iSup_le fun i ↦ ?_
    obtain ⟨ha1, hb1, ha_lt, _⟩ := fin_split_bounds i
    rw [← map₂_prec_map₂_succ D (map_twist_succMagma_powerSeries D hsurj k)
      (map_twist_precMagma_powerSeries D hsurj (n + 1 - i.1))]
    refine le_trans (Submodule.map₂_le_map₂_left (ih (i.1 + 1) ha_lt ha1 k k' hk hk')) ?_
    rw [show k + 1 + k' + (n + 2) - 1 = k + 1 + k' + (i.1 + 1) - 1 + (n + 1 - i.1) by omega]
    exact map₂_prec_succPrecBound_le D hb1

private theorem map₂_succ_leftPrecPower_le (D : HomSplitAlgebra R A) [D.IsHomRhizaform]
    (hsurj : Function.Surjective D.twist) :
    ∀ m : ℕ, 1 ≤ m → ∀ k k' m' : ℕ, 1 ≤ k → 1 ≤ k' → 1 ≤ m' →
      Submodule.map₂ D.succ (D.leftPrecPower (D.succMagma.powerSeries k) m)
        (D.leftPrecPower (D.succMagma.powerSeries k') m') ≤
        succPrecBound D (k + 1) (k + m + k' + m' - 1) := by
  intro m
  refine Nat.strong_induction_on m ?_
  intro m ih hm k k' m' hk hk' hm'
  rcases Nat.eq_or_lt_of_le hm with rfl | hm2
  · rw [leftPrecPower_one]
    exact map₂_succ_leftPrecPower_one_le D hsurj m' hm' k k' hk hk'
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
    rw [leftPrecPower_add_two, Submodule.map₂_iSup_left]
    refine iSup_le fun i ↦ ?_
    obtain ⟨ha1, hb1, ha_lt, hb_lt⟩ := fin_split_bounds i
    set a := i.1 + 1
    set b := n + 1 - i.1
    have htwSk := map_twist_succMagma_powerSeries D hsurj k
    have htwSk' := map_twist_succMagma_powerSeries D hsurj k'
    refine le_trans (map₂_succ_map₂_prec_le D (map_twist_leftPrecPower D hsurj htwSk a)
      (map_twist_leftPrecPower D hsurj htwSk' m')) ?_
    have hPb : D.precMagma.powerSeries b = D.leftPrecPower (D.succMagma.powerSeries 1) b := by
      rw [HomMagma.powerSeries_one, leftPrecPower_top]
    refine sup_le ?_ ?_
    · have h1 : Submodule.map₂ D.succ (D.precMagma.powerSeries b)
          (D.leftPrecPower (D.succMagma.powerSeries k') m') ≤
          succPrecBound D 2 (1 + b + k' + m' - 1) := by
        rw [hPb]
        exact ih b hb_lt hb1 1 k' m' le_rfl hk' hm'
      refine le_trans (Submodule.map₂_le_map₂_right h1) ?_
      rw [succPrecBound, Submodule.map₂_iSup_right]
      refine iSup_le fun ⟨⟨r₁, l₁⟩, hr₁, hl₁, hsum₁⟩ ↦ ?_
      have h2 := ih a ha_lt ha1 k r₁ l₁ hk (by omega) hl₁
      rwa [show k + a + r₁ + l₁ - 1 = k + (n + 2) + k' + m' - 1 by
        dsimp [a, b] at hsum₁ ⊢; omega] at h2
    · have h1 : Submodule.map₂ D.succ (D.leftPrecPower (D.succMagma.powerSeries k) a)
          (D.precMagma.powerSeries b) ≤ succPrecBound D (k + 1) (k + a + 1 + b - 1) := by
        rw [hPb]
        exact ih a ha_lt ha1 k 1 b hk le_rfl hb1
      refine le_trans (Submodule.map₂_le_map₂_left h1) ?_
      rw [succPrecBound, Submodule.map₂_iSup_left]
      refine iSup_le fun ⟨⟨r₁, l₁⟩, hr₁, hl₁, hsum₁⟩ ↦ ?_
      have h2 := ih l₁ (by dsimp [a, b] at hsum₁; omega) hl₁ r₁ k' m' (by omega) hk' hm'
      rw [show r₁ + l₁ + k' + m' - 1 = k + (n + 2) + k' + m' - 1 by
        dsimp [a, b] at hsum₁; omega] at h2
      exact h2.trans (succPrecBound_mono_kMin (by omega))

private theorem powerSeries_le_succPrecBound (D : HomSplitAlgebra R A) [D.IsHomRhizaform]
    (hsurj : Function.Surjective D.twist) :
    ∀ n : ℕ, 1 ≤ n → D.powerSeries n ≤ succPrecBound D 1 (n + 1) := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih hn
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · have h1 : (⊤ : Submodule R A) = D.leftPrecPower (D.succMagma.powerSeries 1) 1 := by
      rw [leftPrecPower_one, HomMagma.powerSeries_one]
    rw [powerSeries_one, h1]
    exact le_succPrecBound le_rfl le_rfl rfl
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [powerSeries_add_two]
    refine iSup_le fun i ↦ ?_
    set p := i.1 + 1
    set q := m + 1 - i.1
    have hp1 : 1 ≤ p := Nat.succ_pos i.1
    have hq1 : 1 ≤ q := by dsimp [q]; omega
    have h1 := ih p (by dsimp [p]; omega) hp1
    have h2 := ih q (by dsimp [q]; omega) hq1
    refine le_trans (diamond_mono h1 h2) ?_
    rw [diamond_def]
    refine sup_le ?_ ?_
    · rw [succPrecBound, Submodule.map₂_iSup_left]
      refine iSup_le fun ⟨⟨k, l⟩, hk, hl, hsum⟩ ↦ ?_
      dsimp only at hk hl hsum
      conv_lhs => rw [succPrecBound]
      rw [Submodule.map₂_iSup_right]
      refine iSup_le fun ⟨⟨k', l'⟩, hk', hl', hsum'⟩ ↦ ?_
      dsimp only at hk' hl' hsum'
      have hsucc := map₂_succ_leftPrecPower_le D hsurj l hl k k' l' hk hk' hl'
      rw [show k + l + k' + l' - 1 = m + 2 + 1 by dsimp [p, q] at hsum hsum'; omega] at hsucc
      exact hsucc.trans (succPrecBound_mono_kMin (by omega))
    · rw [succPrecBound, Submodule.map₂_iSup_left]
      refine iSup_le fun ⟨⟨k, l⟩, hk, hl, hsum⟩ ↦ ?_
      dsimp only at hk hl hsum
      conv_lhs => rw [succPrecBound]
      rw [Submodule.map₂_iSup_right]
      refine iSup_le fun ⟨⟨k', l'⟩, hk', hl', hsum'⟩ ↦ ?_
      dsimp only at hk' hl' hsum'
      have hprec := map₂_prec_leftPrecPower_le D hsurj k' hk' k l l' hk hl hl'
      exact hprec.trans (le_succPrecBound hk (by omega)
        (by dsimp [p, q] at hsum hsum'; omega))

end TwistInvariance

/-- Repaired bound for nilpotency under surjective twisting map: if `(A, ≻, α)` is nilpotent of
index `s ≥ 1`, `(A, ≺, α)` is nilpotent of index `t ≥ 1`, and `α` is surjective, then
`A^(s + t - 1) = ⊥`. -/
theorem powerSeries_eq_bot_of_surjective (D : HomSplitAlgebra R A) [D.IsHomRhizaform]
    (hsurj : Function.Surjective D.twist) {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hS : D.succMagma.powerSeries s = ⊥) (hP : D.precMagma.powerSeries t = ⊥) :
    D.powerSeries (s + t - 1) = ⊥ := by
  rw [eq_bot_iff]
  refine le_trans (powerSeries_le_succPrecBound D hsurj (s + t - 1) (by omega)) ?_
  refine succPrecBound_le fun r l hr hl hsum ↦ ?_
  rcases le_or_gt s r with hsr | hrs
  · have hrbot : D.succMagma.powerSeries r = ⊥ :=
      le_bot_iff.mp ((D.succMagma.powerSeries_antitone hsr).trans hS.le)
    rw [hrbot, leftPrecPower_bot]
  · have hlbot : D.precMagma.powerSeries l = ⊥ :=
      le_bot_iff.mp ((D.precMagma.powerSeries_antitone (by omega : t ≤ l)).trans hP.le)
    exact (D.leftPrecPower_le_precMagma _ l).trans hlbot.le

/-- Corollary for all indices `p > s + t - 2` under surjective `α`. -/
theorem powerSeries_eq_bot_of_gt_of_surjective (D : HomSplitAlgebra R A) [D.IsHomRhizaform]
    (hsurj : Function.Surjective D.twist) {s t p : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hS : D.succMagma.powerSeries s = ⊥) (hP : D.precMagma.powerSeries t = ⊥)
    (hp : s + t - 2 < p) :
    D.powerSeries p = ⊥ := by
  exact le_bot_iff.mp ((D.powerSeries_antitone (by omega : s + t - 1 ≤ p)).trans
    (D.powerSeries_eq_bot_of_surjective hsurj hs ht hS hP).le)

/-- Repaired characterization of nilpotency for Hom-rhizaform algebras with surjective twisting
map `α`: `D` is nilpotent if and only if both `(A, ≻, α)` and `(A, ≺, α)` are nilpotent. -/
theorem isNilpotent_iff_succ_and_prec_of_surjective (D : HomSplitAlgebra R A)
    [D.IsHomRhizaform] (hsurj : Function.Surjective D.twist) :
    D.IsNilpotent ↔ D.succMagma.IsNilpotent ∧ D.precMagma.IsNilpotent := by
  refine ⟨fun hD ↦ hD.succ_and_prec, ?_⟩
  rintro ⟨⟨s, hs, hS⟩, ⟨t, ht, hP⟩⟩
  exact ⟨s + t - 1, by omega, D.powerSeries_eq_bot_of_surjective hsurj hs ht hS hP⟩

end HomSplitAlgebra

private theorem fourDimWitness_prec_apply (x y : Fin 4 → ℚ) :
    fourDimWitness.prec x y = ![0, 0, x 0 * y 0, x 0 * y 1 - x 2 * y 0] := rfl

private theorem fourDimWitness_succ_apply (x y : Fin 4 → ℚ) :
    fourDimWitness.succ x y = ![0, x 0 * y 0, 0, x 1 * y 0 - x 0 * y 1] := rfl

/-- Non-vacuity witness for the surjective nilpotency theorem: `fourDimWitness` is a nilpotent
multiplicative Hom-rhizaform `ℚ`-algebra (`A^4 = ⊥`, `A^3 ≠ ⊥`) with surjective `α = id`. -/
theorem fourDimWitness_isNilpotent :
    Function.Surjective fourDimWitness.twist ∧ fourDimWitness.IsNilpotent ∧
      fourDimWitness.succMagma.IsNilpotent ∧ fourDimWitness.precMagma.IsNilpotent ∧
      fourDimWitness.powerSeries 3 ≠ ⊥ := by
  have h2 : ∀ v ∈ fourDimWitness.powerSeries 2, v 0 = 0 := by
    rw [HomSplitAlgebra.powerSeries_add_two]
    intro v hv
    have hle : (⨆ i : Fin 1, fourDimWitness.diamond (fourDimWitness.powerSeries (i.1 + 1))
        (fourDimWitness.powerSeries (1 - i.1))) ≤
        LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 4 ↦ ℚ) 0) := by
      refine iSup_le fun i ↦ ?_
      fin_cases i
      rw [HomSplitAlgebra.powerSeries_one, HomSplitAlgebra.diamond_le]
      constructor <;> intro x _ y _ <;>
        simp [fourDimWitness_succ_apply, fourDimWitness_prec_apply]
    exact hle hv
  have h3 : ∀ v ∈ fourDimWitness.powerSeries 3, v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 := by
    rw [HomSplitAlgebra.powerSeries_add_two]
    intro v hv
    have hle : (⨆ i : Fin 2, fourDimWitness.diamond (fourDimWitness.powerSeries (i.1 + 1))
        (fourDimWitness.powerSeries (2 - i.1))) ≤
        LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 4 ↦ ℚ) 0) ⊓
        LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 4 ↦ ℚ) 1) ⊓
        LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 4 ↦ ℚ) 2) := by
      refine iSup_le fun i ↦ ?_
      rw [HomSplitAlgebra.diamond_le]
      fin_cases i
      · constructor <;> intro x _ y hy <;>
          simp [fourDimWitness_succ_apply, fourDimWitness_prec_apply, h2 y hy]
      · constructor <;> intro x hx y _ <;>
          simp [fourDimWitness_succ_apply, fourDimWitness_prec_apply, h2 x hx]
    have hm := hle hv
    exact ⟨hm.1.1, hm.1.2, hm.2⟩
  have h4 : fourDimWitness.powerSeries 4 = ⊥ := by
    rw [eq_bot_iff, HomSplitAlgebra.powerSeries_add_two]
    refine iSup_le fun i ↦ ?_
    rw [HomSplitAlgebra.diamond_le]
    fin_cases i
    · constructor <;> intro x _ y hy
      · obtain ⟨hy0, hy1, _⟩ := h3 y hy
        rw [Submodule.mem_bot]; ext k; fin_cases k <;> simp [fourDimWitness_succ_apply, hy0, hy1]
      · obtain ⟨hy0, hy1, _⟩ := h3 y hy
        rw [Submodule.mem_bot]; ext k; fin_cases k <;> simp [fourDimWitness_prec_apply, hy0, hy1]
    · constructor <;> intro x hx y hy
      · rw [Submodule.mem_bot]; ext k
        fin_cases k <;> simp [fourDimWitness_succ_apply, h2 x hx, h2 y hy]
      · rw [Submodule.mem_bot]; ext k
        fin_cases k <;> simp [fourDimWitness_prec_apply, h2 x hx, h2 y hy]
    · constructor <;> intro x hx y _
      · obtain ⟨hx0, hx1, _⟩ := h3 x hx
        rw [Submodule.mem_bot]; ext k; fin_cases k <;> simp [fourDimWitness_succ_apply, hx0, hx1]
      · obtain ⟨hx0, _, hx2⟩ := h3 x hx
        rw [Submodule.mem_bot]; ext k; fin_cases k <;> simp [fourDimWitness_prec_apply, hx0, hx2]
  have hnil : fourDimWitness.IsNilpotent := ⟨4, by decide, h4⟩
  have hne3 : fourDimWitness.powerSeries 3 ≠ ⊥ := by
    have he1 : (![0, 1, 0, 0] : Fin 4 → ℚ) ∈ fourDimWitness.powerSeries 2 := by
      have hs : fourDimWitness.succ ![1, 0, 0, 0] ![1, 0, 0, 0] = (![0, 1, 0, 0] : Fin 4 → ℚ) := by
        ext k; fin_cases k <;> simp [fourDimWitness_succ_apply]
      rw [← hs]
      exact fourDimWitness.diamond_powerSeries_le (g := 1) (h := 1) le_rfl le_rfl
        (HomSplitAlgebra.succ_mem_diamond (by simp) (by simp))
    have hmem : (![0, 0, 0, 1] : Fin 4 → ℚ) ∈ fourDimWitness.powerSeries 3 := by
      have hp : fourDimWitness.prec ![1, 0, 0, 0] ![0, 1, 0, 0] = (![0, 0, 0, 1] : Fin 4 → ℚ) := by
        ext k; fin_cases k <;> simp [fourDimWitness_prec_apply]
      rw [← hp]
      exact fourDimWitness.diamond_powerSeries_le (g := 1) (h := 2) le_rfl (by decide)
        (HomSplitAlgebra.prec_mem_diamond (by simp) he1)
    intro hbot
    rw [hbot, Submodule.mem_bot] at hmem
    have hk := congrFun hmem 3
    simp at hk
  exact ⟨Function.surjective_id, hnil, hnil.succ_and_prec.1, hnil.succ_and_prec.2, hne3⟩

end NilpotencyEquivalence

/-! ### 4. 2-Nilpotent Hom-Rhizaform Algebras -/

section TwoNilpotent

variable {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]

namespace HomSplitAlgebra

/-- A split Hom-algebra `(A, ≺, ≻, α)` is *2-nilpotent* if all eight three-fold products
`(x *₁ y) *₂ α(z)` and `α(x) *₃ (y *₄ z)` with `*₁, *₂, *₃, *₄ ∈ {≻, ≺}` vanish. -/
@[expose] def IsTwoNilpotent (D : HomSplitAlgebra R A) : Prop :=
  ∀ x y z : A,
    D.succ (D.succ x y) (D.twist z) = 0 ∧
    D.succ (D.prec x y) (D.twist z) = 0 ∧
    D.prec (D.succ x y) (D.twist z) = 0 ∧
    D.prec (D.prec x y) (D.twist z) = 0 ∧
    D.succ (D.twist x) (D.succ y z) = 0 ∧
    D.succ (D.twist x) (D.prec y z) = 0 ∧
    D.prec (D.twist x) (D.succ y z) = 0 ∧
    D.prec (D.twist x) (D.prec y z) = 0

theorem isTwoNilpotent_def (D : HomSplitAlgebra R A) :
    D.IsTwoNilpotent = (∀ x y z : A,
      D.succ (D.succ x y) (D.twist z) = 0 ∧ D.succ (D.prec x y) (D.twist z) = 0 ∧
      D.prec (D.succ x y) (D.twist z) = 0 ∧ D.prec (D.prec x y) (D.twist z) = 0 ∧
      D.succ (D.twist x) (D.succ y z) = 0 ∧ D.succ (D.twist x) (D.prec y z) = 0 ∧
      D.prec (D.twist x) (D.succ y z) = 0 ∧ D.prec (D.twist x) (D.prec y z) = 0) := rfl

@[simp, grind =]
theorem isTwoNilpotent_iff (D : HomSplitAlgebra R A) :
    D.IsTwoNilpotent ↔ ∀ x y z : A,
      D.succ (D.succ x y) (D.twist z) = 0 ∧ D.succ (D.prec x y) (D.twist z) = 0 ∧
      D.prec (D.succ x y) (D.twist z) = 0 ∧ D.prec (D.prec x y) (D.twist z) = 0 ∧
      D.succ (D.twist x) (D.succ y z) = 0 ∧ D.succ (D.twist x) (D.prec y z) = 0 ∧
      D.prec (D.twist x) (D.succ y z) = 0 ∧ D.prec (D.twist x) (D.prec y z) = 0 := by
  cases D
  exact Iff.rfl

/-- Any (weak) Hom-rhizaform algebra satisfying `x ≻ y + x ≺ y = 0` for all `x, y` is
2-nilpotent. -/
theorem isTwoNilpotent_of_total_eq_zero (D : HomSplitAlgebra R A) [D.IsWeakHomRhizaform]
    (h : ∀ x y : A, D.succ x y + D.prec x y = 0) : D.IsTwoNilpotent := by
  intro x y z
  have hprec_eq : ∀ u v : A, D.prec u v = -D.succ u v := fun u v ↦
    eq_neg_of_add_eq_zero_right (h u v)
  have hsucc_eq : ∀ u v : A, D.succ u v = -D.prec u v := fun u v ↦
    eq_neg_of_add_eq_zero_left (h u v)
  have hRss : D.succ (D.twist x) (D.succ y z) = 0 := by
    have ht := IsWeakHomRhizaform.total_succ (D := D) x y z
    rw [h x y, LinearMap.map_zero₂] at ht
    exact neg_eq_zero.mp ht.symm
  have hLpp : D.prec (D.prec x y) (D.twist z) = 0 := by
    have hp := IsWeakHomRhizaform.prec_total (D := D) x y z
    rw [h y z, map_zero] at hp
    exact neg_eq_zero.mp hp.symm
  have hRps : D.prec (D.twist x) (D.succ y z) = 0 := by
    rw [hprec_eq, hRss, neg_zero]
  have hRpp : D.prec (D.twist x) (D.prec y z) = 0 := by
    rw [hprec_eq y z, map_neg, hRps, neg_zero]
  have hRsp : D.succ (D.twist x) (D.prec y z) = 0 := by
    rw [hprec_eq y z, map_neg, hRss, neg_zero]
  have hLsp : D.prec (D.succ x y) (D.twist z) = 0 := by
    rw [hsucc_eq x y, LinearMap.map_neg₂, hLpp, neg_zero]
  have hLps : D.succ (D.prec x y) (D.twist z) = 0 := by
    rw [hsucc_eq, hLpp, neg_zero]
  have hLss : D.succ (D.succ x y) (D.twist z) = 0 := by
    rw [hsucc_eq, hLsp, neg_zero]
  exact ⟨hLss, hLps, hLsp, hLpp, hRss, hRsp, hRps, hRpp⟩

end HomSplitAlgebra

/-- Nontrivial 2-dimensional multiplicative Hom-rhizaform `ℚ`-algebra (`e₀ ≻ e₀ = e₁`,
`e₀ ≺ e₀ = -e₁`, `α = id`) satisfying `x ≻ y + x ≺ y = 0` and therefore 2-nilpotent. -/
def twoNilpotentWitness : HomSplitAlgebra ℚ (Fin 2 → ℚ) where
  twist := LinearMap.id
  prec :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ![0, -(x 0 * y 0)]
          map_add' := fun y₁ y₂ ↦ by ext i; fin_cases i <;> simp; ring
          map_smul' := fun r y ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by
        ext i; fin_cases i <;> simp; ring
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp [mul_assoc] }
  succ :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ![0, x 0 * y 0]
          map_add' := fun y₁ y₂ ↦ by ext i; fin_cases i <;> simp [mul_add]
          map_smul' := fun r y ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp [add_mul]
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp [mul_assoc] }

instance instIsHomRhizaform_twoNilpotentWitness : twoNilpotentWitness.IsHomRhizaform where
  map_prec _ _ := rfl
  map_succ _ _ := rfl
  total_succ _ _ _ := by ext i; fin_cases i <;> simp [twoNilpotentWitness]
  prec_total _ _ _ := by ext i; fin_cases i <;> simp [twoNilpotentWitness]
  succ_prec _ _ _ := by ext i; fin_cases i <;> simp [twoNilpotentWitness]

theorem twoNilpotentWitness_isTwoNilpotent :
    twoNilpotentWitness.IsTwoNilpotent ∧
      twoNilpotentWitness.succ ![1, 0] ![1, 0] ≠ 0 := by
  refine ⟨twoNilpotentWitness.isTwoNilpotent_of_total_eq_zero (fun x y ↦ ?_), fun h ↦ ?_⟩
  · ext i; fin_cases i <;> simp [twoNilpotentWitness]
  · have h1 := congrFun h 1
    simp [twoNilpotentWitness] at h1

end TwoNilpotent

end Papers.arxiv_2512_06798
