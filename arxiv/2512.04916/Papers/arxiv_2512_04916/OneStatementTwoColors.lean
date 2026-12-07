module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roger Lidón, Darío Martínez, Patrick
   Morris, Miquel Ortega, "Monochromatic products in random integer sets",
   arXiv:2512.04916 (v2), https://arxiv.org/abs/2512.04916v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04916.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The `(1)`-Statement for Two Colors

This module formalizes the two-color `(1)`-statement for monochromatic products in random integer
sets from *Monochromatic products in random integer sets* (`arXiv:2512.04916v2`), proved under
standard Lean axioms: when `n ^ (-1 / 11) = o(p)`, the binomial random subset `[n]_p`
asymptotically almost surely contains a 14-element product-Schur configuration `S_{a,b,c,d}` with
pairwise distinct elements, and is therefore asymptotically almost surely non-degenerate
product-Schur (and hence product-Schur).

## Main declarations

- **Product-Schur pattern**: `schurPattern`, `schurPattern_def`, `mem_schurPattern`,
  `card_schurPattern_le`, `productSchur_schurPattern`, `nondegenProductSchur_schurPattern`.
- **Disjoint power-scale intervals**: `schurDelta`, `schurDelta_def`, `intA`, `intB`, `intAB`,
  `intC`, `intAC`, `intABC`, `intA2BC`, `intA2B2C`, `intD`, `intAD`, `intBD`, `intABD`, `intA2D`,
  `intA2BD`, together with their `_def` lemmas, `schurPattern_mem_intervals`, and
  `eventually_schurIntervals_properties`.
- **Asymptotic `(1)`-statements**: `tendsto_one_exists_schurPattern_intervals`,
  `tendsto_one_exists_schurPattern`, `theorem_1_2_one_nondegen`, `theorem_1_2_one`.

## Source correspondence

Formalizes Section 3 together with the `(1)`-statement of
`\label{thm: 2 col}` and `\label{rem:degenerate}` from `main.tex`
(`arXiv:2512.04916v2`) under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_04916

open Asymptotics Filter MeasureTheory ProbabilityTheory
open scoped Finset Topology

/-! ### 1. The 14-element product-Schur pattern `S_{a,b,c,d}` -/

section SchurPattern

/-- Enumeration of the 14 formal terms of the configuration `S_{a,b,c,d}`. -/
private def schurPatternTerm (a b c d : ℕ) : Fin 14 → ℕ
  | 0 => a
  | 1 => b
  | 2 => a * b
  | 3 => c
  | 4 => a * c
  | 5 => a * b * c
  | 6 => a ^ 2 * b * c
  | 7 => a ^ 2 * b ^ 2 * c
  | 8 => d
  | 9 => a * d
  | 10 => b * d
  | 11 => a * b * d
  | 12 => a ^ 2 * d
  | 13 => a ^ 2 * b * d

/-- The 14-element multiplicative configuration
`S_{a,b,c,d} = {a, b, ab, c, ac, abc, a^2bc, a^2b^2c, d, ad, bd, abd, a^2d, a^2bd}`. -/
def schurPattern (a b c d : ℕ) : Finset ℕ :=
  {a, b, a * b, c, a * c, a * b * c, a ^ 2 * b * c, a ^ 2 * b ^ 2 * c,
    d, a * d, b * d, a * b * d, a ^ 2 * d, a ^ 2 * b * d}

/-- Definitional equality for `schurPattern`. -/
theorem schurPattern_def (a b c d : ℕ) :
    schurPattern a b c d =
      {a, b, a * b, c, a * c, a * b * c, a ^ 2 * b * c, a ^ 2 * b ^ 2 * c,
        d, a * d, b * d, a * b * d, a ^ 2 * d, a ^ 2 * b * d} := by
  rfl

/-- Membership characterization for `schurPattern`. -/
@[simp, grind =]
theorem mem_schurPattern {a b c d x : ℕ} :
    x ∈ schurPattern a b c d ↔
      x = a ∨ x = b ∨ x = a * b ∨ x = c ∨ x = a * c ∨ x = a * b * c ∨
        x = a ^ 2 * b * c ∨ x = a ^ 2 * b ^ 2 * c ∨ x = d ∨ x = a * d ∨
        x = b * d ∨ x = a * b * d ∨ x = a ^ 2 * d ∨ x = a ^ 2 * b * d := by
  simp [schurPattern]

private lemma schurPattern_eq_image_univ (a b c d : ℕ) :
    schurPattern a b c d = Finset.univ.image (schurPatternTerm a b c d) := by
  ext x
  simp only [mem_schurPattern, Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ,
    IsEmpty.exists_iff, or_false, schurPatternTerm]
  tauto

/-- The configuration `schurPattern a b c d` has at most `14` elements. -/
theorem card_schurPattern_le (a b c d : ℕ) : #(schurPattern a b c d) ≤ 14 := by
  rw [schurPattern_eq_image_univ]
  exact Finset.card_image_le.trans_eq (by simp)

private lemma injective_schurPatternTerm_iff_card_eq (a b c d : ℕ) :
    Function.Injective (schurPatternTerm a b c d) ↔ #(schurPattern a b c d) = 14 := by
  rw [schurPattern_eq_image_univ]
  have hcard : #(Finset.univ : Finset (Fin 14)) = 14 := Finset.card_fin 14
  refine ⟨fun hinj ↦ ?_, fun h ↦ ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, hcard]
  · have himg : #(Finset.univ.image (schurPatternTerm a b c d)) =
        #(Finset.univ : Finset (Fin 14)) := h.trans hcard.symm
    rw [Finset.card_image_iff] at himg
    exact fun x y hxy ↦ himg (Finset.mem_univ x) (Finset.mem_univ y) hxy

private lemma not_mono_fin2 {c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 : Fin 2} (hc0 : c0 = 0)
    (h_ab : ¬ (c0 = c1 ∧ c1 = c2)) (h_ac : ¬ (c0 = c3 ∧ c3 = c4))
    (h_ab_ac : ¬ (c2 = c4 ∧ c4 = c6)) (h_a_abc : ¬ (c0 = c5 ∧ c5 = c6))
    (h_abc_ab : ¬ (c5 = c2 ∧ c2 = c7)) (h_b_a2bc : ¬ (c1 = c6 ∧ c6 = c7))
    (h_ab_c : ¬ (c2 = c3 ∧ c3 = c5)) (h_b_ac : ¬ (c1 = c4 ∧ c4 = c5))
    (h_ad : ¬ (c0 = c8 ∧ c8 = c9)) (h_ab_d : ¬ (c2 = c8 ∧ c8 = c11))
    (h_b_ad : ¬ (c1 = c9 ∧ c9 = c11)) (h_bd : ¬ (c1 = c8 ∧ c8 = c10))
    (h_a_ad : ¬ (c0 = c9 ∧ c9 = c12)) (h_a2d_b : ¬ (c12 = c1 ∧ c1 = c13))
    (h_ab_ad : ¬ (c2 = c9 ∧ c9 = c13)) (h_a_bd : ¬ (c0 = c10 ∧ c10 = c11))
    (h_a_abd : ¬ (c0 = c11 ∧ c11 = c13)) : False := by
  subst hc0
  fin_cases c1
  · fin_cases c3
    · fin_cases c2
      · exact h_ab ⟨rfl, rfl⟩
      · fin_cases c4
        · exact h_ac ⟨rfl, rfl⟩
        · fin_cases c6
          · fin_cases c5
            · exact h_a_abc ⟨rfl, rfl⟩
            · fin_cases c7 <;> [exact h_b_a2bc ⟨rfl, rfl⟩; exact h_abc_ab ⟨rfl, rfl⟩]
          · exact h_ab_ac ⟨rfl, rfl⟩
    · fin_cases c2
      · exact h_ab ⟨rfl, rfl⟩
      · fin_cases c5
        · fin_cases c6
          · exact h_a_abc ⟨rfl, rfl⟩
          · fin_cases c4 <;> [exact h_b_ac ⟨rfl, rfl⟩; exact h_ab_ac ⟨rfl, rfl⟩]
        · exact h_ab_c ⟨rfl, rfl⟩
  · fin_cases c2 <;> fin_cases c8
    · fin_cases c9
      · exact h_ad ⟨rfl, rfl⟩
      · fin_cases c11 <;> [exact h_ab_d ⟨rfl, rfl⟩; exact h_b_ad ⟨rfl, rfl⟩]
    · fin_cases c9
      · fin_cases c12
        · exact h_a_ad ⟨rfl, rfl⟩
        · fin_cases c13 <;> [exact h_ab_ad ⟨rfl, rfl⟩; exact h_a2d_b ⟨rfl, rfl⟩]
      · fin_cases c10
        · fin_cases c11 <;> [exact h_a_bd ⟨rfl, rfl⟩; exact h_b_ad ⟨rfl, rfl⟩]
        · exact h_bd ⟨rfl, rfl⟩
    · fin_cases c9
      · exact h_ad ⟨rfl, rfl⟩
      · fin_cases c11
        · fin_cases c13 <;> [exact h_a_abd ⟨rfl, rfl⟩; exact h_ab_ad ⟨rfl, rfl⟩]
        · exact h_b_ad ⟨rfl, rfl⟩
    · fin_cases c10
      · fin_cases c11 <;> [exact h_a_bd ⟨rfl, rfl⟩; exact h_ab_d ⟨rfl, rfl⟩]
      · exact h_bd ⟨rfl, rfl⟩

private lemma not_productFree_schurPattern_of_zero {a b c d : ℕ} {χ : ℕ → Fin 2}
    (ha0 : χ a = 0)
    (hfree : ∀ i j k : Fin 14, i ≠ j →
      schurPatternTerm a b c d i * schurPatternTerm a b c d j = schurPatternTerm a b c d k →
      χ (schurPatternTerm a b c d i) = χ (schurPatternTerm a b c d j) →
      χ (schurPatternTerm a b c d j) ≠ χ (schurPatternTerm a b c d k)) :
    False := by
  have bad (i j k : Fin 14) (hij : i ≠ j)
      (hmul : schurPatternTerm a b c d i * schurPatternTerm a b c d j =
        schurPatternTerm a b c d k) :
      ¬ (χ (schurPatternTerm a b c d i) = χ (schurPatternTerm a b c d j) ∧
        χ (schurPatternTerm a b c d j) = χ (schurPatternTerm a b c d k)) :=
    fun ⟨h1, h2⟩ ↦ hfree i j k hij hmul h1 h2
  exact not_mono_fin2 ha0
    (bad 0 1 2 (by decide) (by dsimp [schurPatternTerm]))
    (bad 0 3 4 (by decide) (by dsimp [schurPatternTerm]))
    (bad 2 4 6 (by decide) (by dsimp [schurPatternTerm]; ring))
    (bad 0 5 6 (by decide) (by dsimp [schurPatternTerm]; ring))
    (bad 5 2 7 (by decide) (by dsimp [schurPatternTerm]; ring))
    (bad 1 6 7 (by decide) (by dsimp [schurPatternTerm]; ring))
    (bad 2 3 5 (by decide) (by dsimp [schurPatternTerm]))
    (bad 1 4 5 (by decide) (by dsimp [schurPatternTerm]; ring))
    (bad 0 8 9 (by decide) (by dsimp [schurPatternTerm]))
    (bad 2 8 11 (by decide) (by dsimp [schurPatternTerm]))
    (bad 1 9 11 (by decide) (by dsimp [schurPatternTerm]; ring))
    (bad 1 8 10 (by decide) (by dsimp [schurPatternTerm]))
    (bad 0 9 12 (by decide) (by dsimp [schurPatternTerm]; ring))
    (bad 12 1 13 (by decide) (by dsimp [schurPatternTerm]; ring))
    (bad 2 9 13 (by decide) (by dsimp [schurPatternTerm]; ring))
    (bad 0 10 11 (by decide) (by dsimp [schurPatternTerm]; ring))
    (bad 0 11 13 (by decide) (by dsimp [schurPatternTerm]; ring))

private lemma exists_distinct_indices_monochromatic (a b c d : ℕ) (χ : ℕ → Fin 2) :
    ∃ i j k : Fin 14, i ≠ j ∧
      schurPatternTerm a b c d i * schurPatternTerm a b c d j = schurPatternTerm a b c d k ∧
      χ (schurPatternTerm a b c d i) = χ (schurPatternTerm a b c d j) ∧
      χ (schurPatternTerm a b c d j) = χ (schurPatternTerm a b c d k) := by
  by_contra! hfree
  rcases Fin.exists_fin_two.mp ⟨χ a, rfl⟩ with ha0 | ha1
  · exact not_productFree_schurPattern_of_zero (a := a) (b := b) (c := c) (d := d) ha0 hfree
  · let σ : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
    refine not_productFree_schurPattern_of_zero (a := a) (b := b) (c := c) (d := d) (χ := σ ∘ χ)
      ?_ fun i j k hij hmul h1 h2 ↦ hfree i j k hij hmul (σ.injective h1) (σ.injective h2)
    change σ (χ a) = 0
    rw [ha1]
    decide

/-- For any natural numbers `a, b, c, d`, the configuration `schurPattern a b c d` is two-color
product-Schur. -/
theorem productSchur_schurPattern (a b c d : ℕ) :
    ProductSchur (schurPattern a b c d : Set ℕ) := by
  change IsProductSchur (schurPattern a b c d : Set ℕ) 2
  rw [isProductSchur_iff]
  intro χ
  obtain ⟨i, j, k, -, hmul, h1, h2⟩ := exists_distinct_indices_monochromatic a b c d χ
  have hmem (m : Fin 14) : schurPatternTerm a b c d m ∈ (schurPattern a b c d : Set ℕ) := by
    rw [schurPattern_eq_image_univ]
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ m))
  exact ⟨_, hmem i, _, hmem j, _, hmem k, hmul, h1, h2⟩

/-- Whenever all `14` formal terms of `schurPattern a b c d` are pairwise distinct (equivalently,
`#(schurPattern a b c d) = 14`), `schurPattern a b c d` is non-degenerate two-color
product-Schur. -/
theorem nondegenProductSchur_schurPattern {a b c d : ℕ}
    (hcard : #(schurPattern a b c d) = 14) :
    NondegenProductSchur (schurPattern a b c d : Set ℕ) := by
  have hinj := (injective_schurPatternTerm_iff_card_eq a b c d).mpr hcard
  change IsNondegenProductSchur (schurPattern a b c d : Set ℕ) 2
  rw [isNondegenProductSchur_iff]
  intro χ
  obtain ⟨i, j, k, hij, hmul, h1, h2⟩ := exists_distinct_indices_monochromatic a b c d χ
  have hmem (m : Fin 14) : schurPatternTerm a b c d m ∈ (schurPattern a b c d : Set ℕ) := by
    rw [schurPattern_eq_image_univ]
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ m))
  exact ⟨_, hmem i, _, hmem j, _, hmem k, hinj.ne hij, hmul, h1, h2⟩

end SchurPattern

/-! ### 2. The 14 disjoint power-scale intervals -/

section DisjointIntervals

/-- Width parameter `δ = 1 / 1000` (`10 ^ (-3)`) separating the 14 power-scale intervals. -/
noncomputable def schurDelta : ℝ := 1 / 1000

/-- Definitional equality for `schurDelta`. -/
theorem schurDelta_def : schurDelta = 1 / 1000 := by rfl

/-- Interval `A = [⌈(1 - δ) n^(1/11)⌉, ⌊n^(1/11)⌋]`. -/
noncomputable def intA (n : ℕ) : Finset ℕ :=
  Finset.Icc ⌈(1 - schurDelta) * (n : ℝ) ^ (1 / 11 : ℝ)⌉₊ ⌊(n : ℝ) ^ (1 / 11 : ℝ)⌋₊

/-- Definitional equality for `intA`. -/
theorem intA_def (n : ℕ) :
    intA n =
      Finset.Icc ⌈(1 - schurDelta) * (n : ℝ) ^ (1 / 11 : ℝ)⌉₊ ⌊(n : ℝ) ^ (1 / 11 : ℝ)⌋₊ := by
  rfl

/-- Interval `B = [⌈(1 - δ) n^(2/11) / 2⌉, ⌊n^(2/11) / 2⌋]`. -/
noncomputable def intB (n : ℕ) : Finset ℕ :=
  Finset.Icc ⌈(1 - schurDelta) * (n : ℝ) ^ (2 / 11 : ℝ) / 2⌉₊ ⌊(n : ℝ) ^ (2 / 11 : ℝ) / 2⌋₊

/-- Definitional equality for `intB`. -/
theorem intB_def (n : ℕ) :
    intB n = Finset.Icc ⌈(1 - schurDelta) * (n : ℝ) ^ (2 / 11 : ℝ) / 2⌉₊
      ⌊(n : ℝ) ^ (2 / 11 : ℝ) / 2⌋₊ := by
  rfl

/-- Interval `I_{ab} = [⌈(1 - 2δ) n^(3/11) / 2⌉, ⌊n^(3/11) / 2⌋]`. -/
noncomputable def intAB (n : ℕ) : Finset ℕ :=
  Finset.Icc ⌈(1 - 2 * schurDelta) * (n : ℝ) ^ (3 / 11 : ℝ) / 2⌉₊
    ⌊(n : ℝ) ^ (3 / 11 : ℝ) / 2⌋₊

/-- Definitional equality for `intAB`. -/
theorem intAB_def (n : ℕ) :
    intAB n = Finset.Icc ⌈(1 - 2 * schurDelta) * (n : ℝ) ^ (3 / 11 : ℝ) / 2⌉₊
      ⌊(n : ℝ) ^ (3 / 11 : ℝ) / 2⌋₊ := by
  rfl

/-- Interval `C = [⌈(1 - δ) n^(5/11)⌉, ⌊n^(5/11)⌋]`. -/
noncomputable def intC (n : ℕ) : Finset ℕ :=
  Finset.Icc ⌈(1 - schurDelta) * (n : ℝ) ^ (5 / 11 : ℝ)⌉₊ ⌊(n : ℝ) ^ (5 / 11 : ℝ)⌋₊

/-- Definitional equality for `intC`. -/
theorem intC_def (n : ℕ) :
    intC n =
      Finset.Icc ⌈(1 - schurDelta) * (n : ℝ) ^ (5 / 11 : ℝ)⌉₊ ⌊(n : ℝ) ^ (5 / 11 : ℝ)⌋₊ := by
  rfl

/-- Interval `I_{ac} = [⌈(1 - 2δ) n^(6/11)⌉, ⌊n^(6/11)⌋]`. -/
noncomputable def intAC (n : ℕ) : Finset ℕ :=
  Finset.Icc ⌈(1 - 2 * schurDelta) * (n : ℝ) ^ (6 / 11 : ℝ)⌉₊ ⌊(n : ℝ) ^ (6 / 11 : ℝ)⌋₊

/-- Definitional equality for `intAC`. -/
theorem intAC_def (n : ℕ) :
    intAC n = Finset.Icc ⌈(1 - 2 * schurDelta) * (n : ℝ) ^ (6 / 11 : ℝ)⌉₊
      ⌊(n : ℝ) ^ (6 / 11 : ℝ)⌋₊ := by
  rfl

/-- Interval `I_{abc} = [⌈(1 - 3δ) n^(8/11) / 2⌉, ⌊n^(8/11) / 2⌋]`. -/
noncomputable def intABC (n : ℕ) : Finset ℕ :=
  Finset.Icc ⌈(1 - 3 * schurDelta) * (n : ℝ) ^ (8 / 11 : ℝ) / 2⌉₊
    ⌊(n : ℝ) ^ (8 / 11 : ℝ) / 2⌋₊

/-- Definitional equality for `intABC`. -/
theorem intABC_def (n : ℕ) :
    intABC n = Finset.Icc ⌈(1 - 3 * schurDelta) * (n : ℝ) ^ (8 / 11 : ℝ) / 2⌉₊
      ⌊(n : ℝ) ^ (8 / 11 : ℝ) / 2⌋₊ := by
  rfl

/-- Interval `I_{a^2bc} = [⌈(1 - 4δ) n^(9/11) / 2⌉, ⌊n^(9/11) / 2⌋]`. -/
noncomputable def intA2BC (n : ℕ) : Finset ℕ :=
  Finset.Icc ⌈(1 - 4 * schurDelta) * (n : ℝ) ^ (9 / 11 : ℝ) / 2⌉₊
    ⌊(n : ℝ) ^ (9 / 11 : ℝ) / 2⌋₊

/-- Definitional equality for `intA2BC`. -/
theorem intA2BC_def (n : ℕ) :
    intA2BC n = Finset.Icc ⌈(1 - 4 * schurDelta) * (n : ℝ) ^ (9 / 11 : ℝ) / 2⌉₊
      ⌊(n : ℝ) ^ (9 / 11 : ℝ) / 2⌋₊ := by
  rfl

/-- Interval `I_{a^2b^2c} = [⌈(1 - 5δ) n / 4⌉, ⌊n / 4⌋]`. -/
noncomputable def intA2B2C (n : ℕ) : Finset ℕ :=
  Finset.Icc ⌈(1 - 5 * schurDelta) * (n : ℝ) / 4⌉₊ ⌊(n : ℝ) / 4⌋₊

/-- Definitional equality for `intA2B2C`. -/
theorem intA2B2C_def (n : ℕ) :
    intA2B2C n = Finset.Icc ⌈(1 - 5 * schurDelta) * (n : ℝ) / 4⌉₊ ⌊(n : ℝ) / 4⌋₊ := by
  rfl

/-- Interval `D = [⌈(1 - δ) n^(7/11) / 3⌉, ⌊n^(7/11) / 3⌋]`. -/
noncomputable def intD (n : ℕ) : Finset ℕ :=
  Finset.Icc ⌈(1 - schurDelta) * (n : ℝ) ^ (7 / 11 : ℝ) / 3⌉₊ ⌊(n : ℝ) ^ (7 / 11 : ℝ) / 3⌋₊

/-- Definitional equality for `intD`. -/
theorem intD_def (n : ℕ) :
    intD n = Finset.Icc ⌈(1 - schurDelta) * (n : ℝ) ^ (7 / 11 : ℝ) / 3⌉₊
      ⌊(n : ℝ) ^ (7 / 11 : ℝ) / 3⌋₊ := by
  rfl

/-- Interval `I_{ad} = [⌈(1 - 2δ) n^(8/11) / 3⌉, ⌊n^(8/11) / 3⌋]`. -/
noncomputable def intAD (n : ℕ) : Finset ℕ :=
  Finset.Icc ⌈(1 - 2 * schurDelta) * (n : ℝ) ^ (8 / 11 : ℝ) / 3⌉₊
    ⌊(n : ℝ) ^ (8 / 11 : ℝ) / 3⌋₊

/-- Definitional equality for `intAD`. -/
theorem intAD_def (n : ℕ) :
    intAD n = Finset.Icc ⌈(1 - 2 * schurDelta) * (n : ℝ) ^ (8 / 11 : ℝ) / 3⌉₊
      ⌊(n : ℝ) ^ (8 / 11 : ℝ) / 3⌋₊ := by
  rfl

/-- Interval `I_{bd} = [⌈(1 - 2δ) n^(9/11) / 6⌉, ⌊n^(9/11) / 6⌋]`. -/
noncomputable def intBD (n : ℕ) : Finset ℕ :=
  Finset.Icc ⌈(1 - 2 * schurDelta) * (n : ℝ) ^ (9 / 11 : ℝ) / 6⌉₊
    ⌊(n : ℝ) ^ (9 / 11 : ℝ) / 6⌋₊

/-- Definitional equality for `intBD`. -/
theorem intBD_def (n : ℕ) :
    intBD n = Finset.Icc ⌈(1 - 2 * schurDelta) * (n : ℝ) ^ (9 / 11 : ℝ) / 6⌉₊
      ⌊(n : ℝ) ^ (9 / 11 : ℝ) / 6⌋₊ := by
  rfl

/-- Interval `I_{abd} = [⌈(1 - 3δ) n^(10/11) / 6⌉, ⌊n^(10/11) / 6⌋]`. -/
noncomputable def intABD (n : ℕ) : Finset ℕ :=
  Finset.Icc ⌈(1 - 3 * schurDelta) * (n : ℝ) ^ (10 / 11 : ℝ) / 6⌉₊
    ⌊(n : ℝ) ^ (10 / 11 : ℝ) / 6⌋₊

/-- Definitional equality for `intABD`. -/
theorem intABD_def (n : ℕ) :
    intABD n = Finset.Icc ⌈(1 - 3 * schurDelta) * (n : ℝ) ^ (10 / 11 : ℝ) / 6⌉₊
      ⌊(n : ℝ) ^ (10 / 11 : ℝ) / 6⌋₊ := by
  rfl

/-- Interval `I_{a^2d} = [⌈(1 - 3δ) n^(9/11) / 3⌉, ⌊n^(9/11) / 3⌋]`. -/
noncomputable def intA2D (n : ℕ) : Finset ℕ :=
  Finset.Icc ⌈(1 - 3 * schurDelta) * (n : ℝ) ^ (9 / 11 : ℝ) / 3⌉₊
    ⌊(n : ℝ) ^ (9 / 11 : ℝ) / 3⌋₊

/-- Definitional equality for `intA2D`. -/
theorem intA2D_def (n : ℕ) :
    intA2D n = Finset.Icc ⌈(1 - 3 * schurDelta) * (n : ℝ) ^ (9 / 11 : ℝ) / 3⌉₊
      ⌊(n : ℝ) ^ (9 / 11 : ℝ) / 3⌋₊ := by
  rfl

/-- Interval `I_{a^2bd} = [⌈(1 - 4δ) n / 6⌉, ⌊n / 6⌋]`. -/
noncomputable def intA2BD (n : ℕ) : Finset ℕ :=
  Finset.Icc ⌈(1 - 4 * schurDelta) * (n : ℝ) / 6⌉₊ ⌊(n : ℝ) / 6⌋₊

/-- Definitional equality for `intA2BD`. -/
theorem intA2BD_def (n : ℕ) :
    intA2BD n = Finset.Icc ⌈(1 - 4 * schurDelta) * (n : ℝ) / 6⌉₊ ⌊(n : ℝ) / 6⌋₊ := by
  rfl

private noncomputable def realIcc (L U : ℝ) : Finset ℕ :=
  Finset.Icc ⌈L⌉₊ ⌊U⌋₊

private lemma mem_realIcc {L U : ℝ} (hU : 0 ≤ U) {x : ℕ} :
    x ∈ realIcc L U ↔ L ≤ (x : ℝ) ∧ (x : ℝ) ≤ U := by
  rw [realIcc, Finset.mem_Icc, Nat.ceil_le, Nat.le_floor_iff hU]

private lemma disjoint_realIcc {L₁ U₁ L₂ U₂ : ℝ} (hU₁ : 0 ≤ U₁) (hlt : U₁ < L₂) :
    Disjoint (realIcc L₁ U₁) (realIcc L₂ U₂) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  have h1 := ((mem_realIcc hU₁).mp hx1).2
  have h2 := Nat.ceil_le.mp (Finset.mem_Icc.mp hx2).1
  linarith

private lemma realIcc_subset_Icc_one {L U : ℝ} {n : ℕ} (hL : 1 ≤ L) (hU : U ≤ (n : ℝ)) :
    realIcc L U ⊆ Finset.Icc 1 n := by
  intro x hx
  have hx' := Finset.mem_Icc.mp hx
  have hL_le : L ≤ (x : ℝ) := Nat.ceil_le.mp hx'.1
  have h1 : (1 : ℝ) ≤ (x : ℝ) := hL.trans hL_le
  have hx_ge1 : 1 ≤ x := by exact_mod_cast h1
  have hU0 : 0 ≤ U := by
    by_contra! hUneg
    rw [Nat.floor_of_nonpos hUneg.le] at hx'
    omega
  have hx_le_U : (x : ℝ) ≤ U := (Nat.le_floor_iff hU0).mp hx'.2
  have h2 : (x : ℝ) ≤ (n : ℝ) := hx_le_U.trans hU
  exact Finset.mem_Icc.mpr ⟨hx_ge1, by exact_mod_cast h2⟩

private lemma card_realIcc_ge {L U : ℝ} (hL : 0 ≤ L) (hd : 2 ≤ U - L) :
    (U - L) / 2 ≤ (#(realIcc L U) : ℝ) := by
  have hceil : (⌈L⌉₊ : ℝ) < L + 1 := Nat.ceil_lt_add_one hL
  have hfloor : U - 1 < (⌊U⌋₊ : ℝ) := Nat.sub_one_lt_floor U
  have hle_real : (⌈L⌉₊ : ℝ) < (⌊U⌋₊ : ℝ) := by linarith
  have hle : ⌈L⌉₊ ≤ ⌊U⌋₊ := Nat.cast_le.mp hle_real.le
  have hcard : #(realIcc L U) = ⌊U⌋₊ + 1 - ⌈L⌉₊ := Nat.card_Icc ⌈L⌉₊ ⌊U⌋₊
  rw [hcard, Nat.cast_sub (by omega : ⌈L⌉₊ ≤ ⌊U⌋₊ + 1), Nat.cast_add, Nat.cast_one]
  linarith

private noncomputable def patternInterval (n : ℕ) : Fin 14 → Finset ℕ
  | 0 => intA n
  | 1 => intB n
  | 2 => intAB n
  | 3 => intC n
  | 4 => intAC n
  | 5 => intABC n
  | 6 => intA2BC n
  | 7 => intA2B2C n
  | 8 => intD n
  | 9 => intAD n
  | 10 => intBD n
  | 11 => intABD n
  | 12 => intA2D n
  | 13 => intA2BD n

private noncomputable def lowCoeff : Fin 14 → ℝ
  | 0 => 1 - schurDelta
  | 1 => (1 - schurDelta) / 2
  | 2 => (1 - 2 * schurDelta) / 2
  | 3 => 1 - schurDelta
  | 4 => 1 - 2 * schurDelta
  | 5 => (1 - 3 * schurDelta) / 2
  | 6 => (1 - 4 * schurDelta) / 2
  | 7 => (1 - 5 * schurDelta) / 4
  | 8 => (1 - schurDelta) / 3
  | 9 => (1 - 2 * schurDelta) / 3
  | 10 => (1 - 2 * schurDelta) / 6
  | 11 => (1 - 3 * schurDelta) / 6
  | 12 => (1 - 3 * schurDelta) / 3
  | 13 => (1 - 4 * schurDelta) / 6

private noncomputable def highCoeff : Fin 14 → ℝ
  | 0 => 1
  | 1 => 1 / 2
  | 2 => 1 / 2
  | 3 => 1
  | 4 => 1
  | 5 => 1 / 2
  | 6 => 1 / 2
  | 7 => 1 / 4
  | 8 => 1 / 3
  | 9 => 1 / 3
  | 10 => 1 / 6
  | 11 => 1 / 6
  | 12 => 1 / 3
  | 13 => 1 / 6

private noncomputable def expCoeff : Fin 14 → ℝ
  | 0 => 1 / 11
  | 1 => 2 / 11
  | 2 => 3 / 11
  | 3 => 5 / 11
  | 4 => 6 / 11
  | 5 => 8 / 11
  | 6 => 9 / 11
  | 7 => 1
  | 8 => 7 / 11
  | 9 => 8 / 11
  | 10 => 9 / 11
  | 11 => 10 / 11
  | 12 => 9 / 11
  | 13 => 1

private lemma patternInterval_eq_realIcc (n : ℕ) (i : Fin 14) :
    patternInterval n i =
      realIcc (lowCoeff i * (n : ℝ) ^ expCoeff i) (highCoeff i * (n : ℝ) ^ expCoeff i) := by
  fin_cases i <;>
    simp only [patternInterval, lowCoeff, highCoeff, expCoeff, realIcc, intA, intB, intAB, intC,
      intAC, intABC, intA2BC, intA2B2C, intD, intAD, intBD, intABD, intA2D, intA2BD,
      Real.rpow_one] <;>
    congr 2 <;> ring

private lemma lowCoeff_pos (i : Fin 14) : 0 < lowCoeff i := by
  fin_cases i <;> norm_num [lowCoeff, schurDelta]

private lemma lowCoeff_lt_highCoeff (i : Fin 14) : lowCoeff i < highCoeff i := by
  fin_cases i <;> norm_num [lowCoeff, highCoeff, schurDelta]

private lemma highCoeff_pos (i : Fin 14) : 0 < highCoeff i :=
  (lowCoeff_pos i).trans (lowCoeff_lt_highCoeff i)

private def sortedIdx : Fin 14 → Fin 14 :=
  ![0, 1, 2, 3, 4, 8, 9, 5, 10, 12, 6, 11, 13, 7]

private lemma sortedIdx_bijective : Function.Bijective sortedIdx := by
  decide

private lemma sortedIdx_step (k : Fin 13) :
    expCoeff (sortedIdx k.castSucc) < expCoeff (sortedIdx k.succ) ∨
      (expCoeff (sortedIdx k.castSucc) = expCoeff (sortedIdx k.succ) ∧
        highCoeff (sortedIdx k.castSucc) < lowCoeff (sortedIdx k.succ)) := by
  fin_cases k <;> norm_num [sortedIdx, expCoeff, highCoeff, lowCoeff, schurDelta]

private lemma eventually_mul_rpow_lt {β α γ₁ γ₂ : ℝ} (_hβ : 0 < β) (hα : 0 < α)
    (h : γ₁ < γ₂ ∨ (γ₁ = γ₂ ∧ β < α)) :
    ∀ᶠ n : ℕ in atTop, β * (n : ℝ) ^ γ₁ < α * (n : ℝ) ^ γ₂ := by
  rcases h with hlt | ⟨rfl, hlt⟩
  · have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (γ₂ - γ₁)) atTop atTop :=
      (tendsto_rpow_atTop (sub_pos.mpr hlt)).comp tendsto_natCast_atTop_atTop
    filter_upwards [htend.eventually (eventually_gt_atTop (β / α)),
      eventually_ge_atTop 1] with n hn h1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast h1
    have hrpow_pos : 0 < (n : ℝ) ^ γ₁ := Real.rpow_pos_of_pos hn_pos γ₁
    have hmul : β < α * (n : ℝ) ^ (γ₂ - γ₁) := by
      rw [mul_comm]
      exact (div_lt_iff₀ hα).mp hn
    calc
      β * (n : ℝ) ^ γ₁ < α * (n : ℝ) ^ (γ₂ - γ₁) * (n : ℝ) ^ γ₁ :=
        mul_lt_mul_of_pos_right hmul hrpow_pos
      _ = α * ((n : ℝ) ^ (γ₂ - γ₁) * (n : ℝ) ^ γ₁) := by ring
      _ = α * (n : ℝ) ^ γ₂ := by
        rw [← Real.rpow_add hn_pos]
        ring_nf
  · filter_upwards [eventually_ge_atTop 1] with n h1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast h1
    exact mul_lt_mul_of_pos_right hlt (Real.rpow_pos_of_pos hn_pos γ₁)

private lemma eventually_sorted_bounds :
    ∀ᶠ n : ℕ in atTop,
      1 ≤ lowCoeff (sortedIdx 0) * (n : ℝ) ^ expCoeff (sortedIdx 0) ∧
      highCoeff (sortedIdx 13) * (n : ℝ) ^ expCoeff (sortedIdx 13) ≤ (n : ℝ) ∧
      ∀ i j : Fin 14, i < j →
        highCoeff (sortedIdx i) * (n : ℝ) ^ expCoeff (sortedIdx i) <
          lowCoeff (sortedIdx j) * (n : ℝ) ^ expCoeff (sortedIdx j) := by
  have hsteps : ∀ᶠ n : ℕ in atTop, ∀ k : Fin 13,
      highCoeff (sortedIdx k.castSucc) * (n : ℝ) ^ expCoeff (sortedIdx k.castSucc) <
        lowCoeff (sortedIdx k.succ) * (n : ℝ) ^ expCoeff (sortedIdx k.succ) :=
    eventually_all.mpr fun k ↦ eventually_mul_rpow_lt (highCoeff_pos _) (lowCoeff_pos _)
      (sortedIdx_step k)
  have hlow0 : Tendsto (fun n : ℕ ↦ lowCoeff (sortedIdx 0) * (n : ℝ) ^ expCoeff (sortedIdx 0))
      atTop atTop := by
    refine Tendsto.const_mul_atTop (lowCoeff_pos _) ?_
    exact (tendsto_rpow_atTop (by norm_num [sortedIdx, expCoeff])).comp tendsto_natCast_atTop_atTop
  filter_upwards [hsteps, hlow0.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 1] with n hstep h0 h1
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  refine ⟨h0, ?_, ?_⟩
  · have hexp : expCoeff (sortedIdx 13) = 1 := rfl
    have hcoeff : highCoeff (sortedIdx 13) = 1 / 4 := rfl
    rw [hexp, hcoeff, Real.rpow_one]
    linarith
  · intro i j hij
    have hmono : ∀ d : ℕ, ∀ m : ℕ, (hm : m + d + 1 < 14) →
        highCoeff (sortedIdx ⟨m, by omega⟩) * (n : ℝ) ^ expCoeff (sortedIdx ⟨m, by omega⟩) <
          lowCoeff (sortedIdx ⟨m + d + 1, by omega⟩) *
            (n : ℝ) ^ expCoeff (sortedIdx ⟨m + d + 1, by omega⟩) := by
      intro d
      induction d with
      | zero =>
        intro m hm
        exact hstep ⟨m, by omega⟩
      | succ d ih =>
        intro m hm
        have h1_lt := ih m (by omega)
        have hmid_le : lowCoeff (sortedIdx ⟨m + d + 1, by omega⟩) *
            (n : ℝ) ^ expCoeff (sortedIdx ⟨m + d + 1, by omega⟩) ≤
            highCoeff (sortedIdx ⟨m + d + 1, by omega⟩) *
              (n : ℝ) ^ expCoeff (sortedIdx ⟨m + d + 1, by omega⟩) :=
          mul_le_mul_of_nonneg_right (lowCoeff_lt_highCoeff _).le (Real.rpow_nonneg hn_nonneg _)
        have h2_lt := hstep ⟨m + d + 1, by omega⟩
        exact (h1_lt.trans_le hmid_le).trans h2_lt
    have hlt_val : i.val < j.val := hij
    have hj_lt : j.val < 14 := j.isLt
    have heq_j : j = ⟨i.val + (j.val - i.val - 1) + 1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [heq_j]
    exact hmono (j.val - i.val - 1) i.val (by omega)

private lemma eventually_intervals_disjoint_and_subset :
    ∀ᶠ n : ℕ in atTop,
      (∀ i : Fin 14, patternInterval n i ⊆ Finset.Icc 1 n) ∧
      (Set.univ : Set (Fin 14)).PairwiseDisjoint (patternInterval n) := by
  filter_upwards [eventually_sorted_bounds] with n ⟨h0, h13, hlt⟩
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hmid (m : Fin 14) :
      lowCoeff m * (n : ℝ) ^ expCoeff m ≤ highCoeff m * (n : ℝ) ^ expCoeff m :=
    mul_le_mul_of_nonneg_right (lowCoeff_lt_highCoeff m).le (Real.rpow_nonneg hn_nonneg _)
  obtain ⟨sinv, hsinv_l, hsinv_r⟩ := Function.bijective_iff_has_inverse.mp sortedIdx_bijective
  refine ⟨fun i ↦ ?_, fun i _ j _ hij ↦ ?_⟩
  · rw [patternInterval_eq_realIcc, ← hsinv_r i]
    refine realIcc_subset_Icc_one ?_ ?_
    · by_cases hi0 : sinv i = 0
      · simpa [hi0] using h0
      · have hpos : (0 : Fin 14) < sinv i := Fin.pos_iff_ne_zero.mpr hi0
        exact (h0.trans (hmid (sortedIdx 0))).trans (hlt 0 (sinv i) hpos).le
    · by_cases hi13 : sinv i = 13
      · simpa [hi13] using h13
      · have hlt13 : sinv i < 13 := by
          have := (sinv i).isLt
          have hne : (sinv i).val ≠ 13 := fun h ↦ hi13 (Fin.ext h)
          exact Fin.lt_def.mpr (by omega)
        exact ((hlt (sinv i) 13 hlt13).le.trans (hmid (sortedIdx 13))).trans h13
  · change Disjoint (patternInterval n i) (patternInterval n j)
    rw [patternInterval_eq_realIcc, patternInterval_eq_realIcc]
    have hne : sinv i ≠ sinv j := fun heq ↦ hij (by rw [← hsinv_r i, ← hsinv_r j, heq])
    rcases lt_or_gt_of_ne hne with h_ij | h_ji
    · rw [← hsinv_r i, ← hsinv_r j]
      exact disjoint_realIcc (mul_nonneg (highCoeff_pos _).le (Real.rpow_nonneg hn_nonneg _))
        (hlt (sinv i) (sinv j) h_ij)
    · rw [← hsinv_r i, ← hsinv_r j]
      exact (disjoint_realIcc (mul_nonneg (highCoeff_pos _).le (Real.rpow_nonneg hn_nonneg _))
        (hlt (sinv j) (sinv i) h_ji)).symm

private lemma mul_mem_realIcc_scale {n x y : ℕ} {j k C₁ C₂ γ₁ γ₂ : ℝ}
    (hn : 1 ≤ n) (hj : 0 ≤ j) (hk : 0 ≤ k) (hjk : (j + k) * schurDelta ≤ 1)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hx : x ∈ realIcc ((1 - j * schurDelta) * C₁ * (n : ℝ) ^ γ₁) (C₁ * (n : ℝ) ^ γ₁))
    (hy : y ∈ realIcc ((1 - k * schurDelta) * C₂ * (n : ℝ) ^ γ₂) (C₂ * (n : ℝ) ^ γ₂)) :
    x * y ∈ realIcc ((1 - (j + k) * schurDelta) * (C₁ * C₂) * (n : ℝ) ^ (γ₁ + γ₂))
      ((C₁ * C₂) * (n : ℝ) ^ (γ₁ + γ₂)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hr₁ : 0 < (n : ℝ) ^ γ₁ := Real.rpow_pos_of_pos hn_pos γ₁
  have hr₂ : 0 < (n : ℝ) ^ γ₂ := Real.rpow_pos_of_pos hn_pos γ₂
  have hr₁₂ : 0 < (n : ℝ) ^ (γ₁ + γ₂) := Real.rpow_pos_of_pos hn_pos (γ₁ + γ₂)
  obtain ⟨hxL, hxU⟩ := (mem_realIcc (mul_nonneg hC₁.le hr₁.le)).mp hx
  obtain ⟨hyL, hyU⟩ := (mem_realIcc (mul_nonneg hC₂.le hr₂.le)).mp hy
  rw [mem_realIcc (mul_nonneg (mul_pos hC₁ hC₂).le hr₁₂.le), Nat.cast_mul]
  have hδ : 0 ≤ schurDelta := by norm_num [schurDelta]
  have hj1 : 0 ≤ 1 - j * schurDelta := by nlinarith
  have hk1 : 0 ≤ 1 - k * schurDelta := by nlinarith
  have hprod_δ : 1 - (j + k) * schurDelta ≤ (1 - j * schurDelta) * (1 - k * schurDelta) := by
    nlinarith [mul_nonneg (mul_nonneg hj hk) (sq_nonneg schurDelta)]
  refine ⟨?_, ?_⟩
  · calc
      (1 - (j + k) * schurDelta) * (C₁ * C₂) * (n : ℝ) ^ (γ₁ + γ₂)
          ≤ ((1 - j * schurDelta) * (1 - k * schurDelta)) *
              ((C₁ * C₂) * ((n : ℝ) ^ γ₁ * (n : ℝ) ^ γ₂)) := by
        rw [Real.rpow_add hn_pos, mul_assoc]
        exact mul_le_mul_of_nonneg_right hprod_δ (by positivity)
      _ = ((1 - j * schurDelta) * C₁ * (n : ℝ) ^ γ₁) *
            ((1 - k * schurDelta) * C₂ * (n : ℝ) ^ γ₂) := by ring
      _ ≤ (x : ℝ) * (y : ℝ) := mul_le_mul hxL hyL (by positivity) (by linarith)
  · calc
      (x : ℝ) * (y : ℝ) ≤ (C₁ * (n : ℝ) ^ γ₁) * (C₂ * (n : ℝ) ^ γ₂) :=
        mul_le_mul hxU hyU (Nat.cast_nonneg y) (mul_nonneg hC₁.le hr₁.le)
      _ = (C₁ * C₂) * ((n : ℝ) ^ γ₁ * (n : ℝ) ^ γ₂) := by ring
      _ = (C₁ * C₂) * (n : ℝ) ^ (γ₁ + γ₂) := by rw [← Real.rpow_add hn_pos]

private lemma mem_realIcc_congr {x : ℕ} {L₁ U₁ L₂ U₂ : ℝ} (h : x ∈ realIcc L₁ U₁)
    (hL : L₁ = L₂) (hU : U₁ = U₂) : x ∈ realIcc L₂ U₂ :=
  hL ▸ hU ▸ h

private lemma schurPatternTerm_mem_patternInterval {n a b c d : ℕ} (hn : 1 ≤ n)
    (ha : a ∈ intA n) (hb : b ∈ intB n) (hc : c ∈ intC n) (hd : d ∈ intD n) (i : Fin 14) :
    schurPatternTerm a b c d i ∈ patternInterval n i := by
  have ha' : a ∈ realIcc ((1 - 1 * schurDelta) * 1 * (n : ℝ) ^ (1 / 11 : ℝ))
      (1 * (n : ℝ) ^ (1 / 11 : ℝ)) := by
    rwa [one_mul, mul_one, one_mul]
  have hb' : b ∈ realIcc ((1 - 1 * schurDelta) * (1 / 2) * (n : ℝ) ^ (2 / 11 : ℝ))
      ((1 / 2) * (n : ℝ) ^ (2 / 11 : ℝ)) := by
    have hL : (1 - 1 * schurDelta) * (1 / 2) * (n : ℝ) ^ (2 / 11 : ℝ) =
        (1 - schurDelta) * (n : ℝ) ^ (2 / 11 : ℝ) / 2 := by ring
    have hU : (1 / 2) * (n : ℝ) ^ (2 / 11 : ℝ) = (n : ℝ) ^ (2 / 11 : ℝ) / 2 := by ring
    rw [hL, hU]
    exact hb
  have hc' : c ∈ realIcc ((1 - 1 * schurDelta) * 1 * (n : ℝ) ^ (5 / 11 : ℝ))
      (1 * (n : ℝ) ^ (5 / 11 : ℝ)) := by
    rwa [one_mul, mul_one, one_mul]
  have hd' : d ∈ realIcc ((1 - 1 * schurDelta) * (1 / 3) * (n : ℝ) ^ (7 / 11 : ℝ))
      ((1 / 3) * (n : ℝ) ^ (7 / 11 : ℝ)) := by
    have hL : (1 - 1 * schurDelta) * (1 / 3) * (n : ℝ) ^ (7 / 11 : ℝ) =
        (1 - schurDelta) * (n : ℝ) ^ (7 / 11 : ℝ) / 3 := by ring
    have hU : (1 / 3) * (n : ℝ) ^ (7 / 11 : ℝ) = (n : ℝ) ^ (7 / 11 : ℝ) / 3 := by ring
    rw [hL, hU]
    exact hd
  have hab := mul_mem_realIcc_scale hn (by norm_num) (by norm_num)
    (by norm_num [schurDelta]) (by norm_num) (by norm_num) ha' hb'
  have hac := mul_mem_realIcc_scale hn (by norm_num) (by norm_num)
    (by norm_num [schurDelta]) (by norm_num) (by norm_num) ha' hc'
  have habc := mul_mem_realIcc_scale hn (by norm_num) (by norm_num)
    (by norm_num [schurDelta]) (by norm_num) (by norm_num) hab hc'
  have ha2bc := mul_mem_realIcc_scale hn (by norm_num) (by norm_num)
    (by norm_num [schurDelta]) (by norm_num) (by norm_num) ha' habc
  have ha2b2c := mul_mem_realIcc_scale hn (by norm_num) (by norm_num)
    (by norm_num [schurDelta]) (by norm_num) (by norm_num) hb' ha2bc
  have had := mul_mem_realIcc_scale hn (by norm_num) (by norm_num)
    (by norm_num [schurDelta]) (by norm_num) (by norm_num) ha' hd'
  have hbd := mul_mem_realIcc_scale hn (by norm_num) (by norm_num)
    (by norm_num [schurDelta]) (by norm_num) (by norm_num) hb' hd'
  have habd := mul_mem_realIcc_scale hn (by norm_num) (by norm_num)
    (by norm_num [schurDelta]) (by norm_num) (by norm_num) hab hd'
  have ha2d := mul_mem_realIcc_scale hn (by norm_num) (by norm_num)
    (by norm_num [schurDelta]) (by norm_num) (by norm_num) ha' had
  have ha2bd := mul_mem_realIcc_scale hn (by norm_num) (by norm_num)
    (by norm_num [schurDelta]) (by norm_num) (by norm_num) ha' habd
  fin_cases i
  · exact ha
  · exact hb
  · rw [patternInterval_eq_realIcc]
    exact mem_realIcc_congr hab (by norm_num [lowCoeff, expCoeff, schurDelta])
      (by norm_num [highCoeff, expCoeff])
  · exact hc
  · rw [patternInterval_eq_realIcc]
    exact mem_realIcc_congr hac (by norm_num [lowCoeff, expCoeff, schurDelta])
      (by norm_num [highCoeff, expCoeff])
  · rw [patternInterval_eq_realIcc]
    exact mem_realIcc_congr habc (by norm_num [lowCoeff, expCoeff, schurDelta])
      (by norm_num [highCoeff, expCoeff])
  · simp only [schurPatternTerm]
    have heq : a ^ 2 * b * c = a * (a * b * c) := by ring
    rw [heq, patternInterval_eq_realIcc]
    exact mem_realIcc_congr ha2bc (by norm_num [lowCoeff, expCoeff, schurDelta])
      (by norm_num [highCoeff, expCoeff])
  · simp only [schurPatternTerm]
    have heq : a ^ 2 * b ^ 2 * c = b * (a * (a * b * c)) := by ring
    rw [heq, patternInterval_eq_realIcc]
    exact mem_realIcc_congr ha2b2c (by norm_num [lowCoeff, expCoeff, schurDelta])
      (by norm_num [highCoeff, expCoeff])
  · exact hd
  · rw [patternInterval_eq_realIcc]
    exact mem_realIcc_congr had (by norm_num [lowCoeff, expCoeff, schurDelta])
      (by norm_num [highCoeff, expCoeff])
  · rw [patternInterval_eq_realIcc]
    exact mem_realIcc_congr hbd (by norm_num [lowCoeff, expCoeff, schurDelta])
      (by norm_num [highCoeff, expCoeff])
  · rw [patternInterval_eq_realIcc]
    exact mem_realIcc_congr habd (by norm_num [lowCoeff, expCoeff, schurDelta])
      (by norm_num [highCoeff, expCoeff])
  · simp only [schurPatternTerm]
    have heq : a ^ 2 * d = a * (a * d) := by ring
    rw [heq, patternInterval_eq_realIcc]
    exact mem_realIcc_congr ha2d (by norm_num [lowCoeff, expCoeff, schurDelta])
      (by norm_num [highCoeff, expCoeff])
  · simp only [schurPatternTerm]
    have heq : a ^ 2 * b * d = a * (a * b * d) := by ring
    rw [heq, patternInterval_eq_realIcc]
    exact mem_realIcc_congr ha2bd (by norm_num [lowCoeff, expCoeff, schurDelta])
      (by norm_num [highCoeff, expCoeff])

private lemma eventually_card_base_intervals :
    ∀ᶠ n : ℕ in atTop,
      schurDelta / 2 * (n : ℝ) ^ (1 / 11 : ℝ) ≤ (#(intA n) : ℝ) ∧
      schurDelta / 4 * (n : ℝ) ^ (2 / 11 : ℝ) ≤ (#(intB n) : ℝ) ∧
      schurDelta / 2 * (n : ℝ) ^ (5 / 11 : ℝ) ≤ (#(intC n) : ℝ) ∧
      schurDelta / 6 * (n : ℝ) ^ (7 / 11 : ℝ) ≤ (#(intD n) : ℝ) := by
  have hcard_idx (i : Fin 14) (hexp : 0 < expCoeff i) :
      ∀ᶠ n : ℕ in atTop,
        (highCoeff i - lowCoeff i) / 2 * (n : ℝ) ^ expCoeff i ≤ (#(patternInterval n i) : ℝ) := by
    have hdiff : 0 < highCoeff i - lowCoeff i := sub_pos.mpr (lowCoeff_lt_highCoeff i)
    have htend : Tendsto (fun n : ℕ ↦ (highCoeff i - lowCoeff i) * (n : ℝ) ^ expCoeff i)
        atTop atTop :=
      Tendsto.const_mul_atTop hdiff ((tendsto_rpow_atTop hexp).comp tendsto_natCast_atTop_atTop)
    filter_upwards [htend.eventually (eventually_ge_atTop 2)] with n hn
    rw [patternInterval_eq_realIcc]
    have hL : 0 ≤ lowCoeff i * (n : ℝ) ^ expCoeff i :=
      mul_nonneg (lowCoeff_pos i).le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    have hd : 2 ≤ highCoeff i * (n : ℝ) ^ expCoeff i - lowCoeff i * (n : ℝ) ^ expCoeff i := by
      linarith
    have hge := card_realIcc_ge hL hd
    linarith
  filter_upwards [hcard_idx 0 (by norm_num [expCoeff]),
    hcard_idx 1 (by norm_num [expCoeff]),
    hcard_idx 3 (by norm_num [expCoeff]),
    hcard_idx 8 (by norm_num [expCoeff])] with n hA hB hC hD
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [patternInterval, highCoeff, lowCoeff, expCoeff, sub_sub_cancel, div_eq_mul_inv] using hA
  · simp only [patternInterval, highCoeff, lowCoeff, expCoeff] at hB
    convert hB using 2
    ring
  · simpa [patternInterval, highCoeff, lowCoeff, expCoeff, sub_sub_cancel, div_eq_mul_inv] using hC
  · simp only [patternInterval, highCoeff, lowCoeff, expCoeff] at hD
    convert hD using 2
    ring

/-- Multiplicative closure of the 14 power-scale intervals: for `1 ≤ n` and `a ∈ intA n`,
`b ∈ intB n`, `c ∈ intC n`, `d ∈ intD n`, every composite term of `schurPattern a b c d` belongs
to its corresponding interval. -/
theorem schurPattern_mem_intervals {n a b c d : ℕ} (hn : 1 ≤ n)
    (ha : a ∈ intA n) (hb : b ∈ intB n) (hc : c ∈ intC n) (hd : d ∈ intD n) :
    a * b ∈ intAB n ∧ a * c ∈ intAC n ∧ a * b * c ∈ intABC n ∧
      a ^ 2 * b * c ∈ intA2BC n ∧ a ^ 2 * b ^ 2 * c ∈ intA2B2C n ∧
      a * d ∈ intAD n ∧ b * d ∈ intBD n ∧ a * b * d ∈ intABD n ∧
      a ^ 2 * d ∈ intA2D n ∧ a ^ 2 * b * d ∈ intA2BD n :=
  ⟨schurPatternTerm_mem_patternInterval hn ha hb hc hd 2,
    schurPatternTerm_mem_patternInterval hn ha hb hc hd 4,
    schurPatternTerm_mem_patternInterval hn ha hb hc hd 5,
    schurPatternTerm_mem_patternInterval hn ha hb hc hd 6,
    schurPatternTerm_mem_patternInterval hn ha hb hc hd 7,
    schurPatternTerm_mem_patternInterval hn ha hb hc hd 9,
    schurPatternTerm_mem_patternInterval hn ha hb hc hd 10,
    schurPatternTerm_mem_patternInterval hn ha hb hc hd 11,
    schurPatternTerm_mem_patternInterval hn ha hb hc hd 12,
    schurPatternTerm_mem_patternInterval hn ha hb hc hd 13⟩

/-- For all sufficiently large `n`, the base intervals `intA n, intB n, intC n, intD n` satisfy
polynomial cardinality lower bounds (and are nonempty), and every choice `a ∈ intA n`,
`b ∈ intB n`, `c ∈ intC n`, `d ∈ intD n` produces a 14-element configuration
`schurPattern a b c d ⊆ Finset.Icc 1 n`. -/
theorem eventually_schurIntervals_properties :
    ∀ᶠ n : ℕ in atTop,
      (intA n).Nonempty ∧ (intB n).Nonempty ∧ (intC n).Nonempty ∧ (intD n).Nonempty ∧
      schurDelta / 2 * (n : ℝ) ^ (1 / 11 : ℝ) ≤ (#(intA n) : ℝ) ∧
      schurDelta / 4 * (n : ℝ) ^ (2 / 11 : ℝ) ≤ (#(intB n) : ℝ) ∧
      schurDelta / 2 * (n : ℝ) ^ (5 / 11 : ℝ) ≤ (#(intC n) : ℝ) ∧
      schurDelta / 6 * (n : ℝ) ^ (7 / 11 : ℝ) ≤ (#(intD n) : ℝ) ∧
      ∀ a ∈ intA n, ∀ b ∈ intB n, ∀ c ∈ intC n, ∀ d ∈ intD n,
        #(schurPattern a b c d) = 14 ∧ schurPattern a b c d ⊆ Finset.Icc 1 n := by
  filter_upwards [eventually_intervals_disjoint_and_subset, eventually_card_base_intervals,
    eventually_ge_atTop 1] with n ⟨hsub, hdisj⟩ ⟨hA, hB, hC, hD⟩ h1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast h1
  have hδ_pos : 0 < schurDelta := by norm_num [schurDelta]
  have hne_of_card {s : Finset ℕ} {c₀ γ : ℝ} (hc₀ : 0 < c₀)
      (hle : c₀ * (n : ℝ) ^ γ ≤ (#s : ℝ)) : s.Nonempty := by
    have hpos_real : (0 : ℝ) < (#s : ℝ) :=
      lt_of_lt_of_le (mul_pos hc₀ (Real.rpow_pos_of_pos hn_pos γ)) hle
    exact Finset.card_pos.mp (by exact_mod_cast hpos_real)
  refine ⟨hne_of_card (by positivity) hA, hne_of_card (by positivity) hB,
    hne_of_card (by positivity) hC, hne_of_card (by positivity) hD,
    hA, hB, hC, hD, fun a ha b hb c hc d hd ↦ ⟨?_, ?_⟩⟩
  · refine (injective_schurPatternTerm_iff_card_eq a b c d).mp fun i j heq ↦ ?_
    by_contra hij
    exact Finset.disjoint_left.mp (hdisj trivial trivial hij)
      (schurPatternTerm_mem_patternInterval h1 ha hb hc hd i)
      (heq ▸ schurPatternTerm_mem_patternInterval h1 ha hb hc hd j)
  · intro x hx
    rw [schurPattern_eq_image_univ, Finset.mem_image] at hx
    obtain ⟨i, -, rfl⟩ := hx
    exact hsub i (schurPatternTerm_mem_patternInterval h1 ha hb hc hd i)

end DisjointIntervals

/-! ### 3. Four-step revealing partition and `(1)`-statement proofs -/

section OneStatement

private def firstHit (J : Finset ℕ) (F : ℕ → Finset ℕ) (j : ℕ) : Set (Set ℕ) :=
  {S : Set ℕ | (F j : Set ℕ) ⊆ S ∧ ∀ j' ∈ J, j' < j → ¬ ((F j' : Set ℕ) ⊆ S)}

private lemma measurableSet_firstHit (J : Finset ℕ) (F : ℕ → Finset ℕ) (j : ℕ) :
    MeasurableSet (firstHit J F j) := by
  have heq : firstHit J F j =
      {S : Set ℕ | (F j : Set ℕ) ⊆ S} ∩
        ⋂ j' ∈ J.filter (· < j), ({S : Set ℕ | (F j' : Set ℕ) ⊆ S})ᶜ := by
    ext S
    simp [firstHit]
  rw [heq]
  exact (measurableSet_subset_finset (F j)).inter
    ((J.filter (· < j)).measurableSet_biInter fun j' _ ↦
      (measurableSet_subset_finset (F j')).compl)

private lemma mem_firstHit_inter_iff {J : Finset ℕ} {F : ℕ → Finset ℕ} {B : Set ℕ}
    (hFB : ∀ j ∈ J, (F j : Set ℕ) ⊆ B) {j : ℕ} (hj : j ∈ J) (S : Set ℕ) :
    S ∈ firstHit J F j ↔ S ∩ B ∈ firstHit J F j := by
  simp only [firstHit, Set.mem_ofPred_eq, Set.subset_inter_iff]
  have h1 : (F j : Set ℕ) ⊆ B := hFB j hj
  refine and_congr (and_iff_left h1).symm (forall₂_congr fun j' hj' ↦ ?_)
  exact imp_congr_right fun _ ↦ not_congr (and_iff_left (hFB j' hj')).symm

private lemma pairwiseDisjoint_firstHit (J : Finset ℕ) (F : ℕ → Finset ℕ) :
    (J : Set ℕ).PairwiseDisjoint (firstHit J F) := by
  intro j₁ hj₁ j₂ hj₂ hne
  change Disjoint (firstHit J F j₁) (firstHit J F j₂)
  rw [Set.disjoint_left]
  intro S hS₁ hS₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hS₂.2 j₁ hj₁ hlt hS₁.1
  · exact hS₁.2 j₂ hj₂ hgt hS₂.1

private lemma biUnion_firstHit_eq_compl (J : Finset ℕ) (F : ℕ → Finset ℕ) :
    (⋃ j ∈ J, firstHit J F j) = (⋂ j ∈ J, {S : Set ℕ | ¬ ((F j : Set ℕ) ⊆ S)})ᶜ := by
  classical
  ext S
  simp only [Set.mem_iUnion, exists_prop, Set.mem_compl_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  push Not
  refine ⟨fun ⟨j, hj, hS⟩ ↦ ⟨j, hj, hS.1⟩, fun hex ↦ ?_⟩
  let j₀ := Nat.find hex
  obtain ⟨hj₀, hFj₀⟩ := Nat.find_spec hex
  refine ⟨j₀, hj₀, hFj₀, fun j' hj' hlt hsub ↦ ?_⟩
  exact Nat.find_min hex hlt ⟨hj', hsub⟩

private lemma measureReal_biUnion_finset_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {ι : Type*} {I : Finset ι} {E : ι → Set Ω}
    (hdisj : (I : Set ι).PairwiseDisjoint E) (hmeas : ∀ i ∈ I, MeasurableSet (E i)) :
    μ.real (⋃ i ∈ I, E i) = ∑ i ∈ I, μ.real (E i) := by
  rw [measureReal_def, measure_biUnion_finset hdisj hmeas,
    ENNReal.toReal_sum fun i _ ↦ measure_ne_top μ (E i)]
  rfl

private lemma sum_setBernoulli_real_firstHit {u : Set ℕ} (p : unitInterval) {J : Finset ℕ}
    {F : ℕ → Finset ℕ} {k : ℕ} (hdisj : (J : Set ℕ).PairwiseDisjoint F)
    (hFu : ∀ j ∈ J, (F j : Set ℕ) ⊆ u) (hcard : ∀ j ∈ J, #(F j) = k) :
    ∑ j ∈ J, (setBer(u, p)).real (firstHit J F j) = 1 - (1 - (p : ℝ) ^ k) ^ #J := by
  have hmeas_inter : MeasurableSet (⋂ j ∈ J, {S : Set ℕ | ¬ ((F j : Set ℕ) ⊆ S)}) :=
    J.measurableSet_biInter fun j _ ↦ (measurableSet_subset_finset (F j)).compl
  rw [← measureReal_biUnion_finset_eq _ (pairwiseDisjoint_firstHit J F)
    (fun j _ ↦ measurableSet_firstHit J F j), biUnion_firstHit_eq_compl,
    probReal_compl_eq_one_sub hmeas_inter,
    setBernoulli_real_biInter_not_subset_of_pairwiseDisjoint u p J F hdisj hFu]
  congr 1
  calc
    ∏ j ∈ J, (1 - (p : ℝ) ^ #(F j)) = ∏ _j ∈ J, (1 - (p : ℝ) ^ k) :=
      Finset.prod_congr rfl fun j hj ↦ by rw [hcard j hj]
    _ = (1 - (p : ℝ) ^ k) ^ #J := by rw [Finset.prod_const]

private def stepIndices : Fin 4 → Finset (Fin 14)
  | 0 => {0}
  | 1 => {1, 2}
  | 2 => {3, 4, 5, 6, 7}
  | 3 => {8, 9, 10, 11, 12, 13}

private lemma stepIndices_disjoint :
    (Set.univ : Set (Fin 4)).PairwiseDisjoint stepIndices := by
  intro s _ t _ hst
  fin_cases s <;> fin_cases t <;> first | contradiction | decide

private noncomputable def stepBlock (n : ℕ) (s : Fin 4) : Set ℕ :=
  ⋃ i ∈ stepIndices s, (patternInterval n i : Set ℕ)

private def patStep0 (a : ℕ) : Finset ℕ := {a}
private def patStep1 (a b : ℕ) : Finset ℕ := {b, a * b}
private def patStep2 (a b c : ℕ) : Finset ℕ :=
  {c, a * c, a * b * c, a ^ 2 * b * c, a ^ 2 * b ^ 2 * c}
private def patStep3 (a b d : ℕ) : Finset ℕ :=
  {d, a * d, b * d, a * b * d, a ^ 2 * d, a ^ 2 * b * d}

private lemma patStep2_eq_image (a b c : ℕ) :
    patStep2 a b c =
      Finset.univ.image ![c, a * c, a * b * c, a ^ 2 * b * c, a ^ 2 * b ^ 2 * c] := by
  let f : Fin 5 → ℕ := ![c, a * c, a * b * c, a ^ 2 * b * c, a ^ 2 * b ^ 2 * c]
  ext x
  simp only [patStep2, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_image_of_mem f (Finset.mem_univ 0)
    · exact Finset.mem_image_of_mem f (Finset.mem_univ 1)
    · exact Finset.mem_image_of_mem f (Finset.mem_univ 2)
    · exact Finset.mem_image_of_mem f (Finset.mem_univ 3)
    · exact Finset.mem_image_of_mem f (Finset.mem_univ 4)
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
    fin_cases k <;> simp

private lemma patStep3_eq_image (a b d : ℕ) :
    patStep3 a b d =
      Finset.univ.image ![d, a * d, b * d, a * b * d, a ^ 2 * d, a ^ 2 * b * d] := by
  let f : Fin 6 → ℕ := ![d, a * d, b * d, a * b * d, a ^ 2 * d, a ^ 2 * b * d]
  ext x
  simp only [patStep3, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_image_of_mem f (Finset.mem_univ 0)
    · exact Finset.mem_image_of_mem f (Finset.mem_univ 1)
    · exact Finset.mem_image_of_mem f (Finset.mem_univ 2)
    · exact Finset.mem_image_of_mem f (Finset.mem_univ 3)
    · exact Finset.mem_image_of_mem f (Finset.mem_univ 4)
    · exact Finset.mem_image_of_mem f (Finset.mem_univ 5)
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
    fin_cases k <;> simp

private lemma union_patSteps_eq_schurPattern (a b c d : ℕ) :
    patStep0 a ∪ patStep1 a b ∪ patStep2 a b c ∪ patStep3 a b d = schurPattern a b c d := by
  ext x
  simp only [Finset.mem_union, patStep0, patStep1, patStep2, patStep3, Finset.mem_insert,
    Finset.mem_singleton, mem_schurPattern]
  tauto

private lemma step_probability_lower_bound {n : ℕ} (p : unitInterval) (hn : 1 ≤ n)
    (hC_ne : (intC n).Nonempty) (hD_ne : (intD n).Nonempty)
    (hsub : ∀ i : Fin 14, patternInterval n i ⊆ Finset.Icc 1 n)
    (hdisj : (Set.univ : Set (Fin 14)).PairwiseDisjoint (patternInterval n)) :
    (1 - (1 - (p : ℝ)) ^ #(intA n)) *
      (1 - (1 - (p : ℝ) ^ 2) ^ #(intB n)) *
      (1 - (1 - (p : ℝ) ^ 5) ^ #(intC n)) *
      (1 - (1 - (p : ℝ) ^ 6) ^ #(intD n)) ≤
      (setBer((Finset.Icc 1 n : Set ℕ), p)).real
        {S : Set ℕ | ∃ a ∈ intA n, ∃ b ∈ intB n, ∃ c ∈ intC n, ∃ d ∈ intD n,
          (schurPattern a b c d : Set ℕ) ⊆ S} := by
  let u : Set ℕ := (Finset.Icc 1 n : Set ℕ)
  let μ := setBer(u, p)
  obtain ⟨c₀, hc₀⟩ := hC_ne
  obtain ⟨d₀, hd₀⟩ := hD_ne
  have hblock_u (s : Fin 4) : stepBlock n s ⊆ u := by
    intro x hx
    simp only [stepBlock, Set.mem_iUnion, Finset.mem_coe] at hx
    obtain ⟨i, _, hxi⟩ := hx
    exact Finset.mem_coe.mpr (hsub i hxi)
  have hblock_disj : ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint
      (stepBlock n) := by
    intro s _ t _ hst
    change Disjoint (stepBlock n s) (stepBlock n t)
    simp only [stepBlock]
    rw [Set.disjoint_iUnion₂_left]
    intro i hi
    rw [Set.disjoint_iUnion₂_right]
    intro j hj
    have hij : i ≠ j := fun heq ↦
      Finset.disjoint_left.mp (stepIndices_disjoint trivial trivial hst) hi (heq ▸ hj)
    exact Finset.disjoint_coe.mpr (hdisj trivial trivial hij)
  have hpos_intA {a : ℕ} (ha : a ∈ intA n) : 0 < a :=
    (Finset.mem_Icc.mp (hsub 0 ha)).1
  have hpos_intB {b : ℕ} (hb : b ∈ intB n) : 0 < b :=
    (Finset.mem_Icc.mp (hsub 1 hb)).1
  -- Step 0 properties
  have h0_block : ∀ a ∈ intA n, (patStep0 a : Set ℕ) ⊆ stepBlock n 0 := fun a ha x hx ↦ by
    rw [Finset.mem_coe, patStep0, Finset.mem_singleton] at hx
    subst hx
    exact Set.mem_biUnion (by decide : (0 : Fin 14) ∈ stepIndices 0) ha
  have h0_disj : (intA n : Set ℕ).PairwiseDisjoint patStep0 := fun a₁ _ a₂ _ hne ↦ by
    change Disjoint _ _
    simp [patStep0, hne]
  have h0_card : ∀ a ∈ intA n, #(patStep0 a) = 1 := fun _ _ ↦ rfl
  -- Step 1 properties (given a ∈ intA n)
  have h1_mem2 {a b : ℕ} (ha : a ∈ intA n) (hb : b ∈ intB n) : a * b ∈ patternInterval n 2 :=
    schurPatternTerm_mem_patternInterval hn ha hb hc₀ hd₀ 2
  have h1_block {a : ℕ} (ha : a ∈ intA n) :
      ∀ b ∈ intB n, (patStep1 a b : Set ℕ) ⊆ stepBlock n 1 := by
    intro b hb x hx
    rw [Finset.mem_coe, patStep1, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Set.mem_biUnion (by decide : (1 : Fin 14) ∈ stepIndices 1) hb
    · exact Set.mem_biUnion (by decide : (2 : Fin 14) ∈ stepIndices 1) (h1_mem2 ha hb)
  have h1_card {a : ℕ} (ha : a ∈ intA n) : ∀ b ∈ intB n, #(patStep1 a b) = 2 := by
    intro b hb
    have hne : b ≠ a * b := fun heq ↦
      Finset.disjoint_left.mp (hdisj trivial trivial (by decide : (1 : Fin 14) ≠ 2)) hb
        (heq ▸ h1_mem2 ha hb)
    exact Finset.card_pair hne
  have h1_disj {a : ℕ} (ha : a ∈ intA n) :
      (intB n : Set ℕ).PairwiseDisjoint (patStep1 a) := by
    intro b₁ hb₁ b₂ hb₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have hapos := hpos_intA ha
    have hd12 := Finset.disjoint_left.mp (hdisj trivial trivial (by decide : (1 : Fin 14) ≠ 2))
    simp only [patStep1, Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with h₂ | h₂
    · exact hne h₂
    · exact hd12 hb₁ (h₂ ▸ h1_mem2 ha hb₂)
    · exact hd12 hb₂ (h₂.symm ▸ h1_mem2 ha hb₁)
    · exact hne (Nat.mul_left_cancel hapos h₂)
  -- Step 2 properties (given a ∈ intA n, b ∈ intB n)
  have h2_mem {a b c : ℕ} (ha : a ∈ intA n) (hb : b ∈ intB n) (hc : c ∈ intC n) :
      c ∈ patternInterval n 3 ∧ a * c ∈ patternInterval n 4 ∧
      a * b * c ∈ patternInterval n 5 ∧ a ^ 2 * b * c ∈ patternInterval n 6 ∧
      a ^ 2 * b ^ 2 * c ∈ patternInterval n 7 :=
    ⟨hc, schurPatternTerm_mem_patternInterval hn ha hb hc hd₀ 4,
      schurPatternTerm_mem_patternInterval hn ha hb hc hd₀ 5,
      schurPatternTerm_mem_patternInterval hn ha hb hc hd₀ 6,
      schurPatternTerm_mem_patternInterval hn ha hb hc hd₀ 7⟩
  have h2_block {a b : ℕ} (ha : a ∈ intA n) (hb : b ∈ intB n) :
      ∀ c ∈ intC n, (patStep2 a b c : Set ℕ) ⊆ stepBlock n 2 := by
    intro c hc x hx
    obtain ⟨m3, m4, m5, m6, m7⟩ := h2_mem ha hb hc
    simp only [Finset.mem_coe, patStep2, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact Set.mem_biUnion (by decide : (3 : Fin 14) ∈ stepIndices 2) m3
    · exact Set.mem_biUnion (by decide : (4 : Fin 14) ∈ stepIndices 2) m4
    · exact Set.mem_biUnion (by decide : (5 : Fin 14) ∈ stepIndices 2) m5
    · exact Set.mem_biUnion (by decide : (6 : Fin 14) ∈ stepIndices 2) m6
    · exact Set.mem_biUnion (by decide : (7 : Fin 14) ∈ stepIndices 2) m7
  have h2_card {a b : ℕ} (ha : a ∈ intA n) (hb : b ∈ intB n) :
      ∀ c ∈ intC n, #(patStep2 a b c) = 5 := by
    intro c hc
    obtain ⟨m3, m4, m5, m6, m7⟩ := h2_mem ha hb hc
    let f : Fin 5 → ℕ := ![c, a * c, a * b * c, a ^ 2 * b * c, a ^ 2 * b ^ 2 * c]
    let g : Fin 5 → Fin 14 := ![3, 4, 5, 6, 7]
    have hfg : ∀ k : Fin 5, f k ∈ patternInterval n (g k) := fun k ↦ by
      fin_cases k <;> assumption
    have hg_inj : Function.Injective g := by decide
    have hf_inj : Function.Injective f := fun k₁ k₂ heq ↦ by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj trivial trivial (hg_inj.ne hne))
        (hfg k₁) (heq ▸ hfg k₂)
    rw [patStep2_eq_image, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  have h2_disj {a b : ℕ} (ha : a ∈ intA n) (hb : b ∈ intB n) :
      (intC n : Set ℕ).PairwiseDisjoint (patStep2 a b) := by
    intro c₁ hc₁ c₂ hc₂ hne
    change Disjoint _ _
    obtain ⟨m3₁, m4₁, m5₁, m6₁, m7₁⟩ := h2_mem ha hb hc₁
    obtain ⟨m3₂, m4₂, m5₂, m6₂, m7₂⟩ := h2_mem ha hb hc₂
    let f₁ : Fin 5 → ℕ := ![c₁, a * c₁, a * b * c₁, a ^ 2 * b * c₁, a ^ 2 * b ^ 2 * c₁]
    let f₂ : Fin 5 → ℕ := ![c₂, a * c₂, a * b * c₂, a ^ 2 * b * c₂, a ^ 2 * b ^ 2 * c₂]
    let g : Fin 5 → Fin 14 := ![3, 4, 5, 6, 7]
    have hfg₁ : ∀ k : Fin 5, f₁ k ∈ patternInterval n (g k) := fun k ↦ by
      fin_cases k <;> assumption
    have hfg₂ : ∀ k : Fin 5, f₂ k ∈ patternInterval n (g k) := fun k ↦ by
      fin_cases k <;> assumption
    have hg_inj : Function.Injective g := by decide
    have hapos := hpos_intA ha
    have hbpos := hpos_intB hb
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [patStep2_eq_image, Finset.mem_image] at hx₁ hx₂
    obtain ⟨k₁, -, rfl⟩ := hx₁
    obtain ⟨k₂, -, hk₂⟩ := hx₂
    by_cases hk : k₁ = k₂
    · subst hk
      fin_cases k₁
      · exact hne hk₂.symm
      · exact hne (Nat.mul_left_cancel hapos hk₂.symm)
      · exact hne (Nat.mul_left_cancel (Nat.mul_pos hapos hbpos) hk₂.symm)
      · exact hne (Nat.mul_left_cancel (Nat.mul_pos (pow_pos hapos 2) hbpos) hk₂.symm)
      · exact hne (Nat.mul_left_cancel (Nat.mul_pos (pow_pos hapos 2) (pow_pos hbpos 2)) hk₂.symm)
    · have hk₂' : f₁ k₁ = f₂ k₂ := hk₂.symm
      exact Finset.disjoint_left.mp (hdisj trivial trivial (hg_inj.ne hk))
        (hfg₁ k₁) (hk₂' ▸ hfg₂ k₂)
  -- Step 3 properties (given a ∈ intA n, b ∈ intB n)
  have h3_mem {a b d : ℕ} (ha : a ∈ intA n) (hb : b ∈ intB n) (hd : d ∈ intD n) :
      d ∈ patternInterval n 8 ∧ a * d ∈ patternInterval n 9 ∧
      b * d ∈ patternInterval n 10 ∧ a * b * d ∈ patternInterval n 11 ∧
      a ^ 2 * d ∈ patternInterval n 12 ∧ a ^ 2 * b * d ∈ patternInterval n 13 :=
    ⟨hd, schurPatternTerm_mem_patternInterval hn ha hb hc₀ hd 9,
      schurPatternTerm_mem_patternInterval hn ha hb hc₀ hd 10,
      schurPatternTerm_mem_patternInterval hn ha hb hc₀ hd 11,
      schurPatternTerm_mem_patternInterval hn ha hb hc₀ hd 12,
      schurPatternTerm_mem_patternInterval hn ha hb hc₀ hd 13⟩
  have h3_block {a b : ℕ} (ha : a ∈ intA n) (hb : b ∈ intB n) :
      ∀ d ∈ intD n, (patStep3 a b d : Set ℕ) ⊆ stepBlock n 3 := by
    intro d hd x hx
    obtain ⟨m8, m9, m10, m11, m12, m13⟩ := h3_mem ha hb hd
    simp only [Finset.mem_coe, patStep3, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Set.mem_biUnion (by decide : (8 : Fin 14) ∈ stepIndices 3) m8
    · exact Set.mem_biUnion (by decide : (9 : Fin 14) ∈ stepIndices 3) m9
    · exact Set.mem_biUnion (by decide : (10 : Fin 14) ∈ stepIndices 3) m10
    · exact Set.mem_biUnion (by decide : (11 : Fin 14) ∈ stepIndices 3) m11
    · exact Set.mem_biUnion (by decide : (12 : Fin 14) ∈ stepIndices 3) m12
    · exact Set.mem_biUnion (by decide : (13 : Fin 14) ∈ stepIndices 3) m13
  have h3_card {a b : ℕ} (ha : a ∈ intA n) (hb : b ∈ intB n) :
      ∀ d ∈ intD n, #(patStep3 a b d) = 6 := by
    intro d hd
    obtain ⟨m8, m9, m10, m11, m12, m13⟩ := h3_mem ha hb hd
    let f : Fin 6 → ℕ := ![d, a * d, b * d, a * b * d, a ^ 2 * d, a ^ 2 * b * d]
    let g : Fin 6 → Fin 14 := ![8, 9, 10, 11, 12, 13]
    have hfg : ∀ k : Fin 6, f k ∈ patternInterval n (g k) := fun k ↦ by
      fin_cases k <;> assumption
    have hg_inj : Function.Injective g := by decide
    have hf_inj : Function.Injective f := fun k₁ k₂ heq ↦ by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj trivial trivial (hg_inj.ne hne))
        (hfg k₁) (heq ▸ hfg k₂)
    rw [patStep3_eq_image, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  have h3_disj {a b : ℕ} (ha : a ∈ intA n) (hb : b ∈ intB n) :
      (intD n : Set ℕ).PairwiseDisjoint (patStep3 a b) := by
    intro d₁ hd₁ d₂ hd₂ hne
    change Disjoint _ _
    obtain ⟨m8₁, m9₁, m10₁, m11₁, m12₁, m13₁⟩ := h3_mem ha hb hd₁
    obtain ⟨m8₂, m9₂, m10₂, m11₂, m12₂, m13₂⟩ := h3_mem ha hb hd₂
    let f₁ : Fin 6 → ℕ := ![d₁, a * d₁, b * d₁, a * b * d₁, a ^ 2 * d₁, a ^ 2 * b * d₁]
    let f₂ : Fin 6 → ℕ := ![d₂, a * d₂, b * d₂, a * b * d₂, a ^ 2 * d₂, a ^ 2 * b * d₂]
    let g : Fin 6 → Fin 14 := ![8, 9, 10, 11, 12, 13]
    have hfg₁ : ∀ k : Fin 6, f₁ k ∈ patternInterval n (g k) := fun k ↦ by
      fin_cases k <;> assumption
    have hfg₂ : ∀ k : Fin 6, f₂ k ∈ patternInterval n (g k) := fun k ↦ by
      fin_cases k <;> assumption
    have hg_inj : Function.Injective g := by decide
    have hapos := hpos_intA ha
    have hbpos := hpos_intB hb
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [patStep3_eq_image, Finset.mem_image] at hx₁ hx₂
    obtain ⟨k₁, -, rfl⟩ := hx₁
    obtain ⟨k₂, -, hk₂⟩ := hx₂
    by_cases hk : k₁ = k₂
    · subst hk
      fin_cases k₁
      · exact hne hk₂.symm
      · exact hne (Nat.mul_left_cancel hapos hk₂.symm)
      · exact hne (Nat.mul_left_cancel hbpos hk₂.symm)
      · exact hne (Nat.mul_left_cancel (Nat.mul_pos hapos hbpos) hk₂.symm)
      · exact hne (Nat.mul_left_cancel (pow_pos hapos 2) hk₂.symm)
      · exact hne (Nat.mul_left_cancel (Nat.mul_pos (pow_pos hapos 2) hbpos) hk₂.symm)
    · have hk₂' : f₂ k₂ = f₁ k₁ := hk₂
      exact Finset.disjoint_left.mp (hdisj trivial trivial (hg_inj.ne hk))
        (hfg₁ k₁) (hk₂' ▸ hfg₂ k₂)
  -- Partition cells over Q := intA n ×ˢ intB n ×ˢ intC n ×ˢ intD n
  let Q : Finset (ℕ × ℕ × ℕ × ℕ) := intA n ×ˢ (intB n ×ˢ (intC n ×ˢ intD n))
  let cellEvent : (ℕ × ℕ × ℕ × ℕ) → Fin 4 → Set (Set ℕ) := fun q ↦
    ![firstHit (intA n) patStep0 q.1,
      firstHit (intB n) (patStep1 q.1) q.2.1,
      firstHit (intC n) (patStep2 q.1 q.2.1) q.2.2.1,
      firstHit (intD n) (patStep3 q.1 q.2.1) q.2.2.2]
  let cell : (ℕ × ℕ × ℕ × ℕ) → Set (Set ℕ) := fun q ↦
    ⋂ s ∈ (Finset.univ : Finset (Fin 4)), cellEvent q s
  have hcell_meas (q : ℕ × ℕ × ℕ × ℕ) : MeasurableSet (cell q) :=
    Finset.univ.measurableSet_biInter fun s _ ↦ by
      fin_cases s <;> exact measurableSet_firstHit _ _ _
  have hcell_disj : (Q : Set (ℕ × ℕ × ℕ × ℕ)).PairwiseDisjoint cell := by
    intro q₁ hq₁ q₂ hq₂ hne
    change Disjoint (cell q₁) (cell q₂)
    simp only [Q, Finset.mem_coe, Finset.mem_product] at hq₁ hq₂
    rw [Set.disjoint_left]
    intro S hS₁ hS₂
    simp only [cell, Set.mem_iInter, Finset.mem_univ, forall_true_left] at hS₁ hS₂
    by_cases h1 : q₁.1 ≠ q₂.1
    · exact Set.disjoint_left.mp (pairwiseDisjoint_firstHit (intA n) patStep0 hq₁.1 hq₂.1 h1)
        (hS₁ 0) (hS₂ 0)
    · push Not at h1
      by_cases h2 : q₁.2.1 ≠ q₂.2.1
      · have hS₂' : S ∈ firstHit (intB n) (patStep1 q₁.1) q₂.2.1 := by
          simpa [cellEvent, h1] using hS₂ 1
        exact Set.disjoint_left.mp
          (pairwiseDisjoint_firstHit (intB n) (patStep1 q₁.1) hq₁.2.1 hq₂.2.1 h2)
          (hS₁ 1) hS₂'
      · push Not at h2
        by_cases h3 : q₁.2.2.1 ≠ q₂.2.2.1
        · have hS₂' : S ∈ firstHit (intC n) (patStep2 q₁.1 q₁.2.1) q₂.2.2.1 := by
            simpa [cellEvent, h1, h2] using hS₂ 2
          exact Set.disjoint_left.mp
            (pairwiseDisjoint_firstHit (intC n) (patStep2 q₁.1 q₁.2.1)
              hq₁.2.2.1 hq₂.2.2.1 h3)
            (hS₁ 2) hS₂'
        · push Not at h3
          have h4 : q₁.2.2.2 ≠ q₂.2.2.2 := fun h4 ↦
            hne (Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4)))
          have hS₂' : S ∈ firstHit (intD n) (patStep3 q₁.1 q₁.2.1) q₂.2.2.2 := by
            simpa [cellEvent, h1, h2] using hS₂ 3
          exact Set.disjoint_left.mp
            (pairwiseDisjoint_firstHit (intD n) (patStep3 q₁.1 q₁.2.1)
              hq₁.2.2.2 hq₂.2.2.2 h4)
            (hS₁ 3) hS₂'
  have hcell_prob {q : ℕ × ℕ × ℕ × ℕ} (hq : q ∈ Q) :
      μ.real (cell q) =
        μ.real (firstHit (intA n) patStep0 q.1) *
        μ.real (firstHit (intB n) (patStep1 q.1) q.2.1) *
        μ.real (firstHit (intC n) (patStep2 q.1 q.2.1) q.2.2.1) *
        μ.real (firstHit (intD n) (patStep3 q.1 q.2.1) q.2.2.2) := by
    obtain ⟨ha, hb, hc, hd⟩ := by simpa [Q] using hq
    have hind := setBernoulli_real_biInter_indep_of_pairwiseDisjoint u p Finset.univ
      (stepBlock n) hblock_disj (cellEvent q)
      (fun s _ ↦ by fin_cases s <;> exact measurableSet_firstHit _ _ _)
      (fun s _ S ↦ by
        fin_cases s
        · exact mem_firstHit_inter_iff h0_block ha S
        · exact mem_firstHit_inter_iff (h1_block ha) hb S
        · exact mem_firstHit_inter_iff (h2_block ha hb) hc S
        · exact mem_firstHit_inter_iff (h3_block ha hb) hd S)
    rw [hind, Fin.prod_univ_four]
    dsimp [cellEvent, μ]
  have hunion_sub : (⋃ q ∈ Q, cell q) ⊆
      {S : Set ℕ | ∃ a ∈ intA n, ∃ b ∈ intB n, ∃ c ∈ intC n, ∃ d ∈ intD n,
        (schurPattern a b c d : Set ℕ) ⊆ S} := by
    intro S hS
    simp only [Set.mem_iUnion, exists_prop] at hS
    obtain ⟨q, hq, hSq⟩ := hS
    obtain ⟨ha, hb, hc, hd⟩ := by simpa [Q] using hq
    simp only [cell, Set.mem_iInter, Finset.mem_univ, forall_true_left] at hSq
    refine ⟨q.1, ha, q.2.1, hb, q.2.2.1, hc, q.2.2.2, hd, ?_⟩
    rw [← union_patSteps_eq_schurPattern]
    push_cast
    exact Set.union_subset (Set.union_subset (Set.union_subset (hSq 0).1 (hSq 1).1) (hSq 2).1)
      (hSq 3).1
  have hle_union : μ.real (⋃ q ∈ Q, cell q) ≤
      μ.real {S : Set ℕ | ∃ a ∈ intA n, ∃ b ∈ intB n, ∃ c ∈ intC n, ∃ d ∈ intD n,
        (schurPattern a b c d : Set ℕ) ⊆ S} :=
    measureReal_mono hunion_sub
  rw [measureReal_biUnion_finset_eq μ hcell_disj (fun q _ ↦ hcell_meas q)] at hle_union
  refine le_trans ?_ hle_union
  apply le_of_eq
  symm
  calc
    ∑ q ∈ Q, μ.real (cell q)
        = ∑ q ∈ Q,
            μ.real (firstHit (intA n) patStep0 q.1) *
            μ.real (firstHit (intB n) (patStep1 q.1) q.2.1) *
            μ.real (firstHit (intC n) (patStep2 q.1 q.2.1) q.2.2.1) *
            μ.real (firstHit (intD n) (patStep3 q.1 q.2.1) q.2.2.2) :=
      Finset.sum_congr rfl fun q hq ↦ hcell_prob hq
    _ = ∑ a ∈ intA n, ∑ b ∈ intB n, ∑ c ∈ intC n, ∑ d ∈ intD n,
          (μ.real (firstHit (intA n) patStep0 a) *
            μ.real (firstHit (intB n) (patStep1 a) b) *
            μ.real (firstHit (intC n) (patStep2 a b) c)) *
            μ.real (firstHit (intD n) (patStep3 a b) d) := by
      simp only [Q, Finset.sum_product]
    _ = ∑ a ∈ intA n, ∑ b ∈ intB n, ∑ c ∈ intC n,
          (μ.real (firstHit (intA n) patStep0 a) *
            μ.real (firstHit (intB n) (patStep1 a) b) *
            μ.real (firstHit (intC n) (patStep2 a b) c)) *
          (1 - (1 - (p : ℝ) ^ 6) ^ #(intD n)) := by
      refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦
        Finset.sum_congr rfl fun c _ ↦ ?_
      rw [← Finset.mul_sum, sum_setBernoulli_real_firstHit p (h3_disj ha hb)
        (fun d hd ↦ (h3_block ha hb d hd).trans (hblock_u 3)) (h3_card ha hb)]
    _ = ∑ a ∈ intA n, ∑ b ∈ intB n,
          (μ.real (firstHit (intA n) patStep0 a) *
            μ.real (firstHit (intB n) (patStep1 a) b)) *
          (1 - (1 - (p : ℝ) ^ 5) ^ #(intC n)) *
          (1 - (1 - (p : ℝ) ^ 6) ^ #(intD n)) := by
      refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum,
        sum_setBernoulli_real_firstHit p (h2_disj ha hb)
          (fun c hc ↦ (h2_block ha hb c hc).trans (hblock_u 2)) (h2_card ha hb)]
    _ = ∑ a ∈ intA n,
          μ.real (firstHit (intA n) patStep0 a) *
          (1 - (1 - (p : ℝ) ^ 2) ^ #(intB n)) *
          (1 - (1 - (p : ℝ) ^ 5) ^ #(intC n)) *
          (1 - (1 - (p : ℝ) ^ 6) ^ #(intD n)) := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum,
        sum_setBernoulli_real_firstHit p (h1_disj ha)
          (fun b hb ↦ (h1_block ha b hb).trans (hblock_u 1)) (h1_card ha)]
    _ = (1 - (1 - (p : ℝ)) ^ #(intA n)) *
          (1 - (1 - (p : ℝ) ^ 2) ^ #(intB n)) *
          (1 - (1 - (p : ℝ) ^ 5) ^ #(intC n)) *
          (1 - (1 - (p : ℝ) ^ 6) ^ #(intD n)) := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
        sum_setBernoulli_real_firstHit p h0_disj
          (fun a ha ↦ (h0_block a ha).trans (hblock_u 0)) h0_card, pow_one]

private lemma tendsto_prob_mul_rpow_atTop {p : ℕ → unitInterval}
    (hp : (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 11 : ℝ))) =o[atTop] fun n : ℕ ↦ (p n : ℝ)) :
    Tendsto (fun n : ℕ ↦ (p n : ℝ) * (n : ℝ) ^ (1 / 11 : ℝ)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  let B : ℝ := max M 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((hp.bound (div_pos zero_lt_one hB)).and (eventually_ge_atTop 1))
  refine ⟨N, fun n hn ↦ (le_max_left M 1).trans ?_⟩
  obtain ⟨hbnd, h1⟩ := hN n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast h1
  have hrpow_pos : 0 < (n : ℝ) ^ (1 / 11 : ℝ) := Real.rpow_pos_of_pos hn_pos _
  have hneg_pos : 0 < (n : ℝ) ^ (-(1 / 11 : ℝ)) := Real.rpow_pos_of_pos hn_pos _
  rw [Real.norm_of_nonneg hneg_pos.le, Real.norm_of_nonneg (p n).2.1] at hbnd
  have h1' := mul_le_mul_of_nonneg_right hbnd hrpow_pos.le
  have hmul : (n : ℝ) ^ (-(1 / 11 : ℝ)) * (n : ℝ) ^ (1 / 11 : ℝ) = 1 := by
    rw [← Real.rpow_add hn_pos]; norm_num
  rw [hmul, mul_assoc, div_eq_inv_mul, mul_one] at h1'
  simpa only [mul_one] using (le_inv_mul_iff₀ hB).mp h1'

private lemma tendsto_one_sub_pow_one {p : ℕ → unitInterval} {m : ℕ → ℕ} {k : ℕ}
    (htend : Tendsto (fun n : ℕ ↦ (p n : ℝ) ^ k * (m n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ ↦ 1 - (1 - (p n : ℝ) ^ k) ^ m n) atTop (𝓝 1) := by
  suffices hzero : Tendsto (fun n : ℕ ↦ (1 - (p n : ℝ) ^ k) ^ m n) atTop (𝓝 0) by
    simpa using tendsto_const_nhds.sub hzero
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-((p n : ℝ) ^ k * (m n : ℝ)))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp htend)
  refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_) hexp <;>
    have hpk1 : (p n : ℝ) ^ k ≤ 1 := pow_le_one₀ (p n).2.1 (p n).2.2
  · exact pow_nonneg (sub_nonneg.mpr hpk1) (m n)
  · have h1 : 1 - (p n : ℝ) ^ k ≤ Real.exp (-(p n : ℝ) ^ k) := by
      linarith [Real.add_one_le_exp (-(p n : ℝ) ^ k)]
    calc
      (1 - (p n : ℝ) ^ k) ^ m n ≤ (Real.exp (-(p n : ℝ) ^ k)) ^ m n :=
        pow_le_pow_left₀ (sub_nonneg.mpr hpk1) h1 (m n)
      _ = Real.exp (-((p n : ℝ) ^ k * (m n : ℝ))) := by rw [← Real.exp_nat_mul]; ring_nf

private lemma tendsto_step_factor_one {p : ℕ → unitInterval} {I : ℕ → Finset ℕ} {k : ℕ}
    {c₀ γ : ℝ} (hk : k ≠ 0) (hc₀ : 0 < c₀) (hγ : (k : ℝ) / 11 ≤ γ)
    (hq : Tendsto (fun n : ℕ ↦ (p n : ℝ) * (n : ℝ) ^ (1 / 11 : ℝ)) atTop atTop)
    (hcard : ∀ᶠ n : ℕ in atTop, c₀ * (n : ℝ) ^ γ ≤ (#(I n) : ℝ)) :
    Tendsto (fun n : ℕ ↦ 1 - (1 - (p n : ℝ) ^ k) ^ #(I n)) atTop (𝓝 1) := by
  refine tendsto_one_sub_pow_one (tendsto_atTop_mono' atTop ?_
    (Tendsto.const_mul_atTop hc₀ ((tendsto_pow_atTop hk).comp hq)))
  filter_upwards [hcard, eventually_ge_atTop 1] with n hIn h1
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hp0 : 0 ≤ (p n : ℝ) ^ k := pow_nonneg (p n).2.1 k
  have hrpow : ((n : ℝ) ^ (1 / 11 : ℝ)) ^ k = (n : ℝ) ^ ((k : ℝ) / 11) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, one_div_mul_eq_div]
  have hle_γ : (n : ℝ) ^ ((k : ℝ) / 11) ≤ (n : ℝ) ^ γ :=
    Real.rpow_le_rpow_of_exponent_le hn1 hγ
  calc
    c₀ * ((p n : ℝ) * (n : ℝ) ^ (1 / 11 : ℝ)) ^ k
        = (p n : ℝ) ^ k * (c₀ * (n : ℝ) ^ ((k : ℝ) / 11)) := by rw [mul_pow, hrpow]; ring
    _ ≤ (p n : ℝ) ^ k * (c₀ * (n : ℝ) ^ γ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle_γ hc₀.le) hp0
    _ ≤ (p n : ℝ) ^ k * (#(I n) : ℝ) := mul_le_mul_of_nonneg_left hIn hp0

/-- When `n ^ (-1 / 11) = o(p)`, the random set `[n]_p` asymptotically almost surely contains
`schurPattern a b c d` for some `a ∈ intA n`, `b ∈ intB n`, `c ∈ intC n`, `d ∈ intD n`. -/
theorem tendsto_one_exists_schurPattern_intervals (p : ℕ → unitInterval)
    (hp : (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 11 : ℝ))) =o[atTop] fun n : ℕ ↦ (p n : ℝ)) :
    Tendsto (fun n : ℕ ↦
      (setBer((Finset.Icc 1 n : Set ℕ), p n)).real
        {S : Set ℕ | ∃ a ∈ intA n, ∃ b ∈ intB n, ∃ c ∈ intC n, ∃ d ∈ intD n,
          (schurPattern a b c d : Set ℕ) ⊆ S})
      atTop (𝓝 1) := by
  have hq := tendsto_prob_mul_rpow_atTop hp
  have hδ_pos : 0 < schurDelta := by norm_num [schurDelta]
  have ht1 : Tendsto (fun n : ℕ ↦ 1 - (1 - (p n : ℝ)) ^ #(intA n)) atTop (𝓝 1) := by
    simpa [pow_one] using tendsto_step_factor_one (k := 1) (by decide) (by positivity)
      (by norm_num) hq (eventually_card_base_intervals.mono fun _ h ↦ h.1)
  have ht2 := tendsto_step_factor_one (k := 2) (by decide) (by positivity)
    (by norm_num) hq (eventually_card_base_intervals.mono fun _ h ↦ h.2.1)
  have ht5 := tendsto_step_factor_one (k := 5) (by decide) (by positivity)
    (by norm_num) hq (eventually_card_base_intervals.mono fun _ h ↦ h.2.2.1)
  have ht6 := tendsto_step_factor_one (k := 6) (by decide) (by positivity)
    (by norm_num) hq (eventually_card_base_intervals.mono fun _ h ↦ h.2.2.2)
  have hprod : Tendsto (fun n : ℕ ↦
      (1 - (1 - (p n : ℝ)) ^ #(intA n)) *
      (1 - (1 - (p n : ℝ) ^ 2) ^ #(intB n)) *
      (1 - (1 - (p n : ℝ) ^ 5) ^ #(intC n)) *
      (1 - (1 - (p n : ℝ) ^ 6) ^ #(intD n))) atTop (𝓝 1) := by
    simpa using ((ht1.mul ht2).mul ht5).mul ht6
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hprod tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_intervals_disjoint_and_subset, eventually_schurIntervals_properties,
      eventually_ge_atTop 1] with n ⟨hsub, hdisj⟩ ⟨_, _, hC_ne, hD_ne, _⟩ h1
    exact step_probability_lower_bound (p n) h1 hC_ne hD_ne hsub hdisj
  · exact Eventually.of_forall fun _ ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- When `n ^ (-1 / 11) = o(p)`, the random set `[n]_p` asymptotically almost surely contains a
configuration `schurPattern a b c d` for some `a, b, c, d ∈ Finset.Icc 1 n`. -/
theorem tendsto_one_exists_schurPattern (p : ℕ → unitInterval)
    (hp : (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 11 : ℝ))) =o[atTop] fun n : ℕ ↦ (p n : ℝ)) :
    Tendsto (fun n : ℕ ↦
      (setBer((Finset.Icc 1 n : Set ℕ), p n)).real
        {S : Set ℕ | ∃ a ∈ Finset.Icc 1 n, ∃ b ∈ Finset.Icc 1 n, ∃ c ∈ Finset.Icc 1 n,
          ∃ d ∈ Finset.Icc 1 n, (schurPattern a b c d : Set ℕ) ⊆ S})
      atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_one_exists_schurPattern_intervals p hp) tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  filter_upwards [eventually_intervals_disjoint_and_subset] with n ⟨hsub, _⟩
  exact measureReal_mono fun S ⟨a, ha, b, hb, c, hc, d, hd, hS⟩ ↦
    ⟨a, hsub 0 ha, b, hsub 1 hb, c, hsub 3 hc, d, hsub 8 hd, hS⟩

/-- Non-degenerate `(1)`-statement for two colors: when `n ^ (-1 / 11) = o(p)`, the binomial
random subset `[n]_p` is asymptotically almost surely non-degenerate two-color product-Schur. -/
theorem theorem_1_2_one_nondegen (p : ℕ → unitInterval)
    (hp : (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 11 : ℝ))) =o[atTop] fun n : ℕ ↦ (p n : ℝ)) :
    Tendsto (fun n : ℕ ↦
      (setBer((Finset.Icc 1 n : Set ℕ), p n)).real {S : Set ℕ | NondegenProductSchur S})
      atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_one_exists_schurPattern_intervals p hp) tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  filter_upwards [eventually_intervals_disjoint_and_subset, eventually_ge_atTop 1] with
    n ⟨_, hdisj⟩ h1
  refine measureReal_mono fun S ⟨a, ha, b, hb, c, hc, d, hd, hS⟩ ↦ ?_
  have hinj : Function.Injective (schurPatternTerm a b c d) := fun i j heq ↦ by
    by_contra hij
    exact Finset.disjoint_left.mp (hdisj trivial trivial hij)
      (schurPatternTerm_mem_patternInterval h1 ha hb hc hd i)
      (heq ▸ schurPatternTerm_mem_patternInterval h1 ha hb hc hd j)
  have hcard : #(schurPattern a b c d) = 14 :=
    (injective_schurPatternTerm_iff_card_eq a b c d).mp hinj
  exact (nondegenProductSchur_schurPattern hcard).mono hS

/-- Two-color `(1)`-statement: when `n ^ (-1 / 11) = o(p)`, the binomial random subset `[n]_p` is
asymptotically almost surely two-color product-Schur. -/
theorem theorem_1_2_one (p : ℕ → unitInterval)
    (hp : (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 11 : ℝ))) =o[atTop] fun n : ℕ ↦ (p n : ℝ)) :
    Tendsto (fun n : ℕ ↦
      (setBer((Finset.Icc 1 n : Set ℕ), p n)).real {S : Set ℕ | ProductSchur S})
      atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (theorem_1_2_one_nondegen p hp) tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  exact Eventually.of_forall fun _ ↦ measureReal_mono fun _ hS ↦ hS.isProductSchur

end OneStatement

end Papers.arxiv_2512_04916
