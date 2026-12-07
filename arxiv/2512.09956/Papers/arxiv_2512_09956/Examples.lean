module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Clader, Vanessa Jelmyer, "The
   Two-Step Property and the Mathematics of Musical Scale Size", arXiv:2512.09956 (v2),
   https://arxiv.org/abs/2512.09956. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09956.DeletionAndMain

import Mathlib.Tactic.NormNum

/-!
# Concrete Musical Scale Examples and Step-Ratio Verifications

This module verifies the concrete musical scale examples and step-ratio formulas stated in
Sections 1 and 2.2 of Clader and Jelmyer (`2StepProperty.tex`):

- `Papers.arxiv_2512_09956.hasTwoStepProperty_small_examples`: verification that the
  $5$-note (pentatonic), $7$-note (diatonic), $12$-note (chromatic), $17$-note, $29$-note,
  and $41$-note Pythagorean scales have the $2$-step property whereas the $6$-note scale does not.
- `Papers.arxiv_2512_09956.pythagoreanScale_five_six_stepRatios`: explicit sorted note lists
  and consecutive step ratios for $P_5$ and $P_6$ (`Section 2.2`, lines 225–234).
- `Papers.arxiv_2512_09956.stepRatios_twelve_and_seven`: explicit step ratios for $P_{12}$
  ($I_4^{-1} = 3^{-5}/2^{-8}$ and $J_4^{-1} = 3^7/2^{11}$) and $P_7$ ($I_4^{-1}$ and
  $J_4^{-1} I_4^{-1} = 9/8$) from `Remark 1` (lines 118–120).

## Source correspondence

- `2StepProperty.tex` (Section 1, lines 94–96 and Remark 1,
  lines 116–122; Section 2.2, lines 220–235).

## Formalization notes

- In `2StepProperty.tex` (Section 2.2, line 233), the first distinct step ratio of $P_6$ is
  printed as $3^2 / 2^0$; `pythagoreanScale_five_six_stepRatios` verifies that the actual
  ratios of $P_6$ are $3^2 / 2^3$, $3^{-3} / 2^{-5}$, and $3^{-5} / 2^{-8}$. See
  `Papers/arxiv_2512_09956/README.md`.
-/

@[expose] public section

namespace Papers.arxiv_2512_09956

/-- Concrete verification of `Theorem \ref{thm:main}` for small scale sizes:
`5, 7, 12, 17, 29, 41` have the $2$-step property, whereas `6` does not. -/
theorem hasTwoStepProperty_small_examples :
    HasTwoStepProperty 5 ∧
    ¬HasTwoStepProperty 6 ∧
    HasTwoStepProperty 7 ∧
    HasTwoStepProperty 12 ∧
    HasTwoStepProperty 17 ∧
    HasTwoStepProperty 29 ∧
    HasTwoStepProperty 41 := by
  obtain ⟨_, _, _, hk3, hk4, hk5⟩ := initial_cfDigits
  obtain ⟨_, ⟨_, hb3⟩, ⟨_, hb4⟩, ⟨_, hb5⟩⟩ := initial_convNum_convDen
  have h5 : HasTwoStepProperty 5 := by
    rw [← hb3]; exact convergent_hasTwoStepProperty (i := 3) (by omega)
  have h7 : HasTwoStepProperty 7 := by
    have h7eq : convDen 4 - 1 * convDen 3 = 7 := by rw [hb4, hb3]
    rw [← h7eq]
    exact deletion_hasTwoStepProperty (i := 4) (k := 1) (by omega) (by rw [hk4])
  have h12 : HasTwoStepProperty 12 := by
    rw [← hb4]; exact convergent_hasTwoStepProperty (i := 4) (by omega)
  have h17 : HasTwoStepProperty 17 := by
    have h17eq : convDen 5 - 2 * convDen 4 = 17 := by rw [hb5, hb4]
    rw [← h17eq]
    exact deletion_hasTwoStepProperty (i := 5) (k := 2) (by omega) (by rw [hk5])
  have h29 : HasTwoStepProperty 29 := by
    have h29eq : convDen 5 - 1 * convDen 4 = 29 := by rw [hb5, hb4]
    rw [← h29eq]
    exact deletion_hasTwoStepProperty (i := 5) (k := 1) (by omega) (by rw [hk5]; omega)
  have h41 : HasTwoStepProperty 41 := by
    rw [← hb5]; exact convergent_hasTwoStepProperty (i := 5) (by omega)
  have h6 : ¬HasTwoStepProperty 6 :=
    intermediate_not_hasTwoStepProperty (i := 4) (k := 2) (n := 6)
      (by omega) (by omega) (by rw [hk4])
      (by rw [hb3]; omega) (by rw [hb4, hb3]; omega) (by rw [hb4, hb3]; omega)
  exact ⟨h5, h6, h7, h12, h17, h29, h41⟩

/-- Explicit sorted note list and successive step ratios for the $5$-note and $6$-note
Pythagorean scales (`Section 2.2`, lines 225–234 of `2StepProperty.tex`):
- $P_5 = [1, 9/8, 81/64, 3/2, 27/16, 2]$ with step ratios $[3^2/2^3, 3^2/2^3, 3^{-3}/2^{-5},
  3^2/2^3, 3^{-3}/2^{-5}]$;
- $P_6 = [1, 9/8, 81/64, 3/2, 27/16, 243/128, 2]$ with step ratios $[3^2/2^3, 3^2/2^3,
  3^{-3}/2^{-5}, 3^2/2^3, 3^2/2^3, 3^{-5}/2^{-8}]$. -/
theorem pythagoreanScale_five_six_stepRatios :
    pythagoreanScale 5 = [1, 9 / 8, 81 / 64, 3 / 2, 27 / 16, 2] ∧
    stepRatios (pythagoreanScale 5) =
      [(3 : ℚ) ^ 2 / (2 : ℚ) ^ 3, (3 : ℚ) ^ 2 / (2 : ℚ) ^ 3,
       (3 : ℚ) ^ (-3 : ℤ) / (2 : ℚ) ^ (-5 : ℤ),
       (3 : ℚ) ^ 2 / (2 : ℚ) ^ 3, (3 : ℚ) ^ (-3 : ℤ) / (2 : ℚ) ^ (-5 : ℤ)] ∧
    pythagoreanScale 6 = [1, 9 / 8, 81 / 64, 3 / 2, 27 / 16, 243 / 128, 2] ∧
    stepRatios (pythagoreanScale 6) =
      [(3 : ℚ) ^ 2 / (2 : ℚ) ^ 3, (3 : ℚ) ^ 2 / (2 : ℚ) ^ 3,
       (3 : ℚ) ^ (-3 : ℤ) / (2 : ℚ) ^ (-5 : ℤ),
       (3 : ℚ) ^ 2 / (2 : ℚ) ^ 3, (3 : ℚ) ^ 2 / (2 : ℚ) ^ 3,
       (3 : ℚ) ^ (-5 : ℤ) / (2 : ℚ) ^ (-8 : ℤ)] := by
  have h1 : pythagoreanNote 1 1 = 3 / 2 := by rw [pythagoreanNote_def]; norm_num
  have h2 : pythagoreanNote 2 3 = 9 / 8 := by rw [pythagoreanNote_def]; norm_num
  have h3 : pythagoreanNote 3 4 = 27 / 16 := by rw [pythagoreanNote_def]; norm_num
  have h4 : pythagoreanNote 4 6 = 81 / 64 := by rw [pythagoreanNote_def]; norm_num
  have h5 : pythagoreanNote 5 7 = 243 / 128 := by rw [pythagoreanNote_def]; norm_num
  have hP5 : pythagoreanScale 5 = [1, 9 / 8, 81 / 64, 3 / 2, 27 / 16, 2] := by
    refine pythagoreanScale_eq_of_pairwise_lt (by norm_num)
      (by repeat' constructor <;> norm_num) rfl ?_
    intro q hq
    rw [mem_pythagoreanScaleFinset_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, 0, by norm_num, by simp⟩
    · exact ⟨2, 3, by norm_num, by rw [h2]; norm_num, by rw [h2]; norm_num, h2.symm⟩
    · exact ⟨4, 6, by norm_num, by rw [h4]; norm_num, by rw [h4]; norm_num, h4.symm⟩
    · exact ⟨1, 1, by norm_num, by rw [h1]; norm_num, by rw [h1]; norm_num, h1.symm⟩
    · exact ⟨3, 4, by norm_num, by rw [h3]; norm_num, by rw [h3]; norm_num, h3.symm⟩
    · exact ⟨0, -1, by norm_num, by simp⟩
  have hP6 : pythagoreanScale 6 = [1, 9 / 8, 81 / 64, 3 / 2, 27 / 16, 243 / 128, 2] := by
    refine pythagoreanScale_eq_of_pairwise_lt (by norm_num)
      (by repeat' constructor <;> norm_num) rfl ?_
    intro q hq
    rw [mem_pythagoreanScaleFinset_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, 0, by norm_num, by simp⟩
    · exact ⟨2, 3, by norm_num, by rw [h2]; norm_num, by rw [h2]; norm_num, h2.symm⟩
    · exact ⟨4, 6, by norm_num, by rw [h4]; norm_num, by rw [h4]; norm_num, h4.symm⟩
    · exact ⟨1, 1, by norm_num, by rw [h1]; norm_num, by rw [h1]; norm_num, h1.symm⟩
    · exact ⟨3, 4, by norm_num, by rw [h3]; norm_num, by rw [h3]; norm_num, h3.symm⟩
    · exact ⟨5, 7, by norm_num, by rw [h5]; norm_num, by rw [h5]; norm_num, h5.symm⟩
    · exact ⟨0, -1, by norm_num, by simp⟩
  refine ⟨hP5, ?_, hP6, ?_⟩
  · rw [hP5]; norm_num
  · rw [hP6]; norm_num

/-- Explicit step sizes for the $12$-note chromatic and $7$-note diatonic Pythagorean scales
(`Remark 1`, lines 118–120 of `2StepProperty.tex`):
- $I_4^{-1} = 3^{-5} / 2^{-8}$ and $J_4^{-1} = 3^7 / 2^{11}$ are the two step sizes of $P_{12}$;
- $I_4^{-1} = 3^{-5} / 2^{-8}$ and $J_4^{-1} I_4^{-1} = 9 / 8$ are the two step sizes of $P_7$. -/
theorem stepRatios_twelve_and_seven :
    (∀ r ∈ stepRatios (pythagoreanScale 12),
      r = (3 : ℚ) ^ (-5 : ℤ) / (2 : ℚ) ^ (-8 : ℤ) ∨
      r = (3 : ℚ) ^ 7 / (2 : ℚ) ^ 11) ∧
    (∀ r ∈ stepRatios (pythagoreanScale 7),
      r = (3 : ℚ) ^ (-5 : ℤ) / (2 : ℚ) ^ (-8 : ℤ) ∨
      r = 9 / 8) := by
  obtain ⟨_, _, _, _, hk4, _⟩ := initial_cfDigits
  obtain ⟨_, ⟨ha3, hb3⟩, ⟨ha4, hb4⟩, _⟩ := initial_convNum_convDen
  have hI4_inv : (stepI 4)⁻¹ = (3 : ℚ) ^ (-5 : ℤ) / (2 : ℚ) ^ (-8 : ℤ) := by
    rw [stepI_def, pythagoreanNote_def, show (4 : ℕ) - 1 = 3 by rfl, hb3, ha3]
    norm_num
  have hJ4_inv : (stepJ 4)⁻¹ = (3 : ℚ) ^ 7 / (2 : ℚ) ^ 11 := by
    rw [stepJ_def, pythagoreanNote_def, pythagoreanNote_def,
      show (4 : ℕ) - 1 = 3 by rfl, hb3, ha3, hb4, ha4]
    norm_num
  have hJI4_inv : (stepJ 4)⁻¹ * (stepI 4)⁻¹ ^ 1 = 9 / 8 := by
    rw [pow_one, hJ4_inv, hI4_inv]
    norm_num
  constructor
  · intro r hr
    rw [← hb4] at hr
    have hv := convergent_step_values (i := 4) (by omega) r hr
    simp only [show ¬Odd 4 by decide, ↓reduceIte] at hv
    rcases hv with rfl | rfl
    · exact Or.inl hI4_inv
    · exact Or.inr hJ4_inv
  · intro r hr
    have h7eq : convDen 4 - 1 * convDen 3 = 7 := by rw [hb4, hb3]
    have hv := deletion_step_values (i := 4) (k := 1) (n := 7)
      (by omega) le_rfl (by rw [hk4]) h7eq.symm r hr
    simp only [show ¬Odd 4 by decide, ↓reduceIte] at hv
    rcases hv with rfl | rfl
    · exact Or.inl hI4_inv
    · exact Or.inr hJI4_inv

end Papers.arxiv_2512_09956
