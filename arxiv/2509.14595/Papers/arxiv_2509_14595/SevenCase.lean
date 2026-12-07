module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keane Maverick Irawan (Keane Maverick),
   "Monochromatic 4-AP avoidance in 2-colorings of Z/pZ for primes p >= 5 and a computation of
   W_c(4,2)", arXiv:2509.14595 (v2), https://arxiv.org/abs/2509.14595. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4
   (licensed under Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Data.Fintype.Perm
public import Papers.arxiv_2509_14595.Preliminaries

/-!
# Monochromatic 4-AP Avoidance and Orbit Enumeration for `p = 7`

This module formalizes the complete resolution of monochromatic `4`-term arithmetic progression
(`4`-AP) avoidance on the prime cycle `ZMod 7` and its periodic lifting to `ℤ`, strictly inside
`namespace Papers.arxiv_2509_14595`:

1. **Explicit period-`7` witnesses**: the residue words `sevenWitness` (`BBBRBRR`) and
   `sevenWitnessSwap` (`BBRBRRR`), related by `(DihedralGroup.sr 1, Equiv.swap false true)`.
2. **Global avoidance for steps not divisible by `7`**: verification of
   `avoidsNonzeroFourAP_sevenWitness` and `avoidsNondegFourAP_sevenWitness` on `ZMod 7`, lifting
   to `avoidsMonoFourAPNondiv_periodicColoring_sevenWitness` and
   `not_isMonoFourAP_periodicColoring_sevenWitness` on `ℤ`.
3. **Mixed `4`-AP avoidance and minimal period `7`**: mixed avoidance
   `avoidsMixedFourAP_periodicColoring_sevenWitness`, divergence of the mixed van der Waerden
   quantity `mixedFourVanDerWaerden_eq_top_of_not_seven_dvd`, lower bound
   `seven_le_period_of_avoidsMonoFourAPNondiv`, and exact minimal period
   `isLeast_period_avoidsMonoFourAPNondiv_seven`.
4. **Solution enumeration and symmetry orbits**: boundary normalization and unit propagation
   identifying all valid words on `ZMod 7` as a single free orbit of size `28` under
   `DihedralGroup 7 × Equiv.Perm Bool` (`setOf_avoidsNonzeroFourAP_seven_eq_prod_orbit`,
   `card_avoidsNonzeroFourAP_seven`, `card_dihedralSwapOrbits_avoidsNonzeroFourAP_seven`),
   decomposing into `2` disjoint free `DihedralGroup 7`-orbits represented by `sevenWitness` and
   `sevenWitnessSwap` (`stabilizer_eq_bot_of_avoidsNonzeroFourAP_seven`,
   `setOf_avoidsNonzeroFourAP_seven_eq_orbit_union`,
   `disjoint_orbit_sevenWitness_sevenWitnessSwap`,
   `card_dihedralOrbits_avoidsNonzeroFourAP_seven`), together with the corresponding
   `AvoidsNondegFourAP` counts.

## Main declarations

- `sevenWitness`, `sevenWitnessSwap`, `sevenWitness_def`, `sevenWitnessSwap_def`: explicit
  length-`7` Boolean words `BBBRBRR` and `BBRBRRR`.
- `avoidsNonzeroFourAP_sevenWitness`, `avoidsNondegFourAP_sevenWitness`,
  `avoidsNonzeroFourAP_sevenWitnessSwap`, `avoidsNondegFourAP_sevenWitnessSwap`,
  `avoidsMonoFourAPNondiv_periodicColoring_sevenWitness`,
  `not_isMonoFourAP_periodicColoring_sevenWitness`: residue and global `ℤ` avoidance for
  `sevenWitness`.
- `avoidsMixedFourAP_periodicColoring_sevenWitness`,
  `mixedFourVanDerWaerden_eq_top_of_not_seven_dvd`: mixed `4`-AP avoidance and
  `W_{D_R, D_B}(2, 4) = ⊤` for step sets avoiding multiples of `7`.
- `seven_le_period_of_avoidsMonoFourAPNondiv`, `isLeast_period_avoidsMonoFourAPNondiv_seven`:
  minimal period `7` among periodic avoiding colorings.
- `card_avoidsNonzeroFourAP_seven`, `card_avoidsNondegFourAP_seven`,
  `stabilizer_eq_bot_of_avoidsNonzeroFourAP_seven`,
  `setOf_avoidsNonzeroFourAP_seven_eq_orbit_union`,
  `disjoint_orbit_sevenWitness_sevenWitnessSwap`,
  `card_dihedralOrbits_avoidsNonzeroFourAP_seven`,
  `card_dihedralOrbits_avoidsNondegFourAP_seven`,
  `setOf_avoidsNonzeroFourAP_seven_eq_prod_orbit`,
  `card_dihedralSwapOrbits_avoidsNonzeroFourAP_seven`,
  `card_dihedralSwapOrbits_avoidsNondegFourAP_seven`: complete enumeration (`28` words) and
  `D_7` / `D_7 × ⟨τ⟩` orbit decompositions (`2` and `1` orbits).

## Source correspondence

- `\label{thm:p7-existence}`: `sevenWitness`, `avoidsNonzeroFourAP_sevenWitness`,
  `avoidsNondegFourAP_sevenWitness`, `avoidsMonoFourAPNondiv_periodicColoring_sevenWitness`,
  `not_isMonoFourAP_periodicColoring_sevenWitness`.
- `\label{cor:mixed}`: `avoidsMixedFourAP_periodicColoring_sevenWitness`,
  `mixedFourVanDerWaerden_eq_top_of_not_seven_dvd`.
- `\label{cor:min7}`: `seven_le_period_of_avoidsMonoFourAPNondiv`,
  `isLeast_period_avoidsMonoFourAPNondiv_seven`.
- `\label{thm:p7-enum}`:
  `sevenWitnessSwap`, `card_avoidsNonzeroFourAP_seven`, `card_avoidsNondegFourAP_seven`,
  `stabilizer_eq_bot_of_avoidsNonzeroFourAP_seven`,
  `setOf_avoidsNonzeroFourAP_seven_eq_orbit_union`,
  `disjoint_orbit_sevenWitness_sevenWitnessSwap`,
  `card_dihedralOrbits_avoidsNonzeroFourAP_seven`,
  `card_dihedralOrbits_avoidsNondegFourAP_seven`,
  `setOf_avoidsNonzeroFourAP_seven_eq_prod_orbit`,
  `card_dihedralSwapOrbits_avoidsNonzeroFourAP_seven`,
  `card_dihedralSwapOrbits_avoidsNondegFourAP_seven`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_14595

open scoped Papers.arxiv_2509_14595

/-! ### 1. Explicit witnesses and period-`7` avoidance -/

/-- The length-`7` witness word `BBBRBRR` (`[false, false, false, true, false, true, true]`) on
`ZMod 7`, with `false` encoding blue (`B`) and `true` encoding red (`R`). -/
@[expose] def sevenWitness : ZMod 7 → Bool :=
  wordOfList [false, false, false, true, false, true, true]

/-- Definitional equality for `sevenWitness`. -/
theorem sevenWitness_def :
    sevenWitness = wordOfList [false, false, false, true, false, true, true] := rfl

@[simp, grind =] theorem sevenWitness_apply (i : ZMod 7) :
    sevenWitness i = [false, false, false, true, false, true, true].getD i.val false := rfl

/-- The second `DihedralGroup 7`-orbit representative `BBRBRRR`
(`[false, false, true, false, true, true, true]`) on `ZMod 7`, obtained from `sevenWitness` by
reversing and swapping colors. -/
@[expose] def sevenWitnessSwap : ZMod 7 → Bool :=
  wordOfList [false, false, true, false, true, true, true]

/-- Definitional equality for `sevenWitnessSwap`. -/
theorem sevenWitnessSwap_def :
    sevenWitnessSwap = wordOfList [false, false, true, false, true, true, true] := rfl

@[simp, grind =] theorem sevenWitnessSwap_apply (i : ZMod 7) :
    sevenWitnessSwap i = [false, false, true, false, true, true, true].getD i.val false := rfl

/-- Reversal `DihedralGroup.sr 1` combined with global color swap `Equiv.swap false true` carries
`sevenWitness` (`BBBRBRR`) to `sevenWitnessSwap` (`BBRBRRR`). -/
theorem sr_one_swap_smul_sevenWitness :
    ((DihedralGroup.sr 1, Equiv.swap false true) : DihedralGroup 7 × Equiv.Perm Bool) •
      sevenWitness = sevenWitnessSwap := by
  ext i
  fin_cases i <;> rfl

/-- The length-`7` word `sevenWitness` (`BBBRBRR`) avoids monochromatic `4`-APs for every nonzero
residue step in `ZMod 7`. -/
theorem avoidsNonzeroFourAP_sevenWitness : AvoidsNonzeroFourAP sevenWitness := by
  decide

/-- The length-`7` word `sevenWitness` (`BBBRBRR`) avoids all non-degenerate monochromatic residue
`4`-APs in `ZMod 7`. -/
theorem avoidsNondegFourAP_sevenWitness : AvoidsNondegFourAP sevenWitness :=
  avoidsNonzeroFourAP_sevenWitness.avoidsNondegFourAP

/-- The second representative `sevenWitnessSwap` (`BBRBRRR`) avoids monochromatic `4`-APs for every
nonzero residue step in `ZMod 7`. -/
theorem avoidsNonzeroFourAP_sevenWitnessSwap : AvoidsNonzeroFourAP sevenWitnessSwap := by
  rw [← sr_one_swap_smul_sevenWitness, avoidsNonzeroFourAP_prod_smul_iff]
  exact avoidsNonzeroFourAP_sevenWitness

/-- The second representative `sevenWitnessSwap` (`BBRBRRR`) avoids all non-degenerate
monochromatic residue `4`-APs in `ZMod 7`. -/
theorem avoidsNondegFourAP_sevenWitnessSwap : AvoidsNondegFourAP sevenWitnessSwap :=
  avoidsNonzeroFourAP_sevenWitnessSwap.avoidsNondegFourAP

/-- The period-`7` integer coloring lifted from `sevenWitness` (`BBBRBRR`) avoids monochromatic
`4`-APs for every integer step not divisible by `7`. -/
theorem avoidsMonoFourAPNondiv_periodicColoring_sevenWitness :
    AvoidsMonoFourAPNondiv 7 (periodicColoring sevenWitness) :=
  (avoidsMonoFourAPNondiv_periodicColoring_iff sevenWitness).mpr avoidsNonzeroFourAP_sevenWitness

/-- For every starting integer `a : ℤ` and step `d : ℤ` with `¬ (7 : ℤ) ∣ d`, the progression
`(a, a + d, a + 2 * d, a + 3 * d)` is not monochromatic under `periodicColoring sevenWitness`. -/
theorem not_isMonoFourAP_periodicColoring_sevenWitness {a d : ℤ} (hd : ¬ (7 : ℤ) ∣ d) :
    ¬ IsMonoFourAP (periodicColoring sevenWitness) a d :=
  avoidsMonoFourAPNondiv_periodicColoring_sevenWitness a d hd

/-! ### 2. Mixed `4`-AP avoidance and minimal period `7`
-/

/-- For any positive step sets `D_R, D_B ⊆ {d : ℕ | 1 ≤ d ∧ ¬ 7 ∣ d}`, the period-`7` coloring
`periodicColoring sevenWitness` avoids red `4`-APs with steps in `D_R` and blue `4`-APs with steps
in `D_B`. -/
theorem avoidsMixedFourAP_periodicColoring_sevenWitness {D_R D_B : Set ℕ}
    (hR : D_R ⊆ {d : ℕ | 1 ≤ d ∧ ¬ 7 ∣ d}) (hB : D_B ⊆ {d : ℕ | 1 ≤ d ∧ ¬ 7 ∣ d}) :
    AvoidsMixedFourAP D_R D_B (periodicColoring sevenWitness) :=
  avoidsMonoFourAPNondiv_periodicColoring_sevenWitness.avoidsMixedFourAP
    (fun _ hd _ ↦ (hR hd).2) (fun _ hd _ ↦ (hB hd).2)

/-- Every positive integer period `T ≥ 1` of a `2`-coloring `c : ℤ → Bool` avoiding monochromatic
`4`-APs of all steps not divisible by `7` satisfies `7 ≤ T`. -/
theorem seven_le_period_of_avoidsMonoFourAPNondiv {T : ℕ} (hT : 1 ≤ T) {c : ℤ → Bool}
    (hper : Function.Periodic c (T : ℤ)) (hc : AvoidsMonoFourAPNondiv 7 c) :
    7 ≤ T :=
  prime_le_period_of_avoidsMonoFourAPNondiv (by decide) hT hper hc

/-- The minimal positive period among periodic `2`-colorings of `ℤ` avoiding monochromatic `4`-APs
for all steps not divisible by `7` is `7`. -/
theorem isLeast_period_avoidsMonoFourAPNondiv_seven :
    IsLeast {T : ℕ | 1 ≤ T ∧
      ∃ c : ℤ → Bool, Function.Periodic c (T : ℤ) ∧ AvoidsMonoFourAPNondiv 7 c} 7 := by
  refine ⟨⟨by omega, periodicColoring sevenWitness,
    periodic_periodicColoring sevenWitness,
    avoidsMonoFourAPNondiv_periodicColoring_sevenWitness⟩, ?_⟩
  rintro T ⟨hT, c, hper, hc⟩
  exact seven_le_period_of_avoidsMonoFourAPNondiv hT hper hc

/-- For any positive step sets `D_R, D_B ⊆ {d : ℕ | 1 ≤ d ∧ ¬ 7 ∣ d}`, the mixed `2`-color `4`-term
van der Waerden quantity `mixedFourVanDerWaerden D_R D_B` equals `⊤`. -/
theorem mixedFourVanDerWaerden_eq_top_of_not_seven_dvd {D_R D_B : Set ℕ}
    (hR : D_R ⊆ {d : ℕ | 1 ≤ d ∧ ¬ 7 ∣ d}) (hB : D_B ⊆ {d : ℕ | 1 ≤ d ∧ ¬ 7 ∣ d}) :
    mixedFourVanDerWaerden D_R D_B = ⊤ :=
  (mixedFourVanDerWaerden_eq_top_iff D_R D_B).mpr
    ⟨periodicColoring sevenWitness, avoidsMixedFourAP_periodicColoring_sevenWitness hR hB⟩

/-! ### 3. Enumeration and dihedral/color-swap orbits for `p = 7` -/

private instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

private lemma ap_force₀ {M : ℕ} {w : ZMod M → Bool} (hw : AvoidsNonzeroFourAP w)
    (d y x₁ x₂ x₃ : ZMod M) (b : Bool)
    (h : d ≠ 0 ∧ x₁ = y + d ∧ x₂ = y + 2 • d ∧ x₃ = y + 3 • d)
    (h1 : w x₁ = b) (h2 : w x₂ = b) (h3 : w x₃ = b) : w y = !b := by
  rcases h with ⟨hd, rfl, rfl, rfl⟩
  have hnm := hw y d hd
  rw [zmodIsMonoFourAP_iff] at hnm
  cases hy : w y <;> cases b <;> simp_all

private lemma ap_force₁ {M : ℕ} {w : ZMod M → Bool} (hw : AvoidsNonzeroFourAP w)
    (d x₀ y x₂ x₃ : ZMod M) (b : Bool)
    (h : d ≠ 0 ∧ y = x₀ + d ∧ x₂ = x₀ + 2 • d ∧ x₃ = x₀ + 3 • d)
    (h0 : w x₀ = b) (h2 : w x₂ = b) (h3 : w x₃ = b) : w y = !b := by
  rcases h with ⟨hd, rfl, rfl, rfl⟩
  have hnm := hw x₀ d hd
  rw [zmodIsMonoFourAP_iff] at hnm
  cases hy : w (x₀ + d) <;> cases b <;> simp_all

private lemma eq_of_vals_seven {w v : ZMod 7 → Bool}
    (h0 : w 0 = v 0) (h1 : w 1 = v 1) (h2 : w 2 = v 2) (h3 : w 3 = v 3)
    (h4 : w 4 = v 4) (h5 : w 5 = v 5) (h6 : w 6 = v 6) : w = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

private lemma mem_prod_orbit_sevenWitness_of_normalized {w : ZMod 7 → Bool}
    (hw : AvoidsNonzeroFourAP w) (hw0 : w 0 = false) (hw6 : w 6 = true) :
    w ∈ MulAction.orbit (DihedralGroup 7 × Equiv.Perm Bool) sevenWitness := by
  cases hw1 : w 1
  · cases hw2 : w 2
    · have hw3 : w 3 = true := ap_force₀ hw 6 3 2 1 0 false (by decide) hw2 hw1 hw0
      cases hw4 : w 4
      · have hw5 : w 5 = true := ap_force₀ hw 2 5 0 2 4 false (by decide) hw0 hw2 hw4
        exact ⟨(DihedralGroup.r 0, 1), (eq_of_vals_seven hw0 hw1 hw2 hw3 hw4 hw5 hw6).symm⟩
      · have hw5 : w 5 = false := ap_force₁ hw 6 6 5 4 3 true (by decide) hw6 hw4 hw3
        exact ⟨(DihedralGroup.sr 5, 1), (eq_of_vals_seven hw0 hw1 hw2 hw3 hw4 hw5 hw6).symm⟩
    · cases hw3 : w 3
      · have hw5 : w 5 = true := ap_force₁ hw 5 0 5 3 1 false (by decide) hw0 hw3 hw1
        have hw4 : w 4 = true := ap_force₁ hw 3 1 4 0 3 false (by decide) hw1 hw0 hw3
        exact ⟨(DihedralGroup.sr 1, Equiv.swap false true),
          (eq_of_vals_seven hw0 hw1 hw2 hw3 hw4 hw5 hw6).symm⟩
      · have hw5 : w 5 = false := ap_force₀ hw 4 5 2 6 3 true (by decide) hw2 hw6 hw3
        have hw4 : w 4 = true := ap_force₁ hw 4 0 4 1 5 false (by decide) hw0 hw1 hw5
        exact ⟨(DihedralGroup.r 2, Equiv.swap false true),
          (eq_of_vals_seven hw0 hw1 hw2 hw3 hw4 hw5 hw6).symm⟩
  · cases hw2 : w 2
    · cases hw4 : w 4
      · have hw5 : w 5 = true := ap_force₀ hw 2 5 0 2 4 false (by decide) hw0 hw2 hw4
        have hw3 : w 3 = false := ap_force₁ hw 5 5 3 1 6 true (by decide) hw5 hw1 hw6
        exact ⟨(DihedralGroup.sr 3, 1), (eq_of_vals_seven hw0 hw1 hw2 hw3 hw4 hw5 hw6).symm⟩
      · have hw3 : w 3 = false := ap_force₀ hw 5 3 1 6 4 true (by decide) hw1 hw6 hw4
        have hw5 : w 5 = true := ap_force₁ hw 2 3 5 0 2 false (by decide) hw3 hw0 hw2
        exact ⟨(DihedralGroup.r 4, Equiv.swap false true),
          (eq_of_vals_seven hw0 hw1 hw2 hw3 hw4 hw5 hw6).symm⟩
    · have hw4 : w 4 = false := ap_force₁ hw 2 2 4 6 1 true (by decide) hw2 hw6 hw1
      have hw5 : w 5 = false := ap_force₁ hw 4 1 5 2 6 true (by decide) hw1 hw2 hw6
      cases hw3 : w 3
      · exact ⟨(DihedralGroup.r 3, 1), (eq_of_vals_seven hw0 hw1 hw2 hw3 hw4 hw5 hw6).symm⟩
      · exact ⟨(DihedralGroup.sr 4, Equiv.swap false true),
          (eq_of_vals_seven hw0 hw1 hw2 hw3 hw4 hw5 hw6).symm⟩

private lemma exists_ne_of_avoidsNonzeroFourAP_seven {w : ZMod 7 → Bool}
    (hw : AvoidsNonzeroFourAP w) : ∃ i j : ZMod 7, w i ≠ w j := by
  by_contra! hall
  exact hw 0 1 (by decide) ⟨hall 0 _, hall 0 _, hall 0 _⟩

/-- The set of length-`7` words avoiding nonzero-step monochromatic `4`-APs forms a single orbit
under `DihedralGroup 7 × Equiv.Perm Bool`, generated by `sevenWitness`. -/
theorem setOf_avoidsNonzeroFourAP_seven_eq_prod_orbit :
    {w : ZMod 7 → Bool | AvoidsNonzeroFourAP w} =
      MulAction.orbit (DihedralGroup 7 × Equiv.Perm Bool) sevenWitness := by
  ext w
  rw [Set.mem_ofPred_eq, MulAction.mem_orbit_iff]
  constructor
  · intro hw
    obtain ⟨g, hg0, hg6⟩ := exists_smul_zero_eq_false_and_neg_one_eq_true
      (exists_ne_of_avoidsNonzeroFourAP_seven hw)
    have hgw : AvoidsNonzeroFourAP (g • w) := (avoidsNonzeroFourAP_prod_smul_iff g w).mpr hw
    obtain ⟨h, hh⟩ := MulAction.mem_orbit_iff.mp
      (mem_prod_orbit_sevenWitness_of_normalized hgw hg0 hg6)
    exact ⟨g⁻¹ * h, by rw [mul_smul, hh, inv_smul_smul]⟩
  · rintro ⟨g, rfl⟩
    exact (avoidsNonzeroFourAP_prod_smul_iff g sevenWitness).mpr avoidsNonzeroFourAP_sevenWitness

private lemma perm_bool_eq_one_or_swap (σ : Equiv.Perm Bool) :
    σ = 1 ∨ σ = Equiv.swap false true := by
  cases hf : σ false <;> cases ht : σ true
  · exact absurd (σ.injective (hf.trans ht.symm)) Bool.false_ne_true
  · left; ext b; cases b <;> simp [hf, ht]
  · right; ext b; cases b <;> simp [hf, ht]
  · exact absurd (σ.injective (hf.trans ht.symm)) Bool.false_ne_true

private lemma fst_one_smul {M : ℕ} (g : DihedralGroup M) (w : ZMod M → Bool) :
    ((g, (1 : Equiv.Perm Bool)) : DihedralGroup M × Equiv.Perm Bool) • w = g • w := rfl

/-- The set of length-`7` words avoiding nonzero-step monochromatic `4`-APs decomposes into the
union of the `DihedralGroup 7`-orbits of `sevenWitness` (`BBBRBRR`) and `sevenWitnessSwap`
(`BBRBRRR`). -/
theorem setOf_avoidsNonzeroFourAP_seven_eq_orbit_union :
    {w : ZMod 7 → Bool | AvoidsNonzeroFourAP w} =
      MulAction.orbit (DihedralGroup 7) sevenWitness ∪
        MulAction.orbit (DihedralGroup 7) sevenWitnessSwap := by
  rw [setOf_avoidsNonzeroFourAP_seven_eq_prod_orbit]
  ext w
  simp only [Set.mem_union, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨g, σ⟩, rfl⟩
    rcases perm_bool_eq_one_or_swap σ with rfl | rfl
    · exact Or.inl ⟨g, rfl⟩
    · refine Or.inr ⟨g * DihedralGroup.sr 1, ?_⟩
      rw [← sr_one_swap_smul_sevenWitness, ← fst_one_smul, ← mul_smul]
      have hmul : ((g * DihedralGroup.sr 1, (1 : Equiv.Perm Bool)) :
          DihedralGroup 7 × Equiv.Perm Bool) *
          (DihedralGroup.sr 1, Equiv.swap false true) = (g, Equiv.swap false true) := by
        ext1 <;> simp [mul_assoc]
      rw [hmul]
  · rintro (⟨g, rfl⟩ | ⟨g, rfl⟩)
    · exact ⟨(g, 1), rfl⟩
    · refine ⟨(g, 1) * (DihedralGroup.sr 1, Equiv.swap false true), ?_⟩
      rw [mul_smul, sr_one_swap_smul_sevenWitness, fst_one_smul]

private def trueCount {M : ℕ} [NeZero M] (w : ZMod M → Bool) : ℕ :=
  (Finset.univ.filter (fun i : ZMod M ↦ w i = true)).card

private lemma trueCount_dihedral_smul {M : ℕ} [NeZero M] (g : DihedralGroup M)
    (w : ZMod M → Bool) : trueCount (g • w) = trueCount w := by
  rcases g with k | k
  · simp only [trueCount, r_smul_apply]
    refine Finset.card_bij (fun i _ ↦ i - k)
      (fun _ hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h ↦ sub_left_injective h)
      (fun j hj ↦ ⟨j + k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [add_sub_cancel_right] using (Finset.mem_filter.mp hj).2⟩,
        add_sub_cancel_right j k⟩)
  · simp only [trueCount, sr_smul_apply]
    refine Finset.card_bij (fun i _ ↦ -k - i)
      (fun _ hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h ↦ sub_right_injective h)
      (fun j hj ↦ ⟨-k - j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have heq : -k - (-k - j) = j := by ring
        simpa [heq] using (Finset.mem_filter.mp hj).2⟩, by ring⟩)

private lemma trueCount_swapColorWord_add {M : ℕ} [NeZero M] (w : ZMod M → Bool) :
    trueCount (swapColorWord w) + trueCount w = M := by
  have hneg : (Finset.univ.filter (fun i : ZMod M ↦ swapColorWord w i = true)) =
      Finset.univ.filter (fun i : ZMod M ↦ ¬ w i = true) := by
    ext i
    simp
  rw [trueCount, trueCount, hneg, add_comm, Finset.card_filter_add_card_filter_not,
    Finset.card_univ, ZMod.card]

/-- The `DihedralGroup 7`-orbits of `sevenWitness` (`3` reds) and `sevenWitnessSwap` (`4` reds) are
disjoint. -/
theorem disjoint_orbit_sevenWitness_sevenWitnessSwap :
    Disjoint (MulAction.orbit (DihedralGroup 7) sevenWitness)
      (MulAction.orbit (DihedralGroup 7) sevenWitnessSwap) := by
  rw [Set.disjoint_left]
  intro w hw1 hw2
  rw [MulAction.mem_orbit_iff] at hw1 hw2
  obtain ⟨g₁, rfl⟩ := hw1
  obtain ⟨g₂, hg₂⟩ := hw2
  have h1 : trueCount (g₁ • sevenWitness) = 3 := by
    rw [trueCount_dihedral_smul]
    decide
  have h2 : trueCount (g₂ • sevenWitnessSwap) = 4 := by
    rw [trueCount_dihedral_smul]
    decide
  rw [hg₂] at h2
  omega

private lemma stabilizer_sevenWitness_eq_bot :
    MulAction.stabilizer (DihedralGroup 7) sevenWitness = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rcases g with k | k
  · by_cases hk : k = 0
    · rw [hk, DihedralGroup.r_zero]
      exact Subgroup.one_mem ⊥
    · exfalso
      exact r_notMem_stabilizer_of_not_zmodIsMonoFourAP_one
        (fun i ↦ avoidsNonzeroFourAP_sevenWitness i 1 (by decide)) hk hg
  · exfalso
    rw [MulAction.mem_stabilizer_iff] at hg
    fin_cases k
    · exact absurd (congrFun hg 1) (by decide)
    · exact absurd (congrFun hg 0) (by decide)
    · exact absurd (congrFun hg 0) (by decide)
    · exact absurd (congrFun hg 1) (by decide)
    · exact absurd (congrFun hg 0) (by decide)
    · exact absurd (congrFun hg 4) (by decide)
    · exact absurd (congrFun hg 2) (by decide)

private lemma prod_stabilizer_sevenWitness_eq_bot :
    MulAction.stabilizer (DihedralGroup 7 × Equiv.Perm Bool) sevenWitness = ⊥ := by
  rw [eq_bot_iff]
  rintro ⟨g, σ⟩ hg
  rw [MulAction.mem_stabilizer_iff] at hg
  rcases perm_bool_eq_one_or_swap σ with rfl | rfl
  · have hg' : g ∈ MulAction.stabilizer (DihedralGroup 7) sevenWitness := hg
    rw [stabilizer_sevenWitness_eq_bot, Subgroup.mem_bot] at hg'
    rw [hg']
    exact Subgroup.one_mem ⊥
  · exfalso
    have hswap : swapColorWord (g • sevenWitness) = sevenWitness := by
      ext i
      simpa using congrFun hg i
    have hsum := trueCount_swapColorWord_add (g • sevenWitness)
    rw [hswap, trueCount_dihedral_smul] at hsum
    have hc : trueCount sevenWitness = 3 := by decide
    omega

/-- Every length-`7` word avoiding nonzero-step monochromatic `4`-APs has trivial stabilizer in
`DihedralGroup 7` (the dihedral action on valid length-`7` words is free). -/
theorem stabilizer_eq_bot_of_avoidsNonzeroFourAP_seven {w : ZMod 7 → Bool}
    (hw : AvoidsNonzeroFourAP w) :
    MulAction.stabilizer (DihedralGroup 7) w = ⊥ := by
  have hmem : w ∈ {v : ZMod 7 → Bool | AvoidsNonzeroFourAP v} := hw
  rw [setOf_avoidsNonzeroFourAP_seven_eq_prod_orbit, MulAction.mem_orbit_iff] at hmem
  obtain ⟨p, rfl⟩ := hmem
  rw [eq_bot_iff]
  intro g hg
  rw [MulAction.mem_stabilizer_iff] at hg
  have hconj : p⁻¹ * (g, (1 : Equiv.Perm Bool)) * p ∈
      MulAction.stabilizer (DihedralGroup 7 × Equiv.Perm Bool) sevenWitness := by
    rw [MulAction.mem_stabilizer_iff, mul_assoc, mul_smul, inv_smul_eq_iff, mul_smul]
    exact hg
  rw [prod_stabilizer_sevenWitness_eq_bot, Subgroup.mem_bot] at hconj
  have hg1 : ((g, (1 : Equiv.Perm Bool)) : DihedralGroup 7 × Equiv.Perm Bool) = 1 := by
    calc ((g, (1 : Equiv.Perm Bool)) : DihedralGroup 7 × Equiv.Perm Bool)
        = p * (p⁻¹ * (g, 1) * p) * p⁻¹ := by simp [mul_assoc]
      _ = 1 := by rw [hconj]; simp
  have hg_eq : g = 1 := congrArg Prod.fst hg1
  rw [hg_eq]
  exact Subgroup.one_mem ⊥

/-- There are exactly `28` length-`7` words avoiding nonzero-step monochromatic `4`-APs. -/
theorem card_avoidsNonzeroFourAP_seven :
    Fintype.card {w : ZMod 7 → Bool // AvoidsNonzeroFourAP w} = 28 := by
  classical
  have huniq : Unique
      (MulAction.stabilizer (DihedralGroup 7 × Equiv.Perm Bool) sevenWitness) :=
    { default := 1
      uniq := fun ⟨g, hg⟩ ↦ Subtype.ext (by
        rwa [prod_stabilizer_sevenWitness_eq_bot, Subgroup.mem_bot] at hg) }
  calc Fintype.card {w : ZMod 7 → Bool // AvoidsNonzeroFourAP w}
      = Fintype.card (MulAction.orbit (DihedralGroup 7 × Equiv.Perm Bool) sevenWitness) :=
        Fintype.card_congr (Set.equivOfEq setOf_avoidsNonzeroFourAP_seven_eq_prod_orbit)
    _ = Fintype.card (MulAction.orbit (DihedralGroup 7 × Equiv.Perm Bool) sevenWitness ×
          MulAction.stabilizer (DihedralGroup 7 × Equiv.Perm Bool) sevenWitness) :=
        (Fintype.card_congr (Equiv.prodUnique _ _)).symm
    _ = Fintype.card (DihedralGroup 7 × Equiv.Perm Bool) :=
        Fintype.card_congr (MulAction.orbitProdStabilizerEquivGroup _ sevenWitness)
    _ = 28 := by
        rw [Fintype.card_prod, DihedralGroup.card]
        have hperm : Fintype.card (Equiv.Perm Bool) = 2 := by decide
        omega

/-- There are exactly `28` length-`7` words avoiding non-degenerate monochromatic `4`-APs. -/
theorem card_avoidsNondegFourAP_seven :
    Fintype.card {w : ZMod 7 → Bool // AvoidsNondegFourAP w} = 28 := by
  rw [Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦
    avoidsNondegFourAP_iff_avoidsNonzeroFourAP (by omega))]
  exact card_avoidsNonzeroFourAP_seven

/-- Under `DihedralGroup 7`, the `28` valid length-`7` words avoiding nonzero-step monochromatic
`4`-APs form exactly `2` orbits. -/
theorem card_dihedralOrbits_avoidsNonzeroFourAP_seven :
    Fintype.card (MulAction.orbitRel.Quotient (DihedralGroup 7)
      {w : ZMod 7 → Bool // AvoidsNonzeroFourAP w}) = 2 := by
  classical
  let w₀ : {w : ZMod 7 → Bool // AvoidsNonzeroFourAP w} :=
    ⟨sevenWitness, avoidsNonzeroFourAP_sevenWitness⟩
  let w₁ : {w : ZMod 7 → Bool // AvoidsNonzeroFourAP w} :=
    ⟨sevenWitnessSwap, avoidsNonzeroFourAP_sevenWitnessSwap⟩
  let toQuot : Bool → MulAction.orbitRel.Quotient (DihedralGroup 7)
      {w : ZMod 7 → Bool // AvoidsNonzeroFourAP w} :=
    fun b ↦ cond b ⟦w₁⟧ ⟦w₀⟧
  have hbij : Function.Bijective toQuot := by
    refine ⟨?_, ?_⟩
    · intro b₁ b₂ hb
      cases b₁ <;> cases b₂
      · rfl
      · exfalso
        obtain ⟨g, hg⟩ := Quotient.exact hb
        exact Set.disjoint_left.mp disjoint_orbit_sevenWitness_sevenWitnessSwap
          (MulAction.mem_orbit_self sevenWitness) ⟨g, congrArg Subtype.val hg⟩
      · exfalso
        obtain ⟨g, hg⟩ := Quotient.exact hb.symm
        exact Set.disjoint_left.mp disjoint_orbit_sevenWitness_sevenWitnessSwap
          (MulAction.mem_orbit_self sevenWitness) ⟨g, congrArg Subtype.val hg⟩
      · rfl
    · intro q
      refine Quotient.inductionOn' q fun w ↦ ?_
      have hw : w.1 ∈ {v : ZMod 7 → Bool | AvoidsNonzeroFourAP v} := w.2
      rw [setOf_avoidsNonzeroFourAP_seven_eq_orbit_union] at hw
      rcases hw with ⟨g, hg⟩ | ⟨g, hg⟩
      · refine ⟨false, ?_⟩
        have hsub : g • w₀ = w := Subtype.ext hg
        simp [toQuot, ← hsub]
      · refine ⟨true, ?_⟩
        have hsub : g • w₁ = w := Subtype.ext hg
        simp [toQuot, ← hsub]
  rw [← Fintype.card_congr (Equiv.ofBijective toQuot hbij), Fintype.card_bool]

/-- Under `DihedralGroup 7`, the `28` valid length-`7` words avoiding non-degenerate monochromatic
`4`-APs form exactly `2` orbits. -/
theorem card_dihedralOrbits_avoidsNondegFourAP_seven :
    Fintype.card (MulAction.orbitRel.Quotient (DihedralGroup 7)
      {w : ZMod 7 → Bool // AvoidsNondegFourAP w}) = 2 := by
  classical
  let e : {w : ZMod 7 → Bool // AvoidsNondegFourAP w} ≃
      {w : ZMod 7 → Bool // AvoidsNonzeroFourAP w} :=
    Equiv.subtypeEquivRight fun _ ↦ avoidsNondegFourAP_iff_avoidsNonzeroFourAP (by omega)
  let eq : MulAction.orbitRel.Quotient (DihedralGroup 7)
      {w : ZMod 7 → Bool // AvoidsNondegFourAP w} ≃
      MulAction.orbitRel.Quotient (DihedralGroup 7)
      {w : ZMod 7 → Bool // AvoidsNonzeroFourAP w} :=
    Quotient.congr e (by
      intro a b
      simp only [MulAction.orbitRel_apply, MulAction.mem_orbit_iff, Subtype.ext_iff]
      rfl)
  rw [Fintype.card_congr eq]
  exact card_dihedralOrbits_avoidsNonzeroFourAP_seven

/-- Under `DihedralGroup 7 × Equiv.Perm Bool` (`D_7 × ⟨τ⟩`), the `28` valid length-`7` words
avoiding nonzero-step monochromatic `4`-APs form a single orbit. -/
theorem card_dihedralSwapOrbits_avoidsNonzeroFourAP_seven :
    Fintype.card (MulAction.orbitRel.Quotient (DihedralGroup 7 × Equiv.Perm Bool)
      {w : ZMod 7 → Bool // AvoidsNonzeroFourAP w}) = 1 := by
  classical
  rw [Fintype.card_eq_one_iff]
  let w₀ : {w : ZMod 7 → Bool // AvoidsNonzeroFourAP w} :=
    ⟨sevenWitness, avoidsNonzeroFourAP_sevenWitness⟩
  refine ⟨⟦w₀⟧, fun q ↦ Quotient.inductionOn' q fun w ↦ ?_⟩
  have hw : w.1 ∈ {v : ZMod 7 → Bool | AvoidsNonzeroFourAP v} := w.2
  rw [setOf_avoidsNonzeroFourAP_seven_eq_prod_orbit, MulAction.mem_orbit_iff] at hw
  obtain ⟨g, hg⟩ := hw
  have hsub : g • w₀ = w := Subtype.ext hg
  rw [← hsub]
  exact MulAction.orbitRel.Quotient.quotient_smul_eq

/-- Under `DihedralGroup 7 × Equiv.Perm Bool` (`D_7 × ⟨τ⟩`), the `28` valid length-`7` words
avoiding non-degenerate monochromatic `4`-APs form a single orbit. -/
theorem card_dihedralSwapOrbits_avoidsNondegFourAP_seven :
    Fintype.card (MulAction.orbitRel.Quotient (DihedralGroup 7 × Equiv.Perm Bool)
      {w : ZMod 7 → Bool // AvoidsNondegFourAP w}) = 1 := by
  classical
  let e : {w : ZMod 7 → Bool // AvoidsNondegFourAP w} ≃
      {w : ZMod 7 → Bool // AvoidsNonzeroFourAP w} :=
    Equiv.subtypeEquivRight fun _ ↦ avoidsNondegFourAP_iff_avoidsNonzeroFourAP (by omega)
  let eq : MulAction.orbitRel.Quotient (DihedralGroup 7 × Equiv.Perm Bool)
      {w : ZMod 7 → Bool // AvoidsNondegFourAP w} ≃
      MulAction.orbitRel.Quotient (DihedralGroup 7 × Equiv.Perm Bool)
      {w : ZMod 7 → Bool // AvoidsNonzeroFourAP w} :=
    Quotient.congr e (by
      intro a b
      simp only [MulAction.orbitRel_apply, MulAction.mem_orbit_iff, Subtype.ext_iff]
      rfl)
  rw [Fintype.card_congr eq]
  exact card_dihedralSwapOrbits_avoidsNonzeroFourAP_seven

end Papers.arxiv_2509_14595
