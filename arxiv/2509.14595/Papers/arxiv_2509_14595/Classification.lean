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

public import PaperLib.Combinatorics.Ramsey.CyclicProgression
public import Papers.arxiv_2509_14595.FiveCase
public import Papers.arxiv_2509_14595.SevenCase
public import Papers.arxiv_2509_14595.ElevenCase
public import Papers.arxiv_2509_14595.CyclicClassification

/-!
# Global Prime Classification for Monochromatic 4-AP Avoidance

This module unites the explicit small-prime witnesses, minimal periods, and orbit enumerations of
`FiveCase.lean` (`p = 5`), `SevenCase.lean` (`p = 7`), and `ElevenCase.lean` (`p = 11`) with the
cyclic van der Waerden threshold `W_c(4, 2) = 34` and composite/prime UNSAT sweep of
`CyclicClassification.lean` to establish the complete prime classification for monochromatic
`4`-term arithmetic progression (`4`-AP) avoidance, strictly inside `namespace
Papers.arxiv_2509_14595`.

## Main declarations

- `exists_avoidsNondegFourAP_prime_iff`, `exists_avoidsNonzeroFourAP_prime_iff`,
  `isCyclicArithProgRamsey_four_two_prime_iff`: global prime classification (`p ≥ 5`) on
  `ZMod p`.
- `exists_periodic_avoidsMonoFourAPNondiv_prime_iff`,
  `exists_avoidsMonoFourAPNondiv_prime_iff`, `avoidsMixedFourAP_nondiv_self_iff`,
  `mixedFourVanDerWaerden_nondiv_prime_eq_top_iff`,
  `mixedFourVanDerWaerden_eq_top_of_mem_five_seven_eleven`: global `ℤ` classification and mixed
  van der Waerden divergence.
- `isLeast_period_avoidsMonoFourAPNondiv_of_mem_five_seven_eleven`,
  `nonempty_periodic_avoidsMonoFourAPNondiv_prime_iff`: minimal period `p` in `{5, 7, 11}` and
  nonemptiness characterization across primes `p ≥ 5`.
- `isEmpty_avoidsNondegFourAP_of_prime_notMem`,
  `isEmpty_avoidsNonzeroFourAP_of_prime_notMem`,
  `isEmpty_avoidsNondegFourAP_of_prime_ge_thirteen`,
  `stabilizer_eq_bot_of_avoidsNondegFourAP_of_seven_or_eleven`,
  `stabilizer_fiveWitness_ne_bot`,
  `exists_avoidsNonzeroFourAP_of_prime_lt_five`: summary table emptiness, stabilizer freeness
  contrast, and `p < 5` hypothesis sharpness.

## Source correspondence

- `\label{cor:prime-classification}` & `\label{sec:smallprime-summary}`
  (`main.tex`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_14595

open scoped Papers.arxiv_2509_14595

private lemma thirteen_le_of_prime_notMem {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hnot : ¬ (p = 5 ∨ p = 7 ∨ p = 11)) : 13 ≤ p := by
  by_contra! hlt
  rcases (by omega : p = 6 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 12) with
    rfl | rfl | rfl | rfl | rfl <;> exact absurd hp (by decide)

/-! ### 1. Global prime classification on `ZMod p` -/

/-- Global prime classification for non-degenerate `4`-AP avoidance on `ZMod p`: for every prime
`p ≥ 5`, there exists a `2`-coloring `w : ZMod p → Bool` avoiding all monochromatic non-degenerate
`4`-term arithmetic progressions if and only if `p ∈ {5, 7, 11}`. -/
theorem exists_avoidsNondegFourAP_prime_iff {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (∃ w : ZMod p → Bool, AvoidsNondegFourAP w) ↔ p = 5 ∨ p = 7 ∨ p = 11 := by
  constructor
  · intro hex
    by_contra hnot
    exact not_exists_avoidsNondegFourAP_of_prime_ge_thirteen hp
      (thirteen_le_of_prime_notMem hp hp5 hnot) hex
  · rintro (rfl | rfl | rfl)
    · exact ⟨fiveWitness, avoidsNondegFourAP_fiveWitness⟩
    · exact ⟨sevenWitness, avoidsNondegFourAP_sevenWitness⟩
    · exact ⟨elevenWitness, avoidsNondegFourAP_elevenWitness⟩

/-- Global prime classification for nonzero-step `4`-AP avoidance on `ZMod p`: for every prime
`p ≥ 5`, there exists a `2`-coloring `w : ZMod p → Bool` avoiding all monochromatic `4`-term
arithmetic progressions of nonzero residue step if and only if `p ∈ {5, 7, 11}`. -/
theorem exists_avoidsNonzeroFourAP_prime_iff {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (∃ w : ZMod p → Bool, AvoidsNonzeroFourAP w) ↔ p = 5 ∨ p = 7 ∨ p = 11 := by
  have : Fact p.Prime := ⟨hp⟩
  simp_rw [← avoidsNondegFourAP_iff_avoidsNonzeroFourAP (by omega : 4 ≤ p)]
  exact exists_avoidsNondegFourAP_prime_iff hp hp5

/-- Cyclic progression-Ramsey classification across primes `p ≥ 5`: `ZMod p` has the `2`-color
`4`-term cyclic arithmetic progression Ramsey property if and only if `13 ≤ p`. -/
theorem isCyclicArithProgRamsey_four_two_prime_iff {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ZMod.IsCyclicArithProgRamsey p (fun _ : Fin 2 ↦ 4) ↔ 13 ≤ p := by
  rw [isCyclicArithProgRamsey_four_two_iff, exists_avoidsNondegFourAP_prime_iff hp hp5]
  exact ⟨thirteen_le_of_prime_notMem hp hp5, by omega⟩

/-! ### 2. Global prime classification on `ℤ` and mixed van der Waerden infinitude -/

/-- For every prime `p ≥ 5`, there exists a `(p : ℤ)`-periodic `2`-coloring `c : ℤ → Bool` avoiding
monochromatic `4`-term arithmetic progressions for all integer steps not divisible by `p` if and
only if `p ∈ {5, 7, 11}`. -/
theorem exists_periodic_avoidsMonoFourAPNondiv_prime_iff {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (∃ c : ℤ → Bool, Function.Periodic c (p : ℤ) ∧ AvoidsMonoFourAPNondiv p c) ↔
      p = 5 ∨ p = 7 ∨ p = 11 := by
  rw [← exists_avoidsNonzeroFourAP_prime_iff hp hp5]
  constructor
  · rintro ⟨c, hper, hc⟩
    exact ⟨fun i : ZMod p ↦ c i.val,
      (avoidsMonoFourAPNondiv_iff_of_periodic (by omega) hper).mp hc⟩
  · rintro ⟨w, hw⟩
    exact ⟨periodicColoring w, periodic_periodicColoring w,
      (avoidsMonoFourAPNondiv_periodicColoring_iff w).mpr hw⟩

/-- Global prime classification on `ℤ`: for every prime `p ≥ 5`, there exists a `2`-coloring
`c : ℤ → Bool` (periodic or aperiodic) avoiding monochromatic `4`-term arithmetic progressions for
all integer steps not divisible by `p` if and only if `p ∈ {5, 7, 11}`. -/
theorem exists_avoidsMonoFourAPNondiv_prime_iff {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (∃ c : ℤ → Bool, AvoidsMonoFourAPNondiv p c) ↔ p = 5 ∨ p = 7 ∨ p = 11 := by
  constructor
  · intro hex
    by_contra hnot
    exact not_exists_avoidsMonoFourAPNondiv_of_prime_ge_thirteen hp
      (thirteen_le_of_prime_notMem hp hp5 hnot) hex
  · intro hmem
    obtain ⟨c, _, hc⟩ := (exists_periodic_avoidsMonoFourAPNondiv_prime_iff hp hp5).mpr hmem
    exact ⟨c, hc⟩

/-- Avoiding both red and blue `4`-APs on `ℤ` with positive steps in `{d : ℕ | 1 ≤ d ∧ ¬ p ∣ d}` is
equivalent to `AvoidsMonoFourAPNondiv p c`. -/
theorem avoidsMixedFourAP_nondiv_self_iff {p : ℕ} {c : ℤ → Bool} :
    AvoidsMixedFourAP {d : ℕ | 1 ≤ d ∧ ¬ p ∣ d} {d : ℕ | 1 ≤ d ∧ ¬ p ∣ d} c ↔
      AvoidsMonoFourAPNondiv p c := by
  constructor
  · intro hmix
    rw [avoidsMixedFourAP_iff] at hmix
    rw [avoidsMonoFourAPNondiv_iff_pos_step]
    intro a d hd1 hndvd hmono
    cases hca : c a
    · exact hmix.2 a d ⟨hd1, hndvd⟩ hd1 ⟨hca, hmono⟩
    · exact hmix.1 a d ⟨hd1, hndvd⟩ hd1 ⟨hca, hmono⟩
  · intro hc
    exact hc.avoidsMixedFourAP (fun _ hd _ ↦ hd.2) (fun _ hd _ ↦ hd.2)

/-- For every prime `p ≥ 5`, the mixed `2`-color `4`-term van der Waerden quantity
`mixedFourVanDerWaerden {d : ℕ | 1 ≤ d ∧ ¬ p ∣ d} {d : ℕ | 1 ≤ d ∧ ¬ p ∣ d}` equals `⊤` if and
only if `p ∈ {5, 7, 11}`. -/
theorem mixedFourVanDerWaerden_nondiv_prime_eq_top_iff {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    mixedFourVanDerWaerden {d : ℕ | 1 ≤ d ∧ ¬ p ∣ d} {d : ℕ | 1 ≤ d ∧ ¬ p ∣ d} = ⊤ ↔
      p = 5 ∨ p = 7 ∨ p = 11 := by
  rw [mixedFourVanDerWaerden_eq_top_iff]
  simp_rw [avoidsMixedFourAP_nondiv_self_iff]
  exact exists_avoidsMonoFourAPNondiv_prime_iff hp hp5

/-- For every `p ∈ {5, 7, 11}` and step sets `D_R, D_B ⊆ {d : ℕ | 1 ≤ d ∧ ¬ p ∣ d}`, the mixed
`2`-color `4`-term van der Waerden quantity `mixedFourVanDerWaerden D_R D_B` equals `⊤`. -/
theorem mixedFourVanDerWaerden_eq_top_of_mem_five_seven_eleven {p : ℕ}
    (hp : p = 5 ∨ p = 7 ∨ p = 11) {D_R D_B : Set ℕ}
    (hR : D_R ⊆ {d : ℕ | 1 ≤ d ∧ ¬ p ∣ d}) (hB : D_B ⊆ {d : ℕ | 1 ≤ d ∧ ¬ p ∣ d}) :
    mixedFourVanDerWaerden D_R D_B = ⊤ := by
  rcases hp with rfl | rfl | rfl
  · exact mixedFourVanDerWaerden_eq_top_of_not_five_dvd hR hB
  · exact mixedFourVanDerWaerden_eq_top_of_not_seven_dvd hR hB
  · exact mixedFourVanDerWaerden_eq_top_of_not_eleven_dvd hR hB

/-! ### 3. Minimal period classification across primes `p ≥ 5`
-/

/-- In each existing prime case `p ∈ {5, 7, 11}`, the minimal positive period among periodic
`2`-colorings of `ℤ` avoiding monochromatic `4`-APs for all steps not divisible by `p` equals
`p`. -/
theorem isLeast_period_avoidsMonoFourAPNondiv_of_mem_five_seven_eleven {p : ℕ}
    (hp : p = 5 ∨ p = 7 ∨ p = 11) :
    IsLeast {T : ℕ | 1 ≤ T ∧
      ∃ c : ℤ → Bool, Function.Periodic c (T : ℤ) ∧ AvoidsMonoFourAPNondiv p c} p := by
  rcases hp with rfl | rfl | rfl
  · exact isLeast_period_avoidsMonoFourAPNondiv_five
  · exact isLeast_period_avoidsMonoFourAPNondiv_seven
  · exact isLeast_period_avoidsMonoFourAPNondiv_eleven

/-- For every prime `p ≥ 5`, the set of positive periods `T ≥ 1` admitting a `(T : ℤ)`-periodic
`2`-coloring of `ℤ` avoiding monochromatic `4`-APs for all steps not divisible by `p` is nonempty
if and only if `p ∈ {5, 7, 11}`. -/
theorem nonempty_periodic_avoidsMonoFourAPNondiv_prime_iff {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    {T : ℕ | 1 ≤ T ∧
      ∃ c : ℤ → Bool, Function.Periodic c (T : ℤ) ∧ AvoidsMonoFourAPNondiv p c}.Nonempty ↔
      p = 5 ∨ p = 7 ∨ p = 11 := by
  constructor
  · rintro ⟨_, _, c, _, hc⟩
    exact (exists_avoidsMonoFourAPNondiv_prime_iff hp hp5).mp ⟨c, hc⟩
  · intro hp_mem
    exact ⟨p, (isLeast_period_avoidsMonoFourAPNondiv_of_mem_five_seven_eleven hp_mem).1⟩

/-! ### 4. Summary table corollaries, dihedral freeness, and `5 ≤ p` sharpness -/

/-- For every prime `p ≥ 5` with `p ∉ {5, 7, 11}` (including every prime `13 ≤ p ≤ 997` and all
primes `p ≥ 13`), the solution subtype `{w : ZMod p → Bool // AvoidsNondegFourAP w}` is empty. -/
theorem isEmpty_avoidsNondegFourAP_of_prime_notMem {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hnot : ¬ (p = 5 ∨ p = 7 ∨ p = 11)) :
    IsEmpty {w : ZMod p → Bool // AvoidsNondegFourAP w} :=
  ⟨fun ⟨w, hw⟩ ↦ hnot ((exists_avoidsNondegFourAP_prime_iff hp hp5).mp ⟨w, hw⟩)⟩

/-- For every prime `p ≥ 5` with `p ∉ {5, 7, 11}`, the nonzero-step solution subtype
`{w : ZMod p → Bool // AvoidsNonzeroFourAP w}` is empty. -/
theorem isEmpty_avoidsNonzeroFourAP_of_prime_notMem {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hnot : ¬ (p = 5 ∨ p = 7 ∨ p = 11)) :
    IsEmpty {w : ZMod p → Bool // AvoidsNonzeroFourAP w} :=
  ⟨fun ⟨w, hw⟩ ↦ hnot ((exists_avoidsNonzeroFourAP_prime_iff hp hp5).mp ⟨w, hw⟩)⟩

/-- For every prime `p ≥ 13` (in particular every prime `13 ≤ p ≤ 997`), the solution subtype
`{w : ZMod p → Bool // AvoidsNondegFourAP w}` is empty. -/
theorem isEmpty_avoidsNondegFourAP_of_prime_ge_thirteen {p : ℕ} (hp : p.Prime) (hp13 : 13 ≤ p) :
    IsEmpty {w : ZMod p → Bool // AvoidsNondegFourAP w} :=
  isEmpty_avoidsNondegFourAP_of_prime_notMem hp (by omega) (by omega)

/-- Sharpness of the hypothesis `5 ≤ p` in `exists_avoidsNondegFourAP_prime_iff` and
`exists_avoidsNonzeroFourAP_prime_iff`: for both primes `p < 5` (`p = 2` and `p = 3`), there
exists a `2`-coloring `w : ZMod p → Bool` avoiding nonzero-step (and hence non-degenerate)
monochromatic `4`-APs. -/
theorem exists_avoidsNonzeroFourAP_of_prime_lt_five {p : ℕ} (hp : p.Prime) (hlt : p < 5) :
    ∃ w : ZMod p → Bool, AvoidsNonzeroFourAP w := by
  have hp2 := hp.two_le
  rcases (by omega : p = 2 ∨ p = 3 ∨ p = 4) with rfl | rfl | rfl
  · exact ⟨wordOfList [false, true], by decide⟩
  · exact ⟨wordOfList [false, false, true], by decide⟩
  · exact absurd hp (by decide)

/-- For `p ∈ {7, 11}`, every `2`-coloring `w : ZMod p → Bool` avoiding non-degenerate monochromatic
`4`-APs has trivial stabilizer in `DihedralGroup p` (the dihedral action is free). -/
theorem stabilizer_eq_bot_of_avoidsNondegFourAP_of_seven_or_eleven {p : ℕ}
    (hp : p = 7 ∨ p = 11) {w : ZMod p → Bool} (hw : AvoidsNondegFourAP w) :
    MulAction.stabilizer (DihedralGroup p) w = ⊥ := by
  rcases hp with rfl | rfl
  · have : Fact (Nat.Prime 7) := ⟨by decide⟩
    exact stabilizer_eq_bot_of_avoidsNonzeroFourAP_seven
      ((avoidsNondegFourAP_iff_avoidsNonzeroFourAP (by omega)).mp hw)
  · have : Fact (Nat.Prime 11) := ⟨by decide⟩
    exact stabilizer_eq_bot_of_avoidsNonzeroFourAP_eleven
      ((avoidsNondegFourAP_iff_avoidsNonzeroFourAP (by omega)).mp hw)

/-- Unlike `p = 7` and `p = 11`, the valid length-`5` witness `fiveWitness` (`BBBRR`) has a
nontrivial reflection stabilizer in `DihedralGroup 5` (`DihedralGroup.sr 3` fixes it). -/
theorem stabilizer_fiveWitness_ne_bot :
    MulAction.stabilizer (DihedralGroup 5) fiveWitness ≠ ⊥ := by
  intro hbot
  have hmem : (DihedralGroup.sr 3 : DihedralGroup 5) ∈
      MulAction.stabilizer (DihedralGroup 5) fiveWitness := by
    rw [MulAction.mem_stabilizer_iff]
    ext i
    fin_cases i <;> rfl
  rw [hbot, Subgroup.mem_bot] at hmem
  exact absurd hmem (by decide)

end Papers.arxiv_2509_14595
