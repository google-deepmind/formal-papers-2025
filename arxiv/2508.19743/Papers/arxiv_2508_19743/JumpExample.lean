module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slade Sanderson, "Superoptimal continued
   fractions", arXiv:2508.19743v2, https://arxiv.org/abs/2508.19743, DOI:
   https://doi.org/10.1090/proc/17626. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19743.JumpCF
public import Papers.arxiv_2508_19743.PiDigits

/-!
# Example 3.2 (Fibonacci Continued Fraction of `π - 3`) and Erratum 2 Disproof

Formalizes the concrete numerical example `\label{eg: jump}` of Section 3.1.1 and the full
standalone counterexample for Source Erratum 2 (`\eqref{G_Delta,M_Delta}` at `y = 0`) from
S. Sanderson, *Superoptimal continued fractions* (`arXiv:2508.19743v2`):

1. **Exact hit table for `π - 3` in `jumpRegion 2`**: reduces `nakadaMap^[n] (piFrac, 0) ∈
   jumpRegion 2` (`1 ≤ n ≤ 21`) to the pure integer inequality `2 * q_{n - 1} ≤ q_n`, certifies
   all 12 hits `{1, 2, 4, 8, 10, 12, 13, 16, 17, 18, 19, 21}` and all 9 non-hits, and computes
   the first 13 cumulative hitting times `hitTimeSum (jumpRegion 2) (piFrac, 0) k` (`0 ≤ k ≤ 12`).
2. **Example `\ref{eg: jump}` (lines 515–532)**: certifies all 12 Fibonacci orbit regions
   `z_0^Δ ∈ Δ_0(7), …, z_{11}^Δ ∈ Δ_1(84)`, all 12 generalized continued-fraction digits
   `[0; 1/7, 1/16, -1/(881/3), (-1/3)/11, -3/5, -1/15, 1/(5/2), (1/2)/5, 2/2, 1/2, 1/3]`, and
   all 12 convergents `0, 1/7, 16/113, …, 948881364/6701487259` of `inducedContraction
   (jumpRegion 2) piFrac` via finite-prefix contraction congruence (under standard Lean axioms).
3. **Standalone Erratum 2 disproof**: exhibits an irrational `x ∈ (0, 1)` (`x = [0; 1, 1, 2,
   1, 1, 2, …]`) with `(x, 0) ∈ jumpRegionWordDigit 2 [1, 1] 2` entering `jumpRegion 2` infinitely
   often whose hitting time, induced Nakada iterate, and induced transfer matrix simultaneously
   refute all three assertions of `\eqref{G_Delta,M_Delta}` at `y = 0`.

## Main declarations

- **Hit table & cumulative hitting times**:
  `iterate_nakadaMap_piFrac_mem_jumpRegion_iff`,
  `iterate_nakadaMap_piFrac_mem_jumpRegion_iff_mem`,
  `example_jump_hitTimeSum`.
- **Example `\ref{eg: jump}`**: `example_jump_orbit_regions`,
  `example_jump_digits`, `example_jump_convergents`.
- **Erratum 2 disproof**: `erratum_jump_zero_y_disproof`.

## Source correspondence

From `superoptimal_continued_fractions.tex`:

- `\label{eg: jump}` (lines 515–532): `example_jump_hitTimeSum`,
  `example_jump_orbit_regions`, `example_jump_digits`,
  `example_jump_convergents`.
- `\label{G_Delta,M_Delta}` (lines 428–437): `erratum_jump_zero_y_disproof`.
-/

@[expose] public section

open Function GenContFract Set
open scoped Matrix

namespace Papers.arxiv_2508_19743

/-! ### 1. Hit Table and Cumulative Hitting Times for `π - 3` in `jumpRegion 2` -/

section PiJumpHits

private def piNumTable : List ℕ :=
  [0, 1, 15, 16, 4687, 4703, 9390, 14093, 37576, 51669, 192583, 244252,
   3612111, 7468474, 11080585, 18549059, 48178703, 114906465, 277991633,
   670889731, 948881364, 80376924307]

private def piDenTable : List ℕ :=
  [1, 7, 106, 113, 33102, 33215, 66317, 99532, 265381, 364913, 1360120, 1725033,
   25510582, 52746197, 78256779, 131002976, 340262731, 811528438, 1963319607,
   4738167652, 6701487259, 567663097408]

private def piJumpHitsList : List ℕ := [1, 2, 4, 8, 10, 12, 13, 16, 17, 18, 19, 21]

private def piHitTime (k : ℕ) : ℕ := (0 :: piJumpHitsList).getD k (k + 9)

private def piJumpIndex (k : ℕ) : ℕ := piHitTime (k + 1) - 1

private lemma cfNumSeq_piDigitsSeq_eq_table {n : ℕ} (hn : n ≤ 21) :
    cfNumSeq piDigitsSeq n = piNumTable.getD n 0 := by
  have h := congrArg (fun l : List ℕ ↦ l[n]?) cfNumSeq_piDigitsSeq_values
  rw [List.getElem?_map, List.getElem?_range (by omega), Option.map_some] at h
  change some (cfNumSeq piDigitsSeq n) = piNumTable[n]? at h
  rw [List.getD_eq_getElem?_getD, ← h, Option.getD_some]

private lemma cfDenSeq_piDigitsSeq_eq_table {n : ℕ} (hn : n ≤ 21) :
    cfDenSeq piDigitsSeq n = piDenTable.getD n 0 := by
  have h := congrArg (fun l : List ℕ ↦ l[n]?) cfDenSeq_piDigitsSeq_values
  rw [List.getElem?_map, List.getElem?_range (by omega), Option.map_some] at h
  change some (cfDenSeq piDigitsSeq n) = piDenTable[n]? at h
  rw [List.getD_eq_getElem?_getD, ← h, Option.getD_some]

/-- For `1 ≤ n ≤ 21`, the `n`-th Nakada iterate of `(π - 3, 0)` lies in `jumpRegion 2` if and only
if `2 * q_{n - 1}(π - 3) ≤ q_n(π - 3)`. -/
theorem iterate_nakadaMap_piFrac_mem_jumpRegion_iff {n : ℕ} (hn1 : 1 ≤ n) (hn21 : n ≤ 21) :
    nakadaMap^[n] (piFrac, 0) ∈ jumpRegion 2 ↔
      2 * cfDenSeq piDigitsSeq (n - 1) ≤ cfDenSeq piDigitsSeq n := by
  have hico : piFrac ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self piFrac_mem_Ioo
  have hsnd : (nakadaMap^[n] (piFrac, 0)).2 =
      (cfDenSeq piDigitsSeq (n - 1) : ℝ) / cfDenSeq piDigitsSeq n := by
    rw [iterate_nakadaMap_zero_snd_eq_div hico hn1 fun k _ ↦ iterate_gaussMap_piFrac_ne_zero k,
      cfDenSeq_piFrac_eq (by omega), cfDenSeq_piFrac_eq hn21]
  have hq_pos : (0 : ℝ) < cfDenSeq piDigitsSeq n :=
    Nat.cast_pos.mpr (cfDenSeq_pos fun j hj _ ↦ one_le_piDigitsSeq hj)
  have hfst : (nakadaMap^[n] (piFrac, 0)).1 ∈ Ico (0 : ℝ) 1 := by
    rw [iterate_nakadaMap_fst]; exact iterate_gaussMap_mem_Ico hico n
  have hsnd_nn : 0 ≤ (nakadaMap^[n] (piFrac, 0)).2 := by rw [hsnd]; positivity
  rw [mem_jumpRegion_iff]
  simp only [hfst.1, hfst.2, hsnd_nn, true_and]
  rw [hsnd, Nat.cast_ofNat, div_le_div_iff₀ hq_pos (by norm_num : (0 : ℝ) < 2), one_mul, mul_comm]
  norm_cast

/-- Exact hit/non-hit classification for `1 ≤ n ≤ 21`: `nakadaMap^[n] (π - 3, 0) ∈ jumpRegion 2`
if and only if `n ∈ [1, 2, 4, 8, 10, 12, 13, 16, 17, 18, 19, 21]`. -/
theorem iterate_nakadaMap_piFrac_mem_jumpRegion_iff_mem {n : ℕ} (hn1 : 1 ≤ n) (hn21 : n ≤ 21) :
    nakadaMap^[n] (piFrac, 0) ∈ jumpRegion 2 ↔
      n ∈ ([1, 2, 4, 8, 10, 12, 13, 16, 17, 18, 19, 21] : List ℕ) := by
  rw [iterate_nakadaMap_piFrac_mem_jumpRegion_iff hn1 hn21,
    cfDenSeq_piDigitsSeq_eq_table (by omega), cfDenSeq_piDigitsSeq_eq_table hn21]
  have hdec : ∀ m < 22, 1 ≤ m →
      (2 * piDenTable.getD (m - 1) 0 ≤ piDenTable.getD m 0 ↔ m ∈ piJumpHitsList) := by decide
  exact hdec n (by omega) hn1

private lemma piHitTime_and_orbit {k : ℕ} (hk : k ≤ 12) :
    hitTimeSum (jumpRegion 2) (piFrac, 0) k = (piHitTime k : ℕ∞) ∧
      inducedOrbit (jumpRegion 2) (piFrac, 0) k = nakadaMap^[piHitTime k] (piFrac, 0) := by
  induction k with
  | zero => simp [piHitTime]
  | succ k ih =>
    obtain ⟨hsum, horb⟩ := ih (by omega)
    have hstep : piHitTime k < piHitTime (k + 1) ∧ piHitTime (k + 1) ≤ 21 ∧
        piHitTime (k + 1) ∈ piJumpHitsList ∧
        ∀ m ∈ List.range 22, piHitTime k < m → m < piHitTime (k + 1) → m ∉ piJumpHitsList := by
      have hall : ∀ j ∈ List.range 12, piHitTime j < piHitTime (j + 1) ∧ piHitTime (j + 1) ≤ 21 ∧
          piHitTime (j + 1) ∈ piJumpHitsList ∧
          ∀ m ∈ List.range 22, piHitTime j < m → m < piHitTime (j + 1) →
            m ∉ piJumpHitsList := by decide
      exact hall k (List.mem_range.mpr (by omega))
    obtain ⟨hlt, hle21, hmem_hit, hmiss⟩ := hstep
    set d : ℕ := piHitTime (k + 1) - piHitTime k
    have hht : hittingTime (jumpRegion 2) (inducedOrbit (jumpRegion 2) (piFrac, 0) k) =
        (d : ℕ∞) := by
      refine hittingTime_eq_nat_iff.mpr ⟨by omega, ?_, fun m hm1 hmlt ↦ ?_⟩
      · rw [horb, ← Function.iterate_add_apply, show d + piHitTime k = piHitTime (k + 1) by omega]
        exact (iterate_nakadaMap_piFrac_mem_jumpRegion_iff_mem (by omega) hle21).mpr hmem_hit
      · rw [horb, ← Function.iterate_add_apply,
          iterate_nakadaMap_piFrac_mem_jumpRegion_iff_mem (by omega) (by omega)]
        exact hmiss (m + piHitTime k) (List.mem_range.mpr (by omega)) (by omega) (by omega)
    exact ⟨by rw [hitTimeSum_succ, hsum, hht, ← Nat.cast_add,
        show piHitTime k + d = piHitTime (k + 1) by omega],
      by rw [inducedOrbit_succ, inducedNakadaMap_of_hittingTime_eq_nat hht, horb,
        ← Function.iterate_add_apply, show d + piHitTime k = piHitTime (k + 1) by omega]⟩

/-- **Cumulative hitting times for the Fibonacci jump CF of `π - 3`**: the first 13 visit times
of `(π - 3, 0)` to `jumpRegion 2` are `[0, 1, 2, 4, 8, 10, 12, 13, 16, 17, 18, 19, 21]`. -/
theorem example_jump_hitTimeSum :
    (List.range 13).map (fun k ↦ (hitTimeSum (jumpRegion 2) (piFrac, 0) k).toNat) =
      [0, 1, 2, 4, 8, 10, 12, 13, 16, 17, 18, 19, 21] := by
  rw [show (List.range 13).map (fun k ↦ (hitTimeSum (jumpRegion 2) (piFrac, 0) k).toNat) =
      (List.range 13).map piHitTime from List.map_congr_left fun k hk ↦ by
        rw [(piHitTime_and_orbit (by have := List.mem_range.mp hk; omega)).1, ENat.toNat_natCast]]
  decide

end PiJumpHits

/-! ### 2. `Example \ref{eg: jump}`: Orbit Regions, GCF Digits, and Convergents of `π - 3` -/

section ExampleJump

private lemma piOrbit_mem_fibRegionDigit {k n a : ℕ} (hk : k ≤ 11) (ha : 2 ≤ a)
    (hbound : piHitTime k + (n + 1) ≤ 21)
    (hW : ∀ i < n, piDigitsSeq (piHitTime k + (i + 1)) = 1)
    (hA : piDigitsSeq (piHitTime k + (n + 1)) = a) :
    inducedOrbit (jumpRegion 2) (piFrac, 0) k ∈ fibRegionDigit n a := by
  have horb := (piHitTime_and_orbit (by omega : k ≤ 12)).2
  have hico : piFrac ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self piFrac_mem_Ioo
  have hmemJ : inducedOrbit (jumpRegion 2) (piFrac, 0) k ∈ jumpRegion 2 := by
    rw [horb]
    cases k with
    | zero =>
      simp only [piHitTime, piJumpHitsList, List.getD_cons_zero, Function.iterate_zero_apply,
        mem_jumpRegion_iff]
      exact ⟨hico, le_rfl, by norm_num⟩
    | succ m =>
      have hm_hit : 1 ≤ piHitTime (m + 1) ∧ piHitTime (m + 1) ≤ 21 ∧
          piHitTime (m + 1) ∈ piJumpHitsList := by
        have hall : ∀ j < 11, 1 ≤ piHitTime (j + 1) ∧ piHitTime (j + 1) ≤ 21 ∧
            piHitTime (j + 1) ∈ piJumpHitsList := by decide
        exact hall m (by omega)
      exact (iterate_nakadaMap_piFrac_mem_jumpRegion_iff_mem hm_hit.1 hm_hit.2.1).mpr hm_hit.2.2
  have hfst : (inducedOrbit (jumpRegion 2) (piFrac, 0) k).1 = gaussMap^[piHitTime k] piFrac := by
    rw [horb, iterate_nakadaMap_fst]
  have hirr : Irrational (inducedOrbit (jumpRegion 2) (piFrac, 0) k).1 := by
    rw [hfst]
    simpa [Int.fract_eq_self.mpr hico] using
      Irrational.iterate_gaussMap_fract irrational_piFrac (piHitTime k)
  have hshift : ∀ r, 1 ≤ r → cfDigit (gaussMap^[piHitTime k] piFrac) r =
      cfDigit piFrac (piHitTime k + r) := fun r hr ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
    rw [cfDigit_succ, ← Function.iterate_add_apply, add_comm m (piHitTime k), ← Nat.add_assoc,
      cfDigit_succ]
  rw [fibRegionDigit_def,
    mem_jumpRegionWordDigit_iff_of_irrational (by omega : 1 < 2)
      (fun w hw ↦ (isJumpWord_fibWord n w hw).1) ha hmemJ hirr, hfst]
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · rw [length_fibWord] at hi
    rw [hshift (i + 1) (Nat.succ_pos i), cfDigit_piFrac_eq (by omega) (by omega), hW i hi]
    simp [fibWord_def]
  · rw [length_fibWord, hshift (n + 1) (Nat.succ_pos n), cfDigit_piFrac_eq (by omega) hbound, hA]

/-- **Fibonacci jump orbit regions of `π - 3`**: exact partition cells `Δ_n(a)` entered by the
first 12 induced iterates `z_0^Δ, …, z_{11}^Δ` of `(π - 3, 0)`. -/
theorem example_jump_orbit_regions :
    inducedOrbit (jumpRegion 2) (piFrac, 0) 0 ∈ fibRegionDigit 0 7 ∧
      inducedOrbit (jumpRegion 2) (piFrac, 0) 1 ∈ fibRegionDigit 0 15 ∧
      inducedOrbit (jumpRegion 2) (piFrac, 0) 2 ∈ fibRegionDigit 1 292 ∧
      inducedOrbit (jumpRegion 2) (piFrac, 0) 3 ∈ fibRegionDigit 3 2 ∧
      inducedOrbit (jumpRegion 2) (piFrac, 0) 4 ∈ fibRegionDigit 1 3 ∧
      inducedOrbit (jumpRegion 2) (piFrac, 0) 5 ∈ fibRegionDigit 1 14 ∧
      inducedOrbit (jumpRegion 2) (piFrac, 0) 6 ∈ fibRegionDigit 0 2 ∧
      inducedOrbit (jumpRegion 2) (piFrac, 0) 7 ∈ fibRegionDigit 2 2 ∧
      inducedOrbit (jumpRegion 2) (piFrac, 0) 8 ∈ fibRegionDigit 0 2 ∧
      inducedOrbit (jumpRegion 2) (piFrac, 0) 9 ∈ fibRegionDigit 0 2 ∧
      inducedOrbit (jumpRegion 2) (piFrac, 0) 10 ∈ fibRegionDigit 0 2 ∧
      inducedOrbit (jumpRegion 2) (piFrac, 0) 11 ∈ fibRegionDigit 1 84 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    exact piOrbit_mem_fibRegionDigit (by omega) (by omega) (by decide) (by decide) (by decide)

private lemma piBlockDen_eq {m n : ℕ} (hm : 1 ≤ m) (hn : n ≤ 21) :
    cfBlockDen (Dynamics.cfPartQuotNat piFrac) m n = cfBlockDen piDigitsSeq m n := by
  rw [cfBlockDen_def, cfBlockDen_def]
  congr 1
  refine List.map_congr_left fun i hi ↦ ?_
  have hmem := List.Ico.mem.mp hi
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ i)
  rw [← cfDigit_eq_cfPartQuotNat (Ioo_subset_Ico_self piFrac_mem_Ioo) r,
    cfDigit_piFrac_eq (by omega) (by omega)]

private lemma piJumpIndex_eq {k : ℕ} (hk : k ≤ 11) :
    inducedIndex (jumpRegion 2) piFrac k = piJumpIndex k := by
  rw [inducedIndex_def, (piHitTime_and_orbit (by omega : k + 1 ≤ 12)).1, ENat.toNat_natCast,
    piJumpIndex]

private lemma piJumpIndex_le_20 {k : ℕ} (hk : k ≤ 11) : piJumpIndex k ≤ 20 :=
  (by decide : ∀ j < 12, piJumpIndex j ≤ 20) k (by omega)

private lemma strictMono_piJumpIndex : StrictMono piJumpIndex := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  by_cases hk : k < 12
  · exact (by decide : ∀ j < 12, piJumpIndex j < piJumpIndex (j + 1)) k hk
  · have hge : ∀ m, 13 ≤ m → piHitTime m = m + 9 := fun m hm ↦ by
      rw [piHitTime, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simpa [piJumpHitsList]), Option.getD_none]
    simp only [piJumpIndex, hge (k + 1) (by omega), hge (k + 2) (by omega)]; omega

private lemma piContraction_spanDen_eq {k : ℕ} (hk : k ≤ 11) :
    contractionSpanDen (Dynamics.cfPartQuotNat piFrac) (inducedIndex (jumpRegion 2) piFrac) k =
      contractionSpanDen piDigitsSeq piJumpIndex k := by
  have hle := piJumpIndex_le_20 hk
  cases k with
  | zero =>
    rw [contractionSpanDen_zero, contractionSpanDen_zero, piJumpIndex_eq (Nat.zero_le 11)]
    exact piBlockDen_eq le_rfl (by omega)
  | succ m =>
    rw [contractionSpanDen_succ, contractionSpanDen_succ, piJumpIndex_eq (by omega),
      piJumpIndex_eq hk]
    exact piBlockDen_eq (by omega) (by omega)

private lemma floor_piFrac : ⌊piFrac⌋ = 0 :=
  Int.floor_eq_iff.mpr ⟨by norm_num [piFrac_mem_Ioo.1.le], by norm_num [piFrac_mem_Ioo.2]⟩

private lemma piContraction_h_eq :
    (inducedContraction (jumpRegion 2) piFrac).h =
      (contraction ℚ 0 piDigitsSeq piJumpIndex).h := by
  rw [inducedContraction_def, contractionReal_def, floor_piFrac, contraction_h, contraction_h,
    contractionPartDen_zero, contractionPartDen_zero, piJumpIndex_eq (Nat.zero_le 11),
    piContraction_spanDen_eq (Nat.zero_le 11)]
  simp [piJumpIndex, piHitTime, piJumpHitsList]

private lemma piContraction_s_get?_eq {k : ℕ} (hk : k ≤ 10) :
    (inducedContraction (jumpRegion 2) piFrac).s.get? k =
      (contraction ℚ 0 piDigitsSeq piJumpIndex).s.get? k := by
  rw [inducedContraction_def, contractionReal_def, floor_piFrac, contraction_s_get?,
    contraction_s_get?]
  congr 2
  · cases k with
    | zero =>
      rw [contractionPartNum_zero, contractionPartNum_zero, piJumpIndex_eq (Nat.zero_le 11),
        piContraction_spanDen_eq (Nat.zero_le 11)]
    | succ m =>
      rw [contractionPartNum_succ, contractionPartNum_succ, piJumpIndex_eq (by omega),
        piJumpIndex_eq (by omega), piContraction_spanDen_eq (by omega),
        piContraction_spanDen_eq (by omega)]
  · cases k with
    | zero =>
      rw [contractionPartDen_one, contractionPartDen_one, piJumpIndex_eq (by omega),
        piContraction_spanDen_eq (by omega)]
      congr 2; exact piBlockDen_eq le_rfl (by have := piJumpIndex_le_20 (k := 1) (by omega); omega)
    | succ m =>
      rw [contractionPartDen_add_two, contractionPartDen_add_two, piJumpIndex_eq (by omega),
        piJumpIndex_eq (by omega), piContraction_spanDen_eq (by omega)]
      congr 2
      exact piBlockDen_eq (by omega) (by have := piJumpIndex_le_20 (k := m + 2) (by omega); omega)

private lemma contsAux_congr_of_prefix {K : Type*} [Field K] {g₁ g₂ : GenContFract K} {N : ℕ}
    (hh : g₁.h = g₂.h) (hs : ∀ j < N, g₁.s.get? j = g₂.s.get? j) :
    ∀ r ≤ N + 1, g₁.contsAux r = g₂.contsAux r := fun r ↦ by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr
    rcases r with _ | _ | m
    · rfl
    · simp [GenContFract.contsAux, hh]
    · simp only [GenContFract.contsAux, hs m (by omega), ih m (by omega) (by omega),
        ih (m + 1) (by omega) (by omega)]

/-- **Fibonacci jump GCF digits of `π - 3`**: exact leading partial denominator and first 11
partial-fraction pairs of `inducedContraction (jumpRegion 2) piFrac`. -/
theorem example_jump_digits :
    (inducedContraction (jumpRegion 2) piFrac).h = 0 ∧
      (List.range 11).map (fun k ↦ (inducedContraction (jumpRegion 2) piFrac).s.get? k) =
        [some ⟨1, 7⟩, some ⟨1, 16⟩, some ⟨-1, 881 / 3⟩, some ⟨-1 / 3, 11⟩,
         some ⟨-3, 5⟩, some ⟨-1, 15⟩, some ⟨1, 5 / 2⟩, some ⟨1 / 2, 5⟩,
         some ⟨2, 2⟩, some ⟨1, 2⟩, some ⟨1, 3⟩] := by
  refine ⟨by
    rw [piContraction_h_eq, contraction_h, contractionPartDen_zero]
    simp [piJumpIndex, piHitTime, piJumpHitsList], ?_⟩
  rw [show (List.range 11).map (fun k ↦ (inducedContraction (jumpRegion 2) piFrac).s.get? k) =
      (List.range 11).map (fun k ↦ (contraction ℚ 0 piDigitsSeq piJumpIndex).s.get? k) from
        List.map_congr_left fun k hk ↦
          piContraction_s_get?_eq (by have := List.mem_range.mp hk; omega),
    show List.range 11 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] by decide]
  simp only [List.map_cons, List.map_nil, contraction_s_get?, List.cons.injEq, and_true,
    Option.some.injEq, GenContFract.Pair.mk.injEq, contractionPartNum_zero, contractionPartNum_succ,
    contractionPartDen_add_two, contractionSpanDen_zero, contractionSpanDen_succ, piJumpIndex,
    piHitTime, piJumpHitsList, cfBlockDen_def]
  norm_num [piJumpIndex, piHitTime, piJumpHitsList, cfDenSeq_one, cfBlockDen_def, piDigitsSeq_def,
    piDigitsList_def, List.Ico.eq_cons, List.Ico.self_empty, List.Ico.eq_nil_of_le,
    continuant_nil, continuant_singleton, continuant_cons_cons]

/-- **Fibonacci jump convergents of `π - 3`**: exact first 12 convergents `P_k^Δ / Q_k^Δ`
(`0 ≤ k ≤ 11`) of `inducedContraction (jumpRegion 2) piFrac`. -/
theorem example_jump_convergents :
    (List.range 12).map (fun k ↦ (inducedContraction (jumpRegion 2) piFrac).convs k) =
      [0, 1 / 7, 16 / 113, 14093 / 99532, 51669 / 364913, 244252 / 1725033,
       3612111 / 25510582, 18549059 / 131002976, 48178703 / 340262731,
       114906465 / 811528438, 277991633 / 1963319607, 948881364 / 6701487259] := by
  have hcongr : (List.range 12).map (fun k ↦ (inducedContraction (jumpRegion 2) piFrac).convs k) =
      (List.range 12).map (fun k ↦
        (piNumTable.getD (piJumpIndex k) 0 : ℚ) / (piDenTable.getD (piJumpIndex k) 0 : ℚ)) := by
    refine List.map_congr_left fun k hk ↦ ?_
    have hk11 : k ≤ 11 := by have := List.mem_range.mp hk; omega
    have hconv_eq : (inducedContraction (jumpRegion 2) piFrac).convs k =
        (contraction ℚ 0 piDigitsSeq piJumpIndex).convs k :=
      congrArg (fun p : GenContFract.Pair ℚ ↦ p.a / p.b)
        (contsAux_congr_of_prefix (N := 11) piContraction_h_eq
          (fun j hj ↦ piContraction_s_get?_eq (by omega)) (k + 1) (by omega))
    have hle20 := piJumpIndex_le_20 hk11
    rw [hconv_eq, convs_contraction 0 strictMono_piJumpIndex fun j hj _ ↦ one_le_piDigitsSeq hj,
      show (0 : ℤ) = (piDigitsSeq 0 : ℤ) by rfl, cfNumSeqInt_natCast, Int.cast_natCast,
      cfNumSeq_piDigitsSeq_eq_table (by omega), cfDenSeq_piDigitsSeq_eq_table (by omega)]
  rw [hcongr, show List.range 12 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] by decide]
  simp only [List.map_cons, List.map_nil, piJumpIndex, piHitTime, piJumpHitsList, piNumTable,
    piDenTable]
  norm_num

end ExampleJump

/-! ### 3. Standalone Erratum 2 Disproof (`\eqref{G_Delta,M_Delta}` at `y = 0`) -/

section Erratum2

/-- **Counterexample for the unguarded jump hitting-time formula at `y = 0`**: for `b = 2`,
`W = [1, 1]`, and `a = 2`, the irrational periodic point `x = [0; 1, 1, 2, 1, 1, 2, …] ∈ (0, 1)`
satisfies `(x, 0) ∈ jumpRegionWordDigit 2 [1, 1] 2` and enters `jumpRegion 2` infinitely often,
yet `hittingTime (jumpRegion 2) (x, 0) = 2 ≠ 3`,
`inducedNakadaMap (jumpRegion 2) (x, 0) ≠ nakadaMap^[3] (x, 0)`, and
`inducedMatrix (jumpRegion 2) (x, 0) ≠ [[p([1, 1]), p([1, 1, 2])], [q([1, 1]), q([1, 1, 2])]]`. -/
theorem erratum_jump_zero_y_disproof :
    ∃ x : ℝ, Irrational x ∧ x ∈ Ioo (0 : ℝ) 1 ∧ EntersInfinitelyOften (jumpRegion 2) (x, 0) ∧
      (x, 0) ∈ jumpRegionWordDigit 2 [1, 1] 2 ∧
      hittingTime (jumpRegion 2) (x, 0) ≠ (([1, 1] : List ℕ).length + 1 : ℕ) ∧
      inducedNakadaMap (jumpRegion 2) (x, 0) ≠ nakadaMap^[([1, 1] : List ℕ).length + 1] (x, 0) ∧
      inducedMatrix (jumpRegion 2) (x, 0) ≠
        Matrix.of (fun i j : Fin 2 ↦
          match i, j with
          | 0, 0 => (wordNum [1, 1] : ℤ)
          | 0, 1 => (wordNum ([1, 1] ++ [2]) : ℤ)
          | 1, 0 => (wordDen [1, 1] : ℤ)
          | 1, 1 => (wordDen ([1, 1] ++ [2]) : ℤ)) := by
  let d : ℕ → ℕ := fun k ↦ if k % 3 = 0 then 2 else 1
  let x : ℝ := infEvalInt 0 d
  have hd : ∀ i, 1 ≤ i → 1 ≤ d i := fun i _ ↦ by dsimp [d]; split_ifs <;> omega
  have hx_irr : Irrational x := irrational_infEvalInt 0 hd
  have hx_oo : x ∈ Ioo (0 : ℝ) 1 := ⟨infEvalInt_zero_pos hd, infEvalInt_zero_lt_one hd⟩
  have hx_ico : x ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self hx_oo
  have hdig : ∀ k, 1 ≤ k → cfDigit x k = d k := fun k hk ↦ cfDigit_infEvalInt_zero hd hk
  have hgz : ∀ k : ℕ, gaussMap^[k] x ≠ 0 := fun k ↦ by
    simpa [Int.fract_eq_self.mpr hx_ico] using Irrational.iterate_gaussMap_fract_ne_zero hx_irr k
  have hinf : EntersInfinitelyOften (jumpRegion 2) (x, 0) := by
    rw [entersInfinitelyOften_fib_iff_not_preimage_inv_goldenRatio hx_oo hx_irr]
    intro n hpre
    obtain ⟨_, _, _, _, _, hdig_gr⟩ := golden_ratio_infEval_witness
    have hphi : (Real.goldenRatio)⁻¹ = (√5 - 1) / 2 := by
      rw [Real.inv_goldenRatio, Real.goldenConj]; ring
    have h2 : cfDigit x (3 * (n + 1)) = 1 := by
      have hshift : cfDigit (gaussMap^[n] x) (2 * n + 3) = cfDigit x (3 * (n + 1)) := by
        rw [show (2 * n + 3 : ℕ) = (2 * n + 2) + 1 by omega, cfDigit_succ,
          ← Function.iterate_add_apply, show 2 * n + 2 + n = 3 * n + 2 by omega,
          show 3 * (n + 1) = (3 * n + 2) + 1 by omega, cfDigit_succ]
      rw [← hshift, hpre, hphi]
      exact hdig_gr (2 * n + 3) (by omega)
    rw [hdig (3 * (n + 1)) (by omega)] at h2
    have hmod : 3 * (n + 1) % 3 = 0 := by omega
    simp [d, hmod] at h2
  have hxJ : (x, (0 : ℝ)) ∈ jumpRegion 2 := by
    rw [mem_jumpRegion_iff]; exact ⟨hx_ico, le_rfl, by norm_num⟩
  have hmem : (x, (0 : ℝ)) ∈ jumpRegionWordDigit 2 [1, 1] 2 := by
    rw [mem_jumpRegionWordDigit_iff_of_irrational (by omega : 1 < 2) (by decide) le_rfl hxJ hx_irr]
    refine ⟨fun i hi ↦ ?_, by
      simp only [List.length_cons, List.length_nil]
      rw [hdig 3 (by omega)]; rfl⟩
    simp only [List.length_cons, List.length_nil] at hi
    rw [hdig (i + 1) (by omega)]; interval_cases i <;> rfl
  have hq0 : cfDenSeq (cfDigit x) 0 = 1 := cfDenSeq_zero _
  have hq1 : cfDenSeq (cfDigit x) 1 = 1 := by rw [cfDenSeq_one, hdig 1 le_rfl]; rfl
  have hq2 : cfDenSeq (cfDigit x) 2 = 2 := by
    rw [cfDenSeq_add_two, hdig 2 (by omega), hq1, hq0]; rfl
  have hq3 : cfDenSeq (cfDigit x) 3 = 5 := by
    rw [cfDenSeq_add_two, hdig 3 (by omega), hq2, hq1]; rfl
  have hy1 : (nakadaMap^[1] (x, 0)).2 = 1 := by
    rw [iterate_nakadaMap_zero_snd_eq_div hx_ico le_rfl fun k _ ↦ hgz k, hq0, hq1]; norm_num
  have hy2 : (nakadaMap^[2] (x, 0)).2 = 1 / 2 := by
    rw [iterate_nakadaMap_zero_snd_eq_div hx_ico (by omega) fun k _ ↦ hgz k, hq1, hq2]; norm_num
  have hy3 : (nakadaMap^[3] (x, 0)).2 = 2 / 5 := by
    rw [iterate_nakadaMap_zero_snd_eq_div hx_ico (by omega) fun k _ ↦ hgz k, hq2, hq3]; norm_num
  have hht : hittingTime (jumpRegion 2) (x, 0) = ((2 : ℕ) : ℕ∞) := by
    refine hittingTime_eq_nat_iff.mpr ⟨by omega, ?_, fun m hm1 hmlt hm ↦ ?_⟩
    · rw [mem_jumpRegion_iff, iterate_nakadaMap_fst, hy2]
      exact ⟨iterate_gaussMap_mem_Ico hx_ico 2, by norm_num⟩
    · obtain rfl : m = 1 := by omega
      rw [mem_jumpRegion_iff, hy1] at hm; norm_num at hm
  refine ⟨x, hx_irr, hx_oo, hinf, hmem, by rw [hht]; decide, fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have hsnd := congrArg Prod.snd heq
    rw [inducedNakadaMap_of_hittingTime_eq_nat hht, hy2] at hsnd
    change (1 / 2 : ℝ) = (nakadaMap^[3] (x, 0)).2 at hsnd
    rw [hy3] at hsnd; norm_num at hsnd
  · have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 1 1) heq
    rw [inducedMatrix_def, hht, ENat.toNat_natCast, cfBlockMatrix_natCast_one_one,
      cfBlockDen_one_eq_cfDenSeq, hq2] at h11
    have hwd : wordDen ([1, 1] ++ [2]) = 5 := by
      rw [show ([1, 1] : List ℕ) = fibWord 2 from rfl, wordDen_fibWord_append]; decide
    simp only [Matrix.of_apply, hwd] at h11; omega

end Erratum2

end Papers.arxiv_2508_19743
