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

public import Papers.arxiv_2508_19743.LegendreHurwitzCF
public import Papers.arxiv_2508_19743.PiDigits

/-!
# Hurwitz–Borel Continued Fraction of `π - 3`, Erratum 1 Disproof, and Non-Vacuity

Formalizes the Hurwitz–Borel numerical example for `x = π - 3` in Section 3.2.1 of S. Sanderson,
*Superoptimal continued fractions* (`arXiv:2508.19743v2`), together with the compiling disproof for
Source Erratum 1 and a joint intended-domain non-vacuity certificate for the main superoptimality,
Legendre, and Hurwitz–Borel theorems.

## Main declarations

- **Nakada–Gauss bridge for `π - 3`**: `iterate_nakadaMap_piFrac_snd`,
  `iterate_gaussMap_piFrac_bounds`,
  `iterate_gaussMap_piFrac_bounds_two`,
  `iterate_nakadaMap_piFrac_mem_verticalRect`,
  `hurwitz_piFrac_mem_table`.
- **Hurwitz–Borel example on `π - 3`**: `example_hurwitz_hitTimeSum`,
  `example_hurwitz_orbit_regions`, `example_hurwitz_digits`,
  `example_hurwitz_convergents`,
  `example_hurwitz_convergents_range`.
- **Compiling erratum disproof**: `erratum_contraction_nonzero_head_disproof`.
- **Joint non-vacuity certificate**: `superoptimal_legendre_hurwitz_nonvacuity`.

## Source correspondence

From `superoptimal_continued_fractions.tex`:

- `\label{eg: hurwitz}` (lines 661–678): `example_hurwitz_hitTimeSum`,
  `example_hurwitz_orbit_regions`, `example_hurwitz_digits`, `example_hurwitz_convergents`,
  `example_hurwitz_convergents_range`.
- `\label{defn: contraction}`, `\label{thm: seidel}` (lines 208–220):
  `erratum_contraction_nonzero_head_disproof`.
- `\label{eps_C_so_thm}`, `\label{leg_socf}`, `\label{hurwitz_socf}` (lines 359–363, 553–555,
  579–581): `superoptimal_legendre_hurwitz_nonvacuity`.
-/

@[expose] public section

open Filter Function GenContFract MeasureTheory Set Topology
open scoped Matrix

namespace Papers.arxiv_2508_19743

/-! ### 1. Reusable Nakada and Gauss Orbit Bridge for `π - 3` -/

section PiOrbitBridge

private lemma piFrac_zero_mem_nakadaDomain : (piFrac, (0 : ℝ)) ∈ nakadaDomain :=
  ⟨Ioo_subset_Ico_self piFrac_mem_Ioo, le_rfl, zero_le_one⟩

private lemma iterate_gaussMap_piFrac_pos (n : ℕ) : 0 < gaussMap^[n] piFrac :=
  lt_of_le_of_ne (iterate_gaussMap_mem_Ico (Ioo_subset_Ico_self piFrac_mem_Ioo) n).1
    (Ne.symm (iterate_gaussMap_piFrac_ne_zero n))

/-- Exact denominator-ratio formula `(nakadaMap^[n] (piFrac, 0)).2 = q_{n - 1} / q_n` for
`1 ≤ n ≤ 21`. -/
theorem iterate_nakadaMap_piFrac_snd (n : ℕ) (hn1 : 1 ≤ n) (hn21 : n ≤ 21) :
    (nakadaMap^[n] (piFrac, 0)).2 =
      (cfDenSeq piDigitsSeq (n - 1) : ℝ) / cfDenSeq piDigitsSeq n := by
  rw [iterate_nakadaMap_zero_snd_eq_div (Ioo_subset_Ico_self piFrac_mem_Ioo) hn1
      (fun k _ ↦ iterate_gaussMap_piFrac_ne_zero k),
    cfDenSeq_piFrac_eq (by omega), cfDenSeq_piFrac_eq hn21]

private lemma inv_iterate_gaussMap_piFrac (n : ℕ) (hn : n ≤ 20) :
    (gaussMap^[n] piFrac)⁻¹ = (piDigitsSeq (n + 1) : ℝ) + gaussMap^[n + 1] piFrac := by
  have h1 := cfDigit_succ_cast_int (Ioo_subset_Ico_self piFrac_mem_Ioo) n
  have h2 := cfDigit_piFrac_eq (Nat.succ_pos n) (by omega)
  rw [inv_eq_gaussDigit_add_gaussMap, show (gaussDigit (gaussMap^[n] piFrac) : ℝ) =
    (piDigitsSeq (n + 1) : ℝ) by rw [← h1, h2, Int.cast_natCast], Function.iterate_succ_apply']

/-- One-digit rational enclosure
`1 / (a_{n + 1} + 1) < gaussMap^[n] piFrac < 1 / a_{n + 1}` for every `n ≤ 20`. -/
theorem iterate_gaussMap_piFrac_bounds (n : ℕ) (hn : n ≤ 20) :
    (1 : ℝ) / ((piDigitsSeq (n + 1) : ℝ) + 1) < gaussMap^[n] piFrac ∧
      gaussMap^[n] piFrac < 1 / (piDigitsSeq (n + 1) : ℝ) := by
  have hx_pos := iterate_gaussMap_piFrac_pos n
  have hnext_pos := iterate_gaussMap_piFrac_pos (n + 1)
  have hnext_lt : gaussMap^[n + 1] piFrac < 1 :=
    (iterate_gaussMap_mem_Ico (Ioo_subset_Ico_self piFrac_mem_Ioo) (n + 1)).2
  have ha_pos : (0 : ℝ) < piDigitsSeq (n + 1) :=
    Nat.cast_pos.mpr (one_le_piDigitsSeq (Nat.succ_pos n))
  have hinv := inv_iterate_gaussMap_piFrac n hn
  exact ⟨by rw [one_div, inv_lt_comm₀ (by positivity) hx_pos]; linarith,
    by rw [one_div, lt_inv_comm₀ hx_pos ha_pos]; linarith⟩

/-- Two-digit rational enclosure for `gaussMap^[n] piFrac` valid for all `n ≤ 19`:
`a_{n + 2} / (a_{n + 1} * a_{n + 2} + 1) < gaussMap^[n] piFrac` and
`gaussMap^[n] piFrac < (a_{n + 2} + 1) / (a_{n + 1} * (a_{n + 2} + 1) + 1)`. -/
theorem iterate_gaussMap_piFrac_bounds_two (n : ℕ) (hn : n ≤ 19) :
    (piDigitsSeq (n + 2) : ℝ) / ((piDigitsSeq (n + 1) : ℝ) * (piDigitsSeq (n + 2) : ℝ) + 1) <
        gaussMap^[n] piFrac ∧
      gaussMap^[n] piFrac <
        ((piDigitsSeq (n + 2) : ℝ) + 1) /
          ((piDigitsSeq (n + 1) : ℝ) * ((piDigitsSeq (n + 2) : ℝ) + 1) + 1) := by
  have hx_pos := iterate_gaussMap_piFrac_pos n
  set a1 : ℝ := (piDigitsSeq (n + 1) : ℝ)
  set a2 : ℝ := (piDigitsSeq (n + 2) : ℝ)
  have ha1 : 0 < a1 := Nat.cast_pos.mpr (one_le_piDigitsSeq (by omega))
  have ha2 : 0 < a2 := Nat.cast_pos.mpr (one_le_piDigitsSeq (by omega))
  obtain ⟨hnext_lo, hnext_hi⟩ := iterate_gaussMap_piFrac_bounds (n + 1) (by omega)
  have hinv : (gaussMap^[n] piFrac)⁻¹ = a1 + gaussMap^[n + 1] piFrac :=
    inv_iterate_gaussMap_piFrac n (by omega)
  have hhi_inv : (gaussMap^[n] piFrac)⁻¹ < (a1 * a2 + 1) / a2 := by
    linarith [show a1 + 1 / a2 = (a1 * a2 + 1) / a2 by field_simp [ha2.ne']]
  have hlo_inv : (a1 * (a2 + 1) + 1) / (a2 + 1) < (gaussMap^[n] piFrac)⁻¹ := by
    linarith [show a1 + 1 / (a2 + 1) = (a1 * (a2 + 1) + 1) / (a2 + 1) by
      field_simp [(by linarith : a2 + 1 ≠ 0)]]
  exact ⟨by simpa [inv_div] using (inv_lt_inv₀ (by positivity) (inv_pos.mpr hx_pos)).mpr hhi_inv,
    by simpa [inv_div] using (inv_lt_inv₀ (inv_pos.mpr hx_pos) (by positivity)).mpr hlo_inv⟩

/-- Every iterate `nakadaMap^[n] (piFrac, 0)` (`n ≤ 20`) lies in the vertical Markov rectangle
`nakadaVerticalRect (piDigitsSeq (n + 1))`. -/
theorem iterate_nakadaMap_piFrac_mem_verticalRect (n : ℕ) (hn : n ≤ 20) :
    nakadaMap^[n] (piFrac, 0) ∈ nakadaVerticalRect (piDigitsSeq (n + 1)) := by
  have hdom := iterate_nakadaMap_mem_nakadaDomain piFrac_zero_mem_nakadaDomain n
  obtain ⟨hlo, hhi⟩ := iterate_gaussMap_piFrac_bounds n hn
  rw [nakadaVerticalRect_def]
  exact ⟨⟨⟨by rw [iterate_nakadaMap_fst]; exact hlo,
    by rw [iterate_nakadaMap_fst]; exact hhi.le⟩, hdom.2⟩, hdom⟩

private def piNumTable : List ℕ :=
  [0, 1, 15, 16, 4687, 4703, 9390, 14093, 37576, 51669, 192583, 244252, 3612111, 7468474,
   11080585, 18549059, 48178703, 114906465, 277991633, 670889731, 948881364, 80376924307]

private def piDenTable : List ℕ :=
  [1, 7, 106, 113, 33102, 33215, 66317, 99532, 265381, 364913, 1360120, 1725033, 25510582,
   52746197, 78256779, 131002976, 340262731, 811528438, 1963319607, 4738167652, 6701487259,
   567663097408]

private lemma cfNumSeq_piDigitsSeq_eq_table {n : ℕ} (hn : n < 22) :
    cfNumSeq piDigitsSeq n = (piNumTable[n]?).getD 0 := by
  simpa [List.getElem?_map, List.getElem?_range hn, piNumTable] using
    congrArg (fun l ↦ (l[n]?).getD 0) cfNumSeq_piDigitsSeq_values

private lemma cfDenSeq_piDigitsSeq_eq_table {n : ℕ} (hn : n < 22) :
    cfDenSeq piDigitsSeq n = (piDenTable[n]?).getD 0 := by
  simpa [List.getElem?_map, List.getElem?_range hn, piDenTable] using
    congrArg (fun l ↦ (l[n]?).getD 0) cfDenSeq_piDigitsSeq_values

private lemma piFrac_mem_hurwitzRegion_iff_sq {n : ℕ} (hn1 : 1 ≤ n) (hn19 : n ≤ 19) :
    nakadaMap^[n] (piFrac, 0) ∈ hurwitzRegion ↔
      5 * (((piDenTable[n - 1]?).getD 0 : ℝ)) ^ 2 <
        (((piDenTable[n]?).getD 0 : ℝ) +
          gaussMap^[n] piFrac * ((piDenTable[n - 1]?).getD 0 : ℝ)) ^ 2 := by
  have hdom := iterate_nakadaMap_mem_nakadaDomain piFrac_zero_mem_nakadaDomain n
  have hqc_nat : 0 < (piDenTable[n]?).getD 0 := by
    rw [← cfDenSeq_piDigitsSeq_eq_table (by omega)]
    exact cfDenSeq_pos fun j hj _ ↦ one_le_piDigitsSeq hj
  set qp : ℝ := ((piDenTable[n - 1]?).getD 0 : ℝ); set qc : ℝ := ((piDenTable[n]?).getD 0 : ℝ)
  set x : ℝ := gaussMap^[n] piFrac
  have hqc : 0 < qc := Nat.cast_pos.mpr hqc_nat; have hqp : 0 ≤ qp := Nat.cast_nonneg _
  have hx_nn : 0 ≤ x := (iterate_gaussMap_piFrac_pos n).le
  have hs5 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  rw [mem_hurwitzRegion_iff, and_iff_right hdom, approxFunc_def, iterate_nakadaMap_fst,
    iterate_nakadaMap_piFrac_snd n hn1 (by omega), cfDenSeq_piDigitsSeq_eq_table (by omega),
    cfDenSeq_piDigitsSeq_eq_table (by omega), div_lt_div_iff₀ (by positivity) hs5, one_mul]
  have hscaled : qp / qc * Real.sqrt 5 < 1 + x * (qp / qc) ↔ qp * Real.sqrt 5 < qc + x * qp := by
    have hL : qp / qc * Real.sqrt 5 * qc = qp * Real.sqrt 5 := by field_simp [hqc.ne']
    have hR : (1 + x * (qp / qc)) * qc = qc + x * qp := by field_simp [hqc.ne']
    exact ⟨fun h ↦ by linarith [mul_lt_mul_of_pos_right h hqc], fun h ↦ by nlinarith⟩
  rw [hscaled]
  have h5eq : (qp * Real.sqrt 5) ^ 2 = 5 * qp ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
  exact ⟨fun h ↦ by nlinarith [mul_nonneg hqp hs5.le, show 0 < qc + x * qp by positivity],
    fun h ↦ by nlinarith [mul_nonneg hqp hs5.le, show 0 < qc + x * qp by positivity]⟩

private def hurwitzPiHitFinset : Finset ℕ := {1, 2, 4, 6, 8, 10, 12, 13, 16, 17, 18, 19}
private def hurwitzPiMissFinset : Finset ℕ := {3, 5, 7, 9, 11, 14, 15}

private lemma hurwitz_piFrac_hit_check :
    ∀ n ∈ hurwitzPiHitFinset,
      let d := piDigitsSeq (n + 1) * piDigitsSeq (n + 2) + 1
      5 * (d * (piDenTable[n - 1]?).getD 0) ^ 2 <
        (d * (piDenTable[n]?).getD 0 + piDigitsSeq (n + 2) * (piDenTable[n - 1]?).getD 0) ^ 2 := by
  decide

private lemma hurwitz_piFrac_miss_check :
    ∀ n ∈ hurwitzPiMissFinset,
      let d := piDigitsSeq (n + 1) * (piDigitsSeq (n + 2) + 1) + 1
      (d * (piDenTable[n]?).getD 0 + (piDigitsSeq (n + 2) + 1) * (piDenTable[n - 1]?).getD 0) ^ 2 ≤
        5 * (d * (piDenTable[n - 1]?).getD 0) ^ 2 := by
  decide

/-- Exact 19-step membership table for the forward `nakadaMap`-orbit of `(π - 3, 0)` in
`hurwitzRegion`: for `1 ≤ n ≤ 19`, `nakadaMap^[n] (piFrac, 0) ∈ hurwitzRegion` if and only if
`n ∈ {1, 2, 4, 6, 8, 10, 12, 13, 16, 17, 18, 19}`. -/
theorem hurwitz_piFrac_mem_table (n : ℕ) (hn1 : 1 ≤ n) (hn19 : n ≤ 19) :
    nakadaMap^[n] (piFrac, 0) ∈ hurwitzRegion ↔
      n ∈ ({1, 2, 4, 6, 8, 10, 12, 13, 16, 17, 18, 19} : Finset ℕ) := by
  rw [piFrac_mem_hurwitzRegion_iff_sq hn1 hn19]
  set a1 : ℝ := (piDigitsSeq (n + 1) : ℝ); set a2 : ℝ := (piDigitsSeq (n + 2) : ℝ)
  set qp : ℝ := ((piDenTable[n - 1]?).getD 0 : ℝ); set qc : ℝ := ((piDenTable[n]?).getD 0 : ℝ)
  have hqp : 0 ≤ qp := Nat.cast_nonneg _; have hqc : 0 ≤ qc := Nat.cast_nonneg _
  have hx_nn : 0 ≤ gaussMap^[n] piFrac := (iterate_gaussMap_piFrac_pos n).le
  obtain ⟨hx_lo, hx_hi⟩ := iterate_gaussMap_piFrac_bounds_two n hn19
  have hscale : ∀ d : ℝ, 0 < d →
      (5 * qp ^ 2 < (qc + gaussMap^[n] piFrac * qp) ^ 2 ↔
        5 * (d * qp) ^ 2 < (d * (qc + gaussMap^[n] piFrac * qp)) ^ 2) := fun d hd ↦ by
    have h1 : 5 * (d * qp) ^ 2 = d ^ 2 * (5 * qp ^ 2) := by ring
    have h2 : (d * (qc + gaussMap^[n] piFrac * qp)) ^ 2 =
        d ^ 2 * (qc + gaussMap^[n] piFrac * qp) ^ 2 := by ring
    rw [h1, h2, mul_lt_mul_iff_right₀ (pow_pos hd 2)]
  by_cases hmem : n ∈ hurwitzPiHitFinset
  · refine iff_of_true ?_ hmem
    have hR := (Nat.cast_lt (α := ℝ)).mpr (by simpa only using hurwitz_piFrac_hit_check n hmem)
    push_cast at hR
    set d : ℝ := a1 * a2 + 1; have hd : 0 < d := by positivity
    rw [hscale d hd]
    have hmul : d * qc + a2 * qp ≤ d * (qc + gaussMap^[n] piFrac * qp) := by
      nlinarith [(div_lt_iff₀ hd).mp hx_lo]
    nlinarith [show 0 ≤ d * qc + a2 * qp by positivity]
  · refine iff_of_false ?_ hmem
    have hnat := hurwitz_piFrac_miss_check n
      (((by decide : ∀ m ∈ Finset.Icc 1 19, m ∈ hurwitzPiHitFinset ∨ m ∈ hurwitzPiMissFinset) n
        (Finset.mem_Icc.mpr ⟨hn1, hn19⟩)).resolve_left hmem)
    have hR := (Nat.cast_le (α := ℝ)).mpr (by simpa only using hnat)
    push_cast at hR
    set d : ℝ := a1 * (a2 + 1) + 1; have hd : 0 < d := by positivity
    rw [hscale d hd]
    have hmul : d * (qc + gaussMap^[n] piFrac * qp) ≤ d * qc + (a2 + 1) * qp := by
      nlinarith [(lt_div_iff₀ hd).mp hx_hi]
    intro hlt; nlinarith [show 0 ≤ d * (qc + gaussMap^[n] piFrac * qp) by positivity]

end PiOrbitBridge

/-! ### 2. Hurwitz–Borel Continued Fraction of `π - 3` -/

section HurwitzExample

private def hurwitzPiHits : List ℕ := [0, 1, 2, 4, 6, 8, 10, 12, 13, 16, 17, 18, 19]

private lemma hurwitzPiHits_step_spec :
    ∀ k ∈ Finset.range 12,
      let j := (hurwitzPiHits[k]?).getD 0
      let j' := (hurwitzPiHits[k + 1]?).getD 0
      j < j' ∧ j' ≤ 19 ∧ j' ∈ hurwitzPiHitFinset ∧
        ∀ m ∈ Finset.Ico 1 (j' - j), j + m ∉ hurwitzPiHitFinset := by
  decide

private lemma piFrac_entersInfinitelyOften_hurwitz :
    EntersInfinitelyOften hurwitzRegion (piFrac, 0) :=
  entersInfinitelyOften_hurwitzRegion_of_irrational piFrac_mem_Ioo irrational_piFrac

private lemma piFrac_hitTimeSum_eq {k : ℕ} (hk : k ≤ 12) :
    (hitTimeSum hurwitzRegion (piFrac, 0) k).toNat = (hurwitzPiHits[k]?).getD 0 := by
  induction k with
  | zero => simp [hurwitzPiHits]
  | succ k ih =>
    have hspec := hurwitzPiHits_step_spec k (Finset.mem_range.mpr (by omega))
    dsimp only at hspec; obtain ⟨hlt, hle19, hhit, hmiss⟩ := hspec
    set j := (hurwitzPiHits[k]?).getD 0; set j' := (hurwitzPiHits[k + 1]?).getD 0
    have hinf := piFrac_entersInfinitelyOften_hurwitz
    have ihk : (hitTimeSum hurwitzRegion (piFrac, 0) k).toNat = j := ih (by omega)
    have hht : hittingTime hurwitzRegion (inducedOrbit hurwitzRegion (piFrac, 0) k) =
        ((j' - j : ℕ) : ℕ∞) := by
      refine hittingTime_eq_nat_iff.mpr ⟨by omega, ?_, fun m hm1 hmlt ↦ ?_⟩
      · rw [inducedOrbit_eq_iterate_nakadaMap_hitTimeSum hinf k, ihk,
          ← Function.iterate_add_apply, show j' - j + j = j' by omega,
          hurwitz_piFrac_mem_table j' (by omega) hle19]; exact hhit
      · rw [inducedOrbit_eq_iterate_nakadaMap_hitTimeSum hinf k, ihk,
          ← Function.iterate_add_apply, add_comm,
          hurwitz_piFrac_mem_table (j + m) (by omega) (by omega)]
        exact hmiss m (Finset.mem_Ico.mpr ⟨hm1, hmlt⟩)
    rw [hitTimeSum_toNat_succ hinf k, ihk, hht, ENat.toNat_natCast]; omega

private lemma piFrac_hittingTime_eq {k : ℕ} (hk : k < 12) :
    hittingTime hurwitzRegion (inducedOrbit hurwitzRegion (piFrac, 0) k) =
      (((hurwitzPiHits[k + 1]?).getD 0 - (hurwitzPiHits[k]?).getD 0 : ℕ) : ℕ∞) := by
  have hinf := piFrac_entersInfinitelyOften_hurwitz
  have hsub := hitTimeSum_toNat_sub_eq_hittingTime hinf k
  rw [piFrac_hitTimeSum_eq (by omega), piFrac_hitTimeSum_eq (by omega)] at hsub
  rw [← ENat.natCast_toNat (hittingTime_inducedOrbit_ne_top_of_entersInfinitelyOften hinf k),
    ← hsub]

/-- Exact first 13 cumulative hitting times `j_0, …, j_{12}` of `(π - 3, 0)` into `hurwitzRegion`.
-/
theorem example_hurwitz_hitTimeSum :
    (List.range 13).map (fun k ↦ (hitTimeSum hurwitzRegion (piFrac, 0) k).toNat) =
      [0, 1, 2, 4, 6, 8, 10, 12, 13, 16, 17, 18, 19] := by
  rw [List.map_congr_left fun k hk ↦ piFrac_hitTimeSum_eq (by have := List.mem_range.mp hk; omega)]
  decide

private lemma piFrac_inducedOrbit_mem_hurwitzRegion (k : ℕ) :
    inducedOrbit hurwitzRegion (piFrac, 0) k ∈ hurwitzRegion := by
  cases k with
  | zero =>
    rw [inducedOrbit_zero, mem_hurwitzRegion_iff, approxFunc_zero_right]
    exact ⟨piFrac_zero_mem_nakadaDomain, div_pos zero_lt_one (Real.sqrt_pos.mpr (by norm_num))⟩
  | succ m => exact inducedOrbit_succ_mem piFrac_entersInfinitelyOften_hurwitz m

private lemma hurwitzPiHits_le_18 {k : ℕ} (hk : k < 12) : (hurwitzPiHits[k]?).getD 0 ≤ 18 :=
  (by decide : ∀ i ∈ Finset.range 12, (hurwitzPiHits[i]?).getD 0 ≤ 18) k (Finset.mem_range.mpr hk)

private lemma piFrac_orbit_shift_mem_rect {k m a : ℕ} (hk : k < 12) (hm : m ≤ 2)
    (ha : piDigitsSeq ((hurwitzPiHits[k]?).getD 0 + m + 1) = a) :
    nakadaMap^[m] (inducedOrbit hurwitzRegion (piFrac, 0) k) ∈ nakadaVerticalRect a := by
  have h18 := hurwitzPiHits_le_18 hk
  rw [inducedOrbit_eq_iterate_nakadaMap_hitTimeSum piFrac_entersInfinitelyOften_hurwitz k,
    piFrac_hitTimeSum_eq (by omega), ← Function.iterate_add_apply, add_comm m, ← ha]
  exact iterate_nakadaMap_piFrac_mem_verticalRect _ (by omega)

private lemma piFrac_orbit_mem_delta1 {k a : ℕ} (hk : k < 12)
    (hstep : (hurwitzPiHits[k + 1]?).getD 0 - (hurwitzPiHits[k]?).getD 0 = 1)
    (ha : piDigitsSeq ((hurwitzPiHits[k]?).getD 0 + 1) = a) :
    inducedOrbit hurwitzRegion (piFrac, 0) k ∈ hurwitzDelta1Digit a :=
  ⟨⟨piFrac_inducedOrbit_mem_hurwitzRegion k, by rw [piFrac_hittingTime_eq hk, hstep]⟩,
    piFrac_orbit_shift_mem_rect (m := 0) hk (by omega) ha⟩

private lemma piFrac_orbit_mem_delta21 {k a : ℕ} (hk : k < 12)
    (hstep : (hurwitzPiHits[k + 1]?).getD 0 - (hurwitzPiHits[k]?).getD 0 = 2)
    (ha1 : piDigitsSeq ((hurwitzPiHits[k]?).getD 0 + 1) = 1)
    (ha2 : piDigitsSeq ((hurwitzPiHits[k]?).getD 0 + 2) = a) :
    inducedOrbit hurwitzRegion (piFrac, 0) k ∈ hurwitzDelta21Digit a :=
  ⟨⟨⟨piFrac_inducedOrbit_mem_hurwitzRegion k, by rw [piFrac_hittingTime_eq hk, hstep]⟩,
      piFrac_orbit_shift_mem_rect (m := 0) hk (by omega) ha1⟩,
    piFrac_orbit_shift_mem_rect (m := 1) hk (by omega) ha2⟩

private lemma piFrac_orbit_mem_delta3 {k a : ℕ} (hk : k < 12)
    (hstep : (hurwitzPiHits[k + 1]?).getD 0 - (hurwitzPiHits[k]?).getD 0 = 3)
    (ha3 : piDigitsSeq ((hurwitzPiHits[k]?).getD 0 + 3) = a) :
    inducedOrbit hurwitzRegion (piFrac, 0) k ∈ hurwitzDelta3Digit a :=
  ⟨⟨piFrac_inducedOrbit_mem_hurwitzRegion k, by rw [piFrac_hittingTime_eq hk, hstep]⟩,
    piFrac_orbit_shift_mem_rect (m := 2) hk le_rfl ha3⟩

/-- Certification of all 12 Hurwitz–Borel orbit cells `z_0^Δ, …, z_{11}^Δ` for `x = π - 3`. -/
theorem example_hurwitz_orbit_regions :
    inducedOrbit hurwitzRegion (piFrac, 0) 0 ∈ hurwitzDelta1Digit 7 ∧
      inducedOrbit hurwitzRegion (piFrac, 0) 1 ∈ hurwitzDelta1Digit 15 ∧
      inducedOrbit hurwitzRegion (piFrac, 0) 2 ∈ hurwitzDelta21Digit 292 ∧
      inducedOrbit hurwitzRegion (piFrac, 0) 3 ∈ hurwitzDelta21Digit 1 ∧
      inducedOrbit hurwitzRegion (piFrac, 0) 4 ∈ hurwitzDelta21Digit 2 ∧
      inducedOrbit hurwitzRegion (piFrac, 0) 5 ∈ hurwitzDelta21Digit 3 ∧
      inducedOrbit hurwitzRegion (piFrac, 0) 6 ∈ hurwitzDelta21Digit 14 ∧
      inducedOrbit hurwitzRegion (piFrac, 0) 7 ∈ hurwitzDelta1Digit 2 ∧
      inducedOrbit hurwitzRegion (piFrac, 0) 8 ∈ hurwitzDelta3Digit 2 ∧
      inducedOrbit hurwitzRegion (piFrac, 0) 9 ∈ hurwitzDelta1Digit 2 ∧
      inducedOrbit hurwitzRegion (piFrac, 0) 10 ∈ hurwitzDelta1Digit 2 ∧
      inducedOrbit hurwitzRegion (piFrac, 0) 11 ∈ hurwitzDelta1Digit 2 :=
  ⟨piFrac_orbit_mem_delta1 (by omega) (by decide) (by decide),
   piFrac_orbit_mem_delta1 (by omega) (by decide) (by decide),
   piFrac_orbit_mem_delta21 (by omega) (by decide) (by decide) (by decide),
   piFrac_orbit_mem_delta21 (by omega) (by decide) (by decide) (by decide),
   piFrac_orbit_mem_delta21 (by omega) (by decide) (by decide) (by decide),
   piFrac_orbit_mem_delta21 (by omega) (by decide) (by decide) (by decide),
   piFrac_orbit_mem_delta21 (by omega) (by decide) (by decide) (by decide),
   piFrac_orbit_mem_delta1 (by omega) (by decide) (by decide),
   piFrac_orbit_mem_delta3 (by omega) (by decide) (by decide),
   piFrac_orbit_mem_delta1 (by omega) (by decide) (by decide),
   piFrac_orbit_mem_delta1 (by omega) (by decide) (by decide),
   piFrac_orbit_mem_delta1 (by omega) (by decide) (by decide)⟩

private def HurwitzCellData (z : ℝ × ℝ) (r s q : ℤ) (d : ℕ) : Prop :=
  inducedR hurwitzRegion z = r ∧ inducedS hurwitzRegion z = s ∧
    inducedQ hurwitzRegion z = q ∧ (hittingTime hurwitzRegion z).toNat = d

private lemma cellData_delta1 {a : ℕ} {z : ℝ × ℝ} (hz : z ∈ hurwitzDelta1Digit a) :
    HurwitzCellData z 0 1 a 1 :=
  ⟨by rw [inducedR_def, inducedMatrix_hurwitz_delta1 hz]; rfl,
   by rw [inducedS_def, inducedMatrix_hurwitz_delta1 hz]; rfl,
   by rw [inducedQ_def, inducedMatrix_hurwitz_delta1 hz]; rfl, by rw [hz.1.2]; rfl⟩

private lemma cellData_delta21 {a : ℕ} {z : ℝ × ℝ} (hz : z ∈ hurwitzDelta21Digit a) :
    HurwitzCellData z 1 1 ((a : ℤ) + 1) 2 :=
  ⟨by rw [inducedR_def, inducedMatrix_hurwitz_delta21 hz]; rfl,
   by rw [inducedS_def, inducedMatrix_hurwitz_delta21 hz]; rfl,
   by rw [inducedQ_def, inducedMatrix_hurwitz_delta21 hz]; rfl, by rw [hz.1.1.2]; rfl⟩

private lemma cellData_delta3 {a : ℕ} {z : ℝ × ℝ} (hz : z ∈ hurwitzDelta3Digit a) :
    HurwitzCellData z 1 2 (2 * (a : ℤ) + 1) 3 :=
  ⟨by rw [inducedR_def, inducedMatrix_hurwitz_delta3 hz]; rfl,
   by rw [inducedS_def, inducedMatrix_hurwitz_delta3 hz]; rfl,
   by rw [inducedQ_def, inducedMatrix_hurwitz_delta3 hz]; rfl, by rw [hz.1.2]; rfl⟩

private lemma piFrac_s_get?_succ_eq {k : ℕ} {r0 s0 q0 r1 s1 q1 r2 s2 q2 : ℤ} {d0 d1 d2 : ℕ}
    (h0 : HurwitzCellData (inducedOrbit hurwitzRegion (piFrac, 0) k) r0 s0 q0 d0)
    (h1 : HurwitzCellData (inducedOrbit hurwitzRegion (piFrac, 0) (k + 1)) r1 s1 q1 d1)
    (h2 : HurwitzCellData (inducedOrbit hurwitzRegion (piFrac, 0) (k + 2)) r2 s2 q2 d2)
    (α β : ℚ) (hα : ((-1 : ℚ) ^ (d1 + 1) * (s0 : ℚ)) / (s1 : ℚ) = α)
    (hβ : (q1 : ℚ) + ((s1 : ℚ) * (r2 : ℚ)) / (s2 : ℚ) = β) :
    (inducedContraction hurwitzRegion piFrac).s.get? (k + 1) = some ⟨α, β⟩ := by
  rw [inducedContraction_s_get?_succ piFrac_mem_Ioo irrational_piFrac
    piFrac_entersInfinitelyOften_hurwitz k, inducedAlpha_def, inducedBeta_def,
    ← inducedOrbit_succ, ← inducedOrbit_succ, h0.2.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2.1, h2.2.1,
    hα, hβ]

/-- Exact leading partial denominator `β_0^Δ = 0` and first 11 partial-fraction pairs
`(α_k^Δ, β_{k + 1}^Δ)` (`0 ≤ k ≤ 10`) of the Hurwitz–Borel continued fraction of `π - 3`. -/
theorem example_hurwitz_digits :
    (inducedContraction hurwitzRegion piFrac).h = 0 ∧
      (List.range 11).map (fun k ↦ (inducedContraction hurwitzRegion piFrac).s.get? k) =
        [some ⟨1, 7⟩, some ⟨1, 16⟩, some ⟨-1, 294⟩, some ⟨-1, 3⟩, some ⟨-1, 4⟩, some ⟨-1, 5⟩,
         some ⟨-1, 15⟩, some ⟨1, 5 / 2⟩, some ⟨1 / 2, 5⟩, some ⟨2, 2⟩, some ⟨1, 2⟩] := by
  obtain ⟨hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz7, hz8, hz9, hz10, hz11⟩ :=
    example_hurwitz_orbit_regions
  have e0 := cellData_delta1 hz0; have e1 := cellData_delta1 hz1
  have e2 := cellData_delta21 hz2; have e3 := cellData_delta21 hz3
  have e4 := cellData_delta21 hz4; have e5 := cellData_delta21 hz5
  have e6 := cellData_delta21 hz6; have e7 := cellData_delta1 hz7
  have e8 := cellData_delta3 hz8; have e9 := cellData_delta1 hz9
  have e10 := cellData_delta1 hz10; have e11 := cellData_delta1 hz11
  have hinf := piFrac_entersInfinitelyOften_hurwitz
  have hs0 : (inducedContraction hurwitzRegion piFrac).s.get? 0 = some ⟨1, 7⟩ := by
    rw [inducedContraction_s_get?_zero piFrac_mem_Ioo irrational_piFrac hinf, inducedBeta_def,
      show inducedNakadaMap hurwitzRegion (piFrac, 0) =
        inducedOrbit hurwitzRegion (piFrac, 0) 1 by rw [inducedOrbit_succ, inducedOrbit_zero]]
    simp only [HurwitzCellData, inducedOrbit_zero] at e0
    rw [e0.2.1, e0.2.2.1, e0.2.2.2, e1.1, e1.2.1]; norm_num
  refine ⟨by
    rw [inducedContraction_h piFrac_mem_Ioo hinf]
    simp only [HurwitzCellData, inducedOrbit_zero] at e0; rw [e0.1, e0.2.1]; norm_num, ?_⟩
  rw [show List.range 11 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] by decide]
  simp only [List.map_cons, List.map_nil, hs0,
    piFrac_s_get?_succ_eq e0 e1 e2 1 16 (by norm_num) (by norm_num),
    piFrac_s_get?_succ_eq e1 e2 e3 (-1) 294 (by norm_num) (by norm_num),
    piFrac_s_get?_succ_eq e2 e3 e4 (-1) 3 (by norm_num) (by norm_num),
    piFrac_s_get?_succ_eq e3 e4 e5 (-1) 4 (by norm_num) (by norm_num),
    piFrac_s_get?_succ_eq e4 e5 e6 (-1) 5 (by norm_num) (by norm_num),
    piFrac_s_get?_succ_eq e5 e6 e7 (-1) 15 (by norm_num) (by norm_num),
    piFrac_s_get?_succ_eq e6 e7 e8 1 (5 / 2) (by norm_num) (by norm_num),
    piFrac_s_get?_succ_eq e7 e8 e9 (1 / 2) 5 (by norm_num) (by norm_num),
    piFrac_s_get?_succ_eq e8 e9 e10 2 2 (by norm_num) (by norm_num),
    piFrac_s_get?_succ_eq e9 e10 e11 1 2 (by norm_num) (by norm_num)]

private lemma piFrac_hurwitz_conv_eq {k : ℕ} (hk : k < 12) :
    (inducedContraction hurwitzRegion piFrac).convs k =
      (((piNumTable[(hurwitzPiHits[k + 1]?).getD 0 - 1]?).getD 0 : ℕ) : ℚ) /
        (((piDenTable[(hurwitzPiHits[k + 1]?).getD 0 - 1]?).getD 0 : ℕ) : ℚ) := by
  have hfl : ⌊piFrac⌋ = 0 :=
    Int.floor_eq_iff.mpr ⟨by norm_num [piFrac_mem_Ioo.1.le], by norm_num [piFrac_mem_Ioo.2]⟩
  have hidx_eq : inducedIndex hurwitzRegion piFrac k = (hurwitzPiHits[k + 1]?).getD 0 - 1 := by
    rw [inducedIndex_def, piFrac_hitTimeSum_eq (by omega)]
  have hidx_lt : (hurwitzPiHits[k + 1]?).getD 0 - 1 < 22 :=
    (by decide : ∀ i ∈ Finset.range 12, (hurwitzPiHits[i + 1]?).getD 0 - 1 < 22) k
      (Finset.mem_range.mpr hk)
  rw [inducedContraction_convs irrational_piFrac piFrac_entersInfinitelyOften_hurwitz k,
    convergent_eq_cfNumSeqInt_div_cfDenSeq irrational_piFrac,
    Int.fract_eq_self.mpr (Ioo_subset_Ico_self piFrac_mem_Ioo), hfl,
    show (0 : ℤ) = (cfDigit piFrac 0 : ℤ) by simp, cfNumSeqInt_natCast, Int.cast_natCast, hidx_eq,
    cfNumSeq_piFrac_eq (by omega), cfDenSeq_piFrac_eq (by omega),
    cfNumSeq_piDigitsSeq_eq_table hidx_lt, cfDenSeq_piDigitsSeq_eq_table hidx_lt]

/-- Exact table of the first 12 convergents `P_0^Δ / Q_0^Δ, …, P_{11}^Δ / Q_{11}^Δ` of the
Hurwitz–Borel continued fraction of `π - 3`. -/
theorem example_hurwitz_convergents :
    (List.range 12).map (fun k ↦ (inducedContraction hurwitzRegion piFrac).convs k) =
      [0, 1 / 7, 16 / 113, 4703 / 33215, 14093 / 99532, 51669 / 364913, 244252 / 1725033,
       3612111 / 25510582, 18549059 / 131002976, 48178703 / 340262731, 114906465 / 811528438,
       277991633 / 1963319607] := by
  rw [List.map_congr_left fun k hk ↦ piFrac_hurwitz_conv_eq (List.mem_range.mp hk),
    show List.range 12 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] by decide]
  norm_num [piNumTable, piDenTable, hurwitzPiHits]

/-- The convergents of the Hurwitz–Borel continued fraction of `π - 3` form a valid GCF-expansion
whose denominators strictly increase and whose range equals the exact set of rationals satisfying
Hurwitz's bound `Real.approxCoeff piFrac q < 1 / √5`. -/
theorem example_hurwitz_convergents_range :
    EntersInfinitelyOften hurwitzRegion (piFrac, 0) ∧
      IsGcfExpansion piFrac (inducedContraction hurwitzRegion piFrac) ∧
      StrictMono (fun k : ℕ ↦ ((inducedContraction hurwitzRegion piFrac).convs k).den) ∧
      Set.range (inducedContraction hurwitzRegion piFrac).convs =
        {q : ℚ | Real.approxCoeff piFrac q < 1 / Real.sqrt 5} :=
  hurwitz_socf.1 piFrac piFrac_mem_Ioo irrational_piFrac

end HurwitzExample

/-! ### 3. Compiling Disproof for Source Erratum 1 -/

section Erratum1Disproof

/-- **Counterexample to setting `q_{[0, n_0]} := p_{[1, n_0]}` when `a₀ ≠ 0`**: for the irrational
`x = √2 = [1; 2, 2, …]` (`a₀ = 1`) and strictly increasing index sequence `n_k = 2 * k`, omitting
`a₀ * q_{n_0}` gives `β_0 = p_{[1, 0]} / q_{[1, 0]} = 0 ≠ 1 = p_0 / q_0`, shifts every
convergent by `-1`, and converges to `√2 - 1 ≠ √2`, failing to converge to `√2`. -/
theorem erratum_contraction_nonzero_head_disproof :
    let a : ℕ → ℕ := fun _ ↦ 2
    let n : ℕ → ℕ := fun k ↦ 2 * k
    let buggyGCF : GenContFract ℝ :=
      ⟨(cfBlockNum a 1 (n 0) : ℝ) / cfBlockDen a 1 (n 0), (contraction ℝ 1 a n).s⟩
    Irrational √2 ∧ StrictMono n ∧ infEvalInt 1 a = √2 ∧ buggyGCF.h = 0 ∧
      (cfNumSeqInt 1 a (n 0) : ℝ) / cfDenSeq a (n 0) = 1 ∧
      buggyGCF.convs 0 = 0 ∧ buggyGCF.convs 1 = 2 / 5 ∧ buggyGCF.convs 2 = 12 / 29 ∧
      buggyGCF.convs 0 ≠ (cfNumSeqInt 1 a (n 0) : ℝ) / cfDenSeq a (n 0) ∧
      Tendsto buggyGCF.convs atTop (𝓝 (√2 - 1)) ∧ ¬ Tendsto buggyGCF.convs atTop (𝓝 √2) := by
  let a : ℕ → ℕ := fun _ ↦ 2; let n : ℕ → ℕ := fun k ↦ 2 * k
  obtain ⟨_, _, hc0, hc1, hc2, htend⟩ := contraction_nonzero_head_sharpness_witness
  have hsm : StrictMono n := fun i j hij ↦ by dsimp [n]; omega
  have heval : infEvalInt 1 a = √2 := tendsto_nhds_unique
    (tendsto_convs_contraction 1 (fun _ _ ↦ by norm_num [a]) hsm)
    contraction_sqrt_two_even_witness.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hpq0 : (cfNumSeqInt 1 a (n 0) : ℝ) / cfDenSeq a (n 0) = 1 := by simp [n]
  exact ⟨irrational_sqrt_two, hsm, heval, by simp, hpq0, hc0, hc1, hc2,
    by rw [hc0, hpq0]; norm_num, htend, fun h ↦ by linarith [tendsto_nhds_unique htend h]⟩

end Erratum1Disproof

/-! ### 4. Joint Intended-Domain Non-Vacuity Certificate -/

section NonVacuity

private lemma ae_restrict_Ioo_neBot : (ae (volume.restrict (Ioo (0 : ℝ) 1))).NeBot := by
  refine ae_neBot.mpr fun h0 ↦ ?_
  have h1 := congrArg (fun μ : Measure ℝ ↦ μ univ) h0
  simp only [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one,
    FunLike.coe_zero, Pi.zero_apply, one_ne_zero] at h1

/-- **Joint intended-domain non-vacuity certificate** for `ae_isSuperoptimal_inducedContraction`,
`legendre_socf`, and `hurwitz_socf`:
1. Verifies all hypotheses of `ae_isSuperoptimal_inducedContraction` jointly on `hurwitzRegion`
   (`ε = 1 / √5`, `C = √5 * log 2`) and extracts an explicit witness `x ∈ (0, 1)` attaining
   `(1 / √5, √5 * log 2)`-superoptimality.
2. Verifies all hypotheses of `legendre_socf` at the strict non-Hurwitz parameter `ε₀ = 1 / 3` and
   extracts a witness `x ∈ (0, 1)` attaining `(1 / 3, 3 * log 2)`-superoptimality and exact
   approximation-coefficient exhaustion.
3. Instantiates the global deterministic part of `hurwitz_socf` on the transcendental number
   `piFrac = π - 3 ∈ (0, 1)`. -/
theorem superoptimal_legendre_hurwitz_nonvacuity :
    (0 < Real.sqrt 5 * Real.log 2 ∧ nakadaMeasure (frontier hurwitzRegion) = 0 ∧
      hurwitzRegion ⊆ approxFunc ⁻¹' Icc 0 (1 / Real.sqrt 5) ∧
      nakadaMeasure.real hurwitzRegion = 1 / (Real.sqrt 5 * Real.log 2) ∧
      0 < nakadaMeasure.real hurwitzRegion ∧
      nakadaMeasure.real hurwitzRegion ≤ 1 / (Real.sqrt 5 * Real.log 2) ∧
      ∃ x ∈ Ioo (0 : ℝ) 1,
        EntersInfinitelyOften hurwitzRegion (x, 0) ∧
          IsSuperoptimal (1 / Real.sqrt 5) (Real.sqrt 5 * Real.log 2) x
            (inducedContraction hurwitzRegion x)) ∧
    ((0 : ℝ) < 1 / 3 ∧ (1 / 3 : ℝ) ≤ 1 / 2 ∧
      ∃ x ∈ Ioo (0 : ℝ) 1,
        EntersInfinitelyOften (legendreRegion (1 / 3)) (x, 0) ∧
          IsSuperoptimal (1 / 3) (3 * Real.log 2) x
            (inducedContraction (legendreRegion (1 / 3)) x) ∧
          StrictMono (fun k : ℕ ↦ ((inducedContraction (legendreRegion (1 / 3)) x).convs k).den) ∧
          Set.range (inducedContraction (legendreRegion (1 / 3)) x).convs =
            {q : ℚ | Real.approxCoeff x q < 1 / 3}) ∧
    (piFrac ∈ Ioo (0 : ℝ) 1 ∧ Irrational piFrac ∧
      EntersInfinitelyOften hurwitzRegion (piFrac, 0) ∧
      IsGcfExpansion piFrac (inducedContraction hurwitzRegion piFrac) ∧
      StrictMono (fun k : ℕ ↦ ((inducedContraction hurwitzRegion piFrac).convs k).den) ∧
      Set.range (inducedContraction hurwitzRegion piFrac).convs =
        {q : ℚ | Real.approxCoeff piFrac q < 1 / Real.sqrt 5}) := by
  have : (ae (volume.restrict (Ioo (0 : ℝ) 1))).NeBot := ae_restrict_Ioo_neBot
  have hC : 0 < Real.sqrt 5 * Real.log 2 :=
    mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.log_pos (by norm_num))
  have hfr := nakadaMeasure_frontier_hurwitzRegion; have hmeas := nakadaMeasure_real_hurwitzRegion
  have hsub : hurwitzRegion ⊆ approxFunc ⁻¹' Icc 0 (1 / Real.sqrt 5) :=
    (legendreRegion_subset_approxFunc_preimage (1 / Real.sqrt 5)).trans
      (preimage_mono Ico_subset_Icc_self)
  have hpos : 0 < nakadaMeasure.real hurwitzRegion := hmeas ▸ div_pos zero_lt_one hC
  obtain ⟨x₁, hx₁, hinf₁, hso₁⟩ := ((ae_restrict_mem measurableSet_Ioo).and
    (ae_isSuperoptimal_inducedContraction hC hfr hsub hpos hmeas.le)).exists
  obtain ⟨x₂, hx₂, hinf₂, hso₂, hsm₂, hrange₂⟩ := ((ae_restrict_mem measurableSet_Ioo).and
    (legendre_socf (ε₀ := 1 / 3) (by norm_num) (by norm_num))).exists
  obtain ⟨hinf_pi, hgcf_pi, hsm_pi, hrange_pi⟩ := example_hurwitz_convergents_range
  exact ⟨⟨hC, hfr, hsub, hmeas, hpos, hmeas.le, x₁, hx₁, hinf₁, hso₁⟩,
    ⟨by norm_num, by norm_num, x₂, hx₂, hinf₂,
      (show Real.log 2 / (1 / 3 : ℝ) = 3 * Real.log 2 by ring) ▸ hso₂, hsm₂, hrange₂⟩,
    ⟨piFrac_mem_Ioo, irrational_piFrac, hinf_pi, hgcf_pi, hsm_pi, hrange_pi⟩⟩

end NonVacuity

end Papers.arxiv_2508_19743
