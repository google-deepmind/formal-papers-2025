module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Beck, Emily Clader, "Musical
   Chords by the Numbers", arXiv:2505.13411 (v2), https://arxiv.org/abs/2505.13411v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2505_13411.Basic

/-!
# Five Just Scales, Kepler Characterization, and Equal Temperament (`arXiv:2505.13411v2`)

Formalizes the irrationality of 12-tone equal temperament (Section 1), Kepler's Monochord No. 2
and its characterizing properties (Section 2, Footnote 2, Table 1), the five scales A–E of
Section 5 (Table 4), the 1% rational approximation property of the continued fraction scale
(Scale C), the equality of symmetric harmonicities between Scales C and D (Footnote 7), and the
interval symmetric harmonicities `h_1, …, h_{11}` of all five scales (Tables 2 and 5).

## Main declarations

- `irrational_rpow_one_div_twelve`, `not_exists_rat_pow_twelve_eq_two`,
  `not_exists_equal_tempered_octave_ratios`: `2 ^ (1 / 12 : ℝ)` is irrational, so no rational just
  scale has equal consecutive step ratios.
- `keplerScale`, `carlosSuperJustScale`, `continuedFractionScale`, `stolzenburgScale`,
  `pythagoreanScale`: the five 12-tone just scales A, B, C, D, E of Table 4.
- `IsKeplerCharacterized`, `keplerScale_isKeplerCharacterized`, `keplerScale_unique`: uniqueness
  of Kepler's just scale from the `4 : 5 : 6` major triads C-E-G, F-A-C, G-B-D, octave symmetry
  `r_s * r_{12-s} = 2` (`s ≠ 6`), and tritone `r_6 = r_4 * r_2`.
- `continuedFractionScale_within_one_percent`: each ratio of Scale C lies within `1%` of
  `2 ^ (n / 12)`.
- `symmIntervalHarmonicity_continuedFraction_eq_stolzenburg`: Scales C and D yield identical
  interval and chord symmetric harmonicities.

## Source correspondence

- `chords.tex:199–200`: irrationality of `\sqrt[12]{2}` and impossibility of equal-tempered just
  scales (`irrational_rpow_one_div_twelve`, `not_exists_rat_pow_twelve_eq_two`,
  `not_exists_equal_tempered_octave_ratios`).
- `chords.tex:216–238`, Footnote 2, Table 1: Kepler's Monochord No. 2 (`keplerScale`) and its
  uniqueness (`keplerScale_unique`).
- `chords.tex:417–427`, Table 2: interval symmetric harmonicities of Kepler's scale.
- `chords.tex:504–567`, Footnote 7, Tables 4 and 5: Scales A–E, continued-fraction `1%` bound,
  equality of symmetric harmonicities for Scales C and D, and interval symmetric harmonicities
  `h_1, …, h_{11}`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2505_13411

public section

/-- The 12-tone equal-tempered semitone ratio `2 ^ (1 / 12 : ℝ)` is irrational
(`chords.tex:200`). -/
theorem irrational_rpow_one_div_twelve : Irrational ((2 : ℝ) ^ ((1 : ℝ) / 12)) := by
  have h2nonneg : (0 : ℝ) ≤ 2 := by norm_num
  have hpow : ((2 : ℝ) ^ ((1 : ℝ) / 12)) ^ (12 : ℕ) = (2 : ℤ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2nonneg]
    norm_num
  have hgt1 : (1 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 12) :=
    Real.one_lt_rpow (by norm_num) (by norm_num)
  have hlt2 : (2 : ℝ) ^ ((1 : ℝ) / 12) < (2 : ℝ) := by
    have h2 : (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := by simp
    conv_rhs => rw [h2]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  refine irrational_nrt_of_notint_nrt 12 2 hpow ?_ (by norm_num)
  rintro ⟨y, hy⟩
  rw [hy] at hgt1 hlt2
  have hy1 : (1 : ℤ) < y := Int.cast_lt.mp (by exact_mod_cast hgt1)
  have hy2 : y < (2 : ℤ) := Int.cast_lt.mp hlt2
  omega

/-- No rational frequency ratio `q : ℚ` satisfies `q ^ 12 = 2`, so no rational just scale can be
equal-tempered (`chords.tex:199–200`). -/
theorem not_exists_rat_pow_twelve_eq_two : ¬ ∃ q : ℚ, q ^ 12 = 2 := by
  rintro ⟨q, hq⟩
  have hpos : (0 : ℝ) < (q : ℝ) := by
    by_contra hle
    push Not at hle
    have hqR : (q : ℝ) ^ (12 : ℕ) = 2 := by exact_mod_cast hq
    by_cases h0 : (q : ℝ) = 0
    · rw [h0] at hqR; norm_num at hqR
    · have hlt : (q : ℝ) < 0 := lt_of_le_of_ne hle h0
      have hneg_pos : 0 < -(q : ℝ) := neg_pos.mpr hlt
      have hneg_pow : (-(q : ℝ)) ^ (12 : ℕ) = 2 := by
        calc (-(q : ℝ)) ^ (12 : ℕ) = (q : ℝ) ^ (12 : ℕ) := by ring
          _ = 2 := hqR
      have heq : -(q : ℝ) = (2 : ℝ) ^ ((1 : ℝ) / 12) := by
        calc -(q : ℝ) = ((-(q : ℝ)) ^ (12 : ℕ)) ^ ((1 : ℝ) / 12) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hneg_pos.le]
              norm_num
          _ = (2 : ℝ) ^ ((1 : ℝ) / 12) := by rw [hneg_pow]
      exact irrational_rpow_one_div_twelve ⟨-q, by push_cast; exact heq⟩
  have hqR : (q : ℝ) ^ (12 : ℕ) = 2 := by exact_mod_cast hq
  have heq : (q : ℝ) = (2 : ℝ) ^ ((1 : ℝ) / 12) := by
    calc (q : ℝ) = ((q : ℝ) ^ (12 : ℕ)) ^ ((1 : ℝ) / 12) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
          norm_num
      _ = (2 : ℝ) ^ ((1 : ℝ) / 12) := by rw [hqR]
  exact irrational_rpow_one_div_twelve ⟨q, heq⟩

/-- No 12-step rational sequence from `1` to `2` can have constant consecutive step ratio
(`chords.tex:199–200`). -/
theorem not_exists_equal_tempered_octave_ratios :
    ¬ ∃ (r : Fin 13 → ℚ) (q : ℚ),
      r 0 = 1 ∧ r 12 = 2 ∧ ∀ i : Fin 12, r i.succ = q * r i.castSucc := by
  rintro ⟨r, q, hr0, hr12, hstep⟩
  have hpow : ∀ k : ℕ, (hk : k ≤ 12) → r ⟨k, Nat.lt_succ_of_le hk⟩ = q ^ k := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa using hr0
    | succ k ih =>
      intro hk
      have hk12 : k < 12 := Nat.lt_of_succ_le hk
      have h1 := hstep ⟨k, hk12⟩
      rw [Fin.castSucc_mk] at h1
      have h2 := ih (Nat.le_of_lt hk12)
      exact h1.trans (by rw [h2, pow_succ'])
  have hq12 : q ^ 12 = 2 := by
    have h12 := hpow 12 le_rfl
    rw [← h12]
    exact hr12
  exact not_exists_rat_pow_twelve_eq_two ⟨q, hq12⟩

private def scaleOfCoprimePairs (t : Fin 12 → ℕ × ℕ) (ht0 : t 0 = (1, 1))
    (htpos : ∀ i, 0 < (t i).1 ∧ 0 < (t i).2) : JustScale 12 where
  ratio n :=
    let p := t ⟨n.val, ZMod.val_lt n⟩
    (p.1 : ℚ) / (p.2 : ℚ)
  ratio_zero := by
    change ((t 0).1 : ℚ) / ((t 0).2 : ℚ) = 1
    rw [ht0]
    norm_num
  ratio_pos n := by
    dsimp
    have h := htpos ⟨n.val, ZMod.val_lt n⟩
    exact div_pos (Nat.cast_pos.mpr h.1) (Nat.cast_pos.mpr h.2)

private lemma symmIntervalHarmonicity_scaleOfCoprimePairs (t : Fin 12 → ℕ × ℕ)
    (ht0 : t 0 = (1, 1)) (htpos : ∀ i, 0 < (t i).1 ∧ 0 < (t i).2)
    (htcop : ∀ i, Nat.Coprime (t i).1 (t i).2) (n : ZMod 12) :
    symmIntervalHarmonicity (scaleOfCoprimePairs t ht0 htpos) n =
      min ((t ⟨n.val, ZMod.val_lt n⟩).1 * (t ⟨n.val, ZMod.val_lt n⟩).2)
        ((t ⟨(-n).val, ZMod.val_lt (-n)⟩).1 * (t ⟨(-n).val, ZMod.val_lt (-n)⟩).2) := by
  rw [symmIntervalHarmonicity_def]
  dsimp [scaleOfCoprimePairs]
  have hb1 : (t ⟨n.val, ZMod.val_lt n⟩).2 ≠ 0 := (htpos _).2.ne'
  have hb2 : (t ⟨(-n).val, ZMod.val_lt (-n)⟩).2 ≠ 0 := (htpos _).2.ne'
  rw [reducedProd_of_coprime hb1 (htcop _), reducedProd_of_coprime hb2 (htcop _)]

/-- Coprime `(numerator, denominator)` table for Kepler's Monochord No. 2 (Scale A). -/
def keplerPairs : Fin 12 → ℕ × ℕ :=
  ![(1, 1), (16, 15), (9, 8), (6, 5), (5, 4), (4, 3),
    (45, 32), (3, 2), (8, 5), (5, 3), (16, 9), (15, 8)]

/-- Coprime `(numerator, denominator)` table for Wendy Carlos's super just scale (Scale B). -/
def carlosPairs : Fin 12 → ℕ × ℕ :=
  ![(1, 1), (17, 16), (9, 8), (6, 5), (5, 4), (4, 3),
    (11, 8), (3, 2), (13, 8), (5, 3), (7, 4), (15, 8)]

/-- Coprime `(numerator, denominator)` table for the continued fraction scale (Scale C). -/
def continuedFractionPairs : Fin 12 → ℕ × ℕ :=
  ![(1, 1), (17, 16), (9, 8), (6, 5), (5, 4), (4, 3),
    (17, 12), (3, 2), (8, 5), (5, 3), (16, 9), (15, 8)]

/-- Coprime `(numerator, denominator)` table for Stolzenburg's rational tuning (Scale D). -/
def stolzenburgPairs : Fin 12 → ℕ × ℕ :=
  ![(1, 1), (16, 15), (9, 8), (6, 5), (5, 4), (4, 3),
    (17, 12), (3, 2), (8, 5), (5, 3), (16, 9), (15, 8)]

/-- Coprime `(numerator, denominator)` table for the Pythagorean scale (Scale E). -/
def pythagoreanPairs : Fin 12 → ℕ × ℕ :=
  ![(1, 1), (256, 243), (9, 8), (32, 27), (81, 64), (4, 3),
    (729, 512), (3, 2), (128, 81), (27, 16), (16, 9), (243, 128)]

theorem keplerPairs_def :
    keplerPairs = ![(1, 1), (16, 15), (9, 8), (6, 5), (5, 4), (4, 3),
      (45, 32), (3, 2), (8, 5), (5, 3), (16, 9), (15, 8)] := by
  dsimp [keplerPairs]

theorem carlosPairs_def :
    carlosPairs = ![(1, 1), (17, 16), (9, 8), (6, 5), (5, 4), (4, 3),
      (11, 8), (3, 2), (13, 8), (5, 3), (7, 4), (15, 8)] := by
  dsimp [carlosPairs]

theorem continuedFractionPairs_def :
    continuedFractionPairs = ![(1, 1), (17, 16), (9, 8), (6, 5), (5, 4), (4, 3),
      (17, 12), (3, 2), (8, 5), (5, 3), (16, 9), (15, 8)] := by
  dsimp [continuedFractionPairs]

theorem stolzenburgPairs_def :
    stolzenburgPairs = ![(1, 1), (16, 15), (9, 8), (6, 5), (5, 4), (4, 3),
      (17, 12), (3, 2), (8, 5), (5, 3), (16, 9), (15, 8)] := by
  dsimp [stolzenburgPairs]

theorem pythagoreanPairs_def :
    pythagoreanPairs = ![(1, 1), (256, 243), (9, 8), (32, 27), (81, 64), (4, 3),
      (729, 512), (3, 2), (128, 81), (27, 16), (16, 9), (243, 128)] := by
  dsimp [pythagoreanPairs]

/-- **Scale A**: Kepler's Monochord No. 2 (transposed down a fifth) (`chords.tex:216–238`,
Table 1). -/
def keplerScale : JustScale 12 :=
  scaleOfCoprimePairs keplerPairs rfl (by intro i; fin_cases i <;> decide)

/-- **Scale B**: Wendy Carlos's super just scale using primes `≤ 17` (`chords.tex:506`,
Table 4). -/
def carlosSuperJustScale : JustScale 12 :=
  scaleOfCoprimePairs carlosPairs rfl (by intro i; fin_cases i <;> decide)

/-- **Scale C**: Continued-fraction just scale approximating each power of `2 ^ (1 / 12)` by
the first convergent within `1%` (`chords.tex:507`, Table 4). -/
def continuedFractionScale : JustScale 12 :=
  scaleOfCoprimePairs continuedFractionPairs rfl (by intro i; fin_cases i <;> decide)

/-- **Scale D**: Stolzenburg's rational tuning (`chords.tex:508–510`, Table 4). -/
def stolzenburgScale : JustScale 12 :=
  scaleOfCoprimePairs stolzenburgPairs rfl (by intro i; fin_cases i <;> decide)

/-- **Scale E**: Pythagorean just scale generated by the circle of fifths (`chords.tex:511`,
Table 4). -/
def pythagoreanScale : JustScale 12 :=
  scaleOfCoprimePairs pythagoreanPairs rfl (by intro i; fin_cases i <;> decide)

/-- Evaluation of `keplerScale.ratio` on `ZMod 12`. -/
theorem keplerScale_ratio (n : ZMod 12) :
    keplerScale.ratio n =
      ((keplerPairs ⟨n.val, ZMod.val_lt n⟩).1 : ℚ) /
        ((keplerPairs ⟨n.val, ZMod.val_lt n⟩).2 : ℚ) := by
  dsimp [keplerScale, scaleOfCoprimePairs]

/-- Evaluation of `carlosSuperJustScale.ratio` on `ZMod 12`. -/
theorem carlosSuperJustScale_ratio (n : ZMod 12) :
    carlosSuperJustScale.ratio n =
      ((carlosPairs ⟨n.val, ZMod.val_lt n⟩).1 : ℚ) /
        ((carlosPairs ⟨n.val, ZMod.val_lt n⟩).2 : ℚ) := by
  dsimp [carlosSuperJustScale, scaleOfCoprimePairs]

/-- Evaluation of `continuedFractionScale.ratio` on `ZMod 12`. -/
theorem continuedFractionScale_ratio (n : ZMod 12) :
    continuedFractionScale.ratio n =
      ((continuedFractionPairs ⟨n.val, ZMod.val_lt n⟩).1 : ℚ) /
        ((continuedFractionPairs ⟨n.val, ZMod.val_lt n⟩).2 : ℚ) := by
  dsimp [continuedFractionScale, scaleOfCoprimePairs]

/-- Evaluation of `stolzenburgScale.ratio` on `ZMod 12`. -/
theorem stolzenburgScale_ratio (n : ZMod 12) :
    stolzenburgScale.ratio n =
      ((stolzenburgPairs ⟨n.val, ZMod.val_lt n⟩).1 : ℚ) /
        ((stolzenburgPairs ⟨n.val, ZMod.val_lt n⟩).2 : ℚ) := by
  dsimp [stolzenburgScale, scaleOfCoprimePairs]

/-- Evaluation of `pythagoreanScale.ratio` on `ZMod 12`. -/
theorem pythagoreanScale_ratio (n : ZMod 12) :
    pythagoreanScale.ratio n =
      ((pythagoreanPairs ⟨n.val, ZMod.val_lt n⟩).1 : ℚ) /
        ((pythagoreanPairs ⟨n.val, ZMod.val_lt n⟩).2 : ℚ) := by
  dsimp [pythagoreanScale, scaleOfCoprimePairs]

/-- Characterization conditions of Kepler's Monochord No. 2 (`chords.tex:216–223`, Footnote 2):
1. The three main major triads C-E-G (`{0, 4, 7}`), F-A-C (`{5, 9, 0}` with top C at ratio `2`),
   and G-B-D (`{7, 11, 2}` with top D at `2 * ratio 2`) have frequency ratios `4 : 5 : 6`.
2. Octave symmetry on non-tritone steps: `ratio s * ratio (12 - s) = 2` for `1 ≤ s ≤ 11`, `s ≠ 6`.
3. Tritone ratio: `ratio 6 = ratio 4 * ratio 2`. -/
def IsKeplerCharacterized (S : JustScale 12) : Prop :=
  S.ratio 4 = 5 / 4 ∧ S.ratio 7 = 3 / 2 ∧
  S.ratio 9 / S.ratio 5 = 5 / 4 ∧ 2 / S.ratio 5 = 3 / 2 ∧
  S.ratio 11 / S.ratio 7 = 5 / 4 ∧ (2 * S.ratio 2) / S.ratio 7 = 3 / 2 ∧
  (∀ s : ℕ, 1 ≤ s → s ≤ 11 → s ≠ 6 →
    S.ratio (s : ZMod 12) * S.ratio ((12 - s : ℕ) : ZMod 12) = 2) ∧
  S.ratio 6 = S.ratio 4 * S.ratio 2

private lemma keplerScale_ratio_fin (i : Fin 12) :
    keplerScale.ratio (i.val : ZMod 12) = ((keplerPairs i).1 : ℚ) / ((keplerPairs i).2 : ℚ) := by
  fin_cases i <;> rfl

private lemma continuedFractionScale_ratio_fin (i : Fin 12) :
    continuedFractionScale.ratio (i.val : ZMod 12) =
      ((continuedFractionPairs i).1 : ℚ) / ((continuedFractionPairs i).2 : ℚ) := by
  fin_cases i <;> rfl

/-- Kepler's just scale satisfies all characterizing properties of Footnote 2. -/
theorem keplerScale_isKeplerCharacterized : IsKeplerCharacterized keplerScale := by
  dsimp [IsKeplerCharacterized]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change keplerScale.ratio ((4 : Fin 12).val : ZMod 12) = 5 / 4
    rw [keplerScale_ratio_fin]; dsimp [keplerPairs]
  · change keplerScale.ratio ((7 : Fin 12).val : ZMod 12) = 3 / 2
    rw [keplerScale_ratio_fin]; dsimp [keplerPairs]
  · change keplerScale.ratio ((9 : Fin 12).val : ZMod 12) /
      keplerScale.ratio ((5 : Fin 12).val : ZMod 12) = 5 / 4
    rw [keplerScale_ratio_fin, keplerScale_ratio_fin]; dsimp [keplerPairs]; norm_num
  · change 2 / keplerScale.ratio ((5 : Fin 12).val : ZMod 12) = 3 / 2
    rw [keplerScale_ratio_fin]; dsimp [keplerPairs]; norm_num
  · change keplerScale.ratio ((11 : Fin 12).val : ZMod 12) /
      keplerScale.ratio ((7 : Fin 12).val : ZMod 12) = 5 / 4
    rw [keplerScale_ratio_fin, keplerScale_ratio_fin]; dsimp [keplerPairs]; norm_num
  · change (2 * keplerScale.ratio ((2 : Fin 12).val : ZMod 12)) /
      keplerScale.ratio ((7 : Fin 12).val : ZMod 12) = 3 / 2
    rw [keplerScale_ratio_fin, keplerScale_ratio_fin]; dsimp [keplerPairs]; norm_num
  · intro s hs1 hs11 hs6
    interval_cases s
    · change keplerScale.ratio ((1 : Fin 12).val : ZMod 12) *
        keplerScale.ratio ((11 : Fin 12).val : ZMod 12) = 2
      rw [keplerScale_ratio_fin, keplerScale_ratio_fin]; dsimp [keplerPairs]; norm_num
    · change keplerScale.ratio ((2 : Fin 12).val : ZMod 12) *
        keplerScale.ratio ((10 : Fin 12).val : ZMod 12) = 2
      rw [keplerScale_ratio_fin, keplerScale_ratio_fin]; dsimp [keplerPairs]; norm_num
    · change keplerScale.ratio ((3 : Fin 12).val : ZMod 12) *
        keplerScale.ratio ((9 : Fin 12).val : ZMod 12) = 2
      rw [keplerScale_ratio_fin, keplerScale_ratio_fin]; dsimp [keplerPairs]; norm_num
    · change keplerScale.ratio ((4 : Fin 12).val : ZMod 12) *
        keplerScale.ratio ((8 : Fin 12).val : ZMod 12) = 2
      rw [keplerScale_ratio_fin, keplerScale_ratio_fin]; dsimp [keplerPairs]; norm_num
    · change keplerScale.ratio ((5 : Fin 12).val : ZMod 12) *
        keplerScale.ratio ((7 : Fin 12).val : ZMod 12) = 2
      rw [keplerScale_ratio_fin, keplerScale_ratio_fin]; dsimp [keplerPairs]; norm_num
    · exact absurd rfl hs6
    · change keplerScale.ratio ((7 : Fin 12).val : ZMod 12) *
        keplerScale.ratio ((5 : Fin 12).val : ZMod 12) = 2
      rw [keplerScale_ratio_fin, keplerScale_ratio_fin]; dsimp [keplerPairs]; norm_num
    · change keplerScale.ratio ((8 : Fin 12).val : ZMod 12) *
        keplerScale.ratio ((4 : Fin 12).val : ZMod 12) = 2
      rw [keplerScale_ratio_fin, keplerScale_ratio_fin]; dsimp [keplerPairs]; norm_num
    · change keplerScale.ratio ((9 : Fin 12).val : ZMod 12) *
        keplerScale.ratio ((3 : Fin 12).val : ZMod 12) = 2
      rw [keplerScale_ratio_fin, keplerScale_ratio_fin]; dsimp [keplerPairs]; norm_num
    · change keplerScale.ratio ((10 : Fin 12).val : ZMod 12) *
        keplerScale.ratio ((2 : Fin 12).val : ZMod 12) = 2
      rw [keplerScale_ratio_fin, keplerScale_ratio_fin]; dsimp [keplerPairs]; norm_num
    · change keplerScale.ratio ((11 : Fin 12).val : ZMod 12) *
        keplerScale.ratio ((1 : Fin 12).val : ZMod 12) = 2
      rw [keplerScale_ratio_fin, keplerScale_ratio_fin]; dsimp [keplerPairs]; norm_num
  · change keplerScale.ratio ((6 : Fin 12).val : ZMod 12) =
      keplerScale.ratio ((4 : Fin 12).val : ZMod 12) *
      keplerScale.ratio ((2 : Fin 12).val : ZMod 12)
    rw [keplerScale_ratio_fin, keplerScale_ratio_fin, keplerScale_ratio_fin]
    dsimp [keplerPairs]; norm_num

/-- Any 12-tone just scale satisfying the three characterization conditions of Footnote 2 equals
`keplerScale` (`chords.tex:216–223`). -/
theorem keplerScale_unique {S : JustScale 12} (hS : IsKeplerCharacterized S) :
    S = keplerScale := by
  rcases hS with ⟨h4, h7, h9_5, h2_5, h11_7, h2_7, hsym, h6⟩
  have h5_ne : S.ratio 5 ≠ 0 := (S.ratio_pos 5).ne'
  have h7_ne : S.ratio 7 ≠ 0 := (S.ratio_pos 7).ne'
  have h5 : S.ratio 5 = 4 / 3 := by
    rw [div_eq_iff h5_ne] at h2_5
    linarith
  have h9 : S.ratio 9 = 5 / 3 := by
    rw [div_eq_iff h5_ne, h5] at h9_5
    linarith
  have h11 : S.ratio 11 = 15 / 8 := by
    rw [div_eq_iff h7_ne, h7] at h11_7
    linarith
  have h2 : S.ratio 2 = 9 / 8 := by
    rw [div_eq_iff h7_ne, h7] at h2_7
    linarith
  have h6' : S.ratio 6 = 45 / 32 := by
    rw [h6, h4, h2]
    norm_num
  have h1 : S.ratio 1 = 16 / 15 := by
    have hs1 := hsym 1 (by norm_num) (by norm_num) (by norm_num)
    norm_num at hs1
    rw [h11] at hs1
    linarith
  have h3 : S.ratio 3 = 6 / 5 := by
    have hs3 := hsym 3 (by norm_num) (by norm_num) (by norm_num)
    norm_num at hs3
    rw [h9] at hs3
    linarith
  have h8 : S.ratio 8 = 8 / 5 := by
    have hs8 := hsym 8 (by norm_num) (by norm_num) (by norm_num)
    norm_num at hs8
    rw [h4] at hs8
    linarith
  have h10 : S.ratio 10 = 16 / 9 := by
    have hs10 := hsym 10 (by norm_num) (by norm_num) (by norm_num)
    norm_num at hs10
    rw [h2] at hs10
    linarith
  ext n
  fin_cases n
  · exact S.ratio_zero.trans keplerScale.ratio_zero.symm
  · exact h1.trans (by
      change 16 / 15 = keplerScale.ratio ((1 : Fin 12).val : ZMod 12)
      rw [keplerScale_ratio_fin]; dsimp [keplerPairs])
  · exact h2.trans (by
      change 9 / 8 = keplerScale.ratio ((2 : Fin 12).val : ZMod 12)
      rw [keplerScale_ratio_fin]; dsimp [keplerPairs])
  · exact h3.trans (by
      change 6 / 5 = keplerScale.ratio ((3 : Fin 12).val : ZMod 12)
      rw [keplerScale_ratio_fin]; dsimp [keplerPairs])
  · exact h4.trans (by
      change 5 / 4 = keplerScale.ratio ((4 : Fin 12).val : ZMod 12)
      rw [keplerScale_ratio_fin]; dsimp [keplerPairs])
  · exact h5.trans (by
      change 4 / 3 = keplerScale.ratio ((5 : Fin 12).val : ZMod 12)
      rw [keplerScale_ratio_fin]; dsimp [keplerPairs])
  · exact h6'.trans (by
      change 45 / 32 = keplerScale.ratio ((6 : Fin 12).val : ZMod 12)
      rw [keplerScale_ratio_fin]; dsimp [keplerPairs])
  · exact h7.trans (by
      change 3 / 2 = keplerScale.ratio ((7 : Fin 12).val : ZMod 12)
      rw [keplerScale_ratio_fin]; dsimp [keplerPairs])
  · exact h8.trans (by
      change 8 / 5 = keplerScale.ratio ((8 : Fin 12).val : ZMod 12)
      rw [keplerScale_ratio_fin]; dsimp [keplerPairs])
  · exact h9.trans (by
      change 5 / 3 = keplerScale.ratio ((9 : Fin 12).val : ZMod 12)
      rw [keplerScale_ratio_fin]; dsimp [keplerPairs])
  · exact h10.trans (by
      change 16 / 9 = keplerScale.ratio ((10 : Fin 12).val : ZMod 12)
      rw [keplerScale_ratio_fin]; dsimp [keplerPairs])
  · exact h11.trans (by
      change 15 / 8 = keplerScale.ratio ((11 : Fin 12).val : ZMod 12)
      rw [keplerScale_ratio_fin]; dsimp [keplerPairs])

private lemma one_percent_rpow_bound_nat (a b n : ℕ) (hb : 0 < b)
    (hlo : 99 ^ 12 * 2 ^ n * b ^ 12 ≤ (100 * a) ^ 12)
    (hhi : (100 * a) ^ 12 ≤ 101 ^ 12 * 2 ^ n * b ^ 12) :
    |((a : ℝ) / (b : ℝ)) - (2 : ℝ) ^ ((n : ℝ) / 12)| ≤
      (1 / 100 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 12) := by
  set x : ℝ := (2 : ℝ) ^ ((n : ℝ) / 12)
  have hx_pos : 0 < x := Real.rpow_pos_of_pos (by norm_num) _
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hx_pow : x ^ (12 : ℕ) = (2 : ℝ) ^ n := by
    dsimp [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hexp : ((n : ℝ) / 12) * (12 : ℕ) = (n : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast]
  have hloR : (99 : ℝ) ^ (12 : ℕ) * (2 : ℝ) ^ n * (b : ℝ) ^ (12 : ℕ) ≤
      (100 * (a : ℝ)) ^ (12 : ℕ) := by
    exact_mod_cast hlo
  have hhiR : (100 * (a : ℝ)) ^ (12 : ℕ) ≤
      (101 : ℝ) ^ (12 : ℕ) * (2 : ℝ) ^ n * (b : ℝ) ^ (12 : ℕ) := by
    exact_mod_cast hhi
  rw [← hx_pow] at hloR hhiR
  have hlo12 : ((99 : ℝ) * x * (b : ℝ)) ^ (12 : ℕ) ≤ (100 * (a : ℝ)) ^ (12 : ℕ) := by
    calc ((99 : ℝ) * x * (b : ℝ)) ^ (12 : ℕ)
        = (99 : ℝ) ^ (12 : ℕ) * x ^ (12 : ℕ) * (b : ℝ) ^ (12 : ℕ) := by ring
      _ ≤ (100 * (a : ℝ)) ^ (12 : ℕ) := hloR
  have hhi12 : (100 * (a : ℝ)) ^ (12 : ℕ) ≤ ((101 : ℝ) * x * (b : ℝ)) ^ (12 : ℕ) := by
    calc (100 * (a : ℝ)) ^ (12 : ℕ)
        ≤ (101 : ℝ) ^ (12 : ℕ) * x ^ (12 : ℕ) * (b : ℝ) ^ (12 : ℕ) := hhiR
      _ = ((101 : ℝ) * x * (b : ℝ)) ^ (12 : ℕ) := by ring
  have hle_left : (99 : ℝ) * x * (b : ℝ) ≤ 100 * (a : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hpow_lt : (100 * (a : ℝ)) ^ (12 : ℕ) < ((99 : ℝ) * x * (b : ℝ)) ^ (12 : ℕ) :=
      pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
    linarith
  have hle_right : 100 * (a : ℝ) ≤ (101 : ℝ) * x * (b : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hpow_lt : ((101 : ℝ) * x * (b : ℝ)) ^ (12 : ℕ) < (100 * (a : ℝ)) ^ (12 : ℕ) :=
      pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
    linarith
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hb_pos]
    linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hb_pos]
    linarith

/-- Every frequency ratio in Scale C (`continuedFractionScale`) approximates `2 ^ (n / 12)`
within `1%` relative error (`chords.tex:507`). -/
theorem continuedFractionScale_within_one_percent (n : Fin 12) :
    |(continuedFractionScale.ratio (n.val : ZMod 12) : ℝ) - (2 : ℝ) ^ ((n.val : ℝ) / 12)| ≤
      (1 / 100 : ℝ) * (2 : ℝ) ^ ((n.val : ℝ) / 12) := by
  rw [continuedFractionScale_ratio_fin]
  push_cast
  fin_cases n <;>
    exact one_percent_rpow_bound_nat _ _ _ (by decide) (by decide) (by decide)

/-- Symmetric interval harmonicity formula for `keplerScale`. -/
@[simp]
theorem symmIntervalHarmonicity_keplerScale (n : ZMod 12) :
    symmIntervalHarmonicity keplerScale n =
      min ((keplerPairs ⟨n.val, ZMod.val_lt n⟩).1 * (keplerPairs ⟨n.val, ZMod.val_lt n⟩).2)
        ((keplerPairs ⟨(-n).val, ZMod.val_lt (-n)⟩).1 *
          (keplerPairs ⟨(-n).val, ZMod.val_lt (-n)⟩).2) :=
  symmIntervalHarmonicity_scaleOfCoprimePairs keplerPairs rfl _
    (by intro i; fin_cases i <;> decide) n

/-- Symmetric interval harmonicity formula for `carlosSuperJustScale`. -/
@[simp]
theorem symmIntervalHarmonicity_carlosSuperJustScale (n : ZMod 12) :
    symmIntervalHarmonicity carlosSuperJustScale n =
      min ((carlosPairs ⟨n.val, ZMod.val_lt n⟩).1 * (carlosPairs ⟨n.val, ZMod.val_lt n⟩).2)
        ((carlosPairs ⟨(-n).val, ZMod.val_lt (-n)⟩).1 *
          (carlosPairs ⟨(-n).val, ZMod.val_lt (-n)⟩).2) :=
  symmIntervalHarmonicity_scaleOfCoprimePairs carlosPairs rfl _
    (by intro i; fin_cases i <;> decide) n

/-- Symmetric interval harmonicity formula for `continuedFractionScale`. -/
@[simp]
theorem symmIntervalHarmonicity_continuedFractionScale (n : ZMod 12) :
    symmIntervalHarmonicity continuedFractionScale n =
      min ((continuedFractionPairs ⟨n.val, ZMod.val_lt n⟩).1 *
            (continuedFractionPairs ⟨n.val, ZMod.val_lt n⟩).2)
        ((continuedFractionPairs ⟨(-n).val, ZMod.val_lt (-n)⟩).1 *
          (continuedFractionPairs ⟨(-n).val, ZMod.val_lt (-n)⟩).2) :=
  symmIntervalHarmonicity_scaleOfCoprimePairs continuedFractionPairs rfl _
    (by intro i; fin_cases i <;> decide) n

/-- Symmetric interval harmonicity formula for `stolzenburgScale`. -/
@[simp]
theorem symmIntervalHarmonicity_stolzenburgScale (n : ZMod 12) :
    symmIntervalHarmonicity stolzenburgScale n =
      min ((stolzenburgPairs ⟨n.val, ZMod.val_lt n⟩).1 *
            (stolzenburgPairs ⟨n.val, ZMod.val_lt n⟩).2)
        ((stolzenburgPairs ⟨(-n).val, ZMod.val_lt (-n)⟩).1 *
          (stolzenburgPairs ⟨(-n).val, ZMod.val_lt (-n)⟩).2) :=
  symmIntervalHarmonicity_scaleOfCoprimePairs stolzenburgPairs rfl _
    (by intro i; fin_cases i <;> decide) n

/-- Symmetric interval harmonicity formula for `pythagoreanScale`. -/
@[simp]
theorem symmIntervalHarmonicity_pythagoreanScale (n : ZMod 12) :
    symmIntervalHarmonicity pythagoreanScale n =
      min ((pythagoreanPairs ⟨n.val, ZMod.val_lt n⟩).1 *
            (pythagoreanPairs ⟨n.val, ZMod.val_lt n⟩).2)
        ((pythagoreanPairs ⟨(-n).val, ZMod.val_lt (-n)⟩).1 *
          (pythagoreanPairs ⟨(-n).val, ZMod.val_lt (-n)⟩).2) :=
  symmIntervalHarmonicity_scaleOfCoprimePairs pythagoreanPairs rfl _
    (by intro i; fin_cases i <;> decide) n

/-- Scales C and D yield identical symmetric interval harmonicities on every interval in
`\mathbb{Z}_{12}` (`chords.tex:510`, Footnote 7). -/
theorem symmIntervalHarmonicity_continuedFraction_eq_stolzenburg (n : ZMod 12) :
    symmIntervalHarmonicity continuedFractionScale n =
      symmIntervalHarmonicity stolzenburgScale n := by
  rw [symmIntervalHarmonicity_continuedFractionScale, symmIntervalHarmonicity_stolzenburgScale]
  fin_cases n <;> decide

/-- Scales C and D yield identical symmetric harmonicities for every pitch-class chord
(`chords.tex:510`, Footnote 7). -/
theorem chordSymmetricHarmonicity_continuedFraction_eq_stolzenburg (C : Finset (ZMod 12)) :
    chordSymmetricHarmonicity continuedFractionScale C =
      chordSymmetricHarmonicity stolzenburgScale C := by
  simp only [chordSymmetricHarmonicity_def]
  refine Finset.prod_congr rfl fun z _ ↦ ?_
  induction z using Sym2.ind with
  | _ x y =>
    simp only [symmPairHarmonicity_mk, symmIntervalHarmonicity_continuedFraction_eq_stolzenburg]

/-- Exact values of `(h_1, …, h_{11})` for Scale A (Kepler's scale) (`chords.tex:419–426`,
Table 2, and `chords.tex:549–550`, Table 5). -/
theorem keplerScale_interval_harmonicities :
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11].map
      (fun n : ℕ ↦ symmIntervalHarmonicity keplerScale (n : ZMod 12)) =
    [120, 72, 15, 20, 6, 1440, 6, 20, 15, 72, 120] := by
  simp only [List.map, symmIntervalHarmonicity_keplerScale]
  decide

/-- Exact values of `(h_1, …, h_{11})` for Scale B (Wendy Carlos's super just scale)
(`chords.tex:552–553`, Table 5). -/
theorem carlosSuperJustScale_interval_harmonicities :
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11].map
      (fun n : ℕ ↦ symmIntervalHarmonicity carlosSuperJustScale (n : ZMod 12)) =
    [120, 28, 15, 20, 6, 88, 6, 20, 15, 28, 120] := by
  simp only [List.map, symmIntervalHarmonicity_carlosSuperJustScale]
  decide

/-- Exact values of `(h_1, …, h_{11})` for Scale C (continued fraction scale)
(`chords.tex:555–556`, Table 5). -/
theorem continuedFractionScale_interval_harmonicities :
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11].map
      (fun n : ℕ ↦ symmIntervalHarmonicity continuedFractionScale (n : ZMod 12)) =
    [120, 72, 15, 20, 6, 204, 6, 20, 15, 72, 120] := by
  simp only [List.map, symmIntervalHarmonicity_continuedFractionScale]
  decide

/-- Exact values of `(h_1, …, h_{11})` for Scale D (Stolzenburg's rational tuning)
(`chords.tex:558–559`, Table 5). -/
theorem stolzenburgScale_interval_harmonicities :
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11].map
      (fun n : ℕ ↦ symmIntervalHarmonicity stolzenburgScale (n : ZMod 12)) =
    [120, 72, 15, 20, 6, 204, 6, 20, 15, 72, 120] := by
  simp only [List.map, symmIntervalHarmonicity_stolzenburgScale]
  decide

/-- Exact values of `(h_1, …, h_{11})` for Scale E (Pythagorean scale)
(`chords.tex:561–562`, Table 5). -/
theorem pythagoreanScale_interval_harmonicities :
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11].map
      (fun n : ℕ ↦ symmIntervalHarmonicity pythagoreanScale (n : ZMod 12)) =
    [31104, 72, 432, 5184, 6, 373248, 6, 5184, 432, 72, 31104] := by
  simp only [List.map, symmIntervalHarmonicity_pythagoreanScale]
  decide

end

end Papers.arxiv_2505_13411
