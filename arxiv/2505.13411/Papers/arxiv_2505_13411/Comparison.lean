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
public import Papers.arxiv_2505_13411.Scales

/-!
# Comparison with Brefeld and Stolzenburg (`arXiv:2505.13411v2`)

Formalizes the comparison between symmetric harmonicity, Brefeld's consonance value, and
Stolzenburg's harmonicity (relative periodicity) from Sections 2 and 6 of Matthias Beck and
Emily Clader, *"Musical Chords by the Numbers"* (`arXiv:2505.13411v2`).

## Main declarations

- `brefeldIntervalConsonance`, `brefeldTriadModifiedConsonance`, `brefeldTriadConsonance`,
  `brefeldVoicedTriadModifiedConsonance`: Brefeld's interval consonance `\sqrt{a b}`, modified
  triad consonance, and triad consonance `\sqrt[3]{\sqrt{a_1 b_1}\sqrt{a_2 b_2}\sqrt{a_3 b_3}}`,
  together with C-major evaluations and non-invariance under F-major inversions.
- `stolzenburgTriadHarmonicity`, `stolzenburgVoicedTriadHarmonicity`: Stolzenburg's relative
  periodicity `\mathrm{lcm}(b_1, b_2, b_3)`, together with translation non-invariance on C-major
  vs. E♭-major `(3, 7, 10)` (and the paper's `1728` evaluation on E♭-minor `(3, 6, 10)`) and
  inversion non-invariance on F-major.
- `avgStolzenburgHarmonicity`, `ratCompetitionRank`: average Stolzenburg harmonicity over each
  triad equivalence class, exact Table 7 rankings across Scales A–E, and the dominance of the
  augmented triad `(4, 8)` over the major/minor triad `(3, 7)` under class averaging.
- `stolzenburgBaseNormHarmonicity`: base-normalized Stolzenburg harmonicity used in Table 8
  (formula and representative evaluations).

## Source correspondence

- `chords.tex:256–274`: Brefeld's interval consonance value, triad consonance value, and
  modified consonance value.
- `chords.tex:275–297`, Figure `inversions.png`: Stolzenburg's relative periodicity and
  non-invariance of both Brefeld's and Stolzenburg's models under F-major inversions and
  transpositions.
- `chords.tex:610–653`, Table 7: translation sensitivity of Stolzenburg's harmonicity on C-major
  vs. E♭-major, class-averaged Stolzenburg rankings across Scales A–E, and the `(4, 8)` vs.
  `(3, 7)` phenomenon.
- `chords.tex:661, 686, 694`, Table 8: base-normalized Stolzenburg harmonicity (formula and
  sample evaluations; the full `avg harm` ranking row depends on an unlisted external voicing
  subset from Johnson-Laird et al., Experiment 1).

## Formalization Notes

- `chords.tex:612–613` writes "the translated major triad E♭-G♭-B♭" and computes `1728`, which
  corresponds to E♭-minor `(3, 6, 10)` (`eFlatMinorTriad`) rather than the pure `+3` translate
  E♭-major `(3, 7, 10)` (`eFlatMajorTriad`, harmonicity `108`).
- `chords.tex:634, 642` (Table 7, Rows A and E) contain adjacent rank transpositions; see
  `README.md ## Formalization Notes`.
-/

namespace Papers.arxiv_2505_13411

public section

/-! ### Brefeld's Consonance Value and Modified Consonance Value -/

/-- Brefeld's interval consonance value `\sqrt{a \cdot b}` for a rational frequency ratio
`q = a / b` in lowest terms (`chords.tex:256–258`). -/
noncomputable def brefeldIntervalConsonance (q : ℚ) : ℝ :=
  Real.sqrt (reducedProd q)

theorem brefeldIntervalConsonance_def (q : ℚ) :
    brefeldIntervalConsonance q = Real.sqrt (reducedProd q) := by
  dsimp [brefeldIntervalConsonance]

theorem brefeldIntervalConsonance_nonneg (q : ℚ) :
    0 ≤ brefeldIntervalConsonance q := by
  rw [brefeldIntervalConsonance_def]
  exact Real.sqrt_nonneg _

theorem brefeldIntervalConsonance_pos {q : ℚ} (hq : 0 < q) :
    0 < brefeldIntervalConsonance q := by
  rw [brefeldIntervalConsonance_def]
  exact Real.sqrt_pos.mpr (Nat.cast_pos.mpr (reducedProd_pos hq))

@[simp]
theorem brefeldIntervalConsonance_one : brefeldIntervalConsonance 1 = 1 := by
  simp [brefeldIntervalConsonance_def]

theorem brefeldIntervalConsonance_inv {q : ℚ} (hq : 0 < q) :
    brefeldIntervalConsonance q⁻¹ = brefeldIntervalConsonance q := by
  rw [brefeldIntervalConsonance_def, brefeldIntervalConsonance_def, reducedProd_inv hq]

theorem brefeldIntervalConsonance_of_coprime {a b : ℕ} (hb : b ≠ 0) (hcop : Nat.Coprime a b) :
    brefeldIntervalConsonance ((a : ℚ) / (b : ℚ)) = Real.sqrt ((a * b : ℕ) : ℝ) := by
  rw [brefeldIntervalConsonance_def, reducedProd_of_coprime hb hcop]

/-- A perfect fifth (`3 / 2`) in Kepler's just scale has Brefeld consonance value `\sqrt{6}`
(`chords.tex:258`). -/
theorem keplerScale_fifth_brefeldConsonance :
    brefeldIntervalConsonance (3 / 2) = Real.sqrt 6 := by
  have h : ((3 : ℚ) / (2 : ℚ)) = (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) := by norm_num
  rw [h, brefeldIntervalConsonance_of_coprime (by decide) (by decide)]
  norm_num

/-- Ascending frequency ratio from pitch class `x₀` to pitch class `x₁` within a single octave
above `x₀`, folding `x₁` up by an octave (`* 2`) when `x₁ < x₀`. -/
def ascendingRatio (S : JustScale 12) (x₀ x₁ : Fin 12) : ℚ :=
  if x₀ ≤ x₁ then
    S.ratio (x₁.val : ZMod 12) / S.ratio (x₀.val : ZMod 12)
  else
    2 * S.ratio (x₁.val : ZMod 12) / S.ratio (x₀.val : ZMod 12)

theorem ascendingRatio_def (S : JustScale 12) (x₀ x₁ : Fin 12) :
    ascendingRatio S x₀ x₁ =
      if x₀ ≤ x₁ then
        S.ratio (x₁.val : ZMod 12) / S.ratio (x₀.val : ZMod 12)
      else
        2 * S.ratio (x₁.val : ZMod 12) / S.ratio (x₀.val : ZMod 12) := by rfl

theorem ascendingRatio_of_le (S : JustScale 12) {x₀ x₁ : Fin 12} (h : x₀ ≤ x₁) :
    ascendingRatio S x₀ x₁ = S.ratio (x₁.val : ZMod 12) / S.ratio (x₀.val : ZMod 12) := by
  rw [ascendingRatio_def S]
  exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn

theorem ascendingRatio_of_gt (S : JustScale 12) {x₀ x₁ : Fin 12} (h : x₁ < x₀) :
    ascendingRatio S x₀ x₁ =
      2 * S.ratio (x₁.val : ZMod 12) / S.ratio (x₀.val : ZMod 12) := by
  rw [ascendingRatio_def S]
  exact ite_eq_right (not_le.mpr h)

theorem ascendingRatio_pos (S : JustScale 12) (x₀ x₁ : Fin 12) :
    0 < ascendingRatio S x₀ x₁ := by
  rw [ascendingRatio_def]
  split_ifs
  · exact div_pos (S.ratio_pos _) (S.ratio_pos _)
  · exact div_pos (mul_pos (by norm_num) (S.ratio_pos _)) (S.ratio_pos _)

/-- Brefeld's modified consonance value of a triad `t ∈ T`, equal to the product of numerators
and denominators of all three pairwise ascending intervals (`chords.tex:272–273`). -/
def brefeldTriadModifiedConsonance (S : JustScale 12) (t : Triad) : ℕ :=
  reducedProd (S.ratio (t.1.2.1.val : ZMod 12) / S.ratio (t.1.1.val : ZMod 12)) *
    reducedProd (S.ratio (t.1.2.2.val : ZMod 12) / S.ratio (t.1.2.1.val : ZMod 12)) *
    reducedProd (S.ratio (t.1.2.2.val : ZMod 12) / S.ratio (t.1.1.val : ZMod 12))

theorem brefeldTriadModifiedConsonance_def (S : JustScale 12) (t : Triad) :
    brefeldTriadModifiedConsonance S t =
      reducedProd (S.ratio (t.1.2.1.val : ZMod 12) / S.ratio (t.1.1.val : ZMod 12)) *
        reducedProd (S.ratio (t.1.2.2.val : ZMod 12) / S.ratio (t.1.2.1.val : ZMod 12)) *
        reducedProd (S.ratio (t.1.2.2.val : ZMod 12) / S.ratio (t.1.1.val : ZMod 12)) := by rfl

/-- Brefeld's consonance value of a triad `t ∈ T`, equal to the geometric mean of the consonance
values of its three pairwise intervals (`chords.tex:266–270`). -/
noncomputable def brefeldTriadConsonance (S : JustScale 12) (t : Triad) : ℝ :=
  (brefeldTriadModifiedConsonance S t : ℝ) ^ ((1 : ℝ) / 6)

theorem brefeldTriadConsonance_def (S : JustScale 12) (t : Triad) :
    brefeldTriadConsonance S t = (brefeldTriadModifiedConsonance S t : ℝ) ^ ((1 : ℝ) / 6) := by rfl

/-- Brefeld's triad consonance equals the cube root of the product of the three pairwise
interval consonance values (`chords.tex:267–270`). -/
theorem brefeldTriadConsonance_eq_geomMean (S : JustScale 12) (t : Triad) :
    brefeldTriadConsonance S t =
      (brefeldIntervalConsonance
          (S.ratio (t.1.2.1.val : ZMod 12) / S.ratio (t.1.1.val : ZMod 12)) *
        brefeldIntervalConsonance
          (S.ratio (t.1.2.2.val : ZMod 12) / S.ratio (t.1.2.1.val : ZMod 12)) *
        brefeldIntervalConsonance
          (S.ratio (t.1.2.2.val : ZMod 12) / S.ratio (t.1.1.val : ZMod 12))) ^ ((1 : ℝ) / 3) := by
  rw [brefeldTriadConsonance_def, brefeldTriadModifiedConsonance_def,
    brefeldIntervalConsonance_def, brefeldIntervalConsonance_def, brefeldIntervalConsonance_def]
  push_cast
  set a : ℝ :=
    (reducedProd (S.ratio (t.1.2.1.val : ZMod 12) / S.ratio (t.1.1.val : ZMod 12)) : ℝ)
  set b : ℝ :=
    (reducedProd (S.ratio (t.1.2.2.val : ZMod 12) / S.ratio (t.1.2.1.val : ZMod 12)) : ℝ)
  set c : ℝ :=
    (reducedProd (S.ratio (t.1.2.2.val : ZMod 12) / S.ratio (t.1.1.val : ZMod 12)) : ℝ)
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hc : 0 ≤ c := Nat.cast_nonneg _
  have habc : 0 ≤ a * b * c := mul_nonneg (mul_nonneg ha hb) hc
  have hsqrt : Real.sqrt a * Real.sqrt b * Real.sqrt c = Real.sqrt (a * b * c) := by
    rw [← Real.sqrt_mul ha, ← Real.sqrt_mul (mul_nonneg ha hb)]
  rw [hsqrt, Real.sqrt_eq_rpow, ← Real.rpow_mul habc]
  norm_num

private def keplerRatiosList : Fin 12 → ℚ :=
  ![1, 16 / 15, 9 / 8, 6 / 5, 5 / 4, 4 / 3, 45 / 32, 3 / 2, 8 / 5, 5 / 3, 16 / 9, 15 / 8]

private lemma keplerScale_ratio_fin (i : Fin 12) :
    keplerScale.ratio (i.val : ZMod 12) = keplerRatiosList i := by
  rw [keplerScale_ratio, keplerPairs_def]
  simp only [ZMod.val_natCast_of_lt i.isLt]
  fin_cases i
  · dsimp [keplerRatiosList]; norm_num
  all_goals dsimp [keplerRatiosList]

/-- The C-major triad C-E-G `(0, 4, 7) ∈ T`. -/
def cMajorRootTriad : Triad :=
  ⟨(0, 4, 7), by decide, by decide⟩

/-- In Kepler's just scale, the C-major triad has Brefeld modified consonance `20 * 30 * 6 = 3600`
(`chords.tex:269–273`). -/
theorem keplerScale_cMajor_brefeldModifiedConsonance :
    brefeldTriadModifiedConsonance keplerScale cMajorRootTriad = 3600 := by
  rw [brefeldTriadModifiedConsonance_def]
  dsimp [cMajorRootTriad]
  simp only [Nat.cast_zero, keplerScale.ratio_zero]
  change reducedProd (keplerScale.ratio ((4 : Fin 12).val : ZMod 12) / 1) *
      reducedProd (keplerScale.ratio ((7 : Fin 12).val : ZMod 12) /
        keplerScale.ratio ((4 : Fin 12).val : ZMod 12)) *
      reducedProd (keplerScale.ratio ((7 : Fin 12).val : ZMod 12) / 1) = 3600
  rw [keplerScale_ratio_fin, keplerScale_ratio_fin]
  dsimp [keplerRatiosList]
  have h1 : reducedProd ((5 / 4 : ℚ) / 1) = 20 := by
    rw [show ((5 / 4 : ℚ) / 1) = ((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ) by norm_num,
      reducedProd_of_coprime (by decide) (by decide)]
  have h2 : reducedProd ((3 / 2 : ℚ) / (5 / 4)) = 30 := by
    rw [show ((3 / 2 : ℚ) / (5 / 4)) = ((6 : ℕ) : ℚ) / ((5 : ℕ) : ℚ) by norm_num,
      reducedProd_of_coprime (by decide) (by decide)]
  have h3 : reducedProd ((3 / 2 : ℚ) / 1) = 6 := by
    rw [show ((3 / 2 : ℚ) / 1) = ((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ) by norm_num,
      reducedProd_of_coprime (by decide) (by decide)]
  rw [h1, h2, h3]

/-- In Kepler's just scale, the C-major triad has Brefeld consonance value `3600 ^ (1 / 6) ≈ 3.91`
(`chords.tex:269`). -/
theorem keplerScale_cMajor_brefeldConsonance :
    brefeldTriadConsonance keplerScale cMajorRootTriad = (3600 : ℝ) ^ ((1 : ℝ) / 6) := by
  rw [brefeldTriadConsonance_def, keplerScale_cMajor_brefeldModifiedConsonance]
  norm_num

/-- Bounds `3 < 3600 ^ (1 / 6) < 4` for Brefeld's consonance value of C-major in Kepler's scale
(`chords.tex:269`). -/
theorem keplerScale_cMajor_brefeldConsonance_bounds :
    (3 : ℝ) < brefeldTriadConsonance keplerScale cMajorRootTriad ∧
      brefeldTriadConsonance keplerScale cMajorRootTriad < 4 := by
  rw [keplerScale_cMajor_brefeldConsonance]
  have hpos : (0 : ℝ) ≤ (3600 : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_nonneg (by norm_num) _
  have hpow : ((3600 : ℝ) ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) = 3600 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  constructor
  · by_contra hle
    push Not at hle
    have h1 : ((3600 : ℝ) ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) ≤ (3 : ℝ) ^ (6 : ℕ) :=
      pow_le_pow_left₀ hpos hle 6
    rw [hpow] at h1
    norm_num at h1
  · by_contra hle
    push Not at hle
    have h1 : (4 : ℝ) ^ (6 : ℕ) ≤ ((3600 : ℝ) ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) hle 6
    rw [hpow] at h1
    norm_num at h1

/-- Brefeld's modified consonance value for an ascending triad voicing `(x₀, x₁, x₂)` (where
notes below `x₀` are folded up by an octave, as in Figure `inversions.png`). -/
def brefeldVoicedTriadModifiedConsonance (S : JustScale 12)
    (v : Fin 12 × Fin 12 × Fin 12) : ℕ :=
  reducedProd (ascendingRatio S v.1 v.2.1) *
    reducedProd (ascendingRatio S v.2.1 v.2.2) *
    reducedProd (ascendingRatio S v.1 v.2.2)

theorem brefeldVoicedTriadModifiedConsonance_def (S : JustScale 12)
    (v : Fin 12 × Fin 12 × Fin 12) :
    brefeldVoicedTriadModifiedConsonance S v =
      reducedProd (ascendingRatio S v.1 v.2.1) *
        reducedProd (ascendingRatio S v.2.1 v.2.2) *
        reducedProd (ascendingRatio S v.1 v.2.2) := by rfl

theorem brefeldVoicedTriadModifiedConsonance_triad (S : JustScale 12) (t : Triad) :
    brefeldVoicedTriadModifiedConsonance S t.1 = brefeldTriadModifiedConsonance S t := by
  rw [brefeldVoicedTriadModifiedConsonance_def, brefeldTriadModifiedConsonance_def,
    ascendingRatio_of_le S t.2.1.le, ascendingRatio_of_le S t.2.2.le,
    ascendingRatio_of_le S (t.2.1.trans t.2.2).le]

/-- F-major root position F-A-C `(5, 9, 0)` in Kepler's scale has Brefeld modified consonance
`20 * 30 * 6 = 3600` (`chords.tex:289–294`, Figure `inversions.png`). -/
theorem keplerScale_fMajor_root_brefeldModified :
    brefeldVoicedTriadModifiedConsonance keplerScale (5, 9, 0) = 3600 := by
  rw [brefeldVoicedTriadModifiedConsonance_def,
    ascendingRatio_of_le _ (by decide), ascendingRatio_of_gt _ (by decide),
    ascendingRatio_of_gt _ (by decide),
    keplerScale_ratio_fin, keplerScale_ratio_fin, keplerScale_ratio_fin]
  dsimp [keplerRatiosList]
  have h1 : reducedProd ((5 / 3 : ℚ) / (4 / 3)) = 20 := by
    rw [show ((5 / 3 : ℚ) / (4 / 3)) = ((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ) by norm_num,
      reducedProd_of_coprime (by decide) (by decide)]
  have h2 : reducedProd (2 * (1 : ℚ) / (5 / 3)) = 30 := by
    rw [show (2 * (1 : ℚ) / (5 / 3)) = ((6 : ℕ) : ℚ) / ((5 : ℕ) : ℚ) by norm_num,
      reducedProd_of_coprime (by decide) (by decide)]
  have h3 : reducedProd (2 * (1 : ℚ) / (4 / 3)) = 6 := by
    rw [show (2 * (1 : ℚ) / (4 / 3)) = ((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ) by norm_num,
      reducedProd_of_coprime (by decide) (by decide)]
  rw [h1, h2, h3]

/-- F-major first inversion A-C-F `(9, 0, 5)` in Kepler's scale has Brefeld modified consonance
`30 * 12 * 40 = 14400` (`chords.tex:289–294`, Figure `inversions.png`). -/
theorem keplerScale_fMajor_firstInv_brefeldModified :
    brefeldVoicedTriadModifiedConsonance keplerScale (9, 0, 5) = 14400 := by
  rw [brefeldVoicedTriadModifiedConsonance_def,
    ascendingRatio_of_gt _ (by decide), ascendingRatio_of_le _ (by decide),
    ascendingRatio_of_gt _ (by decide),
    keplerScale_ratio_fin, keplerScale_ratio_fin, keplerScale_ratio_fin]
  dsimp [keplerRatiosList]
  have h1 : reducedProd (2 * (1 : ℚ) / (5 / 3)) = 30 := by
    rw [show (2 * (1 : ℚ) / (5 / 3)) = ((6 : ℕ) : ℚ) / ((5 : ℕ) : ℚ) by norm_num,
      reducedProd_of_coprime (by decide) (by decide)]
  have h2 : reducedProd ((4 / 3 : ℚ) / 1) = 12 := by
    rw [show ((4 / 3 : ℚ) / 1) = ((4 : ℕ) : ℚ) / ((3 : ℕ) : ℚ) by norm_num,
      reducedProd_of_coprime (by decide) (by decide)]
  have h3 : reducedProd (2 * (4 / 3 : ℚ) / (5 / 3)) = 40 := by
    rw [show (2 * (4 / 3 : ℚ) / (5 / 3)) = ((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ) by norm_num,
      reducedProd_of_coprime (by decide) (by decide)]
  rw [h1, h2, h3]

/-- F-major second inversion C-F-A `(0, 5, 9)` in Kepler's scale has Brefeld modified consonance
`12 * 20 * 15 = 3600` (`chords.tex:289–294`, Figure `inversions.png`). -/
theorem keplerScale_fMajor_secondInv_brefeldModified :
    brefeldVoicedTriadModifiedConsonance keplerScale (0, 5, 9) = 3600 := by
  rw [brefeldVoicedTriadModifiedConsonance_def,
    ascendingRatio_of_le _ (by decide), ascendingRatio_of_le _ (by decide),
    ascendingRatio_of_le _ (by decide),
    keplerScale_ratio_fin, keplerScale_ratio_fin, keplerScale_ratio_fin]
  dsimp [keplerRatiosList]
  have h1 : reducedProd ((4 / 3 : ℚ) / 1) = 12 := by
    rw [show ((4 / 3 : ℚ) / 1) = ((4 : ℕ) : ℚ) / ((3 : ℕ) : ℚ) by norm_num,
      reducedProd_of_coprime (by decide) (by decide)]
  have h2 : reducedProd ((5 / 3 : ℚ) / (4 / 3)) = 20 := by
    rw [show ((5 / 3 : ℚ) / (4 / 3)) = ((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ) by norm_num,
      reducedProd_of_coprime (by decide) (by decide)]
  have h3 : reducedProd ((5 / 3 : ℚ) / 1) = 15 := by
    rw [show ((5 / 3 : ℚ) / 1) = ((5 : ℕ) : ℚ) / ((3 : ℕ) : ℚ) by norm_num,
      reducedProd_of_coprime (by decide) (by decide)]
  rw [h1, h2, h3]

/-- Brefeld's consonance measure is not invariant under inversions of F-major
(`chords.tex:289–294`). -/
theorem brefeld_not_inversion_invariant :
    brefeldVoicedTriadModifiedConsonance keplerScale (5, 9, 0) ≠
      brefeldVoicedTriadModifiedConsonance keplerScale (9, 0, 5) := by
  rw [keplerScale_fMajor_root_brefeldModified, keplerScale_fMajor_firstInv_brefeldModified]
  decide

/-! ### Stolzenburg's Harmonicity / Relative Periodicity -/

/-- Stolzenburg's harmonicity (relative periodicity) `\mathrm{lcm}(b_1, b_2, b_3)` of a triad
`t = (x_0, x_1, x_2) ∈ T`, where `b_1 = 1` and `b_2, b_3` are the reduced denominators of the
frequency ratios of `x_1, x_2` relative to the lowest tone `x_0` (`chords.tex:275–284`). -/
def stolzenburgTriadHarmonicity (S : JustScale 12) (t : Triad) : ℕ :=
  Nat.lcm
    (S.ratio (t.1.2.1.val : ZMod 12) / S.ratio (t.1.1.val : ZMod 12)).den
    (S.ratio (t.1.2.2.val : ZMod 12) / S.ratio (t.1.1.val : ZMod 12)).den

theorem stolzenburgTriadHarmonicity_def (S : JustScale 12) (t : Triad) :
    stolzenburgTriadHarmonicity S t =
      Nat.lcm
        (S.ratio (t.1.2.1.val : ZMod 12) / S.ratio (t.1.1.val : ZMod 12)).den
        (S.ratio (t.1.2.2.val : ZMod 12) / S.ratio (t.1.1.val : ZMod 12)).den := by rfl

theorem stolzenburgTriadHarmonicity_pos (S : JustScale 12) (t : Triad) :
    0 < stolzenburgTriadHarmonicity S t := by
  rw [stolzenburgTriadHarmonicity_def S]
  exact Nat.lcm_pos (Rat.den_pos _) (Rat.den_pos _)

/-- Stolzenburg's harmonicity for an ascending triad voicing `(x₀, x₁, x₂)` (where notes below
`x₀` are folded up by an octave, as in Figure `inversions.png`). -/
def stolzenburgVoicedTriadHarmonicity (S : JustScale 12)
    (v : Fin 12 × Fin 12 × Fin 12) : ℕ :=
  Nat.lcm
    (ascendingRatio S v.1 v.2.1).den
    (ascendingRatio S v.1 v.2.2).den

theorem stolzenburgVoicedTriadHarmonicity_def (S : JustScale 12)
    (v : Fin 12 × Fin 12 × Fin 12) :
    stolzenburgVoicedTriadHarmonicity S v =
      Nat.lcm
        (ascendingRatio S v.1 v.2.1).den
        (ascendingRatio S v.1 v.2.2).den := by rfl

theorem stolzenburgVoicedTriadHarmonicity_triad (S : JustScale 12) (t : Triad) :
    stolzenburgVoicedTriadHarmonicity S t.1 = stolzenburgTriadHarmonicity S t := by
  rw [stolzenburgVoicedTriadHarmonicity_def, stolzenburgTriadHarmonicity_def,
    ascendingRatio_of_le S t.2.1.le, ascendingRatio_of_le S (t.2.1.trans t.2.2).le]

private lemma den_nat_div_nat {a₁ b₁ a₀ b₀ : ℕ} (ha₁ : 0 < a₁) (hb₁ : 0 < b₁)
    (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) :
    (((a₁ : ℚ) / (b₁ : ℚ)) / ((a₀ : ℚ) / (b₀ : ℚ))).den =
      (b₁ * a₀) / Nat.gcd (a₁ * b₀) (b₁ * a₀) := by
  set q : ℚ := ((a₁ : ℚ) / (b₁ : ℚ)) / ((a₀ : ℚ) / (b₀ : ℚ))
  have hb₁' : (b₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb₁.ne'
  have ha₀' : (a₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha₀.ne'
  have hb₀' : (b₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb₀.ne'
  have hq_pos : 0 < q := div_pos (div_pos (Nat.cast_pos.mpr ha₁) (Nat.cast_pos.mpr hb₁))
    (div_pos (Nat.cast_pos.mpr ha₀) (Nat.cast_pos.mpr hb₀))
  have hq_eq : q * ((b₁ * a₀ : ℕ) : ℚ) = ((a₁ * b₀ : ℕ) : ℚ) := by
    dsimp [q]
    push_cast
    field_simp
  have hq_num_den : (q.num : ℚ) * ((b₁ * a₀ : ℕ) : ℚ) =
      ((a₁ * b₀ : ℕ) : ℚ) * (q.den : ℚ) := by
    calc (q.num : ℚ) * ((b₁ * a₀ : ℕ) : ℚ)
        = (q * (q.den : ℚ)) * ((b₁ * a₀ : ℕ) : ℚ) := by rw [Rat.mul_den_eq_num]
      _ = (q * ((b₁ * a₀ : ℕ) : ℚ)) * (q.den : ℚ) := by ring
      _ = ((a₁ * b₀ : ℕ) : ℚ) * (q.den : ℚ) := by rw [hq_eq]
  have hz : q.num * ((b₁ * a₀ : ℕ) : ℤ) = ((a₁ * b₀ : ℕ) : ℤ) * (q.den : ℤ) := by
    exact_mod_cast hq_num_den
  have hnat : q.num.natAbs * (b₁ * a₀) = (a₁ * b₀) * q.den := by
    have habs := congrArg Int.natAbs hz
    simpa [Int.natAbs_mul] using habs
  have hgcd : Nat.gcd (a₁ * b₀) (b₁ * a₀) * q.den = b₁ * a₀ := by
    calc Nat.gcd (a₁ * b₀) (b₁ * a₀) * q.den
        = Nat.gcd ((a₁ * b₀) * q.den) ((b₁ * a₀) * q.den) := (Nat.gcd_mul_right _ _ _).symm
      _ = Nat.gcd (q.num.natAbs * (b₁ * a₀)) ((b₁ * a₀) * q.den) := by rw [hnat]
      _ = Nat.gcd ((b₁ * a₀) * q.num.natAbs) ((b₁ * a₀) * q.den) := by
          rw [Nat.mul_comm q.num.natAbs]
      _ = (b₁ * a₀) * Nat.gcd q.num.natAbs q.den := Nat.gcd_mul_left _ _ _
      _ = b₁ * a₀ := by rw [q.reduced, Nat.mul_one]
  have hg_pos : 0 < Nat.gcd (a₁ * b₀) (b₁ * a₀) :=
    Nat.gcd_pos_of_pos_left _ (Nat.mul_pos ha₁ hb₀)
  exact (Nat.div_eq_of_eq_mul_right hg_pos hgcd.symm).symm

private lemma rat_den_of_coprime {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
    ((a : ℚ) / (b : ℚ)).den = b := by
  have h := den_nat_div_nat ha hb Nat.zero_lt_one Nat.zero_lt_one
  simpa [hcop.gcd_eq_one] using h

/-- The true E♭-major triad E♭-G-B♭ `(3, 7, 10) ∈ T`, which is the `+3` translate of the C-major
triad `(0, 4, 7)` (`chords.tex:612–613` slips `G♭` for `G`). -/
def eFlatMajorTriad : Triad :=
  ⟨(3, 7, 10), by decide, by decide⟩

/-- The E♭-minor triad E♭-G♭-B♭ `(3, 6, 10) ∈ T` evaluated in `chords.tex:612–613`. -/
def eFlatMinorTriad : Triad :=
  ⟨(3, 6, 10), by decide, by decide⟩

/-- `eFlatMajorTriad` `(3, 7, 10)` is the pure `+3` translate of `cMajorRootTriad` `(0, 4, 7)` in
`\mathbb{Z}_{12}`. -/
theorem eFlatMajorTriad_is_translate_cMajor :
    (eFlatMajorTriad.1.1.val : ZMod 12) = (cMajorRootTriad.1.1.val : ZMod 12) + 3 ∧
      (eFlatMajorTriad.1.2.1.val : ZMod 12) = (cMajorRootTriad.1.2.1.val : ZMod 12) + 3 ∧
      (eFlatMajorTriad.1.2.2.val : ZMod 12) = (cMajorRootTriad.1.2.2.val : ZMod 12) + 3 := by
  decide

/-- In Kepler's just scale, the C-major triad C-E-G `(0, 4, 7)` has relative frequencies
`1/1, 5/4, 3/2`, so its Stolzenburg harmonicity equals `\mathrm{lcm}(1, 4, 2) = 4`
(`chords.tex:282–283, 610–611`). -/
theorem keplerScale_cMajor_stolzenburgHarmonicity :
    stolzenburgTriadHarmonicity keplerScale cMajorRootTriad = 4 := by
  rw [stolzenburgTriadHarmonicity_def]
  dsimp [cMajorRootTriad]
  simp only [Nat.cast_zero, keplerScale.ratio_zero]
  change Nat.lcm (keplerScale.ratio ((4 : Fin 12).val : ZMod 12) / 1).den
      (keplerScale.ratio ((7 : Fin 12).val : ZMod 12) / 1).den = 4
  rw [keplerScale_ratio_fin, keplerScale_ratio_fin]
  dsimp [keplerRatiosList]
  have hd1 : ((5 / 4 : ℚ) / 1).den = 4 := by
    rw [show ((5 / 4 : ℚ) / 1) = ((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ) by norm_num,
      rat_den_of_coprime (by decide) (by decide) (by decide)]
  have hd2 : ((3 / 2 : ℚ) / 1).den = 2 := by
    rw [show ((3 / 2 : ℚ) / 1) = ((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ) by norm_num,
      rat_den_of_coprime (by decide) (by decide) (by decide)]
  rw [hd1, hd2]
  decide

/-- In Kepler's just scale, the translated major triad E♭-G-B♭ `(3, 7, 10)` has relative
frequencies `1/1, 5/4, 40/27`, so its Stolzenburg harmonicity equals
`\mathrm{lcm}(1, 4, 27) = 108` (`chords.tex:612–613`, corrected from `E♭-G♭-B♭`). -/
theorem keplerScale_eFlatMajor_stolzenburgHarmonicity :
    stolzenburgTriadHarmonicity keplerScale eFlatMajorTriad = 108 := by
  rw [stolzenburgTriadHarmonicity_def]
  dsimp [eFlatMajorTriad]
  change Nat.lcm
      (keplerScale.ratio ((7 : Fin 12).val : ZMod 12) /
        keplerScale.ratio ((3 : Fin 12).val : ZMod 12)).den
      (keplerScale.ratio ((10 : Fin 12).val : ZMod 12) /
        keplerScale.ratio ((3 : Fin 12).val : ZMod 12)).den = 108
  rw [keplerScale_ratio_fin, keplerScale_ratio_fin, keplerScale_ratio_fin]
  dsimp [keplerRatiosList]
  have hd1 : ((3 / 2 : ℚ) / (6 / 5)).den = 4 := by
    rw [show ((3 / 2 : ℚ) / (6 / 5)) = ((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ) by norm_num,
      rat_den_of_coprime (by decide) (by decide) (by decide)]
  have hd2 : ((16 / 9 : ℚ) / (6 / 5)).den = 27 := by
    rw [show ((16 / 9 : ℚ) / (6 / 5)) = ((40 : ℕ) : ℚ) / ((27 : ℕ) : ℚ) by norm_num,
      rat_den_of_coprime (by decide) (by decide) (by decide)]
  rw [hd1, hd2]
  decide

/-- In Kepler's just scale, the E♭-minor triad E♭-G♭-B♭ `(3, 6, 10)` evaluated in
`chords.tex:612–613` has relative frequencies `1/1, 75/64, 40/27`, giving Stolzenburg harmonicity
`\mathrm{lcm}(1, 64, 27) = 1728`. -/
theorem keplerScale_eFlatMinor_stolzenburgHarmonicity :
    stolzenburgTriadHarmonicity keplerScale eFlatMinorTriad = 1728 := by
  rw [stolzenburgTriadHarmonicity_def]
  dsimp [eFlatMinorTriad]
  change Nat.lcm
      (keplerScale.ratio ((6 : Fin 12).val : ZMod 12) /
        keplerScale.ratio ((3 : Fin 12).val : ZMod 12)).den
      (keplerScale.ratio ((10 : Fin 12).val : ZMod 12) /
        keplerScale.ratio ((3 : Fin 12).val : ZMod 12)).den = 1728
  rw [keplerScale_ratio_fin, keplerScale_ratio_fin, keplerScale_ratio_fin]
  dsimp [keplerRatiosList]
  have hd1 : ((45 / 32 : ℚ) / (6 / 5)).den = 64 := by
    rw [show ((45 / 32 : ℚ) / (6 / 5)) = ((75 : ℕ) : ℚ) / ((64 : ℕ) : ℚ) by norm_num,
      rat_den_of_coprime (by decide) (by decide) (by decide)]
  have hd2 : ((16 / 9 : ℚ) / (6 / 5)).den = 27 := by
    rw [show ((16 / 9 : ℚ) / (6 / 5)) = ((40 : ℕ) : ℚ) / ((27 : ℕ) : ℚ) by norm_num,
      rat_den_of_coprime (by decide) (by decide) (by decide)]
  rw [hd1, hd2]
  decide

/-- Stolzenburg's harmonicity is not invariant under pure translation (`4 ≠ 108` between C-major
`(0, 4, 7)` and its `+3` translate E♭-major `(3, 7, 10)`) (`chords.tex:296–297, 610–613`). -/
theorem stolzenburg_not_translation_invariant :
    stolzenburgTriadHarmonicity keplerScale cMajorRootTriad ≠
      stolzenburgTriadHarmonicity keplerScale eFlatMajorTriad := by
  rw [keplerScale_cMajor_stolzenburgHarmonicity, keplerScale_eFlatMajor_stolzenburgHarmonicity]
  decide

/-- F-major root position F-A-C `(5, 9, 0)` in Kepler's scale has Stolzenburg harmonicity
`\mathrm{lcm}(1, 4, 2) = 4` (`chords.tex:289–294`, Figure `inversions.png`). -/
theorem keplerScale_fMajor_root_stolzenburg :
    stolzenburgVoicedTriadHarmonicity keplerScale (5, 9, 0) = 4 := by
  rw [stolzenburgVoicedTriadHarmonicity_def,
    ascendingRatio_of_le _ (by decide), ascendingRatio_of_gt _ (by decide),
    keplerScale_ratio_fin, keplerScale_ratio_fin, keplerScale_ratio_fin]
  dsimp [keplerRatiosList]
  have hd1 : ((5 / 3 : ℚ) / (4 / 3)).den = 4 := by
    rw [show ((5 / 3 : ℚ) / (4 / 3)) = ((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ) by norm_num,
      rat_den_of_coprime (by decide) (by decide) (by decide)]
  have hd2 : (2 * (1 : ℚ) / (4 / 3)).den = 2 := by
    rw [show (2 * (1 : ℚ) / (4 / 3)) = ((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ) by norm_num,
      rat_den_of_coprime (by decide) (by decide) (by decide)]
  rw [hd1, hd2]
  decide

/-- F-major first inversion A-C-F `(9, 0, 5)` in Kepler's scale has Stolzenburg harmonicity
`\mathrm{lcm}(1, 5, 5) = 5` (`chords.tex:289–294`, Figure `inversions.png`). -/
theorem keplerScale_fMajor_firstInv_stolzenburg :
    stolzenburgVoicedTriadHarmonicity keplerScale (9, 0, 5) = 5 := by
  rw [stolzenburgVoicedTriadHarmonicity_def,
    ascendingRatio_of_gt _ (by decide), ascendingRatio_of_gt _ (by decide),
    keplerScale_ratio_fin, keplerScale_ratio_fin, keplerScale_ratio_fin]
  dsimp [keplerRatiosList]
  have hd1 : (2 * (1 : ℚ) / (5 / 3)).den = 5 := by
    rw [show (2 * (1 : ℚ) / (5 / 3)) = ((6 : ℕ) : ℚ) / ((5 : ℕ) : ℚ) by norm_num,
      rat_den_of_coprime (by decide) (by decide) (by decide)]
  have hd2 : (2 * (4 / 3 : ℚ) / (5 / 3)).den = 5 := by
    rw [show (2 * (4 / 3 : ℚ) / (5 / 3)) = ((8 : ℕ) : ℚ) / ((5 : ℕ) : ℚ) by norm_num,
      rat_den_of_coprime (by decide) (by decide) (by decide)]
  rw [hd1, hd2]
  decide

/-- F-major second inversion C-F-A `(0, 5, 9)` in Kepler's scale has Stolzenburg harmonicity
`\mathrm{lcm}(1, 3, 3) = 3` (`chords.tex:289–294`, Figure `inversions.png`). -/
theorem keplerScale_fMajor_secondInv_stolzenburg :
    stolzenburgVoicedTriadHarmonicity keplerScale (0, 5, 9) = 3 := by
  rw [stolzenburgVoicedTriadHarmonicity_def,
    ascendingRatio_of_le _ (by decide), ascendingRatio_of_le _ (by decide),
    keplerScale_ratio_fin, keplerScale_ratio_fin, keplerScale_ratio_fin]
  dsimp [keplerRatiosList]
  have hd1 : ((4 / 3 : ℚ) / 1).den = 3 := by
    rw [show ((4 / 3 : ℚ) / 1) = ((4 : ℕ) : ℚ) / ((3 : ℕ) : ℚ) by norm_num,
      rat_den_of_coprime (by decide) (by decide) (by decide)]
  have hd2 : ((5 / 3 : ℚ) / 1).den = 3 := by
    rw [show ((5 / 3 : ℚ) / 1) = ((5 : ℕ) : ℚ) / ((3 : ℕ) : ℚ) by norm_num,
      rat_den_of_coprime (by decide) (by decide) (by decide)]
  rw [hd1, hd2]
  decide

/-- Stolzenburg's harmonicity takes three distinct values (`4`, `5`, `3`) on the three inversions
of F-major (`chords.tex:289–294`, Figure `inversions.png`). -/
theorem stolzenburg_not_inversion_invariant :
    stolzenburgVoicedTriadHarmonicity keplerScale (5, 9, 0) ≠
      stolzenburgVoicedTriadHarmonicity keplerScale (9, 0, 5) ∧
    stolzenburgVoicedTriadHarmonicity keplerScale (9, 0, 5) ≠
      stolzenburgVoicedTriadHarmonicity keplerScale (0, 5, 9) ∧
    stolzenburgVoicedTriadHarmonicity keplerScale (5, 9, 0) ≠
      stolzenburgVoicedTriadHarmonicity keplerScale (0, 5, 9) := by
  rw [keplerScale_fMajor_root_stolzenburg, keplerScale_fMajor_firstInv_stolzenburg,
    keplerScale_fMajor_secondInv_stolzenburg]
  decide

/-! ### Table 7: Class-Averaged Stolzenburg Harmonicities Across Scales A–E -/

/-- Set of consecutive step intervals `{x_1 - x_0, x_2 - x_1, x_0 - x_2} ⊆ \mathbb{Z}_{12}` of
an ordered triad `t = (x_0, x_1, x_2) ∈ T` (`chords.tex:366–367`). -/
def triadStepSetOfTriad (t : Triad) : Finset (ZMod 12) :=
  {(t.1.2.1.val : ZMod 12) - (t.1.1.val : ZMod 12),
   (t.1.2.2.val : ZMod 12) - (t.1.2.1.val : ZMod 12),
   (t.1.1.val : ZMod 12) - (t.1.2.2.val : ZMod 12)}

/-- Set of consecutive step intervals `{a, b - a, -b} ⊆ \mathbb{Z}_{12}` of a normalized triad
`(a, b) ∈ T_0` (`chords.tex:366–367`). -/
def triadStepSetOfNorm (p : NormalizedTriad) : Finset (ZMod 12) :=
  {(p.1.1.val : ZMod 12),
   (p.1.2.val : ZMod 12) - (p.1.1.val : ZMod 12),
   -(p.1.2.val : ZMod 12)}

/-- The equivalence class in `T` corresponding to a normalized triad `p ∈ T_0`, consisting of all
triads `t ∈ T` having the same consecutive step-interval set (`chords.tex:366–372, 614–615`). -/
def triadEquivClass (p : NormalizedTriad) : Finset Triad :=
  Finset.univ.filter (fun t : Triad ↦ triadStepSetOfTriad t = triadStepSetOfNorm p)

/-- Average of Stolzenburg's harmonicity across all representatives `t ∈ T` of the equivalence
class of `p ∈ T_0` (`chords.tex:614–615`). -/
def avgStolzenburgHarmonicity (S : JustScale 12) (p : NormalizedTriad) : ℚ :=
  (∑ t ∈ triadEquivClass p, (stolzenburgTriadHarmonicity S t : ℚ)) /
    ((triadEquivClass p).card : ℚ)

/-- The 12 canonical triad equivalence-class representatives in Table 7 column order
(`chords.tex:621–632`):
`(1,2), (1,3), (1,4), (1,5), (1,6), (2,4), (2,5), (2,6), (2,7), (3,6), (3,7), (4,8)`. -/
def comparisonTriadReps : List NormalizedTriad :=
  [ ⟨(1, 2), by decide, by decide⟩,
    ⟨(1, 3), by decide, by decide⟩,
    ⟨(1, 4), by decide, by decide⟩,
    ⟨(1, 5), by decide, by decide⟩,
    ⟨(1, 6), by decide, by decide⟩,
    ⟨(2, 4), by decide, by decide⟩,
    ⟨(2, 5), by decide, by decide⟩,
    ⟨(2, 6), by decide, by decide⟩,
    ⟨(2, 7), by decide, by decide⟩,
    ⟨(3, 6), by decide, by decide⟩,
    ⟨(3, 7), by decide, by decide⟩,
    ⟨(4, 8), by decide, by decide⟩ ]

/-- Standard competition rank `1 + |{s ∈ scores | s < x}|` on rational scores (`chords.tex:615`). -/
def ratCompetitionRank (scores : List ℚ) (x : ℚ) : ℕ :=
  1 + (scores.filter (· < x)).length

/-- List of standard competition ranks for a list of rational scores. -/
def ratCompetitionRankList (scores : List ℚ) : List ℕ :=
  scores.map (ratCompetitionRank scores)

private def natPairHarmonicity (pairs : Fin 12 → ℕ × ℕ) (t : Triad) : ℕ :=
  let p₀ := pairs t.1.1
  let p₁ := pairs t.1.2.1
  let p₂ := pairs t.1.2.2
  Nat.lcm
    ((p₁.2 * p₀.1) / Nat.gcd (p₁.1 * p₀.2) (p₁.2 * p₀.1))
    ((p₂.2 * p₀.1) / Nat.gcd (p₂.1 * p₀.2) (p₂.2 * p₀.1))

private lemma stolzenburgTriadHarmonicity_eq_natPairHarmonicity
    {S : JustScale 12} {pairs : Fin 12 → ℕ × ℕ}
    (hratio : ∀ i : Fin 12,
      S.ratio (i.val : ZMod 12) = ((pairs i).1 : ℚ) / ((pairs i).2 : ℚ))
    (hpos : ∀ i : Fin 12, 0 < (pairs i).1 ∧ 0 < (pairs i).2)
    (t : Triad) :
    stolzenburgTriadHarmonicity S t = natPairHarmonicity pairs t := by
  rw [stolzenburgTriadHarmonicity_def, hratio, hratio, hratio]
  dsimp [natPairHarmonicity]
  rw [den_nat_div_nat (hpos t.1.2.1).1 (hpos t.1.2.1).2 (hpos t.1.1).1 (hpos t.1.1).2,
    den_nat_div_nat (hpos t.1.2.2).1 (hpos t.1.2.2).2 (hpos t.1.1).1 (hpos t.1.1).2]

private def natFracCompetitionRank (scores : List (ℕ × ℕ)) (x : ℕ × ℕ) : ℕ :=
  1 + (scores.filter (fun s ↦ s.1 * x.2 < x.1 * s.2)).length

private lemma length_filter_map_div_lt (x : ℕ × ℕ) (hx : 0 < x.2) (l : List (ℕ × ℕ))
    (hl : ∀ s ∈ l, 0 < s.2) :
    ((l.map (fun s ↦ (s.1 : ℚ) / (s.2 : ℚ))).filter (· < (x.1 : ℚ) / (x.2 : ℚ))).length =
      (l.filter (fun s ↦ s.1 * x.2 < x.1 * s.2)).length := by
  have hx' : (0 : ℚ) < (x.2 : ℚ) := Nat.cast_pos.mpr hx
  induction l with
  | nil => rfl
  | cons s tl ih =>
    have hs' : (0 : ℚ) < (s.2 : ℚ) := Nat.cast_pos.mpr (hl s List.mem_cons_self)
    have htl : ∀ y ∈ tl, 0 < y.2 := fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, List.filter_cons]
    have hiff : ((s.1 : ℚ) / (s.2 : ℚ) < (x.1 : ℚ) / (x.2 : ℚ)) ↔ (s.1 * x.2 < x.1 * s.2) := by
      rw [div_lt_div_iff₀ hs' hx']
      exact_mod_cast Iff.rfl
    by_cases hlt : s.1 * x.2 < x.1 * s.2
    · have hlt' : (s.1 : ℚ) / (s.2 : ℚ) < (x.1 : ℚ) / (x.2 : ℚ) := hiff.mpr hlt
      simp only [hlt, hlt', decide_true, ite_true, List.length_cons, ih htl]
    · have hlt' : ¬ ((s.1 : ℚ) / (s.2 : ℚ) < (x.1 : ℚ) / (x.2 : ℚ)) := mt hiff.mp hlt
      simp only [hlt, hlt', decide_false, Bool.false_eq_true, ite_false, ih htl]

private lemma ratCompetitionRankList_div_eq_natFrac (l : List (ℕ × ℕ))
    (hpos : ∀ s ∈ l, 0 < s.2) :
    ratCompetitionRankList (l.map (fun s ↦ (s.1 : ℚ) / (s.2 : ℚ))) =
      l.map (natFracCompetitionRank l) := by
  dsimp only [ratCompetitionRankList]
  rw [List.map_map]
  refine List.map_congr_left fun x hx ↦ ?_
  dsimp only [Function.comp_apply]
  rw [ratCompetitionRank, natFracCompetitionRank, length_filter_map_div_lt x (hpos x hx) l hpos]

private def natPairScore (pairs : Fin 12 → ℕ × ℕ) (p : NormalizedTriad) : ℕ × ℕ :=
  (∑ t ∈ triadEquivClass p, natPairHarmonicity pairs t, (triadEquivClass p).card)

private lemma avgStolzenburg_ranks_of_pairs
    {S : JustScale 12} {pairs : Fin 12 → ℕ × ℕ} {expected : List ℕ}
    (hratio : ∀ i : Fin 12,
      S.ratio (i.val : ZMod 12) = ((pairs i).1 : ℚ) / ((pairs i).2 : ℚ))
    (hpos : ∀ i : Fin 12, 0 < (pairs i).1 ∧ 0 < (pairs i).2)
    (hcard : ∀ s ∈ comparisonTriadReps.map (natPairScore pairs), 0 < s.2)
    (hcomp : (comparisonTriadReps.map (natPairScore pairs)).map
      (natFracCompetitionRank (comparisonTriadReps.map (natPairScore pairs))) = expected) :
    ratCompetitionRankList (comparisonTriadReps.map (avgStolzenburgHarmonicity S)) =
      expected := by
  have hmap : comparisonTriadReps.map (avgStolzenburgHarmonicity S) =
      (comparisonTriadReps.map (natPairScore pairs)).map
        (fun s ↦ (s.1 : ℚ) / (s.2 : ℚ)) := by
    rw [List.map_map]
    refine List.map_congr_left fun p _ ↦ ?_
    dsimp [avgStolzenburgHarmonicity, natPairScore, Function.comp_apply]
    congr 1
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [stolzenburgTriadHarmonicity_eq_natPairHarmonicity hratio hpos t]
  rw [hmap, ratCompetitionRankList_div_eq_natFrac _ hcard, hcomp]

private def localKeplerPairs : Fin 12 → ℕ × ℕ :=
  ![(1, 1), (16, 15), (9, 8), (6, 5), (5, 4), (4, 3),
    (45, 32), (3, 2), (8, 5), (5, 3), (16, 9), (15, 8)]

private def localCarlosPairs : Fin 12 → ℕ × ℕ :=
  ![(1, 1), (17, 16), (9, 8), (6, 5), (5, 4), (4, 3),
    (11, 8), (3, 2), (13, 8), (5, 3), (7, 4), (15, 8)]

private def localContinuedFractionPairs : Fin 12 → ℕ × ℕ :=
  ![(1, 1), (17, 16), (9, 8), (6, 5), (5, 4), (4, 3),
    (17, 12), (3, 2), (8, 5), (5, 3), (16, 9), (15, 8)]

private def localStolzenburgPairs : Fin 12 → ℕ × ℕ :=
  ![(1, 1), (16, 15), (9, 8), (6, 5), (5, 4), (4, 3),
    (17, 12), (3, 2), (8, 5), (5, 3), (16, 9), (15, 8)]

private def localPythagoreanPairs : Fin 12 → ℕ × ℕ :=
  ![(1, 1), (256, 243), (9, 8), (32, 27), (81, 64), (4, 3),
    (729, 512), (3, 2), (128, 81), (27, 16), (16, 9), (243, 128)]

/-- Each equivalence class in `T` has cardinality `24`, `12`, or `4` (summing to `220 = |T|`),
matching the `6`, `3`, and `1` representatives in `T_0` (`chords.tex:368–372`). -/
theorem comparisonTriadReps_class_cards :
    comparisonTriadReps.map (fun p ↦ (triadEquivClass p).card) =
      [12, 24, 24, 24, 24, 12, 24, 24, 12, 12, 24, 4] := by
  decide

/-- **Table 7, Row A**: Average Stolzenburg harmonicity rankings across the 12 triad equivalence
classes in Kepler's just scale (`chords.tex:634`, with the exact order `6, 7` for `(1, 6)` and
`(2, 6)`). -/
theorem keplerScale_avgStolzenburg_ranks :
    ratCompetitionRankList (comparisonTriadReps.map (avgStolzenburgHarmonicity keplerScale)) =
      [5, 10, 4, 8, 6, 12, 1, 7, 3, 9, 11, 2] := by
  refine avgStolzenburg_ranks_of_pairs (pairs := localKeplerPairs) ?_
    (by intro i; fin_cases i <;> decide) (by decide) (by decide)
  intro i
  rw [keplerScale_ratio_fin]
  fin_cases i <;> dsimp [keplerRatiosList, localKeplerPairs]; norm_num

/-- Counterexample to the `(7, 6)` ranking order printed in Table 7 Row A (`chords.tex:634`):
in Kepler's scale, `(1, 6)` has average Stolzenburg harmonicity `331 / 3` whereas `(2, 6)` has
`443 / 4`, so `(1, 6)` ranks `6` ahead of `(2, 6)` at rank `7`. -/
theorem avgStolzenburg_kepler_class16_lt_class26 :
    avgStolzenburgHarmonicity keplerScale ⟨(1, 6), by decide, by decide⟩ = 331 / 3 ∧
      avgStolzenburgHarmonicity keplerScale ⟨(2, 6), by decide, by decide⟩ = 443 / 4 ∧
      avgStolzenburgHarmonicity keplerScale ⟨(1, 6), by decide, by decide⟩ <
        avgStolzenburgHarmonicity keplerScale ⟨(2, 6), by decide, by decide⟩ := by
  have h1 : avgStolzenburgHarmonicity keplerScale ⟨(1, 6), by decide, by decide⟩ = 331 / 3 := by
    dsimp [avgStolzenburgHarmonicity]
    have hsum :
        (∑ t ∈ triadEquivClass ⟨(1, 6), by decide, by decide⟩,
          (stolzenburgTriadHarmonicity keplerScale t : ℚ)) =
        ((∑ t ∈ triadEquivClass ⟨(1, 6), by decide, by decide⟩,
          natPairHarmonicity localKeplerPairs t : ℕ) : ℚ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [stolzenburgTriadHarmonicity_eq_natPairHarmonicity (pairs := localKeplerPairs)
        (fun i ↦ by
          rw [keplerScale_ratio_fin]
          fin_cases i <;> dsimp [keplerRatiosList, localKeplerPairs]; norm_num)
        (by intro i; fin_cases i <;> decide) t]
    have hnum :
        (∑ t ∈ triadEquivClass ⟨(1, 6), by decide, by decide⟩,
          natPairHarmonicity localKeplerPairs t) = 2648 := by
      decide
    have hden : (triadEquivClass ⟨(1, 6), by decide, by decide⟩).card = 24 := by
      decide
    rw [hsum, hnum, hden]
    norm_num
  have h2 : avgStolzenburgHarmonicity keplerScale ⟨(2, 6), by decide, by decide⟩ = 443 / 4 := by
    dsimp [avgStolzenburgHarmonicity]
    have hsum :
        (∑ t ∈ triadEquivClass ⟨(2, 6), by decide, by decide⟩,
          (stolzenburgTriadHarmonicity keplerScale t : ℚ)) =
        ((∑ t ∈ triadEquivClass ⟨(2, 6), by decide, by decide⟩,
          natPairHarmonicity localKeplerPairs t : ℕ) : ℚ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [stolzenburgTriadHarmonicity_eq_natPairHarmonicity (pairs := localKeplerPairs)
        (fun i ↦ by
          rw [keplerScale_ratio_fin]
          fin_cases i <;> dsimp [keplerRatiosList, localKeplerPairs]; norm_num)
        (by intro i; fin_cases i <;> decide) t]
    have hnum :
        (∑ t ∈ triadEquivClass ⟨(2, 6), by decide, by decide⟩,
          natPairHarmonicity localKeplerPairs t) = 2658 := by
      decide
    have hden : (triadEquivClass ⟨(2, 6), by decide, by decide⟩).card = 24 := by
      decide
    rw [hsum, hnum, hden]
    norm_num
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  norm_num

/-- **Table 7, Row B**: Average Stolzenburg harmonicity rankings across the 12 triad equivalence
classes in Wendy Carlos's super just scale (`chords.tex:636`). -/
theorem carlosSuperJustScale_avgStolzenburg_ranks :
    ratCompetitionRankList
        (comparisonTriadReps.map (avgStolzenburgHarmonicity carlosSuperJustScale)) =
      [9, 10, 3, 5, 8, 12, 6, 11, 4, 7, 2, 1] := by
  refine avgStolzenburg_ranks_of_pairs (pairs := localCarlosPairs) ?_
    (by intro i; fin_cases i <;> decide) (by decide) (by decide)
  intro i
  rw [carlosSuperJustScale_ratio, carlosPairs_def]
  simp only [ZMod.val_natCast_of_lt i.isLt]
  fin_cases i <;> dsimp [localCarlosPairs]

/-- **Table 7, Row C**: Average Stolzenburg harmonicity rankings across the 12 triad equivalence
classes in the continued fraction scale (`chords.tex:638`). -/
theorem continuedFractionScale_avgStolzenburg_ranks :
    ratCompetitionRankList
        (comparisonTriadReps.map (avgStolzenburgHarmonicity continuedFractionScale)) =
      [3, 11, 4, 8, 5, 9, 12, 10, 2, 7, 6, 1] := by
  refine avgStolzenburg_ranks_of_pairs (pairs := localContinuedFractionPairs) ?_
    (by intro i; fin_cases i <;> decide) (by decide) (by decide)
  intro i
  rw [continuedFractionScale_ratio, continuedFractionPairs_def]
  simp only [ZMod.val_natCast_of_lt i.isLt]
  fin_cases i <;> dsimp [localContinuedFractionPairs]

/-- **Table 7, Row D**: Average Stolzenburg harmonicity rankings across the 12 triad equivalence
classes in Stolzenburg's rational tuning (`chords.tex:640`). -/
theorem stolzenburgScale_avgStolzenburg_ranks :
    ratCompetitionRankList
        (comparisonTriadReps.map (avgStolzenburgHarmonicity stolzenburgScale)) =
      [9, 12, 6, 8, 5, 7, 3, 11, 1, 10, 4, 2] := by
  refine avgStolzenburg_ranks_of_pairs (pairs := localStolzenburgPairs) ?_
    (by intro i; fin_cases i <;> decide) (by decide) (by decide)
  intro i
  rw [stolzenburgScale_ratio, stolzenburgPairs_def]
  simp only [ZMod.val_natCast_of_lt i.isLt]
  fin_cases i <;> dsimp [localStolzenburgPairs]

/-- **Table 7, Row E**: Average Stolzenburg harmonicity rankings across the 12 triad equivalence
classes in the Pythagorean scale (`chords.tex:642`, with the exact order `7, 6` for `(1, 3)` and
`(1, 6)`). -/
theorem pythagoreanScale_avgStolzenburg_ranks :
    ratCompetitionRankList
        (comparisonTriadReps.map (avgStolzenburgHarmonicity pythagoreanScale)) =
      [5, 7, 2, 8, 6, 10, 11, 4, 12, 3, 9, 1] := by
  refine avgStolzenburg_ranks_of_pairs (pairs := localPythagoreanPairs) ?_
    (by intro i; fin_cases i <;> decide) (by decide) (by decide)
  intro i
  rw [pythagoreanScale_ratio, pythagoreanPairs_def]
  simp only [ZMod.val_natCast_of_lt i.isLt]
  fin_cases i <;> dsimp [localPythagoreanPairs]

/-- Counterexample to the `(6, 7)` ranking order printed in Table 7 Row E (`chords.tex:642`):
in the Pythagorean scale, `(1, 6)` has average Stolzenburg harmonicity `140029 / 12` whereas
`(1, 3)` has `281123 / 24`, so `(1, 6)` ranks `6` ahead of `(1, 3)` at rank `7`. -/
theorem avgStolzenburg_pythagorean_class16_lt_class13 :
    avgStolzenburgHarmonicity pythagoreanScale ⟨(1, 6), by decide, by decide⟩ = 140029 / 12 ∧
      avgStolzenburgHarmonicity pythagoreanScale ⟨(1, 3), by decide, by decide⟩ = 281123 / 24 ∧
      avgStolzenburgHarmonicity pythagoreanScale ⟨(1, 6), by decide, by decide⟩ <
        avgStolzenburgHarmonicity pythagoreanScale ⟨(1, 3), by decide, by decide⟩ := by
  have h1 :
      avgStolzenburgHarmonicity pythagoreanScale ⟨(1, 6), by decide, by decide⟩ =
        140029 / 12 := by
    dsimp [avgStolzenburgHarmonicity]
    have hsum :
        (∑ t ∈ triadEquivClass ⟨(1, 6), by decide, by decide⟩,
          (stolzenburgTriadHarmonicity pythagoreanScale t : ℚ)) =
        ((∑ t ∈ triadEquivClass ⟨(1, 6), by decide, by decide⟩,
          natPairHarmonicity localPythagoreanPairs t : ℕ) : ℚ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [stolzenburgTriadHarmonicity_eq_natPairHarmonicity (pairs := localPythagoreanPairs)
        (fun i ↦ by
          rw [pythagoreanScale_ratio, pythagoreanPairs_def]
          simp only [ZMod.val_natCast_of_lt i.isLt]
          fin_cases i <;> dsimp [localPythagoreanPairs])
        (by intro i; fin_cases i <;> decide) t]
    have hnum :
        (∑ t ∈ triadEquivClass ⟨(1, 6), by decide, by decide⟩,
          natPairHarmonicity localPythagoreanPairs t) = 280058 := by
      decide
    have hden : (triadEquivClass ⟨(1, 6), by decide, by decide⟩).card = 24 := by
      decide
    rw [hsum, hnum, hden]
    norm_num
  have h2 :
      avgStolzenburgHarmonicity pythagoreanScale ⟨(1, 3), by decide, by decide⟩ =
        281123 / 24 := by
    dsimp [avgStolzenburgHarmonicity]
    have hsum :
        (∑ t ∈ triadEquivClass ⟨(1, 3), by decide, by decide⟩,
          (stolzenburgTriadHarmonicity pythagoreanScale t : ℚ)) =
        ((∑ t ∈ triadEquivClass ⟨(1, 3), by decide, by decide⟩,
          natPairHarmonicity localPythagoreanPairs t : ℕ) : ℚ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [stolzenburgTriadHarmonicity_eq_natPairHarmonicity (pairs := localPythagoreanPairs)
        (fun i ↦ by
          rw [pythagoreanScale_ratio, pythagoreanPairs_def]
          simp only [ZMod.val_natCast_of_lt i.isLt]
          fin_cases i <;> dsimp [localPythagoreanPairs])
        (by intro i; fin_cases i <;> decide) t]
    have hnum :
        (∑ t ∈ triadEquivClass ⟨(1, 3), by decide, by decide⟩,
          natPairHarmonicity localPythagoreanPairs t) = 281123 := by
      decide
    have hden : (triadEquivClass ⟨(1, 3), by decide, by decide⟩).card = 24 := by
      decide
    rw [hsum, hnum, hden]
    norm_num
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  norm_num

/-- The normalized augmented triad `(4, 8) ∈ T_0`. -/
def augTriadNorm : NormalizedTriad :=
  ⟨(4, 8), by decide, by decide⟩

/-- The normalized major/minor equivalence class representative `(3, 7) ∈ T_0`. -/
def majMinTriadNorm : NormalizedTriad :=
  ⟨(3, 7), by decide, by decide⟩

/-- Key structural observation on Table 7 (`chords.tex:650`): in every one of the five scales A–E,
the augmented triad `(4, 8)` achieves a strictly better (lower) average-Stolzenburg rank than the
major/minor triad `(3, 7)` (`2 < 11`, `1 < 2`, `1 < 6`, `2 < 4`, `1 < 9`). -/
theorem avgStolzenburg_aug_beats_majMin_all_scales :
    ∀ S ∈ [keplerScale, carlosSuperJustScale, continuedFractionScale,
           stolzenburgScale, pythagoreanScale],
      let scores := comparisonTriadReps.map (avgStolzenburgHarmonicity S)
      ratCompetitionRank scores (avgStolzenburgHarmonicity S augTriadNorm) <
        ratCompetitionRank scores (avgStolzenburgHarmonicity S majMinTriadNorm) := by
  intro S hS
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl | rfl | rfl | rfl
  · have h := congrArg (fun l ↦ l[11]! < l[10]!) keplerScale_avgStolzenburg_ranks
    simpa [ratCompetitionRankList, comparisonTriadReps, augTriadNorm, majMinTriadNorm] using h
  · have h := congrArg (fun l ↦ l[11]! < l[10]!) carlosSuperJustScale_avgStolzenburg_ranks
    simpa [ratCompetitionRankList, comparisonTriadReps, augTriadNorm, majMinTriadNorm] using h
  · have h := congrArg (fun l ↦ l[11]! < l[10]!) continuedFractionScale_avgStolzenburg_ranks
    simpa [ratCompetitionRankList, comparisonTriadReps, augTriadNorm, majMinTriadNorm] using h
  · have h := congrArg (fun l ↦ l[11]! < l[10]!) stolzenburgScale_avgStolzenburg_ranks
    simpa [ratCompetitionRankList, comparisonTriadReps, augTriadNorm, majMinTriadNorm] using h
  · have h := congrArg (fun l ↦ l[11]! < l[10]!) pythagoreanScale_avgStolzenburg_ranks
    simpa [ratCompetitionRankList, comparisonTriadReps, augTriadNorm, majMinTriadNorm] using h

/-! ### Base-Normalized Stolzenburg Harmonicity (Table 8) -/

/-- Base-normalized Stolzenburg harmonicity of a normalized triad `(a, b) ∈ T_0`, computed in a
scale whose base note `0` is taken to be the lowest note of the chord (`chords.tex:661, 686`). -/
def stolzenburgBaseNormHarmonicity (S : JustScale 12) (p : NormalizedTriad) : ℕ :=
  Nat.lcm (S.ratio (p.1.1.val : ZMod 12)).den (S.ratio (p.1.2.val : ZMod 12)).den

theorem stolzenburgBaseNormHarmonicity_def (S : JustScale 12) (p : NormalizedTriad) :
    stolzenburgBaseNormHarmonicity S p =
      Nat.lcm (S.ratio (p.1.1.val : ZMod 12)).den (S.ratio (p.1.2.val : ZMod 12)).den := by rfl

/-- Embedding of a translation-normalized triad `(a, b) ∈ T_0` as `(0, a, b) ∈ T`. -/
def NormalizedTriad.toTriad (p : NormalizedTriad) : Triad :=
  ⟨(0, p.1.1, p.1.2), p.2.1, p.2.2⟩

/-- Base-normalized Stolzenburg harmonicity on `(a, b) ∈ T_0` agrees with Stolzenburg
harmonicity on `(0, a, b) ∈ T` (`chords.tex:661`). -/
theorem stolzenburgTriadHarmonicity_toTriad (S : JustScale 12) (p : NormalizedTriad) :
    stolzenburgTriadHarmonicity S p.toTriad = stolzenburgBaseNormHarmonicity S p := by
  rw [stolzenburgTriadHarmonicity_def, stolzenburgBaseNormHarmonicity_def]
  dsimp [NormalizedTriad.toTriad]
  simp [S.ratio_zero]

/-- In Kepler's scale, base-normalized Stolzenburg harmonicity assigns `4` to the major triad
`(4, 7)`, `10` to the minor triad `(3, 7)`, and `20` to the augmented triad `(4, 8)`,
restoring the major and minor triads ahead of the augmented triad (`chords.tex:322, 686, 694`). -/
theorem keplerScale_baseNorm_values :
    stolzenburgBaseNormHarmonicity keplerScale ⟨(4, 7), by decide, by decide⟩ = 4 ∧
    stolzenburgBaseNormHarmonicity keplerScale majMinTriadNorm = 10 ∧
    stolzenburgBaseNormHarmonicity keplerScale augTriadNorm = 20 := by
  simp only [stolzenburgBaseNormHarmonicity_def, majMinTriadNorm, augTriadNorm,
    keplerScale_ratio_fin]
  dsimp [keplerRatiosList]
  have hd54 : ((5 : ℕ) / (4 : ℕ) : ℚ).den = 4 :=
    rat_den_of_coprime (by decide) (by decide) (by decide)
  have hd32 : ((3 : ℕ) / (2 : ℕ) : ℚ).den = 2 :=
    rat_den_of_coprime (by decide) (by decide) (by decide)
  have hd65 : ((6 : ℕ) / (5 : ℕ) : ℚ).den = 5 :=
    rat_den_of_coprime (by decide) (by decide) (by decide)
  have hd85 : ((8 : ℕ) / (5 : ℕ) : ℚ).den = 5 :=
    rat_den_of_coprime (by decide) (by decide) (by decide)
  norm_num at hd54 hd32 hd65 hd85
  rw [hd54, hd32, hd65, hd85]
  decide

/-- In the continued fraction scale (used in Table 8, `chords.tex:690`), base-normalized
Stolzenburg harmonicity assigns `4` to `(4, 7)`, `10` to `(3, 7)`, and `20` to `(4, 8)`. -/
theorem continuedFractionScale_baseNorm_values :
    stolzenburgBaseNormHarmonicity continuedFractionScale ⟨(4, 7), by decide, by decide⟩ = 4 ∧
    stolzenburgBaseNormHarmonicity continuedFractionScale majMinTriadNorm = 10 ∧
    stolzenburgBaseNormHarmonicity continuedFractionScale augTriadNorm = 20 := by
  simp only [stolzenburgBaseNormHarmonicity_def, majMinTriadNorm, augTriadNorm,
    continuedFractionScale_ratio, continuedFractionPairs_def]
  have hd54 : ((5 : ℕ) / (4 : ℕ) : ℚ).den = 4 :=
    rat_den_of_coprime (by decide) (by decide) (by decide)
  have hd32 : ((3 : ℕ) / (2 : ℕ) : ℚ).den = 2 :=
    rat_den_of_coprime (by decide) (by decide) (by decide)
  have hd65 : ((6 : ℕ) / (5 : ℕ) : ℚ).den = 5 :=
    rat_den_of_coprime (by decide) (by decide) (by decide)
  have hd85 : ((8 : ℕ) / (5 : ℕ) : ℚ).den = 5 :=
    rat_den_of_coprime (by decide) (by decide) (by decide)
  norm_num at hd54 hd32 hd65 hd85
  refine ⟨?_, ?_, ?_⟩
  · change Nat.lcm ((5 / 4 : ℚ)).den ((3 / 2 : ℚ)).den = 4
    rw [hd54, hd32]; decide
  · change Nat.lcm ((6 / 5 : ℚ)).den ((3 / 2 : ℚ)).den = 10
    rw [hd65, hd32]; decide
  · change Nat.lcm ((5 / 4 : ℚ)).den ((8 / 5 : ℚ)).den = 20
    rw [hd54, hd85]; decide

end

end Papers.arxiv_2505_13411
