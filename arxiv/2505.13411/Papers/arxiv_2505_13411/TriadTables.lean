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

public import Papers.arxiv_2505_13411.Scales

/-!
# Triad Symmetric Harmonicities and Competition Rankings (`arXiv:2505.13411v2`)

Formalizes the 12 canonical equivalence-class representatives of normalized triads in `T_0`,
standard competition ranking (`competitionRank` and `competitionRankList`), the symmetric
harmonicities and rankings of all 12 equivalence classes in Kepler's just scale (Section 4,
Table 3) and across all five scales A–E (Section 5, Table 6), the top-4 equivalence classes
`(3,7)`, `(2,7)`, `(2,5)`, `(4,8)` in Kepler's scale (`classicwinners.png`), and the universal
agreement of the top-3 classes `(2,5)`, `(2,7)`, `(3,7)` across Scales A–E.

## Main declarations

- `mkNormalizedTriad`, `tableTriadReps`: constructor for normalized triads in `T_0` and the 12
  canonical equivalence-class representatives `(1,2), (1,3), …, (4,8)` in table order.
- `competitionRank`, `competitionRankList`: standard competition ranking where smaller symmetric
  harmonicity receives a better (smaller) rank, together with monotonicity and bound lemmas.
- `keplerScale_tableTriad_harmonicities`, `keplerScale_tableTriad_harmonicities_thousands`,
  `keplerScale_tableTriad_ranks`: Table 3 exact symmetric harmonicities (raw and in thousands)
  and competition rankings for Kepler's just scale.
- `keplerTopFourReps`, `classicWinnersAll`,
  `keplerScale_harmonicity_le_8000_iff_mem_classicWinnersAll`: characterization of the top-4
  equivalence classes `(3,7)`, `(2,7)`, `(2,5)`, `(4,8)` and all 16 of their C-based
  representatives in `T_0`.
- `carlosSuperJustScale_tableTriad_harmonicities`,
  `continuedFractionScale_tableTriad_harmonicities`, `stolzenburgScale_tableTriad_harmonicities`,
  `pythagoreanScale_tableTriad_harmonicities`, and the corresponding `*_tableTriad_ranks`:
  Table 6 symmetric harmonicities and rankings for Scales A–E.
- `fiveScales`, `topThreeTriadReps`, `fiveScales_rank_le_three_iff`,
  `fiveScales_filter_rank_le_three`: universal top-3 agreement across all five scales A–E.

## Source correspondence

- `chords.tex:431`: major triad C-E-G `(4,7)` symmetric harmonicity `1800` in Kepler's scale
  (`keplerScale_majorTriad_harmonicity`).
- `chords.tex:446–470`, Table 3: symmetric harmonicities (in thousands) and competition rankings
  of the 12 triad equivalence classes in Kepler's scale (`keplerScale_tableTriad_harmonicities`,
  `keplerScale_tableTriad_harmonicities_thousands`, `keplerScale_tableTriad_ranks`).
- `chords.tex:486–493`, Figure `classicwinners.png`: top-4 equivalence classes `(3,7)`, `(2,7)`,
  `(2,5)`, `(4,8)` in Kepler's scale (`keplerScale_rank_le_four_iff_mem_topFour`,
  `keplerScale_harmonicity_le_8000_iff_mem_classicWinnersAll`).
- `chords.tex:569–604`, Table 6: symmetric harmonicity rankings across Scales A–E and universal
  top-3 agreement (`fiveScales_rank_le_three_iff`, `fiveScales_filter_rank_le_three`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2505_13411

public section

/-! ### Canonical Equivalence-Class Representatives in `T_0` -/

/-- Construct an element `(a, b) ∈ T_0` from `a, b : Fin 12` satisfying `0 < a < b`. -/
def mkNormalizedTriad (a b : Fin 12) (ha : 0 < a := by decide) (hab : a < b := by decide) :
    NormalizedTriad :=
  ⟨(a, b), ha, hab⟩

@[simp]
theorem mkNormalizedTriad_val_fst (a b : Fin 12) (ha : 0 < a) (hab : a < b) :
    (mkNormalizedTriad a b ha hab).1.1 = a := by
  dsimp [mkNormalizedTriad]

@[simp]
theorem mkNormalizedTriad_val_snd (a b : Fin 12) (ha : 0 < a) (hab : a < b) :
    (mkNormalizedTriad a b ha hab).1.2 = b := by
  dsimp [mkNormalizedTriad]

/-- The 12 canonical equivalence-class representatives `(a, b) ∈ T_0` in the exact column order
of Tables 3 and 6 (`chords.tex:449–460, 578–589`). -/
def tableTriadReps : List NormalizedTriad :=
  [mkNormalizedTriad 1 2, mkNormalizedTriad 1 3, mkNormalizedTriad 1 4,
   mkNormalizedTriad 1 5, mkNormalizedTriad 1 6, mkNormalizedTriad 2 4,
   mkNormalizedTriad 2 5, mkNormalizedTriad 2 6, mkNormalizedTriad 2 7,
   mkNormalizedTriad 3 6, mkNormalizedTriad 3 7, mkNormalizedTriad 4 8]

theorem tableTriadReps_def :
    tableTriadReps =
      [mkNormalizedTriad 1 2, mkNormalizedTriad 1 3, mkNormalizedTriad 1 4,
       mkNormalizedTriad 1 5, mkNormalizedTriad 1 6, mkNormalizedTriad 2 4,
       mkNormalizedTriad 2 5, mkNormalizedTriad 2 6, mkNormalizedTriad 2 7,
       mkNormalizedTriad 3 6, mkNormalizedTriad 3 7, mkNormalizedTriad 4 8] := by
  dsimp [tableTriadReps]

theorem tableTriadReps_length : tableTriadReps.length = 12 := by
  decide

theorem tableTriadReps_nodup : tableTriadReps.Nodup := by
  decide

theorem tableTriadReps_pairs :
    tableTriadReps.map Subtype.val =
      [(1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4),
       (2, 5), (2, 6), (2, 7), (3, 6), (3, 7), (4, 8)] := by
  decide

/-! ### Standard Competition Ranking -/

/-- Standard competition rank of a score `x` within a list `scores`, where smaller values are
ranked first: `1 + #{y ∈ scores | y < x}` (`chords.tex:442–443`). -/
def competitionRank (scores : List ℕ) (x : ℕ) : ℕ :=
  1 + (scores.filter (· < x)).length

/-- List of standard competition ranks corresponding entrywise to `scores`. -/
def competitionRankList (scores : List ℕ) : List ℕ :=
  scores.map (competitionRank scores)

theorem competitionRank_def (scores : List ℕ) (x : ℕ) :
    competitionRank scores x = 1 + (scores.filter (· < x)).length := by
  dsimp [competitionRank]

theorem competitionRankList_def (scores : List ℕ) :
    competitionRankList scores = scores.map (competitionRank scores) := by
  dsimp [competitionRankList]

@[simp]
theorem competitionRank_nil (x : ℕ) : competitionRank [] x = 1 := by
  dsimp [competitionRank]

@[simp]
theorem competitionRankList_nil : competitionRankList [] = [] := by
  simp [competitionRankList]

theorem competitionRankList_length (scores : List ℕ) :
    (competitionRankList scores).length = scores.length := by
  simp [competitionRankList_def]

theorem one_le_competitionRank (scores : List ℕ) (x : ℕ) :
    1 ≤ competitionRank scores x := by
  rw [competitionRank_def]
  exact Nat.le_add_right 1 _

theorem competitionRank_le_succ_length (scores : List ℕ) (x : ℕ) :
    competitionRank scores x ≤ scores.length + 1 := by
  rw [competitionRank_def, Nat.add_comm]
  exact Nat.add_le_add_right (List.length_filter_le _ _) 1

theorem competitionRank_le_length_of_mem {scores : List ℕ} {x : ℕ} (hx : x ∈ scores) :
    competitionRank scores x ≤ scores.length := by
  rw [competitionRank_def]
  induction scores with
  | nil =>
    cases hx
  | cons a l ih =>
    rcases List.mem_cons.mp hx with rfl | hxl
    · have hnot : ¬ (x < x) := lt_irrefl x
      simp only [List.filter_cons, decide_eq_true_eq, hnot, ↓reduceIte, List.length_cons]
      have hle : (l.filter (· < x)).length ≤ l.length := List.length_filter_le _ _
      omega
    · have hih := ih hxl
      simp only [List.filter_cons]
      split_ifs
      · simp only [List.length_cons]
        omega
      · simp only [List.length_cons]
        omega

theorem competitionRank_mono {scores : List ℕ} {x y : ℕ} (hxy : x ≤ y) :
    competitionRank scores x ≤ competitionRank scores y := by
  rw [competitionRank_def, competitionRank_def]
  refine Nat.add_le_add_left ?_ 1
  induction scores with
  | nil =>
    simp
  | cons a l ih =>
    simp only [List.filter_cons, decide_eq_true_eq]
    split_ifs with hax hay hay
    · simp only [List.length_cons]
      exact Nat.add_le_add_right ih 1
    · exact absurd (lt_of_lt_of_le hax hxy) hay
    · exact Nat.le_succ_of_le ih
    · exact ih

theorem competitionRank_strictMono_of_mem {scores : List ℕ} {x y : ℕ}
    (hx : x ∈ scores) (hxy : x < y) :
    competitionRank scores x < competitionRank scores y := by
  rw [competitionRank_def, competitionRank_def]
  refine Nat.add_lt_add_left ?_ 1
  induction scores with
  | nil =>
    cases hx
  | cons a l ih =>
    rcases List.mem_cons.mp hx with rfl | hxl
    · have hnot : ¬ (x < x) := lt_irrefl x
      simp only [List.filter_cons, decide_eq_true_eq, hnot, hxy, ↓reduceIte, List.length_cons]
      have hmono : (l.filter (· < x)).length ≤ (l.filter (· < y)).length := by
        have h := competitionRank_mono (scores := l) hxy.le
        rw [competitionRank_def, competitionRank_def] at h
        omega
      omega
    · have hih := ih hxl
      simp only [List.filter_cons, decide_eq_true_eq]
      split_ifs with hax hay hay
      · simp only [List.length_cons]
        omega
      · exact absurd (lt_trans hax hxy) hay
      · simp only [List.length_cons]
        omega
      · exact hih

theorem competitionRank_eq_one_iff (scores : List ℕ) (x : ℕ) :
    competitionRank scores x = 1 ↔ ∀ y ∈ scores, x ≤ y := by
  rw [competitionRank_def]
  constructor
  · intro h y hy
    have hlen : (scores.filter (· < x)).length = 0 := by omega
    have hnil : scores.filter (· < x) = [] := List.eq_nil_of_length_eq_zero hlen
    by_contra hlt
    push Not at hlt
    have hmem : y ∈ scores.filter (· < x) :=
      List.mem_filter.mpr ⟨hy, decide_eq_true hlt⟩
    rw [hnil] at hmem
    cases hmem
  · intro hall
    have hnil : scores.filter (· < x) = [] := by
      rw [List.filter_eq_nil_iff]
      intro y hy
      simp only [decide_eq_true_eq, not_lt]
      exact hall y hy
    rw [hnil, List.length_nil]

/-! ### Evaluation Bridge from Interval Harmonicity Tables -/

private lemma symmIntervalHarmonicity_of_table {S : JustScale 12} {vals : List ℕ}
    (hlist : [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11].map
      (fun n : ℕ ↦ symmIntervalHarmonicity S (n : ZMod 12)) = vals)
    (z : ZMod 12) :
    symmIntervalHarmonicity S z =
      if z.val = 0 then 1 else vals.getD (z.val - 1) 0 := by
  by_cases hz : z.val = 0
  · simp only [hz, ↓reduceIte]
    have hz0 : z = 0 := by
      rw [← ZMod.natCast_zmod_val z, hz]
      rfl
    rw [hz0, symmIntervalHarmonicity_zero]
  · simp only [hz, ↓reduceIte]
    have hlt : z.val < 12 := ZMod.val_lt z
    have hpos : 1 ≤ z.val := Nat.one_le_iff_ne_zero.mpr hz
    have hle : z.val ≤ 11 := Nat.le_of_lt_succ hlt
    rw [← ZMod.natCast_zmod_val z]
    interval_cases hk : z.val
    · exact congrArg (fun l ↦ l.getD 0 0) hlist
    · exact congrArg (fun l ↦ l.getD 1 0) hlist
    · exact congrArg (fun l ↦ l.getD 2 0) hlist
    · exact congrArg (fun l ↦ l.getD 3 0) hlist
    · exact congrArg (fun l ↦ l.getD 4 0) hlist
    · exact congrArg (fun l ↦ l.getD 5 0) hlist
    · exact congrArg (fun l ↦ l.getD 6 0) hlist
    · exact congrArg (fun l ↦ l.getD 7 0) hlist
    · exact congrArg (fun l ↦ l.getD 8 0) hlist
    · exact congrArg (fun l ↦ l.getD 9 0) hlist
    · exact congrArg (fun l ↦ l.getD 10 0) hlist

private lemma triadSymmetricHarmonicity_of_table {S : JustScale 12} {vals : List ℕ}
    (hlist : [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11].map
      (fun n : ℕ ↦ symmIntervalHarmonicity S (n : ZMod 12)) = vals)
    (p : NormalizedTriad) :
    triadSymmetricHarmonicity S p =
      (if (p.1.1.val : ZMod 12).val = 0 then 1
        else vals.getD ((p.1.1.val : ZMod 12).val - 1) 0) *
      (if (p.1.2.val : ZMod 12).val = 0 then 1
        else vals.getD ((p.1.2.val : ZMod 12).val - 1) 0) *
      (if ((p.1.2.val : ZMod 12) - (p.1.1.val : ZMod 12)).val = 0 then 1
        else vals.getD (((p.1.2.val : ZMod 12) - (p.1.1.val : ZMod 12)).val - 1) 0) := by
  rw [triadSymmetricHarmonicity_def,
    symmIntervalHarmonicity_of_table hlist,
    symmIntervalHarmonicity_of_table hlist,
    symmIntervalHarmonicity_of_table hlist]

/-! ### Table 3: Kepler's Just Scale Symmetric Harmonicities and Rankings -/

/-- The major triad C-E-G `(4, 7)` has symmetric harmonicity `h_4 * h_7 * h_3 = 1800` in
Kepler's just scale (`chords.tex:431`). -/
theorem keplerScale_majorTriad_harmonicity :
    triadSymmetricHarmonicity keplerScale (mkNormalizedTriad 4 7) = 1800 := by
  rw [triadSymmetricHarmonicity_of_table keplerScale_interval_harmonicities]
  decide

/-- Exact triad symmetric harmonicities `h_{(a,b)}` for the 12 canonical equivalence classes
in Kepler's just scale (Table 3, `chords.tex:448–462`). -/
theorem keplerScale_tableTriad_harmonicities :
    tableTriadReps.map (triadSymmetricHarmonicity keplerScale) =
      [1036800, 129600, 36000, 14400, 1036800, 103680,
       6480, 2073600, 2592, 324000, 1800, 8000] := by
  simp only [tableTriadReps_def, List.map,
    triadSymmetricHarmonicity_of_table keplerScale_interval_harmonicities]
  decide

/-- Triad symmetric harmonicities divided by `1000`, matching the display row of Table 3
(`chords.tex:462`). -/
theorem keplerScale_tableTriad_harmonicities_thousands :
    tableTriadReps.map (fun p ↦ (triadSymmetricHarmonicity keplerScale p : ℚ) / 1000) =
      [1036.8, 129.6, 36, 14.4, 1036.8, 103.68, 6.48, 2073.6, 2.592, 324, 1.8, 8] := by
  have hmap :
      tableTriadReps.map (fun p ↦ (triadSymmetricHarmonicity keplerScale p : ℚ) / 1000) =
        (tableTriadReps.map (triadSymmetricHarmonicity keplerScale)).map
          (fun n : ℕ ↦ (n : ℚ) / 1000) := by
    simp [List.map_map]
  rw [hmap, keplerScale_tableTriad_harmonicities]
  simp only [List.map]
  norm_num

/-- Standard competition rankings for the 12 equivalence classes in Kepler's just scale
(Table 3, `chords.tex:464`, and Row A of Table 6, `chords.tex:591`). -/
theorem keplerScale_tableTriad_ranks :
    competitionRankList (tableTriadReps.map (triadSymmetricHarmonicity keplerScale)) =
      [10, 8, 6, 5, 10, 7, 3, 12, 2, 9, 1, 4] := by
  rw [competitionRankList_def, keplerScale_tableTriad_harmonicities]
  decide

/-- The four canonical representatives `(2,5), (2,7), (3,7), (4,8)` attaining ranks `1` through
`4` in Kepler's just scale (`chords.tex:486–493`). -/
def keplerTopFourReps : List NormalizedTriad :=
  [mkNormalizedTriad 2 5, mkNormalizedTriad 2 7, mkNormalizedTriad 3 7, mkNormalizedTriad 4 8]

theorem keplerTopFourReps_def :
    keplerTopFourReps =
      [mkNormalizedTriad 2 5, mkNormalizedTriad 2 7,
       mkNormalizedTriad 3 7, mkNormalizedTriad 4 8] := by
  dsimp [keplerTopFourReps]

/-- In Kepler's scale, a canonical representative `p ∈ tableTriadReps` has rank `≤ 4` if and
only if `triadSymmetricHarmonicity keplerScale p ≤ 8000` (`chords.tex:486–493`). -/
theorem keplerScale_rank_le_four_iff_harmonicity_le {p : NormalizedTriad}
    (hp : p ∈ tableTriadReps) :
    competitionRank (tableTriadReps.map (triadSymmetricHarmonicity keplerScale))
      (triadSymmetricHarmonicity keplerScale p) ≤ 4 ↔
      triadSymmetricHarmonicity keplerScale p ≤ 8000 := by
  rw [keplerScale_tableTriad_harmonicities]
  simp only [tableTriadReps_def, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · rw [triadSymmetricHarmonicity_of_table keplerScale_interval_harmonicities]
      decide

/-- In Kepler's scale, `(2,5), (2,7), (3,7), (4,8)` are the exact four representatives in
`tableTriadReps` of rank `≤ 4` (`chords.tex:486–493`). -/
theorem keplerScale_rank_le_four_iff_mem_topFour {p : NormalizedTriad}
    (hp : p ∈ tableTriadReps) :
    competitionRank (tableTriadReps.map (triadSymmetricHarmonicity keplerScale))
      (triadSymmetricHarmonicity keplerScale p) ≤ 4 ↔
      p ∈ keplerTopFourReps := by
  rw [keplerScale_rank_le_four_iff_harmonicity_le hp, keplerTopFourReps_def]
  simp only [tableTriadReps_def, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · rw [triadSymmetricHarmonicity_of_table keplerScale_interval_harmonicities]
      decide

/-- Filtering `tableTriadReps` by Kepler rank `≤ 4` yields `[ (2,5), (2,7), (3,7), (4,8) ]`. -/
theorem keplerScale_filter_rank_le_four :
    tableTriadReps.filter (fun p ↦
      decide (competitionRank (tableTriadReps.map (triadSymmetricHarmonicity keplerScale))
        (triadSymmetricHarmonicity keplerScale p) ≤ 4)) =
      keplerTopFourReps := by
  rw [keplerScale_tableTriad_harmonicities, tableTriadReps_def, keplerTopFourReps_def]
  simp only [List.filter_cons,
    triadSymmetricHarmonicity_of_table keplerScale_interval_harmonicities]
  decide

/-! ### Figure `classicwinners.png`: All 16 C-Based Triads in the Top-4 Equivalence Classes -/

/-- The six C-based representatives in `T_0` of the `(3,7)` equivalence class (major and minor
triads in root position and inversions, `classicwinners.png`, group 1). -/
def classicWinners37Class : List NormalizedTriad :=
  [mkNormalizedTriad 3 7, mkNormalizedTriad 4 7, mkNormalizedTriad 3 8,
   mkNormalizedTriad 4 9, mkNormalizedTriad 5 8, mkNormalizedTriad 5 9]

/-- The three C-based representatives in `T_0` of the `(2,7)` equivalence class (suspended
triads, `classicwinners.png`, group 2). -/
def classicWinners27Class : List NormalizedTriad :=
  [mkNormalizedTriad 2 7, mkNormalizedTriad 5 7, mkNormalizedTriad 5 10]

/-- The six C-based representatives in `T_0` of the `(2,5)` equivalence class
(`classicwinners.png`, group 3). -/
def classicWinners25Class : List NormalizedTriad :=
  [mkNormalizedTriad 2 5, mkNormalizedTriad 2 9, mkNormalizedTriad 3 5,
   mkNormalizedTriad 3 10, mkNormalizedTriad 7 9, mkNormalizedTriad 7 10]

/-- The unique C-based representative in `T_0` of the `(4,8)` equivalence class (augmented triad,
`classicwinners.png`, group 4). -/
def classicWinners48Class : List NormalizedTriad :=
  [mkNormalizedTriad 4 8]

/-- All 16 normalized triads in `T_0` depicted in Figure `classicwinners.png`
(`chords.tex:488–493`). -/
def classicWinnersAll : List NormalizedTriad :=
  classicWinners37Class ++ classicWinners27Class ++ classicWinners25Class ++ classicWinners48Class

theorem classicWinners37Class_harmonicities :
    classicWinners37Class.map (triadSymmetricHarmonicity keplerScale) =
      [1800, 1800, 1800, 1800, 1800, 1800] := by
  simp only [classicWinners37Class, List.map,
    triadSymmetricHarmonicity_of_table keplerScale_interval_harmonicities]
  decide

theorem classicWinners27Class_harmonicities :
    classicWinners27Class.map (triadSymmetricHarmonicity keplerScale) =
      [2592, 2592, 2592] := by
  simp only [classicWinners27Class, List.map,
    triadSymmetricHarmonicity_of_table keplerScale_interval_harmonicities]
  decide

theorem classicWinners25Class_harmonicities :
    classicWinners25Class.map (triadSymmetricHarmonicity keplerScale) =
      [6480, 6480, 6480, 6480, 6480, 6480] := by
  simp only [classicWinners25Class, List.map,
    triadSymmetricHarmonicity_of_table keplerScale_interval_harmonicities]
  decide

theorem classicWinners48Class_harmonicities :
    classicWinners48Class.map (triadSymmetricHarmonicity keplerScale) = [8000] := by
  simp only [classicWinners48Class, List.map,
    triadSymmetricHarmonicity_of_table keplerScale_interval_harmonicities]
  decide

theorem classicWinnersAll_length : classicWinnersAll.length = 16 := by
  decide

theorem classicWinnersAll_nodup : classicWinnersAll.Nodup := by
  decide

/-- Across the entire space `T_0` of 55 normalized triads, `triadSymmetricHarmonicity
keplerScale p ≤ 8000` holds if and only if `p` is one of the 16 chords shown in
`classicwinners.png`. -/
theorem keplerScale_harmonicity_le_8000_iff_mem_classicWinnersAll (p : NormalizedTriad) :
    triadSymmetricHarmonicity keplerScale p ≤ 8000 ↔ p ∈ classicWinnersAll := by
  rw [triadSymmetricHarmonicity_of_table keplerScale_interval_harmonicities]
  rcases p with ⟨⟨a, b⟩, ha, hab⟩
  fin_cases a <;> fin_cases b <;> revert ha hab <;> decide

/-! ### Table 6: Symmetric Harmonicities and Rankings Across All Five Scales A–E -/

/-- Exact triad symmetric harmonicities for Scale B (Wendy Carlos's super just scale) on the
12 canonical equivalence classes. -/
theorem carlosSuperJustScale_tableTriad_harmonicities :
    tableTriadReps.map (triadSymmetricHarmonicity carlosSuperJustScale) =
      [403200, 50400, 36000, 14400, 63360, 15680,
       2520, 49280, 1008, 19800, 1800, 8000] := by
  simp only [tableTriadReps_def, List.map,
    triadSymmetricHarmonicity_of_table carlosSuperJustScale_interval_harmonicities]
  decide

/-- Exact triad symmetric harmonicities for Scale C (continued fraction scale) on the 12
canonical equivalence classes. -/
theorem continuedFractionScale_tableTriad_harmonicities :
    tableTriadReps.map (triadSymmetricHarmonicity continuedFractionScale) =
      [1036800, 129600, 36000, 14400, 146880, 103680,
       6480, 293760, 2592, 45900, 1800, 8000] := by
  simp only [tableTriadReps_def, List.map,
    triadSymmetricHarmonicity_of_table continuedFractionScale_interval_harmonicities]
  decide

/-- Exact triad symmetric harmonicities for Scale D (Stolzenburg's rational tuning) on the 12
canonical equivalence classes. -/
theorem stolzenburgScale_tableTriad_harmonicities :
    tableTriadReps.map (triadSymmetricHarmonicity stolzenburgScale) =
      [1036800, 129600, 36000, 14400, 146880, 103680,
       6480, 293760, 2592, 45900, 1800, 8000] := by
  simp only [tableTriadReps_def, List.map,
    triadSymmetricHarmonicity_of_table stolzenburgScale_interval_harmonicities]
  decide

/-- Scales C and D produce identical triad symmetric harmonicities across all 12 equivalence
classes (`chords.tex:510, 595–597`). -/
theorem stolzenburgScale_tableTriad_harmonicities_eq_continuedFraction :
    tableTriadReps.map (triadSymmetricHarmonicity stolzenburgScale) =
      tableTriadReps.map (triadSymmetricHarmonicity continuedFractionScale) := by
  rw [stolzenburgScale_tableTriad_harmonicities, continuedFractionScale_tableTriad_harmonicities]

/-- Exact triad symmetric harmonicities for Scale E (Pythagorean scale) on the 12 canonical
equivalence classes. -/
theorem pythagoreanScale_tableTriad_harmonicities :
    tableTriadReps.map (triadSymmetricHarmonicity pythagoreanScale) =
      [69657034752, 967458816, 69657034752, 967458816, 69657034752, 26873856,
       186624, 139314069504, 2592, 69657034752, 13436928, 139314069504] := by
  simp only [tableTriadReps_def, List.map,
    triadSymmetricHarmonicity_of_table pythagoreanScale_interval_harmonicities]
  decide

/-- Row B of Table 6 (`chords.tex:593`): competition rankings for Scale B. -/
theorem carlosSuperJustScale_tableTriad_ranks :
    competitionRankList (tableTriadReps.map (triadSymmetricHarmonicity carlosSuperJustScale)) =
      [12, 10, 8, 5, 11, 6, 3, 9, 1, 7, 2, 4] := by
  rw [competitionRankList_def, carlosSuperJustScale_tableTriad_harmonicities]
  decide

/-- Row C of Table 6 (`chords.tex:595`): competition rankings for Scale C. -/
theorem continuedFractionScale_tableTriad_ranks :
    competitionRankList (tableTriadReps.map (triadSymmetricHarmonicity continuedFractionScale)) =
      [12, 9, 6, 5, 10, 8, 3, 11, 2, 7, 1, 4] := by
  rw [competitionRankList_def, continuedFractionScale_tableTriad_harmonicities]
  decide

/-- Row D of Table 6 (`chords.tex:597`): competition rankings for Scale D. -/
theorem stolzenburgScale_tableTriad_ranks :
    competitionRankList (tableTriadReps.map (triadSymmetricHarmonicity stolzenburgScale)) =
      [12, 9, 6, 5, 10, 8, 3, 11, 2, 7, 1, 4] := by
  rw [competitionRankList_def, stolzenburgScale_tableTriad_harmonicities]
  decide

/-- Row E of Table 6 (`chords.tex:599`): competition rankings for Scale E. -/
theorem pythagoreanScale_tableTriad_ranks :
    competitionRankList (tableTriadReps.map (triadSymmetricHarmonicity pythagoreanScale)) =
      [7, 5, 7, 5, 7, 4, 2, 11, 1, 7, 3, 11] := by
  rw [competitionRankList_def, pythagoreanScale_tableTriad_harmonicities]
  decide

/-- The five 12-tone just scales A–E studied in Section 5 (`chords.tex:504–512`). -/
def fiveScales : List (JustScale 12) :=
  [keplerScale, carlosSuperJustScale, continuedFractionScale,
   stolzenburgScale, pythagoreanScale]

theorem fiveScales_def :
    fiveScales =
      [keplerScale, carlosSuperJustScale, continuedFractionScale,
       stolzenburgScale, pythagoreanScale] := by
  dsimp [fiveScales]

/-- The three canonical equivalence-class representatives `(2,5)`, `(2,7)`, and `(3,7)`
forming the universal top-3 across all five scales A–E (`chords.tex:570`). -/
def topThreeTriadReps : List NormalizedTriad :=
  [mkNormalizedTriad 2 5, mkNormalizedTriad 2 7, mkNormalizedTriad 3 7]

theorem topThreeTriadReps_def :
    topThreeTriadReps =
      [mkNormalizedTriad 2 5, mkNormalizedTriad 2 7, mkNormalizedTriad 3 7] := by
  dsimp [topThreeTriadReps]

private lemma keplerScale_rank_le_three_iff {p : NormalizedTriad} (hp : p ∈ tableTriadReps) :
    competitionRank (tableTriadReps.map (triadSymmetricHarmonicity keplerScale))
      (triadSymmetricHarmonicity keplerScale p) ≤ 3 ↔
      p ∈ topThreeTriadReps := by
  rw [keplerScale_tableTriad_harmonicities, topThreeTriadReps_def]
  simp only [tableTriadReps_def, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · rw [triadSymmetricHarmonicity_of_table keplerScale_interval_harmonicities]
      decide

private lemma carlosSuperJustScale_rank_le_three_iff {p : NormalizedTriad}
    (hp : p ∈ tableTriadReps) :
    competitionRank (tableTriadReps.map (triadSymmetricHarmonicity carlosSuperJustScale))
      (triadSymmetricHarmonicity carlosSuperJustScale p) ≤ 3 ↔
      p ∈ topThreeTriadReps := by
  rw [carlosSuperJustScale_tableTriad_harmonicities, topThreeTriadReps_def]
  simp only [tableTriadReps_def, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · rw [triadSymmetricHarmonicity_of_table carlosSuperJustScale_interval_harmonicities]
      decide

private lemma continuedFractionScale_rank_le_three_iff {p : NormalizedTriad}
    (hp : p ∈ tableTriadReps) :
    competitionRank (tableTriadReps.map (triadSymmetricHarmonicity continuedFractionScale))
      (triadSymmetricHarmonicity continuedFractionScale p) ≤ 3 ↔
      p ∈ topThreeTriadReps := by
  rw [continuedFractionScale_tableTriad_harmonicities, topThreeTriadReps_def]
  simp only [tableTriadReps_def, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · rw [triadSymmetricHarmonicity_of_table continuedFractionScale_interval_harmonicities]
      decide

private lemma stolzenburgScale_rank_le_three_iff {p : NormalizedTriad}
    (hp : p ∈ tableTriadReps) :
    competitionRank (tableTriadReps.map (triadSymmetricHarmonicity stolzenburgScale))
      (triadSymmetricHarmonicity stolzenburgScale p) ≤ 3 ↔
      p ∈ topThreeTriadReps := by
  rw [stolzenburgScale_tableTriad_harmonicities, topThreeTriadReps_def]
  simp only [tableTriadReps_def, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · rw [triadSymmetricHarmonicity_of_table stolzenburgScale_interval_harmonicities]
      decide

private lemma pythagoreanScale_rank_le_three_iff {p : NormalizedTriad}
    (hp : p ∈ tableTriadReps) :
    competitionRank (tableTriadReps.map (triadSymmetricHarmonicity pythagoreanScale))
      (triadSymmetricHarmonicity pythagoreanScale p) ≤ 3 ↔
      p ∈ topThreeTriadReps := by
  rw [pythagoreanScale_tableTriad_harmonicities, topThreeTriadReps_def]
  simp only [tableTriadReps_def, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · rw [triadSymmetricHarmonicity_of_table pythagoreanScale_interval_harmonicities]
      decide

/-- Across every one of the five scales A–E, the set of equivalence classes in `tableTriadReps`
with competition rank `≤ 3` is `{ (2,5), (2,7), (3,7) }` (`chords.tex:570`, Table 6). -/
theorem fiveScales_rank_le_three_iff {S : JustScale 12} (hS : S ∈ fiveScales)
    {p : NormalizedTriad} (hp : p ∈ tableTriadReps) :
    competitionRank (tableTriadReps.map (triadSymmetricHarmonicity S))
      (triadSymmetricHarmonicity S p) ≤ 3 ↔
      p ∈ topThreeTriadReps := by
  simp only [fiveScales_def, List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl | rfl | rfl | rfl
  · exact keplerScale_rank_le_three_iff hp
  · exact carlosSuperJustScale_rank_le_three_iff hp
  · exact continuedFractionScale_rank_le_three_iff hp
  · exact stolzenburgScale_rank_le_three_iff hp
  · exact pythagoreanScale_rank_le_three_iff hp

/-- Filtering `tableTriadReps` by competition rank `≤ 3` yields `[(2,5), (2,7), (3,7)]` for
every scale in `fiveScales` (`chords.tex:570`, Table 6). -/
theorem fiveScales_filter_rank_le_three {S : JustScale 12} (hS : S ∈ fiveScales) :
    tableTriadReps.filter (fun p ↦
      decide (competitionRank (tableTriadReps.map (triadSymmetricHarmonicity S))
        (triadSymmetricHarmonicity S p) ≤ 3)) =
      topThreeTriadReps := by
  rw [topThreeTriadReps_def]
  have h1 : ∀ p ∈ tableTriadReps,
      decide (competitionRank (tableTriadReps.map (triadSymmetricHarmonicity S))
        (triadSymmetricHarmonicity S p) ≤ 3) =
      decide (p ∈ topThreeTriadReps) := by
    intro p hp
    simp only [decide_eq_decide]
    exact fiveScales_rank_le_three_iff hS hp
  rw [List.filter_congr h1, topThreeTriadReps_def, tableTriadReps_def]
  simp only [List.filter_cons]
  decide

end

end Papers.arxiv_2505_13411
