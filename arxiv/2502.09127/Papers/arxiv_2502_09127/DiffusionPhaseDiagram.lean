module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suvam Pal, Leonardo Dagdug, Dibakar Ghosh,
   Denis Boyer, Arnab Pal, "Universal criterion for selective outcomes under stochastic
   resetting", arXiv:2502.09127 (v2), https://arxiv.org/abs/2502.09127, DOI:
   https://doi.org/10.1103/p3yc-kmt1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09127.DiffusionCriticalRoots
public import Papers.arxiv_2502_09127.DiffusionObservables

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Conditional vs. Unconditional Phase Diagrams and Preferential Biasing for 1D Diffusion

Characterization of the conditional-vs-unconditional resetting phase regions (`Regions I–IV`) for
the right (`x = l`) and left (`x = 0`) absorbing boundaries, the preferential biasing intervals
between right and left exits, region partitions on `(0, 1)` away from critical roots, reflection
symmetries under `u ↦ 1 - u`, and explicit rational witness points matching the regime plots.

## Main declarations

* `Papers.«arxiv-2502.09127».rightRegionI_iff`, `rightRegionII_iff`, `rightRegionIII_iff`,
  `rightRegionIV_iff`: interval characterizations of right-boundary Regions I–IV on `(0, 1)`.
* `Papers.«arxiv-2502.09127».leftRegionI_iff`, `leftRegionII_iff`, `leftRegionIII_iff`,
  `leftRegionIV_iff`: interval characterizations of left-boundary Regions I–IV on `(0, 1)`.
* `Papers.«arxiv-2502.09127».preferRightOverLeft_iff`, `preferLeftOverRight_iff`,
  `preferBothExits_iff`, `prolongBothExits_iff`: preferential biasing intervals on `(0, 1)`.
* `Papers.«arxiv-2502.09127».PhaseRegion`, `rightRegion`, `leftRegion`,
  `rightRegion_partition`, `leftRegion_partition`: four-region partition of `(0, 1)` outside
  the four critical boundary points for each exit.

## Source correspondence

Formalizes Section 3 (Eq. `(24)`, Figs. 2 and 5) and Appendix D (Fig. 2-minus) of
`arXiv:2502.09127v2`.

## Formalization notes

None.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2502_09127

/-! ## 1. Right-Boundary Regions I–IV -/

/-- Region I for the right boundary (`CV^+ > Λ^+` and `CV > 1`), holding on
`(0, u₋) ∪ (r₂, 1)`. -/
theorem rightRegionI_iff {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    (diffRightThreshold u < diffRightCondCV u ∧ 1 < diffUncondCV u) ↔
      u ∈ Set.Ioo 0 diffUncondCritMinus ∪ Set.Ioo rightCrit₂ 1 := by
  rw [diffRightThreshold_lt_diffRightCondCV_mem_iff hu, one_lt_diffUncondCV_iff hu]
  rcases crit_ordering with ⟨_, _, hm_r1, _, _, hp_r2, _⟩
  simp only [Set.mem_union, Set.mem_Ioo]
  constructor
  · rintro ⟨⟨h0, _⟩ | ⟨hr2, h1⟩, ⟨_, hm⟩ | ⟨hp, _⟩⟩
    · exact Or.inl ⟨h0, hm⟩
    · exfalso; linarith
    · exfalso; linarith
    · exact Or.inr ⟨hr2, h1⟩
  · rintro (⟨h0, hm⟩ | ⟨hr2, h1⟩)
    · exact ⟨Or.inl ⟨h0, by linarith⟩, Or.inl ⟨h0, hm⟩⟩
    · exact ⟨Or.inr ⟨hr2, h1⟩, Or.inr ⟨by linarith, h1⟩⟩

/-- Region II for the right boundary (`CV^+ > Λ^+` and `CV < 1`), holding on `(u₋, r₁)`. -/
theorem rightRegionII_iff {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    (diffRightThreshold u < diffRightCondCV u ∧ diffUncondCV u < 1) ↔
      u ∈ Set.Ioo diffUncondCritMinus rightCrit₁ := by
  rw [diffRightThreshold_lt_diffRightCondCV_mem_iff hu, diffUncondCV_lt_one_iff hu]
  rcases crit_ordering with ⟨_, _, hm_r1, r1_l2, l2_hp, hp_r2, _⟩
  simp only [Set.mem_union, Set.mem_Ioo]
  constructor
  · rintro ⟨⟨_, hr1⟩ | ⟨_, _⟩, ⟨hm, _⟩⟩
    · exact ⟨hm, hr1⟩
    · exfalso; linarith
  · rintro ⟨hm, hr1⟩
    exact ⟨Or.inl ⟨hu.1, hr1⟩, ⟨hm, by linarith⟩⟩

/-- Region III for the right boundary (`CV^+ < Λ^+` and `CV < 1`), holding on `(r₁, u₊)`. -/
theorem rightRegionIII_iff {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    (diffRightCondCV u < diffRightThreshold u ∧ diffUncondCV u < 1) ↔
      u ∈ Set.Ioo rightCrit₁ diffUncondCritPlus := by
  rw [diffRightCondCV_lt_diffRightThreshold_mem_iff hu, diffUncondCV_lt_one_iff hu]
  rcases crit_ordering with ⟨_, _, hm_r1, r1_l2, l2_hp, _, _⟩
  simp only [Set.mem_Ioo]
  constructor
  · rintro ⟨⟨hr1, _⟩, ⟨_, hp⟩⟩; exact ⟨hr1, hp⟩
  · rintro ⟨hr1, hp⟩; exact ⟨⟨hr1, by linarith⟩, ⟨by linarith, hp⟩⟩

/-- Region IV for the right boundary (`CV^+ < Λ^+` and `CV > 1`), holding on `(u₊, r₂)`. -/
theorem rightRegionIV_iff {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    (diffRightCondCV u < diffRightThreshold u ∧ 1 < diffUncondCV u) ↔
      u ∈ Set.Ioo diffUncondCritPlus rightCrit₂ := by
  rw [diffRightCondCV_lt_diffRightThreshold_mem_iff hu, one_lt_diffUncondCV_iff hu]
  rcases crit_ordering with ⟨_, _, hm_r1, r1_l2, l2_hp, hp_r2, _⟩
  simp only [Set.mem_union, Set.mem_Ioo]
  constructor
  · rintro ⟨⟨_, hr2⟩, ⟨_, _⟩ | ⟨hp, _⟩⟩
    · exfalso; linarith
    · exact ⟨hp, hr2⟩
  · rintro ⟨hp, hr2⟩
    exact ⟨⟨by linarith, hr2⟩, Or.inr ⟨hp, hu.2⟩⟩

/-! ## 2. Left-Boundary Regions I–IV -/

/-- Region I for the left boundary (`CV^- > Λ^-` and `CV > 1`), holding on
`(0, l₁) ∪ (u₊, 1)`. -/
theorem leftRegionI_iff {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    (diffLeftThreshold u < diffLeftCondCV u ∧ 1 < diffUncondCV u) ↔
      u ∈ Set.Ioo 0 leftCrit₁ ∪ Set.Ioo diffUncondCritPlus 1 := by
  have hu' : 1 - u ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩
  rw [diffLeftThreshold_eq_right, diffLeftCondCV_eq_right, ← diffUncondCV_one_sub u,
    rightRegionI_iff hu', diffUncondCritPlus_eq_one_sub, leftCrit₁_def]
  simp only [Set.mem_union, Set.mem_Ioo]
  constructor
  · rintro (⟨_, _⟩ | ⟨_, _⟩)
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
  · rintro (⟨_, _⟩ | ⟨_, _⟩)
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩

/-- Region II for the left boundary (`CV^- > Λ^-` and `CV < 1`), holding on `(l₂, u₊)`. -/
theorem leftRegionII_iff {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    (diffLeftThreshold u < diffLeftCondCV u ∧ diffUncondCV u < 1) ↔
      u ∈ Set.Ioo leftCrit₂ diffUncondCritPlus := by
  have hu' : 1 - u ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩
  rw [diffLeftThreshold_eq_right, diffLeftCondCV_eq_right, ← diffUncondCV_one_sub u,
    rightRegionII_iff hu', diffUncondCritPlus_eq_one_sub, leftCrit₂_def]
  simp only [Set.mem_Ioo]
  constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith

/-- Region III for the left boundary (`CV^- < Λ^-` and `CV < 1`), holding on `(u₋, l₂)`. -/
theorem leftRegionIII_iff {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    (diffLeftCondCV u < diffLeftThreshold u ∧ diffUncondCV u < 1) ↔
      u ∈ Set.Ioo diffUncondCritMinus leftCrit₂ := by
  have hu' : 1 - u ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩
  rw [diffLeftThreshold_eq_right, diffLeftCondCV_eq_right, ← diffUncondCV_one_sub u,
    rightRegionIII_iff hu', diffUncondCritPlus_eq_one_sub, leftCrit₂_def]
  simp only [Set.mem_Ioo]
  constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith

/-- Region IV for the left boundary (`CV^- < Λ^-` and `CV > 1`), holding on `(l₁, u₋)`. -/
theorem leftRegionIV_iff {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    (diffLeftCondCV u < diffLeftThreshold u ∧ 1 < diffUncondCV u) ↔
      u ∈ Set.Ioo leftCrit₁ diffUncondCritMinus := by
  have hu' : 1 - u ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩
  rw [diffLeftThreshold_eq_right, diffLeftCondCV_eq_right, ← diffUncondCV_one_sub u,
    rightRegionIV_iff hu', diffUncondCritPlus_eq_one_sub, leftCrit₁_def]
  simp only [Set.mem_Ioo]
  constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith

/-! ## 3. Preferential Biasing Between Exits -/

/-- Preferential biasing favoring the right exit over the left exit (`CV^+ > Λ^+` and
`CV^- < Λ^-`), holding on `(l₁, r₁)`. -/
theorem preferRightOverLeft_iff {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    (diffRightThreshold u < diffRightCondCV u ∧ diffLeftCondCV u < diffLeftThreshold u) ↔
      u ∈ Set.Ioo leftCrit₁ rightCrit₁ := by
  rw [diffRightThreshold_lt_diffRightCondCV_mem_iff hu,
    diffLeftCondCV_lt_diffLeftThreshold_mem_iff hu]
  rcases crit_ordering with ⟨_, l1_hm, hm_r1, r1_l2, l2_hp, hp_r2, _⟩
  simp only [Set.mem_union, Set.mem_Ioo]
  constructor
  · rintro ⟨⟨_, hr1⟩ | ⟨_, _⟩, ⟨hl1, _⟩⟩
    · exact ⟨hl1, hr1⟩
    · exfalso; linarith
  · rintro ⟨hl1, hr1⟩
    exact ⟨Or.inl ⟨hu.1, hr1⟩, ⟨hl1, by linarith⟩⟩

/-- Preferential biasing favoring the left exit over the right exit (`CV^- > Λ^-` and
`CV^+ < Λ^+`), holding on `(l₂, r₂)`. -/
theorem preferLeftOverRight_iff {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    (diffLeftThreshold u < diffLeftCondCV u ∧ diffRightCondCV u < diffRightThreshold u) ↔
      u ∈ Set.Ioo leftCrit₂ rightCrit₂ := by
  rw [diffLeftThreshold_lt_diffLeftCondCV_mem_iff hu,
    diffRightCondCV_lt_diffRightThreshold_mem_iff hu]
  rcases crit_ordering with ⟨_, l1_hm, hm_r1, r1_l2, l2_hp, hp_r2, _⟩
  simp only [Set.mem_union, Set.mem_Ioo]
  constructor
  · rintro ⟨⟨_, _⟩ | ⟨hl2, _⟩, ⟨_, hr2⟩⟩
    · exfalso; linarith
    · exact ⟨hl2, hr2⟩
  · rintro ⟨hl2, hr2⟩
    exact ⟨Or.inr ⟨hl2, hu.2⟩, ⟨by linarith, hr2⟩⟩

/-- Simultaneous acceleration of both conditional exits (`CV^+ > Λ^+` and `CV^- > Λ^-`),
holding on `(0, l₁) ∪ (r₂, 1)`. -/
theorem preferBothExits_iff {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    (diffRightThreshold u < diffRightCondCV u ∧ diffLeftThreshold u < diffLeftCondCV u) ↔
      u ∈ Set.Ioo 0 leftCrit₁ ∪ Set.Ioo rightCrit₂ 1 := by
  rw [diffRightThreshold_lt_diffRightCondCV_mem_iff hu,
    diffLeftThreshold_lt_diffLeftCondCV_mem_iff hu]
  rcases crit_ordering with ⟨_, l1_hm, hm_r1, r1_l2, l2_hp, hp_r2, _⟩
  simp only [Set.mem_union, Set.mem_Ioo]
  constructor
  · rintro ⟨⟨h0, _⟩ | ⟨hr2, h1⟩, ⟨_, hl1⟩ | ⟨_, _⟩⟩
    · exact Or.inl ⟨h0, hl1⟩
    · exfalso; linarith
    · exfalso; linarith
    · exact Or.inr ⟨hr2, h1⟩
  · rintro (⟨h0, hl1⟩ | ⟨hr2, h1⟩)
    · exact ⟨Or.inl ⟨h0, by linarith⟩, Or.inl ⟨h0, hl1⟩⟩
    · exact ⟨Or.inr ⟨hr2, h1⟩, Or.inr ⟨by linarith, h1⟩⟩

/-- Simultaneous prolongation of both conditional exits (`CV^+ < Λ^+` and `CV^- < Λ^-`),
holding on `(r₁, l₂)`. -/
theorem prolongBothExits_iff {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    (diffRightCondCV u < diffRightThreshold u ∧ diffLeftCondCV u < diffLeftThreshold u) ↔
      u ∈ Set.Ioo rightCrit₁ leftCrit₂ := by
  rw [diffRightCondCV_lt_diffRightThreshold_mem_iff hu,
    diffLeftCondCV_lt_diffLeftThreshold_mem_iff hu]
  rcases crit_ordering with ⟨_, l1_hm, hm_r1, r1_l2, l2_hp, hp_r2, _⟩
  simp only [Set.mem_Ioo]
  constructor
  · rintro ⟨⟨hr1, _⟩, ⟨_, hl2⟩⟩; exact ⟨hr1, hl2⟩
  · rintro ⟨hr1, hl2⟩; exact ⟨⟨hr1, by linarith⟩, ⟨by linarith, hl2⟩⟩

/-! ## 4. Phase-Diagram Regions, Reflection Symmetry, and Partitions -/

/-- The four phase-diagram regions comparing conditional (`CV^±` vs. `Λ^±`) and unconditional
(`CV` vs. `1`) resetting criteria. -/
inductive PhaseRegion : Type
  | regionI
  | regionII
  | regionIII
  | regionIV
  deriving DecidableEq

/-- Phase-diagram region `reg` for the right absorbing boundary `x = l`. -/
def rightRegion (reg : PhaseRegion) : Set ℝ :=
  match reg with
  | .regionI => Set.Ioo 0 diffUncondCritMinus ∪ Set.Ioo rightCrit₂ 1
  | .regionII => Set.Ioo diffUncondCritMinus rightCrit₁
  | .regionIII => Set.Ioo rightCrit₁ diffUncondCritPlus
  | .regionIV => Set.Ioo diffUncondCritPlus rightCrit₂

theorem rightRegion_def :
    rightRegion = fun reg ↦ match reg with
      | .regionI => Set.Ioo 0 diffUncondCritMinus ∪ Set.Ioo rightCrit₂ 1
      | .regionII => Set.Ioo diffUncondCritMinus rightCrit₁
      | .regionIII => Set.Ioo rightCrit₁ diffUncondCritPlus
      | .regionIV => Set.Ioo diffUncondCritPlus rightCrit₂ := by
  funext reg
  cases reg <;> rw [rightRegion]

@[simp]
theorem rightRegion_regionI :
    rightRegion .regionI = Set.Ioo 0 diffUncondCritMinus ∪ Set.Ioo rightCrit₂ 1 := by
  rw [rightRegion]

@[simp]
theorem rightRegion_regionII :
    rightRegion .regionII = Set.Ioo diffUncondCritMinus rightCrit₁ := by
  rw [rightRegion]

@[simp]
theorem rightRegion_regionIII :
    rightRegion .regionIII = Set.Ioo rightCrit₁ diffUncondCritPlus := by
  rw [rightRegion]

@[simp]
theorem rightRegion_regionIV :
    rightRegion .regionIV = Set.Ioo diffUncondCritPlus rightCrit₂ := by
  rw [rightRegion]

/-- Phase-diagram region `reg` for the left absorbing boundary `x = 0`. -/
def leftRegion (reg : PhaseRegion) : Set ℝ :=
  match reg with
  | .regionI => Set.Ioo 0 leftCrit₁ ∪ Set.Ioo diffUncondCritPlus 1
  | .regionII => Set.Ioo leftCrit₂ diffUncondCritPlus
  | .regionIII => Set.Ioo diffUncondCritMinus leftCrit₂
  | .regionIV => Set.Ioo leftCrit₁ diffUncondCritMinus

theorem leftRegion_def :
    leftRegion = fun reg ↦ match reg with
      | .regionI => Set.Ioo 0 leftCrit₁ ∪ Set.Ioo diffUncondCritPlus 1
      | .regionII => Set.Ioo leftCrit₂ diffUncondCritPlus
      | .regionIII => Set.Ioo diffUncondCritMinus leftCrit₂
      | .regionIV => Set.Ioo leftCrit₁ diffUncondCritMinus := by
  funext reg
  cases reg <;> rw [leftRegion]

@[simp]
theorem leftRegion_regionI :
    leftRegion .regionI = Set.Ioo 0 leftCrit₁ ∪ Set.Ioo diffUncondCritPlus 1 := by
  rw [leftRegion]

@[simp]
theorem leftRegion_regionII :
    leftRegion .regionII = Set.Ioo leftCrit₂ diffUncondCritPlus := by
  rw [leftRegion]

@[simp]
theorem leftRegion_regionIII :
    leftRegion .regionIII = Set.Ioo diffUncondCritMinus leftCrit₂ := by
  rw [leftRegion]

@[simp]
theorem leftRegion_regionIV :
    leftRegion .regionIV = Set.Ioo leftCrit₁ diffUncondCritMinus := by
  rw [leftRegion]

/-- Reflection symmetry between left and right phase-diagram regions under `u ↦ 1 - u`. -/
theorem mem_leftRegion_iff_one_sub (reg : PhaseRegion) (u : ℝ) :
    u ∈ leftRegion reg ↔ 1 - u ∈ rightRegion reg := by
  have hp := diffUncondCritPlus_eq_one_sub
  have hl1 := leftCrit₁_def
  have hl2 := leftCrit₂_def
  cases reg <;> simp only [leftRegion_regionI, leftRegion_regionII, leftRegion_regionIII,
    leftRegion_regionIV, rightRegion_regionI, rightRegion_regionII, rightRegion_regionIII,
    rightRegion_regionIV, Set.mem_union, Set.mem_Ioo]
  · constructor
    · rintro (⟨_, _⟩ | ⟨_, _⟩)
      · exact Or.inr ⟨by linarith, by linarith⟩
      · exact Or.inl ⟨by linarith, by linarith⟩
    · rintro (⟨_, _⟩ | ⟨_, _⟩)
      · exact Or.inr ⟨by linarith, by linarith⟩
      · exact Or.inl ⟨by linarith, by linarith⟩
  · constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
  · constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
  · constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith

/-- Equivalence between membership in `rightRegion reg` and the `CV^+`/`Λ^+`/`CV`
inequalities on `(0, 1)`. -/
theorem mem_rightRegion_iff (reg : PhaseRegion) {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    u ∈ rightRegion reg ↔ match reg with
      | .regionI => diffRightThreshold u < diffRightCondCV u ∧ 1 < diffUncondCV u
      | .regionII => diffRightThreshold u < diffRightCondCV u ∧ diffUncondCV u < 1
      | .regionIII => diffRightCondCV u < diffRightThreshold u ∧ diffUncondCV u < 1
      | .regionIV => diffRightCondCV u < diffRightThreshold u ∧ 1 < diffUncondCV u := by
  cases reg
  · rw [rightRegion_regionI]; exact (rightRegionI_iff hu).symm
  · rw [rightRegion_regionII]; exact (rightRegionII_iff hu).symm
  · rw [rightRegion_regionIII]; exact (rightRegionIII_iff hu).symm
  · rw [rightRegion_regionIV]; exact (rightRegionIV_iff hu).symm

/-- Equivalence between membership in `leftRegion reg` and the `CV^-`/`Λ^-`/`CV`
inequalities on `(0, 1)`. -/
theorem mem_leftRegion_iff (reg : PhaseRegion) {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    u ∈ leftRegion reg ↔ match reg with
      | .regionI => diffLeftThreshold u < diffLeftCondCV u ∧ 1 < diffUncondCV u
      | .regionII => diffLeftThreshold u < diffLeftCondCV u ∧ diffUncondCV u < 1
      | .regionIII => diffLeftCondCV u < diffLeftThreshold u ∧ diffUncondCV u < 1
      | .regionIV => diffLeftCondCV u < diffLeftThreshold u ∧ 1 < diffUncondCV u := by
  cases reg
  · rw [leftRegion_regionI]; exact (leftRegionI_iff hu).symm
  · rw [leftRegion_regionII]; exact (leftRegionII_iff hu).symm
  · rw [leftRegion_regionIII]; exact (leftRegionIII_iff hu).symm
  · rw [leftRegion_regionIV]; exact (leftRegionIV_iff hu).symm

/-- Pairwise disjointness of the four right-boundary phase regions. -/
theorem rightRegion_pairwise_disjoint :
    Pairwise fun i j ↦ Disjoint (rightRegion i) (rightRegion j) := by
  rcases crit_ordering with ⟨_, _, _, _, _, _, _⟩
  intro i j hij
  rw [Set.disjoint_left]
  intro u hui huj
  cases i <;> cases j <;>
    simp only [rightRegion_regionI, rightRegion_regionII, rightRegion_regionIII,
      rightRegion_regionIV, Set.mem_union, Set.mem_Ioo] at hui huj
  all_goals first
    | exact hij rfl
    | (rcases hui with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith)
    | (rcases huj with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith)
    | linarith

/-- Pairwise disjointness of the four left-boundary phase regions. -/
theorem leftRegion_pairwise_disjoint :
    Pairwise fun i j ↦ Disjoint (leftRegion i) (leftRegion j) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro u hui huj
  rw [mem_leftRegion_iff_one_sub] at hui huj
  exact Set.disjoint_left.mp (rightRegion_pairwise_disjoint hij) hui huj

/-- Outside the critical boundary set `{u₋, u₊, r₁, r₂}`, every point in `(0, 1)` lies in a
unique right-boundary phase region (`I`, `II`, `III`, or `IV`). -/
theorem rightRegion_partition {u : ℝ} (hu : u ∈ Set.Ioo 0 1)
    (hne : u ∉ ({diffUncondCritMinus, diffUncondCritPlus, rightCrit₁, rightCrit₂} : Set ℝ)) :
    ∃! reg : PhaseRegion, u ∈ rightRegion reg := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
  rcases hne with ⟨hmu, hpu, hr1u, hr2u⟩
  have hex : ∃ reg : PhaseRegion, u ∈ rightRegion reg := by
    rcases lt_or_gt_of_ne hmu with hm | hm
    · refine ⟨.regionI, ?_⟩
      simp only [rightRegion_regionI, Set.mem_union, Set.mem_Ioo]
      exact Or.inl ⟨hu.1, hm⟩
    · rcases lt_or_gt_of_ne hr1u with hr1 | hr1
      · refine ⟨.regionII, ?_⟩
        simp only [rightRegion_regionII, Set.mem_Ioo]
        exact ⟨hm, hr1⟩
      · rcases lt_or_gt_of_ne hpu with hp | hp
        · refine ⟨.regionIII, ?_⟩
          simp only [rightRegion_regionIII, Set.mem_Ioo]
          exact ⟨hr1, hp⟩
        · rcases lt_or_gt_of_ne hr2u with hr2 | hr2
          · refine ⟨.regionIV, ?_⟩
            simp only [rightRegion_regionIV, Set.mem_Ioo]
            exact ⟨hp, hr2⟩
          · refine ⟨.regionI, ?_⟩
            simp only [rightRegion_regionI, Set.mem_union, Set.mem_Ioo]
            exact Or.inr ⟨hr2, hu.2⟩
  rcases hex with ⟨reg, hmem⟩
  refine ⟨reg, hmem, fun r hr ↦ by_contra fun hne' ↦ ?_⟩
  exact Set.disjoint_left.mp (rightRegion_pairwise_disjoint hne') hr hmem

/-- Outside the critical boundary set `{u₋, u₊, l₁, l₂}`, every point in `(0, 1)` lies in a
unique left-boundary phase region (`I`, `II`, `III`, or `IV`). -/
theorem leftRegion_partition {u : ℝ} (hu : u ∈ Set.Ioo 0 1)
    (hne : u ∉ ({diffUncondCritMinus, diffUncondCritPlus, leftCrit₁, leftCrit₂} : Set ℝ)) :
    ∃! reg : PhaseRegion, u ∈ leftRegion reg := by
  have hu' : 1 - u ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩
  have hne' :
      1 - u ∉ ({diffUncondCritMinus, diffUncondCritPlus, rightCrit₁, rightCrit₂} : Set ℝ) := by
    have hp := diffUncondCritPlus_eq_one_sub
    have hl1 := leftCrit₁_def
    have hl2 := leftCrit₂_def
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hne ⊢
    rintro (h | h | h | h) <;> apply hne
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inr (Or.inr (by linarith)))
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
  rcases rightRegion_partition hu' hne' with ⟨reg, hmem, huniq⟩
  exact ⟨reg, (mem_leftRegion_iff_one_sub reg u).mpr hmem,
    fun r hr ↦ huniq r ((mem_leftRegion_iff_one_sub r u).mp hr)⟩

/-! ## 5. Certified Rational Witness Points -/

/-- `u = 1 / 5` lies in right-boundary Region I (`CV^+ > Λ^+` and `CV > 1`). -/
theorem rightRegionI_one_fifth :
    diffRightThreshold (1 / 5) < diffRightCondCV (1 / 5) ∧ 1 < diffUncondCV (1 / 5) := by
  rw [rightRegionI_iff ⟨by norm_num, by norm_num⟩]
  exact Or.inl ⟨by norm_num, by linarith [diffUncondCritMinus_bounds.1]⟩

/-- `u = 24 / 25` lies in the upper branch `(r₂, 1)` of right-boundary Region I. -/
theorem rightRegionI_twenty_four_twenty_fifths :
    diffRightThreshold (24 / 25) < diffRightCondCV (24 / 25) ∧
      1 < diffUncondCV (24 / 25) := by
  rw [rightRegionI_iff ⟨by norm_num, by norm_num⟩]
  exact Or.inr ⟨by linarith [rightCrit₂_bounds.2], by norm_num⟩

/-- `u = 3 / 10` lies in right-boundary Region II (`CV^+ > Λ^+` and `CV < 1`). -/
theorem rightRegionII_three_tenths :
    diffRightThreshold (3 / 10) < diffRightCondCV (3 / 10) ∧ diffUncondCV (3 / 10) < 1 := by
  rw [rightRegionII_iff ⟨by norm_num, by norm_num⟩, Set.mem_Ioo]
  exact ⟨by linarith [diffUncondCritMinus_bounds.2], by linarith [rightCrit₁_bounds.1]⟩

/-- `u = 1 / 2` lies in right-boundary Region III (`CV^+ < Λ^+` and `CV < 1`). -/
theorem rightRegionIII_half :
    diffRightCondCV (1 / 2) < diffRightThreshold (1 / 2) ∧ diffUncondCV (1 / 2) < 1 := by
  rw [rightRegionIII_iff ⟨by norm_num, by norm_num⟩, Set.mem_Ioo]
  exact ⟨by linarith [rightCrit₁_bounds.2], by linarith [diffUncondCritPlus_bounds.1]⟩

/-- `u = 4 / 5` lies in right-boundary Region IV (`CV^+ < Λ^+` and `CV > 1`). -/
theorem rightRegionIV_four_fifths :
    diffRightCondCV (4 / 5) < diffRightThreshold (4 / 5) ∧ 1 < diffUncondCV (4 / 5) := by
  rw [rightRegionIV_iff ⟨by norm_num, by norm_num⟩, Set.mem_Ioo]
  exact ⟨by linarith [diffUncondCritPlus_bounds.2], by linarith [rightCrit₂_bounds.1]⟩

/-- `u = 1 / 25` lies in the lower branch `(0, l₁)` of left-boundary Region I. -/
theorem leftRegionI_one_twenty_fifth :
    diffLeftThreshold (1 / 25) < diffLeftCondCV (1 / 25) ∧ 1 < diffUncondCV (1 / 25) := by
  rw [leftRegionI_iff ⟨by norm_num, by norm_num⟩]
  exact Or.inl ⟨by norm_num, by linarith [leftCrit₁_bounds.1]⟩

/-- `u = 4 / 5` lies in the upper branch `(u₊, 1)` of left-boundary Region I. -/
theorem leftRegionI_four_fifths :
    diffLeftThreshold (4 / 5) < diffLeftCondCV (4 / 5) ∧ 1 < diffUncondCV (4 / 5) := by
  rw [leftRegionI_iff ⟨by norm_num, by norm_num⟩]
  exact Or.inr ⟨by linarith [diffUncondCritPlus_bounds.2], by norm_num⟩

/-- `u = 7 / 10` lies in left-boundary Region II (`CV^- > Λ^-` and `CV < 1`). -/
theorem leftRegionII_seven_tenths :
    diffLeftThreshold (7 / 10) < diffLeftCondCV (7 / 10) ∧ diffUncondCV (7 / 10) < 1 := by
  rw [leftRegionII_iff ⟨by norm_num, by norm_num⟩, Set.mem_Ioo]
  exact ⟨by linarith [leftCrit₂_bounds.2], by linarith [diffUncondCritPlus_bounds.1]⟩

/-- `u = 1 / 2` lies in left-boundary Region III (`CV^- < Λ^-` and `CV < 1`). -/
theorem leftRegionIII_half :
    diffLeftCondCV (1 / 2) < diffLeftThreshold (1 / 2) ∧ diffUncondCV (1 / 2) < 1 := by
  rw [leftRegionIII_iff ⟨by norm_num, by norm_num⟩, Set.mem_Ioo]
  exact ⟨by linarith [diffUncondCritMinus_bounds.2], by linarith [leftCrit₂_bounds.1]⟩

/-- `u = 1 / 5` lies in left-boundary Region IV (`CV^- < Λ^-` and `CV > 1`). -/
theorem leftRegionIV_one_fifth :
    diffLeftCondCV (1 / 5) < diffLeftThreshold (1 / 5) ∧ 1 < diffUncondCV (1 / 5) := by
  rw [leftRegionIV_iff ⟨by norm_num, by norm_num⟩, Set.mem_Ioo]
  exact ⟨by linarith [leftCrit₁_bounds.2], by linarith [diffUncondCritMinus_bounds.1]⟩

/-- `u = 1 / 4` favors the right exit over the left exit (`CV^+ > Λ^+` and `CV^- < Λ^-`). -/
theorem preferRightOverLeft_one_fourth :
    diffRightThreshold (1 / 4) < diffRightCondCV (1 / 4) ∧
      diffLeftCondCV (1 / 4) < diffLeftThreshold (1 / 4) := by
  rw [preferRightOverLeft_iff ⟨by norm_num, by norm_num⟩, Set.mem_Ioo]
  exact ⟨by linarith [leftCrit₁_bounds.2], by linarith [rightCrit₁_bounds.1]⟩

/-- `u = 3 / 4` favors the left exit over the right exit (`CV^- > Λ^-` and `CV^+ < Λ^+`). -/
theorem preferLeftOverRight_three_fourths :
    diffLeftThreshold (3 / 4) < diffLeftCondCV (3 / 4) ∧
      diffRightCondCV (3 / 4) < diffRightThreshold (3 / 4) := by
  rw [preferLeftOverRight_iff ⟨by norm_num, by norm_num⟩, Set.mem_Ioo]
  exact ⟨by linarith [leftCrit₂_bounds.2], by linarith [rightCrit₂_bounds.1]⟩

/-- `u = 1 / 25` simultaneously accelerates both conditional exits. -/
theorem preferBothExits_one_twenty_fifth :
    diffRightThreshold (1 / 25) < diffRightCondCV (1 / 25) ∧
      diffLeftThreshold (1 / 25) < diffLeftCondCV (1 / 25) := by
  rw [preferBothExits_iff ⟨by norm_num, by norm_num⟩]
  exact Or.inl ⟨by norm_num, by linarith [leftCrit₁_bounds.1]⟩

/-- `u = 24 / 25` simultaneously accelerates both conditional exits. -/
theorem preferBothExits_twenty_four_twenty_fifths :
    diffRightThreshold (24 / 25) < diffRightCondCV (24 / 25) ∧
      diffLeftThreshold (24 / 25) < diffLeftCondCV (24 / 25) := by
  rw [preferBothExits_iff ⟨by norm_num, by norm_num⟩]
  exact Or.inr ⟨by linarith [rightCrit₂_bounds.2], by norm_num⟩

/-- `u = 1 / 2` simultaneously prolongs both conditional exits. -/
theorem prolongBothExits_half :
    diffRightCondCV (1 / 2) < diffRightThreshold (1 / 2) ∧
      diffLeftCondCV (1 / 2) < diffLeftThreshold (1 / 2) := by
  rw [prolongBothExits_iff ⟨by norm_num, by norm_num⟩, Set.mem_Ioo]
  exact ⟨by linarith [rightCrit₁_bounds.2], by linarith [leftCrit₂_bounds.1]⟩

end Papers.arxiv_2502_09127
