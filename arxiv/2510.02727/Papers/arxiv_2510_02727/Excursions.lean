module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Torres, Ramavarapu Sreenivas, Richard
   Sowers, "Path Enumeration by Position-Visit Counts in Recombining Trinomial Trees",
   arXiv:2510.02727 (v2), https://arxiv.org/abs/2510.02727v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_02727.Tree

import Mathlib.Tactic

/-!
# Positive Excursions and the Flip Representation

Formalizes Section 4, Appendix E, and Appendix F remarks of
`arXiv:2510.02727v2`:
- `IsExcursionInterval`, `excursionIntervals`, `mem_excursionIntervals_iff`,
  `excursionIntervals_pairwise`, `excursionIntervals_isChain`: maximal positive runs $(l_m, r_m)$.
- `excursionCount`, `excursionIndicator`, `lockFlag`, `flippableExcursions`: $\nu$, indicators
  $\mathbf{1}^{(m)}$, lock flag $\varepsilon$, and flippable set $\mathcal{I}^*$.
- `flipSeq`, `flipSeq_injective`, `flipWalk`, `flipWalk_mem_WalksAt`, `flipWalkFamily`,
  `card_flipWalkFamily`.
- `WalksAt_eq_biUnion_flipWalkFamily`, `flipWalkFamily_disjoint`, `flipWalkEquiv`,
  `card_WalksAt_eq_sum_flip`, `WalksAt_eq_biUnion_reflect_flipWalkFamily`.
- `exampleExcursionWalk`, `exampleExcursion_invariants`, `exampleFlippedWalks_spec`:
  $D = 9, k^* = 2$ witness.
-/

@[expose] public section

namespace Papers.arxiv_2510_02727

open Finset

/-! ### Excursion Intervals and Left-to-Right Scanning -/

/-- `(l, r)` is a maximal positive excursion interval of `k : Fin (D + 1) → ℤ` if
`l + 1 < r ≤ D + 1`, `k l = 0`, `k r = 0` when `r ≤ D`, and `0 < k d` for `l < d < r`. -/
def IsExcursionInterval (D : ℕ) (k : Fin (D + 1) → ℤ) (l r : ℕ) : Prop :=
  l + 1 < r ∧ r ≤ D + 1 ∧ (∃ hl : l ≤ D, k ⟨l, Nat.lt_succ_of_le hl⟩ = 0) ∧
    (∀ hr : r ≤ D, k ⟨r, Nat.lt_succ_of_le hr⟩ = 0) ∧
    ∀ d (hd : d ≤ D), l < d → d < r → 0 < k ⟨d, Nat.lt_succ_of_le hd⟩

/-- Nested excursion intervals of `k` coincide, establishing maximality of each run. -/
theorem IsExcursionInterval.eq_of_subset {D : ℕ} {k : Fin (D + 1) → ℤ} {l r l' r' : ℕ}
    (h1 : IsExcursionInterval D k l r) (h2 : IsExcursionInterval D k l' r')
    (hl : l' ≤ l) (hr : r ≤ r') : l' = l ∧ r' = r := by
  rcases h1 with ⟨_, _, ⟨hlD1, _⟩, hkr1, _⟩; rcases h2 with ⟨_, _, _, _, hpos2⟩
  refine ⟨by by_contra hne; have := hpos2 l hlD1 (lt_of_le_of_ne hl hne) (by omega); omega, ?_⟩
  by_contra hne; have hrD : r ≤ D := by omega
  have := hpos2 r hrD (by omega) (lt_of_le_of_ne hr (Ne.symm hne)); have := hkr1 hrD; omega

/-- Right endpoint of the maximal strictly positive run of `k` starting at `j` within `fuel`. -/
def findRunEnd (D : ℕ) (k : Fin (D + 1) → ℤ) : ℕ → ℕ → ℕ
  | 0, _ => D + 1
  | fuel + 1, j =>
    if hj : j ≤ D then
      if 0 < k ⟨j, Nat.lt_succ_of_le hj⟩ then findRunEnd D k fuel (j + 1) else j
    else D + 1

private theorem findRunEnd_spec {D : ℕ} (k : Fin (D + 1) → ℤ) :
    ∀ fuel j, D + 1 - j ≤ fuel → j ≤ D + 1 →
      j ≤ findRunEnd D k fuel j ∧ findRunEnd D k fuel j ≤ D + 1 ∧
        (∀ hr : findRunEnd D k fuel j ≤ D,
          k ⟨findRunEnd D k fuel j, Nat.lt_succ_of_le hr⟩ ≤ 0) ∧
        (∀ d (hd : d ≤ D), j ≤ d → d < findRunEnd D k fuel j → 0 < k ⟨d, Nat.lt_succ_of_le hd⟩)
  | 0, j, hfuel, hj => by
    obtain rfl : j = D + 1 := by omega
    dsimp only [findRunEnd]; exact ⟨le_rfl, le_rfl, fun hr ↦ by omega, fun _ _ _ _ ↦ by omega⟩
  | fuel + 1, j, hfuel, hj => by
    dsimp only [findRunEnd]; split_ifs with hjD hpos
    · obtain ⟨h1, h2, h3, h4⟩ := findRunEnd_spec k fuel (j + 1) (by omega) (by omega)
      exact ⟨by omega, h2, h3, fun d hd hjd hdr ↦
        (eq_or_lt_of_le hjd).elim (fun h ↦ h ▸ hpos) (fun h ↦ h4 d hd (by omega) hdr)⟩
    · exact ⟨le_rfl, Nat.le_succ_of_le hjD, fun _ ↦ not_lt.mp hpos, fun _ _ _ _ ↦ by omega⟩
    · exact ⟨hj, le_rfl, fun hr ↦ by omega, fun _ _ _ _ ↦ by omega⟩

private theorem findRunEnd_eq_of_isExcursion {D : ℕ} {k : Fin (D + 1) → ℤ} {i r : ℕ}
    (h : IsExcursionInterval D k i r) : findRunEnd D k (D + 1) (i + 1) = r := by
  rcases h with ⟨hir, hrD, _, hkr, hpos⟩
  obtain ⟨_, _, h3, h4⟩ := findRunEnd_spec k (D + 1) (i + 1) (by omega) (by omega)
  rcases lt_trichotomy (findRunEnd D k (D + 1) (i + 1)) r with hlt | heq | hgt
  · have hmD : findRunEnd D k (D + 1) (i + 1) ≤ D := by omega
    have := h3 hmD; have := hpos _ hmD (by omega) hlt; omega
  · exact heq
  · have hrD' : r ≤ D := by omega
    have := h4 r hrD' (by omega) hgt; have := hkr hrD'; omega

/-- Boolean test whether `r` is either the sentinel `D + 1` (`D < r`) or satisfies `k r = 0`. -/
def isZeroOrSentinel (D : ℕ) (k : Fin (D + 1) → ℤ) (r : ℕ) : Bool :=
  if hr : r ≤ D then decide (k ⟨r, Nat.lt_succ_of_le hr⟩ = 0) else true

private theorem isZeroOrSentinel_eq_true (D : ℕ) (k : Fin (D + 1) → ℤ) (r : ℕ) :
    isZeroOrSentinel D k r = true ↔ ∀ hr : r ≤ D, k ⟨r, Nat.lt_succ_of_le hr⟩ = 0 := by
  unfold isZeroOrSentinel; by_cases hr : r ≤ D <;> simp [hr]

/-- Left-to-right scanner collecting maximal positive excursion intervals of `k` from `i`. -/
def excursionScan (D : ℕ) (k : Fin (D + 1) → ℤ) : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | fuel + 1, i =>
    if hi : i ≤ D then
      if k ⟨i, Nat.lt_succ_of_le hi⟩ = 0 then
        let r := findRunEnd D k (D + 1) (i + 1)
        if i + 1 < r then
          if isZeroOrSentinel D k r then (i, r) :: excursionScan D k fuel r
          else excursionScan D k fuel (r + 1)
        else excursionScan D k fuel (i + 1)
      else excursionScan D k fuel (i + 1)
    else []

/-- Left-to-right list of maximal positive excursions `(l, r)` of `k` (sentinel `r = D + 1`). -/
def excursionIntervals (D : ℕ) (k : Fin (D + 1) → ℤ) : List (ℕ × ℕ) :=
  excursionScan D k (D + 1) 0

private theorem not_isExcursion_between {D : ℕ} {k : Fin (D + 1) → ℤ} {i l r : ℕ}
    (hpos : ∀ d (hd : d ≤ D), i + 1 ≤ d → d < findRunEnd D k (D + 1) (i + 1) →
      0 < k ⟨d, Nat.lt_succ_of_le hd⟩) (hl : IsExcursionInterval D k l r) (hlt : i < l) :
    findRunEnd D k (D + 1) (i + 1) ≤ l := by
  by_contra hnot; have hlD : l ≤ D := by have := hl.1; have := hl.2.1; omega
  have := hpos l hlD (by omega) (not_le.mp hnot); obtain ⟨_, _, ⟨_, _⟩, _, _⟩ := hl; omega

private theorem mem_excursionScan_iff (D : ℕ) (k : Fin (D + 1) → ℤ) :
    ∀ fuel i l r, D + 1 - i ≤ fuel →
      ((l, r) ∈ excursionScan D k fuel i ↔ i ≤ l ∧ IsExcursionInterval D k l r)
  | 0, _, _, _, hfuel => by
    simp only [excursionScan, List.not_mem_nil, false_iff]; rintro ⟨_, _, _, _⟩; omega
  | fuel + 1, i, l, r, hfuel => by
    dsimp only [excursionScan]; split_ifs with hi hki hir hkr
    · have hrun := findRunEnd_spec k (D + 1) (i + 1) (by omega) (by omega)
      have hex : IsExcursionInterval D k i (findRunEnd D k (D + 1) (i + 1)) :=
        ⟨hir, hrun.2.1, ⟨hi, hki⟩, (isZeroOrSentinel_eq_true D k _).mp hkr,
          fun d hd _ h2 ↦ hrun.2.2.2 d hd (by omega) h2⟩
      rw [List.mem_cons, mem_excursionScan_iff D k fuel _ l r (by omega)]
      refine ⟨?_, fun ⟨hil, hl⟩ ↦ ?_⟩
      · rintro (h | ⟨hle, hl⟩); · cases h; exact ⟨le_rfl, hex⟩
        · exact ⟨by omega, hl⟩
      · exact (eq_or_lt_of_le hil).elim
          (fun h ↦ Or.inl (Prod.ext h.symm (findRunEnd_eq_of_isExcursion (h ▸ hl)).symm))
          (fun h ↦ Or.inr ⟨not_isExcursion_between hrun.2.2.2 hl h, hl⟩)
    · have hrun := findRunEnd_spec k (D + 1) (i + 1) (by omega) (by omega)
      rw [mem_excursionScan_iff D k fuel _ l r (by omega)]
      refine ⟨fun ⟨hle, hl⟩ ↦ ⟨by omega, hl⟩, fun ⟨hil, hl⟩ ↦ ⟨?_, hl⟩⟩
      obtain ⟨hrD, hkr0⟩ : ∃ hr : findRunEnd D k (D + 1) (i + 1) ≤ D,
          k ⟨findRunEnd D k (D + 1) (i + 1), Nat.lt_succ_of_le hr⟩ ≠ 0 := by
        simpa [isZeroOrSentinel_eq_true, not_forall] using hkr
      rcases eq_or_lt_of_le hil with rfl | hgt
      · have hreq := findRunEnd_eq_of_isExcursion hl
        exact absurd (hl.2.2.2.1 (hreq ▸ hrD)) (by simpa [hreq] using hkr0)
      · rcases eq_or_lt_of_le (not_isExcursion_between hrun.2.2.2 hl hgt) with heq | hlt'
        · obtain ⟨_, _, ⟨hlD, hkl0⟩, _, _⟩ := hl
          have hfn : k ⟨l, Nat.lt_succ_of_le hlD⟩ = k ⟨_, Nat.lt_succ_of_le hrD⟩ :=
            congrArg k (Fin.ext heq.symm)
          exact absurd hkl0 (hfn ▸ hkr0)
        · exact hlt'
    · rw [mem_excursionScan_iff D k fuel _ l r (by omega)]
      exact ⟨fun ⟨hle, hl⟩ ↦ ⟨by omega, hl⟩, fun ⟨hil, hl⟩ ↦ ⟨(eq_or_lt_of_le hil).elim
        (fun h ↦ by subst h; have := findRunEnd_eq_of_isExcursion hl; have := hl.1; omega) id, hl⟩⟩
    · rw [mem_excursionScan_iff D k fuel _ l r (by omega)]
      exact ⟨fun ⟨hle, hl⟩ ↦ ⟨by omega, hl⟩, fun ⟨hil, hl⟩ ↦ ⟨(eq_or_lt_of_le hil).elim
        (fun h ↦ by subst h; exact absurd hl.2.2.1.2 hki) id, hl⟩⟩
    · simp only [List.not_mem_nil, false_iff]; rintro ⟨_, _, _, _⟩; omega

/-- `(l, r) ∈ excursionIntervals D k` iff `(l, r)` is a maximal positive excursion of `k`. -/
theorem mem_excursionIntervals_iff {D : ℕ} {k : Fin (D + 1) → ℤ} {l r : ℕ} :
    (l, r) ∈ excursionIntervals D k ↔ IsExcursionInterval D k l r := by
  rw [excursionIntervals, mem_excursionScan_iff D k (D + 1) 0 l r (by omega)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Nat.zero_le l, h⟩⟩

private theorem excursionScan_pairwise (D : ℕ) (k : Fin (D + 1) → ℤ) :
    ∀ fuel i, D + 1 - i ≤ fuel → (excursionScan D k fuel i).Pairwise (fun a b ↦ a.2 ≤ b.1)
  | 0, _, _ => by simp [excursionScan]
  | fuel + 1, i, hfuel => by
    dsimp only [excursionScan]; split_ifs
    · rw [List.pairwise_cons]
      exact ⟨fun b hb ↦ ((mem_excursionScan_iff D k fuel _ b.1 b.2 (by omega)).mp hb).1,
        excursionScan_pairwise D k fuel _ (by omega)⟩
    all_goals first | simp | exact excursionScan_pairwise D k fuel _ (by omega)

/-- Intervals appearing in order in `excursionIntervals D k` satisfy `a.2 ≤ b.1`. -/
theorem excursionIntervals_pairwise {D : ℕ} (k : Fin (D + 1) → ℤ) :
    (excursionIntervals D k).Pairwise (fun a b ↦ a.2 ≤ b.1) :=
  excursionScan_pairwise D k (D + 1) 0 (by omega)

/-- Consecutive intervals `(l₁, r₁)` and `(l₂, r₂)` in `excursionIntervals D k` obey `r₁ ≤ l₂`. -/
theorem excursionIntervals_isChain {D : ℕ} (k : Fin (D + 1) → ℤ) :
    (excursionIntervals D k).IsChain (fun a b ↦ a.2 ≤ b.1) := by
  rw [List.isChain_iff_getElem]
  exact fun i hi ↦ (List.pairwise_iff_getElem.mp (excursionIntervals_pairwise k)) i (i + 1)
    (by omega) hi (Nat.lt_succ_self i)

/-- Any indices `m₁ < m₂` into `excursionIntervals D k` satisfy `r_{m₁} ≤ l_{m₂}`. -/
theorem excursionIntervals_getElem_le {D : ℕ} (k : Fin (D + 1) → ℤ) {m₁ m₂ : ℕ}
    (hm₁₂ : m₁ < m₂) (hm₂ : m₂ < (excursionIntervals D k).length) :
    ((excursionIntervals D k)[m₁]'(lt_trans hm₁₂ hm₂)).2 ≤ ((excursionIntervals D k)[m₂]'hm₂).1 :=
  (List.pairwise_iff_getElem.mp (excursionIntervals_pairwise k)) m₁ m₂ (lt_trans hm₁₂ hm₂) hm₂ hm₁₂

/-- Every entry `(excursionIntervals D k)[m]` satisfies `IsExcursionInterval D k`. -/
theorem excursionIntervals_getElem_isExcursion {D : ℕ} (k : Fin (D + 1) → ℤ) {m : ℕ}
    (hm : m < (excursionIntervals D k).length) :
    IsExcursionInterval D k ((excursionIntervals D k)[m]).1 ((excursionIntervals D k)[m]).2 :=
  mem_excursionIntervals_iff.mp (List.getElem_mem hm)

/-- Every strictly positive entry of a nonnegative sequence starting at `0` lies inside some
excursion interval of `excursionIntervals D k`. -/
theorem exists_excursionInterval_of_pos {D : ℕ} {k : Fin (D + 1) → ℤ}
    (hk0 : k 0 = 0) (hknonneg : ∀ d, 0 ≤ k d) {d : Fin (D + 1)} (hd : 0 < k d) :
    ∃ m, ∃ (_ : m < (excursionIntervals D k).length),
      ((excursionIntervals D k)[m]).1 < d.1 ∧ d.1 < ((excursionIntervals D k)[m]).2 := by
  have hd0 : 0 < d.1 := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [show d = 0 from Fin.ext h0, hk0] at hd; omega
  let S := univ.filter fun i : Fin (D + 1) ↦ i.1 < d.1 ∧ k i = 0
  let lFin := S.max' ⟨0, mem_filter.mpr ⟨mem_univ _, hd0, hk0⟩⟩
  have hlMem := mem_filter.mp (max'_mem S ⟨0, mem_filter.mpr ⟨mem_univ _, hd0, hk0⟩⟩)
  have hrun := findRunEnd_spec k (D + 1) (lFin.1 + 1) (by omega) (by omega)
  have hdr : d.1 < findRunEnd D k (D + 1) (lFin.1 + 1) := by
    by_contra hle; have hrD : findRunEnd D k (D + 1) (lFin.1 + 1) ≤ D := by have := d.2; omega
    have hzero := hrun.2.2.1 hrD
    rcases eq_or_lt_of_le (not_lt.mp hle) with hreq | hrlt
    · have hdeq : d = ⟨_, Nat.lt_succ_of_le hrD⟩ := Fin.ext hreq.symm; rw [← hdeq] at hzero; omega
    · let rFin : Fin (D + 1) := ⟨findRunEnd D k (D + 1) (lFin.1 + 1), Nat.lt_succ_of_le hrD⟩
      have hr0 : k rFin = 0 := by have hle0 : k rFin ≤ 0 := hzero; have := hknonneg rFin; omega
      have hmax := Fin.le_def.mp (le_max' S rFin (mem_filter.mpr ⟨mem_univ _, hrlt, hr0⟩))
      have := hrun.1; dsimp only [rFin] at hmax; omega
  have hex : IsExcursionInterval D k lFin.1 (findRunEnd D k (D + 1) (lFin.1 + 1)) :=
    ⟨by have := hlMem.2.1; omega, hrun.2.1, ⟨Nat.lt_succ_iff.mp lFin.2, by simpa using hlMem.2.2⟩,
      fun hrD ↦ by have := hknonneg ⟨_, Nat.lt_succ_of_le hrD⟩; have := hrun.2.2.1 hrD; omega,
      fun j hj _ hjr ↦ hrun.2.2.2 j hj (by omega) hjr⟩
  obtain ⟨m, hm, hget⟩ := List.mem_iff_getElem.mp (mem_excursionIntervals_iff.mpr hex)
  exact ⟨m, hm, hget ▸ hlMem.2.1, hget ▸ hdr⟩

/-! ### Excursion Count, Indicators, Lock Flag, and Flippable Indices -/

/-- Number of maximal positive excursion intervals $\nu(\mathbf{k})$ of `k`. -/
def excursionCount {D : ℕ} (k : Fin (D + 1) → ℤ) : ℕ := (excursionIntervals D k).length

/-- Indicator $\mathbf{1}^{(m)}_d \in \{0, 1\}$, `1` on `l_m < d < r_m` and `0` elsewhere. -/
def excursionIndicator {D : ℕ} (k : Fin (D + 1) → ℤ) (m : ℕ) (d : Fin (D + 1)) : ℤ :=
  match (excursionIntervals D k)[m]? with
  | some p => if p.1 < d.1 ∧ d.1 < p.2 then 1 else 0
  | none => 0

/-- Lock flag $\varepsilon(\mathbf{k}) \in \{0, 1\}$, `1` iff the last run ends at `D + 1`. -/
def lockFlag {D : ℕ} (k : Fin (D + 1) → ℤ) : ℕ :=
  match (excursionIntervals D k).getLast? with
  | some p => if p.2 = D + 1 then 1 else 0
  | none => 0

/-- Set of 0-based indices `{0, ..., ν(k) - ε(k) - 1}` of flippable excursions of `k`. -/
def flippableExcursions {D : ℕ} (k : Fin (D + 1) → ℤ) : Finset ℕ :=
  range (excursionCount k - lockFlag k)

/-- Characterization of when `excursionIndicator k m d = 1`. -/
theorem excursionIndicator_eq_one_iff {D : ℕ} (k : Fin (D + 1) → ℤ) (m : ℕ) (d : Fin (D + 1)) :
    excursionIndicator k m d = 1 ↔
      ∃ (hm : m < excursionCount k),
        ((excursionIntervals D k)[m]'hm).1 < d.1 ∧ d.1 < ((excursionIntervals D k)[m]'hm).2 := by
  unfold excursionIndicator excursionCount
  by_cases hm : m < (excursionIntervals D k).length
  · rw [List.getElem?_eq_getElem hm]; simp only [hm, exists_true_left]; split_ifs <;> simp [*]
  · rw [List.getElem?_eq_none (not_lt.mp hm)]; simp [hm]

/-- Every excursion indicator takes values in `{0, 1}`. -/
theorem excursionIndicator_eq_zero_or_one {D : ℕ} (k : Fin (D + 1) → ℤ) (m : ℕ)
    (d : Fin (D + 1)) : excursionIndicator k m d = 0 ∨ excursionIndicator k m d = 1 := by
  unfold excursionIndicator; rcases (excursionIntervals D k)[m]? with _ | p <;>
    [left; (dsimp only; split_ifs <;> simp)]; rfl

/-- Distinct excursion indices have disjoint supports on `{0, ..., D}`. -/
theorem excursionIndicator_eq_zero_of_ne {D : ℕ} {k : Fin (D + 1) → ℤ} {m₁ m₂ : ℕ}
    {d : Fin (D + 1)} (hne : m₁ ≠ m₂) (h1 : excursionIndicator k m₁ d = 1) :
    excursionIndicator k m₂ d = 0 := by
  refine (excursionIndicator_eq_zero_or_one k m₂ d).elim id fun h2 ↦ False.elim ?_
  obtain ⟨hm1, _, _⟩ := (excursionIndicator_eq_one_iff k m₁ d).mp h1
  obtain ⟨hm2, _, _⟩ := (excursionIndicator_eq_one_iff k m₂ d).mp h2
  rcases lt_or_gt_of_ne hne with h12 | h21 <;>
    [have := excursionIntervals_getElem_le k h12 hm2;
     have := excursionIntervals_getElem_le k h21 hm1] <;> omega

/-- The lock flag `lockFlag k` is at most `1`. -/
theorem lockFlag_le_one {D : ℕ} (k : Fin (D + 1) → ℤ) : lockFlag k ≤ 1 := by
  unfold lockFlag; rcases (excursionIntervals D k).getLast? with _ | p <;>
    [simp; (dsimp only; split_ifs <;> omega)]

/-- The lock flag `lockFlag k` never exceeds `excursionCount k`. -/
theorem lockFlag_le_excursionCount {D : ℕ} (k : Fin (D + 1) → ℤ) :
    lockFlag k ≤ excursionCount k := by
  unfold lockFlag excursionCount; rcases h : (excursionIntervals D k).getLast? with _ | p
  · simp
  · have := List.length_pos_of_ne_nil (fun (hem : excursionIntervals D k = []) ↦ by simp [hem] at h)
    dsimp only; split_ifs <;> omega

/-- Characterization of `lockFlag k = 1` via the last excursion interval. -/
theorem lockFlag_eq_one_iff {D : ℕ} (k : Fin (D + 1) → ℤ) :
    lockFlag k = 1 ↔
      ∃ h : excursionIntervals D k ≠ [], ((excursionIntervals D k).getLast h).2 = D + 1 := by
  unfold lockFlag; cases h : (excursionIntervals D k).getLast? with
  | none => simp [List.getLast?_eq_none_iff.mp h]
  | some p =>
    have hne : excursionIntervals D k ≠ [] := fun hem ↦ by simp [hem] at h
    have hp : ∀ h' : excursionIntervals D k ≠ [], (excursionIntervals D k).getLast h' = p :=
      fun h' ↦ Option.some.inj ((List.getLast?_eq_some_getLast h').symm.trans h)
    dsimp only; simp_rw [hp]; split_ifs with heq <;> simp [hne, heq]

private theorem getElem_snd_eq_sentinel_iff {D : ℕ} {k : Fin (D + 1) → ℤ} {m : ℕ}
    (hm : m < excursionCount k) :
    ((excursionIntervals D k)[m]'hm).2 = D + 1 ↔ m ∉ flippableExcursions k := by
  have hlen : excursionCount k = (excursionIntervals D k).length := rfl
  rw [flippableExcursions, mem_range]; constructor
  · intro hr
    have hlast : m + 1 = excursionCount k := by
      by_contra hne; have hlt2 : m + 1 < excursionCount k := by omega
      have := excursionIntervals_getElem_le k (show m < m + 1 by omega) hlt2
      have hnext := excursionIntervals_getElem_isExcursion k hlt2
      have := hnext.1; have := hnext.2.1; omega
    have hlock : lockFlag k = 1 := (lockFlag_eq_one_iff k).mpr
      ⟨List.ne_nil_of_length_pos (by omega), by
        rw [List.getLast_eq_getElem]
        simp_rw [show (excursionIntervals D k).length - 1 = m by omega]; exact hr⟩
    omega
  · intro hnot; have hlock : lockFlag k = 1 := by have := lockFlag_le_one k; omega
    obtain ⟨hne, hrlast⟩ := (lockFlag_eq_one_iff k).mp hlock; rw [List.getLast_eq_getElem] at hrlast
    simp_rw [show (excursionIntervals D k).length - 1 = m by omega] at hrlast; exact hrlast

/-- Any `m ∈ flippableExcursions k` satisfies `m < excursionCount k` and `r_m ≤ D`. -/
theorem mem_flippableExcursions_spec {D : ℕ} {k : Fin (D + 1) → ℤ} {m : ℕ}
    (hm : m ∈ flippableExcursions k) :
    ∃ (hlt : m < excursionCount k), ((excursionIntervals D k)[m]'hlt).2 ≤ D := by
  have hlt : m < excursionCount k := by
    have := mem_range.mp hm; have := lockFlag_le_excursionCount k; omega
  have hbound : ((excursionIntervals D k)[m]'hlt).2 ≤ D + 1 :=
    (excursionIntervals_getElem_isExcursion k hlt).2.1
  have hne : ((excursionIntervals D k)[m]'hlt).2 ≠ D + 1 :=
    fun h ↦ (getElem_snd_eq_sentinel_iff hlt).mp h hm
  exact ⟨hlt, by omega⟩

/-! ### Flip Operator, Injectivity, Walk Validity, and Flip Family -/

/-- Flip operator $\mathscr{F}_A(\mathbf{k})$ negating entries in excursions indexed by `A`. -/
def flipSeq {D : ℕ} (A : Finset ℕ) (k : Fin (D + 1) → ℤ) (d : Fin (D + 1)) : ℤ :=
  k d - 2 * ∑ m ∈ A, k d * excursionIndicator k m d

/-- `flipSeq A k d` equals `-k d` when `d` lies inside some `m ∈ A`, and `k d` otherwise. -/
theorem flipSeq_apply {D : ℕ} (A : Finset ℕ) (k : Fin (D + 1) → ℤ) (d : Fin (D + 1)) :
    flipSeq A k d = if ∃ m ∈ A, excursionIndicator k m d = 1 then -k d else k d := by
  unfold flipSeq; rw [← mul_sum]; split_ifs with h
  · obtain ⟨m, hmA, hm1⟩ := h
    have hz : ∑ i ∈ A.erase m, excursionIndicator k i d = 0 := sum_eq_zero fun i hi ↦
      excursionIndicator_eq_zero_of_ne (ne_of_mem_erase hi).symm hm1
    rw [← add_sum_erase A _ hmA, hm1, hz, add_zero]; ring
  · push Not at h
    have hsum : ∑ i ∈ A, excursionIndicator k i d = 0 := sum_eq_zero fun i hi ↦
      (excursionIndicator_eq_zero_or_one k i d).resolve_right (h i hi)
    rw [hsum]; ring

/-- Flipping the empty index set fixes `k`. -/
@[simp] theorem flipSeq_empty {D : ℕ} (k : Fin (D + 1) → ℤ) : flipSeq ∅ k = k := by
  ext d; simp [flipSeq]

/-- Flipping never alters the initial position `k 0`. -/
@[simp] theorem flipSeq_zero {D : ℕ} (A : Finset ℕ) (k : Fin (D + 1) → ℤ) :
    flipSeq A k 0 = k 0 := by
  rw [flipSeq_apply]; split_ifs with h
  · obtain ⟨m, _, hm1⟩ := h; obtain ⟨_, hl, _⟩ := (excursionIndicator_eq_one_iff k m 0).mp hm1
    simp at hl
  · rfl

/-- Flipping a subset of `flippableExcursions k` preserves `k (Fin.last D)`. -/
theorem flipSeq_last {D : ℕ} {A : Finset ℕ} {k : Fin (D + 1) → ℤ}
    (hA : A ⊆ flippableExcursions k) : flipSeq A k (Fin.last D) = k (Fin.last D) := by
  rw [flipSeq_apply]; split_ifs with h
  · obtain ⟨m, hmA, hm1⟩ := h
    obtain ⟨_, _, hr⟩ := (excursionIndicator_eq_one_iff k m (Fin.last D)).mp hm1
    have hrD := (mem_flippableExcursions_spec (hA hmA)).2; simp only [Fin.val_last] at hr; omega
  · rfl

/-- Pointwise absolute values are preserved under `flipSeq`. -/
@[simp] theorem abs_flipSeq {D : ℕ} (A : Finset ℕ) (k : Fin (D + 1) → ℤ) (d : Fin (D + 1)) :
    |flipSeq A k d| = |k d| := by rw [flipSeq_apply]; split_ifs <;> simp

private theorem flipSeq_ne_of_sdiff {D : ℕ} {k : Fin (D + 1) → ℤ} {X Y : Finset ℕ}
    (hX : X ⊆ range (excursionCount k)) {m : ℕ} (hmX : m ∈ X) (hmY : m ∉ Y) :
    flipSeq X k ≠ flipSeq Y k := by
  intro heq; have hm : m < excursionCount k := mem_range.mp (hX hmX)
  have hex := excursionIntervals_getElem_isExcursion k hm
  let d : Fin (D + 1) :=
    ⟨((excursionIntervals D k)[m]'hm).1 + 1, by have := hex.1; have := hex.2.1; omega⟩
  have hpos : 0 < k d := hex.2.2.2.2 d.1 (Nat.lt_succ_iff.mp d.2) (Nat.lt_succ_self _) hex.1
  have hind : excursionIndicator k m d = 1 :=
    (excursionIndicator_eq_one_iff k m d).mpr ⟨hm, Nat.lt_succ_self _, hex.1⟩
  have hcon := congrFun heq d; rw [flipSeq_apply, flipSeq_apply] at hcon
  split_ifs at hcon with h1 h2
  · obtain ⟨m', hm'Y, _⟩ := h2
    have := excursionIndicator_eq_zero_of_ne (m₁ := m) (m₂ := m') (fun h ↦ hmY (h ▸ hm'Y)) hind
    omega
  · omega
  all_goals exact absurd ⟨m, hmX, hind⟩ h1

/-- `A ↦ flipSeq A k` is injective on `Finset.powerset (flippableExcursions k)`. -/
theorem flipSeq_injOn {D : ℕ} (k : Fin (D + 1) → ℤ) :
    Set.InjOn (fun A ↦ flipSeq A k) (flippableExcursions k).powerset := by
  intro A hA B hB hAB; rw [mem_coe, mem_powerset] at hA hB
  have hsub := range_mono (Nat.sub_le (excursionCount k) (lockFlag k))
  by_contra hne
  have hdiff : (∃ m ∈ A, m ∉ B) ∨ (∃ m ∈ B, m ∉ A) := by
    by_contra hboth; push Not at hboth; exact hne (Subset.antisymm hboth.1 hboth.2)
  rcases hdiff with ⟨m, hmA, hmB⟩ | ⟨m, hmB, hmA⟩ <;>
    [exact flipSeq_ne_of_sdiff (hA.trans hsub) hmA hmB hAB;
     exact flipSeq_ne_of_sdiff (hB.trans hsub) hmB hmA hAB.symm]

/-- `A ↦ flipSeq A k` is injective on the subtype `{ A // A ⊆ flippableExcursions k }`. -/
theorem flipSeq_injective {D : ℕ} (k : Fin (D + 1) → ℤ) :
    Function.Injective fun A : { A : Finset ℕ // A ⊆ flippableExcursions k } ↦ flipSeq A.1 k :=
  fun A B hAB ↦ Subtype.ext (flipSeq_injOn k (mem_powerset.mpr A.2) (mem_powerset.mpr B.2) hAB)

private theorem step_boundary_abs_le {D : ℕ} {k : Fin (D + 1) → ℤ}
    (hstep : ∀ d : Fin D, |k d.succ - k d.castSucc| ≤ 1) {d : Fin D} {m : ℕ}
    (h0 : excursionIndicator k m d.castSucc = 0) (h1 : excursionIndicator k m d.succ = 1) :
    |-k d.succ - k d.castSucc| ≤ 1 := by
  obtain ⟨hm, hl, hr⟩ := (excursionIndicator_eq_one_iff k m d.succ).mp h1
  have hex := excursionIntervals_getElem_isExcursion k hm
  have hd_eq : d.castSucc.1 = ((excursionIntervals D k)[m]'hm).1 := by
    by_contra hne; simp only [Fin.val_castSucc, Fin.val_succ] at hl hr hne
    have := (excursionIndicator_eq_one_iff k m d.castSucc).mpr ⟨hm, by simp; omega, by simp; omega⟩
    omega
  have hkd0 : k d.castSucc = 0 :=
    (Fin.ext hd_eq : d.castSucc = ⟨_, Nat.lt_succ_of_le hex.2.2.1.1⟩) ▸ hex.2.2.1.2
  rw [hkd0, sub_zero, abs_neg]; simpa [hkd0] using hstep d

private theorem step_right_boundary_abs_le {D : ℕ} {k : Fin (D + 1) → ℤ}
    (hstep : ∀ d : Fin D, |k d.succ - k d.castSucc| ≤ 1) {d : Fin D} {m : ℕ}
    (h0 : excursionIndicator k m d.castSucc = 1) (h1 : excursionIndicator k m d.succ = 0) :
    |k d.succ - -k d.castSucc| ≤ 1 := by
  obtain ⟨hm, hl, hr⟩ := (excursionIndicator_eq_one_iff k m d.castSucc).mp h0
  have hex := excursionIntervals_getElem_isExcursion k hm
  have hd_eq : d.succ.1 = ((excursionIntervals D k)[m]'hm).2 := by
    by_contra hne; simp only [Fin.val_castSucc, Fin.val_succ] at hl hr hne
    have := (excursionIndicator_eq_one_iff k m d.succ).mpr ⟨hm, by simp; omega, by simp; omega⟩
    omega
  have hrD : ((excursionIntervals D k)[m]'hm).2 ≤ D := by have := d.succ.2; omega
  have hkd1 : k d.succ = 0 :=
    (Fin.ext hd_eq : d.succ = ⟨_, Nat.lt_succ_of_le hrD⟩) ▸ hex.2.2.2.1 hrD
  have hs := hstep d; rw [hkd1, zero_sub, abs_neg] at hs; rwa [hkd1, zero_sub, neg_neg]

/-- Every step increment of `flipSeq A p.posProj` lies in `{-1, 0, 1}`. -/
theorem flipSeq_step_abs_le {D : ℕ} (p : TrinomialWalk D) (A : Finset ℕ) (d : Fin D) :
    |flipSeq A p.posProj d.succ - flipSeq A p.posProj d.castSucc| ≤ 1 := by
  rw [flipSeq_apply, flipSeq_apply]; split_ifs with h1 h0 h0
  · rw [show -p.posProj d.succ - -p.posProj d.castSucc =
      -(p.posProj d.succ - p.posProj d.castSucc) by ring, abs_neg]; exact p.posProj_step_abs_le d
  · obtain ⟨m, hmA, hm1⟩ := h1
    exact step_boundary_abs_le p.posProj_step_abs_le
      ((excursionIndicator_eq_zero_or_one p.posProj m d.castSucc).resolve_right
        fun ho ↦ h0 ⟨m, hmA, ho⟩) hm1
  · obtain ⟨m, hmA, hm0⟩ := h0
    exact step_right_boundary_abs_le p.posProj_step_abs_le hm0
      ((excursionIndicator_eq_zero_or_one p.posProj m d.succ).resolve_right
        fun ho ↦ h1 ⟨m, hmA, ho⟩)
  · exact p.posProj_step_abs_le d

/-- The depth-`D` trinomial walk obtained by applying `flipSeq A` to `p.posProj`. -/
def flipWalk {D : ℕ} (p : TrinomialWalk D) (A : Finset ℕ) : TrinomialWalk D :=
  (TrinomialWalk.walkEquivPosSeq D).symm
    ⟨flipSeq A p.posProj, by rw [flipSeq_zero, p.posProj_zero], flipSeq_step_abs_le p A⟩

/-- Position sequence of `flipWalk p A` is `flipSeq A p.posProj`. -/
@[simp] theorem posProj_flipWalk {D : ℕ} (p : TrinomialWalk D) (A : Finset ℕ)
    (d : Fin (D + 1)) : (flipWalk p A).posProj d = flipSeq A p.posProj d :=
  TrinomialWalk.walkEquivPosSeq_symm_posProj _ d

/-- Flipping no excursions returns the original walk `p`. -/
@[simp] theorem flipWalk_empty {D : ℕ} (p : TrinomialWalk D) : flipWalk p ∅ = p := by
  apply TrinomialWalk.posProj_injective; ext d; simp

/-- Flipping a subset of `flippableExcursions p.posProj` preserves `p.endPos`. -/
theorem endPos_flipWalk {D : ℕ} {p : TrinomialWalk D} {A : Finset ℕ}
    (hA : A ⊆ flippableExcursions p.posProj) : (flipWalk p A).endPos = p.endPos := by
  rw [← TrinomialWalk.posProj_last, posProj_flipWalk, flipSeq_last hA, TrinomialWalk.posProj_last]

/-- Flipping `A ⊆ flippableExcursions p.posProj` keeps `p ∈ PosWalksAt D kStar` in `WalksAt`. -/
theorem flipWalk_mem_WalksAt {D : ℕ} {kStar : ℤ} {p : TrinomialWalk D}
    (hp : p ∈ PosWalksAt D kStar) {A : Finset ℕ} (hA : A ⊆ flippableExcursions p.posProj) :
    flipWalk p A ∈ WalksAt D kStar := by
  rw [mem_PosWalksAt] at hp; exact mem_WalksAt.mpr ((endPos_flipWalk hA).trans hp.1)

/-- Full flip family $\mathscr{F}(\pi(\mathbf{p}))$ generated by `flippableExcursions p.posProj`. -/
def flipWalkFamily {D : ℕ} (p : TrinomialWalk D) : Finset (TrinomialWalk D) :=
  (flippableExcursions p.posProj).powerset.image (flipWalk p)

/-- Characterization of membership in `flipWalkFamily p`. -/
theorem mem_flipWalkFamily_iff {D : ℕ} {p q : TrinomialWalk D} :
    q ∈ flipWalkFamily p ↔ ∃ A ⊆ flippableExcursions p.posProj, flipWalk p A = q := by
  simp [flipWalkFamily]

/-- Every walk `p` belongs to its own flip family via `A = ∅`. -/
theorem mem_flipWalkFamily_self {D : ℕ} (p : TrinomialWalk D) : p ∈ flipWalkFamily p :=
  mem_flipWalkFamily_iff.mpr ⟨∅, empty_subset _, flipWalk_empty p⟩

/-- Cardinality of `flipWalkFamily p` is `2 ^ (excursionCount p.posProj - lockFlag p.posProj)`. -/
theorem card_flipWalkFamily {D : ℕ} (p : TrinomialWalk D) :
    (flipWalkFamily p).card = 2 ^ (excursionCount p.posProj - lockFlag p.posProj) := by
  rw [flipWalkFamily, card_image_of_injOn fun A hA B hB hAB ↦ flipSeq_injOn p.posProj hA hB
    (by ext d; simpa using congrArg (fun w ↦ w.posProj d) hAB),
    card_powerset, flippableExcursions, card_range]

/-- Size of `flipWalkFamily p \ {p}`: `2 ^ (excursionCount p.posProj - lockFlag p.posProj) - 1`. -/
theorem card_flipWalkFamily_sdiff_singleton {D : ℕ} (p : TrinomialWalk D) :
    (flipWalkFamily p \ {p}).card = 2 ^ (excursionCount p.posProj - lockFlag p.posProj) - 1 := by
  rw [← erase_eq, card_erase_of_mem (mem_flipWalkFamily_self p), card_flipWalkFamily]

/-! ### Flip Representation Theorem -/

/-- Nonnegative walk `|π(q)|` obtained by coordinatewise absolute value of `q.posProj`. -/
def absWalk {D : ℕ} (q : TrinomialWalk D) : TrinomialWalk D :=
  (TrinomialWalk.walkEquivPosSeq D).symm ⟨fun d ↦ |q.posProj d|, by simp,
    fun d ↦ (abs_abs_sub_abs_le_abs_sub _ _).trans (q.posProj_step_abs_le d)⟩

/-- Position sequence of `absWalk q` is `|q.posProj ·|`. -/
@[simp] theorem posProj_absWalk {D : ℕ} (q : TrinomialWalk D) (d : Fin (D + 1)) :
    (absWalk q).posProj d = |q.posProj d| := TrinomialWalk.walkEquivPosSeq_symm_posProj _ d

/-- Terminal position of `absWalk q` is `|q.endPos|`. -/
@[simp] theorem endPos_absWalk {D : ℕ} (q : TrinomialWalk D) : (absWalk q).endPos = |q.endPos| := by
  rw [← TrinomialWalk.posProj_last, posProj_absWalk, TrinomialWalk.posProj_last]

/-- Taking the absolute walk recovers `p` from `flipWalk p A` whenever `p` is nonnegative. -/
theorem absWalk_flipWalk {D : ℕ} {p : TrinomialWalk D} (hp : ∀ d, 0 ≤ p.posProj d)
    (A : Finset ℕ) : absWalk (flipWalk p A) = p := by
  apply TrinomialWalk.posProj_injective; ext d
  rw [posProj_absWalk, posProj_flipWalk, abs_flipSeq, abs_of_nonneg (hp d)]

/-- Set of flippable excursion indices of `absWalk q` on which `q` takes negative values. -/
def negExcursionSet {D : ℕ} (q : TrinomialWalk D) : Finset ℕ :=
  (flippableExcursions (absWalk q).posProj).filter fun m ↦
    (match (excursionIntervals D (absWalk q).posProj)[m]? with
    | some p => if hl : p.1 + 1 < D + 1 then decide (q.posProj ⟨p.1 + 1, hl⟩ < 0) else false
    | none => false) = true

/-- `negExcursionSet q` is a subset of `flippableExcursions (absWalk q).posProj`. -/
theorem negExcursionSet_subset {D : ℕ} (q : TrinomialWalk D) :
    negExcursionSet q ⊆ flippableExcursions (absWalk q).posProj := filter_subset _ _

private theorem posProj_sign_const_step {D : ℕ} (q : TrinomialWalk D) (l r : ℕ)
    (hnz : ∀ j : Fin (D + 1), l < j.1 → j.1 < r → q.posProj j ≠ 0) :
    ∀ n (a b : Fin (D + 1)), a.1 ≤ b.1 → b.1 - a.1 = n →
      l < a.1 → b.1 < r → (0 < q.posProj a ↔ 0 < q.posProj b)
  | 0, a, b, _, _, _, _ => by obtain rfl : a = b := Fin.ext (by omega); rfl
  | n + 1, a, b, hab, hsub, hla, hbr => by
    have haD : a.1 < D := by have := b.2; omega
    let a' : Fin (D + 1) := ⟨a.1 + 1, Nat.succ_lt_succ haD⟩
    have hstep : |q.posProj a' - q.posProj a| ≤ 1 := by
      simpa [a'] using q.posProj_step_abs_le ⟨a.1, haD⟩
    have := hnz a hla (by omega); have := hnz a' (by simp [a']; omega) (by simp [a']; omega)
    exact (show 0 < q.posProj a ↔ 0 < q.posProj a' by rw [abs_le] at hstep; omega).trans
      (posProj_sign_const_step q l r hnz n a' b (by simp [a']; omega) (by simp [a']; omega)
        (by simp [a']; omega) hbr)

private theorem posProj_sign_const_on_interval {D : ℕ} (q : TrinomialWalk D) (l r : ℕ)
    (hnz : ∀ j : Fin (D + 1), l < j.1 → j.1 < r → q.posProj j ≠ 0)
    {a b : Fin (D + 1)} (ha : l < a.1 ∧ a.1 < r) (hb : l < b.1 ∧ b.1 < r) :
    0 < q.posProj a ↔ 0 < q.posProj b :=
  (le_total a.1 b.1).elim
    (fun h ↦ posProj_sign_const_step q l r hnz (b.1 - a.1) a b h rfl ha.1 hb.2)
    (fun h ↦ (posProj_sign_const_step q l r hnz (a.1 - b.1) b a h rfl hb.1 ha.2).symm)

/-- Any walk `q` with `0 ≤ q.endPos` equals `flipWalk (absWalk q) (negExcursionSet q)`. -/
theorem flipWalk_absWalk_negExcursionSet {D : ℕ} {q : TrinomialWalk D} (hq : 0 ≤ q.endPos) :
    flipWalk (absWalk q) (negExcursionSet q) = q := by
  apply TrinomialWalk.posProj_injective; ext d; rw [posProj_flipWalk, flipSeq_apply]
  by_cases hqd : q.posProj d = 0
  · split_ifs <;> simp [hqd]
  · have hpos : 0 < (absWalk q).posProj d := by rw [posProj_absWalk]; exact abs_pos.mpr hqd
    obtain ⟨m, hm, hld, hdr⟩ := exists_excursionInterval_of_pos
      (absWalk q).posProj_zero (fun j ↦ by simp) hpos
    have hex := excursionIntervals_getElem_isExcursion (absWalk q).posProj hm
    let l := ((excursionIntervals D (absWalk q).posProj)[m]'hm).1
    let r := ((excursionIntervals D (absWalk q).posProj)[m]'hm).2
    have hnz : ∀ j : Fin (D + 1), l < j.1 → j.1 < r → q.posProj j ≠ 0 := fun j hlj hjr hj0 ↦ by
      have := hex.2.2.2.2 j.1 (Nat.lt_succ_iff.mp j.2) hlj hjr; simp_all
    have hl1 : l + 1 < D + 1 := by have := hex.1; have := hex.2.1; omega
    let d1 : Fin (D + 1) := ⟨l + 1, hl1⟩
    have hsame := posProj_sign_const_on_interval q l r hnz (b := d1) ⟨hld, hdr⟩
      ⟨Nat.lt_succ_self l, hex.1⟩
    have hind : excursionIndicator (absWalk q).posProj m d = 1 :=
      (excursionIndicator_eq_one_iff (absWalk q).posProj m d).mpr ⟨hm, hld, hdr⟩
    by_cases hneg : q.posProj d < 0
    · have hrD : r ≤ D := by
        by_contra hgt; have hr_eq : r = D + 1 := by have := hex.2.1; omega
        have hlast : l < (Fin.last D).1 ∧ (Fin.last D).1 < r := by
          simp only [Fin.val_last, hr_eq]; exact ⟨by omega, Nat.lt_succ_self D⟩
        have h1 := posProj_sign_const_on_interval q l r hnz ⟨hld, hdr⟩ hlast
        have h2 := hnz (Fin.last D) hlast.1 hlast.2; rw [TrinomialWalk.posProj_last] at h1 h2; omega
      have hm_fl : m ∈ flippableExcursions (absWalk q).posProj := by
        by_contra hnot; have := (getElem_snd_eq_sentinel_iff hm).mpr hnot; omega
      have hm_mem : m ∈ negExcursionSet q := by
        rw [negExcursionSet, mem_filter, List.getElem?_eq_getElem hm]
        refine ⟨hm_fl, ?_⟩; dsimp only; rw [dite_eq_left_of_eq_true (eq_true hl1)]
        have := hnz d1 (Nat.lt_succ_self l) hex.1; simpa [d1] using show q.posProj d1 < 0 by omega
      split_ifs with h
      · rw [posProj_absWalk, abs_of_neg hneg, neg_neg]
      · exact absurd ⟨m, hm_mem, hind⟩ h
    · have hqd_pos : 0 < q.posProj d := by omega
      split_ifs with h
      · exfalso; obtain ⟨m', hm', _⟩ := h; rcases eq_or_ne m m' with rfl | hne
        · rw [negExcursionSet, mem_filter, List.getElem?_eq_getElem hm] at hm'
          dsimp only at hm'; rw [dite_eq_left_of_eq_true (eq_true hl1), decide_eq_true_eq] at hm'
          exact absurd (hsame.mp hqd_pos) (not_lt.mpr hm'.2.le)
        · have := excursionIndicator_eq_zero_of_ne hne hind; omega
      · rw [posProj_absWalk, abs_of_pos hqd_pos]

/-- Flip families of distinct nonnegative walks `p ≠ q` are disjoint. -/
theorem flipWalkFamily_disjoint {D : ℕ} {kStar : ℤ} {p q : TrinomialWalk D}
    (hp : p ∈ PosWalksAt D kStar) (hq : q ∈ PosWalksAt D kStar) (hpq : p ≠ q) :
    Disjoint (flipWalkFamily p) (flipWalkFamily q) := by
  rw [disjoint_left]; intro w hwp hwq
  obtain ⟨A, _, rfl⟩ := mem_flipWalkFamily_iff.mp hwp
  obtain ⟨B, _, hB⟩ := mem_flipWalkFamily_iff.mp hwq
  rw [mem_PosWalksAt] at hp hq
  have hp' := absWalk_flipWalk hp.2 A; rw [← hB] at hp'
  exact hpq (hp'.symm.trans (absWalk_flipWalk hq.2 B))

/-- For `0 ≤ kStar`, `WalksAt D kStar` is the biUnion of `flipWalkFamily` over `PosWalksAt`. -/
theorem WalksAt_eq_biUnion_flipWalkFamily {D : ℕ} {kStar : ℤ} (hk : 0 ≤ kStar) :
    WalksAt D kStar = (PosWalksAt D kStar).biUnion flipWalkFamily := by
  ext q; rw [mem_biUnion, mem_WalksAt]; constructor
  · exact fun hq ↦ ⟨absWalk q, mem_PosWalksAt.mpr ⟨by rw [endPos_absWalk, hq, abs_of_nonneg hk],
      fun _ ↦ by simp⟩, mem_flipWalkFamily_iff.mpr ⟨negExcursionSet q, negExcursionSet_subset q,
      flipWalk_absWalk_negExcursionSet (hq ▸ hk)⟩⟩
  · rintro ⟨p, hp, hq⟩; obtain ⟨A, hA, rfl⟩ := mem_flipWalkFamily_iff.mp hq
    exact mem_WalksAt.mp (flipWalk_mem_WalksAt hp hA)

private theorem sigma_subtype_ext {α : Type*} {P : α → Finset ℕ} {a₁ a₂ : α} (ha : a₁ = a₂)
    {b₁ : { B : Finset ℕ // B ⊆ P a₁ }} {b₂ : { B : Finset ℕ // B ⊆ P a₂ }} (hb : b₁.1 = b₂.1) :
    (⟨a₁, b₁⟩ : (a : α) × { B : Finset ℕ // B ⊆ P a }) = ⟨a₂, b₂⟩ := by
  subst ha; congr 1; exact Subtype.ext hb

/-- Explicit bijection between
`(p : PosWalksAt D kStar) × { A : Finset ℕ // A ⊆ flippableExcursions p.1.posProj }`
and `WalksAt D kStar` for `0 ≤ kStar`. -/
noncomputable def flipWalkEquiv {D : ℕ} {kStar : ℤ} (hk : 0 ≤ kStar) :
    (p : PosWalksAt D kStar) × { A : Finset ℕ // A ⊆ flippableExcursions p.1.posProj } ≃
      WalksAt D kStar where
  toFun x := ⟨flipWalk x.1.1 x.2.1, flipWalk_mem_WalksAt x.1.2 x.2.2⟩
  invFun q :=
    ⟨⟨absWalk q.1, mem_PosWalksAt.mpr
      ⟨by rw [endPos_absWalk, mem_WalksAt.mp q.2, abs_of_nonneg hk], fun _ ↦ by simp⟩⟩,
     ⟨negExcursionSet q.1, negExcursionSet_subset q.1⟩⟩
  left_inv x := by
    rcases x with ⟨⟨p, hp⟩, ⟨A, hA⟩⟩
    have habs : absWalk (flipWalk p A) = p := absWalk_flipWalk (mem_PosWalksAt.mp hp).2 A
    have heq := flipWalk_absWalk_negExcursionSet (q := flipWalk p A)
      (by rw [endPos_flipWalk hA, (mem_PosWalksAt.mp hp).1]; exact hk)
    rw [habs] at heq
    exact sigma_subtype_ext (P := fun r : PosWalksAt D kStar ↦ flippableExcursions r.1.posProj)
      (Subtype.ext habs) (flipSeq_injOn p.posProj
        (mem_powerset.mpr (by simpa [habs] using negExcursionSet_subset (flipWalk p A)))
        (mem_powerset.mpr hA) (by ext d; simpa using congrArg (fun w ↦ w.posProj d) heq))
  right_inv q :=
    Subtype.ext (flipWalk_absWalk_negExcursionSet (by rw [mem_WalksAt.mp q.2]; exact hk))

/-- Size of `WalksAt D kStar` (`0 ≤ kStar`) as the sum of flip-family sizes over `PosWalksAt`. -/
theorem card_WalksAt_eq_sum_flip {D : ℕ} {kStar : ℤ} (hk : 0 ≤ kStar) :
    (WalksAt D kStar).card =
      ∑ p ∈ PosWalksAt D kStar, 2 ^ (excursionCount p.posProj - lockFlag p.posProj) := by
  rw [WalksAt_eq_biUnion_flipWalkFamily hk,
    card_biUnion (fun p hp q hq hpq ↦ flipWalkFamily_disjoint hp hq hpq)]
  exact sum_congr rfl fun p _ ↦ card_flipWalkFamily p

/-- For `kStar < 0`, `WalksAt D kStar` is the biUnion of reflected flip families over
`PosWalksAt D (-kStar)`. -/
theorem WalksAt_eq_biUnion_reflect_flipWalkFamily {D : ℕ} {kStar : ℤ} (hk : kStar < 0) :
    WalksAt D kStar = (PosWalksAt D (-kStar)).biUnion
      (fun p ↦ (flipWalkFamily p).image TrinomialWalk.reflect) := by
  ext q; rw [mem_biUnion, mem_WalksAt]; have hneg : 0 ≤ -kStar := by omega
  refine ⟨fun hq ↦ ?_, ?_⟩
  · have hqref : q.reflect ∈ WalksAt D (-kStar) := by
      rw [mem_WalksAt, TrinomialWalk.endPos_reflect, hq]
    rw [WalksAt_eq_biUnion_flipWalkFamily hneg, mem_biUnion] at hqref
    obtain ⟨p, hp, hmem⟩ := hqref; exact ⟨p, hp, mem_image.mpr ⟨q.reflect, hmem, q.reflect_reflect⟩⟩
  · rintro ⟨p, hp, hq⟩; obtain ⟨w, hw, rfl⟩ := mem_image.mp hq
    have hw_mem : w ∈ WalksAt D (-kStar) :=
      (WalksAt_eq_biUnion_flipWalkFamily hneg).symm ▸ mem_biUnion.mpr ⟨p, hp, hw⟩
    rw [TrinomialWalk.endPos_reflect, mem_WalksAt.mp hw_mem, neg_neg]

/-- Reflected flip families of distinct walks `p ≠ q` in `PosWalksAt D (-kStar)` are disjoint. -/
theorem reflect_flipWalkFamily_disjoint {D : ℕ} {kStar : ℤ} {p q : TrinomialWalk D}
    (hp : p ∈ PosWalksAt D (-kStar)) (hq : q ∈ PosWalksAt D (-kStar)) (hpq : p ≠ q) :
    Disjoint ((flipWalkFamily p).image TrinomialWalk.reflect)
      ((flipWalkFamily q).image TrinomialWalk.reflect) := by
  rw [disjoint_left]; intro w hwp hwq
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hwp; obtain ⟨v, hv, huv⟩ := mem_image.mp hwq
  exact disjoint_left.mp (flipWalkFamily_disjoint hp hq hpq) hu
    ((Function.Involutive.injective TrinomialWalk.reflect_reflect huv.symm) ▸ hv)

/-- Size of `WalksAt D kStar` (`kStar < 0`) as the sum of flip-family sizes over
`PosWalksAt D (-kStar)`. -/
theorem card_WalksAt_eq_sum_flip_of_neg {D : ℕ} {kStar : ℤ} (hk : kStar < 0) :
    (WalksAt D kStar).card =
      ∑ p ∈ PosWalksAt D (-kStar), 2 ^ (excursionCount p.posProj - lockFlag p.posProj) := by
  rw [WalksAt_eq_biUnion_reflect_flipWalkFamily hk,
    card_biUnion (fun p hp q hq hpq ↦ reflect_flipWalkFamily_disjoint hp hq hpq)]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [card_image_of_injective _ (Function.Involutive.injective TrinomialWalk.reflect_reflect),
    card_flipWalkFamily]

/-! ### Motivating Example (`D = 9, kStar = 2`) -/

/-- Base position sequence `(0, 1, 2, 1, 0, 1, 0, 0, 1, 2)` for `D = 9, kStar = 2`. -/
def exampleExcursionSeq (d : Fin (9 + 1)) : ℤ :=
  (#[0, 1, 2, 1, 0, 1, 0, 0, 1, 2] : Array ℤ)[d.1]'d.isLt

/-- Base nonnegative walk for `D = 9, kStar = 2` with position sequence `exampleExcursionSeq`. -/
def exampleExcursionWalk : TrinomialWalk 9 :=
  (TrinomialWalk.walkEquivPosSeq 9).symm ⟨exampleExcursionSeq, rfl, by decide⟩

/-- Position projection of `exampleExcursionWalk` agrees with `exampleExcursionSeq`. -/
@[simp] theorem posProj_exampleExcursionWalk (d : Fin (9 + 1)) :
    exampleExcursionWalk.posProj d = exampleExcursionSeq d :=
  TrinomialWalk.walkEquivPosSeq_symm_posProj _ d

/-- `exampleExcursionWalk` belongs to `PosWalksAt 9 2`. -/
theorem exampleExcursionWalk_mem : exampleExcursionWalk ∈ PosWalksAt 9 2 := by
  rw [mem_PosWalksAt]; refine ⟨?_, fun d ↦ ?_⟩
  · rw [← TrinomialWalk.posProj_last, posProj_exampleExcursionWalk]; decide
  · rw [posProj_exampleExcursionWalk]; revert d; decide

/-- Excursion intervals, `ν = 3`, `ε = 1`, and flip-family size `4` for `exampleExcursionWalk`. -/
theorem exampleExcursion_invariants :
    excursionIntervals 9 exampleExcursionWalk.posProj = [(0, 4), (4, 6), (7, 10)] ∧
      excursionCount exampleExcursionWalk.posProj = 3 ∧
      lockFlag exampleExcursionWalk.posProj = 1 ∧
      (flipWalkFamily exampleExcursionWalk).card = 4 := by
  have hproj : exampleExcursionWalk.posProj = exampleExcursionSeq :=
    funext posProj_exampleExcursionWalk
  have hex : excursionIntervals 9 exampleExcursionSeq = [(0, 4), (4, 6), (7, 10)] := rfl
  rw [card_flipWalkFamily, hproj, excursionCount, lockFlag, hex]; exact ⟨rfl, rfl, rfl, rfl⟩

/-- Explicit enumeration of the 4 flipped walks in `flipWalkFamily exampleExcursionWalk`. -/
theorem exampleFlippedWalks_spec :
    (∀ d : Fin (9 + 1), (flipWalk exampleExcursionWalk {0}).posProj d =
      (#[0, -1, -2, -1, 0, 1, 0, 0, 1, 2] : Array ℤ)[d.1]'d.isLt) ∧
    (∀ d : Fin (9 + 1), (flipWalk exampleExcursionWalk {1}).posProj d =
      (#[0, 1, 2, 1, 0, -1, 0, 0, 1, 2] : Array ℤ)[d.1]'d.isLt) ∧
    (∀ d : Fin (9 + 1), (flipWalk exampleExcursionWalk ∅).posProj d =
      (#[0, 1, 2, 1, 0, 1, 0, 0, 1, 2] : Array ℤ)[d.1]'d.isLt) ∧
    (∀ d : Fin (9 + 1), (flipWalk exampleExcursionWalk {0, 1}).posProj d =
      (#[0, -1, -2, -1, 0, -1, 0, 0, 1, 2] : Array ℤ)[d.1]'d.isLt) ∧
    flipWalkFamily exampleExcursionWalk =
      {flipWalk exampleExcursionWalk {0}, flipWalk exampleExcursionWalk {1},
        exampleExcursionWalk, flipWalk exampleExcursionWalk {0, 1}} := by
  have hproj : exampleExcursionWalk.posProj = exampleExcursionSeq :=
    funext posProj_exampleExcursionWalk
  have hex : excursionIntervals 9 exampleExcursionSeq = [(0, 4), (4, 6), (7, 10)] := rfl
  refine ⟨?_, ?_, fun d ↦ by rw [posProj_flipWalk, hproj, flipSeq_empty]; rfl, ?_, ?_⟩
  all_goals try {
    intro d; rw [posProj_flipWalk, hproj]; simp only [flipSeq, excursionIndicator, hex]
    revert d; decide
  }
  have hfl : flippableExcursions exampleExcursionWalk.posProj = {0, 1} := by
    rw [flippableExcursions, hproj, excursionCount, lockFlag, hex]; rfl
  have hpow : ({0, 1} : Finset ℕ).powerset = {∅, {0}, {1}, {0, 1}} := by decide
  ext w; simp only [flipWalkFamily, mem_image, hfl, hpow, mem_insert, mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨A, rfl | rfl | rfl | rfl, rfl⟩ <;> simp [flipWalk_empty]
  · rintro (rfl | rfl | rfl | rfl) <;>
      [exact ⟨{0}, Or.inr (Or.inl rfl), rfl⟩; exact ⟨{1}, Or.inr (Or.inr (Or.inl rfl)), rfl⟩;
       exact ⟨∅, Or.inl rfl, flipWalk_empty _⟩; exact ⟨{0, 1}, Or.inr (Or.inr (Or.inr rfl)), rfl⟩]

end Papers.arxiv_2510_02727

end
