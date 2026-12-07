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
public import Papers.arxiv_2510_02727.RawDFS

import Mathlib.Tactic

/-!
# Recursion-Free Enumeration of Nonnegative Raw Paths

Formalizes the recursion-free descending lexicographic enumeration of nonnegative trinomial
paths in `arXiv:2510.02727v2` (`main_elsarticle.tex`):

- Maximal nonnegative seed `initPosSeq` and agreement with `highestPosSeq`.
- Tick-down search `computeTickDown` and suffix sweep `tickStepSeq` computing the immediate
  lexicographic predecessor in `PosWalksAt D kStar`, terminating iff `p = lowestPosPath D kStar hk`.
- Terminating computable generator `recursionFreeGen` with exact membership, no duplicates,
  strict descending `pathPrec` order, exact cardinality `(PosWalksAt D kStar).card`, and exact list
  equality with the descending nonnegative filter of `genCombDFS D kStar`.
- Horizontal stay-step count `staySteps_highestPosPath` of the maximal seed (`∈ {0, 1}`).

## Main declarations

- `initPosSeq`, `initPosSeq_eq_highestPosSeq`
- `computeTickDown`, `computeTickDown_eq_zero_iff`
- `tickStepSeq`, `tickStepSeq_valid`, `tickStepSeq_spec`
- `recursionFreeGen`, `mem_recursionFreeGen_iff`, `recursionFreeGen_sorted`,
  `recursionFreeGen_nodup`, `recursionFreeGen_length`, `recursionFreeGen_eq_reverse_filter_dfs`
- `staySteps_highestPosPath`, `staySteps_highestPosPath_eq_zero_or_one`

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2510_02727

/-! ### Maximal Nonnegative Seed and Tick-Down Predecessor -/

/-- Initialize the maximal nonnegative position sequence $k_d = \min(d, k^* + D - d)$. -/
def initPosSeq (D : ℕ) (kStar : ℤ) (d : Fin (D + 1)) : ℤ :=
  min (d.1 : ℤ) (kStar + (D : ℤ) - d.1)

/-- `initPosSeq` coincides with `highestPosSeq`. -/
theorem initPosSeq_eq_highestPosSeq (D : ℕ) (kStar : ℤ) :
    initPosSeq D kStar = highestPosSeq D kStar := rfl

/-- `posProj` of `highestPosPath D kStar h0` equals `initPosSeq D kStar`. -/
theorem posProj_highestPosPath_eq_initPosSeq {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar) :
    (highestPosPath D kStar h0).posProj = initPosSeq D kStar := by
  ext d
  exact posProj_highestPosPath h0 d

/-- Initial value of `initPosSeq` at depth `0` is `0` when `0 ≤ kStar`. -/
theorem initPosSeq_zero {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar) :
    initPosSeq D kStar 0 = 0 := by
  simp [initPosSeq]; omega

/-- Terminal value of `initPosSeq` at depth `D` is `kStar` when `kStar ≤ D`. -/
theorem initPosSeq_last {D : ℕ} {kStar : ℤ} (hk : kStar ≤ D) :
    initPosSeq D kStar (Fin.last D) = kStar := by
  simp [initPosSeq]; omega

/-- `initPosSeq` is pointwise nonnegative whenever `0 ≤ kStar`. -/
theorem initPosSeq_nonneg {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar) (d : Fin (D + 1)) :
    0 ≤ initPosSeq D kStar d := by
  simp [initPosSeq]; omega

/-- Consecutive positions in `initPosSeq` differ by at most `1`. -/
theorem initPosSeq_step {D : ℕ} {kStar : ℤ} (d : Fin D) :
    |initPosSeq D kStar d.succ - initPosSeq D kStar d.castSucc| ≤ 1 := by
  rw [abs_le]
  simp only [initPosSeq, Fin.val_succ, Fin.val_castSucc]
  omega

/-- Descending search helper scanning `j, j - 1, ..., 1` below `D` for tick-down feasibility. -/
def computeTickDownAux (D : ℕ) (kStar : ℤ) (k : Fin (D + 1) → ℤ) : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
    if hj : j + 1 < D then
      if k ⟨j + 1, by omega⟩ >
          max 0 (max (k ⟨j, by omega⟩ - 1) (kStar - ((D : ℤ) - ((j + 1 : ℕ) : ℤ)))) then
        j + 1
      else computeTickDownAux D kStar k j
    else computeTickDownAux D kStar k j

/-- Return the largest internal depth `j ∈ {1, ..., D - 1}` where
`k_j > max 0 (max (k_{j - 1} - 1) (kStar - (D - j)))`, or `0` if none exists. -/
def computeTickDown (D : ℕ) (kStar : ℤ) (k : Fin (D + 1) → ℤ) : ℕ :=
  computeTickDownAux D kStar k (D - 1)

private theorem computeTickDownAux_le (D : ℕ) (kStar : ℤ) (k : Fin (D + 1) → ℤ) :
    ∀ m : ℕ, computeTickDownAux D kStar k m ≤ m
  | 0 => le_rfl
  | m + 1 => by
    dsimp only [computeTickDownAux]
    split_ifs
    · exact le_rfl
    · exact (computeTickDownAux_le D kStar k m).trans (Nat.le_succ m)
    · exact (computeTickDownAux_le D kStar k m).trans (Nat.le_succ m)

private theorem computeTickDownAux_spec (D : ℕ) (kStar : ℤ) (k : Fin (D + 1) → ℤ) :
    ∀ (m : ℕ) (_hm : m < D),
      let j := computeTickDownAux D kStar k m
      (j = 0 → ∀ i : ℕ, 1 ≤ i → (hi : i ≤ m) →
        k ⟨i, by omega⟩ ≤ max 0 (max (k ⟨i - 1, by omega⟩ - 1) (kStar - ((D : ℤ) - i)))) ∧
      (j ≠ 0 → 1 ≤ j ∧ j ≤ m ∧ j < D ∧ ∀ (hj : j < D),
        k ⟨j, by omega⟩ > max 0 (max (k ⟨j - 1, by omega⟩ - 1) (kStar - ((D : ℤ) - j))) ∧
        ∀ i : ℕ, j < i → (hi : i ≤ m) →
          k ⟨i, by omega⟩ ≤ max 0 (max (k ⟨i - 1, by omega⟩ - 1) (kStar - ((D : ℤ) - i))))
  | 0, _ => ⟨fun _ _ _ _ ↦ by omega, fun hne ↦ absurd rfl hne⟩
  | m + 1, hmD => by
    dsimp only [computeTickDownAux]
    by_cases hjD : m + 1 < D
    · simp only [hjD, ↓reduceDIte]
      by_cases hfeas : k ⟨m + 1, by omega⟩ >
          max 0 (max (k ⟨m, by omega⟩ - 1) (kStar - ((D : ℤ) - ((m + 1 : ℕ) : ℤ))))
      · simp only [hfeas, ↓reduceIte]
        refine ⟨fun h0 ↦ absurd h0 (by omega), fun _ ↦ ⟨by omega, le_rfl, hmD, fun _ ↦
          ⟨by simpa using hfeas, fun i hlt him ↦ by omega⟩⟩⟩
      · simp only [hfeas, ↓reduceIte]
        obtain ⟨ih0, ihne⟩ := computeTickDownAux_spec D kStar k m (by omega)
        refine ⟨fun h0 i hi1 him ↦ ?_, fun hne ↦ ?_⟩
        · rcases Nat.lt_or_eq_of_le him with hlt | rfl
          · exact ih0 h0 i hi1 (Nat.lt_succ_iff.mp hlt)
          · simpa using not_lt.mp hfeas
        · obtain ⟨h1, hm, hD, hrest⟩ := ihne hne
          obtain ⟨hgt, hmax⟩ := hrest hD
          refine ⟨h1, hm.trans (Nat.le_succ m), hD, fun _ ↦ ⟨hgt, fun i hlt him ↦ ?_⟩⟩
          rcases Nat.lt_or_eq_of_le him with hlt' | rfl
          · exact hmax i hlt (Nat.lt_succ_iff.mp hlt')
          · simpa using not_lt.mp hfeas
    · exact absurd hmD hjD

/-- Bounds `1 ≤ j < D` whenever `computeTickDown D kStar k` returns `j ≠ 0`. -/
theorem computeTickDown_lt {D : ℕ} {kStar : ℤ} {k : Fin (D + 1) → ℤ}
    (hne : computeTickDown D kStar k ≠ 0) :
    1 ≤ computeTickDown D kStar k ∧ computeTickDown D kStar k < D := by
  have h0D : D ≠ 0 := by
    intro h0; subst h0
    exact hne (Nat.le_zero.mp (computeTickDownAux_le 0 kStar k 0))
  obtain ⟨h1, _, hD, _⟩ := (computeTickDownAux_spec D kStar k (D - 1) (by omega)).2 hne
  exact ⟨h1, hD⟩

private theorem computeTickDown_ne_spec {D : ℕ} {kStar : ℤ} {k : Fin (D + 1) → ℤ}
    (hne : computeTickDown D kStar k ≠ 0) :
    let j := computeTickDown D kStar k
    let hj := (computeTickDown_lt hne).2
    k ⟨j, by omega⟩ > max 0 (max (k ⟨j - 1, by omega⟩ - 1) (kStar - ((D : ℤ) - j))) ∧
      ∀ i : ℕ, j < i → (hi : i < D) →
        k ⟨i, by omega⟩ ≤ max 0 (max (k ⟨i - 1, by omega⟩ - 1) (kStar - ((D : ℤ) - i))) := by
  have hlt := computeTickDown_lt hne
  obtain ⟨_, _, hD, hrest⟩ := (computeTickDownAux_spec D kStar k (D - 1) (by omega)).2 hne
  obtain ⟨hgt, hmax⟩ := hrest hD
  exact ⟨hgt, fun i hlt' hiD ↦ hmax i hlt' (by omega)⟩

/-- `computeTickDown D kStar k = 0` iff no internal depth `j ∈ {1, ..., D - 1}` is feasible. -/
theorem computeTickDown_zero_iff_forall {D : ℕ} {kStar : ℤ} {k : Fin (D + 1) → ℤ} :
    computeTickDown D kStar k = 0 ↔
      ∀ j : ℕ, 1 ≤ j → (hj : j < D) →
        k ⟨j, by omega⟩ ≤ max 0 (max (k ⟨j - 1, by omega⟩ - 1) (kStar - ((D : ℤ) - j))) := by
  constructor
  · intro h0 j hj1 hjD
    exact (computeTickDownAux_spec D kStar k (D - 1) (by omega)).1 h0 j hj1 (by omega)
  · intro hfor
    by_contra hne
    obtain ⟨h1, hD⟩ := computeTickDown_lt hne
    obtain ⟨hgt, _⟩ := computeTickDown_ne_spec hne
    exact absurd hgt (not_lt.mpr (hfor _ h1 hD))

/-- For a valid nonnegative walk `p ∈ PosWalksAt D kStar`, `computeTickDown D kStar p.posProj = 0`
if and only if `p = lowestPosPath D kStar hk`. -/
theorem computeTickDown_eq_zero_iff {D : ℕ} {kStar : ℤ} (hk : kStar ≤ D)
    {p : TrinomialWalk D} (hp : p ∈ PosWalksAt D kStar) :
    computeTickDown D kStar p.posProj = 0 ↔ p = lowestPosPath D kStar hk := by
  rw [computeTickDown_zero_iff_forall]
  constructor
  · intro hfor
    by_contra hne
    rcases (pathPrec_iff _ _).mp (lowestPosPath_pathPrec_of_ne hk hp hne) with ⟨d, hpref, hdlt⟩
    rw [posProj_lowestPosPath] at hdlt
    have hpEnd := (mem_PosWalksAt.mp hp).1
    have hd1 : 1 ≤ d.1 := by
      by_contra h0
      have hd0 : d = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      rw [hd0, p.posProj_zero, Fin.val_zero] at hdlt
      omega
    have hdD : d.1 < D := by
      by_contra hge
      have hdl : d = Fin.last D := Fin.ext (by simp only [Fin.val_last]; have := d.isLt; omega)
      rw [hdl, p.posProj_last, hpEnd, Fin.val_last] at hdlt
      have hk0 : 0 ≤ kStar := by
        have h := (mem_PosWalksAt.mp hp).2 (Fin.last D)
        rwa [p.posProj_last, hpEnd] at h
      omega
    have hprev : p.posProj ⟨d.1 - 1, by omega⟩ =
        (lowestPosPath D kStar hk).posProj ⟨d.1 - 1, by omega⟩ :=
      (hpref ⟨d.1 - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))).symm
    rw [posProj_lowestPosPath] at hprev
    have hfail := hfor d.1 hd1 hdD
    have hdm : ((⟨d.1, by omega⟩ : Fin (D + 1))) = d := Fin.ext rfl
    rw [hdm, hprev] at hfail
    simp only at hfail
    omega
  · intro heq j hj1 hjD
    subst heq
    rw [posProj_lowestPosPath, posProj_lowestPosPath]
    simp only
    omega

/-- Sweep helper reconstructing coordinates `d = j, j + 1, ..., D` after decrementing `k_j` by
one, setting `k'_d = min (k'_{d - 1} + 1) (kStar + D - d)` for `d > j`. -/
def tickSweepVal (D : ℕ) (kStar : ℤ) (k : Fin (D + 1) → ℤ) (j : ℕ) (hj : j < D) : ℕ → ℤ
  | 0 => k 0
  | d + 1 =>
    if hle : d + 1 ≤ D then
      if d + 1 < j then k ⟨d + 1, Nat.lt_succ_of_le hle⟩
      else if d + 1 = j then k ⟨j, Nat.lt_succ_of_le hj.le⟩ - 1
      else min (tickSweepVal D kStar k j hj d + 1) (kStar + (D : ℤ) - ((d + 1 : ℕ) : ℤ))
    else 0

private theorem tickSweepVal_of_lt {D : ℕ} {kStar : ℤ} {k : Fin (D + 1) → ℤ} {j : ℕ}
    (hj : j < D) {d : ℕ} (hd : d < j) (hdD : d ≤ D) :
    tickSweepVal D kStar k j hj d = k ⟨d, Nat.lt_succ_of_le hdD⟩ := by
  cases d with
  | zero => rfl
  | succ d' =>
    dsimp only [tickSweepVal]
    simp only [hdD, ↓reduceDIte, hd, ↓reduceIte]

private theorem tickSweepVal_self {D : ℕ} {kStar : ℤ} {k : Fin (D + 1) → ℤ} {j : ℕ}
    (hj1 : 1 ≤ j) (hj : j < D) :
    tickSweepVal D kStar k j hj j = k ⟨j, Nat.lt_succ_of_le hj.le⟩ - 1 := by
  obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  dsimp only [tickSweepVal]
  simp only [hj.le, ↓reduceDIte, lt_irrefl, ↓reduceIte]

private theorem tickSweepVal_of_gt {D : ℕ} {kStar : ℤ} {k : Fin (D + 1) → ℤ} {j : ℕ}
    (hj : j < D) {d : ℕ} (hd : j < d + 1) (hdD : d + 1 ≤ D) :
    tickSweepVal D kStar k j hj (d + 1) =
      min (tickSweepVal D kStar k j hj d + 1) (kStar + (D : ℤ) - ((d + 1 : ℕ) : ℤ)) := by
  dsimp only [tickSweepVal]
  have hnotlt : ¬ d + 1 < j := by omega
  have hne : d + 1 ≠ j := by omega
  simp only [hdD, ↓reduceDIte, hnotlt, ↓reduceIte, hne]

private theorem tickSweepVal_eq_min {D : ℕ} {kStar : ℤ} {k : Fin (D + 1) → ℤ} {j : ℕ}
    (hj1 : 1 ≤ j) (hj : j < D) (hle_hi : k ⟨j, Nat.lt_succ_of_le hj.le⟩ ≤ kStar + (D : ℤ) - j) :
    ∀ d : ℕ, j ≤ d → d ≤ D →
      tickSweepVal D kStar k j hj d =
        min (k ⟨j, Nat.lt_succ_of_le hj.le⟩ - 1 + ((d - j : ℕ) : ℤ)) (kStar + (D : ℤ) - d)
  | 0, hjd, _ => by omega
  | d + 1, hjd, hdD => by
    rcases Nat.eq_or_lt_of_le hjd with heq | hgt
    · rw [← heq, tickSweepVal_self hj1 hj]
      simp only [Nat.sub_self, CharP.cast_eq_zero, add_zero]
      omega
    · have ih := tickSweepVal_eq_min hj1 hj hle_hi d (by omega) (by omega)
      rw [tickSweepVal_of_gt hj hgt hdD, ih]
      omega

/-- Perform one recursion-free tick-down and suffix-sweep step on position sequence `k`.
Returns `none` when `computeTickDown D kStar k = 0`. -/
def tickStepSeq (D : ℕ) (kStar : ℤ) (k : Fin (D + 1) → ℤ) : Option (Fin (D + 1) → ℤ) :=
  let j := computeTickDown D kStar k
  if hj : j = 0 then none
  else
    have hjlt : j < D := (computeTickDown_lt hj).2
    some fun d ↦ tickSweepVal D kStar k j hjlt d.1

/-- `tickStepSeq D kStar k = none` iff `computeTickDown D kStar k = 0`. -/
theorem tickStepSeq_eq_none_iff {D : ℕ} {kStar : ℤ} {k : Fin (D + 1) → ℤ} :
    tickStepSeq D kStar k = none ↔ computeTickDown D kStar k = 0 := by
  dsimp only [tickStepSeq]
  split_ifs with hj <;> simp [hj]

private theorem le_endPos_add_rem {D : ℕ} {kStar : ℤ} {k : Fin (D + 1) → ℤ}
    (hk0 : k 0 = 0) (hkstep : ∀ d : Fin D, |k d.succ - k d.castSucc| ≤ 1)
    (hend : k (Fin.last D) = kStar) (d : Fin (D + 1)) :
    k d ≤ kStar + (D : ℤ) - d.1 := by
  let p := (TrinomialWalk.walkEquivPosSeq D).symm ⟨k, hk0, hkstep⟩
  have hrem := abs_endPos_sub_posProj_le p d
  have hpd : p.posProj d = k d := TrinomialWalk.walkEquivPosSeq_symm_posProj _ d
  have hpe : p.endPos = kStar := by
    rw [← TrinomialWalk.posProj_last, TrinomialWalk.walkEquivPosSeq_symm_posProj]
    exact hend
  rw [hpd, hpe, abs_le] at hrem
  omega

/-- Every `tickStepSeq` step from a valid nonnegative sequence ending at `kStar` produces a valid
nonnegative sequence ending at `kStar`. -/
theorem tickStepSeq_posSeq_valid {D : ℕ} {kStar : ℤ} {k k' : Fin (D + 1) → ℤ}
    (hk0 : k 0 = 0) (hkstep : ∀ d : Fin D, |k d.succ - k d.castSucc| ≤ 1)
    (hend : k (Fin.last D) = kStar) (hnn : ∀ d : Fin (D + 1), 0 ≤ k d)
    (ht : tickStepSeq D kStar k = some k') :
    k' 0 = 0 ∧ (∀ d : Fin D, |k' d.succ - k' d.castSucc| ≤ 1) ∧
      k' (Fin.last D) = kStar ∧ ∀ d : Fin (D + 1), 0 ≤ k' d := by
  dsimp only [tickStepSeq] at ht
  split_ifs at ht with hj
  have hk'_def : k' = fun d ↦ tickSweepVal D kStar k (computeTickDown D kStar k)
      (computeTickDown_lt hj).2 d.1 := (Option.some.inj ht).symm
  subst hk'_def; dsimp only
  obtain ⟨hj1, hjD⟩ := computeTickDown_lt hj
  obtain ⟨hfeas, _⟩ := computeTickDown_ne_spec hj
  have hkStar0 : 0 ≤ kStar := by have h := hnn (Fin.last D); rwa [hend] at h
  have hle_hi : k ⟨computeTickDown D kStar k, Nat.lt_succ_of_le hjD.le⟩ ≤
      kStar + (D : ℤ) - computeTickDown D kStar k :=
    le_endPos_add_rem hk0 hkstep hend ⟨computeTickDown D kStar k, Nat.lt_succ_of_le hjD.le⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Fin.val_zero]; rw [tickSweepVal_of_lt hjD hj1 (Nat.zero_le D)]; exact hk0
  · intro d
    rw [Fin.val_succ, Fin.val_castSucc]
    rcases lt_trichotomy (d.1 + 1) (computeTickDown D kStar k) with hlt | heq | hgt
    · rw [tickSweepVal_of_lt hjD hlt d.2, tickSweepVal_of_lt hjD (by omega) (by omega)]
      change |k d.succ - k d.castSucc| ≤ 1; exact hkstep d
    · rw [heq, tickSweepVal_self hj1 hjD, tickSweepVal_of_lt hjD (by omega) (by omega)]
      have horig := abs_le.mp (hkstep d)
      have hfeas' : k ⟨d.1 + 1, by omega⟩ > k ⟨d.1, by omega⟩ - 1 := by
        have h1 := lt_of_le_of_lt (le_max_right 0 _) hfeas
        have h2 := lt_of_le_of_lt (le_max_left _ _) h1
        have heq1 : (⟨computeTickDown D kStar k, by omega⟩ : Fin (D + 1)) =
            ⟨d.1 + 1, by omega⟩ := Fin.ext heq.symm
        have heq0 : (⟨computeTickDown D kStar k - 1, by omega⟩ : Fin (D + 1)) =
            ⟨d.1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rwa [heq1, heq0] at h2
      have hkeq : k ⟨computeTickDown D kStar k, Nat.lt_succ_of_le hjD.le⟩ =
          k ⟨d.1 + 1, by omega⟩ := congrArg k (Fin.ext heq.symm)
      have hS : d.succ = ⟨d.1 + 1, by omega⟩ := Fin.ext rfl
      have hC : d.castSucc = ⟨d.1, by omega⟩ := Fin.ext rfl
      rw [hS, hC] at horig
      rw [hkeq, abs_le]; omega
    · rw [tickSweepVal_of_gt hjD hgt d.2, tickSweepVal_eq_min hj1 hjD hle_hi d.1 (by omega)
        (by omega), abs_le]
      omega
  · rw [Fin.val_last, tickSweepVal_eq_min hj1 hjD hle_hi D hjD.le le_rfl]
    have hrem : k ⟨computeTickDown D kStar k, by omega⟩ >
        kStar - ((D : ℤ) - computeTickDown D kStar k) :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right 0 _)) hfeas
    omega
  · intro d
    rcases lt_or_ge d.1 (computeTickDown D kStar k) with hlt | hge
    · rw [tickSweepVal_of_lt hjD hlt (Nat.lt_succ_iff.mp d.2)]; exact hnn _
    · rw [tickSweepVal_eq_min hj1 hjD hle_hi d.1 hge (Nat.lt_succ_iff.mp d.2)]
      have hpos : k ⟨computeTickDown D kStar k, by omega⟩ > 0 :=
        lt_of_le_of_lt (le_max_left 0 _) hfeas
      omega

/-- Validity of `tickStepSeq` on a walk `p ∈ PosWalksAt D kStar`. -/
theorem tickStepSeq_valid {D : ℕ} {kStar : ℤ} {p : TrinomialWalk D}
    (hp : p ∈ PosWalksAt D kStar) {k' : Fin (D + 1) → ℤ}
    (ht : tickStepSeq D kStar p.posProj = some k') :
    k' 0 = 0 ∧ (∀ d : Fin D, |k' d.succ - k' d.castSucc| ≤ 1) ∧
      k' (Fin.last D) = kStar ∧ ∀ d : Fin (D + 1), 0 ≤ k' d := by
  have hp' := mem_PosWalksAt.mp hp
  exact tickStepSeq_posSeq_valid p.posProj_zero p.posProj_step_abs_le
    (by rw [p.posProj_last, hp'.1]) hp'.2 ht

/-- Exact immediate-predecessor theorem: when `tickStepSeq D kStar p.posProj = some k'`, the
induced walk `p'` belongs to `PosWalksAt D kStar`, satisfies `pathPrec p' p`, and no walk in
`PosWalksAt D kStar` lies strictly between `p'` and `p`. -/
theorem tickStepSeq_spec {D : ℕ} {kStar : ℤ} {p : TrinomialWalk D}
    (hp : p ∈ PosWalksAt D kStar) {k' : Fin (D + 1) → ℤ}
    (ht : tickStepSeq D kStar p.posProj = some k') :
    let v := tickStepSeq_valid hp ht
    let p' := (TrinomialWalk.walkEquivPosSeq D).symm ⟨k', v.1, v.2.1⟩
    p' ∈ PosWalksAt D kStar ∧ pathPrec p' p ∧
      ∀ q ∈ PosWalksAt D kStar, pathPrec q p → q = p' ∨ pathPrec q p' := by
  intro v p'
  have hp'mem : p' ∈ PosWalksAt D kStar := by
    rw [mem_PosWalksAt]
    refine ⟨?_, fun d ↦ ?_⟩
    · rw [← TrinomialWalk.posProj_last, TrinomialWalk.walkEquivPosSeq_symm_posProj]; exact v.2.2.1
    · rw [TrinomialWalk.walkEquivPosSeq_symm_posProj]; exact v.2.2.2 d
  dsimp only [tickStepSeq] at ht
  split_ifs at ht with hj
  have hk'_def : k' = fun d ↦ tickSweepVal D kStar p.posProj (computeTickDown D kStar p.posProj)
      (computeTickDown_lt hj).2 d.1 := (Option.some.inj ht).symm
  obtain ⟨hj1, hjD⟩ := computeTickDown_lt hj
  obtain ⟨_, hlargest⟩ := computeTickDown_ne_spec hj
  have hle_hi : p.posProj ⟨computeTickDown D kStar p.posProj, Nat.lt_succ_of_le hjD.le⟩ ≤
      kStar + (D : ℤ) - computeTickDown D kStar p.posProj := by
    have hrem := abs_endPos_sub_posProj_le p
      ⟨computeTickDown D kStar p.posProj, Nat.lt_succ_of_le hjD.le⟩
    rw [(mem_PosWalksAt.mp hp).1, abs_le] at hrem
    dsimp only at hrem; omega
  have hp'pos (d : Fin (D + 1)) : p'.posProj d =
      tickSweepVal D kStar p.posProj (computeTickDown D kStar p.posProj) hjD d.1 := by
    rw [TrinomialWalk.walkEquivPosSeq_symm_posProj]; exact congrFun hk'_def d
  have hprec : pathPrec p' p := by
    rw [pathPrec_iff]
    refine ⟨⟨computeTickDown D kStar p.posProj, Nat.lt_succ_of_le hjD.le⟩, fun i hi ↦ ?_, ?_⟩
    · rw [hp'pos, tickSweepVal_of_lt hjD hi (by omega)]
    · rw [hp'pos, tickSweepVal_self hj1 hjD]; omega
  refine ⟨hp'mem, hprec, fun q hq hqp ↦ ?_⟩
  rcases (pathPrec_iff _ _).mp hqp with ⟨dstar, hqpref, hqlt⟩
  have hqmem := mem_PosWalksAt.mp hq
  have hdstar1 : 1 ≤ dstar.1 := by
    by_contra h0
    have hd0 : dstar = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    rw [hd0, q.posProj_zero, p.posProj_zero] at hqlt; omega
  have hdstarD : dstar.1 < D := by
    by_contra hge
    have hdl : dstar = Fin.last D :=
      Fin.ext (by simp only [Fin.val_last]; have := dstar.isLt; omega)
    rw [hdl, q.posProj_last, p.posProj_last, hqmem.1, (mem_PosWalksAt.mp hp).1] at hqlt; omega
  have hq_feas : p.posProj ⟨dstar.1, by omega⟩ >
      max 0 (max (p.posProj ⟨dstar.1 - 1, by omega⟩ - 1) (kStar - ((D : ℤ) - dstar.1))) := by
    have hqprev : q.posProj ⟨dstar.1 - 1, by omega⟩ = p.posProj ⟨dstar.1 - 1, by omega⟩ :=
      hqpref ⟨dstar.1 - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
    have hstepq := abs_le.mp (q.posProj_step_abs_le ⟨dstar.1 - 1, by omega⟩)
    have hremq := abs_endPos_sub_posProj_le q dstar
    rw [hqmem.1, abs_le] at hremq
    have hq0 := hqmem.2 dstar
    have hdsucc : (⟨dstar.1 - 1, by omega⟩ : Fin D).succ = dstar := Fin.ext (by simp; omega)
    have hdcast : (⟨dstar.1 - 1, by omega⟩ : Fin D).castSucc = ⟨dstar.1 - 1, by omega⟩ := rfl
    rw [hdsucc, hdcast, hqprev] at hstepq
    rw [show (⟨dstar.1, by omega⟩ : Fin (D + 1)) = dstar from Fin.ext rfl]
    omega
  have hdstar_le_j : dstar.1 ≤ computeTickDown D kStar p.posProj := by
    by_contra hgt
    exact absurd hq_feas (not_lt.mpr (hlargest dstar.1 (by omega) hdstarD))
  rcases lt_or_eq_of_le hdstar_le_j with hlt | heq
  · right; rw [pathPrec_iff]
    refine ⟨dstar, fun i hi ↦ ?_, ?_⟩
    · rw [hqpref i hi, hp'pos, tickSweepVal_of_lt hjD (by change i.1 < dstar.1 at hi; omega)
        (Nat.lt_succ_iff.mp i.2)]
    · rw [hp'pos, tickSweepVal_of_lt hjD hlt (Nat.lt_succ_iff.mp dstar.2)]; exact hqlt
  · have hqle_p' : ∀ d : Fin (D + 1), q.posProj d ≤ p'.posProj d := by
      intro d
      rcases lt_trichotomy d.1 (computeTickDown D kStar p.posProj) with hlt | hdeq | hgt
      · rw [hp'pos, tickSweepVal_of_lt hjD hlt (Nat.lt_succ_iff.mp d.2)]
        exact le_of_eq (hqpref d (Fin.mk_lt_mk.mpr (by omega)))
      · rw [hp'pos, hdeq, tickSweepVal_self hj1 hjD,
          show d = dstar from Fin.ext (hdeq.trans heq.symm),
          show (⟨computeTickDown D kStar p.posProj, by omega⟩ : Fin (D + 1)) = dstar from
            Fin.ext (by dsimp only; omega)]
        omega
      · rw [hp'pos, tickSweepVal_eq_min hj1 hjD hle_hi d.1 hgt.le (Nat.lt_succ_iff.mp d.2)]
        have hremq := abs_endPos_sub_posProj_le q d
        rw [hqmem.1, abs_le] at hremq
        have hdiffq := abs_le.mp (abs_posProj_sub_posProj_le q dstar d)
        rw [abs_of_nonneg (by omega)] at hdiffq
        have hdm : (⟨computeTickDown D kStar p.posProj, by omega⟩ : Fin (D + 1)) = dstar :=
          Fin.ext (by dsimp only; omega)
        have hqlt' : q.posProj dstar <
            p.posProj ⟨computeTickDown D kStar p.posProj, Nat.lt_succ_of_le hjD.le⟩ := by
          rwa [hdm]
        omega
    rcases pathPrec_trichotomous q p' with hqlt' | rfl | hp'lt
    · exact Or.inr hqlt'
    · exact Or.inl rfl
    · exfalso
      rcases (pathPrec_iff _ _).mp hp'lt with ⟨d, _, hdlt⟩
      exact absurd (hqle_p' d) (not_le.mpr hdlt)

/-! ### Terminating Recursion-Free Generator -/

/-- Fuel-bounded loop iterating `tickStepSeq` from a valid nonnegative position sequence and
converting each visited sequence via `walkEquivPosSeq`. -/
def recursionFreeLoop (D : ℕ) (kStar : ℤ) :
    ℕ → (k : Fin (D + 1) → ℤ) →
    k 0 = 0 → (∀ d : Fin D, |k d.succ - k d.castSucc| ≤ 1) →
    k (Fin.last D) = kStar → (∀ d : Fin (D + 1), 0 ≤ k d) →
    List (TrinomialWalk D)
  | 0, k, hk0, hkstep, _, _ => [(TrinomialWalk.walkEquivPosSeq D).symm ⟨k, hk0, hkstep⟩]
  | fuel + 1, k, hk0, hkstep, hend, hnn =>
    let p := (TrinomialWalk.walkEquivPosSeq D).symm ⟨k, hk0, hkstep⟩
    match ht : tickStepSeq D kStar k with
    | none => [p]
    | some k' =>
      have hv := tickStepSeq_posSeq_valid hk0 hkstep hend hnn ht
      p :: recursionFreeLoop D kStar fuel k' hv.1 hv.2.1 hv.2.2.1 hv.2.2.2

/-- Recursion-free generator of `PosWalksAt D kStar` in strictly descending lexicographic order
`pathPrec`, starting from `initPosSeq D kStar` and iterating `tickStepSeq` with fuel `3 ^ D + 1`. -/
def recursionFreeGen (D : ℕ) (kStar : ℤ) : List (TrinomialWalk D) :=
  if h : 0 ≤ kStar ∧ kStar ≤ (D : ℤ) then
    recursionFreeLoop D kStar (3 ^ D + 1) (initPosSeq D kStar)
      (initPosSeq_zero h.1) initPosSeq_step (initPosSeq_last h.2) (initPosSeq_nonneg h.1)
  else []

private noncomputable def belowCount {D : ℕ} (kStar : ℤ) (p : TrinomialWalk D) : ℕ :=
  ((PosWalksAt D kStar).filter fun q ↦ pathPrec q p).card

private theorem belowCount_lt_pow {D : ℕ} (kStar : ℤ) {p : TrinomialWalk D}
    (hp : p ∈ PosWalksAt D kStar) : belowCount kStar p < 3 ^ D := by
  have hsub : (PosWalksAt D kStar).filter (fun q ↦ pathPrec q p) ⊂ PosWalksAt D kStar := by
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
    exact ⟨p, hp, fun h ↦ pathPrec_irrefl p (Finset.mem_filter.mp h).2⟩
  calc
    belowCount kStar p < (PosWalksAt D kStar).card := Finset.card_lt_card hsub
    _ ≤ Fintype.card (TrinomialWalk D) := Finset.card_le_univ _
    _ = 3 ^ D := TrinomialWalk.card_eq_three_pow D

private theorem recursionFreeLoop_spec (D : ℕ) (kStar : ℤ) :
    ∀ (n fuel : ℕ) (k : Fin (D + 1) → ℤ)
      (hk0 : k 0 = 0) (hkstep : ∀ d : Fin D, |k d.succ - k d.castSucc| ≤ 1)
      (hend : k (Fin.last D) = kStar) (hnn : ∀ d : Fin (D + 1), 0 ≤ k d),
      belowCount kStar ((TrinomialWalk.walkEquivPosSeq D).symm ⟨k, hk0, hkstep⟩) ≤ n →
      n ≤ fuel →
        (∀ q, q ∈ recursionFreeLoop D kStar fuel k hk0 hkstep hend hnn ↔
          q ∈ PosWalksAt D kStar ∧
            (q = (TrinomialWalk.walkEquivPosSeq D).symm ⟨k, hk0, hkstep⟩ ∨
              pathPrec q ((TrinomialWalk.walkEquivPosSeq D).symm ⟨k, hk0, hkstep⟩))) ∧
        (recursionFreeLoop D kStar fuel k hk0 hkstep hend hnn).Pairwise (fun a b ↦ pathPrec b a)
  | n, fuel, k, hk0, hkstep, hend, hnn, hbelow, hnfuel => by
    set p : TrinomialWalk D := (TrinomialWalk.walkEquivPosSeq D).symm ⟨k, hk0, hkstep⟩
    have hpproj : p.posProj = k := by
      ext d; exact TrinomialWalk.walkEquivPosSeq_symm_posProj _ d
    have hp : p ∈ PosWalksAt D kStar := by
      rw [mem_PosWalksAt]
      refine ⟨?_, fun d ↦ by rw [hpproj]; exact hnn d⟩
      rw [← TrinomialWalk.posProj_last, hpproj]; exact hend
    have hbase : n = 0 →
        (∀ q, q ∈ recursionFreeLoop D kStar fuel k hk0 hkstep hend hnn ↔
          q ∈ PosWalksAt D kStar ∧ (q = p ∨ pathPrec q p)) ∧
        (recursionFreeLoop D kStar fuel k hk0 hkstep hend hnn).Pairwise
          (fun a b ↦ pathPrec b a) := by
      intro hn0
      have hb0 : belowCount kStar p = 0 := by omega
      have hnone : tickStepSeq D kStar k = none := by
        by_contra hne
        obtain ⟨k', hk'⟩ := Option.ne_none_iff_exists'.mp hne
        obtain ⟨hp', hprec, _⟩ := tickStepSeq_spec hp (hpproj ▸ hk')
        have hpos : 0 < belowCount kStar p :=
          Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨hp', hprec⟩⟩
        omega
      have hloop : recursionFreeLoop D kStar fuel k hk0 hkstep hend hnn = [p] := by
        cases fuel with
        | zero => rfl
        | succ f =>
          dsimp only [recursionFreeLoop]
          split
          · rfl
          · rename_i k' hsome
            exact absurd (hnone.symm.trans hsome) (by simp)
      rw [hloop]
      refine ⟨fun q ↦ ?_, List.pairwise_singleton _ _⟩
      rw [List.mem_singleton]
      constructor
      · intro hq; subst hq; exact ⟨hp, Or.inl rfl⟩
      · rintro ⟨hq, rfl | hlt⟩
        · rfl
        · exfalso
          have hpos : 0 < belowCount kStar p :=
            Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hlt⟩⟩
          omega
    cases n with
    | zero => exact hbase rfl
    | succ n' =>
      obtain ⟨fuel', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
      dsimp only [recursionFreeLoop]
      split
      · rename_i hnone
        have htick0 : computeTickDown D kStar p.posProj = 0 := by
          rw [hpproj]; exact tickStepSeq_eq_none_iff.mp hnone
        have hkStar_le : kStar ≤ D := by
          have habs := abs_le.mp p.abs_endPos_le
          rw [(mem_PosWalksAt.mp hp).1] at habs; exact habs.2
        have hplow : p = lowestPosPath D kStar hkStar_le :=
          (computeTickDown_eq_zero_iff hkStar_le hp).mp htick0
        refine ⟨fun q ↦ ?_, List.pairwise_singleton _ _⟩
        rw [List.mem_singleton]
        constructor
        · intro hq; subst hq; exact ⟨hp, Or.inl rfl⟩
        · rintro ⟨hq, rfl | hlt⟩
          · rfl
          · exfalso
            by_cases hne : q = p
            · subst hne; exact pathPrec_irrefl _ hlt
            · rw [hplow] at hlt hne
              exact pathPrec_asymm hlt (lowestPosPath_pathPrec_of_ne hkStar_le hq hne)
      · rename_i k' hsome
        obtain ⟨hp', hprec, himm⟩ := tickStepSeq_spec hp (hpproj ▸ hsome)
        let hv := tickStepSeq_posSeq_valid hk0 hkstep hend hnn hsome
        have hlt_below :
            belowCount kStar ((TrinomialWalk.walkEquivPosSeq D).symm ⟨k', hv.1, hv.2.1⟩) <
              belowCount kStar p := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨_, Finset.mem_filter.mpr ⟨hp', hprec⟩, ?_⟩
            intro hmem
            exact pathPrec_irrefl _ (Finset.mem_filter.mp hmem).2
          · intro q hq
            rw [Finset.mem_filter] at hq ⊢
            exact ⟨hq.1, pathPrec_trans hq.2 hprec⟩
        have ih := recursionFreeLoop_spec D kStar n' fuel' k' hv.1 hv.2.1 hv.2.2.1 hv.2.2.2
          (by omega) (by omega)
        rcases ih with ⟨ihmem, ihpair⟩
        refine ⟨fun q ↦ ?_, ?_⟩
        · rw [List.mem_cons, ihmem]
          constructor
          · rintro (rfl | ⟨hq, rfl | hlt⟩)
            · exact ⟨hp, Or.inl rfl⟩
            · exact ⟨hp', Or.inr hprec⟩
            · exact ⟨hq, Or.inr (pathPrec_trans hlt hprec)⟩
          · rintro ⟨hq, rfl | hlt⟩
            · left; rfl
            · right; exact ⟨hq, himm q hq hlt⟩
        · rw [List.pairwise_cons]
          refine ⟨fun q hq ↦ ?_, ihpair⟩
          rcases (ihmem q).mp hq with ⟨_, rfl | hlt⟩
          · exact hprec
          · exact pathPrec_trans hlt hprec

private theorem initPosSeq_walk_eq {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar) :
    (TrinomialWalk.walkEquivPosSeq D).symm
        ⟨initPosSeq D kStar, initPosSeq_zero h0, initPosSeq_step⟩ =
      highestPosPath D kStar h0 := by
  apply TrinomialWalk.posProj_injective
  ext d
  rw [TrinomialWalk.walkEquivPosSeq_symm_posProj, posProj_highestPosPath]
  rfl

/-- `recursionFreeGen D kStar` contains exactly the walks in `PosWalksAt D kStar`. -/
theorem mem_recursionFreeGen_iff {D : ℕ} {kStar : ℤ} {p : TrinomialWalk D} :
    p ∈ recursionFreeGen D kStar ↔ p ∈ PosWalksAt D kStar := by
  rw [recursionFreeGen]
  split_ifs with h
  · have hmax_mem : highestPosPath D kStar h.1 ∈ PosWalksAt D kStar :=
      highestPosPath_mem h.1 h.2
    have hlt := belowCount_lt_pow kStar hmax_mem
    rw [← initPosSeq_walk_eq h.1] at hlt
    have hspec := (recursionFreeLoop_spec D kStar (3 ^ D) (3 ^ D + 1) (initPosSeq D kStar)
      (initPosSeq_zero h.1) initPosSeq_step (initPosSeq_last h.2) (initPosSeq_nonneg h.1)
      hlt.le (Nat.le_succ _)).1 p
    rw [initPosSeq_walk_eq h.1] at hspec
    rw [hspec]
    refine ⟨fun hmem ↦ hmem.1, fun hp ↦ ⟨hp, ?_⟩⟩
    by_cases hne : p = highestPosPath D kStar h.1
    · exact Or.inl hne
    · exact Or.inr (pathPrec_highestPosPath_of_ne h.1 hp hne)
  · simp only [List.not_mem_nil, false_iff]
    intro hp
    apply h
    have hpm := mem_PosWalksAt.mp hp
    have hk0 : 0 ≤ kStar := by
      have hlast := hpm.2 (Fin.last D); rwa [p.posProj_last, hpm.1] at hlast
    have hkD : kStar ≤ D := by
      have habs := abs_le.mp p.abs_endPos_le; rw [hpm.1] at habs; exact habs.2
    exact ⟨hk0, hkD⟩

/-- `recursionFreeGen D kStar` lists walks in strictly descending lexicographic order `pathPrec`. -/
theorem recursionFreeGen_sorted (D : ℕ) (kStar : ℤ) :
    (recursionFreeGen D kStar).Pairwise (fun a b ↦ pathPrec b a) := by
  rw [recursionFreeGen]
  split_ifs with h
  · have hlt := belowCount_lt_pow kStar (highestPosPath_mem h.1 h.2)
    rw [← initPosSeq_walk_eq h.1] at hlt
    exact (recursionFreeLoop_spec D kStar (3 ^ D) (3 ^ D + 1) (initPosSeq D kStar)
      (initPosSeq_zero h.1) initPosSeq_step (initPosSeq_last h.2) (initPosSeq_nonneg h.1)
      hlt.le (Nat.le_succ _)).2
  · simp

/-- `recursionFreeGen D kStar` contains no duplicate walks. -/
theorem recursionFreeGen_nodup (D : ℕ) (kStar : ℤ) :
    (recursionFreeGen D kStar).Nodup :=
  (recursionFreeGen_sorted D kStar).imp fun {a b} (h : pathPrec b a) (heq : a = b) ↦
    pathPrec_irrefl a (heq ▸ h)

/-- Length of `recursionFreeGen D kStar` equals `(PosWalksAt D kStar).card`. -/
theorem recursionFreeGen_length (D : ℕ) (kStar : ℤ) :
    (recursionFreeGen D kStar).length = (PosWalksAt D kStar).card := by
  classical
  rw [← List.toFinset_card_of_nodup (recursionFreeGen_nodup D kStar)]
  congr 1; ext p
  rw [List.mem_toFinset, mem_recursionFreeGen_iff]

private theorem eq_of_pairwise_desc_of_mem_iff {D : ℕ} :
    ∀ {l₁ l₂ : List (TrinomialWalk D)},
      l₁.Pairwise (fun a b ↦ pathPrec b a) → l₂.Pairwise (fun a b ↦ pathPrec b a) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, hmem => absurd ((hmem b).mpr (List.mem_cons_self)) List.not_mem_nil
  | a :: _, [], _, _, hmem => absurd ((hmem a).mp (List.mem_cons_self)) List.not_mem_nil
  | a :: t₁, b :: t₂, hp₁, hp₂, hmem => by
    have ha₂ : a ∈ b :: t₂ := (hmem a).mp (List.mem_cons_self)
    have hb₁ : b ∈ a :: t₁ := (hmem b).mpr (List.mem_cons_self)
    have hab : a = b := by
      rcases List.mem_cons.mp ha₂ with rfl | hat₂
      · rfl
      · rcases List.mem_cons.mp hb₁ with rfl | hbt₁
        · rfl
        · exact absurd ((List.pairwise_cons.mp hp₁).1 b hbt₁)
            (fun hba ↦ pathPrec_asymm hba ((List.pairwise_cons.mp hp₂).1 a hat₂))
    subst hab
    congr 1
    refine eq_of_pairwise_desc_of_mem_iff (List.pairwise_cons.mp hp₁).2
      (List.pairwise_cons.mp hp₂).2 fun x ↦ ?_
    have hnot₁ : a ∉ t₁ := fun hx ↦ pathPrec_irrefl a ((List.pairwise_cons.mp hp₁).1 a hx)
    have hnot₂ : a ∉ t₂ := fun hx ↦ pathPrec_irrefl a ((List.pairwise_cons.mp hp₂).1 a hx)
    constructor <;> intro hx
    · have hne : x ≠ a := fun h ↦ hnot₁ (h ▸ hx)
      exact (List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem a hx))).resolve_left hne
    · have hne : x ≠ a := fun h ↦ hnot₂ (h ▸ hx)
      exact (List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem a hx))).resolve_left hne

/-- `recursionFreeGen D kStar` is identically equal to the reversed nonnegative filter of
`genCombDFS D kStar`. -/
theorem recursionFreeGen_eq_reverse_filter_dfs (D : ℕ) (kStar : ℤ) :
    recursionFreeGen D kStar =
      ((genCombDFS D kStar).filter
        (fun p ↦ decide (∀ d : Fin (D + 1), 0 ≤ p.posProj d))).reverse := by
  refine eq_of_pairwise_desc_of_mem_iff (recursionFreeGen_sorted D kStar) ?_ fun p ↦ ?_
  · rw [List.pairwise_reverse]
    exact (genCombDFS_sorted D kStar).filter _
  · rw [mem_recursionFreeGen_iff, List.mem_reverse, List.mem_filter, mem_genCombDFS_iff,
      mem_PosWalksAt, mem_WalksAt, decide_eq_true_eq]

/-- Number of horizontal stay steps along `highestPosPath D kStar h0` equals
`(D + kStar - 2 * ((D + kStar) / 2)).toNat` (either `0` or `1`). -/
theorem staySteps_highestPosPath {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar) (hk : kStar ≤ D) :
    staySteps (highestPosPath D kStar h0) =
      ((D : ℤ) + kStar - 2 * (((D : ℤ) + kStar) / 2)).toNat := by
  rw [staySteps_eq_card_posProj]
  have hmem (d : Fin D) :
      (highestPosPath D kStar h0).posProj d.succ =
        (highestPosPath D kStar h0).posProj d.castSucc ↔
      (d.1 : ℤ) = ((D : ℤ) + kStar) / 2 ∧ ((D : ℤ) + kStar) % 2 = 1 := by
    rw [posProj_highestPosPath, posProj_highestPosPath, Fin.val_succ, Fin.val_castSucc]
    omega
  rcases Int.emod_two_eq_zero_or_one ((D : ℤ) + kStar) with hpar | hpar
  · have hemp : (Finset.univ.filter fun d : Fin D ↦
        (highestPosPath D kStar h0).posProj d.succ =
          (highestPosPath D kStar h0).posProj d.castSucc) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem] at hd
      omega
    rw [hemp, Finset.card_empty]
    omega
  · let m : ℕ := (((D : ℤ) + kStar) / 2).toNat
    have hm_lt : m < D := by dsimp only [m]; omega
    have hsing : (Finset.univ.filter fun d : Fin D ↦
        (highestPosPath D kStar h0).posProj d.succ =
          (highestPosPath D kStar h0).posProj d.castSucc) = {⟨m, hm_lt⟩} := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hmem,
        Fin.ext_iff]
      dsimp only [m]
      omega
    rw [hsing, Finset.card_singleton]
    omega

/-- `staySteps (highestPosPath D kStar h0)` belongs to `{0, 1}` whenever `0 ≤ kStar ≤ D`. -/
theorem staySteps_highestPosPath_eq_zero_or_one {D : ℕ} {kStar : ℤ}
    (h0 : 0 ≤ kStar) (hk : kStar ≤ D) :
    staySteps (highestPosPath D kStar h0) = 0 ∨ staySteps (highestPosPath D kStar h0) = 1 := by
  rw [staySteps_highestPosPath h0 hk]
  omega

end Papers.arxiv_2510_02727

end
