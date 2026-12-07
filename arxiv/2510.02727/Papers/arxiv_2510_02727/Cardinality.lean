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
public import Mathlib.Order.PiLex
public import Mathlib.Data.Int.Interval

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Position-Visit Cardinality Tuples, Equivalence Classes, and Lexicographic Order

Formalizes Section 3, Section 5.1, and Appendix G of `arXiv:2510.02727v2`:
position bounds (`kMinus`, `kPlus`, `cardRange`), visit-count carrier (`VisitCounts`, `visitCount`,
`cardMap`), admissible sets (`cardSet`, `PosCardSet`, `MixedCardSet`, `supportMin`/`supportMax`),
total mass & weighted aggregation, quotient `pathQuotEquivCardSet`, `IsLegalReordering` and
minimality, and the strict cardinality order `cardPrec` with its key equivalences.
-/

@[expose] public section

namespace Papers.arxiv_2510_02727

open Finset

/-! ### Position Bounds `kMinus`, `kPlus`, and Common Range `cardRange` -/

/-- Lower feasible position bound $k_- = \lceil(k^* - D)/2\rceil$ (`E:Kbounds`). -/
def kMinus (D : ℕ) (kStar : ℤ) : ℤ := (kStar - (D : ℤ) + 1) / 2
/-- Definitional expansion of `kMinus`. -/
theorem kMinus_def (D : ℕ) (kStar : ℤ) : kMinus D kStar = (kStar - (D : ℤ) + 1) / 2 := rfl
/-- Upper feasible position bound $k_+ = \lfloor(D + k^*)/2\rfloor$ (`E:Kbounds`). -/
def kPlus (D : ℕ) (kStar : ℤ) : ℤ := ((D : ℤ) + kStar) / 2
/-- Definitional expansion of `kPlus`. -/
theorem kPlus_def (D : ℕ) (kStar : ℤ) : kPlus D kStar = ((D : ℤ) + kStar) / 2 := rfl
/-- Common feasible integer position range $[k_-, k_+]$ for paths ending at `kStar`. -/
def cardRange (D : ℕ) (kStar : ℤ) : Finset ℤ := Finset.Icc (kMinus D kStar) (kPlus D kStar)
/-- Definitional expansion of `cardRange`. -/
theorem cardRange_def (D : ℕ) (kStar : ℤ) :
    cardRange D kStar = Finset.Icc (kMinus D kStar) (kPlus D kStar) := rfl

/-- Membership characterization for `cardRange`. -/
@[simp] theorem mem_cardRange {D : ℕ} {kStar k : ℤ} :
    k ∈ cardRange D kStar ↔ kMinus D kStar ≤ k ∧ k ≤ kPlus D kStar := Finset.mem_Icc

/-- Sum of lower and upper position bounds equals the terminal position `kStar`. -/
theorem kMinus_add_kPlus (D : ℕ) (kStar : ℤ) : kMinus D kStar + kPlus D kStar = kStar := by
  unfold kMinus kPlus; omega
/-- Reflection symmetry relating `kMinus` at `-kStar` to `-kPlus` at `kStar`. -/
theorem kMinus_eq_neg_kPlus_neg (D : ℕ) (kStar : ℤ) : kMinus D (-kStar) = -kPlus D kStar := by
  unfold kMinus kPlus; omega
/-- Reflection symmetry relating `kPlus` at `-kStar` to `-kMinus` at `kStar`. -/
theorem kPlus_eq_neg_kMinus_neg (D : ℕ) (kStar : ℤ) : kPlus D (-kStar) = -kMinus D kStar := by
  unfold kMinus kPlus; omega

/-- Stage-reduction shift identity for `kMinus`. -/
theorem kMinus_shift {D M : ℕ} (hM : M ≤ D) (kStar : ℤ) :
    kMinus (D - M) (kStar + (M : ℤ)) = kMinus D kStar + (M : ℤ) := by
  unfold kMinus; rw [Int.ofNat_sub hM]; omega
/-- Stage-reduction shift identity for `kPlus`. -/
theorem kPlus_shift {D M : ℕ} (hM : M ≤ D) (kStar : ℤ) :
    kPlus (D - M) (kStar + (M : ℤ)) = kPlus D kStar := by
  unfold kPlus; rw [Int.ofNat_sub hM]; omega

/-- When `|kStar| ≤ D`, `kMinus D kStar ≤ 0`. -/
theorem kMinus_le_zero {D : ℕ} {kStar : ℤ} (h : |kStar| ≤ (D : ℤ)) : kMinus D kStar ≤ 0 := by
  unfold kMinus; rw [abs_le] at h; omega
/-- When `|kStar| ≤ D`, `0 ≤ kPlus D kStar`. -/
theorem zero_le_kPlus {D : ℕ} {kStar : ℤ} (h : |kStar| ≤ (D : ℤ)) : 0 ≤ kPlus D kStar := by
  unfold kPlus; rw [abs_le] at h; omega
/-- When `|kStar| ≤ D`, `kMinus D kStar ≤ kStar`. -/
theorem kMinus_le_kStar {D : ℕ} {kStar : ℤ} (h : |kStar| ≤ (D : ℤ)) : kMinus D kStar ≤ kStar := by
  unfold kMinus; rw [abs_le] at h; omega
/-- When `|kStar| ≤ D`, `kStar ≤ kPlus D kStar`. -/
theorem kStar_le_kPlus {D : ℕ} {kStar : ℤ} (h : |kStar| ≤ (D : ℤ)) : kStar ≤ kPlus D kStar := by
  unfold kPlus; rw [abs_le] at h; omega

/-- Twice `kMinus D kStar` is at least `kStar - D`. -/
theorem two_mul_kMinus_ge (D : ℕ) (kStar : ℤ) : kStar - (D : ℤ) ≤ 2 * kMinus D kStar := by
  unfold kMinus; omega
/-- Twice `kPlus D kStar` is at most `D + kStar`. -/
theorem two_mul_kPlus_le (D : ℕ) (kStar : ℤ) : 2 * kPlus D kStar ≤ (D : ℤ) + kStar := by
  unfold kPlus; omega
/-- Equivalence between `kMinus D kStar ≤ k` and `kStar - D ≤ 2 * k`. -/
theorem kMinus_le_iff {D : ℕ} {kStar k : ℤ} :
    kMinus D kStar ≤ k ↔ kStar - (D : ℤ) ≤ 2 * k := by unfold kMinus; omega
/-- Equivalence between `k ≤ kPlus D kStar` and `2 * k ≤ D + kStar`. -/
theorem le_kPlus_iff {D : ℕ} {kStar k : ℤ} :
    k ≤ kPlus D kStar ↔ 2 * k ≤ (D : ℤ) + kStar := by unfold kPlus; omega

/-- When `|kStar| ≤ D`, `kMinus D kStar ≤ kPlus D kStar`. -/
theorem kMinus_le_kPlus_of_abs_le {D : ℕ} {kStar : ℤ} (h : |kStar| ≤ (D : ℤ)) :
    kMinus D kStar ≤ kPlus D kStar := (kMinus_le_zero h).trans (zero_le_kPlus h)
/-- When `|kStar| ≤ D`, `cardRange D kStar` is nonempty. -/
theorem cardRange_nonempty_of_abs_le {D : ℕ} {kStar : ℤ} (h : |kStar| ≤ (D : ℤ)) :
    (cardRange D kStar).Nonempty := Finset.nonempty_Icc.mpr (kMinus_le_kPlus_of_abs_le h)

/-! ### `VisitCounts` Carrier, `visitCount`, and `cardMap` -/

/-- Position-visit multiplicity vector supported on `cardRange D kStar` (`card_map`). -/
@[ext] structure VisitCounts (D : ℕ) (kStar : ℤ) where
  /-- Visit multiplicity at integer position `k`. -/
  count : ℤ → ℕ
  /-- Multiplicities vanish outside `[k_-, k_+]`. -/
  zero_of_not_mem : ∀ k, k ∉ cardRange D kStar → count k = 0

namespace VisitCounts

/-- Coercion from `VisitCounts D kStar` to functions `ℤ → ℕ`. -/
instance instFunLike (D : ℕ) (kStar : ℤ) : FunLike (VisitCounts D kStar) ℤ ℕ where
  coe c := c.count
  coe_injective _ _ h := VisitCounts.ext h

/-- Evaluation of a constructed `VisitCounts` equals its underlying count function. -/
@[simp] theorem coe_mk {D : ℕ} {kStar : ℤ} (f : ℤ → ℕ)
    (hf : ∀ k, k ∉ cardRange D kStar → f k = 0) (k : ℤ) :
    (⟨f, hf⟩ : VisitCounts D kStar) k = f k := rfl
/-- Normalize field access `c.count k` to function application `c k`. -/
@[simp] theorem count_eq_apply {D : ℕ} {kStar : ℤ} (c : VisitCounts D kStar) (k : ℤ) :
    c.count k = c k := rfl

/-- Visit counts vanish outside `cardRange D kStar`. -/
theorem apply_eq_zero_of_not_mem {D : ℕ} {kStar : ℤ} (c : VisitCounts D kStar)
    {k : ℤ} (hk : k ∉ cardRange D kStar) : c k = 0 := c.zero_of_not_mem k hk
/-- Any positive visit count must occur inside `cardRange D kStar`. -/
theorem mem_cardRange_of_pos {D : ℕ} {kStar : ℤ} (c : VisitCounts D kStar)
    {k : ℤ} (hk : 0 < c k) : k ∈ cardRange D kStar := by
  by_contra hnot; have := c.apply_eq_zero_of_not_mem hnot; omega

/-- Extensionality by values on `cardRange D kStar`. -/
theorem ext_iff_mem_cardRange {D : ℕ} {kStar : ℤ} {c₁ c₂ : VisitCounts D kStar} :
    c₁ = c₂ ↔ ∀ k ∈ cardRange D kStar, c₁ k = c₂ k :=
  ⟨fun h _ _ ↦ h ▸ rfl, fun h ↦ VisitCounts.ext (funext fun k ↦
    if hk : k ∈ cardRange D kStar then h k hk
    else (c₁.zero_of_not_mem k hk).trans (c₂.zero_of_not_mem k hk).symm)⟩

/-- Computable decidable equality on `VisitCounts D kStar` via `cardRange D kStar`. -/
instance instDecidableEq (D : ℕ) (kStar : ℤ) : DecidableEq (VisitCounts D kStar) :=
  fun c₁ c₂ ↦ decidable_of_iff (∀ k ∈ cardRange D kStar, c₁ k = c₂ k) ext_iff_mem_cardRange.symm

/-- Construct a `VisitCounts D kStar` by restricting `f : ℤ → ℕ` to `cardRange D kStar`. -/
def ofFn {D : ℕ} {kStar : ℤ} (f : ℤ → ℕ) : VisitCounts D kStar where
  count k := if kMinus D kStar ≤ k ∧ k ≤ kPlus D kStar then f k else 0
  zero_of_not_mem k hk := by rw [mem_cardRange] at hk; simp [hk]

/-- Evaluation formula for `VisitCounts.ofFn`. -/
@[simp] theorem ofFn_apply {D : ℕ} {kStar : ℤ} (f : ℤ → ℕ) (k : ℤ) :
    (ofFn f : VisitCounts D kStar) k = if k ∈ cardRange D kStar then f k else 0 := by
  simp [ofFn, mem_cardRange]
/-- Evaluation of `VisitCounts.ofFn` on positions inside `cardRange D kStar`. -/
theorem ofFn_apply_of_mem {D : ℕ} {kStar : ℤ} (f : ℤ → ℕ) {k : ℤ}
    (hk : k ∈ cardRange D kStar) : (ofFn f : VisitCounts D kStar) k = f k := by simp [hk]

end VisitCounts

/-- Number of depths `d : Fin (D + 1)` at which walk `p` visits integer position `k`. -/
def visitCount {D : ℕ} (k : ℤ) (p : TrinomialWalk D) : ℕ :=
  (Finset.univ.filter fun d : Fin (D + 1) ↦ p.posProj d = k).card
/-- Definitional expansion of `visitCount`. -/
theorem visitCount_def {D : ℕ} (k : ℤ) (p : TrinomialWalk D) :
    visitCount k p = (Finset.univ.filter fun d : Fin (D + 1) ↦ p.posProj d = k).card := rfl

/-- A position has positive `visitCount` along `p` iff some depth visits it. -/
theorem visitCount_pos_iff {D : ℕ} {k : ℤ} {p : TrinomialWalk D} :
    0 < visitCount k p ↔ ∃ d : Fin (D + 1), p.posProj d = k := by
  simp [visitCount, Finset.card_pos, Finset.Nonempty]

/-- Any position visited by a walk `p ∈ WalksAt D kStar` lies in `cardRange D kStar`. -/
theorem mem_cardRange_of_posProj_eq {D : ℕ} {kStar : ℤ} {p : TrinomialWalk D}
    (hp : p ∈ WalksAt D kStar) {d : Fin (D + 1)} {k : ℤ} (hk : p.posProj d = k) :
    k ∈ cardRange D kStar := by
  rw [mem_WalksAt] at hp
  have h1 := p.abs_posProj_le d; have h2 := abs_endPos_sub_posProj_le p d
  rw [hk] at h1 h2; rw [hp] at h2; rw [abs_le] at h1 h2
  rw [mem_cardRange, kMinus_le_iff, le_kPlus_iff]; omega

/-- For `p ∈ WalksAt D kStar`, `visitCount k p` vanishes outside `cardRange D kStar`. -/
theorem visitCount_eq_zero_of_not_mem {D : ℕ} {kStar : ℤ} {p : TrinomialWalk D}
    (hp : p ∈ WalksAt D kStar) {k : ℤ} (hk : k ∉ cardRange D kStar) : visitCount k p = 0 := by
  by_contra hne; obtain ⟨d, hd⟩ := visitCount_pos_iff.mp (Nat.pos_of_ne_zero hne)
  exact hk (mem_cardRange_of_posProj_eq hp hd)

/-- Reflection across `k = 0` sends visits at `k` to visits at `-k`. -/
theorem visitCount_reflect {D : ℕ} (k : ℤ) (p : TrinomialWalk D) :
    visitCount (-k) p.reflect = visitCount k p := by
  unfold visitCount; congr 1; ext d
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, TrinomialWalk.posProj_reflect]; omega

/-- Cardinality map $\hat{C}_{D, k^*}$ sending a walk to its `VisitCounts D kStar` (`card_map`). -/
def cardMap (D : ℕ) (kStar : ℤ) (p : TrinomialWalk D) : VisitCounts D kStar :=
  VisitCounts.ofFn fun k ↦ visitCount k p
/-- Definitional expansion of `cardMap`. -/
theorem cardMap_def (D : ℕ) (kStar : ℤ) (p : TrinomialWalk D) :
    cardMap D kStar p = VisitCounts.ofFn fun k ↦ visitCount k p := rfl

/-- For `p ∈ WalksAt D kStar`, `cardMap D kStar p k` equals `visitCount k p` at every `k : ℤ`. -/
theorem cardMap_apply_of_mem {D : ℕ} {kStar : ℤ} {p : TrinomialWalk D}
    (hp : p ∈ WalksAt D kStar) (k : ℤ) : cardMap D kStar p k = visitCount k p := by
  unfold cardMap; rw [VisitCounts.ofFn_apply]; split_ifs with hk
  exacts [rfl, (visitCount_eq_zero_of_not_mem hp hk).symm]

/-- Reflection symmetry of `cardMap` at negated endpoints and positions. -/
theorem cardMap_reflect {D : ℕ} {kStar : ℤ} {p : TrinomialWalk D}
    (hp : p ∈ WalksAt D kStar) (k : ℤ) :
    cardMap D (-kStar) p.reflect (-k) = cardMap D kStar p k := by
  have hp' : p.reflect ∈ WalksAt D (-kStar) := by rw [mem_WalksAt] at hp ⊢; simp [hp]
  rw [cardMap_apply_of_mem hp', cardMap_apply_of_mem hp, visitCount_reflect]

/-! ### Cardinality Sets (`cardSet`, `PosCardSet`, `MixedCardSet`) and Actual Support -/

/-- Set $\mathcal{C}_{D, k^*}$ of admissible cardinality vectors (`full_card_set`). -/
noncomputable def cardSet (D : ℕ) (kStar : ℤ) : Finset (VisitCounts D kStar) :=
  (WalksAt D kStar).image (cardMap D kStar)

/-- Set $\mathcal{C}^+_{D, k^*}$ of positive-support cardinality vectors (`set_splitting`). -/
noncomputable def PosCardSet (D : ℕ) (kStar : ℤ) : Finset (VisitCounts D kStar) :=
  @Finset.filter _ (fun c : VisitCounts D kStar ↦ ∀ k ∈ Finset.Icc (kMinus D kStar) (-1), c k = 0)
    (fun _ ↦ Finset.decidableDforallFinset) (cardSet D kStar)

/-- Set $\mathcal{C}^-_{D, k^*}$ of mixed-support cardinality vectors (`set_splitting`). -/
noncomputable def MixedCardSet (D : ℕ) (kStar : ℤ) : Finset (VisitCounts D kStar) :=
  cardSet D kStar \ PosCardSet D kStar

/-- Membership characterization for `cardSet`. -/
@[simp] theorem mem_cardSet {D : ℕ} {kStar : ℤ} {c : VisitCounts D kStar} :
    c ∈ cardSet D kStar ↔ ∃ p ∈ WalksAt D kStar, cardMap D kStar p = c := Finset.mem_image
/-- Every walk in `WalksAt D kStar` maps into `cardSet D kStar`. -/
theorem cardMap_mem_cardSet {D : ℕ} {kStar : ℤ} {p : TrinomialWalk D}
    (hp : p ∈ WalksAt D kStar) : cardMap D kStar p ∈ cardSet D kStar := Finset.mem_image_of_mem _ hp
/-- `PosCardSet D kStar` is a subset of `cardSet D kStar`. -/
theorem PosCardSet_subset_cardSet (D : ℕ) (kStar : ℤ) :
    PosCardSet D kStar ⊆ cardSet D kStar := Finset.filter_subset _ _
/-- `MixedCardSet D kStar` is a subset of `cardSet D kStar`. -/
theorem MixedCardSet_subset_cardSet (D : ℕ) (kStar : ℤ) :
    MixedCardSet D kStar ⊆ cardSet D kStar := Finset.sdiff_subset

/-- Characterization of `PosCardSet D kStar` as vanishing on all negative positions. -/
theorem mem_PosCardSet_iff_neg_eq_zero {D : ℕ} {kStar : ℤ} {c : VisitCounts D kStar} :
    c ∈ PosCardSet D kStar ↔ c ∈ cardSet D kStar ∧ ∀ k < 0, c k = 0 := by
  simp only [PosCardSet, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun ⟨hc, hn⟩ ↦ ⟨hc, fun k hk ↦ if hkm : kMinus D kStar ≤ k then hn k ⟨hkm, by omega⟩
    else c.zero_of_not_mem k (fun hm ↦ hkm (mem_cardRange.mp hm).1)⟩,
    fun ⟨hc, hn⟩ ↦ ⟨hc, fun k hk ↦ hn k (by omega)⟩⟩

/-- Characterization of `MixedCardSet D kStar` by existence of a visited negative position. -/
theorem mem_MixedCardSet_iff {D : ℕ} {kStar : ℤ} {c : VisitCounts D kStar} :
    c ∈ MixedCardSet D kStar ↔
      c ∈ cardSet D kStar ∧ ∃ k ∈ Finset.Icc (kMinus D kStar) (-1), 0 < c k := by
  simp only [MixedCardSet, Finset.mem_sdiff, PosCardSet, Finset.mem_filter]
  refine ⟨fun ⟨hc, hnot⟩ ↦ ⟨hc, by_contra fun hnone ↦ hnot ⟨hc, fun k hk ↦
    Nat.eq_zero_of_le_zero (by push Not at hnone; exact hnone k hk)⟩⟩,
    fun ⟨hc, k, hk, hp⟩ ↦ ⟨hc, fun ⟨_, ha⟩ ↦ by have := ha k hk; omega⟩⟩

/-- `PosCardSet D kStar` equals the image of `PosWalksAt D kStar` (`set_splitting`). -/
theorem PosCardSet_eq_image_PosWalksAt (D : ℕ) (kStar : ℤ) :
    PosCardSet D kStar = (PosWalksAt D kStar).image (cardMap D kStar) := by
  ext c; rw [mem_PosCardSet_iff_neg_eq_zero, mem_cardSet, Finset.mem_image]
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hneg⟩
    refine ⟨p, mem_PosWalksAt.mpr ⟨mem_WalksAt.mp hp, fun d ↦ by
      by_contra hlt; push Not at hlt; have hz := hneg (p.posProj d) hlt
      have hpos : 0 < visitCount (p.posProj d) p := visitCount_pos_iff.mpr ⟨d, rfl⟩
      rw [cardMap_apply_of_mem hp] at hz; omega⟩, rfl⟩
  · rintro ⟨p, hp, rfl⟩; rw [mem_PosWalksAt] at hp
    have hw : p ∈ WalksAt D kStar := mem_WalksAt.mpr hp.1
    refine ⟨⟨p, hw, rfl⟩, fun k hk ↦ ?_⟩; rw [cardMap_apply_of_mem hw]
    by_contra hne; obtain ⟨d, hd⟩ := visitCount_pos_iff.mp (Nat.pos_of_ne_zero hne)
    have := hp.2 d; omega

/-- `PosCardSet D kStar` and `MixedCardSet D kStar` are disjoint (`set_splitting`). -/
theorem disjoint_PosCardSet_MixedCardSet (D : ℕ) (kStar : ℤ) :
    Disjoint (PosCardSet D kStar) (MixedCardSet D kStar) := disjoint_sdiff_self_right
/-- `PosCardSet D kStar` and `MixedCardSet D kStar` partition `cardSet` (`set_splitting`). -/
theorem PosCardSet_union_MixedCardSet (D : ℕ) (kStar : ℤ) :
    PosCardSet D kStar ∪ MixedCardSet D kStar = cardSet D kStar :=
  Finset.union_sdiff_of_subset (PosCardSet_subset_cardSet D kStar)
/-- `PosCardSet D kStar` is empty whenever `kStar < 0` (`set_splitting`). -/
theorem PosCardSet_eq_empty_of_neg {D : ℕ} {kStar : ℤ} (hk : kStar < 0) :
    PosCardSet D kStar = ∅ := by
  rw [PosCardSet_eq_image_PosWalksAt, PosWalksAt_eq_empty_of_neg hk, Finset.image_empty]

/-- Actual occupied positions $\{k \in [k_-, k_+] : c_k > 0\}$ (`eq:actual-support`). -/
def supportSet {D : ℕ} {kStar : ℤ} (c : VisitCounts D kStar) : Finset ℤ :=
  (cardRange D kStar).filter fun k ↦ 0 < c k

/-- Membership in `supportSet c` is equivalent to `0 < c k`. -/
@[simp] theorem mem_supportSet {D : ℕ} {kStar : ℤ} {c : VisitCounts D kStar} {k : ℤ} :
    k ∈ supportSet c ↔ 0 < c k := by
  simp only [supportSet, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun hk ↦ ⟨c.mem_cardRange_of_pos hk, hk⟩⟩

/-- Lowest occupied position $a(c) = \min\{k : c_k > 0\}$, default `0` (`eq:actual-support`). -/
def supportMin {D : ℕ} {kStar : ℤ} (c : VisitCounts D kStar) : ℤ :=
  if h : (supportSet c).Nonempty then (supportSet c).min' h else 0
/-- Highest occupied position $b(c) = \max\{k : c_k > 0\}$, default `0` (`eq:actual-support`). -/
def supportMax {D : ℕ} {kStar : ℤ} (c : VisitCounts D kStar) : ℤ :=
  if h : (supportSet c).Nonempty then (supportSet c).max' h else 0

/-- Position `0` belongs to `supportSet c` for every `c ∈ cardSet D kStar`. -/
theorem zero_mem_supportSet_of_mem_cardSet {D : ℕ} {kStar : ℤ} {c : VisitCounts D kStar}
    (hc : c ∈ cardSet D kStar) : (0 : ℤ) ∈ supportSet c := by
  obtain ⟨p, hp, rfl⟩ := mem_cardSet.mp hc
  rw [mem_supportSet, cardMap_apply_of_mem hp]; exact visitCount_pos_iff.mpr ⟨0, p.posProj_zero⟩
/-- Terminal position `kStar` belongs to `supportSet c` for every `c ∈ cardSet D kStar`. -/
theorem kStar_mem_supportSet_of_mem_cardSet {D : ℕ} {kStar : ℤ} {c : VisitCounts D kStar}
    (hc : c ∈ cardSet D kStar) : kStar ∈ supportSet c := by
  obtain ⟨p, hp, rfl⟩ := mem_cardSet.mp hc; rw [mem_supportSet, cardMap_apply_of_mem hp]
  exact visitCount_pos_iff.mpr ⟨Fin.last D, by rw [p.posProj_last, mem_WalksAt.mp hp]⟩
/-- Every admissible cardinality vector in `cardSet D kStar` has nonempty support. -/
theorem support_nonempty_of_mem_cardSet {D : ℕ} {kStar : ℤ} {c : VisitCounts D kStar}
    (hc : c ∈ cardSet D kStar) : (supportSet c).Nonempty :=
  ⟨0, zero_mem_supportSet_of_mem_cardSet hc⟩

/-- The lowest occupied position never exceeds the highest occupied position. -/
theorem supportMin_le_supportMax {D : ℕ} {kStar : ℤ} (c : VisitCounts D kStar) :
    supportMin c ≤ supportMax c := by
  unfold supportMin supportMax; split_ifs with h; exacts [Finset.min'_le_max' _ h, le_rfl]
/-- Any positive coordinate bounds `supportMin c` from above. -/
theorem supportMin_le_of_pos {D : ℕ} {kStar : ℤ} {c : VisitCounts D kStar} {k : ℤ}
    (hk : 0 < c k) : supportMin c ≤ k := by
  have hm := mem_supportSet.mpr hk
  unfold supportMin; split_ifs with hs; exacts [Finset.min'_le _ _ hm, absurd ⟨k, hm⟩ hs]
/-- Any positive coordinate bounds `supportMax c` from below. -/
theorem le_supportMax_of_pos {D : ℕ} {kStar : ℤ} {c : VisitCounts D kStar} {k : ℤ}
    (hk : 0 < c k) : k ≤ supportMax c := by
  have hm := mem_supportSet.mpr hk
  unfold supportMax; split_ifs with hs; exacts [Finset.le_max' _ _ hm, absurd ⟨k, hm⟩ hs]

/-- For `c ∈ cardSet D kStar`, `supportMin c ≤ 0`. -/
theorem supportMin_le_zero {D : ℕ} {kStar : ℤ} {c : VisitCounts D kStar}
    (hc : c ∈ cardSet D kStar) : supportMin c ≤ 0 :=
  supportMin_le_of_pos (mem_supportSet.mp (zero_mem_supportSet_of_mem_cardSet hc))
/-- For `c ∈ cardSet D kStar`, `0 ≤ supportMax c`. -/
theorem zero_le_supportMax {D : ℕ} {kStar : ℤ} {c : VisitCounts D kStar}
    (hc : c ∈ cardSet D kStar) : 0 ≤ supportMax c :=
  le_supportMax_of_pos (mem_supportSet.mp (zero_mem_supportSet_of_mem_cardSet hc))
/-- For `c ∈ cardSet D kStar`, `kStar ≤ supportMax c`. -/
theorem kStar_le_supportMax {D : ℕ} {kStar : ℤ} {c : VisitCounts D kStar}
    (hc : c ∈ cardSet D kStar) : kStar ≤ supportMax c :=
  le_supportMax_of_pos (mem_supportSet.mp (kStar_mem_supportSet_of_mem_cardSet hc))

/-- When `supportSet c` is nonempty, `0 < c (supportMin c)`. -/
theorem apply_supportMin_pos {D : ℕ} {kStar : ℤ} {c : VisitCounts D kStar}
    (hs : (supportSet c).Nonempty) : 0 < c (supportMin c) := by
  unfold supportMin; split_ifs; exact mem_supportSet.mp (Finset.min'_mem _ hs)
/-- When `supportSet c` is nonempty, `0 < c (supportMax c)`. -/
theorem apply_supportMax_pos {D : ℕ} {kStar : ℤ} {c : VisitCounts D kStar}
    (hs : (supportSet c).Nonempty) : 0 < c (supportMax c) := by
  unfold supportMax; split_ifs; exact mem_supportSet.mp (Finset.max'_mem _ hs)
/-- When `supportSet c` is nonempty, `supportMin c ∈ cardRange D kStar`. -/
theorem supportMin_mem_cardRange {D : ℕ} {kStar : ℤ} {c : VisitCounts D kStar}
    (hs : (supportSet c).Nonempty) : supportMin c ∈ cardRange D kStar :=
  c.mem_cardRange_of_pos (apply_supportMin_pos hs)
/-- When `supportSet c` is nonempty, `supportMax c ∈ cardRange D kStar`. -/
theorem supportMax_mem_cardRange {D : ℕ} {kStar : ℤ} {c : VisitCounts D kStar}
    (hs : (supportSet c).Nonempty) : supportMax c ∈ cardRange D kStar :=
  c.mem_cardRange_of_pos (apply_supportMax_pos hs)

/-- Every position strictly below `supportMin c` has zero visit count. -/
theorem apply_eq_zero_of_lt_supportMin {D : ℕ} {kStar : ℤ} {c : VisitCounts D kStar}
    {k : ℤ} (hk : k < supportMin c) : c k = 0 := by
  by_contra hne; have := supportMin_le_of_pos (Nat.pos_of_ne_zero hne); omega
/-- Every position strictly above `supportMax c` has zero visit count. -/
theorem apply_eq_zero_of_supportMax_lt {D : ℕ} {kStar : ℤ} {c : VisitCounts D kStar}
    {k : ℤ} (hk : supportMax c < k) : c k = 0 := by
  by_contra hne; have := le_supportMax_of_pos (Nat.pos_of_ne_zero hne); omega

/-- An admissible vector `c ∈ cardSet D kStar` is positive iff `supportMin c = 0`. -/
theorem mem_PosCardSet_iff_supportMin_eq_zero {D : ℕ} {kStar : ℤ} {c : VisitCounts D kStar}
    (hc : c ∈ cardSet D kStar) : c ∈ PosCardSet D kStar ↔ supportMin c = 0 := by
  rw [mem_PosCardSet_iff_neg_eq_zero]
  refine ⟨fun ⟨_, hneg⟩ ↦ le_antisymm (supportMin_le_zero hc) ?_,
    fun hmin ↦ ⟨hc, fun k hk ↦ apply_eq_zero_of_lt_supportMin (hmin ▸ hk)⟩⟩
  have hs := support_nonempty_of_mem_cardSet hc; unfold supportMin; split_ifs
  refine Finset.le_min' _ _ _ fun k hk ↦ by
    by_contra hlt; push Not at hlt; have := hneg k hlt; have := mem_supportSet.mp hk; omega

/-- An admissible vector `c ∈ cardSet D kStar` is mixed iff `supportMin c < 0`. -/
theorem mem_MixedCardSet_iff_supportMin_lt_zero {D : ℕ} {kStar : ℤ} {c : VisitCounts D kStar}
    (hc : c ∈ cardSet D kStar) : c ∈ MixedCardSet D kStar ↔ supportMin c < 0 := by
  have hle := supportMin_le_zero hc
  rw [show c ∈ MixedCardSet D kStar ↔ c ∈ cardSet D kStar ∧ c ∉ PosCardSet D kStar from
    Finset.mem_sdiff, mem_PosCardSet_iff_supportMin_eq_zero hc]
  exact ⟨fun ⟨_, hne⟩ ↦ lt_of_le_of_ne hle hne, fun hlt ↦ ⟨hc, ne_of_lt hlt⟩⟩

/-! ### Total Mass, Weighted Aggregation, Common Range, Quotient, and Minimality -/

/-- Position-weighted aggregation identity (`E:efficientaggregation`). -/
theorem sum_posProj_eq_sum_cardMap {R : Type*} [AddCommMonoid R] {D : ℕ} {kStar : ℤ}
    {p : TrinomialWalk D} (hp : p ∈ WalksAt D kStar) (v : ℤ → R) :
    ∑ d : Fin (D + 1), v (p.posProj d) =
      ∑ k ∈ cardRange D kStar, cardMap D kStar p k • v k := by
  have hmaps : ∀ d ∈ (Finset.univ : Finset (Fin (D + 1))), p.posProj d ∈ cardRange D kStar :=
    fun d _ ↦ mem_cardRange_of_posProj_eq hp rfl
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun d ↦ v (p.posProj d))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [cardMap_apply_of_mem hp, Finset.sum_congr rfl fun d hd ↦ by
    rw [(Finset.mem_filter.mp hd).2], Finset.sum_const, visitCount]

/-- Semiring-multiplication form of position-weighted aggregation (`E:efficientaggregation`). -/
theorem sum_posProj_eq_sum_cardMap_mul {R : Type*} [Semiring R] {D : ℕ} {kStar : ℤ}
    {p : TrinomialWalk D} (hp : p ∈ WalksAt D kStar) (v : ℤ → R) :
    ∑ d : Fin (D + 1), v (p.posProj d) =
      ∑ k ∈ cardRange D kStar, (cardMap D kStar p k : R) * v k := by
  rw [sum_posProj_eq_sum_cardMap hp v]; exact Finset.sum_congr rfl fun k _ ↦ nsmul_eq_mul _ _

/-- Total mass of `cardMap D kStar p` over `cardRange D kStar` equals `D + 1` (`E:totalmass`). -/
theorem sum_cardMap_eq {D : ℕ} {kStar : ℤ} {p : TrinomialWalk D} (hp : p ∈ WalksAt D kStar) :
    ∑ k ∈ cardRange D kStar, cardMap D kStar p k = D + 1 := by
  simpa using (sum_posProj_eq_sum_cardMap (R := ℕ) hp (fun _ ↦ (1 : ℕ))).symm
/-- Total mass of `visitCount k p` over `cardRange D kStar` equals `D + 1` (`E:totalmass`). -/
theorem sum_visitCount_eq {D : ℕ} {kStar : ℤ} {p : TrinomialWalk D} (hp : p ∈ WalksAt D kStar) :
    ∑ k ∈ cardRange D kStar, visitCount k p = D + 1 :=
  (Finset.sum_congr rfl fun k _ ↦ (cardMap_apply_of_mem hp k).symm).trans (sum_cardMap_eq hp)
/-- Every admissible vector in `cardSet D kStar` has total mass `D + 1` (`E:totalmass`). -/
theorem sum_eq_succ_of_mem_cardSet {D : ℕ} {kStar : ℤ} {c : VisitCounts D kStar}
    (hc : c ∈ cardSet D kStar) : ∑ k ∈ cardRange D kStar, c k = D + 1 := by
  obtain ⟨p, hp, rfl⟩ := mem_cardSet.mp hc; exact sum_cardMap_eq hp

private theorem sum_fin_lt (D m : ℕ) (hm : m ≤ D) (c : ℤ) :
    (∑ i : Fin D, if i.1 < m then c else 0) = (m : ℤ) * c := by
  have h : (Finset.univ.filter fun i : Fin D ↦ i.1 < m).map ⟨Fin.val, Fin.val_injective⟩ =
      Finset.range m := Finset.ext fun x ↦ by
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Finset.mem_range]
    exact ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ⟨⟨x, lt_of_lt_of_le hx hm⟩, hx, rfl⟩⟩
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    ← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, h, Finset.card_range]

/-- Common position range characterization (`proof_er`): for `|kStar| ≤ D`, positions visited with
positive multiplicity by walks in `WalksAt D kStar` form `cardRange D kStar`. -/
theorem mem_cardRange_iff_exists_visitCount_pos {D : ℕ} {kStar : ℤ}
    (habs : |kStar| ≤ (D : ℤ)) (k : ℤ) :
    k ∈ cardRange D kStar ↔ ∃ p ∈ WalksAt D kStar, 0 < visitCount k p := by
  refine ⟨fun hk ↦ ?_, fun ⟨p, hp, hpos⟩ ↦
    let ⟨_, hd⟩ := visitCount_pos_iff.mp hpos; mem_cardRange_of_posProj_eq hp hd⟩
  rw [mem_cardRange, kMinus_le_iff, le_kPlus_iff] at hk; rw [abs_le] at habs
  let a := k.natAbs; let b := (kStar - k).natAbs
  have hab : a + b ≤ D := by
    have := Int.natCast_natAbs k; have := Int.natCast_natAbs (kStar - k); omega
  let c1 : ℤ := if 0 ≤ k then 1 else -1; let c2 : ℤ := if k ≤ kStar then 1 else -1
  let s : Fin D → TriStep := fun i ↦ if i.1 < a then (if 0 ≤ k then TriStep.up else TriStep.down)
    else if i.1 < a + b then (if k ≤ kStar then TriStep.up else TriStep.down) else TriStep.stay
  have hs_val : ∀ i : Fin D, (s i).1 = (if i.1 < a then c1 else 0) +
      ((if i.1 < a + b then c2 else 0) - (if i.1 < a then c2 else 0)) := fun i ↦ by
    by_cases h1 : i.1 < a <;> by_cases h2 : i.1 < a + b <;>
      by_cases h0 : 0 ≤ k <;> by_cases hks : k ≤ kStar <;> simp [s, c1, c2, h1, h2, h0, hks] <;>
      omega
  have ha_mul : (a : ℤ) * c1 = k := by have := Int.natCast_natAbs k; dsimp [c1]; split_ifs <;> omega
  have hb_mul : (b : ℤ) * c2 = kStar - k := by
    have := Int.natCast_natAbs (kStar - k); dsimp [c2]; split_ifs <;> omega
  refine ⟨TrinomialWalk.ofSteps s, ?_, visitCount_pos_iff.mpr ⟨⟨a, by omega⟩, ?_⟩⟩
  · rw [mem_WalksAt, TrinomialWalk.endPos_ofSteps]
    simp_rw [hs_val, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      sum_fin_lt D a (by omega) c1, sum_fin_lt D (a + b) hab c2, sum_fin_lt D a (by omega) c2,
      ha_mul]
    push_cast; linarith [hb_mul]
  · rw [TrinomialWalk.posProj_ofSteps]
    change (∑ i : Fin D, if i.1 < a then (s i).1 else 0) = k
    rw [Finset.sum_congr rfl fun i _ ↦ show (if i.1 < a then (s i).1 else 0) =
      if i.1 < a then c1 else 0 from by
        by_cases hi : i.1 < a <;> by_cases h0 : 0 ≤ k <;> simp [s, c1, hi, h0],
      sum_fin_lt D a (by omega) c1, ha_mul]

/-- Cardinality equivalence relation on `WalksAt D kStar` (`equivalence_relation`). -/
def pathSetoid (D : ℕ) (kStar : ℤ) : Setoid { p : TrinomialWalk D // p ∈ WalksAt D kStar } where
  r p q := cardMap D kStar p.1 = cardMap D kStar q.1
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩

/-- Characterization of `pathSetoid` equivalence (`equivalence_relation`). -/
@[simp] theorem pathSetoid_r {D : ℕ} {kStar : ℤ}
    {p q : { p : TrinomialWalk D // p ∈ WalksAt D kStar }} :
    (pathSetoid D kStar).r p q ↔ cardMap D kStar p.1 = cardMap D kStar q.1 := Iff.rfl

/-- Bijection between `Quotient (pathSetoid D kStar)` and `cardSet D kStar` (`proof_er`). -/
noncomputable def pathQuotEquivCardSet (D : ℕ) (kStar : ℤ) :
    Quotient (pathSetoid D kStar) ≃ { c : VisitCounts D kStar // c ∈ cardSet D kStar } where
  toFun := Quotient.lift (fun p ↦ ⟨cardMap D kStar p.1, cardMap_mem_cardSet p.2⟩)
    (fun _ _ h ↦ Subtype.ext h)
  invFun c := let h := mem_cardSet.mp c.2; ⟦⟨h.choose, h.choose_spec.1⟩⟧
  left_inv q := Quotient.inductionOn q fun p ↦
    Quotient.sound (mem_cardSet.mp (cardMap_mem_cardSet p.2)).choose_spec.2
  right_inv c := Subtype.ext (mem_cardSet.mp c.2).choose_spec.2
/-- Evaluation of `pathQuotEquivCardSet` on a quotient class `⟦p⟧`. -/
@[simp] theorem pathQuotEquivCardSet_mk {D : ℕ} {kStar : ℤ}
    (p : { p : TrinomialWalk D // p ∈ WalksAt D kStar }) :
    (pathQuotEquivCardSet D kStar ⟦p⟧).1 = cardMap D kStar p.1 := rfl

/-- Depth-reordered position sequence `d ↦ p.posProj (R.symm d)` (`proof_er`). -/
def reorderedPosSeq {D : ℕ} (p : TrinomialWalk D) (R : Equiv.Perm (Fin (D + 1)))
    (d : Fin (D + 1)) : ℤ := p.posProj (R.symm d)

/-- `R` is a legal reordering for `p` when `reorderedPosSeq p R` lies in `WalksAt D kStar`. -/
def IsLegalReordering (D : ℕ) (kStar : ℤ) (p : TrinomialWalk D)
    (R : Equiv.Perm (Fin (D + 1))) : Prop :=
  ∃ q ∈ WalksAt D kStar, q.posProj = reorderedPosSeq p R

/-- Explicit boundary and step-increment characterization of `IsLegalReordering`. -/
theorem isLegalReordering_iff {D : ℕ} {kStar : ℤ} {p : TrinomialWalk D}
    {R : Equiv.Perm (Fin (D + 1))} :
    IsLegalReordering D kStar p R ↔ reorderedPosSeq p R 0 = 0 ∧
      reorderedPosSeq p R (Fin.last D) = kStar ∧
      ∀ d : Fin D, |reorderedPosSeq p R d.succ - reorderedPosSeq p R d.castSucc| ≤ 1 := by
  refine ⟨fun ⟨q, hq, heq⟩ ↦ heq ▸ ⟨q.posProj_zero, by rw [q.posProj_last, mem_WalksAt.mp hq],
    q.posProj_step_abs_le⟩, fun ⟨h0, hlast, hstep⟩ ↦ ?_⟩
  let q := (TrinomialWalk.walkEquivPosSeq D).symm ⟨reorderedPosSeq p R, h0, hstep⟩
  refine ⟨q, ?_, funext fun d ↦ TrinomialWalk.walkEquivPosSeq_symm_posProj _ d⟩
  rw [mem_WalksAt, ← q.posProj_last, TrinomialWalk.walkEquivPosSeq_symm_posProj]; exact hlast

/-- Cardinality classes coincide exactly with legal reorderings (`proof_er`). -/
theorem cardMap_eq_iff_exists_isLegalReordering {D : ℕ} {kStar : ℤ} {p q : TrinomialWalk D}
    (hp : p ∈ WalksAt D kStar) (hq : q ∈ WalksAt D kStar) :
    cardMap D kStar q = cardMap D kStar p ↔
      ∃ R : Equiv.Perm (Fin (D + 1)), IsLegalReordering D kStar p R ∧
        q.posProj = reorderedPosSeq p R := by
  refine ⟨fun hcard ↦ ?_, fun ⟨R, _, hproj⟩ ↦ by
    apply DFunLike.ext; intro k; rw [cardMap_apply_of_mem hq, cardMap_apply_of_mem hp]
    refine Finset.card_equiv R.symm fun d ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [congrFun hproj d]; rfl⟩
  have hcnt : ∀ k : ℤ, Fintype.card { d : Fin (D + 1) // p.posProj d = k } =
      Fintype.card { d : Fin (D + 1) // q.posProj d = k } := fun k ↦ by
    have hk := DFunLike.congr_fun hcard k
    rw [cardMap_apply_of_mem hq, cardMap_apply_of_mem hp] at hk
    rw [Fintype.card_subtype, Fintype.card_subtype]; exact hk.symm
  let φ := fun k : ℤ ↦ Fintype.equivOfCardEq (hcnt k)
  let R : Equiv.Perm (Fin (D + 1)) := (Equiv.sigmaFiberEquiv p.posProj).symm.trans
    ((Equiv.sigmaCongrRight φ).trans (Equiv.sigmaFiberEquiv q.posProj))
  have hstep : ∀ x, q.posProj (R x) = p.posProj x := fun x ↦ (φ (p.posProj x) ⟨x, rfl⟩).2
  have hproj : q.posProj = reorderedPosSeq p R := by
    ext d; rw [reorderedPosSeq, ← hstep (R.symm d), R.apply_symm_apply]
  exact ⟨R, ⟨q, hq, hproj⟩, hproj⟩

/-- `pathSetoid D kStar` is itself invariant under legal reorderings (`thm:minimality`). -/
theorem pathSetoid_reordering_invariant {D : ℕ} {kStar : ℤ}
    (p q : { p : TrinomialWalk D // p ∈ WalksAt D kStar }) (R : Equiv.Perm (Fin (D + 1)))
    (hR : q.1.posProj = reorderedPosSeq p.1 R) : (pathSetoid D kStar).r p q := by
  rw [pathSetoid_r, eq_comm, cardMap_eq_iff_exists_isLegalReordering p.2 q.2]
  exact ⟨R, ⟨q.1, q.2, hR⟩, hR⟩

/-- Minimality (`thm:minimality`): `pathSetoid D kStar` refines every reordering-invariant
equivalence relation `S` on `WalksAt D kStar`. -/
theorem pathSetoid_le_of_reordering_invariant {D : ℕ} {kStar : ℤ}
    (S : Setoid { p : TrinomialWalk D // p ∈ WalksAt D kStar })
    (hS : ∀ (p q : { p : TrinomialWalk D // p ∈ WalksAt D kStar })
      (R : Equiv.Perm (Fin (D + 1))), q.1.posProj = reorderedPosSeq p.1 R → S.r p q) :
    pathSetoid D kStar ≤ S := fun p q hpq ↦ by
  rw [pathSetoid_r, eq_comm, cardMap_eq_iff_exists_isLegalReordering p.2 q.2] at hpq
  obtain ⟨R, _, hR⟩ := hpq; exact hS p q R hR

/-! ### Cardinality-Tuple Order `cardPrec` and Stage-Compatible Keys -/

/-- Positions of `cardRange D kStar` listed in descending order $k_+, k_+ - 1, \dots, k_-$. -/
def descPosList (D : ℕ) (kStar : ℤ) : List ℤ :=
  (List.range (kPlus D kStar + 1 - kMinus D kStar).toNat).map fun i : ℕ ↦ kPlus D kStar - (i : ℤ)
/-- Visit counts $(c_{k_+}, c_{k_+ - 1}, \dots, c_{k_-})$ in descending position order. -/
def descCountList {D : ℕ} {kStar : ℤ} (c : VisitCounts D kStar) : List ℕ :=
  (descPosList D kStar).map c
/-- Key $\Phi(c) = (a(c), (c_{k_+}, \dots, c_{k_-}))$ (`eq:cardinality-order-key`). -/
def cardKey {D : ℕ} {kStar : ℤ} (c : VisitCounts D kStar) : ℤ × List ℕ :=
  (supportMin c, descCountList c)
/-- Nonnegative positions $I_+ = (k_+, \dots, 0)$ (`eq:stage-index-blocks`). -/
def posDescPosList (D : ℕ) (kStar : ℤ) : List ℤ :=
  (List.range (kPlus D kStar + 1).toNat).map fun i : ℕ ↦ kPlus D kStar - (i : ℤ)
/-- Negative positions $I_- = (-1, \dots, k_-)$ (`eq:stage-index-blocks`). -/
def negDescPosList (D : ℕ) (kStar : ℤ) : List ℤ :=
  (List.range (-kMinus D kStar).toNat).map fun i : ℕ ↦ -1 - (i : ℤ)
/-- Nonnegative-block counts $(c_k)_{k \in I_+}$ (`eq:stage-cardinality-key`). -/
def posDescCountList {D : ℕ} {kStar : ℤ} (c : VisitCounts D kStar) : List ℕ :=
  (posDescPosList D kStar).map c
/-- Negative-block counts $(c_k)_{k \in I_-}$ (`eq:stage-cardinality-key`). -/
def negDescCountList {D : ℕ} {kStar : ℤ} (c : VisitCounts D kStar) : List ℕ :=
  (negDescPosList D kStar).map c
/-- Stage key $(a(c); (c_k)_{k \in I_+}; (c_k)_{k \in I_-})$ (`eq:stage-cardinality-key`). -/
def stageCardKey {D : ℕ} {kStar : ℤ} (c : VisitCounts D kStar) : ℤ × List ℕ × List ℕ :=
  (supportMin c, posDescCountList c, negDescCountList c)

/-- Strict lexicographic cardinality-tuple order `c₁ ≺_card c₂` (`eq:cardinality-order`). -/
def cardPrec {D : ℕ} {kStar : ℤ} (c₁ c₂ : VisitCounts D kStar) : Prop :=
  supportMin c₁ < supportMin c₂ ∨
    (supportMin c₁ = supportMin c₂ ∧ ∃ k ∈ cardRange D kStar,
      (∀ j ∈ cardRange D kStar, k < j → c₁ j = c₂ j) ∧ c₁ k < c₂ k)
/-- Computable decidability of `cardPrec`. -/
instance instDecidableRelCardPrec (D : ℕ) (kStar : ℤ) :
    DecidableRel (cardPrec (D := D) (kStar := kStar)) := fun c₁ c₂ ↦
  inferInstanceAs (Decidable (supportMin c₁ < supportMin c₂ ∨
    (supportMin c₁ = supportMin c₂ ∧ ∃ k ∈ cardRange D kStar,
      (∀ j ∈ cardRange D kStar, k < j → c₁ j = c₂ j) ∧ c₁ k < c₂ k)))

private theorem list_lex_cons_cons {α : Type*} {r : α → α → Prop} (x y : α) (xs ys : List α) :
    List.Lex r (x :: xs) (y :: ys) ↔ r x y ∨ x = y ∧ List.Lex r xs ys :=
  ⟨fun h ↦ by cases h with | rel h => exact Or.inl h | cons h => exact Or.inr ⟨rfl, h⟩,
   fun h ↦ by rcases h with h | ⟨rfl, h⟩; exacts [List.Lex.rel h, List.Lex.cons h]⟩
private theorem pairwise_gt_map_sub (a : ℤ) (n : ℕ) :
    List.Pairwise (· > ·) ((List.range n).map fun i : ℕ ↦ a - (i : ℤ)) :=
  List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by simp at hi hj ⊢; omega
private theorem list_lex_map_iff_of_pairwise_gt {l : List ℤ} (hl : List.Pairwise (· > ·) l)
    (f g : ℤ → ℕ) :
    List.Lex (· < ·) (l.map f) (l.map g) ↔
      ∃ k ∈ l, (∀ j ∈ l, k < j → f j = g j) ∧ f k < g k := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.pairwise_cons] at hl; rw [List.map_cons, List.map_cons, list_lex_cons_cons, ih hl.2]
    refine ⟨?_, fun ⟨k, hk, hall, hlt⟩ ↦ (List.mem_cons.mp hk).elim (fun h ↦ Or.inl (h ▸ hlt))
      fun hk' ↦ Or.inr ⟨hall a List.mem_cons_self (hl.1 k hk'), k, hk',
        fun j hj hkj ↦ hall j (List.mem_cons_of_mem a hj) hkj, hlt⟩⟩
    rintro (hlt | ⟨heq, k, hk, hall, hlt⟩)
    · exact ⟨a, List.mem_cons_self, fun j hj h ↦ (List.mem_cons.mp hj).elim
        (fun e ↦ absurd (e ▸ h) (lt_irrefl _))
        (fun hj' ↦ absurd h (not_lt_of_gt (hl.1 j hj'))), hlt⟩
    · exact ⟨k, List.mem_cons_of_mem a hk, fun j hj hkj ↦ (List.mem_cons.mp hj).elim
        (fun e ↦ e ▸ heq) (fun hj' ↦ hall j hj' hkj), hlt⟩
private theorem mem_descPosList_iff (D : ℕ) (kStar k : ℤ) :
    k ∈ descPosList D kStar ↔ k ∈ cardRange D kStar := by
  simp only [descPosList, List.mem_map, List.mem_range, mem_cardRange]
  exact ⟨fun ⟨_, _, h⟩ ↦ by omega, fun ⟨_, _⟩ ↦ ⟨(kPlus D kStar - k).toNat, by omega, by omega⟩⟩
private theorem mem_posDescPosList_iff (D : ℕ) (kStar k : ℤ) :
    k ∈ posDescPosList D kStar ↔ k ∈ Finset.Icc 0 (kPlus D kStar) := by
  simp only [posDescPosList, List.mem_map, List.mem_range, Finset.mem_Icc]
  exact ⟨fun ⟨_, _, h⟩ ↦ by omega, fun ⟨_, _⟩ ↦ ⟨(kPlus D kStar - k).toNat, by omega, by omega⟩⟩
private theorem descPosList_eq_pos_append_neg {D : ℕ} {kStar : ℤ} (habs : |kStar| ≤ (D : ℤ)) :
    descPosList D kStar = posDescPosList D kStar ++ negDescPosList D kStar := by
  have hkminus := kMinus_le_zero habs; have hkplus := zero_le_kPlus habs
  unfold descPosList posDescPosList negDescPosList
  rw [show (kPlus D kStar + 1 - kMinus D kStar).toNat =
      (kPlus D kStar + 1).toNat + (-kMinus D kStar).toNat by omega,
    List.range_add, List.map_append, List.map_map]
  refine congrArg (_ ++ ·) (List.map_congr_left fun i _ ↦ ?_)
  dsimp only [Function.comp_def]; push_cast
  rw [show ((kPlus D kStar + 1).toNat : ℤ) = kPlus D kStar + 1 by omega]; ring
private theorem list_lex_append_iff {α : Type*} {r : α → α → Prop}
    {u₁ u₂ v₁ v₂ : List α} (hu : u₁.length = u₂.length) :
    List.Lex r (u₁ ++ v₁) (u₂ ++ v₂) ↔ List.Lex r u₁ u₂ ∨ (u₁ = u₂ ∧ List.Lex r v₁ v₂) := by
  induction u₁ generalizing u₂ with
  | nil => cases u₂ with | nil => simp | cons => simp at hu
  | cons a₁ t₁ ih => cases u₂ with | nil => simp at hu | cons a₂ t₂ =>
    simp only [List.cons_append, list_lex_cons_cons, ih (Nat.succ.inj hu)]; aesop

/-- Equivalence between `cardPrec` and the product-lexicographic order on `cardKey`
(`eq:cardinality-order-key`, `eq:cardinality-order`). -/
theorem cardPrec_iff_prodLex {D : ℕ} {kStar : ℤ} (c₁ c₂ : VisitCounts D kStar) :
    cardPrec c₁ c₂ ↔ Prod.Lex (· < ·) (List.Lex (· < ·)) (cardKey c₁) (cardKey c₂) := by
  rw [Prod.lex_def]; unfold cardPrec cardKey descCountList; dsimp only
  have hpw : List.Pairwise (· > ·) (descPosList D kStar) := pairwise_gt_map_sub _ _
  rw [list_lex_map_iff_of_pairwise_gt hpw]; simp only [mem_descPosList_iff]

/-- Equivalence between `cardPrec` and the stage-compatible lexicographic key `stageCardKey`
(`eq:stage-cardinality-key`). -/
theorem cardPrec_iff_stageLex {D : ℕ} {kStar : ℤ} (habs : |kStar| ≤ (D : ℤ))
    (c₁ c₂ : VisitCounts D kStar) :
    cardPrec c₁ c₂ ↔ Prod.Lex (· < ·) (Prod.Lex (List.Lex (· < ·)) (List.Lex (· < ·)))
      (stageCardKey c₁) (stageCardKey c₂) := by
  rw [cardPrec_iff_prodLex, Prod.lex_def, Prod.lex_def, Prod.lex_def]
  unfold cardKey stageCardKey descCountList posDescCountList negDescCountList
  rw [descPosList_eq_pos_append_neg habs, List.map_append, List.map_append,
    list_lex_append_iff (by simp)]

/-- Characterization of `cardPrec` via colexicographic order (`Mathlib.Order.PiLex`). -/
theorem cardPrec_iff_colex {D : ℕ} {kStar : ℤ} (c₁ c₂ : VisitCounts D kStar) :
    cardPrec c₁ c₂ ↔ supportMin c₁ < supportMin c₂ ∨
      (supportMin c₁ = supportMin c₂ ∧ toColex c₁.count < toColex c₂.count) := by
  unfold cardPrec; refine or_congr_right (and_congr_right fun _ ↦ ?_)
  change (∃ k ∈ cardRange D kStar, (∀ j ∈ cardRange D kStar, k < j → c₁ j = c₂ j) ∧ c₁ k < c₂ k)
    ↔ Pi.Lex (· > ·) (· < ·) c₁.count c₂.count
  exact ⟨fun ⟨k, _, hall, hk⟩ ↦ ⟨k, fun j hj ↦ if hjm : j ∈ cardRange D kStar then hall j hjm hj
    else (c₁.zero_of_not_mem j hjm).trans (c₂.zero_of_not_mem j hjm).symm, hk⟩,
    fun ⟨k, hall, hk⟩ ↦ ⟨k, c₂.mem_cardRange_of_pos (Nat.zero_lt_of_lt hk),
      fun j _ hj ↦ hall j hj, hk⟩⟩

/-- The cardinality comparison key `cardKey` is injective (`rem:stage-cardinality-order`). -/
theorem cardKey_injective (D : ℕ) (kStar : ℤ) :
    Function.Injective (cardKey (D := D) (kStar := kStar)) := fun c₁ c₂ h ↦ by
  have hdesc : (descPosList D kStar).map c₁ = (descPosList D kStar).map c₂ := congrArg Prod.snd h
  rw [VisitCounts.ext_iff_mem_cardRange]; intro k hk
  obtain ⟨idx, hlt, hget⟩ := List.mem_iff_getElem.mp ((mem_descPosList_iff D kStar k).mpr hk)
  simpa [hlt, hget] using congrArg (·[idx]?) hdesc

/-- `cardPrec` is irreflexive. -/
theorem cardPrec_irrefl {D : ℕ} {kStar : ℤ} (c : VisitCounts D kStar) : ¬ cardPrec c c := by
  rintro (hlt | ⟨_, k, _, _, hk⟩); exacts [lt_irrefl _ hlt, lt_irrefl _ hk]
/-- `cardPrec` is transitive. -/
theorem cardPrec_trans {D : ℕ} {kStar : ℤ} {c₁ c₂ c₃ : VisitCounts D kStar}
    (h12 : cardPrec c₁ c₂) (h23 : cardPrec c₂ c₃) : cardPrec c₁ c₃ := by
  rcases h12 with hm12 | ⟨hm12, k₁, hk₁, hall₁, hlt₁⟩
  · rcases h23 with hm23 | ⟨hm23, _⟩; exacts [Or.inl (lt_trans hm12 hm23), Or.inl (hm23 ▸ hm12)]
  · rcases h23 with hm23 | ⟨hm23, k₂, hk₂, hall₂, hlt₂⟩
    · exact Or.inl (hm12 ▸ hm23)
    · refine Or.inr ⟨hm12.trans hm23, ?_⟩
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · exact ⟨k₂, hk₂, fun j hj hkj ↦ (hall₁ j hj (lt_trans hlt hkj)).trans (hall₂ j hj hkj),
          hall₁ k₂ hk₂ hlt ▸ hlt₂⟩
      · exact ⟨k₁, hk₁, fun j hj hkj ↦ (hall₁ j hj hkj).trans (hall₂ j hj hkj), hlt₁.trans hlt₂⟩
      · exact ⟨k₁, hk₁, fun j hj hkj ↦ (hall₁ j hj hkj).trans (hall₂ j hj (lt_trans hgt hkj)),
          hall₂ k₁ hk₁ hgt ▸ hlt₁⟩
/-- `cardPrec` is asymmetric. -/
theorem cardPrec_asymm {D : ℕ} {kStar : ℤ} {c₁ c₂ : VisitCounts D kStar}
    (h12 : cardPrec c₁ c₂) (h21 : cardPrec c₂ c₁) : False :=
  cardPrec_irrefl c₁ (cardPrec_trans h12 h21)

/-- `cardPrec` is trichotomous on `VisitCounts D kStar` (and in particular on `cardSet D kStar`). -/
theorem cardPrec_trichotomous {D : ℕ} {kStar : ℤ} (c₁ c₂ : VisitCounts D kStar) :
    cardPrec c₁ c₂ ∨ c₁ = c₂ ∨ cardPrec c₂ c₁ := by
  rcases lt_trichotomy (supportMin c₁) (supportMin c₂) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · let S := (cardRange D kStar).filter fun k ↦ c₁ k ≠ c₂ k
    by_cases hS : S.Nonempty
    · let k := S.max' hS; have hkS := Finset.mem_filter.mp (Finset.max'_mem S hS)
      have hall : ∀ j ∈ cardRange D kStar, k < j → c₁ j = c₂ j := fun j hjR hkj ↦ by
        by_contra hjne; have := Finset.le_max' S j (Finset.mem_filter.mpr ⟨hjR, hjne⟩); omega
      rcases lt_or_gt_of_ne hkS.2 with h12 | h21
      exacts [Or.inl (Or.inr ⟨heq, k, hkS.1, hall, h12⟩),
        Or.inr (Or.inr (Or.inr ⟨heq.symm, k, hkS.1, fun j hj hkj ↦ (hall j hj hkj).symm, h21⟩))]
    · exact Or.inr (Or.inl (VisitCounts.ext_iff_mem_cardRange.mpr fun k hk ↦ by
        by_contra hne; exact hS ⟨k, Finset.mem_filter.mpr ⟨hk, hne⟩⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

/-- Restriction of `cardPrec` to `PosCardSet D kStar` compares nonnegative positions `[0, kPlus]`
(`card_ordering`, `rem:stage-cardinality-order`). -/
theorem cardPrec_posCardSet_iff {D : ℕ} {kStar : ℤ} {c₁ c₂ : VisitCounts D kStar}
    (hc₁ : c₁ ∈ PosCardSet D kStar) (hc₂ : c₂ ∈ PosCardSet D kStar) :
    cardPrec c₁ c₂ ↔ ∃ k ∈ Finset.Icc 0 (kPlus D kStar),
      (∀ j ∈ Finset.Icc 0 (kPlus D kStar), k < j → c₁ j = c₂ j) ∧ c₁ k < c₂ k := by
  have hm₁ := (mem_PosCardSet_iff_supportMin_eq_zero (PosCardSet_subset_cardSet D kStar hc₁)).mp hc₁
  have hm₂ := (mem_PosCardSet_iff_supportMin_eq_zero (PosCardSet_subset_cardSet D kStar hc₂)).mp hc₂
  have hn₁ := (mem_PosCardSet_iff_neg_eq_zero.mp hc₁).2
  have hn₂ := (mem_PosCardSet_iff_neg_eq_zero.mp hc₂).2
  unfold cardPrec; rw [hm₁, hm₂]; simp only [lt_self_iff_false, false_or, true_and]
  refine ⟨fun ⟨k, hk, hall, hlt⟩ ↦ ?_, fun ⟨k, hk, hall, hlt⟩ ↦ ?_⟩
  · have hk' := mem_cardRange.mp hk
    have hk0 : 0 ≤ k := by_contra fun hneg ↦ by
      push Not at hneg; rw [hn₁ k hneg, hn₂ k hneg] at hlt; exact lt_irrefl 0 hlt
    exact ⟨k, Finset.mem_Icc.mpr ⟨hk0, hk'.2⟩, fun j hj hkj ↦
      hall j (mem_cardRange.mpr ⟨hk'.1.trans hkj.le, (Finset.mem_Icc.mp hj).2⟩) hkj, hlt⟩
  · have hk' := Finset.mem_Icc.mp hk
    have hkm : kMinus D kStar ≤ 0 := (mem_cardRange.mp (c₁.mem_cardRange_of_pos (mem_supportSet.mp
      (zero_mem_supportSet_of_mem_cardSet (PosCardSet_subset_cardSet D kStar hc₁))))).1
    exact ⟨k, mem_cardRange.mpr ⟨hkm.trans hk'.1, hk'.2⟩, fun j hj hkj ↦
      hall j (Finset.mem_Icc.mpr ⟨hk'.1.trans hkj.le, (mem_cardRange.mp hj).2⟩) hkj, hlt⟩

/-- List-lexicographic form of `cardPrec` on `PosCardSet D kStar` comparing `(c_{k_+}, ..., c_0)`
(`card_ordering`, `rem:stage-cardinality-order`). -/
theorem cardPrec_posCardSet_iff_list {D : ℕ} {kStar : ℤ} {c₁ c₂ : VisitCounts D kStar}
    (hc₁ : c₁ ∈ PosCardSet D kStar) (hc₂ : c₂ ∈ PosCardSet D kStar) :
    cardPrec c₁ c₂ ↔ List.Lex (· < ·) (posDescCountList c₁) (posDescCountList c₂) := by
  rw [cardPrec_posCardSet_iff hc₁ hc₂]; unfold posDescCountList
  have hpw : List.Pairwise (· > ·) (posDescPosList D kStar) := pairwise_gt_map_sub _ _
  rw [list_lex_map_iff_of_pairwise_gt hpw]; simp only [mem_posDescPosList_iff]

end Papers.arxiv_2510_02727

end
