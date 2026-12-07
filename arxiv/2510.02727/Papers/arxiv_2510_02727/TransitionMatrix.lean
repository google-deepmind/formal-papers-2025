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
public import Papers.arxiv_2510_02727.Cardinality
public import Papers.arxiv_2510_02727.EulerTrail
public import PaperLib.Combinatorics.MatrixTree.Directed
public import PaperLib.Combinatorics.MatrixTree.DirectedLaplacian

import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-!
# Trinomial Transition Matrix, Crossing Polytope, and Directed Laplacian Collapse

Formalizes the transition matrix, flow balance, directed outgoing Laplacian, and
arborescence collapse from Section 5.2 and Appendix M
of `arXiv:2510.02727v2`:

- `cutImbalance`, `cutImbalancePos`, `cutImbalanceNeg`,
  `uCount`, `dCount`, `hCount`, `hCountNat`, and `feasibleCrossings`.
- `trinomialTransMatrix` with row/column sums, balance
  condition, total step count `D`, and factorial product decomposition.
- `outLaplacianMatrix_trinomial_apply`,
  `card_isInArborescence_trinomial`, and `det_submatrix_outLaplacianMatrix_trinomial`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2510_02727

/-! ### Cut Imbalance, Crossing Parameterization, and Support Helpers -/

/-- Cut imbalance $\eta_j(k^*) = \mathbf{1}_{0 \le j} - \mathbf{1}_{k^* \le j}$. -/
def cutImbalance (kStar j : ℤ) : ℤ := (if 0 ≤ j then 1 else 0) - (if kStar ≤ j then 1 else 0)

/-- Positive part $\eta_j^+ = \max\{\eta_j(k^*), 0\}$. -/
def cutImbalancePos (kStar j : ℤ) : ℕ := (cutImbalance kStar j).toNat

/-- Negative part $\eta_j^- = \max\{-\eta_j(k^*), 0\}$. -/
def cutImbalanceNeg (kStar j : ℤ) : ℕ := (-cutImbalance kStar j).toNat

/-- Simplification lemma for `cutImbalance`. -/
theorem cutImbalance_apply (kStar j : ℤ) :
    cutImbalance kStar j = (if 0 ≤ j then 1 else 0) - (if kStar ≤ j then 1 else 0) := rfl

/-- Simplification lemma for `cutImbalancePos`. -/
theorem cutImbalancePos_apply (kStar j : ℤ) :
    cutImbalancePos kStar j = (cutImbalance kStar j).toNat := rfl

/-- Simplification lemma for `cutImbalanceNeg`. -/
theorem cutImbalanceNeg_apply (kStar j : ℤ) :
    cutImbalanceNeg kStar j = (-cutImbalance kStar j).toNat := rfl

/-- Decomposition $\eta_j^+ - \eta_j^- = \eta_j(k^*)$. -/
theorem cutImbalancePos_sub_cutImbalanceNeg (kStar j : ℤ) :
    (cutImbalancePos kStar j : ℤ) - cutImbalanceNeg kStar j = cutImbalance kStar j := by
  dsimp only [cutImbalancePos, cutImbalanceNeg, cutImbalance]; split_ifs <;> omega

/-- Discrete derivative $\eta_j(k^*) - \eta_{j-1}(k^*) = \mathbf{1}_{j=0} - \mathbf{1}_{j=k^*}$. -/
theorem cutImbalance_sub_pred (kStar j : ℤ) :
    cutImbalance kStar j - cutImbalance kStar (j - 1) =
      (if j = 0 then 1 else 0) - (if j = kStar then 1 else 0) := by
  dsimp only [cutImbalance]; split_ifs <;> omega

/-- At least one of `cutImbalancePos kStar j` and `cutImbalanceNeg kStar j` vanishes. -/
theorem cutImbalancePos_eq_zero_or_neg_eq_zero (kStar j : ℤ) :
    cutImbalancePos kStar j = 0 ∨ cutImbalanceNeg kStar j = 0 := by
  dsimp only [cutImbalancePos, cutImbalanceNeg, cutImbalance]; split_ifs <;> omega

/-- Upward crossing count $u_j(m) = m_j + \eta_j^+$ supported on `[a, b)`. -/
def uCount (kStar : ℤ) (m : ℤ → ℕ) (a b j : ℤ) : ℕ :=
  if a ≤ j ∧ j < b then m j + cutImbalancePos kStar j else 0

/-- Downward crossing count $d_j(m) = m_j + \eta_j^-$ supported on `[a, b)`. -/
def dCount (kStar : ℤ) (m : ℤ → ℕ) (a b j : ℤ) : ℕ :=
  if a ≤ j ∧ j < b then m j + cutImbalanceNeg kStar j else 0

/-- Proposed stay count $h_j(m) = c_j - \mathbf{1}_{j=k^*} - u_j(m) - d_{j-1}(m)$ on `[a, b]`. -/
def hCount {D : ℕ} {kStar : ℤ} (c : VisitCounts D kStar) (m : ℤ → ℕ) (a b j : ℤ) : ℤ :=
  if a ≤ j ∧ j ≤ b then
    (c j : ℤ) - (if j = kStar then 1 else 0) - uCount kStar m a b j - dCount kStar m a b (j - 1)
  else 0

/-- Nonnegative-integer stay count $h_j(m)$. -/
def hCountNat {D : ℕ} {kStar : ℤ} (c : VisitCounts D kStar) (m : ℤ → ℕ) (a b j : ℤ) : ℕ :=
  (hCount c m a b j).toNat

/-- Simplification lemma for `uCount`. -/
@[simp] theorem uCount_apply (kStar : ℤ) (m : ℤ → ℕ) (a b j : ℤ) :
    uCount kStar m a b j = if a ≤ j ∧ j < b then m j + cutImbalancePos kStar j else 0 := rfl

/-- Simplification lemma for `dCount`. -/
@[simp] theorem dCount_apply (kStar : ℤ) (m : ℤ → ℕ) (a b j : ℤ) :
    dCount kStar m a b j = if a ≤ j ∧ j < b then m j + cutImbalanceNeg kStar j else 0 := rfl

/-- Simplification lemma for `hCount`. -/
@[simp] theorem hCount_apply {D : ℕ} {kStar : ℤ} (c : VisitCounts D kStar) (m : ℤ → ℕ)
    (a b j : ℤ) : hCount c m a b j = if a ≤ j ∧ j ≤ b then
      (c j : ℤ) - (if j = kStar then 1 else 0) - uCount kStar m a b j -
        dCount kStar m a b (j - 1) else 0 := rfl

/-- Coercion of `hCountNat` to `ℤ` when `0 ≤ hCount c m a b j`. -/
theorem hCountNat_coe_of_nonneg {D : ℕ} {kStar : ℤ} {c : VisitCounts D kStar} {m : ℤ → ℕ}
    {a b j : ℤ} (h : 0 ≤ hCount c m a b j) : (hCountNat c m a b j : ℤ) = hCount c m a b j :=
  Int.toNat_of_nonneg h

/-- On `[a - 1, b]` containing `0` and `kStar`, `uCount - dCount` equals `cutImbalance`. -/
theorem uCount_sub_dCount (kStar : ℤ) (m : ℤ → ℕ) {a b j : ℤ} (ha0 : a ≤ 0) (hak : a ≤ kStar)
    (h0b : 0 ≤ b) (hkb : kStar ≤ b) (hj : j ∈ Finset.Icc (a - 1) b) :
    (uCount kStar m a b j : ℤ) - dCount kStar m a b j = cutImbalance kStar j := by
  rw [Finset.mem_Icc] at hj
  by_cases hIco : a ≤ j ∧ j < b
  · rw [uCount_apply, dCount_apply, ite_eq_left hIco, ite_eq_left hIco]; push_cast
    linarith [cutImbalancePos_sub_cutImbalanceNeg kStar j]
  · rw [uCount_apply, dCount_apply, ite_eq_right hIco, ite_eq_right hIco]
    dsimp only [cutImbalance]; split_ifs <;> omega

/-- On `[a, b)`, `min (uCount ...) (dCount ...)` recovers `m j`. -/
theorem min_uCount_dCount (kStar : ℤ) (m : ℤ → ℕ) {a b j : ℤ} (hj : j ∈ Finset.Ico a b) :
    min (uCount kStar m a b j) (dCount kStar m a b j) = m j := by
  rw [Finset.mem_Ico] at hj
  rw [uCount_apply, dCount_apply, ite_eq_left hj, ite_eq_left hj]
  rcases cutImbalancePos_eq_zero_or_neg_eq_zero kStar j with h | h <;> simp [h]

/-- Finite set $\mathcal M(\hat c; k^*)$ of admissible crossing vectors supported on
`[supportMin c, supportMax c)`. -/
noncomputable def feasibleCrossings {D : ℕ} {kStar : ℤ} (c : VisitCounts D kStar) :
    Finset (ℤ → ℕ) :=
  let a := supportMin c; let b := supportMax c
  @Finset.filter _
    (fun m : ℤ → ℕ ↦
      (∀ j ∈ Finset.Icc a b, 0 ≤ hCount c m a b j) ∧
      (∀ j ∈ Finset.Ico a kStar, 0 < uCount kStar m a b j) ∧
      (∀ j ∈ Finset.Ico kStar b, 0 < dCount kStar m a b j))
    (Classical.decPred _)
    (@Finset.image _ (ℤ → ℕ) (Classical.decEq _)
      (fun f j ↦ if h : j ∈ Finset.Ico a b then f ⟨j, h⟩ else 0)
      (Fintype.piFinset fun j : Finset.Ico a b ↦
        Finset.Iic (min (c j.1) (c (j.1 + 1)))))

/-- Membership characterization of `feasibleCrossings` matching `\label{eq:M-feasible}`. -/
theorem mem_feasibleCrossings {D : ℕ} {kStar : ℤ} {c : VisitCounts D kStar} {m : ℤ → ℕ} :
    m ∈ feasibleCrossings c ↔
      (∀ j, j ∉ Finset.Ico (supportMin c) (supportMax c) → m j = 0) ∧
      (∀ j ∈ Finset.Icc (supportMin c) (supportMax c),
        0 ≤ hCount c m (supportMin c) (supportMax c) j) ∧
      (∀ j ∈ Finset.Ico (supportMin c) kStar,
        0 < uCount kStar m (supportMin c) (supportMax c) j) ∧
      (∀ j ∈ Finset.Ico kStar (supportMax c),
        0 < dCount kStar m (supportMin c) (supportMax c) j) := by
  classical
  dsimp only [feasibleCrossings]
  simp only [Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_Iic]
  constructor
  · rintro ⟨⟨f, _, rfl⟩, hh, hu, hd⟩
    exact ⟨fun j hj ↦ dite_eq_right hj, hh, hu, hd⟩
  · rintro ⟨hsupp, hh, hu, hd⟩
    refine ⟨⟨fun j ↦ m j.1, fun j ↦ ?_, funext fun j ↦ ?_⟩, hh, hu, hd⟩
    · have hj := Finset.mem_Ico.mp j.2
      have h1 := hh j.1 (Finset.mem_Icc.mpr ⟨hj.1, hj.2.le⟩)
      have h2 := hh (j.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [hCount_apply, ite_eq_left ⟨hj.1, hj.2.le⟩, uCount_apply, ite_eq_left hj] at h1
      rw [hCount_apply, ite_eq_left ⟨by omega, by omega⟩, show j.1 + 1 - 1 = j.1 by ring,
        dCount_apply, ite_eq_left hj] at h2
      dsimp only; refine le_min ?_ ?_ <;> omega
    · split_ifs with hj; exacts [rfl, (hsupp j hj).symm]

private theorem exists_posProj_eq_between_walk {D : ℕ} (p : TrinomialWalk D) (a m : ℕ)
    (hm : a + m ≤ D) (y : ℤ)
    (hy1 : min (p.posProj ⟨a, by omega⟩) (p.posProj ⟨a + m, by omega⟩) ≤ y)
    (hy2 : y ≤ max (p.posProj ⟨a, by omega⟩) (p.posProj ⟨a + m, by omega⟩)) :
    ∃ d : Fin (D + 1), p.posProj d = y := by
  induction m generalizing y with
  | zero => exact ⟨⟨a, by omega⟩, by simp at hy1 hy2; omega⟩
  | succ m ih =>
    have hstep := p.posProj_step_abs_le ⟨a + m, by omega⟩
    have hcs : (⟨a + m, by omega⟩ : Fin D).castSucc = ⟨a + m, by omega⟩ := rfl
    have hs : (⟨a + m, by omega⟩ : Fin D).succ = ⟨a + (m + 1), by omega⟩ := rfl
    rw [hcs, hs, abs_le] at hstep
    by_cases hy : y = p.posProj ⟨a + (m + 1), by omega⟩
    · exact ⟨⟨a + (m + 1), by omega⟩, hy.symm⟩
    · have h1 : min (p.posProj ⟨a, by omega⟩) (p.posProj ⟨a + m, by omega⟩) ≤ y := by omega
      have h2 : y ≤ max (p.posProj ⟨a, by omega⟩) (p.posProj ⟨a + m, by omega⟩) := by omega
      exact ih (by omega) y h1 h2

/-- Every integer in `[supportMin c, supportMax c]` has positive visit count for `c ∈ cardSet`. -/
theorem pos_of_mem_Icc_support {D : ℕ} {kStar : ℤ} {c : VisitCounts D kStar}
    (hc : c ∈ cardSet D kStar) {j : ℤ}
    (hj : j ∈ Finset.Icc (supportMin c) (supportMax c)) : 0 < c j := by
  obtain ⟨p, hp, rfl⟩ := mem_cardSet.mp hc
  have ha_pos := apply_supportMin_pos (support_nonempty_of_mem_cardSet (cardMap_mem_cardSet hp))
  have hb_pos := apply_supportMax_pos (support_nonempty_of_mem_cardSet (cardMap_mem_cardSet hp))
  rw [cardMap_apply_of_mem hp] at ha_pos hb_pos ⊢
  obtain ⟨da, hda⟩ := visitCount_pos_iff.mp ha_pos
  obtain ⟨db, hdb⟩ := visitCount_pos_iff.mp hb_pos
  rw [Finset.mem_Icc] at hj
  have hbetween : ∀ u v : Fin (D + 1), u ≤ v → p.posProj u = supportMin (cardMap D kStar p) →
      p.posProj v = supportMax (cardMap D kStar p) → ∃ d, p.posProj d = j := by
    intro u v huv hu hv
    have huv' := Fin.val_le_of_le huv
    have h1 : (⟨u.1, u.2⟩ : Fin (D + 1)) = u := rfl
    have h2 : (⟨u.1 + (v.1 - u.1), by have := v.2; omega⟩ : Fin (D + 1)) = v :=
      Fin.ext (Nat.add_sub_cancel' huv')
    exact exists_posProj_eq_between_walk p u.1 (v.1 - u.1) (by have := v.2; omega) j
      (by rw [h1, h2, hu, hv]; omega) (by rw [h1, h2, hu, hv]; omega)
  have hbetween2 : ∀ u v : Fin (D + 1), v ≤ u → p.posProj u = supportMin (cardMap D kStar p) →
      p.posProj v = supportMax (cardMap D kStar p) → ∃ d, p.posProj d = j := by
    intro u v hvu hu hv
    have hvu' := Fin.val_le_of_le hvu
    have h1 : (⟨v.1, v.2⟩ : Fin (D + 1)) = v := rfl
    have h2 : (⟨v.1 + (u.1 - v.1), by have := u.2; omega⟩ : Fin (D + 1)) = u :=
      Fin.ext (Nat.add_sub_cancel' hvu')
    exact exists_posProj_eq_between_walk p v.1 (u.1 - v.1) (by have := u.2; omega) j
      (by rw [h1, h2, hu, hv]; omega) (by rw [h1, h2, hu, hv]; omega)
  rcases le_total da db with h | h
  · exact visitCount_pos_iff.mpr (hbetween da db h hda hdb)
  · exact visitCount_pos_iff.mpr (hbetween2 da db h hda hdb)

/-- Total mass of `c ∈ cardSet` over `[supportMin c, supportMax c]` equals `D + 1`. -/
theorem sum_Icc_support_eq_succ {D : ℕ} {kStar : ℤ} {c : VisitCounts D kStar}
    (hc : c ∈ cardSet D kStar) :
    ∑ j ∈ Finset.Icc (supportMin c) (supportMax c), c j = D + 1 := by
  have hsub : Finset.Icc (supportMin c) (supportMax c) ⊆ cardRange D kStar :=
    fun _ hj ↦ c.mem_cardRange_of_pos (pos_of_mem_Icc_support hc hj)
  rw [← sum_eq_succ_of_mem_cardSet hc]
  refine Finset.sum_subset hsub fun j _ hjnot ↦ ?_
  rw [Finset.mem_Icc] at hjnot; by_contra hne
  exact hjnot ⟨supportMin_le_of_pos (Nat.pos_of_ne_zero hne),
    le_supportMax_of_pos (Nat.pos_of_ne_zero hne)⟩

/-! ### Trinomial Transition Matrix and Directed Laplacian Collapse -/

/-- Trinomial transition matrix $N^{(m)}$ on the occupied interval `[supportMin c, supportMax
c]`. -/
def trinomialTransMatrix {D : ℕ} {kStar : ℤ} (c : VisitCounts D kStar) (m : ℤ → ℕ)
    (u v : Finset.Icc (supportMin c) (supportMax c)) : ℕ :=
  if u.1 = v.1 then hCountNat c m (supportMin c) (supportMax c) u.1
  else if v.1 = u.1 + 1 then uCount kStar m (supportMin c) (supportMax c) u.1
  else if u.1 = v.1 + 1 then dCount kStar m (supportMin c) (supportMax c) v.1
  else 0

private theorem sum_Icc_ite_const {a b k : ℤ} (val : ℕ) :
    (∑ v : Finset.Icc a b, if v.1 = k then val else 0) =
      if k ∈ Finset.Icc a b then val else 0 := by
  rw [Finset.sum_coe_sort (Finset.Icc a b) (fun v ↦ if v = k then val else 0), Finset.sum_ite_eq']

private theorem prod_Icc_ite_const {a b k : ℤ} (val : ℕ) :
    (∏ v : Finset.Icc a b, if v.1 = k then val else 1) =
      if k ∈ Finset.Icc a b then val else 1 := by
  rw [Finset.prod_coe_sort (Finset.Icc a b) (fun v ↦ if v = k then val else 1), Finset.prod_ite_eq']

private theorem sum_Icc_three {a b : ℤ} (u : Finset.Icc a b) (A B C : ℕ)
    (g : Finset.Icc a b → ℕ) (hA : g u = A)
    (hB : ∀ v : Finset.Icc a b, v.1 = u.1 + 1 → g v = B)
    (hC : ∀ v : Finset.Icc a b, v.1 = u.1 - 1 → g v = C)
    (h0 : ∀ v : Finset.Icc a b, v.1 ≠ u.1 → v.1 ≠ u.1 + 1 → v.1 ≠ u.1 - 1 → g v = 0) :
    (∑ v : Finset.Icc a b, g v) = A + (if u.1 + 1 ∈ Finset.Icc a b then B else 0) +
      (if u.1 - 1 ∈ Finset.Icc a b then C else 0) := by
  have hdec : ∀ v : Finset.Icc a b, g v =
      (if v.1 = u.1 then A else 0) + (if v.1 = u.1 + 1 then B else 0) +
        (if v.1 = u.1 - 1 then C else 0) := fun v ↦ by
    by_cases c1 : v.1 = u.1
    · rw [Subtype.ext c1, hA, ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega),
        add_zero, add_zero]
    · by_cases c2 : v.1 = u.1 + 1
      · rw [hB v c2, ite_eq_right c1, ite_eq_left c2, ite_eq_right (by omega), zero_add, add_zero]
      · by_cases c3 : v.1 = u.1 - 1
        · rw [hC v c3, ite_eq_right c1, ite_eq_right c2, ite_eq_left c3, zero_add, zero_add]
        · rw [h0 v c1 c2 c3, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, add_zero, add_zero]
  simp_rw [hdec, Finset.sum_add_distrib, sum_Icc_ite_const, ite_eq_left u.2]

private theorem prod_Icc_three {a b : ℤ} (u : Finset.Icc a b) (A B C : ℕ)
    (g : Finset.Icc a b → ℕ) (hA : g u = A)
    (hB : ∀ v : Finset.Icc a b, v.1 = u.1 + 1 → g v = B)
    (hC : ∀ v : Finset.Icc a b, v.1 = u.1 - 1 → g v = C)
    (h0 : ∀ v : Finset.Icc a b, v.1 ≠ u.1 → v.1 ≠ u.1 + 1 → v.1 ≠ u.1 - 1 → g v = 1) :
    (∏ v : Finset.Icc a b, g v) = A * (if u.1 + 1 ∈ Finset.Icc a b then B else 1) *
      (if u.1 - 1 ∈ Finset.Icc a b then C else 1) := by
  have hdec : ∀ v : Finset.Icc a b, g v =
      (if v.1 = u.1 then A else 1) * (if v.1 = u.1 + 1 then B else 1) *
        (if v.1 = u.1 - 1 then C else 1) := fun v ↦ by
    by_cases c1 : v.1 = u.1
    · rw [Subtype.ext c1, hA, ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega),
        mul_one, mul_one]
    · by_cases c2 : v.1 = u.1 + 1
      · rw [hB v c2, ite_eq_right c1, ite_eq_left c2, ite_eq_right (by omega), one_mul, mul_one]
      · by_cases c3 : v.1 = u.1 - 1
        · rw [hC v c3, ite_eq_right c1, ite_eq_right c2, ite_eq_left c3, one_mul, one_mul]
        · rw [h0 v c1 c2 c3, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, mul_one, mul_one]
  simp_rw [hdec, Finset.prod_mul_distrib, prod_Icc_ite_const, ite_eq_left u.2]

private theorem uCount_eq_zero_of_succ_not_mem {kStar : ℤ} {m : ℤ → ℕ} {a b : ℤ}
    (u : Finset.Icc a b) (h : u.1 + 1 ∉ Finset.Icc a b) : uCount kStar m a b u.1 = 0 := by
  have hu := Finset.mem_Icc.mp u.2; simp only [Finset.mem_Icc] at h
  rw [uCount_apply, ite_eq_right (by omega)]

private theorem dCount_eq_zero_of_pred_not_mem {kStar : ℤ} {m : ℤ → ℕ} {a b : ℤ}
    (u : Finset.Icc a b) (h : u.1 - 1 ∉ Finset.Icc a b) : dCount kStar m a b (u.1 - 1) = 0 := by
  have hu := Finset.mem_Icc.mp u.2; simp only [Finset.mem_Icc] at h
  rw [dCount_apply, ite_eq_right (by omega)]

private theorem uCount_eq_zero_of_pred_not_mem {kStar : ℤ} {m : ℤ → ℕ} {a b : ℤ}
    (u : Finset.Icc a b) (h : u.1 - 1 ∉ Finset.Icc a b) : uCount kStar m a b (u.1 - 1) = 0 := by
  have hu := Finset.mem_Icc.mp u.2; simp only [Finset.mem_Icc] at h
  rw [uCount_apply, ite_eq_right (by omega)]

private theorem dCount_eq_zero_of_succ_not_mem {kStar : ℤ} {m : ℤ → ℕ} {a b : ℤ}
    (u : Finset.Icc a b) (h : u.1 + 1 ∉ Finset.Icc a b) : dCount kStar m a b u.1 = 0 := by
  have hu := Finset.mem_Icc.mp u.2; simp only [Finset.mem_Icc] at h
  rw [dCount_apply, ite_eq_right (by omega)]

/-- Diagonal entry of `trinomialTransMatrix`. -/
@[simp] theorem trinomialTransMatrix_self {D : ℕ} {kStar : ℤ} (c : VisitCounts D kStar)
    (m : ℤ → ℕ) (u : Finset.Icc (supportMin c) (supportMax c)) :
    trinomialTransMatrix c m u u = hCountNat c m (supportMin c) (supportMax c) u.1 := by
  dsimp only [trinomialTransMatrix]; rw [ite_eq_left rfl]

/-- Upward entry (`v.1 = u.1 + 1`) of `trinomialTransMatrix`. -/
theorem trinomialTransMatrix_succ {D : ℕ} {kStar : ℤ} (c : VisitCounts D kStar)
    (m : ℤ → ℕ) {u v : Finset.Icc (supportMin c) (supportMax c)} (hv : v.1 = u.1 + 1) :
    trinomialTransMatrix c m u v = uCount kStar m (supportMin c) (supportMax c) u.1 := by
  dsimp only [trinomialTransMatrix]; split_ifs <;> first | rfl | omega

/-- Downward entry (`u.1 = v.1 + 1`) of `trinomialTransMatrix`. -/
theorem trinomialTransMatrix_pred {D : ℕ} {kStar : ℤ} (c : VisitCounts D kStar)
    (m : ℤ → ℕ) {u v : Finset.Icc (supportMin c) (supportMax c)} (hv : u.1 = v.1 + 1) :
    trinomialTransMatrix c m u v = dCount kStar m (supportMin c) (supportMax c) v.1 := by
  dsimp only [trinomialTransMatrix]; split_ifs <;> first | rfl | omega

/-- Off-tridiagonal entry of `trinomialTransMatrix` vanishes. -/
theorem trinomialTransMatrix_of_ne {D : ℕ} {kStar : ℤ} (c : VisitCounts D kStar)
    (m : ℤ → ℕ) {u v : Finset.Icc (supportMin c) (supportMax c)}
    (h1 : v.1 ≠ u.1) (h2 : v.1 ≠ u.1 + 1) (h3 : v.1 ≠ u.1 - 1) :
    trinomialTransMatrix c m u v = 0 := by
  dsimp only [trinomialTransMatrix]; split_ifs <;> first | rfl | omega

/-- Positive entry of `trinomialTransMatrix` implies step difference `|v.1 - u.1| ≤ 1`. -/
theorem trinomialTransMatrix_pos_abs_le {D : ℕ} {kStar : ℤ} {c : VisitCounts D kStar}
    {m : ℤ → ℕ} {u v : Finset.Icc (supportMin c) (supportMax c)}
    (h : 0 < trinomialTransMatrix c m u v) : |v.1 - u.1| ≤ 1 := by
  dsimp only [trinomialTransMatrix] at h; rw [abs_le]; split_ifs at h <;> omega

/-- Definitional expansion of `hCountNat`. -/
theorem hCountNat_def {D : ℕ} {kStar : ℤ} (c : VisitCounts D kStar) (m : ℤ → ℕ) (a b j : ℤ) :
    hCountNat c m a b j = (hCount c m a b j).toNat := rfl

/-- Raw row sum of `trinomialTransMatrix` equals `h_u + u_u + d_{u-1}`. -/
theorem trinomialTransMatrix_row_sum_raw {D : ℕ} {kStar : ℤ} (c : VisitCounts D kStar)
    (m : ℤ → ℕ) (u : Finset.Icc (supportMin c) (supportMax c)) :
    ∑ v : Finset.Icc (supportMin c) (supportMax c), trinomialTransMatrix c m u v =
      hCountNat c m (supportMin c) (supportMax c) u.1 +
        uCount kStar m (supportMin c) (supportMax c) u.1 +
        dCount kStar m (supportMin c) (supportMax c) (u.1 - 1) := by
  rw [sum_Icc_three u _ (uCount kStar m (supportMin c) (supportMax c) u.1)
    (dCount kStar m (supportMin c) (supportMax c) (u.1 - 1)) _
    (trinomialTransMatrix_self c m u)
    (fun _ hv ↦ trinomialTransMatrix_succ c m hv)
    (fun v hv ↦ by rw [trinomialTransMatrix_pred c m (by omega), show v.1 = u.1 - 1 from hv])
    (fun _ h1 h2 h3 ↦ trinomialTransMatrix_of_ne c m h1 h2 h3)]
  split_ifs with h1 h2 h2
  · rfl
  · rw [dCount_eq_zero_of_pred_not_mem u h2]
  · rw [uCount_eq_zero_of_succ_not_mem u h1]
  · rw [uCount_eq_zero_of_succ_not_mem u h1, dCount_eq_zero_of_pred_not_mem u h2]

/-- Outgoing row sum of `trinomialTransMatrix` equals `c u.1 - 1_{u.1 = kStar}`. -/
theorem trinomialTransMatrix_row_sum {D : ℕ} {kStar : ℤ} {c : VisitCounts D kStar}
    {m : ℤ → ℕ} (hc : c ∈ cardSet D kStar) (hm : m ∈ feasibleCrossings c)
    (u : Finset.Icc (supportMin c) (supportMax c)) :
    ∑ v : Finset.Icc (supportMin c) (supportMax c), trinomialTransMatrix c m u v =
      c u.1 - (if u.1 = kStar then 1 else 0) := by
  rw [trinomialTransMatrix_row_sum_raw]
  have hh := hCountNat_coe_of_nonneg ((mem_feasibleCrossings.mp hm).2.1 u.1 u.2)
  rw [hCount_apply, ite_eq_left (Finset.mem_Icc.mp u.2)] at hh
  have hc_pos := pos_of_mem_Icc_support hc u.2
  by_cases huk : u.1 = kStar
  · rw [ite_eq_left huk] at hh ⊢; omega
  · rw [ite_eq_right huk] at hh ⊢; omega

/-- Incoming column sum of `trinomialTransMatrix` equals `h_u + u_{u-1} + d_u`. -/
theorem trinomialTransMatrix_col_sum {D : ℕ} {kStar : ℤ} (c : VisitCounts D kStar)
    (m : ℤ → ℕ) (u : Finset.Icc (supportMin c) (supportMax c)) :
    ∑ v : Finset.Icc (supportMin c) (supportMax c), trinomialTransMatrix c m v u =
      hCountNat c m (supportMin c) (supportMax c) u.1 +
        uCount kStar m (supportMin c) (supportMax c) (u.1 - 1) +
        dCount kStar m (supportMin c) (supportMax c) u.1 := by
  rw [sum_Icc_three u _ (dCount kStar m (supportMin c) (supportMax c) u.1)
    (uCount kStar m (supportMin c) (supportMax c) (u.1 - 1))
    (fun v ↦ trinomialTransMatrix c m v u)
    (trinomialTransMatrix_self c m u)
    (fun _ hv ↦ trinomialTransMatrix_pred c m hv)
    (fun v hv ↦ by rw [trinomialTransMatrix_succ c m (by omega), show v.1 = u.1 - 1 from hv])
    (fun _ h1 h2 h3 ↦ trinomialTransMatrix_of_ne c m h1.symm (by omega) (by omega))]
  split_ifs with h1 h2 h2
  · omega
  · rw [uCount_eq_zero_of_pred_not_mem u h2]; omega
  · rw [dCount_eq_zero_of_succ_not_mem u h1]; omega
  · rw [dCount_eq_zero_of_succ_not_mem u h1, uCount_eq_zero_of_pred_not_mem u h2]

/-- Flow-balance condition for `trinomialTransMatrix c m` with source `0` and sink `kStar`. -/
theorem trinomialTransMatrix_balance {D : ℕ} {kStar : ℤ} {c : VisitCounts D kStar}
    {m : ℤ → ℕ} (hc : c ∈ cardSet D kStar) (hm : m ∈ feasibleCrossings c)
    (u : Finset.Icc (supportMin c) (supportMax c)) :
    (∑ v : Finset.Icc (supportMin c) (supportMax c), (trinomialTransMatrix c m u v : ℤ)) -
      (∑ v : Finset.Icc (supportMin c) (supportMax c), (trinomialTransMatrix c m v u : ℤ)) =
      (if u.1 = 0 then 1 else 0) - (if u.1 = kStar then 1 else 0) := by
  let a := supportMin c; let b := supportMax c
  have hu := Finset.mem_Icc.mp u.2
  have ha0 := supportMin_le_zero hc
  have hak := supportMin_le_of_pos (mem_supportSet.mp (kStar_mem_supportSet_of_mem_cardSet hc))
  have h0b := zero_le_supportMax hc; have hkb := kStar_le_supportMax hc
  have hrow : (∑ v : Finset.Icc a b, (trinomialTransMatrix c m u v : ℤ)) =
      (c u.1 : ℤ) - (if u.1 = kStar then 1 else 0) := by
    have hpos := pos_of_mem_Icc_support hc u.2
    have hle : (if u.1 = kStar then 1 else 0) ≤ c u.1 := by split_ifs <;> omega
    have h1' : (∑ v : Finset.Icc a b, (trinomialTransMatrix c m u v : ℤ)) =
        ((c u.1 - (if u.1 = kStar then 1 else 0) : ℕ) : ℤ) := by
      exact_mod_cast trinomialTransMatrix_row_sum hc hm u
    rw [h1', Nat.cast_sub hle]; split_ifs <;> rfl
  have hcol : (∑ v : Finset.Icc a b, (trinomialTransMatrix c m v u : ℤ)) =
      (hCountNat c m a b u.1 : ℤ) + uCount kStar m a b (u.1 - 1) + dCount kStar m a b u.1 := by
    exact_mod_cast trinomialTransMatrix_col_sum c m u
  have hh := hCountNat_coe_of_nonneg ((mem_feasibleCrossings.mp hm).2.1 u.1 u.2)
  rw [hCount_apply, ite_eq_left hu] at hh
  have hd1 := uCount_sub_dCount kStar m ha0 hak h0b hkb
    (j := u.1) (Finset.mem_Icc.mpr ⟨by omega, hu.2⟩)
  have hd2 := uCount_sub_dCount kStar m ha0 hak h0b hkb
    (j := u.1 - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hcut := cutImbalance_sub_pred kStar u.1
  dsimp only [a, b] at hrow hcol; omega

/-- Total number of transitions in `trinomialTransMatrix c m` equals `D`. -/
theorem trinomialTransMatrix_total {D : ℕ} {kStar : ℤ} {c : VisitCounts D kStar}
    {m : ℤ → ℕ} (hc : c ∈ cardSet D kStar) (hm : m ∈ feasibleCrossings c) :
    ∑ u : Finset.Icc (supportMin c) (supportMax c),
      ∑ v : Finset.Icc (supportMin c) (supportMax c), trinomialTransMatrix c m u v = D := by
  have hk_mem : kStar ∈ Finset.Icc (supportMin c) (supportMax c) :=
    Finset.mem_Icc.mpr ⟨supportMin_le_of_pos
      (mem_supportSet.mp (kStar_mem_supportSet_of_mem_cardSet hc)), kStar_le_supportMax hc⟩
  have hsum : (∑ u : Finset.Icc (supportMin c) (supportMax c),
      ∑ v : Finset.Icc (supportMin c) (supportMax c), (trinomialTransMatrix c m u v : ℤ)) = D := by
    have hrow : ∀ u : Finset.Icc (supportMin c) (supportMax c),
        (∑ v : Finset.Icc (supportMin c) (supportMax c), (trinomialTransMatrix c m u v : ℤ)) =
          (c u.1 : ℤ) - (if u.1 = kStar then 1 else 0) := fun u ↦ by
      have hp := pos_of_mem_Icc_support hc u.2
      have hle : (if u.1 = kStar then 1 else 0) ≤ c u.1 := by split_ifs <;> omega
      have hr' : (∑ v : Finset.Icc (supportMin c) (supportMax c),
          (trinomialTransMatrix c m u v : ℤ)) =
          ((c u.1 - (if u.1 = kStar then 1 else 0) : ℕ) : ℤ) := by
        exact_mod_cast trinomialTransMatrix_row_sum hc hm u
      rw [hr', Nat.cast_sub hle]; split_ifs <;> rfl
    rw [Finset.sum_congr rfl fun u _ ↦ hrow u, Finset.sum_sub_distrib,
      Finset.sum_coe_sort (Finset.Icc (supportMin c) (supportMax c)) (fun j ↦ (c j : ℤ)),
      Finset.sum_coe_sort (Finset.Icc (supportMin c) (supportMax c))
        (fun j ↦ if j = kStar then (1 : ℤ) else 0),
      Finset.sum_ite_eq', ite_eq_left hk_mem]
    have htot : (∑ j ∈ Finset.Icc (supportMin c) (supportMax c), (c j : ℤ)) = D + 1 := by
      exact_mod_cast sum_Icc_support_eq_succ hc
    omega
  exact_mod_cast hsum

/-- Factorial product of all entries of `trinomialTransMatrix c m`. -/
theorem trinomialTransMatrix_prod_factorial {D : ℕ} {kStar : ℤ} (c : VisitCounts D kStar)
    (m : ℤ → ℕ) :
    (∏ u : Finset.Icc (supportMin c) (supportMax c),
      ∏ v : Finset.Icc (supportMin c) (supportMax c),
        Nat.factorial (trinomialTransMatrix c m u v)) =
    (∏ j ∈ Finset.Icc (supportMin c) (supportMax c),
      Nat.factorial (hCountNat c m (supportMin c) (supportMax c) j)) *
    (∏ j ∈ Finset.Ico (supportMin c) (supportMax c),
      Nat.factorial (uCount kStar m (supportMin c) (supportMax c) j) *
      Nat.factorial (dCount kStar m (supportMin c) (supportMax c) j)) := by
  let a := supportMin c; let b := supportMax c
  have hrow : ∀ u : Finset.Icc a b,
      (∏ v : Finset.Icc a b, Nat.factorial (trinomialTransMatrix c m u v)) =
      Nat.factorial (hCountNat c m a b u.1) * Nat.factorial (uCount kStar m a b u.1) *
        Nat.factorial (dCount kStar m a b (u.1 - 1)) := fun u ↦ by
    rw [prod_Icc_three u _ (Nat.factorial (uCount kStar m a b u.1))
      (Nat.factorial (dCount kStar m a b (u.1 - 1)))
      (fun v ↦ Nat.factorial (trinomialTransMatrix c m u v))
      (by rw [trinomialTransMatrix_self])
      (fun _ hv ↦ by rw [trinomialTransMatrix_succ c m hv])
      (fun v hv ↦ by rw [trinomialTransMatrix_pred c m (by omega), show v.1 = u.1 - 1 from hv])
      (fun _ h1 h2 h3 ↦ by rw [trinomialTransMatrix_of_ne c m h1 h2 h3, Nat.factorial_zero])]
    split_ifs with h1 h2 h2
    · rfl
    · rw [dCount_eq_zero_of_pred_not_mem u h2, Nat.factorial_zero]
    · rw [uCount_eq_zero_of_succ_not_mem u h1, Nat.factorial_zero]
    · rw [uCount_eq_zero_of_succ_not_mem u h1, dCount_eq_zero_of_pred_not_mem u h2,
        Nat.factorial_zero]
  have hcon : (∏ u : Finset.Icc (supportMin c) (supportMax c),
      ∏ v : Finset.Icc (supportMin c) (supportMax c),
        Nat.factorial (trinomialTransMatrix c m u v)) =
      ∏ u : Finset.Icc a b,
        Nat.factorial (hCountNat c m a b u.1) * Nat.factorial (uCount kStar m a b u.1) *
          Nat.factorial (dCount kStar m a b (u.1 - 1)) :=
    Finset.prod_congr rfl fun u _ ↦ hrow u
  rw [hcon, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have h1 : (∏ u : Finset.Icc a b, Nat.factorial (hCountNat c m a b u.1)) =
      ∏ j ∈ Finset.Icc a b, Nat.factorial (hCountNat c m a b j) :=
    Finset.prod_coe_sort (Finset.Icc a b) fun j ↦ Nat.factorial (hCountNat c m a b j)
  have h2 : (∏ u : Finset.Icc a b, Nat.factorial (uCount kStar m a b u.1)) =
      ∏ j ∈ Finset.Ico a b, Nat.factorial (uCount kStar m a b j) := by
    rw [Finset.prod_coe_sort (Finset.Icc a b) fun j ↦ Nat.factorial (uCount kStar m a b j)]
    by_cases hab : a ≤ b
    · rw [show Finset.Icc a b = insert b (Finset.Ico a b) by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega,
        Finset.prod_insert (by simp)]
      simp [uCount_apply]
    · simp [Finset.Icc_eq_empty hab, Finset.Ico_eq_empty (by omega : ¬a < b)]
  have h3 : (∏ u : Finset.Icc a b, Nat.factorial (dCount kStar m a b (u.1 - 1))) =
      ∏ j ∈ Finset.Ico a b, Nat.factorial (dCount kStar m a b j) := by
    rw [Finset.prod_coe_sort (Finset.Icc a b) fun j ↦ Nat.factorial (dCount kStar m a b (j - 1))]
    by_cases hab : a ≤ b
    · rw [show Finset.Icc a b = insert a (Finset.Ioc a b) by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega,
        Finset.prod_insert (by simp), show dCount kStar m a b (a - 1) = 0 by simp [dCount_apply],
        Nat.factorial_zero, one_mul]
      exact Finset.prod_bij (fun j _ ↦ j - 1)
        (fun j hj ↦ Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ioc.mp hj).1; omega,
          by have := (Finset.mem_Ioc.mp hj).2; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun j hj ↦ ⟨j + 1, Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Ico.mp hj).1; omega,
          by have := (Finset.mem_Ico.mp hj).2; omega⟩, by ring⟩)
        (fun _ _ ↦ rfl)
    · simp [Finset.Icc_eq_empty hab, Finset.Ico_eq_empty (by omega : ¬a < b)]
  rw [h1, h2, h3, Finset.prod_mul_distrib, mul_assoc]

/-- Explicit tridiagonal entries of the directed outgoing Laplacian `(L_m)_{uv}`: stays cancel
on the diagonal, leaving `u_u + d_{u-1}`. -/
theorem outLaplacianMatrix_trinomial_apply {D : ℕ} {kStar : ℤ} (c : VisitCounts D kStar)
    (m : ℤ → ℕ) (u v : Finset.Icc (supportMin c) (supportMax c)) :
    (transitionMultigraph (trinomialTransMatrix c m)).outLaplacianMatrix (fun _ ↦ (1 : ℤ)) u v =
      if u.1 = v.1 then
        (uCount kStar m (supportMin c) (supportMax c) u.1 : ℤ) +
          dCount kStar m (supportMin c) (supportMax c) (u.1 - 1)
      else if v.1 = u.1 + 1 then -(uCount kStar m (supportMin c) (supportMax c) u.1 : ℤ)
      else if u.1 = v.1 + 1 then -(dCount kStar m (supportMin c) (supportMax c) v.1 : ℤ)
      else 0 := by
  let G := transitionMultigraph (trinomialTransMatrix c m)
  rw [DirectedMultigraph.outLaplacianMatrix_apply]
  have hout : (∑ e ∈ G.outEdges u, (1 : ℤ)) = (G.outdeg u : ℤ) := by simp [G.outdeg_def]
  have hsub : (∑ e ∈ (G.outEdges u).filter (fun e ↦ G.tgt e = v), (1 : ℤ)) =
      (trinomialTransMatrix c m u v : ℤ) := by
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_inj]
    exact card_transitionPair_eq (trinomialTransMatrix c m) u v
  rw [hout, hsub, outdeg_transitionMultigraph, trinomialTransMatrix_row_sum_raw]
  dsimp only [trinomialTransMatrix]
  by_cases h1 : u.1 = v.1
  · have huv : u = v := Subtype.ext h1
    rw [ite_eq_left huv, ite_eq_left h1, ite_eq_left h1]; push_cast; ring
  · have hne : u ≠ v := fun h ↦ h1 (congrArg Subtype.val h)
    rw [ite_eq_right hne, zero_sub, ite_eq_right h1, ite_eq_right h1]
    split_ifs <;> rfl

private def edgeFinCast {V : Type*} {N : V → V → ℕ} {u v : V}
    (e : Σ a b : V, Fin (N a b)) (hu : e.1 = u) (hv : e.2.1 = v)
    {n : ℕ} (hn : N u v = n) : Fin n :=
  ⟨e.2.2.1, by cases hu; cases hv; rw [← hn]; exact e.2.2.2⟩

private theorem edge_eq_of_eq {V : Type*} {N : V → V → ℕ}
    {e₁ e₂ : Σ u v : V, Fin (N u v)}
    (h1 : e₁.1 = e₂.1) (h2 : e₁.2.1 = e₂.2.1) (h3 : e₁.2.2.1 = e₂.2.2.1) : e₁ = e₂ := by
  rcases e₁ with ⟨u₁, v₁, k₁⟩; rcases e₂ with ⟨u₂, v₂, k₂⟩
  dsimp only at h1 h2 h3; subst h1; subst h2
  exact congrArg (fun k : Fin (N u₁ v₁) ↦ (⟨u₁, v₁, k⟩ : Σ u v : V, Fin (N u v))) (Fin.ext h3)

private lemma trinomial_acyc_dir {D : ℕ} {kStar : ℤ} {c : VisitCounts D kStar} (m : ℤ → ℕ)
    (hk_mem : kStar ∈ Finset.Icc (supportMin c) (supportMax c))
    (φ : {φ : {u : Finset.Icc (supportMin c) (supportMax c) //
        u ≠ ⟨kStar, hk_mem⟩} →
      (Σ u v : Finset.Icc (supportMin c) (supportMax c),
        Fin (trinomialTransMatrix c m u v)) //
      (transitionMultigraph (trinomialTransMatrix c m)).IsAcyclicChoice ⟨kStar, hk_mem⟩ φ})
    (u : {u : Finset.Icc (supportMin c) (supportMax c) // u ≠ ⟨kStar, hk_mem⟩}) :
    (u.1.1 < kStar →
      ((transitionMultigraph (trinomialTransMatrix c m)).tgt (φ.1 u)).1 = u.1.1 + 1) ∧
    (kStar < u.1.1 →
      ((transitionMultigraph (trinomialTransMatrix c m)).tgt (φ.1 u)).1 = u.1.1 - 1) := by
  let a := supportMin c; let b := supportMax c
  let N := trinomialTransMatrix c m; let G := transitionMultigraph N
  let termV : Finset.Icc a b := ⟨kStar, hk_mem⟩
  have hstep_adj : ∀ e : (Σ u v : Finset.Icc a b, Fin (N u v)),
      |(G.tgt e).1 - (G.src e).1| ≤ 1 := fun ⟨u', v', k'⟩ ↦ by
    have hpos : 0 < N u' v' := Fin.pos k'
    change |v'.1 - u'.1| ≤ 1
    dsimp only [N, trinomialTransMatrix] at hpos
    rw [abs_le]; split_ifs at hpos <;> omega
  have hle_step : ∀ x : {v : Finset.Icc a b // v ≠ termV},
      |(G.tgt (φ.1 x)).1 - x.1.1| ≤ 1 := fun x ↦ by
    have h1 := hstep_adj (φ.1 x); rwa [φ.2.1 x] at h1
  refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · change (G.tgt (φ.1 u)).1 = u.1.1 + 1
    by_contra hne
    have hle : (G.tgt (φ.1 u)).1 ≤ u.1.1 := by have := hle_step u; rw [abs_le] at this; omega
    have hr : ∀ z, Relation.ReflTransGen (fun x y ↦ ∃ hx : x ≠ termV, G.tgt (φ.1 ⟨x, hx⟩) = y)
        u.1 z → z.1 ≤ u.1.1 := fun z hz ↦ by
      induction hz with
      | refl => exact le_rfl
      | @tail x y _ hxy ih =>
        rcases hxy with ⟨hx, rfl⟩
        rcases eq_or_lt_of_le ih with heq | hlt'
        · rw [show (⟨x, hx⟩ : {v : Finset.Icc a b // v ≠ termV}) = u from
            Subtype.ext (Subtype.ext heq)]; exact hle
        · have hx_step := hle_step ⟨x, hx⟩
          change |(G.tgt (φ.1 ⟨x, hx⟩)).1 - x.1| ≤ 1 at hx_step
          rw [abs_le] at hx_step; omega
    have hbot : termV.1 ≤ u.1.1 := hr termV (φ.2.2 u); change kStar ≤ u.1.1 at hbot; omega
  · change (G.tgt (φ.1 u)).1 = u.1.1 - 1
    by_contra hne
    have hge : u.1.1 ≤ (G.tgt (φ.1 u)).1 := by have := hle_step u; rw [abs_le] at this; omega
    have hr : ∀ z, Relation.ReflTransGen (fun x y ↦ ∃ hx : x ≠ termV, G.tgt (φ.1 ⟨x, hx⟩) = y)
        u.1 z → u.1.1 ≤ z.1 := fun z hz ↦ by
      induction hz with
      | refl => exact le_rfl
      | @tail x y _ hxy ih =>
        rcases hxy with ⟨hx, rfl⟩
        rcases eq_or_lt_of_le ih with heq | hgt'
        · rw [show (⟨x, hx⟩ : {v : Finset.Icc a b // v ≠ termV}) = u from
            Subtype.ext (Subtype.ext heq.symm)]; exact hge
        · have hx_step := hle_step ⟨x, hx⟩
          change |(G.tgt (φ.1 ⟨x, hx⟩)).1 - x.1| ≤ 1 at hx_step
          rw [abs_le] at hx_step; omega
    have htop : u.1.1 ≤ termV.1 := hr termV (φ.2.2 u); change u.1.1 ≤ kStar at htop; omega

private noncomputable def trinomialAcyclicChoiceEquiv {D : ℕ} {kStar : ℤ} {c : VisitCounts D kStar}
    (m : ℤ → ℕ) (hk_mem : kStar ∈ Finset.Icc (supportMin c) (supportMax c)) :
    {φ : {u : Finset.Icc (supportMin c) (supportMax c) // u ≠ ⟨kStar, hk_mem⟩} →
      (Σ u v : Finset.Icc (supportMin c) (supportMax c),
        Fin (trinomialTransMatrix c m u v)) //
      (transitionMultigraph (trinomialTransMatrix c m)).IsAcyclicChoice ⟨kStar, hk_mem⟩ φ} ≃
    ((∀ j : Finset.Ico (supportMin c) kStar,
        Fin (uCount kStar m (supportMin c) (supportMax c) j.1)) ×
     (∀ j : Finset.Ico kStar (supportMax c),
       Fin (dCount kStar m (supportMin c) (supportMax c) j.1))) :=
  let a := supportMin c; let b := supportMax c
  let N := trinomialTransMatrix c m; let G := transitionMultigraph N
  let termV : Finset.Icc a b := ⟨kStar, hk_mem⟩
  have hkb := (Finset.mem_Icc.mp hk_mem).2
  have hak := (Finset.mem_Icc.mp hk_mem).1
  { toFun := fun φ ↦
      (fun j ↦
        have hj := Finset.mem_Ico.mp j.2
        let u : {v : Finset.Icc a b // v ≠ termV} :=
          ⟨⟨j.1, Finset.mem_Icc.mpr ⟨hj.1, hj.2.le.trans hkb⟩⟩,
            fun h ↦ by have hv := congrArg Subtype.val h; change j.1 = kStar at hv; omega⟩
        let v : Finset.Icc a b := ⟨j.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        have heqN : N u.1 v = uCount kStar m a b j.1 := by
          dsimp only [N, trinomialTransMatrix, u, v]; split_ifs <;> first | rfl | omega
        have htgt : (φ.1 u).2.1 = v := Subtype.ext ((trinomial_acyc_dir m hk_mem φ u).1 hj.2)
        edgeFinCast (φ.1 u) (φ.2.1 u) htgt heqN,
       fun j ↦
        have hj := Finset.mem_Ico.mp j.2
        let u : {v : Finset.Icc a b // v ≠ termV} :=
          ⟨⟨j.1 + 1, Finset.mem_Icc.mpr ⟨by omega, hj.2⟩⟩,
            fun h ↦ by have hv := congrArg Subtype.val h; change j.1 + 1 = kStar at hv; omega⟩
        let v : Finset.Icc a b := ⟨j.1, Finset.mem_Icc.mpr ⟨hak.trans hj.1, hj.2.le⟩⟩
        have heqN : N u.1 v = dCount kStar m a b j.1 := by
          dsimp only [N, trinomialTransMatrix, u, v]; split_ifs <;> first | rfl | omega
        have htgt : (φ.1 u).2.1 = v := Subtype.ext (by
          have h := (trinomial_acyc_dir m hk_mem φ u).2 (by dsimp [u]; omega)
          change ((transitionMultigraph N).tgt (φ.1 u)).1 = u.1.1 - 1 at h
          rw [transitionMultigraph_tgt] at h
          dsimp only [u, v] at h ⊢; omega)
        edgeFinCast (φ.1 u) (φ.2.1 u) htgt heqN)
    invFun := fun ⟨fu, fd⟩ ↦
      let φ : {u : Finset.Icc a b // u ≠ termV} → (Σ u v : Finset.Icc a b, Fin (N u v)) := fun u ↦
        have hu := Finset.mem_Icc.mp u.1.2
        have hne : u.1.1 ≠ kStar := fun h ↦ u.2 (Subtype.ext h)
        if hlt : u.1.1 < kStar then
          let v : Finset.Icc a b := ⟨u.1.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
          have heqN : uCount kStar m a b u.1.1 = N u.1 v := by
            dsimp only [N, trinomialTransMatrix, v]; split_ifs <;> first | rfl | omega
          ⟨u.1, v, Fin.cast heqN (fu ⟨u.1.1, Finset.mem_Ico.mpr ⟨hu.1, hlt⟩⟩)⟩
        else
          let v : Finset.Icc a b := ⟨u.1.1 - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
          have heqN : dCount kStar m a b (u.1.1 - 1) = N u.1 v := by
            dsimp only [N, trinomialTransMatrix, v]; split_ifs <;> first | rfl | omega
          ⟨u.1, v, Fin.cast heqN (fd ⟨u.1.1 - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩)⟩
      have hacyc : G.IsAcyclicChoice termV φ := by
        refine ⟨fun u ↦ by dsimp [φ]; split_ifs <;> rfl, fun u ↦ ?_⟩
        have hrec : ∀ (n : ℕ) (x : Finset.Icc a b), (x.1 - kStar).natAbs ≤ n →
            Relation.ReflTransGen (fun p q ↦ ∃ hx : p ≠ termV, G.tgt (φ ⟨p, hx⟩) = q)
              x termV := by
          intro n; induction n with
          | zero =>
            intro x hx
            have hx' : x = termV := Subtype.ext (by change x.1 = kStar; omega)
            rw [hx']
          | succ n ih =>
            intro x hx
            by_cases hxt : x = termV
            · rw [hxt]
            · have hne : x.1 ≠ kStar := fun h ↦ hxt (Subtype.ext h)
              have hx' := Finset.mem_Icc.mp x.2
              have htgt_val : (G.tgt (φ ⟨x, hxt⟩)).1 =
                  if x.1 < kStar then x.1 + 1 else x.1 - 1 := by
                dsimp only [G]; rw [transitionMultigraph_tgt]
                by_cases hlt : x.1 < kStar
                · dsimp only [φ]; rw [dite_eq_left hlt, ite_eq_left hlt]
                · dsimp only [φ]; rw [dite_eq_right hlt, ite_eq_right hlt]
              exact Relation.ReflTransGen.head ⟨hxt, rfl⟩
                (ih _ (by rw [htgt_val]; split_ifs <;> omega))
        exact hrec ((u.1.1 - kStar).natAbs) u.1 le_rfl
      ⟨φ, hacyc⟩
    left_inv := fun ⟨φ, hφ⟩ ↦ Subtype.ext <| funext fun u ↦ by
      have hu := Finset.mem_Icc.mp u.1.2
      have hne : u.1.1 ≠ kStar := fun h ↦ u.2 (Subtype.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · dsimp only; rw [dite_eq_left hlt]
        exact edge_eq_of_eq (hφ.1 u).symm
          (Subtype.ext ((trinomial_acyc_dir m hk_mem ⟨φ, hφ⟩ u).1 hlt).symm)
          (by dsimp only [edgeFinCast]; rfl)
      · dsimp only; rw [dite_eq_right (by omega : ¬ u.1.1 < kStar)]
        exact edge_eq_of_eq (hφ.1 u).symm
          (Subtype.ext ((trinomial_acyc_dir m hk_mem ⟨φ, hφ⟩ u).2 hgt).symm)
          (by
            dsimp only [edgeFinCast]
            exact congrArg (fun x : {v : Finset.Icc a b // v ≠ termV} ↦ (φ x).2.2.1)
              (Subtype.ext (Subtype.ext (by dsimp only; exact sub_add_cancel u.1.1 1))))
    right_inv := fun ⟨fu, fd⟩ ↦ Prod.ext
      (funext fun j ↦ Fin.ext <| by
        dsimp only [edgeFinCast]; rw [dite_eq_left (Finset.mem_Ico.mp j.2).2]; rfl)
      (funext fun j ↦ Fin.ext <| by
        dsimp only [edgeFinCast]
        rw [dite_eq_right (by have := (Finset.mem_Ico.mp j.2).1; omega : ¬ j.1 + 1 < kStar)]
        exact congrArg (fun x : Finset.Ico kStar b ↦ (fd x).1)
          (Subtype.ext (show j.1 + 1 - 1 = j.1 by omega))) }

/-- Exact arborescence product collapse:
every in-arborescence toward `kStar` on `[a, b]` chooses an upward edge on `[a, kStar)` and a
downward edge on `(kStar, b]`, so the number of `kStar`-rooted in-arborescences factors into the
product of `uCount` and `dCount`. -/
theorem card_isInArborescence_trinomial {D : ℕ} {kStar : ℤ} {c : VisitCounts D kStar}
    (m : ℤ → ℕ) (hk_mem : kStar ∈ Finset.Icc (supportMin c) (supportMax c)) :
    (@Finset.filter _
      ((transitionMultigraph (trinomialTransMatrix c m)).IsInArborescence ⟨kStar, hk_mem⟩)
      (Classical.decPred _) Finset.univ).card =
    (∏ j ∈ Finset.Ico (supportMin c) kStar, uCount kStar m (supportMin c) (supportMax c) j) *
    (∏ j ∈ Finset.Ico kStar (supportMax c), dCount kStar m (supportMin c) (supportMax c) j) := by
  classical
  let a := supportMin c; let b := supportMax c
  let N := trinomialTransMatrix c m; let G := transitionMultigraph N
  let termV : Finset.Icc a b := ⟨kStar, hk_mem⟩
  have hsub : (@Finset.filter _ (G.IsInArborescence termV)
      (Classical.decPred _) Finset.univ).card =
      Fintype.card {T : Finset (Σ u v : Finset.Icc a b, Fin (N u v)) //
        G.IsInArborescence termV T} := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ⟨fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩,
      fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩,
      fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
  change (@Finset.filter _ (G.IsInArborescence termV) (Classical.decPred _) Finset.univ).card = _
  rw [hsub, Fintype.card_congr (G.inArborescenceEquivAcyclicChoice termV),
    Fintype.card_congr (trinomialAcyclicChoiceEquiv m hk_mem), Fintype.card_prod,
    Fintype.card_pi, Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Finset.prod_coe_sort (Finset.Ico a kStar) (fun j ↦ uCount kStar m a b j),
    Finset.prod_coe_sort (Finset.Ico kStar b) (fun j ↦ dCount kStar m a b j)]

/-- Directed outgoing Laplacian minor identity:
the `(kStar, kStar)` principal minor of
`(transitionMultigraph (trinomialTransMatrix c m)).outLaplacianMatrix` equals the number of
`kStar`-rooted in-arborescences and collapses to the explicit product of `uCount` and `dCount`. -/
theorem det_submatrix_outLaplacianMatrix_trinomial {D : ℕ} {kStar : ℤ}
    {c : VisitCounts D kStar} (m : ℤ → ℕ)
    (hk_mem : kStar ∈ Finset.Icc (supportMin c) (supportMax c)) :
    let G := transitionMultigraph (trinomialTransMatrix c m)
    let termV : Finset.Icc (supportMin c) (supportMax c) := ⟨kStar, hk_mem⟩
    ((G.outLaplacianMatrix (fun _ ↦ (1 : ℤ))).submatrix
      (fun x : {v : Finset.Icc (supportMin c) (supportMax c) // v ≠ termV} ↦ x.1)
      (fun x : {v : Finset.Icc (supportMin c) (supportMax c) // v ≠ termV} ↦ x.1)).det =
      ((@Finset.filter _ (G.IsInArborescence termV) (Classical.decPred _) Finset.univ).card : ℤ) ∧
    ((G.outLaplacianMatrix (fun _ ↦ (1 : ℤ))).submatrix
      (SimpleGraph.eraseOrderEmb termV) (SimpleGraph.eraseOrderEmb termV)).det =
      ((@Finset.filter _ (G.IsInArborescence termV) (Classical.decPred _) Finset.univ).card : ℤ) ∧
    ((@Finset.filter _ (G.IsInArborescence termV) (Classical.decPred _) Finset.univ).card : ℤ) =
      (∏ j ∈ Finset.Ico (supportMin c) kStar,
        (uCount kStar m (supportMin c) (supportMax c) j : ℤ)) *
      (∏ j ∈ Finset.Ico kStar (supportMax c),
        (dCount kStar m (supportMin c) (supportMax c) j : ℤ)) := by
  intro G termV
  have harb1 := G.det_submatrix_outLaplacianMatrix_eq_arborescenceWeightSum (fun _ ↦ (1 : ℤ)) termV
  rw [G.arborescenceWeightSum_one termV] at harb1
  have harb2 := G.det_submatrix_eraseOrderEmb_outLaplacianMatrix (fun _ ↦ (1 : ℤ)) termV termV
  have hsign : (-1 : ℤ) ^ (SimpleGraph.ordRank termV + SimpleGraph.ordRank termV) = 1 := by
    rw [← two_mul, pow_mul]; norm_num
  rw [hsign, one_mul, G.arborescenceWeightSum_one termV] at harb2
  have hmat : ∀ d₁ d₂ : DecidableEq (Finset.Icc (supportMin c) (supportMax c)),
      @DirectedMultigraph.outLaplacianMatrix _ _ ℤ _ d₁ _ G (fun _ ↦ (1 : ℤ)) =
      @DirectedMultigraph.outLaplacianMatrix _ _ ℤ _ d₂ _ G (fun _ ↦ (1 : ℤ)) := fun d₁ d₂ ↦ by
    cases Subsingleton.elim d₁ d₂; rfl
  have hcon :
      ((G.outLaplacianMatrix (fun _ ↦ (1 : ℤ))).submatrix
        (SimpleGraph.eraseOrderEmb termV) (SimpleGraph.eraseOrderEmb termV)).det =
      (((@DirectedMultigraph.outLaplacianMatrix _ _ ℤ _
          (@LinearOrder.toDecidableEq (Finset.Icc (supportMin c) (supportMax c)) _) _
          G (fun _ ↦ (1 : ℤ))).submatrix
        (SimpleGraph.eraseOrderEmb termV) (SimpleGraph.eraseOrderEmb termV)).det) := by
    rw [hmat _ (@LinearOrder.toDecidableEq (Finset.Icc (supportMin c) (supportMax c)) _)]
  exact ⟨harb1, hcon.trans harb2, by exact_mod_cast card_isInArborescence_trinomial m hk_mem⟩

end Papers.arxiv_2510_02727

end
