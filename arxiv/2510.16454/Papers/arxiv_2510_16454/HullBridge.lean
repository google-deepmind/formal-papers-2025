module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Kucherov, Yakov Nekrich, "Online
   computation of normalized substring complexity", arXiv:2510.16454,
   https://arxiv.org/abs/2510.16454. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16454.HullTree

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Overmars–van Leeuwen Upper Bridge and Hull Merge (`HullBridge`)

This module formalizes the $O(\log n)$ worst-case Overmars–van Leeuwen upper bridge search
(`HullTree.bridge`) and persistent AVL upper-hull merge (`HullTree.merge`) on `HullTree`,
proving both exact mathematical correctness (`bridge_spec`, `merge_spec`) and worst-case
node-visit bounds (`bridgeSteps_le_height`, `mergeVisits_le`).

## Main definitions

* `Papers.«arxiv-2510.16454».HullTree.bridgeGoLeft`, `HullTree.bridge`, `HullTree.bridgeSteps`:
  Overmars–van Leeuwen upper-bridge search and step count.
* `Papers.«arxiv-2510.16454».HullTree.merge`, `HullTree.mergeVisits`: persistent $O(\log n)$
  upper-hull merge combining `bridge`, `splitLe`, `splitGe`, and `join`.

## Main results

* `Papers.«arxiv-2510.16454».HullTree.bridge_spec`, `HullTree.bridgeSteps_le_height`: exact
  strict upper bridge and `L.height + R.height` worst-case step bound.
* `Papers.«arxiv-2510.16454».HullTree.merge_spec`, `HullTree.mergeVisits_le`: exact upper-hull
  merge correctness and `6 * (L.height + R.height) + 3` worst-case visit bound.

## References

* G. Kucherov and Y. Nekrich, *Online computation of normalized substring complexity*,
  arXiv:2510.16454 (2025).
* M. H. Overmars and J. van Leeuwen, *Maintenance of configurations in the plane*,
  J. Comput. System Sci. 23(2):166–204 (1981).
-/

namespace Papers.arxiv_2510_16454

public section

namespace HullTree

/-! ### Overmars–van Leeuwen $O(\log n)$ Upper Bridge and Hull Merge -/

/-- Exact integer check for the Overmars–van Leeuwen `(rightL, leftR)` separator test:
given `pL.1 < bL.1 ≤ xSep < aR.1 < pR.1` with `0 < cross pL pR bL` and `0 < cross pL pR aR`
(so line `eL = (pL, bL)` has strictly greater slope than line `eR = (aR, pR)`), returns `true`
iff at `x = xSep`, `eL(xSep) ≥ eR(xSep)` (equivalently the intersection satisfies `x_I ≤ xSep`). -/
@[expose] def bridgeGoLeft (pL bL aR pR : ℤ × ℤ) (xSep : ℤ) : Bool :=
  let dxL := bL.1 - pL.1
  let dyL := bL.2 - pL.2
  let dxR := pR.1 - aR.1
  let dyR := pR.2 - aR.2
  decide ((pL.2 * dxL + dyL * (xSep - pL.1)) * dxR ≥
          (aR.2 * dxR + dyR * (xSep - aR.1)) * dxL)

/-- Overmars–van Leeuwen $O(\log n)$ upper bridge search between two horizontally separated
non-empty `HullTree`s `L` and `R` (with `∀ p ∈ L.toList, p.1 ≤ xSep` and
`∀ q ∈ R.toList, xSep < q.1`). Returns the strict upper bridge endpoints `(u, v)`. -/
@[expose] def bridge (xSep : ℤ) (defL defR : ℤ × ℤ) : HullTree → HullTree → (ℤ × ℤ) × (ℤ × ℤ)
  | .nil, _ => (defL, defR)
  | _, .nil => (defL, defR)
  | .node pL hL lL rL lmL rmL, .node pR hR lR rR lmR rmR =>
      let L := HullTree.node pL hL lL rL lmL rmL
      let R := HullTree.node pR hR lR rR lmR rmR
      let leftL : Bool := match lL.rightMost? with
        | some aL => decide (0 ≤ cross pL pR aL)
        | none => false
      let rightL : Bool := match rL.leftMost? with
        | some bL => decide (0 < cross pL pR bL)
        | none => false
      let leftR : Bool := match lR.rightMost? with
        | some aR => decide (0 < cross pL pR aR)
        | none => false
      let rightR : Bool := match rR.leftMost? with
        | some bR => decide (0 ≤ cross pL pR bR)
        | none => false
      if leftL && rightR then bridge xSep pL pR lL rR
      else if leftL && !rightR then bridge xSep pL pR lL R
      else if !leftL && rightR then bridge xSep pL pR L rR
      else if rightL && !leftR then bridge xSep pL pR rL R
      else if !rightL && leftR then bridge xSep pL pR L lR
      else if rightL && leftR then
        match rL.leftMost?, lR.rightMost? with
        | some bL, some aR =>
          if bridgeGoLeft pL bL aR pR xSep then bridge xSep pL pR rL R
          else bridge xSep pL pR L lR
        | _, _ => (pL, pR)
      else
        (pL, pR)
termination_by L R => L.size + R.size
decreasing_by
  all_goals simp only [size_node]; omega

/-- Exact node-visit count of `bridge`. -/
@[expose] def bridgeSteps (xSep : ℤ) : HullTree → HullTree → ℕ
  | .nil, _ => 0
  | _, .nil => 0
  | .node pL hL lL rL lmL rmL, .node pR hR lR rR lmR rmR =>
      let L := HullTree.node pL hL lL rL lmL rmL
      let R := HullTree.node pR hR lR rR lmR rmR
      let leftL : Bool := match lL.rightMost? with
        | some aL => decide (0 ≤ cross pL pR aL)
        | none => false
      let rightL : Bool := match rL.leftMost? with
        | some bL => decide (0 < cross pL pR bL)
        | none => false
      let leftR : Bool := match lR.rightMost? with
        | some aR => decide (0 < cross pL pR aR)
        | none => false
      let rightR : Bool := match rR.leftMost? with
        | some bR => decide (0 ≤ cross pL pR bR)
        | none => false
      if leftL && rightR then 1 + bridgeSteps xSep lL rR
      else if leftL && !rightR then 1 + bridgeSteps xSep lL R
      else if !leftL && rightR then 1 + bridgeSteps xSep L rR
      else if rightL && !leftR then 1 + bridgeSteps xSep rL R
      else if !rightL && leftR then 1 + bridgeSteps xSep L lR
      else if rightL && leftR then
        match rL.leftMost?, lR.rightMost? with
        | some bL, some aR =>
          if bridgeGoLeft pL bL aR pR xSep then 1 + bridgeSteps xSep rL R
          else 1 + bridgeSteps xSep L lR
        | _, _ => 1
      else
        1
termination_by L R => L.size + R.size
decreasing_by
  all_goals simp only [size_node]; omega

/-- Worst-case $O(\log n)$ step bound for Overmars–van Leeuwen `bridge`:
`bridgeSteps xSep L R ≤ L.height + R.height`. -/
theorem bridgeSteps_le_height (xSep : ℤ) :
    ∀ {L R : HullTree}, L.ShapeValid → R.ShapeValid →
      bridgeSteps xSep L R ≤ L.height + R.height := by
  intro L R
  induction hn : L.size + R.size using Nat.strong_induction_on generalizing L R with
  | ind n ih =>
    intro hL hR
    cases L with
    | nil => simp [bridgeSteps]
    | node pL hLh lL rL lmL rmL =>
      cases R with
      | nil => simp [bridgeSteps]
      | node pR hRh lR rR lmR rmR =>
        rcases hL with ⟨hlL, hrL, hhL, hL1, hL2, hLlm, hLrm⟩
        rcases hR with ⟨hlR, hrR, hhR, hR1, hR2, hRlm, hRrm⟩
        have hLv : (HullTree.node pL hLh lL rL lmL rmL).ShapeValid :=
          ⟨hlL, hrL, hhL, hL1, hL2, hLlm, hLrm⟩
        have hRv : (HullTree.node pR hRh lR rR lmR rmR).ShapeValid :=
          ⟨hlR, hrR, hhR, hR1, hR2, hRlm, hRrm⟩
        have hLsz : (HullTree.node pL hLh lL rL lmL rmL).size = 1 + lL.size + rL.size := rfl
        have hRsz : (HullTree.node pR hRh lR rR lmR rmR).size = 1 + lR.size + rR.size := rfl
        conv_lhs => unfold bridgeSteps
        dsimp only
        simp only [height_node]
        split_ifs
        · have h := ih (lL.size + rR.size) (by omega) rfl hlL hrR; omega
        · have h := ih (lL.size + (HullTree.node pR hRh lR rR lmR rmR).size)
            (by omega) rfl hlL hRv
          simp only [height_node] at h; omega
        · have h := ih ((HullTree.node pL hLh lL rL lmL rmL).size + rR.size)
            (by omega) rfl hLv hrR
          simp only [height_node] at h; omega
        · have h := ih (rL.size + (HullTree.node pR hRh lR rR lmR rmR).size)
            (by omega) rfl hrL hRv
          simp only [height_node] at h; omega
        · have h := ih ((HullTree.node pL hLh lL rL lmL rmL).size + lR.size)
            (by omega) rfl hLv hlR
          simp only [height_node] at h; omega
        · cases rL.leftMost? <;> cases lR.rightMost? <;> dsimp only
          · omega
          · omega
          · omega
          · split_ifs
            · have h := ih (rL.size + (HullTree.node pR hRh lR rR lmR rmR).size)
                (by omega) rfl hrL hRv
              simp only [height_node] at h; omega
            · have h := ih ((HullTree.node pL hLh lL rL lmL rmL).size + lR.size)
                (by omega) rfl hLv hlR
              simp only [height_node] at h; omega
        · omega

/-! ### Exact Overmars–van Leeuwen Bridge Correctness (`bridge_spec`) -/

/-- Concavity helper: on an `IsUpperChain`, every vertex `q` lies on or below every chord
`(a, b)` of two vertices with `a.1 < b.1` when `q` is outside the open interval `(a.1, b.1)`,
and on or below any adjacent edge `(a, b)` everywhere. -/
private lemma isUpperChain_cross_adj_le {C : List (ℤ × ℤ)} (hC : IsUpperChain C)
    {k : ℕ} (hk : k + 1 < C.length) {q : ℤ × ℤ} (hq : q ∈ C) :
    cross C[k] C[k + 1] q ≤ 0 := by
  have hb := hC.mem_isBelowUpperChain hq
  exact isBelowUpperChain_edge hb hk

private lemma isUpperChain_cross_triple_le {C : List (ℤ × ℤ)} (hC : IsUpperChain C)
    {a b c : ℤ × ℤ} (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C)
    (hab : a.1 ≤ b.1) (hbc : b.1 ≤ c.1) : cross a b c ≤ 0 := by
  obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem hb
  obtain ⟨ic, hic, rfl⟩ := List.getElem_of_mem hc
  have hx : ∀ {i j : ℕ} (hij : i < j) (hj : j < C.length), C[i].1 < C[j].1 :=
    fun hij hj => List.pairwise_iff_getElem.mp hC.1 _ _ (lt_trans hij hj) hj hij
  have hiab : ia ≤ ib := by
    by_contra h; have := hx (by omega : ib < ia) hia; omega
  have hibc : ib ≤ ic := by
    by_contra h; have := hx (by omega : ic < ib) hib; omega
  by_cases h1 : ia = ib
  · subst h1; simp only [cross_eq_det]; ring_nf; omega
  · by_cases h2 : ib = ic
    · subst h2; simp only [cross_eq_det]; ring_nf; omega
    · exact le_of_lt (hC.cross_lt (by omega) (by omega) hic)

/-- Local supporting-line propagation on a `Valid` `HullTree` node: if `aL = l.rightMost?` has
`cross pL pR aL < 0` (or `l = nil`) and `bL = r.leftMost?` has `cross pL pR bL ≤ 0` (or `r = nil`),
then every `u ∈ node.toList` satisfies `cross pL pR u ≤ 0` (and `< 0` when `u.1 < pL.1`). -/
private lemma node_all_below_left {pL pR : ℤ × ℤ} {h : ℕ} {lL rL : HullTree} {lmL rmL : ℤ × ℤ}
    (hL : (HullTree.node pL h lL rL lmL rmL).Valid)
    (hsep : ∀ u ∈ (HullTree.node pL h lL rL lmL rmL).toList, u.1 < pR.1)
    (hnoLeft : ∀ aL, lL.rightMost? = some aL → cross pL pR aL < 0)
    (hnoRight : ∀ bL, rL.leftMost? = some bL → cross pL pR bL ≤ 0) :
    ∀ u ∈ (HullTree.node pL h lL rL lmL rmL).toList,
      cross pL pR u ≤ 0 ∧ (u.1 < pL.1 → cross pL pR u < 0) := by
  set T := HullTree.node pL h lL rL lmL rmL
  rcases hL with ⟨⟨hsl, hsr, _, _, _, _, _⟩, hcl⟩
  have hLx : ∀ {i j : ℕ} (hij : i < j) (hj : j < T.toList.length), T.toList[i].1 < T.toList[j].1 :=
    fun hij hj => List.pairwise_iff_getElem.mp hcl.1 _ _ (lt_trans hij hj) hj hij
  have hPget : T.toList[lL.toList.length]'(by simp [T, toList_node]) = pL := by
    simp only [T, toList_node, List.append_assoc]; rw [List.getElem_append_right le_rfl]; simp
  have hpLpR : pL.1 < pR.1 := hsep pL (by simp [T, toList_node])
  intro u hu
  obtain ⟨iu, hiu, rfl⟩ := List.getElem_of_mem hu
  rcases lt_trichotomy iu lL.toList.length with hlt | rfl | hgt
  · have hlpos : 0 < lL.toList.length := by omega
    have hrm_eq := hsl.rightMost?_eq_getLast?
    have haL_mem : lL.rightMost? = some (lL.toList[lL.toList.length - 1]'(by omega)) := by
      rw [hrm_eq, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    set aL := lL.toList[lL.toList.length - 1]'(by omega)
    have haL_get : T.toList[lL.toList.length - 1]'(by simp [T, toList_node]; omega) = aL := by
      simp only [T, toList_node, List.append_assoc]; rw [List.getElem_append_left (by omega)]
    have haL_neg : cross pL pR aL < 0 := hnoLeft aL haL_mem
    have hcr_adj : cross aL pL T.toList[iu] ≤ 0 := by
      have h := isUpperChain_cross_adj_le hcl (k := lL.toList.length - 1)
        (by simp [T, toList_node]; omega) (List.getElem_mem hiu)
      have hadd : lL.toList.length - 1 + 1 = lL.toList.length := by omega
      simp only [haL_get, hadd, hPget] at h
      exact h
    have haL_lt_pL : aL.1 < pL.1 := by
      have h := hLx (by omega : lL.toList.length - 1 < lL.toList.length) (by simp [T, toList_node])
      rwa [haL_get, hPget] at h
    have hu_le_aL : T.toList[iu].1 ≤ aL.1 := by
      rw [← haL_get]
      by_cases heq : iu = lL.toList.length - 1
      · subst heq; exact le_rfl
      · exact le_of_lt (hLx (by omega) (by simp [T, toList_node]; omega))
    have hneg : cross pL pR T.toList[iu] < 0 := by
      simp only [cross_eq_det] at haL_neg hcr_adj ⊢
      have hid : (pL.1 - aL.1) * ((pR.1 - pL.1) * (T.toList[iu].2 - pL.2) -
            (pR.2 - pL.2) * (T.toList[iu].1 - pL.1)) =
          (pR.1 - pL.1) * ((pL.1 - aL.1) * (T.toList[iu].2 - aL.2) -
            (pL.2 - aL.2) * (T.toList[iu].1 - aL.1)) +
          (pL.1 - T.toList[iu].1) * ((pR.1 - pL.1) * (aL.2 - pL.2) -
            (pR.2 - pL.2) * (aL.1 - pL.1)) := by ring
      nlinarith
    exact ⟨le_of_lt hneg, fun _ => hneg⟩
  · rw [hPget]; exact ⟨by simp only [cross_eq_det]; ring_nf; omega, fun h => by omega⟩
  · have hrpos : 0 < rL.toList.length := by simp [T, toList_node] at hiu; omega
    have hlm_eq := hsr.leftMost?_eq_head?
    have hbL_mem : rL.leftMost? = some (rL.toList[0]'hrpos) := by
      rw [hlm_eq, List.head?_eq_getElem?, List.getElem?_eq_getElem hrpos]
    set bL := rL.toList[0]'hrpos
    have hbL_get : T.toList[lL.toList.length + 1]'(by simp [T, toList_node]; omega) = bL := by
      simp only [T, toList_node, List.append_assoc, List.cons_append, List.nil_append]
      rw [List.getElem_append_right (by omega)]
      simp only [show lL.toList.length + 1 - lL.toList.length = 1 by omega,
        List.getElem_cons_succ]
      rfl
    have hbL_le : cross pL pR bL ≤ 0 := hnoRight bL hbL_mem
    have hcr_adj : cross pL bL T.toList[iu] ≤ 0 := by
      have h := isUpperChain_cross_adj_le hcl (k := lL.toList.length)
        (by simp [T, toList_node]; omega) (List.getElem_mem hiu)
      rwa [hPget, hbL_get] at h
    have hpL_lt_bL : pL.1 < bL.1 := by
      have h := hLx (by omega : lL.toList.length < lL.toList.length + 1)
        (by simp [T, toList_node]; omega)
      rwa [hPget, hbL_get] at h
    have hbL_le_u : bL.1 ≤ T.toList[iu].1 := by
      rw [← hbL_get]
      by_cases heq : iu = lL.toList.length + 1
      · subst heq; exact le_rfl
      · exact le_of_lt (hLx (by omega) hiu)
    have hle : cross pL pR T.toList[iu] ≤ 0 := by
      simp only [cross_eq_det] at hbL_le hcr_adj ⊢
      have hid : (bL.1 - pL.1) * ((pR.1 - pL.1) * (T.toList[iu].2 - pL.2) -
            (pR.2 - pL.2) * (T.toList[iu].1 - pL.1)) =
          (pR.1 - pL.1) * ((bL.1 - pL.1) * (T.toList[iu].2 - pL.2) -
            (bL.2 - pL.2) * (T.toList[iu].1 - pL.1)) +
          (T.toList[iu].1 - pL.1) * ((pR.1 - pL.1) * (bL.2 - pL.2) -
            (pR.2 - pL.2) * (bL.1 - pL.1)) := by ring
      nlinarith
    exact ⟨hle, fun hlt' => by omega⟩

/-- Symmetric local supporting-line propagation on the right `HullTree` node. -/
private lemma node_all_below_right {pL pR : ℤ × ℤ} {h : ℕ} {lR rR : HullTree} {lmR rmR : ℤ × ℤ}
    (hR : (HullTree.node pR h lR rR lmR rmR).Valid)
    (hsep : ∀ v ∈ (HullTree.node pR h lR rR lmR rmR).toList, pL.1 < v.1)
    (hnoLeft : ∀ aR, lR.rightMost? = some aR → cross pL pR aR ≤ 0)
    (hnoRight : ∀ bR, rR.leftMost? = some bR → cross pL pR bR < 0) :
    ∀ v ∈ (HullTree.node pR h lR rR lmR rmR).toList,
      cross pL pR v ≤ 0 ∧ (pR.1 < v.1 → cross pL pR v < 0) := by
  set T := HullTree.node pR h lR rR lmR rmR
  rcases hR with ⟨⟨hsl, hsr, _, _, _, _, _⟩, hcr⟩
  have hRx : ∀ {i j : ℕ} (hij : i < j) (hj : j < T.toList.length), T.toList[i].1 < T.toList[j].1 :=
    fun hij hj => List.pairwise_iff_getElem.mp hcr.1 _ _ (lt_trans hij hj) hj hij
  have hPget : T.toList[lR.toList.length]'(by simp [T, toList_node]) = pR := by
    simp only [T, toList_node, List.append_assoc]; rw [List.getElem_append_right le_rfl]; simp
  have hpLpR : pL.1 < pR.1 := hsep pR (by simp [T, toList_node])
  intro v hv
  obtain ⟨iv, hiv, rfl⟩ := List.getElem_of_mem hv
  rcases lt_trichotomy iv lR.toList.length with hlt | rfl | hgt
  · have hlpos : 0 < lR.toList.length := by omega
    have hrm_eq := hsl.rightMost?_eq_getLast?
    have haR_mem : lR.rightMost? = some (lR.toList[lR.toList.length - 1]'(by omega)) := by
      rw [hrm_eq, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    set aR := lR.toList[lR.toList.length - 1]'(by omega)
    have haR_get : T.toList[lR.toList.length - 1]'(by simp [T, toList_node]; omega) = aR := by
      simp only [T, toList_node, List.append_assoc]; rw [List.getElem_append_left (by omega)]
    have haR_le : cross pL pR aR ≤ 0 := hnoLeft aR haR_mem
    have hcr_adj : cross aR pR T.toList[iv] ≤ 0 := by
      have h := isUpperChain_cross_adj_le hcr (k := lR.toList.length - 1)
        (by simp [T, toList_node]; omega) (List.getElem_mem hiv)
      have hadd : lR.toList.length - 1 + 1 = lR.toList.length := by omega
      simp only [haR_get, hadd, hPget] at h
      exact h
    have haR_lt_pR : aR.1 < pR.1 := by
      have h := hRx (by omega : lR.toList.length - 1 < lR.toList.length) (by simp [T, toList_node])
      rwa [haR_get, hPget] at h
    have hv_le_aR : T.toList[iv].1 ≤ aR.1 := by
      rw [← haR_get]
      by_cases heq : iv = lR.toList.length - 1
      · subst heq; exact le_rfl
      · exact le_of_lt (hRx (by omega) (by simp [T, toList_node]; omega))
    have hle : cross pL pR T.toList[iv] ≤ 0 := by
      simp only [cross_eq_det] at haR_le hcr_adj ⊢
      have hid : (pR.1 - aR.1) * ((pR.1 - pL.1) * (T.toList[iv].2 - pL.2) -
            (pR.2 - pL.2) * (T.toList[iv].1 - pL.1)) =
          (pR.1 - pL.1) * ((pR.1 - aR.1) * (T.toList[iv].2 - aR.2) -
            (pR.2 - aR.2) * (T.toList[iv].1 - aR.1)) +
          (pR.1 - T.toList[iv].1) * ((pR.1 - pL.1) * (aR.2 - pL.2) -
            (pR.2 - pL.2) * (aR.1 - pL.1)) := by ring
      nlinarith
    exact ⟨hle, fun hgt' => by omega⟩
  · rw [hPget]; exact ⟨by simp only [cross_eq_det]; ring_nf; omega, fun h => by omega⟩
  · have hrpos : 0 < rR.toList.length := by simp [T, toList_node] at hiv; omega
    have hlm_eq := hsr.leftMost?_eq_head?
    have hbR_mem : rR.leftMost? = some (rR.toList[0]'hrpos) := by
      rw [hlm_eq, List.head?_eq_getElem?, List.getElem?_eq_getElem hrpos]
    set bR := rR.toList[0]'hrpos
    have hbR_get : T.toList[lR.toList.length + 1]'(by simp [T, toList_node]; omega) = bR := by
      simp only [T, toList_node, List.append_assoc, List.cons_append, List.nil_append]
      rw [List.getElem_append_right (by omega)]
      simp only [show lR.toList.length + 1 - lR.toList.length = 1 by omega,
        List.getElem_cons_succ]
      rfl
    have hbR_neg : cross pL pR bR < 0 := hnoRight bR hbR_mem
    have hcr_adj : cross pR bR T.toList[iv] ≤ 0 := by
      have h := isUpperChain_cross_adj_le hcr (k := lR.toList.length)
        (by simp [T, toList_node]; omega) (List.getElem_mem hiv)
      rwa [hPget, hbR_get] at h
    have hpR_lt_bR : pR.1 < bR.1 := by
      have h := hRx (by omega : lR.toList.length < lR.toList.length + 1)
        (by simp [T, toList_node]; omega)
      rwa [hPget, hbR_get] at h
    have hbR_le_v : bR.1 ≤ T.toList[iv].1 := by
      rw [← hbR_get]
      by_cases heq : iv = lR.toList.length + 1
      · subst heq; exact le_rfl
      · exact le_of_lt (hRx (by omega) hiv)
    have hneg : cross pL pR T.toList[iv] < 0 := by
      simp only [cross_eq_det] at hbR_neg hcr_adj ⊢
      have hid : (bR.1 - pR.1) * ((pR.1 - pL.1) * (T.toList[iv].2 - pL.2) -
            (pR.2 - pL.2) * (T.toList[iv].1 - pL.1)) =
          (pR.1 - pL.1) * ((bR.1 - pR.1) * (T.toList[iv].2 - pR.2) -
            (bR.2 - pR.2) * (T.toList[iv].1 - pR.1)) +
          (T.toList[iv].1 - pR.1) * ((pR.1 - pL.1) * (bR.2 - pL.2) -
            (pR.2 - pL.2) * (bR.1 - pL.1)) := by ring
      nlinarith
    exact ⟨le_of_lt hneg, fun _ => hneg⟩

/-- Pure geometric helper for Claim A: if `aL.1 < pL.1 ≤ uStar.1 < pR.1` and `0 ≤ cross pL pR aL`,
contradicts `cross uStar vStar aL < 0`, `cross uStar vStar pR ≤ 0`, `cross aL pL uStar ≤ 0`. -/
private lemma bridge_claimA_geom {aL pL pR uStar vStar : ℤ × ℤ}
    (haL_lt : aL.1 < pL.1) (hpL_le : pL.1 ≤ uStar.1) (hu_lt_pR : uStar.1 < pR.1)
    (hu_lt_v : uStar.1 < vStar.1)
    (hcr : 0 ≤ cross pL pR aL) (h1 : cross uStar vStar aL < 0)
    (h2 : cross uStar vStar pR ≤ 0) (h3 : cross aL pL uStar ≤ 0) : False := by
  have hcr' : 0 ≤ cross aL pL pR := by rw [cross_cycle]; exact hcr
  simp only [cross_eq_det] at h1 h2 h3 hcr'
  have hid1 : (vStar.1 - uStar.1) *
        ((uStar.1 - aL.1) * (pR.2 - aL.2) - (uStar.2 - aL.2) * (pR.1 - aL.1)) =
      (pR.1 - uStar.1) *
        ((vStar.1 - uStar.1) * (aL.2 - uStar.2) - (vStar.2 - uStar.2) * (aL.1 - uStar.1)) +
      (uStar.1 - aL.1) *
        ((vStar.1 - uStar.1) * (pR.2 - uStar.2) - (vStar.2 - uStar.2) * (pR.1 - uStar.1)) := by
    ring
  have hid2 : (pL.1 - aL.1) *
        ((uStar.1 - aL.1) * (pR.2 - aL.2) - (uStar.2 - aL.2) * (pR.1 - aL.1)) =
      -(pR.1 - aL.1) *
        ((pL.1 - aL.1) * (uStar.2 - aL.2) - (pL.2 - aL.2) * (uStar.1 - aL.1)) +
      (uStar.1 - aL.1) *
        ((pL.1 - aL.1) * (pR.2 - aL.2) - (pL.2 - aL.2) * (pR.1 - aL.1)) := by
    ring
  have haup : (uStar.1 - aL.1) * (pR.2 - aL.2) - (uStar.2 - aL.2) * (pR.1 - aL.1) < 0 := by
    nlinarith
  nlinarith

/-- Pure geometric helper for Claim B (mirror of Claim A). -/
private lemma bridge_claimB_geom {pL pR bR uStar vStar : ℤ × ℤ}
    (hpL_lt_v : pL.1 < vStar.1) (hv_le_pR : vStar.1 ≤ pR.1) (hpR_lt_bR : pR.1 < bR.1)
    (hu_lt_v : uStar.1 < vStar.1)
    (hcr : 0 ≤ cross pL pR bR) (h1 : cross uStar vStar bR < 0)
    (h2 : cross uStar vStar pL ≤ 0) (h3 : cross vStar pR bR ≤ 0) : False := by
  simp only [cross_eq_det] at h1 h2 h3 hcr
  have hid1 : (vStar.1 - uStar.1) *
        ((vStar.1 - pL.1) * (bR.2 - pL.2) - (vStar.2 - pL.2) * (bR.1 - pL.1)) =
      (bR.1 - vStar.1) *
        ((vStar.1 - uStar.1) * (pL.2 - uStar.2) - (vStar.2 - uStar.2) * (pL.1 - uStar.1)) +
      (vStar.1 - pL.1) *
        ((vStar.1 - uStar.1) * (bR.2 - uStar.2) - (vStar.2 - uStar.2) * (bR.1 - uStar.1)) := by
    ring
  have hid2 : (bR.1 - pR.1) *
        ((vStar.1 - pL.1) * (bR.2 - pL.2) - (vStar.2 - pL.2) * (bR.1 - pL.1)) =
      -(bR.1 - pL.1) *
        ((pR.1 - vStar.1) * (bR.2 - vStar.2) - (pR.2 - vStar.2) * (bR.1 - vStar.1)) +
      (bR.1 - vStar.1) *
        ((pR.1 - pL.1) * (bR.2 - pL.2) - (pR.2 - pL.2) * (bR.1 - pL.1)) := by
    ring
  have hpvb : (vStar.1 - pL.1) * (bR.2 - pL.2) - (vStar.2 - pL.2) * (bR.1 - pL.1) < 0 := by
    nlinarith
  nlinarith

/-- Pure geometric helper for pushing the left cursor right (`pL.1 < uStar.1`). -/
private lemma bridge_pushRightL_geom {pL bL uStar vStar : ℤ × ℤ}
    (hu_le : uStar.1 ≤ pL.1) (hpL_lt_bL : pL.1 < bL.1) (hbL_lt_v : bL.1 < vStar.1)
    (hpos : 0 < cross pL vStar bL) (h1 : cross uStar vStar bL ≤ 0)
    (h2 : cross uStar pL bL ≤ 0) : False := by
  simp only [cross_eq_det] at hpos h1 h2
  have hid : (bL.1 - uStar.1) *
        ((vStar.1 - pL.1) * (bL.2 - pL.2) - (vStar.2 - pL.2) * (bL.1 - pL.1)) =
      (bL.1 - pL.1) *
        ((vStar.1 - uStar.1) * (bL.2 - uStar.2) - (vStar.2 - uStar.2) * (bL.1 - uStar.1)) +
      (vStar.1 - bL.1) *
        ((pL.1 - uStar.1) * (bL.2 - uStar.2) - (pL.2 - uStar.2) * (bL.1 - uStar.1)) := by
    ring
  nlinarith

/-- Pure geometric helper for pushing the right cursor left (`vStar.1 < pR.1`). -/
private lemma bridge_pushLeftR_geom {aR pR uStar vStar : ℤ × ℤ}
    (hu_lt_aR : uStar.1 < aR.1) (haR_lt_pR : aR.1 < pR.1) (hpR_le : pR.1 ≤ vStar.1)
    (hpos : 0 < cross uStar pR aR) (h1 : cross uStar vStar aR ≤ 0)
    (h2 : cross aR pR vStar ≤ 0) : False := by
  simp only [cross_eq_det] at hpos h1 h2
  have hid : (vStar.1 - aR.1) *
        ((pR.1 - uStar.1) * (aR.2 - uStar.2) - (pR.2 - uStar.2) * (aR.1 - uStar.1)) =
      (pR.1 - aR.1) *
        ((vStar.1 - uStar.1) * (aR.2 - uStar.2) - (vStar.2 - uStar.2) * (aR.1 - uStar.1)) +
      (aR.1 - uStar.1) *
        ((pR.1 - aR.1) * (vStar.2 - aR.2) - (pR.2 - aR.2) * (vStar.1 - aR.1)) := by
    ring
  nlinarith

/-- Pure geometric helper for Branch 7: two mutually supporting strict upper bridges across a
separator must have identical endpoint `x`-coordinates. -/
private lemma bridge_branch7_unique_x {pL pR uStar vStar : ℤ × ℤ}
    (hpL_lt_pR : pL.1 < pR.1) (hu_lt_v : uStar.1 < vStar.1)
    (hpL_lt_v : pL.1 < vStar.1) (hu_lt_pR : uStar.1 < pR.1)
    (hu_bel : cross pL pR uStar ≤ 0) (hu_str : uStar.1 < pL.1 → cross pL pR uStar < 0)
    (hv_bel : cross pL pR vStar ≤ 0) (hv_str : pR.1 < vStar.1 → cross pL pR vStar < 0)
    (hpL_bel : cross uStar vStar pL ≤ 0) (hpL_str : pL.1 < uStar.1 → cross uStar vStar pL < 0)
    (hpR_bel : cross uStar vStar pR ≤ 0) (hpR_str : vStar.1 < pR.1 → cross uStar vStar pR < 0) :
    uStar.1 = pL.1 ∧ vStar.1 = pR.1 := by
  let dVal (x : ℤ) : ℤ :=
    (pR.1 - pL.1) * ((vStar.1 - uStar.1) * uStar.2 + (vStar.2 - uStar.2) * (x - uStar.1)) -
    (vStar.1 - uStar.1) * ((pR.1 - pL.1) * pL.2 + (pR.2 - pL.2) * (x - pL.1))
  have hd_u : dVal uStar.1 = (vStar.1 - uStar.1) * cross pL pR uStar := by
    simp only [dVal, cross_eq_det]; ring
  have hd_v : dVal vStar.1 = (vStar.1 - uStar.1) * cross pL pR vStar := by
    simp only [dVal, cross_eq_det]; ring
  have hd_pL : dVal pL.1 = -(pR.1 - pL.1) * cross uStar vStar pL := by
    simp only [dVal, cross_eq_det]; ring
  have hd_pR : dVal pR.1 = -(pR.1 - pL.1) * cross uStar vStar pR := by
    simp only [dVal, cross_eq_det]; ring
  have hd_aff : ∀ x₁ x₂ x₃ : ℤ,
      (x₃ - x₁) * dVal x₂ = (x₃ - x₂) * dVal x₁ + (x₂ - x₁) * dVal x₃ := by
    intro x₁ x₂ x₃; simp only [dVal]; ring
  have hdu_le : dVal uStar.1 ≤ 0 := by
    rw [hd_u]; exact mul_nonpos_of_nonneg_of_nonpos (by omega) hu_bel
  have hdv_le : dVal vStar.1 ≤ 0 := by
    rw [hd_v]; exact mul_nonpos_of_nonneg_of_nonpos (by omega) hv_bel
  have hdpL_ge : 0 ≤ dVal pL.1 := by rw [hd_pL]; nlinarith
  have hdpR_ge : 0 ≤ dVal pR.1 := by rw [hd_pR]; nlinarith
  have haff_uLv := hd_aff uStar.1 pL.1 vStar.1
  have haff_uRv := hd_aff uStar.1 pR.1 vStar.1
  have haff_LuR := hd_aff pL.1 uStar.1 pR.1
  have haff_LvR := hd_aff pL.1 vStar.1 pR.1
  have hdu_lt_of : uStar.1 < pL.1 → dVal uStar.1 < 0 := fun h => by
    rw [hd_u]; exact mul_neg_of_pos_of_neg (by omega) (hu_str h)
  have hdv_lt_of : pR.1 < vStar.1 → dVal vStar.1 < 0 := fun h => by
    rw [hd_v]; exact mul_neg_of_pos_of_neg (by omega) (hv_str h)
  have hdpL_gt_of : pL.1 < uStar.1 → 0 < dVal pL.1 := fun h => by
    rw [hd_pL]; have := hpL_str h; nlinarith
  have hdpR_gt_of : vStar.1 < pR.1 → 0 < dVal pR.1 := fun h => by
    rw [hd_pR]; have := hpR_str h; nlinarith
  generalize dVal uStar.1 = du at hdu_le haff_uLv haff_uRv haff_LuR hdu_lt_of
  generalize dVal vStar.1 = dv at hdv_le haff_uLv haff_uRv haff_LvR hdv_lt_of
  generalize dVal pL.1 = dpL at hdpL_ge haff_uLv haff_LuR haff_LvR hdpL_gt_of
  generalize dVal pR.1 = dpR at hdpR_ge haff_uRv haff_LuR haff_LvR hdpR_gt_of
  have hu_eq_x : uStar.1 = pL.1 := by
    rcases lt_trichotomy uStar.1 pL.1 with hlt | heq | hgt
    · have h1 := mul_nonneg (by omega : 0 ≤ vStar.1 - uStar.1) hdpL_ge
      have h2 := mul_neg_of_pos_of_neg (by omega : 0 < vStar.1 - pL.1) (hdu_lt_of hlt)
      have h3 := mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ pL.1 - uStar.1) hdv_le
      omega
    · exact heq
    · have h1 := mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ pR.1 - pL.1) hdu_le
      have h2 := mul_pos (by omega : 0 < pR.1 - uStar.1) (hdpL_gt_of hgt)
      have h3 := mul_nonneg (by omega : 0 ≤ uStar.1 - pL.1) hdpR_ge
      omega
  have hv_eq_x : vStar.1 = pR.1 := by
    rcases lt_trichotomy vStar.1 pR.1 with hlt | heq | hgt
    · have h1 := mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ pR.1 - pL.1) hdv_le
      have h2 := mul_nonneg (by omega : 0 ≤ pR.1 - vStar.1) hdpL_ge
      have h3 := mul_pos (by omega : 0 < vStar.1 - pL.1) (hdpR_gt_of hlt)
      omega
    · exact heq
    · have h1 := mul_nonneg (by omega : 0 ≤ vStar.1 - uStar.1) hdpR_ge
      have h2 := mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ vStar.1 - pR.1) hdu_le
      have h3 := mul_neg_of_pos_of_neg (by omega : 0 < pR.1 - uStar.1) (hdv_lt_of hgt)
      omega
  exact ⟨hu_eq_x, hv_eq_x⟩

/-- Pure geometric helper for Branch 4 (`rightL && !leftR`). -/
private lemma bridge_branch4_geom {pL pR bL vStar : ℤ × ℤ}
    (hpL_lt_pR : pL.1 < pR.1) (hpL_lt_bL : pL.1 < bL.1) (hpL_lt_v : pL.1 < vStar.1)
    (hRL : 0 < cross pL pR bL) (hv_bel : cross pL pR vStar ≤ 0) :
    0 < cross pL vStar bL := by
  simp only [cross_eq_det] at hRL hv_bel ⊢
  have hid : (pR.1 - pL.1) *
        ((vStar.1 - pL.1) * (bL.2 - pL.2) - (vStar.2 - pL.2) * (bL.1 - pL.1)) =
      (vStar.1 - pL.1) *
        ((pR.1 - pL.1) * (bL.2 - pL.2) - (pR.2 - pL.2) * (bL.1 - pL.1)) -
      (bL.1 - pL.1) *
        ((pR.1 - pL.1) * (vStar.2 - pL.2) - (pR.2 - pL.2) * (vStar.1 - pL.1)) := by
    ring
  nlinarith

/-- Pure geometric helper for Branch 5 (`!rightL && leftR`). -/
private lemma bridge_branch5_geom {pL pR aR uStar : ℤ × ℤ}
    (hpL_lt_pR : pL.1 < pR.1) (haR_lt_pR : aR.1 < pR.1) (hu_lt_pR : uStar.1 < pR.1)
    (hLR : 0 < cross pL pR aR) (hu_bel : cross pL pR uStar ≤ 0) :
    0 < cross uStar pR aR := by
  simp only [cross_eq_det] at hLR hu_bel ⊢
  have hid : (pR.1 - pL.1) *
        ((pR.1 - uStar.1) * (aR.2 - uStar.2) - (pR.2 - uStar.2) * (aR.1 - uStar.1)) =
      (pR.1 - uStar.1) *
        ((pR.1 - pL.1) * (aR.2 - pL.2) - (pR.2 - pL.2) * (aR.1 - pL.1)) -
      (pR.1 - aR.1) *
        ((pR.1 - pL.1) * (uStar.2 - pL.2) - (pR.2 - pL.2) * (uStar.1 - pL.1)) := by
    ring
  nlinarith

/-- Pure geometric helper for Branch 6 (`bridgeGoLeft = true`). -/
private lemma bridge_branch6_goLeft_geom {pL bL aR pR vStar : ℤ × ℤ} {xSep : ℤ}
    (hpL_lt_pR : pL.1 < pR.1) (hpL_lt_bL : pL.1 < bL.1) (haR_lt_pR : aR.1 < pR.1)
    (hv_gt_sep : xSep < vStar.1) (hRL : 0 < cross pL pR bL) (hLR : 0 < cross pL pR aR)
    (hgo : (pL.2 * (bL.1 - pL.1) + (bL.2 - pL.2) * (xSep - pL.1)) * (pR.1 - aR.1) ≥
      (aR.2 * (pR.1 - aR.1) + (pR.2 - aR.2) * (xSep - aR.1)) * (bL.1 - pL.1))
    (hv_below_eR : cross aR pR vStar ≤ 0) :
    0 < cross pL vStar bL := by
  simp only [cross_eq_det] at hRL hLR hv_below_eR ⊢
  have h1 : (bL.2 - pL.2) * (pR.1 - pL.1) > (pR.2 - pL.2) * (bL.1 - pL.1) := by nlinarith
  have h2 : (pR.2 - pL.2) * (pR.1 - aR.1) > (pR.2 - aR.2) * (pR.1 - pL.1) := by nlinarith
  have hslope : (bL.2 - pL.2) * (pR.1 - aR.1) > (pR.2 - aR.2) * (bL.1 - pL.1) := by nlinarith
  have hmul : (pR.1 - aR.1) *
        ((vStar.1 - pL.1) * (bL.2 - pL.2) - (vStar.2 - pL.2) * (bL.1 - pL.1)) =
      ((pL.2 * (bL.1 - pL.1) + (bL.2 - pL.2) * (xSep - pL.1)) * (pR.1 - aR.1) -
       (aR.2 * (pR.1 - aR.1) + (pR.2 - aR.2) * (xSep - aR.1)) * (bL.1 - pL.1)) +
      (vStar.1 - xSep) *
        ((bL.2 - pL.2) * (pR.1 - aR.1) - (pR.2 - aR.2) * (bL.1 - pL.1)) -
      (bL.1 - pL.1) *
        ((pR.1 - aR.1) * (vStar.2 - aR.2) - (pR.2 - aR.2) * (vStar.1 - aR.1)) := by
    ring
  nlinarith

/-- Pure geometric helper for Branch 6 (`bridgeGoLeft = false`). -/
private lemma bridge_branch6_goRight_geom {pL bL aR pR uStar : ℤ × ℤ} {xSep : ℤ}
    (hpL_lt_pR : pL.1 < pR.1) (hpL_lt_bL : pL.1 < bL.1) (haR_lt_pR : aR.1 < pR.1)
    (hu_le_sep : uStar.1 ≤ xSep) (hRL : 0 < cross pL pR bL) (hLR : 0 < cross pL pR aR)
    (hgo : (pL.2 * (bL.1 - pL.1) + (bL.2 - pL.2) * (xSep - pL.1)) * (pR.1 - aR.1) <
      (aR.2 * (pR.1 - aR.1) + (pR.2 - aR.2) * (xSep - aR.1)) * (bL.1 - pL.1))
    (hu_below_eL : cross pL bL uStar ≤ 0) :
    0 < cross uStar pR aR := by
  simp only [cross_eq_det] at hRL hLR hu_below_eL ⊢
  have h1 : (bL.2 - pL.2) * (pR.1 - pL.1) > (pR.2 - pL.2) * (bL.1 - pL.1) := by nlinarith
  have h2 : (pR.2 - pL.2) * (pR.1 - aR.1) > (pR.2 - aR.2) * (pR.1 - pL.1) := by nlinarith
  have hslope : (bL.2 - pL.2) * (pR.1 - aR.1) > (pR.2 - aR.2) * (bL.1 - pL.1) := by nlinarith
  have hmul : (bL.1 - pL.1) *
        ((pR.1 - uStar.1) * (aR.2 - uStar.2) - (pR.2 - uStar.2) * (aR.1 - uStar.1)) =
      ((aR.2 * (pR.1 - aR.1) + (pR.2 - aR.2) * (xSep - aR.1)) * (bL.1 - pL.1) -
       (pL.2 * (bL.1 - pL.1) + (bL.2 - pL.2) * (xSep - pL.1)) * (pR.1 - aR.1)) +
      (xSep - uStar.1) *
        ((bL.2 - pL.2) * (pR.1 - aR.1) - (pR.2 - aR.2) * (bL.1 - pL.1)) -
      (pR.1 - aR.1) *
        ((bL.1 - pL.1) * (uStar.2 - pL.2) - (bL.2 - pL.2) * (uStar.1 - pL.1)) := by
    ring
  nlinarith

/-- Core inductive invariant of Overmars–van Leeuwen `bridge`: if `(uStar, vStar)` is a strict
upper bridge lying inside `L` and `R`, then `bridge xSep defL defR L R = (uStar, vStar)`. -/
private lemma bridge_eq_of_mem (xSep : ℤ) (uStar vStar : ℤ × ℤ) :
    ∀ (L R : HullTree) (defL defR : ℤ × ℤ),
      L.Valid → R.Valid →
      uStar ∈ L.toList → vStar ∈ R.toList →
      (∀ p ∈ L.toList, p.1 ≤ xSep) → (∀ q ∈ R.toList, xSep < q.1) →
      (∀ p ∈ L.toList, cross uStar vStar p ≤ 0) →
      (∀ q ∈ R.toList, cross uStar vStar q ≤ 0) →
      (∀ p ∈ L.toList, p.1 < uStar.1 → cross uStar vStar p < 0) →
      (∀ q ∈ R.toList, vStar.1 < q.1 → cross uStar vStar q < 0) →
      bridge xSep defL defR L R = (uStar, vStar) := by
  intro L R
  induction hn : L.size + R.size using Nat.strong_induction_on generalizing L R with
  | ind n ih =>
    intro defL defR hL hR hu hv hsepL hsepR hLbel hRbel hLstr hRstr
    cases L with
    | nil => cases hu
    | node pL hLh lL rL lmL rmL =>
      cases R with
      | nil => cases hv
      | node pR hRh lR rR lmR rmR =>
        set L0 := HullTree.node pL hLh lL rL lmL rmL
        set R0 := HullTree.node pR hRh lR rR lmR rmR
        have hL0sz : L0.size = 1 + lL.size + rL.size := rfl
        have hR0sz : R0.size = 1 + lR.size + rR.size := rfl
        have hL0v : L0.Valid := hL
        have hR0v : R0.Valid := hR
        rcases hL with ⟨⟨hlLs, hrLs, _, _, _, _, _⟩, hLc⟩
        rcases hR with ⟨⟨hlRs, hrRs, _, _, _, _, _⟩, hRc⟩
        have hlLv : lL.Valid := ⟨hlLs, isUpperChain_left hLc⟩
        have hrLv : rL.Valid := ⟨hrLs, isUpperChain_right hLc⟩
        have hlRv : lR.Valid := ⟨hlRs, isUpperChain_left hRc⟩
        have hrRv : rR.Valid := ⟨hrRs, isUpperChain_right hRc⟩
        have hLpw := hLc.1
        have hRpw := hRc.1
        simp only [L0, R0, toList_node, List.pairwise_append, List.pairwise_cons, List.mem_append,
          List.mem_singleton] at hLpw hRpw
        have hlL_lt : ∀ a ∈ lL.toList, a.1 < pL.1 := fun a ha => hLpw.1.2.2 a ha pL rfl
        have hrL_gt : ∀ b ∈ rL.toList, pL.1 < b.1 := fun b hb => hLpw.2.2 pL (Or.inr rfl) b hb
        have hlR_lt : ∀ a ∈ lR.toList, a.1 < pR.1 := fun a ha => hRpw.1.2.2 a ha pR rfl
        have hrR_gt : ∀ b ∈ rR.toList, pR.1 < b.1 := fun b hb => hRpw.2.2 pR (Or.inr rfl) b hb
        have hpL_mem : pL ∈ L0.toList := by simp [L0, toList_node]
        have hpR_mem : pR ∈ R0.toList := by simp [R0, toList_node]
        have hlL_sub : ∀ a ∈ lL.toList, a ∈ L0.toList := fun a ha => by simp [L0, toList_node, ha]
        have hrL_sub : ∀ b ∈ rL.toList, b ∈ L0.toList := fun b hb => by simp [L0, toList_node, hb]
        have hlR_sub : ∀ a ∈ lR.toList, a ∈ R0.toList := fun a ha => by simp [R0, toList_node, ha]
        have hrR_sub : ∀ b ∈ rR.toList, b ∈ R0.toList := fun b hb => by simp [R0, toList_node, hb]
        have huv_x : uStar.1 < vStar.1 := lt_of_le_of_lt (hsepL uStar hu) (hsepR vStar hv)
        have hpLpR_x : pL.1 < pR.1 := lt_of_le_of_lt (hsepL pL hpL_mem) (hsepR pR hpR_mem)
        -- Helper: membership in subtrees from x-comparison!
        have hu_in_lL : uStar.1 < pL.1 → uStar ∈ lL.toList := by
          intro hlt
          simp only [L0, toList_node, List.mem_append, List.mem_singleton] at hu
          rcases hu with (h | rfl) | h
          · exact h
          · omega
          · have := hrL_gt uStar h; omega
        have hu_in_rL : pL.1 < uStar.1 → uStar ∈ rL.toList := by
          intro hgt
          simp only [L0, toList_node, List.mem_append, List.mem_singleton] at hu
          rcases hu with (h | rfl) | h
          · have := hlL_lt uStar h; omega
          · omega
          · exact h
        have hv_in_lR : vStar.1 < pR.1 → vStar ∈ lR.toList := by
          intro hlt
          simp only [R0, toList_node, List.mem_append, List.mem_singleton] at hv
          rcases hv with (h | rfl) | h
          · exact h
          · omega
          · have := hrR_gt vStar h; omega
        have hv_in_rR : pR.1 < vStar.1 → vStar ∈ rR.toList := by
          intro hgt
          simp only [R0, toList_node, List.mem_append, List.mem_singleton] at hv
          rcases hv with (h | rfl) | h
          · have := hlR_lt vStar h; omega
          · omega
          · exact h
        -- Helper: leftMost? / rightMost? points are members of their subtree!
        have mem_rmL : ∀ a, lL.rightMost? = some a → a ∈ lL.toList := fun a ha => by
          rw [hlLs.rightMost?_eq_getLast?] at ha; exact List.mem_of_getLast? ha
        have mem_lmL : ∀ b, rL.leftMost? = some b → b ∈ rL.toList := fun b hb => by
          rw [hrLs.leftMost?_eq_head?] at hb; exact List.mem_of_head? hb
        have mem_rmR : ∀ a, lR.rightMost? = some a → a ∈ lR.toList := fun a ha => by
          rw [hlRs.rightMost?_eq_getLast?] at ha; exact List.mem_of_getLast? ha
        have mem_lmR : ∀ b, rR.leftMost? = some b → b ∈ rR.toList := fun b hb => by
          rw [hrRs.leftMost?_eq_head?] at hb; exact List.mem_of_head? hb
        -- Claim A: if aL ∈ lL has 0 ≤ cross pL pR aL, then uStar.1 < pL.1!
        have hClaimA : ∀ aL, lL.rightMost? = some aL → 0 ≤ cross pL pR aL → uStar.1 < pL.1 := by
          intro aL haL hcr
          have haLm := mem_rmL aL haL
          have haL_lt : aL.1 < pL.1 := hlL_lt aL haLm
          by_contra hge
          exact bridge_claimA_geom haL_lt (by omega)
            (lt_of_le_of_lt (hsepL uStar hu) (hsepR pR hpR_mem))
            (lt_of_le_of_lt (hsepL uStar hu) (hsepR vStar hv))
            hcr (hLstr aL (hlL_sub aL haLm) (by omega)) (hRbel pR hpR_mem)
            (isUpperChain_cross_triple_le hLc (hlL_sub aL haLm) hpL_mem hu
              (le_of_lt haL_lt) (by omega))
        -- Claim B: if bR ∈ rR has 0 ≤ cross pL pR bR, then pR.1 < vStar.1!
        have hClaimB : ∀ bR, rR.leftMost? = some bR → 0 ≤ cross pL pR bR → pR.1 < vStar.1 := by
          intro bR hbR hcr
          have hbRm := mem_lmR bR hbR
          have hbR_gt : pR.1 < bR.1 := hrR_gt bR hbRm
          by_contra hle
          exact bridge_claimB_geom
            (lt_of_le_of_lt (hsepL pL hpL_mem) (hsepR vStar hv)) (by omega) hbR_gt
            (lt_of_le_of_lt (hsepL uStar hu) (hsepR vStar hv))
            hcr (hRstr bR (hrR_sub bR hbRm) (by omega)) (hLbel pL hpL_mem)
            (isUpperChain_cross_triple_le hRc hv hpR_mem (hrR_sub bR hbRm)
              (by omega) (le_of_lt hbR_gt))
        -- Shared helper: if bL ∈ rL has 0 < cross pL vStar bL, then pL.1 < uStar.1!
        have hPushRightL : ∀ bL, bL ∈ rL.toList → 0 < cross pL vStar bL → pL.1 < uStar.1 := by
          intro bL hbLm hpos
          have hpL_lt_bL : pL.1 < bL.1 := hrL_gt bL hbLm
          by_contra hle
          exact bridge_pushRightL_geom (by omega) hpL_lt_bL
            (lt_of_le_of_lt (hsepL bL (hrL_sub bL hbLm)) (hsepR vStar hv))
            hpos (hLbel bL (hrL_sub bL hbLm))
            (isUpperChain_cross_triple_le hLc hu hpL_mem (hrL_sub bL hbLm)
              (by omega) (le_of_lt hpL_lt_bL))
        -- Shared helper: if aR ∈ lR has 0 < cross uStar pR aR, then vStar.1 < pR.1!
        have hPushLeftR : ∀ aR, aR ∈ lR.toList → 0 < cross uStar pR aR → vStar.1 < pR.1 := by
          intro aR haRm hpos
          have haR_lt_pR : aR.1 < pR.1 := hlR_lt aR haRm
          by_contra hge
          exact bridge_pushLeftR_geom
            (lt_of_le_of_lt (hsepL uStar hu) (hsepR aR (hlR_sub aR haRm))) haR_lt_pR (by omega)
            hpos (hRbel aR (hlR_sub aR haRm))
            (isUpperChain_cross_triple_le hRc (hlR_sub aR haRm) hpR_mem hv
              (le_of_lt haR_lt_pR) (by omega))
        -- Unfold bridge and handle all 7 branches!
        conv_lhs => unfold bridge
        dsimp only
        set leftL : Bool := match lL.rightMost? with
          | some aL => decide (0 ≤ cross pL pR aL)
          | none => false
        set rightL : Bool := match rL.leftMost? with
          | some bL => decide (0 < cross pL pR bL)
          | none => false
        set leftR : Bool := match lR.rightMost? with
          | some aR => decide (0 < cross pL pR aR)
          | none => false
        set rightR : Bool := match rR.leftMost? with
          | some bR => decide (0 ≤ cross pL pR bR)
          | none => false
        have hleftL_true : leftL = true → uStar ∈ lL.toList := by
          intro h; cases hrm : lL.rightMost? with
          | none => simp [leftL, hrm] at h
          | some aL =>
            simp only [leftL, hrm, decide_eq_true_eq] at h
            exact hu_in_lL (hClaimA aL hrm h)
        have hrightR_true : rightR = true → vStar ∈ rR.toList := by
          intro h; cases hlm : rR.leftMost? with
          | none => simp [rightR, hlm] at h
          | some bR =>
            simp only [rightR, hlm, decide_eq_true_eq] at h
            exact hv_in_rR (hClaimB bR hlm h)
        have hleftL_false : leftL = false → ∀ aL, lL.rightMost? = some aL → cross pL pR aL < 0 := by
          intro h aL haL; simp only [leftL, haL, decide_eq_false_iff_not] at h; omega
        have hrightL_false :
            rightL = false → ∀ bL, rL.leftMost? = some bL → cross pL pR bL ≤ 0 := by
          intro h bL hbL; simp only [rightL, hbL, decide_eq_false_iff_not] at h; omega
        have hleftR_false :
            leftR = false → ∀ aR, lR.rightMost? = some aR → cross pL pR aR ≤ 0 := by
          intro h aR haR; simp only [leftR, haR, decide_eq_false_iff_not] at h; omega
        have hrightR_false :
            rightR = false → ∀ bR, rR.leftMost? = some bR → cross pL pR bR < 0 := by
          intro h bR hbR; simp only [rightR, hbR, decide_eq_false_iff_not] at h; omega
        split_ifs with h1 h2 h3 h4 h5 h6
        · -- Branch 1: leftL && rightR
          rcases Bool.and_eq_true_iff.mp h1 with ⟨hL1, hR1⟩
          exact ih (lL.size + rR.size) (by omega) lL rR rfl pL pR hlLv hrRv
            (hleftL_true hL1) (hrightR_true hR1)
            (fun p hp => hsepL p (hlL_sub p hp)) (fun q hq => hsepR q (hrR_sub q hq))
            (fun p hp => hLbel p (hlL_sub p hp)) (fun q hq => hRbel q (hrR_sub q hq))
            (fun p hp => hLstr p (hlL_sub p hp)) (fun q hq => hRstr q (hrR_sub q hq))
        · -- Branch 2: leftL && !rightR
          rcases Bool.and_eq_true_iff.mp h2 with ⟨hL1, _⟩
          exact ih (lL.size + R0.size) (by omega) lL R0 rfl pL pR hlLv hR0v
            (hleftL_true hL1) hv
            (fun p hp => hsepL p (hlL_sub p hp)) hsepR
            (fun p hp => hLbel p (hlL_sub p hp)) hRbel
            (fun p hp => hLstr p (hlL_sub p hp)) hRstr
        · -- Branch 3: !leftL && rightR
          rcases Bool.and_eq_true_iff.mp h3 with ⟨_, hR1⟩
          exact ih (L0.size + rR.size) (by omega) L0 rR rfl pL pR hL0v hrRv
            hu (hrightR_true hR1)
            hsepL (fun q hq => hsepR q (hrR_sub q hq))
            hLbel (fun q hq => hRbel q (hrR_sub q hq))
            hLstr (fun q hq => hRstr q (hrR_sub q hq))
        · -- Branch 4: rightL && !leftR (and rightR = false!)
          rcases Bool.and_eq_true_iff.mp h4 with ⟨hRL, hLRf⟩
          have hRRf : rightR = false := by
            cases hll : leftL <;> cases hrr : rightR <;> simp [hll, hrr] at h1 h3 ⊢
          have hLRf' : leftR = false := by simpa using hLRf
          have hv_bel : cross pL pR vStar ≤ 0 :=
            (node_all_below_right hR0v
              (fun v hv' => lt_of_le_of_lt (hsepL pL hpL_mem) (hsepR v hv'))
              (hleftR_false hLRf') (hrightR_false hRRf) vStar hv).1
          cases hlm : rL.leftMost? with
          | none => simp [rightL, hlm] at hRL
          | some bL =>
            simp only [rightL, hlm, decide_eq_true_eq] at hRL
            have hbLm := mem_lmL bL hlm
            have hpos := bridge_branch4_geom hpLpR_x (hrL_gt bL hbLm)
              (lt_of_le_of_lt (hsepL pL hpL_mem) (hsepR vStar hv)) hRL hv_bel
            exact ih (rL.size + R0.size) (by omega) rL R0 rfl pL pR hrLv hR0v
              (hu_in_rL (hPushRightL bL hbLm hpos)) hv
              (fun p hp => hsepL p (hrL_sub p hp)) hsepR
              (fun p hp => hLbel p (hrL_sub p hp)) hRbel
              (fun p hp => hLstr p (hrL_sub p hp)) hRstr
        · -- Branch 5: !rightL && leftR (and leftL = false!)
          rcases Bool.and_eq_true_iff.mp h5 with ⟨hRLf, hLR⟩
          have hLLf : leftL = false := by
            cases hll : leftL <;> cases hrr : rightR <;> simp [hll, hrr] at h1 h2 ⊢
          have hRLf' : rightL = false := by simpa using hRLf
          have hu_bel : cross pL pR uStar ≤ 0 :=
            (node_all_below_left hL0v (fun u hu' => lt_of_le_of_lt (hsepL u hu') (hsepR pR hpR_mem))
              (hleftL_false hLLf) (hrightL_false hRLf') uStar hu).1
          cases hrm : lR.rightMost? with
          | none => simp [leftR, hrm] at hLR
          | some aR =>
            simp only [leftR, hrm, decide_eq_true_eq] at hLR
            have haRm := mem_rmR aR hrm
            have hpos := bridge_branch5_geom hpLpR_x (hlR_lt aR haRm)
              (lt_of_le_of_lt (hsepL uStar hu) (hsepR pR hpR_mem)) hLR hu_bel
            exact ih (L0.size + lR.size) (by omega) L0 lR rfl pL pR hL0v hlRv
              hu (hv_in_lR (hPushLeftR aR haRm hpos))
              hsepL (fun q hq => hsepR q (hlR_sub q hq))
              hLbel (fun q hq => hRbel q (hlR_sub q hq))
              hLstr (fun q hq => hRstr q (hlR_sub q hq))
        · -- Branch 6: rightL && leftR — Overmars–van Leeuwen separator test!
          rcases Bool.and_eq_true_iff.mp h6 with ⟨hRL, hLR⟩
          cases hlm : rL.leftMost? with
          | none => simp [rightL, hlm] at hRL
          | some bL =>
            cases hrm : lR.rightMost? with
            | none => simp [leftR, hrm] at hLR
            | some aR =>
              simp only [rightL, hlm, decide_eq_true_eq] at hRL
              simp only [leftR, hrm, decide_eq_true_eq] at hLR
              have hbLm := mem_lmL bL hlm
              have haRm := mem_rmR aR hrm
              dsimp only
              split_ifs with hgo
              · -- bridgeGoLeft = true: eL(xSep) ≥ eR(xSep) ⇒ eL(v*) > eR(v*) ≥ v*.2!
                simp only [bridgeGoLeft, decide_eq_true_eq] at hgo
                have hv_below_eR : cross aR pR vStar ≤ 0 := by
                  have hlpos : 0 < lR.toList.length := by
                    by_contra h0; rw [hlRs.rightMost?_eq_getLast?] at hrm
                    have : lR.toList = [] := List.eq_nil_of_length_eq_zero (by omega)
                    rw [this] at hrm; cases hrm
                  have h := isUpperChain_cross_adj_le hRc (k := lR.toList.length - 1)
                    (by simp [R0, toList_node]; omega) hv
                  have haR_get : R0.toList[lR.toList.length -
                    1]'(by simp [R0, toList_node]; omega) =
                      aR := by
                    simp only [R0, toList_node, List.append_assoc]
                    rw [List.getElem_append_left (by omega)]
                    rw [hlRs.rightMost?_eq_getLast?, List.getLast?_eq_getElem?,
                      List.getElem?_eq_getElem (by omega)] at hrm
                    exact Option.some.inj hrm
                  have hpR_get : R0.toList[lR.toList.length]'(by simp [R0, toList_node]) = pR := by
                    simp only [R0, toList_node, List.append_assoc]
                    rw [List.getElem_append_right le_rfl]; simp
                  have hadd : lR.toList.length - 1 + 1 = lR.toList.length := by omega
                  simp only [haR_get, hadd, hpR_get] at h
                  exact h
                have hpos := bridge_branch6_goLeft_geom hpLpR_x (hrL_gt bL hbLm) (hlR_lt aR haRm)
                  (hsepR vStar hv) hRL hLR hgo hv_below_eR
                exact ih (rL.size + R0.size) (by omega) rL R0 rfl pL pR
                  hrLv hR0v (hu_in_rL (hPushRightL bL hbLm hpos)) hv
                  (fun p hp => hsepL p (hrL_sub p hp)) hsepR
                  (fun p hp => hLbel p (hrL_sub p hp)) hRbel
                  (fun p hp => hLstr p (hrL_sub p hp)) hRstr
              · -- bridgeGoLeft = false: eL(xSep) < eR(xSep) ⇒ eR(u*) > eL(u*) ≥ u*.2!
                simp only [bridgeGoLeft, decide_eq_true_eq, not_le] at hgo
                have hu_below_eL : cross pL bL uStar ≤ 0 := by
                  have hrpos : 0 < rL.toList.length := by
                    by_contra h0; rw [hrLs.leftMost?_eq_head?] at hlm
                    have : rL.toList = [] := List.eq_nil_of_length_eq_zero (by omega)
                    rw [this] at hlm; cases hlm
                  have h := isUpperChain_cross_adj_le hLc (k := lL.toList.length)
                    (by simp [L0, toList_node]; omega) hu
                  have hpL_get : L0.toList[lL.toList.length]'(by simp [L0, toList_node]) = pL := by
                    simp only [L0, toList_node, List.append_assoc]
                    rw [List.getElem_append_right le_rfl]; simp
                  have hbL_get : L0.toList[lL.toList.length +
                    1]'(by simp [L0, toList_node]; omega) =
                      bL := by
                    simp only [L0, toList_node, List.append_assoc]
                    rw [List.getElem_append_right (by omega)]
                    simp only [show lL.toList.length + 1 - lL.toList.length = 1 by omega]
                    rw [hrLs.leftMost?_eq_head?, List.head?_eq_getElem?,
                      List.getElem?_eq_getElem hrpos] at hlm
                    exact Option.some.inj hlm
                  simp only [hpL_get, hbL_get] at h
                  exact h
                have hpos := bridge_branch6_goRight_geom hpLpR_x (hrL_gt bL hbLm) (hlR_lt aR haRm)
                  (hsepL uStar hu) hRL hLR hgo hu_below_eL
                exact ih (L0.size + lR.size) (by omega) L0 lR rfl pL pR
                  hL0v hlRv hu (hv_in_lR (hPushLeftR aR haRm hpos))
                  hsepL (fun q hq => hsepR q (hlR_sub q hq))
                  hLbel (fun q hq => hRbel q (hlR_sub q hq))
                  hLstr (fun q hq => hRstr q (hlR_sub q hq))
        · -- Branch 7: all four flags false ⇒ (pL, pR) = (uStar, vStar)!
          have hLLf : leftL = false := by
            cases hll : leftL <;> cases hrr : rightR <;> simp [hll, hrr] at h1 h2 ⊢
          have hRRf : rightR = false := by
            cases hll : leftL <;> cases hrr : rightR <;> simp [hll, hrr] at h1 h3 ⊢
          have hRLf : rightL = false := by
            cases hrl : rightL <;> cases hlr : leftR <;> simp [hrl, hlr] at h4 h6 ⊢
          have hLRf : leftR = false := by
            cases hrl : rightL <;> cases hlr : leftR <;> simp [hrl, hlr] at h5 h6 ⊢
          have hu_prop := node_all_below_left hL0v
            (fun u hu' => lt_of_le_of_lt (hsepL u hu') (hsepR pR hpR_mem))
            (hleftL_false hLLf) (hrightL_false hRLf) uStar hu
          have hv_prop := node_all_below_right hR0v
            (fun v hv' => lt_of_le_of_lt (hsepL pL hpL_mem) (hsepR v hv'))
            (hleftR_false hLRf) (hrightR_false hRRf) vStar hv
          have ⟨hu_eq_x, hv_eq_x⟩ := bridge_branch7_unique_x
            (lt_of_le_of_lt (hsepL pL hpL_mem) (hsepR pR hpR_mem))
            (lt_of_le_of_lt (hsepL uStar hu) (hsepR vStar hv))
            (lt_of_le_of_lt (hsepL pL hpL_mem) (hsepR vStar hv))
            (lt_of_le_of_lt (hsepL uStar hu) (hsepR pR hpR_mem))
            hu_prop.1 hu_prop.2 hv_prop.1 hv_prop.2
            (hLbel pL hpL_mem) (hLstr pL hpL_mem) (hRbel pR hpR_mem) (hRstr pR hpR_mem)
          -- Unique x-coordinate in strictly x-increasing lists forces uStar = pL and vStar = pR!
          have hu_eq : pL = uStar := by
            obtain ⟨i1, hi1, he1⟩ := List.getElem_of_mem hpL_mem
            obtain ⟨i2, hi2, he2⟩ := List.getElem_of_mem hu
            have hi_eq : i1 = i2 := by
              rcases lt_trichotomy i1 i2 with h | h | h
              · have := List.pairwise_iff_getElem.mp hLc.1 i1 i2 hi1 hi2 h
                rw [he1, he2] at this; omega
              · exact h
              · have := List.pairwise_iff_getElem.mp hLc.1 i2 i1 hi2 hi1 h
                rw [he1, he2] at this; omega
            subst hi_eq; rw [← he1, ← he2]
          have hv_eq : pR = vStar := by
            obtain ⟨i1, hi1, he1⟩ := List.getElem_of_mem hpR_mem
            obtain ⟨i2, hi2, he2⟩ := List.getElem_of_mem hv
            have hi_eq : i1 = i2 := by
              rcases lt_trichotomy i1 i2 with h | h | h
              · have := List.pairwise_iff_getElem.mp hRc.1 i1 i2 hi1 hi2 h
                rw [he1, he2] at this; omega
              · exact h
              · have := List.pairwise_iff_getElem.mp hRc.1 i2 i1 hi2 hi1 h
                rw [he1, he2] at this; omega
            subst hi_eq; rw [← he1, ← he2]
          exact Prod.ext hu_eq hv_eq

/-- **Exactness of Overmars–van Leeuwen `bridge`**: for any two non-empty `Valid` `HullTree`s
`L` and `R` separated by `xSep`, `bridge xSep defL defR L R` returns the exact strict upper bridge
endpoints `(L.toList[i], R.toList[j])` satisfying all four hypotheses of `bridge_merge_correct`. -/
theorem bridge_spec (xSep : ℤ) (defL defR : ℤ × ℤ) {L R : HullTree}
    (hL : L.Valid) (hR : R.Valid) (hLne : L.toList ≠ []) (hRne : R.toList ≠ [])
    (hsepL : ∀ p ∈ L.toList, p.1 ≤ xSep) (hsepR : ∀ q ∈ R.toList, xSep < q.1) :
    ∃ (i j : ℕ) (hi : i < L.toList.length) (hj : j < R.toList.length),
      bridge xSep defL defR L R = (L.toList[i], R.toList[j]) ∧
      (∀ p ∈ L.toList, cross L.toList[i] R.toList[j] p ≤ 0) ∧
      (∀ q ∈ R.toList, cross L.toList[i] R.toList[j] q ≤ 0) ∧
      (∀ (h0 : 0 < i), cross L.toList[i - 1] L.toList[i] R.toList[j] < 0) ∧
      (∀ (h1 : j + 1 < R.toList.length), cross L.toList[i] R.toList[j] R.toList[j + 1] < 0) := by
  have hsep : ∀ p ∈ L.toList, ∀ q ∈ R.toList, p.1 < q.1 := fun p hp q hq =>
    lt_of_le_of_lt (hsepL p hp) (hsepR q hq)
  obtain ⟨i, j, hi, hj, hLb, hRb, hLt, hRt⟩ := exists_strict_bridge hL.2 hR.2 hLne hRne hsep
  have hLx : ∀ {a b : ℕ} (hab : a < b) (hb : b < L.toList.length), L.toList[a].1 < L.toList[b].1 :=
    fun hab hb => List.pairwise_iff_getElem.mp hL.2.1 _ _ (lt_trans hab hb) hb hab
  have hRx : ∀ {a b : ℕ} (hab : a < b) (hb : b < R.toList.length), R.toList[a].1 < R.toList[b].1 :=
    fun hab hb => List.pairwise_iff_getElem.mp hR.2.1 _ _ (lt_trans hab hb) hb hab
  have hLstr : ∀ p ∈ L.toList, p.1 < L.toList[i].1 → cross L.toList[i] R.toList[j] p < 0 := by
    intro p hp hplt
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    have hki : k < i := by
      by_contra hge
      by_cases heq : k = i
      · subst heq; omega
      · have := hLx (by omega : i < k) hk; omega
    have hi0 : 0 < i := by omega
    have hLk_below : cross L.toList[i - 1] L.toList[i] L.toList[k] ≤ 0 := by
      by_cases heq : k = i - 1
      · subst heq; simp only [cross_eq_det]; ring_nf; omega
      · have := hL.2.cross_lt (by omega : k < i - 1) (by omega : i - 1 < i) hi
        rw [cross_cycle] at this; exact le_of_lt this
    have hx_a : L.toList[i - 1].1 < L.toList[i].1 := hLx (by omega) hi
    have hx_c : L.toList[i].1 < R.toList[j].1 :=
      hsep _ (List.getElem_mem hi) _ (List.getElem_mem hj)
    have hturn := hLt hi0
    simp only [cross_eq_det] at hLk_below hturn ⊢
    have hid : (L.toList[i].1 - L.toList[i - 1].1) *
          ((R.toList[j].1 - L.toList[i].1) * (L.toList[k].2 - L.toList[i].2) -
           (R.toList[j].2 - L.toList[i].2) * (L.toList[k].1 - L.toList[i].1)) =
        (R.toList[j].1 - L.toList[i].1) *
          ((L.toList[i].1 - L.toList[i - 1].1) * (L.toList[k].2 - L.toList[i - 1].2) -
           (L.toList[i].2 - L.toList[i - 1].2) * (L.toList[k].1 - L.toList[i - 1].1)) +
        (L.toList[i].1 - L.toList[k].1) *
          ((L.toList[i].1 - L.toList[i - 1].1) * (R.toList[j].2 - L.toList[i - 1].2) -
           (L.toList[i].2 - L.toList[i - 1].2) * (R.toList[j].1 - L.toList[i - 1].1)) := by ring
    nlinarith
  have hRstr : ∀ q ∈ R.toList, R.toList[j].1 < q.1 → cross L.toList[i] R.toList[j] q < 0 := by
    intro q hq hqgt
    obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hq
    have hjl : j < l := by
      by_contra hle
      by_cases heq : l = j
      · subst heq; omega
      · have := hRx (by omega : l < j) hj; omega
    have hj1 : j + 1 < R.toList.length := by omega
    have hRl_below : cross R.toList[j] R.toList[j + 1] R.toList[l] ≤ 0 := by
      by_cases heq : l = j + 1
      · subst heq; simp only [cross_eq_det]; ring_nf; omega
      · exact le_of_lt (hR.2.cross_lt (by omega : j < j + 1) (by omega : j + 1 < l) hl)
    have hx_a : L.toList[i].1 < R.toList[j].1 :=
      hsep _ (List.getElem_mem hi) _ (List.getElem_mem hj)
    have hx_c : R.toList[j].1 < R.toList[j + 1].1 := hRx (by omega) hj1
    have hturn := hRt hj1
    simp only [cross_eq_det] at hRl_below hturn ⊢
    have hid : (R.toList[j + 1].1 - R.toList[j].1) *
          ((R.toList[j].1 - L.toList[i].1) * (R.toList[l].2 - L.toList[i].2) -
           (R.toList[j].2 - L.toList[i].2) * (R.toList[l].1 - L.toList[i].1)) =
        (R.toList[j].1 - L.toList[i].1) *
          ((R.toList[j + 1].1 - R.toList[j].1) * (R.toList[l].2 - R.toList[j].2) -
           (R.toList[j + 1].2 - R.toList[j].2) * (R.toList[l].1 - R.toList[j].1)) +
        (R.toList[l].1 - R.toList[j].1) *
          ((R.toList[j].1 - L.toList[i].1) * (R.toList[j + 1].2 - L.toList[i].2) -
           (R.toList[j].2 - L.toList[i].2) * (R.toList[j + 1].1 - L.toList[i].1)) := by ring
    nlinarith
  have heq := bridge_eq_of_mem xSep L.toList[i] R.toList[j] L R defL defR hL hR
    (List.getElem_mem hi) (List.getElem_mem hj) hsepL hsepR hLb hRb hLstr hRstr
  exact ⟨i, j, hi, hj, heq, hLb, hRb, hLt, hRt⟩

/-- Merge two horizontally separated `HullTree`s into a single persistent AVL `HullTree` in
$O(\log n)$ worst-case node visits via Overmars–van Leeuwen `bridge`, `splitLe`, `splitGe`,
and `join`. -/
@[expose] def merge (L R : HullTree) : HullTree :=
  match L.rightMost?, R.leftMost? with
  | none, _ => R
  | _, none => L
  | some rmL, some lmR =>
      let (u, v) := bridge rmL.1 rmL lmR L R
      let L' := splitLe u.1 L
      join L' v (splitGe (v.1 + 1) R)

/-- Worst-case node-visit count of `merge L R`. -/
@[expose] def mergeVisits (L R : HullTree) : ℕ :=
  match L.rightMost?, R.leftMost? with
  | none, _ => 1
  | _, none => 1
  | some rmL, some lmR =>
      let (u, v) := bridge rmL.1 rmL lmR L R
      bridgeSteps rmL.1 L R + splitLeVisits u.1 L + splitGeVisits (v.1 + 1) R +
        joinVisits (splitLe u.1 L) (splitGe (v.1 + 1) R)

/-- Worst-case $O(\log n)$ node-visit bound for `merge`:
`mergeVisits L R ≤ 7 * (L.height + R.height) + 3`. -/
theorem mergeVisits_le {L R : HullTree} (hL : L.ShapeValid) (hR : R.ShapeValid) :
    mergeVisits L R ≤ 7 * (L.height + R.height) + 3 := by
  unfold mergeVisits
  cases hrmL : L.rightMost? with
  | none => dsimp only; omega
  | some rmL =>
    cases hlmR : R.leftMost? with
    | none => dsimp only; omega
    | some lmR =>
      dsimp only
      set uv := bridge rmL.1 rmL lmR L R
      have hb := bridgeSteps_le_height rmL.1 hL hR
      have hsL := splitLeVisits_le uv.1.1 hL
      have hsR := splitGeVisits_le (uv.2.1 + 1) hR
      obtain ⟨hLv, hLh⟩ := shapeValid_and_height_splitLe uv.1.1 hL
      obtain ⟨hRv, hRh⟩ := shapeValid_and_height_splitGe (uv.2.1 + 1) hR
      have hj := joinVisits_le hLv hRv
      omega

/-- Exact specification of `HullTree.merge`: for any two `Valid` horizontally separated `HullTree`s
`L` and `R`, `merge L R` is `Valid`, preserves every point below `L` and every point below `R`,
and only contains vertices from `L.toList` or `R.toList`. -/
theorem merge_spec {L R : HullTree} (hL : L.Valid) (hR : R.Valid)
    (hsep : ∀ p ∈ L.toList, ∀ q ∈ R.toList, p.1 < q.1) :
    (merge L R).Valid ∧
    (∀ r, IsBelowUpperChain r L.toList → IsBelowUpperChain r (merge L R).toList) ∧
    (∀ r, IsBelowUpperChain r R.toList → IsBelowUpperChain r (merge L R).toList) ∧
    (∀ p ∈ (merge L R).toList, p ∈ L.toList ∨ p ∈ R.toList) := by
  unfold merge
  have hrm_eq := hL.1.rightMost?_eq_getLast?
  have hlm_eq := hR.1.leftMost?_eq_head?
  cases hrmL : L.rightMost? with
  | none =>
    have hLnil : L.toList = [] := by
      rw [hrm_eq] at hrmL; exact List.getLast?_eq_none_iff.mp hrmL
    exact ⟨hR, fun r hr => by rw [hLnil] at hr; exact hr.elim, fun _ h => h,
      fun _ h => Or.inr h⟩
  | some rmL =>
    cases hlmR : R.leftMost? with
    | none =>
      have hRnil : R.toList = [] := by
        rw [hlm_eq] at hlmR; exact List.head?_eq_none_iff.mp hlmR
      exact ⟨hL, fun _ h => h, fun r hr => by rw [hRnil] at hr; exact hr.elim,
        fun _ h => Or.inl h⟩
    | some lmR =>
      dsimp only
      have hLne : L.toList ≠ [] := by
        intro hemp; rw [hemp] at hrm_eq; simp [hrmL] at hrm_eq
      have hRne : R.toList ≠ [] := by
        intro hemp; rw [hemp] at hlm_eq; simp [hlmR] at hlm_eq
      have hrmL_mem : rmL ∈ L.toList := by
        rw [hrm_eq] at hrmL; exact List.mem_of_getLast? hrmL
      have hsepL : ∀ p ∈ L.toList, p.1 ≤ rmL.1 := by
        intro p hp
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
        have hlast : rmL = L.toList[L.toList.length - 1]'(by
            have := List.length_pos_of_ne_nil hLne; omega) := by
          rw [hrm_eq, List.getLast?_eq_getElem?,
            List.getElem?_eq_getElem (by have := List.length_pos_of_ne_nil hLne; omega)] at hrmL
          exact (Option.some.inj hrmL).symm
        rw [hlast]
        by_cases heq : k = L.toList.length - 1
        · subst heq; exact le_rfl
        · exact le_of_lt (List.pairwise_iff_getElem.mp hL.2.1 k (L.toList.length - 1) hk
            (by omega) (by omega))
      have hsepR : ∀ q ∈ R.toList, rmL.1 < q.1 := fun q hq => hsep rmL hrmL_mem q hq
      obtain ⟨i, j, hi, hj, hbr, hLb, hRb, hLt, hRt⟩ :=
        bridge_spec rmL.1 rmL lmR hL hR hLne hRne hsepL hsepR
      rw [hbr]
      dsimp only
      -- Show merged tree toList equals L.take (i + 1) ++ R.drop j!
      have hfilter_take : L.toList.filter (fun p => decide (p.1 ≤ L.toList[i].1)) =
          L.toList.take (i + 1) := by
        have hsplit := (List.take_append_drop (i + 1) L.toList).symm
        conv_lhs => arg 2; rw [hsplit]
        rw [List.filter_append]
        have h1 : (L.toList.take (i + 1)).filter (fun p => decide (p.1 ≤ L.toList[i].1)) =
            L.toList.take (i + 1) := by
          refine List.filter_eq_self.mpr (fun p hp => decide_eq_true ?_)
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
          rw [List.length_take] at hk
          rw [List.getElem_take]
          by_cases heq : k = i
          · subst heq; exact le_rfl
          · exact le_of_lt (List.pairwise_iff_getElem.mp hL.2.1 k i (by omega) hi (by omega))
        have h2 : (L.toList.drop (i + 1)).filter (fun p => decide (p.1 ≤ L.toList[i].1)) = [] := by
          refine List.filter_eq_nil_iff.mpr (fun p hp => ?_)
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
          rw [List.length_drop] at hk
          rw [List.getElem_drop]
          simp only [decide_eq_true_eq, not_le]
          exact List.pairwise_iff_getElem.mp hL.2.1 i (i + 1 + k) hi (by omega) (by omega)
        rw [h1, h2, List.append_nil]
      have hfilter_drop : R.toList.filter (fun q => decide (R.toList[j].1 + 1 ≤ q.1)) =
          R.toList.drop (j + 1) := by
        have hsplit := (List.take_append_drop (j + 1) R.toList).symm
        conv_lhs => arg 2; rw [hsplit]
        rw [List.filter_append]
        have h1 :
            (R.toList.take (j + 1)).filter (fun q => decide (R.toList[j].1 + 1 ≤ q.1)) = [] := by
          refine List.filter_eq_nil_iff.mpr (fun q hq => ?_)
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
          rw [List.length_take] at hk
          rw [List.getElem_take]
          simp only [decide_eq_true_eq, not_le]
          by_cases heq : k = j
          · subst heq; omega
          · have := List.pairwise_iff_getElem.mp hR.2.1 k j (by omega) hj (by omega); omega
        have h2 : (R.toList.drop (j + 1)).filter (fun q => decide (R.toList[j].1 + 1 ≤ q.1)) =
            R.toList.drop (j + 1) := by
          refine List.filter_eq_self.mpr (fun q hq => decide_eq_true ?_)
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
          rw [List.length_drop] at hk
          rw [List.getElem_drop]
          have := List.pairwise_iff_getElem.mp hR.2.1 j (j + 1 + k) hj (by omega) (by omega)
          omega
        rw [h1, h2, List.nil_append]
      have hlist_eq : (join (splitLe L.toList[i].1 L) R.toList[j]
            (splitGe (R.toList[j].1 + 1) R)).toList =
          L.toList.take (i + 1) ++ R.toList.drop j := by
        rw [toList_join, toList_splitLe _ hL.2.1, toList_splitGe _ hR.2.1,
          hfilter_take, hfilter_drop, List.append_assoc, List.singleton_append,
          List.cons_getElem_drop_succ]
      have hshape : (join (splitLe L.toList[i].1 L) R.toList[j]
          (splitGe (R.toList[j].1 + 1) R)).ShapeValid :=
        (shapeValid_and_height_join _ (shapeValid_and_height_splitLe _ hL.1).1
          (shapeValid_and_height_splitGe _ hR.1).1).1
      obtain ⟨hMc, hMbL, hMbR, hMmem⟩ :=
        bridge_merge_correct hL.2 hR.2 hsep hi hj hLb hRb hLt hRt
      rw [← hlist_eq] at hMc hMbL hMbR hMmem
      exact ⟨⟨hshape, hMc⟩, hMbL, hMbR, hMmem⟩

lemma bridge_nil_left (xSep : ℤ) (defL defR : ℤ × ℤ) (R : HullTree) :
    bridge xSep defL defR .nil R = (defL, defR) := by rw [bridge]

lemma bridge_nil_right (xSep : ℤ) (defL defR : ℤ × ℤ) (L : HullTree) :
    bridge xSep defL defR L .nil = (defL, defR) := by
  cases L with
  | nil => rw [bridge]
  | node => rw [bridge]; intro h; cases h

lemma bridgeSteps_nil_left (xSep : ℤ) (R : HullTree) :
    bridgeSteps xSep .nil R = 0 := by rw [bridgeSteps]

lemma bridgeSteps_nil_right (xSep : ℤ) (L : HullTree) :
    bridgeSteps xSep L .nil = 0 := by
  cases L with
  | nil => rw [bridgeSteps]
  | node => rw [bridgeSteps]; intro h; cases h

lemma bridge_node_node (xSep : ℤ) (defL defR pL pR lmL rmL lmR rmR : ℤ × ℤ)
    (hL hR : ℕ) (lL rL lR rR : HullTree) :
    let L0 := HullTree.node pL hL lL rL lmL rmL
    let R0 := HullTree.node pR hR lR rR lmR rmR
    let leftL : Bool := match lL.rightMost? with
      | some aL => decide (0 ≤ cross pL pR aL) | none => false
    let rightL : Bool := match rL.leftMost? with
      | some bL => decide (0 < cross pL pR bL) | none => false
    let leftR : Bool := match lR.rightMost? with
      | some aR => decide (0 < cross pL pR aR) | none => false
    let rightR : Bool := match rR.leftMost? with
      | some bR => decide (0 ≤ cross pL pR bR) | none => false
    bridge xSep defL defR L0 R0 =
      if leftL && rightR then bridge xSep pL pR lL rR
      else if leftL && !rightR then bridge xSep pL pR lL R0
      else if !leftL && rightR then bridge xSep pL pR L0 rR
      else if rightL && !leftR then bridge xSep pL pR rL R0
      else if !rightL && leftR then bridge xSep pL pR L0 lR
      else if rightL && leftR then
        match rL.leftMost?, lR.rightMost? with
        | some bL, some aR =>
          if bridgeGoLeft pL bL aR pR xSep then bridge xSep pL pR rL R0
          else bridge xSep pL pR L0 lR
        | _, _ => (pL, pR)
      else (pL, pR) := by
  dsimp only
  conv_lhs => rw [bridge]

lemma bridgeSteps_node_node (xSep : ℤ) (pL pR lmL rmL lmR rmR : ℤ × ℤ)
    (hL hR : ℕ) (lL rL lR rR : HullTree) :
    let L0 := HullTree.node pL hL lL rL lmL rmL
    let R0 := HullTree.node pR hR lR rR lmR rmR
    let leftL : Bool := match lL.rightMost? with
      | some aL => decide (0 ≤ cross pL pR aL) | none => false
    let rightL : Bool := match rL.leftMost? with
      | some bL => decide (0 < cross pL pR bL) | none => false
    let leftR : Bool := match lR.rightMost? with
      | some aR => decide (0 < cross pL pR aR) | none => false
    let rightR : Bool := match rR.leftMost? with
      | some bR => decide (0 ≤ cross pL pR bR) | none => false
    bridgeSteps xSep L0 R0 =
      if leftL && rightR then 1 + bridgeSteps xSep lL rR
      else if leftL && !rightR then 1 + bridgeSteps xSep lL R0
      else if !leftL && rightR then 1 + bridgeSteps xSep L0 rR
      else if rightL && !leftR then 1 + bridgeSteps xSep rL R0
      else if !rightL && leftR then 1 + bridgeSteps xSep L0 lR
      else if rightL && leftR then
        match rL.leftMost?, lR.rightMost? with
        | some bL, some aR =>
          if bridgeGoLeft pL bL aR pR xSep then 1 + bridgeSteps xSep rL R0
          else 1 + bridgeSteps xSep L0 lR
        | _, _ => 1
      else 1 := by
  dsimp only
  conv_lhs => rw [bridgeSteps]

lemma bridge_node_node_elim (xSep : ℤ) (defL defR pL pR lmL rmL lmR rmR : ℤ × ℤ)
    (hL hR : ℕ) (lL rL lR rR : HullTree) :
    let L0 := HullTree.node pL hL lL rL lmL rmL
    let R0 := HullTree.node pR hR lR rR lmR rmR
    let b3 : Bool := lL.rightMost?.elim false (fun aL => decide (0 ≤ cross pL pR aL))
    let b4 : Bool := rL.leftMost?.elim false (fun bL => decide (0 < cross pL pR bL))
    let b5 : Bool := lR.rightMost?.elim false (fun aR => decide (0 < cross pL pR aR))
    let b6 : Bool := rR.leftMost?.elim false (fun bR => decide (0 ≤ cross pL pR bR))
    bridge xSep defL defR L0 R0 =
      if b3 && b6 then bridge xSep pL pR lL rR
      else if b3 && !b6 then bridge xSep pL pR lL R0
      else if !b3 && b6 then bridge xSep pL pR L0 rR
      else if b4 && !b5 then bridge xSep pL pR rL R0
      else if !b4 && b5 then bridge xSep pL pR L0 lR
      else if b4 && b5 then
        match rL.leftMost?, lR.rightMost? with
        | some bL, some aR =>
          if bridgeGoLeft pL bL aR pR xSep then bridge xSep pL pR rL R0
          else bridge xSep pL pR L0 lR
        | _, _ => (pL, pR)
      else (pL, pR) := by
  dsimp only; rw [bridge.eq_3]; cases lL <;> cases rL <;> cases lR <;> cases rR <;> rfl

lemma bridgeSteps_node_node_elim (xSep : ℤ) (pL pR lmL rmL lmR rmR : ℤ × ℤ)
    (hL hR : ℕ) (lL rL lR rR : HullTree) :
    let L0 := HullTree.node pL hL lL rL lmL rmL
    let R0 := HullTree.node pR hR lR rR lmR rmR
    let b3 : Bool := lL.rightMost?.elim false (fun aL => decide (0 ≤ cross pL pR aL))
    let b4 : Bool := rL.leftMost?.elim false (fun bL => decide (0 < cross pL pR bL))
    let b5 : Bool := lR.rightMost?.elim false (fun aR => decide (0 < cross pL pR aR))
    let b6 : Bool := rR.leftMost?.elim false (fun bR => decide (0 ≤ cross pL pR bR))
    bridgeSteps xSep L0 R0 =
      if b3 && b6 then 1 + bridgeSteps xSep lL rR
      else if b3 && !b6 then 1 + bridgeSteps xSep lL R0
      else if !b3 && b6 then 1 + bridgeSteps xSep L0 rR
      else if b4 && !b5 then 1 + bridgeSteps xSep rL R0
      else if !b4 && b5 then 1 + bridgeSteps xSep L0 lR
      else if b4 && b5 then
        match rL.leftMost?, lR.rightMost? with
        | some bL, some aR =>
          if bridgeGoLeft pL bL aR pR xSep then 1 + bridgeSteps xSep rL R0
          else 1 + bridgeSteps xSep L0 lR
        | _, _ => 1
      else 1 := by
  dsimp only; rw [bridgeSteps.eq_3]; cases lL <;> cases rL <;> cases lR <;> cases rR <;> rfl

lemma merge_eq_match (L R : HullTree) :
    merge L R =
      match L.rightMost?, R.leftMost? with
      | none, _ => R
      | _, none => L
      | some rmL, some lmR =>
          let (u, v) := bridge rmL.1 rmL lmR L R
          join (splitLe u.1 L) v (splitGe (v.1 + 1) R) := rfl

end HullTree

end

end Papers.arxiv_2510_16454
