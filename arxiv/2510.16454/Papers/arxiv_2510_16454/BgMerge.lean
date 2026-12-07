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

public import Papers.arxiv_2510_16454.HullBridge

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Incremental Background Upper-Hull Merge (`BgMerge`)

This module implements a persistent real-time monotonic upper-hull stack (`HullStack`),
parameterized by growth direction `isLeft : Bool` (`true` for strictly decreasing $x$-pushes,
`false` for strictly increasing $x$-pushes), supporting:

* `HullStack.push` in $O(1)$ worst-case atomic steps ($\le 81$ steps),
* `HullStack.pop` in $O(1)$ worst-case atomic steps ($1$ step, restoring the persistent snapshot),
* `HullStack.tangent` in $O(\log n)$ worst-case atomic steps
  ($\le 4 \lfloor \log_2(n+1) \rfloor + 5$).

This stack is the core building block for our de-amortized two-stack real-time convex-hull deque
in `DequeHull.lean` (Theorem `thm:brewer` of Kucherov–Nekrich / Brewer–Brodal–Wang SoCG 2024).

## Main definitions

* `Papers.«arxiv-2510.16454».ltDir`: direction-parameterized strict $x$-order.
* `Papers.«arxiv-2510.16454».BgMerge`, `BgMerge.step`, `BgMerge.stepN`: explicit $O(1)$-per-step
  incremental state machine performing Graham scan, bottom-up $O(k)$ AVL construction,
  Overmars–van Leeuwen bridge search, and continuation-stack AVL split/join.
* `Papers.«arxiv-2510.16454».HullStack`: persistent real-time upper-hull stack with `empty`,
  `push`, `pop`, `top?`, `tangent`, and `toList`.

## Main results

* `Papers.«arxiv-2510.16454».BgMerge.stepN_init_eq`: `BgMerge` completes in at most
  `80 * cap` atomic steps and produces a `HullTree` matching `HullTree.merge`.
* `Papers.«arxiv-2510.16454».HullStack.push_spec`, `pop_spec`, `tangent_spec`: exact semantic
  correctness and worst-case $O(1)$ / $O(\log n)$ step bounds.

## References

* G. Kucherov and Y. Nekrich, *Online computation of normalized substring complexity*,
  arXiv:2510.16454, Section 5.3, Theorem `thm:brewer`.
* H. Brewer, G. S. Brodal, and H. Wang, *Dynamic Convex Hulls for Constant-Time Insertion and
  Deletion at Extremities*, SoCG 2024.
-/

public section

namespace Papers.arxiv_2510_16454

/-- Direction-parameterized strict $x$-order: for a left-growing stack (`isLeft = true`),
newly pushed points have strictly smaller $x$-coordinates (`p.1 < q.1`); for a right-growing
stack (`isLeft = false`), newly pushed points have strictly larger $x$-coordinates (`q.1 < p.1`). -/
@[expose] def ltDir (isLeft : Bool) (p q : ℤ × ℤ) : Prop :=
  if isLeft then p.1 < q.1 else q.1 < p.1

lemma ltDir_false (p q : ℤ × ℤ) : ltDir false p q ↔ q.1 < p.1 := Iff.rfl

lemma ltDir_true (p q : ℤ × ℤ) : ltDir true p q ↔ p.1 < q.1 := Iff.rfl

/-! ### Part 1: Graham Scan Upper-Chain Correctness (via `bridge_merge_correct`) -/

/-- Exact functional specification of one Graham-scan insertion of `p` onto a reversed upper chain
`stk` (whose reversal is an `IsUpperChain` strictly to the left of `p`). -/
@[expose] def grahamPop (p : ℤ × ℤ) : List (ℤ × ℤ) → List (ℤ × ℤ)
  | b :: a :: rest =>
      if 0 ≤ cross a b p then grahamPop p (a :: rest) else p :: b :: a :: rest
  | stk => p :: stk

/-- Convex-combination helper: if `a.1 ≤ r.1 ≤ b.1` (`a.1 < b.1`), `cross a b r ≤ 0`, and both
`a` and `b` lie on or below an `IsUpperChain` `G`, then `r` also lies on or below `G`. -/
private lemma isBelowUpperChain_convex_combo {G : List (ℤ × ℤ)} {a b r : ℤ × ℤ}
    (hG : IsUpperChain G) (hab : a.1 < b.1) (har : a.1 ≤ r.1) (hrb : r.1 ≤ b.1)
    (hcr : cross a b r ≤ 0) (ha : IsBelowUpperChain a G) (hb : IsBelowUpperChain b G) :
    IsBelowUpperChain r G := by
  cases G with
  | nil => cases ha
  | cons g0 gRest =>
    cases gRest with
    | nil => have := ha.1; have := hb.1; omega
    | cons g1 gRest' =>
      refine ⟨le_trans ha.1 har, le_trans hrb hb.2.1, fun i hi => ?_⟩
      have hca : cross (g0 :: g1 :: gRest')[i] (g0 :: g1 :: gRest')[i + 1] a ≤ 0 := ha.2.2 i hi
      have hcb : cross (g0 :: g1 :: gRest')[i] (g0 :: g1 :: gRest')[i + 1] b ≤ 0 := hb.2.2 i hi
      have hgx : (g0 :: g1 :: gRest')[i].1 < (g0 :: g1 :: gRest')[i + 1].1 :=
        List.pairwise_iff_getElem.mp hG.1 i (i + 1) (by omega) hi (by omega)
      simp only [cross_eq_det] at hcr hca hcb ⊢
      have hid : (b.1 - a.1) *
            (((g0 :: g1 :: gRest')[i + 1].1 - (g0 :: g1 :: gRest')[i].1) *
              (r.2 - (g0 :: g1 :: gRest')[i].2) -
             ((g0 :: g1 :: gRest')[i + 1].2 - (g0 :: g1 :: gRest')[i].2) *
              (r.1 - (g0 :: g1 :: gRest')[i].1)) =
          (b.1 - r.1) *
            (((g0 :: g1 :: gRest')[i + 1].1 - (g0 :: g1 :: gRest')[i].1) *
              (a.2 - (g0 :: g1 :: gRest')[i].2) -
             ((g0 :: g1 :: gRest')[i + 1].2 - (g0 :: g1 :: gRest')[i].2) *
              (a.1 - (g0 :: g1 :: gRest')[i].1)) +
          (r.1 - a.1) *
            (((g0 :: g1 :: gRest')[i + 1].1 - (g0 :: g1 :: gRest')[i].1) *
              (b.2 - (g0 :: g1 :: gRest')[i].2) -
             ((g0 :: g1 :: gRest')[i + 1].2 - (g0 :: g1 :: gRest')[i].2) *
              (b.1 - (g0 :: g1 :: gRest')[i].1)) +
          ((g0 :: g1 :: gRest')[i + 1].1 - (g0 :: g1 :: gRest')[i].1) *
            ((b.1 - a.1) * (r.2 - a.2) - (b.2 - a.2) * (r.1 - a.1)) := by
        ring
      have h1 := mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ b.1 - r.1) hca
      have h2 := mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ r.1 - a.1) hcb
      have h3 := mul_nonpos_of_nonneg_of_nonpos
        (by omega : 0 ≤ (g0 :: g1 :: gRest')[i + 1].1 - (g0 :: g1 :: gRest')[i].1) hcr
      nlinarith

/-- Prefix lemma for `IsUpperChain (L ++ [b])`: dropping the last point preserves `IsUpperChain`. -/
private lemma isUpperChain_snoc_prefix {L : List (ℤ × ℤ)} {b : ℤ × ℤ}
    (hC : IsUpperChain (L ++ [b])) : IsUpperChain L := by
  refine ⟨(List.pairwise_append.mp hC.1).1, fun i hi => ?_⟩
  have h := hC.2 i (by simp; omega)
  rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
    List.getElem_append_left (by omega)] at h
  exact h

/-- Prefix/final-edge split for `IsBelowUpperChain r (L ++ [b])` where `L` ends at `a`. -/
private lemma isBelowUpperChain_snoc_cases {L : List (ℤ × ℤ)} {a b r : ℤ × ℤ}
    (hLne : 0 < L.length) (hLast : L[L.length - 1] = a) (hab : a.1 < b.1)
    (hr : IsBelowUpperChain r (L ++ [b])) :
    IsBelowUpperChain r L ∨ (a.1 ≤ r.1 ∧ r.1 ≤ b.1 ∧ cross a b r ≤ 0) := by
  have hsb := isBelowUpperChain_bounds hr (by simp)
  have hhead : (L ++ [b])[0]'(by simp) = L[0]'hLne := List.getElem_append_left hLne
  have hlast_s : (L ++ [b])[(L ++ [b]).length - 1]'(by simp) = b := by
    simp only [List.length_append, List.length_singleton]
    rw [List.getElem_append_right (by omega)]; simp
  have hlo : L[0].1 ≤ r.1 := by have := hsb.1; rwa [hhead] at this
  have hrb : r.1 ≤ b.1 := by have := hsb.2; rwa [hlast_s] at this
  have hcr_ab : cross a b r ≤ 0 := by
    have h := isBelowUpperChain_edge hr (idx := L.length - 1) (by simp; omega)
    have h0 : (L ++ [b])[L.length - 1]'(by simp) = a := by
      rw [List.getElem_append_left (by omega)]; exact hLast
    have h1 : (L ++ [b])[L.length - 1 + 1]'(by simp; omega) = b := by
      have hadd : L.length - 1 + 1 = L.length := by omega
      simp only [hadd]; rw [List.getElem_append_right le_rfl]; simp
    simpa only [h0, h1] using h
  by_cases hra : r.1 ≤ a.1
  · left
    cases hL : L with
    | nil => simp [hL] at hLne
    | cons t0 tRest =>
      have hlo' : t0.1 ≤ r.1 := by simp only [hL, List.getElem_cons_zero] at hlo; exact hlo
      cases tRest with
      | nil =>
        have ht0a : t0 = a := by simpa [hL] using hLast
        subst ht0a
        have hr0 : r.1 = t0.1 := by omega
        simp only [cross_eq_det] at hcr_ab
        exact ⟨hr0, by rw [hr0] at hcr_ab; nlinarith⟩
      | cons t1 tRest' =>
        refine ⟨hlo', ?_, fun i hi => ?_⟩
        · rw [List.getLast_eq_getElem]
          have hlt_a : (t0 :: t1 :: tRest')[(t0 :: t1 :: tRest').length - 1] = a := by
            simpa [hL] using hLast
          rw [hlt_a]; exact hra
        · have hi' : i + 1 < (L ++ [b]).length := by rw [hL]; simp at hi ⊢; omega
          have h := isBelowUpperChain_edge hr (idx := i) hi'
          have he0 : (L ++ [b])[i]'(by omega) = (t0 :: t1 :: tRest')[i] := by
            rw [List.getElem_append_left (by rw [hL]; omega)]; simp [hL]
          have he1 : (L ++ [b])[i + 1]'hi' = (t0 :: t1 :: tRest')[i + 1] := by
            rw [List.getElem_append_left (by rw [hL]; omega)]; simp [hL]
          simpa only [he0, he1] using h
  · right; exact ⟨by omega, hrb, hcr_ab⟩

/-- Helper: every point popped by `grahamPop` stays on or below the chord `(u, p)` where `u` is
the surviving head below `p`. -/
private lemma grahamPop_spec (p : ℤ × ℤ) :
    ∀ (stk : List (ℤ × ℤ)),
      IsUpperChain stk.reverse →
      (∀ q ∈ stk, q.1 < p.1) →
      ∃ k, k < stk.reverse.length + 1 ∧
        (grahamPop p stk).reverse = stk.reverse.take k ++ [p] ∧
        IsUpperChain (grahamPop p stk).reverse ∧
        (∀ r, IsBelowUpperChain r stk.reverse → IsBelowUpperChain r (grahamPop p stk).reverse) ∧
        IsBelowUpperChain p (grahamPop p stk).reverse ∧
        (∀ q ∈ (grahamPop p stk).reverse, q ∈ stk.reverse ∨ q = p) := by
  intro stk
  induction stk with
  | nil =>
    intro _ _
    refine ⟨0, by simp, by simp [grahamPop], ?_,
      (fun r hr => by simp [isBelowUpperChain_nil_iff] at hr),
      ⟨rfl, le_rfl⟩, (fun q hq => Or.inr (by simpa [grahamPop] using hq))⟩
    exact ⟨by simp [grahamPop], fun i hi => by simp [grahamPop] at hi⟩
  | cons b tail ih =>
    intro hC hlt
    cases tail with
    | nil =>
      refine ⟨1, by simp, by simp [grahamPop], ?_, ?_, ?_, ?_⟩
      · refine ⟨by simp [grahamPop, hlt b (by simp)], fun i hi => by simp [grahamPop] at hi⟩
      · intro r hr
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
          isBelowUpperChain_singleton_iff] at hr
        simp only [grahamPop, List.reverse_cons, List.reverse_nil, List.nil_append]
        refine ⟨le_of_eq hr.1.symm, by simp [hr.1, le_of_lt (hlt b (by simp))], fun i hi => ?_⟩
        simp only [List.length_cons, List.length_nil] at hi
        have hi0 : i = 0 := by omega
        subst hi0
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, cross_eq_det]
        have hbp : b.1 < p.1 := hlt b (by simp)
        rw [hr.1]; nlinarith [hr.2]
      · simp only [grahamPop, List.reverse_cons, List.reverse_nil, List.nil_append]
        exact IsUpperChain.mem_isBelowUpperChain
          ⟨by simp [hlt b (by simp)], fun i hi => by simp at hi⟩ (by simp)
      · intro q hq
        simp only [grahamPop, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.singleton_append, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact Or.inl (by simp)
        · exact Or.inr rfl
    | cons a rest =>
      have hC_snoc : IsUpperChain ((a :: rest).reverse ++ [b]) := by
        simpa [List.reverse_cons] using hC
      have hC_tail : IsUpperChain (a :: rest).reverse := isUpperChain_snoc_prefix hC_snoc
      have hlt_tail : ∀ q ∈ a :: rest, q.1 < p.1 := fun q hq => hlt q (List.mem_cons_of_mem _ hq)
      have ha_lt_b : a.1 < b.1 :=
        (List.pairwise_append.mp hC_snoc.1).2.2 a (by simp) b (by simp)
      have hb_lt_p : b.1 < p.1 := hlt b (by simp)
      by_cases hcr : 0 ≤ cross a b p
      · obtain ⟨k, hk, hrev, hC', hbel', hp', hmem'⟩ := ih hC_tail hlt_tail
        have hg_eq : grahamPop p (b :: a :: rest) = grahamPop p (a :: rest) := by
          simp [grahamPop, hcr]
        rw [hg_eq]
        have htake_eq : (b :: a :: rest).reverse.take k = (a :: rest).reverse.take k := by
          rw [List.reverse_cons, List.take_append_of_le_length (by omega)]
        refine ⟨k, by simp at hk ⊢; omega, by rw [hrev, htake_eq], hC', ?_, hp', fun q hq => ?_⟩
        · intro r hr
          have hbel_a : IsBelowUpperChain a (grahamPop p (a :: rest)).reverse :=
            hbel' a (hC_tail.mem_isBelowUpperChain (by simp))
          have hcr_apb : cross a p b ≤ 0 := by simp only [cross_eq_det] at hcr ⊢; linarith
          have hbel_b : IsBelowUpperChain b (grahamPop p (a :: rest)).reverse :=
            isBelowUpperChain_convex_combo hC' (by omega) (le_of_lt ha_lt_b) (le_of_lt hb_lt_p)
              hcr_apb hbel_a hp'
          have hlast_t : (a :: rest).reverse[(a :: rest).reverse.length - 1]'(by simp) = a := by
            simp only [List.reverse_cons, List.length_append, List.length_singleton]
            rw [List.getElem_append_right (by omega)]; simp
          have hr_snoc : IsBelowUpperChain r ((a :: rest).reverse ++ [b]) := by
            simpa [List.reverse_cons] using hr
          rcases isBelowUpperChain_snoc_cases (by simp) hlast_t ha_lt_b hr_snoc with
            hr_tail | ⟨har, hrb, hcr_ab⟩
          · exact hbel' r hr_tail
          · exact isBelowUpperChain_convex_combo hC' ha_lt_b har hrb hcr_ab hbel_a hbel_b
        · rcases hmem' q hq with h | rfl
          · exact Or.inl (by rw [List.reverse_cons]; exact List.mem_append_left _ h)
          · exact Or.inr rfl
      · -- Stop! `cross a b p < 0`, so `(b, p)` is the strict upper bridge of `stk.reverse`, `[p]`.
        have hcr : cross a b p < 0 := by omega
        have hg_eq : grahamPop p (b :: a :: rest) = p :: b :: a :: rest := by
          simp [grahamPop, not_le.mpr hcr]
        rw [hg_eq]
        set L := (b :: a :: rest).reverse
        have hLlen : 2 ≤ L.length := by simp [L]
        have hsep : ∀ u ∈ L, ∀ v ∈ [p], u.1 < v.1 := fun u hu v hv => by
          simp only [List.mem_singleton] at hv; subst hv
          exact hlt u (List.mem_reverse.mp hu)
        have hLast : L[L.length - 1] = b := by
          simp only [L, List.reverse_cons]
          rw [List.getElem_append_right (by simp)]
          simp
        have hPrev : L[L.length - 2] = a := by
          simp only [L, List.reverse_cons]
          rw [List.getElem_append_left (by simp)]
          rw [List.getElem_append_right (by simp)]
          simp
        have hLt : ∀ u ∈ L, u.1 < L[L.length - 1].1 → cross L[L.length - 1] ([p][0]) u < 0 := by
          intro u hu hult
          rw [hLast] at hult ⊢; simp only [List.getElem_cons_zero]
          obtain ⟨iu, hiu, rfl⟩ := List.getElem_of_mem hu
          have hLx : ∀ {x y : ℕ} (hxy : x < y) (hy : y < L.length), L[x].1 < L[y].1 :=
            fun hxy hy => List.pairwise_iff_getElem.mp hC.1 _ _ (lt_trans hxy hy) hy hxy
          have hiu_lt : iu < L.length - 1 := by
            by_contra hge
            have heq : iu = L.length - 1 := by omega
            subst heq; rw [hLast] at hult; omega
          have hu_le_a : L[iu].1 ≤ a.1 := by
            rw [← hPrev]
            by_cases heq : iu = L.length - 2
            · subst heq; exact le_rfl
            · exact le_of_lt (hLx (by omega) (by omega))
          have hca : cross a b L[iu] ≤ 0 := by
            have h := isBelowUpperChain_edge (hC.mem_isBelowUpperChain (List.getElem_mem hiu))
              (idx := L.length - 2) (by omega)
            have hadd : L.length - 2 + 1 = L.length - 1 := by omega
            simp only [hPrev, hadd, hLast] at h; exact h
          have hcr' : cross b p a < 0 := by rw [← cross_cycle]; exact hcr
          simp only [cross_eq_det] at hca hcr' ⊢
          have hid : (b.1 - a.1) * ((p.1 - b.1) * (L[iu].2 - b.2) - (p.2 - b.2) * (L[iu].1 - b.1)) =
              (p.1 - b.1) * ((b.1 - a.1) * (L[iu].2 - a.2) - (b.2 - a.2) * (L[iu].1 - a.1)) +
              (b.1 - L[iu].1) * ((p.1 - b.1) * (a.2 - b.2) - (p.2 - b.2) * (a.1 - b.1)) := by
            ring
          nlinarith
        have hLbel : ∀ u ∈ L, cross L[L.length - 1] ([p][0]) u ≤ 0 := by
          intro u hu
          by_cases hub : u.1 < L[L.length - 1].1
          · exact le_of_lt (hLt u hu hub)
          · obtain ⟨iu, hiu, rfl⟩ := List.getElem_of_mem hu
            have hi_eq : iu = L.length - 1 := by
              by_contra hne
              have := List.pairwise_iff_getElem.mp hC.1 iu (L.length - 1) hiu (by omega) (by omega)
              omega
            subst hi_eq; simp only [List.getElem_cons_zero, cross_eq_det]; ring_nf; omega
        have hRchain : IsUpperChain [p] := ⟨by simp, fun i hi => by simp at hi⟩
        obtain ⟨hMc, hMbL, hMbR, hMmem⟩ := bridge_merge_correct hC hRchain hsep
          (i := L.length - 1) (j := 0) (by omega) (by simp) hLbel
          (fun q hq => by
            simp only [List.mem_singleton] at hq; subst hq
            simp only [List.getElem_cons_zero]; simp only [cross_eq_det]; ring_nf; omega)
          (fun _ => by
            have hsub : L.length - 1 - 1 = L.length - 2 := by omega
            simp only [hsub, hPrev, hLast, List.getElem_cons_zero]; exact hcr)
          (fun h => by simp at h)
        have htake_all : L.take (L.length - 1 + 1) = L := by
          have : L.length - 1 + 1 = L.length := by omega
          rw [this, List.take_length]
        rw [htake_all, List.drop_zero] at hMc hMbL hMbR hMmem
        have hrev_eq : (p :: b :: a :: rest).reverse = L ++ [p] := by simp [L]
        rw [hrev_eq]
        refine ⟨L.length, by omega, by simp, hMc, hMbL, hMbR p ⟨rfl, le_rfl⟩, fun q hq => ?_⟩
        rcases hMmem q hq with h | h
        · exact Or.inl h
        · exact Or.inr (by simpa using h)

/-- Full functional Graham scan of a strictly $x$-increasing list `xs` starting from reversed
stack `stk`. -/
@[expose] def grahamScan : List (ℤ × ℤ) → List (ℤ × ℤ) → List (ℤ × ℤ)
  | [], stk => stk
  | p :: rest, stk => grahamScan rest (grahamPop p stk)

private lemma grahamScan_spec :
    ∀ (rem stk : List (ℤ × ℤ)),
      IsUpperChain stk.reverse →
      rem.Pairwise (fun p q => p.1 < q.1) →
      (∀ q ∈ stk, ∀ p ∈ rem, q.1 < p.1) →
      IsUpperChain (grahamScan rem stk).reverse ∧
      (∀ r, IsBelowUpperChain r stk.reverse → IsBelowUpperChain r (grahamScan rem stk).reverse) ∧
      (∀ p ∈ rem, IsBelowUpperChain p (grahamScan rem stk).reverse) ∧
      (∀ q ∈ (grahamScan rem stk).reverse, q ∈ stk.reverse ∨ q ∈ rem) ∧
      (grahamScan rem stk).length ≤ stk.length + rem.length := by
  intro rem
  induction rem with
  | nil =>
    intro stk hC _ _
    exact ⟨hC, (fun _ h => h), (fun _ h => by cases h), (fun _ h => Or.inl h),
      by simp [grahamScan]⟩
  | cons p rest ih =>
    intro stk hC hpw hsep
    have hpw_cons := List.pairwise_cons.mp hpw
    have hlt_p : ∀ q ∈ stk, q.1 < p.1 := fun q hq => hsep q hq p (by simp)
    obtain ⟨k, hk, hrev, hC1, hbel1, hp1, hmem1⟩ := grahamPop_spec p stk hC hlt_p
    have hsep1 : ∀ q ∈ grahamPop p stk, ∀ r ∈ rest, q.1 < r.1 := by
      intro q hq r hr
      have hq' : q ∈ (grahamPop p stk).reverse := by simpa using hq
      rcases hmem1 q hq' with h | rfl
      · exact hsep q (by simpa using h) r (List.mem_cons_of_mem _ hr)
      · exact hpw_cons.1 r hr
    obtain ⟨hC2, hbel2, hrem2, hmem2, hlen2⟩ := ih (grahamPop p stk) hC1 hpw_cons.2 hsep1
    have hlen1 : (grahamPop p stk).length ≤ stk.length + 1 := by
      have : (grahamPop p stk).reverse.length = (grahamPop p stk).length := List.length_reverse
      rw [← this, hrev]; simp
    refine ⟨hC2, fun r hr => hbel2 r (hbel1 r hr), fun q hq => ?_, fun q hq => ?_, by
      simp only [grahamScan, List.length_cons]; omega⟩
    · rcases List.mem_cons.mp hq with rfl | hq'
      · exact hbel2 q hp1
      · exact hrem2 q hq'
    · rcases hmem2 q hq with h | h
      · rcases hmem1 q h with h' | rfl
        · exact Or.inl h'
        · exact Or.inr (by simp)
      · exact Or.inr (List.mem_cons_of_mem _ h)

/-! ### Part 2: Incremental $O(1)$-Per-Step Background Merge (`BgMerge`) -/

/-- Continuation frame for incremental AVL `join` (unwinding `balance` calls). -/
inductive JoinFrame where
  | left (p : ℤ × ℤ) (r : HullTree)
  | right (p : ℤ × ℤ) (l : HullTree)

/-- Continuation target when an incremental `join` finishes unwinding. -/
inductive JoinCont where
  | splitLe (frames : List ((ℤ × ℤ) × HullTree)) (pR : ℤ × ℤ) (R0 : HullTree)
  | splitGe (frames : List ((ℤ × ℤ) × HullTree)) (Lsplit : HullTree) (pR : ℤ × ℤ)
  | final

/-- Explicit $O(1)$-per-step incremental state machine merging a frozen block of points into a
`HullTree` via Graham scan, bottom-up AVL construction, Overmars–van Leeuwen bridge search, and
continuation-stack AVL split/join. -/
inductive BgMerge where
  | rev (isLeft : Bool) (base : HullTree) (rem acc : List (ℤ × ℤ))
  | graham (isLeft : Bool) (base : HullTree) (rem stk : List (ℤ × ℤ))
  | buildInit (isLeft : Bool) (base : HullTree) (rem : List (ℤ × ℤ))
      (acc : List (HullTree × (ℤ × ℤ)))
  | buildPass (isLeft : Bool) (base : HullTree)
      (rem nextRev : List (HullTree × (ℤ × ℤ))) (tail : HullTree)
  | buildRev (isLeft : Bool) (base : HullTree)
      (nextRev next : List (HullTree × (ℤ × ℤ))) (tail : HullTree)
  | mergeInit (L R : HullTree)
  | bridging (xSep : ℤ) (defL defR : ℤ × ℤ) (L0 R0 curL curR : HullTree)
  | splitLeDown (x0 : ℤ) (t : HullTree) (frames : List ((ℤ × ℤ) × HullTree))
      (pR : ℤ × ℤ) (R0 : HullTree)
  | splitLeUp (res : HullTree) (frames : List ((ℤ × ℤ) × HullTree))
      (pR : ℤ × ℤ) (R0 : HullTree)
  | splitGeDown (x0 : ℤ) (t : HullTree) (frames : List ((ℤ × ℤ) × HullTree))
      (Lsplit : HullTree) (pR : ℤ × ℤ)
  | splitGeUp (res : HullTree) (frames : List ((ℤ × ℤ) × HullTree))
      (Lsplit : HullTree) (pR : ℤ × ℤ)
  | joinDown (l : HullTree) (p : ℤ × ℤ) (r : HullTree) (jk : List JoinFrame) (cont : JoinCont)
  | joinUp (res : HullTree) (jk : List JoinFrame) (cont : JoinCont)
  | done (res : HullTree)

namespace BgMerge

/-- Initialize a background merge of `block` into `base`. For `isLeft = true`, `block` is already
strictly $x$-increasing; for `isLeft = false`, `block` is reversed first. -/
@[expose] def init (isLeft : Bool) (base : HullTree) (block : List (ℤ × ℤ)) : BgMerge :=
  if isLeft then .graham true base block [] else .rev false base block []

/-- One $O(1)$ atomic step of the incremental background merge machine. -/
@[expose] def step : BgMerge → BgMerge
  | .rev isLeft base [] acc => .graham isLeft base acc []
  | .rev isLeft base (p :: rest) acc => .rev isLeft base rest (p :: acc)
  | .graham isLeft base [] stk => .buildInit isLeft base stk []
  | .graham isLeft base (p :: rest) stk =>
      match stk with
      | b :: a :: tail =>
          if 0 ≤ cross a b p then .graham isLeft base (p :: rest) (a :: tail)
          else .graham isLeft base rest (p :: b :: a :: tail)
      | _ => .graham isLeft base rest (p :: stk)
  | .buildInit isLeft base [] acc =>
      match acc with
      | [] => .done base
      | _ => .buildPass isLeft base acc [] .nil
  | .buildInit isLeft base (p :: rest) acc =>
      .buildInit isLeft base rest ((.nil, p) :: acc)
  | .buildPass isLeft base rem nextRev tail =>
      match rem with
      | [] => .buildRev isLeft base nextRev [] tail
      | [(t0, k0)] => .buildRev isLeft base nextRev [] (HullTree.mkNode k0 t0 tail)
      | [(t0, k0), (t1, k1)] =>
          if tail.height == t0.height + 1 then
            .buildRev isLeft base ((HullTree.mkNode k0 t0 t1, k1) :: nextRev) [] tail
          else
            .buildRev isLeft base nextRev []
              (HullTree.mkNode k0 t0 (HullTree.mkNode k1 t1 tail))
      | (t0, k0) :: (t1, k1) :: c :: rest =>
          .buildPass isLeft base (c :: rest) ((HullTree.mkNode k0 t0 t1, k1) :: nextRev) tail
  | .buildRev isLeft base [] next tail =>
      match next with
      | [] => if isLeft then .mergeInit tail base else .mergeInit base tail
      | _ => .buildPass isLeft base next [] tail
  | .buildRev isLeft base (x :: xs) next tail =>
      .buildRev isLeft base xs (x :: next) tail
  | .mergeInit L R =>
      match L.rightMost?, R.leftMost? with
      | none, _ => .done R
      | _, none => .done L
      | some rmL, some lmR => .bridging rmL.1 rmL lmR L R L R
  | .bridging xSep defL defR L0 R0 curL curR =>
      match curL, curR with
      | .nil, _ => .splitLeDown defL.1 L0 [] defR R0
      | _, .nil => .splitLeDown defL.1 L0 [] defR R0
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
          if leftL && rightR then .bridging xSep pL pR L0 R0 lL rR
          else if leftL && !rightR then .bridging xSep pL pR L0 R0 lL R
          else if !leftL && rightR then .bridging xSep pL pR L0 R0 L rR
          else if rightL && !leftR then .bridging xSep pL pR L0 R0 rL R
          else if !rightL && leftR then .bridging xSep pL pR L0 R0 L lR
          else if rightL && leftR then
            match rL.leftMost?, lR.rightMost? with
            | some bL, some aR =>
                if HullTree.bridgeGoLeft pL bL aR pR xSep then
                  .bridging xSep pL pR L0 R0 rL R
                else .bridging xSep pL pR L0 R0 L lR
            | _, _ => .splitLeDown pL.1 L0 [] pR R0
          else .splitLeDown pL.1 L0 [] pR R0
  | .splitLeDown x0 t frames pR R0 =>
      match t with
      | .nil => .splitLeUp .nil frames pR R0
      | .node p _ l r _ _ =>
          if p.1 ≤ x0 then .splitLeDown x0 r ((p, l) :: frames) pR R0
          else .splitLeDown x0 l frames pR R0
  | .splitLeUp res frames pR R0 =>
      match frames with
      | [] => .splitGeDown (pR.1 + 1) R0 [] res pR
      | (p, l) :: rest => .joinDown l p res [] (.splitLe rest pR R0)
  | .splitGeDown x0 t frames Lsplit pR =>
      match t with
      | .nil => .splitGeUp .nil frames Lsplit pR
      | .node p _ l r _ _ =>
          if x0 ≤ p.1 then .splitGeDown x0 l ((p, r) :: frames) Lsplit pR
          else .splitGeDown x0 r frames Lsplit pR
  | .splitGeUp res frames Lsplit pR =>
      match frames with
      | [] => .joinDown Lsplit pR res [] .final
      | (p, r) :: rest => .joinDown res p r [] (.splitGe rest Lsplit pR)
  | .joinDown l p r jk cont =>
      if l.height > r.height + 1 then
        match l with
        | .node lp _ ll lr _ _ => .joinDown lr p r (.right lp ll :: jk) cont
        | .nil => .joinUp (HullTree.mkNode p l r) jk cont
      else if r.height > l.height + 1 then
        match r with
        | .node rp _ rl rr _ _ => .joinDown l p rl (.left rp rr :: jk) cont
        | .nil => .joinUp (HullTree.mkNode p l r) jk cont
      else .joinUp (HullTree.mkNode p l r) jk cont
  | .joinUp res [] cont =>
      match cont with
      | .splitLe frames pR R0 => .splitLeUp res frames pR R0
      | .splitGe frames Lsplit pR => .splitGeUp res frames Lsplit pR
      | .final => .done res
  | .joinUp res (.left p r :: jk) cont => .joinUp (HullTree.balance p res r) jk cont
  | .joinUp res (.right p l :: jk) cont => .joinUp (HullTree.balance p l res) jk cont
  | .done res => .done res

/-- Execute `k` atomic steps of `BgMerge.step`. -/
@[expose] def stepN : ℕ → BgMerge → BgMerge
  | 0, s => s
  | k + 1, s => stepN k (step s)

lemma stepN_add (a b : ℕ) (s : BgMerge) : stepN (a + b) s = stepN b (stepN a s) := by
  induction a generalizing s with
  | zero => simp [stepN]
  | succ a ih => rw [Nat.succ_add]; exact ih (step s)

lemma stepN_done (k : ℕ) (t : HullTree) : stepN k (.done t) = .done t := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [stepN, step] using ih

lemma stepN_done_of_le {k m : ℕ} {s : BgMerge} {t : HullTree} (h : stepN k s = .done t)
    (hkm : k ≤ m) : stepN m s = .done t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  rw [stepN_add, h, stepN_done]

/-- Extract the finished `HullTree` (with fallback `fallback` if still running). -/
@[expose] def resultD (fallback : HullTree) : BgMerge → HullTree
  | .done res => res
  | _ => fallback

/-! ### Phase-by-Phase Simulation Proofs for `BgMerge` -/

private lemma stepN_one (s : BgMerge) : stepN 1 s = step s := rfl

private lemma stepN_rev (isLeft : Bool) (base : HullTree) :
    ∀ (rem acc : List (ℤ × ℤ)),
      stepN (rem.length + 1) (.rev isLeft base rem acc) =
        .graham isLeft base (rem.reverse ++ acc) [] := by
  intro rem
  induction rem with
  | nil => intro acc; simp [stepN, step]
  | cons p rest ih =>
    intro acc
    have h1 : (p :: rest).length + 1 = 1 + (rest.length + 1) := by simp; omega
    rw [h1, stepN_add, stepN_one]
    change stepN (rest.length + 1) (.rev isLeft base rest (p :: acc)) = _
    rw [ih (p :: acc)]
    simp

private lemma stepN_grahamPop (isLeft : Bool) (base : HullTree) (p : ℤ × ℤ)
    (rest : List (ℤ × ℤ)) :
    ∀ (stk : List (ℤ × ℤ)),
      ∃ d, d + (grahamPop p stk).length = stk.length + 2 ∧
        stepN d (.graham isLeft base (p :: rest) stk) =
          .graham isLeft base rest (grahamPop p stk) := by
  intro stk
  induction stk with
  | nil =>
    exact ⟨1, by simp [grahamPop], by simp [stepN, step, grahamPop]⟩
  | cons b tail ih =>
    cases tail with
    | nil =>
      exact ⟨1, by simp [grahamPop], by simp [stepN, step, grahamPop]⟩
    | cons a tail' =>
      by_cases hcr : 0 ≤ cross a b p
      · obtain ⟨d, hd, hst⟩ := ih
        refine ⟨d + 1, by simp only [grahamPop, hcr, ↓reduceIte] at hd ⊢; simp at hd ⊢; omega, ?_⟩
        rw [Nat.add_comm d 1, stepN_add]
        simp only [stepN, step, hcr, ↓reduceIte, grahamPop]
        exact hst
      · refine ⟨1, by simp [grahamPop, hcr]; omega, ?_⟩
        simp [stepN, step, grahamPop, hcr]

private lemma stepN_graham (isLeft : Bool) (base : HullTree) :
    ∀ (rem stk : List (ℤ × ℤ)),
      ∃ d, d ≤ 2 * rem.length + stk.length + 1 ∧
        stepN d (.graham isLeft base rem stk) =
          .buildInit isLeft base (grahamScan rem stk) [] := by
  intro rem
  induction rem with
  | nil =>
    intro stk
    exact ⟨1, by omega, by simp [stepN, step, grahamScan]⟩
  | cons p rest ih =>
    intro stk
    obtain ⟨d1, hd1, hs1⟩ := stepN_grahamPop isLeft base p rest stk
    obtain ⟨d2, hd2, hs2⟩ := ih (grahamPop p stk)
    refine ⟨d1 + d2, by simp; omega, ?_⟩
    rw [stepN_add, hs1, hs2]
    rfl

private lemma stepN_buildInit (isLeft : Bool) (base : HullTree) :
    ∀ (rem : List (ℤ × ℤ)) (acc : List (HullTree × (ℤ × ℤ))),
      rem ≠ [] ∨ acc ≠ [] →
      stepN (rem.length + 1) (.buildInit isLeft base rem acc) =
        .buildPass isLeft base (rem.reverse.map (HullTree.nil, ·) ++ acc) [] .nil := by
  intro rem
  induction rem with
  | nil =>
    intro acc hne
    rcases hne with h | h
    · exact (h rfl).elim
    · cases acc with
      | nil => exact (h rfl).elim
      | cons a rest => simp [stepN, step]
  | cons p rest ih =>
    intro acc _
    have h1 : (p :: rest).length + 1 = 1 + (rest.length + 1) := by simp; omega
    rw [h1, stepN_add, stepN_one]
    change stepN (rest.length + 1) (.buildInit isLeft base rest ((.nil, p) :: acc)) = _
    rw [ih ((HullTree.nil, p) :: acc) (Or.inr (by simp))]
    simp

/-- Flattening of a level list `(trees, tail)` during bottom-up AVL construction. -/
private def flatPairs : List (HullTree × (ℤ × ℤ)) → HullTree → List (ℤ × ℤ)
  | [], tail => tail.toList
  | (t, k) :: rest, tail => t.toList ++ k :: flatPairs rest tail

private lemma flatPairs_append (a b : List (HullTree × (ℤ × ℤ))) (tail : HullTree) :
    flatPairs (a ++ b) tail =
      (a.flatMap fun tk => tk.1.toList ++ [tk.2]) ++ flatPairs b tail := by
  induction a with
  | nil => simp
  | cons tk rest ih =>
    simp [flatPairs, ih, List.append_assoc]

private lemma flatPairs_map_nil (xs : List (ℤ × ℤ)) :
    flatPairs (xs.map (HullTree.nil, ·)) .nil = xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [flatPairs, HullTree.toList_nil, ih]

private lemma shapeValid_mkNode_of_eq {k : ℤ × ℤ} {t0 t1 : HullTree} {h : ℕ}
    (h0 : t0.ShapeValid) (h1 : t1.ShapeValid) (he0 : t0.height = h) (he1 : t1.height = h) :
    (HullTree.mkNode k t0 t1).ShapeValid ∧ (HullTree.mkNode k t0 t1).height = h + 1 := by
  have hs : (HullTree.mkNode k t0 t1).ShapeValid :=
    ⟨h0, h1, rfl, by omega, by omega, rfl, rfl⟩
  exact ⟨hs, by simp [HullTree.height_mkNode, he0, he1]; omega⟩

private lemma shapeValid_mkNode_tail {k : ℤ × ℤ} {t0 tail : HullTree} {h : ℕ}
    (h0 : t0.ShapeValid) (ht : tail.ShapeValid) (he0 : t0.height = h)
    (htlo : h ≤ tail.height) (hthi : tail.height ≤ h + 1) :
    (HullTree.mkNode k t0 tail).ShapeValid ∧
    h + 1 ≤ (HullTree.mkNode k t0 tail).height ∧
    (HullTree.mkNode k t0 tail).height ≤ h + 2 := by
  have hs : (HullTree.mkNode k t0 tail).ShapeValid :=
    ⟨h0, ht, rfl, by omega, by omega, rfl, rfl⟩
  refine ⟨hs, ?_, ?_⟩ <;> (simp only [HullTree.height_mkNode]; omega)

/-- Combined simulation and step bound for bottom-up AVL construction (`buildPass` + `buildRev`). -/
private lemma stepN_build_aux (isLeft : Bool) (base : HullTree) (chain : List (ℤ × ℤ)) :
    ∀ (pot : ℕ),
      (∀ (h : ℕ) (rem nextRev : List (HullTree × (ℤ × ℤ))) (tail : HullTree),
        rem ≠ [] →
        4 * rem.length + 6 * nextRev.length + 1 ≤ pot →
        (∀ tk ∈ rem, tk.1.ShapeValid ∧ tk.1.height = h) →
        (∀ tk ∈ nextRev, tk.1.ShapeValid ∧ tk.1.height = h + 1) →
        tail.ShapeValid → h ≤ tail.height → tail.height ≤ h + 1 →
        (nextRev.reverse.flatMap fun tk => tk.1.toList ++ [tk.2]) ++ flatPairs rem tail = chain →
        ∃ d T, d ≤ pot ∧ T.ShapeValid ∧ T.toList = chain ∧
          stepN d (.buildPass isLeft base rem nextRev tail) =
            if isLeft then .mergeInit T base else .mergeInit base T) ∧
      (∀ (h : ℕ) (nextRev next : List (HullTree × (ℤ × ℤ))) (tail : HullTree),
        5 * nextRev.length + 4 * next.length + 2 ≤ pot →
        (∀ tk ∈ nextRev, tk.1.ShapeValid ∧ tk.1.height = h) →
        (∀ tk ∈ next, tk.1.ShapeValid ∧ tk.1.height = h) →
        tail.ShapeValid → h ≤ tail.height → tail.height ≤ h + 1 →
        flatPairs (nextRev.reverse ++ next) tail = chain →
        ∃ d T, d ≤ pot ∧ T.ShapeValid ∧ T.toList = chain ∧
          stepN d (.buildRev isLeft base nextRev next tail) =
            if isLeft then .mergeInit T base else .mergeInit base T) := by
  intro pot
  induction pot with
  | zero =>
    constructor
    · intro _ _ _ _ _ hpot; omega
    · intro _ _ _ _ hpot; omega
  | succ pot ih =>
    constructor
    · intro h rem nextRev tail hrem_ne hpot hrem hnr ht htlo hthi hflat
      match rem with
      | [] => exact (hrem_ne rfl).elim
      | [(t0, k0)] =>
        have ⟨h0s, h0h⟩ := hrem (t0, k0) (by simp); dsimp only at h0s h0h
        have ⟨hts', htlo', hthi'⟩ := shapeValid_mkNode_tail (k := k0) h0s ht h0h htlo hthi
        have hflat' : flatPairs (nextRev.reverse ++ []) (HullTree.mkNode k0 t0 tail) = chain := by
          rw [flatPairs_append]
          simpa [flatPairs, HullTree.toList_mkNode] using hflat
        obtain ⟨d, T, hd, hTs, hTl, hst⟩ := ih.2 (h + 1) nextRev [] (HullTree.mkNode k0 t0 tail)
          (by simp at hpot ⊢; omega) hnr (fun _ h => by cases h) hts' htlo' hthi' hflat'
        refine ⟨d + 1, T, by omega, hTs, hTl, ?_⟩
        rw [Nat.add_comm d 1, stepN_add, stepN_one]; exact hst
      | [(t0, k0), (t1, k1)] =>
        have ⟨h0s, h0h⟩ := hrem (t0, k0) (by simp); dsimp only at h0s h0h
        have ⟨h1s, h1h⟩ := hrem (t1, k1) (by simp); dsimp only at h1s h1h
        by_cases hth : tail.height = t0.height + 1
        · have ⟨hns, hnh⟩ := shapeValid_mkNode_of_eq (k := k0) h0s h1s h0h h1h
          have hnr' : ∀ tk ∈ (HullTree.mkNode k0 t0 t1, k1) :: nextRev,
              tk.1.ShapeValid ∧ tk.1.height = h + 1 := by
            intro tk htk; rcases List.mem_cons.mp htk with rfl | h'
            · exact ⟨hns, hnh⟩
            · exact hnr tk h'
          have hflat' : flatPairs (((HullTree.mkNode k0 t0 t1, k1) :: nextRev).reverse ++ []) tail =
              chain := by
            rw [flatPairs_append, List.reverse_cons]
            simpa [flatPairs, HullTree.toList_mkNode, List.append_assoc] using hflat
          obtain ⟨d, T, hd, hTs, hTl, hst⟩ :=
            ih.2 (h + 1) ((HullTree.mkNode k0 t0 t1, k1) :: nextRev) [] tail
              (by simp at hpot ⊢; omega) hnr' (fun _ h => by cases h) ht (by omega) (by omega)
              hflat'
          refine ⟨d + 1, T, by omega, hTs, hTl, ?_⟩
          rw [Nat.add_comm d 1, stepN_add, stepN_one]
          simpa [step, hth] using hst
        · have ht_eq : tail.height = h := by omega
          have ⟨hrs, hrh⟩ := shapeValid_mkNode_of_eq (k := k1) h1s ht h1h ht_eq
          have ⟨hts', htlo', hthi'⟩ :=
            shapeValid_mkNode_tail (k := k0) h0s hrs h0h (by omega) (by omega)
          have hflat' : flatPairs (nextRev.reverse ++ [])
              (HullTree.mkNode k0 t0 (HullTree.mkNode k1 t1 tail)) = chain := by
            rw [flatPairs_append]
            simpa [flatPairs, HullTree.toList_mkNode, List.append_assoc] using hflat
          obtain ⟨d, T, hd, hTs, hTl, hst⟩ :=
            ih.2 (h + 1) nextRev [] (HullTree.mkNode k0 t0 (HullTree.mkNode k1 t1 tail))
              (by simp at hpot ⊢; omega) hnr (fun _ h => by cases h) hts' htlo' hthi' hflat'
          refine ⟨d + 1, T, by omega, hTs, hTl, ?_⟩
          rw [Nat.add_comm d 1, stepN_add, stepN_one]
          simpa [step, hth] using hst
      | (t0, k0) :: (t1, k1) :: c :: rest =>
        have ⟨h0s, h0h⟩ := hrem (t0, k0) (by simp); dsimp only at h0s h0h
        have ⟨h1s, h1h⟩ := hrem (t1, k1) (by simp); dsimp only at h1s h1h
        have ⟨hns, hnh⟩ := shapeValid_mkNode_of_eq (k := k0) h0s h1s h0h h1h
        have hrem' : ∀ tk ∈ c :: rest, tk.1.ShapeValid ∧ tk.1.height = h :=
          fun tk htk => hrem tk (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ htk))
        have hnr' : ∀ tk ∈ (HullTree.mkNode k0 t0 t1, k1) :: nextRev,
            tk.1.ShapeValid ∧ tk.1.height = h + 1 := by
          intro tk htk; rcases List.mem_cons.mp htk with rfl | h'
          · exact ⟨hns, hnh⟩
          · exact hnr tk h'
        have hflat' :
            (((HullTree.mkNode k0 t0 t1, k1) :: nextRev).reverse.flatMap
                fun tk => tk.1.toList ++ [tk.2]) ++ flatPairs (c :: rest) tail = chain := by
          simpa [flatPairs, HullTree.toList_mkNode, List.reverse_cons, List.flatMap_append,
            List.append_assoc] using hflat
        obtain ⟨d, T, hd, hTs, hTl, hst⟩ :=
          ih.1 h (c :: rest) ((HullTree.mkNode k0 t0 t1, k1) :: nextRev) tail (by simp)
            (by simp at hpot ⊢; omega) hrem' hnr' ht htlo hthi hflat'
        refine ⟨d + 1, T, by omega, hTs, hTl, ?_⟩
        rw [Nat.add_comm d 1, stepN_add]
        simpa [stepN, step] using hst
    · intro h nextRev next tail hpot hnr hnx ht htlo hthi hflat
      match nextRev with
      | [] =>
        match next with
        | [] =>
          refine ⟨1, tail, by omega, ht, ?_, ?_⟩
          · simpa [flatPairs] using hflat
          · simp [stepN, step]
        | x :: xs =>
          have hflat' :
              (([] : List (HullTree × (ℤ × ℤ))).reverse.flatMap fun tk => tk.1.toList ++ [tk.2]) ++
                flatPairs (x :: xs) tail = chain := by
            simpa using hflat
          obtain ⟨d, T, hd, hTs, hTl, hst⟩ :=
            ih.1 h (x :: xs) [] tail (by simp) (by simp at hpot ⊢; omega) hnx
              (fun _ h => by cases h) ht htlo hthi hflat'
          refine ⟨d + 1, T, by omega, hTs, hTl, ?_⟩
          rw [Nat.add_comm d 1, stepN_add]
          simpa [stepN, step] using hst
      | x :: xs =>
        have hnr' : ∀ tk ∈ xs, tk.1.ShapeValid ∧ tk.1.height = h :=
          fun tk htk => hnr tk (List.mem_cons_of_mem _ htk)
        have hnx' : ∀ tk ∈ x :: next, tk.1.ShapeValid ∧ tk.1.height = h := by
          intro tk htk; rcases List.mem_cons.mp htk with rfl | h'
          · exact hnr tk (by simp)
          · exact hnx tk h'
        have hflat' : flatPairs (xs.reverse ++ x :: next) tail = chain := by
          simpa [List.reverse_cons, List.append_assoc] using hflat
        obtain ⟨d, T, hd, hTs, hTl, hst⟩ :=
          ih.2 h xs (x :: next) tail (by simp at hpot ⊢; omega) hnr' hnx' ht htlo hthi hflat'
        refine ⟨d + 1, T, by omega, hTs, hTl, ?_⟩
        rw [Nat.add_comm d 1, stepN_add]
        simpa [stepN, step] using hst

/-! ### Phase 3 & Phase 4 Simulation (`bridging`, `splitLe`, `splitGe`, `join`) -/

private def evalJoinFrames : HullTree → List JoinFrame → HullTree
  | res, [] => res
  | res, .left p r :: jk => evalJoinFrames (HullTree.balance p res r) jk
  | res, .right p l :: jk => evalJoinFrames (HullTree.balance p l res) jk

private def resumeJoinCont (res : HullTree) : JoinCont → BgMerge
  | .splitLe frames pR R0 => .splitLeUp res frames pR R0
  | .splitGe frames Lsplit pR => .splitGeUp res frames Lsplit pR
  | .final => .done res

private lemma stepN_joinUp (cont : JoinCont) :
    ∀ (jk : List JoinFrame) (res : HullTree),
      stepN (jk.length + 1) (.joinUp res jk cont) =
        resumeJoinCont (evalJoinFrames res jk) cont := by
  intro jk
  induction jk with
  | nil =>
    intro res; cases cont <;> simp [stepN, step, evalJoinFrames, resumeJoinCont]
  | cons f rest ih =>
    intro res
    have h1 : (f :: rest).length + 1 = 1 + (rest.length + 1) := by simp; omega
    rw [h1, stepN_add]
    cases f with
    | left p r =>
      simp only [stepN, step, evalJoinFrames]
      exact ih (HullTree.balance p res r)
    | right p l =>
      simp only [stepN, step, evalJoinFrames]
      exact ih (HullTree.balance p l res)

private lemma joinVisits_pos (l r : HullTree) : 1 ≤ HullTree.joinVisits l r := by
  rw [HullTree.joinVisits_eq_ite]
  split_ifs
  · cases l <;> simp
  · cases r <;> simp
  · exact le_rfl

private lemma stepN_joinDown (cont : JoinCont) (p : ℤ × ℤ) :
    ∀ (l r : HullTree) (jk : List JoinFrame),
      stepN (2 * HullTree.joinVisits l r + jk.length) (.joinDown l p r jk cont) =
        resumeJoinCont (evalJoinFrames (HullTree.join l p r) jk) cont := by
  intro l r
  induction hn : l.size + r.size using Nat.strong_induction_on generalizing l r with
  | ind n ih =>
    intro jk
    by_cases hL : l.height > r.height + 1
    · cases l with
      | nil => simp [HullTree.height_nil] at hL
      | node lp lh ll lr llm lrm =>
        have hstep_eq : step (.joinDown (.node lp lh ll lr llm lrm) p r jk cont) =
            .joinDown lr p r (.right lp ll :: jk) cont := by
          unfold step; dsimp only; simp only [hL, ↓reduceIte]
        have hv : HullTree.joinVisits (.node lp lh ll lr llm lrm) r =
            1 + HullTree.joinVisits lr r := by
          conv_lhs => rw [HullTree.joinVisits_eq_ite]
          simp only [hL, ↓reduceIte]
        have hj : HullTree.join (.node lp lh ll lr llm lrm) p r =
            HullTree.balance lp ll (HullTree.join lr p r) := by
          conv_lhs => rw [HullTree.join_eq_ite]
          simp only [hL, ↓reduceIte]
        have hcnt : 2 * HullTree.joinVisits (.node lp lh ll lr llm lrm) r + jk.length =
            1 + (2 * HullTree.joinVisits lr r + (JoinFrame.right lp ll :: jk).length) := by
          rw [hv]; simp; omega
        rw [hcnt, stepN_add, stepN_one, hstep_eq]
        rw [ih (lr.size + r.size) (by simp only [HullTree.size_node] at hn; omega) lr r rfl
          (.right lp ll :: jk)]
        rw [hj]; rfl
    · by_cases hR : r.height > l.height + 1
      · cases r with
        | nil => simp [HullTree.height_nil] at hR
        | node rp rh rl rr rlm rrm =>
          have hstep_eq : step (.joinDown l p (.node rp rh rl rr rlm rrm) jk cont) =
              .joinDown l p rl (.left rp rr :: jk) cont := by
            unfold step; dsimp only; simp only [hL, hR, ↓reduceIte]
          have hv : HullTree.joinVisits l (.node rp rh rl rr rlm rrm) =
              1 + HullTree.joinVisits l rl := by
            conv_lhs => rw [HullTree.joinVisits_eq_ite]
            simp only [hL, hR, ↓reduceIte]
          have hj : HullTree.join l p (.node rp rh rl rr rlm rrm) =
              HullTree.balance rp (HullTree.join l p rl) rr := by
            conv_lhs => rw [HullTree.join_eq_ite]
            simp only [hL, hR, ↓reduceIte]
          have hcnt : 2 * HullTree.joinVisits l (.node rp rh rl rr rlm rrm) + jk.length =
              1 + (2 * HullTree.joinVisits l rl + (JoinFrame.left rp rr :: jk).length) := by
            rw [hv]; simp; omega
          rw [hcnt, stepN_add, stepN_one, hstep_eq]
          rw [ih (l.size + rl.size) (by simp only [HullTree.size_node] at hn; omega) l rl rfl
            (.left rp rr :: jk)]
          rw [hj]; rfl
      · have hstep_eq : step (.joinDown l p r jk cont) =
            .joinUp (HullTree.mkNode p l r) jk cont := by
          unfold step; dsimp only; simp only [hL, hR, ↓reduceIte]
        have hv : HullTree.joinVisits l r = 1 := by
          conv_lhs => rw [HullTree.joinVisits_eq_ite]
          simp only [hL, hR, ↓reduceIte]
        have hj : HullTree.join l p r = HullTree.mkNode p l r := by
          conv_lhs => rw [HullTree.join_eq_ite]
          simp only [hL, hR, ↓reduceIte]
        have hcnt : 2 * HullTree.joinVisits l r + jk.length = 1 + (jk.length + 1) := by
          rw [hv]; omega
        rw [hcnt, stepN_add, stepN_one, hstep_eq, stepN_joinUp, hj]

/-- Exact simulation of `splitLeDown` + `splitLeUp` returning `HullTree.splitLe x0 t`. -/
private lemma stepN_splitLeDown (x0 : ℤ) (pR : ℤ × ℤ) (R0 : HullTree) :
    ∀ (t : HullTree) (frames : List ((ℤ × ℤ) × HullTree)),
      ∃ d, d ≤ 3 * HullTree.splitLeVisits x0 t + 1 ∧
        stepN d (.splitLeDown x0 t frames pR R0) =
          .splitLeUp (HullTree.splitLe x0 t) frames pR R0 := by
  intro t
  induction t with
  | nil =>
    intro frames
    exact ⟨1, by simp [HullTree.splitLeVisits_nil], by simp [stepN, step, HullTree.splitLe_nil]⟩
  | node p h l r lm rm ihl ihr =>
    intro frames
    by_cases hle : p.1 ≤ x0
    · obtain ⟨d, hd, hst⟩ := ihr ((p, l) :: frames)
      have h1 : step (.splitLeDown x0 (.node p h l r lm rm) frames pR R0) =
          .splitLeDown x0 r ((p, l) :: frames) pR R0 := by
        simp [step, hle]
      have h2 : step (.splitLeUp (HullTree.splitLe x0 r) ((p, l) :: frames) pR R0) =
          .joinDown l p (HullTree.splitLe x0 r) [] (.splitLe frames pR R0) := rfl
      have h3 := stepN_joinDown (.splitLe frames pR R0) p l (HullTree.splitLe x0 r) []
      simp only [List.length_nil, Nat.add_zero, evalJoinFrames, resumeJoinCont] at h3
      refine ⟨1 + d + 1 + 2 * HullTree.joinVisits l (HullTree.splitLe x0 r), ?_, ?_⟩
      · simp only [HullTree.splitLeVisits_node, hle, ↓reduceIte]
        have hvpos := joinVisits_pos l (HullTree.splitLe x0 r)
        omega
      · rw [stepN_add, stepN_add, stepN_add, stepN_one, stepN_one, h1, hst, h2, h3]
        simp [HullTree.splitLe_node, hle]
    · obtain ⟨d, hd, hst⟩ := ihl frames
      have h1 : step (.splitLeDown x0 (.node p h l r lm rm) frames pR R0) =
          .splitLeDown x0 l frames pR R0 := by
        simp [step, hle]
      refine ⟨1 + d, by simp only [HullTree.splitLeVisits_node, hle, ↓reduceIte]; omega, ?_⟩
      rw [stepN_add, stepN_one, h1, hst]
      simp [HullTree.splitLe_node, hle]

/-- Exact simulation of `splitGeDown` + `splitGeUp` returning `HullTree.splitGe x0 t`. -/
private lemma stepN_splitGeDown (x0 : ℤ) (Lsplit : HullTree) (pR : ℤ × ℤ) :
    ∀ (t : HullTree) (frames : List ((ℤ × ℤ) × HullTree)),
      ∃ d, d ≤ 3 * HullTree.splitGeVisits x0 t + 1 ∧
        stepN d (.splitGeDown x0 t frames Lsplit pR) =
          .splitGeUp (HullTree.splitGe x0 t) frames Lsplit pR := by
  intro t
  induction t with
  | nil =>
    intro frames
    exact ⟨1, by simp [HullTree.splitGeVisits_nil], by simp [stepN, step, HullTree.splitGe_nil]⟩
  | node p h l r lm rm ihl ihr =>
    intro frames
    by_cases hle : x0 ≤ p.1
    · obtain ⟨d, hd, hst⟩ := ihl ((p, r) :: frames)
      have h1 : step (.splitGeDown x0 (.node p h l r lm rm) frames Lsplit pR) =
          .splitGeDown x0 l ((p, r) :: frames) Lsplit pR := by
        simp [step, hle]
      have h2 : step (.splitGeUp (HullTree.splitGe x0 l) ((p, r) :: frames) Lsplit pR) =
          .joinDown (HullTree.splitGe x0 l) p r [] (.splitGe frames Lsplit pR) := rfl
      have h3 := stepN_joinDown (.splitGe frames Lsplit pR) p (HullTree.splitGe x0 l) r []
      simp only [List.length_nil, Nat.add_zero, evalJoinFrames, resumeJoinCont] at h3
      refine ⟨1 + d + 1 + 2 * HullTree.joinVisits (HullTree.splitGe x0 l) r, ?_, ?_⟩
      · simp only [HullTree.splitGeVisits_node, hle, ↓reduceIte]
        have hvpos := joinVisits_pos (HullTree.splitGe x0 l) r
        omega
      · rw [stepN_add, stepN_add, stepN_add, stepN_one, stepN_one, h1, hst, h2, h3]
        simp [HullTree.splitGe_node, hle]
    · obtain ⟨d, hd, hst⟩ := ihr frames
      have h1 : step (.splitGeDown x0 (.node p h l r lm rm) frames Lsplit pR) =
          .splitGeDown x0 r frames Lsplit pR := by
        simp [step, hle]
      refine ⟨1 + d, by simp only [HullTree.splitGeVisits_node, hle, ↓reduceIte]; omega, ?_⟩
      rw [stepN_add, stepN_one, h1, hst]
      simp [HullTree.splitGe_node, hle]

/-- Exact simulation of incremental `bridging` returning
`HullTree.bridge xSep defL defR curL curR`. -/
private lemma stepN_bridging (xSep : ℤ) (L0 R0 : HullTree) :
    ∀ (curL curR : HullTree) (defL defR : ℤ × ℤ),
      ∃ d, d ≤ HullTree.bridgeSteps xSep curL curR + 1 ∧
        stepN d (.bridging xSep defL defR L0 R0 curL curR) =
          let br := HullTree.bridge xSep defL defR curL curR
          .splitLeDown br.1.1 L0 [] br.2 R0 := by
  intro curL curR
  induction hn : curL.size + curR.size using Nat.strong_induction_on generalizing curL curR with
  | ind n ih =>
    intro defL defR
    cases curL with
    | nil =>
      exact ⟨1, by simp [HullTree.bridgeSteps_nil_left],
        by simp [stepN, step, HullTree.bridge_nil_left]⟩
    | node pL hLh lL rL lmL rmL =>
      cases curR with
      | nil =>
        exact ⟨1, by simp [HullTree.bridgeSteps_nil_right],
          by simp [stepN, step, HullTree.bridge_nil_right]⟩
      | node pR hRh lR rR lmR rmR =>
        have hLsz : (HullTree.node pL hLh lL rL lmL rmL).size = 1 + lL.size + rL.size := rfl
        have hRsz : (HullTree.node pR hRh lR rR lmR rmR).size = 1 + lR.size + rR.size := rfl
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
        have hgoRec : ∀ (cL cR : HullTree), cL.size + cR.size < n →
            step (.bridging xSep defL defR L0 R0 (.node pL hLh lL rL lmL rmL)
              (.node pR hRh lR rR lmR rmR)) = .bridging xSep pL pR L0 R0 cL cR →
            HullTree.bridge xSep defL defR (.node pL hLh lL rL lmL rmL)
              (.node pR hRh lR rR lmR rmR) = HullTree.bridge xSep pL pR cL cR →
            HullTree.bridgeSteps xSep (.node pL hLh lL rL lmL rmL)
              (.node pR hRh lR rR lmR rmR) = 1 + HullTree.bridgeSteps xSep cL cR →
            ∃ d, d ≤ HullTree.bridgeSteps xSep (.node pL hLh lL rL lmL rmL)
                (.node pR hRh lR rR lmR rmR) + 1 ∧
              stepN d (.bridging xSep defL defR L0 R0 (.node pL hLh lL rL lmL rmL)
                (.node pR hRh lR rR lmR rmR)) =
              let br := HullTree.bridge xSep defL defR (.node pL hLh lL rL lmL rmL)
                (.node pR hRh lR rR lmR rmR)
              .splitLeDown br.1.1 L0 [] br.2 R0 := by
          intro cL cR hlt hs hb hst
          obtain ⟨d, hd, hrec⟩ := ih (cL.size + cR.size) hlt cL cR rfl pL pR
          refine ⟨1 + d, by omega, ?_⟩
          rw [stepN_add, stepN_one, hs, hrec, hb]
        have hgoStop :
            step (.bridging xSep defL defR L0 R0 (.node pL hLh lL rL lmL rmL)
              (.node pR hRh lR rR lmR rmR)) = .splitLeDown pL.1 L0 [] pR R0 →
            HullTree.bridge xSep defL defR (.node pL hLh lL rL lmL rmL)
              (.node pR hRh lR rR lmR rmR) = (pL, pR) →
            ∃ d, d ≤ HullTree.bridgeSteps xSep (.node pL hLh lL rL lmL rmL)
                (.node pR hRh lR rR lmR rmR) + 1 ∧
              stepN d (.bridging xSep defL defR L0 R0 (.node pL hLh lL rL lmL rmL)
                (.node pR hRh lR rR lmR rmR)) =
              let br := HullTree.bridge xSep defL defR (.node pL hLh lL rL lmL rmL)
                (.node pR hRh lR rR lmR rmR)
              .splitLeDown br.1.1 L0 [] br.2 R0 := by
          intro hs hb
          exact ⟨1, by omega, by rw [stepN_one, hs, hb]⟩
        have hstep_u :
            step (.bridging xSep defL defR L0 R0 (.node pL hLh lL rL lmL rmL)
              (.node pR hRh lR rR lmR rmR)) =
            if leftL && rightR then .bridging xSep pL pR L0 R0 lL rR
            else if leftL && !rightR then
              .bridging xSep pL pR L0 R0 lL (.node pR hRh lR rR lmR rmR)
            else if !leftL && rightR then
              .bridging xSep pL pR L0 R0 (.node pL hLh lL rL lmL rmL) rR
            else if rightL && !leftR then
              .bridging xSep pL pR L0 R0 rL (.node pR hRh lR rR lmR rmR)
            else if !rightL && leftR then
              .bridging xSep pL pR L0 R0 (.node pL hLh lL rL lmL rmL) lR
            else if rightL && leftR then
              match rL.leftMost?, lR.rightMost? with
              | some bL, some aR =>
                  if HullTree.bridgeGoLeft pL bL aR pR xSep then
                    .bridging xSep pL pR L0 R0 rL (.node pR hRh lR rR lmR rmR)
                  else .bridging xSep pL pR L0 R0 (.node pL hLh lL rL lmL rmL) lR
              | _, _ => .splitLeDown pL.1 L0 [] pR R0
            else .splitLeDown pL.1 L0 [] pR R0 := rfl
        have hbr_u :
            HullTree.bridge xSep defL defR (.node pL hLh lL rL lmL rmL)
              (.node pR hRh lR rR lmR rmR) =
            if leftL && rightR then HullTree.bridge xSep pL pR lL rR
            else if leftL && !rightR then
              HullTree.bridge xSep pL pR lL (.node pR hRh lR rR lmR rmR)
            else if !leftL && rightR then
              HullTree.bridge xSep pL pR (.node pL hLh lL rL lmL rmL) rR
            else if rightL && !leftR then
              HullTree.bridge xSep pL pR rL (.node pR hRh lR rR lmR rmR)
            else if !rightL && leftR then
              HullTree.bridge xSep pL pR (.node pL hLh lL rL lmL rmL) lR
            else if rightL && leftR then
              match rL.leftMost?, lR.rightMost? with
              | some bL, some aR =>
                  if HullTree.bridgeGoLeft pL bL aR pR xSep then
                    HullTree.bridge xSep pL pR rL (.node pR hRh lR rR lmR rmR)
                  else HullTree.bridge xSep pL pR (.node pL hLh lL rL lmL rmL) lR
              | _, _ => (pL, pR)
            else (pL, pR) := by
          exact HullTree.bridge_node_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        have hst_u :
            HullTree.bridgeSteps xSep (.node pL hLh lL rL lmL rmL)
              (.node pR hRh lR rR lmR rmR) =
            if leftL && rightR then 1 + HullTree.bridgeSteps xSep lL rR
            else if leftL && !rightR then
              1 + HullTree.bridgeSteps xSep lL (.node pR hRh lR rR lmR rmR)
            else if !leftL && rightR then
              1 + HullTree.bridgeSteps xSep (.node pL hLh lL rL lmL rmL) rR
            else if rightL && !leftR then
              1 + HullTree.bridgeSteps xSep rL (.node pR hRh lR rR lmR rmR)
            else if !rightL && leftR then
              1 + HullTree.bridgeSteps xSep (.node pL hLh lL rL lmL rmL) lR
            else if rightL && leftR then
              match rL.leftMost?, lR.rightMost? with
              | some bL, some aR =>
                  if HullTree.bridgeGoLeft pL bL aR pR xSep then
                    1 + HullTree.bridgeSteps xSep rL (.node pR hRh lR rR lmR rmR)
                  else 1 + HullTree.bridgeSteps xSep (.node pL hLh lL rL lmL rmL) lR
              | _, _ => 1
            else 1 := by
          exact HullTree.bridgeSteps_node_node _ _ _ _ _ _ _ _ _ _ _ _ _
        by_cases h1 : (leftL && rightR) = true
        · exact hgoRec lL rR (by omega)
            (by rw [hstep_u]; simp only [h1, ↓reduceIte])
            (by rw [hbr_u]; simp only [h1, ↓reduceIte])
            (by rw [hst_u]; simp only [h1, ↓reduceIte])
        · by_cases h2 : (leftL && !rightR) = true
          · exact hgoRec lL (.node pR hRh lR rR lmR rmR) (by omega)
              (by rw [hstep_u]; simp only [h1, h2, Bool.false_eq_true, ↓reduceIte])
              (by rw [hbr_u]; simp only [h1, h2, Bool.false_eq_true, ↓reduceIte])
              (by rw [hst_u]; simp only [h1, h2, Bool.false_eq_true, ↓reduceIte])
          · by_cases h3 : (!leftL && rightR) = true
            · exact hgoRec (.node pL hLh lL rL lmL rmL) rR (by omega)
                (by rw [hstep_u]; simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte])
                (by rw [hbr_u]; simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte])
                (by rw [hst_u]; simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte])
            · by_cases h4 : (rightL && !leftR) = true
              · exact hgoRec rL (.node pR hRh lR rR lmR rmR) (by omega)
                  (by rw [hstep_u]; simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte])
                  (by rw [hbr_u]; simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte])
                  (by rw [hst_u]; simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte])
              · by_cases h5 : (!rightL && leftR) = true
                · exact hgoRec (.node pL hLh lL rL lmL rmL) lR (by omega)
                    (by
                      rw [hstep_u]
                      simp only [h1, h2, h3, h4, h5, Bool.false_eq_true, ↓reduceIte])
                    (by
                      rw [hbr_u]
                      simp only [h1, h2, h3, h4, h5, Bool.false_eq_true, ↓reduceIte])
                    (by
                      rw [hst_u]
                      simp only [h1, h2, h3, h4, h5, Bool.false_eq_true, ↓reduceIte])
                · by_cases h6 : (rightL && leftR) = true
                  · cases hlm : rL.leftMost? with
                    | none => simp [rightL, hlm] at h6
                    | some bL =>
                      cases hrm : lR.rightMost? with
                      | none => simp [leftR, hrm] at h6
                      | some aR =>
                        by_cases hgo : HullTree.bridgeGoLeft pL bL aR pR xSep = true
                        · exact hgoRec rL (.node pR hRh lR rR lmR rmR) (by omega)
                            (by rw [hstep_u]
                                simp only [h1, h2, h3, h4, h5, h6, Bool.false_eq_true, ↓reduceIte,
                                  hlm, hrm, hgo])
                            (by rw [hbr_u]
                                simp only [h1, h2, h3, h4, h5, h6, Bool.false_eq_true, ↓reduceIte,
                                  hlm, hrm, hgo])
                            (by rw [hst_u]
                                simp only [h1, h2, h3, h4, h5, h6, Bool.false_eq_true, ↓reduceIte,
                                  hlm, hrm, hgo])
                        · exact hgoRec (.node pL hLh lL rL lmL rmL) lR (by omega)
                            (by rw [hstep_u]
                                simp only [h1, h2, h3, h4, h5, h6, Bool.false_eq_true, ↓reduceIte,
                                  hlm, hrm, hgo])
                            (by rw [hbr_u]
                                simp only [h1, h2, h3, h4, h5, h6, Bool.false_eq_true, ↓reduceIte,
                                  hlm, hrm, hgo])
                            (by rw [hst_u]
                                simp only [h1, h2, h3, h4, h5, h6, Bool.false_eq_true, ↓reduceIte,
                                  hlm, hrm, hgo])
                  · exact hgoStop
                      (by rw [hstep_u]
                          simp only [h1, h2, h3, h4, h5, h6, Bool.false_eq_true, ↓reduceIte])
                      (by rw [hbr_u]
                          simp only [h1, h2, h3, h4, h5, h6, Bool.false_eq_true, ↓reduceIte])

/-- Complete simulation of `mergeInit L R`: reaches `.done (HullTree.merge L R)` in at most
`18 * (L.height + R.height) + 14` atomic steps. -/
private lemma stepN_mergeInit {L R : HullTree} (hL : L.ShapeValid) (hR : R.ShapeValid) :
    ∃ d, d ≤ 18 * (L.height + R.height) + 14 ∧
      stepN d (.mergeInit L R) = .done (HullTree.merge L R) := by
  cases hrmL : L.rightMost? with
  | none =>
    exact ⟨1, by omega, by simp [stepN, step, HullTree.merge_eq_match, hrmL]⟩
  | some rmL =>
    cases hlmR : R.leftMost? with
    | none =>
      exact ⟨1, by omega, by simp [stepN, step, HullTree.merge_eq_match, hrmL, hlmR]⟩
    | some lmR =>
      obtain ⟨db, hdb, hstb⟩ := stepN_bridging rmL.1 L R L R rmL lmR
      set br := HullTree.bridge rmL.1 rmL lmR L R
      obtain ⟨dl, hdl, hstl⟩ := stepN_splitLeDown br.1.1 br.2 R L []
      obtain ⟨dr, hdr, hstr⟩ := stepN_splitGeDown (br.2.1 + 1) (HullTree.splitLe br.1.1 L) br.2 R []
      have hj := stepN_joinDown .final br.2 (HullTree.splitLe br.1.1 L)
        (HullTree.splitGe (br.2.1 + 1) R) []
      simp only [List.length_nil, Nat.add_zero, evalJoinFrames, resumeJoinCont] at hj
      have hbr_le := HullTree.bridgeSteps_le_height rmL.1 hL hR
      have ⟨hLs, hLh⟩ := HullTree.shapeValid_and_height_splitLe br.1.1 hL
      have ⟨hRs, hRh⟩ := HullTree.shapeValid_and_height_splitGe (br.2.1 + 1) hR
      have hvl := HullTree.splitLeVisits_le br.1.1 hL
      have hvr := HullTree.splitGeVisits_le (br.2.1 + 1) hR
      have hvj := HullTree.joinVisits_le hLs hRs
      refine ⟨1 + db + dl + 1 + dr + 1 + 2 * HullTree.joinVisits (HullTree.splitLe br.1.1 L)
          (HullTree.splitGe (br.2.1 + 1) R), by omega, ?_⟩
      rw [stepN_add, stepN_add, stepN_add, stepN_add, stepN_add, stepN_add]
      have h0 : stepN 1 (.mergeInit L R) = .bridging rmL.1 rmL lmR L R L R := by
        simp [stepN, step, hrmL, hlmR]
      rw [h0, hstb, hstl]
      have hs1 : stepN 1 (.splitLeUp (HullTree.splitLe br.1.1 L) [] br.2 R) =
          .splitGeDown (br.2.1 + 1) R [] (HullTree.splitLe br.1.1 L) br.2 := rfl
      rw [hs1, hstr]
      have hs2 : stepN 1 (.splitGeUp (HullTree.splitGe (br.2.1 + 1) R) []
            (HullTree.splitLe br.1.1 L) br.2) =
          .joinDown (HullTree.splitLe br.1.1 L) br.2 (HullTree.splitGe (br.2.1 + 1) R) [] .final :=
        rfl
      rw [hs2, hj]
      simp [HullTree.merge_eq_match, hrmL, hlmR, br]

/-- **Master `BgMerge` Theorem**: given a `Valid` `HullTree` `base` and a strictly `ltDir isLeft`
non-empty `block` separated from `base`, `BgMerge.init isLeft base block` completes in at most
`100 * cap` atomic steps (provided `1 ≤ cap`, `block.length ≤ cap`, `base.height ≤ 2 * cap`) and
produces a `Valid` merged upper-hull tree covering both `block` and `base`. -/
theorem stepN_init_eq (isLeft : Bool) {base : HullTree} {block : List (ℤ × ℤ)} {cap : ℕ}
    (hB : base.Valid) (hcap : 1 ≤ cap) (hlen : block.length ≤ cap) (hh : base.height ≤ 2 * cap)
    (hpw : block.Pairwise (ltDir isLeft))
    (hsep : ∀ p ∈ block, ∀ q ∈ base.toList, ltDir isLeft p q) :
    ∃ target : HullTree,
      target.Valid ∧
      target.size ≤ block.length + base.size ∧
      (∀ p ∈ target.toList, p ∈ block ∨ p ∈ base.toList) ∧
      (∀ p ∈ block, IsBelowUpperChain p target.toList) ∧
      (∀ r, IsBelowUpperChain r base.toList → IsBelowUpperChain r target.toList) ∧
      stepN (100 * cap) (init isLeft base block) = .done target := by
  -- Convert `block` into its strictly $x$-increasing order `sorted`.
  set sorted : List (ℤ × ℤ) := if isLeft then block else block.reverse
  have hsorted_len : sorted.length = block.length := by
    cases isLeft <;> simp [sorted]
  have hsorted_mem : ∀ p, p ∈ sorted ↔ p ∈ block := by
    intro p; cases isLeft <;> simp [sorted]
  have hsorted_pw : sorted.Pairwise (fun p q => p.1 < q.1) := by
    cases isLeft
    · simp only [sorted, Bool.false_eq_true, ↓reduceIte, List.pairwise_reverse]
      exact hpw.imp fun h => by simpa [ltDir] using h
    · exact hpw.imp fun h => by simpa [ltDir] using h
  -- Step 1: reach `.graham isLeft base sorted []`.
  have hstep_to_graham : ∃ d1, d1 ≤ block.length + 1 ∧
      stepN d1 (init isLeft base block) = .graham isLeft base sorted [] := by
    cases isLeft
    · refine ⟨block.length + 1, le_rfl, ?_⟩
      simpa [init, sorted] using stepN_rev false base block []
    · exact ⟨0, by omega, by simp [init, sorted, stepN]⟩
  obtain ⟨d1, hd1, hs1⟩ := hstep_to_graham
  -- Step 2: run Graham scan.
  obtain ⟨d2, hd2, hs2⟩ := stepN_graham isLeft base sorted []
  simp only [List.length_nil, Nat.add_zero] at hd2
  set stk := grahamScan sorted []
  have hnil_chain : IsUpperChain ([] : List (ℤ × ℤ)).reverse :=
    ⟨by simp, fun i hi => by simp at hi⟩
  obtain ⟨hStkC, _, hStkBel, hStkMem, hStkLen⟩ :=
    grahamScan_spec sorted [] hnil_chain hsorted_pw (fun _ h => by cases h)
  simp only [List.length_nil, Nat.zero_add] at hStkLen
  have hstk_len : stk.length ≤ sorted.length := hStkLen
  -- Handle `block = []` vs `block ≠ []`.
  cases hstk : stk with
  | nil =>
    have hblk_nil : block = [] := by
      cases hs_nil : sorted with
      | nil => cases isLeft <;> simpa [sorted] using hs_nil
      | cons a rest =>
        have hbel := hStkBel a (by simp [hs_nil])
        have hgs : grahamScan sorted [] = [] := hstk
        rw [hgs] at hbel; simp [isBelowUpperChain_nil_iff] at hbel
    refine ⟨base, hB, by omega, fun _ h => Or.inr h, fun _ h => by simp [hblk_nil] at h,
      fun _ h => h, ?_⟩
    have hfin : stepN (d1 + d2 + 1) (init isLeft base block) = .done base := by
      rw [stepN_add (d1 + d2) 1, stepN_add d1 d2, hs1, hs2, hstk]; simp [stepN, step]
    exact stepN_done_of_le hfin (by omega)
  | cons s0 sRest =>
    -- Step 3: `buildInit` into `buildPass`.
    have hbi := stepN_buildInit isLeft base stk [] (Or.inl (by simp [hstk]))
    simp only [List.append_nil] at hbi
    -- Step 4: `buildPass` + `buildRev` into `mergeInit`.
    set pairs := stk.reverse.map (HullTree.nil, ·)
    have hpairs_ne : pairs ≠ [] := by simp [pairs, hstk]
    have hpairs_len : pairs.length = stk.length := by simp [pairs]
    have hflat_init :
        (([] : List (HullTree × (ℤ × ℤ))).reverse.flatMap fun tk => tk.1.toList ++ [tk.2]) ++
          flatPairs pairs .nil = stk.reverse := by
      simpa [pairs] using flatPairs_map_nil stk.reverse
    obtain ⟨d4, T, hd4, hTs, hTl, hs4⟩ :=
      (stepN_build_aux isLeft base stk.reverse (4 * stk.length + 1)).1 0 pairs [] .nil hpairs_ne
        (by simp [hpairs_len]) (fun tk htk => by
          simp only [pairs, List.mem_map] at htk
          obtain ⟨p, _, rfl⟩ := htk; exact ⟨trivial, rfl⟩)
        (fun _ h => by cases h) trivial le_rfl (by simp [HullTree.height_nil]) hflat_init
    have hTv : T.Valid := ⟨hTs, by rw [hTl]; exact hStkC⟩
    have hTsz : T.size ≤ block.length := by
      rw [← HullTree.toList_length, hTl, List.length_reverse]; omega
    have hTh : T.height ≤ 2 * cap := by
      have h1 := hTs.height_le_two_mul_log
      have h2 : Nat.log 2 (T.size + 1) ≤ T.size := by
        have hlt : Nat.log 2 (T.size + 1) < T.size + 1 :=
          Nat.log_lt_self 2 (by omega)
        omega
      omega
    -- Helper for merged tree size bound.
    have hMergeSz : ∀ (M : HullTree), M.Valid →
        (∀ p ∈ M.toList, p ∈ T.toList ∨ p ∈ base.toList) →
        M.size ≤ block.length + base.size := by
      intro M hMv hMsub
      rw [← HullTree.toList_length, ← HullTree.toList_length (t := base)]
      have hnodup : M.toList.Nodup :=
        hMv.2.1.imp (fun {a b} h hab => by subst hab; omega)
      have hsub : M.toList ⊆ T.toList ++ base.toList := fun p hp => by
        simp only [List.mem_append]; exact hMsub p hp
      have hle : M.toList.length ≤ (T.toList ++ base.toList).toFinset.card := by
        rw [← List.toFinset_card_of_nodup hnodup]
        exact Finset.card_le_card fun p hp => List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hp))
      have hle2 : (T.toList ++ base.toList).toFinset.card ≤ (T.toList ++ base.toList).length :=
        List.toFinset_card_le _
      have hle3 : (T.toList ++ base.toList).length = T.toList.length + base.toList.length :=
        List.length_append
      rw [HullTree.toList_length] at hle3
      omega
    -- Step 5: `mergeInit` into `.done target`.
    cases hdir : isLeft
    · -- `isLeft = false`: `base` on left, `T` on right!
      have hsep_BT : ∀ p ∈ base.toList, ∀ q ∈ T.toList, p.1 < q.1 := by
        intro p hp q hq
        rw [hTl] at hq
        rcases hStkMem q hq with h | h
        · cases h
        · have hqb : q ∈ block := (hsorted_mem q).mp h
          have := hsep q hqb p hp
          simpa [ltDir, hdir] using this
      obtain ⟨d5, hd5, hs5⟩ := stepN_mergeInit hB.1 hTs
      obtain ⟨hMv, hMbL, hMbR, hMmem⟩ := HullTree.merge_spec hB hTv hsep_BT
      have hMsz := hMergeSz (HullTree.merge base T) hMv fun p hp => (hMmem p hp).symm
      refine ⟨HullTree.merge base T, hMv, hMsz, ?_, ?_, hMbL, ?_⟩
      · intro p hp
        rcases hMmem p hp with h | h
        · exact Or.inr h
        · rw [hTl] at h
          rcases hStkMem p h with h' | h'
          · cases h'
          · exact Or.inl ((hsorted_mem p).mp h')
      · intro p hp
        exact hMbR p (by rw [hTl]; exact hStkBel p ((hsorted_mem p).mpr hp))
      · have htot : d1 + d2 + (stk.length + 1) + d4 + d5 ≤ 100 * cap := by omega
        have hfin : stepN (d1 + d2 + (stk.length + 1) + d4 + d5) (init false base block) =
            .done (HullTree.merge base T) := by
          rw [← hdir, stepN_add (d1 + d2 + (stk.length + 1) + d4) d5,
            stepN_add (d1 + d2 + (stk.length + 1)) d4, stepN_add (d1 + d2) (stk.length + 1),
            stepN_add d1 d2, hs1, hs2, hbi, hs4]
          simp only [hdir, Bool.false_eq_true, ↓reduceIte]; exact hs5
        exact stepN_done_of_le hfin htot
    · -- `isLeft = true`: `T` on left, `base` on right!
      have hsep_TB : ∀ p ∈ T.toList, ∀ q ∈ base.toList, p.1 < q.1 := by
        intro p hp q hq
        rw [hTl] at hp
        rcases hStkMem p hp with h | h
        · cases h
        · have hpb : p ∈ block := (hsorted_mem p).mp h
          have := hsep p hpb q hq
          simpa [ltDir, hdir] using this
      obtain ⟨d5, hd5, hs5⟩ := stepN_mergeInit hTs hB.1
      obtain ⟨hMv, hMbL, hMbR, hMmem⟩ := HullTree.merge_spec hTv hB hsep_TB
      have hMsz := hMergeSz (HullTree.merge T base) hMv hMmem
      refine ⟨HullTree.merge T base, hMv, hMsz, ?_, ?_, hMbR, ?_⟩
      · intro p hp
        rcases hMmem p hp with h | h
        · rw [hTl] at h
          rcases hStkMem p h with h' | h'
          · cases h'
          · exact Or.inl ((hsorted_mem p).mp h')
        · exact Or.inr h
      · intro p hp
        exact hMbL p (by rw [hTl]; exact hStkBel p ((hsorted_mem p).mpr hp))
      · have htot : d1 + d2 + (stk.length + 1) + d4 + d5 ≤ 100 * cap := by omega
        have hfin : stepN (d1 + d2 + (stk.length + 1) + d4 + d5) (init true base block) =
            .done (HullTree.merge T base) := by
          rw [← hdir, stepN_add (d1 + d2 + (stk.length + 1) + d4) d5,
            stepN_add (d1 + d2 + (stk.length + 1)) d4, stepN_add (d1 + d2) (stk.length + 1),
            stepN_add d1 d2, hs1, hs2, hbi, hs4]
          simp only [hdir, ↓reduceIte]; exact hs5
        exact stepN_done_of_le hfin htot

end BgMerge

end Papers.arxiv_2510_16454

end
