module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vedangi Bengali, Nikolaj Tatti, Iiro
   Kumpulainen, Florian Adriaens, Nate Veldt, "The Densest SWAMP problem: subhypergraphs with
   arbitrary monotonic partial edge rewards", arXiv:2506.12998,
   https://arxiv.org/abs/2506.12998. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2506_12998.Complexity.ConvexPoly
public import Papers.arxiv_2506_12998.Complexity.CornerPoly
public import Papers.arxiv_2506_12998.Complexity.CubicIndepSetReduction
public import Papers.arxiv_2506_12998.Complexity.Defs
public import Papers.arxiv_2506_12998.Complexity.NPHardnessProof
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time NP-Hardness Reduction and Complete Complexity Dichotomy

Completes **Theorem `prop:nphard`** (`main.tex:700–704`) and the **Section 3 Complete Complexity
Dichotomy** (`main.tex:289–321`) unconditionally under standard Lean axioms:

* `cubicToSwamp`: total polynomial-time reduction mapping any `CubicGraphInstance` to a binary
  `SwampInstance` via exact integer weight clearing and lexicographic `i`-subset enumeration.
* `swampDecision_npHard`: **Theorem `prop:nphard`** — whenever a monotonic rational reward `r`
  on `{0, ..., k}` satisfies `r(i) / i > r(1)` for some `1 ≤ i ≤ k` and
  `2 r(j) > r(j - 1) + r(j + 1)` for some `1 ≤ j ≤ k - 1`, `SwampDecision k r` is NP-hard
  (`NPHard encSwampInstance (SwampDecision k r)`).
* `swampDecision_dichotomy`: for EVERY monotonic rational reward `r` on `{0, ..., k}`,
  `SwampDecision k r ∈ P encSwampInstance ∨ NPHard encSwampInstance (SwampDecision k r)`.

## Main definitions

* `Papers.arxiv_2506_12998.cubicToSwamp`: executable polynomial-time reduction from
  `CubicIndependentSet` to `SwampDecision k r`.

## Main results

* `Papers.arxiv_2506_12998.swampDecision_npHard`: Theorem `prop:nphard`.
* `Papers.arxiv_2506_12998.swampDecision_dichotomy`: Section 3 complete complexity dichotomy.
-/

public section

namespace Papers.arxiv_2506_12998

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Lexicographic `c`-subset enumeration (`incTuples`) -/

/-- All strictly increasing `c`-element lists of naturals in `[0, bound)`. -/
def incTuples : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | c + 1, bound =>
      (List.range bound).flatMap fun last ↦
        (incTuples c last).map fun pref ↦ pref ++ [last]

private theorem mem_incTuples_iff : ∀ (c bound : ℕ) (l : List ℕ),
    l ∈ incTuples c bound ↔ l.Pairwise (· < ·) ∧ l.length = c ∧ ∀ x ∈ l, x < bound
  | 0, bound, l => by
    simp only [incTuples, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨_, hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | c + 1, bound, l => by
    simp only [incTuples, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨last, hlast, pref, hpref, rfl⟩
      obtain ⟨hpw, hlen, hlt⟩ := (mem_incTuples_iff c last pref).mp hpref
      refine ⟨?_, by simp [hlen], ?_⟩
      · rw [List.pairwise_append]
        exact ⟨hpw, List.pairwise_singleton _ _, fun x hx y hy ↦ by
          rw [List.mem_singleton.mp hy]; exact hlt x hx⟩
      · intro x hx
        rcases List.mem_append.mp hx with hx1 | hx2
        · exact lt_trans (hlt x hx1) hlast
        · rw [List.mem_singleton.mp hx2]; exact hlast
    · rintro ⟨hpw, hlen, hlt⟩
      have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hdecomp : l.dropLast ++ [l.getLast hne] = l := List.dropLast_append_getLast hne
      set pref := l.dropLast
      set last := l.getLast hne
      have hlast_mem : last ∈ l := List.getLast_mem hne
      have hpw' : (pref ++ [last]).Pairwise (· < ·) := hdecomp.symm ▸ hpw
      rw [List.pairwise_append] at hpw'
      have hpref_len : pref.length = c := by
        have := congrArg List.length hdecomp
        simp only [List.length_append, List.length_singleton] at this
        omega
      refine ⟨last, hlt last hlast_mem, pref, ?_, hdecomp⟩
      exact (mem_incTuples_iff c last pref).mpr
        ⟨hpw'.1, hpref_len, fun x hx ↦ hpw'.2.2 x hx last (List.mem_singleton_self _)⟩

private theorem nodup_incTuples : ∀ (c bound : ℕ), (incTuples c bound).Nodup
  | 0, _ => by simp [incTuples]
  | c + 1, bound => by
    simp only [incTuples, List.nodup_flatMap]
    refine ⟨fun last _ ↦ List.Nodup.map (fun _ _ h ↦ List.append_cancel_right h)
      (nodup_incTuples c last), ?_⟩
    refine List.Pairwise.imp_of_mem (fun {a b} _ _ hne ↦ ?_) List.nodup_range
    rw [Function.onFun, List.disjoint_left]
    intro l hl1 hl2
    obtain ⟨p1, _, rfl⟩ := List.mem_map.mp hl1
    obtain ⟨p2, _, h⟩ := List.mem_map.mp hl2
    exact hne ((List.append_inj_right' h rfl).symm |> List.singleton_injective)

private theorem pairwise_lt_eq_of_toFinset_eq {l₁ l₂ : List ℕ}
    (h1 : l₁.Pairwise (· < ·)) (h2 : l₂.Pairwise (· < ·)) (heq : l₁.toFinset = l₂.toFinset) :
    l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b t =>
      have : b ∈ ([] : List ℕ).toFinset := by rw [heq]; simp
      simp at this
  | cons a t₁ ih =>
    cases l₂ with
    | nil =>
      have : a ∈ ([] : List ℕ).toFinset := by rw [← heq]; simp
      simp at this
    | cons b t₂ =>
      rw [List.pairwise_cons] at h1 h2
      have ha_mem : a ∈ b :: t₂ := by
        have : a ∈ (b :: t₂).toFinset := by rw [← heq]; simp
        exact List.mem_toFinset.mp this
      have hb_mem : b ∈ a :: t₁ := by
        have : b ∈ (a :: t₁).toFinset := by rw [heq]; simp
        exact List.mem_toFinset.mp this
      have hab : a = b := by
        rcases List.mem_cons.mp ha_mem with rfl | ha_t2
        · rfl
        · rcases List.mem_cons.mp hb_mem with rfl | hb_t1
          · rfl
          · have := h2.1 a ha_t2; have := h1.1 b hb_t1; omega
      subst hab
      congr 1
      refine ih h1.2 h2.2 ?_
      ext x
      simp only [List.mem_toFinset]
      have hx1 : x ∈ t₁ → x ≠ a := fun hx h ↦ by subst h; exact lt_irrefl x (h1.1 x hx)
      have hx2 : x ∈ t₂ → x ≠ a := fun hx h ↦ by subst h; exact lt_irrefl x (h2.1 x hx)
      constructor
      · intro hx
        have : x ∈ a :: t₂ :=
          List.mem_toFinset.mp (heq ▸ List.mem_toFinset.mpr (List.mem_cons_of_mem a hx))
        exact (List.mem_cons.mp this).resolve_left (hx1 hx)
      · intro hx
        have : x ∈ a :: t₁ :=
          List.mem_toFinset.mp (heq.symm ▸ List.mem_toFinset.mpr (List.mem_cons_of_mem a hx))
        exact (List.mem_cons.mp this).resolve_left (hx2 hx)

private theorem sum_incTuples_eq_powersetCard {c ℓ : ℕ} (f : Finset (Fin ℓ) → ℝ) :
    (((incTuples c ℓ).map fun l ↦
        f (Finset.univ.filter fun s : Fin ℓ ↦ s.val ∈ l)).sum) =
      ∑ e ∈ Finset.powersetCard c (Finset.univ : Finset (Fin ℓ)), f e := by
  have hlist_to_finset : ∀ l ∈ incTuples c ℓ,
      (Finset.univ.filter fun s : Fin ℓ ↦ s.val ∈ l) ∈
        Finset.powersetCard c (Finset.univ : Finset (Fin ℓ)) := by
    intro l hl
    obtain ⟨hpw, hlen, hlt⟩ := (mem_incTuples_iff c ℓ l).mp hl
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    have hnodup : l.Nodup := hpw.imp (fun h ↦ ne_of_lt h)
    have hbij : (Finset.univ.filter fun s : Fin ℓ ↦ s.val ∈ l).card = l.toFinset.card := by
      refine Finset.card_bij (fun s _ ↦ s.val) ?_ ?_ ?_
      · intro s hs; exact List.mem_toFinset.mpr (Finset.mem_filter.mp hs).2
      · intro s₁ _ s₂ _ h; exact Fin.ext h
      · intro x hx
        have hxl := List.mem_toFinset.mp hx
        exact ⟨⟨x, hlt x hxl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxl⟩, rfl⟩
    rw [hbij, List.toFinset_card_of_nodup hnodup, hlen]
  rw [← List.sum_toFinset _ (nodup_incTuples c ℓ)]
  refine Finset.sum_bij (fun l _ ↦ Finset.univ.filter fun s : Fin ℓ ↦ s.val ∈ l) ?_ ?_ ?_ ?_
  · intro l hl; exact hlist_to_finset l (List.mem_toFinset.mp hl)
  · intro l₁ hl₁ l₂ hl₂ heq
    obtain ⟨hpw1, _, hlt1⟩ := (mem_incTuples_iff c ℓ l₁).mp (List.mem_toFinset.mp hl₁)
    obtain ⟨hpw2, _, hlt2⟩ := (mem_incTuples_iff c ℓ l₂).mp (List.mem_toFinset.mp hl₂)
    refine pairwise_lt_eq_of_toFinset_eq hpw1 hpw2 ?_
    ext x
    simp only [List.mem_toFinset]
    constructor
    · intro hx
      have h1 : (⟨x, hlt1 x hx⟩ : Fin ℓ) ∈ Finset.univ.filter (fun s : Fin ℓ ↦ s.val ∈ l₁) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
      rw [heq] at h1
      exact (Finset.mem_filter.mp h1).2
    · intro hx
      have h2 : (⟨x, hlt2 x hx⟩ : Fin ℓ) ∈ Finset.univ.filter (fun s : Fin ℓ ↦ s.val ∈ l₂) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
      rw [← heq] at h2
      exact (Finset.mem_filter.mp h2).2
  · intro e he
    rw [Finset.mem_powersetCard] at he
    let l : List ℕ := (List.range ℓ).filter fun x ↦
      if h : x < ℓ then decide ((⟨x, h⟩ : Fin ℓ) ∈ e) else false
    have hpw : l.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
    have hnodup : l.Nodup := hpw.imp (fun h ↦ ne_of_lt h)
    have hlt : ∀ x ∈ l, x < ℓ := fun x hx ↦ List.mem_range.mp (List.mem_filter.mp hx).1
    have hfilt_eq : (Finset.univ.filter fun s : Fin ℓ ↦ s.val ∈ l) = e := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, l, List.mem_filter, List.mem_range,
        s.isLt, ↓reduceDIte, decide_eq_true_eq]
    have hlen : l.length = c := by
      rw [← List.toFinset_card_of_nodup hnodup, ← he.2]
      refine Finset.card_bij (fun x hx ↦ (⟨x, hlt x (List.mem_toFinset.mp hx)⟩ : Fin ℓ)) ?_ ?_ ?_
      · intro x hx
        have hxl := List.mem_toFinset.mp hx
        have hx' := (List.mem_filter.mp hxl).2
        simp only [hlt x hxl, ↓reduceDIte, decide_eq_true_eq] at hx'
        exact hx'
      · intro x₁ _ x₂ _ h; exact congrArg Fin.val h
      · intro s hs
        refine ⟨s.val, List.mem_toFinset.mpr ?_, Fin.ext rfl⟩
        exact List.mem_filter.mpr ⟨List.mem_range.mpr s.isLt, by simp [s.isLt, hs]⟩
    refine ⟨l, List.mem_toFinset.mpr ((mem_incTuples_iff c ℓ l).mpr ⟨hpw, hlen, hlt⟩), hfilt_eq⟩
  · intro _ _; rfl

attribute [local irreducible] ComputableInPolyTime in
private theorem computableInPolyTime_incTuples (c : ℕ) :
    ComputableInPolyTime (incTuples c) encUnary (encList (encList encUnary)) := by
  induction c with
  | zero =>
    change ComputableInPolyTime (fun _ ↦ [[]]) encUnary (encList (encList encUnary))
    exact ComputableInPolyTime.const [[]]
  | succ c ih =>
    change ComputableInPolyTime
      (fun bound ↦ (List.range bound).flatMap fun last ↦
        (incTuples c last).map fun pref ↦ pref ++ [last])
      encUnary (encList (encList encUnary))
    have hconst : ComputableInPolyTime (fun _ : ℕ ↦ true) encUnary encBool :=
      ComputableInPolyTime.const true
    have hstep : ComputableInPolyTime
        (fun p : Bool × ℕ ↦ (incTuples c p.2).map fun pref ↦ pref ++ [p.2])
        (encPair encBool encUnary) (encList (encList encUnary)) := by
      have hp2 : ComputableInPolyTime (fun p : Bool × ℕ ↦ p.2) (encPair encBool encUnary)
          encUnary := ComputableInPolyTime.id'.snd'
      have hrec := ih.comp hp2
      have hsing : ComputableInPolyTime (fun q : ℕ × List ℕ ↦ [q.1])
          (encPair encUnary (encList encUnary)) (encList encUnary) := by
        have hq1 : ComputableInPolyTime (fun q : ℕ × List ℕ ↦ q.1)
            (encPair encUnary (encList encUnary)) encUnary := ComputableInPolyTime.id'.fst'
        have hnil : ComputableInPolyTime (fun _ : ℕ × List ℕ ↦ ([] : List ℕ))
            (encPair encUnary (encList encUnary)) (encList encUnary) :=
              ComputableInPolyTime.const []
        exact (ComputableInPolyTime.cons encUnary).comp (hq1.pair hnil)
      have hq2 : ComputableInPolyTime (fun q : ℕ × List ℕ ↦ q.2)
          (encPair encUnary (encList encUnary)) (encList encUnary) := ComputableInPolyTime.id'.snd'
      have happ := (ComputableInPolyTime.listAppend encUnary).comp (hq2.pair hsing)
      exact ComputableInPolyTime.mapWith happ hp2 hrec
    exact ComputableInPolyTime.flatMapWith hstep hconst ComputableInPolyTime.range

/-! ### Exact integer weight clearing and threshold clearing -/

/-- Constant `ℕ` numerator `α_num = β_num · r(i)_den · i` of `α`. -/
def npAlphaNum (k : ℕ) (r : ℕ → ℚ) (P : NPHardParams k r) : ℕ :=
  P.beta.num.natAbs * (r P.i).den * P.i

/-- Polynomial `ℕ` denominator `α_den = β_den · r(i)_num · C(ℓ - 1, i - 1)` of `α`,
computed via fixed-degree descending factorial division. -/
def npAlphaDen (k : ℕ) (r : ℕ → ℚ) (P : NPHardParams k r) (n m : ℕ) : ℕ :=
  P.beta.den * (r P.i).num.natAbs *
    ((P.ell n m - 1).descFactorial (P.i - 1) / (P.i - 1).factorial)

/-- Common denominator `Q_den` clearing the rational constants in `P.threshold`. -/
def npThreshCommonDen (k : ℕ) (r : ℕ → ℚ) (P : NPHardParams k r) : ℕ :=
  P.beta.den * (r (P.i - 1)).den * (r (P.j - 1)).den * P.stepGain.den

/-- Exact `ℕ` numerator of `(npAlphaDen n m) · P.threshold n m t`. -/
def npThreshNum (k : ℕ) (r : ℕ → ℚ) (P : NPHardParams k r) (n m t : ℕ) : ℕ :=
  let d1 := P.beta.den
  let d2 := (r (P.i - 1)).den
  let d3 := (r (P.j - 1)).den
  let d4 := P.stepGain.den
  let cβ := P.beta.num.natAbs * (d2 * d3 * d4)
  let cn := P.K * P.b * (r (P.i - 1)).num.natAbs * (d1 * d3 * d4)
  let cm := P.K * (r (P.j - 1)).num.natAbs * (d1 * d2 * d4)
  let ct := P.stepGain.num.natAbs * (d1 * d2 * d3)
  npAlphaDen k r P n m * (cβ * P.ell n m + cn * n + cm * m + ct * t)

/-- Exact positive `ℕ` denominator `Q_den · (ℓ + t)` of `(npAlphaDen n m) · P.threshold n m t`. -/
def npThreshDen (k : ℕ) (r : ℕ → ℚ) (P : NPHardParams k r) (n m t : ℕ) : ℕ :=
  npThreshCommonDen k r P * (P.ell n m + t)

private theorem rat_natAbs_mul_eq {q : ℚ} (hq : 0 ≤ q) (M : ℕ) :
    ((q.num.natAbs * M : ℕ) : ℚ) = q * ((q.den * M : ℕ) : ℚ) := by
  have hnum : (q.num.natAbs : ℚ) = (q.num : ℚ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq)]
  push_cast
  rw [hnum, ← mul_assoc, Rat.mul_den_eq_num]

private theorem npAlphaDen_eq_choose (k : ℕ) (r : ℕ → ℚ) (P : NPHardParams k r) (n m : ℕ) :
    npAlphaDen k r P n m =
      P.beta.den * (r P.i).num.natAbs * Nat.choose (P.ell n m - 1) (P.i - 1) := by
  unfold npAlphaDen
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]

private theorem npAlphaDen_pos (k : ℕ) (r : ℕ → ℚ) (hr : IsMonotoneRewardQ k r)
    (P : NPHardParams k r) {n m : ℕ} (hn : 4 ≤ n) :
    0 < npAlphaDen k r P n m := by
  rw [npAlphaDen_eq_choose]
  have hd1 : 0 < P.beta.den := P.beta.pos
  have hnum : 0 < (r P.i).num.natAbs :=
    Int.natAbs_pos.mpr (ne_of_gt (Rat.num_pos.mpr (P.r_i_pos hr)))
  have hc : 0 < Nat.choose (P.ell n m - 1) (P.i - 1) := P.choose_ell_sub_one_pos hr hn
  exact Nat.mul_pos (Nat.mul_pos hd1 hnum) hc

private theorem npAlphaNum_eq_den_mul_alpha (k : ℕ) (r : ℕ → ℚ) (hr : IsMonotoneRewardQ k r)
    (P : NPHardParams k r) {n m : ℕ} (hn : 4 ≤ n) :
    (npAlphaNum k r P : ℚ) = (npAlphaDen k r P n m : ℚ) * P.alpha n m := by
  rw [npAlphaDen_eq_choose]
  unfold npAlphaNum
  rw [NPHardParams.alpha_eq]
  have hβnum : (P.beta.num.natAbs : ℚ) = (P.beta.num : ℚ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr (le_of_lt (P.beta_pos hr)))]
  have hrinum : ((r P.i).num.natAbs : ℚ) = ((r P.i).num : ℚ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr (le_of_lt (P.r_i_pos hr)))]
  have hcne : (Nat.choose (P.ell n m - 1) (P.i - 1) : ℚ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (P.choose_ell_sub_one_pos hr hn))
  have hrine : r P.i ≠ 0 := ne_of_gt (P.r_i_pos hr)
  push_cast
  rw [hβnum, hrinum]
  field_simp [hcne, hrine]
  have h1 := Rat.mul_den_eq_num P.beta
  have h2 := Rat.mul_den_eq_num (r P.i)
  calc (P.beta.num : ℚ) * ((r P.i).den : ℚ) * (P.i : ℚ) * r P.i
      = (P.beta.num : ℚ) * (r P.i * ((r P.i).den : ℚ)) * (P.i : ℚ) := by ring
    _ = (P.beta.num : ℚ) * ((r P.i).num : ℚ) * (P.i : ℚ) := by rw [h2]
    _ = (P.beta * (P.beta.den : ℚ)) * ((r P.i).num : ℚ) * (P.i : ℚ) := by rw [h1]
    _ = (P.i : ℚ) * (P.beta.den : ℚ) * ((r P.i).num : ℚ) * P.beta := by ring

private theorem npThreshDen_pos (k : ℕ) (r : ℕ → ℚ) (hr : IsMonotoneRewardQ k r)
    (P : NPHardParams k r) {n m t : ℕ} (hn : 4 ≤ n) :
    0 < npThreshDen k r P n m t := by
  unfold npThreshDen npThreshCommonDen
  have hQ : 0 < P.beta.den * (r (P.i - 1)).den * (r (P.j - 1)).den * P.stepGain.den :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos P.beta.pos (r (P.i - 1)).pos) (r (P.j - 1)).pos)
      P.stepGain.pos
  have hℓ : 0 < P.ell n m + t := by have := P.two_le_ell hr (m := m) hn; omega
  exact Nat.mul_pos hQ hℓ

private theorem npThresh_div_eq (k : ℕ) (r : ℕ → ℚ) (hr : IsMonotoneRewardQ k r)
    (P : NPHardParams k r) {n m t : ℕ} (hn : 4 ≤ n) :
    (npThreshNum k r P n m t : ℚ) / (npThreshDen k r P n m t : ℚ) =
      (npAlphaDen k r P n m : ℚ) * P.threshold n m t := by
  unfold npThreshNum npThreshDen npThreshCommonDen
  rw [NPHardParams.threshold_eq, NPHardParams.omega_eq]
  have hβ_nn : 0 ≤ P.beta := le_of_lt (P.beta_pos hr)
  have hri1_nn : 0 ≤ r (P.i - 1) := hr.nonneg (by have := P.hik; omega)
  have hrj1_nn : 0 ≤ r (P.j - 1) := hr.nonneg (by have := P.hjk; omega)
  have hstep_nn : 0 ≤ P.stepGain := by
    rw [NPHardParams.stepGain_eq]
    have hdi := NPHardParams.deltaQ_nonneg hr P.hik
    have hdj := NPHardParams.deltaQ_nonneg hr (a := P.j) (by have := P.hjk; omega)
    exact add_nonneg
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hdi)
      (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hdj)
  have h1 := rat_natAbs_mul_eq hβ_nn ((r (P.i - 1)).den * (r (P.j - 1)).den * P.stepGain.den)
  have h2 := rat_natAbs_mul_eq hri1_nn (P.beta.den * (r (P.j - 1)).den * P.stepGain.den)
  have h3 := rat_natAbs_mul_eq hrj1_nn (P.beta.den * (r (P.i - 1)).den * P.stepGain.den)
  have h4 := rat_natAbs_mul_eq hstep_nn (P.beta.den * (r (P.i - 1)).den * (r (P.j - 1)).den)
  have hQne : ((P.beta.den * (r (P.i - 1)).den * (r (P.j - 1)).den * P.stepGain.den : ℕ) : ℚ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos P.beta.pos (r (P.i - 1)).pos) (r (P.j - 1)).pos)
        P.stepGain.pos))
  have hℓt_ne : ((P.ell n m : ℚ) + (t : ℚ)) ≠ 0 := by
    have : 0 < P.ell n m := by have := P.two_le_ell hr (m := m) hn; omega
    positivity
  push_cast at h1 h2 h3 h4 hQne ⊢
  field_simp [hQne, hℓt_ne]
  have hc1 : (P.beta.num.natAbs : ℚ) * ((r (P.i - 1)).den : ℚ) * ((r (P.j - 1)).den : ℚ) *
      (P.stepGain.den : ℚ) = P.beta * ((P.beta.den : ℚ) * ((r (P.i - 1)).den : ℚ) *
      ((r (P.j - 1)).den : ℚ) * (P.stepGain.den : ℚ)) := by linarith
  have hc2 : ((r (P.i - 1)).num.natAbs : ℚ) * (P.beta.den : ℚ) * ((r (P.j - 1)).den : ℚ) *
      (P.stepGain.den : ℚ) = r (P.i - 1) * ((P.beta.den : ℚ) * ((r (P.i - 1)).den : ℚ) *
      ((r (P.j - 1)).den : ℚ) * (P.stepGain.den : ℚ)) := by linarith
  have hc3 : ((r (P.j - 1)).num.natAbs : ℚ) * (P.beta.den : ℚ) * ((r (P.i - 1)).den : ℚ) *
      (P.stepGain.den : ℚ) = r (P.j - 1) * ((P.beta.den : ℚ) * ((r (P.i - 1)).den : ℚ) *
      ((r (P.j - 1)).den : ℚ) * (P.stepGain.den : ℚ)) := by linarith
  have hc4 : (P.stepGain.num.natAbs : ℚ) * (P.beta.den : ℚ) * ((r (P.i - 1)).den : ℚ) *
      ((r (P.j - 1)).den : ℚ) = P.stepGain * ((P.beta.den : ℚ) * ((r (P.i - 1)).den : ℚ) *
      ((r (P.j - 1)).den : ℚ) * (P.stepGain.den : ℚ)) := by linarith
  calc _ = (npAlphaDen k r P n m : ℚ) *
        (((P.beta.num.natAbs : ℚ) * ((r (P.i - 1)).den : ℚ) * ((r (P.j - 1)).den : ℚ) *
            (P.stepGain.den : ℚ)) * (P.ell n m : ℚ) +
         (n : ℚ) * (P.K : ℚ) * (P.b : ℚ) *
           (((r (P.i - 1)).num.natAbs : ℚ) * (P.beta.den : ℚ) * ((r (P.j - 1)).den : ℚ) *
            (P.stepGain.den : ℚ)) +
         (m : ℚ) * (P.K : ℚ) *
           (((r (P.j - 1)).num.natAbs : ℚ) * (P.beta.den : ℚ) * ((r (P.i - 1)).den : ℚ) *
            (P.stepGain.den : ℚ)) +
         (t : ℚ) *
           ((P.stepGain.num.natAbs : ℚ) * (P.beta.den : ℚ) * ((r (P.i - 1)).den : ℚ) *
            ((r (P.j - 1)).den : ℚ))) := by ring
    _ = _ := by rw [hc1, hc2, hc3, hc4]; ring

/-! ### Executable `IsCubic` check and total reduction `cubicToSwamp` -/

/-- Computable Boolean check for `CubicGraphInstance.IsCubic`. -/
def isCubicBool (inst : CubicGraphInstance) : Bool :=
  decide (4 ≤ inst.numVerts) &&
    ((inst.edges.zipIdx.filter fun p ↦
        !(inst.edges.zipIdx.filter fun q ↦
          decide (p.2 < q.2 ∧ p.1.1 = q.1.1 ∧ p.1.2 = q.1.2)).isEmpty).isEmpty) &&
    ((inst.edges.filter fun e ↦ !(decide (e.1 < e.2 ∧ e.2 < inst.numVerts))).isEmpty) &&
    (((List.range inst.numVerts).filter fun u ↦
        !(CubicGraphInstance.edgeDegree inst.edges u == 3)).isEmpty)

private theorem isCubicBool_eq_true_iff (inst : CubicGraphInstance) :
    isCubicBool inst = true ↔ inst.IsCubic := by
  unfold isCubicBool
  simp only [Bool.and_eq_true, List.isEmpty_iff, List.filter_eq_nil_iff,
    Bool.not_eq_true', Bool.eq_false_iff, not_not, decide_eq_true_eq, beq_iff_eq, List.mem_range]
  constructor
  · rintro ⟨⟨⟨h4, hnodup⟩, hvalid⟩, hdeg⟩
    refine ⟨h4, ?_, hvalid, hdeg⟩
    rw [List.nodup_iff_injective_getElem]
    intro a b heq
    by_contra hne
    have hlt_or : a.val < b.val ∨ b.val < a.val := lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h))
    have hcontra : ∀ {i j : Fin inst.edges.length}, i.val < j.val →
        inst.edges[i] = inst.edges[j] → False := by
      intro i j hij hget
      have hi_mem : (inst.edges[i.val], i.val) ∈ inst.edges.zipIdx := by
        have hi' : i.val < inst.edges.zipIdx.length := by simp
        have hg : inst.edges.zipIdx[i.val] = (inst.edges[i.val], i.val) := by simp
        exact hg ▸ List.getElem_mem hi'
      have hj_mem : (inst.edges[j.val], j.val) ∈ inst.edges.zipIdx := by
        have hj' : j.val < inst.edges.zipIdx.length := by simp
        have hg : inst.edges.zipIdx[j.val] = (inst.edges[j.val], j.val) := by simp
        exact hg ▸ List.getElem_mem hj'
      have hbad := hnodup _ hi_mem _ hj_mem
      exact hbad ⟨hij, congrArg Prod.fst hget, congrArg Prod.snd hget⟩
    rcases hlt_or with hlt | hgt
    · exact hcontra hlt heq
    · exact hcontra hgt heq.symm
  · rintro ⟨h4, hnodup, hvalid, hdeg⟩
    refine ⟨⟨⟨h4, ?_⟩, hvalid⟩, hdeg⟩
    intro p hp q hq ⟨hlt, h1, h2⟩
    obtain ⟨ip, hip, hgp⟩ := List.getElem_of_mem hp
    obtain ⟨iq, hiq, hgq⟩ := List.getElem_of_mem hq
    simp only [List.length_zipIdx] at hip hiq
    simp only [List.getElem_zipIdx, zero_add] at hgp hgq
    have hp2 : p.2 = ip := congrArg Prod.snd hgp.symm
    have hq2 : q.2 = iq := congrArg Prod.snd hgq.symm
    have hp1 : p.1 = inst.edges[ip] := congrArg Prod.fst hgp.symm
    have hq1 : q.1 = inst.edges[iq] := congrArg Prod.fst hgq.symm
    have heq_e : inst.edges[ip] = inst.edges[iq] := by
      rw [← hp1, ← hq1]; exact Prod.ext h1 h2
    have hidx := List.nodup_iff_injective_getElem.mp hnodup (a₁ := ⟨ip, hip⟩) (a₂ :=
      ⟨iq, hiq⟩) heq_e
    have hval := congrArg Fin.val hidx
    dsimp only at hval
    omega

/-- `E_1` hyperedges encoded as weighted lists of vertex indices in `[n, n + ℓ)`. -/
def npE1Edges (k : ℕ) (r : ℕ → ℚ) (P : NPHardParams k r) (n m : ℕ) : List (ℕ × List ℕ) :=
  (incTuples P.i (P.ell n m)).map fun l ↦ (npAlphaNum k r P, l.map (n + ·))

/-- `E_2 \ E_2'` hyperedges encoded as weighted lists of vertex indices. -/
def npE2GraphEdges (k : ℕ) (r : ℕ → ℚ) (P : NPHardParams k r) (inst : CubicGraphInstance) :
    List (ℕ × List ℕ) :=
  let n := inst.numVerts
  let m := inst.edges.length
  let d := npAlphaDen k r P n m
  inst.edges.zipIdx.flatMap fun p ↦
    (List.range P.K).map fun s ↦
      (d, p.1.1 :: p.1.2 ::
        (List.range (P.j - 1)).map fun t ↦ n + (p.2 * P.K + s) * (P.j - 1) + t)

/-- `E_2'` hyperedges encoded as weighted lists of vertex indices. -/
def npE2VertEdges (k : ℕ) (r : ℕ → ℚ) (P : NPHardParams k r) (inst : CubicGraphInstance) :
    List (ℕ × List ℕ) :=
  let n := inst.numVerts
  let m := inst.edges.length
  let d := npAlphaDen k r P n m
  let base := n + m * P.K * (P.j - 1)
  (List.range n).flatMap fun u ↦
    (List.range (P.K * P.b)).map fun s ↦
      (d, u ::
        (List.range (P.i - 1)).map fun t ↦ base + (u * (P.K * P.b) + s) * (P.i - 1) + t)

/-- Fixed rejected `SwampInstance` (`thresholdDen = 0`) for non-cubic inputs. -/
def swampNoInstance : SwampInstance := ⟨[], [], 0, 0⟩

/-- Total polynomial-time reduction `cubicToSwamp` from `CubicIndependentSet` to
`SwampDecision k r` for any non-corner, non-convex monotonic reward `r`. -/
def cubicToSwamp (k : ℕ) (r : ℕ → ℚ) (P : NPHardParams k r)
    (inst : CubicGraphInstance) : SwampInstance :=
  if isCubicBool inst then
    let n := inst.numVerts
    let m := inst.edges.length
    let ℓ := P.ell n m
    { vertices := List.range (n + ℓ)
      edges := npE1Edges k r P n m ++ npE2GraphEdges k r P inst ++ npE2VertEdges k r P inst
      thresholdNum := npThreshNum k r P n m inst.target
      thresholdDen := npThreshDen k r P n m inst.target }
  else swampNoInstance

/-! ### Exact correctness of `cubicToSwamp` -/

private theorem cubicToSwamp_maxEdgeSize (k : ℕ) (r : ℕ → ℚ) (P : NPHardParams k r)
    (inst : CubicGraphInstance) (hC : inst.IsCubic) :
    (cubicToSwamp k r P inst).MaxEdgeSizeLe k := by
  have hcb : isCubicBool inst = true := (isCubicBool_eq_true_iff inst).mpr hC
  refine ⟨fun e he ↦ ?_⟩
  simp only [cubicToSwamp, hcb, ↓reduceIte] at he
  rcases List.mem_append.mp he with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h1
      obtain ⟨_, hlen, _⟩ := (mem_incTuples_iff P.i _ l).mp hl
      calc ((l.map (inst.numVerts + ·)).toFinset.filter _).card
          ≤ (l.map (inst.numVerts + ·)).toFinset.card := Finset.card_filter_le _ _
        _ ≤ (l.map (inst.numVerts + ·)).length := List.toFinset_card_le _
        _ = l.length := List.length_map _
        _ = P.i := hlen
        _ ≤ k := P.hik
    · obtain ⟨p, _, h2'⟩ := List.mem_flatMap.mp h2
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp h2'
      calc ((p.1.1 :: p.1.2 :: _).toFinset.filter _).card
          ≤ (p.1.1 :: p.1.2 :: _).toFinset.card := Finset.card_filter_le _ _
        _ ≤ (p.1.1 :: p.1.2 :: _).length := List.toFinset_card_le _
        _ = 2 + (P.j - 1) := by simp [List.length_map]; omega
        _ ≤ k := by have := P.hj1; have := P.hjk; omega
  · obtain ⟨u, _, h3'⟩ := List.mem_flatMap.mp h3
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp h3'
    calc ((u :: _).toFinset.filter _).card
        ≤ (u :: _).toFinset.card := Finset.card_filter_le _ _
      _ ≤ (u :: _).length := List.toFinset_card_le _
      _ = 1 + (P.i - 1) := by simp [List.length_map]; omega
      _ ≤ k := by have := P.hi2; have := P.hik; omega

private theorem list_sum_flatMap {α β : Type*} [AddCommMonoid β]
    (l : List α) (f : α → List β) :
    (l.flatMap f).sum = (l.map fun a ↦ (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]

private theorem list_sum_map_finRange {n : ℕ} {β : Type*} [AddCommMonoid β]
    (f : Fin n → β) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  rw [← List.sum_toFinset _ (List.nodup_finRange n)]
  congr 1
  ext i
  simp

/-- Exact score bridge between `cubicToSwamp` and `swampOfCubic`. -/
private theorem cubicToSwamp_score_eq (k : ℕ) (r : ℕ → ℚ) (hr : IsMonotoneRewardQ k r)
    (P : NPHardParams k r) (inst : CubicGraphInstance) (hC : inst.IsCubic)
    (X : Finset (Fin inst.numVerts ⊕ Fin (P.ell inst.numVerts inst.edges.length))) :
    let n := inst.numVerts
    let m := inst.edges.length
    let S : Finset ℕ := (projW X).image Fin.val ∪ (projS X).image (fun s ↦ n + s.val)
    ((((cubicToSwamp k r P inst).edges.map fun e ↦
        (e.1 : ℚ) * r (e.2.toFinset ∩ S).card).sum : ℚ) : ℝ) =
      (npAlphaDen k r P n m : ℝ) * (swampOfCubic k r hr P inst hC).score X := by
  intro n m S
  let ℓ := P.ell n m
  have hcb : isCubicBool inst = true := (isCubicBool_eq_true_iff inst).mpr hC
  have hS_lt : ∀ v ∈ S, (v < n → ∃ u ∈ projW X, u.val = v) ∧
      (n ≤ v → ∃ s ∈ projS X, n + s.val = v) := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv1
      exact ⟨fun _ ↦ ⟨u, hu, rfl⟩, fun h ↦ by omega⟩
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hv2
      exact ⟨fun h ↦ by omega, fun _ ↦ ⟨s, hs, rfl⟩⟩
  have hmemS_W : ∀ u : Fin n, u.val ∈ S ↔ u ∈ projW X := by
    intro u
    constructor
    · intro hu
      obtain ⟨u', hu', heq⟩ := (hS_lt u.val hu).1 u.isLt
      exact Fin.ext heq ▸ hu'
    · intro hu; exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, hu, rfl⟩)
  have hmemS_S : ∀ s : Fin ℓ, n + s.val ∈ S ↔ s ∈ projS X := by
    intro s
    constructor
    · intro hs
      obtain ⟨s', hs', heq⟩ := (hS_lt (n + s.val) hs).2 (by omega)
      exact Fin.ext (by omega : s'.val = s.val) ▸ hs'
    · intro hs; exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, hs, rfl⟩)
  -- Split the edge list into E_1, E_2 \ E_2', E_2'.
  simp only [cubicToSwamp, hcb, ↓reduceIte, List.map_append, List.sum_append, Rat.cast_add]
  rw [swampOfCubic_score_eq, mul_add]
  -- Match E_1.
  have hE1 : ((((npE1Edges k r P n m).map fun e ↦
        (e.1 : ℚ) * r (e.2.toFinset ∩ S).card).sum : ℚ) : ℝ) =
      (npAlphaDen k r P n m : ℝ) *
        ((P.alpha n m : ℝ) * score1Complete ℓ P.i (fun a ↦ (r a : ℝ)) (projS X)) := by
    unfold npE1Edges
    rw [score1Complete_eq, List.map_map, Rat.cast_list_sum, List.map_map]
    have hterm : ∀ l ∈ incTuples P.i ℓ,
        (((npAlphaNum k r P : ℚ) * r ((l.map (n + ·)).toFinset ∩ S).card : ℚ) : ℝ) =
        (npAlphaNum k r P : ℝ) *
          (r (projS X ∩ (Finset.univ.filter fun s : Fin ℓ ↦ s.val ∈ l)).card : ℝ) := by
      intro l hl
      obtain ⟨_, _, hlt⟩ := (mem_incTuples_iff P.i ℓ l).mp hl
      simp only [Rat.cast_mul, Rat.cast_natCast]
      congr 3
      refine Finset.card_bij (fun x hx ↦ (⟨x - n, ?_⟩ : Fin ℓ)) ?_ ?_ ?_
      · have h1 := List.mem_toFinset.mp (Finset.mem_inter.mp hx).1
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h1
        have := hlt y hy; omega
      · intro x hx
        have h1 := List.mem_toFinset.mp (Finset.mem_inter.mp hx).1
        have h2 := (Finset.mem_inter.mp hx).2
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h1
        refine Finset.mem_inter.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa using hy⟩⟩
        have hy_lt := hlt y hy
        exact (hmemS_S ⟨n + y - n, by omega⟩).mp (by simpa using h2)
      · intro x₁ hx₁ x₂ hx₂ heq
        have h1 := List.mem_toFinset.mp (Finset.mem_inter.mp hx₁).1
        have h2 := List.mem_toFinset.mp (Finset.mem_inter.mp hx₂).1
        obtain ⟨y₁, _, rfl⟩ := List.mem_map.mp h1
        obtain ⟨y₂, _, rfl⟩ := List.mem_map.mp h2
        have := congrArg Fin.val heq; dsimp only at this; omega
      · intro s hs
        have hsX := (Finset.mem_inter.mp hs).1
        have hsl := (Finset.mem_filter.mp (Finset.mem_inter.mp hs).2).2
        refine ⟨n + s.val, Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr
          (List.mem_map.mpr ⟨s.val, hsl, rfl⟩), (hmemS_S s).mpr hsX⟩, Fin.ext (by simp)⟩
    have hmap_eq : ((incTuples P.i ℓ).map fun l ↦
        (((npAlphaNum k r P : ℚ) * r ((l.map (n + ·)).toFinset ∩ S).card : ℚ) : ℝ)) =
        ((incTuples P.i ℓ).map fun l ↦
          (npAlphaNum k r P : ℝ) *
            (r (projS X ∩ (Finset.univ.filter fun s : Fin ℓ ↦ s.val ∈ l)).card : ℝ)) :=
      List.map_congr_left hterm
    change (((incTuples P.i ℓ).map fun l ↦
        (((npAlphaNum k r P : ℚ) * r ((l.map (n + ·)).toFinset ∩ S).card : ℚ) : ℝ))).sum = _
    rw [hmap_eq,
      sum_incTuples_eq_powersetCard
        (f := fun e ↦ (npAlphaNum k r P : ℝ) * (r (projS X ∩ e).card : ℝ)),
      ← Finset.mul_sum]
    have hα : (npAlphaNum k r P : ℝ) = (npAlphaDen k r P n m : ℝ) * (P.alpha n m : ℝ) := by
      exact_mod_cast npAlphaNum_eq_den_mul_alpha k r hr P hC.four_le
    rw [hα, mul_assoc]
  -- Match E_2 \ E_2'.
  have hE2A : ((((npE2GraphEdges k r P inst).map fun e ↦
        (e.1 : ℚ) * r (e.2.toFinset ∩ S).card).sum : ℚ) : ℝ) =
      (npAlphaDen k r P n m : ℝ) *
        (∑ p : Fin m × Fin P.K,
          (r ((projW X ∩ npWPartA inst hC p.1).card +
              (projS X ∩ npSPartA P n m p.1 p.2).card) : ℝ)) := by
    unfold npE2GraphEdges
    rw [List.map_flatMap, Rat.cast_list_sum, List.map_flatMap, list_sum_flatMap,
      Fintype.sum_prod_type, Finset.mul_sum]
    have hzip_eq : inst.edges.zipIdx =
        (List.finRange m).map fun ei : Fin m ↦ (inst.edges[ei.val], ei.val) := by
      refine List.ext_getElem (by simp [m]) fun idx h1 h2 ↦ ?_
      simp
    rw [hzip_eq, List.map_map, list_sum_map_finRange]
    refine Finset.sum_congr rfl fun ei _ ↦ ?_
    simp only [Function.comp_apply, List.map_map, Finset.mul_sum]
    have hrange_eq : List.range P.K = (List.finRange P.K).map Fin.val := by
      refine List.ext_getElem (by simp) fun idx h1 h2 ↦ ?_; simp
    rw [hrange_eq, List.map_map, list_sum_map_finRange]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [Function.comp_apply, Rat.cast_mul, Rat.cast_natCast]
    congr 3
    set L := (inst.edges[ei.val]).1 :: (inst.edges[ei.val]).2 ::
        (List.range (P.j - 1)).map fun t ↦ n + (ei.val * P.K + s.val) * (P.j - 1) + t
    have hsplit_toFinset : L.toFinset =
        (npWPartA inst hC ei).image Fin.val ∪
          (npSPartA P n m ei s).image (fun x ↦ n + x.val) := by
      ext v
      simp only [L, List.mem_toFinset, List.mem_cons, List.mem_map, List.mem_range,
        Finset.mem_union, Finset.mem_image, npWPartA_eq, Finset.mem_insert, Finset.mem_singleton,
        npSPartA_eq]
      constructor
      · rintro (rfl | rfl | ⟨t, ht, rfl⟩)
        · left; exact ⟨⟨(inst.edges[ei.val]).1, _⟩, Or.inl rfl, rfl⟩
        · left; exact ⟨⟨(inst.edges[ei.val]).2, _⟩, Or.inr rfl, rfl⟩
        · right
          refine ⟨npSIdxA P n m ei s ⟨t, ht⟩, ⟨⟨t, ht⟩, Finset.mem_univ _, rfl⟩, ?_⟩
          simp [npSIdxA_val, add_assoc]
      · rintro (⟨u, hu, rfl⟩ | ⟨x, ⟨t, _, rfl⟩, rfl⟩)
        · rcases hu with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · right; right; exact ⟨t.val, t.isLt, by simp [npSIdxA_val, add_assoc]⟩
    have hdisj : Disjoint ((npWPartA inst hC ei).image Fin.val)
        ((npSPartA P n m ei s).image (fun x ↦ n + x.val)) := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨x, _, heq⟩ := Finset.mem_image.mp h2
      omega
    rw [hsplit_toFinset, Finset.union_inter_distrib_right,
      Finset.card_union_of_disjoint
        (hdisj.mono Finset.inter_subset_left Finset.inter_subset_left)]
    congr 1
    · have h1 : (npWPartA inst hC ei).image Fin.val ∩ S =
      (projW X ∩ npWPartA inst hC ei).image Fin.val := by
        ext v; simp only [Finset.mem_inter, Finset.mem_image]
        constructor
        · rintro ⟨⟨u, hu, rfl⟩, hS⟩; exact ⟨u, ⟨(hmemS_W u).mp hS, hu⟩, rfl⟩
        · rintro ⟨u, ⟨huX, hu⟩, rfl⟩; exact ⟨⟨u, hu, rfl⟩, (hmemS_W u).mpr huX⟩
      rw [h1, Finset.card_image_of_injective _ Fin.val_injective]
    · have h2 : (npSPartA P n m ei s).image (fun x ↦ n + x.val) ∩ S =
          (projS X ∩ npSPartA P n m ei s).image (fun x ↦ n + x.val) := by
        ext v; simp only [Finset.mem_inter, Finset.mem_image]
        constructor
        · rintro ⟨⟨x, hx, rfl⟩, hS⟩; exact ⟨x, ⟨(hmemS_S x).mp hS, hx⟩, rfl⟩
        · rintro ⟨x, ⟨hxX, hx⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, (hmemS_S x).mpr hxX⟩
      rw [h2, Finset.card_image_of_injective _ (fun x₁ x₂ h ↦ Fin.ext (by omega))]
  -- Match E_2'.
  have hE2B : ((((npE2VertEdges k r P inst).map fun e ↦
        (e.1 : ℚ) * r (e.2.toFinset ∩ S).card).sum : ℚ) : ℝ) =
      (npAlphaDen k r P n m : ℝ) *
        (∑ p : Fin n × Fin (P.K * P.b),
          (r ((if p.1 ∈ projW X then 1 else 0) +
              (projS X ∩ npSPartB P n m p.1 p.2).card) : ℝ)) := by
    unfold npE2VertEdges
    rw [List.map_flatMap, Rat.cast_list_sum, List.map_flatMap, list_sum_flatMap,
      Fintype.sum_prod_type, Finset.mul_sum]
    have hrange_n : List.range n = (List.finRange n).map Fin.val := by
      refine List.ext_getElem (by simp) fun idx h1 h2 ↦ ?_; simp
    rw [hrange_n, List.map_map, list_sum_map_finRange]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [Function.comp_apply, List.map_map, Finset.mul_sum]
    have hrange_Kb : List.range (P.K * P.b) = (List.finRange (P.K * P.b)).map Fin.val := by
      refine List.ext_getElem (by simp) fun idx h1 h2 ↦ ?_; simp
    rw [hrange_Kb, List.map_map, list_sum_map_finRange]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [Function.comp_apply, Rat.cast_mul, Rat.cast_natCast]
    congr 3
    set L := u.val ::
        (List.range (P.i - 1)).map fun t ↦
          n + m * P.K * (P.j - 1) + (u.val * (P.K * P.b) + s.val) * (P.i - 1) + t
    have hsplit_toFinset : L.toFinset =
        {u.val} ∪ (npSPartB P n m u s).image (fun x ↦ n + x.val) := by
      ext v
      simp only [L, List.mem_toFinset, List.mem_cons, List.mem_map, List.mem_range,
        Finset.mem_union, Finset.mem_singleton, Finset.mem_image, npSPartB_eq]
      constructor
      · rintro (rfl | ⟨t, ht, rfl⟩)
        · exact Or.inl rfl
        · right
          refine ⟨npSIdxB P n m u s ⟨t, ht⟩, ⟨⟨t, ht⟩, Finset.mem_univ _, rfl⟩, ?_⟩
          simp [npSIdxB_val]; omega
      · rintro (rfl | ⟨x, ⟨t, _, rfl⟩, rfl⟩)
        · exact Or.inl rfl
        · right; exact ⟨t.val, t.isLt, by simp [npSIdxB_val]; omega⟩
    have hdisj : Disjoint ({u.val} : Finset ℕ)
        ((npSPartB P n m u s).image (fun x ↦ n + x.val)) := by
      rw [Finset.disjoint_singleton_left]
      intro h; obtain ⟨x, _, heq⟩ := Finset.mem_image.mp h; omega
    rw [hsplit_toFinset, Finset.union_inter_distrib_right,
      Finset.card_union_of_disjoint
        (hdisj.mono Finset.inter_subset_left Finset.inter_subset_left)]
    congr 1
    · by_cases hu : u ∈ projW X
      · simp only [hu, ↓reduceIte, Finset.singleton_inter_of_mem ((hmemS_W u).mpr hu),
          Finset.card_singleton]
      · simp only [hu, ↓reduceIte, Finset.singleton_inter_of_notMem (mt (hmemS_W u).mp hu),
          Finset.card_empty]
    · have h2 : (npSPartB P n m u s).image (fun x ↦ n + x.val) ∩ S =
          (projS X ∩ npSPartB P n m u s).image (fun x ↦ n + x.val) := by
        ext v; simp only [Finset.mem_inter, Finset.mem_image]
        constructor
        · rintro ⟨⟨x, hx, rfl⟩, hS⟩; exact ⟨x, ⟨(hmemS_S x).mp hS, hx⟩, rfl⟩
        · rintro ⟨x, ⟨hxX, hx⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, (hmemS_S x).mpr hxX⟩
      rw [h2, Finset.card_image_of_injective _ (fun x₁ x₂ h ↦ Fin.ext (by omega))]
  rw [hE1, hE2A, hE2B, npScore2_eq]
  ring

/-- Exact correctness of `cubicToSwamp`:
`inst ∈ CubicIndependentSet ↔ cubicToSwamp inst ∈ SwampDecision k r`. -/
theorem cubicToSwamp_mem_iff (k : ℕ) (r : ℕ → ℚ) (hr : IsMonotoneRewardQ k r)
    (P : NPHardParams k r) (inst : CubicGraphInstance) :
    inst ∈ CubicIndependentSet ↔ cubicToSwamp k r P inst ∈ SwampDecision k r := by
  by_cases hC : inst.IsCubic
  · have hcb : isCubicBool inst = true := (isCubicBool_eq_true_iff inst).mpr hC
    rw [npHard_exact_equivalence k r hr P inst hC, mem_swampDecision_iff]
    let n := inst.numVerts
    let m := inst.edges.length
    let ℓ := P.ell n m
    have hden_pos : 0 < (cubicToSwamp k r P inst).thresholdDen := by
      simp only [cubicToSwamp, hcb, ↓reduceIte]
      exact npThreshDen_pos k r hr P hC.four_le
    have hmax : (cubicToSwamp k r P inst).MaxEdgeSizeLe k :=
      cubicToSwamp_maxEdgeSize k r P inst hC
    have hαden_pos : (0 : ℝ) < (npAlphaDen k r P n m : ℝ) :=
      Nat.cast_pos.mpr (npAlphaDen_pos k r hr P hC.four_le)
    have hthresh_eq : ((cubicToSwamp k r P inst).thresholdNum : ℝ) /
        ((cubicToSwamp k r P inst).thresholdDen : ℝ) =
        (npAlphaDen k r P n m : ℝ) * (P.threshold n m inst.target : ℝ) := by
      simp only [cubicToSwamp, hcb, ↓reduceIte]
      have hq := npThresh_div_eq k r hr P (m := m) (t := inst.target) hC.four_le
      have hr' := congrArg (Rat.cast (K := ℝ)) hq
      simpa [Rat.cast_div, Rat.cast_mul, Rat.cast_natCast] using hr'
    have hden_R : (0 : ℝ) < ((cubicToSwamp k r P inst).thresholdDen : ℝ) :=
      Nat.cast_pos.mpr hden_pos
    constructor
    · rintro ⟨X, hXne, hXdens⟩
      let S : Finset ℕ := (projW X).image Fin.val ∪ (projS X).image (fun s ↦ n + s.val)
      have hdisj : Disjoint ((projW X).image Fin.val) ((projS X).image (fun s ↦ n + s.val)) := by
        rw [Finset.disjoint_left]
        intro v h1 h2
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨s, _, heq⟩ := Finset.mem_image.mp h2
        omega
      have hScard : S.card = X.card := by
        rw [Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ Fin.val_injective,
          Finset.card_image_of_injective _ (fun _ _ h ↦ Fin.ext (by omega))]
        exact (card_eq_projW_add_projS X).symm
      have hSne : S.Nonempty := Finset.card_pos.mp (hScard ▸ hXne.card_pos)
      have hSV : ∀ v ∈ S, v ∈ (cubicToSwamp k r P inst).vertices := by
        intro v hv
        simp only [cubicToSwamp, hcb, ↓reduceIte, List.mem_range]
        rcases Finset.mem_union.mp hv with hv1 | hv2
        · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv1; omega
        · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hv2; omega
      refine ⟨hden_pos, hmax, S, hSne, hSV, ?_⟩
      have hscore := cubicToSwamp_score_eq k r hr P inst hC X
      rw [SwampHypergraph.density_eq_div, le_div_iff₀ (Nat.cast_pos.mpr hXne.card_pos)] at hXdens
      have hineqR : ((cubicToSwamp k r P inst).thresholdNum : ℝ) * (S.card : ℝ) ≤
          ((cubicToSwamp k r P inst).thresholdDen : ℝ) *
            ((((cubicToSwamp k r P inst).edges.map fun e ↦
              (e.1 : ℚ) * r (e.2.toFinset ∩ S).card).sum : ℚ) : ℝ) := by
        rw [hscore, hScard]
        have hmul := mul_le_mul_of_nonneg_left hXdens (le_of_lt hαden_pos)
        have h1 : ((cubicToSwamp k r P inst).thresholdNum : ℝ) =
            ((cubicToSwamp k r P inst).thresholdDen : ℝ) *
              ((npAlphaDen k r P n m : ℝ) * (P.threshold n m inst.target : ℝ)) := by
          rw [← hthresh_eq, mul_div_cancel₀ _ (ne_of_gt hden_R)]
        rw [h1]
        have h2 := mul_le_mul_of_nonneg_left hmul (le_of_lt hden_R)
        linarith
      exact_mod_cast hineqR
    · rintro ⟨_, _, S, hSne, hSV, hineq⟩
      have hSlt : ∀ v ∈ S, v < n + ℓ := by
        intro v hv
        have := hSV v hv
        simp only [cubicToSwamp, hcb, ↓reduceIte, List.mem_range] at this
        exact this
      let XW : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦ u.val ∈ S
      let XS : Finset (Fin ℓ) := Finset.univ.filter fun s : Fin ℓ ↦ n + s.val ∈ S
      let X : Finset (Fin n ⊕ Fin ℓ) :=
        XW.map Function.Embedding.inl ∪ XS.map Function.Embedding.inr
      have hprojW_X : projW X = XW := by ext u; simp [X, projW_eq]
      have hprojS_X : projS X = XS := by ext s; simp [X, projS_eq]
      have hSeq : (projW X).image Fin.val ∪ (projS X).image (fun s ↦ n + s.val) = S := by
        rw [hprojW_X, hprojS_X]
        ext v
        simp only [Finset.mem_union, Finset.mem_image, XW, XS, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · rintro (⟨u, hu, rfl⟩ | ⟨s, hs, rfl⟩) <;> assumption
        · intro hv
          have hlt := hSlt v hv
          by_cases hvn : v < n
          · exact Or.inl ⟨⟨v, hvn⟩, hv, rfl⟩
          · exact Or.inr ⟨⟨v - n, by omega⟩, by simpa [Nat.add_sub_of_le (not_lt.mp hvn)] using hv,
              by dsimp only; omega⟩
      have hXcard : X.card = S.card := by
        have hdisj : Disjoint ((projW X).image Fin.val) ((projS X).image (fun s ↦ n + s.val)) := by
          rw [Finset.disjoint_left]
          intro v h1 h2
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨s, _, heq⟩ := Finset.mem_image.mp h2
          omega
        rw [← hSeq, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ Fin.val_injective,
          Finset.card_image_of_injective _ (fun _ _ h ↦ Fin.ext (by omega))]
        exact card_eq_projW_add_projS X
      have hXne : X.Nonempty := Finset.card_pos.mp (hXcard.symm ▸ hSne.card_pos)
      refine ⟨X, hXne, ?_⟩
      have hscore := cubicToSwamp_score_eq k r hr P inst hC X
      dsimp only at hscore
      rw [hSeq] at hscore
      have hineqR : ((cubicToSwamp k r P inst).thresholdNum : ℝ) * (X.card : ℝ) ≤
          ((cubicToSwamp k r P inst).thresholdDen : ℝ) *
            ((npAlphaDen k r P n m : ℝ) * (swampOfCubic k r hr P inst hC).score X) := by
        rw [← hscore, hXcard]
        exact_mod_cast hineq
      rw [SwampHypergraph.density_eq_div, le_div_iff₀ (Nat.cast_pos.mpr hXne.card_pos)]
      have h1 : ((cubicToSwamp k r P inst).thresholdNum : ℝ) =
          ((cubicToSwamp k r P inst).thresholdDen : ℝ) *
            ((npAlphaDen k r P n m : ℝ) * (P.threshold n m inst.target : ℝ)) := by
        rw [← hthresh_eq, mul_div_cancel₀ _ (ne_of_gt hden_R)]
      rw [h1] at hineqR
      have h2 : (npAlphaDen k r P n m : ℝ) * ((P.threshold n m inst.target : ℝ) * (X.card : ℝ)) ≤
          (npAlphaDen k r P n m : ℝ) * (swampOfCubic k r hr P inst hC).score X := by
        have hpos_prod := mul_pos hden_R hαden_pos
        nlinarith
      exact le_of_mul_le_mul_left h2 hαden_pos
  · have hcb : isCubicBool inst = false := Bool.eq_false_iff.mpr fun h ↦
      hC ((isCubicBool_eq_true_iff inst).mp h)
    constructor
    · intro hmem
      rw [mem_cubicIndependentSet_iff] at hmem
      exact False.elim (hC hmem.1)
    · intro hmem
      simp only [cubicToSwamp, hcb, Bool.false_eq_true, ↓reduceIte, swampNoInstance,
        mem_swampDecision_iff] at hmem
      omega

/-! ### Polynomial-time computability of `cubicToSwamp` -/

attribute [local irreducible] ComputableInPolyTime in
private theorem computableInPolyTime_descFactorial (c : ℕ) :
    ComputableInPolyTime (fun x : ℕ ↦ x.descFactorial c) encUnary encUnary := by
  induction c with
  | zero =>
    have h : (fun x : ℕ ↦ x.descFactorial 0) = fun _ ↦ 1 := by funext x; rfl
    rw [h]; exact ComputableInPolyTime.const 1
  | succ c ih =>
    have h : (fun x : ℕ ↦ x.descFactorial (c + 1)) =
        fun x ↦ (x - c) * x.descFactorial c := by
      funext x; exact Nat.descFactorial_succ x c
    rw [h]
    exact ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_sub' ComputableInPolyTime.id' (ComputableInPolyTime.const c)) ih

attribute [local irreducible] ComputableInPolyTime in
private theorem computableInPolyTime_isCubicBool :
    ComputableInPolyTime isCubicBool encCubicGraphInstance encBool := by
  unfold isCubicBool
  set encE := encList (encPair encUnary encUnary)
  have hN : ComputableInPolyTime CubicGraphInstance.numVerts encCubicGraphInstance encUnary :=
    CubicGraphInstance.computableInPolyTime_numVerts
  have hE : ComputableInPolyTime CubicGraphInstance.edges encCubicGraphInstance encE :=
    CubicGraphInstance.computableInPolyTime_edges
  have h4 : ComputableInPolyTime (fun inst : CubicGraphInstance ↦ decide (4 ≤ inst.numVerts))
      encCubicGraphInstance encBool :=
    ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 4) hN
  -- Check 2: edges.Nodup via zipIdx double filter.
  have hzip : ComputableInPolyTime (fun inst : CubicGraphInstance ↦ inst.edges.zipIdx)
      encCubicGraphInstance (encList (encPair (encPair encUnary encUnary) encUnary)) :=
    (ComputableInPolyTime.zipIdx (encPair encUnary encUnary)).comp hE
  have hnodup : ComputableInPolyTime
      (fun inst : CubicGraphInstance ↦
        (inst.edges.zipIdx.filter fun p ↦
          !(inst.edges.zipIdx.filter fun q ↦
            decide (p.2 < q.2 ∧ p.1.1 = q.1.1 ∧ p.1.2 = q.1.2)).isEmpty).isEmpty)
      encCubicGraphInstance encBool := by
    set encP := encPair (encPair encUnary encUnary) encUnary
    have hpred2 : ComputableInPolyTime
        (fun r : ((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ) ↦
          decide (r.1.2 < r.2.2 ∧ r.1.1.1 = r.2.1.1 ∧ r.1.1.2 = r.2.1.2))
        (encPair encP encP) encBool := by
      have hp2 : ComputableInPolyTime (fun r : ((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ) ↦ r.1.2)
          (encPair encP encP) encUnary := ComputableInPolyTime.id'.fst'.snd'
      have hq2 : ComputableInPolyTime (fun r : ((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ) ↦ r.2.2)
          (encPair encP encP) encUnary := ComputableInPolyTime.id'.snd'.snd'
      have hp11 : ComputableInPolyTime (fun r : ((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ) ↦ r.1.1.1)
          (encPair encP encP) encUnary := ComputableInPolyTime.id'.fst'.fst'.fst'
      have hq11 : ComputableInPolyTime (fun r : ((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ) ↦ r.2.1.1)
          (encPair encP encP) encUnary := ComputableInPolyTime.id'.snd'.fst'.fst'
      have hp12 : ComputableInPolyTime (fun r : ((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ) ↦ r.1.1.2)
          (encPair encP encP) encUnary := ComputableInPolyTime.id'.fst'.fst'.snd'
      have hq12 : ComputableInPolyTime (fun r : ((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ) ↦ r.2.1.2)
          (encPair encP encP) encUnary := ComputableInPolyTime.id'.snd'.fst'.snd'
      have c1 := ComputableInPolyTime.unary_lt' hp2 hq2
      have c2 := ComputableInPolyTime.decide_eq' hp11 hq11
      have c3 := ComputableInPolyTime.decide_eq' hp12 hq12
      have hall := ComputableInPolyTime.bool_and.comp
        (c1.pair (ComputableInPolyTime.bool_and.comp (c2.pair c3)))
      convert hall using 1; funext r; simp
    have hpred1 : ComputableInPolyTime
        (fun s : List ((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ) ↦
          !(s.1.filter fun q ↦ decide (s.2.2 < q.2 ∧ s.2.1.1 = q.1.1 ∧ s.2.1.2 = q.1.2)).isEmpty)
        (encPair (encList encP) encP) encBool := by
      have hs1 : ComputableInPolyTime (fun s : List ((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ) ↦ s.1)
          (encPair (encList encP) encP) (encList encP) := ComputableInPolyTime.id'.fst'
      have hs2 : ComputableInPolyTime (fun s : List ((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ) ↦ s.2)
          (encPair (encList encP) encP) encP := ComputableInPolyTime.id'.snd'
      exact ComputableInPolyTime.bool_not.comp
        ((ComputableInPolyTime.listIsEmpty' encP).comp
          (ComputableInPolyTime.filterWith hpred2 hs2 hs1))
    exact (ComputableInPolyTime.listIsEmpty' encP).comp
      (ComputableInPolyTime.filterWith hpred1 hzip hzip)
  -- Check 3: edges valid.
  have hvalid : ComputableInPolyTime
      (fun inst : CubicGraphInstance ↦
        (inst.edges.filter fun e ↦ !(decide (e.1 < e.2 ∧ e.2 < inst.numVerts))).isEmpty)
      encCubicGraphInstance encBool := by
    have hpred : ComputableInPolyTime
        (fun q : ℕ × (ℕ × ℕ) ↦ !(decide (q.2.1 < q.2.2 ∧ q.2.2 < q.1)))
        (encPair encUnary (encPair encUnary encUnary)) encBool := by
      have hq1 : ComputableInPolyTime (fun q : ℕ × (ℕ × ℕ) ↦ q.1)
          (encPair encUnary (encPair encUnary encUnary)) encUnary := ComputableInPolyTime.id'.fst'
      have hq21 : ComputableInPolyTime (fun q : ℕ × (ℕ × ℕ) ↦ q.2.1)
          (encPair encUnary (encPair encUnary encUnary)) encUnary :=
        ComputableInPolyTime.id'.snd'.fst'
      have hq22 : ComputableInPolyTime (fun q : ℕ × (ℕ × ℕ) ↦ q.2.2)
          (encPair encUnary (encPair encUnary encUnary)) encUnary :=
        ComputableInPolyTime.id'.snd'.snd'
      have h := ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.bool_and.comp
          ((ComputableInPolyTime.unary_lt' hq21 hq22).pair
            (ComputableInPolyTime.unary_lt' hq22 hq1)))
      convert h using 1; funext q; simp
    exact (ComputableInPolyTime.listIsEmpty' (encPair encUnary encUnary)).comp
      (ComputableInPolyTime.filterWith hpred hN hE)
  -- Check 4: every vertex has degree 3.
  have hdeg : ComputableInPolyTime
      (fun inst : CubicGraphInstance ↦
        ((List.range inst.numVerts).filter fun u ↦
          !(CubicGraphInstance.edgeDegree inst.edges u == 3)).isEmpty)
      encCubicGraphInstance encBool := by
    have hdeg_fn : ComputableInPolyTime
        (fun q : List (ℕ × ℕ) × ℕ ↦ CubicGraphInstance.edgeDegree q.1 q.2)
        (encPair encE encUnary) encUnary := by
      have hfn_eq : (fun q : List (ℕ × ℕ) × ℕ ↦ CubicGraphInstance.edgeDegree q.1 q.2) =
          fun q ↦ (q.1.filter fun e ↦ decide (e.1 = q.2 ∨ e.2 = q.2)).length := by
        funext q; exact CubicGraphInstance.edgeDegree_eq q.1 q.2
      rw [hfn_eq]
      have hpred : ComputableInPolyTime
          (fun r : ℕ × (ℕ × ℕ) ↦ decide (r.2.1 = r.1 ∨ r.2.2 = r.1))
          (encPair encUnary (encPair encUnary encUnary)) encBool := by
        have hr1 : ComputableInPolyTime (fun r : ℕ × (ℕ × ℕ) ↦ r.1)
            (encPair encUnary (encPair encUnary encUnary)) encUnary :=
          ComputableInPolyTime.id'.fst'
        have hr21 : ComputableInPolyTime (fun r : ℕ × (ℕ × ℕ) ↦ r.2.1)
            (encPair encUnary (encPair encUnary encUnary)) encUnary :=
          ComputableInPolyTime.id'.snd'.fst'
        have hr22 : ComputableInPolyTime (fun r : ℕ × (ℕ × ℕ) ↦ r.2.2)
            (encPair encUnary (encPair encUnary encUnary)) encUnary :=
          ComputableInPolyTime.id'.snd'.snd'
        have h := ComputableInPolyTime.bool_or.comp
          ((ComputableInPolyTime.decide_eq' hr21 hr1).pair
            (ComputableInPolyTime.decide_eq' hr22 hr1))
        convert h using 1; funext r; simp
      have hq1 : ComputableInPolyTime (fun q : List (ℕ × ℕ) × ℕ ↦ q.1)
          (encPair encE encUnary) encE := ComputableInPolyTime.id'.fst'
      have hq2 : ComputableInPolyTime (fun q : List (ℕ × ℕ) × ℕ ↦ q.2)
          (encPair encE encUnary) encUnary := ComputableInPolyTime.id'.snd'
      exact (ComputableInPolyTime.length_list (encPair encUnary encUnary)).comp
        (ComputableInPolyTime.filterWith hpred hq2 hq1)
    have hpred : ComputableInPolyTime
        (fun q : List (ℕ × ℕ) × ℕ ↦ !(CubicGraphInstance.edgeDegree q.1 q.2 == 3))
        (encPair encE encUnary) encBool :=
      ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.unary_beq hdeg_fn (ComputableInPolyTime.const 3))
    exact (ComputableInPolyTime.listIsEmpty' encUnary).comp
      (ComputableInPolyTime.filterWith hpred hE (ComputableInPolyTime.range.comp hN))
  have h12 := ComputableInPolyTime.bool_and.comp (h4.pair hnodup)
  have h123 := ComputableInPolyTime.bool_and.comp (h12.pair hvalid)
  exact ComputableInPolyTime.bool_and.comp (h123.pair hdeg)

attribute [local irreducible] ComputableInPolyTime in
theorem computableInPolyTime_cubicToSwamp (k : ℕ) (r : ℕ → ℚ) (P : NPHardParams k r) :
    ComputableInPolyTime (cubicToSwamp k r P) encCubicGraphInstance encSwampInstance := by
  unfold cubicToSwamp
  set encE := encList (encPair encUnary encUnary)
  set encEdgeU := encPair encUnary (encList encUnary)
  set encEdgeB := encPair encNat (encList encNat)
  have hN : ComputableInPolyTime CubicGraphInstance.numVerts encCubicGraphInstance encUnary :=
    CubicGraphInstance.computableInPolyTime_numVerts
  have hE : ComputableInPolyTime CubicGraphInstance.edges encCubicGraphInstance encE :=
    CubicGraphInstance.computableInPolyTime_edges
  have hT : ComputableInPolyTime CubicGraphInstance.target encCubicGraphInstance encUnary :=
    CubicGraphInstance.computableInPolyTime_target
  have hM : ComputableInPolyTime (fun inst : CubicGraphInstance ↦ inst.edges.length)
      encCubicGraphInstance encUnary :=
    (ComputableInPolyTime.length_list (encPair encUnary encUnary)).comp hE
  have hEll : ComputableInPolyTime
      (fun inst : CubicGraphInstance ↦ P.ell inst.numVerts inst.edges.length)
      encCubicGraphInstance encUnary := by
    have heq : (fun inst : CubicGraphInstance ↦ P.ell inst.numVerts inst.edges.length) =
        fun inst ↦ P.K * (inst.edges.length * (P.j - 1) +
          P.b * inst.numVerts * (P.i - 1)) := by
      funext inst; exact P.ell_eq _ _
    rw [heq]
    exact ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const P.K)
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' hM (ComputableInPolyTime.const (P.j - 1)))
        (ComputableInPolyTime.unary_mul'
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const P.b) hN)
          (ComputableInPolyTime.const (P.i - 1))))
  have hAlphaDen : ComputableInPolyTime
      (fun inst : CubicGraphInstance ↦ npAlphaDen k r P inst.numVerts inst.edges.length)
      encCubicGraphInstance encUnary := by
    unfold npAlphaDen
    have hsub1 := ComputableInPolyTime.unary_sub' hEll (ComputableInPolyTime.const 1)
    have hdf := (computableInPolyTime_descFactorial (P.i - 1)).comp hsub1
    have hdiv := (ComputableInPolyTime.unary_div_const (P.i - 1).factorial).comp hdf
    exact ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.const (P.beta.den * (r P.i).num.natAbs)) hdiv
  -- Vertices in binary encoding.
  have hVerts : ComputableInPolyTime
      (fun inst : CubicGraphInstance ↦ List.range (inst.numVerts +
        P.ell inst.numVerts inst.edges.length))
      encCubicGraphInstance (encList encNat) := by
    have h := (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
      (ComputableInPolyTime.range.comp (ComputableInPolyTime.unary_add' hN hEll))
    convert h using 1
    funext inst
    simp
  -- Convert a unary-encoded edge list to a binary-encoded edge list.
  have hCastEdge : ComputableInPolyTime (fun e : ℕ × List ℕ ↦ e) encEdgeU encEdgeB := by
    have h1 : ComputableInPolyTime (fun e : ℕ × List ℕ ↦ e.1) encEdgeU encNat :=
      ComputableInPolyTime.unary_to_binary.comp ComputableInPolyTime.id'.fst'
    have h2 : ComputableInPolyTime (fun e : ℕ × List ℕ ↦ e.2) encEdgeU (encList encNat) := by
      have h := (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
        (ComputableInPolyTime.id' (encIn := encEdgeU)).snd'
      convert h using 1
      funext e
      simp
    exact h1.pair h2
  -- E_1 edges in unary.
  have hE1U : ComputableInPolyTime
      (fun inst : CubicGraphInstance ↦ npE1Edges k r P inst.numVerts inst.edges.length)
      encCubicGraphInstance (encList encEdgeU) := by
    unfold npE1Edges
    have hinc := (computableInPolyTime_incTuples P.i).comp hEll
    have hfn : ComputableInPolyTime
        (fun q : ℕ × List ℕ ↦ (npAlphaNum k r P, q.2.map (q.1 + ·)))
        (encPair encUnary (encList encUnary)) encEdgeU := by
      have hq1 : ComputableInPolyTime (fun q : ℕ × List ℕ ↦ q.1)
          (encPair encUnary (encList encUnary)) encUnary := ComputableInPolyTime.id'.fst'
      have hq2 : ComputableInPolyTime (fun q : ℕ × List ℕ ↦ q.2)
          (encPair encUnary (encList encUnary)) (encList encUnary) := ComputableInPolyTime.id'.snd'
      have hadd : ComputableInPolyTime (fun r : ℕ × ℕ ↦ r.1 + r.2)
          (encPair encUnary encUnary) encUnary := ComputableInPolyTime.unary_add
      have hshift := ComputableInPolyTime.mapWith hadd hq1 hq2
      have hconst : ComputableInPolyTime (fun _ : ℕ × List ℕ ↦ npAlphaNum k r P)
          (encPair encUnary (encList encUnary)) encUnary :=
        ComputableInPolyTime.const (npAlphaNum k r P)
      exact hconst.pair hshift
    exact ComputableInPolyTime.mapWith hfn hN hinc
  -- E_2 \ E_2' edges in unary.
  have hE2AU : ComputableInPolyTime
      (fun inst : CubicGraphInstance ↦ npE2GraphEdges k r P inst)
      encCubicGraphInstance (encList encEdgeU) := by
    unfold npE2GraphEdges
    set encP := encPair (encPair encUnary encUnary) encUnary
    have hzip := (ComputableInPolyTime.zipIdx (encPair encUnary encUnary)).comp hE
    have hpar : ComputableInPolyTime
        (fun inst : CubicGraphInstance ↦ (inst.numVerts,
          npAlphaDen k r P inst.numVerts inst.edges.length))
        encCubicGraphInstance (encPair encUnary encUnary) := hN.pair hAlphaDen
    have houter : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × ((ℕ × ℕ) × ℕ) ↦
          (List.range P.K).map fun s ↦
            (q.1.2, q.2.1.1 :: q.2.1.2 ::
              (List.range (P.j - 1)).map fun t ↦ q.1.1 + (q.2.2 * P.K + s) * (P.j - 1) + t))
        (encPair (encPair encUnary encUnary) encP) (encList encEdgeU) := by
      set encQ := encPair (encPair encUnary encUnary) encP
      have hfnS : ComputableInPolyTime
          (fun r : ((ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) × ℕ ↦
            (r.1.1.2, r.1.2.1.1 :: r.1.2.1.2 ::
              (List.range (P.j - 1)).map fun t ↦
                r.1.1.1 + (r.1.2.2 * P.K + r.2) * (P.j - 1) + t))
          (encPair encQ encUnary) encEdgeU := by
        set encR := encPair encQ encUnary
        have hrd : ComputableInPolyTime (fun r : ((ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) × ℕ ↦ r.1.1.2)
            encR encUnary := ComputableInPolyTime.id'.fst'.fst'.snd'
        have hrn : ComputableInPolyTime (fun r : ((ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) × ℕ ↦ r.1.1.1)
            encR encUnary := ComputableInPolyTime.id'.fst'.fst'.fst'
        have hre1 : ComputableInPolyTime (fun r : ((ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) × ℕ ↦ r.1.2.1.1)
            encR encUnary := ComputableInPolyTime.id'.fst'.snd'.fst'.fst'
        have hre2 : ComputableInPolyTime (fun r : ((ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) × ℕ ↦ r.1.2.1.2)
            encR encUnary := ComputableInPolyTime.id'.fst'.snd'.fst'.snd'
        have hrei : ComputableInPolyTime (fun r : ((ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) × ℕ ↦ r.1.2.2)
            encR encUnary := ComputableInPolyTime.id'.fst'.snd'.snd'
        have hrs : ComputableInPolyTime (fun r : ((ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) × ℕ ↦ r.2)
            encR encUnary := ComputableInPolyTime.id'.snd'
        have hbase := ComputableInPolyTime.unary_add' hrn
          (ComputableInPolyTime.unary_mul'
            (ComputableInPolyTime.unary_add'
              (ComputableInPolyTime.unary_mul' hrei (ComputableInPolyTime.const P.K)) hrs)
            (ComputableInPolyTime.const (P.j - 1)))
        have htail := ComputableInPolyTime.mapWith ComputableInPolyTime.unary_add hbase
          (ComputableInPolyTime.const (List.range (P.j - 1)))
        have hc2 := (ComputableInPolyTime.cons encUnary).comp (hre2.pair htail)
        have hc1 := (ComputableInPolyTime.cons encUnary).comp (hre1.pair hc2)
        exact hrd.pair hc1
      exact ComputableInPolyTime.mapWith hfnS ComputableInPolyTime.id'
        (ComputableInPolyTime.const (List.range P.K))
    exact ComputableInPolyTime.flatMapWith houter hpar hzip
  -- E_2' edges in unary.
  have hE2BU : ComputableInPolyTime
      (fun inst : CubicGraphInstance ↦ npE2VertEdges k r P inst)
      encCubicGraphInstance (encList encEdgeU) := by
    unfold npE2VertEdges
    have hbase0 := ComputableInPolyTime.unary_add' hN
      (ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.unary_mul' hM (ComputableInPolyTime.const P.K))
        (ComputableInPolyTime.const (P.j - 1)))
    have hpar : ComputableInPolyTime
        (fun inst : CubicGraphInstance ↦
          (npAlphaDen k r P inst.numVerts inst.edges.length,
            inst.numVerts + inst.edges.length * P.K * (P.j - 1)))
        encCubicGraphInstance (encPair encUnary encUnary) := hAlphaDen.pair hbase0
    have houter : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × ℕ ↦
          (List.range (P.K * P.b)).map fun s ↦
            (q.1.1, q.2 ::
              (List.range (P.i - 1)).map fun t ↦
                q.1.2 + (q.2 * (P.K * P.b) + s) * (P.i - 1) + t))
        (encPair (encPair encUnary encUnary) encUnary) (encList encEdgeU) := by
      set encQ := encPair (encPair encUnary encUnary) encUnary
      have hfnS : ComputableInPolyTime
          (fun r : ((ℕ × ℕ) × ℕ) × ℕ ↦
            (r.1.1.1, r.1.2 ::
              (List.range (P.i - 1)).map fun t ↦
                r.1.1.2 + (r.1.2 * (P.K * P.b) + r.2) * (P.i - 1) + t))
          (encPair encQ encUnary) encEdgeU := by
        set encR := encPair encQ encUnary
        have hrd : ComputableInPolyTime (fun r : ((ℕ × ℕ) × ℕ) × ℕ ↦ r.1.1.1)
            encR encUnary := ComputableInPolyTime.id'.fst'.fst'.fst'
        have hrb : ComputableInPolyTime (fun r : ((ℕ × ℕ) × ℕ) × ℕ ↦ r.1.1.2)
            encR encUnary := ComputableInPolyTime.id'.fst'.fst'.snd'
        have hru : ComputableInPolyTime (fun r : ((ℕ × ℕ) × ℕ) × ℕ ↦ r.1.2)
            encR encUnary := ComputableInPolyTime.id'.fst'.snd'
        have hrs : ComputableInPolyTime (fun r : ((ℕ × ℕ) × ℕ) × ℕ ↦ r.2)
            encR encUnary := ComputableInPolyTime.id'.snd'
        have hbase := ComputableInPolyTime.unary_add' hrb
          (ComputableInPolyTime.unary_mul'
            (ComputableInPolyTime.unary_add'
              (ComputableInPolyTime.unary_mul' hru (ComputableInPolyTime.const (P.K * P.b))) hrs)
            (ComputableInPolyTime.const (P.i - 1)))
        have htail := ComputableInPolyTime.mapWith ComputableInPolyTime.unary_add hbase
          (ComputableInPolyTime.const (List.range (P.i - 1)))
        have hc := (ComputableInPolyTime.cons encUnary).comp (hru.pair htail)
        exact hrd.pair hc
      exact ComputableInPolyTime.mapWith hfnS ComputableInPolyTime.id'
        (ComputableInPolyTime.const (List.range (P.K * P.b)))
    exact ComputableInPolyTime.flatMapWith houter hpar (ComputableInPolyTime.range.comp hN)
  have hEdgesU := (ComputableInPolyTime.listAppend encEdgeU).comp
    (((ComputableInPolyTime.listAppend encEdgeU).comp (hE1U.pair hE2AU)).pair hE2BU)
  have hEdgesB : ComputableInPolyTime
      (fun inst : CubicGraphInstance ↦
        npE1Edges k r P inst.numVerts inst.edges.length ++
          npE2GraphEdges k r P inst ++ npE2VertEdges k r P inst)
      encCubicGraphInstance (encList encEdgeB) := by
    have h := (ComputableInPolyTime.map hCastEdge).comp hEdgesU
    convert h using 1
    funext inst
    simp
  -- Threshold numerator and denominator in binary encoding.
  have hThreshNum : ComputableInPolyTime
      (fun inst : CubicGraphInstance ↦
        npThreshNum k r P inst.numVerts inst.edges.length inst.target)
      encCubicGraphInstance encNat := by
    unfold npThreshNum
    let d1 := P.beta.den
    let d2 := (r (P.i - 1)).den
    let d3 := (r (P.j - 1)).den
    let d4 := P.stepGain.den
    let cβ := P.beta.num.natAbs * (d2 * d3 * d4)
    let cn := P.K * P.b * (r (P.i - 1)).num.natAbs * (d1 * d3 * d4)
    let cm := P.K * (r (P.j - 1)).num.natAbs * (d1 * d2 * d4)
    let ct := P.stepGain.num.natAbs * (d1 * d2 * d3)
    have hsum := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const cβ) hEll)
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const cn) hN))
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const cm) hM))
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const ct) hT)
    exact ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_mul' hAlphaDen hsum)
  have hThreshDen : ComputableInPolyTime
      (fun inst : CubicGraphInstance ↦
        npThreshDen k r P inst.numVerts inst.edges.length inst.target)
      encCubicGraphInstance encNat := by
    unfold npThreshDen
    exact ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.const (npThreshCommonDen k r P))
        (ComputableInPolyTime.unary_add' hEll hT))
  have hGood := SwampInstance.computableInPolyTime_mk hVerts hEdgesB hThreshNum hThreshDen
  exact ComputableInPolyTime.ite' computableInPolyTime_isCubicBool hGood
    (ComputableInPolyTime.const swampNoInstance)

/-! ### Theorem `prop:nphard` and Section 3 Complete Complexity Dichotomy -/

/-- **Theorem `prop:nphard`** (`main.tex:700–704`, Appendix A): if a monotonic rational reward
function `r` on `{0, ..., k}` satisfies `r(i) / i > r(1)` for some `1 ≤ i ≤ k` and
`2 r(j) > r(j - 1) + r(j + 1)` for some `1 ≤ j` with `j + 1 ≤ k`, then `SwampDecision k r` is
NP-hard, proved unconditionally under standard Lean axioms via 3-regular Independent Set. -/
theorem swampDecision_npHard (k : ℕ) (r : ℕ → ℚ) (hr : IsMonotoneRewardQ k r)
    (hi : ∃ i, 1 ≤ i ∧ i ≤ k ∧ r 1 < r i / (i : ℚ))
    (hj : ∃ j, 1 ≤ j ∧ j + 1 ≤ k ∧ r (j - 1) + r (j + 1) < 2 * r j) :
    NPHard encSwampInstance (SwampDecision k r) := by
  obtain ⟨P⟩ := exists_npHardParams hi hj
  exact cubicIndependentSet_npHard.trans
    ⟨cubicToSwamp k r P, computableInPolyTime_cubicToSwamp k r P,
      cubicToSwamp_mem_iff k r hr P⟩

/-- **Complete Complexity Dichotomy for `SWAMP(r)`** (Section 3, Theorems `thr:corner`,
`thr:poly`, and `prop:nphard`): for EVERY monotonic rational reward function `r` on `{0, ..., k}`,
the decision problem `SwampDecision k r` is either in `P` or NP-hard. -/
theorem swampDecision_dichotomy (k : ℕ) (r : ℕ → ℚ) (hr : IsMonotoneRewardQ k r) :
    SwampDecision k r ∈ P encSwampInstance ∨
      NPHard encSwampInstance (SwampDecision k r) := by
  by_cases hcorner : ∀ i, 1 ≤ i → i ≤ k → r i / (i : ℚ) ≤ r 1
  · exact Or.inl (swampDecision_mem_P_of_corner hr hcorner)
  · by_cases hconv : IsConvexRewardQ k r
    · exact Or.inl (swampDecision_mem_P_of_convex hr hconv)
    · right
      have hi : ∃ i, 1 ≤ i ∧ i ≤ k ∧ r 1 < r i / (i : ℚ) := by
        push Not at hcorner
        exact hcorner
      have hj : ∃ j, 1 ≤ j ∧ j + 1 ≤ k ∧ r (j - 1) + r (j + 1) < 2 * r j := by
        by_contra hno
        push Not at hno
        apply hconv
        refine ⟨fun j hj1 hjk ↦ ?_⟩
        have := hno j hj1 hjk
        linarith
      exact swampDecision_npHard k r hr hi hj

end Papers.arxiv_2506_12998
