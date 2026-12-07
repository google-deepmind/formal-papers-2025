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

public import Papers.arxiv_2510_16454.OnlineAlpha
public import Papers.arxiv_2510_16454.DequeHull
public import CslibFrontier.DataStructure.StateTransition.Amortized

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online $O(n \log n)$ Amortized Computation of $\delta(w)$ (Section 5.3)

This module formalizes Section 5.3 (`main.tex:333-455`) of Kucherov and Nekrich
(`arXiv:2510.16454`):

* A counterexample (`op2_literal_main_tex_387_false`) showing that the literal description of
  Operation (ii) at `main.tex:387` (inserting `(R_i, c[R_{i-1}])` without popping `(R_{i-1}, ν)`,
  without shifting by `Δ`, and without updating `val`/`maxval`) violates both Invariant 1
  (`inv1`), Invariant 2 (`inv2`), and Lemma `lemma:invar` on the 3-character word `abb`
  (`[0, 1, 1] : List (Fin 2)`), and violates Theorem `thm:brewer`'s strict extremity precondition on
  `abbc` (`[0, 1, 1, 2]`).
* The sharp repaired Section 5.3 algorithm (`AmortizedState α`), noting that whenever Operation (ii)
  occurs ($\alpha_i = R_{i-1} + 1$), Lemma 3 forces $\alpha_{i-1} = R_{i-1}$, so popping the unique
  active point $(R_{i-1}, \nu)$, recording `val[R_{i-1}]`/`maxval[R_{i-1}]`, and pushing
  $(R_i, \nu)$ preserves both invariants in $O(1)$ worst-case time.
* Repaired **Lemma `lemma:invar`** (`lemma_invar_maintained`) and **Lemma `lemma:invar2`**
  (`lemma_invar2_maintained`).
* **Theorem `theor:runtime`** (`theorem_runtime_amortized` via `Cslib.DataStructure.Amortized` with
  potential $\Phi(w) = 8202 \cdot \alpha(w)$, and `theorem_runtime_total` establishing the
  $O(n \log n)$ total atomic-step bound over any online word of length $n$).

## Main definitions

* `Papers.«arxiv-2510.16454».AmortizedState`: online state combining `OnlineAlphaState α`,
  `DequeHull`, active shift `delta`, prefix arrays `cArr`/`valArr`/`maxvalArr`, and `storedY`.
* `Papers.«arxiv-2510.16454».AmortizedState.Invariant1`,
  `Papers.«arxiv-2510.16454».AmortizedState.Invariant2`: Invariants 1 (`inv1`) and 2 (`inv2`).
* `Papers.«arxiv-2510.16454».OnlineDeltaOp`, `onlineDeltaSpec`, `amortizedDeltaExec`,
  `amortizedDeltaImpl`: `Cslib` state-transition specification and amortized implementation.

## Main results

* `Papers.«arxiv-2510.16454».op2_literal_main_tex_387_false`: counterexample disproving literal
  Op (ii)
  at `main.tex:387`.
* `Papers.«arxiv-2510.16454».lemma_invar_maintained`: Lemma `lemma:invar` (Invariant 1).
* `Papers.«arxiv-2510.16454».lemma_invar2_maintained`: Lemma `lemma:invar2` (Invariant 2).
* `Papers.«arxiv-2510.16454».theorem_runtime_amortized`: `Cslib.DataStructure.Amortized`
  $O(\log n)$ amortized per-character certificate.
* `Papers.«arxiv-2510.16454».theorem_runtime_total`: Theorem `theor:runtime` ($O(n \log n)$ total
  atomic steps for any online word of length $n$).
-/

namespace Papers.arxiv_2510_16454

open Cslib.DataStructure

public section

variable {α : Type*}

/-! ### Counterexample to Literal Operation (ii) at `main.tex:387` -/

/-- Exact abstract state tracked by the Section 5.3 algorithm (`hull`, `delta`, `alphaCur`, `rCur`,
`val`, `maxval`). -/
structure LiteralSec53State where
  /-- Current active-interval point list stored in the convex hull structure. -/
  hull : List (ℤ × ℤ)
  /-- Cumulative active-shift offset $\Delta$. -/
  delta : ℤ
  /-- Current active-interval left endpoint $\alpha_i$. -/
  alphaCur : ℕ
  /-- Current right border $R_i$. -/
  rCur : ℕ
  /-- Recorded prefix ratios `val[k]`. -/
  val : ℕ → ℚ
  /-- Recorded prefix maximum ratios `maxval[k]`. -/
  maxval : ℕ → ℚ

/-- Initial state after reading the first character (`main.tex:385`): `α_1 = R_1 = 1`, `c[1] = 1`,
`Δ = 0`, `val[1] = 1`, `maxval[1] = 1`, hull = `[(1, 1)]`. -/
@[expose] def literalInit : LiteralSec53State :=
  { hull := [(1, 1)]
    delta := 0
    alphaCur := 1
    rCur := 1
    val := fun k => if k = 1 then 1 else 0
    maxval := fun k => if k = 1 then 1 else 0 }

/-- Literal Section 5.3 step from `main.tex:387` under reading A (inserting `(R_i, c[R_{i-1}])`
verbatim in Op (ii)) or reading B (inserting `(R_i, ν)` without popping `(R_{i-1}, ν)` or updating
`val`/`maxval`). -/
@[expose] def literalStep (subtractDeltaInOp2 : Bool) (cNew : ℕ → ℕ) (aNew : ℕ)
    (s : LiteralSec53State) : LiteralSec53State :=
  if aNew = s.rCur + 1 then
    let rNew := s.rCur + 1
    let yIns : ℤ :=
      if subtractDeltaInOp2 then
        (s.hull.getLastD (0, 0)).2
      else
        ((s.hull.getLastD (0, 0)).2 + s.delta)
    { s with
      hull := s.hull ++ [((rNew : ℤ), yIns)]
      alphaCur := aNew
      rCur := rNew }
  else if aNew = s.alphaCur + 1 then
    let cOld := (s.hull.headD (0, 0)).2 + s.delta
    let v : ℚ := (cOld : ℚ) / (s.alphaCur : ℚ)
    let mv : ℚ := max v (s.maxval (s.alphaCur - 1))
    { hull := s.hull.tail
      delta := s.delta + 1
      alphaCur := aNew
      rCur := s.rCur
      val := fun k => if k = s.alphaCur then v else s.val k
      maxval := fun k => if k = s.alphaCur then mv else s.maxval k }
  else
    let delta' := s.delta + 1
    let added := ((List.range' aNew (s.alphaCur - aNew)).map fun (k : ℕ) =>
      ((k : ℤ), (cNew k : ℤ) - delta'))
    { s with
      hull := added ++ s.hull
      delta := delta'
      alphaCur := aNew }

/-- **Counterexample to Literal Operation (ii) (`main.tex:387`)**:
On the 3-character word `w = [0, 1, 1]` (`abb`) over `Fin 2`, starting from `literalInit` after
`[0]`, taking step 2 (`[0, 1]`, pullback `α_2 = 1`, `Δ = 1`), and taking step 3 (`[0, 1, 1]`,
Op (ii) with `α_3 = 2 = R_2 + 1`):
1. Under reading A (`subtractDeltaInOp2 = false`, literally inserting `(R_i, c[R_{i-1}]) = (2, 2)`),
   `lemma:invar` fails (`2 + Δ = 3 ≠ 2 = c[2]`), `inv1` fails (extraneous point `(1, 1)` outside
   `[2..2]`), and `inv2` fails (`val(1) = 1 ≠ 2 = c[1]/1`).
2. Under reading B (`subtractDeltaInOp2 = true`, inserting `(R_i, ν) = (2, 1)` without popping
   `(1, 1)` or updating `val`/`maxval`), `inv1` still fails (`(1, 1)` remains in the hull outside
   `[2..2]`), `inv2` still fails (`val(1) = 1 ≠ 2 = c[1]/1`), and on the next character
   `[0, 1, 1, 2]` (pullback `α_4 = 1 ≤ α_3 = 2`) the inserted `x`-coordinate `1` is not strictly
   less than the current minimum `x`-coordinate `1` of the hull (violating Theorem `thm:brewer`
   and producing duplicate `x = 1`). -/
theorem op2_literal_main_tex_387_false :
    let w1 : List (Fin 3) := [0]
    let w2 : List (Fin 3) := [0, 1]
    let w3 : List (Fin 3) := [0, 1, 1]
    let w4 : List (Fin 3) := [0, 1, 1, 2]
    alpha w1 = 1 ∧ rightBorder w1 = 1 ∧
    alpha w2 = 1 ∧ rightBorder w2 = 1 ∧
    alpha w3 = 2 ∧ rightBorder w3 = 2 ∧
    alpha w4 = 1 ∧
    (let s2A := literalStep false (substrCount w2) (alpha w2) literalInit
     let s3A := literalStep false (substrCount w3) (alpha w3) s2A
     (∃ p ∈ s3A.hull, p.1 = 2 ∧ p.2 + s3A.delta ≠ (substrCount w3 2 : ℤ)) ∧
     (∃ p ∈ s3A.hull, p.1 < (alpha w3 : ℤ)) ∧
     s3A.val 1 ≠ (substrCount w3 1 : ℚ) / 1) ∧
    (let s2B := literalStep true (substrCount w2) (alpha w2) literalInit
     let s3B := literalStep true (substrCount w3) (alpha w3) s2B
     let s4B := literalStep true (substrCount w4) (alpha w4) s3B
     (∃ p ∈ s3B.hull, p.1 < (alpha w3 : ℤ)) ∧
     s3B.val 1 ≠ (substrCount w3 1 : ℚ) / 1 ∧
     ¬ s4B.hull.Pairwise (fun a b => a.1 < b.1)) := by
  have ha1 : alpha ([0] : List (Fin 3)) = 1 := by decide
  have hr1 : rightBorder ([0] : List (Fin 3)) = 1 := by decide
  have ha2 : alpha ([0, 1] : List (Fin 3)) = 1 := by decide
  have hr2 : rightBorder ([0, 1] : List (Fin 3)) = 1 := by decide
  have ha3 : alpha ([0, 1, 1] : List (Fin 3)) = 2 := by decide
  have hr3 : rightBorder ([0, 1, 1] : List (Fin 3)) = 2 := by decide
  have ha4 : alpha ([0, 1, 1, 2] : List (Fin 3)) = 1 := by decide
  have hc31 : substrCount ([0, 1, 1] : List (Fin 3)) 1 = 2 := by decide
  have hc32 : substrCount ([0, 1, 1] : List (Fin 3)) 2 = 2 := by decide
  refine ⟨ha1, hr1, ha2, hr2, ha3, hr3, ha4, ?_, ?_⟩
  · dsimp only
    rw [ha2, ha3, hc31, hc32]
    refine ⟨⟨(2, 2), by simp [literalStep, literalInit], rfl, by simp [literalStep, literalInit]⟩,
      ⟨(1, 1), by simp [literalStep, literalInit], by norm_num⟩,
      by simp [literalStep, literalInit]⟩
  · dsimp only
    rw [ha2, ha3, ha4, hc31]
    refine ⟨⟨(1, 1), by simp [literalStep, literalInit], by norm_num⟩,
      by simp [literalStep, literalInit], ?_⟩
    simp [literalStep, literalInit]

/-! ### Helper Lemmas on `normSubstrComplexity`, Active Interval, and Pullback Loop -/

/-- Exact characterization of `normSubstrComplexity w` as the maximum of `c_w[k] / k` over the
truncated interval `[1..R(w)]`. -/
lemma normSubstrComplexity_eq_of_bounds [DecidableEq α] {w : List α} (hw : 1 ≤ w.length)
    {q : ℚ}
    (hle : ∀ k, 1 ≤ k → k ≤ rightBorder w → (substrCount w k : ℚ) / (k : ℚ) ≤ q)
    (hge : (q : ℝ) ≤ normSubstrComplexity w) :
    (q : ℝ) = normSubstrComplexity w := by
  obtain ⟨kStar, hkStar⟩ := exists_isMaxComplexityLen hw
  obtain ⟨hk1, hkL⟩ := corollary_maxComplexityLen_le_leftBorder hkStar
  have hkR : kStar ≤ rightBorder w := le_trans hkL (leftBorder_le_rightBorder w)
  have h1 : (substrCount w kStar : ℚ) / (kStar : ℚ) ≤ q := hle kStar hk1 hkR
  have h1R : (((substrCount w kStar : ℚ) / (kStar : ℚ) : ℚ) : ℝ) ≤ (q : ℝ) :=
    Rat.cast_le.mpr h1
  push_cast at h1R
  rw [hkStar.2.2] at h1R
  exact le_antisymm hge h1R

/-- Pullback insertion loop: inserts `n` points `k = topK - 1, topK - 2, ..., topK - n` onto the
front of `hull` with `y`-coordinate `(cArr.getD k 0 : ℤ) - deltaOld`, updating `storedY` in $O(1)$
per point. Returns `(hull', storedY', steps)`. -/
@[expose] def pullbackLoop : ℕ → ℕ → DequeHull → Array ℤ → Array ℕ → ℤ →
    DequeHull × Array ℤ × ℕ
  | 0, _, hull, storedY, _, _ => (hull, storedY, 0)
  | n + 1, topK, hull, storedY, cArr, deltaOld =>
    let k := topK - 1
    let nu : ℤ := (cArr.getD k 0 : ℤ) - deltaOld
    let (hull1, st1) := hull.pushFront ((k : ℤ), nu)
    let storedY1 := storedY.set! k nu
    let (hull2, storedY2, st2) := pullbackLoop n k hull1 storedY1 cArr deltaOld
    (hull2, storedY2, st1 + 2 + st2)

private lemma range'_succ_left (a n : ℕ) :
    List.range' a (n + 1) = a :: List.range' (a + 1) n := rfl

private lemma pullbackLoop_spec :
    ∀ (n topK : ℕ) (hull : DequeHull) (storedY : Array ℤ) (cArr : Array ℕ)
      (deltaOld : ℤ) (rCur : ℕ) (cNext : ℕ → ℕ),
      n ≤ topK →
      1 ≤ topK - n →
      topK ≤ rCur + 1 →
      storedY.size = rCur + 1 →
      hull.Valid →
      hull.toList = (List.range' topK (rCur + 1 - topK)).map
        (fun (k : ℕ) => ((k : ℤ), (cNext k : ℤ) - (deltaOld + 1))) →
      (∀ k, topK ≤ k → k ≤ rCur → storedY.getD k 0 = (cNext k : ℤ) - (deltaOld + 1)) →
      (∀ k, topK - n ≤ k → k < topK → cArr.getD k 0 + 1 = cNext k) →
      let (hull', storedY', st) := pullbackLoop n topK hull storedY cArr deltaOld
      hull'.Valid ∧
      hull'.toList = (List.range' (topK - n) (rCur + 1 - (topK - n))).map
        (fun (k : ℕ) => ((k : ℤ), (cNext k : ℤ) - (deltaOld + 1))) ∧
      storedY'.size = rCur + 1 ∧
      (∀ k, topK - n ≤ k → k ≤ rCur → storedY'.getD k 0 = (cNext k : ℤ) - (deltaOld + 1)) ∧
      st ≤ 8202 * n
  | 0, topK, hull, storedY, cArr, deltaOld, rCur, cNext,
      _, _, _, hsz, hV, htl, hstY, _ => by
    simp only [pullbackLoop, Nat.sub_zero, Nat.mul_zero]
    exact ⟨hV, htl, hsz, hstY, le_rfl⟩
  | n + 1, topK, hull, storedY, cArr, deltaOld, rCur, cNext,
      hnle, hpos, htopR, hsz, hV, htl, hstY, hcArr => by
    dsimp only [pullbackLoop]
    set k := topK - 1
    set nu : ℤ := (cArr.getD k 0 : ℤ) - deltaOld
    have hk_eq : k + 1 = topK := by omega
    have hnu_eq : nu = (cNext k : ℤ) - (deltaOld + 1) := by
      have hck : cArr.getD k 0 + 1 = cNext k := hcArr k (by omega) (by omega)
      simp only [nu]
      have : (cArr.getD k 0 : ℤ) + 1 = (cNext k : ℤ) := by exact_mod_cast hck
      linarith
    have hlt_all : ∀ r ∈ hull.toList, (k : ℤ) < r.1 := by
      intro r hr
      rw [htl, List.mem_map] at hr
      rcases hr with ⟨j, hj, rfl⟩
      rw [List.mem_range'] at hj
      dsimp only
      exact_mod_cast (by omega : k < j)
    have hpf := DequeHull.pushFront_spec hV ((k : ℤ), nu) hlt_all
    rcases hpf_eq : hull.pushFront ((k : ℤ), nu) with ⟨hull1, st1⟩
    rw [hpf_eq] at hpf; dsimp only at hpf ⊢
    rcases hpf with ⟨hV1, htl1, hst1⟩
    set storedY1 := storedY.set! k nu
    have hsz1 : storedY1.size = rCur + 1 := by simp [storedY1, hsz]
    have htl1' : hull1.toList = (List.range' k (rCur + 1 - k)).map
        (fun (j : ℕ) => ((j : ℤ), (cNext j : ℤ) - (deltaOld + 1))) := by
      have hsub : rCur + 1 - k = (rCur + 1 - topK) + 1 := by omega
      rw [hsub, range'_succ_left, List.map_cons, hk_eq, ← htl, ← hnu_eq, htl1]
    have hstY1 : ∀ j, k ≤ j → j ≤ rCur → storedY1.getD j 0 = (cNext j : ℤ) - (deltaOld + 1) := by
      intro j hj1 hj2
      simp only [storedY1, Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds,
        Array.getElem?_setIfInBounds]
      by_cases hjk : j = k
      · subst hjk
        have hklt : k < storedY.size := by omega
        simp [hklt, hnu_eq]
      · simp only [Ne.symm hjk, ↓reduceIte]
        have := hstY j (by omega) hj2
        simpa only [Array.getD_eq_getD_getElem?] using this
    have ih := pullbackLoop_spec n k hull1 storedY1 cArr deltaOld rCur cNext
      (by omega) (by omega) (by omega) hsz1 hV1 htl1' hstY1
      (fun j hj1 hj2 => hcArr j (by omega) (by omega))
    rcases hrec : pullbackLoop n k hull1 storedY1 cArr deltaOld with ⟨hull2, storedY2, st2⟩
    rw [hrec] at ih; dsimp only at ih ⊢
    have hsub_kn : k - n = topK - (n + 1) := by omega
    rw [hsub_kn] at ih
    exact ⟨ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, by omega⟩

/-! ### Repaired Section 5.3 Online Data Structure (`AmortizedState`) -/

/-- Repaired Section 5.3 online state maintaining $\delta(w[1..i])$ in $O(\log n)$ amortized time
per character ($O(n \log n)$ total). -/
structure AmortizedState (α : Type*) where
  /-- Worst-case $O(\log n)$ online $\alpha_i$ tracker. -/
  alphaState : OnlineAlphaState α
  /-- Convex-hull deque (`DequeHull`) storing the vertical $\Delta$-shift of $[\alpha..R]$. -/
  hull : DequeHull
  /-- Active vertical shift offset $\Delta$. -/
  delta : ℤ
  /-- Current active-interval left endpoint $\alpha(w)$. -/
  alphaCur : ℕ
  /-- Current right border $R(w)$. -/
  rCur : ℕ
  /-- Prefix substring counts `cArr[k] = c_w[k]` for `1 ≤ k < α(w)`. -/
  cArr : Array ℕ
  /-- Prefix ratios `valArr[k] = c_w[k] / k` for `1 ≤ k < α(w)`. -/
  valArr : Array ℚ
  /-- Prefix maximum ratios `maxvalArr[k] = max_{1 ≤ j ≤ k} val[j]` for `1 ≤ k < α(w)`. -/
  maxvalArr : Array ℚ
  /-- Stored shifted $y$-coordinates `storedY[k] = c_w[k] - Δ` for `α(w) ≤ k ≤ R(w)`. -/
  storedY : Array ℤ
  /-- Length $|w|$ of the processed prefix. -/
  len : ℕ

namespace AmortizedState

/-- Initial state for the empty word `[]`. -/
@[expose] def init {α : Type*} : AmortizedState α :=
  { alphaState := OnlineAlphaState.init
    hull := DequeHull.empty
    delta := 0
    alphaCur := 0
    rCur := 0
    cArr := #[0]
    valArr := #[0]
    maxvalArr := #[0]
    storedY := #[0]
    len := 0 }

/-- Online character-append transition of the repaired Section 5.3 algorithm. Returns
`(nextState, δ(w ++ [c]), steps)`. -/
def step [LinearOrder α] (s : AmortizedState α) (c : α) :
    AmortizedState α × ℚ × ℕ :=
  let (alphaState', aNew, stAlpha) := s.alphaState.step c
  if s.len == 0 then
    let (hull1, stPush) := DequeHull.empty.pushBack (1, 1)
    ({ alphaState := alphaState'
       hull := hull1
       delta := 0
       alphaCur := 1
       rCur := 1
       cArr := #[0, 1]
       valArr := #[0, 1]
       maxvalArr := #[0, 1]
       storedY := #[0, 1]
       len := 1 }, (1 : ℚ), stAlpha + stPush + 10)
  else
    let (hull', delta', rCur', cArr', valArr', maxvalArr', storedY', stUpd) :=
      if aNew == s.rCur + 1 then
        -- Repaired Operation (ii): `α_{i-1} = R_{i-1}`, pop `(R_{i-1}, ν)`, record prefix entry,
        -- push `(R_i, ν)` with unchanged `Δ`.
        let nu := s.storedY.getD s.rCur 0
        let cLast : ℕ := (nu + s.delta).toNat
        let v : ℚ := (cLast : ℚ) / (s.rCur : ℚ)
        let mv : ℚ := max v (s.maxvalArr.getD (s.rCur - 1) 0)
        let cArr1 := (s.cArr.set! s.rCur cLast).push cLast
        let valArr1 := (s.valArr.set! s.rCur v).push 0
        let maxvalArr1 := (s.maxvalArr.set! s.rCur mv).push 0
        let storedY1 := s.storedY.push nu
        let (hull1, stPop) := s.hull.popBack
        let (hull2, stPush) := hull1.pushBack (((s.rCur + 1 : ℕ) : ℤ), nu)
        (hull2, s.delta, s.rCur + 1, cArr1, valArr1, maxvalArr1, storedY1, stPop + stPush + 12)
      else if aNew == s.alphaCur + 1 then
        -- Operation (i) forward step: pop leftmost `(α_{i-1}, ν)`, record prefix entry,
        -- `Δ ← Δ + 1`.
        let nu := s.storedY.getD s.alphaCur 0
        let cOld : ℕ := (nu + s.delta).toNat
        let v : ℚ := (cOld : ℚ) / (s.alphaCur : ℚ)
        let mv : ℚ := max v (s.maxvalArr.getD (s.alphaCur - 1) 0)
        let cArr1 := s.cArr.set! s.alphaCur cOld
        let valArr1 := s.valArr.set! s.alphaCur v
        let maxvalArr1 := s.maxvalArr.set! s.alphaCur mv
        let (hull1, stPop) := s.hull.popFront
        (hull1, s.delta + 1, s.rCur, cArr1, valArr1, maxvalArr1, s.storedY, stPop + 10)
      else
        -- Operation (i) pullback step (`aNew ≤ s.alphaCur`): `Δ ← Δ + 1`, push `α_{i-1}-1 .. α_i`.
        let (hull1, storedY1, stLoop) :=
          pullbackLoop (s.alphaCur - aNew) s.alphaCur s.hull s.storedY s.cArr s.delta
        (hull1, s.delta + 1, s.rCur, s.cArr, s.valArr, s.maxvalArr, storedY1, stLoop + 6)
    let (tanOpt, stTan) := hull'.tangent (0, -delta')
    let tanRatio : ℚ :=
      match tanOpt with
      | none => 0
      | some (kx, ny) => ((ny + delta' : ℤ) : ℚ) / (kx : ℚ)
    let ansQ : ℚ := max (maxvalArr'.getD (aNew - 1) 0) tanRatio
    ({ alphaState := alphaState'
       hull := hull'
       delta := delta'
       alphaCur := aNew
       rCur := rCur'
       cArr := cArr'
       valArr := valArr'
       maxvalArr := maxvalArr'
       storedY := storedY'
       len := s.len + 1 }, ansQ, stAlpha + stUpd + stTan + 10)

/-- **Invariant 1 (`inv1`, `main.tex:375`)**: for a non-empty word `w`, the convex hull deque
`s.hull` is valid and stores exactly the shifted active-interval points
`{(k, c_w[k] - Δ) | α(w) ≤ k ≤ R(w)}` in increasing order of `k`. -/
@[expose] def Invariant1 [DecidableEq α] (w : List α) (s : AmortizedState α) : Prop :=
  1 ≤ w.length →
  s.hull.Valid ∧
  s.hull.toList = (List.range' (alpha w) (rightBorder w + 1 - alpha w)).map
    (fun (k : ℕ) => ((k : ℤ), (substrCount w k : ℤ) - s.delta))

/-- **Invariant 2 (`inv2`, `main.tex:381`)**: for a non-empty word `w`, the prefix arrays
`valArr` and `maxvalArr` store exact `c_w[k] / k` and prefix maxima for all `1 ≤ k < α(w)`
(with `maxvalArr[0] = 0`). -/
@[expose] def Invariant2 [DecidableEq α] (w : List α) (s : AmortizedState α) : Prop :=
  s.maxvalArr.getD 0 0 = 0 ∧
  ∀ k, 1 ≤ k → k < alpha w →
    s.valArr.getD k 0 = (substrCount w k : ℚ) / (k : ℚ) ∧
    (∀ j, 1 ≤ j → j ≤ k → (substrCount w j : ℚ) / (j : ℚ) ≤ s.maxvalArr.getD k 0) ∧
    (∃ j, 1 ≤ j ∧ j ≤ k ∧ (substrCount w j : ℚ) / (j : ℚ) = s.maxvalArr.getD k 0)

/-- Full inductive invariant of `AmortizedState α` for any word `w` (empty or non-empty). -/
def Inv [LinearOrder α] (w : List α) (s : AmortizedState α) : Prop :=
  s.alphaState.Inv w ∧
  s.len = w.length ∧
  Invariant1 w s ∧
  Invariant2 w s ∧
  (w = [] →
    s.alphaCur = 0 ∧ s.rCur = 0 ∧ s.delta = 0 ∧
    s.cArr.size = 1 ∧ s.valArr.size = 1 ∧ s.maxvalArr.size = 1 ∧ s.storedY.size = 1) ∧
  (1 ≤ w.length →
    s.alphaCur = alpha w ∧
    s.rCur = rightBorder w ∧
    s.cArr.size = rightBorder w + 1 ∧
    s.valArr.size = rightBorder w + 1 ∧
    s.maxvalArr.size = rightBorder w + 1 ∧
    s.storedY.size = rightBorder w + 1 ∧
    (∀ k, 1 ≤ k → k < alpha w → s.cArr.getD k 0 = substrCount w k) ∧
    (∀ k, alpha w ≤ k → k ≤ rightBorder w →
      s.storedY.getD k 0 = (substrCount w k : ℤ) - s.delta))

/-- Initial state `init` satisfies `Inv []`. -/
theorem init_inv [LinearOrder α] : Inv ([] : List α) (init (α := α)) := by
  refine ⟨OnlineAlphaState.init_inv, rfl, fun hw => by simp at hw,
    ⟨by simp [init], fun k hk1 hka => by simp [alpha_nil] at hka⟩,
    fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    fun hw => by simp at hw⟩

/-- Exactness of the tangent + prefix maximum query on a state satisfying `Invariant1` and
`Invariant2` for a non-empty word `w`. -/
private lemma query_delta_exact [DecidableEq α] {w : List α} (hw : 1 ≤ w.length)
    {hull : DequeHull} {delta : ℤ} {maxvalArr : Array ℚ}
    (hV : hull.Valid)
    (htl : hull.toList = (List.range' (alpha w) (rightBorder w + 1 - alpha w)).map
      (fun (k : ℕ) => ((k : ℤ), (substrCount w k : ℤ) - delta)))
    (hmv0 : maxvalArr.getD 0 0 = 0)
    (hmv : ∀ k, 1 ≤ k → k < alpha w →
      (∀ j, 1 ≤ j → j ≤ k → (substrCount w j : ℚ) / (j : ℚ) ≤ maxvalArr.getD k 0) ∧
      (∃ j, 1 ≤ j ∧ j ≤ k ∧ (substrCount w j : ℚ) / (j : ℚ) = maxvalArr.getD k 0)) :
    let (tanOpt, stTan) := hull.tangent (0, -delta)
    let tanRatio : ℚ :=
      match tanOpt with
      | none => 0
      | some (kx, ny) => ((ny + delta : ℤ) : ℚ) / (kx : ℚ)
    let ansQ : ℚ := max (maxvalArr.getD (alpha w - 1) 0) tanRatio
    (ansQ : ℝ) = normSubstrComplexity w ∧
    stTan ≤ 8 * Nat.log 2 (w.length + 1) + 9 := by
  have ha1 : 1 ≤ alpha w := alpha_pos hw
  have haR : alpha w ≤ rightBorder w := le_max_left _ _
  have hRn : rightBorder w ≤ w.length := rightBorder_le_length w
  have hlt0 : ∀ r ∈ hull.toList, (0 : ℤ) < r.1 := by
    intro r hr
    rw [htl, List.mem_map] at hr
    rcases hr with ⟨k, hk, rfl⟩
    rw [List.mem_range'] at hk
    dsimp only; exact_mod_cast (by omega : 0 < k)
  obtain ⟨hst, hnone, hsome⟩ := DequeHull.tangent_spec hV (0, -delta) hlt0
  have hne : hull.toList ≠ [] := by
    rw [htl]; intro hemp
    have := congrArg List.length hemp
    simp at this; omega
  have hlen_le : hull.toList.length ≤ w.length := by
    rw [htl]; simp; omega
  have hlog_le : Nat.log 2 (hull.toList.length + 1) ≤ Nat.log 2 (w.length + 1) :=
    Nat.log_mono_right (by omega)
  cases ht : (hull.tangent (0, -delta)).1 with
  | none => exact absurd (hnone ht) hne
  | some pStar =>
    rcases pStar with ⟨kx, ny⟩
    obtain ⟨hmem, hmax⟩ := hsome (kx, ny) ht
    have hmem' := hmem
    rw [htl, List.mem_map] at hmem'
    rcases hmem' with ⟨kStar, hkStar_mem, hkStar_eq⟩
    rw [List.mem_range'] at hkStar_mem
    have hkx : kx = (kStar : ℤ) := (Prod.mk.inj hkStar_eq).1.symm
    have hny : ny = (substrCount w kStar : ℤ) - delta := (Prod.mk.inj hkStar_eq).2.symm
    have hkStar_pos : 1 ≤ kStar := by omega
    have hkStar_le : kStar ≤ w.length := by omega
    have htan_val : ((ny + delta : ℤ) : ℚ) / (kx : ℚ) =
        (substrCount w kStar : ℚ) / (kStar : ℚ) := by
      rw [hkx, hny]; push_cast; ring
    dsimp only
    rw [ht]; dsimp only
    refine ⟨normSubstrComplexity_eq_of_bounds hw ?_ ?_, by omega⟩
    · intro k hk1 hkR
      by_cases hka : k < alpha w
      · have hle1 := (hmv (alpha w - 1) (by omega) (by omega)).1 k hk1 (by omega)
        exact le_trans hle1 (le_max_left _ _)
      · refine le_trans ?_ (le_max_right _ _)
        rw [htan_val]
        have hr_mem : ((k : ℤ), (substrCount w k : ℤ) - delta) ∈ hull.toList := by
          rw [htl, List.mem_map]
          exact ⟨k, List.mem_range'.mpr ⟨k - alpha w, by omega, by omega⟩, rfl⟩
        have hcr := hmax _ hr_mem
        rw [hkx, hny] at hcr
        have hcr' : ((kStar : ℤ) : ℤ) * (substrCount w k : ℤ) ≤
            (substrCount w kStar : ℤ) * (k : ℤ) := by
          rw [cross_eq_det] at hcr; linarith
        have hcrQ : (kStar : ℚ) * (substrCount w k : ℚ) ≤
            (substrCount w kStar : ℚ) * (k : ℚ) := by exact_mod_cast hcr'
        have hk_posQ : (0 : ℚ) < (k : ℚ) := by positivity
        have hkS_posQ : (0 : ℚ) < (kStar : ℚ) := by positivity
        rw [div_le_div_iff₀ hk_posQ hkS_posQ]
        linarith
    · rw [Rat.cast_max, max_le_iff]
      refine ⟨?_, ?_⟩
      · by_cases ha_gt : 1 < alpha w
        · obtain ⟨j, hj1, hjle, hjeq⟩ := (hmv (alpha w - 1) (by omega) (by omega)).2
          rw [← hjeq]
          push_cast
          exact div_le_normSubstrComplexity hj1 (by omega)
        · have ha_eq : alpha w - 1 = 0 := by omega
          rw [ha_eq, hmv0, Rat.cast_zero]
          have h1 := div_le_normSubstrComplexity (w := w) (k := 1) le_rfl hw
          have h0 : (0 : ℝ) ≤ (substrCount w 1 : ℝ) / (1 : ℝ) := by positivity
          linarith
      · rw [htan_val]
        push_cast
        exact div_le_normSubstrComplexity hkStar_pos hkStar_le

/-- Helper updating prefix arrays `(cArr, valArr, maxvalArr)` at frontier index `m` (used by both
repaired Op (ii) and Op (i) forward step). -/
private lemma prefix_extend_inv [DecidableEq α] {w' : List α} {m : ℕ}
    {valArr maxvalArr : Array ℚ} {cArr : Array ℕ}
    (hm1 : 1 ≤ m) (hszV : m < valArr.size) (hszM : m < maxvalArr.size) (hszC : m < cArr.size)
    (hmv0 : maxvalArr.getD 0 0 = 0)
    (hprev : ∀ k, 1 ≤ k → k < m →
      valArr.getD k 0 = (substrCount w' k : ℚ) / (k : ℚ) ∧
      (∀ j, 1 ≤ j → j ≤ k → (substrCount w' j : ℚ) / (j : ℚ) ≤ maxvalArr.getD k 0) ∧
      (∃ j, 1 ≤ j ∧ j ≤ k ∧ (substrCount w' j : ℚ) / (j : ℚ) = maxvalArr.getD k 0))
    (hcprev : ∀ k, 1 ≤ k → k < m → cArr.getD k 0 = substrCount w' k)
    {cm : ℕ} (hcm : cm = substrCount w' m) :
    let v : ℚ := (cm : ℚ) / (m : ℚ)
    let mv : ℚ := max v (maxvalArr.getD (m - 1) 0)
    let cArr1 := cArr.set! m cm
    let valArr1 := valArr.set! m v
    let maxvalArr1 := maxvalArr.set! m mv
    maxvalArr1.getD 0 0 = 0 ∧
    (∀ k, 1 ≤ k → k < m + 1 →
      valArr1.getD k 0 = (substrCount w' k : ℚ) / (k : ℚ) ∧
      (∀ j, 1 ≤ j → j ≤ k → (substrCount w' j : ℚ) / (j : ℚ) ≤ maxvalArr1.getD k 0) ∧
      (∃ j, 1 ≤ j ∧ j ≤ k ∧ (substrCount w' j : ℚ) / (j : ℚ) = maxvalArr1.getD k 0)) ∧
    (∀ k, 1 ≤ k → k < m + 1 → cArr1.getD k 0 = substrCount w' k) := by
  intro v mv cArr1 valArr1 maxvalArr1
  have hgetC : ∀ k, cArr1.getD k 0 = if k = m then cm else cArr.getD k 0 := by
    intro k
    simp only [cArr1, Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds,
      Array.getElem?_setIfInBounds]
    by_cases hkm : k = m
    · subst hkm; simp [hszC]
    · simp [hkm, Ne.symm hkm]
  have hgetV : ∀ k, valArr1.getD k 0 = if k = m then v else valArr.getD k 0 := by
    intro k
    simp only [valArr1, Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds,
      Array.getElem?_setIfInBounds]
    by_cases hkm : k = m
    · subst hkm; simp [hszV]
    · simp [hkm, Ne.symm hkm]
  have hgetM : ∀ k, maxvalArr1.getD k 0 = if k = m then mv else maxvalArr.getD k 0 := by
    intro k
    simp only [maxvalArr1, Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds,
      Array.getElem?_setIfInBounds]
    by_cases hkm : k = m
    · subst hkm; simp [hszM]
    · simp [hkm, Ne.symm hkm]
  refine ⟨by rw [hgetM 0]; simp [show (0 : ℕ) ≠ m by omega, hmv0], fun k hk1 hkm => ?_,
    fun k hk1 hkm => ?_⟩
  · by_cases heq : k = m
    · subst heq
      rw [hgetV k, hgetM k]; simp only [↓reduceIte]
      refine ⟨by simp [v, hcm], fun j hj1 hjk => ?_, ?_⟩
      · by_cases hjm : j = k
        · subst hjm; exact le_trans (by simp [v, hcm]) (le_max_left _ _)
        · refine le_trans ?_ (le_max_right _ _)
          exact (hprev (k - 1) (by omega) (by omega)).2.1 j hj1 (by omega)
      · by_cases h1 : k = 1
        · subst h1
          have hmv_eq : mv = v := by
            simp only [mv, Nat.sub_self, hmv0]
            exact max_eq_left (by simp only [v]; positivity)
          exact ⟨1, le_rfl, le_rfl, by simp [hmv_eq, v, hcm]⟩
        · rcases max_choice v (maxvalArr.getD (k - 1) 0) with hL | hR
          · exact ⟨k, hk1, le_rfl, by simp [mv, hL, v, hcm]⟩
          · obtain ⟨j, hj1, hjle, hjeq⟩ := (hprev (k - 1) (by omega) (by omega)).2.2
            exact ⟨j, hj1, by omega, by simp [mv, hR, hjeq]⟩
    · rw [hgetV k, hgetM k]; simp only [heq, ↓reduceIte]
      exact hprev k hk1 (by omega)
  · rw [hgetC k]; by_cases heq : k = m
    · subst heq; simp [hcm]
    · simp [heq, hcprev k hk1 (by omega)]

private lemma amortized_arith_step1 {L stA stP : ℕ}
    (hA : stA ≤ 6050 * L + 49000) (hP : stP ≤ 8200) :
    stA + stP + 10 + 8202 * 1 ≤ 6060 * L + 74000 + 8202 * 0 := by
  omega

private lemma amortized_arith_op2 {L stA stPop stPush stTan aOld : ℕ}
    (hA : stA ≤ 6050 * L + 49000) (h1 : stPop ≤ 8200) (h2 : stPush ≤ 8200)
    (hT : stTan ≤ 8 * L + 9) :
    stA + (stPop + stPush + 12) + stTan + 10 + 8202 * (aOld + 1) ≤
      6060 * L + 74000 + 8202 * aOld := by
  omega

private lemma amortized_arith_fwd {L stA stPop stTan aOld : ℕ}
    (hA : stA ≤ 6050 * L + 49000) (h1 : stPop ≤ 8200) (hT : stTan ≤ 8 * L + 9) :
    stA + (stPop + 10) + stTan + 10 + 8202 * (aOld + 1) ≤
      6060 * L + 74000 + 8202 * aOld := by
  omega

private lemma amortized_arith_pb {L stA stLoop stTan aOld aNew : ℕ}
    (hle : aNew ≤ aOld)
    (hA : stA ≤ 6050 * L + 49000) (hL : stLoop ≤ 8202 * (aOld - aNew))
    (hT : stTan ≤ 8 * L + 9) :
    stA + (stLoop + 6) + stTan + 10 + 8202 * aNew ≤
      6060 * L + 74000 + 8202 * aOld := by
  omega

/-- **Master Step Theorem for `AmortizedState.step`**: preserves `Inv` (hence both `Invariant1`
and `Invariant2`), outputs exact `δ(w ++ [c])`, and satisfies the amortized potential inequality
`steps + 8202 * α(w ++ [c]) ≤ (6060 * ⌊log₂(|w| + 2)⌋ + 74000) + 8202 * α(w)`. -/
theorem step_spec [LinearOrder α] {w : List α} {s : AmortizedState α}
    (h : Inv w s) (c : α) :
    let (s', ansQ, steps) := s.step c
    Inv (w ++ [c]) s' ∧
    (ansQ : ℝ) = normSubstrComplexity (w ++ [c]) ∧
    steps + 8202 * alpha (w ++ [c]) ≤
      (6060 * Nat.log 2 (w.length + 2) + 74000) + 8202 * alpha w := by
  rcases h with ⟨hA_inv, hlen, hInv1, hInv2, hNil, hPos⟩
  have hA_step := OnlineAlphaState.step_spec hA_inv c
  rcases hA_eq : s.alphaState.step c with ⟨alphaState', aNew, stAlpha⟩
  rw [hA_eq] at hA_step; dsimp only at hA_step
  rcases hA_step with ⟨hA'_inv, haNew_eq, hstAlpha⟩
  clear hA_inv
  revert hA'_inv
  dsimp only [step]
  rw [hA_eq]; dsimp only
  by_cases hw_nil : w = []
  · subst hw_nil
    simp only [List.nil_append, List.length_nil] at haNew_eq hstAlpha hlen ⊢
    have hlen0 : (s.len == 0) = true := by simp [hlen]
    rw [ite_eq_left_iff.mpr fun h => absurd hlen0 h]
    have hempty : DequeHull.empty.toList = [] := rfl
    have hpf := DequeHull.pushBack_spec DequeHull.valid_empty ((1 : ℤ), (1 : ℤ))
      (fun r hr => by rw [hempty] at hr; cases hr)
    rcases hp_eq : DequeHull.empty.pushBack (1, 1) with ⟨hull1, stPush⟩
    rw [hp_eq] at hpf; dsimp only at hpf ⊢
    rcases hpf with ⟨hV1, htl1, hstP⟩
    have ha1 : alpha [c] = 1 := by
      have h1 : 1 ≤ alpha [c] := alpha_pos (by simp)
      have h2 : alpha [c] ≤ ([c] : List α).length := alpha_le_length [c]
      simp at h2; omega
    have hR1 : rightBorder [c] = 1 := by
      have h1 : 1 ≤ rightBorder [c] := rightBorder_pos (by simp)
      have h2 : rightBorder [c] ≤ ([c] : List α).length := rightBorder_le_length [c]
      simp at h2; omega
    have hsc1 : substrCount [c] 1 = 1 := by simpa using substrCount_length [c]
    have hdelta1 : ((1 : ℚ) : ℝ) = normSubstrComplexity [c] := by
      refine normSubstrComplexity_eq_of_bounds (w := [c]) (by simp) ?_ ?_
      · intro k hk1 hkR
        rw [hR1] at hkR
        have hk_eq : k = 1 := by omega
        subst hk_eq
        simp [hsc1]
      · have h := div_le_normSubstrComplexity (w := [c]) (k := 1) le_rfl (by simp)
        simpa [hsc1] using h
    have ha0 : alpha ([] : List α) = 0 := alpha_nil
    intro hA'_inv
    refine ⟨⟨hA'_inv, by simp, fun _ => ⟨hV1, ?_⟩,
        ⟨by simp, fun k hk1 hka => by rw [ha1] at hka; omega⟩,
        fun hnil => by simp at hnil, fun _ => ?_⟩,
      hdelta1, ?_⟩
    · rw [htl1, hempty, List.nil_append, ha1, hR1]; simp [hsc1]
    · refine ⟨ha1.symm, hR1.symm, by rw [hR1]; rfl, by rw [hR1]; rfl, by rw [hR1]; rfl,
        by rw [hR1]; rfl, fun k hk1 hka => by rw [ha1] at hka; omega, fun k hk1 hkR => ?_⟩
      rw [ha1] at hk1; rw [hR1] at hkR
      have hk_eq : k = 1 := by omega
      subst hk_eq
      simp [hsc1]
    · rw [ha1, ha0]
      exact amortized_arith_step1 hstAlpha hstP
  · have hw0_pos : 1 ≤ w.length := List.length_pos_of_ne_nil hw_nil
    set w0 := w
    have hlen_ne : ¬ ((s.len == 0) = true) := by simp [hlen]; omega
    rw [ite_eq_right_iff.mpr fun h => absurd h hlen_ne]
    obtain ⟨hV0, htl0⟩ := hInv1 hw0_pos
    obtain ⟨hmv0, hInv2_body⟩ := hInv2
    obtain ⟨halphaCur_eq, hrCur_eq, hcSz, hvSz, hmSz, hsSz, hcArr_ok, hstY_ok⟩ := hPos hw0_pos
    obtain ⟨h2a, h2b⟩ := lemma2_append_substrCount w0 c
    obtain ⟨h3i, h3ii⟩ := lemma3_alpha_append w0 c hw0_pos
    obtain ⟨hev1, hev2, hev3⟩ := lemma3_border_evolution w0 c hw0_pos
    have ha0_pos : 1 ≤ alpha w0 := alpha_pos hw0_pos
    have ha0_R0 : alpha w0 ≤ rightBorder w0 := le_max_left _ _
    have hR0_len : rightBorder w0 ≤ w0.length := rightBorder_le_length w0
    have ha'_pos : 1 ≤ alpha (w0 ++ [c]) := alpha_pos (by simp)
    -- Three-way branch matching `step`!
    by_cases hop2 : aNew = s.rCur + 1
    · -- **Case 1: Repaired Operation (ii)** (`aNew = R_{i-1} + 1`, so `α_{i-1} = R_{i-1}`)!
      have hop2_b : (aNew == s.rCur + 1) = true := beq_iff_eq.mpr hop2
      rw [ite_eq_left_iff.mpr fun h => absurd hop2_b h]
      dsimp only
      have ha'_eq_R1 : alpha (w0 ++ [c]) = rightBorder w0 + 1 := by omega
      have ha0_eq_R0 : alpha w0 = rightBorder w0 := by omega
      have hR'_eq : rightBorder (w0 ++ [c]) = rightBorder w0 + 1 := (hev1 ha'_eq_R1).2
      set nu := s.storedY.getD s.rCur 0
      have hnu_eq : nu = (substrCount w0 (rightBorder w0) : ℤ) - s.delta := by
        simpa [nu, hrCur_eq] using hstY_ok (rightBorder w0) (by omega) le_rfl
      have hcLast_eq : (nu + s.delta).toNat = substrCount (w0 ++ [c]) (rightBorder w0) := by
        have h1 : substrCount (w0 ++ [c]) (rightBorder w0) = substrCount w0 (rightBorder w0) :=
          h2a (rightBorder w0) (by omega) (by omega)
        rw [hnu_eq, h1]; simp
      have hcNew_R' : substrCount (w0 ++ [c]) (rightBorder w0 + 1) =
          substrCount (w0 ++ [c]) (rightBorder w0) := by
        have h1 := h2a (rightBorder w0) (by omega) (by omega)
        have h2 := h2b (rightBorder w0 + 1) (by omega) (by omega)
        obtain ⟨_, _, h3, _, _, _⟩ := theorem1_substrCount_shape w0 hw0_pos
        by_cases hlt : rightBorder w0 < w0.length
        · have := h3 (rightBorder w0) le_rfl hlt; omega
        · have heq : rightBorder w0 = w0.length := by omega
          have h0 : substrCount w0 (w0.length + 1) = 0 := substrCount_of_gt (by omega)
          rw [heq, h0] at h2
          rw [heq, substrCount_length] at h1
          rw [heq]; omega
      have htl0_sing : s.hull.toList = [((s.rCur : ℤ), nu)] := by
        rw [htl0, ha0_eq_R0, Nat.add_sub_cancel_left]
        simp [hrCur_eq, hnu_eq]
      have hpop := DequeHull.popBack_spec hV0 (by rw [htl0_sing]; simp)
      rcases hpop_eq : s.hull.popBack with ⟨hull1, stPop⟩
      rw [hpop_eq] at hpop; dsimp only at hpop ⊢
      rcases hpop with ⟨hV1, htl1, hstPop⟩
      have htl1_nil : hull1.toList = [] := by rw [htl1, htl0_sing]; rfl
      have hpush := DequeHull.pushBack_spec hV1 (((s.rCur + 1 : ℕ) : ℤ), nu)
        (fun r hr => by rw [htl1_nil] at hr; cases hr)
      rcases hpush_eq : hull1.pushBack (((s.rCur + 1 : ℕ) : ℤ), nu) with ⟨hull2, stPush⟩
      rw [hpush_eq] at hpush; dsimp only at hpush ⊢
      rcases hpush with ⟨hV2, htl2, hstPush⟩
      have htl2' : hull2.toList = (List.range' (alpha (w0 ++ [c]))
          (rightBorder (w0 ++ [c]) + 1 - alpha (w0 ++ [c]))).map
          (fun (k : ℕ) => ((k : ℤ), (substrCount (w0 ++ [c]) k : ℤ) - s.delta)) := by
        rw [htl2, htl1_nil, List.nil_append, ha'_eq_R1, hR'_eq, Nat.add_sub_cancel_left]
        simp only [List.range'_one, List.map_singleton, hrCur_eq, hcNew_R', hnu_eq,
          h2a (rightBorder w0) (by omega) (by omega)]
      -- Prefix arrays via `prefix_extend_inv`!
      have hpre := prefix_extend_inv (w' := w0 ++ [c]) (m := s.rCur)
        (valArr := s.valArr) (maxvalArr := s.maxvalArr) (cArr := s.cArr)
        (cm := (nu + s.delta).toNat) (by omega) (by omega)
        (by omega) (by omega) hmv0
        (fun k hk1 hkm => by
          have hklt : k < alpha w0 := by omega
          have hck : substrCount (w0 ++ [c]) k = substrCount w0 k := h2a k hk1 (by omega)
          have hcj : ∀ j, 1 ≤ j → j ≤ k → substrCount (w0 ++ [c]) j = substrCount w0 j :=
            fun j hj1 hjk => h2a j hj1 (by omega)
          obtain ⟨hv1, hm1, hm2⟩ := hInv2_body k hk1 hklt
          refine ⟨by rw [hck]; exact hv1,
            fun j hj1 hjk => by rw [hcj j hj1 hjk]; exact hm1 j hj1 hjk, ?_⟩
          rcases hm2 with ⟨j, hj1, hjk, hjeq⟩
          exact ⟨j, hj1, hjk, by rw [hcj j hj1 hjk]; exact hjeq⟩)
        (fun k hk1 hkm => by
          rw [h2a k hk1 (by omega)]; exact hcArr_ok k hk1 (by omega))
        (by rw [hrCur_eq]; exact hcLast_eq)
      dsimp only at hpre
      rcases hpre with ⟨hmv0', hInv2', hcArr'⟩
      -- Pushing dummy slot at `s.rCur + 1` preserves `getD k 0` for all `k < s.rCur + 1`!
      set cArr2 := (s.cArr.set! s.rCur (nu + s.delta).toNat).push (nu + s.delta).toNat
      set valArr2 := (s.valArr.set! s.rCur (((nu + s.delta).toNat : ℚ) / (s.rCur : ℚ))).push 0
      set maxvalArr2 := (s.maxvalArr.set! s.rCur
        (max (((nu + s.delta).toNat : ℚ) / (s.rCur : ℚ)) (s.maxvalArr.getD (s.rCur - 1) 0))).push 0
      set storedY2 := s.storedY.push nu
      have hpush_get : ∀ {β : Type} (arr : Array β) (d v : β) (k : ℕ),
          k < arr.size → (arr.push v).getD k d = arr.getD k d := by
        intro β arr d v k hk
        simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, hk, show k ≠ arr.size by omega]
      have hInv2_final : Invariant2 (w0 ++ [c])
          { alphaState := alphaState', hull := hull2, delta := s.delta, alphaCur := aNew,
            rCur := s.rCur + 1, cArr := cArr2, valArr := valArr2, maxvalArr := maxvalArr2,
            storedY := storedY2, len := s.len + 1 } := by
        refine ⟨by
          dsimp only [maxvalArr2]
          rw [hpush_get _ _ _ 0 (by simp; omega)]; exact hmv0', fun k hk1 hka => ?_⟩
        have hkm : k < s.rCur + 1 := by omega
        dsimp only [valArr2, maxvalArr2]
        rw [hpush_get _ _ _ k (by simp; omega), hpush_get _ _ _ k (by simp; omega)]
        exact hInv2' k hk1 hkm
      have hq := query_delta_exact (w := w0 ++ [c]) (by simp) hV2 htl2' hInv2_final.1
        (fun k hk1 hka => (hInv2_final.2 k hk1 hka).2)
      rcases htan_eq : hull2.tangent (0, -s.delta) with ⟨tanOpt, stTan⟩
      rw [htan_eq] at hq; dsimp only at hq ⊢
      have hlog_w : Nat.log 2 ((w0 ++ [c]).length + 1) = Nat.log 2 (w0.length + 2) := by simp
      rw [hlog_w] at hq
      have hsz_all : cArr2.size = rightBorder (w0 ++ [c]) + 1 ∧
          valArr2.size = rightBorder (w0 ++ [c]) + 1 ∧
          maxvalArr2.size = rightBorder (w0 ++ [c]) + 1 ∧
          storedY2.size = rightBorder (w0 ++ [c]) + 1 := by
        simp [cArr2, valArr2, maxvalArr2, storedY2, hcSz, hvSz, hmSz, hsSz, hR'_eq]
      intro hA'_inv
      refine ⟨⟨hA'_inv, by simp [hlen, w0], fun _ => ⟨hV2, htl2'⟩, hInv2_final,
          fun hnil => by simp at hnil, fun _ => ⟨haNew_eq, by dsimp only; omega, hsz_all.1,
            hsz_all.2.1, hsz_all.2.2.1, hsz_all.2.2.2, fun k hk1 hka => ?_, fun k hk1 hkR => ?_⟩⟩,
        by simpa only [haNew_eq] using hq.1, ?_⟩
      · dsimp only [cArr2]
        rw [hpush_get _ _ _ k (by simp; omega)]
        exact hcArr' k hk1 (by omega)
      · have hk_eq : k = s.rCur + 1 := by omega
        subst hk_eq
        dsimp only [storedY2]
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_push,
          ite_eq_left_iff.mpr (fun h => absurd (by omega : s.rCur + 1 = s.storedY.size) h),
          Option.getD_some]
        rw [hrCur_eq, hcNew_R', h2a (rightBorder w0) (by omega) (by omega), hnu_eq]
      · rw [ha'_eq_R1, ← ha0_eq_R0]
        exact amortized_arith_op2 hstAlpha hstPop hstPush hq.2
    · -- Operation (i): `aNew ≠ s.rCur + 1`, so `R(w0 ++ [c]) = R(w0)`!
      have hop2_nb : ¬ ((aNew == s.rCur + 1) = true) := fun h => hop2 (beq_iff_eq.mp h)
      rw [ite_eq_right_iff.mpr fun h => absurd h hop2_nb]
      have ha'_le_L1 : alpha (w0 ++ [c]) ≤ leftBorder w0 + 1 := by
        rcases h3ii with h | h
        · exact h
        · omega
      have hR'_eq : rightBorder (w0 ++ [c]) = rightBorder w0 := by
        by_cases hleL : alpha (w0 ++ [c]) ≤ leftBorder w0
        · exact (hev3 hleL).2
        · have hLR_lt : leftBorder w0 < rightBorder w0 := by
            have := leftBorder_le_rightBorder w0; omega
          exact (hev2 (by omega) hLR_lt).2
      by_cases hfwd : aNew = s.alphaCur + 1
      · -- **Case 2: Operation (i) Forward Step** (`aNew = α_{i-1} + 1 ≤ R_{i-1}`)!
        have hfwd_b : (aNew == s.alphaCur + 1) = true := beq_iff_eq.mpr hfwd
        rw [ite_eq_left_iff.mpr fun h => absurd hfwd_b h]
        dsimp only
        have ha'_eq_a1 : alpha (w0 ++ [c]) = alpha w0 + 1 := by omega
        have ha0_lt_R0 : alpha w0 < rightBorder w0 := by omega
        set nu := s.storedY.getD s.alphaCur 0
        have hnu_eq : nu = (substrCount w0 (alpha w0) : ℤ) - s.delta := by
          simpa [nu, halphaCur_eq] using hstY_ok (alpha w0) le_rfl ha0_R0
        have hcOld_eq : (nu + s.delta).toNat = substrCount (w0 ++ [c]) (alpha w0) := by
          rw [hnu_eq, h2a (alpha w0) ha0_pos (by omega)]; simp
        have htl0_cons : s.hull.toList = ((s.alphaCur : ℤ), nu) ::
            (List.range' (alpha w0 + 1) (rightBorder w0 + 1 - (alpha w0 + 1))).map
              (fun (k : ℕ) => ((k : ℤ), (substrCount w0 k : ℤ) - s.delta)) := by
          have hsub :
              rightBorder w0 + 1 - alpha w0 = (rightBorder w0 + 1 - (alpha w0 + 1)) + 1 := by
            omega
          rw [htl0, hsub, range'_succ_left, List.map_cons, halphaCur_eq, hnu_eq]
        have hpop := DequeHull.popFront_spec hV0 (by rw [htl0_cons]; simp)
        rcases hpop_eq : s.hull.popFront with ⟨hull1, stPop⟩
        rw [hpop_eq] at hpop; dsimp only at hpop ⊢
        rcases hpop with ⟨hV1, htl1, hstPop⟩
        have htl1' : hull1.toList = (List.range' (alpha (w0 ++ [c]))
            (rightBorder (w0 ++ [c]) + 1 - alpha (w0 ++ [c]))).map
            (fun (k : ℕ) => ((k : ℤ), (substrCount (w0 ++ [c]) k : ℤ) - (s.delta + 1))) := by
          rw [htl1, htl0_cons, List.tail_cons, ha'_eq_a1, hR'_eq]
          refine List.map_congr_left fun k hk => ?_
          rw [List.mem_range'] at hk
          have hck : substrCount (w0 ++ [c]) k = substrCount w0 k + 1 :=
            h2b k (by omega) (by omega)
          exact Prod.ext rfl (by rw [hck]; push_cast; ring)
        have hpre := prefix_extend_inv (w' := w0 ++ [c]) (m := s.alphaCur)
          (valArr := s.valArr) (maxvalArr := s.maxvalArr) (cArr := s.cArr)
          (cm := (nu + s.delta).toNat) (by omega) (by omega)
          (by omega) (by omega) hmv0
          (fun k hk1 hkm => by
            have hklt : k < alpha w0 := by omega
            have hck : substrCount (w0 ++ [c]) k = substrCount w0 k := h2a k hk1 (by omega)
            have hcj : ∀ j, 1 ≤ j → j ≤ k → substrCount (w0 ++ [c]) j = substrCount w0 j :=
              fun j hj1 hjk => h2a j hj1 (by omega)
            obtain ⟨hv1, hm1, hm2⟩ := hInv2_body k hk1 hklt
            refine ⟨by rw [hck]; exact hv1,
              fun j hj1 hjk => by rw [hcj j hj1 hjk]; exact hm1 j hj1 hjk, ?_⟩
            rcases hm2 with ⟨j, hj1, hjk, hjeq⟩
            exact ⟨j, hj1, hjk, by rw [hcj j hj1 hjk]; exact hjeq⟩)
          (fun k hk1 hkm => by
            rw [h2a k hk1 (by omega)]; exact hcArr_ok k hk1 (by omega))
          (by rw [halphaCur_eq]; exact hcOld_eq)
        dsimp only at hpre
        rcases hpre with ⟨hmv0', hInv2', hcArr'⟩
        have hInv2_final : Invariant2 (w0 ++ [c])
            { alphaState := alphaState', hull := hull1, delta := s.delta + 1, alphaCur := aNew,
              rCur := s.rCur,
              cArr := s.cArr.set! s.alphaCur (nu + s.delta).toNat,
              valArr := s.valArr.set! s.alphaCur (((nu + s.delta).toNat : ℚ) / (s.alphaCur : ℚ)),
              maxvalArr := s.maxvalArr.set! s.alphaCur
                (max (((nu + s.delta).toNat : ℚ) / (s.alphaCur : ℚ))
                  (s.maxvalArr.getD (s.alphaCur - 1) 0)),
              storedY := s.storedY, len := s.len + 1 } :=
          ⟨hmv0', fun k hk1 hka => hInv2' k hk1 (by omega)⟩
        have hq := query_delta_exact (w := w0 ++ [c]) (by simp) hV1 htl1' hInv2_final.1
          (fun k hk1 hka => (hInv2_final.2 k hk1 hka).2)
        rcases htan_eq : hull1.tangent (0, -(s.delta + 1)) with ⟨tanOpt, stTan⟩
        rw [htan_eq] at hq; dsimp only at hq ⊢
        have hlog_w : Nat.log 2 ((w0 ++ [c]).length + 1) = Nat.log 2 (w0.length + 2) := by simp
        rw [hlog_w] at hq
        intro hA'_inv
        refine ⟨⟨hA'_inv, by simp [hlen, w0], fun _ => ⟨hV1, htl1'⟩, hInv2_final,
            fun hnil => by simp at hnil, fun _ => ⟨haNew_eq, by dsimp only; omega,
              by simp [hcSz, hR'_eq], by simp [hvSz, hR'_eq], by simp [hmSz, hR'_eq],
              by dsimp only; omega,
              fun k hk1 hka => hcArr' k hk1 (by omega), fun k hk1 hkR => ?_⟩⟩,
          by simpa only [haNew_eq] using hq.1, ?_⟩
        · have hck : substrCount (w0 ++ [c]) k = substrCount w0 k + 1 :=
            h2b k (by omega) (by omega)
          have hold := hstY_ok k (by omega) (by omega)
          rw [hold, hck]; push_cast; ring
        · rw [ha'_eq_a1]
          exact amortized_arith_fwd hstAlpha hstPop hq.2
      · -- **Case 3: Operation (i) Pullback Step** (`aNew ≤ α_{i-1}`)!
        have hfwd_nb : ¬ ((aNew == s.alphaCur + 1) = true) := fun h => hfwd (beq_iff_eq.mp h)
        rw [ite_eq_right_iff.mpr fun h => absurd h hfwd_nb]
        dsimp only
        have ha'_le_a0 : alpha (w0 ++ [c]) ≤ alpha w0 := by omega
        have htl0_shifted : s.hull.toList =
            (List.range' s.alphaCur (s.rCur + 1 - s.alphaCur)).map
              (fun (k : ℕ) => ((k : ℤ), (substrCount (w0 ++ [c]) k : ℤ) - (s.delta + 1))) := by
          rw [htl0, halphaCur_eq, hrCur_eq]
          refine List.map_congr_left fun k hk => ?_
          rw [List.mem_range'] at hk
          have hck : substrCount (w0 ++ [c]) k = substrCount w0 k + 1 :=
            h2b k (by omega) (by omega)
          exact Prod.ext rfl (by rw [hck]; push_cast; ring)
        have hstY_shifted : ∀ k, s.alphaCur ≤ k → k ≤ s.rCur →
            s.storedY.getD k 0 = (substrCount (w0 ++ [c]) k : ℤ) - (s.delta + 1) := by
          intro k hk1 hk2
          have hck : substrCount (w0 ++ [c]) k = substrCount w0 k + 1 :=
            h2b k (by omega) (by omega)
          have hold := hstY_ok k (by omega) (by omega)
          rw [hold, hck]; push_cast; ring
        have hpb := pullbackLoop_spec (s.alphaCur - aNew) s.alphaCur s.hull s.storedY s.cArr
          s.delta s.rCur (substrCount (w0 ++ [c]))
          (by omega) (by omega) (by omega) (by omega) hV0 htl0_shifted hstY_shifted
          (fun k hk1 hk2 => by
            rw [hcArr_ok k (by omega) (by omega)]
            exact (h2b k (by omega) (by omega)).symm)
        rcases hpb_eq : pullbackLoop (s.alphaCur - aNew) s.alphaCur s.hull s.storedY s.cArr
            s.delta with ⟨hull1, storedY1, stLoop⟩
        rw [hpb_eq] at hpb; dsimp only at hpb ⊢
        rcases hpb with ⟨hV1, htl1, hsz1, hstY1, hstLoop⟩
        have hsub_eq : s.alphaCur - (s.alphaCur - aNew) = alpha (w0 ++ [c]) := by omega
        rw [hsub_eq, hrCur_eq, ← hR'_eq] at htl1 hstY1
        have hInv2_final : Invariant2 (w0 ++ [c])
            { alphaState := alphaState', hull := hull1, delta := s.delta + 1, alphaCur := aNew,
              rCur := s.rCur, cArr := s.cArr, valArr := s.valArr, maxvalArr := s.maxvalArr,
              storedY := storedY1, len := s.len + 1 } := by
          refine ⟨hmv0, fun k hk1 hka => ?_⟩
          have hck : substrCount (w0 ++ [c]) k = substrCount w0 k := h2a k hk1 hka
          have hcj : ∀ j, 1 ≤ j → j ≤ k → substrCount (w0 ++ [c]) j = substrCount w0 j :=
            fun j hj1 hjk => h2a j hj1 (by omega)
          obtain ⟨hv1, hm1, hm2⟩ := hInv2_body k hk1 (by omega)
          refine ⟨by rw [hck]; exact hv1,
            fun j hj1 hjk => by rw [hcj j hj1 hjk]; exact hm1 j hj1 hjk, ?_⟩
          rcases hm2 with ⟨j, hj1, hjk, hjeq⟩
          exact ⟨j, hj1, hjk, by rw [hcj j hj1 hjk]; exact hjeq⟩
        have hq := query_delta_exact (w := w0 ++ [c]) (by simp) hV1 htl1 hInv2_final.1
          (fun k hk1 hka => (hInv2_final.2 k hk1 hka).2)
        rcases htan_eq : hull1.tangent (0, -(s.delta + 1)) with ⟨tanOpt, stTan⟩
        rw [htan_eq] at hq; dsimp only at hq ⊢
        have hlog_w : Nat.log 2 ((w0 ++ [c]).length + 1) = Nat.log 2 (w0.length + 2) := by simp
        rw [hlog_w] at hq
        intro hA'_inv
        refine ⟨⟨hA'_inv, by simp [hlen, w0], fun _ => ⟨hV1, htl1⟩, hInv2_final,
            fun hnil => by simp at hnil, fun _ => ⟨haNew_eq, by dsimp only; omega,
              by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
              by dsimp only; omega, fun k hk1 hka => by
                rw [h2a k hk1 hka]; exact hcArr_ok k hk1 (by omega), hstY1⟩⟩,
          by simpa only [haNew_eq] using hq.1, ?_⟩
        have hstLoop' : stLoop ≤ 8202 * (alpha w0 - alpha (w0 ++ [c])) := by
          rwa [halphaCur_eq, haNew_eq] at hstLoop
        exact amortized_arith_pb ha'_le_a0 hstAlpha hstLoop' hq.2

/-- **Repaired Lemma `lemma:invar` (`main.tex:398`)**: the repaired Section 5.3 algorithm
maintains Invariant 1 (`inv1`) at every online character step. -/
theorem lemma_invar_maintained [LinearOrder α] {w : List α} {s : AmortizedState α}
    (h : Inv w s) (c : α) :
    Invariant1 (w ++ [c]) (s.step c).1 :=
  (step_spec h c).1.2.2.1

/-- **Repaired Lemma `lemma:invar2` (`main.tex:406`)**: the repaired Section 5.3 algorithm
maintains Invariant 2 (`inv2`) at every online character step. -/
theorem lemma_invar2_maintained [LinearOrder α] {w : List α} {s : AmortizedState α}
    (h : Inv w s) (c : α) :
    Invariant2 (w ++ [c]) (s.step c).1 :=
  (step_spec h c).1.2.2.2.1

/-- Feed a whole word `w` character-by-character from `s`, returning
`(finalState, outputs, totalSteps)`. -/
@[expose] def runWord [LinearOrder α] (s : AmortizedState α) :
    List α → AmortizedState α × List ℚ × ℕ
  | [] => (s, [], 0)
  | c :: cs =>
    let (s1, q, st1) := s.step c
    let (s2, qs, st2) := s1.runWord cs
    (s2, q :: qs, st1 + st2)

end AmortizedState

/-! ### `Cslib.DataStructure.Amortized` Certificate & Theorem `theor:runtime` -/

/-- Operations of the online normalized substring complexity machine. -/
inductive OnlineDeltaOp (α : Type*) where
  | append (c : α)

/-- State-transition specification for online computation of $\delta(w[1..i])$. -/
@[expose] def onlineDeltaSpec (α : Type*) [LinearOrder α] : StateTransitionSpec where
  State := List α
  Op := OnlineDeltaOp α
  Result _ := ℚ
  valid _ _ := True
  step w o w' q :=
    match o with
    | .append c => w' = w ++ [c] ∧ (q : ℝ) = normSubstrComplexity (w ++ [c])

/-- Native atomic-step execution relation for `AmortizedState α`. -/
@[expose] def amortizedDeltaExec (α : Type*) [LinearOrder α] :
    Execution (onlineDeltaSpec α) (AmortizedState α) (ULift ℕ) :=
  fun s o q s' cost =>
    match o with
    | .append c =>
      q = (s.step c).2.1 ∧ s' = (s.step c).1 ∧ cost = ULift.up (s.step c).2.2

lemma amortizedDeltaExec_of_step {α : Type*} [LinearOrder α] {s s' : AmortizedState α}
    {c : α} {q : ℚ} {st : ℕ} (h : s.step c = (s', q, st)) :
    amortizedDeltaExec α s (.append c) q s' (ULift.up st) := by
  dsimp only [amortizedDeltaExec]; rw [h]; exact ⟨rfl, rfl, rfl⟩

/-- Verified implementation of `onlineDeltaSpec α` by `AmortizedState α`. -/
def amortizedDeltaImpl (α : Type*) [LinearOrder α] :
    StateTransitionImpl (onlineDeltaSpec α) (amortizedDeltaExec α) where
  rep w s := s.Inv w
  total o _ _ := by
    cases o with
    | append c => exact ⟨_, _, _, rfl, rfl, rfl⟩
  correct {w s o q s' cost} hr _ he := by
    cases o with
    | append c =>
      rcases he with ⟨rfl, rfl, rfl⟩
      have hsp := AmortizedState.step_spec hr c
      rcases hst : s.step c with ⟨sNext, out, st⟩
      rw [hst] at hsp; dsimp only at hsp ⊢
      let w0 : List α := w
      exact ⟨w0 ++ [c], ⟨rfl, hsp.2.1⟩, hsp.1⟩

/-- Initial `AmortizedState.init` represents `[]` with zero initial potential. -/
theorem amortizedDelta_init_rep [LinearOrder α] :
    (amortizedDeltaImpl α).rep [] AmortizedState.init :=
  AmortizedState.init_inv

/-- **Theorem `theor:runtime` (Amortized Certificate, `main.tex:452`)**:
The repaired Section 5.3 algorithm satisfies `Cslib.DataStructure.Amortized` with potential
$\Phi(w) = 8202 \cdot \alpha(w)$ and $O(\log n)$ per-character amortized charge
`6060 * ⌊log₂(|w| + 2)⌋ + 74000`. -/
theorem theorem_runtime_amortized (α : Type*) [LinearOrder α] :
    Amortized (amortizedDeltaImpl α) ULift.down
      (fun w _ => 8202 * alpha w)
      (fun w _ => 6060 * Nat.log 2 (w.length + 2) + 74000) where
  step {w s o q s' cost} hr _ he := by
    cases o with
    | append c =>
      rcases he with ⟨rfl, rfl, rfl⟩
      have hsp := AmortizedState.step_spec hr c
      rcases hst : s.step c with ⟨sNext, out, st⟩
      rw [hst] at hsp; dsimp only at hsp ⊢
      let w0 : List α := w
      exact ⟨w0 ++ [c], ⟨rfl, hsp.2.1⟩, hsp.1, hsp.2.2⟩

/-- **Theorem `theor:runtime` ($O(n \log n)$ Total Time, `main.tex:452`)**:
Processing any $n$-character word `w` online from `AmortizedState.init` outputs all $n$ prefix
values $\delta(w[1..1]), \ldots, \delta(w[1..n])$ in at most
`n * (6060 * ⌊log₂(n + 2)⌋ + 74000)` total atomic steps. -/
theorem theorem_runtime_total [LinearOrder α] (w : List α) :
    let (_, qs, totalSteps) := AmortizedState.init.runWord w
    qs.length = w.length ∧
    (∀ i (hi : i < qs.length),
      ((qs[i] : ℚ) : ℝ) = normSubstrComplexity (w.take (i + 1))) ∧
    totalSteps ≤ w.length * (6060 * Nat.log 2 (w.length + 2) + 74000) := by
  have haux : ∀ (pre suf : List α) (s : AmortizedState α), s.Inv pre →
      let (s', qs, tot) := s.runWord suf
      s'.Inv (pre ++ suf) ∧
      qs.length = suf.length ∧
      (∀ i (hi : i < qs.length),
        ((qs[i] : ℚ) : ℝ) = normSubstrComplexity (pre ++ suf.take (i + 1))) ∧
      tot + 8202 * alpha (pre ++ suf) ≤
        suf.length * (6060 * Nat.log 2 (pre.length + suf.length + 2) + 74000) +
        8202 * alpha pre := by
    intro pre suf
    induction suf generalizing pre with
    | nil =>
      intro s hs
      simp [AmortizedState.runWord, hs]
    | cons c cs ih =>
      intro s hs
      dsimp only [AmortizedState.runWord]
      have hst := AmortizedState.step_spec hs c
      rcases h1 : s.step c with ⟨s1, q, st1⟩
      rw [h1] at hst; dsimp only at hst
      rcases hst with ⟨hs1, hq, hpot1⟩
      have hrec := ih (pre ++ [c]) s1 hs1
      rcases h2 : s1.runWord cs with ⟨s2, qs, st2⟩
      rw [h2] at hrec; dsimp only at hrec ⊢
      rcases hrec with ⟨hs2, hqslen, hqval, hpot2⟩
      have happ : pre ++ [c] ++ cs = pre ++ c :: cs := by simp
      rw [happ] at hs2 hpot2
      refine ⟨hs2, by simp [hqslen], fun i hi => ?_, ?_⟩
      · cases i with
        | zero => simpa using hq
        | succ j =>
          have hj : j < qs.length := by simp at hi; omega
          have hget : (q :: qs)[j + 1]'hi = qs[j]'hj := rfl
          rw [hget, hqval j hj]
          simp [List.append_assoc]
      · have hlog1 : Nat.log 2 (pre.length + 2) ≤
            Nat.log 2 (pre.length + (c :: cs).length + 2) :=
          Nat.log_mono_right (by simp)
        have hlen2 : (pre ++ [c]).length + cs.length + 2 =
            pre.length + (c :: cs).length + 2 := by simp; omega
        rw [hlen2] at hpot2
        have hmul : (c :: cs).length *
              (6060 * Nat.log 2 (pre.length + (c :: cs).length + 2) + 74000) =
            (6060 * Nat.log 2 (pre.length + (c :: cs).length + 2) + 74000) +
            cs.length * (6060 * Nat.log 2 (pre.length + (c :: cs).length + 2) + 74000) := by
          simp only [List.length_cons]; ring
        have hst1' : st1 + 8202 * alpha (pre ++ [c]) ≤
            (6060 * Nat.log 2 (pre.length + (c :: cs).length + 2) + 74000) +
            8202 * alpha pre := by
          have := Nat.mul_le_mul_left 6060 hlog1; omega
        omega
  have h := haux [] w AmortizedState.init AmortizedState.init_inv
  rcases hr : AmortizedState.init.runWord w with ⟨s', qs, tot⟩
  rw [hr] at h; dsimp only at h ⊢
  rcases h with ⟨_, hqlen, hqval, hpot⟩
  have ha0 : alpha ([] : List α) = 0 := alpha_nil
  simp only [List.nil_append, List.length_nil, Nat.zero_add] at hqval hpot
  rw [ha0] at hpot
  refine ⟨hqlen, fun i hi => hqval i hi, by omega⟩

end

end Papers.arxiv_2510_16454
