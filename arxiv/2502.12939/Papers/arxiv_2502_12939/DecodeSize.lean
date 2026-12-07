module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timon Barlag, Nicolas Fröhlich, Teemu
   Hankala, Miika Hannula, Minna Hirvonen, Vivian Holzapfel, Juha Kontinen, Arne Meier, Laura
   Strieker, "Logic and Computation through the Lens of Semirings", arXiv:2502.12939v1,
   https://arxiv.org/abs/2502.12939v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_12939.BSSFlow
public import Papers.arxiv_2502_12939.SemiringFO
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Logarithmic-Time Domain Size Decoding (`lem:decode_A_size`)

This module formalizes Lemma `lem:decode_A_size` (`main.tex:1028-1038`): given a nonempty finite
relational vocabulary `τ` and the encoding length `|enc(π)| = ∑_{R ∈ τ} |A|^{max(ar(R), 1)} · 2`
of a `K`-interpretation `π`, a `BSS_K` machine over any ordered semiring `(K, ≤)` with an
order-reflecting canonical embedding `ℕ ↪ K` (covering `ℕ`, `ℤ`, `ℚ`, `ℝ`, `ℝ≥0`, etc.) computes
`|A|` in `O(log (|enc(π)| + 2))` steps and `O(log (|enc(π)| + 2))` space using only semiring
addition, multiplication, constants, and `≤` branching (no division by `2`). We also record that
empty vocabularies (`τ.numRels = 0`) have constant encoding length `0`, so nonemptiness of `τ` is
necessary for recovering `|A|`.
-/

namespace Papers.arxiv_2502_12939

universe u

section DecodeInternals

open BSSFlow

/-- Straight-line list of `BSSCompOp` instructions evaluating `encLength τ v` from `x src` into
`x dst`, using `x tmp` as scratch and resetting `x tmp ← 0` at the end. -/
def evalEncPolyOps {K : Type u} [Semiring K] (τ : RelVocab) (src dst tmp : ℤ) :
    List (BSSCompOp K) :=
  (.const dst 0) ::
    (((List.finRange τ.numRels).flatMap fun R =>
      (.const tmp 1) ::
        (List.replicate (max (τ.arity R) 1) (.mul tmp tmp src) ++
          [.add dst dst tmp, .add dst dst tmp])) ++
      [.const tmp 0])

theorem evalEncPolyOps_length_pos {K : Type u} [Semiring K] (τ : RelVocab) (src dst tmp : ℤ) :
    0 < (evalEncPolyOps (K := K) τ src dst tmp).length := by
  simp [evalEncPolyOps]

/-- Fold a straight-line list of `BSSCompOp`s onto a tape. -/
noncomputable def applyCompList {K : Type u} [Semiring K] :
    List (BSSCompOp K) → Tape K → Tape K
  | [], x => x
  | op :: ops, x => applyCompList ops (op.apply x)

theorem applyCompList_append {K : Type u} [Semiring K] (l₁ l₂ : List (BSSCompOp K)) (x : Tape K) :
    applyCompList (l₁ ++ l₂) x = applyCompList l₂ (applyCompList l₁ x) := by
  induction l₁ generalizing x with
  | nil => rfl
  | cons op l₁ ih => exact ih (op.apply x)

private theorem applyCompList_replicate_mul {K : Type u} [Semiring K] {src tmp : ℤ}
    (hne : tmp ≠ src) (d : ℕ) (v : ℕ) (x : Tape K) (hsrc : x src = (v : K)) :
    ∀ k : ℕ, x tmp = ((v ^ k : ℕ) : K) →
      applyCompList (List.replicate d (BSSCompOp.mul tmp tmp src)) x =
        tapeSet x tmp ((v ^ (k + d) : ℕ) : K) := by
  induction d generalizing x with
  | zero =>
    intro k hk
    ext i
    simp only [List.replicate_zero, applyCompList, add_zero, tapeSet_apply]
    split_ifs with hi
    · subst hi; exact hk
    · rfl
  | succ d ih =>
    intro k hk
    simp only [List.replicate_succ, applyCompList]
    have hstep : (BSSCompOp.mul tmp tmp src).apply x =
        tapeSet x tmp ((v ^ (k + 1) : ℕ) : K) := by
      ext i
      simp only [BSSCompOp.apply_mul, tapeSet_apply]
      split_ifs with hi
      · subst hi
        rw [hk, hsrc, ← Nat.cast_mul, pow_succ]
      · rfl
    rw [hstep]
    have hsrc' : tapeSet x tmp ((v ^ (k + 1) : ℕ) : K) src = (v : K) := by
      rw [tapeSet_apply_ne _ hne.symm, hsrc]
    have htmp' : tapeSet x tmp ((v ^ (k + 1) : ℕ) : K) tmp = ((v ^ (k + 1) : ℕ) : K) := by
      simp
    rw [ih (tapeSet x tmp ((v ^ (k + 1) : ℕ) : K)) hsrc' (k + 1) htmp']
    ext i
    simp only [tapeSet_apply]
    split_ifs with hi
    · congr 2; omega
    · rfl

private theorem applyCompList_relBlock {K : Type u} [Semiring K] {src dst tmp : ℤ}
    (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp)
    (d : ℕ) (v acc : ℕ) (x : Tape K) (hsrc : x src = (v : K)) (hdst : x dst = (acc : K)) :
    applyCompList
        ((.const tmp 1) ::
          (List.replicate d (.mul tmp tmp src) ++ [.add dst dst tmp, .add dst dst tmp])) x =
      tapeSet (tapeSet x tmp ((v ^ d : ℕ) : K)) dst (((acc + v ^ d * 2 : ℕ) : K)) := by
  simp only [applyCompList, applyCompList_append]
  have h1 : (BSSCompOp.const tmp (1 : K)).apply x = tapeSet x tmp ((v ^ 0 : ℕ) : K) := by
    simp [BSSCompOp.apply_const]
  rw [h1]
  have hsrc1 : tapeSet x tmp ((v ^ 0 : ℕ) : K) src = (v : K) := by
    rw [tapeSet_apply_ne _ hst, hsrc]
  have hmul := applyCompList_replicate_mul hst.symm d v
    (tapeSet x tmp ((v ^ 0 : ℕ) : K)) hsrc1 0 (by simp)
  rw [hmul, zero_add]
  have hset : tapeSet (tapeSet x tmp ((v ^ 0 : ℕ) : K)) tmp ((v ^ d : ℕ) : K) =
      tapeSet x tmp ((v ^ d : ℕ) : K) := by
    ext i; simp only [tapeSet_apply]; split_ifs <;> rfl
  rw [hset]
  set y := tapeSet x tmp ((v ^ d : ℕ) : K)
  have hydst : y dst = (acc : K) := by rw [tapeSet_apply_ne _ hdt, hdst]
  have hytmp : y tmp = ((v ^ d : ℕ) : K) := by simp [y]
  have hstep1 : (BSSCompOp.add dst dst tmp).apply y =
      tapeSet y dst ((acc : K) + ((v ^ d : ℕ) : K)) := by
    simp [BSSCompOp.apply_add, hydst, hytmp]
  have hstep2 : (BSSCompOp.add dst dst tmp).apply (tapeSet y dst ((acc : K) + ((v ^ d : ℕ) : K))) =
      tapeSet y dst (((acc + v ^ d * 2 : ℕ) : K)) := by
    ext i
    simp only [BSSCompOp.apply_add]
    by_cases hi : i = dst
    · subst hi
      simp only [tapeSet_apply_same, tapeSet_apply_ne _ hdt.symm, hytmp,
        Nat.cast_add, mul_two, add_assoc]
    · simp only [tapeSet_apply_ne _ hi]
  rw [hstep1, hstep2]

private theorem applyCompList_flatMap_rels {K : Type u} [Semiring K] (τ : RelVocab)
    {src dst tmp : ℤ} (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp)
    (v : ℕ) (L : List (Fin τ.numRels)) :
    ∀ (acc : ℕ) (x : Tape K), x src = (v : K) → x dst = (acc : K) →
      ∃ tval : K,
        applyCompList (L.flatMap fun R =>
          (.const tmp 1) ::
            (List.replicate (max (τ.arity R) 1) (.mul tmp tmp src) ++
              [.add dst dst tmp, .add dst dst tmp])) x =
          tapeSet (tapeSet x tmp tval) dst
            (((acc + (L.map fun R => v ^ max (τ.arity R) 1 * 2).sum : ℕ) : K)) := by
  induction L with
  | nil =>
    intro acc x _ hdst
    refine ⟨x tmp, ?_⟩
    ext i
    simp only [List.flatMap_nil, applyCompList, List.map_nil, List.sum_nil, add_zero, tapeSet_apply]
    split_ifs with h1 h2
    · subst h1; exact hdst
    · subst h2; rfl
    · rfl
  | cons R L ih =>
    intro acc x hsrc hdst
    simp only [List.flatMap_cons, applyCompList_append]
    rw [applyCompList_relBlock hsd hst hdt (max (τ.arity R) 1) v acc x hsrc hdst]
    set y := tapeSet (tapeSet x tmp ((v ^ max (τ.arity R) 1 : ℕ) : K)) dst
      (((acc + v ^ max (τ.arity R) 1 * 2 : ℕ) : K))
    have hsrc' : y src = (v : K) := by
      rw [tapeSet_apply_ne _ hsd, tapeSet_apply_ne _ hst, hsrc]
    have hdst' : y dst = (((acc + v ^ max (τ.arity R) 1 * 2 : ℕ) : K)) := by simp [y]
    obtain ⟨tval, hrec⟩ := ih (acc + v ^ max (τ.arity R) 1 * 2) y hsrc' hdst'
    refine ⟨tval, ?_⟩
    rw [hrec]
    ext i
    simp only [y, List.map_cons, List.sum_cons, tapeSet_apply]
    split_ifs with h1 h2
    · congr 1; omega
    · rfl
    · rfl

theorem applyCompList_evalEncPolyOps {K : Type u} [Semiring K] (τ : RelVocab)
    {src dst tmp : ℤ} (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp)
    (v : ℕ) (x : Tape K) (hsrc : x src = (v : K)) :
    applyCompList (evalEncPolyOps τ src dst tmp) x =
      tapeSet (tapeSet x dst ((encLength τ v : ℕ) : K)) tmp 0 := by
  unfold evalEncPolyOps
  simp only [applyCompList, applyCompList_append, BSSCompOp.apply_const]
  have hsrc0 : tapeSet x dst 0 src = (v : K) := by rw [tapeSet_apply_ne _ hsd, hsrc]
  have hdst0 : tapeSet x dst 0 dst = ((0 : ℕ) : K) := by simp
  obtain ⟨tval, hfm⟩ := applyCompList_flatMap_rels τ hsd hst hdt v (List.finRange τ.numRels)
    0 (tapeSet x dst 0) hsrc0 hdst0
  rw [hfm]
  have hsum : (List.map (fun R : Fin τ.numRels => v ^ max (τ.arity R) 1 * 2)
      (List.finRange τ.numRels)).sum = encLength τ v := by
    rw [encLength_eq_sum]
    exact (Fin.sum_univ_def (fun R : Fin τ.numRels => v ^ max (τ.arity R) 1 * 2)).symm
  rw [zero_add, hsum]
  ext i
  by_cases hi1 : i = tmp
  · subst hi1; simp
  · by_cases hi2 : i = dst
    · subst hi2; simp [tapeSet_apply, hi1]
    · simp [tapeSet_apply, hi1, hi2]

theorem evalEncPolyOps_coords_subset {K : Type u} [Semiring K] (τ : RelVocab)
    (src dst tmp : ℤ) (op : BSSCompOp K) (hop : op ∈ evalEncPolyOps τ src dst tmp)
    (c : ℤ) (hc : c ∈ op.coords) : c = src ∨ c = dst ∨ c = tmp := by
  unfold evalEncPolyOps at hop
  rcases List.mem_cons.mp hop with rfl | htail
  · simp only [BSSCompOp.coords_const, Finset.mem_singleton] at hc; right; left; exact hc
  · rcases List.mem_append.mp htail with hfm | hlast
    · simp only [List.mem_flatMap, List.mem_finRange, true_and] at hfm
      rcases hfm with ⟨R, hR⟩
      rcases List.mem_cons.mp hR with rfl | hR'
      · simp only [BSSCompOp.coords_const, Finset.mem_singleton] at hc; right; right; exact hc
      · rcases List.mem_append.mp hR' with hrep | hadds
        · rcases List.mem_replicate.mp hrep with ⟨_, rfl⟩
          simp only [BSSCompOp.coords_mul, Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl | rfl <;> simp
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hadds
          rcases hadds with rfl | rfl <;>
            · simp only [BSSCompOp.coords_add, Finset.mem_insert, Finset.mem_singleton] at hc
              rcases hc with rfl | rfl | rfl <;> simp
    · simp only [List.mem_singleton] at hlast
      subst hlast
      simp only [BSSCompOp.coords_const, Finset.mem_singleton] at hc; right; right; exact hc

/-- Flat control-state type for the `O(log)` binary-search size decoder. -/
inductive DecodeCtrl : Type
  | init0 | init1 | init2 | init3 | init4
  | p1Copy2 | p1Branch
  | p1True0 | p1True1 | p1True2 | p1True3 | p1True4 | p1True5 | p1True6 | p1True7 | p1True8
  | p1False0 | p1False1 | p1False2
  | p2Check0 | p2Check1 | p2CheckBranch
  | p2Step0 | p2Step1
  | p2Copy2 | p2Branch
  | p2Accept0 | p2Accept1
  | p2Shift0 | p2Shift1 | p2Shift2 | p2Shift3 | p2Shift4 | p2Shift5 | p2Shift6
  | done0 | done1 | done2 | done3
  deriving DecidableEq

private def decodeCtrlToFin : DecodeCtrl → Fin 39
  | .init0 => 0 | .init1 => 1 | .init2 => 2 | .init3 => 3 | .init4 => 4
  | .p1Copy2 => 5 | .p1Branch => 6
  | .p1True0 => 7 | .p1True1 => 8 | .p1True2 => 9 | .p1True3 => 10 | .p1True4 => 11
  | .p1True5 => 12 | .p1True6 => 13 | .p1True7 => 14 | .p1True8 => 15
  | .p1False0 => 16 | .p1False1 => 17 | .p1False2 => 18
  | .p2Check0 => 19 | .p2Check1 => 20 | .p2CheckBranch => 21
  | .p2Step0 => 22 | .p2Step1 => 23
  | .p2Copy2 => 24 | .p2Branch => 25
  | .p2Accept0 => 26 | .p2Accept1 => 27
  | .p2Shift0 => 28 | .p2Shift1 => 29 | .p2Shift2 => 30 | .p2Shift3 => 31
  | .p2Shift4 => 32 | .p2Shift5 => 33 | .p2Shift6 => 34
  | .done0 => 35 | .done1 => 36 | .done2 => 37 | .done3 => 38

private def finToDecodeCtrl (i : Fin 39) : DecodeCtrl :=
  match i.val with
  | 0 => .init0 | 1 => .init1 | 2 => .init2 | 3 => .init3 | 4 => .init4
  | 5 => .p1Copy2 | 6 => .p1Branch
  | 7 => .p1True0 | 8 => .p1True1 | 9 => .p1True2 | 10 => .p1True3 | 11 => .p1True4
  | 12 => .p1True5 | 13 => .p1True6 | 14 => .p1True7 | 15 => .p1True8
  | 16 => .p1False0 | 17 => .p1False1 | 18 => .p1False2
  | 19 => .p2Check0 | 20 => .p2Check1 | 21 => .p2CheckBranch
  | 22 => .p2Step0 | 23 => .p2Step1
  | 24 => .p2Copy2 | 25 => .p2Branch
  | 26 => .p2Accept0 | 27 => .p2Accept1
  | 28 => .p2Shift0 | 29 => .p2Shift1 | 30 => .p2Shift2 | 31 => .p2Shift3
  | 32 => .p2Shift4 | 33 => .p2Shift5 | 34 => .p2Shift6
  | 35 => .done0 | 36 => .done1 | 37 => .done2 | _ => .done3

private instance instFintypeDecodeCtrl : Fintype DecodeCtrl :=
  Fintype.ofEquiv (Fin 39)
    ⟨finToDecodeCtrl, decodeCtrlToFin,
     fun i => by fin_cases i <;> rfl,
     fun s => by cases s <;> rfl⟩

/-- Combined state space of the `O(log)` size-decoding flowchart. -/
abbrev DecodeState (nP₁ nP₂ : ℕ) : Type := DecodeCtrl ⊕ (Fin nP₁ ⊕ Fin nP₂)

/-- Constructive `O(log)` `BSSFlow` decoding `|A|` from `|enc(π)|` in any ordered semiring `K`. -/
def decodeSizeFlow {K : Type u} [Semiring K] [PartialOrder K] (τ : RelVocab) :
    BSSFlow K .ordered
      (DecodeState (evalEncPolyOps (K := K) τ 4 1 5).length
        (evalEncPolyOps (K := K) τ 6 1 5).length) where
  entry := some (.inl .init0)
  inst s :=
    match s with
    | .inl .init0 => .compute (.const 3 0) (some (.inl .init1))
    | .inl .init1 => .compute (.add 3 1 3) (some (.inl .init2))
    | .inl .init2 => .compute (.const (-1) 0) (some (.inl .init3))
    | .inl .init3 => .compute (.const 1 0) (some (.inl .init4))
    | .inl .init4 => .compute (.const 4 1)
        (some (.inr (.inl ⟨0, evalEncPolyOps_length_pos τ 4 1 5⟩)))
    | .inl .p1Copy2 => .compute (.add 2 3 2) (some (.inl .p1Branch))
    | .inl .p1Branch => .branch (some (.inl .p1True0)) (some (.inl .p1False0))
    | .inl .p1True0 => .compute (.const 1 0) (some (.inl .p1True1))
    | .inl .p1True1 => .compute (.const 2 0) (some (.inl .p1True2))
    | .inl .p1True2 => .compute (.add 0 4 0) (some (.inl .p1True3))
    | .inl .p1True3 => .compute (.add 4 4 4) (some (.inl .p1True4))
    | .inl .p1True4 => .compute (.add 5 4 5) (some (.inl .p1True5))
    | .inl .p1True5 => .compute (.const 4 0) (some (.inl .p1True6))
    | .inl .p1True6 => .compute (.add 4 3 4) (some (.inl .p1True7))
    | .inl .p1True7 => .compute (.const 3 0) (some (.inl .p1True8))
    | .inl .p1True8 => .shift .left (some (.inr (.inl ⟨0, evalEncPolyOps_length_pos τ 4 1 5⟩)))
    | .inl .p1False0 => .compute (.const 1 0) (some (.inl .p1False1))
    | .inl .p1False1 => .compute (.const 2 0) (some (.inl .p1False2))
    | .inl .p1False2 => .compute (.const 4 0) (some (.inl .p2Check0))
    | .inl .p2Check0 => .compute (.add 1 (-1) 1) (some (.inl .p2Check1))
    | .inl .p2Check1 => .compute (.const 2 0) (some (.inl .p2CheckBranch))
    | .inl .p2CheckBranch => .branch (some (.inl .done0)) (some (.inl .p2Step0))
    | .inl .p2Step0 => .compute (.const 1 0) (some (.inl .p2Step1))
    | .inl .p2Step1 => .compute (.add 6 4 (-1))
        (some (.inr (.inr ⟨0, evalEncPolyOps_length_pos τ 6 1 5⟩)))
    | .inl .p2Copy2 => .compute (.add 2 3 2) (some (.inl .p2Branch))
    | .inl .p2Branch => .branch (some (.inl .p2Accept0)) (some (.inl .p2Shift0))
    | .inl .p2Accept0 => .compute (.const 4 0) (some (.inl .p2Accept1))
    | .inl .p2Accept1 => .compute (.add 4 6 4) (some (.inl .p2Shift0))
    | .inl .p2Shift0 => .compute (.const 1 0) (some (.inl .p2Shift1))
    | .inl .p2Shift1 => .compute (.const 6 0) (some (.inl .p2Shift2))
    | .inl .p2Shift2 => .compute (.const (-1) 0) (some (.inl .p2Shift3))
    | .inl .p2Shift3 => .compute (.const 3 0) (some (.inl .p2Shift4))
    | .inl .p2Shift4 => .compute (.add 3 4 3) (some (.inl .p2Shift5))
    | .inl .p2Shift5 => .compute (.const 4 0) (some (.inl .p2Shift6))
    | .inl .p2Shift6 => .shift .right (some (.inl .p2Check0))
    | .inl .done0 => .compute (.add 1 4 1) (some (.inl .done1))
    | .inl .done1 => .compute (.const 3 0) (some (.inl .done2))
    | .inl .done2 => .compute (.const 4 0) (some (.inl .done3))
    | .inl .done3 => .compute (.const (-1) 1) none
    | .inr (.inl i) =>
      .compute ((evalEncPolyOps (K := K) τ 4 1 5)[i.val]'i.isLt)
        (if hlt : i.val + 1 < (evalEncPolyOps (K := K) τ 4 1 5).length then
          some (.inr (.inl ⟨i.val + 1, hlt⟩))
         else some (.inl .p1Copy2))
    | .inr (.inr i) =>
      .compute ((evalEncPolyOps (K := K) τ 6 1 5)[i.val]'i.isLt)
        (if hlt : i.val + 1 < (evalEncPolyOps (K := K) τ 6 1 5).length then
          some (.inr (.inr ⟨i.val + 1, hlt⟩))
         else some (.inl .p2Copy2))

/-- Phase-1 invariant tape at depth `j` (head at `pos = j`): cells `[-j .. -1]` store
`1, 2, ..., 2^(j - 1)`, cell `3` stores `(N : K)`, cell `4` stores `(2^j : K)`, and all other
cells are `0`. -/
noncomputable def p1Tape {K : Type u} [Semiring K] (N j : ℕ) : Tape K :=
  tapeOfBounded (-(j : ℤ)) 4
    (fun i =>
      if -(j : ℤ) ≤ i ∧ i ≤ -1 then ((2 ^ (i + (j : ℤ)).toNat : ℕ) : K)
      else if i = 3 then (N : K)
      else if i = 4 then ((2 ^ j : ℕ) : K)
      else 0)
    (fun i hi => by
      have h1 : ¬ (-(j : ℤ) ≤ i ∧ i ≤ -1) := by omega
      have h2 : i ≠ 3 := by omega
      have h3 : i ≠ 4 := by omega
      simp only [h1, h2, h3, ↓reduceIte])

/-- Phase-2 invariant tape at depth `j` (head at `pos = j`): cells `[-j .. -1]` store
`1, 2, ..., 2^(j - 1)`, cell `3` stores `(N : K)`, cell `4` stores `(acc : K)`, and all other
cells are `0`. -/
noncomputable def p2Tape {K : Type u} [Semiring K] (N acc j : ℕ) : Tape K :=
  tapeOfBounded (-(j : ℤ)) 4
    (fun i =>
      if -(j : ℤ) ≤ i ∧ i ≤ -1 then ((2 ^ (i + (j : ℤ)).toNat : ℕ) : K)
      else if i = 3 then (N : K)
      else if i = 4 then (acc : K)
      else 0)
    (fun i hi => by
      have h1 : ¬ (-(j : ℤ) ≤ i ∧ i ≤ -1) := by omega
      have h2 : i ≠ 3 := by omega
      have h3 : i ≠ 4 := by omega
      simp only [h1, h2, h3, ↓reduceIte])

private theorem eval_p1Poly {K : Type u} [Semiring K] [PartialOrder K] (τ : RelVocab)
    {lo hi pos : ℤ} {x' : Tape K} {pos' : ℤ} {t : ℕ}
    (hband : lo ≤ pos + 1 ∧ pos + 5 ≤ hi) :
    ∀ (k : ℕ) (_hk : k ≤ (evalEncPolyOps (K := K) τ 4 1 5).length) (x : Tape K),
      (decodeSizeFlow (K := K) τ).Eval lo hi (some (.inl .p1Copy2))
        (applyCompList ((evalEncPolyOps (K := K) τ 4 1 5).drop k) x) pos x' pos' t →
      (decodeSizeFlow (K := K) τ).Eval lo hi
        (if hlt : k < (evalEncPolyOps (K := K) τ 4 1 5).length then
          some (.inr (.inl ⟨k, hlt⟩)) else some (.inl .p1Copy2))
        x pos x' pos' (t + ((evalEncPolyOps (K := K) τ 4 1 5).length - k)) := by
  intro k hk
  induction hrem : (evalEncPolyOps (K := K) τ 4 1 5).length - k generalizing k with
  | zero =>
    intro x hcont
    have hkn : ¬ k < (evalEncPolyOps (K := K) τ 4 1 5).length := by omega
    have hdrop : (evalEncPolyOps (K := K) τ 4 1 5).drop k = [] := List.drop_eq_nil_of_le (by omega)
    rw [add_zero]
    simp only [hkn, ↓reduceDIte]
    rw [hdrop] at hcont
    exact hcont
  | succ r ih =>
    intro x hcont
    have hklt : k < (evalEncPolyOps (K := K) τ 4 1 5).length := by omega
    simp only [hklt, ↓reduceDIte]
    have hdrop : (evalEncPolyOps (K := K) τ 4 1 5).drop k =
        ((evalEncPolyOps (K := K) τ 4 1 5)[k]'hklt) ::
          (evalEncPolyOps (K := K) τ 4 1 5).drop (k + 1) := List.drop_eq_getElem_cons hklt
    rw [hdrop, applyCompList] at hcont
    have hstep := ih (k + 1) (by omega) (by omega)
      (((evalEncPolyOps (K := K) τ 4 1 5)[k]'hklt).apply x) hcont
    rw [show t + (r + 1) = (t + r) + 1 by omega]
    refine .step (fun j hj => ?_) ?_
    · have hmem : (evalEncPolyOps (K := K) τ 4 1 5)[k]'hklt ∈ evalEncPolyOps (K := K) τ 4 1 5 :=
        List.getElem_mem hklt
      have hcoord : j = 4 ∨ j = 1 ∨ j = 5 :=
        evalEncPolyOps_coords_subset τ 4 1 5 ((evalEncPolyOps (K := K) τ 4 1 5)[k]'hklt) hmem j
          (by simpa only [BSSFlow.stateCoords_match, decodeSizeFlow] using hj)
      rcases hcoord with rfl | rfl | rfl <;> omega
    · simpa only [BSSFlow.stepState_match, decodeSizeFlow] using hstep

private theorem eval_p2Poly {K : Type u} [Semiring K] [PartialOrder K] (τ : RelVocab)
    {lo hi pos : ℤ} {x' : Tape K} {pos' : ℤ} {t : ℕ}
    (hband : lo ≤ pos + 1 ∧ pos + 6 ≤ hi) :
    ∀ (k : ℕ) (_hk : k ≤ (evalEncPolyOps (K := K) τ 6 1 5).length) (x : Tape K),
      (decodeSizeFlow (K := K) τ).Eval lo hi (some (.inl .p2Copy2))
        (applyCompList ((evalEncPolyOps (K := K) τ 6 1 5).drop k) x) pos x' pos' t →
      (decodeSizeFlow (K := K) τ).Eval lo hi
        (if hlt : k < (evalEncPolyOps (K := K) τ 6 1 5).length then
          some (.inr (.inr ⟨k, hlt⟩)) else some (.inl .p2Copy2))
        x pos x' pos' (t + ((evalEncPolyOps (K := K) τ 6 1 5).length - k)) := by
  intro k hk
  induction hrem : (evalEncPolyOps (K := K) τ 6 1 5).length - k generalizing k with
  | zero =>
    intro x hcont
    have hkn : ¬ k < (evalEncPolyOps (K := K) τ 6 1 5).length := by omega
    have hdrop : (evalEncPolyOps (K := K) τ 6 1 5).drop k = [] := List.drop_eq_nil_of_le (by omega)
    rw [add_zero]
    simp only [hkn, ↓reduceDIte]
    rw [hdrop] at hcont
    exact hcont
  | succ r ih =>
    intro x hcont
    have hklt : k < (evalEncPolyOps (K := K) τ 6 1 5).length := by omega
    simp only [hklt, ↓reduceDIte]
    have hdrop : (evalEncPolyOps (K := K) τ 6 1 5).drop k =
        ((evalEncPolyOps (K := K) τ 6 1 5)[k]'hklt) ::
          (evalEncPolyOps (K := K) τ 6 1 5).drop (k + 1) := List.drop_eq_getElem_cons hklt
    rw [hdrop, applyCompList] at hcont
    have hstep := ih (k + 1) (by omega) (by omega)
      (((evalEncPolyOps (K := K) τ 6 1 5)[k]'hklt).apply x) hcont
    rw [show t + (r + 1) = (t + r) + 1 by omega]
    refine .step (fun j hj => ?_) ?_
    · have hmem : (evalEncPolyOps (K := K) τ 6 1 5)[k]'hklt ∈ evalEncPolyOps (K := K) τ 6 1 5 :=
        List.getElem_mem hklt
      have hcoord : j = 6 ∨ j = 1 ∨ j = 5 :=
        evalEncPolyOps_coords_subset τ 6 1 5 ((evalEncPolyOps (K := K) τ 6 1 5)[k]'hklt) hmem j
          (by simpa only [BSSFlow.stateCoords_match, decodeSizeFlow] using hj)
      rcases hcoord with rfl | rfl | rfl <;> omega
    · simpa [BSSFlow.stepState_match, decodeSizeFlow] using hstep

private theorem eval_p2Loop {K : Type u} [Semiring K] [PartialOrder K]
    (hcast : ∀ a b : ℕ, (a : K) ≤ (b : K) ↔ a ≤ b)
    (τ : RelVocab) (hmono : StrictMono (encLength τ))
    {m : ℕ} {lo hi : ℤ} :
    ∀ (j acc : ℕ), acc ≤ m → m < acc + 2 ^ j →
      lo ≤ -1 → (j : ℤ) + 6 ≤ hi →
      ∃ t ≤ j * ((evalEncPolyOps (K := K) τ 6 1 5).length + 16) + 7,
        (decodeSizeFlow (K := K) τ).Eval lo hi (some (.inl .p2Check0))
          (p2Tape (encLength τ m) acc j) (j : ℤ) (inputMap [(m : K)]) 0 t := by
  classical
  set N := encLength τ m
  intro j
  induction j with
  | zero =>
    intro acc hle hlt hlo hhi
    have hacc : acc = m := by omega
    subst acc
    refine ⟨7, by omega, ?_⟩
    set x0 : Tape K := p2Tape N m 0
    have hx0m1 : x0 (-1) = 0 := by simp [x0, p2Tape]
    have hx01 : x0 1 = 0 := by simp [x0, p2Tape]
    have hx04 : x0 4 = (m : K) := by simp [x0, p2Tape]
    refine .step (fun c hc => by
      simp only [BSSFlow.stateCoords_match, decodeSizeFlow, BSSCompOp.coords_add,
        Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl <;> omega) ?_
    simp only [BSSFlow.stepState_match, decodeSizeFlow, BSSCompOp.apply_add, hx0m1, hx01, add_zero]
    refine .step (fun c hc => by
      simp only [BSSFlow.stateCoords_match, BSSCompOp.coords_const,
        Finset.mem_singleton] at hc; subst hc; omega) ?_
    simp only [BSSFlow.stepState_match, BSSCompOp.apply_const]
    refine .step (fun c hc => by
      simp only [BSSFlow.stateCoords_match, Finset.mem_insert,
        Finset.mem_singleton] at hc; rcases hc with rfl | rfl <;> omega) ?_
    have hcond : (BranchOrder.ordered (K := K)).branchCond
        (tapeSet (tapeSet x0 1 0) 2 0 1) (tapeSet (tapeSet x0 1 0) 2 0 2) := by
      simp [BranchOrder.branchCond_ordered, tapeSet_apply]
    simp only [BSSFlow.stepState_match, hcond, ↓reduceIte]
    refine .step (fun c hc => by
      simp only [BSSFlow.stateCoords_match, BSSCompOp.coords_add,
        Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl <;> omega) ?_
    simp only [BSSFlow.stepState_match, BSSCompOp.apply_add]
    refine .step (fun c hc => by
      simp only [BSSFlow.stateCoords_match, BSSCompOp.coords_const,
        Finset.mem_singleton] at hc; subst hc; omega) ?_
    simp only [BSSFlow.stepState_match, BSSCompOp.apply_const]
    refine .step (fun c hc => by
      simp only [BSSFlow.stateCoords_match, BSSCompOp.coords_const,
        Finset.mem_singleton] at hc; subst hc; omega) ?_
    simp only [BSSFlow.stepState_match, BSSCompOp.apply_const]
    refine .step (fun c hc => by
      simp only [BSSFlow.stateCoords_match, BSSCompOp.coords_const,
        Finset.mem_singleton] at hc; subst hc; omega) ?_
    simp only [BSSFlow.stepState_match, BSSCompOp.apply_const]
    have hfin : tapeSet (tapeSet (tapeSet (tapeSet (tapeSet (tapeSet x0 1 0) 2 0) 1
        ((tapeSet (tapeSet x0 1 0) 2 0) 4 + (tapeSet (tapeSet x0 1 0) 2 0) 1)) 3 0) 4 0) (-1) 1 =
        inputMap [(m : K)] := by
      ext i
      by_cases hm1 : i = -1
      · subst hm1
        simp only [tapeSet_apply_same]
        exact (inputMap_apply_neg [(m : K)] (by simp) (by omega)).symm
      · by_cases h4 : i = 4
        · subst h4
          simp only [tapeSet_apply_ne _ hm1, tapeSet_apply_same]
          exact (inputMap_apply_gt [(m : K)] (by simp)).symm
        · by_cases h3 : i = 3
          · subst h3
            simp only [tapeSet_apply_ne _ hm1, tapeSet_apply_ne _ h4, tapeSet_apply_same]
            exact (inputMap_apply_gt [(m : K)] (by simp)).symm
          · by_cases h1 : i = 1
            · subst h1
              simp only [tapeSet_apply_ne _ hm1, tapeSet_apply_ne _ h4, tapeSet_apply_ne _ h3,
                tapeSet_apply_same, tapeSet_apply, show (4 : ℤ) ≠ 2 by decide,
                show (4 : ℤ) ≠ 1 by decide, show (1 : ℤ) ≠ 2 by decide, ↓reduceIte, hx04, add_zero]
              exact (inputMap_apply_pos [(m : K)] (k := 0) (by simp)).symm
            · simp only [tapeSet_apply, hm1, h4, h3, h1, ↓reduceIte]
              have hx0i : x0 i = 0 := by
                simp only [x0, p2Tape, tapeOfBounded_apply]; split_ifs <;> first | omega | rfl
              have hzero : inputMap [(m : K)] i = 0 := by
                rcases lt_trichotomy i (-1) with hlt' | rfl | hgt'
                · exact inputMap_apply_lt [(m : K)] (by simpa using hlt')
                · exact False.elim (hm1 rfl)
                · by_cases hi0 : i = 0
                  · subst hi0; exact inputMap_apply_zero _
                  · exact inputMap_apply_gt [(m : K)] (by simp; omega)
              rw [hzero]
              split_ifs <;> first | exact hx0i | rfl
    rw [hfin]
    exact .exit _ _
  | succ j ih =>
    intro acc hle hlt hlo hhi
    set x0 := p2Tape (K := K) N acc (j + 1)
    have hx0m1 : x0 (-1) = ((2 ^ j : ℕ) : K) := by
      simp only [x0, p2Tape, tapeOfBounded_apply]
      have h1 : -((j + 1 : ℕ) : ℤ) ≤ -1 ∧ (-1 : ℤ) ≤ -1 := by omega
      simp only [h1, and_self, ↓reduceIte]
      have hidx : ((-1 : ℤ) + ((j + 1 : ℕ) : ℤ)).toNat = j := by omega
      rw [hidx]
    have hx01 : x0 1 = 0 := by
      simp only [x0, p2Tape, tapeOfBounded_apply]; split_ifs <;> first | omega | rfl
    have hx02 : x0 2 = 0 := by
      simp only [x0, p2Tape, tapeOfBounded_apply]; split_ifs <;> first | omega | rfl
    have hx03 : x0 3 = (N : K) := by
      simp only [x0, p2Tape, tapeOfBounded_apply]; split_ifs <;> first | omega | rfl
    have hx04 : x0 4 = (acc : K) := by
      simp only [x0, p2Tape, tapeOfBounded_apply]; split_ifs <;> first | omega | rfl
    set cand := acc + 2 ^ j
    set acc' := if cand ≤ m then cand else acc
    have hacc'_le : acc' ≤ m := by dsimp only [acc']; split_ifs <;> omega
    have hacc'_lt : m < acc' + 2 ^ j := by
      dsimp only [acc']; split_ifs <;> simp only [cand] at * <;> rw [pow_succ] at hlt <;> omega
    obtain ⟨tRec, htRec, hRec⟩ := ih acc' hacc'_le hacc'_lt hlo (by omega)
    have hshiftTape :
        ∀ (y : Tape K),
          (∀ i : ℤ, i ≠ 1 → i ≠ 2 → i ≠ 3 → i ≠ 4 → i ≠ 5 → i ≠ 6 → y i = x0 i) →
          y 2 = (N : K) → y 4 = (acc' : K) → y 5 = 0 →
          shiftRight (tapeSet (tapeSet (tapeSet (tapeSet (tapeSet (tapeSet y 1 0) 6 0) (-1) 0) 3 0)
            3 (acc' : K)) 4 0) = p2Tape N acc' j := by
      intro y hy hy2 hy4 hy5
      ext i
      rw [shiftRight_apply]
      simp only [tapeSet_apply]
      split_ifs with h4 h3 hm1 h6 h1
      · simp only [p2Tape, tapeOfBounded_apply]; split_ifs <;> first | omega | rfl
      · simp only [p2Tape, tapeOfBounded_apply]; split_ifs <;> first | omega | rfl
      · simp only [p2Tape, tapeOfBounded_apply]; split_ifs <;> first | omega | rfl
      · simp only [p2Tape, tapeOfBounded_apply]; split_ifs <;> first | omega | rfl
      · simp only [p2Tape, tapeOfBounded_apply]; split_ifs <;> first | omega | rfl
      · by_cases hi2 : i - 1 = 2
        · rw [hi2, hy2]
          have hi3 : i = 3 := by omega
          subst hi3; simp only [p2Tape, tapeOfBounded_apply]; split_ifs <;> first | omega | rfl
        · by_cases hi5 : i - 1 = 5
          · rw [hi5, hy5]
            have hi6 : i = 6 := by omega
            subst hi6; simp only [p2Tape, tapeOfBounded_apply]; split_ifs <;> first | omega | rfl
          · rw [hy (i - 1) h1 hi2 h3 h4 hi5 h6]
            simp only [x0, p2Tape, tapeOfBounded_apply]
            split_ifs <;> first | omega | rfl | (congr 2; omega)
    have evalShift (y : Tape K)
        (hy : ∀ i : ℤ, i ≠ 1 → i ≠ 2 → i ≠ 3 → i ≠ 4 → i ≠ 5 → i ≠ 6 → y i = x0 i)
        (hy2 : y 2 = (N : K)) (hy4 : y 4 = (acc' : K)) (hy5 : y 5 = 0) :
        (decodeSizeFlow (K := K) τ).Eval lo hi (some (.inl .p2Shift0)) y ((j + 1 : ℕ) : ℤ)
          (inputMap [(m : K)]) 0 (tRec + 7) := by
      refine .step (fun c hc => by
        simp only [BSSFlow.stateCoords_match, decodeSizeFlow, BSSCompOp.coords_const,
          Finset.mem_singleton] at hc; subst hc; omega) ?_
      simp only [BSSFlow.stepState_match, decodeSizeFlow, BSSCompOp.apply_const]
      refine .step (fun c hc => by
        simp only [BSSFlow.stateCoords_match, BSSCompOp.coords_const,
          Finset.mem_singleton] at hc; subst hc; omega) ?_
      simp only [BSSFlow.stepState_match, BSSCompOp.apply_const]
      refine .step (fun c hc => by
        simp only [BSSFlow.stateCoords_match, BSSCompOp.coords_const,
          Finset.mem_singleton] at hc; subst hc; omega) ?_
      simp only [BSSFlow.stepState_match, BSSCompOp.apply_const]
      refine .step (fun c hc => by
        simp only [BSSFlow.stateCoords_match, BSSCompOp.coords_const,
          Finset.mem_singleton] at hc; subst hc; omega) ?_
      simp only [BSSFlow.stepState_match, BSSCompOp.apply_const]
      refine .step (fun c hc => by
        simp only [BSSFlow.stateCoords_match, BSSCompOp.coords_add,
          Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl | rfl <;> omega) ?_
      simp only [BSSFlow.stepState_match, BSSCompOp.apply_add]
      have h4val : (tapeSet (tapeSet (tapeSet (tapeSet y 1 0) 6 0) (-1) 0) 3 0) 4 +
          (tapeSet (tapeSet (tapeSet (tapeSet y 1 0) 6 0) (-1) 0) 3 0) 3 = (acc' : K) := by
        simp [tapeSet_apply, hy4]
      rw [h4val]
      refine .step (fun c hc => by
        simp only [BSSFlow.stateCoords_match, BSSCompOp.coords_const,
          Finset.mem_singleton] at hc; subst hc; omega) ?_
      simp only [BSSFlow.stepState_match, BSSCompOp.apply_const]
      refine .step (fun c hc => by
        simp only [BSSFlow.stateCoords_match, Finset.mem_singleton] at hc; subst hc; omega)
        ?_
      simp only [BSSFlow.stepState_match, BSSShiftDir.apply_right,
        BSSShiftDir.delta_right]
      have hpos : ((j + 1 : ℕ) : ℤ) + -1 = (j : ℤ) := by omega
      rw [hpos, hshiftTape y hy hy2 hy4 hy5]
      exact hRec
    -- Set up the polynomial evaluation and branch
    set x_cand := tapeSet (tapeSet (tapeSet (tapeSet x0 1 ((2 ^ j : ℕ) : K)) 2 0) 1 0) 6
      (cand : K)
    have hxcand6 : x_cand 6 = (cand : K) := by simp [x_cand]
    have hpolyEq : applyCompList (evalEncPolyOps τ 6 1 5) x_cand =
        tapeSet (tapeSet x_cand 1 ((encLength τ cand : ℕ) : K)) 5 0 :=
      applyCompList_evalEncPolyOps τ (by decide) (by decide) (by decide) cand x_cand hxcand6
    set yPoly := tapeSet (tapeSet x_cand 1 ((encLength τ cand : ℕ) : K)) 5 0
    have hyPoly2 : yPoly 2 = 0 := by simp [yPoly, x_cand, tapeSet_apply]
    have hyPoly3 : yPoly 3 = (N : K) := by simp [yPoly, x_cand, tapeSet_apply, hx03]
    set yBr := tapeSet yPoly 2 (N : K)
    have hyBr1 : yBr 1 = ((encLength τ cand : ℕ) : K) := by simp [yBr, yPoly, tapeSet_apply]
    have hyBr2 : yBr 2 = (N : K) := by simp [yBr]
    have hyBr4 : yBr 4 = (acc : K) := by simp [yBr, yPoly, x_cand, tapeSet_apply, hx04]
    have hyBr5 : yBr 5 = 0 := by simp [yBr, yPoly, tapeSet_apply]
    have hyBr6 : yBr 6 = (cand : K) := by simp [yBr, yPoly, x_cand, tapeSet_apply]
    have hyBr_out : ∀ i : ℤ, i ≠ 1 → i ≠ 2 → i ≠ 3 → i ≠ 4 → i ≠ 5 → i ≠ 6 → yBr i = x0 i := by
      intro i h1 h2 h3 h4 h5 h6
      simp [yBr, yPoly, x_cand, tapeSet_apply, h1, h2, h5, h6]
    have hbr_eval : ∃ tBr ≤ tRec + 11,
        (decodeSizeFlow (K := K) τ).Eval lo hi (some (.inl .p2Copy2)) yPoly ((j + 1 : ℕ) : ℤ)
          (inputMap [(m : K)]) 0 tBr := by
      have hcond_iff : (BranchOrder.ordered (K := K)).branchCond (yBr 1) (yBr 2) ↔ cand ≤ m := by
        rw [hyBr1, hyBr2, BranchOrder.branchCond_ordered, hcast, hmono.le_iff_le]
      by_cases hcm : cand ≤ m
      · have hacc'_eq : acc' = cand := by simp [acc', hcm]
        have hcond : (BranchOrder.ordered (K := K)).branchCond (yBr 1) (yBr 2) :=
          hcond_iff.mpr hcm
        refine ⟨(tRec + 7) + 4, by omega, ?_⟩
        refine .step (fun c hc => by
          simp only [BSSFlow.stateCoords_match, decodeSizeFlow, BSSCompOp.coords_add,
            Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl | rfl <;> omega) ?_
        simp only [BSSFlow.stepState_match, decodeSizeFlow, BSSCompOp.apply_add, hyPoly3, hyPoly2,
          add_zero]
        refine .step (fun c hc => by
          simp only [BSSFlow.stateCoords_match, Finset.mem_insert,
            Finset.mem_singleton] at hc; rcases hc with rfl | rfl <;> omega) ?_
        simp only [BSSFlow.stepState_match, show tapeSet yPoly 2 (N : K) = yBr from rfl,
          hcond, ↓reduceIte]
        refine .step (fun c hc => by
          simp only [BSSFlow.stateCoords_match, BSSCompOp.coords_const,
            Finset.mem_singleton] at hc; subst hc; omega) ?_
        simp only [BSSFlow.stepState_match, BSSCompOp.apply_const]
        refine .step (fun c hc => by
          simp only [BSSFlow.stateCoords_match, BSSCompOp.coords_add,
            Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl | rfl <;> omega) ?_
        simp only [BSSFlow.stepState_match, BSSCompOp.apply_add]
        have hset4 : tapeSet (tapeSet yBr 4 0) 4 ((tapeSet yBr 4 0) 6 + (tapeSet yBr 4 0) 4) =
            tapeSet yBr 4 (acc' : K) := by
          have hv : (tapeSet yBr 4 0) 6 + (tapeSet yBr 4 0) 4 = (acc' : K) := by
            simp [tapeSet_apply, hyBr6, hacc'_eq]
          rw [hv]
          ext i; simp only [tapeSet_apply]; split_ifs <;> rfl
        rw [hset4]
        exact evalShift (tapeSet yBr 4 (acc' : K))
          (fun i h1 h2 h3 h4 h5 h6 => by
            rw [tapeSet_apply_ne _ h4]; exact hyBr_out i h1 h2 h3 h4 h5 h6)
          (by rw [tapeSet_apply_ne _ (by decide)]; exact hyBr2) (by simp)
          (by rw [tapeSet_apply_ne _ (by decide)]; exact hyBr5)
      · have hacc'_eq : acc' = acc := by simp [acc', hcm]
        have hcond : ¬ (BranchOrder.ordered (K := K)).branchCond (yBr 1) (yBr 2) := by
          rw [hcond_iff]; exact hcm
        refine ⟨(tRec + 7) + 2, by omega, ?_⟩
        refine .step (fun c hc => by
          simp only [BSSFlow.stateCoords_match, decodeSizeFlow, BSSCompOp.coords_add,
            Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl | rfl <;> omega) ?_
        simp only [BSSFlow.stepState_match, decodeSizeFlow, BSSCompOp.apply_add, hyPoly3, hyPoly2,
          add_zero]
        refine .step (fun c hc => by
          simp only [BSSFlow.stateCoords_match, Finset.mem_insert,
            Finset.mem_singleton] at hc; rcases hc with rfl | rfl <;> omega) ?_
        simp only [BSSFlow.stepState_match, show tapeSet yPoly 2 (N : K) = yBr from rfl,
          hcond, ↓reduceIte]
        exact evalShift yBr hyBr_out hyBr2 (hacc'_eq ▸ hyBr4) hyBr5
    obtain ⟨tBr, htBr, hBr⟩ := hbr_eval
    have hpolyRun := eval_p2Poly (K := K) τ (lo := lo) (hi := hi) (pos := ((j + 1 : ℕ) : ℤ))
      (by omega) 0 (Nat.zero_le _) x_cand (by simpa [hpolyEq] using hBr)
    have h2pos : 0 < (evalEncPolyOps (K := K) τ 6 1 5).length := evalEncPolyOps_length_pos τ 6 1 5
    simp only [h2pos, ↓reduceDIte, Nat.sub_zero] at hpolyRun
    refine ⟨(tBr + (evalEncPolyOps (K := K) τ 6 1 5).length) + 5, ?_, ?_⟩
    · have : (j + 1) * ((evalEncPolyOps (K := K) τ 6 1 5).length + 16) + 7 =
          j * ((evalEncPolyOps (K := K) τ 6 1 5).length + 16) + 7 +
            ((evalEncPolyOps (K := K) τ 6 1 5).length + 16) := by ring
      omega
    refine .step (fun c hc => by
      simp only [BSSFlow.stateCoords_match, decodeSizeFlow, BSSCompOp.coords_add,
        Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl <;> omega) ?_
    simp only [BSSFlow.stepState_match, decodeSizeFlow, BSSCompOp.apply_add, hx0m1, hx01, add_zero]
    refine .step (fun c hc => by
      simp only [BSSFlow.stateCoords_match, BSSCompOp.coords_const,
        Finset.mem_singleton] at hc; subst hc; omega) ?_
    simp only [BSSFlow.stepState_match, BSSCompOp.apply_const]
    refine .step (fun c hc => by
      simp only [BSSFlow.stateCoords_match, Finset.mem_insert,
        Finset.mem_singleton] at hc; rcases hc with rfl | rfl <;> omega) ?_
    have hnot0 : ¬ (BranchOrder.ordered (K := K)).branchCond
        (tapeSet (tapeSet x0 1 ((2 ^ j : ℕ) : K)) 2 0 1)
        (tapeSet (tapeSet x0 1 ((2 ^ j : ℕ) : K)) 2 0 2) := by
      simp only [BranchOrder.branchCond_ordered, tapeSet_apply]
      have h12 : (1 : ℤ) ≠ 2 := by decide
      simp only [h12, ↓reduceIte]
      rw [show (0 : K) = ((0 : ℕ) : K) from Nat.cast_zero.symm, hcast]
      have hpow : 0 < 2 ^ j := Nat.pow_pos (by decide)
      omega
    simp only [BSSFlow.stepState_match, hnot0, ↓reduceIte]
    refine .step (fun c hc => by
      simp only [BSSFlow.stateCoords_match, BSSCompOp.coords_const,
        Finset.mem_singleton] at hc; subst hc; omega) ?_
    simp only [BSSFlow.stepState_match, BSSCompOp.apply_const]
    refine .step (fun c hc => by
      simp only [BSSFlow.stateCoords_match, BSSCompOp.coords_add,
        Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl <;> omega) ?_
    simp only [BSSFlow.stepState_match, BSSCompOp.apply_add]
    have hsum6 : (tapeSet (tapeSet (tapeSet x0 1 ((2 ^ j : ℕ) : K)) 2 0) 1 0) 4 +
        (tapeSet (tapeSet (tapeSet x0 1 ((2 ^ j : ℕ) : K)) 2 0) 1 0) (-1) = (cand : K) := by
      simp [tapeSet_apply, hx04, hx0m1, cand]
    rw [hsum6]
    exact hpolyRun

private theorem eval_p1Loop {K : Type u} [Semiring K] [PartialOrder K]
    (hcast : ∀ a b : ℕ, (a : K) ≤ (b : K) ↔ a ≤ b)
    (τ : RelVocab) (hmono : StrictMono (encLength τ))
    {m L : ℕ} (hLm : m < 2 ^ L) {lo hi : ℤ} (hlo : lo ≤ -1) (hhi : (L : ℤ) + 6 ≤ hi) :
    ∀ (j : ℕ), j ≤ L →
      ∃ t ≤ (L - j) * ((evalEncPolyOps (K := K) τ 4 1 5).length + 11) +
            L * ((evalEncPolyOps (K := K) τ 6 1 5).length + 16) +
            (evalEncPolyOps (K := K) τ 4 1 5).length + 12,
        (decodeSizeFlow (K := K) τ).Eval lo hi
          (some (.inr (.inl ⟨0, evalEncPolyOps_length_pos τ 4 1 5⟩)))
          (p1Tape (encLength τ m) j) (j : ℤ) (inputMap [(m : K)]) 0 t := by
  classical
  set N := encLength τ m
  intro j
  induction hd : L - j generalizing j with
  | zero =>
    intro hjL
    have hjEq : j = L := by omega
    subst j
    have hx4 : p1Tape N L 4 = ((2 ^ L : ℕ) : K) := by
      simp only [p1Tape, tapeOfBounded_apply]; split_ifs <;> first | omega | rfl
    have hpolyEq : applyCompList (evalEncPolyOps τ 4 1 5) (p1Tape N L) =
        tapeSet (tapeSet (p1Tape N L) 1 ((encLength τ (2 ^ L) : ℕ) : K)) 5 0 :=
      applyCompList_evalEncPolyOps τ (by decide) (by decide) (by decide) (2 ^ L) (p1Tape N L) hx4
    set yPoly := tapeSet (tapeSet (p1Tape N L) 1 ((encLength τ (2 ^ L) : ℕ) : K)) 5 0
    have hyPoly2 : yPoly 2 = 0 := by
      simp only [yPoly, p1Tape, tapeSet_apply, tapeOfBounded_apply]
      split_ifs <;> first | omega | rfl
    have hyPoly3 : yPoly 3 = (N : K) := by
      simp only [yPoly, p1Tape, tapeSet_apply, tapeOfBounded_apply]
      split_ifs <;> first | omega | rfl
    set yBr := tapeSet yPoly 2 (N : K)
    have hnot : ¬ (BranchOrder.ordered (K := K)).branchCond (yBr 1) (yBr 2) := by
      have h1 : yBr 1 = ((encLength τ (2 ^ L) : ℕ) : K) := by simp [yBr, yPoly, tapeSet_apply]
      have h2 : yBr 2 = (N : K) := by simp [yBr]
      rw [h1, h2, BranchOrder.branchCond_ordered, hcast, hmono.le_iff_le]
      omega
    obtain ⟨t2, ht2, hP2⟩ := eval_p2Loop hcast τ hmono L 0 (Nat.zero_le m) (by omega) hlo hhi
    have htoP2 : tapeSet (tapeSet (tapeSet yBr 1 0) 2 0) 4 0 = p2Tape N 0 L := by
      ext i
      simp only [yBr, yPoly, p1Tape, p2Tape, tapeSet_apply, tapeOfBounded_apply]
      split_ifs <;> first | omega | rfl | exact Nat.cast_zero.symm
    have hcont : (decodeSizeFlow (K := K) τ).Eval lo hi (some (.inl .p1Copy2)) yPoly (L : ℤ)
        (inputMap [(m : K)]) 0 (t2 + 5) := by
      refine .step (fun c hc => by
        simp only [BSSFlow.stateCoords_match, decodeSizeFlow, BSSCompOp.coords_add,
          Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl | rfl <;> omega) ?_
      simp only [BSSFlow.stepState_match, decodeSizeFlow, BSSCompOp.apply_add, hyPoly3, hyPoly2,
        add_zero]
      refine .step (fun c hc => by
        simp only [BSSFlow.stateCoords_match, Finset.mem_insert,
          Finset.mem_singleton] at hc; rcases hc with rfl | rfl <;> omega) ?_
      simp only [BSSFlow.stepState_match, show tapeSet yPoly 2 (N : K) = yBr from rfl,
        hnot, ↓reduceIte]
      refine .step (fun c hc => by
        simp only [BSSFlow.stateCoords_match, BSSCompOp.coords_const,
          Finset.mem_singleton] at hc; subst hc; omega) ?_
      simp only [BSSFlow.stepState_match, BSSCompOp.apply_const]
      refine .step (fun c hc => by
        simp only [BSSFlow.stateCoords_match, BSSCompOp.coords_const,
          Finset.mem_singleton] at hc; subst hc; omega) ?_
      simp only [BSSFlow.stepState_match, BSSCompOp.apply_const]
      refine .step (fun c hc => by
        simp only [BSSFlow.stateCoords_match, BSSCompOp.coords_const,
          Finset.mem_singleton] at hc; subst hc; omega) ?_
      simp only [BSSFlow.stepState_match, BSSCompOp.apply_const, htoP2]
      exact hP2
    have hrun := eval_p1Poly (K := K) τ (lo := lo) (hi := hi) (pos := (L : ℤ))
      (by omega) 0 (Nat.zero_le _) (p1Tape N L) (by simpa [hpolyEq] using hcont)
    have h1pos : 0 < (evalEncPolyOps (K := K) τ 4 1 5).length := evalEncPolyOps_length_pos τ 4 1 5
    simp only [h1pos, ↓reduceDIte, Nat.sub_zero] at hrun
    exact ⟨t2 + 5 + (evalEncPolyOps (K := K) τ 4 1 5).length, by omega, hrun⟩
  | succ d ih =>
    intro hjL
    have hx4 : p1Tape N j 4 = ((2 ^ j : ℕ) : K) := by
      simp only [p1Tape, tapeOfBounded_apply]; split_ifs <;> first | omega | rfl
    have hpolyEq : applyCompList (evalEncPolyOps τ 4 1 5) (p1Tape N j) =
        tapeSet (tapeSet (p1Tape N j) 1 ((encLength τ (2 ^ j) : ℕ) : K)) 5 0 :=
      applyCompList_evalEncPolyOps τ (by decide) (by decide) (by decide) (2 ^ j) (p1Tape N j) hx4
    set yPoly := tapeSet (tapeSet (p1Tape N j) 1 ((encLength τ (2 ^ j) : ℕ) : K)) 5 0
    have hyPoly2 : yPoly 2 = 0 := by
      simp only [yPoly, p1Tape, tapeSet_apply, tapeOfBounded_apply]
      split_ifs <;> first | omega | rfl
    have hyPoly3 : yPoly 3 = (N : K) := by
      simp only [yPoly, p1Tape, tapeSet_apply, tapeOfBounded_apply]
      split_ifs <;> first | omega | rfl
    set yBr := tapeSet yPoly 2 (N : K)
    by_cases hjm : 2 ^ j ≤ m
    · have hcond : (BranchOrder.ordered (K := K)).branchCond (yBr 1) (yBr 2) := by
        have h1 : yBr 1 = ((encLength τ (2 ^ j) : ℕ) : K) := by simp [yBr, yPoly, tapeSet_apply]
        have h2 : yBr 2 = (N : K) := by simp [yBr]
        rw [h1, h2, BranchOrder.branchCond_ordered, hcast, hmono.le_iff_le]
        exact hjm
      obtain ⟨tNext, htNext, hNext⟩ := ih (j + 1) (by omega) (by omega)
      have hyBr0 : yBr 0 = 0 := by
        simp only [yBr, yPoly, p1Tape, tapeSet_apply, tapeOfBounded_apply]
        split_ifs <;> first | omega | rfl
      have hyBr3 : yBr 3 = (N : K) := by
        simp only [yBr, yPoly, p1Tape, tapeSet_apply, tapeOfBounded_apply]
        split_ifs <;> first | omega | rfl
      have hyBr4 : yBr 4 = ((2 ^ j : ℕ) : K) := by
        simp only [yBr, yPoly, p1Tape, tapeSet_apply, tapeOfBounded_apply]
        split_ifs <;> first | omega | rfl
      have hyBr5 : yBr 5 = 0 := by simp [yBr, yPoly, tapeSet_apply]
      have hnextTape :
          shiftLeft (tapeSet (tapeSet (tapeSet (tapeSet (tapeSet (tapeSet (tapeSet
            (tapeSet yBr 1 0) 2 0) 0 ((2 ^ j : ℕ) : K)) 4 ((2 ^ (j + 1) : ℕ) : K))
            5 ((2 ^ (j + 1) : ℕ) : K)) 4 0) 4 (N : K)) 3 0) = p1Tape N (j + 1) := by
        ext i
        rw [shiftLeft_apply]
        simp only [yBr, yPoly, p1Tape, tapeSet_apply, tapeOfBounded_apply]
        split_ifs <;> first | omega | rfl | (congr 2; omega)
      have hcont : (decodeSizeFlow (K := K) τ).Eval lo hi (some (.inl .p1Copy2)) yPoly (j : ℤ)
          (inputMap [(m : K)]) 0 (tNext + 11) := by
        refine .step (fun c hc => by
          simp only [BSSFlow.stateCoords_match, decodeSizeFlow, BSSCompOp.coords_add,
            Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl | rfl <;> omega) ?_
        simp only [BSSFlow.stepState_match, decodeSizeFlow, BSSCompOp.apply_add, hyPoly3, hyPoly2,
          add_zero]
        refine .step (fun c hc => by
          simp only [BSSFlow.stateCoords_match, Finset.mem_insert,
            Finset.mem_singleton] at hc; rcases hc with rfl | rfl <;> omega) ?_
        simp only [BSSFlow.stepState_match, show tapeSet yPoly 2 (N : K) = yBr from rfl,
          hcond, ↓reduceIte]
        refine .step (fun c hc => by
          simp only [BSSFlow.stateCoords_match, BSSCompOp.coords_const,
            Finset.mem_singleton] at hc; subst hc; omega) ?_
        simp only [BSSFlow.stepState_match, BSSCompOp.apply_const]
        refine .step (fun c hc => by
          simp only [BSSFlow.stateCoords_match, BSSCompOp.coords_const,
            Finset.mem_singleton] at hc; subst hc; omega) ?_
        simp only [BSSFlow.stepState_match, BSSCompOp.apply_const]
        refine .step (fun c hc => by
          simp only [BSSFlow.stateCoords_match, BSSCompOp.coords_add,
            Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl | rfl <;> omega) ?_
        simp only [BSSFlow.stepState_match, BSSCompOp.apply_add]
        have hv0 : (tapeSet (tapeSet yBr 1 0) 2 0) 4 + (tapeSet (tapeSet yBr 1 0) 2 0) 0 =
            ((2 ^ j : ℕ) : K) := by simp [tapeSet_apply, hyBr4, hyBr0]
        rw [hv0]
        refine .step (fun c hc => by
          simp only [BSSFlow.stateCoords_match, BSSCompOp.coords_add,
            Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl | rfl <;> omega) ?_
        simp only [BSSFlow.stepState_match, BSSCompOp.apply_add]
        have hv4 : (tapeSet (tapeSet (tapeSet yBr 1 0) 2 0) 0 ((2 ^ j : ℕ) : K)) 4 +
            (tapeSet (tapeSet (tapeSet yBr 1 0) 2 0) 0 ((2 ^ j : ℕ) : K)) 4 =
            ((2 ^ (j + 1) : ℕ) : K) := by
          simp only [tapeSet_apply, show (4 : ℤ) ≠ 0 by decide, show (4 : ℤ) ≠ 2 by decide,
            show (4 : ℤ) ≠ 1 by decide, ↓reduceIte, hyBr4, ← Nat.cast_add, pow_succ, mul_two]
        rw [hv4]
        refine .step (fun c hc => by
          simp only [BSSFlow.stateCoords_match, BSSCompOp.coords_add,
            Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl | rfl <;> omega) ?_
        simp only [BSSFlow.stepState_match, BSSCompOp.apply_add]
        have hv5 : (tapeSet (tapeSet (tapeSet (tapeSet yBr 1 0) 2 0) 0 ((2 ^ j : ℕ) : K)) 4
            ((2 ^ (j + 1) : ℕ) : K)) 4 +
            (tapeSet (tapeSet (tapeSet (tapeSet yBr 1 0) 2 0) 0 ((2 ^ j : ℕ) : K)) 4
            ((2 ^ (j + 1) : ℕ) : K)) 5 = ((2 ^ (j + 1) : ℕ) : K) := by
          simp [tapeSet_apply, hyBr5]
        rw [hv5]
        refine .step (fun c hc => by
          simp only [BSSFlow.stateCoords_match, BSSCompOp.coords_const,
            Finset.mem_singleton] at hc; subst hc; omega) ?_
        simp only [BSSFlow.stepState_match, BSSCompOp.apply_const]
        refine .step (fun c hc => by
          simp only [BSSFlow.stateCoords_match, BSSCompOp.coords_add,
            Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl | rfl <;> omega) ?_
        simp only [BSSFlow.stepState_match, BSSCompOp.apply_add]
        have hv4' : (tapeSet (tapeSet (tapeSet (tapeSet (tapeSet (tapeSet yBr 1 0) 2 0) 0
            ((2 ^ j : ℕ) : K)) 4 ((2 ^ (j + 1) : ℕ) : K)) 5 ((2 ^ (j + 1) : ℕ) : K)) 4 0) 3 +
            (tapeSet (tapeSet (tapeSet (tapeSet (tapeSet (tapeSet yBr 1 0) 2 0) 0
            ((2 ^ j : ℕ) : K)) 4 ((2 ^ (j + 1) : ℕ) : K)) 5 ((2 ^ (j + 1) : ℕ) : K)) 4 0) 4 =
            (N : K) := by
          simp [tapeSet_apply, hyBr3]
        rw [hv4']
        refine .step (fun c hc => by
          simp only [BSSFlow.stateCoords_match, BSSCompOp.coords_const,
            Finset.mem_singleton] at hc; subst hc; omega) ?_
        simp only [BSSFlow.stepState_match, BSSCompOp.apply_const]
        refine .step (fun c hc => by
          simp only [BSSFlow.stateCoords_match, Finset.mem_singleton] at hc; subst hc; omega) ?_
        simp only [BSSFlow.stepState_match, BSSShiftDir.apply_left,
          BSSShiftDir.delta_left]
        rw [hnextTape]
        exact hNext
      have hrun := eval_p1Poly (K := K) τ (lo := lo) (hi := hi) (pos := (j : ℤ))
        (by omega) 0 (Nat.zero_le _) (p1Tape N j) (by simpa [hpolyEq] using hcont)
      have h1pos : 0 < (evalEncPolyOps (K := K) τ 4 1 5).length := evalEncPolyOps_length_pos τ 4 1 5
      simp only [h1pos, ↓reduceDIte, Nat.sub_zero] at hrun
      refine ⟨tNext + 11 + (evalEncPolyOps (K := K) τ 4 1 5).length, ?_, hrun⟩
      have hmul : (d + 1) * ((evalEncPolyOps (K := K) τ 4 1 5).length + 11) =
          d * ((evalEncPolyOps (K := K) τ 4 1 5).length + 11) +
            ((evalEncPolyOps (K := K) τ 4 1 5).length + 11) := by ring
      omega
    · have hnot : ¬ (BranchOrder.ordered (K := K)).branchCond (yBr 1) (yBr 2) := by
        have h1 : yBr 1 = ((encLength τ (2 ^ j) : ℕ) : K) := by simp [yBr, yPoly, tapeSet_apply]
        have h2 : yBr 2 = (N : K) := by simp [yBr]
        rw [h1, h2, BranchOrder.branchCond_ordered, hcast, hmono.le_iff_le]
        exact hjm
      obtain ⟨t2, ht2, hP2⟩ := eval_p2Loop hcast τ hmono (lo := lo) (hi := hi) j 0
        (Nat.zero_le m) (by omega) hlo (by omega)
      have htoP2 : tapeSet (tapeSet (tapeSet yBr 1 0) 2 0) 4 0 = p2Tape N 0 j := by
        ext i
        simp only [yBr, yPoly, p1Tape, p2Tape, tapeSet_apply, tapeOfBounded_apply]
        split_ifs <;> first | omega | rfl | exact Nat.cast_zero.symm
      have hcont : (decodeSizeFlow (K := K) τ).Eval lo hi (some (.inl .p1Copy2)) yPoly (j : ℤ)
          (inputMap [(m : K)]) 0 (t2 + 5) := by
        refine .step (fun c hc => by
          simp only [BSSFlow.stateCoords_match, decodeSizeFlow, BSSCompOp.coords_add,
            Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl | rfl <;> omega) ?_
        simp only [BSSFlow.stepState_match, decodeSizeFlow, BSSCompOp.apply_add, hyPoly3, hyPoly2,
          add_zero]
        refine .step (fun c hc => by
          simp only [BSSFlow.stateCoords_match, Finset.mem_insert,
            Finset.mem_singleton] at hc; rcases hc with rfl | rfl <;> omega) ?_
        simp only [BSSFlow.stepState_match, show tapeSet yPoly 2 (N : K) = yBr from rfl,
          hnot, ↓reduceIte]
        refine .step (fun c hc => by
          simp only [BSSFlow.stateCoords_match, BSSCompOp.coords_const,
            Finset.mem_singleton] at hc; subst hc; omega) ?_
        simp only [BSSFlow.stepState_match, BSSCompOp.apply_const]
        refine .step (fun c hc => by
          simp only [BSSFlow.stateCoords_match, BSSCompOp.coords_const,
            Finset.mem_singleton] at hc; subst hc; omega) ?_
        simp only [BSSFlow.stepState_match, BSSCompOp.apply_const]
        refine .step (fun c hc => by
          simp only [BSSFlow.stateCoords_match, BSSCompOp.coords_const,
            Finset.mem_singleton] at hc; subst hc; omega) ?_
        simp only [BSSFlow.stepState_match, BSSCompOp.apply_const, htoP2]
        exact hP2
      have hrun := eval_p1Poly (K := K) τ (lo := lo) (hi := hi) (pos := (j : ℤ))
        (by omega) 0 (Nat.zero_le _) (p1Tape N j) (by simpa [hpolyEq] using hcont)
      have h1pos : 0 < (evalEncPolyOps (K := K) τ 4 1 5).length := evalEncPolyOps_length_pos τ 4 1 5
      simp only [h1pos, ↓reduceDIte, Nat.sub_zero] at hrun
      refine ⟨t2 + 5 + (evalEncPolyOps (K := K) τ 4 1 5).length, ?_, hrun⟩
      have hjle : j * ((evalEncPolyOps (K := K) τ 6 1 5).length + 16) ≤
          L * ((evalEncPolyOps (K := K) τ 6 1 5).length + 16) := Nat.mul_le_mul_right _ hjL
      omega

end DecodeInternals

public section

/-! ### Monotonicity and Empty-Vocabulary Non-Identifiability -/

/-- For an empty vocabulary `τ` (`τ.numRels = 0`), `encLength τ m = 0` for every domain size `m`,
so `|A|` cannot be recovered from `|enc(π)|` alone. -/
theorem encLength_eq_zero_of_numRels_zero (τ : RelVocab) (h0 : τ.numRels = 0) (m : ℕ) :
    encLength τ m = 0 := by
  rw [encLength_eq_sum]
  exact Finset.sum_eq_zero fun R _ => Fin.elim0 (h0 ▸ R)

/-- When `τ` is empty (`τ.numRels = 0`), no `BSS_K` machine can recover `m` from
`[(|enc(π)| : K)]`, because `encLength τ 1 = 0 = encLength τ 2`. -/
theorem not_exists_bss_decode_size_of_numRels_zero {K : Type u} [Semiring K] [Nontrivial K]
    (bo : BranchOrder K) (τ : RelVocab) (h0 : τ.numRels = 0) (hne12 : (1 : K) ≠ (2 : K)) :
    ¬ ∃ M : BSSMachine K bo, ∀ m : ℕ, ∃ t : ℕ,
      M.HaltsWith [((encLength τ m : ℕ) : K)] [(m : K)] t := by
  rintro ⟨M, hM⟩
  obtain ⟨t₁, ht₁⟩ := hM 1
  obtain ⟨t₂, ht₂⟩ := hM 2
  rw [encLength_eq_zero_of_numRels_zero τ h0 1] at ht₁
  rw [encLength_eq_zero_of_numRels_zero τ h0 2] at ht₂
  have ht₁' := M.haltsWith_iff.mp (ht₁.mono (le_max_left t₁ t₂))
  have ht₂' := M.haltsWith_iff.mp (ht₂.mono (le_max_right t₁ t₂))
  have heq : ([((1 : ℕ) : K)] : List K) = [((2 : ℕ) : K)] := ht₁'.2.symm.trans ht₂'.2
  simp only [Nat.cast_one, Nat.cast_two] at heq
  exact hne12 (List.cons.inj heq).1

/-- For any nonempty vocabulary `τ`, `encLength τ 0 = 0`. -/
theorem encLength_zero (τ : RelVocab) : encLength τ 0 = 0 := by
  rw [encLength_eq_sum]
  exact Finset.sum_eq_zero fun R _ => by
    have hpos : 0 < max (τ.arity R) 1 := by omega
    simp [Nat.zero_pow hpos]

/-! ### Lemma `lem:decode_A_size` (`main.tex:1028-1038`) -/

/-- **Lemma `lem:decode_A_size` (`main.tex:1028-1038`)**: for every nonempty finite relational
vocabulary `τ` and every ordered semiring `(K, ≤)` whose canonical embedding `ℕ → K` reflects `≤`
(including `ℕ`, `ℤ`, `ℚ`, `ℝ`, `ℝ≥0`), there exist a `BSS_K` machine `M` and a constant `c`
(depending only on `τ`) such that for every finite domain size `m` (and every `K`-interpretation
`π` on a finite linearly ordered domain `A` of size `m`), `M` computes `[(m : K)]` from
`[(|enc(π)| : K)]` in at most `c * (Nat.log 2 (|enc(π)| + 2) + 1)` steps and space. -/
theorem lem_decode_A_size {K : Type u} [Semiring K] [PartialOrder K] [Nontrivial K]
    (hcast : ∀ a b : ℕ, (a : K) ≤ (b : K) ↔ a ≤ b)
    (τ : RelVocab) (hne : 0 < τ.numRels) :
    ∃ (M : BSSMachine K .ordered) (c : ℕ),
      ∀ (m : ℕ),
        ∃ t ≤ c * (Nat.log 2 (encLength τ m + 2) + 1),
          M.HaltsWith [((encLength τ m : ℕ) : K)] [(m : K)] t ∧
          M.spaceUsed [((encLength τ m : ℕ) : K)] t ≤ c * (Nat.log 2 (encLength τ m + 2) + 1) := by
  let nP1 := (evalEncPolyOps (K := K) τ 4 1 5).length
  let nP2 := (evalEncPolyOps (K := K) τ 6 1 5).length
  let c := 2 * nP1 + 2 * nP2 + 60
  refine ⟨(decodeSizeFlow (K := K) τ).toMachine, c, fun m => ?_⟩
  let L := Nat.log 2 (encLength τ m + 2) + 1
  have hLm : m < 2 ^ L := by
    have h2m : 2 * m ≤ encLength τ m := two_mul_le_encLength hne m
    have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (encLength τ m + 2)
    change encLength τ m + 2 < 2 ^ L at hlt
    omega
  have hmono : StrictMono (encLength τ) := encLength_strictMono hne
  obtain ⟨t1, ht1, hP1⟩ := eval_p1Loop hcast τ hmono hLm (lo := -1) (hi := (L : ℤ) + 6)
    (le_refl (-1)) (le_refl ((L : ℤ) + 6)) 0 (Nat.zero_le L)
  have hinitRun : (decodeSizeFlow (K := K) τ).RunsTo
      (inputMap [((encLength τ m : ℕ) : K)]) (inputMap [(m : K)])
      0 0 (-1) ((L : ℤ) + 6) (t1 + 5) := by
    have hfinInit : tapeSet (tapeSet (tapeSet (tapeSet (tapeSet
        (inputMap [((encLength τ m : ℕ) : K)]) 3 0) 3 ((encLength τ m : ℕ) : K)) (-1) 0) 1 0)
        4 1 = p1Tape (encLength τ m) 0 := by
      ext i
      by_cases h4 : i = 4
      · subst h4; simp [p1Tape]
      · by_cases h1 : i = 1
        · subst h1; simp [p1Tape, tapeSet_apply]
        · by_cases hm1 : i = -1
          · subst hm1; simp [p1Tape, tapeSet_apply]
          · by_cases h3 : i = 3
            · subst h3; simp [p1Tape, tapeSet_apply]
            · simp only [tapeSet_apply, h4, h1, hm1, h3, ↓reduceIte]
              have hzero : inputMap [((encLength τ m : ℕ) : K)] i = 0 := by
                rcases lt_trichotomy i (-1) with hlt' | rfl | hgt'
                · exact inputMap_apply_lt _ (by simpa using hlt')
                · exact False.elim (hm1 rfl)
                · by_cases hi0 : i = 0
                  · subst hi0; exact inputMap_apply_zero _
                  · exact inputMap_apply_gt _ (by simp; omega)
              rw [hzero]
              simp only [p1Tape, tapeOfBounded_apply]
              split_ifs <;> first | omega | rfl
    refine .step (fun j hj => by
      simp only [BSSFlow.stateCoords_match, decodeSizeFlow, BSSCompOp.coords_const,
        Finset.mem_singleton] at hj; subst hj; omega) ?_
    simp only [BSSFlow.stepState_match, decodeSizeFlow, BSSCompOp.apply_const]
    refine .step (fun j hj => by
      simp only [BSSFlow.stateCoords_match, BSSCompOp.coords_add,
        Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl <;> omega) ?_
    simp only [BSSFlow.stepState_match, BSSCompOp.apply_add]
    have hv3 : (tapeSet (inputMap [((encLength τ m : ℕ) : K)]) 3 0) 1 +
        (tapeSet (inputMap [((encLength τ m : ℕ) : K)]) 3 0) 3 = ((encLength τ m : ℕ) : K) := by
      rw [tapeSet_apply_ne _ (by decide), tapeSet_apply_same, add_zero]
      exact inputMap_apply_pos [((encLength τ m : ℕ) : K)] (k := 0) (by simp)
    rw [hv3]
    refine .step (fun j hj => by
      simp only [BSSFlow.stateCoords_match, BSSCompOp.coords_const,
        Finset.mem_singleton] at hj; subst hj; omega) ?_
    simp only [BSSFlow.stepState_match, BSSCompOp.apply_const]
    refine .step (fun j hj => by
      simp only [BSSFlow.stateCoords_match, BSSCompOp.coords_const,
        Finset.mem_singleton] at hj; subst hj; omega) ?_
    simp only [BSSFlow.stepState_match, BSSCompOp.apply_const]
    refine .step (fun j hj => by
      simp only [BSSFlow.stateCoords_match, BSSCompOp.coords_const,
        Finset.mem_singleton] at hj; subst hj; omega) ?_
    simp only [BSSFlow.stepState_match, BSSCompOp.apply_const, hfinInit]
    exact hP1
  obtain ⟨hHalt, hSpace⟩ := (decodeSizeFlow (K := K) τ).toMachine_halts_and_space
    [((encLength τ m : ℕ) : K)]
    (inputMap [(m : K)]) 0 (-1) ((L : ℤ) + 6) (t1 + 5) hinitRun.toExecs
  rw [outputMap_inputMap] at hHalt
  rw [outputLength_inputMap] at hSpace
  refine ⟨t1 + 5 + 1, ?_, hHalt, ?_⟩
  · change t1 + 5 + 1 ≤ c * L
    have hbound : c * L = (2 * nP1 + 2 * nP2 + 60) * L := rfl
    have hLpos : 1 ≤ L := Nat.succ_le_succ (Nat.zero_le _)
    have hstep : t1 ≤ L * (nP1 + 11) + L * (nP2 + 16) + nP1 + 12 := by
      simpa only [Nat.sub_zero] using ht1
    nlinarith
  · change (decodeSizeFlow (K := K) τ).toMachine.spaceUsed [((encLength τ m : ℕ) : K)]
        (t1 + 5 + 1) ≤ c * L
    have hbandNat : (((L : ℤ) + 6) - (-1) + 1).toNat = L + 8 := by omega
    rw [hbandNat] at hSpace
    simp only [List.length_singleton] at hSpace
    have hLpos : 1 ≤ L := Nat.succ_le_succ (Nat.zero_le _)
    have hbound : c * L = (2 * nP1 + 2 * nP2 + 60) * L := rfl
    nlinarith

/-- Specialization of `lem_decode_A_size` to any Mathlib `IsStrictOrderedRing` semiring
(including `ℕ`, `ℤ`, `ℚ`, `ℝ`, `ℝ≥0`) with no extra order-embedding hypothesis. -/
theorem lem_decode_A_size_orderedRing {K : Type u} [Semiring K] [PartialOrder K]
    [IsStrictOrderedRing K] (τ : RelVocab) (hne : 0 < τ.numRels) :
    ∃ (M : BSSMachine K .ordered) (c : ℕ),
      ∀ (A : Type) [Fintype A] [LinearOrder A] (π : KInterp τ A K),
        ∃ t ≤ c * (Nat.log 2 ((encodeInterp τ π).length + 2) + 1),
          M.HaltsWith [(((encodeInterp τ π).length : ℕ) : K)] [((Fintype.card A : ℕ) : K)] t ∧
          M.spaceUsed [(((encodeInterp τ π).length : ℕ) : K)] t ≤
            c * (Nat.log 2 ((encodeInterp τ π).length + 2) + 1) := by
  obtain ⟨M, c, hM⟩ := lem_decode_A_size (K := K) (fun _ _ => Nat.cast_le) τ hne
  refine ⟨M, c, fun A _ _ π => ?_⟩
  rw [encodeInterp_length]
  exact hM (Fintype.card A)

end

end Papers.arxiv_2502_12939
