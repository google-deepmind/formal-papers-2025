module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoit Cloitre, "A study of a family of
   self-referential sequences", arXiv:2506.18103 (v2), https://arxiv.org/abs/2506.18103.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.BlockSubstitution
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2506_18103.AsymptoticLinearity
public import Papers.arxiv_2506_18103.Defs

/-!
# Combinatorial Connections and Morphic Representations of $S(x, y, z)$

Formalizes Remark 2.3 (characteristic polynomial of the morphic adjacency matrix and its evaluation
at `slopeRoot y z`), Section 6.2 (the complete characterization of $S(1, 2, 4)$ as the positions of
`0` in the infinite fixed point of $0 \mapsto 01, 1 \mapsto 1101$), and Appendix A Table 1 (initial
values of all 26 OEIS hiccup sequences via `hiccupSeq`) from Benoit Cloitre, *A study of a family
of self-referential sequences* (`arXiv:2506.18103v2`). The Section 6.1 Ruskey–Deugau complete
$k$-ary tree forest identity is formalized in `KaryTreeForest`.
-/

public section

namespace Papers.arxiv_2506_18103

/-! ### 1. Morphic Adjacency Matrix (Remark 2.3) -/

/-- The morphic adjacency matrix $M = \begin{pmatrix} z - 1 & y - 1 \\ 1 & 1 \end{pmatrix}$
associated with the sequence family $S(x, y, z)$. -/
@[expose] def morphicAdjMatrix (y z : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => z - 1
    | 0, 1 => y - 1
    | 1, 0 => 1
    | 1, 1 => 1

/-- Entrywise specification of `morphicAdjMatrix`. -/
theorem morphicAdjMatrix_def (y z : ℤ) :
    morphicAdjMatrix y z =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => z - 1
        | 0, 1 => y - 1
        | 1, 0 => 1
        | 1, 1 => 1 := rfl

/-- Characteristic polynomial of `morphicAdjMatrix y z`:
$\det(\lambda I - M) = \lambda^2 - z\lambda - (y - z)$. -/
theorem charpoly_morphicAdjMatrix (y z : ℤ) :
    (morphicAdjMatrix y z).charpoly =
      Polynomial.X ^ 2 - Polynomial.C z * Polynomial.X - Polynomial.C (y - z) := by
  rw [morphicAdjMatrix_def, Matrix.charpoly, Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply, Matrix.of_apply, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_ne (fun _ : Fin 2 ↦ Polynomial.X) (by decide : (0 : Fin 2) ≠ 1),
    Matrix.diagonal_apply_ne (fun _ : Fin 2 ↦ Polynomial.X) (by decide : (1 : Fin 2) ≠ 0),
    zero_sub, map_sub, map_one]
  ring

/-- `slopeRoot y z` is a root of the characteristic polynomial of `morphicAdjMatrix y z`
(Remark 2.3). -/
theorem aeval_slopeRoot_charpoly {y z : ℤ} (hyz : z ≤ y) :
    Polynomial.aeval (slopeRoot y z) (morphicAdjMatrix y z).charpoly = 0 := by
  rw [charpoly_morphicAdjMatrix, map_sub, map_sub, map_pow, map_mul,
    Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.aeval_C]
  simpa only [eq_intCast, Int.cast_sub] using slopeRoot_sq hyz

/-! ### 2. Combinatorics on Words: $S(1, 2, 4)$ and $0 \mapsto 01,\; 1 \mapsto 1101$
(Section 6.2) -/

/-- The binary word morphism $\sigma : 0 \mapsto 01,\; 1 \mapsto 1101$ on `FreeMonoid (Fin 2)`
whose infinite fixed point encodes $S(1, 2, 4)$. -/
@[expose] def wordMorphism0124 : Monoid.End (FreeMonoid (Fin 2)) :=
  FreeMonoid.lift fun a : Fin 2 ↦
    if a = 0 then FreeMonoid.ofList [0, 1] else FreeMonoid.ofList [1, 1, 0, 1]

@[simp]
theorem wordMorphism0124_of_zero :
    wordMorphism0124 (.of 0) = FreeMonoid.ofList [0, 1] := rfl

@[simp]
theorem wordMorphism0124_of_one :
    wordMorphism0124 (.of 1) = FreeMonoid.ofList [1, 1, 0, 1] := rfl

/-- `wordMorphism0124` is prolongable at `0 : Fin 2`. -/
theorem isProlongableAt_wordMorphism0124 :
    FreeMonoid.IsProlongableAt wordMorphism0124 0 := by
  refine FreeMonoid.IsProlongableAt.of_nonErasing (fun a ↦ ?_) ⟨[1], rfl⟩ (by decide)
  fin_cases a <;> decide

/-- The unique right-infinite fixed point of `wordMorphism0124` generated from `0`. -/
noncomputable def fixedWord0124 : ℕ → Fin 2 :=
  FreeMonoid.morphicFixedPoint wordMorphism0124 0 isProlongableAt_wordMorphism0124

/-- Number of occurrences of `0` in the length-`p` prefix `w 0, ..., w (p - 1)` of an infinite
binary word `w : ℕ → Fin 2`. -/
def zeroCountBefore (w : ℕ → Fin 2) (p : ℕ) : ℕ :=
  ((Finset.range p).filter (fun i ↦ w i = 0)).card

@[simp]
theorem zeroCountBefore_zero (w : ℕ → Fin 2) : zeroCountBefore w 0 = 0 := by
  simp [zeroCountBefore]

/-- One-step recurrence for the prefix `0`-count `zeroCountBefore`. -/
theorem zeroCountBefore_succ (w : ℕ → Fin 2) (p : ℕ) :
    zeroCountBefore w (p + 1) = zeroCountBefore w p + if w p = 0 then 1 else 0 := by
  simp only [zeroCountBefore, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

/-- `zeroCountBefore w` is monotone in the prefix length. -/
theorem zeroCountBefore_mono (w : ℕ → Fin 2) : Monotone (zeroCountBefore w) := by
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    rw [zeroCountBefore_succ]
    omega

/-- The number of `0`s in a length-`p` prefix is at most `p`. -/
theorem zeroCountBefore_le (w : ℕ → Fin 2) (p : ℕ) : zeroCountBefore w p ≤ p := by
  calc zeroCountBefore w p
      ≤ (Finset.range p).card := Finset.card_filter_le _ _
    _ = p := Finset.card_range p

private lemma toList_wordMorphism0124_ofList :
    ∀ l : List (Fin 2), (wordMorphism0124 (FreeMonoid.ofList l)).toList =
      l.flatMap fun a : Fin 2 ↦ if a = 0 then [0, 1] else [1, 1, 0, 1]
  | [] => by rw [FreeMonoid.ofList_nil, map_one, FreeMonoid.toList_one, List.flatMap_nil]
  | a :: t => by
    rw [FreeMonoid.ofList_cons, map_mul, FreeMonoid.toList_mul, toList_wordMorphism0124_ofList t,
      List.flatMap_cons]
    rcases a with ⟨_ | _ | _, ha⟩ <;> [rfl; rfl; omega]

private lemma cloitreSeq_ite_of_iff {x y z : ℤ} {n : ℕ} {P : Prop} [Decidable P]
    (hiff : ((n + 1 : ℕ) : ℤ) ∈ prefixSet (cloitreSeq x y z) n ↔ P) :
    (if ((n + 1 : ℕ) : ℤ) ∈ prefixSet (cloitreSeq x y z) n then y else z) = if P then y else z := by
  by_cases h : P
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (hiff.mpr h) hn),
      ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
  · rw [ite_eq_right_iff.mpr (fun hy ↦ absurd (hiff.mp hy) h),
      ite_eq_right_iff.mpr (fun hy ↦ absurd hy h)]

private lemma cloitreSeq_two (x y z : ℤ) :
    cloitreSeq x y z 2 = x + if (2 : ℤ) = x then y else z := by
  rw [show (2 : ℕ) = 0 + 2 from rfl, cloitreSeq_add_two, cloitreSeq_one]
  congr 1
  refine cloitreSeq_ite_of_iff ?_
  rw [mem_prefixSet, show Finset.Icc 1 (0 + 1) = {1} by decide]
  simp [eq_comm]

private lemma cloitreSeq_three (x y z : ℤ) :
    cloitreSeq x y z 3 =
      cloitreSeq x y z 2 +
        if (3 : ℤ) = cloitreSeq x y z 1 ∨ (3 : ℤ) = cloitreSeq x y z 2 then y else z := by
  rw [show (3 : ℕ) = 1 + 2 from rfl, cloitreSeq_add_two]; congr 1; refine cloitreSeq_ite_of_iff ?_
  rw [mem_prefixSet, show Finset.Icc 1 (1 + 1) = {1, 2} by decide]; simp [eq_comm]

private lemma cloitreSeq_four (x y z : ℤ) :
    cloitreSeq x y z 4 =
      cloitreSeq x y z 3 +
        if (4 : ℤ) = cloitreSeq x y z 1 ∨ (4 : ℤ) = cloitreSeq x y z 2 ∨
          (4 : ℤ) = cloitreSeq x y z 3 then y else z := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, cloitreSeq_add_two]; congr 1; refine cloitreSeq_ite_of_iff ?_
  rw [mem_prefixSet, show Finset.Icc 1 (2 + 1) = {1, 2, 3} by decide]; simp [eq_comm]

private lemma cloitreSeq_five (x y z : ℤ) :
    cloitreSeq x y z 5 =
      cloitreSeq x y z 4 +
        if (5 : ℤ) = cloitreSeq x y z 1 ∨ (5 : ℤ) = cloitreSeq x y z 2 ∨
          (5 : ℤ) = cloitreSeq x y z 3 ∨ (5 : ℤ) = cloitreSeq x y z 4 then y else z := by
  rw [show (5 : ℕ) = 3 + 2 from rfl, cloitreSeq_add_two]; congr 1; refine cloitreSeq_ite_of_iff ?_
  rw [mem_prefixSet, show Finset.Icc 1 (3 + 1) = {1, 2, 3, 4} by decide]; simp [eq_comm]

/-- First three iterates of `wordMorphism0124` starting from `0`: $\sigma^1(0) = 01$,
$\sigma^2(0) = 011101$, and $\sigma^3(0) = 01110111011101011101$ (whose length-16 prefix
starts with `'0'`s at 1-indexed positions `1, 5, 9, 13, 15`). -/
theorem wordMorphism0124_iterates :
    ((wordMorphism0124 ^ 1) (.of 0)).toList = [0, 1] ∧
    ((wordMorphism0124 ^ 2) (.of 0)).toList = [0, 1, 1, 1, 0, 1] ∧
    ((wordMorphism0124 ^ 3) (.of 0)).toList =
      [0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1] := by
  have h1 : ((wordMorphism0124 ^ 1) (.of 0)).toList = [0, 1] := by rw [pow_one]; rfl
  have h2 : ((wordMorphism0124 ^ 2) (.of 0)).toList = [0, 1, 1, 1, 0, 1] := by
    rw [pow_succ', Monoid.End.coe_mul, Function.comp_apply,
      ← FreeMonoid.ofList_toList ((wordMorphism0124 ^ 1) (.of 0)), h1,
      toList_wordMorphism0124_ofList]
    decide
  have h3 : ((wordMorphism0124 ^ 3) (.of 0)).toList =
      [0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1] := by
    rw [pow_succ', Monoid.End.coe_mul, Function.comp_apply,
      ← FreeMonoid.ofList_toList ((wordMorphism0124 ^ 2) (.of 0)), h2,
      toList_wordMorphism0124_ofList]
    decide
  exact ⟨h1, h2, h3⟩

/-- Initial values of $S(1, 2, 4)$ for $n = 1, 2, 3, 4, 5$ (Section 6.2). -/
theorem cloitreSeq_1_2_4_initial :
    [cloitreSeq 1 2 4 1, cloitreSeq 1 2 4 2, cloitreSeq 1 2 4 3,
      cloitreSeq 1 2 4 4, cloitreSeq 1 2 4 5] = [1, 5, 9, 13, 15] := by
  simp only [cloitreSeq_one, cloitreSeq_two, cloitreSeq_three, cloitreSeq_four, cloitreSeq_five]
  norm_num

private def coarseMorphism : Monoid.End (FreeMonoid (Fin 2)) :=
  FreeMonoid.lift fun a : Fin 2 ↦
    if a = 0 then FreeMonoid.ofList [0, 1, 0] else FreeMonoid.ofList [1, 0, 1, 0]

private lemma isProlongableAt_coarseMorphism :
    FreeMonoid.IsProlongableAt coarseMorphism 0 := by
  refine FreeMonoid.IsProlongableAt.of_nonErasing (fun a ↦ ?_) ⟨[1, 0], rfl⟩ (by decide)
  fin_cases a <;> decide

private noncomputable def coarseWord : ℕ → Fin 2 :=
  FreeMonoid.morphicFixedPoint coarseMorphism 0 isProlongableAt_coarseMorphism

private def decodeAB : FreeMonoid (Fin 2) →* FreeMonoid (Fin 2) :=
  FreeMonoid.lift fun a : Fin 2 ↦
    if a = 0 then FreeMonoid.ofList [0, 1] else FreeMonoid.ofList [1, 1]

private lemma wordMorphism0124_comp_decodeAB :
    wordMorphism0124.comp decodeAB = decodeAB.comp coarseMorphism := by
  ext a
  rcases a with ⟨_ | _ | _, ha⟩ <;> [rfl; rfl; omega]

private lemma pow_wordMorphism0124_succ_of_zero (m : ℕ) :
    (wordMorphism0124 ^ (m + 1)) (.of 0) = decodeAB ((coarseMorphism ^ m) (.of 0)) := by
  induction m with
  | zero => rw [pow_one]; rfl
  | succ m ih =>
    rw [pow_succ', Monoid.End.coe_mul, Function.comp_apply, ih,
      pow_succ' coarseMorphism m, Monoid.End.coe_mul, Function.comp_apply]
    exact DFunLike.congr_fun wordMorphism0124_comp_decodeAB ((coarseMorphism ^ m) (.of 0))

private lemma toList_decodeAB_of_ofList :
    ∀ l : List (Fin 2), (decodeAB (FreeMonoid.ofList l)).toList = l.flatMap fun a ↦ [a, 1]
  | [] => by simp [decodeAB]
  | a :: t => by
    rw [FreeMonoid.ofList_cons, map_mul, FreeMonoid.toList_mul, toList_decodeAB_of_ofList t,
      List.flatMap_cons]
    rcases a with ⟨_ | _ | _, ha⟩ <;> [rfl; rfl; omega]

private lemma length_flatMap_pair (l : List (Fin 2)) :
    (l.flatMap fun a : Fin 2 ↦ [a, 1]).length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, ih, Nat.mul_succ]

private lemma getElem_flatMap_pair_even :
    ∀ (l : List (Fin 2)) {k : ℕ} (hk : k < l.length),
      (l.flatMap fun a : Fin 2 ↦ [a, 1])[2 * k]'(by rw [length_flatMap_pair]; omega) = l[k]
  | a :: t, 0, _ => by simp [List.flatMap_cons]
  | a :: t, k + 1, hk => by
    have hk' : k < t.length := Nat.lt_of_succ_lt_succ hk
    simp only [List.flatMap_cons, List.cons_append, List.nil_append,
      show 2 * (k + 1) = (2 * k + 1) + 1 by omega, List.getElem_cons_succ]
    exact getElem_flatMap_pair_even t hk'

private lemma getElem_flatMap_pair_odd :
    ∀ (l : List (Fin 2)) {k : ℕ} (hk : k < l.length),
      (l.flatMap fun a : Fin 2 ↦ [a, 1])[2 * k + 1]'(by rw [length_flatMap_pair]; omega) = 1
  | a :: t, 0, _ => by simp [List.flatMap_cons]
  | a :: t, k + 1, hk => by
    have hk' : k < t.length := Nat.lt_of_succ_lt_succ hk
    simp only [List.flatMap_cons, List.cons_append, List.nil_append,
      show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, List.getElem_cons_succ]
    exact getElem_flatMap_pair_odd t hk'

private lemma fixedWord0124_two_mul_and_succ (k : ℕ) :
    fixedWord0124 (2 * k) = coarseWord k ∧ fixedWord0124 (2 * k + 1) = 1 := by
  obtain ⟨m, hm⟩ := isProlongableAt_coarseMorphism.2 (k + 1)
  have hk_m : k < ((coarseMorphism ^ m) (.of 0)).toList.length := by omega
  have hdec : ((wordMorphism0124 ^ (m + 1)) (.of 0)).toList =
      ((coarseMorphism ^ m) (.of 0)).toList.flatMap fun a ↦ [a, 1] := by
    rw [pow_wordMorphism0124_succ_of_zero,
      ← FreeMonoid.ofList_toList ((coarseMorphism ^ m) (.of 0)), toList_decodeAB_of_ofList]
  have hp1 := FreeMonoid.infPrefix_morphicFixedPoint wordMorphism0124 0
    isProlongableAt_wordMorphism0124 (m + 1)
  have hp2 := FreeMonoid.infPrefix_morphicFixedPoint coarseMorphism 0
    isProlongableAt_coarseMorphism m
  have hget1 : ∀ {i : ℕ} (hi : i < ((wordMorphism0124 ^ (m + 1)) (.of 0)).toList.length),
      fixedWord0124 i = ((wordMorphism0124 ^ (m + 1)) (.of 0)).toList[i] := by
    intro i hi
    have hg := congrArg (fun l ↦ l[i]?) hp1
    rw [List.getElem?_infPrefix, ite_eq_left_iff.mpr (fun h' ↦ absurd hi h'),
      List.getElem?_eq_getElem hi, Option.some.injEq] at hg
    exact hg
  have hg2 := congrArg (fun l ↦ l[k]?) hp2
  rw [List.getElem?_infPrefix, ite_eq_left_iff.mpr (fun h' ↦ absurd hk_m h'),
    List.getElem?_eq_getElem hk_m, Option.some.injEq] at hg2
  change coarseWord k = _ at hg2
  have h2k : 2 * k < ((wordMorphism0124 ^ (m + 1)) (.of 0)).toList.length := by
    rw [hdec, length_flatMap_pair]; omega
  have h2k1 : 2 * k + 1 < ((wordMorphism0124 ^ (m + 1)) (.of 0)).toList.length := by
    rw [hdec, length_flatMap_pair]; omega
  refine ⟨?_, ?_⟩
  · rw [hget1 h2k, hg2]; simp only [hdec]; exact getElem_flatMap_pair_even _ hk_m
  · rw [hget1 h2k1]; simp only [hdec]; exact getElem_flatMap_pair_odd _ hk_m

private lemma zeroCountBefore_fixedWord_even (p : ℕ) :
    zeroCountBefore fixedWord0124 (2 * p) = zeroCountBefore coarseWord p ∧
      zeroCountBefore fixedWord0124 (2 * p + 1) = zeroCountBefore coarseWord (p + 1) := by
  induction p with
  | zero => simp [zeroCountBefore_succ, (fixedWord0124_two_mul_and_succ 0).1]
  | succ p ih =>
    have hstep1 : zeroCountBefore fixedWord0124 (2 * (p + 1)) =
        zeroCountBefore fixedWord0124 (2 * p + 1) := by
      rw [show 2 * (p + 1) = (2 * p + 1) + 1 by omega, zeroCountBefore_succ,
        (fixedWord0124_two_mul_and_succ p).2]
      simp
    refine ⟨by rw [hstep1, ih.2], ?_⟩
    rw [zeroCountBefore_succ, hstep1, ih.2, (fixedWord0124_two_mul_and_succ (p + 1)).1,
      zeroCountBefore_succ coarseWord (p + 1), zeroCountBefore_succ coarseWord p, Nat.add_assoc]

private noncomputable def coarseZeroPos : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    if Even (n + 2) then
      coarseZeroPos (n + 1) + 2
    else
      coarseZeroPos (n + 1) + if coarseWord ((n + 2) / 2) = 0 then 1 else 2

private lemma coarseZeroPos_zero : coarseZeroPos 0 = 0 := by simp [coarseZeroPos]

private lemma coarseZeroPos_one : coarseZeroPos 1 = 1 := by simp [coarseZeroPos]

private lemma coarseZeroPos_two_mul {k : ℕ} (hk : 1 ≤ k) :
    coarseZeroPos (2 * k) = coarseZeroPos (2 * k - 1) + 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have heq : 2 * (m + 1) = (2 * m) + 2 := by omega
  have heven : Even ((2 * m) + 2) := ⟨m + 1, by omega⟩
  rw [heq, coarseZeroPos, ite_eq_left_iff.mpr (fun h ↦ absurd heven h),
    show 2 * m + 2 - 1 = 2 * m + 1 by omega]

private lemma coarseZeroPos_two_mul_add_one {k : ℕ} (hk : 1 ≤ k) :
    coarseZeroPos (2 * k + 1) =
      coarseZeroPos (2 * k) + if coarseWord k = 0 then 1 else 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have heq : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
  have hodd : ¬ Even ((2 * m + 1) + 2) := by
    rw [Nat.not_even_iff_odd]
    exact ⟨m + 1, by omega⟩
  have hdiv : ((2 * m + 1) + 2) / 2 = m + 1 := by omega
  rw [heq, coarseZeroPos, ite_eq_right_iff.mpr (fun h ↦ absurd h hodd), hdiv,
    show 2 * m + 1 + 1 = 2 * (m + 1) by omega]

private lemma coarseZeroPos_two : coarseZeroPos 2 = 3 := by
  rw [show (2 : ℕ) = 2 * 1 from rfl, coarseZeroPos_two_mul le_rfl]
  simp [coarseZeroPos_one]

private lemma coarseZeroPos_strictMono : StrictMono coarseZeroPos := by
  have hstep : ∀ n : ℕ, coarseZeroPos n < coarseZeroPos (n + 1) := by
    intro n
    rcases n with _ | _ | n
    · simp [coarseZeroPos_zero, coarseZeroPos_one]
    · simp [coarseZeroPos_one, coarseZeroPos_two]
    · conv_rhs => rw [show n + 2 + 1 = (n + 1) + 2 by omega, coarseZeroPos]
      split_ifs <;> omega
  exact strictMono_nat_of_lt_succ hstep

private lemma le_coarseZeroPos (n : ℕ) : n ≤ coarseZeroPos n :=
  coarseZeroPos_strictMono.id_le n

private lemma coarseWord_zero : coarseWord 0 = 0 :=
  FreeMonoid.morphicFixedPoint_zero coarseMorphism 0 isProlongableAt_coarseMorphism

private lemma zeroCountBefore_add_three (w : ℕ → Fin 2) (p : ℕ)
    (h0 : w p = 0) (h1 : w (p + 1) = 1) (h2 : w (p + 2) = 0) :
    zeroCountBefore w (p + 3) = zeroCountBefore w p + 2 := by
  rw [show p + 3 = ((p + 1) + 1) + 1 by omega, zeroCountBefore_succ, zeroCountBefore_succ,
    zeroCountBefore_succ, ite_eq_left_iff.mpr (fun h ↦ absurd h0 h),
    ite_eq_right_iff.mpr (fun h ↦ by rw [h1] at h; exact absurd h (by decide)),
    ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]

private lemma zeroCountBefore_add_four (w : ℕ → Fin 2) (p : ℕ)
    (h0 : w p = 1) (h1 : w (p + 1) = 0) (h2 : w (p + 2) = 1) (h3 : w (p + 3) = 0) :
    zeroCountBefore w (p + 4) = zeroCountBefore w p + 2 := by
  rw [show p + 4 = (((p + 1) + 1) + 1) + 1 by omega, zeroCountBefore_succ, zeroCountBefore_succ,
    zeroCountBefore_succ, zeroCountBefore_succ,
    ite_eq_right_iff.mpr (fun h ↦ by rw [h0] at h; exact absurd h (by decide)),
    ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
    ite_eq_right_iff.mpr (fun h ↦ by rw [h2] at h; exact absurd h (by decide)),
    ite_eq_left_iff.mpr (fun h ↦ absurd h3 h)]

private lemma coarseMorphism_prefix_spec (k : ℕ) :
    (coarseMorphism (FreeMonoid.ofList (List.infPrefix coarseWord k))).toList.length =
      coarseZeroPos (2 * k) ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ 2 * k →
      coarseWord (coarseZeroPos n - 1) = 0 ∧
      zeroCountBefore coarseWord (coarseZeroPos n) = n) := by
  induction k with
  | zero => refine ⟨by simp [coarseZeroPos_zero], fun n hn1 hn2 ↦ by omega⟩
  | succ k ih =>
    obtain ⟨ih_len, ih_pos⟩ := ih
    have hinf_succ : List.infPrefix coarseWord (k + 1) =
        List.infPrefix coarseWord k ++ [coarseWord k] := List.infPrefix_succ coarseWord k
    have hmor_append :
        (coarseMorphism (FreeMonoid.ofList (List.infPrefix coarseWord (k + 1)))).toList =
          (coarseMorphism (FreeMonoid.ofList (List.infPrefix coarseWord k))).toList ++
            (coarseMorphism (.of (coarseWord k))).toList := by
      rw [hinf_succ, FreeMonoid.ofList_append, map_mul, FreeMonoid.toList_mul,
        FreeMonoid.ofList_singleton]
    have hfix := FreeMonoid.isInfiniteFixedPoint_morphicFixedPoint coarseMorphism 0
      isProlongableAt_coarseMorphism
    have hinf_eq := hfix.infPrefix_pow_ofList (rfl : List.infPrefix coarseWord (k + 1) = _) 1
    rw [pow_one] at hinf_eq
    have hget_rhs : ∀ {d : ℕ} (hd : d < (coarseMorphism (.of (coarseWord k))).toList.length),
        coarseWord (coarseZeroPos (2 * k) + d) =
          (coarseMorphism (.of (coarseWord k))).toList[d] := by
      intro d hd
      have hj : coarseZeroPos (2 * k) + d <
          (coarseMorphism
            (FreeMonoid.ofList (List.infPrefix coarseWord (k + 1)))).toList.length := by
        rw [hmor_append, List.length_append, ih_len]; omega
      have hg := congrArg (fun l ↦ l[coarseZeroPos (2 * k) + d]?) hinf_eq
      rw [List.getElem?_infPrefix, ite_eq_left_iff.mpr (fun h' ↦ absurd hj h'),
        List.getElem?_eq_getElem hj, Option.some.injEq] at hg
      change coarseWord (coarseZeroPos (2 * k) + d) = _ at hg
      have hright := List.getElem_append_right
        (as := (coarseMorphism (FreeMonoid.ofList (List.infPrefix coarseWord k))).toList)
        (bs := (coarseMorphism (.of (coarseWord k))).toList)
        (i := coarseZeroPos (2 * k) + d) (by omega)
        (h₂ := by rw [List.length_append, ih_len]; omega)
      simp only [ih_len, Nat.add_sub_cancel_left] at hright
      simp only [hg, hmor_append, hright]
    have h2k1 : coarseZeroPos (2 * k + 1) =
        coarseZeroPos (2 * k) + if coarseWord k = 0 then 1 else 2 := by
      rcases k with _ | k
      · simp [coarseZeroPos_zero, coarseZeroPos_one, coarseWord_zero]
      · exact coarseZeroPos_two_mul_add_one (by omega)
    have h2k2 : coarseZeroPos (2 * (k + 1)) = coarseZeroPos (2 * k + 1) + 2 := by
      rw [coarseZeroPos_two_mul (by omega), show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
    have hbase_cnt : zeroCountBefore coarseWord (coarseZeroPos (2 * k)) = 2 * k := by
      rcases k with _ | k
      · simp [coarseZeroPos_zero]
      · exact (ih_pos (2 * (k + 1)) (by omega) le_rfl).2
    have hcases : coarseWord k = 0 ∨ coarseWord k = 1 := by
      rcases coarseWord k with ⟨_ | _ | _, ha⟩ <;> [exact Or.inl rfl; exact Or.inr rfl; omega]
    rcases hcases with hcw | hcw
    · have hmor0 : (coarseMorphism (.of (coarseWord k))).toList = [0, 1, 0] := by rw [hcw]; decide
      have hpos1 : coarseZeroPos (2 * k + 1) = coarseZeroPos (2 * k) + 1 := by
        rw [h2k1, ite_eq_left_iff.mpr (fun h ↦ absurd hcw h)]
      have hpos2 : coarseZeroPos (2 * (k + 1)) = coarseZeroPos (2 * k) + 3 := by rw [h2k2, hpos1]
      refine ⟨by rw [hmor_append, List.length_append, ih_len, hmor0, hpos2]; simp,
        fun n hn1 hn2 ↦ ?_⟩
      rcases le_or_gt n (2 * k) with hle | hgt
      · exact ih_pos n hn1 hle
      · have hw0 : coarseWord (coarseZeroPos (2 * k)) = 0 := by
          simpa [hmor0] using hget_rhs (d := 0) (by rw [hmor0]; simp)
        have hw1 : coarseWord (coarseZeroPos (2 * k) + 1) = 1 := by
          simpa [hmor0] using hget_rhs (d := 1) (by rw [hmor0]; simp)
        have hw2 : coarseWord (coarseZeroPos (2 * k) + 2) = 0 := by
          simpa [hmor0] using hget_rhs (d := 2) (by rw [hmor0]; simp)
        rcases show n = 2 * k + 1 ∨ n = 2 * (k + 1) by omega with rfl | rfl
        · exact ⟨by rw [hpos1, Nat.add_sub_cancel]; exact hw0, by
            rw [hpos1, zeroCountBefore_succ, hbase_cnt, ite_eq_left_iff.mpr (fun h ↦ absurd hw0 h)]⟩
        · exact ⟨by rw [hpos2]; simp [hw2], by
            rw [hpos2, zeroCountBefore_add_three coarseWord _ hw0 hw1 hw2, hbase_cnt]; omega⟩
    · have hmor1 : (coarseMorphism (.of (coarseWord k))).toList = [1, 0, 1, 0] := by
        rw [hcw]; decide
      have hpos1 : coarseZeroPos (2 * k + 1) = coarseZeroPos (2 * k) + 2 := by
        rw [h2k1, ite_eq_right_iff.mpr (fun h ↦ by rw [hcw] at h; exact absurd h (by decide))]
      have hpos2 : coarseZeroPos (2 * (k + 1)) = coarseZeroPos (2 * k) + 4 := by rw [h2k2, hpos1]
      refine ⟨by rw [hmor_append, List.length_append, ih_len, hmor1, hpos2]; simp,
        fun n hn1 hn2 ↦ ?_⟩
      rcases le_or_gt n (2 * k) with hle | hgt
      · exact ih_pos n hn1 hle
      · have hw0 : coarseWord (coarseZeroPos (2 * k)) = 1 := by
          simpa [hmor1] using hget_rhs (d := 0) (by rw [hmor1]; simp)
        have hw1 : coarseWord (coarseZeroPos (2 * k) + 1) = 0 := by
          simpa [hmor1] using hget_rhs (d := 1) (by rw [hmor1]; simp)
        have hw2 : coarseWord (coarseZeroPos (2 * k) + 2) = 1 := by
          simpa [hmor1] using hget_rhs (d := 2) (by rw [hmor1]; simp)
        have hw3 : coarseWord (coarseZeroPos (2 * k) + 3) = 0 := by
          simpa [hmor1] using hget_rhs (d := 3) (by rw [hmor1]; simp)
        rcases show n = 2 * k + 1 ∨ n = 2 * (k + 1) by omega with rfl | rfl
        · exact ⟨by rw [hpos1]; simp [hw1], by
            rw [hpos1, zeroCountBefore_succ, zeroCountBefore_succ, hbase_cnt,
              ite_eq_right_iff.mpr (fun h ↦ by rw [hw0] at h; exact absurd h (by decide)),
              ite_eq_left_iff.mpr (fun h ↦ absurd hw1 h)]⟩
        · exact ⟨by rw [hpos2]; simp [hw3], by
            rw [hpos2, zeroCountBefore_add_four coarseWord _ hw0 hw1 hw2 hw3, hbase_cnt]; omega⟩

private lemma coarseZeroPos_spec {n : ℕ} (hn : 1 ≤ n) :
    coarseWord (coarseZeroPos n - 1) = 0 ∧ zeroCountBefore coarseWord (coarseZeroPos n) = n :=
  (coarseMorphism_prefix_spec n).2 n hn (by omega)

private lemma unique_zero_pos_of_zeroCountBefore {w : ℕ → Fin 2} {p₁ p₂ : ℕ}
    (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (hw₁ : w (p₁ - 1) = 0) (hw₂ : w (p₂ - 1) = 0)
    (hcnt : zeroCountBefore w p₁ = zeroCountBefore w p₂) : p₁ = p₂ := by
  have hlt_absurd : ∀ a b, 1 ≤ a → 1 ≤ b → w (b - 1) = 0 →
      zeroCountBefore w a = zeroCountBefore w b → ¬ a < b := by
    intro a b ha hb hwb heq hlt
    have hle := zeroCountBefore_mono w (by omega : a ≤ b - 1)
    have hsucc : zeroCountBefore w b = zeroCountBefore w (b - 1) + 1 := by
      conv_lhs => rw [show b = (b - 1) + 1 by omega, zeroCountBefore_succ,
        ite_eq_left_iff.mpr (fun h ↦ absurd hwb h)]
    omega
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt_absurd p₁ p₂ hp₁ hp₂ hw₂ hcnt hlt
  · exact hlt_absurd p₂ p₁ hp₂ hp₁ hw₁ hcnt.symm hgt

private lemma cloitreSeq_1_2_4_eq_two_mul_coarseZeroPos_sub_one {n : ℕ} (hn : 1 ≤ n) :
    cloitreSeq 1 2 4 n = 2 * (coarseZeroPos n : ℤ) - 1 := by
  symm
  refine eq_cloitreSeq_of_rec (a := fun m ↦ 2 * (coarseZeroPos m : ℤ) - 1)
    (by simp [coarseZeroPos_one]) ?_ n hn
  intro m hm
  by_cases heven : Even m
  · obtain ⟨k, rfl⟩ := heven
    have hk1 : 1 ≤ k := by omega
    have hnotmem : ((k + k : ℕ) : ℤ) ∉
        prefixSet (fun j ↦ 2 * (coarseZeroPos j : ℤ) - 1) (k + k - 1) := by
      rw [mem_prefixSet]; rintro ⟨j, _, hval⟩; omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnotmem),
      show k + k = 2 * k by omega, coarseZeroPos_two_mul hk1]; push_cast; ring
  · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp heven
    have hk1 : 1 ≤ k := by omega
    have hmem_iff : ((2 * k + 1 : ℕ) : ℤ) ∈
        prefixSet (fun j ↦ 2 * (coarseZeroPos j : ℤ) - 1) (2 * k) ↔ coarseWord k = 0 := by
      rw [mem_prefixSet]
      constructor
      · rintro ⟨j, hj, hval⟩
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hpos_j : coarseZeroPos j = k + 1 := by omega
        have hwj := (coarseZeroPos_spec hj1).1
        rwa [hpos_j, Nat.add_sub_cancel] at hwj
      · intro hcw
        let n₀ := zeroCountBefore coarseWord (k + 1)
        have hn₀_pos : 1 ≤ n₀ :=
          (by simp [zeroCountBefore_succ, coarseWord_zero] : 1 ≤ zeroCountBefore coarseWord 1).trans
            (zeroCountBefore_mono coarseWord (by omega))
        have hn₀_le : n₀ ≤ 2 * k := by have := zeroCountBefore_le coarseWord (k + 1); omega
        obtain ⟨hw_n₀, hcnt_n₀⟩ := coarseZeroPos_spec hn₀_pos
        have hpos_eq : coarseZeroPos n₀ = k + 1 :=
          unique_zero_pos_of_zeroCountBefore (hn₀_pos.trans (le_coarseZeroPos n₀))
            (by omega) hw_n₀ (by simpa only [Nat.add_sub_cancel] using hcw) hcnt_n₀
        exact ⟨n₀, Finset.mem_Icc.mpr ⟨hn₀_pos, hn₀_le⟩, by rw [hpos_eq]; push_cast; ring⟩
    rw [Nat.add_sub_cancel, coarseZeroPos_two_mul_add_one hk1]
    by_cases hcw : coarseWord k = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hmem_iff.mpr hcw) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hcw h)]; push_cast; ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hmem_iff.mp h) hcw),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hcw)]; push_cast; ring

/-- **Section 6.2 (Morphic fixed-point characterization of $S(1, 2, 4)$, forward witness)**:
For every $n \ge 1$, the $n$-th occurrence of `0` in `fixedWord0124` sits at 1-indexed position
`cloitreSeq 1 2 4 n` (0-indexed position `(cloitreSeq 1 2 4 n).toNat - 1`). -/
theorem cloitreSeq_1_2_4_eq_zero_pos {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ cloitreSeq 1 2 4 n ∧
      fixedWord0124 ((cloitreSeq 1 2 4 n).toNat - 1) = 0 ∧
      zeroCountBefore fixedWord0124 (cloitreSeq 1 2 4 n).toNat = n := by
  have hval := cloitreSeq_1_2_4_eq_two_mul_coarseZeroPos_sub_one hn
  have hq_pos : 1 ≤ coarseZeroPos n := hn.trans (le_coarseZeroPos n)
  have htoNat : (cloitreSeq 1 2 4 n).toNat = 2 * coarseZeroPos n - 1 := by rw [hval]; omega
  obtain ⟨hw_q, hcnt_q⟩ := coarseZeroPos_spec hn
  refine ⟨by omega, ?_, ?_⟩
  · rw [htoNat, show 2 * coarseZeroPos n - 1 - 1 = 2 * (coarseZeroPos n - 1) by omega,
      (fixedWord0124_two_mul_and_succ (coarseZeroPos n - 1)).1]; exact hw_q
  · rw [htoNat, show 2 * coarseZeroPos n - 1 = 2 * (coarseZeroPos n - 1) + 1 by omega,
      (zeroCountBefore_fixedWord_even (coarseZeroPos n - 1)).2,
      show coarseZeroPos n - 1 + 1 = coarseZeroPos n by omega]; exact hcnt_q

/-- **Section 6.2 (Complete iff characterization of $S(1, 2, 4)$ in `fixedWord0124`)**:
Index `p : ℕ` carries letter `'0'` in `fixedWord0124` if and only if its 1-indexed position
`p + 1` occurs in $S(1, 2, 4)$. -/
theorem fixedWord0124_zero_pos_iff (p : ℕ) :
    fixedWord0124 p = 0 ↔ ∃ n : ℕ, 1 ≤ n ∧ cloitreSeq 1 2 4 n = (p : ℤ) + 1 := by
  constructor
  · intro hp
    let n := zeroCountBefore fixedWord0124 (p + 1)
    have hsucc : n = zeroCountBefore fixedWord0124 p + 1 := by
      dsimp [n]
      rw [zeroCountBefore_succ, ite_eq_left_iff.mpr (fun h ↦ absurd hp h)]
    have hn1 : 1 ≤ n := by omega
    obtain ⟨hle, hfw, hcnt⟩ := cloitreSeq_1_2_4_eq_zero_pos hn1
    let q := (cloitreSeq 1 2 4 n).toNat
    have hq1 : 1 ≤ q := by omega
    have hq_eq : q = p + 1 :=
      unique_zero_pos_of_zeroCountBefore hq1 (by omega) hfw hp hcnt
    refine ⟨n, hn1, ?_⟩
    omega
  · rintro ⟨n, hn, hval⟩
    obtain ⟨_, hfw, _⟩ := cloitreSeq_1_2_4_eq_zero_pos hn
    have hto : (cloitreSeq 1 2 4 n).toNat - 1 = p := by omega
    rwa [hto] at hfw

/-! ### 3. Appendix A: OEIS Compendium of Hiccup Sequences (Table 1) -/

/-- Exact shift identity linking `j = 1` hiccup sequences to `j = 0` sequences (`cloitreSeq`):
for all $x, y, z \in \mathbb{Z}$ and $n \ge 1$,
`hiccupSeq 1 x y z n = cloitreSeq (x + 1) y z n - 1`. -/
theorem hiccupSeq_one_eq_cloitreSeq_sub_one (x y z : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    hiccupSeq 1 x y z n = cloitreSeq (x + 1) y z n - 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hgt
    · rw [hiccupSeq_one, cloitreSeq_one]; ring
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have hm1 : 1 ≤ m + 1 := by omega
      have hmem_iff :
          ((m + 2 : ℤ) - (1 : ℕ)) ∈ prefixSet (hiccupSeq 1 x y z) (m + 1) ↔
            ((m + 2 : ℕ) : ℤ) ∈ prefixSet (cloitreSeq (x + 1) y z) (m + 1) := by
        simp only [mem_prefixSet, Finset.mem_Icc]
        constructor
        · rintro ⟨j, ⟨hj1, hj2⟩, hval⟩
          refine ⟨j, ⟨hj1, hj2⟩, ?_⟩
          rw [ih j (by omega) hj1] at hval
          push_cast at hval ⊢; linarith
        · rintro ⟨j, ⟨hj1, hj2⟩, hval⟩
          refine ⟨j, ⟨hj1, hj2⟩, ?_⟩
          rw [ih j (by omega) hj1]
          push_cast at hval ⊢; linarith
      rw [hiccupSeq_add_two, cloitreSeq_add_two, ih (m + 1) (by omega) hm1]
      by_cases hhit : ((m + 2 : ℤ) - (1 : ℕ)) ∈ prefixSet (hiccupSeq 1 x y z) (m + 1)
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hhit h),
          ite_eq_left_iff.mpr (fun h ↦ absurd (hmem_iff.mp hhit) h)]; ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hhit),
          ite_eq_right_iff.mpr (fun h ↦ absurd (hmem_iff.mpr h) hhit)]; ring

private lemma map_hiccupSeq_one_five (x y z : ℤ) :
    [1, 2, 3, 4, 5].map (hiccupSeq 1 x y z) =
      [1, 2, 3, 4, 5].map (fun k ↦ cloitreSeq (x + 1) y z k - 1) := by
  simp only [List.map_cons, List.map_nil]
  repeat' refine congrArg₂ List.cons (hiccupSeq_one_eq_cloitreSeq_sub_one x y z (by decide)) ?_
  rfl

/-- Initial values (`k = 1..5`) for all 26 $(j, x, y, z)$-hiccup sequences cataloged in
Appendix A Table 1 of `arXiv:2506.18103v2`, verified directly against `hiccupSeq`. -/
theorem oeis_compendium_initial_values :
    ([1, 2, 3, 4, 5].map (hiccupSeq 1 1 2 1) = [1, 3, 4, 6, 8]) ∧
    ([1, 2, 3, 4, 5].map (hiccupSeq 1 1 3 1) = [1, 4, 5, 6, 9]) ∧
    ([1, 2, 3, 4, 5].map (hiccupSeq 0 2 2 1) = [2, 4, 5, 7, 9]) ∧
    ([1, 2, 3, 4, 5].map (hiccupSeq 0 1 2 3) = [1, 4, 7, 9, 12]) ∧
    ([1, 2, 3, 4, 5].map (hiccupSeq 1 1 2 3) = [1, 3, 6, 8, 11]) ∧
    ([1, 2, 3, 4, 5].map (hiccupSeq 0 2 2 3) = [2, 4, 7, 9, 12]) ∧
    ([1, 2, 3, 4, 5].map (hiccupSeq 0 3 1 3) = [3, 6, 7, 10, 13]) ∧
    ([1, 2, 3, 4, 5].map (hiccupSeq 0 1 3 2) = [1, 3, 6, 8, 10]) ∧
    ([1, 2, 3, 4, 5].map (hiccupSeq 0 1 1 3) = [1, 4, 7, 8, 11]) ∧
    ([1, 2, 3, 4, 5].map (hiccupSeq 0 1 1 4) = [1, 5, 9, 13, 14]) ∧
    ([1, 2, 3, 4, 5].map (hiccupSeq 0 1 2 4) = [1, 5, 9, 13, 15]) ∧
    ([1, 2, 3, 4, 5].map (hiccupSeq 0 1 3 4) = [1, 5, 9, 13, 16]) ∧
    ([1, 2, 3, 4, 5].map (hiccupSeq 0 4 4 3) = [4, 7, 10, 14, 17]) ∧
    ([1, 2, 3, 4, 5].map (hiccupSeq 0 2 3 2) = [2, 5, 7, 9, 12]) ∧
    ([1, 2, 3, 4, 5].map (hiccupSeq 0 3 4 3) = [3, 6, 10, 13, 16]) ∧
    ([1, 2, 3, 4, 5].map (hiccupSeq 0 1 4 2) = [1, 3, 7, 9, 11]) ∧
    ([1, 2, 3, 4, 5].map (hiccupSeq 0 1 4 3) = [1, 4, 7, 11, 14]) ∧
    ([1, 2, 3, 4, 5].map (hiccupSeq 0 1 5 4) = [1, 5, 9, 13, 18]) ∧
    ([1, 2, 3, 4, 5].map (hiccupSeq 0 0 4 5) = [0, 5, 10, 15, 19]) ∧
    ([1, 2, 3, 4, 5].map (hiccupSeq 0 0 3 4) = [0, 4, 8, 11, 15]) ∧
    ([1, 2, 3, 4, 5].map (hiccupSeq 0 0 3 2) = [0, 2, 4, 7, 9]) ∧
    ([1, 2, 3, 4, 5].map (hiccupSeq 0 0 4 3) = [0, 3, 7, 10, 13]) ∧
    ([1, 2, 3, 4, 5].map (hiccupSeq 0 0 5 4) = [0, 4, 8, 13, 17]) ∧
    ([1, 2, 3, 4, 5].map (hiccupSeq 1 1 3 2) = [1, 4, 6, 8, 11]) ∧
    ([1, 2, 3, 4, 5].map (hiccupSeq 1 1 4 2) = [1, 5, 7, 9, 11]) ∧
    ([1, 2, 3, 4, 5].map (hiccupSeq 0 2 4 2) = [2, 6, 8, 10, 12]) := by
  repeat' constructor
  all_goals
    try rw [map_hiccupSeq_one_five]
    simp only [← cloitreSeq_eq_hiccupSeq_zero, List.map_cons, List.map_nil, cloitreSeq_one,
      cloitreSeq_two, cloitreSeq_three, cloitreSeq_four, cloitreSeq_five]
    norm_num

end Papers.arxiv_2506_18103
