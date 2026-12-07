module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anup Kushwaha, Om Prakash, "Hulls of Free
   Linear Codes over a Non-Unital Ring", arXiv:2512.12335 (v2),
   https://arxiv.org/abs/2512.12335. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12335.Classification
public import Papers.arxiv_2512_12335.OptimalBounds
public import TauCeti.InformationTheory.Coding.Weight.Enumerator

/-!
# Verification Helpers for the Section 4 Classification Tables (`arXiv:2512.12335v2`)

Provides canonical systematic generator matrices `sysGen P = [I_k ∣ P]`, bitmask-accelerated
proof bridges for minimum Hamming distance, hull dimension, and weight/hull-weight spectra of
binary linear codes `G.generatedBy`, permutation-inequivalence lifting from invariant uniqueness,
and unified analytical distance upper bounds covering all `50` triples `(n, k, l)` with
`2 ≤ n ≤ 8`, `1 ≤ k < n`, `1 ≤ l ≤ min k (n - k)`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2512_12335

open InformationTheory.Coding
open InformationTheory.Coding.FineRingECode
open scoped Matrix

/-! ### Systematic Generator Matrices -/

section SystematicGenerator

/-- Systematic binary generator matrix `[I_k ∣ P]` of dimensions `k × (k + m)`. -/
@[expose] def sysGen {k m : ℕ} (P : Matrix (Fin k) (Fin m) (ZMod 2)) :
    Matrix (Fin k) (Fin (k + m)) (ZMod 2) :=
  Matrix.of fun r c ↦
    if _h : c.1 < k then (if r.1 = c.1 then 1 else 0)
    else P r ⟨c.1 - k, by omega⟩

/-- Definitional unfolding of `sysGen`. -/
theorem sysGen_def {k m : ℕ} (P : Matrix (Fin k) (Fin m) (ZMod 2)) :
    sysGen P = Matrix.of fun r c ↦
      if _h : c.1 < k then (if r.1 = c.1 then 1 else 0)
      else P r ⟨c.1 - k, by omega⟩ :=
  rfl

/-- Left `I_k` entries of `sysGen P`. -/
@[simp] theorem sysGen_apply_left {k m : ℕ} (P : Matrix (Fin k) (Fin m) (ZMod 2))
    (r : Fin k) {c : Fin (k + m)} (hc : c.1 < k) :
    sysGen P r c = if r.1 = c.1 then 1 else 0 := by
  simp [sysGen, hc]

/-- Right `P` entries of `sysGen P`. -/
@[simp] theorem sysGen_apply_right {k m : ℕ} (P : Matrix (Fin k) (Fin m) (ZMod 2))
    (r : Fin k) {c : Fin (k + m)} (hc : k ≤ c.1) :
    sysGen P r c = P r ⟨c.1 - k, by omega⟩ := by
  have hnot : ¬ c.1 < k := by omega
  simp [sysGen, hnot]

/-- Left entries of `FineRingE.kappaMatrix (sysGen P)`. -/
theorem kappaMatrix_sysGen_left {k m : ℕ} (P : Matrix (Fin k) (Fin m) (ZMod 2))
    (r : Fin k) {c : Fin (k + m)} (hc : c.1 < k) :
    FineRingE.kappaMatrix (sysGen P) r c = if r.1 = c.1 then FineRingE.kappa else 0 := by
  rw [FineRingE.kappaMatrix_apply, sysGen_apply_left P r hc]
  split_ifs <;> simp

/-- Right entries of `FineRingE.kappaMatrix (sysGen P)`. -/
theorem kappaMatrix_sysGen_right {k m : ℕ} (P : Matrix (Fin k) (Fin m) (ZMod 2))
    (r : Fin k) {c : Fin (k + m)} (hc : k ≤ c.1) :
    FineRingE.kappaMatrix (sysGen P) r c = P r ⟨c.1 - k, by omega⟩ • FineRingE.kappa := by
  rw [FineRingE.kappaMatrix_apply, sysGen_apply_right P r hc]

/-- The rows of `sysGen P` are always `ZMod 2`-linearly independent. -/
theorem linearIndependent_row_sysGen {k m : ℕ} (P : Matrix (Fin k) (Fin m) (ZMod 2)) :
    LinearIndependent (ZMod 2) (sysGen P).row := by
  rw [Fintype.linearIndependent_iff]
  intro d hd j
  have hj := congrFun hd ⟨j.1, by omega⟩
  have hlt : (⟨j.1, by omega⟩ : Fin (k + m)).1 < k := j.isLt
  have hsum : (∑ i : Fin k, d i • (sysGen P).row i) ⟨j.1, by omega⟩ = d j := by
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, sysGen_apply_left P _ hlt,
      smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj
      have hne : b.1 ≠ j.1 := Fin.val_ne_of_ne hbj
      simp [hne]
    · simp
  rwa [hsum, Pi.zero_apply] at hj

end SystematicGenerator

/-! ### Bitmask Evaluators and Codeword Bridges -/

section BitmaskVerification

/-- Number of `1` bits of `m` at bit positions `< n`. -/
@[expose] def bitWeight : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, m => (if m.testBit n then 1 else 0) + bitWeight n m

/-- Base case for `bitWeight`. -/
@[simp] theorem bitWeight_zero (m : ℕ) : bitWeight 0 m = 0 := rfl

/-- Recursive step for `bitWeight`. -/
@[simp] theorem bitWeight_succ (n m : ℕ) :
    bitWeight (n + 1) m = (if m.testBit n then 1 else 0) + bitWeight n m :=
  rfl

/-- Decodes the lowest `n` bits of `m` as a binary vector `Fin n → ZMod 2`. -/
@[expose] def ofMask (n m : ℕ) : Fin n → ZMod 2 :=
  fun i ↦ if m.testBit i.1 then 1 else 0

/-- Definitional unfolding of `ofMask`. -/
theorem ofMask_def (n m : ℕ) : ofMask n m = fun i ↦ if m.testBit i.1 then 1 else 0 :=
  rfl

/-- Coordinate application of `ofMask`. -/
@[simp] theorem ofMask_apply (n m : ℕ) (i : Fin n) :
    ofMask n m i = if m.testBit i.1 then 1 else 0 :=
  rfl

/-- `ofMask n 0 = 0`. -/
@[simp] theorem ofMask_zero (n : ℕ) : ofMask n 0 = 0 := by
  ext i
  simp

/-- Bitwise XOR corresponds to vector addition over `ZMod 2`. -/
theorem ofMask_xor (n m₁ m₂ : ℕ) : ofMask n (m₁ ^^^ m₂) = ofMask n m₁ + ofMask n m₂ := by
  ext i
  simp only [ofMask_apply, Pi.add_apply, Nat.testBit_xor]
  cases m₁.testBit i.1 <;> cases m₂.testBit i.1 <;> decide

private lemma hammingNorm_eq_sum_ite {n : ℕ} (x : Fin n → ZMod 2) :
    hammingNorm x = ∑ i : Fin n, if x i ≠ 0 then 1 else 0 := by
  classical
  rw [hammingNorm, Finset.card_filter]

/-- `hammingNorm (ofMask n m)` equals `bitWeight n m`. -/
theorem hammingNorm_ofMask (n m : ℕ) : hammingNorm (ofMask n m) = bitWeight n m := by
  rw [hammingNorm_eq_sum_ite]
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : (∑ i : Fin k, if ofMask (k + 1) m i.castSucc ≠ 0 then 1 else 0) =
        bitWeight k m := by
      simpa [ofMask_apply] using ih
    have h2 : (if ofMask (k + 1) m (Fin.last k) ≠ 0 then 1 else 0) =
        if m.testBit k then 1 else 0 := by
      simp only [ofMask_apply, Fin.val_last, ne_eq]
      by_cases hb : m.testBit k = true <;> simp [hb]
    rw [Fin.sum_univ_castSucc, bitWeight_succ, h1, h2, add_comm]

private lemma zmod2_mul_ite (a b : Bool) :
    (if a then (1 : ZMod 2) else 0) * (if b then 1 else 0) =
      if (a && b) then 1 else 0 := by
  cases a <;> cases b <;> decide

private lemma natCast_bitWeight_eq_sum (n m : ℕ) :
    (bitWeight n m : ZMod 2) = ∑ i : Fin n, if m.testBit i.1 then (1 : ZMod 2) else 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h2 : ((if m.testBit k then 1 else 0 : ℕ) : ZMod 2) =
        if m.testBit (Fin.last k).1 then (1 : ZMod 2) else 0 := by
      simp only [Fin.val_last]
      by_cases hb : m.testBit k = true <;> simp [hb]
    rw [bitWeight_succ, Nat.cast_add, Fin.sum_univ_castSucc, ih, h2, add_comm]
    simp

/-- `ofMask n m₁ ⬝ᵥ ofMask n m₂ = 0` iff `bitWeight n (m₁ &&& m₂)` is even. -/
theorem dotProduct_ofMask_eq_zero_iff (n m₁ m₂ : ℕ) :
    ofMask n m₁ ⬝ᵥ ofMask n m₂ = 0 ↔ bitWeight n (m₁ &&& m₂) % 2 = 0 := by
  have hsum : ofMask n m₁ ⬝ᵥ ofMask n m₂ = (bitWeight n (m₁ &&& m₂) : ZMod 2) := by
    rw [natCast_bitWeight_eq_sum]
    simp only [dotProduct, ofMask_apply, Nat.testBit_and, zmod2_mul_ite]
  rw [hsum, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

/-- All `2 ^ ms.length` XOR combinations of bitmasks in `ms`, starting with `0`. -/
@[expose] def combList : List ℕ → List ℕ
  | [] => [0]
  | m :: ms =>
    let rest := combList ms
    rest ++ rest.map (· ^^^ m)

/-- Checks if bitmask `m` is orthogonal mod `2` to every row bitmask in `ms`. -/
@[expose] def isHullMask (n : ℕ) (ms : List ℕ) (m : ℕ) : Bool :=
  ms.all fun mr ↦ bitWeight n (m &&& mr) % 2 == 0

/-- Checks that nonzero codewords have weight `≥ d` and at least one has weight `d`. -/
@[expose] def minDistChecks (n d : ℕ) (ms : List ℕ) : Bool :=
  (combList ms).tail.all (fun m ↦ decide (d ≤ bitWeight n m)) &&
    (combList ms).tail.any (fun m ↦ bitWeight n m == d)

/-- Checks that the hull mask count equals `2 ^ l`. -/
@[expose] def hullCountCheck (n l : ℕ) (ms : List ℕ) : Bool :=
  (combList ms).countP (isHullMask n ms) == 2 ^ l

/-- Checks that every nonzero combination in `combList ms` has positive Hamming weight. -/
@[expose] def linearIndepCheck (n : ℕ) (ms : List ℕ) : Bool :=
  (combList ms).tail.all fun m ↦ decide (0 < bitWeight n m)

/-- Increments entry `k` of a frequency histogram list. -/
@[expose] def incAt : ℕ → List ℕ → List ℕ
  | _, [] => []
  | 0, x :: xs => (x + 1) :: xs
  | k + 1, x :: xs => x :: incAt k xs

/-- Single-pass histogram of `bitWeight n m` across a mask list `xs`. -/
@[expose] def maskWeightHist (n : ℕ) (xs : List ℕ) : List ℕ :=
  xs.foldl (fun acc m ↦ incAt (bitWeight n m) acc) (List.replicate (n + 1) 0)

/-- Single-pass codeword weight histogram for bitmask rows `ms`. -/
@[expose] def codeWeightHist (n : ℕ) (ms : List ℕ) : List ℕ :=
  maskWeightHist n (combList ms)

/-- Single-pass hull weight histogram for bitmask rows `ms`. -/
@[expose] def hullWeightHist (n : ℕ) (ms : List ℕ) : List ℕ :=
  maskWeightHist n ((combList ms).filter (isHullMask n ms))

/-- Checks whether a binary matrix `G` matches a list of row bitmasks `ms`. -/
@[expose] def matMatchesMasks {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (ms : List ℕ) : Bool :=
  (ms.length == k) &&
    (List.finRange k).all fun r ↦
      (List.finRange n).all fun c ↦
        G r c == if (ms.getD r.1 0).testBit c.1 then (1 : ZMod 2) else 0

private lemma matMatchesMasks_length {k n : ℕ} {G : Matrix (Fin k) (Fin n) (ZMod 2)}
    {ms : List ℕ} (hm : matMatchesMasks G ms = true) : ms.length = k := by
  simp only [matMatchesMasks, Bool.and_eq_true, beq_iff_eq] at hm
  exact hm.1

private lemma matMatchesMasks_row {k n : ℕ} {G : Matrix (Fin k) (Fin n) (ZMod 2)}
    {ms : List ℕ} (hm : matMatchesMasks G ms = true) (r : Fin k) :
    G r = ofMask n (ms.getD r.1 0) := by
  simp only [matMatchesMasks, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    forall_const, beq_iff_eq] at hm
  ext c
  exact hm.2 r c

private def coeffsList : (k : ℕ) → List (Fin k → ZMod 2)
  | 0 => [Fin.elim0]
  | k + 1 => (coeffsList k).map (Fin.cons 0) ++ (coeffsList k).map (Fin.cons 1)

private lemma coeffsList_nodup (k : ℕ) : (coeffsList k).Nodup := by
  induction k with
  | zero => simp [coeffsList]
  | succ k ih =>
    rw [coeffsList, List.nodup_append]
    refine ⟨ih.map fun _ _ h ↦ by simpa using congrArg Fin.tail h,
      ih.map fun _ _ h ↦ by simpa using congrArg Fin.tail h, ?_⟩
    intro a ha1 b ha2 hab
    simp only [List.mem_map] at ha1 ha2
    obtain ⟨x, _, rfl⟩ := ha1
    obtain ⟨y, _, rfl⟩ := ha2
    have h0 := congrFun hab 0
    simp at h0

private lemma mem_coeffsList {k : ℕ} (a : Fin k → ZMod 2) : a ∈ coeffsList k := by
  induction k with
  | zero => simp [coeffsList, Subsingleton.elim a Fin.elim0]
  | succ k ih =>
    rw [coeffsList, List.mem_append, List.mem_map, List.mem_map]
    have h0 : a 0 = 0 ∨ a 0 = 1 := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (a 0)
    rcases h0 with h0 | h1
    · left
      refine ⟨Fin.tail a, ih _, ?_⟩
      rw [← h0, Fin.cons_self_tail]
    · right
      refine ⟨Fin.tail a, ih _, ?_⟩
      rw [← h1, Fin.cons_self_tail]

private lemma coeffsList_exists_cons (k : ℕ) :
    ∃ tl, coeffsList k = (0 : Fin k → ZMod 2) :: tl := by
  induction k with
  | zero => exact ⟨[], by simp [coeffsList, Subsingleton.elim (0 : Fin 0 → ZMod 2) Fin.elim0]⟩
  | succ k ih =>
    obtain ⟨tl, htl⟩ := ih
    have hcons0 : (Fin.cons (0 : ZMod 2) (0 : Fin k → ZMod 2) : Fin (k + 1) → ZMod 2) = 0 := by
      ext i
      exact Fin.cases rfl (fun _ ↦ rfl) i
    refine ⟨tl.map (Fin.cons 0) ++ (0 :: tl).map (Fin.cons 1), ?_⟩
    rw [coeffsList, htl, List.map_cons, List.cons_append, hcons0]

private lemma coeffsList_eq_zero_cons (k : ℕ) :
    coeffsList k = (0 : Fin k → ZMod 2) :: (coeffsList k).tail := by
  obtain ⟨tl, htl⟩ := coeffsList_exists_cons k
  rw [htl]
  rfl

private lemma mem_coeffsList_tail_iff {k : ℕ} (a : Fin k → ZMod 2) :
    a ∈ (coeffsList k).tail ↔ a ≠ 0 := by
  have hnodup := coeffsList_nodup k
  rw [coeffsList_eq_zero_cons k, List.nodup_cons] at hnodup
  have hmem := mem_coeffsList a
  rw [coeffsList_eq_zero_cons k, List.mem_cons] at hmem
  constructor
  · intro ha h0
    subst h0
    exact hnodup.1 ha
  · intro hne
    exact hmem.resolve_left hne

private lemma combList_exists_cons (ms : List ℕ) : ∃ tl, combList ms = 0 :: tl := by
  induction ms with
  | nil => exact ⟨[], by simp [combList]⟩
  | cons m ms ih =>
    obtain ⟨tl, htl⟩ := ih
    refine ⟨tl ++ (0 :: tl).map (· ^^^ m), ?_⟩
    rw [combList, htl, List.cons_append]

private lemma combList_eq_zero_cons (ms : List ℕ) :
    combList ms = 0 :: (combList ms).tail := by
  obtain ⟨tl, htl⟩ := combList_exists_cons ms
  rw [htl]
  rfl

private def maskLinComb (n k : ℕ) (ms : List ℕ) (a : Fin k → ZMod 2) : Fin n → ZMod 2 :=
  ∑ r : Fin k, a r • ofMask n (ms.getD r.1 0)

private lemma maskLinComb_cons (n k m : ℕ) (ms : List ℕ) (x : ZMod 2) (a : Fin k → ZMod 2) :
    maskLinComb n (k + 1) (m :: ms) (Fin.cons x a) =
      x • ofMask n m + maskLinComb n k ms a := by
  simp [maskLinComb, Fin.sum_univ_succ]

private lemma combList_map_ofMask (n : ℕ) (ms : List ℕ) :
    (combList ms).map (ofMask n) =
      (coeffsList ms.length).map (maskLinComb n ms.length ms) := by
  induction ms with
  | nil => simp [combList, coeffsList, maskLinComb]
  | cons m ms ih =>
    rw [combList, List.map_append, List.map_map, ih, List.length_cons, coeffsList.eq_2,
      List.map_append, List.map_map, List.map_map]
    congr 1
    · refine List.map_congr_left fun a _ ↦ ?_
      simp [maskLinComb_cons]
    · have hfn : (ofMask n ∘ fun x ↦ x ^^^ m) = (fun v ↦ ofMask n m + v) ∘ ofMask n := by
        funext x
        simp [ofMask_xor, add_comm]
      rw [hfn, ← List.map_map, ih, List.map_map]
      refine List.map_congr_left fun a _ ↦ ?_
      simp [maskLinComb_cons]

private lemma combList_tail_map_ofMask (n : ℕ) (ms : List ℕ) :
    (combList ms).tail.map (ofMask n) =
      (coeffsList ms.length).tail.map (maskLinComb n ms.length ms) := by
  have h := combList_map_ofMask n ms
  rw [combList_eq_zero_cons ms, coeffsList_eq_zero_cons ms.length, List.map_cons,
    List.map_cons] at h
  exact (List.cons.inj h).2

private lemma vecMul_eq_maskLinComb {k n : ℕ} {G : Matrix (Fin k) (Fin n) (ZMod 2)} {ms : List ℕ}
    (hm : matMatchesMasks G ms = true) (a : Fin k → ZMod 2) :
    a ᵥ* G = maskLinComb n k ms a := by
  rw [maskLinComb, Matrix.vecMul_eq_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  change a r • G r = a r • ofMask n (ms.getD r.1 0)
  rw [matMatchesMasks_row hm r]

private lemma coeffsList_tail_vecMul_all {k n : ℕ} {G : Matrix (Fin k) (Fin n) (ZMod 2)}
    {ms : List ℕ} (hm : matMatchesMasks G ms = true) (P : (Fin n → ZMod 2) → Bool) :
    (combList ms).tail.all (fun m ↦ P (ofMask n m)) = true ↔
      ∀ a : Fin k → ZMod 2, a ≠ 0 → P (a ᵥ* G) = true := by
  have hlen := matMatchesMasks_length hm
  subst hlen
  have hmap := combList_tail_map_ofMask n ms
  have hall : (combList ms).tail.all (fun m ↦ P (ofMask n m)) =
      ((combList ms).tail.map (ofMask n)).all P := by
    rw [List.all_map]
    rfl
  rw [hall, hmap, List.all_map, List.all_eq_true]
  constructor
  · intro h a ha
    have hpa := h a ((mem_coeffsList_tail_iff a).mpr ha)
    rwa [Function.comp_apply, ← vecMul_eq_maskLinComb hm a] at hpa
  · intro h a ha
    rw [Function.comp_apply, ← vecMul_eq_maskLinComb hm a]
    exact h a ((mem_coeffsList_tail_iff a).mp ha)

private lemma coeffsList_tail_vecMul_any {k n : ℕ} {G : Matrix (Fin k) (Fin n) (ZMod 2)}
    {ms : List ℕ} (hm : matMatchesMasks G ms = true) (P : (Fin n → ZMod 2) → Bool) :
    (combList ms).tail.any (fun m ↦ P (ofMask n m)) = true ↔
      ∃ a : Fin k → ZMod 2, a ≠ 0 ∧ P (a ᵥ* G) = true := by
  have hlen := matMatchesMasks_length hm
  subst hlen
  have hmap := combList_tail_map_ofMask n ms
  have hany : (combList ms).tail.any (fun m ↦ P (ofMask n m)) =
      ((combList ms).tail.map (ofMask n)).any P := by
    rw [List.any_map]
    rfl
  rw [hany, hmap, List.any_map, List.any_eq_true]
  constructor
  · rintro ⟨a, ha, hpa⟩
    refine ⟨a, (mem_coeffsList_tail_iff a).mp ha, ?_⟩
    rwa [Function.comp_apply, ← vecMul_eq_maskLinComb hm a] at hpa
  · rintro ⟨a, ha, hpa⟩
    refine ⟨a, (mem_coeffsList_tail_iff a).mpr ha, ?_⟩
    rwa [Function.comp_apply, ← vecMul_eq_maskLinComb hm a]

private lemma countP_combList_eq_card_filter {k n : ℕ} {G : Matrix (Fin k) (Fin n) (ZMod 2)}
    {ms : List ℕ} (hm : matMatchesMasks G ms = true) (P : (Fin n → ZMod 2) → Prop)
    [DecidablePred P] :
    (combList ms).countP (fun m ↦ decide (P (ofMask n m))) =
      (Finset.univ.filter fun a : Fin k → ZMod 2 ↦ P (a ᵥ* G)).card := by
  have hlen := matMatchesMasks_length hm
  subst hlen
  have hmap := combList_map_ofMask n ms
  have hc1 : (combList ms).countP (fun m ↦ decide (P (ofMask n m))) =
      ((combList ms).map (ofMask n)).countP (fun x ↦ decide (P x)) := by
    rw [List.countP_map]
    rfl
  rw [hc1, hmap, List.countP_map, List.countP_eq_length_filter]
  have hnodup : ((coeffsList ms.length).filter
      ((fun x ↦ decide (P x)) ∘ maskLinComb n ms.length ms)).Nodup :=
    (coeffsList_nodup ms.length).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext a
  simp [mem_coeffsList a, vecMul_eq_maskLinComb hm a]

private lemma isHullMask_iff_mem_dual {k n : ℕ} {G : Matrix (Fin k) (Fin n) (ZMod 2)}
    {ms : List ℕ} (hm : matMatchesMasks G ms = true) (m : ℕ) :
    isHullMask n ms m = true ↔ ∀ r : Fin k, ofMask n m ⬝ᵥ G r = 0 := by
  have hlen := matMatchesMasks_length hm
  simp only [isHullMask, List.all_eq_true, beq_iff_eq]
  constructor
  · intro h r
    have hr := matMatchesMasks_row hm r
    have hmr : ms[r.1]'(hlen ▸ r.isLt) ∈ ms := List.getElem_mem _
    have hm_zero := h _ hmr
    rw [hr, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen ▸ r.isLt), Option.getD_some]
    exact (dotProduct_ofMask_eq_zero_iff n m _).mpr hm_zero
  · intro h mr hmr
    rw [List.mem_iff_getElem] at hmr
    obtain ⟨i, hi, rfl⟩ := hmr
    let r : Fin k := ⟨i, hlen ▸ hi⟩
    have hr := matMatchesMasks_row hm r
    have hdot := h r
    rw [hr, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hdot
    exact (dotProduct_ofMask_eq_zero_iff n m _).mp hdot

private lemma mem_euclideanDual_generatedBy_iff {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (x : Fin n → ZMod 2) :
    x ∈ G.generatedBy.euclideanDual ↔ ∀ r : Fin k, x ⬝ᵥ G r = 0 := by
  rw [Matrix.generatedBy_eq_span_rows]
  constructor
  · intro hx r
    exact (Submodule.mem_euclideanDual'.mp hx) (G.row r) (Submodule.subset_span ⟨r, rfl⟩)
  · intro hr
    rw [Submodule.mem_euclideanDual']
    intro y hy
    rw [Submodule.mem_span_range_iff_exists_fun] at hy
    obtain ⟨c, rfl⟩ := hy
    rw [dotProduct_sum]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [dotProduct_smul]
    dsimp only [Matrix.row]
    rw [hr r, smul_zero]

private lemma incAt_length (k : ℕ) (xs : List ℕ) : (incAt k xs).length = xs.length := by
  induction xs generalizing k with
  | nil => simp [incAt]
  | cons x xs ih =>
    cases k with
    | zero => simp [incAt]
    | succ k => simp [incAt, ih]

private lemma incAt_getElem? (k : ℕ) (xs : List ℕ) (w : ℕ) (hw : w < xs.length) :
    (incAt k xs)[w]? = some (xs[w] + if k = w then 1 else 0) := by
  induction xs generalizing k w with
  | nil => exact absurd hw (Nat.not_lt_zero w)
  | cons x xs ih =>
    cases k with
    | zero =>
      cases w with
      | zero => simp [incAt]
      | succ w => simp [incAt]
    | succ k =>
      cases w with
      | zero => simp [incAt]
      | succ w =>
        simpa [incAt] using ih k w (Nat.lt_of_succ_lt_succ hw)

private lemma foldl_incAt_length {α : Type*} (f : α → ℕ) (xs : List α) (acc : List ℕ) :
    (xs.foldl (fun h x ↦ incAt (f x) h) acc).length = acc.length := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, ih, incAt_length]

private lemma foldl_incAt_getElem? {α : Type*} (f : α → ℕ) (xs : List α) (acc : List ℕ)
    (w : ℕ) (hw : w < acc.length) :
    (xs.foldl (fun h x ↦ incAt (f x) h) acc)[w]? =
      some (acc[w] + xs.countP (fun x ↦ f x == w)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    have hw' : w < (incAt (f x) acc).length := by rw [incAt_length]; exact hw
    rw [List.foldl_cons, ih (incAt (f x) acc) hw', List.countP_cons]
    have hget := incAt_getElem? (f x) acc w hw
    have hget' : (incAt (f x) acc)[w]? = some (incAt (f x) acc)[w] := List.getElem?_eq_getElem hw'
    rw [hget'] at hget
    have heq := Option.some.inj hget
    rw [heq]
    by_cases hfx : f x = w
    · simp [hfx]
      omega
    · simp [hfx]

private lemma maskWeightHist_length (n : ℕ) (xs : List ℕ) :
    (maskWeightHist n xs).length = n + 1 := by
  rw [maskWeightHist, foldl_incAt_length, List.length_replicate]

private lemma maskWeightHist_getElem (n : ℕ) (xs : List ℕ) (w : ℕ) (hw : w < n + 1) :
    (maskWeightHist n xs)[w]'(by rw [maskWeightHist_length]; exact hw) =
      xs.countP (fun m ↦ bitWeight n m == w) := by
  have hw0 : w < (List.replicate (n + 1) 0).length := by rw [List.length_replicate]; exact hw
  have hw1 : w < (maskWeightHist n xs).length := by rw [maskWeightHist_length]; exact hw
  have h1 := foldl_incAt_getElem? (bitWeight n) xs (List.replicate (n + 1) 0) w hw0
  change (maskWeightHist n xs)[w]? = some ((List.replicate (n + 1) 0)[w] + _) at h1
  rw [List.getElem?_eq_getElem hw1, List.getElem_replicate, zero_add] at h1
  exact Option.some.inj h1

/-- Row linear independence for `G` proved from `matMatchesMasks` and `linearIndepCheck`. -/
theorem linearIndependent_of_bitmasks {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (ms : List ℕ) (hm : matMatchesMasks G ms = true) (hcheck : linearIndepCheck n ms = true) :
    LinearIndependent (ZMod 2) G.row := by
  refine linearIndependent_row_of_forall_vecMul G fun a ha ↦ ?_
  have hall := (coeffsList_tail_vecMul_all hm fun x ↦ decide (0 < hammingNorm x)).mp (by
    simpa only [linearIndepCheck, hammingNorm_ofMask] using hcheck) a ha
  rw [decide_eq_true_eq] at hall
  intro h0
  simp [h0] at hall

/-- Minimum Hamming distance of `G.generatedBy` proved via `minDistChecks`. -/
theorem hammingMinDist_eq_of_bitmasks {k n d : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (ms : List ℕ) (hli : LinearIndependent (ZMod 2) G.row)
    (hm : matMatchesMasks G ms = true) (hd : minDistChecks n d ms = true) :
    (G.generatedBy : Set (Fin n → ZMod 2)).hammingMinDist = d := by
  simp only [minDistChecks, Bool.and_eq_true] at hd
  have hall := (coeffsList_tail_vecMul_all hm fun x ↦ decide (d ≤ hammingNorm x)).mp (by
    simpa only [hammingNorm_ofMask] using hd.1)
  have hany := (coeffsList_tail_vecMul_any hm fun x ↦ hammingNorm x == d).mp (by
    simpa only [hammingNorm_ofMask] using hd.2)
  obtain ⟨a₀, ha₀, hnorm₀⟩ := hany
  rw [beq_iff_eq] at hnorm₀
  exact hammingMinDist_generatedBy_eq_of_forall G hli a₀ ha₀ hnorm₀
    fun a ha ↦ decide_eq_true_eq.mp (hall a ha)

/-- Hull dimension of `G.generatedBy` proved via `hullCountCheck`. -/
theorem hullDim_eq_of_bitmasks {k n l : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (ms : List ℕ) (hli : LinearIndependent (ZMod 2) G.row)
    (hm : matMatchesMasks G ms = true) (hl : hullCountCheck n l ms = true) :
    G.generatedBy.hullDim = l := by
  refine hullDim_generatedBy_eq_of_card G hli ?_
  have hcnt : (combList ms).countP (isHullMask n ms) = 2 ^ l := by
    simpa [hullCountCheck] using hl
  classical
  let P : (Fin n → ZMod 2) → Prop := fun x ↦ ∀ r : Fin k, x ⬝ᵥ G r = 0
  have hpred : (combList ms).countP (isHullMask n ms) =
      (combList ms).countP fun m ↦ decide (P (ofMask n m)) := by
    congr 1
    funext m
    exact Bool.eq_iff_iff.mpr (by
      rw [decide_eq_true_eq]
      exact isHullMask_iff_mem_dual hm m)
  rw [hpred, countP_combList_eq_card_filter hm P] at hcnt
  rw [← hcnt]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
  constructor
  · intro h r
    have hdot : (a ᵥ* G) ⬝ᵥ G r = (a ᵥ* (G * Gᵀ)) r := by
      simp only [Matrix.vecMul, Matrix.mul_apply, dotProduct, Finset.mul_sum, Finset.sum_mul,
        Matrix.transpose_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hdot, h, Pi.zero_apply]
  · intro h
    ext r
    have hdot : (a ᵥ* (G * Gᵀ)) r = (a ᵥ* G) ⬝ᵥ G r := by
      simp only [Matrix.vecMul, Matrix.mul_apply, dotProduct, Finset.mul_sum, Finset.sum_mul,
        Matrix.transpose_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hdot, h r, Pi.zero_apply]

/-- Combined codeword weight spectrum and hull weight spectrum on weights `0..n`. -/
noncomputable def codeInvariant {n : ℕ} (B : TauCeti.LinearCode (ZMod 2) (Fin n)) :
    List ℕ × List ℕ :=
  ((List.range (n + 1)).map fun w ↦ (B : Set (Fin n → ZMod 2)).weightDistribution w,
   (List.range (n + 1)).map fun w ↦
     (B.euclideanHull : Set (Fin n → ZMod 2)).weightDistribution w)

private lemma countP_filter_eq {α : Type*} (xs : List α) (p q : α → Bool) :
    (xs.filter p).countP q = xs.countP fun x ↦ p x && q x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases hp : p x = true
    · rw [List.filter_cons_of_pos hp, List.countP_cons, List.countP_cons, ih, hp]
      simp
    · have hpf : p x = false := Bool.eq_false_iff.mpr hp
      rw [List.filter_cons_of_neg (by simp [hpf]), List.countP_cons, ih]
      simp [hpf]

/-- Computes `codeInvariant G.generatedBy` via `codeWeightHist` and `hullWeightHist`. -/
theorem codeInvariant_eq_of_bitmasks {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (ms : List ℕ) (hli : LinearIndependent (ZMod 2) G.row)
    (hm : matMatchesMasks G ms = true) :
    codeInvariant G.generatedBy = (codeWeightHist n ms, hullWeightHist n ms) := by
  have hinj : Function.Injective G.vecMul := Matrix.vecMul_injective_iff.mpr hli
  have hcode : (List.range (n + 1)).map
      (fun w ↦ (G.generatedBy : Set (Fin n → ZMod 2)).weightDistribution w) =
      codeWeightHist n ms := by
    refine List.ext_getElem (by simp [codeWeightHist, maskWeightHist_length]) fun w hw₁ _ ↦ ?_
    have hw : w < n + 1 := by simpa using hw₁
    rw [List.getElem_map, List.getElem_range]
    change (G.generatedBy : Set (Fin n → ZMod 2)).weightDistribution w =
      (maskWeightHist n (combList ms))[w]'(by rw [maskWeightHist_length]; exact hw)
    rw [maskWeightHist_getElem n _ w hw, Set.weightDistribution_def]
    let e : {a : Fin k → ZMod 2 // hammingNorm (a ᵥ* G) = w} ≃
        {x : Fin n → ZMod 2 // x ∈ (G.generatedBy : Set (Fin n → ZMod 2)) ∧
          hammingNorm x = w} :=
      { toFun := fun a ↦ ⟨a.1 ᵥ* G, Matrix.mem_generatedBy_iff.mpr ⟨a.1, rfl⟩, a.2⟩
        invFun := fun x ↦
          ⟨Classical.choose (Matrix.mem_generatedBy_iff.mp x.2.1),
           by rw [Classical.choose_spec (Matrix.mem_generatedBy_iff.mp x.2.1)]; exact x.2.2⟩
        left_inv := fun a ↦ Subtype.ext <| hinj <|
          Classical.choose_spec (Matrix.mem_generatedBy_iff.mp
            (Matrix.mem_generatedBy_iff.mpr ⟨a.1, rfl⟩))
        right_inv := fun x ↦ Subtype.ext <|
          Classical.choose_spec (Matrix.mem_generatedBy_iff.mp x.2.1) }
    rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hcnt := countP_combList_eq_card_filter hm (fun x ↦ hammingNorm x = w)
    rw [← hcnt]
    congr 1
    funext m
    rw [Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq, hammingNorm_ofMask]
  have hhull : (List.range (n + 1)).map
      (fun w ↦ (G.generatedBy.euclideanHull : Set (Fin n → ZMod 2)).weightDistribution w) =
      hullWeightHist n ms := by
    refine List.ext_getElem (by simp [hullWeightHist, maskWeightHist_length]) fun w hw₁ _ ↦ ?_
    have hw : w < n + 1 := by simpa using hw₁
    rw [List.getElem_map, List.getElem_range]
    change (G.generatedBy.euclideanHull : Set (Fin n → ZMod 2)).weightDistribution w =
      (maskWeightHist n ((combList ms).filter (isHullMask n ms)))[w]'(by
        rw [maskWeightHist_length]; exact hw)
    rw [maskWeightHist_getElem n _ w hw, countP_filter_eq, Set.weightDistribution_def]
    let e : {a : Fin k → ZMod 2 // (∀ r : Fin k, (a ᵥ* G) ⬝ᵥ G r = 0) ∧
          hammingNorm (a ᵥ* G) = w} ≃
        {x : Fin n → ZMod 2 // x ∈ (G.generatedBy.euclideanHull : Set (Fin n → ZMod 2)) ∧
          hammingNorm x = w} :=
      { toFun := fun a ↦ ⟨a.1 ᵥ* G,
          Submodule.mem_euclideanHull.mpr ⟨Matrix.mem_generatedBy_iff.mpr ⟨a.1, rfl⟩,
            (mem_euclideanDual_generatedBy_iff G (a.1 ᵥ* G)).mpr a.2.1⟩, a.2.2⟩
        invFun := fun x ↦
          ⟨Classical.choose (Matrix.mem_generatedBy_iff.mp
              (Submodule.mem_euclideanHull.mp x.2.1).1),
           by
             have hsp := Classical.choose_spec (Matrix.mem_generatedBy_iff.mp
               (Submodule.mem_euclideanHull.mp x.2.1).1)
             rw [hsp]
             exact ⟨(mem_euclideanDual_generatedBy_iff G x.1).mp
               (Submodule.mem_euclideanHull.mp x.2.1).2, x.2.2⟩⟩
        left_inv := fun a ↦ Subtype.ext <| hinj <|
          Classical.choose_spec (Matrix.mem_generatedBy_iff.mp
            (Matrix.mem_generatedBy_iff.mpr ⟨a.1, rfl⟩))
        right_inv := fun x ↦ Subtype.ext <|
          Classical.choose_spec (Matrix.mem_generatedBy_iff.mp
            (Submodule.mem_euclideanHull.mp x.2.1).1) }
    rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_subtype]
    classical
    let P : (Fin n → ZMod 2) → Prop := fun x ↦ (∀ r : Fin k, x ⬝ᵥ G r = 0) ∧ hammingNorm x = w
    have hcnt := countP_combList_eq_card_filter hm P
    rw [← hcnt]
    congr 1
    funext m
    dsimp only [P]
    rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      isHullMask_iff_mem_dual hm m, hammingNorm_ofMask]
  exact Prod.ext hcode hhull

end BitmaskVerification

/-! ### Permutation Inequivalence and Analytical Distance Bounds -/

section InequivalenceAndOptimality

/-- Permutation equivalence of binary linear codes descends to their Euclidean hulls. -/
theorem isPermutationEquivalent_euclideanHull {F ι κ : Type*} [Field F]
    [Fintype ι] [Fintype κ] {C : TauCeti.LinearCode F ι} {D : TauCeti.LinearCode F κ}
    (h : TauCeti.IsPermutationEquivalent C D) :
    TauCeti.IsPermutationEquivalent C.euclideanHull D.euclideanHull := by
  rw [TauCeti.isPermutationEquivalent_iff] at h ⊢
  obtain ⟨e, he⟩ := h
  refine ⟨e, ?_⟩
  rw [← he, Submodule.euclideanHull_map_funCongrLeft]

/-- Permutation-equivalent free `FineRingE` codes have equal `codeInvariant` on residue codes. -/
theorem codeInvariant_eq_of_isPermutationEquivalent {n : ℕ}
    {C₁ C₂ : FineRingECode (Fin n)} (h₁ : C₁.IsFree) (h₂ : C₂.IsFree)
    (heq : C₁.IsPermutationEquivalent C₂) :
    codeInvariant C₁.residueCode = codeInvariant C₂.residueCode := by
  have hres : TauCeti.IsPermutationEquivalent C₁.residueCode C₂.residueCode :=
    (thm5_isPermutationEquivalent_iff_residueCode h₁ h₂).mp heq
  have hhull : TauCeti.IsPermutationEquivalent
      C₁.residueCode.euclideanHull C₂.residueCode.euclideanHull :=
    isPermutationEquivalent_euclideanHull hres
  ext1
  · exact List.map_congr_left fun w _ ↦ hres.weightDistribution_eq w
  · exact List.map_congr_left fun w _ ↦ hhull.weightDistribution_eq w

/-- Proves pairwise permutation inequivalence of a list of free `FineRingE` codes from `Nodup` of
computed `codeInvariant` tags. -/
theorem pairwise_not_isPermutationEquivalent_of_zip {n : ℕ}
    (entries : List (FineRingECode (Fin n) × (List ℕ × List ℕ)))
    (hfree : ∀ p ∈ entries, p.1.IsFree)
    (hmatch : ∀ p ∈ entries, codeInvariant p.1.residueCode = p.2)
    (hnodup : (entries.map Prod.snd).Nodup) :
    (entries.map Prod.fst).Pairwise (fun C₁ C₂ ↦ ¬ C₁.IsPermutationEquivalent C₂) := by
  induction entries with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons, List.pairwise_cons] at hnodup ⊢
    refine ⟨?_, ih (fun p hp ↦ hfree p (List.mem_cons_of_mem hd hp))
      (fun p hp ↦ hmatch p (List.mem_cons_of_mem hd hp)) hnodup.2⟩
    intro C' hC' heq
    simp only [List.mem_map] at hC'
    obtain ⟨p', hp', rfl⟩ := hC'
    have hinv := codeInvariant_eq_of_isPermutationEquivalent
      (hfree hd List.mem_cons_self) (hfree p' (List.mem_cons_of_mem hd hp')) heq
    rw [hmatch hd List.mem_cons_self, hmatch p' (List.mem_cons_of_mem hd hp')] at hinv
    exact hnodup.1 (hinv ▸ List.mem_map_of_mem hp')

/-- Computable binary Griesmer bound matching `TauCeti.griesmerBound 2 k d`. -/
@[expose] def griesmer2 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, d => d + griesmer2 k ((d + 1) / 2)

/-- `griesmer2 k d` coincides with `TauCeti.griesmerBound 2 k d`. -/
theorem griesmer2_eq (k d : ℕ) : griesmer2 k d = TauCeti.griesmerBound 2 k d := by
  induction k generalizing d with
  | zero => simp [griesmer2, TauCeti.griesmerBound_zero_middle]
  | succ k ih =>
    rw [griesmer2, TauCeti.griesmerBound_succ (by decide : 1 ≤ 2), ih]
    simp

/-- Decidable certificate selecting one of the analytical distance upper-bound theorems from
`BinaryBounds` and `OptimalBounds` covering all `50` optimal `(n, k, l)` triples for `2 ≤ n ≤ 8`. -/
@[expose] def hasAnalyticalDistBound (n k l d : ℕ) : Bool :=
  decide (n ≤ d) ||
  (decide (1 ≤ k) && decide (n < griesmer2 k (d + 1))) ||
  (decide (1 ≤ k) && (k == l) && (d % 2 == 0) && decide (n < griesmer2 k (d + 2))) ||
  ((k == n - 1) && (l == 1) && (n % 2 == 1) && (d == 1)) ||
  ((k == 2) && (l == 1) &&
    (((n == 4) && (d == 1)) || ((n == 6) && (d == 3)) || ((n == 8) && (d == 4)))) ||
  ((k == n - 2) && (l == 2) && (n % 2 == 1) && decide (2 ≤ n) && (d == 1)) ||
  ((k == n - 2) && (l == 1) && (n % 2 == 0) && decide (2 ≤ n) && (d == 1)) ||
  ((n == 8) && (k == 5) && (d == 2)) ||
  ((n == 7) && (k == 4) && (l != 3) && (d == 2)) ||
  ((n == 6) && (k == 3) && (l != 2) && (d == 2)) ||
  ((n == 8) && (k == 4) && (l != 4) && (d == 3)) ||
  ((n == 7) && (k == 3) && (l != 3) && (d == 3))

/-- Analytical upper bound on minimum Hamming distance for binary `[n, k]` codes of hull
dimension `l` certified by `hasAnalyticalDistBound n k l d = true`. -/
theorem hammingMinDist_le_of_analyticalBound {n k l d : ℕ}
    (hb : hasAnalyticalDistBound n k l d = true)
    {B : TauCeti.LinearCode (ZMod 2) (Fin n)}
    (hdim : Module.finrank (ZMod 2) B = k) (hhull : B.hullDim = l) :
    (B : Set (Fin n → ZMod 2)).hammingMinDist ≤ d := by
  simp only [hasAnalyticalDistBound, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, bne_iff_ne, ne_eq] at hb
  rcases hb with ((((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11) | h12
  · have hle : (B : Set (Fin n → ZMod 2)).hammingMinDist ≤ n := by
      simpa [Fintype.card_fin] using Set.hammingMinDist_le_card (C := (B : Set (Fin n → ZMod 2)))
    exact hle.trans h1
  · rw [griesmer2_eq] at h2
    exact hammingMinDist_le_of_griesmer_lt h2.1 h2.2 hdim
  · rcases h3 with ⟨⟨⟨hk, rfl⟩, hdev⟩, hgr⟩
    rw [griesmer2_eq] at hgr
    exact hammingMinDist_le_of_selfOrth_griesmer hk (even_iff_two_dvd.mpr
      (Nat.dvd_of_mod_eq_zero hdev)) hgr hdim hhull
  · rcases h4 with ⟨⟨⟨rfl, rfl⟩, hn⟩, rfl⟩
    exact hammingMinDist_le_one_of_finrank_pred_hullDim_one_odd (Nat.odd_iff.mpr hn) hdim hhull
  · rcases h5 with ⟨⟨rfl, rfl⟩, hnd⟩
    exact hammingMinDist_le_of_finrank_two_hullDim_one hdim hhull
      (by rcases hnd with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ <;> simp)
  · rcases h6 with ⟨⟨⟨⟨rfl, rfl⟩, hn⟩, hn2⟩, rfl⟩
    exact hammingMinDist_le_one_of_codim_two_hullDim_two_odd
      (Nat.odd_iff.mpr hn) hn2 hdim hhull
  · rcases h7 with ⟨⟨⟨⟨rfl, rfl⟩, hn⟩, hn2⟩, rfl⟩
    exact hammingMinDist_le_one_of_codim_two_hullDim_one_even
      (Nat.even_iff.mpr hn) hn2 hdim hhull
  · rcases h8 with ⟨⟨rfl, rfl⟩, rfl⟩
    exact hammingMinDist_le_two_of_fin8_finrank5 hdim
  · rcases h9 with ⟨⟨⟨rfl, rfl⟩, hl⟩, rfl⟩
    exact hammingMinDist_le_two_of_fin7_finrank4_hullDim_ne_three hdim (hhull.symm ▸ hl)
  · rcases h10 with ⟨⟨⟨rfl, rfl⟩, hl⟩, rfl⟩
    exact hammingMinDist_le_two_of_fin6_finrank3_hullDim_ne_two hdim (hhull.symm ▸ hl)
  · rcases h11 with ⟨⟨⟨rfl, rfl⟩, hl⟩, rfl⟩
    exact hammingMinDist_le_three_of_fin8_finrank4_hullDim_ne_four hdim (hhull.symm ▸ hl)
  · rcases h12 with ⟨⟨⟨rfl, rfl⟩, hl⟩, rfl⟩
    exact hammingMinDist_le_three_of_fin7_finrank3_hullDim_ne_three hdim (hhull.symm ▸ hl)

/-- Full parameter + `l`-optimality certificate for `generatedBy (FineRingE.kappaMatrix G)` from
linear independence and computable bitmask checks. -/
theorem tableEntrySpec_of_bitmasks {n k l d : ℕ}
    (G : Matrix (Fin k) (Fin n) (ZMod 2)) (ms : List ℕ)
    (hli : LinearIndependent (ZMod 2) G.row)
    (hm : matMatchesMasks G ms = true)
    (hd : minDistChecks n d ms = true)
    (hl : hullCountCheck n l ms = true)
    (hb : hasAnalyticalDistBound n k l d = true) :
    let C := FineRingECode.generatedBy (FineRingE.kappaMatrix G)
    C.IsFree ∧ C.codeRank = k ∧ hullRank C = l ∧
      (C : Set (Fin n → FineRingE)).hammingMinDist = d ∧ IsOptimalHullCode C l := by
  intro C
  have hCfree : C.IsFree := isFree_generatedBy_kappaMatrix G
  have hCdim : Module.finrank (ZMod 2) G.generatedBy = k :=
    finrank_generatedBy_eq_of_linearIndependent G hli
  have hCrank : C.codeRank = k := by
    dsimp only [C]
    rwa [codeRank_def, residueCode_generatedBy_kappaMatrix]
  have hGhull : G.generatedBy.hullDim = l := hullDim_eq_of_bitmasks G ms hli hm hl
  have hChull : hullRank C = l := by
    dsimp only [C]
    rwa [thm3_hullRank_eq_hullDim hCfree, residueCode_generatedBy_kappaMatrix]
  have hGdist : (G.generatedBy : Set (Fin n → ZMod 2)).hammingMinDist = d :=
    hammingMinDist_eq_of_bitmasks G ms hli hm hd
  have hCdist : (C : Set (Fin n → FineRingE)).hammingMinDist = d := by
    dsimp only [C]
    rwa [hCfree.hammingMinDist_eq_residueCode, residueCode_generatedBy_kappaMatrix]
  have hCopt : IsOptimalHullCode C l :=
    isOptimalHullCode_of_binary_optimal G hCdim hGhull hGdist fun B hBd hBh ↦
      hammingMinDist_le_of_analyticalBound hb hBd hBh
  exact ⟨hCfree, hCrank, hChull, hCdist, hCopt⟩

/-- Specialization of `tableEntrySpec_of_bitmasks` to systematic generator matrices `sysGen P`. -/
theorem tableEntrySpec_sysGen {k m l d : ℕ}
    (P : Matrix (Fin k) (Fin m) (ZMod 2)) (ms : List ℕ)
    (hm : matMatchesMasks (sysGen P) ms = true)
    (hd : minDistChecks (k + m) d ms = true)
    (hl : hullCountCheck (k + m) l ms = true)
    (hb : hasAnalyticalDistBound (k + m) k l d = true) :
    let C := FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen P))
    C.IsFree ∧ C.codeRank = k ∧ hullRank C = l ∧
      (C : Set (Fin (k + m) → FineRingE)).hammingMinDist = d ∧ IsOptimalHullCode C l :=
  tableEntrySpec_of_bitmasks (sysGen P) ms (linearIndependent_row_sysGen P) hm hd hl hb

/-- Parameter verification (without optimality claim) for arbitrary non-optimal or erratum
matrices via bitmasks. -/
theorem codeParams_of_bitmasks {n k l d : ℕ}
    (G : Matrix (Fin k) (Fin n) (ZMod 2)) (ms : List ℕ)
    (hli : LinearIndependent (ZMod 2) G.row)
    (hm : matMatchesMasks G ms = true)
    (hd : minDistChecks n d ms = true)
    (hl : hullCountCheck n l ms = true) :
    let C := FineRingECode.generatedBy (FineRingE.kappaMatrix G)
    C.IsFree ∧ C.codeRank = k ∧ hullRank C = l ∧
      (C : Set (Fin n → FineRingE)).hammingMinDist = d := by
  intro C
  have hCfree : C.IsFree := isFree_generatedBy_kappaMatrix G
  have hCrank : C.codeRank = k := by
    dsimp only [C]
    rw [codeRank_def, residueCode_generatedBy_kappaMatrix]
    exact finrank_generatedBy_eq_of_linearIndependent G hli
  have hChull : hullRank C = l := by
    dsimp only [C]
    rw [thm3_hullRank_eq_hullDim hCfree, residueCode_generatedBy_kappaMatrix]
    exact hullDim_eq_of_bitmasks G ms hli hm hl
  have hCdist : (C : Set (Fin n → FineRingE)).hammingMinDist = d := by
    dsimp only [C]
    rw [hCfree.hammingMinDist_eq_residueCode, residueCode_generatedBy_kappaMatrix]
    exact hammingMinDist_eq_of_bitmasks G ms hli hm hd
  exact ⟨hCfree, hCrank, hChull, hCdist⟩

end InequivalenceAndOptimality

end Papers.arxiv_2512_12335
