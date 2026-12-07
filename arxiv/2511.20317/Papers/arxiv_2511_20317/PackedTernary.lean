module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. I. Perminov, "Fast Matrix Multiplication
   via Ternary Meta Flip Graphs", arXiv:2511.20317, https://arxiv.org/abs/2511.20317. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20317.Defs

import Mathlib.Logic.Equiv.Fin.Basic

/-!
# One-Bit Packed Ternary Representation and Bitwise Ternary Arithmetic

This module formalizes Section 3.5 (`main.tex`, lines 439–481) of
A. I. Perminov, *"Fast Matrix Multiplication via Ternary Meta Flip Graphs"* (`arXiv:2511.20317`).

## Main definitions

* `Papers.arxiv_2511_20317.PackedTernary`: two-bitmask packed representation (`digits`, `signs :
  BitVec w`) of a length-`w` ternary vector over `Z_T = {-1, 0, 1}` (specializing to `w = 64` for
  `uint64_t` in `PackedTernary64`).
* `PackedTernary.IsCanonical`, `PackedTernary.decode`, `PackedTernary.encode`: canonical invariant
  (`signs &&& digits = signs`) and bijection with ternary vectors `Fin w → ℤ`.
* `PackedTernary.add`, `PackedTernary.sub`, `PackedTernary.neg`, `PackedTernary.beq`,
  `PackedTernary.bne`, `PackedTernary.isNeg`: exact bitwise arithmetic and comparison formulas
  from `main.tex:459–478`.
* `PackedTernary.encodeMatrix`, `PackedTernary.decodeMatrix`: encoding of `m × n` ternary
  matrices with `m * n ≤ w` (e.g. `m * n ≤ 64` as in `main.tex:627`).

## Main results

* `PackedTernary.add_isCanonical`, `PackedTernary.add_valid_iff`,
  `PackedTernary.decode_add_of_valid`: complete soundness and overflow-detection completeness of
  bitwise ternary addition.
* `PackedTernary.sub_isCanonical`, `PackedTernary.sub_valid_iff`,
  `PackedTernary.decode_sub_of_valid`: complete soundness and overflow-detection completeness of
  bitwise ternary subtraction.
* `PackedTernary.beq_iff_decode_eq`, `PackedTernary.bne_iff_decode_ne`,
  `PackedTernary.isNeg_iff_decode_eq_neg`: soundness and completeness of bitwise equality,
  inequality, and negation comparison for canonical packed vectors, plus
  `PackedTernary.beq_not_sound_without_canonical` showing necessity of canonical zero-masking.
* `PackedTernary.add_encodeMatrix_valid_iff`, `PackedTernary.decodeMatrix_add_encodeMatrix`,
  `PackedTernary.sub_encodeMatrix_valid_iff`, `PackedTernary.decodeMatrix_sub_encodeMatrix`:
  matrix-level faithfulness for ternary-safe flip-graph operations.
-/

public section

namespace Papers.arxiv_2511_20317

/-- Two-bitmask packed representation of a length-`w` vector of ternary integers
`Z_T = {-1, 0, 1}` (`main.tex:444–452`): `digits` marks non-zero coordinates and `signs` marks
negative coordinates (`true` for `-1`, `false` for `+1`). -/
@[ext]
structure PackedTernary (w : ℕ) where
  /-- Bitmask indicating positions with non-zero coefficients (`main.tex:449`). -/
  digits : BitVec w
  /-- Bitmask indicating negative signs (`true` = `-1`, `false` = `+1`, `main.tex:450`). -/
  signs : BitVec w
  deriving DecidableEq

/-- The 64-bit (`uint64_t`) packed ternary vector used in FlipGraphGPU (`main.tex:445, 627`). -/
abbrev PackedTernary64 := PackedTernary 64

namespace PackedTernary

section BitSemantics

variable {w : ℕ}

/-- Build a `BitVec w` from its `w` bit values `f : Fin w → Bool`. -/
@[expose]
def bitVecOfFn : ∀ {w : ℕ}, (Fin w → Bool) → BitVec w
  | 0, _ => 0#0
  | w + 1, f => BitVec.cons (f ⟨w, Nat.lt_succ_self w⟩) (bitVecOfFn fun i ↦ f i.castSucc)

/-- Accessing bit `i` of `bitVecOfFn f` returns `f ⟨i, hi⟩`. -/
@[simp]
theorem getElem_bitVecOfFn : ∀ {w : ℕ} (f : Fin w → Bool) (i : ℕ) (hi : i < w),
    (bitVecOfFn f)[i] = f ⟨i, hi⟩
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | w + 1, f, i, hi => by
    simp only [bitVecOfFn, BitVec.getElem_cons]
    by_cases h : i = w
    · subst h
      simp
    · have hlt : i < w := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) h
      simp only [h, ↓reduceDIte]
      exact getElem_bitVecOfFn (fun j ↦ f j.castSucc) i hlt

/-- Decode a single `(digit, sign)` bit pair into `{-1, 0, 1}`. -/
@[expose]
def decodeBit (d s : Bool) : ℤ :=
  if d then (if s then -1 else 1) else 0

/-- Canonical invariant: sign bits are `false` at all zero coordinates (`signs &&& digits = signs`,
matching `main.tex:450`). -/
def IsCanonical (a : PackedTernary w) : Prop :=
  a.signs &&& a.digits = a.signs

/-- Characterization of `IsCanonical` by bitmask equality. -/
theorem isCanonical_iff (a : PackedTernary w) :
    a.IsCanonical ↔ a.signs &&& a.digits = a.signs := by
  rcases a with ⟨digits, signs⟩
  rfl

/-- Pointwise characterization of `IsCanonical`: whenever `digits[i] = false`,
`signs[i] = false`. -/
theorem isCanonical_iff_forall (a : PackedTernary w) :
    a.IsCanonical ↔ ∀ (i : ℕ) (hi : i < w), a.digits[i] = false → a.signs[i] = false := by
  rw [isCanonical_iff]
  constructor
  · intro h i hi hdi
    have hbit := congrArg (fun x : BitVec w ↦ x[i]) h
    simp only [BitVec.getElem_and, hdi, Bool.and_false] at hbit
    exact hbit.symm
  · intro h
    ext i hi
    simp only [BitVec.getElem_and]
    cases hd : a.digits[i]
    · have hs := h i hi hd
      rw [Bool.and_false, hs]
    · rw [Bool.and_true]

/-- Decode a packed ternary vector into `Fin w → ℤ`. -/
@[expose]
def decode (a : PackedTernary w) (i : Fin w) : ℤ :=
  decodeBit a.digits[i.val] a.signs[i.val]

/-- Every decoded entry of a `PackedTernary` vector lies in `Z_T = {-1, 0, 1}`. -/
theorem decode_mem_ternary (a : PackedTernary w) (i : Fin w) :
    Scheme.IsTernaryVal (a.decode i) := by
  simp only [decode, decodeBit]
  cases a.digits[i.val] <;> cases a.signs[i.val] <;> simp [Scheme.isTernaryVal_iff]

/-- Encode an integer vector `Fin w → ℤ` into a canonical `PackedTernary w` vector. -/
@[expose]
def encode (v : Fin w → ℤ) : PackedTernary w where
  digits := bitVecOfFn fun i ↦ decide (v i ≠ 0)
  signs := bitVecOfFn fun i ↦ decide (v i < 0)

/-- `encode v` always satisfies the canonical zero-masking invariant. -/
theorem encode_isCanonical (v : Fin w → ℤ) : (encode v).IsCanonical := by
  rw [isCanonical_iff_forall]
  intro i hi hdi
  simp only [encode, getElem_bitVecOfFn, decide_eq_false_iff_not, not_not] at hdi
  simp [encode, hdi]

/-- Decoding `encode v` recovers `v` exactly whenever `v` is ternary. -/
theorem decode_encode {v : Fin w → ℤ} (hv : ∀ i, Scheme.IsTernaryVal (v i)) (i : Fin w) :
    (encode v).decode i = v i := by
  rcases hv i with h | h | h <;> simp [decode, decodeBit, encode, h]

/-- Encoding `decode a` recovers `a` exactly whenever `a` is canonical. -/
theorem encode_decode {a : PackedTernary w} (ha : a.IsCanonical) :
    encode a.decode = a := by
  rw [isCanonical_iff_forall] at ha
  ext i hi
  · simp only [encode, getElem_bitVecOfFn, decode, decodeBit]
    cases a.digits[i] <;> cases a.signs[i] <;> simp
  · simp only [encode, getElem_bitVecOfFn, decode, decodeBit]
    cases hd : a.digits[i]
    · have hs := ha i hi hd
      simp [hs]
    · cases a.signs[i] <;> simp

end BitSemantics

section Arithmetic

variable {w : ℕ}

/-- Bitwise ternary addition (`main.tex:460–464`), returning the packed sum together with the
ternary-validity overflow flag `valid`. -/
@[expose]
def add (a b : PackedTernary w) : PackedTernary w × Bool :=
  let d := a.digits ^^^ b.digits
  let s := ((a.signs &&& a.digits) ||| (b.signs &&& b.digits)) &&& d
  let v := (a.digits &&& b.digits &&& ~~~(a.signs ^^^ b.signs)) == 0#w
  (⟨d, s⟩, v)

/-- Bitwise ternary subtraction (`main.tex:467–471`), returning the packed difference together with
the ternary-validity overflow flag `valid`. -/
@[expose]
def sub (a b : PackedTernary w) : PackedTernary w × Bool :=
  let d := a.digits ^^^ b.digits
  let s := ((a.signs &&& a.digits) ||| (~~~b.signs &&& b.digits)) &&& d
  let v := (a.digits &&& b.digits &&& (a.signs ^^^ b.signs)) == 0#w
  (⟨d, s⟩, v)

/-- Bitwise ternary negation (`main.tex:477`: flips sign bits on non-zero positions). -/
@[expose]
def neg (a : PackedTernary w) : PackedTernary w :=
  ⟨a.digits, ~~~a.signs &&& a.digits⟩

/-- Bitwise equality test (`main.tex:476`). -/
@[expose]
def beq (a b : PackedTernary w) : Bool :=
  (a.digits == b.digits) && (a.signs == b.signs)

/-- Bitwise inequality test (`main.tex:475`). -/
@[expose]
def bne (a b : PackedTernary w) : Bool :=
  (a.digits != b.digits) || (a.signs != b.signs)

/-- Bitwise inverse-equality (`a = -b`) test (`main.tex:477`). -/
@[expose]
def isNeg (a b : PackedTernary w) : Bool :=
  (a.digits == b.digits) && (a.signs == (~~~b.signs &&& b.digits))

private lemma bitVec_eq_zero_iff (x : BitVec w) :
    (x == 0#w) = true ↔ ∀ i : Fin w, x[i.val] = false := by
  simp only [beq_iff_eq]
  constructor
  · intro h i
    simp [h]
  · intro h
    ext i hi
    simpa using h ⟨i, hi⟩

/-- The result of `PackedTernary.add` is always canonical (zero-masked), regardless of whether the
inputs were canonical. -/
theorem add_isCanonical (a b : PackedTernary w) : (add a b).1.IsCanonical := by
  rw [isCanonical_iff_forall]
  intro i hi hdi
  simp only [add, BitVec.getElem_and] at hdi ⊢
  rw [hdi, Bool.and_false]

/-- Overflow-detection soundness and completeness for bitwise ternary addition (`main.tex:463`):
`valid_{a+b} = true` iff every coordinate sum `a_i + b_i` lies in `{-1, 0, 1}`. -/
theorem add_valid_iff (a b : PackedTernary w) :
    (add a b).2 = true ↔ ∀ i : Fin w, Scheme.IsTernaryVal (a.decode i + b.decode i) := by
  simp only [add, bitVec_eq_zero_iff]
  refine forall_congr' fun i ↦ ?_
  simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_xor, decode, decodeBit,
    Scheme.isTernaryVal_iff]
  cases a.digits[i.val] <;> cases a.signs[i.val] <;>
    cases b.digits[i.val] <;> cases b.signs[i.val] <;> decide

/-- Soundness of bitwise ternary addition (`main.tex:460–464`): whenever `valid_{a+b} = true`,
the packed result decodes entrywise to `a + b`. -/
theorem decode_add_of_valid {a b : PackedTernary w} (hv : (add a b).2 = true) (i : Fin w) :
    (add a b).1.decode i = a.decode i + b.decode i := by
  have hbit := ((bitVec_eq_zero_iff _).mp hv) i
  simp only [add, BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_xor,
    BitVec.getElem_or, decode, decodeBit] at hbit ⊢
  revert hbit
  cases a.digits[i.val] <;> cases a.signs[i.val] <;>
    cases b.digits[i.val] <;> cases b.signs[i.val] <;> decide

/-- The result of `PackedTernary.sub` is always canonical (zero-masked). -/
theorem sub_isCanonical (a b : PackedTernary w) : (sub a b).1.IsCanonical := by
  rw [isCanonical_iff_forall]
  intro i hi hdi
  simp only [sub, BitVec.getElem_and] at hdi ⊢
  rw [hdi, Bool.and_false]

/-- Overflow-detection soundness and completeness for bitwise ternary subtraction
(`main.tex:470`): `valid_{a-b} = true` iff every coordinate difference `a_i - b_i` lies in
`{-1, 0, 1}`. -/
theorem sub_valid_iff (a b : PackedTernary w) :
    (sub a b).2 = true ↔ ∀ i : Fin w, Scheme.IsTernaryVal (a.decode i - b.decode i) := by
  simp only [sub, bitVec_eq_zero_iff]
  refine forall_congr' fun i ↦ ?_
  simp only [BitVec.getElem_and, BitVec.getElem_xor, decode, decodeBit, Scheme.isTernaryVal_iff]
  cases a.digits[i.val] <;> cases a.signs[i.val] <;>
    cases b.digits[i.val] <;> cases b.signs[i.val] <;> decide

/-- Soundness of bitwise ternary subtraction (`main.tex:467–471`): whenever `valid_{a-b} = true`,
the packed result decodes entrywise to `a - b`. -/
theorem decode_sub_of_valid {a b : PackedTernary w} (hv : (sub a b).2 = true) (i : Fin w) :
    (sub a b).1.decode i = a.decode i - b.decode i := by
  have hbit := ((bitVec_eq_zero_iff _).mp hv) i
  simp only [sub, BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_xor,
    BitVec.getElem_or, decode, decodeBit] at hbit ⊢
  revert hbit
  cases a.digits[i.val] <;> cases a.signs[i.val] <;>
    cases b.digits[i.val] <;> cases b.signs[i.val] <;> decide

/-- Negation produces a canonical packed ternary vector. -/
theorem neg_isCanonical (a : PackedTernary w) : (neg a).IsCanonical := by
  rcases a with ⟨digits, signs⟩
  rw [isCanonical_iff_forall]
  intro i hi hdi
  simp only [neg, BitVec.getElem_and] at hdi ⊢
  rw [hdi, Bool.and_false]

/-- Negation decodes entrywise to integer negation `-a.decode i`. -/
theorem decode_neg (a : PackedTernary w) (i : Fin w) :
    (neg a).decode i = -a.decode i := by
  simp only [neg, decode, decodeBit, BitVec.getElem_and, BitVec.getElem_not]
  cases a.digits[i.val] <;> cases a.signs[i.val] <;> decide

/-- Negation is involutive on canonical packed ternary vectors. -/
theorem neg_neg_of_isCanonical {a : PackedTernary w} (ha : a.IsCanonical) :
    neg (neg a) = a := by
  rw [isCanonical_iff_forall] at ha
  ext i hi
  · rfl
  · simp only [neg, BitVec.getElem_and, BitVec.getElem_not]
    cases hd : a.digits[i]
    · have hs := ha i hi hd
      rw [Bool.and_false, hs]
    · cases a.signs[i] <;> simp

/-- Soundness and completeness of bitwise equality (`main.tex:476`) for canonical vectors. -/
theorem beq_iff_decode_eq {a b : PackedTernary w} (ha : a.IsCanonical) (hb : b.IsCanonical) :
    beq a b = true ↔ a.decode = b.decode := by
  rw [beq, Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
  constructor
  · rintro ⟨hd, hs⟩
    have hEq : a = b := PackedTernary.ext hd hs
    rw [hEq]
  · intro hdec
    have hEq : a = b := by
      rw [← encode_decode ha, ← encode_decode hb, hdec]
    exact ⟨congrArg digits hEq, congrArg signs hEq⟩

/-- Soundness and completeness of bitwise inequality (`main.tex:475`) for canonical vectors. -/
theorem bne_iff_decode_ne {a b : PackedTernary w} (ha : a.IsCanonical) (hb : b.IsCanonical) :
    bne a b = true ↔ a.decode ≠ b.decode := by
  have hrel : bne a b = !beq a b := by
    simp only [bne, beq, _root_.bne]
    cases (a.digits == b.digits) <;> cases (a.signs == b.signs) <;> rfl
  rw [hrel, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, beq_iff_decode_eq ha hb]

/-- Soundness and completeness of bitwise inverse-equality (`main.tex:477`) for canonical
vectors: `isNeg a b = true` iff `a.decode = -b.decode`. -/
theorem isNeg_iff_decode_eq_neg {a b : PackedTernary w} (ha : a.IsCanonical) :
    isNeg a b = true ↔ a.decode = -b.decode := by
  have hrel : isNeg a b = beq a (neg b) := rfl
  rw [hrel, beq_iff_decode_eq ha (neg_isCanonical b)]
  constructor
  · intro h
    funext i
    rw [congrFun h i, decode_neg]
    rfl
  · intro h
    funext i
    rw [congrFun h i, Pi.neg_apply, decode_neg]

/-- Sharpness witness: without canonical zero-masking (`IsCanonical`), bitwise `beq` can return
`false` on two bit-representations that decode to the exact same zero vector. -/
theorem beq_not_sound_without_canonical :
    ∃ a b : PackedTernary 1, a.decode = b.decode ∧ beq a b = false := by
  refine ⟨⟨0#1, 0#1⟩, ⟨0#1, 1#1⟩, ?_, by decide⟩
  funext i
  fin_cases i
  rfl

end Arithmetic

section MatrixBridge

/-- Encode an `m × n` integer matrix into a `PackedTernary w` bitmask (row-major order,
padded with zeros beyond `m * n`), matching the `m * n ≤ 64` layout of `main.tex:445, 627`. -/
@[expose]
def encodeMatrix {m n w : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) : PackedTernary w :=
  encode fun k : Fin w ↦
    if hk : k.val < m * n then
      let idx := finProdFinEquiv.symm ⟨k.val, hk⟩
      M idx.1 idx.2
    else 0

/-- Decode the first `m * n` coordinates of a `PackedTernary w` bitmask back into an `m × n`
matrix (requiring `m * n ≤ w`). -/
@[expose]
def decodeMatrix {m n w : ℕ} (h : m * n ≤ w) (a : PackedTernary w) :
    Matrix (Fin m) (Fin n) ℤ :=
  Matrix.of fun i j ↦
    let idx := finProdFinEquiv (i, j)
    a.decode ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt h⟩

/-- `encodeMatrix` always yields a canonical packed representation. -/
theorem encodeMatrix_isCanonical {m n w : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) :
    (encodeMatrix (w := w) M).IsCanonical :=
  encode_isCanonical _

private lemma encodeMatrix_decode_lt {m n w : ℕ} {M : Matrix (Fin m) (Fin n) ℤ}
    (hM : Scheme.IsTernaryMat M) (k : Fin w) :
    (encodeMatrix (w := w) M).decode k =
      if hk : k.val < m * n then
        let idx := finProdFinEquiv.symm ⟨k.val, hk⟩
        M idx.1 idx.2
      else 0 := by
  apply decode_encode
  intro t
  split_ifs with ht
  · exact hM _ _
  · exact Scheme.isTernaryVal_zero

private lemma encodeMatrix_decode_at {m n w : ℕ} (h : m * n ≤ w) {M : Matrix (Fin m) (Fin n) ℤ}
    (hM : Scheme.IsTernaryMat M) (i : Fin m) (j : Fin n) :
    (encodeMatrix (w := w) M).decode
        ⟨(finProdFinEquiv (i, j)).val, Nat.lt_of_lt_of_le (finProdFinEquiv (i, j)).isLt h⟩ =
      M i j := by
  rw [encodeMatrix_decode_lt hM]
  have hlt : (finProdFinEquiv (i, j)).val < m * n := (finProdFinEquiv (i, j)).isLt
  simp only [hlt, ↓reduceDIte]
  have hEq : (⟨(finProdFinEquiv (i, j)).val, hlt⟩ : Fin (m * n)) = finProdFinEquiv (i, j) := rfl
  rw [hEq, finProdFinEquiv.symm_apply_apply]

/-- Round-trip faithfulness: `decodeMatrix` recovers any ternary matrix `M`. -/
theorem decodeMatrix_encodeMatrix {m n w : ℕ} (h : m * n ≤ w) {M : Matrix (Fin m) (Fin n) ℤ}
    (hM : Scheme.IsTernaryMat M) :
    decodeMatrix h (encodeMatrix (w := w) M) = M := by
  ext i j
  exact encodeMatrix_decode_at h hM i j

/-- Bitwise `add` validity on packed matrices holds iff `A + B` is ternary. -/
theorem add_encodeMatrix_valid_iff {m n w : ℕ} (h : m * n ≤ w)
    {A B : Matrix (Fin m) (Fin n) ℤ}
    (hA : Scheme.IsTernaryMat A) (hB : Scheme.IsTernaryMat B) :
    (add (encodeMatrix (w := w) A) (encodeMatrix (w := w) B)).2 = true ↔
      Scheme.IsTernaryMat (A + B) := by
  rw [add_valid_iff]
  constructor
  · intro hv i j
    have hk := hv ⟨(finProdFinEquiv (i, j)).val,
      Nat.lt_of_lt_of_le (finProdFinEquiv (i, j)).isLt h⟩
    rw [encodeMatrix_decode_at h hA i j, encodeMatrix_decode_at h hB i j] at hk
    exact hk
  · intro hAB k
    rw [encodeMatrix_decode_lt hA, encodeMatrix_decode_lt hB]
    split_ifs with hk
    · exact hAB _ _
    · simp

/-- When bitwise `add` signals `valid = true`, decoding its result gives `A + B`. -/
theorem decodeMatrix_add_encodeMatrix {m n w : ℕ} (h : m * n ≤ w)
    {A B : Matrix (Fin m) (Fin n) ℤ}
    (hA : Scheme.IsTernaryMat A) (hB : Scheme.IsTernaryMat B)
    (hv : (add (encodeMatrix (w := w) A) (encodeMatrix (w := w) B)).2 = true) :
    decodeMatrix h (add (encodeMatrix (w := w) A) (encodeMatrix (w := w) B)).1 = A + B := by
  ext i j
  simp only [decodeMatrix, Matrix.of_apply, Matrix.add_apply]
  rw [decode_add_of_valid hv, encodeMatrix_decode_at h hA i j, encodeMatrix_decode_at h hB i j]

/-- Bitwise `sub` validity on packed matrices holds iff `A - B` is ternary. -/
theorem sub_encodeMatrix_valid_iff {m n w : ℕ} (h : m * n ≤ w)
    {A B : Matrix (Fin m) (Fin n) ℤ}
    (hA : Scheme.IsTernaryMat A) (hB : Scheme.IsTernaryMat B) :
    (sub (encodeMatrix (w := w) A) (encodeMatrix (w := w) B)).2 = true ↔
      Scheme.IsTernaryMat (A - B) := by
  rw [sub_valid_iff]
  constructor
  · intro hv i j
    have hk := hv ⟨(finProdFinEquiv (i, j)).val,
      Nat.lt_of_lt_of_le (finProdFinEquiv (i, j)).isLt h⟩
    rw [encodeMatrix_decode_at h hA i j, encodeMatrix_decode_at h hB i j] at hk
    exact hk
  · intro hAB k
    rw [encodeMatrix_decode_lt hA, encodeMatrix_decode_lt hB]
    split_ifs with hk
    · exact hAB _ _
    · simp

/-- When bitwise `sub` signals `valid = true`, decoding its result gives `A - B`. -/
theorem decodeMatrix_sub_encodeMatrix {m n w : ℕ} (h : m * n ≤ w)
    {A B : Matrix (Fin m) (Fin n) ℤ}
    (hA : Scheme.IsTernaryMat A) (hB : Scheme.IsTernaryMat B)
    (hv : (sub (encodeMatrix (w := w) A) (encodeMatrix (w := w) B)).2 = true) :
    decodeMatrix h (sub (encodeMatrix (w := w) A) (encodeMatrix (w := w) B)).1 = A - B := by
  ext i j
  simp only [decodeMatrix, Matrix.of_apply, Matrix.sub_apply]
  rw [decode_sub_of_valid hv, encodeMatrix_decode_at h hA i j, encodeMatrix_decode_at h hB i j]

/-- Bitwise equality on packed ternary matrices decides matrix equality `A = B`. -/
theorem beq_encodeMatrix_iff {m n w : ℕ} (h : m * n ≤ w)
    {A B : Matrix (Fin m) (Fin n) ℤ}
    (hA : Scheme.IsTernaryMat A) (hB : Scheme.IsTernaryMat B) :
    beq (encodeMatrix (w := w) A) (encodeMatrix (w := w) B) = true ↔ A = B := by
  rw [beq_iff_decode_eq (encodeMatrix_isCanonical A) (encodeMatrix_isCanonical B)]
  constructor
  · intro hdec
    ext i j
    have hk := congrFun hdec ⟨(finProdFinEquiv (i, j)).val,
      Nat.lt_of_lt_of_le (finProdFinEquiv (i, j)).isLt h⟩
    rw [encodeMatrix_decode_at h hA i j, encodeMatrix_decode_at h hB i j] at hk
    exact hk
  · intro hAB
    rw [hAB]

/-- Bitwise inverse-equality on packed ternary matrices decides `A = -B`. -/
theorem isNeg_encodeMatrix_iff {m n w : ℕ} (h : m * n ≤ w)
    {A B : Matrix (Fin m) (Fin n) ℤ}
    (hA : Scheme.IsTernaryMat A) (hB : Scheme.IsTernaryMat B) :
    isNeg (encodeMatrix (w := w) A) (encodeMatrix (w := w) B) = true ↔ A = -B := by
  rw [isNeg_iff_decode_eq_neg (encodeMatrix_isCanonical A)]
  constructor
  · intro hdec
    ext i j
    have hk := congrFun hdec ⟨(finProdFinEquiv (i, j)).val,
      Nat.lt_of_lt_of_le (finProdFinEquiv (i, j)).isLt h⟩
    rw [Pi.neg_apply, encodeMatrix_decode_at h hA i j, encodeMatrix_decode_at h hB i j] at hk
    exact hk
  · intro hAB
    funext k
    rw [Pi.neg_apply, encodeMatrix_decode_lt hA, encodeMatrix_decode_lt hB]
    split_ifs with hk
    · simp [hAB]
    · simp

end MatrixBridge

end PackedTernary

end Papers.arxiv_2511_20317
