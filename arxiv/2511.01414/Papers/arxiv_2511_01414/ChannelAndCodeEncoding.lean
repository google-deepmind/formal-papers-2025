module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angelos Gkekas, Nikos A. Mitsiou, Ioannis
   Souldatos, George K. Karagiannidis, "On the Computability of Finding Capacity-Achieving
   Codes", arXiv:2511.01414 (v2), https://arxiv.org/abs/2511.01414v2. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_01414.BlockCodeEncoding
public import Papers.arxiv_2511_01414.RationalsAndComputables

/-!
# Computable Channels, Channel Encoding, and Flattened Block Error Recurrences

This module formalizes the computable discrete memoryless channel (DMC) framework of Section V.B
("Encoding of DMCs"), the codeword-length and decoding-error indicator primitives of Section V.F
("Calculating the Maximum Block Error Probability"), and the flattened Kronecker-indexed $n$-fold
channel transition probabilities and prefix-maximum block error recurrences of Gkekas, Mitsiou,
Souldatos, and Karagiannidis (`arXiv:2511.01414v2`) under standard Lean axioms:

- `IsComputableChannel`: computable transition probability predicate for discrete channels, with
  instantiation on `InformationTheory.binarySymmetricChannel`.
- `rowNumber`, `columnNumber`, `element`: primitive recursive matrix dimension and 1-based entry
  accessors on encoded channel matrices `cH` (Eq. (139)–(141)).
- `codeLength`, `errCondW`: primitive recursive codeword length and 1-based decoding-error
  indicator on encoded block codes `cC` (Eq. (173), (180)), verified against `codeC C`.
- `flatDmcExtend`, `maxCodeWordErrorPrefix`: flattened lexicographic $n$-fold DMC transition
  probabilities (satisfying `flatDmcExtend_one` and `flatDmcExtend_succ`) and prefix-maximum
  block error recurrence converging to `InformationTheory.maxBlockError`.

## Main declarations

- `IsComputableChannel`, `isComputableChannel_def`, `isComputableChannel_iff`,
  `isComputableChannel_binarySymmetricChannel`, `binarySymmetricChannelFin2`,
  `isComputableChannel_binarySymmetricChannelFin2`: computable discrete channels.
- `rowNumber`, `primrec_rowNumber`, `columnNumber`, `primrec_columnNumber`, `element`,
  `primrec_element`, `primrec₃_element`, `isPrimrecTuple_element`: channel matrix accessors.
- `codeLength`, `primrec_codeLength`, `codeLength_codeC`, `errCondW`, `isPrimrecRel_errCondW`,
  `primrecPred_errCondW`, `errCondW_codeC`, `errCondW_codeC_fin`: codeword length and error
  condition on encoded block codes.
- `lexWordEquiv_snoc`, `flatDmcExtend`, `flatDmcExtend_nonneg`, `flatDmcExtend_le_one`,
  `flatDmcExtend_one`, `flatDmcExtend_succ`, `codeWordError_eq_sum_range`,
  `maxCodeWordErrorPrefix`, `maxCodeWordErrorPrefix_eq_maxBlockError`: flattened $n$-fold DMC
  probabilities and block error recurrences.

## Source correspondence

- `main.tex` (Section V.B and Section V.F):
  - Eq. (135)–(141): `IsComputableChannel`, `rowNumber`, `columnNumber`, `element`.
  - Eq. (173), (180): `codeLength`, `codeLength_codeC`, `errCondW`, `errCondW_codeC`.
  - Eq. (174)–(186): `flatDmcExtend`, `flatDmcExtend_one`, `flatDmcExtend_succ`,
    `codeWordError_eq_sum_range`, `maxCodeWordErrorPrefix`,
    `maxCodeWordErrorPrefix_eq_maxBlockError`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2511_01414

/-! ### Computable DMCs and matrix accessors (Section V.B, Eq. (135)–(141)) -/

/-- A discrete channel `W : DiscreteChannel X Y` has computable transition probabilities
(`H ∈ ℋ`, Eq. (135)) if every transition probability `(W x y).toReal` is a computable real. -/
def IsComputableChannel {X Y : Type*} (W : InformationTheory.DiscreteChannel X Y) : Prop :=
  ∀ (x : X) (y : Y), IsComputableReal (W x y).toReal

/-- Definitional unfolding of `IsComputableChannel`. -/
theorem isComputableChannel_def {X Y : Type*} (W : InformationTheory.DiscreteChannel X Y) :
    IsComputableChannel W = ∀ (x : X) (y : Y), IsComputableReal (W x y).toReal := rfl

/-- Equivalence characterization of `IsComputableChannel`. -/
@[simp, grind =]
theorem isComputableChannel_iff {X Y : Type*} (W : InformationTheory.DiscreteChannel X Y) :
    IsComputableChannel W ↔ ∀ (x : X) (y : Y), IsComputableReal (W x y).toReal := Iff.rfl

/-- Every binary symmetric channel `InformationTheory.binarySymmetricChannel p hp0 hp1` with
computable crossover probability `p` is a computable discrete channel. -/
theorem isComputableChannel_binarySymmetricChannel {p : ℝ} (hp : IsComputableReal p)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsComputableChannel (InformationTheory.binarySymmetricChannel p hp0 hp1) := by
  intro x y
  rw [InformationTheory.toReal_binarySymmetricChannel_apply]
  split_ifs
  · exact isComputableReal_one.sub hp
  · exact hp

/-- Canonical equivalence `Fin 2 ≃ Bool` mapping `0 ↦ false` and `1 ↦ true`. -/
def finTwoEquivBool : Fin 2 ≃ Bool where
  toFun i := Fin.cases false (fun _ ↦ true) i
  invFun b := bif b then 1 else 0
  left_inv i := by fin_cases i <;> rfl
  right_inv b := by cases b <;> rfl

/-- Binary symmetric channel indexed over `Fin 2 × Fin 2` for crossover probability `p ∈ [0, 1]`. -/
noncomputable def binarySymmetricChannelFin2 (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    InformationTheory.DiscreteChannel (Fin 2) (Fin 2) :=
  fun i ↦ (InformationTheory.binarySymmetricChannel p hp0 hp1 (finTwoEquivBool i)).map
    finTwoEquivBool.symm

/-- `binarySymmetricChannelFin2 p hp0 hp1` is a computable discrete channel on `Fin 2 × Fin 2`
whenever `p` is a computable real. -/
theorem isComputableChannel_binarySymmetricChannelFin2 {p : ℝ} (hp : IsComputableReal p)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsComputableChannel (binarySymmetricChannelFin2 p hp0 hp1) := by
  intro i j
  have hmap : binarySymmetricChannelFin2 p hp0 hp1 i j =
      InformationTheory.binarySymmetricChannel p hp0 hp1 (finTwoEquivBool i)
        (finTwoEquivBool j) := by
    dsimp only [binarySymmetricChannelFin2]
    rw [PMF.map_apply, tsum_eq_single (finTwoEquivBool j)]
    · simp
    · intro b hb
      split_ifs with h
      · exfalso; exact hb (finTwoEquivBool.eq_symm_apply.1 h).symm
      · rfl
  rw [hmap]
  exact isComputableChannel_binarySymmetricChannel hp hp0 hp1 _ _

/-- Number of rows `RowNumber(c_H) = lh(c_H)` of an encoded channel matrix `c_H` (Eq. (139)). -/
noncomputable def rowNumber (cH : ℕ) : ℕ :=
  classicalPrimeEncoding.lh cH

/-- Definitional unfolding of `rowNumber`. -/
theorem rowNumber_def (cH : ℕ) : rowNumber cH = classicalPrimeEncoding.lh cH := rfl

/-- `rowNumber` is unary primitive recursive. -/
theorem primrec_rowNumber : Primrec rowNumber :=
  classicalPrimeEncoding.primrec_lh

/-- `rowNumber` as a unary primitive recursive tuple function. -/
theorem isPrimrecTuple_rowNumber :
    IsPrimrecTuple fun x : Fin 1 → ℕ ↦ Part.some (rowNumber (x 0)) :=
  isPrimrecTuple_iff_primrec.2
    ⟨_, primrec_rowNumber.comp (Primrec.fin_app.comp .id (.const 0)), fun _ ↦ rfl⟩

/-- Number of columns `ColumnNumber(c_H) = lh((c_H)_0)` of an encoded channel matrix `c_H`
(Eq. (140)). -/
noncomputable def columnNumber (cH : ℕ) : ℕ :=
  classicalPrimeEncoding.lh (classicalPrimeEncoding.proj cH 0)

/-- Definitional unfolding of `columnNumber`. -/
theorem columnNumber_def (cH : ℕ) :
    columnNumber cH = classicalPrimeEncoding.lh (classicalPrimeEncoding.proj cH 0) := rfl

/-- `columnNumber` is unary primitive recursive. -/
theorem primrec_columnNumber : Primrec columnNumber :=
  classicalPrimeEncoding.primrec_lh.comp
    (classicalPrimeEncoding.primrec_proj Primrec.id (Primrec.const 0))

/-- `columnNumber` as a unary primitive recursive tuple function. -/
theorem isPrimrecTuple_columnNumber :
    IsPrimrecTuple fun x : Fin 1 → ℕ ↦ Part.some (columnNumber (x 0)) :=
  isPrimrecTuple_iff_primrec.2
    ⟨_, primrec_columnNumber.comp (Primrec.fin_app.comp .id (.const 0)), fun _ ↦ rfl⟩

/-- 1-based matrix entry accessor `Element(c_H, i, j) = (c_H)_{i ∸ 1, j ∸ 1}` on encoded channel
matrices `c_H` (Eq. (141)). -/
noncomputable def element (cH i j : ℕ) : ℕ :=
  classicalPrimeEncoding.proj₂ cH (i - 1) (j - 1)

/-- Definitional unfolding of `element`. -/
theorem element_def (cH i j : ℕ) :
    element cH i j = classicalPrimeEncoding.proj₂ cH (i - 1) (j - 1) := rfl

/-- Composition of `element` with primitive recursive functions is primitive recursive. -/
theorem primrec_element {α : Type*} [Primcodable α] {cH i j : α → ℕ}
    (hcH : Primrec cH) (hi : Primrec i) (hj : Primrec j) :
    Primrec fun a ↦ element (cH a) (i a) (j a) :=
  classicalPrimeEncoding.primrec_proj₂ hcH
    (Primrec.nat_sub.comp hi (.const 1)) (Primrec.nat_sub.comp hj (.const 1))

/-- `element` is primitive recursive in `(cH, i, j)`. -/
theorem primrec₃_element : Primrec fun z : (ℕ × ℕ) × ℕ ↦ element z.1.1 z.1.2 z.2 :=
  primrec_element (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst) Primrec.snd

/-- `element` as a ternary primitive recursive tuple function. -/
theorem isPrimrecTuple_element :
    IsPrimrecTuple fun z : Fin 3 → ℕ ↦ Part.some (element (z 0) (z 1) (z 2)) :=
  isPrimrecTuple_iff_primrec.2 ⟨_, primrec_element
    (Primrec.fin_app.comp .id (.const 0)) (Primrec.fin_app.comp .id (.const 1))
    (Primrec.fin_app.comp .id (.const 2)), fun _ ↦ rfl⟩

/-! ### Codeword length and decoding-error indicator (Section V.F, Eq. (173), (180)) -/

/-- Block codeword length `CodeLength(c_C) = lh((c_C)_{0, 0})` extracted from an encoded block
code `c_C` (Eq. (173)). -/
noncomputable def codeLength (cC : ℕ) : ℕ :=
  classicalPrimeEncoding.lh (classicalPrimeEncoding.proj₂ cC 0 0)

/-- Definitional unfolding of `codeLength`. -/
theorem codeLength_def (cC : ℕ) :
    codeLength cC = classicalPrimeEncoding.lh (classicalPrimeEncoding.proj₂ cC 0 0) := rfl

/-- `codeLength` is unary primitive recursive. -/
theorem primrec_codeLength : Primrec codeLength :=
  classicalPrimeEncoding.primrec_lh.comp
    (classicalPrimeEncoding.primrec_proj₂ Primrec.id (.const 0) (.const 0))

/-- `codeLength` as a unary primitive recursive tuple function. -/
theorem isPrimrecTuple_codeLength :
    IsPrimrecTuple fun x : Fin 1 → ℕ ↦ Part.some (codeLength (x 0)) :=
  isPrimrecTuple_iff_primrec.2
    ⟨_, primrec_codeLength.comp (Primrec.fin_app.comp .id (.const 0)), fun _ ↦ rfl⟩

/-- On any block code encoding `codeC C` with `m > 0` messages, `codeLength (codeC C)` recovers
the blocklength `n`. -/
theorem codeLength_codeC {M N n m : ℕ} (hm : 0 < m)
    (C : InformationTheory.ChannelBlockCode (Fin M) (Fin N) n m) :
    codeLength (codeC C) = n := by
  rw [codeLength_def, classicalPrimeEncoding.proj₂_def]
  have hp0 : classicalPrimeEncoding.proj (codeC C) 0 = codeE C :=
    classicalPrimeEncoding.proj_encodeTuple
      (Fin.cons (codeE C) (Fin.cons (codeD C) Fin.elim0)) 0
  have hp00 : classicalPrimeEncoding.proj (codeE C) 0 =
      classicalPrimeEncoding.encodeTuple (fun j : Fin n ↦ (C.encoder ⟨0, hm⟩ j).1 + 1) := by
    simpa [codeE_def] using classicalPrimeEncoding.proj_encodeTuple
      (fun r : Fin m ↦
        classicalPrimeEncoding.encodeTuple (fun j : Fin n ↦ (C.encoder r j).1 + 1)) ⟨0, hm⟩
  rw [hp0, hp00, classicalPrimeEncoding.lh_encodeTuple]

/-- Decoding-error indicator relation `W(c_C, i, d) ⇔ (c_C)_{1, i ∸ 1} ≠ d` testing whether the
`i`-th received output word (1-based) is decoded to a message other than `d` (1-based)
(Eq. (180)). -/
def errCondW (cC i d : ℕ) : Prop :=
  classicalPrimeEncoding.proj₂ cC 1 (i - 1) ≠ d

/-- Definitional unfolding of `errCondW`. -/
theorem errCondW_def (cC i d : ℕ) :
    errCondW cC i d = (classicalPrimeEncoding.proj₂ cC 1 (i - 1) ≠ d) := rfl

/-- Characterization of `errCondW`. -/
@[simp, grind =]
theorem errCondW_iff (cC i d : ℕ) :
    errCondW cC i d ↔ classicalPrimeEncoding.proj₂ cC 1 (i - 1) ≠ d := Iff.rfl

/-- `errCondW` is a ternary primitive recursive relation. -/
theorem isPrimrecRel_errCondW :
    IsPrimrecRel fun z : Fin 3 → ℕ ↦ errCondW (z 0) (z 1) (z 2) := by
  have hp : PrimrecPred fun z : Fin 3 → ℕ ↦ errCondW (z 0) (z 1) (z 2) := by
    have hlhs : Primrec fun z : Fin 3 → ℕ ↦
        classicalPrimeEncoding.proj₂ (z 0) 1 (z 1 - 1) :=
      classicalPrimeEncoding.primrec_proj₂ (Primrec.fin_app.comp .id (.const 0)) (.const 1)
        (Primrec.nat_sub.comp (Primrec.fin_app.comp .id (.const 1)) (.const 1))
    exact (Primrec.eq.comp hlhs (Primrec.fin_app.comp .id (.const 2))).not
  exact isPrimrecRel_iff_primrecPred.2 hp

/-- `errCondW` as a Mathlib `PrimrecPred` on 3-tuples. -/
theorem primrecPred_errCondW :
    PrimrecPred fun z : Fin 3 → ℕ ↦ errCondW (z 0) (z 1) (z 2) :=
  isPrimrecRel_iff_primrecPred.1 isPrimrecRel_errCondW

/-- For fixed `cC`, `errCondW cC` is a Mathlib `PrimrecRel`. -/
theorem primrecRel_errCondW_fixed (cC : ℕ) : PrimrecRel (errCondW cC) := by
  have hlhs : Primrec fun q : ℕ × ℕ ↦ classicalPrimeEncoding.proj₂ cC 1 (q.1 - 1) :=
    classicalPrimeEncoding.primrec_proj₂ (.const cC) (.const 1)
      (Primrec.nat_sub.comp Primrec.fst (.const 1))
  exact (Primrec.eq.comp hlhs Primrec.snd).not

/-- On any block code encoding `codeC C` with `1 ≤ i ≤ N ^ n` and `1 ≤ d ≤ m`,
`errCondW (codeC C) i d` holds iff the `i`-th output word in lexicographic order does not decode
to `d`. -/
theorem errCondW_codeC {M N n m i d : ℕ} (hi0 : 0 < i) (hiN : i ≤ N ^ n) (hd0 : 0 < d)
    (hdm : d ≤ m) (C : InformationTheory.ChannelBlockCode (Fin M) (Fin N) n m) :
    errCondW (codeC C) i d ↔
      C.decoder ((lexWordEquiv N n).symm ⟨i - 1, by omega⟩) ≠ ⟨d - 1, by omega⟩ := by
  rw [errCondW_def, classicalPrimeEncoding.proj₂_def]
  have hp1 : classicalPrimeEncoding.proj (codeC C) 1 = codeD C :=
    classicalPrimeEncoding.proj_encodeTuple
      (Fin.cons (codeE C) (Fin.cons (codeD C) Fin.elim0)) 1
  have hlt : i - 1 < N ^ n := by omega
  let fi : Fin (N ^ n) := ⟨i - 1, hlt⟩
  have hp1i : classicalPrimeEncoding.proj (codeD C) (i - 1) =
      (C.decoder ((lexWordEquiv N n).symm fi)).1 + 1 := by
    simpa [codeD_def, fi] using classicalPrimeEncoding.proj_encodeTuple
      (fun k : Fin (N ^ n) ↦ (C.decoder ((lexWordEquiv N n).symm k)).1 + 1) fi
  rw [hp1, hp1i]
  change (C.decoder ((lexWordEquiv N n).symm fi)).1 + 1 ≠ d ↔
    C.decoder ((lexWordEquiv N n).symm fi) ≠ ⟨d - 1, by omega⟩
  constructor
  · intro hne heq
    apply hne
    have hval := congrArg Fin.val heq
    dsimp only at hval
    omega
  · intro hne heq
    apply hne
    exact Fin.ext (by dsimp only; omega)

/-- 0-indexed `Fin` specialization of `errCondW_codeC` for `i : Fin (N ^ n)` and `d : Fin m`. -/
theorem errCondW_codeC_fin {M N n m : ℕ} (i : Fin (N ^ n)) (d : Fin m)
    (C : InformationTheory.ChannelBlockCode (Fin M) (Fin N) n m) :
    errCondW (codeC C) (i.1 + 1) (d.1 + 1) ↔
      C.decoder ((lexWordEquiv N n).symm i) ≠ d := by
  simpa using errCondW_codeC (Nat.succ_pos i.1) (Nat.succ_le_of_lt i.2)
    (Nat.succ_pos d.1) (Nat.succ_le_of_lt d.2) C

/-! ### Flattened $n$-fold DMC and Kronecker/block-error identities -/

/-- Mixed-radix bound `a * M + b < M ^ (n + 1)` whenever `a < M ^ n` and `b < M`. -/
theorem mul_add_lt_pow_succ {a b M n : ℕ} (ha : a < M ^ n) (hb : b < M) :
    a * M + b < M ^ (n + 1) := by
  calc a * M + b < a * M + M := Nat.add_lt_add_left hb (a * M)
    _ = (a + 1) * M := by ring
    _ ≤ M ^ n * M := Nat.mul_le_mul_right M ha
    _ = M ^ (n + 1) := (pow_succ M n).symm

/-- Appending a symbol `a : Fin M` at the least-significant end (`Fin.snoc`) shifts the
big-endian lexicographic index `lexWordEquiv M n w` to `i * M + a`. -/
theorem lexWordEquiv_snoc (M n : ℕ) (w : Fin n → Fin M) (a : Fin M) :
    (lexWordEquiv M (n + 1) (Fin.snoc w a)).1 = (lexWordEquiv M n w).1 * M + a.1 := by
  rw [lexWordEquiv_apply_val, Fin.sum_univ_castSucc, lexWordEquiv_apply_val, Finset.sum_mul]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last,
    Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hexp : n - r.1 = (n - 1 - r.1) + 1 := by omega
  rw [hexp, pow_succ]
  ring

/-- Inverse of `lexWordEquiv_snoc`: `(lexWordEquiv M (n + 1)).symm` maps `i₁ * M + i₂` to
`Fin.snoc ((lexWordEquiv M n).symm i₁) i₂`. -/
theorem lexWordEquiv_symm_snoc (M n : ℕ) (i₁ : Fin (M ^ n)) (i₂ : Fin M) :
    (lexWordEquiv M (n + 1)).symm ⟨i₁.1 * M + i₂.1, mul_add_lt_pow_succ i₁.2 i₂.2⟩ =
      Fin.snoc ((lexWordEquiv M n).symm i₁) i₂ := by
  apply (lexWordEquiv M (n + 1)).symm_apply_eq.2
  apply Fin.ext
  rw [lexWordEquiv_snoc, Equiv.apply_symm_apply]

/-- Product-of-entries formula for the real-valued $n$-fold memoryless transition probability
`(InformationTheory.dmcExtend n W x y).toReal`. -/
theorem toReal_dmcExtend_apply {X Y : Type*} (n : ℕ) (W : InformationTheory.DiscreteChannel X Y)
    (x : Fin n → X) (y : Fin n → Y) :
    (InformationTheory.dmcExtend n W x y).toReal = ∏ k : Fin n, (W (x k) (y k)).toReal := by
  rw [InformationTheory.dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod]

/-- Flattened $n$-fold DMC transition probability matrix $W^{\otimes n}$ indexed by lexicographic
word ranks `idxX : Fin (M ^ n)` and `idxY : Fin (N ^ n)`. -/
noncomputable def flatDmcExtend {M N : ℕ} (n : ℕ)
    (W : InformationTheory.DiscreteChannel (Fin M) (Fin N))
    (idxX : Fin (M ^ n)) (idxY : Fin (N ^ n)) : ℝ :=
  (InformationTheory.dmcExtend n W
    ((lexWordEquiv M n).symm idxX) ((lexWordEquiv N n).symm idxY)).toReal

/-- Definitional unfolding of `flatDmcExtend`. -/
theorem flatDmcExtend_def {M N : ℕ} (n : ℕ)
    (W : InformationTheory.DiscreteChannel (Fin M) (Fin N))
    (idxX : Fin (M ^ n)) (idxY : Fin (N ^ n)) :
    flatDmcExtend n W idxX idxY =
      (InformationTheory.dmcExtend n W
        ((lexWordEquiv M n).symm idxX) ((lexWordEquiv N n).symm idxY)).toReal := rfl

/-- Every entry of `flatDmcExtend n W` is nonnegative. -/
theorem flatDmcExtend_nonneg {M N : ℕ} (n : ℕ)
    (W : InformationTheory.DiscreteChannel (Fin M) (Fin N))
    (idxX : Fin (M ^ n)) (idxY : Fin (N ^ n)) :
    0 ≤ flatDmcExtend n W idxX idxY :=
  ENNReal.toReal_nonneg

/-- Every entry of `flatDmcExtend n W` is at most `1`. -/
theorem flatDmcExtend_le_one {M N : ℕ} (n : ℕ)
    (W : InformationTheory.DiscreteChannel (Fin M) (Fin N))
    (idxX : Fin (M ^ n)) (idxY : Fin (N ^ n)) :
    flatDmcExtend n W idxX idxY ≤ 1 := by
  rw [flatDmcExtend_def, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)

/-- Base identity `flatDmcExtend 1 W i j = (W i j).toReal` (`W^{\otimes 1} = W`). -/
theorem flatDmcExtend_one {M N : ℕ} (W : InformationTheory.DiscreteChannel (Fin M) (Fin N))
    (i : Fin M) (j : Fin N) :
    flatDmcExtend 1 W ⟨i.1, by simp [i.2]⟩ ⟨j.1, by simp [j.2]⟩ = (W i j).toReal := by
  have hsymm : ∀ {K : ℕ} (a : Fin K),
      (lexWordEquiv K 1).symm ⟨a.1, by simp [a.2]⟩ = fun _ : Fin 1 ↦ a := by
    intro K a
    apply (lexWordEquiv K 1).symm_apply_eq.2
    apply Fin.ext
    rw [lexWordEquiv_apply_val]
    simp
  rw [flatDmcExtend_def, hsymm i, hsymm j, toReal_dmcExtend_apply, Fin.prod_univ_one]

/-- Kronecker-product recurrence `W^{\otimes (n + 1)} = W^{\otimes n} \otimes W` on flattened
lexicographic indices. -/
theorem flatDmcExtend_succ {M N : ℕ} (n : ℕ)
    (W : InformationTheory.DiscreteChannel (Fin M) (Fin N))
    (i₁ : Fin (M ^ n)) (i₂ : Fin M) (j₁ : Fin (N ^ n)) (j₂ : Fin N) :
    flatDmcExtend (n + 1) W
      ⟨i₁.1 * M + i₂.1, mul_add_lt_pow_succ i₁.2 i₂.2⟩
      ⟨j₁.1 * N + j₂.1, mul_add_lt_pow_succ j₁.2 j₂.2⟩ =
      flatDmcExtend n W i₁ j₁ * (W i₂ j₂).toReal := by
  rw [flatDmcExtend_def, flatDmcExtend_def, lexWordEquiv_symm_snoc, lexWordEquiv_symm_snoc,
    toReal_dmcExtend_apply, toReal_dmcExtend_apply, Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

/-- Rewriting `InformationTheory.codeWordError W C d` as a `Finset.range (N ^ n)` sum over
flattened transition probabilities `flatDmcExtend` (Eq. (184)–(185)). -/
theorem codeWordError_eq_sum_range {M N n m : ℕ}
    (W : InformationTheory.DiscreteChannel (Fin M) (Fin N))
    (C : InformationTheory.ChannelBlockCode (Fin M) (Fin N) n m) (d : Fin m) :
    InformationTheory.codeWordError W C d =
      ∑ i ∈ Finset.range (N ^ n),
        if h : i < N ^ n then
          (if C.decoder ((lexWordEquiv N n).symm ⟨i, h⟩) ≠ d then
            flatDmcExtend n W (lexWordEquiv M n (C.encoder d)) ⟨i, h⟩
          else 0)
        else 0 := by
  rw [InformationTheory.codeWordError_def, ← (lexWordEquiv N n).symm.sum_comp,
    Finset.sum_fin_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : i < N ^ n <;> simp [h, flatDmcExtend_def]

/-- Prefix-maximum recurrence computing `max_{0 ≤ d < k} codeWordError W C d` (with `0` for
`k = 0`), corresponding to $\Lambda_3(k, c_\mathcal{C}, c_H)$ (Eq. (186)). -/
noncomputable def maxCodeWordErrorPrefix {M N n m : ℕ}
    (W : InformationTheory.DiscreteChannel (Fin M) (Fin N))
    (C : InformationTheory.ChannelBlockCode (Fin M) (Fin N) n m) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    if h : k < m then
      max (maxCodeWordErrorPrefix W C k) (InformationTheory.codeWordError W C ⟨k, h⟩)
    else
      maxCodeWordErrorPrefix W C k

/-- Base equation `maxCodeWordErrorPrefix W C 0 = 0`. -/
@[simp]
theorem maxCodeWordErrorPrefix_zero {M N n m : ℕ}
    (W : InformationTheory.DiscreteChannel (Fin M) (Fin N))
    (C : InformationTheory.ChannelBlockCode (Fin M) (Fin N) n m) :
    maxCodeWordErrorPrefix W C 0 = 0 := rfl

/-- Step equation for `maxCodeWordErrorPrefix W C (k + 1)`. -/
@[simp]
theorem maxCodeWordErrorPrefix_succ {M N n m : ℕ}
    (W : InformationTheory.DiscreteChannel (Fin M) (Fin N))
    (C : InformationTheory.ChannelBlockCode (Fin M) (Fin N) n m) (k : ℕ) :
    maxCodeWordErrorPrefix W C (k + 1) =
      if h : k < m then
        max (maxCodeWordErrorPrefix W C k) (InformationTheory.codeWordError W C ⟨k, h⟩)
      else
        maxCodeWordErrorPrefix W C k := rfl

private lemma maxCodeWordErrorPrefix_spec {M N n m : ℕ}
    (W : InformationTheory.DiscreteChannel (Fin M) (Fin N))
    (C : InformationTheory.ChannelBlockCode (Fin M) (Fin N) n m) :
    ∀ k : ℕ, 1 ≤ k → k ≤ m →
      (∀ d : Fin m, d.1 < k →
        InformationTheory.codeWordError W C d ≤ maxCodeWordErrorPrefix W C k) ∧
      (∃ d : Fin m, d.1 < k ∧
        maxCodeWordErrorPrefix W C k = InformationTheory.codeWordError W C d)
  | 0, hk1, _ => by omega
  | k + 1, _, hkm => by
    have hk : k < m := by omega
    rw [maxCodeWordErrorPrefix_succ]
    split_ifs
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [maxCodeWordErrorPrefix_zero,
        max_eq_right (InformationTheory.codeWordError_nonneg W C ⟨0, hk⟩)]
      refine ⟨fun d hd ↦ ?_, ⟨⟨0, hk⟩, Nat.zero_lt_one, rfl⟩⟩
      have hd0 : d = ⟨0, hk⟩ := Fin.ext (by dsimp only; omega)
      rw [hd0]
    · obtain ⟨hub, d₀, hd₀_lt, hd₀_eq⟩ := maxCodeWordErrorPrefix_spec W C k hk_pos (by omega)
      refine ⟨fun d hd ↦ ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hd with hlt | heq
        · exact (hub d hlt).trans (le_max_left _ _)
        · have hd_eq : d = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
          rw [hd_eq]
          exact le_max_right _ _
      · rcases le_total (maxCodeWordErrorPrefix W C k)
          (InformationTheory.codeWordError W C ⟨k, hk⟩) with hle | hge
        · exact ⟨⟨k, hk⟩, Nat.lt_succ_self _, max_eq_right hle⟩
        · exact ⟨d₀, Nat.lt_succ_of_lt hd₀_lt, (max_eq_left hge).trans hd₀_eq⟩

/-- When `m > 0`, evaluating `maxCodeWordErrorPrefix W C m` recovers the maximum block error
probability `InformationTheory.maxBlockError W C` (Eq. (187)). -/
theorem maxCodeWordErrorPrefix_eq_maxBlockError {M N n m : ℕ} (hm : 0 < m)
    (W : InformationTheory.DiscreteChannel (Fin M) (Fin N))
    (C : InformationTheory.ChannelBlockCode (Fin M) (Fin N) n m) :
    maxCodeWordErrorPrefix W C m = InformationTheory.maxBlockError W C := by
  obtain ⟨hub, d₀, _, hd₀_eq⟩ := maxCodeWordErrorPrefix_spec W C m hm le_rfl
  refine le_antisymm ?_ ?_
  · rw [hd₀_eq]
    exact InformationTheory.codeWordError_le_maxBlockError W C d₀
  · exact (InformationTheory.maxBlockError_le_iff W C hm).2 fun d ↦ hub d d.2

end Papers.arxiv_2511_01414
