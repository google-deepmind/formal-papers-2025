module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harsh Gupta, Mainak Bhattacharyya, Ritik
   Jain, Ankur Raina, "Bare-ancilla fault-tolerant syndrome extraction: General extensions of
   distance-three codes and structural criteria for graph codes", arXiv:2501.12072 (v4),
   https://arxiv.org/abs/2501.12072v4. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_12072.Defs

/-!
# Computational `Nat`-Bitmask Bridge for `Fin n` Stabilizer Codes

Exposed `Nat`-bitmask evaluators and exact soundness/completeness proofs connecting them to
the algebraic `ZMod 2` definitions in `Papers.arxiv_2501_12072.Defs` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2501_12072

open QuantumCode _root_.Matrix

/-! ### 1. Exposed `Nat`-Bitmask Evaluators -/

/-- Encode `f : ℕ → Bool` on indices `0, ..., k - 1` into a `Nat` bitmask. -/
@[expose, nolint defsWithUnderscore]
def bmOfBoolAux (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => (if f k then 1 <<< k else 0) ||| bmOfBoolAux f k

/-- Encode `f : Fin n → ZMod 2` into a `Nat` bitmask. -/
@[expose, nolint defsWithUnderscore]
def bmOfVec {n : ℕ} (f : Fin n → ZMod 2) : ℕ :=
  bmOfBoolAux (fun i ↦ if h : i < n then decide (f ⟨i, h⟩ = 1) else false) n

/-- Parity of `a &&& b` over bit positions `0, ..., k - 1`. -/
@[expose, nolint defsWithUnderscore]
def bmDotAux (a b : ℕ) : ℕ → Bool
  | 0 => false
  | k + 1 => xor (bmDotAux a b k) (a.testBit k && b.testBit k)

/-- Syndrome bitmask over rows `0, ..., k - 1`. -/
@[expose, nolint defsWithUnderscore]
def bmSynAux (n : ℕ) (hx hz : ℕ → ℕ) (x z : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    (if xor (bmDotAux (hz k) x n) (bmDotAux (hx k) z n) then 1 <<< k else 0) |||
      bmSynAux n hx hz x z k

/-- Linear combination bitmask of `(hx, hz)` rows selected by `c` over indices `0, ..., k - 1`. -/
@[expose, nolint defsWithUnderscore]
def bmRowComboAux (hx hz : ℕ → ℕ) (c : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | k + 1 =>
    let acc := bmRowComboAux hx hz c k
    if c.testBit k then (acc.1 ^^^ hx k, acc.2 ^^^ hz k) else acc

/-- Check whether `(x, z)` lies in the `ZMod 2` rowspace of `(hx, hz)` via `c < 2 ^ r`. -/
@[expose, nolint defsWithUnderscore]
def bmInRowSpace (r : ℕ) (hx hz : ℕ → ℕ) (x z : ℕ) : Bool :=
  if x == 0 && z == 0 then true else
    (List.range (2 ^ r)).any fun c ↦
      let v := bmRowComboAux hx hz c r
      v.1 == x && v.2 == z

/-- Count distinct nonzero single-qubit syndromes (`κ`) via `Nat` bitmasks. -/
@[expose, nolint defsWithUnderscore]
def bmKappa (n r : ℕ) (hx hz : ℕ → ℕ) : ℕ :=
  let allSyns := (List.range n).flatMap fun q ↦
    [bmSynAux n hx hz (1 <<< q) 0 r, bmSynAux n hx hz 0 (1 <<< q) r,
      bmSynAux n hx hz (1 <<< q) (1 <<< q) r]
  (allSyns.filter (· != 0)).eraseDups.length

/-- Decide `d ≥ 3` (all weight 1 or 2 errors with zero syndrome lie in rowspace). -/
@[expose, nolint defsWithUnderscore]
def bmCheckMinDist3 (n r : ℕ) (hx hz : ℕ → ℕ) : Bool :=
  let ok1 := (List.range n).all fun q ↦
    let x := 1 <<< q
    let c1 := bmSynAux n hx hz x 0 r != 0 || bmInRowSpace r hx hz x 0
    let c2 := bmSynAux n hx hz 0 x r != 0 || bmInRowSpace r hx hz 0 x
    let c3 := bmSynAux n hx hz x x r != 0 || bmInRowSpace r hx hz x x
    c1 && c2 && c3
  let ok2 := (List.range n).all fun i ↦
    (List.range i).all fun j ↦
      [(1 <<< i, 1 <<< j), (1 <<< i ||| 1 <<< j, 0), (1 <<< i, 1 <<< i ||| 1 <<< j),
       (1 <<< j, 1 <<< i), (0, 1 <<< i ||| 1 <<< j), (1 <<< j, 1 <<< i ||| 1 <<< j),
       (1 <<< i ||| 1 <<< j, 1 <<< i), (1 <<< i ||| 1 <<< j, 1 <<< j),
       (1 <<< i ||| 1 <<< j, 1 <<< i ||| 1 <<< j)].all fun e ↦
         bmSynAux n hx hz e.1 e.2 r != 0 || bmInRowSpace r hx hz e.1 e.2
  ok1 && ok2

/-- Single-qubit error list as `(xMask, zMask)`. -/
@[expose, nolint defsWithUnderscore]
def bmSingleErrors (n : ℕ) : List (ℕ × ℕ) :=
  (0, 0) :: (List.range n).flatMap fun q ↦ [(1 <<< q, 0), (0, 1 <<< q), (1 <<< q, 1 <<< q)]

/-- Encode a `PauliSeq (Fin n)` into a `(xMask, zMask)` pair. -/
@[expose, nolint defsWithUnderscore]
def bmSeqPair {n : ℕ} : PauliSeq (Fin n) → ℕ × ℕ
  | [] => (0, 0)
  | (q, p) :: t =>
    let r := bmSeqPair t
    let bx := match p with | .X => 1 <<< q.1 | .Z => 0 | .Y => 1 <<< q.1
    let bz := match p with | .X => 0 | .Z => 1 <<< q.1 | .Y => 1 <<< q.1
    (r.1 ^^^ bx, r.2 ^^^ bz)

/-- Extract 1q ancilla hook error bitmasks for a single generator `seq`. -/
@[expose, nolint defsWithUnderscore]
def bmSeqOneQubitHooks {n : ℕ} (seq : PauliSeq (Fin n)) : List (ℕ × ℕ) :=
  (List.range seq.length).map fun k ↦ bmSeqPair (seq.drop k)

/-- Extract all 1q ancilla hook error bitmasks of `seqs`. -/
@[expose, nolint defsWithUnderscore]
def bmOneQubitHooks {n r : ℕ} (seqs : Fin r → PauliSeq (Fin n)) : List (ℕ × ℕ) :=
  (List.finRange r).flatMap fun i ↦ bmSeqOneQubitHooks (seqs i)

/-- Extract 2q gate hook error bitmasks for a single generator `seq`. -/
@[expose, nolint defsWithUnderscore]
def bmSeqTwoQubitHooks {n : ℕ} (seq : PauliSeq (Fin n)) : List (ℕ × ℕ) :=
  (List.range seq.length).flatMap fun k ↦
    match seq[k]? with
    | none => []
    | some (q, _) =>
      let suf := bmSeqPair (seq.drop (k + 1))
      [suf, (suf.1 ^^^ (1 <<< q.1), suf.2), (suf.1, suf.2 ^^^ (1 <<< q.1)),
        (suf.1 ^^^ (1 <<< q.1), suf.2 ^^^ (1 <<< q.1))]

/-- Extract all 2q gate hook error bitmasks of `seqs`. -/
@[expose, nolint defsWithUnderscore]
def bmTwoQubitHooks {n r : ℕ} (seqs : Fin r → PauliSeq (Fin n)) : List (ℕ × ℕ) :=
  (List.finRange r).flatMap fun i ↦ bmSeqTwoQubitHooks (seqs i)

/-- Check lookup-table fault-tolerance over `bmSingleErrors n ++ errs`. -/
@[expose, nolint defsWithUnderscore]
def bmCheckLookupFT (n r : ℕ) (hx hz : ℕ → ℕ) (errs : List (ℕ × ℕ)) : Bool :=
  let pool := bmSingleErrors n ++ errs
  let tagged := pool.map fun e ↦ (e, bmSynAux n hx hz e.1 e.2 r)
  tagged.all fun ⟨e₁, s₁⟩ ↦
    (s₁ != 0 || bmInRowSpace r hx hz e₁.1 e₁.2) &&
    tagged.all fun ⟨e₂, s₂⟩ ↦ s₁ != s₂ || bmInRowSpace r hx hz (e₁.1 ^^^ e₂.1) (e₁.2 ^^^ e₂.2)

/-- Check whether `(x, z)` represents a Pauli operator of weight `≤ 1` on `Fin n`. -/
@[expose, nolint defsWithUnderscore]
def bmIsWeightLeOne (n x z : ℕ) : Bool :=
  (x == 0 && z == 0) ||
    (List.range n).any fun q ↦
      let m := 1 <<< q
      (x == m && z == 0) || (x == 0 && z == m) || (x == m && z == m)

/-- Check whether `(x, z)` is uncorrectable (weight `> 1` modulo `checkRowSpace`). -/
@[expose, nolint defsWithUnderscore]
def bmIsUncorrectable (n r : ℕ) (hx hz : ℕ → ℕ) (x z : ℕ) : Bool :=
  !bmIsWeightLeOne n x z &&
    (List.range (2 ^ r)).all fun c ↦
      let v := bmRowComboAux hx hz c r
      !bmIsWeightLeOne n (x ^^^ v.1) (z ^^^ v.2)

/-- Check that no two distinct generators have uncorrectable hook errors with the same syndrome
whose product lies outside `checkRowSpace`. -/
@[expose, nolint defsWithUnderscore]
def bmNoInterGenCollisions (n r : ℕ) (hx hz : ℕ → ℕ)
    (groups : Fin r → List (ℕ × ℕ)) : Bool :=
  (List.finRange r).all fun m ↦
    let u1 := (groups m).filter fun e ↦ bmIsUncorrectable n r hx hz e.1 e.2
    (List.finRange r).all fun t ↦
      (m == t) ||
      let u2 := (groups t).filter fun e ↦ bmIsUncorrectable n r hx hz e.1 e.2
      u1.all fun e₁ ↦ u2.all fun e₂ ↦
        bmSynAux n hx hz e₁.1 e₁.2 r != bmSynAux n hx hz e₂.1 e₂.2 r ||
          bmInRowSpace r hx hz (e₁.1 ^^^ e₂.1) (e₁.2 ^^^ e₂.2)

/-- Decode an MSB-first binary table syndrome integer `msb` into a `Fin r → ZMod 2` vector. -/
@[nolint defsWithUnderscore]
def synVecOfBits (r msb : ℕ) (i : Fin r) : ZMod 2 :=
  if msb.testBit (r - 1 - i.1) then 1 else 0

theorem synVecOfBits_apply (r msb : ℕ) (i : Fin r) :
    synVecOfBits r msb i = if msb.testBit (r - 1 - i.1) then 1 else 0 := by rfl

/-- Verify a list of `(PauliSeq, msbSyndrome)` pairs against `(hx, hz)`. -/
@[expose, nolint defsWithUnderscore]
def bmCheckSyndromeTable (n r : ℕ) (hx hz : ℕ → ℕ)
    (rows : List (PauliSeq (Fin n) × ℕ)) : Bool :=
  rows.all fun row ↦
    let p := bmSeqPair row.1
    bmSynAux n hx hz p.1 p.2 r == bmOfBoolAux (fun i ↦ row.2.testBit (r - 1 - i)) r

/-! ### 2. Bitwise Equivalence Lemmas -/

private lemma zmod2_eq_cases (x : ZMod 2) : x = 0 ∨ x = 1 :=
  match x with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl

private lemma bmOfBoolAux_testBit (f : ℕ → Bool) (k j : ℕ) :
    (bmOfBoolAux f k).testBit j = (decide (j < k) && f j) := by
  induction k with
  | zero => simp [bmOfBoolAux]
  | succ k ih =>
    rw [bmOfBoolAux, Nat.testBit_or, ih]
    by_cases hjk : j = k
    · subst hjk
      cases fj : f j <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow_self]
    · have hlow : (if f k then 1 <<< k else 0).testBit j = false := by
        cases f k <;> simp [Nat.shiftLeft_eq, Ne.symm hjk]
      have hlt : decide (j < k + 1) = decide (j < k) := by
        by_cases hj : j < k
        · simp [hj, show j < k + 1 by omega]
        · simp [hj, show ¬ (j < k + 1) by omega]
      rw [hlow, Bool.false_or, hlt]

theorem bmOfVec_testBit {n : ℕ} (f : Fin n → ZMod 2) (i : Fin n) :
    (bmOfVec f).testBit i.1 = decide (f i = 1) := by
  simp [bmOfVec, bmOfBoolAux_testBit, i.2]

private lemma zmod2_sum_eq_one_iff_bmDot {n : ℕ} (a b : ℕ) :
    ∀ k ≤ n, (∑ i : Fin k, (if a.testBit i.1 then (1 : ZMod 2) else 0) *
      (if b.testBit i.1 then 1 else 0) = 1) ↔ bmDotAux a b k = true := by
  intro k hk
  induction k with
  | zero => simp [bmDotAux]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, bmDotAux]
    simp only [Fin.val_castSucc, Fin.val_last]
    have ihk := ih (Nat.le_of_lt hk)
    rcases zmod2_eq_cases (∑ i : Fin k, (if a.testBit i.1 then (1 : ZMod 2) else 0) *
        (if b.testBit i.1 then 1 else 0)) with hs | hs
    · have hbm : bmDotAux a b k = false := by
        cases hb : bmDotAux a b k
        · rfl
        · exfalso; have h1 := ihk.mpr hb; rw [hs] at h1; exact (by decide : (0 : ZMod 2) ≠ 1) h1
      rw [hs, zero_add, hbm]
      by_cases ha : a.testBit k = true <;> by_cases hb : b.testBit k = true <;> simp [ha, hb]
    · have hbm : bmDotAux a b k = true := ihk.mp hs
      rw [hs, hbm]
      by_cases ha : a.testBit k = true <;> by_cases hb : b.testBit k = true <;> simp [ha, hb]

private lemma bmSynAux_testBit_ge {n : ℕ} (hx hz : ℕ → ℕ) (x z i : ℕ) :
    ∀ k ≤ i, (bmSynAux n hx hz x z k).testBit i = false := by
  intro k hk
  induction k with
  | zero => simp [bmSynAux]
  | succ k ih =>
    rw [bmSynAux, Nat.testBit_or]
    have hne : k ≠ i := by omega
    have hlow : (if xor (bmDotAux (hz k) x n) (bmDotAux (hx k) z n)
        then 1 <<< k else 0).testBit i = false := by
      split_ifs <;> simp [Nat.shiftLeft_eq, hne]
    rw [hlow, Bool.false_or]
    exact ih (by omega)

theorem bmSynAux_testBit {n r : ℕ} (HX HZ : Matrix (Fin r) (Fin n) (ZMod 2))
    (a b : Fin n → ZMod 2) (i : Fin r) :
    (bmSynAux n (fun k ↦ if h : k < r then bmOfVec (HX.row ⟨k, h⟩) else 0)
      (fun k ↦ if h : k < r then bmOfVec (HZ.row ⟨k, h⟩) else 0)
      (bmOfVec a) (bmOfVec b) r).testBit i.1 =
      decide (checkPairSyndrome HX HZ a b i = 1) := by
  set hx := fun k ↦ if h : k < r then bmOfVec (HX.row ⟨k, h⟩) else 0
  set hz := fun k ↦ if h : k < r then bmOfVec (HZ.row ⟨k, h⟩) else 0
  have hgen : ∀ k ≤ r, i.1 < k →
      (bmSynAux n hx hz (bmOfVec a) (bmOfVec b) k).testBit i.1 =
        decide (checkPairSyndrome HX HZ a b i = 1) := by
    intro k hk hi
    induction k with
    | zero => omega
    | succ k ih =>
      rw [bmSynAux, Nat.testBit_or]
      by_cases hik : i.1 = k
      · have hik_lt : k < r := hik ▸ i.2
        have hxi : i = ⟨k, hik_lt⟩ := Fin.ext hik
        have hrest : (bmSynAux n hx hz (bmOfVec a) (bmOfVec b) k).testBit i.1 = false :=
          bmSynAux_testBit_ge hx hz (bmOfVec a) (bmOfVec b) i.1 k (by omega)
        rw [hrest, Bool.or_false]
        have hdotZ : bmDotAux (hz k) (bmOfVec a) n = decide ((HZ *ᵥ a) i = 1) := by
          have hz_eq : hz k = bmOfVec (HZ.row i) := by simp [hz, hik_lt, hxi]
          rw [hz_eq]
          have hd := (zmod2_sum_eq_one_iff_bmDot (bmOfVec (HZ.row i)) (bmOfVec a) n le_rfl).symm
          have hsum : (∑ j : Fin n,
              (if (bmOfVec (HZ.row i)).testBit j.1 then (1 : ZMod 2) else 0) *
              (if (bmOfVec a).testBit j.1 then 1 else 0)) = (HZ *ᵥ a) i := by
            simp only [Matrix.mulVec, dotProduct]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [bmOfVec_testBit, bmOfVec_testBit]
            rcases zmod2_eq_cases (HZ.row i j) with h1 | h1 <;>
              rcases zmod2_eq_cases (a j) with h2 | h2 <;> simp [Matrix.row] at * <;> simp_all
          rw [hsum] at hd
          cases hbm : bmDotAux (bmOfVec (HZ.row i)) (bmOfVec a) n <;>
            rcases zmod2_eq_cases ((HZ *ᵥ a) i) with hv | hv <;> simp_all
        have hdotX : bmDotAux (hx k) (bmOfVec b) n = decide ((HX *ᵥ b) i = 1) := by
          have hx_eq : hx k = bmOfVec (HX.row i) := by simp [hx, hik_lt, hxi]
          rw [hx_eq]
          have hd := (zmod2_sum_eq_one_iff_bmDot (bmOfVec (HX.row i)) (bmOfVec b) n le_rfl).symm
          have hsum : (∑ j : Fin n,
              (if (bmOfVec (HX.row i)).testBit j.1 then (1 : ZMod 2) else 0) *
              (if (bmOfVec b).testBit j.1 then 1 else 0)) = (HX *ᵥ b) i := by
            simp only [Matrix.mulVec, dotProduct]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [bmOfVec_testBit, bmOfVec_testBit]
            rcases zmod2_eq_cases (HX.row i j) with h1 | h1 <;>
              rcases zmod2_eq_cases (b j) with h2 | h2 <;> simp [Matrix.row] at * <;> simp_all
          rw [hsum] at hd
          cases hbm : bmDotAux (bmOfVec (HX.row i)) (bmOfVec b) n <;>
            rcases zmod2_eq_cases ((HX *ᵥ b) i) with hv | hv <;> simp_all
        rw [hdotZ, hdotX, checkPairSyndrome_apply, Pi.add_apply]
        rcases zmod2_eq_cases ((HZ *ᵥ a) i) with hv1 | hv1 <;>
          rcases zmod2_eq_cases ((HX *ᵥ b) i) with hv2 | hv2 <;>
          simp [hv1, hv2, hik, Nat.shiftLeft_eq, Nat.testBit_two_pow_self]
      · have hleft : (if xor (bmDotAux (hz k) (bmOfVec a) n) (bmDotAux (hx k) (bmOfVec b) n)
            then 1 <<< k else 0).testBit i.1 = false := by
          split_ifs <;> simp [Nat.shiftLeft_eq, Ne.symm hik]
        rw [hleft, Bool.false_or]
        exact ih (Nat.le_of_lt hk) (by omega)
  exact hgen r le_rfl i.2

private lemma bmOfBoolAux_lt (f : ℕ → Bool) (k : ℕ) : bmOfBoolAux f k < 2 ^ k := by
  induction k with
  | zero => simp [bmOfBoolAux]
  | succ k ih =>
    rw [bmOfBoolAux]
    have hlow : (if f k then 1 <<< k else 0) < 2 ^ (k + 1) := by
      split_ifs
      · simp only [Nat.shiftLeft_eq, one_mul, pow_succ]
        have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
        omega
      · positivity
    exact Nat.or_lt_two_pow hlow
      (lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (Nat.le_succ k)))

theorem bmOfVec_lt {n : ℕ} (f : Fin n → ZMod 2) : bmOfVec f < 2 ^ n :=
  bmOfBoolAux_lt _ n

theorem bmOfVec_testBit_ge {n : ℕ} (f : Fin n → ZMod 2) {j : ℕ} (hj : n ≤ j) :
    (bmOfVec f).testBit j = false := by
  rw [bmOfVec, bmOfBoolAux_testBit]
  simp [show ¬ (j < n) by omega]

theorem bmOfVec_inj {n : ℕ} : Function.Injective (bmOfVec (n := n)) := by
  intro f g heq
  ext i
  have ht := congrArg (fun m ↦ m.testBit i.1) heq
  rw [bmOfVec_testBit, bmOfVec_testBit] at ht
  rcases zmod2_eq_cases (f i) with hf | hf <;> rcases zmod2_eq_cases (g i) with hg | hg <;>
    simp_all

theorem bmOfVec_zero {n : ℕ} : bmOfVec (0 : Fin n → ZMod 2) = 0 := by
  apply Nat.eq_of_testBit_eq fun j ↦ ?_
  by_cases hj : j < n
  · simpa [show ¬((0 : ZMod 2) = 1) by decide] using
      bmOfVec_testBit (0 : Fin n → ZMod 2) ⟨j, hj⟩
  · rw [bmOfVec_testBit_ge (0 : Fin n → ZMod 2) (Nat.le_of_not_lt hj), Nat.zero_testBit]

theorem bmOfVec_add {n : ℕ} (f g : Fin n → ZMod 2) :
    bmOfVec (f + g) = bmOfVec f ^^^ bmOfVec g := by
  apply Nat.eq_of_testBit_eq fun j ↦ ?_
  rw [Nat.testBit_xor]
  by_cases hj : j < n
  · have h1 := bmOfVec_testBit (f + g) ⟨j, hj⟩
    have h2 := bmOfVec_testBit f ⟨j, hj⟩
    have h3 := bmOfVec_testBit g ⟨j, hj⟩
    dsimp only at h1 h2 h3
    rw [h1, h2, h3, Pi.add_apply]
    rcases zmod2_eq_cases (f ⟨j, hj⟩) with hf | hf <;>
      rcases zmod2_eq_cases (g ⟨j, hj⟩) with hg | hg <;> simp [hf, hg]
  · rw [bmOfVec_testBit_ge _ (Nat.le_of_not_lt hj), bmOfVec_testBit_ge _ (Nat.le_of_not_lt hj),
      bmOfVec_testBit_ge _ (Nat.le_of_not_lt hj)]; rfl

theorem bmOfVec_single {n : ℕ} (q : Fin n) (x : ZMod 2) :
    bmOfVec (Pi.single q x) = if x = 1 then 1 <<< q.1 else 0 := by
  apply Nat.eq_of_testBit_eq fun j ↦ ?_
  by_cases hj : j < n
  · have hbt := bmOfVec_testBit (Pi.single q x) ⟨j, hj⟩
    dsimp only at hbt
    rw [hbt]
    by_cases hq : j = q.1
    · have hqi : (⟨j, hj⟩ : Fin n) = q := Fin.ext hq
      subst hqi
      rcases zmod2_eq_cases x with rfl | rfl
      · simp [Pi.single_eq_same]
      · simp [Pi.single_eq_same, Nat.shiftLeft_eq, Nat.testBit_two_pow_self]
    · have hne : (⟨j, hj⟩ : Fin n) ≠ q := fun h ↦ hq (congrArg Fin.val h)
      rw [Pi.single_eq_of_ne hne]
      split_ifs <;> simp [Nat.shiftLeft_eq, Ne.symm hq, show ¬((0 : ZMod 2) = 1) by decide]
  · rw [bmOfVec_testBit_ge _ (Nat.le_of_not_lt hj)]
    split_ifs
    · have hne : q.1 ≠ j := by omega
      simp [Nat.shiftLeft_eq, hne]
    · simp

theorem bmSynAux_eq_bmOfVec {n r : ℕ} (HX HZ : Matrix (Fin r) (Fin n) (ZMod 2))
    (a b : Fin n → ZMod 2) :
    bmSynAux n (fun k ↦ if h : k < r then bmOfVec (HX.row ⟨k, h⟩) else 0)
      (fun k ↦ if h : k < r then bmOfVec (HZ.row ⟨k, h⟩) else 0)
      (bmOfVec a) (bmOfVec b) r = bmOfVec (checkPairSyndrome HX HZ a b) := by
  apply Nat.eq_of_testBit_eq fun j ↦ ?_
  by_cases hj : j < r
  · have hbt1 := bmSynAux_testBit HX HZ a b ⟨j, hj⟩
    have hbt2 := bmOfVec_testBit (checkPairSyndrome HX HZ a b) ⟨j, hj⟩
    dsimp only at hbt1 hbt2
    rw [hbt1, hbt2]
  · rw [bmSynAux_testBit_ge _ _ _ _ j r (Nat.le_of_not_lt hj),
      bmOfVec_testBit_ge _ (Nat.le_of_not_lt hj)]

private lemma bmRowComboAux_eq {n r : ℕ} (HX HZ : Matrix (Fin r) (Fin n) (ZMod 2)) (c : ℕ) :
    ∀ k (hk : k ≤ r), bmRowComboAux
      (fun m ↦ if h : m < r then bmOfVec (HX.row ⟨m, h⟩) else 0)
      (fun m ↦ if h : m < r then bmOfVec (HZ.row ⟨m, h⟩) else 0) c k =
      (bmOfVec (∑ i : Fin k, (if c.testBit i.1 then (1 : ZMod 2) else 0) •
        HX.row ⟨i.1, lt_of_lt_of_le i.2 hk⟩),
       bmOfVec (∑ i : Fin k, (if c.testBit i.1 then (1 : ZMod 2) else 0) •
        HZ.row ⟨i.1, lt_of_lt_of_le i.2 hk⟩)) := by
  intro k hk
  induction k with
  | zero => simp [bmRowComboAux, bmOfVec_zero]
  | succ k ih =>
    rw [bmRowComboAux, ih (Nat.le_of_lt hk), Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, bmOfVec_add]
    have hlt : k < r := hk
    by_cases hcb : c.testBit k
    · simp [hcb, hlt]
    · simp [hcb, bmOfVec_zero]

theorem bmInRowSpace_iff {n r : ℕ} (HX HZ : Matrix (Fin r) (Fin n) (ZMod 2))
    (a b : Fin n → ZMod 2) :
    bmInRowSpace r (fun m ↦ if h : m < r then bmOfVec (HX.row ⟨m, h⟩) else 0)
      (fun m ↦ if h : m < r then bmOfVec (HZ.row ⟨m, h⟩) else 0)
      (bmOfVec a) (bmOfVec b) = true ↔ (a, b) ∈ checkRowSpace HX HZ := by
  rw [mem_checkRowSpace_iff]
  set hx := fun m ↦ if h : m < r then bmOfVec (HX.row ⟨m, h⟩) else 0
  set hz := fun m ↦ if h : m < r then bmOfVec (HZ.row ⟨m, h⟩) else 0
  rw [bmInRowSpace]
  by_cases h0 : bmOfVec a == 0 && bmOfVec b == 0
  · simp only [h0, ↓reduceIte, true_iff]
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h0
    have ha0 : a = 0 := bmOfVec_inj (h0.1.trans bmOfVec_zero.symm)
    have hb0 : b = 0 := bmOfVec_inj (h0.2.trans bmOfVec_zero.symm)
    refine ⟨0, Prod.ext ?_ ?_⟩ <;> simp [ha0, hb0]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte, List.any_eq_true, List.mem_range,
      Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨c, _, hv1, hv2⟩
      rw [bmRowComboAux_eq HX HZ c r le_rfl] at hv1 hv2
      refine ⟨fun i ↦ if c.testBit i.1 then 1 else 0, Prod.ext ?_ ?_⟩
      · dsimp only
        rw [← bmOfVec_inj hv1]
        ext q
        simp [Matrix.vecMul_eq_sum, Finset.sum_apply, Matrix.row]
      · dsimp only
        rw [← bmOfVec_inj hv2]
        ext q
        simp [Matrix.vecMul_eq_sum, Finset.sum_apply, Matrix.row]
    · rintro ⟨v, hv⟩
      obtain ⟨hva, hvb⟩ := Prod.ext_iff.mp hv
      dsimp only at hva hvb
      refine ⟨bmOfVec v, bmOfVec_lt v, ?_⟩
      rw [bmRowComboAux_eq HX HZ (bmOfVec v) r le_rfl]
      have hvec : ∀ i : Fin r, (if (bmOfVec v).testBit i.1 then (1 : ZMod 2) else 0) = v i := by
        intro i; rw [bmOfVec_testBit]; rcases zmod2_eq_cases (v i) with h | h <;> simp [h]
      simp_rw [hvec]
      have h1 : (∑ i : Fin r, v i • HX.row ⟨i.1, lt_of_lt_of_le i.2 le_rfl⟩) = a := by
        rw [hva]; ext q; simp [Matrix.vecMul_eq_sum, Finset.sum_apply, Matrix.row]
      have h2 : (∑ i : Fin r, v i • HZ.row ⟨i.1, lt_of_lt_of_le i.2 le_rfl⟩) = b := by
        rw [hvb]; ext q; simp [Matrix.vecMul_eq_sum, Finset.sum_apply, Matrix.row]
      rw [h1, h2]
      exact ⟨rfl, rfl⟩

theorem bmSeqPair_eq {n : ℕ} (seq : PauliSeq (Fin n)) :
    bmSeqPair seq = (bmOfVec (seqX seq), bmOfVec (seqZ seq)) := by
  induction seq with
  | nil => simp [bmSeqPair, bmOfVec_zero]
  | cons a t ih =>
    rcases a with ⟨q, p⟩
    rw [bmSeqPair.eq_def]
    simp only [ih, seqX_cons, seqZ_cons, bmOfVec_add, bmOfVec_single]
    cases p <;> simp [Nat.xor_comm]

/-! ### 3. Syndrome Count, Distance, Fault-Tolerance, and Table Bridges -/

private lemma list_nodup_eraseDups {α : Type*} [BEq α] [LawfulBEq α] :
    ∀ n (l : List α), l.length ≤ n → l.eraseDups.Nodup
  | 0, [], _ => by simp
  | 0, _ :: _, h => by simp at h
  | n + 1, [], _ => by simp
  | n + 1, a :: as, h => by
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨fun hmem ↦ ?_, list_nodup_eraseDups n _ ?_⟩
    · rw [List.mem_eraseDups, List.mem_filter] at hmem
      simp at hmem
    · calc (as.filter fun b ↦ !(b == a)).length
          ≤ as.length := List.length_filter_le _ _
        _ ≤ n := Nat.le_of_lt_succ h

theorem distinctSingleSyndromeCount_eq_bmKappa {n r : ℕ}
    (HX HZ : Matrix (Fin r) (Fin n) (ZMod 2)) :
    distinctSingleSyndromeCount HX HZ =
      bmKappa n r (fun m ↦ if h : m < r then bmOfVec (HX.row ⟨m, h⟩) else 0)
        (fun m ↦ if h : m < r then bmOfVec (HZ.row ⟨m, h⟩) else 0) := by
  classical
  let hx := fun m ↦ if h : m < r then bmOfVec (HX.row ⟨m, h⟩) else 0
  let hz := fun m ↦ if h : m < r then bmOfVec (HZ.row ⟨m, h⟩) else 0
  let allSyns := (List.range n).flatMap fun q ↦
    [bmSynAux n hx hz (1 <<< q) 0 r, bmSynAux n hx hz 0 (1 <<< q) r,
      bmSynAux n hx hz (1 <<< q) (1 <<< q) r]
  have himg : (allSyns.filter (· != 0)).toFinset =
      (singleErrorSyndromeFinset HX HZ).image bmOfVec := by
    ext m
    simp only [List.mem_toFinset, List.mem_filter, bne_iff_ne, ne_eq, List.mem_flatMap,
      List.mem_range, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_image,
      mem_singleErrorSyndromeFinset_iff, allSyns]
    constructor
    · rintro ⟨⟨q, hq, hm | hm | hm⟩, hm0⟩
      · refine ⟨pauliLabelSyndrome HX HZ ⟨q, hq⟩ .X, ⟨?_, ⟨q, hq⟩, .X, rfl⟩, ?_⟩
        · intro h0
          rw [pauliLabelSyndrome_def, pauliLabelPair_fst, pauliLabelPair_snd,
            PauliLabel.xBit_X, PauliLabel.zBit_X, Pi.single_zero] at h0
          have hs := bmSynAux_eq_bmOfVec HX HZ (Pi.single ⟨q, hq⟩ 1) 0
          change bmSynAux n hx hz _ _ r = _ at hs
          simp only [bmOfVec_single, ↓reduceIte, bmOfVec_zero, h0] at hs
          exact hm0 (hm.trans hs)
        · rw [pauliLabelSyndrome_def, pauliLabelPair_fst, pauliLabelPair_snd,
            PauliLabel.xBit_X, PauliLabel.zBit_X, Pi.single_zero]
          have hs := bmSynAux_eq_bmOfVec HX HZ (Pi.single ⟨q, hq⟩ 1) 0
          change bmSynAux n hx hz _ _ r = _ at hs
          simp only [bmOfVec_single, ↓reduceIte, bmOfVec_zero] at hs
          exact (hm.trans hs).symm
      · refine ⟨pauliLabelSyndrome HX HZ ⟨q, hq⟩ .Z, ⟨?_, ⟨q, hq⟩, .Z, rfl⟩, ?_⟩
        · intro h0
          rw [pauliLabelSyndrome_def, pauliLabelPair_fst, pauliLabelPair_snd,
            PauliLabel.xBit_Z, PauliLabel.zBit_Z, Pi.single_zero] at h0
          have hs := bmSynAux_eq_bmOfVec HX HZ 0 (Pi.single ⟨q, hq⟩ 1)
          change bmSynAux n hx hz _ _ r = _ at hs
          simp only [bmOfVec_single, ↓reduceIte, bmOfVec_zero, h0] at hs
          exact hm0 (hm.trans hs)
        · rw [pauliLabelSyndrome_def, pauliLabelPair_fst, pauliLabelPair_snd,
            PauliLabel.xBit_Z, PauliLabel.zBit_Z, Pi.single_zero]
          have hs := bmSynAux_eq_bmOfVec HX HZ 0 (Pi.single ⟨q, hq⟩ 1)
          change bmSynAux n hx hz _ _ r = _ at hs
          simp only [bmOfVec_single, ↓reduceIte, bmOfVec_zero] at hs
          exact (hm.trans hs).symm
      · refine ⟨pauliLabelSyndrome HX HZ ⟨q, hq⟩ .Y, ⟨?_, ⟨q, hq⟩, .Y, rfl⟩, ?_⟩
        · intro h0
          rw [pauliLabelSyndrome_def, pauliLabelPair_fst, pauliLabelPair_snd,
            PauliLabel.xBit_Y, PauliLabel.zBit_Y] at h0
          have hs := bmSynAux_eq_bmOfVec HX HZ (Pi.single ⟨q, hq⟩ 1) (Pi.single ⟨q, hq⟩ 1)
          change bmSynAux n hx hz _ _ r = _ at hs
          simp only [bmOfVec_single, ↓reduceIte, h0, bmOfVec_zero] at hs
          exact hm0 (hm.trans hs)
        · rw [pauliLabelSyndrome_def, pauliLabelPair_fst, pauliLabelPair_snd,
            PauliLabel.xBit_Y, PauliLabel.zBit_Y]
          have hs := bmSynAux_eq_bmOfVec HX HZ (Pi.single ⟨q, hq⟩ 1) (Pi.single ⟨q, hq⟩ 1)
          change bmSynAux n hx hz _ _ r = _ at hs
          simp only [bmOfVec_single, ↓reduceIte] at hs
          exact (hm.trans hs).symm
    · rintro ⟨s, ⟨hs0, q, p, rfl⟩, rfl⟩
      have hsyn_ne : bmOfVec (pauliLabelSyndrome HX HZ q p) ≠ 0 := fun h0 ↦
        hs0 (bmOfVec_inj (h0.trans bmOfVec_zero.symm))
      refine ⟨⟨q.1, q.2, ?_⟩, hsyn_ne⟩
      cases p
      · left
        simpa [pauliLabelSyndrome_def, bmOfVec_single, bmOfVec_zero] using
          (bmSynAux_eq_bmOfVec HX HZ (Pi.single q 1) 0).symm
      · right; left
        simpa [pauliLabelSyndrome_def, bmOfVec_single, bmOfVec_zero] using
          (bmSynAux_eq_bmOfVec HX HZ 0 (Pi.single q 1)).symm
      · right; right
        simpa [pauliLabelSyndrome_def, bmOfVec_single] using
          (bmSynAux_eq_bmOfVec HX HZ (Pi.single q 1) (Pi.single q 1)).symm
  rw [distinctSingleSyndromeCount_def, bmKappa]
  change _ = (allSyns.filter (· != 0)).eraseDups.length
  have hnd : (allSyns.filter (· != 0)).eraseDups.Nodup :=
    list_nodup_eraseDups _ _ le_rfl
  have htf : (allSyns.filter (· != 0)).eraseDups.toFinset = (allSyns.filter (· != 0)).toFinset := by
    ext x; simp [List.mem_toFinset, List.mem_eraseDups]
  rw [← List.toFinset_card_of_nodup hnd, htf, himg, Finset.card_image_of_injective _ bmOfVec_inj]

theorem le_stabilizerMinDist_three_of_bmCheckMinDist3 {n r : ℕ}
    {HX HZ : Matrix (Fin r) (Fin n) (ZMod 2)} (h : IsSymplecticCheckPair HX HZ)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin r ↦ (HX.row i, HZ.row i)))
    (hne : ∃ a b : Fin n → ZMod 2,
      checkPairSyndrome HX HZ a b = 0 ∧ (a, b) ∉ checkRowSpace HX HZ)
    (hok : bmCheckMinDist3 n r (fun m ↦ if h : m < r then bmOfVec (HX.row ⟨m, h⟩) else 0)
      (fun m ↦ if h : m < r then bmOfVec (HZ.row ⟨m, h⟩) else 0) = true) :
    3 ≤ stabilizerMinDist (checkStabilizerSubgroup HX HZ) := by
  rw [le_stabilizerMinDist_checkStabilizerSubgroup_iff h hli hne]
  intro a b hsyn hnot
  set hx := fun m ↦ if h : m < r then bmOfVec (HX.row ⟨m, h⟩) else 0
  set hz := fun m ↦ if h : m < r then bmOfVec (HZ.row ⟨m, h⟩) else 0
  have hsyn0 : bmSynAux n hx hz (bmOfVec a) (bmOfVec b) r = 0 := by
    rw [bmSynAux_eq_bmOfVec HX HZ a b, hsyn, bmOfVec_zero]
  have hnot_bm : bmInRowSpace r hx hz (bmOfVec a) (bmOfVec b) = false := by
    cases hb : bmInRowSpace r hx hz (bmOfVec a) (bmOfVec b)
    · rfl
    · exfalso; exact hnot ((bmInRowSpace_iff HX HZ a b).mp hb)
  simp only [bmCheckMinDist3, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at hok
  by_contra hlt
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have hle2 : pauliSymplecticWeight a b ≤ 2 := by omega
  rcases Nat.lt_or_eq_of_le hle2 with hle1 | heq2
  · have hle1' : pauliSymplecticWeight a b ≤ 1 := by omega
    rcases pauliSymplecticWeight_le_one_iff.mp hle1' with ⟨rfl, rfl⟩ | ⟨q, p, hab⟩
    · exact hnot (Submodule.zero_mem _)
    · rcases Prod.ext_iff.mp hab with ⟨rfl, rfl⟩
      have hq := hok.1 q.1 q.2
      cases p <;>
        simp only [pauliLabelPair_fst, pauliLabelPair_snd, PauliLabel.xBit_X, PauliLabel.zBit_X,
          PauliLabel.xBit_Z, PauliLabel.zBit_Z, PauliLabel.xBit_Y, PauliLabel.zBit_Y,
          bmOfVec_single, ↓reduceIte, h01] at hsyn0 hnot_bm
      · rcases hq.1.1 with hne0 | hr
        · exact hne0 hsyn0
        · rw [hr] at hnot_bm; cases hnot_bm
      · rcases hq.1.2 with hne0 | hr
        · exact hne0 hsyn0
        · rw [hr] at hnot_bm; cases hnot_bm
      · rcases hq.2 with hne0 | hr
        · exact hne0 hsyn0
        · rw [hr] at hnot_bm; cases hnot_bm
  · rw [pauliSymplecticWeight_def, Finset.card_eq_two] at heq2
    obtain ⟨q₁, q₂, hne12, hsupp⟩ := heq2
    wlog hlt12 : q₂.1 < q₁.1 generalizing q₁ q₂
    · exact this q₂ q₁ hne12.symm (by rwa [Finset.pair_comm])
        (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt12) (Fin.val_ne_of_ne hne12))
    have ha_out : ∀ k : Fin n, k ≠ q₁ → k ≠ q₂ → a k = 0 := fun k hk1 hk2 ↦ by
      by_contra hne0
      have hk : k ∈ ({q₁, q₂} : Finset (Fin n)) :=
        hsupp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hne0⟩
      simp [hk1, hk2] at hk
    have hb_out : ∀ k : Fin n, k ≠ q₁ → k ≠ q₂ → b k = 0 := fun k hk1 hk2 ↦ by
      by_contra hne0
      have hk : k ∈ ({q₁, q₂} : Finset (Fin n)) :=
        hsupp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hne0⟩
      simp [hk1, hk2] at hk
    have hq1_f : q₁ ∈ Finset.univ.filter (fun k : Fin n ↦ a k ≠ 0 ∨ b k ≠ 0) :=
      hsupp ▸ Finset.mem_insert_self q₁ {q₂}
    have hq1_mem : a q₁ ≠ 0 ∨ b q₁ ≠ 0 := (Finset.mem_filter.mp hq1_f).2
    have hq2_f : q₂ ∈ Finset.univ.filter (fun k : Fin n ↦ a k ≠ 0 ∨ b k ≠ 0) :=
      hsupp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q₂)
    have hq2_mem : a q₂ ≠ 0 ∨ b q₂ ≠ 0 := (Finset.mem_filter.mp hq2_f).2
    have hok2 := hok.2 q₁.1 q₁.2 q₂.1 hlt12
    have hbm_mask : ∀ (f : Fin n → ZMod 2),
        (∀ k, k ≠ q₁ → k ≠ q₂ → f k = 0) →
        bmOfVec f =
          (if f q₁ = 1 then 1 <<< q₁.1 else 0) ||| (if f q₂ = 1 then 1 <<< q₂.1 else 0) := by
      intro f hf
      apply Nat.eq_of_testBit_eq fun m ↦ ?_
      rw [Nat.testBit_or]
      by_cases hm : m < n
      · have hbt := bmOfVec_testBit f ⟨m, hm⟩
        dsimp only at hbt
        rw [hbt]
        by_cases h1 : m = q₁.1
        · have hm1 : (⟨m, hm⟩ : Fin n) = q₁ := Fin.ext h1
          have hne21 : q₁.1 ≠ q₂.1 := by omega
          rw [hm1, h1]
          rcases zmod2_eq_cases (f q₁) with hfq | hfq <;> split_ifs <;>
            simp_all [Nat.shiftLeft_eq, Nat.testBit_two_pow_self, Ne.symm hne21]
        · by_cases h2 : m = q₂.1
          · have hm2 : (⟨m, hm⟩ : Fin n) = q₂ := Fin.ext h2
            have htb12 : (1 <<< q₁.1).testBit q₂.1 = false := by
              simp [Nat.shiftLeft_eq, show q₁.1 ≠ q₂.1 by omega]
            rw [hm2, h2]
            rcases zmod2_eq_cases (f q₁) with hf1 | hf1 <;>
              rcases zmod2_eq_cases (f q₂) with hf2 | hf2
            · simp [hf1, hf2, h01]
            · simp [hf1, hf2, h01, Nat.shiftLeft_eq, Nat.testBit_two_pow_self]
            · simp [hf1, hf2, h01, htb12]
            · simp [hf1, hf2, Nat.shiftLeft_eq, Nat.testBit_two_pow_self]
          · have hmk1 : (⟨m, hm⟩ : Fin n) ≠ q₁ := fun h ↦ h1 (congrArg Fin.val h)
            have hmk2 : (⟨m, hm⟩ : Fin n) ≠ q₂ := fun h ↦ h2 (congrArg Fin.val h)
            rw [hf _ hmk1 hmk2]
            split_ifs <;> simp [Nat.shiftLeft_eq, Ne.symm h1, Ne.symm h2, h01]
      · rw [bmOfVec_testBit_ge _ (Nat.le_of_not_lt hm)]
        have hne1 : q₁.1 ≠ m := by omega
        have hne2 : q₂.1 ≠ m := by omega
        split_ifs <;> simp [Nat.shiftLeft_eq, hne1, hne2]
    have hma := hbm_mask a ha_out
    have hmb := hbm_mask b hb_out
    have hsh : ∀ k : ℕ, 1 <<< k = 2 ^ k := fun k ↦ by rw [Nat.shiftLeft_eq, one_mul]
    simp only [hsh] at hok2 hma hmb
    have hpair_mem : (bmOfVec a, bmOfVec b) ∈
        [(2 ^ q₁.1, 2 ^ q₂.1), (2 ^ q₁.1 ||| 2 ^ q₂.1, 0), (2 ^ q₁.1, 2 ^ q₁.1 ||| 2 ^ q₂.1),
         (2 ^ q₂.1, 2 ^ q₁.1), (0, 2 ^ q₁.1 ||| 2 ^ q₂.1), (2 ^ q₂.1, 2 ^ q₁.1 ||| 2 ^ q₂.1),
         (2 ^ q₁.1 ||| 2 ^ q₂.1, 2 ^ q₁.1), (2 ^ q₁.1 ||| 2 ^ q₂.1, 2 ^ q₂.1),
         (2 ^ q₁.1 ||| 2 ^ q₂.1, 2 ^ q₁.1 ||| 2 ^ q₂.1)] := by
      have hnz1 : (a q₁ = 0 ∧ b q₁ = 1) ∨ (a q₁ = 1 ∧ b q₁ = 0) ∨ (a q₁ = 1 ∧ b q₁ = 1) := by
        rcases zmod2_eq_cases (a q₁) with h1 | h1 <;> rcases zmod2_eq_cases (b q₁) with h2 | h2
        · simp [h1, h2] at hq1_mem
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · exact Or.inr (Or.inr ⟨h1, h2⟩)
      have hnz2 : (a q₂ = 0 ∧ b q₂ = 1) ∨ (a q₂ = 1 ∧ b q₂ = 0) ∨ (a q₂ = 1 ∧ b q₂ = 1) := by
        rcases zmod2_eq_cases (a q₂) with h1 | h1 <;> rcases zmod2_eq_cases (b q₂) with h2 | h2
        · simp [h1, h2] at hq2_mem
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · exact Or.inr (Or.inr ⟨h1, h2⟩)
      rcases hnz1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;>
        rcases hnz2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ <;>
        · rw [hma, hmb]; simp [ha1, hb1, ha2, hb2, h01, Nat.zero_or, Nat.or_zero]
    rcases hok2 (bmOfVec a, bmOfVec b) hpair_mem with hne0 | hr
    · exact hne0 hsyn0
    · exact absurd hr (by simp [hnot_bm])

private lemma mem_bmSingleErrors_of_weight_le_one {n : ℕ} {a b : Fin n → ZMod 2}
    (hle : pauliSymplecticWeight a b ≤ 1) :
    (bmOfVec a, bmOfVec b) ∈ bmSingleErrors n := by
  rcases pauliSymplecticWeight_le_one_iff.mp hle with ⟨rfl, rfl⟩ | ⟨q, p, hab⟩
  · simp [bmSingleErrors, bmOfVec_zero]
  · rcases Prod.ext_iff.mp hab with ⟨rfl, rfl⟩
    simp only [bmSingleErrors, List.mem_cons, List.mem_flatMap, List.mem_range,
      List.not_mem_nil, or_false]
    right
    refine ⟨q.1, q.2, ?_⟩
    cases p <;> simp [bmOfVec_single, bmOfVec_zero]

private lemma mem_bmSeqOneQubitHooks {n : ℕ} {seq : PauliSeq (Fin n)}
    {k : ℕ} (hk : k < seq.length) :
    (bmOfVec (ancillaHookError seq k).1, bmOfVec (ancillaHookError seq k).2) ∈
      bmSeqOneQubitHooks seq := by
  simp only [bmSeqOneQubitHooks, List.mem_map, List.mem_range]
  refine ⟨k, hk, ?_⟩
  rw [bmSeqPair_eq, ancillaHookError_def]; simp

private lemma mem_bmOneQubitHooks {n r : ℕ} {seqs : Fin r → PauliSeq (Fin n)}
    {e : (Fin n → ZMod 2) × (Fin n → ZMod 2)} (he : e ∈ oneQubitAncillaErrorSet seqs) :
    (bmOfVec e.1, bmOfVec e.2) ∈ bmOneQubitHooks seqs := by
  rw [oneQubitAncillaErrorSet_def] at he
  obtain ⟨i, k, hk, rfl⟩ := he
  simp only [bmOneQubitHooks, List.mem_flatMap, List.mem_finRange, true_and]
  exact ⟨i, mem_bmSeqOneQubitHooks hk⟩

private lemma mem_bmSeqTwoQubitHooks_of_twoQubitGateError {n : ℕ} {seq : PauliSeq (Fin n)}
    {k : ℕ} (hk : k < seq.length) (qOp : Option PauliLabel) :
    (bmOfVec (twoQubitGateError seq k qOp).1, bmOfVec (twoQubitGateError seq k qOp).2) ∈
      bmSeqTwoQubitHooks seq := by
  simp only [bmSeqTwoQubitHooks, List.mem_flatMap, List.mem_range]
  refine ⟨k, hk, ?_⟩
  rw [List.getElem?_eq_getElem hk]
  rcases hk_qp : seq[k] with ⟨q, p⟩
  rw [twoQubitGateError_of_lt hk, hk_qp, Prod.fst_add, Prod.snd_add, bmOfVec_add, bmOfVec_add]
  cases qOp with
  | none => simp [bmSeqPair_eq, bmOfVec_zero, Nat.zero_xor]
  | some qL =>
    cases qL
    · simp [bmOfVec_single, bmOfVec_zero, bmSeqPair_eq, Nat.xor_comm]
    · simp [bmOfVec_single, bmOfVec_zero, bmSeqPair_eq, Nat.xor_comm]
    · simp [bmOfVec_single, bmSeqPair_eq, Nat.xor_comm]

private lemma mem_bmTwoQubitHooks {n r : ℕ} {seqs : Fin r → PauliSeq (Fin n)}
    {e : (Fin n → ZMod 2) × (Fin n → ZMod 2)} (he : e ∈ twoQubitGateErrorSet seqs) :
    pauliSymplecticWeight e.1 e.2 ≤ 1 ∨ (bmOfVec e.1, bmOfVec e.2) ∈ bmTwoQubitHooks seqs := by
  rw [twoQubitGateErrorSet_def] at he
  obtain ⟨i, k, hk, qOp, rfl | rfl⟩ := he
  · right
    simp only [bmTwoQubitHooks, List.mem_flatMap, List.mem_finRange, true_and]
    exact ⟨i, mem_bmSeqTwoQubitHooks_of_twoQubitGateError hk qOp⟩
  · left
    cases qOp with
    | none => simp
    | some qL =>
      change pauliSymplecticWeight (pauliLabelPair (seqs i)[k].1 qL).1
        (pauliLabelPair (seqs i)[k].1 qL).2 ≤ 1
      rw [pauliSymplecticWeight_pauliLabelPair]

private lemma exists_singleError_of_mem_bmSingleErrors {n : ℕ} {v : ℕ × ℕ}
    (hv : v ∈ bmSingleErrors n) :
    ∃ e : (Fin n → ZMod 2) × (Fin n → ZMod 2),
      pauliSymplecticWeight e.1 e.2 ≤ 1 ∧ (bmOfVec e.1, bmOfVec e.2) = v := by
  simp only [bmSingleErrors, List.mem_cons, List.mem_flatMap, List.mem_range,
    List.not_mem_nil, or_false] at hv
  rcases hv with rfl | ⟨q, hq, rfl | rfl | rfl⟩
  · exact ⟨(0, 0), by simp, by simp [bmOfVec_zero]⟩
  · exact ⟨pauliLabelPair ⟨q, hq⟩ .X,
      le_of_eq (pauliSymplecticWeight_pauliLabelPair _ _), by simp [bmOfVec_single, bmOfVec_zero]⟩
  · exact ⟨pauliLabelPair ⟨q, hq⟩ .Z,
      le_of_eq (pauliSymplecticWeight_pauliLabelPair _ _), by simp [bmOfVec_single, bmOfVec_zero]⟩
  · exact ⟨pauliLabelPair ⟨q, hq⟩ .Y,
      le_of_eq (pauliSymplecticWeight_pauliLabelPair _ _), by simp [bmOfVec_single]⟩

theorem isOneQubitAncillaFT_of_bmCheckLookupFT {n r : ℕ}
    {HX HZ : Matrix (Fin r) (Fin n) (ZMod 2)} {seqs : Fin r → PauliSeq (Fin n)}
    (hok : bmCheckLookupFT n r (fun m ↦ if h : m < r then bmOfVec (HX.row ⟨m, h⟩) else 0)
      (fun m ↦ if h : m < r then bmOfVec (HZ.row ⟨m, h⟩) else 0)
      (bmOneQubitHooks seqs) = true) :
    IsOneQubitAncillaFT HX HZ seqs := by
  rw [isOneQubitAncillaFT_def, hasLookupTableDecoder_iff]
  set hx := fun m ↦ if h : m < r then bmOfVec (HX.row ⟨m, h⟩) else 0
  set hz := fun m ↦ if h : m < r then bmOfVec (HZ.row ⟨m, h⟩) else 0
  simp only [bmCheckLookupFT, List.all_eq_true, List.mem_map, Bool.and_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at hok
  have hmem : ∀ e ∈ ({ e | pauliSymplecticWeight e.1 e.2 ≤ 1 } ∪ oneQubitAncillaErrorSet seqs :
      Set _), (bmOfVec e.1, bmOfVec e.2) ∈ bmSingleErrors n ++ bmOneQubitHooks seqs := by
    rintro e (h1 | h2)
    · exact List.mem_append_left _ (mem_bmSingleErrors_of_weight_le_one h1)
    · exact List.mem_append_right _ (mem_bmOneQubitHooks h2)
  refine ⟨fun e he hsyn ↦ ?_, fun e₁ h1 e₂ h2 hsyn ↦ ?_⟩
  · have hok1 := hok ((bmOfVec e.1, bmOfVec e.2), bmSynAux n hx hz (bmOfVec e.1) (bmOfVec e.2) r)
      ⟨(bmOfVec e.1, bmOfVec e.2), hmem e he, rfl⟩
    rcases hok1.1 with hne0 | hr
    · exfalso; apply hne0
      rw [bmSynAux_eq_bmOfVec HX HZ e.1 e.2, hsyn, bmOfVec_zero]
    · exact (bmInRowSpace_iff HX HZ e.1 e.2).mp hr
  · have hok1 := hok
      ((bmOfVec e₁.1, bmOfVec e₁.2), bmSynAux n hx hz (bmOfVec e₁.1) (bmOfVec e₁.2) r)
      ⟨(bmOfVec e₁.1, bmOfVec e₁.2), hmem e₁ h1, rfl⟩
    have hok2 := hok1.2
      ((bmOfVec e₂.1, bmOfVec e₂.2), bmSynAux n hx hz (bmOfVec e₂.1) (bmOfVec e₂.2) r)
      ⟨(bmOfVec e₂.1, bmOfVec e₂.2), hmem e₂ h2, rfl⟩
    rcases hok2 with hne | hr
    · exfalso; apply hne
      rw [bmSynAux_eq_bmOfVec HX HZ e₁.1 e₁.2, bmSynAux_eq_bmOfVec HX HZ e₂.1 e₂.2, hsyn]
    · rw [← bmOfVec_add, ← bmOfVec_add] at hr
      exact (bmInRowSpace_iff HX HZ (e₁.1 + e₂.1) (e₁.2 + e₂.2)).mp hr

theorem bmCheckLookupFT_of_isOneQubitAncillaFT {n r : ℕ}
    {HX HZ : Matrix (Fin r) (Fin n) (ZMod 2)} {seqs : Fin r → PauliSeq (Fin n)}
    (hft : IsOneQubitAncillaFT HX HZ seqs) :
    bmCheckLookupFT n r (fun m ↦ if h : m < r then bmOfVec (HX.row ⟨m, h⟩) else 0)
      (fun m ↦ if h : m < r then bmOfVec (HZ.row ⟨m, h⟩) else 0)
      (bmOneQubitHooks seqs) = true := by
  rw [isOneQubitAncillaFT_def, hasLookupTableDecoder_iff] at hft
  set hx := fun m ↦ if h : m < r then bmOfVec (HX.row ⟨m, h⟩) else 0
  set hz := fun m ↦ if h : m < r then bmOfVec (HZ.row ⟨m, h⟩) else 0
  have hback : ∀ v ∈ bmSingleErrors n ++ bmOneQubitHooks seqs,
      ∃ e ∈ ({ e | pauliSymplecticWeight e.1 e.2 ≤ 1 } ∪ oneQubitAncillaErrorSet seqs : Set _),
        (bmOfVec e.1, bmOfVec e.2) = v := by
    rintro v hv
    rcases List.mem_append.mp hv with hv1 | hv2
    · obtain ⟨e, he, rfl⟩ := exists_singleError_of_mem_bmSingleErrors hv1
      exact ⟨e, Or.inl he, rfl⟩
    · simp only [bmOneQubitHooks, bmSeqOneQubitHooks, List.mem_flatMap, List.mem_finRange,
        true_and, List.mem_map, List.mem_range] at hv2
      obtain ⟨i, k, hk, rfl⟩ := hv2
      refine ⟨ancillaHookError (seqs i) k, Or.inr ?_, ?_⟩
      · rw [oneQubitAncillaErrorSet_def]; exact ⟨i, k, hk, rfl⟩
      · rw [ancillaHookError_def, bmSeqPair_eq]; simp
  simp only [bmCheckLookupFT, List.all_eq_true, List.mem_map, Bool.and_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  rintro _ ⟨v₁, hv₁, rfl⟩
  obtain ⟨E₁, hE1, rfl⟩ := hback v₁ hv₁
  refine ⟨?_, ?_⟩
  · by_cases hne : bmSynAux n hx hz (bmOfVec E₁.1) (bmOfVec E₁.2) r = 0
    · right
      have hsyn0 : checkPairSyndrome HX HZ E₁.1 E₁.2 = 0 := by
        rw [bmSynAux_eq_bmOfVec HX HZ E₁.1 E₁.2] at hne
        exact bmOfVec_inj (hne.trans bmOfVec_zero.symm)
      exact (bmInRowSpace_iff HX HZ E₁.1 E₁.2).mpr (hft.1 E₁ hE1 hsyn0)
    · exact Or.inl hne
  · rintro _ ⟨v₂, hv₂, rfl⟩
    obtain ⟨E₂, hE2, rfl⟩ := hback v₂ hv₂
    by_cases heqs : bmSynAux n hx hz (bmOfVec E₁.1) (bmOfVec E₁.2) r =
        bmSynAux n hx hz (bmOfVec E₂.1) (bmOfVec E₂.2) r
    · right
      rw [bmSynAux_eq_bmOfVec HX HZ E₁.1 E₁.2, bmSynAux_eq_bmOfVec HX HZ E₂.1 E₂.2] at heqs
      rw [← bmOfVec_add, ← bmOfVec_add]
      exact (bmInRowSpace_iff HX HZ (E₁.1 + E₂.1) (E₁.2 + E₂.2)).mpr
        (hft.2 E₁ hE1 E₂ hE2 (bmOfVec_inj heqs))
    · exact Or.inl heqs

theorem isTwoQubitGateFT_of_bmCheckLookupFT {n r : ℕ}
    {HX HZ : Matrix (Fin r) (Fin n) (ZMod 2)} {seqs : Fin r → PauliSeq (Fin n)}
    (hok : bmCheckLookupFT n r (fun m ↦ if h : m < r then bmOfVec (HX.row ⟨m, h⟩) else 0)
      (fun m ↦ if h : m < r then bmOfVec (HZ.row ⟨m, h⟩) else 0)
      (bmTwoQubitHooks seqs) = true) :
    IsTwoQubitGateFT HX HZ seqs := by
  rw [isTwoQubitGateFT_def, hasLookupTableDecoder_iff]
  set hx := fun m ↦ if h : m < r then bmOfVec (HX.row ⟨m, h⟩) else 0
  set hz := fun m ↦ if h : m < r then bmOfVec (HZ.row ⟨m, h⟩) else 0
  simp only [bmCheckLookupFT, List.all_eq_true, List.mem_map, Bool.and_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at hok
  have hmem : ∀ e ∈ ({ e | pauliSymplecticWeight e.1 e.2 ≤ 1 } ∪ twoQubitGateErrorSet seqs :
      Set _), (bmOfVec e.1, bmOfVec e.2) ∈ bmSingleErrors n ++ bmTwoQubitHooks seqs := by
    rintro e (h1 | h2)
    · exact List.mem_append_left _ (mem_bmSingleErrors_of_weight_le_one h1)
    · rcases mem_bmTwoQubitHooks h2 with h1' | h2'
      · exact List.mem_append_left _ (mem_bmSingleErrors_of_weight_le_one h1')
      · exact List.mem_append_right _ h2'
  refine ⟨fun e he hsyn ↦ ?_, fun e₁ h1 e₂ h2 hsyn ↦ ?_⟩
  · have hok1 := hok ((bmOfVec e.1, bmOfVec e.2), bmSynAux n hx hz (bmOfVec e.1) (bmOfVec e.2) r)
      ⟨(bmOfVec e.1, bmOfVec e.2), hmem e he, rfl⟩
    rcases hok1.1 with hne0 | hr
    · exfalso; apply hne0
      rw [bmSynAux_eq_bmOfVec HX HZ e.1 e.2, hsyn, bmOfVec_zero]
    · exact (bmInRowSpace_iff HX HZ e.1 e.2).mp hr
  · have hok1 := hok
      ((bmOfVec e₁.1, bmOfVec e₁.2), bmSynAux n hx hz (bmOfVec e₁.1) (bmOfVec e₁.2) r)
      ⟨(bmOfVec e₁.1, bmOfVec e₁.2), hmem e₁ h1, rfl⟩
    have hok2 := hok1.2
      ((bmOfVec e₂.1, bmOfVec e₂.2), bmSynAux n hx hz (bmOfVec e₂.1) (bmOfVec e₂.2) r)
      ⟨(bmOfVec e₂.1, bmOfVec e₂.2), hmem e₂ h2, rfl⟩
    rcases hok2 with hne | hr
    · exfalso; apply hne
      rw [bmSynAux_eq_bmOfVec HX HZ e₁.1 e₁.2, bmSynAux_eq_bmOfVec HX HZ e₂.1 e₂.2, hsyn]
    · rw [← bmOfVec_add, ← bmOfVec_add] at hr
      exact (bmInRowSpace_iff HX HZ (e₁.1 + e₂.1) (e₁.2 + e₂.2)).mp hr

theorem bmCheckLookupFT_of_isTwoQubitGateFT {n r : ℕ}
    {HX HZ : Matrix (Fin r) (Fin n) (ZMod 2)} {seqs : Fin r → PauliSeq (Fin n)}
    (hft : IsTwoQubitGateFT HX HZ seqs) :
    bmCheckLookupFT n r (fun m ↦ if h : m < r then bmOfVec (HX.row ⟨m, h⟩) else 0)
      (fun m ↦ if h : m < r then bmOfVec (HZ.row ⟨m, h⟩) else 0)
      (bmTwoQubitHooks seqs) = true := by
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  rw [isTwoQubitGateFT_def, hasLookupTableDecoder_iff] at hft
  set hx := fun m ↦ if h : m < r then bmOfVec (HX.row ⟨m, h⟩) else 0
  set hz := fun m ↦ if h : m < r then bmOfVec (HZ.row ⟨m, h⟩) else 0
  have hback : ∀ v ∈ bmSingleErrors n ++ bmTwoQubitHooks seqs,
      ∃ e ∈ ({ e | pauliSymplecticWeight e.1 e.2 ≤ 1 } ∪ twoQubitGateErrorSet seqs : Set _),
        (bmOfVec e.1, bmOfVec e.2) = v := by
    rintro v hv
    rcases List.mem_append.mp hv with hv1 | hv2
    · obtain ⟨e, he, rfl⟩ := exists_singleError_of_mem_bmSingleErrors hv1
      exact ⟨e, Or.inl he, rfl⟩
    · simp only [bmTwoQubitHooks, bmSeqTwoQubitHooks, List.mem_flatMap, List.mem_finRange,
        true_and, List.mem_range] at hv2
      obtain ⟨i, k, hk, hv2⟩ := hv2
      rw [List.getElem?_eq_getElem hk] at hv2
      rcases hkp : (seqs i)[k] with ⟨q, p⟩
      rw [hkp] at hv2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv2
      have hin : ∀ qOp, twoQubitGateError (seqs i) k qOp ∈ twoQubitGateErrorSet seqs := by
        intro qOp; rw [twoQubitGateErrorSet_def]; exact ⟨i, k, hk, qOp, Or.inl rfl⟩
      rcases hv2 with rfl | rfl | rfl | rfl
      · refine ⟨twoQubitGateError (seqs i) k none, Or.inr (hin none), ?_⟩
        rw [twoQubitGateError_of_lt hk, Option.elim_none, zero_add]
        simp [bmSeqPair_eq]
      · refine ⟨twoQubitGateError (seqs i) k (some .X), Or.inr (hin (some .X)), ?_⟩
        rw [twoQubitGateError_of_lt hk, hkp, Option.elim_some, Prod.fst_add, Prod.snd_add,
          pauliLabelPair_fst, pauliLabelPair_snd, bmOfVec_add, bmOfVec_add, bmOfVec_single,
          bmOfVec_single, PauliLabel.xBit_X, PauliLabel.zBit_X]
        simp [h01, bmSeqPair_eq, Nat.xor_comm]
      · refine ⟨twoQubitGateError (seqs i) k (some .Z), Or.inr (hin (some .Z)), ?_⟩
        rw [twoQubitGateError_of_lt hk, hkp, Option.elim_some, Prod.fst_add, Prod.snd_add,
          pauliLabelPair_fst, pauliLabelPair_snd, bmOfVec_add, bmOfVec_add, bmOfVec_single,
          bmOfVec_single, PauliLabel.xBit_Z, PauliLabel.zBit_Z]
        simp [h01, bmSeqPair_eq, Nat.xor_comm]
      · refine ⟨twoQubitGateError (seqs i) k (some .Y), Or.inr (hin (some .Y)), ?_⟩
        rw [twoQubitGateError_of_lt hk, hkp, Option.elim_some, Prod.fst_add, Prod.snd_add,
          pauliLabelPair_fst, pauliLabelPair_snd, bmOfVec_add, bmOfVec_add, bmOfVec_single,
          bmOfVec_single, PauliLabel.xBit_Y, PauliLabel.zBit_Y]
        simp [bmSeqPair_eq, Nat.xor_comm]
  simp only [bmCheckLookupFT, List.all_eq_true, List.mem_map, Bool.and_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  rintro _ ⟨v₁, hv₁, rfl⟩
  obtain ⟨E₁, hE1, rfl⟩ := hback v₁ hv₁
  refine ⟨?_, ?_⟩
  · by_cases hne : bmSynAux n hx hz (bmOfVec E₁.1) (bmOfVec E₁.2) r = 0
    · right
      have hsyn0 : checkPairSyndrome HX HZ E₁.1 E₁.2 = 0 := by
        rw [bmSynAux_eq_bmOfVec HX HZ E₁.1 E₁.2] at hne
        exact bmOfVec_inj (hne.trans bmOfVec_zero.symm)
      exact (bmInRowSpace_iff HX HZ E₁.1 E₁.2).mpr (hft.1 E₁ hE1 hsyn0)
    · exact Or.inl hne
  · rintro _ ⟨v₂, hv₂, rfl⟩
    obtain ⟨E₂, hE2, rfl⟩ := hback v₂ hv₂
    by_cases heqs : bmSynAux n hx hz (bmOfVec E₁.1) (bmOfVec E₁.2) r =
        bmSynAux n hx hz (bmOfVec E₂.1) (bmOfVec E₂.2) r
    · right
      rw [bmSynAux_eq_bmOfVec HX HZ E₁.1 E₁.2, bmSynAux_eq_bmOfVec HX HZ E₂.1 E₂.2] at heqs
      rw [← bmOfVec_add, ← bmOfVec_add]
      exact (bmInRowSpace_iff HX HZ (E₁.1 + E₂.1) (E₁.2 + E₂.2)).mpr
        (hft.2 E₁ hE1 E₂ hE2 (bmOfVec_inj heqs))
    · exact Or.inl heqs

theorem bmIsWeightLeOne_iff {n : ℕ} (a b : Fin n → ZMod 2) :
    bmIsWeightLeOne n (bmOfVec a) (bmOfVec b) = true ↔ pauliSymplecticWeight a b ≤ 1 := by
  constructor
  · intro h
    simp only [bmIsWeightLeOne, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      List.any_eq_true, List.mem_range] at h
    rcases h with ⟨ha, hb⟩ | ⟨q, hq, hqcases⟩
    · have ha0 : a = 0 := bmOfVec_inj (ha.trans bmOfVec_zero.symm)
      have hb0 : b = 0 := bmOfVec_inj (hb.trans bmOfVec_zero.symm)
      subst ha0 hb0; simp
    · rcases hqcases with (⟨hx, hz⟩ | ⟨hx, hz⟩) | ⟨hx, hz⟩
      · have ha' : a = (pauliLabelPair ⟨q, hq⟩ .X).1 := bmOfVec_inj (by simp [hx, bmOfVec_single])
        have hb' : b = (pauliLabelPair ⟨q, hq⟩ .X).2 :=
          bmOfVec_inj (by simp [hz, bmOfVec_zero])
        rw [ha', hb', pauliSymplecticWeight_pauliLabelPair]
      · have ha' : a = (pauliLabelPair ⟨q, hq⟩ .Z).1 :=
          bmOfVec_inj (by simp [hx, bmOfVec_zero])
        have hb' : b = (pauliLabelPair ⟨q, hq⟩ .Z).2 := bmOfVec_inj (by simp [hz, bmOfVec_single])
        rw [ha', hb', pauliSymplecticWeight_pauliLabelPair]
      · have ha' : a = (pauliLabelPair ⟨q, hq⟩ .Y).1 := bmOfVec_inj (by simp [hx, bmOfVec_single])
        have hb' : b = (pauliLabelPair ⟨q, hq⟩ .Y).2 := bmOfVec_inj (by simp [hz, bmOfVec_single])
        rw [ha', hb', pauliSymplecticWeight_pauliLabelPair]
  · intro hle
    rcases pauliSymplecticWeight_le_one_iff.mp hle with ⟨rfl, rfl⟩ | ⟨q, p, hab⟩
    · simp [bmIsWeightLeOne, bmOfVec_zero]
    · rcases Prod.ext_iff.mp hab with ⟨rfl, rfl⟩
      simp only [bmIsWeightLeOne, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
        List.any_eq_true, List.mem_range]
      right
      refine ⟨q.1, q.2, ?_⟩
      cases p <;> simp [bmOfVec_single, bmOfVec_zero]

theorem bmIsUncorrectable_of_isUncorrectableError {n r : ℕ}
    {HX HZ : Matrix (Fin r) (Fin n) (ZMod 2)} {e : (Fin n → ZMod 2) × (Fin n → ZMod 2)}
    (hunc : isUncorrectableError HX HZ e) :
    bmIsUncorrectable n r (fun m ↦ if h : m < r then bmOfVec (HX.row ⟨m, h⟩) else 0)
      (fun m ↦ if h : m < r then bmOfVec (HZ.row ⟨m, h⟩) else 0)
      (bmOfVec e.1) (bmOfVec e.2) = true := by
  rw [isUncorrectableError_def] at hunc
  simp only [bmIsUncorrectable, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    List.mem_range]
  refine ⟨?_, fun c hc ↦ ?_⟩
  · cases hb : bmIsWeightLeOne n (bmOfVec e.1) (bmOfVec e.2)
    · rfl
    · exfalso
      have hle := (bmIsWeightLeOne_iff e.1 e.2).mp hb
      exact absurd hle (not_le_of_gt hunc.1)
  · rw [bmRowComboAux_eq HX HZ c r le_rfl]
    let a' : Fin n → ZMod 2 :=
      ∑ i : Fin r, (if c.testBit i.1 then (1 : ZMod 2) else 0) • HX.row ⟨i.1, i.2⟩
    let b' : Fin n → ZMod 2 :=
      ∑ i : Fin r, (if c.testBit i.1 then (1 : ZMod 2) else 0) • HZ.row ⟨i.1, i.2⟩
    have hmem : (a', b') ∈ checkRowSpace HX HZ := by
      rw [mem_checkRowSpace_iff]
      refine ⟨fun i ↦ if c.testBit i.1 then 1 else 0, Prod.ext ?_ ?_⟩
      · ext q; simp [a', Matrix.vecMul_eq_sum, Finset.sum_apply, Matrix.row]
      · ext q; simp [b', Matrix.vecMul_eq_sum, Finset.sum_apply, Matrix.row]
    have hgt := hunc.2 (a', b') hmem
    change bmIsWeightLeOne n (bmOfVec e.1 ^^^ bmOfVec a') (bmOfVec e.2 ^^^ bmOfVec b') = false
    rw [← bmOfVec_add, ← bmOfVec_add]
    cases hb : bmIsWeightLeOne n (bmOfVec (e.1 + a')) (bmOfVec (e.2 + b'))
    · rfl
    · exfalso
      have hle := (bmIsWeightLeOne_iff (e.1 + a') (e.2 + b')).mp hb
      exact absurd hle (not_le_of_gt hgt)

theorem noInterGen1qCollisions_of_bm {n r : ℕ}
    {HX HZ : Matrix (Fin r) (Fin n) (ZMod 2)} {seqs : Fin r → PauliSeq (Fin n)}
    (hok : bmNoInterGenCollisions n r
      (fun m ↦ if h : m < r then bmOfVec (HX.row ⟨m, h⟩) else 0)
      (fun m ↦ if h : m < r then bmOfVec (HZ.row ⟨m, h⟩) else 0)
      (fun i ↦ bmSeqOneQubitHooks (seqs i)) = true) :
    ∀ m t : Fin r, m ≠ t →
      ∀ e₁ ∈ uncorrectableAncillaHooks HX HZ (seqs m),
      ∀ e₂ ∈ uncorrectableAncillaHooks HX HZ (seqs t),
      checkPairSyndrome HX HZ e₁.1 e₁.2 = checkPairSyndrome HX HZ e₂.1 e₂.2 →
      e₁ + e₂ ∈ checkRowSpace HX HZ := by
  intro m t hmt e₁ he₁ e₂ he₂ hsyn
  rw [mem_uncorrectableAncillaHooks_iff] at he₁ he₂
  obtain ⟨⟨k₁, hk₁, rfl⟩, hunc₁⟩ := he₁
  obtain ⟨⟨k₂, hk₂, rfl⟩, hunc₂⟩ := he₂
  set hx := fun q ↦ if h : q < r then bmOfVec (HX.row ⟨q, h⟩) else 0
  set hz := fun q ↦ if h : q < r then bmOfVec (HZ.row ⟨q, h⟩) else 0
  simp only [bmNoInterGenCollisions, List.all_eq_true, List.mem_finRange, true_implies,
    List.mem_filter, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hok
  have hm1 : (bmOfVec (ancillaHookError (seqs m) k₁).1,
      bmOfVec (ancillaHookError (seqs m) k₁).2) ∈ bmSeqOneQubitHooks (seqs m) :=
    mem_bmSeqOneQubitHooks hk₁
  have hm2 : (bmOfVec (ancillaHookError (seqs t) k₂).1,
      bmOfVec (ancillaHookError (seqs t) k₂).2) ∈ bmSeqOneQubitHooks (seqs t) :=
    mem_bmSeqOneQubitHooks hk₂
  have h1 := (hok m t).resolve_left hmt
    (bmOfVec (ancillaHookError (seqs m) k₁).1, bmOfVec (ancillaHookError (seqs m) k₁).2)
    ⟨hm1, bmIsUncorrectable_of_isUncorrectableError hunc₁⟩
    (bmOfVec (ancillaHookError (seqs t) k₂).1, bmOfVec (ancillaHookError (seqs t) k₂).2)
    ⟨hm2, bmIsUncorrectable_of_isUncorrectableError hunc₂⟩
  rcases h1 with hne | hrow
  · exfalso; apply hne
    rw [bmSynAux_eq_bmOfVec HX HZ _ _, bmSynAux_eq_bmOfVec HX HZ _ _, hsyn]
  · rw [← bmOfVec_add, ← bmOfVec_add] at hrow
    exact (bmInRowSpace_iff HX HZ _ _).mp hrow

theorem noInterGen2qCollisions_of_bm {n r : ℕ}
    {HX HZ : Matrix (Fin r) (Fin n) (ZMod 2)} {seqs : Fin r → PauliSeq (Fin n)}
    (hok : bmNoInterGenCollisions n r
      (fun m ↦ if h : m < r then bmOfVec (HX.row ⟨m, h⟩) else 0)
      (fun m ↦ if h : m < r then bmOfVec (HZ.row ⟨m, h⟩) else 0)
      (fun i ↦ bmSeqTwoQubitHooks (seqs i)) = true) :
    ∀ m t : Fin r, m ≠ t →
      ∀ e₁ ∈ uncorrectableTwoQubitHooks HX HZ (seqs m),
      ∀ e₂ ∈ uncorrectableTwoQubitHooks HX HZ (seqs t),
      checkPairSyndrome HX HZ e₁.1 e₁.2 = checkPairSyndrome HX HZ e₂.1 e₂.2 →
      e₁ + e₂ ∈ checkRowSpace HX HZ := by
  intro m t hmt e₁ he₁ e₂ he₂ hsyn
  rw [mem_uncorrectableTwoQubitHooks_iff] at he₁ he₂
  obtain ⟨⟨k₁, hk₁, qOp₁, rfl⟩, hunc₁⟩ := he₁
  obtain ⟨⟨k₂, hk₂, qOp₂, rfl⟩, hunc₂⟩ := he₂
  set hx := fun q ↦ if h : q < r then bmOfVec (HX.row ⟨q, h⟩) else 0
  set hz := fun q ↦ if h : q < r then bmOfVec (HZ.row ⟨q, h⟩) else 0
  simp only [bmNoInterGenCollisions, List.all_eq_true, List.mem_finRange, true_implies,
    List.mem_filter, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hok
  have hm1 := mem_bmSeqTwoQubitHooks_of_twoQubitGateError hk₁ qOp₁
  have hm2 := mem_bmSeqTwoQubitHooks_of_twoQubitGateError hk₂ qOp₂
  have h1 := (hok m t).resolve_left hmt
    (bmOfVec (twoQubitGateError (seqs m) k₁ qOp₁).1,
     bmOfVec (twoQubitGateError (seqs m) k₁ qOp₁).2)
    ⟨hm1, bmIsUncorrectable_of_isUncorrectableError hunc₁⟩
    (bmOfVec (twoQubitGateError (seqs t) k₂ qOp₂).1,
     bmOfVec (twoQubitGateError (seqs t) k₂ qOp₂).2)
    ⟨hm2, bmIsUncorrectable_of_isUncorrectableError hunc₂⟩
  rcases h1 with hne | hrow
  · exfalso; apply hne
    rw [bmSynAux_eq_bmOfVec HX HZ _ _, bmSynAux_eq_bmOfVec HX HZ _ _, hsyn]
  · rw [← bmOfVec_add, ← bmOfVec_add] at hrow
    exact (bmInRowSpace_iff HX HZ _ _).mp hrow

theorem checkPairSyndrome_eq_synVecOfBits_of_bmCheckSyndromeTable {n r : ℕ}
    {HX HZ : Matrix (Fin r) (Fin n) (ZMod 2)} {rows : List (PauliSeq (Fin n) × ℕ)}
    (hok : bmCheckSyndromeTable n r
      (fun m ↦ if h : m < r then bmOfVec (HX.row ⟨m, h⟩) else 0)
      (fun m ↦ if h : m < r then bmOfVec (HZ.row ⟨m, h⟩) else 0) rows = true) :
    ∀ row ∈ rows, checkPairSyndrome HX HZ (seqX row.1) (seqZ row.1) = synVecOfBits r row.2 := by
  intro row hmem
  simp only [bmCheckSyndromeTable, List.all_eq_true, beq_iff_eq] at hok
  have heq := hok row hmem
  rw [bmSeqPair_eq, bmSynAux_eq_bmOfVec HX HZ] at heq
  have hbits : bmOfBoolAux (fun i ↦ row.2.testBit (r - 1 - i)) r =
      bmOfVec (synVecOfBits r row.2) := by
    apply Nat.eq_of_testBit_eq fun j ↦ ?_
    rw [bmOfBoolAux_testBit]
    by_cases hj : j < r
    · rw [bmOfVec_testBit _ ⟨j, hj⟩, synVecOfBits_apply]
      simp only [hj, decide_true, Bool.true_and]
      cases row.2.testBit (r - 1 - j) <;> simp
    · rw [bmOfVec_testBit_ge _ (Nat.le_of_not_lt hj)]
      simp [hj]
  exact bmOfVec_inj (heq.trans hbits)

theorem bmCheckLookupFT_seqTwoQubitHooks_of_isTwoQubitGateFT {n r : ℕ}
    {HX HZ : Matrix (Fin r) (Fin n) (ZMod 2)} {seqs : Fin r → PauliSeq (Fin n)}
    (hft : IsTwoQubitGateFT HX HZ seqs) (i : Fin r) :
    bmCheckLookupFT n r (fun m ↦ if h : m < r then bmOfVec (HX.row ⟨m, h⟩) else 0)
      (fun m ↦ if h : m < r then bmOfVec (HZ.row ⟨m, h⟩) else 0)
      (bmSeqTwoQubitHooks (seqs i)) = true := by
  have hfull := bmCheckLookupFT_of_isTwoQubitGateFT hft
  set hx := fun m ↦ if h : m < r then bmOfVec (HX.row ⟨m, h⟩) else 0
  set hz := fun m ↦ if h : m < r then bmOfVec (HZ.row ⟨m, h⟩) else 0
  have hsub : ∀ v ∈ bmSingleErrors n ++ bmSeqTwoQubitHooks (seqs i),
      v ∈ bmSingleErrors n ++ bmTwoQubitHooks seqs := by
    intro v hv
    rcases List.mem_append.mp hv with hv1 | hv2
    · exact List.mem_append_left _ hv1
    · exact List.mem_append_right _
        (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hv2⟩)
  simp only [bmCheckLookupFT, List.all_eq_true, List.mem_map, Bool.and_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at hfull ⊢
  rintro _ ⟨v₁, hv₁, rfl⟩
  have h1 := hfull (v₁, bmSynAux n hx hz v₁.1 v₁.2 r) ⟨v₁, hsub v₁ hv₁, rfl⟩
  refine ⟨h1.1, fun _ ⟨v₂, hv₂, h2eq⟩ ↦ ?_⟩
  subst h2eq
  exact h1.2 (v₂, bmSynAux n hx hz v₂.1 v₂.2 r) ⟨v₂, hsub v₂ hv₂, rfl⟩

/-- Bitmask syndrome of a single-qubit Pauli label `p` at site `q`. -/
@[expose, nolint defsWithUnderscore]
def bmLabelSyn (n r : ℕ) (hx hz : ℕ → ℕ) (q : Fin n) (p : PauliLabel) : ℕ :=
  match p with
  | .X => bmSynAux n hx hz (1 <<< q.1) 0 r
  | .Z => bmSynAux n hx hz 0 (1 <<< q.1) r
  | .Y => bmSynAux n hx hz (1 <<< q.1) (1 <<< q.1) r

theorem bmLabelSyn_eq_bmOfVec {n r : ℕ} (HX HZ : Matrix (Fin r) (Fin n) (ZMod 2))
    (q : Fin n) (p : PauliLabel) :
    bmLabelSyn n r (fun m ↦ if h : m < r then bmOfVec (HX.row ⟨m, h⟩) else 0)
      (fun m ↦ if h : m < r then bmOfVec (HZ.row ⟨m, h⟩) else 0) q p =
      bmOfVec (pauliLabelSyndrome HX HZ q p) := by
  cases p
  · simpa [bmLabelSyn, pauliLabelSyndrome_def, bmOfVec_single, bmOfVec_zero] using
      bmSynAux_eq_bmOfVec HX HZ (Pi.single q 1) 0
  · simpa [bmLabelSyn, pauliLabelSyndrome_def, bmOfVec_single, bmOfVec_zero] using
      bmSynAux_eq_bmOfVec HX HZ 0 (Pi.single q 1)
  · simpa [bmLabelSyn, pauliLabelSyndrome_def, bmOfVec_single] using
      bmSynAux_eq_bmOfVec HX HZ (Pi.single q 1) (Pi.single q 1)

/-- Single-Pauli step of the bitmask Algorithm 2 verifier. -/
@[expose, nolint defsWithUnderscore]
def bmAlg2TestPauli (n r : ℕ) (hx hz : ℕ → ℕ) (w k : ℕ) (q : Fin n)
    (pOrig p : PauliLabel) (c : ℕ) (seen : List ℕ) : Option (List ℕ) :=
  if k = w - 2 ∧ p = pOrig then some seen
  else
    let c' := c ^^^ bmLabelSyn n r hx hz q p
    if c' == 0 || seen.contains c' then none else some (c' :: seen)

/-- Loop of the bitmask Algorithm 2 verifier over generator prefix steps. -/
@[expose, nolint defsWithUnderscore]
def bmAlg2Loop (n r : ℕ) (hx hz : ℕ → ℕ) (seq : PauliSeq (Fin n)) :
    ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, _, seen => some seen
  | rem + 1, c, seen =>
    let k := seq.length - 1 - (rem + 1)
    match seq[k]? with
    | none => none
    | some (q, pOrig) => do
      let s1 ← bmAlg2TestPauli n r hx hz seq.length k q pOrig .X c seen
      let s2 ← bmAlg2TestPauli n r hx hz seq.length k q pOrig .Z c s1
      let s3 ← bmAlg2TestPauli n r hx hz seq.length k q pOrig .Y c s2
      bmAlg2Loop n r hx hz seq rem (c ^^^ bmLabelSyn n r hx hz q pOrig) s3

/-- Computational `Nat`-bitmask Algorithm 2 / Supplemental S1 acceptance verifier. -/
@[expose, nolint defsWithUnderscore]
def bmAlg2CheckPerm (n r : ℕ) (hx hz : ℕ → ℕ) (seq : PauliSeq (Fin n)) : Bool :=
  if 3 ≤ seq.length then
    match seq[0]? with
    | none => false
    | some (q0, p0) =>
      (bmAlg2Loop n r hx hz seq (seq.length - 2) (bmLabelSyn n r hx hz q0 p0) []).isSome
  else false

theorem bmAlg2TestPauli_def (n r : ℕ) (hx hz : ℕ → ℕ) (w k : ℕ) (q : Fin n)
    (pOrig p : PauliLabel) (c : ℕ) (seen : List ℕ) :
    bmAlg2TestPauli n r hx hz w k q pOrig p c seen =
      if k = w - 2 ∧ p = pOrig then some seen
      else
        let c' := c ^^^ bmLabelSyn n r hx hz q p
        if c' == 0 || seen.contains c' then none else some (c' :: seen) := by rfl

theorem bmAlg2Loop_succ (n r : ℕ) (hx hz : ℕ → ℕ) (seq : PauliSeq (Fin n))
    (rem c : ℕ) (seen : List ℕ) :
    bmAlg2Loop n r hx hz seq (rem + 1) c seen =
      (let k := seq.length - 1 - (rem + 1)
      match seq[k]? with
      | none => none
      | some (q, pOrig) => do
        let s1 ← bmAlg2TestPauli n r hx hz seq.length k q pOrig .X c seen
        let s2 ← bmAlg2TestPauli n r hx hz seq.length k q pOrig .Z c s1
        let s3 ← bmAlg2TestPauli n r hx hz seq.length k q pOrig .Y c s2
        bmAlg2Loop n r hx hz seq rem (c ^^^ bmLabelSyn n r hx hz q pOrig) s3) := by rfl

theorem bmAlg2CheckPerm_def (n r : ℕ) (hx hz : ℕ → ℕ) (seq : PauliSeq (Fin n)) :
    bmAlg2CheckPerm n r hx hz seq =
      if 3 ≤ seq.length then
        match seq[0]? with
        | none => false
        | some (q0, p0) =>
          (bmAlg2Loop n r hx hz seq (seq.length - 2) (bmLabelSyn n r hx hz q0 p0) []).isSome
      else false := by rfl

end Papers.arxiv_2501_12072
