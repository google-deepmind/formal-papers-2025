module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Bergsträßer, Ryan Cotterell, Anthony
   W. Lin, "Transformers are Inherently Succinct", arXiv:2510.19315 (v3),
   https://arxiv.org/abs/2510.19315. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19315.BRASPReduction

/-!
# Block-Structure and Counter/Tile Evaluation for `tilingToBRASP`

This module proves the binary-counter arithmetic lemmas (`bitsVal`, `succ_bits_iff`), the
block-structure theorem forced by vector `A`, and the exact evaluation of vectors `A`, `C`, `B`,
`C_ok`, and `F` on block-structured words for `tilingToBRASP`.
-/

public section

namespace Papers.arxiv_2510_19315

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### Binary Counter Arithmetic Helpers -/

/-- Equality of bounded naturals from bits `< n`. -/
theorem nat_eq_of_testBit_lt {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (h : ∀ k < n, a.testBit k = b.testBit k) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · exact h k hk
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (by omega)))]

/-- Binary value of `n` bits `bits : ℕ → Bool` (LSB at index `0`). -/
@[expose] def bitsVal : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | n + 1, bits => bitsVal n bits + if bits n then 2 ^ n else 0

/-- `bitsVal n bits < 2^n`. -/
theorem bitsVal_lt_two_pow (n : ℕ) (bits : ℕ → Bool) : bitsVal n bits < 2 ^ n := by
  induction n with
  | zero => simp [bitsVal]
  | succ n ih =>
    simp only [bitsVal, pow_succ]
    split_ifs <;> omega

/-- Bit extraction for `bitsVal`. -/
theorem testBit_bitsVal (n : ℕ) (bits : ℕ → Bool) {k : ℕ} (hk : k < n) :
    (bitsVal n bits).testBit k = bits k := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [bitsVal]
    by_cases hkn : k < n
    · by_cases hb : bits n = true
      · simp only [hb, ↓reduceIte]
        have hlt : bitsVal k bits < 2 ^ k := bitsVal_lt_two_pow k bits
        have hpow : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by
          rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        rw [Nat.testBit_eq_decide_div_mod_eq, hpow,
          Nat.add_mul_div_left _ _ (Nat.two_pow_pos k)]
        have h2 : 2 ∣ 2 ^ (n - k) := dvd_pow_self 2 (by omega)
        obtain ⟨q, hq⟩ := h2
        rw [hq, Nat.add_mul_mod_self_left, ← Nat.testBit_eq_decide_div_mod_eq]
        exact ih hkn
      · simp only [Bool.eq_false_iff.mpr hb, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact ih hkn
    · have heq : k = n := by omega
      subst heq
      have hlt : bitsVal k bits < 2 ^ k := bitsVal_lt_two_pow k bits
      by_cases hb : bits k = true
      · simp only [hb, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
        rw [Nat.add_div_right _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hlt]
        rfl
      · simp only [Bool.eq_false_iff.mpr hb, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact Nat.testBit_lt_two_pow hlt

private theorem bitsVal_eq_zero_iff (n : ℕ) (bits : ℕ → Bool) :
    bitsVal n bits = 0 ↔ ∀ k < n, bits k = false := by
  constructor
  · intro h k hk
    rw [← testBit_bitsVal n bits hk, h, Nat.zero_testBit]
  · intro hall
    apply nat_eq_of_testBit_lt (bitsVal_lt_two_pow n bits) (Nat.two_pow_pos n)
    intro k hk; rw [testBit_bitsVal n bits hk, hall k hk, Nat.zero_testBit]

private theorem bitsVal_eq_max_iff (n : ℕ) (bits : ℕ → Bool) :
    bitsVal n bits = 2 ^ n - 1 ↔ ∀ k < n, bits k = true := by
  constructor
  · intro h k hk
    rw [← testBit_bitsVal n bits hk, h, Nat.testBit_two_pow_sub_one, decide_eq_true hk]
  · intro hall
    apply nat_eq_of_testBit_lt (bitsVal_lt_two_pow n bits)
      (Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos)
    intro k hk
    rw [testBit_bitsVal n bits hk, hall k hk, Nat.testBit_two_pow_sub_one, decide_eq_true hk]

/-- Binary successor characterization on bits `< n`. -/
theorem succ_bits_iff {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    (a + 1 = b) ↔
      ∃ k < n,
        (∀ r < k, b.testBit r = false ∧ a.testBit r = true) ∧
        (b.testBit k = true ∧ a.testBit k = false) ∧
        (∀ r, k < r → r < n → b.testBit r = a.testBit r) := by
  constructor
  · rintro rfl
    have hex : ∃ k < n, a.testBit k = false := by
      by_contra hall
      push Not at hall
      have hmax : a = 2 ^ n - 1 := by
        apply nat_eq_of_testBit_lt ha (Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos)
        intro k hk
        rw [Nat.testBit_two_pow_sub_one, decide_eq_true hk]
        exact Bool.eq_true_of_not_eq_false (hall k hk)
      omega
    classical
    let k := Nat.find hex
    have hk_spec : k < n ∧ a.testBit k = false := Nat.find_spec hex
    have hk_min : ∀ r < k, a.testBit r = true := fun r hr ↦
      Bool.eq_true_of_not_eq_false fun hf ↦ Nat.find_min hex hr ⟨by omega, hf⟩
    have hmod : a % 2 ^ k = 2 ^ k - 1 := by
      apply nat_eq_of_testBit_lt (Nat.mod_lt a (Nat.two_pow_pos k))
        (Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos)
      intro r hr
      rw [Nat.testBit_mod_two_pow, decide_eq_true hr, Bool.true_and,
        Nat.testBit_two_pow_sub_one, decide_eq_true hr, hk_min r hr]
    have hdiv_even : (a / 2 ^ k) % 2 = 0 := by
      have htb := hk_spec.2
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at htb
      have hlt : a / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by decide)
      omega
    have hsucc : a + 1 = 2 ^ k * (a / 2 ^ k + 1) := by
      rw [mul_add, mul_one]
      have := Nat.div_add_mod a (2 ^ k); have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
    refine ⟨k, hk_spec.1, fun r hr ↦ ⟨?_, hk_min r hr⟩, ⟨?_, hk_spec.2⟩, fun r hkr _ ↦ ?_⟩
    · rw [hsucc, Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ^ k = 2 ^ r * 2 ^ (k - r) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      rw [hpow, mul_assoc, Nat.mul_div_right _ (Nat.two_pow_pos r)]
      obtain ⟨q, hq⟩ := dvd_pow_self 2 (show k - r ≠ 0 by omega)
      rw [hq, mul_assoc, Nat.mul_mod_right]; rfl
    · rw [hsucc, Nat.testBit_eq_decide_div_mod_eq, Nat.mul_div_right _ (Nat.two_pow_pos k)]
      simp [Nat.add_mod, hdiv_even]
    · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hsucc]
      have hpow : 2 ^ r = 2 ^ k * 2 ^ (r - k) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      rw [hpow, Nat.mul_div_mul_left _ _ (Nat.two_pow_pos k), ← Nat.div_div_eq_div_mul]
      obtain ⟨q, hq⟩ := dvd_pow_self 2 (show r - k ≠ 0 by omega)
      have hdiv_eq : (a / 2 ^ k + 1) / 2 ^ (r - k) = (a / 2 ^ k) / 2 ^ (r - k) := by
        rw [hq, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]; congr 1; omega
      rw [hdiv_eq]
  · rintro ⟨k, hkn, hlow, ⟨hbk, hak⟩, hhigh⟩
    have ha1_lt : a + 1 < 2 ^ n := by
      by_contra hge
      have hmax : a = 2 ^ n - 1 := by omega
      rw [hmax, Nat.testBit_two_pow_sub_one, decide_eq_true hkn] at hak
      exact absurd hak (by decide)
    have hmod : a % 2 ^ k = 2 ^ k - 1 := by
      apply nat_eq_of_testBit_lt (Nat.mod_lt a (Nat.two_pow_pos k))
        (Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos)
      intro r hr
      rw [Nat.testBit_mod_two_pow, decide_eq_true hr, Bool.true_and,
        Nat.testBit_two_pow_sub_one, decide_eq_true hr, (hlow r hr).2]
    have hdiv_even : (a / 2 ^ k) % 2 = 0 := by
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at hak
      have hlt : a / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by decide)
      omega
    have hsucc : a + 1 = 2 ^ k * (a / 2 ^ k + 1) := by
      rw [mul_add, mul_one]
      have := Nat.div_add_mod a (2 ^ k); have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
    apply nat_eq_of_testBit_lt ha1_lt hb
    intro r hr
    by_cases hlt : r < k
    · rw [(hlow r hlt).1, hsucc, Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ^ k = 2 ^ r * 2 ^ (k - r) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      rw [hpow, mul_assoc, Nat.mul_div_right _ (Nat.two_pow_pos r)]
      obtain ⟨q, hq⟩ := dvd_pow_self 2 (show k - r ≠ 0 by omega)
      rw [hq, mul_assoc, Nat.mul_mod_right]; rfl
    · by_cases heq : r = k
      · subst heq
        rw [hbk, hsucc, Nat.testBit_eq_decide_div_mod_eq, Nat.mul_div_right _ (Nat.two_pow_pos r)]
        simp [Nat.add_mod, hdiv_even]
      · have hkr : k < r := by omega
        rw [hhigh r hkr hr, hsucc, Nat.testBit_eq_decide_div_mod_eq,
          Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 2 ^ r = 2 ^ k * 2 ^ (r - k) := by
          rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        rw [hpow, Nat.mul_div_mul_left _ _ (Nat.two_pow_pos k), ← Nat.div_div_eq_div_mul]
        obtain ⟨q, hq⟩ := dvd_pow_self 2 (show r - k ≠ 0 by omega)
        have hdiv_eq : (a / 2 ^ k + 1) / 2 ^ (r - k) = (a / 2 ^ k) / 2 ^ (r - k) := by
          rw [hq, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]; congr 1; omega
        rw [hdiv_eq]

/-! ### Block Structure from Encoding Validity `A` -/

/-- Exact `(n + 2)`-periodic block decomposition forced by `A` and a trailing `#`. -/
theorem block_structure_of_A {n m : ℕ} (hn : 0 < n) (w : List (Fin (m + 3)))
    (hL : 0 < w.length)
    (hA : ∀ i (hi : i < w.length),
      (w[i].val = 2 → 0 < i ∧ 3 ≤ w[i - 1].val) ∧
      (3 ≤ w[i].val → n ≤ i ∧ (∀ k < n, w[i - (k + 1)].val < 2) ∧
        (i = n ∨ w[i - (n + 1)].val = 2)))
    (hEnd : w[w.length - 1].val = 2) :
    ∃ B : ℕ, 0 < B ∧ w.length = B * (n + 2) ∧
      (∀ i (hi : i < w.length),
        (i % (n + 2) < n → w[i].val < 2) ∧
        (i % (n + 2) = n → 3 ≤ w[i].val) ∧
        (i % (n + 2) = n + 1 → w[i].val = 2)) := by
  have hprefix : ∀ pos (hpos : pos < w.length), w[pos].val = 2 →
      ∃ B : ℕ, 0 < B ∧ pos + 1 = B * (n + 2) ∧
        ∀ i (hi : i ≤ pos),
          (i % (n + 2) < n → w[i].val < 2) ∧
          (i % (n + 2) = n → 3 ≤ w[i].val) ∧
          (i % (n + 2) = n + 1 → w[i].val = 2) := by
    intro pos
    induction pos using Nat.strongRecOn with
    | ind pos ih =>
      intro hpos hhash
      obtain ⟨hpos0, htile⟩ := (hA pos hpos).1 hhash
      obtain ⟨hnle, hbits, hprev⟩ := (hA (pos - 1) (by omega)).2 htile
      by_cases hbase : pos - 1 = n
      · refine ⟨1, Nat.one_pos, by omega, fun i hi ↦ ?_⟩
        have hi_lt : i < n + 2 := by omega
        rw [Nat.mod_eq_of_lt hi_lt]
        refine ⟨fun hlt ↦ ?_, fun heq ↦ ?_, fun heq ↦ ?_⟩
        · have hk : pos - 1 - ((pos - 1 - i - 1) + 1) = i := by omega
          simpa only [hk] using hbits (pos - 1 - i - 1) (by omega)
        · have : i = pos - 1 := by omega
          subst this; exact htile
        · have : i = pos := by omega
          subst this; exact hhash
      · have hprevHash : w[pos - 1 - (n + 1)].val = 2 := hprev.resolve_left hbase
        have hprevIdx : pos - 1 - (n + 1) < pos := by omega
        obtain ⟨B', hB'pos, hB'eq, hB'spec⟩ := ih (pos - 1 - (n + 1)) hprevIdx (by omega) hprevHash
        refine ⟨B' + 1, by omega, by rw [Nat.add_mul, Nat.one_mul]; omega, fun i hi ↦ ?_⟩
        by_cases hle : i ≤ pos - 1 - (n + 1)
        · exact hB'spec i hle
        · have hi_eq : i = B' * (n + 2) + (i - B' * (n + 2)) := by omega
          have hrem : i - B' * (n + 2) < n + 2 := by omega
          have hmod : i % (n + 2) = i - B' * (n + 2) := by
            conv_lhs => rw [hi_eq]
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrem]
          rw [hmod]
          refine ⟨fun hlt ↦ ?_, fun heq ↦ ?_, fun heq ↦ ?_⟩
          · have hk : pos - 1 - ((pos - 1 - i - 1) + 1) = i := by omega
            simpa only [hk] using hbits (pos - 1 - i - 1) (by omega)
          · have : i = pos - 1 := by omega
            subst this; exact htile
          · have : i = pos := by omega
            subst this; exact hhash
  obtain ⟨B, hBpos, hBeq, hBspec⟩ := hprefix (w.length - 1) (by omega) hEnd
  exact ⟨B, hBpos, by omega, fun i hi ↦ hBspec i (by omega)⟩

/-- Encode `x < 2^n` as `n` bit symbols (MSB first) in `Fin (m + 3)`. -/
@[expose] def encodeBitsMSB (n m x : ℕ) : List (Fin (m + 3)) :=
  (List.range n).map fun j ↦
    if x.testBit (n - 1 - j) then ⟨1, by omega⟩ else ⟨0, by omega⟩

/-- Length of `encodeBitsMSB`. -/
theorem length_encodeBitsMSB (n m x : ℕ) : (encodeBitsMSB n m x).length = n := by
  simp [encodeBitsMSB]

/-- Element access for `encodeBitsMSB`. -/
theorem getElem_encodeBitsMSB (n m x j : ℕ) (hj : j < n) :
    (encodeBitsMSB n m x)[j]'(by rw [length_encodeBitsMSB]; exact hj) =
      if x.testBit (n - 1 - j) then ⟨1, by omega⟩ else ⟨0, by omega⟩ := by
  simp [encodeBitsMSB]


/-- Characterization of vector `A` at the last position of any non-empty word. -/
theorem tilingToBRASP_A_iff (inst : ExpTilingInstance)
    (hvalid : 0 < inst.n ∧ inst.finalTile ∈ inst.tiles)
    (w : List (Fin (tilingToBRASP inst).alphSize)) (hL : 0 < w.length) :
    let P := tilingToBRASP inst
    let n := inst.n; let m := inst.tiles.length
    let val (r pos : ℕ) : Bool := ((P.evalVecs w).getD r []).getD pos false
    val (idxA m n) (w.length - 1) = true ↔
      ∀ i (hi : i < w.length),
        (w[i].val = 2 → 0 < i ∧ 3 ≤ w[i - 1].val) ∧
        (3 ≤ w[i].val → n ≤ i ∧ (∀ k < n, w[i - (k + 1)].val < 2) ∧
          (i = n ∨ w[i - (n + 1)].val = 2)) := by
  intro P n m val
  have hn_eq : n = inst.n := rfl
  have hm_eq : m = inst.tiles.length := rfl
  have hP_eq : P = ⟨inst.tiles.length + 3, tilingBRASPOps inst,
      idxY inst.tiles.length inst.n, .last⟩ := tilingToBRASP_of_valid inst hvalid.1 hvalid.2
  have hWF : P.WellFormed := wellFormed_tilingToBRASP inst
  have hnPos : 0 < n := hvalid.1
  have hP_alph : P.alphSize = m + 3 := by rw [hP_eq]
  have hP_ops : P.ops = tilingBRASPOps inst := by rw [hP_eq]
  have hP_opsLen : P.ops.length = 3 * n + m + 17 := by rw [hP_ops, length_tilingBRASPOps]
  have hOpAt : ∀ (k : ℕ) (hk : k < 3 * n + m + 17),
      P.ops[k]'(by omega) = (tilingBRASPOps inst)[k]'(by rw [length_tilingBRASPOps]; omega) := by
    intro k hk; simp [hP_ops]
  have hQ : ∀ (a i : ℕ) (ha : a < m + 3) (hi : i < w.length),
      val a i = decide (w[i].val = a) := fun a i ha hi ↦
    getD_evalVecs_init P w (by omega) hi
  have hQTile : ∀ (i : ℕ) (hi : i < w.length),
      (qTileExprI m).eval (fun r ↦ val r i) = true ↔ 3 ≤ w[i].val := by
    intro i hi
    rw [eval_qTileExprI_eq_true]
    constructor
    · rintro ⟨idx, hidx, hval⟩
      rw [hQ (3 + idx) i (by omega) hi, decide_eq_true_eq] at hval
      omega
    · intro hge
      have hlt : w[i].val < m + 3 := by rw [← hP_alph]; exact w[i].isLt
      refine ⟨w[i].val - 3, by omega, ?_⟩
      rw [hQ (3 + (w[i].val - 3)) i (by omega) hi, decide_eq_true_eq]
      omega
  have hAT : ∀ (i : ℕ) (hi : i < w.length),
      val (idxAT m) i = true ↔ 0 < i ∧ 3 ≤ w[i - 1].val := by
    intro i hi
    have hop : P.ops[0]'(by omega) =
        .attn .strictFuture .rightmost .top (qTileExprJ m) .bot := by
      rw [hOpAt _ (by omega)]; exact tilingBRASPOps_getElem_AT inst
    have hidx : idxAT m = P.alphSize + 0 := by rw [hP_alph]
    rw [hidx]
    by_cases hi0 : i = 0
    · subst hi0
      have hv := getD_evalVecs_strictFuture_rightmost P hWF w (by omega) hi hop
        (fun j hj ↦ by omega)
      change ((P.evalVecs w).getD (P.alphSize + 0) []).getD 0 false = true ↔ _
      rw [hv]; simp
    · have hv := getD_evalVecs_strictFuture_rightmost_some P hWF w (by omega) hi hop
        (j := i - 1) (by omega) rfl (fun j' hj'1 hj'2 ↦ by omega)
      change ((P.evalVecs w).getD (P.alphSize + 0) []).getD i false = true ↔ _
      rw [hv, eval_qTileExprJ_eq_true]
      constructor
      · rintro ⟨idx, hidx', hval⟩
        rw [getD_evalVecs_init P w (by omega) (by omega), decide_eq_true_eq] at hval
        exact ⟨by omega, by omega⟩
      · rintro ⟨_, hge⟩
        have hlt : w[i - 1].val < m + 3 := by rw [← hP_alph]; exact w[i - 1].isLt
        refine ⟨w[i - 1].val - 3, by omega, ?_⟩
        rw [getD_evalVecs_init P w (by omega) (by omega), decide_eq_true_eq]
        omega
  have hAC : ∀ k (hk : k < n) i (hi : i < w.length),
      val (idxAC m k) i = true ↔ k + 1 ≤ i ∧ w[i - (k + 1)].val < 2 := by
    intro k
    induction k with
    | zero =>
      intro hk i hi
      have hop : P.ops[1 + 0]'(by omega) =
          .attn .strictFuture .rightmost .top (.or (.varJ 0) (.varJ 1)) .bot := by
        rw [hOpAt _ (by omega)]; simpa using tilingBRASPOps_getElem_AC inst hk
      have hidx : idxAC m 0 = P.alphSize + (1 + 0) := by rw [hP_alph]
      rw [hidx]
      by_cases hi0 : i = 0
      · subst hi0
        have hv := getD_evalVecs_strictFuture_rightmost P hWF w (by omega) hi hop
          (fun j hj ↦ by omega)
        change ((P.evalVecs w).getD (P.alphSize + (1 + 0)) []).getD 0 false = true ↔ _
        rw [hv]; simp
      · have hv := getD_evalVecs_strictFuture_rightmost_some P hWF w (by omega) hi hop
          (j := i - 1) (by omega) rfl (fun j' hj'1 hj'2 ↦ by omega)
        change ((P.evalVecs w).getD (P.alphSize + (1 + 0)) []).getD i false = true ↔ _
        rw [hv]; simp only [PairBoolExpr.eval_or, PairBoolExpr.eval_varJ, Bool.or_eq_true]
        rw [getD_evalVecs_init P w (by omega) (by omega),
          getD_evalVecs_init P w (by omega) (by omega)]
        simp only [decide_eq_true_eq, Nat.zero_add]; omega
    | succ k ih =>
      intro hk i hi
      have hop : P.ops[1 + (k + 1)]'(by omega) =
          .attn .strictFuture .rightmost .top (.varJ (idxAC m k)) .bot := by
        rw [hOpAt _ (by omega)]; simpa using tilingBRASPOps_getElem_AC inst hk
      have hidx : idxAC m (k + 1) = P.alphSize + (1 + (k + 1)) := by
        rw [hP_alph]; change m + 3 + 1 + (k + 1) = m + 3 + (1 + (k + 1)); omega
      rw [hidx]
      by_cases hi0 : i = 0
      · subst hi0
        have hv := getD_evalVecs_strictFuture_rightmost P hWF w (by omega) hi hop
          (fun j hj ↦ by omega)
        change ((P.evalVecs w).getD (P.alphSize + (1 + (k + 1))) []).getD 0 false = true ↔ _
        rw [hv]; simp
      · have hv := getD_evalVecs_strictFuture_rightmost_some P hWF w (by omega) hi hop
          (j := i - 1) (by omega) rfl (fun j' hj'1 hj'2 ↦ by omega)
        change ((P.evalVecs w).getD (P.alphSize + (1 + (k + 1))) []).getD i false = true ↔ _
        rw [hv]; change val (idxAC m k) (i - 1) = true ↔ _
        rw [ih (by omega) (i - 1) (by omega)]
        have hsub : i - 1 - (k + 1) = i - (k + 1 + 1) := by omega
        simp only [hsub]; omega
  have hAH : ∀ k (hk : k < n + 1) i (hi : i < w.length),
      val (idxAH m n k) i = true ↔ (i ≤ k ∨ w[i - (k + 1)].val = 2) := by
    intro k
    induction k with
    | zero =>
      intro hk i hi
      have hop : P.ops[1 + n + 0]'(by omega) =
          .attn .strictFuture .rightmost .top (.varJ 2) .top := by
        rw [hOpAt _ (by omega)]; simpa using tilingBRASPOps_getElem_AH inst hk
      have hidx : idxAH m n 0 = P.alphSize + (1 + n + 0) := by
        rw [hP_alph]; change m + 3 + 1 + n + 0 = m + 3 + (1 + n + 0); omega
      rw [hidx]
      by_cases hi0 : i = 0
      · subst hi0
        have hv := getD_evalVecs_strictFuture_rightmost P hWF w (by omega) hi hop
          (fun j hj ↦ by omega)
        change ((P.evalVecs w).getD (P.alphSize + (1 + n + 0)) []).getD 0 false = true ↔ _
        rw [hv]; simp
      · have hv := getD_evalVecs_strictFuture_rightmost_some P hWF w (by omega) hi hop
          (j := i - 1) (by omega) rfl (fun j' hj'1 hj'2 ↦ by omega)
        change ((P.evalVecs w).getD (P.alphSize + (1 + n + 0)) []).getD i false = true ↔ _
        rw [hv]; simp only [PairBoolExpr.eval_varJ]
        rw [getD_evalVecs_init P w (by omega) (by omega), decide_eq_true_eq]
        simp only [Nat.zero_add]; omega
    | succ k ih =>
      intro hk i hi
      have hop : P.ops[1 + n + (k + 1)]'(by omega) =
          .attn .strictFuture .rightmost .top (.varJ (idxAH m n k)) .top := by
        rw [hOpAt _ (by omega)]; simpa using tilingBRASPOps_getElem_AH inst hk
      have hidx : idxAH m n (k + 1) = P.alphSize + (1 + n + (k + 1)) := by
        rw [hP_alph]; change m + 3 + 1 + n + (k + 1) = m + 3 + (1 + n + (k + 1)); omega
      rw [hidx]
      by_cases hi0 : i = 0
      · subst hi0
        have hv := getD_evalVecs_strictFuture_rightmost P hWF w (by omega) hi hop
          (fun j hj ↦ by omega)
        change ((P.evalVecs w).getD (P.alphSize + (1 + n + (k + 1))) []).getD 0 false = true ↔ _
        rw [hv]; simp
      · have hv := getD_evalVecs_strictFuture_rightmost_some P hWF w (by omega) hi hop
          (j := i - 1) (by omega) rfl (fun j' hj'1 hj'2 ↦ by omega)
        change ((P.evalVecs w).getD (P.alphSize + (1 + n + (k + 1))) []).getD i false = true ↔ _
        rw [hv]; change val (idxAH m n k) (i - 1) = true ↔ _
        rw [ih (by omega) (i - 1) (by omega)]
        have hsub : i - 1 - (k + 1) = i - (k + 1 + 1) := by omega
        simp only [hsub]; omega
  have hAenc : ∀ i (hi : i < w.length),
      val (idxAenc m n) i = true ↔
        (w[i].val = 2 → 0 < i ∧ 3 ≤ w[i - 1].val) ∧
        (3 ≤ w[i].val → n ≤ i ∧ (∀ k < n, w[i - (k + 1)].val < 2) ∧
          (i = n ∨ w[i - (n + 1)].val = 2)) := by
    intro i hi
    have hop : P.ops[2 * n + 2]'(by omega) = braspOpAenc m n := by
      rw [hOpAt _ (by omega)]; exact tilingBRASPOps_getElem_Aenc inst
    have hidx : idxAenc m n = P.alphSize + (2 * n + 2) := by
      rw [hP_alph]; change m + 3 + 2 * n + 2 = m + 3 + (2 * n + 2); omega
    rw [hidx]
    change ((P.evalVecs w).getD (P.alphSize + (2 * n + 2)) []).getD i false = true ↔ _
    rw [getD_evalVecs_poswise P hWF w (by omega) hi hop]
    simp only [BoolExpr.eval_and, BoolExpr.eval_var, Bool.and_eq_true, BoolExpr.eval_imp,
      BoolExpr.eval_bigAnd, List.mem_map, List.mem_range]
    change (val 2 i = true → val (idxAT m) i = true) ∧
      ((qTileExprI m).eval (fun r ↦ val r i) = true →
        (∀ e, (∃ k < n, BoolExpr.var (idxAC m k) = e) → e.eval (fun r ↦ val r i) = true) ∧
        val (idxAH m n n) i = true) ↔ _
    simp only [hQ 2 i (by omega) hi, decide_eq_true_eq, hAT i hi, hQTile i hi,
      hAH n (by omega) i hi]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun hge ↦ ?_⟩
      obtain ⟨hcs, hah⟩ := h2 hge
      have hkn : n ≤ i := by
        have := hcs (.var (idxAC m (n - 1))) ⟨n - 1, by omega, rfl⟩
        exact ((hAC (n - 1) (by omega) i hi).mp this).1 |> fun h ↦ by omega
      refine ⟨hkn, fun k hk ↦ ?_, by omega⟩
      have := hcs (.var (idxAC m k)) ⟨k, hk, rfl⟩
      exact ((hAC k hk i hi).mp this).2
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun hge ↦ ?_⟩
      obtain ⟨hni, hbits, hhash⟩ := h2 hge
      refine ⟨fun e he ↦ ?_, hhash.elim (fun h ↦ Or.inl h.le) Or.inr⟩
      obtain ⟨k, hk, rfl⟩ := he
      exact (hAC k hk i hi).mpr ⟨by omega, hbits k hk⟩
  have hopA : P.ops[2 * n + 3]'(by omega) = braspOpA m n := by
    rw [hOpAt _ (by omega)]; exact tilingBRASPOps_getElem_A inst
  have hidxA : idxA m n = P.alphSize + (2 * n + 3) := by
    rw [hP_alph]; change m + 3 + 2 * n + 3 = m + 3 + (2 * n + 3); omega
  rw [hidxA]
  change ((P.evalVecs w).getD (P.alphSize + (2 * n + 3)) []).getD (w.length - 1) false = true ↔ _
  rw [getD_evalVecs_all_past_true_iff P hWF w (by omega) (by omega) hopA
    (q := fun j ↦ val (idxAenc m n) j) (fun _ _ ↦ rfl) rfl]
  constructor
  · intro hall i hi; exact (hAenc i hi).mp (hall i (by omega))
  · intro hall j hj; exact (hAenc j (by omega)).mpr (hall j (by omega))
-- Helper: on any block-structured word `w` (`B > 0` blocks of length `n + 2`), evaluate

/-- Exact evaluation of `C`, `B`, `C_ok`, `F`, and helper expression predicates on any
block-structured word `w` for `tilingToBRASP inst`. -/
theorem tilingToBRASP_block_CF (inst : ExpTilingInstance)
    (hvalid : 0 < inst.n ∧ inst.finalTile ∈ inst.tiles)
    (w : List (Fin (tilingToBRASP inst).alphSize)) (B : ℕ) (hB : 0 < B)
    (hwLen : w.length = B * (inst.n + 2))
    (hBlk : ∀ i (hi : i < w.length),
      (i % (inst.n + 2) < inst.n → w[i].val < 2) ∧
      (i % (inst.n + 2) = inst.n → 3 ≤ w[i].val) ∧
      (i % (inst.n + 2) = inst.n + 1 → w[i].val = 2)) :
    let P := tilingToBRASP inst
    let n := inst.n; let T := inst.tiles; let m := T.length
    let val (r pos : ℕ) : Bool := ((P.evalVecs w).getD r []).getD pos false
    let hashPos (b : ℕ) : ℕ := b * (n + 2) + (n + 1)
    let tilePos (b : ℕ) : ℕ := b * (n + 2) + n
    let blkNum (b : ℕ) : ℕ := bitsVal n fun k ↦
      decide ((w.getD (b * (n + 2) + (n - 1 - k)) ⟨0, (wellFormed_tilingToBRASP inst).1⟩).val = 1)
    let blkTileIdx (b : ℕ) : ℕ :=
      (w.getD (tilePos b) ⟨0, (wellFormed_tilingToBRASP inst).1⟩).val - 3
    (∀ b < B, ∀ k < n,
      val (idxC m n k) (hashPos b) = (blkNum b).testBit k) ∧
    (∀ b < B, ∀ idx < m,
      val (idxB m n idx) (hashPos b) = decide (blkTileIdx b = idx)) ∧
    (val (idxCok m n) (hashPos (B - 1)) = true ↔ ∀ b < B, blkNum b = b % 2 ^ n) ∧
    (val (idxF m n) (hashPos (B - 1)) = true ↔
      (∃ hlt : blkTileIdx (B - 1) < m, T[blkTileIdx (B - 1)]'hlt = inst.finalTile) ∧
      blkNum (B - 1) = 2 ^ n - 1) ∧
    (∀ b < B, (allZeroExprI m n).eval (fun r ↦ val r (hashPos b)) = true ↔ blkNum b = 0) ∧
    (∀ b < B,
      (allOneExprI m n).eval (fun r ↦ val r (hashPos b)) = true ↔ blkNum b = 2 ^ n - 1) ∧
    (∀ b₁, ∀ b₂ < B,
      (allZeroExprJ m n).eval (fun r ↦ val r (hashPos b₁)) (fun r ↦ val r (hashPos b₂)) = true ↔
        blkNum b₂ = 0) ∧
    (∀ b₁ < B, ∀ b₂,
      (anyOneExprI m n).eval (fun r ↦ val r (hashPos b₁)) (fun r ↦ val r (hashPos b₂)) = true ↔
        blkNum b₁ ≠ 0) ∧
    (∀ b₁ < B, ∀ b₂ < B,
      (eqCounterExpr m n).eval (fun r ↦ val r (hashPos b₁)) (fun r ↦ val r (hashPos b₂)) = true ↔
        blkNum b₁ = blkNum b₂) ∧
    (∀ (p : WangTile → Bool), ∀ b < B,
      (tilePropExprI m n T p).eval (fun r ↦ val r (hashPos b)) = true ↔
        p (T.getD (blkTileIdx b) ⟨0, 0, 0, 0⟩) = true) ∧
    (∀ (p : WangTile → Bool), ∀ b₁ < B, ∀ b₂,
      (tilePropPairI m n T p).eval (fun r ↦ val r (hashPos b₁)) (fun r ↦ val r (hashPos b₂)) =
        true ↔ p (T.getD (blkTileIdx b₁) ⟨0, 0, 0, 0⟩) = true) ∧
    (∀ (p : WangTile → Bool) b₁, ∀ b₂ < B,
      (tilePropPairJ m n T p).eval (fun r ↦ val r (hashPos b₁)) (fun r ↦ val r (hashPos b₂)) =
        true ↔ p (T.getD (blkTileIdx b₂) ⟨0, 0, 0, 0⟩) = true) ∧
    (∀ (p : WangTile → WangTile → Bool), ∀ b₁ < B, ∀ b₂ < B,
      (tileMatchExpr m n T p).eval (fun r ↦ val r (hashPos b₁)) (fun r ↦ val r (hashPos b₂)) =
        true ↔ p (T.getD (blkTileIdx b₁) ⟨0, 0, 0, 0⟩)
          (T.getD (blkTileIdx b₂) ⟨0, 0, 0, 0⟩) = true) ∧
    (∀ b < B, ∀ j < hashPos b,
      val 2 j = true ↔ ∃ b' < b, j = hashPos b') := by
  intro P n T m val hashPos tilePos blkNum blkTileIdx
  have hn_eq : n = inst.n := rfl
  have hT_eq : T = inst.tiles := rfl
  have hm_eq : m = inst.tiles.length := rfl
  have hmPos : 0 < m := List.length_pos_of_mem hvalid.2
  rw [← hn_eq] at hwLen hBlk
  have hval_def : ∀ r pos, ((P.evalVecs w).getD r []).getD pos false = val r pos := fun _ _ ↦ rfl
  have hP_eq : P = ⟨inst.tiles.length + 3, tilingBRASPOps inst,
      idxY inst.tiles.length inst.n, .last⟩ := tilingToBRASP_of_valid inst hvalid.1 hvalid.2
  have hWF : P.WellFormed := wellFormed_tilingToBRASP inst
  have hnPos : 0 < n := hvalid.1
  have h2nPos : 0 < 2 ^ n := Nat.two_pow_pos n
  have h2nGe2 : 2 ≤ 2 ^ n :=
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hnPos
  have hP_alph : P.alphSize = m + 3 := by rw [hP_eq]
  have hP_ops : P.ops = tilingBRASPOps inst := by rw [hP_eq]
  have hP_opsLen : P.ops.length = 3 * n + m + 17 := by rw [hP_ops, length_tilingBRASPOps]
  have hOpAt : ∀ (k : ℕ) (hk : k < 3 * n + m + 17),
      P.ops[k]'(by omega) = (tilingBRASPOps inst)[k]'(by rw [length_tilingBRASPOps]; omega) := by
    intro k hk; simp [hP_ops]
  have hL : 0 < w.length := by rw [hwLen]; exact Nat.mul_pos hB (by omega)
  have hHashLt : ∀ b < B, hashPos b < w.length := fun b hb ↦ by
    dsimp only [hashPos]; rw [hwLen]
    have : (b + 1) * (n + 2) ≤ B * (n + 2) := Nat.mul_le_mul_right _ hb
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hTileLt : ∀ b < B, tilePos b < w.length := fun b hb ↦ by
    have := hHashLt b hb; dsimp only [hashPos, tilePos] at this ⊢; omega
  have hHashEq : ∀ b (hb : b < B), (w[hashPos b]'(hHashLt b hb)).val = 2 := fun b hb ↦ by
    apply (hBlk (hashPos b) (hHashLt b hb)).2.2
    dsimp only [hashPos]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hTileGe : ∀ b (hb : b < B), 3 ≤ (w[tilePos b]'(hTileLt b hb)).val := fun b hb ↦ by
    apply (hBlk (tilePos b) (hTileLt b hb)).2.1
    dsimp only [tilePos]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hTileIdxLt : ∀ b < B, blkTileIdx b < m := fun b hb ↦ by
    dsimp only [blkTileIdx]
    rw [getD_eq_getElem _ _ (hTileLt b hb)]
    have hlt : (w[tilePos b]'(hTileLt b hb)).val < m + 3 := by
      rw [← hP_alph]; exact (w[tilePos b]'(hTileLt b hb)).isLt
    omega
  have hBitLt : ∀ b (hb : b < B) r (hr : r < n), (w[b * (n + 2) + r]'(by
      have := hTileLt b hb; dsimp only [tilePos] at this; omega)).val < 2 := fun b hb r hr ↦ by
    apply (hBlk (b * (n + 2) + r) (by
      have := hTileLt b hb; dsimp only [tilePos] at this; omega)).1
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]; exact hr
  have hHashIff : ∀ i (hi : i < w.length), w[i].val = 2 ↔ i % (n + 2) = n + 1 := by
    intro i hi
    constructor
    · intro h2
      have hmod : i % (n + 2) < n + 2 := Nat.mod_lt _ (by omega)
      by_contra hne
      rcases lt_or_eq_of_le (show i % (n + 2) ≤ n by omega) with hlt | heq
      · have := (hBlk i hi).1 hlt; omega
      · have := (hBlk i hi).2.1 heq; omega
    · exact (hBlk i hi).2.2
  have hTileIff : ∀ i (hi : i < w.length), 3 ≤ w[i].val ↔ i % (n + 2) = n := by
    intro i hi
    constructor
    · intro h3
      have hmod : i % (n + 2) < n + 2 := Nat.mod_lt _ (by omega)
      by_contra hne
      by_cases hlt : i % (n + 2) < n
      · have := (hBlk i hi).1 hlt; omega
      · have h2 := (hBlk i hi).2.2 (by omega); omega
    · exact (hBlk i hi).2.1
  have hBitIff : ∀ i (hi : i < w.length), w[i].val < 2 ↔ i % (n + 2) < n := by
    intro i hi
    constructor
    · intro hlt
      by_contra hge
      have hmod : i % (n + 2) < n + 2 := Nat.mod_lt _ (by omega)
      by_cases heq : i % (n + 2) = n
      · have := (hBlk i hi).2.1 heq; omega
      · have := (hBlk i hi).2.2 (by omega); omega
    · exact (hBlk i hi).1
  have hQ : ∀ (a i : ℕ) (ha : a < m + 3) (hi : i < w.length),
      val a i = decide (w[i].val = a) := fun a i ha hi ↦
    getD_evalVecs_init P w (by omega) hi
  -- 1. Evaluate `C(k)` at bit positions and then at `hashPos b`.
  have hC_in_bits : ∀ k (hk : k < n) b (hb : b < B) j (hj : k + 1 ≤ j) (hjn : j < n),
      val (idxC m n k) (b * (n + 2) + j) =
        decide ((w.getD (b * (n + 2) + (j - (k + 1))) ⟨0, hWF.1⟩).val = 1) := by
    intro k
    induction k with
    | zero =>
      intro hk b hb j hj hjn
      have hop : P.ops[2 * n + 4 + 0]'(by omega) =
          .attn .strictFuture .rightmost (.or (.varJ 0) (.varJ 1)) (.varJ 1) .bot := by
        rw [hOpAt _ (by omega)]; simpa using tilingBRASPOps_getElem_C inst hk
      have hidx : idxC m n 0 = P.alphSize + (2 * n + 4 + 0) := by
        rw [hP_alph]; change m + 3 + 2 * n + 4 + 0 = m + 3 + (2 * n + 4 + 0); omega
      rw [hidx]
      have hi : b * (n + 2) + j < w.length := by
        have := hTileLt b hb; dsimp only [tilePos] at this; omega
      have hprevBit : (w[b * (n + 2) + (j - 1)]'(by omega)).val < 2 :=
        hBitLt b hb (j - 1) (by omega)
      have hv := getD_evalVecs_strictFuture_rightmost_some P hWF w (by omega) hi hop
        (j := b * (n + 2) + (j - 1)) (by omega)
        (by
          simp only [PairBoolExpr.eval_or, PairBoolExpr.eval_varJ, Bool.or_eq_true]
          rw [getD_evalVecs_init P w (by omega) (by omega),
            getD_evalVecs_init P w (by omega) (by omega)]
          simp only [decide_eq_true_eq]; omega)
        (fun j' hj'1 hj'2 ↦ by omega)
      change ((P.evalVecs w).getD (P.alphSize + (2 * n + 4 + 0)) []).getD
        (b * (n + 2) + j) false = _
      rw [hv]; simp only [PairBoolExpr.eval_varJ]
      rw [getD_evalVecs_init P w (by omega) (by omega), getD_eq_getElem _ _ (by omega)]
    | succ k ih =>
      intro hk b hb j hj hjn
      have hop : P.ops[2 * n + 4 + (k + 1)]'(by omega) =
          .attn .strictFuture .rightmost (.or (.varJ 0) (.varJ 1))
            (.varJ (idxC m n k)) .bot := by
        rw [hOpAt _ (by omega)]; simpa using tilingBRASPOps_getElem_C inst hk
      have hidx : idxC m n (k + 1) = P.alphSize + (2 * n + 4 + (k + 1)) := by
        rw [hP_alph]; change m + 3 + 2 * n + 4 + (k + 1) = m + 3 + (2 * n + 4 + (k + 1)); omega
      rw [hidx]
      have hi : b * (n + 2) + j < w.length := by
        have := hTileLt b hb; dsimp only [tilePos] at this; omega
      have hprevBit : (w[b * (n + 2) + (j - 1)]'(by omega)).val < 2 :=
        hBitLt b hb (j - 1) (by omega)
      have hv := getD_evalVecs_strictFuture_rightmost_some P hWF w (by omega) hi hop
        (j := b * (n + 2) + (j - 1)) (by omega)
        (by
          simp only [PairBoolExpr.eval_or, PairBoolExpr.eval_varJ, Bool.or_eq_true]
          rw [getD_evalVecs_init P w (by omega) (by omega),
            getD_evalVecs_init P w (by omega) (by omega)]
          simp only [decide_eq_true_eq]; omega)
        (fun j' hj'1 hj'2 ↦ by omega)
      change ((P.evalVecs w).getD (P.alphSize + (2 * n + 4 + (k + 1))) []).getD
        (b * (n + 2) + j) false = _
      rw [hv]; simp only [PairBoolExpr.eval_varJ]
      change val (idxC m n k) (b * (n + 2) + (j - 1)) = _
      rw [ih (by omega) b hb (j - 1) (by omega) (by omega)]
      have hsub : j - 1 - (k + 1) = j - (k + 1 + 1) := by omega
      rw [hsub]
  have hC_hash : ∀ b (hb : b < B) k (hk : k < n),
      val (idxC m n k) (hashPos b) = (blkNum b).testBit k := by
    intro b hb k hk
    rw [testBit_bitsVal n _ hk]
    have hi := hHashLt b hb
    have hBitPosLt : b * (n + 2) + (n - 1) < w.length := by
      have := hTileLt b hb; dsimp only [tilePos] at this; omega
    have hlastBit : (w[b * (n + 2) + (n - 1)]'hBitPosLt).val < 2 :=
      hBitLt b hb (n - 1) (by omega)
    have hTileNotBit : ∀ j', b * (n + 2) + (n - 1) < j' → j' < hashPos b →
        (PairBoolExpr.or (.varJ 0) (.varJ 1)).eval
          (fun r ↦ val r (hashPos b)) (fun r ↦ val r j') = false := by
      intro j' h1 h2
      have hj'eq : j' = tilePos b := by dsimp only [hashPos, tilePos] at h2 ⊢; omega
      subst hj'eq
      have hge := hTileGe b hb
      simp only [PairBoolExpr.eval_or, PairBoolExpr.eval_varJ, Bool.or_eq_false_iff]
      rw [hQ 0 (tilePos b) (by omega) (hTileLt b hb),
        hQ 1 (tilePos b) (by omega) (hTileLt b hb)]
      exact ⟨decide_eq_false (by omega), decide_eq_false (by omega)⟩
    cases k with
    | zero =>
      have hop : P.ops[2 * n + 4 + 0]'(by omega) =
          .attn .strictFuture .rightmost (.or (.varJ 0) (.varJ 1)) (.varJ 1) .bot := by
        rw [hOpAt _ (by omega)]; simpa using tilingBRASPOps_getElem_C inst hk
      have hidx : idxC m n 0 = P.alphSize + (2 * n + 4 + 0) := by
        rw [hP_alph]; change m + 3 + 2 * n + 4 + 0 = m + 3 + (2 * n + 4 + 0); omega
      rw [hidx]
      have hv := getD_evalVecs_strictFuture_rightmost_some P hWF w (by omega) hi hop
        (j := b * (n + 2) + (n - 1)) (by dsimp only [hashPos]; omega)
        (by
          simp only [PairBoolExpr.eval_or, PairBoolExpr.eval_varJ, Bool.or_eq_true]
          rw [getD_evalVecs_init P w (by omega) (by omega),
            getD_evalVecs_init P w (by omega) (by omega)]
          simp only [decide_eq_true_eq]; omega)
        hTileNotBit
      change ((P.evalVecs w).getD (P.alphSize + (2 * n + 4 + 0)) []).getD (hashPos b) false = _
      rw [hv]; simp only [PairBoolExpr.eval_varJ]
      rw [getD_evalVecs_init P w (by omega) (by omega), getD_eq_getElem _ _ (by omega)]
      simp
    | succ k =>
      have hop : P.ops[2 * n + 4 + (k + 1)]'(by omega) =
          .attn .strictFuture .rightmost (.or (.varJ 0) (.varJ 1))
            (.varJ (idxC m n k)) .bot := by
        rw [hOpAt _ (by omega)]; simpa using tilingBRASPOps_getElem_C inst hk
      have hidx : idxC m n (k + 1) = P.alphSize + (2 * n + 4 + (k + 1)) := by
        rw [hP_alph]; change m + 3 + 2 * n + 4 + (k + 1) = m + 3 + (2 * n + 4 + (k + 1)); omega
      rw [hidx]
      have hv := getD_evalVecs_strictFuture_rightmost_some P hWF w (by omega) hi hop
        (j := b * (n + 2) + (n - 1)) (by dsimp only [hashPos]; omega)
        (by
          simp only [PairBoolExpr.eval_or, PairBoolExpr.eval_varJ, Bool.or_eq_true]
          rw [getD_evalVecs_init P w (by omega) (by omega),
            getD_evalVecs_init P w (by omega) (by omega)]
          simp only [decide_eq_true_eq]; omega)
        hTileNotBit
      change ((P.evalVecs w).getD (P.alphSize + (2 * n + 4 + (k + 1))) []).getD
        (hashPos b) false = _
      rw [hv]; simp only [PairBoolExpr.eval_varJ]
      change val (idxC m n k) (b * (n + 2) + (n - 1)) = _
      exact hC_in_bits k (by omega) b hb (n - 1) (by omega) (by omega)
  -- 2. Evaluate `B(idx)` at `hashPos b`.
  have hB_hash : ∀ b (hb : b < B) idx (hidx : idx < m),
      val (idxB m n idx) (hashPos b) = decide (blkTileIdx b = idx) := by
    intro b hb idx hidx
    have hop : P.ops[3 * n + 7 + idx]'(by omega) =
        .attn .strictFuture .rightmost (qTileExprJ m) (.varJ (3 + idx)) .bot := by
      rw [hOpAt _ (by omega)]; exact tilingBRASPOps_getElem_B inst hidx
    have hidxEq : idxB m n idx = P.alphSize + (3 * n + 7 + idx) := by
      rw [hP_alph]; change m + 3 + 3 * n + 7 + idx = m + 3 + (3 * n + 7 + idx); omega
    rw [hidxEq]
    have hScoreTile : (qTileExprJ m).eval (fun r ↦ val r (hashPos b))
        (fun r ↦ val r (tilePos b)) = true := by
      rw [eval_qTileExprJ_eq_true]
      refine ⟨blkTileIdx b, hTileIdxLt b hb, ?_⟩
      rw [hQ (3 + blkTileIdx b) (tilePos b) (by have := hTileIdxLt b hb; omega) (hTileLt b hb),
        decide_eq_true_eq]
      dsimp only [blkTileIdx]; rw [getD_eq_getElem _ _ (hTileLt b hb)]
      have := hTileGe b hb; omega
    have hv := getD_evalVecs_strictFuture_rightmost_some P hWF w (by omega) (hHashLt b hb) hop
      (j := tilePos b) (by dsimp only [hashPos, tilePos]; omega) hScoreTile
      (fun j' h1 h2 ↦ by dsimp only [hashPos, tilePos] at h1 h2; omega)
    change ((P.evalVecs w).getD (P.alphSize + (3 * n + 7 + idx)) []).getD (hashPos b) false = _
    rw [hv]; simp only [PairBoolExpr.eval_varJ]
    rw [getD_evalVecs_init P w (by omega) (hTileLt b hb)]
    have := hTileGe b hb
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
    dsimp only [blkTileIdx]; rw [getD_eq_getElem _ _ (hTileLt b hb)]; omega
  -- Helper lemmas for `allZero`, `allOne`, `anyOne`, `eqCounter`, `tileProp`, `tileMatch`.
  have hAllZeroI : ∀ b (hb : b < B),
      (allZeroExprI m n).eval (fun r ↦ val r (hashPos b)) = true ↔ blkNum b = 0 := by
    intro b hb
    rw [eval_allZeroExprI_eq_true]
    constructor
    · intro h
      apply nat_eq_of_testBit_lt (bitsVal_lt_two_pow n _) h2nPos
      intro k hk; rw [← hC_hash b hb k hk, h k hk, Nat.zero_testBit]
    · intro h k hk; rw [hC_hash b hb k hk, h, Nat.zero_testBit]
  have hAllOneI : ∀ b (hb : b < B),
      (allOneExprI m n).eval (fun r ↦ val r (hashPos b)) = true ↔ blkNum b = 2 ^ n - 1 := by
    intro b hb
    rw [eval_allOneExprI_eq_true]
    constructor
    · intro h
      apply nat_eq_of_testBit_lt (bitsVal_lt_two_pow n _) (Nat.sub_lt h2nPos Nat.one_pos)
      intro k hk; rw [← hC_hash b hb k hk, h k hk, Nat.testBit_two_pow_sub_one, decide_eq_true hk]
    · intro h k hk; rw [hC_hash b hb k hk, h, Nat.testBit_two_pow_sub_one, decide_eq_true hk]
  have hAllZeroJ : ∀ b₁ b₂ (hb₂ : b₂ < B),
      (allZeroExprJ m n).eval (fun r ↦ val r (hashPos b₁)) (fun r ↦ val r (hashPos b₂)) =
        true ↔ blkNum b₂ = 0 := by
    intro b₁ b₂ hb₂
    rw [eval_allZeroExprJ_eq_true]
    constructor
    · intro h
      apply nat_eq_of_testBit_lt (bitsVal_lt_two_pow n _) h2nPos
      intro k hk; rw [← hC_hash b₂ hb₂ k hk, h k hk, Nat.zero_testBit]
    · intro h k hk; rw [hC_hash b₂ hb₂ k hk, h, Nat.zero_testBit]
  have hAnyOneI : ∀ b₁ (hb₁ : b₁ < B) b₂,
      (anyOneExprI m n).eval (fun r ↦ val r (hashPos b₁)) (fun r ↦ val r (hashPos b₂)) =
        true ↔ blkNum b₁ ≠ 0 := by
    intro b₁ hb₁ b₂
    rw [eval_anyOneExprI_eq_true]
    constructor
    · rintro ⟨k, hk, hbit⟩ h0; rw [hC_hash b₁ hb₁ k hk, h0, Nat.zero_testBit] at hbit; simp at hbit
    · intro hne
      by_contra hall; push Not at hall
      apply hne
      apply nat_eq_of_testBit_lt (bitsVal_lt_two_pow n _) h2nPos
      intro k hk
      rw [← hC_hash b₁ hb₁ k hk, Bool.eq_false_iff.mpr (hall k hk), Nat.zero_testBit]
  have hEqCounter : ∀ b₁ (hb₁ : b₁ < B) b₂ (hb₂ : b₂ < B),
      (eqCounterExpr m n).eval (fun r ↦ val r (hashPos b₁)) (fun r ↦ val r (hashPos b₂)) =
        true ↔ blkNum b₁ = blkNum b₂ := by
    intro b₁ hb₁ b₂ hb₂
    rw [eval_eqCounterExpr_eq_true]
    constructor
    · intro h
      apply nat_eq_of_testBit_lt (bitsVal_lt_two_pow n _) (bitsVal_lt_two_pow n _)
      intro k hk; rw [← hC_hash b₁ hb₁ k hk, ← hC_hash b₂ hb₂ k hk]; exact h k hk
    · intro h k hk; rw [hC_hash b₁ hb₁ k hk, hC_hash b₂ hb₂ k hk, h]
  have hTilePropI : ∀ (p : WangTile → Bool) b (hb : b < B),
      (tilePropExprI m n T p).eval (fun r ↦ val r (hashPos b)) = true ↔
        p (T.getD (blkTileIdx b) ⟨0, 0, 0, 0⟩) = true := by
    intro p b hb
    rw [eval_tilePropExprI_eq_true]
    have hlt := hTileIdxLt b hb
    rw [getD_eq_getElem _ _ hlt]
    constructor
    · rintro ⟨idx, hidx, hp, hval⟩
      rw [hB_hash b hb idx hidx, decide_eq_true_eq] at hval
      subst hval; exact hp
    · intro hp
      exact ⟨blkTileIdx b, hlt, hp, by simp [hB_hash b hb (blkTileIdx b) hlt]⟩
  have hTilePropPI : ∀ (p : WangTile → Bool) b₁ (hb₁ : b₁ < B) b₂,
      (tilePropPairI m n T p).eval (fun r ↦ val r (hashPos b₁)) (fun r ↦ val r (hashPos b₂)) =
        true ↔ p (T.getD (blkTileIdx b₁) ⟨0, 0, 0, 0⟩) = true := by
    intro p b₁ hb₁ b₂
    rw [eval_tilePropPairI_eq_true]
    have hlt := hTileIdxLt b₁ hb₁; rw [getD_eq_getElem _ _ hlt]
    constructor
    · rintro ⟨idx, hidx, hp, hval⟩
      rw [hB_hash b₁ hb₁ idx hidx, decide_eq_true_eq] at hval
      subst hval; exact hp
    · intro hp
      exact ⟨blkTileIdx b₁, hlt, hp, by simp [hB_hash b₁ hb₁ (blkTileIdx b₁) hlt]⟩
  have hTilePropPJ : ∀ (p : WangTile → Bool) b₁ b₂ (hb₂ : b₂ < B),
      (tilePropPairJ m n T p).eval (fun r ↦ val r (hashPos b₁)) (fun r ↦ val r (hashPos b₂)) =
        true ↔ p (T.getD (blkTileIdx b₂) ⟨0, 0, 0, 0⟩) = true := by
    intro p b₁ b₂ hb₂
    rw [eval_tilePropPairJ_eq_true]
    have hlt := hTileIdxLt b₂ hb₂; rw [getD_eq_getElem _ _ hlt]
    constructor
    · rintro ⟨idx, hidx, hp, hval⟩
      rw [hB_hash b₂ hb₂ idx hidx, decide_eq_true_eq] at hval
      subst hval; exact hp
    · intro hp
      exact ⟨blkTileIdx b₂, hlt, hp, by simp [hB_hash b₂ hb₂ (blkTileIdx b₂) hlt]⟩
  have hTileMatch : ∀ (p : WangTile → WangTile → Bool) b₁ (hb₁ : b₁ < B) b₂ (hb₂ : b₂ < B),
      (tileMatchExpr m n T p).eval (fun r ↦ val r (hashPos b₁)) (fun r ↦ val r (hashPos b₂)) =
        true ↔ p (T.getD (blkTileIdx b₁) ⟨0, 0, 0, 0⟩)
          (T.getD (blkTileIdx b₂) ⟨0, 0, 0, 0⟩) = true := by
    intro p b₁ hb₁ b₂ hb₂
    rw [eval_tileMatchExpr_eq_true]
    have hlt₁ := hTileIdxLt b₁ hb₁; have hlt₂ := hTileIdxLt b₂ hb₂
    rw [getD_eq_getElem _ _ hlt₁, getD_eq_getElem _ _ hlt₂]
    constructor
    · rintro ⟨idx₁, hidx₁, idx₂, hidx₂, hp, h1, h2⟩
      rw [hB_hash b₁ hb₁ idx₁ hidx₁, decide_eq_true_eq] at h1
      rw [hB_hash b₂ hb₂ idx₂ hidx₂, decide_eq_true_eq] at h2
      subst h1; subst h2; exact hp
    · intro hp
      exact ⟨blkTileIdx b₁, hlt₁, blkTileIdx b₂, hlt₂, hp,
        by simp [hB_hash b₁ hb₁ (blkTileIdx b₁) hlt₁],
        by simp [hB_hash b₂ hb₂ (blkTileIdx b₂) hlt₂]⟩
  -- Helper: strict-past `#` positions before `hashPos b` are precisely `hashPos b'` for `b' < b`.
  have hHashBefore : ∀ (b : ℕ) (hb : b < B) (j : ℕ) (hj : j < hashPos b),
      val 2 j = true ↔ ∃ b' < b, j = hashPos b' := by
    intro b hb j hj
    have hjl : j < w.length := lt_trans hj (hHashLt b hb)
    rw [hQ 2 j (by omega) hjl, decide_eq_true_eq, hHashIff j hjl]
    constructor
    · intro hmod
      refine ⟨j / (n + 2), ?_, ?_⟩
      · dsimp only [hashPos] at hj
        have hdiv := Nat.div_add_mod j (n + 2)
        rw [hmod] at hdiv
        have hlt : (n + 2) * (j / (n + 2)) < (n + 2) * b := by
          rw [mul_comm (n + 2) b]; omega
        exact Nat.lt_of_mul_lt_mul_left hlt
      · dsimp only [hashPos]
        have hdiv := Nat.div_add_mod j (n + 2); rw [hmod] at hdiv; rw [mul_comm]; omega
    · rintro ⟨b', _, rfl⟩
      dsimp only [hashPos]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  -- 3. Evaluate `C_+`, `C_{1→0}`, and `C_ok`.
  have hCplus_hash : ∀ b (hb : b < B),
      val (idxCplus m n) (hashPos b) = true ↔
        ∃ hpos : 0 < b, blkNum (b - 1) + 1 = blkNum b := by
    intro b hb
    have hop : P.ops[3 * n + 4]'(by omega) = braspOpCplus m n := by
      rw [hOpAt _ (by omega)]; exact tilingBRASPOps_getElem_Cchk inst (o := 0) (by decide)
    have hidx : idxCplus m n = P.alphSize + (3 * n + 4) := by
      rw [hP_alph]; change m + 3 + 3 * n + 4 = m + 3 + (3 * n + 4); omega
    rw [hidx]
    cases b with
    | zero =>
      have hv := getD_evalVecs_strictFuture_rightmost P hWF w (by omega) (hHashLt 0 hb) hop
        (fun j hj ↦ by
          simp only [PairBoolExpr.eval_varJ]
          rw [Bool.eq_false_iff]; intro ht
          obtain ⟨b', hb', _⟩ := (hHashBefore 0 hb j hj).mp ht; omega)
      change ((P.evalVecs w).getD (P.alphSize + (3 * n + 4)) []).getD (hashPos 0) false = true
        ↔ _
      rw [hv]; simp
    | succ b' =>
      have hv := getD_evalVecs_strictFuture_rightmost_some P hWF w (by omega)
        (hHashLt (b' + 1) hb) hop (j := hashPos b')
        (by dsimp only [hashPos]; rw [Nat.add_mul, Nat.one_mul]; omega)
        (by
          simp only [PairBoolExpr.eval_varJ]
          exact (hHashBefore (b' + 1) hb (hashPos b')
            (by dsimp only [hashPos]; rw [Nat.add_mul, Nat.one_mul]; omega)).mpr
            ⟨b', Nat.lt_succ_self b', rfl⟩)
        (fun j' h1 h2 ↦ by
          simp only [PairBoolExpr.eval_varJ]
          rw [Bool.eq_false_iff]; intro ht
          obtain ⟨b'', hb'', rfl⟩ := (hHashBefore (b' + 1) hb j' h2).mp ht
          have hle : b'' * (n + 2) ≤ b' * (n + 2) := Nat.mul_le_mul_right _ (by omega)
          dsimp only [hashPos] at h1; omega)
      change ((P.evalVecs w).getD (P.alphSize + (3 * n + 4)) []).getD
        (hashPos (b' + 1)) false = true ↔ _
      rw [hv]
      simp only [Nat.succ_pos, Nat.add_sub_cancel, exists_true_left]
      rw [succ_bits_iff (bitsVal_lt_two_pow n _) (bitsVal_lt_two_pow n _)]
      rw [eval_incCounterExpr_eq_true]
      simp only [hval_def]
      constructor
      · rintro ⟨k, hkn, hlow, hmid, hhigh⟩
        refine ⟨k, hkn, fun r hr ↦ ?_, ?_, fun r hkr hrn ↦ ?_⟩
        · have h := hlow r hr
          rwa [hC_hash (b' + 1) hb r (by omega), hC_hash b' (by omega) r (by omega)] at h
        · rwa [hC_hash (b' + 1) hb k hkn, hC_hash b' (by omega) k hkn] at hmid
        · have h := hhigh (r - (k + 1)) (by omega)
          have heq : k + 1 + (r - (k + 1)) = r := by omega
          rw [heq, hC_hash (b' + 1) hb r hrn, hC_hash b' (by omega) r hrn] at h; exact h
      · rintro ⟨k, hkn, hlow, hmid, hhigh⟩
        refine ⟨k, hkn, fun r hr ↦ ?_, ?_, fun d hd ↦ ?_⟩
        · rw [hC_hash (b' + 1) hb r (by omega), hC_hash b' (by omega) r (by omega)]
          exact hlow r hr
        · rw [hC_hash (b' + 1) hb k hkn, hC_hash b' (by omega) k hkn]; exact hmid
        · rw [hC_hash (b' + 1) hb (k + 1 + d) (by omega),
            hC_hash b' (by omega) (k + 1 + d) (by omega)]
          exact hhigh (k + 1 + d) (by omega) (by omega)
  have hCwrap_hash : ∀ b (hb : b < B),
      val (idxCwrap m n) (hashPos b) = true ↔
        (b = 0 ∧ blkNum 0 = 0) ∨ (0 < b ∧ blkNum (b - 1) = 2 ^ n - 1 ∧ blkNum b = 0) := by
    intro b hb
    have hop : P.ops[3 * n + 5]'(by omega) = braspOpCwrap m n := by
      rw [hOpAt _ (by omega)]; exact tilingBRASPOps_getElem_Cchk inst (o := 1) (by decide)
    have hidx : idxCwrap m n = P.alphSize + (3 * n + 5) := by
      rw [hP_alph]; change m + 3 + 3 * n + 5 = m + 3 + (3 * n + 5); omega
    rw [hidx]
    cases b with
    | zero =>
      have hv := getD_evalVecs_strictFuture_rightmost P hWF w (by omega) (hHashLt 0 hb) hop
        (fun j hj ↦ by
          simp only [PairBoolExpr.eval_varJ]
          rw [Bool.eq_false_iff]; intro ht
          obtain ⟨b', hb', _⟩ := (hHashBefore 0 hb j hj).mp ht; omega)
      change ((P.evalVecs w).getD (P.alphSize + (3 * n + 5)) []).getD (hashPos 0) false = true
        ↔ _
      rw [hv, hAllZeroI 0 hb]; simp
    | succ b' =>
      have hv := getD_evalVecs_strictFuture_rightmost_some P hWF w (by omega)
        (hHashLt (b' + 1) hb) hop (j := hashPos b')
        (by dsimp only [hashPos]; rw [Nat.add_mul, Nat.one_mul]; omega)
        (by
          simp only [PairBoolExpr.eval_varJ]
          exact (hHashBefore (b' + 1) hb (hashPos b')
            (by dsimp only [hashPos]; rw [Nat.add_mul, Nat.one_mul]; omega)).mpr
            ⟨b', Nat.lt_succ_self b', rfl⟩)
        (fun j' h1 h2 ↦ by
          simp only [PairBoolExpr.eval_varJ]
          rw [Bool.eq_false_iff]; intro ht
          obtain ⟨b'', hb'', rfl⟩ := (hHashBefore (b' + 1) hb j' h2).mp ht
          have hle : b'' * (n + 2) ≤ b' * (n + 2) := Nat.mul_le_mul_right _ (by omega)
          dsimp only [hashPos] at h1; omega)
      change ((P.evalVecs w).getD (P.alphSize + (3 * n + 5)) []).getD
        (hashPos (b' + 1)) false = true ↔ _
      rw [hv]
      simp only [Nat.succ_ne_zero, false_and, Nat.succ_pos, Nat.add_sub_cancel, true_and,
        false_or]
      rw [eval_wrapCounterExpr_eq_true]
      simp only [hval_def]
      constructor
      · intro h
        refine ⟨nat_eq_of_testBit_lt (bitsVal_lt_two_pow n _) (Nat.sub_lt h2nPos Nat.one_pos)
            (fun k hk ↦ ?_),
          nat_eq_of_testBit_lt (bitsVal_lt_two_pow n _) h2nPos (fun k hk ↦ ?_)⟩
        · rw [← hC_hash b' (by omega) k hk, (h k hk).2, Nat.testBit_two_pow_sub_one,
            decide_eq_true hk]
        · rw [← hC_hash (b' + 1) hb k hk, (h k hk).1, Nat.zero_testBit]
      · rintro ⟨h1, h2⟩ k hk
        rw [hC_hash (b' + 1) hb k hk, hC_hash b' (by omega) k hk, h1, h2,
          Nat.testBit_two_pow_sub_one, decide_eq_true hk, Nat.zero_testBit]
        exact ⟨rfl, rfl⟩
  have hCok_last : val (idxCok m n) (hashPos (B - 1)) = true ↔
      ∀ b < B, blkNum b = b % 2 ^ n := by
    have hop : P.ops[3 * n + 6]'(by omega) = braspOpCok m n := by
      rw [hOpAt _ (by omega)]; exact tilingBRASPOps_getElem_Cchk inst (o := 2) (by decide)
    have hidx : idxCok m n = P.alphSize + (3 * n + 6) := by
      rw [hP_alph]; change m + 3 + 3 * n + 6 = m + 3 + (3 * n + 6); omega
    rw [hidx]
    change ((P.evalVecs w).getD (P.alphSize + (3 * n + 6)) []).getD
      (hashPos (B - 1)) false = true ↔ _
    rw [getD_evalVecs_all_past_iff P hWF w (by omega) (hHashLt (B - 1) (by omega)) hop
      (p := fun j ↦ val 2 j)
      (q := fun j ↦ val (idxCwrap m n) j || val (idxCplus m n) j)
      (qi := val (idxCwrap m n) (hashPos (B - 1)) || val (idxCplus m n) (hashPos (B - 1)))
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) rfl]
    have hstep_iff : ∀ b (hb : b < B),
        (val (idxCwrap m n) (hashPos b) || val (idxCplus m n) (hashPos b)) = true ↔
          (b = 0 ∧ blkNum 0 = 0) ∨
          (0 < b ∧ ((blkNum (b - 1) = 2 ^ n - 1 ∧ blkNum b = 0) ∨
            blkNum (b - 1) + 1 = blkNum b)) := by
      intro b hb
      simp only [Bool.or_eq_true, hCwrap_hash b hb, hCplus_hash b hb]
      constructor
      · rintro (h | ⟨hp, he⟩)
        · rcases h with h0 | ⟨hp, h1, h2⟩
          · exact Or.inl h0
          · exact Or.inr ⟨hp, Or.inl ⟨h1, h2⟩⟩
        · exact Or.inr ⟨hp, Or.inr he⟩
      · rintro (h0 | ⟨hp, h1 | h2⟩)
        · exact Or.inl (Or.inl h0)
        · exact Or.inl (Or.inr ⟨hp, h1⟩)
        · exact Or.inr ⟨hp, h2⟩
    constructor
    · rintro ⟨hlast, hprev⟩ b hb
      induction b with
      | zero =>
        have h0 : (val (idxCwrap m n) (hashPos 0) || val (idxCplus m n) (hashPos 0)) = true := by
          by_cases hB1 : B = 1
          · subst hB1; simpa using hlast
          · exact hprev (hashPos 0)
              (by
                dsimp only [hashPos]; have : 0 < B - 1 := by omega
                have := Nat.mul_le_mul_right (n + 2) this; omega)
              ((hHashBefore (B - 1) (by omega) (hashPos 0)
                (by
                  dsimp only [hashPos]; have : 1 ≤ B - 1 := by omega
                  have := Nat.mul_le_mul_right (n + 2) this; omega)).mpr ⟨0, by omega, rfl⟩)
        rcases (hstep_iff 0 hb).mp h0 with ⟨_, hz⟩ | ⟨hpos, _⟩
        · simp [hz]
        · omega
      | succ b' ih =>
        have hcur : (val (idxCwrap m n) (hashPos (b' + 1)) ||
            val (idxCplus m n) (hashPos (b' + 1))) = true := by
          by_cases heq : b' + 1 = B - 1
          · rw [heq]; exact hlast
          · exact hprev (hashPos (b' + 1))
              (by dsimp only [hashPos]
                  have := Nat.mul_lt_mul_of_pos_right (show b' + 1 < B - 1 by omega)
                    (show 0 < n + 2 by omega); omega)
              ((hHashBefore (B - 1) (by omega) (hashPos (b' + 1))
                (by dsimp only [hashPos]
                    have := Nat.mul_lt_mul_of_pos_right (show b' + 1 < B - 1 by omega)
                      (show 0 < n + 2 by omega); omega)).mpr ⟨b' + 1, by omega, rfl⟩)
        have hprevVal := ih (by omega)
        rcases (hstep_iff (b' + 1) hb).mp hcur with ⟨h0, _⟩ | ⟨_, ⟨hmax, hz⟩ | hinc⟩
        · omega
        · simp only [Nat.add_sub_cancel] at hmax
          rw [hprevVal] at hmax
          have hmod : (b' + 1) % 2 ^ n = 0 := by
            have := Nat.div_add_mod b' (2 ^ n)
            have : b' + 1 = 2 ^ n * (b' / 2 ^ n + 1) := by rw [mul_add, mul_one]; omega
            rw [this, Nat.mul_mod_right]
          rw [hz, hmod]
        · simp only [Nat.add_sub_cancel] at hinc
          rw [hprevVal] at hinc
          have hlt : blkNum (b' + 1) < 2 ^ n := bitsVal_lt_two_pow n _
          have hmod : (b' + 1) % 2 ^ n = b' % 2 ^ n + 1 := by
            rw [Nat.add_mod, show 1 % 2 ^ n = 1 from Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)]
          rw [hmod, ← hinc]
    · intro hall
      have hgood : ∀ b (hb : b < B),
          (val (idxCwrap m n) (hashPos b) || val (idxCplus m n) (hashPos b)) = true := by
        intro b hb
        rw [hstep_iff b hb]
        cases b with
        | zero => exact Or.inl ⟨rfl, by simpa using hall 0 hb⟩
        | succ b' =>
          right; refine ⟨Nat.succ_pos _, ?_⟩
          simp only [Nat.add_sub_cancel]
          rw [hall b' (by omega), hall (b' + 1) hb]
          have hlt : b' % 2 ^ n < 2 ^ n := Nat.mod_lt _ h2nPos
          by_cases hmax : b' % 2 ^ n = 2 ^ n - 1
          · left; refine ⟨hmax, ?_⟩
            have := Nat.div_add_mod b' (2 ^ n)
            have : b' + 1 = 2 ^ n * (b' / 2 ^ n + 1) := by rw [mul_add, mul_one]; omega
            rw [this, Nat.mul_mod_right]
          · right
            rw [Nat.add_mod, show 1 % 2 ^ n = 1 from Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (show b' % 2 ^ n + 1 < 2 ^ n by omega)]
      refine ⟨hgood (B - 1) (by omega), fun j hj hj2 ↦ ?_⟩
      obtain ⟨b', hb', rfl⟩ := (hHashBefore (B - 1) (by omega) j hj).mp hj2
      exact hgood b' (by omega)
  -- 4. Evaluate `F` at `hashPos (B - 1)`.
  have hF_last : val (idxF m n) (hashPos (B - 1)) = true ↔
      (∃ hlt : blkTileIdx (B - 1) < m, T[blkTileIdx (B - 1)]'hlt = inst.finalTile) ∧
      blkNum (B - 1) = 2 ^ n - 1 := by
    have hop : P.ops[3 * n + 7 + m]'(by omega) = braspOpF inst := by
      rw [hOpAt _ (by omega)]; exact tilingBRASPOps_getElem_tail inst (o := 0) (by decide)
    have hidx : idxF m n = P.alphSize + (3 * n + 7 + m) := by
      rw [hP_alph]; change m + 3 + 3 * n + 7 + m = m + 3 + (3 * n + 7 + m); omega
    rw [hidx]
    change ((P.evalVecs w).getD (P.alphSize + (3 * n + 7 + m)) []).getD
      (hashPos (B - 1)) false = true ↔ _
    rw [getD_evalVecs_poswise P hWF w (by omega) (hHashLt (B - 1) (by omega)) hop]
    have hmT : T.length = m := rfl
    simp only [BoolExpr.eval_and, BoolExpr.eval_var, Bool.and_eq_true, hval_def, ← hn_eq,
      ← hT_eq, hmT,
      hQ 2 (hashPos (B - 1)) (by omega) (hHashLt (B - 1) (by omega)),
      hHashEq (B - 1) (by omega), decide_true, true_and,
      hTilePropI _ (B - 1) (by omega), decide_eq_true_eq, hAllOneI (B - 1) (by omega)]
    have hlt := hTileIdxLt (B - 1) (by omega)
    rw [getD_eq_getElem _ _ hlt]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨hlt, h1⟩, h2⟩, fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
  -- 5. Evaluate `E` and `M` assuming `blkNum b = b % 2^n` and `2^n ∣ B`.
  exact ⟨hC_hash, hB_hash, hCok_last, hF_last, hAllZeroI, hAllOneI, hAllZeroJ, hAnyOneI,
    hEqCounter, hTilePropI, hTilePropPI, hTilePropPJ, hTileMatch, hHashBefore⟩

end Papers.arxiv_2510_19315
