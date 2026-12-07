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

public import Papers.arxiv_2510_19315.BRASPBlockEval
public import Papers.arxiv_2510_19315.ExpTilingHardness

/-!
# EXPSPACE-Hardness of B-RASP Non-Emptiness

This module proves Proposition 6 (`prop:hardness`) of `arXiv:2510.19315v3`:
- `hasExpTiling_iff_tilingToBRASP_nonempty`: exact equivalence between `HasExpTiling inst` and
  non-emptiness of `tilingToBRASP inst`.
- `braspNonEmpty_expspaceHard`: `BRASPNonEmpty` is `EXPSPACE`-hard under polynomial-time
  many-one reductions.
-/

public section

namespace Papers.arxiv_2510_19315

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

private theorem tilingToBRASP_block_EM (inst : ExpTilingInstance)
    (hvalid : 0 < inst.n ∧ inst.finalTile ∈ inst.tiles)
    (w : List (Fin (tilingToBRASP inst).alphSize)) (B : ℕ) (hB : 0 < B)
    (hwLen : w.length = B * (inst.n + 2))
    (hBlk : ∀ i (hi : i < w.length),
      (i % (inst.n + 2) < inst.n → w[i].val < 2) ∧
      (i % (inst.n + 2) = inst.n → 3 ≤ w[i].val) ∧
      (i % (inst.n + 2) = inst.n + 1 → w[i].val = 2))
    (hNum : ∀ b < B,
      bitsVal inst.n (fun k ↦
        decide ((w.getD (b * (inst.n + 2) + (inst.n - 1 - k))
          ⟨0, (wellFormed_tilingToBRASP inst).1⟩).val = 1)) = b % 2 ^ inst.n)
    (hDiv : B % 2 ^ inst.n = 0) :
    let P := tilingToBRASP inst
    let n := inst.n; let T := inst.tiles; let m := T.length
    let val (r pos : ℕ) : Bool := ((P.evalVecs w).getD r []).getD pos false
    let hashPos (b : ℕ) : ℕ := b * (n + 2) + (n + 1)
    let blkTileIdx (b : ℕ) : ℕ :=
      (w.getD (b * (n + 2) + n) ⟨0, (wellFormed_tilingToBRASP inst).1⟩).val - 3
    (val (idxE m n) (hashPos (B - 1)) = true ↔
      (∀ c < 2 ^ n, (T.getD (blkTileIdx c) ⟨0, 0, 0, 0⟩).bottom = 0) ∧
      (∀ c < 2 ^ n, (T.getD (blkTileIdx (B - 2 ^ n + c)) ⟨0, 0, 0, 0⟩).top = 0) ∧
      (∀ r < B / 2 ^ n, (T.getD (blkTileIdx (r * 2 ^ n)) ⟨0, 0, 0, 0⟩).left = 0) ∧
      (∀ r < B / 2 ^ n,
        (T.getD (blkTileIdx (r * 2 ^ n + (2 ^ n - 1))) ⟨0, 0, 0, 0⟩).right = 0)) ∧
    (val (idxM m n) (hashPos (B - 1)) = true ↔
      (∀ r c, r + 1 < B / 2 ^ n → c < 2 ^ n →
        (T.getD (blkTileIdx ((r + 1) * 2 ^ n + c)) ⟨0, 0, 0, 0⟩).bottom =
          (T.getD (blkTileIdx (r * 2 ^ n + c)) ⟨0, 0, 0, 0⟩).top) ∧
      (∀ r c, r < B / 2 ^ n → c + 1 < 2 ^ n →
        (T.getD (blkTileIdx (r * 2 ^ n + (c + 1))) ⟨0, 0, 0, 0⟩).left =
          (T.getD (blkTileIdx (r * 2 ^ n + c)) ⟨0, 0, 0, 0⟩).right)) := by
  intro P n T m val hashPos blkTileIdx
  have hn_eq : n = inst.n := rfl
  have hT_eq : T = inst.tiles := rfl
  have hm_eq : m = inst.tiles.length := rfl
  rw [← hn_eq] at hwLen hBlk hNum hDiv
  have hval_def : ∀ r pos, ((P.evalVecs w).getD r []).getD pos false = val r pos := fun _ _ ↦ rfl
  let blkNum (b : ℕ) : ℕ := bitsVal n fun k ↦
    decide ((w.getD (b * (n + 2) + (n - 1 - k)) ⟨0, (wellFormed_tilingToBRASP inst).1⟩).val = 1)
  have hNum' : ∀ b < B, blkNum b = b % 2 ^ n := hNum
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
  obtain ⟨_, _, _, _, hAllZeroI, hAllOneI, hAllZeroJ, hAnyOneI,
    hEqCounter, hTilePropI, hTilePropPI, hTilePropPJ, hTileMatch, hHashBefore⟩ :=
    tilingToBRASP_block_CF inst hvalid w B hB hwLen hBlk
  have hHashLt : ∀ b < B, hashPos b < w.length := fun b hb ↦ by
    dsimp only [hashPos]; rw [hwLen]
    have : (b + 1) * (n + 2) ≤ B * (n + 2) := Nat.mul_le_mul_right _ hb
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hHashEq : ∀ b (hb : b < B), (w[hashPos b]'(hHashLt b hb)).val = 2 := fun b hb ↦ by
    apply (hBlk (hashPos b) (hHashLt b hb)).2.2
    dsimp only [hashPos]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hQ : ∀ (a i : ℕ) (ha : a < m + 3) (hi : i < w.length),
      val a i = decide (w[i].val = a) := fun a i ha hi ↦ getD_evalVecs_init P w (by omega) hi
  set W := 2 ^ n
  set H := B / W
  have hBW : B = H * W := by
    have := Nat.div_add_mod B W
    rw [hDiv, Nat.add_zero, mul_comm] at this
    exact this.symm
  have hHpos : 0 < H :=
    Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, Nat.zero_mul] at hBW; exact absurd hBW (Nat.ne_of_gt hB)
  -- Rightmost strict-past `#` with equal counter before `hashPos b`.
  have hEqCounterPast : ∀ (r c : ℕ) (hr : r < H) (hc : c < W),
      (r = 0 → ∀ j < hashPos c,
        (PairBoolExpr.and (.varJ 2) (eqCounterExpr m n)).eval
          (fun k ↦ val k (hashPos c)) (fun k ↦ val k j) = false) ∧
      (0 < r →
        (PairBoolExpr.and (.varJ 2) (eqCounterExpr m n)).eval
          (fun k ↦ val k (hashPos (r * W + c)))
          (fun k ↦ val k (hashPos ((r - 1) * W + c))) = true ∧
        ∀ j', hashPos ((r - 1) * W + c) < j' → j' < hashPos (r * W + c) →
          (PairBoolExpr.and (.varJ 2) (eqCounterExpr m n)).eval
            (fun k ↦ val k (hashPos (r * W + c))) (fun k ↦ val k j') = false) := by
    intro r c hr hc
    have hrc_lt : r * W + c < B := by
      rw [hBW]; have : (r + 1) * W ≤ H * W := Nat.mul_le_mul_right W hr
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    constructor
    · rintro rfl j hj
      simp only [PairBoolExpr.eval_and, PairBoolExpr.eval_varJ, Bool.and_eq_false_iff]
      by_cases hj2 : val 2 j = true
      · right
        obtain ⟨b', hb', rfl⟩ := (hHashBefore c (by simpa using hrc_lt) j hj).mp hj2
        rw [Bool.eq_false_iff]; intro heq
        have hEq := (hEqCounter c (by simpa using hrc_lt) b' (by omega)).mp heq
        dsimp only at hEq
        rw [hNum c (by simpa using hrc_lt), hNum b' (by omega),
          Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt (by omega)] at hEq
        omega
      · exact Or.inl (Bool.eq_false_iff.mpr hj2)
    · intro hrPos
      have hprev_lt : (r - 1) * W + c < r * W + c := by
        have : (r - 1) * W + W = r * W := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hrPos]
        omega
      have hprev_hashLt : hashPos ((r - 1) * W + c) < hashPos (r * W + c) := by
        dsimp only [hashPos]
        have := Nat.mul_lt_mul_of_pos_right hprev_lt (show 0 < n + 2 by omega)
        omega
      refine ⟨?_, fun j' h1 h2 ↦ ?_⟩
      · simp only [PairBoolExpr.eval_and, PairBoolExpr.eval_varJ, Bool.and_eq_true]
        refine ⟨(hHashBefore (r * W + c) hrc_lt (hashPos ((r - 1) * W + c)) hprev_hashLt).mpr
            ⟨(r - 1) * W + c, hprev_lt, rfl⟩,
          (hEqCounter (r * W + c) hrc_lt ((r - 1) * W + c) (by omega)).mpr ?_⟩
        dsimp only
        rw [hNum _ hrc_lt, hNum _ (by omega), Nat.mul_add_mod_self_right,
          Nat.mul_add_mod_self_right]
      · simp only [PairBoolExpr.eval_and, PairBoolExpr.eval_varJ, Bool.and_eq_false_iff]
        by_cases hj2 : val 2 j' = true
        · right
          obtain ⟨b', hb', rfl⟩ := (hHashBefore (r * W + c) hrc_lt j' h2).mp hj2
          have hb'_gt : (r - 1) * W + c < b' := by
            dsimp only [hashPos] at h1; rw [← hn_eq] at h1
            by_contra hle; push Not at hle
            have := Nat.mul_le_mul_right (n + 2) hle; omega
          rw [Bool.eq_false_iff]; intro heq
          have hEq := (hEqCounter (r * W + c) hrc_lt b' (by omega)).mp heq
          dsimp only at hEq
          rw [hNum _ hrc_lt, hNum b' (by omega), Nat.mul_add_mod_self_right,
            Nat.mod_eq_of_lt hc] at hEq
          have hdiv := Nat.div_add_mod b' W
          rw [← hEq, mul_comm W (b' / W)] at hdiv
          have hq1 : r - 1 < b' / W := by
            by_contra hle; push Not at hle
            have := Nat.mul_le_mul_right W hle; omega
          have hq2 : b' / W < r := by
            by_contra hge; push Not at hge
            have := Nat.mul_le_mul_right W hge; omega
          omega
        · exact Or.inl (Bool.eq_false_iff.mpr hj2)
  -- Evaluate `E_bot`, `E_left`, `E_right` at every `hashPos (r * W + c)`.
  have hEbot_at : ∀ r c (hr : r < H) (hc : c < W),
      val (idxEbot m n) (hashPos (r * W + c)) = true ↔
        (r = 0 → (T.getD (blkTileIdx c) ⟨0, 0, 0, 0⟩).bottom = 0) := by
    intro r c hr hc
    have hrc_lt : r * W + c < B := by
      rw [hBW]; have : (r + 1) * W ≤ H * W := Nat.mul_le_mul_right W hr
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have hop : P.ops[3 * n + 8 + m]'(by omega) = braspOpEbot inst := by
      rw [hOpAt _ (by omega)]
      have ht := tilingBRASPOps_getElem_tail inst (o := 1) (by decide)
      simpa [show 3 * n + 8 + m = 3 * inst.n + 7 + inst.tiles.length + 1 by omega] using ht
    have hidx : idxEbot m n = P.alphSize + (3 * n + 8 + m) := by
      rw [hP_alph]; change m + 3 + 3 * n + 8 + m = m + 3 + (3 * n + 8 + m); omega
    rw [hidx]
    cases r with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, true_imp_iff]
      have hv := getD_evalVecs_strictFuture_rightmost P hWF w (by omega)
        (hHashLt c (by simpa using hrc_lt)) hop ((hEqCounterPast 0 c hr hc).1 rfl)
      change ((P.evalVecs w).getD (P.alphSize + (3 * n + 8 + m)) []).getD
        (hashPos c) false = true ↔ _
      rw [hv, hTilePropI _ c (by simpa using hrc_lt), decide_eq_true_eq]
    | succ r' =>
      have hprev := (hEqCounterPast (r' + 1) c hr hc).2 (Nat.succ_pos _)
      simp only [Nat.add_sub_cancel] at hprev
      have hv := getD_evalVecs_strictFuture_rightmost_some P hWF w (by omega)
        (hHashLt ((r' + 1) * W + c) hrc_lt) hop (j := hashPos (r' * W + c))
        (by dsimp only [hashPos]; have : r' * W + c < (r' + 1) * W + c := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            have := Nat.mul_lt_mul_of_pos_right this (show 0 < n + 2 by omega); omega)
        hprev.1 hprev.2
      change ((P.evalVecs w).getD (P.alphSize + (3 * n + 8 + m)) []).getD
        (hashPos ((r' + 1) * W + c)) false = true ↔ _
      rw [hv]; simp
  have hEleft_at : ∀ r c (hr : r < H) (hc : c < W),
      val (idxEleft m n) (hashPos (r * W + c)) = true ↔
        (c = 0 → (T.getD (blkTileIdx (r * W)) ⟨0, 0, 0, 0⟩).left = 0) := by
    intro r c hr hc
    have hrc_lt : r * W + c < B := by
      rw [hBW]; have : (r + 1) * W ≤ H * W := Nat.mul_le_mul_right W hr
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have hop : P.ops[3 * n + 10 + m]'(by omega) = braspOpEleft inst := by
      rw [hOpAt _ (by omega)]
      have ht := tilingBRASPOps_getElem_tail inst (o := 3) (by decide)
      simpa [show 3 * n + 10 + m = 3 * inst.n + 7 + inst.tiles.length + 3 by omega] using ht
    have hidx : idxEleft m n = P.alphSize + (3 * n + 10 + m) := by
      rw [hP_alph]; change m + 3 + 3 * n + 10 + m = m + 3 + (3 * n + 10 + m); omega
    rw [hidx]
    change ((P.evalVecs w).getD (P.alphSize + (3 * n + 10 + m)) []).getD
      (hashPos (r * W + c)) false = true ↔ _
    rw [getD_evalVecs_poswise P hWF w (by omega) (hHashLt (r * W + c) hrc_lt) hop]
    rw [BoolExpr.eval_imp, hAllZeroI (r * W + c) hrc_lt, hTilePropI _ (r * W + c) hrc_lt,
      decide_eq_true_eq]
    dsimp only
    rw [hNum _ hrc_lt, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc]
    constructor
    · intro h hc0; subst hc0; dsimp only [blkTileIdx]; simpa using h rfl
    · intro h hc0; subst hc0; dsimp only [blkTileIdx] at h; simpa using h rfl
  have hEright_at : ∀ r c (hr : r < H) (hc : c < W),
      val (idxEright m n) (hashPos (r * W + c)) = true ↔
        (c = W - 1 → (T.getD (blkTileIdx (r * W + (W - 1))) ⟨0, 0, 0, 0⟩).right = 0) := by
    intro r c hr hc
    have hrc_lt : r * W + c < B := by
      rw [hBW]; have : (r + 1) * W ≤ H * W := Nat.mul_le_mul_right W hr
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have hop : P.ops[3 * n + 11 + m]'(by omega) = braspOpEright inst := by
      rw [hOpAt _ (by omega)]
      have ht := tilingBRASPOps_getElem_tail inst (o := 4) (by decide)
      simpa [show 3 * n + 11 + m = 3 * inst.n + 7 + inst.tiles.length + 4 by omega] using ht
    have hidx : idxEright m n = P.alphSize + (3 * n + 11 + m) := by
      rw [hP_alph]; change m + 3 + 3 * n + 11 + m = m + 3 + (3 * n + 11 + m); omega
    rw [hidx]
    change ((P.evalVecs w).getD (P.alphSize + (3 * n + 11 + m)) []).getD
      (hashPos (r * W + c)) false = true ↔ _
    rw [getD_evalVecs_poswise P hWF w (by omega) (hHashLt (r * W + c) hrc_lt) hop]
    rw [BoolExpr.eval_imp, hAllOneI (r * W + c) hrc_lt, hTilePropI _ (r * W + c) hrc_lt,
      decide_eq_true_eq]
    dsimp only
    rw [hNum _ hrc_lt, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc]
    constructor
    · intro h hcw; subst hcw; exact h rfl
    · intro h hcw; subst hcw; exact h rfl
  -- Evaluate `E_top` at `hashPos (B - 1)`.
  have hEtop_last : val (idxEtop m n) (hashPos (B - 1)) = true ↔
      ∀ c < W, (T.getD (blkTileIdx (B - W + c)) ⟨0, 0, 0, 0⟩).top = 0 := by
    have hB_eq : B - 1 = (H - 1) * W + (W - 1) := by
      have : (H - 1) * W + W = H * W := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hHpos]
      omega
    have hBW_eq : B - W = (H - 1) * W := by
      have : (H - 1) * W + W = H * W := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hHpos]
      omega
    have hop : P.ops[3 * n + 9 + m]'(by omega) = braspOpEtop inst := by
      rw [hOpAt _ (by omega)]
      have ht := tilingBRASPOps_getElem_tail inst (o := 2) (by decide)
      simpa [show 3 * n + 9 + m = 3 * inst.n + 7 + inst.tiles.length + 2 by omega] using ht
    have hidx : idxEtop m n = P.alphSize + (3 * n + 9 + m) := by
      rw [hP_alph]; change m + 3 + 3 * n + 9 + m = m + 3 + (3 * n + 9 + m); omega
    rw [hidx]
    set bStart := B - W
    have hbStart_lt : bStart < B - 1 := by omega
    have hScore : ∀ b' (hb' : b' < B - 1),
        (PairBoolExpr.and (.varJ 2)
          (.or (tilePropPairJ m n T fun t ↦ decide (t.top ≠ 0)) (allZeroExprJ m n))).eval
          (fun r ↦ val r (hashPos (B - 1))) (fun r ↦ val r (hashPos b')) = true ↔
            (T.getD (blkTileIdx b') ⟨0, 0, 0, 0⟩).top ≠ 0 ∨ blkNum b' = 0 := by
      intro b' hb'
      simp only [PairBoolExpr.eval_and, PairBoolExpr.eval_or, PairBoolExpr.eval_varJ,
        Bool.and_eq_true, Bool.or_eq_true]
      rw [hQ 2 (hashPos b') (by omega) (hHashLt b' (by omega)), hHashEq b' (by omega),
        show (decide (2 = 2) = true) = True by decide, true_and,
        hTilePropPJ _ (B - 1) b' (by omega), decide_eq_true_eq,
        hAllZeroJ (B - 1) b' (by omega)]
    by_cases hallMid : ∀ c, 0 < c → c < W - 1 →
        (T.getD (blkTileIdx (bStart + c)) ⟨0, 0, 0, 0⟩).top = 0
    · -- Rightmost match before `hashPos (B - 1)` is `hashPos bStart`!
      have hv := getD_evalVecs_strictFuture_rightmost_some P hWF w (by omega)
        (hHashLt (B - 1) (by omega)) hop (j := hashPos bStart)
        (by dsimp only [hashPos]; have := Nat.mul_lt_mul_of_pos_right hbStart_lt
              (show 0 < n + 2 by omega); omega)
        ((hScore bStart hbStart_lt).mpr (Or.inr (by
          rw [hNum' bStart (by omega), hBW_eq, Nat.mul_mod_left])))
        (fun j' h1 h2 ↦ by
          rw [Bool.eq_false_iff]; intro ht
          have hj2 : val 2 j' = true := by
            simp only [PairBoolExpr.eval_and, PairBoolExpr.eval_varJ, Bool.and_eq_true] at ht
            exact ht.1
          obtain ⟨b', hb', rfl⟩ := (hHashBefore (B - 1) (by omega) j' h2).mp hj2
          have hb'_gt : bStart < b' := by
            dsimp only [hashPos] at h1; rw [← hn_eq] at h1
            by_contra hle; push Not at hle
            have := Nat.mul_le_mul_right (n + 2) hle; omega
          rcases (hScore b' hb').mp ht with hne | hz
          · exact hne (hallMid (b' - bStart) (by omega) (by omega) |> fun h ↦ by
              have heq : bStart + (b' - bStart) = b' := by omega
              rwa [heq] at h)
          · rw [hNum' b' (by omega)] at hz
            have hb'_eq : b' = (H - 1) * W + (b' - bStart) := by omega
            rw [hb'_eq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hz
            omega)
      change ((P.evalVecs w).getD (P.alphSize + (3 * n + 9 + m)) []).getD
        (hashPos (B - 1)) false = true ↔ _
      rw [hv]
      simp only [PairBoolExpr.eval_and, Bool.and_eq_true, hval_def]
      rw [show inst.tiles.length = m from rfl, show inst.n = n from rfl,
        show inst.tiles = T from rfl,
        hTilePropPJ _ (B - 1) bStart (by omega), hTilePropPI _ (B - 1) (by omega) bStart,
        decide_eq_true_eq, decide_eq_true_eq]
      constructor
      · rintro ⟨h0, hlast⟩ c hc
        by_cases hc0 : c = 0
        · subst hc0; simpa [bStart, blkTileIdx] using h0
        · by_cases hcw : c = W - 1
          · subst hcw
            have heq : B - W + (W - 1) = B - 1 := by omega
            rw [heq]; exact hlast
          · exact hallMid c (by omega) (by omega)
      · intro hall
        exact ⟨by simpa [bStart, blkTileIdx] using hall 0 h2nPos,
          by have := hall (W - 1) (by omega)
             have heq : B - W + (W - 1) = B - 1 := by omega
             rw [heq] at this; exact this⟩
    · -- Some `c ∈ (0, W - 1)` has `top ≠ 0`; pick the largest such `c`!
      push Not at hallMid
      classical
      have hfin : (Finset.filter (fun c : Fin (W - 1) ↦
          0 < c.val ∧ (T.getD (blkTileIdx (bStart + c.val)) ⟨0, 0, 0, 0⟩).top ≠ 0)
          Finset.univ).Nonempty := by
        obtain ⟨c, hc0, hcw, hne⟩ := hallMid
        refine ⟨⟨c, hcw⟩, ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hc0, hne⟩
      let S := Finset.filter (fun c : Fin (W - 1) ↦
          0 < c.val ∧ (T.getD (blkTileIdx (bStart + c.val)) ⟨0, 0, 0, 0⟩).top ≠ 0)
          Finset.univ
      let cMax := S.max' hfin
      have hcMem := Finset.max'_mem S hfin
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hcMem
      have hb_lt : bStart + cMax.val < B - 1 := by omega
      have hv := getD_evalVecs_strictFuture_rightmost_some P hWF w (by omega)
        (hHashLt (B - 1) (by omega)) hop (j := hashPos (bStart + cMax.val))
        (by dsimp only [hashPos]; have := Nat.mul_lt_mul_of_pos_right hb_lt
              (show 0 < n + 2 by omega); omega)
        ((hScore (bStart + cMax.val) hb_lt).mpr (Or.inl hcMem.2))
        (fun j' h1 h2 ↦ by
          rw [Bool.eq_false_iff]; intro ht
          have hj2 : val 2 j' = true := by
            simp only [PairBoolExpr.eval_and, PairBoolExpr.eval_varJ, Bool.and_eq_true] at ht
            exact ht.1
          obtain ⟨b', hb', rfl⟩ := (hHashBefore (B - 1) (by omega) j' h2).mp hj2
          have hb'_gt : bStart + cMax.val < b' := by
            dsimp only [hashPos] at h1; rw [← hn_eq] at h1
            by_contra hle; push Not at hle
            have := Nat.mul_le_mul_right (n + 2) hle; omega
          rcases (hScore b' hb').mp ht with hne | hz
          · have hc'lt : b' - bStart < W - 1 := by omega
            have hle : (⟨b' - bStart, hc'lt⟩ : Fin (W - 1)) ≤ cMax :=
              Finset.le_max' S ⟨b' - bStart, hc'lt⟩ (by
                simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
                refine ⟨by omega, ?_⟩
                have heq : bStart + (b' - bStart) = b' := by omega
                rwa [heq])
            exact absurd (show cMax.val < b' - bStart by omega) (not_lt_of_ge hle)
          · rw [hNum' b' (by omega)] at hz
            have hb'_eq : b' = (H - 1) * W + (b' - bStart) := by omega
            rw [hb'_eq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hz
            omega)
      change ((P.evalVecs w).getD (P.alphSize + (3 * n + 9 + m)) []).getD
        (hashPos (B - 1)) false = true ↔ _
      rw [hv]
      simp only [PairBoolExpr.eval_and, Bool.and_eq_true, hval_def]
      rw [show inst.tiles.length = m from rfl, show inst.n = n from rfl,
        show inst.tiles = T from rfl,
        hTilePropPJ _ (B - 1) (bStart + cMax.val) (by omega), decide_eq_true_eq]
      have hnot : ¬ (T.getD (blkTileIdx (bStart + cMax.val)) ⟨0, 0, 0, 0⟩).top = 0 := hcMem.2
      simp only [blkTileIdx] at hnot
      constructor
      · intro ⟨h1, _⟩; exact absurd h1 hnot
      · intro hall; exact absurd (hall cMax.val (by omega)) hcMem.2
  -- Combine into `E` at `hashPos (B - 1)`.
  have hE_last : val (idxE m n) (hashPos (B - 1)) = true ↔
      (∀ c < W, (T.getD (blkTileIdx c) ⟨0, 0, 0, 0⟩).bottom = 0) ∧
      (∀ c < W, (T.getD (blkTileIdx (B - W + c)) ⟨0, 0, 0, 0⟩).top = 0) ∧
      (∀ r < H, (T.getD (blkTileIdx (r * W)) ⟨0, 0, 0, 0⟩).left = 0) ∧
      (∀ r < H, (T.getD (blkTileIdx (r * W + (W - 1))) ⟨0, 0, 0, 0⟩).right = 0) := by
    have hop : P.ops[3 * n + 12 + m]'(by omega) = braspOpE m n := by
      rw [hOpAt _ (by omega)]
      have ht := tilingBRASPOps_getElem_tail inst (o := 5) (by decide)
      simpa [show 3 * n + 12 + m = 3 * inst.n + 7 + inst.tiles.length + 5 by omega] using ht
    have hidx : idxE m n = P.alphSize + (3 * n + 12 + m) := by
      rw [hP_alph]; change m + 3 + 3 * n + 12 + m = m + 3 + (3 * n + 12 + m); omega
    rw [hidx]
    change ((P.evalVecs w).getD (P.alphSize + (3 * n + 12 + m)) []).getD
      (hashPos (B - 1)) false = true ↔ _
    rw [getD_evalVecs_all_past_iff P hWF w (by omega) (hHashLt (B - 1) (by omega)) hop
      (p := fun j ↦ val 2 j)
      (q := fun j ↦ val (idxEbot m n) j && (val (idxEleft m n) j && val (idxEright m n) j))
      (qi := val (idxEbot m n) (hashPos (B - 1)) && (val (idxEtop m n) (hashPos (B - 1)) &&
        (val (idxEleft m n) (hashPos (B - 1)) && val (idxEright m n) (hashPos (B - 1)))))
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) rfl]
    have hB1 : B - 1 = (H - 1) * W + (W - 1) := by
      have : (H - 1) * W + W = H * W := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hHpos]
      omega
    constructor
    · rintro ⟨hlast, hprev⟩
      simp only [Bool.and_eq_true] at hlast
      have hall3 : ∀ r c (hr : r < H) (hc : c < W),
          val (idxEbot m n) (hashPos (r * W + c)) = true ∧
          val (idxEleft m n) (hashPos (r * W + c)) = true ∧
          val (idxEright m n) (hashPos (r * W + c)) = true := by
        intro r c hr hc
        have hrc_lt : r * W + c < B := by
          rw [hBW]; have : (r + 1) * W ≤ H * W := Nat.mul_le_mul_right W hr
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        by_cases heq : r * W + c = B - 1
        · rw [heq]; exact ⟨hlast.1, hlast.2.2.1, hlast.2.2.2⟩
        · have hp := hprev (hashPos (r * W + c))
            (by dsimp only [hashPos]
                have := Nat.mul_lt_mul_of_pos_right (show r * W + c < B - 1 by omega)
                  (show 0 < n + 2 by omega); omega)
            ((hHashBefore (B - 1) (by omega) (hashPos (r * W + c))
              (by dsimp only [hashPos]; rw [← hn_eq]
                  have := Nat.mul_lt_mul_of_pos_right (show r * W + c < B - 1 by omega)
                    (show 0 < n + 2 by omega); omega)).mpr ⟨r * W + c, by omega, rfl⟩)
          simp only [Bool.and_eq_true] at hp; exact ⟨hp.1, hp.2.1, hp.2.2⟩
      refine ⟨fun c hc ↦ (hEbot_at 0 c hHpos hc).mp (hall3 0 c hHpos hc).1 rfl,
        hEtop_last.mp hlast.2.1,
        fun r hr ↦ (hEleft_at r 0 hr h2nPos).mp (hall3 r 0 hr h2nPos).2.1 rfl,
        fun r hr ↦ (hEright_at r (W - 1) hr (by omega)).mp
          (hall3 r (W - 1) hr (by omega)).2.2 rfl⟩
    · rintro ⟨hbot, htop, hleft, hright⟩
      have hall3 : ∀ b (hb : b < B),
          val (idxEbot m n) (hashPos b) = true ∧
          val (idxEleft m n) (hashPos b) = true ∧
          val (idxEright m n) (hashPos b) = true := by
        intro b hb
        set r := b / W; set c := b % W
        have hr : r < H := Nat.div_lt_of_lt_mul (by rwa [mul_comm, ← hBW])
        have hc : c < W := Nat.mod_lt b h2nPos
        have hb_eq : b = r * W + c := by rw [mul_comm]; exact (Nat.div_add_mod b W).symm
        rw [hb_eq]
        exact ⟨(hEbot_at r c hr hc).mpr fun _ ↦ hbot c hc,
          (hEleft_at r c hr hc).mpr fun _ ↦ hleft r hr,
          (hEright_at r c hr hc).mpr fun _ ↦ hright r hr⟩
      refine ⟨?_, fun j hj hj2 ↦ ?_⟩
      · have h3 := hall3 (B - 1) (by omega)
        simp only [Bool.and_eq_true]
        exact ⟨h3.1, hEtop_last.mpr htop, h3.2.1, h3.2.2⟩
      · obtain ⟨b', hb', rfl⟩ := (hHashBefore (B - 1) (by omega) j hj).mp hj2
        have h3 := hall3 b' (by omega)
        simp only [Bool.and_eq_true]; exact ⟨h3.1, h3.2.1, h3.2.2⟩
  -- Evaluate `M_down`, `M_left`, and `M` at `hashPos (B - 1)`.
  have hMdown_at : ∀ r c (hr : r < H) (hc : c < W),
      val (idxMdown m n) (hashPos (r * W + c)) = true ↔
        (∀ hr' : 0 < r,
          (T.getD (blkTileIdx (r * W + c)) ⟨0, 0, 0, 0⟩).bottom =
            (T.getD (blkTileIdx ((r - 1) * W + c)) ⟨0, 0, 0, 0⟩).top) := by
    intro r c hr hc
    have hrc_lt : r * W + c < B := by
      rw [hBW]; have : (r + 1) * W ≤ H * W := Nat.mul_le_mul_right W hr
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have hop : P.ops[3 * n + 13 + m]'(by omega) = braspOpMdown inst := by
      rw [hOpAt _ (by omega)]
      have ht := tilingBRASPOps_getElem_tail inst (o := 6) (by decide)
      simpa [show 3 * n + 13 + m = 3 * inst.n + 7 + inst.tiles.length + 6 by omega] using ht
    have hidx : idxMdown m n = P.alphSize + (3 * n + 13 + m) := by
      rw [hP_alph]; change m + 3 + 3 * n + 13 + m = m + 3 + (3 * n + 13 + m); omega
    rw [hidx]
    cases r with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add]
      have hv := getD_evalVecs_strictFuture_rightmost P hWF w (by omega)
        (hHashLt c (by simpa using hrc_lt)) hop ((hEqCounterPast 0 c hr hc).1 rfl)
      change ((P.evalVecs w).getD (P.alphSize + (3 * n + 13 + m)) []).getD
        (hashPos c) false = true ↔ _
      rw [hv]; simp
    | succ r' =>
      have hprev := (hEqCounterPast (r' + 1) c hr hc).2 (Nat.succ_pos _)
      simp only [Nat.add_sub_cancel] at hprev
      have hv := getD_evalVecs_strictFuture_rightmost_some P hWF w (by omega)
        (hHashLt ((r' + 1) * W + c) hrc_lt) hop (j := hashPos (r' * W + c))
        (by dsimp only [hashPos]; have : r' * W + c < (r' + 1) * W + c := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            have := Nat.mul_lt_mul_of_pos_right this (show 0 < n + 2 by omega); omega)
        hprev.1 hprev.2
      change ((P.evalVecs w).getD (P.alphSize + (3 * n + 13 + m)) []).getD
        (hashPos ((r' + 1) * W + c)) false = true ↔ _
      rw [hv]
      simp only [hval_def]
      rw [show inst.tiles.length = m from rfl, show inst.n = n from rfl,
        show inst.tiles = T from rfl,
        hTileMatch _ ((r' + 1) * W + c) hrc_lt (r' * W + c) (by
          have : r' * W + c < (r' + 1) * W + c := by rw [Nat.add_mul, Nat.one_mul]; omega
          omega), decide_eq_true_eq]
      simp only [Nat.succ_pos, true_imp_iff, Nat.add_sub_cancel]
      rfl
  have hMleft_at : ∀ r c (hr : r < H) (hc : c < W),
      val (idxMleft m n) (hashPos (r * W + c)) = true ↔
        (0 < c →
          (T.getD (blkTileIdx (r * W + c)) ⟨0, 0, 0, 0⟩).left =
            (T.getD (blkTileIdx (r * W + (c - 1))) ⟨0, 0, 0, 0⟩).right) := by
    intro r c hr hc
    have hrc_lt : r * W + c < B := by
      rw [hBW]; have : (r + 1) * W ≤ H * W := Nat.mul_le_mul_right W hr
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have hop : P.ops[3 * n + 14 + m]'(by omega) = braspOpMleft inst := by
      rw [hOpAt _ (by omega)]
      have ht := tilingBRASPOps_getElem_tail inst (o := 7) (by decide)
      simpa [show 3 * n + 14 + m = 3 * inst.n + 7 + inst.tiles.length + 7 by omega] using ht
    have hidx : idxMleft m n = P.alphSize + (3 * n + 14 + m) := by
      rw [hP_alph]; change m + 3 + 3 * n + 14 + m = m + 3 + (3 * n + 14 + m); omega
    rw [hidx]
    by_cases hb0 : r * W + c = 0
    · have hc0 : c = 0 := by omega
      rw [hb0]
      have hv := getD_evalVecs_strictFuture_rightmost P hWF w (by omega)
        (hHashLt 0 (by omega)) hop
        (fun j hj ↦ by
          simp only [PairBoolExpr.eval_varJ]
          rw [Bool.eq_false_iff]; intro ht
          obtain ⟨b', hb', _⟩ := (hHashBefore 0 (by omega) j hj).mp ht; omega)
      change ((P.evalVecs w).getD (P.alphSize + (3 * n + 14 + m)) []).getD
        (hashPos 0) false = true ↔ _
      rw [hv]; simp [hc0]
    · set b := r * W + c
      have hbPos : 0 < b := by omega
      have hv := getD_evalVecs_strictFuture_rightmost_some P hWF w (by omega)
        (hHashLt b hrc_lt) hop (j := hashPos (b - 1))
        (by dsimp only [hashPos]
            have := Nat.mul_lt_mul_of_pos_right (show b - 1 < b by omega)
              (show 0 < n + 2 by omega); omega)
        (by
          simp only [PairBoolExpr.eval_varJ]
          exact (hHashBefore b hrc_lt (hashPos (b - 1))
            (by dsimp only [hashPos]; rw [← hn_eq]
                have := Nat.mul_lt_mul_of_pos_right (show b - 1 < b by omega)
                  (show 0 < n + 2 by omega); omega)).mpr ⟨b - 1, by omega, rfl⟩)
        (fun j' h1 h2 ↦ by
          simp only [PairBoolExpr.eval_varJ]
          rw [Bool.eq_false_iff]; intro ht
          obtain ⟨b', hb', rfl⟩ := (hHashBefore b hrc_lt j' h2).mp ht
          have hle : b' * (n + 2) ≤ (b - 1) * (n + 2) := Nat.mul_le_mul_right _ (by omega)
          dsimp only [hashPos] at h1; rw [← hn_eq] at h1; omega)
      change ((P.evalVecs w).getD (P.alphSize + (3 * n + 14 + m)) []).getD
        (hashPos b) false = true ↔ _
      rw [hv]
      simp only [PairBoolExpr.eval_imp, hval_def]
      rw [show inst.tiles.length = m from rfl, show inst.n = n from rfl,
        show inst.tiles = T from rfl,
        hAnyOneI b hrc_lt (b - 1), hTileMatch _ b hrc_lt (b - 1) (by omega), decide_eq_true_eq]
      dsimp only
      rw [hNum b hrc_lt]
      have hmod : b % W = c := by
        dsimp only [b]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc]
      rw [hmod]
      constructor
      · intro h hcPos
        have hsub : b - 1 = r * W + (c - 1) := by dsimp only [b]; omega
        rw [← hsub]; exact h (by omega)
      · intro h hcNe
        have hsub : b - 1 = r * W + (c - 1) := by dsimp only [b]; omega
        rw [hsub]; exact h (by omega)
  have hM_last : val (idxM m n) (hashPos (B - 1)) = true ↔
      (∀ r c, r + 1 < H → c < W →
        (T.getD (blkTileIdx ((r + 1) * W + c)) ⟨0, 0, 0, 0⟩).bottom =
          (T.getD (blkTileIdx (r * W + c)) ⟨0, 0, 0, 0⟩).top) ∧
      (∀ r c, r < H → c + 1 < W →
        (T.getD (blkTileIdx (r * W + (c + 1))) ⟨0, 0, 0, 0⟩).left =
          (T.getD (blkTileIdx (r * W + c)) ⟨0, 0, 0, 0⟩).right) := by
    have hop : P.ops[3 * n + 15 + m]'(by omega) = braspOpM m n := by
      rw [hOpAt _ (by omega)]
      have ht := tilingBRASPOps_getElem_tail inst (o := 8) (by decide)
      simpa [show 3 * n + 15 + m = 3 * inst.n + 7 + inst.tiles.length + 8 by omega] using ht
    have hidx : idxM m n = P.alphSize + (3 * n + 15 + m) := by
      rw [hP_alph]; change m + 3 + 3 * n + 15 + m = m + 3 + (3 * n + 15 + m); omega
    rw [hidx]
    change ((P.evalVecs w).getD (P.alphSize + (3 * n + 15 + m)) []).getD
      (hashPos (B - 1)) false = true ↔ _
    rw [getD_evalVecs_all_past_iff P hWF w (by omega) (hHashLt (B - 1) (by omega)) hop
      (p := fun j ↦ val 2 j)
      (q := fun j ↦ val (idxMdown m n) j && val (idxMleft m n) j)
      (qi := val (idxMdown m n) (hashPos (B - 1)) && val (idxMleft m n) (hashPos (B - 1)))
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) rfl]
    constructor
    · rintro ⟨hlast, hprev⟩
      have hall2 : ∀ r c (hr : r < H) (hc : c < W),
          val (idxMdown m n) (hashPos (r * W + c)) = true ∧
          val (idxMleft m n) (hashPos (r * W + c)) = true := by
        intro r c hr hc
        have hrc_lt : r * W + c < B := by
          rw [hBW]; have : (r + 1) * W ≤ H * W := Nat.mul_le_mul_right W hr
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        by_cases heq : r * W + c = B - 1
        · rw [heq]; simp only [Bool.and_eq_true] at hlast; exact hlast
        · have hp := hprev (hashPos (r * W + c))
            (by dsimp only [hashPos]
                have := Nat.mul_lt_mul_of_pos_right (show r * W + c < B - 1 by omega)
                  (show 0 < n + 2 by omega); omega)
            ((hHashBefore (B - 1) (by omega) (hashPos (r * W + c))
              (by dsimp only [hashPos]; rw [← hn_eq]
                  have := Nat.mul_lt_mul_of_pos_right (show r * W + c < B - 1 by omega)
                    (show 0 < n + 2 by omega); omega)).mpr ⟨r * W + c, by omega, rfl⟩)
          simp only [Bool.and_eq_true] at hp; exact hp
      refine ⟨fun r c hr hc ↦ ?_, fun r c hr hc ↦ ?_⟩
      · have := (hMdown_at (r + 1) c hr hc).mp (hall2 (r + 1) c hr hc).1 (Nat.succ_pos _)
        simpa using this
      · have := (hMleft_at r (c + 1) hr hc).mp (hall2 r (c + 1) hr hc).2 (Nat.succ_pos _)
        simpa using this
    · rintro ⟨hvert, hhoriz⟩
      have hall2 : ∀ b (hb : b < B),
          val (idxMdown m n) (hashPos b) = true ∧ val (idxMleft m n) (hashPos b) = true := by
        intro b hb
        set r := b / W; set c := b % W
        have hr : r < H := Nat.div_lt_of_lt_mul (by rwa [mul_comm, ← hBW])
        have hc : c < W := Nat.mod_lt b h2nPos
        have hb_eq : b = r * W + c := by rw [mul_comm]; exact (Nat.div_add_mod b W).symm
        rw [hb_eq]
        refine ⟨(hMdown_at r c hr hc).mpr fun hrPos ↦ ?_,
          (hMleft_at r c hr hc).mpr fun hcPos ↦ ?_⟩
        · have := hvert (r - 1) c (by omega) hc
          rwa [Nat.sub_add_cancel hrPos] at this
        · have := hhoriz r (c - 1) hr (by omega)
          rwa [Nat.sub_add_cancel hcPos] at this
      refine ⟨by simp only [Bool.and_eq_true]; exact hall2 (B - 1) (by omega),
        fun j hj hj2 ↦ ?_⟩
      obtain ⟨b', hb', rfl⟩ := (hHashBefore (B - 1) (by omega) j hj).mp hj2
      simp only [Bool.and_eq_true]; exact hall2 b' (by omega)
  exact ⟨hE_last, hM_last⟩
-- Helper: characterize `Y` at `w.length - 1`.

/-- Exact equivalence: `inst` has a `2^n`-tiling iff `tilingToBRASP inst` accepts some word. -/
theorem hasExpTiling_iff_tilingToBRASP_nonempty (inst : ExpTilingInstance) :
    HasExpTiling inst ↔ (tilingToBRASP inst).language.Nonempty := by
  by_cases hvalid : 0 < inst.n ∧ inst.finalTile ∈ inst.tiles
  · set P := tilingToBRASP inst
    have hP_eq : P = ⟨inst.tiles.length + 3, tilingBRASPOps inst,
        idxY inst.tiles.length inst.n, .last⟩ := tilingToBRASP_of_valid inst hvalid.1 hvalid.2
    have hWF : P.WellFormed := wellFormed_tilingToBRASP inst
    set n := inst.n; set T := inst.tiles; set m := T.length
    have hnPos : 0 < n := hvalid.1
    have h2nPos : 0 < 2 ^ n := Nat.two_pow_pos n
    have hP_alph : P.alphSize = m + 3 := by rw [hP_eq]
    have hP_ops : P.ops = tilingBRASPOps inst := by rw [hP_eq]
    have hP_opsLen : P.ops.length = 3 * n + m + 17 := by rw [hP_ops, length_tilingBRASPOps]
    have hP_outVec : P.outputVec = idxY m n := by rw [hP_eq]
    have hP_outPos : P.outputPos = .last := by rw [hP_eq]
    have hOpAt : ∀ (k : ℕ) (hk : k < 3 * n + m + 17),
        P.ops[k]'(by omega) = (tilingBRASPOps inst)[k]'(by rw [length_tilingBRASPOps]; omega) := by
      intro k hk; simp [hP_ops]
    have hA_char := tilingToBRASP_A_iff inst hvalid
    have hY_char : ∀ (w : List (Fin P.alphSize)) (hL : 0 < w.length),
        let val (r pos : ℕ) : Bool := ((P.evalVecs w).getD r []).getD pos false
        w ∈ P.language ↔
          val (idxA m n) (w.length - 1) = true ∧
          val (idxCok m n) (w.length - 1) = true ∧
          val (idxF m n) (w.length - 1) = true ∧
          val (idxE m n) (w.length - 1) = true ∧
          val (idxM m n) (w.length - 1) = true := by
      intro w hL val
      have hop : P.ops[3 * n + 16 + m]'(by omega) = braspOpY m n := by
        rw [hOpAt _ (by omega)]
        have ht := tilingBRASPOps_getElem_tail inst (o := 9) (by decide)
        simpa [show 3 * n + 16 + m = 3 * inst.n + 7 + inst.tiles.length + 9 by
          dsimp only [n, m, T]; omega] using ht
      have hidx : idxY m n = P.alphSize + (3 * n + 16 + m) := by
        rw [hP_alph]; change m + 3 + 3 * n + 16 + m = m + 3 + (3 * n + 16 + m); omega
      have hmem : w ∈ P.language ↔
          ((P.evalVecs w).getD P.outputVec []).getD (P.outputPos.index w.length hL).val false =
            true := ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hL, h⟩⟩
      rw [hmem, hP_outVec, hP_outPos]
      simp only [OutputPos.index_last]
      rw [hidx, getD_evalVecs_poswise P hWF w (by omega) (by omega) hop]
      simp [val]
    -- Now prove both directions of `HasExpTiling inst ↔ P.language.Nonempty`!
    constructor
    · -- Completeness: build the encoding word `w` from a `2^n × H` rectangle `R`.
      rintro ⟨_, _, H, hHpos, R, hFin, hTopBot, hLeftRight⟩
      let W := 2 ^ n
      let B := H * W
      have hBpos : 0 < B := Nat.mul_pos hHpos h2nPos
      have hPick : ∀ b (hb : b < B), ∃ idx, ∃ hidx : idx < m,
          T[idx]'hidx = R.tile ⟨b % W, Nat.mod_lt b h2nPos⟩
            ⟨b / W, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩ := by
        intro b hb
        exact List.getElem_of_mem (R.mem ⟨b % W, Nat.mod_lt b h2nPos⟩
          ⟨b / W, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩)
      classical
      let tileIdxOf (b : ℕ) : ℕ :=
        if hb : b < B then (hPick b hb).choose else 0
      have hTileIdx_lt : ∀ b (hb : b < B), tileIdxOf b < m := fun b hb ↦ by
        simp only [tileIdxOf, hb, ↓reduceDIte]; exact (hPick b hb).choose_spec.choose
      have hTileIdx_eq : ∀ b (hb : b < B),
          T[tileIdxOf b]'(hTileIdx_lt b hb) =
            R.tile ⟨b % W, Nat.mod_lt b h2nPos⟩
              ⟨b / W, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩ := fun b hb ↦ by
        simp only [tileIdxOf, hb, ↓reduceDIte]; exact (hPick b hb).choose_spec.choose_spec
      let blkWord (b : ℕ) : List (Fin P.alphSize) :=
        (encodeBitsMSB n m (b % W)).map (Fin.cast hP_alph.symm) ++
          [⟨3 + tileIdxOf b, by
              by_cases hb : b < B
              · have := hTileIdx_lt b hb; omega
              · have hm0 : 0 < m := List.length_pos_of_mem hvalid.2
                simp only [tileIdxOf, hb, ↓reduceDIte]; omega⟩,
           ⟨2, by omega⟩]
      have hBlkLen : ∀ b, (blkWord b).length = n + 2 := fun b ↦ by
        simp [blkWord, length_encodeBitsMSB]
      let w : List (Fin P.alphSize) := (List.range B).flatMap blkWord
      have hwLen : w.length = B * (n + 2) := by
        simp [w, List.length_flatMap, hBlkLen]
      have hL : 0 < w.length := by rw [hwLen]; exact Nat.mul_pos hBpos (by omega)
      have hwGet : ∀ b (hb : b < B) r (hr : r < n + 2),
          w[b * (n + 2) + r]'(by
            rw [hwLen]; have : (b + 1) * (n + 2) ≤ B * (n + 2) := Nat.mul_le_mul_right _ hb
            rw [Nat.add_mul, Nat.one_mul] at this; omega) =
            (blkWord b)[r]'(by rw [hBlkLen]; exact hr) := by
        intro b hb r hr
        have hsplit : List.range B =
            List.range b ++ [b] ++ (List.range (B - (b + 1))).map (· + (b + 1)) := by
          have h1 : List.range B =
              List.range (b + 1) ++ (List.range (B - (b + 1))).map (· + (b + 1)) := by
            conv_lhs => rw [show B = (b + 1) + (B - (b + 1)) by omega, List.range_add]
            congr 1; apply List.map_congr_left; intro x _; omega
          rw [h1, List.range_succ]
        have hw_eq : w = ((List.range b).flatMap blkWord ++ blkWord b) ++
            ((List.range (B - (b + 1))).map (· + (b + 1))).flatMap blkWord := by
          simp [w, hsplit, List.flatMap_append]
        have hprefLen : ((List.range b).flatMap blkWord).length = b * (n + 2) := by
          simp [List.length_flatMap, hBlkLen]
        have hlt1 : b * (n + 2) + r < ((List.range b).flatMap blkWord ++ blkWord b).length := by
          simp [hprefLen, hBlkLen, hr]
        trans (((List.range b).flatMap blkWord ++ blkWord b) ++
            ((List.range (B - (b + 1))).map (· + (b + 1))).flatMap blkWord)[b * (n + 2) + r]'(by
              simp [hprefLen, hBlkLen]; omega)
        · congr 1
        · rw [List.getElem_append_left hlt1, List.getElem_append_right (by omega)]
          simp [hprefLen]
      have hBlk : ∀ i (hi : i < w.length),
          (i % (n + 2) < n → w[i].val < 2) ∧
          (i % (n + 2) = n → 3 ≤ w[i].val) ∧
          (i % (n + 2) = n + 1 → w[i].val = 2) := by
        intro i hi
        set b := i / (n + 2); set r := i % (n + 2)
        have hb : b < B := Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hwLen]; exact hi)
        have hr : r < n + 2 := Nat.mod_lt i (by omega)
        have hi_eq : i = b * (n + 2) + r := by rw [mul_comm]; exact (Nat.div_add_mod i (n + 2)).symm
        have hwi : w[i] = (blkWord b)[r]'(by rw [hBlkLen]; exact hr) := by
          simpa [← hi_eq] using hwGet b hb r hr
        rw [hwi]
        refine ⟨fun hlt ↦ ?_, fun heq ↦ ?_, fun heq ↦ ?_⟩
        · dsimp only [blkWord]
          rw [List.getElem_append_left (by simp [length_encodeBitsMSB, hlt])]
          simp only [List.getElem_map, Fin.val_cast, getElem_encodeBitsMSB _ _ _ _ hlt]
          split_ifs <;> simp
        · dsimp only [blkWord]
          rw [List.getElem_append_right (by simp [length_encodeBitsMSB, heq])]
          simp [length_encodeBitsMSB, heq]
        · dsimp only [blkWord]
          rw [List.getElem_append_right (by simp [length_encodeBitsMSB, heq])]
          simp [length_encodeBitsMSB, heq]
      have hA_holds : ((P.evalVecs w).getD (idxA m n) []).getD (w.length - 1) false = true := by
        apply (hA_char w hL).mpr
        intro i hi
        set b := i / (n + 2); set r := i % (n + 2)
        have hb : b < B := Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hwLen]; exact hi)
        have hr : r < n + 2 := Nat.mod_lt i (by omega)
        have hi_eq : i = b * (n + 2) + r := by rw [mul_comm]; exact (Nat.div_add_mod i (n + 2)).symm
        refine ⟨fun h2 ↦ ?_, fun h3 ↦ ?_⟩
        · have hrEq : r = n + 1 := by
            by_contra hne
            rcases lt_or_eq_of_le (show r ≤ n by omega) with hlt | heq
            · have := (hBlk i hi).1 hlt; omega
            · have := (hBlk i hi).2.1 heq; omega
          refine ⟨by omega, (hBlk (i - 1) (by omega)).2.1 ?_⟩
          have : i - 1 = b * (n + 2) + n := by omega
          rw [this, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        · have hrEq : r = n := by
            by_contra hne
            by_cases hlt : r < n
            · have := (hBlk i hi).1 hlt; omega
            · have := (hBlk i hi).2.2 (by omega); omega
          refine ⟨by omega, fun k hk ↦ (hBlk (i - (k + 1)) (by omega)).1 ?_, ?_⟩
          · have : i - (k + 1) = b * (n + 2) + (n - (k + 1)) := by omega
            rw [this, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
          · by_cases hb0 : b = 0
            · left; rw [hb0, Nat.zero_mul, Nat.zero_add] at hi_eq; omega
            · right
              refine (hBlk (i - (n + 1)) (by omega)).2.2 ?_
              have hge1 : 1 ≤ b := Nat.pos_of_ne_zero hb0
              have : i - (n + 1) = (b - 1) * (n + 2) + (n + 1) := by
                have hmul : (b - 1) * (n + 2) + (n + 2) = b * (n + 2) := by
                  rw [← Nat.add_one_mul, Nat.sub_add_cancel hge1]
                omega
              rw [this, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      obtain ⟨_, _, hCok, hF, _⟩ := tilingToBRASP_block_CF inst hvalid w B hBpos hwLen hBlk
      have hEM := tilingToBRASP_block_EM inst hvalid w B hBpos hwLen hBlk
      have hHashLast : (B - 1) * (n + 2) + (n + 1) = w.length - 1 := by
        rw [hwLen]
        have : (B - 1) * (n + 2) + (n + 2) = B * (n + 2) := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel hBpos]
        omega
      have hBlkNum_eq : ∀ b (hb : b < B),
          bitsVal n (fun k ↦
            decide ((w.getD (b * (n + 2) + (n - 1 - k)) ⟨0, by omega⟩).val = 1)) =
            b % W := by
        intro b hb
        apply nat_eq_of_testBit_lt (bitsVal_lt_two_pow n _) (Nat.mod_lt b h2nPos)
        intro k hk
        rw [testBit_bitsVal n _ hk]
        have hlt : b * (n + 2) + (n - 1 - k) < w.length := by
          rw [hwLen]; have : (b + 1) * (n + 2) ≤ B * (n + 2) := Nat.mul_le_mul_right _ hb
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        rw [getD_eq_getElem _ _ hlt, hwGet b hb (n - 1 - k) (by omega)]
        dsimp only [blkWord]
        rw [List.getElem_append_left (by simp [length_encodeBitsMSB]; omega)]
        simp only [List.getElem_map, Fin.val_cast,
          getElem_encodeBitsMSB n m (b % W) (n - 1 - k) (by omega)]
        have hsub : n - 1 - (n - 1 - k) = k := by omega
        rw [hsub]
        cases (b % W).testBit k <;> simp
      have hBlkTile_eq : ∀ b (hb : b < B),
          (w.getD (b * (n + 2) + n) ⟨0, by omega⟩).val - 3 = tileIdxOf b := by
        intro b hb
        have hlt : b * (n + 2) + n < w.length := by
          rw [hwLen]; have : (b + 1) * (n + 2) ≤ B * (n + 2) := Nat.mul_le_mul_right _ hb
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        rw [getD_eq_getElem _ _ hlt, hwGet b hb n (by omega)]
        dsimp only [blkWord]
        rw [List.getElem_append_right (by simp [length_encodeBitsMSB])]
        simp [length_encodeBitsMSB]
      have hTileGetD : ∀ b (hb : b < B),
          T.getD ((w.getD (b * (n + 2) + n) ⟨0, by omega⟩).val - 3) ⟨0, 0, 0, 0⟩ =
            R.tile ⟨b % W, Nat.mod_lt b h2nPos⟩
              ⟨b / W, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩ := by
        intro b hb
        rw [hBlkTile_eq b hb, getD_eq_getElem _ _ (hTileIdx_lt b hb), hTileIdx_eq b hb]
      obtain ⟨hE, hM⟩ := hEM hBlkNum_eq (Nat.mul_mod_left H W)
      refine ⟨w, (hY_char w hL).mpr ⟨hA_holds, ?_, ?_, ?_, ?_⟩⟩
      · rw [← hHashLast]; exact hCok.mpr hBlkNum_eq
      · rw [← hHashLast]; apply hF.mpr
        have hB1 : B - 1 < B := by omega
        have hB1_eq : B - 1 = (H - 1) * W + (W - 1) := by
          have : (H - 1) * W + W = H * W := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hHpos]
          omega
        dsimp only
        refine ⟨⟨by rw [hBlkTile_eq (B - 1) hB1]; exact hTileIdx_lt (B - 1) hB1, ?_⟩, ?_⟩
        · have hteq := hTileGetD (B - 1) hB1
          rw [getD_eq_getElem _ _
            (by rw [hBlkTile_eq (B - 1) hB1]; exact hTileIdx_lt (B - 1) hB1)] at hteq
          rw [hteq]
          have hmod : (B - 1) % W = W - 1 := by
            rw [hB1_eq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          have hdiv : (B - 1) / W = H - 1 := by
            rw [hB1_eq, mul_comm (H - 1) W, Nat.mul_add_div h2nPos,
              Nat.div_eq_of_lt (by omega), Nat.add_zero]
          have hc1 : (⟨(B - 1) % W, Nat.mod_lt (B - 1) h2nPos⟩ : Fin (2 ^ inst.n)) =
              ⟨2 ^ inst.n - 1, Nat.sub_lt (Nat.two_pow_pos inst.n) Nat.one_pos⟩ :=
            Fin.ext hmod
          have hr1 : (⟨(B - 1) / W,
              Nat.div_lt_of_lt_mul (show B - 1 < W * H by rw [mul_comm]; exact hB1)⟩ : Fin H) =
              ⟨H - 1, Nat.sub_lt hHpos Nat.one_pos⟩ :=
            Fin.ext hdiv
          rw [hc1, hr1]; exact hFin
        · rw [hBlkNum_eq (B - 1) hB1, hB1_eq, Nat.mul_add_mod_self_right,
            Nat.mod_eq_of_lt (by omega)]
      · rw [← hHashLast]; apply hE.mpr
        have hHdiv : B / W = H := Nat.mul_div_cancel H h2nPos
        refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
        · have hlt : c < B := by
            calc c < W := hc
              _ = 1 * W := (Nat.one_mul W).symm
              _ ≤ H * W := Nat.mul_le_mul_right W hHpos
          dsimp only; rw [hTileGetD c hlt]
          have hc1 : (⟨c % W, Nat.mod_lt c h2nPos⟩ : Fin (2 ^ inst.n)) = ⟨c, hc⟩ :=
            Fin.ext (Nat.mod_eq_of_lt hc)
          have hr1 : (⟨c / W,
              Nat.div_lt_of_lt_mul (show c < W * H by rw [mul_comm]; exact hlt)⟩ : Fin H) =
              ⟨0, hHpos⟩ := Fin.ext (Nat.div_eq_of_lt hc)
          rw [hc1, hr1]; exact (hTopBot ⟨c, hc⟩).1
        · have hBW_eq : B - W = (H - 1) * W := by
            have : (H - 1) * W + W = H * W := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hHpos]
            omega
          have hlt : B - W + c < B := by
            have hW_eq : W = 2 ^ inst.n := rfl
            have : W ≤ H * W := by simpa using Nat.mul_le_mul_right W hHpos
            omega
          dsimp only; rw [hTileGetD (B - W + c) hlt]
          have hc1 : (⟨(B - W + c) % W, Nat.mod_lt _ h2nPos⟩ : Fin (2 ^ inst.n)) = ⟨c, hc⟩ :=
            Fin.ext (by dsimp only; rw [hBW_eq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc])
          have hr1 : (⟨(B - W + c) / W,
              Nat.div_lt_of_lt_mul (show B - W + c < W * H by rw [mul_comm]; exact hlt)⟩ : Fin H) =
              ⟨H - 1, Nat.sub_lt hHpos Nat.one_pos⟩ :=
            Fin.ext (by
              dsimp only
              rw [hBW_eq, mul_comm (H - 1) W, Nat.mul_add_div h2nPos,
                Nat.div_eq_of_lt hc, Nat.add_zero])
          rw [hc1, hr1]; exact (hTopBot ⟨c, hc⟩).2
        · rw [hHdiv] at hr
          have hlt : r * W < B := by
            have : (r + 1) * W ≤ H * W := Nat.mul_le_mul_right W hr
            rw [Nat.add_mul, Nat.one_mul] at this; omega
          dsimp only; rw [hTileGetD (r * W) hlt]
          have hc1 : (⟨(r * W) % W, Nat.mod_lt _ h2nPos⟩ : Fin (2 ^ inst.n)) =
              ⟨0, Nat.two_pow_pos inst.n⟩ := Fin.ext (Nat.mul_mod_left r W)
          have hr1 : (⟨(r * W) / W,
              Nat.div_lt_of_lt_mul (show r * W < W * H by rw [mul_comm W H]; exact hlt)⟩ : Fin H) =
              ⟨r, hr⟩ := Fin.ext (Nat.mul_div_cancel r h2nPos)
          rw [hc1, hr1]; exact (hLeftRight ⟨r, hr⟩).1
        · rw [hHdiv] at hr
          have hlt : r * W + (W - 1) < B := by
            have : (r + 1) * W ≤ H * W := Nat.mul_le_mul_right W hr
            rw [Nat.add_mul, Nat.one_mul] at this; omega
          dsimp only; rw [hTileGetD (r * W + (W - 1)) hlt]
          have hc1 : (⟨(r * W + (W - 1)) % W, Nat.mod_lt _ h2nPos⟩ : Fin (2 ^ inst.n)) =
              ⟨2 ^ inst.n - 1, Nat.sub_lt (Nat.two_pow_pos inst.n) Nat.one_pos⟩ :=
            Fin.ext (by
              dsimp only; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)])
          have hr1 : (⟨(r * W + (W - 1)) / W,
              Nat.div_lt_of_lt_mul
                (show r * W + (W - 1) < W * H by rw [mul_comm W H]; exact hlt)⟩ : Fin H) =
              ⟨r, hr⟩ :=
            Fin.ext (by
              dsimp only
              rw [mul_comm r W, Nat.mul_add_div h2nPos,
                Nat.div_eq_of_lt (show W - 1 < W by omega), Nat.add_zero])
          rw [hc1, hr1]; exact (hLeftRight ⟨r, hr⟩).2
      · rw [← hHashLast]; apply hM.mpr
        have hHdiv : B / W = H := Nat.mul_div_cancel H h2nPos
        rw [hHdiv]
        refine ⟨fun r c hr hc ↦ ?_, fun r c hr hc ↦ ?_⟩
        · have hW_eq : W = 2 ^ inst.n := rfl
          have hlt1 : (r + 1) * W + c < B := by
            have h1 : (r + 2) * W ≤ H * W := Nat.mul_le_mul_right W hr
            have h2 : (r + 1) * W + W = (r + 2) * W := by rw [← Nat.add_one_mul]
            omega
          have hlt0 : r * W + c < B := by
            have h1 : (r + 1) * W ≤ H * W := Nat.mul_le_mul_right W (by omega)
            have h2 : r * W + W = (r + 1) * W := by rw [← Nat.add_one_mul]
            omega
          dsimp only; rw [hTileGetD ((r + 1) * W + c) hlt1, hTileGetD (r * W + c) hlt0]
          have hc1 : (⟨((r + 1) * W + c) % W, Nat.mod_lt _ h2nPos⟩ : Fin (2 ^ inst.n)) =
              ⟨c, hc⟩ :=
            Fin.ext (by dsimp only; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc])
          have hr1 : (⟨((r + 1) * W + c) / W,
              Nat.div_lt_of_lt_mul
                (show (r + 1) * W + c < W * H by rw [mul_comm W H]; exact hlt1)⟩ : Fin H) =
              ⟨r + 1, hr⟩ :=
            Fin.ext (by
              dsimp only
              rw [mul_comm (r + 1) W, Nat.mul_add_div h2nPos, Nat.div_eq_of_lt hc, Nat.add_zero])
          have hc0 : (⟨(r * W + c) % W, Nat.mod_lt _ h2nPos⟩ : Fin (2 ^ inst.n)) =
              ⟨c, hc⟩ :=
            Fin.ext (by dsimp only; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc])
          have hr0 : (⟨(r * W + c) / W,
              Nat.div_lt_of_lt_mul
                (show r * W + c < W * H by rw [mul_comm W H]; exact hlt0)⟩ : Fin H) =
              ⟨r, by omega⟩ :=
            Fin.ext (by
              dsimp only
              rw [mul_comm r W, Nat.mul_add_div h2nPos, Nat.div_eq_of_lt hc, Nat.add_zero])
          rw [hc1, hr1, hc0, hr0]
          exact (R.vertical ⟨c, hc⟩ ⟨r, by omega⟩ hr).symm
        · have hW_eq : W = 2 ^ inst.n := rfl
          have hlt1 : r * W + (c + 1) < B := by
            have h1 : (r + 1) * W ≤ H * W := Nat.mul_le_mul_right W hr
            have h2 : r * W + W = (r + 1) * W := by rw [← Nat.add_one_mul]
            omega
          have hlt0 : r * W + c < B := by omega
          dsimp only; rw [hTileGetD (r * W + (c + 1)) hlt1, hTileGetD (r * W + c) hlt0]
          have hc1 : (⟨(r * W + (c + 1)) % W, Nat.mod_lt _ h2nPos⟩ : Fin (2 ^ inst.n)) =
              ⟨c + 1, hc⟩ :=
            Fin.ext (by dsimp only; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc])
          have hr1 : (⟨(r * W + (c + 1)) / W,
              Nat.div_lt_of_lt_mul
                (show r * W + (c + 1) < W * H by rw [mul_comm W H]; exact hlt1)⟩ : Fin H) =
              ⟨r, hr⟩ :=
            Fin.ext (by
              dsimp only
              rw [mul_comm r W, Nat.mul_add_div h2nPos, Nat.div_eq_of_lt hc, Nat.add_zero])
          have hc0 : (⟨(r * W + c) % W, Nat.mod_lt _ h2nPos⟩ : Fin (2 ^ inst.n)) =
              ⟨c, by omega⟩ :=
            Fin.ext (by
              dsimp only; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (show c < W by omega)])
          have hr0 : (⟨(r * W + c) / W,
              Nat.div_lt_of_lt_mul
                (show r * W + c < W * H by rw [mul_comm W H]; exact hlt0)⟩ : Fin H) = ⟨r, hr⟩ :=
            Fin.ext (by
              dsimp only
              rw [mul_comm r W, Nat.mul_add_div h2nPos,
                Nat.div_eq_of_lt (show c < W by omega), Nat.add_zero])
          rw [hc1, hr1, hc0, hr0]
          exact (R.horizontal ⟨c, by omega⟩ ⟨r, hr⟩ hc).symm
    · -- Soundness: extract a `2^n × H` valid rectangle `R` from any accepted word `w`.
      rintro ⟨w, hwMem⟩
      have hL : 0 < w.length := hwMem.1
      obtain ⟨hA_val, hCok_val, hF_val, hE_val, hM_val⟩ := (hY_char w hL).mp hwMem
      have hA_prop := (hA_char w hL).mp hA_val
      -- Extract `w[w.length - 1].val = 2` directly from `opF`!
      have hEndHash : w[w.length - 1].val = 2 := by
        have hop : P.ops[3 * n + 7 + m]'(by omega) = braspOpF inst := by
          rw [hOpAt _ (by omega)]
          have ht := tilingBRASPOps_getElem_tail inst (o := 0) (by decide)
          simpa [show 3 * n + 7 + m = 3 * inst.n + 7 + inst.tiles.length + 0 by
            dsimp only [n, m, T]; omega] using ht
        have hidx : idxF m n = P.alphSize + (3 * n + 7 + m) := by
          rw [hP_alph]; change m + 3 + 3 * n + 7 + m = m + 3 + (3 * n + 7 + m); omega
        change ((P.evalVecs w).getD (idxF m n) []).getD (w.length - 1) false = true at hF_val
        rw [hidx, getD_evalVecs_poswise P hWF w (by omega) (by omega) hop] at hF_val
        simp only [BoolExpr.eval_and, BoolExpr.eval_var, Bool.and_eq_true] at hF_val
        have h2 := hF_val.1
        rw [getD_evalVecs_init P w (by omega) (by omega), decide_eq_true_eq] at h2
        exact h2
      -- Apply `block_structure_of_A` on `w.map (Fin.cast hP_alph)`!
      let w' : List (Fin (m + 3)) := w.map (Fin.cast hP_alph)
      have hw'_len : w'.length = w.length := List.length_map _
      have hw'_val : ∀ i (hi : i < w.length), (w'[i]'(by omega)).val = w[i].val := fun i hi ↦ by
        simp [w']
      obtain ⟨B, hBpos, hBlen, hBspec⟩ := block_structure_of_A hnPos w' (by omega)
        (fun i hi ↦ by
          have hi' : i < w.length := by omega
          simpa only [hw'_val i hi', hw'_val (i - 1) (by omega),
            hw'_val (i - (n + 1)) (by omega)] using
            ⟨(hA_prop i hi').1, fun h3 ↦
              let ⟨h1, h2, h3'⟩ := (hA_prop i hi').2 h3
              ⟨h1, fun k hk ↦ by
                simpa only [hw'_val (i - (k + 1)) (by omega)] using h2 k hk, h3'⟩⟩)
        (by simpa only [hw'_len, hw'_val (w.length - 1) (by omega)] using hEndHash)
      have hwLen : w.length = B * (n + 2) := by omega
      have hBlk : ∀ i (hi : i < w.length),
          (i % (n + 2) < n → w[i].val < 2) ∧
          (i % (n + 2) = n → 3 ≤ w[i].val) ∧
          (i % (n + 2) = n + 1 → w[i].val = 2) := fun i hi ↦ by
        simpa only [hw'_val i hi] using hBspec i (by omega)
      have hHashLast : (B - 1) * (n + 2) + (n + 1) = w.length - 1 := by
        rw [hwLen]
        have : (B - 1) * (n + 2) + (n + 2) = B * (n + 2) := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel hBpos]
        omega
      obtain ⟨_, _, hCok, hF, _⟩ := tilingToBRASP_block_CF inst hvalid w B hBpos hwLen hBlk
      have hEM := tilingToBRASP_block_EM inst hvalid w B hBpos hwLen hBlk
      rw [← hHashLast] at hCok_val hF_val hE_val hM_val
      have hNum := hCok.mp hCok_val
      obtain ⟨⟨hFinLt, hFinEq⟩, hLastMax⟩ := hF.mp hF_val
      set W := 2 ^ n
      have hDiv : B % W = 0 := by
        have h1 := hNum (B - 1) (by omega)
        rw [hLastMax] at h1
        have hdiv := Nat.div_add_mod (B - 1) W
        have : B = W * ((B - 1) / W + 1) := by rw [mul_add, mul_one]; omega
        rw [this, Nat.mul_mod_right]
      set H := B / W
      have hBW : B = H * W := by
        have := Nat.div_add_mod B W
        rw [hDiv, Nat.add_zero, mul_comm] at this
        exact this.symm
      have hHpos : 0 < H :=
        Nat.pos_of_ne_zero fun h0 ↦ by
          rw [h0, Nat.zero_mul] at hBW; exact absurd hBW (Nat.ne_of_gt hBpos)
      obtain ⟨hE, hM⟩ := hEM hNum hDiv
      obtain ⟨hBot, hTop, hLeft, hRight⟩ := hE.mp hE_val
      obtain ⟨hVert, hHoriz⟩ := hM.mp hM_val
      let blkTileIdx (b : ℕ) : ℕ := (w.getD (b * (n + 2) + n) ⟨0, by omega⟩).val - 3
      have hIdxLt : ∀ b (hb : b < B), blkTileIdx b < m := fun b hb ↦ by
        have hlt : b * (n + 2) + n < w.length := by
          rw [hwLen]; have : (b + 1) * (n + 2) ≤ B * (n + 2) := Nat.mul_le_mul_right _ hb
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        dsimp only [blkTileIdx]; rw [getD_eq_getElem _ _ hlt]
        have hlt' : (w[b * (n + 2) + n]'hlt).val < m + 3 := by
          rw [← hP_alph]; exact (w[b * (n + 2) + n]'hlt).isLt
        have hge : 3 ≤ (w[b * (n + 2) + n]'hlt).val :=
          (hBlk (b * (n + 2) + n) hlt).2.1 (by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)])
        omega
      let tileFn (c : Fin W) (r : Fin H) : WangTile :=
        T.getD (blkTileIdx (r.val * W + c.val)) ⟨0, 0, 0, 0⟩
      have hrc_lt : ∀ (c : Fin W) (r : Fin H), r.val * W + c.val < B := fun c r ↦ by
        rw [hBW]; have : (r.val + 1) * W ≤ H * W := Nat.mul_le_mul_right W r.isLt
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      let R : Cslib.WangTile.Rectangle T W H :=
        { tile := tileFn
          mem := fun c r ↦ by
            dsimp only [tileFn]
            rw [getD_eq_getElem _ _ (hIdxLt _ (hrc_lt c r))]
            exact List.getElem_mem _
          horizontal := fun c r hc ↦ (hHoriz r.val c.val r.isLt hc).symm
          vertical := fun c r hr ↦ (hVert r.val c.val hr c.isLt).symm }
      refine ⟨hnPos, hvalid.2, H, hHpos, R, ?_, fun c ↦ ⟨?_, ?_⟩, fun r ↦ ⟨?_, ?_⟩⟩
      · dsimp only [R, tileFn]
        have hB1 : (H - 1) * W + (W - 1) = B - 1 := by
          have : (H - 1) * W + W = H * W := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hHpos]
          omega
        rw [hB1, getD_eq_getElem _ _ hFinLt]; exact hFinEq
      · dsimp only [R, tileFn]; rw [Nat.zero_mul, Nat.zero_add]; exact hBot c.val c.isLt
      · have hBW_eq : (H - 1) * W + c.val = B - W + c.val := by
          have : (H - 1) * W + W = H * W := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hHpos]
          omega
        dsimp only [R, tileFn]; rw [hBW_eq]; exact hTop c.val c.isLt
      · dsimp only [R, tileFn]; rw [Nat.add_zero]; exact hLeft r.val r.isLt
      · exact hRight r.val r.isLt
  · -- Malformed instance: `HasExpTiling` is false and `emptyBRASP` accepts no words.
    have hP_empty := tilingToBRASP_of_invalid inst hvalid
    rw [hP_empty]
    exact ⟨fun ⟨hn, hfin, _⟩ ↦ absurd ⟨hn, hfin⟩ hvalid,
      fun ⟨w, hw⟩ ↦ (not_mem_language_emptyBRASP w hw).elim⟩

/-- **Proposition 6 (`prop:hardness`)**: the non-emptiness problem for B-RASP programs is
`EXPSPACE`-hard under polynomial-time many-one reductions. -/
theorem braspNonEmpty_expspaceHard :
    PolyTimeHard @Cslib.Complexity.EXPSPACE encBRASP BRASPNonEmpty := by
  have hRed : PolyTimeReducible encExpTilingInstance encBRASP ExpTilingProblem BRASPNonEmpty :=
    ⟨tilingToBRASP, polyTime_tilingToBRASP, fun inst ↦
      ⟨fun h ↦ ⟨wellFormed_tilingToBRASP inst, (hasExpTiling_iff_tilingToBRASP_nonempty inst).mp h⟩,
       fun ⟨_, h⟩ ↦ (hasExpTiling_iff_tilingToBRASP_nonempty inst).mpr h⟩⟩
  exact expTilingProblem_expspaceHard.trans hRed

end Papers.arxiv_2510_19315
