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

public import Papers.arxiv_2510_19315.ExpTilingHardness
public import Papers.arxiv_2510_19315.UHATFinalEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# EXPSPACE-Hardness of UHAT Non-Emptiness, Corollary 10, and Doubly Exponential Counter

This module proves exact soundness and completeness of the constant-width `UHAT` tiling reduction
`tilingToUHAT` using `tilingToUHAT_pipeline_spec`, establishing:

* `hasExpTiling_iff_tilingToUHAT_nonempty`:
  `HasExpTiling inst ↔ (tilingToUHAT false inst).language.Nonempty`.
* **Proposition 8 (`prop:UHAT-hardness`)**: `uhatNonEmpty_expspaceHard`.
* **Corollary 10 (L590–593)**: `strictFutureRightmostUHATNonEmpty_expspaceHard` and
  `strictPastLeftmostUHATNonEmpty_expspaceHard`.
* **Binary-counter UHAT family**: `binaryCounterUHAT_nonempty` and
  `binaryCounterUHAT_word_length_ge` (`2 ^ (2 ^ n) ≤ w.length` for every accepted word `w`).
-/

public section

namespace Papers.arxiv_2510_19315

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### Full Soundness & Completeness of `tilingToUHAT` -/

private theorem hashPos_lt_iff {n a b : ℕ} :
    a * (n + 2) + (n + 1) < b * (n + 2) + (n + 1) ↔ a < b :=
  ⟨fun h ↦ by nlinarith,
   fun h ↦ Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right h (by omega)) _⟩

private theorem hashPos_le_iff {n a b : ℕ} :
    a * (n + 2) + (n + 1) ≤ b * (n + 2) + (n + 1) ↔ a ≤ b :=
  ⟨fun h ↦ by nlinarith,
   fun h ↦ Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _⟩

/-- **Soundness of `tilingToUHAT`**: every accepted word `w` of `tilingToUHAT strictWalls inst`
yields a valid `2^n × H` tiling `R` of `inst` with `w.length = H * 2^n * (n + 2)` and, when
`strictWalls = true`, non-zero right colors on all interior columns. -/
theorem tilingToUHAT_sound (strictWalls : Bool) (inst : ExpTilingInstance)
    (hvalid : 0 < inst.n ∧ inst.finalTile ∈ inst.tiles)
    (w : List (Fin (tilingToUHAT strictWalls inst).alphSize))
    (hw : w ∈ (tilingToUHAT strictWalls inst).language) :
    ∃ (H : ℕ) (hH : 0 < H) (R : WangTile.Rectangle inst.tiles (2 ^ inst.n) H),
      w.length = H * 2 ^ inst.n * (inst.n + 2) ∧
      R.tile ⟨2 ^ inst.n - 1, Nat.sub_lt (Nat.two_pow_pos inst.n) Nat.one_pos⟩
        ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩ = inst.finalTile ∧
      (∀ i : Fin (2 ^ inst.n),
        (R.tile i ⟨0, hH⟩).bottom = 0 ∧
        (R.tile i ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩).top = 0) ∧
      (∀ j : Fin H,
        (R.tile ⟨0, Nat.two_pow_pos inst.n⟩ j).left = 0 ∧
        (R.tile ⟨2 ^ inst.n - 1, Nat.sub_lt (Nat.two_pow_pos inst.n) Nat.one_pos⟩ j).right = 0) ∧
      (strictWalls = true →
        ∀ (i : Fin (2 ^ inst.n)) (j : Fin H), i.val + 1 < 2 ^ inst.n → (R.tile i j).right ≠ 0) := by
  have hAlph := tilingToUHAT_alphSize_of_valid strictWalls inst hvalid.1 hvalid.2
  let w' : List (Fin (inst.tiles.length + 3)) := w.map (Fin.cast hAlph)
  have hw'_len : w'.length = w.length := List.length_map _
  have hw_back : w'.map (Fin.cast hAlph.symm) = w := by
    dsimp only [w']; rw [List.map_map]; convert List.map_id w; ext x; rfl
  have hL' : 0 < w'.length := by rw [hw'_len]; exact hw.1
  obtain ⟨xU, _, _, hSound, _⟩ := tilingToUHAT_pipeline_spec strictWalls inst hvalid w' hL'
  obtain ⟨hAll, hHashLast, hULast, hFinLast, hTopLast, hEtop⟩ := hSound (by rwa [hw_back])
  set n := inst.n
  set W := 2 ^ n
  have hWpos : 0 < W := Nat.two_pow_pos n
  -- Extract block structure via `block_structure_of_A`.
  have hA_cond : ∀ i (hi : i < w'.length),
      (w'[i].val = 2 → 0 < i ∧ 3 ≤ (w'[i - 1]'(by omega)).val) ∧
      (3 ≤ w'[i].val → n ≤ i ∧
        (∀ k < n, (w'[i - (k + 1)]'(by omega)).val < 2) ∧
        (i = n ∨ (w'[i - (n + 1)]'(by omega)).val = 2)) := fun i hi ↦ by
    have hA := (hAll i hi).1
    refine ⟨hA.1, fun h3 ↦ ?_⟩
    obtain ⟨hni, hbits, hsep⟩ := hA.2 h3
    refine ⟨hni, fun k hk ↦ ?_, ?_⟩
    · have hb := hbits k hk
      rwa [getD_eq_getElem _ _ (by omega)] at hb
    · rcases hsep with heq | hh
      · exact Or.inl heq
      · right; rwa [getD_eq_getElem _ _ (by omega)] at hh
  obtain ⟨B, hBpos, hBlen, hBspec⟩ := block_structure_of_A hvalid.1 w' hL' hA_cond hHashLast
  let hashPos (b : ℕ) : ℕ := b * (n + 2) + (n + 1)
  have hHashLt : ∀ b, b < B → hashPos b < w'.length := fun b hb ↦ by
    dsimp only [hashPos]; rw [hBlen]
    have : (b + 1) * (n + 2) ≤ B * (n + 2) := Nat.mul_le_mul_right _ hb
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hHashVal : ∀ b (hb : b < B), (w'[hashPos b]'(hHashLt b hb)).val = 2 := fun b hb ↦
    (hBspec (hashPos b) (hHashLt b hb)).2.2 (by
      dsimp only [hashPos]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)])
  have hOnlyHash : ∀ i (hi : i < w'.length), (w'[i]'hi).val = 2 →
      ∃ b < B, i = hashPos b := fun i hi hi2 ↦ by
    have hmod : i % (n + 2) = n + 1 := by
      have hlt : i % (n + 2) < n + 2 := Nat.mod_lt _ (by omega)
      by_cases h1 : i % (n + 2) < n
      · have := (hBspec i hi).1 h1; omega
      · by_cases h2 : i % (n + 2) = n
        · have := (hBspec i hi).2.1 h2; omega
        · omega
    refine ⟨i / (n + 2), ?_, ?_⟩
    · have : i < B * (n + 2) := by omega
      exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact this)
    · dsimp only [hashPos]; have hdm := Nat.div_add_mod i (n + 2); rw [mul_comm] at hdm; omega
  have hTilePosGe : ∀ b (hb : b < B),
      3 ≤ (w'[hashPos b - 1]'(by have := hHashLt b hb; omega)).val := fun b hb ↦ by
    have heq : hashPos b - 1 = b * (n + 2) + n := by dsimp only [hashPos]; omega
    exact (hBspec _ (by have := hHashLt b hb; omega)).2.1 (by
      rw [heq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)])
  -- Show `xU (hashPos b) = b % W` for every `b < B`.
  have hxU_mod : ∀ b (hb : b < B), xU (hashPos b) = b % W := by
    intro b
    induction b with
    | zero =>
      intro hb
      have hH := (hAll (hashPos 0) (hHashLt 0 hb)).2 (hHashVal 0 hb)
      have h0 := hH.1 fun j hj hj2 ↦ by
        obtain ⟨b', _, rfl⟩ := hOnlyHash j (hj.trans (hHashLt 0 hb)) hj2
        dsimp only [hashPos] at hj; omega
      simpa using h0
    | succ b ih =>
      intro hb
      have hprev := ih (by omega)
      have hH := (hAll (hashPos (b + 1)) (hHashLt (b + 1) hb)).2 (hHashVal (b + 1) hb)
      have hjpLt : hashPos b < hashPos (b + 1) := hashPos_lt_iff.mpr (Nat.lt_succ_self b)
      have hjpMax : ∀ k (hk : k < hashPos (b + 1)),
          (w'[k]'(hk.trans (hHashLt (b + 1) hb))).val = 2 → k ≤ hashPos b := by
        intro k hk hk2
        obtain ⟨b', _, rfl⟩ := hOnlyHash k (hk.trans (hHashLt (b + 1) hb)) hk2
        have hb' : b' < b + 1 := hashPos_lt_iff.mp hk
        exact hashPos_le_iff.mpr (by omega)
      have hstep := (hH.2.1 (hashPos b) hjpLt (hHashVal b (by omega)) hjpMax).1
      rw [hstep, hprev, Nat.mod_add_mod]
  -- Deduce `B = H * W` with `H > 0`.
  have hLastHashEq : hashPos (B - 1) = w'.length - 1 := by
    dsimp only [hashPos]; rw [hBlen]
    have : (B - 1) * (n + 2) + (n + 2) = B * (n + 2) := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hBpos]
    omega
  have hBmod : B % W = 0 := by
    have h1 := hxU_mod (B - 1) (by omega)
    rw [hLastHashEq, hULast] at h1
    have hdiv := Nat.div_add_mod (B - 1) W
    have : B = W * ((B - 1) / W + 1) := by rw [mul_add, mul_one]; omega
    rw [this, Nat.mul_mod_right]
  set H := B / W
  have hBW : B = H * W := by
    have := Nat.div_add_mod B W; rw [hBmod, Nat.add_zero, mul_comm] at this; exact this.symm
  have hHpos : 0 < H := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, Nat.zero_mul] at hBW; omega
  let blkTile (b : ℕ) (hb : b < B) : WangTile :=
    symTile inst.tiles (w'[hashPos b - 1]'(by have := hHashLt b hb; omega)).val
  have hBlkTileMem : ∀ b (hb : b < B), blkTile b hb ∈ inst.tiles := fun b hb ↦
    symTile_mem (hTilePosGe b hb) (w'[hashPos b - 1]'(by have := hHashLt b hb; omega)).isLt
  have hrcLt : ∀ (c : Fin W) (r : Fin H), r.val * W + c.val < B := fun c r ↦ by
    rw [hBW]; have : (r.val + 1) * W ≤ H * W := Nat.mul_le_mul_right W r.isLt
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hHashPosPos : ∀ b, 0 < hashPos b := fun b ↦ by dsimp only [hashPos]; omega
  let R : WangTile.Rectangle inst.tiles W H :=
    { tile := fun c r ↦ blkTile (r.val * W + c.val) (hrcLt c r)
      mem := fun c r ↦ hBlkTileMem _ (hrcLt c r)
      horizontal := fun c r hc ↦ by
        let b1 := r.val * W + (c.val + 1)
        let b0 := r.val * W + c.val
        have hb1 : b1 < B := hrcLt ⟨c.val + 1, hc⟩ r
        have hb0 : b0 < B := hrcLt c r
        have hH := (hAll (hashPos b1) (hHashLt b1 hb1)).2 (hHashVal b1 hb1)
        have hxb1 : xU (hashPos b1) = c.val + 1 := by
          rw [hxU_mod b1 hb1]; dsimp only [b1]
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc]
        have hjpLt : hashPos b0 < hashPos b1 := hashPos_lt_iff.mpr (by dsimp only [b0, b1]; omega)
        have hjpMax : ∀ k (hk : k < hashPos b1),
            (w'[k]'(hk.trans (hHashLt b1 hb1))).val = 2 → k ≤ hashPos b0 := by
          intro k hk hk2
          obtain ⟨b', _, rfl⟩ := hOnlyHash k (hk.trans (hHashLt b1 hb1)) hk2
          have hb' : b' < b1 := hashPos_lt_iff.mp hk
          exact hashPos_le_iff.mpr (by dsimp only [b0, b1] at hb' ⊢; omega)
        have hEq := (hH.2.1 (hashPos b0) hjpLt (hHashVal b0 hb0) hjpMax).2 (by omega)
        simp only [hHashPosPos b1, hHashPosPos b0, ↓reduceIte] at hEq
        exact hEq.symm
      vertical := fun c r hr ↦ by
        let b1 := (r.val + 1) * W + c.val
        let b0 := r.val * W + c.val
        have hb1 : b1 < B := hrcLt c ⟨r.val + 1, hr⟩
        have hb0 : b0 < B := hrcLt c r
        have hH := (hAll (hashPos b1) (hHashLt b1 hb1)).2 (hHashVal b1 hb1)
        have hxb1 : xU (hashPos b1) = c.val := by
          rw [hxU_mod b1 hb1]; dsimp only [b1]
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt c.isLt]
        have hxb0 : xU (hashPos b0) = c.val := by
          rw [hxU_mod b0 hb0]; dsimp only [b0]
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt c.isLt]
        have hjpLt : hashPos b0 < hashPos b1 := by
          have hblt : b0 < b1 := by
            dsimp only [b0, b1]; rw [Nat.add_mul, Nat.one_mul]; omega
          dsimp only [hashPos]
          exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hblt (by omega)) _
        have hjpMax : ∀ k (hk : k < hashPos b1),
            (w'[k]'(hk.trans (hHashLt b1 hb1))).val = 2 →
            xU k = xU (hashPos b1) → k ≤ hashPos b0 := by
          intro k hk hk2 hxk
          obtain ⟨b', hb', rfl⟩ := hOnlyHash k (hk.trans (hHashLt b1 hb1)) hk2
          rw [hxU_mod b' hb', hxb1] at hxk
          have hb'Lt : b' < (r.val + 1) * W + c.val := hashPos_lt_iff.mp hk
          have hqLt : b' / W ≤ r.val := by
            by_contra hgt
            have hge : r.val + 1 ≤ b' / W := by omega
            have hmul : W * (r.val + 1) ≤ W * (b' / W) := Nat.mul_le_mul_left W hge
            rw [mul_comm W (r.val + 1)] at hmul
            have := Nat.div_add_mod b' W; omega
          have hb'Le : b' ≤ b0 := by
            dsimp only [b0]
            have hmul : W * (b' / W) ≤ W * r.val := Nat.mul_le_mul_left W hqLt
            rw [mul_comm W r.val] at hmul
            have := Nat.div_add_mod b' W; omega
          exact hashPos_le_iff.mpr hb'Le
        have hEq := hH.2.2.2.2.2.2 (hashPos b0) hjpLt (hHashVal b0 hb0) (hxb0.trans hxb1.symm)
          hjpMax
        simp only [hHashPosPos b1, hHashPosPos b0, ↓reduceIte] at hEq
        exact hEq.symm }
  refine ⟨H, hHpos, R, by rw [← hw'_len, hBlen, hBW], ?_, fun c ↦ ⟨?_, ?_⟩, fun r ↦ ⟨?_, ?_⟩, ?_⟩
  · have hB1 : (H - 1) * W + (2 ^ n - 1) = B - 1 := by
      have : (H - 1) * W + W = H * W := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hHpos]
      change (H - 1) * W + (W - 1) = B - 1; omega
    have hEq := hFinLast.2
    simp only [hHashPosPos (B - 1), ← hLastHashEq, ↓reduceIte] at hEq
    simpa only [R, blkTile, hB1] using hEq
  · let b := c.val
    have hb : b < B := by simpa [b] using hrcLt c ⟨0, hHpos⟩
    have hH := (hAll (hashPos b) (hHashLt b hb)).2 (hHashVal b hb)
    have hxb : xU (hashPos b) = c.val := by rw [hxU_mod b hb, Nat.mod_eq_of_lt c.isLt]
    have hno : ∀ j (hj : j < hashPos b),
        (w'[j]'(hj.trans (hHashLt b hb))).val = 2 → xU j ≠ xU (hashPos b) := by
      intro j hj hj2
      obtain ⟨b', hb', rfl⟩ := hOnlyHash j (hj.trans (hHashLt b hb)) hj2
      have hb'Lt : b' < b := hashPos_lt_iff.mp hj
      rw [hxU_mod b' hb', hxb, Nat.mod_eq_of_lt (by omega)]; omega
    have hnb := hH.2.2.2.2.2.1 hno
    have hpt : decide (0 < hashPos b ∧ 3 ≤ (w'[hashPos b - 1]'(by have := hHashLt b hb; omega)).val)
        = true := decide_eq_true ⟨hHashPosPos b, hTilePosGe b hb⟩
    by_contra hne; apply hnb; refine ⟨hpt, ?_⟩
    simpa only [R, blkTile, Nat.zero_mul, Nat.zero_add, hHashPosPos b, ↓reduceIte] using hne
  · by_cases hlastCol : c.val = W - 1
    · have hB1 : (H - 1) * W + c.val = B - 1 := by
        have : (H - 1) * W + W = H * W := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hHpos]
        omega
      by_contra hne; apply hTopLast
      have hposL : 0 < w'.length - 1 := by rw [← hLastHashEq]; exact hHashPosPos (B - 1)
      have hgeL : 3 ≤ (w'[w'.length - 1 - 1]'(by omega)).val := by
        simpa only [← hLastHashEq] using hTilePosGe (B - 1) (by omega)
      refine ⟨decide_eq_true ⟨hposL, hgeL⟩, ?_⟩
      simpa only [R, blkTile, hB1, ← hLastHashEq, hHashPosPos (B - 1), ↓reduceIte] using hne
    · by_contra hne
      let bc := (H - 1) * W + c.val
      have hbcLtB : bc < B := hrcLt c ⟨H - 1, Nat.sub_lt hHpos Nat.one_pos⟩
      have hB1 : (H - 1) * W + (W - 1) = B - 1 := by
        have : (H - 1) * W + W = H * W := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hHpos]
        omega
      have hbcLtLast : hashPos bc < w'.length - 1 := by
        rw [← hLastHashEq]; exact hashPos_lt_iff.mpr (by dsimp only [bc]; omega)
      let S := (Finset.range (w'.length - 1)).filter fun k ↦
        (w'.getD k ⟨0, by omega⟩).val = 2 ∧
          (((0 < k ∧ 3 ≤ (w'.getD (k - 1) ⟨0, by omega⟩).val) ∧
            (symTile inst.tiles (w'.getD (k - 1) ⟨0, by omega⟩).val).top ≠ 0) ∨ xU k = 0)
      have hbcMem : hashPos bc ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hbcLtLast, ?_, Or.inl ⟨⟨hHashPosPos bc,
          ?_⟩, ?_⟩⟩
        · rw [getD_eq_getElem _ _ (by omega)]; exact hHashVal bc hbcLtB
        · rw [getD_eq_getElem _ _ (by omega)]; exact hTilePosGe bc hbcLtB
        · rw [getD_eq_getElem _ _ (by omega)]; exact hne
      have hsne : S.Nonempty := ⟨hashPos bc, hbcMem⟩
      let je := S.max' hsne
      have hjeMem := Finset.mem_filter.mp (Finset.max'_mem S hsne)
      have hjeLt : je < w'.length - 1 := Finset.mem_range.mp hjeMem.1
      have hjeGe : hashPos bc ≤ je := Finset.le_max' S _ hbcMem
      have hjeP : (w'[je]'(by omega)).val = 2 ∧
          (((0 < je ∧ 3 ≤ (w'[je - 1]'(by omega)).val) ∧
            (symTile inst.tiles (w'[je - 1]'(by omega)).val).top ≠ 0) ∨ xU je = 0) := by
        have h2 := hjeMem.2
        rw [getD_eq_getElem _ _ (by omega), getD_eq_getElem _ _ (by omega)] at h2
        exact h2
      have hjeMax : ∀ k (hk : k < w'.length - 1), (w'[k]'(by omega)).val = 2 ∧
          (((0 < k ∧ 3 ≤ (w'[k - 1]'(by omega)).val) ∧
            (symTile inst.tiles (w'[k - 1]'(by omega)).val).top ≠ 0) ∨ xU k = 0) →
          k ≤ je := fun k hk hkP ↦ Finset.le_max' S k (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr hk, by
              rw [getD_eq_getElem _ _ (by omega), getD_eq_getElem _ _ (by omega)]; exact hkP⟩)
      have hnt := hEtop je hjeLt hjeP hjeMax
      obtain ⟨bj, hbjLt, hjeEq⟩ := hOnlyHash je (by omega) hjeP.1
      rw [hjeEq] at hjeGe hjeLt
      have hbcLeBj : bc ≤ bj := hashPos_le_iff.mp hjeGe
      have hbjLtLast : bj < B - 1 := hashPos_lt_iff.mp (hLastHashEq.symm ▸ hjeLt)
      rcases hjeP.2 with ⟨⟨h0, h3⟩, htop⟩ | hx0
      · exact hnt ⟨h0, h3, htop⟩
      · rw [hjeEq, hxU_mod bj hbjLt] at hx0
        have hbjEq : bj = (H - 1) * W + (bj - (H - 1) * W) := by dsimp only [bc] at hbcLeBj; omega
        have hremLt : bj - (H - 1) * W < W := by omega
        have hmod : bj % W = bj - (H - 1) * W := by
          conv_lhs => rw [hbjEq]
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hremLt]
        have heq : bj = bc := by dsimp only [bc] at hbcLeBj ⊢; omega
        have hjeBc : je = hashPos bc := by rw [hjeEq, heq]
        have hidx : w'[je - 1]'(by omega) =
            w'[hashPos bc - 1]'(by have := hHashLt bc hbcLtB; omega) := by congr 1; omega
        exact hnt ⟨by rw [hjeBc]; exact hHashPosPos bc,
          by rw [hidx]; exact hTilePosGe bc hbcLtB,
          by rw [hidx]; exact hne⟩
  · let b := r.val * W
    have hb : b < B := hrcLt ⟨0, hWpos⟩ r
    have hH := (hAll (hashPos b) (hHashLt b hb)).2 (hHashVal b hb)
    have hxb : xU (hashPos b) = 0 := by rw [hxU_mod b hb]; exact Nat.mul_mod_left r.val W
    have hnl := hH.2.2.1 hxb
    have hpt : decide (0 < hashPos b ∧ 3 ≤ (w'[hashPos b - 1]'(by have := hHashLt b hb; omega)).val)
        = true := decide_eq_true ⟨hHashPosPos b, hTilePosGe b hb⟩
    by_contra hne; apply hnl; refine ⟨hpt, ?_⟩
    simpa only [R, blkTile, Nat.add_zero, hHashPosPos b, ↓reduceIte] using hne
  · let b := r.val * W + (W - 1)
    have hb : b < B := hrcLt ⟨W - 1, Nat.sub_lt hWpos Nat.one_pos⟩ r
    have hH := (hAll (hashPos b) (hHashLt b hb)).2 (hHashVal b hb)
    have hxb : xU (hashPos b) = W - 1 := by
      rw [hxU_mod b hb]; dsimp only [b]
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hnr := hH.2.2.2.1 hxb
    have hpt : decide (0 < hashPos b ∧ 3 ≤ (w'[hashPos b - 1]'(by have := hHashLt b hb; omega)).val)
        = true := decide_eq_true ⟨hHashPosPos b, hTilePosGe b hb⟩
    by_contra hne; apply hnr; refine ⟨hpt, ?_⟩
    simpa only [R, blkTile, hHashPosPos b, ↓reduceIte] using hne
  · intro hstr c r hc
    let b := r.val * W + c.val
    have hb : b < B := hrcLt c r
    have hH := (hAll (hashPos b) (hHashLt b hb)).2 (hHashVal b hb)
    have hxb : xU (hashPos b) = c.val := by
      rw [hxU_mod b hb]; dsimp only [b]
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt c.isLt]
    have hst := (hH.2.2.2.2.1 hstr (by omega)).2
    simpa only [R, blkTile, hHashPosPos b, ↓reduceIte] using hst

/-- **Completeness of `tilingToUHAT`**: every valid `2^n × H` tiling `R` of `inst` (satisfying the
strict interior-wall condition when `strictWalls = true`) yields an accepted word of
`tilingToUHAT strictWalls inst`. -/
theorem tilingToUHAT_complete (strictWalls : Bool) (inst : ExpTilingInstance)
    (hvalid : 0 < inst.n ∧ inst.finalTile ∈ inst.tiles)
    (H : ℕ) (hH : 0 < H) (R : WangTile.Rectangle inst.tiles (2 ^ inst.n) H)
    (hFin : R.tile ⟨2 ^ inst.n - 1, Nat.sub_lt (Nat.two_pow_pos inst.n) Nat.one_pos⟩
        ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩ = inst.finalTile)
    (hTopBot : ∀ i : Fin (2 ^ inst.n),
      (R.tile i ⟨0, hH⟩).bottom = 0 ∧
      (R.tile i ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩).top = 0)
    (hLeftRight : ∀ j : Fin H,
      (R.tile ⟨0, Nat.two_pow_pos inst.n⟩ j).left = 0 ∧
      (R.tile ⟨2 ^ inst.n - 1, Nat.sub_lt (Nat.two_pow_pos inst.n) Nat.one_pos⟩ j).right = 0)
    (hStrict : strictWalls = true →
      ∀ (i : Fin (2 ^ inst.n)) (j : Fin H), i.val + 1 < 2 ^ inst.n → (R.tile i j).right ≠ 0) :
    (tilingToUHAT strictWalls inst).language.Nonempty := by
  have hAlph := tilingToUHAT_alphSize_of_valid strictWalls inst hvalid.1 hvalid.2
  let n := inst.n
  let W := 2 ^ n
  have hWpos : 0 < W := Nat.two_pow_pos n
  have hWge2 : 2 ≤ W := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hvalid.1
  let B := H * W
  have hBpos : 0 < B := Nat.mul_pos hH hWpos
  let tileIdx (b : ℕ) (hb : b < B) : Fin inst.tiles.length :=
    let c : Fin W := ⟨b % W, Nat.mod_lt b hWpos⟩
    let r : Fin H := ⟨b / W, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hb)⟩
    ⟨inst.tiles.idxOf (R.tile c r), List.idxOf_lt_length_of_mem (R.mem c r)⟩
  have hTileAt : ∀ b (hb : b < B),
      inst.tiles[(tileIdx b hb).val] =
        R.tile ⟨b % W, Nat.mod_lt b hWpos⟩
          ⟨b / W, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hb)⟩ := fun b hb ↦
    List.getElem_idxOf _
  let w' : List (Fin (inst.tiles.length + 3)) :=
    (List.range (B * (n + 2))).map fun i ↦
      let b := i / (n + 2)
      let o := i % (n + 2)
      if ho : o < n then
        ⟨if (b % W).testBit o then 1 else 0, by split_ifs <;> omega⟩
      else if ho' : o = n then
        if hb : b < B then ⟨(tileIdx b hb).val + 3, by have := (tileIdx b hb).isLt; omega⟩
        else ⟨0, by omega⟩
      else ⟨2, by omega⟩
  have hw'_len : w'.length = B * (n + 2) := by simp [w']
  have hL' : 0 < w'.length := by rw [hw'_len]; exact Nat.mul_pos hBpos (by omega)
  have hw'_get : ∀ i (hi : i < w'.length),
      (w'[i]'hi).val =
        if i % (n + 2) < n then
          if ((i / (n + 2)) % W).testBit (i % (n + 2)) then 1 else 0
        else if i % (n + 2) = n then
          if hb : i / (n + 2) < B then (tileIdx (i / (n + 2)) hb).val + 3 else 0
        else 2 := fun i hi ↦ by
    have hlt : i < B * (n + 2) := by omega
    simp only [w', List.getElem_map, List.getElem_range]
    split_ifs <;> rfl
  let hashPos (b : ℕ) : ℕ := b * (n + 2) + (n + 1)
  have hHashLt : ∀ b, b < B → hashPos b < w'.length := fun b hb ↦ by
    dsimp only [hashPos]; rw [hw'_len]
    have : (b + 1) * (n + 2) ≤ B * (n + 2) := Nat.mul_le_mul_right _ hb
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hHashVal : ∀ b (hb : b < B), (w'[hashPos b]'(hHashLt b hb)).val = 2 := fun b hb ↦ by
    rw [hw'_get]; dsimp only [hashPos]
    have hm : (b * (n + 2) + (n + 1)) % (n + 2) = n + 1 := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [hm]; split_ifs <;> omega
  have hOnlyHash : ∀ i (hi : i < w'.length), (w'[i]'hi).val = 2 →
      ∃ b < B, i = hashPos b := fun i hi hi2 ↦ by
    rw [hw'_get] at hi2
    have hmod : i % (n + 2) = n + 1 := by
      have hlt : i % (n + 2) < n + 2 := Nat.mod_lt _ (by omega)
      split_ifs at hi2 <;> omega
    refine ⟨i / (n + 2), Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega), ?_⟩
    dsimp only [hashPos]
    have hdm := Nat.div_add_mod i (n + 2)
    rw [mul_comm (i / (n + 2)) (n + 2)]; omega
  have hTileVal : ∀ b (hb : b < B),
      (w'[b * (n + 2) + n]'(by have := hHashLt b hb; dsimp only [hashPos] at this; omega)).val =
        (tileIdx b hb).val + 3 := by
    intro b hb
    rw [hw'_get]
    have hm : (b * (n + 2) + n) % (n + 2) = n := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hd : (b * (n + 2) + n) / (n + 2) = b := by
      rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    rw [hm, hd]; simp [hb]
  have hSymTileHash : ∀ b (hb : b < B),
      symTile inst.tiles (w'[hashPos b - 1]'(by have := hHashLt b hb; omega)).val =
        R.tile ⟨b % W, Nat.mod_lt b hWpos⟩
          ⟨b / W, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hb)⟩ := fun b hb ↦ by
    have heq : hashPos b - 1 = b * (n + 2) + n := by dsimp only [hashPos]; omega
    simp only [heq, hTileVal b hb]
    rw [symTile_of_ge (Nat.le_add_left 3 _), Nat.add_sub_cancel,
      getD_eq_getElem _ _ (tileIdx b hb).isLt]
    exact hTileAt b hb
  obtain ⟨xU, _, hxU_bits, _, hComp⟩ := tilingToUHAT_pipeline_spec strictWalls inst hvalid w' hL'
  have hxU_hash : ∀ b (hb : b < B), xU (hashPos b) = b % W := fun b hb ↦ by
    have hi := hHashLt b hb
    rw [hxU_bits (hashPos b) hi (by dsimp only [hashPos]; omega) (by dsimp only [hashPos]; omega)]
    apply nat_eq_of_testBit_lt (bitsVal_lt_two_pow n _) (Nat.mod_lt b hWpos)
    intro k hk
    rw [testBit_bitsVal n _ hk]
    have hpos : hashPos b - 1 - n + k = b * (n + 2) + k := by dsimp only [hashPos]; omega
    rw [hpos, getD_eq_getElem _ _ (by have := hHashLt b hb; dsimp only [hashPos] at this; omega),
      hw'_get]
    have hm : (b * (n + 2) + k) % (n + 2) = k := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hd : (b * (n + 2) + k) / (n + 2) = b := by
      rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    rw [hm, hd]; simp only [hk, ↓reduceIte]
    cases (b % W).testBit k <;> simp
  have hLastHashEq : hashPos (B - 1) = w'.length - 1 := by
    dsimp only [hashPos]; rw [hw'_len]
    have : (B - 1) * (n + 2) + (n + 2) = B * (n + 2) := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hBpos]
    omega
  have hB1 : B - 1 = (H - 1) * W + (W - 1) := by
    have : (H - 1) * W + W = H * W := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hH]
    omega
  have hTopRow : ∀ c (hc : c < W),
      (symTile inst.tiles (w'[hashPos ((H - 1) * W + c) - 1]'(by
        have hlt : (H - 1) * W + c < B := by
          have : (H - 1) * W + W = H * W := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hH]
          omega
        have := hHashLt _ hlt; omega)).val).top = 0 := fun c hc ↦ by
    have hlt : (H - 1) * W + c < B := by
      have : (H - 1) * W + W = H * W := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hH]
      omega
    rw [hSymTileHash ((H - 1) * W + c) hlt]
    have hf1 : (⟨((H - 1) * W + c) % W, Nat.mod_lt _ hWpos⟩ : Fin W) = ⟨c, hc⟩ :=
      Fin.ext (by dsimp only; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc])
    have hf2 : (⟨((H - 1) * W + c) / W,
        Nat.div_lt_of_lt_mul (by
          dsimp only [B] at hlt; rw [mul_comm H W] at hlt; exact hlt)⟩ :
        Fin H) = ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩ :=
      Fin.ext (by
        dsimp only; rw [mul_comm (H - 1) W, Nat.mul_add_div hWpos, Nat.div_eq_of_lt hc,
          Nat.add_zero])
    rw [hf1, hf2]; exact (hTopBot ⟨c, hc⟩).2
  refine ⟨w'.map (Fin.cast hAlph.symm), hComp ⟨?_, ?_, ?_⟩⟩
  · -- `AllPos`
    intro i hi
    refine ⟨⟨fun hh ↦ ?_, fun ht ↦ ?_⟩, fun hh ↦ ?_⟩
    · obtain ⟨b, hb, rfl⟩ := hOnlyHash i hi hh
      have heq : hashPos b - 1 = b * (n + 2) + n := by dsimp only [hashPos]; omega
      refine ⟨by dsimp only [hashPos]; omega, ?_⟩
      simp only [heq, hTileVal b hb]; omega
    · rw [hw'_get] at ht
      have hm : i % (n + 2) = n := by
        have hlt : i % (n + 2) < n + 2 := Nat.mod_lt _ (by omega)
        split_ifs at ht <;> omega
      let b := i / (n + 2)
      have hb : b < B := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
      have hiEq : i = b * (n + 2) + n := by
        have hdm := Nat.div_add_mod i (n + 2)
        rw [mul_comm] at hdm; dsimp only [b]; omega
      refine ⟨by omega, fun r hr ↦ ?_, ?_⟩
      · have hpos : i - (r + 1) = b * (n + 2) + (n - 1 - r) := by omega
        rw [getD_eq_getElem _ _ (by omega), hw'_get]
        have hm' : (i - (r + 1)) % (n + 2) = n - 1 - r := by
          rw [hpos, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [hm']; split_ifs <;> omega
      · by_cases hb0 : b = 0
        · left; rw [hb0, Nat.zero_mul, Nat.zero_add] at hiEq; exact hiEq
        · right
          have hpos : i - (n + 1) = hashPos (b - 1) := by
            dsimp only [hashPos]
            have : (b - 1) * (n + 2) + (n + 2) = b * (n + 2) := by
              rw [← Nat.add_one_mul, Nat.sub_add_cancel (Nat.pos_of_ne_zero hb0)]
            omega
          rw [getD_eq_getElem _ _ (by omega)]
          have hget : w'[i - (n + 1)]'(by omega) =
              w'[hashPos (b - 1)]'(hHashLt (b - 1) (by omega)) := by congr 1
          rw [hget]; exact hHashVal (b - 1) (by omega)
    · obtain ⟨b, hb, rfl⟩ := hOnlyHash i hi hh
      have hxb := hxU_hash b hb
      have hPosB : 0 < hashPos b := by dsimp only [hashPos]; omega
      have hT := hSymTileHash b hb
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro hno
        have hb0 : b = 0 := by
          by_contra hne
          exact hno (hashPos (b - 1)) (hashPos_lt_iff.mpr (by omega))
            (hHashVal (b - 1) (by omega))
        subst hb0; simpa using hxb
      · intro jp hjp hjp2 hjpMax
        obtain ⟨bp, hbp, rfl⟩ := hOnlyHash jp (hjp.trans hi) hjp2
        have hbpLt : bp < b := hashPos_lt_iff.mp hjp
        have hbpEq : bp = b - 1 := by
          have hle := hjpMax (hashPos (b - 1)) (hashPos_lt_iff.mpr (by omega))
            (hHashVal (b - 1) (by omega))
          have hge := hashPos_le_iff.mp hle
          omega
        subst hbpEq
        refine ⟨by rw [hxb, hxU_hash (b - 1) (by omega), Nat.mod_add_mod,
            Nat.sub_add_cancel (by omega)], fun hxpos ↦ ?_⟩
        have hPosP : 0 < hashPos (b - 1) := by dsimp only [hashPos]; omega
        simp only [hPosB, hPosP, ↓reduceIte, hT, hSymTileHash (b - 1) (by omega)]
        have hcPos : 0 < b % W := by omega
        have hmodLt : b % W < W := Nat.mod_lt b hWpos
        have hsubLt : b % W - 1 < W := by omega
        have hbW : b < W * H := by dsimp only [B] at hb; rw [mul_comm]; exact hb
        have hEqDiv : (b - 1) / W = b / W := by
          have h1 := Nat.div_add_mod b W
          have : b - 1 = W * (b / W) + (b % W - 1) := by omega
          conv_lhs => rw [this]
          rw [Nat.mul_add_div hWpos, Nat.div_eq_of_lt hsubLt, Nat.add_zero]
        have hEqMod : (b - 1) % W = b % W - 1 := by
          have h1 := Nat.div_add_mod b W
          have : b - 1 = W * (b / W) + (b % W - 1) := by omega
          conv_lhs => rw [this]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hsubLt]
        have hHor := R.horizontal ⟨b % W - 1, hsubLt⟩
          ⟨b / W, Nat.div_lt_of_lt_mul hbW⟩ (by change b % W - 1 + 1 < W; omega)
        have hf1 : (⟨b % W - 1 + 1, by omega⟩ : Fin W) = ⟨b % W, hmodLt⟩ :=
          Fin.ext (by dsimp only; omega)
        have hf2 : (⟨(b - 1) % W, Nat.mod_lt _ hWpos⟩ : Fin W) = ⟨b % W - 1, hsubLt⟩ :=
          Fin.ext hEqMod
        have hf3 : (⟨(b - 1) / W,
            Nat.div_lt_of_lt_mul (by omega)⟩ : Fin H) =
            ⟨b / W, Nat.div_lt_of_lt_mul hbW⟩ := Fin.ext hEqDiv
        rw [hf2, hf3, ← hf1]; exact hHor.symm
      · intro hx0 ⟨_, hne⟩
        have hbm : b % W = 0 := by omega
        simp only [hPosB, ↓reduceIte, hT] at hne
        have hf : (⟨b % W, Nat.mod_lt b hWpos⟩ : Fin W) = ⟨0, hWpos⟩ := Fin.ext hbm
        rw [hf] at hne; exact hne (hLeftRight _).1
      · intro hxL ⟨_, hne⟩
        change xU (hashPos b) = W - 1 at hxL
        have hbm : b % W = W - 1 := by omega
        simp only [hPosB, ↓reduceIte, hT] at hne
        have hf : (⟨b % W, Nat.mod_lt b hWpos⟩ : Fin W) = ⟨W - 1, by omega⟩ := Fin.ext hbm
        rw [hf] at hne; exact hne (hLeftRight _).2
      · intro hstr hlt
        change xU (hashPos b) + 1 < W at hlt
        have heq : hashPos b - 1 = b * (n + 2) + n := by dsimp only [hashPos]; omega
        refine ⟨decide_eq_true ⟨hPosB, by simp only [heq, hTileVal b hb]; omega⟩, ?_⟩
        simp only [hPosB, ↓reduceIte, hT]
        exact hStrict hstr _ _ (by change b % W + 1 < W; omega)
      · intro hno ⟨_, hne⟩
        have hr0 : b / W = 0 := by
          by_contra hne0
          have hgeW : W ≤ b := by
            have h1 := Nat.div_add_mod b W
            have h2 : W * 1 ≤ W * (b / W) := Nat.mul_le_mul_left W (Nat.pos_of_ne_zero hne0)
            omega
          have hprevLt : b - W < b := by omega
          have hjpLt : hashPos (b - W) < hashPos b := hashPos_lt_iff.mpr hprevLt
          have hmodEq : (b - W) % W = b % W := by
            have := Nat.div_add_mod b W
            have : b - W = W * (b / W - 1) + b % W := by
              have h1 : W * (b / W - 1) + W = W * (b / W) := by
                rw [← Nat.mul_add_one, Nat.sub_add_cancel (Nat.pos_of_ne_zero hne0)]
              omega
            conv_lhs => rw [this]
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt b hWpos)]
          exact hno (hashPos (b - W)) hjpLt (hHashVal (b - W) (by omega))
            (by rw [hxU_hash (b - W) (by omega), hxb, hmodEq])
        simp only [hPosB, ↓reduceIte, hT] at hne
        have hbW : b < W * H := by dsimp only [B] at hb; rw [mul_comm]; exact hb
        have hf : (⟨b / W, Nat.div_lt_of_lt_mul hbW⟩ : Fin H) = ⟨0, hH⟩ := Fin.ext hr0
        rw [hf] at hne; exact hne (hTopBot _).1
      · intro jv hjv hjv2 hjvx hjvMax
        obtain ⟨bv, hbv, rfl⟩ := hOnlyHash jv (hjv.trans hi) hjv2
        have hbvLt : bv < b := hashPos_lt_iff.mp hjv
        have hmodEq : bv % W = b % W := by rw [← hxU_hash bv hbv, ← hxb, hjvx]
        have hdivLt : bv / W < b / W := by
          have h1 := Nat.div_add_mod bv W
          have h2 := Nat.div_add_mod b W
          by_contra hge
          have hle : W * (b / W) ≤ W * (bv / W) := Nat.mul_le_mul_left W (by omega)
          omega
        have h1leDiv : 1 ≤ b / W := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hdivLt)
        have hgeW : W ≤ b := by
          have h1 := Nat.div_add_mod b W
          have h2 : W * 1 ≤ W * (b / W) := Nat.mul_le_mul_left W h1leDiv
          omega
        have hprevGe : b - W ≤ bv := by
          have hle := hjvMax (hashPos (b - W)) (hashPos_lt_iff.mpr (by omega))
            (hHashVal (b - W) (by omega)) (by
              rw [hxU_hash (b - W) (by omega), hxb]
              have := Nat.div_add_mod b W
              have : b - W = W * (b / W - 1) + b % W := by
                have h1 : W * (b / W - 1) + W = W * (b / W) := by
                  rw [← Nat.mul_add_one, Nat.sub_add_cancel h1leDiv]
                omega
              conv_lhs => rw [this]
              rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt b hWpos)])
          exact hashPos_le_iff.mp hle
        have hdivEq : bv / W + 1 = b / W := by
          have h1 := Nat.div_add_mod bv W
          have h2 := Nat.div_add_mod b W
          by_contra hne
          have hle : W * (bv / W + 2) ≤ W * (b / W) := Nat.mul_le_mul_left W (by omega)
          rw [Nat.mul_add] at hle; omega
        have hPosV : 0 < hashPos bv := by dsimp only [hashPos]; omega
        simp only [hPosB, hPosV, ↓reduceIte, hT, hSymTileHash bv hbv]
        have hbvW : bv < W * H := by dsimp only [B] at hbv; rw [mul_comm]; exact hbv
        have hbW : b < W * H := by dsimp only [B] at hb; rw [mul_comm]; exact hb
        have hbDivLt : b / W < H := Nat.div_lt_of_lt_mul hbW
        have hVert := R.vertical ⟨bv % W, Nat.mod_lt bv hWpos⟩
          ⟨bv / W, Nat.div_lt_of_lt_mul hbvW⟩
          (by dsimp only; omega)
        have hf1 : (⟨b % W, Nat.mod_lt b hWpos⟩ : Fin W) = ⟨bv % W, Nat.mod_lt bv hWpos⟩ :=
          Fin.ext hmodEq.symm
        have hf2 : (⟨b / W, hbDivLt⟩ : Fin H) =
            ⟨bv / W + 1, by omega⟩ := Fin.ext hdivEq.symm
        rw [hf1, hf2]; exact hVert.symm
  · -- `LastCond`
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa only [← hLastHashEq] using hHashVal (B - 1) (by omega)
    · rw [← hLastHashEq, hxU_hash (B - 1) (by omega), hB1, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt (by omega)]
    · have hPosL : 0 < w'.length - 1 := by rw [← hLastHashEq]; dsimp only [hashPos]; omega
      have heqL : hashPos (B - 1) - 1 = (B - 1) * (n + 2) + n := by dsimp only [hashPos]; omega
      refine ⟨decide_eq_true ⟨hPosL, by
        simp only [← hLastHashEq, heqL, hTileVal (B - 1) (by omega)]; omega⟩, ?_⟩
      simp only [← hLastHashEq, hSymTileHash (B - 1) (by omega)]
      have hPosB1 : 0 < hashPos (B - 1) := by dsimp only [hashPos]; omega
      simp only [hPosB1, ↓reduceIte]
      have hf1 : (⟨(B - 1) % W, Nat.mod_lt _ hWpos⟩ : Fin W) =
          ⟨W - 1, Nat.sub_lt hWpos Nat.one_pos⟩ :=
        Fin.ext (by dsimp only; rw [hB1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)])
      have hB1W : B - 1 < W * H := by
        have hBW' : B = W * H := mul_comm H W
        omega
      have hf2 : (⟨(B - 1) / W, Nat.div_lt_of_lt_mul hB1W⟩ : Fin H) =
          ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩ :=
        Fin.ext (by
          dsimp only; rw [hB1, mul_comm (H - 1) W, Nat.mul_add_div hWpos,
            Nat.div_eq_of_lt (by omega), Nat.add_zero])
      rw [hf1, hf2]; exact hFin
    · intro ⟨_, hne⟩
      simp only [← hLastHashEq, hB1] at hne
      exact hne (hTopRow (W - 1) (by omega))
    · intro je hje hjeP hjeMax
      obtain ⟨bj, hbj, rfl⟩ := hOnlyHash je (by omega) hjeP.1
      have h0Lt : hashPos ((H - 1) * W) < w'.length - 1 := by
        rw [← hLastHashEq, hB1]; exact hashPos_lt_iff.mpr (by omega)
      have h0Le : hashPos ((H - 1) * W) ≤ hashPos bj := hjeMax (hashPos ((H - 1) * W)) h0Lt
        ⟨hHashVal ((H - 1) * W) (by omega),
          Or.inr (by rw [hxU_hash ((H - 1) * W) (by omega)]; exact Nat.mul_mod_left (H - 1) W)⟩
      have hbjGe : (H - 1) * W ≤ bj := hashPos_le_iff.mp h0Le
      have hbjLt : bj < B - 1 := hashPos_lt_iff.mp (hLastHashEq.symm ▸ hje)
      let c := bj - (H - 1) * W
      have hcLt : c < W := by omega
      have hbjEq : bj = (H - 1) * W + c := by omega
      intro ⟨_, _, hne⟩
      simp only [hbjEq] at hne
      exact hne (hTopRow c hcLt)
  · -- Existence witness `k0 = hashPos ((H - 1) * W) < last` with `w'[k0] = 2 ∧ xU k0 = 0`
    refine ⟨hashPos ((H - 1) * W), ?_, ?_, ?_⟩
    · rw [← hLastHashEq, hB1]; exact hashPos_lt_iff.mpr (by omega)
    · exact hHashVal ((H - 1) * W) (by omega)
    · rw [hxU_hash ((H - 1) * W) (by omega)]; exact Nat.mul_mod_left (H - 1) W

/-- Exact reduction equivalence `HasExpTiling inst ↔ (tilingToUHAT false inst).language.Nonempty`.
-/
theorem hasExpTiling_iff_tilingToUHAT_nonempty (inst : ExpTilingInstance) :
    HasExpTiling inst ↔ (tilingToUHAT false inst).language.Nonempty := by
  by_cases hvalid : 0 < inst.n ∧ inst.finalTile ∈ inst.tiles
  · constructor
    · rintro ⟨_, _, H, hH, R, hFin, hTB, hLR⟩
      exact tilingToUHAT_complete false inst hvalid H hH R hFin hTB hLR (by simp)
    · rintro ⟨w, hw⟩
      obtain ⟨H, hH, R, _, hFin, hTB, hLR, _⟩ := tilingToUHAT_sound false inst hvalid w hw
      exact ⟨hvalid.1, hvalid.2, H, hH, R, hFin, hTB, hLR⟩
  · have hT := tilingToUHAT_of_invalid false inst hvalid
    rw [hT, language_emptyUHAT]
    exact ⟨fun ⟨hn, hf, _⟩ ↦ absurd ⟨hn, hf⟩ hvalid, fun ⟨_, hw⟩ ↦ hw.elim⟩

/-! ### Proposition 8 (`prop:UHAT-hardness`) & Corollary 10 (L590–593) -/

/-- **Proposition 8 (`prop:UHAT-hardness`)**: the non-emptiness problem for UHATs is
`EXPSPACE`-hard under polynomial-time many-one reductions. -/
theorem uhatNonEmpty_expspaceHard :
    PolyTimeHard @Cslib.Complexity.EXPSPACE encUHAT UHATNonEmpty := by
  have hRed : PolyTimeReducible encExpTilingInstance encUHAT ExpTilingProblem UHATNonEmpty :=
    ⟨tilingToUHAT false, polyTime_tilingToUHAT false, fun inst ↦
      ⟨fun h ↦ ⟨wellFormed_tilingToUHAT false inst,
          (hasExpTiling_iff_tilingToUHAT_nonempty inst).mp h⟩,
       fun ⟨_, h⟩ ↦ (hasExpTiling_iff_tilingToUHAT_nonempty inst).mpr h⟩⟩
  exact expTilingProblem_expspaceHard.trans hRed

/-- **Corollary 10 (L590–593), strict-future rightmost case**: non-emptiness for UHATs using only
strict future masking and rightmost tie-breaking is `EXPSPACE`-hard. -/
theorem strictFutureRightmostUHATNonEmpty_expspaceHard :
    PolyTimeHard @Cslib.Complexity.EXPSPACE encUHAT StrictFutureRightmostUHATNonEmpty := by
  have hRed : PolyTimeReducible encExpTilingInstance encUHAT ExpTilingProblem
      StrictFutureRightmostUHATNonEmpty :=
    ⟨tilingToUHAT false, polyTime_tilingToUHAT false, fun inst ↦
      ⟨fun h ↦ ⟨wellFormed_tilingToUHAT false inst, usesOnlyMaskTie_tilingToUHAT false inst,
          (hasExpTiling_iff_tilingToUHAT_nonempty inst).mp h⟩,
       fun ⟨_, _, h⟩ ↦ (hasExpTiling_iff_tilingToUHAT_nonempty inst).mpr h⟩⟩
  exact expTilingProblem_expspaceHard.trans hRed

/-- **Corollary 10 (L590–593), strict-past leftmost case**: non-emptiness for UHATs using only
strict past masking and leftmost tie-breaking is `EXPSPACE`-hard (via `UHAT.reverse`). -/
theorem strictPastLeftmostUHATNonEmpty_expspaceHard :
    PolyTimeHard @Cslib.Complexity.EXPSPACE encUHAT StrictPastLeftmostUHATNonEmpty := by
  have hRed : PolyTimeReducible encUHAT encUHAT StrictFutureRightmostUHATNonEmpty
      StrictPastLeftmostUHATNonEmpty :=
    ⟨UHAT.reverse, polyTime_uhat_reverse, fun T ↦ by
      constructor
      · rintro ⟨hWF, hMT, w, hw⟩
        refine ⟨T.wellFormed_reverse hWF, T.usesOnlyMaskTie_reverse hMT, w.reverse, ?_⟩
        have hw' : w ∈ T.language := hw
        exact (T.mem_language_reverse w.reverse).mpr (by simpa using hw')
      · rintro ⟨hWFr, hMTr, w, hw⟩
        have hWF : T.WellFormed := by
          have := T.reverse.wellFormed_reverse hWFr; simpa using this
        have hMT : T.UsesOnlyMaskTie .strictFuture .rightmost := by
          have := T.reverse.usesOnlyMaskTie_reverse hMTr
          simpa using this
        refine ⟨hWF, hMT, w.reverse, (T.mem_language_reverse w).mp hw⟩⟩
  exact strictFutureRightmostUHATNonEmpty_expspaceHard.trans hRed

/-! ### Doubly Exponential Shortest-Word Lower Bound for `binaryCounterUHAT` -/

/-- For every `n > 0`, `binaryCounterUHAT n` accepts at least one word. -/
theorem binaryCounterUHAT_nonempty (n : ℕ) (hn : 0 < n) :
    (binaryCounterUHAT n).language.Nonempty := by
  have hfin : binaryCounterFinalTile ∈ binaryCounterTiles := binaryCounterFinalTile_mem_tiles
  obtain ⟨m, hm, R, hFin, hTB, hLR, hStr⟩ := binaryCounter_exists_strict hn
  exact tilingToUHAT_complete true (binaryCounterTiling n) ⟨hn, hfin⟩ m hm R hFin hTB hLR
    (fun _ ↦ hStr)

/-- **Doubly exponential shortest-word bound**: every word accepted by `binaryCounterUHAT n`
(for `n > 0`) has length at least `2 ^ (2 ^ n)`. -/
theorem binaryCounterUHAT_word_length_ge (n : ℕ) (hn : 0 < n)
    (w : List (Fin (binaryCounterUHAT n).alphSize))
    (hw : w ∈ (binaryCounterUHAT n).language) :
    2 ^ (2 ^ n) ≤ w.length := by
  have hfin : binaryCounterFinalTile ∈ binaryCounterTiles := binaryCounterFinalTile_mem_tiles
  obtain ⟨H, hH, R, hLen, _, hTB, hLR, hStr⟩ :=
    tilingToUHAT_sound true (binaryCounterTiling n) ⟨hn, hfin⟩ w hw
  have hHge : 2 ^ (2 ^ n) + 1 ≤ H :=
    binaryCounter_height_ge hn hH R (fun i ↦ (hTB i).1) (fun i ↦ (hTB i).2) hLR (hStr rfl)
  change w.length = H * 2 ^ n * (n + 2) at hLen
  have h1 : 1 ≤ 2 ^ n * (n + 2) := Nat.mul_pos (Nat.two_pow_pos n) (by omega)
  calc 2 ^ (2 ^ n) ≤ H := by omega
    _ = H * 1 := (Nat.mul_one H).symm
    _ ≤ H * (2 ^ n * (n + 2)) := Nat.mul_le_mul_left H h1
    _ = w.length := by rw [hLen]; ring

end Papers.arxiv_2510_19315
