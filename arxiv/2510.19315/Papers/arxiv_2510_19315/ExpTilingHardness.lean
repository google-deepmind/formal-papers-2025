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

public import Papers.arxiv_2510_19315.Defs
public import Papers.arxiv_2510_19315.ExpTilingMembership
public import CslibFrontier.Computability.Complexity.Reduction
import Papers.arxiv_2510_19315.ExpTilingTMGadgets
import Papers.arxiv_2510_19315.ExpTilingTMStep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Exponential-Space Hardness and Completeness of the `2^n`-Tiling Problem

This module proves Proposition 7 (`prop:tiling`) of `arXiv:2510.19315v3`:
- `expTilingProblem_expspaceHard`: `ExpTilingProblem` is `EXPSPACE`-hard under polynomial-time
  many-one reductions.
- `expTilingProblem_expspaceComplete`: `ExpTilingProblem` is `EXPSPACE`-complete.
-/

public section

namespace Papers.arxiv_2510_19315

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM ExpTilingTM

private theorem runFrom_succ {k : ℕ} {σ Q : Type*} {inp : List σ} (tm : MultiTapeTM k σ Q)
    (cfg : Cfg k σ Q inp) (t : ℕ) : tm.runFrom cfg (t + 1) = tm.step (tm.runFrom cfg t) :=
  Function.iterate_succ_apply' tm.step t cfg

private theorem indicator_eq_true_iff {α : Type*} (A : Set α) (a : α) :
    MultiTapeTM.indicator A a = true ↔ a ∈ A := by
  classical
  change (if a ∈ A then true else false) = true ↔ a ∈ A
  by_cases ha : a ∈ A <;> simp [ha]

/-! ### Part 1: Soundness of Counter Rows and Initialization Row -/

/-- Any valid tiling rectangle of width `2^N` (`0 < N`) on `tmToExpTiling` must have height `> N`
and its row `N - 1` must output `vStart (colKindOfCol (2^N) c)` at every column `c`. -/
private theorem counterRows_sound {k Q : ℕ} (q₀ : Fin Q)
    (tr : Fin Q → Option Bool → (Fin k → Option Bool) → Action k Bool (Fin Q))
    {N m : ℕ} (hN : 0 < N) (hm : 0 < m) (x : List Bool)
    (R : WangTile.Rectangle
      (counterTiles N ++ initRowTiles (k := k) q₀ x ++ constTMTiles q₀ tr) (2 ^ N) m)
    (hbt : ∀ i : Fin (2 ^ N),
      (R.tile i ⟨0, hm⟩).bottom = 0 ∧ (R.tile i ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).top = 0)
    (hlr : ∀ j : Fin m,
      (R.tile ⟨0, Nat.two_pow_pos N⟩ j).left = 0 ∧
      (R.tile ⟨2 ^ N - 1, Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos⟩ j).right = 0) :
    ∃ hNm : N < m, ∀ c : Fin (2 ^ N),
      (R.tile c ⟨N - 1, by omega⟩).top = vStart (colKindOfCol (2 ^ N) c.val) := by
  classical
  have hWpos : 0 < 2 ^ N := Nat.two_pow_pos N
  -- Extract column kind, carry, and bit for each counter row `r < N`.
  have hrow0 : ∀ c : Fin (2 ^ N), ∃ ck bit,
      (ck = .L → bit = false) ∧ (1 = N → bit = decide (ck = .R)) ∧
      R.tile c ⟨0, hm⟩ = mkCounterTile N 0 ck true bit := by
    intro c
    obtain ⟨ck, bit, -, hL, hlast, heq⟩ :=
      tile_of_bottom_zero q₀ tr N x (R.mem c ⟨0, hm⟩) (hbt c).1
    exact ⟨ck, bit, hL, hlast, heq⟩
  let ck (c : Fin (2 ^ N)) : ColKind := (hrow0 c).choose
  -- Show by induction on `r < N` that `r < m` and row `r` consists of `mkCounterTile N r (ck c)`.
  have hrows : ∀ r (hr : r < N), ∃ hrm : r < m,
      ∀ c : Fin (2 ^ N), ∃ carry bit,
        (r = 0 → carry = true) ∧
        (ck c = .L → bit = false) ∧
        (r + 1 = N → (carry && bit) = decide (ck c = .R)) ∧
        R.tile c ⟨r, hrm⟩ = mkCounterTile N r (ck c) carry bit := by
    intro r
    induction r with
    | zero =>
      intro hr
      refine ⟨hm, fun c ↦ ?_⟩
      obtain ⟨bit, hL, hlast, heq⟩ := (hrow0 c).choose_spec
      exact ⟨true, bit, fun _ ↦ rfl, hL, by simpa [ck] using hlast, heq⟩
    | succ r ih =>
      intro hr
      obtain ⟨hrm, hprev⟩ := ih (by omega)
      -- Row `r` cannot be the top row `m - 1`, since its `top` is `vCount r _ _ ≠ 0`.
      have hr1m : r + 1 < m := by
        by_contra hge
        have htop0 := (hbt ⟨0, hWpos⟩).2
        have hreq : (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m) = ⟨r, hrm⟩ :=
          Fin.ext (by simp; omega)
        rw [hreq] at htop0
        obtain ⟨carry, bit, -, -, -, heq⟩ := hprev ⟨0, hWpos⟩
        rw [heq] at htop0
        have hne : r + 1 ≠ N := by omega
        simp [mkCounterTile, hne, vCount] at htop0
      refine ⟨hr1m, fun c ↦ ?_⟩
      obtain ⟨carry, bit, -, -, -, heq⟩ := hprev c
      have hv := R.vertical c ⟨r, hrm⟩ (by simp; omega)
      rw [heq] at hv
      have hne : r + 1 ≠ N := by omega
      simp only [mkCounterTile, hne, ↓reduceIte] at hv
      have hmem := R.mem c ⟨r + 1, hr1m⟩
      have hbot : (R.tile c ⟨r + 1, hr1m⟩).bottom = vCount r (ck c) (carry && bit) := hv.symm
      obtain ⟨-, bit', hL', hlast', heq'⟩ := tile_of_bottom_vCount q₀ tr N x hmem hbot
      exact ⟨carry && bit, bit', fun h ↦ absurd h (Nat.succ_ne_zero r), hL', hlast', heq'⟩
  -- Row `N - 1` cannot be the top row `m - 1` either, since its `top` is `vStart _ ≠ 0`.
  have hNm : N < m := by
    obtain ⟨hN1m, hlastRow⟩ := hrows (N - 1) (by omega)
    by_contra hge
    have htop0 := (hbt ⟨0, hWpos⟩).2
    have hreq : (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m) = ⟨N - 1, hN1m⟩ :=
      Fin.ext (by simp; omega)
    rw [hreq] at htop0
    obtain ⟨carry, bit, -, -, -, heq⟩ := hlastRow ⟨0, hWpos⟩
    rw [heq] at htop0
    have hN1 : N - 1 + 1 = N := by omega
    simp [mkCounterTile, hN1, vStart] at htop0
  -- Extract canonical `carryFn c r` and `bitFn c r` for `r < N`.
  let carryFn (c : Fin (2 ^ N)) (r : ℕ) (hr : r < N) : Bool := ((hrows r hr).2 c).choose
  let bitFn (c : Fin (2 ^ N)) (r : ℕ) (hr : r < N) : Bool := ((hrows r hr).2 c).choose_spec.choose
  have htile_eq : ∀ (c : Fin (2 ^ N)) r (hr : r < N),
      R.tile c ⟨r, by omega⟩ = mkCounterTile N r (ck c) (carryFn c r hr) (bitFn c r hr) :=
    fun c r hr ↦ ((hrows r hr).2 c).choose_spec.choose_spec.2.2.2
  have hcarry0 : ∀ c : Fin (2 ^ N), carryFn c 0 hN = true :=
    fun c ↦ ((hrows 0 hN).2 c).choose_spec.choose_spec.1 rfl
  have hbitL : ∀ (c : Fin (2 ^ N)) r (hr : r < N), ck c = .L → bitFn c r hr = false :=
    fun c r hr ↦ ((hrows r hr).2 c).choose_spec.choose_spec.2.1
  have hlast_eq : ∀ c : Fin (2 ^ N),
      (carryFn c (N - 1) (by omega) && bitFn c (N - 1) (by omega)) = decide (ck c = .R) :=
    fun c ↦ ((hrows (N - 1) (by omega)).2 c).choose_spec.choose_spec.2.2.1 (by omega)
  have hcarry_step : ∀ (c : Fin (2 ^ N)) r (hr : r + 1 < N),
      carryFn c (r + 1) hr = (carryFn c r (by omega) && bitFn c r (by omega)) := by
    intro c r hr
    have hv := R.vertical c ⟨r, by omega⟩ (by simp; omega)
    rw [htile_eq c r (by omega), htile_eq c (r + 1) hr] at hv
    have hne : r + 1 ≠ N := by omega
    simp only [mkCounterTile, hne, Nat.succ_ne_zero, Nat.add_sub_cancel, ↓reduceIte] at hv
    exact (vCount_inj hv).2.2.symm
  -- Left and right walls force `ck 0 = .L` and `ck (2^N - 1) = .R`.
  have hck0 : ck ⟨0, hWpos⟩ = .L := by
    have hL := (hlr ⟨0, hm⟩).1
    rw [htile_eq ⟨0, hWpos⟩ 0 hN] at hL
    unfold mkCounterTile at hL; dsimp only at hL
    by_contra hne
    simp only [hne, ↓reduceIte, hCount] at hL; omega
  have hckLast : ck ⟨2 ^ N - 1, Nat.sub_lt hWpos Nat.one_pos⟩ = .R := by
    have hR := (hlr ⟨0, hm⟩).2
    rw [htile_eq ⟨2 ^ N - 1, Nat.sub_lt hWpos Nat.one_pos⟩ 0 hN] at hR
    unfold mkCounterTile at hR; dsimp only at hR
    by_contra hne
    simp only [hne, ↓reduceIte, hCount] at hR; omega
  -- Let `cR` be the least column `< 2^N` with `ck cR = .R`.
  have hexR : ∃ c, ∃ hc : c < 2 ^ N, ck ⟨c, hc⟩ = .R :=
    ⟨2 ^ N - 1, Nat.sub_lt hWpos Nat.one_pos, hckLast⟩
  let cR := Nat.find hexR
  have hcR_spec : ∃ hc : cR < 2 ^ N, ck ⟨cR, hc⟩ = .R := Nat.find_spec hexR
  have hcR_lt : cR < 2 ^ N := hcR_spec.1
  have hcR_R : ck ⟨cR, hcR_lt⟩ = .R := hcR_spec.2
  have hcR_min : ∀ c (hc : c < cR), ck ⟨c, by omega⟩ ≠ .R := fun c hc hR ↦
    Nat.find_min hexR hc ⟨by omega, hR⟩
  -- For all `c ≤ cR`, bits and carries match binary representation of `c`!
  have hbits_eq : ∀ c (hc : c ≤ cR),
      (0 < c → c < cR → ck ⟨c, by omega⟩ = .M) ∧
      (∀ r (hr : r < N), bitFn ⟨c, by omega⟩ r hr = c.testBit r ∧
        carryFn ⟨c, by omega⟩ r hr = carryBit c r) := by
    intro c
    induction c with
    | zero =>
      intro _
      refine ⟨fun h ↦ by omega, fun r hr ↦ ?_⟩
      induction r with
      | zero =>
        exact ⟨by rw [hbitL _ 0 hr hck0]; simp, by rw [hcarry0, carryBit_zero]⟩
      | succ r ihr =>
        have hb : bitFn ⟨0, hWpos⟩ (r + 1) hr = false := hbitL _ (r + 1) hr hck0
        have hprev := ihr (by omega)
        have hc' : carryFn ⟨0, hWpos⟩ (r + 1) hr = false := by
          rw [hcarry_step _ r hr, hprev.1, hprev.2]; simp
        refine ⟨by rw [hb]; simp, ?_⟩
        rw [hc', carryBit_succ]; simp
    | succ c ih =>
      intro hc
      obtain ⟨-, hprev⟩ := ih (by omega)
      have hneR : ck ⟨c, by omega⟩ ≠ .R := hcR_min c (by omega)
      -- Column `c + 1` cannot be `.L` because `(R.tile c 0).right = hCount 0 _ ≠ 0`.
      have hneL : ck ⟨c + 1, by omega⟩ ≠ .L := by
        intro hL
        have hh := R.horizontal ⟨c, by omega⟩ ⟨0, hm⟩ (by simp; omega)
        rw [htile_eq ⟨c, by omega⟩ 0 hN, htile_eq ⟨c + 1, by omega⟩ 0 hN] at hh
        simp [mkCounterTile, hneR, hL, hCount] at hh
      have hckM : 0 < c + 1 → c + 1 < cR → ck ⟨c + 1, by omega⟩ = .M := by
        intro _ hlt
        have hneR' := hcR_min (c + 1) hlt
        cases h : ck ⟨c + 1, by omega⟩ with
        | L => exact absurd h hneL
        | M => rfl
        | R => exact absurd h hneR'
      -- Horizontal matching on row `r` gives `bitFn (c + 1) r = (c + 1).testBit r`.
      have hbitNext : ∀ r (hr : r < N), bitFn ⟨c + 1, by omega⟩ r hr = (c + 1).testBit r := by
        intro r hr
        have hh := R.horizontal ⟨c, by omega⟩ ⟨r, by omega⟩ (by simp; omega)
        rw [htile_eq ⟨c, by omega⟩ r hr, htile_eq ⟨c + 1, by omega⟩ r hr] at hh
        simp only [mkCounterTile, hneR, hneL, ↓reduceIte] at hh
        have hxor := (hCount_inj hh).2
        rw [← hxor, (hprev r hr).1, (hprev r hr).2, testBit_succ_eq_xor]
      refine ⟨hckM, fun r hr ↦ ⟨hbitNext r hr, ?_⟩⟩
      induction r with
      | zero => rw [hcarry0, carryBit_zero]
      | succ r ihr =>
        rw [hcarry_step _ r hr, ihr (by omega), hbitNext r (by omega), carryBit_succ]
  -- Evaluate `carryBit cR N` at `cR`: it must be `true`, forcing `cR = 2^N - 1`!
  have hcR_eq : cR = 2 ^ N - 1 := by
    have hlast := hlast_eq ⟨cR, hcR_lt⟩
    simp only [hcR_R, decide_true] at hlast
    have hbc := (hbits_eq cR le_rfl).2 (N - 1) (by omega)
    rw [hbc.1, hbc.2, ← carryBit_succ] at hlast
    have hN1 : N - 1 + 1 = N := by omega
    rw [hN1] at hlast
    simp only [carryBit, decide_eq_true_eq] at hlast
    rw [Nat.mod_eq_of_lt hcR_lt] at hlast
    exact hlast
  -- Therefore `ck c = colKindOfCol (2^N) c` for all `c`, and row `N - 1` has `top = vStart`.
  refine ⟨hNm, fun c ↦ ?_⟩
  have hck_eq : ck c = colKindOfCol (2 ^ N) c.val := by
    unfold colKindOfCol
    by_cases h0 : c.val = 0
    · have hc0 : c = ⟨0, hWpos⟩ := Fin.ext h0
      rw [hc0]; simp only [↓reduceIte, hck0]
    · by_cases hR : c.val + 1 = 2 ^ N
      · have hcR' : c = ⟨2 ^ N - 1, Nat.sub_lt hWpos Nat.one_pos⟩ := Fin.ext (by simp; omega)
        simp only [h0, hR, ↓reduceIte]; rw [hcR', hckLast]
      · simp only [h0, hR, ↓reduceIte]
        exact (hbits_eq c.val (by omega)).1 (by omega) (by omega)
  rw [htile_eq c (N - 1) (by omega), hck_eq]
  have hN1 : N - 1 + 1 = N := by omega
  simp [mkCounterTile, hN1]

/-- Row `N` above `vStart (colKindOfCol W c)` is uniquely forced to encode `tm.initCfg x`. -/
private theorem encodeCfgCol_init_workHead_absent {k Q : ℕ} (q₀ : Fin Q) (x : List Bool)
    (W c : ℕ) (hc : 0 < c) (i : Fin k) :
    (encodeCfgCol W (Cfg.init (k := k) q₀ x) c).workHead i = .absent := by
  have h1 : (0 : ℤ) ≠ (c : ℤ) := by omega
  have h2 : (0 : ℤ) ≠ -(c : ℤ) - 1 := by omega
  simp [encodeCfgCol, Cfg.init, h1, h2]

private theorem initRow_sound {k Q : ℕ} (q₀ : Fin Q)
    (tr : Fin Q → Option Bool → (Fin k → Option Bool) → Action k Bool (Fin Q))
    {N W : ℕ} (x : List Bool) (hW : x.length + 2 < W) (row : Fin W → WangTile)
    (hmem : ∀ c : Fin W, row c ∈ counterTiles N ++ initRowTiles (k := k) q₀ x ++ constTMTiles q₀ tr)
    (hbot : ∀ c : Fin W, (row c).bottom = vStart (colKindOfCol W c.val))
    (hhoriz : ∀ (c : Fin W) (hc : c.val + 1 < W), (row c).right = (row ⟨c.val + 1, hc⟩).left) :
    ∀ c : Fin W, (row c).top = vCellColor (encodeCfgCol W (Cfg.init (k := k) q₀ x) c.val) := by
  have hinit : ∀ c : Fin W, row c ∈ initRowTiles (k := k) q₀ x := fun c ↦
    tile_of_bottom_vStart q₀ tr N x (hmem c) (hbot c)
  have hinPos1 : (Cfg.init (k := k) q₀ x).inputPos.val = 1 := by
    simp [Cfg.init, Nat.mod_eq_of_lt (show 1 < x.length + 2 by omega)]
  -- Characterize both `(row c).top` and `(row c).right` by induction on `c < W`.
  have hrec : ∀ c (hc : c < W),
      (row ⟨c, hc⟩).top = vCellColor (encodeCfgCol W (Cfg.init (k := k) q₀ x) c) ∧
      (c + 1 < W → (row ⟨c, hc⟩).right = hInit (min (c + 1) (x.length + 2))) := by
    intro c
    induction c with
    | zero =>
      intro hc
      have hbi := hbot ⟨0, hc⟩
      simp only [colKindOfCol, ↓reduceIte] at hbi
      rcases (mem_initRowTiles_iff q₀ x).mp (hinit ⟨0, hc⟩) with
        heq | ⟨i, hi, heq⟩ | heq | heq | heq
      · rw [heq]; refine ⟨?_, fun _ ↦ by simp⟩
        dsimp only; congr 1
      · rw [heq] at hbi; exact absurd (vStart_inj hbi) (by decide)
      · rw [heq] at hbi; exact absurd (vStart_inj hbi) (by decide)
      · rw [heq] at hbi; exact absurd (vStart_inj hbi) (by decide)
      · rw [heq] at hbi; exact absurd (vStart_inj hbi) (by decide)
    | succ c ih =>
      intro hc
      have hprevR := (ih (by omega)).2 hc
      have hleft : (row ⟨c + 1, hc⟩).left = hInit (min (c + 1) (x.length + 2)) := by
        rw [← hhoriz ⟨c, by omega⟩ hc, hprevR]
      have hbi := hbot ⟨c + 1, hc⟩
      by_cases hlast : c + 1 + 1 = W
      · have hckR : colKindOfCol W (c + 1) = .R := by simp [colKindOfCol, hlast]
        rw [hckR] at hbi
        rcases (mem_initRowTiles_iff q₀ x).mp (hinit ⟨c + 1, hc⟩) with
          heq | ⟨i, hi, heq⟩ | heq | heq | heq
        · rw [heq] at hbi; exact absurd (vStart_inj hbi) (by decide)
        · rw [heq] at hbi; exact absurd (vStart_inj hbi) (by decide)
        · rw [heq] at hbi; exact absurd (vStart_inj hbi) (by decide)
        · rw [heq] at hbi; exact absurd (vStart_inj hbi) (by decide)
        · rw [heq]; refine ⟨?_, fun h ↦ by omega⟩
          dsimp only; congr 1; apply VCell.ext
          · simp [initCellPad, encodeCfgCol, hckR]
          · rfl
          · rfl
          · simp only [initCellPad, encodeCfgCol, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              show ¬(c + 1 ≤ x.length) by omega, show c + 1 ≠ x.length + 1 by omega, ↓reduceIte]
          · simp only [initCellPad, encodeCfgCol, show ¬(1 ≤ c + 1 ∧ c + 1 ≤ x.length) by omega,
              ↓reduceDIte]
          · simp [initCellPad, encodeCfgCol]; omega
          · funext _; rfl
          · funext i; exact (encodeCfgCol_init_workHead_absent q₀ x W (c + 1) (by omega) i).symm
      · have hckM : colKindOfCol W (c + 1) = .M := by simp [colKindOfCol, hlast]
        rw [hckM] at hbi
        rcases (mem_initRowTiles_iff q₀ x).mp (hinit ⟨c + 1, hc⟩) with
          heq | ⟨i, hi, heq⟩ | heq | heq | heq
        · rw [heq] at hbi; exact absurd (vStart_inj hbi) (by decide)
        · rw [heq] at hleft
          have hiEq : i + 1 = min (c + 1) (x.length + 2) := hInit_inj hleft
          have hic : i = c := by omega
          subst hic
          rw [heq]; refine ⟨?_, fun _ ↦ by dsimp only; congr 1; omega⟩
          dsimp only; congr 1; apply VCell.ext
          · simp [initCellInner, encodeCfgCol, hckM]
          · rfl
          · rfl
          · simp [initCellInner, encodeCfgCol, show i + 1 ≤ x.length by omega]
          · simp only [initCellInner, encodeCfgCol, show 1 ≤ i + 1 ∧ i + 1 ≤ x.length by omega,
              and_self, ↓reduceDIte, Nat.add_sub_cancel]
            rw [getD_eq_getElem x false hi]
          · simp only [initCellInner, encodeCfgCol, hinPos1]
            by_cases hi0 : i = 0 <;> simp [hi0]
          · funext _; rfl
          · funext j; exact (encodeCfgCol_init_workHead_absent q₀ x W (i + 1) (by omega) j).symm
        · rw [heq] at hleft
          have hceq : x.length + 1 = min (c + 1) (x.length + 2) := hInit_inj hleft
          have hcEq : c + 1 = x.length + 1 := by omega
          rw [heq]; refine ⟨?_, fun _ ↦ by dsimp only; congr 1; omega⟩
          dsimp only; congr 1; apply VCell.ext
          · simp [initCellRightBlank, encodeCfgCol, hckM]
          · rfl
          · rfl
          · simp only [initCellRightBlank, encodeCfgCol, hcEq, Nat.add_eq_zero_iff, one_ne_zero,
              and_false, show ¬(x.length + 1 ≤ x.length) by omega, ↓reduceIte]
          · simp only [initCellRightBlank, encodeCfgCol,
              show ¬(1 ≤ c + 1 ∧ c + 1 ≤ x.length) by omega, ↓reduceDIte]
          · simp only [initCellRightBlank, encodeCfgCol, hinPos1, hcEq]
            by_cases hx0 : x.length = 0 <;> simp [hx0]
          · funext _; rfl
          · funext j; exact (encodeCfgCol_init_workHead_absent q₀ x W (c + 1) (by omega) j).symm
        · rw [heq] at hleft
          have hceq : x.length + 2 = min (c + 1) (x.length + 2) := hInit_inj hleft
          have hcGe : x.length + 2 ≤ c + 1 := by omega
          rw [heq]; refine ⟨?_, fun _ ↦ by dsimp only; congr 1; omega⟩
          dsimp only; congr 1; apply VCell.ext
          · simp [initCellPad, encodeCfgCol, hckM]
          · rfl
          · rfl
          · simp only [initCellPad, encodeCfgCol, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              show ¬(c + 1 ≤ x.length) by omega, show c + 1 ≠ x.length + 1 by omega, ↓reduceIte]
          · simp only [initCellPad, encodeCfgCol, show ¬(1 ≤ c + 1 ∧ c + 1 ≤ x.length) by omega,
              ↓reduceDIte]
          · simp [initCellPad, encodeCfgCol]; omega
          · funext _; rfl
          · funext j; exact (encodeCfgCol_init_workHead_absent q₀ x W (c + 1) (by omega) j).symm
        · rw [heq] at hbi; exact absurd (vStart_inj hbi) (by decide)
  exact fun c ↦ (hrec c.val c.isLt).1

/-! ### Part 2: Exact Equivalence Between `HasExpTiling` and TM Acceptance -/

private theorem hasExpTiling_tmToExpTiling_iff {k Q : ℕ} (q₀ : Fin Q)
    (tr : Fin Q → Option Bool → (Fin k → Option Bool) → Action k Bool (Fin Q))
    (e C₀ : ℕ) (hC₀ : 3 ≤ C₀) (x : List Bool) {S : ℕ}
    (hS : S < 2 ^ (x.length ^ e + x.length + C₀))
    (hSpace : (MultiTapeTM.ofTr q₀ tr).RunsInSpace x S) :
    HasExpTiling (tmToExpTiling q₀ tr e C₀ x) ↔
      ∃ u, ((MultiTapeTM.ofTr q₀ tr).runFrom ((MultiTapeTM.ofTr q₀ tr).initCfg x) u).Halted ∧
        ((MultiTapeTM.ofTr q₀ tr).runFrom ((MultiTapeTM.ofTr q₀ tr).initCfg x) u).output =
          [true] := by
  classical
  set tm := MultiTapeTM.ofTr q₀ tr
  set N := x.length ^ e + x.length + C₀
  set W := 2 ^ N
  have hNpos : 0 < N := by omega
  have hWpos : 0 < W := Nat.two_pow_pos N
  have hWgt : x.length + 2 < W := by
    have h1 : x.length + 1 ≤ 2 ^ x.length := Nat.lt_two_pow_self
    have h2 : 2 ^ (x.length + 3) ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ (x.length + 3) = 8 * 2 ^ x.length := by ring
    omega
  constructor
  · -- Soundness: extract an accepting halting run from any valid rectangle `R`.
    rintro ⟨-, -, m, hm, R, -, hbt, hlr⟩
    obtain ⟨hNm, hrowN1⟩ := counterRows_sound q₀ tr hNpos hm x R hbt hlr
    have hrowN : ∀ c : Fin W,
        (R.tile c ⟨N, hNm⟩).top = vCellColor (encodeCfgCol W (tm.initCfg x) c.val) := by
      refine initRow_sound q₀ tr x hWgt (fun c ↦ R.tile c ⟨N, hNm⟩)
        (fun c ↦ R.mem c ⟨N, hNm⟩) (fun c ↦ ?_) (fun c hc ↦ R.horizontal c ⟨N, hNm⟩ hc)
      have hv := R.vertical c ⟨N - 1, by omega⟩ (by simp; omega)
      have heq : (⟨N - 1 + 1, by omega⟩ : Fin m) = ⟨N, hNm⟩ := Fin.ext (by simp; omega)
      rw [heq] at hv
      rw [← hv, hrowN1 c]
    -- Induct on `s` (`N + s < m`) to track `tm.runFrom (tm.initCfg x) s`.
    have hsim : ∀ s (hs : N + s < m),
        (∃ u ≤ s, (tm.runFrom (tm.initCfg x) u).Halted ∧
          (tm.runFrom (tm.initCfg x) u).output = [true]) ∨
        ((∀ i, -(W : ℤ) ≤ (tm.runFrom (tm.initCfg x) s).workTapePos i ∧
            (tm.runFrom (tm.initCfg x) s).workTapePos i < (W : ℤ)) ∧
          ∀ c : Fin W, (R.tile c ⟨N + s, hs⟩).top =
            vCellColor (encodeCfgCol W (tm.runFrom (tm.initCfg x) s) c.val)) := by
      intro s
      induction s with
      | zero =>
        intro hs
        right
        refine ⟨fun i ↦ ?_, hrowN⟩
        change -(W : ℤ) ≤ 0 ∧ (0 : ℤ) < W
        omega
      | succ s ih =>
        intro hs
        rcases ih (by omega) with ⟨u, hu, hh, ho⟩ | ⟨hWork, htop⟩
        · exact Or.inl ⟨u, by omega, hh, ho⟩
        · set cfg := tm.runFrom (tm.initCfg x) s
          have hbotNext : ∀ c : Fin W,
              (R.tile c ⟨N + (s + 1), hs⟩).bottom = vCellColor (encodeCfgCol W cfg c.val) := by
            intro c
            have hv := R.vertical c ⟨N + s, by omega⟩ (by simp; omega)
            have heq : (⟨N + s + 1, by omega⟩ : Fin m) = ⟨N + (s + 1), hs⟩ := Fin.ext rfl
            rw [heq] at hv
            rw [← hv, htop c]
          cases hq : cfg.state with
          | none =>
            -- Bottom of row `N + s + 1` has `state = none`, so `stepTiles` cannot match!
            have h0 := tile_of_bottom_vCell q₀ tr N x (R.mem ⟨0, hWpos⟩ ⟨N + (s + 1), hs⟩)
              (hbotNext ⟨0, hWpos⟩)
            rcases h0 with ⟨hL, hR, topV, hst, _⟩ | ⟨-, ho, _⟩
            · exfalso
              unfold stepTileOutQ at hst; dsimp only at hst
              split_ifs at hst with hg
              · simp only [Bool.and_eq_true, stepBcastOk, encodeCfgCol, hq,
                  decide_eq_true_eq] at hg
                exact absurd hg.1.1.2.1.1 (by simp)
            · exact Or.inl ⟨s, Nat.le_succ s, hq, (outClassOfList_eq_acc_iff cfg.output).mp ho⟩
          | some q =>
            -- Bottom has `state = some q`, so EVERY tile in row `N + s + 1` is a `stepTile`!
            have hstepRow : ∀ c : Fin W, ∃ (hL hR : Option (HStep k Q)) (topV : VCell k Q),
                stepTileOutQ q₀ tr (encodeCfgCol W cfg c.val) hL hR = some topV ∧
                R.tile c ⟨N + (s + 1), hs⟩ =
                  ⟨vCellColor topV, vCellColor (encodeCfgCol W cfg c.val),
                    match hL with | none => 0 | some s' => hStepColor s',
                    match hR with | none => 0 | some s' => hStepColor s'⟩ := by
              intro c
              rcases tile_of_bottom_vCell q₀ tr N x (R.mem c ⟨N + (s + 1), hs⟩) (hbotNext c) with
                hstep | ⟨hnone, -, -⟩
              · exact hstep
              · simp [encodeCfgCol, hq] at hnone
            obtain ⟨hWork', htop'⟩ := stepRow_unique q₀ tr cfg hWgt hWork q hq
              (fun c ↦ R.tile c ⟨N + (s + 1), hs⟩) hstepRow
              (fun c hc ↦ R.horizontal c ⟨N + (s + 1), hs⟩ hc)
            have hrunSucc : tm.runFrom (tm.initCfg x) (s + 1) =
                (tr q cfg.inputSymbol cfg.workTapeSymbols).apply cfg := by
              rw [runFrom_succ]
              exact (tm.step_of_state hq).trans (by simp [tm])
            right
            rw [hrunSucc]
            exact ⟨hWork', htop'⟩
    -- Apply `hsim` to the top row `s = m - 1 - N` (`N + s = m - 1`).
    rcases hsim (m - 1 - N) (by omega) with ⟨u, -, hh, ho⟩ | ⟨-, htop⟩
    · exact ⟨u, hh, ho⟩
    · exfalso
      have h0 : (R.tile ⟨0, hWpos⟩ ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).top = 0 := (hbt ⟨0, hWpos⟩).2
      have heq : (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m) = ⟨N + (m - 1 - N), by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [heq] at h0
      have ht0 : (R.tile ⟨0, hWpos⟩ ⟨N + (m - 1 - N), by omega⟩).top =
          vCellColor (encodeCfgCol W (tm.runFrom (tm.initCfg x) (m - 1 - N)) 0) :=
        htop ⟨0, hWpos⟩
      have hzero : vCellColor (encodeCfgCol W (tm.runFrom (tm.initCfg x) (m - 1 - N)) 0) = 0 :=
        ht0.symm.trans h0
      exact vCellColor_ne_zero _ hzero
  · -- Completeness: build the explicit `W × (N + u₀ + 3)` tiling from the shortest halting run.
    rintro ⟨u, hu_halt, hu_out⟩
    have hexHalt : ∃ t, (tm.runFrom (tm.initCfg x) t).Halted := ⟨u, hu_halt⟩
    let u₀ := Nat.find hexHalt
    have hu₀_halt : (tm.runFrom (tm.initCfg x) u₀).Halted := Nat.find_spec hexHalt
    have hu₀_le : u₀ ≤ u := Nat.find_min' hexHalt hu_halt
    have hu₀_out : (tm.runFrom (tm.initCfg x) u₀).output = [true] := by
      have heq := tm.runFrom_eq_of_halt (tm.initCfg x) hu₀_le hu₀_halt
      exact (congrArg Cfg.output heq).symm.trans hu_out
    have hu₀_notHalt : ∀ s < u₀, ¬(tm.runFrom (tm.initCfg x) s).Halted :=
      fun s hs ↦ Nat.find_min hexHalt hs
    -- Every configuration `s ≤ u₀` has all work heads strictly inside `(-W, W)`.
    let pPath := MultiTapeNTM.ComputationPath.ofDeterministic tm x u₀
    have hpSpace : pPath.space ≤ S := hSpace pPath
    have hWorkAll : ∀ s ≤ u₀, ∀ i : Fin k,
        -(W : ℤ) ≤ (tm.runFrom (tm.initCfg x) s).workTapePos i ∧
        (tm.runFrom (tm.initCfg x) s).workTapePos i < (W : ℤ) := by
      intro s hs i
      have hlt : ((pPath.toRunPath ⟨s, Nat.lt_succ_of_le hs⟩).workTapePos i).natAbs <
          MultiTapeNTM.RunPath.spaceUsedByTape pPath.toRunPath i :=
        natAbs_workTapePos_lt_space tm x pPath.toRunPath pPath.head_eq ⟨s, Nat.lt_succ_of_le hs⟩ i
      have hle_space : MultiTapeNTM.RunPath.spaceUsedByTape pPath.toRunPath i ≤ pPath.space := by
        unfold MultiTapeNTM.ComputationPath.space MultiTapeNTM.RunPath.space
        exact Finset.single_le_sum
          (f := fun j ↦ MultiTapeNTM.RunPath.spaceUsedByTape pPath.toRunPath j)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have hcfg : pPath.toRunPath ⟨s, Nat.lt_succ_of_le hs⟩ = tm.runFrom (tm.initCfg x) s := by
        rw [MultiTapeTM.runPath_apply_eq_runFrom, pPath.head_eq]
      rw [hcfg] at hlt
      omega
    -- Construct the tile at `(c, j)` for `j < N + u₀ + 3`.
    let mkInitTile (c : ℕ) : WangTile :=
      if c = 0 then ⟨vCellColor (initCellL (k := k) q₀), vStart .L, 0, hInit 1⟩
      else if c ≤ x.length then
        ⟨vCellColor (initCellInner (k := k) q₀ (x.getD (c - 1) false) (decide (c - 1 = 0))),
          vStart .M, hInit c, hInit (c + 1)⟩
      else if c = x.length + 1 then
        ⟨vCellColor (initCellRightBlank (k := k) q₀ (decide (x.length = 0))),
          vStart .M, hInit (x.length + 1), hInit (x.length + 2)⟩
      else if c + 1 < W then
        ⟨vCellColor (initCellPad (k := k) q₀ .M),
          vStart .M, hInit (x.length + 2), hInit (x.length + 2)⟩
      else
        ⟨vCellColor (initCellPad (k := k) q₀ .R), vStart .R, hInit (x.length + 2), 0⟩
    have hInitTile_mem : ∀ c < W, mkInitTile c ∈ initRowTiles (k := k) q₀ x := by
      intro c hc; dsimp only [mkInitTile]
      rw [mem_initRowTiles_iff]
      split_ifs with h1 h2 h3 h4
      · exact Or.inl rfl
      · right; left; refine ⟨c - 1, by omega, ?_⟩
        have hc1 : c - 1 + 1 = c := by omega
        have hc2 : c - 1 + 2 = c + 1 := by omega
        rw [hc1, hc2]
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    have hinPos1 : (tm.initCfg x).inputPos.val = 1 := by
      simp [tm, Cfg.init, Nat.mod_eq_of_lt (show 1 < x.length + 2 by omega)]
    have hInitTile_top : ∀ c < W,
        (mkInitTile c).top = vCellColor (encodeCfgCol W (tm.initCfg x) c) := by
      intro c hc; dsimp only [mkInitTile]
      split_ifs with h1 h2 h3 h4
      · dsimp only; congr 1; apply VCell.ext
        · simp [h1, initCellL, encodeCfgCol, colKindOfCol]
        · rfl
        · rfl
        · simp [h1, initCellL, encodeCfgCol]
        · simp [h1, initCellL, encodeCfgCol]
        · simp [h1, initCellL, encodeCfgCol]
        · funext _; rfl
        · funext _; simp [h1, initCellL, encodeCfgCol, tm, Cfg.init]
      · dsimp only; congr 1; apply VCell.ext
        · simp [initCellInner, encodeCfgCol, colKindOfCol, h1, show c + 1 ≠ W by omega]
        · rfl
        · rfl
        · simp [initCellInner, encodeCfgCol, h1, h2]
        · simp only [initCellInner, encodeCfgCol, show 1 ≤ c ∧ c ≤ x.length by omega,
            and_self, ↓reduceDIte]
          rw [getD_eq_getElem x false (by omega)]
        · simp only [initCellInner, encodeCfgCol, hinPos1]
          by_cases hc1 : c = 1 <;> simp [hc1]; omega
        · funext _; rfl
        · funext i; exact (encodeCfgCol_init_workHead_absent q₀ x W c (by omega) i).symm
      · dsimp only; congr 1; apply VCell.ext
        · simp [initCellRightBlank, encodeCfgCol, colKindOfCol, h1, show c + 1 ≠ W by omega]
        · rfl
        · rfl
        · simp [initCellRightBlank, encodeCfgCol, h3]
        · simp only [initCellRightBlank, encodeCfgCol,
            show ¬(1 ≤ c ∧ c ≤ x.length) by omega, ↓reduceDIte]
        · simp only [initCellRightBlank, encodeCfgCol, hinPos1, h3]
          by_cases hx0 : x.length = 0 <;> simp [hx0]
        · funext _; rfl
        · funext i; exact (encodeCfgCol_init_workHead_absent q₀ x W c (by omega) i).symm
      · dsimp only; congr 1; apply VCell.ext
        · simp [initCellPad, encodeCfgCol, colKindOfCol, h1, show c + 1 ≠ W by omega]
        · rfl
        · rfl
        · simp [initCellPad, encodeCfgCol, h1, h2, h3]
        · simp only [initCellPad, encodeCfgCol,
            show ¬(1 ≤ c ∧ c ≤ x.length) by omega, ↓reduceDIte]
        · simp [initCellPad, encodeCfgCol, show 1 ≠ c by omega]
        · funext _; rfl
        · funext i; exact (encodeCfgCol_init_workHead_absent q₀ x W c (by omega) i).symm
      · dsimp only; congr 1; apply VCell.ext
        · simp [initCellPad, encodeCfgCol, colKindOfCol, h1, show c + 1 = W by omega]
        · rfl
        · rfl
        · simp [initCellPad, encodeCfgCol, h1, h2, h3]
        · simp only [initCellPad, encodeCfgCol,
            show ¬(1 ≤ c ∧ c ≤ x.length) by omega, ↓reduceDIte]
        · simp [initCellPad, encodeCfgCol, show 1 ≠ c by omega]
        · funext _; rfl
        · funext i; exact (encodeCfgCol_init_workHead_absent q₀ x W c (by omega) i).symm
    let mkStepTile (s : ℕ) (hs : s < u₀) (c : ℕ) : WangTile :=
      let cfg := tm.runFrom (tm.initCfg x) s
      let q : Fin Q := (Option.ne_none_iff_exists'.mp (hu₀_notHalt s hs)).choose
      let cfg' := (tr q cfg.inputSymbol cfg.workTapeSymbols).apply cfg
      { top := vCellColor (encodeCfgCol W cfg' c)
        bottom := vCellColor (encodeCfgCol W cfg c)
        left := if c = 0 then 0 else hStepColor (expectedHStep tr cfg q (c - 1))
        right := if c + 1 = W then 0 else hStepColor (expectedHStep tr cfg q c) }
    have hStepTile_top : ∀ s (hs : s < u₀) (c : ℕ),
        (mkStepTile s hs c).top =
          vCellColor (encodeCfgCol W (tm.runFrom (tm.initCfg x) (s + 1)) c) := by
      intro s hs c
      dsimp only [mkStepTile]
      set cfg := tm.runFrom (tm.initCfg x) s
      set q := (Option.ne_none_iff_exists'.mp (hu₀_notHalt s hs)).choose
      have hq : cfg.state = some q :=
        (Option.ne_none_iff_exists'.mp (hu₀_notHalt s hs)).choose_spec
      have hsucc : tm.runFrom (tm.initCfg x) (s + 1) =
          (tr q cfg.inputSymbol cfg.workTapeSymbols).apply cfg := by
        rw [runFrom_succ]
        exact (tm.step_of_state hq).trans (by simp [tm])
      rw [hsucc]
    have hStepTile_mem : ∀ s (hs : s < u₀) c (hc : c < W),
        mkStepTile s hs c ∈ stepTiles q₀ tr := by
      intro s hs c hc
      rw [mem_stepTiles_iff]
      set cfg := tm.runFrom (tm.initCfg x) s
      set q := (Option.ne_none_iff_exists'.mp (hu₀_notHalt s hs)).choose
      have hq : cfg.state = some q :=
        (Option.ne_none_iff_exists'.mp (hu₀_notHalt s hs)).choose_spec
      have hsucc : tm.runFrom (tm.initCfg x) (s + 1) =
          (tr q cfg.inputSymbol cfg.workTapeSymbols).apply cfg := by
        rw [runFrom_succ]
        exact (tm.step_of_state hq).trans (by simp [tm])
      have hW1 := hWorkAll (s + 1) (by omega)
      rw [hsucc] at hW1
      refine ⟨encodeCfgCol W cfg c,
        if c = 0 then none else some (expectedHStep tr cfg q (c - 1)),
        if c + 1 = W then none else some (expectedHStep tr cfg q c),
        encodeCfgCol W ((tr q cfg.inputSymbol cfg.workTapeSymbols).apply cfg) c,
        stepTileOutQ_expected q₀ tr cfg hWgt (hWorkAll s (by omega)) q hq hW1 c hc, ?_⟩
      dsimp only [mkStepTile]
      by_cases h0 : c = 0
      · subst h0
        have h1W : (1 : ℕ) ≠ W := by omega
        simp [h1W, cfg, q]
      · by_cases hR : c + 1 = W
        · simp [h0, hR, cfg, q]
        · simp [h0, hR, cfg, q]
    let mkFinalTile (c : ℕ) : WangTile :=
      match colKindOfCol W c with
      | .L => ⟨0, vDone .L, 0, hDone⟩
      | .M => ⟨0, vDone .M, hDone, hDone⟩
      | .R => ⟨0, vDone .R, hDone, 0⟩
    have hW2 : 2 ≤ W := by omega
    let tileFn (c : Fin W) (j : Fin (N + u₀ + 3)) : WangTile :=
      if hj1 : j.val < N then
        mkCounterTile N j.val (colKindOfCol W c.val) (carryBit c.val j.val) (c.val.testBit j.val)
      else if hj2 : j.val = N then
        mkInitTile c.val
      else if hj3 : j.val ≤ N + u₀ then
        mkStepTile (j.val - N - 1) (by omega) c.val
      else if hj4 : j.val = N + u₀ + 1 then
        let v := encodeCfgCol W (tm.runFrom (tm.initCfg x) u₀) c.val
        ⟨vDone v.colKind, vCellColor v,
          if v.colKind = .L then 0 else hAccept,
          if v.colKind = .R then 0 else hAccept⟩
      else
        mkFinalTile c.val
    have htile_cnt : ∀ (c : Fin W) (j : Fin (N + u₀ + 3)), j.val < N →
        tileFn c j = mkCounterTile N j.val (colKindOfCol W c.val)
          (carryBit c.val j.val) (c.val.testBit j.val) := fun c j h ↦ by
      dsimp only [tileFn]; simp only [h, ↓reduceDIte]
    have htile_init : ∀ (c : Fin W) (j : Fin (N + u₀ + 3)), j.val = N →
        tileFn c j = mkInitTile c.val := fun c j h ↦ by
      have h1 : ¬(j.val < N) := by omega
      dsimp only [tileFn]; simp only [h1, ↓reduceDIte]; simp only [h, ↓reduceDIte]
    have htile_step : ∀ (c : Fin W) (j : Fin (N + u₀ + 3)) (h1 : N < j.val) (h2 : j.val ≤ N + u₀),
        tileFn c j = mkStepTile (j.val - N - 1) (by omega) c.val := fun c j h1 h2 ↦ by
      have hn1 : ¬(j.val < N) := by omega
      have hn2 : ¬(j.val = N) := by omega
      dsimp only [tileFn]; simp only [hn1, ↓reduceDIte]; simp only [hn2, ↓reduceDIte]
      simp only [h2, ↓reduceDIte]
    have htile_acc : ∀ (c : Fin W) (j : Fin (N + u₀ + 3)), j.val = N + u₀ + 1 →
        tileFn c j =
          let v := encodeCfgCol W (tm.runFrom (tm.initCfg x) u₀) c.val
          ⟨vDone v.colKind, vCellColor v,
            if v.colKind = .L then 0 else hAccept,
            if v.colKind = .R then 0 else hAccept⟩ := fun c j h ↦ by
      have hn1 : ¬(j.val < N) := by omega
      have hn2 : ¬(j.val = N) := by omega
      have hn3 : ¬(j.val ≤ N + u₀) := by omega
      dsimp only [tileFn]; simp only [hn1, ↓reduceDIte]; simp only [hn2, ↓reduceDIte]
      simp only [hn3, ↓reduceDIte]; simp only [h, ↓reduceDIte]
    have htile_fin : ∀ (c : Fin W) (j : Fin (N + u₀ + 3)), j.val = N + u₀ + 2 →
        tileFn c j = mkFinalTile c.val := fun c j h ↦ by
      have hn1 : ¬(j.val < N) := by omega
      have hn2 : ¬(j.val = N) := by omega
      have hn3 : ¬(j.val ≤ N + u₀) := by omega
      have hn4 : ¬(j.val = N + u₀ + 1) := by omega
      dsimp only [tileFn]; simp only [hn1, ↓reduceDIte]; simp only [hn2, ↓reduceDIte]
      simp only [hn3, ↓reduceDIte]; simp only [hn4, ↓reduceDIte]
    have hInitTile_bot : ∀ c < W, (mkInitTile c).bottom = vStart (colKindOfCol W c) := by
      intro c hc; dsimp only [mkInitTile]; unfold colKindOfCol
      split_ifs <;> first | rfl | omega
    have hR_mem : ∀ c j, tileFn c j ∈ (tmToExpTiling q₀ tr e C₀ x).tiles := fun c j ↦ by
      have hcLt : c.val < W := c.isLt
      have hjLt : j.val < N + u₀ + 3 := j.isLt
      dsimp only [tmToExpTiling, constTMTiles]
      simp only [List.mem_append]
      by_cases h1 : j.val < N
      · rw [htile_cnt c j h1]; left; left
        rw [mem_counterTiles_iff]
        refine ⟨j.val, h1, colKindOfCol W c.val, carryBit c.val j.val, c.val.testBit j.val,
          fun hj0 ↦ by simp [hj0, carryBit_zero], fun hL ↦ ?_, fun hlast ↦ ?_, rfl⟩
        · have hc0 : c.val = 0 := by
            by_contra hne
            have : colKindOfCol W c.val ≠ .L := by
              unfold colKindOfCol; simp only [hne, ↓reduceIte]; split_ifs <;> decide
            exact this hL
          simp [hc0]
        · rw [← carryBit_succ, hlast, Bool.eq_iff_iff]
          simp only [carryBit, decide_eq_true_eq]
          rw [Nat.mod_eq_of_lt hcLt]
          have hW_eq2 : 2 ^ N = W := rfl
          rw [hW_eq2]
          unfold colKindOfCol; split_ifs <;> simp_all <;> omega
      · by_cases h2 : j.val = N
        · rw [htile_init c j h2]; left; right; exact hInitTile_mem c.val hcLt
        · by_cases h3 : j.val ≤ N + u₀
          · rw [htile_step c j (by omega) h3]; right; left; left
            exact hStepTile_mem (j.val - N - 1) (by omega) c.val hcLt
          · by_cases h4 : j.val = N + u₀ + 1
            · rw [htile_acc c j h4]; right; left; right
              rw [mem_acceptTiles_iff]
              refine ⟨encodeCfgCol W (tm.runFrom (tm.initCfg x) u₀) c.val, hu₀_halt, ?_, rfl⟩
              change outClassOfList (tm.runFrom (tm.initCfg x) u₀).output = .acc
              rw [hu₀_out]; rfl
            · rw [htile_fin c j (by omega)]; right; right
              dsimp only [mkFinalTile]; unfold finalRowTiles
              cases colKindOfCol W c.val <;> simp
    have hR_horiz : ∀ (c : Fin W) (j : Fin (N + u₀ + 3)) (hc : c.val + 1 < W),
        (tileFn c j).right = (tileFn ⟨c.val + 1, hc⟩ j).left := fun c j hc ↦ by
      have hcLt : c.val < W := c.isLt
      have hjLt : j.val < N + u₀ + 3 := j.isLt
      have hneR : colKindOfCol W c.val ≠ .R := by
        unfold colKindOfCol; split_ifs <;> first | decide | omega
      have hneL : colKindOfCol W (c.val + 1) ≠ .L := by
        unfold colKindOfCol
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        split_ifs <;> decide
      by_cases h1 : j.val < N
      · rw [htile_cnt c j h1, htile_cnt ⟨c.val + 1, hc⟩ j h1]
        simp [mkCounterTile, hneR, hneL, testBit_succ_eq_xor]
      · by_cases h2 : j.val = N
        · rw [htile_init c j h2, htile_init ⟨c.val + 1, hc⟩ j h2]
          have hr : (mkInitTile c.val).right = hInit (min (c.val + 1) (x.length + 2)) := by
            dsimp only [mkInitTile]
            simp only [hc, ↓reduceIte]
            split_ifs <;> dsimp only <;> congr 1 <;> omega
          have hl : (mkInitTile (c.val + 1)).left = hInit (min (c.val + 1) (x.length + 2)) := by
            dsimp only [mkInitTile]
            simp only [Nat.succ_ne_zero, ↓reduceIte]
            split_ifs <;> dsimp only <;> congr 1 <;> omega
          rw [hr, hl]
        · by_cases h3 : j.val ≤ N + u₀
          · rw [htile_step c j (by omega) h3, htile_step ⟨c.val + 1, hc⟩ j (by omega) h3]
            dsimp only [mkStepTile]
            simp [show c.val + 1 ≠ W by omega]
          · by_cases h4 : j.val = N + u₀ + 1
            · rw [htile_acc c j h4, htile_acc ⟨c.val + 1, hc⟩ j h4]
              dsimp only [encodeCfgCol]
              simp [hneR, hneL]
            · rw [htile_fin c j (by omega), htile_fin ⟨c.val + 1, hc⟩ j (by omega)]
              dsimp only [mkFinalTile]
              cases hA : colKindOfCol W c.val <;> cases hB : colKindOfCol W (c.val + 1) <;>
                simp_all
    have hR_vert : ∀ (c : Fin W) (j : Fin (N + u₀ + 3)) (hj : j.val + 1 < N + u₀ + 3),
        (tileFn c j).top = (tileFn c ⟨j.val + 1, hj⟩).bottom := fun c j hj ↦ by
      by_cases h1 : j.val + 1 < N
      · rw [htile_cnt c j (by omega), htile_cnt c ⟨j.val + 1, hj⟩ h1]
        simp [mkCounterTile, show j.val + 1 ≠ N by omega, carryBit_succ]
      · by_cases h2 : j.val + 1 = N
        · rw [htile_cnt c j (by omega), htile_init c ⟨j.val + 1, hj⟩ h2]
          rw [hInitTile_bot c.val c.isLt]
          simp [mkCounterTile, h2]
        · by_cases h3 : j.val = N
          · rw [htile_init c j h3, hInitTile_top c.val c.isLt]
            by_cases hu0 : u₀ = 0
            · rw [htile_acc c ⟨j.val + 1, hj⟩ (by dsimp only; omega)]
              simp [hu0]; rfl
            · rw [htile_step c ⟨j.val + 1, hj⟩ (by dsimp only; omega) (by dsimp only; omega)]
              dsimp only [mkStepTile]
              have hz : j.val + 1 - N - 1 = 0 := by omega
              rw [hz]; rfl
          · by_cases h4 : j.val < N + u₀
            · rw [htile_step c j (by omega) (by omega),
                htile_step c ⟨j.val + 1, hj⟩ (by dsimp only; omega) (by dsimp only; omega),
                hStepTile_top (j.val - N - 1) (by omega) c.val]
              dsimp only [mkStepTile]
              have heq : j.val - N - 1 + 1 = j.val + 1 - N - 1 := by omega
              rw [heq]
            · by_cases h5 : j.val = N + u₀
              · rw [htile_step c j (by omega) (by omega),
                  htile_acc c ⟨j.val + 1, hj⟩ (by dsimp only; omega),
                  hStepTile_top (j.val - N - 1) (by omega) c.val]
                have heq : j.val - N - 1 + 1 = u₀ := by omega
                rw [heq]
              · rw [htile_acc c j (by omega), htile_fin c ⟨j.val + 1, hj⟩ (by dsimp only; omega)]
                dsimp only [encodeCfgCol, mkFinalTile]
                cases colKindOfCol W c.val <;> rfl
    let R : WangTile.Rectangle (tmToExpTiling q₀ tr e C₀ x).tiles W (N + u₀ + 3) :=
      { tile := tileFn, mem := hR_mem, horizontal := hR_horiz, vertical := hR_vert }
    have hRL : colKindOfCol W (W - 1) = .R := by
      simp [colKindOfCol, show W - 1 ≠ 0 by omega, show W - 1 + 1 = W by omega]
    refine ⟨hNpos, ?_, N + u₀ + 3, by omega, R, ?_, ?_, ?_⟩
    · dsimp only [tmToExpTiling, constTMTiles, finalRowTiles, tmFinalTile]
      simp
    · change tileFn ⟨W - 1, Nat.sub_lt hWpos Nat.one_pos⟩ ⟨N + u₀ + 3 - 1, by omega⟩ = tmFinalTile
      rw [htile_fin _ _ (by dsimp only; omega)]
      dsimp only [mkFinalTile, tmFinalTile]; rw [hRL]
    · intro c
      constructor
      · change (tileFn c ⟨0, by omega⟩).bottom = 0
        rw [htile_cnt c _ hNpos]; simp [mkCounterTile]
      · change (tileFn c ⟨N + u₀ + 3 - 1, by omega⟩).top = 0
        rw [htile_fin c _ (by dsimp only; omega)]
        dsimp only [mkFinalTile]; cases colKindOfCol W c.val <;> rfl
    · intro j
      have hjLt : j.val < N + u₀ + 3 := j.isLt
      have hL0 : colKindOfCol W 0 = .L := by simp [colKindOfCol]
      constructor
      · change (tileFn ⟨0, hWpos⟩ j).left = 0
        by_cases h1 : j.val < N
        · rw [htile_cnt _ j h1]; simp [hL0, mkCounterTile]
        · by_cases h2 : j.val = N
          · rw [htile_init _ j h2]; rfl
          · by_cases h3 : j.val ≤ N + u₀
            · rw [htile_step _ j (by omega) h3]; simp [mkStepTile]
            · by_cases h4 : j.val = N + u₀ + 1
              · rw [htile_acc _ j h4]; simp [encodeCfgCol, hL0]
              · rw [htile_fin _ j (by omega)]; dsimp only [mkFinalTile]; rw [hL0]
      · change (tileFn ⟨W - 1, Nat.sub_lt hWpos Nat.one_pos⟩ j).right = 0
        by_cases h1 : j.val < N
        · rw [htile_cnt _ j h1]; simp [hRL, mkCounterTile]
        · by_cases h2 : j.val = N
          · rw [htile_init _ j h2]; dsimp only [mkInitTile]
            split_ifs <;> first | rfl | omega
          · by_cases h3 : j.val ≤ N + u₀
            · rw [htile_step _ j (by omega) h3]; simp [mkStepTile, show W - 1 + 1 = W by omega]
            · by_cases h4 : j.val = N + u₀ + 1
              · rw [htile_acc _ j h4]; simp [encodeCfgCol, hRL]
              · rw [htile_fin _ j (by omega)]; dsimp only [mkFinalTile]; rw [hRL]

/-! ### Part 3: Polynomial-Time Computability and `EXPSPACE`-Completeness -/

private theorem polyTime_unary_pow_const (e : ℕ) :
    ComputableInPolyTime (fun n : ℕ ↦ n ^ e) encUnary encUnary := by
  induction e with
  | zero => exact ComputableInPolyTime.const 1
  | succ e ih =>
    have heq : (fun n : ℕ ↦ n ^ (e + 1)) = fun n ↦ n ^ e * n := by
      funext n; rw [pow_succ]
    rw [heq]
    exact ComputableInPolyTime.unary_mul.comp
      (ih.prod (ComputableInPolyTime.id' (encIn := encUnary)))

private theorem comp_of_fun_eq {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {f : α → β} {g : β → γ} {h : α → γ}
    (hg : ComputableInPolyTime g encB encC) (hf : ComputableInPolyTime f encA encB)
    (heq : ∀ a, g (f a) = h a) : ComputableInPolyTime h encA encC := by
  have hfun : h = g ∘ f := funext fun a ↦ (heq a).symm
  rw [hfun]; exact hg.comp hf

private theorem polyTime_mkWangTile {α : Type} {encIn : α ↪ List Bool}
    {ft fb fl fr : α → ℕ}
    (ht : ComputableInPolyTime ft encIn encNat)
    (hb : ComputableInPolyTime fb encIn encNat)
    (hl : ComputableInPolyTime fl encIn encNat)
    (hr : ComputableInPolyTime fr encIn encNat) :
    ComputableInPolyTime (fun a ↦ (⟨ft a, fb a, fl a, fr a⟩ : WangTile)) encIn encWangTile := by
  have h1 := ht.prod (hb.prod (hl.prod hr))
  have h2 : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × ℕ ↦ (⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩ : WangTile))
      (encPair encNat (encPair encNat (encPair encNat encNat))) encWangTile :=
    ComputableInPolyTime.of_eq fun ⟨a, b, c, d⟩ ↦
      encOfEquiv_apply Cslib.WangTile.equivProd
        (encPair encNat (encPair encNat (encPair encNat encNat))) ⟨a, b, c, d⟩
  exact comp_of_fun_eq h2 h1 fun _ ↦ rfl

private theorem polyTime_mkCounterTile (ck : ColKind) (carry bit : Bool) :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ mkCounterTile p.1 p.2 ck carry bit)
      (encPair encUnary encUnary) encWangTile := by
  unfold mkCounterTile
  have hN := ComputableInPolyTime.fst encUnary encUnary
  have hr := ComputableInPolyTime.snd encUnary encUnary
  have hr1 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.2 + 1)
      (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.unary_add.comp (hr.prod (ComputableInPolyTime.const 1))
  have hrm1 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.2 - 1)
      (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.unary_sub.comp (hr.prod (ComputableInPolyTime.const 1))
  have hlast := ComputableInPolyTime.decide_eq' hr1 hN
  have hr0 := ComputableInPolyTime.decide_eq' hr (ComputableInPolyTime.const 0)
  have hAff (a b : ℕ) {f : ℕ × ℕ → ℕ}
      (hf : ComputableInPolyTime f (encPair encUnary encUnary) encUnary) :
      ComputableInPolyTime (fun p : ℕ × ℕ ↦ a * f p + b) (encPair encUnary encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_mul.comp
          ((ComputableInPolyTime.const a).prod hf)).prod (ComputableInPolyTime.const b)))
  have hvC_top : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ vCount p.2 ck (carry && bit)) (encPair encUnary encUnary) encNat := by
    have heq : (fun p : ℕ × ℕ ↦ vCount p.2 ck (carry && bit)) =
        fun p ↦ 24 * p.2 + (4 * (6 + 2 * colKindCode ck + (carry && bit).toNat) + 1) := by
      funext p; unfold vCount; ring
    rw [heq]; exact hAff 24 _ hr
  have hvC_bot : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ vCount (p.2 - 1) ck carry) (encPair encUnary encUnary) encNat := by
    have heq : (fun p : ℕ × ℕ ↦ vCount (p.2 - 1) ck carry) =
        fun p ↦ 24 * (p.2 - 1) + (4 * (6 + 2 * colKindCode ck + carry.toNat) + 1) := by
      funext p; unfold vCount; ring
    rw [heq]; exact hAff 24 _ hrm1
  have htop : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ if p.2 + 1 = p.1 then vStart ck else vCount p.2 ck (carry && bit))
      (encPair encUnary encUnary) encNat := by
    have heq : (fun p : ℕ × ℕ ↦ if p.2 + 1 = p.1 then vStart ck else vCount p.2 ck (carry && bit)) =
        fun p ↦
          if decide (p.2 + 1 = p.1) = true then vStart ck else vCount p.2 ck (carry && bit) := by
      funext p; simp
    rw [heq]
    exact ComputableInPolyTime.ite' hlast
      (ComputableInPolyTime.const (encOut := encNat) (vStart ck)) hvC_top
  have hbot : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ if p.2 = 0 then 0 else vCount (p.2 - 1) ck carry)
      (encPair encUnary encUnary) encNat := by
    have heq : (fun p : ℕ × ℕ ↦ if p.2 = 0 then 0 else vCount (p.2 - 1) ck carry) =
        fun p ↦ if decide (p.2 = 0) = true then 0 else vCount (p.2 - 1) ck carry := by
      funext p; simp
    rw [heq]
    exact ComputableInPolyTime.ite' hr0
      (ComputableInPolyTime.const (encOut := encNat) 0) hvC_bot
  have hleft : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ if ck = .L then 0 else hCount p.2 bit)
      (encPair encUnary encUnary) encNat := by
    by_cases hL : ck = .L
    · simp only [hL, ↓reduceIte]; exact ComputableInPolyTime.const (encOut := encNat) 0
    · simp only [hL, ↓reduceIte]
      have heq : (fun p : ℕ × ℕ ↦ hCount p.2 bit) =
          fun p ↦ 8 * p.2 + (4 * bit.toNat + 1) := by funext p; unfold hCount; ring
      rw [heq]; exact hAff 8 _ hr
  have hright : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ if ck = .R then 0 else hCount p.2 (xor bit carry))
      (encPair encUnary encUnary) encNat := by
    by_cases hR : ck = .R
    · simp only [hR, ↓reduceIte]; exact ComputableInPolyTime.const (encOut := encNat) 0
    · simp only [hR, ↓reduceIte]
      have heq : (fun p : ℕ × ℕ ↦ hCount p.2 (xor bit carry)) =
          fun p ↦ 8 * p.2 + (4 * (xor bit carry).toNat + 1) := by funext p; unfold hCount; ring
      rw [heq]; exact hAff 8 _ hr
  exact polyTime_mkWangTile htop hbot hleft hright

private theorem polyTime_counterRowTiles :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ counterRowTiles p.1 p.2)
      (encPair encUnary encUnary) (encList encWangTile) := by
  have hN := ComputableInPolyTime.fst encUnary encUnary
  have hr := ComputableInPolyTime.snd encUnary encUnary
  have hr1 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.2 + 1)
      (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.unary_add.comp (hr.prod (ComputableInPolyTime.const 1))
  have hlast : ComputableInPolyTime (fun p : ℕ × ℕ ↦ decide (p.2 + 1 = p.1))
      (encPair encUnary encUnary) encBool :=
    ComputableInPolyTime.decide_eq' hr1 hN
  have hr0 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ decide (p.2 = 0))
      (encPair encUnary encUnary) encBool :=
    ComputableInPolyTime.decide_eq' hr (ComputableInPolyTime.const 0)
  have hbranch (carry : Bool) : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦
        ([(.L, false), (.M, false), (.M, true), (.R, false), (.R, true)] :
          List (ColKind × Bool)).flatMap fun e ↦
            if (decide (p.2 + 1 = p.1) && ((carry && e.2) != decide (e.1 = .R))) = true then []
            else [mkCounterTile p.1 p.2 e.1 carry e.2])
      (encPair encUnary encUnary) (encList encWangTile) := by
    refine ComputableInPolyTime.flatMapConst _ fun e _ ↦ ?_
    have hcond : ComputableInPolyTime
        (fun p : ℕ × ℕ ↦ decide (p.2 + 1 = p.1) && ((carry && e.2) != decide (e.1 = .R)))
        (encPair encUnary encUnary) encBool :=
      ComputableInPolyTime.bool_and' hlast
        (ComputableInPolyTime.const ((carry && e.2) != decide (e.1 = .R)))
    have hsing : ComputableInPolyTime
        (fun p : ℕ × ℕ ↦ [mkCounterTile p.1 p.2 e.1 carry e.2])
        (encPair encUnary encUnary) (encList encWangTile) :=
      comp_of_fun_eq (ComputableInPolyTime.cons encWangTile)
        ((polyTime_mkCounterTile e.1 carry e.2).prod (ComputableInPolyTime.const []))
        fun _ ↦ rfl
    exact ComputableInPolyTime.ite' hcond (ComputableInPolyTime.const []) hsing
  have heq : (fun p : ℕ × ℕ ↦ counterRowTiles p.1 p.2) =
      fun p ↦ if decide (p.2 = 0) = true then
          ([(.L, false), (.M, false), (.M, true), (.R, false), (.R, true)] :
            List (ColKind × Bool)).flatMap fun e ↦
              if (decide (p.2 + 1 = p.1) && ((true && e.2) != decide (e.1 = .R))) = true then []
              else [mkCounterTile p.1 p.2 e.1 true e.2]
        else
          (([(.L, false), (.M, false), (.M, true), (.R, false), (.R, true)] :
            List (ColKind × Bool)).flatMap fun e ↦
              if (decide (p.2 + 1 = p.1) && ((false && e.2) != decide (e.1 = .R))) = true then []
              else [mkCounterTile p.1 p.2 e.1 false e.2]) ++
          (([(.L, false), (.M, false), (.M, true), (.R, false), (.R, true)] :
            List (ColKind × Bool)).flatMap fun e ↦
              if (decide (p.2 + 1 = p.1) && ((true && e.2) != decide (e.1 = .R))) = true then []
              else [mkCounterTile p.1 p.2 e.1 true e.2]) := by
    funext ⟨N, r⟩
    by_cases h : r = 0 <;> simp [counterRowTiles, h]
  rw [heq]
  exact ComputableInPolyTime.ite' hr0 (hbranch true)
    ((ComputableInPolyTime.listAppend encWangTile).comp ((hbranch false).prod (hbranch true)))

private theorem polyTime_counterTiles :
    ComputableInPolyTime counterTiles encUnary (encList encWangTile) := by
  unfold counterTiles
  exact ComputableInPolyTime.flatMapWith polyTime_counterRowTiles
    (ComputableInPolyTime.id' (encIn := encUnary)) ComputableInPolyTime.range

private theorem polyTime_initRowTilesRaw (cL cInT1 cInF1 cInT0 cInF0 cRBT cRBF cPadM cPadR : ℕ) :
    ComputableInPolyTime (initRowTilesRaw cL cInT1 cInF1 cInT0 cInF0 cRBT cRBF cPadM cPadR)
      encBits (encList encWangTile) := by
  unfold initRowTilesRaw
  have hx := ComputableInPolyTime.id' (encIn := encBits)
  have hlen := ComputableInPolyTime.length_bits
  have hrange : ComputableInPolyTime (fun x : List Bool ↦ List.range x.length)
      encBits (encList encUnary) := ComputableInPolyTime.range.comp hlen
  have hHInit {α : Type} {encIn : α ↪ List Bool} {f : α → ℕ}
      (hf : ComputableInPolyTime f encIn encUnary) :
      ComputableInPolyTime (fun a ↦ hInit (f a)) encIn encNat := by
    have heq : (fun a ↦ hInit (f a)) = fun a ↦ 4 * f a + 2 := by funext a; rfl
    rw [heq]
    exact ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_mul.comp
          ((ComputableInPolyTime.const 4).prod hf)).prod (ComputableInPolyTime.const 2)))
  have hInner : ComputableInPolyTime
      (fun x : List Bool ↦ (List.range x.length).map fun i ↦
        (⟨if i = 0 then (if x.getD i false then cInT1 else cInF1)
          else (if x.getD i false then cInT0 else cInF0),
          vStart .M, hInit (i + 1), hInit (i + 2)⟩ : WangTile))
      encBits (encList encWangTile) := by
    have hbody : ComputableInPolyTime
        (fun p : List Bool × ℕ ↦
          (⟨if p.2 = 0 then (if p.1.getD p.2 false = true then cInT1 else cInF1)
            else (if p.1.getD p.2 false = true then cInT0 else cInF0),
            vStart .M, hInit (p.2 + 1), hInit (p.2 + 2)⟩ : WangTile))
        (encPair encBits encUnary) encWangTile := by
      have hx' := ComputableInPolyTime.fst encBits encUnary
      have hi := ComputableInPolyTime.snd encBits encUnary
      have hbit := ComputableInPolyTime.bitsGetDWithInput hx' hi false
      have hi0 := ComputableInPolyTime.decide_eq' hi (ComputableInPolyTime.const 0)
      have htop : ComputableInPolyTime
          (fun p : List Bool × ℕ ↦
            if p.2 = 0 then (if p.1.getD p.2 false = true then cInT1 else cInF1)
            else (if p.1.getD p.2 false = true then cInT0 else cInF0))
          (encPair encBits encUnary) encNat := by
        have heq : (fun p : List Bool × ℕ ↦
              if p.2 = 0 then (if p.1.getD p.2 false = true then cInT1 else cInF1)
              else (if p.1.getD p.2 false = true then cInT0 else cInF0)) =
            fun p ↦ if decide (p.2 = 0) = true then
              (if p.1.getD p.2 false = true then cInT1 else cInF1)
            else (if p.1.getD p.2 false = true then cInT0 else cInF0) := by funext p; simp
        rw [heq]
        exact ComputableInPolyTime.ite' hi0
          (ComputableInPolyTime.ite' hbit
            (ComputableInPolyTime.const (encOut := encNat) cInT1)
            (ComputableInPolyTime.const (encOut := encNat) cInF1))
          (ComputableInPolyTime.ite' hbit
            (ComputableInPolyTime.const (encOut := encNat) cInT0)
            (ComputableInPolyTime.const (encOut := encNat) cInF0))
      have hi1 : ComputableInPolyTime (fun p : List Bool × ℕ ↦ p.2 + 1)
          (encPair encBits encUnary) encUnary :=
        ComputableInPolyTime.unary_add.comp (hi.prod (ComputableInPolyTime.const 1))
      have hi2 : ComputableInPolyTime (fun p : List Bool × ℕ ↦ p.2 + 2)
          (encPair encBits encUnary) encUnary :=
        ComputableInPolyTime.unary_add.comp (hi.prod (ComputableInPolyTime.const 2))
      exact polyTime_mkWangTile htop (ComputableInPolyTime.const (encOut := encNat) (vStart .M))
        (hHInit hi1) (hHInit hi2)
    exact ComputableInPolyTime.mapWith hbody hx hrange
  have hlen1 : ComputableInPolyTime (fun x : List Bool ↦ x.length + 1) encBits encUnary :=
    ComputableInPolyTime.unary_add.comp (hlen.prod (ComputableInPolyTime.const 1))
  have hlen2 : ComputableInPolyTime (fun x : List Bool ↦ x.length + 2) encBits encUnary :=
    ComputableInPolyTime.unary_add.comp (hlen.prod (ComputableInPolyTime.const 2))
  have hlen0 := ComputableInPolyTime.decide_eq' hlen (ComputableInPolyTime.const 0)
  have htRB_top : ComputableInPolyTime
      (fun x : List Bool ↦ if x.length = 0 then cRBT else cRBF) encBits encNat := by
    have heq : (fun x : List Bool ↦ if x.length = 0 then cRBT else cRBF) =
        fun x ↦ if decide (x.length = 0) = true then cRBT else cRBF := by funext x; simp
    rw [heq]
    exact ComputableInPolyTime.ite' hlen0
      (ComputableInPolyTime.const (encOut := encNat) cRBT)
      (ComputableInPolyTime.const (encOut := encNat) cRBF)
  have htRB := polyTime_mkWangTile htRB_top
    (ComputableInPolyTime.const (encOut := encNat) (vStart .M))
    (hHInit hlen1) (hHInit hlen2)
  have htPadM := polyTime_mkWangTile
    (ComputableInPolyTime.const (encOut := encNat) cPadM)
    (ComputableInPolyTime.const (encOut := encNat) (vStart .M))
    (hHInit hlen2) (hHInit hlen2)
  have htPadR := polyTime_mkWangTile
    (ComputableInPolyTime.const (encOut := encNat) cPadR)
    (ComputableInPolyTime.const (encOut := encNat) (vStart .R))
    (hHInit hlen2) (ComputableInPolyTime.const (encOut := encNat) 0)
  have htail := (ComputableInPolyTime.cons encWangTile).comp
    (htRB.prod ((ComputableInPolyTime.cons encWangTile).comp
      (htPadM.prod ((ComputableInPolyTime.cons encWangTile).comp
        (htPadR.prod (ComputableInPolyTime.const []))))))
  have hhead := (ComputableInPolyTime.listAppend encWangTile).comp
    ((ComputableInPolyTime.const ([⟨cL, vStart .L, 0, hInit 1⟩] : List WangTile)).prod hInner)
  exact (ComputableInPolyTime.listAppend encWangTile).comp (hhead.prod htail)

private theorem polyTime_tmToExpTiling {k Q : ℕ} (q₀ : Fin Q)
    (tr : Fin Q → Option Bool → (Fin k → Option Bool) → Action k Bool (Fin Q))
    (e C₀ : ℕ) :
    ComputableInPolyTime (tmToExpTiling q₀ tr e C₀) encBits encExpTilingInstance := by
  unfold tmToExpTiling
  have hlen := ComputableInPolyTime.length_bits
  have hN : ComputableInPolyTime (fun x : List Bool ↦ x.length ^ e + x.length + C₀)
      encBits encUnary :=
    ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_add.comp
        (((polyTime_unary_pow_const e).comp hlen).prod hlen)).prod
        (ComputableInPolyTime.const C₀))
  have hcnt := polyTime_counterTiles.comp hN
  have hinit := polyTime_initRowTilesRaw
    (vCellColor (initCellL (k := k) q₀))
    (vCellColor (initCellInner (k := k) q₀ true true))
    (vCellColor (initCellInner (k := k) q₀ false true))
    (vCellColor (initCellInner (k := k) q₀ true false))
    (vCellColor (initCellInner (k := k) q₀ false false))
    (vCellColor (initCellRightBlank (k := k) q₀ true))
    (vCellColor (initCellRightBlank (k := k) q₀ false))
    (vCellColor (initCellPad (k := k) q₀ .M))
    (vCellColor (initCellPad (k := k) q₀ .R))
  have htiles := (ComputableInPolyTime.listAppend encWangTile).comp
    (((ComputableInPolyTime.listAppend encWangTile).comp (hcnt.prod hinit)).prod
      (ComputableInPolyTime.const (constTMTiles q₀ tr)))
  have hfin : ComputableInPolyTime (fun _ : List Bool ↦ tmFinalTile) encBits encWangTile :=
    ComputableInPolyTime.const tmFinalTile
  have hprod := hN.prod (htiles.prod hfin)
  have hwrap : ComputableInPolyTime
      (fun p : ℕ × List WangTile × WangTile ↦ (⟨p.1, p.2.1, p.2.2⟩ : ExpTilingInstance))
      (encPair encUnary (encPair (encList encWangTile) encWangTile)) encExpTilingInstance :=
    ComputableInPolyTime.of_eq fun ⟨n, ts, f⟩ ↦
      encOfEquiv_apply _ (encPair encUnary (encPair (encList encWangTile) encWangTile))
        (⟨n, ts, f⟩ : ExpTilingInstance)
  exact comp_of_fun_eq hwrap hprod fun _ ↦ rfl

/-- **Lower bound of Proposition 7 (`prop:tiling`)**: the `2^n`-tiling problem is
`EXPSPACE`-hard under polynomial-time many-one reductions. -/
theorem expTilingProblem_expspaceHard :
    PolyTimeHard @Cslib.Complexity.EXPSPACE encExpTilingInstance ExpTilingProblem := by
  intro α enc A hA
  classical
  rw [mem_EXPSPACE_iff] at hA
  obtain ⟨e, c₁, c₂, t, k, State, hFinState, tm, htm⟩ := hA
  let _ : Fintype State := Fintype.ofFinite State
  set Q := Fintype.card State
  let eS : State ≃ Fin Q := Fintype.equivFin State
  let trFin (q : Fin Q) (inp : Option Bool) (work : Fin k → Option Bool) : Action k Bool (Fin Q) :=
    let act := tm.tr (eS.symm q) inp work
    ⟨act.inputTape, act.workTapes, act.output, act.state.map eS⟩
  let tmFin := MultiTapeTM.ofTr (eS tm.q₀) trFin
  -- Lockstep simulation between `tm` and `tmFin` on any input `x`.
  have hrun_eq : ∀ (x : List Bool) (u : ℕ),
      tmFin.runFrom (tmFin.initCfg x) u =
        (tm.runFrom (tm.initCfg x) u).mapState (Option.map eS) := by
    intro x u
    induction u with
    | zero =>
      ext <;> rfl
    | succ u ih =>
      rw [runFrom_succ, runFrom_succ, ih]
      set cfg := tm.runFrom (tm.initCfg x) u
      cases hq : cfg.state with
      | none =>
        have h1 : (cfg.mapState (Option.map eS)).state = none := by simp [Cfg.mapState, hq]
        rw [tmFin.step_of_halt h1, tm.step_of_halt hq]
      | some q =>
        have h1 : (cfg.mapState (Option.map eS)).state = some (eS q) := by simp [Cfg.mapState, hq]
        rw [tmFin.step_of_state h1, tm.step_of_state hq]
        simp only [tmFin, MultiTapeTM.tr_ofTr, trFin, eS.symm_apply_apply]
        have hin : (cfg.mapState (Option.map eS)).inputSymbol = cfg.inputSymbol := rfl
        have hwk : (cfg.mapState (Option.map eS)).workTapeSymbols = cfg.workTapeSymbols := rfl
        rw [hin, hwk]
        ext <;> rfl
  -- Consequently `tmFin` uses the exact same space bound as `tm`.
  have hSpaceFin : ∀ (a : α), tmFin.RunsInSpace (enc a) (c₁ * 2 ^ (enc a).length ^ e + c₂) := by
    intro a p
    let pOrig := MultiTapeNTM.ComputationPath.ofDeterministic tm (enc a) p.length
    have hle := (htm a).2.2 pOrig
    have hsame : p.space = pOrig.space := by
      unfold MultiTapeNTM.ComputationPath.space MultiTapeNTM.RunPath.space
        MultiTapeNTM.RunPath.spaceUsedByTape MultiTapeNTM.RunPath.visitedByTapeHead
      congr 1; funext i; congr 1
      ext z
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      have hpLen : pOrig.length = p.length := rfl
      have hpos_eq : ∀ r : Fin (p.length + 1),
          (p.toRunPath r).workTapePos i =
            (pOrig.toRunPath (r.cast (by omega))).workTapePos i := by
        intro r
        have h1 : p.toRunPath r = tmFin.runFrom (tmFin.initCfg (enc a)) r.val := by
          rw [MultiTapeTM.runPath_apply_eq_runFrom, p.head_eq]
        have h2 : pOrig.toRunPath (r.cast (by omega)) =
            tm.runFrom (tm.initCfg (enc a)) r.val := by
          rw [MultiTapeTM.runPath_apply_eq_runFrom, pOrig.head_eq]; rfl
        rw [h1, h2, hrun_eq]; rfl
      refine ⟨fun ⟨r, hr⟩ ↦ ⟨r.cast (by omega), (hpos_eq r).symm.trans hr⟩,
        fun ⟨r, hr⟩ ↦ ⟨r.cast (by omega), (hpos_eq (r.cast (by omega))).trans (by simpa using hr)⟩⟩
    rw [hsame]
    exact hle
  -- Choose `C₀ = c₁ + c₂ + 3` so `c₁ * 2^(L^e) + c₂ < 2^(L^e + L + C₀)`.
  set C₀ := c₁ + c₂ + 3
  refine ⟨fun a ↦ tmToExpTiling (eS tm.q₀) trFin e C₀ (enc a), ?_, fun a ↦ ?_⟩
  · exact (polyTime_tmToExpTiling (eS tm.q₀) trFin e C₀).comp
      (ComputableInPolyTime.of_eq (f := fun a : α ↦ enc a) (encIn := enc) (encOut := encBits)
        fun _ ↦ rfl)
  · have hSlt :
        c₁ * 2 ^ (enc a).length ^ e + c₂ < 2 ^ ((enc a).length ^ e + (enc a).length + C₀) := by
      have h1 : c₁ + c₂ + 1 ≤ 2 ^ (c₁ + c₂) := by
        have := Nat.lt_two_pow_self (n := c₁ + c₂)
        omega
      have h2 : 1 ≤ 2 ^ (enc a).length ^ e := Nat.one_le_two_pow
      have h3 : c₁ * 2 ^ (enc a).length ^ e + c₂ < (c₁ + c₂ + 1) * 2 ^ (enc a).length ^ e := by
        nlinarith
      have h4 : (c₁ + c₂ + 1) * 2 ^ (enc a).length ^ e ≤ 2 ^ (c₁ + c₂) * 2 ^ (enc a).length ^ e :=
        Nat.mul_le_mul_right _ h1
      have h5 : 2 ^ (c₁ + c₂) * 2 ^ (enc a).length ^ e = 2 ^ ((enc a).length ^ e + (c₁ + c₂)) := by
        rw [← pow_add, Nat.add_comm]
      have h6 : 2 ^ ((enc a).length ^ e + (c₁ + c₂)) ≤
          2 ^ ((enc a).length ^ e + (enc a).length + C₀) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    change a ∈ A ↔ HasExpTiling (tmToExpTiling (eS tm.q₀) trFin e C₀ (enc a))
    rw [hasExpTiling_tmToExpTiling_iff (eS tm.q₀) trFin e C₀ (by omega) (enc a) hSlt (hSpaceFin a)]
    obtain ⟨u₁, hu₁_halt, hu₁_out⟩ := (htm a).1
    constructor
    · intro ha
      refine ⟨u₁, ?_, ?_⟩
      · rw [hrun_eq]
        change Option.map eS (tm.runFrom (tm.initCfg (enc a)) u₁).state = none
        rw [show (tm.runFrom (tm.initCfg (enc a)) u₁).state = none from hu₁_halt]; rfl
      · rw [hrun_eq]
        have hind : MultiTapeTM.indicator A a = true := (indicator_eq_true_iff A a).mpr ha
        simpa [Cfg.mapState, hind] using hu₁_out
    · rintro ⟨u₂, hu₂_halt, hu₂_out⟩
      rw [hrun_eq] at hu₂_halt hu₂_out
      have hu₂_h : (tm.runFrom (tm.initCfg (enc a)) u₂).Halted := by
        unfold Cfg.Halted at hu₂_halt ⊢
        simpa [Cfg.mapState] using hu₂_halt
      have hu₂_o : (tm.runFrom (tm.initCfg (enc a)) u₂).output = [true] := hu₂_out
      have heq_out : (tm.runFrom (tm.initCfg (enc a)) u₁).output =
          (tm.runFrom (tm.initCfg (enc a)) u₂).output := by
        rcases le_total u₁ u₂ with hle | hle
        · exact congrArg Cfg.output (tm.runFrom_eq_of_halt _ hle hu₁_halt).symm
        · exact congrArg Cfg.output (tm.runFrom_eq_of_halt _ hle hu₂_h)
      rw [hu₁_out, hu₂_o] at heq_out
      change [MultiTapeTM.indicator A a] = [true] at heq_out
      simp only [List.cons.injEq, and_true] at heq_out
      exact (indicator_eq_true_iff A a).mp heq_out

/-- **Proposition 7 (`prop:tiling`)**: the `2^n`-tiling problem is `EXPSPACE`-complete under
polynomial-time many-one reductions. -/
theorem expTilingProblem_expspaceComplete :
    PolyTimeComplete @Cslib.Complexity.EXPSPACE encExpTilingInstance ExpTilingProblem :=
  ⟨expTilingProblem_mem_EXPSPACE, expTilingProblem_expspaceHard⟩

end Papers.arxiv_2510_19315
