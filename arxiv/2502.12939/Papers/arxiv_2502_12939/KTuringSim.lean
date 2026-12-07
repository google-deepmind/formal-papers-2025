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

public import Papers.arxiv_2502_12939.GapNormalForm
public import Papers.arxiv_2502_12939.GapNormalFormInv
public import Papers.arxiv_2502_12939.KTuringSimExpand
public import Papers.arxiv_2502_12939.KTuringSimStep
public import Papers.arxiv_2502_12939.KTuringSimCompact
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `K`-Turing Machine Simulation by `BSS_K` Machines (Lemma `lemma:turing`)

This module assembles the complete simulation of any `K`-Turing machine `M : KTuringMachine K bo`
by a `BSS_K` machine (`main.tex:642-657`, `main.tex:1580-1742`):

1. Phase 1a (`initFlow`): `inputMap xs ↦ gapNormalForm xs`.
2. Phase 1b (`expandGapFlow`): `gapNormalForm xs ↦ initSimTape B xs` (`SimTape` of initial config).
3. Phase 2 (`ktmPhase2Flow`): step-for-step simulation of `M` in `O(t)` steps and `O(s)` space.
4. Phase 3a-pre (`clearRegsFlow`): zero out the `|R|` registers in block `1`.
5. Phase 3a (`compactBodyFlow`) + Phase 3b (`initInvFlow`): lifted via `BSSFlow.RunsTo.congr_band`
   to extract `outputMap y' = ys` in `O(|ys|² + 1)` time and `O(|ys| + 1)` space.

## Main results

* `Papers.arxiv_2502_12939.exists_bss_simulating_ktm`: per-input simulation with exact time
  `c * (t + |xs|² + |ys|² + 1)` and space `c * M.spaceUsed xs t + c`.
* `Papers.arxiv_2502_12939.lemma_turing`: Lemma `lemma:turing` (`main.tex:642-657`).
* `Papers.arxiv_2502_12939.ktm_inPK`, `Papers.arxiv_2502_12939.ktm_inPSPACEK`,
  `Papers.arxiv_2502_12939.ktm_polySpaceComputable`: complexity-class transfer corollaries.
-/

public section

namespace Papers.arxiv_2502_12939

universe u

section BandTransfer

open BSSFlow

variable {K : Type u} [Semiring K] {bo : BranchOrder K} {S : Type}

/-- Position translation invariance for `BSSFlow.Eval`. -/
theorem eval_shift_pos {F : BSSFlow K bo S} {lo hi pos posFin : ℤ} {s : Option S}
    {x xFin : Tape K} {t : ℕ} (h : F.Eval lo hi s x pos xFin posFin t) (d : ℤ) :
    F.Eval (lo + d) (hi + d) s x (pos + d) xFin (posFin + d) t := by
  induction h with
  | exit x pos => exact .exit x (pos + d)
  | @step s x xFin pos posFin t hband hrest ih =>
    refine .step (fun c hc => ?_) ?_
    · have := hband c hc; omega
    · simp only [stepState_match] at ih ⊢
      cases hinst : F.inst s with
      | compute op next =>
        simp only [hinst] at ih ⊢; exact ih
      | branch negNext posNext =>
        simp only [hinst] at ih ⊢
        split_ifs at ih ⊢ <;> exact ih
      | shift dir next =>
        simp only [hinst] at ih ⊢
        have hpos : pos + dir.delta + d = pos + d + dir.delta := by omega
        rwa [← hpos]

/-- Position translation invariance for `BSSFlow.RunsTo`. -/
theorem runsTo_shift_pos {F : BSSFlow K bo S} {x x' : Tape K} {pos pos' lo hi : ℤ} {t : ℕ}
    (h : F.RunsTo x x' pos pos' lo hi t) (d : ℤ) :
    F.RunsTo x x' (pos + d) (pos' + d) (lo + d) (hi + d) t :=
  eval_shift_pos h d

/-- Local tape-congruence transfer for `BSSFlow.Eval`: if `x₁` and `x₂` agree on every relative
coordinate `c` whose absolute position `pos + c` lies in `[lo, hi]`, then `F` executes identically
on `x₂` and terminates with a tape `x₂'` agreeing with `x₁'` on `[lo - pos', hi - pos']`. -/
theorem eval_congr_band {F : BSSFlow K bo S} {lo hi pos posFin : ℤ} {s : Option S}
    {x₁ x₁' : Tape K} {t : ℕ} (h : F.Eval lo hi s x₁ pos x₁' posFin t) :
    ∀ x₂ : Tape K,
      (∀ c : ℤ, lo ≤ pos + c → pos + c ≤ hi → x₁ c = x₂ c) →
      ∃ x₂' : Tape K,
        F.Eval lo hi s x₂ pos x₂' posFin t ∧
        (∀ c : ℤ, lo ≤ posFin + c → posFin + c ≤ hi → x₁' c = x₂' c) := by
  induction h with
  | exit x pos =>
    intro x₂ hag
    exact ⟨x₂, .exit x₂ pos, hag⟩
  | @step s x₁ x₁' pos posFin t hband hrest ih =>
    intro x₂ hag
    have hstep_ag :
        (F.stepState s x₁ pos).1 = (F.stepState s x₂ pos).1 ∧
        (F.stepState s x₁ pos).2.2 = (F.stepState s x₂ pos).2.2 ∧
        (∀ c : ℤ, lo ≤ (F.stepState s x₁ pos).2.2 + c →
          (F.stepState s x₁ pos).2.2 + c ≤ hi →
          (F.stepState s x₁ pos).2.1 c = (F.stepState s x₂ pos).2.1 c) := by
      simp only [stepState_match]
      cases hinst : F.inst s with
      | compute op next =>
        refine ⟨rfl, rfl, fun c hc1 hc2 => ?_⟩
        cases op with
        | const i a =>
          simp only [BSSCompOp.apply_const, tapeSet_apply]
          split_ifs
          · rfl
          · exact hag c hc1 hc2
        | add i j k =>
          have hjB : lo ≤ pos + j ∧ pos + j ≤ hi := hband j (by simp [stateCoords_match, hinst])
          have hkB : lo ≤ pos + k ∧ pos + k ≤ hi := hband k (by simp [stateCoords_match, hinst])
          simp only [BSSCompOp.apply_add, tapeSet_apply]
          split_ifs
          · rw [hag j hjB.1 hjB.2, hag k hkB.1 hkB.2]
          · exact hag c hc1 hc2
        | mul i j k =>
          have hjB : lo ≤ pos + j ∧ pos + j ≤ hi := hband j (by simp [stateCoords_match, hinst])
          have hkB : lo ≤ pos + k ∧ pos + k ≤ hi := hband k (by simp [stateCoords_match, hinst])
          simp only [BSSCompOp.apply_mul, tapeSet_apply]
          split_ifs
          · rw [hag j hjB.1 hjB.2, hag k hkB.1 hkB.2]
          · exact hag c hc1 hc2
      | branch negNext posNext =>
        have h1B : lo ≤ pos + 1 ∧ pos + 1 ≤ hi := hband 1 (by simp [stateCoords_match, hinst])
        have h2B : lo ≤ pos + 2 ∧ pos + 2 ≤ hi := hband 2 (by simp [stateCoords_match, hinst])
        rw [hag 1 h1B.1 h1B.2, hag 2 h2B.1 h2B.2]
        split_ifs <;> exact ⟨rfl, rfl, hag⟩
      | shift dir next =>
        refine ⟨rfl, rfl, fun c hc1 hc2 => ?_⟩
        cases dir with
        | left =>
          simp only [BSSShiftDir.apply_left, BSSShiftDir.delta_left, shiftLeft_apply] at hc1 hc2 ⊢
          exact hag (c + 1) (by omega) (by omega)
        | right =>
          simp only [BSSShiftDir.apply_right, BSSShiftDir.delta_right, shiftRight_apply]
            at hc1 hc2 ⊢
          exact hag (c - 1) (by omega) (by omega)
    obtain ⟨x₂', hEv, hag'⟩ := ih (F.stepState s x₂ pos).2.1 (fun c hc1 hc2 =>
      hstep_ag.2.2 c hc1 hc2)
    refine ⟨x₂', .step hband ?_, hag'⟩
    rw [← hstep_ag.1, ← hstep_ag.2.1]
    exact hEv

/-- Local tape-congruence transfer for `BSSFlow.RunsTo`. -/
theorem runsTo_congr_band {F : BSSFlow K bo S} {x₁ x₁' : Tape K} {pos pos' lo hi : ℤ} {t : ℕ}
    (h : F.RunsTo x₁ x₁' pos pos' lo hi t) (x₂ : Tape K)
    (hag : ∀ c : ℤ, lo ≤ pos + c → pos + c ≤ hi → x₁ c = x₂ c) :
    ∃ x₂' : Tape K,
      F.RunsTo x₂ x₂' pos pos' lo hi t ∧
      (∀ c : ℤ, lo ≤ pos' + c → pos' + c ≤ hi → x₁' c = x₂' c) :=
  eval_congr_band h x₂ hag

end BandTransfer

section ClearRegs

open BSSFlow

variable {K : Type u} [Semiring K] {bo : BranchOrder K}

/-- Straight-line flowchart zeroing all `|R|` register cells `regOff M r.val` in block `1`. -/
def clearRegsFlow (M : KTuringMachine K bo) : BSSFlow K bo (Fin (Fintype.card M.R)) where
  entry := if h : 0 < Fintype.card M.R then some ⟨0, h⟩ else none
  inst r :=
    .compute (.const (regOff M r.val) 0)
      (if h : r.val + 1 < Fintype.card M.R then some ⟨r.val + 1, h⟩ else none)

private theorem eval_clearRegsFlow (M : KTuringMachine K bo) {lo hi pos : ℤ}
    (hlo : lo ≤ pos + 1) (hhi : pos + (simBlockWidth M : ℤ) ≤ hi) :
    ∀ (k : ℕ) (_hk : k ≤ Fintype.card M.R) (x : Tape K),
      (clearRegsFlow M).Eval lo hi
        (if h : k < Fintype.card M.R then some ⟨k, h⟩ else none) x pos
        (foldCompOps
          (((List.finRange (Fintype.card M.R)).drop k).map fun r => .const (regOff M r.val) 0) x)
        pos (Fintype.card M.R - k) := by
  have hB : simBlockWidth M = 2 * (10 + Fintype.card M.Γ + Fintype.card M.R) := rfl
  intro k hk
  induction hd : Fintype.card M.R - k generalizing k with
  | zero =>
    intro x
    have hkEq : k = Fintype.card M.R := by omega
    subst hkEq
    have hdrop : (List.finRange (Fintype.card M.R)).drop (Fintype.card M.R) = [] := by simp
    simp only [lt_irrefl, ↓reduceDIte, hdrop, List.map_nil, foldCompOps_nil]
    exact .exit _ _
  | succ d ih =>
    intro x
    have hklt : k < Fintype.card M.R := by omega
    simp only [hklt, ↓reduceDIte]
    have hdrop : (List.finRange (Fintype.card M.R)).drop k =
        ⟨k, hklt⟩ :: (List.finRange (Fintype.card M.R)).drop (k + 1) := by
      have hlt' : k < (List.finRange (Fintype.card M.R)).length := by simp [hklt]
      rw [List.drop_eq_getElem_cons hlt']
      simp
    rw [hdrop, List.map_cons, foldCompOps_cons, BSSCompOp.apply_const]
    refine .step (fun c hc => by
      simp only [stateCoords_match, clearRegsFlow, BSSCompOp.coords_const,
        Finset.mem_singleton] at hc
      subst hc; rw [regOff_eq]; omega) ?_
    simp only [stepState_match, clearRegsFlow, BSSCompOp.apply_const]
    have hsub : Fintype.card M.R - (k + 1) = d := by omega
    change (clearRegsFlow M).Eval lo hi _ _ _ _ _ _
    simpa only [hsub] using ih (k + 1) (by omega) hsub (tapeSet x (regOff M k) 0)

private theorem foldCompOps_clearRegs (M : KTuringMachine K bo) (x : Tape K) (i : ℤ) :
    foldCompOps ((List.finRange (Fintype.card M.R)).map fun r => .const (regOff M r.val) 0) x i =
      if 6 + (Fintype.card M.Γ : ℤ) ≤ i ∧
          i < 6 + (Fintype.card M.Γ : ℤ) + (Fintype.card M.R : ℤ) then 0 else x i := by
  have hgen : ∀ (L : List (Fin (Fintype.card M.R))) (x : Tape K) (i : ℤ),
      foldCompOps (L.map fun r => BSSCompOp.const (K := K) (regOff M r.val) 0) x i =
        if ∃ r ∈ L, regOff M r.val = i then 0 else x i := by
    intro L
    induction L with
    | nil => intro x i; simp
    | cons r L ih =>
      intro x i
      simp only [List.map_cons, foldCompOps_cons, BSSCompOp.apply_const, ih, tapeSet_apply]
      by_cases hex : ∃ r' ∈ L, regOff M r'.val = i
      · have hex' : ∃ r' ∈ r :: L, regOff M r'.val = i :=
          let ⟨r', hr', h⟩ := hex; ⟨r', List.mem_cons_of_mem r hr', h⟩
        simp only [eq_true hex, eq_true hex', ↓reduceIte]
      · by_cases hr : i = regOff M r.val
        · subst hr
          have hex' : ∃ r' ∈ r :: L, regOff M r'.val = regOff M r.val :=
            ⟨r, List.mem_cons_self, rfl⟩
          simp only [eq_false hex, eq_true hex', ↓reduceIte]
        · have hnot : ¬ ∃ r' ∈ r :: L, regOff M r'.val = i := by
            rintro ⟨r', hr', heq⟩
            rcases List.mem_cons.mp hr' with rfl | hmem
            · exact hr heq.symm
            · exact hex ⟨r', hmem, heq⟩
          simp only [eq_false hex, eq_false hnot, hr, ↓reduceIte]
  rw [hgen]
  have hiff : (∃ r ∈ List.finRange (Fintype.card M.R), regOff M r.val = i) ↔
      (6 + (Fintype.card M.Γ : ℤ) ≤ i ∧
        i < 6 + (Fintype.card M.Γ : ℤ) + (Fintype.card M.R : ℤ)) := by
    constructor
    · rintro ⟨r, _, rfl⟩; have := r.isLt; rw [regOff_eq]; omega
    · rintro ⟨h1, h2⟩
      refine ⟨⟨(i - (6 + (Fintype.card M.Γ : ℤ))).toNat, by omega⟩, List.mem_finRange _, ?_⟩
      rw [regOff_eq]; dsimp only
      have : ((i - (6 + (Fintype.card M.Γ : ℤ))).toNat : ℤ) =
          i - (6 + (Fintype.card M.Γ : ℤ)) := Int.toNat_of_nonneg (by omega)
      omega
  by_cases h : 6 + (Fintype.card M.Γ : ℤ) ≤ i ∧
      i < 6 + (Fintype.card M.Γ : ℤ) + (Fintype.card M.R : ℤ)
  · simp only [eq_true h, eq_true (hiff.mpr h), ↓reduceIte]
  · simp only [eq_false h, eq_false (mt hiff.mp h), ↓reduceIte]

/-- Running `clearRegsFlow M` on a halted `SimTape` with `M.HasKOutput cfg.tape ys` produces a
tape agreeing with `initSimTape (simBlockWidth M) ys` on the entire band `[0, B * (|ys| + 1)]`. -/
theorem runsTo_clearRegsFlow (M : KTuringMachine K bo) {cfg : M.Config} {x : Tape K}
    {ys : List K} (hx : SimTape M cfg x) (hout : M.HasKOutput cfg.tape ys)
    {pos lo hi : ℤ} (hlo : lo ≤ pos + 1) (hhi : pos + (simBlockWidth M : ℤ) ≤ hi) :
    ∃ x'' : Tape K,
      (clearRegsFlow M).RunsTo x x'' pos pos lo hi (Fintype.card M.R) ∧
      (∀ c : ℤ, 0 ≤ c → c ≤ (simBlockWidth M : ℤ) * ((ys.length : ℤ) + 1) →
        initSimTape (simBlockWidth M) ys c = x'' c) := by
  obtain ⟨hout1, hout2⟩ := M.hasKOutput_iff.mp hout
  have hB : simBlockWidth M = 2 * (10 + Fintype.card M.Γ + Fintype.card M.R) := rfl
  set x'' := foldCompOps
    ((List.finRange (Fintype.card M.R)).map fun r => .const (regOff M r.val) 0) x
  refine ⟨x'', ?_, ?_⟩
  · have hrun := eval_clearRegsFlow M hlo hhi 0 (Nat.zero_le _) x
    simpa [BSSFlow.runsTo_iff, clearRegsFlow, x''] using hrun
  · intro c hc0 hcHi
    rw [foldCompOps_clearRegs]
    by_cases hR : 6 + (Fintype.card M.Γ : ℤ) ≤ c ∧
        c < 6 + (Fintype.card M.Γ : ℤ) + (Fintype.card M.R : ℤ)
    · simp only [eq_true hR, ↓reduceIte]
      rw [initSimTape_apply]
      have hm : (c - 1) % (simBlockWidth M : ℤ) = c - 1 :=
        Int.emod_eq_of_lt (by omega) (by omega)
      simp only [hm]
      split_ifs <;> first | omega | rfl
    · simp only [eq_false hR, ↓reduceIte]
      by_cases hc0' : c = 0
      · subst hc0'
        have hblk0 := hx 0 (simBlockWidth M) (by omega) (le_refl _)
        have h0eq : (simBlockWidth M : ℤ) * (0 - 1) + (simBlockWidth M : ℤ) = 0 := by omega
        rw [h0eq] at hblk0
        rw [hblk0, initSimTape_apply]
        have hn1 : ¬ (1 ≤ (0 : ℤ) ∧ (0 : ℤ) ≤ (simBlockWidth M : ℤ) * (ys.length : ℤ)) := by omega
        simp only [eq_false hn1, ↓reduceIte]
        exact (blockCellVal_of_ge M cfg 0 (by
          change 6 + Fintype.card M.Γ + Fintype.card M.R ≤
            2 * (10 + Fintype.card M.Γ + Fintype.card M.R)
          omega)).symm
      · have hc1 : 1 ≤ c := by omega
        set j : ℤ := (c - 1) / (simBlockWidth M : ℤ) + 1
        set o : ℕ := ((c - 1) % (simBlockWidth M : ℤ)).toNat + 1
        have hmod_nn : 0 ≤ (c - 1) % (simBlockWidth M : ℤ) :=
          Int.emod_nonneg (c - 1) (by omega)
        have hmod_lt : (c - 1) % (simBlockWidth M : ℤ) < (simBlockWidth M : ℤ) :=
          Int.emod_lt_of_pos (c - 1) (by omega)
        have ho1 : 1 ≤ o := by omega
        have ho2 : o ≤ simBlockWidth M := by omega
        have hcEq : (simBlockWidth M : ℤ) * (j - 1) + (o : ℤ) = c := by
          have hdm := Int.emod_add_mul_ediv (c - 1) (simBlockWidth M : ℤ)
          have htoNat : (((c - 1) % (simBlockWidth M : ℤ)).toNat : ℤ) =
              (c - 1) % (simBlockWidth M : ℤ) := Int.toNat_of_nonneg hmod_nn
          have hj1 : j - 1 = (c - 1) / (simBlockWidth M : ℤ) := by dsimp only [j]; omega
          have ho' : (o : ℤ) = (c - 1) % (simBlockWidth M : ℤ) + 1 := by
            dsimp only [o]; omega
          rw [hj1, ho']; linarith only [hdm]
        have hxEq : x c = blockCellVal M cfg j o := by rw [← hcEq]; exact hx j o ho1 ho2
        rw [hxEq]
        have hj_ge1 : 1 ≤ j := by
          have : 0 ≤ (c - 1) / (simBlockWidth M : ℤ) := Int.ediv_nonneg (by omega) (by omega)
          dsimp only [j]; omega
        have hj_le : j ≤ (ys.length : ℤ) + 1 := by
          have : (c - 1) / (simBlockWidth M : ℤ) < (ys.length : ℤ) + 1 :=
            Int.ediv_lt_of_lt_mul (by omega) (by linarith only [hcHi])
          dsimp only [j]; omega
        have hoff : (c - 1) % (simBlockWidth M : ℤ) + 1 = (o : ℤ) := by
          have htoNat : (((c - 1) % (simBlockWidth M : ℤ)).toNat : ℤ) =
              (c - 1) % (simBlockWidth M : ℤ) := Int.toNat_of_nonneg hmod_nn
          dsimp only [o]; omega
        rw [initSimTape_apply]
        by_cases hj_in : j ≤ (ys.length : ℤ)
        · have h1 : 1 ≤ c ∧ c ≤ (simBlockWidth M : ℤ) * (ys.length : ℤ) := by
            constructor
            · exact hc1
            · rw [← hcEq]
              have hBpos : (0 : ℤ) < (simBlockWidth M : ℤ) := by omega
              have ho2Z : (o : ℤ) ≤ (simBlockWidth M : ℤ) := by omega
              nlinarith only [hBpos, hj_in, ho2Z]
          have hlt : ((c - 1) / (simBlockWidth M : ℤ)).toNat < ys.length := by
            dsimp only [j] at hj_ge1 hj_in; omega
          have htape : cfg.tape j = .inr (ys[((c - 1) / (simBlockWidth M : ℤ)).toNat]'hlt) := by
            have hjEq : j = ((((c - 1) / (simBlockWidth M : ℤ)).toNat : ℕ) : ℤ) + 1 := by
              have : 0 ≤ (c - 1) / (simBlockWidth M : ℤ) := Int.ediv_nonneg (by omega) (by omega)
              dsimp only [j]; omega
            rw [hjEq]; exact hout1 _ hlt
          simp only [eq_true h1, hlt, hoff, ↓reduceIte, ↓reduceDIte]
          have hnoReg : ¬ (j = 1 ∧ 6 + Fintype.card M.Γ ≤ o ∧
              o < 6 + Fintype.card M.Γ + Fintype.card M.R) := by
            rintro ⟨hj1, hlo, hhi⟩
            apply hR; rw [← hcEq, hj1]; simp; omega
          rw [blockCellVal_of_tape_inr M cfg j htape hnoReg]
          split_ifs <;> first | rfl | omega
        · have hjEq : j = (ys.length : ℤ) + 1 := by omega
          have hnot : ¬ (1 ≤ c ∧ c ≤ (simBlockWidth M : ℤ) * (ys.length : ℤ)) := by
            rintro ⟨_, hle⟩
            rw [← hcEq, hjEq] at hle
            have ho1Z : (1 : ℤ) ≤ (o : ℤ) := by omega
            have hBpos : (0 : ℤ) < (simBlockWidth M : ℤ) := by omega
            nlinarith only [hle, ho1Z, hBpos]
          simp only [eq_false hnot, ↓reduceIte]
          have hnoReg : ¬ (j = 1 ∧ 6 + Fintype.card M.Γ ≤ o ∧
              o < 6 + Fintype.card M.Γ + Fintype.card M.R) := by
            rintro ⟨hj1, hlo, hhi⟩
            apply hR; rw [← hcEq, hj1]; simp; omega
          have htape : cfg.tape j = .inl M.blank := by rw [hjEq]; exact hout2
          exact (blockCellVal_of_tape_blank M cfg j htape hnoReg).symm

end ClearRegs

section FullSimulation

open BSSFlow

variable {K : Type u} [Semiring K] {bo : BranchOrder K}

/-- Combined flowchart simulating `M : KTuringMachine K bo` from `inputMap xs` to `outputMap`. -/
noncomputable def simKTMFlow (M : KTuringMachine K bo) :=
  (initFlow bo).seq
    ((expandGapFlow bo (simBlockWidth M) (simBlockWidth_ge M)).seq
      ((ktmPhase2Flow M).seq
        ((clearRegsFlow M).seq
          ((compactBodyFlow bo (simBlockWidth M) (simBlockWidth_ge M)).seq
            (initInvFlow bo)))))

@[instance_reducible]
private def fintypeIteEqZeroAt1Sim {S₁ S₂ : Type} [Fintype S₁] [Fintype S₂] :
    Fintype (IteEqZeroAt1State S₁ S₂) :=
  @instFintypeSum _ _ _ (@instFintypeSum _ _
    (@instFintypeSum _ _ (@instFintypeSum _ _ _ _)
      (@instFintypeSum _ _ _ (@instFintypeSum _ _ _
        (@instFintypeSum _ _ (@instFintypeSum _ _ _ _)
          (@instFintypeSum _ _ (@instFintypeSum _ _ (@instFintypeSum _ _ _ _) _) _)))))
    _)

@[instance_reducible]
private def fintypeInitFlowSim : Fintype InitFlowState :=
  let instC : Fintype InitCarryStepState := inferInstance
  let instW : Fintype InitWalkRightState := inferInstance
  let instOuter : Fintype InitOuterBodyState :=
    @instFintypeSum _ _ _ (@instFintypeSum _ _ _ (@fintypeIteEqZeroAt1Sim
      ((Unit ⊕ Unit) ⊕ (Unit ⊕ (Unit ⊕ Fin 2)))
      ((Unit ⊕ Unit) ⊕ (Unit ⊕ ((WhileZeroCtrl ⊕ InitCarryStepState) ⊕
        ((Unit ⊕ Unit) ⊕ (Unit ⊕ (Unit ⊕ (Fin 3 ⊕ InitWalkRightState)))))))
      inferInstance
      (@instFintypeSum _ _ _ (@instFintypeSum _ _ _
        (@instFintypeSum _ _ (@instFintypeSum _ _ _ instC)
          (@instFintypeSum _ _ _ (@instFintypeSum _ _ _ (@instFintypeSum _ _ _
            (@instFintypeSum _ _ _ instW)))))))))
  let instRew : Fintype InitRewindState :=
    @instFintypeSum _ _ _ (@fintypeIteEqZeroAt1Sim Unit
      (Fin 2 ⊕ (((Unit ⊕ Unit) ⊕ Unit) ⊕
        ((WhileZeroCtrl ⊕ (((Unit ⊕ Unit) ⊕ Unit) ⊕ (Fin 2 ⊕ ((Unit ⊕ Unit) ⊕ Unit)))) ⊕
          (((Unit ⊕ Unit) ⊕ Unit) ⊕ Unit)))) _ _)
  @instFintypeSum _ _ _ (@instFintypeSum _ _ (@instFintypeSum _ _ _ instOuter) instRew)

@[instance_reducible]
private def fintypeInitInvFlowSim : Fintype InitInvFlowState :=
  let instFind : Fintype InvFindEndState :=
    @instFintypeSum _ _ _ (@fintypeIteEqZeroAt1Sim
      ((Unit ⊕ Unit) ⊕ Unit)
      (((Unit ⊕ Unit) ⊕ Unit) ⊕
        (Fin 2 ⊕ (((Unit ⊕ Unit) ⊕ Unit) ⊕
          ((WhileZeroCtrl ⊕ (((Unit ⊕ Unit) ⊕ Unit) ⊕ (Fin 2 ⊕ ((Unit ⊕ Unit) ⊕ Unit)))) ⊕
            (((Unit ⊕ Unit) ⊕ Unit) ⊕ Unit))))) _ _)
  let instC : Fintype InvCarryStepState := inferInstance
  let instW : Fintype InvWalkLeftState := inferInstance
  let instOuter : Fintype InvOuterBodyState :=
    @instFintypeSum _ _ _ (@instFintypeSum _ _ _ (@instFintypeSum _ _ _
      (@instFintypeSum _ _ (@instFintypeSum _ _ _ instC)
        (@instFintypeSum _ _ _ (@instFintypeSum _ _ _
          (@instFintypeSum _ _ _ (@instFintypeSum _ _ instW _)))))))
  let instWR : Fintype InitWalkRightState := inferInstance
  let instFin : Fintype InvFinishCleanState :=
    @instFintypeSum _ _ _ (@fintypeIteEqZeroAt1Sim Unit (Unit ⊕ (InitWalkRightState ⊕ Fin 2)) _
      (@instFintypeSum _ _ _ (@instFintypeSum _ _ instWR _)))
  @instFintypeSum _ _ instFind (@instFintypeSum _ _ _
    (@instFintypeSum _ _ (@instFintypeSum _ _ _ instOuter) instFin))

private theorem outputMap_eq_of_agree_inputMap [Nontrivial K] {y : Tape K} {ys : List K}
    (hag : ∀ c : ℤ, -((ys.length : ℤ) + 1) ≤ c → c ≤ (ys.length : ℤ) → inputMap ys c = y c) :
    outputMap y = ys ∧ outputLength y = ys.length := by
  have hlen : outputLength y = ys.length := by
    rw [outputLength_eq_iff]
    refine ⟨fun j hj => ?_, ?_⟩
    · rw [← hag (-((j : ℤ) + 1)) (by omega) (by omega)]
      exact inputMap_apply_neg ys (by omega) (by omega)
    · rw [← hag (-((ys.length : ℤ) + 1)) (by omega) (by omega),
        inputMap_apply_lt ys (by omega)]
      exact zero_ne_one
  refine ⟨?_, hlen⟩
  apply List.ext_getElem (by simp [outputMap_length, hlen])
  intro i hi1 hi2
  rw [outputMap_getElem]
  rw [← hag ((i : ℤ) + 1) (by omega) (by omega)]
  exact inputMap_apply_pos ys hi2

/-- Core `K`-TM-to-`BSS_K` simulation theorem: every `M : KTuringMachine K bo` is simulated by a
single `BSSMachine K bo` with overhead constant `c` depending only on `M`, preserving outputs
faithfully in time `≤ c * (t + |xs|² + |ys|² + 1)` and space `≤ c * M.spaceUsed xs t + c`. -/
theorem exists_bss_simulating_ktm [Nontrivial K] (M : KTuringMachine K bo) :
    ∃ (M' : BSSMachine K bo) (c : ℕ),
      ∀ (xs ys : List K) (t : ℕ),
        M.HaltsWith xs ys t →
        ∃ t' ≤ c * (t + xs.length * xs.length + ys.length * ys.length + 1),
          M'.HaltsWith xs ys t' ∧
          M'.spaceUsed xs t' ≤ c * M.spaceUsed xs t + c := by
  let _ : Fintype InitFlowState := fintypeInitFlowSim
  let _ : Fintype InitInvFlowState := fintypeInitInvFlowSim
  set B := simBlockWidth M
  have hBge : 20 ≤ B := simBlockWidth_ge M
  have hBZ : (20 : ℤ) ≤ (B : ℤ) := by omega
  set c : ℕ := max (phase2StepBound M) (10 * B + Fintype.card M.R + 400)
  refine ⟨(simKTMFlow M).toMachine, c, fun xs ys t hhalt => ?_⟩
  obtain ⟨hhaltState, hhaltOut⟩ := M.haltsWith_iff.mp hhalt
  set n := xs.length
  set m := ys.length
  have hn0Z : (0 : ℤ) ≤ (n : ℤ) := Nat.cast_nonneg n
  have hm0Z : (0 : ℤ) ≤ (m : ℤ) := Nat.cast_nonneg m
  set finalCfg := M.run t (M.initConfig xs)
  set fPos := M.tracePos t (M.initConfig xs) 0
  have houtLen : M.outputLength finalCfg.tape = m := M.outputLength_of_hasKOutput hhaltOut
  obtain ⟨loK, hiK, hloK1, hhiK1, hInSub, hTrSub, hOutSub, hSpaceEq⟩ :=
    M.exists_Icc_usedCells xs t
  set S := M.spaceUsed xs t
  have hS_pos : 1 ≤ S := by omega
  have hn_le_S : n ≤ S := by
    by_cases hn0 : n = 0
    · omega
    · have hmem : (n : ℤ) ∈ Finset.Icc loK hiK :=
        hInSub (Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩)
      simp only [Finset.mem_Icc] at hmem; omega
  have hfPos_mem : fPos + 1 ∈ Finset.Icc loK hiK :=
    hTrSub (M.end_mem_traceCells t (M.initConfig xs) 0)
  simp only [Finset.mem_Icc] at hfPos_mem
  have hm_le_hi : fPos + (m : ℤ) ≤ hiK := by
    by_cases hm0 : m = 0
    · omega
    · have hmem : fPos + (m : ℤ) ∈ Finset.Icc loK hiK := by
        apply hOutSub
        rw [houtLen]
        exact Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩
      simp only [Finset.mem_Icc] at hmem; omega
  have hm_le_S : m ≤ S := by omega
  -- Positions across the 5 phases
  set p2 : ℤ := -(n : ℤ) - 2
  set p3 : ℤ := p2 + (2 * (n : ℤ) - (B : ℤ) * (n : ℤ))
  set p4 : ℤ := p3 + (B : ℤ) * fPos
  -- Grand coordinate band `[LO, HI]`
  set LO : ℤ := min (-(B : ℤ) * ((n : ℤ) + 1) - (n : ℤ) - 6) (p3 + (B : ℤ) * (loK - 1))
  set HI : ℤ := max (2 * (n : ℤ) + 6) (p3 + (B : ℤ) * (hiK + 1))
  -- Phase 1a: `initFlow`
  obtain ⟨t1a, ht1a, h1a⟩ := runsTo_initFlow bo xs
  have h1a' : (initFlow bo).RunsTo (inputMap xs) (gapNormalForm xs) 0 p2 LO HI t1a :=
    h1a.mono_band
      (le_trans (min_le_left _ _) (by nlinarith only [hBZ, hn0Z]))
      (le_max_left _ _)
  -- Phase 1b: `expandGapFlow`
  obtain ⟨t1b, ht1b, h1b⟩ := runsTo_expandGapFlow bo B hBge xs
  have h1b' : (expandGapFlow bo B hBge).RunsTo (gapNormalForm xs) (initSimTape B xs) p2 p3
      LO HI t1b := by
    have hs := runsTo_shift_pos h1b p2
    have hlo1b : LO ≤ -(B : ℤ) * ((xs.length : ℤ) + 1) + p2 :=
      le_trans (min_le_left _ _) (by simp only [p2, n]; omega)
    have hhi1b : 2 * (xs.length : ℤ) + 6 + p2 ≤ HI :=
      le_trans (by simp only [p2, n]; omega) (le_max_left _ _)
    have hp3' : 2 * (xs.length : ℤ) - (B : ℤ) * (xs.length : ℤ) + p2 = p3 := by
      simp only [p3, n]; omega
    simpa only [zero_add, hp3'] using hs.mono_band hlo1b hhi1b
  -- Phase 2: `ktmPhase2Flow`
  obtain ⟨t2, x2, ht2, h2, hx2⟩ :=
    runsTo_ktmPhase2Flow M xs (simTape_initSimTape M xs) hTrSub hhaltState
  have h2' : (ktmPhase2Flow M).RunsTo (initSimTape B xs) x2 p3 p4 LO HI t2 := by
    have hs := runsTo_shift_pos h2 p3
    have hp4' : (simBlockWidth M : ℤ) * M.tracePos t (M.initConfig xs) 0 + p3 = p4 := by
      simp only [p4, B, fPos]; omega
    have hlo2 : LO ≤ (B : ℤ) * (loK - 1) + p3 :=
      le_trans (min_le_right _ _) (by omega)
    have hhi2 : (B : ℤ) * hiK + p3 ≤ HI :=
      le_trans (by nlinarith only [hBZ]) (le_max_right _ _)
    simpa only [zero_add, hp4'] using hs.mono_band hlo2 hhi2
  -- Phase 3a-pre: `clearRegsFlow`
  obtain ⟨x3, h3pre, hx3ag⟩ := runsTo_clearRegsFlow M hx2 hhaltOut (pos := p4) (lo := LO) (hi := HI)
    (le_trans (min_le_right _ _) (by simp only [p4]; nlinarith only [hBZ, hfPos_mem.1]))
    (le_trans (by simp only [p4]; nlinarith only [hBZ, hfPos_mem.2]) (le_max_right _ _))
  -- Phase 3a + 3b on canonical `initSimTape B ys` inside `[0, B * (m + 1)]`
  obtain ⟨t3a, ht3a, h3a⟩ := runsTo_compactBodyFlow bo B hBge ys
  obtain ⟨t3b, ht3b, h3b⟩ := runsTo_initInvFlow bo ys
  set p3Mid : ℤ := compactEndPos B m
  set p3Fin : ℤ := p3Mid + (if m = 0 then 0 else (m : ℤ) + 2)
  have h3b_shift : (initInvFlow bo).RunsTo (gapNormalForm ys) (inputMap ys) p3Mid p3Fin
      0 ((B : ℤ) * ((m : ℤ) + 1)) t3b := by
    have hs := runsTo_shift_pos h3b p3Mid
    have hlo3b : (0 : ℤ) ≤ -6 + p3Mid := by
      simp only [p3Mid, compactEndPos_eq]; split_ifs with hm0
      · omega
      · have hm1Z : (1 : ℤ) ≤ (m : ℤ) := by omega
        nlinarith only [hBZ, hm1Z]
    have hhi3b : 2 * (m : ℤ) + 6 + p3Mid ≤ (B : ℤ) * ((m : ℤ) + 1) := by
      simp only [p3Mid, compactEndPos_eq]; split_ifs with hm0
      · rw [hm0]; simp; omega
      · have hm1Z : (1 : ℤ) ≤ (m : ℤ) := by omega
        nlinarith only [hBZ, hm1Z]
    have hpFin' : (if ys.length = 0 then 0 else (ys.length : ℤ) + 2) + p3Mid = p3Fin := by
      simp only [p3Fin, m]; omega
    simpa only [zero_add, hpFin'] using hs.mono_band hlo3b hhi3b
  have h3canon : ((compactBodyFlow bo B hBge).seq (initInvFlow bo)).RunsTo
      (initSimTape B ys) (inputMap ys) 0 p3Fin 0 ((B : ℤ) * ((m : ℤ) + 1)) (t3a + t3b) :=
    h3a.seq h3b_shift
  -- Lift Phase 3a + 3b from `initSimTape B ys` to `x3` via `runsTo_congr_band`
  obtain ⟨yFin, h3lifted, hyFinAg⟩ := runsTo_congr_band h3canon x3 (fun c hc1 hc2 => by
    simp only [zero_add] at hc1 hc2
    exact hx3ag c hc1 hc2)
  have h3final : ((compactBodyFlow bo B hBge).seq (initInvFlow bo)).RunsTo
      x3 yFin p4 (p3Fin + p4) LO HI (t3a + t3b) := by
    have hs := runsTo_shift_pos h3lifted p4
    have hlo3 : LO ≤ 0 + p4 :=
      le_trans (min_le_right _ _) (by simp only [p4]; nlinarith only [hBZ, hfPos_mem.1])
    have hhi3 : (B : ℤ) * ((m : ℤ) + 1) + p4 ≤ HI :=
      le_trans (by simp only [p4]; nlinarith only [hBZ, hm_le_hi]) (le_max_right _ _)
    simpa only [zero_add] using hs.mono_band hlo3 hhi3
  -- Assemble all phases
  have hFull : (simKTMFlow M).RunsTo (inputMap xs) yFin 0 (p3Fin + p4) LO HI
      (t1a + (t1b + (t2 + (Fintype.card M.R + (t3a + t3b))))) :=
    h1a'.seq (h1b'.seq (h2'.seq (h3pre.seq h3final)))
  obtain ⟨hHaltM, hSpaceM⟩ := (simKTMFlow M).toMachine_halts_and_space xs yFin (p3Fin + p4) LO HI
    (t1a + (t1b + (t2 + (Fintype.card M.R + (t3a + t3b))))) hFull.toExecs
  -- Check output agreement `outputMap yFin = ys`
  have hOutEq : outputMap yFin = ys ∧ outputLength yFin = m := by
    refine outputMap_eq_of_agree_inputMap fun c hc1 hc2 => hyFinAg c ?_ ?_
    · simp only [p3Fin, p3Mid, compactEndPos_eq]; split_ifs with hm0
      · omega
      · have hm1Z : (1 : ℤ) ≤ (m : ℤ) := by omega
        nlinarith only [hBZ, hm1Z, hc1]
    · simp only [p3Fin, p3Mid, compactEndPos_eq]; split_ifs with hm0
      · have hm0Z : (m : ℤ) = 0 := by omega
        nlinarith only [hBZ, hm0Z, hc2]
      · have hm1Z : (1 : ℤ) ≤ (m : ℤ) := by omega
        nlinarith only [hBZ, hm1Z, hc2]
  rw [hOutEq.1] at hHaltM
  rw [hOutEq.2] at hSpaceM
  refine ⟨t1a + (t1b + (t2 + (Fintype.card M.R + (t3a + t3b)))) + 1, ?_, hHaltM, ?_⟩
  · -- Time bound: `≤ c * (t + n² + m² + 1)`
    have hc1 : phase2StepBound M ≤ c := le_max_left _ _
    have hc2 : 10 * B + Fintype.card M.R + 400 ≤ c := le_max_right _ _
    have hsq (a : ℕ) : (a + 1) * (a + 1) ≤ 2 * (a * a) + 2 := by
      cases a with
      | zero => decide
      | succ k =>
        have : (k + 1 + 1) * (k + 1 + 1) + k * k = 2 * ((k + 1) * (k + 1)) + 2 := by ring
        omega
    have ht1a' : t1a ≤ 150 * (n * n + 1) := by nlinarith only [ht1a]
    have ht1b' : t1b ≤ (2 * B + 30) * (2 * (n * n) + 2) := by
      have ht1b_a : t1b ≤ (2 * B + 30) * ((n + 1) * (n + 1)) := by
        simpa [n, mul_assoc] using ht1b
      exact ht1b_a.trans (Nat.mul_le_mul_left _ (hsq n))
    have ht2' : t2 ≤ c * t := ht2.trans ((Nat.mul_le_mul_left t hc1).trans (by rw [mul_comm]))
    have ht3a' : t3a ≤ (B + 30) * (2 * (m * m) + 2) := by
      have ht3a_a : t3a ≤ (B + 30) * ((m + 1) * (m + 1)) := by
        simpa [m, mul_assoc] using ht3a
      exact ht3a_a.trans (Nat.mul_le_mul_left _ (hsq m))
    have ht3b' : t3b ≤ 120 * (m * m + 1) := by nlinarith only [ht3b]
    have hN : (4 * B + 210) * (n * n) ≤ c * (n * n) := Nat.mul_le_mul_right (n * n) (by omega)
    have hM : (2 * B + 180) * (m * m) ≤ c * (m * m) := Nat.mul_le_mul_right (m * m) (by omega)
    have hExpand : c * (t + n * n + m * m + 1) = c * t + c * (n * n) + c * (m * m) + c := by ring
    rw [hExpand]
    nlinarith only [ht1a', ht1b', ht2', ht3a', ht3b', hN, hM, hc2]
  · -- Space bound: `≤ c * S + c`
    have hc2 : 10 * B + Fintype.card M.R + 400 ≤ c := le_max_right _ _
    have hwidth : HI - LO + 1 ≤ (2 * (B : ℤ) + 5) * (S : ℤ) + 2 * (B : ℤ) + 20 := by
      have hhiK_le : hiK ≤ (S : ℤ) := by omega
      have hloK_ge : 1 - loK ≤ (S : ℤ) := by omega
      have hnS_Z : (n : ℤ) ≤ (S : ℤ) := by omega
      have hSZ : (1 : ℤ) ≤ (S : ℤ) := by omega
      have hp3_eq : p3 = (1 - (B : ℤ)) * (n : ℤ) - 2 := by dsimp only [p3, p2]; ring
      dsimp only [HI, LO]
      rw [hp3_eq]
      rcases max_choice (2 * (n : ℤ) + 6) ((1 - (B : ℤ)) * (n : ℤ) - 2 + (B : ℤ) * (hiK + 1)) with
        hmax | hmax <;>
      rcases min_choice (-(B : ℤ) * ((n : ℤ) + 1) - (n : ℤ) - 6)
        ((1 - (B : ℤ)) * (n : ℤ) - 2 + (B : ℤ) * (loK - 1)) with hmin | hmin <;>
      (rw [hmax, hmin]; nlinarith only [hBZ, hn0Z, hnS_Z, hSZ, hhiK_le, hloK_ge, hSpaceEq, hloK1,
        hhiK1])
    have htoNat : (HI - LO + 1).toNat ≤ (2 * B + 5) * S + (2 * B + 20) := by
      have hcast : (((2 * B + 5) * S + (2 * B + 20) : ℕ) : ℤ) =
          (2 * (B : ℤ) + 5) * (S : ℤ) + 2 * (B : ℤ) + 20 := by push_cast; ring
      omega
    have hS9 : (2 * B + 5) * S + 4 * S = (2 * B + 9) * S := by ring
    have hmulS : (2 * B + 9) * S ≤ c * S := Nat.mul_le_mul_right S (by omega)
    omega

/-- **Lemma `lemma:turing` (`main.tex:642-657`)**: if a `K`-Turing machine `M` computes
`f : K^* → K^*` in time `t : ℕ → ℕ` and space `s : ℕ → ℕ`, then there exist a `BSS_K` machine `M'`
and a constant `c : ℕ` computing `f` in time `c * (t n + n² + |f xs|² + 1)` and space
`c * s n + c`. -/
theorem lemma_turing [Nontrivial K] (M : KTuringMachine K bo) (f : List K → List K)
    (t s : ℕ → ℕ) (hcomp : M.ComputesInTimeAndSpace f t s) :
    ∃ (M' : BSSMachine K bo) (c : ℕ),
      ∀ xs : List K,
        ∃ t' ≤ c * (t xs.length + xs.length * xs.length + (f xs).length * (f xs).length + 1),
          M'.HaltsWith xs (f xs) t' ∧
          M'.spaceUsed xs t' ≤ c * s xs.length + c := by
  obtain ⟨M', c, hsim⟩ := exists_bss_simulating_ktm M
  refine ⟨M', c, fun xs => ?_⟩
  obtain ⟨hhalt, hspace⟩ := (M.computesInTimeAndSpace_iff.mp hcomp) xs
  obtain ⟨t', ht', hHalt', hSpace'⟩ := hsim xs (f xs) (t xs.length) hhalt
  refine ⟨t', ht', hHalt', ?_⟩
  calc
    M'.spaceUsed xs t' ≤ c * M.spaceUsed xs (t xs.length) + c := hSpace'
    _ ≤ c * s xs.length + c := by gcongr

/-- Transfer of polynomial-time decision problems from `K`-Turing machines to `P_K`. -/
theorem ktm_inPK [Nontrivial K] (M : KTuringMachine K bo) (L : Set (List K)) (t s : ℕ → ℕ)
    (ht : Cslib.PolynomiallyBounded t)
    (hcomp : M.ComputesInTimeAndSpace (BSSMachine.charFun L) t s) :
    BSSMachine.InPK bo L := by
  obtain ⟨M', c, hsim⟩ := lemma_turing M (BSSMachine.charFun L) t s hcomp
  rw [BSSMachine.inPK_iff]
  refine ⟨M', fun n => c * (t n + n * n + 2), ?_,
    (BSSMachine.computesInTime_iff M').mpr fun xs => ?_⟩
  · have h1 : Cslib.PolynomiallyBounded (fun n => n * n) := by fun_prop
    have h2 : Cslib.PolynomiallyBounded (fun n => t n + n * n) := ht.add h1
    have h3 : Cslib.PolynomiallyBounded (fun n => t n + n * n + 2) := h2.add (by fun_prop)
    exact (by fun_prop : Cslib.PolynomiallyBounded (fun _ => c)).mul h3
  · obtain ⟨t', ht', hHalt', _⟩ := hsim xs
    rw [BSSMachine.charFun_length] at ht'
    exact hHalt'.mono (by omega)

/-- Transfer of polynomial-space function computation from `K`-Turing machines to `BSS_K`. -/
theorem ktm_polySpaceComputable [Nontrivial K] (M : KTuringMachine K bo) (f : List K → List K)
    (t s : ℕ → ℕ) (hs : Cslib.PolynomiallyBounded s) (hcomp : M.ComputesInTimeAndSpace f t s) :
    BSSMachine.BSSPolySpaceComputable bo f := by
  obtain ⟨M', c, hsim⟩ := lemma_turing M f t s hcomp
  rw [BSSMachine.bssPolySpaceComputable_iff]
  refine ⟨M', fun n => c * s n + c, ?_,
    (BSSMachine.computesInSpace_iff M').mpr fun xs => ?_⟩
  · exact ((by fun_prop : Cslib.PolynomiallyBounded (fun _ => c)).mul hs).add (by fun_prop)
  · obtain ⟨t', _, hHalt', hSpace'⟩ := hsim xs
    exact ⟨t', hHalt', hSpace'⟩

/-- Transfer of polynomial-space decision problems from `K`-Turing machines to `PSPACE_K`. -/
theorem ktm_inPSPACEK [Nontrivial K] (M : KTuringMachine K bo) (L : Set (List K)) (t s : ℕ → ℕ)
    (hs : Cslib.PolynomiallyBounded s)
    (hcomp : M.ComputesInTimeAndSpace (BSSMachine.charFun L) t s) :
    BSSMachine.InPSPACEK bo L :=
  (BSSMachine.inPSPACEK_iff bo L).mpr
    (ktm_polySpaceComputable M (BSSMachine.charFun L) t s hs hcomp)

end FullSimulation

end Papers.arxiv_2502_12939
