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

public import Papers.arxiv_2502_12939.BSSFlow
public import Papers.arxiv_2502_12939.KTuringMachine
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Block Encoding and Transition Operations for `K`-TM Simulation (Lemma `lemma:turing`)

This module implements Phase 2 of the Appendix B simulation (`main.tex:1580-1742`): given any
`K`-Turing machine `M : KTuringMachine K bo` over a nontrivial semiring `K`, it encodes each
`K`-TM tape cell and register state into fixed-width `B`-cell blocks (`B = 2 * (10 + |Γ| + |R|)`)
and constructs a finite-state `BSSFlow` (`ktmPhase2Flow M`) that simulates `M.step` step-for-step
with constant time overhead per step and linear coordinate band. It also proves the general
`BSSFlow.Eval.congr_band` locality principle used in Phase 3 output extraction.
-/

public section

namespace Papers.arxiv_2502_12939

universe u

section LocalityAndLists

open BSSFlow

/-- Fold a straight-line list of `BSSCompOp` instructions onto a tape. -/
@[expose] noncomputable def foldCompOps {K : Type u} [Semiring K] : List (BSSCompOp K) → Tape K →
  Tape K
  | [], x => x
  | op :: ops, x => foldCompOps ops (op.apply x)

@[simp] theorem foldCompOps_nil {K : Type u} [Semiring K] (x : Tape K) :
    foldCompOps [] x = x := rfl

@[simp] theorem foldCompOps_cons {K : Type u} [Semiring K] (op : BSSCompOp K)
    (ops : List (BSSCompOp K)) (x : Tape K) :
    foldCompOps (op :: ops) x = foldCompOps ops (op.apply x) := rfl

theorem foldCompOps_append {K : Type u} [Semiring K] (l₁ l₂ : List (BSSCompOp K)) (x : Tape K) :
    foldCompOps (l₁ ++ l₂) x = foldCompOps l₂ (foldCompOps l₁ x) := by
  induction l₁ generalizing x with
  | nil => rfl
  | cons op l₁ ih => exact ih (op.apply x)

end LocalityAndLists

section Phase2Internals

open BSSFlow

variable {K : Type u} [Semiring K] {bo : BranchOrder K}

/-- Constant block width `B = 2 * (10 + |Γ| + |R|)` (even and `≥ 20`) used by the `BSS_K`
simulation of `M`. -/
@[expose] def simBlockWidth (M : KTuringMachine K bo) : ℕ :=
  2 * (10 + Fintype.card M.Γ + Fintype.card M.R)

theorem simBlockWidth_ge (M : KTuringMachine K bo) : 20 ≤ simBlockWidth M := by
  rw [show simBlockWidth M = 2 * (10 + Fintype.card M.Γ + Fintype.card M.R) from rfl]
  omega

theorem simBlockWidth_even (M : KTuringMachine K bo) : simBlockWidth M % 2 = 0 := by
  rw [show simBlockWidth M = 2 * (10 + Fintype.card M.Γ + Fintype.card M.R) from rfl]
  omega

/-- Relative offset `6 + k` of the one-hot indicator for symbol `k : Fin |Γ|`. -/
@[expose] def symOff (k : ℕ) : ℤ := (6 + k : ℕ)

theorem symOff_eq (k : ℕ) : symOff k = (6 + k : ℕ) := rfl

/-- Relative offset `6 + |Γ| + r` of register `r : Fin |R|`. -/
@[expose] def regOff (M : KTuringMachine K bo) (r : ℕ) : ℤ := (6 + Fintype.card M.Γ + r : ℕ)

theorem regOff_eq (M : KTuringMachine K bo) (r : ℕ) :
    regOff M r = (6 + Fintype.card M.Γ + r : ℕ) := rfl

/-- Canonical symbol-block encoding value at `K`-TM cell `j` and offset `o ∈ {1, ..., B}`
for configuration `cfg`. -/
@[expose] noncomputable def blockCellVal (M : KTuringMachine K bo) (cfg : M.Config) (j : ℤ) (o : ℕ)
    : K := by
  classical
  exact
    if o = 3 then
      match cfg.tape j with | .inl g => if g = M.blank then 0 else 1 | .inr _ => 1
    else if o = 4 then
      match cfg.tape j with | .inl _ => 0 | .inr _ => 1
    else if o = 5 then
      match cfg.tape j with | .inl _ => 0 | .inr a => a
    else if hΓ : 6 ≤ o ∧ o < 6 + Fintype.card M.Γ then
      match cfg.tape j with
      | .inl g => if g ≠ M.blank ∧ (Fintype.equivFin M.Γ g).val = o - 6 then 1 else 0
      | .inr _ => 0
    else if hR : 6 + Fintype.card M.Γ ≤ o ∧ o < 6 + Fintype.card M.Γ + Fintype.card M.R then
      if j = 1 then cfg.regs ((Fintype.equivFin M.R).symm ⟨o - (6 + Fintype.card M.Γ), by omega⟩)
      else 0
    else 0

theorem blockCellVal_three (M : KTuringMachine K bo) (cfg : M.Config) (j : ℤ) :
    blockCellVal M cfg j 3 =
      match cfg.tape j with
      | .inl g => @ite _ (g = M.blank) (Classical.propDecidable _) 0 1
      | .inr _ => 1 := by
  classical
  unfold blockCellVal
  rcases cfg.tape j with g | a
  · by_cases hg : g = M.blank <;> simp [hg]
  · simp

theorem blockCellVal_of_ge (M : KTuringMachine K bo) (cfg : M.Config) (j : ℤ) {o : ℕ}
    (ho : 6 + Fintype.card M.Γ + Fintype.card M.R ≤ o) :
    blockCellVal M cfg j o = 0 := by
  classical
  let _ := M
  unfold blockCellVal
  split_ifs <;> first | rfl | omega

theorem blockCellVal_of_tape_inr (M : KTuringMachine K bo) (cfg : M.Config) (j : ℤ) {a : K}
    (h : cfg.tape j = .inr a) {o : ℕ}
    (hnoReg : ¬ (j = 1 ∧ 6 + Fintype.card M.Γ ≤ o ∧
      o < 6 + Fintype.card M.Γ + Fintype.card M.R)) :
    blockCellVal M cfg j o = if o = 3 ∨ o = 4 then 1 else if o = 5 then a else 0 := by
  classical
  let _ := M
  unfold blockCellVal; rw [h]
  split_ifs <;> first | rfl | omega

theorem blockCellVal_of_tape_blank (M : KTuringMachine K bo) (cfg : M.Config) (j : ℤ)
    (h : cfg.tape j = .inl M.blank) {o : ℕ}
    (hnoReg : ¬ (j = 1 ∧ 6 + Fintype.card M.Γ ≤ o ∧
      o < 6 + Fintype.card M.Γ + Fintype.card M.R)) :
    blockCellVal M cfg j o = 0 := by
  classical
  let _ := M
  unfold blockCellVal; rw [h]
  simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte]
  split_ifs <;> first | rfl | omega

theorem blockCellVal_of_regs_zero_inr (M : KTuringMachine K bo) (cfg : M.Config) (j : ℤ) {a : K}
    (h : cfg.tape j = .inr a) (hregs : ∀ r, cfg.regs r = 0) (o : ℕ) :
    blockCellVal M cfg j o = if o = 3 ∨ o = 4 then 1 else if o = 5 then a else 0 := by
  classical
  let _ := M
  unfold blockCellVal; rw [h]
  split_ifs <;> first | rfl | omega | simp [hregs]

theorem blockCellVal_of_regs_zero_blank (M : KTuringMachine K bo) (cfg : M.Config) (j : ℤ)
    (h : cfg.tape j = .inl M.blank) (hregs : ∀ r, cfg.regs r = 0) (o : ℕ) :
    blockCellVal M cfg j o = 0 := by
  classical
  let _ := M
  unfold blockCellVal; rw [h]
  simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte]
  split_ifs <;> simp [hregs]

theorem blockCellVal_four (M : KTuringMachine K bo) (cfg : M.Config) (j : ℤ) :
    blockCellVal M cfg j 4 = match cfg.tape j with | .inl _ => 0 | .inr _ => 1 := by
  classical
  let _ := M
  simp [blockCellVal]

theorem blockCellVal_five (M : KTuringMachine K bo) (cfg : M.Config) (j : ℤ) :
    blockCellVal M cfg j 5 = match cfg.tape j with | .inl _ => 0 | .inr a => a := by
  classical
  let _ := M
  simp [blockCellVal]

theorem blockCellVal_sym (M : KTuringMachine K bo) (cfg : M.Config) (j : ℤ) {o : ℕ}
    (h1 : 6 ≤ o) (h2 : o < 6 + Fintype.card M.Γ) :
    blockCellVal M cfg j o =
      match cfg.tape j with
      | .inl g =>
        @ite _ (g ≠ M.blank ∧ (Fintype.equivFin M.Γ g).val = o - 6)
          (Classical.propDecidable _) 1 0
      | .inr _ => 0 := by
  classical
  have h3 : o ≠ 3 := by omega
  have h4 : o ≠ 4 := by omega
  have h5 : o ≠ 5 := by omega
  unfold blockCellVal
  simp only [h3, h4, h5, h1, h2, and_self, ↓reduceIte, ↓reduceDIte]
  rcases cfg.tape j with g | a
  · by_cases hg : g ≠ M.blank ∧ (Fintype.equivFin M.Γ g).val = o - 6 <;> simp [hg]
  · simp

theorem blockCellVal_reg (M : KTuringMachine K bo) (cfg : M.Config) (j : ℤ) {o : ℕ}
    (h1 : 6 + Fintype.card M.Γ ≤ o) (h2 : o < 6 + Fintype.card M.Γ + Fintype.card M.R) :
    blockCellVal M cfg j o =
      if j = 1 then cfg.regs ((Fintype.equivFin M.R).symm ⟨o - (6 + Fintype.card M.Γ), by omega⟩)
      else 0 := by
  classical
  have h3 : o ≠ 3 := by omega
  have h4 : o ≠ 4 := by omega
  have h5 : o ≠ 5 := by omega
  have hΓ : ¬ (6 ≤ o ∧ o < 6 + Fintype.card M.Γ) := by omega
  simp [blockCellVal, h3, h4, h5, hΓ, h1, h2]

theorem blockCellVal_other (M : KTuringMachine K bo) (cfg : M.Config) (j : ℤ) {o : ℕ}
    (h3 : o ≠ 3) (h4 : o ≠ 4) (h5 : o ≠ 5)
    (hΓ : ¬ (6 ≤ o ∧ o < 6 + Fintype.card M.Γ))
    (hR : ¬ (6 + Fintype.card M.Γ ≤ o ∧ o < 6 + Fintype.card M.Γ + Fintype.card M.R)) :
    blockCellVal M cfg j o = 0 := by
  classical simp [blockCellVal, h3, h4, h5, hΓ, hR]

/-- Predicate stating that `BSS` tape `x` encodes `K`-TM configuration `cfg` in `simBlockWidth M`
blocks (block `j` occupies coordinates `B * (j - 1) + 1 .. B * (j - 1) + B`). -/
@[expose] def SimTape (M : KTuringMachine K bo) (cfg : M.Config) (x : Tape K) : Prop :=
  ∀ (j : ℤ) (o : ℕ), 1 ≤ o → o ≤ simBlockWidth M →
    x ((simBlockWidth M : ℤ) * (j - 1) + (o : ℤ)) = blockCellVal M cfg j o

theorem simTape_cell1 (M : KTuringMachine K bo) {cfg : M.Config} {x : Tape K}
    (hx : SimTape M cfg x) {o : ℕ} (ho1 : 1 ≤ o) (ho2 : o ≤ simBlockWidth M) :
    x (o : ℤ) = blockCellVal M cfg 1 o := by
  simpa using
    (hx 1 o ho1 ho2 : x ((simBlockWidth M : ℤ) * (1 - 1) + (o : ℤ)) = blockCellVal M cfg 1 o)

theorem simTape_scr1 (M : KTuringMachine K bo) {cfg : M.Config} {x : Tape K}
    (hx : SimTape M cfg x) : x 1 = 0 := by
  have hB := simBlockWidth_ge M
  have h := simTape_cell1 M hx (o := 1) (by omega) (by omega)
  change x ((1 : ℕ) : ℤ) = 0; rw [h]; unfold blockCellVal; split_ifs <;> first | omega | rfl

theorem simTape_scr2 (M : KTuringMachine K bo) {cfg : M.Config} {x : Tape K}
    (hx : SimTape M cfg x) : x 2 = 0 := by
  have hB := simBlockWidth_ge M
  have h := simTape_cell1 M hx (o := 2) (by omega) (by omega)
  change x ((2 : ℕ) : ℤ) = 0; rw [h]; unfold blockCellVal; split_ifs <;> first | omega | rfl

theorem simTape_reg1 (M : KTuringMachine K bo) {cfg : M.Config} {x : Tape K}
    (hx : SimTape M cfg x) (r : M.R) :
    x (regOff M (Fintype.equivFin M.R r).val) = cfg.regs r := by
  have hB : simBlockWidth M = 2 * (10 + Fintype.card M.Γ + Fintype.card M.R) := rfl
  have hrlt := (Fintype.equivFin M.R r).isLt
  have h := simTape_cell1 M hx (o := 6 + Fintype.card M.Γ + (Fintype.equivFin M.R r).val)
    (by omega) (by omega)
  unfold regOff
  rw [h]
  classical
  unfold blockCellVal
  have h3 : ¬ 6 + Fintype.card M.Γ + (Fintype.equivFin M.R r).val = 3 := by omega
  have h4 : ¬ 6 + Fintype.card M.Γ + (Fintype.equivFin M.R r).val = 4 := by omega
  have h5 : ¬ 6 + Fintype.card M.Γ + (Fintype.equivFin M.R r).val = 5 := by omega
  have hΓ : ¬ (6 ≤ 6 + Fintype.card M.Γ + (Fintype.equivFin M.R r).val ∧
      6 + Fintype.card M.Γ + (Fintype.equivFin M.R r).val < 6 + Fintype.card M.Γ) := by omega
  have hR : 6 + Fintype.card M.Γ ≤ 6 + Fintype.card M.Γ + (Fintype.equivFin M.R r).val ∧
      6 + Fintype.card M.Γ + (Fintype.equivFin M.R r).val <
        6 + Fintype.card M.Γ + Fintype.card M.R := by omega
  simp only [h3, h4, h5, hΓ, hR, and_self, ↓reduceIte, ↓reduceDIte]
  have hfin : (⟨6 + Fintype.card M.Γ + (Fintype.equivFin M.R r).val - (6 + Fintype.card M.Γ),
      by omega⟩ : Fin (Fintype.card M.R)) = Fintype.equivFin M.R r := by ext; simp
  rw [hfin, Equiv.symm_apply_apply]

private theorem simTape_reg_other (M : KTuringMachine K bo) {cfg : M.Config} {x : Tape K}
    (hx : SimTape M cfg x) {j : ℤ} (hj : j ≠ 1) (r : Fin (Fintype.card M.R)) :
    x ((simBlockWidth M : ℤ) * (j - 1) + regOff M r.val) = 0 := by
  have hB : simBlockWidth M = 2 * (10 + Fintype.card M.Γ + Fintype.card M.R) := rfl
  have hrlt := r.isLt
  have h := hx j (6 + Fintype.card M.Γ + r.val) (by omega) (by omega)
  unfold regOff
  rw [h]
  classical
  unfold blockCellVal
  have h3 : ¬ 6 + Fintype.card M.Γ + r.val = 3 := by omega
  have h4 : ¬ 6 + Fintype.card M.Γ + r.val = 4 := by omega
  have h5 : ¬ 6 + Fintype.card M.Γ + r.val = 5 := by omega
  have hΓ : ¬ (6 ≤ 6 + Fintype.card M.Γ + r.val ∧
      6 + Fintype.card M.Γ + r.val < 6 + Fintype.card M.Γ) := by omega
  have hR : 6 + Fintype.card M.Γ ≤ 6 + Fintype.card M.Γ + r.val ∧
      6 + Fintype.card M.Γ + r.val < 6 + Fintype.card M.Γ + Fintype.card M.R := by omega
  simp only [h3, h4, h5, hΓ, hR, and_self, hj, ↓reduceIte, ↓reduceDIte]

/-- Effective non-halting transition tuple for `(q, sym)` (`none` if `M` halts). -/
@[expose] noncomputable def effTrans (M : KTuringMachine K bo) (q : M.Q) (sym : M.Γ ⊕ Bool) :
    Option (M.Q × KTMWrite M.Γ K M.R × Finset M.R × KTMShift) := by
  classical
  exact match sym with
  | .inl g =>
    match M.delta q (.inl g) with
    | none => none
    | some (q', wr, regSet, sh) =>
      if regSet ≠ ∅ then none
      else match wr with
        | .arith _ _ => none
        | _ => some (q', wr, regSet, sh)
  | .inr b => M.delta q (.inr b)

theorem effTrans_inl (M : KTuringMachine K bo) (q : M.Q) (g : M.Γ) :
    effTrans M q (.inl g) =
      match M.delta q (.inl g) with
      | none => none
      | some (q', wr, regSet, sh) =>
        @ite _ (regSet ≠ ∅) (Classical.propDecidable _) none
          (match wr with | .arith _ _ => none | _ => some (q', wr, regSet, sh)) := by
  classical
  unfold effTrans
  dsimp only
  rcases hδ : M.delta q (.inl g) with _ | ⟨q', wr, rs, sh⟩
  · simp
  · by_cases hrs : rs = ∅ <;> simp [hrs]

@[simp] theorem effTrans_inr (M : KTuringMachine K bo) (q : M.Q) (b : Bool) :
    effTrans M q (.inr b) = M.delta q (.inr b) := rfl

/-- Straight-line ops clearing the `|Γ|` one-hot cells `6 .. 5 + |Γ|` to `0`. -/
private def clearSymOps (M : KTuringMachine K bo) : List (BSSCompOp K) :=
  (List.finRange (Fintype.card M.Γ)).map fun k => .const (symOff k.val) 0

/-- Straight-line ops performing the tape write `wr` (when `sym = .inr _`, old cell value `a` is
already saved in cell `1`, and `regs` still hold the pre-step register values). -/
private noncomputable def writeOps (M : KTuringMachine K bo) (wr : KTMWrite M.Γ K M.R) :
    List (BSSCompOp K) :=
  match wr with
  | .keep => []
  | .sym g' =>
    if g' = M.blank then
      [.const 3 0, .const 4 0, .const 5 0] ++ clearSymOps M
    else
      [.const 3 1, .const 4 0, .const 5 0] ++ clearSymOps M ++
        [.const (symOff (Fintype.equivFin M.Γ g').val) 1]
  | .val c =>
    [.const 3 1, .const 4 1, .const 5 c] ++ clearSymOps M
  | .arith .add rArg =>
    [.add 5 1 (regOff M (Fintype.equivFin M.R rArg).val)]
  | .arith .mul rArg =>
    [.mul 5 1 (regOff M (Fintype.equivFin M.R rArg).val)]

/-- Straight-line ops updating all registers in `regSet` from cell `1`. -/
private noncomputable def regUpdateOps (M : KTuringMachine K bo) (regSet : Finset M.R) :
    List (BSSCompOp K) :=
  (List.finRange (Fintype.card M.R)).flatMap fun r =>
    if (Fintype.equivFin M.R).symm r ∈ regSet then
      [.const (regOff M r.val) 0, .add (regOff M r.val) 1 (regOff M r.val)]
    else []

/-- Straight-line ops carrying registers into the adjacent block before a tape shift `sh`. -/
private def regShiftOps (M : KTuringMachine K bo) (sh : KTMShift) : List (BSSCompOp K) :=
  match sh with
  | .stay => []
  | .left =>
    (List.finRange (Fintype.card M.R)).flatMap fun r =>
      [.add ((simBlockWidth M : ℤ) + regOff M r.val) (regOff M r.val)
          ((simBlockWidth M : ℤ) + regOff M r.val),
       .const (regOff M r.val) 0]
  | .right =>
    (List.finRange (Fintype.card M.R)).flatMap fun r =>
      [.add (-(simBlockWidth M : ℤ) + regOff M r.val) (regOff M r.val)
          (-(simBlockWidth M : ℤ) + regOff M r.val),
       .const (regOff M r.val) 0]

/-- Complete straight-line op list for executing a non-halting transition `(wr, regSet, sh)` on
input symbol class `sym`. -/
noncomputable def transOps (M : KTuringMachine K bo) (sym : M.Γ ⊕ Bool)
    (wr : KTMWrite M.Γ K M.R) (regSet : Finset M.R) (sh : KTMShift) : List (BSSCompOp K) :=
  match sym with
  | .inl _ => writeOps M wr ++ regShiftOps M sh
  | .inr _ => [.add 1 5 1] ++ writeOps M wr ++ regUpdateOps M regSet ++ [.const 1 0] ++
      regShiftOps M sh

/-- Uniform upper bound on `(transOps M sym wr regSet sh).length`. -/
@[expose] def maxTransOpsLen (M : KTuringMachine K bo) : ℕ :=
  6 + Fintype.card M.Γ + 4 * Fintype.card M.R

private theorem length_clearSymOps (M : KTuringMachine K bo) :
    (clearSymOps (K := K) M).length = Fintype.card M.Γ := by
  simp [clearSymOps]

private theorem length_writeOps_le (M : KTuringMachine K bo) (wr : KTMWrite M.Γ K M.R) :
    (writeOps M wr).length ≤ 4 + Fintype.card M.Γ := by
  cases wr with
  | keep => simp [writeOps]
  | sym g' =>
    unfold writeOps; dsimp only
    split_ifs <;> simp [length_clearSymOps] <;> omega
  | val c => simp [writeOps, length_clearSymOps]; omega
  | arith aop rArg => cases aop <;> simp [writeOps] <;> omega

private theorem length_regUpdateOps_le (M : KTuringMachine K bo) (regSet : Finset M.R) :
    (regUpdateOps M regSet).length ≤ 2 * Fintype.card M.R := by
  unfold regUpdateOps
  have h : ∀ L : List (Fin (Fintype.card M.R)),
      (L.flatMap fun r =>
        if (Fintype.equivFin M.R).symm r ∈ regSet then
          [BSSCompOp.const (K := K) (regOff M r.val) 0,
           .add (regOff M r.val) 1 (regOff M r.val)]
        else []).length ≤ 2 * L.length := by
    intro L
    induction L with
    | nil => simp
    | cons r L ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega
  simpa using h (List.finRange (Fintype.card M.R))

private theorem length_regShiftOps_le (M : KTuringMachine K bo) (sh : KTMShift) :
    (regShiftOps (K := K) M sh).length ≤ 2 * Fintype.card M.R := by
  cases sh with
  | stay => simp [regShiftOps]
  | left =>
    unfold regShiftOps
    have h : ∀ L : List (Fin (Fintype.card M.R)),
        (L.flatMap fun r =>
          [BSSCompOp.add (K := K) ((simBlockWidth M : ℤ) + regOff M r.val) (regOff M r.val)
              ((simBlockWidth M : ℤ) + regOff M r.val),
           .const (regOff M r.val) 0]).length = 2 * L.length := by
      intro L; induction L with | nil => simp | cons _ _ ih => simp [ih]; omega
    simp [h]
  | right =>
    unfold regShiftOps
    have h : ∀ L : List (Fin (Fintype.card M.R)),
        (L.flatMap fun r =>
          [BSSCompOp.add (K := K) (-(simBlockWidth M : ℤ) + regOff M r.val) (regOff M r.val)
              (-(simBlockWidth M : ℤ) + regOff M r.val),
           .const (regOff M r.val) 0]).length = 2 * L.length := by
      intro L; induction L with | nil => simp | cons _ _ ih => simp [ih]; omega
    simp [h]

theorem length_transOps_le (M : KTuringMachine K bo) (sym : M.Γ ⊕ Bool)
    (wr : KTMWrite M.Γ K M.R) (regSet : Finset M.R) (sh : KTMShift) :
    (transOps M sym wr regSet sh).length ≤ maxTransOpsLen M := by
  have h1 := length_writeOps_le M wr
  have h2 := length_regUpdateOps_le M regSet
  have h3 := length_regShiftOps_le M sh
  unfold maxTransOpsLen transOps
  cases sym <;> simp <;> omega

/-! ### Semantics and Coordinate Bounds of `transOps` -/

private theorem foldCompOps_clearSymOps (M : KTuringMachine K bo) (x : Tape K) :
    ∀ i : ℤ, foldCompOps (clearSymOps M) x i =
      if 6 ≤ i ∧ i < 6 + (Fintype.card M.Γ : ℤ) then 0 else x i := by
  have hgen : ∀ (L : List (Fin (Fintype.card M.Γ))) (x : Tape K) (i : ℤ),
      foldCompOps (L.map fun k => BSSCompOp.const (K := K) (symOff k.val) 0) x i =
        if ∃ k ∈ L, symOff k.val = i then 0 else x i := by
    intro L
    induction L with
    | nil => intro x i; simp
    | cons k L ih =>
      intro x i
      simp only [List.map_cons, foldCompOps, BSSCompOp.apply_const, ih, tapeSet_apply]
      by_cases hex : ∃ k' ∈ L, symOff k'.val = i
      · have hex' : ∃ k' ∈ k :: L, symOff k'.val = i :=
          let ⟨k', hk', heq⟩ := hex; ⟨k', List.mem_cons_of_mem k hk', heq⟩
        simp only [hex, hex', ↓reduceIte]
      · by_cases hk : i = symOff k.val
        · have hex' : ∃ k' ∈ k :: L, symOff k'.val = i := ⟨k, List.mem_cons_self, hk.symm⟩
          simp only [hex, hex', ↓reduceIte]; simp only [hk, ↓reduceIte]
        · have hnot : ¬ ∃ k' ∈ k :: L, symOff k'.val = i := by
            rintro ⟨k', hk', heq⟩
            rcases List.mem_cons.mp hk' with rfl | hmem
            · exact hk heq.symm
            · exact hex ⟨k', hmem, heq⟩
          simp only [hex, hnot, ↓reduceIte]; simp only [hk, ↓reduceIte]
  intro i
  rw [clearSymOps, hgen]
  have hiff : (∃ k ∈ List.finRange (Fintype.card M.Γ), symOff k.val = i) ↔
      (6 ≤ i ∧ i < 6 + (Fintype.card M.Γ : ℤ)) := by
    constructor
    · rintro ⟨k, _, rfl⟩
      have hk := k.isLt; unfold symOff; omega
    · rintro ⟨h1, h2⟩
      refine ⟨⟨(i - 6).toNat, by omega⟩, List.mem_finRange _, ?_⟩
      unfold symOff; dsimp only
      have : ((i - 6).toNat : ℤ) = i - 6 := Int.toNat_of_nonneg (by omega)
      omega
  by_cases h : 6 ≤ i ∧ i < 6 + (Fintype.card M.Γ : ℤ)
  · simp only [h, and_self, hiff.mpr h, ↓reduceIte]
  · simp only [h, mt hiff.mp h, ↓reduceIte]

private theorem foldCompOps_regUpdateOps (M : KTuringMachine K bo) (regSet : Finset M.R)
    (x : Tape K) (i : ℤ) :
    foldCompOps (regUpdateOps M regSet) x i =
      if hR : 6 + (Fintype.card M.Γ : ℤ) ≤ i ∧
          i < 6 + (Fintype.card M.Γ : ℤ) + (Fintype.card M.R : ℤ) then
        if (Fintype.equivFin M.R).symm ⟨(i - (6 + (Fintype.card M.Γ : ℤ))).toNat, by omega⟩ ∈
            regSet then x 1 else x i
      else x i := by
  have hgen : ∀ (L : List (Fin (Fintype.card M.R))) (x : Tape K) (i : ℤ),
      foldCompOps (L.flatMap fun r =>
        if (Fintype.equivFin M.R).symm r ∈ regSet then
          [BSSCompOp.const (K := K) (regOff M r.val) 0,
           .add (regOff M r.val) 1 (regOff M r.val)]
        else []) x i =
      if ∃ r ∈ L, (Fintype.equivFin M.R).symm r ∈ regSet ∧
        regOff M r.val = i then x 1 else x i := by
    intro L
    induction L with
    | nil => intro x i; simp
    | cons r L ih =>
      intro x i
      simp only [List.flatMap_cons, foldCompOps_append]
      by_cases hmem : (Fintype.equivFin M.R).symm r ∈ regSet
      · simp only [hmem, ↓reduceIte]
        set x1 := foldCompOps [BSSCompOp.const (K := K) (regOff M r.val) 0,
          .add (regOff M r.val) 1 (regOff M r.val)] x
        have hx1_eq : ∀ c : ℤ, x1 c = if c = regOff M r.val then x 1 else x c := fun c => by
          have hne1 : (1 : ℤ) ≠ regOff M r.val := by unfold regOff; omega
          simp only [x1, foldCompOps, BSSCompOp.apply_const, BSSCompOp.apply_add]
          by_cases hc : c = regOff M r.val
          · subst hc
            simp only [tapeSet_apply_same, tapeSet_apply_ne _ hne1, add_zero, ↓reduceIte]
          · simp only [tapeSet_apply_ne _ hc, hc, ↓reduceIte]
        have hx1_1 : x1 1 = x 1 := by
          rw [hx1_eq]; have : (1 : ℤ) ≠ regOff M r.val := by unfold regOff; omega
          simp [this]
        rw [ih x1 i, hx1_1, hx1_eq i]
        by_cases hex : ∃ r' ∈ L, (Fintype.equivFin M.R).symm r' ∈ regSet ∧ regOff M r'.val = i
        · have hex' : ∃ r' ∈ r :: L, (Fintype.equivFin M.R).symm r' ∈ regSet ∧
              regOff M r'.val = i :=
            let ⟨r', hr', h1, h2⟩ := hex; ⟨r', List.mem_cons_of_mem r hr', h1, h2⟩
          simp only [hex, hex', ↓reduceIte]
        · by_cases hi : i = regOff M r.val
          · have hex' : ∃ r' ∈ r :: L, (Fintype.equivFin M.R).symm r' ∈ regSet ∧
                regOff M r'.val = i := ⟨r, List.mem_cons_self, hmem, hi.symm⟩
            simp only [hex, hex', ↓reduceIte]; simp only [hi, ↓reduceIte]
          · have hnot : ¬ ∃ r' ∈ r :: L, (Fintype.equivFin M.R).symm r' ∈ regSet ∧
                regOff M r'.val = i := by
              rintro ⟨r', hr', h1, h2⟩
              rcases List.mem_cons.mp hr' with rfl | hL
              · exact hi h2.symm
              · exact hex ⟨r', hL, h1, h2⟩
            simp only [hex, hnot, ↓reduceIte]; simp only [hi, ↓reduceIte]
      · simp only [hmem, ↓reduceIte, foldCompOps, ih x i]
        have hiff : (∃ r' ∈ r :: L, (Fintype.equivFin M.R).symm r' ∈ regSet ∧
            regOff M r'.val = i) ↔
            (∃ r' ∈ L, (Fintype.equivFin M.R).symm r' ∈ regSet ∧ regOff M r'.val = i) := by
          constructor
          · rintro ⟨r', hr', h1, h2⟩
            rcases List.mem_cons.mp hr' with rfl | hL
            · exact False.elim (hmem h1)
            · exact ⟨r', hL, h1, h2⟩
          · rintro ⟨r', hL, h1, h2⟩
            exact ⟨r', List.mem_cons_of_mem r hL, h1, h2⟩
        by_cases hex : ∃ r' ∈ L, (Fintype.equivFin M.R).symm r' ∈ regSet ∧ regOff M r'.val = i
        · simp only [hex, hiff.mpr hex, ↓reduceIte]
        · simp only [hex, mt hiff.mp hex, ↓reduceIte]
  rw [regUpdateOps, hgen]
  by_cases hR : 6 + (Fintype.card M.Γ : ℤ) ≤ i ∧
      i < 6 + (Fintype.card M.Γ : ℤ) + (Fintype.card M.R : ℤ)
  · simp only [hR.1, hR.2, and_self, ↓reduceDIte]
    let r₀ : Fin (Fintype.card M.R) := ⟨(i - (6 + (Fintype.card M.Γ : ℤ))).toNat, by omega⟩
    have hr₀ : regOff M r₀.val = i := by
      unfold regOff; dsimp only [r₀]
      have : ((i - (6 + (Fintype.card M.Γ : ℤ))).toNat : ℤ) =
          i - (6 + (Fintype.card M.Γ : ℤ)) := Int.toNat_of_nonneg (by omega)
      omega
    have hiff : (∃ r ∈ List.finRange (Fintype.card M.R),
        (Fintype.equivFin M.R).symm r ∈ regSet ∧ regOff M r.val = i) ↔
        (Fintype.equivFin M.R).symm ⟨(i - (6 + (Fintype.card M.Γ : ℤ))).toNat, by omega⟩ ∈
          regSet := by
      constructor
      · rintro ⟨r, _, h1, h2⟩
        have hreq : r = r₀ := by
          ext; unfold regOff at h2; dsimp only [r₀]
          have : ((i - (6 + (Fintype.card M.Γ : ℤ))).toNat : ℤ) =
              i - (6 + (Fintype.card M.Γ : ℤ)) := Int.toNat_of_nonneg (by omega)
          omega
        change (Fintype.equivFin M.R).symm r₀ ∈ regSet
        rwa [← hreq]
      · intro h1; exact ⟨r₀, List.mem_finRange _, h1, hr₀⟩
    by_cases hmem :
        (Fintype.equivFin M.R).symm ⟨(i - (6 + (Fintype.card M.Γ : ℤ))).toNat, by omega⟩ ∈ regSet
    · simp only [hmem, hiff.mpr hmem, ↓reduceIte]
    · simp only [hmem, mt hiff.mp hmem, ↓reduceIte]
  · have hnot : ¬ ∃ r ∈ List.finRange (Fintype.card M.R),
        (Fintype.equivFin M.R).symm r ∈ regSet ∧ regOff M r.val = i := by
      rintro ⟨r, _, _, heq⟩
      have := r.isLt; unfold regOff at heq; omega
    simp only [hR, ↓reduceDIte, hnot, ↓reduceIte]

private theorem foldCompOps_regShiftOps_move (M : KTuringMachine K bo) (d : ℤ)
    (hd : d = (simBlockWidth M : ℤ) ∨ d = -(simBlockWidth M : ℤ))
    (x : Tape K) (hz : ∀ r : Fin (Fintype.card M.R), x (d + regOff M r.val) = 0) (i : ℤ) :
    foldCompOps ((List.finRange (Fintype.card M.R)).flatMap fun r =>
        [BSSCompOp.add (K := K) (d + regOff M r.val) (regOff M r.val) (d + regOff M r.val),
         .const (regOff M r.val) 0]) x i =
      if 6 + (Fintype.card M.Γ : ℤ) ≤ i - d ∧
          i - d < 6 + (Fintype.card M.Γ : ℤ) + (Fintype.card M.R : ℤ) then
        x (i - d)
      else if 6 + (Fintype.card M.Γ : ℤ) ≤ i ∧
          i < 6 + (Fintype.card M.Γ : ℤ) + (Fintype.card M.R : ℤ) then
        0
      else x i := by
  have hB : simBlockWidth M = 2 * (10 + Fintype.card M.Γ + Fintype.card M.R) := rfl
  have hdisj : ∀ r₁ r₂ : Fin (Fintype.card M.R), d + regOff M r₁.val ≠ regOff M r₂.val := by
    intro r₁ r₂
    have h1 := r₁.isLt; have h2 := r₂.isLt; unfold regOff
    rcases hd with rfl | rfl <;> omega
  have hgen : ∀ (L : List (Fin (Fintype.card M.R))), L.Nodup →
      ∀ (x : Tape K), (∀ r ∈ L, x (d + regOff M r.val) = 0) →
      ∀ i : ℤ,
        foldCompOps (L.flatMap fun r =>
          [BSSCompOp.add (K := K) (d + regOff M r.val) (regOff M r.val) (d + regOff M r.val),
           .const (regOff M r.val) 0]) x i =
        if ∃ r ∈ L, d + regOff M r.val = i then x (i - d)
        else if ∃ r ∈ L, regOff M r.val = i then 0
        else x i := by
    intro L hnodup
    induction L with
    | nil => intro x _ i; simp
    | cons r L ih =>
      rw [List.nodup_cons] at hnodup
      intro x hx i
      simp only [List.flatMap_cons, foldCompOps_append]
      set x1 := foldCompOps
        [BSSCompOp.add (K := K) (d + regOff M r.val) (regOff M r.val) (d + regOff M r.val),
         .const (regOff M r.val) 0] x
      have hx1_eq : ∀ c : ℤ, x1 c =
          if c = regOff M r.val then 0
          else if c = d + regOff M r.val then x (regOff M r.val)
          else x c := fun c => by
        simp only [x1, foldCompOps, BSSCompOp.apply_add, BSSCompOp.apply_const, tapeSet_apply]
        split_ifs with hc1 hc2
        · rfl
        · subst hc2; rw [hx r List.mem_cons_self, add_zero]
        · rfl
      have hx1_z : ∀ r' ∈ L, x1 (d + regOff M r'.val) = 0 := fun r' hr' => by
        rw [hx1_eq]
        have h1 : d + regOff M r'.val ≠ regOff M r.val := hdisj r' r
        have h2 : d + regOff M r'.val ≠ d + regOff M r.val := by
          intro h
          have : r' = r := by ext; unfold regOff at h; omega
          exact hnodup.1 (this ▸ hr')
        simp only [h1, h2, ↓reduceIte]
        exact hx r' (List.mem_cons_of_mem r hr')
      rw [ih hnodup.2 x1 hx1_z i]
      by_cases h1 : ∃ r' ∈ L, d + regOff M r'.val = i
      · obtain ⟨r', hr', heq⟩ := h1
        have h1' : ∃ r' ∈ r :: L, d + regOff M r'.val = i := ⟨r', List.mem_cons_of_mem r hr', heq⟩
        simp only [show ∃ r' ∈ L, d + regOff M r'.val = i from ⟨r', hr', heq⟩, h1', ↓reduceIte]
        rw [hx1_eq (i - d)]
        have hne1 : i - d ≠ regOff M r.val := by
          intro h; have : r' = r := by ext; unfold regOff at heq h; omega
          exact hnodup.1 (this ▸ hr')
        have hne2 : i - d ≠ d + regOff M r.val := by
          have : i - d = regOff M r'.val := by omega
          rw [this]; exact (hdisj r r').symm
        simp only [hne1, hne2, ↓reduceIte]
      · by_cases h2 : ∃ r' ∈ L, regOff M r'.val = i
        · obtain ⟨r', hr', heq⟩ := h2
          have h1' : ¬ ∃ r'' ∈ r :: L, d + regOff M r''.val = i := by
            rintro ⟨r'', _, heq'⟩
            exact hdisj r'' r' (heq'.trans heq.symm)
          have h2' : ∃ r'' ∈ r :: L, regOff M r''.val = i := ⟨r', List.mem_cons_of_mem r hr', heq⟩
          simp only [h1, show ∃ r' ∈ L, regOff M r'.val = i from ⟨r', hr', heq⟩, h1', h2',
            ↓reduceIte]
        · simp only [h1, h2, ↓reduceIte, hx1_eq i]
          by_cases hir : i = regOff M r.val
          · have h1' : ¬ ∃ r'' ∈ r :: L, d + regOff M r''.val = i := by
              rintro ⟨r'', _, heq'⟩; exact hdisj r'' r (heq'.trans hir)
            have h2' : ∃ r'' ∈ r :: L, regOff M r''.val = i := ⟨r, List.mem_cons_self, hir.symm⟩
            simp only [h1', h2', ↓reduceIte]; simp only [hir, ↓reduceIte]
          · by_cases hidr : i = d + regOff M r.val
            · have h1' : ∃ r'' ∈ r :: L, d + regOff M r''.val = i :=
                ⟨r, List.mem_cons_self, hidr.symm⟩
              simp only [h1', ↓reduceIte]; simp only [hir, ↓reduceIte]
              simp only [hidr, ↓reduceIte]
              congr 1; omega
            · have h1' : ¬ ∃ r'' ∈ r :: L, d + regOff M r''.val = i := by
                rintro ⟨r'', hr'', heq'⟩
                rcases List.mem_cons.mp hr'' with rfl | hL
                · exact hidr heq'.symm
                · exact h1 ⟨r'', hL, heq'⟩
              have h2' : ¬ ∃ r'' ∈ r :: L, regOff M r''.val = i := by
                rintro ⟨r'', hr'', heq'⟩
                rcases List.mem_cons.mp hr'' with rfl | hL
                · exact hir heq'.symm
                · exact h2 ⟨r'', hL, heq'⟩
              simp only [h1', h2', ↓reduceIte]; simp only [hir, hidr, ↓reduceIte]
  rw [hgen (List.finRange (Fintype.card M.R)) (List.nodup_finRange _) x (fun r _ => hz r) i]
  have hiff1 : (∃ r ∈ List.finRange (Fintype.card M.R), d + regOff M r.val = i) ↔
      (6 + (Fintype.card M.Γ : ℤ) ≤ i - d ∧
        i - d < 6 + (Fintype.card M.Γ : ℤ) + (Fintype.card M.R : ℤ)) := by
    constructor
    · rintro ⟨r, _, rfl⟩; have := r.isLt; unfold regOff; omega
    · rintro ⟨h1, h2⟩
      refine ⟨⟨(i - d - (6 + (Fintype.card M.Γ : ℤ))).toNat, by omega⟩, List.mem_finRange _, ?_⟩
      unfold regOff; dsimp only
      have : ((i - d - (6 + (Fintype.card M.Γ : ℤ))).toNat : ℤ) =
          i - d - (6 + (Fintype.card M.Γ : ℤ)) := Int.toNat_of_nonneg (by omega)
      omega
  have hiff2 : (∃ r ∈ List.finRange (Fintype.card M.R), regOff M r.val = i) ↔
      (6 + (Fintype.card M.Γ : ℤ) ≤ i ∧
        i < 6 + (Fintype.card M.Γ : ℤ) + (Fintype.card M.R : ℤ)) := by
    constructor
    · rintro ⟨r, _, rfl⟩; have := r.isLt; unfold regOff; omega
    · rintro ⟨h1, h2⟩
      refine ⟨⟨(i - (6 + (Fintype.card M.Γ : ℤ))).toNat, by omega⟩, List.mem_finRange _, ?_⟩
      unfold regOff; dsimp only
      have : ((i - (6 + (Fintype.card M.Γ : ℤ))).toNat : ℤ) =
          i - (6 + (Fintype.card M.Γ : ℤ)) := Int.toNat_of_nonneg (by omega)
      omega
  by_cases ha : 6 + (Fintype.card M.Γ : ℤ) ≤ i - d ∧
      i - d < 6 + (Fintype.card M.Γ : ℤ) + (Fintype.card M.R : ℤ)
  · simp only [ha, and_self, hiff1.mpr ha, ↓reduceIte]
  · by_cases hb : 6 + (Fintype.card M.Γ : ℤ) ≤ i ∧
        i < 6 + (Fintype.card M.Γ : ℤ) + (Fintype.card M.R : ℤ)
    · simp only [ha, mt hiff1.mp ha, hb, and_self, hiff2.mpr hb, ↓reduceIte]
    · simp only [ha, mt hiff1.mp ha, hb, mt hiff2.mp hb, ↓reduceIte]

/-- Cell written by `wr` on top of `cfg`. -/
@[expose] def ktmNextCell (M : KTuringMachine K bo) (cfg : M.Config) (wr : KTMWrite M.Γ K M.R) :
    M.Γ ⊕ K :=
  match wr with
  | .sym g' => .inl g'
  | .val c => .inr c
  | .keep => cfg.tape 1
  | .arith aop rArg =>
    match cfg.tape 1 with
    | .inr a => .inr (aop.apply a (cfg.regs rArg))
    | .inl g => .inl g

@[simp] theorem ktmNextCell_sym (M : KTuringMachine K bo) (cfg : M.Config) (g' : M.Γ) :
    ktmNextCell M cfg (.sym g') = .inl g' := rfl
@[simp] theorem ktmNextCell_val (M : KTuringMachine K bo) (cfg : M.Config) (c : K) :
    ktmNextCell M cfg (.val c) = .inr c := rfl
@[simp] theorem ktmNextCell_keep (M : KTuringMachine K bo) (cfg : M.Config) :
    ktmNextCell M cfg .keep = cfg.tape 1 := rfl
theorem ktmNextCell_arith_inr (M : KTuringMachine K bo) (cfg : M.Config) (aop : KTMArithOp)
    (rArg : M.R) {a : K} (h : cfg.tape 1 = .inr a) :
    ktmNextCell M cfg (.arith aop rArg) = .inr (aop.apply a (cfg.regs rArg)) := by
  let _ := M
  simp [ktmNextCell, h]

/-- Register valuation produced by `regSet` on top of `cfg`. -/
@[expose] noncomputable def ktmNextRegs (M : KTuringMachine K bo) (cfg : M.Config)
    (regSet : Finset M.R) : M.R → K := by
  classical
  exact match cfg.tape 1 with
    | .inr a => fun r => if r ∈ regSet then a else cfg.regs r
    | .inl _ => cfg.regs

theorem ktmNextRegs_inl (M : KTuringMachine K bo) (cfg : M.Config) (regSet : Finset M.R)
    {g : M.Γ} (h : cfg.tape 1 = .inl g) : ktmNextRegs M cfg regSet = cfg.regs := by
  simp [ktmNextRegs, h]

theorem ktmNextRegs_inr (M : KTuringMachine K bo) (cfg : M.Config) (regSet : Finset M.R)
    {a : K} (h : cfg.tape 1 = .inr a) :
    ktmNextRegs M cfg regSet = fun r =>
      @ite _ (r ∈ regSet) (Classical.propDecidable _) a (cfg.regs r) := by
  classical
  funext r; unfold ktmNextRegs; rw [h]
  by_cases hr : r ∈ regSet <;> simp [hr]

theorem simTape_after_transOps (M : KTuringMachine K bo)
    {cfg : M.Config} {x : Tape K} (hx : SimTape M cfg x)
    {q' : M.Q} {wr : KTMWrite M.Γ K M.R} {regSet : Finset M.R} {sh : KTMShift}
    {sym : M.Γ ⊕ Bool}
    (hsym : match sym with
      | .inl g => cfg.tape 1 = .inl g ∧ regSet = ∅ ∧ ∀ op r, wr ≠ .arith op r
      | .inr _ => ∃ a : K, cfg.tape 1 = .inr a) :
    SimTape M
      (KTuringMachine.Config.mk (some q') (ktmNextRegs M cfg regSet)
        (sh.apply (Function.update cfg.tape 1 (ktmNextCell M cfg wr))))
      (shiftBy (sh.delta * (simBlockWidth M : ℤ))
        (foldCompOps (transOps M sym wr regSet sh) x)) := by
  classical
  set newCell := ktmNextCell M cfg wr
  set newRegs := ktmNextRegs M cfg regSet
  set cfg' : M.Config :=
    KTuringMachine.Config.mk (some q') newRegs (sh.apply (Function.update cfg.tape 1 newCell))
  have hB : simBlockWidth M = 2 * (10 + Fintype.card M.Γ + Fintype.card M.R) := rfl
  set B := simBlockWidth M
  set nΓ := Fintype.card M.Γ
  set nR := Fintype.card M.R
  -- First analyze the tape before `regShiftOps`
  set preShift : Tape K :=
    match sym with
    | .inl _ => foldCompOps (writeOps M wr) x
    | .inr _ =>
      foldCompOps ([.add 1 5 1] ++ writeOps M wr ++ regUpdateOps M regSet ++ [.const 1 0]) x
  have hpre : SimTape M (KTuringMachine.Config.mk (some q') newRegs
      (Function.update cfg.tape 1 newCell)) preShift := by
    have hwrite : ∀ (y : Tape K),
        (∀ j o, 1 ≤ o → o ≤ B → (j ≠ 1 ∨ o ≠ 1) →
          y ((B : ℤ) * (j - 1) + (o : ℤ)) = blockCellVal M cfg j o) →
        (match sym with | .inl _ => True | .inr _ => ∃ a, cfg.tape 1 = .inr a ∧ y 1 = a) →
        ∀ j o, 1 ≤ o → o ≤ B → (j ≠ 1 ∨ o ≠ 1) →
          foldCompOps (writeOps M wr) y ((B : ℤ) * (j - 1) + (o : ℤ)) =
            blockCellVal M (KTuringMachine.Config.mk (some q') cfg.regs
              (Function.update cfg.tape 1 newCell)) j o := by
      intro y hy hy1 j o ho1 ho2 hnot11
      set idx : ℤ := (B : ℤ) * (j - 1) + (o : ℤ)
      have hidx_out (hj1 : j ≠ 1) : idx ≤ 0 ∨ (B : ℤ) + 1 ≤ idx := by
        dsimp only [idx]
        rcases lt_or_gt_of_ne hj1 with hlt | hgt
        · left; nlinarith
        · right; nlinarith
      have hother (v : M.Γ ⊕ K) (ho3 : o ≠ 3) (ho4 : o ≠ 4) (ho5 : o ≠ 5)
          (hoΓ : ¬ (6 ≤ o ∧ o < 6 + Fintype.card M.Γ)) :
          blockCellVal M cfg 1 o =
            blockCellVal M (KTuringMachine.Config.mk (some q') cfg.regs
              (Function.update cfg.tape 1 v)) 1 o := by
        unfold blockCellVal
        simp only [ho3, ho4, ho5, hoΓ, ↓reduceIte, ↓reduceDIte]
      cases wr with
      | keep =>
        simp only [writeOps, foldCompOps]
        rw [hy j o ho1 ho2 hnot11]
        have hupd : Function.update cfg.tape 1 newCell = cfg.tape := by
          funext t; by_cases ht : t = 1
          · subst ht; rfl
          · simp [ht]
        rw [hupd]; rfl
      | sym g' =>
        unfold writeOps; dsimp only
        by_cases hgb : g' = M.blank
        · simp only [hgb, ↓reduceIte, foldCompOps_append, foldCompOps_clearSymOps]
          simp only [foldCompOps, BSSCompOp.apply_const]
          by_cases hj1 : j = 1
          · subst hj1
            have hidx : idx = (o : ℤ) := by simp [idx]
            rw [hidx]
            by_cases hoΓ : 6 ≤ o ∧ o < 6 + Fintype.card M.Γ
            · have hΓz : 6 ≤ (o : ℤ) ∧ (o : ℤ) < 6 + (Fintype.card M.Γ : ℤ) := by omega
              have hne3 : o ≠ 3 := by omega
              have hne4 : o ≠ 4 := by omega
              have hne5 : o ≠ 5 := by omega
              simp only [hΓz.1, hΓz.2, and_self, ↓reduceIte]
              unfold blockCellVal
              simp only [hne3, hne4, hne5, hoΓ.1, hoΓ.2, and_self, Function.update_self, newCell,
                ktmNextCell, hgb, ↓reduceIte, ↓reduceDIte, ne_eq, not_true_eq_false, false_and]
            · have hΓz : ¬ (6 ≤ (o : ℤ) ∧ (o : ℤ) < 6 + (Fintype.card M.Γ : ℤ)) := by omega
              simp only [hΓz, ↓reduceIte]
              by_cases ho5 : o = 5
              · subst ho5; simp [blockCellVal, newCell, hgb]
              · by_cases ho4 : o = 4
                · subst ho4; simp [tapeSet_apply, blockCellVal, newCell, hgb]
                · by_cases ho3 : o = 3
                  · subst ho3; simp [tapeSet_apply, blockCellVal, newCell, hgb]
                  · simp only [tapeSet_apply, show (o : ℤ) ≠ 5 by omega, show (o : ℤ) ≠ 4 by omega,
                      show (o : ℤ) ≠ 3 by omega, ↓reduceIte]
                    have hyo := hy 1 o ho1 ho2 hnot11
                    simp only [sub_self, mul_zero, zero_add] at hyo
                    rw [hyo]
                    exact hother newCell ho3 ho4 ho5 hoΓ
          · have hout := hidx_out hj1
            have hne3 : idx ≠ 3 := by omega
            have hne4 : idx ≠ 4 := by omega
            have hne5 : idx ≠ 5 := by omega
            have hnotΓ : ¬ (6 ≤ idx ∧ idx < 6 + (Fintype.card M.Γ : ℤ)) := by omega
            simp only [hnotΓ, tapeSet_apply, hne3, hne4, hne5, ↓reduceIte]
            rw [hy j o ho1 ho2 (Or.inl hj1)]
            unfold blockCellVal
            simp only [Function.update_of_ne hj1]
        · simp only [hgb, ↓reduceIte, foldCompOps_append, foldCompOps, BSSCompOp.apply_const]
          have hgk := (Fintype.equivFin M.Γ g').isLt
          by_cases hj1 : j = 1
          · subst hj1
            have hidx : idx = (o : ℤ) := by simp [idx]
            rw [hidx]
            by_cases hos : (o : ℤ) = symOff (Fintype.equivFin M.Γ g').val
            · have hoEq : o = 6 + (Fintype.equivFin M.Γ g').val := by unfold symOff at hos; omega
              have hne3 : o ≠ 3 := by omega
              have hne4 : o ≠ 4 := by omega
              have hne5 : o ≠ 5 := by omega
              have hoΓ : 6 ≤ o ∧ o < 6 + Fintype.card M.Γ := by omega
              simp only [tapeSet_apply, hos, ↓reduceIte]
              unfold blockCellVal
              simp only [hne3, hne4, hne5, hoΓ.1, hoΓ.2, and_self, Function.update_self, newCell,
                ktmNextCell, hgb, ↓reduceIte, ↓reduceDIte, ne_eq, not_false_eq_true, true_and]
              have hsub : o - 6 = (Fintype.equivFin M.Γ g').val := by omega
              simp [hsub]
            · simp only [tapeSet_apply_ne _ hos, foldCompOps_clearSymOps]
              by_cases hoΓ : 6 ≤ o ∧ o < 6 + Fintype.card M.Γ
              · have hΓz : 6 ≤ (o : ℤ) ∧ (o : ℤ) < 6 + (Fintype.card M.Γ : ℤ) := by omega
                have hne3 : o ≠ 3 := by omega
                have hne4 : o ≠ 4 := by omega
                have hne5 : o ≠ 5 := by omega
                have hneSub : (Fintype.equivFin M.Γ g').val ≠ o - 6 := by
                  unfold symOff at hos; omega
                simp only [hΓz.1, hΓz.2, and_self, ↓reduceIte]
                unfold blockCellVal
                simp only [hne3, hne4, hne5, hoΓ.1, hoΓ.2, and_self, Function.update_self, newCell,
                  ktmNextCell, hneSub, ↓reduceIte, ↓reduceDIte, and_false]
              · have hΓz : ¬ (6 ≤ (o : ℤ) ∧ (o : ℤ) < 6 + (Fintype.card M.Γ : ℤ)) := by omega
                simp only [hΓz, ↓reduceIte]
                by_cases ho5 : o = 5
                · subst ho5; simp [blockCellVal, newCell]
                · by_cases ho4 : o = 4
                  · subst ho4; simp [tapeSet_apply, blockCellVal, newCell]
                  · by_cases ho3 : o = 3
                    · subst ho3; simp [tapeSet_apply, blockCellVal, newCell, hgb]
                    · simp only [tapeSet_apply, show (o : ℤ) ≠ 5 by omega,
                        show (o : ℤ) ≠ 4 by omega, show (o : ℤ) ≠ 3 by omega, ↓reduceIte]
                      have hyo := hy 1 o ho1 ho2 hnot11
                      simp only [sub_self, mul_zero, zero_add] at hyo
                      rw [hyo]
                      exact hother newCell ho3 ho4 ho5 hoΓ
          · have hout := hidx_out hj1
            have hne3 : idx ≠ 3 := by omega
            have hne4 : idx ≠ 4 := by omega
            have hne5 : idx ≠ 5 := by omega
            have hnes : idx ≠ symOff (Fintype.equivFin M.Γ g').val := by unfold symOff; omega
            have hnotΓ : ¬ (6 ≤ idx ∧ idx < 6 + (Fintype.card M.Γ : ℤ)) := by omega
            simp only [tapeSet_apply_ne _ hnes, foldCompOps_clearSymOps, hnotΓ, tapeSet_apply,
              hne3, hne4, hne5, ↓reduceIte]
            rw [hy j o ho1 ho2 (Or.inl hj1)]
            unfold blockCellVal
            simp only [Function.update_of_ne hj1]
      | val c =>
        simp only [writeOps, foldCompOps_append, foldCompOps_clearSymOps, foldCompOps,
          BSSCompOp.apply_const]
        by_cases hj1 : j = 1
        · subst hj1
          have hidx : idx = (o : ℤ) := by simp [idx]
          rw [hidx]
          by_cases hoΓ : 6 ≤ o ∧ o < 6 + Fintype.card M.Γ
          · have hΓz : 6 ≤ (o : ℤ) ∧ (o : ℤ) < 6 + (Fintype.card M.Γ : ℤ) := by omega
            have hne3 : o ≠ 3 := by omega
            have hne4 : o ≠ 4 := by omega
            have hne5 : o ≠ 5 := by omega
            simp only [hΓz.1, hΓz.2, and_self, ↓reduceIte]
            unfold blockCellVal
            simp only [hne3, hne4, hne5, hoΓ.1, hoΓ.2, and_self, Function.update_self, newCell,
              ktmNextCell, ↓reduceIte, ↓reduceDIte]
          · have hΓz : ¬ (6 ≤ (o : ℤ) ∧ (o : ℤ) < 6 + (Fintype.card M.Γ : ℤ)) := by omega
            simp only [hΓz, ↓reduceIte]
            by_cases ho5 : o = 5
            · subst ho5; simp [blockCellVal, newCell]
            · by_cases ho4 : o = 4
              · subst ho4; simp [tapeSet_apply, blockCellVal, newCell]
              · by_cases ho3 : o = 3
                · subst ho3; simp [tapeSet_apply, blockCellVal, newCell]
                · simp only [tapeSet_apply, show (o : ℤ) ≠ 5 by omega, show (o : ℤ) ≠ 4 by omega,
                    show (o : ℤ) ≠ 3 by omega, ↓reduceIte]
                  have hyo := hy 1 o ho1 ho2 hnot11
                  simp only [sub_self, mul_zero, zero_add] at hyo
                  rw [hyo]
                  exact hother newCell ho3 ho4 ho5 hoΓ
        · have hout := hidx_out hj1
          have hne3 : idx ≠ 3 := by omega
          have hne4 : idx ≠ 4 := by omega
          have hne5 : idx ≠ 5 := by omega
          have hnotΓ : ¬ (6 ≤ idx ∧ idx < 6 + (Fintype.card M.Γ : ℤ)) := by omega
          simp only [hnotΓ, tapeSet_apply, hne3, hne4, hne5, ↓reduceIte]
          rw [hy j o ho1 ho2 (Or.inl hj1)]
          unfold blockCellVal
          simp only [Function.update_of_ne hj1]
      | arith aop rArg =>
        rcases sym with g | b
        · exact False.elim (hsym.2.2 aop rArg rfl)
        · obtain ⟨a, ha, hy1a⟩ := hy1
          have hreg : y (regOff M (Fintype.equivFin M.R rArg).val) = cfg.regs rArg := by
            have hrlt := (Fintype.equivFin M.R rArg).isLt
            have hyr := hy 1 (6 + nΓ + (Fintype.equivFin M.R rArg).val) (by omega) (by omega)
              (Or.inr (by omega))
            simp only [sub_self, mul_zero, zero_add] at hyr
            have hxr := simTape_cell1 M hx (o := 6 + nΓ + (Fintype.equivFin M.R rArg).val)
              (by omega) (by omega)
            have hreg1 := simTape_reg1 M hx rArg
            unfold regOff at hreg1 ⊢
            rw [hyr, ← hxr]
            exact hreg1
          cases aop with
          | add =>
            simp only [writeOps, foldCompOps, BSSCompOp.apply_add, tapeSet_apply, hy1a, hreg]
            by_cases hj1 : j = 1
            · subst hj1
              have hidx : idx = (o : ℤ) := by simp [idx]
              rw [hidx]
              by_cases ho5 : (o : ℤ) = 5
              · have ho5' : o = 5 := by omega
                subst ho5'
                simp [blockCellVal, newCell, ktmNextCell, ha]
              · simp only [ho5, ↓reduceIte]
                have hyo := hy 1 o ho1 ho2 hnot11
                simp only [sub_self, mul_zero, zero_add] at hyo
                rw [hyo]
                unfold blockCellVal
                simp only [Function.update_self, newCell, ktmNextCell, ha]
                split_ifs <;> first | omega | rfl
            · have hne5 : idx ≠ 5 := by unfold idx; omega
              simp only [hne5, ↓reduceIte]
              rw [hy j o ho1 ho2 (Or.inl hj1)]
              unfold blockCellVal
              simp only [Function.update_of_ne hj1]
          | mul =>
            simp only [writeOps, foldCompOps, BSSCompOp.apply_mul, tapeSet_apply, hy1a, hreg]
            by_cases hj1 : j = 1
            · subst hj1
              have hidx : idx = (o : ℤ) := by simp [idx]
              rw [hidx]
              by_cases ho5 : (o : ℤ) = 5
              · have ho5' : o = 5 := by omega
                subst ho5'
                simp [blockCellVal, newCell, ktmNextCell, ha]
              · simp only [ho5, ↓reduceIte]
                have hyo := hy 1 o ho1 ho2 hnot11
                simp only [sub_self, mul_zero, zero_add] at hyo
                rw [hyo]
                unfold blockCellVal
                simp only [Function.update_self, newCell, ktmNextCell, ha]
                split_ifs <;> first | omega | rfl
            · have hne5 : idx ≠ 5 := by unfold idx; omega
              simp only [hne5, ↓reduceIte]
              rw [hy j o ho1 ho2 (Or.inl hj1)]
              unfold blockCellVal
              simp only [Function.update_of_ne hj1]
    rcases sym with g | b
    · intro j o ho1 ho2
      simp only [preShift]
      have hregEq : newRegs = cfg.regs := by simp [newRegs, ktmNextRegs, hsym.1]
      rw [hregEq]
      by_cases h11 : j = 1 ∧ o = 1
      · rcases h11 with ⟨rfl, rfl⟩
        have hscr := simTape_scr1 M hx
        have hkeep1 : foldCompOps (writeOps M wr) x 1 = x 1 := by
          cases wr with
          | keep => rfl
          | sym g' =>
            unfold writeOps; dsimp only; split_ifs
            · rw [foldCompOps_append, foldCompOps_clearSymOps]
              simp [foldCompOps, BSSCompOp.apply_const, tapeSet_apply]
            · simp only [foldCompOps_append, foldCompOps, BSSCompOp.apply_const, tapeSet_apply]
              have hne : (1 : ℤ) ≠ symOff (Fintype.equivFin M.Γ g').val := by unfold symOff; omega
              simp [hne, foldCompOps_clearSymOps, tapeSet_apply]
          | val c =>
            unfold writeOps
            rw [foldCompOps_append, foldCompOps_clearSymOps]
            simp [foldCompOps, BSSCompOp.apply_const, tapeSet_apply]
          | arith op r => exact False.elim (hsym.2.2 op r rfl)
        simp only [sub_self, mul_zero, zero_add, Nat.cast_one]
        rw [hkeep1, hscr]
        unfold blockCellVal; split_ifs <;> first | omega | rfl
      · exact hwrite x (fun j o ho1 ho2 _ => hx j o ho1 ho2) trivial j o ho1 ho2
          (not_and_or.mp h11)
    · obtain ⟨a, ha⟩ := hsym
      set y0 := foldCompOps [BSSCompOp.add (K := K) 1 5 1] x
      have hy0_1 : y0 1 = a := by
        have hx5 : x 5 = a := by
          have := simTape_cell1 M hx (o := 5) (by omega) (by omega)
          simpa [blockCellVal, ha] using this
        have hx1 : x 1 = 0 := simTape_scr1 M hx
        simp [y0, foldCompOps, BSSCompOp.apply_add, hx5, hx1]
      have hy0_ne : ∀ c : ℤ, c ≠ 1 → y0 c = x c := fun c hc => by
        simp [y0, foldCompOps, BSSCompOp.apply_add, tapeSet_apply, hc]
      set y1 := foldCompOps (writeOps M wr) y0
      have hy1_1 : y1 1 = a := by
        have hpres : foldCompOps (writeOps M wr) y0 1 = y0 1 := by
          cases wr with
          | keep => rfl
          | sym g' =>
            unfold writeOps; dsimp only; split_ifs
            · rw [foldCompOps_append, foldCompOps_clearSymOps]
              simp [foldCompOps, BSSCompOp.apply_const, tapeSet_apply]
            · simp only [foldCompOps_append, foldCompOps, BSSCompOp.apply_const, tapeSet_apply]
              have hne : (1 : ℤ) ≠ symOff (Fintype.equivFin M.Γ g').val := by unfold symOff; omega
              simp [hne, foldCompOps_clearSymOps, tapeSet_apply]
          | val c =>
            unfold writeOps
            rw [foldCompOps_append, foldCompOps_clearSymOps]
            simp [foldCompOps, BSSCompOp.apply_const, tapeSet_apply]
          | arith aop rArg =>
            cases aop <;> simp [writeOps, foldCompOps, BSSCompOp.apply_add, BSSCompOp.apply_mul,
              tapeSet_apply]
        exact hpres.trans hy0_1
      have hy1_rest : ∀ j o, 1 ≤ o → o ≤ B → (j ≠ 1 ∨ o ≠ 1) →
          y1 ((B : ℤ) * (j - 1) + (o : ℤ)) =
            blockCellVal M (KTuringMachine.Config.mk (some q') cfg.regs
              (Function.update cfg.tape 1 newCell)) j o :=
        hwrite y0
          (fun j o ho1 ho2 hnot => by
            rw [hy0_ne _ (by
              rcases hnot with hj | ho
              · rcases lt_or_gt_of_ne hj with hlt | hgt <;> nlinarith
              · by_cases hj1 : j = 1
                · subst hj1; omega
                · rcases lt_or_gt_of_ne hj1 with hlt | hgt <;> nlinarith)]
            exact hx j o ho1 ho2)
          ⟨a, ha, hy0_1⟩
      intro j o ho1 ho2
      simp only [preShift, foldCompOps_append, foldCompOps, BSSCompOp.apply_const, tapeSet_apply]
      by_cases h11 : j = 1 ∧ o = 1
      · rcases h11 with ⟨rfl, rfl⟩
        simp only [sub_self, mul_zero, zero_add, Nat.cast_one, ↓reduceIte]
        unfold blockCellVal; split_ifs <;> first | omega | rfl
      · have hne1 : (simBlockWidth M : ℤ) * (j - 1) + (o : ℤ) ≠ 1 := by
          rcases not_and_or.mp h11 with hj | ho
          · rcases lt_or_gt_of_ne hj with hlt | hgt <;> nlinarith
          · by_cases hj1 : j = 1
            · subst hj1; omega
            · rcases lt_or_gt_of_ne hj1 with hlt | hgt <;> nlinarith
        simp only [hne1, ↓reduceIte]
        change foldCompOps (regUpdateOps M regSet) y1 ((simBlockWidth M : ℤ) * (j - 1) + (o : ℤ)) =
          _
        rw [foldCompOps_regUpdateOps M regSet y1, hy1_1]
        by_cases hR : 6 + (Fintype.card M.Γ : ℤ) ≤ (simBlockWidth M : ℤ) * (j - 1) + (o : ℤ) ∧
            (simBlockWidth M : ℤ) * (j - 1) + (o : ℤ) <
              6 + (Fintype.card M.Γ : ℤ) + (Fintype.card M.R : ℤ)
        · have hj1 : j = 1 := by
            by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
          subst hj1
          simp only [sub_self, mul_zero, zero_add] at hR ⊢
          simp only [hR.1, hR.2, and_self, ↓reduceDIte]
          have ho3 : ¬ o = 3 := by omega
          have ho4 : ¬ o = 4 := by omega
          have ho5 : ¬ o = 5 := by omega
          have hoΓ : ¬ (6 ≤ o ∧ o < 6 + Fintype.card M.Γ) := by omega
          have hoR : 6 + Fintype.card M.Γ ≤ o ∧ o < 6 + Fintype.card M.Γ + Fintype.card M.R := by
            omega
          have hfinEq : (⟨((o : ℤ) - (6 + (Fintype.card M.Γ : ℤ))).toNat, by omega⟩ :
              Fin (Fintype.card M.R)) = ⟨o - (6 + Fintype.card M.Γ), by omega⟩ := by
            ext; dsimp only; omega
          rw [hfinEq]
          split_ifs with hmem
          · unfold blockCellVal
            simp only [ho3, ho4, ho5, hoΓ, hoR.1, hoR.2, and_self, ↓reduceIte, ↓reduceDIte, newRegs,
              ktmNextRegs, ha, hmem]
          · have h1 := hy1_rest 1 o ho1 ho2 (Or.inr (by omega))
            simp only [sub_self, mul_zero, zero_add] at h1
            rw [h1]
            unfold blockCellVal
            simp only [ho3, ho4, ho5, hoΓ, hoR.1, hoR.2, and_self, ↓reduceIte, ↓reduceDIte, newRegs,
              ktmNextRegs, ha, hmem]
        · simp only [hR, ↓reduceDIte]
          rw [hy1_rest j o ho1 ho2 (not_and_or.mp h11)]
          unfold blockCellVal
          by_cases hj1 : j = 1
          · subst hj1
            simp only [sub_self, mul_zero, zero_add] at hR
            have hoR : ¬ (6 + Fintype.card M.Γ ≤ o ∧
                o < 6 + Fintype.card M.Γ + Fintype.card M.R) := by omega
            simp only [hoR, ↓reduceDIte]
          · simp only [hj1, ↓reduceIte]
  -- Now apply `regShiftOps M sh` and `shiftBy (sh.delta * B)`
  have htransEq : foldCompOps (transOps M sym wr regSet sh) x =
      foldCompOps (regShiftOps M sh) preShift := by
    cases sym <;> (dsimp only [transOps, preShift]; rw [foldCompOps_append])
  rw [htransEq]
  intro j o ho1 ho2
  rw [shiftBy_apply]
  cases sh with
  | stay =>
    simp only [KTMShift.delta_stay, zero_mul, add_zero, regShiftOps, foldCompOps]
    rw [hpre j o ho1 ho2]
    simp [cfg', KTMShift.apply_stay]
  | left =>
    simp only [KTMShift.delta_left, one_mul, regShiftOps]
    have hz : ∀ r : Fin nR, preShift ((B : ℤ) + regOff M r.val) = 0 := fun r => by
      have := simTape_reg_other M hpre (j := 2) (by decide) r
      simpa using this
    rw [foldCompOps_regShiftOps_move M (B : ℤ) (Or.inl rfl) preShift hz]
    dsimp only [B]
    have hidx : (simBlockWidth M : ℤ) * (j - 1) + (o : ℤ) + (simBlockWidth M : ℤ) =
        (simBlockWidth M : ℤ) * ((j + 1) - 1) + (o : ℤ) := by ring
    have hsub : (simBlockWidth M : ℤ) * (j - 1) + (o : ℤ) + (simBlockWidth M : ℤ) -
        (simBlockWidth M : ℤ) = (simBlockWidth M : ℤ) * (j - 1) + (o : ℤ) := by omega
    rw [hsub]
    by_cases h1 : 6 + (Fintype.card M.Γ : ℤ) ≤ (simBlockWidth M : ℤ) * (j - 1) + (o : ℤ) ∧
        (simBlockWidth M : ℤ) * (j - 1) + (o : ℤ) <
          6 + (Fintype.card M.Γ : ℤ) + (Fintype.card M.R : ℤ)
    · have hj1 : j = 1 := by
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
      subst hj1
      simp only [h1.1, h1.2, and_self, ↓reduceIte]
      have hp := hpre 1 o ho1 ho2
      rw [hp]
      unfold blockCellVal
      have ho3 : ¬ o = 3 := by omega
      have ho4 : ¬ o = 4 := by omega
      have ho5 : ¬ o = 5 := by omega
      have hoΓ : ¬ (6 ≤ o ∧ o < 6 + Fintype.card M.Γ) := by omega
      have hoR : 6 + Fintype.card M.Γ ≤ o ∧ o < 6 + Fintype.card M.Γ + Fintype.card M.R := by omega
      simp only [ho3, ho4, ho5, hoΓ, hoR.1, hoR.2, and_self, ↓reduceIte, ↓reduceDIte, cfg']
    · simp only [h1, ↓reduceIte]
      by_cases h2 : 6 + (Fintype.card M.Γ : ℤ) ≤
            (simBlockWidth M : ℤ) * (j - 1) + (o : ℤ) + (simBlockWidth M : ℤ) ∧
          (simBlockWidth M : ℤ) * (j - 1) + (o : ℤ) + (simBlockWidth M : ℤ) <
            6 + (Fintype.card M.Γ : ℤ) + (Fintype.card M.R : ℤ)
      · have hj0 : j = 0 := by
          by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
        subst hj0
        simp only [h2.1, h2.2, and_self, ↓reduceIte]
        unfold blockCellVal
        have ho3 : ¬ o = 3 := by omega
        have ho4 : ¬ o = 4 := by omega
        have ho5 : ¬ o = 5 := by omega
        have hoΓ : ¬ (6 ≤ o ∧ o < 6 + Fintype.card M.Γ) := by omega
        have hoR : 6 + Fintype.card M.Γ ≤ o ∧ o < 6 + Fintype.card M.Γ + Fintype.card M.R := by
          omega
        simp only [ho3, ho4, ho5, hoΓ, hoR.1, hoR.2, and_self, show (0 : ℤ) ≠ 1 by decide,
          ↓reduceIte, ↓reduceDIte]
      · simp only [h2, ↓reduceIte]
        rw [hidx, hpre (j + 1) o ho1 ho2]
        unfold blockCellVal
        simp only [cfg', KTMShift.apply_apply, KTMShift.delta_left]
        by_cases hoR : 6 + Fintype.card M.Γ ≤ o ∧ o < 6 + Fintype.card M.Γ + Fintype.card M.R
        · have hj1 : j ≠ 1 := by
            intro h; subst h; exact h1 (by simp; omega)
          have hj0 : j ≠ 0 := by
            intro h; subst h; exact h2 (by ring_nf; omega)
          have hj1' : j + 1 ≠ 1 := by omega
          simp only [hoR.1, hoR.2, and_self, ↓reduceDIte, hj1, hj1', ↓reduceIte]
        · simp only [hoR, ↓reduceDIte]
  | right =>
    simp only [KTMShift.delta_right, neg_one_mul, regShiftOps]
    have hz : ∀ r : Fin nR, preShift (-(B : ℤ) + regOff M r.val) = 0 := fun r => by
      have := simTape_reg_other M hpre (j := 0) (by decide) r
      simpa using this
    rw [foldCompOps_regShiftOps_move M (-(B : ℤ)) (Or.inr rfl) preShift hz]
    dsimp only [B]
    have hidx : (simBlockWidth M : ℤ) * (j - 1) + (o : ℤ) + -(simBlockWidth M : ℤ) =
        (simBlockWidth M : ℤ) * ((j - 1) - 1) + (o : ℤ) := by ring
    have hsub : (simBlockWidth M : ℤ) * (j - 1) + (o : ℤ) + -(simBlockWidth M : ℤ) -
        -(simBlockWidth M : ℤ) = (simBlockWidth M : ℤ) * (j - 1) + (o : ℤ) := by omega
    rw [hsub]
    by_cases h1 : 6 + (Fintype.card M.Γ : ℤ) ≤ (simBlockWidth M : ℤ) * (j - 1) + (o : ℤ) ∧
        (simBlockWidth M : ℤ) * (j - 1) + (o : ℤ) <
          6 + (Fintype.card M.Γ : ℤ) + (Fintype.card M.R : ℤ)
    · have hj1 : j = 1 := by
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
      subst hj1
      simp only [h1.1, h1.2, and_self, ↓reduceIte]
      have hp := hpre 1 o ho1 ho2
      rw [hp]
      unfold blockCellVal
      have ho3 : ¬ o = 3 := by omega
      have ho4 : ¬ o = 4 := by omega
      have ho5 : ¬ o = 5 := by omega
      have hoΓ : ¬ (6 ≤ o ∧ o < 6 + Fintype.card M.Γ) := by omega
      have hoR : 6 + Fintype.card M.Γ ≤ o ∧ o < 6 + Fintype.card M.Γ + Fintype.card M.R := by omega
      simp only [ho3, ho4, ho5, hoΓ, hoR.1, hoR.2, and_self, ↓reduceIte, ↓reduceDIte, cfg']
    · simp only [h1, ↓reduceIte]
      by_cases h2 : 6 + (Fintype.card M.Γ : ℤ) ≤
            (simBlockWidth M : ℤ) * (j - 1) + (o : ℤ) + -(simBlockWidth M : ℤ) ∧
          (simBlockWidth M : ℤ) * (j - 1) + (o : ℤ) + -(simBlockWidth M : ℤ) <
            6 + (Fintype.card M.Γ : ℤ) + (Fintype.card M.R : ℤ)
      · have hj2 : j = 2 := by
          by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
        subst hj2
        simp only [h2.1, h2.2, and_self, ↓reduceIte]
        unfold blockCellVal
        have ho3 : ¬ o = 3 := by omega
        have ho4 : ¬ o = 4 := by omega
        have ho5 : ¬ o = 5 := by omega
        have hoΓ : ¬ (6 ≤ o ∧ o < 6 + Fintype.card M.Γ) := by omega
        have hoR : 6 + Fintype.card M.Γ ≤ o ∧ o < 6 + Fintype.card M.Γ + Fintype.card M.R := by
          omega
        simp only [ho3, ho4, ho5, hoΓ, hoR.1, hoR.2, and_self, show (2 : ℤ) ≠ 1 by decide,
          ↓reduceIte, ↓reduceDIte]
      · simp only [h2, ↓reduceIte]
        rw [hidx, hpre (j - 1) o ho1 ho2]
        unfold blockCellVal
        simp only [cfg', KTMShift.apply_apply, KTMShift.delta_right]
        have hsub1 : j + -1 = j - 1 := by omega
        rw [hsub1]
        by_cases hoR : 6 + Fintype.card M.Γ ≤ o ∧ o < 6 + Fintype.card M.Γ + Fintype.card M.R
        · have hj1 : j ≠ 1 := by
            intro h; subst h; exact h1 (by simp; omega)
          have hj2 : j ≠ 2 := by
            intro h; subst h; exact h2 (by ring_nf; omega)
          have hj1' : j - 1 ≠ 1 := by omega
          simp only [hoR.1, hoR.2, and_self, ↓reduceDIte, hj1, hj1', ↓reduceIte]
        · simp only [hoR, ↓reduceDIte]

/-- Lower relative coordinate bound of `transOps M _ _ _ sh`. -/
@[expose] def transBandLo (M : KTuringMachine K bo) : KTMShift → ℤ
  | .right => -(simBlockWidth M : ℤ) + 1
  | _ => 1

@[simp] theorem transBandLo_left (M : KTuringMachine K bo) : transBandLo M .left = 1 := rfl
@[simp] theorem transBandLo_stay (M : KTuringMachine K bo) : transBandLo M .stay = 1 := rfl
@[simp] theorem transBandLo_right (M : KTuringMachine K bo) :
    transBandLo M .right = -(simBlockWidth M : ℤ) + 1 := rfl

/-- Upper relative coordinate bound of `transOps M _ _ _ sh`. -/
@[expose] def transBandHi (M : KTuringMachine K bo) : KTMShift → ℤ
  | .left => 2 * (simBlockWidth M : ℤ)
  | _ => (simBlockWidth M : ℤ)

@[simp] theorem transBandHi_left (M : KTuringMachine K bo) :
    transBandHi M .left = 2 * (simBlockWidth M : ℤ) := rfl
@[simp] theorem transBandHi_stay (M : KTuringMachine K bo) :
    transBandHi M .stay = (simBlockWidth M : ℤ) := rfl
@[simp] theorem transBandHi_right (M : KTuringMachine K bo) :
    transBandHi M .right = (simBlockWidth M : ℤ) := rfl

theorem transOps_coords_in_band (M : KTuringMachine K bo) (sym : M.Γ ⊕ Bool)
    (wr : KTMWrite M.Γ K M.R) (regSet : Finset M.R) (sh : KTMShift)
    (op : BSSCompOp K) (hop : op ∈ transOps M sym wr regSet sh) (c : ℤ) (hc : c ∈ op.coords) :
    transBandLo M sh ≤ c ∧ c ≤ transBandHi M sh := by
  have hB : simBlockWidth M = 2 * (10 + Fintype.card M.Γ + Fintype.card M.R) := rfl
  have hclear : ∀ op ∈ clearSymOps (K := K) M, ∀ c ∈ op.coords,
      1 ≤ c ∧ c ≤ (simBlockWidth M : ℤ) := by
    intro op hop c hc
    simp only [clearSymOps, List.mem_map, List.mem_finRange, true_and] at hop
    rcases hop with ⟨k, rfl⟩
    simp only [BSSCompOp.coords_const, Finset.mem_singleton] at hc
    subst hc; have := k.isLt; unfold symOff; omega
  have hwr : ∀ op ∈ writeOps M wr, ∀ c ∈ op.coords,
      1 ≤ c ∧ c ≤ (simBlockWidth M : ℤ) := by
    intro op hop c hc
    cases wr with
    | keep => simp [writeOps] at hop
    | sym g' =>
      unfold writeOps at hop; dsimp only at hop
      split_ifs at hop
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hop
        rcases hop with (rfl | rfl | rfl) | hm
        · simp only [BSSCompOp.coords_const, Finset.mem_singleton] at hc; subst hc; omega
        · simp only [BSSCompOp.coords_const, Finset.mem_singleton] at hc; subst hc; omega
        · simp only [BSSCompOp.coords_const, Finset.mem_singleton] at hc; subst hc; omega
        · exact hclear op hm c hc
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hop
        rcases hop with ((rfl | rfl | rfl) | hm) | rfl
        · simp only [BSSCompOp.coords_const, Finset.mem_singleton] at hc; subst hc; omega
        · simp only [BSSCompOp.coords_const, Finset.mem_singleton] at hc; subst hc; omega
        · simp only [BSSCompOp.coords_const, Finset.mem_singleton] at hc; subst hc; omega
        · exact hclear op hm c hc
        · simp only [BSSCompOp.coords_const, Finset.mem_singleton] at hc
          subst hc; have := (Fintype.equivFin M.Γ g').isLt; unfold symOff; omega
    | val v =>
      simp only [writeOps, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hop
      rcases hop with (rfl | rfl | rfl) | hm
      · simp only [BSSCompOp.coords_const, Finset.mem_singleton] at hc; subst hc; omega
      · simp only [BSSCompOp.coords_const, Finset.mem_singleton] at hc; subst hc; omega
      · simp only [BSSCompOp.coords_const, Finset.mem_singleton] at hc; subst hc; omega
      · exact hclear op hm c hc
    | arith aop rArg =>
      have hr := (Fintype.equivFin M.R rArg).isLt
      cases aop <;> simp only [writeOps, List.mem_singleton] at hop <;> subst hop
      · simp only [BSSCompOp.coords_add, Finset.mem_insert, Finset.mem_singleton] at hc
        unfold regOff at hc; rcases hc with rfl | rfl | rfl <;> omega
      · simp only [BSSCompOp.coords_mul, Finset.mem_insert, Finset.mem_singleton] at hc
        unfold regOff at hc; rcases hc with rfl | rfl | rfl <;> omega
  have hru : ∀ op ∈ regUpdateOps M regSet, ∀ c ∈ op.coords,
      1 ≤ c ∧ c ≤ (simBlockWidth M : ℤ) := by
    intro op hop c hc
    simp only [regUpdateOps, List.mem_flatMap, List.mem_finRange, true_and] at hop
    rcases hop with ⟨r, hr⟩
    split_ifs at hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      have hrlt := r.isLt
      rcases hr with rfl | rfl
      · simp only [BSSCompOp.coords_const, Finset.mem_singleton] at hc
        subst hc; unfold regOff; omega
      · simp only [BSSCompOp.coords_add, Finset.mem_insert, Finset.mem_singleton] at hc
        unfold regOff at hc; rcases hc with rfl | rfl | rfl <;> omega
    · simp at hr
  have h1B : ∀ (sh' : KTMShift) (c : ℤ), 1 ≤ c ∧ c ≤ (simBlockWidth M : ℤ) →
      transBandLo M sh' ≤ c ∧ c ≤ transBandHi M sh' := by
    intro sh' c ⟨h1, h2⟩; cases sh' <;> simp [transBandLo, transBandHi] <;> omega
  have hmain : (1 ≤ c ∧ c ≤ (simBlockWidth M : ℤ)) ∨
      op ∈ regShiftOps (K := K) M sh := by
    cases sym with
    | inl _ =>
      simp only [transOps, List.mem_append] at hop
      rcases hop with hm | hm
      · exact Or.inl (hwr op hm c hc)
      · exact Or.inr hm
    | inr _ =>
      simp only [transOps, List.mem_append, List.mem_singleton] at hop
      rcases hop with (((rfl | hm) | hm) | rfl) | hm
      · simp only [BSSCompOp.coords_add, Finset.mem_insert, Finset.mem_singleton] at hc
        exact Or.inl (by rcases hc with rfl | rfl | rfl <;> omega)
      · exact Or.inl (hwr op hm c hc)
      · exact Or.inl (hru op hm c hc)
      · simp only [BSSCompOp.coords_const, Finset.mem_singleton] at hc
        exact Or.inl (by subst hc; omega)
      · exact Or.inr hm
  rcases hmain with h12 | hsh
  · exact h1B sh c h12
  · cases sh with
    | stay => simp [regShiftOps] at hsh
    | left =>
      simp only [regShiftOps, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
        List.not_mem_nil, or_false] at hsh
      rcases hsh with ⟨r, rfl | rfl⟩
      · have hrlt := r.isLt
        simp only [BSSCompOp.coords_add, Finset.mem_insert, Finset.mem_singleton] at hc
        unfold regOff at hc; simp only [transBandLo, transBandHi]
        rcases hc with rfl | rfl | rfl <;> omega
      · have hrlt := r.isLt
        simp only [BSSCompOp.coords_const, Finset.mem_singleton] at hc
        subst hc; unfold regOff; simp only [transBandLo, transBandHi]; omega
    | right =>
      simp only [regShiftOps, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
        List.not_mem_nil, or_false] at hsh
      rcases hsh with ⟨r, rfl | rfl⟩
      · have hrlt := r.isLt
        simp only [BSSCompOp.coords_add, Finset.mem_insert, Finset.mem_singleton] at hc
        unfold regOff at hc; simp only [transBandLo, transBandHi]
        rcases hc with rfl | rfl | rfl <;> omega
      · have hrlt := r.isLt
        simp only [BSSCompOp.coords_const, Finset.mem_singleton] at hc
        subst hc; unfold regOff; simp only [transBandLo, transBandHi]; omega


end Phase2Internals

end Papers.arxiv_2502_12939

end
