module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Galanis, Leslie Ann Goldberg,
   Xusheng Zhang, "One-Shot Learning for k-SAT", arXiv:2502.07135,
   https://arxiv.org/abs/2502.07135, DOI: https://doi.org/10.1016/j.ic.2025.105385. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07135.MPLEPreprocessing
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Exponential-Extended Real-RAM MPLE Algorithm (`thm: algo bound`)

Formalizes the complete $O(n + \log(nB))$-time binary search algorithm for Theorem 1.1
(`thm: algo bound`, `arxiv_sub3.tex:135–149, 322–337`), building on the canonical `RealRAM`
$O(n)$ flippable-variable preprocessing program `preprocessCore` from `MPLEPreprocessing.lean`:

1. **Exponential-extended Real RAM (`ExpInstr`, `expRun`, `expHaltsIn`)**: extends
   `PaperLib.Computability.RealRAM.Instr` with unit-cost exponential evaluation (`rExp`) and
   integer-to-real conversion (`iToR`) on the same `RealRAM.State` configuration, together with
   relocatable structured control combinators (`expSeq`, `expIfZero`, `expWhileNZ`) and a
   lifting theorem (`expExitsAt_map_base`) from `RealRAM.ExitsAt`.
2. **$O(\log(nB))$ binary search and combined $O(n + \log(nB))$ algorithm (`binarySearchExpProg`,
   `mpleAlgoProg`)**: executes `preprocessCore`, computes the stopping threshold `2 / √n`
   internally via `.iToR` and `.rSqrt`, and runs binary-search halving iterations over `[-2B, 2B]`
   using $O(1)$ gradient evaluations per step (`mpleGradFast`) while `2 / √n < hi - lo`, halting
   in at most `(19 + 28 * d) * n + 15 * Real.logb 2 (n * B) + 79` steps
   (`mpleAlgoProg_steps_le_linear_add_logb`) with output
   `rmem 0 = binarySearchMPLE Φ B (mpleStopSteps B n) σ`, and inheriting the full statistical
   guarantees (`mpleAlgoProg_thm_algo_bound`, `mpleAlgoProg_nonvacuous`).

## Main declarations

- `Papers.arxiv_2502_07135.ExpInstr`, `Papers.arxiv_2502_07135.expExecInstr`,
  `Papers.arxiv_2502_07135.expStep`, `Papers.arxiv_2502_07135.expRun`,
  `Papers.arxiv_2502_07135.expHaltsIn`
- `Papers.arxiv_2502_07135.expExitsAt_map_base`, `Papers.arxiv_2502_07135.binarySearchExpProg`,
  `Papers.arxiv_2502_07135.mpleAlgoProg`
- `Papers.arxiv_2502_07135.mpleAlgoProg_correct`,
  `Papers.arxiv_2502_07135.mpleAlgoProg_steps_le_linear_add_logb`,
  `Papers.arxiv_2502_07135.mpleAlgoProg_thm_algo_bound`,
  `Papers.arxiv_2502_07135.mpleAlgoProg_nonvacuous`
-/

public section

namespace Papers.arxiv_2502_07135

open Finset BooleanFunction PaperLib.Computability RealRAM

/-! ### 1. Exponential-Extended Real RAM and Relocatable Combinators -/

section ExpRealRAM

/-- Exponential-extended Real RAM instruction set augmenting `RealRAM.Instr` with unit-cost
real exponential (`rExp`) and integer-to-real conversion (`iToR`). -/
inductive ExpInstr : Type
  /-- Embedded canonical `RealRAM.Instr`. -/
  | base (i : Instr) : ExpInstr
  /-- Store `Real.exp (rmem a)` into real register `dst`. -/
  | rExp (dst a : ℕ) : ExpInstr
  /-- Store `(imem a : ℝ)` into real register `dst`. -/
  | iToR (dst a : ℕ) : ExpInstr
  deriving Inhabited

/-- Single-instruction execution on `RealRAM.State`. -/
@[expose] noncomputable def expExecInstr : ExpInstr → State → State
  | .base i, s => execInstr i s
  | .rExp dst a, s => s.writeR dst (Real.exp (s.rmem a))
  | .iToR dst a, s => s.writeR dst (s.imem a : ℝ)

/-- Single-step transition of an `ExpInstr` program on `RealRAM.State`. -/
@[expose] noncomputable def expStep (prog : List ExpInstr) (s : State) : State :=
  if s.halted then s
  else match prog[s.pc]? with
    | none => { s with halted := true }
    | some instr => expExecInstr instr s

@[simp] lemma expStep_of_halted {prog : List ExpInstr} {s : State} (h : s.halted = true) :
    expStep prog s = s := by
  simp [expStep, h]

lemma expStep_of_getElem?_some {prog : List ExpInstr} {s : State} {instr : ExpInstr}
    (hh : s.halted = false) (hpc : prog[s.pc]? = some instr) :
    expStep prog s = expExecInstr instr s := by
  simp [expStep, hh, hpc]

/-- Multi-step execution trajectory of an `ExpInstr` program. -/
@[expose] noncomputable def expRun (prog : List ExpInstr) : ℕ → State → State
  | 0, s => s
  | t + 1, s => expRun prog t (expStep prog s)

@[simp] lemma expRun_zero (prog : List ExpInstr) (s : State) : expRun prog 0 s = s := rfl

@[simp] lemma expRun_succ (prog : List ExpInstr) (t : ℕ) (s : State) :
    expRun prog (t + 1) s = expRun prog t (expStep prog s) := rfl

lemma expRun_succ' (prog : List ExpInstr) (t : ℕ) (s : State) :
    expRun prog (t + 1) s = expStep prog (expRun prog t s) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => simp only [expRun_succ]; exact ih (expStep prog s)

lemma expRun_add (prog : List ExpInstr) (t₁ t₂ : ℕ) (s : State) :
    expRun prog (t₁ + t₂) s = expRun prog t₂ (expRun prog t₁ s) := by
  induction t₁ generalizing s with
  | zero => simp
  | succ t₁ ih => rw [Nat.succ_add, expRun_succ, expRun_succ, ih]

/-- Predicate asserting that `prog` started at `s` halts within `t` steps. -/
@[expose] def expHaltsIn (prog : List ExpInstr) (s : State) (t : ℕ) : Prop :=
  (expRun prog t s).halted = true

/-- Shifts jump targets of an `ExpInstr` by `offset`. -/
@[expose] def ExpInstr.shiftTarget (offset : ℕ) : ExpInstr → ExpInstr
  | .base i => .base (i.shiftTarget offset)
  | instr => instr

/-- Relocates all jump targets in an `ExpInstr` fragment by `offset`. -/
@[expose] def expShiftTargets (offset : ℕ) (prog : List ExpInstr) : List ExpInstr :=
  prog.map (ExpInstr.shiftTarget offset)

@[simp] lemma expShiftTargets_length (offset : ℕ) (prog : List ExpInstr) :
    (expShiftTargets offset prog).length = prog.length := by
  simp [expShiftTargets]

/-- Relocatable sequential composition of `ExpInstr` fragments. -/
@[expose] def expSeq (p₁ p₂ : List ExpInstr) : List ExpInstr :=
  p₁ ++ expShiftTargets p₁.length p₂

@[simp] lemma expSeq_length (p₁ p₂ : List ExpInstr) :
    (expSeq p₁ p₂).length = p₁.length + p₂.length := by
  simp [expSeq]

/-- Structured conditional `if (imem cond = 0) then pThen else pElse` for `ExpInstr`. -/
@[expose] def expIfZero (cond : ℕ) (pThen pElse : List ExpInstr) : List ExpInstr :=
  [.base (.jz cond (2 + pElse.length))] ++
    expShiftTargets 1 pElse ++
    [.base (.jmp (2 + pElse.length + pThen.length))] ++
    expShiftTargets (2 + pElse.length) pThen

@[simp] lemma expIfZero_length (cond : ℕ) (pThen pElse : List ExpInstr) :
    (expIfZero cond pThen pElse).length = 2 + pElse.length + pThen.length := by
  simp [expIfZero]; omega

/-- Structured loop `while (imem cond ≠ 0) do body` for `ExpInstr`. -/
@[expose] def expWhileNZ (cond : ℕ) (body : List ExpInstr) : List ExpInstr :=
  [.base (.jz cond (2 + body.length))] ++ expShiftTargets 1 body ++ [.base (.jmp 0)]

@[simp] lemma expWhileNZ_length (cond : ℕ) (body : List ExpInstr) :
    (expWhileNZ cond body).length = 2 + body.length := by
  simp [expWhileNZ]; omega

/-- Predicate asserting `P` embeds a shifted copy of `prog` starting at `base`. -/
@[expose] def ExpEmbedsAt (P : List ExpInstr) (base : ℕ) (prog : List ExpInstr) : Prop :=
  ∀ i < prog.length, P[base + i]? = (prog[i]?).map (ExpInstr.shiftTarget base)

/-- Clean relocatable exit predicate for `ExpInstr` fragments. -/
@[expose] def ExpExitsAt (prog : List ExpInstr) (s : State) (t : ℕ) (s' : State) : Prop :=
  (∀ k < t, (expRun prog k s).pc < prog.length ∧ (expRun prog k s).halted = false) ∧
  expRun prog t s = s' ∧
  s'.pc = prog.length ∧
  s'.halted = false

lemma expEmbedsAt_seq_left (p₁ p₂ : List ExpInstr) :
    ExpEmbedsAt (expSeq p₁ p₂) 0 p₁ := by
  intro i hi
  rw [expSeq, Nat.zero_add, List.getElem?_append_left hi]
  cases hget : p₁[i]? with
  | none => simp at hget; omega
  | some instr =>
    have his : ExpInstr.shiftTarget 0 instr = instr := by
      cases instr with
      | base j => cases j <;> simp [ExpInstr.shiftTarget, Instr.shiftTarget]
      | rExp _ _ => rfl
      | iToR _ _ => rfl
    simp [his]

lemma expEmbedsAt_seq_right (p₁ p₂ : List ExpInstr) :
    ExpEmbedsAt (expSeq p₁ p₂) p₁.length p₂ := by
  intro i hi
  rw [expSeq, List.getElem?_append_right (by omega)]
  have : p₁.length + i - p₁.length = i := by omega
  simp [this, expShiftTargets, hi]

private lemma expExecInstr_shiftTarget (instr : ExpInstr) (base : ℕ) (s : State) :
    expExecInstr (instr.shiftTarget base) { s with pc := base + s.pc } =
      { expExecInstr instr s with pc := base + (expExecInstr instr s).pc } := by
  cases instr with
  | base i =>
    cases i with
    | jz cond target =>
      simp only [ExpInstr.shiftTarget, Instr.shiftTarget, expExecInstr, execInstr_jz]
      split_ifs <;> simp [Nat.add_assoc]
    | _ =>
      simp [ExpInstr.shiftTarget, Instr.shiftTarget, expExecInstr,
        State.writeI_def, State.writeR_def, Nat.add_assoc]
  | rExp dst a =>
    simp [ExpInstr.shiftTarget, expExecInstr, State.writeR_def, Nat.add_assoc]
  | iToR dst a =>
    simp [ExpInstr.shiftTarget, expExecInstr, State.writeR_def, Nat.add_assoc]

private lemma expRun_embedsAt_aux {P : List ExpInstr} {base : ℕ} {prog : List ExpInstr}
    (hEmb : ExpEmbedsAt P base prog) (k : ℕ) (s : State)
    (hk : ∀ j < k, (expRun prog j s).pc < prog.length ∧ (expRun prog j s).halted = false) :
    expRun P k { s with pc := base + s.pc } =
      { expRun prog k s with pc := base + (expRun prog k s).pc } := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    have h0 := hk 0 (Nat.zero_lt_succ k)
    simp only [expRun_zero] at h0
    have hgetP := hEmb s.pc h0.1
    cases hget : prog[s.pc]? with
    | none => simp at hget; omega
    | some instr =>
      rw [hget, Option.map_some] at hgetP
      have hstepP : expStep P { s with pc := base + s.pc } =
          { expStep prog s with pc := base + (expStep prog s).pc } := by
        rw [expStep_of_getElem?_some (s := { s with pc := base + s.pc }) h0.2 hgetP,
          expStep_of_getElem?_some (s := s) h0.2 hget, expExecInstr_shiftTarget]
      rw [expRun_succ, hstepP, expRun_succ]
      apply ih (expStep prog s)
      intro j hj
      simpa [expRun_succ] using hk (j + 1) (Nat.succ_lt_succ hj)

/-- Relocation execution theorem for `ExpInstr` fragments. -/
theorem expRun_embedsAt_of_exitsAt {P : List ExpInstr} {base : ℕ} {prog : List ExpInstr}
    (hEmb : ExpEmbedsAt P base prog) {s : State} {t : ℕ} {s' : State}
    (hExit : ExpExitsAt prog s t s') :
    expRun P t { s with pc := base + s.pc } = { s' with pc := base + prog.length } := by
  have hrun := expRun_embedsAt_aux hEmb t s hExit.1
  rw [hExit.2.1, hExit.2.2.1] at hrun
  exact hrun

private lemma expRun_embedsAt_lt {P : List ExpInstr} {base : ℕ} {prog : List ExpInstr}
    (hEmb : ExpEmbedsAt P base prog) {s : State} {t : ℕ} {s' : State}
    (hExit : ExpExitsAt prog s t s') {k : ℕ} (hk : k < t) :
    (expRun P k { s with pc := base + s.pc }).pc < base + prog.length ∧
      (expRun P k { s with pc := base + s.pc }).halted = false := by
  have hsub : ∀ j < k, (expRun prog j s).pc < prog.length ∧
      (expRun prog j s).halted = false :=
    fun j hj => hExit.1 j (lt_trans hj hk)
  rw [expRun_embedsAt_aux hEmb k s hsub]
  have h := hExit.1 k hk
  exact ⟨by dsimp; omega, h.2⟩

private lemma expRun_add_lt {P : List ExpInstr} {s : State} {t₁ t₂ : ℕ}
    (h₁ : ∀ k < t₁, (expRun P k s).pc < P.length ∧ (expRun P k s).halted = false)
    (h₂ : ∀ k < t₂, (expRun P k (expRun P t₁ s)).pc < P.length ∧
      (expRun P k (expRun P t₁ s)).halted = false)
    {k : ℕ} (hk : k < t₁ + t₂) :
    (expRun P k s).pc < P.length ∧ (expRun P k s).halted = false := by
  by_cases hlt : k < t₁
  · exact h₁ k hlt
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hlt)
    rw [expRun_add]
    exact h₂ j (by omega)

/-- Compositional execution rule for `expSeq`. -/
theorem expSeq_exitsAt {p₁ p₂ : List ExpInstr} {s s₁ s₂ : State} {t₁ t₂ : ℕ}
    (hs : s.pc = 0)
    (h₁ : ExpExitsAt p₁ s t₁ s₁)
    (h₂ : ExpExitsAt p₂ { s₁ with pc := 0 } t₂ s₂) :
    ExpExitsAt (expSeq p₁ p₂) s (t₁ + t₂)
      { s₂ with pc := (expSeq p₁ p₂).length } := by
  have hEmb₁ := expEmbedsAt_seq_left p₁ p₂
  have hEmb₂ := expEmbedsAt_seq_right p₁ p₂
  have hs0 : { s with pc := 0 + s.pc } = s := by ext <;> simp [hs]
  have hrun₁ : expRun (expSeq p₁ p₂) t₁ s = { s₁ with pc := p₁.length } := by
    have hr := expRun_embedsAt_of_exitsAt hEmb₁ h₁
    rw [hs0] at hr
    simpa using hr
  have hs₁ : { { s₁ with pc := 0 } with
      pc := p₁.length + ({ s₁ with pc := 0 } : State).pc } =
      { s₁ with pc := p₁.length } := by
    ext <;> simp
  have hrun₂ : expRun (expSeq p₁ p₂) t₂ { s₁ with pc := p₁.length } =
      { s₂ with pc := (expSeq p₁ p₂).length } := by
    have hr := expRun_embedsAt_of_exitsAt hEmb₂ h₂
    rw [hs₁] at hr
    simpa [expSeq_length] using hr
  refine ⟨?_, ?_, rfl, h₂.2.2.2⟩
  · apply expRun_add_lt
    · intro k hk
      have hlt := expRun_embedsAt_lt hEmb₁ h₁ hk
      rw [hs0] at hlt
      exact ⟨by simp [expSeq_length]; omega, hlt.2⟩
    · intro k hk
      rw [hrun₁, ← hs₁]
      have hlt := expRun_embedsAt_lt hEmb₂ h₂ hk
      exact ⟨by rw [expSeq_length]; exact hlt.1, hlt.2⟩
  · rw [expRun_add, hrun₁, hrun₂]

private lemma expRun_step0_lt (P : List ExpInstr) {s : State} (hs : s.pc = 0)
    (hh : s.halted = false) (hP : 0 < P.length) {k : ℕ} (hk : k < 1) :
    (expRun P k s).pc < P.length ∧ (expRun P k s).halted = false := by
  obtain rfl : k = 0 := by omega
  simpa [hs, hh] using hP

private lemma expEmbedsAt_ifZero_else (cond : ℕ) (pThen pElse : List ExpInstr) :
    ExpEmbedsAt (expIfZero cond pThen pElse) 1 pElse := by
  intro i hi
  rw [expIfZero]
  simp only [List.append_assoc]
  rw [List.getElem?_append_right (by simp)]
  simp only [List.length_singleton, Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by simp [hi])]
  simp [expShiftTargets, hi]

private lemma expEmbedsAt_ifZero_then (cond : ℕ) (pThen pElse : List ExpInstr) :
    ExpEmbedsAt (expIfZero cond pThen pElse) (2 + pElse.length) pThen := by
  intro i hi
  rw [expIfZero]
  have hlen : ([ExpInstr.base (.jz cond (2 + pElse.length))] ++ expShiftTargets 1 pElse ++
      [ExpInstr.base (.jmp (2 + pElse.length + pThen.length))]).length = 2 + pElse.length := by
    simp; omega
  rw [List.getElem?_append_right (by omega)]
  have hsub : 2 + pElse.length + i -
      ([ExpInstr.base (.jz cond (2 + pElse.length))] ++ expShiftTargets 1 pElse ++
        [ExpInstr.base (.jmp (2 + pElse.length + pThen.length))]).length = i := by
    omega
  rw [hsub]
  simp [expShiftTargets, hi]

private lemma expEmbedsAt_whileNZ_body (cond : ℕ) (body : List ExpInstr) :
    ExpEmbedsAt (expWhileNZ cond body) 1 body := by
  intro i hi
  rw [expWhileNZ, List.append_assoc, List.getElem?_append_right (by simp)]
  simp only [List.length_singleton, Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by simp [hi])]
  simp [expShiftTargets, hi]

/-- Branching execution rule for `expIfZero`. -/
theorem expIfZero_exitsAt {cond : ℕ} {pThen pElse : List ExpInstr} {s sThen sElse : State}
    {tThen tElse : ℕ}
    (hs : s.pc = 0) (hh : s.halted = false)
    (hThen : s.imem cond = 0 → ExpExitsAt pThen { s with steps := s.steps + 1 } tThen sThen)
    (hElse : s.imem cond ≠ 0 →
      ExpExitsAt pElse { s with pc := 0, steps := s.steps + 1 } tElse sElse) :
    ∃ t s',
      ExpExitsAt (expIfZero cond pThen pElse) s t s' ∧
      (s.imem cond = 0 →
        t = 1 + tThen ∧ s' = { sThen with pc := (expIfZero cond pThen pElse).length }) ∧
      (s.imem cond ≠ 0 →
        t = 1 + tElse + 1 ∧
        s' = { sElse with
          pc := (expIfZero cond pThen pElse).length, steps := sElse.steps + 1 }) := by
  by_cases hcond : s.imem cond = 0
  · refine ⟨1 + tThen, { sThen with pc := (expIfZero cond pThen pElse).length },
      ?_, fun _ => ⟨rfl, rfl⟩, fun hc => absurd hcond hc⟩
    let P := expIfZero cond pThen pElse
    have hEmb := expEmbedsAt_ifZero_then cond pThen pElse
    have hT := hThen hcond
    have h0_get : P[s.pc]? = some (.base (.jz cond (2 + pElse.length))) := by
      simp [P, expIfZero, hs]
    have hstep0 : expStep P s =
        { { s with steps := s.steps + 1 } with pc := 2 + pElse.length } := by
      rw [expStep_of_getElem?_some hh h0_get]
      simp [expExecInstr, hcond]
    have hs₁ : { { s with steps := s.steps + 1 } with
        pc := (2 + pElse.length) + ({ s with steps := s.steps + 1 } : State).pc } =
        { { s with steps := s.steps + 1 } with pc := 2 + pElse.length } := by
      ext <;> simp [hs]
    have hrunThen := expRun_embedsAt_of_exitsAt hEmb hT
    rw [hs₁] at hrunThen
    refine ⟨?_, ?_, rfl, hT.2.2.2⟩
    · apply expRun_add_lt
      · intro k hk; exact expRun_step0_lt P hs hh (by simp [P]) hk
      · intro k hk
        rw [expRun_succ, expRun_zero]
        change (expRun P k (expStep P s)).pc < P.length ∧
          (expRun P k (expStep P s)).halted = false
        rw [hstep0, ← hs₁]
        have hlt := expRun_embedsAt_lt hEmb hT hk
        exact ⟨by rw [expIfZero_length]; exact hlt.1, hlt.2⟩
    · rw [expRun_add, expRun_succ, expRun_zero]
      change expRun P tThen (expStep P s) = { sThen with pc := P.length }
      rw [hstep0, hrunThen, expIfZero_length]
  · refine ⟨1 + tElse + 1,
      { sElse with pc := (expIfZero cond pThen pElse).length, steps := sElse.steps + 1 },
      ?_, fun hc => absurd hc hcond, fun _ => ⟨rfl, rfl⟩⟩
    let P := expIfZero cond pThen pElse
    have hEmb := expEmbedsAt_ifZero_else cond pThen pElse
    have hE := hElse hcond
    have h0_get : P[s.pc]? = some (.base (.jz cond (2 + pElse.length))) := by
      simp [P, expIfZero, hs]
    have hstep0 : expStep P s = { { s with pc := 0, steps := s.steps + 1 } with pc := 1 } := by
      rw [expStep_of_getElem?_some hh h0_get]
      simp [expExecInstr, hs, hcond]
    have hs₁ : { { s with pc := 0, steps := s.steps + 1 } with
        pc := 1 + ({ s with pc := 0, steps := s.steps + 1 } : State).pc } =
        { { s with pc := 0, steps := s.steps + 1 } with pc := 1 } := by
      ext <;> simp
    have hrunElse := expRun_embedsAt_of_exitsAt hEmb hE
    rw [hs₁] at hrunElse
    have hjmp_get :
        P[1 + pElse.length]? = some (.base (.jmp (2 + pElse.length + pThen.length))) := by
      dsimp [P]; rw [expIfZero]
      have hlen : ([ExpInstr.base (.jz cond (2 + pElse.length))] ++
          expShiftTargets 1 pElse).length = 1 + pElse.length := by
        simp; omega
      rw [List.append_assoc, List.getElem?_append_right (by omega)]
      have hsub : 1 + pElse.length -
          ([ExpInstr.base (.jz cond (2 + pElse.length))] ++
            expShiftTargets 1 pElse).length = 0 := by omega
      rw [hsub]
      simp
    have hstepEnd : expStep P { sElse with pc := 1 + pElse.length } =
        { sElse with pc := P.length, steps := sElse.steps + 1 } := by
      rw [expStep_of_getElem?_some (s := { sElse with pc := 1 + pElse.length })
        hE.2.2.2 hjmp_get]
      simp [expExecInstr, P]
    refine ⟨?_, ?_, rfl, hE.2.2.2⟩
    · apply expRun_add_lt
      · apply expRun_add_lt
        · intro k hk; exact expRun_step0_lt P hs hh (by simp [P]) hk
        · intro k hk
          rw [expRun_succ, expRun_zero]
          change (expRun P k (expStep P s)).pc < P.length ∧
            (expRun P k (expStep P s)).halted = false
          rw [hstep0, ← hs₁]
          have hlt := expRun_embedsAt_lt hEmb hE hk
          exact ⟨by rw [expIfZero_length]; exact lt_of_lt_of_le hlt.1 (by omega), hlt.2⟩
      · intro k hk
        obtain rfl : k = 0 := by omega
        rw [expRun_zero, expRun_add, expRun_succ, expRun_zero]
        change (expRun P tElse (expStep P s)).pc < P.length ∧
          (expRun P tElse (expStep P s)).halted = false
        rw [hstep0, hrunElse]
        dsimp only
        exact ⟨by rw [expIfZero_length]; omega, hE.2.2.2⟩
    · rw [expRun_add, expRun_add, expRun_succ, expRun_zero, expRun_succ, expRun_zero]
      change expStep P (expRun P tElse (expStep P s)) =
        { sElse with pc := P.length, steps := sElse.steps + 1 }
      rw [hstep0, hrunElse, hstepEnd]

private lemma expWhileNZ_exit_step (cond : ℕ) (body : List ExpInstr) {s : State}
    (hs : s.pc = 0) (hh : s.halted = false) (hcond : s.imem cond = 0) :
    ExpExitsAt (expWhileNZ cond body) s 1
      { s with pc := (expWhileNZ cond body).length, steps := s.steps + 1 } := by
  let P := expWhileNZ cond body
  have h0_get : P[s.pc]? = some (.base (.jz cond (2 + body.length))) := by
    simp [P, expWhileNZ, hs]
  have hstep0 : expStep P s = { s with pc := P.length, steps := s.steps + 1 } := by
    rw [expStep_of_getElem?_some hh h0_get]
    simp [expExecInstr, hcond, P]
  refine ⟨?_, ?_, rfl, hh⟩
  · intro k hk; exact expRun_step0_lt P hs hh (by simp [P]) hk
  · rw [expRun_succ, expRun_zero]; exact hstep0

private lemma expWhileNZ_iter_exitsAt (cond : ℕ) (body : List ExpInstr) {s s' : State}
    {tBody : ℕ} (hs : s.pc = 0) (hh : s.halted = false) (hcond : s.imem cond ≠ 0)
    (hBody : ExpExitsAt body { s with pc := 0, steps := s.steps + 1 } tBody s') :
    (∀ k < 1 + tBody + 1,
      (expRun (expWhileNZ cond body) k s).pc < (expWhileNZ cond body).length ∧
      (expRun (expWhileNZ cond body) k s).halted = false) ∧
    expRun (expWhileNZ cond body) (1 + tBody + 1) s =
      { s' with pc := 0, steps := s'.steps + 1 } := by
  let P := expWhileNZ cond body
  have hEmb := expEmbedsAt_whileNZ_body cond body
  have h0_get : P[s.pc]? = some (.base (.jz cond (2 + body.length))) := by
    simp [P, expWhileNZ, hs]
  have hstep0 : expStep P s = { { s with pc := 0, steps := s.steps + 1 } with pc := 1 } := by
    rw [expStep_of_getElem?_some hh h0_get]
    simp [expExecInstr, hs, hcond]
  have hs₁ : { { s with pc := 0, steps := s.steps + 1 } with
      pc := 1 + ({ s with pc := 0, steps := s.steps + 1 } : State).pc } =
      { { s with pc := 0, steps := s.steps + 1 } with pc := 1 } := by
    ext <;> simp
  have hrunBody := expRun_embedsAt_of_exitsAt hEmb hBody
  rw [hs₁] at hrunBody
  have hjmp_get : P[1 + body.length]? = some (.base (.jmp 0)) := by
    dsimp [P]; rw [expWhileNZ]
    have hlen : ([ExpInstr.base (.jz cond (2 + body.length))] ++
        expShiftTargets 1 body).length = 1 + body.length := by
      simp; omega
    rw [List.getElem?_append_right (by omega)]
    have hsub : 1 + body.length -
        ([ExpInstr.base (.jz cond (2 + body.length))] ++
          expShiftTargets 1 body).length = 0 := by omega
    rw [hsub]
    simp
  have hstepEnd :
      expStep P { s' with pc := 1 + body.length } =
        { s' with pc := 0, steps := s'.steps + 1 } := by
    rw [expStep_of_getElem?_some (s := { s' with pc := 1 + body.length }) hBody.2.2.2 hjmp_get]
    simp [expExecInstr]
  constructor
  · apply expRun_add_lt
    · apply expRun_add_lt
      · intro k hk; exact expRun_step0_lt P hs hh (by simp [P]) hk
      · intro k hk
        rw [expRun_succ, expRun_zero]
        change (expRun P k (expStep P s)).pc < P.length ∧
          (expRun P k (expStep P s)).halted = false
        rw [hstep0, ← hs₁]
        have hlt := expRun_embedsAt_lt hEmb hBody hk
        exact ⟨by rw [expWhileNZ_length]; exact lt_of_lt_of_le hlt.1 (by omega), hlt.2⟩
    · intro k hk
      obtain rfl : k = 0 := by omega
      rw [expRun_zero, expRun_add, expRun_succ, expRun_zero]
      change (expRun P tBody (expStep P s)).pc < P.length ∧
        (expRun P tBody (expStep P s)).halted = false
      rw [hstep0, hrunBody]
      dsimp only
      exact ⟨by rw [expWhileNZ_length]; omega, hBody.2.2.2⟩
  · rw [expRun_add, expRun_add, expRun_succ, expRun_zero, expRun_succ, expRun_zero]
    change expStep P (expRun P tBody (expStep P s)) =
      { s' with pc := 0, steps := s'.steps + 1 }
    rw [hstep0, hrunBody, hstepEnd]

/-- Variant-based loop execution theorem for `expWhileNZ`. -/
theorem expWhileNZ_exitsAt_of_variant (cond : ℕ) (body : List ExpInstr)
    (Inv : (ℕ → ℝ) → (ℕ → ℤ) → Prop)
    (variant : (ℕ → ℝ) → (ℕ → ℤ) → ℕ)
    (stepBound : ℕ)
    (hStep : ∀ s : State, s.pc = 0 → s.halted = false →
      Inv s.rmem s.imem → s.imem cond ≠ 0 →
      ∃ tBody s',
        ExpExitsAt body { s with pc := 0, steps := s.steps + 1 } tBody s' ∧
        tBody ≤ stepBound ∧
        Inv s'.rmem s'.imem ∧
        variant s'.rmem s'.imem < variant s.rmem s.imem)
    {s : State} (hs : s.pc = 0) (hh : s.halted = false) (hInv : Inv s.rmem s.imem) :
    ∃ t s',
      ExpExitsAt (expWhileNZ cond body) s t s' ∧
      t ≤ variant s.rmem s.imem * (stepBound + 2) + 1 ∧
      Inv s'.rmem s'.imem ∧
      s'.imem cond = 0 := by
  suffices h : ∀ N (s : State), variant s.rmem s.imem ≤ N → s.pc = 0 → s.halted = false →
      Inv s.rmem s.imem →
      ∃ t s',
        ExpExitsAt (expWhileNZ cond body) s t s' ∧
        t ≤ variant s.rmem s.imem * (stepBound + 2) + 1 ∧
        Inv s'.rmem s'.imem ∧
        s'.imem cond = 0 from
    h (variant s.rmem s.imem) s le_rfl hs hh hInv
  intro N
  induction N with
  | zero =>
    intro s hvar hspc hsh hInvS
    by_cases hcond : s.imem cond = 0
    · refine ⟨1, { s with pc := (expWhileNZ cond body).length, steps := s.steps + 1 },
        expWhileNZ_exit_step cond body hspc hsh hcond, by omega, hInvS, hcond⟩
    · exfalso
      obtain ⟨_, s', _, _, _, hlt⟩ := hStep s hspc hsh hInvS hcond
      omega
  | succ N ih =>
    intro s hvar hspc hsh hInvS
    by_cases hcond : s.imem cond = 0
    · refine ⟨1, { s with pc := (expWhileNZ cond body).length, steps := s.steps + 1 },
        expWhileNZ_exit_step cond body hspc hsh hcond, by omega, hInvS, hcond⟩
    · obtain ⟨tBody, s', hBody, htB, hInv', hlt⟩ := hStep s hspc hsh hInvS hcond
      have hiter := expWhileNZ_iter_exitsAt cond body hspc hsh hcond hBody
      let s_next : State := { s' with pc := 0, steps := s'.steps + 1 }
      have hvar_next : variant s_next.rmem s_next.imem ≤ N := by
        dsimp [s_next]; omega
      obtain ⟨t_rest, s_final, hExit_rest, ht_rest, hInv_final, hcond_final⟩ :=
        ih s_next hvar_next rfl hBody.2.2.2 hInv'
      have hmul : (variant s_next.rmem s_next.imem + 1) * (stepBound + 2) ≤
          variant s.rmem s.imem * (stepBound + 2) :=
        Nat.mul_le_mul_right (stepBound + 2) (by dsimp [s_next]; omega)
      refine ⟨(1 + tBody + 1) + t_rest, s_final,
        ⟨?_, ?_, hExit_rest.2.2.1, hExit_rest.2.2.2⟩, ?_, hInv_final, hcond_final⟩
      · apply expRun_add_lt hiter.1
        rw [hiter.2]
        exact hExit_rest.1
      · rw [expRun_add, hiter.2, hExit_rest.2.1]
      · dsimp [s_next] at ht_rest hmul ⊢
        nlinarith

/-- Predicate asserting an `ExpInstr` fragment contains no `halt`, `jmp`, or `jz`. -/
@[expose] def ExpIsStraightLine : List ExpInstr → Prop
  | [] => True
  | .base .halt :: _ => False
  | .base (.jmp _) :: _ => False
  | .base (.jz _ _) :: _ => False
  | _ :: rest => ExpIsStraightLine rest

/-- Sequential state transformer for a straight-line `ExpInstr` list. -/
@[expose] noncomputable def expExecList : List ExpInstr → State → State
  | [], s => s
  | instr :: rest, s => expExecList rest (expExecInstr instr s)

@[simp] lemma expExecList_nil (s : State) : expExecList [] s = s := rfl
@[simp] lemma expExecList_cons (instr : ExpInstr) (rest : List ExpInstr) (s : State) :
    expExecList (instr :: rest) s = expExecList rest (expExecInstr instr s) := rfl

private lemma expIsStraightLine_execInstr_pc {instr : ExpInstr}
    (h : ExpIsStraightLine [instr]) (s : State) :
    (expExecInstr instr s).pc = s.pc + 1 ∧ (expExecInstr instr s).halted = s.halted := by
  cases instr with
  | base i =>
    cases i <;> first | exact False.elim h | exact ⟨rfl, rfl⟩
  | rExp _ _ => exact ⟨rfl, rfl⟩
  | iToR _ _ => exact ⟨rfl, rfl⟩

private lemma expRun_of_isStraightLine_aux {P prog : List ExpInstr}
    (hSL : ExpIsStraightLine prog) (s : State) (hh : s.halted = false)
    (hEmb : ∀ i < prog.length, P[s.pc + i]? = prog[i]?) :
    (∀ k < prog.length,
      (expRun P k s).pc < s.pc + prog.length ∧ (expRun P k s).halted = false) ∧
    expRun P prog.length s = expExecList prog s ∧
    (expExecList prog s).pc = s.pc + prog.length ∧
    (expExecList prog s).halted = false := by
  induction prog generalizing s with
  | nil => exact ⟨fun k hk => absurd hk (Nat.not_lt_zero k), rfl, rfl, hh⟩
  | cons instr rest ih =>
    have hiSL : ExpIsStraightLine [instr] := by
      cases instr with
      | base i => cases i <;> first | exact False.elim hSL | trivial
      | rExp _ _ => trivial
      | iToR _ _ => trivial
    have hrestSL : ExpIsStraightLine rest := by
      cases instr with
      | base i => cases i <;> first | exact False.elim hSL | exact hSL
      | rExp _ _ => exact hSL
      | iToR _ _ => exact hSL
    have hstep0_get : P[s.pc]? = some instr := by simpa using hEmb 0 (by simp)
    have hstep0 : expStep P s = expExecInstr instr s :=
      expStep_of_getElem?_some hh hstep0_get
    obtain ⟨hpc1, hh1⟩ := expIsStraightLine_execInstr_pc hiSL s
    have hh1' : (expExecInstr instr s).halted = false := hh1.trans hh
    have hEmb_rest : ∀ i < rest.length, P[(expExecInstr instr s).pc + i]? = rest[i]? := by
      intro i hi
      have hidx : (expExecInstr instr s).pc + i = s.pc + (i + 1) := by omega
      rw [hidx]
      exact hEmb (i + 1) (by simp; omega)
    obtain ⟨ih_lt, ih_run, ih_pc, ih_hh⟩ := ih hrestSL (expExecInstr instr s) hh1' hEmb_rest
    refine ⟨?_, ?_, ?_, ih_hh⟩
    · intro k hk
      cases k with
      | zero => simp [hh]
      | succ k =>
        rw [expRun_succ, hstep0]
        have h := ih_lt k (by simp at hk; omega)
        rw [hpc1] at h
        exact ⟨by simp; omega, h.2⟩
    · have hlen1 : (instr :: rest).length = rest.length + 1 := rfl
      rw [hlen1, expRun_succ, hstep0]
      exact ih_run
    · simp only [expExecList_cons, ih_pc, hpc1, List.length_cons]
      omega

/-- Any straight-line `ExpInstr` fragment exits cleanly in `prog.length` steps. -/
theorem expExitsAt_of_isStraightLine {prog : List ExpInstr} (hSL : ExpIsStraightLine prog)
    {s : State} (hs : s.pc = 0) (hh : s.halted = false) :
    ExpExitsAt prog s prog.length (expExecList prog s) := by
  have hEmb : ∀ i < prog.length, prog[s.pc + i]? = prog[i]? := by intro i _; simp [hs]
  obtain ⟨hlt, hrun, hpc, hhh⟩ := expRun_of_isStraightLine_aux hSL s hh hEmb
  rw [hs, Nat.zero_add] at hlt hpc
  exact ⟨hlt, hrun, hpc, hhh⟩

private lemma expStep_map_base (prog : List Instr) (s : State) :
    expStep (prog.map .base) s = step prog s := by
  by_cases hh : s.halted = true
  · simp [expStep, step, hh]
  · have hhf : s.halted = false := Bool.eq_false_iff.mpr hh
    cases hget : prog[s.pc]? with
    | none => simp [expStep, step, hhf, hget]
    | some instr => simp [expStep, step, hhf, hget, expExecInstr]

private lemma expRun_map_base (prog : List Instr) (t : ℕ) (s : State) :
    expRun (prog.map .base) t s = run prog t s := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => simp [expRun_succ, run_succ, expStep_map_base, ih]

/-- Lifts any `RealRAM.ExitsAt` execution to `ExpExitsAt` along `List.map ExpInstr.base`. -/
theorem expExitsAt_map_base {prog : List Instr} {s s' : State} {t : ℕ}
    (h : ExitsAt prog s t s') :
    ExpExitsAt (prog.map .base) s t s' := by
  refine ⟨fun k hk ↦ ?_, ?_, ?_, h.2.2.2⟩
  · rw [expRun_map_base, List.length_map]; exact h.1 k hk
  · rw [expRun_map_base]; exact h.2.1
  · rw [List.length_map]; exact h.2.2.1

private lemma expSteps_execInstr (instr : ExpInstr) (s : State) :
    (expExecInstr instr s).steps = s.steps + 1 := by
  cases instr with
  | base i => cases i <;> rfl
  | rExp _ _ => rfl
  | iToR _ _ => rfl

/-- Exact step count accumulated along any `ExpExitsAt` trajectory. -/
lemma expSteps_eq_of_exitsAt {prog : List ExpInstr} {s s' : State} {t : ℕ}
    (h : ExpExitsAt prog s t s') : s'.steps = s.steps + t := by
  rw [← h.2.1]
  have haux : ∀ k ≤ t, (expRun prog k s).steps = s.steps + k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨hpc, hhal⟩ := h.1 k hk
      have hinstr : prog[(expRun prog k s).pc]? = some (prog[(expRun prog k s).pc]'hpc) :=
        List.getElem?_eq_getElem hpc
      rw [expRun_succ', expStep_of_getElem?_some hhal hinstr, expSteps_execInstr, ih (by omega)]
      ring
  exact haux t le_rfl

end ExpRealRAM

/-! ### 2. $O(n + \log(nB))$ Binary-Search MPLE Algorithm on `ExpRealRAM` -/

section Algorithm

private def bsInit : List ExpInstr :=
  [.iToR 10 4, .iToR 11 5, .base (.rAdd 12 10 11),
   .base (.rConst 13 1), .base (.rConst 14 2), .base (.rConst 15 0),
   .base (.rMul 2 14 0), .base (.rSub 1 15 2),
   .iToR 19 0, .base (.rSqrt 19 19), .base (.rDiv 19 14 19),
   .base (.rSub 20 2 1), .base (.rLt 31 19 20)]

private def bsEval : List ExpInstr :=
  [.base (.rAdd 16 1 2), .base (.rDiv 16 16 14),
   .rExp 17 16, .base (.rAdd 18 17 13), .base (.rDiv 17 17 18),
   .base (.rMul 17 12 17), .base (.rSub 17 10 17),
   .base (.rLt 32 17 15)]

private def bsUpdate : List ExpInstr :=
  expIfZero 32 [.base (.rMov 1 16)] [.base (.rMov 2 16)]

private def bsStep : List ExpInstr :=
  [.base (.rSub 20 2 1), .base (.rLt 31 19 20)]

private def bsBody : List ExpInstr :=
  expSeq bsEval (expSeq bsUpdate bsStep)

private def bsFinish : List ExpInstr :=
  [.base (.rAdd 0 1 2), .base (.rDiv 0 0 14)]

/-- Relocatable `ExpInstr` binary search fragment solving `mpleGradFast nT nF β = 0` on
`[-2 * B, 2 * B]` with internal stopping threshold `hi - lo ≤ 2 / √n` (`mpleStopSteps B n`
halving iterations, `≤ 15 * mpleStopSteps B n + 16` steps). -/
@[expose] def binarySearchExpProg : List ExpInstr :=
  expSeq
    [.iToR 10 4, .iToR 11 5, .base (.rAdd 12 10 11),
     .base (.rConst 13 1), .base (.rConst 14 2), .base (.rConst 15 0),
     .base (.rMul 2 14 0), .base (.rSub 1 15 2),
     .iToR 19 0, .base (.rSqrt 19 19), .base (.rDiv 19 14 19),
     .base (.rSub 20 2 1), .base (.rLt 31 19 20)]
    (expSeq
      (expWhileNZ 31
        (expSeq
          [.base (.rAdd 16 1 2), .base (.rDiv 16 16 14),
           .rExp 17 16, .base (.rAdd 18 17 13), .base (.rDiv 17 17 18),
           .base (.rMul 17 12 17), .base (.rSub 17 10 17),
           .base (.rLt 32 17 15)]
          (expSeq (expIfZero 32 [.base (.rMov 1 16)] [.base (.rMov 2 16)])
            [.base (.rSub 20 2 1), .base (.rLt 31 19 20)])))
      [.base (.rAdd 0 1 2), .base (.rDiv 0 0 14)])

/-- Complete `ExpInstr` algorithm for Theorem 1.1 (`thm: algo bound`): runs the canonical
`RealRAM` $O(n)$ preprocessing pass `preprocessCore`, then executes `binarySearchExpProg` and
halts with the estimate in `rmem 0`. -/
@[expose] def mpleAlgoProg : List ExpInstr :=
  expSeq (preprocessCore.map .base) (expSeq binarySearchExpProg [.base .halt])

/-- Definitional unfolding of `mpleAlgoProg`. -/
lemma mpleAlgoProg_def :
    mpleAlgoProg =
      expSeq (preprocessCore.map .base) (expSeq binarySearchExpProg [.base .halt]) := by rfl

private lemma two_div_sqrt_lt_iff (B : ℝ) {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    2 / Real.sqrt n < (4 * B) / (2 : ℝ) ^ j ↔ j < mpleStopSteps B n := by
  have hsqn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  calc 2 / Real.sqrt n < (4 * B) / (2 : ℝ) ^ j
    _ ↔ 2 * (2 : ℝ) ^ j < (4 * B) * Real.sqrt n := div_lt_div_iff₀ hsqn hpow_pos
    _ ↔ ((2 ^ j : ℕ) : ℝ) < 2 * B * Real.sqrt n := by
        push_cast; constructor <;> intro h <;> linarith
    _ ↔ 2 ^ j < Nat.ceil (2 * B * Real.sqrt n) := Nat.lt_ceil.symm
    _ ↔ j < mpleStopSteps B n := by
        rw [mpleStopSteps_def]; exact (Nat.lt_clog_iff_pow_lt (by decide)).symm

private lemma clog_ceil_div_pow_two_eq (x : ℝ) (j : ℕ) :
    Nat.clog 2 (Nat.ceil (x / (2 : ℝ) ^ j)) = Nat.clog 2 (Nat.ceil x) - j := by
  have hle : ∀ m : ℕ, Nat.clog 2 (Nat.ceil (x / (2 : ℝ) ^ j)) ≤ m ↔
      Nat.clog 2 (Nat.ceil x) - j ≤ m := by
    intro m
    have hpow : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    rw [Nat.clog_le_iff_le_pow (by decide), Nat.ceil_le, Nat.cast_pow, Nat.cast_ofNat,
      div_le_iff₀ hpow, ← pow_add, ← Nat.cast_ofNat, ← Nat.cast_pow, ← Nat.ceil_le,
      ← Nat.clog_le_iff_le_pow (by decide), tsub_le_iff_right]
  exact le_antisymm ((hle _).mpr le_rfl) ((hle _).mp le_rfl)

private lemma binarySearchExpProg_exitsAt (n nT nF : ℕ) (hn : 1 ≤ n) {B : ℝ} (hB : 0 < B)
    {s : State} (hs : s.pc = 0) (hh : s.halted = false)
    (h0 : s.imem 0 = n) (h4 : s.imem 4 = nT) (h5 : s.imem 5 = nF)
    (hr0 : s.rmem 0 = B) :
    ∃ t s',
      ExpExitsAt binarySearchExpProg s t s' ∧
      t ≤ 15 * mpleStopSteps B n + 16 ∧
      s'.rmem 0 =
        let res := Nat.iterate (binarySearchStep nT nF) (mpleStopSteps B n) (-2 * B, 2 * B)
        (res.1 + res.2) / 2 := by
  let N := mpleStopSteps B n
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hsqn_ne : Real.sqrt n ≠ 0 := hsqn_pos.ne'
  let s₁ := expExecList bsInit s
  have hs₁ : ExpExitsAt bsInit s 13 s₁ :=
    expExitsAt_of_isStraightLine (by simp [bsInit, ExpIsStraightLine]) hs hh
  let Inv : (ℕ → ℝ) → (ℕ → ℤ) → Prop := fun rm im ↦
    rm 10 = (nT : ℝ) ∧ rm 11 = (nF : ℝ) ∧ rm 12 = ((nT + nF : ℕ) : ℝ) ∧
    rm 13 = 1 ∧ rm 14 = 2 ∧ rm 15 = 0 ∧ rm 19 = 2 / Real.sqrt n ∧
    (∃ j : ℕ, j ≤ N ∧
      im 31 = (if j < N then 1 else 0) ∧
      (rm 1, rm 2) = Nat.iterate (binarySearchStep nT nF) j (-2 * B, 2 * B))
  let variant : (ℕ → ℝ) → (ℕ → ℤ) → ℕ :=
    fun rm _ ↦ Nat.clog 2 (Nat.ceil ((rm 2 - rm 1) / rm 19))
  have hs₁_r19 : s₁.rmem 19 = 2 / Real.sqrt n := by
    simp [s₁, bsInit, expExecList, expExecInstr, execInstr, State.writeI, State.writeR, h0]
  have hs₁_r2 : s₁.rmem 2 = 2 * B := by
    simp [s₁, bsInit, expExecList, expExecInstr, execInstr, State.writeI, State.writeR, hr0]
  have hs₁_r1 : s₁.rmem 1 = -2 * B := by
    simp [s₁, bsInit, expExecList, expExecInstr, execInstr, State.writeI, State.writeR, hr0]
  have hs₁_i31 : s₁.imem 31 = if 0 < N then 1 else 0 := by
    have hlt0 : 2 / Real.sqrt n < 4 * B ↔ 0 < N := by
      simpa using two_div_sqrt_lt_iff B hn 0
    have hval : s₁.imem 31 = if 2 / Real.sqrt n < 4 * B then 1 else 0 := by
      simp only [s₁, bsInit, expExecList, expExecInstr, execInstr, State.writeI, State.writeR, h0]
      simp [hr0, show 2 * B + 2 * B = 4 * B by ring]
    rw [hval]
    by_cases hN : 0 < N
    · simp [hN, hlt0.mpr hN]
    · simp [hN, mt hlt0.mp hN]
  have hInv1 : Inv s₁.rmem s₁.imem := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hs₁_r19, 0, Nat.zero_le N, hs₁_i31, ?_⟩
    · simp [s₁, bsInit, expExecList, expExecInstr, execInstr, State.writeI, State.writeR, h4]
    · simp [s₁, bsInit, expExecList, expExecInstr, execInstr, State.writeI, State.writeR, h5]
    · simp [s₁, bsInit, expExecList, expExecInstr, execInstr, State.writeI, State.writeR, h4, h5]
    · simp [s₁, bsInit, expExecList, expExecInstr, execInstr, State.writeI, State.writeR]
    · simp [s₁, bsInit, expExecList, expExecInstr, execInstr, State.writeI, State.writeR]
    · simp [s₁, bsInit, expExecList, expExecInstr, execInstr, State.writeI, State.writeR]
    · ext <;> simp [hs₁_r1, hs₁_r2]
  have hloop := expWhileNZ_exitsAt_of_variant 31 bsBody Inv variant 13
    (fun st _ hhal hI hnz ↦ by
      rcases hI with ⟨hr10, hr11, hr12, hr13, hr14, hr15, hr19, j, hjN, hi31, hit⟩
      have hj : j < N := by
        by_contra hge
        simp only [hge, ite_false] at hi31
        exact hnz hi31
      let st1 := expExecList bsEval { st with pc := 0, steps := st.steps + 1 }
      have hs1 : ExpExitsAt bsEval { st with pc := 0, steps := st.steps + 1 } 8 st1 :=
        expExitsAt_of_isStraightLine (by simp [bsEval, ExpIsStraightLine]) rfl hhal
      set lo : ℝ := st.rmem 1
      set hi : ℝ := st.rmem 2
      set mid : ℝ := (lo + hi) / 2
      have hst1_16 : st1.rmem 16 = mid := by
        simp [st1, bsEval, expExecList, expExecInstr, State.writeR, hr14, lo, hi, mid]
      let s_a := (st.writeR 16 (st.rmem 1 + st.rmem 2)).writeR 16
        ((st.rmem 1 + st.rmem 2) / st.rmem 14)
      let s_b := s_a.writeR 17 (Real.exp (s_a.rmem 16))
      let s_c := s_b.writeR 18 (s_b.rmem 17 + s_b.rmem 13)
      let s_d := s_c.writeR 17 (s_c.rmem 17 / s_c.rmem 18)
      let s_e := s_d.writeR 17 (s_d.rmem 12 * s_d.rmem 17)
      let s_f := s_e.writeR 17 (s_e.rmem 10 - s_e.rmem 17)
      have hsa16 : s_a.rmem 16 = mid := by simp [s_a, State.writeR, hr14, lo, hi, mid]
      have hsa13 : s_a.rmem 13 = 1 := by simp [s_a, State.writeR, hr13]
      have hsa12 : s_a.rmem 12 = ((nT + nF : ℕ) : ℝ) := by simp [s_a, State.writeR, hr12]
      have hsa10 : s_a.rmem 10 = (nT : ℝ) := by simp [s_a, State.writeR, hr10]
      have hsa15 : s_a.rmem 15 = 0 := by simp [s_a, State.writeR, hr15]
      have hsf17 : s_f.rmem 17 = mpleGradFast nT nF mid := by
        have hsb17 : s_b.rmem 17 = Real.exp mid := by
          change (s_a.writeR 17 (Real.exp (s_a.rmem 16))).rmem 17 = _
          rw [State.writeR_rmem_self, hsa16]
        have hsc18 : s_c.rmem 18 = Real.exp mid + 1 := by
          change (s_b.writeR 18 (s_b.rmem 17 + s_b.rmem 13)).rmem 18 = _
          rw [State.writeR_rmem_self, hsb17, State.writeR_rmem_of_ne _ (by decide), hsa13]
        have hsc17 : s_c.rmem 17 = Real.exp mid := by
          change (s_b.writeR 18 _).rmem 17 = _
          rw [State.writeR_rmem_of_ne _ (by decide), hsb17]
        have hsd17 : s_d.rmem 17 = Real.exp mid / (Real.exp mid + 1) := by
          change (s_c.writeR 17 (s_c.rmem 17 / s_c.rmem 18)).rmem 17 = _
          rw [State.writeR_rmem_self, hsc17, hsc18]
        have hsd12 : s_d.rmem 12 = ((nT + nF : ℕ) : ℝ) := by
          simp only [s_d, s_c, s_b]
          rw [State.writeR_rmem_of_ne _ (by decide), State.writeR_rmem_of_ne _ (by decide),
            State.writeR_rmem_of_ne _ (by decide), hsa12]
        have hse17 : s_e.rmem 17 =
            ((nT + nF : ℕ) : ℝ) * (Real.exp mid / (Real.exp mid + 1)) := by
          change (s_d.writeR 17 (s_d.rmem 12 * s_d.rmem 17)).rmem 17 = _
          rw [State.writeR_rmem_self, hsd12, hsd17]
        have hse10 : s_e.rmem 10 = (nT : ℝ) := by
          simp only [s_e, s_d, s_c, s_b]
          rw [State.writeR_rmem_of_ne _ (by decide), State.writeR_rmem_of_ne _ (by decide),
            State.writeR_rmem_of_ne _ (by decide), State.writeR_rmem_of_ne _ (by decide), hsa10]
        change (s_e.writeR 17 (s_e.rmem 10 - s_e.rmem 17)).rmem 17 = _
        rw [State.writeR_rmem_self, hse10, hse17, mpleGradFast_def]
      have hst1_17 : st1.rmem 17 = mpleGradFast nT nF mid := by
        simpa [st1, bsEval, expExecList, expExecInstr, execInstr, s_f, s_e, s_d, s_c, s_b, s_a]
          using hsf17
      have hst1_32 : st1.imem 32 = if mpleGradFast nT nF mid < 0 then 1 else 0 := by
        have hsf15 : s_f.rmem 15 = 0 := by
          simp only [s_f, s_e, s_d, s_c, s_b]
          rw [State.writeR_rmem_of_ne _ (by decide), State.writeR_rmem_of_ne _ (by decide),
            State.writeR_rmem_of_ne _ (by decide), State.writeR_rmem_of_ne _ (by decide),
            State.writeR_rmem_of_ne _ (by decide), hsa15]
        have hdef : st1.imem 32 = if s_f.rmem 17 < s_f.rmem 15 then 1 else 0 := by
          simp [st1, bsEval, expExecList, expExecInstr, execInstr, State.writeI,
            s_f, s_e, s_d, s_c, s_b, s_a]
        rw [hdef, hsf17, hsf15]
      have hst1_r1 : st1.rmem 1 = lo := by
        simp [st1, bsEval, expExecList, expExecInstr, State.writeI, State.writeR,
          Function.update_of_ne, lo]
      have hst1_r2 : st1.rmem 2 = hi := by
        simp [st1, bsEval, expExecList, expExecInstr, State.writeI, State.writeR,
          Function.update_of_ne, hi]
      have hst1_r10 : st1.rmem 10 = (nT : ℝ) := by
        simp [st1, bsEval, expExecList, expExecInstr, State.writeI, State.writeR,
          Function.update_of_ne, hr10]
      have hst1_r11 : st1.rmem 11 = (nF : ℝ) := by
        simp [st1, bsEval, expExecList, expExecInstr, State.writeI, State.writeR,
          Function.update_of_ne, hr11]
      have hst1_r12 : st1.rmem 12 = ((nT + nF : ℕ) : ℝ) := by
        simp [st1, bsEval, expExecList, expExecInstr, State.writeI, State.writeR,
          Function.update_of_ne, hr12]
      have hst1_r13 : st1.rmem 13 = 1 := by
        simp [st1, bsEval, expExecList, expExecInstr, State.writeI, State.writeR,
          Function.update_of_ne, hr13]
      have hst1_r14 : st1.rmem 14 = 2 := by
        simp [st1, bsEval, expExecList, expExecInstr, State.writeI, State.writeR,
          Function.update_of_ne, hr14]
      have hst1_r15 : st1.rmem 15 = 0 := by
        simp [st1, bsEval, expExecList, expExecInstr, State.writeI, State.writeR,
          Function.update_of_ne, hr15]
      have hst1_r19 : st1.rmem 19 = 2 / Real.sqrt n := by
        simp [st1, bsEval, expExecList, expExecInstr, State.writeI, State.writeR,
          Function.update_of_ne, hr19]
      have hbranch := expIfZero_exitsAt (s := { st1 with pc := 0 }) (cond := 32)
        (pThen := [.base (.rMov 1 16)]) (pElse := [.base (.rMov 2 16)]) rfl hs1.2.2.2
        (fun _ ↦ expExitsAt_of_isStraightLine (by simp [ExpIsStraightLine]) rfl hs1.2.2.2)
        (fun _ ↦ expExitsAt_of_isStraightLine (by simp [ExpIsStraightLine]) rfl hs1.2.2.2)
      rcases hbranch with ⟨tB, st2, hExB, hB_then, hB_else⟩
      have htB_le : tB ≤ 3 := by
        by_cases h32 : st1.imem 32 = 0
        · rw [(hB_then h32).1]; simp
        · rw [(hB_else h32).1]; simp
      let st3 := expExecList bsStep { st2 with pc := 0 }
      have hs3 : ExpExitsAt bsStep { st2 with pc := 0 } 2 st3 :=
        expExitsAt_of_isStraightLine (by simp [bsStep, ExpIsStraightLine]) rfl hExB.2.2.2
      have hEx23 := expSeq_exitsAt (s := { st1 with pc := 0 }) rfl hExB hs3
      have hEx123 := expSeq_exitsAt rfl hs1 hEx23
      have hnext_iter : (Nat.iterate (binarySearchStep nT nF) (j + 1) (-2 * B, 2 * B)) =
          binarySearchStep nT nF (lo, hi) := by
        rw [Function.iterate_succ_apply', ← hit]
      have hst2_eq :
          st2.rmem 10 = (nT : ℝ) ∧ st2.rmem 11 = (nF : ℝ) ∧
          st2.rmem 12 = ((nT + nF : ℕ) : ℝ) ∧
          st2.rmem 13 = 1 ∧ st2.rmem 14 = 2 ∧ st2.rmem 15 = 0 ∧
          st2.rmem 19 = 2 / Real.sqrt n ∧
          (st2.rmem 1, st2.rmem 2) =
            Nat.iterate (binarySearchStep nT nF) (j + 1) (-2 * B, 2 * B) := by
        rw [hnext_iter, binarySearchStep_def]
        dsimp only
        change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
          (st2.rmem 1, st2.rmem 2) =
            if 0 ≤ mpleGradFast nT nF mid then (mid, hi) else (lo, mid)
        by_cases h32 : st1.imem 32 = 0
        · obtain ⟨_, hst2_eq'⟩ := hB_then h32
          have hge : 0 ≤ mpleGradFast nT nF mid := by
            by_contra hlt
            have h1 : st1.imem 32 = 1 := by simp [hst1_32, not_le.mp hlt]
            exact absurd (h1.symm.trans h32) (by decide)
          rw [hst2_eq']
          simp only [hge, ite_true]
          simp [expExecList, expExecInstr, State.writeR,
            hst1_r10, hst1_r11, hst1_r12, hst1_r13, hst1_r14, hst1_r15, hst1_r19, hst1_r2, hst1_16]
        · obtain ⟨_, hst2_eq'⟩ := hB_else h32
          have hlt : ¬ (0 ≤ mpleGradFast nT nF mid) := by
            intro hle
            have h1 : st1.imem 32 = 0 := by simp [hst1_32, not_lt.mpr hle]
            exact absurd h1 h32
          rw [hst2_eq']
          simp only [hlt, ite_false]
          simp [expExecList, expExecInstr, State.writeR,
            hst1_r10, hst1_r11, hst1_r12, hst1_r13, hst1_r14, hst1_r15, hst1_r19, hst1_r1, hst1_16]
      obtain ⟨s2_r10, s2_r11, s2_r12, s2_r13, s2_r14, s2_r15, s2_r19, s2_pair⟩ := hst2_eq
      have hst3_r1 : st3.rmem 1 = st2.rmem 1 := by
        simp [st3, bsStep, expExecList, expExecInstr, execInstr, State.writeI, State.writeR]
      have hst3_r2 : st3.rmem 2 = st2.rmem 2 := by
        simp [st3, bsStep, expExecList, expExecInstr, execInstr, State.writeI, State.writeR]
      have hst3_r19 : st3.rmem 19 = 2 / Real.sqrt n := by
        simp [st3, bsStep, expExecList, expExecInstr, execInstr, State.writeI, State.writeR, s2_r19]
      have hdiff_j : (st.rmem 2 - st.rmem 1) = (4 * B) / (2 : ℝ) ^ j := by
        have hinv := (binarySearchStep_invariant nT nF hB.le j).2.2.2
        have hp1 : st.rmem 1 = (Nat.iterate (binarySearchStep nT nF) j (-2 * B, 2 * B)).1 := by
          rw [← hit]
        have hp2 : st.rmem 2 = (Nat.iterate (binarySearchStep nT nF) j (-2 * B, 2 * B)).2 := by
          rw [← hit]
        rw [hp1, hp2]; exact hinv
      have hdiff_next : (st3.rmem 2 - st3.rmem 1) = (4 * B) / (2 : ℝ) ^ (j + 1) := by
        have hinv := (binarySearchStep_invariant nT nF hB.le (j + 1)).2.2.2
        have hp1 : st3.rmem 1 =
            (Nat.iterate (binarySearchStep nT nF) (j + 1) (-2 * B, 2 * B)).1 := by
          rw [hst3_r1, ← s2_pair]
        have hp2 : st3.rmem 2 =
            (Nat.iterate (binarySearchStep nT nF) (j + 1) (-2 * B, 2 * B)).2 := by
          rw [hst3_r2, ← s2_pair]
        rw [hp1, hp2]; exact hinv
      have hst3_i31 : st3.imem 31 = if j + 1 < N then 1 else 0 := by
        have hlt_j1 := two_div_sqrt_lt_iff B hn (j + 1)
        have hdef : st3.imem 31 = if st2.rmem 19 < st2.rmem 2 - st2.rmem 1 then 1 else 0 := by
          simp [st3, bsStep, expExecList, expExecInstr, execInstr, State.writeI, State.writeR]
        rw [hdef, s2_r19, ← hst3_r2, ← hst3_r1, hdiff_next]
        by_cases h1 : j + 1 < N
        · simp [h1, hlt_j1.mpr h1]
        · simp [h1, mt hlt_j1.mp h1]
      refine ⟨8 + (tB + 2), { st3 with pc := bsBody.length }, hEx123, by omega, ?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hst3_r19, j + 1, hj, hst3_i31, ?_⟩
        · simp [st3, bsStep, expExecList, expExecInstr, execInstr, State.writeI, State.writeR,
            s2_r10]
        · simp [st3, bsStep, expExecList, expExecInstr, execInstr, State.writeI, State.writeR,
            s2_r11]
        · simp [st3, bsStep, expExecList, expExecInstr, execInstr, State.writeI, State.writeR,
            s2_r12]
        · simp [st3, bsStep, expExecList, expExecInstr, execInstr, State.writeI, State.writeR,
            s2_r13]
        · simp [st3, bsStep, expExecList, expExecInstr, execInstr, State.writeI, State.writeR,
            s2_r14]
        · simp [st3, bsStep, expExecList, expExecInstr, execInstr, State.writeI, State.writeR,
            s2_r15]
        · rw [hst3_r1, hst3_r2]; exact s2_pair
      · have hvar_st : variant st.rmem st.imem = N - j := by
          dsimp only [variant]
          rw [hdiff_j, hr19, show ((4 * B) / (2 : ℝ) ^ j) / (2 / Real.sqrt n) =
              (2 * B * Real.sqrt n) / (2 : ℝ) ^ j by field_simp; ring]
          simpa [N, mpleStopSteps_def] using clog_ceil_div_pow_two_eq (2 * B * Real.sqrt n) j
        have hvar_st3 : variant st3.rmem st3.imem = N - (j + 1) := by
          dsimp only [variant]
          rw [hdiff_next, hst3_r19, show ((4 * B) / (2 : ℝ) ^ (j + 1)) / (2 / Real.sqrt n) =
              (2 * B * Real.sqrt n) / (2 : ℝ) ^ (j + 1) by field_simp; ring]
          simpa [N, mpleStopSteps_def] using
            clog_ceil_div_pow_two_eq (2 * B * Real.sqrt n) (j + 1)
        rw [hvar_st, hvar_st3]
        omega)
    (s := { s₁ with pc := 0 }) rfl hs₁.2.2.2 hInv1
  rcases hloop with ⟨tL, s₂, hExL, htL, hInv2, _⟩
  rcases hInv2 with ⟨_, _, _, _, hr14, _, _, j, hjN, hi31, hit⟩
  have hj_eq : j = N := by
    by_contra hne
    have hlt : j < N := Nat.lt_of_le_of_ne hjN hne
    simp [hlt] at hi31; omega
  rw [hj_eq] at hit
  let s₃ := expExecList bsFinish { s₂ with pc := 0 }
  have hs₃ : ExpExitsAt bsFinish { s₂ with pc := 0 } 2 s₃ :=
    expExitsAt_of_isStraightLine (by simp [bsFinish, ExpIsStraightLine]) rfl hExL.2.2.2
  have hEx23 := expSeq_exitsAt rfl hExL hs₃
  have hEx123 := expSeq_exitsAt hs hs₁ hEx23
  refine ⟨13 + (tL + 2), { s₃ with pc := binarySearchExpProg.length }, hEx123, ?_, ?_⟩
  · have hv0 : variant s₁.rmem s₁.imem = N := by
      dsimp only [variant, N]
      rw [hs₁_r2, hs₁_r1, hs₁_r19,
        show (2 * B - -2 * B) / (2 / Real.sqrt n) = 2 * B * Real.sqrt n by field_simp; ring,
        mpleStopSteps_def]
    rw [hv0] at htL
    omega
  · have hpair : s₂.rmem 1 = (Nat.iterate (binarySearchStep nT nF) N (-2 * B, 2 * B)).1 ∧
        s₂.rmem 2 = (Nat.iterate (binarySearchStep nT nF) N (-2 * B, 2 * B)).2 := by
      rw [← hit]
      exact ⟨rfl, rfl⟩
    simp [s₃, bsFinish, expExecList, expExecInstr, execInstr, State.writeR, hr14,
      hpair.1, hpair.2, N]

/-- Exact correctness and parameterized step bound of `mpleAlgoProg`: for any `Φ`, valid
`CList`, satisfying assignment `σ`, `1 ≤ n`, and `0 < B`, starting from `rmem₀ 0 = B` and
`imem₀ = encodeKSATMem Φ CList σ`, `mpleAlgoProg` computes `2 / √n` internally and halts in
`t ≤ 19 * n + CList.length * (15 * k + 13) + 15 * mpleStopSteps B n + 34` steps with
`rmem 0 = binarySearchMPLE Φ B (mpleStopSteps B n) σ`. -/
theorem mpleAlgoProg_correct {n k : ℕ} (hn : 1 ≤ n) (Φ : KSATFormula n k)
    {CList : List (List (Literal n))} (hC : Φ.HasClauseList CList)
    {σ : Fin n → Bool} (hσ : Φ.Satisfies σ) {B : ℝ} (hB : 0 < B)
    {rmem₀ : ℕ → ℝ} (hr0 : rmem₀ 0 = B) :
    let s₀ := State.init rmem₀ (encodeKSATMem Φ CList σ)
    ∃ t ≤ 19 * n + CList.length * (15 * k + 13) + 15 * mpleStopSteps B n + 34,
      expHaltsIn mpleAlgoProg s₀ t ∧
      (expRun mpleAlgoProg t s₀).steps = t ∧
      (expRun mpleAlgoProg t s₀).rmem 0 = binarySearchMPLE Φ B (mpleStopSteps B n) σ := by
  intro s₀
  obtain ⟨t1, s₁, hEx1, ht1, h1_0, h1_4, h1_5, _, h1_rm⟩ :=
    preprocessCore_exitsAt Φ hC hσ (s := s₀) rfl rfl rfl
  have hEx1' : ExpExitsAt (preprocessCore.map ExpInstr.base) s₀ t1 s₁ :=
    expExitsAt_map_base hEx1
  obtain ⟨t2, s₂, hEx2, ht2, hs₂_0⟩ :=
    binarySearchExpProg_exitsAt n (flippableTrueCount Φ σ) (flippableFalseCount Φ σ) hn hB
      (s := { s₁ with pc := 0 }) rfl hEx1.2.2.2 h1_0 h1_4 h1_5 (by simp [h1_rm, s₀, hr0])
  have hEx12 := expSeq_exitsAt rfl hEx1' hEx2
  let tailStart := (preprocessCore.map ExpInstr.base).length + binarySearchExpProg.length
  have hEmb_pre : ExpEmbedsAt mpleAlgoProg 0
      (expSeq (preprocessCore.map ExpInstr.base) binarySearchExpProg) := by
    intro i hi
    have heq : mpleAlgoProg =
        expSeq (expSeq (preprocessCore.map ExpInstr.base) binarySearchExpProg) [.base .halt] := by
      simp only [mpleAlgoProg, expSeq, expShiftTargets, List.map_append, List.map_cons,
        List.map_nil, ExpInstr.shiftTarget, Instr.shiftTarget, List.append_assoc]
    rw [heq]
    exact expEmbedsAt_seq_left _ _ i hi
  have hEx_mid :
      ExpExitsAt (expSeq (preprocessCore.map ExpInstr.base) binarySearchExpProg) s₀ (t1 + t2)
        { s₂ with pc := tailStart } := by
    simpa [tailStart, expSeq_length] using hEx12
  have hs0 : { s₀ with pc := 0 + s₀.pc } = s₀ := by ext <;> simp [s₀]
  have hrun_mid : expRun mpleAlgoProg (t1 + t2) s₀ = { s₂ with pc := tailStart } := by
    have hr := expRun_embedsAt_of_exitsAt hEmb_pre hEx_mid
    rw [hs0] at hr
    simpa [tailStart] using hr
  have hpc_halt : mpleAlgoProg[tailStart]? = some (.base .halt) := by
    simp [mpleAlgoProg, expSeq, expShiftTargets, ExpInstr.shiftTarget, Instr.shiftTarget, tailStart]
  have hrun_succ : expRun mpleAlgoProg (t1 + t2 + 1) s₀ =
      { { s₂ with pc := tailStart } with steps := s₂.steps + 1, halted := true } := by
    rw [expRun_succ', hrun_mid,
      expStep_of_getElem?_some (s := { s₂ with pc := tailStart }) hEx2.2.2.2 hpc_halt]
    simp [expExecInstr, execInstr_halt]
  have hsteps : s₂.steps = t1 + t2 := by
    simpa [s₀] using expSteps_eq_of_exitsAt hEx12
  refine ⟨t1 + t2 + 1, by omega, ?_, ?_, ?_⟩
  · rw [expHaltsIn, hrun_succ]
  · rw [hrun_succ]; dsimp; omega
  · rw [hrun_succ, hs₂_0, binarySearchMPLE_def]

/-- Explicit $O(n + \log(nB))$ step bound for `mpleAlgoProg`: when `1 ≤ k`, `Φ.InClass d`,
`0 < B`, `1 ≤ n`, and `1 ≤ (n : ℝ) * B`, running `mpleAlgoProg` computes the stopping threshold
`2 / √n` internally and halts in `t` steps satisfying
`(t : ℝ) ≤ (19 + 28 * d) * (n : ℝ) + 15 * Real.logb 2 ((n : ℝ) * B) + 79`
and outputs `binarySearchMPLE Φ B (mpleStopSteps B n) σ`. -/
theorem mpleAlgoProg_steps_le_linear_add_logb {n k d : ℕ} (hk : 1 ≤ k)
    (Φ : KSATFormula n k) (hΦ : Φ.InClass d) {CList : List (List (Literal n))}
    (hC : Φ.HasClauseList CList) {σ : Fin n → Bool} (hσ : Φ.Satisfies σ)
    {B : ℝ} (hB : 0 < B) (hn : 1 ≤ n) (hBn : 1 ≤ (n : ℝ) * B)
    {rmem₀ : ℕ → ℝ} (hr0 : rmem₀ 0 = B) :
    let s₀ := State.init rmem₀ (encodeKSATMem Φ CList σ)
    ∃ t : ℕ,
      expHaltsIn mpleAlgoProg s₀ t ∧
      (expRun mpleAlgoProg t s₀).steps = t ∧
      (expRun mpleAlgoProg t s₀).rmem 0 = binarySearchMPLE Φ B (mpleStopSteps B n) σ ∧
      (t : ℝ) ≤ (19 + 28 * (d : ℝ)) * (n : ℝ) + 15 * Real.logb 2 ((n : ℝ) * B) + 79 := by
  intro s₀
  obtain ⟨t, ht, hhalt, hsteps, hout⟩ := mpleAlgoProg_correct hn Φ hC hσ hB hr0
  have hkm : CList.length * k ≤ n * d := by
    rw [KSATFormula.hasClauseList_length hC, mul_comm]
    exact KSATFormula.mul_card_clauses_le hΦ
  have hcl_bound : CList.length * (15 * k + 13) ≤ 28 * d * n := by
    calc CList.length * (15 * k + 13)
      _ ≤ CList.length * (28 * k) := Nat.mul_le_mul_left _ (by omega)
      _ = 28 * (CList.length * k) := by ring
      _ ≤ 28 * (n * d) := Nat.mul_le_mul_left 28 hkm
      _ = 28 * d * n := by ring
  have ht_nat : t ≤ (19 + 28 * d) * n + 15 * mpleStopSteps B n + 34 := by nlinarith
  have ht_real : (t : ℝ) ≤
      (19 + 28 * (d : ℝ)) * (n : ℝ) + 15 * (mpleStopSteps B n : ℝ) + 34 := by
    exact_mod_cast ht_nat
  have hN_log : (mpleStopSteps B n : ℝ) ≤ Real.logb 2 ((n : ℝ) * B) + 3 :=
    mpleStopSteps_le_logb_mul hB.le hn hBn
  refine ⟨t, hhalt, hsteps, hout, ?_⟩
  linarith

/-- Full algorithmic Theorem 1.1 (`thm: algo bound`): combines the formal `ExpRealRAM`
$O(n + \log(nB))$ step bound and exact output equivalence `mpleAlgoProg_steps_le_linear_add_logb`
with the repaired Chebyshev, $O(1/n)$-MSE, and fixed-`ε` Markov statistical guarantees. -/
theorem mpleAlgoProg_thm_algo_bound {k d : ℕ} {B : ℝ} (hB : 0 < B) (hd : 3 ≤ d) (hk : 3 ≤ k)
    (hcond : (d : ℝ) ≤ (1 / (Real.exp 3 * Real.sqrt k)) *
      (1 + Real.exp (-B)) ^ ((k : ℝ) / 2))
    {δ : ℝ} (hδ : 0 < δ) :
    (∃ c > 0, ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ (Φ : KSATFormula n k), Φ.InClass d →
      ∀ (βstar : ℝ), |βstar| ≤ B →
        gibbsEventProb Φ βstar
          {σ | |binarySearchMPLE Φ B (mpleStopSteps B n) σ - βstar| ≤ C / Real.sqrt n} ≥
          1 - δ - Real.exp (-c * n)) ∧
    (∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ (Φ : KSATFormula n k), Φ.InClass d →
      ∀ (βstar : ℝ), |βstar| ≤ B →
        gibbsExpectation Φ βstar
          (fun σ ↦ (binarySearchMPLE Φ B (mpleStopSteps B n) σ - βstar) ^ 2) ≤
          C / (n : ℝ)) ∧
    (∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ (Φ : KSATFormula n k), Φ.InClass d →
      ∀ (βstar : ℝ), |βstar| ≤ B → ∀ {ε : ℝ}, 0 < ε →
        gibbsEventProb Φ βstar
          {σ | |binarySearchMPLE Φ B (mpleStopSteps B n) σ - βstar| ≤ ε} ≥
          1 - C / ((n : ℝ) * ε ^ 2)) ∧
    (∀ {n : ℕ} (_hn : 1 ≤ n) (_hBn : 1 ≤ (n : ℝ) * B)
      (Φ : KSATFormula n k) (_hΦ : Φ.InClass d)
      {CList : List (List (Literal n))} (_hC : Φ.HasClauseList CList)
      {σ : Fin n → Bool} (_hσ : Φ.Satisfies σ) {rmem₀ : ℕ → ℝ} (_hr0 : rmem₀ 0 = B),
      let s₀ := State.init rmem₀ (encodeKSATMem Φ CList σ)
      ∃ t : ℕ,
        expHaltsIn mpleAlgoProg s₀ t ∧
        (expRun mpleAlgoProg t s₀).steps = t ∧
        (expRun mpleAlgoProg t s₀).rmem 0 = binarySearchMPLE Φ B (mpleStopSteps B n) σ ∧
        (t : ℝ) ≤
          (19 + 28 * (d : ℝ)) * (n : ℝ) + 15 * Real.logb 2 ((n : ℝ) * B) + 79) := by
  refine ⟨thm_algo_bound_stop_chebyshev hB hd hk hcond hδ,
    thm_algo_bound_stop_mse hB hd hk hcond,
    thm_algo_bound_stop_eps hB hd hk hcond, ?_⟩
  intro n hn hBn Φ hΦ CList hC σ hσ rmem₀ hr0
  exact mpleAlgoProg_steps_le_linear_add_logb (by omega) Φ hΦ hC hσ hB hn hBn hr0

private lemma cond_64_1_algo :
    ((3 : ℕ) : ℝ) ≤ (1 / (Real.exp 3 * Real.sqrt ((64 : ℕ) : ℝ))) *
      (1 + Real.exp (-1)) ^ (((64 : ℕ) : ℝ) / 2) := by
  have hsqrt : Real.sqrt ((64 : ℕ) : ℝ) = 8 := by
    rw [show ((64 : ℕ) : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hexp3 : Real.exp 3 ≤ (21 : ℝ) := by
    calc Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (2.7182818286 : ℝ) ^ 3 := by
        gcongr
        exact Real.exp_one_lt_d9.le
      _ ≤ 21 := by norm_num
  have hexpm1 : (0.36 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg]
    have h1 : Real.exp 1 ≤ (2.7182818286 : ℝ) := Real.exp_one_lt_d9.le
    calc (0.36 : ℝ) ≤ (2.7182818286 : ℝ)⁻¹ := by norm_num
      _ ≤ (Real.exp 1)⁻¹ := inv_anti₀ (Real.exp_pos 1) h1
  have hpow : (504 : ℝ) ≤ (1 + Real.exp (-1)) ^ (((64 : ℕ) : ℝ) / 2) := by
    have hrpow : (((64 : ℕ) : ℝ) / 2) = ((32 : ℕ) : ℝ) := by norm_num
    rw [hrpow, Real.rpow_natCast]
    calc (504 : ℝ) ≤ (1.36 : ℝ) ^ 32 := by norm_num
      _ ≤ (1 + Real.exp (-1)) ^ 32 := by gcongr; linarith
  rw [hsqrt]
  calc ((3 : ℕ) : ℝ) = 3 := by norm_num
    _ ≤ (1 / (21 * 8)) * 504 := by norm_num
    _ ≤ (1 / (Real.exp 3 * 8)) * (1 + Real.exp (-1)) ^ (((64 : ℕ) : ℝ) / 2) := by
      gcongr

/-- Joint non-vacuity witness showing all hypotheses of `mpleAlgoProg_thm_algo_bound` are
simultaneously satisfied on an explicit parameter tuple and encoded input state. -/
theorem mpleAlgoProg_nonvacuous :
    ∃ (B : ℝ) (k d n : ℕ) (Φ : KSATFormula n k) (CList : List (List (Literal n)))
      (σ : Fin n → Bool) (βstar : ℝ),
      0 < B ∧ 3 ≤ d ∧ 3 ≤ k ∧ 1 ≤ n ∧ 1 ≤ (n : ℝ) * B ∧
      Φ.InClass d ∧ Φ.HasClauseList CList ∧ Φ.Satisfies σ ∧ |βstar| ≤ B ∧
      (d : ℝ) ≤ (1 / (Real.exp 3 * Real.sqrt k)) * (1 + Real.exp (-B)) ^ ((k : ℝ) / 2) := by
  obtain ⟨CList, hCList⟩ := (KSATFormula.emptyFormula 64 64).exists_hasClauseList
  refine ⟨1, 64, 3, 64, KSATFormula.emptyFormula 64 64, CList, fun _ ↦ true, 1,
    by norm_num, by omega, by omega, by omega, by norm_num,
    KSATFormula.emptyFormula_inClass 64 64 3, hCList, KSATFormula.satisfies_emptyFormula _,
    by norm_num, cond_64_1_algo⟩

end Algorithm

end Papers.arxiv_2502_07135
