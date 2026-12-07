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

public import Papers.arxiv_2502_12939.ModelCheckingExtEval
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fixed-Sentence Polynomial-Space Evaluation of `FO_K(O, PolySpaceArb)` (`ModelCheckingExt`)

This module proves Repairs 1 and 2 to Section 3 Corollary 1 (`main.tex:1245-1248`) of
`arXiv:2502.12939`:

* `fixedExtSentenceProg`: end-to-end `K`-TM program discovering the unique domain size `m` from
  `|xs| = encLength τ m`, evaluating `φ`, and outputting `[⟦φ⟧_{π, ρ}]` in polynomial space.
* `fok_polySpaceBuiltIn_bssPolySpaceComputable` (**Repair 2**): every function in
  `InFOKOnVocab K bo τ O (PolySpaceArb K bo)` (for any relational vocabulary `τ`) agrees on every
  encoded `K`-interpretation `encodeInterpFin τ π` with a `BSS_K` polynomial-space computable
  function.
* `fok_polySpaceBuiltIn_bssPolySpaceComputable_of_zero_off`: total `BSS_K` polynomial-space
  computability on all of `K^*` when every symbol in `τ` has positive arity and `f` vanishes off
  valid encoding lengths.
* `fok_empty_builtIn_bssPolySpaceComputable` (**Repair 1**): specialization to `F = ∅`
  (`FO_K(O)` without built-in relations).
-/

public section

namespace Papers.arxiv_2502_12939

universe u

section FixedSentenceMachine

variable {K : Type u} [CommSemiring K] {bo : BranchOrder K}

/-- Top-level `KTMProg` for a fixed `FO(O, PolySpaceArb)` sentence `φ` on nonempty vocabulary `τ`:
handles `xs = []` via constant `c₀`, otherwise discovers `m` with `encLength τ m = xs.length`,
evaluates `φ` into `rVal 0`, and outputs `[⟦φ⟧_{π, ρ}]` (or `[0]` if `|xs|` is not a valid
encoding length). -/
def fixedExtSentenceProg {τ σ : RelVocab} {O : Set RelOp}
    (subM : Fin σ.numRels × Bool → KTuringMachine K bo)
    (hO : bo.AllowsSet O) (φ : FOExtFormula τ σ O) (c₀ : K) :
    ExtProg σ subM φ.regDepth :=
  let evalBody : ExtProg σ subM φ.regDepth :=
    evalExtProg τ hO φ [] 0 (by omega)
  KTMProg.iteCell rDef (extIsSym .blank)
    (KTMProg.writeConst rDef c₀ .stay)
    ((KTMProg.move rDef .right).seq <|
     (KTMProg.move rDef .right).seq <|
     (KTMProg.writeSym rDef .cell0 .left).seq <|
     (KTMProg.move rDef .left).seq <|
     (KTMProg.scanRight rDef (extIsSym .blank)).seq <|
     (KTMProg.writeSym rDef .inputEnd .left).seq <|
     (KTMProg.writeSym rDef .uOne .left).seq <|
     (KTMProg.writeSym rDef .workEnd .stay).seq <|
     ((computeEncLengthProg τ 0).seq (compareScratchWithN.seq (KTMProg.move rDef .left))).seq <|
     (KTMProg.whileCell rDef (extIsSym .uMark2) <|
       (KTMProg.writeSym rDef .blank .right).seq <|
       incLastSlot.seq <|
       (computeEncLengthProg τ 0).seq <|
       compareScratchWithN.seq <|
       KTMProg.move rDef .left).seq <|
     KTMProg.iteCell rDef (extIsSym .uMark)
       ((KTMProg.writeSym rDef .blank .right).seq <|
        evalBody.seq <|
        (KTMProg.scanLeft rDef (extIsSym .cell0)).seq <|
        (KTMProg.move rDef .left).seq <|
        (KTMProg.restoreFromReg rDef (rVal 0 φ.regDepth_pos) .left).seq <|
        KTMProg.writeSym rDef .blank .right)
       ((KTMProg.scanLeft rDef (extIsSym .cell0)).seq <|
        (KTMProg.move rDef .left).seq <|
        (KTMProg.writeConst rDef 0 .left).seq <|
        KTMProg.writeSym rDef .blank .right))

private theorem encLength_ge_two_mul {τ : RelVocab} (hτ : 0 < τ.numRels) (m : ℕ) :
    2 * m ≤ encLength τ m := by
  rw [encLength_eq_sum]
  let R₀ : Fin τ.numRels := ⟨0, hτ⟩
  have h1 : m ^ max (τ.arity R₀) 1 * 2 ≤ ∑ R : Fin τ.numRels, m ^ max (τ.arity R) 1 * 2 :=
    Finset.single_le_sum (f := fun R => m ^ max (τ.arity R) 1 * 2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ R₀)
  have h2 : m ≤ m ^ max (τ.arity R₀) 1 := by
    cases m with
    | zero => omega
    | succ m' =>
      calc m' + 1 = (m' + 1) ^ 1 := (pow_one _).symm
        _ ≤ (m' + 1) ^ max (τ.arity R₀) 1 := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  omega

private theorem encLength_mono_nat (τ : RelVocab) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    encLength τ m₁ ≤ encLength τ m₂ := by
  rw [encLength_eq_sum, encLength_eq_sum]
  exact Finset.sum_le_sum fun R _ =>
    Nat.mul_le_mul_right 2 (Nat.pow_le_pow_left h _)

private theorem encLength_strictMono_pos {τ : RelVocab} (hτ : 0 < τ.numRels)
    {m₁ m₂ : ℕ} (h : m₁ < m₂) : encLength τ m₁ < encLength τ m₂ := by
  rw [encLength_eq_sum, encLength_eq_sum]
  refine Finset.sum_lt_sum (fun R _ => Nat.mul_le_mul_right 2 (Nat.pow_le_pow_left (le_of_lt h) _))
    ⟨⟨0, hτ⟩, Finset.mem_univ _, ?_⟩
  have hpow : m₁ ^ max (τ.arity ⟨0, hτ⟩) 1 < m₂ ^ max (τ.arity ⟨0, hτ⟩) 1 :=
    Nat.pow_lt_pow_left h (by omega)
  omega

private theorem encLength_polyBounded (τ : RelVocab) :
    Cslib.PolynomiallyBounded (fun n => encLength τ n) := by
  have hfin : ∀ (l : List (Fin τ.numRels)),
      Cslib.PolynomiallyBounded (fun n => (l.map fun R => n ^ max (τ.arity R) 1 * 2).sum) := by
    intro l
    induction l with
    | nil => simp only [List.map_nil, List.sum_nil]; fun_prop
    | cons R tl ih =>
      simp only [List.map_cons, List.sum_cons]
      have hpow : Cslib.PolynomiallyBounded (fun n : ℕ => n ^ max (τ.arity R) 1 * 2) := by
        have hp : Cslib.PolynomiallyBounded (fun n : ℕ => n ^ max (τ.arity R) 1) := by
          clear ih
          induction (max (τ.arity R) 1) with
          | zero => simp only [pow_zero]; fun_prop
          | succ k ihk =>
            simp only [pow_succ]
            exact ihk.mul (by fun_prop)
        exact hp.mul (by fun_prop)
      exact hpow.add ih
  have hEq : (fun n => encLength τ n) =
      fun n => ((List.finRange τ.numRels).map fun R => n ^ max (τ.arity R) 1 * 2).sum := by
    funext n
    rw [encLength_eq_sum, Fin.sum_univ_def]
  rw [hEq]
  exact hfin (List.finRange τ.numRels)

private theorem exists_polyBound_max_fin {ι : Type} [Finite ι] (f : ι → ℕ → ℕ)
    (hf : ∀ i, Cslib.PolynomiallyBounded (f i)) :
    ∃ g : ℕ → ℕ, Cslib.PolynomiallyBounded g ∧ Monotone g ∧ ∀ i n, f i n ≤ g n := by
  obtain ⟨_⟩ := nonempty_fintype ι
  have hsum : Cslib.PolynomiallyBounded (fun n => ∑ i : ι, f i n) := by
    have haux : ∀ (s : Finset ι), Cslib.PolynomiallyBounded (fun n => ∑ i ∈ s, f i n) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; fun_prop
      | insert a s ha ih =>
        have hEq : (fun n => ∑ i ∈ insert a s, f i n) = fun n => f a n + ∑ i ∈ s, f i n := by
          funext n; rw [Finset.sum_insert ha]
        rw [hEq]
        exact (hf a).add ih
    exact haux Finset.univ
  obtain ⟨c, d, hcd⟩ := Cslib.polynomiallyBounded_iff_le.mp hsum
  refine ⟨fun n => c * (n + 1) ^ d, ?_, ?_, fun i n => ?_⟩
  · have hpow : Cslib.PolynomiallyBounded (fun n : ℕ => (n + 1) ^ d) := by
      clear hcd
      induction d with
      | zero => simp only [pow_zero]; fun_prop
      | succ k ihk =>
        simp only [pow_succ]
        exact ihk.mul ((by fun_prop : Cslib.PolynomiallyBounded (fun n : ℕ => n)).add (by fun_prop))
    exact (by fun_prop : Cslib.PolynomiallyBounded (fun _ => c)).mul hpow
  · intro a b hab
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)
  · have h1 : f i n ≤ ∑ j : ι, f j n :=
      Finset.single_le_sum (f := fun j => f j n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact h1.trans (hcd n)

/-- Total polynomial-space execution theorem for `fixedExtSentenceProg` on ALL inputs `xs : List K`.
-/
theorem fixedExtSentenceProg_total {τ σ : RelVocab} {O : Set RelOp}
    (hτ : 0 < τ.numRels) (hO : bo.AllowsSet O)
    (ρ : BuiltInInterp σ K) (subM : Fin σ.numRels × Bool → KTuringMachine K bo)
    (subS : ℕ → ℕ) (hSubMono : Monotone subS)
    (hSub : ∀ (p : Fin σ.numRels × Bool) (m : ℕ) (a : Fin (σ.arity p.1) → Fin m),
      ∃ t : ℕ, (subM p).HaltsWith (encodeArbInput K m a) [ρ m ⟨p.1, p.2, a⟩] t ∧
        (subM p).spaceUsed (encodeArbInput K m a) t ≤ subS m)
    (φ : FOExtFormula τ σ O) (c₀ : K)
    (xs : List K) :
    let P := fixedExtSentenceProg (K := K) (bo := bo) subM hO φ c₀
    let M := P.toMachine rDef
    let N := xs.length
    let S := 3 * N + evalExtHiBound τ φ N (subS N) + 20
    (∀ (m : ℕ) (π : KInterp τ (Fin m) K), xs = encodeInterpFin τ π →
      (m = 0 → φ.evalSentence bo π ρ = c₀) →
      ∃ t : ℕ, M.HaltsWith xs [φ.evalSentence bo π ρ] t ∧ M.spaceUsed xs t ≤ S) ∧
    ((∀ (m : ℕ), xs.length ≠ encLength τ m) →
      ∃ t : ℕ, M.HaltsWith xs [0] t ∧ M.spaceUsed xs t ≤ S) := by
  dsimp only
  set P := fixedExtSentenceProg (K := K) (bo := bo) subM hO φ c₀
  set M := P.toMachine rDef
  set N := xs.length
  set S := 3 * N + evalExtHiBound τ φ N (subS N) + 20
  set Tin : ℤ → ExtSym σ subM ⊕ K := M.inputTape xs
  set regs0 : ExtReg σ subM φ.regDepth → K := fun _ => 0
  have hTin_le0 : ∀ i : ℤ, i ≤ 0 → Tin i = .inl .blank := fun i hi =>
    M.inputTape_apply_le_zero xs hi
  have hTin_xs : ∀ k : ℕ, (hk : k < N) → Tin (1 + (k : ℤ)) = .inr (xs[k]'hk) := fun k hk => by
    have h : Tin ((k : ℤ) + 1) = .inr (xs[k]'hk) := M.inputTape_apply_pos xs hk
    simpa [add_comm] using h
  have hTin_gt : ∀ i : ℤ, (N : ℤ) < i → Tin i = .inl .blank := fun i hi =>
    M.inputTape_apply_gt xs hi
  cases hxsNil : xs with
  | nil =>
    have hAt1 : Tin 1 = .inl .blank := hTin_gt 1 (by simp [N, hxsNil])
    have hW := KTMProg.runs_writeConst (K := K) (bo := bo) (Γ := ExtSym σ subM) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := φ.regDepth)) c₀ .stay regs0 Tin 1
    simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hW
    let elseP : ExtProg σ subM φ.regDepth :=
      (KTMProg.move rDef .right).seq <|
      (KTMProg.move rDef .right).seq <|
      (KTMProg.writeSym rDef .cell0 .left).seq <|
      (KTMProg.move rDef .left).seq <|
      (KTMProg.scanRight rDef (extIsSym .blank)).seq <|
      (KTMProg.writeSym rDef .inputEnd .left).seq <|
      (KTMProg.writeSym rDef .uOne .left).seq <|
      (KTMProg.writeSym rDef .workEnd .stay).seq <|
      ((computeEncLengthProg τ 0).seq (compareScratchWithN.seq (KTMProg.move rDef .left))).seq <|
      (KTMProg.whileCell rDef (extIsSym .uMark2) <|
        (KTMProg.writeSym rDef .blank .right).seq <|
        incLastSlot.seq <|
        (computeEncLengthProg τ 0).seq <|
        compareScratchWithN.seq <|
        KTMProg.move rDef .left).seq <|
      KTMProg.iteCell rDef (extIsSym .uMark)
        ((KTMProg.writeSym rDef .blank .right).seq <|
         (evalExtProg τ hO φ [] 0 (by omega)).seq <|
         (KTMProg.scanLeft rDef (extIsSym .cell0)).seq <|
         (KTMProg.move rDef .left).seq <|
         (KTMProg.restoreFromReg rDef (rVal 0 φ.regDepth_pos) .left).seq <|
         KTMProg.writeSym rDef .blank .right)
        ((KTMProg.scanLeft rDef (extIsSym .cell0)).seq <|
         (KTMProg.move rDef .left).seq <|
         (KTMProg.writeConst rDef 0 .left).seq <|
         KTMProg.writeSym rDef .blank .right)
    have hNilRun : P.Runs regs0 Tin 1 regs0 (Function.update Tin 1 (.inr c₀)) 1 1 1 2 := by
      dsimp only [P, fixedExtSentenceProg]
      simpa only [min_self, max_self] using
        KTMProg.runs_iteCell_true (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := φ.regDepth)) (extIsSym .blank)
          (KTMProg.writeConst rDef c₀ .stay) elseP (by rw [hAt1]; simp) hW
    obtain ⟨hHalt, hSp⟩ := P.toMachine_halts_and_space rDef xs [c₀] hNilRun
      (fun k hk => by
        have hk0 : k = 0 := by simp at hk; omega
        subst hk0; simp)
      (by
        simp only [List.length_singleton, Nat.cast_one]
        rw [Function.update_of_ne (by omega)]
        exact hTin_gt 2 (by simp [N, hxsNil]))
    refine ⟨fun m π hEnc hm0 => ?_, fun hNo => ?_⟩
    · have hmZero : m = 0 := by
        by_contra hne
        have hlen := congrArg List.length hEnc
        simp only [List.length_nil, encodeInterpFin_length] at hlen
        have := encLength_ge_two_mul hτ m
        omega
      rw [hm0 hmZero]
      rw [hxsNil] at hHalt hSp
      exact ⟨_, hHalt, hSp.trans (by
        simp only [List.length_singleton, Nat.cast_one, List.length_nil, Nat.cast_zero]
        dsimp only [S]; omega)⟩
    · exact False.elim (hNo 0 (by simp [N, hxsNil, encLength_eq_sum]))
  | cons x₀ xs' =>
    rw [← hxsNil]
    have hNpos : 1 ≤ N := by simp [N, hxsNil]
    have hAt1 : Tin 1 = .inr x₀ := by
      have h0 := hTin_xs 0 (by omega)
      simpa [hxsNil] using h0
    set hi : ℤ := ((3 * N + evalExtHiBound τ φ N (subS N) + 10 : ℕ) : ℤ)
    have hhiGe : (N : ℤ) + 4 ≤ hi := by dsimp only [hi, evalExtHiBound_eq]; omega
    -- Step 1: set up `ExtTape xs 1 [] TBase` with `wEnd = N + 3`.
    have hm1 := (KTMProg.runs_move (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := φ.regDepth)) .right regs0 Tin 1).mono_band
      (lo' := -1) (hi' := hi) (by simp) (by simp; omega)
    simp only [KTMShift.delta_right, show (1 : ℤ) + -1 = 0 by omega] at hm1
    have hm2 := (KTMProg.runs_move (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := φ.regDepth)) .right regs0 Tin 0).mono_band
      (lo' := -1) (hi' := hi) (by simp) (by simp; omega)
    simp only [KTMShift.delta_right, show (0 : ℤ) + -1 = -1 by omega] at hm2
    set TC0 := Function.update Tin (-1) (.inl .cell0)
    have hwC0 := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := φ.regDepth)) .cell0 .left regs0 Tin (-1)).mono_band
      (lo' := -1) (hi' := hi) (by simp) (by simp; omega)
    simp only [KTMShift.delta_left, show (-1 : ℤ) + 1 = 0 by omega] at hwC0
    have hm3 := (KTMProg.runs_move (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := φ.regDepth)) .left regs0 TC0 0).mono_band
      (lo' := -1) (hi' := hi) (by simp) (by simp; omega)
    simp only [KTMShift.delta_left, zero_add] at hm3
    have hScB : (KTMProg.scanRight (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := φ.regDepth)) (extIsSym .blank)).Runs
        regs0 TC0 1 regs0 TC0 ((N : ℤ) + 1) (-1) hi (N + 1) := by
      have hsc := KTMProg.runs_scanRight (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := φ.regDepth)) (extIsSym .blank) regs0 TC0 1 N
        (fun j hj => by
          dsimp only [TC0]; rw [Function.update_of_ne (by omega), hTin_xs j hj]; rfl)
        (by
          dsimp only [TC0]; rw [Function.update_of_ne (by omega), hTin_gt _ (by omega)]
          simp)
      rw [show (1 : ℤ) + (N : ℤ) = (N : ℤ) + 1 by omega] at hsc
      exact hsc.mono_band (by omega) (by omega)
    set TC1 := Function.update TC0 ((N : ℤ) + 1) (.inl .inputEnd)
    set TC2 := Function.update TC1 ((N : ℤ) + 2) (.inl .uOne)
    set TBase := Function.update TC2 ((N : ℤ) + 3) (.inl .workEnd)
    have hwIn := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := φ.regDepth)) .inputEnd .left regs0 TC0
      ((N : ℤ) + 1)).mono_band (lo' := -1) (hi' := hi) (by simp; omega) (by simp; omega)
    simp only [KTMShift.delta_left, show (N : ℤ) + 1 + 1 = (N : ℤ) + 2 by omega] at hwIn
    have hwU1 := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := φ.regDepth)) .uOne .left regs0 TC1
      ((N : ℤ) + 2)).mono_band (lo' := -1) (hi' := hi) (by simp; omega) (by simp; omega)
    simp only [KTMShift.delta_left, show (N : ℤ) + 2 + 1 = (N : ℤ) + 3 by omega] at hwU1
    have hwWE := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := φ.regDepth)) .workEnd .stay regs0 TC2
      ((N : ℤ) + 3)).mono_band (lo' := -1) (hi' := hi) (by simp; omega) (by simp; omega)
    simp only [KTMShift.delta_stay, add_zero] at hwWE
    have hTBase : ExtTape xs 1 [] TBase :=
      { hN := hNpos
        hm := le_refl 1
        hlt_neg1 := fun i hi' => by
          dsimp only [TBase, TC2, TC1, TC0]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hTin_le0 i (by omega)
        hat_neg1 := by
          dsimp only [TBase, TC2, TC1, TC0]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_self]
        hat_zero := by
          dsimp only [TBase, TC2, TC1, TC0]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hTin_le0 0 (le_refl 0)
        hxs := fun k hk => by
          dsimp only [TBase, TC2, TC1, TC0]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hTin_xs k hk
        hat_inEnd := by
          dsimp only [TBase, TC2, TC1]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_self]
        hslots := fun k hk => by
          have hk0 : k = 0 := by simp [slotsList_eq] at hk; omega
          subst hk0
          dsimp only [TBase, TC2]
          rw [Nat.cast_zero, add_zero, Function.update_of_ne (by omega), Function.update_self]
          simp [slotsList_eq]
        hat_wEnd := by
          have hw : extWEnd (σ := σ) (subM := subM) xs 1 [] = (N : ℤ) + 3 := by
            simp [extWEnd_eq, slotsList_eq, N]; omega
          rw [hw]; exact Function.update_self _ _ _
        hgt_wEnd := fun i hi' => by
          have hw : extWEnd (σ := σ) (subM := subM) xs 1 [] = (N : ℤ) + 3 := by
            simp [extWEnd_eq, slotsList_eq, N]; omega
          rw [hw] at hi'
          dsimp only [TBase, TC2, TC1, TC0]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hTin_gt i (by omega) }
    have hwBase : extWEnd (σ := σ) (subM := subM) xs 1 [] = (N : ℤ) + 3 := by
      simp [extWEnd_eq, slotsList_eq, N]; omega
    -- Find smallest `mStar ≥ 1` with `N ≤ encLength τ mStar` (`mStar ≤ N`).
    have hExM : ∃ m : ℕ, 1 ≤ m ∧ N ≤ encLength τ m :=
      ⟨N, hNpos, by have := encLength_ge_two_mul hτ N; omega⟩
    classical
    set mStar := Nat.find hExM
    have hmStar_spec := Nat.find_spec hExM
    have hmStar_ge1 : 1 ≤ mStar := hmStar_spec.1
    have hmStar_geN : N ≤ encLength τ mStar := hmStar_spec.2
    have hmStar_leN : mStar ≤ N :=
      Nat.find_min' hExM ⟨hNpos, by have := encLength_ge_two_mul hτ N; omega⟩
    have hmStar_min : ∀ m : ℕ, 1 ≤ m → m < mStar → encLength τ m < N := fun m hm1 hlt => by
      by_contra hge; exact Nat.find_min hExM hlt ⟨hm1, by omega⟩
    -- Helper: run `computeEncLengthProg τ 0; compareScratchWithN; move .left` for any `1 ≤ m ≤ N`.
    have hProbe (m : ℕ) (hm1 : 1 ≤ m) (hmN : m ≤ N) (r : ExtReg σ subM φ.regDepth → K)
        (Tm : ℤ → ExtSym σ subM ⊕ K) (hTm : ExtTape xs m [] Tm) :
        let wM := extWEnd (σ := σ) (subM := subM) xs m []
        let res : ExtSym σ subM :=
          if encLength τ m < N then .uMark2 else if encLength τ m = N then .uMark else .sep
        ∃ (r' : ExtReg σ subM φ.regDepth → K) (t : ℕ),
          ((computeEncLengthProg (σ := σ) (subM := subM) (D := φ.regDepth) τ 0).seq <|
           compareScratchWithN.seq <| KTMProg.move rDef .left).Runs
            r Tm wM r' (Function.update Tm (wM + 1) (.inl res)) (wM + 1) (-1) hi t := by
      dsimp only
      set wM := extWEnd (σ := σ) (subM := subM) xs m []
      have hwM : wM = (N : ℤ) + 2 + (m : ℤ) := by simp [wM, extWEnd_eq, slotsList_eq, N]
      have hEncLe : encLength τ m ≤ encLength τ N := encLength_mono_nat τ hmN
      obtain ⟨tE, hE⟩ := runs_computeEncLengthProg (D := φ.regDepth) hTm r τ
      simp only [List.length_nil] at hE
      have hE' := hE.mono_band (lo' := -1) (hi' := hi) (by omega)
        (by dsimp only [hi, evalExtHiBound_eq]; omega)
      obtain ⟨r', tC, _, hC⟩ := runs_compareScratchWithN (D := φ.regDepth) hTm r (encLength τ m)
      have hC' := hC.mono_band (lo' := -1) (hi' := hi) (le_refl _)
        (by dsimp only [hi, evalExtHiBound_eq]; omega)
      have hMv := (KTMProg.runs_move (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := φ.regDepth)) .left r'
        (Function.update Tm (wM + 1) (.inl (if encLength τ m < N then .uMark2
          else if encLength τ m = N then .uMark else .sep))) wM).mono_band
        (lo' := -1) (hi' := hi) (by dsimp only [KTMShift.delta_left]; omega)
        (by dsimp only [hi, evalExtHiBound_eq, KTMShift.delta_left]; omega)
      simp only [KTMShift.delta_left] at hMv
      exact ⟨r', _, hE'.seq (hC'.seq hMv)⟩
    obtain ⟨rP1, tP1, hP1⟩ := hProbe 1 (le_refl 1) hNpos regs0 TBase hTBase
    -- Discovery loop from `m = 1` up to `mStar`.
    have hDiscLoop : ∀ rem m : ℕ, 1 ≤ m → m + rem = mStar →
        ∀ (r : ExtReg σ subM φ.regDepth → K) (Tm : ℤ → ExtSym σ subM ⊕ K),
          ExtTape xs m [] Tm →
          let wM := extWEnd (σ := σ) (subM := subM) xs m []
          let res : ExtSym σ subM :=
            if encLength τ m < N then .uMark2 else if encLength τ m = N then .uMark else .sep
          ∃ (rF : ExtReg σ subM φ.regDepth → K) (TF : ℤ → ExtSym σ subM ⊕ K) (t : ℕ),
            ExtTape xs mStar [] TF ∧
            (KTMProg.whileCell (K := K) (bo := bo) (blank := .blank)
              (rDef (σ := σ) (subM := subM) (D := φ.regDepth)) (extIsSym .uMark2)
              ((KTMProg.writeSym rDef .blank .right).seq <|
               incLastSlot.seq <|
               (computeEncLengthProg τ 0).seq <|
               compareScratchWithN.seq <|
               KTMProg.move rDef .left)).Runs
              r (Function.update Tm (wM + 1) (.inl res)) (wM + 1)
              rF (Function.update TF (extWEnd (σ := σ) (subM := subM) xs mStar [] + 1)
                (.inl (if encLength τ mStar = N then .uMark else .sep)))
              (extWEnd (σ := σ) (subM := subM) xs mStar [] + 1) (-1) hi t := by
      intro rem
      induction rem with
      | zero =>
        intro m hm1 hmm r Tm hTm
        have hmeq : m = mStar := by omega
        subst hmeq
        dsimp only
        have hNotLt : ¬ encLength τ mStar < N := by omega
        simp only [hNotLt, ↓reduceIte]
        set wM := extWEnd (σ := σ) (subM := subM) xs mStar []
        have hwM : wM = (N : ℤ) + 2 + (mStar : ℤ) := by simp [wM, extWEnd_eq, slotsList_eq, N]
        exact ⟨r, Tm, 1, hTm,
          (KTMProg.runs_whileCell_stop (K := K) (bo := bo) (blank := .blank)
            (rDef (σ := σ) (subM := subM) (D := φ.regDepth)) (extIsSym .uMark2) _ r
            (Function.update Tm (wM + 1) (.inl (if encLength τ mStar = N then .uMark else .sep)))
            (wM + 1) (by rw [Function.update_self]; split_ifs <;> simp)).mono_band
            (lo' := -1) (hi' := hi) (by omega) (by dsimp only [hi, evalExtHiBound_eq]; omega)⟩
      | succ rem ih =>
        intro m hm1 hmm r Tm hTm
        dsimp only
        have hlt : encLength τ m < N := hmStar_min m hm1 (by omega)
        simp only [hlt, ↓reduceIte]
        set wM := extWEnd (σ := σ) (subM := subM) xs m []
        have hwM : wM = (N : ℤ) + 2 + (m : ℤ) := by simp [wM, extWEnd_eq, slotsList_eq, N]
        have hRest : Function.update (Function.update Tm (wM + 1) (.inl .uMark2)) (wM + 1)
            (.inl .blank) = Tm := by
          funext i; by_cases hi' : i = wM + 1
          · subst hi'; rw [Function.update_self, hTm.hgt_wEnd _ (by omega)]
          · rw [Function.update_of_ne hi', Function.update_of_ne hi']
        have hb1 := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := φ.regDepth)) .blank .right r
          (Function.update Tm (wM + 1) (.inl .uMark2)) (wM + 1)).mono_band
          (lo' := -1) (hi' := hi) (by dsimp only [KTMShift.delta_right]; omega)
          (by dsimp only [hi, evalExtHiBound_eq, KTMShift.delta_right]; omega)
        simp only [KTMShift.delta_right, hRest, show wM + 1 + -1 = wM by omega] at hb1
        obtain ⟨Tm1, hTm1, hInc⟩ := runs_incSlotZero (D := φ.regDepth) hTm r
        have hwM1 : extWEnd (σ := σ) (subM := subM) xs (m + 1) [] = wM + 1 := by
          simp [wM, extWEnd_eq, slotsList_eq]; omega
        have hInc' := hInc.mono_band (lo' := -1) (hi' := hi) (by omega)
          (by dsimp only [hi, evalExtHiBound_eq]; omega)
        obtain ⟨r1, tP, hP⟩ := hProbe (m + 1) (by omega) (by omega) r Tm1 hTm1
        rw [hwM1] at hP
        obtain ⟨rF, TF, tR, hTF, hR⟩ := ih (m + 1) (by omega) (by omega) r1 Tm1 hTm1
        rw [hwM1] at hR
        exact ⟨rF, TF, _, hTF,
          (KTMProg.runs_whileCell_step (K := K) (bo := bo) (blank := .blank)
            (rDef (σ := σ) (subM := subM) (D := φ.regDepth)) (extIsSym .uMark2) _
            (by rw [Function.update_self]; simp)
            (hb1.seq (hInc'.seq hP)) hR).mono_band
            (lo' := -1) (hi' := hi) (by omega)
            (by dsimp only [hi, evalExtHiBound_eq]; omega)⟩
    obtain ⟨rDisc, TDisc, tDisc, hTDisc, hRunDisc⟩ :=
      hDiscLoop (mStar - 1) 1 (le_refl 1) (by omega) rP1 TBase hTBase
    set wStar := extWEnd (σ := σ) (subM := subM) xs mStar []
    have hwStar : wStar = (N : ℤ) + 2 + (mStar : ℤ) := by simp [wStar, extWEnd_eq, slotsList_eq, N]
    -- Define the two branch programs explicitly for `iteCell` type inference.
    set thenMark : ExtProg σ subM φ.regDepth :=
      (KTMProg.writeSym rDef .blank .right).seq <|
      (evalExtProg τ hO φ [] 0 (by omega)).seq <|
      (KTMProg.scanLeft rDef (extIsSym .cell0)).seq <|
      (KTMProg.move rDef .left).seq <|
      (KTMProg.restoreFromReg rDef (rVal 0 φ.regDepth_pos) .left).seq <|
      KTMProg.writeSym rDef .blank .right
    set elseMark : ExtProg σ subM φ.regDepth :=
      (KTMProg.scanLeft rDef (extIsSym .cell0)).seq <|
      (KTMProg.move rDef .left).seq <|
      (KTMProg.writeConst rDef 0 .left).seq <|
      KTMProg.writeSym rDef .blank .right
    have hChain {rEnd : ExtReg σ subM φ.regDepth → K} {TEnd : ℤ → ExtSym σ subM ⊕ K}
        {hEnd : ℤ} {tTail : ℕ}
        (hTail : (KTMProg.iteCell rDef (extIsSym .uMark) thenMark elseMark).Runs
          rDisc (Function.update TDisc (wStar + 1)
            (.inl (if encLength τ mStar = N then .uMark else .sep)))
          (wStar + 1) rEnd TEnd hEnd (-1) hi tTail) :
        ∃ t : ℕ, P.Runs regs0 Tin 1 rEnd TEnd hEnd (-1) hi t :=
      ⟨_, (KTMProg.runs_iteCell_false (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := φ.regDepth)) (extIsSym .blank)
        (KTMProg.writeConst rDef c₀ .stay) _ (by rw [hAt1]; rfl)
        (hm1.seq (hm2.seq (hwC0.seq (hm3.seq (hScB.seq (hwIn.seq (hwU1.seq (hwWE.seq
          (by rw [← hwBase]; exact hP1.seq (hRunDisc.seq hTail))))))))))).mono_band
        (lo' := -1) (hi' := hi) (by simp) (by simp; omega)⟩
    -- Helper: output constant `0` on the `.sep` branch.
    have hOutZero (hne : encLength τ mStar ≠ N) :
        ∃ t : ℕ, M.HaltsWith xs [0] t ∧ M.spaceUsed xs t ≤ S := by
      set TMark := Function.update TDisc (wStar + 1) (.inl .sep)
      have hSc0' : (KTMProg.scanLeft (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := φ.regDepth)) (extIsSym .cell0)).Runs
          rDisc TMark (wStar + 1) rDisc TMark (-1) (-1) hi ((wStar + 2).toNat + 1) := by
        have hsc := KTMProg.runs_scanLeft (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := φ.regDepth)) (extIsSym .cell0) rDisc TMark
          (wStar + 1) (wStar + 2).toNat
          (fun j hj => by
            cases j with
            | zero =>
              simp only [Nat.cast_zero, sub_zero, TMark, Function.update_self]; simp
            | succ j' =>
              dsimp only [TMark]; rw [Function.update_of_ne (by omega)]
              have hne0 := hTDisc.ne_cell0_of_ge_zero
                (i := wStar + 1 - ((j' + 1 : ℕ) : ℤ)) (by omega)
              rcases hc : TDisc (wStar + 1 - ((j' + 1 : ℕ) : ℤ)) with g | v
              · simp only [extIsSym_inl_decide,
                decide_eq_false_iff_not]; intro he; exact hne0 (by rw [hc, he])
              · rfl)
          (by
            rw [show wStar + 1 - ((wStar + 2).toNat : ℤ) = -1 by omega]
            dsimp only [TMark]
            rw [Function.update_of_ne (by omega), hTDisc.hat_neg1]; simp)
        rw [show wStar + 1 - ((wStar + 2).toNat : ℤ) = -1 by omega] at hsc
        exact hsc.mono_band (le_refl _) (by dsimp only [hi, evalExtHiBound_eq]; omega)
      have hMv0 := (KTMProg.runs_move (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := φ.regDepth)) .left rDisc TMark (-1)).mono_band
        (lo' := -1) (hi' := hi) (by simp) (by simp; omega)
      simp only [KTMShift.delta_left, show (-1 : ℤ) + 1 = 0 by omega] at hMv0
      set TOut1 := Function.update TMark 0 (.inr (0 : K))
      have hW0 := (KTMProg.runs_writeConst (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := φ.regDepth)) (0 : K) .left rDisc TMark 0).mono_band
        (lo' := -1) (hi' := hi) (by simp) (by simp; omega)
      simp only [KTMShift.delta_left, zero_add] at hW0
      have hWB := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := φ.regDepth)) .blank .right rDisc TOut1 1).mono_band
        (lo' := -1) (hi' := hi) (by simp) (by simp; omega)
      simp only [KTMShift.delta_right, show (1 : ℤ) + -1 = 0 by omega] at hWB
      have hIteMark := (KTMProg.runs_iteCell_false (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := φ.regDepth)) (extIsSym .uMark) thenMark elseMark
        (by dsimp only [TMark]; rw [Function.update_self]; simp)
        (hSc0'.seq (hMv0.seq (hW0.seq hWB)))).mono_band (lo' := -1) (hi' := hi)
        (by omega) (by dsimp only [hi, evalExtHiBound_eq]; omega)
      obtain ⟨tFull, hFull⟩ := hChain (by simpa only [hne, ↓reduceIte] using hIteMark)
      obtain ⟨hHalt, hSp⟩ := P.toMachine_halts_and_space rDef xs [0] hFull
        (fun k hk => by
          have hk0 : k = 0 := by simp at hk; omega
          subst hk0; simp [TOut1])
        (by simp)
      exact ⟨_, hHalt, hSp.trans (by
        simp only [List.length_singleton, Nat.cast_one]
        dsimp only [S, hi, N]; omega)⟩
    refine ⟨fun m π hEnc _ => ?_, fun hNo => hOutZero (fun h => hNo mStar h.symm)⟩
    have hmPos : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      subst hm0
      have hlen := congrArg List.length hEnc
      simp only [encodeInterpFin_length, encLength_eq_sum] at hlen
      have : ∑ R : Fin τ.numRels, 0 ^ max (τ.arity R) 1 * 2 = 0 :=
        Finset.sum_eq_zero fun R _ => by
          have : max (τ.arity R) 1 ≠ 0 := by omega
          simp [zero_pow this]
      rw [this] at hlen; omega
    have hLenEq : encLength τ m = N := by
      dsimp only [N]; rw [hEnc, encodeInterpFin_length]
    have hmEqStar : m = mStar := by
      rcases lt_trichotomy m mStar with hlt | heq | hgt
      · exact False.elim (by have := hmStar_min m hmPos hlt; omega)
      · exact heq
      · exact False.elim (by have := encLength_strictMono_pos hτ hgt; omega)
    have hLenEqStar : encLength τ mStar = N := hmEqStar ▸ hLenEq
    -- Valid branch: `encLength τ m = N` → `.uMark` at `wStar + 1`!
    set TMark := Function.update TDisc (wStar + 1) (.inl .uMark)
    have hRest : Function.update TMark (wStar + 1) (.inl .blank) = TDisc := by
      funext i; dsimp only [TMark]; by_cases hi' : i = wStar + 1
      · subst hi'; rw [Function.update_self, hTDisc.hgt_wEnd _ (by omega)]
      · rw [Function.update_of_ne hi', Function.update_of_ne hi']
    have he1 := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := φ.regDepth)) .blank .right rDisc TMark
      (wStar + 1)).mono_band (lo' := -1) (hi' := hi)
      (by dsimp only [KTMShift.delta_right]; omega)
      (by dsimp only [hi, evalExtHiBound_eq, KTMShift.delta_right]; omega)
    simp only [KTMShift.delta_right, hRest, show wStar + 1 + -1 = wStar by omega] at he1
    have hTDisc' : ExtTape (encodeInterpFin τ π) m [] TDisc := by
      rw [← hEnc, hmEqStar]; exact hTDisc
    obtain ⟨rEval, tEval, hValEq, _, hRunEval⟩ :=
      runs_evalExtProg (subM := subM) (D := φ.regDepth) hO ρ subS hSub hmPos π φ [] []
        rfl (fun _ h => by cases h) 0 (by omega) rDisc TDisc hTDisc'
    rw [envAssign_nil, ← FOExtFormula.evalSentence_eq] at hValEq
    have hwE : extWEnd (σ := σ) (subM := subM) (encodeInterpFin τ π) m [] = wStar := by
      dsimp only [wStar]; rw [← hEnc, hmEqStar]
    have hmLeN : m ≤ N := hmEqStar ▸ hmStar_leN
    have hEvalHi : extWEnd (σ := σ) (subM := subM) (encodeInterpFin τ π) m [] +
        (evalExtHiBound τ φ m (subS m) : ℤ) ≤ hi := by
      have hmonoS : subS m ≤ subS N := hSubMono hmLeN
      have hmonoE : encLength τ m ≤ encLength τ N := encLength_mono_nat τ hmLeN
      have hq : (φ.quantDepth + 1) * (m + 1) ≤ (φ.quantDepth + 1) * (N + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have ha : (φ.maxBuiltInArity + 1) * (m + 1) ≤ (φ.maxBuiltInArity + 1) * (N + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      rw [hwE]; dsimp only [hi, evalExtHiBound_eq] at *; omega
    have hRunEval' : (evalExtProg (subM := subM) (D := φ.regDepth) τ hO φ [] 0 (by omega)).Runs
        rDisc TDisc wStar rEval TDisc wStar (-1) hi tEval := by
      rw [hwE] at hRunEval
      exact hRunEval.mono_band (le_refl _) (by rw [← hwE]; exact hEvalHi)
    have he2 := (scanL_cell0_runs (D := φ.regDepth) hTDisc rEval (h := wStar) (by omega)
      (le_refl _)).mono_band (lo' := -1) (hi' := hi) (le_refl _)
      (by dsimp only [hi, evalExtHiBound_eq]; omega)
    have he3 := (KTMProg.runs_move (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := φ.regDepth)) .left rEval TDisc (-1)).mono_band
      (lo' := -1) (hi' := hi) (by simp) (by simp; omega)
    simp only [KTMShift.delta_left, show (-1 : ℤ) + 1 = 0 by omega] at he3
    set TOut1 := Function.update TDisc 0 (.inr (rEval (rVal 0 φ.regDepth_pos)))
    have he4 := (KTMProg.runs_restoreFromReg (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := φ.regDepth)) (rVal 0 φ.regDepth_pos) .left
      rEval TDisc 0).mono_band (lo' := -1) (hi' := hi) (by simp) (by simp; omega)
    simp only [KTMShift.delta_left, zero_add] at he4
    have he5 := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := φ.regDepth)) .blank .right rEval TOut1 1).mono_band
      (lo' := -1) (hi' := hi) (by simp) (by simp; omega)
    simp only [KTMShift.delta_right, show (1 : ℤ) + -1 = 0 by omega] at he5
    have hIteMark := (KTMProg.runs_iteCell_true (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := φ.regDepth)) (extIsSym .uMark) thenMark elseMark
      (by dsimp only [TMark]; rw [Function.update_self]; simp)
      (he1.seq (hRunEval'.seq (he2.seq (he3.seq (he4.seq he5)))))).mono_band
      (lo' := -1) (hi' := hi) (by omega) (by dsimp only [hi, evalExtHiBound_eq]; omega)
    obtain ⟨tFull, hFull⟩ := hChain (by simpa only [hLenEqStar, ↓reduceIte] using hIteMark)
    obtain ⟨hHalt, hSp⟩ := P.toMachine_halts_and_space rDef xs [φ.evalSentence bo π ρ] hFull
      (fun k hk => by
        have hk0 : k = 0 := by simp at hk; omega
        subst hk0; simp [TOut1, hValEq])
      (by simp)
    exact ⟨_, hHalt, hSp.trans (by
      simp only [List.length_singleton, Nat.cast_one]
      dsimp only [S, hi, N]; omega)⟩

/-! ### Part 3: Repairs 1 and 2 to Section 3 Corollary 1 (`main.tex:1245-1248`) -/

private theorem exists_fin_prefix_interval : ∀ {N : ℕ} (b : Fin N → ℕ) {j : ℕ},
    j < ∑ R : Fin N, b R →
    ∃ R : Fin N, (∑ S : Fin N, if S < R then b S else 0) ≤ j ∧
      j < (∑ S : Fin N, if S < R then b S else 0) + b R
  | 0, _, _, hj => by simp at hj
  | N + 1, b, j, hj => by
    rw [Fin.sum_univ_succ] at hj
    by_cases h0 : j < b 0
    · refine ⟨0, ?_, ?_⟩
      · simp
      · simpa using h0
    · obtain ⟨R', hlo, hhi⟩ := exists_fin_prefix_interval (fun R => b R.succ) (j := j - b 0)
        (by omega)
      refine ⟨R'.succ, ?_, ?_⟩
      · have hpref : (∑ S : Fin (N + 1), if S < R'.succ then b S else 0) =
            b 0 + ∑ S : Fin N, if S < R' then b S.succ else 0 := by
          rw [Fin.sum_univ_succ]
          simp [Fin.succ_pos, Fin.succ_lt_succ_iff]
        rw [hpref]; omega
      · have hpref : (∑ S : Fin (N + 1), if S < R'.succ then b S else 0) =
            b 0 + ∑ S : Fin N, if S < R' then b S.succ else 0 := by
          rw [Fin.sum_univ_succ]
          simp [Fin.succ_pos, Fin.succ_lt_succ_iff]
        rw [hpref]; omega

private theorem exists_interp_of_length_eq {τ : RelVocab} (hPosArity : ∀ R : Fin τ.numRels,
    0 < τ.arity R)
    {m : ℕ} {xs : List K} (hLen : xs.length = encLength τ m) :
    ∃ π : KInterp τ (Fin m) K, xs = encodeInterpFin τ π := by
  cases m with
  | zero =>
    refine ⟨fun _ => 0, ?_⟩
    have h0 : encLength τ 0 = 0 := by
      rw [encLength_eq_sum]
      exact Finset.sum_eq_zero fun R _ => by simp [zero_pow (by omega : max (τ.arity R) 1 ≠ 0)]
    have hxs0 : xs.length = 0 := hLen.trans h0
    have henc0 : (encodeInterpFin τ (fun _ : Literal τ (Fin 0) => (0 : K))).length = 0 := by
      rw [encodeInterpFin_length, h0]
    rw [List.eq_nil_of_length_eq_zero hxs0, List.eq_nil_of_length_eq_zero henc0]
  | succ m' =>
    have hm : 0 < m' + 1 := Nat.succ_pos m'
    let π : KInterp τ (Fin (m' + 1)) K := fun l =>
      xs[literalIndex τ (m' + 1) l]'(by rw [hLen]; exact literalIndex_lt_encLength τ hm l)
    refine ⟨π, List.ext_getElem (by rw [hLen, encodeInterpFin_length]) fun j hj1 hj2 => ?_⟩
    have hjEnc : j < encLength τ (m' + 1) := hLen ▸ hj1
    rw [encLength_eq_sum] at hjEnc
    obtain ⟨R, hlo, hhi⟩ := exists_fin_prefix_interval
      (fun R : Fin τ.numRels => (m' + 1) ^ max (τ.arity R) 1 * 2) hjEnc
    have hRne : τ.arity R ≠ 0 := Nat.ne_of_gt (hPosArity R)
    have hmax : max (τ.arity R) 1 = τ.arity R := max_eq_left (hPosArity R)
    have hoff : (∑ S : Fin τ.numRels,
        if S < R then (m' + 1) ^ max (τ.arity S) 1 * 2 else 0) = relOffset τ (m' + 1) R :=
      (relOffset_eq_sum τ (m' + 1) R).symm
    rw [hoff] at hlo hhi
    rw [hmax] at hhi
    set rem := j - relOffset τ (m' + 1) R
    have hrem : rem < (m' + 1) ^ τ.arity R * 2 := by omega
    by_cases hpos : rem < (m' + 1) ^ τ.arity R
    · let l : Literal τ (Fin (m' + 1)) := ⟨R, true, finPowEquiv (m' + 1) (τ.arity R) ⟨rem, hpos⟩⟩
      have hidx : literalIndex τ (m' + 1) l = j := by
        rw [literalIndex_eq_of_ne_zero τ (m' + 1) l hRne]
        simp only [l, ↓reduceIte, add_zero, Equiv.symm_apply_apply]
        omega
      have hget := getElem_encodeInterpFin_literalIndex τ hm π l
      simpa [hidx, π] using hget.symm
    · have hrem2 : rem - (m' + 1) ^ τ.arity R < (m' + 1) ^ τ.arity R := by omega
      let l : Literal τ (Fin (m' + 1)) :=
        ⟨R, false, finPowEquiv (m' + 1) (τ.arity R) ⟨rem - (m' + 1) ^ τ.arity R, hrem2⟩⟩
      have hidx : literalIndex τ (m' + 1) l = j := by
        rw [literalIndex_eq_of_ne_zero τ (m' + 1) l hRne]
        simp only [l, Bool.false_eq_true, ↓reduceIte, Equiv.symm_apply_apply]
        omega
      have hget := getElem_encodeInterpFin_literalIndex τ hm π l
      simpa [hidx, π] using hget.symm

private theorem encodeArbInput_comp_cast {m k₁ k₂ : ℕ} (h : k₁ = k₂)
    (a : Fin k₂ → Fin m) :
    encodeArbInput K m (a ∘ Fin.cast h) = encodeArbInput K m a := by
  subst h; rfl

private theorem ktmPolySpace_of_inFamily [Nontrivial K] {σ : RelVocab} {ρ : BuiltInInterp σ K}
    (hρ : ρ.InFamily (PolySpaceArb K bo)) (p : Fin σ.numRels × Bool) :
    ∃ (M : KTuringMachine K bo) (s : ℕ → ℕ), Cslib.PolynomiallyBounded s ∧
      ∀ (m : ℕ) (a : Fin (σ.arity p.1) → Fin m),
        ∃ t : ℕ, M.HaltsWith (encodeArbInput K m a) [ρ m ⟨p.1, p.2, a⟩] t ∧
          M.spaceUsed (encodeArbInput K m a) t ≤ s m := by
  rcases p with ⟨P, b⟩
  have hmem : ∃ f ∈ PolySpaceArb K bo, ∃ h : f.arity = σ.arity P,
      ∀ (n : ℕ) (a : Fin (σ.arity P) → Fin n), ρ n ⟨P, b, a⟩ = f.eval n (a ∘ Fin.cast h) := by
    cases b with
    | true => exact (hρ P).1
    | false => exact (hρ P).2
  obtain ⟨f, hf, hAr, heq⟩ := hmem
  obtain ⟨M, s, hs, hrun⟩ :=
    (ArbFamily.bssPolySpaceComputable_iff_ktmPolySpaceComputable bo f).mp hf
  refine ⟨M, s, hs, fun m a => ?_⟩
  obtain ⟨t, hh, hsp⟩ := hrun m (a ∘ Fin.cast hAr)
  rw [encodeArbInput_comp_cast hAr a, ← heq m a] at hh
  rw [encodeArbInput_comp_cast hAr a] at hsp
  exact ⟨t, hh, hsp⟩

private theorem bssPolySpace_emptyVocab_const [Nontrivial K] (c₀ : K) :
    ∃ (M : BSSMachine K bo) (s : ℕ → ℕ), Cslib.PolynomiallyBounded s ∧
      ∀ xs : List K,
        ∃ t : ℕ, M.HaltsWith xs [if xs = [] then c₀ else 0] t ∧
          M.spaceUsed xs t ≤ s xs.length := by
  let empVocab : RelVocab := ⟨0, Fin.elim0⟩
  let subM0 : Fin empVocab.numRels × Bool → KTuringMachine K bo := fun p => Fin.elim0 p.1
  let P : ExtProg empVocab subM0 1 :=
    KTMProg.iteCell rDef (extIsSym .blank)
      (KTMProg.writeConst rDef c₀ .stay)
      ((KTMProg.writeConst rDef 0 .left).seq (KTMProg.writeSym rDef .blank .right))
  let Mktm := P.toMachine rDef
  obtain ⟨Mbss, C, hSim⟩ := exists_bss_simulating_ktm Mktm
  refine ⟨Mbss, fun n => C * (n + 2) + C, ?_, fun xs => ?_⟩
  · have h1 : Cslib.PolynomiallyBounded (fun n : ℕ => n + 2) :=
      (by fun_prop : Cslib.PolynomiallyBounded (fun n : ℕ => n)).add (by fun_prop)
    exact ((by fun_prop : Cslib.PolynomiallyBounded (fun _ => C)).mul h1).add (by fun_prop)
  · let regs0 : ExtReg empVocab subM0 1 → K := fun _ => 0
    let Tin : ℤ → ExtSym empVocab subM0 ⊕ K := Mktm.inputTape xs
    by_cases hxs : xs = []
    · have hAt1 : Tin 1 = .inl .blank := Mktm.inputTape_apply_gt xs (by simp [hxs])
      have hW := KTMProg.runs_writeConst (K := K) (bo := bo) (Γ := ExtSym empVocab subM0)
        (blank := .blank) (rDef (σ := empVocab) (subM := subM0) (D := 1)) c₀ .stay regs0 Tin 1
      simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hW
      have hRun : P.Runs regs0 Tin 1 regs0 (Function.update Tin 1 (.inr c₀)) 1 1 1 2 := by
        dsimp only [P]
        simpa only [min_self, max_self] using
          KTMProg.runs_iteCell_true (K := K) (bo := bo) (blank := .blank)
            (rDef (σ := empVocab) (subM := subM0) (D := 1)) (extIsSym .blank)
            (KTMProg.writeConst rDef c₀ .stay) _ (by rw [hAt1]; simp) hW
      obtain ⟨hHalt, hSp⟩ := P.toMachine_halts_and_space rDef xs [c₀] hRun
        (fun k hk => by
          have hk0 : k = 0 := by simp at hk; omega
          subst hk0
          simp [Function.update_self])
        (by
          rw [Function.update_of_ne (by simp)]
          exact Mktm.inputTape_apply_gt xs (by simp [hxs]))
      obtain ⟨tB, _, hHaltB, hSpB⟩ := hSim xs [c₀] _ hHalt
      have hIfNil : ([if xs = [] then c₀ else 0] : List K) = [c₀] := by simp [hxs]
      rw [hIfNil]
      have hSpLe : Mktm.spaceUsed xs 3 ≤ xs.length + 2 := by
        refine hSp.trans ?_
        have hlen0 : xs.length = 0 := by simp [hxs]
        simp only [List.length_singleton, Nat.cast_one]
        omega
      exact ⟨tB, hHaltB, hSpB.trans (Nat.add_le_add_right (Nat.mul_le_mul_left C hSpLe) C)⟩
    · have hlen : 0 < xs.length := List.length_pos_of_ne_nil hxs
      have hAt1 : Tin 1 = .inr (xs[0]'hlen) :=
        Mktm.inputTape_apply_pos xs hlen
      have hW1 := KTMProg.runs_writeConst (K := K) (bo := bo) (Γ := ExtSym empVocab subM0)
        (blank := .blank) (rDef (σ := empVocab) (subM := subM0) (D := 1)) 0 .left regs0 Tin 1
      have hW2 := KTMProg.runs_writeSym (K := K) (bo := bo) (Γ := ExtSym empVocab subM0)
        (blank := .blank) (rDef (σ := empVocab) (subM := subM0) (D := 1)) .blank .right
        regs0 (Function.update Tin 1 (.inr 0)) 2
      simp only [KTMShift.delta_left, KTMShift.delta_right] at hW1 hW2
      have hSeq := (hW1.mono_band (lo' := 1) (hi' := 2) (by omega) (by omega)).seq
        (hW2.mono_band (lo' := 1) (hi' := 2) (by omega) (by omega))
      have hRun : P.Runs regs0 Tin 1 regs0
          (Function.update (Function.update Tin 1 (.inr 0)) 2 (.inl .blank)) 1 1 2 3 := by
        dsimp only [P]
        simpa using KTMProg.runs_iteCell_false (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := empVocab) (subM := subM0) (D := 1)) (extIsSym .blank)
          (KTMProg.writeConst rDef c₀ .stay) _ (by rw [hAt1]; simp) hSeq
      obtain ⟨hHalt, hSp⟩ := P.toMachine_halts_and_space rDef xs [0] hRun
        (fun k hk => by
          have hk0 : k = 0 := by simp at hk; omega
          subst hk0
          simp [Function.update_of_ne, Function.update_self])
        (by simp [Function.update_self])
      obtain ⟨tB, _, hHaltB, hSpB⟩ := hSim xs [0] _ hHalt
      have hIfCons : ([if xs = [] then c₀ else 0] : List K) = [0] := by simp [hxs]
      rw [hIfCons]
      have hSpLe : Mktm.spaceUsed xs 4 ≤ xs.length + 2 := by
        refine hSp.trans ?_
        simp only [List.length_singleton]
        omega
      exact ⟨tB, hHaltB, hSpB.trans (Nat.add_le_add_right (Nat.mul_le_mul_left C hSpLe) C)⟩

/-- **Repair 2 to Section 3 Corollary 1 (`main.tex:1245-1248`)**: over any relational
vocabulary `τ`, every function `f ∈ FO_K(O, PolySpaceArb K bo)` agrees on all encoded
`K`-interpretations `encodeInterpFin τ π` with a `BSS_K` polynomial-space computable function (i.e.,
`f` is computed in `PSPACE_K` on all valid encodings, and outputs `0` off valid encodings). -/
theorem fok_polySpaceBuiltIn_bssPolySpaceComputable [Nontrivial K]
    (τ : RelVocab) {O : Set RelOp} (hO : bo.AllowsSet O)
    {f : List K → K} (hf : InFOKOnVocab K bo τ O (PolySpaceArb K bo) f) :
    ∃ (M : BSSMachine K bo) (s : ℕ → ℕ), Cslib.PolynomiallyBounded s ∧
      ∀ (m : ℕ) (π : KInterp τ (Fin m) K),
        ∃ t : ℕ, M.HaltsWith (encodeInterpFin τ π) [f (encodeInterpFin τ π)] t ∧
          M.spaceUsed (encodeInterpFin τ π) t ≤ s (encodeInterpFin τ π).length := by
  classical
  by_cases hτ : 0 < τ.numRels
  · obtain ⟨σ, ρ, φ, hρ, _, heval⟩ := hf
    have hSubK := ktmPolySpace_of_inFamily (K := K) (bo := bo) hρ
    choose subM subSi hSubSiPoly hSubSiRun using hSubK
    obtain ⟨subS, hSubSPoly, hSubSMono, hSubSLe⟩ := exists_polyBound_max_fin subSi hSubSiPoly
    have hSub : ∀ (p : Fin σ.numRels × Bool) (m : ℕ) (a : Fin (σ.arity p.1) → Fin m),
        ∃ t : ℕ, (subM p).HaltsWith (encodeArbInput K m a) [ρ m ⟨p.1, p.2, a⟩] t ∧
          (subM p).spaceUsed (encodeArbInput K m a) t ≤ subS m := fun p m a => by
      obtain ⟨t, hh, hsp⟩ := hSubSiRun p m a
      exact ⟨t, hh, hsp.trans (hSubSLe p m)⟩
    let c₀ : K := φ.evalSentence bo (fun _ : Literal τ (Fin 0) => (0 : K)) ρ
    let Mktm := (fixedExtSentenceProg (K := K) (bo := bo) subM hO φ c₀).toMachine rDef
    obtain ⟨Mbss, C, hSim⟩ := exists_bss_simulating_ktm Mktm
    let Sktm : ℕ → ℕ := fun n => 3 * n + evalExtHiBound τ φ n (subS n) + 20
    have hSktmPoly : Cslib.PolynomiallyBounded Sktm := by
      have h1 : Cslib.PolynomiallyBounded (fun n => 3 * n) := by fun_prop
      have h2 : Cslib.PolynomiallyBounded (fun n => (φ.quantDepth + 1) * (n + 1)) :=
        (by fun_prop : Cslib.PolynomiallyBounded (fun _ => φ.quantDepth + 1)).mul
          ((by fun_prop : Cslib.PolynomiallyBounded (fun n : ℕ => n)).add (by fun_prop))
      have h3 : Cslib.PolynomiallyBounded (fun n => 4 * encLength τ n) :=
        (by fun_prop : Cslib.PolynomiallyBounded (fun _ => 4)).mul (encLength_polyBounded τ)
      have h4 : Cslib.PolynomiallyBounded (fun n => 2 * subS n) :=
        (by fun_prop : Cslib.PolynomiallyBounded (fun _ => 2)).mul hSubSPoly
      have h5 : Cslib.PolynomiallyBounded (fun n => 2 * ((φ.maxBuiltInArity + 1) * (n + 1))) :=
        (by fun_prop : Cslib.PolynomiallyBounded (fun _ => 2)).mul
          ((by fun_prop : Cslib.PolynomiallyBounded (fun _ => φ.maxBuiltInArity + 1)).mul
            ((by fun_prop : Cslib.PolynomiallyBounded (fun n : ℕ => n)).add
              (by fun_prop : Cslib.PolynomiallyBounded (fun _ => 1))))
      have hHi : Cslib.PolynomiallyBounded (fun n => evalExtHiBound τ φ n (subS n)) := by
        have hEq : (fun n => evalExtHiBound τ φ n (subS n)) =
            fun n => (φ.quantDepth + 1) * (n + 1) + 4 * encLength τ n + 2 * subS n +
              2 * ((φ.maxBuiltInArity + 1) * (n + 1)) + 16 := by funext n; rfl
        rw [hEq]
        exact (((h2.add h3).add h4).add h5).add
          (by fun_prop : Cslib.PolynomiallyBounded (fun _ => 16))
      exact (h1.add hHi).add (by fun_prop : Cslib.PolynomiallyBounded (fun _ => 20))
    refine ⟨Mbss, fun n => C * Sktm n + C,
      ((by fun_prop : Cslib.PolynomiallyBounded (fun _ => C)).mul hSktmPoly).add (by fun_prop),
      fun m π => ?_⟩
    have hm0 : m = 0 → φ.evalSentence bo π ρ = c₀ := fun h0 => by
      subst h0
      have h1 := heval 0 π
      have h2 := heval 0 (fun _ => 0)
      have hNil :
          encodeInterpFin τ π = encodeInterpFin τ (fun _ : Literal τ (Fin 0) => (0 : K)) := by
        have hl1 : (encodeInterpFin τ π).length = 0 := by
          rw [encodeInterpFin_length, encLength_eq_sum]
          exact Finset.sum_eq_zero fun R _ => by simp [zero_pow (by omega : max (τ.arity R) 1 ≠ 0)]
        have hl2 : (encodeInterpFin τ (fun _ : Literal τ (Fin 0) => (0 : K))).length = 0 := by
          rw [encodeInterpFin_length, encLength_eq_sum]
          exact Finset.sum_eq_zero fun R _ => by simp [zero_pow (by omega : max (τ.arity R) 1 ≠ 0)]
        rw [List.eq_nil_of_length_eq_zero hl1, List.eq_nil_of_length_eq_zero hl2]
      rw [← h1, hNil, h2]
    obtain ⟨tK, hHaltK, hSpK⟩ :=
      (fixedExtSentenceProg_total hτ hO ρ subM subS hSubSMono hSub φ c₀
        (encodeInterpFin τ π)).1 m π rfl hm0
    obtain ⟨tB, _, hHaltB, hSpB⟩ := hSim (encodeInterpFin τ π) [φ.evalSentence bo π ρ] tK hHaltK
    rw [← heval m π] at hHaltB
    exact ⟨tB, hHaltB, hSpB.trans (Nat.add_le_add_right (Nat.mul_le_mul_left C hSpK) C)⟩
  · have hτ0 : τ.numRels = 0 := by omega
    obtain ⟨M, s, hs, hRun⟩ := bssPolySpace_emptyVocab_const (K := K) (bo := bo) (f [])
    refine ⟨M, s, hs, fun m π => ?_⟩
    have hNil : encodeInterpFin τ π = [] := by
      rw [List.eq_nil_iff_length_eq_zero, encodeInterpFin_length, encLength_eq_sum]
      exact Finset.sum_eq_zero fun R _ => Fin.elim0 (hτ0 ▸ R)
    simpa [hNil] using hRun []

/-- Exact total `BSS_K` polynomial-space computability variant of Repair 2 on all of `K^*` when
every relation symbol in `τ` has positive arity and `f` vanishes off valid encoding lengths
(`main.tex:1245-1248`). -/
theorem fok_polySpaceBuiltIn_bssPolySpaceComputable_of_zero_off [Nontrivial K]
    (τ : RelVocab) (hPosArity : ∀ R : Fin τ.numRels, 0 < τ.arity R)
    {O : Set RelOp} (hO : bo.AllowsSet O)
    {f : List K → K} (hf : InFOKOnVocab K bo τ O (PolySpaceArb K bo) f)
    (hZeroOff : ∀ xs : List K, (∀ m : ℕ, xs.length ≠ encLength τ m) → f xs = 0) :
    ∃ (M : BSSMachine K bo) (s : ℕ → ℕ), Cslib.PolynomiallyBounded s ∧
      ∀ xs : List K, ∃ t : ℕ, M.HaltsWith xs [f xs] t ∧ M.spaceUsed xs t ≤ s xs.length := by
  classical
  by_cases hτ : 0 < τ.numRels
  · obtain ⟨σ, ρ, φ, hρ, _, heval⟩ := hf
    have hSubK := ktmPolySpace_of_inFamily (K := K) (bo := bo) hρ
    choose subM subSi hSubSiPoly hSubSiRun using hSubK
    obtain ⟨subS, hSubSPoly, hSubSMono, hSubSLe⟩ := exists_polyBound_max_fin subSi hSubSiPoly
    have hSub : ∀ (p : Fin σ.numRels × Bool) (m : ℕ) (a : Fin (σ.arity p.1) → Fin m),
        ∃ t : ℕ, (subM p).HaltsWith (encodeArbInput K m a) [ρ m ⟨p.1, p.2, a⟩] t ∧
          (subM p).spaceUsed (encodeArbInput K m a) t ≤ subS m := fun p m a => by
      obtain ⟨t, hh, hsp⟩ := hSubSiRun p m a
      exact ⟨t, hh, hsp.trans (hSubSLe p m)⟩
    let c₀ : K := φ.evalSentence bo (fun _ : Literal τ (Fin 0) => (0 : K)) ρ
    let Mktm := (fixedExtSentenceProg (K := K) (bo := bo) subM hO φ c₀).toMachine rDef
    obtain ⟨Mbss, C, hSim⟩ := exists_bss_simulating_ktm Mktm
    let Sktm : ℕ → ℕ := fun n => 3 * n + evalExtHiBound τ φ n (subS n) + 20
    have hSktmPoly : Cslib.PolynomiallyBounded Sktm := by
      have h1 : Cslib.PolynomiallyBounded (fun n => 3 * n) := by fun_prop
      have h2 : Cslib.PolynomiallyBounded (fun n => (φ.quantDepth + 1) * (n + 1)) :=
        (by fun_prop : Cslib.PolynomiallyBounded (fun _ => φ.quantDepth + 1)).mul
          ((by fun_prop : Cslib.PolynomiallyBounded (fun n : ℕ => n)).add (by fun_prop))
      have h3 : Cslib.PolynomiallyBounded (fun n => 4 * encLength τ n) :=
        (by fun_prop : Cslib.PolynomiallyBounded (fun _ => 4)).mul (encLength_polyBounded τ)
      have h4 : Cslib.PolynomiallyBounded (fun n => 2 * subS n) :=
        (by fun_prop : Cslib.PolynomiallyBounded (fun _ => 2)).mul hSubSPoly
      have h5 : Cslib.PolynomiallyBounded (fun n => 2 * ((φ.maxBuiltInArity + 1) * (n + 1))) :=
        (by fun_prop : Cslib.PolynomiallyBounded (fun _ => 2)).mul
          ((by fun_prop : Cslib.PolynomiallyBounded (fun _ => φ.maxBuiltInArity + 1)).mul
            ((by fun_prop : Cslib.PolynomiallyBounded (fun n : ℕ => n)).add
              (by fun_prop : Cslib.PolynomiallyBounded (fun _ => 1))))
      have hHi : Cslib.PolynomiallyBounded (fun n => evalExtHiBound τ φ n (subS n)) := by
        have hEq : (fun n => evalExtHiBound τ φ n (subS n)) =
            fun n => (φ.quantDepth + 1) * (n + 1) + 4 * encLength τ n + 2 * subS n +
              2 * ((φ.maxBuiltInArity + 1) * (n + 1)) + 16 := by funext n; rfl
        rw [hEq]
        exact (((h2.add h3).add h4).add h5).add
          (by fun_prop : Cslib.PolynomiallyBounded (fun _ => 16))
      exact (h1.add hHi).add (by fun_prop : Cslib.PolynomiallyBounded (fun _ => 20))
    refine ⟨Mbss, fun n => C * Sktm n + C,
      ((by fun_prop : Cslib.PolynomiallyBounded (fun _ => C)).mul hSktmPoly).add (by fun_prop),
      fun xs => ?_⟩
    have hTot := fixedExtSentenceProg_total hτ hO ρ subM subS hSubSMono hSub φ c₀ xs
    by_cases hLen : ∃ m : ℕ, xs.length = encLength τ m
    · obtain ⟨m, hmEq⟩ := hLen
      obtain ⟨π, hπ⟩ := exists_interp_of_length_eq hPosArity hmEq
      have hm0 : m = 0 → φ.evalSentence bo π ρ = c₀ := fun h0 => by
        subst h0
        have h1 := heval 0 π
        have h2 := heval 0 (fun _ => 0)
        have hNil : encodeInterpFin τ π =
            encodeInterpFin τ (fun _ : Literal τ (Fin 0) => (0 : K)) := by
          have hl1 : (encodeInterpFin τ π).length = 0 := by
            rw [encodeInterpFin_length, encLength_eq_sum]
            exact Finset.sum_eq_zero fun R _ => by
              simp [zero_pow (by omega : max (τ.arity R) 1 ≠ 0)]
          have hl2 : (encodeInterpFin τ (fun _ : Literal τ (Fin 0) => (0 : K))).length = 0 := by
            rw [encodeInterpFin_length, encLength_eq_sum]
            exact Finset.sum_eq_zero fun R _ => by
              simp [zero_pow (by omega : max (τ.arity R) 1 ≠ 0)]
          rw [List.eq_nil_of_length_eq_zero hl1, List.eq_nil_of_length_eq_zero hl2]
        rw [← h1, hNil, h2]
      obtain ⟨tK, hHaltK, hSpK⟩ := hTot.1 m π hπ hm0
      obtain ⟨tB, _, hHaltB, hSpB⟩ := hSim xs [φ.evalSentence bo π ρ] tK hHaltK
      have hfx : f xs = φ.evalSentence bo π ρ := by rw [hπ, heval m π]
      rw [← hfx] at hHaltB
      exact ⟨tB, hHaltB, hSpB.trans (Nat.add_le_add_right (Nat.mul_le_mul_left C hSpK) C)⟩
    · push Not at hLen
      obtain ⟨tK, hHaltK, hSpK⟩ := hTot.2 hLen
      obtain ⟨tB, _, hHaltB, hSpB⟩ := hSim xs [0] tK hHaltK
      rw [hZeroOff xs hLen]
      exact ⟨tB, hHaltB, hSpB.trans (Nat.add_le_add_right (Nat.mul_le_mul_left C hSpK) C)⟩
  · have hτ0 : τ.numRels = 0 := by omega
    obtain ⟨M, s, hs, hRun⟩ := bssPolySpace_emptyVocab_const (K := K) (bo := bo) (f [])
    refine ⟨M, s, hs, fun xs => ?_⟩
    by_cases hxs : xs = []
    · subst hxs
      simpa using hRun []
    · have hOff : ∀ m : ℕ, xs.length ≠ encLength τ m := fun m => by
        have h0 : encLength τ m = 0 := by
          rw [encLength_eq_sum]
          exact Finset.sum_eq_zero fun R _ => Fin.elim0 (hτ0 ▸ R)
        rw [h0]
        exact List.length_pos_iff.mpr hxs |>.ne'
      rw [hZeroOff xs hOff]
      simpa [hxs] using hRun xs

/-- **Repair 1 to Section 3 Corollary 1 (`main.tex:1245-1248`)**: over any relational vocabulary
`τ`, every function in `FO_K(O)` without built-in relations (`F = ∅`) agrees on all encoded
`K`-interpretations `encodeInterpFin τ π` with a `BSS_K` polynomial-space computable function. -/
theorem fok_empty_builtIn_bssPolySpaceComputable [Nontrivial K]
    (τ : RelVocab) {O : Set RelOp} (hO : bo.AllowsSet O)
    {f : List K → K} (hf : InFOKOnVocab K bo τ O ∅ f) :
    ∃ (M : BSSMachine K bo) (s : ℕ → ℕ), Cslib.PolynomiallyBounded s ∧
      ∀ (m : ℕ) (π : KInterp τ (Fin m) K),
        ∃ t : ℕ, M.HaltsWith (encodeInterpFin τ π) [f (encodeInterpFin τ π)] t ∧
          M.spaceUsed (encodeInterpFin τ π) t ≤ s (encodeInterpFin τ π).length := by
  obtain ⟨σ, ρ, φ, hρ, hsent, heval⟩ := hf
  exact fok_polySpaceBuiltIn_bssPolySpaceComputable τ hO
    ⟨σ, ρ, φ, fun P =>
      ⟨let ⟨f, hf, h, heq⟩ := (hρ P).1; ⟨f, Set.empty_subset _ hf, h, heq⟩,
       let ⟨f', hf', h', heq'⟩ := (hρ P).2; ⟨f', Set.empty_subset _ hf', h', heq'⟩⟩,
     hsent, heval⟩

end FixedSentenceMachine

end Papers.arxiv_2502_12939
