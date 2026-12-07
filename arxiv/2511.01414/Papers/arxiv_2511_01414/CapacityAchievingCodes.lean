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

public import Papers.arxiv_2511_01414.TuringEquivalence
public import Papers.arxiv_2511_01414.ErrorProbabilityComputation
public import Papers.arxiv_2511_01414.FindCodeAlgorithm
public import Papers.arxiv_2511_01414.ChannelCapacityComputability

/-!
# Capacity-Achieving Block Code Search, Extensions, and Turing Machine Existence

This module formalizes Sections V.F, V.H, V.I, V.J, and Appendix A of Gkekas, Mitsiou,
Souldatos, and Karagiannidis (`arXiv:2511.01414v2`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Section V.F, Eq. (188)–(189) (`\AchievesError`)**: `achievesErrorStep`, `achievesError`,
  `isMuRecTuple_achievesError`, `achievesError_le_lh`, `achievesError_spec`,
  `exists_achievesError_lt_of_exists_lt`.
- **Section V.H & Question 3, Eq. (195)–(200)**: `candidateCodes`,
  `isMuRecTuple_candidateCodes`, `minLengthStep`, `minLength`, `isMuRecTuple_minLength`,
  `minLength_spec`, `findCode`, `isMuRecTuple_findCode`, `findCode_spec`,
  `exists_turingMachine_findCode`.
- **Section V.I, Lemma 17 & Eq. (201)–(213)**: `rlbStep`, `rlbAux`,
  `rlb`, `isMuRecTuple_rlb`, `rlb_spec`, `findCodeExt`, `isMuRecTuple_findCodeExt`,
  `findCodeExt_spec`, `exists_turingMachine_findCodeExt`.
- **Section V.J, Lemmas 18 & 19**:
  `not_exists_muRec_messageNumberExt`, `ratInterpStep`, `ratInterpIndex`, `ratInterpolation`,
  `isMuRecTuple_ratInterpolation`, `ratInterpolation_spec`.
- **Appendix A**: `capacityAchievingCodeSeq`,
  `isMuRecTuple_capacityAchievingCodeSeq`, `exists_turingMachine_capacityAchievingCodeSeq`,
  `exists_capacityAchieving_sequence`.

Formalizes the repaired definitions corresponding to Items 1–3 of
`README.md#formalization-notes` (`classicalPrimeEncoding.proj` projection in `findCode`,
positive blocklength `n = k + 1 ≥ 1` in `minLength`, and `n = k + 1 ≥ 1` with `ratSub qBeta qAlpha`
in `ratInterpolation`).
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology
open Filter

namespace Papers.arxiv_2511_01414

/-! ### Rational comparison and recursion combinator helpers -/

attribute [local irreducible] universalRecFn codes blb

/-- Boolean decision procedure for `ratLt`. -/
noncomputable def ratLtBool (x y : ℕ) : Bool :=
  @decide (ratLt x y) (primrecRel_ratLt.choose (x, y))

/-- Definitional unfolding of `ratLtBool`. -/
theorem ratLtBool_def (x y : ℕ) :
    ratLtBool x y = @decide (ratLt x y) (primrecRel_ratLt.choose (x, y)) := rfl

/-- `ratLtBool` is binary primitive recursive. -/
theorem primrec₂_ratLtBool : Primrec₂ ratLtBool := Primrec.to₂ primrecRel_ratLt.choose_spec

/-- `ratLtBool x y = true` is equivalent to `ratLt x y`. -/
@[simp, grind =]
theorem ratLtBool_eq_true_iff (x y : ℕ) : ratLtBool x y = true ↔ ratLt x y :=
  @decide_eq_true_iff (ratLt x y) (primrecRel_ratLt.choose (x, y))

private lemma primrec_finApp {n : ℕ} (i : Fin n) : Primrec fun a : Fin n → ℕ ↦ a i :=
  Primrec.fin_app.comp .id (.const i)

private lemma primrec_encodeRat {α : Type*} [Primcodable α] (s a : ℕ) {b : α → ℕ} (hb : Primrec b) :
    Primrec fun x ↦ encodeRatCode s a (b x) :=
  (primrec_encodeRatCode.comp (((Primrec.const s).pair (Primrec.const a)).pair hb)).of_eq
    fun _ ↦ rfl

private lemma primrec_ratDyadic0 {α : Type*} [Primcodable α] {k : α → ℕ} (hk : Primrec k) :
    Primrec fun a ↦ ratDyadicCode 0 (k a) :=
  primrec_encodeRat 0 1 ((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 2) hk)

private lemma primrec_iteBool01 {α : Type*} [Primcodable α] {b : α → Bool} (hb : Primrec b) :
    Primrec fun a ↦ if b a = true then 0 else 1 :=
  Primrec.ite (Primrec.eq.comp hb (Primrec.const true)) (Primrec.const 0) (Primrec.const 1)

private lemma primrec_max1 {α : Type*} [Primcodable α] {f : α → ℕ} (hf : Primrec f) :
    Primrec fun a ↦ max (f a) 1 :=
  (Primrec.ite (Primrec.nat_le.comp hf (Primrec.const 1)) (Primrec.const 1) hf).of_eq fun _ ↦ by
    simp [Nat.max_def]

private lemma primrec_fin_lambda {α : Type*} [Primcodable α] {n : ℕ}
    {f : α → Fin n → ℕ} (hf : ∀ i, Primrec fun a ↦ f a i) : Primrec f :=
  Primrec.fin_curry.2 ((Primrec.fin_curry₁.2 hf).swap)

private lemma isMuRecTuple_partMinZero {n : ℕ} {g : PartFn (n + 1)} (hg : IsMuRecTuple g) :
    IsMuRecTuple (partMinZero g) := by
  let gv : Fin (n + 1) → (Fin n → ℕ) → ℕ := fun i y ↦ Fin.cases 0 (fun j ↦ y j) i
  refine .of_eq (IsMuRecTuple.comp (.min hg) (g := fun i y ↦ Part.some (gv i y)) fun i ↦ ?_)
    fun y ↦ ?_
  · cases i using Fin.cases with
    | zero => exact (IsPrimrecTuple.const n 0).isMuRecTuple
    | succ j => exact (IsPrimrecTuple.proj n j).isMuRecTuple
  · rw [partMinZero_def, partComp_some_right]; congr 1

private lemma mem_partMinZero_of_find {n : ℕ} {g : PartFn (n + 1)} {y : Fin n → ℕ}
    [DecidablePred fun k ↦ 0 ∈ g (Fin.cons k y)]
    (hex : ∃ k, 0 ∈ g (Fin.cons k y))
    (hdom : ∀ j < Nat.find hex, ∃ v, v ∈ g (Fin.cons j y)) :
    Nat.find hex ∈ partMinZero g y := by
  rw [mem_partMinZero_iff]
  refine ⟨Nat.find_spec hex, fun j hj ↦ ?_⟩
  obtain ⟨v, hv⟩ := hdom j hj
  exact ⟨v, fun hv0 ↦ Nat.find_min hex hj (hv0 ▸ hv), hv⟩

private lemma isMuRecTuple_compFin {k n : ℕ} {g : PartFn k} (hg : IsMuRecTuple g)
    {args : Fin k → (Fin n → ℕ) → ℕ} (hargs : ∀ i, Primrec (args i)) :
    IsMuRecTuple fun x ↦ g fun i ↦ args i x :=
  isMuRecTuple_iff_partrec.2
    ((isMuRecTuple_iff_partrec.1 hg).comp (primrec_fin_lambda hargs).to_comp)

private lemma isMuRecTuple_comp1 {n : ℕ} {g : ℕ → Part ℕ}
    (hg : IsMuRecTuple fun args : Fin 1 → ℕ ↦ g (args 0)) {a : (Fin n → ℕ) → ℕ} (ha : Primrec a) :
    IsMuRecTuple fun x : Fin n → ℕ ↦ g (a x) :=
  (isMuRecTuple_compFin hg (args := fun _ ↦ a) fun _ ↦ ha).of_eq fun _ ↦ rfl

private lemma isMuRecTuple_comp2 {n : ℕ} {g : ℕ → ℕ → Part ℕ}
    (hg : IsMuRecTuple fun args : Fin 2 → ℕ ↦ g (args 0) (args 1))
    {a b : (Fin n → ℕ) → ℕ} (ha : Primrec a) (hb : Primrec b) :
    IsMuRecTuple fun x : Fin n → ℕ ↦ g (a x) (b x) :=
  (isMuRecTuple_compFin hg (args := ![a, b]) fun i ↦ by fin_cases i <;> assumption).of_eq
    fun _ ↦ rfl

private lemma isMuRecTuple_comp3 {n : ℕ} {g : ℕ → ℕ → ℕ → Part ℕ}
    (hg : IsMuRecTuple fun args : Fin 3 → ℕ ↦ g (args 0) (args 1) (args 2))
    {a b c : (Fin n → ℕ) → ℕ} (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
    IsMuRecTuple fun x : Fin n → ℕ ↦ g (a x) (b x) (c x) :=
  (isMuRecTuple_compFin hg (args := ![a, b, c]) fun i ↦ by fin_cases i <;> assumption).of_eq
    fun _ ↦ rfl

private lemma isMuRecTuple_comp4 {n : ℕ} {g : ℕ → ℕ → ℕ → ℕ → Part ℕ}
    (hg : IsMuRecTuple fun args : Fin 4 → ℕ ↦ g (args 0) (args 1) (args 2) (args 3))
    {a b c d : (Fin n → ℕ) → ℕ} (ha : Primrec a) (hb : Primrec b) (hc : Primrec c)
    (hd : Primrec d) :
    IsMuRecTuple fun x : Fin n → ℕ ↦ g (a x) (b x) (c x) (d x) :=
  (isMuRecTuple_compFin hg (args := ![a, b, c, d]) fun i ↦ by fin_cases i <;> assumption).of_eq
    fun _ ↦ rfl

private lemma isMuRecTuple_universalRec1 {n : ℕ} {e x : (Fin n → ℕ) → ℕ}
    (he : Primrec e) (hx : Primrec x) :
    IsMuRecTuple fun a : Fin n → ℕ ↦ universalRecFn 1 (e a) (fun _ ↦ x a) := by
  have harg : Primrec fun a : Fin n → ℕ ↦
      (Fin.cons (e a) (Fin.cons (x a) Fin.elim0) : Fin 2 → ℕ) :=
    primrec_fin_lambda fun i ↦ by fin_cases i <;> assumption
  refine isMuRecTuple_iff_partrec.2
    (((partrec_universalRecFn 1).comp harg.to_comp).of_eq fun a ↦ ?_)
  congr 1; ext i; rw [Fin.eq_zero i]; rfl

private lemma isMuRecTuple_bind {n : ℕ} {f : PartFn n} {g : (Fin n → ℕ) → ℕ →. ℕ}
    (hf : IsMuRecTuple f)
    (hg : IsMuRecTuple fun args : Fin (n + 1) → ℕ ↦ g (Fin.tail args) (args 0)) :
    IsMuRecTuple fun x : Fin n → ℕ ↦ (f x).bind (g x) := by
  refine isMuRecTuple_iff_partrec.2 ((isMuRecTuple_iff_partrec.1 hf).bind ?_)
  have harg : Primrec fun p : (Fin n → ℕ) × ℕ ↦ (Fin.cons p.2 p.1 : Fin (n + 1) → ℕ) :=
    primrec_fin_lambda fun i ↦ by
      cases i using Fin.cases with
      | zero => exact Primrec.snd
      | succ j => exact (primrec_finApp j).comp Primrec.fst
  exact ((isMuRecTuple_iff_partrec.1 hg).comp harg.to_comp).to₂

private lemma isMuRecTuple_map {n : ℕ} {f : PartFn n} {g : (Fin n → ℕ) → ℕ → ℕ}
    (hf : IsMuRecTuple f) (hg : Primrec fun p : (Fin n → ℕ) × ℕ ↦ g p.1 p.2) :
    IsMuRecTuple fun x : Fin n → ℕ ↦ (f x).map (g x) :=
  isMuRecTuple_iff_partrec.2 ((isMuRecTuple_iff_partrec.1 hf).map hg.to_comp.to₂)

/-! ### Candidate error verification `achievesError` (`\AchievesError`, Eq. (188)–(189)) -/

/-- Step partial function for `achievesError` on `(i, c, cH, b)`: returns `0` once `lh(c) ≤ i` or
when `φ¹(Λ((c)_i, c_H), b + 2) <_ℚ ⟨0, 1, 2^{b + 1}⟩`, and `1` otherwise. -/
noncomputable def achievesErrorStep : PartFn 4 :=
  fun args ↦
    if classicalPrimeEncoding.lh (args 1) ≤ args 0 then Part.some 0
    else
      (universalRecFn 1
        (lambdaMaxCode (classicalPrimeEncoding.proj (args 1) (args 0)) (args 2))
        (fun _ ↦ args 3 + 2)).map fun q ↦
          if ratLtBool q (ratDyadicCode 0 (args 3 + 1)) then 0 else 1

/-- Definitional unfolding of `achievesErrorStep`. -/
theorem achievesErrorStep_def (args : Fin 4 → ℕ) :
    achievesErrorStep args =
      if classicalPrimeEncoding.lh (args 1) ≤ args 0 then Part.some 0
      else
        (universalRecFn 1
          (lambdaMaxCode (classicalPrimeEncoding.proj (args 1) (args 0)) (args 2))
          (fun _ ↦ args 3 + 2)).map fun q ↦
            if ratLtBool q (ratDyadicCode 0 (args 3 + 1)) then 0 else 1 := rfl

/-- `achievesErrorStep` is a 4-ary $\mu$-recursive partial function. -/
theorem isMuRecTuple_achievesErrorStep : IsMuRecTuple achievesErrorStep := by
  have hcond : PrimrecPred fun args : Fin 4 → ℕ ↦ classicalPrimeEncoding.lh (args 1) ≤ args 0 :=
    Primrec.nat_le.comp (classicalPrimeEncoding.primrec_lh.comp (primrec_finApp 1))
      (primrec_finApp 0)
  have he : Primrec fun args : Fin 4 → ℕ ↦
      lambdaMaxCode (classicalPrimeEncoding.proj (args 1) (args 0)) (args 2) :=
    primrec₂_lambdaMaxCode.comp
      (classicalPrimeEncoding.primrec_proj (primrec_finApp 1) (primrec_finApp 0))
      (primrec_finApp 2)
  have hx : Primrec fun args : Fin 4 → ℕ ↦ args 3 + 2 :=
    Primrec.nat_add.comp (primrec_finApp 3) (Primrec.const 2)
  have hdyad : Primrec fun args : Fin 4 → ℕ ↦ ratDyadicCode 0 (args 3 + 1) :=
    primrec_ratDyadic0 (Primrec.succ.comp (primrec_finApp 3))
  have helse := isMuRecTuple_map
    (g := fun args q ↦ if ratLtBool q (ratDyadicCode 0 (args 3 + 1)) then 0 else 1)
    (isMuRecTuple_universalRec1 he hx)
    (primrec_iteBool01 (primrec₂_ratLtBool.comp Primrec.snd (hdyad.comp Primrec.fst)))
  refine isMuRecTuple_iff_partrec.2
    ((Partrec.cond hcond.decide.to_comp (Computable.const 0).partrec
      (isMuRecTuple_iff_partrec.1 helse)).of_eq fun args ↦ ?_)
  by_cases h : classicalPrimeEncoding.lh (args 1) ≤ args 0 <;> simp [achievesErrorStep, h]

/-- Candidate error verification function `\AchievesError(c, c_H, b)` (Eq. (188)–(189)): returns
the least index `i < lh(c)` such that `φ¹(Λ((c)_i, c_H), b + 2) <_ℚ ⟨0, 1, 2^{b + 1}⟩`, or
`lh(c)` when no such index exists. -/
noncomputable def achievesError (c cH b : ℕ) : Part ℕ :=
  partMinZero achievesErrorStep (Fin.cons c (Fin.cons cH (Fin.cons b Fin.elim0)))

/-- Definitional unfolding of `achievesError`. -/
theorem achievesError_def (c cH b : ℕ) :
    achievesError c cH b =
      partMinZero achievesErrorStep (Fin.cons c (Fin.cons cH (Fin.cons b Fin.elim0))) := rfl

/-- `achievesError` is a ternary $\mu$-recursive partial function. -/
theorem isMuRecTuple_achievesError :
    IsMuRecTuple fun args : Fin 3 → ℕ ↦ achievesError (args 0) (args 1) (args 2) :=
  (isMuRecTuple_partMinZero isMuRecTuple_achievesErrorStep).of_eq fun args ↦ by
    rw [achievesError_def]; congr 1; ext i; fin_cases i <;> rfl

attribute [local irreducible] achievesError

private lemma achievesErrorStep_of_ge {i c cH b : ℕ} (hi : classicalPrimeEncoding.lh c ≤ i) :
    achievesErrorStep (Fin.cons i (Fin.cons c (Fin.cons cH (Fin.cons b Fin.elim0)))) =
      Part.some 0 := by
  rw [achievesErrorStep_def]; simp only [Fin.cons_zero, Fin.cons_one]
  exact ite_eq_left_iff.2 fun hnot ↦ absurd hi hnot

private lemma achievesErrorStep_of_lt {i c cH b : ℕ} (hi : i < classicalPrimeEncoding.lh c) :
    achievesErrorStep (Fin.cons i (Fin.cons c (Fin.cons cH (Fin.cons b Fin.elim0)))) =
      (universalRecFn 1 (lambdaMaxCode (classicalPrimeEncoding.proj c i) cH)
        (fun _ ↦ b + 2)).map fun q ↦
          if ratLtBool q (ratDyadicCode 0 (b + 1)) then 0 else 1 := by
  rw [achievesErrorStep_def]; simp only [Fin.cons_zero, Fin.cons_one]
  exact ite_eq_right_iff.2 fun hle ↦ absurd hi (Nat.not_lt_of_ge hle)

private lemma lambdaMax_approx_of_isCodeC {M N m n cH code k : ℕ} (hM : 0 < M) (hN : 0 < N)
    (hm : 0 < m) (hn : 0 < n) {W : InformationTheory.DiscreteChannel (Fin M) (Fin N)}
    (hW : IsCodeOfChannel cH W) (hcode : isCodeC code M N m n) :
    ∃ q ∈ universalRecFn 1 (lambdaMaxCode code cH) (fun _ ↦ k),
      isRat q ∧
        |InformationTheory.maxBlockError W (decodeBlockCode code M N n m hM hN hm hn) -
          (ratVal q : ℝ)| < (1 : ℝ) / ((2 : ℝ) ^ k) := by
  obtain ⟨hcom, hval⟩ :=
    lambdaMaxCode_spec hM hN hm hn hW (decodeBlockCode code M N n m hM hN hm hn)
  rw [codeC_decodeBlockCode hM hN hm hn hcode] at hcom hval
  obtain ⟨q, hq_mem, hq_rat, hq_err⟩ := isCom_spec hcom k
  rw [hval] at hq_err; exact ⟨q, hq_mem, hq_rat, hq_err⟩

/-- Any index returned by `achievesError c cH b` satisfies `idx ≤ classicalPrimeEncoding.lh c`. -/
theorem achievesError_le_lh {c cH b idx : ℕ} (hidx : idx ∈ achievesError c cH b) :
    idx ≤ classicalPrimeEncoding.lh c := by
  by_contra hgt
  rw [achievesError_def, mem_partMinZero_iff] at hidx
  obtain ⟨v, hv_ne, hv_mem⟩ := hidx.2 (classicalPrimeEncoding.lh c) (Nat.lt_of_not_ge hgt)
  rw [achievesErrorStep_of_ge le_rfl, Part.mem_some_iff] at hv_mem
  exact hv_ne hv_mem

/-- Specification of `achievesError`: when every entry `(c)_i` (`i < lh(c)`) is a valid
`(M, N, m, n)` block code and `IsCodeOfChannel cH W`:
1. If `idx ∈ achievesError c cH b` satisfies `idx < lh(c)`, the decoded block code at `idx` has
   maximum block error strictly below `2^{-b}`.
2. If `idx ∈ achievesError c cH b` equals `lh(c)`, no entry `(c)_i` (`i < lh(c)`) has maximum block
   error strictly below `2^{-(b + 2)}`. -/
theorem achievesError_spec {M N m n cH c b idx : ℕ} (hM : 0 < M) (hN : 0 < N) (hm : 0 < m)
    (hn : 0 < n) {W : InformationTheory.DiscreteChannel (Fin M) (Fin N)}
    (hW : IsCodeOfChannel cH W)
    (hc : ∀ i < classicalPrimeEncoding.lh c, isCodeC (classicalPrimeEncoding.proj c i) M N m n)
    (hidx : idx ∈ achievesError c cH b) :
    (idx < classicalPrimeEncoding.lh c →
      InformationTheory.maxBlockError W
        (decodeBlockCode (classicalPrimeEncoding.proj c idx) M N n m hM hN hm hn) <
        (1 : ℝ) / ((2 : ℝ) ^ b)) ∧
    (idx = classicalPrimeEncoding.lh c →
      ∀ i < classicalPrimeEncoding.lh c,
        ¬ (InformationTheory.maxBlockError W
            (decodeBlockCode (classicalPrimeEncoding.proj c i) M N n m hM hN hm hn) <
            (1 : ℝ) / ((2 : ℝ) ^ (b + 2)))) := by
  rw [achievesError_def, mem_partMinZero_iff] at hidx
  refine ⟨fun hlt ↦ ?_, fun heq i hi herr_lt ↦ ?_⟩
  · have hstep := hidx.1; rw [achievesErrorStep_of_lt hlt, Part.mem_map_iff] at hstep
    obtain ⟨q, hq_mem, hq_ite⟩ := hstep
    have hlt_rat : ratLt q (ratDyadicCode 0 (b + 1)) := by
      apply (ratLtBool_eq_true_iff _ _).1
      by_contra hfalse; rw [ite_eq_right_iff.2 fun h ↦ absurd h hfalse] at hq_ite; omega
    obtain ⟨q', hq'_mem, _, hq'_err⟩ :=
      lambdaMax_approx_of_isCodeC hM hN hm hn hW (hc idx hlt) (k := b + 2)
    obtain rfl : q = q' := Part.mem_unique hq_mem hq'_mem
    exact lemma15_part4 (by simpa [ratVal_ratDyadicCode] using (Rat.cast_lt (K := ℝ).2 hlt_rat.2.2))
      hq'_err
  · subst heq; obtain ⟨v, hv_ne, hv_mem⟩ := hidx.2 i hi
    rw [achievesErrorStep_of_lt hi, Part.mem_map_iff] at hv_mem
    obtain ⟨q, hq_mem, hq_ite⟩ := hv_mem
    obtain ⟨q', hq'_mem, hq'_rat, hq'_err⟩ :=
      lambdaMax_approx_of_isCodeC hM hN hm hn hW (hc i hi) (k := b + 2)
    obtain rfl : q = q' := Part.mem_unique hq_mem hq'_mem
    have hlt : ratLt q (ratDyadicCode 0 (b + 1)) := ⟨hq'_rat, isRat_ratDyadicCode 0 (b + 1),
      Rat.cast_lt (K := ℝ).1 (by simpa [ratVal_ratDyadicCode] using lemma15_part3 herr_lt hq'_err)⟩
    have hbool := (ratLtBool_eq_true_iff _ _).2 hlt
    rw [hbool] at hq_ite; exact hv_ne (by simpa using hq_ite.symm)

/-- Existence of a witness index `< lh(c)` in `achievesError c cH b` whenever some code in `c`
achieves maximum block error strictly below `2^{-(b + 2)}`. -/
theorem exists_achievesError_lt_of_exists_lt {M N m n cH c b : ℕ} (hM : 0 < M) (hN : 0 < N)
    (hm : 0 < m) (hn : 0 < n) {W : InformationTheory.DiscreteChannel (Fin M) (Fin N)}
    (hW : IsCodeOfChannel cH W)
    (hc : ∀ i < classicalPrimeEncoding.lh c, isCodeC (classicalPrimeEncoding.proj c i) M N m n)
    (hex : ∃ i < classicalPrimeEncoding.lh c,
      InformationTheory.maxBlockError W
        (decodeBlockCode (classicalPrimeEncoding.proj c i) M N n m hM hN hm hn) <
        (1 : ℝ) / ((2 : ℝ) ^ (b + 2))) :
    ∃ idx ∈ achievesError c cH b, idx < classicalPrimeEncoding.lh c := by
  classical
  obtain ⟨i₀, hi₀_lt, hi₀_err⟩ := hex
  have h0_i₀ : 0 ∈ achievesErrorStep
      (Fin.cons i₀ (Fin.cons c (Fin.cons cH (Fin.cons b Fin.elim0)))) := by
    obtain ⟨q, hq_mem, hq_rat, hq_err⟩ :=
      lambdaMax_approx_of_isCodeC hM hN hm hn hW (hc i₀ hi₀_lt) (k := b + 2)
    have hq_lt_q : ratVal q < ratVal (ratDyadicCode 0 (b + 1)) := by
      apply Rat.cast_lt (K := ℝ).1
      simpa [ratVal_ratDyadicCode] using lemma15_part3 hi₀_err hq_err
    have hbool : ratLtBool q (ratDyadicCode 0 (b + 1)) = true :=
      (ratLtBool_eq_true_iff _ _).2 ⟨hq_rat, isRat_ratDyadicCode 0 (b + 1), hq_lt_q⟩
    rw [achievesErrorStep_of_lt hi₀_lt, Part.mem_map_iff]
    exact ⟨q, hq_mem, ite_eq_left_iff.2 fun hnot ↦ absurd hbool hnot⟩
  have hex_zero : ∃ i, 0 ∈ achievesErrorStep
      (Fin.cons i (Fin.cons c (Fin.cons cH (Fin.cons b Fin.elim0)))) := ⟨i₀, h0_i₀⟩
  have hidx_lt : Nat.find hex_zero < classicalPrimeEncoding.lh c :=
    lt_of_le_of_lt (Nat.find_min' hex_zero h0_i₀) hi₀_lt
  refine ⟨Nat.find hex_zero, ?_, hidx_lt⟩
  rw [achievesError_def]; refine mem_partMinZero_of_find hex_zero fun j hj ↦ ?_
  obtain ⟨q, hq_mem, _⟩ :=
    lambdaMax_approx_of_isCodeC hM hN hm hn hW (hc j (lt_trans hj hidx_lt)) (k := b + 2)
  exact ⟨if ratLtBool q (ratDyadicCode 0 (b + 1)) then 0 else 1,
    by rw [achievesErrorStep_of_lt (lt_trans hj hidx_lt), Part.mem_map_iff]; exact ⟨q, hq_mem, rfl⟩⟩

/-! ### Candidate enumeration, minimum blocklength, and `FindCode` (Section V.H) -/

/-- Enumeration `C(c_H, c_R, n)` of candidate `(⌈2^{n · rat(c_R)}⌉, n)` block codes for the DMC
encoded by `c_H` (Eq. (198)). -/
noncomputable def candidateCodes (cH cR n : ℕ) : Part ℕ :=
  codes (rowNumber cH) (columnNumber cH) (messageNumber n cR) n

/-- Definitional unfolding of `candidateCodes`. -/
theorem candidateCodes_def (cH cR n : ℕ) :
    candidateCodes cH cR n =
      codes (rowNumber cH) (columnNumber cH) (messageNumber n cR) n := rfl

/-- `candidateCodes` is a ternary $\mu$-recursive partial function. -/
theorem isMuRecTuple_candidateCodes :
    IsMuRecTuple fun args : Fin 3 → ℕ ↦ candidateCodes (args 0) (args 1) (args 2) :=
  isMuRecTuple_comp4 isMuRecTuple_codes
    (primrec_rowNumber.comp (primrec_finApp 0))
    (primrec_columnNumber.comp (primrec_finApp 0))
    (primrec₂_messageNumber.comp (primrec_finApp 2) (primrec_finApp 1))
    (primrec_finApp 2)

attribute [local irreducible] candidateCodes

/-- Step partial function for `minLength` on `(k, cH, cR, cEps)` testing blocklength `n = k + 1`:
returns `0` when `AchievesError(C(c_H, c_R, k + 1), c_H, BLB(c_ε)) < lh(C(c_H, c_R, k + 1))` and
`1` otherwise. -/
noncomputable def minLengthStep : PartFn 4 :=
  fun args ↦
    (candidateCodes (args 1) (args 2) (args 0 + 1)).bind fun cList ↦
      (blb (args 3)).bind fun b ↦
        (achievesError cList (args 1) b).map fun idx ↦
          if idx < classicalPrimeEncoding.lh cList then 0 else 1

/-- Definitional unfolding of `minLengthStep`. -/
theorem minLengthStep_def (args : Fin 4 → ℕ) :
    minLengthStep args =
      (candidateCodes (args 1) (args 2) (args 0 + 1)).bind fun cList ↦
        (blb (args 3)).bind fun b ↦
          (achievesError cList (args 1) b).map fun idx ↦
            if idx < classicalPrimeEncoding.lh cList then 0 else 1 := rfl

/-- `minLengthStep` is a 4-ary $\mu$-recursive partial function. -/
theorem isMuRecTuple_minLengthStep : IsMuRecTuple minLengthStep := by
  have hcand := isMuRecTuple_comp3 isMuRecTuple_candidateCodes
    (primrec_finApp (n := 4) 1) (primrec_finApp (n := 4) 2)
    (Primrec.succ.comp (primrec_finApp (n := 4) 0))
  have hblb := isMuRecTuple_comp1 isMuRecTuple_blb (primrec_finApp (n := 5) 4)
  have hach := isMuRecTuple_comp3 isMuRecTuple_achievesError
    (primrec_finApp (n := 6) 1) (primrec_finApp (n := 6) 3) (primrec_finApp (n := 6) 0)
  have hmap : Primrec fun p : (Fin 6 → ℕ) × ℕ ↦
      if p.2 < classicalPrimeEncoding.lh (p.1 1) then 0 else 1 :=
    Primrec.ite (Primrec.nat_lt.comp Primrec.snd
      (classicalPrimeEncoding.primrec_lh.comp ((primrec_finApp 1).comp Primrec.fst)))
      (Primrec.const 0) (Primrec.const 1)
  exact isMuRecTuple_bind hcand (isMuRecTuple_bind hblb (isMuRecTuple_map hach hmap))

/-- Minimum blocklength search `\MinLength(c_H, c_R, c_ε)` (Eq. (199)) over positive blocklengths
`n = k + 1 ≥ 1`, returning the least `n ≥ 1` at which `candidateCodes cH cR n` contains a block code
passing `achievesError` at tolerance parameter `blb cEps`. -/
noncomputable def minLength (cH cR cEps : ℕ) : Part ℕ :=
  (partMinZero minLengthStep (Fin.cons cH (Fin.cons cR (Fin.cons cEps Fin.elim0)))).map (· + 1)

/-- Definitional unfolding of `minLength`. -/
theorem minLength_def (cH cR cEps : ℕ) :
    minLength cH cR cEps =
      (partMinZero minLengthStep (Fin.cons cH (Fin.cons cR (Fin.cons cEps Fin.elim0)))).map
        (· + 1) := rfl

/-- `minLength` is a ternary $\mu$-recursive partial function. -/
theorem isMuRecTuple_minLength :
    IsMuRecTuple fun args : Fin 3 → ℕ ↦ minLength (args 0) (args 1) (args 2) := by
  have hmin : IsMuRecTuple fun args : Fin 3 → ℕ ↦
      partMinZero minLengthStep
        (Fin.cons (args 0) (Fin.cons (args 1) (Fin.cons (args 2) Fin.elim0))) :=
    (isMuRecTuple_partMinZero isMuRecTuple_minLengthStep).of_eq fun args ↦ by
      congr 1; ext i; fin_cases i <;> rfl
  exact isMuRecTuple_map hmin (Primrec.succ.comp Primrec.snd)

attribute [local irreducible] minLength

private def castBlockCodeDims {M N n₁ n₂ m₁ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂)
    (C : InformationTheory.ChannelBlockCode (Fin M) (Fin N) n₁ m₁) :
    InformationTheory.ChannelBlockCode (Fin M) (Fin N) n₂ m₂ := by
  subst hn hm; exact C

private lemma maxBlockError_castBlockCodeDims {M N n₁ n₂ m₁ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂)
    (W : InformationTheory.DiscreteChannel (Fin M) (Fin N))
    (C : InformationTheory.ChannelBlockCode (Fin M) (Fin N) n₁ m₁) :
    InformationTheory.maxBlockError W (castBlockCodeDims hn hm C) =
      InformationTheory.maxBlockError W C := by
  subst hn hm; rfl

private lemma all_proj_encodeSeq_isCodeC {M N m n : ℕ} {l : List ℕ}
    (hl : ∀ c ∈ l, isCodeC c M N m n) :
    ∀ i < classicalPrimeEncoding.lh (classicalPrimeEncoding.encodeSeq l),
      isCodeC (classicalPrimeEncoding.proj (classicalPrimeEncoding.encodeSeq l) i) M N m n := by
  intro i hi; rw [classicalPrimeEncoding.lh_encodeSeq] at hi
  have hproj : classicalPrimeEncoding.proj (classicalPrimeEncoding.encodeSeq l) i = l[i] := by
    simpa using classicalPrimeEncoding.proj_encodeSeq l ⟨i, hi⟩
  rw [hproj]; exact hl l[i] (List.getElem_mem hi)

private lemma exists_achievesError_of_isCodeC {M N m n cH c b : ℕ} (hM : 0 < M) (hN : 0 < N)
    (hm : 0 < m) (hn : 0 < n) {W : InformationTheory.DiscreteChannel (Fin M) (Fin N)}
    (hW : IsCodeOfChannel cH W)
    (hc : ∀ i < classicalPrimeEncoding.lh c, isCodeC (classicalPrimeEncoding.proj c i) M N m n) :
    ∃ idx, idx ∈ achievesError c cH b := by
  classical
  have h0 : 0 ∈ achievesErrorStep
      (Fin.cons (classicalPrimeEncoding.lh c) (Fin.cons c (Fin.cons cH (Fin.cons b Fin.elim0)))) :=
    by rw [achievesErrorStep_of_ge le_rfl]; exact Part.mem_some 0
  have hex : ∃ i, 0 ∈ achievesErrorStep
      (Fin.cons i (Fin.cons c (Fin.cons cH (Fin.cons b Fin.elim0)))) := ⟨_, h0⟩
  refine ⟨Nat.find hex, ?_⟩
  rw [achievesError_def]; refine mem_partMinZero_of_find hex fun r hr ↦ ?_
  have hr_lt := lt_of_lt_of_le hr (Nat.find_min' hex h0)
  obtain ⟨q, hq_mem, _⟩ := lambdaMax_approx_of_isCodeC hM hN hm hn hW (hc r hr_lt) (k := b + 2)
  exact ⟨if ratLtBool q (ratDyadicCode 0 (b + 1)) then 0 else 1,
    by rw [achievesErrorStep_of_lt hr_lt, Part.mem_map_iff]; exact ⟨q, hq_mem, rfl⟩⟩

/-- Convergence and witness property of `minLength`: for any finite DMC `W` with `0 < M`, `0 < N`,
`IsCodeOfChannel cH W`, `0 < infoCapacity W`, valid rational rate code `cR` with
`0 < (ratVal cR : ℝ) < infoCapacity W`, and valid rational tolerance code `cEps` with
`0 < ratVal cEps`, `minLength cH cR cEps` converges to some `n ≥ 1` satisfying
`0 ∈ minLengthStep (n - 1, cH, cR, cEps)`. -/
theorem minLength_spec {M N cH cR cEps : ℕ} (hM : 0 < M) (hN : 0 < N)
    {W : InformationTheory.DiscreteChannel (Fin M) (Fin N)} (hW : IsCodeOfChannel cH W)
    (_hCap : 0 < InformationTheory.infoCapacity W) (hRRat : isRat cR) (hRPos : 0 < ratVal cR)
    (hRCap : (ratVal cR : ℝ) < InformationTheory.infoCapacity W)
    (hEpsRat : isRat cEps) (hEpsPos : 0 < ratVal cEps) :
    ∃ n ∈ minLength cH cR cEps,
      1 ≤ n ∧
      0 ∈ minLengthStep
        (Fin.cons (n - 1) (Fin.cons cH (Fin.cons cR (Fin.cons cEps Fin.elim0)))) := by
  classical
  obtain ⟨b, hb_mem, _⟩ := blb_spec hEpsRat hEpsPos
  obtain ⟨n₀, C₀, hn₀_pos, hC₀_err⟩ :=
    exists_ceil_blockCode_maxBlockError_lt hM hN W (by exact_mod_cast hRPos) hRCap b
  let k₀ := n₀ - 1
  have hk₀_succ : n₀ = k₀ + 1 := (Nat.sub_add_cancel hn₀_pos).symm
  have hstep_dom : ∀ j : ℕ,
      ∃ v, v ∈ minLengthStep
        (Fin.cons j (Fin.cons cH (Fin.cons cR (Fin.cons cEps Fin.elim0)))) := by
    intro j
    obtain ⟨l, hl_mem, _, _, hl_code, _⟩ :=
      exists_codes_of_pos hM hN (messageNumber_pos hRRat) (Nat.succ_pos j)
    let cList := classicalPrimeEncoding.encodeSeq l
    obtain ⟨idx, hidx_mem⟩ := exists_achievesError_of_isCodeC hM hN (messageNumber_pos hRRat)
      (Nat.succ_pos j) hW (all_proj_encodeSeq_isCodeC hl_code) (b := b)
    refine ⟨if idx < classicalPrimeEncoding.lh cList then 0 else 1, ?_⟩
    rw [minLengthStep_def, Part.mem_bind_iff]; simp only [Fin.cons_zero, Fin.cons_one]
    refine ⟨cList, by rw [candidateCodes_def, hW.rowNumber_eq, hW.columnNumber_eq]; exact hl_mem,
      ?_⟩
    rw [Part.mem_bind_iff]; refine ⟨b, hb_mem, ?_⟩
    rw [Part.mem_map_iff]; exact ⟨idx, hidx_mem, rfl⟩
  have h0_k₀ : 0 ∈ minLengthStep
      (Fin.cons k₀ (Fin.cons cH (Fin.cons cR (Fin.cons cEps Fin.elim0)))) := by
    have hm_eq : ⌈(2 : ℝ) ^ ((n₀ : ℝ) * (ratVal cR : ℝ))⌉₊ = messageNumber (k₀ + 1) cR := by
      rw [hk₀_succ, ← messageNumber_eq_natCeil hRRat hRPos]
    let C₀' := castBlockCodeDims hk₀_succ hm_eq C₀
    have hC₀'_err : InformationTheory.maxBlockError W C₀' < (1 : ℝ) / ((2 : ℝ) ^ (b + 2)) := by
      dsimp only [C₀']; rwa [maxBlockError_castBlockCodeDims]
    obtain ⟨l, hl_mem, _, _, hl_code, hl_all⟩ :=
      exists_codes_of_pos hM hN (messageNumber_pos hRRat) (Nat.succ_pos k₀)
    let cList := classicalPrimeEncoding.encodeSeq l
    obtain ⟨i₀, hi₀_lt, hi₀_eq⟩ := List.mem_iff_getElem.1 (hl_all C₀')
    have hi₀_lh : i₀ < classicalPrimeEncoding.lh cList := by
      dsimp only [cList]; rwa [classicalPrimeEncoding.lh_encodeSeq]
    have hproj_i₀ : classicalPrimeEncoding.proj cList i₀ = codeC C₀' := by
      dsimp only [cList]; simpa [hi₀_eq] using classicalPrimeEncoding.proj_encodeSeq l ⟨i₀, hi₀_lt⟩
    obtain ⟨idx, hidx_mem, hidx_lt⟩ := exists_achievesError_lt_of_exists_lt hM hN
      (messageNumber_pos hRRat) (Nat.succ_pos k₀) hW (all_proj_encodeSeq_isCodeC hl_code)
      ⟨i₀, hi₀_lh, by rwa [hproj_i₀, decodeBlockCode_codeC]⟩
    rw [minLengthStep_def, Part.mem_bind_iff]; simp only [Fin.cons_zero, Fin.cons_one]
    refine ⟨cList, by rw [candidateCodes_def, hW.rowNumber_eq, hW.columnNumber_eq]; exact hl_mem,
      ?_⟩
    rw [Part.mem_bind_iff]; refine ⟨b, hb_mem, ?_⟩
    rw [Part.mem_map_iff]; exact ⟨idx, hidx_mem, ite_eq_left_iff.2 fun hnot ↦ absurd hidx_lt hnot⟩
  have hex_k : ∃ k, 0 ∈ minLengthStep
      (Fin.cons k (Fin.cons cH (Fin.cons cR (Fin.cons cEps Fin.elim0)))) := ⟨k₀, h0_k₀⟩
  let kStar := Nat.find hex_k
  refine ⟨kStar + 1, ?_, Nat.le_add_left 1 kStar, by simpa [kStar] using Nat.find_spec hex_k⟩
  rw [minLength_def, Part.mem_map_iff]
  exact ⟨kStar, mem_partMinZero_of_find hex_k fun j _ ↦ hstep_dom j, rfl⟩

/-- Code-finding partial recursive algorithm `\FindCode(c_H, c_R, c_ε)` (Eq. (200)): selects the
minimal positive blocklength `n ∈ minLength cH cR cEps`, enumerates
`cList ∈ candidateCodes cH cR n`, computes `b ∈ blb cEps` and `idx ∈ achievesError cList cH b`,
and projects the winning block code encoding `classicalPrimeEncoding.proj cList idx`. -/
noncomputable def findCode (cH cR cEps : ℕ) : Part ℕ :=
  (minLength cH cR cEps).bind fun n ↦
    (candidateCodes cH cR n).bind fun cList ↦
      (blb cEps).bind fun b ↦
        (achievesError cList cH b).map fun idx ↦
          classicalPrimeEncoding.proj cList idx

/-- Definitional unfolding of `findCode`. -/
theorem findCode_def (cH cR cEps : ℕ) :
    findCode cH cR cEps =
      (minLength cH cR cEps).bind fun n ↦
        (candidateCodes cH cR n).bind fun cList ↦
          (blb cEps).bind fun b ↦
            (achievesError cList cH b).map fun idx ↦
              classicalPrimeEncoding.proj cList idx := rfl

/-- `findCode` is a ternary $\mu$-recursive partial function. -/
theorem isMuRecTuple_findCode :
    IsMuRecTuple fun args : Fin 3 → ℕ ↦ findCode (args 0) (args 1) (args 2) := by
  have hcand := isMuRecTuple_comp3 isMuRecTuple_candidateCodes
    (primrec_finApp (n := 4) 1) (primrec_finApp (n := 4) 2) (primrec_finApp (n := 4) 0)
  have hblb := isMuRecTuple_comp1 isMuRecTuple_blb (primrec_finApp (n := 5) 4)
  have hach := isMuRecTuple_comp3 isMuRecTuple_achievesError
    (primrec_finApp (n := 6) 1) (primrec_finApp (n := 6) 3) (primrec_finApp (n := 6) 0)
  have hproj : Primrec fun p : (Fin 6 → ℕ) × ℕ ↦
      classicalPrimeEncoding.proj (p.1 1) p.2 :=
    classicalPrimeEncoding.primrec₂_proj.comp ((primrec_finApp 1).comp Primrec.fst) Primrec.snd
  exact isMuRecTuple_bind isMuRecTuple_minLength
    (isMuRecTuple_bind hcand (isMuRecTuple_bind hblb (isMuRecTuple_map hach hproj)))

attribute [local irreducible] findCode

/-- Main correctness theorem for `findCode`: for any finite DMC `W` (`0 < M`, `0 < N`,
`IsCodeOfChannel cH W`) with `0 < infoCapacity W`, any valid rational rate code `cR` with
`0 < (ratVal cR : ℝ) < infoCapacity W`, and any valid rational tolerance code `cEps` with
`0 < ratVal cEps`, `findCode cH cR cEps` halts and outputs a valid block code encoding `cCode`
at some blocklength `n ≥ 1` whose decoded block code achieves rate at least `ratVal cR` and
maximum block error probability strictly below `ratVal cEps`. -/
theorem findCode_spec {M N cH cR cEps : ℕ} (hM : 0 < M) (hN : 0 < N)
    {W : InformationTheory.DiscreteChannel (Fin M) (Fin N)} (hW : IsCodeOfChannel cH W)
    (hCap : 0 < InformationTheory.infoCapacity W) (hRRat : isRat cR) (hRPos : 0 < ratVal cR)
    (hRCap : (ratVal cR : ℝ) < InformationTheory.infoCapacity W)
    (hEpsRat : isRat cEps) (hEpsPos : 0 < ratVal cEps) :
    ∃ cCode ∈ findCode cH cR cEps,
      ∃ (n : ℕ) (hn : 1 ≤ n),
        isCodeC cCode M N (messageNumber n cR) n ∧
        (ratVal cR : ℝ) ≤ Real.logb 2 (messageNumber n cR : ℝ) / (n : ℝ) ∧
        InformationTheory.maxBlockError W
          (decodeBlockCode cCode M N n (messageNumber n cR) hM hN (messageNumber_pos hRRat) hn) <
          (ratVal cEps : ℝ) := by
  obtain ⟨n, hn_mem, hn_ge1, hstep0⟩ :=
    minLength_spec hM hN hW hCap hRRat hRPos hRCap hEpsRat hEpsPos
  rw [minLengthStep_def, Part.mem_bind_iff] at hstep0
  simp only [Fin.cons_zero, Fin.cons_one, Nat.sub_add_cancel hn_ge1] at hstep0
  obtain ⟨cList, hcand_mem, hstep1⟩ := hstep0
  rw [Part.mem_bind_iff] at hstep1; obtain ⟨b, hb_mem, hstep2⟩ := hstep1
  rw [Part.mem_map_iff] at hstep2; obtain ⟨idx, hidx_mem, hite⟩ := hstep2
  have hidx_lt : idx < classicalPrimeEncoding.lh cList := by
    by_contra hnot; rw [ite_eq_right_iff.2 fun h ↦ absurd h hnot] at hite; omega
  obtain ⟨l, hl_mem, _, _, hl_code, _⟩ :=
    exists_codes_of_pos hM hN (messageNumber_pos hRRat) hn_ge1
  obtain rfl : cList = classicalPrimeEncoding.encodeSeq l := Part.mem_unique hcand_mem
    (by rw [candidateCodes_def, hW.rowNumber_eq, hW.columnNumber_eq]; exact hl_mem)
  obtain ⟨herr_lt_pow, _⟩ := achievesError_spec hM hN (messageNumber_pos hRRat) hn_ge1 hW
    (all_proj_encodeSeq_isCodeC hl_code) hidx_mem
  obtain ⟨b', hb'_mem, hb'_lt_eps⟩ := blb_spec hEpsRat hEpsPos
  obtain rfl : b = b' := Part.mem_unique hb_mem hb'_mem
  refine ⟨classicalPrimeEncoding.proj (classicalPrimeEncoding.encodeSeq l) idx, ?_, n, hn_ge1,
    all_proj_encodeSeq_isCodeC hl_code idx hidx_lt,
    rate_le_logb_messageNumber hn_ge1 hRRat hRPos, (herr_lt_pow hidx_lt).trans hb'_lt_eps⟩
  rw [findCode_def, Part.mem_bind_iff]; refine ⟨n, hn_mem, ?_⟩
  rw [Part.mem_bind_iff]; refine ⟨classicalPrimeEncoding.encodeSeq l, hcand_mem, ?_⟩
  rw [Part.mem_bind_iff]; refine ⟨b, hb_mem, ?_⟩
  rw [Part.mem_map_iff]; exact ⟨idx, hidx_mem, rfl⟩

/-- **Existence of a Turing machine solving `FindCode` (Question 3 `\label{q:problem}`)**:
`findCode` is general recursive (`IsGeneralRecursive`), hence computable by a multi-tape Turing
machine. -/
theorem exists_turingMachine_findCode :
    IsGeneralRecursive (fun args : Fin 3 → ℕ ↦ findCode (args 0) (args 1) (args 2)) :=
  (isGeneralRecursive_iff_isMuRecTuple _).2 isMuRecTuple_findCode

/-! ### Extension to computable real error tolerances `ε ∈ ℝ_c` (Section V.I) -/

/-- Step partial function for `rlbAux` on `(n, cEps)`: returns `0` when
`⟨0, 0, 1⟩ <_ℚ φ¹(c_ε, n) -_ℚ ⟨0, 1, 2^n⟩`, and `1` otherwise. -/
noncomputable def rlbStep : PartFn 2 :=
  fun args ↦
    (universalRecFn 1 (args 1) (fun _ ↦ args 0)).map fun q ↦
      if ratLtBool ratZeroCode (ratSub q (ratDyadicCode 0 (args 0))) then 0 else 1

/-- Definitional unfolding of `rlbStep`. -/
theorem rlbStep_def (args : Fin 2 → ℕ) :
    rlbStep args =
      (universalRecFn 1 (args 1) (fun _ ↦ args 0)).map fun q ↦
        if ratLtBool ratZeroCode (ratSub q (ratDyadicCode 0 (args 0))) then 0 else 1 := rfl

/-- `rlbStep` is a binary $\mu$-recursive partial function. -/
theorem isMuRecTuple_rlbStep : IsMuRecTuple rlbStep := by
  have huniv := isMuRecTuple_universalRec1 (primrec_finApp (n := 2) 1) (primrec_finApp (n := 2) 0)
  have hdyad : Primrec fun args : Fin 2 → ℕ ↦ ratDyadicCode 0 (args 0) :=
    primrec_ratDyadic0 (primrec_finApp 0)
  exact isMuRecTuple_map huniv (primrec_iteBool01 (primrec₂_ratLtBool.comp
    (Primrec.const ratZeroCode) (primrec₂_ratSub.comp Primrec.snd (hdyad.comp Primrec.fst))))

/-- Precision search `L(c_ε) = μ n : (⟨0, 0, 1⟩ <_ℚ φ¹(c_ε, n) -_ℚ ⟨0, 1, 2^n⟩)` for `rlb`
(Eq. (211)). -/
noncomputable def rlbAux (cEps : ℕ) : Part ℕ :=
  partMinZero rlbStep (Fin.cons cEps Fin.elim0)

/-- Definitional unfolding of `rlbAux`. -/
theorem rlbAux_def (cEps : ℕ) :
    rlbAux cEps = partMinZero rlbStep (Fin.cons cEps Fin.elim0) := rfl

/-- Rational lower bound `\RLB(c_ε) = φ¹(c_ε, L(c_ε)) -_ℚ ⟨0, 1, 2^{L(c_ε)}⟩` producing a positive
rational lower bound for any positive computable real code `c_ε` (Lemma 17 & Eq. (212)). -/
noncomputable def rlb (cEps : ℕ) : Part ℕ :=
  (rlbAux cEps).bind fun n ↦
    (universalRecFn 1 cEps (fun _ ↦ n)).map fun q ↦
      ratSub q (ratDyadicCode 0 n)

/-- Definitional unfolding of `rlb`. -/
theorem rlb_def (cEps : ℕ) :
    rlb cEps =
      (rlbAux cEps).bind fun n ↦
        (universalRecFn 1 cEps (fun _ ↦ n)).map fun q ↦
          ratSub q (ratDyadicCode 0 n) := rfl

attribute [local irreducible] rlbAux

/-- `rlb` is a unary $\mu$-recursive partial function. -/
theorem isMuRecTuple_rlb : IsMuRecTuple fun args : Fin 1 → ℕ ↦ rlb (args 0) := by
  have haux : IsMuRecTuple fun args : Fin 1 → ℕ ↦ rlbAux (args 0) :=
    (isMuRecTuple_partMinZero isMuRecTuple_rlbStep).of_eq fun args ↦ by
      rw [rlbAux_def]; congr 1; ext i; fin_cases i; rfl
  have huniv := isMuRecTuple_universalRec1 (primrec_finApp (n := 2) 1) (primrec_finApp (n := 2) 0)
  have hdyad : Primrec fun p : (Fin 2 → ℕ) × ℕ ↦ ratDyadicCode 0 (p.1 0) :=
    primrec_ratDyadic0 ((primrec_finApp 0).comp Primrec.fst)
  have hmap : Primrec fun p : (Fin 2 → ℕ) × ℕ ↦ ratSub p.2 (ratDyadicCode 0 (p.1 0)) :=
    primrec₂_ratSub.comp Primrec.snd hdyad
  exact (isMuRecTuple_bind haux (isMuRecTuple_map huniv hmap)).of_eq fun _ ↦ rfl

attribute [local irreducible] rlb

/-- Correctness of `rlb` (Lemma 17): for every valid computable real code `c_ε` with
`0 < comVal c_ε`, `rlb c_ε` halts and outputs a valid rational code `c_Q` satisfying
`0 < (ratVal c_Q : ℝ) < comVal c_ε`. -/
theorem rlb_spec {cEps : ℕ} (hCom : isCom cEps) (hPos : 0 < comVal cEps) :
    ∃ cQ ∈ rlb cEps, isRat cQ ∧ 0 < (ratVal cQ : ℝ) ∧ (ratVal cQ : ℝ) < comVal cEps := by
  classical
  have hstep_dom : ∀ j : ℕ, ∃ v, v ∈ rlbStep (Fin.cons j (Fin.cons cEps Fin.elim0)) := by
    intro j; obtain ⟨q, hq_mem, _⟩ := isCom_spec hCom j
    exact ⟨if ratLtBool ratZeroCode (ratSub q (ratDyadicCode 0 j)) then 0 else 1,
      by rw [rlbStep_def, Part.mem_map_iff]; exact ⟨q, hq_mem, rfl⟩⟩
  obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one (half_pos hPos) (by norm_num : (1 / 2 : ℝ) < 1)
  have h0_n₀ : 0 ∈ rlbStep (Fin.cons n₀ (Fin.cons cEps Fin.elim0)) := by
    obtain ⟨q₀, hq₀_mem, hq₀_rat, hq₀_err⟩ := isCom_spec hCom n₀
    have hq₀_sub := (abs_sub_lt_iff.1 hq₀_err).1
    have hpow_lt : (1 : ℝ) / ((2 : ℝ) ^ n₀) < comVal cEps / 2 := by simpa [one_div_pow] using hn₀
    have hsub_rat := isRat_ratSub hq₀_rat (isRat_ratDyadicCode 0 n₀)
    have hlt_q : ratVal ratZeroCode < ratVal (ratSub q₀ (ratDyadicCode 0 n₀)) := by
      apply Rat.cast_lt (K := ℝ).1
      rw [ratVal_ratZeroCode, Rat.cast_zero, ratVal_ratSub hq₀_rat (isRat_ratDyadicCode 0 n₀),
        Rat.cast_sub, ratVal_ratDyadicCode]
      simp only [pow_zero, one_mul, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat]
      linarith
    have hbool : ratLtBool ratZeroCode (ratSub q₀ (ratDyadicCode 0 n₀)) = true :=
      (ratLtBool_eq_true_iff _ _).2 ⟨isRat_ratZeroCode, hsub_rat, hlt_q⟩
    rw [rlbStep_def, Part.mem_map_iff]
    exact ⟨q₀, hq₀_mem, ite_eq_left_iff.2 fun hnot ↦ absurd hbool hnot⟩
  have hex_n : ∃ n, 0 ∈ rlbStep (Fin.cons n (Fin.cons cEps Fin.elim0)) := ⟨n₀, h0_n₀⟩
  let nStar := Nat.find hex_n
  have hnStar_spec := Nat.find_spec hex_n
  rw [rlbStep_def, Part.mem_map_iff] at hnStar_spec
  obtain ⟨q, hq_mem, hq_ite⟩ := hnStar_spec; simp only [Fin.cons_zero] at hq_ite
  have hlt_rat : ratLt ratZeroCode (ratSub q (ratDyadicCode 0 nStar)) := by
    apply (ratLtBool_eq_true_iff _ _).1
    by_contra hfalse; rw [ite_eq_right_iff.2 fun h ↦ absurd h hfalse] at hq_ite; omega
  obtain ⟨q', hq'_mem, hq'_rat, hq'_err⟩ := isCom_spec hCom nStar
  obtain rfl : q = q' := Part.mem_unique hq_mem hq'_mem
  let cQ := ratSub q (ratDyadicCode 0 nStar)
  have hcQ_mem : cQ ∈ rlb cEps := by
    rw [rlb_def, Part.mem_bind_iff]
    refine ⟨nStar, by rw [rlbAux_def]; exact mem_partMinZero_of_find hex_n fun j _ ↦ hstep_dom j,
      ?_⟩
    rw [Part.mem_map_iff]; exact ⟨q, hq_mem, rfl⟩
  have hcQ_lt : (ratVal cQ : ℝ) < comVal cEps := by
    have hupper := (abs_sub_lt_iff.1 hq'_err).2
    dsimp only [cQ]
    rw [ratVal_ratSub hq'_rat (isRat_ratDyadicCode 0 nStar), Rat.cast_sub, ratVal_ratDyadicCode]
    simp only [pow_zero, one_mul, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat]
    linarith
  exact ⟨cQ, hcQ_mem, isRat_ratSub hq'_rat (isRat_ratDyadicCode 0 nStar),
    by simpa using (Rat.cast_lt (K := ℝ).2 hlt_rat.2.2), hcQ_lt⟩

/-- Extended code-finding algorithm `\FindCodeExt(c_H, c_R, c_ε) = \FindCode(c_H, c_R, \RLB(c_ε))`
handling computable real error tolerances `ε ∈ ℝ_c` (Eq. (213)). -/
noncomputable def findCodeExt (cH cR cEps : ℕ) : Part ℕ :=
  (rlb cEps).bind fun cQ ↦ findCode cH cR cQ

/-- Definitional unfolding of `findCodeExt`. -/
theorem findCodeExt_def (cH cR cEps : ℕ) :
    findCodeExt cH cR cEps = (rlb cEps).bind fun cQ ↦ findCode cH cR cQ := rfl

/-- `findCodeExt` is a ternary $\mu$-recursive partial function. -/
theorem isMuRecTuple_findCodeExt :
    IsMuRecTuple fun args : Fin 3 → ℕ ↦ findCodeExt (args 0) (args 1) (args 2) :=
  isMuRecTuple_bind (isMuRecTuple_comp1 isMuRecTuple_rlb (primrec_finApp (n := 3) 2))
    (isMuRecTuple_comp3 isMuRecTuple_findCode
      (primrec_finApp (n := 4) 1) (primrec_finApp (n := 4) 2) (primrec_finApp (n := 4) 0))

/-- Correctness of `findCodeExt` for computable real error tolerances `ε ∈ ℝ_c` (`0 < comVal cEps`).
-/
theorem findCodeExt_spec {M N cH cR cEps : ℕ} (hM : 0 < M) (hN : 0 < N)
    {W : InformationTheory.DiscreteChannel (Fin M) (Fin N)} (hW : IsCodeOfChannel cH W)
    (hCap : 0 < InformationTheory.infoCapacity W) (hRRat : isRat cR) (hRPos : 0 < ratVal cR)
    (hRCap : (ratVal cR : ℝ) < InformationTheory.infoCapacity W)
    (hEpsCom : isCom cEps) (hEpsPos : 0 < comVal cEps) :
    ∃ cCode ∈ findCodeExt cH cR cEps,
      ∃ (n : ℕ) (hn : 1 ≤ n),
        isCodeC cCode M N (messageNumber n cR) n ∧
        (ratVal cR : ℝ) ≤ Real.logb 2 (messageNumber n cR : ℝ) / (n : ℝ) ∧
        InformationTheory.maxBlockError W
          (decodeBlockCode cCode M N n (messageNumber n cR) hM hN (messageNumber_pos hRRat) hn) <
          comVal cEps := by
  obtain ⟨cQ, hcQ_mem, hcQ_rat, hcQ_posR, hcQ_lt_eps⟩ := rlb_spec hEpsCom hEpsPos
  obtain ⟨cCode, hcCode_mem, n, hn, hcCode_valid, hrate, herr⟩ :=
    findCode_spec hM hN hW hCap hRRat hRPos hRCap hcQ_rat (Rat.cast_pos (K := ℝ).1 hcQ_posR)
  exact ⟨cCode, by rw [findCodeExt_def, Part.mem_bind_iff]; exact ⟨cQ, hcQ_mem, hcCode_mem⟩,
    n, hn, hcCode_valid, hrate, herr.trans hcQ_lt_eps⟩

/-- **Existence of a Turing machine solving `FindCodeExt`**: `findCodeExt` is general recursive
(`IsGeneralRecursive`), hence computable by a multi-tape Turing machine. -/
theorem exists_turingMachine_findCodeExt :
    IsGeneralRecursive (fun args : Fin 3 → ℕ ↦ findCodeExt (args 0) (args 1) (args 2)) :=
  (isGeneralRecursive_iff_isMuRecTuple _).2 isMuRecTuple_findCodeExt

/-! ### Extension to computable coding rates `R ∈ ℝ_c` (Section V.J `\label{sec:extension2}`) -/

private noncomputable def haltingWitnessInd (e x k : ℕ) : ℕ :=
  by classical exact if ∃ y ≤ k, kleeneT_paper 1 y e (fun _ ↦ x) then 1 else 0

private lemma primrec_haltingWitnessInd :
    Primrec fun q : (ℕ × ℕ) × ℕ ↦ haltingWitnessInd q.1.1 q.1.2 q.2 := by
  have hrel : IsPrimrecRel fun args : Fin 4 → ℕ ↦
      kleeneT_paper 1 (args 0) (args 2) (fun _ ↦ args 3) :=
    (isPrimrecRel_kleeneT_paper 1).comp
      (g := ![fun a ↦ a 0, fun a ↦ a 2, fun a ↦ a 3]) fun i ↦ by
      fin_cases i <;> [exact .proj 4 0; exact .proj 4 2; exact .proj 4 3]
  have hexRel : PrimrecPred fun args : Fin 4 → ℕ ↦
      ∃ y ≤ args 0,
        kleeneT_paper 1 (Fin.cons y (Fin.tail args) 0) (Fin.cons y (Fin.tail args) 2)
          (fun _ ↦ Fin.cons y (Fin.tail args) 3) :=
    isPrimrecRel_iff_primrecPred.1 hrel.exists_le
  let argMap : (ℕ × ℕ) × ℕ → Fin 4 → ℕ :=
    fun q ↦ Fin.cons q.2 (Fin.cons 0 (Fin.cons q.1.1 (Fin.cons q.1.2 Fin.elim0)))
  have hargMap : Primrec argMap := primrec_fin_lambda fun i ↦ by
    fin_cases i
    · exact Primrec.snd
    · exact Primrec.const 0
    · exact Primrec.fst.comp Primrec.fst
    · exact Primrec.snd.comp Primrec.fst
  refine (Primrec.ite (hexRel.comp hargMap) (Primrec.const 1) (Primrec.const 0)).of_eq fun q ↦ ?_
  dsimp only [haltingWitnessInd, argMap]; rfl

private noncomputable def haltingWitnessTerm (e x k : ℕ) : ℕ :=
  encodeRatCode 0 (haltingWitnessInd e x k) (2 ^ (k + 2))

private lemma haltingWitnessTerm_def (e x k : ℕ) :
    haltingWitnessTerm e x k = encodeRatCode 0 (haltingWitnessInd e x k) (2 ^ (k + 2)) := rfl

private lemma primrec_haltingWitnessTerm :
    Primrec fun q : (ℕ × ℕ) × ℕ ↦ haltingWitnessTerm q.1.1 q.1.2 q.2 :=
  (primrec_encodeRatCode.comp
    (((Primrec.const 0).pair primrec_haltingWitnessInd).pair
      ((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 2)
        (Primrec.nat_add.comp Primrec.snd (Primrec.const 2))))).of_eq fun _ ↦ rfl

attribute [local irreducible] haltingWitnessTerm

private noncomputable def haltingWitnessPartialSum (e x : ℕ) : ℕ → ℕ
  | 0 => haltingWitnessTerm e x 0
  | n + 1 => ratAdd (haltingWitnessPartialSum e x n) (haltingWitnessTerm e x (n + 1))

private lemma primrec_haltingWitnessPartialSum :
    Primrec fun q : (ℕ × ℕ) × ℕ ↦ haltingWitnessPartialSum q.1.1 q.1.2 q.2 := by
  have hbase : Primrec fun p : ℕ × ℕ ↦ haltingWitnessTerm p.1 p.2 0 :=
    primrec_haltingWitnessTerm.comp (Primrec.id.pair (Primrec.const 0))
  have hstep : Primrec fun r : (ℕ × ℕ) × (ℕ × ℕ) ↦
      ratAdd r.2.2 (haltingWitnessTerm r.1.1 r.1.2 (r.2.1 + 1)) :=
    primrec₂_ratAdd.comp (Primrec.snd.comp Primrec.snd)
      (primrec_haltingWitnessTerm.comp
        (Primrec.fst.pair (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))))
  refine Primrec.of_eq (Primrec.nat_rec hbase hstep.to₂) fun q ↦ ?_
  rcases q with ⟨⟨e, x⟩, n⟩
  induction n with | zero => rfl | succ k ih => dsimp only [haltingWitnessPartialSum]; rw [← ih]

private lemma isRat_haltingWitnessPartialSum (e x n : ℕ) :
    isRat (haltingWitnessPartialSum e x n) := by
  induction n with
  | zero =>
    rw [haltingWitnessPartialSum, haltingWitnessTerm_def]
    exact isRat_encodeRatCode (pow_ne_zero _ (by decide))
  | succ k ih =>
    rw [haltingWitnessPartialSum, haltingWitnessTerm_def]
    exact isRat_ratAdd ih (isRat_encodeRatCode (pow_ne_zero _ (by decide)))

private noncomputable def haltingWitnessTermReal (e x k : ℕ) : ℝ :=
  (haltingWitnessInd e x k : ℝ) * ((1 : ℝ) / ((2 : ℝ) ^ (k + 2)))

private lemma haltingWitnessTermReal_le (e x k : ℕ) :
    haltingWitnessTermReal e x k ≤ (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ k) := by
  dsimp only [haltingWitnessTermReal]
  have hind : (haltingWitnessInd e x k : ℝ) ≤ 1 := by
    dsimp only [haltingWitnessInd]; split_ifs <;> norm_num
  calc (haltingWitnessInd e x k : ℝ) * ((1 : ℝ) / ((2 : ℝ) ^ (k + 2)))
      ≤ 1 * ((1 : ℝ) / ((2 : ℝ) ^ (k + 2))) := mul_le_mul_of_nonneg_right hind (by positivity)
    _ = (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ k) := by
      simp only [pow_add, one_div, mul_inv, inv_pow]; norm_num; ring

private lemma summable_haltingWitnessTermReal (e x : ℕ) : Summable (haltingWitnessTermReal e x) :=
  Summable.of_nonneg_of_le (fun _ ↦ by dsimp [haltingWitnessTermReal]; positivity)
    (haltingWitnessTermReal_le e x) (summable_geometric_two.mul_left (1 / 4 : ℝ))

private noncomputable def haltingWitnessSeriesVal (e x : ℕ) : ℝ :=
  ∑' k : ℕ, haltingWitnessTermReal e x k

private lemma ratVal_haltingWitnessPartialSum (e x n : ℕ) :
    (ratVal (haltingWitnessPartialSum e x n) : ℝ) =
      ∑ k ∈ Finset.range (n + 1), haltingWitnessTermReal e x k := by
  induction n with
  | zero =>
    simp [haltingWitnessPartialSum, haltingWitnessTerm_def, haltingWitnessTermReal, div_eq_mul_inv]
    norm_num
  | succ k ih =>
    have hterm_rat : isRat (haltingWitnessTerm e x (k + 1)) := by
      rw [haltingWitnessTerm_def]; exact isRat_encodeRatCode (pow_ne_zero _ (by decide))
    rw [haltingWitnessPartialSum, ratVal_ratAdd (isRat_haltingWitnessPartialSum e x k) hterm_rat,
      Rat.cast_add, Finset.sum_range_succ, ← ih]
    simp [haltingWitnessTerm_def, haltingWitnessTermReal, div_eq_mul_inv]

private lemma haltingWitnessSeriesVal_bounds (e x : ℕ) :
    (¬ haltingRel1 e x → haltingWitnessSeriesVal e x = 0) ∧
    (haltingRel1 e x → 0 < haltingWitnessSeriesVal e x ∧ haltingWitnessSeriesVal e x ≤ 1 / 2) := by
  refine ⟨fun hnot ↦ ?_, fun hhalt ↦ ?_⟩
  · have hzero : ∀ k, haltingWitnessTermReal e x k = 0 := fun k ↦ by
      have hind : haltingWitnessInd e x k = 0 := by
        dsimp only [haltingWitnessInd]; refine ite_eq_right_iff.2 fun ⟨y, _, hy⟩ ↦ ?_
        rw [haltingRel1_def, Part.dom_iff_mem] at hnot
        exact absurd ⟨kleeneU_paper y,
          (mem_universalRecFn_iff 1 e (fun _ ↦ x) (kleeneU_paper y)).2 ⟨y, hy, rfl⟩⟩ hnot
      simp [haltingWitnessTermReal, hind]
    simp [haltingWitnessSeriesVal, hzero]
  · rw [haltingRel1_def, Part.dom_iff_mem] at hhalt
    rcases hhalt with ⟨z, hz⟩
    obtain ⟨y, hy, _⟩ := (mem_universalRecFn_iff 1 e (fun _ ↦ x) z).1 hz
    have hind_y : haltingWitnessInd e x y = 1 := by
      dsimp only [haltingWitnessInd]; exact ite_eq_left_iff.2 fun hnot ↦ absurd ⟨y, le_rfl, hy⟩ hnot
    have hpos_y : 0 < haltingWitnessTermReal e x y := by
      simp only [haltingWitnessTermReal, hind_y, Nat.cast_one, one_mul]; positivity
    refine ⟨hpos_y.trans_le ((summable_haltingWitnessTermReal e x).le_tsum y
      (fun _ _ ↦ by dsimp [haltingWitnessTermReal]; positivity)), ?_⟩
    have hle := (summable_haltingWitnessTermReal e x).tsum_le_tsum
      (haltingWitnessTermReal_le e x) (summable_geometric_two.mul_left (1 / 4 : ℝ))
    rw [tsum_mul_left, tsum_geometric_two] at hle; dsimp only [haltingWitnessSeriesVal]; linarith

private lemma exists_haltingWitnessUnivCode :
    ∃ u : ℕ, IsCodeOf u
      (fun args : Fin 3 → ℕ ↦
        Part.some (haltingWitnessPartialSum (args 0) (args 1) (args 2 + 1))) :=
  (partrec_iff_exists_code _).1 ((primrec_haltingWitnessPartialSum.comp
    (((primrec_finApp 0).pair (primrec_finApp 1)).pair
      (Primrec.succ.comp (primrec_finApp 2)))).to_comp.partrec)

private noncomputable def haltingWitnessCode (e x : ℕ) : ℕ :=
  kleeneS_paper 2 1 (Classical.choose exists_haltingWitnessUnivCode)
    (Fin.cons e (Fin.cons x Fin.elim0))

private lemma primrec₂_haltingWitnessCode : Primrec₂ haltingWitnessCode := by
  have hpair : Primrec fun p : ℕ × ℕ ↦ (Fin.cons p.1 (Fin.cons p.2 Fin.elim0) : Fin 2 → ℕ) :=
    primrec_fin_lambda fun i ↦ by fin_cases i <;> [exact Primrec.fst; exact Primrec.snd]
  exact (((primrec_kleeneS_paper 2 1).comp ((Primrec.const _).pair hpair)).of_eq fun _ ↦ rfl).to₂

private lemma isCodeOfComputable_haltingWitnessCode (e x : ℕ) :
    IsCodeOfComputable (haltingWitnessCode e x) (haltingWitnessSeriesVal e x) := by
  intro n
  refine ⟨haltingWitnessPartialSum e x (n + 1), ?_, isRat_haltingWitnessPartialSum e x (n + 1), ?_⟩
  · dsimp only [haltingWitnessCode]
    rw [← universalRecFn_kleeneS_paper, ← Classical.choose_spec exists_haltingWitnessUnivCode]
    exact Part.mem_some _
  · have hsplit := (summable_haltingWitnessTermReal e x).sum_add_tsum_nat_add (n + 2)
    have hdiff : haltingWitnessSeriesVal e x -
        (ratVal (haltingWitnessPartialSum e x (n + 1)) : ℝ) =
        ∑' m : ℕ, haltingWitnessTermReal e x (m + (n + 2)) := by
      dsimp only [haltingWitnessSeriesVal]; rw [ratVal_haltingWitnessPartialSum]; linarith
    rw [hdiff, abs_of_nonneg (tsum_nonneg fun _ ↦ by dsimp [haltingWitnessTermReal]; positivity)]
    have hgeom : Summable fun m : ℕ ↦ (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ (m + (n + 2))) :=
      (summable_geometric_two.comp_injective (add_left_injective (n + 2))).mul_left (1 / 4 : ℝ)
    have hle := ((summable_haltingWitnessTermReal e x).comp_injective
      (add_left_injective (n + 2))).tsum_le_tsum
      (fun m ↦ haltingWitnessTermReal_le e x (m + (n + 2))) hgeom
    have hgeom_eq : ∑' m : ℕ, (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ (m + (n + 2))) =
        (1 : ℝ) / ((2 : ℝ) ^ (n + 3)) := by
      have hrew : (fun m : ℕ ↦ (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ (m + (n + 2)))) =
          fun m : ℕ ↦ ((1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ (n + 2))) * ((1 / 2 : ℝ) ^ m) := by
        funext m; rw [pow_add]; ring
      rw [hrew, tsum_mul_left, tsum_geometric_two, show n + 3 = n + 2 + 1 by omega, pow_succ]
      simp only [one_div, inv_pow]; field_simp; ring
    exact (hle.trans_eq hgeom_eq).trans_lt
      (one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) (by omega)))

/-- **Impossibility of a $\mu$-recursive message-count function on computable reals (Lemma 18)**:
no $\mu$-recursive partial function `f : PartFn 2` satisfies `f(n, c_R) = ⌈2^{n · com(c_R)}⌉`
for all `n, c_R : ℕ` with `isCom c_R` and `0 < comVal c_R`. -/
theorem not_exists_muRec_messageNumberExt :
    ¬ ∃ f : PartFn 2,
      IsMuRecTuple f ∧
        ∀ (n cR : ℕ), isCom cR → 0 < comVal cR →
          ⌈(2 : ℝ) ^ ((n : ℝ) * comVal cR)⌉₊ ∈ f (Fin.cons n (Fin.cons cR Fin.elim0)) := by
  rintro ⟨f, hf_rec, hf_spec⟩
  let rateCode : ℕ → ℕ → ℕ := fun e x ↦ comAdd comOneCode (haltingWitnessCode e x)
  have hrate_prim : Primrec₂ rateCode :=
    (primrec₂_comAdd.comp (Primrec.const comOneCode) primrec₂_haltingWitnessCode).to₂
  have hrate_isCom : ∀ e x, isCom (rateCode e x) := fun e x ↦
    isCom_comAdd isCom_comOneCode (isCodeOfComputable_haltingWitnessCode e x).isCom
  have hrate_val : ∀ e x, comVal (rateCode e x) = 1 + haltingWitnessSeriesVal e x := fun e x ↦ by
    dsimp only [rateCode]
    rw [comVal_comAdd isCom_comOneCode (isCodeOfComputable_haltingWitnessCode e x).isCom,
      comVal_comOneCode, (isCodeOfComputable_haltingWitnessCode e x).comVal_eq]
  have hrate_pos : ∀ e x, 0 < comVal (rateCode e x) := fun e x ↦ by
    rw [hrate_val]
    have hs_nonneg : 0 ≤ haltingWitnessSeriesVal e x := tsum_nonneg fun k ↦
      show 0 ≤ haltingWitnessTermReal e x k by dsimp [haltingWitnessTermReal]; positivity
    linarith
  have hiff_halt : ∀ e x, haltingRel1 e x ↔
      ⌈(2 : ℝ) ^ ((1 : ℝ) * comVal (rateCode e x))⌉₊ ≠ 2 := by
    intro e x; obtain ⟨h0, hpos⟩ := haltingWitnessSeriesVal_bounds e x
    refine ⟨fun hh ↦ ?_, fun hne ↦ ?_⟩
    · obtain ⟨hs_pos, _⟩ := hpos hh
      have hgt1 : (1 : ℝ) < (1 : ℝ) * comVal (rateCode e x) := by rw [one_mul, hrate_val]; linarith
      have hpow_gt2 : (2 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) * comVal (rateCode e x)) := by
        simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hgt1
      exact Nat.ne_of_gt (Nat.lt_ceil.2 (by exact_mod_cast hpow_gt2))
    · by_contra hnot
      have heq1 : (1 : ℝ) * comVal (rateCode e x) = 1 := by
        rw [one_mul, hrate_val, h0 hnot, add_zero]
      exact hne (by rw [heq1, Real.rpow_one]; exact Nat.ceil_natCast 2)
  have harg : Primrec fun p : Fin 2 → ℕ ↦
      (Fin.cons 1 (Fin.cons (rateCode (p 0) (p 1)) Fin.elim0) : Fin 2 → ℕ) :=
    primrec_fin_lambda fun i ↦ by
      fin_cases i
      · exact Primrec.const 1
      · exact hrate_prim.comp (primrec_finApp 0) (primrec_finApp 1)
  have htot : ∀ p : Fin 2 → ℕ,
      (f (Fin.cons 1 (Fin.cons (rateCode (p 0) (p 1)) Fin.elim0))).Dom := fun p ↦
    Part.dom_iff_mem.2
      ⟨_, hf_spec 1 (rateCode (p 0) (p 1)) (hrate_isCom (p 0) (p 1)) (hrate_pos (p 0) (p 1))⟩
  let g : (Fin 2 → ℕ) → ℕ := fun p ↦
    (f (Fin.cons 1 (Fin.cons (rateCode (p 0) (p 1)) Fin.elim0))).get (htot p)
  have hg_comp : Computable g :=
    ((isMuRecTuple_iff_partrec.1 hf_rec).comp harg.to_comp).of_eq fun p ↦
      (Part.some_get (htot p)).symm
  refine not_computablePred_haltingRel1 (ComputablePred.computable_iff.2
    ⟨fun p ↦ decide (g p ≠ 2),
      (Primrec.eq.comp Primrec.id (Primrec.const 2)).not.decide.to_comp.comp hg_comp,
      funext fun p ↦ ?_⟩)
  have hg_eq : g p = ⌈(2 : ℝ) ^ ((1 : ℝ) * comVal (rateCode (p 0) (p 1)))⌉₊ :=
    Part.mem_unique (Part.get_mem (htot p))
      (by simpa using
        hf_spec 1 (rateCode (p 0) (p 1)) (hrate_isCom (p 0) (p 1)) (hrate_pos (p 0) (p 1)))
  simp only [decide_eq_true_eq, hg_eq, hiff_halt (p 0) (p 1)]

/-- Step partial function for `ratInterpolation` on `(k, cAlpha, cBeta)` testing precision index
`n = k + 1 ≥ 1`: returns `0` when `⟨0, 1, 2^k⟩ <_ℚ φ¹(c_β, k + 1) -_ℚ φ¹(c_α, k + 1)` and `1`
otherwise. -/
noncomputable def ratInterpStep : PartFn 3 :=
  fun args ↦
    (universalRecFn 1 (args 1) (fun _ ↦ args 0 + 1)).bind fun qAlpha ↦
      (universalRecFn 1 (args 2) (fun _ ↦ args 0 + 1)).map fun qBeta ↦
        if ratLtBool (ratDyadicCode 0 (args 0)) (ratSub qBeta qAlpha) then 0 else 1

/-- Definitional unfolding of `ratInterpStep`. -/
theorem ratInterpStep_def (args : Fin 3 → ℕ) :
    ratInterpStep args =
      (universalRecFn 1 (args 1) (fun _ ↦ args 0 + 1)).bind fun qAlpha ↦
        (universalRecFn 1 (args 2) (fun _ ↦ args 0 + 1)).map fun qBeta ↦
          if ratLtBool (ratDyadicCode 0 (args 0)) (ratSub qBeta qAlpha) then 0 else 1 := rfl

/-- `ratInterpStep` is a ternary $\mu$-recursive partial function. -/
theorem isMuRecTuple_ratInterpStep : IsMuRecTuple ratInterpStep := by
  have huniv1 := isMuRecTuple_universalRec1
    (primrec_finApp (n := 3) 1) (Primrec.succ.comp (primrec_finApp (n := 3) 0))
  have huniv2 := isMuRecTuple_universalRec1
    (primrec_finApp (n := 4) 3) (Primrec.succ.comp (primrec_finApp (n := 4) 1))
  have hdyad : Primrec fun p : (Fin 4 → ℕ) × ℕ ↦ ratDyadicCode 0 (p.1 1) :=
    primrec_ratDyadic0 ((primrec_finApp 1).comp Primrec.fst)
  exact isMuRecTuple_bind huniv1 (isMuRecTuple_map huniv2 (primrec_iteBool01
    (primrec₂_ratLtBool.comp hdyad
      (primrec₂_ratSub.comp Primrec.snd ((primrec_finApp 0).comp Primrec.fst)))))

attribute [local irreducible] ratInterpStep

/-- Precision-offset search `k = μ k : (⟨0, 1, 2^k⟩ <_ℚ φ¹(c_β, k + 1) -_ℚ φ¹(c_α, k + 1))` for
`ratInterpolation` (`n = k + 1 ≥ 1`). -/
noncomputable def ratInterpIndex (cAlpha cBeta : ℕ) : Part ℕ :=
  partMinZero ratInterpStep (Fin.cons cAlpha (Fin.cons cBeta Fin.elim0))

/-- Definitional unfolding of `ratInterpIndex`. -/
theorem ratInterpIndex_def (cAlpha cBeta : ℕ) :
    ratInterpIndex cAlpha cBeta =
      partMinZero ratInterpStep (Fin.cons cAlpha (Fin.cons cBeta Fin.elim0)) := rfl

/-- Strict rational interpolation `\RatInterpolation(c_α, c_β)` (Lemma 19
`\label{lemma:interpolation}`): given computable real codes `c_α`, `c_β` with
`com(c_α) < com(c_β)`, searches `k ≥ 0` (`n = k + 1 ≥ 1`) until
`φ¹(c_β, k + 1) -_ℚ φ¹(c_α, k + 1) >_ℚ ⟨0, 1, 2^k⟩` and returns the rational midpoint
`(φ¹(c_α, k + 1) +_ℚ φ¹(c_β, k + 1)) /_ℚ ⟨0, 2, 1⟩`. -/
noncomputable def ratInterpolation (cAlpha cBeta : ℕ) : Part ℕ :=
  (ratInterpIndex cAlpha cBeta).bind fun k ↦
    (universalRecFn 1 cAlpha (fun _ ↦ k + 1)).bind fun qAlpha ↦
      (universalRecFn 1 cBeta (fun _ ↦ k + 1)).map fun qBeta ↦
        ratDiv (ratAdd qAlpha qBeta) (encodeRatCode 0 2 1)

/-- Definitional unfolding of `ratInterpolation`. -/
theorem ratInterpolation_def (cAlpha cBeta : ℕ) :
    ratInterpolation cAlpha cBeta =
      (ratInterpIndex cAlpha cBeta).bind fun k ↦
        (universalRecFn 1 cAlpha (fun _ ↦ k + 1)).bind fun qAlpha ↦
          (universalRecFn 1 cBeta (fun _ ↦ k + 1)).map fun qBeta ↦
            ratDiv (ratAdd qAlpha qBeta) (encodeRatCode 0 2 1) := rfl

/-- `ratInterpolation` is a binary $\mu$-recursive partial function. -/
theorem isMuRecTuple_ratInterpolation :
    IsMuRecTuple fun args : Fin 2 → ℕ ↦ ratInterpolation (args 0) (args 1) := by
  have hidx : IsMuRecTuple fun args : Fin 2 → ℕ ↦ ratInterpIndex (args 0) (args 1) :=
    (isMuRecTuple_partMinZero isMuRecTuple_ratInterpStep).of_eq fun args ↦ by
      rw [ratInterpIndex_def]; congr 1; ext i; fin_cases i <;> rfl
  have ha := isMuRecTuple_universalRec1
    (primrec_finApp (n := 3) 1) (Primrec.succ.comp (primrec_finApp (n := 3) 0))
  have hb := isMuRecTuple_universalRec1
    (primrec_finApp (n := 4) 3) (Primrec.succ.comp (primrec_finApp (n := 4) 1))
  have hmap : Primrec fun p : (Fin 4 → ℕ) × ℕ ↦
      ratDiv (ratAdd (p.1 0) p.2) (encodeRatCode 0 2 1) :=
    primrec₂_ratDiv.comp (primrec₂_ratAdd.comp ((primrec_finApp 0).comp Primrec.fst) Primrec.snd)
      (Primrec.const (encodeRatCode 0 2 1))
  exact isMuRecTuple_bind hidx (isMuRecTuple_bind ha (isMuRecTuple_map hb hmap))

attribute [local irreducible] ratInterpolation

/-- Correctness of `ratInterpolation` (Lemma 19 `\label{lemma:interpolation}`): for any valid
computable real codes `c_α` and `c_β` with `comVal c_α < comVal c_β`, `ratInterpolation c_α c_β`
halts and outputs a valid rational code `c_Q` satisfying `comVal c_α < ratVal c_Q < comVal c_β`. -/
theorem ratInterpolation_spec {cAlpha cBeta : ℕ} (hAlpha : isCom cAlpha) (hBeta : isCom cBeta)
    (hlt : comVal cAlpha < comVal cBeta) :
    ∃ cQ ∈ ratInterpolation cAlpha cBeta,
      isRat cQ ∧ comVal cAlpha < (ratVal cQ : ℝ) ∧ (ratVal cQ : ℝ) < comVal cBeta := by
  classical
  have hstep_dom : ∀ j : ℕ,
      ∃ v, v ∈ ratInterpStep (Fin.cons j (Fin.cons cAlpha (Fin.cons cBeta Fin.elim0))) := by
    intro j; obtain ⟨qa, hqa, _⟩ := isCom_spec hAlpha (j + 1)
    obtain ⟨qb, hqb, _⟩ := isCom_spec hBeta (j + 1)
    refine ⟨if ratLtBool (ratDyadicCode 0 j) (ratSub qb qa) then 0 else 1, ?_⟩
    rw [ratInterpStep_def, Part.mem_bind_iff]; refine ⟨qa, hqa, ?_⟩
    rw [Part.mem_map_iff]; exact ⟨qb, hqb, rfl⟩
  obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one (half_pos (sub_pos.2 hlt))
    (by norm_num : (1 / 2 : ℝ) < 1)
  have h0_k₀ : 0 ∈ ratInterpStep
      (Fin.cons k₀ (Fin.cons cAlpha (Fin.cons cBeta Fin.elim0))) := by
    obtain ⟨qa₀, hqa₀_mem, hqa₀_rat, hqa₀_err⟩ := isCom_spec hAlpha (k₀ + 1)
    obtain ⟨qb₀, hqb₀_mem, hqb₀_rat, hqb₀_err⟩ := isCom_spec hBeta (k₀ + 1)
    have hqa₀_upper := (abs_sub_lt_iff.1 hqa₀_err).2
    have hqb₀_lower := (abs_sub_lt_iff.1 hqb₀_err).1
    have hpow_lt : (1 : ℝ) / ((2 : ℝ) ^ k₀) < (comVal cBeta - comVal cAlpha) / 2 := by
      simpa [one_div_pow] using hk₀
    have h2pow : (1 : ℝ) / ((2 : ℝ) ^ k₀) = 2 * ((1 : ℝ) / ((2 : ℝ) ^ (k₀ + 1))) := by
      rw [pow_succ]; field_simp
    have hlt_q : ratVal (ratDyadicCode 0 k₀) < ratVal (ratSub qb₀ qa₀) := by
      apply Rat.cast_lt (K := ℝ).1
      rw [ratVal_ratSub hqb₀_rat hqa₀_rat, Rat.cast_sub, ratVal_ratDyadicCode]
      simp only [pow_zero, one_mul, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat]
      linarith
    have hbool : ratLtBool (ratDyadicCode 0 k₀) (ratSub qb₀ qa₀) = true :=
      (ratLtBool_eq_true_iff _ _).2
        ⟨isRat_ratDyadicCode 0 k₀, isRat_ratSub hqb₀_rat hqa₀_rat, hlt_q⟩
    rw [ratInterpStep_def, Part.mem_bind_iff]; refine ⟨qa₀, hqa₀_mem, ?_⟩
    rw [Part.mem_map_iff]; exact ⟨qb₀, hqb₀_mem, ite_eq_left_iff.2 fun hnot ↦ absurd hbool hnot⟩
  have hex_k : ∃ k, 0 ∈ ratInterpStep
      (Fin.cons k (Fin.cons cAlpha (Fin.cons cBeta Fin.elim0))) := ⟨k₀, h0_k₀⟩
  let kStar := Nat.find hex_k
  have hkStar_spec := Nat.find_spec hex_k
  rw [ratInterpStep_def, Part.mem_bind_iff] at hkStar_spec
  obtain ⟨qa, hqa_mem, hstep_b⟩ := hkStar_spec
  rw [Part.mem_map_iff] at hstep_b; obtain ⟨qb, hqb_mem, hite⟩ := hstep_b
  simp only [Fin.cons_zero] at hite
  have hsep : ratLt (ratDyadicCode 0 kStar) (ratSub qb qa) := by
    apply (ratLtBool_eq_true_iff _ _).1
    by_contra hfalse; rw [ite_eq_right_iff.2 fun h ↦ absurd h hfalse] at hite; omega
  obtain ⟨qa', hqa'_mem, hqa'_rat, hqa'_err⟩ := isCom_spec hAlpha (kStar + 1)
  obtain ⟨qb', hqb'_mem, hqb'_rat, hqb'_err⟩ := isCom_spec hBeta (kStar + 1)
  obtain rfl : qa = qa' := Part.mem_unique hqa_mem hqa'_mem
  obtain rfl : qb = qb' := Part.mem_unique hqb_mem hqb'_mem
  set d : ℝ := (1 : ℝ) / ((2 : ℝ) ^ (kStar + 1))
  have hsep_real : 2 * d < (ratVal qb : ℝ) - (ratVal qa : ℝ) := by
    have hcast : ((ratVal (ratDyadicCode 0 kStar) : ℚ) : ℝ) <
        ((ratVal (ratSub qb qa) : ℚ) : ℝ) := Rat.cast_lt.2 hsep.2.2
    rw [ratVal_ratSub hqb'_rat hqa'_rat, Rat.cast_sub, ratVal_ratDyadicCode] at hcast
    simp only [pow_zero, one_mul, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat]
      at hcast
    have h2pow : (1 : ℝ) / ((2 : ℝ) ^ kStar) = 2 * d := by dsimp only [d]; rw [pow_succ]; field_simp
    rwa [h2pow] at hcast
  let cQ := ratDiv (ratAdd qa qb) (encodeRatCode 0 2 1)
  have hcQ_val : (ratVal cQ : ℝ) = ((ratVal qa : ℝ) + (ratVal qb : ℝ)) / 2 := by
    dsimp only [cQ]
    rw [ratVal_ratDiv_of_ne_zero (isRat_ratAdd hqa'_rat hqb'_rat)
      (isRat_encodeRatCode (by decide)) (by simp), ratVal_ratAdd hqa'_rat hqb'_rat]
    simp [ratVal_encodeRatCode]
  have ha_lower := (abs_sub_lt_iff.1 hqa'_err).1
  have hb_upper := (abs_sub_lt_iff.1 hqb'_err).2
  refine ⟨cQ, ?_, isRat_ratDiv (isRat_ratAdd hqa'_rat hqb'_rat) (by simp),
    by rw [hcQ_val]; linarith, by rw [hcQ_val]; linarith⟩
  rw [ratInterpolation_def, Part.mem_bind_iff]
  refine ⟨kStar,
    by rw [ratInterpIndex_def]; exact mem_partMinZero_of_find hex_k fun j _ ↦ hstep_dom j, ?_⟩
  rw [Part.mem_bind_iff]; exact ⟨qa, hqa_mem, by rw [Part.mem_map_iff]; exact ⟨qb, hqb_mem, rfl⟩⟩

/-! ### Capacity-achieving sequences of codes (Appendix A `\label{app:extension3}`) -/

/-- Recursive sequence generator `\CapacityAchievingCodeSeq(c_H, c_{cap}, k)` (Appendix A
`\label{app:extension3}`): given channel code `c_H`, capacity code `c_{cap}`, and index `k`,
interpolates a positive rational rate `R_k` between `max(0, com(c_{cap}) - 1 / max(k, 1))` and
`com(c_{cap})`, and invokes `findCode c_H R_k ⟨0, 1, max(k, 1)⟩`. -/
noncomputable def capacityAchievingCodeSeq (cH cCap k : ℕ) : Part ℕ :=
  (ratInterpolation
    (comMax comZeroCode (comAdd cCap (comOfRatCode (encodeRatCode 1 1 (max k 1)))))
    cCap).bind fun cR ↦
      findCode cH cR (encodeRatCode 0 1 (max k 1))

/-- Definitional unfolding of `capacityAchievingCodeSeq`. -/
theorem capacityAchievingCodeSeq_def (cH cCap k : ℕ) :
    capacityAchievingCodeSeq cH cCap k =
      (ratInterpolation
        (comMax comZeroCode (comAdd cCap (comOfRatCode (encodeRatCode 1 1 (max k 1)))))
        cCap).bind fun cR ↦
          findCode cH cR (encodeRatCode 0 1 (max k 1)) := rfl

/-- `capacityAchievingCodeSeq` is a ternary $\mu$-recursive partial function. -/
theorem isMuRecTuple_capacityAchievingCodeSeq :
    IsMuRecTuple fun args : Fin 3 → ℕ ↦ capacityAchievingCodeSeq (args 0) (args 1) (args 2) := by
  have hnegCom : Primrec fun args : Fin 3 → ℕ ↦
      comOfRatCode (encodeRatCode 1 1 (max (args 2) 1)) :=
    (Primrec.encode.comp (Nat.Partrec.Code.primrec_const.comp
      (primrec_encodeRat 1 1 (primrec_max1 (primrec_finApp 2))))).of_eq fun _ ↦ rfl
  have hlow : Primrec fun args : Fin 3 → ℕ ↦
      comMax comZeroCode (comAdd (args 1) (comOfRatCode (encodeRatCode 1 1 (max (args 2) 1)))) :=
    primrec₂_comMax.comp (Primrec.const comZeroCode)
      (primrec₂_comAdd.comp (primrec_finApp 1) hnegCom)
  have hinterp := isMuRecTuple_comp2 isMuRecTuple_ratInterpolation hlow (primrec_finApp 1)
  have hfind := isMuRecTuple_comp3 isMuRecTuple_findCode
    (primrec_finApp (n := 4) 1) (primrec_finApp (n := 4) 0)
    (primrec_encodeRat 0 1 (primrec_max1 (primrec_finApp 3)))
  exact isMuRecTuple_bind hinterp hfind

/-- **Existence of a Turing machine generating capacity-achieving code sequences**:
`capacityAchievingCodeSeq` is general recursive (`IsGeneralRecursive`), hence computable by a
multi-tape Turing machine. -/
theorem exists_turingMachine_capacityAchievingCodeSeq :
    IsGeneralRecursive
      (fun args : Fin 3 → ℕ ↦ capacityAchievingCodeSeq (args 0) (args 1) (args 2)) :=
  (isGeneralRecursive_iff_isMuRecTuple _).2 isMuRecTuple_capacityAchievingCodeSeq

private lemma pmf_sum_toReal_eq_one {α : Type} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ ↦ PMF.apply_ne_top p a),
    show (∑ a : α, p a) = 1 by simpa using p.tsum_coe, ENNReal.toReal_one]

private lemma logb_le_mul_infoCapacity_of_maxBlockError_eq_zero {M N n m : ℕ} (hM : 0 < M)
    (hm : 0 < m) {W : InformationTheory.DiscreteChannel (Fin M) (Fin N)}
    (C : InformationTheory.ChannelBlockCode (Fin M) (Fin N) n m)
    (h0 : InformationTheory.maxBlockError W C = 0) :
    Real.logb 2 (m : ℝ) ≤ (n : ℝ) * InformationTheory.infoCapacity W := by
  have _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  have _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hdec_eq : ∀ (d : Fin m) (y : Fin n → Fin N),
      InformationTheory.dmcExtend n W (C.encoder d) y ≠ 0 → C.decoder y = d := by
    intro d y hne; by_contra hdec
    have hsum0 := le_antisymm ((InformationTheory.maxBlockError_le_iff W C hm).1 h0.le d)
      (InformationTheory.codeWordError_nonneg W C d)
    rw [InformationTheory.codeWordError_def,
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ by split_ifs <;> positivity)] at hsum0
    have hy0 := hsum0 y (Finset.mem_univ y)
    rw [ite_eq_left_iff.2 fun h ↦ absurd hdec h] at hy0
    exact hne ((ENNReal.toReal_eq_zero_iff _).1 hy0 |>.resolve_right (PMF.apply_ne_top _ y))
  let u : PMF (Fin m) := PMF.uniformFintype (Fin m)
  let V : InformationTheory.DiscreteChannel (Fin m) (Fin n → Fin N) :=
    InformationTheory.dmcExtend n W ∘ C.encoder
  have hmi_eq : InformationTheory.channelMutualInfo u V = Real.logb 2 (m : ℝ) := by
    rw [InformationTheory.channelMutualInfo_eq_sum]
    have hinner : ∀ d : Fin m,
        (∑ y : Fin n → Fin N, (u d).toReal * (V d y).toReal *
          Real.logb 2 ((V d y).toReal / (InformationTheory.channelOutputPMF u V y).toReal)) =
          (u d).toReal * Real.logb 2 (m : ℝ) := by
      intro d
      rw [Finset.sum_congr rfl fun y _ ↦ ?_, ← Finset.mul_sum, pmf_sum_toReal_eq_one (V d), mul_one]
      by_cases hV0 : V d y = 0
      · simp [hV0]
      · have hout : InformationTheory.channelOutputPMF u V y = u d * V d y := by
          rw [InformationTheory.channelOutputPMF_apply_fintype]
          refine Finset.sum_eq_single d (fun d' _ hd' ↦ ?_)
            (fun hd ↦ absurd (Finset.mem_univ d) hd)
          have hV'0 : V d' y = 0 := by
            by_contra hne'; exact hd' ((hdec_eq d' y hne').symm.trans (hdec_eq d y hV0))
          simp [hV'0]
        have hud_pos : (0 : ℝ) < (u d).toReal := by
          simp only [u, PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
            Fintype.card_fin, inv_pos, Nat.cast_pos]; exact hm
        have hV_pos : (0 : ℝ) < (V d y).toReal := ENNReal.toReal_pos hV0 (PMF.apply_ne_top _ y)
        have hdiv :
            (V d y).toReal / (InformationTheory.channelOutputPMF u V y).toReal = (m : ℝ) := by
          rw [hout, ENNReal.toReal_mul, show (u d).toReal = (m : ℝ)⁻¹ by
            simp [u, PMF.uniformFintype_apply]]
          field_simp [hud_pos.ne', hV_pos.ne']
        rw [hdiv]; ring
    simp_rw [hinner, ← Finset.sum_mul, pmf_sum_toReal_eq_one u, one_mul]
  rw [← hmi_eq, InformationTheory.channelMutualInfo_comp_left]
  exact InformationTheory.channelMutualInfo_dmcExtend_le_mul_infoCapacity n W (u.map C.encoder)

private lemma maxBlockError_decodeBlockCode_eq {M N c₁ c₂ n₁ n₂ m₁ m₂ : ℕ}
    (hM : 0 < M) (hN : 0 < N) (hm₁ : 0 < m₁) (hn₁ : 1 ≤ n₁) (hm₂ : 0 < m₂) (hn₂ : 1 ≤ n₂)
    (W : InformationTheory.DiscreteChannel (Fin M) (Fin N)) (hc : c₁ = c₂) (hn : n₁ = n₂)
    (hm : m₁ = m₂) :
    InformationTheory.maxBlockError W (decodeBlockCode c₁ M N n₁ m₁ hM hN hm₁ hn₁) =
      InformationTheory.maxBlockError W (decodeBlockCode c₂ M N n₂ m₂ hM hN hm₂ hn₂) := by
  subst hc hn hm; rfl

private lemma rate_le_add_inv_of_pos {n cR : ℕ} (hn : 1 ≤ n) (hr : isRat cR)
    (hpos : 0 < (ratVal cR : ℝ)) :
    Real.logb 2 (messageNumber n cR : ℝ) / (n : ℝ) ≤ (ratVal cR : ℝ) + 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (ratVal cR : ℝ)) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg hn_pos.le hpos.le)
  have hm_le : (messageNumber n cR : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (ratVal cR : ℝ) + 1) := by
    rw [messageNumber_eq_natCeil hr (Rat.cast_pos (K := ℝ).1 hpos)]
    have hceil := Nat.ceil_lt_add_one (zero_le_one.trans hpow_ge)
    have h2 : (2 : ℝ) ^ ((n : ℝ) * (ratVal cR : ℝ) + 1) =
        2 * (2 : ℝ) ^ ((n : ℝ) * (ratVal cR : ℝ)) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm]
    linarith
  have hlog : Real.logb 2 (messageNumber n cR : ℝ) ≤ (n : ℝ) * (ratVal cR : ℝ) + 1 :=
    (Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.2 (messageNumber_pos hr)) hm_le).trans_eq
      (Real.logb_rpow (by norm_num) (by norm_num))
  rw [div_le_iff₀ hn_pos]
  calc Real.logb 2 (messageNumber n cR : ℝ) ≤ (n : ℝ) * (ratVal cR : ℝ) + 1 := hlog
    _ = ((ratVal cR : ℝ) + 1 / (n : ℝ)) * (n : ℝ) := by field_simp [hn_pos.ne']

/-- **Capacity-achieving sequence of block codes (Appendix A `\label{app:extension3}`)**: for any
finite DMC `W : DiscreteChannel (Fin M) (Fin N)` (`0 < M`, `0 < N`, `IsCodeOfChannel cH W`) with
`0 < infoCapacity W`, there exist a computable real code `cCap` for `infoCapacity W` and
sequences `rSeq nSeq cSeq : ℕ → ℕ` such that for every `k ≥ 1`:
1. `cSeq k ∈ findCode cH (rSeq k) (encodeRatCode 0 1 k)` and
   `cSeq k ∈ capacityAchievingCodeSeq cH cCap k`;
2. `isCodeC (cSeq k) M N (messageNumber (nSeq k) (rSeq k)) (nSeq k)` with `1 ≤ nSeq k`;
3. the achieved rate `R_k = log₂(messageNumber (nSeq k) (rSeq k)) / nSeq k` satisfies
   `infoCapacity W - 1 / k < R_k` and `Tendsto R_k atTop (nhds (infoCapacity W))`;
4. the maximum block error `maxBlockError W C_k` satisfies `maxBlockError W C_k < 1 / k` and
   `Tendsto (fun k ↦ maxBlockError W C_k) atTop (nhds 0)`. -/
theorem exists_capacityAchieving_sequence {M N cH : ℕ} (hM : 0 < M) (hN : 0 < N)
    {W : InformationTheory.DiscreteChannel (Fin M) (Fin N)} (hW : IsCodeOfChannel cH W)
    (hCapPos : 0 < InformationTheory.infoCapacity W) :
    ∃ (cCap : ℕ) (rSeq nSeq cSeq : ℕ → ℕ),
      IsCodeOfComputable cCap (InformationTheory.infoCapacity W) ∧
      (∀ k ≥ 1,
        isRat (rSeq k) ∧
        0 < (ratVal (rSeq k) : ℝ) ∧
        (ratVal (rSeq k) : ℝ) < InformationTheory.infoCapacity W ∧
        1 ≤ nSeq k ∧
        cSeq k ∈ findCode cH (rSeq k) (encodeRatCode 0 1 k) ∧
        cSeq k ∈ capacityAchievingCodeSeq cH cCap k ∧
        isCodeC (cSeq k) M N (messageNumber (nSeq k) (rSeq k)) (nSeq k)) ∧
      (∀ (k : ℕ) (_hk : 1 ≤ k) (hr : isRat (rSeq k)) (hn : 1 ≤ nSeq k),
        InformationTheory.infoCapacity W - 1 / (k : ℝ) <
          Real.logb 2 (messageNumber (nSeq k) (rSeq k) : ℝ) / (nSeq k : ℝ) ∧
        InformationTheory.maxBlockError W
          (decodeBlockCode (cSeq k) M N (nSeq k) (messageNumber (nSeq k) (rSeq k))
            hM hN (messageNumber_pos hr) hn) < 1 / (k : ℝ)) ∧
      Tendsto (fun k ↦ Real.logb 2 (messageNumber (nSeq k) (rSeq k) : ℝ) / (nSeq k : ℝ))
        atTop (nhds (InformationTheory.infoCapacity W)) ∧
      Tendsto
        (fun k ↦
          @dite _ (isRat (rSeq k) ∧ 1 ≤ nSeq k) (Classical.propDecidable _)
            (fun h ↦ InformationTheory.maxBlockError W
              (decodeBlockCode (cSeq k) M N (nSeq k) (messageNumber (nSeq k) (rSeq k))
                hM hN (messageNumber_pos h.1) h.2))
            (fun _ ↦ 0))
        atTop (nhds 0) := by
  classical
  obtain ⟨cCap, hcCap⟩ := exists_isCodeOfComputable
    (isComputableReal_infoCapacity hM hN fun i j ↦ (hW.2 i j).isComputableReal)
  let Good : ℕ → ℕ → ℕ → ℕ → Prop := fun k r n c ↦
    isRat r ∧ 0 < (ratVal r : ℝ) ∧ (ratVal r : ℝ) < InformationTheory.infoCapacity W ∧
    1 ≤ n ∧ c ∈ findCode cH r (encodeRatCode 0 1 k) ∧
    c ∈ capacityAchievingCodeSeq cH cCap k ∧ isCodeC c M N (messageNumber n r) n ∧
    InformationTheory.infoCapacity W - 1 / (k : ℝ) <
      Real.logb 2 (messageNumber n r : ℝ) / (n : ℝ) ∧
    ∀ (hr : isRat r) (hn : 1 ≤ n),
      InformationTheory.maxBlockError W
        (decodeBlockCode c M N n (messageNumber n r) hM hN (messageNumber_pos hr) hn) <
        1 / (k : ℝ)
  have hstep_ex : ∀ k : ℕ, 1 ≤ k → ∃ r n c, Good k r n c := by
    intro k hk1
    have hk_max : max k 1 = k := Nat.max_eq_left hk1
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk1
    have hneg_rat : isRat (encodeRatCode 1 1 (max k 1)) := isRat_encodeRatCode (by positivity)
    let cLow := comMax comZeroCode (comAdd cCap (comOfRatCode (encodeRatCode 1 1 (max k 1))))
    have hcLow_isCom : isCom cLow :=
      isCom_comMax isCom_comZeroCode (isCom_comAdd hcCap.isCom (isCom_comOfRatCode hneg_rat))
    have hcLow_val : comVal cLow = Max.max 0 (InformationTheory.infoCapacity W - 1 / (k : ℝ)) := by
      dsimp only [cLow]
      rw [comVal_comMax isCom_comZeroCode (isCom_comAdd hcCap.isCom (isCom_comOfRatCode hneg_rat)),
        comVal_comZeroCode, comVal_comAdd hcCap.isCom (isCom_comOfRatCode hneg_rat),
        hcCap.comVal_eq, comVal_comOfRatCode hneg_rat, hk_max, ratVal_encodeRatCode]
      push_cast; ring_nf
    have hcLow_lt : comVal cLow < comVal cCap := by
      rw [hcLow_val, hcCap.comVal_eq]; refine max_lt hCapPos ?_
      have h1k : (0 : ℝ) < 1 / (k : ℝ) := one_div_pos.2 hk_pos; linarith
    obtain ⟨cR, hcR_interp, hcR_rat, hcR_gt, hcR_lt⟩ :=
      ratInterpolation_spec hcLow_isCom hcCap.isCom hcLow_lt
    rw [hcLow_val] at hcR_gt; rw [hcCap.comVal_eq] at hcR_lt
    let cEps := encodeRatCode 0 1 k
    have hcEps_rat : isRat cEps := isRat_encodeRatCode (Nat.pos_iff_ne_zero.1 hk1)
    have hcEps_val : (ratVal cEps : ℝ) = 1 / (k : ℝ) := by
      dsimp only [cEps]; rw [ratVal_encodeRatCode]; push_cast; ring
    have hcR_posR : 0 < (ratVal cR : ℝ) := lt_of_le_of_lt (le_max_left _ _) hcR_gt
    obtain ⟨cCode, hcCode_find, n, hn_ge1, hcCode_valid, hrate_ge, herr_lt⟩ :=
      findCode_spec hM hN hW hCapPos hcR_rat (Rat.cast_pos (K := ℝ).1 hcR_posR) hcR_lt
        hcEps_rat (Rat.cast_pos (K := ℝ).1 (hcEps_val ▸ one_div_pos.2 hk_pos))
    rw [hcEps_val] at herr_lt
    exact ⟨cR, n, cCode, hcR_rat, hcR_posR, hcR_lt, hn_ge1, hcCode_find,
      by rw [capacityAchievingCodeSeq_def, Part.mem_bind_iff]
         exact ⟨cR, hcR_interp, by simpa [hk_max, cEps] using hcCode_find⟩,
      hcCode_valid, (lt_of_le_of_lt (le_max_right _ _) hcR_gt).trans_le hrate_ge,
      fun _ _ ↦ herr_lt⟩
  let rSeq : ℕ → ℕ := fun k ↦ if h : 1 ≤ k then (hstep_ex k h).choose else ratOneCode
  let nSeq : ℕ → ℕ := fun k ↦ if h : 1 ≤ k then (hstep_ex k h).choose_spec.choose else 1
  let cSeq : ℕ → ℕ := fun k ↦
    if h : 1 ≤ k then (hstep_ex k h).choose_spec.choose_spec.choose else 0
  have hseq_props : ∀ k ≥ 1, Good k (rSeq k) (nSeq k) (cSeq k) := by
    intro k hk1; dsimp only [rSeq, nSeq, cSeq]
    rw [dite_eq_left hk1, dite_eq_left hk1, dite_eq_left hk1]
    exact (hstep_ex k hk1).choose_spec.choose_spec.choose_spec
  let RSeq : ℕ → ℝ := fun k ↦ Real.logb 2 (messageNumber (nSeq k) (rSeq k) : ℝ) / (nSeq k : ℝ)
  let ESeq : ℕ → ℝ := fun k ↦
    @dite _ (isRat (rSeq k) ∧ 1 ≤ nSeq k) (Classical.propDecidable _)
      (fun h ↦ InformationTheory.maxBlockError W
        (decodeBlockCode (cSeq k) M N (nSeq k) (messageNumber (nSeq k) (rSeq k))
          hM hN (messageNumber_pos h.1) h.2))
      (fun _ ↦ 0)
  have htend_err : Tendsto ESeq atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_one_div_atTop_nhds_zero_nat ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with k hk1
      obtain ⟨hr, _, _, hn, _, _, _, _, _⟩ := hseq_props k hk1
      dsimp only [ESeq]; rw [dite_eq_left ⟨hr, hn⟩]
      exact InformationTheory.maxBlockError_nonneg W _ (messageNumber_pos hr)
    · filter_upwards [eventually_ge_atTop 1] with k hk1
      obtain ⟨hr, _, _, hn, _, _, _, _, herr⟩ := hseq_props k hk1
      dsimp only [ESeq]; rw [dite_eq_left ⟨hr, hn⟩]; exact (herr hr hn).le
  have htend_rate : Tendsto RSeq atTop (nhds (InformationTheory.infoCapacity W)) := by
    rw [tendsto_order]; refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · have hlow : Tendsto (fun k : ℕ ↦ InformationTheory.infoCapacity W - 1 / (k : ℝ))
          atTop (nhds (InformationTheory.infoCapacity W)) := by
        simpa using (tendsto_const_nhds (x := InformationTheory.infoCapacity W)).sub
          tendsto_one_div_atTop_nhds_zero_nat
      filter_upwards [(tendsto_order.1 hlow).1 a ha, eventually_ge_atTop 1] with k hka hk1
      exact hka.trans (hseq_props k hk1).2.2.2.2.2.2.2.1
    · let ε := (b - InformationTheory.infoCapacity W) / 2
      have hε : 0 < ε := half_pos (sub_pos.2 hb)
      obtain ⟨B₀, hB₀⟩ := exists_nat_gt (1 / ε)
      let B := max B₀ 1; have hB1 : 1 ≤ B := le_max_right B₀ 1
      have hB_inv : 1 / (B : ℝ) ≤ ε := (div_le_iff₀ (Nat.cast_pos.2 hB1)).2 (by
        nlinarith [(div_lt_iff₀ hε).1
          (lt_of_lt_of_le hB₀ (Nat.cast_le (α := ℝ).2 (le_max_left B₀ 1)))])
      let Mmax := ⌈(2 : ℝ) ^ ((B : ℝ) * InformationTheory.infoCapacity W)⌉₊
      let P : Finset (ℕ × ℕ) := Finset.Icc (1, 1) (B, Mmax)
      have hpair_ev : ∀ p ∈ P, ∃ K_p : ℕ, ∀ k ≥ K_p,
          1 ≤ k → nSeq k = p.1 → messageNumber (nSeq k) (rSeq k) = p.2 → RSeq k < b := by
        intro p hp
        let Sp : Set ℕ := {k : ℕ | 1 ≤ k ∧ nSeq k = p.1 ∧ messageNumber (nSeq k) (rSeq k) = p.2}
        rcases Sp.finite_or_infinite with hfin | hinf
        · obtain ⟨K₀, hK₀⟩ := hfin.bddAbove
          exact ⟨K₀ + 1, fun k hk hk1 hnk hmk ↦ by
            have := hK₀ (show k ∈ Sp from ⟨hk1, hnk, hmk⟩); omega⟩
        · have hp1_pos : 1 ≤ p.1 := (Finset.mem_Icc.1 hp).1.1
          have hp2_pos : 1 ≤ p.2 := (Finset.mem_Icc.1 hp).1.2
          have _ : Finite {c : ℕ // isCodeC c M N p.2 p.1} :=
            (finite_setOf_isCodeC M N p.2 p.1).to_subtype
          have _ : Infinite Sp := hinf.to_subtype
          obtain ⟨c₀, hc₀_inf⟩ := Finite.exists_infinite_fiber (fun x : Sp ↦ (⟨cSeq x.1, by
            have hc := (hseq_props x.1 x.2.1).2.2.2.2.2.2.1; rw [x.2.2.2, x.2.2.1] at hc
            exact hc⟩ : {c : ℕ // isCodeC c M N p.2 p.1}))
          let C₀ := decodeBlockCode c₀.1 M N p.1 p.2 hM hN hp2_pos hp1_pos
          have herr_zero : InformationTheory.maxBlockError W C₀ = 0 := by
            refine le_antisymm ?_ (InformationTheory.maxBlockError_nonneg W C₀ hp2_pos)
            refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
            obtain ⟨Nδ, hNδ⟩ := exists_nat_gt (1 / δ)
            obtain ⟨k, ⟨x, hx_eq, rfl⟩, hk_gt⟩ :=
              (Set.Infinite.image Subtype.val_injective.injOn
                (Set.infinite_coe_iff.mp hc₀_inf)).exists_gt Nδ
            have h1k_lt : 1 / (x.1 : ℝ) < δ := (div_lt_iff₀ (Nat.cast_pos.2 x.2.1)).2 (by
              nlinarith [(div_lt_iff₀ hδ).1
                (lt_of_lt_of_le hNδ (Nat.cast_le (α := ℝ).2 hk_gt.le))])
            have herr_k := (hseq_props x.1 x.2.1).2.2.2.2.2.2.2.2
              (hseq_props x.1 x.2.1).1 (hseq_props x.1 x.2.1).2.2.2.1
            rw [maxBlockError_decodeBlockCode_eq hM hN _ _ hp2_pos hp1_pos W
              (congrArg Subtype.val hx_eq) x.2.2.1 x.2.2.2] at herr_k; linarith
          have hrate_le : Real.logb 2 (p.2 : ℝ) / (p.1 : ℝ) ≤ InformationTheory.infoCapacity W :=
            (div_le_iff₀ (Nat.cast_pos.2 hp1_pos)).2 (by simpa [mul_comm] using
              logb_le_mul_infoCapacity_of_maxBlockError_eq_zero hM hp2_pos C₀ herr_zero)
          exact ⟨1, fun k _ _ hnk hmk ↦ by
            dsimp only [RSeq]; rw [hmk, hnk]; exact hrate_le.trans_lt hb⟩
      choose K hK using fun p (hp : p ∈ P) ↦ hpair_ev p hp
      let Kmax := P.attach.sup (fun q ↦ K q.1 q.2) + 1
      filter_upwards [eventually_ge_atTop (max Kmax 1)] with k hk
      have hk1 : 1 ≤ k := le_trans (le_max_right Kmax 1) hk
      have hkK : Kmax ≤ k := le_trans (le_max_left Kmax 1) hk
      obtain ⟨hr, hr_pos, hr_lt, hn, _, _, _, _, _⟩ := hseq_props k hk1
      by_cases hnB : B ≤ nSeq k
      · have := rate_le_add_inv_of_pos hn hr hr_pos
        have := one_div_le_one_div_of_le (Nat.cast_pos.2 hB1) (Nat.cast_le (α := ℝ).2 hnB)
        dsimp only [RSeq, ε] at *; linarith
      · have hn_lt : nSeq k ≤ B := Nat.le_of_lt (Nat.lt_of_not_ge hnB)
        have hmemP : (nSeq k, messageNumber (nSeq k) (rSeq k)) ∈ P := by
          refine Finset.mem_Icc.2 ⟨⟨hn, messageNumber_pos hr⟩, ⟨hn_lt, ?_⟩⟩
          rw [messageNumber_eq_natCeil hr (Rat.cast_pos (K := ℝ).1 hr_pos)]; apply Nat.ceil_le.2
          exact (Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (mul_le_mul (by exact_mod_cast hn_lt) hr_lt.le hr_pos.le (Nat.cast_nonneg B))).trans
            (Nat.le_ceil _)
        have hlt_Kmax : K (nSeq k, messageNumber (nSeq k) (rSeq k)) hmemP < Kmax :=
          Nat.lt_succ_of_le (Finset.le_sup (f := fun q : {p // p ∈ P} ↦ K q.1 q.2)
            (Finset.mem_attach P ⟨(nSeq k, messageNumber (nSeq k) (rSeq k)), hmemP⟩))
        exact hK (nSeq k, messageNumber (nSeq k) (rSeq k)) hmemP k (by omega) hk1 rfl rfl
  refine ⟨cCap, rSeq, nSeq, cSeq, hcCap, ?_, ?_, htend_rate, htend_err⟩
  · intro k hk1; obtain ⟨h1, h2, h3, h4, h5, h6, h7, _, _⟩ := hseq_props k hk1
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  · intro k hk1 hr hn
    exact ⟨(hseq_props k hk1).2.2.2.2.2.2.2.1, (hseq_props k hk1).2.2.2.2.2.2.2.2 hr hn⟩

end Papers.arxiv_2511_01414
