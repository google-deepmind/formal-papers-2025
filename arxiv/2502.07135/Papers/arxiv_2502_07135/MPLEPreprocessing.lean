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

public import Papers.arxiv_2502_07135.MPLEConsistency
public import PaperLib.Computability.Complexity.RealRAM.Defs
public import PaperLib.Computability.Complexity.RealRAM.Basic

/-!
# Linear-Time Flippable-Variable Preprocessing on Canonical `RealRAM`

Formalizes the $O(n)$-time preprocessing phase of the MPLE algorithm in `arXiv:2502.07135`
(`§2.1`, `(eq: derivative F2)`, `arxiv_sub3.tex:322–337`) on the canonical two-bank Real RAM
(`PaperLib.Computability.RealRAM`):

1. **Formula & assignment serialization** (`KSATFormula.HasClauseList`, `encodeKSATMem`): serializes
   an input instance `(Φ, σ)` into integer memory (`n`, `m = Φ.clauses.card`, `k`, the
   Boolean assignment array `σ`, and the flat clause-literal array).
2. **Linear-time preprocessing on canonical `RealRAM`** (`preprocessCore`,
   `preprocessFlippableProg`, `preprocessCore_exitsAt`, `preprocessFlippableProg_correct`): a fixed
   zero-parameter relocatable `RealRAM` program that identifies all flippable variables in one pass
   over the variables and clauses, halting in at most `(19 + 28 * d) * n + 18` steps when
   `Φ.InClass d` and `1 ≤ k`, with `imem 4 = flippableTrueCount Φ σ` and
   `imem 5 = flippableFalseCount Φ σ`.

## Main declarations

- `Papers.arxiv_2502_07135.KSATFormula.HasClauseList`,
  `Papers.arxiv_2502_07135.KSATFormula.exists_hasClauseList`,
  `Papers.arxiv_2502_07135.KSATFormula.hasClauseList_length`,
  `Papers.arxiv_2502_07135.encodeKSATMem`
- `Papers.arxiv_2502_07135.preprocessCore`,
  `Papers.arxiv_2502_07135.preprocessFlippableProg`,
  `Papers.arxiv_2502_07135.steps_eq_of_exitsAt`,
  `Papers.arxiv_2502_07135.preprocessCore_exitsAt`,
  `Papers.arxiv_2502_07135.preprocessFlippableProg_correct`
-/

public section

namespace Papers.arxiv_2502_07135

open Finset BooleanFunction PaperLib.Computability

/-! ### 1. Clause-List Serialization and Two-Bank Real-RAM Encoding -/

section Encoding

/-- Valid duplicate-free list serialization `CList` of the clauses and literals of `Φ`. -/
@[expose] def KSATFormula.HasClauseList {n k : ℕ} (Φ : KSATFormula n k)
    (CList : List (List (Literal n))) : Prop :=
  (∀ cl ∈ CList, cl.Nodup ∧ cl.length = k ∧ cl.toFinset ∈ Φ.clauses) ∧
  (∀ c ∈ Φ.clauses, ∃ cl ∈ CList, cl.toFinset = c) ∧
  (CList.map List.toFinset).Nodup

/-- Unfolding characterization of `KSATFormula.HasClauseList`. -/
lemma KSATFormula.hasClauseList_iff {n k : ℕ} {Φ : KSATFormula n k}
    {CList : List (List (Literal n))} :
    Φ.HasClauseList CList ↔
      (∀ cl ∈ CList, cl.Nodup ∧ cl.length = k ∧ cl.toFinset ∈ Φ.clauses) ∧
      (∀ c ∈ Φ.clauses, ∃ cl ∈ CList, cl.toFinset = c) ∧
      (CList.map List.toFinset).Nodup := Iff.rfl

/-- Every `Φ : KSATFormula n k` admits a valid clause-list serialization. -/
theorem KSATFormula.exists_hasClauseList {n k : ℕ} (Φ : KSATFormula n k) :
    ∃ CList : List (List (Literal n)), Φ.HasClauseList CList := by
  classical
  refine ⟨Φ.clauses.toList.map Finset.toList, ?_, ?_, ?_⟩
  · intro cl hcl
    rcases List.mem_map.mp hcl with ⟨c, hc, rfl⟩
    have hc' : c ∈ Φ.clauses := Finset.mem_toList.mp hc
    exact ⟨Finset.nodup_toList c, by rw [Finset.length_toList]; exact Φ.card_eq c hc',
      by simpa using hc'⟩
  · intro c hc
    exact ⟨c.toList, List.mem_map.mpr ⟨c, Finset.mem_toList.mpr hc, rfl⟩, by ext x; simp⟩
  · rw [List.map_map]
    have heq :
        (List.toFinset ∘ (Finset.toList : Finset (Literal n) → List (Literal n))) = id := by
      ext c; simp
    rw [heq, List.map_id]
    exact Finset.nodup_toList Φ.clauses

/-- Any valid clause-list serialization has length equal to `Φ.clauses.card`. -/
lemma KSATFormula.hasClauseList_length {n k : ℕ} {Φ : KSATFormula n k}
    {CList : List (List (Literal n))} (hC : Φ.HasClauseList CList) :
    CList.length = Φ.clauses.card := by
  classical
  have hset : (CList.map List.toFinset).toFinset = Φ.clauses := by
    ext c
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨cl, hcl, rfl⟩; exact (hC.1 cl hcl).2.2
    · intro hc; exact hC.2.1 c hc
  rw [← hset, List.toFinset_card_of_nodup hC.2.2, List.length_map]

/-- Integer-bank Real-RAM encoding of `(Φ, CList, σ)`:
- `0 ↦ n`, `1 ↦ CList.length`, `2 ↦ k`;
- `100 + v ↦ if σ v then 1 else 0` (`v < n`);
- `100 + 2 * n + 2 * (j * k + r) ↦ l.var`, `+ 1 ↦ if l.polarity then 1 else 0`. -/
@[expose] def encodeKSATMem {n k : ℕ} (_Φ : KSATFormula n k) (CList : List (List (Literal n)))
    (σ : Fin n → Bool) (addr : ℕ) : ℤ :=
  if addr = 0 then (n : ℤ)
  else if addr = 1 then (CList.length : ℤ)
  else if addr = 2 then (k : ℤ)
  else if hσ : 100 ≤ addr ∧ addr < 100 + n then
    if σ ⟨addr - 100, by omega⟩ = true then 1 else 0
  else if hc : 100 + 2 * n ≤ addr ∧ addr < 100 + 2 * n + 2 * CList.length * k then
    let off := addr - (100 + 2 * n)
    let idx := off / 2
    let j := idx / k
    let r := idx % k
    match (CList[j]?).bind (fun cl ↦ cl[r]?) with
    | some l => if off % 2 = 0 then (l.var : ℤ) else if l.polarity = true then 1 else 0
    | none => 0
  else 0

lemma encodeKSATMem_zero {n k : ℕ} (Φ : KSATFormula n k) (CList : List (List (Literal n)))
    (σ : Fin n → Bool) : encodeKSATMem Φ CList σ 0 = n := by simp [encodeKSATMem]

lemma encodeKSATMem_one {n k : ℕ} (Φ : KSATFormula n k) (CList : List (List (Literal n)))
    (σ : Fin n → Bool) : encodeKSATMem Φ CList σ 1 = CList.length := by
  simp [encodeKSATMem]

lemma encodeKSATMem_two {n k : ℕ} (Φ : KSATFormula n k) (CList : List (List (Literal n)))
    (σ : Fin n → Bool) : encodeKSATMem Φ CList σ 2 = k := by simp [encodeKSATMem]

lemma encodeKSATMem_sigma {n k : ℕ} (Φ : KSATFormula n k) (CList : List (List (Literal n)))
    (σ : Fin n → Bool) (v : Fin n) :
    encodeKSATMem Φ CList σ (100 + v.val) = if σ v = true then 1 else 0 := by
  unfold encodeKSATMem
  rw [ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), dite_eq_left (by omega)]
  simp

lemma encodeKSATMem_lit {n k : ℕ} (Φ : KSATFormula n k) {CList : List (List (Literal n))}
    (_hC : Φ.HasClauseList CList) (σ : Fin n → Bool) {j r : ℕ}
    (hj : j < CList.length) (hr : r < k) {cl : List (Literal n)} (hcl : CList[j]? = some cl)
    {l : Literal n} (hl : cl[r]? = some l) :
    encodeKSATMem Φ CList σ (100 + 2 * n + 2 * (j * k + r)) = (l.var : ℤ) ∧
    encodeKSATMem Φ CList σ (100 + 2 * n + 2 * (j * k + r) + 1) =
      (if l.polarity = true then 1 else 0) := by
  have hk0 : 0 < k := by omega
  have hjr_lt : j * k + r < CList.length * k := by
    calc j * k + r < j * k + k := by omega
      _ = (j + 1) * k := by ring
      _ ≤ CList.length * k := Nat.mul_le_mul_right k hj
  have h2_mul : 2 * CList.length * k = 2 * (CList.length * k) := by ring
  have hdiv : (2 * (j * k + r)) / 2 = j * k + r := by omega
  have hdiv1 : (2 * (j * k + r) + 1) / 2 = j * k + r := by omega
  have hmod : (j * k + r) / k = j ∧ (j * k + r) % k = r :=
    ⟨by rw [Nat.mul_comm j k, Nat.mul_add_div hk0, Nat.div_eq_of_lt hr, add_zero],
     by rw [Nat.mul_comm j k, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩
  constructor
  · unfold encodeKSATMem
    have hc : 100 + 2 * n ≤ 100 + 2 * n + 2 * (j * k + r) ∧
        100 + 2 * n + 2 * (j * k + r) < 100 + 2 * n + 2 * CList.length * k := by
      rw [h2_mul]; omega
    have hoff : 100 + 2 * n + 2 * (j * k + r) - (100 + 2 * n) = 2 * (j * k + r) := by omega
    rw [ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega),
      dite_eq_right (by omega), dite_eq_left hc]
    simp [hoff, hdiv, hmod.1, hmod.2, hcl, hl]
  · unfold encodeKSATMem
    have hc : 100 + 2 * n ≤ 100 + 2 * n + 2 * (j * k + r) + 1 ∧
        100 + 2 * n + 2 * (j * k + r) + 1 < 100 + 2 * n + 2 * CList.length * k := by
      rw [h2_mul]; omega
    have hoff : 100 + 2 * n + 2 * (j * k + r) + 1 - (100 + 2 * n) =
        2 * (j * k + r) + 1 := by omega
    rw [ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega),
      dite_eq_right (by omega), dite_eq_left hc]
    simp [hoff, hdiv1, hmod.1, hmod.2, hcl, hl]

end Encoding

/-! ### 2. $O(n)$ Flippability Preprocessing on Canonical `RealRAM` -/

section Preprocessing

open RealRAM

private def preInitRegs : List Instr :=
  [.iConst 10 1, .iConst 11 2, .iConst 12 100, .iAdd 13 12 0, .iAdd 14 13 0,
   .iConst 4 0, .iConst 5 0]
private def preLoop1Init : List Instr := [.iConst 15 0, .iLt 16 15 0]
private def preLoop1Body : List Instr :=
  [.iAdd 24 13 15, .iStore 24 10, .iAdd 15 15 10, .iLt 16 15 0]
private def preLoop2Init : List Instr := [.iConst 15 0, .iMov 19 14, .iLt 16 15 1]
private def preInnerInit : List Instr := [.iConst 20 0, .iConst 21 0, .iConst 17 0, .iLt 18 17 2]
private def preInnerLitLoad : List Instr :=
  [.iLoad 22 19, .iAdd 24 19 10, .iLoad 23 24, .iAdd 19 19 11,
   .iAdd 24 12 22, .iLoad 25 24, .iSub 26 25 23]
private def preInnerSatUpdate : List Instr := ifZero 26 [.iAdd 20 20 10, .iMov 21 22] []
private def preInnerStep : List Instr := [.iAdd 17 17 10, .iLt 18 17 2]
private def preInnerBody : List Instr := seq preInnerLitLoad (seq preInnerSatUpdate preInnerStep)
private def prePostClause : List Instr :=
  seq [.iSub 27 20 10] (ifZero 27 [.iAdd 24 13 21, .iStore 24 27] [])
private def preOuterStep : List Instr := [.iAdd 15 15 10, .iLt 16 15 1]
private def preLoop2Body : List Instr :=
  seq preInnerInit (seq (whileNZ 18 preInnerBody) (seq prePostClause preOuterStep))
private def preLoop3Init : List Instr := [.iConst 15 0, .iLt 16 15 0]
private def preLoop3Load : List Instr :=
  [.iAdd 24 13 15, .iLoad 28 24, .iAdd 24 12 15, .iLoad 29 24]
private def preLoop3Count : List Instr :=
  ifZero 28 [] (ifZero 29 [.iAdd 5 5 10] [.iAdd 4 4 10])
private def preLoop3Step : List Instr := [.iAdd 15 15 10, .iLt 16 15 0]
private def preLoop3Body : List Instr := seq preLoop3Load (seq preLoop3Count preLoop3Step)

/-- Relocatable `RealRAM` preprocessing fragment computing `(flippableTrueCount Φ σ,
flippableFalseCount Φ σ)` into `(imem 4, imem 5)`. -/
@[expose] def preprocessCore : List Instr :=
  seq
    [.iConst 10 1, .iConst 11 2, .iConst 12 100, .iAdd 13 12 0, .iAdd 14 13 0,
     .iConst 4 0, .iConst 5 0]
    (seq (seq [.iConst 15 0, .iLt 16 15 0]
        (whileNZ 16 [.iAdd 24 13 15, .iStore 24 10, .iAdd 15 15 10, .iLt 16 15 0]))
      (seq (seq [.iConst 15 0, .iMov 19 14, .iLt 16 15 1]
          (whileNZ 16
            (seq [.iConst 20 0, .iConst 21 0, .iConst 17 0, .iLt 18 17 2]
              (seq (whileNZ 18
                  (seq [.iLoad 22 19, .iAdd 24 19 10, .iLoad 23 24, .iAdd 19 19 11,
                        .iAdd 24 12 22, .iLoad 25 24, .iSub 26 25 23]
                    (seq (ifZero 26 [.iAdd 20 20 10, .iMov 21 22] [])
                      [.iAdd 17 17 10, .iLt 18 17 2])))
                (seq (seq [.iSub 27 20 10] (ifZero 27 [.iAdd 24 13 21, .iStore 24 27] []))
                  [.iAdd 15 15 10, .iLt 16 15 1])))))
        (seq [.iConst 15 0, .iLt 16 15 0]
          (whileNZ 16
            (seq [.iAdd 24 13 15, .iLoad 28 24, .iAdd 24 12 15, .iLoad 29 24]
              (seq (ifZero 28 [] (ifZero 29 [.iAdd 5 5 10] [.iAdd 4 4 10]))
                [.iAdd 15 15 10, .iLt 16 15 0]))))))

/-- Complete halting `RealRAM` program for $O(n)$ flippable-variable preprocessing. -/
@[expose] def preprocessFlippableProg : List Instr :=
  seq preprocessCore [.halt]

lemma preprocessFlippableProg_def :
    preprocessFlippableProg = seq preprocessCore [.halt] := by rfl

private def isCritClause {n : ℕ} (σ : Fin n → Bool) (v : Fin n)
    (cl : List (Literal n)) : Bool :=
  decide (cl.countP (fun l ↦ decide (l.eval σ = true)) = 1) &&
    cl.any fun l ↦ decide (l.eval σ = true ∧ l.var = v)

private def isCritPrefix {n : ℕ} (CList : List (List (Literal n))) (σ : Fin n → Bool)
    (j : ℕ) (v : Fin n) : Bool :=
  (CList.take j).any (isCritClause σ v)

private lemma isCritPrefix_eq_true_iff {n : ℕ} (CList : List (List (Literal n)))
    (σ : Fin n → Bool) (j : ℕ) (v : Fin n) :
    isCritPrefix CList σ j v = true ↔
      ∃ j' < j, ∃ cl, CList[j']? = some cl ∧
        cl.countP (fun l ↦ decide (l.eval σ = true)) = 1 ∧
        ∃ l ∈ cl, l.eval σ = true ∧ l.var = v := by
  simp only [isCritPrefix, isCritClause, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨cl, hcl, hcnt, l, hl, hle, hv⟩
    obtain ⟨i, hi, hic⟩ := List.mem_iff_getElem.mp hcl
    rw [List.length_take] at hi
    have hij : i < j := lt_of_lt_of_le hi (Nat.min_le_left _ _)
    have hic' : CList[i]? = some cl := by
      rw [← hic, List.getElem_take,
        List.getElem?_eq_getElem (lt_of_lt_of_le hi (Nat.min_le_right _ _))]
    exact ⟨i, hij, cl, hic', hcnt, l, hl, hle, hv⟩
  · rintro ⟨j', hj', cl, hget, hcnt, l, hl, hle, hv⟩
    refine ⟨cl, ?_, hcnt, l, hl, hle, hv⟩
    have hj'_len : j' < CList.length := (List.getElem?_eq_some_iff.mp hget).1
    refine List.mem_iff_getElem.mpr ⟨j', by simp [List.length_take, hj', hj'_len], ?_⟩
    rw [List.getElem_take]
    exact Option.some.inj ((List.getElem?_eq_getElem hj'_len).symm.trans hget)

private lemma not_isCritPrefix_iff_isFlippable {n k : ℕ} {Φ : KSATFormula n k}
    {CList : List (List (Literal n))} (hC : Φ.HasClauseList CList) {σ : Fin n → Bool}
    (hσ : Φ.Satisfies σ) (v : Fin n) :
    isCritPrefix CList σ CList.length v = false ↔ Φ.IsFlippable σ v := by
  rw [← Bool.not_eq_true, isCritPrefix_eq_true_iff, KSATFormula.isFlippable_iff]
  constructor
  · intro hnc
    refine ⟨hσ, ?_⟩
    rw [KSATFormula.satisfies_iff]
    intro c hc
    obtain ⟨cl, hcl, rfl⟩ := hC.2.1 c hc
    obtain ⟨j', hj', hj'eq⟩ := List.mem_iff_getElem.mp hcl
    have hget : CList[j']? = some cl := by simp [List.getElem?_eq_getElem hj', hj'eq]
    have hsatc : evalClause cl.toFinset σ = true := (KSATFormula.satisfies_iff.mp hσ) _ hc
    rw [evalClause_eq_true_iff] at hsatc
    obtain ⟨l, hl, hle⟩ := hsatc
    have hlcl : l ∈ cl := List.mem_toFinset.mp hl
    rw [evalClause_eq_true_iff]
    by_cases hv : l.var = v
    · have hne1 : cl.countP (fun l' ↦ decide (l'.eval σ = true)) ≠ 1 := fun h1 ↦
        hnc ⟨j', hj', cl, hget, h1, l, hlcl, hle, hv⟩
      have hpos : 0 < cl.countP (fun l' ↦ decide (l'.eval σ = true)) :=
        List.countP_pos_iff.mpr ⟨l, hlcl, by simp [hle]⟩
      have hge2 : 2 ≤ cl.countP (fun l' ↦ decide (l'.eval σ = true)) := by omega
      have hfilter : 2 ≤ (cl.filter (fun l' ↦ decide (l'.eval σ = true))).length := by
        simpa [List.countP_eq_length_filter] using hge2
      have hne_pair : ∃ l₂ ∈ cl, l₂.eval σ = true ∧ l₂ ≠ l := by
        by_contra hnone; push Not at hnone
        have hsub : cl.filter (fun l' ↦ decide (l'.eval σ = true)) ⊆ [l] := fun x hx ↦ by
          rw [List.mem_filter] at hx
          simp [hnone x hx.1 (of_decide_eq_true hx.2)]
        have hcard : (cl.filter (fun l' ↦ decide (l'.eval σ = true))).toFinset.card ≤
            ({l} : Finset (Literal n)).card :=
          Finset.card_le_card fun x hx ↦ by simpa using hsub (List.mem_toFinset.mp hx)
        rw [List.toFinset_card_of_nodup ((hC.1 cl hcl).1.filter _), Finset.card_singleton] at hcard
        omega
      obtain ⟨l₂, hl₂, hl₂e, hne⟩ := hne_pair
      have hdv := (Term.hasDistinctVars_iff _).mp (Φ.hasDistinctVars cl.toFinset (hC.1 cl hcl).2.2)
      have hvar_ne : l₂.var ≠ l.var := by
        intro heq
        exact hne (hdv l₂ (List.mem_toFinset.mpr hl₂) l (List.mem_toFinset.mpr hlcl) heq)
      refine ⟨l₂, List.mem_toFinset.mpr hl₂, ?_⟩
      rw [Literal.eval_eq_true_iff] at hl₂e ⊢
      rwa [flipVar_of_ne σ (by rw [hv] at hvar_ne; exact hvar_ne)]
    · refine ⟨l, hl, ?_⟩
      rw [Literal.eval_eq_true_iff] at hle ⊢
      rwa [flipVar_of_ne σ hv]
  · rintro ⟨_, hfl⟩ ⟨j', hj', cl, hget, hcnt, l, hlcl, hle, hv⟩
    have hc : cl.toFinset ∈ Φ.clauses := (hC.1 cl (List.mem_of_getElem? hget)).2.2
    have hsatf : evalClause cl.toFinset (flipVar σ v) = true :=
      (KSATFormula.satisfies_iff.mp hfl) _ hc
    rw [evalClause_eq_true_iff] at hsatf
    obtain ⟨l', hl', hl'e⟩ := hsatf
    have hl'cl : l' ∈ cl := List.mem_toFinset.mp hl'
    by_cases heq : l' = l
    · subst heq
      rw [Literal.eval_eq_true_iff] at hle hl'e
      rw [hv, flipVar_same] at hl'e
      cases hσv : σ v <;> cases hl'p : l'.polarity <;>
        simp [hv, hσv, hl'p] at hle hl'e
    · have hdv := (Term.hasDistinctVars_iff _).mp (Φ.hasDistinctVars cl.toFinset hc)
      have hvar_ne : l'.var ≠ v := by
        rw [← hv]
        intro hveq
        exact heq (hdv l' hl' l (List.mem_toFinset.mpr hlcl) hveq)
      have hl'σ : l'.eval σ = true := by
        rw [Literal.eval_eq_true_iff] at hl'e ⊢
        rwa [flipVar_of_ne σ hvar_ne] at hl'e
      have hlen2 : 2 ≤ (cl.filter (fun x ↦ decide (x.eval σ = true))).length := by
        have hsub : ({l, l'} : Finset (Literal n)) ⊆
            (cl.filter (fun x ↦ decide (x.eval σ = true))).toFinset := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · rw [List.mem_toFinset, List.mem_filter]; exact ⟨hlcl, decide_eq_true hle⟩
          · rw [List.mem_toFinset, List.mem_filter]; exact ⟨hl'cl, decide_eq_true hl'σ⟩
        have hcard2 : 2 ≤ ({l, l'} : Finset (Literal n)).card :=
          Finset.card_pair (Ne.symm heq) ▸ le_rfl
        exact (hcard2.trans (Finset.card_le_card hsub)).trans (List.toFinset_card_le _)
      rw [← List.countP_eq_length_filter] at hlen2
      omega

private lemma preInitRegs_exitsAt {n k : ℕ} (Φ : KSATFormula n k)
    (CList : List (List (Literal n))) (σ : Fin n → Bool)
    {s : State} (hs : s.pc = 0) (hh : s.halted = false)
    (him : s.imem = encodeKSATMem Φ CList σ) :
    ∃ s',
      ExitsAt preInitRegs s 7 s' ∧
      s'.imem 0 = n ∧ s'.imem 1 = CList.length ∧ s'.imem 2 = k ∧
      s'.imem 4 = 0 ∧ s'.imem 5 = 0 ∧
      s'.imem 10 = 1 ∧ s'.imem 11 = 2 ∧
      s'.imem 12 = 100 ∧ s'.imem 13 = 100 + (n : ℤ) ∧ s'.imem 14 = 100 + 2 * (n : ℤ) ∧
      (∀ addr ≥ 100, s'.imem addr = encodeKSATMem Φ CList σ addr) ∧
      s'.rmem = s.rmem := by
  refine ⟨execList preInitRegs s,
    exitsAt_of_isStraightLine (by simp [preInitRegs, IsStraightLine]) hs hh, ?_⟩
  simp only [preInitRegs, execList, execInstr, State.writeI, him]
  refine ⟨by simp [encodeKSATMem_zero], by simp [encodeKSATMem_one],
    by simp [encodeKSATMem_two], by simp, by simp, by simp,
    by simp, by simp, by simp [encodeKSATMem_zero], by simp [encodeKSATMem_zero]; ring,
    fun addr haddr ↦ by
      simp [show addr ≠ 5 by omega, show addr ≠ 4 by omega,
        show addr ≠ 14 by omega, show addr ≠ 13 by omega, show addr ≠ 12 by omega,
        show addr ≠ 11 by omega, show addr ≠ 10 by omega],
    trivial⟩

private lemma preLoop1_exitsAt {n k : ℕ} (Φ : KSATFormula n k)
    (CList : List (List (Literal n))) (σ : Fin n → Bool)
    {s : State} (hs : s.pc = 0) (hh : s.halted = false)
    (h0 : s.imem 0 = n) (h1 : s.imem 1 = CList.length) (h2 : s.imem 2 = k)
    (h4 : s.imem 4 = 0) (h5 : s.imem 5 = 0)
    (h10 : s.imem 10 = 1) (h11 : s.imem 11 = 2)
    (h12 : s.imem 12 = 100) (h13 : s.imem 13 = 100 + (n : ℤ))
    (h14 : s.imem 14 = 100 + 2 * (n : ℤ))
    (harr : ∀ addr ≥ 100, s.imem addr = encodeKSATMem Φ CList σ addr) :
    ∃ t s',
      ExitsAt (seq preLoop1Init (whileNZ 16 preLoop1Body)) s t s' ∧
      t ≤ 6 * n + 3 ∧
      s'.imem 0 = n ∧ s'.imem 1 = CList.length ∧ s'.imem 2 = k ∧
      s'.imem 4 = 0 ∧ s'.imem 5 = 0 ∧
      s'.imem 10 = 1 ∧ s'.imem 11 = 2 ∧
      s'.imem 12 = 100 ∧ s'.imem 13 = 100 + (n : ℤ) ∧ s'.imem 14 = 100 + 2 * (n : ℤ) ∧
      (∀ v : Fin n, s'.imem (100 + v.val) = if σ v = true then 1 else 0) ∧
      (∀ v : Fin n, s'.imem (100 + n + v.val) = 1) ∧
      (∀ addr ≥ 100 + 2 * n, s'.imem addr = encodeKSATMem Φ CList σ addr) ∧
      s'.rmem = s.rmem := by
  let s₁ := execList preLoop1Init s
  have hs₁ : ExitsAt preLoop1Init s 2 s₁ :=
    exitsAt_of_isStraightLine (by simp [preLoop1Init, IsStraightLine]) hs hh
  let Inv : (ℕ → ℝ) → (ℕ → ℤ) → Prop := fun rm im ↦
    rm = s.rmem ∧ im 0 = n ∧ im 1 = CList.length ∧ im 2 = k ∧
    im 4 = 0 ∧ im 5 = 0 ∧ im 10 = 1 ∧ im 11 = 2 ∧
    im 12 = 100 ∧ im 13 = 100 + (n : ℤ) ∧ im 14 = 100 + 2 * (n : ℤ) ∧
    (∃ v : ℕ, v ≤ n ∧ im 15 = v ∧ im 16 = (if v < n then 1 else 0) ∧
      (∀ i < v, im (100 + n + i) = 1) ∧
      (∀ addr, 100 ≤ addr → addr < 100 + n ∨ 100 + 2 * n ≤ addr →
        im addr = encodeKSATMem Φ CList σ addr))
  let variant : (ℕ → ℝ) → (ℕ → ℤ) → ℕ := fun _ im ↦ n - (im 15).natAbs
  have hInv1 : Inv s₁.rmem s₁.imem := by
    simp only [s₁, preLoop1Init, execList, execInstr, State.writeI]
    dsimp only [Inv]
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      0, Nat.zero_le n, rfl, ?_, ?_, ?_⟩
    all_goals try (solve
      | simp [h0, h1, h2, h4, h5, h10, h11, h12, h13, h14])
    · intro addr ha1 _; simp [show addr ≠ 16 by omega, show addr ≠ 15 by omega, harr addr ha1]
  have hloop := whileNZ_exitsAt_of_variant 16 preLoop1Body Inv variant 4
    ∅ (Finset.range (100 + 2 * n))
    (fun st _ hhal hI hnz ↦ by
      rcases hI with ⟨hrm, hi0, hi1, hi2, hi4, hi5, hi10, hi11, hi12, hi13, hi14,
        v, hvn, hi15, hi16, hones, hrest⟩
      have hv_lt : v < n := by by_contra hge; simp only [hge, ite_false] at hi16; exact hnz hi16
      let s0 := { st with pc := 0, steps := st.steps + 1 }
      let s_a := s0.writeI 24 (s0.imem 13 + s0.imem 15)
      let s_b := s_a.writeI (s_a.imem 24).natAbs (s_a.imem 10)
      let s_c := s_b.writeI 15 (s_b.imem 15 + s_b.imem 10)
      let st' := execList preLoop1Body s0
      have hadr : (s_a.imem 24).natAbs = 100 + n + v := by
        simp [s_a, s0, State.writeI_imem_self, hi13, hi15]; omega
      have hst'_eq : st' = s_c.writeI 16 (if s_c.imem 15 < s_c.imem 0 then 1 else 0) := rfl
      have hsb {a} (ha : a ≤ 15) {z} (e : st.imem a = z) : s_b.imem a = z := by
        rw [State.writeI_imem_of_ne _ (by rw [hadr]; omega), State.writeI_imem_of_ne _ (by omega)]
        exact e
      have hsc_15 : s_c.imem 15 = (v + 1 : ℤ) := by
        rw [State.writeI_imem_self, hsb (by decide) hi15, hsb (by decide) hi10]
      have hsc_0 : s_c.imem 0 = n := by
        rw [State.writeI_imem_of_ne _ (by decide), hsb (by decide) hi0]
      have hst'_15 : st'.imem 15 = (v + 1 : ℤ) := by
        rw [hst'_eq, State.writeI_imem_of_ne _ (by decide), hsc_15]
      have hst'_16 : st'.imem 16 = if v + 1 < n then 1 else 0 := by
        rw [hst'_eq, State.writeI_imem_self, hsc_15, hsc_0]
        simp [show ((v : ℤ) + 1 < n ↔ v + 1 < n) by omega]
      have hst'_fix : ∀ a, a ≠ 16 → a ≠ 15 → a ≠ 100 + n + v → a ≠ 24 →
          st'.imem a = st.imem a := fun a ha16 ha15 had ha24 ↦ by
        rw [hst'_eq, State.writeI_imem_of_ne _ ha16, State.writeI_imem_of_ne _ ha15,
          State.writeI_imem_of_ne _ (by rw [hadr]; exact had), State.writeI_imem_of_ne _ ha24]
      have hst'_v : st'.imem (100 + n + v) = 1 := by
        rw [hst'_eq, State.writeI_imem_of_ne _ (by omega), State.writeI_imem_of_ne _ (by omega),
          ← hadr, State.writeI_imem_self, State.writeI_imem_of_ne _ (by decide)]
        exact hi10
      refine ⟨4, st', exitsAt_of_isStraightLine (by simp [preLoop1Body, IsStraightLine])
        rfl hhal, le_rfl, ?_, ?_, by
          dsimp [st', preLoop1Body, execList, execInstr, State.writeI, s0]
          exact Finset.subset_union_left, ?_⟩
      · have g {a} (ha : a ≤ 14) {z} (e : st.imem a = z) : st'.imem a = z :=
          (hst'_fix a (by omega) (by omega) (by omega) (by omega)).trans e
        refine ⟨hrm, g (by decide) hi0, g (by decide) hi1, g (by decide) hi2,
          g (by decide) hi4, g (by decide) hi5, g (by decide) hi10, g (by decide) hi11,
          g (by decide) hi12, g (by decide) hi13, g (by decide) hi14,
          v + 1, hv_lt, hst'_15, hst'_16, ?_, ?_⟩
        · intro i hi; by_cases hiv : i = v
          · subst hiv; exact hst'_v
          · rw [hst'_fix _ (by omega) (by omega) (by omega) (by omega)]; exact hones i (by omega)
        · intro addr ha1 ha2
          rw [hst'_fix addr (by omega) (by omega) (by rcases ha2 with h | h <;> omega) (by omega)]
          exact hrest addr ha1 ha2
      · simp only [variant]
        rw [hst'_15, show (st.imem 15).natAbs = v by rw [hi15]; simp]
        omega
      · intro x hx
        change x ∈ insert 16 (insert 15 (insert (s_a.imem 24).natAbs (insert 24 st.writtenI)))
          at hx
        rw [hadr] at hx; simp only [Finset.mem_insert] at hx
        rcases hx with rfl | rfl | rfl | rfl | hx <;>
          try exact Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))
        exact Finset.mem_union_left _ hx)
    (s := { s₁ with pc := 0 }) rfl hs₁.2.2.2 hInv1
  rcases hloop with ⟨tL, s₂, hExL, htL, hInv2, hcond2, _, _⟩
  refine ⟨2 + tL, { s₂ with pc := (seq preLoop1Init (whileNZ 16 preLoop1Body)).length },
    seq_exitsAt hs hs₁ hExL, ?_, ?_⟩
  · have hv0 : variant s₁.rmem s₁.imem = n := by
      have : s₁.imem 15 = 0 := by simp [s₁, preLoop1Init, execList, execInstr, State.writeI]
      simp [variant, this]
    rw [hv0] at htL; omega
  · rcases hInv2 with ⟨hrm, hi0, hi1, hi2, hi4, hi5, hi10, hi11, hi12, hi13, hi14,
      v, hvn, hi15, hi16, hones, hrest⟩
    have hv_eq : v = n := by
      by_contra hne; have hlt : v < n := Nat.lt_of_le_of_ne hvn hne; simp [hlt] at hi16; omega
    refine ⟨hi0, hi1, hi2, hi4, hi5, hi10, hi11, hi12, hi13, hi14,
      fun u ↦ ?_, fun u ↦ hones u.val (hv_eq ▸ u.isLt),
      fun addr ha ↦ hrest addr (by omega) (Or.inr ha), hrm⟩
    rw [hrest (100 + u.val) (by omega) (Or.inl (by omega)), encodeKSATMem_sigma]

private lemma preInnerLoop_exitsAt {n k : ℕ} (Φ : KSATFormula n k)
    (CList : List (List (Literal n))) (σ : Fin n → Bool)
    {j : ℕ} (hj : j < CList.length) {cl : List (Literal n)} (hcl : CList[j]? = some cl)
    (hC : Φ.HasClauseList CList)
    {s : State} (hs : s.pc = 0) (hh : s.halted = false)
    (h0 : s.imem 0 = n) (h1 : s.imem 1 = CList.length) (h2 : s.imem 2 = k)
    (h4 : s.imem 4 = 0) (h5 : s.imem 5 = 0)
    (h10 : s.imem 10 = 1) (h11 : s.imem 11 = 2)
    (h12 : s.imem 12 = 100) (h13 : s.imem 13 = 100 + (n : ℤ))
    (h14 : s.imem 14 = 100 + 2 * (n : ℤ))
    (h15 : s.imem 15 = j) (h16 : s.imem 16 = 1)
    (h19 : s.imem 19 = 100 + 2 * (n : ℤ) + 2 * ((j * k : ℕ) : ℤ))
    (harr : ∀ addr ≥ 100, (addr < 100 + n ∨ 100 + 2 * n ≤ addr) →
      s.imem addr = encodeKSATMem Φ CList σ addr) :
    ∃ t s',
      ExitsAt (seq preInnerInit (whileNZ 18 preInnerBody)) s t s' ∧
      t ≤ 15 * k + 5 ∧
      s'.imem 0 = n ∧ s'.imem 1 = CList.length ∧ s'.imem 2 = k ∧
      s'.imem 4 = 0 ∧ s'.imem 5 = 0 ∧
      s'.imem 10 = 1 ∧ s'.imem 11 = 2 ∧
      s'.imem 12 = 100 ∧ s'.imem 13 = 100 + (n : ℤ) ∧ s'.imem 14 = 100 + 2 * (n : ℤ) ∧
      s'.imem 15 = j ∧ s'.imem 16 = 1 ∧
      s'.imem 19 = 100 + 2 * (n : ℤ) + 2 * (((j + 1) * k : ℕ) : ℤ) ∧
      s'.imem 20 = (cl.countP (fun l ↦ decide (l.eval σ = true)) : ℤ) ∧
      (s'.imem 20 = 1 → ∃ l ∈ cl, l.eval σ = true ∧ (l.var : ℤ) = s'.imem 21) ∧
      (∀ addr ≥ 100, s'.imem addr = s.imem addr) ∧
      s'.rmem = s.rmem ∧
      s'.writtenR ⊆ s.writtenR ∧
      s'.writtenI ⊆ s.writtenI ∪ Finset.range 30 := by
  have hcl_len : cl.length = k := (hC.1 cl (List.mem_of_getElem? hcl)).2.1
  let s₁ := execList preInnerInit s
  have hs₁ : ExitsAt preInnerInit s 4 s₁ :=
    exitsAt_of_isStraightLine (by simp [preInnerInit, IsStraightLine]) hs hh
  let Inv : (ℕ → ℝ) → (ℕ → ℤ) → Prop := fun rm im ↦
    rm = s.rmem ∧ im 0 = n ∧ im 1 = CList.length ∧ im 2 = k ∧
    im 4 = 0 ∧ im 5 = 0 ∧ im 10 = 1 ∧ im 11 = 2 ∧
    im 12 = 100 ∧ im 13 = 100 + (n : ℤ) ∧ im 14 = 100 + 2 * (n : ℤ) ∧
    im 15 = j ∧ im 16 = 1 ∧
    (∀ addr ≥ 100, im addr = s.imem addr) ∧
    (∃ r : ℕ, r ≤ k ∧ im 17 = r ∧ im 18 = (if r < k then 1 else 0) ∧
      im 19 = 100 + 2 * (n : ℤ) + 2 * ((j * k + r : ℕ) : ℤ) ∧
      im 20 = ((cl.take r).countP (fun l ↦ decide (l.eval σ = true)) : ℤ) ∧
      (im 20 = 1 → ∃ l ∈ cl.take r, l.eval σ = true ∧ (l.var : ℤ) = im 21))
  let variant : (ℕ → ℝ) → (ℕ → ℤ) → ℕ := fun _ im ↦ k - (im 17).natAbs
  have hInv1 : Inv s₁.rmem s₁.imem := by
    simp only [s₁, preInnerInit, execList, execInstr, State.writeI]
    dsimp only [Inv]
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      0, Nat.zero_le k, rfl, ?_, ?_, rfl, ?_⟩
    all_goals try (solve
      | simp [Function.update_apply, h0, h1, h2, h4, h5, h10, h11, h12, h13,
          h14, h15, h16])
    · intro addr ha
      simp [show addr ≠ 18 by omega, show addr ≠ 17 by omega,
        show addr ≠ 21 by omega, show addr ≠ 20 by omega]
    · simp only [Function.update_of_ne (by decide : (19 : ℕ) ≠ 18),
        Function.update_of_ne (by decide : (19 : ℕ) ≠ 17),
        Function.update_of_ne (by decide : (19 : ℕ) ≠ 21),
        Function.update_of_ne (by decide : (19 : ℕ) ≠ 20)]
      rw [h19]; push_cast; ring
  have hloop := whileNZ_exitsAt_of_variant 18 preInnerBody Inv variant 13 ∅ (Finset.range 30)
    (fun st _ hhal hI hnz ↦ by
      rcases hI with ⟨hrm, hi0, hi1, hi2, hi4, hi5, hi10, hi11, hi12, hi13, hi14,
        hi15, hi16, him_eq, r, hrk, hi17, hi18, hi19, hi20, hlast⟩
      have hr_lt : r < k := by
        by_contra hge; simp only [hge, ite_false] at hi18; exact hnz hi18
      have hcl_r : cl[r]? = some (cl[r]'(by omega)) := List.getElem?_eq_getElem (by omega)
      set l : Literal n := cl[r]'(by omega)
      have hlit := encodeKSATMem_lit Φ hC σ hj hr_lt hcl hcl_r
      have ha_ptr : (st.imem 19).natAbs = 100 + 2 * n + 2 * (j * k + r) := by rw [hi19]; omega
      have ha_ptr1 : (st.imem 19 + st.imem 10).natAbs = 100 + 2 * n + 2 * (j * k + r) + 1 := by
        rw [hi19, hi10]; omega
      have hmem_ptr : st.imem (st.imem 19).natAbs = (l.var : ℤ) := by
        rw [ha_ptr, him_eq _ (by omega), harr _ (by omega) (Or.inr (by omega)), hlit.1]
      have hmem_ptr1 : st.imem (st.imem 19 + st.imem 10).natAbs =
          (if l.polarity = true then 1 else 0) := by
        rw [ha_ptr1, him_eq _ (by omega), harr _ (by omega) (Or.inr (by omega)), hlit.2]
      have hmem_sig : st.imem (100 + l.var.val) = if σ l.var = true then 1 else 0 := by
        rw [him_eq _ (by omega), harr _ (by omega) (Or.inl (by omega)), encodeKSATMem_sigma]
      let st1 := execList preInnerLitLoad { st with pc := 0, steps := st.steps + 1 }
      have hs1 : ExitsAt preInnerLitLoad { st with pc := 0, steps := st.steps + 1 } 7 st1 :=
        exitsAt_of_isStraightLine (by simp [preInnerLitLoad, IsStraightLine]) rfl hhal
      have hst1_26 : st1.imem 26 =
          (if σ l.var = true then (1 : ℤ) else 0) - (if l.polarity = true then 1 else 0) := by
        let s0 := { st with pc := 0, steps := st.steps + 1 }
        let s1 := s0.writeI 22 (s0.imem (s0.imem 19).natAbs)
        let s2 := s1.writeI 24 (s1.imem 19 + s1.imem 10)
        let s3 := s2.writeI 23 (s2.imem (s2.imem 24).natAbs)
        let s4 := s3.writeI 19 (s3.imem 19 + s3.imem 11)
        let s5 := s4.writeI 24 (s4.imem 12 + s4.imem 22)
        let s6 := s5.writeI 25 (s5.imem (s5.imem 24).natAbs)
        have h1_22 : s1.imem 22 = (l.var : ℤ) := by rw [State.writeI_imem_self]; exact hmem_ptr
        have h2_24 : (s2.imem 24).natAbs = 100 + 2 * n + 2 * (j * k + r) + 1 := by
          rw [State.writeI_imem_self, State.writeI_imem_of_ne _ (by decide),
            State.writeI_imem_of_ne _ (by decide)]; exact ha_ptr1
        have h3_23 : s3.imem 23 = if l.polarity = true then 1 else 0 := by
          rw [State.writeI_imem_self, h2_24, State.writeI_imem_of_ne _ (by omega),
            State.writeI_imem_of_ne _ (by omega), ← ha_ptr1]; exact hmem_ptr1
        have h4_22 : s4.imem 22 = (l.var : ℤ) := by
          rw [State.writeI_imem_of_ne _ (by decide), State.writeI_imem_of_ne _ (by decide),
            State.writeI_imem_of_ne _ (by decide), h1_22]
        have h4_12 : s4.imem 12 = 100 := by
          rw [State.writeI_imem_of_ne _ (by decide), State.writeI_imem_of_ne _ (by decide),
            State.writeI_imem_of_ne _ (by decide), State.writeI_imem_of_ne _ (by decide)]
          exact hi12
        have h5_24 : (s5.imem 24).natAbs = 100 + l.var.val := by
          rw [State.writeI_imem_self, h4_12, h4_22]; omega
        have h6_25 : s6.imem 25 = if σ l.var = true then 1 else 0 := by
          rw [State.writeI_imem_self, h5_24, State.writeI_imem_of_ne _ (by omega),
            State.writeI_imem_of_ne _ (by omega), State.writeI_imem_of_ne _ (by omega),
            State.writeI_imem_of_ne _ (by omega), State.writeI_imem_of_ne _ (by omega)]
          exact hmem_sig
        have h6_23 : s6.imem 23 = if l.polarity = true then 1 else 0 := by
          rw [State.writeI_imem_of_ne _ (by decide), State.writeI_imem_of_ne _ (by decide),
            State.writeI_imem_of_ne _ (by decide), h3_23]
        change (s6.writeI 26 (s6.imem 25 - s6.imem 23)).imem 26 = _
        rw [State.writeI_imem_self, h6_25, h6_23]
      have hst1_26_zero : st1.imem 26 = 0 ↔ l.eval σ = true := by
        rw [hst1_26, Literal.eval_eq_true_iff]; cases σ l.var <;> cases l.polarity <;> simp
      obtain ⟨hst1_0, hst1_1, hst1_2, hst1_4, hst1_5, hst1_10, hst1_11, hst1_12,
          hst1_13, hst1_14, hst1_15, hst1_16, hst1_17, hst1_18⟩ :
          st1.imem 0 = n ∧ st1.imem 1 = CList.length ∧ st1.imem 2 = k ∧
          st1.imem 4 = 0 ∧ st1.imem 5 = 0 ∧ st1.imem 10 = 1 ∧ st1.imem 11 = 2 ∧
          st1.imem 12 = 100 ∧ st1.imem 13 = 100 + (n : ℤ) ∧
          st1.imem 14 = 100 + 2 * (n : ℤ) ∧ st1.imem 15 = j ∧ st1.imem 16 = 1 ∧
          st1.imem 17 = r ∧ st1.imem 18 = 1 := by
        simp [st1, preInnerLitLoad, execList, execInstr, State.writeI, Function.update_of_ne,
          hi0, hi1, hi2, hi4, hi5, hi10, hi11, hi12, hi13, hi14, hi15, hi16, hi17, hi18,
          hr_lt]
      have hst1_19 : st1.imem 19 = 100 + 2 * (n : ℤ) + 2 * ((j * k + r : ℕ) : ℤ) + 2 := by
        simp [st1, preInnerLitLoad, execList, execInstr, State.writeI, Function.update_apply,
          hi19, hi11]
      have hst1_20 : st1.imem 20 =
          ((cl.take r).countP (fun l' ↦ decide (l'.eval σ = true)) : ℤ) := by
        simp [st1, preInnerLitLoad, execList, execInstr, State.writeI, Function.update_of_ne, hi20]
      have hst1_21 : st1.imem 21 = st.imem 21 := by
        simp [st1, preInnerLitLoad, execList, execInstr, State.writeI, Function.update_of_ne]
      have hst1_22 : st1.imem 22 = (l.var : ℤ) := by
        simp [st1, preInnerLitLoad, execList, execInstr, State.writeI, Function.update_apply,
          hmem_ptr]
      have hst1_arr : ∀ addr ≥ 100, st1.imem addr = s.imem addr := fun addr ha ↦ by
        simp [st1, preInnerLitLoad, execList, execInstr, State.writeI,
          Function.update_of_ne (by omega : addr ≠ 26),
          Function.update_of_ne (by omega : addr ≠ 25),
          Function.update_of_ne (by omega : addr ≠ 24),
          Function.update_of_ne (by omega : addr ≠ 19),
          Function.update_of_ne (by omega : addr ≠ 23),
          Function.update_of_ne (by omega : addr ≠ 22), him_eq addr ha]
      have hbranch := ifZero_exitsAt (s := { st1 with pc := 0 }) (cond := 26)
        (pThen := [.iAdd 20 20 10, .iMov 21 22]) (pElse := []) rfl hs1.2.2.2
        (fun _ ↦ exitsAt_of_isStraightLine (by simp [IsStraightLine]) rfl hs1.2.2.2)
        (fun _ ↦ exitsAt_of_isStraightLine (by simp [IsStraightLine]) rfl hs1.2.2.2)
      rcases hbranch with ⟨tB, st2, hExB, hB_then, hB_else⟩
      have htB_le : tB ≤ 3 := by
        by_cases hz : st1.imem 26 = 0 <;> [rw [(hB_then hz).1]; rw [(hB_else hz).1]] <;> simp
      let st3 := execList preInnerStep { st2 with pc := 0 }
      have hs3 : ExitsAt preInnerStep { st2 with pc := 0 } 2 st3 :=
        exitsAt_of_isStraightLine (by simp [preInnerStep, IsStraightLine]) rfl hExB.2.2.2
      have hEx23 := seq_exitsAt (s := { st1 with pc := 0 }) rfl hExB hs3
      have hEx123 := seq_exitsAt rfl hs1 hEx23
      have htake : cl.take (r + 1) = cl.take r ++ [l] := by
        rw [List.take_add_one, hcl_r, Option.toList_some]
      have hst1_wI : st1.writtenI ⊆ st.writtenI ∪ Finset.range 30 := by
        intro x hx
        simp only [st1, preInnerLitLoad, execList, execInstr, State.writeI,
          Finset.mem_insert] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hx <;>
          try exact Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))
        exact Finset.mem_union_left _ hx
      have hst2_eq : st2.imem 0 = n ∧ st2.imem 1 = CList.length ∧ st2.imem 2 = k ∧
          st2.imem 4 = 0 ∧ st2.imem 5 = 0 ∧ st2.imem 10 = 1 ∧
          st2.imem 11 = 2 ∧ st2.imem 12 = 100 ∧ st2.imem 13 = 100 + (n : ℤ) ∧
          st2.imem 14 = 100 + 2 * (n : ℤ) ∧ st2.imem 15 = j ∧ st2.imem 16 = 1 ∧
          st2.imem 17 = r ∧
          st2.imem 19 = 100 + 2 * (n : ℤ) + 2 * ((j * k + (r + 1) : ℕ) : ℤ) ∧
          st2.imem 20 = ((cl.take (r + 1)).countP (fun l' ↦ decide (l'.eval σ = true)) : ℤ) ∧
          (st2.imem 20 = 1 →
            ∃ l' ∈ cl.take (r + 1), l'.eval σ = true ∧ (l'.var : ℤ) = st2.imem 21) ∧
          (∀ addr ≥ 100, st2.imem addr = s.imem addr) ∧ st2.rmem = s.rmem ∧
          st2.writtenR = st.writtenR ∧ st2.writtenI ⊆ st.writtenI ∪ Finset.range 30 := by
        by_cases hz : st1.imem 26 = 0
        · obtain ⟨_, hst2_eq'⟩ := hB_then hz
          have hle : l.eval σ = true := hst1_26_zero.mp hz
          have hfix2 : ∀ a, a ≠ 21 → a ≠ 20 → st2.imem a = st1.imem a :=
            fun a ha1 ha2 ↦ by
              rw [hst2_eq']; simp only [execList, execInstr]
              rw [State.writeI_imem_of_ne _ ha1, State.writeI_imem_of_ne _ ha2]
          have g {a} (ha : a ≤ 19) {z} (e : st1.imem a = z) : st2.imem a = z :=
            (hfix2 a (by omega) (by omega)).trans e
          refine ⟨g (by decide) hst1_0, g (by decide) hst1_1, g (by decide) hst1_2,
            g (by decide) hst1_4, g (by decide) hst1_5,
            g (by decide) hst1_10, g (by decide) hst1_11, g (by decide) hst1_12,
            g (by decide) hst1_13, g (by decide) hst1_14, g (by decide) hst1_15,
            g (by decide) hst1_16, g (by decide) hst1_17,
            by rw [g (by decide) hst1_19]; push_cast; ring, ?_, ?_,
            fun addr ha ↦ (hfix2 addr (by omega) (by omega)).trans (hst1_arr addr ha),
            by rw [hst2_eq']; exact hrm, by rw [hst2_eq']; rfl, ?_⟩
          · rw [hst2_eq']; simp only [execList, execInstr]
            rw [State.writeI_imem_of_ne _ (by decide), State.writeI_imem_self, hst1_20, hst1_10,
              htake, List.countP_append, List.countP_cons, List.countP_nil]
            simp [hle]
          · intro _; refine ⟨l, by simp [htake], hle, ?_⟩
            rw [hst2_eq']; simp only [execList, execInstr]
            rw [State.writeI_imem_self, State.writeI_imem_of_ne _ (by decide), hst1_22]
          · rw [hst2_eq']; intro x hx
            simp only [execList, execInstr, State.writeI, Finset.mem_insert] at hx
            rcases hx with rfl | rfl | hx <;>
              try exact Finset.mem_union_right _ (Finset.mem_range.mpr (by decide))
            exact hst1_wI hx
        · obtain ⟨_, hst2_eq'⟩ := hB_else hz
          rw [hst2_eq']
          have hne : ¬ (l.eval σ = true) := fun h ↦ hz (hst1_26_zero.mpr h)
          have hdec : decide (l.eval σ = true) = false := decide_eq_false hne
          simp only [execList]
          refine ⟨hst1_0, hst1_1, hst1_2, hst1_4, hst1_5, hst1_10, hst1_11, hst1_12,
            hst1_13, hst1_14, hst1_15, hst1_16, hst1_17, ?_, ?_, ?_, hst1_arr, hrm, rfl, hst1_wI⟩
          · rw [hst1_19]; push_cast; ring
          · rw [htake, List.countP_append, List.countP_cons, List.countP_nil, hdec]
            simpa using hst1_20
          · intro h20'
            obtain ⟨l', hl', hle', hvar'⟩ := hlast (hi20.trans (hst1_20.symm.trans h20'))
            exact ⟨l', by simp [htake, hl'], hle', by rwa [hst1_21]⟩
      obtain ⟨s2_0, s2_1, s2_2, s2_4, s2_5, s2_10, s2_11, s2_12, s2_13, s2_14, s2_15,
        s2_16, s2_17, s2_19, s2_20, s2_21, s2_arr, s2_rm, s2_wR, s2_wI⟩ := hst2_eq
      have h3_fix : ∀ a, a ≠ 18 → a ≠ 17 → st3.imem a = st2.imem a := fun a h18 h17 ↦ by
        simp only [st3, preInnerStep, execList, execInstr]
        rw [State.writeI_imem_of_ne _ h18, State.writeI_imem_of_ne _ h17]
      have g {a} (ha : a ≠ 18 ∧ a ≠ 17) {z} (e : st2.imem a = z) : st3.imem a = z :=
        (h3_fix a ha.1 ha.2).trans e
      have hi17' : st3.imem 17 = (r + 1 : ℤ) := by
        simp only [st3, preInnerStep, execList, execInstr]
        rw [State.writeI_imem_of_ne _ (by decide), State.writeI_imem_self, s2_17, s2_10]
      have hi18' : st3.imem 18 = if r + 1 < k then 1 else 0 := by
        have hcmp : (({ st2 with pc := 0 }.writeI 17 (st2.imem 17 + st2.imem 10)).imem 17 <
            ({ st2 with pc := 0 }.writeI 17 (st2.imem 17 + st2.imem 10)).imem 2) ↔ r + 1 < k := by
          rw [State.writeI_imem_self, State.writeI_imem_of_ne _ (by decide), s2_17, s2_10, s2_2]
          omega
        dsimp only [st3, preInnerStep, execList, execInstr]
        rw [State.writeI_imem_self]
        by_cases h : r + 1 < k
        · simp only [h, hcmp.mpr h, ite_true]
        · simp only [h, mt hcmp.mp h, ite_false]
      refine ⟨7 + (tB + 2), { st3 with pc := preInnerBody.length }, hEx123, by omega,
        ⟨s2_rm, g (by decide) s2_0, g (by decide) s2_1, g (by decide) s2_2,
          g (by decide) s2_4, g (by decide) s2_5, g (by decide) s2_10, g (by decide) s2_11,
          g (by decide) s2_12, g (by decide) s2_13, g (by decide) s2_14, g (by decide) s2_15,
          g (by decide) s2_16, fun addr ha ↦ g (by omega) (s2_arr addr ha),
          r + 1, hr_lt, hi17', hi18', g (by decide) s2_19, g (by decide) s2_20, fun h20' ↦ by
            dsimp only at h20' ⊢
            rw [h3_fix 20 (by decide) (by decide)] at h20'
            rw [h3_fix 21 (by decide) (by decide)]
            exact s2_21 h20'⟩,
        ?_, by dsimp [st3, preInnerStep, execList, execInstr, State.writeI]
               rw [s2_wR]; exact Finset.subset_union_left, ?_⟩
      · simp only [variant]
        rw [hi17', show (st.imem 17).natAbs = r by rw [hi17]; simp,
          show ((r + 1 : ℤ)).natAbs = r + 1 by omega]
        omega
      · intro x hx
        simp only [st3, preInnerStep, execList, execInstr, State.writeI, Finset.mem_insert] at hx
        rcases hx with rfl | rfl | hx <;>
          try exact Finset.mem_union_right _ (Finset.mem_range.mpr (by decide))
        exact s2_wI hx)
    (s := { s₁ with pc := 0 }) rfl hs₁.2.2.2 hInv1
  rcases hloop with ⟨tL, s₂, hExL, htL, hInv2, hcond2, hwR2, hwI2⟩
  rcases hInv2 with ⟨hrm, hi0, hi1, hi2, hi4, hi5, hi10, hi11, hi12, hi13, hi14, hi15,
    hi16, him_eq, r, hrk, hi17, hi18, hi19, hi20, hlast⟩
  have hr_eq : r = k := by
    by_contra hne
    have hlt : r < k := Nat.lt_of_le_of_ne hrk hne
    simp [hlt] at hi18
    omega
  rw [hr_eq] at hi19 hi20 hlast
  have htakek : cl.take k = cl := by rw [← hcl_len, List.take_length]
  rw [htakek] at hi20 hlast
  refine ⟨4 + tL, { s₂ with pc := (seq preInnerInit (whileNZ 18 preInnerBody)).length },
    seq_exitsAt hs hs₁ hExL, ?_, hi0, hi1, hi2, hi4, hi5, hi10, hi11, hi12, hi13, hi14,
    hi15, hi16, ?_, hi20, hlast, him_eq, hrm, ?_, ?_⟩
  · have hv0 : variant s₁.rmem s₁.imem = k := by
      have : s₁.imem 17 = 0 := by simp [s₁, preInnerInit, execList, execInstr, State.writeI]
      simp [variant, this]
    rw [hv0] at htL
    omega
  · rw [hi19]; push_cast; ring
  · exact hwR2.trans (by simp [s₁, preInnerInit, execList, execInstr, State.writeI])
  · refine hwI2.trans (Finset.union_subset ?_ Finset.subset_union_right)
    intro x hx
    simp only [s₁, preInnerInit, execList, execInstr, State.writeI, Finset.mem_insert] at hx
    rcases hx with rfl | rfl | rfl | rfl | hx <;>
      first | exact Finset.mem_union_left _ hx | simp

private def preLoop2Inv {n k : ℕ} (Φ : KSATFormula n k)
    (CList : List (List (Literal n))) (σ : Fin n → Bool)
    (rm₀ : ℕ → ℝ) (rm : ℕ → ℝ) (im : ℕ → ℤ) : Prop :=
  rm = rm₀ ∧ im 0 = n ∧ im 1 = CList.length ∧ im 2 = k ∧
  im 4 = 0 ∧ im 5 = 0 ∧ im 10 = 1 ∧ im 11 = 2 ∧
  im 12 = 100 ∧ im 13 = 100 + (n : ℤ) ∧ im 14 = 100 + 2 * (n : ℤ) ∧
  (∀ addr ≥ 100, addr < 100 + n ∨ 100 + 2 * n ≤ addr →
    im addr = encodeKSATMem Φ CList σ addr) ∧
  (∃ j : ℕ, j ≤ CList.length ∧ im 15 = j ∧
    im 16 = (if j < CList.length then 1 else 0) ∧
    im 19 = 100 + 2 * (n : ℤ) + 2 * ((j * k : ℕ) : ℤ) ∧
    ∀ v : Fin n, im (100 + n + v.val) = if isCritPrefix CList σ j v = true then 0 else 1)

private lemma preLoop2Body_step {n k : ℕ} (Φ : KSATFormula n k)
    (CList : List (List (Literal n))) (σ : Fin n → Bool)
    (hC : Φ.HasClauseList CList) (rm₀ : ℕ → ℝ) {st : State}
    (hst_pc : st.pc = 0) (hhal : st.halted = false)
    (hI : preLoop2Inv Φ CList σ rm₀ st.rmem st.imem) (hnz : st.imem 16 ≠ 0) :
    ∃ t' st', ExitsAt preLoop2Body st t' st' ∧ t' ≤ 15 * k + 11 ∧
      preLoop2Inv Φ CList σ rm₀ st'.rmem st'.imem ∧
      CList.length - (st'.imem 15).natAbs < CList.length - (st.imem 15).natAbs ∧
      st'.writtenR ⊆ st.writtenR ∪ ∅ ∧
      st'.writtenI ⊆ st.writtenI ∪ Finset.range (100 + 2 * n) := by
      rcases hI with ⟨hrm, hi0, hi1, hi2, hi4, hi5, hi10, hi11, hi12, hi13, hi14,
        harr, j, hjm, hi15, hi16, hi19, hcrit⟩
      have hj : j < CList.length := by
        by_contra hge; simp only [hge, ite_false] at hi16; exact hnz hi16
      have hcl : CList[j]? = some (CList[j]'hj) := List.getElem?_eq_getElem hj
      set cl := CList[j]'hj
      obtain ⟨t1, st1, hEx1, ht1, s1i0, s1i1, s1i2, s1i4, s1i5, s1i10, s1i11, s1i12,
          s1i13, s1i14, s1i15, s1i16, s1i19, s1i20, s1i21, s1_arr, s1_rm, s1_wR, s1_wI⟩ :=
        preInnerLoop_exitsAt Φ CList σ hj hcl hC hst_pc hhal hi0 hi1 hi2 hi4 hi5
          hi10 hi11 hi12 hi13 hi14 hi15 (by simp [hi16, hj]) hi19 harr
      let st2 := execList [.iSub 27 20 10] { st1 with pc := 0 }
      have hs2 : ExitsAt [.iSub 27 20 10] { st1 with pc := 0 } 1 st2 :=
        exitsAt_of_isStraightLine (by simp [IsStraightLine]) rfl hEx1.2.2.2
      have hst2_27 : st2.imem 27 =
          (cl.countP (fun l ↦ decide (l.eval σ = true)) : ℤ) - 1 := by
        simp [st2, execList, execInstr, State.writeI, s1i20, s1i10]
      have hbranch := ifZero_exitsAt (s := { st2 with pc := 0 }) (cond := 27)
        (pThen := [.iAdd 24 13 21, .iStore 24 27]) (pElse := []) rfl hs2.2.2.2
        (fun _ ↦ exitsAt_of_isStraightLine (by simp [IsStraightLine]) rfl hs2.2.2.2)
        (fun _ ↦ exitsAt_of_isStraightLine (by simp [IsStraightLine]) rfl hs2.2.2.2)
      rcases hbranch with ⟨tB, st3, hExB, hB_then, hB_else⟩
      have htB_le : tB ≤ 3 := by
        by_cases hz : st2.imem 27 = 0 <;> [rw [(hB_then hz).1]; rw [(hB_else hz).1]] <;> simp
      let st4 := execList preOuterStep { st3 with pc := 0 }
      have hs4 : ExitsAt preOuterStep { st3 with pc := 0 } 2 st4 :=
        exitsAt_of_isStraightLine (by simp [preOuterStep, IsStraightLine]) rfl hExB.2.2.2
      have hcrit_step : ∀ v : Fin n,
          isCritPrefix CList σ (j + 1) v = true ↔
            isCritPrefix CList σ j v = true ∨
              (cl.countP (fun l ↦ decide (l.eval σ = true)) = 1 ∧
                ∃ l ∈ cl, l.eval σ = true ∧ l.var = v) := by
        intro v
        simp only [isCritPrefix, isCritClause, List.take_add_one, hcl, Option.toList_some,
          List.any_append, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
          Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq]
      have hst3_eq : st3.imem 0 = n ∧ st3.imem 1 = CList.length ∧ st3.imem 2 = k ∧
          st3.imem 4 = 0 ∧ st3.imem 5 = 0 ∧ st3.imem 10 = 1 ∧
          st3.imem 11 = 2 ∧ st3.imem 12 = 100 ∧ st3.imem 13 = 100 + (n : ℤ) ∧
          st3.imem 14 = 100 + 2 * (n : ℤ) ∧ st3.imem 15 = j ∧
          st3.imem 19 = 100 + 2 * (n : ℤ) + 2 * (((j + 1) * k : ℕ) : ℤ) ∧
          (∀ addr ≥ 100, addr < 100 + n ∨ 100 + 2 * n ≤ addr →
            st3.imem addr = encodeKSATMem Φ CList σ addr) ∧
          (∀ v : Fin n, st3.imem (100 + n + v.val) =
            if isCritPrefix CList σ (j + 1) v = true then 0 else 1) ∧
          st3.rmem = rm₀ ∧ st3.writtenR ⊆ st.writtenR ∧
          st3.writtenI ⊆ st.writtenI ∪ Finset.range (100 + 2 * n) := by
        have hs2_wI : st2.writtenI ⊆ st.writtenI ∪ Finset.range (100 + 2 * n) := by
          intro x hx
          simp only [st2, execList, execInstr, State.writeI, Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · exact Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))
          · rcases Finset.mem_union.mp (s1_wI hx) with h | h
            · exact Finset.mem_union_left _ h
            · have := Finset.mem_range.mp h
              exact Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))
        have hst2_fix : ∀ a, a ≠ 27 → st2.imem a = st1.imem a := fun a ha ↦
          State.writeI_imem_of_ne _ ha _
        by_cases hz : st2.imem 27 = 0
        · obtain ⟨_, hst3_eq'⟩ := hB_then hz
          clear hB_then hB_else hExB hs4 hs2 hEx1
          rw [hst3_eq']
          have hcnt1 : cl.countP (fun l ↦ decide (l.eval σ = true)) = 1 := by omega
          obtain ⟨l, hl, hle, hvar⟩ := s1i21 (by omega)
          have hst2_21 : st2.imem 21 = (l.var : ℤ) := by
            simp [st2, execList, execInstr, State.writeI, hvar]
          have hst2_13 : st2.imem 13 = 100 + (n : ℤ) := by
            simp [st2, execList, execInstr, State.writeI, s1i13]
          have hadr : (st2.imem 13 + st2.imem 21).natAbs = 100 + n + l.var.val := by
            rw [hst2_13, hst2_21]; omega
          let s2a := { st2 with pc := 0, steps := st2.steps + 1 }.writeI 24
            (st2.imem 13 + st2.imem 21)
          have hadr_s2a : (s2a.imem 24).natAbs = 100 + n + l.var.val := by
            rw [State.writeI_imem_self]; exact hadr
          have hsa_eq : (execList [.iAdd 24 13 21, .iStore 24 27]
              { st2 with pc := 0, steps := st2.steps + 1 }) =
              s2a.writeI (s2a.imem 24).natAbs (s2a.imem 27) := rfl
          have hfix : ∀ a, a ≠ 100 + n + l.var.val → a ≠ 24 → a ≠ 27 →
              (execList [.iAdd 24 13 21, .iStore 24 27]
                { st2 with pc := 0, steps := st2.steps + 1 }).imem a = st1.imem a :=
              fun a ha1 ha2 ha3 ↦ by
            rw [hsa_eq, State.writeI_imem_of_ne _ (by rw [hadr_s2a]; exact ha1),
              State.writeI_imem_of_ne _ ha2, hst2_fix a ha3]
          have g {a} (ha : a ≤ 19) {z} (e : st1.imem a = z) :
              (execList [.iAdd 24 13 21, .iStore 24 27]
                { st2 with pc := 0, steps := st2.steps + 1 }).imem a = z :=
            (hfix a (by omega) (by omega) (by omega)).trans e
          refine ⟨g (by decide) s1i0, g (by decide) s1i1, g (by decide) s1i2,
            g (by decide) s1i4, g (by decide) s1i5, g (by decide) s1i10, g (by decide) s1i11,
            g (by decide) s1i12, g (by decide) s1i13, g (by decide) s1i14, g (by decide) s1i15,
            g (by decide) s1i19, ?_, ?_, s1_rm.trans hrm, s1_wR, ?_⟩
          · intro addr ha1 ha2
            rw [hfix addr (by rcases ha2 with h | h <;> omega) (by omega) (by omega),
              s1_arr addr ha1, harr addr ha1 ha2]
          · intro v
            by_cases hvl : v = l.var
            · subst hvl
              have hlcrit : cl.countP (fun l ↦ decide (l.eval σ = true)) = 1 ∧
                  ∃ l' ∈ cl, l'.eval σ = true ∧ l'.var = l.var :=
                ⟨hcnt1, l, hl, hle, rfl⟩
              have hc : isCritPrefix CList σ (j + 1) l.var = true :=
                (hcrit_step l.var).mpr (.inr hlcrit)
              have hsa_v : (execList [.iAdd 24 13 21, .iStore 24 27]
                  { st2 with pc := 0, steps := st2.steps + 1 }).imem
                    (100 + n + l.var.val) = 0 := by
                rw [hsa_eq, ← hadr_s2a, State.writeI_imem_self,
                  State.writeI_imem_of_ne _ (by decide)]
                exact hz
              change (execList [.iAdd 24 13 21, .iStore 24 27]
                { st2 with pc := 0, steps := st2.steps + 1 }).imem (100 + n + l.var.val) = _
              rw [hsa_v, hc]; rfl
            · have hno : ¬ ∃ l' ∈ cl, l'.eval σ = true ∧ l'.var = v := by
                rintro ⟨l', hl', hle', rfl⟩
                have hne : l' ≠ l := fun heq ↦ hvl (by rw [heq])
                have h2 : 2 ≤ (cl.filter (fun x ↦ decide (x.eval σ = true))).length := by
                  have hsub : ({l, l'} : Finset (Literal n)) ⊆
                      (cl.filter (fun x ↦ decide (x.eval σ = true))).toFinset := by
                    intro x hx
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                    rcases hx with rfl | rfl
                    · rw [List.mem_toFinset, List.mem_filter]; exact ⟨hl, decide_eq_true hle⟩
                    · rw [List.mem_toFinset, List.mem_filter]; exact ⟨hl', decide_eq_true hle'⟩
                  exact ((Finset.card_pair hne.symm).symm.le.trans
                    (Finset.card_le_card hsub)).trans (List.toFinset_card_le _)
                rw [← List.countP_eq_length_filter] at h2
                omega
              change (execList [.iAdd 24 13 21, .iStore 24 27]
                { st2 with pc := 0, steps := st2.steps + 1 }).imem (100 + n + v.val) = _
              rw [hfix (100 + n + v.val) (fun h ↦ hvl (Fin.ext (Nat.add_left_cancel h)))
                (by omega) (by omega), s1_arr _ (by omega), hcrit v]
              by_cases hc1 : isCritPrefix CList σ (j + 1) v = true
              · by_cases hc2 : isCritPrefix CList σ j v = true
                · simp only [hc1, hc2]
                · exact absurd ((hcrit_step v).mp hc1 |>.resolve_right (fun h ↦ hno h.2)) hc2
              · by_cases hc2 : isCritPrefix CList σ j v = true
                · exact absurd ((hcrit_step v).mpr (.inl hc2)) hc1
                · simp only [hc1, hc2]
          · intro x hx
            change x ∈ insert (s2a.imem 24).natAbs (insert 24 st2.writtenI) at hx
            rw [hadr_s2a] at hx
            simp only [Finset.mem_insert] at hx
            rcases hx with rfl | rfl | hx
            · exact Finset.mem_union_right _ (Finset.mem_range.mpr (by
                simpa only [two_mul, ← add_assoc] using Nat.add_lt_add_left l.var.isLt (100 + n)))
            · exact Finset.mem_union_right _ (Finset.mem_range.mpr
                (lt_of_lt_of_le (by decide) (Nat.le_add_right 100 _)))
            · exact hs2_wI hx
        · obtain ⟨_, hst3_eq'⟩ := hB_else hz
          clear hB_then hB_else hExB hs4 hs2 hEx1
          rw [hst3_eq']
          have hcnt_ne1 : cl.countP (fun l ↦ decide (l.eval σ = true)) ≠ 1 := by
            intro h1; exact hz (by rw [hst2_27, h1]; norm_num)
          have hfix2 : ∀ a, a ≠ 27 →
              (execList [] { st2 with pc := 0, steps := st2.steps + 1 }).imem a = st1.imem a :=
            fun a ha ↦ hst2_fix a ha
          have g {a} (ha : a ≤ 19) {z} (e : st1.imem a = z) :
              (execList [] { st2 with pc := 0, steps := st2.steps + 1 }).imem a = z :=
            (hfix2 a (by omega)).trans e
          refine ⟨g (by decide) s1i0, g (by decide) s1i1, g (by decide) s1i2,
            g (by decide) s1i4, g (by decide) s1i5, g (by decide) s1i10, g (by decide) s1i11,
            g (by decide) s1i12, g (by decide) s1i13, g (by decide) s1i14, g (by decide) s1i15,
            g (by decide) s1i19, ?_, ?_, s1_rm.trans hrm, s1_wR, hs2_wI⟩
          · intro addr ha1 ha2
            rw [hfix2 addr (by omega), s1_arr addr ha1, harr addr ha1 ha2]
          · intro v
            change (execList [] { st2 with pc := 0, steps := st2.steps + 1 }).imem
              (100 + n + v.val) = _
            rw [hfix2 (100 + n + v.val) (by omega), s1_arr _ (by omega), hcrit v]
            by_cases hc1 : isCritPrefix CList σ (j + 1) v = true
            · by_cases hc2 : isCritPrefix CList σ j v = true
              · simp only [hc1, hc2]
              · exact absurd ((hcrit_step v).mp hc1 |>.resolve_right (fun h ↦ hcnt_ne1 h.1)) hc2
            · by_cases hc2 : isCritPrefix CList σ j v = true
              · exact absurd ((hcrit_step v).mpr (.inl hc2)) hc1
              · simp only [hc1, hc2]
      obtain ⟨s3_0, s3_1, s3_2, s3_4, s3_5, s3_10, s3_11, s3_12, s3_13, s3_14, s3_15,
        s3_19, s3_arr, s3_crit, s3_rm, s3_wR, s3_wI⟩ := hst3_eq
      have h4_fix : ∀ a, a ≠ 16 → a ≠ 15 → st4.imem a = st3.imem a := fun a h16 h15 ↦ by
        simp only [st4, preOuterStep, execList, execInstr]
        rw [State.writeI_imem_of_ne _ h16, State.writeI_imem_of_ne _ h15]
      have g {a} (ha : a ≤ 14) {z} (e : st3.imem a = z) : st4.imem a = z :=
        (h4_fix a (by omega) (by omega)).trans e
      have hi15' : st4.imem 15 = (j + 1 : ℤ) := by
        simp only [st4, preOuterStep, execList, execInstr]
        rw [State.writeI_imem_of_ne _ (by decide), State.writeI_imem_self, s3_15, s3_10]
      have hi16' : st4.imem 16 = if j + 1 < CList.length then 1 else 0 := by
        have hcmp : (({ st3 with pc := 0 }.writeI 15 (st3.imem 15 + st3.imem 10)).imem 15 <
            ({ st3 with pc := 0 }.writeI 15 (st3.imem 15 + st3.imem 10)).imem 1) ↔
            j + 1 < CList.length := by
          rw [State.writeI_imem_self, State.writeI_imem_of_ne _ (by decide), s3_15, s3_10, s3_1]
          omega
        dsimp only [st4, preOuterStep, execList, execInstr]
        rw [State.writeI_imem_self]
        by_cases h : j + 1 < CList.length
        · simp only [h, hcmp.mpr h, ite_true]
        · simp only [h, mt hcmp.mp h, ite_false]
      have ht_le : t1 + (1 + (tB + 2)) ≤ 15 * k + 11 := by
        clear hB_then hB_else hExB hs4 hs2 hEx1; omega
      have hEx_all := seq_exitsAt hst_pc hEx1 (seq_exitsAt (s := { st1 with pc := 0 }) rfl hs2
        (seq_exitsAt (s := { st2 with pc := 0 }) rfl hExB hs4))
      refine ⟨t1 + (1 + (tB + 2)), { st4 with pc := preLoop2Body.length }, hEx_all, ht_le,
        ⟨s3_rm, g (by decide) s3_0, g (by decide) s3_1, g (by decide) s3_2,
          g (by decide) s3_4, g (by decide) s3_5, g (by decide) s3_10, g (by decide) s3_11,
          g (by decide) s3_12, g (by decide) s3_13, g (by decide) s3_14,
          fun addr ha1 ha2 ↦ (h4_fix addr (Nat.ne_of_gt (lt_of_lt_of_le (by decide) ha1))
            (Nat.ne_of_gt (lt_of_lt_of_le (by decide) ha1))).trans (s3_arr addr ha1 ha2),
          j + 1, hj, hi15', hi16',
          by rw [h4_fix 19 (by decide) (by decide), s3_19],
          fun v ↦ by
            have h100 : 100 ≤ 100 + n + v.val :=
              Nat.le_trans (Nat.le_add_right 100 n) (Nat.le_add_right _ _)
            rw [h4_fix _ (Nat.ne_of_gt (lt_of_lt_of_le (by decide) h100))
              (Nat.ne_of_gt (lt_of_lt_of_le (by decide) h100)), s3_crit v]⟩, ?_, ?_, ?_⟩
      · rw [hi15', show (st.imem 15).natAbs = j by rw [hi15]; exact Int.natAbs_natCast j,
          ← Nat.cast_succ, Int.natAbs_natCast]
        exact Nat.sub_lt_sub_left hj (Nat.lt_succ_self j)
      · dsimp [st4, preOuterStep, execList, execInstr, State.writeI]
        exact s3_wR.trans Finset.subset_union_left
      · intro x hx
        simp only [st4, preOuterStep, execList, execInstr, State.writeI, Finset.mem_insert] at hx
        rcases hx with rfl | rfl | hx <;> first
          | exact s3_wI hx
          | exact Finset.mem_union_right _
              (Finset.mem_range.mpr (lt_of_lt_of_le (by decide) (Nat.le_add_right 100 _)))

private lemma preLoop2_exitsAt {n k : ℕ} (Φ : KSATFormula n k)
    (CList : List (List (Literal n))) (σ : Fin n → Bool) (hC : Φ.HasClauseList CList)
    {s : State} (hs : s.pc = 0) (hh : s.halted = false)
    (h0 : s.imem 0 = n) (h1 : s.imem 1 = CList.length) (h2 : s.imem 2 = k)
    (h4 : s.imem 4 = 0) (h5 : s.imem 5 = 0) (h10 : s.imem 10 = 1) (h11 : s.imem 11 = 2)
    (h12 : s.imem 12 = 100) (h13 : s.imem 13 = 100 + (n : ℤ))
    (h14 : s.imem 14 = 100 + 2 * (n : ℤ))
    (hσarr : ∀ v : Fin n, s.imem (100 + v.val) = if σ v = true then 1 else 0)
    (hones : ∀ v : Fin n, s.imem (100 + n + v.val) = 1)
    (hcarr : ∀ addr ≥ 100 + 2 * n, s.imem addr = encodeKSATMem Φ CList σ addr) :
    ∃ t s', ExitsAt (seq preLoop2Init (whileNZ 16 preLoop2Body)) s t s' ∧
      t ≤ CList.length * (15 * k + 13) + 4 ∧
      s'.imem 0 = n ∧ s'.imem 1 = CList.length ∧ s'.imem 2 = k ∧
      s'.imem 4 = 0 ∧ s'.imem 5 = 0 ∧ s'.imem 10 = 1 ∧ s'.imem 11 = 2 ∧
      s'.imem 12 = 100 ∧ s'.imem 13 = 100 + (n : ℤ) ∧ s'.imem 14 = 100 + 2 * (n : ℤ) ∧
      (∀ v : Fin n, s'.imem (100 + v.val) = if σ v = true then 1 else 0) ∧
      (∀ v : Fin n, s'.imem (100 + n + v.val) =
        if isCritPrefix CList σ CList.length v = true then 0 else 1) ∧
      s'.rmem = s.rmem := by
  let s₁ := execList preLoop2Init s
  have hs₁ : ExitsAt preLoop2Init s 3 s₁ :=
    exitsAt_of_isStraightLine (by simp [preLoop2Init, IsStraightLine]) hs hh
  let variant : (ℕ → ℝ) → (ℕ → ℤ) → ℕ :=
    fun _ im ↦ CList.length - (im 15).natAbs
  have hInv1 : preLoop2Inv Φ CList σ s.rmem s₁.rmem s₁.imem := by
    simp only [s₁, preLoop2Init, execList, execInstr, State.writeI, preLoop2Inv]
    refine ⟨trivial, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      0, Nat.zero_le _, rfl, ?_, ?_, ?_⟩
    all_goals try (solve | simp [h0, h1, h2, h4, h5, h10, h11, h12, h13, h14])
    · intro addr ha1 ha2
      simp only [Function.update_apply, show addr ≠ 16 by omega,
        show addr ≠ 19 by omega, show addr ≠ 15 by omega, ite_false]
      rcases ha2 with hlt | hge
      · have hv : 100 + (⟨addr - 100, by omega⟩ : Fin n).val = addr := by dsimp; omega
        have := hσarr ⟨addr - 100, by omega⟩
        rw [hv] at this
        rw [this, ← encodeKSATMem_sigma Φ CList σ ⟨addr - 100, by omega⟩, hv]
      · exact hcarr addr hge
    · intro v; have hne : isCritPrefix CList σ 0 v = false := rfl
      simp [hne, show 100 + n + v.val ≠ 16 by omega, show 100 + n + v.val ≠ 19 by omega,
        show 100 + n + v.val ≠ 15 by omega, hones v]
  have hloop := whileNZ_exitsAt_of_variant 16 preLoop2Body (preLoop2Inv Φ CList σ s.rmem)
    variant (15 * k + 11) ∅ (Finset.range (100 + 2 * n))
    (fun st _ hh hI hnz ↦ preLoop2Body_step Φ CList σ hC s.rmem rfl hh hI hnz)
    (s := { s₁ with pc := 0 }) rfl hs₁.2.2.2 hInv1
  rcases hloop with ⟨tL, s₂, hExL, htL, hInv2, _, _, _⟩
  rcases hInv2 with ⟨hrm, hi0, hi1, hi2, hi4, hi5, hi10, hi11, hi12, hi13, hi14, harr,
    j, hjm, hi15, hi16, _, hcrit⟩
  have hj_eq : j = CList.length := by
    by_contra hne; have hlt : j < CList.length := Nat.lt_of_le_of_ne hjm hne
    simp [hlt] at hi16; omega
  rw [hj_eq] at hcrit
  refine ⟨3 + tL, { s₂ with pc := (seq preLoop2Init (whileNZ 16 preLoop2Body)).length },
    seq_exitsAt hs hs₁ hExL, ?_, hi0, hi1, hi2, hi4, hi5, hi10, hi11, hi12, hi13, hi14,
    fun v ↦ ?_, hcrit, hrm⟩
  · have hv0 : variant s₁.rmem s₁.imem = CList.length := by
      have : s₁.imem 15 = 0 := by simp [s₁, preLoop2Init, execList, execInstr, State.writeI]
      simp [variant, this]
    rw [hv0] at htL; nlinarith
  · rw [harr (100 + v.val) (by omega) (Or.inl (by omega)), encodeKSATMem_sigma]

private lemma preLoop3_exitsAt {n k : ℕ} (Φ : KSATFormula n k)
    (CList : List (List (Literal n))) (σ : Fin n → Bool)
    (hC : Φ.HasClauseList CList) (hσ : Φ.Satisfies σ)
    {s : State} (hs : s.pc = 0) (hh : s.halted = false)
    (h0 : s.imem 0 = n) (_h1 : s.imem 1 = CList.length) (_h2 : s.imem 2 = k)
    (h4 : s.imem 4 = 0) (h5 : s.imem 5 = 0)
    (h10 : s.imem 10 = 1) (_h11 : s.imem 11 = 2)
    (h12 : s.imem 12 = 100) (h13 : s.imem 13 = 100 + (n : ℤ))
    (_h14 : s.imem 14 = 100 + 2 * (n : ℤ))
    (hσarr : ∀ v : Fin n, s.imem (100 + v.val) = if σ v = true then 1 else 0)
    (hcrit : ∀ v : Fin n, s.imem (100 + n + v.val) =
      if isCritPrefix CList σ CList.length v = true then 0 else 1) :
    ∃ t s',
      ExitsAt (seq preLoop3Init (whileNZ 16 preLoop3Body)) s t s' ∧
      t ≤ 13 * n + 3 ∧
      s'.imem 0 = n ∧
      s'.imem 4 = (flippableTrueCount Φ σ : ℤ) ∧
      s'.imem 5 = (flippableFalseCount Φ σ : ℤ) ∧
      s'.imem 10 = 1 ∧
      s'.rmem = s.rmem := by
  let s₁ := execList preLoop3Init s
  have hs₁ : ExitsAt preLoop3Init s 2 s₁ :=
    exitsAt_of_isStraightLine (by simp [preLoop3Init, IsStraightLine]) hs hh
  let Inv : (ℕ → ℝ) → (ℕ → ℤ) → Prop := fun rm im ↦
    rm = s.rmem ∧ im 0 = n ∧ im 10 = 1 ∧
    im 12 = 100 ∧ im 13 = 100 + (n : ℤ) ∧
    (∀ addr ≥ 100, im addr = s.imem addr) ∧
    (∃ v : ℕ, v ≤ n ∧ im 15 = v ∧ im 16 = (if v < n then 1 else 0) ∧
      im 4 = ((Finset.univ.filter fun u : Fin n ↦
        u.val < v ∧ Φ.IsFlippable σ u ∧ σ u = true).card : ℤ) ∧
      im 5 = ((Finset.univ.filter fun u : Fin n ↦
        u.val < v ∧ Φ.IsFlippable σ u ∧ σ u = false).card : ℤ))
  let variant : (ℕ → ℝ) → (ℕ → ℤ) → ℕ := fun _ im ↦ n - (im 15).natAbs
  have hInv1 : Inv s₁.rmem s₁.imem := by
    simp only [s₁, preLoop3Init, execList, execInstr, State.writeI]
    dsimp only [Inv]
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, 0, Nat.zero_le n, rfl, ?_, ?_, ?_⟩
    all_goals try (solve
      | simp [h0, h4, h5, h10, h12, h13])
    · intro addr ha
      simp [show addr ≠ 16 by omega, show addr ≠ 15 by omega]
  have hloop := whileNZ_exitsAt_of_variant 16 preLoop3Body Inv variant 11 ∅ (Finset.range 30)
    (fun st _ hhal hI hnz ↦ by
      rcases hI with ⟨hrm, hi0, hi10, hi12, hi13, him_eq, v, hvn, hi15, hi16, hi4, hi5⟩
      have hv_lt : v < n := by
        by_contra hge
        simp only [hge, ite_false] at hi16; exact hnz hi16
      let u : Fin n := ⟨v, hv_lt⟩
      let st1 := execList preLoop3Load { st with pc := 0, steps := st.steps + 1 }
      have hs1 : ExitsAt preLoop3Load { st with pc := 0, steps := st.steps + 1 } 4 st1 :=
        exitsAt_of_isStraightLine (by simp [preLoop3Load, IsStraightLine]) rfl hhal
      have hadr1 : (st.imem 13 + st.imem 15).natAbs = 100 + n + v := by rw [hi13, hi15]; omega
      have hadr2 : (st.imem 12 + st.imem 15).natAbs = 100 + v := by rw [hi12, hi15]; omega
      have hne1 : 100 + n + v ≠ 24 := by omega
      have hne2 : 100 + v ≠ 28 := by omega
      have hne3 : 100 + v ≠ 24 := by omega
      have hst1_28 : st1.imem 28 = if Φ.IsFlippable σ u then 1 else 0 := by
        have hfl := not_isCritPrefix_iff_isFlippable hC hσ u
        let s_a := st.writeI 24 (st.imem 13 + st.imem 15)
        let s_b := s_a.writeI 28 (s_a.imem (s_a.imem 24).natAbs)
        let s_c := s_b.writeI 24 (s_b.imem 12 + s_b.imem 15)
        have h28_val : st1.imem 28 = st.imem (100 + n + v) := by
          have ha_24 : (s_a.imem 24).natAbs = 100 + n + v := by simp [s_a, hadr1]
          have hb_28 : s_b.imem 28 = st.imem (100 + n + v) := by
            rw [State.writeI_imem_self, ha_24, State.writeI_imem_of_ne _ hne1]
          change (s_c.writeI 29 (s_c.imem (s_c.imem 24).natAbs)).imem 28 = _
          rw [State.writeI_imem_of_ne _ (by decide), State.writeI_imem_of_ne _ (by decide), hb_28]
        rw [h28_val, him_eq _ (by omega), hcrit u]
        by_cases hc : isCritPrefix CList σ CList.length u = true
        · have hnf : ¬ Φ.IsFlippable σ u := fun hf ↦ absurd (hfl.mpr hf) (by simp [hc])
          simp only [hc, hnf, ite_true, ite_false]
        · have hfc : isCritPrefix CList σ CList.length u = false := Bool.eq_false_iff.mpr hc
          have hf : Φ.IsFlippable σ u := hfl.mp hfc
          simp only [hfc, hf, Bool.false_eq_true, ite_true, ite_false]
      have hst1_29 : st1.imem 29 = if σ u = true then 1 else 0 := by
        let s_a := st.writeI 24 (st.imem 13 + st.imem 15)
        let s_b := s_a.writeI 28 (s_a.imem (s_a.imem 24).natAbs)
        let s_c := s_b.writeI 24 (s_b.imem 12 + s_b.imem 15)
        have hb_12 : s_b.imem 12 = st.imem 12 := by
          rw [State.writeI_imem_of_ne _ (by decide), State.writeI_imem_of_ne _ (by decide)]
        have hb_15 : s_b.imem 15 = st.imem 15 := by
          rw [State.writeI_imem_of_ne _ (by decide), State.writeI_imem_of_ne _ (by decide)]
        have hc_24 : (s_c.imem 24).natAbs = 100 + v := by simp [s_c, hb_12, hb_15, hadr2]
        have hc_mem : s_c.imem (100 + v) = st.imem (100 + v) := by
          simp only [s_c, s_b, s_a]
          rw [State.writeI_imem_of_ne _ hne3, State.writeI_imem_of_ne _ hne2,
            State.writeI_imem_of_ne _ hne3]
        change (s_c.writeI 29 (s_c.imem (s_c.imem 24).natAbs)).imem 29 = _
        rw [State.writeI_imem_self, hc_24, hc_mem, him_eq _ (by omega), hσarr u]
      obtain ⟨hst1_0, hst1_4, hst1_5, hst1_10, hst1_12, hst1_13, hst1_15⟩ :
          st1.imem 0 = n ∧ st1.imem 4 = st.imem 4 ∧
          st1.imem 5 = st.imem 5 ∧ st1.imem 10 = 1 ∧ st1.imem 12 = 100 ∧
          st1.imem 13 = 100 + (n : ℤ) ∧ st1.imem 15 = v := by
        simp [st1, preLoop3Load, execList, execInstr, State.writeI, Function.update_of_ne,
          hi0, hi10, hi12, hi13, hi15]
      have hst1_arr : ∀ addr ≥ 100, st1.imem addr = s.imem addr := fun addr ha ↦ by
        simp [st1, preLoop3Load, execList, execInstr, State.writeI,
          Function.update_of_ne (by omega : addr ≠ 29),
          Function.update_of_ne (by omega : addr ≠ 24),
          Function.update_of_ne (by omega : addr ≠ 28), him_eq addr ha]
      let innerIf := ifZero 29 [.iAdd 5 5 10] [.iAdd 4 4 10]
      have hbranch_inner := ifZero_exitsAt (s := { st1 with pc := 0, steps := st1.steps + 1 })
        (cond := 29) (pThen := [.iAdd 5 5 10]) (pElse := [.iAdd 4 4 10]) rfl hs1.2.2.2
        (fun _ ↦ exitsAt_of_isStraightLine (by simp [IsStraightLine]) rfl hs1.2.2.2)
        (fun _ ↦ exitsAt_of_isStraightLine (by simp [IsStraightLine]) rfl hs1.2.2.2)
      rcases hbranch_inner with ⟨tI, stI, hExI, hI_then, hI_else⟩
      have htI_le : tI ≤ 3 := by
        by_cases h29 : st1.imem 29 = 0 <;>
          [rw [(hI_then h29).1]; rw [(hI_else h29).1]] <;> simp
      have hbranch := ifZero_exitsAt (s := { st1 with pc := 0 }) (cond := 28)
        (pThen := []) (pElse := innerIf) rfl hs1.2.2.2
        (fun _ ↦ exitsAt_of_isStraightLine (by simp [IsStraightLine]) rfl hs1.2.2.2)
        (fun _ ↦ hExI)
      rcases hbranch with ⟨tB, st2, hExB, hB_then, hB_else⟩
      have htB_le : tB ≤ 5 := by
        by_cases h28 : st1.imem 28 = 0 <;>
          [rw [(hB_then h28).1]; rw [(hB_else h28).1]] <;> [simp; omega]
      let st3 := execList preLoop3Step { st2 with pc := 0 }
      have hs3 : ExitsAt preLoop3Step { st2 with pc := 0 } 2 st3 :=
        exitsAt_of_isStraightLine (by simp [preLoop3Step, IsStraightLine]) rfl hExB.2.2.2
      have hfiltSplit : ∀ (b : Bool),
          (Finset.univ.filter fun w : Fin n ↦
            w.val < v + 1 ∧ Φ.IsFlippable σ w ∧ σ w = b) =
          (Finset.univ.filter fun w : Fin n ↦
            w.val < v ∧ Φ.IsFlippable σ w ∧ σ w = b) ∪
            if Φ.IsFlippable σ u ∧ σ u = b then {u} else ∅ := by
        intro b; ext w
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hwu : w = u
        · subst hwu; by_cases hfl : Φ.IsFlippable σ u ∧ σ u = b
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hfl)]
            simp only [u, hfl.1, hfl.2, Nat.lt_succ_self v, Finset.mem_singleton, or_true,
              and_self]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hfl)]
            simp only [u, Nat.lt_irrefl, false_and, Finset.notMem_empty, or_false, iff_false,
              not_and]
            exact fun _ h1 h2 ↦ hfl ⟨h1, h2⟩
        · have hne : w.val ≠ v := fun h ↦ hwu (Fin.ext h)
          have hlt : w.val < v + 1 ↔ w.val < v :=
            ⟨fun h ↦ lt_of_le_of_ne (Nat.lt_succ_iff.mp h) hne, Nat.lt_succ_of_lt⟩
          by_cases hfl : Φ.IsFlippable σ u ∧ σ u = b
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hfl)]
            simp only [Finset.mem_singleton, hwu, or_false, hlt]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hfl)]
            simp only [Finset.notMem_empty, or_false, hlt]
      have hfiltT := hfiltSplit true
      have hfiltF := hfiltSplit false
      have hst1_wI : st1.writtenI ⊆ st.writtenI ∪ Finset.range 30 := by
        intro x hx
        simp only [st1, preLoop3Load, execList, execInstr, State.writeI, Finset.mem_insert] at hx
        simp only [Finset.mem_union, Finset.mem_range]
        rcases hx with rfl | rfl | rfl | rfl | hx <;> try (right; omega)
        exact Or.inl hx
      have hst2_eq : st2.imem 0 = n ∧ st2.imem 10 = 1 ∧
          st2.imem 12 = 100 ∧ st2.imem 13 = 100 + (n : ℤ) ∧ st2.imem 15 = v ∧
          (∀ addr ≥ 100, st2.imem addr = s.imem addr) ∧
          st2.imem 4 = ((Finset.univ.filter fun w : Fin n ↦
            w.val < v + 1 ∧ Φ.IsFlippable σ w ∧ σ w = true).card : ℤ) ∧
          st2.imem 5 = ((Finset.univ.filter fun w : Fin n ↦
            w.val < v + 1 ∧ Φ.IsFlippable σ w ∧ σ w = false).card : ℤ) ∧
          st2.rmem = s.rmem ∧ st2.writtenR = st.writtenR ∧
          st2.writtenI ⊆ st.writtenI ∪ Finset.range 30 := by
        have hdisjT : Disjoint (Finset.univ.filter fun w : Fin n ↦
            w.val < v ∧ Φ.IsFlippable σ w ∧ σ w = true) {u} := by
          simp [Finset.disjoint_singleton_right, u]
        have hdisjF : Disjoint (Finset.univ.filter fun w : Fin n ↦
            w.val < v ∧ Φ.IsFlippable σ w ∧ σ w = false) {u} := by
          simp [Finset.disjoint_singleton_right, u]
        by_cases h28 : st1.imem 28 = 0
        · obtain ⟨_, hst2_eq'⟩ := hB_then h28
          clear hI_then hI_else hExI hB_then hB_else hExB hs3 hs1
          have hnfl : ¬ Φ.IsFlippable σ u := by
            intro hfl
            simp only [hfl, ite_true] at hst1_28
            rw [h28] at hst1_28; cases hst1_28
          rw [hst2_eq']
          simp only [execList]
          refine ⟨hst1_0, hst1_10, hst1_12, hst1_13, hst1_15, hst1_arr, ?_, ?_,
            hrm, rfl, hst1_wI⟩
          · rw [hfiltT]; simp only [hnfl, false_and, ite_false, Finset.union_empty, hst1_4, hi4]
          · rw [hfiltF]; simp only [hnfl, false_and, ite_false, Finset.union_empty, hst1_5, hi5]
        · obtain ⟨_, hst2_eq'⟩ := hB_else h28
          have hfl : Φ.IsFlippable σ u := by
            by_contra hnfl
            simp only [hnfl, ite_false] at hst1_28
            exact h28 hst1_28
          rw [hst2_eq']
          by_cases h29 : st1.imem 29 = 0
          · obtain ⟨_, hstI_eq'⟩ := hI_then h29
            clear hI_then hI_else hExI hB_then hB_else hExB hs3 hs1
            have hσu : σ u = false := by
              cases hc : σ u
              · rfl
              · have h1 : st1.imem 29 = 1 := by simp [hst1_29, hc]
                exact absurd (h1.symm.trans h29) (by decide)
            have hfix5 : ∀ a ≠ 5, stI.imem a = st1.imem a := fun a ha ↦ by
              rw [hstI_eq']; simp only [execList, execInstr]; exact State.writeI_imem_of_ne _ ha _
            have g {a} (ha : a ≠ 5) {z} (e : st1.imem a = z) : stI.imem a = z :=
              (hfix5 a ha).trans e
            refine ⟨g (by decide) hst1_0, g (by decide) hst1_10,
              g (by decide) hst1_12, g (by decide) hst1_13, g (by decide) hst1_15,
              fun addr ha ↦ g (by omega) (hst1_arr addr ha), ?_, ?_,
              by rw [hstI_eq']; exact hrm, by rw [hstI_eq']; rfl, ?_⟩
            · rw [hfix5 4 (by decide), hfiltT]; simp [hσu, hst1_4, hi4]
            · rw [hstI_eq', hfiltF]; simp only [execList, execInstr]
              rw [State.writeI_imem_self, hst1_5, hst1_10, hi5]
              simp only [hfl, hσu, and_self, ite_true, Finset.card_union_of_disjoint hdisjF,
                Finset.card_singleton, Nat.cast_add, Nat.cast_one]
            · rw [hstI_eq']; intro x hx
              simp only [execList, execInstr, State.writeI, Finset.mem_insert] at hx
              rcases hx with rfl | hx <;>
                try exact Finset.mem_union_right _ (Finset.mem_range.mpr (by decide))
              exact hst1_wI hx
          · obtain ⟨_, hstI_eq'⟩ := hI_else h29
            clear hI_then hI_else hExI hB_then hB_else hExB hs3 hs1
            have hσu : σ u = true := by
              cases hc : σ u
              · have h1 : st1.imem 29 = 0 := by simp [hst1_29, hc]
                exact absurd h1 h29
              · rfl
            have hfix4 : ∀ a ≠ 4, stI.imem a = st1.imem a := fun a ha ↦ by
              rw [hstI_eq']; simp only [execList, execInstr]; exact State.writeI_imem_of_ne _ ha _
            have g {a} (ha : a ≠ 4) {z} (e : st1.imem a = z) : stI.imem a = z :=
              (hfix4 a ha).trans e
            refine ⟨g (by decide) hst1_0, g (by decide) hst1_10,
              g (by decide) hst1_12, g (by decide) hst1_13, g (by decide) hst1_15,
              fun addr ha ↦ g (by omega) (hst1_arr addr ha), ?_, ?_,
              by rw [hstI_eq']; exact hrm, by rw [hstI_eq']; rfl, ?_⟩
            · rw [hstI_eq', hfiltT]; simp only [execList, execInstr]
              rw [State.writeI_imem_self, hst1_4, hst1_10, hi4]
              simp only [hfl, hσu, and_self, ite_true, Finset.card_union_of_disjoint hdisjT,
                Finset.card_singleton, Nat.cast_add, Nat.cast_one]
            · rw [hfix4 5 (by decide), hfiltF]; simp [hσu, hst1_5, hi5]
            · rw [hstI_eq']; intro x hx
              simp only [execList, execInstr, State.writeI, Finset.mem_insert] at hx
              rcases hx with rfl | hx <;>
                try exact Finset.mem_union_right _ (Finset.mem_range.mpr (by decide))
              exact hst1_wI hx
      obtain ⟨s2_0, s2_10, s2_12, s2_13, s2_15, s2_arr, s2_4, s2_5, s2_rm, s2_wR,
          s2_wI⟩ := hst2_eq
      have h3_fix : ∀ a, a ≠ 16 → a ≠ 15 → st3.imem a = st2.imem a := fun a h16 h15 ↦ by
        simp only [st3, preLoop3Step, execList, execInstr]
        rw [State.writeI_imem_of_ne _ h16, State.writeI_imem_of_ne _ h15]
      have h3_f : ∀ a ≤ 13, st3.imem a = st2.imem a := fun a _ ↦
        h3_fix a (by clear hI_then hI_else hExI hB_then hB_else hExB hs3 hs1; omega)
          (by clear hI_then hI_else hExI hB_then hB_else hExB hs3 hs1; omega)
      have hi15' : st3.imem 15 = (v + 1 : ℤ) := by
        simp only [st3, preLoop3Step, execList, execInstr]
        rw [State.writeI_imem_of_ne _ (by decide), State.writeI_imem_self, s2_15, s2_10]
      have hi16' : st3.imem 16 = if v + 1 < n then 1 else 0 := by
        have hcmp : (({ st2 with pc := 0 }.writeI 15 (st2.imem 15 + st2.imem 10)).imem 15 <
            ({ st2 with pc := 0 }.writeI 15 (st2.imem 15 + st2.imem 10)).imem 0) ↔ v + 1 < n := by
          rw [State.writeI_imem_self, State.writeI_imem_of_ne _ (by decide), s2_15, s2_10, s2_0]
          clear hI_then hI_else hExI hB_then hB_else hExB hs3 hs1; omega
        dsimp only [st3, preLoop3Step, execList, execInstr]
        rw [State.writeI_imem_self]
        by_cases h : v + 1 < n
        · simp only [h, hcmp.mpr h, ite_true]
        · simp only [h, mt hcmp.mp h, ite_false]
      have ht_le : 4 + (tB + 2) ≤ 11 := by
        clear hI_then hI_else hExI hB_then hB_else hExB hs3 hs1; omega
      have hEx23 := seq_exitsAt (s := { st1 with pc := 0 }) rfl hExB hs3
      have hEx123 := seq_exitsAt rfl hs1 hEx23
      refine ⟨4 + (tB + 2), { st3 with pc := preLoop3Body.length }, hEx123, ht_le,
        ⟨s2_rm, (h3_f 0 (by decide)).trans s2_0,
          (h3_f 10 (by decide)).trans s2_10, (h3_f 12 (by decide)).trans s2_12,
          (h3_f 13 (by decide)).trans s2_13,
          fun addr ha ↦ (h3_fix addr (Nat.ne_of_gt (lt_of_lt_of_le (by decide) ha))
            (Nat.ne_of_gt (lt_of_lt_of_le (by decide) ha))).trans (s2_arr addr ha),
          v + 1, hv_lt, hi15', hi16',
          (h3_f 4 (by decide)).trans s2_4, (h3_f 5 (by decide)).trans s2_5⟩, ?_, ?_, ?_⟩
      · simp only [variant]
        rw [hi15', show (st.imem 15).natAbs = v by rw [hi15]; exact Int.natAbs_natCast v,
          ← Nat.cast_succ, Int.natAbs_natCast]
        exact Nat.sub_lt_sub_left hv_lt (Nat.lt_succ_self v)
      · dsimp [st3, preLoop3Step, execList, execInstr, State.writeI]
        rw [s2_wR]; exact Finset.subset_union_left
      · intro x hx
        simp only [st3, preLoop3Step, execList, execInstr, State.writeI, Finset.mem_insert] at hx
        rcases hx with rfl | rfl | hx <;>
          try exact Finset.mem_union_right _ (Finset.mem_range.mpr (by decide))
        exact s2_wI hx)
    (s := { s₁ with pc := 0 }) rfl hs₁.2.2.2 hInv1
  rcases hloop with ⟨tL, s₂, hExL, htL, hInv2, hcond2, _, _⟩
  rcases hInv2 with ⟨hrm, hi0, hi10, _, _, _, v, hvn, hi15, hi16, hi4, hi5⟩
  have hv_eq : v = n := by
    by_contra hne; have hlt : v < n := Nat.lt_of_le_of_ne hvn hne; simp [hlt] at hi16; omega
  rw [hv_eq] at hi4 hi5
  have hfilt_n (b : Bool) : (Finset.univ.filter fun u : Fin n ↦
      u.val < n ∧ Φ.IsFlippable σ u ∧ σ u = b) =
      Finset.univ.filter fun u : Fin n ↦ Φ.IsFlippable σ u ∧ σ u = b := by ext u; simp
  refine ⟨2 + tL, { s₂ with pc := (seq preLoop3Init (whileNZ 16 preLoop3Body)).length },
    seq_exitsAt hs hs₁ hExL, ?_, hi0, ?_, ?_, hi10, hrm⟩
  · have hv0 : variant s₁.rmem s₁.imem = n := by
      have : s₁.imem 15 = 0 := by simp [s₁, preLoop3Init, execList, execInstr, State.writeI]
      simp [variant, this]
    rw [hv0] at htL; omega
  · rw [hi4, hfilt_n true, flippableTrueCount_def]
  · rw [hi5, hfilt_n false, flippableFalseCount_def]

private lemma steps_execInstr (instr : Instr) (s : State) :
    (execInstr instr s).steps = s.steps + 1 := by cases instr <;> rfl

/-- Exact step count accumulated along any `RealRAM.ExitsAt` trajectory. -/
lemma steps_eq_of_exitsAt {prog : List Instr} {s s' : State} {t : ℕ}
    (h : ExitsAt prog s t s') : s'.steps = s.steps + t := by
  rw [← h.2.1]
  suffices haux : ∀ k ≤ t, (run prog k s).steps = s.steps + k from haux t le_rfl
  intro k hk; induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hpc, hhal⟩ := h.1 k hk
    rw [run_succ', step_of_getElem?_some hhal (List.getElem?_eq_getElem hpc),
      steps_execInstr, ih (by omega)]; ring

/-- `preprocessCore` exits cleanly in `≤ 19 * n + CList.length * (15 * k + 13) + 17` steps,
storing `flippableTrueCount Φ σ` in `imem 4` and `flippableFalseCount Φ σ` in `imem 5` while
preserving `imem 0 = n`. -/
theorem preprocessCore_exitsAt {n k : ℕ} (Φ : KSATFormula n k)
    {CList : List (List (Literal n))} (hC : Φ.HasClauseList CList)
    {σ : Fin n → Bool} (hσ : Φ.Satisfies σ)
    {s : State} (hs : s.pc = 0) (hh : s.halted = false)
    (him : s.imem = encodeKSATMem Φ CList σ) :
    ∃ t s',
      ExitsAt preprocessCore s t s' ∧
      t ≤ 19 * n + CList.length * (15 * k + 13) + 17 ∧
      s'.imem 0 = n ∧
      s'.imem 4 = (flippableTrueCount Φ σ : ℤ) ∧
      s'.imem 5 = (flippableFalseCount Φ σ : ℤ) ∧
      s'.imem 10 = 1 ∧
      s'.rmem = s.rmem := by
  obtain ⟨s₁, hEx1, h1_0, h1_1, h1_2, h1_4, h1_5, h1_10, h1_11, h1_12, h1_13, h1_14,
    h1_arr, h1_rm⟩ := preInitRegs_exitsAt Φ CList σ hs hh him
  obtain ⟨t2, s₂, hEx2, ht2, h2_0, h2_1, h2_2, h2_4, h2_5, h2_10, h2_11, h2_12, h2_13,
    h2_14, h2_σ, h2_ones, h2_c, h2_rm⟩ :=
    preLoop1_exitsAt Φ CList σ (s := { s₁ with pc := 0 }) rfl hEx1.2.2.2 h1_0 h1_1 h1_2
      h1_4 h1_5 h1_10 h1_11 h1_12 h1_13 h1_14 h1_arr
  obtain ⟨t3, s₃, hEx3, ht3, h3_0, h3_1, h3_2, h3_4, h3_5, h3_10, h3_11, h3_12, h3_13,
    h3_14, h3_σ, h3_crit, h3_rm⟩ :=
    preLoop2_exitsAt Φ CList σ hC (s := { s₂ with pc := 0 }) rfl hEx2.2.2.2 h2_0 h2_1 h2_2
      h2_4 h2_5 h2_10 h2_11 h2_12 h2_13 h2_14 h2_σ h2_ones h2_c
  obtain ⟨t4, s₄, hEx4, ht4, h4_0, h4_4, h4_5, h4_10, h4_rm⟩ :=
    preLoop3_exitsAt Φ CList σ hC hσ (s := { s₃ with pc := 0 }) rfl hEx3.2.2.2 h3_0 h3_1 h3_2
      h3_4 h3_5 h3_10 h3_11 h3_12 h3_13 h3_14 h3_σ h3_crit
  have hEx34 := seq_exitsAt rfl hEx3 hEx4
  have hEx234 := seq_exitsAt rfl hEx2 hEx34
  have hEx_all := seq_exitsAt hs hEx1 hEx234
  refine ⟨7 + (t2 + (t3 + t4)), { s₄ with pc := preprocessCore.length }, hEx_all, by omega,
    by simp [h4_0, h4_4, h4_5, h4_10, h4_rm, h3_rm, h2_rm, h1_rm]⟩

/-- Complete `RealRAM` linear-time preprocessing correctness theorem: `preprocessFlippableProg`
halts in `≤ (19 + 28 * d) * n + 18` steps when `Φ.InClass d` and `1 ≤ k`, outputting
`flippableTrueCount Φ σ` in `imem 4` and `flippableFalseCount Φ σ` in `imem 5`. -/
theorem preprocessFlippableProg_correct {n k d : ℕ} (hk : 1 ≤ k) (Φ : KSATFormula n k)
    (hΦ : Φ.InClass d) {CList : List (List (Literal n))} (hC : Φ.HasClauseList CList)
    {σ : Fin n → Bool} (hσ : Φ.Satisfies σ) (rmem₀ : ℕ → ℝ) :
    let s₀ := State.init rmem₀ (encodeKSATMem Φ CList σ)
    ∃ t ≤ (19 + 28 * d) * n + 18,
      HaltsIn preprocessFlippableProg s₀ t ∧
      (run preprocessFlippableProg t s₀).steps = t ∧
      (run preprocessFlippableProg t s₀).imem 4 = (flippableTrueCount Φ σ : ℤ) ∧
      (run preprocessFlippableProg t s₀).imem 5 = (flippableFalseCount Φ σ : ℤ) := by
  intro s₀
  obtain ⟨t, s₁, hEx, ht, _, h4, h5, _, _⟩ :=
    preprocessCore_exitsAt Φ hC hσ (s := s₀) rfl rfl rfl
  have hs0 : { s₀ with pc := 0 + s₀.pc } = s₀ := by ext <;> simp [s₀]
  have hrun_t : run preprocessFlippableProg t s₀ = { s₁ with pc := preprocessCore.length } := by
    have hr := run_embedsAt_of_exitsAt (embedsAt_progConcat_left preprocessCore [.halt]) hEx
    rwa [hs0] at hr
  have hpc_halt : preprocessFlippableProg[preprocessCore.length]? = some .halt := by
    simp [preprocessFlippableProg, seq, progConcat, shiftTargets, Instr.shiftTarget]
  have hrun_succ : run preprocessFlippableProg (t + 1) s₀ =
      { { s₁ with pc := preprocessCore.length } with
        steps := s₁.steps + 1, halted := true } := by
    rw [run_succ', hrun_t,
      step_of_getElem?_some (s := { s₁ with pc := preprocessCore.length }) hEx.2.2.2 hpc_halt,
      execInstr_halt]
  have hsteps : s₁.steps = t := by simpa [s₀] using steps_eq_of_exitsAt hEx
  have hkm : CList.length * k ≤ n * d := by
    rw [KSATFormula.hasClauseList_length hC, mul_comm]; exact KSATFormula.mul_card_clauses_le hΦ
  have h1 : CList.length * (15 * k + 13) ≤ CList.length * (28 * k) :=
    Nat.mul_le_mul_left _ (by omega)
  refine ⟨t + 1, by nlinarith, by rw [haltsIn_iff, hrun_succ], by rw [hrun_succ]; simp [hsteps],
    by rw [hrun_succ]; exact h4, by rw [hrun_succ]; exact h5⟩

end Preprocessing

end Papers.arxiv_2502_07135
