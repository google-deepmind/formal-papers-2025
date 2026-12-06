module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Chaplick, Grzegorz Gutowski, Tomasz
   Krawczyk, "A Note on the Complexity of Defensive Domination", arXiv:2504.14390,
   https://arxiv.org/abs/2504.14390, DOI: https://doi.org/10.4230/LIPIcs.MFCS.2025.35. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.PH.Reduction
public import CslibFrontier.Computability.Complexity.Problems.QuantifiedSAT.Completeness
public import CslibFrontier.Computability.Complexity.Problems.SAT

import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Classes.PH.Closure
import CslibFrontier.Computability.Complexity.Classes.PH.Projection
import CslibFrontier.Computability.Complexity.CookLevin.Parameters
import CslibFrontier.Computability.Complexity.CookLevin.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Logics.Propositional.CNF.ThreeCNF
import CslibFrontier.Logics.Propositional.CNF.ThreeCNF.PolyTime
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Existential Two-Level 3-CNF and Strict `Σ₂ᵖ`-Completeness (Appendix A, Problem 11)

Formalizes **Problem 11 (`Existential-2-Level-3-CNF`)** (`defensive_domination.tex:589–593`) and
its strict distinct-variable 3-literal normal form with `c > 6` clauses
(`defensive_domination.tex:601–602`) for *A Note on the Complexity of Defensive Domination*
(`arXiv:2504.14390`), proving `Σ₂ᵖ`-completeness (Stockmeyer 1976; Wrathall 1976) under standard
Lean axioms on `Cslib.Complexity` carriers.

## Main definitions

* `Sigma2ThreeCNF`, `encSigma2ThreeCNF`, `sigma2Assign`: instance `(numExist, numInner, matrix)`,
  binary encoding, and combined valuation.
* `Sigma2ThreeCNF.Holds`, `Sigma2ThreeCNF.IsBoundedThreeCNF`, `Sigma2ThreeCNF.IsStrictThreeCNF`:
  semantic truth `∃ ν, ¬ ∃ μ, matrix.eval (ν, μ)` and bounded/strict 3-CNF syntax predicates.
* `sigma2ThreeCNF`, `strictSigma2ThreeCNF`, `toStrictSigma2ThreeCNF`: bounded and strict
  `Existential-2-Level-3-CNF` languages (with `c > 6` and compressed variable blocks) and
  polynomial-time normalization.

## Main results

* `sigma2ThreeCNF_mem_SigmaP`, `sigma2ThreeCNF_sigmaPHard`, `sigma2ThreeCNF_sigmaPComplete`,
  `polyTimeReducible_SigmaSAT_sigma2ThreeCNF`: Stockmeyer–Wrathall `Σ₂ᵖ`-completeness.
* `toStrictSigma2ThreeCNF_mem_iff`, `computableInPolyTime_toStrictSigma2ThreeCNF`,
  `strictSigma2ThreeCNF_sigmaPComplete`: strict normalization and `Σ₂ᵖ`-completeness.
-/

public section

namespace Papers.arxiv_2504_14390

open Cslib.Complexity Cslib.Logic.PL Turing Turing.MultiTapeTM ComputableInPolyTime

/-! ### Instance carrier, encoding, and semantics -/

/-- An instance of existential two-level 3-CNF: `numExist` outer existential variables
`0, …, numExist - 1`, `numInner` inner existential variables
`numExist, …, numExist + numInner - 1`, and a CNF matrix over `ℕ`. -/
@[ext]
structure Sigma2ThreeCNF where
  /-- Number of outer existential variables. -/
  numExist : ℕ
  /-- Number of inner existential variables. -/
  numInner : ℕ
  /-- Conjunctive normal form matrix over variable indices `< numExist + numInner`. -/
  matrix : CNF ℕ
  deriving DecidableEq, Repr, Inhabited

attribute [nolint defsWithUnderscore] Sigma2ThreeCNF.numExist Sigma2ThreeCNF.numInner
  Sigma2ThreeCNF.matrix instDecidableEqSigma2ThreeCNF instDecidableEqSigma2ThreeCNF.decEq
  instReprSigma2ThreeCNF instReprSigma2ThreeCNF.repr
  instInhabitedSigma2ThreeCNF instInhabitedSigma2ThreeCNF.default

/-- Binary encoding of `Sigma2ThreeCNF` as a nested framed pair `((numExist, numInner), matrix)`
with binary variable counts and `encCNF` for the clause list. -/
@[nolint defsWithUnderscore]
def encSigma2ThreeCNF : Sigma2ThreeCNF ↪ List Bool where
  toFun x := encPair (encPair encNat encNat) encCNF ((x.numExist, x.numInner), x.matrix)
  inj' := fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by
    have hp := (encPair (encPair encNat encNat) encCNF).injective h
    simp only [Prod.mk.injEq] at hp; rw [hp.1.1, hp.1.2, hp.2]

/-- Projecting `numExist` from an encoded `Sigma2ThreeCNF` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_numExist {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → Sigma2ThreeCNF} (hf : ComputableInPolyTime f encIn encSigma2ThreeCNF) :
    ComputableInPolyTime (fun x => (f x).numExist) encIn encNat :=
  (fst encNat encNat).comp ((fst (encPair encNat encNat) encCNF).comp (hf.of_enc_eq fun _ => rfl))

/-- Projecting `numInner` from an encoded `Sigma2ThreeCNF` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_numInner {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → Sigma2ThreeCNF} (hf : ComputableInPolyTime f encIn encSigma2ThreeCNF) :
    ComputableInPolyTime (fun x => (f x).numInner) encIn encNat :=
  (snd encNat encNat).comp ((fst (encPair encNat encNat) encCNF).comp (hf.of_enc_eq fun _ => rfl))

/-- Projecting `matrix` from an encoded `Sigma2ThreeCNF` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_matrix {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → Sigma2ThreeCNF} (hf : ComputableInPolyTime f encIn encSigma2ThreeCNF) :
    ComputableInPolyTime (fun x => (f x).matrix) encIn encCNF :=
  (snd (encPair encNat encNat) encCNF).comp (hf.of_enc_eq fun _ => rfl)

/-- Constructing an encoded `Sigma2ThreeCNF` from polynomial-time fields is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_sigma2ThreeCNF_mk {γ : Type} {encIn : γ ↪ List Bool}
    {a b : γ → ℕ} {m : γ → CNF ℕ}
    (ha : ComputableInPolyTime a encIn encNat)
    (hb : ComputableInPolyTime b encIn encNat)
    (hm : ComputableInPolyTime m encIn encCNF) :
    ComputableInPolyTime (fun x => Sigma2ThreeCNF.mk (a x) (b x) (m x))
      encIn encSigma2ThreeCNF :=
  ((ha.prod hb).prod hm).of_enc_eq fun _ => rfl

/-- Combined truth assignment mapping `i < a` to `ν ⟨i, _⟩`, `a ≤ i < a + b` to `μ ⟨i - a, _⟩`,
and indices `≥ a + b` to `false`. -/
@[expose, nolint defsWithUnderscore]
def sigma2Assign {a b : ℕ} (ν : Fin a → Bool) (μ : Fin b → Bool) (i : ℕ) : Bool :=
  if h₁ : i < a then ν ⟨i, h₁⟩
  else if h₂ : i < a + b then μ ⟨i - a, by omega⟩
  else false

@[simp]
theorem sigma2Assign_of_lt {a b : ℕ} (ν : Fin a → Bool) (μ : Fin b → Bool) (i : Fin a) :
    sigma2Assign ν μ i.1 = ν i := by
  simp only [sigma2Assign, i.2, ↓reduceDIte]

@[simp]
theorem sigma2Assign_add {a b : ℕ} (ν : Fin a → Bool) (μ : Fin b → Bool) (j : Fin b) :
    sigma2Assign ν μ (a + j.1) = μ j := by
  have h₁ : ¬ a + j.1 < a := by omega
  have h₂ : a + j.1 < a + b := by omega
  simp only [sigma2Assign, h₁, h₂, ↓reduceDIte, Nat.add_sub_cancel_left]

/-- Semantic truth of `x : Sigma2ThreeCNF`: there exists an outer assignment `ν` such that no
inner assignment `μ` satisfies `x.matrix`. -/
@[expose, nolint defsWithUnderscore]
def Sigma2ThreeCNF.Holds (x : Sigma2ThreeCNF) : Prop :=
  ∃ ν : Fin x.numExist → Bool, ¬ ∃ μ : Fin x.numInner → Bool,
    x.matrix.eval (sigma2Assign ν μ) = true

/-- An instance is a bounded 3-CNF when every clause has length at most `3` and every literal
variable lies below `numExist + numInner`. -/
@[expose, nolint defsWithUnderscore]
def Sigma2ThreeCNF.IsBoundedThreeCNF (x : Sigma2ThreeCNF) : Prop :=
  ∀ c ∈ x.matrix, c.length ≤ 3 ∧ ∀ l ∈ c, l.1 < x.numExist + x.numInner

/-- Executable Boolean check for `IsBoundedThreeCNF`. -/
@[nolint defsWithUnderscore]
def Sigma2ThreeCNF.isBoundedBool (x : Sigma2ThreeCNF) : Bool :=
  x.matrix.all fun c => decide (c.length ≤ 3) &&
    c.all fun l => decide (l.1 < x.numExist + x.numInner)

@[simp]
theorem Sigma2ThreeCNF.isBoundedBool_eq_true_iff (x : Sigma2ThreeCNF) :
    x.isBoundedBool = true ↔ x.IsBoundedThreeCNF := by
  rcases x with ⟨numExist, numInner, matrix⟩
  simp only [isBoundedBool, IsBoundedThreeCNF, List.all_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]

/-- An instance is a **strict** 3-CNF when every clause has exactly `3` literals whose variables
are pairwise distinct and lie below `numExist + numInner`. -/
@[expose, nolint defsWithUnderscore]
def Sigma2ThreeCNF.IsStrictThreeCNF (x : Sigma2ThreeCNF) : Prop :=
  ∀ c ∈ x.matrix, c.length = 3 ∧ (c.map Prod.fst).Nodup ∧
    ∀ l ∈ c, l.1 < x.numExist + x.numInner

/-- Every strict 3-CNF is a bounded 3-CNF. -/
theorem Sigma2ThreeCNF.IsStrictThreeCNF.isBoundedThreeCNF {x : Sigma2ThreeCNF}
    (h : x.IsStrictThreeCNF) : x.IsBoundedThreeCNF :=
  fun c hc => ⟨(h c hc).1.le, (h c hc).2.2⟩

/-- Executable Boolean check for `IsStrictThreeCNF`. -/
@[nolint defsWithUnderscore]
def Sigma2ThreeCNF.isStrictBool (x : Sigma2ThreeCNF) : Bool :=
  x.matrix.all fun c => decide (c.length = 3) &&
    decide ((c.getD 0 (0, false)).1 ≠ (c.getD 1 (0, false)).1) &&
    decide ((c.getD 1 (0, false)).1 ≠ (c.getD 2 (0, false)).1) &&
    decide ((c.getD 0 (0, false)).1 ≠ (c.getD 2 (0, false)).1) &&
    c.all fun l => decide (l.1 < x.numExist + x.numInner)

@[simp]
theorem Sigma2ThreeCNF.isStrictBool_eq_true_iff (x : Sigma2ThreeCNF) :
    x.isStrictBool = true ↔ x.IsStrictThreeCNF := by
  simp only [isStrictBool, IsStrictThreeCNF, List.all_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, and_assoc]
  refine forall₂_congr fun c _ => ?_
  constructor
  · rintro ⟨hlen, h01, h12, h02, hlt⟩
    rcases c with _ | ⟨l₀, _ | ⟨l₁, _ | ⟨l₂, _ | _⟩⟩⟩ <;> simp at hlen
    simp only [List.getD_cons_zero, List.getD_cons_succ] at h01 h12 h02
    refine ⟨rfl, ?_, hlt⟩
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨h01, h02⟩, h12⟩
  · rintro ⟨hlen, hnd, hlt⟩
    rcases c with _ | ⟨l₀, _ | ⟨l₁, _ | ⟨l₂, _ | _⟩⟩⟩ <;> simp at hlen
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at hnd
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    exact ⟨rfl, hnd.1.1, hnd.2, hnd.1.2, hlt⟩

/-- The existential two-level 3-CNF decision language (`Existential-2-Level-3-CNF`). -/
@[expose, nolint defsWithUnderscore]
def sigma2ThreeCNF : Set Sigma2ThreeCNF :=
  {x | x.IsBoundedThreeCNF ∧ x.Holds}

/-- The strict existential two-level 3-CNF decision language: instances with more than `6` clauses,
each having exactly `3` literals on pairwise distinct variables, and compressed variable blocks
`numExist ≤ 3 * matrix.length` and `numInner ≤ 3 * matrix.length`. -/
@[expose, nolint defsWithUnderscore]
def strictSigma2ThreeCNF : Set Sigma2ThreeCNF :=
  {x | 6 < x.matrix.length ∧ x.numExist ≤ 3 * x.matrix.length ∧
    x.numInner ≤ 3 * x.matrix.length ∧ x.IsStrictThreeCNF ∧ x.Holds}

/-! ### Membership in `Σ₂ᵖ` -/

/-- Distinct outer variables occurring in `x.matrix`. -/
private def activeExistVars (x : Sigma2ThreeCNF) : List ℕ :=
  let vs := x.matrix.vars.filter fun v => decide (v < x.numExist)
  selectDistinct vs (List.replicate vs.length true)

/-- Distinct inner variables occurring in `x.matrix`. -/
private def activeInnerVars (x : Sigma2ThreeCNF) : List ℕ :=
  let vs := x.matrix.vars.filter fun v =>
    decide (x.numExist ≤ v) && decide (v < x.numExist + x.numInner)
  selectDistinct vs (List.replicate vs.length true)

private theorem mem_activeExistVars {x : Sigma2ThreeCNF} {v : ℕ} :
    v ∈ activeExistVars x ↔ v ∈ x.matrix.vars ∧ v < x.numExist := by
  simp only [activeExistVars, mem_selectDistinct_replicate, List.mem_filter, decide_eq_true_eq]

private theorem nodup_activeExistVars (x : Sigma2ThreeCNF) : (activeExistVars x).Nodup :=
  nodup_selectDistinct _ _

private theorem mem_activeInnerVars {x : Sigma2ThreeCNF} {v : ℕ} :
    v ∈ activeInnerVars x ↔
      v ∈ x.matrix.vars ∧ x.numExist ≤ v ∧ v < x.numExist + x.numInner := by
  simp only [activeInnerVars, mem_selectDistinct_replicate, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq]

private theorem nodup_activeInnerVars (x : Sigma2ThreeCNF) : (activeInnerVars x).Nodup :=
  nodup_selectDistinct _ _

/-- Lookup of variable `v`'s assigned truth value in a zipped `(vars, bits)` table. -/
private def lookupVar (vs : List ℕ) (ws : List Bool) (v : ℕ) : Bool :=
  match (vs.zip ws).find? fun p => decide (p.1 = v) with
  | some p => p.2
  | none => false

private theorem lookupVar_of_mem {vs : List ℕ} {ws : List Bool} (hnd : vs.Nodup)
    (hlen : ws.length = vs.length) {i : ℕ} (hi : i < vs.length) :
    lookupVar vs ws vs[i] = ws[i]'(by omega) := by
  induction vs generalizing ws i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons a vs ih =>
    rcases ws with _ | ⟨b, ws⟩
    · simp at hlen
    obtain ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
    have hlen' : ws.length = vs.length := by simp at hlen; omega
    cases i with
    | zero =>
      simp only [lookupVar, List.zip_cons_cons, List.getElem_cons_zero, List.find?_cons,
        decide_true]
    | succ j =>
      have hj : j < vs.length := Nat.lt_of_succ_lt_succ hi
      have hne : a ≠ vs[j] := fun h => ha (h ▸ List.getElem_mem hj)
      simp only [lookupVar, List.zip_cons_cons, List.getElem_cons_succ, List.find?_cons,
        decide_eq_false hne]
      exact ih hnd' hlen' hj

private theorem lookupVar_map {vs : List ℕ} (hnd : vs.Nodup) (f : ℕ → Bool) {v : ℕ}
    (hv : v ∈ vs) : lookupVar vs (vs.map f) v = f v := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  rw [lookupVar_of_mem hnd (List.length_map f) hi, List.getElem_map]

/-- Combined truth assignment read from bit lists `w₁` (for `activeExistVars`) and `w₂` (for
`activeInnerVars`). -/
private def activeAssign (x : Sigma2ThreeCNF) (w₁ w₂ : List Bool) (v : ℕ) : Bool :=
  if v < x.numExist then lookupVar (activeExistVars x) w₁ v
  else lookupVar (activeInnerVars x) w₂ v

private theorem holds_iff_active {x : Sigma2ThreeCNF} (hb : x.IsBoundedThreeCNF) :
    x.Holds ↔
      ∃ w₁ : List Bool, w₁.length = (activeExistVars x).length ∧
        ∀ w₂ : List Bool, w₂.length = (activeInnerVars x).length →
          x.matrix.eval (activeAssign x w₁ w₂) = false := by
  constructor
  · rintro ⟨ν, hno⟩
    let σ₀ : ℕ → Bool := fun v => if h : v < x.numExist then ν ⟨v, h⟩ else false
    refine ⟨(activeExistVars x).map σ₀, List.length_map σ₀, fun w₂ hw₂ => ?_⟩
    rw [Bool.eq_false_iff]
    intro hev
    apply hno
    refine ⟨fun j => lookupVar (activeInnerVars x) w₂ (x.numExist + j.1), ?_⟩
    rw [← hev]
    refine CNF.eval_congr fun v hv => ?_
    simp only [CNF.vars, List.mem_map, List.mem_flatten] at hv
    obtain ⟨l, ⟨c, hc, hl⟩, rfl⟩ := hv
    have hlt : l.1 < x.numExist + x.numInner := (hb c hc).2 l hl
    have hv_vars : l.1 ∈ x.matrix.vars :=
      List.mem_map.mpr ⟨l, List.mem_flatten.mpr ⟨c, hc, hl⟩, rfl⟩
    by_cases h₁ : l.1 < x.numExist
    · have hm : l.1 ∈ activeExistVars x := mem_activeExistVars.mpr ⟨hv_vars, h₁⟩
      simp only [sigma2Assign, activeAssign, h₁, ↓reduceDIte, ↓reduceIte,
        lookupVar_map (nodup_activeExistVars x) σ₀ hm, σ₀]
    · simp only [sigma2Assign, activeAssign, h₁, hlt, ↓reduceDIte, ↓reduceIte]
      congr 1; omega
  · rintro ⟨w₁, hw₁, hall⟩
    refine ⟨fun i => lookupVar (activeExistVars x) w₁ i.1, fun ⟨μ, hev⟩ => ?_⟩
    let τ₀ : ℕ → Bool := fun v =>
      if h : v < x.numExist + x.numInner then
        if h₁ : v < x.numExist then false else μ ⟨v - x.numExist, by omega⟩
      else false
    have hfalse := hall ((activeInnerVars x).map τ₀) (List.length_map τ₀)
    have hcongr : x.matrix.eval
        (sigma2Assign (fun i : Fin x.numExist => lookupVar (activeExistVars x) w₁ i.1) μ) =
        x.matrix.eval (activeAssign x w₁ ((activeInnerVars x).map τ₀)) :=
      CNF.eval_congr fun v hv => by
        obtain ⟨l, hl_flat, rfl⟩ := List.mem_map.mp hv
        obtain ⟨c, hc, hl⟩ := List.mem_flatten.mp hl_flat
        have hlt : l.1 < x.numExist + x.numInner := (hb c hc).2 l hl
        by_cases h₁ : l.1 < x.numExist
        · simp only [sigma2Assign, activeAssign, h₁, ↓reduceDIte, ↓reduceIte]
        · have hm : l.1 ∈ activeInnerVars x :=
            mem_activeInnerVars.mpr ⟨hv, Nat.le_of_not_lt h₁, hlt⟩
          simp only [sigma2Assign, activeAssign, h₁, hlt, ↓reduceDIte, ↓reduceIte,
            lookupVar_map (nodup_activeInnerVars x) τ₀ hm, τ₀]
    rw [hcongr, hfalse] at hev; cases hev

/-- Executable inner-clause check evaluating `!x.matrix.eval (activeAssign x w₁ w₂)` together with
`x.isBoundedBool`. -/
private def sigma2ThreeCNFCheck (x : Sigma2ThreeCNF) (w₁ w₂ : List Bool) : Bool :=
  x.isBoundedBool && !(x.matrix.all fun c => c.any fun l => activeAssign x w₁ w₂ l.1 == l.2)

@[local fun_prop]
private theorem computableInPolyTime_lookupVar {γ : Type} {encIn : γ ↪ List Bool}
    {vs : γ → List ℕ} {ws : γ → List Bool} {v : γ → ℕ}
    (hvs : ComputableInPolyTime vs encIn (encList encNat))
    (hws : ComputableInPolyTime ws encIn encBits)
    (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun a => lookupVar (vs a) (ws a) (v a)) encIn encBool := by
  have hws' : ComputableInPolyTime ws encIn (encList encBool) := bitsToList.comp hws
  have hflt : ComputableInPolyTime
      (fun a => ((vs a).zip (ws a)).filter fun p => decide (p.1 = v a))
      encIn (encList (encPair encNat encBool)) :=
    filterWithInput (by fun_prop) (by fun_prop)
  have heq : (fun a => lookupVar (vs a) (ws a) (v a)) =
      fun a => (((vs a).zip (ws a)).filter fun p => decide (p.1 = v a)).head?.elim
        false Prod.snd := by
    funext a
    simp only [lookupVar, List.head?_filter]
    cases List.find? _ _ <;> rfl
  rw [heq]
  polytime

private theorem computableInPolyTime_activeExistVars :
    ComputableInPolyTime activeExistVars encSigma2ThreeCNF (encList encNat) := by
  have hvars : ComputableInPolyTime (fun x : Sigma2ThreeCNF => x.matrix.vars)
      encSigma2ThreeCNF (encList encNat) := by unfold CNF.vars; fun_prop
  have hf : ComputableInPolyTime
      (fun x : Sigma2ThreeCNF => x.matrix.vars.filter fun v => decide (v < x.numExist))
      encSigma2ThreeCNF (encList encNat) := filterWithInput hvars (by fun_prop)
  exact (computableInPolyTime_selectDistinct encNat).comp (hf.prod (by fun_prop))

private theorem computableInPolyTime_activeInnerVars :
    ComputableInPolyTime activeInnerVars encSigma2ThreeCNF (encList encNat) := by
  have hvars : ComputableInPolyTime (fun x : Sigma2ThreeCNF => x.matrix.vars)
      encSigma2ThreeCNF (encList encNat) := by unfold CNF.vars; fun_prop
  have hf : ComputableInPolyTime
      (fun x : Sigma2ThreeCNF => x.matrix.vars.filter fun v =>
        decide (x.numExist ≤ v) && decide (v < x.numExist + x.numInner))
      encSigma2ThreeCNF (encList encNat) := filterWithInput hvars (by fun_prop)
  exact (computableInPolyTime_selectDistinct encNat).comp (hf.prod (by fun_prop))

private theorem computableInPolyTime_isBoundedBool :
    ComputableInPolyTime Sigma2ThreeCNF.isBoundedBool encSigma2ThreeCNF encBool := by
  unfold Sigma2ThreeCNF.isBoundedBool
  exact allWithInput (by fun_prop) (by polytime)

/-- `sigma2ThreeCNF` belongs to `Σ₂ᵖ` under `encSigma2ThreeCNF`. -/
theorem sigma2ThreeCNF_mem_SigmaP : sigma2ThreeCNF ∈ SigmaP 2 encSigma2ThreeCNF := by
  have hae := computableInPolyTime_activeExistVars
  have hai := computableInPolyTime_activeInnerVars
  have hbnd := computableInPolyTime_isBoundedBool
  let N₁ : Sigma2ThreeCNF → ℕ := fun x => (activeExistVars x).length
  let N₂ : Sigma2ThreeCNF × List Bool → ℕ := fun p => (activeInnerVars p.1).length
  let D : Set (Sigma2ThreeCNF × List Bool) :=
    {q | sigma2ThreeCNFCheck q.1 (q.2.take (N₁ q.1)) (q.2.drop (N₁ q.1)) = true}
  have hD_P : D ∈ P (encPair encSigma2ThreeCNF encBits) := by
    refine ⟨fun q => sigma2ThreeCNFCheck q.1 (q.2.take (N₁ q.1)) (q.2.drop (N₁ q.1)), ?_,
      fun _ => Iff.rfl⟩
    have htake : ComputableInPolyTime (fun q : Sigma2ThreeCNF × List Bool => q.2.take (N₁ q.1))
        (encPair encSigma2ThreeCNF encBits) encBits := by
      dsimp only [N₁]; fun_prop
    have hdrop : ComputableInPolyTime (fun q : Sigma2ThreeCNF × List Bool => q.2.drop (N₁ q.1))
        (encPair encSigma2ThreeCNF encBits) encBits := by
      dsimp only [N₁]; fun_prop
    have hact : ComputableInPolyTime
        (fun r : (Sigma2ThreeCNF × List Bool) × (ℕ × Bool) =>
          activeAssign r.1.1 (r.1.2.take (N₁ r.1.1)) (r.1.2.drop (N₁ r.1.1)) r.2.1 == r.2.2)
        (encPair (encPair encSigma2ThreeCNF encBits) (encPair encNat encBool)) encBool := by
      have heq : (fun r : (Sigma2ThreeCNF × List Bool) × (ℕ × Bool) =>
          activeAssign r.1.1 (r.1.2.take (N₁ r.1.1)) (r.1.2.drop (N₁ r.1.1)) r.2.1 == r.2.2) =
          fun r => decide ((if r.2.1 < r.1.1.numExist then
            lookupVar (activeExistVars r.1.1) (r.1.2.take (N₁ r.1.1)) r.2.1
          else lookupVar (activeInnerVars r.1.1) (r.1.2.drop (N₁ r.1.1)) r.2.1) = r.2.2) := by
        funext r; simp only [activeAssign, Bool.beq_eq_decide_eq]
      rw [heq]
      fun_prop
    have hall : ComputableInPolyTime
        (fun q : Sigma2ThreeCNF × List Bool => q.1.matrix.all fun c => c.any fun l =>
          activeAssign q.1 (q.2.take (N₁ q.1)) (q.2.drop (N₁ q.1)) l.1 == l.2)
        (encPair encSigma2ThreeCNF encBits) encBool :=
      allWithInput (by fun_prop)
        (anyWithInput (snd _ _) (hact.comp ((fst _ _).comp (fst _ _) |>.prod (snd _ _))))
    unfold sigma2ThreeCNFCheck
    fun_prop
  have hD_Pi0 : D ∈ PiP 0 (encPair encSigma2ThreeCNF encBits) := by
    rwa [PiP_zero]
  have hD_Pi1 : D ∈ PiP 1 (encPair encSigma2ThreeCNF encBits) :=
    PiP_mono (Nat.zero_le 1) hD_Pi0
  have hC_Pi1 : {p : Sigma2ThreeCNF × List Bool |
      ∀ u : List Bool, u.length = N₂ p → (p.1, p.2 ++ u) ∈ D} ∈
      PiP 1 (encPair encSigma2ThreeCNF encBits) :=
    mem_PiP_of_forall_append (le_refl 1) (by dsimp only [N₂]; fun_prop) hD_Pi1
  have hC_Sigma2 : {p : Sigma2ThreeCNF × List Bool |
      ∀ u : List Bool, u.length = N₂ p → (p.1, p.2 ++ u) ∈ D} ∈
      SigmaP 2 (encPair encSigma2ThreeCNF encBits) :=
    PiP_subset_SigmaP_succ 1 hC_Pi1
  have hex := mem_SigmaP_of_exists_length (N := N₁) (by omega : 1 ≤ 2)
    ((length_list encNat).comp hae) hC_Sigma2
  convert hex using 1
  ext x
  simp only [sigma2ThreeCNF, Set.mem_ofPred_eq, D, sigma2ThreeCNFCheck, Bool.and_eq_true,
    Sigma2ThreeCNF.isBoundedBool_eq_true_iff, Bool.not_eq_true']
  change (x.IsBoundedThreeCNF ∧ x.Holds) ↔
    ∃ w₁ : List Bool, w₁.length = N₁ x ∧
      ∀ w₂ : List Bool, w₂.length = N₂ (x, w₁) →
        x.IsBoundedThreeCNF ∧ x.matrix.eval (activeAssign x (List.take (N₁ x) (w₁ ++ w₂))
          (List.drop (N₁ x) (w₁ ++ w₂))) = false
  constructor
  · rintro ⟨hb, hh⟩
    obtain ⟨w₁, hw₁, hall⟩ := (holds_iff_active hb).mp hh
    refine ⟨w₁, hw₁, fun w₂ hw₂ => ⟨hb, ?_⟩⟩
    rw [List.take_append_of_le_length hw₁.ge, List.take_of_length_le hw₁.le,
      List.drop_append_of_le_length hw₁.ge, List.drop_eq_nil_of_le hw₁.le, List.nil_append]
    exact hall w₂ hw₂
  · rintro ⟨w₁, hw₁, hall⟩
    have h0 := hall (List.replicate (N₂ (x, w₁)) false) (List.length_replicate ..)
    refine ⟨h0.1, (holds_iff_active h0.1).mpr ⟨w₁, hw₁, fun w₂ hw₂ => ?_⟩⟩
    have hw := (hall w₂ hw₂).2
    rwa [List.take_append_of_le_length hw₁.ge, List.take_of_length_le hw₁.le,
      List.drop_append_of_le_length hw₁.ge, List.drop_eq_nil_of_le hw₁.le, List.nil_append] at hw

/-! ### `Σ₂ᵖ`-hardness (Stockmeyer–Wrathall theorem for 3-CNF) -/

/-- Injective numbering placing tableau and split-clause variables above the outer block `m`:
`.inl v ↦ m + 2 * v.index`, `.inr (c, s) ↦ m + 2 * Nat.pair c s + 1`. -/
private noncomputable def innerRelabel {k : ℕ} {State : Type} [Fintype State] (m : ℕ) :
    CookLevin.Var k State ⊕ (ℕ × ℕ) → ℕ
  | .inl v => m + 2 * v.index
  | .inr p => m + (2 * Nat.pair p.1 p.2 + 1)

private theorem innerRelabel_injective {k : ℕ} {State : Type} [Fintype State] (m : ℕ) :
    Function.Injective (innerRelabel (k := k) (State := State) m) := by
  intro x y h
  rcases x with v₁ | p₁ <;> rcases y with v₂ | p₂ <;> dsimp only [innerRelabel] at h
  · exact congrArg Sum.inl (CookLevin.Var.index_injective (by omega))
  · omega
  · omega
  · have hp : Nat.pair p₁.1 p₁.2 = Nat.pair p₂.1 p₂.2 := by omega
    have hup := congrArg Nat.unpair hp
    rw [Nat.unpair_pair, Nat.unpair_pair] at hup
    exact congrArg Sum.inr (Prod.ext (congrArg Prod.fst hup) (congrArg Prod.snd hup))

private theorem le_innerRelabel {k : ℕ} {State : Type} [Fintype State] (m : ℕ)
    (x : CookLevin.Var k State ⊕ (ℕ × ℕ)) : m ≤ innerRelabel m x := by
  cases x <;> (dsimp only [innerRelabel]; omega)

/-- Width-`2` equivalence clauses locking outer variable `j < m` to the tableau certificate
variable `CookLevin.Var.cert j`. -/
private noncomputable def outerLinkClauses {k : ℕ} {State : Type} [Fintype State] (m : ℕ) :
    CNF ℕ :=
  (List.range m).flatMap fun j =>
    let tv := m + 2 * (CookLevin.Var.cert (k := k) (State := State) j).index
    [[(j, false), (tv, true)], [(j, true), (tv, false)]]

private theorem eval_outerLinkClauses {k : ℕ} {State : Type} [Fintype State] (m : ℕ)
    (σ : ℕ → Bool) :
    (outerLinkClauses (k := k) (State := State) m).eval σ = true ↔
      ∀ j < m, σ (m + 2 * (CookLevin.Var.cert (k := k) (State := State) j).index) = σ j := by
  simp only [outerLinkClauses, CNF.eval_flatMap_eq_true_iff, List.mem_range]
  refine forall₂_congr fun j _ => ?_
  simp only [CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil, Literal.eval_mk,
    Bool.or_false, Bool.and_true]
  cases σ j <;> cases σ (m + 2 * (CookLevin.Var.cert (k := k) (State := State) j).index) <;>
    decide

/-- Length of the unary-variable encoding of `φ`, strictly dominating every variable in `φ`. -/
private def varUpperBound (φ : CNF ℕ) : ℕ :=
  (encCNFOver encUnary φ).length

private theorem length_enc_lt_encList {α : Type} (encA : α ↪ List Bool) {x : α} {xs : List α}
    (hx : x ∈ xs) : (encA x).length < (encList encA xs).length := by
  induction xs with
  | nil => cases hx
  | cons a xs ih =>
    change (encA x).length < (frame (encA a) ++ encList encA xs).length
    rw [List.length_append, length_frame]
    rcases List.mem_cons.mp hx with rfl | hm
    · omega
    · have := ih hm; omega

private theorem lt_varUpperBound {φ : CNF ℕ} {c : Clause ℕ} (hc : c ∈ φ) {l : Literal ℕ}
    (hl : l ∈ c) : l.1 < varUpperBound φ := by
  have h₁ : l.1 < (encPair encUnary encBool l).length := by
    simp only [length_encPair, encUnary_apply, List.length_replicate, encBool_apply,
      List.length_singleton]; omega
  exact h₁.trans ((length_enc_lt_encList _ hl).trans (length_enc_lt_encList _ hc))

/-- Compiles a Cook–Levin tableau over `2 * m` certificate bits into an existential two-level 3-CNF
binding the first `m` certificate bits to the outer block. -/
private noncomputable def tableauToSigma2ThreeCNF {k : ℕ} {State : Type} [Fintype State]
    (tab : CNF (CookLevin.Var k State)) (m : ℕ) : Sigma2ThreeCNF :=
  let raw := tab.to3CNF.relabel (innerRelabel (k := k) (State := State) m) ++
    outerLinkClauses (k := k) (State := State) m
  ⟨m, varUpperBound raw, raw⟩

private theorem computableInPolyTime_tableauToSigma2ThreeCNF {α : Type} {enc : α ↪ List Bool}
    {k : ℕ} {State : Type} [Fintype State]
    {tab : α → CNF (CookLevin.Var k State)} {m : α → ℕ}
    (htab : ComputableInPolyTime tab enc (encCNFOver CookLevin.encVar))
    (hm : ComputableInPolyTime m enc encUnary) :
    ComputableInPolyTime (fun a => tableauToSigma2ThreeCNF (tab a) (m a))
      enc encSigma2ThreeCNF := by
  have hsplit : ComputableInPolyTime (fun a => (tab a).to3CNF) enc
      (encCNFOver (encSum CookLevin.encVar (encPair encUnary encUnary))) :=
    (CNF.isPolyTime_to3CNF CookLevin.encVar).comp htab
  have hvIdx : ComputableInPolyTime (CookLevin.Var.index (k := k) (State := State))
      CookLevin.encVar encUnary := ComputableInPolyTime.of_eq fun _ => rfl
  have hidx : ComputableInPolyTime
      (fun q : α × (CookLevin.Var k State ⊕ (ℕ × ℕ)) =>
        innerRelabel (k := k) (State := State) (m q.1) q.2)
      (encPair enc (encSum CookLevin.encVar (encPair encUnary encUnary))) encUnary := by
    have heq : (fun q : α × (CookLevin.Var k State ⊕ (ℕ × ℕ)) =>
        innerRelabel (k := k) (State := State) (m q.1) q.2) =
        fun q => Sum.elim (fun v => m q.1 + 2 * v.index)
          (fun r => m q.1 + (2 * Nat.pair r.1 r.2 + 1)) q.2 := by funext q; cases q.2 <;> rfl
    rw [heq]; fun_prop
  have hrelU : ComputableInPolyTime
      (fun a => (tab a).to3CNF.relabel (innerRelabel (k := k) (State := State) (m a)))
      enc (encCNFOver encUnary) :=
    mapWithInput hsplit (mapWithInput (snd _ _)
      ((hidx.comp (((fst _ _).comp (fst _ _)).prod ((fst _ _).comp (snd _ _)))).prod
        ((snd _ _).comp (snd _ _))))
  have htv : ComputableInPolyTime
      (fun p : α × ℕ => m p.1 + 2 * (CookLevin.Var.cert (k := k) (State := State) p.2).index)
      (encPair enc encUnary) encUnary :=
    unary_add.comp ((hm.comp (fst _ _)).prod (unary_mul.comp ((const 2).prod
      (hvIdx.comp (CookLevin.computableInPolyTime_cert.comp (snd _ _))))))
  have hcl₁ : ComputableInPolyTime
      (fun p : α × ℕ => [(p.2, false),
        (m p.1 + 2 * (CookLevin.Var.cert (k := k) (State := State) p.2).index, true)])
      (encPair enc encUnary) (encClause encUnary) :=
    ((snd _ _).prod (const false)).cons' ((htv.prod (const true)).cons' (const []))
  have hcl₂ : ComputableInPolyTime
      (fun p : α × ℕ => [(p.2, true),
        (m p.1 + 2 * (CookLevin.Var.cert (k := k) (State := State) p.2).index, false)])
      (encPair enc encUnary) (encClause encUnary) :=
    ((snd _ _).prod (const true)).cons' ((htv.prod (const false)).cons' (const []))
  have hlinkU : ComputableInPolyTime
      (fun a => outerLinkClauses (k := k) (State := State) (m a)) enc (encCNFOver encUnary) :=
    flatMapWithInput (range.comp hm) (hcl₁.cons' (hcl₂.cons' (const [])))
  have hrawU := hrelU.listAppend' hlinkU
  have hid : ∀ φ : CNF ℕ, φ.relabel (fun n => n) = φ := fun φ =>
    List.map_id'' (fun c => List.map_id'' (fun _ => Prod.mk.eta) c) φ
  have hraw : ComputableInPolyTime
      (fun a => (tab a).to3CNF.relabel (innerRelabel (k := k) (State := State) (m a)) ++
        outerLinkClauses (k := k) (State := State) (m a))
      enc encCNF :=
    ((CNF.computableInPolyTime_relabel ComputableInPolyTime.unary_to_binary).comp hrawU).of_enc_eq
      fun a => congrArg (encCNFOver encNat) (hid _).symm
  exact computableInPolyTime_sigma2ThreeCNF_mk (ComputableInPolyTime.unary_to_binary.comp hm)
    (ComputableInPolyTime.unary_to_binary.comp
      ((encoding_length (encCNFOver encUnary)).comp hrawU)) hraw

private theorem tableauToSigma2ThreeCNF_mem_iff {k : ℕ} {State : Type} [Fintype State]
    (tab : CNF (CookLevin.Var k State)) (m : ℕ) {Q : List Bool → Bool}
    (hrun : ∀ w₁ w₂ : List Bool, w₁.length = m → w₂.length = m →
      (Q (w₁ ++ w₂) = false ↔ ∃ τ : CookLevin.Var k State → Bool,
        CookLevin.certWord τ (2 * m) = w₁ ++ w₂ ∧ tab.eval τ = true)) :
    (∃ w₁ : List Bool, w₁.length = m ∧ ∀ w₂ : List Bool, w₂.length = m → Q (w₁ ++ w₂) = true) ↔
      tableauToSigma2ThreeCNF tab m ∈ sigma2ThreeCNF := by
  classical
  let raw := tab.to3CNF.relabel (innerRelabel (k := k) (State := State) m) ++
    outerLinkClauses (k := k) (State := State) m
  have hbnd : (tableauToSigma2ThreeCNF tab m).IsBoundedThreeCNF := fun cl hcl => by
    refine ⟨?_, fun l hl => (lt_varUpperBound hcl hl).trans_le (Nat.le_add_left _ _)⟩
    rcases List.mem_append.mp hcl with hsp | hlk
    · obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.mp hsp
      simpa only [Clause.relabel, List.length_map] using CNF.length_le_three_of_mem_to3CNF hd₀
    · simp only [outerLinkClauses, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false] at hlk
      rcases hlk with ⟨_, _, rfl | rfl⟩ <;> simp
  simp only [sigma2ThreeCNF, Set.mem_ofPred_eq, hbnd, true_and]
  constructor
  · rintro ⟨w₁, hw₁, hall⟩
    refine ⟨fun (i : Fin m) => w₁[i.1]'(by omega),
      fun ⟨(μ : Fin (varUpperBound raw) → Bool), hev⟩ => ?_⟩
    change raw.eval _ = true at hev
    rw [CNF.eval_append, Bool.and_eq_true, CNF.eval_relabel, eval_outerLinkClauses] at hev
    obtain ⟨h3, hlk⟩ := hev
    let σ := sigma2Assign (fun i : Fin m => w₁[i.1]'(by omega)) μ
    let τ : CookLevin.Var k State → Bool := fun v => σ (innerRelabel m (.inl v))
    let w₂ : List Bool := (List.range m).map fun j => τ (.cert (m + j))
    have hw₂ : w₂.length = m := by simp only [w₂, List.length_map, List.length_range]
    have hcw : CookLevin.certWord τ (2 * m) = w₁ ++ w₂ := by
      refine List.ext_getElem (by simp [CookLevin.length_certWord, hw₁, hw₂, two_mul]) ?_
      intro j _ _
      simp only [CookLevin.certWord, List.getElem_map, List.getElem_range]
      by_cases hj : j < m
      · rw [List.getElem_append_left (by omega)]
        exact (hlk j hj).trans (sigma2Assign_of_lt _ μ ⟨j, hj⟩)
      · rw [List.getElem_append_right (by omega)]
        simp only [w₂, List.getElem_map, List.getElem_range, hw₁]; congr 2; omega
    have hVf := (hrun w₁ w₂ hw₁ hw₂).mpr ⟨τ, hcw, CNF.eval_comp_inl_of_eval_to3CNF h3⟩
    rw [hall w₂ hw₂] at hVf; cases hVf
  · rintro ⟨(ν : Fin m → Bool), hno⟩
    let w₁ : List Bool := List.ofFn ν
    have hw₁ : w₁.length = m := List.length_ofFn
    refine ⟨w₁, hw₁, fun w₂ hw₂ => ?_⟩
    by_contra hne
    obtain ⟨τ, hcw, htab_ev⟩ := (hrun w₁ w₂ hw₁ hw₂).mp (Bool.eq_false_iff.mpr hne)
    let σ₃ := CNF.to3CNFAssignment tab τ
    let μ : Fin (varUpperBound raw) → Bool := fun j =>
      if hex : ∃ y, innerRelabel (k := k) (State := State) m y = m + j.1
      then σ₃ (Classical.choose hex) else false
    have hμ_val : ∀ y, innerRelabel (k := k) (State := State) m y < m + varUpperBound raw →
        sigma2Assign ν μ (innerRelabel m y) = σ₃ y := fun y hlt => by
      have hge := le_innerRelabel m y
      let j : Fin (varUpperBound raw) := ⟨innerRelabel m y - m, by omega⟩
      have heq : innerRelabel m y = m + j.1 := by dsimp only [j]; omega
      have hex : ∃ y', innerRelabel (k := k) (State := State) m y' = m + j.1 := ⟨y, heq⟩
      rw [heq, sigma2Assign_add]
      simp only [μ, hex, ↓reduceDIte]
      exact congrArg σ₃ (innerRelabel_injective m ((Classical.choose_spec hex).trans heq.symm))
    apply hno
    refine ⟨μ, ?_⟩
    change raw.eval (sigma2Assign ν μ) = true
    rw [CNF.eval_append, Bool.and_eq_true, CNF.eval_relabel, eval_outerLinkClauses]
    refine ⟨?_, fun j hj => ?_⟩
    · rw [← CNF.eval_to3CNF_to3CNFAssignment htab_ev]
      refine CNF.eval_congr fun y hy => ?_
      obtain ⟨l, hl_flat, rfl⟩ := List.mem_map.mp hy
      obtain ⟨cl, hcl, hl⟩ := List.mem_flatten.mp hl_flat
      have hub_lt := lt_varUpperBound (φ := raw)
        (List.mem_append_left _ (List.mem_map_of_mem hcl))
        (List.mem_map_of_mem (f := fun r => (innerRelabel m r.1, r.2)) hl)
      exact hμ_val l.1 (by omega)
    · have hcl' : [(j, false),
          (m + 2 * (CookLevin.Var.cert (k := k) (State := State) j).index, true)] ∈ raw :=
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj,
          List.mem_cons_self⟩)
      have hub_lt := lt_varUpperBound hcl' (List.mem_cons_of_mem _ List.mem_cons_self)
      have h1 := hμ_val (.inl (.cert j)) (by dsimp only [innerRelabel]; omega)
      dsimp only [innerRelabel] at h1
      rw [h1, sigma2Assign_of_lt ν μ ⟨j, hj⟩]
      have hget := congrArg (fun l => l[j]?) hcw
      have hlen_ofFn : (List.ofFn ν).length = m := List.length_ofFn
      simp only [CookLevin.certWord, List.getElem?_map, List.getElem?_range (by omega : j < 2 * m),
        Option.map_some, List.getElem?_append_left (by omega : j < w₁.length), w₁,
        List.getElem?_eq_getElem (by omega : j < (List.ofFn ν).length), List.getElem_ofFn,
        Option.some.injEq] at hget
      exact hget

private theorem exists_eval_tableau_eq_false {α : Type} {enc : α ↪ List Bool}
    {V : α × List Bool → Bool} {c d k : ℕ} {State : Type} [Fintype State] [DecidableEq State]
    {tm : MultiTapeTM k Bool State}
    (htm : ∀ x, tm.ComputesTidilyInTimeAndSpace (encPair enc encBits x) (encBool (!(V x)))
      (c * ((encPair enc encBits x).length + 1) ^ d)
      (c * ((encPair enc encBits x).length + 1) ^ d))
    (p : Polynomial ℕ) (a : α) (w₁ w₂ : List Bool)
    (hw₁ : w₁.length = p.eval (enc a).length) (hw₂ : w₂.length = p.eval (enc a).length) :
    let q := CookLevin.parameters (2 * p) c d enc a
    V (a, w₁ ++ w₂) = false ↔
      ∃ τ : CookLevin.Var k State → Bool,
        CookLevin.certWord τ (2 * p.eval (enc a).length) = w₁ ++ w₂ ∧
          (CookLevin.tableau tm q.1 q.2.1 q.2.2).eval τ = true := by
  intro q
  have h2p : (2 * p).eval (enc a).length = 2 * p.eval (enc a).length := by
    simp only [Polynomial.eval_mul, Polynomial.eval_ofNat]
  have hz : (w₁ ++ w₂).length = (2 * p).eval (enc a).length := by
    rw [List.length_append, hw₁, hw₂, h2p, two_mul]
  have hiff : (∃ τ : CookLevin.Var k State → Bool,
      CookLevin.certWord τ q.2.1 = w₁ ++ w₂ ∧
        (CookLevin.tableau tm q.1 q.2.1 q.2.2).eval τ = true) ↔
      (tm.runFrom (tm.initCfg (q.1 ++ (w₁ ++ w₂))) q.2.2).state = none ∧
        (tm.runFrom (tm.initCfg (q.1 ++ (w₁ ++ w₂))) q.2.2).output = [true] := by
    have hq : q.2.1 = (w₁ ++ w₂).length := hz.symm
    rw [hq]
    exact CookLevin.exists_eval_tableau_iff
  obtain ⟨hhalt, hout⟩ := (htm (a, w₁ ++ w₂)).runFrom_initCfg
  have hlen : (encPair enc encBits (a, w₁ ++ w₂)).length =
      2 * (enc a).length + 1 + (2 * p).eval (enc a).length := by
    rw [length_encPair, encBits_apply, hz]
  rw [hlen, encPair_apply, encBits_apply] at hhalt hout
  have hq2 : q.2.1 = 2 * p.eval (enc a).length := h2p
  rw [← hq2, hiff, hhalt, hout]
  cases V (a, w₁ ++ w₂) <;> simp

/-- Every `Σ₂ᵖ` decision problem under any explicit encoding reduces in polynomial time to
`sigma2ThreeCNF` (Stockmeyer–Wrathall theorem for 3-CNF). -/
theorem sigma2ThreeCNF_sigmaPHard : SigmaPHard 2 encSigma2ThreeCNF sigma2ThreeCNF := by
  intro α enc A hA
  obtain ⟨p, V, hV, hAV⟩ := exists_replicate_of_mem_SigmaP hA
  obtain ⟨c, d, k, State, _, tm, htm⟩ :=
    Turing.MultiTapeTM.Internal.NormalForm.polyTime (f := fun x => !(V x)) (bool_not.comp hV)
  have := Fintype.ofFinite State
  classical
  let tab : α → CNF (CookLevin.Var k State) := fun a =>
    let q := CookLevin.parameters (2 * p) c d enc a; CookLevin.tableau tm q.1 q.2.1 q.2.2
  have htab : ComputableInPolyTime tab enc (encCNFOver CookLevin.encVar) :=
    (CookLevin.computableInPolyTime_tableau tm).comp
      (CookLevin.computableInPolyTime_parameters (2 * p) c d enc)
  have hm : ComputableInPolyTime (fun a : α => p.eval (enc a).length) enc encUnary :=
    (unary_eval p).comp (encoding_length enc)
  refine ⟨fun a => tableauToSigma2ThreeCNF (tab a) (p.eval (enc a).length),
    computableInPolyTime_tableauToSigma2ThreeCNF htab hm, fun a => ?_⟩
  rw [hAV a]
  change (∃ w₁ : List Bool, w₁.length = p.eval (enc a).length ∧
      ∀ w₂ : List Bool, w₂.length = p.eval (enc a).length → V (a, w₁ ++ (w₂ ++ [])) = true) ↔ _
  simp only [List.append_nil]
  exact tableauToSigma2ThreeCNF_mem_iff (tab a) (p.eval (enc a).length) (Q := fun z => V (a, z))
    fun w₁ w₂ hw₁ hw₂ => exists_eval_tableau_eq_false htm p a w₁ w₂ hw₁ hw₂

/-- **Stockmeyer–Wrathall Theorem**: `sigma2ThreeCNF` is `Σ₂ᵖ`-complete. -/
theorem sigma2ThreeCNF_sigmaPComplete : SigmaPComplete 2 encSigma2ThreeCNF sigma2ThreeCNF :=
  ⟨sigma2ThreeCNF_mem_SigmaP, sigma2ThreeCNF_sigmaPHard⟩

/-- `SigmaSAT 2` reduces in polynomial time to `sigma2ThreeCNF`. -/
theorem polyTimeReducible_SigmaSAT_sigma2ThreeCNF :
    PolyTimeReducible encQBF encSigma2ThreeCNF (SigmaSAT 2) sigma2ThreeCNF :=
  sigma2ThreeCNF_sigmaPHard encQBF (SigmaSAT 2) (SigmaSAT_mem_SigmaP 2)

/-! ### Strict distinct-variable 3-literal normalization -/

/-- Checks whether a clause contains complementary literals `(v, true)` and `(v, false)`. -/
private def isTautClause (c : Clause ℕ) : Bool :=
  c.any fun l₁ => c.any fun l₂ => decide (l₁.1 = l₂.1) && decide (l₁.2 = !l₂.2)

private theorem isTautClause_eq_true_iff (c : Clause ℕ) :
    isTautClause c = true ↔ ∃ l₁ ∈ c, ∃ l₂ ∈ c, l₁.1 = l₂.1 ∧ l₁.2 = !l₂.2 := by
  simp only [isTautClause, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]

private theorem eval_eq_true_of_isTautClause {c : Clause ℕ} (ht : isTautClause c = true)
    (σ : ℕ → Bool) : c.eval σ = true := by
  obtain ⟨⟨v, b₁⟩, h₁, ⟨w, b₂⟩, h₂, hw, hb⟩ := (isTautClause_eq_true_iff c).mp ht
  dsimp only at hw hb; subst hw; subst hb
  rw [Clause.eval_eq_true_iff]
  cases hσ : σ v <;> cases b₂
  · exact ⟨(v, false), h₂, hσ⟩
  · exact ⟨(v, false), h₁, hσ⟩
  · exact ⟨(v, true), h₁, hσ⟩
  · exact ⟨(v, true), h₂, hσ⟩

/-- Removes later occurrences of any variable already present in a clause. -/
private def dedupClauseVars : Clause ℕ → Clause ℕ
  | [] => []
  | l :: ls => l :: (dedupClauseVars ls).filter fun r => decide (r.1 ≠ l.1)

private theorem mem_dedupClauseVars_sub {c : Clause ℕ} {l : Literal ℕ}
    (hl : l ∈ dedupClauseVars c) : l ∈ c := by
  induction c with
  | nil => cases hl
  | cons a ls ih =>
    rcases List.mem_cons.mp hl with rfl | htail
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem a (ih (List.mem_filter.mp htail).1)

private theorem var_mem_dedupClauseVars {c : Clause ℕ} {l : Literal ℕ} (hl : l ∈ c) :
    ∃ r ∈ dedupClauseVars c, r.1 = l.1 := by
  induction c with
  | nil => cases hl
  | cons a ls ih =>
    rcases List.mem_cons.mp hl with hla | htail
    · exact ⟨l, hla ▸ List.mem_cons_self, rfl⟩
    · by_cases heq : l.1 = a.1
      · exact ⟨a, List.mem_cons_self, heq.symm⟩
      · obtain ⟨r, hr, hreq⟩ := ih htail
        exact ⟨r, List.mem_cons_of_mem a
          (List.mem_filter.mpr ⟨hr, decide_eq_true (hreq.symm ▸ heq)⟩), hreq⟩

private theorem nodup_dedupClauseVars (c : Clause ℕ) :
    ((dedupClauseVars c).map Prod.fst).Nodup := by
  induction c with
  | nil => exact List.nodup_nil
  | cons a ls ih =>
    simp only [dedupClauseVars, List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, ?_⟩
    · obtain ⟨r, hr, heq⟩ := List.mem_map.mp hmem
      exact (of_decide_eq_true (List.mem_filter.mp hr).2) heq
    · have hsub : (((dedupClauseVars ls).filter fun r => decide (r.1 ≠ a.1)).map Prod.fst).Sublist
          ((dedupClauseVars ls).map Prod.fst) := (List.filter_sublist).map Prod.fst
      exact hsub.nodup ih

private theorem length_dedupClauseVars_le (c : Clause ℕ) :
    (dedupClauseVars c).length ≤ c.length := by
  induction c with
  | nil => exact le_rfl
  | cons a ls ih =>
    simp only [dedupClauseVars, List.length_cons]
    exact Nat.succ_le_succ (List.length_filter_le _ _ |>.trans ih)

private theorem dedupClauseVars_ne_nil {c : Clause ℕ} (hc : c ≠ []) :
    dedupClauseVars c ≠ [] := by
  cases c with
  | nil => contradiction
  | cons _ _ => exact List.cons_ne_nil _ _

private theorem eval_dedupClauseVars {c : Clause ℕ} (hnt : isTautClause c = false)
    (σ : ℕ → Bool) : (dedupClauseVars c).eval σ = c.eval σ := by
  apply Bool.eq_iff_iff.mpr
  rw [Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
  refine ⟨fun ⟨l, hl, hs⟩ => ⟨l, mem_dedupClauseVars_sub hl, hs⟩, fun ⟨l, hl, hs⟩ => ?_⟩
  obtain ⟨r, hr, hreq⟩ := var_mem_dedupClauseVars hl
  have hpol : r.2 = l.2 := by
    by_contra hne
    have hnot : r.2 = !l.2 := by
      rcases hr2 : r.2 <;> rcases hl2 : l.2
      · exact (hne (hr2.trans hl2.symm)).elim
      · rfl
      · rfl
      · exact (hne (hr2.trans hl2.symm)).elim
    have ht : isTautClause c = true :=
      (isTautClause_eq_true_iff c).mpr ⟨r, mem_dedupClauseVars_sub hr, l, hl, hreq, hnot⟩
    rw [hnt] at ht; cases ht
  exact ⟨r, hr, by rw [hreq, hpol, hs]⟩

/-- Eight strict 3-literal clauses over `base, base + 1, base + 2, base + 3` whose conjunction is
satisfied iff `σ base = false ∧ σ (base + 1) = false`. -/
private def lockFalseClauses (base : ℕ) : CNF ℕ :=
  [[(base, false), (base + 1, false), (base + 2, false)],
   [(base, false), (base + 1, false), (base + 2, true)],
   [(base, false), (base + 1, true), (base + 2, false)],
   [(base, false), (base + 1, true), (base + 2, true)],
   [(base + 1, false), (base + 2, false), (base + 3, false)],
   [(base + 1, false), (base + 2, false), (base + 3, true)],
   [(base + 1, false), (base + 2, true), (base + 3, false)],
   [(base + 1, false), (base + 2, true), (base + 3, true)]]

private theorem eval_lockFalseClauses (base : ℕ) (σ : ℕ → Bool) :
    (lockFalseClauses base).eval σ = true ↔ σ base = false ∧ σ (base + 1) = false := by
  simp only [lockFalseClauses, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
    Literal.eval_mk, Bool.or_false, Bool.and_true]
  cases σ base <;> cases σ (base + 1) <;> cases σ (base + 2) <;> cases σ (base + 3) <;> decide

private theorem strict_lockFalseClauses (base : ℕ) :
    ∀ c ∈ lockFalseClauses base,
      c.length = 3 ∧ (c.map Prod.fst).Nodup ∧ ∀ l ∈ c, l.1 < base + 4 := by
  have h3 : ∀ {u v w : ℕ} {p q r : Bool}, u < v → v < w → w < base + 4 →
      ([(u, p), (v, q), (w, r)] : Clause ℕ).length = 3 ∧
        (([(u, p), (v, q), (w, r)] : Clause ℕ).map Prod.fst).Nodup ∧
        ∀ l ∈ ([(u, p), (v, q), (w, r)] : Clause ℕ), l.1 < base + 4 := by
    intro u v w p q r huv hvw hwb
    refine ⟨rfl, ?_, fun l hl => ?_⟩
    · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> omega
  intro c hc
  simp only [lockFalseClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact h3 (by omega) (by omega) (by omega)

/-- Pads a deduplicated clause of length `1..3` over `< base` into an exact length-`3`
distinct-variable clause using false-locked variables `base` and `base + 1`. -/
private def padStrictClause (base : ℕ) (c : Clause ℕ) : Clause ℕ :=
  match c with
  | [l₁] => [l₁, (base, true), (base + 1, true)]
  | [l₁, l₂] => [l₁, l₂, (base, true)]
  | l₁ :: l₂ :: l₃ :: _ => [l₁, l₂, l₃]
  | [] => [(base, true), (base + 1, true), (base + 2, false)]

/-- Fixed strict negative witness: `a = 0`, `b = 4`, and the `8` false-locking clauses (satisfiable
by `μ = fun _ => false`, so `Holds` is false). -/
private def strictNoInstance : Sigma2ThreeCNF :=
  ⟨0, 4, lockFalseClauses 0⟩

/-- Fixed strict positive witness: `a = 0`, `b = 4`, and `10` clauses forcing `y₀ = false` and
`y₀ = true` simultaneously (unsatisfiable, so `Holds` is true). -/
private def strictYesInstance : Sigma2ThreeCNF :=
  ⟨0, 4, lockFalseClauses 0 ++ [[(0, true), (1, true), (2, false)],
    [(0, true), (1, true), (2, true)]]⟩

private theorem strictYesInstance_mem : strictYesInstance ∈ strictSigma2ThreeCNF := by
  refine ⟨by decide, by decide, by decide, fun c hc => ?_, ⟨fun _ => false, fun ⟨μ, hev⟩ => ?_⟩⟩
  · rcases List.mem_append.mp hc with h₁ | h₂
    · exact strict_lockFalseClauses 0 c h₁
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h₂
      rcases h₂ with rfl | rfl <;> exact ⟨rfl, by decide, fun l hl => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl <;> decide⟩
  · dsimp only [strictYesInstance] at hev
    rw [CNF.eval_append, Bool.and_eq_true, eval_lockFalseClauses] at hev
    obtain ⟨⟨h0, h1⟩, hrest⟩ := hev
    simp only [CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil, Literal.eval_mk,
      h0, h1, Bool.or_false, Bool.and_true] at hrest
    cases sigma2Assign (fun _ : Fin 0 => false) μ 2 <;> simp at hrest

private theorem strictNoInstance_not_mem : strictNoInstance ∉ strictSigma2ThreeCNF := fun h => by
  obtain ⟨_, hno⟩ := h.2.2.2.2
  exact hno ⟨fun _ => false, (eval_lockFalseClauses 0 _).mpr ⟨rfl, rfl⟩⟩

/-- Executable lookup of the first index of `v` in `vs` (`0` if absent). -/
private def findIdxNat (vs : List ℕ) (v : ℕ) : ℕ :=
  match (vs.zipIdx.filter fun p => decide (p.1 = v)).head? with
  | some p => p.2
  | none => 0

private theorem findIdxNat_eq_idxOf : ∀ (vs : List ℕ) (v : ℕ), v ∈ vs →
    findIdxNat vs v = vs.idxOf v := by
  have haux : ∀ (vs : List ℕ) (k v : ℕ), v ∈ vs →
      (match ((vs.zipIdx k).filter fun p => decide (p.1 = v)).head? with
        | some p => p.2 | none => 0) = k + vs.idxOf v := by
    intro vs
    induction vs with
    | nil => intro _ _ h; cases h
    | cons a vs ih =>
      intro k v hv
      simp only [List.zipIdx_cons, List.filter_cons]
      by_cases hav : a = v
      · subst hav
        simp only [decide_true, ↓reduceIte, List.head?_cons, List.idxOf_cons_self, add_zero]
      · have hmem : v ∈ vs := (List.mem_cons.mp hv).resolve_left (Ne.symm hav)
        simp only [decide_eq_false hav, Bool.false_eq_true, ↓reduceIte, ih (k + 1) v hmem,
          List.idxOf_cons_ne vs hav]
        exact Nat.add_right_comm k 1 (vs.idxOf v)
  intro vs v hv
  simpa only [findIdxNat, zero_add] using haux vs 0 v hv

/-- Compresses variable indices of a clause using active variable lists `ev` and `iv`. -/
private def compressClause (numExist : ℕ) (ev iv : List ℕ) (c : Clause ℕ) : Clause ℕ :=
  c.map fun l =>
    if l.1 < numExist then (findIdxNat ev l.1, l.2)
    else (ev.length + findIdxNat iv l.1, l.2)

/-- Polynomial-time normalization converting any `x : Sigma2ThreeCNF` into a strict instance with
`toStrictSigma2ThreeCNF x ∈ strictSigma2ThreeCNF ↔ x ∈ sigma2ThreeCNF`. -/
@[nolint defsWithUnderscore]
def toStrictSigma2ThreeCNF (x : Sigma2ThreeCNF) : Sigma2ThreeCNF :=
  if !x.isBoundedBool then strictNoInstance
  else if x.matrix.any List.isEmpty then strictYesInstance
  else
    let nt := x.matrix.filter fun c => !isTautClause c
    let x₀ : Sigma2ThreeCNF := ⟨x.numExist, x.numInner, nt⟩
    let ev := activeExistVars x₀
    let iv := activeInnerVars x₀
    let a := ev.length
    let b := iv.length
    let base := a + b
    let kept := nt.map fun c =>
      padStrictClause base (dedupClauseVars (compressClause x.numExist ev iv c))
    ⟨a, b + 4, lockFalseClauses base ++ kept⟩

private theorem padStrictClause_strict {base : ℕ} {c : Clause ℕ} (hne : c ≠ [])
    (hlen : c.length ≤ 3) (hnd : (c.map Prod.fst).Nodup) (hlt : ∀ l ∈ c, l.1 < base) :
    (padStrictClause base c).length = 3 ∧
      ((padStrictClause base c).map Prod.fst).Nodup ∧
      ∀ l ∈ padStrictClause base c, l.1 < base + 4 := by
  match c with
  | [] => contradiction
  | [l₁] =>
    have h₁ : l₁.1 < base := hlt l₁ List.mem_cons_self
    refine ⟨rfl, ?_, fun l hl => ?_⟩
    · simp only [padStrictClause, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      omega
    · simp only [padStrictClause, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> omega
  | [l₁, l₂] =>
    have h₁ : l₁.1 < base := hlt l₁ List.mem_cons_self
    have h₂ : l₂.1 < base := hlt l₂ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton] at hnd
    refine ⟨rfl, ?_, fun l hl => ?_⟩
    · simp only [padStrictClause, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨hnd.1, by omega⟩, by omega⟩
    · simp only [padStrictClause, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> omega
  | [_, _, _] => exact ⟨rfl, hnd, fun l hl => (hlt l hl).trans (by omega)⟩
  | _ :: _ :: _ :: _ :: _ => simp only [List.length_cons] at hlen; omega

private theorem eval_padStrictClause {base : ℕ} {c : Clause ℕ} (hne : c ≠ [])
    (hlen : c.length ≤ 3) {σ : ℕ → Bool} (h0 : σ base = false) (h1 : σ (base + 1) = false) :
    (padStrictClause base c).eval σ = c.eval σ := by
  match c with
  | [] => contradiction
  | [l₁] =>
    simp only [padStrictClause, Clause.eval_cons, Clause.eval_nil, Literal.eval_mk, h0, h1]
    cases Literal.eval σ l₁ <;> rfl
  | [l₁, l₂] =>
    simp only [padStrictClause, Clause.eval_cons, Clause.eval_nil, Literal.eval_mk, h0]
    cases Literal.eval σ l₁ <;> cases Literal.eval σ l₂ <;> rfl
  | [_, _, _] => rfl
  | _ :: _ :: _ :: _ :: _ => simp only [List.length_cons] at hlen; omega

private theorem compressClause_inj {x₀ : Sigma2ThreeCNF} (hb : x₀.IsBoundedThreeCNF)
    {c : Clause ℕ} (hc : c ∈ x₀.matrix) {l₁ l₂ : Literal ℕ} (h₁ : l₁ ∈ c) (h₂ : l₂ ∈ c)
    (heq : (if l₁.1 < x₀.numExist then findIdxNat (activeExistVars x₀) l₁.1
        else (activeExistVars x₀).length + findIdxNat (activeInnerVars x₀) l₁.1) =
      (if l₂.1 < x₀.numExist then findIdxNat (activeExistVars x₀) l₂.1
        else (activeExistVars x₀).length + findIdxNat (activeInnerVars x₀) l₂.1)) :
    l₁.1 = l₂.1 := by
  have hv₁ : l₁.1 ∈ x₀.matrix.vars := List.mem_map.mpr ⟨l₁, List.mem_flatten.mpr ⟨c, hc, h₁⟩, rfl⟩
  have hv₂ : l₂.1 ∈ x₀.matrix.vars := List.mem_map.mpr ⟨l₂, List.mem_flatten.mpr ⟨c, hc, h₂⟩, rfl⟩
  have hb₁ := (hb c hc).2 l₁ h₁
  have hb₂ := (hb c hc).2 l₂ h₂
  by_cases ha₁ : l₁.1 < x₀.numExist <;> by_cases ha₂ : l₂.1 < x₀.numExist
  · have hm₁ : l₁.1 ∈ activeExistVars x₀ := mem_activeExistVars.mpr ⟨hv₁, ha₁⟩
    have hm₂ : l₂.1 ∈ activeExistVars x₀ := mem_activeExistVars.mpr ⟨hv₂, ha₂⟩
    simp only [ha₁, ha₂, ↓reduceIte, findIdxNat_eq_idxOf _ _ hm₁,
      findIdxNat_eq_idxOf _ _ hm₂] at heq
    exact (List.idxOf_inj hm₁).mp heq
  · have hm₁ : l₁.1 ∈ activeExistVars x₀ := mem_activeExistVars.mpr ⟨hv₁, ha₁⟩
    simp only [ha₁, ha₂, ↓reduceIte, findIdxNat_eq_idxOf _ _ hm₁] at heq
    have := List.idxOf_lt_length_of_mem hm₁; omega
  · have hm₂ : l₂.1 ∈ activeExistVars x₀ := mem_activeExistVars.mpr ⟨hv₂, ha₂⟩
    simp only [ha₁, ha₂, ↓reduceIte, findIdxNat_eq_idxOf _ _ hm₂] at heq
    have := List.idxOf_lt_length_of_mem hm₂; omega
  · have hm₁ : l₁.1 ∈ activeInnerVars x₀ :=
      mem_activeInnerVars.mpr ⟨hv₁, Nat.le_of_not_lt ha₁, hb₁⟩
    have hm₂ : l₂.1 ∈ activeInnerVars x₀ :=
      mem_activeInnerVars.mpr ⟨hv₂, Nat.le_of_not_lt ha₂, hb₂⟩
    simp only [ha₁, ha₂, ↓reduceIte, findIdxNat_eq_idxOf _ _ hm₁,
      findIdxNat_eq_idxOf _ _ hm₂] at heq
    exact (List.idxOf_inj hm₁).mp (by omega)

/-- Strict normalization preserves membership: `toStrictSigma2ThreeCNF x ∈ strictSigma2ThreeCNF`
iff `x ∈ sigma2ThreeCNF`. -/
theorem toStrictSigma2ThreeCNF_mem_iff (x : Sigma2ThreeCNF) :
    toStrictSigma2ThreeCNF x ∈ strictSigma2ThreeCNF ↔ x ∈ sigma2ThreeCNF := by
  unfold toStrictSigma2ThreeCNF
  by_cases hbBool : x.isBoundedBool = true
  · have hb : x.IsBoundedThreeCNF := (Sigma2ThreeCNF.isBoundedBool_eq_true_iff x).mp hbBool
    simp only [hbBool, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hemp : (x.matrix.any List.isEmpty) = true
    · simp only [hemp, ↓reduceIte, strictYesInstance_mem, sigma2ThreeCNF, Set.mem_ofPred_eq,
        hb, true_and, true_iff]
      obtain ⟨c, hc, hce⟩ := List.any_eq_true.mp hemp
      obtain rfl : c = [] := List.isEmpty_iff.mp hce
      refine ⟨fun _ => false, fun ⟨μ, hev⟩ => ?_⟩
      have hceval := (CNF.eval_eq_true_iff _ _).mp hev [] hc
      simp at hceval
    · have hempF : (x.matrix.any List.isEmpty) = false := Bool.eq_false_iff.mpr hemp
      simp only [hempF, Bool.false_eq_true, ↓reduceIte]
      have hne_all : ∀ c ∈ x.matrix, c ≠ [] := fun c hc hnil => by
        subst hnil
        exact hemp (List.any_eq_true.mpr ⟨[], hc, rfl⟩)
      let nt : CNF ℕ := x.matrix.filter fun c => !isTautClause c
      let x₀ : Sigma2ThreeCNF := ⟨x.numExist, x.numInner, nt⟩
      have hb₀ : x₀.IsBoundedThreeCNF := fun c hc => hb c (List.mem_filter.mp hc).1
      let ev := activeExistVars x₀
      let iv := activeInnerVars x₀
      let a := ev.length
      let b := iv.length
      let base := a + b
      let kept : CNF ℕ := nt.map fun c =>
        padStrictClause base (dedupClauseVars (compressClause x.numExist ev iv c))
      have hvars_le : nt.vars.length ≤ 3 * nt.length :=
        CNF.length_vars_le_mul_length fun c hc => (hb₀ c hc).1
      have ha_vars : a ≤ nt.vars.length := by
        dsimp only [a, ev, activeExistVars]
        rw [length_selectDistinct_replicate]
        exact (List.toFinset_card_le _).trans (List.length_filter_le _ _)
      have hb_vars : b ≤ nt.vars.length := by
        dsimp only [b, iv, activeInnerVars]
        rw [length_selectDistinct_replicate]
        exact (List.toFinset_card_le _).trans (List.length_filter_le _ _)
      have htot_len : (lockFalseClauses base ++ kept).length = 8 + nt.length := by
        simp only [List.length_append, List.length_map, kept]
        rfl
      have hgt6 : 6 < (lockFalseClauses base ++ kept).length := by omega
      have ha_le : a ≤ 3 * (lockFalseClauses base ++ kept).length := by omega
      have hb_le : b + 4 ≤ 3 * (lockFalseClauses base ++ kept).length := by omega
      have hcomp_props : ∀ c ∈ nt,
          let cc := compressClause x.numExist ev iv c
          cc ≠ [] ∧ cc.length ≤ 3 ∧ isTautClause cc = false ∧ ∀ l ∈ cc, l.1 < base := by
        intro c hc
        obtain ⟨hcm, hntc⟩ := List.mem_filter.mp hc
        have hnt_false : isTautClause c = false := by simpa using hntc
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro hnil
          exact hne_all c hcm (List.map_eq_nil_iff.mp hnil)
        · simpa only [compressClause, List.length_map] using (hb c hcm).1
        · rw [Bool.eq_false_iff]
          intro ht
          obtain ⟨r₁, hr₁, r₂, hr₂, hreq, hpol⟩ := (isTautClause_eq_true_iff _).mp ht
          obtain ⟨l₁, hl₁, rfl⟩ := List.mem_map.mp hr₁
          obtain ⟨l₂, hl₂, rfl⟩ := List.mem_map.mp hr₂
          have hfst_eq : (if l₁.1 < x.numExist then (findIdxNat ev l₁.1, l₁.2)
              else (ev.length + findIdxNat iv l₁.1, l₁.2)).1 =
              (if l₂.1 < x.numExist then (findIdxNat ev l₂.1, l₂.2)
              else (ev.length + findIdxNat iv l₂.1, l₂.2)).1 := hreq
          have hpol_eq : l₁.2 = !l₂.2 := by
            by_cases h1 : l₁.1 < x.numExist <;> by_cases h2 : l₂.1 < x.numExist <;>
              simp only [h1, h2, ↓reduceIte] at hpol <;> exact hpol
          have hveq : l₁.1 = l₂.1 := compressClause_inj (x₀ := x₀) hb₀ hc hl₁ hl₂ (by
            change (if l₁.1 < x.numExist then findIdxNat ev l₁.1
                else ev.length + findIdxNat iv l₁.1) =
              (if l₂.1 < x.numExist then findIdxNat ev l₂.1
                else ev.length + findIdxNat iv l₂.1)
            by_cases h1 : l₁.1 < x.numExist <;> by_cases h2 : l₂.1 < x.numExist <;>
              simp only [h1, h2, ↓reduceIte] at hfst_eq ⊢ <;> exact hfst_eq)
          have htc : isTautClause c = true :=
            (isTautClause_eq_true_iff c).mpr ⟨l₁, hl₁, l₂, hl₂, hveq, hpol_eq⟩
          rw [hnt_false] at htc; cases htc
        · intro r hr
          obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
          have hv : l.1 ∈ nt.vars := List.mem_map.mpr ⟨l, List.mem_flatten.mpr ⟨c, hc, hl⟩, rfl⟩
          by_cases h1 : l.1 < x.numExist
          · have hm : l.1 ∈ ev := mem_activeExistVars.mpr ⟨hv, h1⟩
            simp only [h1, ↓reduceIte, findIdxNat_eq_idxOf _ _ hm]
            have := List.idxOf_lt_length_of_mem hm; omega
          · have hm : l.1 ∈ iv :=
              mem_activeInnerVars.mpr ⟨hv, Nat.le_of_not_lt h1, (hb c hcm).2 l hl⟩
            simp only [h1, ↓reduceIte, findIdxNat_eq_idxOf _ _ hm]
            have := List.idxOf_lt_length_of_mem hm; omega
      have hstrict : Sigma2ThreeCNF.IsStrictThreeCNF ⟨a, b + 4, lockFalseClauses base ++ kept⟩ := by
        intro cl hcl
        have hsum : a + (b + 4) = base + 4 := by omega
        rw [hsum]
        rcases List.mem_append.mp hcl with hlk | hkp
        · exact strict_lockFalseClauses base cl hlk
        · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hkp
          obtain ⟨hne_cc, hlen_cc, _, hlt_cc⟩ := hcomp_props c hc
          exact padStrictClause_strict (dedupClauseVars_ne_nil hne_cc)
            ((length_dedupClauseVars_le _).trans hlen_cc) (nodup_dedupClauseVars _)
            fun l hl => hlt_cc l (mem_dedupClauseVars_sub hl)
      change (⟨a, b + 4, lockFalseClauses base ++ kept⟩ : Sigma2ThreeCNF) ∈ strictSigma2ThreeCNF ↔
        x ∈ sigma2ThreeCNF
      simp only [strictSigma2ThreeCNF, sigma2ThreeCNF, Set.mem_ofPred_eq, hgt6, ha_le, hb_le,
        hstrict, hb, true_and]
      have hnt_eval : ∀ σ : ℕ → Bool, nt.eval σ = x.matrix.eval σ := fun σ => by
        apply Bool.eq_iff_iff.mpr
        rw [CNF.eval_eq_true_iff, CNF.eval_eq_true_iff]
        refine ⟨fun h c hc => ?_, fun h c hc => h c (List.mem_filter.mp hc).1⟩
        cases ht : isTautClause c
        · exact h c (List.mem_filter.mpr ⟨hc, by simp [ht]⟩)
        · exact eval_eq_true_of_isTautClause ht σ
      have hcomp_eval : ∀ (ν' : Fin a → Bool) (μ' : Fin (b + 4) → Bool)
          (ν : Fin x.numExist → Bool) (μ : Fin x.numInner → Bool),
          (∀ (i : ℕ) (hi : i < a), ∃ hlt : ev[i] < x.numExist, ν ⟨ev[i], hlt⟩ = ν' ⟨i, hi⟩) →
          (∀ (j : ℕ) (hj : j < b), ∃ hge : x.numExist ≤ iv[j],
            ∃ hlt : iv[j] - x.numExist < x.numInner,
              μ ⟨iv[j] - x.numExist, hlt⟩ = μ' ⟨j, by omega⟩) →
          μ' ⟨b, by omega⟩ = false → μ' ⟨b + 1, by omega⟩ = false →
          kept.eval (sigma2Assign ν' μ') = nt.eval (sigma2Assign ν μ) := by
        intro ν' μ' ν μ hν hμ hμ0 hμ1
        have h0 : sigma2Assign ν' μ' base = false := by
          simpa only [base] using (sigma2Assign_add ν' μ' ⟨b, by omega⟩).trans hμ0
        have h1 : sigma2Assign ν' μ' (base + 1) = false := by
          have : base + 1 = a + (b + 1) := by omega
          rw [this]; exact (sigma2Assign_add ν' μ' ⟨b + 1, by omega⟩).trans hμ1
        apply Bool.eq_iff_iff.mpr
        simp only [kept, CNF.eval_eq_true_iff, List.mem_map, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂]
        refine forall₂_congr fun c hc => ?_
        obtain ⟨hne_cc, hlen_cc, hnt_cc, _⟩ := hcomp_props c hc
        rw [eval_padStrictClause (dedupClauseVars_ne_nil hne_cc)
            ((length_dedupClauseVars_le _).trans hlen_cc) h0 h1,
          eval_dedupClauseVars hnt_cc, Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
        simp only [compressClause, List.mem_map]
        have hlit_eq : ∀ l ∈ c,
            sigma2Assign ν' μ'
              (if l.1 < x.numExist then findIdxNat ev l.1 else a + findIdxNat iv l.1) =
              sigma2Assign ν μ l.1 := by
          intro l hl
          have hv : l.1 ∈ nt.vars := List.mem_map.mpr ⟨l, List.mem_flatten.mpr ⟨c, hc, hl⟩, rfl⟩
          by_cases hlt : l.1 < x.numExist
          · have hm : l.1 ∈ ev := mem_activeExistVars.mpr ⟨hv, hlt⟩
            have hidx := List.idxOf_lt_length_of_mem hm
            simp only [hlt, ↓reduceIte, findIdxNat_eq_idxOf _ _ hm,
              sigma2Assign_of_lt ν' μ' ⟨ev.idxOf l.1, hidx⟩,
              sigma2Assign_of_lt ν μ ⟨l.1, hlt⟩]
            obtain ⟨hlt', heq⟩ := hν (ev.idxOf l.1) hidx
            simp only [List.getElem_idxOf] at hlt' heq
            exact heq.symm
          · have hlt2 : l.1 < x.numExist + x.numInner := (hb₀ c hc).2 l hl
            have hm : l.1 ∈ iv := mem_activeInnerVars.mpr ⟨hv, Nat.le_of_not_lt hlt, hlt2⟩
            have hidx := List.idxOf_lt_length_of_mem hm
            simp only [hlt, ↓reduceIte, findIdxNat_eq_idxOf _ _ hm,
              sigma2Assign_add ν' μ' ⟨iv.idxOf l.1, by omega⟩]
            simp only [sigma2Assign, hlt, hlt2, ↓reduceDIte]
            obtain ⟨_, hlt', heq⟩ := hμ (iv.idxOf l.1) hidx
            simp only [List.getElem_idxOf] at hlt' heq
            exact heq.symm
        constructor
        · rintro ⟨_, ⟨l, hl, rfl⟩, hs⟩
          refine ⟨l, hl, ?_⟩
          rw [← hlit_eq l hl]
          by_cases hlt : l.1 < x.numExist <;> simp only [hlt, ↓reduceIte] at hs ⊢ <;> exact hs
        · rintro ⟨l, hl, hs⟩
          refine ⟨_, ⟨l, hl, rfl⟩, ?_⟩
          have heq := (hlit_eq l hl).trans hs
          by_cases hlt : l.1 < x.numExist <;> simp only [hlt, ↓reduceIte] at heq ⊢ <;> exact heq
      constructor
      · rintro ⟨ν', hno'⟩
        let ν : Fin x.numExist → Bool := fun v =>
          if hv : v.1 ∈ ev then ν' ⟨ev.idxOf v.1, List.idxOf_lt_length_of_mem hv⟩ else false
        refine ⟨ν, fun ⟨μ, hev⟩ => hno' ?_⟩
        let μ' : Fin (b + 4) → Bool := fun j =>
          if hj : j.1 < b then
            let v := iv[j.1]'hj
            if hlt : v - x.numExist < x.numInner then μ ⟨v - x.numExist, hlt⟩ else false
          else false
        refine ⟨μ', ?_⟩
        rw [CNF.eval_append, Bool.and_eq_true, eval_lockFalseClauses]
        have hμ0 : μ' ⟨b, by omega⟩ = false := by simp only [μ', lt_irrefl, ↓reduceDIte]
        have hμ1 : μ' ⟨b + 1, by omega⟩ = false := by
          have : ¬ b + 1 < b := by omega
          simp only [μ', this, ↓reduceDIte]
        have h0 : sigma2Assign ν' μ' base = false :=
          (sigma2Assign_add ν' μ' ⟨b, by omega⟩).trans hμ0
        have h1 : sigma2Assign ν' μ' (base + 1) = false := by
          have : base + 1 = a + (b + 1) := by omega
          rw [this]; exact (sigma2Assign_add ν' μ' ⟨b + 1, by omega⟩).trans hμ1
        refine ⟨⟨h0, h1⟩, ?_⟩
        rw [hcomp_eval ν' μ' ν μ _ _ hμ0 hμ1, hnt_eval, hev]
        · intro i hi
          have hmem : ev[i] ∈ ev := List.getElem_mem hi
          refine ⟨(mem_activeExistVars.mp hmem).2, ?_⟩
          simp only [ν, hmem, ↓reduceDIte]
          congr 1; exact Fin.ext (List.Nodup.idxOf_getElem (nodup_activeExistVars x₀) i hi)
        · intro j hj
          obtain ⟨_, hge, hlt2⟩ := mem_activeInnerVars.mp (List.getElem_mem hj)
          change x.numExist ≤ iv[j] at hge
          change iv[j] < x.numExist + x.numInner at hlt2
          have hlt : iv[j] - x.numExist < x.numInner := by omega
          refine ⟨hge, hlt, ?_⟩
          simp only [μ', hj, hlt, ↓reduceDIte]
      · rintro ⟨ν, hno⟩
        let ν' : Fin a → Bool := fun i => ν ⟨ev[i.1]'i.2,
          (mem_activeExistVars.mp (List.getElem_mem i.2)).2⟩
        refine ⟨ν', fun ⟨(μ' : Fin (b + 4) → Bool), hev'⟩ => hno ?_⟩
        rw [CNF.eval_append, Bool.and_eq_true, eval_lockFalseClauses] at hev'
        obtain ⟨⟨h0, h1⟩, hkept⟩ := hev'
        have hμ0 : μ' ⟨b, by omega⟩ = false := (sigma2Assign_add ν' μ' ⟨b, by omega⟩).symm.trans h0
        have hμ1 : μ' ⟨b + 1, by omega⟩ = false := by
          rw [← sigma2Assign_add ν' μ' ⟨b + 1, by omega⟩, show a + (b + 1) = base + 1 by omega]
          exact h1
        let μ : Fin x.numInner → Bool := fun w =>
          if hw : x.numExist + w.1 ∈ iv then
            μ' ⟨iv.idxOf (x.numExist + w.1), (List.idxOf_lt_length_of_mem hw).trans (by omega)⟩
          else false
        refine ⟨μ, ?_⟩
        rw [← hnt_eval, ← hcomp_eval ν' μ' ν μ _ _ hμ0 hμ1]
        · exact hkept
        · intro i hi
          exact ⟨(mem_activeExistVars.mp (List.getElem_mem hi)).2, rfl⟩
        · intro j hj
          have hmem : iv[j] ∈ iv := List.getElem_mem hj
          obtain ⟨_, hge, hlt2⟩ := mem_activeInnerVars.mp hmem
          change x.numExist ≤ iv[j] at hge
          change iv[j] < x.numExist + x.numInner at hlt2
          have hlt : iv[j] - x.numExist < x.numInner := by omega
          have hsum : x.numExist + (iv[j] - x.numExist) = iv[j] := by omega
          refine ⟨hge, hlt, ?_⟩
          simp only [μ, hsum, hmem, ↓reduceDIte]
          congr 1; exact Fin.ext (List.Nodup.idxOf_getElem (nodup_activeInnerVars x₀) j hj)
  · have hbFalse : x.isBoundedBool = false := Bool.eq_false_iff.mpr hbBool
    have hnb : ¬ x.IsBoundedThreeCNF := fun h =>
      hbBool ((Sigma2ThreeCNF.isBoundedBool_eq_true_iff x).mpr h)
    simp only [hbFalse, Bool.not_false, ↓reduceIte, strictNoInstance_not_mem, sigma2ThreeCNF,
      Set.mem_ofPred_eq, hnb, false_and]

@[local fun_prop]
private theorem computableInPolyTime_findIdxNat {γ : Type} {encIn : γ ↪ List Bool}
    {vs : γ → List ℕ} {v : γ → ℕ}
    (hvs : ComputableInPolyTime vs encIn (encList encNat))
    (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun a => findIdxNat (vs a) (v a)) encIn encNat := by
  have hz : ComputableInPolyTime (fun a => (vs a).zipIdx) encIn
      (encList (encPair encNat encUnary)) :=
    (ComputableInPolyTime.zipIdx encNat).comp hvs
  have hflt : ComputableInPolyTime
      (fun a => (vs a).zipIdx.filter fun p => decide (p.1 = v a))
      encIn (encList (encPair encNat encUnary)) :=
    filterWithInput hz (by fun_prop)
  have hu : ComputableInPolyTime
      (fun a => ((vs a).zipIdx.filter fun p => decide (p.1 = v a)).head?.elim 0 Prod.snd)
      encIn encUnary := by polytime
  have heq : (fun a => findIdxNat (vs a) (v a)) =
      fun a => ((vs a).zipIdx.filter fun p => decide (p.1 = v a)).head?.elim 0 Prod.snd := by
    funext a; simp only [findIdxNat]; cases List.head? _ <;> rfl
  rw [heq]
  exact ComputableInPolyTime.unary_to_binary.comp hu

/-- `dedupClauseVars` on clauses of length `≤ 3`, unfolded for polynomial-time certification. -/
private def dedupClause3 (c : Clause ℕ) : Clause ℕ :=
  let l₀ := c.getD 0 (0, false); let l₁ := c.getD 1 (0, false); let l₂ := c.getD 2 (0, false)
  if c.length = 0 then []
  else if c.length = 1 then [l₀]
  else if c.length = 2 then if l₁.1 = l₀.1 then [l₀] else [l₀, l₁]
  else l₀ :: ((if l₁.1 = l₀.1 then [] else [l₁]) ++
    (if decide (l₂.1 = l₁.1) || decide (l₂.1 = l₀.1) then [] else [l₂]))

private theorem dedupClauseVars_eq_dedupClause3 {c : Clause ℕ} (hlen : c.length ≤ 3) :
    dedupClauseVars c = dedupClause3 c := by
  match c with
  | [] | [_] => rfl
  | [l₀, l₁] =>
    simp only [dedupClauseVars, dedupClause3, List.length_cons, List.length_nil,
      List.getD_cons_zero, List.getD_cons_succ, List.filter_cons, List.filter_nil]
    by_cases h10 : l₁.1 = l₀.1 <;> simp [h10]
  | [l₀, l₁, l₂] =>
    simp only [dedupClauseVars, dedupClause3, List.length_cons, List.length_nil,
      List.getD_cons_zero, List.getD_cons_succ, List.filter_cons, List.filter_nil]
    by_cases h21 : l₂.1 = l₁.1 <;> by_cases h20 : l₂.1 = l₀.1 <;> by_cases h10 : l₁.1 = l₀.1 <;>
      simp [h21, h20, h10]
  | _ :: _ :: _ :: _ :: _ => simp only [List.length_cons] at hlen; omega

/-- `toStrictSigma2ThreeCNF` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_toStrictSigma2ThreeCNF :
    ComputableInPolyTime toStrictSigma2ThreeCNF encSigma2ThreeCNF encSigma2ThreeCNF := by
  have hbnd := computableInPolyTime_isBoundedBool
  have hemp : ComputableInPolyTime (fun x : Sigma2ThreeCNF => x.matrix.any List.isEmpty)
      encSigma2ThreeCNF encBool := by
    have heq : (List.isEmpty : Clause ℕ → Bool) = fun c => decide (c.length = 0) := by
      funext c; cases c <;> rfl
    simp_rw [heq]; fun_prop
  have htaut : ComputableInPolyTime isTautClause (encList (encPair encNat encBool)) encBool := by
    unfold isTautClause
    exact anyWithInput id' (anyWithInput (fst _ _) (by fun_prop))
  let nt : Sigma2ThreeCNF → CNF ℕ := fun x => x.matrix.filter fun c => !isTautClause c
  have hnt : ComputableInPolyTime nt encSigma2ThreeCNF encCNF := by
    dsimp only [nt]; fun_prop
  let x₀ : Sigma2ThreeCNF → Sigma2ThreeCNF := fun x => ⟨x.numExist, x.numInner, nt x⟩
  have hx₀ : ComputableInPolyTime x₀ encSigma2ThreeCNF encSigma2ThreeCNF := by
    dsimp only [x₀]; fun_prop
  let ev : Sigma2ThreeCNF → List ℕ := fun x => activeExistVars (x₀ x)
  let iv : Sigma2ThreeCNF → List ℕ := fun x => activeInnerVars (x₀ x)
  have hev : ComputableInPolyTime ev encSigma2ThreeCNF (encList encNat) :=
    computableInPolyTime_activeExistVars.comp hx₀
  have hiv : ComputableInPolyTime iv encSigma2ThreeCNF (encList encNat) :=
    computableInPolyTime_activeInnerVars.comp hx₀
  have hb := ComputableInPolyTime.unary_to_binary
  have ha_nat : ComputableInPolyTime (fun x => (ev x).length) encSigma2ThreeCNF encNat :=
    hb.comp (by fun_prop)
  have hb_nat : ComputableInPolyTime (fun x => (iv x).length) encSigma2ThreeCNF encNat :=
    hb.comp (by fun_prop)
  let base : Sigma2ThreeCNF → ℕ := fun x => (ev x).length + (iv x).length
  have hbase : ComputableInPolyTime base encSigma2ThreeCNF encNat := by
    dsimp only [base]; fun_prop
  have hlock : ComputableInPolyTime (fun x => lockFalseClauses (base x))
      encSigma2ThreeCNF encCNF := by
    unfold lockFalseClauses; polytime
  have hlAt : ∀ i : ℕ, ComputableInPolyTime (fun c : Clause ℕ => c.getD i (0, false))
      (encList (encPair encNat encBool)) (encPair encNat encBool) := fun i => by
    simp_rw [List.getD_eq_getElem?_getD]; polytime
  have hl0 := hlAt 0; have hl1 := hlAt 1; have hl2 := hlAt 2
  have hpad : ComputableInPolyTime
      (fun q : ℕ × Clause ℕ => padStrictClause q.1 q.2)
      (encPair encNat (encList (encPair encNat encBool)))
      (encList (encPair encNat encBool)) := by
    have heq : (fun q : ℕ × Clause ℕ => padStrictClause q.1 q.2) = fun q =>
        if q.2.length = 0 then [(q.1, true), (q.1 + 1, true), (q.1 + 2, false)]
        else if q.2.length = 1 then [q.2.getD 0 (0, false), (q.1, true), (q.1 + 1, true)]
        else if q.2.length = 2 then [q.2.getD 0 (0, false), q.2.getD 1 (0, false), (q.1, true)]
        else [q.2.getD 0 (0, false), q.2.getD 1 (0, false), q.2.getD 2 (0, false)] := by
      funext ⟨bs, c⟩
      rcases c with _ | ⟨l₀, _ | ⟨l₁, _ | ⟨l₂, _⟩⟩⟩ <;> rfl
    rw [heq]; fun_prop
  have hdedup : ComputableInPolyTime dedupClause3
      (encList (encPair encNat encBool)) (encList (encPair encNat encBool)) := by
    unfold dedupClause3; fun_prop
  have hcomp : ComputableInPolyTime
      (fun q : Sigma2ThreeCNF × Clause ℕ => compressClause q.1.numExist (ev q.1) (iv q.1) q.2)
      (encPair encSigma2ThreeCNF (encList (encPair encNat encBool)))
      (encList (encPair encNat encBool)) := by
    unfold compressClause
    exact mapWithInput (snd _ _) (by fun_prop)
  have hkept : ComputableInPolyTime
      (fun x : Sigma2ThreeCNF => (nt x).map fun c =>
        padStrictClause (base x) (dedupClause3 (compressClause x.numExist (ev x) (iv x) c)))
      encSigma2ThreeCNF encCNF :=
    mapWithInput hnt (hpad.comp ((hbase.comp (fst _ _)).prod (hdedup.comp hcomp)))
  have heq : toStrictSigma2ThreeCNF = fun x : Sigma2ThreeCNF =>
      if !x.isBoundedBool then strictNoInstance
      else if x.matrix.any List.isEmpty then strictYesInstance
      else ⟨(ev x).length, (iv x).length + 4, lockFalseClauses (base x) ++
        (nt x).map fun c =>
          padStrictClause (base x) (dedupClause3 (compressClause x.numExist (ev x) (iv x) c))⟩ := by
    funext x
    unfold toStrictSigma2ThreeCNF
    by_cases hb' : x.isBoundedBool = true
    · simp only [hb', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases he' : (x.matrix.any List.isEmpty) = true
      · simp only [he', ↓reduceIte]
      · have heF : (x.matrix.any List.isEmpty) = false := Bool.eq_false_iff.mpr he'
        simp only [heF, Bool.false_eq_true, ↓reduceIte]
        have hbx := (Sigma2ThreeCNF.isBoundedBool_eq_true_iff x).mp hb'
        congr 2
        refine List.map_congr_left fun c hc => ?_
        congr 1
        refine dedupClauseVars_eq_dedupClause3 ?_
        simpa only [compressClause, List.length_map] using (hbx c (List.mem_filter.mp hc).1).1
    · have hf : x.isBoundedBool = false := Bool.eq_false_iff.mpr hb'
      simp only [hf, Bool.not_false, ↓reduceIte]
  rw [heq]
  fun_prop

/-- `sigma2ThreeCNF` reduces in polynomial time to `strictSigma2ThreeCNF`. -/
theorem polyTimeReducible_sigma2ThreeCNF_strictSigma2ThreeCNF :
    PolyTimeReducible encSigma2ThreeCNF encSigma2ThreeCNF sigma2ThreeCNF strictSigma2ThreeCNF :=
  ⟨toStrictSigma2ThreeCNF, computableInPolyTime_toStrictSigma2ThreeCNF,
    fun x => (toStrictSigma2ThreeCNF_mem_iff x).symm⟩

/-- `strictSigma2ThreeCNF` belongs to `Σ₂ᵖ`. -/
theorem strictSigma2ThreeCNF_mem_SigmaP : strictSigma2ThreeCNF ∈ SigmaP 2 encSigma2ThreeCNF := by
  let S : Set Sigma2ThreeCNF :=
    {x | 6 < x.matrix.length ∧ x.numExist ≤ 3 * x.matrix.length ∧
      x.numInner ≤ 3 * x.matrix.length ∧ x.IsStrictThreeCNF}
  have hS_P : S ∈ P encSigma2ThreeCNF := by
    let check : Sigma2ThreeCNF → Bool := fun x =>
      decide (6 < x.matrix.length) && decide (x.numExist ≤ 3 * x.matrix.length) &&
        decide (x.numInner ≤ 3 * x.matrix.length) && x.isStrictBool
    have hlAt : ∀ i : ℕ, ComputableInPolyTime (fun c : Clause ℕ => c.getD i (0, false))
        (encList (encPair encNat encBool)) (encPair encNat encBool) := fun i => by
      simp_rw [List.getD_eq_getElem?_getD]; polytime
    have hl0 := hlAt 0; have hl1 := hlAt 1; have hl2 := hlAt 2
    have hst : ComputableInPolyTime Sigma2ThreeCNF.isStrictBool encSigma2ThreeCNF encBool := by
      unfold Sigma2ThreeCNF.isStrictBool
      refine allWithInput (by fun_prop) ?_
      have hall_l : ComputableInPolyTime
          (fun q : Sigma2ThreeCNF × Clause ℕ =>
            q.2.all fun l => decide (l.1 < q.1.numExist + q.1.numInner))
          (encPair encSigma2ThreeCNF (encList (encPair encNat encBool))) encBool :=
        allWithInput (snd _ _) (by fun_prop)
      fun_prop
    have hb := ComputableInPolyTime.unary_to_binary
    have hlen : ComputableInPolyTime (fun x : Sigma2ThreeCNF => x.matrix.length)
        encSigma2ThreeCNF encNat := hb.comp (by fun_prop)
    refine ⟨check, by dsimp only [check]; fun_prop, fun x => ?_⟩
    simp only [S, check, Set.mem_ofPred_eq, Bool.and_eq_true, decide_eq_true_eq,
      Sigma2ThreeCNF.isStrictBool_eq_true_iff, and_assoc]
  have heq : strictSigma2ThreeCNF = S ∩ sigma2ThreeCNF := by
    ext x
    simp only [strictSigma2ThreeCNF, S, sigma2ThreeCNF, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2, h3, hs, hh⟩ => ⟨⟨h1, h2, h3, hs⟩, hs.isBoundedThreeCNF, hh⟩,
      fun ⟨⟨h1, h2, h3, hs⟩, _, hh⟩ => ⟨h1, h2, h3, hs, hh⟩⟩
  rw [heq]
  exact inter_mem_SigmaP (SigmaP_mono (Nat.zero_le 2) (P_subset_SigmaP_zero hS_P))
    sigma2ThreeCNF_mem_SigmaP

/-- `strictSigma2ThreeCNF` is `Σ₂ᵖ`-hard. -/
theorem strictSigma2ThreeCNF_sigmaPHard : SigmaPHard 2 encSigma2ThreeCNF strictSigma2ThreeCNF :=
  sigma2ThreeCNF_sigmaPHard.trans polyTimeReducible_sigma2ThreeCNF_strictSigma2ThreeCNF

/-- `strictSigma2ThreeCNF` is `Σ₂ᵖ`-complete. -/
theorem strictSigma2ThreeCNF_sigmaPComplete :
    SigmaPComplete 2 encSigma2ThreeCNF strictSigma2ThreeCNF :=
  ⟨strictSigma2ThreeCNF_mem_SigmaP, strictSigma2ThreeCNF_sigmaPHard⟩

end Papers.arxiv_2504_14390
