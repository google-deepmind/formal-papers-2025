module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhash Khot, Dor Minzer, Muli Safra, "On
   Independent Sets, 2-to-2 Games and Grassmann Graphs", toc-v021a010, DOI:
   https://doi.org/10.4086/toc.2025.v021a010. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CSP
public import CslibFrontier.Logics.Propositional.CSP.Boolean
public import CslibFrontier.Logics.Propositional.CSP.UnsatVal
public import Papers.toc_v021a010.ProjectionParallelRep

import Papers.toc_v021a010.Defs
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Filter
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product.Event
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.1–3.4: The Outer PCP Game (`G_{β, q}` and `G_{β, q}^{⊗ k}`)

This module formalizes the Outer PCP two-prover one-round games of Section 3.1–3.4 of
Khot–Minzer–Safra (Theory of Computing 2025, `toc-v021a010`):

* `eqVsVarGame` (§3.1): the Equation-vs-Variable projection game on a 3-Lin instance `F`, with
  completeness `≥ 1 - F.unsatVal` and soundness `≤ 1 - (1 - s*) / 3`.
* `smoothAdviceGame` (`G_{β, q}`, §3.3): the smooth Equation-vs-Variable projection game with `q`
  random padded advice vectors.
* **Remark 3.2** (`smoothAdviceGame_pow_block_value_le`): grouping
  `m = max 1 (Nat.floor (2 ^ q / (2 * β)))` coordinates yields constant soundness
  `(G_{β, q}.pow m).value ≤ 1 - (1 - s*) / 24` via Bernoulli's inequality on the unique hard
  coordinate event and shared-randomness reduction to `eqVsVarGame`.
* **Section 3.4** (`smoothAdviceGame_pow_value_le`): applying Rao's answer-size-independent
  parallel repetition theorem for projection games (`proj_value_pow_le_of_value_le`) yields
  `(G_{β, q}.pow k).value ≤ Real.exp (- (((1 - s*) / 24) ^ 2 * ((k / m : ℕ) : ℝ) / 3200))`.

## Main definitions

* `Papers.«toc-v021a010».eqVsVarGame` (§3.1).
* `Papers.«toc-v021a010».OuterLargeQ`, `Papers.«toc-v021a010».OuterSmallQ`,
  `Papers.«toc-v021a010».smoothAdviceGame` (`G_{β, q}`, §3.3).
* `Papers.«toc-v021a010».outerBlockSize`: grouping size `m = max 1 ⌊2^q / (2 β)⌋` (Remark 3.2).

## Main results

* `Papers.«toc-v021a010».isProjectionGame_smoothAdviceGame`.
* `Papers.«toc-v021a010».eqVsVarGame_value_le` (§3.1 soundness).
* `Papers.«toc-v021a010».smoothAdviceGame_pow_completeness` (§3.4 completeness).
* `Papers.«toc-v021a010».smoothAdviceGame_pow_block_value_le` (**Remark 3.2**).
* `Papers.«toc-v021a010».smoothAdviceGame_pow_value_le` (§3.4 exponential soundness).
-/

public section

namespace Papers.toc_v021a010

open Finset Cslib.Logic.PL Cslib.PCP
open Cslib.Probability.PMF (pi uniformOfFintype uniformOfFintype_apply)
open scoped BigOperators ENNReal

/-! ### Helper: variable set and 3-variable equation evaluation -/

/-- Bernoulli `PMF` on `Bool` returning `true` with probability `β ∈ [0, 1]`. -/
@[expose] noncomputable def bernoulliPMFOuter (β : ℝ) (_hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool => if b then ENNReal.ofReal β else 1 - ENNReal.ofReal β) <| by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    exact add_tsub_cancel_of_le (ENNReal.ofReal_le_one.2 hβ1)

/-- Pointwise evaluation of `bernoulliPMFOuter`. -/
theorem bernoulliPMFOuter_apply (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (b : Bool) :
    bernoulliPMFOuter β hβ0 hβ1 b = if b then ENNReal.ofReal β else 1 - ENNReal.ofReal β := rfl

private theorem outer_pmf_filter_apply {α : Type*} (p : PMF α) (s : Set α)
    (h : ∃ a ∈ s, a ∈ p.support) (a : α) [Decidable (a ∈ s)] :
    (p.filter s h) a = if a ∈ s then p a / p.toOuterMeasure s else 0 := by
  rw [PMF.filter_apply, PMF.toOuterMeasure_apply, div_eq_mul_inv]
  by_cases ha : a ∈ s <;> simp [Set.indicator, ha]

private theorem one_sub_mul_le_pow_real {ε : ℝ} (hε : ε ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * ε ≤ (1 - ε) ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, pow_succ]
    have h1 : 0 ≤ 1 - ε := by linarith
    have hmul : (1 - (m : ℝ) * ε) * (1 - ε) ≤ (1 - ε) ^ m * (1 - ε) :=
      mul_le_mul_of_nonneg_right ih h1
    have hsq : 0 ≤ (m : ℝ) * ε ^ 2 := by positivity
    nlinarith

private theorem card_filter_fin_eq_countP {α : Type*} (p : α → Bool) (l : List α) :
    (Finset.univ.filter fun i : Fin l.length => p l[i.1] = true).card = l.countP p := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.countP_cons]
    have hsum : (Finset.univ.filter fun i : Fin (a :: t).length => p (a :: t)[i.1] = true).card =
        ∑ i : Fin (t.length + 1), if p (a :: t)[i.1] = true then 1 else 0 := by
      rw [Finset.card_filter]
      rfl
    rw [hsum, Fin.sum_univ_succ]
    have htail : (∑ i : Fin t.length, if p (a :: t)[i.succ.1] = true then 1 else 0) =
        t.countP p := by
      rw [← ih, Finset.card_filter]
      rfl
    rw [htail]
    cases hp : p a <;> simp [hp, Nat.add_comm]

/-- The finite set of variables occurring in a `3`-Lin instance `F`. -/
abbrev ThreeLinVar (F : CSP Bool ℕ) : Type := {v : ℕ // v ∈ F.vars.toFinset}

/-- Extract the `r`-th variable (`r : Fin 3`) of equation `e : Fin F.length` as a
`ThreeLinVar F`. -/
@[expose] def eqVar {F : CSP Bool ℕ} (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup)
    (e : Fin F.length) (r : Fin 3) : ThreeLinVar F :=
  have hlen : F[e.1].scope.length = 3 := (h3 F[e.1] (List.getElem_mem e.2)).1
  ⟨F[e.1].scope[r.1]'(by omega),
    List.mem_toFinset.2 (List.mem_flatMap.2 ⟨F[e.1], List.getElem_mem e.2, List.getElem_mem _⟩)⟩

/-- Underlying variable index of `eqVar h3 e r`. -/
theorem eqVar_val {F : CSP Bool ℕ} (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup)
    (e : Fin F.length) (r : Fin 3) :
    (eqVar h3 e r).1 = F[e.1].scope[r.1]'(by
      have := (h3 F[e.1] (List.getElem_mem e.2)).1; omega) :=
  rfl

/-- For each equation `e` of a 3-Lin instance with distinct scopes, `eqVar h3 e` is injective. -/
theorem eqVar_injective {F : CSP Bool ℕ}
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup) (e : Fin F.length) :
    Function.Injective (eqVar h3 e) := by
  intro r₁ r₂ h
  have hnod : F[e.1].scope.Nodup := (h3 F[e.1] (List.getElem_mem e.2)).2
  have hlen : F[e.1].scope.length = 3 := (h3 F[e.1] (List.getElem_mem e.2)).1
  have hval : F[e.1].scope[r₁.1]'(by omega) = F[e.1].scope[r₂.1]'(by omega) :=
    congrArg Subtype.val h
  have hidx : (⟨r₁.1, by omega⟩ : Fin F[e.1].scope.length) = ⟨r₂.1, by omega⟩ :=
    (List.nodup_iff_injective_getElem.1 hnod) hval
  exact Fin.ext (Fin.mk.inj hidx)

/-- Check whether a local 3-bit assignment `a : Fin 3 → Bool` satisfies equation `e` of `F`. -/
@[expose] def satisfiesEq {F : CSP Bool ℕ} (e : Fin F.length) (a : Fin 3 → Bool) : Prop :=
  CSP.paritySem F[e.1].rel [a 0, a 1, a 2] = true

private theorem satisfiesEq_of_global {F : CSP Bool ℕ}
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup)
    (σ : ℕ → Bool) (e : Fin F.length) :
    satisfiesEq e (fun r => σ (eqVar h3 e r).1) ↔
      Constraint.eval CSP.paritySem σ F[e.1] = true := by
  have hlen : F[e.1].scope.length = 3 := (h3 F[e.1] (List.getElem_mem e.2)).1
  have hscope : F[e.1].scope =
      [(eqVar h3 e 0).1, (eqVar h3 e 1).1, (eqVar h3 e 2).1] := by
    apply List.ext_getElem (by simp [hlen])
    intro j hj _
    have hj3 : j < 3 := by omega
    interval_cases j <;> rfl
  simp only [satisfiesEq, Constraint.eval, hscope, List.map_cons, List.map_nil]

/-! ### Section 3.1: Equation-vs-Variable Game -/

/-- **Section 3.1**: The Equation-vs-Variable two-prover projection game on a nonempty 3-Lin
instance `F`. The verifier picks `(e, r) ∈ Fin F.length × Fin 3` uniformly, sends `e` to Prover 1
and `eqVar h3 e r` to Prover 2, and accepts iff Prover 1 gives a satisfying 3-bit assignment `a`
for `e` agreeing with Prover 2's bit `b` at position `r`. -/
noncomputable def eqVsVarGame (F : CSP Bool ℕ) (hF : F ≠ [])
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup) :
    TwoProverGame (Fin F.length) (ThreeLinVar F) (Fin 3 → Bool) Bool where
  questions :=
    have : Nonempty (Fin F.length) := ⟨⟨0, List.length_pos_of_ne_nil hF⟩⟩
    (uniformOfFintype (Fin F.length × Fin 3)).map fun p => (p.1, eqVar h3 p.1 p.2)
  accepts e v a b := satisfiesEq e a ∧ ∃ r : Fin 3, eqVar h3 e r = v ∧ a r = b

theorem isProjectionGame_eqVsVarGame (F : CSP Bool ℕ) (hF : F ≠ [])
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup) :
    IsProjectionGame (eqVsVarGame F hF h3) := by
  intro e v a b₁ b₂ ⟨_, r₁, hr₁, hb₁⟩ ⟨_, r₂, hr₂, hb₂⟩
  have hr : r₁ = r₂ := eqVar_injective h3 e (hr₁.trans hr₂.symm)
  rw [← hb₁, ← hb₂, hr]

/-- **Section 3.1 Soundness**: If no assignment satisfies more than an `s*` fraction of equations
of `F`, then `(eqVsVarGame F hF h3).value ≤ 1 - (1 - s*) / 3`. -/
theorem eqVsVarGame_value_le {F : CSP Bool ℕ} (hF : F ≠ [])
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup) {s_star : ℝ}
    (hs : 1 - F.unsatVal CSP.paritySem ≤ s_star) :
    (eqVsVarGame F hF h3).value ≤ 1 - (1 - s_star) / 3 := by
  classical
  have : Nonempty (Fin F.length) := ⟨⟨0, List.length_pos_of_ne_nil hF⟩⟩
  obtain ⟨ha, hb, hval⟩ := (eqVsVarGame F hF h3).exists_winProb_eq_value
  rw [← hval]
  let σ : ℕ → Bool := fun v => if hv : v ∈ F.vars.toFinset then hb ⟨v, hv⟩ else false
  have hσ_eq (e : Fin F.length) (r : Fin 3) : σ (eqVar h3 e r).1 = hb (eqVar h3 e r) := by
    dsimp only [σ]; rw [dite_eq_left (eqVar h3 e r).2]
  -- Count pairs `(e, r) ∈ Fin F.length × Fin 3` where `(ha, hb)` is REJECTED!
  let accSet : Finset (Fin F.length × Fin 3) := Finset.univ.filter fun p =>
    (eqVsVarGame F hF h3).accepts p.1 (eqVar h3 p.1 p.2) (ha p.1) (hb (eqVar h3 p.1 p.2))
  let unsatEqs : Finset (Fin F.length) := Finset.univ.filter fun e =>
    !Constraint.eval CSP.paritySem σ F[e.1]
  -- Every equation `e ∈ unsatEqs` has at least one `r ∈ Fin 3` with `(e, r) ∉ accSet`!
  have hex_rej : ∀ e ∈ unsatEqs, ∃ r : Fin 3, (e, r) ∉ accSet := by
    intro e he
    by_contra hall
    push Not at hall
    have hsat0 : satisfiesEq e (ha e) := (Finset.mem_filter.1 (hall 0)).2.1
    have hagree : ∀ r : Fin 3, ha e r = σ (eqVar h3 e r).1 := by
      intro r
      obtain ⟨_, r', hr', hbr⟩ := (Finset.mem_filter.1 (hall r)).2
      have hrr' : r' = r := eqVar_injective h3 e hr'
      rw [hσ_eq, ← hbr, hrr']
    have hsat_σ : satisfiesEq e (fun r => σ (eqVar h3 e r).1) := by
      simpa only [satisfiesEq, ← hagree] using hsat0
    have hev := (satisfiesEq_of_global h3 σ e).1 hsat_σ
    have hno := (Finset.mem_filter.1 he).2
    simp [hev] at hno
  -- Hence `unsatEqs.card ≤ (Finset.univ \ accSet).card`!
  have hrej_ge : unsatEqs.card ≤ (Finset.univ \ accSet).card := by
    let f : {e // e ∈ unsatEqs} → Fin F.length × Fin 3 := fun x => (x.1, (hex_rej x.1 x.2).choose)
    have hf_inj : Function.Injective f := fun x y h => Subtype.ext (congrArg Prod.fst h)
    have hf_mem : ∀ x, f x ∈ Finset.univ \ accSet := fun x =>
      Finset.mem_sdiff.2 ⟨Finset.mem_univ _, (hex_rej x.1 x.2).choose_spec⟩
    calc unsatEqs.card = unsatEqs.attach.card := Finset.card_attach.symm
      _ = (unsatEqs.attach.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ (Finset.univ \ accSet).card :=
          Finset.card_le_card (Finset.image_subset_iff.2 fun x _ => hf_mem x)
  have hunsat_eq : unsatEqs.card = F.countP (fun c => !Constraint.eval CSP.paritySem σ c) :=
    card_filter_fin_eq_countP (fun c => !Constraint.eval CSP.paritySem σ c) F
  have hFpos : (0 : ℝ) < F.length := Nat.cast_pos.2 (List.length_pos_of_ne_nil hF)
  have hunsat_ge : (1 - s_star) * (F.length : ℝ) ≤ (unsatEqs.card : ℝ) := by
    rw [hunsat_eq]
    have hle := CSP.unsatVal_le CSP.paritySem F σ
    have h1 : 1 - s_star ≤ F.unsatVal CSP.paritySem := by linarith
    have := (le_div_iff₀ hFpos).1 (h1.trans hle)
    linarith
  have hwin_eq : (eqVsVarGame F hF h3).winProb ha hb =
      (accSet.card : ℝ) / (3 * (F.length : ℝ)) := by
    rw [TwoProverGame.winProb]
    change (((uniformOfFintype (Fin F.length × Fin 3)).map
      fun p => (p.1, eqVar h3 p.1 p.2)).toOuterMeasure
      {q | (eqVsVarGame F hF h3).accepts q.1 q.2 (ha q.1) (hb q.2)}).toReal = _
    rw [PMF.toOuterMeasure_map_apply]
    have hcard : Fintype.card (Fin F.length × Fin 3) = 3 * F.length := by
      simp [Fintype.card_prod, Nat.mul_comm]
    have hpre : (fun p : Fin F.length × Fin 3 => (p.1, eqVar h3 p.1 p.2)) ⁻¹'
        {q | (eqVsVarGame F hF h3).accepts q.1 q.2 (ha q.1) (hb q.2)} = (accSet : Set _) := by
      ext p; simp [accSet]
    rw [hpre, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      hcard]
    have hfilt : (Finset.univ.filter fun x => x ∈ (accSet : Set _)) = accSet := by ext; simp
    rw [hfilt, ← div_eq_mul_inv]
    push_cast; rfl
  rw [hwin_eq]
  have hcard_sum : accSet.card + (Finset.univ \ accSet).card = 3 * F.length := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ accSet)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this
    omega
  have hcard_r : (accSet.card : ℝ) + ((Finset.univ \ accSet).card : ℝ) = 3 * (F.length : ℝ) := by
    exact_mod_cast hcard_sum
  have hrej_r : (unsatEqs.card : ℝ) ≤ ((Finset.univ \ accSet).card : ℝ) := by
    exact_mod_cast hrej_ge
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-! ### Section 3.3: Smooth Equation-vs-Variable Game with Advice (`G_{β, q}`) -/

/-- First (larger) prover's question in `G_{β, q}`: an equation `e : Fin F.length` and `q`
advice vectors in `𝔽₂³` (padded with `0` outside the sub-question sent to Prover 2). -/
abbrev OuterLargeQ (F : CSP Bool ℕ) (q : ℕ) : Type :=
  Fin F.length × (Fin q → Fin 3 → ZMod 2)

/-- Second (smaller) prover's question in `G_{β, q}`: either the full equation with `q` advice
vectors (`Sum.inl`, prob `1 - β`) or a single variable with `q` scalar advice bits
(`Sum.inr`, prob `β`). -/
abbrev OuterSmallQ (F : CSP Bool ℕ) (q : ℕ) : Type :=
  (Fin F.length × (Fin q → Fin 3 → ZMod 2)) ⊕ (ThreeLinVar F × (Fin q → ZMod 2))

/-- Second prover's answer alphabet in `G_{β, q}`: either a 3-bit assignment (`Sum.inl`) or a
single bit (`Sum.inr`). -/
abbrev OuterSmallA : Type := (Fin 3 → Bool) ⊕ Bool

/-- Pad a scalar advice list `a : Fin q → ZMod 2` at coordinate `r : Fin 3` by zeros elsewhere. -/
@[expose] def padAdvice {q : ℕ} (r : Fin 3) (a : Fin q → ZMod 2) : Fin q → Fin 3 → ZMod 2 :=
  fun j pos => if pos = r then a j else 0

/-- Entrywise evaluation of `padAdvice`. -/
theorem padAdvice_apply {q : ℕ} (r : Fin 3) (a : Fin q → ZMod 2) (j : Fin q) (pos : Fin 3) :
    padAdvice r a j pos = if pos = r then a j else 0 :=
  rfl

/-- **Section 3.3**: The smooth Equation-vs-Variable projection game with `q` advice vectors,
`G_{β, q}` (for `β ∈ [0, 1]`). -/
@[expose] noncomputable def smoothAdviceGame (F : CSP Bool ℕ) (hF : F ≠ [])
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (q : ℕ) :
    TwoProverGame (OuterLargeQ F q) (OuterSmallQ F q) (Fin 3 → Bool) OuterSmallA where
  questions :=
    have : Nonempty (Fin F.length) := ⟨⟨0, List.length_pos_of_ne_nil hF⟩⟩
    (uniformOfFintype (Fin F.length)).bind fun e =>
      (bernoulliPMFOuter β hβ0 hβ1).bind fun isSingle =>
        if isSingle then
          (uniformOfFintype (Fin 3 × (Fin q → ZMod 2))).map fun ra =>
            ((e, padAdvice ra.1 ra.2), Sum.inr (eqVar h3 e ra.1, ra.2))
        else
          (uniformOfFintype (Fin q → Fin 3 → ZMod 2)).map fun a =>
            ((e, a), Sum.inl (e, a))
  accepts x y a b :=
    satisfiesEq x.1 a ∧
      match y with
      | Sum.inl (e', _) => e' = x.1 ∧ b = Sum.inl a
      | Sum.inr (v, _) => ∃ r : Fin 3, eqVar h3 x.1 r = v ∧ b = Sum.inr (a r)

/-- Question distribution formula for `smoothAdviceGame`. -/
theorem smoothAdviceGame_questions (F : CSP Bool ℕ) (hF : F ≠ [])
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (q : ℕ) :
    have : Nonempty (Fin F.length) := ⟨⟨0, List.length_pos_of_ne_nil hF⟩⟩
    (smoothAdviceGame F hF h3 β hβ0 hβ1 q).questions =
      (uniformOfFintype (Fin F.length)).bind fun e =>
        (bernoulliPMFOuter β hβ0 hβ1).bind fun isSingle =>
          if isSingle then
            (uniformOfFintype (Fin 3 × (Fin q → ZMod 2))).map fun ra =>
              ((e, padAdvice ra.1 ra.2), Sum.inr (eqVar h3 e ra.1, ra.2))
          else
            (uniformOfFintype (Fin q → Fin 3 → ZMod 2)).map fun a =>
              ((e, a), Sum.inl (e, a)) :=
  rfl

/-- Acceptance predicate of `smoothAdviceGame` on a `Sum.inl` small question. -/
theorem smoothAdviceGame_accepts_inl (F : CSP Bool ℕ) (hF : F ≠ [])
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (q : ℕ)
    (x : OuterLargeQ F q) (e' : Fin F.length) (adv : Fin q → Fin 3 → ZMod 2)
    (a : Fin 3 → Bool) (b : OuterSmallA) :
    (smoothAdviceGame F hF h3 β hβ0 hβ1 q).accepts x (Sum.inl (e', adv)) a b ↔
      satisfiesEq x.1 a ∧ e' = x.1 ∧ b = Sum.inl a :=
  Iff.rfl

/-- Acceptance predicate of `smoothAdviceGame` on a `Sum.inr` small question. -/
theorem smoothAdviceGame_accepts_inr (F : CSP Bool ℕ) (hF : F ≠ [])
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (q : ℕ)
    (x : OuterLargeQ F q) (v : ThreeLinVar F) (adv : Fin q → ZMod 2)
    (a : Fin 3 → Bool) (b : OuterSmallA) :
    (smoothAdviceGame F hF h3 β hβ0 hβ1 q).accepts x (Sum.inr (v, adv)) a b ↔
      satisfiesEq x.1 a ∧ ∃ r : Fin 3, eqVar h3 x.1 r = v ∧ b = Sum.inr (a r) :=
  Iff.rfl

/-- `G_{β, q}` is a projection game (`IsProjectionGame`). -/
theorem isProjectionGame_smoothAdviceGame (F : CSP Bool ℕ) (hF : F ≠ [])
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (q : ℕ) :
    IsProjectionGame (smoothAdviceGame F hF h3 β hβ0 hβ1 q) := by
  intro x y a b₁ b₂ h₁ h₂
  rcases y with ⟨e', adv⟩ | ⟨v, adv⟩
  · exact h₁.2.2.trans h₂.2.2.symm
  · obtain ⟨_, r₁, hr₁, hb₁⟩ := h₁
    obtain ⟨_, r₂, hr₂, hb₂⟩ := h₂
    have hr : r₁ = r₂ := eqVar_injective h3 x.1 (hr₁.trans hr₂.symm)
    rw [hb₁, hb₂, hr]

/-- **Section 3.3–3.4 Completeness**: If `F` has an assignment satisfying at least a `1 - ε`
fraction of equations (`F.unsatVal ≤ ε`), then `G_{β, q}.value ≥ 1 - ε` and
`(G_{β, q}.pow k).value ≥ 1 - k * ε`. -/
theorem smoothAdviceGame_pow_completeness {F : CSP Bool ℕ} (hF : F ≠ [])
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup)
    {β ε : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (q k : ℕ)
    (hε : F.unsatVal CSP.paritySem ≤ ε) :
    1 - (k : ℝ) * ε ≤ ((smoothAdviceGame F hF h3 β hβ0 hβ1 q).pow k).value := by
  classical
  have : Nonempty (Fin F.length) := ⟨⟨0, List.length_pos_of_ne_nil hF⟩⟩
  obtain ⟨σ, hσ⟩ := CSP.exists_countUnsat_div_eq_unsatVal CSP.paritySem F
  let G := smoothAdviceGame F hF h3 β hβ0 hβ1 q
  let ha : OuterLargeQ F q → Fin 3 → Bool := fun x r => σ (eqVar h3 x.1 r).1
  let hb : OuterSmallQ F q → OuterSmallA := fun y =>
    match y with
    | Sum.inl (e', _) => Sum.inl fun r => σ (eqVar h3 e' r).1
    | Sum.inr (v, _) => Sum.inr (σ v.1)
  have h1 : 1 - ε ≤ G.winProb ha hb := by
    have hwin_eq : G.winProb ha hb =
        ((Finset.univ.filter fun e : Fin F.length =>
          Constraint.eval CSP.paritySem σ F[e.1] = true).card : ℝ) / (F.length : ℝ) := by
      rw [TwoProverGame.winProb]
      change (((uniformOfFintype (Fin F.length)).bind fun e =>
        (bernoulliPMFOuter β hβ0 hβ1).bind fun isSingle =>
          if isSingle then
            (uniformOfFintype (Fin 3 × (Fin q → ZMod 2))).map fun ra =>
              ((e, padAdvice ra.1 ra.2), Sum.inr (eqVar h3 e ra.1, ra.2))
          else
            (uniformOfFintype (Fin q → Fin 3 → ZMod 2)).map fun a =>
              ((e, a), Sum.inl (e, a))).toOuterMeasure
        {z | G.accepts z.1 z.2 (ha z.1) (hb z.2)}).toReal = _
      have hacc_eq (e : Fin F.length) :
          ((bernoulliPMFOuter β hβ0 hβ1).bind fun isSingle =>
            if isSingle then
              (uniformOfFintype (Fin 3 × (Fin q → ZMod 2))).map fun ra =>
                ((e, padAdvice ra.1 ra.2), Sum.inr (eqVar h3 e ra.1, ra.2))
            else
              (uniformOfFintype (Fin q → Fin 3 → ZMod 2)).map fun a =>
                ((e, a), Sum.inl (e, a))).toOuterMeasure
            {z | G.accepts z.1 z.2 (ha z.1) (hb z.2)} =
          if Constraint.eval CSP.paritySem σ F[e.1] = true then 1 else 0 := by
        rw [PMF.toOuterMeasure_bind_apply]
        have hbranch1 :
            ((uniformOfFintype (Fin 3 × (Fin q → ZMod 2))).map fun ra =>
              ((e, padAdvice ra.1 ra.2), Sum.inr (eqVar h3 e ra.1, ra.2))).toOuterMeasure
              {z | G.accepts z.1 z.2 (ha z.1) (hb z.2)} =
            if Constraint.eval CSP.paritySem σ F[e.1] = true then 1 else 0 := by
          rw [PMF.toOuterMeasure_map_apply]
          by_cases hs : Constraint.eval CSP.paritySem σ F[e.1] = true
          · rw [ite_eq_left hs]
            have huniv : (fun ra : Fin 3 × (Fin q → ZMod 2) =>
                ((e, padAdvice ra.1 ra.2), Sum.inr (eqVar h3 e ra.1, ra.2))) ⁻¹'
                {z | G.accepts z.1 z.2 (ha z.1) (hb z.2)} = Set.univ := by
              ext ⟨r, adv⟩
              simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
              exact ⟨(satisfiesEq_of_global h3 σ e).2 hs, r, rfl, rfl⟩
            rw [huniv, PMF.toOuterMeasure_apply]
            simp only [Set.indicator_univ]
            exact PMF.tsum_coe _
          · rw [ite_eq_right hs]
            have hemp : (fun ra : Fin 3 × (Fin q → ZMod 2) =>
                ((e, padAdvice ra.1 ra.2), Sum.inr (eqVar h3 e ra.1, ra.2))) ⁻¹'
                {z | G.accepts z.1 z.2 (ha z.1) (hb z.2)} = ∅ := by
              ext ⟨r, adv⟩
              simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
              intro h; exact hs ((satisfiesEq_of_global h3 σ e).1 h.1)
            rw [hemp]; simp
        have hbranch0 :
            ((uniformOfFintype (Fin q → Fin 3 → ZMod 2)).map fun a =>
              ((e, a), Sum.inl (e, a))).toOuterMeasure
              {z | G.accepts z.1 z.2 (ha z.1) (hb z.2)} =
            if Constraint.eval CSP.paritySem σ F[e.1] = true then 1 else 0 := by
          rw [PMF.toOuterMeasure_map_apply]
          by_cases hs : Constraint.eval CSP.paritySem σ F[e.1] = true
          · rw [ite_eq_left hs]
            have huniv : (fun a : Fin q → Fin 3 → ZMod 2 => ((e, a), Sum.inl (e, a))) ⁻¹'
                {z | G.accepts z.1 z.2 (ha z.1) (hb z.2)} = Set.univ := by
              ext a
              simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
              exact ⟨(satisfiesEq_of_global h3 σ e).2 hs, rfl, rfl⟩
            rw [huniv, PMF.toOuterMeasure_apply]
            simp only [Set.indicator_univ]
            exact PMF.tsum_coe _
          · rw [ite_eq_right hs]
            have hemp : (fun a : Fin q → Fin 3 → ZMod 2 => ((e, a), Sum.inl (e, a))) ⁻¹'
                {z | G.accepts z.1 z.2 (ha z.1) (hb z.2)} = ∅ := by
              ext a
              simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
              intro h; exact hs ((satisfiesEq_of_global h3 σ e).1 h.1)
            rw [hemp]; simp
        rw [tsum_fintype]
        simp only [Fintype.sum_bool, bernoulliPMFOuter_apply, ↓reduceIte, Bool.false_eq_true,
          hbranch1, hbranch0]
        split_ifs
        · rw [mul_one, mul_one, add_tsub_cancel_of_le (ENNReal.ofReal_le_one.2 hβ1)]
        · simp
      rw [PMF.toOuterMeasure_bind_apply, tsum_fintype]
      simp_rw [hacc_eq, uniformOfFintype_apply, Fintype.card_fin]
      rw [← Finset.mul_sum, Finset.sum_boole]
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
        inv_mul_eq_div]
    rw [hwin_eq]
    have hsat_unsat :
        (Finset.univ.filter fun e : Fin F.length =>
          Constraint.eval CSP.paritySem σ F[e.1] = true).card +
        F.countP (fun c => !Constraint.eval CSP.paritySem σ c) = F.length := by
      rw [← card_filter_fin_eq_countP (fun c => !Constraint.eval CSP.paritySem σ c) F]
      have hdisj : Disjoint
          (Finset.univ.filter fun e : Fin F.length => Constraint.eval CSP.paritySem σ F[e.1] = true)
          (Finset.univ.filter fun e : Fin F.length => (!Constraint.eval CSP.paritySem σ F[e.1]) =
            true) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        have a := (Finset.mem_filter.1 h1).2
        have b := (Finset.mem_filter.1 h2).2
        simp [a] at b
      rw [← Finset.card_union_of_disjoint hdisj]
      have hunion :
          (Finset.univ.filter fun e : Fin F.length => Constraint.eval CSP.paritySem σ F[e.1] =
            true) ∪
          (Finset.univ.filter fun e : Fin F.length => (!Constraint.eval CSP.paritySem σ F[e.1]) =
            true) =
          Finset.univ := by
        ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases Constraint.eval CSP.paritySem σ F[e.1] <;> simp
      rw [hunion, Finset.card_univ, Fintype.card_fin]
    have hFpos : (0 : ℝ) < F.length := Nat.cast_pos.2 (List.length_pos_of_ne_nil hF)
    have hsum_r : ((Finset.univ.filter fun e : Fin F.length =>
          Constraint.eval CSP.paritySem σ F[e.1] = true).card : ℝ) +
        (F.countP (fun c => !Constraint.eval CSP.paritySem σ c) : ℝ) = F.length := by
      exact_mod_cast hsat_unsat
    have hval_eq : ((Finset.univ.filter fun e : Fin F.length =>
          Constraint.eval CSP.paritySem σ F[e.1] = true).card : ℝ) / F.length =
        1 - F.unsatVal CSP.paritySem := by
      rw [← hσ]
      field_simp [hFpos.ne']
      linarith
    linarith
  have h0 : 0 ≤ G.winProb ha hb := G.winProb_nonneg ha hb
  have hpow_le : (G.winProb ha hb) ^ k ≤ (G.pow k).value := by
    rw [← G.winProb_pow k ha hb]
    exact (G.pow k).winProb_le_value _ _
  have hbern : 1 - (k : ℝ) * ε ≤ (G.winProb ha hb) ^ k := by
    by_cases h1ε : 0 ≤ 1 - ε
    · calc 1 - (k : ℝ) * ε ≤ (1 - ε) ^ k := one_sub_mul_le_pow_real (by linarith) k
        _ ≤ (G.winProb ha hb) ^ k := pow_le_pow_left₀ h1ε h1 k
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hε1 : 1 < ε := by linarith
        have : 1 - (k : ℝ) * ε ≤ 0 := by nlinarith
        exact this.trans (pow_nonneg h0 k)
  exact hbern.trans hpow_le

/-! ### Remark 3.2: Constant Soundness of `G_{β, q}^{⊗ m}` -/

/-- Block repetition count `m = max 1 ⌊2 ^ q / (2 * β)⌋` for Remark 3.2. -/
noncomputable def outerBlockSize (β : ℝ) (q : ℕ) : ℕ :=
  max 1 (Nat.floor ((2 : ℝ) ^ q / (2 * β)))

theorem outerBlockSize_pos (β : ℝ) (q : ℕ) : 0 < outerBlockSize β q :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

theorem outerBlockSize_le {β : ℝ} (hβ : 0 < β) (q : ℕ) :
    (outerBlockSize β q : ℝ) ≤ max 1 ((2 : ℝ) ^ q / (2 * β)) := by
  unfold outerBlockSize
  rw [Nat.cast_max, Nat.cast_one]
  exact max_le_max_left 1 (Nat.floor_le (by positivity))

/-- The "hard" question predicate in `G_{β, q}`: Prover 2 receives a single variable (`Sum.inr`)
with all-zero advice `0 : Fin q → ZMod 2`. -/
def isHardQuestion {F : CSP Bool ℕ} {q : ℕ} (z : OuterLargeQ F q × OuterSmallQ F q) : Prop :=
  match z.2 with
  | Sum.inl _ => False
  | Sum.inr (_, adv) => adv = 0

private theorem isHardQuestion_prob {F : CSP Bool ℕ} (hF : F ≠ [])
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (q : ℕ) :
    ((smoothAdviceGame F hF h3 β hβ0 hβ1 q).questions.toOuterMeasure
      {z | isHardQuestion z}).toReal = β / (2 : ℝ) ^ q := by
  classical
  have : Nonempty (Fin F.length) := ⟨⟨0, List.length_pos_of_ne_nil hF⟩⟩
  simp only [smoothAdviceGame, PMF.toOuterMeasure_bind_apply, tsum_fintype,
    uniformOfFintype_apply, Fintype.card_fin]
  have hinner (e : Fin F.length) :
      ∑ isSingle : Bool,
        (bernoulliPMFOuter β hβ0 hβ1 isSingle) *
        (if isSingle then
          (uniformOfFintype (Fin 3 × (Fin q → ZMod 2))).map fun ra =>
            ((e, padAdvice ra.1 ra.2), Sum.inr (eqVar h3 e ra.1, ra.2))
        else
          (uniformOfFintype (Fin q → Fin 3 → ZMod 2)).map fun a =>
            ((e, a), Sum.inl (e, a))).toOuterMeasure {z | isHardQuestion z} =
      ENNReal.ofReal (β / (2 : ℝ) ^ q) := by
    rw [Fintype.sum_bool]
    simp only [bernoulliPMFOuter_apply, ↓reduceIte, Bool.false_eq_true,
      PMF.toOuterMeasure_map_apply]
    have h0 : (fun a : Fin q → Fin 3 → ZMod 2 => ((e, a), Sum.inl (e, a))) ⁻¹'
        {z | isHardQuestion z} = ∅ := by
      ext a; simp [isHardQuestion]
    have h1 : (fun ra : Fin 3 × (Fin q → ZMod 2) =>
        ((e, padAdvice ra.1 ra.2), Sum.inr (eqVar h3 e ra.1, ra.2))) ⁻¹'
        {z | isHardQuestion z} = ((Finset.univ.filter fun ra : Fin 3 × (Fin q → ZMod 2) =>
          ra.2 = 0) : Set _) := by
      ext ⟨r, adv⟩; simp [isHardQuestion]
    rw [h0, h1]
    simp only [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype, Set.mem_empty_iff_false,
      Finset.filter_false, Finset.card_empty, Nat.cast_zero, zero_mul, mul_zero, add_zero,
      Finset.mem_coe, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hcard_f : (Finset.univ.filter fun ra : Fin 3 × (Fin q → ZMod 2) => ra.2 = 0).card = 3 := by
      have : (Finset.univ.filter fun ra : Fin 3 × (Fin q → ZMod 2) => ra.2 = 0) =
          (Finset.univ : Finset (Fin 3)).image fun r => (r, (0 : Fin q → ZMod 2)) := by
        ext ⟨r, adv⟩; simp [eq_comm]
      rw [this, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
        Finset.card_univ, Fintype.card_fin]
    have hcard_all : Fintype.card (Fin 3 × (Fin q → ZMod 2)) = 3 * 2 ^ q := by
      simp [Fintype.card_prod, Fintype.card_pi, ZMod.card]
    rw [hcard_f, hcard_all]
    have hdiv : ((3 : ℕ) : ℝ≥0∞) * ((3 * 2 ^ q : ℕ) : ℝ≥0∞)⁻¹ =
        ENNReal.ofReal (1 / (2 : ℝ) ^ q) := by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
        ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
      push_cast
      rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
        ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul,
        ENNReal.div_eq_inv_mul, mul_one]
    rw [hdiv, ← ENNReal.ofReal_mul hβ0, mul_one_div]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hne0 : (F.length : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (List.length_pos_of_ne_nil hF).ne'
  have hntop : (F.length : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [← mul_assoc, ENNReal.mul_inv_cancel hne0 hntop, one_mul,
    ENNReal.toReal_ofReal (div_nonneg hβ0 (by positivity))]

private theorem smoothAdviceGame_cond_hard_eq {F : CSP Bool ℕ} (hF : F ≠ [])
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (q : ℕ) :
    let G := smoothAdviceGame F hF h3 β hβ0.le hβ1 q
    have hne : ∃ z ∈ {z | isHardQuestion z}, z ∈ G.questions.support := by
      have hpos : 0 < (G.questions.toOuterMeasure {z | isHardQuestion z}).toReal := by
        rw [isHardQuestion_prob hF h3 hβ0.le hβ1 q]; positivity
      exact (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff G.questions _).1 hpos
    G.questions.filter {z | isHardQuestion z} hne =
      (eqVsVarGame F hF h3).questions.map fun xy => ((xy.1, 0), Sum.inr (xy.2, 0)) := by
  classical
  have : Nonempty (Fin F.length) := ⟨⟨0, List.length_pos_of_ne_nil hF⟩⟩
  intro G hne
  have hmass : G.questions.toOuterMeasure {z | isHardQuestion z} =
    ENNReal.ofReal (β / (2 : ℝ) ^ q) := by
    have htr := isHardQuestion_prob hF h3 hβ0.le hβ1 q
    rw [← ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _), htr]
  ext ⟨⟨e, aStar⟩, y⟩
  rw [outer_pmf_filter_apply, hmass]
  simp only [Set.mem_ofPred_eq, PMF.map_apply]
  rcases y with ⟨e', adv⟩ | ⟨v, adv⟩
  · simp [isHardQuestion]
  · by_cases hadv : adv = 0
    · subst hadv
      simp only [isHardQuestion, ↓reduceIte]
      have hlhs : G.questions ((e, aStar), Sum.inr (v, 0)) =
          ENNReal.ofReal (β / (2 : ℝ) ^ q) *
            ((eqVsVarGame F hF h3).questions.map fun xy =>
              ((xy.1, (0 : Fin q → Fin 3 → ZMod 2)),
                (Sum.inr (xy.2, (0 : Fin q → ZMod 2)) : OuterSmallQ F q)))
              ((e, aStar), (Sum.inr (v, (0 : Fin q → ZMod 2)) : OuterSmallQ F q)) := by
        simp only [G, smoothAdviceGame, eqVsVarGame, PMF.bind_apply, PMF.map_apply, tsum_fintype,
          Fintype.sum_bool, bernoulliPMFOuter_apply, ↓reduceIte, Bool.false_eq_true,
          uniformOfFintype_apply, Fintype.card_fin]
        have hpad0 (r : Fin 3) : padAdvice (q := q) r 0 = 0 := by
          funext j pos; simp [padAdvice]
        have hzero_inl (e₀ : Fin F.length) :
            ∑ a : Fin q → Fin 3 → ZMod 2,
              (if ((e, aStar), Sum.inr (v, (0 : Fin q → ZMod 2))) = ((e₀, a), Sum.inl (e₀, a))
                then ((Fintype.card (Fin q → Fin 3 → ZMod 2) : ℝ≥0∞))⁻¹ else 0) = 0 := by
          simp
        simp_rw [hzero_inl, mul_zero, add_zero]
        by_cases ha0 : aStar = 0
        · subst ha0
          -- Simplify both sides to `β / (2^q * 3 * F.length) * #{r | eqVar h3 e r = v}`!
          have hcard3 : (Fintype.card (Fin 3 × (Fin q → ZMod 2)) : ℝ≥0∞) =
              3 * ((2 : ℕ) : ℝ≥0∞) ^ q := by
            simp [Fintype.card_prod, Fintype.card_pi, ZMod.card]
          have hcardL : (Fintype.card (Fin F.length × Fin 3) : ℝ≥0∞) =
              (F.length : ℝ≥0∞) * 3 := by
            simp [Fintype.card_prod]
          -- Collapse outer `e₀` sum to `e₀ = e` and inner `(r, a)` sum to `a = 0, eqVar e r = v`!
          have hsum_lhs :
              ∑ e₀ : Fin F.length, (F.length : ℝ≥0∞)⁻¹ * (ENNReal.ofReal β *
                ∑ ra : Fin 3 × (Fin q → ZMod 2),
                  if ((e, (0 : Fin q → Fin 3 → ZMod 2)),
                      (Sum.inr (v, (0 : Fin q → ZMod 2)) : OuterSmallQ F q)) =
                      ((e₀, padAdvice ra.1 ra.2),
                        (Sum.inr (eqVar h3 e₀ ra.1, ra.2) : OuterSmallQ F q))
                  then (Fintype.card (Fin 3 × (Fin q → ZMod 2)) : ℝ≥0∞)⁻¹ else 0) =
              (F.length : ℝ≥0∞)⁻¹ * (ENNReal.ofReal β * (3 * ((2 : ℕ) : ℝ≥0∞) ^ q)⁻¹ *
                ((Finset.univ.filter fun r : Fin 3 => eqVar h3 e r = v).card : ℝ≥0∞)) := by
            rw [Finset.sum_eq_single e]
            · rw [hcard3, mul_assoc]
              congr 1; congr 1
              rw [Fintype.sum_prod_type]
              have hinner_r (r : Fin 3) :
                  ∑ a : Fin q → ZMod 2,
                    (if ((e, (0 : Fin q → Fin 3 → ZMod 2)),
                        (Sum.inr (v, (0 : Fin q → ZMod 2)) : OuterSmallQ F q)) =
                        ((e, padAdvice r a), (Sum.inr (eqVar h3 e r, a) : OuterSmallQ F q))
                      then (3 * ((2 : ℕ) : ℝ≥0∞) ^ q)⁻¹ else 0) =
                    if eqVar h3 e r = v then (3 * ((2 : ℕ) : ℝ≥0∞) ^ q)⁻¹ else 0 := by
                rw [Finset.sum_eq_single (0 : Fin q → ZMod 2)]
                · simp only [hpad0, Prod.mk.injEq, Sum.inr.injEq, true_and, and_true, eq_comm]
                · intro a _ hne
                  rw [ite_eq_right]; intro h
                  exact hne (Prod.mk.inj (Sum.inr.inj (Prod.mk.inj h).2)).2.symm
                · intro h; exact absurd (Finset.mem_univ _) h
              simp_rw [hinner_r, Finset.sum_ite, Finset.sum_const_zero, add_zero,
                Finset.sum_const, nsmul_eq_mul, mul_comm]
            · intro e₀ _ hne
              have : ∀ ra : Fin 3 × (Fin q → ZMod 2),
                  ((e, (0 : Fin q → Fin 3 → ZMod 2)),
                    (Sum.inr (v, (0 : Fin q → ZMod 2)) : OuterSmallQ F q)) ≠
                    ((e₀, padAdvice ra.1 ra.2),
                      (Sum.inr (eqVar h3 e₀ ra.1, ra.2) : OuterSmallQ F q)) := fun ra h =>
                hne (congrArg (fun z => z.1.1) h).symm
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hsum_rhs :
              ∑ xy : Fin F.length × ThreeLinVar F,
                (if ((e, (0 : Fin q → Fin 3 → ZMod 2)),
                    (Sum.inr (v, (0 : Fin q → ZMod 2)) : OuterSmallQ F q)) =
                    ((xy.1, (0 : Fin q → Fin 3 → ZMod 2)),
                      (Sum.inr (xy.2, (0 : Fin q → ZMod 2)) : OuterSmallQ F q))
                  then ∑ p : Fin F.length × Fin 3,
                    if xy = (p.1, eqVar h3 p.1 p.2) then
                      (Fintype.card (Fin F.length × Fin 3) : ℝ≥0∞)⁻¹ else 0
                  else 0) =
              ((F.length : ℝ≥0∞) * 3)⁻¹ *
                ((Finset.univ.filter fun r : Fin 3 => eqVar h3 e r = v).card : ℝ≥0∞) := by
            rw [Finset.sum_eq_single (e, v)]
            · simp only [↓reduceIte, hcardL, Fintype.sum_prod_type]
              rw [Finset.sum_eq_single e]
              · simp only [Prod.mk.injEq, true_and, eq_comm, Finset.sum_ite,
                  Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
              · intro e₀ _ hne
                simp [Ne.symm hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro xy _ hne
              rw [ite_eq_right]; intro h
              apply hne
              exact Prod.ext (congrArg (fun z => z.1.1) h).symm
                (Prod.mk.inj (Sum.inr.inj (Prod.mk.inj h).2)).1.symm
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsum_lhs, hsum_rhs]
          rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
            ENNReal.ofReal_ofNat, ENNReal.div_eq_inv_mul,
            ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
            ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.2 (List.length_pos_of_ne_nil hF).ne'))
              (Or.inl (ENNReal.natCast_ne_top _))]
          push_cast; ring
        · -- `aStar ≠ 0`: both sides are `0` (since `padAdvice r 0 = 0 ≠ aStar`)!
          have hl : ∀ e₀ : Fin F.length, ∀ ra : Fin 3 × (Fin q → ZMod 2),
              ((e, aStar), (Sum.inr (v, (0 : Fin q → ZMod 2)) : OuterSmallQ F q)) ≠
                ((e₀, padAdvice ra.1 ra.2),
                  (Sum.inr (eqVar h3 e₀ ra.1, ra.2) : OuterSmallQ F q)) := by
            intro e₀ ⟨r, a⟩ h
            have ha_eq : a = 0 := (Prod.mk.inj (Sum.inr.inj (Prod.mk.inj h).2)).2.symm
            have hstar : aStar = padAdvice r a := (Prod.mk.inj (Prod.mk.inj h).1).2
            rw [ha_eq, hpad0] at hstar
            exact ha0 hstar
          have hr : ∀ xy : Fin F.length × ThreeLinVar F,
              ((e, aStar), (Sum.inr (v, (0 : Fin q → ZMod 2)) : OuterSmallQ F q)) ≠
                ((xy.1, 0), (Sum.inr (xy.2, 0) : OuterSmallQ F q)) := fun xy h =>
            ha0 (Prod.mk.inj (Prod.mk.inj h).1).2
          simp [hl, hr]
      rw [hlhs, ENNReal.div_eq_inv_mul, ← mul_assoc,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (div_pos hβ0 (by positivity))).ne'
          ENNReal.ofReal_ne_top,
        one_mul, PMF.map_apply]
    · -- `adv ≠ 0`: not hard and not in image!
      simp only [isHardQuestion, hadv, ↓reduceIte]
      rw [tsum_fintype]
      symm
      apply Finset.sum_eq_zero
      intro xy _
      rw [ite_eq_right]; intro h
      exact hadv (Prod.mk.inj (Sum.inr.inj (Prod.mk.inj h).2)).2

/-- **Remark 3.2**: Grouping `m = outerBlockSize β q = max 1 ⌊2^q / (2 β)⌋` parallel repetitions of
`G_{β, q}` gives constant soundness `≤ 1 - (1 - s*) / 24`. -/
theorem smoothAdviceGame_pow_block_value_le {F : CSP Bool ℕ} (hF : F ≠ [])
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup)
    {β s_star : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (q : ℕ)
    (hs : 1 - F.unsatVal CSP.paritySem ≤ s_star) :
    ((smoothAdviceGame F hF h3 β hβ0.le hβ1 q).pow (outerBlockSize β q)).value ≤
      1 - (1 - s_star) / 24 := by
  classical
  have : Nonempty (Fin F.length) := ⟨⟨0, List.length_pos_of_ne_nil hF⟩⟩
  set G := smoothAdviceGame F hF h3 β hβ0.le hβ1 q
  set m := outerBlockSize β q
  have hm_pos : 0 < m := outerBlockSize_pos β q
  set p₀ : ℝ := β / (2 : ℝ) ^ q
  have hp₀_pos : 0 < p₀ := div_pos hβ0 (by positivity)
  have hp₀_le1 : p₀ ≤ 1 := by
    have h2q : (1 : ℝ) ≤ (2 : ℝ) ^ q := one_le_pow₀ (by norm_num)
    rw [div_le_one (by positivity)]; linarith
  have hU_prob_ge : (1 : ℝ) / 8 ≤ (m : ℝ) * p₀ * (1 - p₀) ^ (m - 1) := by
    by_cases hp_half : (1 : ℝ) / 2 < p₀
    · have hlt : (2 : ℝ) ^ q / (2 * β) < 1 := by
        rw [div_lt_one (by positivity)]
        dsimp only [p₀] at hp_half
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ q)).1 hp_half
        linarith
      have hfl : Nat.floor ((2 : ℝ) ^ q / (2 * β)) = 0 := Nat.floor_eq_zero.2 hlt
      have hm1 : m = 1 := by simp [m, outerBlockSize, hfl]
      rw [hm1]; simp only [Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]; linarith
    · push Not at hp_half
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ q / (2 * β) := by
        rw [one_le_div (by positivity)]
        dsimp only [p₀] at hp_half
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ q)).1 hp_half
        linarith
      have hfl1 : 1 ≤ Nat.floor ((2 : ℝ) ^ q / (2 * β)) := Nat.le_floor (by exact_mod_cast hge1)
      have hm_eq : m = Nat.floor ((2 : ℝ) ^ q / (2 * β)) := max_eq_right hfl1
      have hmp_le : (m : ℝ) * p₀ ≤ 1 / 2 := by
        have hfl_le : (m : ℝ) ≤ (2 : ℝ) ^ q / (2 * β) := hm_eq ▸ Nat.floor_le (by positivity)
        have hmul := mul_le_mul_of_nonneg_right hfl_le hp₀_pos.le
        have hsimp : (2 : ℝ) ^ q / (2 * β) * p₀ = 1 / 2 := by
          dsimp only [p₀]; field_simp [hβ0.ne']
        linarith
      have hmp_ge : (1 : ℝ) / 4 ≤ (m : ℝ) * p₀ := by
        have hlt : (2 : ℝ) ^ q / (2 * β) < (m : ℝ) + 1 := hm_eq ▸ Nat.lt_floor_add_one _
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
        have h2m : (2 : ℝ) ^ q / (2 * β) < 2 * (m : ℝ) := by linarith
        have hmul := mul_lt_mul_of_pos_right h2m hp₀_pos
        have hsimp : (2 : ℝ) ^ q / (2 * β) * p₀ = 1 / 2 := by
          dsimp only [p₀]; field_simp [hβ0.ne']
        linarith
      have hbern : (1 : ℝ) / 2 ≤ (1 - p₀) ^ (m - 1) := by
        have h1 := one_sub_mul_le_pow_real hp₀_le1 (m - 1)
        have hcast : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
        have hmul : ((m - 1 : ℕ) : ℝ) * p₀ ≤ (m : ℝ) * p₀ :=
          mul_le_mul_of_nonneg_right hcast hp₀_pos.le
        linarith
      nlinarith
  -- Now take optimal deterministic strategies `(ha, hb)` for `G.pow m`!
  obtain ⟨ha, hb, hval⟩ := (G.pow m).exists_winProb_eq_value
  rw [← hval]
  -- Define the `m` pairwise disjoint events `U i*`: coordinate `i*` is hard and all `i ≠ i*` are
  -- NOT hard!
  set μ : PMF (Fin m → OuterLargeQ F q × OuterSmallQ F q) := pi fun _ : Fin m => G.questions
  let U (i₀ : Fin m) : Set (Fin m → OuterLargeQ F q × OuterSmallQ F q) :=
    {q_vec | isHardQuestion (q_vec i₀) ∧ ∀ i ≠ i₀, ¬ isHardQuestion (q_vec i)}
  let W : Set (Fin m → OuterLargeQ F q × OuterSmallQ F q) :=
    {q_vec | ∀ i, G.accepts (q_vec i).1 (q_vec i).2 (ha (fun j => (q_vec j).1) i)
      (hb (fun j => (q_vec j).2) i)}
  have hwin_eq : (G.pow m).winProb ha hb = (μ.toOuterMeasure W).toReal := by
    rw [TwoProverGame.winProb, TwoProverGame.pow, PMF.toOuterMeasure_map_apply]
    rfl
  -- Step 1: On each `U i₀`, prove `(μ.toOuterMeasure (U i₀ \ W)).toReal ≥ ((1 - s*) / 3) *
  -- (μ.toOuterMeasure (U i₀)).toReal`!
  -- Actually even cleaner: `(μ.toOuterMeasure (U i₀ ∩ W)).toReal ≤ (1 - (1 - s*)/3) *
  -- (μ.toOuterMeasure (U i₀)).toReal`!
  have hU_mass (i₀ : Fin m) :
      (μ.toOuterMeasure (U i₀)).toReal = p₀ * (1 - p₀) ^ (m - 1) := by
    have hU_eq : U i₀ = {q_vec | ∀ i : Fin m,
        q_vec i ∈ if i = i₀ then {z | isHardQuestion z} else {z | ¬ isHardQuestion z}} := by
      ext q_vec; simp only [U, Set.mem_ofPred_eq]
      constructor
      · intro ⟨h1, h2⟩ i; split_ifs with hi
        · exact hi ▸ h1
        · exact h2 i hi
      · intro h; refine ⟨by simpa using h i₀, fun i hi => by simpa [hi] using h i⟩
    rw [hU_eq, Cslib.Probability.PMF.toOuterMeasure_pi_forall, ENNReal.toReal_prod]
    have hnot : (G.questions.toOuterMeasure {z | ¬ isHardQuestion z}).toReal = 1 - p₀ := by
      have hcompl :
          {z : OuterLargeQ F q × OuterSmallQ F q | ¬ isHardQuestion z} =
            ({z : OuterLargeQ F q × OuterSmallQ F q | isHardQuestion z})ᶜ := rfl
      rw [hcompl]
      have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl G.questions
        {z | isHardQuestion z}
      rw [isHardQuestion_prob hF h3 hβ0.le hβ1 q] at hadd
      linarith
    have hprod : ∏ i : Fin m, (G.questions.toOuterMeasure
        (if i = i₀ then {z | isHardQuestion z} else {z | ¬ isHardQuestion z})).toReal =
        p₀ * (1 - p₀) ^ (m - 1) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      rw [ite_eq_left rfl, isHardQuestion_prob hF h3 hβ0.le hβ1 q]
      congr 1
      have hconst : ∀ i ∈ Finset.univ.erase i₀,
          (G.questions.toOuterMeasure
            (if i = i₀ then {z | isHardQuestion z} else {z | ¬ isHardQuestion z})).toReal =
            1 - p₀ := by
        intro i hi
        rw [ite_eq_right (Finset.mem_erase.1 hi).1, hnot]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
    exact hprod
  have hU_win_le (i₀ : Fin m) :
      (μ.toOuterMeasure (U i₀ ∩ W)).toReal ≤
        (1 - (1 - s_star) / 3) * (μ.toOuterMeasure (U i₀)).toReal := by
    by_cases hU0 : (μ.toOuterMeasure (U i₀)).toReal = 0
    · have hle : (μ.toOuterMeasure (U i₀ ∩ W)).toReal ≤ (μ.toOuterMeasure (U i₀)).toReal :=
        ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (μ.toOuterMeasure.mono Set.inter_subset_left)
      have hnn : 0 ≤ (μ.toOuterMeasure (U i₀ ∩ W)).toReal := ENNReal.toReal_nonneg
      rw [hU0] at hle ⊢
      rw [mul_zero]
      linarith
    · have hU_pos : 0 < (μ.toOuterMeasure (U i₀)).toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hU0)
      have hhard_ne : ∃ z ∈ {z | isHardQuestion z}, z ∈ G.questions.support :=
        (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff G.questions _).1
          (by rw [isHardQuestion_prob hF h3 hβ0.le hβ1 q]; exact hp₀_pos)
      let ν_rest : PMF ({i : Fin m // i ≠ i₀} → OuterLargeQ F q × OuterSmallQ F q) :=
        pi fun _ => G.questions
      let goodRest : Set ({i : Fin m // i ≠ i₀} → OuterLargeQ F q × OuterSmallQ F q) :=
        {r | ∀ i, ¬ isHardQuestion (r i)}
      have hfixed (r : {i : Fin m // i ≠ i₀} → OuterLargeQ F q × OuterSmallQ F q) :
          ((G.questions.filter {z | isHardQuestion z} hhard_ne).toOuterMeasure
            {z | let q_vec : Fin m → OuterLargeQ F q × OuterSmallQ F q :=
                  fun i => if h : i = i₀ then z else r ⟨i, h⟩
                G.accepts z.1 z.2 (ha (fun j => (q_vec j).1) i₀)
                  (hb (fun j => (q_vec j).2) i₀)}).toReal ≤
            1 - (1 - s_star) / 3 := by
        rw [smoothAdviceGame_cond_hard_eq hF h3 hβ0 hβ1 q, PMF.toOuterMeasure_map_apply]
        let ha' : Fin F.length → Fin 3 → Bool := fun e =>
          ha (fun j => if h : j = i₀ then (e, 0) else (r ⟨j, h⟩).1) i₀
        let hb' : ThreeLinVar F → Bool := fun v =>
          match hb (fun j => if h : j = i₀ then Sum.inr (v, 0) else (r ⟨j, h⟩).2) i₀ with
          | Sum.inr b => b
          | Sum.inl _ => false
        have hsub : (fun xy : Fin F.length × ThreeLinVar F => ((xy.1, 0), Sum.inr (xy.2, 0))) ⁻¹'
            {z | let q_vec : Fin m → OuterLargeQ F q × OuterSmallQ F q :=
                  fun i => if h : i = i₀ then z else r ⟨i, h⟩
                G.accepts z.1 z.2 (ha (fun j => (q_vec j).1) i₀) (hb (fun j => (q_vec j).2) i₀)} ⊆
            {xy | (eqVsVarGame F hF h3).accepts xy.1 xy.2 (ha' xy.1) (hb' xy.2)} := by
          intro ⟨e, v⟩ h
          simp only [Set.mem_preimage, Set.mem_ofPred_eq] at h ⊢
          have hq1 : (fun j => (if h' : j = i₀ then ((e, (0 : Fin q → Fin 3 → ZMod 2)),
              Sum.inr (v, (0 : Fin q → ZMod 2))) else r ⟨j, h'⟩).1) =
              fun j => if h' : j = i₀ then (e, 0) else (r ⟨j, h'⟩).1 := by
            funext j; split_ifs <;> rfl
          have hq2 : (fun j => (if h' : j = i₀ then ((e, (0 : Fin q → Fin 3 → ZMod 2)),
              Sum.inr (v, (0 : Fin q → ZMod 2))) else r ⟨j, h'⟩).2) =
              fun j => if h' : j = i₀ then Sum.inr (v, 0) else (r ⟨j, h'⟩).2 := by
            funext j; split_ifs <;> rfl
          rw [hq1, hq2] at h
          obtain ⟨hsat, pos, hpos, hbeq⟩ := h
          refine ⟨hsat, pos, hpos, ?_⟩
          simp only [hb', hbeq]; rfl
        calc _ ≤ ((eqVsVarGame F hF h3).questions.toOuterMeasure
                {xy | (eqVsVarGame F hF h3).accepts xy.1 xy.2 (ha' xy.1) (hb' xy.2)}).toReal :=
              ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
                ((eqVsVarGame F hF h3).questions.toOuterMeasure.mono hsub)
          _ = (eqVsVarGame F hF h3).winProb ha' hb' := rfl
          _ ≤ (eqVsVarGame F hF h3).value := (eqVsVarGame F hF h3).winProb_le_value ha' hb'
          _ ≤ 1 - (1 - s_star) / 3 := eqVsVarGame_value_le hF h3 hs
      have hfactor : ∀ q_vec : Fin m → OuterLargeQ F q × OuterSmallQ F q,
          (μ q_vec).toReal = (G.questions (q_vec i₀)).toReal *
            (ν_rest (fun j => q_vec j.1)).toReal := by
        intro q_vec
        simp only [μ, ν_rest, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        congr 1
        refine Finset.prod_bij (fun (i : Fin m) (hi : i ∈ Finset.univ.erase i₀) =>
            (⟨i, (Finset.mem_erase.1 hi).1⟩ : {i : Fin m // i ≠ i₀}))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun j _ => ⟨j.1, Finset.mem_erase.2 ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
          (fun _ _ => rfl)
      let eSplit : (Fin m → OuterLargeQ F q × OuterSmallQ F q) ≃
          (OuterLargeQ F q × OuterSmallQ F q) ×
            ({i : Fin m // i ≠ i₀} → OuterLargeQ F q × OuterSmallQ F q) :=
        { toFun := fun q_vec => (q_vec i₀, fun j => q_vec j.1)
          invFun := fun p i => if h : i = i₀ then p.1 else p.2 ⟨i, h⟩
          left_inv := fun q_vec => by funext i; dsimp only; split_ifs with h <;> [rw [h]; rfl]
          right_inv := fun ⟨z, r⟩ => Prod.ext (by simp) (by funext ⟨j, hj⟩; simp [hj]) }
      have hsum_UW :
          (μ.toOuterMeasure (U i₀ ∩ W)).toReal ≤
          ∑ r, (if r ∈ goodRest then (ν_rest r).toReal *
            ∑ z, (if isHardQuestion z ∧
              (let q_vec := eSplit.symm (z, r)
               G.accepts z.1 z.2 (ha (fun j => (q_vec j).1) i₀) (hb (fun j => (q_vec j).2) i₀))
              then (G.questions z).toReal else 0) else 0) := by
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, ← Equiv.sum_comp eSplit.symm,
          Fintype.sum_prod_type_right]
        refine Finset.sum_le_sum fun r _ => ?_
        by_cases hr : r ∈ goodRest
        · rw [ite_eq_left hr, Finset.mul_sum]
          refine Finset.sum_le_sum fun z _ => ?_
          have hfac := hfactor (eSplit.symm (z, r))
          have h1 : (eSplit.symm (z, r)) i₀ = z := by simp [eSplit]
          have h2 : (fun j : {i : Fin m // i ≠ i₀} => eSplit.symm (z, r) j.1) = r := by
            funext ⟨j, hj⟩; simp [eSplit, hj]
          rw [h1, h2] at hfac
          rw [hfac, mul_comm (ν_rest r).toReal]
          split_ifs with hA hB
          · exact le_rfl
          · exfalso; apply hB
            refine ⟨by simpa [U, h1] using hA.1.1, ?_⟩
            have hwi := hA.2 i₀
            simpa [h1] using hwi
          · exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
          · simp
        · rw [ite_eq_right hr]
          have hzero : ∀ z, eSplit.symm (z, r) ∉ U i₀ ∩ W := by
            intro z h
            apply hr
            intro ⟨j, hj⟩
            have := h.1.2 j hj
            simpa [eSplit, hj] using this
          simp [hzero]
      have hsum_U :
          (μ.toOuterMeasure (U i₀)).toReal =
          (∑ r, if r ∈ goodRest then (ν_rest r).toReal else 0) * p₀ := by
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, ← Equiv.sum_comp eSplit.symm,
          Fintype.sum_prod_type_right, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hr : r ∈ goodRest
        · rw [ite_eq_left hr]
          dsimp only [p₀]
          rw [← isHardQuestion_prob hF h3 hβ0.le hβ1 q,
            Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          have hfac := hfactor (eSplit.symm (z, r))
          have h1 : (eSplit.symm (z, r)) i₀ = z := by simp [eSplit]
          have h2 : (fun j : {i : Fin m // i ≠ i₀} => eSplit.symm (z, r) j.1) = r := by
            funext ⟨j, hj⟩; simp [eSplit, hj]
          rw [h1, h2] at hfac
          have hmem : eSplit.symm (z, r) ∈ U i₀ ↔ isHardQuestion z := by
            simp only [U, Set.mem_ofPred_eq, h1]
            exact ⟨fun h => h.1, fun h => ⟨h, fun j hj => by simpa [eSplit, hj] using hr ⟨j, hj⟩⟩⟩
          by_cases hz : isHardQuestion z
          · rw [ite_eq_left (hmem.2 hz)]
            simp only [Set.mem_ofPred_eq, hz, ↓reduceIte]
            rw [hfac, mul_comm]
          · rw [ite_eq_right (mt hmem.1 hz)]
            simp only [Set.mem_ofPred_eq, hz, ↓reduceIte, mul_zero]
        · rw [ite_eq_right hr, zero_mul]
          have hzero : ∀ z, eSplit.symm (z, r) ∉ U i₀ := fun z h => hr fun ⟨j, hj⟩ => by
            simpa [eSplit, hj] using h.2 j hj
          simp [hzero]
      have hinner_le (r : {i : Fin m // i ≠ i₀} → OuterLargeQ F q × OuterSmallQ F q) :
          ∑ z, (if isHardQuestion z ∧
            (let q_vec := eSplit.symm (z, r)
             G.accepts z.1 z.2 (ha (fun j => (q_vec j).1) i₀) (hb (fun j => (q_vec j).2) i₀))
            then (G.questions z).toReal else 0) ≤
          (1 - (1 - s_star) / 3) * p₀ := by
        have hflt := hfixed r
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal] at hflt
        have hrew : (∑ z, (if z ∈ {z | let q_vec := fun i => if h : i = i₀ then z else r ⟨i, h⟩
              G.accepts z.1 z.2 (ha (fun j => (q_vec j).1) i₀) (hb (fun j => (q_vec j).2) i₀)}
            then ((G.questions.filter {z | isHardQuestion z} hhard_ne) z).toReal else 0)) =
            (∑ z, (if isHardQuestion z ∧
              (let q_vec := eSplit.symm (z, r)
               G.accepts z.1 z.2 (ha (fun j => (q_vec j).1) i₀) (hb (fun j => (q_vec j).2) i₀))
              then (G.questions z).toReal else 0)) / p₀ := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Cslib.Probability.PMF.filter_apply_toReal, isHardQuestion_prob hF h3 hβ0.le hβ1 q]
          have heq_qv : eSplit.symm (z, r) = fun i => if h : i = i₀ then z else r ⟨i, h⟩ := rfl
          simp only [heq_qv, p₀, Set.mem_ofPred_eq]
          by_cases h1 : isHardQuestion z
          · simp only [h1, true_and, ↓reduceIte]
            split_ifs
            · rfl
            · exact (zero_div (β / (2 : ℝ) ^ q)).symm
          · simp only [h1, false_and, ↓reduceIte, zero_div, ite_self]
        have hflt' : (∑ z, (if isHardQuestion z ∧
              (let q_vec := eSplit.symm (z, r)
               G.accepts z.1 z.2 (ha (fun j => (q_vec j).1) i₀) (hb (fun j => (q_vec j).2) i₀))
              then (G.questions z).toReal else 0)) / p₀ ≤ 1 - (1 - s_star) / 3 := by
          rwa [← hrew]
        exact (div_le_iff₀ hp₀_pos).1 hflt'
      rw [hsum_U]
      calc _ ≤ ∑ r, (if r ∈ goodRest then
                (ν_rest r).toReal * ((1 - (1 - s_star) / 3) * p₀) else 0) :=
            hsum_UW.trans (Finset.sum_le_sum fun r _ => by
              split_ifs
              · exact mul_le_mul_of_nonneg_left (hinner_le r) ENNReal.toReal_nonneg
              · exact le_rfl)
        _ = (1 - (1 - s_star) / 3) * ((∑ r,
          if r ∈ goodRest then (ν_rest r).toReal else 0) * p₀) := by
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            split_ifs <;> ring
  have hdisj : Pairwise fun i₁ i₂ : Fin m => Disjoint (U i₁) (U i₂) := by
    intro i₁ i₂ hne
    rw [Set.disjoint_left]
    intro q_vec h1 h2
    exact h2.2 i₁ hne h1.1
  let Uall : Set (Fin m → OuterLargeQ F q × OuterSmallQ F q) := ⋃ i : Fin m, U i
  have hUall_mass : (μ.toOuterMeasure Uall).toReal =
    ∑ i : Fin m, (μ.toOuterMeasure (U i)).toReal := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    have hpt (q_vec : Fin m → OuterLargeQ F q × OuterSmallQ F q) :
        (if q_vec ∈ Uall then (μ q_vec).toReal else 0) =
          ∑ i : Fin m, if q_vec ∈ U i then (μ q_vec).toReal else 0 := by
      by_cases h : q_vec ∈ Uall
      · rw [ite_eq_left h]
        obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.1 h
        rw [Finset.sum_eq_single i₀, ite_eq_left hi₀]
        · intro i _ hne
          rw [ite_eq_right]; intro hi; exact Set.disjoint_left.1 (hdisj hne) hi hi₀
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · rw [ite_eq_right h]
        symm; apply Finset.sum_eq_zero; intro i _
        rw [ite_eq_right]; intro hi; exact h (Set.mem_iUnion.2 ⟨i, hi⟩)
    simp_rw [hpt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    refine Finset.sum_congr rfl fun q_vec _ => ?_
    split_ifs <;> rfl
  have hW_le : (μ.toOuterMeasure W).toReal ≤
      (∑ i : Fin m, (μ.toOuterMeasure (U i ∩ W)).toReal) +
        (1 - (μ.toOuterMeasure Uall).toReal) := by
    have hcompl : (μ.toOuterMeasure Uallᶜ).toReal = 1 - (μ.toOuterMeasure Uall).toReal := by
      linarith [Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ Uall]
    rw [← hcompl, Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    simp_rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun q_vec _ => ?_
    by_cases hW : q_vec ∈ W
    · rw [ite_eq_left hW]
      by_cases hU : q_vec ∈ Uall
      · obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.1 hU
        have h1 : (μ q_vec).toReal ≤
            ∑ i : Fin m, if q_vec ∈ U i ∩ W then (μ q_vec).toReal else 0 := by
          calc (μ q_vec).toReal = if q_vec ∈ U i₀ ∩ W then (μ q_vec).toReal else 0 :=
                (ite_eq_left ⟨hi₀, hW⟩).symm
            _ ≤ ∑ i : Fin m, if q_vec ∈ U i ∩ W then (μ q_vec).toReal else 0 :=
                Finset.single_le_sum
                  (f := fun i : Fin m => if q_vec ∈ U i ∩ W then (μ q_vec).toReal else 0)
                  (fun i _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
                  (Finset.mem_univ i₀)
        have h2 : 0 ≤ (if q_vec ∈ Uallᶜ then (μ q_vec).toReal else 0) := by
          split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
        convert le_add_of_le_of_nonneg h1 h2
      · have h1 : 0 ≤ ∑ i : Fin m, if q_vec ∈ U i ∩ W then (μ q_vec).toReal else 0 :=
          Finset.sum_nonneg fun i _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
        rw [ite_eq_left (Set.mem_compl hU)]
        convert le_add_of_nonneg_left h1
    · rw [ite_eq_right hW]
      exact add_nonneg
        (Finset.sum_nonneg fun i _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
        (by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
  have hsum_le : ∑ i : Fin m, (μ.toOuterMeasure (U i ∩ W)).toReal ≤
      (1 - (1 - s_star) / 3) * (μ.toOuterMeasure Uall).toReal := by
    rw [hUall_mass, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hU_win_le i
  have hUall_ge : (1 : ℝ) / 8 ≤ (μ.toOuterMeasure Uall).toReal := by
    rw [hUall_mass]
    simp_rw [hU_mass, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc]
    exact hU_prob_ge
  by_cases hs1 : s_star ≤ 1
  · rw [hwin_eq]
    have h1s : 0 ≤ 1 - s_star := by linarith
    nlinarith
  · have hle1 : (G.pow m).winProb ha hb ≤ 1 := (G.pow m).winProb_le_one ha hb
    linarith

/-! ### Section 3.4: Exponential Soundness of `G_{β, q}^{⊗ k}` via Rao's Theorem -/

/-- Monotonicity of parallel repetition value: dropping coordinates cannot decrease game value. -/
theorem value_pow_le_of_le {X Y A B : Type*} [Finite X] [Finite Y] [Finite A] [Finite B]
    [Nonempty A] [Nonempty B] (G : TwoProverGame X Y A B) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    (G.pow n₂).value ≤ (G.pow n₁).value := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  obtain ⟨ha, hb, hval⟩ := (G.pow n₂).exists_winProb_eq_value
  rw [← hval]
  let ρ : PMF (Fin (n₂ - n₁) → X × Y) := pi fun _ => G.questions
  let mergeX (x : Fin n₁ → X) (r : Fin (n₂ - n₁) → X × Y) : Fin n₂ → X := fun i =>
    if hi : i.1 < n₁ then x ⟨i.1, hi⟩ else (r ⟨i.1 - n₁, by omega⟩).1
  let mergeY (y : Fin n₁ → Y) (r : Fin (n₂ - n₁) → X × Y) : Fin n₂ → Y := fun i =>
    if hi : i.1 < n₁ then y ⟨i.1, hi⟩ else (r ⟨i.1 - n₁, by omega⟩).2
  let ha' (x : Fin n₁ → X) (r : Fin (n₂ - n₁) → X × Y) : Fin n₁ → A :=
    fun i => ha (mergeX x r) ⟨i.1, lt_of_lt_of_le i.2 h⟩
  let hb' (y : Fin n₁ → Y) (r : Fin (n₂ - n₁) → X × Y) : Fin n₁ → B :=
    fun i => hb (mergeY y r) ⟨i.1, lt_of_lt_of_le i.2 h⟩
  have hshared := (G.pow n₁).winProb_shared_le_value ρ ha' hb'
  refine le_trans ?_ hshared
  let eSplit : (Fin n₂ → X × Y) ≃ (Fin n₁ → X × Y) × (Fin (n₂ - n₁) → X × Y) :=
    { toFun := fun q => (fun i => q ⟨i.1, lt_of_lt_of_le i.2 h⟩, fun j => q ⟨n₁ + j.1, by omega⟩)
      invFun := fun p i => if hi : i.1 < n₁ then p.1 ⟨i.1, hi⟩ else p.2 ⟨i.1 - n₁, by omega⟩
      left_inv := fun q => by
        funext i; dsimp only; split_ifs with hi
        · rfl
        · congr 1; exact Fin.ext (by dsimp only; omega)
      right_inv := fun ⟨p₁, p₂⟩ => Prod.ext
        (by funext i; simp [i.2])
        (by funext j; simp [show ¬ n₁ + j.1 < n₁ by omega]) }
  have hmap_lhs : (G.pow n₂).winProb ha hb =
      ∑ r : Fin (n₂ - n₁) → X × Y, (ρ r).toReal *
        ∑ q₁ : Fin n₁ → X × Y,
          if ∀ i : Fin n₂, G.accepts ((eSplit.symm (q₁, r)) i).1 ((eSplit.symm (q₁, r)) i).2
              (ha (fun k => ((eSplit.symm (q₁, r)) k).1) i)
              (hb (fun k => ((eSplit.symm (q₁, r)) k).2) i)
          then ((pi fun _ : Fin n₁ => G.questions) q₁).toReal else 0 := by
    rw [TwoProverGame.winProb]
    change (((pi fun _ : Fin n₂ => G.questions).map
      fun q => (fun i => (q i).1, fun i => (q i).2)).toOuterMeasure
      {z | (G.pow n₂).accepts z.1 z.2 (ha z.1) (hb z.2)}).toReal = _
    rw [PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
      ← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    have hfac : ((pi fun _ : Fin n₂ => G.questions) (eSplit.symm (q₁, r))).toReal =
        (ρ r).toReal * ((pi fun _ : Fin n₁ => G.questions) q₁).toReal := by
      simp only [ρ, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
      let f : Fin n₂ → ℝ := fun i => (G.questions (eSplit.symm (q₁, r) i)).toReal
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n₂ => i.1 < n₁) f,
        mul_comm]
      congr 1
      · refine Finset.prod_bij
          (fun (i : Fin n₂) (hi : i ∈ Finset.univ.filter fun i : Fin n₂ => ¬ i.1 < n₁) =>
            (⟨i.1 - n₁, by have := (Finset.mem_filter.1 hi).2; omega⟩ : Fin (n₂ - n₁)))
          (fun _ _ => Finset.mem_univ _)
          (fun a ha b hb heq => by
            have ha' := (Finset.mem_filter.1 ha).2; have hb' := (Finset.mem_filter.1 hb).2
            have hv : a.1 - n₁ = b.1 - n₁ := congrArg Fin.val heq
            exact Fin.ext (by omega))
          (fun j _ => ⟨⟨n₁ + j.1, by omega⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp only; omega⟩,
            Fin.ext (by dsimp only; omega)⟩)
          (fun i hi => by
            have hi' := (Finset.mem_filter.1 hi).2
            simp [f, eSplit, hi'])
      · refine Finset.prod_bij
          (fun (i : Fin n₂) (hi : i ∈ Finset.univ.filter fun i : Fin n₂ => i.1 < n₁) =>
            (⟨i.1, (Finset.mem_filter.1 hi).2⟩ : Fin n₁))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j _ => ⟨⟨j.1, lt_of_lt_of_le j.2 h⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
          (fun i hi => by
            have hi' := (Finset.mem_filter.1 hi).2
            simp [f, eSplit, hi'])
    have hmem : eSplit.symm (q₁, r) ∈
        (fun q : Fin n₂ → X × Y => (fun i => (q i).1, fun i => (q i).2)) ⁻¹'
          {z | (G.pow n₂).accepts z.1 z.2 (ha z.1) (hb z.2)} ↔
        ∀ i : Fin n₂, G.accepts ((eSplit.symm (q₁, r)) i).1 ((eSplit.symm (q₁, r)) i).2
          (ha (fun k => ((eSplit.symm (q₁, r)) k).1) i)
          (hb (fun k => ((eSplit.symm (q₁, r)) k).2) i) := Iff.rfl
    by_cases hA : ∀ i : Fin n₂, G.accepts ((eSplit.symm (q₁, r)) i).1 ((eSplit.symm (q₁, r)) i).2
        (ha (fun k => ((eSplit.symm (q₁, r)) k).1) i)
        (hb (fun k => ((eSplit.symm (q₁, r)) k).2) i)
    · rw [ite_eq_left (hmem.2 hA), ite_eq_left hA, hfac]
    · rw [ite_eq_right (mt hmem.1 hA), ite_eq_right hA, mul_zero]
  rw [hmap_lhs, PMF.toOuterMeasure_bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun r _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _))]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [ENNReal.toReal_mul, PMF.toOuterMeasure_map_apply, TwoProverGame.pow,
    PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q₁ _ => ?_) ENNReal.toReal_nonneg
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; apply h2
    intro i
    have hi := h1 ⟨i.1, lt_of_lt_of_le i.2 h⟩
    have hm1 : (fun k => ((eSplit.symm (q₁, r)) k).1) = mergeX (fun j => (q₁ j).1) r := by
      funext k; simp [eSplit, mergeX]; split_ifs <;> rfl
    have hm2 : (fun k => ((eSplit.symm (q₁, r)) k).2) = mergeY (fun j => (q₁ j).2) r := by
      funext k; simp [eSplit, mergeY]; split_ifs <;> rfl
    rw [hm1, hm2] at hi
    simpa [eSplit, i.2, ha', hb'] using hi
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- Regrouping parallel repetitions: `(G.pow (t * m)).value = ((G.pow m).pow t).value`. -/
theorem value_pow_mul {X Y A B : Type*} [Finite X] [Finite Y] [Finite A] [Finite B]
    [Nonempty A] [Nonempty B] (G : TwoProverGame X Y A B) (t m : ℕ) :
    (G.pow (t * m)).value = ((G.pow m).pow t).value := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  let eIdx : Fin t × Fin m ≃ Fin (t * m) := finProdFinEquiv
  let eX : (Fin (t * m) → X) ≃ (Fin t → Fin m → X) :=
    { toFun := fun f i j => f (eIdx (i, j))
      invFun := fun g k => g (eIdx.symm k).1 (eIdx.symm k).2
      left_inv := fun f => by funext k; simp
      right_inv := fun g => by funext i j; simp }
  let eY : (Fin (t * m) → Y) ≃ (Fin t → Fin m → Y) :=
    { toFun := fun f i j => f (eIdx (i, j))
      invFun := fun g k => g (eIdx.symm k).1 (eIdx.symm k).2
      left_inv := fun f => by funext k; simp
      right_inv := fun g => by funext i j; simp }
  let eA : (Fin (t * m) → A) ≃ (Fin t → Fin m → A) :=
    { toFun := fun f i j => f (eIdx (i, j))
      invFun := fun g k => g (eIdx.symm k).1 (eIdx.symm k).2
      left_inv := fun f => by funext k; simp
      right_inv := fun g => by funext i j; simp }
  let eB : (Fin (t * m) → B) ≃ (Fin t → Fin m → B) :=
    { toFun := fun f i j => f (eIdx (i, j))
      invFun := fun g k => g (eIdx.symm k).1 (eIdx.symm k).2
      left_inv := fun f => by funext k; simp
      right_inv := fun g => by funext i j; simp }
  have hwin (ha : (Fin (t * m) → X) → (Fin (t * m) → A))
      (hb : (Fin (t * m) → Y) → (Fin (t * m) → B)) :
      (G.pow (t * m)).winProb ha hb =
        ((G.pow m).pow t).winProb (fun x => eA (ha (eX.symm x))) (fun y => eB (hb (eY.symm y)))
          := by
    rw [TwoProverGame.winProb, TwoProverGame.winProb]
    let eQ : (Fin (t * m) → X × Y) ≃ (Fin t → Fin m → X × Y) :=
      { toFun := fun f i j => f (eIdx (i, j))
        invFun := fun g k => g (eIdx.symm k).1 (eIdx.symm k).2
        left_inv := fun f => by funext k; simp
        right_inv := fun g => by funext i j; simp }
    -- Both question distributions are `map`s of `pi` over `Fin (t*m)` vs `Fin t → Fin m`!
    have hq_eq : ((G.pow m).pow t).questions =
        (G.pow (t * m)).questions.map fun p => (eX p.1, eY p.2) := by
      ext ⟨x, y⟩
      simp only [TwoProverGame.pow, PMF.map_apply, tsum_fintype]
      -- Both equal `(∏ i j, G.questions (x i j, y i j))`!
      have hlhs :
          (∑ q : Fin t → (Fin m → X) × (Fin m → Y),
            if (x, y) = (fun i => (q i).1, fun i => (q i).2) then
              (pi fun _ : Fin t => (pi fun _ : Fin m => G.questions).map
                fun r => (fun j => (r j).1, fun j => (r j).2)) q else 0) =
          ∏ i : Fin t, ∏ j : Fin m, G.questions (x i j, y i j) := by
        rw [Finset.sum_eq_single (fun i => (x i, y i))]
        · simp only [↓reduceIte, Cslib.Probability.PMF.pi_apply]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (fun j => (x i j, y i j))]
          · simp [Cslib.Probability.PMF.pi_apply]
          · intro r _ hne; rw [ite_eq_right]; intro h; apply hne
            funext j; exact Prod.ext (congrFun (congrArg Prod.fst h).symm j)
              (congrFun (congrArg Prod.snd h).symm j)
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro q _ hne; rw [ite_eq_right]; intro h; apply hne
          funext i; exact Prod.ext (congrFun (congrArg Prod.fst h).symm i)
            (congrFun (congrArg Prod.snd h).symm i)
        · intro h; exact absurd (Finset.mem_univ _) h
      have hrhs :
          (∑ p : (Fin (t * m) → X) × (Fin (t * m) → Y),
            if (x, y) = (eX p.1, eY p.2) then
              (∑ r : Fin (t * m) → X × Y,
                if p = (fun k => (r k).1, fun k => (r k).2) then
                  (pi fun _ : Fin (t * m) => G.questions) r else 0) else 0) =
          ∏ i : Fin t, ∏ j : Fin m, G.questions (x i j, y i j) := by
        rw [Finset.sum_eq_single (eX.symm x, eY.symm y)]
        · simp only [Equiv.apply_symm_apply, ↓reduceIte]
          rw [Finset.sum_eq_single (fun k => (eX.symm x k, eY.symm y k))]
          · simp only [↓reduceIte, Cslib.Probability.PMF.pi_apply]
            rw [← Equiv.prod_comp eIdx, Fintype.prod_prod_type]
            refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
            simp [eX, eY]
          · intro r _ hne; rw [ite_eq_right]; intro h; apply hne
            funext k; exact Prod.ext (congrFun (congrArg Prod.fst h).symm k)
              (congrFun (congrArg Prod.snd h).symm k)
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro p _ hne; rw [ite_eq_right]; intro h; apply hne
          exact Prod.ext (eX.symm_apply_eq.2 (show x = eX p.1 from congrArg Prod.fst h)).symm
            (eY.symm_apply_eq.2 (show y = eY p.2 from congrArg Prod.snd h)).symm
        · intro h; exact absurd (Finset.mem_univ _) h
      convert hlhs.trans hrhs.symm
    rw [hq_eq, PMF.toOuterMeasure_map_apply]
    congr 2
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, TwoProverGame.pow, Equiv.symm_apply_apply]
    constructor
    · intro h i j; exact h (eIdx (i, j))
    · intro h k
      have hk := h (eIdx.symm k).1 (eIdx.symm k).2
      simpa [eX, eY, eA, eB] using hk
  apply le_antisymm
  · obtain ⟨ha, hb, hval⟩ := (G.pow (t * m)).exists_winProb_eq_value
    rw [← hval, hwin ha hb]
    exact ((G.pow m).pow t).winProb_le_value _ _
  · obtain ⟨ha, hb, hval⟩ := ((G.pow m).pow t).exists_winProb_eq_value
    rw [← hval]
    have h1 := hwin (fun x => eA.symm (ha (eX x))) (fun y => eB.symm (hb (eY y)))
    simp only [Equiv.apply_symm_apply] at h1
    rw [← h1]
    exact (G.pow (t * m)).winProb_le_value _ _

/-- **Section 3.4 Soundness**: If no assignment to `F` satisfies more than an `s*` fraction of
equations (`s* < 1`), then the `k`-fold parallel repetition `G_{β, q}^{⊗ k}` satisfies
`(G_{β, q}^{⊗ k}).value ≤
  Real.exp (- (((1 - s*) / 24) ^ 2 * ((k / outerBlockSize β q : ℕ) : ℝ) / 3200))`. -/
theorem smoothAdviceGame_pow_value_le {F : CSP Bool ℕ} (hF : F ≠ [])
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup)
    {β s_star : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hs1 : s_star ≤ 1) (q k : ℕ)
    (hs : 1 - F.unsatVal CSP.paritySem ≤ s_star) :
    ((smoothAdviceGame F hF h3 β hβ0.le hβ1 q).pow k).value ≤
      Real.exp (-(((1 - s_star) / 24) ^ 2 * ((k / outerBlockSize β q : ℕ) : ℝ) / 3200)) := by
  set G := smoothAdviceGame F hF h3 β hβ0.le hβ1 q
  set m := outerBlockSize β q
  set t := k / m
  have htm : t * m ≤ k := Nat.div_mul_le_self k m
  have hproj_m : IsProjectionGame (G.pow m) :=
    (isProjectionGame_smoothAdviceGame F hF h3 β hβ0.le hβ1 q).pow m
  have hval_m : (G.pow m).value ≤ 1 - (1 - s_star) / 24 :=
    smoothAdviceGame_pow_block_value_le hF h3 hβ0 hβ1 q hs
  have hε0 : 0 ≤ (1 - s_star) / 24 := by linarith
  have hε1 : (1 - s_star) / 24 ≤ 1 := by
    have hnn := CSP.unsatVal_nonneg (sem := CSP.paritySem) (F := F)
    have hle1 : F.unsatVal CSP.paritySem ≤ 1 := CSP.unsatVal_le_one CSP.paritySem F
    linarith
  calc (G.pow k).value ≤ (G.pow (t * m)).value := value_pow_le_of_le G htm
    _ = ((G.pow m).pow t).value := value_pow_mul G t m
    _ ≤ Real.exp (-(((1 - s_star) / 24) ^ 2 * (t : ℝ) / 3200)) :=
        proj_value_pow_le_of_value_le hproj_m hε0 hε1 hval_m t

end Papers.toc_v021a010
