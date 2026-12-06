module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Padraig Corcoran, Rhyd Lewis, "An Analysis
   of the Correctness and Computational Complexity of Path Planning in Payment Channel
   Networks", arXiv:2501.11419, https://arxiv.org/abs/2501.11419. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.SubsetSum
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2501_11419.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives

/-!
# NP-Hardness of Non-Consistent LN and Forbidden-Waiting TDN Path Planning

This module formalizes **Theorem 9** (`main.tex:288-293`) of Corcoran and Lewis (2025), proving
unconditionally under standard Lean axioms that when fee maps need not be consistent
(**Definition 1**), lowest-fee path planning in a Lightning Network (LN) — and equivalently
minimum-arrival-time path planning in a forbidden-waiting time-dependent network (TDN) — is
NP-hard.

## Main definitions

- `Papers.arxiv_2501_11419.StepFeeArc`: a directed arc equipped with a piecewise-constant
  threshold fee function `evalFee` and channel balance.
- `Papers.arxiv_2501_11419.LNPathInstance`: finite decision instance for integer-valued LN path
  planning, together with its binary/unary encoding `encLNPathInstance`.
- `Papers.arxiv_2501_11419.LNPathPlanning`,
  `Papers.arxiv_2501_11419.NonConsistentLNPathPlanning`, and
  `Papers.arxiv_2501_11419.TDNNoWaitPath`: the decision problems for feasible lowest-fee LN
  paths, strictly non-consistent LN instances, and forbidden-waiting TDN shortest paths.
- `Papers.arxiv_2501_11419.subsetSumToLN`: polynomial-time Karp reduction from `SubsetSum` to
  non-consistent LN path planning using a diamond-chain DAG with a single non-consistent volume-
  discount entry arc.

## Main results

- `Papers.arxiv_2501_11419.lnPathPlanning_iff_tdnNoWaitPath`: exact equivalence between
  `LNPathPlanning` and `TDNNoWaitPath` via `transposeTDN` and `withBarrier` (**Lemma 4**).
- `Papers.arxiv_2501_11419.subsetSumToLN_not_isConsistentFee`: every reduced instance is
  genuinely non-consistent.
- `Papers.arxiv_2501_11419.tdnNoWaitPath_npHard`: NP-hardness of forbidden-waiting TDN shortest
  path (Orda–Rom 1990; Zeitz 2023), proved unconditionally from `SubsetSum_npHard`.
- `Papers.arxiv_2501_11419.lnPathPlanning_npHard` and
  `Papers.arxiv_2501_11419.nonConsistentLNPathPlanning_npHard`:
  **Theorem 9** (`main.tex:288-293`).
-/

namespace Papers.arxiv_2501_11419

open Cslib.Complexity TauCeti Turing.MultiTapeTM
open scoped List

public section

/-! ## Finite Decision Instances and Binary/Unary Encodings -/

/-- A directed arc `(src, dst)` equipped with a two-piece threshold fee map
`a ↦ if a < threshold then lowFee else highFee` and channel balance `balance`. -/
@[ext]
structure StepFeeArc where
  /-- Tail vertex of the directed arc. -/
  src : ℕ
  /-- Head vertex of the directed arc. -/
  dst : ℕ
  /-- Fee-schedule threshold: amounts strictly below `threshold` pay `lowFee`. -/
  threshold : ℕ
  /-- Fee charged for amounts `a < threshold`. -/
  lowFee : ℕ
  /-- Fee charged for amounts `a ≥ threshold`. -/
  highFee : ℕ
  /-- Channel balance upper bound on the arc. -/
  balance : ℕ
  deriving DecidableEq, Repr

/-- Evaluate the piecewise-constant fee map of a `StepFeeArc` at amount `a`. -/
def StepFeeArc.evalFee (e : StepFeeArc) (a : ℕ) : ℕ :=
  if a < e.threshold then e.lowFee else e.highFee

@[simp]
theorem StepFeeArc.evalFee_of_lt (e : StepFeeArc) {a : ℕ} (h : a < e.threshold) :
    e.evalFee a = e.lowFee := by
  cases e
  exact ite_eq_left h

@[simp]
theorem StepFeeArc.evalFee_of_le (e : StepFeeArc) {a : ℕ} (h : e.threshold ≤ a) :
    e.evalFee a = e.highFee := by
  cases e
  exact ite_eq_right (Nat.not_lt.mpr h)

/-- Canonical bitstring encoding of `StepFeeArc`: vertex indices (`src`, `dst`) in unary and
numeric parameters (`threshold`, `lowFee`, `highFee`, `balance`) in binary. -/
def encStepFeeArc : StepFeeArc ↪ List Bool :=
  ⟨fun e =>
      encPair
        (encPair
          (encPair
            (encPair (encPair encUnary encUnary) encNat)
            encNat)
          encNat)
        encNat
        (((((e.src, e.dst), e.threshold), e.lowFee), e.highFee), e.balance),
    fun a b h => by
      have h1 := (encPair _ _).injective h
      cases a; cases b
      simpa [Prod.mk.injEq, StepFeeArc.mk.injEq, and_assoc] using h1⟩

/-- Finite decision instance for integer-valued LN path planning (`main.tex:288-290`): a directed
graph on vertices `0, ..., numVerts - 1` given by `arcs`, source `source`, destination `target`,
delivered amount `amount`, and maximum fee budget `budget`. -/
@[ext]
structure LNPathInstance where
  /-- Number of vertices `|V|`. -/
  numVerts : ℕ
  /-- List of directed arcs with step fee functions and balances. -/
  arcs : List StepFeeArc
  /-- Source vertex `s`. -/
  source : ℕ
  /-- Destination vertex `t`. -/
  target : ℕ
  /-- Delivered payment amount `a`. -/
  amount : ℕ
  /-- Upper bound on the total fee paid along the path. -/
  budget : ℕ
  deriving DecidableEq, Repr

/-- Canonical bitstring encoding of `LNPathInstance`: vertex counts/indices (`numVerts`, `source`,
`target`) in unary, `arcs` via `encList encStepFeeArc`, and `amount`/`budget` in binary. -/
def encLNPathInstance : LNPathInstance ↪ List Bool :=
  ⟨fun I =>
      encPair
        (encPair
          (encPair
            (encPair (encPair encUnary (encList encStepFeeArc)) encUnary)
            encUnary)
          encNat)
        encNat
        (((((I.numVerts, I.arcs), I.source), I.target), I.amount), I.budget),
    fun a b h => by
      have h1 := (encPair _ _).injective h
      cases a; cases b
      simpa [Prod.mk.injEq, LNPathInstance.mk.injEq, and_assoc] using h1⟩

/-- Underlying directed graph `G = (V, E)` of an `LNPathInstance`. -/
def LNPathInstance.toDigraph (I : LNPathInstance) : Digraph ℕ where
  Adj u v := (I.arcs.find? fun e => e.src == u && e.dst == v).isSome = true

/-- Finite integer fee map `f : E × ℕ → ℕ` of an `LNPathInstance`. -/
def LNPathInstance.toFee (I : LNPathInstance) (u v a : ℕ) : ℕ :=
  match I.arcs.find? fun e => e.src == u && e.dst == v with
  | some e => e.evalFee a
  | none => 0

/-- Channel balance map `b : E → ℕ` of an `LNPathInstance`. -/
def LNPathInstance.toBalance (I : LNPathInstance) (u v : ℕ) : ℕ :=
  match I.arcs.find? fun e => e.src == u && e.dst == v with
  | some e => e.balance
  | none => 0

/-- Associated forbidden-waiting time-dependent network on the transpose graph `G^T` with barrier
travel-time map `withBarrier I.toBalance I.toFee`. -/
abbrev LNPathInstance.toTransposeTDN (I : LNPathInstance) : TimeDependentNetwork ℕ ℕ :=
  transposeTDN I.toDigraph (withBarrier I.toBalance I.toFee)

/-- Decision problem for non-consistent LN path planning (**Theorem 9**, `main.tex:288-290`): does
there exist a feasible simple path from `I.source` to `I.target` delivering `I.amount` with total
fee at most `I.budget`? -/
def LNPathPlanning : Set LNPathInstance :=
  {I | ∃ p : ArrowWalk I.toDigraph.AdjHom I.source I.target,
    p.IsPath ∧ lnWalkFeasible I.toFee I.toBalance p I.amount ∧
      lnWalkFee I.toFee p I.amount ≤ I.budget}

/-- Decision problem restricted explicitly to strictly non-consistent LN instances
(`¬ IsConsistentFee I.toDigraph I.toFee`). -/
def NonConsistentLNPathPlanning : Set LNPathInstance :=
  {I | ¬ IsConsistentFee I.toDigraph I.toFee ∧ I ∈ LNPathPlanning}

/-- Decision problem for forbidden-waiting TDN shortest path on `I.toTransposeTDN`
(Orda–Rom 1990; Zeitz 2023; `main.tex:292`): does there exist a simple path from `I.target` to
`I.source` departing at time `I.amount` and arriving by time `I.amount + I.budget`? -/
def TDNNoWaitPath : Set LNPathInstance :=
  {I | ∃ q : ArrowWalk I.toTransposeTDN.graph.AdjHom I.target I.source,
    q.IsPath ∧ tdnArrivalTime I.toTransposeTDN q (I.amount : WithTop ℕ) ≤
      ((I.amount + I.budget : ℕ) : WithTop ℕ)}

/-- Exact decision-level equivalence between `LNPathPlanning` and `TDNNoWaitPath` via
**Lemma 4** (`tdnArrivalTime_transposeTDN_walkReverse`, `lnExtAmount_withBarrier`). -/
theorem lnPathPlanning_iff_tdnNoWaitPath (I : LNPathInstance) :
    I ∈ LNPathPlanning ↔ I ∈ TDNNoWaitPath := by
  constructor
  · rintro ⟨p, hpath, hfeas, hfee⟩
    refine ⟨walkReverse p, (isPath_walkReverse_iff p).mpr hpath, ?_⟩
    change tdnArrivalTime (transposeTDN I.toDigraph (withBarrier I.toBalance I.toFee))
        (walkReverse p) (I.amount : WithTop ℕ) ≤ ((I.amount + I.budget : ℕ) : WithTop ℕ)
    rw [tdnArrivalTime_transposeTDN_walkReverse]
    have hcoe : (I.amount : WithTop ℕ) = WithTop.some I.amount := rfl
    have hcoeB : ((I.amount + I.budget : ℕ) : WithTop ℕ) = WithTop.some (I.amount + I.budget) := rfl
    rw [hcoe, (lnExtAmount_withBarrier I.toBalance I.toFee p I.amount).1 hfeas, hcoeB]
    have hreq : lnRequiredAmount I.toFee p I.amount ≤ I.amount + I.budget := by
      rw [lnWalkFee_eq_sub] at hfee
      have hge := le_lnRequiredAmount I.toFee p I.amount
      omega
    exact WithTop.coe_le_coe.mpr hreq
  · rintro ⟨q, hpath, harr⟩
    let p : ArrowWalk I.toDigraph.AdjHom I.source I.target :=
      (walkReverseEquiv I.toDigraph I.source I.target).symm q
    have hrev : walkReverse p = q := by
      rw [← walkReverseEquiv_apply]
      exact (walkReverseEquiv I.toDigraph I.source I.target).apply_symm_apply q
    have hp_path : p.IsPath := (isPath_walkReverse_iff p).mp (by rwa [hrev])
    have hext : lnExtAmount (withBarrier I.toBalance I.toFee) p (I.amount : WithTop ℕ) ≤
        ((I.amount + I.budget : ℕ) : WithTop ℕ) := by
      rw [← tdnArrivalTime_transposeTDN_walkReverse, hrev]
      exact harr
    have hcoe : (I.amount : WithTop ℕ) = WithTop.some I.amount := rfl
    have hcoeB : ((I.amount + I.budget : ℕ) : WithTop ℕ) = WithTop.some (I.amount + I.budget) := rfl
    have hfeas : lnWalkFeasible I.toFee I.toBalance p I.amount := by
      by_contra hnf
      rw [hcoe, (lnExtAmount_withBarrier I.toBalance I.toFee p I.amount).2 hnf, hcoeB] at hext
      exact absurd (WithTop.top_le_iff.mp hext) WithTop.coe_ne_top
    have hreq_le : lnRequiredAmount I.toFee p I.amount ≤ I.amount + I.budget := by
      rw [hcoe, (lnExtAmount_withBarrier I.toBalance I.toFee p I.amount).1 hfeas, hcoeB] at hext
      exact WithTop.coe_le_coe.mp hext
    refine ⟨p, hp_path, hfeas, ?_⟩
    rw [lnWalkFee_eq_sub]
    omega

/-! ## Polynomial-Time Karp Reduction from `SubsetSum` -/

/-- The four constant-fee arcs of the `i`-th diamond gadget encoding candidate weight `w`:
an "include" branch `1 + 3*i → 2 + 3*i → 4 + 3*i` of fee `w + 0` and a "skip" branch
`1 + 3*i → 3 + 3*i → 4 + 3*i` of fee `0 + 0`, all with balance `B`. -/
def subsetSumGadgetArcs (B w i : ℕ) : List StepFeeArc :=
  [⟨1 + 3 * i, 2 + 3 * i, 0, 0, w, B⟩,
   ⟨2 + 3 * i, 4 + 3 * i, 0, 0, 0, B⟩,
   ⟨1 + 3 * i, 3 + 3 * i, 0, 0, 0, B⟩,
   ⟨3 + 3 * i, 4 + 3 * i, 0, 0, 0, B⟩]

/-- The single non-consistent volume-discount entry arc `0 → 1` charging fee `T + 2` for
amounts `< 1 + T` and fee `0` for amounts `≥ 1 + T`. -/
def subsetSumEntryArc (T B : ℕ) : StepFeeArc :=
  ⟨0, 1, 1 + T, T + 2, 0, B⟩

/-- Polynomial-time Karp reduction mapping a `SubsetSumInstance` `x` to an `LNPathInstance`
whose fee map is strictly non-consistent and which has a feasible path of fee `≤ x.target`
if and only if `x ∈ SubsetSum`. -/
def subsetSumToLN (x : SubsetSumInstance) : LNPathInstance where
  numVerts := 3 * x.numbers.length + 2
  arcs :=
    subsetSumEntryArc x.target (1 + x.numbers.sum) ::
      x.numbers.zipIdx.flatMap (fun p => subsetSumGadgetArcs (1 + x.numbers.sum) p.1 p.2)
  source := 0
  target := 1 + 3 * x.numbers.length
  amount := 1
  budget := x.target

/-! ### Arc-lookup, Acyclicity, and Non-Consistency Properties -/

private theorem find?_eq_some_of_mem_unique {arcs : List StepFeeArc} {e : StepFeeArc}
    (he : e ∈ arcs)
    (huniq : ∀ e' ∈ arcs, e'.src = e.src → e'.dst = e.dst → e' = e) :
    arcs.find? (fun a => a.src == e.src && a.dst == e.dst) = some e := by
  induction arcs with
  | nil => cases he
  | cons a as ih =>
    simp only [List.find?]
    by_cases hmatch : (a.src == e.src && a.dst == e.dst) = true
    · simp only [hmatch]
      have hsd : a.src = e.src ∧ a.dst = e.dst := by
        simpa [Bool.and_eq_true, beq_iff_eq] using hmatch
      exact congrArg some (huniq a (List.mem_cons_self) hsd.1 hsd.2)
    · have hfalse : (a.src == e.src && a.dst == e.dst) = false := Bool.eq_false_iff.mpr hmatch
      simp only [hfalse]
      have he' : e ∈ as := by
        rcases List.mem_cons.mp he with rfl | hmem
        · exfalso; exact hmatch (by simp)
        · exact hmem
      exact ih he' (fun e' he'' => huniq e' (List.mem_cons_of_mem a he''))

private theorem mem_subsetSumToLN_arcs_iff (x : SubsetSumInstance) (e : StepFeeArc) :
    e ∈ (subsetSumToLN x).arcs ↔
      e = subsetSumEntryArc x.target (1 + x.numbers.sum) ∨
      ∃ (i : ℕ) (hi : i < x.numbers.length),
        e ∈ subsetSumGadgetArcs (1 + x.numbers.sum) x.numbers[i] i := by
  simp only [subsetSumToLN, List.mem_cons, List.mem_flatMap, Prod.exists]
  constructor
  · rintro (rfl | ⟨w, i, hmem, hgad⟩)
    · exact Or.inl rfl
    · rw [List.mem_zipIdx_iff_getElem?] at hmem
      have hi : i < x.numbers.length := by
        by_contra hge
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hmem
        simp at hmem
      rw [List.getElem?_eq_getElem hi] at hmem
      have hw : w = x.numbers[i] := Option.some.inj hmem.symm
      subst hw
      exact Or.inr ⟨i, hi, hgad⟩
  · rintro (rfl | ⟨i, hi, hgad⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨x.numbers[i], i, ?_, hgad⟩
      rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hi]

private theorem subsetSumToLN_arc_unique (x : SubsetSumInstance)
    {e₁ e₂ : StepFeeArc} (h₁ : e₁ ∈ (subsetSumToLN x).arcs) (h₂ : e₂ ∈ (subsetSumToLN x).arcs)
    (hs : e₁.src = e₂.src) (hd : e₁.dst = e₂.dst) : e₁ = e₂ := by
  rw [mem_subsetSumToLN_arcs_iff] at h₁ h₂
  rcases h₁ with rfl | ⟨i, hi, hg₁⟩ <;> rcases h₂ with rfl | ⟨j, hj, hg₂⟩
  · rfl
  · simp only [subsetSumGadgetArcs, List.mem_cons, List.not_mem_nil, or_false] at hg₂
    rcases hg₂ with rfl | rfl | rfl | rfl <;> (simp only [subsetSumEntryArc] at hs hd; omega)
  · simp only [subsetSumGadgetArcs, List.mem_cons, List.not_mem_nil, or_false] at hg₁
    rcases hg₁ with rfl | rfl | rfl | rfl <;> (simp only [subsetSumEntryArc] at hs hd; omega)
  · simp only [subsetSumGadgetArcs, List.mem_cons, List.not_mem_nil, or_false] at hg₁ hg₂
    rcases hg₁ with rfl | rfl | rfl | rfl <;> rcases hg₂ with rfl | rfl | rfl | rfl <;>
      (simp only at hs hd; first | omega | (obtain rfl : i = j := (by omega); rfl))

private theorem subsetSumToLN_find?_eq_some (x : SubsetSumInstance) {e : StepFeeArc}
    (he : e ∈ (subsetSumToLN x).arcs) :
    (subsetSumToLN x).arcs.find? (fun a => a.src == e.src && a.dst == e.dst) = some e :=
  find?_eq_some_of_mem_unique he (fun _ he' hs hd => subsetSumToLN_arc_unique x he' he hs hd)

private theorem subsetSumToLN_adj_iff (x : SubsetSumInstance) (u v : ℕ) :
    (subsetSumToLN x).toDigraph.Adj u v ↔
      ∃ e ∈ (subsetSumToLN x).arcs, e.src = u ∧ e.dst = v := by
  simp only [LNPathInstance.toDigraph]
  constructor
  · intro h
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp h
    have hmem := List.mem_of_find?_eq_some he
    have hpred := List.find?_some he
    have hsd : e.src = u ∧ e.dst = v := by
      simpa [Bool.and_eq_true, beq_iff_eq] using hpred
    exact ⟨e, hmem, hsd.1, hsd.2⟩
  · rintro ⟨e, he, rfl, rfl⟩
    rw [subsetSumToLN_find?_eq_some x he]
    rfl

private theorem subsetSumToLN_adj_lt (x : SubsetSumInstance) {u v : ℕ}
    (h : (subsetSumToLN x).toDigraph.Adj u v) : u < v := by
  obtain ⟨e, he, rfl, rfl⟩ := (subsetSumToLN_adj_iff x u v).mp h
  rw [mem_subsetSumToLN_arcs_iff] at he
  rcases he with rfl | ⟨i, _, hgad⟩
  · simp [subsetSumEntryArc]
  · simp only [subsetSumGadgetArcs, List.mem_cons, List.not_mem_nil, or_false] at hgad
    rcases hgad with rfl | rfl | rfl | rfl <;> simp

private theorem vertices_le_end_of_adj_lt {G : Digraph ℕ} (hlt : ∀ {u v}, G.Adj u v → u < v)
    {s t : ℕ} (p : ArrowWalk G.AdjHom s t) :
    ∀ w ∈ p.vertices, w ≤ t := by
  induction p with
  | nil =>
    intro w hw
    change w ∈ (ArrowWalk.nil s : ArrowWalk G.AdjHom s s).vertices at hw
    simp only [ArrowWalk.vertices_nil, List.mem_singleton] at hw
    omega
  | @cons u v p e ih =>
    intro w hw
    change w ∈ (ArrowWalk.cons p e).vertices at hw
    rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append, List.mem_singleton] at hw
    have huv : u < v := hlt e.down
    rcases hw with hp | rfl
    · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (ih w hp) huv)
    · exact le_rfl

private theorem isPath_of_adj_lt {G : Digraph ℕ} (hlt : ∀ {u v}, G.Adj u v → u < v)
    {s t : ℕ} (p : ArrowWalk G.AdjHom s t) : p.IsPath := by
  rw [ArrowWalk.isPath_def]
  induction p with
  | nil =>
    change (ArrowWalk.nil s : ArrowWalk G.AdjHom s s).vertices.Nodup
    simp
  | @cons u v p e ih =>
    change (ArrowWalk.cons p e).vertices.Nodup
    rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.nodup_append]
    refine ⟨ih, List.nodup_singleton v, fun w hw w' hw' hww' => ?_⟩
    rw [List.mem_singleton] at hw'
    have hle := vertices_le_end_of_adj_lt hlt p w hw
    have huv : u < v := hlt e.down
    omega

private theorem le_of_arrowWalk_adj_lt {G : Digraph ℕ} (hlt : ∀ {u v}, G.Adj u v → u < v)
    {s t : ℕ} (p : ArrowWalk G.AdjHom s t) : s ≤ t := by
  have hs : s ∈ p.vertices := by
    induction p with
    | nil =>
      change s ∈ (ArrowWalk.nil s : ArrowWalk G.AdjHom s s).vertices
      simp
    | cons p e ih =>
      change s ∈ (ArrowWalk.cons p e).vertices
      rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
      exact Or.inl ih
  exact vertices_le_end_of_adj_lt hlt p s hs

private theorem eq_nil_of_adj_lt {G : Digraph ℕ} (hlt : ∀ {u v}, G.Adj u v → u < v)
    {s : ℕ} (p : ArrowWalk G.AdjHom s s) : p = ArrowWalk.nil s := by
  cases p with
  | nil => rfl
  | @cons u _ q e =>
    exfalso
    have hsu := le_of_arrowWalk_adj_lt hlt q
    have hus := hlt e.down
    omega

private theorem subsetSumToLN_entry_adj (x : SubsetSumInstance) :
    (subsetSumToLN x).toDigraph.Adj 0 1 := by
  rw [subsetSumToLN_adj_iff]
  exact ⟨subsetSumEntryArc x.target (1 + x.numbers.sum),
    (mem_subsetSumToLN_arcs_iff x _).mpr (Or.inl rfl), rfl, rfl⟩

private theorem subsetSumToLN_entry_fee (x : SubsetSumInstance) (a : ℕ) :
    (subsetSumToLN x).toFee 0 1 a =
      if a < 1 + x.target then x.target + 2 else 0 := by
  have he : subsetSumEntryArc x.target (1 + x.numbers.sum) ∈ (subsetSumToLN x).arcs :=
    (mem_subsetSumToLN_arcs_iff x _).mpr (Or.inl rfl)
  have hfind : (subsetSumToLN x).arcs.find? (fun e => e.src == 0 && e.dst == 1) =
      some (subsetSumEntryArc x.target (1 + x.numbers.sum)) :=
    subsetSumToLN_find?_eq_some x he
  simp only [LNPathInstance.toFee, hfind, StepFeeArc.evalFee, subsetSumEntryArc]

private theorem subsetSumToLN_entry_balance (x : SubsetSumInstance) :
    (subsetSumToLN x).toBalance 0 1 = 1 + x.numbers.sum := by
  have he : subsetSumEntryArc x.target (1 + x.numbers.sum) ∈ (subsetSumToLN x).arcs :=
    (mem_subsetSumToLN_arcs_iff x _).mpr (Or.inl rfl)
  have hfind : (subsetSumToLN x).arcs.find? (fun e => e.src == 0 && e.dst == 1) =
      some (subsetSumEntryArc x.target (1 + x.numbers.sum)) :=
    subsetSumToLN_find?_eq_some x he
  simp only [LNPathInstance.toBalance, hfind, subsetSumEntryArc]

/-- Every reduced instance `subsetSumToLN x` has a genuinely non-consistent fee map (violated on
the entry arc `0 → 1` at amounts `x.target ≤ x.target + 1`). -/
theorem subsetSumToLN_not_isConsistentFee (x : SubsetSumInstance) :
    ¬ IsConsistentFee (subsetSumToLN x).toDigraph (subsetSumToLN x).toFee := by
  intro hcons
  have hineq := isConsistentFee_iff.mp hcons (subsetSumToLN_entry_adj x) (Nat.le_succ x.target)
  rw [subsetSumToLN_entry_fee, subsetSumToLN_entry_fee] at hineq
  have h1 : x.target < 1 + x.target := by omega
  have h2 : ¬ x.target + 1 < 1 + x.target := by omega
  rw [ite_eq_left h1, ite_eq_right h2] at hineq
  omega

private theorem subsetSumToLN_gadget_adj₁ (x : SubsetSumInstance) {i : ℕ}
    (hi : i < x.numbers.length) :
    (subsetSumToLN x).toDigraph.Adj (1 + 3 * i) (2 + 3 * i) := by
  rw [subsetSumToLN_adj_iff]
  refine ⟨⟨1 + 3 * i, 2 + 3 * i, 0, 0, x.numbers[i], 1 + x.numbers.sum⟩, ?_, rfl, rfl⟩
  rw [mem_subsetSumToLN_arcs_iff]
  exact Or.inr ⟨i, hi, by simp [subsetSumGadgetArcs]⟩

private theorem subsetSumToLN_gadget_adj₂ (x : SubsetSumInstance) {i : ℕ}
    (hi : i < x.numbers.length) :
    (subsetSumToLN x).toDigraph.Adj (2 + 3 * i) (4 + 3 * i) := by
  rw [subsetSumToLN_adj_iff]
  refine ⟨⟨2 + 3 * i, 4 + 3 * i, 0, 0, 0, 1 + x.numbers.sum⟩, ?_, rfl, rfl⟩
  rw [mem_subsetSumToLN_arcs_iff]
  exact Or.inr ⟨i, hi, by simp [subsetSumGadgetArcs]⟩

private theorem subsetSumToLN_gadget_adj₃ (x : SubsetSumInstance) {i : ℕ}
    (hi : i < x.numbers.length) :
    (subsetSumToLN x).toDigraph.Adj (1 + 3 * i) (3 + 3 * i) := by
  rw [subsetSumToLN_adj_iff]
  refine ⟨⟨1 + 3 * i, 3 + 3 * i, 0, 0, 0, 1 + x.numbers.sum⟩, ?_, rfl, rfl⟩
  rw [mem_subsetSumToLN_arcs_iff]
  exact Or.inr ⟨i, hi, by simp [subsetSumGadgetArcs]⟩

private theorem subsetSumToLN_gadget_adj₄ (x : SubsetSumInstance) {i : ℕ}
    (hi : i < x.numbers.length) :
    (subsetSumToLN x).toDigraph.Adj (3 + 3 * i) (4 + 3 * i) := by
  rw [subsetSumToLN_adj_iff]
  refine ⟨⟨3 + 3 * i, 4 + 3 * i, 0, 0, 0, 1 + x.numbers.sum⟩, ?_, rfl, rfl⟩
  rw [mem_subsetSumToLN_arcs_iff]
  exact Or.inr ⟨i, hi, by simp [subsetSumGadgetArcs]⟩

private theorem subsetSumToLN_gadget_fee₁ (x : SubsetSumInstance) {i : ℕ}
    (hi : i < x.numbers.length) (a : ℕ) :
    (subsetSumToLN x).toFee (1 + 3 * i) (2 + 3 * i) a = x.numbers[i] := by
  have he : (⟨1 + 3 * i, 2 + 3 * i, 0, 0, x.numbers[i], 1 + x.numbers.sum⟩ : StepFeeArc) ∈
      (subsetSumToLN x).arcs :=
    (mem_subsetSumToLN_arcs_iff x _).mpr (Or.inr ⟨i, hi, by simp [subsetSumGadgetArcs]⟩)
  simp only [LNPathInstance.toFee, subsetSumToLN_find?_eq_some x he, StepFeeArc.evalFee,
    Nat.not_lt_zero, ↓reduceIte]

private theorem subsetSumToLN_gadget_fee₂ (x : SubsetSumInstance) {i : ℕ}
    (hi : i < x.numbers.length) (a : ℕ) :
    (subsetSumToLN x).toFee (2 + 3 * i) (4 + 3 * i) a = 0 := by
  have he : (⟨2 + 3 * i, 4 + 3 * i, 0, 0, 0, 1 + x.numbers.sum⟩ : StepFeeArc) ∈
      (subsetSumToLN x).arcs :=
    (mem_subsetSumToLN_arcs_iff x _).mpr (Or.inr ⟨i, hi, by simp [subsetSumGadgetArcs]⟩)
  simp only [LNPathInstance.toFee, subsetSumToLN_find?_eq_some x he, StepFeeArc.evalFee,
    Nat.not_lt_zero, ↓reduceIte]

private theorem subsetSumToLN_gadget_fee₃ (x : SubsetSumInstance) {i : ℕ}
    (hi : i < x.numbers.length) (a : ℕ) :
    (subsetSumToLN x).toFee (1 + 3 * i) (3 + 3 * i) a = 0 := by
  have he : (⟨1 + 3 * i, 3 + 3 * i, 0, 0, 0, 1 + x.numbers.sum⟩ : StepFeeArc) ∈
      (subsetSumToLN x).arcs :=
    (mem_subsetSumToLN_arcs_iff x _).mpr (Or.inr ⟨i, hi, by simp [subsetSumGadgetArcs]⟩)
  simp only [LNPathInstance.toFee, subsetSumToLN_find?_eq_some x he, StepFeeArc.evalFee,
    Nat.not_lt_zero, ↓reduceIte]

private theorem subsetSumToLN_gadget_fee₄ (x : SubsetSumInstance) {i : ℕ}
    (hi : i < x.numbers.length) (a : ℕ) :
    (subsetSumToLN x).toFee (3 + 3 * i) (4 + 3 * i) a = 0 := by
  have he : (⟨3 + 3 * i, 4 + 3 * i, 0, 0, 0, 1 + x.numbers.sum⟩ : StepFeeArc) ∈
      (subsetSumToLN x).arcs :=
    (mem_subsetSumToLN_arcs_iff x _).mpr (Or.inr ⟨i, hi, by simp [subsetSumGadgetArcs]⟩)
  simp only [LNPathInstance.toFee, subsetSumToLN_find?_eq_some x he, StepFeeArc.evalFee,
    Nat.not_lt_zero, ↓reduceIte]

private theorem subsetSumToLN_balance_of_adj (x : SubsetSumInstance) {u v : ℕ}
    (h : (subsetSumToLN x).toDigraph.Adj u v) :
    (subsetSumToLN x).toBalance u v = 1 + x.numbers.sum := by
  obtain ⟨e, he, rfl, rfl⟩ := (subsetSumToLN_adj_iff x u v).mp h
  have hfind := subsetSumToLN_find?_eq_some x he
  simp only [LNPathInstance.toBalance, hfind]
  rw [mem_subsetSumToLN_arcs_iff] at he
  rcases he with rfl | ⟨i, _, hgad⟩
  · rfl
  · simp only [subsetSumGadgetArcs, List.mem_cons, List.not_mem_nil, or_false] at hgad
    rcases hgad with rfl | rfl | rfl | rfl <;> rfl

private theorem subsetSumToLN_pred_one (x : SubsetSumInstance) {u : ℕ}
    (h : (subsetSumToLN x).toDigraph.Adj u 1) : u = 0 := by
  obtain ⟨e, he, rfl, hd⟩ := (subsetSumToLN_adj_iff x u 1).mp h
  rw [mem_subsetSumToLN_arcs_iff] at he
  rcases he with rfl | ⟨i, _, hgad⟩
  · rfl
  · simp only [subsetSumGadgetArcs, List.mem_cons, List.not_mem_nil, or_false] at hgad
    rcases hgad with rfl | rfl | rfl | rfl <;> simp at hd <;> omega

private theorem subsetSumToLN_pred_branch₁ (x : SubsetSumInstance) {u k : ℕ}
    (h : (subsetSumToLN x).toDigraph.Adj u (2 + 3 * k)) : u = 1 + 3 * k := by
  obtain ⟨e, he, rfl, hd⟩ := (subsetSumToLN_adj_iff x u (2 + 3 * k)).mp h
  rw [mem_subsetSumToLN_arcs_iff] at he
  rcases he with rfl | ⟨i, _, hgad⟩
  · simp only [subsetSumEntryArc] at hd; omega
  · simp only [subsetSumGadgetArcs, List.mem_cons, List.not_mem_nil, or_false] at hgad
    rcases hgad with rfl | rfl | rfl | rfl <;> (simp only at hd ⊢; omega)

private theorem subsetSumToLN_pred_branch₂ (x : SubsetSumInstance) {u k : ℕ}
    (h : (subsetSumToLN x).toDigraph.Adj u (3 + 3 * k)) : u = 1 + 3 * k := by
  obtain ⟨e, he, rfl, hd⟩ := (subsetSumToLN_adj_iff x u (3 + 3 * k)).mp h
  rw [mem_subsetSumToLN_arcs_iff] at he
  rcases he with rfl | ⟨i, _, hgad⟩
  · simp only [subsetSumEntryArc] at hd; omega
  · simp only [subsetSumGadgetArcs, List.mem_cons, List.not_mem_nil, or_false] at hgad
    rcases hgad with rfl | rfl | rfl | rfl <;> (simp only at hd ⊢; omega)

private theorem subsetSumToLN_pred_join (x : SubsetSumInstance) {u k : ℕ}
    (h : (subsetSumToLN x).toDigraph.Adj u (4 + 3 * k)) :
    u = 2 + 3 * k ∨ u = 3 + 3 * k := by
  obtain ⟨e, he, rfl, hd⟩ := (subsetSumToLN_adj_iff x u (4 + 3 * k)).mp h
  rw [mem_subsetSumToLN_arcs_iff] at he
  rcases he with rfl | ⟨i, _, hgad⟩
  · simp only [subsetSumEntryArc] at hd; omega
  · simp only [subsetSumGadgetArcs, List.mem_cons, List.not_mem_nil, or_false] at hgad
    rcases hgad with rfl | rfl | rfl | rfl <;> (simp only at hd ⊢; omega)

/-! ### Correctness of the `SubsetSum` Reduction -/

private theorem arrowWalk_cases_ne {G : Digraph ℕ} {s t : ℕ} (hne : s ≠ t)
    (p : ArrowWalk G.AdjHom s t) :
    ∃ (u : ℕ) (q : ArrowWalk G.AdjHom s u) (e : G.AdjHom u t), p = ArrowWalk.cons q e := by
  cases p with
  | nil => exact absurd rfl hne
  | cons q e => exact ⟨_, q, e, rfl⟩

private theorem walk_to_sublist (x : SubsetSumInstance) :
    ∀ k ≤ x.numbers.length, ∀ (p : ArrowWalk (subsetSumToLN x).toDigraph.AdjHom 0 (1 + 3 * k))
      (a : ℕ), ∃ s, s <+ x.numbers.take k ∧
        lnRequiredAmount (subsetSumToLN x).toFee p a =
          (a + s.sum) + (subsetSumToLN x).toFee 0 1 (a + s.sum) := by
  intro k hk
  induction k with
  | zero =>
    intro p a
    obtain ⟨u, q, e, rfl⟩ := arrowWalk_cases_ne (by omega) p
    have hu : u = 0 := subsetSumToLN_pred_one x e.down
    subst hu
    have hq : q = ArrowWalk.nil 0 := eq_nil_of_adj_lt (subsetSumToLN_adj_lt x) q
    subst hq
    refine ⟨[], List.nil_sublist _, ?_⟩
    rw [lnRequiredAmount_cons, lnRequiredAmount_nil]
    simp
  | succ k ih =>
    intro p a
    have hk_lt : k < x.numbers.length := Nat.lt_of_succ_le hk
    have h4 : 1 + 3 * (k + 1) = 4 + 3 * k := by omega
    revert p
    rw [h4]
    intro p
    obtain ⟨u, q₁, e₂, rfl⟩ := arrowWalk_cases_ne (by omega) p
    rcases subsetSumToLN_pred_join x e₂.down with rfl | rfl
    · obtain ⟨v, q₀, e₁, rfl⟩ := arrowWalk_cases_ne (by omega) q₁
      have hv : v = 1 + 3 * k := subsetSumToLN_pred_branch₁ x e₁.down
      subst hv
      obtain ⟨s, hs, hreq⟩ := ih (Nat.le_of_lt hk_lt) q₀ (a + x.numbers[k])
      refine ⟨s ++ [x.numbers[k]], ?_, ?_⟩
      · rw [List.take_succ_eq_append_getElem hk_lt]
        exact hs.append (List.Sublist.refl _)
      · rw [lnRequiredAmount_cons, subsetSumToLN_gadget_fee₂ x hk_lt, add_zero,
          lnRequiredAmount_cons, subsetSumToLN_gadget_fee₁ x hk_lt, hreq]
        have hcomm : a + x.numbers[k] + s.sum = a + (s ++ [x.numbers[k]]).sum := by
          simp only [List.sum_append, List.sum_singleton]; omega
        rw [hcomm]
    · obtain ⟨v, q₀, e₁, rfl⟩ := arrowWalk_cases_ne (by omega) q₁
      have hv : v = 1 + 3 * k := subsetSumToLN_pred_branch₂ x e₁.down
      subst hv
      obtain ⟨s, hs, hreq⟩ := ih (Nat.le_of_lt hk_lt) q₀ a
      refine ⟨s, ?_, ?_⟩
      · rw [List.take_succ_eq_append_getElem hk_lt]
        exact hs.trans (List.sublist_append_left _ _)
      · rw [lnRequiredAmount_cons, subsetSumToLN_gadget_fee₄ x hk_lt, add_zero,
          lnRequiredAmount_cons, subsetSumToLN_gadget_fee₃ x hk_lt, add_zero, hreq]

private theorem sublist_to_walk (x : SubsetSumInstance) :
    ∀ k ≤ x.numbers.length, ∀ s, s <+ x.numbers.take k →
      ∃ p : ArrowWalk (subsetSumToLN x).toDigraph.AdjHom 0 (1 + 3 * k),
        ∀ a : ℕ, a + (x.numbers.take k).sum ≤ 1 + x.numbers.sum →
          lnWalkFeasible (subsetSumToLN x).toFee (subsetSumToLN x).toBalance p a ∧
          lnRequiredAmount (subsetSumToLN x).toFee p a =
            (a + s.sum) + (subsetSumToLN x).toFee 0 1 (a + s.sum) := by
  intro k hk
  induction k with
  | zero =>
    intro s hs
    simp only [List.take_zero, List.sublist_nil] at hs
    subst hs
    refine ⟨ArrowWalk.cons (ArrowWalk.nil 0) ⟨subsetSumToLN_entry_adj x⟩, fun a ha => ?_⟩
    simp only [List.take_zero, List.sum_nil, add_zero] at ha ⊢
    rw [lnWalkFeasible_cons, lnWalkFeasible_nil, subsetSumToLN_entry_balance,
      lnRequiredAmount_cons, lnRequiredAmount_nil]
    exact ⟨⟨ha, trivial⟩, rfl⟩
  | succ k ih =>
    intro s hs
    have hk_lt : k < x.numbers.length := Nat.lt_of_succ_le hk
    rw [List.take_succ_eq_append_getElem hk_lt] at hs
    obtain ⟨s₁, s₂, rfl, hs₁, hs₂⟩ := List.sublist_append_iff.mp hs
    obtain ⟨q₀, hq₀⟩ := ih (Nat.le_of_lt hk_lt) s₁ hs₁
    have h4 : 1 + 3 * (k + 1) = 4 + 3 * k := by omega
    rw [h4]
    have hs₂_cases : s₂ = [] ∨ s₂ = [x.numbers[k]] := by
      rw [List.sublist_singleton] at hs₂
      exact hs₂
    rcases hs₂_cases with rfl | rfl
    · refine ⟨ArrowWalk.cons (ArrowWalk.cons q₀ ⟨subsetSumToLN_gadget_adj₃ x hk_lt⟩)
          ⟨subsetSumToLN_gadget_adj₄ x hk_lt⟩, fun a ha => ?_⟩
      rw [List.take_succ_eq_append_getElem hk_lt, List.sum_append, List.sum_singleton] at ha
      have ha' : a + (x.numbers.take k).sum ≤ 1 + x.numbers.sum := by omega
      obtain ⟨hfeas₀, hreq₀⟩ := hq₀ a ha'
      refine ⟨?_, ?_⟩
      · rw [lnWalkFeasible_cons, subsetSumToLN_balance_of_adj x (subsetSumToLN_gadget_adj₄ x hk_lt),
          subsetSumToLN_gadget_fee₄ x hk_lt, add_zero, lnWalkFeasible_cons,
          subsetSumToLN_balance_of_adj x (subsetSumToLN_gadget_adj₃ x hk_lt),
          subsetSumToLN_gadget_fee₃ x hk_lt, add_zero]
        exact ⟨by omega, by omega, hfeas₀⟩
      · rw [lnRequiredAmount_cons, subsetSumToLN_gadget_fee₄ x hk_lt, add_zero,
          lnRequiredAmount_cons, subsetSumToLN_gadget_fee₃ x hk_lt, add_zero, hreq₀]
        simp
    · refine ⟨ArrowWalk.cons (ArrowWalk.cons q₀ ⟨subsetSumToLN_gadget_adj₁ x hk_lt⟩)
          ⟨subsetSumToLN_gadget_adj₂ x hk_lt⟩, fun a ha => ?_⟩
      rw [List.take_succ_eq_append_getElem hk_lt, List.sum_append, List.sum_singleton] at ha
      have ha' : (a + x.numbers[k]) + (x.numbers.take k).sum ≤ 1 + x.numbers.sum := by omega
      obtain ⟨hfeas₀, hreq₀⟩ := hq₀ (a + x.numbers[k]) ha'
      refine ⟨?_, ?_⟩
      · rw [lnWalkFeasible_cons, subsetSumToLN_balance_of_adj x (subsetSumToLN_gadget_adj₂ x hk_lt),
          subsetSumToLN_gadget_fee₂ x hk_lt, add_zero, lnWalkFeasible_cons,
          subsetSumToLN_balance_of_adj x (subsetSumToLN_gadget_adj₁ x hk_lt),
          subsetSumToLN_gadget_fee₁ x hk_lt]
        exact ⟨by omega, by omega, hfeas₀⟩
      · rw [lnRequiredAmount_cons, subsetSumToLN_gadget_fee₂ x hk_lt, add_zero,
          lnRequiredAmount_cons, subsetSumToLN_gadget_fee₁ x hk_lt, hreq₀]
        have hcomm : a + x.numbers[k] + s₁.sum = a + (s₁ ++ [x.numbers[k]]).sum := by
          simp only [List.sum_append, List.sum_singleton]; omega
        rw [hcomm]

/-- Exact correctness of the Karp reduction `subsetSumToLN`: `subsetSumToLN x ∈ LNPathPlanning`
if and only if `x ∈ SubsetSum`. -/
theorem subsetSumToLN_mem_iff (x : SubsetSumInstance) :
    subsetSumToLN x ∈ LNPathPlanning ↔ x ∈ SubsetSum := by
  rw [mem_SubsetSum_iff_sublist]
  constructor
  · rintro ⟨p, _, _, hfee⟩
    let p' : ArrowWalk (subsetSumToLN x).toDigraph.AdjHom 0 (1 + 3 * x.numbers.length) := p
    obtain ⟨s, hs, hreq⟩ := walk_to_sublist x x.numbers.length le_rfl p' 1
    rw [List.take_length] at hs
    have hfee' : lnWalkFee (subsetSumToLN x).toFee p' 1 ≤ x.target := hfee
    rw [lnWalkFee_eq_sub, hreq, subsetSumToLN_entry_fee] at hfee'
    by_cases hlt : 1 + s.sum < 1 + x.target
    · rw [ite_eq_left hlt] at hfee'
      omega
    · rw [ite_eq_right hlt] at hfee'
      exact ⟨s, hs, by omega⟩
  · rintro ⟨s, hs, hsum⟩
    have hs' : s <+ x.numbers.take x.numbers.length := by simpa using hs
    obtain ⟨p, hp⟩ := sublist_to_walk x x.numbers.length le_rfl s hs'
    have hbound : 1 + (x.numbers.take x.numbers.length).sum ≤ 1 + x.numbers.sum := by simp
    obtain ⟨hfeas, hreq⟩ := hp 1 hbound
    refine ⟨p, isPath_of_adj_lt (subsetSumToLN_adj_lt x) p, hfeas, ?_⟩
    change lnWalkFee (subsetSumToLN x).toFee p 1 ≤ x.target
    rw [lnWalkFee_eq_sub, hreq, subsetSumToLN_entry_fee, hsum]
    have hnot : ¬ 1 + x.target < 1 + x.target := Nat.lt_irrefl _
    rw [ite_eq_right hnot]
    omega

/-! ### Polynomial-Time Computability of `subsetSumToLN` -/

private theorem computableInPolyTime_mkStepFeeArc {α : Type} {encIn : α ↪ List Bool}
    {src dst thr low high bal : α → ℕ}
    (hsrc : ComputableInPolyTime src encIn encUnary)
    (hdst : ComputableInPolyTime dst encIn encUnary)
    (hthr : ComputableInPolyTime thr encIn encNat)
    (hlow : ComputableInPolyTime low encIn encNat)
    (hhigh : ComputableInPolyTime high encIn encNat)
    (hbal : ComputableInPolyTime bal encIn encNat) :
    ComputableInPolyTime
      (fun a => StepFeeArc.mk (src a) (dst a) (thr a) (low a) (high a) (bal a))
      encIn encStepFeeArc :=
  ComputableInPolyTime.of_enc_eq
    (((((hsrc.prod hdst).prod hthr).prod hlow).prod hhigh).prod hbal)
    (fun _ => rfl)

private theorem computableInPolyTime_mkLNPathInstance {α : Type} {encIn : α ↪ List Bool}
    {nv src tgt amt bud : α → ℕ} {arcs : α → List StepFeeArc}
    (hnv : ComputableInPolyTime nv encIn encUnary)
    (harcs : ComputableInPolyTime arcs encIn (encList encStepFeeArc))
    (hsrc : ComputableInPolyTime src encIn encUnary)
    (htgt : ComputableInPolyTime tgt encIn encUnary)
    (hamt : ComputableInPolyTime amt encIn encNat)
    (hbud : ComputableInPolyTime bud encIn encNat) :
    ComputableInPolyTime
      (fun a => LNPathInstance.mk (nv a) (arcs a) (src a) (tgt a) (amt a) (bud a))
      encIn encLNPathInstance :=
  ComputableInPolyTime.of_enc_eq
    (((((hnv.prod harcs).prod hsrc).prod htgt).prod hamt).prod hbud)
    (fun _ => rfl)

/-- The reduction `subsetSumToLN` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_subsetSumToLN :
    ComputableInPolyTime subsetSumToLN encSubsetSum encLNPathInstance := by
  have hnums : ComputableInPolyTime SubsetSumInstance.numbers encSubsetSum (encList encNat) :=
    encSubsetSum_numbers_polyTime ComputableInPolyTime.id'
  have htgt : ComputableInPolyTime SubsetSumInstance.target encSubsetSum encNat :=
    encSubsetSum_target_polyTime ComputableInPolyTime.id'
  have hlen : ComputableInPolyTime (fun x : SubsetSumInstance => x.numbers.length)
      encSubsetSum encUnary :=
    (ComputableInPolyTime.length_list encNat).comp' hnums
  have h3n : ComputableInPolyTime (fun x : SubsetSumInstance => 3 * x.numbers.length)
      encSubsetSum encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hlen
  have hnv : ComputableInPolyTime (fun x : SubsetSumInstance => 3 * x.numbers.length + 2)
      encSubsetSum encUnary :=
    ComputableInPolyTime.unary_add' h3n (ComputableInPolyTime.const 2)
  have htargetV : ComputableInPolyTime (fun x : SubsetSumInstance => 1 + 3 * x.numbers.length)
      encSubsetSum encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1) h3n
  have hsum : ComputableInPolyTime (fun x : SubsetSumInstance => x.numbers.sum)
      encSubsetSum encNat :=
    ComputableInPolyTime.binary_sum.comp' hnums
  have hB : ComputableInPolyTime (fun x : SubsetSumInstance => 1 + x.numbers.sum)
      encSubsetSum encNat :=
    ComputableInPolyTime.binary_add' (ComputableInPolyTime.const 1) hsum
  have hentry : ComputableInPolyTime
      (fun x : SubsetSumInstance => subsetSumEntryArc x.target (1 + x.numbers.sum))
      encSubsetSum encStepFeeArc :=
    computableInPolyTime_mkStepFeeArc
      (ComputableInPolyTime.const 0)
      (ComputableInPolyTime.const 1)
      (ComputableInPolyTime.binary_add' (ComputableInPolyTime.const 1) htgt)
      (ComputableInPolyTime.binary_add' htgt (ComputableInPolyTime.const 2))
      (ComputableInPolyTime.const 0)
      hB
  have hzip : ComputableInPolyTime (fun x : SubsetSumInstance => x.numbers.zipIdx)
      encSubsetSum (encList (encPair encNat encUnary)) :=
    (ComputableInPolyTime.zipIdx encNat).comp' hnums
  have hgad : ComputableInPolyTime
      (fun p : SubsetSumInstance × (ℕ × ℕ) =>
        subsetSumGadgetArcs (1 + p.1.numbers.sum) p.2.1 p.2.2)
      (encPair encSubsetSum (encPair encNat encUnary)) (encList encStepFeeArc) := by
    let encP := encPair encSubsetSum (encPair encNat encUnary)
    have hfst : ComputableInPolyTime (fun p : SubsetSumInstance × (ℕ × ℕ) => p.1)
        encP encSubsetSum :=
      ComputableInPolyTime.fst encSubsetSum (encPair encNat encUnary)
    have hsnd : ComputableInPolyTime (fun p : SubsetSumInstance × (ℕ × ℕ) => p.2)
        encP (encPair encNat encUnary) :=
      ComputableInPolyTime.snd encSubsetSum (encPair encNat encUnary)
    have hw : ComputableInPolyTime (fun p : SubsetSumInstance × (ℕ × ℕ) => p.2.1) encP encNat :=
      (ComputableInPolyTime.fst encNat encUnary).comp' hsnd
    have hi : ComputableInPolyTime (fun p : SubsetSumInstance × (ℕ × ℕ) => p.2.2) encP encUnary :=
      (ComputableInPolyTime.snd encNat encUnary).comp' hsnd
    have hBp : ComputableInPolyTime (fun p : SubsetSumInstance × (ℕ × ℕ) => 1 + p.1.numbers.sum)
        encP encNat :=
      hB.comp' hfst
    have h3i : ComputableInPolyTime (fun p : SubsetSumInstance × (ℕ × ℕ) => 3 * p.2.2)
        encP encUnary :=
      ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hi
    have hv1 : ComputableInPolyTime (fun p : SubsetSumInstance × (ℕ × ℕ) => 1 + 3 * p.2.2)
        encP encUnary :=
      ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1) h3i
    have hv2 : ComputableInPolyTime (fun p : SubsetSumInstance × (ℕ × ℕ) => 2 + 3 * p.2.2)
        encP encUnary :=
      ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 2) h3i
    have hv3 : ComputableInPolyTime (fun p : SubsetSumInstance × (ℕ × ℕ) => 3 + 3 * p.2.2)
        encP encUnary :=
      ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 3) h3i
    have hv4 : ComputableInPolyTime (fun p : SubsetSumInstance × (ℕ × ℕ) => 4 + 3 * p.2.2)
        encP encUnary :=
      ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 4) h3i
    have ha1 := computableInPolyTime_mkStepFeeArc hv1 hv2
      (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 0) hw hBp
    have ha2 := computableInPolyTime_mkStepFeeArc hv2 hv4
      (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 0)
      (ComputableInPolyTime.const 0) hBp
    have ha3 := computableInPolyTime_mkStepFeeArc hv1 hv3
      (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 0)
      (ComputableInPolyTime.const 0) hBp
    have ha4 := computableInPolyTime_mkStepFeeArc hv3 hv4
      (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 0)
      (ComputableInPolyTime.const 0) hBp
    exact ComputableInPolyTime.cons' ha1
      (ComputableInPolyTime.cons' ha2
        (ComputableInPolyTime.cons' ha3
          (ComputableInPolyTime.cons' ha4 (ComputableInPolyTime.const []))))
  have hflat : ComputableInPolyTime
      (fun x : SubsetSumInstance =>
        x.numbers.zipIdx.flatMap (fun p => subsetSumGadgetArcs (1 + x.numbers.sum) p.1 p.2))
      encSubsetSum (encList encStepFeeArc) :=
    ComputableInPolyTime.flatMapWithInput hzip hgad
  have harcs : ComputableInPolyTime (fun x : SubsetSumInstance => (subsetSumToLN x).arcs)
      encSubsetSum (encList encStepFeeArc) :=
    ComputableInPolyTime.cons' hentry hflat
  exact computableInPolyTime_mkLNPathInstance hnv harcs
    (ComputableInPolyTime.const 0) htargetV (ComputableInPolyTime.const 1) htgt

/-! ## Theorem 9: NP-Hardness of Non-Consistent LN and Forbidden-Waiting TDN Path Planning -/

/-- `SubsetSum` reduces in polynomial time to forbidden-waiting TDN shortest path
(`TDNNoWaitPath`). -/
theorem polyTimeReducible_subsetSum_tdnNoWaitPath :
    PolyTimeReducible encSubsetSum encLNPathInstance SubsetSum TDNNoWaitPath :=
  ⟨subsetSumToLN, computableInPolyTime_subsetSumToLN,
    fun x => (subsetSumToLN_mem_iff x).symm.trans (lnPathPlanning_iff_tdnNoWaitPath _)⟩

/-- Unconditional NP-hardness of forbidden-waiting TDN shortest path (Orda–Rom 1990; Zeitz 2023;
cited in the proof of **Theorem 9**, `main.tex:292`). -/
theorem tdnNoWaitPath_npHard : NPHard encLNPathInstance TDNNoWaitPath :=
  SubsetSum_npHard.trans polyTimeReducible_subsetSum_tdnNoWaitPath

/-- **Theorem 9** (`main.tex:288-293`): lowest-fee path planning in a Lightning Network with
arbitrary (not necessarily consistent) integer fee maps is NP-hard, deduced via the
TDN equivalence (`lnPathPlanning_iff_tdnNoWaitPath`) and `tdnNoWaitPath_npHard`. -/
theorem lnPathPlanning_npHard : NPHard encLNPathInstance LNPathPlanning :=
  tdnNoWaitPath_npHard.trans
    ⟨id, ComputableInPolyTime.id', fun I => (lnPathPlanning_iff_tdnNoWaitPath I).symm⟩

/-- Strengthened **Theorem 9** (`main.tex:288-293`): LN path planning remains NP-hard even when
the decision language is restricted to strictly non-consistent instances
(`¬ IsConsistentFee I.toDigraph I.toFee`). -/
theorem nonConsistentLNPathPlanning_npHard :
    NPHard encLNPathInstance NonConsistentLNPathPlanning :=
  SubsetSum_npHard.trans
    ⟨subsetSumToLN, computableInPolyTime_subsetSumToLN, fun x => by
      constructor
      · intro hx
        exact ⟨subsetSumToLN_not_isConsistentFee x, (subsetSumToLN_mem_iff x).mpr hx⟩
      · intro hx
        exact (subsetSumToLN_mem_iff x).mp hx.2⟩

/-! ## Non-Vacuity and Sharpness Witnesses -/

/-- Concrete ground witnesses showing that `NonConsistentLNPathPlanning`, `LNPathPlanning`, and
`TDNNoWaitPath` are non-empty and non-trivial (distinguishing YES and NO instances). -/
theorem npHardness_nonvacuity :
    subsetSumToLN ⟨[3, 5], 5⟩ ∈ NonConsistentLNPathPlanning ∧
      subsetSumToLN ⟨[3, 5], 5⟩ ∈ TDNNoWaitPath ∧
      subsetSumToLN ⟨[3, 5], 4⟩ ∉ LNPathPlanning := by
  have hyes : (⟨[3, 5], 5⟩ : SubsetSumInstance) ∈ SubsetSum := by
    rw [mem_SubsetSum_iff_sublist]
    exact ⟨[5], by simp, by simp⟩
  have hno : (⟨[3, 5], 4⟩ : SubsetSumInstance) ∉ SubsetSum := by
    rw [mem_SubsetSum_iff_sublist]
    rintro ⟨s, hs, hsum⟩
    have hsub : s = [] ∨ s = [3] ∨ s = [5] ∨ s = [3, 5] := by
      cases hs with
      | cons _ h1 =>
        rw [List.sublist_singleton] at h1
        rcases h1 with rfl | rfl <;> simp
      | cons_cons _ h1 =>
        rw [List.sublist_singleton] at h1
        rcases h1 with rfl | rfl <;> simp
    rcases hsub with rfl | rfl | rfl | rfl <;> simp at hsum
  have hmem := (subsetSumToLN_mem_iff ⟨[3, 5], 5⟩).mpr hyes
  refine ⟨⟨subsetSumToLN_not_isConsistentFee _, hmem⟩,
    (lnPathPlanning_iff_tdnNoWaitPath _).mp hmem, ?_⟩
  rwa [subsetSumToLN_mem_iff]

attribute [nolint defsWithUnderscore] StepFeeArc.src StepFeeArc.dst StepFeeArc.threshold
  StepFeeArc.lowFee StepFeeArc.highFee StepFeeArc.balance instDecidableEqStepFeeArc
  instDecidableEqStepFeeArc.decEq instReprStepFeeArc instReprStepFeeArc.repr StepFeeArc.evalFee
  encStepFeeArc LNPathInstance.numVerts LNPathInstance.arcs LNPathInstance.source
  LNPathInstance.target LNPathInstance.amount LNPathInstance.budget instDecidableEqLNPathInstance
  instDecidableEqLNPathInstance.decEq instReprLNPathInstance instReprLNPathInstance.repr
  encLNPathInstance LNPathInstance.toDigraph LNPathInstance.toFee LNPathInstance.toBalance
  LNPathInstance.toTransposeTDN LNPathPlanning NonConsistentLNPathPlanning TDNNoWaitPath
  subsetSumGadgetArcs subsetSumEntryArc subsetSumToLN

end

end Papers.arxiv_2501_11419
