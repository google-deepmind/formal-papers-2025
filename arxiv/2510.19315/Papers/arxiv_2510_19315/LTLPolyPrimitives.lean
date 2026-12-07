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
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import Mathlib.Tactic.Linarith

/-!
# Shared LTL Combinators and Polynomial-Time Rational Primitives

This module provides finite LTL disjunctions/conjunctions (`LTLFormula.bigOr`, `LTLFormula.bigAnd`)
and shared `ComputableInPolyTime` lemmas for `LTLFormula` constructors, rational sums, dot
products, affine maps, attention scores, and ReLU updates, reused across the UHAT-to-LTL,
B-RASP-to-LTL, and LTL-decision modules.
-/

public section

namespace Papers.arxiv_2510_19315

open Turing Turing.MultiTapeTM

/-! ### Finite LTL Disjunctions and Conjunctions -/

/-- Left-associated disjunction `bigOr [φ₁, ..., φₖ]` over `LTLFormula`, defaulting to `⊥`. -/
@[expose] def LTLFormula.bigOr {α : Type*} (fs : List (LTLFormula α)) : LTLFormula α :=
  fs.foldl LTLFormula.or .bot

/-- Left-associated conjunction `bigAnd [φ₁, ..., φₖ]` over `LTLFormula`, defaulting to `⊤`. -/
@[expose] def LTLFormula.bigAnd {α : Type*} (fs : List (LTLFormula α)) : LTLFormula α :=
  fs.foldl LTLFormula.and .top

private theorem LTLFormula.eval_foldl_or {α : Type*} [DecidableEq α] (w : List α)
    (i : Fin w.length) (acc : LTLFormula α) (fs : List (LTLFormula α)) :
    (fs.foldl LTLFormula.or acc).eval w i = true ↔
      acc.eval w i = true ∨ ∃ φ ∈ fs, φ.eval w i = true := by
  induction fs generalizing acc with
  | nil => simp
  | cons φ fs ih =>
    simp only [List.foldl_cons, ih, eval_or, Bool.or_eq_true, List.mem_cons, exists_eq_or_imp]
    tauto

theorem LTLFormula.eval_bigOr_eq_true {α : Type*} [DecidableEq α] (w : List α)
    (i : Fin w.length) (fs : List (LTLFormula α)) :
    (LTLFormula.bigOr fs).eval w i = true ↔ ∃ φ ∈ fs, φ.eval w i = true := by
  simp [bigOr, eval_foldl_or]

private theorem LTLFormula.eval_foldl_and {α : Type*} [DecidableEq α] (w : List α)
    (i : Fin w.length) (acc : LTLFormula α) (fs : List (LTLFormula α)) :
    (fs.foldl LTLFormula.and acc).eval w i = true ↔
      acc.eval w i = true ∧ ∀ φ ∈ fs, φ.eval w i = true := by
  induction fs generalizing acc with
  | nil => simp
  | cons φ fs ih =>
    simp only [List.foldl_cons, ih, eval_and, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
    tauto

theorem LTLFormula.eval_bigAnd_eq_true {α : Type*} [DecidableEq α] (w : List α)
    (i : Fin w.length) (fs : List (LTLFormula α)) :
    (LTLFormula.bigAnd fs).eval w i = true ↔ ∀ φ ∈ fs, φ.eval w i = true := by
  simp [bigAnd, eval_foldl_and]

private theorem LTLFormula.isPastOnly_foldl_or {α : Type*} (acc : LTLFormula α)
    (fs : List (LTLFormula α)) (hacc : acc.IsPastOnly) (hfs : ∀ φ ∈ fs, φ.IsPastOnly) :
    (fs.foldl LTLFormula.or acc).IsPastOnly := by
  induction fs generalizing acc with
  | nil => exact hacc
  | cons φ fs ih =>
    exact ih (.or acc φ) ⟨hacc, hfs φ List.mem_cons_self⟩
      (fun ψ hψ ↦ hfs ψ (List.mem_cons_of_mem _ hψ))

theorem LTLFormula.isPastOnly_bigOr {α : Type*} {fs : List (LTLFormula α)}
    (hfs : ∀ φ ∈ fs, φ.IsPastOnly) : (LTLFormula.bigOr fs).IsPastOnly :=
  isPastOnly_foldl_or .bot fs trivial hfs

private theorem LTLFormula.isFutureOnly_foldl_or {α : Type*} (acc : LTLFormula α)
    (fs : List (LTLFormula α)) (hacc : acc.IsFutureOnly) (hfs : ∀ φ ∈ fs, φ.IsFutureOnly) :
    (fs.foldl LTLFormula.or acc).IsFutureOnly := by
  induction fs generalizing acc with
  | nil => exact hacc
  | cons φ fs ih =>
    exact ih (.or acc φ) ⟨hacc, hfs φ List.mem_cons_self⟩
      (fun ψ hψ ↦ hfs ψ (List.mem_cons_of_mem _ hψ))

theorem LTLFormula.isFutureOnly_bigOr {α : Type*} {fs : List (LTLFormula α)}
    (hfs : ∀ φ ∈ fs, φ.IsFutureOnly) : (LTLFormula.bigOr fs).IsFutureOnly :=
  isFutureOnly_foldl_or .bot fs trivial hfs

private theorem LTLFormula.tokens_foldl_or (acc : LTLFormula ℕ) (fs : List (LTLFormula ℕ)) :
    (fs.foldl LTLFormula.or acc).tokens =
      List.replicate fs.length (.or, 0) ++ acc.tokens ++ fs.flatMap LTLFormula.tokens := by
  induction fs generalizing acc with
  | nil => simp
  | cons φ fs ih =>
    simp only [List.foldl_cons, ih, LTLFormula.tokens_or, List.length_cons, List.flatMap_cons]
    have hrep : List.replicate fs.length (LTLFormula.Kind.or, 0) ++
        [(LTLFormula.Kind.or, 0)] =
        List.replicate (fs.length + 1) (LTLFormula.Kind.or, 0) :=
      List.replicate_succ'.symm
    calc List.replicate fs.length (LTLFormula.Kind.or, 0) ++
          ((LTLFormula.Kind.or, 0) :: (acc.tokens ++ φ.tokens)) ++
          fs.flatMap LTLFormula.tokens
        = (List.replicate fs.length (LTLFormula.Kind.or, 0) ++ [(LTLFormula.Kind.or, 0)]) ++
          acc.tokens ++ (φ.tokens ++ fs.flatMap LTLFormula.tokens) := by simp [List.append_assoc]
      _ = List.replicate (fs.length + 1) (LTLFormula.Kind.or, 0) ++ acc.tokens ++
          (φ.tokens ++ fs.flatMap LTLFormula.tokens) := by rw [hrep]

theorem LTLFormula.tokens_bigOr (fs : List (LTLFormula ℕ)) :
    (LTLFormula.bigOr fs).tokens =
      List.replicate fs.length (.or, 0) ++ [(.bot, 0)] ++ fs.flatMap LTLFormula.tokens :=
  tokens_foldl_or .bot fs

private theorem LTLFormula.tokens_foldl_and (acc : LTLFormula ℕ) (fs : List (LTLFormula ℕ)) :
    (fs.foldl LTLFormula.and acc).tokens =
      List.replicate fs.length (.and, 0) ++ acc.tokens ++ fs.flatMap LTLFormula.tokens := by
  induction fs generalizing acc with
  | nil => simp
  | cons φ fs ih =>
    simp only [List.foldl_cons, ih, LTLFormula.tokens_and, List.length_cons, List.flatMap_cons]
    have hrep : List.replicate fs.length (LTLFormula.Kind.and, 0) ++
        [(LTLFormula.Kind.and, 0)] =
        List.replicate (fs.length + 1) (LTLFormula.Kind.and, 0) :=
      List.replicate_succ'.symm
    calc List.replicate fs.length (LTLFormula.Kind.and, 0) ++
          ((LTLFormula.Kind.and, 0) :: (acc.tokens ++ φ.tokens)) ++
          fs.flatMap LTLFormula.tokens
        = (List.replicate fs.length (LTLFormula.Kind.and, 0) ++ [(LTLFormula.Kind.and, 0)]) ++
          acc.tokens ++ (φ.tokens ++ fs.flatMap LTLFormula.tokens) := by simp [List.append_assoc]
      _ = List.replicate (fs.length + 1) (LTLFormula.Kind.and, 0) ++ acc.tokens ++
          (φ.tokens ++ fs.flatMap LTLFormula.tokens) := by rw [hrep]

theorem LTLFormula.tokens_bigAnd (fs : List (LTLFormula ℕ)) :
    (LTLFormula.bigAnd fs).tokens =
      List.replicate fs.length (.and, 0) ++ [(.top, 0)] ++ fs.flatMap LTLFormula.tokens :=
  tokens_foldl_and .top fs

theorem LTLFormula.nodeCount_bigOr (fs : List (LTLFormula ℕ)) :
    (LTLFormula.bigOr fs).nodeCount = fs.length + 1 + (fs.map LTLFormula.nodeCount).sum := by
  rw [← LTLFormula.length_tokens, LTLFormula.tokens_bigOr]
  simp only [List.length_append, List.length_replicate, List.length_singleton,
    List.length_flatMap, LTLFormula.length_tokens]

theorem LTLFormula.nodeCount_bigAnd (fs : List (LTLFormula ℕ)) :
    (LTLFormula.bigAnd fs).nodeCount = fs.length + 1 + (fs.map LTLFormula.nodeCount).sum := by
  rw [← LTLFormula.length_tokens, LTLFormula.tokens_bigAnd]
  simp only [List.length_append, List.length_replicate, List.length_singleton,
    List.length_flatMap, LTLFormula.length_tokens]

/-! ### Polynomial-Time Primitives for `LTLFormula`, Rational Sums, and `UHAT` -/

theorem polyTime_ltl_top :
    ComputableInPolyTime (fun _ : Unit ↦ (LTLFormula.top : LTLFormula ℕ)) encUnit encLTLFormula :=
  ComputableInPolyTime.const (LTLFormula.top : LTLFormula ℕ)

theorem polyTime_ltl_bot :
    ComputableInPolyTime (fun _ : Unit ↦ (LTLFormula.bot : LTLFormula ℕ)) encUnit encLTLFormula :=
  ComputableInPolyTime.const (LTLFormula.bot : LTLFormula ℕ)

theorem polyTime_ltl_atom :
    ComputableInPolyTime (fun a : ℕ ↦ LTLFormula.atom a) encNat encLTLFormula := by
  have h1 : ComputableInPolyTime (fun a : ℕ ↦ [(LTLFormula.Kind.atom, a)])
      encNat (encList encLTLToken) := by
    have hp : ComputableInPolyTime (fun a : ℕ ↦ (LTLFormula.Kind.atom, a)) encNat encLTLToken :=
      (ComputableInPolyTime.const LTLFormula.Kind.atom).prod ComputableInPolyTime.id'
    exact (ComputableInPolyTime.cons encLTLToken).comp
      (hp.prod (ComputableInPolyTime.const []))
  exact h1.of_enc_eq fun a ↦ rfl

theorem polyTime_ltl_neg :
    ComputableInPolyTime (fun φ : LTLFormula ℕ ↦ φ.neg) encLTLFormula encLTLFormula := by
  have htok : ComputableInPolyTime LTLFormula.tokens encLTLFormula (encList encLTLToken) :=
    ComputableInPolyTime.id'.of_enc_eq fun _ ↦ rfl
  have h1 : ComputableInPolyTime (fun φ : LTLFormula ℕ ↦ (.neg, 0) :: φ.tokens)
      encLTLFormula (encList encLTLToken) :=
    (ComputableInPolyTime.cons encLTLToken).comp
      ((ComputableInPolyTime.const (LTLFormula.Kind.neg, 0)).prod htok)
  exact h1.of_enc_eq fun _ ↦ rfl

private theorem polyTime_ltl_binop (k : LTLFormula.Kind)
    (op : LTLFormula ℕ → LTLFormula ℕ → LTLFormula ℕ)
    (htokOp : ∀ φ ψ, (op φ ψ).tokens = (k, 0) :: (φ.tokens ++ ψ.tokens)) :
    ComputableInPolyTime (fun p : LTLFormula ℕ × LTLFormula ℕ ↦ op p.1 p.2)
      (encPair encLTLFormula encLTLFormula) encLTLFormula := by
  have htok : ComputableInPolyTime LTLFormula.tokens encLTLFormula (encList encLTLToken) :=
    ComputableInPolyTime.id'.of_enc_eq fun _ ↦ rfl
  have h1 := htok.comp (ComputableInPolyTime.fst encLTLFormula encLTLFormula)
  have h2 := htok.comp (ComputableInPolyTime.snd encLTLFormula encLTLFormula)
  have happ := (ComputableInPolyTime.listAppend encLTLToken).comp (h1.prod h2)
  have hcons := (ComputableInPolyTime.cons encLTLToken).comp
    ((ComputableInPolyTime.const (k, 0)).prod happ)
  exact hcons.of_enc_eq fun p ↦ congrArg (encList encLTLToken) (htokOp p.1 p.2)

theorem polyTime_ltl_and :
    ComputableInPolyTime (fun p : LTLFormula ℕ × LTLFormula ℕ ↦ p.1.and p.2)
      (encPair encLTLFormula encLTLFormula) encLTLFormula :=
  polyTime_ltl_binop .and LTLFormula.and fun _ _ ↦ rfl

theorem polyTime_ltl_or :
    ComputableInPolyTime (fun p : LTLFormula ℕ × LTLFormula ℕ ↦ p.1.or p.2)
      (encPair encLTLFormula encLTLFormula) encLTLFormula :=
  polyTime_ltl_binop .or LTLFormula.or fun _ _ ↦ rfl

theorem polyTime_ltl_since :
    ComputableInPolyTime (fun p : LTLFormula ℕ × LTLFormula ℕ ↦ p.1.since p.2)
      (encPair encLTLFormula encLTLFormula) encLTLFormula :=
  polyTime_ltl_binop .since LTLFormula.since fun _ _ ↦ rfl

theorem polyTime_ltl_untilOp :
    ComputableInPolyTime (fun p : LTLFormula ℕ × LTLFormula ℕ ↦ p.1.untilOp p.2)
      (encPair encLTLFormula encLTLFormula) encLTLFormula :=
  polyTime_ltl_binop .untilOp LTLFormula.untilOp fun _ _ ↦ rfl

theorem polyTime_ltl_past :
    ComputableInPolyTime (fun φ : LTLFormula ℕ ↦ φ.past) encLTLFormula encLTLFormula :=
  polyTime_ltl_since.comp ((ComputableInPolyTime.const LTLFormula.top).prod
    ComputableInPolyTime.id')

theorem polyTime_ltl_future :
    ComputableInPolyTime (fun φ : LTLFormula ℕ ↦ φ.future) encLTLFormula encLTLFormula :=
  polyTime_ltl_untilOp.comp ((ComputableInPolyTime.const LTLFormula.top).prod
    ComputableInPolyTime.id')

theorem polyTime_ltl_bigOr :
    ComputableInPolyTime (LTLFormula.bigOr (α := ℕ)) (encList encLTLFormula) encLTLFormula := by
  have hlen : ComputableInPolyTime (fun fs : List (LTLFormula ℕ) ↦ fs.length)
      (encList encLTLFormula) encUnary :=
    ComputableInPolyTime.length_list encLTLFormula
  have hrep : ComputableInPolyTime
      (fun fs : List (LTLFormula ℕ) ↦ List.replicate fs.length (LTLFormula.Kind.or, 0))
      (encList encLTLFormula) (encList encLTLToken) :=
    ComputableInPolyTime.replicate hlen (ComputableInPolyTime.const (LTLFormula.Kind.or, 0))
  have htok : ComputableInPolyTime LTLFormula.tokens encLTLFormula (encList encLTLToken) :=
    ComputableInPolyTime.id'.of_enc_eq fun _ ↦ rfl
  have hflat : ComputableInPolyTime (fun fs : List (LTLFormula ℕ) ↦ fs.flatMap LTLFormula.tokens)
      (encList encLTLFormula) (encList encLTLToken) :=
    ComputableInPolyTime.flatMapWithInput ComputableInPolyTime.id'
      (htok.comp (ComputableInPolyTime.snd (encList encLTLFormula) encLTLFormula))
  have h1 := (ComputableInPolyTime.listAppend encLTLToken).comp
    (hrep.prod (ComputableInPolyTime.const [(LTLFormula.Kind.bot, 0)]))
  have h2 := (ComputableInPolyTime.listAppend encLTLToken).comp (h1.prod hflat)
  exact h2.of_enc_eq fun fs ↦ congrArg (encList encLTLToken) (LTLFormula.tokens_bigOr fs)

theorem polyTime_ltl_bigAnd :
    ComputableInPolyTime (LTLFormula.bigAnd (α := ℕ)) (encList encLTLFormula) encLTLFormula := by
  have hlen : ComputableInPolyTime (fun fs : List (LTLFormula ℕ) ↦ fs.length)
      (encList encLTLFormula) encUnary :=
    ComputableInPolyTime.length_list encLTLFormula
  have hrep : ComputableInPolyTime
      (fun fs : List (LTLFormula ℕ) ↦ List.replicate fs.length (LTLFormula.Kind.and, 0))
      (encList encLTLFormula) (encList encLTLToken) :=
    ComputableInPolyTime.replicate hlen (ComputableInPolyTime.const (LTLFormula.Kind.and, 0))
  have htok : ComputableInPolyTime LTLFormula.tokens encLTLFormula (encList encLTLToken) :=
    ComputableInPolyTime.id'.of_enc_eq fun _ ↦ rfl
  have hflat : ComputableInPolyTime (fun fs : List (LTLFormula ℕ) ↦ fs.flatMap LTLFormula.tokens)
      (encList encLTLFormula) (encList encLTLToken) :=
    ComputableInPolyTime.flatMapWithInput ComputableInPolyTime.id'
      (htok.comp (ComputableInPolyTime.snd (encList encLTLFormula) encLTLFormula))
  have h1 := (ComputableInPolyTime.listAppend encLTLToken).comp
    (hrep.prod (ComputableInPolyTime.const [(LTLFormula.Kind.top, 0)]))
  have h2 := (ComputableInPolyTime.listAppend encLTLToken).comp (h1.prod hflat)
  exact h2.of_enc_eq fun fs ↦ congrArg (encList encLTLToken) (LTLFormula.tokens_bigAnd fs)

theorem polyTime_ltl_nodeCount :
    ComputableInPolyTime (LTLFormula.nodeCount (α := ℕ)) encLTLFormula encUnary := by
  have htok : ComputableInPolyTime LTLFormula.tokens encLTLFormula (encList encLTLToken) :=
    ComputableInPolyTime.id'.of_enc_eq fun _ ↦ rfl
  exact ((ComputableInPolyTime.length_list encLTLToken).comp htok).of_enc_eq fun φ ↦
    congrArg encUnary (LTLFormula.length_tokens φ).symm

/-- Exact common-denominator rational list sum for polynomial-time computation. -/
private def ratSumFast (xs : List ℚ) : ℚ :=
  let D : ℕ := (xs.map fun q ↦ (q.den : ℤ)).prod.toNat
  Rat.divInt (xs.map fun q ↦ q.num * ((D / q.den : ℕ) : ℤ)).sum (D : ℤ)

private theorem prod_den_int_eq (xs : List ℚ) :
    (xs.map fun q ↦ (q.den : ℤ)).prod = ((xs.map Rat.den).prod : ℤ) := by
  induction xs with
  | nil => simp
  | cons q xs ih => simp [ih]

private theorem prod_den_pos (xs : List ℚ) : 0 < (xs.map Rat.den).prod := by
  induction xs with
  | nil => simp
  | cons q xs ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_pos q.den_pos ih

private theorem ratSumFast_eq_sum (xs : List ℚ) : ratSumFast xs = xs.sum := by
  unfold ratSumFast
  rw [prod_den_int_eq, Int.toNat_natCast]
  set D := (xs.map Rat.den).prod
  have hDpos : 0 < D := prod_den_pos xs
  have hDne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
  rw [Rat.divInt_eq_div]
  have hsum : ∀ ys : List ℚ, (∀ q ∈ ys, q.den ∣ D) →
      ((ys.map fun q ↦ q.num * ((D / q.den : ℕ) : ℤ)).sum : ℚ) / (D : ℚ) = ys.sum := by
    intro ys hys
    induction ys with
    | nil => simp
    | cons q ys ih =>
      simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div]
      rw [ih (fun r hr ↦ hys r (List.mem_cons_of_mem _ hr))]
      congr 1
      have hdvd : q.den ∣ D := hys q List.mem_cons_self
      have hmul : q.den * (D / q.den) = D := Nat.mul_div_cancel' hdvd
      have hqne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
      have hmulQ : (q.den : ℚ) * ((D / q.den : ℕ) : ℚ) = (D : ℚ) := by exact_mod_cast hmul
      have hkne : ((D / q.den : ℕ) : ℚ) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hmulQ; exact hDne hmulQ.symm
      rw [Int.cast_mul, Int.cast_natCast, ← hmulQ, mul_div_mul_right _ _ hkne, Rat.num_div_den]
  exact hsum xs (fun q hq ↦ List.dvd_prod (List.mem_map.mpr ⟨q, hq, rfl⟩))

theorem polyTime_rat_sum :
    ComputableInPolyTime (List.sum (α := ℚ)) (encList encRat) encRat := by
  have hD : ComputableInPolyTime (fun xs : List ℚ ↦ (xs.map fun q ↦ (q.den : ℤ)).prod.toNat)
      (encList encRat) encNat := by
    have hmap : ComputableInPolyTime (fun xs : List ℚ ↦ xs.map fun q ↦ (q.den : ℤ))
        (encList encRat) (encList encIntBin) :=
      ComputableInPolyTime.mapWithInput ComputableInPolyTime.id'
        (ComputableInPolyTime.intBin_natCast.comp
          (ComputableInPolyTime.rat_den.comp (ComputableInPolyTime.snd (encList encRat) encRat)))
    exact ComputableInPolyTime.intBin_toNat.comp (ComputableInPolyTime.intBin_prod.comp hmap)
  have hNum : ComputableInPolyTime
      (fun xs : List ℚ ↦
        (xs.map fun q ↦ q.num * ((((xs.map fun r ↦ (r.den : ℤ)).prod.toNat) / q.den : ℕ) : ℤ)).sum)
      (encList encRat) encIntBin := by
    have hterm : ComputableInPolyTime
        (fun p : List ℚ × ℚ ↦
          p.2.num * ((((p.1.map fun r ↦ (r.den : ℤ)).prod.toNat) / p.2.den : ℕ) : ℤ))
        (encPair (encList encRat) encRat) encIntBin := by
      have hnum := ComputableInPolyTime.rat_num.comp
        (ComputableInPolyTime.snd (encList encRat) encRat)
      have hD1 := hD.comp (ComputableInPolyTime.fst (encList encRat) encRat)
      have hden := ComputableInPolyTime.rat_den.comp
        (ComputableInPolyTime.snd (encList encRat) encRat)
      have hdiv := ComputableInPolyTime.binary_div' hD1 hden
      exact ComputableInPolyTime.intBin_mul' hnum
        (ComputableInPolyTime.intBin_natCast.comp hdiv)
    exact ComputableInPolyTime.intBin_sum.comp
      (ComputableInPolyTime.mapWithInput ComputableInPolyTime.id' hterm)
  have hfast : ComputableInPolyTime ratSumFast (encList encRat) encRat :=
    ComputableInPolyTime.rat_divInt' hNum (ComputableInPolyTime.intBin_natCast.comp hD)
  exact hfast.of_enc_eq fun xs ↦ congrArg encRat (ratSumFast_eq_sum xs).symm

private theorem zipWith_eq_map_zip {α β γ : Type*} (f : α → β → γ)
    (xs : List α) (ys : List β) :
    List.zipWith f xs ys = (xs.zip ys).map fun p ↦ f p.1 p.2 := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys => simp [ih]

theorem polyTime_dotProd :
    ComputableInPolyTime (fun p : List ℚ × List ℚ ↦ dotProd p.1 p.2)
      (encPair (encList encRat) (encList encRat)) encRat := by
  have hzip := ComputableInPolyTime.zip encRat encRat
  have hmul : ComputableInPolyTime
      (fun ps : List (ℚ × ℚ) ↦ ps.map fun q ↦ q.1 * q.2)
      (encList (encPair encRat encRat)) (encList encRat) :=
    ComputableInPolyTime.mapWithInput ComputableInPolyTime.id'
      (ComputableInPolyTime.rat_mul.comp
        (ComputableInPolyTime.snd (encList (encPair encRat encRat)) (encPair encRat encRat)))
  have hcomp := polyTime_rat_sum.comp (hmul.comp hzip)
  exact hcomp.of_enc_eq fun p ↦ by
    congr 1
    simp only [Function.comp_apply, dotProd_eq_sum_zipWith, zipWith_eq_map_zip]

/-- Composition of polynomial-time computable functions along an explicit pointwise equality. -/
theorem pt_comp {α β γ : Type*} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {f : β → γ} {g : α → β} {h : α → γ}
    (hf : ComputableInPolyTime f encB encC) (hg : ComputableInPolyTime g encA encB)
    (hfg : ∀ x, h x = f (g x)) : ComputableInPolyTime h encA encC :=
  (hf.comp hg).of_enc_eq fun x ↦ congrArg encC (hfg x)

theorem polyTime_affineMap_eval :
    ComputableInPolyTime (fun p : AffineMap × List ℚ ↦ p.1.eval p.2)
      (encPair encAffineMap (encList encRat)) (encList encRat) := by
  have hU : ComputableInPolyTime
      (fun f : AffineMap ↦ ((f.inDim, f.outDim), (f.matrix, f.bias)))
      encAffineMap
      (encPair (encPair encUnary encUnary)
        (encPair (encList (encList encRat)) (encList encRat))) :=
    ComputableInPolyTime.id'.of_enc_eq fun _ ↦ by rw [encAffineMap_apply]
  have hMB : ComputableInPolyTime (fun f : AffineMap ↦ (f.matrix, f.bias))
      encAffineMap (encPair (encList (encList encRat)) (encList encRat)) :=
    pt_comp (ComputableInPolyTime.snd _ _) hU fun _ ↦ rfl
  have hMat : ComputableInPolyTime (fun f : AffineMap ↦ f.matrix)
      encAffineMap (encList (encList encRat)) :=
    pt_comp (ComputableInPolyTime.fst _ _) hMB fun _ ↦ rfl
  have hBias : ComputableInPolyTime (fun f : AffineMap ↦ f.bias)
      encAffineMap (encList encRat) :=
    pt_comp (ComputableInPolyTime.snd _ _) hMB fun _ ↦ rfl
  have hFst : ComputableInPolyTime (fun p : AffineMap × List ℚ ↦ p.1)
      (encPair encAffineMap (encList encRat)) encAffineMap :=
    ComputableInPolyTime.fst encAffineMap (encList encRat)
  have hMatP : ComputableInPolyTime (fun p : AffineMap × List ℚ ↦ p.1.matrix)
      (encPair encAffineMap (encList encRat)) (encList (encList encRat)) :=
    pt_comp hMat hFst fun _ ↦ rfl
  have hBiasP : ComputableInPolyTime (fun p : AffineMap × List ℚ ↦ p.1.bias)
      (encPair encAffineMap (encList encRat)) (encList encRat) :=
    pt_comp hBias hFst fun _ ↦ rfl
  have hZip : ComputableInPolyTime (fun p : AffineMap × List ℚ ↦ p.1.matrix.zip p.1.bias)
      (encPair encAffineMap (encList encRat)) (encList (encPair (encList encRat) encRat)) :=
    pt_comp (ComputableInPolyTime.zip (encList encRat) encRat) (hMatP.prod hBiasP) fun _ ↦ rfl
  have hQ1 : ComputableInPolyTime
      (fun q : (AffineMap × List ℚ) × (List ℚ × ℚ) ↦ q.1)
      (encPair (encPair encAffineMap (encList encRat)) (encPair (encList encRat) encRat))
      (encPair encAffineMap (encList encRat)) :=
    ComputableInPolyTime.fst _ _
  have hQ2 : ComputableInPolyTime
      (fun q : (AffineMap × List ℚ) × (List ℚ × ℚ) ↦ q.2)
      (encPair (encPair encAffineMap (encList encRat)) (encPair (encList encRat) encRat))
      (encPair (encList encRat) encRat) :=
    ComputableInPolyTime.snd _ _
  have hRowV : ComputableInPolyTime
      (fun q : (AffineMap × List ℚ) × (List ℚ × ℚ) ↦ q.2.1)
      (encPair (encPair encAffineMap (encList encRat)) (encPair (encList encRat) encRat))
      (encList encRat) :=
    pt_comp (ComputableInPolyTime.fst _ _) hQ2 fun _ ↦ rfl
  have hVecX : ComputableInPolyTime
      (fun q : (AffineMap × List ℚ) × (List ℚ × ℚ) ↦ q.1.2)
      (encPair (encPair encAffineMap (encList encRat)) (encPair (encList encRat) encRat))
      (encList encRat) :=
    pt_comp (ComputableInPolyTime.snd _ _) hQ1 fun _ ↦ rfl
  have hBiasEl : ComputableInPolyTime
      (fun q : (AffineMap × List ℚ) × (List ℚ × ℚ) ↦ q.2.2)
      (encPair (encPair encAffineMap (encList encRat)) (encPair (encList encRat) encRat)) encRat :=
    pt_comp (ComputableInPolyTime.snd _ _) hQ2 fun _ ↦ rfl
  have hDot : ComputableInPolyTime
      (fun q : (AffineMap × List ℚ) × (List ℚ × ℚ) ↦ dotProd q.2.1 q.1.2)
      (encPair (encPair encAffineMap (encList encRat)) (encPair (encList encRat) encRat)) encRat :=
    pt_comp polyTime_dotProd (hRowV.prod hVecX) fun _ ↦ rfl
  have hRow : ComputableInPolyTime
      (fun q : (AffineMap × List ℚ) × (List ℚ × ℚ) ↦ dotProd q.2.1 q.1.2 + q.2.2)
      (encPair (encPair encAffineMap (encList encRat)) (encPair (encList encRat) encRat)) encRat :=
    ComputableInPolyTime.rat_add' hDot hBiasEl
  have hMap : ComputableInPolyTime
      (fun p : AffineMap × List ℚ ↦
        (p.1.matrix.zip p.1.bias).map fun r ↦ dotProd r.1 p.2 + r.2)
      (encPair encAffineMap (encList encRat)) (encList encRat) :=
    ComputableInPolyTime.mapWithInput
      (f := fun (p : AffineMap × List ℚ) (r : List ℚ × ℚ) ↦ dotProd r.1 p.2 + r.2)
      hZip hRow
  exact hMap.of_enc_eq fun p ↦ by
    congr 1
    simp only [AffineMap.eval_eq_zipWith, zipWith_eq_map_zip]

theorem polyTime_uhaLayer_score :
    ComputableInPolyTime (fun p : UHALayer × (List ℚ × List ℚ) ↦ p.1.score p.2.1 p.2.2)
      (encPair encUHALayer (encPair (encList encRat) (encList encRat))) encRat := by
  have hU : ComputableInPolyTime
      (fun L : UHALayer ↦
        ((L.inDim, L.outDim), ((L.query, L.key), (L.outMap, (L.mask, L.tieBreak)))))
      encUHALayer
      (encPair (encPair encUnary encUnary)
        (encPair (encPair encAffineMap encAffineMap)
          (encPair encAffineMap (encPair encMask encTieBreak)))) :=
    ComputableInPolyTime.id'.of_enc_eq fun _ ↦ by rw [encUHALayer_apply]
  have hR : ComputableInPolyTime
      (fun L : UHALayer ↦ ((L.query, L.key), (L.outMap, (L.mask, L.tieBreak))))
      encUHALayer
      (encPair (encPair encAffineMap encAffineMap)
        (encPair encAffineMap (encPair encMask encTieBreak))) :=
    pt_comp (ComputableInPolyTime.snd _ _) hU fun _ ↦ rfl
  have hQK : ComputableInPolyTime (fun L : UHALayer ↦ (L.query, L.key))
      encUHALayer (encPair encAffineMap encAffineMap) :=
    pt_comp (ComputableInPolyTime.fst _ _) hR fun _ ↦ rfl
  have hQ : ComputableInPolyTime (fun L : UHALayer ↦ L.query) encUHALayer encAffineMap :=
    pt_comp (ComputableInPolyTime.fst _ _) hQK fun _ ↦ rfl
  have hK : ComputableInPolyTime (fun L : UHALayer ↦ L.key) encUHALayer encAffineMap :=
    pt_comp (ComputableInPolyTime.snd _ _) hQK fun _ ↦ rfl
  have hL : ComputableInPolyTime (fun p : UHALayer × (List ℚ × List ℚ) ↦ p.1)
      (encPair encUHALayer (encPair (encList encRat) (encList encRat))) encUHALayer :=
    ComputableInPolyTime.fst _ _
  have hVs : ComputableInPolyTime (fun p : UHALayer × (List ℚ × List ℚ) ↦ p.2)
      (encPair encUHALayer (encPair (encList encRat) (encList encRat)))
      (encPair (encList encRat) (encList encRat)) :=
    ComputableInPolyTime.snd _ _
  have hQP : ComputableInPolyTime (fun p : UHALayer × (List ℚ × List ℚ) ↦ p.1.query)
      (encPair encUHALayer (encPair (encList encRat) (encList encRat))) encAffineMap :=
    pt_comp hQ hL fun _ ↦ rfl
  have hKP : ComputableInPolyTime (fun p : UHALayer × (List ℚ × List ℚ) ↦ p.1.key)
      (encPair encUHALayer (encPair (encList encRat) (encList encRat))) encAffineMap :=
    pt_comp hK hL fun _ ↦ rfl
  have hV1 : ComputableInPolyTime (fun p : UHALayer × (List ℚ × List ℚ) ↦ p.2.1)
      (encPair encUHALayer (encPair (encList encRat) (encList encRat))) (encList encRat) :=
    pt_comp (ComputableInPolyTime.fst _ _) hVs fun _ ↦ rfl
  have hV2 : ComputableInPolyTime (fun p : UHALayer × (List ℚ × List ℚ) ↦ p.2.2)
      (encPair encUHALayer (encPair (encList encRat) (encList encRat))) (encList encRat) :=
    pt_comp (ComputableInPolyTime.snd _ _) hVs fun _ ↦ rfl
  have hEvQ : ComputableInPolyTime
      (fun p : UHALayer × (List ℚ × List ℚ) ↦ p.1.query.eval p.2.1)
      (encPair encUHALayer (encPair (encList encRat) (encList encRat))) (encList encRat) :=
    pt_comp polyTime_affineMap_eval (hQP.prod hV1) fun _ ↦ rfl
  have hEvK : ComputableInPolyTime
      (fun p : UHALayer × (List ℚ × List ℚ) ↦ p.1.key.eval p.2.2)
      (encPair encUHALayer (encPair (encList encRat) (encList encRat))) (encList encRat) :=
    pt_comp polyTime_affineMap_eval (hKP.prod hV2) fun _ ↦ rfl
  exact pt_comp polyTime_dotProd (hEvQ.prod hEvK) fun _ ↦ rfl

theorem polyTime_applyReLUAt :
    ComputableInPolyTime (fun p : ℕ × List ℚ ↦ applyReLUAt p.1 p.2)
      (encPair encUnary (encList encRat)) (encList encRat) := by
  have hzi : ComputableInPolyTime (fun p : ℕ × List ℚ ↦ p.2.zipIdx)
      (encPair encUnary (encList encRat)) (encList (encPair encRat encUnary)) :=
    pt_comp (ComputableInPolyTime.zipIdx encRat)
      (ComputableInPolyTime.snd encUnary (encList encRat)) fun _ ↦ rfl
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × List ℚ) × (ℚ × ℕ) ↦
        if decide (q.2.2 = q.1.1) then (if decide ((0 : ℚ) ≤ q.2.1) then q.2.1 else 0)
        else q.2.1)
      (encPair (encPair encUnary (encList encRat)) (encPair encRat encUnary)) encRat := by
    have hidx : ComputableInPolyTime (fun q : (ℕ × List ℚ) × (ℚ × ℕ) ↦ q.2.2)
        (encPair (encPair encUnary (encList encRat)) (encPair encRat encUnary)) encUnary :=
      pt_comp (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.snd _ _) fun _ ↦ rfl
    have hk : ComputableInPolyTime (fun q : (ℕ × List ℚ) × (ℚ × ℕ) ↦ q.1.1)
        (encPair (encPair encUnary (encList encRat)) (encPair encRat encUnary)) encUnary :=
      pt_comp (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.fst _ _) fun _ ↦ rfl
    have hval : ComputableInPolyTime (fun q : (ℕ × List ℚ) × (ℚ × ℕ) ↦ q.2.1)
        (encPair (encPair encUnary (encList encRat)) (encPair encRat encUnary)) encRat :=
      pt_comp (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _) fun _ ↦ rfl
    have hmax := ComputableInPolyTime.ite'
      (ComputableInPolyTime.rat_le' (ComputableInPolyTime.const (0 : ℚ)) hval)
      hval (ComputableInPolyTime.const (0 : ℚ))
    exact ComputableInPolyTime.ite' (hidx.decide_eq' hk) hmax hval
  have hMap : ComputableInPolyTime
      (fun p : ℕ × List ℚ ↦
        p.2.zipIdx.map fun r ↦
          if decide (r.2 = p.1) then (if decide ((0 : ℚ) ≤ r.1) then r.1 else 0) else r.1)
      (encPair encUnary (encList encRat)) (encList encRat) :=
    ComputableInPolyTime.mapWithInput
      (f := fun (p : ℕ × List ℚ) (r : ℚ × ℕ) ↦
        if decide (r.2 = p.1) then (if decide ((0 : ℚ) ≤ r.1) then r.1 else 0) else r.1)
      hzi hstep
  refine hMap.of_enc_eq fun ⟨k, v⟩ ↦
    congrArg (encList encRat) ?_
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hv : i < v.length := by simpa using h1
    simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, applyReLUAt_eq_set]
    by_cases hik : i = k
    · subst hik
      simp only [decide_true, ↓reduceIte, List.getElem_set_self, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hv, Option.getD_some]
      by_cases h0 : (0 : ℚ) ≤ v[i]
      · simp [h0]
      · simp [h0, le_of_not_ge h0]
    · simp only [decide_eq_false hik, Bool.false_eq_true, ↓reduceIte,
        List.getElem_set_ne (Ne.symm hik)]

end Papers.arxiv_2510_19315
