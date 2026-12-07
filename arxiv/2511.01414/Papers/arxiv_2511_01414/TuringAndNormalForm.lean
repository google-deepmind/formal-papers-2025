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

public import Mathlib.Computability.PartrecCode
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import PaperLib.Computability.Primrec.NormalForm
public import Papers.arxiv_2511_01414.RecursionAndEncodings

import Mathlib.Computability.TuringMachine.ToPartrec
import PaperLib.Computability.Halting.Completeness

/-!
# Turing Machines and General Recursive Functions

This module formalizes Section III.B of Gkekas, Mitsiou, Souldatos, and Karagiannidis,
*On the Computability of Finding Capacity-Achieving Codes* (`arXiv:2511.01414v2`), in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Turing machines (`Section III.B`)**: Two-way infinite tape Turing machines `TextbookTM Q Γ S`,
  total configurations `TMTotalState`, tape initialization `tapeOfWord`, single-step transition
  `tmStep`, reachability `TMReaches`, fixed universal alphabets `SigmaR` and `GammaR`, computable
  injective codecs `tmInput` and `tmOutput`, and `TextbookTMComputes` / `IsGeneralRecursive`
  (Definition 9).
- **Soundness direction $R(\mathbb{N}) \subseteq R_\mu$**: `partrec_of_isGeneralRecursive`
  showing every Turing-machine-computable general recursive partial function is `Partrec`.

## Main declarations

- `HeadMove`, `TextbookTM`, `TMTotalState`, `tapeOfWord`, `tmStep`, `TMReaches`: formal Turing
  machine model and two-way tape operational semantics.
- `SigmaR`, `GammaR`, `blankR`, `embedInputR`, `tmInput`, `tmOutput`, `tmOutputInv`: universal
  alphabets and computable input/output codecs.
- `TextbookTMComputes`, `IsGeneralRecursive`, `partrec_of_isGeneralRecursive`: general
  recursive partial functions (Definition 9) and soundness into `Partrec`.

## Source correspondence

From `main.tex` (`arXiv:2511.01414v2`), Section III.B:
- 7-tuple machine & configurations: `HeadMove`, `TextbookTM`, `TMTotalState`, `tapeOfWord`,
  `tmStep`, `TMReaches`.
- Universal alphabets & codecs: `SigmaR`, `GammaR`, `blankR`, `embedInputR`, `tmInput`, `tmOutput`,
  `tmOutputInv`.
- Definition 9 & soundness $R(\mathbb{N}) \subseteq R_\mu$: `TextbookTMComputes`,
  `IsGeneralRecursive`, `partrec_of_isGeneralRecursive`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_01414

open Encodable Denumerable

/-! ### Section III.B: Turing Machines and General Recursive Functions -/

/-- Head movement directions for a two-way infinite tape Turing machine. -/
inductive HeadMove : Type
  /-- Move the tape head one cell to the left. -/
  | left : HeadMove
  /-- Move the tape head one cell to the right. -/
  | right : HeadMove
  deriving DecidableEq, Repr, Inhabited

instance : Fintype HeadMove where
  elems := {.left, .right}
  complete d := by cases d <;> simp

instance : Primcodable HeadMove :=
  Primcodable.ofEquiv Bool
    ({ toFun := fun | .left => false | .right => true
       invFun := fun b ↦ if b then HeadMove.right else HeadMove.left
       left_inv := fun d ↦ by cases d <;> rfl
       right_inv := fun b ↦ by cases b <;> rfl } : HeadMove ≃ Bool)

/-- A deterministic two-way single-tape Turing machine $M = (Q, \Gamma, \square, \Sigma, \delta,
q_0, F)$ with finite state space `Q`, finite tape alphabet `Γ`, finite input alphabet `S`, blank
symbol `blank`, input embedding `embedInput`, transition function `delta`, initial state `q₀`, and
accepting state set `accept`. -/
structure TextbookTM (Q Γ S : Type)
    [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ] [Fintype S] [DecidableEq S] where
  /-- Blank tape symbol $\square \in \Gamma$. -/
  blank : Γ
  /-- Input alphabet embedding $\Sigma \hookrightarrow \Gamma \setminus \{\square\}$. -/
  embedInput : S → Γ
  /-- Transition function
  $\delta : Q \times \Gamma \rightharpoonup Q \times \Gamma \times \{L, R\}$. -/
  delta : Q → Γ → Option (Q × Γ × HeadMove)
  /-- Initial control state $q_0 \in Q$. -/
  q₀ : Q
  /-- Set of accepting states $F \subseteq Q$. -/
  accept : Finset Q

/-- An instantaneous configuration $(\sigma, q)$ of a Turing machine, consisting of a two-way
infinite tape $\sigma : \mathbb{Z} \to \Gamma$ (with cell $0$ under the read/write head) and a
control state $q \in Q$. -/
@[ext]
structure TMTotalState (Q Γ : Type) where
  /-- Tape contents indexed by $\mathbb{Z}$, with the head positioned at cell $0$. -/
  tape : ℤ → Γ
  /-- Current control state. -/
  state : Q

/-- Tape configuration $\sigma_w : \mathbb{Z} \to \Gamma$ initialized with word $w \in \Gamma^*$ at
cells $0, 1, \dots, |w| - 1$ and `blk` everywhere else. -/
def tapeOfWord {Γ : Type} (blk : Γ) (w : List Γ) (n : ℤ) : Γ :=
  if h : 0 ≤ n ∧ n.toNat < w.length then w[n.toNat] else blk

@[simp] lemma tapeOfWord_of_lt_zero {Γ : Type} (blk : Γ) (w : List Γ) {n : ℤ} (hn : n < 0) :
    tapeOfWord blk w n = blk := by
  simp [tapeOfWord, not_le.mpr hn]

@[simp] lemma tapeOfWord_ofNat_lt {Γ : Type} (blk : Γ) (w : List Γ) {k : ℕ} (hk : k < w.length) :
    tapeOfWord blk w k = w[k] := by
  simp [tapeOfWord, hk]

@[simp] lemma tapeOfWord_ofNat_ge {Γ : Type} (blk : Γ) (w : List Γ) {k : ℕ} (hk : w.length ≤ k) :
    tapeOfWord blk w k = blk := by
  simp [tapeOfWord, not_lt.mpr hk]

@[simp] lemma tapeOfWord_nil {Γ : Type} (blk : Γ) (n : ℤ) :
    tapeOfWord blk [] n = blk := by
  simp [tapeOfWord]

lemma tapeOfWord_append_blank {Γ : Type} (blk : Γ) (w : List Γ) :
    tapeOfWord blk (w ++ [blk]) = tapeOfWord blk w := by
  funext n
  by_cases hn : 0 ≤ n
  · lift n to ℕ using hn
    by_cases hk : n < w.length
    · rw [tapeOfWord_ofNat_lt blk (w ++ [blk]) (by simp; omega),
        tapeOfWord_ofNat_lt blk w hk, List.getElem_append_left hk]
    · by_cases heq : n = w.length
      · subst heq
        rw [tapeOfWord_ofNat_lt blk (w ++ [blk]) (by simp), tapeOfWord_ofNat_ge blk w le_rfl]
        simp
      · rw [tapeOfWord_ofNat_ge blk (w ++ [blk]) (by simp; omega),
          tapeOfWord_ofNat_ge blk w (by omega)]
  · rw [tapeOfWord_of_lt_zero blk (w ++ [blk]) (not_le.mp hn),
      tapeOfWord_of_lt_zero blk w (not_le.mp hn)]

/-- Words with no trailing `blk` symbol are uniquely determined by their `tapeOfWord` image. -/
theorem tapeOfWord_eq_iff_of_getLast?_ne {Γ : Type} {blk : Γ} {w₁ w₂ : List Γ}
    (h₁ : w₁.getLast? ≠ some blk) (h₂ : w₂.getLast? ≠ some blk) :
    tapeOfWord blk w₁ = tapeOfWord blk w₂ ↔ w₁ = w₂ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hlen : w₁.length = w₂.length := by
    rcases lt_trichotomy w₁.length w₂.length with hlt | heq_len | hgt
    · exfalso
      have hk : w₂.length - 1 < w₂.length := by omega
      have hcell := congrFun heq ((w₂.length - 1 : ℕ) : ℤ)
      rw [tapeOfWord_ofNat_ge blk w₁ (by omega), tapeOfWord_ofNat_lt blk w₂ hk] at hcell
      exact h₂ (by rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hk, ← hcell])
    · exact heq_len
    · exfalso
      have hk : w₁.length - 1 < w₁.length := by omega
      have hcell := congrFun heq ((w₁.length - 1 : ℕ) : ℤ)
      rw [tapeOfWord_ofNat_lt blk w₁ hk, tapeOfWord_ofNat_ge blk w₂ (by omega)] at hcell
      exact h₁ (by rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hk, hcell])
  refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_
  have hcell := congrFun heq (i : ℤ)
  rwa [tapeOfWord_ofNat_lt blk w₁ hi₁, tapeOfWord_ofNat_lt blk w₂ hi₂] at hcell

/-- Single-step operational semantics of `TextbookTM`. -/
def tmStep {Q Γ S : Type}
    [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ] [Fintype S] [DecidableEq S]
    (M : TextbookTM Q Γ S) (c : TMTotalState Q Γ) : Option (TMTotalState Q Γ) :=
  if c.state ∈ M.accept then none
  else match M.delta c.state (c.tape 0) with
    | none => none
    | some (q', s', .left) => some ⟨fun n ↦ if n = 1 then s' else c.tape (n - 1), q'⟩
    | some (q', s', .right) => some ⟨fun n ↦ if n = -1 then s' else c.tape (n + 1), q'⟩

/-- Multi-step reachability relation $\vdash_M^*$ for `TextbookTM`. -/
def TMReaches {Q Γ S : Type}
    [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ] [Fintype S] [DecidableEq S]
    (M : TextbookTM Q Γ S) (c₁ c₂ : TMTotalState Q Γ) : Prop :=
  Relation.ReflTransGen (fun a b ↦ tmStep M a = some b) c₁ c₂

lemma tmStep_eq_none_of_mem_accept {Q Γ S : Type}
    [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ] [Fintype S] [DecidableEq S]
    (M : TextbookTM Q Γ S) {c : TMTotalState Q Γ} (hc : c.state ∈ M.accept) :
    tmStep M c = none := by
  simp [tmStep, hc]

lemma tmReaches_eq_of_mem_accept {Q Γ S : Type}
    [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ] [Fintype S] [DecidableEq S]
    (M : TextbookTM Q Γ S) {c₁ c₂ : TMTotalState Q Γ} (hr : TMReaches M c₁ c₂)
    (hc₁ : c₁.state ∈ M.accept) : c₂ = c₁ := by
  rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨c', hstep, -⟩
  · rfl
  · rw [tmStep_eq_none_of_mem_accept M hc₁] at hstep; cases hstep

lemma tmReaches_unique_accept {Q Γ S : Type}
    [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ] [Fintype S] [DecidableEq S]
    (M : TextbookTM Q Γ S) {c₀ c₁ c₂ : TMTotalState Q Γ}
    (hr₁ : TMReaches M c₀ c₁) (hr₂ : TMReaches M c₀ c₂)
    (hc₁ : c₁.state ∈ M.accept) (hc₂ : c₂.state ∈ M.accept) : c₁ = c₂ := by
  rcases Relation.ReflTransGen.total_of_right_unique
      (fun _ _ _ h₁ h₂ ↦ Option.some.inj (h₁.symm.trans h₂)) hr₁ hr₂ with h₁₂ | h₂₁
  · exact (tmReaches_eq_of_mem_accept M h₁₂ hc₁).symm
  · exact tmReaches_eq_of_mem_accept M h₂₁ hc₂

/-! #### Universal Alphabets and Computable Codecs -/

/-- Universal input alphabet $\Sigma_R = \{0, 1\}$. -/
inductive SigmaR : Type
  /-- Input symbol `0`. -/
  | zero : SigmaR
  /-- Input symbol `1`. -/
  | one : SigmaR
  deriving DecidableEq, Repr, Inhabited

instance : Fintype SigmaR where
  elems := {.zero, .one}
  complete s := by cases s <;> simp

instance : Primcodable SigmaR :=
  Primcodable.ofEquiv Bool
    ({ toFun := fun | .zero => false | .one => true
       invFun := fun | false => .zero | true => .one
       left_inv := fun s ↦ by cases s <;> rfl
       right_inv := fun b ↦ by cases b <;> rfl } : SigmaR ≃ Bool)

/-- Core tape symbols representing the universal multi-stack simulator alphabet. -/
abbrev GammaCore : Type := Bool × (Fin 4 → Option (Fin 4))

/-- Universal tape alphabet $\Gamma_R$. -/
inductive GammaR : Type
  /-- Blank tape symbol $\square \in \Gamma_R$. -/
  | blank : GammaR
  /-- Auxiliary workspace delimiter symbol. -/
  | mark : GammaR
  /-- Core simulation tape symbol. -/
  | sym (c : GammaCore) : GammaR
  /-- Temporary tagged symbol used during stream compression. -/
  | tagged (o : Option GammaCore) : GammaR
  deriving DecidableEq

instance : Inhabited GammaR := ⟨.blank⟩

/-- Canonical blank symbol $\square \in \Gamma_R$. -/
def blankR : GammaR := .blank

/-- Canonical equivalence between `GammaR` and `Option (Option (GammaCore ⊕ Option GammaCore))`. -/
def equivGammaR : GammaR ≃ Option (Option (GammaCore ⊕ Option GammaCore)) where
  toFun
    | .blank => none
    | .mark => some none
    | .sym c => some (some (Sum.inl c))
    | .tagged o => some (some (Sum.inr o))
  invFun
    | none => .blank
    | some none => .mark
    | some (some (Sum.inl c)) => .sym c
    | some (some (Sum.inr o)) => .tagged o
  left_inv a := by cases a <;> rfl
  right_inv b := by rcases b with _ | _ | (c | o) <;> rfl

instance : Fintype GammaR := Fintype.ofEquiv _ equivGammaR.symm

instance : Primcodable GammaR := Primcodable.ofEquiv _ equivGammaR

/-- Canonical input embedding $\Sigma_R \hookrightarrow \Gamma_R \setminus \{\square\}$. -/
def embedInputR : SigmaR → GammaR
  | .zero => .sym (true, fun _ ↦ none)
  | .one => .sym (true, fun _ ↦ some 0)

theorem embedInputR_injective : Function.Injective embedInputR := by
  intro b₁ b₂ h
  cases b₁ <;> cases b₂
  · rfl
  · exfalso; have h0 := congrFun (congrArg Prod.snd (GammaR.sym.inj h)) 0; simp at h0
  · exfalso; have h0 := congrFun (congrArg Prod.snd (GammaR.sym.inj h)) 0; simp at h0
  · rfl

theorem embedInputR_ne_blankR (b : SigmaR) : embedInputR b ≠ blankR := by
  intro h; cases b <;> cases h

private def lookupByCode {α β : Type} [Encodable α] (b₀ : β) (f : α → β) : List α → ℕ → β
  | [], _ => b₀
  | x :: xs, k => if encode x = k then f x else lookupByCode b₀ f xs k

private lemma lookupByCode_encode {α β : Type} [Encodable α] (b₀ : β) (f : α → β) :
    ∀ {xs : List α} {a : α}, a ∈ xs → lookupByCode b₀ f xs (encode a) = f a
  | x :: xs, a, ha => by
    simp only [lookupByCode]
    split_ifs with h
    · rw [← encode_injective h]
    · rcases List.mem_cons.mp ha with rfl | ha'
      · exact absurd rfl h
      · exact lookupByCode_encode b₀ f ha'

private lemma primrec_lookupByCode {α β : Type} [Primcodable α] [Primcodable β]
    (b₀ : β) (f : α → β) (xs : List α) : Primrec (lookupByCode b₀ f xs) := by
  induction xs with
  | nil => exact Primrec.const b₀
  | cons x xs ih =>
    exact Primrec.ite (Primrec.eq.comp (Primrec.const (encode x)) Primrec.id)
      (Primrec.const (f x)) ih

private lemma primrec_of_mem_list {α β : Type} [Primcodable α] [Primcodable β]
    (xs : List α) (hxs : ∀ a : α, a ∈ xs) (b₀ : β) (f : α → β) : Primrec f :=
  ((primrec_lookupByCode b₀ f xs).comp Primrec.encode).of_eq fun a ↦
    lookupByCode_encode b₀ f (hxs a)

private lemma primrec_of_fin {m : ℕ} {β : Type} [Primcodable β] (f : Fin m → β) : Primrec f := by
  cases m with
  | zero =>
    exact Nat.Primrec.zero.of_eq fun n ↦ by
      rcases hd : decode (α := Fin 0) n with _ | a
      · simp
      · exact isEmptyElim a
  | succ m =>
    exact primrec_of_mem_list (List.finRange (m + 1)) List.mem_finRange (f 0) f

private lemma primrec_of_headMove {β : Type} [Primcodable β] (f : HeadMove → β) : Primrec f :=
  primrec_of_mem_list [.left, .right] (fun d ↦ by cases d <;> simp) (f .left) f

/-- Little-endian binary bit list of a natural number (`0 ↦ []`, `1 ↦ [true]`, `2 ↦ [false, true]`,
etc.), agreeing with `Turing.PartrecToTM2.trNat`. -/
def natToBits : ℕ → List Bool
  | 0 => []
  | n + 1 => ((n + 1) % 2 == 1) :: natToBits ((n + 1) / 2)
termination_by n => n

lemma natToBits_zero : natToBits 0 = [] := by simp [natToBits]

lemma natToBits_succ (n : ℕ) :
    natToBits (n + 1) = ((n + 1) % 2 == 1) :: natToBits ((n + 1) / 2) := by
  rw [natToBits]

lemma primrec_natToBits : Primrec natToBits := by
  have haux : Primrec fun p : Unit × ℕ ↦ natToBits p.2 := by
    have hlen : Primrec fun q : Unit × List (List Bool) ↦ q.2.length :=
      Primrec.list_length.comp Primrec.snd
    have hget : Primrec fun q : Unit × List (List Bool) ↦ q.2[q.2.length / 2]? :=
      Primrec.list_getElem?.comp Primrec.snd (Primrec.nat_div.comp hlen (Primrec.const 2))
    have hbit : Primrec fun q : Unit × List (List Bool) ↦ (q.2.length % 2 == 1) :=
      Primrec.eq.decide.comp (Primrec.nat_mod.comp hlen (Primrec.const 2)) (Primrec.const 1)
    have hcons : Primrec₂ fun (q : Unit × List (List Bool)) (bs : List Bool) ↦
        ((q.2.length % 2 == 1) :: bs) :=
      Primrec.list_cons.comp (hbit.comp Primrec.fst) Primrec.snd
    have hsucc : Primrec₂ fun (q : Unit × List (List Bool)) (_ : ℕ) ↦
        (q.2[q.2.length / 2]?).map fun bs ↦ ((q.2.length % 2 == 1) :: bs) :=
      (Primrec.option_map hget hcons).comp Primrec.fst |>.to₂
    refine Primrec.nat_strong_rec (σ := List Bool) (fun _ n ↦ natToBits n)
      (g := fun _ hist ↦ match hist.length with
        | 0 => some []
        | m + 1 => ((hist[(m + 1) / 2]?).map fun bs ↦ (((m + 1) % 2 == 1) :: bs))) ?_ ?_
    · refine (Primrec.nat_casesOn hlen (Primrec.const (some [])) hsucc).of_eq fun ⟨_, hist⟩ ↦ ?_
      cases hist <;> rfl
    · intro _ n
      cases n with
      | zero => simp [natToBits_zero]
      | succ m =>
        have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
        simp [natToBits_succ, hlt]
  exact haux.comp (Primrec.const () |>.pair Primrec.id)

lemma natToBits_injective : Function.Injective natToBits := by
  intro n₁
  induction n₁ using Nat.strong_induction_on with
  | ind n₁ ih =>
    intro n₂ heq
    cases n₁ with
    | zero =>
      cases n₂ with
      | zero => rfl
      | succ m₂ => rw [natToBits_zero, natToBits_succ] at heq; cases heq
    | succ m₁ =>
      cases n₂ with
      | zero => rw [natToBits_succ, natToBits_zero] at heq; cases heq
      | succ m₂ =>
        rw [natToBits_succ, natToBits_succ] at heq
        injection heq with hbit htail
        have hmod : (m₁ + 1) % 2 = (m₂ + 1) % 2 := by
          have hb1 : (m₁ + 1) % 2 = 0 ∨ (m₁ + 1) % 2 = 1 := by omega
          have hb2 : (m₂ + 1) % 2 = 0 ∨ (m₂ + 1) % 2 = 1 := by omega
          rcases hb1 with h1' | h1' <;> rcases hb2 with h2' | h2' <;> simp_all
        have hdiv : (m₁ + 1) / 2 = (m₂ + 1) / 2 :=
          ih ((m₁ + 1) / 2) (Nat.div_lt_self (Nat.succ_pos m₁) (by decide)) htail
        omega

/-- Ternary token encoding of `List ℕ` (`0` = separator, `1` = bit `0`, `2` = bit `1`). -/
def encodeList3 : List ℕ → List (Fin 3)
  | [] => []
  | a :: as => (natToBits a).map (fun b ↦ if b then 2 else 1) ++ 0 :: encodeList3 as

lemma primrec_encodeList3 : Primrec encodeList3 := by
  have hdigit : Primrec₂ fun (_ : List ℕ × ℕ × List ℕ × List (Fin 3)) (b : Bool) ↦
      if b then (2 : Fin 3) else 1 :=
    (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const true))
      (Primrec.const 2) (Primrec.const 1)).of_eq fun ⟨_, b⟩ ↦ by cases b <;> rfl
  have hbits : Primrec fun p : List ℕ × ℕ × List ℕ × List (Fin 3) ↦
      (natToBits p.2.1).map (fun b ↦ if b then (2 : Fin 3) else 1) :=
    Primrec.list_map (primrec_natToBits.comp (Primrec.fst.comp Primrec.snd)) hdigit
  have hstep : Primrec₂ fun (_ : List ℕ) (p : ℕ × List ℕ × List (Fin 3)) ↦
      (natToBits p.1).map (fun b ↦ if b then (2 : Fin 3) else 1) ++ 0 :: p.2.2 :=
    (Primrec.list_append.comp hbits
      (Primrec.list_cons.comp (Primrec.const 0)
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).to₂
  refine (Primrec.list_rec Primrec.id (Primrec.const []) hstep).of_eq fun l ↦ ?_
  induction l with
  | nil => rfl
  | cons a as ih => dsimp only at ih ⊢; rw [encodeList3, ← ih]; rfl

lemma encodeList3_injective : Function.Injective encodeList3 := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ h
    cases l₂ with
    | nil => rfl
    | cons a₂ _ =>
      simp only [encodeList3] at h
      cases hbits : natToBits a₂ <;> rw [hbits] at h <;> cases h
  | cons a₁ as₁ ih =>
    intro l₂ h
    cases l₂ with
    | nil =>
      simp only [encodeList3] at h
      cases hbits : natToBits a₁ <;> rw [hbits] at h <;> cases h
    | cons a₂ as₂ =>
      simp only [encodeList3] at h
      have hprefix : ∀ (bs₁ bs₂ : List Bool) (t₁ t₂ : List (Fin 3)),
          bs₁.map (fun b ↦ if b then (2 : Fin 3) else 1) ++ 0 :: t₁ =
          bs₂.map (fun b ↦ if b then (2 : Fin 3) else 1) ++ 0 :: t₂ → bs₁ = bs₂ ∧ t₁ = t₂ := by
        intro bs₁
        induction bs₁ with
        | nil =>
          intro bs₂ t₁ t₂ h'
          cases bs₂ with
          | nil => injection h' with _ ht; exact ⟨rfl, ht⟩
          | cons b₂ _ => cases b₂ <;> cases h'
        | cons b₁ bs₁ ihb =>
          intro bs₂ t₁ t₂ h'
          cases bs₂ with
          | nil => cases b₁ <;> cases h'
          | cons b₂ bs₂ =>
            have hb : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp at h' <;> rfl
            subst hb
            simp only [List.map_cons, List.cons_append, List.cons.injEq, true_and] at h'
            obtain ⟨hbs, ht⟩ := ihb bs₂ t₁ t₂ h'
            exact ⟨congrArg (b₁ :: ·) hbs, ht⟩
      obtain ⟨hbits, htail⟩ := hprefix (natToBits a₁) (natToBits a₂) _ _ h
      exact congrArg₂ List.cons (natToBits_injective hbits) (ih htail)

/-- Fixed computable injective input encoder $\mathrm{Input} : \mathbb{N}^* \to \Sigma_R^*$. -/
def tmInput (v : List ℕ) : List SigmaR :=
  (encodeList3 v).reverse.flatMap fun d ↦
    match d with
    | 0 => [.zero, .zero]
    | 1 => [.zero, .one]
    | 2 => [.one, .zero]

theorem primrec_tmInput : Primrec tmInput := by
  have htok : Primrec₂ fun (_ : List ℕ) (d : Fin 3) ↦
      match d with
      | 0 => [SigmaR.zero, SigmaR.zero]
      | 1 => [SigmaR.zero, SigmaR.one]
      | 2 => [SigmaR.one, SigmaR.zero] :=
    (primrec_of_fin fun d : Fin 3 ↦
      match d with
      | 0 => [SigmaR.zero, SigmaR.zero]
      | 1 => [SigmaR.zero, SigmaR.one]
      | 2 => [SigmaR.one, SigmaR.zero]).comp Primrec.snd |>.to₂
  exact Primrec.list_flatMap (Primrec.list_reverse.comp primrec_encodeList3) htok

theorem computable_tmInput : Computable tmInput :=
  primrec_tmInput.to_comp

theorem tmInput_injective : Function.Injective tmInput := by
  have hflat : Function.Injective fun l : List (Fin 3) ↦
      l.flatMap fun d ↦
        match d with
        | 0 => [SigmaR.zero, SigmaR.zero]
        | 1 => [SigmaR.zero, SigmaR.one]
        | 2 => [SigmaR.one, SigmaR.zero] := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ h
      cases l₂ with
      | nil => rfl
      | cons d₂ _ =>
        rcases d₂ with ⟨_ | _ | _ | k, hk⟩ <;> [cases h; cases h; cases h; omega]
    | cons d₁ l₁ ih =>
      intro l₂ h
      cases l₂ with
      | nil =>
        rcases d₁ with ⟨_ | _ | _ | k, hk⟩ <;> [cases h; cases h; cases h; omega]
      | cons d₂ l₂ =>
        rcases d₁ with ⟨_ | _ | _ | k₁, hk₁⟩ <;> rcases d₂ with ⟨_ | _ | _ | k₂, hk₂⟩ <;>
          first
          | omega
          | cases h
          | (simp only [List.flatMap_cons, List.nil_append, List.cons_append, List.cons.injEq] at h
             exact congrArg _ (ih h.2.2))
  intro v₁ v₂ h
  exact encodeList3_injective (List.reverse_injective (hflat h))

/-- Strip trailing `blk` symbols from a word. -/
def stripTrailingBlank {Γ : Type} [DecidableEq Γ] (blk : Γ) (w : List Γ) : List Γ :=
  (w.reverse.dropWhile (· == blk)).reverse

lemma stripTrailingBlank_getLast? {Γ : Type} [DecidableEq Γ] (blk : Γ) (w : List Γ) :
    (stripTrailingBlank blk w).getLast? ≠ some blk := by
  simp only [stripTrailingBlank, List.getLast?_reverse]
  intro h
  have hnot := List.head?_dropWhile_not (p := (· == blk)) (l := w.reverse)
  rw [h] at hnot; simp at hnot

lemma stripTrailingBlank_eq_self {Γ : Type} [DecidableEq Γ] (blk : Γ) {w : List Γ}
    (h : w.getLast? ≠ some blk) : stripTrailingBlank blk w = w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton u a _ =>
    have ha : a ≠ blk := fun heq ↦ h (by simp [heq])
    simp [stripTrailingBlank, beq_eq_false_iff_ne.mpr ha]

lemma stripTrailingBlank_append_blank {Γ : Type} [DecidableEq Γ] (blk : Γ) (w : List Γ) :
    stripTrailingBlank blk (w ++ [blk]) = stripTrailingBlank blk w := by
  simp [stripTrailingBlank]

lemma tapeOfWord_stripTrailingBlank {Γ : Type} [DecidableEq Γ] (blk : Γ) (w : List Γ) :
    tapeOfWord blk (stripTrailingBlank blk w) = tapeOfWord blk w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton u a ih =>
    by_cases ha : a = blk
    · subst ha; rw [stripTrailingBlank_append_blank, ih, tapeOfWord_append_blank]
    · rw [stripTrailingBlank_eq_self blk (by simp [ha])]

/-- Computable equivalence `GammaCore ≃ Fin 1250`. -/
def equivGammaCoreFin : GammaCore ≃ Fin 1250 :=
  let eOpt : Option (Fin 4) ≃ Fin 5 :=
    { toFun := fun | none => 0 | some i => i.succ
      invFun := fun i ↦ if h : i.1 = 0 then none else some ⟨i.1 - 1, by omega⟩
      left_inv := fun o ↦ by cases o <;> simp
      right_inv := fun i ↦ by dsimp; split_ifs with h <;> exact Fin.ext (by dsimp; omega) }
  let ePi : (Fin 4 → Fin 5) ≃ Fin 625 :=
    { toFun := fun f ↦ ⟨(f 0).1 + 5 * ((f 1).1 + 5 * ((f 2).1 + 5 * (f 3).1)), by omega⟩
      invFun := fun k i ↦ match i with
        | 0 => ⟨k.1 % 5, by omega⟩ | 1 => ⟨(k.1 / 5) % 5, by omega⟩
        | 2 => ⟨(k.1 / 25) % 5, by omega⟩ | 3 => ⟨(k.1 / 125) % 5, by omega⟩
      left_inv := fun f ↦ by
        funext i
        have := (f 0).2; have := (f 1).2; have := (f 2).2; have := (f 3).2
        rcases i with ⟨_ | _ | _ | _ | k, hk⟩ <;> ext <;> dsimp <;> omega
      right_inv := fun k ↦ by ext; dsimp; omega }
  { toFun := fun p ↦ ⟨(if p.1 then 625 else 0) + (ePi (fun i ↦ eOpt (p.2 i))).1,
      by have := (ePi (fun i ↦ eOpt (p.2 i))).2; split_ifs <;> omega⟩
    invFun := fun k ↦ (decide (625 ≤ k.1), fun i ↦ eOpt.symm (ePi.symm ⟨k.1 % 625, by omega⟩ i))
    left_inv := fun ⟨b, f⟩ ↦ by
      have hlt : (ePi (fun i ↦ eOpt (f i))).1 < 625 := (ePi _).2
      apply Prod.ext
      · cases b <;> simp
      · funext i; cases b <;> simp [Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
    right_inv := fun k ↦ by
      apply Fin.ext; dsimp only; have hk : k.1 < 1250 := k.2
      by_cases h : 625 ≤ k.1 <;> (simp [h, ePi.apply_symm_apply]; omega) }

/-- Computable equivalence isolating `blankR` as `none` and the 2502 non-blank symbols of
`GammaR` as `some (r : Fin 2502)`. -/
def equivGammaROpt : GammaR ≃ Option (Fin 2502) where
  toFun
    | .blank => none | .mark => some 0
    | .sym c => some ⟨(equivGammaCoreFin c).1 + 1, by omega⟩
    | .tagged none => some 1251
    | .tagged (some c) => some ⟨(equivGammaCoreFin c).1 + 1252, by omega⟩
  invFun
    | none => .blank
    | some r =>
      if h0 : r.1 = 0 then .mark
      else if h1 : r.1 < 1251 then .sym (equivGammaCoreFin.symm ⟨r.1 - 1, by omega⟩)
      else if h2 : r.1 = 1251 then .tagged none
      else .tagged (some (equivGammaCoreFin.symm ⟨r.1 - 1252, by omega⟩))
  left_inv a := by
    cases a with
    | blank | mark => rfl
    | sym c =>
      have hc := (equivGammaCoreFin c).2; dsimp only
      split_ifs with h0 h1 <;> first | omega | simp
    | tagged o =>
      cases o with
      | none => rfl
      | some c =>
        have hc := (equivGammaCoreFin c).2; dsimp only
        split_ifs with h0 h1 h2 <;> first | omega | simp
  right_inv o := by
    cases o with
    | none => rfl
    | some r =>
      dsimp only
      split_ifs with h0 h1 h2
      · exact congrArg some (Fin.ext h0.symm)
      · simp only [Equiv.apply_symm_apply, Option.some.injEq]; exact Fin.ext (by dsimp; omega)
      · exact congrArg some (Fin.ext h2.symm)
      · simp only [Equiv.apply_symm_apply, Option.some.injEq]; exact Fin.ext (by dsimp; omega)

lemma equivGammaROpt_blankR : equivGammaROpt blankR = none := rfl

lemma equivGammaROpt_eq_none_iff (a : GammaR) : equivGammaROpt a = none ↔ a = blankR := by
  constructor
  · intro h; apply equivGammaROpt.injective; simpa [equivGammaROpt_blankR] using h
  · rintro rfl; rfl

private def allGammaR : List GammaR :=
  (none :: (List.finRange 2502).map some).map equivGammaROpt.symm

private lemma mem_allGammaR (a : GammaR) : a ∈ allGammaR := by
  simp only [allGammaR, List.mem_map, List.mem_cons, List.mem_finRange, true_and]
  rcases h : equivGammaROpt a with _ | r
  · exact ⟨none, Or.inl rfl, by rw [← h, Equiv.symm_apply_apply]⟩
  · exact ⟨some r, Or.inr ⟨r, rfl⟩, by rw [← h, Equiv.symm_apply_apply]⟩

private lemma primrec_of_gammaR {β : Type} [Primcodable β] (f : GammaR → β) : Primrec f :=
  primrec_of_mem_list allGammaR mem_allGammaR (f .blank) f

/-- Bijective base-2503 encoding of `List (Option (Fin 2502))` into `ℕ`. -/
def encOptList : List (Option (Fin 2502)) → ℕ
  | [] => 0
  | none :: xs => 1 + 2503 * encOptList xs
  | some r :: xs => (r.1 + 2) + 2503 * encOptList xs

/-- Inverse of `encOptList`, decoding `ℕ` into `List (Option (Fin 2502))`. -/
def decOptList : ℕ → List (Option (Fin 2502))
  | 0 => []
  | m + 1 =>
    let d := m % 2503
    let q := m / 2503
    (if _ : d = 0 then none
      else some ⟨d.pred, by
        have := Nat.mod_lt m (by decide : 0 < 2503)
        rw [Nat.pred_eq_sub_one]; omega⟩) ::
      decOptList q
termination_by n => n

lemma decOptList_zero : decOptList 0 = [] := by simp [decOptList]

lemma decOptList_succ (m : ℕ) :
    decOptList (m + 1) =
      let d := m % 2503
      let q := m / 2503
      (if _ : d = 0 then none
        else some ⟨d.pred, by
          have := Nat.mod_lt m (by decide : 0 < 2503)
          rw [Nat.pred_eq_sub_one]; omega⟩) ::
        decOptList q := by
  rw [decOptList]

lemma decOptList_encOptList (xs : List (Option (Fin 2502))) :
    decOptList (encOptList xs) = xs := by
  induction xs with
  | nil => simp [encOptList, decOptList_zero]
  | cons x xs ih =>
    cases x with
    | none =>
      have h1 : encOptList (none :: xs) = (0 + 2503 * encOptList xs) + 1 := by
        simp [encOptList]; omega
      rw [h1, decOptList_succ]
      simp [Nat.mul_mod_right, Nat.mul_div_right _ (by decide : 0 < 2503), ih]
    | some r =>
      have h1 : encOptList (some r :: xs) = ((r.1 + 1) + 2503 * encOptList xs) + 1 := by
        simp [encOptList]; omega
      have hlt : r.1 + 1 < 2503 := by omega
      rw [h1, decOptList_succ]
      have hmod : ((r.1 + 1) + 2503 * encOptList xs) % 2503 = r.1 + 1 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      have hdiv : ((r.1 + 1) + 2503 * encOptList xs) / 2503 = encOptList xs := by
        rw [Nat.add_mul_div_left _ _ (by decide : 0 < 2503), Nat.div_eq_of_lt hlt, zero_add]
      simp only [hmod, hdiv, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        Nat.pred_succ, Fin.eta, ih]

lemma encOptList_decOptList (n : ℕ) : encOptList (decOptList n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [decOptList_zero, encOptList]
    | succ m =>
      rw [decOptList_succ]; dsimp only
      have hlt : m / 2503 < m + 1 := Nat.lt_succ_of_le (Nat.div_le_self m 2503)
      split_ifs with hd
      · simp only [encOptList, ih (m / 2503) hlt]
        have hdm := Nat.div_add_mod m 2503; omega
      · simp only [encOptList, ih (m / 2503) hlt]
        have hdm := Nat.div_add_mod m 2503
        have hp : (m % 2503).pred + 2 = m % 2503 + 1 := by
          have : m % 2503 ≥ 1 := Nat.pos_of_ne_zero hd
          rw [Nat.pred_eq_sub_one]; omega
        omega

lemma primrec_encOptList : Primrec encOptList := by
  have hhead : Primrec fun p : List (Option (Fin 2502)) × Option (Fin 2502) ×
      List (Option (Fin 2502)) × ℕ ↦
      match p.2.1 with | none => 1 | some r => r.1 + 2 :=
    (Primrec.option_casesOn (Primrec.fst.comp Primrec.snd) (Primrec.const 1)
      (Primrec.nat_add.comp (Primrec.fin_val.comp Primrec.snd) (Primrec.const 2)).to₂).of_eq
      fun q ↦ by cases q.2.1 <;> rfl
  have hstep : Primrec₂ fun (_ : List (Option (Fin 2502)))
      (p : Option (Fin 2502) × List (Option (Fin 2502)) × ℕ) ↦
      (match p.1 with | none => 1 | some r => r.1 + 2) + 2503 * p.2.2 :=
    (Primrec.nat_add.comp hhead
      (Primrec.nat_mul.comp (Primrec.const 2503)
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).to₂
  refine (Primrec.list_rec Primrec.id (Primrec.const 0) hstep).of_eq fun xs ↦ ?_
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [id_eq] at ih ⊢
    cases x <;> dsimp only [encOptList] <;> rw [← ih]

lemma primrec_decOptList : Primrec decOptList := by
  have haux : Primrec fun p : Unit × ℕ ↦ decOptList p.2 := by
    have hlen : Primrec fun q : Unit × List (List (Option (Fin 2502))) ↦ q.2.length :=
      Primrec.list_length.comp Primrec.snd
    have hm : Primrec fun r : (Unit × List (List (Option (Fin 2502)))) × ℕ ↦ r.2 := Primrec.snd
    have hd : Primrec fun r : (Unit × List (List (Option (Fin 2502)))) × ℕ ↦ r.2 % 2503 :=
      Primrec.nat_mod.comp hm (Primrec.const 2503)
    have hget : Primrec fun r : (Unit × List (List (Option (Fin 2502)))) × ℕ ↦
        r.1.2[r.2 / 2503]? :=
      Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.nat_div.comp hm (Primrec.const 2503))
    have hidx : Primrec fun r : (Unit × List (List (Option (Fin 2502)))) × ℕ ↦
        if r.2 % 2503 = 0 then 0 else (r.2 % 2503).pred :=
      Primrec.ite (Primrec.eq.comp hd (Primrec.const 0)) (Primrec.const 0) (Primrec.pred.comp hd)
    have hfin : Primrec fun r : (Unit × List (List (Option (Fin 2502)))) × ℕ ↦
        (⟨if r.2 % 2503 = 0 then 0 else (r.2 % 2503).pred,
          by have := Nat.mod_lt r.2 (by decide : 0 < 2503); split_ifs with h0
             · decide
             · rw [Nat.pred_eq_sub_one]; omega⟩ : Fin 2502) := by
      refine (Primrec.option_getD.comp (Primrec.decode.comp hidx) (Primrec.const 0)).of_eq
        fun r ↦ ?_
      set k := if r.2 % 2503 = 0 then 0 else (r.2 % 2503).pred
      have hk : k < 2502 := by
        have := Nat.mod_lt r.2 (by decide : 0 < 2503)
        dsimp only [k]; split_ifs with h0 <;> [decide; (rw [Nat.pred_eq_sub_one]; omega)]
      have hdec : decode (α := Fin 2502) k = some ⟨k, hk⟩ := encodek (⟨k, hk⟩ : Fin 2502)
      rw [hdec]; rfl
    have helem : Primrec fun r : (Unit × List (List (Option (Fin 2502)))) × ℕ ↦
        (if _ : r.2 % 2503 = 0 then none
          else some ⟨(r.2 % 2503).pred,
            by have := Nat.mod_lt r.2 (by decide : 0 < 2503)
               rw [Nat.pred_eq_sub_one]; omega⟩ : Option (Fin 2502)) :=
      (Primrec.ite (Primrec.eq.comp hd (Primrec.const 0)) (Primrec.const none)
        (Primrec.option_some.comp hfin)).of_eq fun r ↦ by
        by_cases h0 : r.2 % 2503 = 0 <;> simp [h0]
    have hcons : Primrec₂ fun (r : (Unit × List (List (Option (Fin 2502)))) × ℕ)
        (xs : List (Option (Fin 2502))) ↦
        (if _ : r.2 % 2503 = 0 then none
          else some ⟨(r.2 % 2503).pred,
            by have := Nat.mod_lt r.2 (by decide : 0 < 2503)
               rw [Nat.pred_eq_sub_one]; omega⟩ : Option (Fin 2502)) :: xs :=
      Primrec.list_cons.comp (helem.comp Primrec.fst) Primrec.snd
    have hg : Primrec fun q : Unit × List (List (Option (Fin 2502))) ↦
        match q.2.length with
        | 0 => (some [] : Option (List (Option (Fin 2502))))
        | m + 1 => (q.2[m / 2503]?).map fun xs ↦
          ((if _ : m % 2503 = 0 then none
            else some ⟨(m % 2503).pred,
              by have := Nat.mod_lt m (by decide : 0 < 2503)
                 rw [Nat.pred_eq_sub_one]; omega⟩) : Option (Fin 2502)) :: xs := by
      refine (Primrec.nat_casesOn hlen (Primrec.const (some []))
        (Primrec.option_map hget hcons).to₂).of_eq fun ⟨_, hist⟩ ↦ ?_
      cases hist <;> rfl
    refine Primrec.nat_strong_rec (σ := List (Option (Fin 2502)))
      (fun _ n ↦ decOptList n) hg.to₂ fun _ n ↦ ?_
    cases n with
    | zero => simp [decOptList_zero]
    | succ m =>
      have hlt : m / 2503 < m + 1 := Nat.lt_succ_of_le (Nat.div_le_self m 2503)
      simp [decOptList_succ, hlt]
  exact haux.comp (Primrec.const () |>.pair Primrec.id)

/-- Fixed computable output decoder $\mathrm{Output} : \Gamma_R^* \to \mathbb{N}$ mapping words over
$\Gamma_R$ (after stripping trailing blanks) bijectively onto $\mathbb{N}$. -/
def tmOutput (w : List GammaR) : ℕ :=
  match ((stripTrailingBlank blankR w).map equivGammaROpt).reverse with
  | [] => 0
  | none :: _ => 0
  | some r :: uRev => 1 + r.1 + 2502 * encOptList uRev.reverse

/-- Computable right-inverse of `tmOutput` producing trailing-blank-free words in $\Gamma_R^*$. -/
def tmOutputInv : ℕ → List GammaR
  | 0 => []
  | m + 1 =>
    (decOptList (m / 2502)).map equivGammaROpt.symm ++
      [equivGammaROpt.symm (some ⟨m % 2502, Nat.mod_lt m (by decide)⟩)]

theorem tmOutputInv_getLast? (y : ℕ) : (tmOutputInv y).getLast? ≠ some blankR := by
  cases y with
  | zero => simp [tmOutputInv]
  | succ m =>
    simp only [tmOutputInv, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast?_singleton, ne_eq, Option.some.injEq]
    intro h; have h' := congrArg equivGammaROpt h; simp [equivGammaROpt_blankR] at h'

theorem tmOutput_tmOutputInv (y : ℕ) : tmOutput (tmOutputInv y) = y := by
  cases y with
  | zero => simp [tmOutput, tmOutputInv, stripTrailingBlank]
  | succ m =>
    rw [tmOutput, stripTrailingBlank_eq_self blankR (tmOutputInv_getLast? (m + 1))]
    simp only [tmOutputInv, List.map_append, List.map_map, Function.comp_def,
      List.map_singleton, List.reverse_append, List.reverse_singleton,
      List.singleton_append, Equiv.apply_symm_apply]
    simp only [List.map_id', List.reverse_reverse, encOptList_decOptList]
    have hdm := Nat.div_add_mod m 2502; omega

theorem tmOutput_append_blankR (w : List GammaR) :
    tmOutput (w ++ [blankR]) = tmOutput w := by
  simp [tmOutput, stripTrailingBlank_append_blank]

theorem tmOutputInv_tmOutput {w : List GammaR} (hw : w.getLast? ≠ some blankR) :
    tmOutputInv (tmOutput w) = w := by
  rw [tmOutput, stripTrailingBlank_eq_self blankR hw]
  rcases hrev : (w.map equivGammaROpt).reverse with _ | ⟨x, uRev⟩
  · have hm : w.map equivGammaROpt = [] := List.reverse_eq_nil_iff.mp hrev
    have hw_nil : w = [] := List.map_eq_nil_iff.mp hm
    subst hw_nil; rfl
  · cases x with
    | none =>
      exfalso
      have hhead : (w.map equivGammaROpt).reverse.head? = some none := by rw [hrev]; rfl
      rw [← List.getLast?_reverse, List.reverse_reverse, List.getLast?_map] at hhead
      rcases hwlast : w.getLast? with _ | a
      · rw [hwlast] at hhead; cases hhead
      · rw [hwlast] at hhead
        simp only [Option.map_some, Option.some.injEq, equivGammaROpt_eq_none_iff] at hhead
        exact hw (hwlast.trans (congrArg some hhead))
    | some r =>
      dsimp only
      have hval : 1 + r.1 + 2502 * encOptList uRev.reverse =
          (r.1 + 2502 * encOptList uRev.reverse) + 1 := by omega
      rw [hval]; dsimp only [tmOutputInv]
      have hdiv : (r.1 + 2502 * encOptList uRev.reverse) / 2502 = encOptList uRev.reverse := by
        rw [Nat.add_mul_div_left _ _ (by decide : 0 < 2502), Nat.div_eq_of_lt r.2, zero_add]
      have hmod : (r.1 + 2502 * encOptList uRev.reverse) % 2502 = r.1 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.2]
      have hfin : (⟨(r.1 + 2502 * encOptList uRev.reverse) % 2502,
          Nat.mod_lt _ (by decide)⟩ : Fin 2502) = r := Fin.ext hmod
      rw [hdiv, decOptList_encOptList, hfin]
      have hwmap : w.map equivGammaROpt = uRev.reverse ++ [some r] := by
        have := congrArg List.reverse hrev
        simpa using this
      have := congrArg (List.map equivGammaROpt.symm) hwmap
      simpa [List.map_map, Function.comp_def] using this.symm

theorem tmOutput_injective {w₁ w₂ : List GammaR}
    (h₁ : w₁.getLast? ≠ some blankR) (h₂ : w₂.getLast? ≠ some blankR)
    (h : tmOutput w₁ = tmOutput w₂) : w₁ = w₂ := by
  rw [← tmOutputInv_tmOutput h₁, ← tmOutputInv_tmOutput h₂, h]

private lemma primrec_dropWhile_eq {α : Type} [DecidableEq α] [Primcodable α] (a₀ : α) :
    Primrec (List.dropWhile (fun a : α ↦ a == a₀)) := by
  have hstep : Primrec₂ fun (_ : List α) (p : α × List α × List α) ↦
      cond (p.1 == a₀) p.2.2 (p.1 :: p.2.1) :=
    (Primrec.cond (Primrec.beq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const a₀))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))).to₂
  refine (Primrec.list_rec Primrec.id (Primrec.const []) hstep).of_eq fun l ↦ ?_
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [id_eq] at ih ⊢
    rw [List.dropWhile_cons, ← ih]
    cases (a == a₀) <;> rfl

theorem primrec_tmOutput : Primrec tmOutput := by
  have hstrip : Primrec (stripTrailingBlank blankR) :=
    Primrec.list_reverse.comp ((primrec_dropWhile_eq blankR).comp Primrec.list_reverse)
  have hrev : Primrec fun w : List GammaR ↦
      ((stripTrailingBlank blankR w).map equivGammaROpt).reverse :=
    Primrec.list_reverse.comp
      (Primrec.list_map hstrip ((primrec_of_gammaR equivGammaROpt).comp Primrec.snd).to₂)
  have hsome : Primrec₂ fun (p : Option (Fin 2502) × List (Option (Fin 2502)))
      (r : Fin 2502) ↦ 1 + r.1 + 2502 * encOptList p.2.reverse :=
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.const 1) (Primrec.fin_val.comp Primrec.snd))
      (Primrec.nat_mul.comp (Primrec.const 2502)
        (primrec_encOptList.comp (Primrec.list_reverse.comp (Primrec.snd.comp Primrec.fst))))).to₂
  have hinner : Primrec fun p : Option (Fin 2502) × List (Option (Fin 2502)) ↦
      match p.1 with | none => 0 | some r => 1 + r.1 + 2502 * encOptList p.2.reverse :=
    (Primrec.option_casesOn Primrec.fst (Primrec.const 0) hsome).of_eq fun p ↦ by
      cases p.1 <;> rfl
  refine (Primrec.list_casesOn hrev (Primrec.const 0)
    (hinner.comp Primrec.snd).to₂).of_eq fun w ↦ ?_
  simp only [tmOutput]
  cases ((stripTrailingBlank blankR w).map equivGammaROpt).reverse with
  | nil => rfl
  | cons x _ => cases x <;> rfl

theorem computable_tmOutput : Computable tmOutput :=
  primrec_tmOutput.to_comp

theorem primrec_tmOutputInv : Primrec tmOutputInv := by
  have heqSymm : Primrec (equivGammaROpt.symm : Option (Fin 2502) → GammaR) := by
    have hnone : Primrec (fun _ : Option (Fin 2502) ↦ blankR) := Primrec.const blankR
    have hsome : Primrec₂ fun (_ : Option (Fin 2502)) (r : Fin 2502) ↦
        equivGammaROpt.symm (some r) :=
      (primrec_of_fin fun r : Fin 2502 ↦ equivGammaROpt.symm (some r)).comp Primrec.snd |>.to₂
    exact (Primrec.option_casesOn Primrec.id hnone hsome).of_eq fun o ↦ by
      cases o <;> rfl
  have hpref : Primrec fun p : ℕ × ℕ ↦ (decOptList (p.2 / 2502)).map equivGammaROpt.symm :=
    Primrec.list_map
      (primrec_decOptList.comp (Primrec.nat_div.comp Primrec.snd (Primrec.const 2502)))
      (heqSymm.comp Primrec.snd).to₂
  have hmod : Primrec fun p : ℕ × ℕ ↦ p.2 % 2502 :=
    Primrec.nat_mod.comp Primrec.snd (Primrec.const 2502)
  have hrem : Primrec fun p : ℕ × ℕ ↦
      (⟨p.2 % 2502, Nat.mod_lt p.2 (by decide)⟩ : Fin 2502) := by
    refine (Primrec.option_getD.comp (Primrec.decode.comp hmod) (Primrec.const 0)).of_eq
      fun p ↦ ?_
    have hdec : decode (α := Fin 2502) (p.2 % 2502) =
        some ⟨p.2 % 2502, Nat.mod_lt p.2 (by decide)⟩ :=
      encodek (⟨p.2 % 2502, Nat.mod_lt p.2 (by decide)⟩ : Fin 2502)
    rw [hdec]; rfl
  have hlast : Primrec fun p : ℕ × ℕ ↦
      [equivGammaROpt.symm (some ⟨p.2 % 2502, Nat.mod_lt p.2 (by decide)⟩)] :=
    Primrec.list_cons.comp (heqSymm.comp (Primrec.option_some.comp hrem)) (Primrec.const [])
  refine (Primrec.nat_casesOn Primrec.id (Primrec.const [])
    (Primrec.list_append.comp hpref hlast).to₂).of_eq fun y ↦ ?_
  cases y <;> rfl

theorem computable_tmOutputInv : Computable tmOutputInv :=
  primrec_tmOutputInv.to_comp

/-! #### Definition 9: General Recursive Partial Functions -/

/-- Acceptance and computation predicate for `TextbookTM` (Definition 9): machine `M` with state
space `Fin m` and initial state $q_0 = n$ computes $f : \mathbb{N}^n \rightharpoonup \mathbb{N}$
when `M.embedInput` injects $\Sigma_R$ into $\Gamma_R \setminus \{\square\}$, `M` halts in an
accepting state with a trailing-blank-free output word `w` satisfying `tmOutput w = f x` whenever
$x \in \mathrm{dom}(f)$, and never reaches an accepting state when $x \notin \mathrm{dom}(f)$. -/
def TextbookTMComputes {m n : ℕ} (hn : n < m)
    (M : TextbookTM (Fin m) GammaR SigmaR) (f : PartFn n) : Prop :=
  Function.Injective M.embedInput ∧
    (∀ s, M.embedInput s ≠ M.blank) ∧
    M.q₀ = ⟨n, hn⟩ ∧
    ∀ x : Fin n → ℕ,
      ((f x).Dom →
        ∃ qf ∈ M.accept, ∃ w : List GammaR,
          w.getLast? ≠ some M.blank ∧
          TMReaches M ⟨tapeOfWord M.blank ((tmInput (List.ofFn x)).map M.embedInput), M.q₀⟩
            ⟨tapeOfWord M.blank w, qf⟩ ∧
          tmOutput w ∈ f x) ∧
      (¬ (f x).Dom →
        ∀ qf ∈ M.accept, ∀ w : List GammaR,
          ¬ TMReaches M ⟨tapeOfWord M.blank ((tmInput (List.ofFn x)).map M.embedInput), M.q₀⟩
            ⟨tapeOfWord M.blank w, qf⟩)

/-- A partial function $f : \mathbb{N}^n \rightharpoonup \mathbb{N}$ is general recursive
($f \in R(\mathbb{N})$) if there exists a Turing machine $M$ over $(\Gamma_R, \Sigma_R)$ with
$q_0 = n$ computing $f$. -/
def IsGeneralRecursive {n : ℕ} (f : PartFn n) : Prop :=
  ∃ (m : ℕ) (hn : n < m) (M : TextbookTM (Fin m) GammaR SigmaR), TextbookTMComputes hn M f

/-! ### Equivalence of General Recursive and Partial Recursive Functions -/

section EquivalenceProof

/-! #### Part 1: General Recursive Implies Partial Recursive (`IsGeneralRecursive f → Partrec f`) -/

private def tapeOfTriad {Γ : Type} (blk : Γ) (leftHalf : List Γ) (head : Γ)
    (rightHalf : List Γ) : ℤ → Γ
  | Int.ofNat 0 => head
  | Int.ofNat (k + 1) => rightHalf.getD k blk
  | Int.negSucc k => leftHalf.getD k blk

private lemma tapeOfTriad_init {Γ : Type} (blk : Γ) (w : List Γ) :
    tapeOfTriad blk [] (w.headD blk) w.tail = tapeOfWord blk w := by
  funext n; rcases n with (_ | k) | k
  · cases w <;> simp [tapeOfTriad, tapeOfWord]
  · cases w with
    | nil => simp [tapeOfTriad, tapeOfWord]
    | cons a l =>
      change l.getD k blk = tapeOfWord blk (a :: l) ((k + 1 : ℕ) : ℤ)
      unfold tapeOfWord; split_ifs with h
      · simp only [Int.toNat_natCast, List.getElem_cons_succ, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp at h; omega : k < l.length), Option.getD_some]
      · simp [List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by simp at h; omega : l.length ≤ k)]
  · simp [tapeOfTriad, tapeOfWord]

private lemma tapeOfTriad_step_left {Γ : Type} (blk : Γ) (leftHalf : List Γ) (head : Γ)
    (rightHalf : List Γ) (s' : Γ) :
    (fun n : ℤ ↦ if n = 1 then s' else tapeOfTriad blk leftHalf head rightHalf (n - 1)) =
      tapeOfTriad blk leftHalf.tail (leftHalf.headD blk) (s' :: rightHalf) := by
  funext n; rcases n with (_ | _ | k) | k
  · cases leftHalf <;> rfl
  · rfl
  · have hne : ((k + 2 : ℕ) : ℤ) ≠ 1 := by omega
    have hsub : ((k + 2 : ℕ) : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) := by omega
    change (if ((k + 2 : ℕ) : ℤ) = 1 then s'
      else tapeOfTriad blk leftHalf head rightHalf (((k + 2 : ℕ) : ℤ) - 1)) = _
    rw [ite_eq_right (fun h ↦ absurd h hne), hsub]; rfl
  · rw [ite_eq_right (fun h ↦ absurd h (by omega : Int.negSucc k ≠ 1))]
    cases leftHalf <;> rfl

private lemma tapeOfTriad_step_right {Γ : Type} (blk : Γ) (leftHalf : List Γ) (head : Γ)
    (rightHalf : List Γ) (s' : Γ) :
    (fun n : ℤ ↦ if n = -1 then s' else tapeOfTriad blk leftHalf head rightHalf (n + 1)) =
      tapeOfTriad blk (s' :: leftHalf) (rightHalf.headD blk) rightHalf.tail := by
  funext n; rcases n with (_ | k) | (_ | k)
  · cases rightHalf <;> rfl
  · have hne : ((k + 1 : ℕ) : ℤ) ≠ -1 := by omega
    have hadd : ((k + 1 : ℕ) : ℤ) + 1 = ((k + 2 : ℕ) : ℤ) := by omega
    change (if ((k + 1 : ℕ) : ℤ) = -1 then s'
      else tapeOfTriad blk leftHalf head rightHalf (((k + 1 : ℕ) : ℤ) + 1)) = _
    rw [ite_eq_right (fun h ↦ absurd h hne), hadd]
    cases rightHalf <;> rfl
  · rfl
  · have hne : -((k + 2 : ℕ) : ℤ) ≠ -1 := by omega
    have hadd : -((k + 2 : ℕ) : ℤ) + 1 = -((k + 1 : ℕ) : ℤ) := by omega
    change (if -((k + 2 : ℕ) : ℤ) = -1 then s'
      else tapeOfTriad blk leftHalf head rightHalf (-((k + 2 : ℕ) : ℤ) + 1)) = _
    rw [ite_eq_right (fun h ↦ absurd h hne), hadd]; rfl

private lemma tapeOfTriad_eq_stripTrailingBlank {Γ : Type} [DecidableEq Γ] (blk : Γ)
    {leftHalf : List Γ} {head : Γ} {rightHalf : List Γ} (hall : leftHalf.all (· == blk) = true) :
    tapeOfTriad blk leftHalf head rightHalf =
      tapeOfWord blk (stripTrailingBlank blk (head :: rightHalf)) := by
  rw [tapeOfWord_stripTrailingBlank, List.all_eq_true] at *; funext n
  rcases n with (_ | k) | k
  · simp [tapeOfTriad, tapeOfWord]
  · change rightHalf.getD k blk = tapeOfWord blk (head :: rightHalf) ((k + 1 : ℕ) : ℤ)
    unfold tapeOfWord; split_ifs with h
    · simp only [Int.toNat_natCast, List.getElem_cons_succ, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp at h; omega : k < rightHalf.length), Option.getD_some]
    · simp [List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simp at h; omega : rightHalf.length ≤ k)]
  · have hnotle : ¬ ((0 : ℤ) ≤ Int.negSucc k) := by omega
    simp only [tapeOfTriad, tapeOfWord, hnotle, false_and, ↓reduceDIte, List.getD_eq_getElem?_getD]
    rcases hget : leftHalf[k]? with _ | a
    · rfl
    · simpa using hall a (List.mem_of_getElem? hget)

private lemma tapeOfTriad_ne_tapeOfWord_of_all_false {Γ : Type} [DecidableEq Γ] (blk : Γ)
    {leftHalf : List Γ} {head : Γ} {rightHalf : List Γ} (hall : leftHalf.all (· == blk) = false)
    (w : List Γ) : tapeOfTriad blk leftHalf head rightHalf ≠ tapeOfWord blk w := by
  intro heq; rw [List.all_eq_false] at hall
  obtain ⟨a, ha, hne⟩ := hall; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
  have hcell := congrFun heq (Int.negSucc k)
  have hnotle : ¬ ((0 : ℤ) ≤ Int.negSucc k) := by omega
  simp only [tapeOfTriad, tapeOfWord, hnotle, false_and, ↓reduceDIte,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at hcell
  exact (beq_iff_eq.not.mp hne) hcell

private abbrev TriadCfg (m : ℕ) := Fin m × GammaR × List GammaR × List GammaR

private def triadToTotal {m : ℕ} (blk : GammaR) (c : TriadCfg m) :
    TMTotalState (Fin m) GammaR :=
  ⟨tapeOfTriad blk c.2.2.1 c.2.1 c.2.2.2, c.1⟩

private def stepTriad {m : ℕ} (M : TextbookTM (Fin m) GammaR SigmaR) :
    Option (TriadCfg m) → Option (TriadCfg m)
  | none => none
  | some (q, head, leftHalf, rightHalf) =>
    if q ∈ M.accept then none
    else match M.delta q head with
      | none => none
      | some (q', s', .left) =>
        some (q', leftHalf.headD M.blank, leftHalf.tail, s' :: rightHalf)
      | some (q', s', .right) =>
        some (q', rightHalf.headD M.blank, s' :: leftHalf, rightHalf.tail)

private abbrev StepPair (m : ℕ) := Option (TriadCfg m) × TriadCfg m
private abbrev StepIn (m : ℕ) := StepPair m × (Fin m × GammaR × HeadMove)

private lemma primrec_stepTriad {m : ℕ} (M : TextbookTM (Fin m) GammaR SigmaR) :
    Primrec (stepTriad M) := by
  have hq : Primrec fun p : StepPair m ↦ p.2.1 := Primrec.fst.comp Primrec.snd
  have hh : Primrec fun p : StepPair m ↦ p.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hl : Primrec fun p : StepPair m ↦ p.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hr : Primrec fun p : StepPair m ↦ p.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hacc : Primrec fun p : StepPair m ↦ decide (p.2.1 ∈ M.accept) :=
    (primrec_of_fin (fun q : Fin m ↦ decide (q ∈ M.accept))).comp hq
  have hdelta : Primrec fun p : StepPair m ↦ M.delta p.2.1 p.2.2.1 := by
    let allPairs : List (Fin m × GammaR) := List.finRange m ×ˢ allGammaR
    exact (primrec_of_mem_list allPairs
      (fun ⟨q, a⟩ ↦ List.mem_product.mpr ⟨List.mem_finRange q, mem_allGammaR a⟩)
      (none : Option (Fin m × GammaR × HeadMove))
      (fun pair : Fin m × GammaR ↦ M.delta pair.1 pair.2)).comp (hq.pair hh)
  have htr : Primrec fun r : StepIn m ↦ r.2 := Primrec.snd
  have hq' : Primrec fun r : StepIn m ↦ r.2.1 := Primrec.fst.comp htr
  have hs' : Primrec fun r : StepIn m ↦ r.2.2.1 := Primrec.fst.comp (Primrec.snd.comp htr)
  have hd' : Primrec fun r : StepIn m ↦ r.2.2.2 := Primrec.snd.comp (Primrec.snd.comp htr)
  have hl' : Primrec fun r : StepIn m ↦ r.1.2.2.2.1 := hl.comp Primrec.fst
  have hr' : Primrec fun r : StepIn m ↦ r.1.2.2.2.2 := hr.comp Primrec.fst
  have hheadL : Primrec fun r : StepIn m ↦ r.1.2.2.2.1.headD M.blank :=
    (Primrec.option_getD.comp (Primrec.list_head?.comp hl') (Primrec.const M.blank)).of_eq
      fun r ↦ by cases r.1.2.2.2.1 <;> rfl
  have hheadR : Primrec fun r : StepIn m ↦ r.1.2.2.2.2.headD M.blank :=
    (Primrec.option_getD.comp (Primrec.list_head?.comp hr') (Primrec.const M.blank)).of_eq
      fun r ↦ by cases r.1.2.2.2.2 <;> rfl
  have hleft : Primrec fun r : StepIn m ↦
      some (r.2.1, r.1.2.2.2.1.headD M.blank, r.1.2.2.2.1.tail, r.2.2.1 :: r.1.2.2.2.2) :=
    Primrec.option_some.comp <| hq'.pair <|
      hheadL.pair <| (Primrec.list_tail.comp hl').pair (Primrec.list_cons.comp hs' hr')
  have hright : Primrec fun r : StepIn m ↦
      some (r.2.1, r.1.2.2.2.2.headD M.blank, r.2.2.1 :: r.1.2.2.2.1, r.1.2.2.2.2.tail) :=
    Primrec.option_some.comp <| hq'.pair <|
      hheadR.pair <| (Primrec.list_cons.comp hs' hl').pair (Primrec.list_tail.comp hr')
  have hbranch : Primrec₂ fun (p : StepPair m) (tr : Fin m × GammaR × HeadMove) ↦
      match tr.2.2 with
      | .left => some (tr.1, p.2.2.2.1.headD M.blank, p.2.2.2.1.tail, tr.2.1 :: p.2.2.2.2)
      | .right => some (tr.1, p.2.2.2.2.headD M.blank, tr.2.1 :: p.2.2.2.1, p.2.2.2.2.tail) :=
    (Primrec.cond (σ := Option (TriadCfg m))
      ((primrec_of_headMove (fun d : HeadMove ↦ d == .left)).comp hd')
      hleft hright).of_eq fun r ↦ by rcases hd_val : r.2.2.2 with _ | _ <;> simp [hd_val]
  have hnone : Primrec fun _ : StepPair m ↦ (none : Option (TriadCfg m)) := Primrec.const none
  have hdeltaCase : Primrec fun p : StepPair m ↦
      match M.delta p.2.1 p.2.2.1 with
      | none => none
      | some (q', s', .left) => some (q', p.2.2.2.1.headD M.blank, p.2.2.2.1.tail, s' :: p.2.2.2.2)
      | some (q', s', .right) =>
        some (q', p.2.2.2.2.headD M.blank, s' :: p.2.2.2.1, p.2.2.2.2.tail) :=
    (Primrec.option_casesOn hdelta hnone hbranch).of_eq fun p ↦ by
      rcases M.delta p.2.1 p.2.2.1 with _ | ⟨q', s', d⟩ <;> [rfl; cases d <;> rfl]
  have hsomePair : Primrec fun p : StepPair m ↦
      if p.2.1 ∈ M.accept then none
      else match M.delta p.2.1 p.2.2.1 with
        | none => none
        | some (q', s', .left) =>
          some (q', p.2.2.2.1.headD M.blank, p.2.2.2.1.tail, s' :: p.2.2.2.2)
        | some (q', s', .right) =>
          some (q', p.2.2.2.2.headD M.blank, s' :: p.2.2.2.1, p.2.2.2.2.tail) :=
    (Primrec.cond hacc hnone hdeltaCase).of_eq fun p ↦ by by_cases h : p.2.1 ∈ M.accept <;> simp [h]
  refine (Primrec.option_casesOn Primrec.id (Primrec.const none) hsomePair.to₂).of_eq fun o ↦ ?_
  cases o with | none => rfl | some c => rcases c with ⟨q, h, l, r⟩; rfl

private lemma stepTriad_eq_tmStep {m : ℕ} (M : TextbookTM (Fin m) GammaR SigmaR) (c : TriadCfg m) :
    (stepTriad M (some c)).map (triadToTotal M.blank) = tmStep M (triadToTotal M.blank c) := by
  rcases c with ⟨q, head, leftHalf, rightHalf⟩
  have h0 : tapeOfTriad M.blank leftHalf head rightHalf 0 = head := rfl
  dsimp only [stepTriad, tmStep, triadToTotal]
  rw [h0]
  split_ifs with hacc
  · rfl
  · rcases M.delta q head with _ | ⟨q', s', d⟩
    · rfl
    · cases d with
      | left =>
        simp only [Option.map_some, Option.some.injEq]
        exact TMTotalState.ext (tapeOfTriad_step_left M.blank leftHalf head rightHalf s').symm rfl
      | right =>
        simp only [Option.map_some, Option.some.injEq]
        exact TMTotalState.ext (tapeOfTriad_step_right M.blank leftHalf head rightHalf s').symm rfl

private lemma iterate_stepTriad_forward {m : ℕ} (M : TextbookTM (Fin m) GammaR SigmaR) :
    ∀ (t : ℕ) (c₀ c : TriadCfg m), (stepTriad M)^[t] (some c₀) = some c →
      TMReaches M (triadToTotal M.blank c₀) (triadToTotal M.blank c)
  | 0, c₀, c, h => by
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    exact h ▸ Relation.ReflTransGen.refl
  | t + 1, c₀, c, h => by
    rw [Function.iterate_succ_apply] at h
    rcases h1 : stepTriad M (some c₀) with _ | c₁
    · rw [h1] at h
      have hnone : ∀ k, (stepTriad M)^[k] none = none := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl
      rw [hnone] at h; cases h
    · rw [h1] at h
      have hstep : tmStep M (triadToTotal M.blank c₀) = some (triadToTotal M.blank c₁) := by
        have hm := stepTriad_eq_tmStep M c₀; rw [h1, Option.map_some] at hm; exact hm.symm
      exact Relation.ReflTransGen.head hstep (iterate_stepTriad_forward M t c₁ c h)

private lemma iterate_stepTriad_backward {m : ℕ} (M : TextbookTM (Fin m) GammaR SigmaR)
    {c₀ : TriadCfg m} {cTotal : TMTotalState (Fin m) GammaR}
    (hr : TMReaches M (triadToTotal M.blank c₀) cTotal) :
    ∃ t : ℕ, ∃ c : TriadCfg m, (stepTriad M)^[t] (some c₀) = some c ∧
      triadToTotal M.blank c = cTotal := by
  induction hr with
  | refl => exact ⟨0, c₀, rfl, rfl⟩
  | @tail b d _ hbd ih =>
    rcases ih with ⟨t, c, ht, rfl⟩
    have hm := stepTriad_eq_tmStep M c; rw [hbd] at hm
    rcases hs : stepTriad M (some c) with _ | c₁
    · rw [hs] at hm; cases hm
    · rw [hs, Option.map_some, Option.some.injEq] at hm
      exact ⟨t + 1, c₁, by rw [Function.iterate_succ_apply', ht, hs], hm⟩

private def testAcceptTriad {m : ℕ} (M : TextbookTM (Fin m) GammaR SigmaR) :
    Option (TriadCfg m) → Bool
  | none => false
  | some (q, _, leftHalf, _) => decide (q ∈ M.accept) && leftHalf.all (· == M.blank)

private lemma primrec_testAcceptTriad {m : ℕ} (M : TextbookTM (Fin m) GammaR SigmaR) :
    Primrec (testAcceptTriad M) := by
  have hallList : Primrec fun l : List GammaR ↦ l.all (· == M.blank) := by
    have hstep : Primrec₂ fun (_ : List GammaR) (q : GammaR × List GammaR × Bool) ↦
        (q.1 == M.blank) && q.2.2 :=
      (Primrec.and.comp (Primrec.beq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const M.blank))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).to₂
    refine (Primrec.list_rec Primrec.id (Primrec.const true) hstep).of_eq fun l ↦ ?_
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [id_eq] at ih ⊢
      rw [List.all_cons, ← ih]
  have hacc : Primrec fun p : Option (TriadCfg m) × TriadCfg m ↦ decide (p.2.1 ∈ M.accept) :=
    (primrec_of_fin (fun q : Fin m ↦ decide (q ∈ M.accept))).comp (Primrec.fst.comp Primrec.snd)
  have hall : Primrec fun p : Option (TriadCfg m) × TriadCfg m ↦
      p.2.2.2.1.all (· == M.blank) :=
    hallList.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  refine (Primrec.option_casesOn Primrec.id (Primrec.const false)
    (Primrec.and.comp hacc hall).to₂).of_eq fun o ↦ ?_
  cases o with | none => rfl | some c => rcases c with ⟨q, h, l, r⟩; rfl

private def extractOutTriad {m : ℕ} (M : TextbookTM (Fin m) GammaR SigmaR) :
    Option (TriadCfg m) → ℕ
  | none => 0
  | some (_, head, _, rightHalf) => tmOutput (stripTrailingBlank M.blank (head :: rightHalf))

private lemma primrec_extractOutTriad {m : ℕ} (M : TextbookTM (Fin m) GammaR SigmaR) :
    Primrec (extractOutTriad M) := by
  have hstrip : Primrec (stripTrailingBlank M.blank) :=
    Primrec.list_reverse.comp ((primrec_dropWhile_eq M.blank).comp Primrec.list_reverse)
  have hword : Primrec fun p : Option (TriadCfg m) × TriadCfg m ↦
      stripTrailingBlank M.blank (p.2.2.1 :: p.2.2.2.2) :=
    hstrip.comp (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  refine (Primrec.option_casesOn Primrec.id (Primrec.const 0)
    (primrec_tmOutput.comp hword).to₂).of_eq fun o ↦ ?_
  cases o with | none => rfl | some c => rcases c with ⟨q, h, l, r⟩; rfl

private def initTriadOfList {m : ℕ} (M : TextbookTM (Fin m) GammaR SigmaR) (v : List ℕ) :
    Option (TriadCfg m) :=
  let w := (tmInput v).map M.embedInput
  some (M.q₀, w.headD M.blank, [], w.tail)

private lemma primrec_initTriadOfList {m : ℕ} (M : TextbookTM (Fin m) GammaR SigmaR) :
    Primrec (initTriadOfList M) := by
  have hemb : Primrec (List.map M.embedInput) :=
    Primrec.list_map Primrec.id
      ((primrec_of_mem_list [SigmaR.zero, SigmaR.one] (fun b ↦ by cases b <;> simp)
        M.blank M.embedInput).comp Primrec.snd).to₂
  have hw : Primrec fun v : List ℕ ↦ (tmInput v).map M.embedInput :=
    hemb.comp primrec_tmInput
  have hhead : Primrec (fun w : List GammaR ↦ w.headD M.blank) :=
    (Primrec.option_getD.comp Primrec.list_head? (Primrec.const M.blank)).of_eq fun w ↦ by
      cases w <;> rfl
  have hmk : Primrec fun w : List GammaR ↦
      (some (M.q₀, w.headD M.blank, [], w.tail) : Option (TriadCfg m)) :=
    Primrec.option_some.comp <| (Primrec.const M.q₀).pair <|
      hhead.pair <| (Primrec.const []).pair Primrec.list_tail
  exact (hmk.comp hw).of_eq fun _ ↦ rfl

private lemma primrec_listOfFn (n : ℕ) : Primrec (fun x : Fin n → ℕ ↦ List.ofFn x) :=
  Primrec.list_ofFn fun i ↦ Primrec.fin_app.comp Primrec.id (Primrec.const i)

private def runTriadSteps {m n : ℕ} (M : TextbookTM (Fin m) GammaR SigmaR)
    (x : Fin n → ℕ) (t : ℕ) : Option (TriadCfg m) :=
  (stepTriad M)^[t] (initTriadOfList M (List.ofFn x))

private lemma computable_runTriadSteps {m n : ℕ} (M : TextbookTM (Fin m) GammaR SigmaR) :
    Computable₂ (runTriadSteps M (n := n)) := by
  have hinit : Computable fun x : Fin n → ℕ ↦ initTriadOfList M (List.ofFn x) :=
    ((primrec_initTriadOfList M).comp (primrec_listOfFn n)).to_comp
  have hiter : Primrec (fun p : Option (TriadCfg m) × ℕ ↦ (stepTriad M)^[p.2] p.1) :=
    Primrec.nat_iterate Primrec.snd Primrec.fst ((primrec_stepTriad M).comp Primrec.snd).to₂
  exact (hiter.to_comp.comp (hinit.comp Computable.fst |>.pair Computable.snd)).to₂

/-- Every general recursive partial function is `Partrec` ($R(\mathbb{N}) \subseteq R_\mu$). -/
theorem partrec_of_isGeneralRecursive {n : ℕ} {f : PartFn n}
    (hf : IsGeneralRecursive f) : Partrec f := by
  rcases hf with ⟨m, hn, M, _, _, _, hM⟩
  have hrun : Computable₂ (runTriadSteps M (n := n)) := computable_runTriadSteps M
  have htest : Partrec₂ fun (x : Fin n → ℕ) (t : ℕ) ↦
      Part.some (testAcceptTriad M (runTriadSteps M x t)) :=
    ((primrec_testAcceptTriad M).to_comp.comp₂ hrun).partrec₂
  have hextract : Computable₂ fun (x : Fin n → ℕ) (t : ℕ) ↦
      extractOutTriad M (runTriadSteps M x t) :=
    (primrec_extractOutTriad M).to_comp.comp₂ hrun
  refine ((Partrec.rfind htest).map hextract).of_eq fun x ↦ Part.ext fun y ↦ ?_
  simp only [Part.mem_map_iff]
  let initWord := (tmInput (List.ofFn x)).map M.embedInput
  let c₀ : TriadCfg m := (M.q₀, initWord.headD M.blank, [], initWord.tail)
  have hc₀ : triadToTotal M.blank c₀ = ⟨tapeOfWord M.blank initWord, M.q₀⟩ :=
    TMTotalState.ext (tapeOfTriad_init M.blank initWord) rfl
  constructor
  · rintro ⟨t, ht, hy_eq⟩
    have hspec := (Nat.mem_rfind.mp ht).1
    simp only [Part.mem_some_iff] at hspec
    rcases hrun_t : runTriadSteps M x t with _ | c
    · rw [hrun_t] at hspec; cases hspec
    · rw [hrun_t] at hspec hy_eq
      rcases c with ⟨qf, head, leftHalf, rightHalf⟩
      dsimp only [testAcceptTriad] at hspec
      have hspec' := Bool.and_eq_true_iff.mp hspec.symm
      have hqf : qf ∈ M.accept := of_decide_eq_true hspec'.1
      have hrun_t' : (stepTriad M)^[t] (some c₀) = some (qf, head, leftHalf, rightHalf) := hrun_t
      have hr : TMReaches M ⟨tapeOfWord M.blank initWord, M.q₀⟩
          ⟨tapeOfWord M.blank (stripTrailingBlank M.blank (head :: rightHalf)), qf⟩ := by
        rw [← hc₀, ← tapeOfTriad_eq_stripTrailingBlank M.blank hspec'.2]
        exact iterate_stepTriad_forward M t c₀ (qf, head, leftHalf, rightHalf) hrun_t'
      have hdom : (f x).Dom := by by_contra hndom; exact (hM x).2 hndom qf hqf _ hr
      obtain ⟨qf', hqf', w', hw'_last, hr', hw'_mem⟩ := (hM x).1 hdom
      have heq_w : stripTrailingBlank M.blank (head :: rightHalf) = w' :=
        (tapeOfWord_eq_iff_of_getLast?_ne
          (stripTrailingBlank_getLast? M.blank (head :: rightHalf)) hw'_last).mp
          (congrArg TMTotalState.tape (tmReaches_unique_accept M hr hr' hqf hqf'))
      have hy_val : y = tmOutput w' := by simpa [extractOutTriad, heq_w] using hy_eq.symm
      rwa [hy_val]
  · intro hy
    obtain ⟨qf, hqf, w, hw_last, hr, hw_mem⟩ := (hM x).1 (Part.dom_iff_mem.mpr ⟨y, hy⟩)
    obtain ⟨t, c, ht, hc_eq⟩ := iterate_stepTriad_backward M (hc₀ ▸ hr)
    rcases c with ⟨q_c, head, leftHalf, rightHalf⟩
    have hq_eq : q_c = qf := congrArg TMTotalState.state hc_eq
    have hq_c_acc : q_c ∈ M.accept := hq_eq ▸ hqf
    have htape_eq : tapeOfTriad M.blank leftHalf head rightHalf = tapeOfWord M.blank w :=
      congrArg TMTotalState.tape hc_eq
    have hall : leftHalf.all (· == M.blank) = true := by
      rcases hall_b : leftHalf.all (· == M.blank) with _ | _
      · exact absurd htape_eq (tapeOfTriad_ne_tapeOfWord_of_all_false M.blank hall_b w)
      · rfl
    have heq_w : stripTrailingBlank M.blank (head :: rightHalf) = w :=
      (tapeOfWord_eq_iff_of_getLast?_ne
        (stripTrailingBlank_getLast? M.blank (head :: rightHalf)) hw_last).mp
        ((tapeOfTriad_eq_stripTrailingBlank M.blank hall).symm.trans htape_eq)
    have htest_t : testAcceptTriad M (runTriadSteps M x t) = true := by
      change testAcceptTriad M ((stepTriad M)^[t] (some c₀)) = true
      rw [ht]; simp [testAcceptTriad, hq_c_acc, hall]
    have hmin_of_lt : ∀ s < t, testAcceptTriad M (runTriadSteps M x s) = false := by
      intro s hs
      rcases htest_s : testAcceptTriad M (runTriadSteps M x s) with _ | _
      · rfl
      · exfalso
        rcases hrun_s : runTriadSteps M x s with _ | c_s
        · rw [hrun_s] at htest_s; cases htest_s
        · rw [hrun_s] at htest_s
          rcases c_s with ⟨q_s, h_s, l_s, r_s⟩
          dsimp only [testAcceptTriad] at htest_s
          have hq_s_acc : q_s ∈ M.accept := of_decide_eq_true (Bool.and_eq_true_iff.mp htest_s).1
          have hrun_s' : (stepTriad M)^[s] (some c₀) = some (q_s, h_s, l_s, r_s) := hrun_s
          have hq_s_eq : q_s = qf := congrArg TMTotalState.state <|
            tmReaches_unique_accept M
              (hc₀ ▸ iterate_stepTriad_forward M s c₀ (q_s, h_s, l_s, r_s) hrun_s')
              hr hq_s_acc hqf
          have hnone : ∀ k, (stepTriad M)^[k] none = none := by
            intro k
            induction k with
            | zero => rfl
            | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl
          have hstep_s : stepTriad M (some (q_s, h_s, l_s, r_s)) = none := by
            simp [stepTriad, hq_s_eq, hqf]
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hs
          have ht_eq : t = (d + 1) + s := by omega
          have ht_none : (stepTriad M)^[t] (some c₀) = none := by
            rw [ht_eq, Function.iterate_add_apply, Function.iterate_succ_apply,
              hrun_s', hstep_s, hnone]
          rw [ht_none] at ht; cases ht
    refine ⟨t, Nat.mem_rfind.mpr ⟨by simp [htest_t], fun {s} hs ↦ by simp [hmin_of_lt s hs]⟩, ?_⟩
    have hout : extractOutTriad M (runTriadSteps M x t) = tmOutput w := by
      change extractOutTriad M ((stepTriad M)^[t] (some c₀)) = tmOutput w
      rw [ht]; simp [extractOutTriad, heq_w]
    rw [hout]; exact Part.mem_unique hw_mem hy

end EquivalenceProof

end Papers.arxiv_2511_01414
