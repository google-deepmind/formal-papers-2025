module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iosif Petrakis, "Coinductive
   well-foundedness", arXiv:2506.16433 (v2), https://arxiv.org/abs/2506.16433v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.SetLike.Basic
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.Order.Setoid.Basic

import Mathlib.Data.Fin.Basic

/-!
# Natural Numbers and Categories of Sets with Inequality in Bishop Set Theory

This module formalizes Section 2 (`\label{sec: nat}`, `Constructive_LNP2.tex:1196-1286`) of
Iosif Petrakis, *Coinductive well-foundedness* (`arXiv:2506.16433v2`), under standard Lean
axioms: minimal-logic constants `\top_{\mathbb{N}}`, `\bot_{\mathbb{N}}`, and `\neg_{\mathbb{N}}`,
`\mathrm{LNP} \Rightarrow \mathrm{PEM}_{\mathbb{N}}`, minimal-logic arithmetic consequences of
`0 = 1`, and the categories `(\mathbf{Set}, \mathbf{Fun})`,
`(\mathbf{SetIneq}, \mathbf{StrExtFun})`, and `(\mathbf{SetExtIneq}, \mathbf{StrExtFun})` with
their forgetful functors.

## Main declarations

- `topNat`, `botNat`, `negNat`, `LeastNumberPrinciple`, `ExcludedMiddleNat`,
  `leastNumberPrinciple_imp_excludedMiddleNat`.
- `botNat_imp_ne_self`, `botNat_imp_zero_eq`, `botNat_imp_eq`, `botNat_imp_ne`,
  `negNat_eq_imp_ne`, `negNat_ne_imp_eq`, `botNat_imp_zero_eq_via_mul`.
- `BishopSet`, `ExtSet`, `BishopFun`, `BishopHom`, `SetIneq`, `StrExtFun`, `StrExtHom`,
  `SetExtIneq`, `forgetSetExtIneqToSetIneq`, `forgetSetIneqToBishopSet`.

## Source correspondence

- `Constructive_LNP2.tex:1200-1216`: `topNat`, `botNat`, `negNat`, `peano₁`, `peano₂`, `indNat`,
  `nat_ineq₁`, `nat_ineq₂`, `nat_ineq₃`, `nat_ineq₄`, `nat_ineq₅`, `ne_imp_negNat_eq`.
- `\label{prp: LNPtoPEM}` (`Constructive_LNP2.tex:1224-1230`):
  `leastNumberPrinciple_imp_excludedMiddleNat`, `leastNumberPrinciple_imp_excludedMiddleNatPred`.
- `\label{prp: botnat}` (`Constructive_LNP2.tex:1235-1262`): `botNat_imp_ne_self`,
  `botNat_imp_zero_eq`, `botNat_imp_eq`, `botNat_imp_ne`, `negNat_eq_imp_ne`, `negNat_ne_imp_eq`.
- `\label{rem: ontheproof}` (`Constructive_LNP2.tex:1266-1269`): `botNat_imp_zero_eq_via_mul`,
  `botNat_imp_ne_self_via_mul`.
- `Constructive_LNP2.tex:1272-1278`: `nat_lt_or_ge`, `nat_ge_iff_eq_or_gt`, `nat_ne_of_lt`,
  `nat_lt_or_gt_of_ne`, `nat_ge_of_negNat_lt`.
- `\label{def: sets}` (`Constructive_LNP2.tex:1280-1286`): `BishopSet`, `BishopFun`, `BishopHom`,
  `SetIneq`, `StrExtFun`, `StrExtHom`, `SetExtIneq`, `forgetSetExtIneqToSetIneq`,
  `forgetSetIneqToBishopSet`, `SetExtIneq.nat`, `SetExtIneq.bool2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_16433

open CategoryTheory

universe u v w

/-! ### 1. Minimal-logic constants, axioms, and `LNP` implies `PEM` on `ℕ` -/

/-- The top formula `\top_{\mathbb{N}} := (0 \neq 1)` on `ℕ`. -/
def topNat : Prop := (0 : ℕ) ≠ 1

lemma topNat_def : topNat = ((0 : ℕ) ≠ 1) := by rfl

@[simp]
lemma topNat_iff : topNat ↔ (0 : ℕ) ≠ 1 := by rfl

/-- The bottom formula `\bot_{\mathbb{N}} := (0 = 1)` on `ℕ`. -/
def botNat : Prop := (0 : ℕ) = 1

lemma botNat_def : botNat = ((0 : ℕ) = 1) := by rfl

lemma botNat_iff : botNat ↔ (0 : ℕ) = 1 := by rfl

/-- Weak negation `\neg_{\mathbb{N}} P := (P \to \bot_{\mathbb{N}})` with target `0 = 1`. -/
def negNat (P : Prop) : Prop := P → botNat

lemma negNat_def (P : Prop) : negNat P = (P → botNat) := by rfl

@[simp]
lemma negNat_iff (P : Prop) : negNat P ↔ (P → (0 : ℕ) = 1) := by rfl

lemma not_iff_negNat (P : Prop) : ¬ P ↔ negNat P :=
  ⟨fun h hp ↦ False.elim (h hp), fun h hp ↦ Nat.zero_ne_one (h hp)⟩

/-- Peano axiom `(\mathrm{Peano}_1)`: `\top_{\mathbb{N}}` (`0 ≠ 1`). -/
theorem peano₁ : topNat := Nat.zero_ne_one

/-- Peano axiom `(\mathrm{Peano}_2)`: the successor map `Nat.succ` is injective. -/
theorem peano₂ {x y : ℕ} (h : x + 1 = y + 1) : x = y := Nat.succ.inj h

/-- Peano axiom `(\mathrm{Peano}_3)` (`\mathrm{IND}_{\mathbb{N}}`): induction on `ℕ`. -/
theorem indNat {P : ℕ → Prop} (h0 : P 0) (hs : ∀ x : ℕ, P x → P (x + 1)) (x : ℕ) : P x :=
  Nat.rec h0 hs x

/-- Apartness axiom `(\mathrm{Ineq}_1)` on `ℕ`: `x = y` and `x ≠ y` imply `\bot_{\mathbb{N}}`. -/
theorem nat_ineq₁ {x y : ℕ} (heq : x = y) (hne : x ≠ y) : botNat :=
  False.elim (hne heq)

/-- Apartness axiom `(\mathrm{Ineq}_2)` on `ℕ`: symmetry of `≠`. -/
theorem nat_ineq₂ {x y : ℕ} (hne : x ≠ y) : y ≠ x := hne.symm

/-- Apartness axiom `(\mathrm{Ineq}_3)` on `ℕ`: cotransitivity of `≠`. -/
theorem nat_ineq₃ {x y : ℕ} (hne : x ≠ y) (z : ℕ) : z ≠ x ∨ z ≠ y := by
  rcases Decidable.eq_or_ne z x with rfl | hzx
  · exact Or.inr hne
  · exact Or.inl hzx

/-- Decidability axiom `(\mathrm{Ineq}_4)` on `ℕ`: `x = y ∨ x ≠ y`. -/
theorem nat_ineq₄ (x y : ℕ) : x = y ∨ x ≠ y := Decidable.eq_or_ne x y

/-- Extensionality `(\mathrm{Ineq}_5)` of `≠` on `ℕ`. -/
theorem nat_ineq₅ {x x' y y' : ℕ} (hx : x = x') (hy : y = y') (hne : x ≠ y) : x' ≠ y' :=
  hx ▸ hy ▸ hne

/-- Strong inequality `x ≠ y` implies weak inequality `\neg_{\mathbb{N}} (x = y)`. -/
theorem ne_imp_negNat_eq {x y : ℕ} (hne : x ≠ y) : negNat (x = y) :=
  fun heq ↦ nat_ineq₁ heq hne

/-- The classical least number principle `\mathrm{LNP}`: every nonempty subset of `ℕ` has a
least element. -/
def LeastNumberPrinciple : Prop :=
  ∀ A : Set ℕ, A.Nonempty → ∃ m ∈ A, ∀ x ∈ A, m ≤ x

lemma leastNumberPrinciple_def :
    LeastNumberPrinciple = ∀ A : Set ℕ, A.Nonempty → ∃ m ∈ A, ∀ x ∈ A, m ≤ x := by rfl

/-- The principle of excluded middle `\mathrm{PEM}_{\mathbb{N}}` with weak negation
`\neg_{\mathbb{N}}`. -/
def ExcludedMiddleNat : Prop :=
  ∀ P : Prop, P ∨ negNat P

lemma excludedMiddleNat_def : ExcludedMiddleNat = ∀ P : Prop, P ∨ negNat P := by rfl

/-- The classical least number principle `\mathrm{LNP}` constructively implies
`\mathrm{PEM}_{\mathbb{N}}` via the subset `A_P = {1} ∪ {x | x = 0 ∧ P}`. -/
theorem leastNumberPrinciple_imp_excludedMiddleNat (hLNP : LeastNumberPrinciple) :
    ExcludedMiddleNat := by
  intro P
  let A : Set ℕ := {x : ℕ | x = 1} ∪ {x : ℕ | x = 0 ∧ P}
  have h1 : (1 : ℕ) ∈ A := Or.inl rfl
  rcases hLNP A ⟨1, h1⟩ with ⟨m, hmA, hmin⟩
  have hm_le : m ≤ 1 := hmin 1 h1
  rcases m with _ | m
  · rcases hmA with hm1 | ⟨_, hP⟩
    · exact Or.inr fun _ ↦ hm1
    · exact Or.inl hP
  · rcases m with _ | m
    · exact Or.inr fun hP ↦ (Nat.le_zero.mp (hmin 0 (Or.inr ⟨rfl, hP⟩))).symm
    · exact False.elim (Nat.not_succ_le_zero m (Nat.le_of_succ_le_succ hm_le))

/-- Predicate form of `\mathrm{LNP} \Rightarrow \mathrm{PEM}_{\mathbb{N}}` for unary predicates
on `ℕ`. -/
theorem leastNumberPrinciple_imp_excludedMiddleNatPred (hLNP : LeastNumberPrinciple)
    (P : ℕ → Prop) (x : ℕ) : P x ∨ negNat (P x) :=
  leastNumberPrinciple_imp_excludedMiddleNat hLNP (P x)

/-! ### 2. Minimal-logic consequences of `\bot_{\mathbb{N}}` on `ℕ` -/

/-- Inductive derivation of `\bot_{\mathbb{N}} \Rightarrow \forall x \in \mathbb{N},\; 0 = x`
without *ex falso quodlibet*. -/
theorem botNat_imp_zero_eq (h : botNat) (x : ℕ) : 0 = x := by
  induction x with
  | zero => rfl
  | succ n ih => exact h.trans (congrArg Nat.succ ih)

/-- From `\bot_{\mathbb{N}}`, any two natural numbers are equal (`\forall x, y,\; x = y`). -/
theorem botNat_imp_eq (h : botNat) (x y : ℕ) : x = y :=
  (botNat_imp_zero_eq h x).symm.trans (botNat_imp_zero_eq h y)

/-- From `\bot_{\mathbb{N}}`, any two natural numbers are unequal (`\forall x, y,\; x \neq y`),
derived from `0 ≠ 1` and extensionality of `≠`. -/
theorem botNat_imp_ne (h : botNat) (x y : ℕ) : x ≠ y :=
  nat_ineq₅ (botNat_imp_zero_eq h x) (botNat_imp_eq h 1 y) peano₁

/-- Strong extensionality of `Nat.succ`: `x ≠ y → x + 1 ≠ y + 1`. -/
theorem succ_ne_succ_of_ne {x y : ℕ} (h : x ≠ y) : x + 1 ≠ y + 1 := by
  rcases nat_ineq₄ (x + 1) (y + 1) with heq | hne
  · exact botNat_imp_ne (nat_ineq₁ (peano₂ heq) h) (x + 1) (y + 1)
  · exact hne

/-- Inductive derivation of `\bot_{\mathbb{N}} \Rightarrow \forall x,\; x \neq x` using
`succ_ne_succ_of_ne` without *ex falso quodlibet*. -/
theorem botNat_imp_ne_self (h : botNat) (x : ℕ) : x ≠ x := by
  induction x with
  | zero => exact nat_ineq₅ rfl h.symm peano₁
  | succ n ih => exact succ_ne_succ_of_ne ih

/-- Weak inequality `\neg_{\mathbb{N}} (x = y)` implies strong inequality `x ≠ y` on `ℕ`. -/
theorem negNat_eq_imp_ne {x y : ℕ} (h : negNat (x = y)) : x ≠ y := by
  rcases nat_ineq₄ x y with heq | hne
  · exact botNat_imp_ne (h heq) x y
  · exact hne

/-- Weak negated inequality `\neg_{\mathbb{N}} (x ≠ y)` implies equality `x = y` on `ℕ`. -/
theorem negNat_ne_imp_eq {x y : ℕ} (h : negNat (x ≠ y)) : x = y := by
  rcases nat_ineq₄ x y with heq | hne
  · exact heq
  · exact botNat_imp_eq (h hne) x y

/-- Induction-free derivation of `\bot_{\mathbb{N}} \Rightarrow 0 = x` using multiplication
(`0 = 0 * x = 1 * x = x`). -/
theorem botNat_imp_zero_eq_via_mul (h : botNat) (x : ℕ) : 0 = x :=
  (Nat.zero_mul x).symm.trans ((congrArg (· * x) h).trans (Nat.one_mul x))

/-- Induction-free derivation of `\bot_{\mathbb{N}} \Rightarrow x \neq x` using multiplication
and extensionality of `≠`. -/
theorem botNat_imp_ne_self_via_mul (h : botNat) (x : ℕ) : x ≠ x := by
  have hx0 : 0 = x := botNat_imp_zero_eq_via_mul h x
  exact nat_ineq₅ hx0 (h.symm.trans hx0) peano₁

/-! ### 3. Canonical order properties `(I1)`–`(I5)` on `ℕ` -/

/-- Order dichotomy `(I1)` on `ℕ`: `x < y ∨ y ≤ x`. -/
theorem nat_lt_or_ge (x y : ℕ) : x < y ∨ y ≤ x := lt_or_ge x y

/-- Order splitting `(I2)` on `ℕ`: `y ≤ x ↔ x = y ∨ y < x`. -/
theorem nat_ge_iff_eq_or_gt (x y : ℕ) : y ≤ x ↔ x = y ∨ y < x := by
  rw [le_iff_eq_or_lt, eq_comm]

/-- Order strongness `(I3)` on `ℕ`: `x < y → x ≠ y`. -/
theorem nat_ne_of_lt {x y : ℕ} (h : x < y) : x ≠ y := Nat.ne_of_lt h

/-- Order cotrichotomy `(I4)` on `ℕ`: `x ≠ y → x < y ∨ y < x`. -/
theorem nat_lt_or_gt_of_ne {x y : ℕ} (h : x ≠ y) : x < y ∨ y < x := Nat.lt_or_gt_of_ne h

/-- Negated strict order `(I5)` on `ℕ`: `\neg_{\mathbb{N}} (x < y) → y ≤ x`. -/
theorem nat_ge_of_negNat_lt {x y : ℕ} (h : negNat (x < y)) : y ≤ x := by
  rcases nat_lt_or_ge x y with hlt | hge
  · exact le_of_eq (botNat_imp_eq (h hlt) y x)
  · exact hge

/-! ### 4. Categories of Bishop sets and sets with an (extensional) inequality -/

/-- A Bishop set `(X, =_X)`: a carrier type equipped with an equivalence relation `Setoid`. -/
@[ext]
structure BishopSet : Type (u + 1) where
  /-- Construct a `BishopSet` from a type and a `Setoid`. -/
  of ::
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The equivalence relation `=_X` on `carrier`. -/
  [setoid : Setoid carrier]

attribute [coe] BishopSet.carrier

/-- Coercion of a `BishopSet` to its underlying carrier type. -/
instance instCoeSortBishopSet : CoeSort BishopSet.{u} (Type u) := ⟨BishopSet.carrier⟩

/-- Canonical `Setoid` instance on a `BishopSet`. -/
instance instSetoidBishopSet (X : BishopSet.{u}) : Setoid X := X.setoid

namespace BishopSet

/-- Construct a `BishopSet` equipped with propositional equality `=`. -/
@[expose]
def ofEq (α : Type u) : BishopSet.{u} := @BishopSet.of α ⊥

@[simp]
lemma ofEq_rel {α : Type u} (x y : α) : @HasEquiv.Equiv (ofEq α) _ x y ↔ x = y := Iff.rfl

/-- The Bishop set of natural numbers `(ℕ, =)`. -/
@[expose]
def nat : BishopSet.{0} := ofEq ℕ

/-- The two-element Boolean Bishop set `(\mathbb{2}, =)` on `Fin 2`. -/
@[expose]
def bool2 : BishopSet.{0} := ofEq (Fin 2)

end BishopSet

/-- An extensional unary predicate on a Bishop set `X`: `x ≈ y → P x → P y`. -/
def IsExtPred {X : BishopSet.{u}} (P : X → Prop) : Prop :=
  ∀ ⦃x y : X⦄, x ≈ y → P x → P y

@[simp]
lemma isExtPred_iff {X : BishopSet.{u}} (P : X → Prop) :
    IsExtPred P ↔ ∀ ⦃x y : X⦄, x ≈ y → P x → P y := by rfl

lemma IsExtPred.iff_of_rel {X : BishopSet.{u}} {P : X → Prop} (hP : IsExtPred P)
    {x y : X} (hxy : x ≈ y) : P x ↔ P y :=
  ⟨fun hx ↦ hP hxy hx, fun hy ↦ hP (Setoid.symm hxy) hy⟩

/-- An extensional subset `A ∈ \mathcal{E}(X)` of a Bishop set `X`. -/
@[ext]
structure ExtSet (X : BishopSet.{u}) : Type u where
  /-- The underlying carrier set. -/
  carrier : Set X
  /-- Extensionality with respect to `=_X`. -/
  mem_congr' : ∀ ⦃x y : X⦄, x ≈ y → x ∈ carrier → y ∈ carrier

/-- Membership in an extensional subset `ExtSet X`. -/
instance instSetLikeExtSet (X : BishopSet.{u}) : SetLike (ExtSet X) X where
  coe := ExtSet.carrier
  coe_injective A B h := by cases A; cases B; congr

/-- Inclusion partial order on `ExtSet X`. -/
instance instPartialOrderExtSet (X : BishopSet.{u}) : PartialOrder (ExtSet X) :=
  .ofSetLike (ExtSet X)

namespace ExtSet

variable {X : BishopSet.{u}}

@[simp]
lemma mem_mk (s : Set X) (hs) (x : X) : x ∈ ExtSet.mk s hs ↔ x ∈ s := Iff.rfl

lemma mem_congr (A : ExtSet X) {x y : X} (hxy : x ≈ y) (hx : x ∈ A) : y ∈ A :=
  A.mem_congr' hxy hx

lemma isExtPred (A : ExtSet X) : IsExtPred (fun x : X ↦ x ∈ A) :=
  fun _ _ hxy hx ↦ A.mem_congr hxy hx

/-- Order isomorphism between `ExtSet (BishopSet.ofEq α)` and `Set α`. -/
def ofEqOrderIso (α : Type u) : ExtSet (BishopSet.ofEq α) ≃o Set α where
  toFun A := A.carrier
  invFun s := ⟨s, fun _ _ hxy hx ↦ hxy ▸ hx⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp]
lemma ofEqOrderIso_apply (α : Type u) (A : ExtSet (BishopSet.ofEq α)) :
    ofEqOrderIso α A = A.carrier := by rfl

end ExtSet

/-- An equality-preserving function `f : X → Y` between Bishop sets. -/
@[ext]
structure BishopFun (X : BishopSet.{u}) (Y : BishopSet.{v}) : Type (max u v) where
  /-- Underlying function on carriers. -/
  toFun : X → Y
  /-- Compatibility with `=_X` and `=_Y`. -/
  map_rel' : ∀ ⦃x x' : X⦄, x ≈ x' → toFun x ≈ toFun x'

/-- `FunLike` coercion for `BishopFun`. -/
instance instFunLikeBishopFun {X : BishopSet.{u}} {Y : BishopSet.{v}} :
    FunLike (BishopFun X Y) X.carrier Y.carrier where
  coe := BishopFun.toFun
  coe_injective f g h := by cases f; cases g; congr

namespace BishopFun

variable {X : BishopSet.{u}} {Y : BishopSet.{v}} {Z : BishopSet.{w}}

lemma map_rel (f : BishopFun X Y) {x x' : X} (h : x ≈ x') : f x ≈ f x' := f.map_rel' h

/-- Pointwise equivalence on `BishopFun X Y`. -/
instance instSetoid : Setoid (BishopFun X Y) where
  r f g := ∀ x : X, f x ≈ g x
  iseqv := ⟨fun f x ↦ Setoid.refl (f x), fun h x ↦ Setoid.symm (h x),
    fun h₁ h₂ x ↦ Setoid.trans (h₁ x) (h₂ x)⟩

@[simp]
lemma rel_iff (f g : BishopFun X Y) : f ≈ g ↔ ∀ x : X, f x ≈ g x := Iff.rfl

/-- Identity `BishopFun` on `X`. -/
def id (X : BishopSet.{u}) : BishopFun X X := ⟨fun x ↦ x, fun _ _ h ↦ h⟩

@[simp]
lemma id_apply (X : BishopSet.{u}) (x : X) : id X x = x := by rfl

/-- Composition of `BishopFun` maps. -/
def comp (g : BishopFun Y Z) (f : BishopFun X Y) : BishopFun X Z :=
  ⟨fun x ↦ g (f x), fun _ _ h ↦ g.map_rel (f.map_rel h)⟩

@[simp]
lemma comp_apply (g : BishopFun Y Z) (f : BishopFun X Y) (x : X) :
    g.comp f x = g (f x) := by rfl

/-- Embedding property for a `BishopFun`: `f x ≈ f x' → x ≈ x'`. -/
def IsEmbedding (f : BishopFun X Y) : Prop := ∀ ⦃x x' : X⦄, f x ≈ f x' → x ≈ x'

@[simp]
lemma isEmbedding_iff (f : BishopFun X Y) :
    f.IsEmbedding ↔ ∀ ⦃x x' : X⦄, f x ≈ f x' → x ≈ x' := by rfl

end BishopFun

/-- Morphisms in `(\mathbf{Set}, \mathbf{Fun})`: equality-preserving functions modulo pointwise
equivalence, wrapped as a 1-field structure for `CategoryTheory.Category`. -/
@[ext]
structure BishopHom (X Y : BishopSet.{u}) : Type u where
  /-- Construct a `BishopHom` from a quotient class. -/
  ofQuot ::
  /-- Underlying quotient class of a `BishopFun`. -/
  val : Quotient (BishopFun.instSetoid (X := X) (Y := Y))

namespace BishopHom

/-- Quotient morphism associated to a `BishopFun`. -/
def ofFun {X Y : BishopSet.{u}} (f : BishopFun X Y) : BishopHom X Y :=
  ⟨Quotient.mk BishopFun.instSetoid f⟩

@[simp]
lemma ofFun_eq_iff {X Y : BishopSet.{u}} (f g : BishopFun X Y) :
    ofFun f = ofFun g ↔ ∀ x : X, f x ≈ g x := by
  rw [BishopHom.ext_iff]
  exact Quotient.eq (r := BishopFun.instSetoid)

/-- Composition of `BishopHom` morphisms. -/
def comp {X Y Z : BishopSet.{u}} (f : BishopHom X Y) (g : BishopHom Y Z) : BishopHom X Z :=
  ⟨Quotient.liftOn₂ f.val g.val (fun f' g' ↦ Quotient.mk BishopFun.instSetoid (g'.comp f'))
    fun f₁ _ _ g₂ hf hg ↦ Quotient.sound fun x ↦ Setoid.trans (hg (f₁ x)) (g₂.map_rel (hf x))⟩

@[simp]
lemma comp_ofFun {X Y Z : BishopSet.{u}} (f : BishopFun X Y) (g : BishopFun Y Z) :
    comp (ofFun f) (ofFun g) = ofFun (g.comp f) := by rfl

end BishopHom

/-- Category instance for `(\mathbf{Set}, \mathbf{Fun})` on `BishopSet`. -/
instance instCategoryBishopSet : Category.{u, u + 1} BishopSet.{u} where
  Hom := BishopHom
  id X := BishopHom.ofFun (BishopFun.id X)
  comp := BishopHom.comp
  id_comp f := by
    rcases f with ⟨q⟩
    induction q using Quotient.inductionOn with | h f' =>
    exact (BishopHom.ofFun_eq_iff _ _).mpr fun x ↦ Setoid.refl (f' x)
  comp_id f := by
    rcases f with ⟨q⟩
    induction q using Quotient.inductionOn with | h f' =>
    exact (BishopHom.ofFun_eq_iff _ _).mpr fun x ↦ Setoid.refl (f' x)
  assoc f g h := by
    rcases f with ⟨qf⟩; rcases g with ⟨qg⟩; rcases h with ⟨qh⟩
    induction qf using Quotient.inductionOn with | h f' =>
    induction qg using Quotient.inductionOn with | h g' =>
    induction qh using Quotient.inductionOn with | h h' =>
    exact (BishopHom.ofFun_eq_iff _ _).mpr fun x ↦ Setoid.refl (h' (g' (f' x)))

/-- An object of `\mathbf{SetIneq}`: a Bishop set `(X, =_X)` equipped with a binary inequality
relation `\neq_X` satisfying `(\mathrm{Ineq}_1)` (incompatibility with `=_X`) and
`(\mathrm{Ineq}_2)` (symmetry). -/
@[ext]
structure SetIneq : Type (u + 1) where
  /-- Underlying Bishop set `(X, =_X)`. -/
  toBishopSet : BishopSet.{u}
  /-- Primitive inequality relation `\neq_X`. -/
  ne : toBishopSet → toBishopSet → Prop
  /-- `(\mathrm{Ineq}_1)`: `x =_X y` and `x \neq_X y` are incompatible. -/
  irrefl' : ∀ ⦃x y : toBishopSet⦄, x ≈ y → ne x y → False
  /-- `(\mathrm{Ineq}_2)`: symmetry of `\neq_X`. -/
  symm' : ∀ ⦃x y : toBishopSet⦄, ne x y → ne y x

/-- Coercion of `SetIneq` to its underlying carrier type. -/
instance instCoeSortSetIneq : CoeSort SetIneq.{u} (Type u) := ⟨fun X ↦ X.toBishopSet.carrier⟩

/-- Canonical `Setoid` instance on `SetIneq`. -/
instance instSetoidSetIneq (X : SetIneq.{u}) : Setoid X := X.toBishopSet.setoid

namespace SetIneq

variable (X : SetIneq.{u})

lemma irrefl {x y : X} (heq : x ≈ y) (hne : X.ne x y) : False := X.irrefl' heq hne

lemma ne_self_false (x : X) : ¬ X.ne x x := fun h ↦ X.irrefl (Setoid.refl x) h

lemma ne_symm {x y : X} (h : X.ne x y) : X.ne y x := X.symm' h

/-- Cotransitivity `(\mathrm{Ineq}_3)` of `\neq_X`. -/
def IsCotransitive : Prop := ∀ ⦃x y : X⦄, X.ne x y → ∀ z : X, X.ne z x ∨ X.ne z y

@[simp]
lemma isCotransitive_iff :
    X.IsCotransitive ↔ ∀ ⦃x y : X⦄, X.ne x y → ∀ z : X, X.ne z x ∨ X.ne z y := by rfl

/-- Decidability / discreteness `(\mathrm{Ineq}_4)` of `\neq_X`: `∀ x y, x ≈ y ∨ X.ne x y`. -/
def IsDiscrete : Prop := ∀ x y : X, x ≈ y ∨ X.ne x y

@[simp]
lemma isDiscrete_iff : X.IsDiscrete ↔ ∀ x y : X, x ≈ y ∨ X.ne x y := by rfl

/-- Extensionality `(\mathrm{Ineq}_5)` of `\neq_X` with respect to `=_X`. -/
def IsExtensional : Prop := ∀ ⦃x x' y y' : X⦄, x ≈ x' → y ≈ y' → X.ne x y → X.ne x' y'

@[simp]
lemma isExtensional_iff :
    X.IsExtensional ↔ ∀ ⦃x x' y y' : X⦄, x ≈ x' → y ≈ y' → X.ne x y → X.ne x' y' := by rfl

/-- Apartness property: an inequality in `SetIneq` satisfying cotransitivity `(\mathrm{Ineq}_3)`. -/
def IsApartness : Prop := X.IsCotransitive

@[simp]
lemma isApartness_iff : X.IsApartness ↔ X.IsCotransitive := by rfl

/-- Every apartness relation (`\mathrm{Ineq}_1`–`\mathrm{Ineq}_3`) satisfies extensionality
`(\mathrm{Ineq}_5)`. -/
theorem IsApartness.isExtensional {X : SetIneq.{u}} (h : X.IsApartness) :
    X.IsExtensional := by
  rw [isApartness_iff, isCotransitive_iff] at h
  rw [isExtensional_iff]
  intro x x' y y' hx hy hxy
  have hx'y : X.ne x' y :=
    (h hxy x').elim (fun hxx' ↦ False.elim (X.irrefl (Setoid.symm hx) hxx')) id
  have hy'x' : X.ne y' x' :=
    (h hx'y y').elim id (fun hyy' ↦ False.elim (X.irrefl (Setoid.symm hy) hyy'))
  exact X.ne_symm hy'x'

/-- Every discrete inequality is an apartness relation. -/
theorem IsDiscrete.isApartness {X : SetIneq.{u}} (h : X.IsDiscrete) : X.IsApartness := by
  rw [isDiscrete_iff] at h
  rw [isApartness_iff, isCotransitive_iff]
  intro x y hxy z
  rcases h z x with hzx | hzx
  · rcases h z y with hzy | hzy
    · exact False.elim (X.irrefl (Setoid.trans (Setoid.symm hzx) hzy) hxy)
    · exact Or.inr hzy
  · exact Or.inl hzx

end SetIneq

/-- A strongly extensional function `f ∈ \mathbf{StrExtFun}(X, Y)` between sets with inequality:
an equality-preserving function satisfying `Y.ne (f x) (f x') → X.ne x x'`. -/
@[ext]
structure StrExtFun (X : SetIneq.{u}) (Y : SetIneq.{v}) : Type (max u v) where
  /-- Underlying equality-preserving function. -/
  toBishopFun : BishopFun X.toBishopSet Y.toBishopSet
  /-- Strong extensionality: `Y.ne (f x) (f x') → X.ne x x'`. -/
  strongExt' : ∀ ⦃x x' : X⦄, Y.ne (toBishopFun x) (toBishopFun x') → X.ne x x'

/-- `FunLike` coercion for `StrExtFun`. -/
instance instFunLikeStrExtFun {X : SetIneq.{u}} {Y : SetIneq.{v}} :
    FunLike (StrExtFun X Y) X.toBishopSet.carrier Y.toBishopSet.carrier where
  coe f := f.toBishopFun
  coe_injective f g h := by cases f; cases g; congr 1; exact DFunLike.ext _ _ (congrFun h)

namespace StrExtFun

variable {X : SetIneq.{u}} {Y : SetIneq.{v}} {Z : SetIneq.{w}}

@[simp]
lemma coe_toBishopFun (f : StrExtFun X Y) (x : X) : f.toBishopFun x = f x := rfl

lemma map_rel (f : StrExtFun X Y) {x x' : X} (h : x ≈ x') : f x ≈ f x' := f.toBishopFun.map_rel h

lemma strongExt (f : StrExtFun X Y) {x x' : X} (h : Y.ne (f x) (f x')) : X.ne x x' :=
  f.strongExt' h

/-- Pointwise equivalence on `StrExtFun X Y`. -/
instance instSetoid : Setoid (StrExtFun X Y) :=
  Setoid.comap StrExtFun.toBishopFun BishopFun.instSetoid

@[simp]
lemma rel_iff (f g : StrExtFun X Y) : f ≈ g ↔ ∀ x : X, f x ≈ g x := Iff.rfl

/-- Identity strongly extensional function on `X`. -/
def id (X : SetIneq.{u}) : StrExtFun X X := ⟨BishopFun.id X.toBishopSet, fun _ _ h ↦ h⟩

@[simp]
lemma id_apply (X : SetIneq.{u}) (x : X) : id X x = x := by rfl

/-- Composition of strongly extensional functions. -/
def comp (g : StrExtFun Y Z) (f : StrExtFun X Y) : StrExtFun X Z :=
  ⟨g.toBishopFun.comp f.toBishopFun, fun _ _ h ↦ f.strongExt (g.strongExt h)⟩

@[simp]
lemma comp_apply (g : StrExtFun Y Z) (f : StrExtFun X Y) (x : X) :
    g.comp f x = g (f x) := by rfl

end StrExtFun

/-- Morphisms in `(\mathbf{SetIneq}, \mathbf{StrExtFun})`: strongly extensional functions
modulo pointwise equivalence, wrapped as a 1-field structure for `CategoryTheory.Category`. -/
@[ext]
structure StrExtHom (X Y : SetIneq.{u}) : Type u where
  /-- Construct a `StrExtHom` from a quotient class. -/
  ofQuot ::
  /-- Underlying quotient class of a `StrExtFun`. -/
  val : Quotient (StrExtFun.instSetoid (X := X) (Y := Y))

namespace StrExtHom

/-- Quotient morphism associated to a `StrExtFun`. -/
def ofFun {X Y : SetIneq.{u}} (f : StrExtFun X Y) : StrExtHom X Y :=
  ⟨Quotient.mk StrExtFun.instSetoid f⟩

@[simp]
lemma ofFun_eq_iff {X Y : SetIneq.{u}} (f g : StrExtFun X Y) :
    ofFun f = ofFun g ↔ ∀ x : X, f x ≈ g x := by
  rw [StrExtHom.ext_iff]
  exact Quotient.eq (r := StrExtFun.instSetoid)

/-- Composition of `StrExtHom` morphisms. -/
def comp {X Y Z : SetIneq.{u}} (f : StrExtHom X Y) (g : StrExtHom Y Z) : StrExtHom X Z :=
  ⟨Quotient.liftOn₂ f.val g.val (fun f' g' ↦ Quotient.mk StrExtFun.instSetoid (g'.comp f'))
    fun f₁ _ _ g₂ hf hg ↦ Quotient.sound fun x ↦ Setoid.trans (hg (f₁ x)) (g₂.map_rel (hf x))⟩

@[simp]
lemma comp_ofFun {X Y Z : SetIneq.{u}} (f : StrExtFun X Y) (g : StrExtFun Y Z) :
    comp (ofFun f) (ofFun g) = ofFun (g.comp f) := by rfl

/-- Forgetful map sending a `StrExtHom` to its underlying `BishopHom`. -/
def toBishopHom {X Y : SetIneq.{u}} (f : StrExtHom X Y) : BishopHom X.toBishopSet Y.toBishopSet :=
  ⟨Quotient.liftOn f.val (fun f' ↦ Quotient.mk BishopFun.instSetoid f'.toBishopFun)
    fun _ _ h ↦ Quotient.sound h⟩

@[simp]
lemma toBishopHom_ofFun {X Y : SetIneq.{u}} (f : StrExtFun X Y) :
    toBishopHom (ofFun f) = BishopHom.ofFun f.toBishopFun := by rfl

end StrExtHom

/-- Category instance for `(\mathbf{SetIneq}, \mathbf{StrExtFun})`. -/
instance instCategorySetIneq : Category.{u, u + 1} SetIneq.{u} where
  Hom := StrExtHom
  id X := StrExtHom.ofFun (StrExtFun.id X)
  comp := StrExtHom.comp
  id_comp f := by
    rcases f with ⟨q⟩
    induction q using Quotient.inductionOn with | h f' =>
    exact (StrExtHom.ofFun_eq_iff _ _).mpr fun x ↦ Setoid.refl (f' x)
  comp_id f := by
    rcases f with ⟨q⟩
    induction q using Quotient.inductionOn with | h f' =>
    exact (StrExtHom.ofFun_eq_iff _ _).mpr fun x ↦ Setoid.refl (f' x)
  assoc f g h := by
    rcases f with ⟨qf⟩; rcases g with ⟨qg⟩; rcases h with ⟨qh⟩
    induction qf using Quotient.inductionOn with | h f' =>
    induction qg using Quotient.inductionOn with | h g' =>
    induction qh using Quotient.inductionOn with | h h' =>
    exact (StrExtHom.ofFun_eq_iff _ _).mpr fun x ↦ Setoid.refl (h' (g' (f' x)))

/-- An object of `\mathbf{SetExtIneq}`: a set with an inequality in `\mathbf{SetIneq}` whose
inequality relation satisfies `(\mathrm{Ineq}_5)` (extensionality with respect to `=_X`). -/
@[ext]
structure SetExtIneq : Type (u + 1) extends SetIneq.{u} where
  /-- `(\mathrm{Ineq}_5)`: extensionality of `\neq_X`. -/
  ne_congr' : ∀ ⦃x x' y y' : toBishopSet⦄, x ≈ x' → y ≈ y' → ne x y → ne x' y'

/-- Coercion of `SetExtIneq` to its underlying carrier type. -/
instance instCoeSortSetExtIneq : CoeSort SetExtIneq.{u} (Type u) :=
  ⟨fun X ↦ X.toBishopSet.carrier⟩

/-- Canonical `Setoid` instance on `SetExtIneq`. -/
instance instSetoidSetExtIneq (X : SetExtIneq.{u}) : Setoid X := X.toBishopSet.setoid

namespace SetExtIneq

/-- Morphism wrapper for the full subcategory `(\mathbf{SetExtIneq}, \mathbf{StrExtFun})`. -/
@[ext]
structure Hom (X Y : SetExtIneq.{u}) : Type u where
  /-- Construct a morphism from an underlying `StrExtHom`. -/
  ofStrExtHom ::
  /-- Underlying `StrExtHom` on `toSetIneq`. -/
  hom : StrExtHom X.toSetIneq Y.toSetIneq

end SetExtIneq

/-- Category instance for `(\mathbf{SetExtIneq}, \mathbf{StrExtFun})` as a full subcategory of
`\mathbf{SetIneq}`. -/
instance instCategorySetExtIneq : Category.{u, u + 1} SetExtIneq.{u} where
  Hom := SetExtIneq.Hom
  id X := ⟨StrExtHom.ofFun (StrExtFun.id X.toSetIneq)⟩
  comp f g := ⟨StrExtHom.comp f.hom g.hom⟩
  id_comp f := by
    rcases f with ⟨⟨q⟩⟩
    induction q using Quotient.inductionOn with | h f' =>
    exact SetExtIneq.Hom.ext ((StrExtHom.ofFun_eq_iff _ _).mpr fun x ↦ Setoid.refl (f' x))
  comp_id f := by
    rcases f with ⟨⟨q⟩⟩
    induction q using Quotient.inductionOn with | h f' =>
    exact SetExtIneq.Hom.ext ((StrExtHom.ofFun_eq_iff _ _).mpr fun x ↦ Setoid.refl (f' x))
  assoc f g h := by
    rcases f with ⟨⟨qf⟩⟩; rcases g with ⟨⟨qg⟩⟩; rcases h with ⟨⟨qh⟩⟩
    induction qf using Quotient.inductionOn with | h f' =>
    induction qg using Quotient.inductionOn with | h g' =>
    induction qh using Quotient.inductionOn with | h h' =>
    exact SetExtIneq.Hom.ext ((StrExtHom.ofFun_eq_iff _ _).mpr fun x ↦ Setoid.refl (h' (g' (f' x))))

namespace SetExtIneq

lemma ne_congr (X : SetExtIneq.{u}) {x x' y y' : X} (hx : x ≈ x') (hy : y ≈ y')
    (hne : X.ne x y) : X.ne x' y' := X.ne_congr' hx hy hne

lemma isExtensional (X : SetExtIneq.{u}) : X.toSetIneq.IsExtensional := by
  rw [SetIneq.isExtensional_iff]
  exact fun _ _ _ _ hx hy hne ↦ X.ne_congr hx hy hne

/-- Construct a morphism in `SetExtIneq` from a `StrExtFun`. -/
def homOf {X Y : SetExtIneq.{u}} (f : StrExtFun X.toSetIneq Y.toSetIneq) : X ⟶ Y :=
  ⟨StrExtHom.ofFun f⟩

@[simp]
lemma homOf_eq_iff {X Y : SetExtIneq.{u}} (f g : StrExtFun X.toSetIneq Y.toSetIneq) :
    homOf (X := X) (Y := Y) f = homOf (X := X) (Y := Y) g ↔ ∀ x : X, f x ≈ g x := by
  change (Hom.ofStrExtHom (StrExtHom.ofFun f) = Hom.ofStrExtHom (StrExtHom.ofFun g)) ↔ _
  rw [Hom.ext_iff, StrExtHom.ofFun_eq_iff]

@[simp]
lemma homOf_id (X : SetExtIneq.{u}) :
    homOf (X := X) (Y := X) (StrExtFun.id X.toSetIneq) = 𝟙 X := by rfl

@[simp]
lemma homOf_comp {X Y Z : SetExtIneq.{u}} (f : StrExtFun X.toSetIneq Y.toSetIneq)
    (g : StrExtFun Y.toSetIneq Z.toSetIneq) :
    homOf (X := X) (Y := Z) (g.comp f) =
      homOf (X := X) (Y := Y) f ≫ homOf (X := Y) (Y := Z) g := by rfl

lemma hom_ind {X Y : SetExtIneq.{u}} {motive : (X ⟶ Y) → Prop}
    (h : ∀ f : StrExtFun X.toSetIneq Y.toSetIneq, motive (homOf (X := X) (Y := Y) f))
    (q : X ⟶ Y) : motive q := by
  rcases q with ⟨⟨q⟩⟩
  induction q using Quotient.inductionOn with | h f' =>
  exact h f'

/-- Construct a `SetExtIneq` from any type equipped with `=` and `≠`. -/
@[expose]
def ofEq (α : Type u) : SetExtIneq.{u} where
  toBishopSet := BishopSet.ofEq α
  ne x y := x ≠ y
  irrefl' _ _ heq hne := hne heq
  symm' _ _ hne := hne.symm
  ne_congr' _ _ _ _ hx hy hne := hx ▸ hy ▸ hne

@[simp]
lemma ofEq_ne {α : Type u} (x y : α) : (ofEq α).ne x y ↔ x ≠ y := Iff.rfl

/-- Canonical object `(ℕ, =, ≠)` in `\mathbf{SetExtIneq}`. -/
@[expose]
def nat : SetExtIneq.{0} := ofEq ℕ

@[simp]
lemma nat_ne (x y : ℕ) : nat.ne x y ↔ x ≠ y := Iff.rfl

lemma nat_isDiscrete : nat.toSetIneq.IsDiscrete := by
  rw [SetIneq.isDiscrete_iff]
  exact nat_ineq₄

/-- Canonical two-element Boolean object `(\mathbb{2}, =, ≠)` in `\mathbf{SetExtIneq}`. -/
@[expose]
def bool2 : SetExtIneq.{0} := ofEq (Fin 2)

@[simp]
lemma bool2_ne (x y : Fin 2) : bool2.ne x y ↔ x ≠ y := Iff.rfl

lemma bool2_isDiscrete : bool2.toSetIneq.IsDiscrete := by
  rw [SetIneq.isDiscrete_iff]
  exact fun x y ↦ @Decidable.eq_or_ne (Fin 2) x y (instDecidableEqFin 2 x y)

end SetExtIneq

/-- Faithful forgetful functor `(\mathbf{SetExtIneq}, \mathbf{StrExtFun}) \to
(\mathbf{SetIneq}, \mathbf{StrExtFun})`. -/
def forgetSetExtIneqToSetIneq : SetExtIneq.{u} ⥤ SetIneq.{u} where
  obj X := X.toSetIneq
  map f := ⟨f.hom.val⟩

/-- Faithfulness of `forgetSetExtIneqToSetIneq`. -/
instance instFaithfulForgetSetExtIneqToSetIneq :
    (forgetSetExtIneqToSetIneq.{u}).Faithful where
  map_injective {X Y} f g h := by
    rcases f with ⟨⟨qf⟩⟩; rcases g with ⟨⟨qg⟩⟩
    injection h with hval
    exact SetExtIneq.Hom.ext (StrExtHom.ext hval)

/-- Fullness of `forgetSetExtIneqToSetIneq`. -/
instance instFullForgetSetExtIneqToSetIneq :
    (forgetSetExtIneqToSetIneq.{u}).Full where
  map_surjective f := ⟨⟨⟨f.val⟩⟩, by cases f; rfl⟩

/-- Forgetful functor `(\mathbf{SetIneq}, \mathbf{StrExtFun}) \to (\mathbf{Set}, \mathbf{Fun})`. -/
def forgetSetIneqToBishopSet : SetIneq.{u} ⥤ BishopSet.{u} where
  obj X := X.toBishopSet
  map f := ⟨(StrExtHom.toBishopHom ⟨f.val⟩).val⟩
  map_id _ := by rfl
  map_comp f g := by
    rcases f with ⟨qf⟩; rcases g with ⟨qg⟩
    induction qf using Quotient.inductionOn with | h f' =>
    induction qg using Quotient.inductionOn with | h g' =>
    exact (BishopHom.ofFun_eq_iff _ _).mpr fun x ↦ Setoid.refl (g' (f' x))

/-- Faithfulness of `forgetSetIneqToBishopSet`. -/
instance instFaithfulForgetSetIneqToBishopSet :
    (forgetSetIneqToBishopSet.{u}).Faithful where
  map_injective {X Y} f g h := by
    rcases f with ⟨qf⟩; rcases g with ⟨qg⟩
    induction qf using Quotient.inductionOn with | h f' =>
    induction qg using Quotient.inductionOn with | h g' =>
    exact (StrExtHom.ofFun_eq_iff f' g').mpr ((BishopHom.ofFun_eq_iff _ _).mp h)

end Papers.arxiv_2506_16433
