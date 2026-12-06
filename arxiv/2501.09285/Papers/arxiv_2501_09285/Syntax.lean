module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun-Yu Lin, "Graded Courrent PDL",
   arXiv:2501.09285, https://arxiv.org/abs/2501.09285. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2501_09285.MVChain

import Mathlib.Data.Set.Finite.Lattice

/-!
# Syntax, Valuations, and Fischer–Ladner Closure for Graded Concurrent PDL

This module formalizes:
* The mutually recursive language `ℒ_n = (Π_n, Φ_n)` of graded concurrent propositional dynamic
  logic over `𝐋_n` (`main.tex:126-131`).
* Non-modal `𝐋_n`-valuations and propositional `𝐋_n`-semantic consequence `Θ ⊩_{𝐋_n} φ`
  (`main.tex:165-168`).
* Fischer–Ladner closed sets and the Fischer–Ladner closure `flClosure` (`main.tex:264-280`),
  together with a complete proof (`flClosure_finite`) that the Fischer–Ladner closure of any
  finite set of formulas is finite.
-/

namespace Papers.arxiv_2501_09285

universe u v

public section

mutual
  /-- Programs `Π_n` of graded concurrent PDL over `𝐋_n` (`main.tex:128`). -/
  inductive Prog (n : ℕ) (ProgVar : Type u) (PropVar : Type v) : Type (max u v)
    | /-- Atomic program `π̄ ∈ Π`. -/
      atomic : ProgVar → Prog n ProgVar PropVar
    | /-- Non-deterministic choice `π₀ ∪ π₁`. -/
      union : Prog n ProgVar PropVar → Prog n ProgVar PropVar → Prog n ProgVar PropVar
    | /-- Concurrent (parallel) execution `π₀ ∩ π₁`. -/
      inter : Prog n ProgVar PropVar → Prog n ProgVar PropVar → Prog n ProgVar PropVar
    | /-- Sequential composition `π₀ ; π₁`. -/
      seq : Prog n ProgVar PropVar → Prog n ProgVar PropVar → Prog n ProgVar PropVar
    | /-- Kleene star iteration `π*`. -/
      star : Prog n ProgVar PropVar → Prog n ProgVar PropVar
    | /-- Test program `φ?`. -/
      test : Formula n ProgVar PropVar → Prog n ProgVar PropVar

  /-- Formulas `Φ_n` of graded concurrent PDL over `𝐋_n` (`main.tex:129`). -/
  inductive Formula (n : ℕ) (ProgVar : Type u) (PropVar : Type v) : Type (max u v)
    | /-- Propositional variable `p ∈ P`. -/
      var : PropVar → Formula n ProgVar PropVar
    | /-- Truth constant `c̄` for `c ∈ 𝐋_n`. -/
      const : LukChain n → Formula n ProgVar PropVar
    | /-- Disjunction `φ₀ ∨ φ₁`. -/
      or : Formula n ProgVar PropVar → Formula n ProgVar PropVar → Formula n ProgVar PropVar
    | /-- Conjunction `φ₀ ∧ φ₁`. -/
      and : Formula n ProgVar PropVar → Formula n ProgVar PropVar → Formula n ProgVar PropVar
    | /-- Implication `φ₀ → φ₁`. -/
      imp : Formula n ProgVar PropVar → Formula n ProgVar PropVar → Formula n ProgVar PropVar
    | /-- Universal modality `[π]φ`. -/
      box : Prog n ProgVar PropVar → Formula n ProgVar PropVar → Formula n ProgVar PropVar
    | /-- Existential modality `⟨π⟩φ`. -/
      dia : Prog n ProgVar PropVar → Formula n ProgVar PropVar → Formula n ProgVar PropVar
end

namespace Formula

variable {n : ℕ} {ProgVar : Type u} {PropVar : Type v}

/-- Derived negation `¬φ := φ → 0̄` (`main.tex:205, 220`). -/
@[expose]
noncomputable def neg [NeZero n] (φ : Formula n ProgVar PropVar) : Formula n ProgVar PropVar :=
  φ.imp (.const ⊥)

/-- Derived bi-implication `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
@[expose]
def iff (φ ψ : Formula n ProgVar PropVar) : Formula n ProgVar PropVar :=
  (φ.imp ψ).and (ψ.imp φ)

theorem iff_eq (φ ψ : Formula n ProgVar PropVar) :
    φ.iff ψ = (φ.imp ψ).and (ψ.imp φ) := rfl

/-- Iterated implication chain `φ → (φ → ⋯ (φ → 0̄)⋯)` with `k` copies of `φ`. -/
@[expose]
noncomputable def impChain [NeZero n] :
    ℕ → Formula n ProgVar PropVar → Formula n ProgVar PropVar
  | 0, _ => .const ⊥
  | k + 1, φ => φ.imp (impChain k φ)

@[simp]
theorem impChain_zero [NeZero n] (φ : Formula n ProgVar PropVar) :
    impChain 0 φ = .const ⊥ := rfl

@[simp]
theorem impChain_succ [NeZero n] (k : ℕ) (φ : Formula n ProgVar PropVar) :
    impChain (k + 1) φ = φ.imp (impChain k φ) := rfl

/-- The `n`-valued Grigolia/Wajsberg witness formula `((p →^{n-1} 0̄) → p) → p`, which is valid
in `𝐋_n` for all `n ≥ 2` yet falsifiable in the standard MV-algebra `[0, 1] ∩ ℚ`. -/
@[expose]
noncomputable def grigoliaCounter (n : ℕ) [NeZero n] (p : PropVar) : Formula n ProgVar PropVar :=
  ((impChain (n - 1) (.var p)).imp (.var p)).imp (.var p)

end Formula

/-- A non-modal `𝐋_n`-valuation (`main.tex:165`): a homomorphism from `(Φ_n, c̄, ∨, ∧, →)` into
`𝐋_n` treating modal formulas `[π]φ` and `⟨π⟩φ` atomically. -/
@[ext]
structure Valuation (n : ℕ) [NeZero n] (ProgVar : Type u) (PropVar : Type v) where
  /-- Underlying truth assignment `Φ_n → 𝐋_n`. -/
  toFun : Formula n ProgVar PropVar → LukChain n
  /-- Preservation of truth constants. -/
  map_const : ∀ c, toFun (.const c) = c
  /-- Preservation of disjunction. -/
  map_or : ∀ φ ψ, toFun (.or φ ψ) = toFun φ ⊔ toFun ψ
  /-- Preservation of conjunction. -/
  map_and : ∀ φ ψ, toFun (.and φ ψ) = toFun φ ⊓ toFun ψ
  /-- Preservation of implication. -/
  map_imp : ∀ φ ψ, toFun (.imp φ ψ) = (toFun φ).imp (toFun ψ)

namespace Valuation

variable {n : ℕ} [NeZero n] {ProgVar : Type u} {PropVar : Type v}

instance instFunLike :
    FunLike (Valuation n ProgVar PropVar) (Formula n ProgVar PropVar) (LukChain n) where
  coe := toFun
  coe_injective := fun _ _ h ↦ Valuation.ext h

@[simp]
theorem apply_const (ν : Valuation n ProgVar PropVar) (c : LukChain n) :
    ν (.const c) = c := ν.map_const c

@[simp]
theorem apply_or (ν : Valuation n ProgVar PropVar) (φ ψ : Formula n ProgVar PropVar) :
    ν (.or φ ψ) = ν φ ⊔ ν ψ := ν.map_or φ ψ

@[simp]
theorem apply_and (ν : Valuation n ProgVar PropVar) (φ ψ : Formula n ProgVar PropVar) :
    ν (.and φ ψ) = ν φ ⊓ ν ψ := ν.map_and φ ψ

@[simp]
theorem apply_imp (ν : Valuation n ProgVar PropVar) (φ ψ : Formula n ProgVar PropVar) :
    ν (.imp φ ψ) = (ν φ).imp (ν ψ) := ν.map_imp φ ψ

theorem apply_neg (ν : Valuation n ProgVar PropVar) (φ : Formula n ProgVar PropVar) :
    ν φ.neg = (ν φ).neg := by
  change ν (φ.imp (.const ⊥)) = (ν φ).neg
  rw [apply_imp, apply_const, LukChain.imp_bot]

theorem apply_iff (ν : Valuation n ProgVar PropVar) (φ ψ : Formula n ProgVar PropVar) :
    ν (φ.iff ψ) = (ν φ).bimp (ν ψ) := by
  rw [LukChain.bimp_eq_inf]
  change ν ((φ.imp ψ).and (ψ.imp φ)) = (ν φ).imp (ν ψ) ⊓ (ν ψ).imp (ν φ)
  rw [apply_and, apply_imp, apply_imp]

theorem apply_iff_eq_top_iff (ν : Valuation n ProgVar PropVar)
    (φ ψ : Formula n ProgVar PropVar) :
    ν (φ.iff ψ) = ⊤ ↔ ν φ = ν ψ := by
  rw [apply_iff, LukChain.bimp_eq_top_iff]

theorem val_apply_impChain (ν : Valuation n ProgVar PropVar)
    (k : ℕ) (φ : Formula n ProgVar PropVar) :
    (ν (Formula.impChain k φ)).toFin.val =
      min (n - 1) (k * ((n - 1) - (ν φ).toFin.val)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Formula.impChain_succ, apply_imp, LukChain.val_imp, ih]
    have hφ := (ν φ).toFin.isLt
    have hmul : (k + 1) * ((n - 1) - (ν φ).toFin.val) =
        ((n - 1) - (ν φ).toFin.val) + k * ((n - 1) - (ν φ).toFin.val) := by
      rw [Nat.succ_mul, Nat.add_comm]
    rw [hmul]
    omega

theorem apply_grigoliaCounter (ν : Valuation n ProgVar PropVar) (p : PropVar) :
    ν (Formula.grigoliaCounter n p) = ⊤ := by
  change ν (((Formula.impChain (n - 1) (.var p)).imp (.var p)).imp (.var p)) = ⊤
  rw [apply_imp, apply_imp, LukChain.imp_eq_top_iff, LukChain.le_iff_val, LukChain.val_imp,
    val_apply_impChain]
  have hp := (ν (.var p)).toFin.isLt
  by_cases htop : (ν (.var p)).toFin.val = n - 1
  · omega
  · have hpos : 1 ≤ (n - 1) - (ν (.var p)).toFin.val := by omega
    have hge : n - 1 ≤ (n - 1) * ((n - 1) - (ν (.var p)).toFin.val) :=
      Nat.le_mul_of_pos_right (n - 1) hpos
    have hmin : min (n - 1) ((n - 1) * ((n - 1) - (ν (.var p)).toFin.val)) = n - 1 :=
      Nat.min_eq_left hge
    rw [hmin]
    omega

private noncomputable def ofAtomsGo (valVar : PropVar → LukChain n)
    (valBox : Prog n ProgVar PropVar → Formula n ProgVar PropVar → LukChain n)
    (valDia : Prog n ProgVar PropVar → Formula n ProgVar PropVar → LukChain n) :
    Formula n ProgVar PropVar → LukChain n
  | .var p => valVar p
  | .const c => c
  | .or φ ψ => ofAtomsGo valVar valBox valDia φ ⊔ ofAtomsGo valVar valBox valDia ψ
  | .and φ ψ => ofAtomsGo valVar valBox valDia φ ⊓ ofAtomsGo valVar valBox valDia ψ
  | .imp φ ψ => (ofAtomsGo valVar valBox valDia φ).imp (ofAtomsGo valVar valBox valDia ψ)
  | .box π φ => valBox π φ
  | .dia π φ => valDia π φ

/-- Construct a `Valuation` freely from assignments to variables, boxes, and diamonds. -/
noncomputable def ofAtoms (valVar : PropVar → LukChain n)
    (valBox : Prog n ProgVar PropVar → Formula n ProgVar PropVar → LukChain n)
    (valDia : Prog n ProgVar PropVar → Formula n ProgVar PropVar → LukChain n) :
    Valuation n ProgVar PropVar where
  toFun := ofAtomsGo valVar valBox valDia
  map_const _ := rfl
  map_or _ _ := rfl
  map_and _ _ := rfl
  map_imp _ _ := rfl

end Valuation

/-- Propositional `𝐋_n`-semantic consequence `Θ ⊩_{𝐋_n} φ` (`main.tex:166-168`, using the
standard universal condition `∀ ψ ∈ Θ, ν ψ = ⊤` per `main.tex:302`). -/
def PropSemConseq {n : ℕ} [NeZero n] {ProgVar : Type u} {PropVar : Type v}
    (Θ : Set (Formula n ProgVar PropVar)) (φ : Formula n ProgVar PropVar) : Prop :=
  ∀ ν : Valuation n ProgVar PropVar, (∀ ψ ∈ Θ, ν ψ = ⊤) → ν φ = ⊤

theorem propSemConseq_iff {n : ℕ} [NeZero n] {ProgVar : Type u} {PropVar : Type v}
    {Θ : Set (Formula n ProgVar PropVar)} {φ : Formula n ProgVar PropVar} :
    PropSemConseq Θ φ ↔
      ∀ ν : Valuation n ProgVar PropVar, (∀ ψ ∈ Θ, ν ψ = ⊤) → ν φ = ⊤ := Iff.rfl

theorem propSemConseq_grigoliaCounter {n : ℕ} [NeZero n] {ProgVar : Type u} {PropVar : Type v}
    (Θ : Set (Formula n ProgVar PropVar)) (p : PropVar) :
    PropSemConseq Θ (Formula.grigoliaCounter n p : Formula n ProgVar PropVar) :=
  fun ν _ ↦ ν.apply_grigoliaCounter p

/-- Fischer–Ladner closed set of formulas (`main.tex:264-279`). -/
structure IsFLClosed {n : ℕ} [NeZero n] {ProgVar : Type u} {PropVar : Type v}
    (Γ : Set (Formula n ProgVar PropVar)) : Prop where
  /-- Closure under left/right disjuncts. -/
  or_mem : ∀ {φ₀ φ₁}, Formula.or φ₀ φ₁ ∈ Γ → φ₀ ∈ Γ ∧ φ₁ ∈ Γ
  /-- Closure under left/right conjuncts. -/
  and_mem : ∀ {φ₀ φ₁}, Formula.and φ₀ φ₁ ∈ Γ → φ₀ ∈ Γ ∧ φ₁ ∈ Γ
  /-- Closure under antecedent/consequent of implications. -/
  imp_mem : ∀ {φ₀ φ₁}, Formula.imp φ₀ φ₁ ∈ Γ → φ₀ ∈ Γ ∧ φ₁ ∈ Γ
  /-- Closure under body of box formulas. -/
  box_sub : ∀ {π φ}, Formula.box π φ ∈ Γ → φ ∈ Γ
  /-- Closure under body of diamond formulas. -/
  dia_sub : ∀ {π φ}, Formula.dia π φ ∈ Γ → φ ∈ Γ
  /-- `[π₀ ∪ π₁]φ ∈ Γ → [π₀]φ, [π₁]φ ∈ Γ` (`main.tex:268`). -/
  box_union : ∀ {π₀ π₁ φ}, Formula.box (.union π₀ π₁) φ ∈ Γ →
    Formula.box π₀ φ ∈ Γ ∧ Formula.box π₁ φ ∈ Γ
  /-- `[π₀ ∩ π₁]φ ∈ Γ → [π₀]φ, [π₁]φ, [π₀]1̄, [π₁]1̄ ∈ Γ` (`main.tex:269`). -/
  box_inter : ∀ {π₀ π₁ φ}, Formula.box (.inter π₀ π₁) φ ∈ Γ →
    Formula.box π₀ φ ∈ Γ ∧ Formula.box π₁ φ ∈ Γ ∧
    Formula.box π₀ (.const ⊤) ∈ Γ ∧ Formula.box π₁ (.const ⊤) ∈ Γ
  /-- `[π₀ ; π₁]φ ∈ Γ → [π₀][π₁]φ ∈ Γ` (`main.tex:270`). -/
  box_seq : ∀ {π₀ π₁ φ}, Formula.box (.seq π₀ π₁) φ ∈ Γ →
    Formula.box π₀ (.box π₁ φ) ∈ Γ
  /-- `[π*]φ ∈ Γ → [π][π*]φ ∈ Γ` (`main.tex:271`). -/
  box_star : ∀ {π φ}, Formula.box (.star π) φ ∈ Γ →
    Formula.box π (.box (.star π) φ) ∈ Γ
  /-- `[ψ?]φ ∈ Γ → ψ → φ ∈ Γ` (`main.tex:272`). -/
  box_test : ∀ {ψ φ}, Formula.box (.test ψ) φ ∈ Γ →
    Formula.imp ψ φ ∈ Γ
  /-- `⟨π₀ ∪ π₁⟩φ ∈ Γ → ⟨π₀⟩φ, ⟨π₁⟩φ ∈ Γ` (`main.tex:273`). -/
  dia_union : ∀ {π₀ π₁ φ}, Formula.dia (.union π₀ π₁) φ ∈ Γ →
    Formula.dia π₀ φ ∈ Γ ∧ Formula.dia π₁ φ ∈ Γ
  /-- `⟨π₀ ∩ π₁⟩φ ∈ Γ → ⟨π₀⟩φ, ⟨π₁⟩φ ∈ Γ` (`main.tex:274`). -/
  dia_inter : ∀ {π₀ π₁ φ}, Formula.dia (.inter π₀ π₁) φ ∈ Γ →
    Formula.dia π₀ φ ∈ Γ ∧ Formula.dia π₁ φ ∈ Γ
  /-- `⟨π₀ ; π₁⟩φ ∈ Γ → ⟨π₀⟩⟨π₁⟩φ ∈ Γ` (`main.tex:275`). -/
  dia_seq : ∀ {π₀ π₁ φ}, Formula.dia (.seq π₀ π₁) φ ∈ Γ →
    Formula.dia π₀ (.dia π₁ φ) ∈ Γ
  /-- `⟨π*⟩φ ∈ Γ → ⟨π⟩⟨π*⟩φ ∈ Γ` (`main.tex:276`). -/
  dia_star : ∀ {π φ}, Formula.dia (.star π) φ ∈ Γ →
    Formula.dia π (.dia (.star π) φ) ∈ Γ
  /-- `⟨ψ?⟩φ ∈ Γ → ψ ∧ φ ∈ Γ` (`main.tex:277`). -/
  dia_test : ∀ {ψ φ}, Formula.dia (.test ψ) φ ∈ Γ →
    Formula.and ψ φ ∈ Γ

/-- The Fischer–Ladner closure of a set of formulas `Γ`: the smallest Fischer–Ladner closed set
containing `Γ` (`main.tex:280`). -/
def flClosure {n : ℕ} [NeZero n] {ProgVar : Type u} {PropVar : Type v}
    (Γ : Set (Formula n ProgVar PropVar)) : Set (Formula n ProgVar PropVar) :=
  { φ | ∀ Δ, Γ ⊆ Δ → IsFLClosed Δ → φ ∈ Δ }

theorem subset_flClosure {n : ℕ} [NeZero n] {ProgVar : Type u} {PropVar : Type v}
    (Γ : Set (Formula n ProgVar PropVar)) : Γ ⊆ flClosure Γ :=
  fun _ hφ _ hsub _ ↦ hsub hφ

theorem flClosure_subset {n : ℕ} [NeZero n] {ProgVar : Type u} {PropVar : Type v}
    {Γ Δ : Set (Formula n ProgVar PropVar)} (hsub : Γ ⊆ Δ) (hclosed : IsFLClosed Δ) :
    flClosure Γ ⊆ Δ :=
  fun _ hφ ↦ hφ Δ hsub hclosed

theorem flClosure_isFLClosed {n : ℕ} [NeZero n] {ProgVar : Type u} {PropVar : Type v}
    (Γ : Set (Formula n ProgVar PropVar)) : IsFLClosed (flClosure Γ) where
  or_mem h := ⟨fun Δ hs hc ↦ (hc.or_mem (h Δ hs hc)).1,
    fun Δ hs hc ↦ (hc.or_mem (h Δ hs hc)).2⟩
  and_mem h := ⟨fun Δ hs hc ↦ (hc.and_mem (h Δ hs hc)).1,
    fun Δ hs hc ↦ (hc.and_mem (h Δ hs hc)).2⟩
  imp_mem h := ⟨fun Δ hs hc ↦ (hc.imp_mem (h Δ hs hc)).1,
    fun Δ hs hc ↦ (hc.imp_mem (h Δ hs hc)).2⟩
  box_sub h := fun Δ hs hc ↦ hc.box_sub (h Δ hs hc)
  dia_sub h := fun Δ hs hc ↦ hc.dia_sub (h Δ hs hc)
  box_union h := ⟨fun Δ hs hc ↦ (hc.box_union (h Δ hs hc)).1,
    fun Δ hs hc ↦ (hc.box_union (h Δ hs hc)).2⟩
  box_inter h := ⟨fun Δ hs hc ↦ (hc.box_inter (h Δ hs hc)).1,
    fun Δ hs hc ↦ (hc.box_inter (h Δ hs hc)).2.1,
    fun Δ hs hc ↦ (hc.box_inter (h Δ hs hc)).2.2.1,
    fun Δ hs hc ↦ (hc.box_inter (h Δ hs hc)).2.2.2⟩
  box_seq h := fun Δ hs hc ↦ hc.box_seq (h Δ hs hc)
  box_star h := fun Δ hs hc ↦ hc.box_star (h Δ hs hc)
  box_test h := fun Δ hs hc ↦ hc.box_test (h Δ hs hc)
  dia_union h := ⟨fun Δ hs hc ↦ (hc.dia_union (h Δ hs hc)).1,
    fun Δ hs hc ↦ (hc.dia_union (h Δ hs hc)).2⟩
  dia_inter h := ⟨fun Δ hs hc ↦ (hc.dia_inter (h Δ hs hc)).1,
    fun Δ hs hc ↦ (hc.dia_inter (h Δ hs hc)).2⟩
  dia_seq h := fun Δ hs hc ↦ hc.dia_seq (h Δ hs hc)
  dia_star h := fun Δ hs hc ↦ hc.dia_star (h Δ hs hc)
  dia_test h := fun Δ hs hc ↦ hc.dia_test (h Δ hs hc)

section FLFinite

variable {n : ℕ} [NeZero n] {ProgVar : Type u} {PropVar : Type v}

/-- One-step Fischer–Ladner closure condition localized at a single formula `θ ∈ Δ`. -/
private def IsFLClosedAt (Δ : Set (Formula n ProgVar PropVar))
    (θ : Formula n ProgVar PropVar) : Prop :=
  match θ with
  | .var _ | .const _ => True
  | .or φ₀ φ₁ => φ₀ ∈ Δ ∧ φ₁ ∈ Δ
  | .and φ₀ φ₁ => φ₀ ∈ Δ ∧ φ₁ ∈ Δ
  | .imp φ₀ φ₁ => φ₀ ∈ Δ ∧ φ₁ ∈ Δ
  | .box π φ =>
    φ ∈ Δ ∧
    match π with
    | .atomic _ => True
    | .union π₀ π₁ => .box π₀ φ ∈ Δ ∧ .box π₁ φ ∈ Δ
    | .inter π₀ π₁ =>
      .box π₀ φ ∈ Δ ∧ .box π₁ φ ∈ Δ ∧ .box π₀ (.const ⊤) ∈ Δ ∧ .box π₁ (.const ⊤) ∈ Δ
    | .seq π₀ π₁ => .box π₀ (.box π₁ φ) ∈ Δ
    | .star π' => .box π' (.box (.star π') φ) ∈ Δ
    | .test ψ => .imp ψ φ ∈ Δ
  | .dia π φ =>
    φ ∈ Δ ∧
    match π with
    | .atomic _ => True
    | .union π₀ π₁ => .dia π₀ φ ∈ Δ ∧ .dia π₁ φ ∈ Δ
    | .inter π₀ π₁ => .dia π₀ φ ∈ Δ ∧ .dia π₁ φ ∈ Δ
    | .seq π₀ π₁ => .dia π₀ (.dia π₁ φ) ∈ Δ
    | .star π' => .dia π' (.dia (.star π') φ) ∈ Δ
    | .test ψ => .and ψ φ ∈ Δ

private theorem isFLClosedAt_mono {Δ₁ Δ₂ : Set (Formula n ProgVar PropVar)} (hsub : Δ₁ ⊆ Δ₂)
    {θ : Formula n ProgVar PropVar} (h : IsFLClosedAt Δ₁ θ) : IsFLClosedAt Δ₂ θ := by
  cases θ with
  | var _ => trivial
  | const _ => trivial
  | or _ _ => exact ⟨hsub h.1, hsub h.2⟩
  | and _ _ => exact ⟨hsub h.1, hsub h.2⟩
  | imp _ _ => exact ⟨hsub h.1, hsub h.2⟩
  | box π φ =>
    refine ⟨hsub h.1, ?_⟩
    cases π with
    | atomic _ => trivial
    | union _ _ => exact ⟨hsub h.2.1, hsub h.2.2⟩
    | inter _ _ => exact ⟨hsub h.2.1, hsub h.2.2.1, hsub h.2.2.2.1, hsub h.2.2.2.2⟩
    | seq _ _ => exact hsub h.2
    | star _ => exact hsub h.2
    | test _ => exact hsub h.2
  | dia π φ =>
    refine ⟨hsub h.1, ?_⟩
    cases π with
    | atomic _ => trivial
    | union _ _ => exact ⟨hsub h.2.1, hsub h.2.2⟩
    | inter _ _ => exact ⟨hsub h.2.1, hsub h.2.2⟩
    | seq _ _ => exact hsub h.2
    | star _ => exact hsub h.2
    | test _ => exact hsub h.2

private theorem isFLClosed_of_forall_at {Δ : Set (Formula n ProgVar PropVar)}
    (h : ∀ θ ∈ Δ, IsFLClosedAt Δ θ) : IsFLClosed Δ where
  or_mem hθ := h _ hθ
  and_mem hθ := h _ hθ
  imp_mem hθ := h _ hθ
  box_sub hθ := (h _ hθ).1
  dia_sub hθ := (h _ hθ).1
  box_union hθ := (h _ hθ).2
  box_inter hθ := (h _ hθ).2
  box_seq hθ := (h _ hθ).2
  box_star hθ := (h _ hθ).2
  box_test hθ := (h _ hθ).2
  dia_union hθ := (h _ hθ).2
  dia_inter hθ := (h _ hθ).2
  dia_seq hθ := (h _ hθ).2
  dia_star hθ := (h _ hθ).2
  dia_test hθ := (h _ hθ).2

mutual
  private noncomputable def flBoxAux :
      Prog n ProgVar PropVar → Formula n ProgVar PropVar → Set (Formula n ProgVar PropVar)
    | .atomic a, φ => {.box (.atomic a) φ}
    | .union π₀ π₁, φ =>
      {.box (.union π₀ π₁) φ} ∪ flBoxAux π₀ φ ∪ flBoxAux π₁ φ
    | .inter π₀ π₁, φ =>
      {.box (.inter π₀ π₁) φ, .const ⊤} ∪ flBoxAux π₀ φ ∪ flBoxAux π₁ φ ∪
        flBoxAux π₀ (.const ⊤) ∪ flBoxAux π₁ (.const ⊤)
    | .seq π₀ π₁, φ =>
      {.box (.seq π₀ π₁) φ} ∪ flBoxAux π₀ (.box π₁ φ) ∪ flBoxAux π₁ φ
    | .star π, φ =>
      {.box (.star π) φ} ∪ flBoxAux π (.box (.star π) φ)
    | .test ψ, φ =>
      {.box (.test ψ) φ, .imp ψ φ} ∪ flFormAux ψ

  private noncomputable def flDiaAux :
      Prog n ProgVar PropVar → Formula n ProgVar PropVar → Set (Formula n ProgVar PropVar)
    | .atomic a, φ => {.dia (.atomic a) φ}
    | .union π₀ π₁, φ =>
      {.dia (.union π₀ π₁) φ} ∪ flDiaAux π₀ φ ∪ flDiaAux π₁ φ
    | .inter π₀ π₁, φ =>
      {.dia (.inter π₀ π₁) φ} ∪ flDiaAux π₀ φ ∪ flDiaAux π₁ φ
    | .seq π₀ π₁, φ =>
      {.dia (.seq π₀ π₁) φ} ∪ flDiaAux π₀ (.dia π₁ φ) ∪ flDiaAux π₁ φ
    | .star π, φ =>
      {.dia (.star π) φ} ∪ flDiaAux π (.dia (.star π) φ)
    | .test ψ, φ =>
      {.dia (.test ψ) φ, .and ψ φ} ∪ flFormAux ψ

  private noncomputable def flFormAux : Formula n ProgVar PropVar → Set (Formula n ProgVar PropVar)
    | .var p => {.var p}
    | .const c => {.const c}
    | .or φ₀ φ₁ => {.or φ₀ φ₁} ∪ flFormAux φ₀ ∪ flFormAux φ₁
    | .and φ₀ φ₁ => {.and φ₀ φ₁} ∪ flFormAux φ₀ ∪ flFormAux φ₁
    | .imp φ₀ φ₁ => {.imp φ₀ φ₁} ∪ flFormAux φ₀ ∪ flFormAux φ₁
    | .box π φ => flBoxAux π φ ∪ flFormAux φ
    | .dia π φ => flDiaAux π φ ∪ flFormAux φ
end

private theorem mem_flBoxAux_self (π : Prog n ProgVar PropVar) (φ : Formula n ProgVar PropVar) :
    .box π φ ∈ flBoxAux π φ := by
  cases π <;> simp [flBoxAux]

private theorem mem_flDiaAux_self (π : Prog n ProgVar PropVar) (φ : Formula n ProgVar PropVar) :
    .dia π φ ∈ flDiaAux π φ := by
  cases π <;> simp [flDiaAux]

private theorem mem_flFormAux_self (φ : Formula n ProgVar PropVar) :
    φ ∈ flFormAux φ := by
  cases φ with
  | var _ | const _ | or _ _ | and _ _ | imp _ _ => simp [flFormAux]
  | box π ψ => exact Or.inl (mem_flBoxAux_self π ψ)
  | dia π ψ => exact Or.inl (mem_flDiaAux_self π ψ)

mutual
  private theorem flProg_aux (π : Prog n ProgVar PropVar) :
      (∀ φ, (flBoxAux π φ).Finite) ∧
      (∀ φ, (flDiaAux π φ).Finite) ∧
      (∀ φ θ, θ ∈ flBoxAux π φ → IsFLClosedAt (flBoxAux π φ ∪ {φ}) θ) ∧
      (∀ φ θ, θ ∈ flDiaAux π φ → IsFLClosedAt (flDiaAux π φ ∪ {φ}) θ) := by
    cases π with
    | atomic a =>
      refine ⟨fun φ ↦ Set.finite_singleton _, fun φ ↦ Set.finite_singleton _, ?_, ?_⟩
      · intro φ θ hθ
        simp only [flBoxAux, Set.mem_singleton_iff] at hθ
        subst hθ
        exact ⟨Or.inr rfl, trivial⟩
      · intro φ θ hθ
        simp only [flDiaAux, Set.mem_singleton_iff] at hθ
        subst hθ
        exact ⟨Or.inr rfl, trivial⟩
    | union π₀ π₁ =>
      obtain ⟨hb0, hd0, hcb0, hcd0⟩ := flProg_aux π₀
      obtain ⟨hb1, hd1, hcb1, hcd1⟩ := flProg_aux π₁
      refine ⟨fun φ ↦ ((Set.finite_singleton _).union (hb0 φ)).union (hb1 φ),
        fun φ ↦ ((Set.finite_singleton _).union (hd0 φ)).union (hd1 φ), ?_, ?_⟩
      · intro φ θ hθ
        simp only [flBoxAux, Set.mem_union, Set.mem_singleton_iff] at hθ
        rcases hθ with (rfl | h) | h
        · exact ⟨Or.inr rfl, Or.inl (Or.inl (Or.inr (mem_flBoxAux_self π₀ φ))),
            Or.inl (Or.inr (mem_flBoxAux_self π₁ φ))⟩
        · exact isFLClosedAt_mono (by
            intro x hx
            rcases hx with hx | hx
            · exact Or.inl (Or.inl (Or.inr hx))
            · exact Or.inr hx) (hcb0 φ θ h)
        · exact isFLClosedAt_mono (by
            intro x hx
            rcases hx with hx | hx
            · exact Or.inl (Or.inr hx)
            · exact Or.inr hx) (hcb1 φ θ h)
      · intro φ θ hθ
        simp only [flDiaAux, Set.mem_union, Set.mem_singleton_iff] at hθ
        rcases hθ with (rfl | h) | h
        · exact ⟨Or.inr rfl, Or.inl (Or.inl (Or.inr (mem_flDiaAux_self π₀ φ))),
            Or.inl (Or.inr (mem_flDiaAux_self π₁ φ))⟩
        · exact isFLClosedAt_mono (by
            intro x hx
            rcases hx with hx | hx
            · exact Or.inl (Or.inl (Or.inr hx))
            · exact Or.inr hx) (hcd0 φ θ h)
        · exact isFLClosedAt_mono (by
            intro x hx
            rcases hx with hx | hx
            · exact Or.inl (Or.inr hx)
            · exact Or.inr hx) (hcd1 φ θ h)
    | inter π₀ π₁ =>
      obtain ⟨hb0, hd0, hcb0, hcd0⟩ := flProg_aux π₀
      obtain ⟨hb1, hd1, hcb1, hcd1⟩ := flProg_aux π₁
      refine ⟨fun φ ↦
        (((((Set.finite_singleton _).insert _).union (hb0 φ)).union (hb1 φ)).union
          (hb0 (.const ⊤))).union (hb1 (.const ⊤)),
        fun φ ↦ ((Set.finite_singleton _).union (hd0 φ)).union (hd1 φ), ?_, ?_⟩
      · intro φ θ hθ
        have htop_mem : Formula.const ⊤ ∈ flBoxAux (.inter π₀ π₁) φ ∪ {φ} := by
          simp [flBoxAux]
        simp only [flBoxAux, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hθ
        rcases hθ with ((((rfl | rfl) | h) | h) | h) | h
        · refine ⟨Or.inr rfl, ?_, ?_, ?_, ?_⟩
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_flBoxAux_self π₀ φ)))))
          · exact Or.inl (Or.inl (Or.inl (Or.inr (mem_flBoxAux_self π₁ φ))))
          · exact Or.inl (Or.inl (Or.inr (mem_flBoxAux_self π₀ (.const ⊤))))
          · exact Or.inl (Or.inr (mem_flBoxAux_self π₁ (.const ⊤)))
        · trivial
        · exact isFLClosedAt_mono (by
            intro x hx
            rcases hx with hx | hx
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))
            · exact Or.inr hx) (hcb0 φ θ h)
        · exact isFLClosedAt_mono (by
            intro x hx
            rcases hx with hx | hx
            · exact Or.inl (Or.inl (Or.inl (Or.inr hx)))
            · exact Or.inr hx) (hcb1 φ θ h)
        · exact isFLClosedAt_mono (by
            intro x hx
            rcases hx with hx | rfl
            · exact Or.inl (Or.inl (Or.inr hx))
            · exact htop_mem) (hcb0 (.const ⊤) θ h)
        · exact isFLClosedAt_mono (by
            intro x hx
            rcases hx with hx | rfl
            · exact Or.inl (Or.inr hx)
            · exact htop_mem) (hcb1 (.const ⊤) θ h)
      · intro φ θ hθ
        simp only [flDiaAux, Set.mem_union, Set.mem_singleton_iff] at hθ
        rcases hθ with (rfl | h) | h
        · exact ⟨Or.inr rfl, Or.inl (Or.inl (Or.inr (mem_flDiaAux_self π₀ φ))),
            Or.inl (Or.inr (mem_flDiaAux_self π₁ φ))⟩
        · exact isFLClosedAt_mono (by
            intro x hx
            rcases hx with hx | hx
            · exact Or.inl (Or.inl (Or.inr hx))
            · exact Or.inr hx) (hcd0 φ θ h)
        · exact isFLClosedAt_mono (by
            intro x hx
            rcases hx with hx | hx
            · exact Or.inl (Or.inr hx)
            · exact Or.inr hx) (hcd1 φ θ h)
    | seq π₀ π₁ =>
      obtain ⟨hb0, hd0, hcb0, hcd0⟩ := flProg_aux π₀
      obtain ⟨hb1, hd1, hcb1, hcd1⟩ := flProg_aux π₁
      refine ⟨fun φ ↦ ((Set.finite_singleton _).union (hb0 (.box π₁ φ))).union (hb1 φ),
        fun φ ↦ ((Set.finite_singleton _).union (hd0 (.dia π₁ φ))).union (hd1 φ), ?_, ?_⟩
      · intro φ θ hθ
        simp only [flBoxAux, Set.mem_union, Set.mem_singleton_iff] at hθ
        rcases hθ with (rfl | h) | h
        · exact ⟨Or.inr rfl, Or.inl (Or.inl (Or.inr (mem_flBoxAux_self π₀ (.box π₁ φ))))⟩
        · exact isFLClosedAt_mono (by
            intro x hx
            rcases hx with hx | rfl
            · exact Or.inl (Or.inl (Or.inr hx))
            · exact Or.inl (Or.inr (mem_flBoxAux_self π₁ φ))) (hcb0 (.box π₁ φ) θ h)
        · exact isFLClosedAt_mono (by
            intro x hx
            rcases hx with hx | hx
            · exact Or.inl (Or.inr hx)
            · exact Or.inr hx) (hcb1 φ θ h)
      · intro φ θ hθ
        simp only [flDiaAux, Set.mem_union, Set.mem_singleton_iff] at hθ
        rcases hθ with (rfl | h) | h
        · exact ⟨Or.inr rfl, Or.inl (Or.inl (Or.inr (mem_flDiaAux_self π₀ (.dia π₁ φ))))⟩
        · exact isFLClosedAt_mono (by
            intro x hx
            rcases hx with hx | rfl
            · exact Or.inl (Or.inl (Or.inr hx))
            · exact Or.inl (Or.inr (mem_flDiaAux_self π₁ φ))) (hcd0 (.dia π₁ φ) θ h)
        · exact isFLClosedAt_mono (by
            intro x hx
            rcases hx with hx | hx
            · exact Or.inl (Or.inr hx)
            · exact Or.inr hx) (hcd1 φ θ h)
    | star π' =>
      obtain ⟨hb, hd, hcb, hcd⟩ := flProg_aux π'
      refine ⟨fun φ ↦ (Set.finite_singleton _).union (hb (.box (.star π') φ)),
        fun φ ↦ (Set.finite_singleton _).union (hd (.dia (.star π') φ)), ?_, ?_⟩
      · intro φ θ hθ
        simp only [flBoxAux, Set.mem_union, Set.mem_singleton_iff] at hθ
        rcases hθ with rfl | h
        · exact ⟨Or.inr rfl, Or.inl (Or.inr (mem_flBoxAux_self π' (.box (.star π') φ)))⟩
        · exact isFLClosedAt_mono (by
            intro x hx
            rcases hx with hx | rfl
            · exact Or.inl (Or.inr hx)
            · exact Or.inl (Or.inl rfl)) (hcb (.box (.star π') φ) θ h)
      · intro φ θ hθ
        simp only [flDiaAux, Set.mem_union, Set.mem_singleton_iff] at hθ
        rcases hθ with rfl | h
        · exact ⟨Or.inr rfl, Or.inl (Or.inr (mem_flDiaAux_self π' (.dia (.star π') φ)))⟩
        · exact isFLClosedAt_mono (by
            intro x hx
            rcases hx with hx | rfl
            · exact Or.inl (Or.inr hx)
            · exact Or.inl (Or.inl rfl)) (hcd (.dia (.star π') φ) θ h)
    | test ψ =>
      obtain ⟨hfin, hcl⟩ := flForm_aux ψ
      refine ⟨fun φ ↦ ((Set.finite_singleton _).insert _).union hfin,
        fun φ ↦ ((Set.finite_singleton _).insert _).union hfin, ?_, ?_⟩
      · intro φ θ hθ
        simp only [flBoxAux, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hθ
        rcases hθ with (rfl | rfl) | h
        · exact ⟨Or.inr rfl, Or.inl (Or.inl (Or.inr rfl))⟩
        · exact ⟨Or.inl (Or.inr (mem_flFormAux_self ψ)), Or.inr rfl⟩
        · exact isFLClosedAt_mono (fun x hx ↦ Or.inl (Or.inr hx)) (hcl θ h)
      · intro φ θ hθ
        simp only [flDiaAux, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hθ
        rcases hθ with (rfl | rfl) | h
        · exact ⟨Or.inr rfl, Or.inl (Or.inl (Or.inr rfl))⟩
        · exact ⟨Or.inl (Or.inr (mem_flFormAux_self ψ)), Or.inr rfl⟩
        · exact isFLClosedAt_mono (fun x hx ↦ Or.inl (Or.inr hx)) (hcl θ h)

  private theorem flForm_aux (φ : Formula n ProgVar PropVar) :
      (flFormAux φ).Finite ∧ ∀ θ ∈ flFormAux φ, IsFLClosedAt (flFormAux φ) θ := by
    cases φ with
    | var _ | const _ =>
      refine ⟨Set.finite_singleton _, fun θ hθ ↦ ?_⟩
      simp only [flFormAux, Set.mem_singleton_iff] at hθ
      subst hθ
      trivial
    | or φ₀ φ₁ =>
      obtain ⟨hf0, hc0⟩ := flForm_aux φ₀
      obtain ⟨hf1, hc1⟩ := flForm_aux φ₁
      refine ⟨((Set.finite_singleton _).union hf0).union hf1, fun θ hθ ↦ ?_⟩
      simp only [flFormAux, Set.mem_union, Set.mem_singleton_iff] at hθ
      rcases hθ with (rfl | h) | h
      · exact ⟨Or.inl (Or.inr (mem_flFormAux_self φ₀)), Or.inr (mem_flFormAux_self φ₁)⟩
      · exact isFLClosedAt_mono (fun x hx ↦ Or.inl (Or.inr hx)) (hc0 θ h)
      · exact isFLClosedAt_mono (fun x hx ↦ Or.inr hx) (hc1 θ h)
    | and φ₀ φ₁ =>
      obtain ⟨hf0, hc0⟩ := flForm_aux φ₀
      obtain ⟨hf1, hc1⟩ := flForm_aux φ₁
      refine ⟨((Set.finite_singleton _).union hf0).union hf1, fun θ hθ ↦ ?_⟩
      simp only [flFormAux, Set.mem_union, Set.mem_singleton_iff] at hθ
      rcases hθ with (rfl | h) | h
      · exact ⟨Or.inl (Or.inr (mem_flFormAux_self φ₀)), Or.inr (mem_flFormAux_self φ₁)⟩
      · exact isFLClosedAt_mono (fun x hx ↦ Or.inl (Or.inr hx)) (hc0 θ h)
      · exact isFLClosedAt_mono (fun x hx ↦ Or.inr hx) (hc1 θ h)
    | imp φ₀ φ₁ =>
      obtain ⟨hf0, hc0⟩ := flForm_aux φ₀
      obtain ⟨hf1, hc1⟩ := flForm_aux φ₁
      refine ⟨((Set.finite_singleton _).union hf0).union hf1, fun θ hθ ↦ ?_⟩
      simp only [flFormAux, Set.mem_union, Set.mem_singleton_iff] at hθ
      rcases hθ with (rfl | h) | h
      · exact ⟨Or.inl (Or.inr (mem_flFormAux_self φ₀)), Or.inr (mem_flFormAux_self φ₁)⟩
      · exact isFLClosedAt_mono (fun x hx ↦ Or.inl (Or.inr hx)) (hc0 θ h)
      · exact isFLClosedAt_mono (fun x hx ↦ Or.inr hx) (hc1 θ h)
    | box π ψ =>
      obtain ⟨hb, _, hcb, _⟩ := flProg_aux π
      obtain ⟨hf, hc⟩ := flForm_aux ψ
      refine ⟨(hb ψ).union hf, fun θ hθ ↦ ?_⟩
      rcases hθ with h | h
      · exact isFLClosedAt_mono (by
          intro x hx
          rcases hx with hx | rfl
          · exact Or.inl hx
          · exact Or.inr (mem_flFormAux_self x)) (hcb ψ θ h)
      · exact isFLClosedAt_mono (fun x hx ↦ Or.inr hx) (hc θ h)
    | dia π ψ =>
      obtain ⟨_, hd, _, hcd⟩ := flProg_aux π
      obtain ⟨hf, hc⟩ := flForm_aux ψ
      refine ⟨(hd ψ).union hf, fun θ hθ ↦ ?_⟩
      rcases hθ with h | h
      · exact isFLClosedAt_mono (by
          intro x hx
          rcases hx with hx | rfl
          · exact Or.inl hx
          · exact Or.inr (mem_flFormAux_self x)) (hcd ψ θ h)
      · exact isFLClosedAt_mono (fun x hx ↦ Or.inr hx) (hc θ h)
end

/-- The Fischer–Ladner closure of any finite set of formulas is finite (`main.tex:280, 323`). -/
theorem flClosure_finite {Γ : Set (Formula n ProgVar PropVar)} (hΓ : Γ.Finite) :
    (flClosure Γ).Finite := by
  let U : Set (Formula n ProgVar PropVar) := ⋃ φ ∈ Γ, flFormAux φ
  have hU_fin : U.Finite := hΓ.biUnion fun φ _ ↦ (flForm_aux φ).1
  have hU_sub : Γ ⊆ U := fun φ hφ ↦ Set.mem_biUnion hφ (mem_flFormAux_self φ)
  have hU_closed : IsFLClosed U := isFLClosed_of_forall_at fun θ hθ ↦ by
    obtain ⟨φ, hφ, hθφ⟩ := Set.mem_iUnion₂.mp hθ
    exact isFLClosedAt_mono (fun x hx ↦ Set.mem_biUnion hφ hx) ((flForm_aux φ).2 θ hθφ)
  exact hU_fin.subset (flClosure_subset hU_sub hU_closed)

/-- The Fischer–Ladner closure `FL(φ)` of a single formula is finite (`main.tex:280`). -/
theorem flClosure_singleton_finite (φ : Formula n ProgVar PropVar) :
    (flClosure ({φ} : Set (Formula n ProgVar PropVar))).Finite :=
  flClosure_finite (Set.finite_singleton φ)

end FLFinite

end

end Papers.arxiv_2501_09285
