module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neil Thapen, "On the consistency of
   stronger lower bounds for NEXP", arXiv:2504.03320, https://arxiv.org/abs/2504.03320, DOI:
   https://doi.org/10.46298/lmcs-21(4:23)2025. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03320.Syntax
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Pigeonhole principle and universal Turing machine computations in $V^0_2$

This module formalizes the two concrete $\Sigma^b_\infty$ predicates used in Thapen (2025):
1. The pigeonhole principle formula `phpFormula` ($\mathrm{PHP}(x, R)$) and its
   $\tilde\Sigma^{1,b}_1$ negation `phiPHP` ($\exists Y \, \neg\mathrm{PHP}(x, Y)$), together with:
   - `stdModel_not_phiPHP`: in the standard model $\mathbb{N}$,
     $\neg\exists Y\,\neg\mathrm{PHP}(x, Y)$ for every $x \in \mathbb{N}$.
   - `v02_phiPHP_step_down`: in every model of $V^0_2$, failing $\mathrm{PHP}$ at $x + 1$ yields a
     relation failing $\mathrm{PHP}$ at $x$ (by changing at most two pigeons via
     $\Sigma^{1,b}_0$-CA).
2. The universal deterministic Turing machine computation predicate `compFormula`
   ($\mathrm{comp}(e, t, W)$), encoding the $t$-step tableau of the upstream universal single-tape
   Turing machine `Turing.TM0.Universal.M₀'` from `CslibFrontier`, together with:
   - `expAxiom` ($\mathrm{Exp} := \forall e \forall t \exists W \, \mathrm{comp}(e, t, W)$), proved
     to belong to $\forall\tilde\Sigma^{1,b}_1(\mathbb{N})$.
   - `accExpFormula` ($\mathrm{acc}_{\mathsf{EXP}}(e, t)$) and `alphaExpPoly c φ` ($\alpha^c_\phi$).
   - `v02_comp_unique_accepts`: in every model of $V^0_2$, any two computations of the universal
     machine on the same input and time bound agree on acceptance.
-/

public section

namespace Papers.arxiv_2504_03320


private theorem fin_cons_one {α : Type*} {n : ℕ} (a : α) (f : Fin (n + 1) → α) :
    (Fin.cons a f : Fin (n + 2) → α) 1 = f 0 := rfl
private theorem fin_cons_two {α : Type*} {n : ℕ} (a : α) (f : Fin (n + 2) → α) :
    (Fin.cons a f : Fin (n + 3) → α) 2 = f 1 := rfl
private theorem fin_cons_three {α : Type*} {n : ℕ} (a : α) (f : Fin (n + 3) → α) :
    (Fin.cons a f : Fin (n + 4) → α) 3 = f 2 := rfl
private theorem fin_cons_four {α : Type*} {n : ℕ} (a : α) (f : Fin (n + 4) → α) :
    (Fin.cons a f : Fin (n + 5) → α) 4 = f 3 := rfl
private theorem fin_cons_five {α : Type*} {n : ℕ} (a : α) (f : Fin (n + 5) → α) :
    (Fin.cons a f : Fin (n + 6) → α) 5 = f 4 := rfl
private theorem fin_cons_six {α : Type*} {n : ℕ} (a : α) (f : Fin (n + 6) → α) :
    (Fin.cons a f : Fin (n + 7) → α) 6 = f 5 := rfl

private theorem stdModel_zero : StdModel.zero = 0 := rfl
private theorem stdModel_one : StdModel.one = 1 := rfl
private theorem stdModel_add (a b : ℕ) : StdModel.add a b = a + b := rfl
private theorem stdModel_mul (a b : ℕ) : StdModel.mul a b = a * b := rfl
private theorem stdModel_half (a : ℕ) : StdModel.half a = a / 2 := rfl
private theorem stdModel_smash (a b : ℕ) : StdModel.smash a b = 2 ^ (a.size * b.size) := rfl
private theorem stdModel_len (a : ℕ) : StdModel.len a = a.size := rfl
private theorem stdModel_le (a b : ℕ) : StdModel.le a b ↔ a ≤ b := Iff.rfl
private theorem stdModel_mem (a : ℕ) (S : BddSet) : StdModel.mem a S ↔ a ∈ S.1 := Iff.rfl

/-! ## Basic arithmetic helpers in models of `BASIC` -/

section BasicFacts

variable {N : Type*} {S : Type*} (M : TwoSortedStruct N S)

theorem basic_le_refl (hM : M.Models BASIC) (a : N) : M.le a a := by
  have h := hM _ basic_mem_le_refl
  rw [Formula.realize_closure] at h
  exact h ![a] Fin.elim0

theorem basic_le_antisymm (hM : M.Models BASIC) {a b : N} (h1 : M.le a b) (h2 : M.le b a) :
    a = b := by
  have h := hM _ basic_mem_le_antisymm
  rw [Formula.realize_closure] at h
  have h' := h ![a, b] Fin.elim0
  rw [Formula.realize_imp, Formula.realize_and] at h'
  exact h' ⟨h1, h2⟩

theorem basic_le_trans (hM : M.Models BASIC) {a b c : N} (h1 : M.le a b) (h2 : M.le b c) :
    M.le a c := by
  have h := hM _ basic_mem_le_trans
  rw [Formula.realize_closure] at h
  have h' := h ![a, b, c] Fin.elim0
  rw [Formula.realize_imp, Formula.realize_and] at h'
  exact h' ⟨h1, h2⟩

theorem basic_le_total (hM : M.Models BASIC) (a b : N) : M.le a b ∨ M.le b a := by
  have h := hM _ basic_mem_le_total
  rw [Formula.realize_closure] at h
  have h' := h ![a, b] Fin.elim0
  rw [Formula.realize_or] at h'
  exact h'

theorem basic_zero_le (hM : M.Models BASIC) (a : N) : M.le M.zero a := by
  have h := hM _ basic_mem_zero_le
  rw [Formula.realize_closure] at h
  exact h ![a] Fin.elim0

theorem basic_add_one_ne_zero (hM : M.Models BASIC) (a : N) : M.add a M.one ≠ M.zero := by
  have h := hM _ basic_mem_add_one_ne_zero
  rw [Formula.realize_closure] at h
  exact h ![a] Fin.elim0

theorem basic_le_add_one_iff (hM : M.Models BASIC) (a b : N) :
    M.le a (M.add b M.one) ↔ M.le a b ∨ a = M.add b M.one := by
  have h := hM _ basic_mem_le_add_one_iff
  rw [Formula.realize_closure] at h
  have h' := h ![a, b] Fin.elim0
  rw [Formula.realize_iff, Formula.realize_or] at h'
  exact h'

theorem basic_lt_iff_add_one_le (hM : M.Models BASIC) (a b : N) :
    (M.le a b ∧ a ≠ b) ↔ M.le (M.add a M.one) b := by
  have h := hM _ basic_mem_lt_iff_add_one_le
  rw [Formula.realize_closure] at h
  have h' := h ![a, b] Fin.elim0
  rw [Formula.realize_iff, Formula.realize_lt] at h'
  exact h'

theorem basic_zero_or_succ (hM : M.Models BASIC) (a : N) :
    a = M.zero ∨ ∃ b : N, (M.le b a ∧ b ≠ a) ∧ M.add b M.one = a := by
  have h := hM _ basic_mem_zero_or_succ
  rw [Formula.realize_closure] at h
  have h' := h ![a] Fin.elim0
  rw [Formula.realize_or, Formula.realize_bExNum] at h'
  exact h'

theorem basic_add_zero (hM : M.Models BASIC) (a : N) : M.add a M.zero = a := by
  have h := hM _ basic_mem_add_zero
  rw [Formula.realize_closure] at h
  exact h ![a] Fin.elim0

theorem basic_add_comm (hM : M.Models BASIC) (a b : N) : M.add a b = M.add b a := by
  have h := hM _ basic_mem_add_comm
  rw [Formula.realize_closure] at h
  exact h ![a, b] Fin.elim0

theorem basic_add_assoc (hM : M.Models BASIC) (a b c : N) :
    M.add (M.add a b) c = M.add a (M.add b c) := by
  have h := hM _ basic_mem_add_assoc
  rw [Formula.realize_closure] at h
  exact h ![a, b, c] Fin.elim0

theorem basic_add_le_add_right_iff (hM : M.Models BASIC) (a b c : N) :
    M.le a b ↔ M.le (M.add a c) (M.add b c) := by
  have h := hM _ basic_mem_add_le_add_right_iff
  rw [Formula.realize_closure] at h
  have h' := h ![a, b, c] Fin.elim0
  rw [Formula.realize_iff] at h'
  exact h'

theorem basic_add_le_add (hM : M.Models BASIC) {a b c d : N}
    (h1 : M.le a b) (h2 : M.le c d) : M.le (M.add a c) (M.add b d) := by
  have h3 := (basic_add_le_add_right_iff M hM a b c).mp h1
  have h4 := (basic_add_le_add_right_iff M hM c d b).mp h2
  rw [basic_add_comm M hM c b, basic_add_comm M hM d b] at h4
  exact basic_le_trans M hM h3 h4

theorem basic_mul_comm (hM : M.Models BASIC) (a b : N) : M.mul a b = M.mul b a := by
  have h := hM _ basic_mem_mul_comm
  rw [Formula.realize_closure] at h
  exact h ![a, b] Fin.elim0

theorem basic_mul_le_mul_right (hM : M.Models BASIC) {a b : N} (c : N) (h : M.le a b) :
    M.le (M.mul a c) (M.mul b c) := by
  have hax := hM _ basic_mem_mul_le_mul_right
  rw [Formula.realize_closure] at hax
  exact hax ![a, b, c] Fin.elim0 h

theorem basic_mul_le_mul (hM : M.Models BASIC) {a b c d : N}
    (h1 : M.le a b) (h2 : M.le c d) : M.le (M.mul a c) (M.mul b d) := by
  have h3 := basic_mul_le_mul_right M hM c h1
  have h4 := basic_mul_le_mul_right M hM b h2
  rw [basic_mul_comm M hM c b, basic_mul_comm M hM d b] at h4
  exact basic_le_trans M hM h3 h4

theorem basic_half_le (hM : M.Models BASIC) (a : N) : M.le (M.half a) a := by
  have h := hM _ basic_mem_half_le
  rw [Formula.realize_closure] at h
  exact h ![a] Fin.elim0

theorem basic_add_right_cancel (hM : M.Models BASIC) {a b c : N}
    (heq : M.add a c = M.add b c) : a = b := by
  have h1 : M.le a b := (basic_add_le_add_right_iff M hM a b c).mpr
    (heq ▸ basic_le_refl M hM _)
  have h2 : M.le b a := (basic_add_le_add_right_iff M hM b a c).mpr
    (heq ▸ basic_le_refl M hM _)
  exact basic_le_antisymm M hM h1 h2

theorem basic_pair_inj (hM : M.Models BASIC) {a₁ b₁ a₂ b₂ : N}
    (heq : (BATerm.pair (BATerm.var (n := 4) 0) (BATerm.var 1)).eval M ![a₁, b₁, a₂, b₂] =
      (BATerm.pair (BATerm.var (n := 4) 2) (BATerm.var 3)).eval M ![a₁, b₁, a₂, b₂]) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have h := hM _ basic_mem_pair_inj
  rw [Formula.realize_closure] at h
  have h' := h ![a₁, b₁, a₂, b₂] Fin.elim0
  rw [Formula.realize_imp, Formula.realize_and] at h'
  exact h' heq

theorem basic_le_add_right (hM : M.Models BASIC) (a b : N) : M.le a (M.add a b) := by
  have h0 : M.le M.zero b := basic_zero_le M hM b
  have h1 : M.le (M.add M.zero a) (M.add b a) :=
    (basic_add_le_add_right_iff M hM M.zero b a).mp h0
  rw [basic_add_comm M hM M.zero a, basic_add_zero M hM a, basic_add_comm M hM b a] at h1
  exact h1

theorem basic_lt_add_one (hM : M.Models BASIC) (a : N) :
    M.le a (M.add a M.one) ∧ a ≠ M.add a M.one := by
  rw [basic_lt_iff_add_one_le M hM]
  exact basic_le_refl M hM _

theorem basic_not_lt_zero (hM : M.Models BASIC) (a : N) :
    ¬ (M.le a M.zero ∧ a ≠ M.zero) := by
  rintro ⟨h1, h2⟩
  exact h2 (basic_le_antisymm M hM h1 (basic_zero_le M hM a))

theorem basic_lt_add_one_iff (hM : M.Models BASIC) (a b : N) :
    (M.le a (M.add b M.one) ∧ a ≠ M.add b M.one) ↔ M.le a b := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases (basic_le_add_one_iff M hM a b).mp h1 with hle | heq
    · exact hle
    · exact False.elim (h2 heq)
  · intro hle
    refine ⟨(basic_le_add_one_iff M hM a b).mpr (Or.inl hle), fun heq => ?_⟩
    have hlt := basic_lt_add_one M hM b
    have hba : M.le (M.add b M.one) b := heq ▸ hle
    exact hlt.2 (basic_le_antisymm M hM hlt.1 hba)

theorem basic_lt_of_lt_of_le (hM : M.Models BASIC) {a b c : N}
    (h1 : M.le a b ∧ a ≠ b) (h2 : M.le b c) : M.le a c ∧ a ≠ c := by
  refine ⟨basic_le_trans M hM h1.1 h2, fun heq => ?_⟩
  subst heq
  exact h1.2 (basic_le_antisymm M hM h1.1 h2)

theorem basic_lt_of_le_of_lt (hM : M.Models BASIC) {a b c : N}
    (h1 : M.le a b) (h2 : M.le b c ∧ b ≠ c) : M.le a c ∧ a ≠ c := by
  refine ⟨basic_le_trans M hM h1 h2.1, fun heq => ?_⟩
  subst heq
  exact h2.2 (basic_le_antisymm M hM h2.1 h1)

/-- Numeral value of `k : ℕ` in a structure `M`. -/
@[expose] def numVal (k : ℕ) : N :=
  (BATerm.natConst k).eval M Fin.elim0

theorem numVal_eq_eval {n : ℕ} (v : Fin n → N) (k : ℕ) :
    (BATerm.natConst k).eval M v = numVal M k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      change M.add ((BATerm.natConst (k' + 1)).eval M v) M.one = M.add (numVal M (k' + 1)) M.one
      rw [ih]

theorem numVal_succ (hM : M.Models BASIC) (k : ℕ) :
    numVal M (k + 1) = M.add (numVal M k) M.one := by
  cases k with
  | zero =>
    change M.one = M.add M.zero M.one
    rw [basic_add_comm M hM, basic_add_zero M hM]
  | succ k' => rfl

theorem basic_lt_numVal (hM : M.Models BASIC) {k : ℕ} {a : N}
    (ha : M.le a (numVal M k) ∧ a ≠ numVal M k) :
    ∃ j : Fin k, a = numVal M j.1 := by
  induction k with
  | zero =>
    exact False.elim (basic_not_lt_zero M hM a ha)
  | succ k ih =>
    rw [numVal_succ M hM k, basic_lt_add_one_iff M hM] at ha
    by_cases heq : a = numVal M k
    · exact ⟨⟨k, Nat.lt_succ_self k⟩, heq⟩
    · obtain ⟨j, hj⟩ := ih ⟨ha, heq⟩
      exact ⟨⟨j.1, Nat.lt_succ_of_lt j.2⟩, hj⟩

theorem numVal_injective (hM : M.Models BASIC) {j₁ j₂ : ℕ}
    (h : numVal M j₁ = numVal M j₂) : j₁ = j₂ := by
  induction j₁ generalizing j₂ with
  | zero =>
    cases j₂ with
    | zero => rfl
    | succ k =>
      rw [numVal_succ M hM k] at h
      exact False.elim (basic_add_one_ne_zero M hM _ h.symm)
  | succ k₁ ih =>
    cases j₂ with
    | zero =>
      rw [numVal_succ M hM k₁] at h
      exact False.elim (basic_add_one_ne_zero M hM _ h)
    | succ k₂ =>
      rw [numVal_succ M hM k₁, numVal_succ M hM k₂] at h
      exact congrArg Nat.succ (ih (basic_add_right_cancel M hM h))

theorem numVal_lt_of_lt (hM : M.Models BASIC) {j k : ℕ} (hjk : j < k) :
    M.le (numVal M j) (numVal M k) ∧ numVal M j ≠ numVal M k := by
  induction hjk with
  | refl =>
    rw [numVal_succ M hM]
    exact basic_lt_add_one M hM _
  | @step m _ ih =>
    rw [numVal_succ M hM m]
    exact basic_lt_of_lt_of_le M hM ih (basic_le_add_right M hM _ _)

end BasicFacts

/-! ## Finite conjunction and disjunction helpers -/

/-- Finite conjunction of a list of formulas. -/
@[expose] def bigAnd {n m : ℕ} : List (Formula n m) → Formula n m
  | [] => Formula.top
  | φ :: rest => Formula.and φ (bigAnd rest)

theorem isSigma1b0_bigAnd {n m : ℕ} {l : List (Formula n m)}
    (h : ∀ φ ∈ l, IsSigma1b0 φ) : IsSigma1b0 (bigAnd l) := by
  induction l with
  | nil => exact IsSigma1b0.top
  | cons φ rest ih =>
    exact (h φ (by simp)).and (ih fun ψ hψ => h ψ (by simp [hψ]))

theorem realize_bigAnd {N : Type*} {S : Type*} {n m : ℕ} (M : TwoSortedStruct N S)
    (v : Fin n → N) (V : Fin m → S) (l : List (Formula n m)) :
    (bigAnd l).Realize M v V ↔ ∀ φ ∈ l, φ.Realize M v V := by
  induction l with
  | nil => simp [bigAnd, Formula.realize_top M]
  | cons φ rest ih =>
    simp [bigAnd, Formula.realize_and M, ih]

/-! ## Pigeonhole principle $\mathrm{PHP}(x, R)$ -/

/-- Cantor pairing evaluated on two elements of `M`. -/
@[expose] def pairVal {N : Type*} {S : Type*} (M : TwoSortedStruct N S) (a b : N) : N :=
  (BATerm.pair (BATerm.var (n := 2) 0) (BATerm.var 1)).eval M ![a, b]

theorem pairVal_eq_eval {N : Type*} {S : Type*} {n : ℕ} (M : TwoSortedStruct N S)
    (v : Fin n → N) (t₁ t₂ : BATerm n) :
    (BATerm.pair t₁ t₂).eval M v = pairVal M (t₁.eval M v) (t₂.eval M v) := rfl

theorem pairVal_std (a b : ℕ) : pairVal StdModel a b = cantorPair a b := rfl

theorem basic_pairVal_le {N S : Type*} (M : TwoSortedStruct N S) (hM : M.Models BASIC)
    {a b c d : N} (hac : M.le a c) (hbd : M.le b d) :
    M.le (pairVal M a b) (M.add (M.mul (M.add c d) (M.add (M.add c d) M.one)) d) := by
  change M.le (M.add (M.half (M.mul (M.add a b) (M.add (M.add a b) M.one))) b) _
  have hab : M.le (M.add a b) (M.add c d) := basic_add_le_add M hM hac hbd
  have hab1 : M.le (M.add (M.add a b) M.one) (M.add (M.add c d) M.one) :=
    (basic_add_le_add_right_iff M hM _ _ M.one).mp hab
  have hmul : M.le (M.mul (M.add a b) (M.add (M.add a b) M.one))
      (M.mul (M.add c d) (M.add (M.add c d) M.one)) :=
    basic_mul_le_mul M hM hab hab1
  have hhalf : M.le (M.half (M.mul (M.add a b) (M.add (M.add a b) M.one)))
      (M.mul (M.add c d) (M.add (M.add c d) M.one)) :=
    basic_le_trans M hM (basic_half_le M hM _) hmul
  exact basic_add_le_add M hM hhalf hbd

/-- The $\Sigma^b_\infty(R)$ formula `negPhpFormula` (variable `0 = x`, set variable `0 = R`)
expressing that $1 \le x$ and $R$ is the graph of an injection from $[0, x)$ to $[0, x - 1)$. -/
@[expose] def negPhpFormula : Formula 1 1 :=
  let posX : Formula 1 1 := Formula.le BATerm.one (BATerm.var 0)
  let total : Formula 1 1 :=
    Formula.bAllNum (BATerm.var 0)
      (Formula.bExNum (BATerm.var 1)
        (Formula.and
          (Formula.lt (BATerm.add (BATerm.var 0) BATerm.one) (BATerm.var 2))
          (Formula.mem (BATerm.pair (BATerm.var 1) (BATerm.var 0)) 0)))
  let singleVal : Formula 1 1 :=
    Formula.bAllNum (BATerm.var 0)
      (Formula.bAllNum (BATerm.var 1)
        (Formula.bAllNum (BATerm.var 2)
          (Formula.imp
            (Formula.and
              (Formula.and
                (Formula.lt (BATerm.add (BATerm.var 1) BATerm.one) (BATerm.var 3))
                (Formula.lt (BATerm.add (BATerm.var 0) BATerm.one) (BATerm.var 3)))
              (Formula.and
                (Formula.mem (BATerm.pair (BATerm.var 2) (BATerm.var 1)) 0)
                (Formula.mem (BATerm.pair (BATerm.var 2) (BATerm.var 0)) 0)))
            (Formula.eq (BATerm.var 1) (BATerm.var 0)))))
  let inj : Formula 1 1 :=
    Formula.bAllNum (BATerm.var 0)
      (Formula.bAllNum (BATerm.var 1)
        (Formula.bAllNum (BATerm.var 2)
          (Formula.imp
            (Formula.and
              (Formula.lt (BATerm.add (BATerm.var 0) BATerm.one) (BATerm.var 3))
              (Formula.and
                (Formula.mem (BATerm.pair (BATerm.var 2) (BATerm.var 0)) 0)
                (Formula.mem (BATerm.pair (BATerm.var 1) (BATerm.var 0)) 0)))
            (Formula.eq (BATerm.var 2) (BATerm.var 1)))))
  Formula.and posX (Formula.and total (Formula.and singleVal inj))

/-- The pigeonhole principle formula $\mathrm{PHP}(x, R)$: $R$ is not the graph of an injection
from $x$ to $x - 1$. -/
@[expose] def phpFormula : Formula 1 1 := negPhpFormula.not

/-- The $\tilde\Sigma^{1,b}_1$ formula $\phi(x) := \exists Y \, \neg\mathrm{PHP}(x, Y)$. -/
@[expose] def phiPHP : Formula 1 0 := negPhpFormula.exSet

theorem isSigma1b0_negPhpFormula : IsSigma1b0 negPhpFormula := by
  refine IsSigma1b0.and (IsSigma1b0.le _ _) ?_
  refine IsSigma1b0.and ?_ (IsSigma1b0.and ?_ ?_)
  · exact IsSigma1b0.bAllNum _ (IsSigma1b0.bExNum _
      ((IsSigma1b0.lt _ _).and (IsSigma1b0.mem _ _)))
  · exact IsSigma1b0.bAllNum _ (IsSigma1b0.bAllNum _ (IsSigma1b0.bAllNum _
      (IsSigma1b0.imp
        (((IsSigma1b0.lt _ _).and (IsSigma1b0.lt _ _)).and
          ((IsSigma1b0.mem _ _).and (IsSigma1b0.mem _ _)))
        (IsSigma1b0.eq _ _))))
  · exact IsSigma1b0.bAllNum _ (IsSigma1b0.bAllNum _ (IsSigma1b0.bAllNum _
      (IsSigma1b0.imp
        ((IsSigma1b0.lt _ _).and ((IsSigma1b0.mem _ _).and (IsSigma1b0.mem _ _)))
        (IsSigma1b0.eq _ _))))

theorem isSigma1b0_phpFormula : IsSigma1b0 phpFormula :=
  isSigma1b0_negPhpFormula.not

theorem isSigmaTilde1b1_phiPHP : IsSigmaTilde1b1 phiPHP :=
  ⟨1, negPhpFormula, isSigma1b0_negPhpFormula, rfl⟩

/-- Semantic characterization of `negPhpFormula` in any structure `M`. -/
theorem realize_negPhpFormula {N : Type*} {S : Type*} (M : TwoSortedStruct N S)
    (x : N) (R : S) :
    negPhpFormula.Realize M ![x] ![R] ↔
      M.le M.one x ∧
      (∀ i, (M.le i x ∧ i ≠ x) →
        ∃ j, (M.le j x ∧ j ≠ x) ∧
          (M.le (M.add j M.one) x ∧ M.add j M.one ≠ x) ∧ M.mem (pairVal M i j) R) ∧
      (∀ i, (M.le i x ∧ i ≠ x) → ∀ j₁, (M.le j₁ x ∧ j₁ ≠ x) → ∀ j₂, (M.le j₂ x ∧ j₂ ≠ x) →
        (M.le (M.add j₁ M.one) x ∧ M.add j₁ M.one ≠ x) →
        (M.le (M.add j₂ M.one) x ∧ M.add j₂ M.one ≠ x) →
        M.mem (pairVal M i j₁) R → M.mem (pairVal M i j₂) R → j₁ = j₂) ∧
      (∀ i₁, (M.le i₁ x ∧ i₁ ≠ x) → ∀ i₂, (M.le i₂ x ∧ i₂ ≠ x) → ∀ j, (M.le j x ∧ j ≠ x) →
        (M.le (M.add j M.one) x ∧ M.add j M.one ≠ x) →
        M.mem (pairVal M i₁ j) R → M.mem (pairVal M i₂ j) R → i₁ = i₂) := by
  simp only [negPhpFormula, Formula.realize_and, Formula.realize_bAllNum, Formula.realize_bExNum,
    Formula.realize_lt, Formula.realize_le, Formula.realize_mem, Formula.realize_imp,
    Formula.realize_eq, BATerm.eval_var, BATerm.eval_one, BATerm.eval_add, Fin.cons_zero,
    fin_cons_one, fin_cons_two, fin_cons_three, Matrix.cons_val_zero, pairVal_eq_eval, and_imp]

/-- Semantic characterization of `phiPHP` in any structure `M`. -/
theorem realize_phiPHP {N : Type*} {S : Type*} (M : TwoSortedStruct N S) (x : N) :
    phiPHP.Realize M ![x] Fin.elim0 ↔ ∃ R : S, negPhpFormula.Realize M ![x] ![R] := by
  rw [phiPHP, Formula.realize_exSet]
  refine exists_congr fun R => ?_
  have hvec : Fin.cons R Fin.elim0 = ![R] := by ext i; fin_cases i; rfl
  rw [hvec]

/-- In the standard model $\mathbb{N}$, $\exists Y\,\neg\mathrm{PHP}(x, Y)$ is false for every
$x$. -/
theorem stdModel_not_phiPHP (x : ℕ) : ¬ phiPHP.Realize StdModel ![x] Fin.elim0 := by
  rw [phiPHP, Formula.realize_exSet]
  rintro ⟨R, hR⟩
  have hR' : negPhpFormula.Realize StdModel ![x] ![R] := by
    convert hR using 1; ext i; fin_cases i; rfl
  rw [realize_negPhpFormula] at hR'
  rcases hR' with ⟨hx, htot, _, hinj⟩
  have hx1 : 1 ≤ x := hx
  have hf : ∀ i : Fin x, ∃ j : Fin (x - 1), cantorPair i.1 j.1 ∈ R.1 := by
    intro i
    obtain ⟨j, _, hj, hmem⟩ := htot i.1 ⟨le_of_lt i.2, Nat.ne_of_lt i.2⟩
    have hjlt : j < x - 1 := by
      have : j + 1 < x := Nat.lt_of_le_of_ne hj.1 hj.2
      omega
    exact ⟨⟨j, hjlt⟩, hmem⟩
  choose f hf using hf
  have hfinj : Function.Injective f := by
    intro i₁ i₂ heq
    have h1 := hf i₁
    have h2 := hf i₂
    rw [heq] at h1
    have hf2 : (f i₂).1 < x - 1 := (f i₂).2
    have hi : i₁.1 = i₂.1 := hinj i₁.1 ⟨le_of_lt i₁.2, Nat.ne_of_lt i₁.2⟩
      i₂.1 ⟨le_of_lt i₂.2, Nat.ne_of_lt i₂.2⟩ (f i₂).1
      ⟨by change (f i₂).1 ≤ x; omega, by omega⟩
      ⟨by change (f i₂).1 + 1 ≤ x; omega, by change (f i₂).1 + 1 ≠ x; omega⟩ h1 h2
    exact Fin.ext hi
  have hcard := Fintype.card_le_of_injective f hfinj
  simp only [Fintype.card_fin] at hcard
  omega

/-- In any model of `V02`, `¬ phiPHP(0)`. -/
theorem v02_not_phiPHP_zero {N S : Type*} (M : TwoSortedStruct N S) (hM : M.Models V02) :
    ¬ phiPHP.Realize M ![M.zero] Fin.elim0 := by
  have hB : M.Models BASIC := fun σ hσ => hM σ (Or.inl (Or.inl hσ))
  rw [phiPHP, Formula.realize_exSet]
  rintro ⟨R, hR⟩
  have hR' : negPhpFormula.Realize M ![M.zero] ![R] := by
    convert hR using 1; ext i; fin_cases i; rfl
  rw [realize_negPhpFormula] at hR'
  have h10 : M.le M.one M.zero := hR'.1
  have h01 : M.le M.zero M.one := basic_zero_le M hB M.one
  have heq : M.one = M.zero := basic_le_antisymm M hB h10 h01
  have hne : M.add M.zero M.one ≠ M.zero := basic_add_one_ne_zero M hB M.zero
  rw [basic_add_comm M hB M.zero M.one, basic_add_zero M hB M.one] at hne
  exact hne heq

/-- In any model of $V^0_2$, failing $\mathrm{PHP}$ at $x + 1$ implies failing $\mathrm{PHP}$ at $x$
(Thapen 2025, proof of Proposition 2.1: swapping at most two pigeons via $\Sigma^{1,b}_0$-CA). -/
theorem v02_phiPHP_step_down {N S : Type*} (M : TwoSortedStruct N S) (hM : M.Models V02) (x : N) :
    phiPHP.Realize M ![M.add x M.one] Fin.elim0 → phiPHP.Realize M ![x] Fin.elim0 := by
  have hB : M.Models BASIC := fun σ hσ => hM σ (Or.inl (Or.inl hσ))
  rw [phiPHP, Formula.realize_exSet, Formula.realize_exSet]
  rintro ⟨Y', hY'⟩
  have hY'' : negPhpFormula.Realize M ![M.add x M.one] ![Y'] := by
    convert hY' using 1; ext i; fin_cases i; rfl
  rw [realize_negPhpFormula] at hY''
  rcases hY'' with ⟨_, htot', hsv', hinj'⟩
  have hxne0 : x ≠ M.zero := by
    intro hx0
    have h0lt : M.le M.zero (M.add M.zero M.one) ∧ M.zero ≠ M.add M.zero M.one :=
      basic_lt_add_one M hB M.zero
    rw [hx0] at htot'
    obtain ⟨j, _, hj, _⟩ := htot' M.zero h0lt
    have hadd1 : M.add M.zero M.one = M.one := by
      rw [basic_add_comm M hB, basic_add_zero M hB]
    rw [hadd1] at hj
    have h1 : M.le (M.add j M.one) M.zero := by
      have := (basic_le_add_one_iff M hB (M.add j M.one) M.zero).mp
        (by rw [hadd1]; exact hj.1)
      rcases this with hle | heq
      · exact hle
      · rw [hadd1] at heq; exact False.elim (hj.2 heq)
    have hjeq0 : j = M.zero :=
      basic_le_antisymm M hB (basic_le_trans M hB (basic_le_add_right M hB j M.one) h1)
        (basic_zero_le M hB j)
    subst hjeq0
    rw [hadd1] at hj
    exact hj.2 rfl
  obtain ⟨m, hm_lt, hm_eq⟩ : ∃ m, (M.le m x ∧ m ≠ x) ∧ M.add m M.one = x := by
    rcases basic_zero_or_succ M hB x with h0 | hsucc
    · exact False.elim (hxne0 h0)
    · exact hsucc
  -- Define Y by Σ^{1,b}_0-CA:
  -- u ∈ Y ↔ ∃ i < x, ∃ j < m, u = pair(i, j) ∧
  --   ((⟨i, m⟩ ∈ Y' ∧ ⟨x, j⟩ ∈ Y') ∨ (¬ ⟨i, m⟩ ∈ Y' ∧ ⟨i, j⟩ ∈ Y'))
  let caForm : Formula 3 1 :=
    Formula.bExNum (BATerm.var 1)
      (Formula.bExNum (BATerm.var 3)
        (Formula.and
          (Formula.eq (BATerm.var 2) (BATerm.pair (BATerm.var 1) (BATerm.var 0)))
          (Formula.or
            (Formula.and
              (Formula.mem (BATerm.pair (BATerm.var 1) (BATerm.var 4)) 0)
              (Formula.mem (BATerm.pair (BATerm.var 3) (BATerm.var 0)) 0))
            (Formula.and
              (Formula.mem (BATerm.pair (BATerm.var 1) (BATerm.var 4)) 0).not
              (Formula.mem (BATerm.pair (BATerm.var 1) (BATerm.var 0)) 0)))))
  have hca_sig : IsSigma1b0 caForm :=
    IsSigma1b0.bExNum _ (IsSigma1b0.bExNum _
      ((IsSigma1b0.eq _ _).and
        (((IsSigma1b0.mem _ _).and (IsSigma1b0.mem _ _)).or
          ((IsSigma1b0.mem _ _).not.and (IsSigma1b0.mem _ _)))))
  have hCA := hM (CAAxiom caForm) (Or.inr ⟨2, 1, caForm, hca_sig, rfl⟩)
  rw [realize_caAxiom] at hCA
  let B := M.add (M.add (M.mul (M.add x m) (M.add (M.add x m) M.one)) m) M.one
  obtain ⟨Y, hY⟩ := hCA ![x, m] ![Y'] B
  have hY_pair : ∀ i j, (M.le i x ∧ i ≠ x) → (M.le j m ∧ j ≠ m) →
      (M.mem (pairVal M i j) Y ↔
        (M.mem (pairVal M i m) Y' ∧ M.mem (pairVal M x j) Y') ∨
        (¬ M.mem (pairVal M i m) Y' ∧ M.mem (pairVal M i j) Y')) := by
    intro i j hi hj
    have hltB : M.le (pairVal M i j) B ∧ pairVal M i j ≠ B :=
      (basic_lt_add_one_iff M hB _ _).mpr (basic_pairVal_le M hB hi.1 hj.1)
    rw [hY _ hltB]
    simp only [caForm, Formula.realize_bExNum, Formula.realize_and, Formula.realize_or,
      Formula.realize_not, Formula.realize_eq, Formula.realize_mem, BATerm.eval_var,
      Fin.cons_zero, fin_cons_one, fin_cons_two, fin_cons_three, fin_cons_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, pairVal_eq_eval]
    constructor
    · rintro ⟨i', _, j', _, heq, hbody⟩
      have ⟨hii, hjj⟩ := basic_pair_inj M hB heq
      subst hii; subst hjj; exact hbody
    · intro hbody
      exact ⟨i, hi, j, hj, rfl, hbody⟩
  have hlt_x1 : ∀ a, (M.le a x ∧ a ≠ x) →
      M.le a (M.add x M.one) ∧ a ≠ M.add x M.one := fun a ha =>
    (basic_lt_add_one_iff M hB a x).mpr ha.1
  have hlt_x_x1 : M.le x (M.add x M.one) ∧ x ≠ M.add x M.one := basic_lt_add_one M hB x
  have hm_lt_x1 : M.le m (M.add x M.one) ∧ m ≠ M.add x M.one := hlt_x1 m hm_lt
  have hm1_lt_x1 : M.le (M.add m M.one) (M.add x M.one) ∧ M.add m M.one ≠ M.add x M.one := by
    rw [hm_eq]; exact hlt_x_x1
  have hj_lt_m_iff : ∀ j, (M.le (M.add j M.one) x ∧ M.add j M.one ≠ x) ↔ (M.le j m ∧ j ≠ m) := by
    intro j
    rw [← hm_eq]
    constructor
    · intro h
      have h1 : M.le j m := (basic_add_le_add_right_iff M hB j m M.one).mpr h.1
      exact ⟨h1, fun heq => h.2 (heq ▸ rfl)⟩
    · intro h
      exact ⟨(basic_add_le_add_right_iff M hB j m M.one).mp h.1,
        fun heq => h.2 (basic_add_right_cancel M hB heq)⟩
  -- Image of pigeon x under Y'
  obtain ⟨hx_j, hx_j_lt, hx_j1_lt, hx_mem⟩ := htot' x hlt_x_x1
  refine ⟨Y, ?_⟩
  have hgoal : negPhpFormula.Realize M ![x] ![Y] := by
    rw [realize_negPhpFormula]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← hm_eq, basic_add_comm M hB m M.one]
      exact basic_le_add_right M hB M.one m
    · -- Totality on [0, x)
      intro i hi
      by_cases him : M.mem (pairVal M i m) Y'
      · have hxjne : hx_j ≠ m := by
          intro heq
          subst heq
          exact hi.2 (hinj' i (hlt_x1 i hi) x hlt_x_x1 hx_j hm_lt_x1 hm1_lt_x1 him hx_mem)
        have hxj_le_m : M.le hx_j m := by
          have := (basic_lt_add_one_iff M hB (M.add hx_j M.one) x).mp hx_j1_lt
          rw [← hm_eq] at this
          exact (basic_add_le_add_right_iff M hB hx_j m M.one).mpr this
        have hxj_lt_m : M.le hx_j m ∧ hx_j ≠ m := ⟨hxj_le_m, hxjne⟩
        refine ⟨hx_j, basic_lt_of_lt_of_le M hB hxj_lt_m hm_lt.1,
          (hj_lt_m_iff hx_j).mpr hxj_lt_m, ?_⟩
        rw [hY_pair i hx_j hi hxj_lt_m]
        exact Or.inl ⟨him, hx_mem⟩
      · obtain ⟨j, hj_lt, hj1_lt, hj_mem⟩ := htot' i (hlt_x1 i hi)
        have hj_le_m : M.le j m := by
          have := (basic_lt_add_one_iff M hB (M.add j M.one) x).mp hj1_lt
          rw [← hm_eq] at this
          exact (basic_add_le_add_right_iff M hB j m M.one).mpr this
        have hjne : j ≠ m := fun heq => him (heq ▸ hj_mem)
        have hj_lt_m : M.le j m ∧ j ≠ m := ⟨hj_le_m, hjne⟩
        refine ⟨j, basic_lt_of_lt_of_le M hB hj_lt_m hm_lt.1, (hj_lt_m_iff j).mpr hj_lt_m, ?_⟩
        rw [hY_pair i j hi hj_lt_m]
        exact Or.inr ⟨him, hj_mem⟩
    · -- Single-valuedness on [0, x) × [0, m)
      intro i hi j₁ hj₁ j₂ hj₂ hj₁' hj₂' h1 h2
      have hjm1 := (hj_lt_m_iff j₁).mp hj₁'
      have hjm2 := (hj_lt_m_iff j₂).mp hj₂'
      rw [hY_pair i j₁ hi hjm1] at h1
      rw [hY_pair i j₂ hi hjm2] at h2
      rcases h1 with ⟨him, hxj1⟩ | ⟨hnim, hij1⟩
      · rcases h2 with ⟨_, hxj2⟩ | ⟨hnim, _⟩
        · exact hsv' x hlt_x_x1 j₁ (hlt_x1 j₁ hj₁) j₂ (hlt_x1 j₂ hj₂)
            (hlt_x1 _ hj₁') (hlt_x1 _ hj₂') hxj1 hxj2
        · exact False.elim (hnim him)
      · rcases h2 with ⟨him, _⟩ | ⟨_, hij2⟩
        · exact False.elim (hnim him)
        · exact hsv' i (hlt_x1 i hi) j₁ (hlt_x1 j₁ hj₁) j₂ (hlt_x1 j₂ hj₂)
            (hlt_x1 _ hj₁') (hlt_x1 _ hj₂') hij1 hij2
    · -- Injectivity on [0, x) × [0, m)
      intro i₁ hi₁ i₂ hi₂ j hj hj' h1 h2
      have hjm := (hj_lt_m_iff j).mp hj'
      rw [hY_pair i₁ j hi₁ hjm] at h1
      rw [hY_pair i₂ j hi₂ hjm] at h2
      rcases h1 with ⟨h1m, hxj⟩ | ⟨_, h1j⟩
      · rcases h2 with ⟨h2m, _⟩ | ⟨_, h2j⟩
        · exact hinj' i₁ (hlt_x1 i₁ hi₁) i₂ (hlt_x1 i₂ hi₂) m hm_lt_x1 hm1_lt_x1 h1m h2m
        · exact False.elim (hi₂.2 (hinj' i₂ (hlt_x1 i₂ hi₂) x hlt_x_x1 j
            (hlt_x1 j hj) (hlt_x1 _ hj') h2j hxj))
      · rcases h2 with ⟨_, hxj⟩ | ⟨_, h2j⟩
        · exact False.elim (hi₁.2 (hinj' i₁ (hlt_x1 i₁ hi₁) x hlt_x_x1 j
            (hlt_x1 j hj) (hlt_x1 _ hj') h1j hxj))
        · exact hinj' i₁ (hlt_x1 i₁ hi₁) i₂ (hlt_x1 i₂ hi₂) j (hlt_x1 j hj) (hlt_x1 _ hj') h1j h2j
  convert hgoal using 1; ext i; fin_cases i; rfl

end Papers.arxiv_2504_03320
