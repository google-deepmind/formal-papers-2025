module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anup Kushwaha, Indibar Debnath, Om Prakash,
   Patrick Solé, "Classification of LCD and self-dual codes over a finite non-unital local
   ring", arXiv:2501.03016 (v3), https://arxiv.org/abs/2501.03016. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The Finite Noncommutative Non-Unital Local Ring $E_p$

This module formalizes the noncommutative non-unital ring $E_p$ of order $p^2$ (for a prime $p$)
with presentation
$$E_p = \langle r, s \mid p r = p s = 0,\; r^2 = r,\; s^2 = s,\; r s = r,\; s r = s \rangle,$$
its $t$-adic decomposition $e = u r + v t$ where $t = r + (p - 1) s$, its reduction map
$\alpha : E_p \to \mathbb{F}_p$, its unique maximal ideal $I = \mathbb{F}_p t$, and its faithful
representation as $2 \times 2$ matrices over $\mathbb{F}_p$.

## Main declarations

- `Ep`: carrier type of the ring $E_p$, equipped with `AddCommGroup`, `NonUnitalRing`,
  `Module (ZMod p)`, `Fintype`, and `DecidableEq`.
- `rEp`, `sEp`, `tEp`: canonical generators $r, s$ and radical generator $t = r + (p - 1) s$.
- `alpha`, `beta`: $t$-adic coordinate maps with `tAdic_decomp` and `mul_eq_alpha_smul`.
- `toMatrix2`: injective non-unital ring homomorphism from $E_p$ into $2 \times 2$ matrices over
  $\mathbb{F}_p$.
- `MemMaxIdeal`: characterization of the unique maximal ideal
  $I = \{ m t \mid m \in \mathbb{F}_p \}$ and right zero divisors of $E_p$.

## Source correspondence

- Section 2
  (`Classification_of_LCD_and_self-dual_codes_over_a_finite_non-unital_local_ring.tex`,
  lines 90–117): presentation of $E_p$, matrix realization, $t$-adic decomposition, unique
  maximal ideal $I$, and reduction modulo $I$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_03016

/-- Element $u r + v s$ of the finite noncommutative non-unital local ring $E_p$ of order $p^2$,
represented by its coordinates $(u, v) \in \mathbb{F}_p \times \mathbb{F}_p$ in the basis
$(r, s)$. -/
@[ext]
structure Ep (p : ℕ) where
  /-- Coefficient of the generator $r$. -/
  fst : ZMod p
  /-- Coefficient of the generator $s$. -/
  snd : ZMod p
  deriving DecidableEq

namespace Ep

section AlgebraicStructure

variable {p : ℕ}

instance : Zero (Ep p) where
  zero := ⟨0, 0⟩

instance : Add (Ep p) where
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩

instance : Neg (Ep p) where
  neg x := ⟨-x.fst, -x.snd⟩

instance : Sub (Ep p) where
  sub x y := ⟨x.fst - y.fst, x.snd - y.snd⟩

instance : SMul ℕ (Ep p) where
  smul n x := ⟨n • x.fst, n • x.snd⟩

instance : SMul ℤ (Ep p) where
  smul n x := ⟨n • x.fst, n • x.snd⟩

instance : SMul (ZMod p) (Ep p) where
  smul c x := ⟨c * x.fst, c * x.snd⟩

instance : Mul (Ep p) where
  mul x y := ⟨x.fst * (y.fst + y.snd), x.snd * (y.fst + y.snd)⟩

@[simp] theorem zero_fst : (0 : Ep p).fst = 0 := rfl
@[simp] theorem zero_snd : (0 : Ep p).snd = 0 := rfl
@[simp] theorem add_fst (x y : Ep p) : (x + y).fst = x.fst + y.fst := rfl
@[simp] theorem add_snd (x y : Ep p) : (x + y).snd = x.snd + y.snd := rfl
@[simp] theorem neg_fst (x : Ep p) : (-x).fst = -x.fst := rfl
@[simp] theorem neg_snd (x : Ep p) : (-x).snd = -x.snd := rfl
@[simp] theorem sub_fst (x y : Ep p) : (x - y).fst = x.fst - y.fst := rfl
@[simp] theorem sub_snd (x y : Ep p) : (x - y).snd = x.snd - y.snd := rfl
@[simp] theorem nsmul_fst (n : ℕ) (x : Ep p) : (n • x).fst = n • x.fst := rfl
@[simp] theorem nsmul_snd (n : ℕ) (x : Ep p) : (n • x).snd = n • x.snd := rfl
@[simp] theorem zsmul_fst (n : ℤ) (x : Ep p) : (n • x).fst = n • x.fst := rfl
@[simp] theorem zsmul_snd (n : ℤ) (x : Ep p) : (n • x).snd = n • x.snd := rfl
@[simp] theorem smul_fst (c : ZMod p) (x : Ep p) : (c • x).fst = c * x.fst := rfl
@[simp] theorem smul_snd (c : ZMod p) (x : Ep p) : (c • x).snd = c * x.snd := rfl
@[simp] theorem mul_fst (x y : Ep p) : (x * y).fst = x.fst * (y.fst + y.snd) := rfl
@[simp] theorem mul_snd (x y : Ep p) : (x * y).snd = x.snd * (y.fst + y.snd) := rfl

instance : AddCommGroup (Ep p) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul n x := n • x
  nsmul_zero x := by ext <;> simp
  nsmul_succ n x := by
    ext <;> simp only [nsmul_fst, nsmul_snd, add_fst, add_snd, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one] <;> ring
  neg_add_cancel a := by ext <;> simp
  zsmul n x := n • x
  zsmul_zero' x := by ext <;> simp
  zsmul_succ' n x := by
    ext <;> simp only [zsmul_fst, zsmul_snd, add_fst, add_snd, zsmul_eq_mul, Nat.succ_eq_add_one,
      Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_natCast, Int.cast_one] <;> ring
  zsmul_neg' n x := by
    ext <;> simp only [zsmul_fst, zsmul_snd, neg_fst, neg_snd, zsmul_eq_mul, Nat.succ_eq_add_one,
      Int.cast_negSucc, Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_natCast,
      Int.cast_one] <;> ring
  add_comm a b := by ext <;> simp [add_comm]
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]

instance : NonUnitalRing (Ep p) where
  left_distrib a b c := by ext <;> simp only [mul_fst, mul_snd, add_fst, add_snd] <;> ring
  right_distrib a b c := by ext <;> simp only [mul_fst, mul_snd, add_fst, add_snd] <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp only [mul_fst, mul_snd] <;> ring

instance : Module (ZMod p) (Ep p) where
  one_smul x := by ext <;> simp
  mul_smul c d x := by ext <;> simp [mul_assoc]
  smul_zero c := by ext <;> simp
  smul_add c x y := by ext <;> simp [mul_add]
  add_smul c d x := by ext <;> simp [add_mul]
  zero_smul x := by ext <;> simp

instance : SMulCommClass (ZMod p) (Ep p) (Ep p) where
  smul_comm c x y := by ext <;> simp <;> ring

instance : IsScalarTower (ZMod p) (Ep p) (Ep p) where
  smul_assoc c x y := by ext <;> simp <;> ring

/-- Equivalence between $E_p$ and $\mathbb{F}_p \times \mathbb{F}_p$. -/
def equivProd (p : ℕ) : Ep p ≃ ZMod p × ZMod p where
  toFun x := (x.fst, x.snd)
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [NeZero p] : Fintype (Ep p) :=
  Fintype.ofEquiv (ZMod p × ZMod p) (equivProd p).symm

/-- The ring $E_p$ has cardinality $p^2$. -/
theorem card_eq [NeZero p] : Fintype.card (Ep p) = p ^ 2 := by
  rw [Fintype.card_congr (equivProd p), Fintype.card_prod, ZMod.card, sq]

end AlgebraicStructure

section GeneratorsAndRelations

variable (p : ℕ)

/-- First canonical generator $r \in E_p$. -/
@[expose] def rEp : Ep p := ⟨1, 0⟩

/-- Second canonical generator $s \in E_p$. -/
@[expose] def sEp : Ep p := ⟨0, 1⟩

/-- Radical generator $t = r + (p - 1) s \in E_p$. -/
@[expose] def tEp : Ep p := rEp p + (p - 1) • sEp p

variable {p}

@[simp] theorem rEp_fst : (rEp p).fst = 1 := rfl
@[simp] theorem rEp_snd : (rEp p).snd = 0 := rfl
@[simp] theorem sEp_fst : (sEp p).fst = 0 := rfl
@[simp] theorem sEp_snd : (sEp p).snd = 1 := rfl

@[simp] theorem tEp_fst : (tEp p).fst = 1 := by
  simp [tEp]

@[simp] theorem tEp_snd [NeZero p] : (tEp p).snd = -1 := by
  have hp : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)
  simp only [tEp, add_snd, rEp_snd, nsmul_snd, sEp_snd, zero_add, nsmul_eq_mul, mul_one]
  rw [Nat.cast_sub hp, ZMod.natCast_self]
  ring

/-- Additive torsion relation $p r = 0$ in $E_p$. -/
@[simp] theorem nsmul_char_rEp : p • rEp p = 0 := by
  ext <;> simp

/-- Additive torsion relation $p s = 0$ in $E_p$. -/
@[simp] theorem nsmul_char_sEp : p • sEp p = 0 := by
  ext <;> simp

/-- Presentation relation $r^2 = r$. -/
theorem rEp_mul_rEp : rEp p * rEp p = rEp p := by
  ext <;> simp

/-- Presentation relation $s^2 = s$. -/
theorem sEp_mul_sEp : sEp p * sEp p = sEp p := by
  ext <;> simp

/-- Presentation relation $r s = r$. -/
theorem rEp_mul_sEp : rEp p * sEp p = rEp p := by
  ext <;> simp

/-- Presentation relation $s r = s$. -/
theorem sEp_mul_rEp : sEp p * rEp p = sEp p := by
  ext <;> simp

/-- Right multiplication by $r$ acts as the identity on $E_p$. -/
@[simp] theorem mul_rEp (e : Ep p) : e * rEp p = e := by
  rcases e with ⟨a, b⟩; ext <;> simp

/-- Right multiplication by $s$ acts as the identity on $E_p$. -/
@[simp] theorem mul_sEp (e : Ep p) : e * sEp p = e := by
  rcases e with ⟨a, b⟩; ext <;> simp

/-- Right multiplication by $t$ annihilates every element of $E_p$. -/
@[simp] theorem mul_tEp [NeZero p] (e : Ep p) : e * tEp p = 0 := by
  rcases e with ⟨a, b⟩; ext <;> simp

/-- Left multiplication relation $t r = t$. -/
theorem tEp_mul_rEp : tEp p * rEp p = tEp p := mul_rEp (tEp p)

/-- Left multiplication relation $t s = t$. -/
theorem tEp_mul_sEp : tEp p * sEp p = tEp p := mul_sEp (tEp p)

/-- Nilpotency relation $t^2 = 0$. -/
theorem tEp_mul_tEp [NeZero p] : tEp p * tEp p = 0 := mul_tEp (tEp p)

/-- Every element $e \in E_p$ decomposes as
$e = e.\mathrm{fst} \cdot r + e.\mathrm{snd} \cdot s$. -/
theorem basis_rs_decomp (e : Ep p) : e = e.fst • rEp p + e.snd • sEp p := by
  rcases e with ⟨a, b⟩; ext <;> simp

/-- For prime $p$, $E_p$ is noncommutative ($r s \neq s r$). -/
theorem rEp_mul_sEp_ne_sEp_mul_rEp [Fact p.Prime] :
    rEp p * sEp p ≠ sEp p * rEp p := by
  rw [rEp_mul_sEp, sEp_mul_rEp]
  intro h
  have h1 : (1 : ZMod p) = 0 := congrArg Ep.fst h
  exact one_ne_zero h1

/-- For prime $p$, $E_p$ has no multiplicative identity element. -/
theorem no_multiplicative_identity [Fact p.Prime] :
    ¬ ∃ one : Ep p, ∀ e : Ep p, one * e = e ∧ e * one = e := by
  rintro ⟨one, hone⟩
  have h1 : one * rEp p = rEp p := (hone (rEp p)).1
  have h2 : one * sEp p = sEp p := (hone (sEp p)).1
  rw [mul_rEp] at h1
  rw [mul_sEp] at h2
  have hrs : rEp p = sEp p := h1.symm.trans h2
  have h01 : (1 : ZMod p) = 0 := congrArg Ep.fst hrs
  exact one_ne_zero h01

end GeneratorsAndRelations

section MatrixRepresentation

/-- Faithful $2 \times 2$ matrix representation of $E_p$ over $\mathbb{F}_p$ sending
$r \mapsto \begin{pmatrix} 0 & 0 \\ 0 & 1 \end{pmatrix}$ and
$s \mapsto \begin{pmatrix} 0 & 1 \\ 0 & 1 \end{pmatrix}$. -/
def toMatrix2 (p : ℕ) : Ep p →ₙ+* Matrix (Fin 2) (Fin 2) (ZMod p) where
  toFun e := Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => e.snd
    | 1, 0 => 0
    | 1, 1 => e.fst + e.snd
  map_zero' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [add_add_add_comm]
  map_mul' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ]; ring

/-- Injectivity of the $2 \times 2$ matrix realization of $E_p$. -/
theorem toMatrix2_injective {p : ℕ} : Function.Injective (toMatrix2 p) := by
  intro x y h
  have h01 : x.snd = y.snd := congrFun (congrFun h 0) 1
  have h11 : x.fst + x.snd = y.fst + y.snd := congrFun (congrFun h 1) 1
  ext
  · exact add_right_cancel (h11.trans (by rw [h01]))
  · exact h01

end MatrixRepresentation

section TAdicAndReduction

variable {p : ℕ}

/-- Reduction homomorphism $\alpha : E_p \to \mathbb{F}_p$ modulo the maximal ideal $I$,
sending $u r + v t \mapsto u$. -/
@[expose] def alpha (p : ℕ) : Ep p →ₙ+* ZMod p where
  toFun e := e.fst + e.snd
  map_zero' := by simp
  map_add' x y := by simp only [add_fst, add_snd]; ring
  map_mul' x y := by simp only [mul_fst, mul_snd]; ring

/-- Coefficient of $t$ in the $t$-adic decomposition $e = \alpha(e) r + \beta(e) t$. -/
@[expose] def beta (p : ℕ) : Ep p →ₗ[ZMod p] ZMod p where
  toFun e := -e.snd
  map_add' x y := by simp only [add_snd]; ring
  map_smul' c x := by simp only [smul_snd, RingHom.id_apply]; ring

theorem alpha_def (e : Ep p) : alpha p e = e.fst + e.snd := rfl

theorem beta_def (e : Ep p) : beta p e = -e.snd := rfl

@[simp] theorem alpha_rEp : alpha p (rEp p) = 1 := by simp [alpha_def]
@[simp] theorem alpha_sEp : alpha p (sEp p) = 1 := by simp [alpha_def]
@[simp] theorem beta_rEp : beta p (rEp p) = 0 := by simp [beta_def]
@[simp] theorem beta_sEp : beta p (sEp p) = -1 := by simp [beta_def]

@[simp] theorem alpha_smul (c : ZMod p) (e : Ep p) : alpha p (c • e) = c * alpha p e := by
  simp only [alpha_def, smul_fst, smul_snd]
  ring

/-- Left and right multiplication formula $w \cdot z = \alpha(z) \cdot w$ in $E_p$. -/
theorem mul_eq_alpha_smul (w z : Ep p) : w * z = alpha p z • w := by
  ext <;> simp [alpha_def, mul_comm]

/-- Left multiplication of $r$ by $e \in E_p$ gives $e \cdot r = e$, while
$(u r) \cdot e = (u \alpha(e)) r$. -/
@[simp] theorem smul_rEp_mul (u : ZMod p) (e : Ep p) :
    (u • rEp p) * e = (u * alpha p e) • rEp p := by
  rw [mul_eq_alpha_smul _ e, smul_comm, ← mul_smul, mul_comm]

/-- Right multiplication by $u r$ agrees with scalar multiplication by $u \in \mathbb{F}_p$. -/
@[simp] theorem mul_smul_rEp (e : Ep p) (u : ZMod p) :
    e * (u • rEp p) = u • e := by
  rw [mul_eq_alpha_smul e, alpha_smul, alpha_rEp, mul_one]

/-- Left multiplication by $t$ scales $t$ by $\alpha(e)$. -/
@[simp] theorem tEp_mul (e : Ep p) : tEp p * e = alpha p e • tEp p :=
  mul_eq_alpha_smul (tEp p) e

variable [NeZero p]

@[simp] theorem alpha_tEp : alpha p (tEp p) = 0 := by simp [alpha_def]
@[simp] theorem beta_tEp : beta p (tEp p) = 1 := by simp [beta_def]

/-- Canonical $t$-adic decomposition $e = \alpha(e) r + \beta(e) t$ of every element of $E_p$. -/
theorem tAdic_decomp (e : Ep p) : e = alpha p e • rEp p + beta p e • tEp p := by
  rcases e with ⟨a, b⟩; ext <;> simp [alpha_def, beta_def]

/-- Uniqueness of the $t$-adic decomposition $e = u r + v t$. -/
theorem tAdic_unique {u₁ u₂ v₁ v₂ : ZMod p}
    (h : u₁ • rEp p + v₁ • tEp p = u₂ • rEp p + v₂ • tEp p) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have h1 := congrArg (alpha p) h
  have h2 := congrArg (beta p) h
  simp only [map_add, alpha_smul, alpha_rEp, alpha_tEp, mul_one, mul_zero, add_zero] at h1
  simp only [map_add, map_smul, beta_rEp, beta_tEp, smul_eq_mul, mul_zero, mul_one,
    zero_add] at h2
  exact ⟨h1, h2⟩

/-- Membership in the unique maximal ideal $I = \{ m t \mid m \in \mathbb{F}_p \}$ is equivalent
to vanishing of $\alpha$. -/
def MemMaxIdeal (e : Ep p) : Prop :=
  ∃ m : ZMod p, e = m • tEp p

theorem memMaxIdeal_iff (e : Ep p) : MemMaxIdeal e ↔ alpha p e = 0 := by
  constructor
  · rintro ⟨m, rfl⟩
    simp
  · intro h
    refine ⟨beta p e, ?_⟩
    conv_lhs => rw [tAdic_decomp e]
    simp [h]

end TAdicAndReduction

section PrimeIdealProperties

variable {p : ℕ} [Fact p.Prime]

/-- Characterization of right zero divisors in $E_p$: $z$ annihilates some nonzero element on the
right if and only if $\alpha(z) = 0$ (equivalently $z \in I$). -/
theorem exists_ne_zero_mul_eq_zero_iff (z : Ep p) :
    (∃ w : Ep p, w ≠ 0 ∧ w * z = 0) ↔ alpha p z = 0 := by
  constructor
  · rintro ⟨w, hw, hwz⟩
    rw [mul_eq_alpha_smul] at hwz
    by_contra hα
    have hinv : ((alpha p z)⁻¹ * alpha p z) • w = (alpha p z)⁻¹ • (0 : Ep p) := by
      rw [mul_smul, hwz]
    rw [inv_mul_cancel₀ hα, one_smul, smul_zero] at hinv
    exact hw hinv
  · intro hα
    refine ⟨tEp p, ?_, ?_⟩
    · intro ht
      have h1 : (1 : ZMod p) = 0 := by
        have := congrArg Ep.fst ht
        simp at this
      exact one_ne_zero h1
    · rw [mul_eq_alpha_smul, hα, zero_smul]

/-- Uniqueness of the maximal ideal $I = \{ m t \mid m \in \mathbb{F}_p \}$: every proper subset
$J \subsetneq E_p$ closed under left multiplication by $E_p$ is contained in $I$. -/
theorem subset_memMaxIdeal_of_proper_left_ideal {J : Set (Ep p)}
    (hmul : ∀ e : Ep p, ∀ x ∈ J, e * x ∈ J) (hproper : ∃ y : Ep p, y ∉ J) :
    ∀ x ∈ J, MemMaxIdeal x := by
  intro x hx
  rw [memMaxIdeal_iff]
  by_contra hα
  have hr : rEp p ∈ J := by
    have hmul' := hmul ((alpha p x)⁻¹ • rEp p) x hx
    rw [smul_rEp_mul, inv_mul_cancel₀ hα, one_smul] at hmul'
    exact hmul'
  rcases hproper with ⟨y, hy⟩
  apply hy
  have hyr := hmul y (rEp p) hr
  rwa [mul_rEp] at hyr

end PrimeIdealProperties

end Ep

end Papers.arxiv_2501_03016
