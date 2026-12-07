module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Runfeng Liu, Qi Wang, "On the
   cross-correlation properties of large-size families of Costas arrays", arXiv:2506.12559,
   https://arxiv.org/abs/2506.12559. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Runfeng Liu and Qi Wang,
"On the cross-correlation properties of large-size families of Costas arrays",
arXiv:2506.12559 (v2), https://arxiv.org/abs/2506.12559.
Original paper copyright (c) 2025 Runfeng Liu and Qi Wang, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Totient
public import Mathlib.GroupTheory.OrderOfElement
public import Papers.arxiv_2506_12559.CostasArrays

import Mathlib.Data.Int.GCD
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.IntegralDomain

/-!
# Exponential and Logarithmic Welch Families, Power Permutations, and Kelley–Owen Trinomial Bounds

This module formalizes the algebraic Costas array and power permutation constructions together
with the Kelley–Owen trinomial root bound from Section 2 (`arXiv:2506.12559v2`, `fca-rev.tex`):
* `IsPrimitiveElement`, `finEquivZModUnits`, `expWelchPerm`, `logWelchPerm`, `expWelchFamily`,
  `logWelchFamily`: primitive elements of $\mathbb{F}_p$, exponential and logarithmic Welch Costas
  arrays, and their $\phi(p - 1)$-element families $\mathcal{W}_p$ and $\mathcal{W}_p^l$.
* `powerPerm`, `powerPermFamily`, `card_powerPermFamily`: power permutations over $\mathbb{F}_p$
  and the $(\phi(p - 1) - 1)$-element family $\mathcal{P}_p$.
* `card_roots_trinomial_le_kelley_owen`, `card_roots_toFinset_trinomial_le_kelley_owen`,
  `card_roots_trinomial_le_of_gcd_eq_one`: Kelley–Owen upper bound on the number of roots of a
  trinomial $x^n + a x^s + b \in \mathbb{F}_p[x]$ with $a, b \ne 0$.

## Main declarations

* `Papers.«arxiv-2506.12559».IsPrimitiveElement`
* `Papers.«arxiv-2506.12559».finEquivZModUnits`
* `Papers.«arxiv-2506.12559».expWelchPerm`
* `Papers.«arxiv-2506.12559».isCostas_expWelchPerm`
* `Papers.«arxiv-2506.12559».logWelchPerm`
* `Papers.«arxiv-2506.12559».isCostas_logWelchPerm`
* `Papers.«arxiv-2506.12559».expWelchFamily`
* `Papers.«arxiv-2506.12559».card_expWelchFamily`
* `Papers.«arxiv-2506.12559».logWelchFamily`
* `Papers.«arxiv-2506.12559».card_logWelchFamily`
* `Papers.«arxiv-2506.12559».powerPerm`
* `Papers.«arxiv-2506.12559».powerPermFamily`
* `Papers.«arxiv-2506.12559».card_powerPermFamily`
* `Papers.«arxiv-2506.12559».card_roots_trinomial_le_kelley_owen`
* `Papers.«arxiv-2506.12559».card_roots_toFinset_trinomial_le_kelley_owen`
* `Papers.«arxiv-2506.12559».card_roots_trinomial_le_of_gcd_eq_one`

## Source correspondence

Section `\label{sec-pre}` of `fca-rev.tex` (`arXiv:2506.12559v2`):
* Construction 1 (`\label{const-exp-welch}`, lines 193–199): `IsPrimitiveElement`, `expWelchPerm`,
  `isCostas_expWelchPerm`.
* Construction 2 (`\label{const-log-welch}`, lines 201–205): `logWelchPerm`,
  `isCostas_logWelchPerm`.
* Construction 3 (`\label{const-wp}`, lines 221–227): `expWelchFamily`, `card_expWelchFamily`.
* Construction 4 (`\label{const-wpl}`, lines 229–235): `logWelchFamily`, `card_logWelchFamily`.
* Lemma 3 (`\label{lem-kelley}`, lines 253–260): `card_roots_trinomial_le_kelley_owen`,
  `card_roots_toFinset_trinomial_le_kelley_owen`, `card_roots_trinomial_le_of_gcd_eq_one`.
* Construction 5 (`\label{const-pp}`, lines 264–270): `powerPerm`, `powerPermFamily`,
  `card_powerPermFamily`.
-/

@[expose] public section

namespace Papers.arxiv_2506_12559

section PrimitiveAndEquiv

/-- An element `α : ZMod p` (for prime `p`) is a *primitive element* if its multiplicative order
equals `p - 1`. -/
def IsPrimitiveElement {p : ℕ} [Fact p.Prime] (α : ZMod p) : Prop :=
  orderOf α = p - 1

/-- Definitional equality unfolding `IsPrimitiveElement`. -/
theorem isPrimitiveElement_def {p : ℕ} [Fact p.Prime] (α : ZMod p) :
    IsPrimitiveElement α = (orderOf α = p - 1) :=
  rfl

/-- Logical characterization of `IsPrimitiveElement`. -/
@[simp, grind =]
theorem isPrimitiveElement_iff {p : ℕ} [Fact p.Prime] {α : ZMod p} :
    IsPrimitiveElement α ↔ orderOf α = p - 1 :=
  Iff.rfl

/-- Every primitive element of `ZMod p` (for prime `p`) is nonzero. -/
theorem IsPrimitiveElement.ne_zero {p : ℕ} [Fact p.Prime] {α : ZMod p}
    (hα : IsPrimitiveElement α) : α ≠ 0 := by
  intro h0
  rw [isPrimitiveElement_iff, h0, orderOf_zero (ZMod p)] at hα
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  omega

/-- For prime `p > 2`, every primitive element `α : ZMod p` satisfies `2 ≤ α.val`. -/
theorem IsPrimitiveElement.two_le_val {p : ℕ} [Fact p.Prime] {α : ZMod p}
    (hα : IsPrimitiveElement α) (hp : 2 < p) : 2 ≤ α.val := by
  have hne : α ≠ 0 := hα.ne_zero
  have hpos : 0 < α.val :=
    Nat.pos_of_ne_zero fun h0 ↦ hne (by rw [← ZMod.natCast_zmod_val α, h0, Nat.cast_zero])
  have hne1 : α.val ≠ 1 := by
    intro h1
    have hα1 : α = 1 := by
      rw [← ZMod.natCast_zmod_val α, h1, Nat.cast_one]
    rw [isPrimitiveElement_iff, hα1, orderOf_one] at hα
    omega
  omega

/-- Raising a primitive element `α : ZMod p` to an exponent `e` coprime to `p - 1` yields a
primitive element. -/
theorem IsPrimitiveElement.pow {p : ℕ} [Fact p.Prime] {α : ZMod p}
    (hα : IsPrimitiveElement α) {e : ℕ} (he : Nat.Coprime e (p - 1)) :
    IsPrimitiveElement (α ^ e) := by
  let u := Units.mk0 α hα.ne_zero
  have hu_ord : orderOf u = p - 1 := by
    rw [← orderOf_units, Units.val_mk0]
    exact hα
  rw [isPrimitiveElement_iff, show α ^ e = ((u ^ e : (ZMod p)ˣ) : ZMod p) by simp [u],
    orderOf_units, orderOf_pow, hu_ord, Nat.gcd_comm, he.gcd_eq_one, Nat.div_one]

/-- The number of primitive elements in `ZMod p` for prime `p > 2` is `Nat.totient (p - 1)`. -/
theorem card_filter_isPrimitiveElement (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    [DecidablePred (IsPrimitiveElement (p := p))] :
    ((Finset.univ : Finset (ZMod p)).filter IsPrimitiveElement).card = Nat.totient (p - 1) := by
  classical
  have hbij :
      ((Finset.univ : Finset (ZMod p)).filter IsPrimitiveElement).card =
        ((Finset.univ : Finset (ZMod p)ˣ).filter fun u ↦ orderOf u = p - 1).card := by
    refine Finset.card_bij'
      (fun α hα ↦ Units.mk0 α fun h0 ↦ by
        have h2 := (Finset.mem_filter.mp hα).2.two_le_val hp
        rw [h0, ZMod.val_zero] at h2
        omega)
      (fun u _ ↦ (u : ZMod p))
      (fun α hα ↦ ?_) (fun u hu ↦ ?_) (fun α _ ↦ rfl) (fun u _ ↦ Units.ext rfl)
    · have hord := (Finset.mem_filter.mp hα).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← orderOf_units, Units.val_mk0]
      exact hord
    · rw [Finset.mem_filter] at hu ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [isPrimitiveElement_iff, orderOf_units]
      exact hu.2
  rw [hbij]
  have hdvd : p - 1 ∣ Fintype.card (ZMod p)ˣ := by rw [ZMod.card_units p]
  convert IsCyclic.card_orderOf_eq_totient (α := (ZMod p)ˣ) hdvd

/-- Canonical equivalence between `Fin (p - 1)` and `(ZMod p)ˣ` for a prime `p`, sending `i` to
the residue class of `i + 1`. -/
def finEquivZModUnits (p : ℕ) [Fact p.Prime] : Fin (p - 1) ≃ (ZMod p)ˣ where
  toFun i := Units.mk0 ((i : ℕ) + 1 : ZMod p) (by
    intro h
    have hp : p.Prime := Fact.out
    have h' : (((i : ℕ) + 1 : ℕ) : ZMod p) = 0 := by push_cast; exact h
    have hdvd : p ∣ (i : ℕ) + 1 := (ZMod.natCast_eq_zero_iff ((i : ℕ) + 1) p).mp h'
    have hlt : (i : ℕ) + 1 < p := by have := i.isLt; omega
    exact absurd (Nat.le_of_dvd (Nat.succ_pos _) hdvd) (not_le_of_gt hlt))
  invFun u := ⟨(u : ZMod p).val - 1, by
    have hlt : (u : ZMod p).val < p := ZMod.val_lt _
    have hpos : 0 < (u : ZMod p).val := Nat.pos_of_ne_zero fun h ↦
      u.ne_zero (by rw [← ZMod.natCast_zmod_val (u : ZMod p), h, Nat.cast_zero])
    omega⟩
  left_inv i := by
    ext
    have hlt : (i : ℕ) + 1 < p := by
      have := i.isLt; have := (Fact.out : p.Prime).two_le; omega
    have hcast : ((i : ℕ) + 1 : ZMod p) = (((i : ℕ) + 1 : ℕ) : ZMod p) := by push_cast; rfl
    change (((((i : ℕ) + 1 : ZMod p)).val - 1 : ℕ)) = (i : ℕ)
    rw [hcast, ZMod.val_natCast_of_lt hlt]
    omega
  right_inv u := by
    ext
    have hpos : 0 < (u : ZMod p).val := Nat.pos_of_ne_zero fun h ↦
      u.ne_zero (by rw [← ZMod.natCast_zmod_val (u : ZMod p), h, Nat.cast_zero])
    have hcast : ((((u : ZMod p).val - 1 : ℕ) : ZMod p) + 1 : ZMod p) =
        (((u : ZMod p).val - 1 + 1 : ℕ) : ZMod p) := by push_cast; rfl
    change ((((u : ZMod p).val - 1 : ℕ) : ZMod p) + 1 : ZMod p) = (u : ZMod p)
    rw [hcast, Nat.sub_add_cancel hpos, ZMod.natCast_zmod_val]

/-- Evaluation of `finEquivZModUnits` in `ZMod p`. -/
@[simp]
theorem coe_finEquivZModUnits_apply (p : ℕ) [Fact p.Prime] (i : Fin (p - 1)) :
    ((finEquivZModUnits p i : (ZMod p)ˣ) : ZMod p) = ((i : ℕ) + 1 : ZMod p) :=
  rfl

/-- Evaluation of `(finEquivZModUnits p).symm u + 1` in `ℕ`. -/
@[simp]
theorem val_finEquivZModUnits_symm_add_one (p : ℕ) [Fact p.Prime] (u : (ZMod p)ˣ) :
    ((finEquivZModUnits p).symm u : ℕ) + 1 = (u : ZMod p).val := by
  have hpos : 0 < (u : ZMod p).val := Nat.pos_of_ne_zero fun h ↦
    u.ne_zero (by rw [← ZMod.natCast_zmod_val (u : ZMod p), h, Nat.cast_zero])
  exact Nat.sub_add_cancel hpos

/-- Casting `(finEquivZModUnits p).symm u + 1` back to `ZMod p` recovers `(u : ZMod p)`. -/
theorem natCast_val_finEquivZModUnits_symm_add_one (p : ℕ) [Fact p.Prime] (u : (ZMod p)ˣ) :
    ((((finEquivZModUnits p).symm u : ℕ) + 1 : ℕ) : ZMod p) = (u : ZMod p) := by
  rw [val_finEquivZModUnits_symm_add_one, ZMod.natCast_zmod_val]

end PrimitiveAndEquiv

section WelchConstructions

/-- Exponentiation by `j : Fin (p - 1)` induces a bijection onto `(ZMod p)ˣ` when `α` is a
primitive element of `ZMod p`. -/
theorem isPrimitiveElement_pow_bijective {p : ℕ} [Fact p.Prime] {α : ZMod p}
    (hα : IsPrimitiveElement α) :
    Function.Bijective fun j : Fin (p - 1) ↦ (Units.mk0 α hα.ne_zero) ^ (j : ℕ) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun j₁ j₂ h ↦ ?_, by rw [Fintype.card_fin, ZMod.card_units p]⟩
  have hord : orderOf (Units.mk0 α hα.ne_zero) = p - 1 := by
    rw [← orderOf_units, Units.val_mk0]; exact hα
  rw [pow_inj_mod, hord] at h
  exact Fin.ext (by rwa [Nat.mod_eq_of_lt j₁.isLt, Nat.mod_eq_of_lt j₂.isLt] at h)

/-- The exponential Welch permutation $W_1^{\exp}(p, \alpha, c)$ on `Fin (p - 1)` sending `j`
(representing `j + 1`) to the $0$-indexed representative of `α ^ (j + c)` in `ZMod p`. -/
noncomputable def expWelchPerm {p : ℕ} [Fact p.Prime] {α : ZMod p}
    (hα : IsPrimitiveElement α) (c : ℤ) : Equiv.Perm (Fin (p - 1)) :=
  let u := Units.mk0 α hα.ne_zero
  ((Equiv.ofBijective _ (isPrimitiveElement_pow_bijective hα)).trans
    (Equiv.mulRight (u ^ c))).trans (finEquivZModUnits p).symm

/-- Casting `expWelchPerm hα c j + 1` to `ZMod p` equals `α ^ ((j : ℤ) + c)`. -/
theorem natCast_val_expWelchPerm_add_one {p : ℕ} [Fact p.Prime] {α : ZMod p}
    (hα : IsPrimitiveElement α) (c : ℤ) (j : Fin (p - 1)) :
    (((expWelchPerm hα c j : ℕ) + 1 : ℕ) : ZMod p) = α ^ ((j : ℤ) + c) := by
  dsimp [expWelchPerm]
  rw [natCast_val_finEquivZModUnits_symm_add_one, Units.val_mul, Units.val_pow_eq_pow_val,
    Units.val_zpow_eq_zpow_val, Units.val_mk0, ← zpow_natCast α j, ← zpow_add₀ hα.ne_zero]

/-- In `ℕ`, `(expWelchPerm hα c j : ℕ) + 1 = (α ^ ((j : ℤ) + c)).val`. -/
theorem val_expWelchPerm_add_one {p : ℕ} [Fact p.Prime] {α : ZMod p}
    (hα : IsPrimitiveElement α) (c : ℤ) (j : Fin (p - 1)) :
    (expWelchPerm hα c j : ℕ) + 1 = (α ^ ((j : ℤ) + c)).val := by
  have hlt : (expWelchPerm hα c j : ℕ) + 1 < p := by
    have := (expWelchPerm hα c j).isLt; have := (Fact.out : p.Prime).two_le; omega
  have hcast := congrArg ZMod.val (natCast_val_expWelchPerm_add_one hα c j)
  rwa [ZMod.val_natCast_of_lt hlt] at hcast

/-- Characterization of `expWelchPerm hα c j = i` via modular exponentiation in `ZMod p`. -/
theorem expWelchPerm_eq_iff {p : ℕ} [Fact p.Prime] {α : ZMod p}
    (hα : IsPrimitiveElement α) (c : ℤ) (j i : Fin (p - 1)) :
    expWelchPerm hα c j = i ↔ (((i : ℕ) + 1 : ℕ) : ZMod p) = α ^ ((j : ℤ) + c) := by
  constructor
  · rintro rfl; exact natCast_val_expWelchPerm_add_one hα c j
  · intro h
    have heq := congrArg ZMod.val ((natCast_val_expWelchPerm_add_one hα c j).trans h.symm)
    have h1 : (expWelchPerm hα c j : ℕ) + 1 < p := by
      have := (expWelchPerm hα c j).isLt; have := (Fact.out : p.Prime).two_le; omega
    have h2 : (i : ℕ) + 1 < p := by
      have := i.isLt; have := (Fact.out : p.Prime).two_le; omega
    rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at heq
    exact Fin.ext (by omega)

/-- Every exponential Welch permutation is a Costas array. -/
theorem isCostas_expWelchPerm {p : ℕ} [Fact p.Prime] {α : ZMod p}
    (hα : IsPrimitiveElement α) (c : ℤ) :
    IsCostas (expWelchPerm hα c) := by
  let f := expWelchPerm hα c
  intro u v huv
  by_cases hu : u = 0
  · subst hu
    have hv : v ≠ 0 := fun h ↦ huv (Prod.ext rfl h)
    rw [crossCorr_self_eq_zero_of_u_eq_zero f hv]
    exact Nat.zero_le 1
  · by_cases hv : v = 0
    · subst hv
      rw [crossCorr_self_eq_zero_of_v_eq_zero f hu]
      exact Nat.zero_le 1
    · rw [crossCorr_eq_card_filter_prod, Finset.card_le_one]
      rintro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      have hpow_eq (i j : Fin (p - 1)) (hj : (j : ℤ) = (i : ℤ) + u)
          (hfj : (f j : ℤ) = (f i : ℤ) + v) :
          α ^ ((i : ℤ) + c) * (α ^ u - 1) = (v : ZMod p) := by
        have hj1 : (((f j : ℕ) + 1 : ℕ) : ZMod p) =
            (((f i : ℕ) + 1 : ℕ) : ZMod p) + (v : ZMod p) := by
          have hZ : (((f j : ℕ) + 1 : ℕ) : ℤ) = (((f i : ℕ) + 1 : ℕ) : ℤ) + v := by
            push_cast; omega
          have hcast := congrArg (Int.cast : ℤ → ZMod p) hZ
          rwa [Int.cast_add, Int.cast_natCast, Int.cast_natCast] at hcast
        rw [natCast_val_expWelchPerm_add_one hα c j,
          natCast_val_expWelchPerm_add_one hα c i] at hj1
        have hsum : (j : ℤ) + c = ((i : ℤ) + c) + u := by omega
        calc
          α ^ ((i : ℤ) + c) * (α ^ u - 1)
            = α ^ ((i : ℤ) + c) * α ^ u - α ^ ((i : ℤ) + c) := by ring
          _ = α ^ ((j : ℤ) + c) - α ^ ((i : ℤ) + c) := by
            rw [← zpow_add₀ hα.ne_zero, ← hsum]
          _ = (v : ZMod p) := sub_eq_iff_eq_add'.mpr hj1
      have hne_one : α ^ u - 1 ≠ 0 := by
        intro hzero
        have hpow1 : α ^ u = 1 := sub_eq_zero.mp hzero
        have hpow_nat : α ^ u.natAbs = 1 := by
          rcases Int.natAbs_eq u with hu_eq | hu_eq
          · rw [← zpow_natCast, ← hu_eq]; exact hpow1
          · have hneg : (u.natAbs : ℤ) = -u := by omega
            rw [← zpow_natCast, hneg, zpow_neg, hpow1, inv_one]
        have hdvd_nat : p - 1 ∣ u.natAbs := by
          rw [← hα]; exact orderOf_dvd_of_pow_eq_one hpow_nat
        have hpos_u : 0 < u.natAbs := Int.natAbs_pos.mpr hu
        have hle_u : p - 1 ≤ u.natAbs := Nat.le_of_dvd hpos_u hdvd_nat
        have hi₁ : (i₁ : ℕ) < p - 1 := i₁.isLt
        have hj₁ : (j₁ : ℕ) < p - 1 := j₁.isLt
        omega
      have heq1 := hpow_eq i₁ j₁ h1.1 h1.2
      have heq2 := hpow_eq i₂ j₂ h2.1 h2.2
      have hpow_i : α ^ ((i₁ : ℤ) + c) = α ^ ((i₂ : ℤ) + c) :=
        mul_right_cancel₀ hne_one (heq1.trans heq2.symm)
      have hpow_nat : α ^ (i₁ : ℕ) = α ^ (i₂ : ℕ) := by
        have hmul : α ^ (i₁ : ℤ) * α ^ c = α ^ (i₂ : ℤ) * α ^ c := by
          rw [← zpow_add₀ hα.ne_zero, ← zpow_add₀ hα.ne_zero]; exact hpow_i
        have hz : α ^ (i₁ : ℤ) = α ^ (i₂ : ℤ) :=
          mul_right_cancel₀ (zpow_ne_zero c hα.ne_zero) hmul
        simpa only [zpow_natCast] using hz
      have hu_pow : (Units.mk0 α hα.ne_zero) ^ (i₁ : ℕ) =
          (Units.mk0 α hα.ne_zero) ^ (i₂ : ℕ) := by
        ext; simpa only [Units.val_pow_eq_pow_val, Units.val_mk0] using hpow_nat
      have hu_ord : orderOf (Units.mk0 α hα.ne_zero) = p - 1 := by
        rw [← orderOf_units, Units.val_mk0]; exact hα
      rw [pow_inj_mod, hu_ord, Nat.mod_eq_of_lt i₁.isLt, Nat.mod_eq_of_lt i₂.isLt] at hu_pow
      have hi : i₁ = i₂ := Fin.ext hu_pow
      subst hi
      have hj₁_eq : (j₁ : ℤ) = (i₁ : ℤ) + u := h1.1
      have hj₂_eq : (j₂ : ℤ) = (i₁ : ℤ) + u := h2.1
      exact Prod.ext rfl (Fin.ext (by exact_mod_cast hj₁_eq.trans hj₂_eq.symm))

/-- The logarithmic Welch permutation $W_1^{\log}(p, \alpha, c)$ on `Fin (p - 1)`, defined as the
inverse of `expWelchPerm hα (-c)`. -/
noncomputable def logWelchPerm {p : ℕ} [Fact p.Prime] {α : ZMod p}
    (hα : IsPrimitiveElement α) (c : ℤ) : Equiv.Perm (Fin (p - 1)) :=
  (expWelchPerm hα (-c))⁻¹

/-- Definitional equality unfolding `logWelchPerm`. -/
theorem logWelchPerm_def {p : ℕ} [Fact p.Prime] {α : ZMod p}
    (hα : IsPrimitiveElement α) (c : ℤ) :
    logWelchPerm hα c = (expWelchPerm hα (-c))⁻¹ :=
  rfl

/-- Inverting `expWelchPerm hα c` yields `logWelchPerm hα (-c)`. -/
theorem inv_expWelchPerm {p : ℕ} [Fact p.Prime] {α : ZMod p}
    (hα : IsPrimitiveElement α) (c : ℤ) :
    (expWelchPerm hα c)⁻¹ = logWelchPerm hα (-c) := by
  rw [logWelchPerm_def, neg_neg]

/-- Inverting `logWelchPerm hα c` yields `expWelchPerm hα (-c)`. -/
@[simp]
theorem inv_logWelchPerm {p : ℕ} [Fact p.Prime] {α : ZMod p}
    (hα : IsPrimitiveElement α) (c : ℤ) :
    (logWelchPerm hα c)⁻¹ = expWelchPerm hα (-c) :=
  inv_inv _

/-- Characterization of `logWelchPerm hα c j = i` via modular exponentiation in `ZMod p`. -/
theorem logWelchPerm_eq_iff {p : ℕ} [Fact p.Prime] {α : ZMod p}
    (hα : IsPrimitiveElement α) (c : ℤ) (j i : Fin (p - 1)) :
    logWelchPerm hα c j = i ↔ α ^ ((i : ℤ) - c) = ((j : ℕ) + 1 : ZMod p) := by
  rw [logWelchPerm_def, Equiv.Perm.inv_eq_iff_eq, eq_comm, expWelchPerm_eq_iff, sub_eq_add_neg,
    eq_comm]
  norm_cast

/-- Modular identity satisfied by `logWelchPerm`:
`α ^ ((logWelchPerm hα c j : ℤ) - c) = ((j : ℕ) + 1 : ZMod p)`. -/
theorem natCast_val_logWelchPerm_add_one {p : ℕ} [Fact p.Prime] {α : ZMod p}
    (hα : IsPrimitiveElement α) (c : ℤ) (j : Fin (p - 1)) :
    α ^ ((logWelchPerm hα c j : ℤ) - c) = ((j : ℕ) + 1 : ZMod p) :=
  (logWelchPerm_eq_iff hα c j (logWelchPerm hα c j)).mp rfl

/-- Every logarithmic Welch permutation is a Costas array. -/
theorem isCostas_logWelchPerm {p : ℕ} [Fact p.Prime] {α : ZMod p}
    (hα : IsPrimitiveElement α) (c : ℤ) :
    IsCostas (logWelchPerm hα c) :=
  (isCostas_expWelchPerm hα (-c)).inv

/-- The family $\mathcal{W}_p$ of exponential Welch Costas arrays of order `p - 1` (with shift
parameter `c = 0`). -/
noncomputable def expWelchFamily (p : ℕ) [Fact p.Prime] :
    Finset (Equiv.Perm (Fin (p - 1))) :=
  (@Finset.filter _ IsPrimitiveElement (Classical.decPred _) Finset.univ).attach.image
    fun α ↦ expWelchPerm ((@Finset.mem_filter _ IsPrimitiveElement
      (Classical.decPred _) _ _).mp α.2).2 0

/-- Membership characterization for `expWelchFamily`. -/
theorem mem_expWelchFamily_iff {p : ℕ} [Fact p.Prime] {f : Equiv.Perm (Fin (p - 1))} :
    f ∈ expWelchFamily p ↔
      ∃ (α : ZMod p) (hα : IsPrimitiveElement α), expWelchPerm hα 0 = f := by
  classical
  simp only [expWelchFamily, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_filter, Finset.mem_univ]

/-- For prime `p > 2`, distinct primitive elements produce distinct exponential Welch
permutations `expWelchPerm hα 0`. -/
theorem expWelchPerm_zero_injective {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {α β : ZMod p} (hα : IsPrimitiveElement α) (hβ : IsPrimitiveElement β)
    (h : expWelchPerm hα 0 = expWelchPerm hβ 0) : α = β := by
  let j₁ : Fin (p - 1) := ⟨1, by omega⟩
  have heq := DFunLike.congr_fun h j₁
  have h1 := congrArg (fun x : Fin (p - 1) ↦ ((x : ℕ) + 1 : ZMod p)) heq
  have h1' : (((expWelchPerm hα 0 j₁ : ℕ) + 1 : ℕ) : ZMod p) =
      (((expWelchPerm hβ 0 j₁ : ℕ) + 1 : ℕ) : ZMod p) := by
    simpa only [Nat.cast_add, Nat.cast_one] using h1
  rw [natCast_val_expWelchPerm_add_one hα 0 j₁,
    natCast_val_expWelchPerm_add_one hβ 0 j₁] at h1'
  simpa [j₁] using h1'

/-- The family `expWelchFamily p` has cardinality `Nat.totient (p - 1)` for prime `p > 2`. -/
theorem card_expWelchFamily (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    (expWelchFamily p).card = Nat.totient (p - 1) := by
  rw [expWelchFamily, Finset.card_image_of_injective]
  · rw [Finset.card_attach]
    exact @card_filter_isPrimitiveElement p _ hp (Classical.decPred _)
  · intro α β h
    exact Subtype.ext (expWelchPerm_zero_injective hp _ _ h)

/-- The family $\mathcal{W}_p^l$ of logarithmic Welch Costas arrays of order `p - 1` (with shift
parameter `c = 0`). -/
noncomputable def logWelchFamily (p : ℕ) [Fact p.Prime] :
    Finset (Equiv.Perm (Fin (p - 1))) :=
  (@Finset.filter _ IsPrimitiveElement (Classical.decPred _) Finset.univ).attach.image
    fun α ↦ logWelchPerm ((@Finset.mem_filter _ IsPrimitiveElement
      (Classical.decPred _) _ _).mp α.2).2 0

/-- Membership characterization for `logWelchFamily`. -/
theorem mem_logWelchFamily_iff {p : ℕ} [Fact p.Prime] {f : Equiv.Perm (Fin (p - 1))} :
    f ∈ logWelchFamily p ↔
      ∃ (α : ZMod p) (hα : IsPrimitiveElement α), logWelchPerm hα 0 = f := by
  classical
  simp only [logWelchFamily, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_filter, Finset.mem_univ]

/-- `logWelchFamily p` is the pointwise inverse image of `expWelchFamily p`. -/
theorem logWelchFamily_eq_image_inv (p : ℕ) [Fact p.Prime] :
    logWelchFamily p = (expWelchFamily p).image (·⁻¹) := by
  ext f
  rw [mem_logWelchFamily_iff, Finset.mem_image]
  constructor
  · rintro ⟨α, hα, rfl⟩
    refine ⟨expWelchPerm hα 0, mem_expWelchFamily_iff.mpr ⟨α, hα, rfl⟩, ?_⟩
    rw [inv_expWelchPerm, neg_zero]
  · rintro ⟨g, hg, rfl⟩
    rcases mem_expWelchFamily_iff.mp hg with ⟨α, hα, rfl⟩
    exact ⟨α, hα, by rw [inv_expWelchPerm, neg_zero]⟩

/-- The family `logWelchFamily p` has cardinality `Nat.totient (p - 1)` for prime `p > 2`. -/
theorem card_logWelchFamily (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    (logWelchFamily p).card = Nat.totient (p - 1) := by
  rw [logWelchFamily_eq_image_inv, Finset.card_image_of_injective _ inv_injective,
    card_expWelchFamily p hp]

end WelchConstructions

section PowerPermutations

/-- Raising units of `ZMod p` to an exponent `d` coprime to `p - 1` is a bijection on
`(ZMod p)ˣ`. -/
theorem pow_bijective_of_coprime {p : ℕ} [Fact p.Prime] {d : ℕ}
    (hd : Nat.Coprime d (p - 1)) :
    Function.Bijective fun u : (ZMod p)ˣ ↦ u ^ d := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun u₁ u₂ h ↦ ?_, rfl⟩
  dsimp only at h
  have hdiv : (u₁ / u₂) ^ d = 1 := by rw [div_pow, h, div_self']
  have hdvd1 : orderOf (u₁ / u₂) ∣ d := orderOf_dvd_of_pow_eq_one hdiv
  have hdvd2 : orderOf (u₁ / u₂) ∣ p - 1 := by
    rw [← ZMod.card_units p]; exact orderOf_dvd_card
  have hord : orderOf (u₁ / u₂) = 1 :=
    Nat.dvd_one.mp ((Nat.dvd_gcd hdvd1 hdvd2).trans (dvd_of_eq hd))
  exact div_eq_one.mp (orderOf_eq_one_iff.mp hord)

/-- The power permutation `x ↦ x ^ d` on `Fin (p - 1)` induced by an exponent `d : ℕ` coprime
to `p - 1`. -/
noncomputable def powerPerm {p : ℕ} [Fact p.Prime] (d : ℕ) (hd : Nat.Coprime d (p - 1)) :
    Equiv.Perm (Fin (p - 1)) :=
  ((finEquivZModUnits p).trans (Equiv.ofBijective _ (pow_bijective_of_coprime hd))).trans
    (finEquivZModUnits p).symm

/-- Casting `powerPerm d hd j + 1` to `ZMod p` equals `((j : ℕ) + 1 : ZMod p) ^ d`. -/
theorem natCast_val_powerPerm_add_one {p : ℕ} [Fact p.Prime] {d : ℕ}
    (hd : Nat.Coprime d (p - 1)) (j : Fin (p - 1)) :
    (((powerPerm d hd j : ℕ) + 1 : ℕ) : ZMod p) = ((j : ℕ) + 1 : ZMod p) ^ d := by
  dsimp [powerPerm]
  rw [natCast_val_finEquivZModUnits_symm_add_one, Units.val_pow_eq_pow_val,
    coe_finEquivZModUnits_apply]

/-- In `ℕ`, `(powerPerm d hd j : ℕ) + 1 = (((j : ℕ) + 1 : ZMod p) ^ d).val`. -/
theorem val_powerPerm_add_one {p : ℕ} [Fact p.Prime] {d : ℕ}
    (hd : Nat.Coprime d (p - 1)) (j : Fin (p - 1)) :
    (powerPerm d hd j : ℕ) + 1 = (((j : ℕ) + 1 : ZMod p) ^ d).val := by
  have hlt : (powerPerm d hd j : ℕ) + 1 < p := by
    have := (powerPerm d hd j).isLt; have := (Fact.out : p.Prime).two_le; omega
  have hcast := congrArg ZMod.val (natCast_val_powerPerm_add_one hd j)
  rwa [ZMod.val_natCast_of_lt hlt] at hcast

/-- Characterization of `powerPerm d hd j = i` via power congruence in `ZMod p`. -/
theorem powerPerm_eq_iff {p : ℕ} [Fact p.Prime] {d : ℕ} (hd : Nat.Coprime d (p - 1))
    (j i : Fin (p - 1)) :
    powerPerm d hd j = i ↔ (((i : ℕ) + 1 : ℕ) : ZMod p) = ((j : ℕ) + 1 : ZMod p) ^ d := by
  constructor
  · rintro rfl; exact natCast_val_powerPerm_add_one hd j
  · intro h
    have heq := congrArg ZMod.val ((natCast_val_powerPerm_add_one hd j).trans h.symm)
    have h1 : (powerPerm d hd j : ℕ) + 1 < p := by
      have := (powerPerm d hd j).isLt; have := (Fact.out : p.Prime).two_le; omega
    have h2 : (i : ℕ) + 1 < p := by
      have := i.isLt; have := (Fact.out : p.Prime).two_le; omega
    rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at heq
    exact Fin.ext (by omega)

/-- If `d * e ≡ 1 [MOD p - 1]`, then the inverse permutation of `powerPerm d hd` is
`powerPerm e he`. -/
theorem powerPerm_inv_eq_of_mul_modEq_one {p : ℕ} [Fact p.Prime] {d e : ℕ}
    (hd : Nat.Coprime d (p - 1)) (he : Nat.Coprime e (p - 1))
    (hde : d * e ≡ 1 [MOD p - 1]) :
    (powerPerm d hd)⁻¹ = powerPerm e he := by
  rw [inv_eq_iff_eq_inv]
  apply eq_inv_of_mul_eq_one_left
  refine Equiv.Perm.ext fun j ↦ Fin.ext ?_
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpow_u : ∀ u : (ZMod p)ˣ, u ^ (p - 1) = 1 := fun u ↦ by
    rw [← ZMod.card_units p]; exact pow_card_eq_one
  have hmod_pow : ∀ (u : (ZMod p)ˣ) (k : ℕ), u ^ k = u ^ (k % (p - 1)) := fun u k ↦ by
    conv_lhs => rw [← Nat.div_add_mod k (p - 1)]
    rw [pow_add, pow_mul, hpow_u, one_pow, one_mul]
  have h1 : (powerPerm d hd (powerPerm e he j) : ℕ) + 1 < p := by
    have := (powerPerm d hd (powerPerm e he j)).isLt; omega
  have h2 : (j : ℕ) + 1 < p := by have := j.isLt; omega
  have hmod_eq : (((powerPerm d hd (powerPerm e he j) : ℕ) + 1 : ℕ) : ZMod p) =
      (((j : ℕ) + 1 : ℕ) : ZMod p) := by
    have hcast_base : ((powerPerm e he j : ℕ) + 1 : ZMod p) =
        (((powerPerm e he j : ℕ) + 1 : ℕ) : ZMod p) := by push_cast; rfl
    rw [natCast_val_powerPerm_add_one hd, hcast_base, natCast_val_powerPerm_add_one he, ← pow_mul]
    let u := finEquivZModUnits p j
    have hu : ((j : ℕ) + 1 : ZMod p) = (u : ZMod p) := by simp [u]
    rw [hu, ← Units.val_pow_eq_pow_val, hmod_pow u (e * d), mul_comm e d, hde,
      ← hmod_pow u 1, pow_one, ← hu, Nat.cast_add, Nat.cast_one]
  have hval := congrArg ZMod.val hmod_eq
  rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hval
  omega

/-- The family $\mathcal{P}_p$ of nontrivial power permutations of order `p - 1` (for exponents
`1 < d ≤ p - 2` coprime to `p - 1`). -/
noncomputable def powerPermFamily (p : ℕ) [Fact p.Prime] :
    Finset (Equiv.Perm (Fin (p - 1))) :=
  ((Finset.Ioo 1 (p - 1)).filter fun d ↦ Nat.Coprime d (p - 1)).attach.image
    fun d ↦ powerPerm d.1 ((Finset.mem_filter (p := fun d ↦ Nat.Coprime d (p - 1))).mp d.2).2

/-- Membership characterization for `powerPermFamily`. -/
theorem mem_powerPermFamily_iff {p : ℕ} [Fact p.Prime] {f : Equiv.Perm (Fin (p - 1))} :
    f ∈ powerPermFamily p ↔
      ∃ (d : ℕ) (hd : Nat.Coprime d (p - 1)), 1 < d ∧ d < p - 1 ∧ powerPerm d hd = f := by
  simp only [powerPermFamily, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_filter, Finset.mem_Ioo]
  exact ⟨fun ⟨d, ⟨hd1, hd2⟩, h⟩ ↦ ⟨d, hd2, hd1.1, hd1.2, h⟩,
    fun ⟨d, hd2, hd1, hd3, h⟩ ↦ ⟨d, ⟨⟨hd1, hd3⟩, hd2⟩, h⟩⟩

/-- For prime `p ≥ 5`, the family `powerPermFamily p` has cardinality
`Nat.totient (p - 1) - 1`. -/
theorem card_powerPermFamily (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    (powerPermFamily p).card = Nat.totient (p - 1) - 1 := by
  have hp3 : 3 ≤ p := Nat.le_trans (by decide : 3 ≤ 5) hp
  let S : Finset ℕ := (Finset.Ioo 1 (p - 1)).filter fun d ↦ Nat.Coprime d (p - 1)
  have hinj : Function.Injective
      (fun d : S ↦ powerPerm d.1
        ((Finset.mem_filter (p := fun d ↦ Nat.Coprime d (p - 1))).mp d.2).2) := by
    rintro ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩ hperm
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hord : orderOf g = p - 1 := by
      rw [← ZMod.card_units p, ← Nat.card_eq_fintype_card,
        ← orderOf_eq_card_of_forall_mem_zpowers hg]
    let j : Fin (p - 1) := (finEquivZModUnits p).symm g
    have heq := DFunLike.congr_fun hperm j
    have hcast : (((powerPerm d₁ ((Finset.mem_filter
          (p := fun d ↦ Nat.Coprime d (p - 1))).mp hd₁).2 j : ℕ) + 1 : ℕ) : ZMod p) =
        (((powerPerm d₂ ((Finset.mem_filter
          (p := fun d ↦ Nat.Coprime d (p - 1))).mp hd₂).2 j : ℕ) + 1 : ℕ) : ZMod p) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        congrArg (fun x : Fin (p - 1) ↦ ((x : ℕ) + 1 : ZMod p)) heq
    rw [natCast_val_powerPerm_add_one, natCast_val_powerPerm_add_one] at hcast
    have hjg : ((j : ℕ) + 1 : ZMod p) = (g : ZMod p) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        natCast_val_finEquivZModUnits_symm_add_one p g
    rw [hjg, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, Units.ext_iff.symm] at hcast
    have hd₁_lt : d₁ < p - 1 := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hd₁).1).2
    have hd₂_lt : d₂ < p - 1 := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hd₂).1).2
    rw [pow_inj_mod, hord, Nat.mod_eq_of_lt hd₁_lt, Nat.mod_eq_of_lt hd₂_lt] at hcast
    exact Subtype.ext hcast
  rw [powerPermFamily, Finset.card_image_of_injective _ hinj, Finset.card_attach]
  change S.card = Nat.totient (p - 1) - 1
  have hsplit :
      ((Finset.range (p - 1)).filter fun d ↦ Nat.Coprime d (p - 1)) = insert 1 S := by
    ext d
    simp only [S, Finset.mem_insert, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo]
    constructor
    · rintro ⟨hd_lt, hd_cop⟩
      by_cases hd0 : d = 0
      · subst hd0
        rw [Nat.coprime_zero_left] at hd_cop
        omega
      · by_cases hd1 : d = 1
        · exact Or.inl hd1
        · exact Or.inr ⟨⟨by omega, hd_lt⟩, hd_cop⟩
    · rintro (rfl | ⟨⟨_, hd_lt⟩, hd_cop⟩)
      · exact ⟨by omega, Nat.coprime_one_left _⟩
      · exact ⟨hd_lt, hd_cop⟩
  have h1_notMem : 1 ∉ S := by
    simp [S]
  have htot :
      Nat.totient (p - 1) =
        ((Finset.range (p - 1)).filter fun d ↦ Nat.Coprime d (p - 1)).card := by
    rw [Nat.totient_eq_card_coprime]
    congr 1
    ext d
    simp [Nat.coprime_comm]
  rw [htot, hsplit, Finset.card_insert_of_notMem h1_notMem]
  omega

end PowerPermutations

section KelleyOwen

private lemma card_preimage_pow_le {p : ℕ} [Fact p.Prime] {δ : ℕ} (hδ : 0 < δ)
    (R : Finset (ZMod p)) :
    R.card ≤ δ * (R.image fun x ↦ x ^ δ).card := by
  have hsub : R ⊆ (R.image fun x ↦ x ^ δ).biUnion
      fun y ↦ (Polynomial.X ^ δ - Polynomial.C y : Polynomial (ZMod p)).roots.toFinset := by
    intro x hx
    refine Finset.mem_biUnion.mpr ⟨x ^ δ, Finset.mem_image_of_mem _ hx, ?_⟩
    have hne : (Polynomial.X ^ δ - Polynomial.C (x ^ δ) : Polynomial (ZMod p)) ≠ 0 := by
      intro h0
      have hdeg := congrArg Polynomial.natDegree h0
      rw [Polynomial.natDegree_X_pow_sub_C (x ^ δ), Polynomial.natDegree_zero] at hdeg
      omega
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
    simp
  refine (Finset.card_le_card hsub).trans ?_
  refine (Finset.card_biUnion_le).trans ?_
  calc
    ∑ y ∈ R.image (· ^ δ),
        (Polynomial.X ^ δ - Polynomial.C y : Polynomial (ZMod p)).roots.toFinset.card
      ≤ ∑ _y ∈ R.image (· ^ δ), δ := by
        refine Finset.sum_le_sum fun y _ ↦ ?_
        calc
          (Polynomial.X ^ δ - Polynomial.C y : Polynomial (ZMod p)).roots.toFinset.card
            ≤ (Polynomial.X ^ δ - Polynomial.C y : Polynomial (ZMod p)).roots.card :=
              Multiset.toFinset_card_le _
          _ ≤ (Polynomial.X ^ δ - Polynomial.C y : Polynomial (ZMod p)).natDegree :=
              Polynomial.card_roots' _
          _ = δ := Polynomial.natDegree_X_pow_sub_C y
    _ = (R.image fun x ↦ x ^ δ).card * δ := Finset.sum_const_nat fun _ _ ↦ rfl
    _ = δ * (R.image fun x ↦ x ^ δ).card := mul_comm _ _

private lemma card_roots_trinomial_reduced_mul_pred_lt {p : ℕ} [Fact p.Prime]
    {n' s' m : ℕ} (hm : 0 < m) (hgcd : Nat.gcd (Nat.gcd n' s') m = 1)
    {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    {S : Finset (ZMod p)} (hS_pow : ∀ y ∈ S, y ≠ 0 ∧ y ^ m = 1)
    (hS_root : ∀ y ∈ S, y ^ n' + a * y ^ s' + b = 0) :
    S.card * (S.card - 1) < m := by
  let H : Finset (ZMod p) :=
    (Polynomial.X ^ m - 1 : Polynomial (ZMod p)).roots.toFinset
  have hHm_ne : (Polynomial.X ^ m - 1 : Polynomial (ZMod p)) ≠ 0 := by
    intro h0
    have hdeg := congrArg Polynomial.natDegree h0
    rw [← map_one Polynomial.C, Polynomial.natDegree_X_pow_sub_C (1 : ZMod p),
      Polynomial.natDegree_zero] at hdeg
    omega
  have hH_card : H.card ≤ m := by
    calc
      H.card ≤ (Polynomial.X ^ m - 1 : Polynomial (ZMod p)).roots.card :=
        Multiset.toFinset_card_le _
      _ ≤ (Polynomial.X ^ m - 1 : Polynomial (ZMod p)).natDegree :=
        Polynomial.card_roots' _
      _ = m := by
        rw [← map_one Polynomial.C, Polynomial.natDegree_X_pow_sub_C (1 : ZMod p)]
  have h1_mem_H : (1 : ZMod p) ∈ H := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hHm_ne, Polynomial.IsRoot.def]
    simp
  have hdiv_inj : (S.offDiag : Set (ZMod p × ZMod p)).InjOn fun q ↦ q.1 / q.2 := by
    rintro ⟨y₁, y₂⟩ h12 ⟨y₃, y₄⟩ h34 hdiv
    simp only [Finset.mem_coe, Finset.mem_offDiag] at h12 h34
    rcases h12 with ⟨hy₁S, hy₂S, hy₁₂⟩
    rcases h34 with ⟨hy₃S, hy₄S, hy₃₄⟩
    let c : ZMod p := y₁ / y₂
    have hy₂0 : y₂ ≠ 0 := (hS_pow y₂ hy₂S).1
    have hy₄0 : y₄ ≠ 0 := (hS_pow y₄ hy₄S).1
    have hc1 : c ≠ 1 := fun hc ↦ hy₁₂ ((div_eq_one_iff_eq hy₂0).mp hc)
    have hcm : c ^ m = 1 := by
      dsimp [c]; rw [div_pow, (hS_pow y₁ hy₁S).2, (hS_pow y₂ hy₂S).2, div_one]
    have hc_pow_ne : c ^ n' ≠ c ^ s' := by
      intro heq
      have hr1 := hS_root y₁ hy₁S
      have hr2 := hS_root y₂ hy₂S
      have hy1_eq : y₁ = c * y₂ := (div_mul_cancel₀ y₁ hy₂0).symm
      rw [hy1_eq, mul_pow, mul_pow, heq] at hr1
      have hcb : c ^ s' * (y₂ ^ n' + a * y₂ ^ s') + b = 0 := by linear_combination hr1
      have hy2_sum : y₂ ^ n' + a * y₂ ^ s' = -b := eq_neg_of_add_eq_zero_left hr2
      rw [hy2_sum] at hcb
      have hcs' : c ^ s' = 1 := by
        have hmul : b * (1 - c ^ s') = 0 := by linear_combination hcb
        rcases mul_eq_zero.mp hmul with hb0 | h1c
        · exact absurd hb0 hb
        · exact (sub_eq_zero.mp h1c).symm
      have hcn' : c ^ n' = 1 := heq.trans hcs'
      have hcgcd : c ^ Nat.gcd n' s' = 1 := pow_gcd_eq_one.mpr ⟨hcn', hcs'⟩
      have hc_one : c ^ Nat.gcd (Nat.gcd n' s') m = 1 := pow_gcd_eq_one.mpr ⟨hcgcd, hcm⟩
      rw [hgcd, pow_one] at hc_one
      exact hc1 hc_one
    have hsol_eq (y₁' y₂' : ZMod p) (hy₁' : y₁' ∈ S) (hy₂' : y₂' ∈ S)
        (hc_eq : y₁' / y₂' = c) :
        (c ^ s' - c ^ n') * y₂' ^ n' = b * (1 - c ^ s') ∧
          a * (c ^ n' - c ^ s') * y₂' ^ s' = b * (1 - c ^ n') := by
      have hy₂'0 : y₂' ≠ 0 := (hS_pow y₂' hy₂').1
      have hy₁'_eq : y₁' = c * y₂' := by rw [← hc_eq, div_mul_cancel₀ _ hy₂'0]
      have hA := hS_root y₁' hy₁'
      have hB := hS_root y₂' hy₂'
      rw [hy₁'_eq, mul_pow, mul_pow] at hA
      constructor
      · linear_combination c ^ s' * hB - hA
      · linear_combination c ^ n' * hB - hA
    obtain ⟨hn2, hs2⟩ := hsol_eq y₁ y₂ hy₁S hy₂S rfl
    obtain ⟨hn4, hs4⟩ := hsol_eq y₃ y₄ hy₃S hy₄S hdiv.symm
    have hyn_eq : y₂ ^ n' = y₄ ^ n' :=
      mul_left_cancel₀ (sub_ne_zero.mpr hc_pow_ne.symm) (hn2.trans hn4.symm)
    have hys_eq : y₂ ^ s' = y₄ ^ s' :=
      mul_left_cancel₀ (mul_ne_zero ha (sub_ne_zero.mpr hc_pow_ne)) (hs2.trans hs4.symm)
    let r : ZMod p := y₂ / y₄
    have hrn : r ^ n' = 1 := by
      dsimp [r]; rw [div_pow, hyn_eq, div_self (pow_ne_zero _ hy₄0)]
    have hrs : r ^ s' = 1 := by
      dsimp [r]; rw [div_pow, hys_eq, div_self (pow_ne_zero _ hy₄0)]
    have hrm : r ^ m = 1 := by
      dsimp [r]; rw [div_pow, (hS_pow y₂ hy₂S).2, (hS_pow y₄ hy₄S).2, div_one]
    have hr_one : r = 1 := by
      have h1 := pow_gcd_eq_one.mpr ⟨hrn, hrs⟩
      have h2 := pow_gcd_eq_one.mpr ⟨h1, hrm⟩
      rwa [hgcd, pow_one] at h2
    have hy24 : y₂ = y₄ := (div_eq_one_iff_eq hy₄0).mp hr_one
    have hy13 : y₁ = y₃ := by
      have hc12 : y₁ = c * y₂ := (div_mul_cancel₀ y₁ hy₂0).symm
      have hc34 : y₃ = c * y₄ := by dsimp [c] at *; rw [hdiv, div_mul_cancel₀ _ hy₄0]
      rw [hc12, hc34, hy24]
    exact Prod.ext hy13 hy24
  have hmaps : Set.MapsTo (fun q : ZMod p × ZMod p ↦ q.1 / q.2)
      (S.offDiag : Set (ZMod p × ZMod p)) (H.erase 1 : Set (ZMod p)) := by
    rintro ⟨y₁, y₂⟩ h12
    simp only [Finset.mem_coe, Finset.mem_offDiag] at h12
    rcases h12 with ⟨hy₁S, hy₂S, hy₁₂⟩
    have hy₂0 : y₂ ≠ 0 := (hS_pow y₂ hy₂S).1
    rw [Finset.mem_coe, Finset.mem_erase, Multiset.mem_toFinset, Polynomial.mem_roots hHm_ne,
      Polynomial.IsRoot.def]
    refine ⟨fun hdiv ↦ hy₁₂ ((div_eq_one_iff_eq hy₂0).mp hdiv), ?_⟩
    simp [div_pow, (hS_pow y₁ hy₁S).2, (hS_pow y₂ hy₂S).2]
  have hle_erase : S.offDiag.card ≤ (H.erase 1).card :=
    Finset.card_le_card_of_injOn (fun q ↦ q.1 / q.2) hmaps hdiv_inj
  have herase_card : (H.erase 1).card = H.card - 1 := Finset.card_erase_of_mem h1_mem_H
  have hoff_card : S.offDiag.card = S.card * (S.card - 1) := by
    rw [Finset.offDiag_card, mul_tsub, mul_one]
  omega

/-- Kelley–Owen (2017) upper bound on the number of roots of a trinomial `x ^ n + a * x ^ s + b`
in `ZMod p` for prime `p`, positive exponents `n, s > 0`, and nonzero coefficients `a, b ≠ 0`:
the root count is at most `δ * Nat.floor (1 / 2 + Real.sqrt ((p - 1 : ℝ) / δ))`, where
`δ = Nat.gcd (Nat.gcd n s) (p - 1)`. -/
theorem card_roots_trinomial_le_kelley_owen (p : ℕ) [Fact p.Prime] {n s : ℕ}
    (hn : 0 < n) (hs : 0 < s) {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) :
    ((Finset.univ : Finset (ZMod p)).filter fun x ↦ x ^ n + a * x ^ s + b = 0).card ≤
      Nat.gcd (Nat.gcd n s) (p - 1) *
        Nat.floor (1 / 2 + Real.sqrt (((p - 1 : ℕ) : ℝ) / Nat.gcd (Nat.gcd n s) (p - 1))) := by
  let δ : ℕ := Nat.gcd (Nat.gcd n s) (p - 1)
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp1_pos : 0 < p - 1 := by omega
  have hδ_pos : 0 < δ := Nat.gcd_pos_of_pos_right _ hp1_pos
  have hδn : δ ∣ n := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left n s)
  have hδs : δ ∣ s := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right n s)
  have hδp : δ ∣ p - 1 := Nat.gcd_dvd_right _ _
  let n' : ℕ := n / δ
  let s' : ℕ := s / δ
  let m : ℕ := (p - 1) / δ
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hp1_pos hδp) hδ_pos
  have hgcd_one : Nat.gcd (Nat.gcd n' s') m = 1 := by
    let k : ℕ := Nat.gcd (Nat.gcd n' s') m
    have hk_n : δ * k ∣ n := by
      simpa [n', Nat.mul_div_cancel' hδn] using Nat.mul_dvd_mul_left δ
        ((Nat.gcd_dvd_left (Nat.gcd n' s') m).trans (Nat.gcd_dvd_left n' s'))
    have hk_s : δ * k ∣ s := by
      simpa [s', Nat.mul_div_cancel' hδs] using Nat.mul_dvd_mul_left δ
        ((Nat.gcd_dvd_left (Nat.gcd n' s') m).trans (Nat.gcd_dvd_right n' s'))
    have hk_p : δ * k ∣ p - 1 := by
      simpa [m, Nat.mul_div_cancel' hδp] using
        Nat.mul_dvd_mul_left δ (Nat.gcd_dvd_right (Nat.gcd n' s') m)
    have hk_dvd : δ * k ∣ δ * 1 := by
      simpa [δ] using Nat.dvd_gcd (Nat.dvd_gcd hk_n hk_s) hk_p
    exact Nat.dvd_one.mp (Nat.dvd_of_mul_dvd_mul_left hδ_pos hk_dvd)
  let R : Finset (ZMod p) :=
    (Finset.univ : Finset (ZMod p)).filter fun x ↦ x ^ n + a * x ^ s + b = 0
  let S : Finset (ZMod p) := R.image fun x ↦ x ^ δ
  have hR_le : R.card ≤ δ * S.card := card_preimage_pow_le hδ_pos R
  have hS_pow : ∀ y ∈ S, y ≠ 0 ∧ y ^ m = 1 := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hxR, rfl⟩
    have hx_root : x ^ n + a * x ^ s + b = 0 := (Finset.mem_filter.mp hxR).2
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, zero_pow hn.ne', zero_pow hs.ne', mul_zero, zero_add, zero_add] at hx_root
      exact hb hx_root
    refine ⟨pow_ne_zero δ hx0, ?_⟩
    rw [← pow_mul, Nat.mul_div_cancel' hδp]
    simpa [ZMod.card] using FiniteField.pow_card_sub_one_eq_one x hx0
  have hS_root : ∀ y ∈ S, y ^ n' + a * y ^ s' + b = 0 := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hxR, rfl⟩
    have hx_root : x ^ n + a * x ^ s + b = 0 := (Finset.mem_filter.mp hxR).2
    rwa [← pow_mul, ← pow_mul, Nat.mul_div_cancel' hδn, Nat.mul_div_cancel' hδs]
  have hS_lt : S.card * (S.card - 1) < m :=
    card_roots_trinomial_reduced_mul_pred_lt hm_pos hgcd_one ha hb hS_pow hS_root
  have hm_real : ((p - 1 : ℕ) : ℝ) / (δ : ℝ) = (m : ℝ) := by
    have hp_eq : p - 1 = δ * m := (Nat.mul_div_cancel' hδp).symm
    have hδ0 : (δ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hδ_pos.ne'
    conv_lhs => rw [hp_eq]
    rw [Nat.cast_mul, mul_div_cancel_left₀ _ hδ0]
  have hS_bound : S.card ≤ Nat.floor (1 / 2 + Real.sqrt (((p - 1 : ℕ) : ℝ) / (δ : ℝ))) := by
    rw [hm_real]
    by_contra! hgt
    have hlt_real : (1 / 2 : ℝ) + Real.sqrt (m : ℝ) < (S.card : ℝ) := by
      have hfloor := Nat.lt_floor_add_one ((1 / 2 : ℝ) + Real.sqrt (m : ℝ))
      have hle_card : ((Nat.floor ((1 / 2 : ℝ) + Real.sqrt (m : ℝ)) + 1 : ℕ) : ℝ) ≤
          (S.card : ℝ) := by exact_mod_cast hgt
      push_cast at hle_card; linarith
    have hm1_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have hsub_lt : Real.sqrt (m : ℝ) < (S.card : ℝ) - 1 / 2 := by linarith
    have hsq_lt : (m : ℝ) < ((S.card : ℝ) - 1 / 2) ^ 2 := by
      have hsq := sq_lt_sq' (by linarith) hsub_lt
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have hS1 : 1 ≤ S.card := by
      have hS_pos : (0 : ℝ) < (S.card : ℝ) := by linarith
      exact_mod_cast hS_pos
    have hm_lt_nat : m < S.card * (S.card - 1) + 1 := by
      have hcast_rhs : ((S.card * (S.card - 1) + 1 : ℕ) : ℝ) =
          (S.card : ℝ) * ((S.card : ℝ) - 1) + 1 := by
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_sub hS1, Nat.cast_one]
      exact_mod_cast
        (by rw [hcast_rhs]; linarith : (m : ℝ) < ((S.card * (S.card - 1) + 1 : ℕ) : ℝ))
    omega
  exact hR_le.trans (Nat.mul_le_mul_left δ hS_bound)

/-- Polynomial-root formulation of the Kelley–Owen (2017) trinomial bound in `(ZMod p)[X]`. -/
theorem card_roots_toFinset_trinomial_le_kelley_owen (p : ℕ) [Fact p.Prime] {n s : ℕ}
    (hn : 0 < n) (hs : 0 < s) {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Polynomial.X ^ n + Polynomial.C a * Polynomial.X ^ s + Polynomial.C b :
        Polynomial (ZMod p)).roots.toFinset.card ≤
      Nat.gcd (Nat.gcd n s) (p - 1) *
        Nat.floor (1 / 2 + Real.sqrt (((p - 1 : ℕ) : ℝ) / Nat.gcd (Nat.gcd n s) (p - 1))) := by
  let f : Polynomial (ZMod p) :=
    Polynomial.X ^ n + Polynomial.C a * Polynomial.X ^ s + Polynomial.C b
  have hf_ne : f ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval (0 : ZMod p)) h0
    simp only [f, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_C, zero_pow hn.ne', zero_pow hs.ne',
      mul_zero, zero_add, Polynomial.eval_zero] at hev
    exact hb hev
  have hset :
      f.roots.toFinset =
        (Finset.univ : Finset (ZMod p)).filter fun x ↦ x ^ n + a * x ^ s + b = 0 := by
    ext x; rw [Multiset.mem_toFinset, Polynomial.mem_roots hf_ne, Finset.mem_filter]
    simp [f, Polynomial.IsRoot.def]
  rw [hset]; exact card_roots_trinomial_le_kelley_owen p hn hs ha hb

/-- Specialization of `card_roots_trinomial_le_kelley_owen` when
`Nat.gcd (Nat.gcd n s) (p - 1) = 1`, bounding the root count in `ℝ` by
`1 / 2 + Real.sqrt (p - 1)`. -/
theorem card_roots_trinomial_le_of_gcd_eq_one (p : ℕ) [Fact p.Prime] {n s : ℕ}
    (hn : 0 < n) (hs : 0 < s) (hgcd : Nat.gcd (Nat.gcd n s) (p - 1) = 1)
    {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) :
    (((Finset.univ : Finset (ZMod p)).filter fun x ↦ x ^ n + a * x ^ s + b = 0).card : ℝ) ≤
      1 / 2 + Real.sqrt ((p - 1 : ℕ) : ℝ) := by
  have hle := card_roots_trinomial_le_kelley_owen p hn hs ha hb
  rw [hgcd, one_mul, Nat.cast_one, div_one] at hle
  have hreal : (Nat.floor (1 / 2 + Real.sqrt ((p - 1 : ℕ) : ℝ)) : ℝ) ≤
      1 / 2 + Real.sqrt ((p - 1 : ℕ) : ℝ) :=
    Nat.floor_le (by positivity)
  exact (Nat.cast_le.mpr hle).trans hreal

end KelleyOwen

end Papers.arxiv_2506_12559
