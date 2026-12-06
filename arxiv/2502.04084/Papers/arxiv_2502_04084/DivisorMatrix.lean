module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elvira Lupoian, "Modular Units on $X_{1}(
   p)$ and Quotients of the Cuspidal Group", arXiv:2502.04084 (v1),
   https://arxiv.org/abs/2502.04084. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.ModularCurve.CuspidalGroup
public import PaperLib.LinearAlgebra.Matrix.AntiCirculant
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Papers.arxiv_2502_04084.Cusps
public import Papers.arxiv_2502_04084.Defs

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Divisor Matrices, Bernoulli Eigenvalues, Determinants, and Inversion of $M$

Bernoulli column-sum identity, Fourier diagonalization of the anti-circulant matrix $M$ and
shifted matrix $N$ in terms of generalized Bernoulli numbers $B_{2, \chi}$ for even Dirichlet
characters modulo $p$, repaired determinant formulas for $N$, $J = \mathrm{diag}(N, N)$, $B$,
$A$, and the integral divisor matrix $M_{\mathrm{div}} = (AB)^T$ matching Takagi's cuspidal
class number formula, and explicit rationality and inversion of $M$ for the formalization of
Lupoian (`arXiv:2502.04084v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_04084.PrimeData.sum_bernA`: $\sum_{i=0}^{n-1} a_i = -n / 12$.
* `Papers.arxiv_2502_04084.PrimeData.evenCharEquiv`,
  `Papers.arxiv_2502_04084.PrimeData.evenNeOneCharEquiv`: canonical parametrizations of even
  (and nontrivial even) Dirichlet characters modulo $p$ by `Fin d.n`.
* `Papers.arxiv_2502_04084.PrimeData.eigenval_bernA_eq_generalizedBernoulli`,
  `Papers.arxiv_2502_04084.PrimeData.eigenval_bernA_ne_zero`,
  `Papers.arxiv_2502_04084.PrimeData.eigenval_matN_zero`,
  `Papers.arxiv_2502_04084.PrimeData.eigenval_matN_of_ne_zero`: Fourier eigenvalues of $M$ and
  $N$ and their nonvanishing.
* `Papers.arxiv_2502_04084.PrimeData.det_matN`,
  `Papers.arxiv_2502_04084.PrimeData.det_matN_ne_zero`,
  `Papers.arxiv_2502_04084.PrimeData.det_J_eq_det_matN_sq`,
  `Papers.arxiv_2502_04084.PrimeData.det_J_eq_mul_det_matB`,
  `Papers.arxiv_2502_04084.PrimeData.det_matB`,
  `Papers.arxiv_2502_04084.PrimeData.det_matA`,
  `Papers.arxiv_2502_04084.PrimeData.det_matDiv_natAbs`: exact determinants of $N$, $J$, $B$,
  $A$, and $|{\det M_{\mathrm{div}}}| = h_1(p)$.
* `Papers.arxiv_2502_04084.PrimeData.bernBComplex`,
  `Papers.arxiv_2502_04084.PrimeData.bernB`,
  `Papers.arxiv_2502_04084.PrimeData.bernB_mem_rat`,
  `Papers.arxiv_2502_04084.PrimeData.isUnit_matM`,
  `Papers.arxiv_2502_04084.PrimeData.inv_matM`: invertibility and explicit inverse of $M$.
-/

public section

open Matrix
open scoped BigOperators

namespace Papers.arxiv_2502_04084

namespace PrimeData

/-! ### 1. Bernoulli Column Sum (`Lem \ref{columnsum}`) -/

private theorem eval_bernoulli_two_rat (x : ℚ) :
    (Polynomial.bernoulli 2).eval x = x ^ 2 - x + 1 / 6 := by
  rw [Polynomial.bernoulli_def]
  simp [Finset.sum_range_succ, bernoulli_zero, bernoulli_one, bernoulli_two]
  ring

private theorem eval_bernoulli_two_one_sub (x : ℚ) :
    (Polynomial.bernoulli 2).eval (1 - x) = (Polynomial.bernoulli 2).eval x := by
  rw [eval_bernoulli_two_rat, eval_bernoulli_two_rat]
  ring

private theorem sum_range_id_rat (m : ℕ) :
    2 * ∑ k ∈ Finset.range m, (k : ℚ) = (m : ℚ) * ((m : ℚ) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private theorem sum_range_sq_rat (m : ℕ) :
    6 * ∑ k ∈ Finset.range m, (k : ℚ) ^ 2 =
      ((m : ℚ) - 1) * (m : ℚ) * (2 * (m : ℚ) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private theorem sum_zmod_bernoulli_two (d : PrimeData) :
    ∑ a : ZMod d.p, (Polynomial.bernoulli 2).eval ((a.val : ℚ) / d.p) = 1 / (6 * (d.p : ℚ)) := by
  have hp0 : (d.p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d.hp.ne_zero
  have hrange : (∑ a : ZMod d.p, (Polynomial.bernoulli 2).eval ((a.val : ℚ) / d.p)) =
      ∑ k ∈ Finset.range d.p, (Polynomial.bernoulli 2).eval ((k : ℚ) / d.p) := by
    symm
    refine Finset.sum_bij (fun k _ ↦ (k : ZMod d.p)) (fun _ _ ↦ Finset.mem_univ _)
      (fun k₁ hk₁ k₂ hk₂ h ↦ ?_) (fun a _ ↦ ⟨a.val, Finset.mem_range.mpr a.val_lt, by simp⟩)
      fun k hk ↦ ?_
    · rw [← ZMod.val_natCast_of_lt (Finset.mem_range.mp hk₁),
        ← ZMod.val_natCast_of_lt (Finset.mem_range.mp hk₂), h]
    · rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)]
  rw [hrange]
  simp_rw [eval_bernoulli_two_rat]
  have h1 : ∑ k ∈ Finset.range d.p, ((k : ℚ) / d.p) ^ 2 =
      ((d.p : ℚ) - 1) * (2 * (d.p : ℚ) - 1) / (6 * (d.p : ℚ)) := by
    have hsq := sum_range_sq_rat d.p
    have hsplit : ∑ k ∈ Finset.range d.p, ((k : ℚ) / d.p) ^ 2 =
        (∑ k ∈ Finset.range d.p, (k : ℚ) ^ 2) / (d.p : ℚ) ^ 2 := by
      simp_rw [div_pow, ← Finset.sum_div]
    rw [hsplit]
    field_simp [hp0]
    linarith [hsq]
  have h2 : ∑ k ∈ Finset.range d.p, ((k : ℚ) / d.p) = ((d.p : ℚ) - 1) / 2 := by
    have hid := sum_range_id_rat d.p
    have hsplit : ∑ k ∈ Finset.range d.p, ((k : ℚ) / d.p) =
        (∑ k ∈ Finset.range d.p, (k : ℚ)) / (d.p : ℚ) := by
      rw [← Finset.sum_div]
    rw [hsplit]
    field_simp [hp0]
    linarith [hid]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  field_simp [hp0]
  ring

private noncomputable def unitsEquiv (d : PrimeData) : Fin d.n ⊕ Fin d.n ≃ (ZMod d.p)ˣ :=
  Equiv.ofBijective
    (Sum.elim (fun i : Fin d.n ↦ d.uα ^ (i : ℕ)) (fun i : Fin d.n ↦ -(d.uα ^ (i : ℕ)))) <| by
    have hinj : Function.Injective
        (Sum.elim (fun i : Fin d.n ↦ d.uα ^ (i : ℕ)) (fun i : Fin d.n ↦ -(d.uα ^ (i : ℕ)))) := by
      have hpow_inj {i j : Fin d.n} (h : d.uα ^ (i : ℕ) = d.uα ^ (j : ℕ)) : i = j := by
        have hv := congrArg (fun u : (ZMod d.p)ˣ ↦ (u : ZMod d.p)) h
        simp only [Units.val_pow_eq_pow_val, coe_uα] at hv
        have hi : (i : ℕ) < d.p - 1 := by have := d.two_mul_n; omega
        have hj : (j : ℕ) < d.p - 1 := by have := d.two_mul_n; omega
        exact Fin.ext (d.hα.injOn_pow (Finset.mem_range.mpr hi) (Finset.mem_range.mpr hj) hv)
      have hne {i j : Fin d.n} (h : d.uα ^ (i : ℕ) = -(d.uα ^ (j : ℕ))) : False := by
        have hv := congrArg (fun u : (ZMod d.p)ˣ ↦ (u : ZMod d.p)) h
        simp only [Units.val_pow_eq_pow_val, Units.val_neg, coe_uα] at hv
        have hneg : -((d.α : ZMod d.p) ^ (j : ℕ)) = (d.α : ZMod d.p) ^ (d.n + (j : ℕ)) := by
          rw [pow_add, d.alpha_pow_n_eq_neg_one, neg_one_mul]
        rw [hneg] at hv
        have hi : (i : ℕ) < d.p - 1 := by have := d.two_mul_n; omega
        have hj : d.n + (j : ℕ) < d.p - 1 := by have := d.two_mul_n; omega
        have heq := d.hα.injOn_pow (Finset.mem_range.mpr hi) (Finset.mem_range.mpr hj) hv
        omega
      rintro (i | i) (j | j) h
      · exact congrArg Sum.inl (hpow_inj h)
      · exact False.elim (hne h)
      · exact False.elim (hne h.symm)
      · exact congrArg Sum.inr (hpow_inj (neg_inj.mp h))
    have hcard : Fintype.card (Fin d.n ⊕ Fin d.n) = Fintype.card (ZMod d.p)ˣ := by
      rw [Fintype.card_sum, Fintype.card_fin, ← two_mul, d.two_mul_n,
        ZMod.card_units_eq_totient, Nat.totient_prime d.hp]
    exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩

private theorem unitsEquiv_inl (d : PrimeData) (i : Fin d.n) :
    d.unitsEquiv (Sum.inl i) = d.uα ^ (i : ℕ) := by rfl

private theorem unitsEquiv_inr (d : PrimeData) (i : Fin d.n) :
    d.unitsEquiv (Sum.inr i) = -(d.uα ^ (i : ℕ)) := by rfl

private theorem fract_alpha_pow_div_p (d : PrimeData) (i : Fin d.n) :
    Int.fract ((d.α : ℚ) ^ (i : ℕ) / d.p) =
      ((((d.uα ^ (i : ℕ) : (ZMod d.p)ˣ) : ZMod d.p).val : ℚ) / d.p) := by
  let a : ℤ := d.α ^ (i : ℕ)
  let r : ℤ := a % (d.p : ℤ)
  have hp_pos : (0 : ℤ) < d.p := by exact_mod_cast d.hp.pos
  have hpq : (d.p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d.hp.ne_zero
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg a hp_pos.ne'
  have hr_lt : r < d.p := Int.emod_lt_of_pos a hp_pos
  have hfract : Int.fract ((d.α : ℚ) ^ (i : ℕ) / d.p) = (r : ℚ) / d.p := by
    have ha : ((d.α : ℚ) ^ (i : ℕ)) = (a : ℚ) := by simp [a]
    rw [ha]
    have hdiv : (a : ℚ) / d.p = (r : ℚ) / d.p + (a / (d.p : ℤ) : ℤ) := by
      have h := Int.mul_ediv_add_emod a (d.p : ℤ)
      have hq : (a : ℚ) = (d.p : ℚ) * (a / (d.p : ℤ) : ℤ) + (r : ℚ) := by exact_mod_cast h.symm
      field_simp [hpq]; linarith
    rw [hdiv, Int.fract_add_intCast, Int.fract_eq_self.mpr]
    exact ⟨div_nonneg (by exact_mod_cast hr_nonneg) (by exact_mod_cast hp_pos.le),
      (div_lt_one (by exact_mod_cast hp_pos)).mpr (by exact_mod_cast hr_lt)⟩
  have hval : ((((d.uα ^ (i : ℕ) : (ZMod d.p)ˣ) : ZMod d.p).val : ℤ)) = r := by
    have hcast : ((d.uα ^ (i : ℕ) : (ZMod d.p)ˣ) : ZMod d.p) = (a : ZMod d.p) := by
      simp [a, coe_uα]
    rw [hcast, ZMod.val_intCast]
  rw [hfract, ← hval]
  push_cast
  rfl

private theorem bernA_eq_eval_bernoulli_val (d : PrimeData) (i : Fin d.n) :
    d.bernA i = (d.p : ℚ) / 2 *
      (Polynomial.bernoulli 2).eval
        ((((d.uα ^ (i : ℕ) : (ZMod d.p)ˣ) : ZMod d.p).val : ℚ) / d.p) := by
  rw [bernA_def, fract_alpha_pow_div_p]

private theorem bernoulli_two_val_neg (d : PrimeData) (u : (ZMod d.p)ˣ) :
    (Polynomial.bernoulli 2).eval ((((-u : (ZMod d.p)ˣ) : ZMod d.p).val : ℚ) / d.p) =
      (Polynomial.bernoulli 2).eval ((((u : (ZMod d.p)ˣ) : ZMod d.p).val : ℚ) / d.p) := by
  have hu_ne : (u : ZMod d.p) ≠ 0 := u.isUnit.ne_zero
  have : NeZero (u : ZMod d.p) := ⟨hu_ne⟩
  have hval : ((-u : (ZMod d.p)ˣ) : ZMod d.p).val = d.p - (u : ZMod d.p).val := by
    rw [Units.val_neg, ZMod.val_neg_of_ne_zero]
  have hle : (u : ZMod d.p).val ≤ d.p := (ZMod.val_lt (u : ZMod d.p)).le
  have hp0 : (d.p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d.hp.ne_zero
  have hfrac : (((-u : (ZMod d.p)ˣ) : ZMod d.p).val : ℚ) / d.p =
      1 - (((u : ZMod d.p).val : ℚ) / d.p) := by
    rw [hval, Nat.cast_sub hle]
    field_simp [hp0]
  rw [hfrac, eval_bernoulli_two_one_sub]

private theorem sum_zmod_eq_zero_add_units {M : Type*} [AddCommMonoid M] (d : PrimeData)
    (f : ZMod d.p → M) :
    ∑ a : ZMod d.p, f a = f 0 + ∑ u : (ZMod d.p)ˣ, f (u : ZMod d.p) := by
  have heq : (∑ a : ZMod d.p, f a) = f 0 + ∑ a ∈ Finset.univ.erase (0 : ZMod d.p), f a :=
    (Finset.add_sum_erase Finset.univ f (Finset.mem_univ 0)).symm
  rw [heq]
  congr 1
  symm
  refine Finset.sum_bij (fun u _ ↦ (u : ZMod d.p))
    (fun u _ ↦ Finset.mem_erase.mpr ⟨u.isUnit.ne_zero, Finset.mem_univ _⟩)
    (fun u₁ _ u₂ _ h ↦ Units.ext h)
    (fun a ha ↦ by
      have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
      exact ⟨(Ne.isUnit ha0).unit, Finset.mem_univ _, rfl⟩)
    fun _ _ ↦ rfl

/-- **Lemma `columnsum`** (`main.tex:794-802`): $\sum_{i=0}^{n-1} a_i = -n / 12$. -/
theorem sum_bernA (d : PrimeData) : ∑ i : Fin d.n, d.bernA i = -(d.n : ℚ) / 12 := by
  have hsum_units :
      (∑ u : (ZMod d.p)ˣ,
          (Polynomial.bernoulli 2).eval ((((u : (ZMod d.p)ˣ) : ZMod d.p).val : ℚ) / d.p)) =
        2 * ∑ i : Fin d.n,
          (Polynomial.bernoulli 2).eval
            ((((d.uα ^ (i : ℕ) : (ZMod d.p)ˣ) : ZMod d.p).val : ℚ) / d.p) := by
    rw [← Fintype.sum_equiv d.unitsEquiv
      (fun z ↦ (Polynomial.bernoulli 2).eval
        ((((d.unitsEquiv z : (ZMod d.p)ˣ) : ZMod d.p).val : ℚ) / d.p))
      (fun u ↦ (Polynomial.bernoulli 2).eval
        ((((u : (ZMod d.p)ˣ) : ZMod d.p).val : ℚ) / d.p))
      (fun _ ↦ rfl), Fintype.sum_sum_type]
    simp only [unitsEquiv_inl, unitsEquiv_inr, bernoulli_two_val_neg, two_mul]
  have htot := sum_zmod_bernoulli_two d
  rw [sum_zmod_eq_zero_add_units] at htot
  have h0 : (Polynomial.bernoulli 2).eval (((0 : ZMod d.p).val : ℚ) / d.p) = 1 / 6 := by
    simp [eval_bernoulli_two_rat]
  rw [h0, hsum_units] at htot
  have hp0 : (d.p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d.hp.ne_zero
  have h2n : (2 : ℚ) * d.n = (d.p : ℚ) - 1 := by
    have hle : 1 ≤ d.p := d.hp.pos
    exact_mod_cast (by rw [d.two_mul_n] : 2 * d.n = d.p - 1)
  have hbern : ∑ i : Fin d.n,
      (Polynomial.bernoulli 2).eval
        ((((d.uα ^ (i : ℕ) : (ZMod d.p)ˣ) : ZMod d.p).val : ℚ) / d.p) =
      -(d.n : ℚ) / (6 * (d.p : ℚ)) := by
    have hsub : 2 * ∑ i : Fin d.n, (Polynomial.bernoulli 2).eval
        ((((d.uα ^ (i : ℕ) : (ZMod d.p)ˣ) : ZMod d.p).val : ℚ) / d.p) =
        1 / (6 * (d.p : ℚ)) - 1 / 6 := by linarith [htot]
    have hsub' : 2 * ∑ i : Fin d.n, (Polynomial.bernoulli 2).eval
        ((((d.uα ^ (i : ℕ) : (ZMod d.p)ˣ) : ZMod d.p).val : ℚ) / d.p) =
        -((d.p : ℚ) - 1) / (6 * (d.p : ℚ)) := by
      rw [hsub]
      field_simp [hp0]
      ring
    rw [← h2n] at hsub'
    apply mul_left_cancel₀ (by norm_num : (2 : ℚ) ≠ 0)
    rw [hsub']
    ring
  simp_rw [bernA_eq_eval_bernoulli_val, ← Finset.mul_sum, hbern]
  field_simp [hp0]
  ring

/-- `matM *ᵥ v` preserves the zero-sum hyperplane (`main.tex:1325-1327`). -/
theorem sum_matM_mulVec_eq_zero (d : PrimeData) {v : Fin d.n → ℚ} (hv : ∑ j : Fin d.n, v j = 0) :
    ∑ i : Fin d.n, (d.matM *ᵥ v) i = 0 := by
  simp only [mulVec, dotProduct, matM_apply]
  rw [Finset.sum_comm]
  have hterm : ∀ j : Fin d.n, (∑ i : Fin d.n, d.bernA (i + j) * v j) =
      (-(d.n : ℚ) / 12) * v j := fun j ↦ by
    rw [← Finset.sum_mul,
      Fintype.sum_equiv (Equiv.addRight j) (fun i ↦ d.bernA (i + j)) d.bernA (fun _ ↦ rfl),
      d.sum_bernA]
  simp_rw [hterm, ← Finset.mul_sum, hv, mul_zero]

/-! ### 2. Even Dirichlet Characters and Fourier Eigenvalues -/

private noncomputable def zmodNToUnitsHom (d : PrimeData) (j : Fin d.n) :
    Multiplicative (ZMod d.n) →* ℂˣ where
  toFun m :=
    (Units.mk0 (Matrix.circulantRoot d.n j) (Matrix.circulantRoot_ne_zero d.n j)) ^
      (Multiplicative.toAdd m).val
  map_one' := by simp
  map_mul' a b := by
    have hpow : (Units.mk0 (Matrix.circulantRoot d.n j)
        (Matrix.circulantRoot_ne_zero d.n j)) ^ d.n = 1 := by
      ext; simp [Matrix.circulantRoot_pow_n]
    change _ ^ (Multiplicative.toAdd a + Multiplicative.toAdd b).val = _
    rw [ZMod.val_add]
    have hdiv := Nat.div_add_mod
      ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) d.n
    conv_rhs => rw [← pow_add, ← hdiv, pow_add, pow_mul, hpow, one_pow, one_mul]

private noncomputable def zmodUnitsToZModN (d : PrimeData) :
    (ZMod d.p)ˣ →* Multiplicative (ZMod d.n) :=
  let huα : IsPrimitiveRoot d.uα (d.p - 1) :=
    IsPrimitiveRoot.coe_units_iff.mp (d.coe_uα ▸ d.hα)
  let hdiv : d.n ∣ d.p - 1 := ⟨2, by rw [← d.two_mul_n, mul_comm]⟩
  let f : Additive (Subgroup.zpowers d.uα) →+ ZMod d.n :=
    (ZMod.castHom hdiv (ZMod d.n)).toAddMonoidHom.comp huα.zmodEquivZPowers.symm.toAddMonoidHom
  { toFun := fun u ↦ Multiplicative.ofAdd
      (f (Additive.ofMul ⟨u, d.zpowers_uα_eq_top ▸ Subgroup.mem_top u⟩))
    map_one' := by
      have h1 : (⟨1, d.zpowers_uα_eq_top ▸ Subgroup.mem_top 1⟩ :
          Subgroup.zpowers d.uα) = 1 := rfl
      rw [h1, ofMul_one, map_zero, ofAdd_zero]
    map_mul' := fun u v ↦ by
      have hmul : (⟨u * v, d.zpowers_uα_eq_top ▸ Subgroup.mem_top (u * v)⟩ :
          Subgroup.zpowers d.uα) =
        ⟨u, d.zpowers_uα_eq_top ▸ Subgroup.mem_top u⟩ *
          ⟨v, d.zpowers_uα_eq_top ▸ Subgroup.mem_top v⟩ := rfl
      rw [hmul, ofMul_mul, map_add, ofAdd_add] }

private theorem zmodUnitsToZModN_uα (d : PrimeData) :
    d.zmodUnitsToZModN d.uα = Multiplicative.ofAdd (1 : ZMod d.n) := by
  let huα : IsPrimitiveRoot d.uα (d.p - 1) :=
    IsPrimitiveRoot.coe_units_iff.mp (d.coe_uα ▸ d.hα)
  have hu1 : (⟨d.uα, d.zpowers_uα_eq_top ▸ Subgroup.mem_top d.uα⟩ : Subgroup.zpowers d.uα) =
      ⟨d.uα ^ (1 : ℕ), Subgroup.mem_zpowers_iff.mpr ⟨(1 : ℤ), by simp⟩⟩ :=
    Subtype.ext (pow_one d.uα).symm
  change Multiplicative.ofAdd ((ZMod.castHom ⟨2, by rw [← d.two_mul_n, mul_comm]⟩ (ZMod d.n))
    (huα.zmodEquivZPowers.symm (Additive.ofMul ⟨d.uα, _⟩))) = _
  rw [hu1, IsPrimitiveRoot.zmodEquivZPowers_symm_apply_pow]
  simp only [Nat.cast_one, map_one]

private noncomputable def evenCharAux (d : PrimeData) (j : Fin d.n) :
    DirichletCharacter ℂ d.p :=
  MulChar.ofUnitHom ((d.zmodNToUnitsHom j).comp d.zmodUnitsToZModN)

private theorem evenCharAux_apply_uα (d : PrimeData) (j : Fin d.n) :
    d.evenCharAux j (d.uα : ZMod d.p) = Matrix.circulantRoot d.n j := by
  rw [evenCharAux, MulChar.ofUnitHom_coe, MonoidHom.comp_apply, zmodUnitsToZModN_uα]
  have h1 : ((1 : ZMod d.n).val : ℕ) = 1 := by
    rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt d.two_le_n]
  simp [zmodNToUnitsHom, h1]

private theorem evenCharAux_even (d : PrimeData) (j : Fin d.n) :
    (d.evenCharAux j).Even := by
  change d.evenCharAux j (-1 : ZMod d.p) = 1
  have hneg : (-1 : ZMod d.p) = ((-1 : (ZMod d.p)ˣ) : ZMod d.p) := rfl
  rw [hneg, ← d.uα_pow_n, Units.val_pow_eq_pow_val, map_pow, evenCharAux_apply_uα,
    Matrix.circulantRoot_pow_n]

private theorem evenCharAux_injective (d : PrimeData) :
    Function.Injective d.evenCharAux := by
  intro j₁ j₂ h
  have hval := congrArg (fun χ : DirichletCharacter ℂ d.p ↦ χ (d.uα : ZMod d.p)) h
  rw [evenCharAux_apply_uα, evenCharAux_apply_uα] at hval
  exact Matrix.circulantRoot_injective d.n hval

private theorem circulantRoot_one_pow_eq (d : PrimeData) (j : Fin d.n) :
    (Matrix.circulantRoot d.n 1) ^ (j : ℕ) = Matrix.circulantRoot d.n j := by
  have h1 : ((1 : Fin d.n) : ℕ) = 1 := Nat.mod_eq_of_lt d.two_le_n
  rw [Matrix.circulantRoot_eq_pow d.n 1, Matrix.circulantRoot_eq_pow d.n j, h1, pow_one]

private theorem dirichletChar_eq_of_apply_uα {d : PrimeData} {χ₁ χ₂ : DirichletCharacter ℂ d.p}
    (h : χ₁ (d.uα : ZMod d.p) = χ₂ (d.uα : ZMod d.p)) : χ₁ = χ₂ := by
  rw [← DirichletCharacter.toUnitHom_inj]
  ext1 u
  have hu : u ∈ Subgroup.zpowers d.uα := d.zpowers_uα_eq_top ▸ Subgroup.mem_top u
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
  have hunit : χ₁.toUnitHom d.uα = χ₂.toUnitHom d.uα := Units.ext <| by
    simpa [DirichletCharacter.toUnitHom_eq_char' _ d.uα.isUnit] using h
  simp only [map_zpow, hunit]

private theorem evenCharAux_surjective (d : PrimeData) (χ : DirichletCharacter ℂ d.p)
    (hχ : χ.Even) : ∃ j : Fin d.n, d.evenCharAux j = χ := by
  have hpow : χ (d.uα : ZMod d.p) ^ d.n = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, d.uα_pow_n, Units.val_neg, Units.val_one, hχ]
  obtain ⟨j, hj, hjeq⟩ :=
    (Matrix.isPrimitiveRoot_circulantRoot_one d.n).eq_pow_of_pow_eq_one hpow
  refine ⟨⟨j, hj⟩, d.dirichletChar_eq_of_apply_uα ?_⟩
  rw [evenCharAux_apply_uα, ← circulantRoot_one_pow_eq, Fin.val_mk, hjeq]

/-- Canonical equivalence between `Fin d.n` and the even Dirichlet characters modulo `p`,
sending `j` to the unique even character satisfying `χ (α) = Matrix.circulantRoot d.n j`. -/
noncomputable def evenCharEquiv (d : PrimeData) :
    Fin d.n ≃ {χ : DirichletCharacter ℂ d.p // χ.Even} :=
  Equiv.ofBijective (fun j ↦ ⟨evenCharAux d j, evenCharAux_even d j⟩)
    ⟨fun _ _ h ↦ evenCharAux_injective d (congrArg Subtype.val h),
     fun ⟨χ, hχ⟩ ↦ by
       obtain ⟨j, hj⟩ := evenCharAux_surjective d χ hχ
       exact ⟨j, Subtype.ext hj⟩⟩

@[simp]
theorem evenCharEquiv_apply_alpha (d : PrimeData) (j : Fin d.n) :
    (d.evenCharEquiv j).1 (d.α : ZMod d.p) = Matrix.circulantRoot d.n j := by
  rw [← coe_uα]
  exact evenCharAux_apply_uα d j

@[simp]
theorem evenCharEquiv_zero (d : PrimeData) :
    (d.evenCharEquiv 0).1 = 1 := by
  refine d.dirichletChar_eq_of_apply_uα ?_
  rw [coe_uα, evenCharEquiv_apply_alpha, Matrix.circulantRoot_zero, ← coe_uα,
    MulChar.one_apply d.uα.isUnit]

@[simp]
theorem evenCharEquiv_eq_one_iff (d : PrimeData) (j : Fin d.n) :
    (d.evenCharEquiv j).1 = 1 ↔ j = 0 := by
  constructor
  · intro h
    have hα := congrArg (fun χ : DirichletCharacter ℂ d.p ↦ χ (d.α : ZMod d.p)) h
    rw [evenCharEquiv_apply_alpha, ← coe_uα, MulChar.one_apply d.uα.isUnit,
      Matrix.circulantRoot_eq_one_iff] at hα
    exact hα
  · rintro rfl
    exact evenCharEquiv_zero d

/-- Canonical equivalence between nonzero indices `{j : Fin d.n // j ≠ 0}` and nontrivial even
Dirichlet characters modulo `p`. -/
noncomputable def evenNeOneCharEquiv (d : PrimeData) :
    {j : Fin d.n // j ≠ 0} ≃ {χ : DirichletCharacter ℂ d.p // χ.Even ∧ χ ≠ 1} where
  toFun j := ⟨(d.evenCharEquiv j.1).1, (d.evenCharEquiv j.1).2,
    fun h ↦ j.2 ((d.evenCharEquiv_eq_one_iff j.1).mp h)⟩
  invFun χ := ⟨d.evenCharEquiv.symm ⟨χ.1, χ.2.1⟩, fun h ↦ χ.2.2 <| by
    have heq := d.evenCharEquiv.apply_symm_apply ⟨χ.1, χ.2.1⟩
    have hval := congrArg Subtype.val heq
    rw [h, evenCharEquiv_zero] at hval
    exact hval.symm⟩
  left_inv j := Subtype.ext <| d.evenCharEquiv.symm_apply_apply j.1
  right_inv χ := by
    have h := congrArg (Subtype.val : {χ : DirichletCharacter ℂ d.p // χ.Even} → _)
      (d.evenCharEquiv.apply_symm_apply ⟨χ.1, χ.2.1⟩)
    exact Subtype.ext h

@[simp]
theorem evenNeOneCharEquiv_apply (d : PrimeData) (j : {j : Fin d.n // j ≠ 0}) :
    (d.evenNeOneCharEquiv j).1 = (d.evenCharEquiv j.1).1 := by rfl

@[simp]
theorem evenNeOneCharEquiv_symm_apply (d : PrimeData)
    (χ : {χ : DirichletCharacter ℂ d.p // χ.Even ∧ χ ≠ 1}) :
    (d.evenNeOneCharEquiv.symm χ).1 = d.evenCharEquiv.symm ⟨χ.1, χ.2.1⟩ := by rfl

/-- Exact eigenvalue identity for `M = antiCirculant bernA` (`main.tex:843`, `1364`), valid
uniformly for all `j : Fin d.n` including `j = 0`. -/
theorem eigenval_bernA_eq_generalizedBernoulli (d : PrimeData) (j : Fin d.n) :
    Matrix.eigenval (fun k ↦ (d.bernA k : ℂ)) (Matrix.circulantRoot d.n 1) j =
      (1 / 4 : ℂ) * (d.evenCharEquiv j).1.generalizedBernoulli 2 := by
  let χ := (d.evenCharEquiv j).1
  have heven : χ.Even := (d.evenCharEquiv j).2
  have hB : χ.generalizedBernoulli 2 = (d.p : ℂ) *
      ∑ a : ZMod d.p, χ a *
        (((Polynomial.bernoulli 2).eval ((a.val : ℚ) / d.p) : ℚ) : ℂ) := by
    simpa using DirichletCharacter.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval χ (le_refl 2)
  have hχ0 : χ 0 = 0 := DirichletCharacter.map_zero' χ (by have := d.hp5; omega)
  rw [hB, sum_zmod_eq_zero_add_units, hχ0, zero_mul, zero_add]
  let g : (ZMod d.p)ˣ → ℂ := fun u ↦
    χ (u : ZMod d.p) * (((Polynomial.bernoulli 2).eval (((u : ZMod d.p).val : ℚ) / d.p) : ℚ) : ℂ)
  have hsum_units :
      (∑ u : (ZMod d.p)ˣ, g u) =
        2 * ∑ k : Fin d.n,
          (Matrix.circulantRoot d.n j) ^ (k : ℕ) *
            (((Polynomial.bernoulli 2).eval
              ((((d.uα ^ (k : ℕ) : (ZMod d.p)ˣ) : ZMod d.p).val : ℚ) / d.p) : ℚ) : ℂ) := by
    rw [← Fintype.sum_equiv d.unitsEquiv (fun z ↦ g (d.unitsEquiv z)) g (fun _ ↦ rfl),
      Fintype.sum_sum_type]
    have hpos (k : Fin d.n) : χ ((d.uα ^ (k : ℕ) : (ZMod d.p)ˣ) : ZMod d.p) =
        (Matrix.circulantRoot d.n j) ^ (k : ℕ) := by
      rw [Units.val_pow_eq_pow_val, map_pow, coe_uα, evenCharEquiv_apply_alpha]
    have hneg (k : Fin d.n) : χ ((-(d.uα ^ (k : ℕ)) : (ZMod d.p)ˣ) : ZMod d.p) =
        (Matrix.circulantRoot d.n j) ^ (k : ℕ) := by
      rw [Units.val_neg, heven.eval_neg, hpos]
    have hbern (k : Fin d.n) :
        (((Polynomial.bernoulli 2).eval
          ((((-(d.uα ^ (k : ℕ)) : (ZMod d.p)ˣ) : ZMod d.p).val : ℚ) / d.p) : ℚ) : ℂ) =
          (((Polynomial.bernoulli 2).eval
            ((((d.uα ^ (k : ℕ) : (ZMod d.p)ˣ) : ZMod d.p).val : ℚ) / d.p) : ℚ) : ℂ) := by
      exact_mod_cast bernoulli_two_val_neg d (d.uα ^ (k : ℕ))
    simp only [g, unitsEquiv_inl, unitsEquiv_inr, hpos, hneg, hbern, two_mul]
  change _ = (1 / 4 : ℂ) * ((d.p : ℂ) * ∑ u : (ZMod d.p)ˣ, g u)
  rw [hsum_units, Matrix.eigenval_def]
  simp only [bernA_eq_eval_bernoulli_val, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast,
    Rat.cast_ofNat, circulantRoot_one_pow_eq, Matrix.circulantRoot_pow_comm d.n j]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Every Fourier eigenvalue of `matM` is nonzero. -/
theorem eigenval_bernA_ne_zero (d : PrimeData) (j : Fin d.n) :
    Matrix.eigenval (fun k ↦ (d.bernA k : ℂ)) (Matrix.circulantRoot d.n 1) j ≠ 0 := by
  by_cases hj : j = 0
  · subst hj
    rw [Matrix.eigenval_zero]
    have hsum : ∑ k : Fin d.n, (d.bernA k : ℂ) = -(d.n : ℂ) / 12 := by
      exact_mod_cast d.sum_bernA
    rw [hsum]
    have hn : (d.n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr d.n_pos.ne'
    simp [hn]
  · rw [eigenval_bernA_eq_generalizedBernoulli]
    refine mul_ne_zero (by norm_num) ?_
    exact DirichletCharacter.generalizedBernoulli_two_ne_zero_of_prime d.hp
      (fun h1 ↦ hj ((d.evenCharEquiv_eq_one_iff j).mp h1)) (d.evenCharEquiv j).2

/-- The `0`-th eigenvalue of `N` equals `-n / 6`. -/
theorem eigenval_matN_zero (d : PrimeData) :
    Matrix.eigenval (fun k ↦ (d.bernA k : ℂ) - 1 / 12) (Matrix.circulantRoot d.n 1) 0 =
      -(d.n : ℂ) / 6 := by
  rw [Matrix.eigenval_zero, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hsum : ∑ k : Fin d.n, (d.bernA k : ℂ) = -(d.n : ℂ) / 12 := by
    exact_mod_cast d.sum_bernA
  rw [hsum]
  ring

/-- Every nonzero-index eigenvalue of `N` agrees with that of `M`, equaling `(1/4) B_{2, χ_j}`. -/
theorem eigenval_matN_of_ne_zero (d : PrimeData) {j : Fin d.n} (hj : j ≠ 0) :
    Matrix.eigenval (fun k ↦ (d.bernA k : ℂ) - 1 / 12) (Matrix.circulantRoot d.n 1) j =
      (1 / 4 : ℂ) * (d.evenCharEquiv j).1.generalizedBernoulli 2 := by
  rw [Matrix.eigenval_def]
  have hsplit : (∑ k : Fin d.n, ((d.bernA k : ℂ) - 1 / 12) *
      ((Matrix.circulantRoot d.n 1) ^ (j : ℕ)) ^ (k : ℕ)) =
      (∑ k : Fin d.n, (d.bernA k : ℂ) * ((Matrix.circulantRoot d.n 1) ^ (j : ℕ)) ^ (k : ℕ)) -
        (1 / 12 : ℂ) * ∑ k : Fin d.n, ((Matrix.circulantRoot d.n 1) ^ (j : ℕ)) ^ (k : ℕ) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  have hzero : (∑ k : Fin d.n, ((Matrix.circulantRoot d.n 1) ^ (j : ℕ)) ^ (k : ℕ)) = 0 := by
    simpa [Matrix.eigenvec_apply] using
      Matrix.sum_eigenvec_eq_zero (Matrix.isPrimitiveRoot_circulantRoot_one d.n) hj
  rw [hsplit, hzero, mul_zero, sub_zero, ← Matrix.eigenval_def,
    eigenval_bernA_eq_generalizedBernoulli]

/-! ### 3. Repaired Determinant of `matN` (`Lem \ref{dets}`) -/

/-- Repaired `Lem \ref{dets}` (`main.tex:804-852`): exact determinant of `matN` over `ℂ`,
incorporating the anti-circulant sign `(-1)^((n - 1) / 2)`, the principal eigenvalue `-n / 6`,
and the `(1 / 4)` factors on `B_{2, χ}`. -/
theorem det_matN (d : PrimeData) :
    (d.matN.map (algebraMap ℚ ℂ)).det =
      (-1 : ℂ) ^ ((d.n - 1) / 2) * (-(d.n : ℂ) / 6) *
        ∏ᶠ χ : {χ : DirichletCharacter ℂ d.p // χ.Even ∧ χ ≠ 1},
          ((1 / 4 : ℂ) * χ.1.generalizedBernoulli 2) := by
  have : Fintype {χ : DirichletCharacter ℂ d.p // χ.Even ∧ χ ≠ 1} :=
    Fintype.ofEquiv _ d.evenNeOneCharEquiv
  let c : Fin d.n → ℂ := fun k ↦ (d.bernA k : ℂ) - 1 / 12
  have hmap : d.matN.map (algebraMap ℚ ℂ) = Matrix.antiCirculant c := by
    rw [d.matN_def, Matrix.map_antiCirculant]
    ext i j
    simp [c]
  rw [hmap, Matrix.det_antiCirculant,
    Matrix.det_rowCirculant_eq_prod_eval (Matrix.isPrimitiveRoot_circulantRoot_one d.n)]
  simp_rw [← Matrix.eigenval_eq_eval_circulantPoly]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin d.n)),
    d.eigenval_matN_zero]
  have hsub : (∏ j ∈ Finset.univ.erase (0 : Fin d.n),
        Matrix.eigenval c (Matrix.circulantRoot d.n 1) j) =
      ∏ j : {j : Fin d.n // j ≠ 0},
        Matrix.eigenval c (Matrix.circulantRoot d.n 1) j.1 := by
    symm
    refine Finset.prod_bij (fun j _ ↦ j.1)
      (fun j _ ↦ Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun j hj ↦ ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
      fun _ _ ↦ rfl
  have hprod : (∏ j : {j : Fin d.n // j ≠ 0},
        Matrix.eigenval c (Matrix.circulantRoot d.n 1) j.1) =
      ∏ χ : {χ : DirichletCharacter ℂ d.p // χ.Even ∧ χ ≠ 1},
        ((1 / 4 : ℂ) * χ.1.generalizedBernoulli 2) := by
    rw [← Fintype.prod_equiv d.evenNeOneCharEquiv
      (fun j : {j : Fin d.n // j ≠ 0} ↦ Matrix.eigenval c (Matrix.circulantRoot d.n 1) j.1)
      (fun χ : {χ : DirichletCharacter ℂ d.p // χ.Even ∧ χ ≠ 1} ↦
        (1 / 4 : ℂ) * χ.1.generalizedBernoulli 2)
      (fun j ↦ by
        dsimp only [c]
        rw [evenNeOneCharEquiv_apply, d.eigenval_matN_of_ne_zero j.2])]
  rw [hsub, hprod, finprod_eq_prod_of_fintype, mul_assoc]

/-- `matN` is nonsingular. -/
theorem det_matN_ne_zero (d : PrimeData) : d.matN.det ≠ 0 := by
  intro h0
  have : Fintype {χ : DirichletCharacter ℂ d.p // χ.Even ∧ χ ≠ 1} :=
    Fintype.ofEquiv _ d.evenNeOneCharEquiv
  have hmap0 : (d.matN.map (algebraMap ℚ ℂ)).det = 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
  rw [d.det_matN, finprod_eq_prod_of_fintype] at hmap0
  have hpow : (-1 : ℂ) ^ ((d.n - 1) / 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hn0 : (-(d.n : ℂ) / 6) ≠ 0 := by
    have hn : (d.n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr d.n_pos.ne'
    simp [hn]
  have hprod0 : (∏ χ : {χ : DirichletCharacter ℂ d.p // χ.Even ∧ χ ≠ 1},
      ((1 / 4 : ℂ) * χ.1.generalizedBernoulli 2)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun χ _ ↦ mul_ne_zero (by norm_num) ?_
    exact DirichletCharacter.generalizedBernoulli_two_ne_zero_of_prime d.hp χ.2.2 χ.2.1
  exact absurd hmap0 (mul_ne_zero (mul_ne_zero hpow hn0) hprod0)

/-! ### 4. Determinants of `J`, `matB`, `matA`, and `matDiv` (`main.tex:853-929`) -/

/-- Determinant of the `2n × 2n` block-diagonal matrix `J = diag(N, N)`. -/
theorem det_J_eq_det_matN_sq (d : PrimeData) :
    (Matrix.fromBlocks d.matN 0 0 d.matN).det = d.matN.det ^ 2 := by
  rw [Matrix.det_fromBlocks_zero₂₁, sq]

private def eRow (d : PrimeData) : Fin d.n ⊕ Fin d.n ≃ Fin (d.p - 2) ⊕ Unit where
  toFun
    | Sum.inl i => Sum.inl ⟨i.1, by have := d.two_mul_n; omega⟩
    | Sum.inr j =>
      if hj : j.1 = 0 then Sum.inr ()
      else Sum.inl ⟨d.n + j.1 - 1, by have := d.two_mul_n; omega⟩
  invFun
    | Sum.inl k =>
      if hk : k.1 < d.n then Sum.inl ⟨k.1, hk⟩
      else Sum.inr ⟨k.1 - d.n + 1, by have := d.two_mul_n; omega⟩
    | Sum.inr () => Sum.inr 0
  left_inv x := by
    rcases x with ⟨i, hi⟩ | ⟨j, hj⟩
    · simp [hi]
    · dsimp only
      split_ifs with h0
      · exact congrArg Sum.inr (Fin.ext h0.symm)
      · have hnot : ¬ d.n + j - 1 < d.n := by omega
        simp [hnot]
        omega
  right_inv y := by
    rcases y with ⟨k, hk⟩ | ⟨⟩
    · dsimp only
      split_ifs with hkn
      · rfl
      · have hne : k - d.n + 1 ≠ 0 := by omega
        simp
        omega
    · simp

private def eCol (d : PrimeData) : Fin d.n ⊕ Fin d.n ≃ Fin (d.p - 2) ⊕ Unit where
  toFun
    | Sum.inl i => Sum.inl ⟨i.1, by have := d.two_mul_n; omega⟩
    | Sum.inr j =>
      if hj : j.1 = d.n - 1 then Sum.inr ()
      else Sum.inl ⟨d.n + j.1, by have := d.two_mul_n; omega⟩
  invFun
    | Sum.inl k =>
      if hk : k.1 < d.n then Sum.inl ⟨k.1, hk⟩
      else Sum.inr ⟨k.1 - d.n, by have := d.two_mul_n; omega⟩
    | Sum.inr () => Sum.inr d.lastIdx
  left_inv x := by
    rcases x with ⟨i, hi⟩ | ⟨j, hj⟩
    · simp [hi]
    · dsimp only
      split_ifs with hlast
      · exact congrArg Sum.inr (Fin.ext (by simp [hlast]))
      · have hnot : ¬ d.n + j < d.n := by omega
        simp [hnot]
  right_inv y := by
    rcases y with ⟨k, hk⟩ | ⟨⟩
    · dsimp only
      split_ifs with hkn
      · rfl
      · have hne : k - d.n ≠ d.n - 1 := by have := d.two_mul_n; omega
        simp [hne]
        omega
    · simp

private theorem eRow_symm_inl_lt (d : PrimeData) {r : Fin (d.p - 2)} (hr : r.1 < d.n) :
    d.eRow.symm (Sum.inl r) = Sum.inl ⟨r.1, hr⟩ := by
  simp [eRow, hr]

private theorem eRow_symm_inl_ge (d : PrimeData) {r : Fin (d.p - 2)} (hr : ¬ r.1 < d.n) :
    d.eRow.symm (Sum.inl r) =
      Sum.inr ⟨r.1 - d.n + 1, by have := d.two_mul_n; omega⟩ := by
  simp [eRow, hr]

private theorem eCol_symm_inl_lt (d : PrimeData) {c : Fin (d.p - 2)} (hc : c.1 < d.n) :
    d.eCol.symm (Sum.inl c) = Sum.inl ⟨c.1, hc⟩ := by
  simp [eCol, hc]

private theorem eCol_symm_inl_ge (d : PrimeData) {c : Fin (d.p - 2)} (hc : ¬ c.1 < d.n) :
    d.eCol.symm (Sum.inl c) =
      Sum.inr ⟨c.1 - d.n, by have := d.two_mul_n; omega⟩ := by
  simp [eCol, hc]

private theorem coe_finRotate_of_pos {n : ℕ} (hn : 0 < n) (j : Fin n) :
    (finRotate n j : ℕ) = if j.1 = n - 1 then 0 else j.1 + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [coe_finRotate]
  by_cases hj : j = Fin.last m
  · have hj' : j.1 = m.succ - 1 := by rw [hj]; simp
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h, ite_eq_left_iff.mpr fun h ↦ absurd hj' h]
  · have hj' : j.1 ≠ m.succ - 1 := fun h ↦ hj (Fin.ext (by simpa using h))
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, ite_eq_right_iff.mpr fun h ↦ absurd h hj']

private theorem eCol_trans_eRow_symm (d : PrimeData) :
    d.eCol.trans d.eRow.symm = Equiv.sumCongr (Equiv.refl (Fin d.n)) (finRotate d.n) := by
  ext x
  rcases x with i | j
  · simp [eCol, eRow, i.isLt]
  · dsimp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr]
    have hrot := coe_finRotate_of_pos d.n_pos j
    by_cases hj : j.1 = d.n - 1
    · have heq : d.eCol (Sum.inr j) = Sum.inr () := by simp [eCol, hj]
      rw [heq]
      change (Sum.inr 0 : Fin d.n ⊕ Fin d.n) = Sum.inr (finRotate d.n j)
      congr 1
      apply Fin.ext
      simpa [hj] using hrot.symm
    · have heq : d.eCol (Sum.inr j) = Sum.inl ⟨d.n + j.1, by have := d.two_mul_n; omega⟩ := by
        simp [eCol, hj]
      have hnot : ¬ d.n + j.1 < d.n := by omega
      rw [heq, d.eRow_symm_inl_ge hnot]
      congr 1
      apply Fin.ext
      dsimp
      rw [hrot, ite_eq_right_iff.mpr fun h ↦ absurd h hj]
      omega

private theorem sign_eCol_trans_eRow_symm (d : PrimeData) :
    Equiv.Perm.sign (d.eCol.trans d.eRow.symm) = (-1 : ℤˣ) ^ (d.n - 1) := by
  rw [eCol_trans_eRow_symm, Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_refl, one_mul,
    sign_finRotate]

/-- Exact relation between `det J` and `det matB` (`main.tex:894-915`, repaired sign). -/
theorem det_J_eq_mul_det_matB (d : PrimeData) :
    (Matrix.fromBlocks d.matN 0 0 d.matN).det =
      (-1 : ℚ) ^ d.n * ((d.n : ℚ) ^ 2 / 3) * d.matB.det := by
  let J : Matrix (Fin d.n ⊕ Fin d.n) (Fin d.n ⊕ Fin d.n) ℚ :=
    Matrix.fromBlocks d.matN 0 0 d.matN
  let J₁ : Matrix (Fin d.n ⊕ Fin d.n) (Fin d.n ⊕ Fin d.n) ℚ :=
    J.updateRow (Sum.inr 0) (∑ r : Fin d.n ⊕ Fin d.n, J r)
  let J₂ : Matrix (Fin d.n ⊕ Fin d.n) (Fin d.n ⊕ Fin d.n) ℚ :=
    J₁.updateCol (Sum.inr d.lastIdx) (fun r ↦ ∑ c : Fin d.n ⊕ Fin d.n, J₁ r c)
  let row0 : Fin d.n ⊕ Fin d.n → ℚ :=
    fun c ↦ if c = Sum.inr d.lastIdx then (d.n : ℚ) / 6 else 1 / 12
  let J₂' : Matrix (Fin d.n ⊕ Fin d.n) (Fin d.n ⊕ Fin d.n) ℚ :=
    J₂.updateRow (Sum.inr 0) row0
  let J₃ : Matrix (Fin d.n ⊕ Fin d.n) (Fin d.n ⊕ Fin d.n) ℚ :=
    Matrix.of fun r c ↦ if r = Sum.inr 0 then J₂' (Sum.inr 0) c else J₂' r c + J₂' (Sum.inr 0) c
  have hsum_matN_col (j : Fin d.n) :
      ∑ i : Fin d.n, d.matN i j = -(d.n : ℚ) / 6 := by
    simp only [matN_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [Fintype.sum_equiv (Equiv.addRight j) (fun i ↦ d.bernA (i + j)) d.bernA (fun _ ↦ rfl),
      d.sum_bernA]
    ring
  have hsum_matN_row (i : Fin d.n) :
      ∑ j : Fin d.n, d.matN i j = -(d.n : ℚ) / 6 := by
    simp only [matN_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [Fintype.sum_equiv (Equiv.addLeft i) (fun j ↦ d.bernA (i + j)) d.bernA (fun _ ↦ rfl),
      d.sum_bernA]
    ring
  have hJ₁_det : J₁.det = J.det := by
    have h := Matrix.det_updateRow_sum J (Sum.inr 0) (fun _ ↦ (1 : ℚ))
    simpa [J₁] using h
  have hJ₁_row0 (c : Fin d.n ⊕ Fin d.n) : J₁ (Sum.inr 0) c = -(d.n : ℚ) / 6 := by
    change (∑ r : Fin d.n ⊕ Fin d.n, fun c' ↦ J r c') c = -(d.n : ℚ) / 6
    rw [Finset.sum_apply, Fintype.sum_sum_type]
    rcases c with j | j
    · simp only [J, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
        Finset.sum_const_zero, add_zero]
      exact hsum_matN_col j
    · simp only [J, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        Finset.sum_const_zero, zero_add]
      exact hsum_matN_col j
  have hJ₁_ne {r : Fin d.n ⊕ Fin d.n} (hr : r ≠ Sum.inr 0) (c : Fin d.n ⊕ Fin d.n) :
      J₁ r c = J r c := by
    simp [J₁, Matrix.updateRow_ne hr]
  have hJ₂_det : J₂.det = J₁.det := by
    have h := Matrix.det_updateCol_sum J₁ (Sum.inr d.lastIdx) (fun _ ↦ (1 : ℚ))
    simpa [J₂] using h
  have hJ₂_col_last (r : Fin d.n ⊕ Fin d.n) :
      J₂ r (Sum.inr d.lastIdx) =
        if r = Sum.inr 0 then (-2 * (d.n : ℚ)) * ((d.n : ℚ) / 6) else -(d.n : ℚ) / 6 := by
    simp only [J₂, Matrix.updateCol_self, Fintype.sum_sum_type]
    rcases r with i | i
    · have hne : (Sum.inl i : Fin d.n ⊕ Fin d.n) ≠ Sum.inr 0 := Sum.inl_ne_inr
      simp only [hne, ↓reduceIte, hJ₁_ne hne]
      simp only [J, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
        Finset.sum_const_zero, add_zero]
      exact hsum_matN_row i
    · by_cases hi : i = 0
      · subst hi
        simp only [↓reduceIte, hJ₁_row0, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring
      · have hne : (Sum.inr i : Fin d.n ⊕ Fin d.n) ≠ Sum.inr 0 := fun h ↦ hi (Sum.inr.inj h)
        simp only [hne, ↓reduceIte, hJ₁_ne hne]
        simp only [J, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
          Finset.sum_const_zero, zero_add]
        exact hsum_matN_row i
  have hJ₂_eq_smul : J₂ = J₂.updateRow (Sum.inr 0) ((-2 * (d.n : ℚ)) • row0) := by
    ext r c
    by_cases hr : r = Sum.inr 0
    · subst hr
      simp only [Matrix.updateRow_self, Pi.smul_apply, smul_eq_mul, row0]
      by_cases hc : c = Sum.inr d.lastIdx
      · subst hc; simp [hJ₂_col_last]
      · simp only [hc, ↓reduceIte]
        have hJ₂_c : J₂ (Sum.inr 0) c = J₁ (Sum.inr 0) c := by
          simp [J₂, Matrix.updateCol_ne hc]
        rw [hJ₂_c, hJ₁_row0]
        ring
    · simp [Matrix.updateRow_ne hr]
  have hJ₂_det' : J₂.det = (-2 * (d.n : ℚ)) * J₂'.det := by
    conv_lhs => rw [hJ₂_eq_smul]
    rw [Matrix.det_updateRow_smul]
  have hJ₃_det : J₃.det = J₂'.det := by
    refine Matrix.det_eq_of_forall_row_eq_smul_add_const
      (fun r ↦ if r = Sum.inr 0 then 0 else 1) (Sum.inr 0) (by simp) fun r c ↦ ?_
    by_cases hr : r = Sum.inr 0 <;> simp [J₃, hr]
  have hJ₃_inl_inl (i j : Fin d.n) :
      J₃ (Sum.inl i) (Sum.inl j) = d.bernA (i + j) := by
    have hr : (Sum.inl i : Fin d.n ⊕ Fin d.n) ≠ Sum.inr 0 := Sum.inl_ne_inr
    have hc : (Sum.inl j : Fin d.n ⊕ Fin d.n) ≠ Sum.inr d.lastIdx := Sum.inl_ne_inr
    simp only [J₃, Matrix.of_apply, hr, ↓reduceIte, J₂', Matrix.updateRow_ne hr,
      Matrix.updateRow_self, J₂, Matrix.updateCol_ne hc, hJ₁_ne hr, row0, hc]
    simp [J]
  have hJ₃_inl_inr_ne (i : Fin d.n) {j : Fin d.n} (hj : j ≠ d.lastIdx) :
      J₃ (Sum.inl i) (Sum.inr j) = 1 / 12 := by
    have hr : (Sum.inl i : Fin d.n ⊕ Fin d.n) ≠ Sum.inr 0 := Sum.inl_ne_inr
    have hc : (Sum.inr j : Fin d.n ⊕ Fin d.n) ≠ Sum.inr d.lastIdx := fun h ↦ hj (Sum.inr.inj h)
    simp only [J₃, Matrix.of_apply, hr, ↓reduceIte, J₂', Matrix.updateRow_ne hr,
      Matrix.updateRow_self, J₂, Matrix.updateCol_ne hc, hJ₁_ne hr, row0, hc]
    simp [J]
  have hJ₃_inr_inl_ne {i : Fin d.n} (hi : i ≠ 0) (j : Fin d.n) :
      J₃ (Sum.inr i) (Sum.inl j) = 1 / 12 := by
    have hr : (Sum.inr i : Fin d.n ⊕ Fin d.n) ≠ Sum.inr 0 := fun h ↦ hi (Sum.inr.inj h)
    have hc : (Sum.inl j : Fin d.n ⊕ Fin d.n) ≠ Sum.inr d.lastIdx := Sum.inl_ne_inr
    simp only [J₃, Matrix.of_apply, hr, ↓reduceIte, J₂', Matrix.updateRow_ne hr,
      Matrix.updateRow_self, J₂, Matrix.updateCol_ne hc, hJ₁_ne hr, row0, hc]
    simp [J]
  have hJ₃_inr_inr_ne {i j : Fin d.n} (hi : i ≠ 0) (hj : j ≠ d.lastIdx) :
      J₃ (Sum.inr i) (Sum.inr j) = d.bernA (i + j) := by
    have hr : (Sum.inr i : Fin d.n ⊕ Fin d.n) ≠ Sum.inr 0 := fun h ↦ hi (Sum.inr.inj h)
    have hc : (Sum.inr j : Fin d.n ⊕ Fin d.n) ≠ Sum.inr d.lastIdx := fun h ↦ hj (Sum.inr.inj h)
    simp only [J₃, Matrix.of_apply, hr, ↓reduceIte, J₂', Matrix.updateRow_ne hr,
      Matrix.updateRow_self, J₂, Matrix.updateCol_ne hc, hJ₁_ne hr, row0, hc]
    simp [J]
  have hJ₃_col_last (r : Fin d.n ⊕ Fin d.n) :
      J₃ r (Sum.inr d.lastIdx) = if r = Sum.inr 0 then (d.n : ℚ) / 6 else 0 := by
    by_cases hr : r = Sum.inr 0
    · subst hr
      simp [J₃, J₂', row0]
    · simp only [J₃, Matrix.of_apply, hr, ↓reduceIte, J₂', Matrix.updateRow_ne hr,
        Matrix.updateRow_self, hJ₂_col_last, row0]
      ring
  have hreindex_blocks :
      ∃ C : Matrix Unit (Fin (d.p - 2)) ℚ,
        J₃.reindex d.eRow d.eCol =
          Matrix.fromBlocks d.matB 0 C (Matrix.of fun _ _ ↦ (d.n : ℚ) / 6) := by
    refine ⟨Matrix.of fun _ c ↦ J₃ (Sum.inr 0) (d.eCol.symm (Sum.inl c)), ?_⟩
    ext r c
    rcases r with r | ⟨⟩ <;> rcases c with c | ⟨⟩
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁]
      by_cases hr : r.1 < d.n <;> by_cases hc : c.1 < d.n
      · rw [d.eRow_symm_inl_lt hr, d.eCol_symm_inl_lt hc, matB_def, Matrix.of_apply]
        simp only [hr, hc, ↓reduceDIte]
        exact hJ₃_inl_inl ⟨r.1, hr⟩ ⟨c.1, hc⟩
      · have hne : (⟨c.1 - d.n, by have := d.two_mul_n; omega⟩ : Fin d.n) ≠ d.lastIdx := by
          intro h
          have hv := congrArg Fin.val h
          dsimp at hv
          rw [val_lastIdx] at hv
          have := d.two_mul_n; have := c.isLt; omega
        rw [d.eRow_symm_inl_lt hr, d.eCol_symm_inl_ge hc, matB_def, Matrix.of_apply]
        simp only [hr, hc, ↓reduceDIte]
        exact hJ₃_inl_inr_ne ⟨r.1, hr⟩ hne
      · have hne : (⟨r.1 - d.n + 1, by have := d.two_mul_n; omega⟩ : Fin d.n) ≠ 0 := by
          intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
        rw [d.eRow_symm_inl_ge hr, d.eCol_symm_inl_lt hc, matB_def, Matrix.of_apply]
        simp only [hr, hc, ↓reduceDIte, ↓reduceIte]
        exact hJ₃_inr_inl_ne hne ⟨c.1, hc⟩
      · have hne_r : (⟨r.1 - d.n + 1, by have := d.two_mul_n; omega⟩ : Fin d.n) ≠ 0 := by
          intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
        have hne_c : (⟨c.1 - d.n, by have := d.two_mul_n; omega⟩ : Fin d.n) ≠ d.lastIdx := by
          intro h
          have hv := congrArg Fin.val h
          dsimp at hv
          rw [val_lastIdx] at hv
          have := d.two_mul_n; have := c.isLt; omega
        rw [d.eRow_symm_inl_ge hr, d.eCol_symm_inl_ge hc, matB_def, Matrix.of_apply]
        simp only [hr, hc, ↓reduceDIte, ↓reduceIte]
        exact hJ₃_inr_inr_ne hne_r hne_c
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply]
      have hcol : d.eCol.symm (Sum.inr ()) = Sum.inr d.lastIdx := rfl
      have hrow : d.eRow.symm (Sum.inl r) ≠ Sum.inr 0 := by
        intro h
        have h1 := congrArg d.eRow h
        rw [d.eRow.apply_symm_apply] at h1
        have h2 : d.eRow (Sum.inr 0) = Sum.inr () := by simp [eRow]
        rw [h2] at h1
        exact Sum.inl_ne_inr h1
      rw [hcol, hJ₃_col_last, ite_eq_right_iff.mpr fun h ↦ absurd h hrow]
    · simp [Matrix.reindex_apply, Matrix.submatrix_apply, eRow]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply]
      have hrow : d.eRow.symm (Sum.inr ()) = Sum.inr 0 := rfl
      have hcol : d.eCol.symm (Sum.inr ()) = Sum.inr d.lastIdx := rfl
      rw [hrow, hcol, hJ₃_col_last, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  obtain ⟨C, hblocks⟩ := hreindex_blocks
  have hdet_reindex : (J₃.reindex d.eRow d.eCol).det = (-1 : ℚ) ^ (d.n - 1) * J₃.det := by
    rw [Matrix.det_reindex, d.sign_eCol_trans_eRow_symm]
    simp
  have hdet_blocks : (J₃.reindex d.eRow d.eCol).det = d.matB.det * ((d.n : ℚ) / 6) := by
    rw [hblocks, Matrix.det_fromBlocks_zero₁₂]
    simp
  have hJ₃_eq : J₃.det = (-1 : ℚ) ^ (d.n - 1) * d.matB.det * ((d.n : ℚ) / 6) := by
    have hmul : (-1 : ℚ) ^ (d.n - 1) * J₃.det = d.matB.det * ((d.n : ℚ) / 6) :=
      hdet_reindex.symm.trans hdet_blocks
    have hsq : (-1 : ℚ) ^ (d.n - 1) * (-1 : ℚ) ^ (d.n - 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc J₃.det = ((-1 : ℚ) ^ (d.n - 1) * (-1 : ℚ) ^ (d.n - 1)) * J₃.det := by rw [hsq, one_mul]
      _ = (-1 : ℚ) ^ (d.n - 1) * ((-1 : ℚ) ^ (d.n - 1) * J₃.det) := by ring
      _ = (-1 : ℚ) ^ (d.n - 1) * d.matB.det * ((d.n : ℚ) / 6) := by rw [hmul]; ring
  have hpow_n : (-1 : ℚ) * (-1 : ℚ) ^ (d.n - 1) = (-1 : ℚ) ^ d.n := by
    have hn1 : d.n = d.n - 1 + 1 := (Nat.sub_add_cancel d.n_pos).symm
    conv_rhs => rw [hn1, pow_succ']
  calc J.det = J₁.det := hJ₁_det.symm
    _ = J₂.det := hJ₂_det.symm
    _ = (-2 * (d.n : ℚ)) * J₂'.det := hJ₂_det'
    _ = (-2 * (d.n : ℚ)) * J₃.det := by rw [hJ₃_det]
    _ = (-2 * (d.n : ℚ)) * ((-1 : ℚ) ^ (d.n - 1) * d.matB.det * ((d.n : ℚ) / 6)) := by
        rw [hJ₃_eq]
    _ = ((-1 : ℚ) * (-1 : ℚ) ^ (d.n - 1)) * ((d.n : ℚ) ^ 2 / 3) * d.matB.det := by ring
    _ = (-1 : ℚ) ^ d.n * ((d.n : ℚ) ^ 2 / 3) * d.matB.det := by rw [hpow_n]

/-- Exact complex determinant of `matB` (`main.tex:922`, repaired sign and square). -/
theorem det_matB (d : PrimeData) :
    (d.matB.map (algebraMap ℚ ℂ)).det =
      (-1 : ℂ) ^ d.n * (1 / 12 : ℂ) *
        (∏ᶠ χ : {χ : DirichletCharacter ℂ d.p // χ.Even ∧ χ ≠ 1},
          ((1 / 4 : ℂ) * χ.1.generalizedBernoulli 2)) ^ 2 := by
  have hJ1 := congrArg (algebraMap ℚ ℂ) d.det_J_eq_det_matN_sq
  have hJ2 := congrArg (algebraMap ℚ ℂ) d.det_J_eq_mul_det_matB
  have hJeq := hJ1.symm.trans hJ2
  simp only [map_mul, map_pow, map_neg, map_one, map_div₀, map_ofNat, eq_ratCast] at hJeq
  have hdetN : (d.matN.det : ℂ) = (d.matN.map (algebraMap ℚ ℂ)).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rfl
  rw [hdetN, d.det_matN] at hJeq
  have hsign : ((-1 : ℂ) ^ ((d.n - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hn0 : (d.n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr d.n_pos.ne'
  have hdetB : (d.matB.det : ℂ) = (d.matB.map (algebraMap ℚ ℂ)).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rfl
  rw [← hdetB]
  let P := ∏ᶠ χ : {χ : DirichletCharacter ℂ d.p // χ.Even ∧ χ ≠ 1},
    ((1 / 4 : ℂ) * χ.1.generalizedBernoulli 2)
  change (d.matB.det : ℂ) = (-1 : ℂ) ^ d.n * (1 / 12 : ℂ) * P ^ 2
  have hsq : (-1 : ℂ) ^ d.n * (-1 : ℂ) ^ d.n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hlin : (-1 : ℂ) ^ d.n * ((d.n : ℂ) ^ 2 / 3) * (d.matB.det : ℂ) =
      ((d.n : ℂ) ^ 2 / 36) * P ^ 2 := by
    calc (-1 : ℂ) ^ d.n * ((d.n : ℂ) ^ 2 / 3) * (d.matB.det : ℂ)
        = (((-1 : ℂ) ^ ((d.n - 1) / 2) * (-(d.n : ℂ) / 6) * P) ^ 2) := hJeq.symm
      _ = (((-1 : ℂ) ^ ((d.n - 1) / 2)) ^ 2) * ((-(d.n : ℂ) / 6) ^ 2) * P ^ 2 := by ring
      _ = ((d.n : ℂ) ^ 2 / 36) * P ^ 2 := by rw [hsign]; ring
  have hmul : (d.n : ℂ) ^ 2 * (d.matB.det : ℂ) =
      (d.n : ℂ) ^ 2 * ((-1 : ℂ) ^ d.n * (1 / 12 : ℂ) * P ^ 2) := by
    calc (d.n : ℂ) ^ 2 * (d.matB.det : ℂ)
        = 3 * (-1 : ℂ) ^ d.n * ((-1 : ℂ) ^ d.n * ((d.n : ℂ) ^ 2 / 3) * (d.matB.det : ℂ)) := by
          linear_combination -3 * (d.matB.det : ℂ) * (d.n : ℂ) ^ 2 / 3 * hsq
      _ = 3 * (-1 : ℂ) ^ d.n * (((d.n : ℂ) ^ 2 / 36) * P ^ 2) := by rw [hlin]
      _ = (d.n : ℂ) ^ 2 * ((-1 : ℂ) ^ d.n * (1 / 12 : ℂ) * P ^ 2) := by ring
  exact mul_left_cancel₀ (pow_ne_zero 2 hn0) hmul

/-- Exact determinant of the upper-triangular integer exponent matrix `A`: `det A = 12 * p^2`
(`main.tex:883`). -/
theorem det_matA (d : PrimeData) : d.matA.det = 12 * (d.p : ℤ) ^ 2 := by
  have htri : d.matA.IsUpperTriangular := by
    intro r c hcr
    have hcr' : c.1 < r.1 := hcr
    have h2n := d.two_mul_n
    have h2le := d.two_le_n
    rw [matA_def, Matrix.of_apply]
    split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 <;> try rfl
    all_goals omega
  rw [Matrix.det_of_isUpperTriangular htri]
  have hlast_lt : d.n - 1 < d.p - 2 := by have := d.two_mul_n; have := d.two_le_n; omega
  have htop_lt : d.p - 3 < d.p - 2 := by have := d.hp5; omega
  let idxLast : Fin (d.p - 2) := ⟨d.n - 1, hlast_lt⟩
  let idxTop : Fin (d.p - 2) := ⟨d.p - 3, htop_lt⟩
  have hne : idxTop ≠ idxLast := by
    intro h
    have hv := congrArg Fin.val h
    have := d.two_mul_n; have := d.two_le_n
    change d.p - 3 = d.n - 1 at hv
    omega
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idxLast),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ idxTop⟩)]
  have hAlast : d.matA idxLast idxLast = (d.p : ℤ) := by
    simp [matA_def, idxLast]
  have hAtop : d.matA idxTop idxTop = 12 * (d.p : ℤ) := by
    have h1 : ¬ d.p - 3 < d.n - 1 := by have := d.two_mul_n; have := d.two_le_n; omega
    have h2 : d.p - 3 ≠ d.n - 1 := by have := d.two_mul_n; have := d.two_le_n; omega
    simp [matA_def, idxTop, h1, h2]
  have hprod_one :
      (∏ i ∈ (Finset.univ.erase idxLast).erase idxTop, d.matA i i) = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have hi1 := Finset.mem_erase.mp hi
    have hi2 := Finset.mem_erase.mp hi1.2
    have hntop : i.1 ≠ d.p - 3 := fun h ↦ hi1.1 (Fin.ext h)
    have hnlast : i.1 ≠ d.n - 1 := fun h ↦ hi2.1 (Fin.ext h)
    have hlt : i.1 < d.p - 3 := by have := i.isLt; omega
    rw [matA_def, Matrix.of_apply]
    by_cases h1 : i.1 < d.n - 1
    · simp [h1]
    · simp [h1, hnlast, hlt]
  rw [hAlast, hAtop, hprod_one]
  ring

/-- Relation `(matDiv.det : ℚ) = (matA.det : ℚ) * matB.det`. -/
theorem det_matDiv_eq_mul (d : PrimeData) :
    (d.matDiv.det : ℚ) = (d.matA.det : ℚ) * d.matB.det := by
  rw [Int.cast_det, show (d.matDiv.map fun x : ℤ ↦ (x : ℚ)) = d.matDiv.map (Int.cast : ℤ → ℚ)
    from rfl, d.matDiv_map_ratCast, Matrix.det_transpose, Matrix.det_mul, ← Int.cast_det]

private theorem star_generalizedBernoulli_two (d : PrimeData) (χ : DirichletCharacter ℂ d.p) :
    star (χ.generalizedBernoulli 2) = (χ⁻¹).generalizedBernoulli 2 := by
  have hB (ψ : DirichletCharacter ℂ d.p) : ψ.generalizedBernoulli 2 = (d.p : ℂ) *
      ∑ a : ZMod d.p, ψ a *
        (((Polynomial.bernoulli 2).eval ((a.val : ℚ) / d.p) : ℚ) : ℂ) := by
    simpa using DirichletCharacter.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval ψ (le_refl 2)
  rw [hB χ, hB χ⁻¹, Complex.star_def, map_mul, Complex.conj_natCast, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_mul, ← Complex.star_def, MulChar.star_apply']
  have hreal : starRingEnd ℂ ((((Polynomial.bernoulli 2).eval ((a.val : ℚ) / d.p) : ℚ) : ℂ)) =
      (((Polynomial.bernoulli 2).eval ((a.val : ℚ) / d.p) : ℚ) : ℂ) := by
    rw [Complex.conj_eq_iff_im, ← Complex.ofReal_ratCast, Complex.ofReal_im]
  rw [Complex.star_def, hreal]

private theorem det_matDiv_eq_signed_takagi (d : PrimeData) :
    (d.matDiv.det : ℂ) = (-1 : ℂ) ^ d.n * CongruenceSubgroup.takagiCuspidalFormula d.p := by
  have h1 := congrArg (algebraMap ℚ ℂ) d.det_matDiv_eq_mul
  simp only [map_mul, eq_ratCast, d.det_matA, Int.cast_mul, Int.cast_ofNat,
    Int.cast_pow, Int.cast_natCast, Rat.cast_intCast, Rat.cast_ofNat,
    Rat.cast_pow, Rat.cast_natCast] at h1
  have hdetB : (d.matB.det : ℂ) = (d.matB.map (algebraMap ℚ ℂ)).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rfl
  rw [hdetB, d.det_matB] at h1
  rw [CongruenceSubgroup.takagiCuspidalFormula_def]
  calc (d.matDiv.det : ℂ)
      = 12 * (d.p : ℂ) ^ 2 *
          ((-1 : ℂ) ^ d.n * (1 / 12 : ℂ) *
            (∏ᶠ χ : {χ : DirichletCharacter ℂ d.p // χ.Even ∧ χ ≠ 1},
              ((1 / 4 : ℂ) * χ.1.generalizedBernoulli 2)) ^ 2) := h1
    _ = (-1 : ℂ) ^ d.n *
          ((d.p : ℂ) * ∏ᶠ χ : {χ : DirichletCharacter ℂ d.p // χ.Even ∧ χ ≠ 1},
            ((1 / 4 : ℂ) * χ.1.generalizedBernoulli 2)) ^ 2 := by ring

/-- `matDiv` is nonsingular (`main.tex:926`). -/
theorem det_matDiv_ne_zero (d : PrimeData) : d.matDiv.det ≠ 0 := by
  intro h0
  have h := d.det_matDiv_eq_signed_takagi
  rw [h0, Int.cast_zero] at h
  have hne : (-1 : ℂ) ^ d.n * CongruenceSubgroup.takagiCuspidalFormula d.p ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num))
      (CongruenceSubgroup.takagiCuspidalFormula_ne_zero_of_prime d.hp)
  exact hne h.symm

/-- Exact lattice-index identity (`main.tex:926`):
`|det matDiv| = takagiCuspidalFormula p` (`h_1(p)`). -/
theorem det_matDiv_natAbs (d : PrimeData) :
    (d.matDiv.det.natAbs : ℂ) = CongruenceSubgroup.takagiCuspidalFormula d.p := by
  have : Fintype {χ : DirichletCharacter ℂ d.p // χ.Even ∧ χ ≠ 1} :=
    Fintype.ofEquiv _ d.evenNeOneCharEquiv
  let invEquiv :
      {χ : DirichletCharacter ℂ d.p // χ.Even ∧ χ ≠ 1} ≃
        {χ : DirichletCharacter ℂ d.p // χ.Even ∧ χ ≠ 1} :=
    { toFun := fun χ ↦ ⟨χ.1⁻¹, by
        change χ.1⁻¹ (-1 : ZMod d.p) = 1
        rw [MulChar.inv_apply_eq_inv', χ.2.1, inv_one],
        fun h ↦ χ.2.2 (inv_eq_one.mp h)⟩
      invFun := fun χ ↦ ⟨χ.1⁻¹, by
        change χ.1⁻¹ (-1 : ZMod d.p) = 1
        rw [MulChar.inv_apply_eq_inv', χ.2.1, inv_one],
        fun h ↦ χ.2.2 (inv_eq_one.mp h)⟩
      left_inv := fun _ ↦ Subtype.ext (inv_inv _)
      right_inv := fun _ ↦ Subtype.ext (inv_inv _) }
  let P : ℂ := ∏ χ : {χ : DirichletCharacter ℂ d.p // χ.Even ∧ χ ≠ 1},
    ((1 / 4 : ℂ) * χ.1.generalizedBernoulli 2)
  have hstarP : star P = P := by
    change star (∏ χ : {χ : DirichletCharacter ℂ d.p // χ.Even ∧ χ ≠ 1},
      ((1 / 4 : ℂ) * χ.1.generalizedBernoulli 2)) = _
    rw [Complex.star_def, map_prod]
    have hterm : ∀ χ : {χ : DirichletCharacter ℂ d.p // χ.Even ∧ χ ≠ 1},
        starRingEnd ℂ ((1 / 4 : ℂ) * χ.1.generalizedBernoulli 2) =
          (1 / 4 : ℂ) * (invEquiv χ).1.generalizedBernoulli 2 := fun χ ↦ by
      rw [map_mul, ← Complex.star_def, star_generalizedBernoulli_two]
      have h4 : star (1 / 4 : ℂ) = (1 / 4 : ℂ) := by
        rw [Complex.star_def, Complex.conj_eq_iff_im]; norm_num
      rw [h4]
      rfl
    simp_rw [hterm]
    exact Fintype.prod_equiv invEquiv _ _ fun _ ↦ rfl
  have hP_im : P.im = 0 := Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hstarP)
  have hP_real : P = (P.re : ℂ) := Complex.ext rfl (by simp [hP_im])
  have htak_real : CongruenceSubgroup.takagiCuspidalFormula d.p =
      ((((d.p : ℝ) * P.re) ^ 2 : ℝ) : ℂ) := by
    rw [CongruenceSubgroup.takagiCuspidalFormula_def, finprod_eq_prod_of_fintype]
    change ((d.p : ℂ) * P) ^ 2 = _
    rw [hP_real]
    push_cast
    rfl
  have hsign : (d.matDiv.det : ℂ) = (-1 : ℂ) ^ d.n * CongruenceSubgroup.takagiCuspidalFormula d.p :=
    d.det_matDiv_eq_signed_takagi
  have hpos_c : ((((-1 : ℤ) ^ d.n * d.matDiv.det : ℤ) : ℂ)) =
      ((((d.p : ℝ) * P.re) ^ 2 : ℝ) : ℂ) := by
    have hsq : (-1 : ℂ) ^ d.n * (-1 : ℂ) ^ d.n = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc ((((-1 : ℤ) ^ d.n * d.matDiv.det : ℤ) : ℂ))
        = (-1 : ℂ) ^ d.n * (d.matDiv.det : ℂ) := by push_cast; rfl
      _ = (-1 : ℂ) ^ d.n * ((-1 : ℂ) ^ d.n * CongruenceSubgroup.takagiCuspidalFormula d.p) := by
          rw [hsign]
      _ = CongruenceSubgroup.takagiCuspidalFormula d.p := by
          rw [← mul_assoc, hsq, one_mul]
      _ = ((((d.p : ℝ) * P.re) ^ 2 : ℝ) : ℂ) := htak_real
  have hpos_r : (((-1 : ℤ) ^ d.n * d.matDiv.det : ℤ) : ℝ) = ((d.p : ℝ) * P.re) ^ 2 := by
    exact_mod_cast congrArg Complex.re hpos_c
  have hnonneg : (0 : ℤ) ≤ (-1 : ℤ) ^ d.n * d.matDiv.det := by
    exact_mod_cast (by rw [hpos_r]; exact sq_nonneg _ :
      (0 : ℝ) ≤ (((-1 : ℤ) ^ d.n * d.matDiv.det : ℤ) : ℝ))
  have hnatAbs : (d.matDiv.det.natAbs : ℤ) = (-1 : ℤ) ^ d.n * d.matDiv.det := by
    calc (d.matDiv.det.natAbs : ℤ)
        = ((-1 : ℤ) ^ d.n * d.matDiv.det).natAbs := by
          rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul]
      _ = (-1 : ℤ) ^ d.n * d.matDiv.det := Int.natAbs_of_nonneg hnonneg
  have hnatAbsC : (d.matDiv.det.natAbs : ℂ) = (((-1 : ℤ) ^ d.n * d.matDiv.det : ℤ) : ℂ) := by
    have h := congrArg (Int.cast : ℤ → ℂ) hnatAbs
    simpa only [Int.cast_natCast] using h
  rw [hnatAbsC, hpos_c, htak_real]

/-! ### 5. Invertibility and Explicit Inverse of `matM` (§8) -/

/-- The complex Fourier inverse entry
$b_j = \frac{4}{n} \sum_{i=0}^{n-1} (\omega^{ji} B_{2, i})^{-1}$ from `main.tex:1337`. -/
noncomputable def bernBComplex (d : PrimeData) (j : Fin d.n) : ℂ :=
  (4 : ℂ) / d.n *
    ∑ i : Fin d.n,
      ((Matrix.circulantRoot d.n 1) ^ ((j : ℕ) * (i : ℕ)) *
        (d.evenCharEquiv i).1.generalizedBernoulli 2)⁻¹

theorem bernBComplex_def (d : PrimeData) (j : Fin d.n) :
    d.bernBComplex j =
      (4 : ℂ) / d.n *
        ∑ i : Fin d.n,
          ((Matrix.circulantRoot d.n 1) ^ ((j : ℕ) * (i : ℕ)) *
            (d.evenCharEquiv i).1.generalizedBernoulli 2)⁻¹ := by rfl

theorem bernBComplex_eq_fourier (d : PrimeData) (j : Fin d.n) :
    d.bernBComplex j =
      (d.n : ℂ)⁻¹ *
        ∑ i : Fin d.n,
          (Matrix.eigenval (fun k ↦ (d.bernA k : ℂ)) (Matrix.circulantRoot d.n 1) i)⁻¹ *
            ((Matrix.circulantRoot d.n 1)⁻¹) ^ ((i : ℕ) * (j : ℕ)) := by
  rw [bernBComplex_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eigenval_bernA_eq_generalizedBernoulli, _root_.mul_inv_rev, _root_.mul_inv_rev,
    inv_pow, mul_comm (j : ℕ) (i : ℕ)]
  have h4 : ((1 / 4 : ℂ))⁻¹ = 4 := by norm_num
  rw [h4]
  ring

/-- `matM` has nonzero determinant. -/
theorem det_matM_ne_zero (d : PrimeData) : d.matM.det ≠ 0 := by
  intro h0
  have hmap0 : (d.matM.map (algebraMap ℚ ℂ)).det = 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
  have hmat : d.matM.map (algebraMap ℚ ℂ) = Matrix.antiCirculant (fun k ↦ (d.bernA k : ℂ)) := by
    rw [d.matM_def, Matrix.map_antiCirculant]; rfl
  rw [hmat, Matrix.det_antiCirculant,
    Matrix.det_rowCirculant_eq_prod_eval (Matrix.isPrimitiveRoot_circulantRoot_one d.n)] at hmap0
  simp_rw [← Matrix.eigenval_eq_eval_circulantPoly] at hmap0
  have hne : (-1 : ℂ) ^ ((d.n - 1) / 2) *
      ∏ j : Fin d.n,
        Matrix.eigenval (fun k ↦ (d.bernA k : ℂ)) (Matrix.circulantRoot d.n 1) j ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ d.eigenval_bernA_ne_zero j)
  exact hne hmap0

/-- `matM` is invertible over `ℚ` (`main.tex:1340`). -/
theorem isUnit_matM (d : PrimeData) : IsUnit d.matM :=
  (Matrix.isUnit_iff_isUnit_det d.matM).mpr d.det_matM_ne_zero.isUnit

/-- The rational inverse coefficients `b_j ∈ ℚ` defined as `d.matM⁻¹ 0 (-j)`. -/
noncomputable def bernB (d : PrimeData) (j : Fin d.n) : ℚ :=
  d.matM⁻¹ 0 (-j)

theorem bernB_def (d : PrimeData) (j : Fin d.n) :
    d.bernB j = d.matM⁻¹ 0 (-j) := by rfl

private theorem map_inv_matM_eq (d : PrimeData) :
    d.matM⁻¹.map (algebraMap ℚ ℂ) = Matrix.antiCirculant (fun j ↦ d.bernBComplex (-j)) := by
  have hmul : d.matM * d.matM⁻¹ = 1 := Matrix.mul_nonsing_inv d.matM d.det_matM_ne_zero.isUnit
  have hmulC : d.matM.map (algebraMap ℚ ℂ) * d.matM⁻¹.map (algebraMap ℚ ℂ) = 1 := by
    have h := congrArg (RingHom.mapMatrix (algebraMap ℚ ℂ)) hmul
    simpa only [RingHom.mapMatrix_apply, map_mul, map_one] using h
  have hinvC : d.matM⁻¹.map (algebraMap ℚ ℂ) = (d.matM.map (algebraMap ℚ ℂ))⁻¹ :=
    (Matrix.inv_eq_right_inv hmulC).symm
  have hmat : d.matM.map (algebraMap ℚ ℂ) = Matrix.antiCirculant (fun k ↦ (d.bernA k : ℂ)) := by
    rw [d.matM_def, Matrix.map_antiCirculant]; rfl
  rw [hinvC, hmat, Matrix.inv_antiCirculant_of_eigenval_ne_zero
    (Matrix.isPrimitiveRoot_circulantRoot_one d.n) d.eigenval_bernA_ne_zero]
  congr 1
  ext j
  exact (d.bernBComplex_eq_fourier (-j)).symm

/-- Casting `d.bernB j : ℚ` to `ℂ` recovers `d.bernBComplex j`. -/
theorem bernB_cast_complex (d : PrimeData) (j : Fin d.n) :
    (d.bernB j : ℂ) = d.bernBComplex j := by
  have h := congrFun (congrFun d.map_inv_matM_eq 0) (-j)
  simpa [bernB_def] using h

/-- Rationality of `b_j` (`main.tex:1340-1345`, `1409`): every `d.bernBComplex j` is rational. -/
theorem bernB_mem_rat (d : PrimeData) (j : Fin d.n) :
    ∃ b : ℚ, (b : ℂ) = d.bernBComplex j :=
  ⟨d.bernB j, d.bernB_cast_complex j⟩

/-- Explicit inverse of `matM` (`main.tex:1343`):
`M⁻¹ = Circ(b_0, b_{n-1}, ..., b_1) = antiCirculant (fun j ↦ b (-j))`. -/
theorem inv_matM (d : PrimeData) :
    d.matM⁻¹ = Matrix.antiCirculant (fun j ↦ d.bernB (-j)) := by
  ext i j
  apply Rat.cast_injective (α := ℂ)
  have h1 := congrFun (congrFun d.map_inv_matM_eq i) j
  simpa [bernB_cast_complex] using h1

@[simp]
theorem inv_matM_apply (d : PrimeData) (i j : Fin d.n) :
    d.matM⁻¹ i j = d.bernB (-(i + j)) := by
  rw [inv_matM, Matrix.antiCirculant_apply]

/-- Explicit coordinate formula for `d.matM⁻¹ *ᵥ v` (`main.tex:1340-1345`). -/
theorem inv_matM_mulVec_apply (d : PrimeData) (v : Fin d.n → ℚ) (i : Fin d.n) :
    (d.matM⁻¹ *ᵥ v) i = ∑ j : Fin d.n, d.bernB (-(i + j)) * v j := by
  simp only [mulVec, dotProduct, inv_matM_apply]

/-- The entries `d.bernB j` sum to `-12 / n`. -/
theorem sum_bernB (d : PrimeData) : ∑ j : Fin d.n, d.bernB j = -12 / (d.n : ℚ) := by
  have hmul : d.matM *ᵥ (fun _ : Fin d.n ↦ (1 : ℚ)) =
      fun _ ↦ -(d.n : ℚ) / 12 := by
    ext i
    simp only [mulVec, dotProduct, matM_apply, mul_one]
    rw [Fintype.sum_equiv (Equiv.addLeft i) (fun j ↦ d.bernA (i + j)) d.bernA (fun _ ↦ rfl),
      d.sum_bernA]
  have hinv := congrArg (d.matM⁻¹ *ᵥ ·) hmul
  rw [mulVec_mulVec, Matrix.nonsing_inv_mul d.matM d.det_matM_ne_zero.isUnit, one_mulVec] at hinv
  have h0 := congrFun hinv 0
  simp only [mulVec, dotProduct, inv_matM_apply, zero_add] at h0
  rw [← Finset.sum_mul,
    Fintype.sum_equiv (Equiv.neg (Fin d.n)) (fun j ↦ d.bernB (-j)) d.bernB (fun _ ↦ rfl)] at h0
  have hn : (d.n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d.n_pos.ne'
  field_simp [hn]
  linarith [h0]

/-- `matM⁻¹` also preserves the zero-sum hyperplane (`main.tex:1329-1333`). -/
theorem sum_inv_matM_mulVec_eq_zero (d : PrimeData) {v : Fin d.n → ℚ}
    (hv : ∑ i : Fin d.n, v i = 0) :
    ∑ i : Fin d.n, (d.matM⁻¹ *ᵥ v) i = 0 := by
  simp_rw [inv_matM_mulVec_apply]
  rw [Finset.sum_comm]
  have hterm : ∀ j : Fin d.n, (∑ i : Fin d.n, d.bernB (-(i + j)) * v j) =
      (-12 / (d.n : ℚ)) * v j := fun j ↦ by
    rw [← Finset.sum_mul,
      Fintype.sum_equiv ((Equiv.addRight j).trans (Equiv.neg (Fin d.n)))
        (fun i ↦ d.bernB (-(i + j))) d.bernB (fun _ ↦ rfl),
      d.sum_bernB]
  simp_rw [hterm, ← Finset.mul_sum, hv, mul_zero]

end PrimeData

end Papers.arxiv_2502_04084
