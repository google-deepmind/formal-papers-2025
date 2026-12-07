module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Cornillault, Samuel Belliard,
   "Modified rational six vertex model on a rectangular lattice : new formula, homogeneous and
   thermodynamic limits", arXiv:2509.11797, https://arxiv.org/abs/2509.11797v3, DOI:
   https://doi.org/10.21468/SciPostPhys.20.3.076. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.VandermondeDividedDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2509_11797.AppendixCDeriv

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.Basic

/-!
# Divided-Difference Recurrence, Discrete Leibniz Rule, and Homogeneous Limits

This module develops the Lagrange divided-difference tools required for the homogeneous limit in
Section 2.1 of Cornillault–Belliard (`arXiv:2509.11797v3`, lines 483–502) in Lean under standard
Lean axioms:

1. Exact divided-difference evaluation for `(z + A)⁻¹` (`dividedDiffEval_inv_add`).
2. Newton divided-difference recurrence (`dividedDiffEval_Icc_newton`) and discrete Leibniz rule
   (`dividedDiffEval_Icc_mul`) on integer intervals `Finset.Icc a b`.
3. Convergence of iterated divided differences of products of shifted reciprocals as nodes and
   shifts coalesce (`tendsto_dividedDiffEval_Icc_prod_inv_add`).
4. Nontriviality (`NeBot`) of the full punctured distinct-nodes filter (`neBot_nhdsWithin_distinct`)
   and homogeneous limits for `φ_β(s + z)` (`tendsto_dividedDiffEval_phiBeta_add`) and `ψ_k`
   (`iteratedDeriv_psiPoly`, `tendsto_dividedDiffEval_psiPoly`).

## Source correspondence

- Section 2.1 (`arXiv:2509.11797v3`, lines 483–502): `dividedDiffEval_inv_add`,
  `dividedDiffEval_Icc_newton`, `dividedDiffEval_Icc_mul`,
  `tendsto_dividedDiffEval_Icc_prod_inv_add`, `neBot_nhdsWithin_distinct`,
  `tendsto_dividedDiffEval_phiBeta_add`, `iteratedDeriv_psiPoly`, `tendsto_dividedDiffEval_psiPoly`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Topology

namespace Papers.arxiv_2509_11797

/-- Divided difference of `z ↦ (z + A)⁻¹` over any nonempty finite set `s` with injective
nodes `w` avoiding `-A`. -/
theorem dividedDiffEval_inv_add {ι K : Type*} [Field K] [DecidableEq ι] {s : Finset ι}
    (hs : s.Nonempty) {w : ι → K} (hw : Set.InjOn w s) (A : K) (hA : ∀ t ∈ s, w t + A ≠ 0) :
    Finset.dividedDiffEval s w (fun z ↦ (z + A)⁻¹) =
      (-1 : K) ^ (s.card - 1) * ∏ t ∈ s, (w t + A)⁻¹ := by
  have hinterp : Lagrange.interpolate s w (fun _ ↦ (1 : K)) = 1 := by
    refine Polynomial.eq_of_degrees_lt_of_eval_index_eq s hw
      (Lagrange.degree_interpolate_lt _ hw) ?_ ?_
    · rw [Polynomial.degree_one]
      exact WithBot.coe_lt_coe.mpr hs.card_pos
    · intro i hi
      rw [Lagrange.eval_interpolate_at_node _ hw hi, Polynomial.eval_one]
  have heval := congr_arg (Polynomial.eval (-A)) hinterp
  rw [Polynomial.eval_one, Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at heval
  have hterm : ∀ k ∈ s, (Polynomial.C (1 : K) * Lagrange.basis s w k).eval (-A) =
      (-1 : K) ^ (s.card - 1) * (∏ t ∈ s, (w t + A)) *
        ((w k + A)⁻¹ / ∏ l ∈ s.erase k, (w k - w l)) := by
    intro k hk
    rw [Polynomial.eval_mul, Polynomial.eval_C, one_mul, Lagrange.basis, Polynomial.eval_prod]
    have hcard : (s.erase k).card = s.card - 1 := Finset.card_erase_of_mem hk
    have hfac : (∏ l ∈ s.erase k, (Lagrange.basisDivisor (w k) (w l)).eval (-A)) =
        (-1 : K) ^ (s.card - 1) * (∏ l ∈ s.erase k, (w l + A)) /
          ∏ l ∈ s.erase k, (w k - w l) := by
      have hdiv : ∀ l ∈ s.erase k, (Lagrange.basisDivisor (w k) (w l)).eval (-A) =
          ((-1 : K) * (w l + A)) / (w k - w l) := by
        intro l _
        simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_sub, Polynomial.eval_X]
        ring
      rw [Finset.prod_congr rfl hdiv, Finset.prod_div_distrib, Finset.prod_mul_distrib,
        Finset.prod_const, hcard]
    have hprod_erase : ∏ l ∈ s.erase k, (w l + A) = (∏ t ∈ s, (w t + A)) * (w k + A)⁻¹ := by
      have hmul := Finset.mul_prod_erase s (fun t ↦ w t + A) hk
      rw [← hmul]
      field_simp [hA k hk]
    rw [hfac, hprod_erase]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at heval
  have hprod_ne : (∏ t ∈ s, (w t + A)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hA
  have hsign : (-1 : K) ^ (s.card - 1) * (-1 : K) ^ (s.card - 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hsum_eq : (∑ k ∈ s, (w k + A)⁻¹ / ∏ l ∈ s.erase k, (w k - w l)) =
      Finset.dividedDiffEval s w (fun z ↦ (z + A)⁻¹) :=
    (Finset.dividedDiffEval_def s w (fun z ↦ (z + A)⁻¹)).symm
  rw [hsum_eq] at heval
  have hc : ((-1 : K) ^ (s.card - 1) * (∏ t ∈ s, (w t + A))⁻¹) *
      ((-1 : K) ^ (s.card - 1) * ∏ t ∈ s, (w t + A)) = 1 := by
    calc
      _ = ((-1 : K) ^ (s.card - 1) * (-1 : K) ^ (s.card - 1)) *
            ((∏ t ∈ s, (w t + A))⁻¹ * ∏ t ∈ s, (w t + A)) := by ring
      _ = 1 := by rw [hsign, inv_mul_cancel₀ hprod_ne, mul_one]
  calc
    Finset.dividedDiffEval s w (fun z ↦ (z + A)⁻¹)
        = (((-1 : K) ^ (s.card - 1) * (∏ t ∈ s, (w t + A))⁻¹) *
            ((-1 : K) ^ (s.card - 1) * ∏ t ∈ s, (w t + A))) *
              Finset.dividedDiffEval s w (fun z ↦ (z + A)⁻¹) := by
          rw [hc, one_mul]
    _ = ((-1 : K) ^ (s.card - 1) * (∏ t ∈ s, (w t + A))⁻¹) *
            (((-1 : K) ^ (s.card - 1) * ∏ t ∈ s, (w t + A)) *
              Finset.dividedDiffEval s w (fun z ↦ (z + A)⁻¹)) := by ring
    _ = ((-1 : K) ^ (s.card - 1) * (∏ t ∈ s, (w t + A))⁻¹) * 1 := by rw [heval]
    _ = (-1 : K) ^ (s.card - 1) * ∏ t ∈ s, (w t + A)⁻¹ := by
          rw [mul_one, Finset.prod_inv_distrib]

/-- Newton divided-difference recurrence on integer intervals `Finset.Icc a b`. -/
theorem dividedDiffEval_Icc_newton {K : Type*} [Field K] {a b : ℕ} (hab : a < b) {x : ℕ → K}
    (hx : Set.InjOn x (Finset.Icc a b)) (f : K → K) :
    (x b - x a) * Finset.dividedDiffEval (Finset.Icc a b) x f =
      Finset.dividedDiffEval (Finset.Icc (a + 1) b) x f -
        Finset.dividedDiffEval (Finset.Icc a (b - 1)) x f := by
  let mid : Finset ℕ := Finset.Icc (a + 1) (b - 1)
  have hIcc_ab : Finset.Icc a b = insert a (insert b mid) := by
    ext k; simp only [mid, Finset.mem_insert, Finset.mem_Icc]; omega
  have hIcc_right : Finset.Icc (a + 1) b = insert b mid := by
    ext k; simp only [mid, Finset.mem_insert, Finset.mem_Icc]; omega
  have hIcc_left : Finset.Icc a (b - 1) = insert a mid := by
    ext k; simp only [mid, Finset.mem_insert, Finset.mem_Icc]; omega
  have hab_ne : a ≠ b := hab.ne
  have ha_mid : a ∉ mid := by simp [mid]
  have hb_mid : b ∉ mid := by simp only [mid, Finset.mem_Icc]; omega
  have ha_right : a ∉ insert b mid := by simp [hab_ne, ha_mid]
  have ha_mem : a ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨le_rfl, hab.le⟩
  have hb_mem : b ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨hab.le, le_rfl⟩
  have hxab : x b - x a ≠ 0 := sub_ne_zero.mpr (fun h ↦ hab_ne.symm (hx hb_mem ha_mem h))
  have hxba : x a - x b ≠ 0 := sub_ne_zero.mpr (fun h ↦ hab_ne (hx ha_mem hb_mem h))
  have herase_a_ab : (insert a (insert b mid)).erase a = insert b mid :=
    Finset.erase_insert ha_right
  have herase_b_ab : (insert b mid).erase b = mid := Finset.erase_insert hb_mid
  have herase_a_left : (insert a mid).erase a = mid := Finset.erase_insert ha_mid
  have hterm_mid : ∀ k ∈ mid,
      (x b - x a) * (f (x k) / ∏ l ∈ (Finset.Icc a b).erase k, (x k - x l)) =
        f (x k) / ∏ l ∈ (Finset.Icc (a + 1) b).erase k, (x k - x l) -
          f (x k) / ∏ l ∈ (Finset.Icc a (b - 1)).erase k, (x k - x l) := by
    intro k hk
    have hk_mem : k ∈ Finset.Icc a b := by
      simp only [mid, Finset.mem_Icc] at hk ⊢; omega
    have hka : k ≠ a := by simp only [mid, Finset.mem_Icc] at hk; omega
    have hkb : k ≠ b := by simp only [mid, Finset.mem_Icc] at hk; omega
    have hxka : x k - x a ≠ 0 := sub_ne_zero.mpr (fun h ↦ hka (hx hk_mem ha_mem h))
    have hxkb : x k - x b ≠ 0 := sub_ne_zero.mpr (fun h ↦ hkb (hx hk_mem hb_mem h))
    have her_ab : (Finset.Icc a b).erase k = insert a (insert b (mid.erase k)) := by
      rw [hIcc_ab, Finset.erase_insert_of_ne hka.symm, Finset.erase_insert_of_ne hkb.symm]
    have her_right : (Finset.Icc (a + 1) b).erase k = insert b (mid.erase k) := by
      rw [hIcc_right, Finset.erase_insert_of_ne hkb.symm]
    have her_left : (Finset.Icc a (b - 1)).erase k = insert a (mid.erase k) := by
      rw [hIcc_left, Finset.erase_insert_of_ne hka.symm]
    have ha_not : a ∉ insert b (mid.erase k) := by
      simp only [Finset.mem_insert, Finset.mem_erase, hab_ne, false_or]
      exact fun h ↦ ha_mid h.2
    have hb_not : b ∉ mid.erase k := fun h ↦ hb_mid (Finset.mem_of_mem_erase h)
    have ha_not2 : a ∉ mid.erase k := fun h ↦ ha_mid (Finset.mem_of_mem_erase h)
    rw [her_ab, her_right, her_left, Finset.prod_insert ha_not, Finset.prod_insert hb_not,
      Finset.prod_insert ha_not2]
    have hdiff : x b - x a = (x k - x a) - (x k - x b) := by ring
    rw [hdiff]
    field_simp [hxka, hxkb]
  rw [Finset.dividedDiffEval_def, Finset.dividedDiffEval_def, Finset.dividedDiffEval_def,
    Finset.mul_sum]
  conv_lhs => rw [hIcc_ab, Finset.sum_insert ha_right, Finset.sum_insert hb_mid,
    herase_a_ab, Finset.prod_insert hb_mid,
    show (insert a (insert b mid)).erase b = insert a mid by
      ext k; simp only [mid, Finset.mem_erase, Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.prod_insert ha_mid]
  conv_rhs => rw [hIcc_right, Finset.sum_insert hb_mid, herase_b_ab,
    hIcc_left, Finset.sum_insert ha_mid, herase_a_left]
  have hmid_ab : ∀ k ∈ mid,
      (x b - x a) * (f (x k) / ∏ l ∈ (insert a (insert b mid)).erase k, (x k - x l)) =
        f (x k) / ∏ l ∈ (insert b mid).erase k, (x k - x l) -
          f (x k) / ∏ l ∈ (insert a mid).erase k, (x k - x l) := by
    intro k hk
    have h := hterm_mid k hk
    rwa [hIcc_ab, hIcc_right, hIcc_left] at h
  have hterm_a : (x b - x a) * (f (x a) / ((x a - x b) * ∏ l ∈ mid, (x a - x l))) =
      -(f (x a) / ∏ l ∈ mid, (x a - x l)) := by
    have hneg : x b - x a = -(x a - x b) := by ring
    rw [hneg]
    field_simp [hxba]
  have hterm_b : (x b - x a) * (f (x b) / ((x b - x a) * ∏ l ∈ mid, (x b - x l))) =
      f (x b) / ∏ l ∈ mid, (x b - x l) := by
    field_simp [hxab]
  rw [hterm_a, hterm_b, Finset.sum_congr rfl hmid_ab, Finset.sum_sub_distrib]
  ring

/-- Discrete Leibniz rule for Lagrange divided differences on integer intervals `Finset.Icc a b`.
-/
theorem dividedDiffEval_Icc_mul {K : Type*} [Field K] {a b : ℕ} (hab : a ≤ b) {x : ℕ → K}
    (hx : Set.InjOn x (Finset.Icc a b)) (f g : K → K) :
    Finset.dividedDiffEval (Finset.Icc a b) x (fun z ↦ f z * g z) =
      ∑ k ∈ Finset.Icc a b,
        Finset.dividedDiffEval (Finset.Icc a k) x f *
          Finset.dividedDiffEval (Finset.Icc k b) x g := by
  have hgen : ∀ (d a b : ℕ), b - a = d → a ≤ b → Set.InjOn x (Finset.Icc a b) →
      Finset.dividedDiffEval (Finset.Icc a b) x (fun z ↦ f z * g z) =
        ∑ k ∈ Finset.Icc a b,
          Finset.dividedDiffEval (Finset.Icc a k) x f *
            Finset.dividedDiffEval (Finset.Icc k b) x g := by
    intro d
    induction d with
    | zero =>
      intro a b hsub hab' _
      have heq : a = b := by omega
      subst heq
      simp
    | succ d ih =>
      intro a b hsub hab' hx'
      have hlt : a < b := by omega
      have ha_mem : a ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨le_rfl, hab'⟩
      have hb_mem : b ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨hab', le_rfl⟩
      have hxba : x b - x a ≠ 0 := sub_ne_zero.mpr (fun h ↦ hlt.ne.symm (hx' hb_mem ha_mem h))
      have hIcc_l : Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := by
        ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hIcc_r : Finset.Icc a b = insert b (Finset.Icc a (b - 1)) := by
        ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have ha_not : a ∉ Finset.Icc (a + 1) b := by simp
      have hb_not : b ∉ Finset.Icc a (b - 1) := by simp only [Finset.mem_Icc]; omega
      have hsub1 : Finset.Icc (a + 1) b ⊆ Finset.Icc a b := fun k hk ↦ by
        simp only [Finset.mem_Icc] at hk ⊢; omega
      have hsub2 : Finset.Icc a (b - 1) ⊆ Finset.Icc a b := fun k hk ↦ by
        simp only [Finset.mem_Icc] at hk ⊢; omega
      have h1 : (∑ k ∈ Finset.Icc a b,
          ((x k - x a) * Finset.dividedDiffEval (Finset.Icc a k) x f) *
            Finset.dividedDiffEval (Finset.Icc k b) x g) =
          (∑ k ∈ Finset.Icc (a + 1) b,
            Finset.dividedDiffEval (Finset.Icc (a + 1) k) x f *
              Finset.dividedDiffEval (Finset.Icc k b) x g) -
          ∑ k ∈ Finset.Icc (a + 1) b,
            Finset.dividedDiffEval (Finset.Icc a (k - 1)) x f *
              Finset.dividedDiffEval (Finset.Icc k b) x g := by
        rw [hIcc_l, Finset.sum_insert ha_not, sub_self, zero_mul, zero_mul, zero_add,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_gt : a < k := (Finset.mem_Icc.mp hk).1
        have hsub_ak : Finset.Icc a k ⊆ Finset.Icc a b := fun t ht ↦ by
          simp only [Finset.mem_Icc] at hk ht ⊢; omega
        rw [dividedDiffEval_Icc_newton hk_gt (hx'.mono hsub_ak) f, sub_mul]
      have h2 : (∑ k ∈ Finset.Icc a b,
          Finset.dividedDiffEval (Finset.Icc a k) x f *
            ((x b - x k) * Finset.dividedDiffEval (Finset.Icc k b) x g)) =
          (∑ k ∈ Finset.Icc a (b - 1),
            Finset.dividedDiffEval (Finset.Icc a k) x f *
              Finset.dividedDiffEval (Finset.Icc (k + 1) b) x g) -
          ∑ k ∈ Finset.Icc a (b - 1),
            Finset.dividedDiffEval (Finset.Icc a k) x f *
              Finset.dividedDiffEval (Finset.Icc k (b - 1)) x g := by
        rw [hIcc_r, Finset.sum_insert hb_not, sub_self, zero_mul, mul_zero, zero_add,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_lt : k < b := by simp only [Finset.mem_Icc] at hk; omega
        have hsub_kb : Finset.Icc k b ⊆ Finset.Icc a b := fun t ht ↦ by
          simp only [Finset.mem_Icc] at hk ht ⊢; omega
        rw [dividedDiffEval_Icc_newton hk_lt (hx'.mono hsub_kb) g, mul_sub]
      have hmid :
          (∑ k ∈ Finset.Icc a (b - 1),
            Finset.dividedDiffEval (Finset.Icc a k) x f *
              Finset.dividedDiffEval (Finset.Icc (k + 1) b) x g) =
          ∑ k ∈ Finset.Icc (a + 1) b,
            Finset.dividedDiffEval (Finset.Icc a (k - 1)) x f *
              Finset.dividedDiffEval (Finset.Icc k b) x g := by
        refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
        · intro _ _ _ _ h; omega
        · intro k hk
          refine ⟨k - 1, by simp only [Finset.mem_Icc] at hk ⊢; omega, by
            simp only [Finset.mem_Icc] at hk; omega⟩
        · intro k hk; simp
      have hmul : (x b - x a) *
          ∑ k ∈ Finset.Icc a b,
            Finset.dividedDiffEval (Finset.Icc a k) x f *
              Finset.dividedDiffEval (Finset.Icc k b) x g =
          (x b - x a) * Finset.dividedDiffEval (Finset.Icc a b) x (fun z ↦ f z * g z) := by
        rw [Finset.mul_sum]
        calc
          ∑ k ∈ Finset.Icc a b, (x b - x a) *
              (Finset.dividedDiffEval (Finset.Icc a k) x f *
                Finset.dividedDiffEval (Finset.Icc k b) x g)
              = (∑ k ∈ Finset.Icc a b,
                  ((x k - x a) * Finset.dividedDiffEval (Finset.Icc a k) x f) *
                    Finset.dividedDiffEval (Finset.Icc k b) x g) +
                ∑ k ∈ Finset.Icc a b,
                  Finset.dividedDiffEval (Finset.Icc a k) x f *
                    ((x b - x k) * Finset.dividedDiffEval (Finset.Icc k b) x g) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                ring
          _ = (∑ k ∈ Finset.Icc (a + 1) b,
                Finset.dividedDiffEval (Finset.Icc (a + 1) k) x f *
                  Finset.dividedDiffEval (Finset.Icc k b) x g) -
              ∑ k ∈ Finset.Icc a (b - 1),
                Finset.dividedDiffEval (Finset.Icc a k) x f *
                  Finset.dividedDiffEval (Finset.Icc k (b - 1)) x g := by
                rw [h1, h2, hmid]; ring
          _ = Finset.dividedDiffEval (Finset.Icc (a + 1) b) x (fun z ↦ f z * g z) -
              Finset.dividedDiffEval (Finset.Icc a (b - 1)) x (fun z ↦ f z * g z) := by
                rw [ih (a + 1) b (by omega) (by omega) (hx'.mono hsub1),
                  ih a (b - 1) (by omega) (by omega) (hx'.mono hsub2)]
          _ = (x b - x a) *
                Finset.dividedDiffEval (Finset.Icc a b) x (fun z ↦ f z * g z) :=
                (dividedDiffEval_Icc_newton hlt hx' (fun z ↦ f z * g z)).symm
      exact (mul_left_cancel₀ hxba hmul).symm
  exact hgen (b - a) a b rfl hab hx

private lemma tendsto_finset_prod_homog {α ι R : Type*} [TopologicalSpace R] [CommMonoid R]
    [ContinuousMul R] {l : Filter α} (s : Finset ι) (f : ι → α → R) (g : ι → R)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (𝓝 (g i))) :
    Filter.Tendsto (fun y ↦ ∏ i ∈ s, f i y) l (𝓝 (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simpa [Finset.prod_insert ha] using
      (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_sum_homog {α ι R : Type*} [TopologicalSpace R] [AddCommMonoid R]
    [ContinuousAdd R] {l : Filter α} (s : Finset ι) (f : ι → α → R) (g : ι → R)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (𝓝 (g i))) :
    Filter.Tendsto (fun y ↦ ∑ i ∈ s, f i y) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_sum_homog {α ι R : Type*} [TopologicalSpace α]
    [TopologicalSpace R] [AddCommMonoid R] [ContinuousAdd R] (s : Finset ι) (f : ι → α → R)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun y ↦ ∑ i ∈ s, f i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hsum : (fun y ↦ ∑ i ∈ insert a s, f i y) = fun y ↦ f a y + ∑ i ∈ s, f i y := by
      ext y; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_dividedDiffEval_Icc_inv_add {X : Type*} {L : Filter X}
    {s : X → ℕ → ℂ} {β : X → ℂ} {u a₀ : ℂ} (ha₀ : u + a₀ ≠ 0)
    (a b : ℕ) (hab : a ≤ b)
    (hinj : ∀ᶠ x in L, Set.InjOn (s x) (Finset.Icc a b))
    (hs : ∀ t ∈ Finset.Icc a b, Filter.Tendsto (fun x ↦ s x t) L (𝓝 u))
    (hβ : Filter.Tendsto β L (𝓝 a₀))
    (hne : ∀ᶠ x in L, ∀ t ∈ Finset.Icc a b, s x t + β x ≠ 0) :
    Filter.Tendsto
      (fun x ↦ Finset.dividedDiffEval (Finset.Icc a b) (s x) (fun z ↦ (z + β x)⁻¹)) L
      (𝓝 ((-1 : ℂ) ^ (b - a) * (u + a₀)⁻¹ ^ (b - a + 1))) := by
  have hev : (fun x ↦ Finset.dividedDiffEval (Finset.Icc a b) (s x)
      (fun z ↦ (z + β x)⁻¹)) =ᶠ[L]
      fun x ↦ (-1 : ℂ) ^ (b - a) * ∏ t ∈ Finset.Icc a b, (s x t + β x)⁻¹ := by
    filter_upwards [hinj, hne] with x hx_inj hx_ne
    have hcard : (Finset.Icc a b).card - 1 = b - a := by rw [Nat.card_Icc]; omega
    rw [dividedDiffEval_inv_add (Finset.nonempty_Icc.mpr hab) hx_inj (β x) hx_ne, hcard]
  have hprod : Filter.Tendsto (fun x ↦ ∏ t ∈ Finset.Icc a b, (s x t + β x)⁻¹) L
      (𝓝 ((u + a₀)⁻¹ ^ (b - a + 1))) := by
    have hpt : ∀ t ∈ Finset.Icc a b,
        Filter.Tendsto (fun x ↦ (s x t + β x)⁻¹) L (𝓝 ((u + a₀)⁻¹)) :=
      fun t ht ↦ ((hs t ht).add hβ).inv₀ ha₀
    have hlim := tendsto_finset_prod_homog (Finset.Icc a b)
      (fun t x ↦ (s x t + β x)⁻¹) (fun _ ↦ (u + a₀)⁻¹) hpt
    rwa [Finset.prod_const, Nat.card_Icc, show b + 1 - a = b - a + 1 by omega] at hlim
  exact ((tendsto_const_nhds (x := (-1 : ℂ) ^ (b - a))).mul hprod).congr' hev.symm

/-- Limit of iterated divided differences of products of shifted reciprocals
`∏ q ∈ range (j + 1), (z + α x q)⁻¹` as nodes coalesce to `u` and shifts coalesce to `a₀`. -/
theorem tendsto_dividedDiffEval_Icc_prod_inv_add {X : Type*} {L : Filter X}
    {s α : X → ℕ → ℂ} {u a₀ : ℂ} (ha₀ : u + a₀ ≠ 0) :
    ∀ (j a b : ℕ), a ≤ b →
      (∀ᶠ x in L, Set.InjOn (s x) (Finset.Icc a b)) →
      (∀ t ∈ Finset.Icc a b, Filter.Tendsto (fun x ↦ s x t) L (𝓝 u)) →
      (∀ q ∈ Finset.range (j + 1), Filter.Tendsto (fun x ↦ α x q) L (𝓝 a₀)) →
      (∀ᶠ x in L, ∀ t ∈ Finset.Icc a b, ∀ q ∈ Finset.range (j + 1), s x t + α x q ≠ 0) →
      Filter.Tendsto
        (fun x ↦ Finset.dividedDiffEval (Finset.Icc a b) (s x)
          (fun z ↦ ∏ q ∈ Finset.range (j + 1), (z + α x q)⁻¹))
        L
        (𝓝 ((-1 : ℂ) ^ (b - a) * (((b - a + j).choose j : ℕ) : ℂ) *
          (u + a₀)⁻¹ ^ (b - a + j + 1))) := by
  intro j
  induction j with
  | zero =>
    intro a b hab hinj hs hα hne
    have h0 := tendsto_dividedDiffEval_Icc_inv_add ha₀ a b hab hinj hs
      (hα 0 (Finset.mem_range.mpr Nat.zero_lt_one))
      (hne.mono fun x hx t ht ↦ hx t ht 0 (Finset.mem_range.mpr Nat.zero_lt_one))
    simpa [Nat.choose_zero_right] using h0
  | succ j ih =>
    intro a b hab hinj hs hα hne
    have hbase : ∀ k ∈ Finset.Icc a b,
        Filter.Tendsto
          (fun x ↦ Finset.dividedDiffEval (Finset.Icc a k) (s x)
            (fun z ↦ (z + α x (j + 1))⁻¹))
          L (𝓝 ((-1 : ℂ) ^ (k - a) * (u + a₀)⁻¹ ^ (k - a + 1))) := by
      intro k hk
      have hak : a ≤ k := (Finset.mem_Icc.mp hk).1
      have hsub : Finset.Icc a k ⊆ Finset.Icc a b := fun t ht ↦ by
        simp only [Finset.mem_Icc] at hk ht ⊢; omega
      exact tendsto_dividedDiffEval_Icc_inv_add ha₀ a k hak
        (hinj.mono fun x hx ↦ hx.mono hsub) (fun t ht ↦ hs t (hsub ht))
        (hα (j + 1) (Finset.mem_range.mpr (Nat.lt_succ_self _)))
        (hne.mono fun x hx t ht ↦ hx t (hsub ht) (j + 1)
          (Finset.mem_range.mpr (Nat.lt_succ_self _)))
    have hrest : ∀ k ∈ Finset.Icc a b,
        Filter.Tendsto
          (fun x ↦ Finset.dividedDiffEval (Finset.Icc k b) (s x)
            (fun z ↦ ∏ q ∈ Finset.range (j + 1), (z + α x q)⁻¹))
          L (𝓝 ((-1 : ℂ) ^ (b - k) * (((b - k + j).choose j : ℕ) : ℂ) *
            (u + a₀)⁻¹ ^ (b - k + j + 1))) := by
      intro k hk
      have hkb : k ≤ b := (Finset.mem_Icc.mp hk).2
      have hsub : Finset.Icc k b ⊆ Finset.Icc a b := fun t ht ↦ by
        simp only [Finset.mem_Icc] at hk ht ⊢; omega
      exact ih k b hkb (hinj.mono fun x hx ↦ hx.mono hsub) (fun t ht ↦ hs t (hsub ht))
        (fun q hq ↦ hα q (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hq))))
        (hne.mono fun x hx t ht q hq ↦ hx t (hsub ht) q
          (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hq))))
    have hev : (fun x ↦ Finset.dividedDiffEval (Finset.Icc a b) (s x)
        (fun z ↦ ∏ q ∈ Finset.range (j + 2), (z + α x q)⁻¹)) =ᶠ[L]
        fun x ↦ ∑ k ∈ Finset.Icc a b,
          Finset.dividedDiffEval (Finset.Icc a k) (s x) (fun z ↦ (z + α x (j + 1))⁻¹) *
            Finset.dividedDiffEval (Finset.Icc k b) (s x)
              (fun z ↦ ∏ q ∈ Finset.range (j + 1), (z + α x q)⁻¹) := by
      filter_upwards [hinj] with x hx_inj
      have hfn : (fun z ↦ ∏ q ∈ Finset.range (j + 2), (z + α x q)⁻¹) =
          fun z ↦ (z + α x (j + 1))⁻¹ * ∏ q ∈ Finset.range (j + 1), (z + α x q)⁻¹ := by
        ext z; rw [Finset.prod_range_succ, mul_comm]
      rw [hfn]
      exact dividedDiffEval_Icc_mul hab hx_inj _ _
    have hsum : Filter.Tendsto
        (fun x ↦ ∑ k ∈ Finset.Icc a b,
          Finset.dividedDiffEval (Finset.Icc a k) (s x) (fun z ↦ (z + α x (j + 1))⁻¹) *
            Finset.dividedDiffEval (Finset.Icc k b) (s x)
              (fun z ↦ ∏ q ∈ Finset.range (j + 1), (z + α x q)⁻¹))
        L
        (𝓝 (∑ k ∈ Finset.Icc a b,
          ((-1 : ℂ) ^ (k - a) * (u + a₀)⁻¹ ^ (k - a + 1)) *
            ((-1 : ℂ) ^ (b - k) * (((b - k + j).choose j : ℕ) : ℂ) *
              (u + a₀)⁻¹ ^ (b - k + j + 1)))) :=
      tendsto_finset_sum_homog (Finset.Icc a b) _ _ fun k hk ↦ (hbase k hk).mul (hrest k hk)
    refine hsum.congr' hev.symm |>.trans_eq ?_
    have hfac : (∑ k ∈ Finset.Icc a b,
        ((-1 : ℂ) ^ (k - a) * (u + a₀)⁻¹ ^ (k - a + 1)) *
          ((-1 : ℂ) ^ (b - k) * (((b - k + j).choose j : ℕ) : ℂ) *
            (u + a₀)⁻¹ ^ (b - k + j + 1))) =
        (-1 : ℂ) ^ (b - a) * (u + a₀)⁻¹ ^ (b - a + (j + 1) + 1) *
          ∑ k ∈ Finset.Icc a b, (((b - k + j).choose j : ℕ) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_Icc] at hk
      have hsign : (-1 : ℂ) ^ (k - a) * (-1 : ℂ) ^ (b - k) = (-1 : ℂ) ^ (b - a) := by
        rw [← pow_add]; congr 1; omega
      have hpow : (u + a₀)⁻¹ ^ (k - a + 1) * (u + a₀)⁻¹ ^ (b - k + j + 1) =
          (u + a₀)⁻¹ ^ (b - a + (j + 1) + 1) := by
        rw [← pow_add]; congr 1; omega
      calc
        ((-1 : ℂ) ^ (k - a) * (u + a₀)⁻¹ ^ (k - a + 1)) *
            ((-1 : ℂ) ^ (b - k) * (((b - k + j).choose j : ℕ) : ℂ) *
              (u + a₀)⁻¹ ^ (b - k + j + 1))
            = ((-1 : ℂ) ^ (k - a) * (-1 : ℂ) ^ (b - k)) *
                ((u + a₀)⁻¹ ^ (k - a + 1) * (u + a₀)⁻¹ ^ (b - k + j + 1)) *
                (((b - k + j).choose j : ℕ) : ℂ) := by ring
        _ = (-1 : ℂ) ^ (b - a) * (u + a₀)⁻¹ ^ (b - a + (j + 1) + 1) *
              (((b - k + j).choose j : ℕ) : ℂ) := by rw [hsign, hpow]
    have hhockey : (∑ k ∈ Finset.Icc a b, (b - k + j).choose j) =
        (b - a + (j + 1)).choose (j + 1) := by
      trans ∑ t ∈ Finset.range (b - a + 1), (t + j).choose j
      · refine Finset.sum_bij (fun k _ ↦ b - k) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
        · intro k₁ hk₁ k₂ hk₂ h
          simp only [Finset.mem_Icc] at hk₁ hk₂; omega
        · intro t ht
          rw [Finset.mem_range] at ht
          exact ⟨b - t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro _ _; rfl
      · simpa [Nat.add_assoc] using Nat.sum_range_add_choose (b - a) j
    rw [hfac, ← Nat.cast_sum, hhockey]
    ring

/-- The punctured distinct-nodes filter on `(Fin n → ℂ) × (Fin m → ℂ)` at `(const u, const v)` is
nontrivial (`NeBot`). -/
theorem neBot_nhdsWithin_distinct (n m : ℕ) (u v : ℂ) :
    (nhdsWithin (fun _ : Fin n ↦ u, fun _ : Fin m ↦ v)
      {p : (Fin n → ℂ) × (Fin m → ℂ) |
        Function.Injective p.1 ∧ Function.Injective p.2}).NeBot := by
  let γ : ℝ → (Fin n → ℂ) × (Fin m → ℂ) :=
    fun t ↦ (fun i ↦ u + (t : ℂ) * i.1, fun j ↦ v + (t : ℂ) * j.1)
  have hcont : Continuous γ :=
    (continuous_pi fun _ ↦
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).prodMk
      (continuous_pi fun _ ↦
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
  have h0 : γ 0 = (fun _ ↦ u, fun _ ↦ v) := by ext <;> simp [γ]
  have ht : Filter.Tendsto γ (𝓝[>] (0 : ℝ))
      (nhdsWithin (fun _ : Fin n ↦ u, fun _ : Fin m ↦ v)
        {p : (Fin n → ℂ) × (Fin m → ℂ) |
          Function.Injective p.1 ∧ Function.Injective p.2}) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.trans_eq (by rw [h0])) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht0 : (0 : ℝ) < t)
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
    refine ⟨fun i₁ i₂ h ↦ ?_, fun j₁ j₂ h ↦ ?_⟩
    · have hmul : (t : ℂ) * ((i₁.1 : ℂ) - (i₂.1 : ℂ)) = 0 := by
        dsimp [γ] at h; linear_combination h
      exact Fin.ext (Nat.cast_injective (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left htc)))
    · have hmul : (t : ℂ) * ((j₁.1 : ℂ) - (j₂.1 : ℂ)) = 0 := by
        dsimp [γ] at h; linear_combination h
      exact Fin.ext (Nat.cast_injective (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left htc)))
  exact ht.neBot

private lemma fin_val_iic_map {n : ℕ} (i : Fin n) :
    (Finset.Iic i).map Fin.valEmbedding = Finset.Icc 0 i.1 := by
  ext k
  simp only [Finset.mem_map, Finset.mem_Iic, Fin.valEmbedding_apply, Finset.mem_Icc, zero_le,
    true_and]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ha
  · intro hk; exact ⟨⟨k, lt_of_le_of_lt hk i.2⟩, hk, rfl⟩

private def liftFin {n : ℕ} (f : Fin n → ℂ) (k : ℕ) : ℂ :=
  if h : k < n then f ⟨k, h⟩ else 0

private lemma liftFin_comp_val {n : ℕ} (f : Fin n → ℂ) :
    liftFin f ∘ Fin.valEmbedding = f := by
  ext i; simp [liftFin, i.2]

private lemma injOn_liftFin_Icc {n : ℕ} {f : Fin n → ℂ} (hf : Function.Injective f) (i : Fin n) :
    Set.InjOn (liftFin f) (Finset.Icc 0 i.1) := by
  intro a ha b hb hab
  simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
  have ha_lt : a < n := lt_of_le_of_lt ha.2 i.2
  have hb_lt : b < n := lt_of_le_of_lt hb.2 i.2
  simp only [liftFin, ha_lt, hb_lt, ↓reduceDIte] at hab
  exact congrArg Fin.val (hf hab)

/-- Homogeneous double divided-difference limit for `φ_β(s + z)` along the full punctured
distinct-nodes filter. -/
theorem tendsto_dividedDiffEval_phiBeta_add (c β : ℂ) {n m : ℕ} {u v : ℂ}
    (huv : u ≠ v) (huvc : u - v + c ≠ 0) (i : Fin n) (j : Fin m) :
    Filter.Tendsto
      (fun p : (Fin n → ℂ) × (Fin m → ℂ) ↦
        Finset.dividedDiffEval (Finset.Iic i) p.1
          (fun s ↦ Finset.dividedDiffEval (Finset.Iic j) (-p.2)
            (fun z ↦ phiBeta c β (s + z))))
      (nhdsWithin (fun _ : Fin n ↦ u, fun _ : Fin m ↦ v)
        {p : (Fin n → ℂ) × (Fin m → ℂ) |
          Function.Injective p.1 ∧ Function.Injective p.2})
      (𝓝 (iteratedDeriv (i.1 + j.1) (phiBeta c β) (u - v) /
        ((i.1.factorial : ℂ) * (j.1.factorial : ℂ)))) := by
  let L := nhdsWithin (fun _ : Fin n ↦ u, fun _ : Fin m ↦ v)
    {p : (Fin n → ℂ) × (Fin m → ℂ) | Function.Injective p.1 ∧ Function.Injective p.2}
  have huv0 : u - v ≠ 0 := sub_ne_zero.mpr huv
  have hpi1 : ∀ a : Fin n, Filter.Tendsto (fun p : (Fin n → ℂ) × (Fin m → ℂ) ↦ p.1 a) L (𝓝 u) :=
    fun a ↦ ((continuous_apply a).comp continuous_fst).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hpi2 : ∀ b : Fin m, Filter.Tendsto (fun p : (Fin n → ℂ) × (Fin m → ℂ) ↦ p.2 b) L (𝓝 v) :=
    fun b ↦ ((continuous_apply b).comp continuous_snd).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hev_ne1 : ∀ᶠ p in L, ∀ a : Fin n, ∀ b : Fin m, p.1 a - p.2 b ≠ 0 :=
    Filter.eventually_all.mpr fun a ↦ Filter.eventually_all.mpr fun b ↦
      ((hpi1 a).sub (hpi2 b)).eventually_ne huv0
  have hev_ne2 : ∀ᶠ p in L, ∀ a : Fin n, ∀ b : Fin m, p.1 a - p.2 b + c ≠ 0 :=
    Filter.eventually_all.mpr fun a ↦ Filter.eventually_all.mpr fun b ↦
      (((hpi1 a).sub (hpi2 b)).add tendsto_const_nhds).eventually_ne huvc
  have hev_inj : ∀ᶠ p in L, Function.Injective p.1 ∧ Function.Injective p.2 :=
    self_mem_nhdsWithin
  have hev_eq : (fun p : (Fin n → ℂ) × (Fin m → ℂ) ↦
      Finset.dividedDiffEval (Finset.Iic i) p.1
        (fun s ↦ Finset.dividedDiffEval (Finset.Iic j) (-p.2)
          (fun z ↦ phiBeta c β (s + z)))) =ᶠ[L]
      fun p : (Fin n → ℂ) × (Fin m → ℂ) ↦
        c * (-1 : ℂ) ^ j.1 *
          Finset.dividedDiffEval (Finset.Icc 0 i.1) (liftFin p.1)
            (fun s ↦ ∏ q ∈ Finset.range (j.1 + 1), (s + liftFin (-p.2) q)⁻¹) -
        β * c * (-1 : ℂ) ^ j.1 *
          Finset.dividedDiffEval (Finset.Icc 0 i.1) (liftFin p.1)
            (fun s ↦ ∏ q ∈ Finset.range (j.1 + 1), (s + (liftFin (-p.2) q + c))⁻¹) := by
    filter_upwards [hev_inj, hev_ne1, hev_ne2] with p ⟨hp1, hp2⟩ hne1 hne2
    have hcard_j : (Finset.Iic j).card - 1 = j.1 := by
      have hc_j : (Finset.Iic j).card = j.1 + 1 := by
        rw [← Finset.card_map Fin.valEmbedding, fin_val_iic_map, Nat.card_Icc]; omega
      omega
    have hj_ne : (Finset.Iic j).Nonempty := ⟨j, Finset.mem_Iic.mpr le_rfl⟩
    have hinner : ∀ a ∈ Finset.Iic i,
        Finset.dividedDiffEval (Finset.Iic j) (-p.2) (fun z ↦ phiBeta c β (p.1 a + z)) =
          c * (-1 : ℂ) ^ j.1 *
            (∏ q ∈ Finset.range (j.1 + 1), (p.1 a + liftFin (-p.2) q)⁻¹) -
          β * c * (-1 : ℂ) ^ j.1 *
            (∏ q ∈ Finset.range (j.1 + 1), (p.1 a + (liftFin (-p.2) q + c))⁻¹) := by
      intro a _
      have hfn : (fun z ↦ phiBeta c β (p.1 a + z)) =
          (fun z ↦ c * (z + p.1 a)⁻¹ + (-β * c) * (z + (p.1 a + c))⁻¹) := by
        ext z; rw [phiBeta_def]; ring
      have hne1' : ∀ t ∈ Finset.Iic j, (-p.2) t + p.1 a ≠ 0 := fun t _ ↦ by
        simp only [Pi.neg_apply]; rw [add_comm, ← sub_eq_add_neg]; exact hne1 a t
      have hne2' : ∀ t ∈ Finset.Iic j, (-p.2) t + (p.1 a + c) ≠ 0 := fun t _ ↦ by
        simp only [Pi.neg_apply]
        have h : -p.2 t + (p.1 a + c) = p.1 a - p.2 t + c := by ring
        rw [h]; exact hne2 a t
      have hv_inj : Set.InjOn (-p.2) (Finset.Iic j) :=
        (neg_injective.comp hp2).injOn
      rw [hfn, Finset.dividedDiffEval_add, Finset.dividedDiffEval_smul,
        Finset.dividedDiffEval_smul,
        dividedDiffEval_inv_add hj_ne hv_inj _ hne1',
        dividedDiffEval_inv_add hj_ne hv_inj _ hne2', hcard_j]
      have hp1_eq : (∏ t ∈ Finset.Iic j, ((-p.2) t + p.1 a)⁻¹) =
          ∏ q ∈ Finset.range (j.1 + 1), (p.1 a + liftFin (-p.2) q)⁻¹ := by
        refine Finset.prod_bij (fun t _ ↦ t.1) ?_ ?_ ?_ ?_
        · intro t ht; rw [Finset.mem_range]
          have hle : t.1 ≤ j.1 := Fin.le_def.mp (Finset.mem_Iic.mp ht)
          omega
        · intro _ _ _ _ h; exact Fin.ext h
        · intro q hq; rw [Finset.mem_range] at hq
          have hqj : q ≤ j.1 := Nat.lt_succ_iff.mp hq
          exact ⟨⟨q, lt_of_le_of_lt hqj j.2⟩, Finset.mem_Iic.mpr (Fin.le_def.mpr hqj), rfl⟩
        · intro t _; simp [liftFin, t.2, add_comm]
      have hp2_eq : (∏ t ∈ Finset.Iic j, ((-p.2) t + (p.1 a + c))⁻¹) =
          ∏ q ∈ Finset.range (j.1 + 1), (p.1 a + (liftFin (-p.2) q + c))⁻¹ := by
        refine Finset.prod_bij (fun t _ ↦ t.1) ?_ ?_ ?_ ?_
        · intro t ht; rw [Finset.mem_range]
          have hle : t.1 ≤ j.1 := Fin.le_def.mp (Finset.mem_Iic.mp ht)
          omega
        · intro _ _ _ _ h; exact Fin.ext h
        · intro q hq; rw [Finset.mem_range] at hq
          have hqj : q ≤ j.1 := Nat.lt_succ_iff.mp hq
          exact ⟨⟨q, lt_of_le_of_lt hqj j.2⟩, Finset.mem_Iic.mpr (Fin.le_def.mpr hqj), rfl⟩
        · intro t _; simp [liftFin, t.2]; ring
      rw [hp1_eq, hp2_eq]
      ring
    rw [Finset.dividedDiffEval_congr
      (g := fun s ↦ c * (-1 : ℂ) ^ j.1 *
          (∏ q ∈ Finset.range (j.1 + 1), (s + liftFin (-p.2) q)⁻¹) -
        β * c * (-1 : ℂ) ^ j.1 *
          (∏ q ∈ Finset.range (j.1 + 1), (s + (liftFin (-p.2) q + c))⁻¹)) hinner]
    have hsplit : Finset.dividedDiffEval (Finset.Iic i) p.1
        (fun s ↦ c * (-1 : ℂ) ^ j.1 *
            (∏ q ∈ Finset.range (j.1 + 1), (s + liftFin (-p.2) q)⁻¹) -
          β * c * (-1 : ℂ) ^ j.1 *
            (∏ q ∈ Finset.range (j.1 + 1), (s + (liftFin (-p.2) q + c))⁻¹)) =
        c * (-1 : ℂ) ^ j.1 * Finset.dividedDiffEval (Finset.Iic i) p.1
            (fun s ↦ ∏ q ∈ Finset.range (j.1 + 1), (s + liftFin (-p.2) q)⁻¹) +
          (-(β * c * (-1 : ℂ) ^ j.1)) * Finset.dividedDiffEval (Finset.Iic i) p.1
            (fun s ↦ ∏ q ∈ Finset.range (j.1 + 1), (s + (liftFin (-p.2) q + c))⁻¹) := by
      have hsub : (fun s ↦ c * (-1 : ℂ) ^ j.1 *
            (∏ q ∈ Finset.range (j.1 + 1), (s + liftFin (-p.2) q)⁻¹) -
          β * c * (-1 : ℂ) ^ j.1 *
            (∏ q ∈ Finset.range (j.1 + 1), (s + (liftFin (-p.2) q + c))⁻¹)) =
          (fun s ↦ c * (-1 : ℂ) ^ j.1 *
            (∏ q ∈ Finset.range (j.1 + 1), (s + liftFin (-p.2) q)⁻¹) +
          (-(β * c * (-1 : ℂ) ^ j.1)) *
            (∏ q ∈ Finset.range (j.1 + 1), (s + (liftFin (-p.2) q + c))⁻¹)) := by
        ext s; ring
      rw [hsub, Finset.dividedDiffEval_add, Finset.dividedDiffEval_smul,
        Finset.dividedDiffEval_smul]
    rw [hsplit]
    have hmap1 : Finset.dividedDiffEval (Finset.Iic i) p.1
        (fun s ↦ ∏ q ∈ Finset.range (j.1 + 1), (s + liftFin (-p.2) q)⁻¹) =
        Finset.dividedDiffEval (Finset.Icc 0 i.1) (liftFin p.1)
          (fun s ↦ ∏ q ∈ Finset.range (j.1 + 1), (s + liftFin (-p.2) q)⁻¹) := by
      rw [← fin_val_iic_map i, Finset.dividedDiffEval_map, liftFin_comp_val]
    have hmap2 : Finset.dividedDiffEval (Finset.Iic i) p.1
        (fun s ↦ ∏ q ∈ Finset.range (j.1 + 1), (s + (liftFin (-p.2) q + c))⁻¹) =
        Finset.dividedDiffEval (Finset.Icc 0 i.1) (liftFin p.1)
          (fun s ↦ ∏ q ∈ Finset.range (j.1 + 1), (s + (liftFin (-p.2) q + c))⁻¹) := by
      rw [← fin_val_iic_map i, Finset.dividedDiffEval_map, liftFin_comp_val]
    rw [hmap1, hmap2]
    ring
  have hs_lim : ∀ t ∈ Finset.Icc 0 i.1, Filter.Tendsto (fun p ↦ liftFin p.1 t) L (𝓝 u) := by
    intro t ht
    have ht_lt : t < n := lt_of_le_of_lt (Finset.mem_Icc.mp ht).2 i.2
    simpa [liftFin, ht_lt] using hpi1 ⟨t, ht_lt⟩
  have hα_lim1 : ∀ q ∈ Finset.range (j.1 + 1),
      Filter.Tendsto (fun p ↦ liftFin (-p.2) q) L (𝓝 (-v)) := by
    intro q hq
    have hq_lt : q < m := lt_of_lt_of_le (Finset.mem_range.mp hq) j.2
    simpa [liftFin, hq_lt] using (hpi2 ⟨q, hq_lt⟩).neg
  have hα_lim2 : ∀ q ∈ Finset.range (j.1 + 1),
      Filter.Tendsto (fun p ↦ liftFin (-p.2) q + c) L (𝓝 (-v + c)) :=
    fun q hq ↦ (hα_lim1 q hq).add tendsto_const_nhds
  have hterm1 := tendsto_dividedDiffEval_Icc_prod_inv_add (L := L)
    (s := fun p ↦ liftFin p.1) (α := fun p ↦ liftFin (-p.2)) (u := u) (a₀ := -v)
    (by simpa [← sub_eq_add_neg] using huv0) j.1 0 i.1 (Nat.zero_le _)
    (hev_inj.mono fun p ⟨hp1, _⟩ ↦ injOn_liftFin_Icc hp1 i)
    hs_lim hα_lim1
    (hev_ne1.mono fun p hp t ht q hq ↦ by
      have ht_lt : t < n := lt_of_le_of_lt (Finset.mem_Icc.mp ht).2 i.2
      have hq_lt : q < m := lt_of_lt_of_le (Finset.mem_range.mp hq) j.2
      simpa [liftFin, ht_lt, hq_lt, ← sub_eq_add_neg] using hp ⟨t, ht_lt⟩ ⟨q, hq_lt⟩)
  have hterm2 := tendsto_dividedDiffEval_Icc_prod_inv_add (L := L)
    (s := fun p ↦ liftFin p.1) (α := fun p q ↦ liftFin (-p.2) q + c) (u := u) (a₀ := -v + c)
    (by simpa [show u + (-v + c) = u - v + c by ring] using huvc) j.1 0 i.1 (Nat.zero_le _)
    (hev_inj.mono fun p ⟨hp1, _⟩ ↦ injOn_liftFin_Icc hp1 i)
    hs_lim hα_lim2
    (hev_ne2.mono fun p hp t ht q hq ↦ by
      have ht_lt : t < n := lt_of_le_of_lt (Finset.mem_Icc.mp ht).2 i.2
      have hq_lt : q < m := lt_of_lt_of_le (Finset.mem_range.mp hq) j.2
      have h := hp ⟨t, ht_lt⟩ ⟨q, hq_lt⟩
      simpa [liftFin, ht_lt, hq_lt, show ∀ x y : ℂ, x + (-y + c) = x - y + c by intros; ring]
        using h)
  have hcomb := ((tendsto_const_nhds (x := c * (-1 : ℂ) ^ j.1)).mul hterm1).sub
    ((tendsto_const_nhds (x := β * c * (-1 : ℂ) ^ j.1)).mul hterm2)
  refine hcomb.congr' hev_eq.symm |>.trans_eq ?_
  rw [Nat.sub_zero, iteratedDeriv_phiBeta c β (i.1 + j.1) huv0 huvc]
  have hchoose : (((i.1 + j.1).choose j.1 : ℕ) : ℂ) =
      (((i.1 + j.1).factorial : ℕ) : ℂ) / ((i.1.factorial : ℂ) * (j.1.factorial : ℂ)) := by
    have hi_ne : (i.1.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hj_ne : (j.1.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hnat : (i.1 + j.1).choose j.1 * (i.1.factorial * j.1.factorial) =
        (i.1 + j.1).factorial := by
      have h0 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left j.1 i.1)
      rw [Nat.add_sub_cancel] at h0
      linarith [h0]
    rw [eq_div_iff (mul_ne_zero hi_ne hj_ne)]
    exact_mod_cast hnat
  have hsign : (-1 : ℂ) ^ j.1 * (-1 : ℂ) ^ i.1 = (-1 : ℂ) ^ (i.1 + j.1) := by
    rw [← pow_add, add_comm]
  have hsub1 : u + -v = u - v := by ring
  have hsub2 : u + (-v + c) = u - v + c := by ring
  rw [hsub1, hsub2, hchoose]
  simp only [inv_pow]
  have hi_ne : (i.1.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hj_ne : (j.1.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hi_ne, hj_ne]
  rw [← hsign]
  ring

/-- Explicit formula for the `r`-th derivative of `psiPoly c k`. -/
theorem iteratedDeriv_psiPoly (c : ℂ) (k r : ℕ) (x : ℂ) :
    iteratedDeriv r (psiPoly c k) x =
      if k < r then 0
      else (-1 : ℂ) ^ k * (k.descFactorial r : ℂ) / c ^ k * x ^ (k - r) := by
  have hfun : psiPoly c k = fun z : ℂ ↦ (-1 / c) ^ k * z ^ k := by
    ext z
    rw [psiPoly_def, ← mul_pow]
    congr 1
    ring
  rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_pow]
  by_cases hkr : k < r
  · simp [hkr, Nat.descFactorial_eq_zero_iff_lt.mpr hkr]
  · simp only [hkr, ↓reduceIte]
    rw [div_pow]
    ring

private lemma completeHomog_const {ι R : Type*} [CommSemiring R] [DecidableEq ι]
    {s : Finset ι} (hs : s.Nonempty) (a : R) (d : ℕ) :
    Finset.completeHomog s (fun _ ↦ a) d = (((s.card + d - 1).choose d : ℕ) : R) * a ^ d := by
  induction s using Finset.induction_on generalizing d with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert b s hb ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · simp
    · rw [Finset.completeHomog_insert hb, Finset.card_insert_of_notMem hb]
      have hterm : ∀ j ∈ Finset.range (d + 1),
          a ^ j * Finset.completeHomog s (fun _ ↦ a) (d - j) =
            (((s.card - 1 + (d - j)).choose (d - j) : ℕ) : R) * a ^ d := by
        intro j hj
        rw [Finset.mem_range] at hj
        rw [ih hs' (d - j)]
        have hpow : a ^ j * a ^ (d - j) = a ^ d := by
          rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ hj)]
        have harg : s.card + (d - j) - 1 = s.card - 1 + (d - j) := by
          have := hs'.card_pos; omega
        rw [harg]
        calc
          a ^ j * ((((s.card - 1 + (d - j)).choose (d - j) : ℕ) : R) * a ^ (d - j))
              = (((s.card - 1 + (d - j)).choose (d - j) : ℕ) : R) * (a ^ j * a ^ (d - j)) := by
                ring
          _ = (((s.card - 1 + (d - j)).choose (d - j) : ℕ) : R) * a ^ d := by rw [hpow]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
      congr 1
      have hsum : (∑ j ∈ Finset.range (d + 1), (s.card - 1 + (d - j)).choose (d - j)) =
          (s.card + 1 + d - 1).choose d := by
        trans ∑ t ∈ Finset.range (d + 1), (t + (s.card - 1)).choose (s.card - 1)
        · refine Finset.sum_bij (fun j _ ↦ d - j) ?_ ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
          · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_range] at hj₁ hj₂; omega
          · intro t ht; rw [Finset.mem_range] at ht
            exact ⟨d - t, Finset.mem_range.mpr (by omega), by omega⟩
          · intro j hj
            rw [Finset.mem_range] at hj
            rw [Nat.add_comm (s.card - 1) (d - j), Nat.choose_symm_add]
        · have h1 : d + (s.card - 1) + 1 = s.card + 1 + d - 1 := by
            have := hs'.card_pos; omega
          have h2 : s.card - 1 + 1 = s.card := Nat.sub_add_cancel hs'.card_pos
          have h3 : s.card + 1 + d - 1 = s.card + d := by have := hs'.card_pos; omega
          rw [Nat.sum_range_add_choose, h1, h2, Nat.choose_symm_of_eq_add h3]
      rw [← Nat.cast_sum]
      exact congrArg Nat.cast hsum

/-- Homogeneous divided-difference limit for `ψ_k` along the distinct-nodes filter. -/
theorem tendsto_dividedDiffEval_psiPoly (c : ℂ) (k : ℕ) {m : ℕ} (v : ℂ) (j : Fin m) :
    Filter.Tendsto
      (fun v' : Fin m → ℂ ↦ Finset.dividedDiffEval (Finset.Iic j) (-v') (psiPoly c k))
      (nhdsWithin (fun _ : Fin m ↦ v) {v' : Fin m → ℂ | Function.Injective v'})
      (𝓝 (iteratedDeriv j.1 (psiPoly c k) (-v) / (j.1.factorial : ℂ))) := by
  let L := nhdsWithin (fun _ : Fin m ↦ v) {v' : Fin m → ℂ | Function.Injective v'}
  have hcard_j : (Finset.Iic j).card = j.1 + 1 := by
    rw [← Finset.card_map Fin.valEmbedding, fin_val_iic_map, Nat.card_Icc]; omega
  have hj_ne : (Finset.Iic j).Nonempty := ⟨j, Finset.mem_Iic.mpr le_rfl⟩
  have hev : (fun v' : Fin m → ℂ ↦
      Finset.dividedDiffEval (Finset.Iic j) (-v') (psiPoly c k)) =ᶠ[L]
      fun v' : Fin m → ℂ ↦
        if k < j.1 then 0
        else (-1 / c) ^ k * Finset.completeHomog (Finset.Iic j) (-v') (k - j.1) := by
    filter_upwards [self_mem_nhdsWithin] with v' (hv' : Function.Injective v')
    have hfun : psiPoly c k = fun z : ℂ ↦ (-1 / c) ^ k * z ^ k := by
      ext z; rw [psiPoly_def, ← mul_pow]; congr 1; ring
    have hv_inj : Set.InjOn (-v') (Finset.Iic j) := (neg_injective.comp hv').injOn
    rw [hfun, Finset.dividedDiffEval_smul,
      Finset.dividedDiffEval_pow hj_ne hv_inj k, hcard_j]
    by_cases hkj : k < j.1
    · simp only [hkj, ↓reduceIte]
      rw [Finset.extCompleteHomog_of_neg_card_lt_of_lt_zero (by rw [hcard_j]; omega) (by omega),
        mul_zero]
    · simp only [hkj, ↓reduceIte]
      rw [Finset.extCompleteHomog_of_nonneg (by omega)]
      congr 2
      omega
  by_cases hkj : k < j.1
  · have hlim : Filter.Tendsto (fun _ : Fin m → ℂ ↦ (0 : ℂ)) L (𝓝 0) := tendsto_const_nhds
    refine hlim.congr' (hev.mono fun v' h ↦ ?_) |>.trans_eq ?_
    · simpa [hkj] using h.symm
    · rw [iteratedDeriv_psiPoly, ite_eq_left_iff.mpr (fun h ↦ absurd hkj h), zero_div]
  · have hcont : Continuous fun v' : Fin m → ℂ ↦
        (-1 / c) ^ k * Finset.completeHomog (Finset.Iic j) (-v') (k - j.1) := by
      simp_rw [Finset.completeHomog_def]
      refine continuous_const.mul (continuous_finset_sum_homog _ _ fun m' _ ↦ ?_)
      induction m'.1 using Multiset.induction_on with
      | empty => simpa using continuous_const
      | cons a tl ih =>
        have hprod : (fun v' : Fin m → ℂ ↦ (Multiset.map (-v') (a ::ₘ tl)).prod) =
            fun v' ↦ (-v' a) * (Multiset.map (-v') tl).prod := by
          ext v'; simp
        rw [hprod]
        exact ((continuous_apply a).neg).mul ih
    have hlim := (hcont.continuousAt (x := fun _ : Fin m ↦ v)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := {v' : Fin m → ℂ | Function.Injective v'}))
    refine hlim.congr' (hev.mono fun v' h ↦ ?_) |>.trans_eq ?_
    · simpa [hkj] using h.symm
    · rw [show -(fun _ : Fin m ↦ v) = fun _ : Fin m ↦ -v from rfl,
        completeHomog_const hj_ne (-v) (k - j.1),
        hcard_j, iteratedDeriv_psiPoly, ite_eq_right_iff.mpr (fun h ↦ absurd h hkj)]
      have harg : j.1 + 1 + (k - j.1) - 1 = k := by omega
      rw [harg]
      have hj_fac : (j.1.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hchoose : ((k.choose (k - j.1) : ℕ) : ℂ) =
          (k.descFactorial j.1 : ℂ) / (j.1.factorial : ℂ) := by
        have hle : j.1 ≤ k := Nat.le_of_not_gt hkj
        rw [Nat.choose_symm_of_eq_add (Nat.sub_add_cancel hle).symm]
        have hdesc : k.descFactorial j.1 = j.1.factorial * k.choose j.1 :=
          Nat.descFactorial_eq_factorial_mul_choose k j.1
        have hcast : (k.descFactorial j.1 : ℂ) = (j.1.factorial : ℂ) * (k.choose j.1 : ℂ) := by
          exact_mod_cast hdesc
        rw [hcast, mul_div_cancel_left₀ _ hj_fac]
      rw [hchoose, div_pow]
      ring

end Papers.arxiv_2509_11797
