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

public import Papers.arxiv_2509_11797.LatticePinching
public import Papers.arxiv_2509_11797.ModifiedIzergin

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.MetricSpace.Basic

/-!
# Partition Function Determinant Formulas for Rank-One Boundary Twists

This module proves the inhomogeneous rectangular six-vertex partition function determinant
identities for rank-one boundary twists `B = |e⟩⟨w|` and `Ĉ = |s⟩⟨n|` under standard Lean axioms:

- **Section 1**: direct Korepin uniqueness proof of
  Proposition 1.1 (`modIzerginK1_empty_left`, `partitionFn_rankOneTwist_eq_K1`).
- **Section 2**: Proposition 1.3 first in the
  strict non-pole regime (`partitionFn_rankOneTwist_eq_newformulaZ_strict`), then extended by
  continuity to all `β` and self-poles (`partitionFn_rankOneTwist_eq_newformulaZ`, `_div`).
- **Section 3** (`\label{K2}`, DWBC): rectangular coincidence `K₁ = K₂`, `K₂` and
  square `K₃` forms, and DWBC specialization (`partitionFn_dwbc_eq_modIzerginK3`).

Appendix A.1's direct Foda–Wheeler determinant induction and non-vacuity witnesses are formalized
in `Papers.arxiv_2509_11797.FodaWheelerInduction`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix TensorProduct Topology

namespace Papers.arxiv_2509_11797

/-! ### Shared private algebraic, polynomial, and topological helpers -/

private lemma prodPair_ratG_ne_zero' {c : ℂ} (hc : c ≠ 0) {n m : ℕ} {u : Fin n → ℂ}
    {v : Fin m → ℂ} (huv : ∀ i j, u i ≠ v j) : prodPair (ratG c) u v ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦
    div_ne_zero hc (sub_ne_zero.mpr (huv i j))

private lemma prodLeft_ratG_ne_zero' {c : ℂ} (hc : c ≠ 0) {n : ℕ} {u : Fin n → ℂ} {z : ℂ}
    (huz : ∀ i, u i ≠ z) : prodLeft (ratG c) u z ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦ div_ne_zero hc (sub_ne_zero.mpr (huz i))

private lemma prodOmitRight_ratG_self_ne_zero' {c : ℂ} (hc : c ≠ 0) {m : ℕ} {v : Fin m → ℂ}
    (hv : Function.Injective v) (k : Fin m) : prodOmitRight (ratG c) (v k) v k ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hq ↦
    div_ne_zero hc (sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hq).1 (hv h.symm))

private lemma prodOmitRight_ratF_eq_mul' {c : ℂ} (hc : c ≠ 0) (z : ℂ) {m : ℕ} (v : Fin m → ℂ)
    (k : Fin m) : prodOmitRight (ratF c) z v k =
      prodOmitRight (ratG c) z v k * prodOmitRight (ratH c) z v k := by
  simp only [prodOmitRight_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ ratF_eq_ratG_mul_ratH hc

private lemma prodLeft_ratF_eq_mul' {c : ℂ} (hc : c ≠ 0) {n : ℕ} (u : Fin n → ℂ) (z : ℂ) :
    prodLeft (ratF c) u z = prodLeft (ratG c) u z * prodLeft (ratH c) u z := by
  simp only [prodLeft_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ ratF_eq_ratG_mul_ratH hc

private lemma prodPair_ratG_cons {c : ℂ} {n m : ℕ} (z : ℂ) (u' : Fin n → ℂ) (v : Fin m → ℂ) :
    prodPair (ratG c) (Fin.cons z u') v = prodRight (ratG c) z v * prodPair (ratG c) u' v := by
  simp [prodPair_apply, prodRight_apply, Fin.prod_univ_succ]

private lemma prodPair_ratG_omit {c : ℂ} {n m : ℕ} (u : Fin n → ℂ) (v : Fin (m + 1) → ℂ)
    (j : Fin (m + 1)) : prodPair (ratG c) u v =
      prodLeft (ratG c) u (v j) * prodPair (ratG c) u (v ∘ j.succAbove) := by
  simp only [prodPair_apply, prodLeft_apply, Function.comp_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ Fin.prod_univ_succAbove _ j

private lemma eventually_cobounded_ne' (a : ℂ) : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, z ≠ a := by
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop ‖a‖] with z hz h
  subst h; exact (lt_irrefl _) hz

private lemma eventually_cobounded_ne_forall {ι : Type*} [Finite ι] (f : ι → ℂ) :
    ∀ᶠ z : ℂ in Bornology.cobounded ℂ, ∀ i, z ≠ f i :=
  Filter.eventually_all.mpr fun i ↦ eventually_cobounded_ne' (f i)

private lemma poly_eq_of_deg_coeff_roots {m : ℕ} {P Q : Polynomial ℂ} (hP : P.natDegree ≤ m)
    (hQ : Q.natDegree ≤ m) (hcoeff : P.coeff m = Q.coeff m)
    (hpts : ∀ {m' : ℕ}, m = m' + 1 → ∃ v : Fin (m' + 1) → ℂ,
      Function.Injective v ∧ ∀ j : Fin (m' + 1), P.eval (v j) = Q.eval (v j)) : P = Q := by
  cases m with
  | zero =>
    rw [Polynomial.eq_C_of_natDegree_le_zero hP, Polynomial.eq_C_of_natDegree_le_zero hQ, hcoeff]
  | succ m' =>
    obtain ⟨v, hv, hev⟩ := hpts rfl; by_contra hne; have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
    have hdeg : (P - Q).natDegree < m' + 1 := lt_of_le_of_ne
      ((Polynomial.natDegree_sub_le P Q).trans (max_le hP hQ)) fun heq ↦ hsub
      (Polynomial.leadingCoeff_eq_zero.mp
        (by rw [Polynomial.leadingCoeff, heq, Polynomial.coeff_sub, hcoeff, sub_self]))
    let S : Finset ℂ := Finset.univ.image v
    have hroots : S.val ≤ (P - Q).roots := Multiset.le_iff_count.mpr fun x ↦ by
      by_cases hx : x ∈ S
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
        rw [Multiset.count_eq_one_of_mem S.nodup hx, Nat.one_le_iff_ne_zero, ne_eq,
          Multiset.count_eq_zero, Classical.not_not, Polynomial.mem_roots hsub,
          Polynomial.IsRoot, Polynomial.eval_sub, hev j, sub_self]
      · rw [Multiset.count_eq_zero.mpr hx]; exact Nat.zero_le _
    have hle := (Multiset.card_le_card hroots).trans (Polynomial.card_roots' (P - Q))
    rw [Finset.card_val, Finset.card_image_of_injective _ hv, Finset.card_fin] at hle; omega

/-! ### Section 1: Direct Korepin proof of Proposition 1.1 (`K₁`) for rank-one twists -/

/-- Base case `n = 0` for the first modified Izergin determinant `K₁`: when `c ≠ 0`, `v` is
injective, and `v_k - v_l + c ≠ 0` for all `k, l`, `modIzerginK1 c β u v = (1 - β)^m`. -/
theorem modIzerginK1_empty_left {c : ℂ} (hc : c ≠ 0) (β : ℂ) {m : ℕ}
    (u : Fin 0 → ℂ) (v : Fin m → ℂ) (hv : Function.Injective v)
    (hvvc : ∀ k l, v k - v l + c ≠ 0) : modIzerginK1 c β u v = (1 - β) ^ m := by
  let A : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun k l ↦
    (∏ q ∈ Finset.univ.erase l, (v k + c - v q)) / ∏ q ∈ Finset.univ.erase k, (v k - v q)
  have hK1_eq : modIzerginK1Mat c β u v = A - β • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    ext k l; simp only [modIzerginK1Mat_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, prodLeft_apply, Fin.prod_univ_zero, one_mul, A,
      Matrix.of_apply]
    rw [show (if k = l then -β else 0) + prodOmitRight (ratF c) (v k) v k / ratH c (v k) (v l)
      = prodOmitRight (ratF c) (v k) v k / ratH c (v k) (v l) - β * (if k = l then 1 else 0)
        by split_ifs <;> ring]; congr 1
    have hden : (∏ q ∈ Finset.univ.erase k, (v k - v q)) ≠ 0 := Finset.prod_ne_zero_iff.mpr
      fun _ hq ↦ sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hq).1 (hv h.symm)
    rw [prodOmitRight_apply]; simp_rw [ratF_def, Finset.prod_div_distrib]
    by_cases hkl : k = l
    · subst hkl; rw [ratH_self hc, div_one]; congr 1
      exact Finset.prod_congr rfl fun _ _ ↦ by ring
    · have heq : (∏ q ∈ (Finset.univ.erase k).erase l, (v k - v q + c)) =
          ∏ q ∈ (Finset.univ.erase l).erase k, (v k + c - v q) := by
        rw [show (Finset.univ.erase k).erase l = (Finset.univ.erase l).erase k from by
          ext q; simp only [Finset.mem_erase]; tauto]
        exact Finset.prod_congr rfl fun _ _ ↦ by ring
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hkl, Finset.mem_univ l⟩),
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hkl, Finset.mem_univ k⟩), heq,
        ratH_def, show v k + c - v k = c by ring]; field_simp [hc, hden, hvvc k l]
  let d : Fin m → ℂ := fun l ↦ (∏ q ∈ Finset.univ.erase l, (v l - v q))⁻¹
  let B := Matrix.diagonal d * Matrix.vandermonde v
  let U : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun r s ↦
    if r.1 ≤ s.1 then (s.1.choose r.1 : ℂ) * c ^ (s.1 - r.1) else 0
  have hAB : A * B = B * U := by
    ext k s; rw [Matrix.mul_apply, Matrix.mul_apply]
    have hdeg : (Polynomial.X ^ s.1 : Polynomial ℂ).degree <
        (Finset.univ : Finset (Fin m)).card := by
      rw [Finset.card_fin]; exact Polynomial.degree_le_natDegree.trans_lt
        (WithBot.coe_lt_coe.mpr ((Polynomial.natDegree_X_pow_le s.1).trans_lt s.2))
    have hinterp := congr_arg (Polynomial.eval (v k + c))
      (Lagrange.eq_interpolate (s := Finset.univ) hv.injOn hdeg (f := Polynomial.X ^ s.1))
    rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at hinterp
    have hL : (∑ l : Fin m, A k l * B l s) = d k * (v k + c) ^ s.1 := by
      rw [show (v k + c) ^ s.1 = ∑ l : Fin m, v l ^ s.1 *
          (Lagrange.basis Finset.univ v l).eval (v k + c) by
        simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_X] using hinterp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [A, B, Matrix.of_apply, Matrix.diagonal_mul, Matrix.vandermonde_apply, d,
        Lagrange.basis, Polynomial.eval_prod, Lagrange.basisDivisor, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, Finset.prod_mul_distrib,
        Finset.prod_inv_distrib]; ring
    have hflt : (Finset.range m).filter (fun r ↦ r ≤ s.1) = Finset.range (s.1 + 1) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
    have hR : (∑ r : Fin m, B k r * U r s) = d k * (v k + c) ^ s.1 := by
      rw [show (∑ r : Fin m, B k r * U r s) = d k * ∑ r : Fin m,
          (if r.1 ≤ s.1 then (s.1.choose r.1 : ℂ) * c ^ (s.1 - r.1) * v k ^ r.1 else 0) from by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [B, U, Matrix.diagonal_mul, Matrix.vandermonde_apply, Matrix.of_apply, d]
        split_ifs <;> ring, Fin.sum_univ_eq_sum_range (fun r ↦
          if r ≤ s.1 then (s.1.choose r : ℂ) * c ^ (s.1 - r) * v k ^ r else 0) m,
        ← Finset.sum_filter (p := fun r ↦ r ≤ s.1), hflt, add_pow]
      congr 1; exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hL, hR]
  have hB_ne : B.det ≠ 0 := by
    rw [show B = Matrix.diagonal d * Matrix.vandermonde v from rfl, Matrix.det_mul,
      Matrix.det_diagonal, Matrix.det_vandermonde]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun l _ ↦ inv_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun _ hq ↦ sub_ne_zero.mpr fun h ↦
        (Finset.mem_erase.mp hq).1 (hv h.symm)))
      (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Finset.prod_ne_zero_iff.mpr fun _ hj ↦
        sub_ne_zero.mpr fun h ↦ (ne_of_gt (Finset.mem_Ioi.mp hj)) (hv h))
  have htri : (U - β • (1 : Matrix (Fin m) (Fin m) ℂ)).IsUpperTriangular := fun r s hrs ↦ by
    have hnot : ¬r.1 ≤ s.1 := Nat.not_le_of_lt (Fin.lt_def.mp hrs)
    have hne : r ≠ s := Fin.ne_of_gt hrs
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, U, Matrix.of_apply,
      hnot, hne, ↓reduceIte, smul_zero, sub_zero]
  have hU_det : (U - β • (1 : Matrix (Fin m) (Fin m) ℂ)).det = (1 - β) ^ m := by
    rw [Matrix.det_of_isUpperTriangular htri]; simp [U, Finset.prod_const]
  rw [modIzerginK1_apply, hK1_eq]; exact mul_right_cancel₀ hB_ne (by
    have hconj : (A - β • (1 : Matrix (Fin m) (Fin m) ℂ)) * B =
        B * (U - β • (1 : Matrix (Fin m) (Fin m) ℂ)) := by
      rw [sub_mul, mul_sub, hAB, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    simpa only [Matrix.det_mul, hU_det, mul_comm B.det] using congr_arg Matrix.det hconj)

private lemma natDegree_prod_and_coeff_of_le_one {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial ℂ) (hf : ∀ i ∈ s, (f i).natDegree ≤ 1) :
    (∏ i ∈ s, f i).natDegree ≤ s.card ∧ (∏ i ∈ s, f i).coeff s.card = ∏ i ∈ s, (f i).coeff 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨hdeg, hcoeff⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha_deg := hf a (Finset.mem_insert_self a s)
    have hfa :
        f a = Polynomial.C ((f a).coeff 1) * Polynomial.X + Polynomial.C ((f a).coeff 0) := by
      ext d; rcases d with _ | _ | d
      · simp
      · simp
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (f a).natDegree < d + 2)]
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    refine ⟨(Polynomial.natDegree_mul_le (p := f a) (q := ∏ i ∈ s, f i)).trans (by omega), ?_⟩
    conv_lhs => rw [hfa, add_mul, mul_assoc]
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega :
        (∏ i ∈ s, f i).natDegree < s.card + 1), mul_zero, add_zero, hcoeff]

private lemma det_matrix_natDegree_le_and_coeff {m : ℕ}
    (M : Matrix (Fin m) (Fin m) (Polynomial ℂ)) (hM : ∀ k l, (M k l).natDegree ≤ 1) :
    M.det.natDegree ≤ m ∧ M.det.coeff m = (Matrix.of fun k l ↦ (M k l).coeff 1).det := by
  have hterm (σ : Equiv.Perm (Fin m)) : (∏ k : Fin m, M (σ k) k).natDegree ≤ m ∧
      (∏ k : Fin m, M (σ k) k).coeff m = ∏ k : Fin m, (M (σ k) k).coeff 1 := by
    simpa [Finset.card_fin] using
      natDegree_prod_and_coeff_of_le_one Finset.univ (fun k ↦ M (σ k) k) fun k _ ↦ hM (σ k) k
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_apply]; refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
    exact (Polynomial.natDegree_mul_le (p := ((Equiv.Perm.sign σ : ℤ) : Polynomial ℂ))).trans
      (by simpa [Polynomial.natDegree_intCast] using (hterm σ).1)
  · rw [Matrix.det_apply, Matrix.det_apply, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, ← Polynomial.C_eq_intCast,
      Polynomial.coeff_C_mul, (hterm σ).2]; simp

private noncomputable def moveToFirstPerm {k : ℕ} (i : Fin (k + 1)) : Equiv.Perm (Fin (k + 1)) :=
  Equiv.ofBijective (Fin.cases i i.succAbove) (Finite.injective_iff_bijective.mp fun a b ↦ by
    refine Fin.cases ?_ (fun _ ↦ ?_) a <;> refine Fin.cases ?_ (fun _ ↦ ?_) b <;>
      simp [Fin.succAbove_ne, Fin.succAbove_right_injective.eq_iff])

private lemma prodOmitRight_omit_split (φ : ℂ → ℂ → ℂ) {m' : ℕ} (v : Fin (m' + 1) → ℂ)
    (j : Fin (m' + 1)) (k₀ : Fin m') :
    prodOmitRight φ (v (j.succAbove k₀)) v (j.succAbove k₀) =
      φ (v (j.succAbove k₀)) (v j) *
        prodOmitRight φ (v (j.succAbove k₀)) (v ∘ j.succAbove) k₀ := by
  rw [prodOmitRight_apply, ← Finset.mul_prod_erase _ _
    (Finset.mem_erase.mpr ⟨(Fin.succAbove_ne j k₀).symm, Finset.mem_univ j⟩),
    prodOmitRight_apply]; congr 1
  have himg : ((Finset.univ : Finset (Fin m')).erase k₀).map j.succAboveEmb =
      ((Finset.univ : Finset (Fin (m' + 1))).erase (j.succAbove k₀)).erase j := by
    ext q; simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, Fin.succAboveEmb_apply]
    refine ⟨by rintro ⟨r, hr, rfl⟩; exact ⟨Fin.succAbove_ne j r, fun h ↦
      hr.1 (Fin.succAbove_right_injective h), trivial⟩, fun ⟨hqj, hqk, _⟩ ↦ ?_⟩
    obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hqj
    exact ⟨r, ⟨fun h ↦ hqk (congrArg j.succAbove h), trivial⟩, rfl⟩
  rw [← himg, Finset.prod_map]; rfl

private lemma eval_korepinPoly_at_v {c : ℂ} (hc : c ≠ 0) (β : ℂ) {n m' : ℕ}
    (u' : Fin n → ℂ) (v : Fin (m' + 1) → ℂ) (hv : Function.Injective v)
    (hvvc : ∀ k l, v k - v l + c ≠ 0) (j : Fin (m' + 1))
    (M_poly : Matrix (Fin (m' + 1)) (Fin (m' + 1)) (Polynomial ℂ))
    (hM_eval : ∀ z k l, (M_poly k l).eval z = ((z - v k) / c) * (if k = l then -β else 0) +
      ((z - v k + c) / c) *
        (prodLeft (ratF c) u' (v k) * prodOmitRight (ratF c) (v k) v k / ratH c (v k) (v l))) :
    M_poly.det.eval (v j) = prodLeft (ratF c) u' (v j) * prodOmitRight (ratH c) (v j) v j *
      modIzerginK1 c β u' (v ∘ j.succAbove) := by
  let A := M_poly.map (Polynomial.evalRingHom (v j))
  rw [show M_poly.det.eval (v j) = A.det from by
    simpa [A] using (Polynomial.evalRingHom (v j)).map_det M_poly]
  let rj := prodLeft (ratF c) u' (v j) * prodOmitRight (ratF c) (v j) v j
  have hA_row_j : ∀ l, A j l = rj / ratH c (v j) (v l) := fun l ↦ by
    simp [A, hM_eval (v j) j l, div_self hc, rj]
  by_cases hLj : prodLeft (ratF c) u' (v j) = 0
  · rw [Matrix.det_eq_zero_of_row_eq_zero j (fun l ↦ by
      rw [hA_row_j l]; dsimp only [rj]; rw [hLj, zero_mul, zero_div]), hLj, zero_mul, zero_mul]
  · have hOj_G := prodOmitRight_ratG_self_ne_zero' hc hv j
    have hOj_H : prodOmitRight (ratH c) (v j) v j ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun l _ ↦ div_ne_zero (hvvc j l) hc
    have hrj_ne : rj ≠ 0 := mul_ne_zero hLj
      (by rw [prodOmitRight_ratF_eq_mul' hc]; exact mul_ne_zero hOj_G hOj_H)
    let α : Fin (m' + 1) → ℂ := fun k ↦ if k = j then 0 else -(A k j / rj)
    let L : Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℂ := Matrix.of fun k q ↦
      (if k = q then 1 else 0) + (if q = j then α k else 0)
    let τ : Fin 1 ⊕ Fin m' ≃ Fin (m' + 1) :=
      (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 m'))).trans (moveToFirstPerm j)
    have hτ_inl (a : Fin 1) : τ (Sum.inl a) = j := by
      fin_cases a; change moveToFirstPerm j 0 = j; simp [moveToFirstPerm]
    have hτ_inr (r : Fin m') : τ (Sum.inr r) = j.succAbove r := by simp [τ, moveToFirstPerm]
    have hL_det : L.det = 1 := by
      have hLb : L.submatrix τ τ = Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℂ) 0
          (Matrix.of fun k₀ _ ↦ α (j.succAbove k₀)) (1 : Matrix (Fin m') (Fin m') ℂ) := by
        ext (a | a) (b | b)
        · fin_cases a; fin_cases b; simp [L, hτ_inl, α]
        · fin_cases a; simp [L, hτ_inl, hτ_inr, Fin.succAbove_ne j b]
        · fin_cases b; simp [L, hτ_inl, hτ_inr, Fin.succAbove_ne j a]
        · simp [L, hτ_inr, Fin.succAbove_ne j b, Matrix.one_apply]
      rw [← Matrix.det_submatrix_equiv_self τ L, hLb, Matrix.det_fromBlocks_zero₁₂,
        Matrix.det_one, Matrix.det_one, mul_one]
    have hLA_entry (k l) : (L * A) k l = A k l + α k * A j l := by
      rw [Matrix.mul_apply, show (∑ q : Fin (m' + 1), L k q * A q l) =
          (∑ q : Fin (m' + 1), if k = q then A q l else 0) +
            ∑ q : Fin (m' + 1), if q = j then α k * A q l else 0 from by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by
            simp only [L, Matrix.of_apply]; split_ifs <;> ring,
        Finset.sum_ite_eq, Finset.sum_ite_eq']; simp
    have hLA_jj : (L * A) j j = rj := by
      rw [hLA_entry, show α j = 0 by simp [α], zero_mul, add_zero, hA_row_j, ratH_self hc,
        div_one]
    have hLA_col_j (k₀ : Fin m') : (L * A) (j.succAbove k₀) j = 0 := by
      rw [hLA_entry, show α (j.succAbove k₀) = -(A (j.succAbove k₀) j / rj) from by
        simp [α, Fin.succAbove_ne j k₀], hA_row_j j, ratH_self hc, div_one]
      field_simp [hrj_ne]; ring
    let B_sub : Matrix (Fin m') (Fin m') ℂ :=
      Matrix.of fun k₀ l₀ ↦ (L * A) (j.succAbove k₀) (j.succAbove l₀)
    have hA_det : A.det = rj * B_sub.det := by
      have hLb : (L * A).submatrix τ τ = Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ rj)
          (Matrix.of fun _ l₀ ↦ (L * A) j (j.succAbove l₀)) 0 B_sub := by
        ext (a | a) (b | b)
        · fin_cases a; fin_cases b; simp [hτ_inl, hLA_jj]
        · fin_cases a; simp [hτ_inl, hτ_inr]
        · fin_cases b; simp [hτ_inl, hτ_inr, hLA_col_j]
        · simp [hτ_inr, B_sub]
      rw [show A.det = (L * A).det from by rw [Matrix.det_mul, hL_det, one_mul],
        ← Matrix.det_submatrix_equiv_self τ (L * A), hLb, Matrix.det_fromBlocks_zero₂₁,
        Matrix.det_fin_one]; simp
    let dL (k₀ : Fin m') := ((v j - v (j.succAbove k₀)) / c) * ratF c (v j) (v (j.succAbove k₀))
    let dR (l₀ : Fin m') := (ratF c (v j) (v (j.succAbove l₀)))⁻¹
    have hB_sub_eq : B_sub =
        Matrix.diagonal dL * modIzerginK1Mat c β u' (v ∘ j.succAbove) * Matrix.diagonal dR := by
      ext k₀ l₀; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      simp only [B_sub, Matrix.of_apply, hLA_entry, modIzerginK1Mat_apply, Function.comp_apply]
      let k := j.succAbove k₀; let l := j.succAbove l₀
      have hkj : k ≠ j := Fin.succAbove_ne j k₀; have hlj : l ≠ j := Fin.succAbove_ne j l₀
      have hsub_jk : v j - v k ≠ 0 := sub_ne_zero.mpr fun h ↦ hkj (hv h).symm
      have hsub_jl : v j - v l ≠ 0 := sub_ne_zero.mpr fun h ↦ hlj (hv h).symm
      have hsub_kj : v k - v j ≠ 0 := sub_ne_zero.mpr fun h ↦ hkj (hv h)
      have hsplit : A k l + α k * A j l = ((v j - v k) / c) * (if k₀ = l₀ then -β else 0) +
          ratH c (v j) (v k) * prodLeft (ratF c) u' (v k) * (prodOmitRight (ratF c) (v k) v k *
            ((ratH c (v k) (v l))⁻¹ - (ratH c (v k) (v j) * ratH c (v j) (v l))⁻¹)) := by
        rw [show α k = -(A k j / rj) from ite_eq_right_iff.mpr fun h ↦ absurd h hkj, hA_row_j l]
        have hkl_eq : (k = l) = (k₀ = l₀) := propext Fin.succAbove_right_injective.eq_iff
        simp only [A, Matrix.map_apply, Polynomial.coe_evalRingHom, hM_eval (v j) k l,
          hM_eval (v j) k j, ite_eq_right_iff.mpr fun h ↦ absurd h hkj, mul_zero, zero_add,
          hkl_eq, ratH_def]; field_simp [hrj_ne]; ring
      have hinv : (ratH c (v k) (v l))⁻¹ - (ratH c (v k) (v j) * ratH c (v j) (v l))⁻¹ =
          c * (v k - v j) * (v j - v l) /
            ((v k - v l + c) * (v k - v j + c) * (v j - v l + c)) := by
        simp only [ratH_def]; field_simp [hc, hvvc _ _, hvvc _ j, hvvc j _]; ring
      have hcancel : prodOmitRight (ratF c) (v k) v k *
          ((ratH c (v k) (v l))⁻¹ - (ratH c (v k) (v j) * ratH c (v j) (v l))⁻¹) =
          ((v j - v k) / c) * (ratF c (v j) (v k) / ratH c (v j) (v k)) *
            prodOmitRight (ratF c) (v k) (v ∘ j.succAbove) k₀ /
            (ratH c (v k) (v l) * ratF c (v j) (v l)) := by
        dsimp only [k, l] at hsub_jk hsub_jl hsub_kj ⊢
        rw [prodOmitRight_omit_split (ratF c) v j k₀, hinv, ratF_def, ratF_def, ratF_def,
          ratH_def, ratH_def]
        field_simp [hc, hsub_jk, hsub_jl, hsub_kj, hvvc j _, hvvc _ j, hvvc _ _]; ring
      rw [hsplit, hcancel]
      have hHjk := hvvc j (j.succAbove k₀); have hHjl := hvvc j (j.succAbove l₀)
      dsimp only [dL, dR, k, l] at hsub_jk hsub_jl hsub_kj ⊢; simp only [ratF_def, ratH_def]
      by_cases hkl : k₀ = l₀
      · subst hkl; simp only [↓reduceIte]; field_simp [hc, hHjk, hsub_jk]
      · simp only [hkl, ↓reduceIte, mul_zero, zero_add]
        field_simp [hc, hHjk, hHjl, hsub_jk, hsub_jl, hsub_kj]
    have hB_det : B_sub.det =
        (prodOmitRight (ratG c) (v j) v j)⁻¹ * modIzerginK1 c β u' (v ∘ j.succAbove) := by
      have hdL : (Matrix.diagonal dL).det = (prodOmitRight (ratG c) (v j) v j)⁻¹ *
          ∏ k₀ : Fin m', ratF c (v j) (v (j.succAbove k₀)) := by
        rw [Matrix.det_diagonal, Finset.prod_mul_distrib, prodOmitRight_eq_prod_succAbove,
          ← Finset.prod_inv_distrib]
        congr 1; exact Finset.prod_congr rfl fun _ _ ↦ by rw [ratG_def, inv_div]
      have hF_ne : (∏ k₀ : Fin m', ratF c (v j) (v (j.succAbove k₀))) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun k₀ _ ↦ div_ne_zero (hvvc j (j.succAbove k₀))
          (sub_ne_zero.mpr fun h ↦ (Fin.succAbove_ne j k₀).symm (hv h))
      rw [hB_sub_eq, Matrix.det_mul, Matrix.det_mul, hdL, Matrix.det_diagonal]
      dsimp only [dR]; rw [Finset.prod_inv_distrib, ← modIzerginK1_apply]; field_simp [hF_ne]
    rw [hA_det, hB_det]; dsimp only [rj]; rw [prodOmitRight_ratF_eq_mul' hc]; field_simp [hOj_G]

/-- Proposition 1.1: direct Korepin proof of the `K₁`
determinant formula for the partition function with rank-one boundary twists `B = |e⟩⟨w|` and
`Ĉ = |s⟩⟨n|` whenever `c ≠ 0`, `tr(B Ĉ) ≠ 0`, `β ≠ 1`, `v` is injective, `u_i ≠ v_j`, and
`v_k - v_l + c ≠ 0`. -/
theorem partitionFn_rankOneTwist_eq_K1 {c : ℂ} (hc : c ≠ 0) {n m : ℕ}
    (e w s nVec : SpinSpace) {u : Fin n → ℂ} {v : Fin m → ℂ}
    (hBC : (rankOneTwist e w * rankOneTwist s nVec).trace ≠ 0)
    (hbeta : twistBeta (rankOneTwist e w) (rankOneTwist s nVec) ≠ 1)
    (hv : Function.Injective v) (huv : ∀ i j, u i ≠ v j) (hvvc : ∀ k l, v k - v l + c ≠ 0) :
    partitionFn c u v (rankOneTwist e w) (rankOneTwist s nVec) =
      (rankOneTwist e w).trace ^ n * (rankOneTwist s nVec).trace ^ m /
        (1 - twistBeta (rankOneTwist e w) (rankOneTwist s nVec)) ^ m *
        (prodPair (ratG c) u v)⁻¹ *
        modIzerginK1 c (twistBeta (rankOneTwist e w) (rankOneTwist s nVec)) u v := by
  let B := rankOneTwist e w; let Chat := rankOneTwist s nVec; let β := twistBeta B Chat
  have h1b : 1 - β ≠ 0 := sub_ne_zero.mpr hbeta.symm
  induction n generalizing m with
  | zero =>
    rw [partitionFn_zero_left, modIzerginK1_empty_left hc β u v hv hvvc,
      show prodPair (ratG c) u v = 1 by simp [prodPair_apply], inv_one, pow_zero, one_mul,
      mul_one, div_mul_cancel₀ _ (pow_ne_zero m h1b)]
  | succ n ih =>
    let u' : Fin n → ℂ := Fin.tail u
    have hu_cons : u = Fin.cons (u 0) u' := (Fin.cons_self_tail u).symm
    have huv' : ∀ i k, u' i ≠ v k := fun i k ↦ huv i.succ k
    let dKL (k l : Fin m) := if k = l then -β else 0
    let CKL (k l : Fin m) :=
      prodLeft (ratF c) u' (v k) * prodOmitRight (ratF c) (v k) v k / ratH c (v k) (v l)
    let M_poly : Matrix (Fin m) (Fin m) (Polynomial ℂ) := Matrix.of fun k l ↦
      Polynomial.C (c⁻¹ * (dKL k l + CKL k l)) * Polynomial.X +
        Polynomial.C (c⁻¹ * ((c - v k) * CKL k l - v k * dKL k l))
    have hM_deg : ∀ k l, (M_poly k l).natDegree ≤ 1 := fun k l ↦
      (Polynomial.natDegree_add_le _ _).trans
        (max_le ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)
          (by rw [Polynomial.natDegree_C]; exact Nat.zero_le 1))
    have hM_eval (z k l) : (M_poly k l).eval z = ((z - v k) / c) * (if k = l then -β else 0) +
        ((z - v k + c) / c) * (prodLeft (ratF c) u' (v k) *
          prodOmitRight (ratF c) (v k) v k / ratH c (v k) (v l)) := by
      simp only [M_poly, Matrix.of_apply, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, div_eq_mul_inv]; dsimp only [dKL, CKL]; ring
    obtain ⟨hP0_deg, hP0_top⟩ := det_matrix_natDegree_le_and_coeff M_poly hM_deg
    have hP0_top_eq : M_poly.det.coeff m = c⁻¹ ^ m * modIzerginK1 c β u' v := by
      have hmat : (Matrix.of fun k l ↦ (M_poly k l).coeff 1) =
          c⁻¹ • modIzerginK1Mat c β u' v := by
        ext k l; simp [M_poly, modIzerginK1Mat_apply, dKL, CKL]
      rw [hP0_top, modIzerginK1_apply, hmat, Matrix.det_smul, Fintype.card_fin]
    let K := B.trace ^ (n + 1) * Chat.trace ^ m / (1 - β) ^ m * (prodPair (ratG c) u' v)⁻¹
    let P := Polynomial.C K * M_poly.det
    obtain ⟨Q, hQ_eval, hQ_deg, hQ_top⟩ := exists_poly_partitionFn_cons c u' v B Chat
    have hPQ_top : P.coeff m = Q.coeff m := by
      rw [Polynomial.coeff_C_mul, hP0_top_eq, hQ_top, ih hv huv' hvvc]
      dsimp only [K, B, Chat, β]; rw [pow_succ']; ring
    have hPQ : P = Q := by
      refine poly_eq_of_deg_coeff_roots
        ((Polynomial.natDegree_C_mul_le K _).trans hP0_deg) hQ_deg hPQ_top ?_
      intro m' hm; subst hm; refine ⟨v, hv, fun j ↦ ?_⟩
      rw [show P.eval (v j) = K * M_poly.det.eval (v j) by simp [P],
        eval_korepinPoly_at_v hc β u' v hv hvvc j M_poly hM_eval, hQ_eval (v j)]
      have hp := partitionFn_rankOneTwist_pinch hc e w s nVec (Fin.cons (v j) u') v 0 j
        (Fin.cons_zero _ _)
      have hL_om : prodOmitLeft (ratH c) (Fin.cons (v j) u') 0 (v j) =
          prodLeft (ratH c) u' (v j) := by
        rw [prodOmitLeft_eq_prod_succAbove, prodLeft_apply]
        exact Finset.prod_congr rfl fun r _ ↦ by simp
      rw [show Fin.cons (v j) u' ∘ (0 : Fin (n + 1)).succAbove = u' from rfl, hL_om] at hp
      rw [hp, ih (hv.comp Fin.succAbove_right_injective) (fun i k ↦ huv' i (j.succAbove k))
        (fun k l ↦ hvvc (j.succAbove k) (j.succAbove l))]
      have hBC_tr : (B * Chat).trace = B.trace * Chat.trace / (1 - β) :=
        eq_div_of_mul_eq h1b (by rw [mul_comm]; exact one_sub_twistBeta_mul_trace hBC)
      have hGu'_ne := prodLeft_ratG_ne_zero' hc fun i ↦ huv' i j
      dsimp only [K, B, Chat, β]
      rw [prodPair_ratG_omit (c := c) u' v j, prodLeft_ratF_eq_mul' hc, hBC_tr,
        pow_succ' B.trace n, pow_succ' Chat.trace m', pow_succ' (1 - twistBeta _ _) m']
      field_simp [h1b, hGu'_ne]; ring
    have hev := congr_arg (Polynomial.eval (u 0)) hPQ
    rw [hQ_eval (u 0), ← hu_cons] at hev; rw [← hev]
    have hP0_u0 : M_poly.det.eval (u 0) =
        (prodRight (ratG c) (u 0) v)⁻¹ * modIzerginK1 c β u v := by
      have hdiag : M_poly.map (Polynomial.evalRingHom (u 0)) =
          Matrix.diagonal (fun k ↦ (ratG c (u 0) (v k))⁻¹) * modIzerginK1Mat c β u v := by
        ext k l
        have hG_ne : ratG c (u 0) (v k) ≠ 0 := div_ne_zero hc (sub_ne_zero.mpr (huv 0 k))
        have hF_cons : prodLeft (ratF c) u (v k) =
            ratF c (u 0) (v k) * prodLeft (ratF c) u' (v k) := by
          rw [hu_cons, prodLeft_apply, Fin.prod_univ_succ]; rfl
        rw [Matrix.diagonal_mul]
        simp only [Matrix.map_apply, Polynomial.coe_evalRingHom, hM_eval (u 0) k l,
          modIzerginK1Mat_apply, ← show (ratG c (u 0) (v k))⁻¹ = (u 0 - v k) / c from by
            rw [ratG_def, inv_div],
          ← show ratH c (u 0) (v k) = (u 0 - v k + c) / c from rfl, hF_cons,
          ratF_eq_ratG_mul_ratH hc]
        field_simp [hG_ne]
      rw [show M_poly.det.eval (u 0) = (M_poly.map (Polynomial.evalRingHom (u 0))).det from by
          simpa using (Polynomial.evalRingHom (u 0)).map_det M_poly,
        hdiag, Matrix.det_mul, Matrix.det_diagonal, ← modIzerginK1_apply, prodRight_apply,
        Finset.prod_inv_distrib]
    rw [show P.eval (u 0) = K * M_poly.det.eval (u 0) from by simp [P], hP0_u0, hu_cons,
      prodPair_ratG_cons (u 0) u' v, Fin.cons_zero, mul_inv]
    dsimp only [K, B, Chat, β]; ring


/-! ### Section 2: Proposition 1.3 -/

private lemma tendsto_finset_prod' {α ι R : Type*} [TopologicalSpace R] [CommMonoid R]
    [ContinuousMul R] {l : Filter α} (s : Finset ι) (f : ι → α → R) (g : ι → R)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (𝓝 (g i))) :
    Filter.Tendsto (fun y ↦ ∏ i ∈ s, f i y) l (𝓝 (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simpa [Finset.prod_insert ha] using
      (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_finset_prod' {α ι R : Type*} [TopologicalSpace α]
    [TopologicalSpace R] [CommMonoid R] [ContinuousMul R] (s : Finset ι) (f : ι → α → R)
    {x : α} (hf : ∀ i ∈ s, ContinuousAt (f i) x) : ContinuousAt (fun y ↦ ∏ i ∈ s, f i y) x :=
  tendsto_finset_prod' s f (fun i ↦ f i x) fun i hi ↦ (hf i hi).tendsto

private lemma continuous_finset_prod' {α ι R : Type*} [TopologicalSpace α] [TopologicalSpace R]
    [CommMonoid R] [ContinuousMul R] (s : Finset ι) (f : ι → α → R)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∏ i ∈ s, f i x :=
  continuous_iff_continuousAt.mpr fun _ ↦
    continuousAt_finset_prod' s f fun i hi ↦ (hf i hi).continuousAt

private lemma continuousAt_matrix_det' {α ι : Type*} [TopologicalSpace α] [Fintype ι]
    [DecidableEq ι] {A : α → Matrix ι ι ℂ} {x : α}
    (h : ∀ i j, ContinuousAt (fun y ↦ A y i j) x) : ContinuousAt (fun y ↦ (A y).det) x :=
  (continuous_id.matrix_det : Continuous Matrix.det).continuousAt.comp
    (continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ h i j)

private lemma tendsto_matrix_det' {α ι : Type*} [Fintype ι] [DecidableEq ι] {l : Filter α}
    {A : α → Matrix ι ι ℂ} {B : Matrix ι ι ℂ}
    (h : ∀ i j, Filter.Tendsto (fun x ↦ A x i j) l (𝓝 (B i j))) :
    Filter.Tendsto (fun x ↦ (A x).det) l (𝓝 B.det) :=
  (continuous_id.matrix_det : Continuous Matrix.det).continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ h i j)

private lemma tendsto_nhdsGT_zero' {α : Type*} [TopologicalSpace α] {f : ℝ → α} {y : α}
    (hf : ContinuousAt f 0) (hy : f 0 = y) : Filter.Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 y) := by
  subst hy; exact hf.tendsto.mono_left nhdsWithin_le_nhds

private lemma eventually_add_mul_ne_zero_nhdsGT {a b : ℂ} (h : a ≠ 0 ∨ b ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), a + (t : ℂ) * b ≠ 0 := by
  have hc : Continuous fun t : ℝ ↦ a + (t : ℂ) * b :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  by_cases ha : a ≠ 0
  · exact eventually_nhdsWithin_of_eventually_nhds (hc.continuousAt.eventually_ne (by simpa))
  · have ha0 : a = 0 := not_not.mp ha; subst ha0
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [Complex.ofReal_ne_zero.mpr (ne_of_gt ht), h.resolve_left ha]

private lemma vdmDelta_ne_zero' {c : ℂ} (hc : c ≠ 0) {n : ℕ} {u : Fin n → ℂ}
    (hu : Function.Injective u) : vdmDelta c u ≠ 0 := by
  rw [vdmDelta_eq_prod_sub_div]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦
    div_ne_zero (sub_ne_zero.mpr fun h ↦ (ne_of_lt (Finset.mem_Ioi.mp hj)) (hu h).symm) hc

private lemma vdmDeltaPrime_ne_zero' {c : ℂ} (hc : c ≠ 0) {m : ℕ} {v : Fin m → ℂ}
    (hv : Function.Injective v) : vdmDeltaPrime c v ≠ 0 := by
  rw [vdmDeltaPrime_eq_vdmDelta_neg]; exact vdmDelta_ne_zero' hc (neg_injective.comp hv)

private lemma twistBeta_comm (B Chat : Matrix (Fin 2) (Fin 2) ℂ) :
    twistBeta Chat B = twistBeta B Chat := by
  rw [twistBeta_def, twistBeta_def, Matrix.trace_mul_comm Chat B, mul_comm Chat.trace B.trace]

private lemma prodPair_neg_swap (φ : ℂ → ℂ → ℂ) {n m : ℕ} (u : Fin n → ℂ) (v : Fin m → ℂ)
    (hswap : ∀ x y, φ (-y) (-x) = φ x y) : prodPair φ (-v) (-u) = prodPair φ u v := by
  simp only [prodPair_apply, Pi.neg_apply, hswap]; exact Finset.prod_comm

/-- Negation-transposition symmetry of the mixed rectangular factor:
`mixedIzerginFactor c β (-v̄) (-ū) = mixedIzerginFactor c β ū v̄`. -/
theorem mixedIzerginFactor_neg_swap (c β : ℂ) {n m : ℕ} (u : Fin n → ℂ) (v : Fin m → ℂ) :
    mixedIzerginFactor c β (-v) (-u) = mixedIzerginFactor c β u v := by
  have hH : prodPair (ratH c) (-v) (-u) = prodPair (ratH c) u v :=
    prodPair_neg_swap (ratH c) u v fun _ _ ↦ by rw [ratH_def, ratH_def]; ring
  have hG : prodPair (ratG c) (-v) (-u) = prodPair (ratG c) u v :=
    prodPair_neg_swap (ratG c) u v fun _ _ ↦ by rw [ratG_def, ratG_def]; ring
  have hD1 : vdmDelta c (-v) = vdmDeltaPrime c v := (vdmDeltaPrime_eq_vdmDelta_neg c v).symm
  have hD2 : vdmDeltaPrime c (-u) = vdmDelta c u := by rw [vdmDeltaPrime_eq_vdmDelta_neg, neg_neg]
  by_cases hmn : m ≤ n
  · rw [mixedIzerginFactor_eq_le c β hmn (-v) (-u), mixedIzerginFactor_eq_ge c β hmn u v,
      ← mixedIzerginMatGe_transpose c β hmn u v, Matrix.det_transpose, hH, hG, hD1, hD2]; ring
  · have hnm : n ≤ m := Nat.le_of_not_ge hmn
    rw [mixedIzerginFactor_eq_ge c β hnm (-v) (-u), mixedIzerginFactor_eq_le c β hnm u v,
      ← mixedIzerginMatLe_transpose c β hnm u v, Matrix.det_transpose, hH, hG, hD1, hD2]; ring

/-- Symmetry of the homogeneous rank-one boundary prefactor under lattice transposition:
`rankOnePrefactor m n Ĉ B = rankOnePrefactor n m B Ĉ`. -/
theorem rankOnePrefactor_swap (n m : ℕ) (B Chat : Matrix (Fin 2) (Fin 2) ℂ) :
    rankOnePrefactor m n Chat B = rankOnePrefactor n m B Chat := by
  rw [rankOnePrefactor_apply, rankOnePrefactor_apply, Matrix.trace_mul_comm Chat B, Nat.min_comm]
  by_cases hmn : m ≤ n <;> by_cases hnm : n ≤ m
  · have h : n = m := by omega
    subst h; simp
  · simp [hmn, hnm]
  · simp [hmn, hnm]
  · omega

/-- Proposition 1.3 in the strict non-pole regime
(`β ≠ 1` and all `u_i - u_j + c ≠ 0`, `v_k - v_l + c ≠ 0`). -/
theorem partitionFn_rankOneTwist_eq_newformulaZ_strict {c : ℂ} (hc : c ≠ 0) {n m : ℕ}
    (e w s nVec : SpinSpace) {u : Fin n → ℂ} {v : Fin m → ℂ}
    (hBC : (rankOneTwist e w * rankOneTwist s nVec).trace ≠ 0)
    (hbeta : twistBeta (rankOneTwist e w) (rankOneTwist s nVec) ≠ 1)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (huv : ∀ i j, u i ≠ v j) (huvc : ∀ i j, u i - v j + c ≠ 0)
    (huuc : ∀ i j, u i - u j + c ≠ 0) (hvvc : ∀ k l, v k - v l + c ≠ 0) :
    partitionFn c u v (rankOneTwist e w) (rankOneTwist s nVec) =
      rankOnePrefactor n m (rankOneTwist e w) (rankOneTwist s nVec) *
        mixedIzerginFactor c (twistBeta (rankOneTwist e w) (rankOneTwist s nVec)) u v := by
  let B := rankOneTwist e w; let Chat := rankOneTwist s nVec; let β := twistBeta B Chat
  by_cases hmn : m ≤ n
  · rw [partitionFn_rankOneTwist_eq_K1 hc e w s nVec hBC hbeta hv huv hvvc,
      rankOnePrefactor_eq_div_one_sub_twistBeta n m hBC hbeta,
      mixedIzerginFactor_eq_inv_prodPair_mul_modIzerginK1 hc β hmn hu hv huv huvc hvvc]
    dsimp only [B, Chat, β]; rw [Nat.min_eq_right hmn]; ring
  · have hnm : n ≤ m := Nat.le_of_not_ge hmn
    have hBC' : (Chat * B).trace ≠ 0 := by rwa [Matrix.trace_mul_comm]
    have hbeta' : twistBeta Chat B ≠ 1 := by rwa [twistBeta_comm]
    have hv' : Function.Injective (-v) := neg_injective.comp hv
    have hu' : Function.Injective (-u) := neg_injective.comp hu
    have hvu' : ∀ j i, (-v) j ≠ (-u) i := fun j i h ↦ huv i j (neg_inj.mp h).symm
    have hvuc' : ∀ j i, (-v) j - (-u) i + c ≠ 0 := fun j i h ↦
      huvc i j (by simp only [Pi.neg_apply] at h; linear_combination h)
    have huuc' : ∀ k l, (-u) k - (-u) l + c ≠ 0 := fun k l h ↦
      huuc l k (by simp only [Pi.neg_apply] at h; linear_combination h)
    rw [partitionFn_swap_duality c u v B Chat,
      partitionFn_rankOneTwist_eq_K1 hc s nVec e w hBC' hbeta' hu' hvu' huuc']
    dsimp only [B, Chat] at hBC' hbeta' ⊢
    rw [twistBeta_comm B Chat, ← mixedIzerginFactor_neg_swap c (twistBeta B Chat) u v,
      ← rankOnePrefactor_swap n m B Chat,
      rankOnePrefactor_eq_div_one_sub_twistBeta m n hBC' hbeta', twistBeta_comm B Chat,
      mixedIzerginFactor_eq_inv_prodPair_mul_modIzerginK1 hc (twistBeta B Chat) hnm hv' hu'
        hvu' hvuc' huuc']
    dsimp only [B, Chat, β]; rw [Nat.min_eq_right hnm]; ring

private noncomputable def latticeMat {n m : ℕ} (T : Module.End ℂ (LatticeTensor n m)) :
    Matrix ((Fin n ⊕ Fin m) → Fin 2) ((Fin n ⊕ Fin m) → Fin 2) ℂ :=
  LinearMap.toMatrix (latticeBasis n m) (latticeBasis n m) T

private lemma fullTwistOp_eq_map {n m : ℕ} (B Chat : Matrix (Fin 2) (Fin 2) ℂ) :
    fullTwistOp (n := n) (m := m) B Chat =
      PiTensorProduct.map (Sum.elim (fun _ ↦ B.toLin') (fun _ ↦ Chat.toLin')) := rfl

private lemma latticeBasis_eq (n m : ℕ) :
    latticeBasis n m = Basis.piTensorProduct fun _ ↦ Pi.basisFun ℂ (Fin 2) := rfl

private lemma latticeMat_fullTwistOp {n m : ℕ} (B Chat : Matrix (Fin 2) (Fin 2) ℂ)
    (σ τ : (Fin n ⊕ Fin m) → Fin 2) :
    latticeMat (fullTwistOp (n := n) (m := m) B Chat) σ τ =
      (∏ i : Fin n, B (σ (Sum.inl i)) (τ (Sum.inl i))) *
        ∏ j : Fin m, Chat (σ (Sum.inr j)) (τ (Sum.inr j)) := by
  rw [latticeMat, LinearMap.toMatrix_apply]
  change PiTensorProduct.piFunEquiv (fun _ : Fin n ⊕ Fin m ↦ Fin 2)
    (fullTwistOp B Chat (latticeBasis n m τ)) σ = _
  rw [fullTwistOp_eq_map, latticeBasis_eq, Basis.piTensorProduct_apply, PiTensorProduct.map_tprod,
    PiTensorProduct.piFunEquiv_tprod_apply, Fintype.prod_sum_type]
  congr 1 <;>
    exact Finset.prod_congr rfl fun _ _ ↦ by simp [Pi.basisFun_apply, Matrix.toLin'_apply]

private lemma continuous_partitionFn_of {α : Type*} [TopologicalSpace α] (c : ℂ) (n m : ℕ)
    {u : α → Fin n → ℂ} {v : α → Fin m → ℂ} {B Chat : α → Matrix (Fin 2) (Fin 2) ℂ}
    (hu : ∀ i, Continuous fun a ↦ u a i) (hv : ∀ j, Continuous fun a ↦ v a j)
    (hB : ∀ i j, Continuous fun a ↦ B a i j) (hChat : ∀ i j, Continuous fun a ↦ Chat a i j) :
    Continuous fun a ↦ partitionFn c (u a) (v a) (B a) (Chat a) := by
  have hFT : Continuous fun a ↦ latticeMat (fullTwistOp (n := n) (m := m) (B a) (Chat a)) := by
    refine continuous_matrix fun σ τ ↦ ?_; simp_rw [latticeMat_fullTwistOp]
    exact (continuous_finset_prod' Finset.univ _ fun i _ ↦ hB _ _).mul
      (continuous_finset_prod' Finset.univ _ fun j _ ↦ hChat _ _)
  have hRow (i : Fin n) (l : List (Fin m)) : Continuous fun a ↦
      latticeMat (l.foldr (fun j acc ↦ vertexROp c i j (u a i - v a j) ∘ₗ acc) LinearMap.id) := by
    induction l with
    | nil => simpa using (continuous_const : Continuous fun _ : α ↦ latticeMat LinearMap.id)
    | cons j tl ih =>
      have hstep : Continuous fun a ↦
          ((u a i - v a j) / c) • (1 : Matrix ((Fin n ⊕ Fin m) → Fin 2) _ ℂ) +
            latticeMat (slotSwapOp i j) :=
        ((((hu i).sub (hv j)).div_const c).smul continuous_const).add continuous_const
      refine (hstep.matrix_mul ih).congr fun a ↦ ?_
      dsimp only [latticeMat]
      rw [List.foldr_cons, LinearMap.toMatrix_comp (latticeBasis n m) (latticeBasis n m),
        vertexROp_def, map_add, map_smul, LinearMap.toMatrix_id]
  have hBulk (l : List (Fin n)) : Continuous fun a ↦ latticeMat (l.foldr (fun i acc ↦
      (List.finRange m).foldr (fun j acc' ↦ vertexROp c i j (u a i - v a j) ∘ₗ acc')
        LinearMap.id ∘ₗ acc) LinearMap.id) := by
    induction l with
    | nil => simpa using (continuous_const : Continuous fun _ : α ↦ latticeMat LinearMap.id)
    | cons i tl ih =>
      refine ((hRow i (List.finRange m)).matrix_mul ih).congr fun a ↦ ?_
      dsimp only [latticeMat]
      rw [List.foldr_cons, LinearMap.toMatrix_comp (latticeBasis n m) (latticeBasis n m)]
  refine ((hFT.matrix_mul (hBulk (List.finRange n))).matrix_trace).congr fun a ↦ ?_
  rw [partitionFn_eq_trace_fullTwistOp, LinearMap.trace_eq_matrix_trace ℂ (latticeBasis n m),
    bulkTransferOp_def]; dsimp only [latticeMat]
  rw [← LinearMap.toMatrix_comp (latticeBasis n m) (latticeBasis n m)]

/-- Continuity of `partitionFn c p.1 p.2 B Chat` in the spectral parameters `(ū, v̄)`. -/
theorem continuous_partitionFn (c : ℂ) (n m : ℕ) (B Chat : Matrix (Fin 2) (Fin 2) ℂ) :
    Continuous fun p : (Fin n → ℂ) × (Fin m → ℂ) ↦ partitionFn c p.1 p.2 B Chat :=
  continuous_partitionFn_of c n m (fun i ↦ (continuous_apply i).comp continuous_fst)
    (fun j ↦ (continuous_apply j).comp continuous_snd)
    (fun _ _ ↦ continuous_const) (fun _ _ ↦ continuous_const)

private lemma continuousAt_phiBeta_sub {c : ℂ} (β : ℂ) {n m : ℕ} (i : Fin n) (j : Fin m)
    {u : Fin n → ℂ} {v : Fin m → ℂ} (huv : u i ≠ v j) (huvc : u i - v j + c ≠ 0) :
    ContinuousAt (fun p : (Fin n → ℂ) × (Fin m → ℂ) ↦ phiBeta c β (p.1 i - p.2 j)) (u, v) := by
  have hsub : ContinuousAt (fun p : (Fin n → ℂ) × (Fin m → ℂ) ↦ p.1 i - p.2 j) (u, v) :=
    (((continuous_apply i).comp continuous_fst).sub
      ((continuous_apply j).comp continuous_snd)).continuousAt
  exact (((continuousAt_const (y := c)).div hsub (sub_ne_zero.mpr huv)).sub
    ((continuousAt_const (y := β)).mul
      ((continuousAt_const (y := c)).div (hsub.add continuousAt_const) huvc))).congr
    (Filter.Eventually.of_forall fun p ↦ (phiBeta_def c β (p.1 i - p.2 j)).symm)

/-- Continuity of `mixedIzerginFactor c β p.1 p.2` at any `(ū, v̄)` satisfying the injectivity
and cross non-pole conditions `hu`, `hv`, `huv`, `huvc`. -/
theorem continuousAt_mixedIzerginFactor {c : ℂ} (hc : c ≠ 0) (β : ℂ) {n m : ℕ}
    {u : Fin n → ℂ} {v : Fin m → ℂ} (hu : Function.Injective u) (hv : Function.Injective v)
    (huv : ∀ i j, u i ≠ v j) (huvc : ∀ i j, u i - v j + c ≠ 0) :
    ContinuousAt (fun p : (Fin n → ℂ) × (Fin m → ℂ) ↦ mixedIzerginFactor c β p.1 p.2)
      (u, v) := by
  let fa (i : Fin n) : Continuous fun p : (Fin n → ℂ) × (Fin m → ℂ) ↦ p.1 i :=
    (continuous_apply i).comp continuous_fst
  let sa (j : Fin m) : Continuous fun p : (Fin n → ℂ) × (Fin m → ℂ) ↦ p.2 j :=
    (continuous_apply j).comp continuous_snd
  have hH : ContinuousAt (fun p : (Fin n → ℂ) × (Fin m → ℂ) ↦ prodPair (ratH c) p.1 p.2)
      (u, v) := by
    simp_rw [prodPair_apply, ratH_def]; exact continuousAt_finset_prod' Finset.univ _ fun i _ ↦
      continuousAt_finset_prod' Finset.univ _ fun j _ ↦
        ((((fa i).sub (sa j)).add continuous_const).div_const c).continuousAt
  have hG : ContinuousAt (fun p : (Fin n → ℂ) × (Fin m → ℂ) ↦ prodPair (ratG c) p.1 p.2)
      (u, v) := by
    simp_rw [prodPair_apply, ratG_def]; exact continuousAt_finset_prod' Finset.univ _ fun i _ ↦
      continuousAt_finset_prod' Finset.univ _ fun j _ ↦
        continuousAt_const.div ((fa i).sub (sa j)).continuousAt (sub_ne_zero.mpr (huv i j))
  have hD : ContinuousAt (fun p : (Fin n → ℂ) × (Fin m → ℂ) ↦ vdmDelta c p.1) (u, v) := by
    simp_rw [vdmDelta_eq_prod_sub_div]; exact continuousAt_finset_prod' Finset.univ _ fun i _ ↦
      continuousAt_finset_prod' (Finset.Ioi i) _ fun j _ ↦
        (((fa j).sub (fa i)).div_const c).continuousAt
  have hDP : ContinuousAt (fun p : (Fin n → ℂ) × (Fin m → ℂ) ↦ vdmDeltaPrime c p.2) (u, v) := by
    simp_rw [vdmDeltaPrime_eq_prod_sub_div]; exact continuousAt_finset_prod' Finset.univ _ fun i _ ↦
      continuousAt_finset_prod' (Finset.Ioi i) _ fun j _ ↦
        (((sa i).sub (sa j)).div_const c).continuousAt
  have hpref := hH.div ((hG.mul hD).mul hDP) (mul_ne_zero
    (mul_ne_zero (prodPair_ratG_ne_zero' hc huv) (vdmDelta_ne_zero' hc hu))
    (vdmDeltaPrime_ne_zero' hc hv))
  by_cases hnm : n ≤ m
  · refine (hpref.mul (continuousAt_matrix_det' fun i j ↦ ?_)).congr
        (Filter.Eventually.of_forall fun p ↦ (mixedIzerginFactor_eq_le c β hnm p.1 p.2).symm)
    by_cases hi : i.1 < n
    · simp only [mixedIzerginMatLe_apply, hi, ↓reduceDIte]
      exact continuousAt_phiBeta_sub β ⟨i.1, hi⟩ j (huv _ j) (huvc _ j)
    · simp only [mixedIzerginMatLe_apply, hi, ↓reduceDIte, psiPoly_def]
      exact ((((sa j).neg.neg.div_const c)).pow (m - 1 - i.1)).continuousAt
  · have hmn : m ≤ n := Nat.le_of_not_ge hnm
    refine (hpref.mul (continuousAt_matrix_det' fun i j ↦ ?_)).congr
        (Filter.Eventually.of_forall fun p ↦ (mixedIzerginFactor_eq_ge c β hmn p.1 p.2).symm)
    by_cases hj : j.1 < m
    · simp only [mixedIzerginMatGe_apply, hj, ↓reduceDIte]
      exact continuousAt_phiBeta_sub β i ⟨j.1, hj⟩ (huv i _) (huvc i _)
    · simp only [mixedIzerginMatGe_apply, hj, ↓reduceDIte, psiPoly_def]
      exact ((((fa i).neg.div_const c)).pow (n - 1 - j.1)).continuousAt

private lemma continuous_mixedIzerginFactor_beta (c : ℂ) {n m : ℕ} (u : Fin n → ℂ)
    (v : Fin m → ℂ) : Continuous fun β' : ℂ ↦ mixedIzerginFactor c β' u v := by
  by_cases hnm : n ≤ m
  · refine (continuous_const.mul (Continuous.matrix_det (continuous_matrix fun i j ↦ ?_))).congr
      fun β' ↦ (mixedIzerginFactor_eq_le c β' hnm u v).symm
    by_cases hi : i.1 < n
    · simp only [mixedIzerginMatLe_apply, hi, ↓reduceDIte, phiBeta_def]
      exact continuous_const.sub (continuous_id.mul continuous_const)
    · simp only [mixedIzerginMatLe_apply, hi, ↓reduceDIte]; exact continuous_const
  · have hmn : m ≤ n := Nat.le_of_not_ge hnm
    refine (continuous_const.mul (Continuous.matrix_det (continuous_matrix fun i j ↦ ?_))).congr
      fun β' ↦ (mixedIzerginFactor_eq_ge c β' hmn u v).symm
    by_cases hj : j.1 < m
    · simp only [mixedIzerginMatGe_apply, hj, ↓reduceDIte, phiBeta_def]
      exact continuous_const.sub (continuous_id.mul continuous_const)
    · simp only [mixedIzerginMatGe_apply, hj, ↓reduceDIte]; exact continuous_const

private lemma partitionFn_rankOneTwist_eq_newformulaZ_beta {c : ℂ} (hc : c ≠ 0) {n m : ℕ}
    (e w s nVec : SpinSpace) {u : Fin n → ℂ} {v : Fin m → ℂ}
    (hBC : (rankOneTwist e w * rankOneTwist s nVec).trace ≠ 0)
    (hbeta : twistBeta (rankOneTwist e w) (rankOneTwist s nVec) ≠ 1)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (huv : ∀ i j, u i ≠ v j) (huvc : ∀ i j, u i - v j + c ≠ 0) :
    partitionFn c u v (rankOneTwist e w) (rankOneTwist s nVec) =
      rankOnePrefactor n m (rankOneTwist e w) (rankOneTwist s nVec) *
        mixedIzerginFactor c (twistBeta (rankOneTwist e w) (rankOneTwist s nVec)) u v := by
  let B := rankOneTwist e w; let Chat := rankOneTwist s nVec; let β := twistBeta B Chat
  let du : Fin n → ℂ := fun i ↦ i.1; let dv : Fin m → ℂ := fun j ↦ (n + j.1 : ℕ)
  let u_t (t : ℝ) (i : Fin n) := u i + (t : ℂ) * du i
  let v_t (t : ℝ) (j : Fin m) := v j + (t : ℂ) * dv j
  have hpi : ∀ {N : ℕ} (a b : Fin N → ℂ), Continuous fun t : ℝ ↦
      fun i ↦ a i + (t : ℂ) * b i := fun _ _ ↦ continuous_pi fun _ ↦
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hp_cont : Continuous fun t : ℝ ↦ (u_t t, v_t t) := (hpi _ _).prodMk (hpi _ _)
  have hu0 : u_t 0 = u := funext fun i ↦ by simp [u_t]
  have hv0 : v_t 0 = v := funext fun j ↦ by simp [v_t]
  have hLHS := tendsto_nhdsGT_zero'
    ((continuous_partitionFn c n m B Chat).comp hp_cont).continuousAt
    (show partitionFn c (u_t 0) (v_t 0) B Chat = partitionFn c u v B Chat by rw [hu0, hv0])
  have hm : ContinuousAt (fun t : ℝ ↦ mixedIzerginFactor c β (u_t t) (v_t t)) 0 :=
    (continuousAt_mixedIzerginFactor hc β hu hv huv huvc).comp_of_eq
      hp_cont.continuousAt (Prod.ext hu0 hv0)
  have hRHS := tendsto_nhdsGT_zero'
    ((continuousAt_const (y := rankOnePrefactor n m B Chat)).mul hm)
    (show rankOnePrefactor n m B Chat * mixedIzerginFactor c β (u_t 0) (v_t 0) =
      rankOnePrefactor n m B Chat * mixedIzerginFactor c β u v by rw [hu0, hv0])
  have h_aff : ∀ {N M : ℕ} (f df : Fin N → ℂ) (g dg : Fin M → ℂ) (d : ℂ),
      (∀ i j, f i - g j + d ≠ 0 ∨ df i - dg j ≠ 0) → ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        ∀ i j, (f i + (t : ℂ) * df i) - (g j + (t : ℂ) * dg j) + d ≠ 0 := fun f df g dg d h ↦
    Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦
      (eventually_add_mul_ne_zero_nhdsGT (h i j)).mono fun _ ht heq ↦
        ht (by linear_combination heq)
  have h_inj : ∀ {N : ℕ} (f df : Fin N → ℂ), Function.Injective df →
      ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), Function.Injective fun i ↦ f i + (t : ℂ) * df i := fun f df hdf ↦
    Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦
      if hij : i = j then Filter.Eventually.of_forall fun _ _ ↦ hij
      else (eventually_add_mul_ne_zero_nhdsGT (a := f i - f j) (b := df i - df j)
        (Or.inr (sub_ne_zero.mpr (hdf.ne hij)))).mono fun _ ht heq ↦
        False.elim (ht (by linear_combination heq))
  have h_uv : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ i j, u_t t i ≠ v_t t j :=
    (h_aff u du v dv 0 fun i j ↦ Or.inl (by simpa using sub_ne_zero.mpr (huv i j))).mono
      fun _ ht i j h ↦ ht i j (by linear_combination h)
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), partitionFn c (u_t t) (v_t t) B Chat =
      rankOnePrefactor n m B Chat * mixedIzerginFactor c β (u_t t) (v_t t) := by
    filter_upwards
      [h_inj u du (fun _ _ h ↦ Fin.ext (Nat.cast_injective h)),
       h_inj v dv (fun _ _ h ↦ Fin.ext (by have := Nat.cast_injective h; omega)), h_uv,
       h_aff u du v dv c (fun i j ↦ Or.inl (huvc i j)),
       h_aff u du u du c (fun i j ↦ if hij : i = j then Or.inl (by subst hij; simpa using hc)
         else Or.inr (sub_ne_zero.mpr (Nat.cast_injective.ne (Fin.val_ne_of_ne hij)))),
       h_aff v dv v dv c (fun k l ↦ if hkl : k = l then Or.inl (by subst hkl; simpa using hc)
         else Or.inr (sub_ne_zero.mpr (Nat.cast_injective.ne (by omega))))] with
      t h1 h2 h3 h4 h5 h6
    exact partitionFn_rankOneTwist_eq_newformulaZ_strict hc e w s nVec hBC hbeta h1 h2 h3 h4 h5 h6
  exact tendsto_nhds_unique hLHS (hRHS.congr' (hev.mono fun _ h ↦ h.symm))

/-- Proposition 1.3: the mixed Cauchy–Vandermonde
determinant formula for the partition function with rank-one boundary twists `B = |e⟩⟨w|` and
`Ĉ = |s⟩⟨n|`, valid for arbitrary `(n, m)` and arbitrary `β` (including `β = 1` and self-poles
`u_i - u_j + c = 0`, `v_k - v_l + c = 0`). -/
theorem partitionFn_rankOneTwist_eq_newformulaZ {c : ℂ} (hc : c ≠ 0) {n m : ℕ}
    (e w s nVec : SpinSpace) {u : Fin n → ℂ} {v : Fin m → ℂ}
    (hBC : (rankOneTwist e w * rankOneTwist s nVec).trace ≠ 0)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (huv : ∀ i j, u i ≠ v j) (huvc : ∀ i j, u i - v j + c ≠ 0) :
    partitionFn c u v (rankOneTwist e w) (rankOneTwist s nVec) =
      rankOnePrefactor n m (rankOneTwist e w) (rankOneTwist s nVec) *
        mixedIzerginFactor c (twistBeta (rankOneTwist e w) (rankOneTwist s nVec)) u v := by
  by_cases hbeta : twistBeta (rankOneTwist e w) (rankOneTwist s nVec) ≠ 1
  · exact partitionFn_rankOneTwist_eq_newformulaZ_beta hc e w s nVec hBC hbeta hu hv huv huvc
  · have hsp : spinPair nVec e ≠ 0 ∧ spinPair w s ≠ 0 := by
      rw [trace_rankOneTwist_mul] at hBC; exact mul_ne_zero_iff.mp hBC
    let w_t (t : ℝ) := w + (t : ℂ) • nVec; let n_t (t : ℝ) := nVec + (t : ℂ) • w
    let B_t (t : ℝ) := rankOneTwist e (w_t t); let C_t (t : ℝ) := rankOneTwist s (n_t t)
    have hca : ∀ a b d : ℂ, Continuous fun t : ℝ ↦ a * (b + (t : ℂ) * d) := fun _ _ _ ↦
      continuous_const.mul (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
    have hB_cont : Continuous B_t := continuous_matrix fun i j ↦ hca (e i) (w j) (nVec j)
    have hC_cont : Continuous C_t := continuous_matrix fun i j ↦ hca (s i) (nVec j) (w j)
    have hB0 : B_t 0 = rankOneTwist e w := by ext a b; simp [B_t, w_t]
    have hC0 : C_t 0 = rankOneTwist s nVec := by ext a b; simp [C_t, n_t]
    have hc_fn : Continuous fun t : ℝ ↦ partitionFn c u v (B_t t) (C_t t) :=
      continuous_partitionFn_of c n m (fun _ ↦ continuous_const) (fun _ ↦ continuous_const)
        (fun a b ↦ hca (e a) (w b) (nVec b)) (fun a b ↦ hca (s a) (nVec b) (w b))
    have hLHS := tendsto_nhdsGT_zero' hc_fn.continuousAt (by rw [hB0, hC0])
    have htrB := hB_cont.matrix_trace; have htrC := hC_cont.matrix_trace
    have htrBC := (hB_cont.mul hC_cont).matrix_trace
    have hbeta_cont : ContinuousAt (fun t ↦ twistBeta (B_t t) (C_t t)) 0 := by
      simp_rw [twistBeta_def]; exact continuousAt_const.sub
        ((htrB.mul htrC).continuousAt.div htrBC.continuousAt (by rw [hB0, hC0]; exact hBC))
    have hpref_cont : Continuous fun t ↦ rankOnePrefactor n m (B_t t) (C_t t) := by
      simp_rw [rankOnePrefactor_apply]; by_cases hnm : n ≤ m <;> simp only [hnm, ↓reduceIte]
      · exact (htrBC.pow _).mul (htrC.pow _)
      · exact (htrBC.pow _).mul (htrB.pow _)
    have hm := (continuous_mixedIzerginFactor_beta c u v).continuousAt.comp hbeta_cont
    have hRHS : Filter.Tendsto (fun t : ℝ ↦ rankOnePrefactor n m (B_t t) (C_t t) *
        mixedIzerginFactor c (twistBeta (B_t t) (C_t t)) u v) (𝓝[>] (0 : ℝ))
        (𝓝 (rankOnePrefactor n m (rankOneTwist e w) (rankOneTwist s nVec) *
          mixedIzerginFactor c (twistBeta (rankOneTwist e w) (rankOneTwist s nVec)) u v)) :=
      tendsto_nhdsGT_zero' (hpref_cont.continuousAt.mul hm) (by rw [hB0, hC0])
    have hsp_ev : ∀ {x y z : SpinSpace}, (spinPair x z ≠ 0 ∨ spinPair y z ≠ 0) →
        ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), spinPair (x + (t : ℂ) • y) z ≠ 0 := fun {x y z} h ↦
      (eventually_add_mul_ne_zero_nhdsGT h).mono fun _ ht heq ↦ ht (by
        simp only [spinPair_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at heq ⊢
        linear_combination heq)
    have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), partitionFn c u v (B_t t) (C_t t) =
        rankOnePrefactor n m (B_t t) (C_t t) *
          mixedIzerginFactor c (twistBeta (B_t t) (C_t t)) u v := by
      filter_upwards [hsp_ev (Or.inl hsp.1), hsp_ev (Or.inl hsp.2),
        hsp_ev (Or.inr hsp.1), hsp_ev (Or.inr hsp.2)] with t h1 h2 h3 h4
      have hBC_t : (B_t t * C_t t).trace ≠ 0 := by
        dsimp only [B_t, C_t]; rw [trace_rankOneTwist_mul]; exact mul_ne_zero h1 h2
      have hbeta_t : twistBeta (B_t t) (C_t t) ≠ 1 := fun hb ↦ by
        have hmul := one_sub_twistBeta_mul_trace hBC_t; rw [hb, sub_self, zero_mul] at hmul
        dsimp only [B_t, C_t] at hmul; rw [trace_rankOneTwist, trace_rankOneTwist] at hmul
        exact mul_ne_zero h3 h4 hmul.symm
      exact partitionFn_rankOneTwist_eq_newformulaZ_beta hc e (w_t t) s (n_t t) hBC_t hbeta_t
        hu hv huv huvc
    exact tendsto_nhds_unique hLHS (hRHS.congr' (hev.mono fun _ h ↦ h.symm))

/-- Fraction-prefactor form of Proposition 1.3 when
`twistBeta B Chat ≠ 1`. -/
theorem partitionFn_rankOneTwist_eq_newformulaZ_div {c : ℂ} (hc : c ≠ 0) {n m : ℕ}
    (e w s nVec : SpinSpace) {u : Fin n → ℂ} {v : Fin m → ℂ}
    (hBC : (rankOneTwist e w * rankOneTwist s nVec).trace ≠ 0)
    (hbeta : twistBeta (rankOneTwist e w) (rankOneTwist s nVec) ≠ 1)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (huv : ∀ i j, u i ≠ v j) (huvc : ∀ i j, u i - v j + c ≠ 0) :
    partitionFn c u v (rankOneTwist e w) (rankOneTwist s nVec) =
      (rankOneTwist e w).trace ^ n * (rankOneTwist s nVec).trace ^ m /
        (1 - twistBeta (rankOneTwist e w) (rankOneTwist s nVec)) ^ min n m *
        mixedIzerginFactor c (twistBeta (rankOneTwist e w) (rankOneTwist s nVec)) u v := by
  rw [partitionFn_rankOneTwist_eq_newformulaZ hc e w s nVec hBC hu hv huv huvc,
    rankOnePrefactor_eq_div_one_sub_twistBeta n m hBC hbeta]

/-! ### Section 3: General rectangular `K₁ = K₂`, `K₂`, `K₃`, and DWBC specialization -/

private lemma tendsto_inv_cobounded_zero' :
    Filter.Tendsto (fun z : ℂ ↦ z⁻¹) (Bornology.cobounded ℂ) (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr
    ((tendsto_inv_atTop_zero.comp (tendsto_norm_cobounded_atTop (E := ℂ))).congr
      fun z ↦ (norm_inv z).symm)

private lemma tendsto_linear_frac_cobounded (a b d e : ℂ) (hd : d ≠ 0) :
    Filter.Tendsto (fun z : ℂ ↦ (a * z + b) / (d * z + e))
      (Bornology.cobounded ℂ) (𝓝 (a / d)) := by
  have h1 : Filter.Tendsto (fun z : ℂ ↦ (a + b * z⁻¹) / (d + e * z⁻¹))
      (Bornology.cobounded ℂ) (𝓝 ((a + b * 0) / (d + e * 0))) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_cobounded_zero')).div
      (tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_cobounded_zero')) (by simpa)
  rw [mul_zero, add_zero, mul_zero, add_zero] at h1; refine h1.congr' ?_
  filter_upwards [eventually_cobounded_ne' 0, eventually_cobounded_ne' (-(e / d))] with z hz hzd
  have hden : d * z + e ≠ 0 := fun h ↦ hzd (by
    calc z = (d * z) / d := by field_simp [hd]
    _ = -(e / d) := by rw [eq_neg_of_add_eq_zero_left h]; ring)
  field_simp [hz, hden]

private lemma tendsto_ratF_left_cobounded (c a : ℂ) :
    Filter.Tendsto (fun z : ℂ ↦ ratF c a z) (Bornology.cobounded ℂ) (𝓝 1) := by
  simpa only [div_self (by norm_num : (-1 : ℂ) ≠ 0)] using
    (tendsto_linear_frac_cobounded (-1) (a + c) (-1) a (by norm_num)).congr
      fun _ ↦ by rw [ratF_def]; ring

private lemma tendsto_ratF_right_cobounded (c a : ℂ) :
    Filter.Tendsto (fun z : ℂ ↦ ratF c z a) (Bornology.cobounded ℂ) (𝓝 1) := by
  simpa only [div_one] using (tendsto_linear_frac_cobounded 1 (c - a) 1 (-a) one_ne_zero).congr
    fun _ ↦ by rw [ratF_def]; ring

/-- Rectangular coincidence `K₁ = K₂` when `n ≤ m` (valid for all `β : ℂ`, including `β = 1`). -/
theorem modIzerginK1_eq_modIzerginK2_of_le {c : ℂ} (hc : c ≠ 0) (β : ℂ) {n m : ℕ}
    (hnm : n ≤ m) {u : Fin n → ℂ} {v : Fin m → ℂ} (hu : Function.Injective u)
    (hv : Function.Injective v) (huv : ∀ i j, u i ≠ v j) (huvc : ∀ i j, u i - v j + c ≠ 0)
    (huuc : ∀ i j, u i - u j + c ≠ 0) (hvvc : ∀ k l, v k - v l + c ≠ 0) :
    modIzerginK1 c β u v = modIzerginK2 c β u v := by
  have hne : ∀ β' : ℂ, β' ≠ 1 → modIzerginK1 c β' u v = modIzerginK2 c β' u v :=
    fun β' hbeta' ↦ by
      let e : SpinSpace := ![1, 1]; let w : SpinSpace := ![1, -β']
      let s : SpinSpace := ![1, 0]; let nVec : SpinSpace := ![1, 0]
      let B := rankOneTwist e w; let Chat := rankOneTwist s nVec
      have htrB : B.trace = 1 - β' := by
        simp [B, trace_rankOneTwist, spinPair_apply, e, w]; ring
      have htrC : Chat.trace = 1 := by simp [Chat, trace_rankOneTwist, spinPair_apply, s, nVec]
      have htrBC : (B * Chat).trace = 1 := by
        simp [B, Chat, trace_rankOneTwist_mul, spinPair_apply, e, w, s, nVec]
      have htw : twistBeta B Chat = β' := by rw [twistBeta_def, htrB, htrC, htrBC]; ring
      have hZ := (partitionFn_rankOneTwist_eq_K1 hc e w s nVec (by rw [htrBC]; exact one_ne_zero)
          (by rw [htw]; exact hbeta') hv huv hvvc).symm.trans
        (partitionFn_rankOneTwist_eq_newformulaZ hc e w s nVec
          (by rw [htrBC]; exact one_ne_zero) hu hv huv huvc)
      rw [rankOnePrefactor_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hnm h), htrB, htrC, htrBC,
        htw, mixedIzerginFactor_eq_inv_prodPair_mul_det_modIzerginK2Mat hc β' hnm hu hv huv huvc
          huuc] at hZ
      simp only [one_pow, mul_one, one_mul] at hZ
      have h1b := sub_ne_zero.mpr hbeta'.symm; have hpp := prodPair_ratG_ne_zero' hc huv
      have hpow : (1 - β') ^ m = (1 - β') ^ n * (1 - β') ^ (m - n) := by
        rw [← pow_add, Nat.add_sub_of_le hnm]
      rw [modIzerginK2_apply, ← Int.ofNat_sub hnm, zpow_natCast]
      have hmul := congrArg (((1 - β') ^ (m - n) * prodPair (ratG c) u v) * ·) hZ
      rw [hpow] at hmul; convert hmul using 1 <;> field_simp [h1b, hpp]
  by_cases hbeta : β ≠ 1
  · exact hne β hbeta
  · rw [not_not.mp hbeta]
    have hK1_cont : Continuous fun β' : ℂ ↦ modIzerginK1 c β' u v := by
      simp_rw [modIzerginK1_apply]; refine Continuous.matrix_det (continuous_matrix fun k l ↦ ?_)
      simp only [modIzerginK1Mat_apply]; split_ifs
      · exact (continuous_id (X := ℂ)).neg.add continuous_const
      · exact continuous_const
    have hK2_cont : Continuous fun β' : ℂ ↦ modIzerginK2 c β' u v := by
      have hdet : Continuous fun β' : ℂ ↦ (modIzerginK2Mat c β' u v).det :=
        Continuous.matrix_det (continuous_matrix fun _ _ ↦ by
          simp only [modIzerginK2Mat_apply]
          exact continuous_const.sub (continuous_id.mul continuous_const))
      exact (((continuous_const (y := (1 : ℂ))).sub (continuous_id (X := ℂ))).pow (m - n) |>.mul
        hdet).congr fun β' ↦ by simp [modIzerginK2_apply, ← Int.ofNat_sub hnm, zpow_natCast]
    have ht_lim : ∀ f : ℂ → ℂ, Continuous f → Filter.Tendsto (fun t : ℝ ↦ f (1 + (t : ℂ)))
        (𝓝[>] (0 : ℝ)) (𝓝 (f 1)) := fun f hf ↦ tendsto_nhdsGT_zero'
      (hf.comp ((continuous_const (y := (1 : ℂ))).add
        Complex.continuous_ofReal)).continuousAt (by simp)
    exact tendsto_nhds_unique (ht_lim _ hK1_cont) ((ht_lim _ hK2_cont).congr'
      ((eventually_nhdsWithin_of_forall fun _ ht ↦
        hne _ (by simp [Complex.ofReal_ne_zero.mpr (ne_of_gt ht)])).mono fun _ h ↦ h.symm))

private lemma tendsto_modIzerginK1_snoc {c : ℂ} (hc : c ≠ 0) (β : ℂ) {n m' : ℕ}
    (u : Fin n → ℂ) (v : Fin m' → ℂ) :
    Filter.Tendsto (fun z : ℂ ↦ modIzerginK1 c β u (Fin.snoc v z))
      (Bornology.cobounded ℂ) (𝓝 (modIzerginK1 c β u v * (1 - β))) := by
  let τ : Fin m' ⊕ Fin 1 ≃ Fin (m' + 1) := finSumFinEquiv
  let M (z : ℂ) := (modIzerginK1Mat c β u (Fin.snoc v z)).submatrix τ τ
  let B : Matrix (Fin m' ⊕ Fin 1) (Fin m' ⊕ Fin 1) ℂ :=
    Matrix.fromBlocks (modIzerginK1Mat c β u v) 0 0 (Matrix.of fun _ _ : Fin 1 ↦ 1 - β)
  have hτ_inl (j : Fin m') : τ (Sum.inl j) = j.castSucc := rfl
  have hτ_inr (a : Fin 1) : τ (Sum.inr a) = Fin.last m' := by fin_cases a; ext; simp [τ]
  have hOm_cast (j : Fin m') (z : ℂ) : prodOmitRight (ratF c) (v j) (Fin.snoc v z) j.castSucc =
      ratF c (v j) z * prodOmitRight (ratF c) (v j) v j := by
    rw [prodOmitRight_apply, ← Finset.mul_prod_erase _ _
      (Finset.mem_erase.mpr ⟨(Fin.castSucc_ne_last j).symm, Finset.mem_univ _⟩),
      Fin.snoc_last, prodOmitRight_apply]; congr 1
    have himg : ((Finset.univ : Finset (Fin m')).erase j).map Fin.castSuccEmb =
        ((Finset.univ : Finset (Fin (m' + 1))).erase j.castSucc).erase (Fin.last m') := by
      ext q; simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, Fin.castSuccEmb_apply]
      refine ⟨by rintro ⟨r, hr, rfl⟩; exact ⟨Fin.castSucc_ne_last r,
        fun h ↦ hr.1 (Fin.castSucc_injective _ h), trivial⟩, fun ⟨hqL, hqj, _⟩ ↦ ?_⟩
      obtain ⟨r, rfl⟩ := Fin.exists_castSucc_eq.mpr hqL
      exact ⟨r, ⟨fun h ↦ hqj (congrArg Fin.castSucc h), trivial⟩, rfl⟩
    rw [← himg, Finset.prod_map]; exact Finset.prod_congr rfl fun _ _ ↦ by simp
  have hOm_last (z : ℂ) :
      prodOmitRight (ratF c) z (Fin.snoc v z) (Fin.last m') = ∏ q : Fin m', ratF c z (v q) := by
    rw [prodOmitRight_eq_prod_succAbove]; exact Finset.prod_congr rfl fun _ _ ↦ by simp
  have hL_ten : Filter.Tendsto (fun z : ℂ ↦ prodLeft (ratF c) u z)
      (Bornology.cobounded ℂ) (𝓝 1) := by
    simp_rw [prodLeft_apply]; simpa using tendsto_finset_prod' Finset.univ
      (fun i z ↦ ratF c (u i) z) (fun _ ↦ 1) fun i _ ↦ tendsto_ratF_left_cobounded c (u i)
  have hO_ten : Filter.Tendsto (fun z : ℂ ↦ ∏ r : Fin m', ratF c z (v r))
      (Bornology.cobounded ℂ) (𝓝 1) := by
    simpa using tendsto_finset_prod' Finset.univ (fun r z ↦ ratF c z (v r)) (fun _ ↦ 1)
      fun r _ ↦ tendsto_ratF_right_cobounded c (v r)
  have hH_L (a : ℂ) : Filter.Tendsto (fun z ↦ (ratH c a z)⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := by
    simpa only [zero_div] using (tendsto_linear_frac_cobounded 0 c (-1) (a + c)
      (by norm_num)).congr fun _ ↦ by rw [ratH_def, inv_div]; ring
  have hH_R (a : ℂ) : Filter.Tendsto (fun z ↦ (ratH c z a)⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := by
    simpa only [zero_div] using (tendsto_linear_frac_cobounded 0 c 1 (c - a)
      one_ne_zero).congr fun _ ↦ by rw [ratH_def, inv_div]; ring
  have hten : ∀ a b : Fin m' ⊕ Fin 1,
      Filter.Tendsto (fun z ↦ M z a b) (Bornology.cobounded ℂ) (𝓝 (B a b)) := by
    rintro (j | a) (q | b)
    · simp only [M, Matrix.submatrix_apply, hτ_inl, modIzerginK1Mat_apply, Fin.snoc_castSucc,
        Fin.castSucc_inj, hOm_cast, B, Matrix.fromBlocks_apply₁₁]
      simpa only [one_mul] using tendsto_const_nhds.add ((tendsto_const_nhds.mul
        ((tendsto_ratF_left_cobounded c (v j)).mul tendsto_const_nhds)).div_const _)
    · simp only [M, Matrix.submatrix_apply, hτ_inl, hτ_inr, modIzerginK1Mat_apply, Fin.snoc_last,
        Fin.snoc_castSucc, Fin.castSucc_ne_last, ↓reduceIte, zero_add, hOm_cast, B,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, div_eq_mul_inv]
      simpa only [mul_zero] using ((tendsto_const_nhds (x := prodLeft (ratF c) u (v j))).mul
        ((tendsto_ratF_left_cobounded c (v j)).mul
          (tendsto_const_nhds (x := prodOmitRight (ratF c) (v j) v j)))).mul (hH_L (v j))
    · simp only [M, Matrix.submatrix_apply, hτ_inl, hτ_inr, modIzerginK1Mat_apply, Fin.snoc_last,
        Fin.snoc_castSucc, (Fin.castSucc_ne_last q).symm, ↓reduceIte, zero_add, hOm_last, B,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, div_eq_mul_inv]
      simpa only [mul_zero] using (hL_ten.mul hO_ten).mul (hH_R (v q))
    · fin_cases a; fin_cases b
      simp only [M, Matrix.submatrix_apply, hτ_inr, modIzerginK1Mat_apply, Fin.snoc_last,
        ↓reduceIte, hOm_last, ratH_self hc, div_one, B, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply]
      simpa only [mul_one, show -β + 1 = 1 - β by ring] using
        (tendsto_const_nhds (x := -β)).add (hL_ten.mul hO_ten)
  have hB_det : B.det = modIzerginK1 c β u v * (1 - β) := by
    rw [Matrix.det_fromBlocks_zero₂₁, modIzerginK1_apply, Matrix.det_fin_one]; rfl
  simpa only [modIzerginK1_apply, ← Matrix.det_submatrix_equiv_self τ, hB_det] using
    tendsto_matrix_det' hten

private lemma tendsto_modIzerginK2_snoc (c : ℂ) {β : ℂ} (hbeta : β ≠ 1) {n m' : ℕ}
    (u : Fin n → ℂ) (v : Fin m' → ℂ) :
    Filter.Tendsto (fun z : ℂ ↦ modIzerginK2 c β u (Fin.snoc v z))
      (Bornology.cobounded ℂ) (𝓝 ((1 - β) * modIzerginK2 c β u v)) := by
  have hmat : Filter.Tendsto (fun z : ℂ ↦ (modIzerginK2Mat c β u (Fin.snoc v z)).det)
      (Bornology.cobounded ℂ) (𝓝 (modIzerginK2Mat c β u v).det) :=
    tendsto_matrix_det' fun k l ↦ by
      simp only [modIzerginK2Mat_apply]; split_ifs with hkl
      · subst hkl; simp only [prodRight_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
          Fin.snoc_last]
        simpa only [mul_one] using
          (tendsto_const_nhds.mul (tendsto_ratF_left_cobounded c (u k))).sub tendsto_const_nhds
      · exact tendsto_const_nhds
  have hzpow : (1 - β) ^ (((m' + 1 : ℕ) : ℤ) - (n : ℤ)) =
      (1 - β) * (1 - β) ^ ((m' : ℤ) - (n : ℤ)) := by
    rw [show (((m' + 1 : ℕ) : ℤ) - (n : ℤ)) = 1 + ((m' : ℤ) - (n : ℤ)) by omega,
      zpow_add₀ (sub_ne_zero.mpr hbeta.symm), zpow_one]
  refine ((tendsto_const_nhds (x := (1 - β) ^ (((m' + 1 : ℕ) : ℤ) - (n : ℤ))).mul hmat).congr'
    (Filter.Eventually.of_forall fun z ↦ (modIzerginK2_apply c β u (Fin.snoc v z)).symm)).trans_eq
      (by rw [modIzerginK2_apply, hzpow, mul_assoc])

private lemma injective_snoc {n : ℕ} {a : Fin n → ℂ} {z : ℂ} (ha : Function.Injective a)
    (hz : ∀ i, z ≠ a i) : Function.Injective (Fin.snoc a z) := fun x y h ↦ by
  revert h; refine Fin.lastCases ?_ (fun _ ↦ ?_) x <;> refine Fin.lastCases ?_ (fun _ ↦ ?_) y
  · exact fun _ ↦ rfl
  · simp only [Fin.snoc_last, Fin.snoc_castSucc]; exact fun h ↦ (hz _ h).elim
  · simp only [Fin.snoc_last, Fin.snoc_castSucc]; exact fun h ↦ (hz _ h.symm).elim
  · simp only [Fin.snoc_castSucc]; exact fun h ↦ congrArg Fin.castSucc (ha h)

/-- Rectangular coincidence `K₁ = K₂` when `m ≤ n` and `β ≠ 1`. -/
theorem modIzerginK1_eq_modIzerginK2_of_ge {c : ℂ} (hc : c ≠ 0) {β : ℂ} (hbeta : β ≠ 1)
    {n m : ℕ} (hmn : m ≤ n) {u : Fin n → ℂ} {v : Fin m → ℂ} (hu : Function.Injective u)
    (hv : Function.Injective v) (huv : ∀ i j, u i ≠ v j) (huvc : ∀ i j, u i - v j + c ≠ 0)
    (huuc : ∀ i j, u i - u j + c ≠ 0) (hvvc : ∀ k l, v k - v l + c ≠ 0) :
    modIzerginK1 c β u v = modIzerginK2 c β u v := by
  have hgen : ∀ (d m' : ℕ), m' ≤ n → n - m' = d → ∀ (v' : Fin m' → ℂ),
      Function.Injective v' → (∀ i j, u i ≠ v' j) → (∀ i j, u i - v' j + c ≠ 0) →
      (∀ k l, v' k - v' l + c ≠ 0) → modIzerginK1 c β u v' = modIzerginK2 c β u v' := by
    intro d; induction d with
    | zero =>
      intro m' hm' hsub v' hv' huv' huvc' hvvc'
      have heq : m' = n := by omega
      subst heq; exact modIzerginK1_eq_modIzerginK2 hc β hu hv' huv' huvc' huuc hvvc'
    | succ d ih =>
      intro m' hm' hsub v' hv' huv' huvc' hvvc'
      have hev : ∀ᶠ z : ℂ in Bornology.cobounded ℂ,
          modIzerginK1 c β u (Fin.snoc v' z) = modIzerginK2 c β u (Fin.snoc v' z) := by
        filter_upwards [eventually_cobounded_ne_forall v', eventually_cobounded_ne_forall u,
          eventually_cobounded_ne_forall (fun i ↦ u i + c),
          eventually_cobounded_ne_forall (fun q ↦ v' q + c),
          eventually_cobounded_ne_forall (fun q ↦ v' q - c)] with z hv'z huz huucz hv1 hv2
        refine ih (m' + 1) (by omega) (by omega) (Fin.snoc v' z) (injective_snoc hv' hv'z)
          (fun i ↦ Fin.lastCases (fun h ↦ huz i (by simpa using h.symm))
            (fun j' h ↦ huv' i j' (by simpa using h)))
          (fun i ↦ Fin.lastCases
            (fun h ↦ huucz i (by simp only [Fin.snoc_last] at h; linear_combination -h))
            (fun j' h ↦ huvc' i j' (by simpa using h))) fun k l ↦ ?_
        refine Fin.lastCases ?_ (fun k' ↦ ?_) k <;> refine Fin.lastCases ?_ (fun l' ↦ ?_) l
        · simpa using hc
        · simp only [Fin.snoc_last, Fin.snoc_castSucc]
          exact fun h ↦ hv2 l' (by linear_combination h)
        · simp only [Fin.snoc_last, Fin.snoc_castSucc]
          exact fun h ↦ hv1 k' (by linear_combination -h)
        · simp only [Fin.snoc_castSucc]; exact hvvc' k' l'
      have heq := tendsto_nhds_unique (tendsto_modIzerginK1_snoc hc β u v')
        ((tendsto_modIzerginK2_snoc c hbeta u v').congr' (hev.mono fun _ h ↦ h.symm))
      rw [mul_comm (modIzerginK1 c β u v') (1 - β)] at heq
      exact mul_left_cancel₀ (sub_ne_zero.mpr hbeta.symm) heq
  exact hgen (n - m) m hmn rfl v hv huv huvc hvvc

/-- General rectangular coincidence `K₁ = K₂` (for `n ≤ m` with any `β`, and `m < n` with
`β ≠ 1`). -/
theorem modIzerginK1_eq_modIzerginK2_rect {c : ℂ} (hc : c ≠ 0) (β : ℂ) {n m : ℕ}
    (hbeta : m < n → β ≠ 1) {u : Fin n → ℂ} {v : Fin m → ℂ} (hu : Function.Injective u)
    (hv : Function.Injective v) (huv : ∀ i j, u i ≠ v j) (huvc : ∀ i j, u i - v j + c ≠ 0)
    (huuc : ∀ i j, u i - u j + c ≠ 0) (hvvc : ∀ k l, v k - v l + c ≠ 0) :
    modIzerginK1 c β u v = modIzerginK2 c β u v := by
  by_cases hnm : n ≤ m
  · exact modIzerginK1_eq_modIzerginK2_of_le hc β hnm hu hv huv huvc huuc hvvc
  · exact modIzerginK1_eq_modIzerginK2_of_ge hc (hbeta (Nat.lt_of_not_ge hnm))
      (Nat.le_of_not_ge hnm) hu hv huv huvc huuc hvvc

/-- Proposition 1.1: second modified Izergin determinant form
of the partition function for arbitrary rectangular `(n, m)` whenever `β ≠ 1`. -/
theorem partitionFn_rankOneTwist_eq_K2 {c : ℂ} (hc : c ≠ 0) {n m : ℕ}
    (e w s nVec : SpinSpace) {u : Fin n → ℂ} {v : Fin m → ℂ}
    (hBC : (rankOneTwist e w * rankOneTwist s nVec).trace ≠ 0)
    (hbeta : twistBeta (rankOneTwist e w) (rankOneTwist s nVec) ≠ 1)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (huv : ∀ i j, u i ≠ v j) (huvc : ∀ i j, u i - v j + c ≠ 0)
    (huuc : ∀ i j, u i - u j + c ≠ 0) (hvvc : ∀ k l, v k - v l + c ≠ 0) :
    partitionFn c u v (rankOneTwist e w) (rankOneTwist s nVec) =
      (rankOneTwist e w).trace ^ n * (rankOneTwist s nVec).trace ^ m /
        (1 - twistBeta (rankOneTwist e w) (rankOneTwist s nVec)) ^ m *
        (prodPair (ratG c) u v)⁻¹ *
        modIzerginK2 c (twistBeta (rankOneTwist e w) (rankOneTwist s nVec)) u v := by
  rw [partitionFn_rankOneTwist_eq_K1 hc e w s nVec hBC hbeta hv huv hvvc,
    modIzerginK1_eq_modIzerginK2_rect hc _ (fun _ ↦ hbeta) hu hv huv huvc huuc hvvc]

/-- Singularity-free `K₂` matrix determinant representation when `n ≤ m` (valid for all `β : ℂ`,
including `β = 1`, without assuming `hvvc`). -/
theorem partitionFn_rankOneTwist_eq_det_modIzerginK2Mat {c : ℂ} (hc : c ≠ 0) {n m : ℕ}
    (hnm : n ≤ m) (e w s nVec : SpinSpace) {u : Fin n → ℂ} {v : Fin m → ℂ}
    (hBC : (rankOneTwist e w * rankOneTwist s nVec).trace ≠ 0)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (huv : ∀ i j, u i ≠ v j) (huvc : ∀ i j, u i - v j + c ≠ 0)
    (huuc : ∀ i j, u i - u j + c ≠ 0) :
    partitionFn c u v (rankOneTwist e w) (rankOneTwist s nVec) =
      (rankOneTwist e w * rankOneTwist s nVec).trace ^ n *
        (rankOneTwist s nVec).trace ^ (m - n) * (prodPair (ratG c) u v)⁻¹ *
        (modIzerginK2Mat c (twistBeta (rankOneTwist e w) (rankOneTwist s nVec)) u v).det := by
  rw [partitionFn_rankOneTwist_eq_newformulaZ hc e w s nVec hBC hu hv huv huvc,
    rankOnePrefactor_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hnm h), Nat.min_eq_left hnm,
    mixedIzerginFactor_eq_inv_prodPair_mul_det_modIzerginK2Mat hc _ hnm hu hv huv huvc huuc]; ring

/-- Proposition 1.1, singularity-free square-lattice `K₃` form
(`n = m`, valid for all `β : ℂ`, including `β = 1`, without `huuc` or `hvvc`). -/
theorem partitionFn_rankOneTwist_eq_K3 {c : ℂ} (hc : c ≠ 0) {n : ℕ}
    (e w s nVec : SpinSpace) {u v : Fin n → ℂ}
    (hBC : (rankOneTwist e w * rankOneTwist s nVec).trace ≠ 0)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (huv : ∀ i j, u i ≠ v j) (huvc : ∀ i j, u i - v j + c ≠ 0) :
    partitionFn c u v (rankOneTwist e w) (rankOneTwist s nVec) =
      (rankOneTwist e w * rankOneTwist s nVec).trace ^ n * (prodPair (ratG c) u v)⁻¹ *
        modIzerginK3 c (twistBeta (rankOneTwist e w) (rankOneTwist s nVec)) u v := by
  rw [partitionFn_rankOneTwist_eq_newformulaZ hc e w s nVec hBC hu hv huv huvc,
    rankOnePrefactor_apply, ite_eq_left_iff.mpr (fun h ↦ absurd (le_refl n) h), Nat.min_self,
    Nat.sub_self, pow_zero, mul_one, mixedIzerginFactor_self_eq_inv_prodPair_mul_modIzerginK3]
  ring

/-- Proposition 1.1, fraction-prefactor square-lattice `K₃`
form when `twistBeta B Chat ≠ 1`. -/
theorem partitionFn_rankOneTwist_eq_K3_div {c : ℂ} (hc : c ≠ 0) {n : ℕ}
    (e w s nVec : SpinSpace) {u v : Fin n → ℂ}
    (hBC : (rankOneTwist e w * rankOneTwist s nVec).trace ≠ 0)
    (hbeta : twistBeta (rankOneTwist e w) (rankOneTwist s nVec) ≠ 1)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (huv : ∀ i j, u i ≠ v j) (huvc : ∀ i j, u i - v j + c ≠ 0) :
    partitionFn c u v (rankOneTwist e w) (rankOneTwist s nVec) =
      (rankOneTwist e w).trace ^ n * (rankOneTwist s nVec).trace ^ n /
        (1 - twistBeta (rankOneTwist e w) (rankOneTwist s nVec)) ^ n *
        (prodPair (ratG c) u v)⁻¹ *
        modIzerginK3 c (twistBeta (rankOneTwist e w) (rankOneTwist s nVec)) u v := by
  rw [partitionFn_rankOneTwist_eq_newformulaZ_div hc e w s nVec hBC hbeta hu hv huv huvc,
    Nat.min_self, mixedIzerginFactor_self_eq_inv_prodPair_mul_modIzerginK3]; ring

/-- Traces and boundary twist parameter `β = 1` for domain-wall boundary conditions
`B = |2⟩⟨1|`, `Ĉ = |1⟩⟨2|`. -/
theorem rankOneTwist_dwbc_traces :
    (rankOneTwist ketDown ketUp).trace = 0 ∧
    (rankOneTwist ketUp ketDown).trace = 0 ∧
    (rankOneTwist ketDown ketUp * rankOneTwist ketUp ketDown).trace = 1 ∧
    twistBeta (rankOneTwist ketDown ketUp) (rankOneTwist ketUp ketDown) = 1 := by
  have h1 : (rankOneTwist ketDown ketUp).trace = 0 := by
    rw [trace_rankOneTwist, spinPair_ketUp_ketDown]
  have h2 : (rankOneTwist ketUp ketDown).trace = 0 := by
    rw [trace_rankOneTwist, spinPair_ketDown_ketUp]
  have h3 : (rankOneTwist ketDown ketUp * rankOneTwist ketUp ketDown).trace = 1 := by
    rw [trace_rankOneTwist_mul, spinPair_ketDown_ketDown, spinPair_ketUp_ketUp, one_mul]
  exact ⟨h1, h2, h3, by rw [twistBeta_def, h1, h2, h3]; norm_num⟩

/-- Domain-wall boundary condition (DWBC) specialization on a square `n × n` lattice:
`Z_{nn}(ū | v̄ | |2⟩⟨1| | |1⟩⟨2|) = g(ū, v̄)⁻¹ K_n^{(1)}(ū | v̄)`. -/
theorem partitionFn_dwbc_eq_modIzerginK3 {c : ℂ} (hc : c ≠ 0) {n : ℕ} {u v : Fin n → ℂ}
    (hu : Function.Injective u) (hv : Function.Injective v)
    (huv : ∀ i j, u i ≠ v j) (huvc : ∀ i j, u i - v j + c ≠ 0) :
    partitionFn c u v (rankOneTwist ketDown ketUp) (rankOneTwist ketUp ketDown) =
      (prodPair (ratG c) u v)⁻¹ * modIzerginK3 c 1 u v := by
  obtain ⟨_, _, hBC_val, hbeta_val⟩ := rankOneTwist_dwbc_traces
  rw [partitionFn_rankOneTwist_eq_K3 hc ketDown ketUp ketUp ketDown
    (by rw [hBC_val]; exact one_ne_zero) hu hv huv huvc, hBC_val, hbeta_val, one_pow, one_mul]

/-- Mixed-determinant evaluation of `modIzerginK1` on arbitrary rectangular `(n, m)` lattices. -/
theorem modIzerginK1_eq_prodPair_mul_mixedIzerginFactor_of_rect {c : ℂ} (hc : c ≠ 0) (β : ℂ)
    {n m : ℕ} {u : Fin n → ℂ} {v : Fin m → ℂ}
    (hu : Function.Injective u) (hv : Function.Injective v) (huv : ∀ i j, u i ≠ v j)
    (huvc : ∀ i j, u i - v j + c ≠ 0) (huuc : ∀ i j, u i - u j + c ≠ 0)
    (hvvc : ∀ k l, v k - v l + c ≠ 0) :
    modIzerginK1 c β u v =
      (1 - β) ^ (m - n) * prodPair (ratG c) u v * mixedIzerginFactor c β u v := by
  have hpp := prodPair_ratG_ne_zero' hc huv
  by_cases hnm : n ≤ m
  · have h := pow_one_sub_mul_mixedIzerginFactor_eq_inv_prodPair_mul_modIzerginK2 hc β hnm hu hv
      huv huvc huuc
    rw [modIzerginK1_eq_modIzerginK2_of_le hc β hnm hu hv huv huvc huuc hvvc]
    have hmul := congrArg (prodPair (ratG c) u v * ·) h.symm
    convert hmul using 1 <;> [field_simp [hpp]; ring]
  · have hmn : m ≤ n := Nat.le_of_not_ge hnm
    rw [Nat.sub_eq_zero_of_le hmn, pow_zero, one_mul,
      mixedIzerginFactor_eq_inv_prodPair_mul_modIzerginK1 hc β hmn hu hv huv huvc hvvc,
      ← mul_assoc, mul_inv_cancel₀ hpp, one_mul]

end Papers.arxiv_2509_11797
