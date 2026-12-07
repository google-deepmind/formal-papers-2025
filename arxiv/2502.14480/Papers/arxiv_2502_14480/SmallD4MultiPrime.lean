module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Loukaki, "Groups with 5 nontrivial
   conjugacy classes of non self-normalizing subgroups are solvable", arXiv:2502.14480v2,
   https://arxiv.org/abs/2502.14480v2, DOI: https://doi.org/10.1007/s00025-025-02560-w. Original
   paper copyright (c) 2025 Maria Loukaki, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.LatticeNormalReflection.NonSelfNormalizing
public import PaperLib.GroupTheory.Solvable.DerivedLength

import PaperLib.GroupTheory.LatticeNormalReflection.ClassCountBounds
import PaperLib.GroupTheory.LatticeNormalReflection.DedekindPGroup
import PaperLib.GroupTheory.PGroup.NormalAbelian
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.ZGroup
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic.FinCases
import Papers.arxiv_2502_14480.Basic
import Papers.arxiv_2502_14480.SubgroupOrbitBounds

/-!
# Multi-Prime Commutator Elimination for Solvable Groups in $\mathcal{D}_4$

Rules out nonabelian commutator subgroups `[G, G]` with `2 ≤ (Nat.card [G, G]).primeFactors.card`
when `D(G) = 4` and `G` is finite solvable, under standard Lean axioms.

## Main declarations

- `d4_multi_prime_contradiction`: impossibility of a nonabelian multi-prime commutator subgroup in
  a finite solvable group $G$ with $|\mathcal{D}(G)| = 4$.

## Source correspondence

Multi-prime commutator elimination supporting bullet 4 of Proposition 1
(`main.tex`, line 128).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_14480

open scoped Pointwise

/-! ### 1. Two-by-Two Matrix Conjugate-Power Elimination -/

private lemma two_by_two_charpoly_conj_prime_eq_two {p q r k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hk1 : 1 < k) {A B : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hAq : A ^ q = 1) (hBr : B ^ r = 1) (hBA : B * A = A ^ k * B) (hAne : A ^ k ≠ A) : r = 2 := by
  have _ : Fact p.Prime := ⟨hp⟩
  have hCH (M : Matrix (Fin 2) (Fin 2) (ZMod p)) : M ^ 2 - M.trace • M + M.det • 1 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;>
      ring
  let Binv := B ^ (r - 1)
  have hBi : B * Binv = 1 := by rw [← pow_succ', Nat.sub_add_cancel hr.pos, hBr]
  have hBi' : Binv * B = 1 := by rw [← pow_succ, Nat.sub_add_cancel hr.pos, hBr]
  have hAk : A ^ k = B * A * Binv := by rw [hBA, mul_assoc, hBi, mul_one]
  have htr : (A ^ k).trace = A.trace := by rw [hAk, Matrix.trace_mul_cycle, hBi', one_mul]
  have hdet : (A ^ k).det = A.det := by
    rw [hAk, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hBi]; simp
  let U := A ^ k - A; let V := A ^ k + A - A.trace • 1
  have hUV : U * V = 0 := by
    have hs := congrArg₂ (· - ·) (hCH (A ^ k)) (hCH A); rw [sub_self, htr, hdet] at hs
    rw [← hs]; simp only [U, V, sub_mul, mul_sub, mul_add, mul_smul_comm, smul_sub,
      mul_one, ← sq, (Commute.pow_right (Commute.refl A) k).eq]; abel
  by_cases hU : U.det = 0
  · exfalso; obtain ⟨v, hv0, hvU⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hU; let w := A.mulVec v
    have hw0 : w ≠ 0 := fun hw ↦ hv0 <| by
      rw [← Matrix.one_mulVec v, ← hAq, ← Nat.sub_add_cancel hq.pos, pow_succ,
        ← Matrix.mulVec_mulVec]; simp [w, hw]
    have hqkm1 : ¬ q ∣ k - 1 := fun ⟨m, hm⟩ ↦ hAne <| by
      rw [show k = q * m + 1 by omega, pow_add, pow_mul, hAq, one_pow, one_mul, pow_one]
    have hAw : (A - 1).mulVec w = 0 := by
      obtain ⟨t, ht⟩ := pow_mod_cancel hq hqkm1 hAq
      have hfix : (A ^ (k - 1)).mulVec w = w := by
        dsimp [w]; rw [Matrix.mulVec_mulVec, ← pow_succ, Nat.sub_add_cancel hk1.le]
        exact sub_eq_zero.mp (by simpa [U, Matrix.sub_mulVec] using hvU)
      have hpow (n : ℕ) : ((A ^ (k - 1)) ^ n).mulVec w = w :=
        Nat.rec (by simp) (fun _ ih ↦ by rw [pow_succ, ← Matrix.mulVec_mulVec, hfix, ih]) n
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero, ← ht, pow_mul]; exact hpow t
    have htr_d : A.trace = A.det + 1 := by
      have h : (A - 1).det = A.det - A.trace + 1 := by
        simp [Matrix.det_fin_two, Matrix.trace_fin_two]; ring
      rw [Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw0, hAw⟩] at h; rw [← zero_add A.trace, h]; ring
    let d := A.det; have hCH' : A ^ 2 - (d + 1) • A + d • 1 = 0 := by simpa [d, htr_d] using hCH A
    by_cases hd1 : d = 1
    · let N := A - 1
      have hN2 : N ^ 2 = 0 := by
        rw [show N ^ 2 = A ^ 2 - (d + 1) • A + d • 1 by
          rw [hd1]; simp [N, sq, sub_mul, mul_sub, add_smul, one_smul]; abel, hCH']
      have hpowN (n : ℕ) : A ^ n = 1 + (n : ZMod p) • N := Nat.rec (by simp) (fun _ ih ↦ by
        rw [pow_succ, ih, show A = 1 + N by simp [N]]
        simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, ← sq, hN2, smul_zero,
          add_zero, Nat.cast_succ, add_smul, one_smul]; abel) n
      have hAp : A ^ p = 1 := by rw [hpowN p, ZMod.natCast_self, zero_smul, add_zero]
      obtain ⟨t, ht⟩ :=
        pow_mod_cancel hq (fun h ↦ hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm) hAq
      exact hAne (by rw [show A = 1 by rw [← ht, pow_mul, hAp, one_pow], one_pow])
    · let P := A - d • 1; let Q := A - 1
      have hAP : A * P = P := sub_eq_zero.mp <| by
        rw [show A * P - P = A ^ 2 - (d + 1) • A + d • 1 by
          dsimp [P]; rw [mul_sub, mul_smul_comm, mul_one, sq, add_smul, one_smul]; abel, hCH']
      have hAQ : A * Q = d • Q := sub_eq_zero.mp <| by
        rw [show A * Q - d • Q = A ^ 2 - (d + 1) • A + d • 1 by
          dsimp [Q]; rw [mul_sub, smul_sub, mul_one, sq, add_smul, one_smul]; abel, hCH']
      have hPn (n : ℕ) : A ^ n * P = P :=
        Nat.rec (by simp) (fun _ ih ↦ by rw [pow_succ', mul_assoc, ih, hAP]) n
      have hQn (n : ℕ) : A ^ n * Q = d ^ n • Q := Nat.rec (by simp)
        (fun _ ih ↦ by rw [pow_succ', mul_assoc, ih, mul_smul_comm, hAQ, smul_smul, ← pow_succ]) n
      have hk_eq : (1 - d) • (A ^ k - A) = 0 := by
        rw [show (1 - d) • (A ^ k - A) = (A ^ k - A) * (P - Q) by
          rw [show P - Q = (1 - d) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) by
            dsimp [P, Q]; rw [sub_smul, one_smul]; abel, mul_smul_comm, mul_one],
          sub_mul, mul_sub (A ^ k), mul_sub A, sub_sub_sub_comm, hPn k, hAP, sub_self, zero_sub,
          hQn k, hAQ, show d ^ k = d from by rw [← Matrix.det_pow, hdet], sub_self, neg_zero]
      have hk' := congrArg ((1 - d)⁻¹ • ·) hk_eq
      rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm hd1)), one_smul, smul_zero] at hk'
      exact hAne (sub_eq_zero.mp hk')
  · have hAk_tr : A ^ k = A.trace • 1 - A := eq_sub_of_add_eq (sub_eq_zero.mp
      (((Matrix.isUnit_iff_isUnit_det U).mpr (isUnit_iff_ne_zero.mpr hU)).mul_right_eq_zero.mp hUV))
    have hBAk : B * A ^ k = A * B := by
      calc B * A ^ k = A.trace • B - B * A := by rw [hAk_tr]; simp [mul_sub]
        _ = (A.trace • 1 - A ^ k) * B := by rw [hBA]; simp [sub_mul]
        _ = A * B := by rw [hAk_tr, sub_sub_cancel]
    have hB2 : Commute (B ^ 2) A := by
      rw [Commute, SemiconjBy, sq, mul_assoc, hBA, ← mul_assoc, hBAk, mul_assoc]
    by_contra hr2; obtain ⟨j, hj⟩ := hr.odd_of_ne_two hr2
    have hBA_comm : B * A = A * B :=
      (show B = (B ^ 2) ^ (j + 1) by
        rw [← pow_mul, show 2 * (j + 1) = r + 1 by omega, pow_succ, hBr, one_mul]) ▸
        (hB2.pow_left (j + 1)).eq
    exact hAne (by rw [← mul_one (A ^ k), ← hBi, ← mul_assoc, ← hBA, hBA_comm, mul_assoc, hBi,
      mul_one])

private lemma exists_mat_hom_of_prime_sq_not_isCyclic {K : Type*} [CommGroup K] [Finite K]
    {p : ℕ} (hp : p.Prime) (hKc : Nat.card K = p ^ 2) (hnc : ¬ IsCyclic K) :
    ∃ mat : (K →* K) → Matrix (Fin 2) (Fin 2) (ZMod p), mat (MonoidHom.id K) = 1 ∧
      (∀ ψ₁ ψ₂, mat (ψ₁.comp ψ₂) = mat ψ₁ * mat ψ₂) ∧ Function.Injective mat := by
  have _ : Fact p.Prime := ⟨hp⟩
  let _ : Module (ZMod p) (Additive K) := AddCommGroup.zmodModule fun v ↦
    ((not_isCyclic_iff_exponent_eq_prime hp hKc).mp hnc ▸ Monoid.pow_exponent_eq_one)
      (Additive.toMul v)
  have _ : Finite (Additive K) := Finite.of_equiv K Additive.ofMul
  have hFin : Module.Finite (ZMod p) (Additive K) := Module.Finite.of_finite
  have hFree : Module.Free (ZMod p) (Additive K) := Module.Free.of_divisionRing (ZMod p) _
  have hfin : Module.finrank (ZMod p) (Additive K) = 2 := by
    have h := @Module.natCard_eq_pow_finrank (ZMod p) (Additive K) _ _ _ hFin
    rw [Nat.card_congr Additive.toMul, hKc, Nat.card_zmod] at h
    exact Nat.pow_right_injective hp.one_lt h.symm
  let eAlg := LinearMap.toMatrixAlgEquiv
    (@Module.finBasisOfFinrankEq (ZMod p) (Additive K) _ _ _ hFree _ hFin 2 hfin)
  let toLin (ψ : K →* K) : Additive K →ₗ[ZMod p] Additive K :=
    { toFun := fun v ↦ Additive.ofMul (ψ (Additive.toMul v)), map_add' := ψ.map_mul
      map_smul' := fun c v ↦ by
        obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective c; simp [Nat.cast_smul_eq_nsmul] }
  refine ⟨fun ψ ↦ eAlg (toLin ψ),
    by dsimp only; rw [show toLin (MonoidHom.id K) = 1 from LinearMap.ext fun _ ↦ rfl, map_one],
    fun ψ₁ ψ₂ ↦ by dsimp only; rw [show toLin (ψ₁.comp ψ₂) = toLin ψ₁ * toLin ψ₂ from
      LinearMap.ext fun _ ↦ rfl, map_mul], fun ψ₁ ψ₂ h ↦ MonoidHom.ext fun x ↦ by
        have h1 := DFunLike.congr_fun (eAlg.injective h) (Additive.ofMul x)
        dsimp only [toLin] at h1; exact Additive.ofMul.injective h1⟩

/-! ### 2. Multi-Prime Commutator Elimination -/

private lemma squarefree_commutator_isMulCommutative {G : Type*} [Group G] [Finite G]
    (hsq : Squarefree (Nat.card (_root_.commutator G))) : IsMulCommutative (_root_.commutator G) :=
  let N := _root_.commutator G; have _ := IsZGroup.of_squarefree hsq
  have _ := IsZGroup.isCyclic_commutator N
  isZGroup_quot_commutator_isMulCommutative (le_center_of_isCyclic_map_normal
    (normal_of_characteristic_map (commutator_def N ▸ Subgroup.commutator_characteristic ⊤ ⊤))
    inferInstance) (hsq.squarefree_of_dvd (Subgroup.card_quotient_dvd_card (_root_.commutator N)))

private lemma card_quot {H : Type*} [Group H] (K : Subgroup H) {a b : ℕ}
    (hb : 0 < b) (hK : Nat.card K = b) (hH : Nat.card H = a * b) : Nat.card (H ⧸ K) = a :=
  Nat.eq_of_mul_eq_mul_right hb <| by
    simpa [hK, hH] using (Subgroup.card_eq_card_quotient_mul_card_subgroup K).symm

private lemma p2q_contradiction {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    (hD : Group.nonSelfNormalizingClassCount G = 4)
    (hnonab : ¬ IsMulCommutative (_root_.commutator G))
    (hbot : _root_.commutator G ≠ ⊥) (htop : _root_.commutator G ≠ ⊤)
    (hIn : Group.nonSelfNormalizingClassCountIn (_root_.commutator G) ≤ 3)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hN_card : Nat.card (_root_.commutator G) = p ^ 2 * q) : False := by
  classical
  let N := _root_.commutator G; change Nat.card N = p ^ 2 * q at hN_card
  change Group.nonSelfNormalizingClassCountIn N ≤ 3 at hIn
  have hNn : N.Normal := inferInstance; have _ : Fact p.Prime := ⟨hp⟩
  have _ : Fact q.Prime := ⟨hq⟩
  have hp2q : p ≠ p ^ 2 := by
    simpa using (Nat.pow_right_injective hp.one_lt).ne (by decide : 1 ≠ 2)
  obtain ⟨P⟩ : Nonempty (Sylow p N) := inferInstance
  obtain ⟨Q⟩ : Nonempty (Sylow q N) := inferInstance
  have hPc := sylow_card_pow_mul (a := 2) (b := 1) hp hq hpq (by simpa using hN_card) P
  have hQc : Nat.card (Q : Subgroup N) = q := by
    simpa using sylow_card_pow_mul (a := 1) (b := 2) hq hp hpq.symm
      (by simpa [mul_comm] using hN_card) Q
  let PG := (P : Subgroup N).map N.subtype; let QG := (Q : Subgroup N).map N.subtype
  have hPG_c : Nat.card PG = p ^ 2 := by rw [Subgroup.card_subtype, hPc]
  have hQG_c : Nat.card QG = q := by rw [Subgroup.card_subtype, hQc]
  have hPG_in := mem_nsnIn (Subgroup.map_subtype_le (P : Subgroup N))
    (by rw [hPG_c]; exact one_lt_pow₀ hp.one_lt (by decide))
    (by rw [hPG_c, hN_card]; exact lt_mul_of_one_lt_right (pow_pos hp.pos 2) hq.one_lt)
    (Subgroup.not_isSelfNormalizing_sylow_map_of_normal htop P)
  have hQG_in := mem_nsnIn (Subgroup.map_subtype_le (Q : Subgroup N))
    (by rw [hQG_c]; exact hq.one_lt)
    (by rw [hQG_c, hN_card]; exact lt_mul_of_one_lt_left hq.pos (one_lt_pow₀ hp.one_lt (by decide)))
    (Subgroup.not_isSelfNormalizing_sylow_map_of_normal htop Q)
  obtain ⟨P₁₀, _, hP₁₀_c⟩ := exists_pgroup_sub_card hPG_c (by decide : 1 ≤ 2)
  let P₁ := P₁₀.map PG.subtype
  have hP₁_c : Nat.card P₁ = p := by rw [Subgroup.card_subtype, hP₁₀_c, pow_one]
  have hP₁_lt : P₁ < PG := lt_of_le_of_ne (Subgroup.map_subtype_le _) fun e ↦
    hp2q (hP₁_c.symm.trans (by rw [e, hPG_c]))
  have hP₁_in := mem_nsnIn (hP₁_lt.le.trans (Subgroup.map_subtype_le _))
    (by rw [hP₁_c]; exact hp.one_lt)
    (by rw [hP₁_c, hN_card, sq]
        exact (lt_mul_of_one_lt_right hp.pos hp.one_lt).trans_le (Nat.le_mul_of_pos_right _ hq.pos))
    (Subgroup.not_isSelfNormalizing_iff_lt_normalizer.mpr
      (hP₁_lt.trans_le normalizer_map_subtype_of_normal))
  have h12 : QG ∉ MulAction.orbit (ConjAct G) P₁ := not_orb_card (by rw [hP₁_c, hQG_c]; exact hpq)
  have h13 : PG ∉ MulAction.orbit (ConjAct G) P₁ := not_orb_card (by rw [hP₁_c, hPG_c]; exact hp2q)
  have h23 : PG ∉ MulAction.orbit (ConjAct G) QG := not_orb_card <| fun e ↦
    hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp
      (hq.dvd_of_dvd_pow (by rw [← hQG_c, ← hPG_c, e]))).symm
  have hr := quot_prime_of_three_in_normal hD hbot htop hP₁_in hQG_in hPG_in h12 h13 h23
  let K₀ := _root_.commutator N; let K := K₀.map N.subtype
  have hK₀_bot : K₀ ≠ ⊥ := fun hb ↦ hnonab ((@isMulCommutative_iff N _).mpr fun a b ↦
    mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp (Subgroup.mem_bot.mp (hb ▸ (by
      rw [show K₀ = _root_.commutator N from rfl, commutator_def N]
      exact Subgroup.commutator_mem_commutator (g₁ := a) (g₂ := b) trivial trivial)))))
  have _ : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hbot
  have hK₀_top : K₀ ≠ ⊤ := (Group.IsSolvable.commutator_lt_top_of_nontrivial N).ne
  have hK_norm : K.Normal := normal_of_characteristic_map (by
    change (_root_.commutator N).Characteristic; rw [commutator_def]
    exact Subgroup.commutator_characteristic ⊤ ⊤)
  have hK_lt : K < N := lt_of_le_of_ne (Subgroup.map_subtype_le _) fun e ↦ hK₀_top (eq_top_iff.mpr
    fun x _ ↦ (Subgroup.mem_map_iff_mem N.subtype_injective).mp
      (show (x : G) ∈ K from e.symm ▸ x.2))
  have hK_in : K ∈ Group.nonSelfNormalizingSubgroupsIn N :=
    Group.mem_nonSelfNormalizingSubgroupsIn_iff.mpr
      ⟨fun hb ↦ hK₀_bot (eq_bot_iff.mpr fun x hx ↦ Subgroup.mem_bot.mpr
          (N.subtype_injective (Subgroup.mem_bot.mp (hb ▸ Subgroup.mem_map_of_mem _ hx)))),
        hK_lt, Subgroup.normal_not_isSelfNormalizing_of_ne_top (hK_lt.trans_le le_top).ne⟩
  have hK_cases : Nat.card K = p ∨ Nat.card K = q ∨ Nat.card K = p ^ 2 := by
    by_contra hne; push Not at hne
    exact absurd (le_nsnIn_of_fin ![P₁, QG, PG, K] (fun i ↦ by fin_cases i <;> assumption)
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> dsimp at hij ⊢ <;> (first
        | exact absurd hij (by decide) | exact h12 | exact h13 | exact h23
        | exact not_orb_card (by rw [hP₁_c]; exact Ne.symm hne.1)
        | exact not_orb_card (by rw [hQG_c]; exact Ne.symm hne.2.1)
        | exact not_orb_card (by rw [hPG_c]; exact Ne.symm hne.2.2))) (by omega)
  have hcyc_sqf (hc : IsCyclic K₀) (hs : Squarefree (Nat.card (N ⧸ K₀))) : False := hnonab
    (isZGroup_quot_commutator_isMulCommutative (le_center_of_isCyclic_map_normal hK_norm hc) hs)
  rcases hK_cases with hK_c | hK_c | hK_c
  · have hK₀_c : Nat.card K₀ = p := by rwa [Subgroup.card_subtype] at hK_c
    exact hcyc_sqf (isCyclic_of_prime_card hK₀_c)
      ((card_quot K₀ (a := p * q) hp.pos hK₀_c (by rw [hN_card]; ring)) ▸
        Nat.squarefree_mul_iff.mpr ⟨hp.coprime_iff_not_dvd.mpr
          fun h ↦ hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h), hp.squarefree, hq.squarefree⟩)
  · have hK₀_c : Nat.card K₀ = q := by rwa [Subgroup.card_subtype] at hK_c
    have hKZ := le_center_of_isCyclic_map_normal hK_norm (isCyclic_of_prime_card hK₀_c)
    have hidx : K₀.index = p ^ 2 := Nat.eq_of_mul_eq_mul_right hq.pos <| by
      have hm := K₀.index_mul_card; rw [hK₀_c, hN_card] at hm; linarith
    obtain ⟨H, hcomp⟩ := Subgroup.exists_right_complement'_of_coprime (by
      rw [hK₀_c, hidx]; exact Nat.Coprime.pow_right 2 (hq.coprime_iff_not_dvd.mpr fun h ↦
        hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm))
    have hH_c : Nat.card H = p ^ 2 := Nat.eq_of_mul_eq_mul_left hq.pos <| by
      have hm := hcomp.card_mul_card; rw [hK₀_c, hN_card] at hm; linarith
    have _ := (isCyclic_of_prime_card hK₀_c).isMulCommutative
    have _ := IsPGroup.isMulCommutative_of_card_eq_prime_sq hH_c
    exact absurd (isMulCommutative_of_sup_top_comm hcomp.sup_eq_top
      fun a ha b _ ↦ (Subgroup.mem_center_iff.mp (hKZ ha) b).symm) hnonab
  · have hK₀_c : Nat.card K₀ = p ^ 2 := by rwa [Subgroup.card_subtype] at hK_c
    have hK_nc : ¬ IsCyclic K := fun hcyc ↦ hcyc_sqf (isCyclic_of_surjective _
      (K₀.equivMapOfInjective _ N.subtype_injective).symm.surjective) <| by
      rw [card_quot K₀ (pow_pos hp.pos 2) hK₀_c (by rw [hN_card, mul_comm])]; exact hq.squarefree
    have hK_comm := IsPGroup.isMulCommutative_of_card_eq_prime_sq hK_c
    have hcop : Nat.Coprime (p ^ 2) q := Nat.Coprime.pow_left 2
      (hp.coprime_iff_not_dvd.mpr fun h ↦ hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))
    have hinf_KQ : K₀ ⊓ (Q : Subgroup N) = ⊥ :=
      (Subgroup.disjoint_of_coprime_natCard (by rwa [hK₀_c, hQc])).eq_bot
    have hKQ_top : K₀ ⊔ (Q : Subgroup N) = ⊤ := Subgroup.eq_top_of_card_eq _ <| by
      have hm := Group.card_sup_mul_card_inf_of_normal K₀ (Q : Subgroup N)
      rw [hinf_KQ, Subgroup.card_bot, mul_one, hK₀_c, hQc, ← hN_card] at hm; exact hm
    have hcomm_KQ : (∀ a ∈ K₀, ∀ b ∈ (Q : Subgroup N), Commute a b) → False := fun hc ↦ hnonab <|
      have _ := (isCyclic_of_prime_card hQc).isMulCommutative
      have _ := IsPGroup.isMulCommutative_of_card_eq_prime_sq hK₀_c
      isMulCommutative_of_sup_top_comm hKQ_top hc
    let M := Subgroup.normalizer (QG : Set G); let I := N ⊓ M
    have hsup : M ⊔ N = ⊤ := Sylow.normalizer_sup_eq_top Q
    have hQG_I : QG ≤ I := le_inf (Subgroup.map_subtype_le _) Subgroup.le_normalizer
    have hI_lt_N : I < N := lt_of_le_of_ne inf_le_left fun heq ↦ hcomm_KQ fun a ha b hb ↦ by
      have hQ₀_n : (Q : Subgroup N).Normal := ⟨fun x hx n ↦ (Subgroup.mem_map_iff_mem
        N.subtype_injective).mp ((Subgroup.mem_normalizer_iff.mp ((heq ▸ inf_le_right : N ≤ M)
          n.2) (x : G)).mp (Subgroup.mem_map_of_mem _ hx))⟩
      have hK₁ : a * (b * a⁻¹ * b⁻¹) ∈ K₀ :=
        K₀.mul_mem ha ((inferInstance : K₀.Normal).conj_mem _ (K₀.inv_mem ha) b)
      have hQ₁ : a * b * a⁻¹ * b⁻¹ ∈ (Q : Subgroup N) :=
        (Q : Subgroup N).mul_mem (hQ₀_n.conj_mem b hb a) ((Q : Subgroup N).inv_mem hb)
      exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp (Subgroup.mem_bot.mp <| hinf_KQ ▸
        Subgroup.mem_inf.mpr ⟨by simpa [mul_assoc] using hK₁, by simpa [mul_assoc] using hQ₁⟩))
    have hM_norm_I : M ≤ Subgroup.normalizer (I : Set G) := fun m hm g ↦ by
      simp only [SetLike.mem_coe, Subgroup.mem_inf, I]
      exact ⟨fun ⟨hgN, hgM⟩ ↦ ⟨hNn.conj_mem g hgN m, M.mul_mem (M.mul_mem hm hgM) (M.inv_mem hm)⟩,
        fun ⟨hgN, hgM⟩ ↦ ⟨by simpa [mul_assoc] using hNn.conj_mem _ hgN m⁻¹,
          by simpa [mul_assoc] using M.mul_mem (M.mul_mem (M.inv_mem hm) hgM) hm⟩⟩
    have hI_in : I ∈ Group.nonSelfNormalizingSubgroupsIn N :=
      Group.mem_nonSelfNormalizingSubgroupsIn_iff.mpr
        ⟨(Subgroup.one_lt_card_iff_ne_bot _).mp (lt_of_lt_of_le (hQG_c ▸ hq.one_lt)
          (Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hQG_I))), hI_lt_N,
          Subgroup.not_isSelfNormalizing_iff_lt_normalizer.mpr ((lt_of_le_of_ne inf_le_right
            fun heq ↦ htop (by rwa [sup_of_le_right (heq ▸ inf_le_left)] at hsup)).trans_le
            hM_norm_I)⟩
    have hqdvdI : q ∣ Nat.card I := hQG_c ▸ Subgroup.card_dvd_of_le hQG_I
    have hI_c : Nat.card I = q := by
      by_contra hne
      have hne1 : Nat.card I ≠ Nat.card P₁ := fun e ↦ by
        rw [e, hP₁_c] at hqdvdI; exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqdvdI).symm
      have hne3 : Nat.card I ≠ Nat.card PG := fun e ↦ by
        rw [e, hPG_c] at hqdvdI
        exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqdvdI)).symm
      exact absurd (le_nsnIn_of_fin ![P₁, QG, PG, I] (fun i ↦ by fin_cases i <;> assumption)
        fun i j hij ↦ by fin_cases i <;> fin_cases j <;> dsimp at hij ⊢ <;> (first
          | exact absurd hij (by decide) | exact h12 | exact h13 | exact h23
          | exact not_orb_card hne1.symm | exact not_orb_card (fun e ↦ hne (e.symm.trans hQG_c))
          | exact not_orb_card hne3.symm)) (by omega)
    have hIQG : I = QG := (Subgroup.eq_of_le_of_card_ge hQG_I (by rw [hI_c, hQG_c])).symm
    have hM_c : Nat.card M = Nat.card (G ⧸ N) * q :=
      Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := N)) <| by
        have hm := Group.card_sup_mul_card_inf_of_normal N M
        rw [sup_comm, hsup, Subgroup.card_top, Subgroup.card_eq_card_quotient_mul_card_subgroup N,
          show N ⊓ M = I from rfl, hI_c] at hm; nlinarith
    have hKM_inf : K ⊓ M = ⊥ := eq_bot_iff.mpr fun g ⟨hgK, hgM⟩ ↦ Subgroup.mem_bot.mpr <|
      orderOf_eq_one_iff.mp <| Nat.eq_one_of_dvd_coprimes (hK_c ▸ hQG_c ▸ hcop)
        (Subgroup.orderOf_coe (⟨g, hgK⟩ : K) ▸ orderOf_dvd_natCard (⟨g, hgK⟩ : K))
        (Subgroup.orderOf_coe (⟨g, hIQG ▸ ⟨hK_lt.le hgK, hgM⟩⟩ : QG) ▸
          orderOf_dvd_natCard (⟨g, hIQG ▸ ⟨hK_lt.le hgK, hgM⟩⟩ : QG))
    have hM_nonab : ¬ IsMulCommutative M := fun hMcomm ↦ hnonab <| by
      let ψ : M →* G ⧸ K := (QuotientGroup.mk' K).comp M.subtype
      have hψ_inj : Function.Injective ψ := (injective_iff_map_eq_one ψ).mpr fun ⟨m, hm⟩ h ↦
        Subtype.ext (Subgroup.mem_bot.mp (hKM_inf ▸ Subgroup.mem_inf.mpr
          ⟨(QuotientGroup.eq_one_iff m).mp h, hm⟩))
      have hGK_c : Nat.card (G ⧸ K) = Nat.card (G ⧸ N) * q :=
        card_quot K (pow_pos hp.pos 2) hK_c <| by
          have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup N
          rw [hN_card] at hm; rw [hm]; ring
      have _ := Fintype.ofFinite M; have _ := Fintype.ofFinite (G ⧸ K)
      have hψ_bij := (Fintype.bijective_iff_injective_and_card ψ).mpr
        ⟨hψ_inj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hM_c, hGK_c]⟩
      have hGK_comm : IsMulCommutative (G ⧸ K) := ⟨⟨fun a b ↦ by
        obtain ⟨x, rfl⟩ := hψ_bij.2 a; obtain ⟨y, rfl⟩ := hψ_bij.2 b
        rw [← map_mul, ← map_mul, hMcomm.is_comm.comm]⟩⟩
      have hNK : N ≤ K := by
        change _root_.commutator G ≤ K; rw [commutator_def G]
        exact Subgroup.commutator_le.mpr fun a _ b _ ↦ by
          change a * b * a⁻¹ * b⁻¹ ∈ K; rw [← QuotientGroup.eq_one_iff]
          simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
          rw [mul_assoc (a : G ⧸ K), hGK_comm.is_comm.comm (b : G ⧸ K) (a : G ⧸ K)⁻¹,
            ← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel]
      have hd := Subgroup.card_dvd_of_le hNK; rw [hN_card, hK_c] at hd
      exact absurd (Nat.le_of_mul_le_mul_left ((Nat.le_of_dvd (pow_pos hp.pos 2) hd).trans_eq
        (mul_one _).symm) (pow_pos hp.pos 2)) (not_le_of_gt hq.one_lt)
    let r := Nat.card (G ⧸ N); have _ : Fact r.Prime := ⟨hr⟩
    have hrq : r ≠ q := fun heq ↦ hM_nonab (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := q)
      (hM_c.trans (by rw [show Nat.card (G ⧸ N) = q from heq, sq])))
    obtain ⟨y₁, hy₁_ord⟩ := exists_prime_orderOf_dvd_card' (G := QG) q (hQG_c ▸ dvd_rfl)
    obtain ⟨x₀, hx₀_ord⟩ := exists_prime_orderOf_dvd_card' (G := M) r (hM_c ▸ dvd_mul_right r q)
    let y : G := y₁.1; let x : G := x₀.1
    have hy_ord : orderOf y = q := (Subgroup.orderOf_coe y₁).symm ▸ hy₁_ord
    have hx_ord : orderOf x = r := (Subgroup.orderOf_coe x₀).symm ▸ hx₀_ord
    have hy_mem : y ∈ QG := y₁.2; have hx_mem : x ∈ M := x₀.2
    have hQG_eq : QG = Subgroup.zpowers y := (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr
      hy_mem) (by rw [Nat.card_zpowers, hy_ord, hQG_c])).symm
    have hyq : y ^ q = 1 := hy_ord ▸ pow_orderOf_eq_one y
    have hxr : x ^ r = 1 := hx_ord ▸ pow_orderOf_eq_one x
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp
      (hQG_eq ▸ (Subgroup.mem_normalizer_iff.mp hx_mem y).mp hy_mem)
    let k := (m % (q : ℤ)).toNat
    have hk_eq : (k : ℤ) = m % q :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hq.ne_zero))
    have hkq : k < q := by zify; rw [hk_eq]; exact Int.emod_lt_of_pos m (Int.natCast_pos.mpr hq.pos)
    have hxy_eq : x * y * x⁻¹ = y ^ k := by
      rw [← hm, ← zpow_natCast, hk_eq]
      conv_lhs => rw [← Int.mul_ediv_add_emod m q, zpow_add, zpow_mul, zpow_natCast, hyq,
        one_zpow, one_mul]
    have hk0 : k ≠ 0 := fun h0 ↦ by
      rw [h0, pow_zero] at hxy_eq
      have hy1 : y = 1 := by simpa [mul_assoc] using congrArg (fun z ↦ x⁻¹ * z * x) hxy_eq
      rw [hy1, orderOf_one] at hy_ord; exact hq.ne_one hy_ord.symm
    have hk1 : 1 < k := lt_of_le_of_ne (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk0)) fun h1 ↦
      hM_nonab <| by
        have hcomm_xy : x * y = y * x :=
          mul_inv_eq_iff_eq_mul.mp (by rw [← h1, pow_one] at hxy_eq; exact hxy_eq)
        have hQG_M : QG ≤ M := hIQG ▸ inf_le_right
        let QM := QG.subgroupOf M; let XM := Subgroup.zpowers x₀
        have hQM_c : Nat.card QM = q := by
          rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hQG_M).toEquiv, hQG_c]
        have hXM_c : Nat.card XM = r := by rw [Nat.card_zpowers, hx₀_ord]
        have hXQ_inf : XM ⊓ QM = ⊥ := (Subgroup.disjoint_of_coprime_natCard <| by
          rw [hXM_c, hQM_c]; exact hr.coprime_iff_not_dvd.mpr fun h ↦
            hrq ((Nat.prime_dvd_prime_iff_eq hr hq).mp h)).eq_bot
        have _ : QM.Normal := ⟨fun a ha g ↦ (Subgroup.mem_normalizer_iff.mp g.2 a).mp ha⟩
        have hXQ_top : XM ⊔ QM = ⊤ := Subgroup.eq_top_of_card_eq _ <| by
          have hm := Group.card_sup_mul_card_inf_of_normal QM XM
          rw [sup_comm, inf_comm, hXQ_inf, Subgroup.card_bot, mul_one, hQM_c, hXM_c,
            mul_comm q] at hm; exact hm.trans hM_c.symm
        have _ := (isCyclic_of_prime_card hQM_c).isMulCommutative
        exact isMulCommutative_of_sup_top_comm hXQ_top fun a ha b hb ↦ by
          obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
          obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (hQG_eq ▸ Subgroup.mem_subgroupOf.mp hb)
          rw [show b = ⟨y, hQG_M hy_mem⟩ ^ j from Subtype.ext (by simpa using hj.symm)]
          exact (Commute.zpow_left
            (Subtype.ext hcomm_xy : Commute x₀ ⟨y, hQG_M hy_mem⟩) i).zpow_right j
    obtain ⟨mat, hmat1, hmatm, hmat_inj⟩ := @exists_mat_hom_of_prime_sq_not_isCyclic K
      ({ (inferInstance : Group K) with mul_comm := hK_comm.is_comm.comm } : CommGroup K) _ p hp
      hK_c hK_nc
    let ψM : G →* Matrix (Fin 2) (Fin 2) (ZMod p) :=
      { toFun g := mat (MulAut.conjNormal (H := K) g).toMonoidHom
        map_one' := by rw [map_one]; exact hmat1
        map_mul' g₁ g₂ := by
          rw [map_mul]
          exact (congrArg mat (MonoidHom.ext fun _ ↦ rfl)).trans
            (hmatm (MulAut.conjNormal (H := K) g₁).toMonoidHom
              (MulAut.conjNormal (H := K) g₂).toMonoidHom) }
    let A := ψM y; let B := ψM x
    have hAq : A ^ q = 1 := by rw [← map_pow, hyq, map_one]
    have hBr : B ^ r = 1 := by rw [← map_pow, hxr, map_one]
    have hBA : B * A = A ^ k * B := by
      rw [← map_mul, ← map_pow, ← map_mul, show x * y = y ^ k * x by rw [← hxy_eq]; group]
    let y₀ : N := ⟨y, Subgroup.map_subtype_le _ hy_mem⟩
    have hQ₀_eq : (Q : Subgroup N) = Subgroup.zpowers y₀ := (Subgroup.eq_of_le_of_card_ge
      (Subgroup.zpowers_le.mpr ((Subgroup.mem_map_iff_mem N.subtype_injective).mp hy_mem))
      (by rw [Nat.card_zpowers, ← Subgroup.orderOf_coe y₀, hy_ord, hQc])).symm
    have hAne : A ^ k ≠ A := fun heq ↦ by
      have hAkm1 : A ^ (k - 1) = 1 := by
        rw [← mul_one (A ^ (k - 1)), ← hAq, ← Nat.sub_add_cancel hq.pos, pow_succ', ← mul_assoc,
          ← pow_succ, Nat.sub_add_cancel hk1.le, heq, ← pow_succ', Nat.sub_add_cancel hq.pos, hAq]
      obtain ⟨t, ht⟩ := pow_mod_cancel hq
        (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hk1) (by omega)) hAq
      have hcy : (MulAut.conjNormal (H := K) y).toMonoidHom = MonoidHom.id K :=
        hmat_inj ((by rw [← ht, pow_mul, hAkm1, one_pow] : A = 1).trans hmat1.symm)
      exact hcomm_KQ fun a ha b hb ↦ by
        obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hQ₀_eq ▸ hb)
        have hv' : y * (a : G) * y⁻¹ = a := by
          simpa [MulAut.conjNormal_apply] using congrArg (fun x : K ↦ (x : G))
            (DFunLike.congr_fun hcy ⟨a, Subgroup.mem_map_of_mem _ ha⟩)
        exact Commute.zpow_right (Subtype.ext (mul_inv_eq_iff_eq_mul.mp hv').symm) j
    have hr2 : r = 2 := two_by_two_charpoly_conj_prime_eq_two hp hq hr hpq hk1 hAq hBr hBA hAne
    have hx_ord2 : orderOf x = 2 := hx_ord.trans hr2
    have hxx : x * x = 1 := by rw [← sq, ← hr2, hxr]
    have hxinv : x⁻¹ = x := inv_eq_of_mul_eq_one_right hxx
    have hxN : x ∉ N := fun hxN ↦ by
      have hd := orderOf_dvd_natCard (⟨x, hIQG ▸ ⟨hxN, hx_mem⟩⟩ : QG)
      rw [← Subgroup.orderOf_coe ⟨x, hIQG ▸ ⟨hxN, hx_mem⟩⟩, hx_ord2, hQG_c] at hd
      exact hrq (hr2.trans ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp hd))
    let X := Subgroup.zpowers x; have hX_c : Nat.card X = 2 := by rw [Nat.card_zpowers, hx_ord2]
    have hv : ∃ v ∈ K, v ≠ 1 ∧ x * v * x⁻¹ = v := by
      by_cases hp2 : p = 2
      · subst hp2
        have hKX_inf : K ⊓ X = ⊥ := eq_bot_iff.mpr fun z ⟨hzK, hzX⟩ ↦ Subgroup.mem_bot.mpr <|
          by_contra fun hz1 ↦
            hxN (hK_lt.le (Group.eq_of_mem_zpowers_orderOf_two hx_ord2 hzX hz1 ▸ hzK))
        have hP8 : IsPGroup 2 ↥(X ⊔ K) := IsPGroup.of_card (n := 3) <| by
          have hm := Group.card_sup_mul_card_inf_of_normal K X
          rw [sup_comm, inf_comm, show X ⊓ K = ⊥ by rw [inf_comm]; exact hKX_inf,
            Subgroup.card_bot, mul_one, hK_c, hX_c] at hm; exact hm.trans (by decide)
        have hKbot : K.subgroupOf (X ⊔ K) ≠ ⊥ := fun hb ↦ by
          have _ : Nontrivial K := Finite.one_lt_card_iff_nontrivial.mp (hK_c ▸ by decide)
          obtain ⟨⟨z, hz⟩, hz1⟩ := exists_ne (1 : K); rw [eq_bot_iff] at hb
          exact hz1 (Subtype.ext (congrArg (fun w : ↥(X ⊔ K) ↦ (w : G))
            (Subgroup.mem_bot.mp (hb (show (⟨z, Subgroup.mem_sup_right hz⟩ : ↥(X ⊔ K)) ∈
              K.subgroupOf (X ⊔ K) from hz)))))
        obtain ⟨z, ⟨hzK, hzZ⟩, hz_ord⟩ := hP8.exists_mem_inf_center_orderOf_eq_prime hKbot
        have hcomm : x * (z : G) = (z : G) * x := congrArg Subtype.val
          (Subgroup.mem_center_iff.mp hzZ ⟨x, Subgroup.mem_sup_left (Subgroup.mem_zpowers x)⟩)
        exact ⟨z, hzK, fun hz1 ↦ by
          rw [show z = 1 from Subtype.ext hz1, orderOf_one] at hz_ord; omega,
          by rw [hcomm, mul_inv_cancel_right]⟩
      · by_contra hfix; push Not at hfix
        have hinv (v : G) (hv : v ∈ K) : x * v * x⁻¹ = v⁻¹ := by
          let w := v * (x * v * x⁻¹)
          have hwx : x * w * x⁻¹ = w := by
            have hc : (x * v * x⁻¹) * v = v * (x * v * x⁻¹) := congrArg Subtype.val
              (hK_comm.is_comm.comm ⟨x * v * x⁻¹, hK_norm.conj_mem v hv x⟩ ⟨v, hv⟩)
            calc x * w * x⁻¹ = x * ((x * v * x⁻¹) * v) * x⁻¹ := by dsimp [w]; rw [← hc]
              _ = (x * x) * v * (x⁻¹ * v * x⁻¹) := by simp only [mul_assoc]
              _ = w := by dsimp [w]; rw [hxx, one_mul, hxinv]
          exact (inv_eq_of_mul_eq_one_right (by_contra fun hn ↦ hfix w
            (K.mul_mem hv (hK_norm.conj_mem v hv x)) hn hwx)).symm
        have hxv (u : G) (hu : u ∈ K) : x * u * x = u⁻¹ := by simpa [hxinv] using hinv u hu
        have hconj_eq : MulAut.conjNormal (H := K) (y ^ k) = MulAut.conjNormal (H := K) y := by
          ext ⟨v, hv⟩; change (y ^ k) * v * (y ^ k)⁻¹ = y * v * y⁻¹; rw [← hxy_eq]
          calc (x * y * x⁻¹) * v * (x * y * x⁻¹)⁻¹
              = x * (y * (x * v * x) * y⁻¹) * x := by simp only [mul_inv_rev, hxinv, mul_assoc]
            _ = x * (y * v⁻¹ * y⁻¹) * x := by rw [hxv v hv]
            _ = (y * v⁻¹ * y⁻¹)⁻¹ := hxv _ (hK_norm.conj_mem _ (K.inv_mem hv) y)
            _ = y * v * y⁻¹ := by simp only [mul_inv_rev, inv_inv, mul_assoc]
        exact hAne ((map_pow ψM y k).symm.trans
          (congrArg (fun φ : MulAut K ↦ mat φ.toMonoidHom) hconj_eq))
    obtain ⟨v, hvK, hv1, hvx⟩ := hv
    have hv_norm : v ∈ Subgroup.normalizer (X : Set G) := Subgroup.centralizer_le_normalizer _ <|
      Subgroup.mem_centralizer_iff.mpr fun g hg ↦ by
        obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
        exact (Commute.zpow_right (mul_inv_eq_iff_eq_mul.mp hvx).symm j).symm
    have hv_nX : v ∉ X := fun hvX ↦
      hxN (hK_lt.le (Group.eq_of_mem_zpowers_orderOf_two hx_ord2 hvX hv1 ▸ hvK))
    have hX : X ∈ Group.nonSelfNormalizingSubgroups G :=
      mem_nsn ((Subgroup.one_lt_card_iff_ne_bot _).mp (hX_c ▸ by decide))
        (Subgroup.not_isSelfNormalizing_iff_lt_normalizer.mpr
          (lt_of_le_of_ne Subgroup.le_normalizer fun e ↦ hv_nX (e ▸ hv_norm)))
    have notN {K' : Subgroup G} (hKN : K' ≤ N) (ho : X ∈ MulAction.orbit (ConjAct G) K') : False :=
      hxN (((Subgroup.mem_conjAct_orbit_iff_exists_mulAut_conj.mp ho).choose_spec ▸
        conj_smul_le_normal hKN _) (Subgroup.mem_zpowers x))
    have not_orb_lt {A : Subgroup G} (hA : A < N) : N ∉ MulAction.orbit (ConjAct G) A :=
      not_orb_card fun e ↦ hA.ne (Subgroup.eq_of_le_of_card_ge hA.le e.symm.le)
    have h1 := Group.mem_nonSelfNormalizingSubgroupsIn_iff.mp hP₁_in
    have h2 := Group.mem_nonSelfNormalizingSubgroupsIn_iff.mp hQG_in
    have h3 := Group.mem_nonSelfNormalizingSubgroupsIn_iff.mp hPG_in
    exact absurd (le_nsn_of_fin ![P₁, QG, PG, N, X]
      (fun i ↦ by fin_cases i <;> dsimp <;> [exact mem_nsn_of_in hP₁_in;
        exact mem_nsn_of_in hQG_in; exact mem_nsn_of_in hPG_in;
        exact mem_nsn hbot (@Subgroup.normal_not_isSelfNormalizing_of_ne_top _ _ N hNn htop);
        exact hX])
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> dsimp at hij ⊢ <;> (first
        | exact absurd hij (by decide) | exact h12 | exact h13 | exact h23
        | exact not_orb_lt h1.2.1 | exact not_orb_lt h2.2.1 | exact not_orb_lt h3.2.1
        | exact notN h1.2.1.le | exact notN h2.2.1.le | exact notN h3.2.1.le | exact notN le_rfl))
      (by omega)

/-- In a finite solvable group `G` with `D(G) = 4`, the commutator subgroup `[G, G]` cannot be
nonabelian with `2 ≤ |ϖ([G, G])|`. -/
theorem d4_multi_prime_contradiction {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    (hD : Group.nonSelfNormalizingClassCount G = 4)
    (hnonab : ¬ IsMulCommutative (_root_.commutator G)) (hbot : _root_.commutator G ≠ ⊥)
    (htop : _root_.commutator G ≠ ⊤)
    (hIn : Group.nonSelfNormalizingClassCountIn (_root_.commutator G) ≤ 3)
    (hmulti : 2 ≤ (Nat.card (_root_.commutator G)).primeFactors.card) : False := by
  let N := _root_.commutator G; have hNne : Nat.card N ≠ 0 := Nat.card_pos.ne'
  change 2 ≤ (Nat.card N).primeFactors.card at hmulti
  by_cases hsq : ∀ p ∈ (Nat.card N).primeFactors, (Nat.card N).factorization p ≤ 1
  · exact hnonab (squarefree_commutator_isMulCommutative
      ((Nat.squarefree_iff_factorization_le_one hNne).mpr fun p ↦ by
        by_cases hp : p ∈ (Nat.card N).primeFactors
        · exact hsq p hp
        · rw [Finsupp.notMem_support_iff.mp (Nat.support_factorization (Nat.card N) ▸ hp)]
          exact Nat.zero_le 1))
  · push Not at hsq; obtain ⟨p, hp_mem, hp_ge⟩ := hsq
    have hsum : ∑ r ∈ (Nat.card N).primeFactors, (Nat.card N).factorization r ≤ 3 := by
      have h1 := (Subgroup.sum_padicValNat_le_nonSelfNormalizingClassCountIn_of_normal
        htop hmulti).trans hIn
      rwa [Finset.sum_congr rfl fun r hr ↦ by rw [Nat.padicValNat_def,
        Nat.multiplicity_eq_factorization (Nat.prime_of_mem_primeFactors hr)]] at h1
    have hsplit := Finset.add_sum_erase (Nat.card N).primeFactors (Nat.card N).factorization hp_mem
    have hone r (hr : r ∈ (Nat.card N).primeFactors.erase p) : 1 ≤ (Nat.card N).factorization r :=
      (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)).factorization_pos_of_dvd hNne
        (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hr))
    have her_le := (Finset.sum_le_sum hone).trans (by omega :
      ∑ r ∈ (Nat.card N).primeFactors.erase p, (Nat.card N).factorization r ≤ 1)
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hp_mem] at her_le
    obtain ⟨q, hq_er⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hp_mem]; omega :
      ((Nat.card N).primeFactors.erase p).card = 1)
    have hq_in : q ∈ (Nat.card N).primeFactors.erase p := hq_er ▸ Finset.mem_singleton_self q
    have hpq : p ≠ q := (Finset.ne_of_mem_erase hq_in).symm
    have hq_ge := hone q hq_in; rw [hq_er, Finset.sum_singleton] at hsplit
    have hpf : (Nat.card N).primeFactors = {p, q} := by rw [← Finset.insert_erase hp_mem, hq_er]
    exact p2q_contradiction hD hnonab hbot htop hIn (Nat.prime_of_mem_primeFactors hp_mem)
      (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq_in)) hpq (by
        simpa [hpf, Finset.prod_pair hpq, show (Nat.card N).factorization p = 2 by omega,
          show (Nat.card N).factorization q = 1 by omega] using
          Nat.prod_primeFactors_pow_factorization hNne)

end Papers.arxiv_2502_14480
