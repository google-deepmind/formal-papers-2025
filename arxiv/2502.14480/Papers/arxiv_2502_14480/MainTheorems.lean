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
public import Mathlib.GroupTheory.Solvable

import PaperLib.GroupTheory.FiniteSimpleGroup.Basic
import PaperLib.GroupTheory.LatticeNormalReflection.ClassCountBounds
import PaperLib.GroupTheory.PGroup.LowExponentDerived
import PaperLib.GroupTheory.PGroup.NormalAbelian
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Papers.arxiv_2502_14480.Basic
import Papers.arxiv_2502_14480.ConcreteSmall
import Papers.arxiv_2502_14480.NormalAndSimple
import Papers.arxiv_2502_14480.SmallD
import Papers.arxiv_2502_14480.SubgroupOrbitBounds
import Papers.arxiv_2502_14480.SmallSolvable

/-!
# Main Theorems: Solvability and Derived Length Bounds for $\mathcal{D}_5$

This module completes the formalization of the main results from Maria Loukaki's paper
*"Groups with 5 nontrivial conjugacy classes of non self-normalizing subgroups are solvable"*,
proved under standard Lean axioms together with the registered `PaperLib` Classification of Finite
Simple Groups megatheorem inherited from `NormalAndSimple` and `SmallD`:

- Every finite group $G$ with $|\mathcal{D}(G)| = 5$ is solvable (`thm_D5_isSolvable`).
- Every finite group $G$ with $|\mathcal{D}(G)| = 5$ has derived length at most $3$ (`thm_dl`),
  combining with solvability into Theorem A (`thm_A`), along with a non-vacuity witness
  `thm_A_nonvacuous` via $C_{64}$.
- Every solvable finite group $G$ with $|\mathcal{D}(G)| = n \ge 5$ has derived length at most
  $n - 2$ (`cor_dl`).

## Main declarations

- `thm_D5_isSolvable`: solvability for finite groups in $\mathcal{D}_5$ (Theorem 4).
- `thm_dl`: derived length bound $\mathrm{dl}(G) \le 3$ for finite groups in $\mathcal{D}_5$
  (Theorem 5).
- `thm_A`: Theorem A combining `thm_D5_isSolvable` and `thm_dl`.
- `cor_dl`: Corollary 1 deriving $\mathrm{dl}(G) \le n - 2$ for solvable $G \in \mathcal{D}_n$
  ($n \ge 5$).
- `thm_A_nonvacuous`: non-vacuity witness for Theorem A via `Multiplicative (ZMod 64)`.

## Source correspondence

- `main.tex`:
  - Theorem A (lines 98–100): `thm_A`.
  - Corollary 1 (lines 103–105, 285–287): `cor_dl`.
  - Theorem 4 (lines 233–248): `thm_D5_isSolvable`.
  - Theorem 5 (lines 252–281): `thm_dl` (with the Case-3 Frattini $Z(Q_8) \sqcup Q$ completion for
    $|G'| = 8q$).

## Formalization Notes

See `README.md#formalization-notes` for the Case-3 $Q_8$ proof completion in Theorem 5 (`thm_dl`)
when $|G'| = 8q$.
-/

public section

namespace Papers.arxiv_2502_14480

open scoped Pointwise

/-! ### 1. Class-Count, Commutativity, and Subgroup Helpers -/

private lemma le_nsn_of_six {G : Type*} [Group G] [Finite G]
    (hD : Group.nonSelfNormalizingClassCount G = 5) (f : Fin 6 → Subgroup G)
    (hf : ∀ i, f i ≠ ⊥ ∧ ¬ (f i).IsSelfNormalizing)
    (hp : ∀ i j : Fin 6, i < j → f j ∉ MulAction.orbit (ConjAct G) (f i)) : False := by
  have h6 := le_nsn_of_fin f (fun i ↦ mem_nsn (hf i).1 (hf i).2) hp
  omega

private lemma isMulCommutative_of_mulEquiv {A B : Type*} [Group A] [Group B]
    (e : A ≃* B) (hA : IsMulCommutative A) : IsMulCommutative B :=
  ⟨⟨fun x y ↦ by
    have h := congrArg e (hA.is_comm.comm (e.symm x) (e.symm y))
    simpa only [map_mul, e.apply_symm_apply] using h⟩⟩

private lemma isMulCommutative_of_le {G : Type*} [Group G] {A B : Subgroup G}
    (hAB : A ≤ B) (hB : IsMulCommutative B) : IsMulCommutative A :=
  ⟨⟨fun x y ↦ Subtype.ext <| by
    simpa using congrArg Subtype.val (hB.is_comm.comm ⟨x.1, hAB x.2⟩ ⟨y.1, hAB y.2⟩)⟩⟩

private lemma not_orb_of_isMulCommutative {G : Type*} [Group G] {A B : Subgroup G}
    (hA : IsMulCommutative A) (hB : ¬ IsMulCommutative B) :
    B ∉ MulAction.orbit (ConjAct G) A := fun ho ↦ hB <| by
  obtain ⟨g, rfl⟩ := Subgroup.mem_conjAct_orbit_iff_exists_mulAut_conj.mp ho
  exact isMulCommutative_of_mulEquiv
    (Subgroup.equivMapOfInjective A (MulAut.conj g).toMonoidHom (MulAut.conj g).injective) hA

private lemma sylow_card_of_eq_mul_prime {H : Type*} [Group H] [Finite H]
    {p a m : ℕ} (hp : p.Prime) (hm : ¬ p ∣ m) (hH : Nat.card H = p ^ a * m) :
    let _ : Fact p.Prime := ⟨hp⟩
    ∀ P : Sylow p H, Nat.card (P : Subgroup H) = p ^ a := fun P ↦ by
  have _ : Fact p.Prime := ⟨hp⟩
  have hm0 : m ≠ 0 := fun h ↦ hm (h ▸ dvd_zero p)
  rw [P.card_eq_multiplicity, hH, Nat.factorization_mul (pow_ne_zero a hp.ne_zero) hm0,
    Finsupp.coe_add, Pi.add_apply, hp.factorization_pow,
    Nat.factorization_eq_zero_of_not_dvd hm, add_zero, Finsupp.single_eq_same]

private lemma exists_sylow_sub_nsn {G : Type*} [Group G] [Finite G] {N : Subgroup G}
    {p a k : ℕ} (hp : p.Prime) [Fact p.Prime]
    (P₀ : Sylow p N) (hPc : Nat.card (P₀ : Subgroup N) = p ^ a) (hk1 : 1 ≤ k) (hka : k < a) :
    ∃ K : Subgroup G, K ≤ (P₀ : Subgroup N).map N.subtype ∧ K ≤ N ∧
      Nat.card K = p ^ k ∧ K ≠ ⊥ ∧ ¬ K.IsSelfNormalizing := by
  let P : Subgroup G := (P₀ : Subgroup N).map N.subtype
  have hPc' : Nat.card P = p ^ a := by rw [Subgroup.card_subtype, hPc]
  obtain ⟨K₀, hK₀_norm, hK₀_card⟩ :=
    exists_pgroup_sub_card (H := ↥(P₀ : Subgroup N)) hPc (Nat.le_of_lt hka)
  let eP := (P₀ : Subgroup N).equivMapOfInjective N.subtype N.subtype_injective
  let K₁ : Subgroup P := K₀.map eP.toMonoidHom
  have hK₁_norm : K₁.Normal := hK₀_norm.map eP.toMonoidHom eP.surjective
  let K : Subgroup G := K₁.map P.subtype
  have hK_card : Nat.card K = p ^ k := by
    rw [Subgroup.card_subtype, Subgroup.card_map_of_injective eP.injective, hK₀_card]
  have hK_leP : K ≤ P := Subgroup.map_subtype_le K₁
  have hP_norm_K : P ≤ Subgroup.normalizer (K : Set G) :=
    @normalizer_map_subtype_of_normal _ _ _ K₁ hK₁_norm
  have hK_bot : K ≠ ⊥ := (Subgroup.one_lt_card_iff_ne_bot K).mp <| by
    rw [hK_card]; exact one_lt_pow₀ hp.one_lt (by omega)
  have hK_nsn : ¬ K.IsSelfNormalizing := fun hsn ↦ by
    have hle := Subgroup.card_le_of_le (hsn.normalizer_eq ▸ hP_norm_K)
    rw [hPc', hK_card] at hle
    exact absurd hle (not_le_of_gt (Nat.pow_lt_pow_right hp.one_lt hka))
  exact ⟨K, hK_leP, hK_leP.trans (Subgroup.map_subtype_le _), hK_card, hK_bot, hK_nsn⟩

/-! ### 2. Normal Sylow Subgroup in Groups of Order $p^2 q$ and $p^3$ Centers -/

private lemma natCard_center_of_natCard_eq_cube_noncomm {K : Type*} [Group K] [Finite K]
    {p : ℕ} (hp : p.Prime) (hK : Nat.card K = p ^ 3) (hnonab : ¬ IsMulCommutative K) :
    Nat.card (Subgroup.center K) = p := by
  have _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨c, _, hc_c⟩ := IsPGroup.card_center_eq_prime_pow hK (by decide)
  have hc_le : c ≤ 3 :=
    (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp (hc_c ▸ hK ▸ Subgroup.card_subgroup_dvd_card _)
  rcases (by omega : c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl
  · simpa using hc_c
  · have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center K)
    have _ := isCyclic_of_prime_card (α := K ⧸ Subgroup.center K) (p := p) <|
      Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 2) (by rw [← hc_c, ← hm, hK, hc_c]; ring)
    exact absurd (isMulCommutative_of_isCyclic_quotient_center_self K) hnonab
  · exact absurd (Subgroup.center_eq_top_iff.mp
      (Subgroup.eq_top_of_card_eq _ (hc_c.trans hK.symm))) hnonab

private lemma normal_of_card_sylow_eq_one {H : Type*} [Group H] [Finite H]
    {p : ℕ} (h1 : Nat.card (Sylow p H) = 1) (P : Sylow p H) :
    (P : Subgroup H).Normal := by
  have hsub : Subsingleton (Sylow p H) := Finite.card_le_one_iff_subsingleton.mp h1.le
  exact ⟨fun x hx g ↦ by
    have heq : (g • P : Sylow p H) = P := Subsingleton.elim _ _
    have hx' : g * x * g⁻¹ ∈ ((g • P : Sylow p H) : Subgroup H) :=
      ⟨x, hx, by simp [MulAut.conj_apply]⟩
    simpa [heq] using hx'⟩

private lemma card_quot {H : Type*} [Group H] (K : Subgroup H) {a b : ℕ}
    (hb : 0 < b) (hK : Nat.card K = b) (hH : Nat.card H = a * b) : Nat.card (H ⧸ K) = a :=
  Nat.eq_of_mul_eq_mul_right hb <| by
    simpa [hK, hH] using (Subgroup.card_eq_card_quotient_mul_card_subgroup K).symm

private lemma exists_normal_sylow_of_natCard_eq_prime_sq_mul_prime {H : Type*} [Group H]
    [Finite H] {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hH : Nat.card H = p ^ 2 * q) :
    ∃ S : Subgroup H, S.Normal ∧
      ((Nat.card S = p ^ 2 ∧ Nat.card (H ⧸ S) = q) ∨
       (Nat.card S = q ∧ Nat.card (H ⧸ S) = p ^ 2)) := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : Fact q.Prime := ⟨hq⟩
  obtain ⟨P⟩ : Nonempty (Sylow p H) := inferInstance
  obtain ⟨Q⟩ : Nonempty (Sylow q H) := inferInstance
  have hPc : Nat.card (P : Subgroup H) = p ^ 2 :=
    sylow_card_of_eq_mul_prime hp (fun h ↦ hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)) hH P
  have hQc : Nat.card (Q : Subgroup H) = q := by
    simpa [pow_one] using sylow_card_of_eq_mul_prime (a := 1) hq
      (fun h ↦ hpq.symm ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)))
      (by rw [hH, mul_comm, pow_one]) Q
  have hPQ : Nat.card (H ⧸ (P : Subgroup H)) = q :=
    card_quot (P : Subgroup H) (pow_pos hp.pos 2) hPc (by rw [hH, mul_comm])
  have hQQ : Nat.card (H ⧸ (Q : Subgroup H)) = p ^ 2 :=
    card_quot (Q : Subgroup H) hq.pos hQc hH
  by_cases hnp : Nat.card (Sylow p H) = 1
  · exact ⟨P, normal_of_card_sylow_eq_one hnp P, Or.inl ⟨hPc, hPQ⟩⟩
  by_cases hnq : Nat.card (Sylow q H) = 1
  · exact ⟨Q, normal_of_card_sylow_eq_one hnq Q, Or.inr ⟨hQc, hQQ⟩⟩
  exfalso
  have hnp_dvd : Nat.card (Sylow p H) ∣ q := by
    simpa [Subgroup.index_eq_card, hPQ] using Sylow.card_dvd_index P
  have hnq_dvd : Nat.card (Sylow q H) ∣ p ^ 2 := by
    simpa [Subgroup.index_eq_card, hQQ] using Sylow.card_dvd_index Q
  have hnp_eq : Nat.card (Sylow p H) = q :=
    ((Nat.dvd_prime hq).mp hnp_dvd).resolve_left hnp
  have hq_mod : q ≡ 1 [MOD p] := hnp_eq ▸ card_sylow_modEq_one p H
  have hnq_mod : Nat.card (Sylow q H) ≡ 1 [MOD q] := card_sylow_modEq_one q H
  have hp_dvd_q1 : p ∣ q - 1 := (Nat.modEq_iff_dvd' hq.pos).mp hq_mod.symm
  have hq_gt_p : p < q := by
    have hq_pos : 0 < q := hq.pos
    have hq1_pos : 0 < q - 1 := by
      rcases eq_or_ne (q - 1) 0 with h0 | hne
      · have hq1 : q = 1 := by omega
        exact absurd hq1 hq.ne_one
      · exact Nat.pos_of_ne_zero hne
    have := Nat.le_of_dvd hq1_pos hp_dvd_q1
    omega
  obtain ⟨k, hk_le, hnq_eq⟩ := (Nat.dvd_prime_pow hp).mp hnq_dvd
  rw [hnq_eq] at hnq_mod
  have hq_dvd_nq1 : q ∣ p ^ k - 1 := (Nat.modEq_iff_dvd' (pow_pos hp.pos k)).mp hnq_mod.symm
  have hk_ne0 : k ≠ 0 := fun h ↦ hnq (by rw [hnq_eq, h, pow_zero])
  have hk_ne1 : k ≠ 1 := fun h ↦ by
    rw [h, pow_one] at hq_dvd_nq1
    have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
    have := Nat.le_of_dvd hp1_pos hq_dvd_nq1
    omega
  have hk2 : k = 2 := by omega
  rw [hk2] at hq_dvd_nq1
  have hfac : p ^ 2 - 1 = (p - 1) * (p + 1) := by
    zify [hp.pos, Nat.one_le_pow 2 p hp.pos]
    ring
  rw [hfac] at hq_dvd_nq1
  have hq_ndvd_p1 : ¬ q ∣ p - 1 := fun hd ↦ by
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hd
    omega
  have hq_dvd_padd1 : q ∣ p + 1 := (hq.dvd_mul.mp hq_dvd_nq1).resolve_left hq_ndvd_p1
  have hq_eq_p1 : q = p + 1 :=
    le_antisymm (Nat.le_of_dvd (Nat.succ_pos p) hq_dvd_padd1) hq_gt_p
  have hp2 : p = 2 := by
    by_contra hp_ne2
    have hp_odd := hp.odd_of_ne_two hp_ne2
    have h2_dvd_q : 2 ∣ q := by
      rw [hq_eq_p1]; obtain ⟨m, hm⟩ := hp_odd; exact ⟨m + 1, by omega⟩
    have hq2 : q = 2 := ((Nat.dvd_prime hq).mp h2_dvd_q).resolve_left (by decide) |>.symm
    have := hp.two_le
    omega
  have hq3 : q = 3 := by omega
  subst hp2 hq3
  have hH12 : Nat.card H = 12 := by simpa using hH
  have hnq4 : Nat.card (Sylow 3 H) = 4 := by rw [hnq_eq, hk2]; decide
  have _ := Fintype.ofFinite H
  have _ := Fintype.ofFinite (Sylow 3 H)
  let U : Finset H :=
    Finset.univ.biUnion fun Q' : Sylow 3 H ↦ (Finset.univ.filter (· ∈ (Q' : Subgroup H))).erase 1
  have hQ'_card : ∀ Q' : Sylow 3 H, Nat.card (Q' : Subgroup H) = 3 := fun Q' ↦ by
    simpa [pow_one] using sylow_card_of_eq_mul_prime (a := 1) Nat.prime_three
      (by decide : ¬ 3 ∣ 2 ^ 2) (by rw [hH12]; decide) Q'
  have hU_card : U.card = 8 := by
    rw [Finset.card_biUnion fun Q₁ _ Q₂ _ hne ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      have hx_ord : orderOf x = 3 := orderOf_eq_prime (by
        have hc := pow_card_eq_one' (x := (⟨x, hx₁.2⟩ : (Q₁ : Subgroup H)))
        rw [hQ'_card Q₁] at hc
        exact congrArg Subtype.val hc) hx₁.1
      have hQ₁_eq : Subgroup.zpowers x = (Q₁ : Subgroup H) :=
        Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hx₁.2)
          (by rw [Nat.card_zpowers, hx_ord, hQ'_card Q₁])
      have hQ₂_eq : Subgroup.zpowers x = (Q₂ : Subgroup H) :=
        Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hx₂.2)
          (by rw [Nat.card_zpowers, hx_ord, hQ'_card Q₂])
      exact hne (Sylow.ext (hQ₁_eq.symm.trans hQ₂_eq))]
    rw [Finset.sum_congr rfl fun Q' _ ↦ by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Q' : Subgroup H).one_mem⟩), ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
        hQ'_card Q']]
    simp [← Nat.card_eq_fintype_card, hnq4]
  have hS2_ge : 2 ≤ Nat.card (Sylow 2 H) := by
    have := Nat.card_pos (α := Sylow 2 H)
    omega
  have _ : Nontrivial (Sylow 2 H) := Finite.one_lt_card_iff_nontrivial.mp hS2_ge
  obtain ⟨P₁, P₂, hP₁₂⟩ := exists_pair_ne (Sylow 2 H)
  let S₁ : Finset H := Finset.univ.filter (· ∈ (P₁ : Subgroup H))
  let S₂ : Finset H := Finset.univ.filter (· ∈ (P₂ : Subgroup H))
  have hS₁_c : S₁.card = 4 := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact sylow_card_of_eq_mul_prime (a := 2) Nat.prime_two (by decide) hH P₁
  have hS₂_c : S₂.card = 4 := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact sylow_card_of_eq_mul_prime (a := 2) Nat.prime_two (by decide) hH P₂
  have hS₁₂_gt : 4 < (S₁ ∪ S₂).card := by
    have hsub : S₁ ⊂ S₁ ∪ S₂ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun h ↦ by
        have hle : (P₂ : Subgroup H) ≤ (P₁ : Subgroup H) := fun x hx ↦ by
          have hxS : x ∈ S₁ :=
            h ▸ Finset.mem_union_right S₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
          exact (Finset.mem_filter.mp hxS).2
        exact hP₁₂ (Sylow.ext (Subgroup.eq_of_le_of_card_ge hle
          (by rw [show Nat.card (P₁ : Subgroup H) = 4 from sylow_card_of_eq_mul_prime (a := 2)
            Nat.prime_two (by decide) hH P₁, show Nat.card (P₂ : Subgroup H) = 4 from
            sylow_card_of_eq_mul_prime (a := 2) Nat.prime_two (by decide) hH P₂])).symm)⟩
    rw [← hS₁_c]
    exact Finset.card_lt_card hsub
  have hdisj : Disjoint (S₁ ∪ S₂) U := Finset.disjoint_left.mpr fun x hxS hxU ↦ by
    obtain ⟨Q', _, hxQ'⟩ := Finset.mem_biUnion.mp hxU
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hxQ'
    have hx3 : x ^ 3 = 1 := by
      have hc := pow_card_eq_one' (x := (⟨x, hxQ'.2⟩ : (Q' : Subgroup H)))
      rw [hQ'_card Q'] at hc
      exact congrArg Subtype.val hc
    have hx4 : x ^ 4 = 1 := by
      rcases Finset.mem_union.mp hxS with hx₁ | hx₂
      · have hxmem := (Finset.mem_filter.mp hx₁).2
        have hc := pow_card_eq_one' (x := (⟨x, hxmem⟩ : (P₁ : Subgroup H)))
        have hP₁4 : Nat.card (P₁ : Subgroup H) = 4 :=
          sylow_card_of_eq_mul_prime (a := 2) Nat.prime_two (by decide) hH P₁
        rw [hP₁4] at hc
        exact congrArg Subtype.val hc
      · have hxmem := (Finset.mem_filter.mp hx₂).2
        have hc := pow_card_eq_one' (x := (⟨x, hxmem⟩ : (P₂ : Subgroup H)))
        have hP₂4 : Nat.card (P₂ : Subgroup H) = 4 :=
          sylow_card_of_eq_mul_prime (a := 2) Nat.prime_two (by decide) hH P₂
        rw [hP₂4] at hc
        exact congrArg Subtype.val hc
    have hx1 : x = 1 := by simpa [show x ^ 4 = x ^ 3 * x by group, hx3] using hx4
    exact hxQ'.1 hx1
  have hle12 : ((S₁ ∪ S₂) ∪ U).card ≤ 12 := by
    rw [← hH12, Nat.card_eq_fintype_card]
    exact Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj, hU_card] at hle12
  omega

/-! ### 3. Solvability of Groups in $\mathcal{D}_5$ (Theorem 4) -/

/-- Every finite group `G` with `Group.nonSelfNormalizingClassCount G = 5` is solvable. -/
theorem thm_D5_isSolvable {G : Type*} [Group G] [Finite G]
    (hD : Group.nonSelfNormalizingClassCount G = 5) : Group.IsSolvable G := by
  classical
  by_contra hns
  have hnt : Nontrivial G := not_subsingleton_iff_nontrivial.mp fun _ ↦ hns inferInstance
  have hnc : ¬ IsMulCommutative G := fun _ ↦ hns inferInstance
  have hnotSimple : ¬ IsSimpleGroup G := fun hsimp ↦ by
    have : Group.IsNonabelianSimple G := Group.isNonabelianSimple_iff.mpr ⟨hsimp, hnc⟩
    have h6 := lemma_Simple (G := G) fun ⟨e⟩ ↦ by
      have hc := (Group.nonSelfNormalizingClassCount_congr e).symm.trans hD
      rw [alternatingGroup_fin_five_nonSelfNormalizingClassCount] at hc
      omega
    omega
  obtain ⟨N, hN_norm, hNbot, hNtop⟩ : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ := by
    by_contra h; push Not at h
    exact hnotSimple ((isSimpleGroup_iff G).mpr
      ⟨hnt, fun N hN ↦ or_iff_not_imp_left.mpr (h N hN)⟩)
  have hN_solv : Group.IsSolvable N := lemma_N_nonsolv hD hNtop
  have hQ_nsolv : ¬ Group.IsSolvable (G ⧸ N) := fun hQs ↦
    hns ((Group.isSolvable_iff_subgroup_quotient N).mpr ⟨hN_solv, hQs⟩)
  have hadd := lemma_D_quotient_add hNbot hNtop
  have hQ_le4 : Group.nonSelfNormalizingClassCount (G ⧸ N) ≤ 4 := by omega
  have hQ_eq4 : Group.nonSelfNormalizingClassCount (G ⧸ N) = 4 := by
    by_contra hne
    exact hQ_nsolv (prop_D_le_three_isSolvable (by omega))
  obtain ⟨e⟩ := prop_D_eq_four_not_isSolvable_equiv_alternating_five hQ_eq4 hQ_nsolv
  obtain ⟨_, _, hN_cyc, hp_prime⟩ :=
    lemma_D_quotient_eq_sub_one hNbot hNtop (by rw [hQ_eq4, hD])
  set p := Nat.card N
  let C := Subgroup.centralizer (N : Set G)
  have hC_norm : C.Normal := by
    change (Subgroup.centralizer (N : Set G)).Normal
    rw [← MulAut.ker_conjNormal N]
    exact MonoidHom.normal_ker _
  have hN_le_C : N ≤ C := fun x hx y hy ↦ by
    have : IsMulCommutative N := inferInstance
    exact congrArg Subtype.val (this.is_comm.comm ⟨y, hy⟩ ⟨x, hx⟩)
  have hC_comm : IsMulCommutative (G ⧸ C) := ⟨⟨fun x y ↦ Quotient.inductionOn₂' x y fun a b ↦
    QuotientGroup.eq.mpr <| by
      change (a * b)⁻¹ * (b * a) ∈ Subgroup.centralizer (N : Set G)
      rw [← MulAut.ker_conjNormal N, MonoidHom.mem_ker]
      apply (IsCyclic.mulAutMulEquiv N).injective
      rw [map_one]
      simp only [map_mul, map_inv]
      rw [mul_comm (IsCyclic.mulAutMulEquiv N (MulAut.conjNormal b))]
      exact inv_mul_cancel _⟩⟩
  have _ : IsSimpleGroup (G ⧸ N) := (Group.IsNonabelianSimple.of_mulEquiv e.symm).toIsSimpleGroup
  have hC_top : C = ⊤ := by
    have hmap_norm : (C.map (QuotientGroup.mk' N)).Normal :=
      Subgroup.Normal.map hC_norm (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (C.map (QuotientGroup.mk' N)) with
      hbot | htop
    · have hCN : C = N := le_antisymm
        (by rwa [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hbot) hN_le_C
      have _ : C.Normal := hC_norm
      have hcomm_Q : IsMulCommutative (G ⧸ N) :=
        isMulCommutative_of_mulEquiv (QuotientGroup.quotientMulEquivOfEq hCN) hC_comm
      exact absurd (by have _ := hcomm_Q; infer_instance) hQ_nsolv
    · have hcomap : (C.map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N) = C :=
        Subgroup.comap_map_eq_self (by rwa [QuotientGroup.ker_mk'])
      rw [← hcomap, htop, Subgroup.comap_top]
  have hN_center : N ≤ Subgroup.center G := fun n hn ↦
    Subgroup.mem_center_iff.mpr fun g ↦ ((hC_top ▸ Subgroup.mem_top g : g ∈ C) n hn).symm
  have _ : Finite (Group.nonSelfNormalizingConjClasses (G ⧸ N)) :=
    Subtype.finite
  let eqv : Group.nonSelfNormalizingConjClasses (G ⧸ N) ≃ Fin 4 :=
    Finite.equivFinOfCardEq (by rw [← Group.nonSelfNormalizingClassCount_def, hQ_eq4])
  let S : Fin 4 → Set (Subgroup (G ⧸ N)) := fun i ↦ (eqv.symm i).1
  let K : Fin 4 → Subgroup (G ⧸ N) := fun i ↦
    (Group.mem_nonSelfNormalizingConjClasses_iff.mp (eqv.symm i).2).choose
  have hK_spec (i : Fin 4) : K i ∈ Group.nonSelfNormalizingSubgroups (G ⧸ N) ∧
      MulAction.orbit (ConjAct (G ⧸ N)) (K i) = S i :=
    (Group.mem_nonSelfNormalizingConjClasses_iff.mp (eqv.symm i).2).choose_spec
  let H : Fin 4 → Subgroup G := fun i ↦ (K i).comap (QuotientGroup.mk' N)
  have hH_gt (i : Fin 4) : N < H i := by
    have hK_bot : K i ≠ ⊥ := (Group.mem_nonSelfNormalizingSubgroups_iff.mp (hK_spec i).1).1
    obtain ⟨⟨q, hqK⟩, hq1_sub⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hK_bot
    have hq1 : q ≠ 1 := fun h ↦ hq1_sub (Subtype.ext h)
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
    have hgN : g ∉ N := fun h ↦ hq1 (by rwa [← MonoidHom.mem_ker, QuotientGroup.ker_mk'])
    exact lt_of_le_of_ne
      (QuotientGroup.ker_mk' N ▸ Subgroup.ker_le_comap (QuotientGroup.mk' N) (K i)) fun heq ↦
      hgN (heq.symm ▸ hqK)
  have hH_prop (i : Fin 4) : H i ≠ ⊥ ∧ ¬ (H i).IsSelfNormalizing ∧ p < Nat.card (H i) ∧
      p ∣ Nat.card (H i) := by
    have hK_nsn : ¬ (K i).IsSelfNormalizing :=
      (Group.mem_nonSelfNormalizingSubgroups_iff.mp (hK_spec i).1).2
    refine ⟨ne_bot_of_gt (lt_trans (bot_lt_iff_ne_bot.mpr hNbot) (hH_gt i)),
      Subgroup.comap_mk'_isSelfNormalizing_iff.not.mpr hK_nsn,
      Subgroup.card_lt_of_lt (hH_gt i), Subgroup.card_dvd_of_le (hH_gt i).le⟩
  have hH_orb : ∀ i j : Fin 4, i < j → H j ∉ MulAction.orbit (ConjAct G) (H i) := by
    intro i j hij ho
    obtain ⟨g, hg⟩ := Subgroup.mem_conjAct_orbit_iff_exists_mulAut_conj.mp ho
    have hconj (a x : G) : (MulAut.conj a)⁻¹ • x = a⁻¹ * x * a := by
      rw [MulAut.smul_def, ← map_inv, MulAut.conj_apply, inv_inv]
    have hconjQ (q₁ q₂ : G ⧸ N) : (MulAut.conj q₁)⁻¹ • q₂ = q₁⁻¹ * q₂ * q₁ := by
      rw [MulAut.smul_def, ← map_inv, MulAut.conj_apply, inv_inv]
    have hmap : (MulAut.conj g • H i).map (QuotientGroup.mk' N) =
        MulAut.conj (QuotientGroup.mk' N g) • K i := by
      ext q
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [SetLike.mem_coe, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, hconj] at hx
        change QuotientGroup.mk' N (g⁻¹ * x * g) ∈ K i at hx
        rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, hconjQ]
        simpa [map_mul, map_inv] using hx
      · intro hq
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N q
        rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, hconjQ] at hq
        refine ⟨x, ?_, rfl⟩
        rw [SetLike.mem_coe, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, hconj]
        change QuotientGroup.mk' N (g⁻¹ * x * g) ∈ K i
        simpa [map_mul, map_inv] using hq
    have hKj_eq : (H j).map (QuotientGroup.mk' N) = K j :=
      Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N) (K j)
    have hK_orb : K j ∈ MulAction.orbit (ConjAct (G ⧸ N)) (K i) :=
      Subgroup.mem_conjAct_orbit_iff_exists_mulAut_conj.mpr
        ⟨QuotientGroup.mk' N g, by rw [← hmap, hg, hKj_eq]⟩
    have hS_eq : S i = S j := by
      rw [← (hK_spec i).2, ← (hK_spec j).2]
      exact (MulAction.orbit_eq_iff.mpr hK_orb).symm
    exact hij.ne (eqv.symm.injective (Subtype.ext hS_eq))
  have hq60 : Nat.card (G ⧸ N) = 60 := (Nat.card_congr e.toEquiv).trans
    (by rw [nat_card_alternatingGroup, Nat.card_fin]; decide)
  have hG_card : Nat.card G = 60 * p := by
    rw [← hq60, ← Subgroup.card_eq_card_quotient_mul_card_subgroup N]
  let q : ℕ := if p = 3 then 5 else 3
  have hq_prime : q.Prime := by dsimp [q]; split_ifs <;> decide
  have hqp : q ≠ p := by dsimp [q]; split_ifs <;> omega
  have hq_dvd60 : q ∣ 60 := by dsimp [q]; split_ifs <;> decide
  have hq_ndvd : ¬ q ∣ (60 / q) * p := fun h ↦ by
    rcases hq_prime.dvd_mul.mp h with h1 | h1
    · revert h1; dsimp [q]; split_ifs <;> decide
    · exact hqp ((Nat.dvd_prime hp_prime).mp h1 |>.resolve_left hq_prime.ne_one)
  have _ : Fact q.Prime := ⟨hq_prime⟩
  obtain ⟨Q⟩ : Nonempty (Sylow q G) := inferInstance
  have hQ_card : Nat.card (Q : Subgroup G) = q := by
    simpa [pow_one] using sylow_card_of_eq_mul_prime (a := 1) hq_prime hq_ndvd
      (by rw [hG_card, pow_one, ← mul_assoc, Nat.mul_div_cancel' hq_dvd60]) Q
  have hQ_bot : (Q : Subgroup G) ≠ ⊥ :=
    (Subgroup.one_lt_card_iff_ne_bot _).mp (by rw [hQ_card]; exact hq_prime.one_lt)
  have hQ_nsn : ¬ (Q : Subgroup G).IsSelfNormalizing := fun hsn ↦ by
    have hNQ : N ≤ (Q : Subgroup G) := hsn.normalizer_eq ▸ fun n hn ↦
      Subgroup.mem_normalizer_iff.mpr fun g ↦ by
        have hng : n * g = g * n := (Subgroup.mem_center_iff.mp (hN_center hn) g).symm
        rw [hng, mul_inv_cancel_right]
    have hd := Subgroup.card_dvd_of_le hNQ
    rw [hQ_card] at hd
    exact hqp.symm ((Nat.dvd_prime hq_prime).mp hd |>.resolve_left hp_prime.ne_one)
  let f : Fin 6 → Subgroup G := ![N, H 0, H 1, H 2, H 3, (Q : Subgroup G)]
  refine le_nsn_of_six hD f (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · fin_cases i <;> dsimp [f]
    exacts [⟨hNbot, Subgroup.normal_not_isSelfNormalizing_of_ne_top hNtop⟩,
      ⟨(hH_prop 0).1, (hH_prop 0).2.1⟩, ⟨(hH_prop 1).1, (hH_prop 1).2.1⟩,
      ⟨(hH_prop 2).1, (hH_prop 2).2.1⟩, ⟨(hH_prop 3).1, (hH_prop 3).2.1⟩,
      ⟨hQ_bot, hQ_nsn⟩]
  · have hQ_ne_H (k : Fin 4) : Nat.card (H k) ≠ Nat.card (Q : Subgroup G) := fun heq ↦ by
      have hd := (hH_prop k).2.2.2
      rw [heq, hQ_card] at hd
      exact hqp.symm ((Nat.dvd_prime hq_prime).mp hd |>.resolve_left hp_prime.ne_one)
    have hN_ne_Q : Nat.card N ≠ Nat.card (Q : Subgroup G) := by rw [hQ_card]; exact hqp.symm
    fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide))
    · exact not_orb_card (hH_prop 0).2.2.1.ne
    · exact not_orb_card (hH_prop 1).2.2.1.ne
    · exact not_orb_card (hH_prop 2).2.2.1.ne
    · exact not_orb_card (hH_prop 3).2.2.1.ne
    · exact not_orb_card hN_ne_Q
    · exact hH_orb 0 1 (by decide)
    · exact hH_orb 0 2 (by decide)
    · exact hH_orb 0 3 (by decide)
    · exact not_orb_card (hQ_ne_H 0)
    · exact hH_orb 1 2 (by decide)
    · exact hH_orb 1 3 (by decide)
    · exact not_orb_card (hQ_ne_H 1)
    · exact hH_orb 2 3 (by decide)
    · exact not_orb_card (hQ_ne_H 2)
    · exact not_orb_card (hQ_ne_H 3)

/-! ### 4. Derived Length Bound in $\mathcal{D}_5$ (Theorem 5) and Theorem A -/

private lemma derivedLength_le_two_of_four_comm_nsn {G : Type*} [Group G] [Finite G]
    (hD : Group.nonSelfNormalizingClassCount G = 5) {N : Subgroup G} [N.Normal]
    (hNbot : N ≠ ⊥) (hNtop : N ≠ ⊤) [Group.IsSolvable N]
    {A B C D : Subgroup G}
    (hA : A ≠ ⊥ ∧ ¬ A.IsSelfNormalizing ∧ IsMulCommutative A ∧ Nat.card A < Nat.card N)
    (hB : B ≠ ⊥ ∧ ¬ B.IsSelfNormalizing ∧ IsMulCommutative B ∧ Nat.card B < Nat.card N)
    (hC : C ≠ ⊥ ∧ ¬ C.IsSelfNormalizing ∧ IsMulCommutative C ∧ Nat.card C < Nat.card N)
    (hD' : D ≠ ⊥ ∧ ¬ D.IsSelfNormalizing ∧ IsMulCommutative D ∧ Nat.card D < Nat.card N)
    (hAB : Nat.card A ≠ Nat.card B) (hAC : Nat.card A ≠ Nat.card C)
    (hAD : Nat.card A ≠ Nat.card D) (hBC : Nat.card B ≠ Nat.card C)
    (hBD : Nat.card B ≠ Nat.card D) (hCD : Nat.card C ≠ Nat.card D) :
    Group.derivedLength N ≤ 2 := by
  by_contra hdl
  have hK_nonab : ¬ IsMulCommutative (_root_.commutator N) := fun _ ↦
    hdl (Group.derivedLength_le_two_iff_isMetabelian.mpr
      (Group.isMetabelian_iff_isMulCommutative_commutator.mpr inferInstance))
  let K : Subgroup G := (_root_.commutator N).map N.subtype
  have hK_bot : K ≠ ⊥ := fun h ↦ hK_nonab <| by
    rw [Subgroup.map_eq_bot_iff_of_injective _ N.subtype_injective] at h
    have : Subsingleton ↥(_root_.commutator N) := ⟨fun a b ↦ Subtype.ext
      ((Subgroup.mem_bot.mp (h ▸ a.2)).trans (Subgroup.mem_bot.mp (h ▸ b.2)).symm)⟩
    infer_instance
  have hK_norm : K.Normal := normal_of_characteristic_map inferInstance
  have hK_ltN : K < N := by
    have _ : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hNbot
    have hlt := Group.IsSolvable.commutator_lt_top_of_nontrivial N
    simpa [K, Subgroup.map_top, Subgroup.range_subtype] using
      (Subgroup.map_lt_map_iff_of_injective N.subtype_injective).mpr hlt
  have hK_nsn : ¬ K.IsSelfNormalizing :=
    Subgroup.normal_not_isSelfNormalizing_of_ne_top (lt_of_lt_of_le hK_ltN hNtop.lt_top.le).ne
  have hK_nonab' : ¬ IsMulCommutative K := fun h ↦ hK_nonab <|
    isMulCommutative_of_mulEquiv
      ((_root_.commutator N).equivMapOfInjective N.subtype N.subtype_injective).symm h
  have hN_nsn : ¬ N.IsSelfNormalizing := Subgroup.normal_not_isSelfNormalizing_of_ne_top hNtop
  refine le_nsn_of_six hD ![A, B, C, D, N, K] (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · fin_cases i <;> dsimp
    exacts [⟨hA.1, hA.2.1⟩, ⟨hB.1, hB.2.1⟩, ⟨hC.1, hC.2.1⟩, ⟨hD'.1, hD'.2.1⟩,
      ⟨hNbot, hN_nsn⟩, ⟨hK_bot, hK_nsn⟩]
  · fin_cases i <;> fin_cases j <;> dsimp at hij ⊢ <;> (first
      | exact absurd hij (by decide)
      | exact not_orb_card hAB | exact not_orb_card hAC | exact not_orb_card hAD
      | exact not_orb_card hA.2.2.2.ne
      | exact not_orb_of_isMulCommutative hA.2.2.1 hK_nonab'
      | exact not_orb_card hBC | exact not_orb_card hBD | exact not_orb_card hB.2.2.2.ne
      | exact not_orb_of_isMulCommutative hB.2.2.1 hK_nonab'
      | exact not_orb_card hCD | exact not_orb_card hC.2.2.2.ne
      | exact not_orb_of_isMulCommutative hC.2.2.1 hK_nonab'
      | exact not_orb_card hD'.2.2.2.ne
      | exact not_orb_of_isMulCommutative hD'.2.2.1 hK_nonab'
      | exact not_orb_card (Subgroup.card_lt_of_lt hK_ltN).ne')

private lemma thm_dl_commutator_p3q {G : Type*} [Group G] [Finite G]
    (hD : Group.nonSelfNormalizingClassCount G = 5) {N : Subgroup G} [N.Normal]
    (hNbot : N ≠ ⊥) (hNtop : N ≠ ⊤) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hN_card : Nat.card N = p ^ 3 * q) : Group.derivedLength N ≤ 2 := by
  classical
  have _ : Group.IsSolvable N := lemma_N_nonsolv hD hNtop
  by_contra hdl
  have hK_nonab : ¬ IsMulCommutative (_root_.commutator N) := fun _ ↦
    hdl (Group.derivedLength_le_two_iff_isMetabelian.mpr
      (Group.isMetabelian_iff_isMulCommutative_commutator.mpr inferInstance))
  let K : Subgroup G := (_root_.commutator N).map N.subtype
  have hK_bot : K ≠ ⊥ := fun h ↦ hK_nonab <| by
    rw [Subgroup.map_eq_bot_iff_of_injective _ N.subtype_injective] at h
    have : Subsingleton ↥(_root_.commutator N) := ⟨fun a b ↦ Subtype.ext
      ((Subgroup.mem_bot.mp (h ▸ a.2)).trans (Subgroup.mem_bot.mp (h ▸ b.2)).symm)⟩
    infer_instance
  have hK_norm : K.Normal := normal_of_characteristic_map inferInstance
  have hK_leN : K ≤ N := Subgroup.map_subtype_le _
  have hK_ltN : K < N := by
    have _ : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hNbot
    have hlt := Group.IsSolvable.commutator_lt_top_of_nontrivial N
    simpa [K, Subgroup.map_top, Subgroup.range_subtype] using
      (Subgroup.map_lt_map_iff_of_injective N.subtype_injective).mpr hlt
  have hK_nsn : ¬ K.IsSelfNormalizing :=
    Subgroup.normal_not_isSelfNormalizing_of_ne_top (lt_of_lt_of_le hK_ltN hNtop.lt_top.le).ne
  have hK_nonab' : ¬ IsMulCommutative K := fun h ↦ hK_nonab <|
    isMulCommutative_of_mulEquiv
      ((_root_.commutator N).equivMapOfInjective N.subtype N.subtype_injective).symm h
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : Fact q.Prime := ⟨hq⟩
  obtain ⟨P₀⟩ : Nonempty (Sylow p N) := inferInstance
  obtain ⟨Q₀⟩ : Nonempty (Sylow q N) := inferInstance
  have hP₀_c : Nat.card (P₀ : Subgroup N) = p ^ 3 := sylow_card_of_eq_mul_prime hp
    (fun h ↦ hpq ((Nat.dvd_prime hq).mp h |>.resolve_left hp.ne_one)) hN_card P₀
  have hQ₀_c : Nat.card (Q₀ : Subgroup N) = q := by
    simpa [pow_one] using sylow_card_of_eq_mul_prime (a := 1) hq
      (fun h ↦ hpq.symm ((Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow h) |>.resolve_left hq.ne_one))
      (by rw [hN_card, mul_comm, pow_one]) Q₀
  let P : Subgroup G := (P₀ : Subgroup N).map N.subtype
  let Q : Subgroup G := (Q₀ : Subgroup N).map N.subtype
  have hP_c : Nat.card P = p ^ 3 := by rw [Subgroup.card_subtype, hP₀_c]
  have hQ_c : Nat.card Q = q := by rw [Subgroup.card_subtype, hQ₀_c]
  have hP_nsn : ¬ P.IsSelfNormalizing := Subgroup.not_isSelfNormalizing_sylow_map_of_normal hNtop P₀
  have hQ_nsn : ¬ Q.IsSelfNormalizing := Subgroup.not_isSelfNormalizing_sylow_map_of_normal hNtop Q₀
  have hP_bot : P ≠ ⊥ :=
    (Subgroup.one_lt_card_iff_ne_bot P).mp (hP_c ▸ one_lt_pow₀ hp.one_lt (by decide))
  have hQ_bot : Q ≠ ⊥ := (Subgroup.one_lt_card_iff_ne_bot Q).mp (hQ_c ▸ hq.one_lt)
  obtain ⟨P₁, _, _, hP₁_c, hP₁_bot, hP₁_nsn⟩ :=
    exists_sylow_sub_nsn hp P₀ hP₀_c (by decide) (by decide : 1 < 3)
  obtain ⟨P₂, _, _, hP₂_c, hP₂_bot, hP₂_nsn⟩ :=
    exists_sylow_sub_nsn hp P₀ hP₀_c (by decide) (by decide : 2 < 3)
  have hP₁_comm : IsMulCommutative P₁ :=
    (isCyclic_of_prime_card (by simpa [pow_one] using hP₁_c)).isMulCommutative
  have hP₂_comm : IsMulCommutative P₂ := IsPGroup.isMulCommutative_of_card_eq_prime_sq hP₂_c
  have hQ_comm : IsMulCommutative Q := (isCyclic_of_prime_card hQ_c).isMulCommutative
  have hN_nsn : ¬ N.IsSelfNormalizing := Subgroup.normal_not_isSelfNormalizing_of_ne_top hNtop
  have hlt12 : p ^ 1 < p ^ 2 := Nat.pow_lt_pow_right hp.one_lt (by decide)
  have hlt23 : p ^ 2 < p ^ 3 := Nat.pow_lt_pow_right hp.one_lt (by decide)
  have hlt13 : p ^ 1 < p ^ 3 := hlt12.trans hlt23
  have hlt_pN : p ^ 3 < p ^ 3 * q := lt_mul_of_one_lt_right (pow_pos hp.pos 3) hq.one_lt
  have hlt_qN : q < p ^ 3 * q :=
    lt_mul_of_one_lt_left hq.pos (one_lt_pow₀ hp.one_lt (by decide))
  have hne_pq (k : ℕ) (hk : 1 ≤ k) : p ^ k ≠ q := fun heq ↦
    hpq ((Nat.dvd_prime hq).mp (heq ▸ dvd_pow_self p (by omega)) |>.resolve_left hp.ne_one)
  have hK_c : Nat.card K = p ^ 3 := by
    by_contra hK_ne
    refine le_nsn_of_six hD ![P₁, P₂, P, Q, N, K] (fun i ↦ ?_) (fun i j hij ↦ ?_)
    · fin_cases i <;> dsimp
      exacts [⟨hP₁_bot, hP₁_nsn⟩, ⟨hP₂_bot, hP₂_nsn⟩, ⟨hP_bot, hP_nsn⟩, ⟨hQ_bot, hQ_nsn⟩,
        ⟨hNbot, hN_nsn⟩, ⟨hK_bot, hK_nsn⟩]
    · fin_cases i <;> fin_cases j <;> dsimp at hij ⊢ <;> (first
        | exact absurd hij (by decide)
        | exact not_orb_card (by rw [hP₁_c, hP₂_c]; exact hlt12.ne)
        | exact not_orb_card (by rw [hP₁_c, hP_c]; exact hlt13.ne)
        | exact not_orb_card (by rw [hP₁_c, hQ_c]; exact hne_pq 1 (by decide))
        | exact not_orb_card (by rw [hP₁_c, hN_card]; exact (hlt13.trans hlt_pN).ne)
        | exact not_orb_card (by rw [hP₂_c, hP_c]; exact hlt23.ne)
        | exact not_orb_card (by rw [hP₂_c, hQ_c]; exact hne_pq 2 (by decide))
        | exact not_orb_card (by rw [hP₂_c, hN_card]; exact (hlt23.trans hlt_pN).ne)
        | exact not_orb_card (by rw [hP_c, hQ_c]; exact hne_pq 3 (by decide))
        | exact not_orb_card (by rw [hP_c, hN_card]; exact hlt_pN.ne)
        | exact not_orb_card (by rw [hQ_c, hN_card]; exact hlt_qN.ne)
        | exact not_orb_of_isMulCommutative hP₁_comm hK_nonab'
        | exact not_orb_of_isMulCommutative hP₂_comm hK_nonab'
        | exact not_orb_of_isMulCommutative hQ_comm hK_nonab'
        | exact not_orb_card (by rw [hP_c]; exact Ne.symm hK_ne)
        | exact not_orb_card (Subgroup.card_lt_of_lt hK_ltN).ne')
  have hZ_c : Nat.card (Subgroup.center K) = p :=
    natCard_center_of_natCard_eq_cube_noncomm hp hK_c hK_nonab'
  let Z : Subgroup G := (Subgroup.center K).map K.subtype
  have hZ_c' : Nat.card Z = p := by rw [Subgroup.card_subtype, hZ_c]
  have hZ_norm : Z.Normal := center_map_normal
  have hZ_bot : Z ≠ ⊥ := (Subgroup.one_lt_card_iff_ne_bot Z).mp (hZ_c' ▸ hp.one_lt)
  have hZ_nsn : ¬ Z.IsSelfNormalizing := Subgroup.normal_not_isSelfNormalizing_of_ne_top <|
    (Subgroup.map_subtype_le _).trans_lt (hK_ltN.trans_le hNtop.lt_top.le) |>.ne
  have hK_pgrp : IsPGroup p K := IsPGroup.of_card hK_c
  have _ : Group.IsNilpotent K := hK_pgrp.isNilpotent
  have hsub : (∃ x : K, x ∉ Subgroup.center K ∧ orderOf x = p) → False :=
    fun ⟨x, hxn, hxo⟩ ↦ by
    let X : Subgroup G := (Subgroup.zpowers x).map K.subtype
    have hX_c : Nat.card X = p := by rw [Subgroup.card_subtype, Nat.card_zpowers, hxo]
    have hX_bot : X ≠ ⊥ := (Subgroup.one_lt_card_iff_ne_bot X).mp (hX_c ▸ hp.one_lt)
    have hX_nsn : ¬ X.IsSelfNormalizing :=
      (Group.mem_nonSelfNormalizingSubgroupsIn_iff.mp <|
        nsnIn_of_nilp_card (N := K) (Subgroup.map_subtype_le _) (hX_c ▸ hp.one_lt) <| by
          rw [hX_c, hK_c]; simpa using hlt13).2.2
    have hXZ : X ≠ Z := fun heq ↦ hxn <| by
      have hm : K.subtype x ∈ Z := heq ▸ Subgroup.mem_map_of_mem _ (Subgroup.mem_zpowers x)
      obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp hm
      exact K.subtype_injective hyx ▸ hy
    refine le_nsn_of_six hD ![Z, X, P₂, P, Q, N] (fun i ↦ ?_) (fun i j hij ↦ ?_)
    · fin_cases i <;> dsimp
      exacts [⟨hZ_bot, hZ_nsn⟩, ⟨hX_bot, hX_nsn⟩, ⟨hP₂_bot, hP₂_nsn⟩,
        ⟨hP_bot, hP_nsn⟩, ⟨hQ_bot, hQ_nsn⟩, ⟨hNbot, hN_nsn⟩]
    · fin_cases i <;> fin_cases j <;> dsimp at hij ⊢ <;> (first
        | exact absurd hij (by decide)
        | exact not_orb_norm hXZ
        | exact not_orb_card (by rw [hZ_c', hP₂_c]; simpa using hlt12.ne)
        | exact not_orb_card (by rw [hZ_c', hP_c]; simpa using hlt13.ne)
        | exact not_orb_card (by rw [hZ_c', hQ_c]; exact hpq)
        | exact not_orb_card (by rw [hZ_c', hN_card]; simpa using (hlt13.trans hlt_pN).ne)
        | exact not_orb_card (by rw [hX_c, hP₂_c]; simpa using hlt12.ne)
        | exact not_orb_card (by rw [hX_c, hP_c]; simpa using hlt13.ne)
        | exact not_orb_card (by rw [hX_c, hQ_c]; exact hpq)
        | exact not_orb_card (by rw [hX_c, hN_card]; simpa using (hlt13.trans hlt_pN).ne)
        | exact not_orb_card (by rw [hP₂_c, hP_c]; exact hlt23.ne)
        | exact not_orb_card (by rw [hP₂_c, hQ_c]; exact hne_pq 2 (by decide))
        | exact not_orb_card (by rw [hP₂_c, hN_card]; exact (hlt23.trans hlt_pN).ne)
        | exact not_orb_card (by rw [hP_c, hQ_c]; exact hne_pq 3 (by decide))
        | exact not_orb_card (by rw [hP_c, hN_card]; exact hlt_pN.ne)
        | exact not_orb_card (by rw [hQ_c, hN_card]; exact hlt_qN.ne))
  by_cases hp2 : p = 2
  · subst hp2
    have hK8 : Nat.card K = 8 := by rw [hK_c]; decide
    rcases IsPGroup.exists_noncentral_orderOf_eq_two_or_quaternion_of_natCard_eq_eight
        hK8 hK_nonab' with hex | ⟨_⟩
    · exact hsub hex
    · let ZQ : Subgroup G := Z ⊔ Q
      have hZ_c2 : Nat.card Z = 2 := hZ_c'
      have hZ_inf_Q : Z ⊓ Q = ⊥ := Subgroup.eq_bot_of_card_eq _ <| by
        have hd1 : Nat.card (Z ⊓ Q : Subgroup G) ∣ 2 :=
          hZ_c2 ▸ Subgroup.card_dvd_of_le inf_le_left
        have hd2 : Nat.card (Z ⊓ Q : Subgroup G) ∣ q :=
          hQ_c ▸ Subgroup.card_dvd_of_le inf_le_right
        have hcop : Nat.Coprime 2 q := Nat.prime_two.coprime_iff_not_dvd.mpr
          fun h ↦ hpq ((Nat.dvd_prime hq).mp h |>.resolve_left (by decide))
        exact Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2)
      have hZQ_c : Nat.card ZQ = 2 * q := by
        have hrel : Z.relIndex ZQ = q := by
          change Z.relIndex (Z ⊔ Q) = q
          rw [Subgroup.relIndex_sup_left, ← Subgroup.inf_relIndex_right, hZ_inf_Q,
            Subgroup.relIndex_bot_left, hQ_c]
        have h1 : Z.relIndex ZQ * ZQ.index = Z.index := Subgroup.relIndex_mul_index le_sup_left
        have h2 := ZQ.card_mul_index
        have h3 := Z.card_mul_index
        have hpos : 0 < ZQ.index := Subgroup.index_pos
        rw [hrel] at h1
        exact Nat.eq_of_mul_eq_mul_right hpos (by nlinarith [hZ_c2])
      have hZQ_bot : ZQ ≠ ⊥ := (Subgroup.one_lt_card_iff_ne_bot ZQ).mp <| by
        rw [hZQ_c]; nlinarith [hq.one_lt]
      have hZQ_nsn : ¬ ZQ.IsSelfNormalizing := fun hsn ↦ by
        have hnot := Subgroup.not_normalizer_le_of_sylow_normal hNtop Q₀
        change ¬ Subgroup.normalizer (Q : Set G) ≤ N at hnot
        have ⟨g, hg_norm, hg_notN⟩ : ∃ g ∈ Subgroup.normalizer (Q : Set G), g ∉ N := by
          by_contra h; push Not at h; exact hnot h
        have hg_norm_ZQ : g ∈ Subgroup.normalizer (ZQ : Set G) := by
          rw [Subgroup.mem_normalizer_iff_map_conj_eq]
          change (Z ⊔ Q).map (MulAut.conj g) = Z ⊔ Q
          rw [Subgroup.map_sup, Subgroup.Normal.map_conj_eq Z g,
            Subgroup.mem_normalizer_iff_map_conj_eq.mp hg_norm]
        have hg_ZQ : g ∈ ZQ := hsn.normalizer_eq ▸ hg_norm_ZQ
        have hZQ_leN : ZQ ≤ N := sup_le ((Subgroup.map_subtype_le _).trans hK_leN)
          (Subgroup.map_subtype_le _)
        exact hg_notN (hZQ_leN hg_ZQ)
      have hq3 : 3 ≤ q := by
        have := hq.two_le
        omega
      have hq4 : q ≠ 4 := fun h ↦ by rw [h] at hq; exact absurd hq (by decide)
      have hq8 : q ≠ 8 := fun h ↦ by rw [h] at hq; exact absurd hq (by decide)
      refine le_nsn_of_six hD ![Z, P₂, K, Q, ZQ, N] (fun i ↦ ?_) (fun i j hij ↦ ?_)
      · fin_cases i <;> dsimp
        exacts [⟨hZ_bot, hZ_nsn⟩, ⟨hP₂_bot, hP₂_nsn⟩, ⟨hK_bot, hK_nsn⟩,
          ⟨hQ_bot, hQ_nsn⟩, ⟨hZQ_bot, hZQ_nsn⟩, ⟨hNbot, hN_nsn⟩]
      · have hP₂_c4 : Nat.card P₂ = 4 := by rw [hP₂_c]; decide
        have hN_c8q : Nat.card N = 8 * q := by rw [hN_card]; norm_num
        fin_cases i <;> fin_cases j <;> dsimp at hij ⊢ <;> (first
          | exact absurd hij (by decide)
          | exact not_orb_card (by rw [hZ_c2, hP₂_c4]; decide)
          | exact not_orb_card (by rw [hZ_c2, hK8]; decide)
          | exact not_orb_card (by rw [hZ_c2, hQ_c]; omega)
          | exact not_orb_card (by rw [hZ_c2, hZQ_c]; omega)
          | exact not_orb_card (by rw [hZ_c2, hN_c8q]; omega)
          | exact not_orb_card (by rw [hP₂_c4, hK8]; decide)
          | exact not_orb_card (by rw [hP₂_c4, hQ_c]; omega)
          | exact not_orb_card (by rw [hP₂_c4, hZQ_c]; omega)
          | exact not_orb_card (by rw [hP₂_c4, hN_c8q]; omega)
          | exact not_orb_card (by rw [hK8, hQ_c]; omega)
          | exact not_orb_card (by rw [hK8, hZQ_c]; omega)
          | exact not_orb_card (by rw [hK8, hN_c8q]; omega)
          | exact not_orb_card (by rw [hQ_c, hZQ_c]; omega)
          | exact not_orb_card (by rw [hQ_c, hN_c8q]; omega)
          | exact not_orb_card (by rw [hZQ_c, hN_c8q]; omega))
  · exact hsub (IsPGroup.exists_noncentral_orderOf_eq_prime_of_natCard_eq_cube
      hp hp2 hK_c hK_nonab')

/-- Every finite group `G` with `Group.nonSelfNormalizingClassCount G = 5` has derived length at
most `3`. -/
theorem thm_dl {G : Type*} [Group G] [Finite G]
    (hD : Group.nonSelfNormalizingClassCount G = 5) : Group.derivedLength G ≤ 3 := by
  have hsolv : Group.IsSolvable G := thm_D5_isSolvable hD
  by_cases hcomm : IsMulCommutative G
  · exact (Group.derivedLength_le_one_iff_isMulCommutative.mpr hcomm).trans (by decide)
  let N := _root_.commutator G
  have hNbot : N ≠ ⊥ := fun hbot ↦ hcomm <| Group.derivedLength_le_one_iff_isMulCommutative.mp <|
    Group.derivedLength_le_iff.mpr (by rw [Subgroup.derivedSeries_one]; exact hbot)
  have hnt : Nontrivial G := not_subsingleton_iff_nontrivial.mp fun _ ↦ hcomm inferInstance
  have hNtop : N ≠ ⊤ := (Group.IsSolvable.commutator_lt_top_of_nontrivial G).ne
  have hN_dl : Group.derivedLength N ≤ 2 := by
    rcases remark_normal_cases hD hNtop with
      hZ | ⟨_, _, p, a, hp, ha, hN_eq⟩ | ⟨_, _, p, q, hp, hq, hpq, hN_eq⟩ |
        ⟨_, p, q, r, hp, hq, hr, hpq, hpr, hqr, hN_eq⟩
    · exact hZ.2.2
    · exact IsPGroup.derivedLength_le_two_of_natCard_eq_pow_le_five hp hN_eq ha
    · rcases hN_eq with hN_eq | hN_eq | hN_eq
      · have _ : Fact p.Prime := ⟨hp⟩
        have _ : Fact q.Prime := ⟨hq⟩
        obtain ⟨P₀⟩ : Nonempty (Sylow p N) := inferInstance
        obtain ⟨Q₀⟩ : Nonempty (Sylow q N) := inferInstance
        have hP₀_c : Nat.card (P₀ : Subgroup N) = p ^ 2 := sylow_card_of_eq_mul_prime hp
          (fun h ↦ hpq ((Nat.dvd_prime hq).mp (hp.dvd_of_dvd_pow h) |>.resolve_left hp.ne_one))
          hN_eq P₀
        have hQ₀_c : Nat.card (Q₀ : Subgroup N) = q ^ 2 := sylow_card_of_eq_mul_prime hq
          (fun h ↦ hpq.symm ((Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow h) |>.resolve_left
            hq.ne_one)) (by rw [hN_eq, mul_comm]) Q₀
        let P : Subgroup G := (P₀ : Subgroup N).map N.subtype
        let Q : Subgroup G := (Q₀ : Subgroup N).map N.subtype
        have hP_c : Nat.card P = p ^ 2 := by rw [Subgroup.card_subtype, hP₀_c]
        have hQ_c : Nat.card Q = q ^ 2 := by rw [Subgroup.card_subtype, hQ₀_c]
        obtain ⟨P₁, _, _, hP₁_c, hP₁_bot, hP₁_nsn⟩ :=
          exists_sylow_sub_nsn hp P₀ hP₀_c (by decide) (by decide : 1 < 2)
        obtain ⟨Q₁, _, _, hQ₁_c, hQ₁_bot, hQ₁_nsn⟩ :=
          exists_sylow_sub_nsn hq Q₀ hQ₀_c (by decide) (by decide : 1 < 2)
        have hP_comm : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq hP_c
        have hQ_comm : IsMulCommutative Q := IsPGroup.isMulCommutative_of_card_eq_prime_sq hQ_c
        have hP₁_comm : IsMulCommutative P₁ :=
          (isCyclic_of_prime_card (by simpa [pow_one] using hP₁_c)).isMulCommutative
        have hQ₁_comm : IsMulCommutative Q₁ :=
          (isCyclic_of_prime_card (by simpa [pow_one] using hQ₁_c)).isMulCommutative
        have hlt_p : p ^ 1 < p ^ 2 := Nat.pow_lt_pow_right hp.one_lt (by decide)
        have hlt_q : q ^ 1 < q ^ 2 := Nat.pow_lt_pow_right hq.one_lt (by decide)
        have hne_pk_ql {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : p ^ a ≠ q ^ b := fun heq ↦
          hpq ((Nat.dvd_prime hq).mp (hp.dvd_of_dvd_pow (heq ▸ dvd_pow_self p (by omega)))
            |>.resolve_left hp.ne_one)
        refine derivedLength_le_two_of_four_comm_nsn hD hNbot hNtop
          ⟨hP₁_bot, hP₁_nsn, hP₁_comm, by
            rw [hP₁_c, hN_eq]
            exact hlt_p.trans
              (lt_mul_of_one_lt_right (pow_pos hp.pos 2) (one_lt_pow₀ hq.one_lt (by decide)))⟩
          ⟨(Subgroup.one_lt_card_iff_ne_bot P).mp (hP_c ▸ one_lt_pow₀ hp.one_lt (by decide)),
            Subgroup.not_isSelfNormalizing_sylow_map_of_normal hNtop P₀, hP_comm, by
            rw [hP_c, hN_eq]
            exact lt_mul_of_one_lt_right (pow_pos hp.pos 2) (one_lt_pow₀ hq.one_lt (by decide))⟩
          ⟨hQ₁_bot, hQ₁_nsn, hQ₁_comm, by
            rw [hQ₁_c, hN_eq]
            exact hlt_q.trans
              (lt_mul_of_one_lt_left (pow_pos hq.pos 2) (one_lt_pow₀ hp.one_lt (by decide)))⟩
          ⟨(Subgroup.one_lt_card_iff_ne_bot Q).mp (hQ_c ▸ one_lt_pow₀ hq.one_lt (by decide)),
            Subgroup.not_isSelfNormalizing_sylow_map_of_normal hNtop Q₀, hQ_comm, by
            rw [hQ_c, hN_eq]
            exact lt_mul_of_one_lt_left (pow_pos hq.pos 2) (one_lt_pow₀ hp.one_lt (by decide))⟩
          (by rw [hP₁_c, hP_c]; exact hlt_p.ne)
          (by rw [hP₁_c, hQ₁_c]; exact hne_pk_ql (by decide) (by decide))
          (by rw [hP₁_c, hQ_c]; exact hne_pk_ql (by decide) (by decide))
          (by rw [hP_c, hQ₁_c]; exact hne_pk_ql (by decide) (by decide))
          (by rw [hP_c, hQ_c]; exact hne_pk_ql (by decide) (by decide))
          (by rw [hQ₁_c, hQ_c]; exact hlt_q.ne)
      · exact thm_dl_commutator_p3q hD hNbot hNtop hp hq hpq hN_eq
      · have _ : Fact p.Prime := ⟨hp⟩
        have _ : Fact q.Prime := ⟨hq⟩
        obtain ⟨S, hS_norm, hS_cases⟩ :=
          exists_normal_sylow_of_natCard_eq_prime_sq_mul_prime hp hq hpq hN_eq
        have hS_comm : IsMulCommutative S := hS_cases.elim
          (fun ⟨hSp, _⟩ ↦ IsPGroup.isMulCommutative_of_card_eq_prime_sq hSp)
          (fun ⟨hSq, _⟩ ↦ (isCyclic_of_prime_card hSq).isMulCommutative)
        have hQ_comm : IsMulCommutative (N ⧸ S) := hS_cases.elim
          (fun ⟨_, hQq⟩ ↦ (isCyclic_of_prime_card hQq).isMulCommutative)
          (fun ⟨_, hQp⟩ ↦ IsPGroup.isMulCommutative_of_card_eq_prime_sq hQp)
        have hcomm_le : _root_.commutator N ≤ S :=
          Subgroup.Normal.quotient_commutative_iff_commutator_le.mp hQ_comm
        have _ : IsMulCommutative (_root_.commutator N) := isMulCommutative_of_le hcomm_le hS_comm
        exact Group.derivedLength_le_two_iff_isMetabelian.mpr
          (Group.isMetabelian_iff_isMulCommutative_commutator.mpr inferInstance)
    · have _ : Group.IsSolvable N := lemma_N_nonsolv hD hNtop
      have _ : Fact p.Prime := ⟨hp⟩
      have _ : Fact q.Prime := ⟨hq⟩
      have _ : Fact r.Prime := ⟨hr⟩
      obtain ⟨P₀⟩ : Nonempty (Sylow p N) := inferInstance
      obtain ⟨Q₀⟩ : Nonempty (Sylow q N) := inferInstance
      obtain ⟨R₀⟩ : Nonempty (Sylow r N) := inferInstance
      have hP_ndvd : ¬ p ∣ q * r := fun h ↦ (hp.dvd_mul.mp h).elim
        (fun h1 ↦ hpq ((Nat.dvd_prime hq).mp h1 |>.resolve_left hp.ne_one))
        (fun h1 ↦ hpr ((Nat.dvd_prime hr).mp h1 |>.resolve_left hp.ne_one))
      have hQ_ndvd : ¬ q ∣ p ^ 2 * r := fun h ↦ (hq.dvd_mul.mp h).elim
        (fun h1 ↦ hpq.symm ((Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow h1) |>.resolve_left
          hq.ne_one))
        (fun h1 ↦ hqr ((Nat.dvd_prime hr).mp h1 |>.resolve_left hq.ne_one))
      have hR_ndvd : ¬ r ∣ p ^ 2 * q := fun h ↦ (hr.dvd_mul.mp h).elim
        (fun h1 ↦ hpr.symm ((Nat.dvd_prime hp).mp (hr.dvd_of_dvd_pow h1) |>.resolve_left
          hr.ne_one))
        (fun h1 ↦ hqr.symm ((Nat.dvd_prime hq).mp h1 |>.resolve_left hr.ne_one))
      have hP₀_c : Nat.card (P₀ : Subgroup N) = p ^ 2 :=
        sylow_card_of_eq_mul_prime hp hP_ndvd (by simpa [mul_assoc] using hN_eq) P₀
      have hQ₀_c : Nat.card (Q₀ : Subgroup N) = q := by
        simpa [pow_one] using
          sylow_card_of_eq_mul_prime (a := 1) hq hQ_ndvd (by rw [hN_eq]; ring) Q₀
      have hR₀_c : Nat.card (R₀ : Subgroup N) = r := by
        simpa [pow_one] using
          sylow_card_of_eq_mul_prime (a := 1) hr hR_ndvd (by rw [hN_eq]; ring) R₀
      let P : Subgroup G := (P₀ : Subgroup N).map N.subtype
      let Q : Subgroup G := (Q₀ : Subgroup N).map N.subtype
      let R : Subgroup G := (R₀ : Subgroup N).map N.subtype
      have hP_c : Nat.card P = p ^ 2 := by rw [Subgroup.card_subtype, hP₀_c]
      have hQ_c : Nat.card Q = q := by rw [Subgroup.card_subtype, hQ₀_c]
      have hR_c : Nat.card R = r := by rw [Subgroup.card_subtype, hR₀_c]
      obtain ⟨P₁, _, _, hP₁_c, hP₁_bot, hP₁_nsn⟩ :=
        exists_sylow_sub_nsn hp P₀ hP₀_c (by decide) (by decide : 1 < 2)
      have hP₁_comm : IsMulCommutative P₁ :=
        (isCyclic_of_prime_card (by simpa [pow_one] using hP₁_c)).isMulCommutative
      have hP_comm : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq hP_c
      have hQ_comm : IsMulCommutative Q := (isCyclic_of_prime_card hQ_c).isMulCommutative
      have hR_comm : IsMulCommutative R := (isCyclic_of_prime_card hR_c).isMulCommutative
      have hlt_p : p ^ 1 < p ^ 2 := Nat.pow_lt_pow_right hp.one_lt (by decide)
      have hne_p2 (t : ℕ) (ht : t.Prime) (hpt : p ≠ t) : p ^ 2 ≠ t := fun heq ↦
        hpt ((Nat.dvd_prime ht).mp (heq ▸ dvd_pow_self p (by decide)) |>.resolve_left hp.ne_one)
      have hp2_gt1 : 1 < p ^ 2 := one_lt_pow₀ hp.one_lt (by decide)
      have hqr_gt1 : 1 < q * r := one_lt_mul_of_lt_of_le hq.one_lt hr.pos
      have hP_lt : Nat.card P < Nat.card N := by
        rw [hP_c, hN_eq, mul_assoc]; exact lt_mul_of_one_lt_right (pow_pos hp.pos 2) hqr_gt1
      refine derivedLength_le_two_of_four_comm_nsn hD hNbot hNtop
        ⟨hP₁_bot, hP₁_nsn, hP₁_comm, lt_of_lt_of_le (by rw [hP₁_c, hP_c]; exact hlt_p) hP_lt.le⟩
        ⟨(Subgroup.one_lt_card_iff_ne_bot P).mp (hP_c ▸ hp2_gt1),
          Subgroup.not_isSelfNormalizing_sylow_map_of_normal hNtop P₀, hP_comm, hP_lt⟩
        ⟨(Subgroup.one_lt_card_iff_ne_bot Q).mp (hQ_c ▸ hq.one_lt),
          Subgroup.not_isSelfNormalizing_sylow_map_of_normal hNtop Q₀, hQ_comm, by
            rw [hQ_c, hN_eq]
            exact (lt_mul_of_one_lt_left hq.pos hp2_gt1).trans
              (lt_mul_of_one_lt_right (mul_pos (pow_pos hp.pos 2) hq.pos) hr.one_lt)⟩
        ⟨(Subgroup.one_lt_card_iff_ne_bot R).mp (hR_c ▸ hr.one_lt),
          Subgroup.not_isSelfNormalizing_sylow_map_of_normal hNtop R₀, hR_comm, by
            rw [hR_c, hN_eq]
            exact lt_mul_of_one_lt_left hr.pos (one_lt_mul_of_lt_of_le hp2_gt1 hq.pos)⟩
        (by rw [hP₁_c, hP_c]; exact hlt_p.ne)
        (by rw [hP₁_c, hQ_c]; simpa using hpq) (by rw [hP₁_c, hR_c]; simpa using hpr)
        (by rw [hP_c, hQ_c]; exact hne_p2 q hq hpq) (by rw [hP_c, hR_c]; exact hne_p2 r hr hpr)
        (by rw [hQ_c, hR_c]; exact hqr)
  have hshift := Group.derivedLength_derivedSeries (G := G) 1
  rw [Subgroup.derivedSeries_one] at hshift
  change Group.derivedLength N = Group.derivedLength G - 1 at hshift
  omega

/-- Theorem A: every finite group `G` with `Group.nonSelfNormalizingClassCount G = 5` is solvable
and has derived length at most `3`. -/
theorem thm_A {G : Type*} [Group G] [Finite G]
    (hD : Group.nonSelfNormalizingClassCount G = 5) :
    Group.IsSolvable G ∧ Group.derivedLength G ≤ 3 :=
  ⟨thm_D5_isSolvable hD, thm_dl hD⟩

/-! ### 5. Derived Length Corollary (Corollary 1) and Non-Vacuity Witness -/

private lemma cor_dl_aux.{u} :
    ∀ n : ℕ, 5 ≤ n → ∀ {G : Type u} [Group G] [Finite G] [Group.IsSolvable G],
      Group.nonSelfNormalizingClassCount G = n → Group.derivedLength G ≤ n - 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn G _ _ hsolv hD
    by_cases hn5 : n = 5
    · subst hn5
      exact thm_dl hD
    have hn6 : 6 ≤ n := by omega
    have hnt : Nontrivial G := not_subsingleton_iff_nontrivial.mp fun _ ↦ by
      rw [Group.nonSelfNormalizingClassCount_eq_zero_of_subsingleton] at hD
      omega
    obtain ⟨N, hNmin, _⟩ :=
      Subgroup.exists_isMinimalNormal_le_of_normal_of_ne_bot (K := (⊤ : Subgroup G)) top_ne_bot
    have hN_norm : N.Normal := hNmin.normal
    have hN_bot : N ≠ ⊥ := hNmin.ne_bot
    have _ : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hN_bot
    have hN_comm : IsMulCommutative N :=
      (PaperLib.Subgroup.IsMinimalNormal.isMulCommutative_or_isPerfect_and_center_eq_bot
        hNmin).resolve_right
        fun ⟨hperf, _⟩ ↦
          have _ : Group.IsPerfect N := hperf
          Group.IsPerfect.not_isSolvable N inferInstance
    by_cases hN_top : N = ⊤
    · have hG_comm : IsMulCommutative G := ⟨⟨fun x y ↦ congrArg Subtype.val
        (hN_comm.is_comm.comm ⟨x, hN_top ▸ Subgroup.mem_top x⟩
          ⟨y, hN_top ▸ Subgroup.mem_top y⟩)⟩⟩
      exact (Group.derivedLength_le_one_iff_isMulCommutative.mpr hG_comm).trans (by omega)
    let m := Group.nonSelfNormalizingClassCount (G ⧸ N)
    have hm_le : m ≤ n - 1 := by
      have hq := (lemma_D_quotient hN_bot hN_top).1.trans (lemma_D_quotient hN_bot hN_top).2
      omega
    have hQ_dl : Group.derivedLength (G ⧸ N) ≤ n - 3 := by
      by_cases hm3 : m ≤ 3
      · exact (prop_D_le_three_derivedLength_le_two hm3).trans (by omega)
      · by_cases hm4 : m = 4
        · rcases prop_D_0_4.2.2.2 hm4 inferInstance with hle2 | he
          · exact hle2.trans (by omega)
          · obtain ⟨e⟩ := he
            rw [e.derivedLength_eq, sl2_zmod3_properties.2.2]
            omega
        · have h5m : 5 ≤ m := by omega
          exact (ih m (by omega) h5m rfl).trans (by omega)
    have hQ_bot : Subgroup.derivedSeries (G ⧸ N) (n - 3) = ⊥ :=
      Group.derivedLength_le_iff.mp hQ_dl
    have hser_le : Subgroup.derivedSeries G (n - 3) ≤ N :=
      (Subgroup.derivedSeries_quotient_eq_bot_iff N (n - 3)).mp hQ_bot
    have hser_comm : Subgroup.derivedSeries G (n - 2) = ⊥ := by
      rw [show n - 2 = (n - 3) + 1 by omega, Subgroup.derivedSeries_succ]
      refine le_bot_iff.mp (Subgroup.commutator_le.mpr fun a ha b hb ↦ Subgroup.mem_bot.mpr ?_)
      exact commutatorElement_eq_one_iff_mul_comm.mpr <|
        congrArg Subtype.val (hN_comm.is_comm.comm ⟨a, hser_le ha⟩ ⟨b, hser_le hb⟩)
    exact Group.derivedLength_le_iff.mpr hser_comm

/-- If `G` is a solvable finite group with `Group.nonSelfNormalizingClassCount G = n` for
`5 ≤ n`, then `Group.derivedLength G ≤ n - 2`. -/
theorem cor_dl {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] {n : ℕ}
    (hn : 5 ≤ n) (hD : Group.nonSelfNormalizingClassCount G = n) :
    Group.derivedLength G ≤ n - 2 :=
  cor_dl_aux n hn hD

/-- Non-vacuity witness for `thm_A` (`Multiplicative (ZMod 64)`). -/
theorem thm_A_nonvacuous :
    ∃ (G : Type) (_ : Group G) (_ : Finite G),
      Group.nonSelfNormalizingClassCount G = 5 ∧ Group.IsSolvable G ∧ Group.derivedLength G ≤ 3 :=
  ⟨Multiplicative (ZMod 64), inferInstance, inferInstance,
    multiplicative_zmod_64_nonSelfNormalizingClassCount⟩

end Papers.arxiv_2502_14480
