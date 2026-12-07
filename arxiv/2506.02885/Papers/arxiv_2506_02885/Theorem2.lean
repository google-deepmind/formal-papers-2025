module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangtao Shi, Fanjie Xu, Na Li, "On an
   extension of Shlyk's theorem", arXiv:2506.02885, https://arxiv.org/abs/2506.02885v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.Sylow
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.SetTheory.Cardinal.NatCard
public import Papers.arxiv_2506_02885.Defs

import PaperLib.GroupTheory.Finite.Carter
import PaperLib.GroupTheory.Finite.CoprimeComplement
import PaperLib.GroupTheory.Finite.Hall.PiGroup
import PaperLib.GroupTheory.Finite.ProjectiveGeneralLinear
import PaperLib.GroupTheory.Finite.ThompsonComplement
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.IndexNormal
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.Determinant
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Nilpotency of the Intersection of Non-Nilpotent Maximal Subgroups Containing a Sylow Normalizer

This module formalizes Section 2 and Theorem 1.2 of Jiangtao Shi,
Fanjie Xu, and Na Li, *"On an extension of Shlyk's theorem"* (`arXiv:2506.02885v2`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`): in any finite non-solvable
group $G$, the intersection `sylowNormalizerMaximalInf G` of all non-nilpotent maximal subgroups
of $G$ containing the normalizer of some Sylow subgroup is a proper nilpotent subgroup of $G$.

In addition to proving the cited Shi–Xu theorem on the existence of a non-nilpotent maximal
subgroup containing a Sylow normalizer by strong induction via Thompson's odd nilpotent maximal
subgroup theorem (`Group.isSolvable_of_isCoatom_of_isNilpotent_of_odd_natCard`) and coprime
quotient normalizer transport (`Subgroup.normalizer_map_quotient_of_isPiGroup_compl`), this module
gives a sharp two-case repair for Section 2 lines 162 and 173–175 and exhibits an intended-domain
joint witness on `PGL(2, ZMod 7) × Multiplicative (ZMod 5)` (a non-solvable finite group admitting
a nilpotent maximal subgroup where `sylowNormalizerMaximalInf` is a nontrivial proper nilpotent
subgroup of order $5$).

## Main declarations (`Papers.arxiv_2506_02885`)

* `sylow_inf_sylowNormalizerMaximalInf_normal_or_exists_isCoatom_isNilpotent`:
  Section 2 claim (lines 146–151).
* `sylow_le_isCoatom_isNilpotent_of_normal`: Section 2 Case (1) (lines 156–157).
* `even_natCard_of_isCoatom_of_isNilpotent_of_not_isSolvable`: nilpotent coatoms have even order.
* `sylow_two_of_isCoatom_of_isNilpotent_of_not_isSolvable`: Sylow $2$-subgroups of nilpotent
  maximal subgroups are self-normalizing Sylow $2$-subgroups of $G$ (lines 164–167).
* `exists_conj_eq_of_isCoatom_of_isNilpotent_of_not_isSolvable`: all nilpotent maximal subgroups
  of a finite non-solvable group are conjugate (lines 169–170).
* `shi_xu_exists_coatom_not_isNilpotent_sylow_normalizer_le`: Shi–Xu theorem (line 141).
* `sylowNormalizerMaximalInf_lt_top`: properness of `sylowNormalizerMaximalInf G`.
* `forall_sylow_normal_of_no_isCoatom_isNilpotent`,
  `exists_sylow_family_le_isCoatom_isNilpotent_of_nonempty`:
  two-case sharp repair of Section 2 lines 162 and 173–175.
* `isNilpotent_sylowNormalizerMaximalInf`, `sylowNormalizerMaximalInf_lt_top_and_isNilpotent`:
  Theorem 1.2.
* `not_isSolvable_pgl2_f7_prod_zmod_five`, `exists_isCoatom_isNilpotent_pgl2_f7_prod_zmod_five`,
  `sylowNormalizerMaximalInf_pgl2_f7_prod_zmod_five`,
  `sylowNormalizerMaximalInf_pgl2_f7_prod_zmod_five_witness`:
  intended-domain joint witness on `PGL(2, ZMod 7) × Multiplicative (ZMod 5)`.

## Source correspondence

* `On_an_extension_of_Shlyk__theorem.tex`:
  - Section 1, lines 128–129, and Section 2, lines 141–175.

## Formalization Notes

* `On_an_extension_of_Shlyk__theorem.tex` (`arXiv:2506.02885v2`),
  Section 2, lines 162 and 173–175: Case (1) (lines 156–157) invokes an arbitrary nilpotent
  maximal subgroup $T$ without establishing existence, and line 162 concludes unconditionally that
  every Sylow subgroup of $N$ is contained in some nilpotent maximal subgroup of $G$; lines
  173–175 similarly choose a nilpotent maximal subgroup $R$ containing a Sylow subgroup $P_{i0}$
  for each prime divisor $p_i$ of $|N|$. When $G$ has no nilpotent maximal subgroups at all (as
  witnessed by $A_5 \times Z_7$ in `Papers.arxiv_2506_02885.Examples`), neither $T$ nor $R$
  exists. The sharp repair splits on whether a nilpotent maximal subgroup of $G$ exists: when none
  exists, the Section 2 claim forces every Sylow subgroup of $N$ to be normal in $G$ (and hence
  in $N$); when at least one exists, conjugacy of nilpotent maximal subgroups places one Sylow
  subgroup of $N$ for every prime into a single nilpotent maximal subgroup $R$.
-/

public section

namespace Papers.arxiv_2506_02885

open scoped MatrixGroups Pointwise

section Helpers

private lemma exists_le_isCoatom_of_lt_top {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} (hH : H < ⊤) : ∃ M : Subgroup G, H ≤ M ∧ IsCoatom M := by
  let S : Set (Subgroup G) := {M : Subgroup G | H ≤ M ∧ M < ⊤}
  obtain ⟨M, ⟨hHM, hM_lt⟩, hmax⟩ := (Set.toFinite S).exists_maximal ⟨H, le_rfl, hH⟩
  refine ⟨M, hHM, ⟨hM_lt.ne, fun K hMK ↦ ?_⟩⟩
  by_contra hK_ne
  exact hMK.not_ge (hmax ⟨hHM.trans hMK.le, lt_top_iff_ne_top.mpr hK_ne⟩ hMK.le)

private lemma sylow_card_gt_one_of_dvd {G : Type*} [Group G] [Finite G]
    {p : ℕ} [hp : Fact p.Prime] (P : Sylow p G) (hdvd : p ∣ Nat.card G) :
    1 < Nat.card (P : Subgroup G) := by
  rw [P.card_eq_multiplicity]
  exact one_lt_pow₀ hp.out.one_lt (hp.out.factorization_pos_of_dvd Nat.card_pos.ne' hdvd).ne'

private lemma natCard_dvd_of_prime_pow_dvd {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ∣ a → p ^ a.factorization p ∣ b) : a ∣ b := by
  refine (Nat.factorization_le_iff_dvd ha hb).mp fun p ↦ ?_
  by_cases hp : p.Prime ∧ p ∣ a
  · exact (hp.1.pow_dvd_iff_le_factorization hb).mp (h p hp.1 hp.2)
  · rw [not_and] at hp
    have hzero : a.factorization p = 0 := if hp' : p.Prime
      then Nat.factorization_eq_zero_of_not_dvd (hp hp')
      else Nat.factorization_eq_zero_of_not_prime a hp'
    rw [hzero]; exact Nat.zero_le _

private noncomputable def sylowSubgroupOfNormal {G : Type*} [Group G] [Finite G]
    {N : Subgroup G} [N.Normal] {p : ℕ} [Fact p.Prime] (P : Sylow p G) : Sylow p N :=
  have hpK : IsPGroup p ((P : Subgroup G).subgroupOf N) :=
    P.isPGroup.comap_of_ker_isPGroup N.subtype
      (IsPGroup.ker_isPGroup_of_injective Subtype.coe_injective)
  have hrel : (P : Subgroup G).relIndex N =
      (P : Subgroup G).relIndex ((P : Subgroup G) ⊔ N) := by
    refine Nat.mul_right_cancel (Nat.card_pos (α := P)) ?_
    calc (P : Subgroup G).relIndex N * Nat.card P
        = (P : Subgroup G).relIndex N *
            (N.relIndex (P : Subgroup G) * Nat.card ↥(N ⊓ (P : Subgroup G))) := by
          rw [N.relIndex_mul_card (P : Subgroup G)]
      _ = N.relIndex (P : Subgroup G) *
            ((P : Subgroup G).relIndex N * Nat.card ↥((P : Subgroup G) ⊓ N)) := by
          rw [inf_comm, Nat.mul_left_comm]
      _ = N.relIndex ((P : Subgroup G) ⊔ N) * Nat.card ↥(N ⊓ ((P : Subgroup G) ⊔ N)) := by
          rw [(P : Subgroup G).relIndex_mul_card N, Subgroup.relIndex_sup_right,
            inf_of_le_left le_sup_right]
      _ = Nat.card ↥((P : Subgroup G) ⊔ N) := N.relIndex_mul_card ((P : Subgroup G) ⊔ N)
      _ = (P : Subgroup G).relIndex ((P : Subgroup G) ⊔ N) *
            Nat.card ↥((P : Subgroup G) ⊓ ((P : Subgroup G) ⊔ N)) :=
          ((P : Subgroup G).relIndex_mul_card ((P : Subgroup G) ⊔ N)).symm
      _ = (P : Subgroup G).relIndex ((P : Subgroup G) ⊔ N) * Nat.card P := by
          rw [inf_of_le_left le_sup_left]
  hpK.toSylow fun hdvd ↦ by
    have hdvd' : p ∣ (P : Subgroup G).relIndex N := hdvd
    rw [hrel] at hdvd'
    exact P.not_dvd_index (hdvd'.trans (Subgroup.relIndex_dvd_index_of_le le_sup_left))

private lemma isSolvable_of_isCoatom_of_isNilpotent_of_sylow_two_normal
    {G : Type*} [Group G] [Finite G] {L : Subgroup G} (hL : IsCoatom L)
    (hL_nil : Group.IsNilpotent L) (hL_even : Even (Nat.card L)) (Q : Sylow 2 L)
    (hK_norm : ((Q : Subgroup L).map L.subtype).Normal) : Group.IsSolvable G := by
  let K : Subgroup G := (Q : Subgroup L).map L.subtype
  have hK_le : K ≤ L := by rintro _ ⟨q, _, rfl⟩; exact q.2
  let π := QuotientGroup.mk' K
  let f : L →* G ⧸ K := π.comp L.subtype
  have hrange : f.range = L.map π := by ext q; simp [f, Subgroup.mem_map]
  have hker : f.ker = (Q : Subgroup L) := by
    ext ⟨l, hl⟩
    change π l = 1 ↔ (⟨l, hl⟩ : L) ∈ (Q : Subgroup L)
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    refine ⟨fun ⟨⟨q, hqL⟩, hqQ, hql⟩ ↦ ?_, fun hq ↦ ⟨⟨l, hl⟩, hq, rfl⟩⟩
    exact (Subtype.ext hql.symm : (⟨l, hl⟩ : L) = ⟨q, hqL⟩) ▸ hqQ
  have hLbar_nil : Group.IsNilpotent ↥(L.map π) :=
    (Group.isNilpotent_congr (MulEquiv.subgroupCongr hrange)).mp
      (Group.nilpotent_of_surjective f.rangeRestrict f.rangeRestrict_surjective)
  have hLbar_odd : Odd (Nat.card ↥(L.map π)) := by
    rw [← hrange, ← Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv, hker,
      ← Subgroup.index_eq_card]
    have h2_dvd_Q : 2 ∣ Nat.card (Q : Subgroup L) := by
      rw [Q.card_eq_multiplicity]
      exact dvd_pow_self 2 (Nat.prime_two.factorization_pos_of_dvd Nat.card_pos.ne'
        (even_iff_two_dvd.mp hL_even)).ne'
    have h2_ndvd : ¬ 2 ∣ (Q : Subgroup L).index := fun h ↦
      Nat.prime_two.not_dvd_one ((Nat.dvd_gcd h2_dvd_Q h).trans Q.card_coprime_index.dvd)
    exact Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp h2_ndvd)
  have _ : Group.IsSolvable (G ⧸ K) := Group.isSolvable_of_isCoatom_of_isNilpotent_of_odd_natCard
    (Subgroup.isCoatom_map_quotient hK_le hL) hLbar_nil hLbar_odd
  have _ : Group.IsNilpotent K := (Q.isPGroup.map L.subtype).isNilpotent
  exact Group.isSolvable_of_ker_le_range K.subtype π
    (by rw [QuotientGroup.ker_mk', Subgroup.range_subtype])

private lemma conj_map_eq_self_of_normal {G : Type*} [Group G] {H : Subgroup G}
    (hH : H.Normal) (g : G) : H.map (MulAut.conj g : G →* G) = H :=
  Subgroup.ext fun x ↦ ⟨fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hH.conj_mem _ hy g,
    fun hx ↦ ⟨g⁻¹ * x * g, by simpa [mul_assoc] using hH.conj_mem x hx g⁻¹,
      by change g * (g⁻¹ * x * g) * g⁻¹ = x; group⟩⟩

end Helpers

section Section2

/-- **Section 2 Claim (lines 146–151)**: for every Sylow $p$-subgroup $P$ of a finite group $G$,
either $P \sqcap N \trianglelefteq G$ or there exists a nilpotent maximal subgroup $M$ of $G$
containing $N_G(P \sqcap N)$, where $N = \mathrm{sylowNormalizerMaximalInf}(G)$. -/
theorem sylow_inf_sylowNormalizerMaximalInf_normal_or_exists_isCoatom_isNilpotent
    {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (P : Sylow p G) :
    ((P : Subgroup G) ⊓ sylowNormalizerMaximalInf G).Normal ∨
      ∃ M : Subgroup G, IsCoatom M ∧ Group.IsNilpotent M ∧
        Subgroup.normalizer
          (((P : Subgroup G) ⊓ sylowNormalizerMaximalInf G : Subgroup G) : Set G) ≤ M := by
  let N := sylowNormalizerMaximalInf G
  by_contra h
  rw [not_or] at h
  rcases h with ⟨hnot_norm, hno_nil⟩
  let H := Subgroup.normalizer (((P : Subgroup G) ⊓ N : Subgroup G) : Set G)
  have hnormP_le_H : Subgroup.normalizer (P : Set G) ≤ H := by
    intro g hg
    rw [← P.coe_coe, Subgroup.mem_normalizer_iff] at hg
    rw [Subgroup.mem_normalizer_iff]
    intro x
    exact and_congr (hg x) (Subgroup.mem_normalizer_iff.mp
      (Subgroup.normalizer_eq_top_iff.mpr (inferInstance : N.Normal) ▸ Subgroup.mem_top g) x)
  have hfrat := Sylow.normalizer_sup_eq_top (sylowSubgroupOfNormal (N := N) P)
  have hmap : ((sylowSubgroupOfNormal (N := N) P : Subgroup N)).map N.subtype =
      (P : Subgroup G) ⊓ N := Subgroup.subgroupOf_map_subtype (P : Subgroup G) N
  rw [hmap] at hfrat
  obtain ⟨K, hHK, hK_coat⟩ := exists_le_isCoatom_of_lt_top
    (lt_top_iff_ne_top.mpr (mt Subgroup.normalizer_eq_top_iff.mp hnot_norm))
  have hK_not_nil : ¬ Group.IsNilpotent K := fun hnil ↦ hno_nil ⟨K, hK_coat, hnil, hHK⟩
  have hN_le_K : N ≤ K :=
    sylowNormalizerMaximalInf_le hK_coat hK_not_nil P (hnormP_le_H.trans hHK)
  exact hK_coat.1 (top_unique (by rw [← (hfrat : H ⊔ N = ⊤)]; exact sup_le hHK hN_le_K))

/-- **Section 2 Case (1) (lines 156–157)**: in a finite non-solvable group $G$, any normal
$p$-subgroup $Q \trianglelefteq G$ is contained in every nilpotent maximal subgroup $T$ of $G$. -/
theorem sylow_le_isCoatom_isNilpotent_of_normal
    {G : Type*} [Group G] [Finite G] (hG : ¬ Group.IsSolvable G)
    {p : ℕ} [Fact p.Prime] {Q : Subgroup G} (hQp : IsPGroup p Q) [Q.Normal]
    {T : Subgroup G} (hT : IsCoatom T) (hT_nil : Group.IsNilpotent T) : Q ≤ T := by
  by_contra hnot
  have htop : T ⊔ Q = ⊤ :=
    hT.2 _ (lt_of_le_not_ge le_sup_left fun h ↦ hnot (le_sup_right.trans h))
  let π := QuotientGroup.mk' Q
  have hsurj : Function.Surjective (π.comp T.subtype) := fun y ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Q y
    obtain ⟨t, ht, q, hq, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp (htop ▸ Subgroup.mem_top g)
    have hq1 : π q = 1 := (QuotientGroup.eq_one_iff q).mpr hq
    refine ⟨⟨t, ht⟩, ?_⟩
    change π t = π (t * q)
    rw [map_mul, hq1, mul_one]
  have _ : Group.IsSolvable (G ⧸ Q) := Group.isSolvable_of_surjective hsurj
  have _ : Group.IsNilpotent Q := hQp.isNilpotent
  exact hG (Group.isSolvable_of_ker_le_range Q.subtype π
    (by rw [QuotientGroup.ker_mk', Subgroup.range_subtype]))

/-- Every nilpotent maximal subgroup $L$ of a finite non-solvable group $G$ has even order. -/
theorem even_natCard_of_isCoatom_of_isNilpotent_of_not_isSolvable
    {G : Type*} [Group G] [Finite G] (hG : ¬ Group.IsSolvable G)
    {L : Subgroup G} (hL : IsCoatom L) (hL_nil : Group.IsNilpotent L) : Even (Nat.card L) :=
  by_contra fun hnot ↦ hG (Group.isSolvable_of_isCoatom_of_isNilpotent_of_odd_natCard
    hL hL_nil (Nat.not_even_iff_odd.mp hnot))

/-- **Section 2 (lines 164–167)**: if $L$ is a nilpotent maximal subgroup of a finite non-solvable
group $G$ and $Q \in \mathrm{Syl}_2(L)$, then $Q$ (viewed as a subgroup of $G$) is a non-normal
Sylow $2$-subgroup of $G$ whose normalizer in $G$ equals $L$. -/
theorem sylow_two_of_isCoatom_of_isNilpotent_of_not_isSolvable
    {G : Type*} [Group G] [Finite G] (hG : ¬ Group.IsSolvable G)
    {L : Subgroup G} (hL : IsCoatom L) (hL_nil : Group.IsNilpotent L) (Q : Sylow 2 L) :
    ∃ QG : Sylow 2 G,
      (QG : Subgroup G) = (Q : Subgroup L).map L.subtype ∧
      ¬ (QG : Subgroup G).Normal ∧ Subgroup.normalizer (QG : Set G) = L := by
  have hL_even := even_natCard_of_isCoatom_of_isNilpotent_of_not_isSolvable hG hL hL_nil
  let K : Subgroup G := (Q : Subgroup L).map L.subtype
  obtain ⟨Q₀, hKQ₀⟩ := IsPGroup.exists_le_sylow (Q.isPGroup.map L.subtype)
  have hK_not_norm : ¬ K.Normal := fun hKn ↦
    hG (isSolvable_of_isCoatom_of_isNilpotent_of_sylow_two_normal hL hL_nil hL_even Q hKn)
  have hQ_norm : (Q : Subgroup L).Normal := by
    have _ : Group.IsNilpotent L := hL_nil
    exact Sylow.normal_of_normalizerCondition Group.normalizerCondition_of_isNilpotent Q
  have hL_le_norm : L ≤ Subgroup.normalizer (K : Set G) := by
    rw [Subgroup.le_normalizer_iff]
    rintro l hl _ ⟨q, hq, rfl⟩
    exact ⟨⟨l, hl⟩ * q * ⟨l, hl⟩⁻¹, hQ_norm.conj_mem q hq ⟨l, hl⟩, rfl⟩
  have hK_eq_Q₀ : K = (Q₀ : Subgroup G) := by
    by_contra hne
    have _ : Group.IsNilpotent (Q₀ : Subgroup G) := Q₀.isPGroup.isNilpotent
    obtain ⟨x, ⟨hxQ₀, hx_norm⟩, hx_not_K⟩ := IsConcreteLE.exists_of_lt
      (Subgroup.lt_inf_normalizer_of_isNilpotent (lt_of_le_of_ne hKQ₀ hne))
    have hx_not_L : x ∉ L := fun hxL ↦ by
      let Hx : Subgroup L := Subgroup.zpowers ⟨x, hxL⟩
      have hsub : Hx.map L.subtype ≤ (Q₀ : Subgroup G) := by
        rw [Subgroup.map_le_iff_le_comap, Subgroup.zpowers_le]; exact hxQ₀
      have hHx_p : IsPGroup 2 Hx := by
        have h := (Q₀.isPGroup.to_le hsub).comap_of_injective L.subtype L.subtype_injective
        rwa [Subgroup.comap_map_eq_self_of_injective L.subtype_injective] at h
      obtain ⟨Q', hHxQ'⟩ := IsPGroup.exists_le_sylow hHx_p
      obtain ⟨l, hl⟩ := MulAction.exists_smul_eq L Q Q'
      have hQ'_eq : (Q' : Subgroup L) = (Q : Subgroup L) := by
        rw [← hl, Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]
        exact conj_map_eq_self_of_normal hQ_norm l
      exact hx_not_K ⟨⟨x, hxL⟩, hQ'_eq ▸ hHxQ' (Subgroup.mem_zpowers _), rfl⟩
    exact hK_not_norm (Subgroup.normalizer_eq_top_iff.mp
      (hL.2 _ (lt_of_le_not_ge hL_le_norm fun h ↦ hx_not_L (h hx_norm))))
  have hnorm_eq : Subgroup.normalizer (K : Set G) = L := by
    by_contra hne
    exact hK_not_norm (Subgroup.normalizer_eq_top_iff.mp
      (hL.2 _ (lt_of_le_of_ne hL_le_norm (Ne.symm hne))))
  exact ⟨Q₀, hK_eq_Q₀.symm, by simpa [← hK_eq_Q₀] using hK_not_norm,
    by simpa [← Q₀.coe_coe, ← hK_eq_Q₀] using hnorm_eq⟩

/-- **Section 2 (lines 169–170)**: all nilpotent maximal subgroups of a finite non-solvable group
$G$ are conjugate in $G$. -/
theorem exists_conj_eq_of_isCoatom_of_isNilpotent_of_not_isSolvable
    {G : Type*} [Group G] [Finite G] (hG : ¬ Group.IsSolvable G)
    {L₁ L₂ : Subgroup G} (hL₁ : IsCoatom L₁) (hL₁_nil : Group.IsNilpotent L₁)
    (hL₂ : IsCoatom L₂) (hL₂_nil : Group.IsNilpotent L₂) :
    ∃ g : G, MulAut.conj g • L₁ = L₂ := by
  obtain ⟨Q₁⟩ := (inferInstance : Nonempty (Sylow 2 L₁))
  obtain ⟨Q₂⟩ := (inferInstance : Nonempty (Sylow 2 L₂))
  obtain ⟨QG₁, -, -, hnorm₁⟩ :=
    sylow_two_of_isCoatom_of_isNilpotent_of_not_isSolvable hG hL₁ hL₁_nil Q₁
  obtain ⟨QG₂, -, -, hnorm₂⟩ :=
    sylow_two_of_isCoatom_of_isNilpotent_of_not_isSolvable hG hL₂ hL₂_nil Q₂
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G QG₁ QG₂
  refine ⟨g, ?_⟩
  rw [← hnorm₁, ← hnorm₂, ← hg, ← QG₁.coe_coe, ← (g • QG₁).coe_coe, Sylow.coe_subgroup_smul]
  change (Subgroup.normalizer (QG₁ : Set G)).map (MulAut.conj g).toMonoidHom =
    Subgroup.normalizer ((QG₁ : Subgroup G).map (MulAut.conj g).toMonoidHom : Set G)
  exact Subgroup.map_equiv_normalizer_eq (QG₁ : Subgroup G) (MulAut.conj g)

private lemma shi_xu_exists_coatom_aux :
    ∀ (n : ℕ) {G : Type*} [Group G] [Finite G], Nat.card G = n → ¬ Group.IsSolvable G →
      ∃ M : Subgroup G, IsCoatom M ∧ ¬ Group.IsNilpotent M ∧
        ∃ (p : ℕ) (_ : Fact p.Prime) (P : Sylow p G), Subgroup.normalizer (P : Set G) ≤ M := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ hcard hG
    by_contra hnone
    have h_all_nil : ∀ M : Subgroup G, IsCoatom M →
        (∃ (p : ℕ) (_ : Fact p.Prime) (P : Sylow p G), Subgroup.normalizer (P : Set G) ≤ M) →
        Group.IsNilpotent M := fun M hM hex ↦ by_contra fun hnot ↦ hnone ⟨M, hM, hnot, hex⟩
    by_cases hnorm : ∃ (p : ℕ) (_ : Fact p.Prime) (P : Sylow p G),
        p ∣ Nat.card G ∧ (P : Subgroup G).Normal
    · rcases hnorm with ⟨p, hp, P, hp_dvd, hP_norm⟩
      let K : Subgroup G := (P : Subgroup G)
      have _ : K.Normal := hP_norm
      have hq_lt : Nat.card (G ⧸ K) < n := by
        rw [← hcard, ← K.index_eq_card, ← K.index_mul_card]
        exact lt_mul_of_one_lt_right Subgroup.index_pos (sylow_card_gt_one_of_dvd P hp_dvd)
      have hq_not_solv : ¬ Group.IsSolvable (G ⧸ K) := fun _ ↦ by
        have _ : Group.IsNilpotent K := P.isPGroup.isNilpotent
        exact hG (Group.isSolvable_of_ker_le_range K.subtype (QuotientGroup.mk' K)
          (by rw [QuotientGroup.ker_mk', Subgroup.range_subtype]))
      obtain ⟨Mbar, hMbar_coat, hMbar_not_nil, q, hq, Qbar, hQbar_le⟩ :=
        ih (Nat.card (G ⧸ K)) hq_lt rfl hq_not_solv
      let π := QuotientGroup.mk' K
      have hQbar_not_norm : ¬ (Qbar : Subgroup (G ⧸ K)).Normal := fun hQn ↦
        hMbar_coat.1 (top_unique ((Subgroup.normalizer_eq_top_iff.mpr hQn) ▸ hQbar_le))
      have hQbar_gt_one : 1 < Nat.card (Qbar : Subgroup (G ⧸ K)) :=
        (Subgroup.one_lt_card_iff_ne_bot _).mpr fun hbot ↦
          hQbar_not_norm (hbot ▸ inferInstance)
      have hq_dvd_Qbar : q ∣ Nat.card (Qbar : Subgroup (G ⧸ K)) := by
        rw [Qbar.card_eq_multiplicity] at hQbar_gt_one ⊢
        exact dvd_pow_self q fun h0 ↦ absurd (h0 ▸ hQbar_gt_one : 1 < q ^ 0) (by simp)
      have hq_ne_p : q ≠ p := fun hqp ↦ P.not_dvd_index (hqp ▸ (by
        rw [K.index_eq_card]
        exact hq_dvd_Qbar.trans (Qbar : Subgroup (G ⧸ K)).card_subgroup_dvd_card))
      let H : Subgroup G := (Qbar : Subgroup (G ⧸ K)).comap π
      have hKH : K ≤ H := fun k hk ↦ by
        have hk1 : π k = 1 := (QuotientGroup.eq_one_iff k).mpr hk
        change π k ∈ (Qbar : Subgroup (G ⧸ K))
        rw [hk1]; exact Subgroup.one_mem _
      obtain ⟨QH⟩ := (inferInstance : Nonempty (Sylow q H))
      let Q₀ : Subgroup G := (QH : Subgroup H).map H.subtype
      have hH_card : Nat.card H = Nat.card K * Nat.card (Qbar : Subgroup (G ⧸ K)) := by
        let f : H →* (Qbar : Subgroup (G ⧸ K)) :=
          (π.comp H.subtype).codRestrict (Qbar : Subgroup (G ⧸ K)) fun ⟨_, hh⟩ ↦ hh
        have hf_surj : Function.Surjective f := fun ⟨y, hy⟩ ↦ by
          obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K y; exact ⟨⟨g, hy⟩, rfl⟩
        have hf_ker : f.ker = K.subgroupOf H := by
          ext ⟨h, _⟩
          refine ⟨fun hker ↦ (QuotientGroup.eq_one_iff h).mp (congrArg Subtype.val hker),
            fun hk ↦ Subtype.ext ((QuotientGroup.eq_one_iff h).mpr hk)⟩
        have hmul := f.ker.card_mul_index
        rw [f.ker.index_eq_card,
          Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv,
          hf_ker, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKH).toEquiv] at hmul
        exact hmul.symm
      have hG_card_eq : Nat.card G = Nat.card (G ⧸ K) * Nat.card K := by
        rw [← K.index_eq_card]; exact K.index_mul_card.symm
      have hq_ndvd_K : ¬ q ∣ Nat.card K := fun hdvd ↦ by
        rw [P.card_eq_multiplicity] at hdvd
        exact hq_ne_p (((Nat.dvd_prime hp.out).mp (hq.out.dvd_of_dvd_pow hdvd)).resolve_left
          hq.out.ne_one)
      have hK0 : (Nat.card K).factorization q = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hq_ndvd_K
      have hfact_q : (Nat.card H).factorization q = (Nat.card G).factorization q := by
        rw [hH_card, hG_card_eq, Nat.factorization_mul Nat.card_pos.ne' Nat.card_pos.ne',
          Nat.factorization_mul Nat.card_pos.ne' Nat.card_pos.ne', Finsupp.coe_add,
          Finsupp.coe_add, Pi.add_apply, Pi.add_apply, hK0, zero_add, add_zero,
          Qbar.card_eq_multiplicity, hq.out.factorization_pow, Finsupp.single_eq_same]
      have hQ₀_card : Nat.card Q₀ = q ^ (Nat.card G).factorization q := by
        rw [Nat.card_congr ((QH : Subgroup H).equivMapOfInjective H.subtype
          H.subtype_injective).symm.toEquiv, QH.card_eq_multiplicity, hfact_q]
      let Q : Sylow q G := Sylow.ofCard Q₀ hQ₀_card
      have hK_compl : IsPiGroup ({q}ᶜ : Set ℕ) K :=
        (isPiGroup_singleton_iff_isPGroup.mpr P.isPGroup).mono (fun _ hx ↦ by
          rw [Set.mem_singleton_iff] at hx; rw [Set.mem_compl_iff, Set.mem_singleton_iff]
          exact hx ▸ hq_ne_p.symm)
      have hQ_map : (Q : Subgroup G).map π = (Qbar : Subgroup (G ⧸ K)) := by
        rw [Sylow.coe_ofCard]
        have hle : Q₀.map π ≤ (Qbar : Subgroup (G ⧸ K)) := by
          rintro _ ⟨_, ⟨⟨_, hh⟩, -, rfl⟩, rfl⟩; exact hh
        have hdisj : Disjoint K Q₀ := IsPiGroup.disjoint_of_disjoint disjoint_compl_left
          hK_compl (isPiGroup_singleton_iff_isPGroup.mpr (QH.isPGroup.map H.subtype))
        have hinj : Function.Injective (π.comp Q₀.subtype) := by
          rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
          intro ⟨x, hx⟩ hker
          exact Subtype.ext
            (Subgroup.disjoint_def.mp hdisj ((QuotientGroup.eq_one_iff x).mp hker) hx)
        have hcard_map : Nat.card (Q₀.map π) = Nat.card (Qbar : Subgroup (G ⧸ K)) := by
          let e : Q₀ ≃* (Q₀.map π) := (MonoidHom.ofInjective hinj).trans
            (MulEquiv.subgroupCongr (by ext y; simp [Subgroup.mem_map]))
          rw [← Nat.card_congr e.toEquiv, hQ₀_card, Qbar.card_eq_multiplicity]
          congr 1
          rw [hG_card_eq, Nat.factorization_mul Nat.card_pos.ne' Nat.card_pos.ne',
            Finsupp.coe_add, Pi.add_apply, hK0, add_zero]
        exact Subgroup.eq_of_le_of_card_ge hle hcard_map.ge
      have hnorm_map := Subgroup.normalizer_map_quotient_of_isPiGroup_compl hK_compl Q.isPGroup
      change Subgroup.normalizer (((Q : Subgroup G).map π : Subgroup (G ⧸ K)) : Set (G ⧸ K)) =
        (Subgroup.normalizer (Q : Set G)).map π at hnorm_map
      rw [hQ_map] at hnorm_map
      let M : Subgroup G := Mbar.comap π
      have hKM : K ≤ M := fun k hk ↦ by
        have hk1 : π k = 1 := (QuotientGroup.eq_one_iff k).mpr hk
        change π k ∈ Mbar; rw [hk1]; exact Mbar.one_mem
      have hM_coat : IsCoatom M := (Subgroup.isCoatom_map_quotient_iff hKM).mp
        ((Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective K) Mbar) ▸
          hMbar_coat)
      have hnormQ_le_M : Subgroup.normalizer (Q : Set G) ≤ M := fun g hg ↦ by
        change π g ∈ Mbar
        have h1 : π g ∈ (Subgroup.normalizer (Q : Set G)).map π := Subgroup.mem_map_of_mem π hg
        rw [← hnorm_map] at h1; exact hQbar_le h1
      have _ : Group.IsNilpotent M := h_all_nil M hM_coat ⟨q, hq, Q, hnormQ_le_M⟩
      let fM : M →* Mbar := (π.comp M.subtype).codRestrict Mbar fun ⟨_, hm⟩ ↦ hm
      have hfM_surj : Function.Surjective fM := fun ⟨y, hy⟩ ↦ by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K y; exact ⟨⟨g, hy⟩, rfl⟩
      exact hMbar_not_nil (Group.nilpotent_of_surjective fM hfM_surj)
    · push Not at hnorm
      have hnt : Nontrivial G := by
        by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
        have _ : CommGroup G := { mul_comm := fun _ _ ↦ Subsingleton.elim _ _ }
        exact hG inferInstance
      have hNR_lt : ∀ {r : ℕ} [Fact r.Prime] (R : Sylow r G), r ∣ Nat.card G →
          Subgroup.normalizer (R : Set G) < ⊤ := fun {r} _ R hr ↦
        lt_top_iff_ne_top.mpr fun h ↦ by
          change Subgroup.normalizer ((R : Subgroup G) : Set G) = ⊤ at h
          exact hnorm r inferInstance R hr (Subgroup.normalizer_eq_top_iff.mp h)
      let p₀ : ℕ := (Nat.card G).minFac
      have _ : Fact p₀.Prime := ⟨Nat.minFac_prime Finite.one_lt_card.ne'⟩
      obtain ⟨P₀⟩ := (inferInstance : Nonempty (Sylow p₀ G))
      obtain ⟨M, hN₀M, hM_coat⟩ :=
        exists_le_isCoatom_of_lt_top (hNR_lt P₀ (Nat.minFac_dvd (Nat.card G)))
      have hM_nil : Group.IsNilpotent M := h_all_nil M hM_coat ⟨p₀, inferInstance, P₀, hN₀M⟩
      have hG_dvd_M : Nat.card G ∣ Nat.card M := by
        refine natCard_dvd_of_prime_pow_dvd Nat.card_pos.ne' Nat.card_pos.ne' ?_
        intro r hr hr_dvd
        have _ : Fact r.Prime := ⟨hr⟩
        obtain ⟨R⟩ := (inferInstance : Nonempty (Sylow r G))
        obtain ⟨Mr, hNRMr, hMr_coat⟩ := exists_le_isCoatom_of_lt_top (hNR_lt R hr_dvd)
        have hMr_nil : Group.IsNilpotent Mr :=
          h_all_nil Mr hMr_coat ⟨r, inferInstance, R, hNRMr⟩
        obtain ⟨g, hg⟩ := exists_conj_eq_of_isCoatom_of_isNilpotent_of_not_isSolvable
          hG hMr_coat hMr_nil hM_coat hM_nil
        have hcard_eq : Nat.card Mr = Nat.card M := by
          rw [← hg, Subgroup.pointwise_smul_def]
          exact (Subgroup.card_map_of_injective (MulAut.conj g).injective).symm
        have hR_le_Mr : (R : Subgroup G) ≤ Mr :=
          (show (R : Subgroup G) ≤ Subgroup.normalizer (R : Set G) from
            Subgroup.le_normalizer).trans hNRMr
        rw [← hcard_eq, ← R.card_eq_multiplicity]
        exact Subgroup.card_dvd_of_le hR_le_Mr
      have hcard_eq := Nat.dvd_antisymm M.card_subgroup_dvd_card hG_dvd_M
      exact hM_coat.1 (Subgroup.index_eq_one.mp (Nat.eq_of_mul_eq_mul_right Nat.card_pos
        (by rw [M.index_mul_card, hcard_eq, one_mul])))

/-- **Shi–Xu Theorem (cited in Section 2, line 141)**: every finite non-solvable group $G$ admits
a non-nilpotent maximal subgroup containing the normalizer of some Sylow subgroup of $G$. -/
theorem shi_xu_exists_coatom_not_isNilpotent_sylow_normalizer_le
    {G : Type*} [Group G] [Finite G] (hG : ¬ Group.IsSolvable G) :
    ∃ M : Subgroup G, IsCoatom M ∧ ¬ Group.IsNilpotent M ∧
      ∃ (p : ℕ) (_ : Fact p.Prime) (P : Sylow p G), Subgroup.normalizer (P : Set G) ≤ M :=
  shi_xu_exists_coatom_aux (Nat.card G) rfl hG

/-- In any finite non-solvable group $G$, `sylowNormalizerMaximalInf G` is a proper subgroup of
$G$. -/
theorem sylowNormalizerMaximalInf_lt_top
    {G : Type*} [Group G] [Finite G] (hG : ¬ Group.IsSolvable G) :
    sylowNormalizerMaximalInf G < ⊤ := by
  obtain ⟨M, hM, hM_not_nil, _, _, P, hPM⟩ :=
    shi_xu_exists_coatom_not_isNilpotent_sylow_normalizer_le hG
  exact lt_of_le_of_lt (sylowNormalizerMaximalInf_le hM hM_not_nil P hPM) hM.lt_top

/-- **Section 2 sharp repair (empty nilpotent-coatom case)**: if a finite group $G$ has no
nilpotent maximal subgroups, then every Sylow subgroup of `sylowNormalizerMaximalInf G` is normal
in `sylowNormalizerMaximalInf G`. -/
theorem forall_sylow_normal_of_no_isCoatom_isNilpotent
    {G : Type*} [Group G] [Finite G]
    (hno : ¬ ∃ M : Subgroup G, IsCoatom M ∧ Group.IsNilpotent M)
    {p : ℕ} [Fact p.Prime] (Q : Sylow p ↥(sylowNormalizerMaximalInf G)) :
    (Q : Subgroup ↥(sylowNormalizerMaximalInf G)).Normal := by
  let N := sylowNormalizerMaximalInf G
  obtain ⟨P, hPQ⟩ := Q.exists_comap_subtype_eq
  have _ : ((P : Subgroup G) ⊓ N).Normal :=
    (sylow_inf_sylowNormalizerMaximalInf_normal_or_exists_isCoatom_isNilpotent P).resolve_right
      fun ⟨M, hM, hM_nil, _⟩ ↦ hno ⟨M, hM, hM_nil⟩
  have hsub : (Q : Subgroup N) = ((P : Subgroup G) ⊓ N).comap N.subtype := by
    ext x; rw [← hPQ]; exact ⟨fun hx ↦ ⟨hx, x.2⟩, fun hx ↦ hx.1⟩
  rw [hsub]; exact Subgroup.normal_comap N.subtype

/-- **Section 2 sharp repair (nonempty nilpotent-coatom case, lines 172–175)**: if a finite
non-solvable group $G$ has at least one nilpotent maximal subgroup, then there exists a nilpotent
maximal subgroup $R$ of $G$ containing one Sylow $p$-subgroup of `sylowNormalizerMaximalInf G`
for every prime $p$. -/
theorem exists_sylow_family_le_isCoatom_isNilpotent_of_nonempty
    {G : Type*} [Group G] [Finite G] (hG : ¬ Group.IsSolvable G)
    (hex : ∃ M : Subgroup G, IsCoatom M ∧ Group.IsNilpotent M) :
    ∃ R : Subgroup G, IsCoatom R ∧ Group.IsNilpotent R ∧
      ∀ (p : ℕ) [Fact p.Prime],
        ∃ Q : Sylow p ↥(sylowNormalizerMaximalInf G),
          (Q : Subgroup ↥(sylowNormalizerMaximalInf G)).map
            (sylowNormalizerMaximalInf G).subtype ≤ R := by
  let N := sylowNormalizerMaximalInf G
  obtain ⟨R, hR, hR_nil⟩ := hex
  refine ⟨R, hR, hR_nil, fun p _ ↦ ?_⟩
  obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow p N))
  obtain ⟨P, hPQ⟩ := Q.exists_comap_subtype_eq
  have hmapQ : (Q : Subgroup N).map N.subtype = (P : Subgroup G) ⊓ N :=
    hPQ ▸ Subgroup.subgroupOf_map_subtype (P : Subgroup G) N
  rcases sylow_inf_sylowNormalizerMaximalInf_normal_or_exists_isCoatom_isNilpotent P with
    hnorm | ⟨M, hM, hM_nil, hnorm_le⟩
  · exact ⟨Q, hmapQ ▸ sylow_le_isCoatom_isNilpotent_of_normal hG
      (P.isPGroup.to_le inf_le_left) hR hR_nil⟩
  · obtain ⟨g, hg⟩ :=
      exists_conj_eq_of_isCoatom_of_isNilpotent_of_not_isSolvable hG hM hM_nil hR hR_nil
    let cg : N ≃* N :=
      { toFun := fun x ↦ ⟨g * x * g⁻¹, (inferInstance : N.Normal).conj_mem _ x.2 g⟩
        invFun := fun x ↦ ⟨g⁻¹ * x * g,
          by simpa [mul_assoc] using (inferInstance : N.Normal).conj_mem _ x.2 g⁻¹⟩
        left_inv := fun _ ↦ Subtype.ext (by group)
        right_inv := fun _ ↦ Subtype.ext (by group)
        map_mul' := fun x y ↦ Subtype.ext (by
          change g * ((x : G) * (y : G)) * g⁻¹ = (g * (x : G) * g⁻¹) * (g * (y : G) * g⁻¹)
          group) }
    let Q' : Sylow p N := Q.comapOfInjective cg.symm.toMonoidHom cg.symm.injective
      (by rw [MonoidHom.range_eq_top.mpr cg.symm.surjective]; exact le_top)
    have hQ'_map : (Q' : Subgroup N) = (Q : Subgroup N).map cg.toMonoidHom := by
      change (Q : Subgroup N).comap cg.symm.toMonoidHom = (Q : Subgroup N).map cg.toMonoidHom
      ext x
      simp only [Subgroup.mem_comap, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
        Subgroup.mem_map]
      exact ⟨fun hx ↦ ⟨cg.symm x, hx, cg.apply_symm_apply x⟩, by rintro ⟨y, hy, rfl⟩; simpa⟩
    have hQ'_G : (Q' : Subgroup N).map N.subtype =
        ((Q : Subgroup N).map N.subtype).map (MulAut.conj g : G →* G) := by
      rw [hQ'_map, Subgroup.map_map, Subgroup.map_map]; rfl
    refine ⟨Q', ?_⟩
    rw [hQ'_G, ← hg, Subgroup.pointwise_smul_def]
    exact Subgroup.map_mono (hmapQ.symm ▸ Subgroup.le_normalizer.trans hnorm_le)

/-- **Theorem 1.2**: in any finite non-solvable group $G$, the intersection
`sylowNormalizerMaximalInf G` of all non-nilpotent maximal subgroups containing the normalizer of
some Sylow subgroup is nilpotent. -/
theorem isNilpotent_sylowNormalizerMaximalInf
    {G : Type*} [Group G] [Finite G] (hG : ¬ Group.IsSolvable G) :
    Group.IsNilpotent ↥(sylowNormalizerMaximalInf G) := by
  let N := sylowNormalizerMaximalInf G
  by_cases hex : ∃ M : Subgroup G, IsCoatom M ∧ Group.IsNilpotent M
  · obtain ⟨R, _, hR_nil, hQ⟩ := exists_sylow_family_le_isCoatom_isNilpotent_of_nonempty hG hex
    choose Q hQR using fun p : Nat.Primes ↦ @hQ p.1 ⟨p.2⟩
    let H : Subgroup N := ⨆ p : Nat.Primes, (Q p : Subgroup N)
    have hH_top : H = ⊤ := by
      have hdvd : Nat.card N ∣ Nat.card H := by
        refine natCard_dvd_of_prime_pow_dvd Nat.card_pos.ne' Nat.card_pos.ne' fun p hp _ ↦ ?_
        have _ : Fact p.Prime := ⟨hp⟩
        rw [← (Q ⟨p, hp⟩).card_eq_multiplicity]
        exact Subgroup.card_dvd_of_le (le_iSup (fun q : Nat.Primes ↦ (Q q : Subgroup N)) ⟨p, hp⟩)
      have hmul := H.index_mul_card
      rw [Nat.dvd_antisymm H.card_subgroup_dvd_card hdvd] at hmul
      exact Subgroup.index_eq_one.mp
        (Nat.eq_of_mul_eq_mul_right Nat.card_pos (hmul.trans (one_mul _).symm))
    refine ((Group.isNilpotent_of_finite_tfae (G := N)).out 1 4).mpr fun p hp Q₀ ↦ ?_
    have _ := hp
    let p' : Nat.Primes := ⟨p, hp.out⟩
    let Qp : Sylow p N := Q p'
    have hQp_norm : (Qp : Subgroup N).Normal := by
      rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff, ← hH_top, iSup_le_iff]
      intro q
      by_cases hqp : q = p'
      · subst hqp; exact Subgroup.le_normalizer
      · rw [Subgroup.le_normalizer_iff]
        intro y hy x hx
        have _ : Fact q.1.Prime := ⟨q.2⟩
        have hcop : Nat.Coprime (orderOf x) (orderOf y) := by
          obtain ⟨a, ha⟩ := (IsPGroup.iff_card (p := p)).mp
            (Qp.isPGroup.to_le (Subgroup.zpowers_le.mpr hx))
          obtain ⟨b, hb⟩ := (IsPGroup.iff_card (p := q.1)).mp
            ((Q q).isPGroup.to_le (Subgroup.zpowers_le.mpr hy))
          rw [← Nat.card_zpowers, ← Nat.card_zpowers, ha, hb]
          exact Nat.Coprime.pow a b ((Nat.coprime_primes hp.out q.2).mpr
            fun heq ↦ hqp (Subtype.ext heq.symm))
        let xR : R := ⟨(x : G), hQR p' ⟨x, hx, rfl⟩⟩
        let yR : R := ⟨(y : G), hQR q ⟨y, hy, rfl⟩⟩
        have hord_xR : orderOf xR = orderOf x :=
          (Subgroup.orderOf_coe xR).symm.trans (Subgroup.orderOf_coe x)
        have hord_yR : orderOf yR = orderOf y :=
          (Subgroup.orderOf_coe yR).symm.trans (Subgroup.orderOf_coe y)
        have _ : Group.IsNilpotent R := hR_nil
        have hcopR : Nat.Coprime (orderOf yR) (orderOf xR) := by
          rw [hord_yR, hord_xR]; exact hcop.symm
        have hcommR : Commute yR xR := Group.IsNilpotent.commute_of_orderOf_coprime hcopR
        have hval : (y : G) * (x : G) = (x : G) * (y : G) := congrArg Subtype.val hcommR.eq
        have hcomm : y * x = x * y := Subtype.ext hval
        rwa [show y * x * y⁻¹ = x by rw [hcomm, mul_assoc, mul_inv_cancel, mul_one]]
    obtain ⟨n, hn⟩ := MulAction.exists_smul_eq N Qp Q₀
    have hQ₀_eq : (Q₀ : Subgroup N) = (Qp : Subgroup N) := by
      rw [← hn, Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]
      exact conj_map_eq_self_of_normal hQp_norm n
    rwa [hQ₀_eq]
  · refine ((Group.isNilpotent_of_finite_tfae (G := N)).out 1 4).mpr fun p hp Q ↦ ?_
    have _ := hp
    exact forall_sylow_normal_of_no_isCoatom_isNilpotent hex Q

/-- **Theorem 1.2**: in any finite non-solvable group $G$,
`sylowNormalizerMaximalInf G` is a proper nilpotent subgroup of $G$. -/
theorem sylowNormalizerMaximalInf_lt_top_and_isNilpotent
    {G : Type*} [Group G] [Finite G] (hG : ¬ Group.IsSolvable G) :
    sylowNormalizerMaximalInf G < ⊤ ∧ Group.IsNilpotent ↥(sylowNormalizerMaximalInf G) :=
  ⟨sylowNormalizerMaximalInf_lt_top hG, isNilpotent_sylowNormalizerMaximalInf hG⟩

end Section2

/-! ### Intended-domain joint witness on `PGL(2, ZMod 7) × Multiplicative (ZMod 5)` -/

section PGLTwoSevenWitness

private lemma fact_prime_seven : Fact (Nat.Prime 7) := ⟨by decide⟩

private lemma finite_pgl_two_zmod_seven : Finite PGL(2, ZMod 7) :=
  Nat.finite_of_card_ne_zero
    (by rw [PaperLib.Matrix.ProjGenLinGroup.natCard_fin_two_zmod_seven]; decide)

private lemma isCoatom_prod_top {A C : Type*} [Group A] [Group C]
    {H : Subgroup A} (hH : IsCoatom H) : IsCoatom (H.prod (⊤ : Subgroup C)) := by
  refine ⟨fun htop ↦ hH.1 ((Subgroup.eq_top_iff' H).mpr fun a ↦
    (htop ▸ Subgroup.mem_top (a, (1 : C))).1), fun K hHK ↦ ?_⟩
  obtain ⟨⟨a, c⟩, hacK, hacH⟩ := IsConcreteLE.exists_of_lt hHK
  have ha_not_H : a ∉ H := fun haH ↦ hacH ⟨haH, trivial⟩
  have ha1 : (a, (1 : C)) ∈ K := by
    have heq : (a, c) * ((1 : A), c⁻¹) = (a, 1) := by ext <;> simp
    exact heq ▸ K.mul_mem hacK (hHK.le ⟨H.one_mem, trivial⟩)
  let K₁ : Subgroup A := K.comap (MonoidHom.inl A C)
  have hH_lt : H < K₁ := lt_of_le_of_ne (fun _ hx ↦ hHK.le ⟨hx, trivial⟩) fun heq ↦
    ha_not_H (heq ▸ ha1)
  have hK₁_top : K₁ = ⊤ := hH.2 _ hH_lt
  rw [Subgroup.eq_top_iff']
  rintro ⟨x, y⟩
  have heq : (x, (1 : C)) * ((1 : A), y) = (x, y) := by ext <;> simp
  exact heq ▸ K.mul_mem (hK₁_top ▸ Subgroup.mem_top x : x ∈ K₁) (hHK.le ⟨H.one_mem, trivial⟩)

private lemma upperTriangularGL_inv_entry {g : GL (Fin 2) (ZMod 7)}
    (hg : (g : Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 0 = 0) :
    ((g⁻¹ : GL (Fin 2) (ZMod 7)) : Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 0 = 0 := by
  have _ : Fact (Nat.Prime 7) := fact_prime_seven
  have hmul : ((g⁻¹ * g : GL (Fin 2) (ZMod 7)) : Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 0 = 0 := by
    rw [inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one]; simp
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hg, mul_zero,
    add_zero] at hmul
  have hdet : (g : Matrix (Fin 2) (Fin 2) (ZMod 7)).det ≠ 0 := Units.ne_zero g.det
  rw [Matrix.det_fin_two, hg, mul_zero, sub_zero] at hdet
  exact (mul_eq_zero.mp hmul).resolve_right (left_ne_zero_of_mul hdet)

private def upperTriangularGL : Subgroup (GL (Fin 2) (ZMod 7)) where
  carrier := {g : GL (Fin 2) (ZMod 7) | (g : Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 0 = 0}
  mul_mem' {a b} ha hb := by
    change ((a * b : GL (Fin 2) (ZMod 7)) : Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 0 = 0
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, ha, hb,
      zero_mul, mul_zero, add_zero]
  one_mem' := by
    change ((1 : GL (Fin 2) (ZMod 7)) : Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 0 = 0
    rw [Matrix.GeneralLinearGroup.coe_one]; decide
  inv_mem' hg := upperTriangularGL_inv_entry hg

private def borelSubgroup : Subgroup PGL(2, ZMod 7) :=
  upperTriangularGL.map Matrix.ProjGenLinGroup.mk

private lemma mem_borelSubgroup_mk_iff {g : GL (Fin 2) (ZMod 7)} :
    Matrix.ProjGenLinGroup.mk g ∈ borelSubgroup ↔
      (g : Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 0 = 0 := by
  refine ⟨?_, fun hg ↦ ⟨g, hg, rfl⟩⟩
  rintro ⟨h, hh, hmk⟩
  obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hmk
  have h10 := (Matrix.GeneralLinearGroup.ext_iff _ _).mp hu 1 0
  have hh10 : (h : Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 0 = 0 := hh
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
    Matrix.mul_apply, Fin.sum_univ_two] at h10
  simp only [hh10, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), mul_zero, zero_mul, add_zero] at h10
  exact h10.symm

private def glUpper (a : (ZMod 7)ˣ) (b : ZMod 7) : GL (Fin 2) (ZMod 7) where
  val := Matrix.of ![![(a : ZMod 7), b], ![0, 1]]
  inv := Matrix.of ![![((a⁻¹ : (ZMod 7)ˣ) : ZMod 7), -((a⁻¹ : (ZMod 7)ˣ) : ZMod 7) * b], ![0, 1]]
  val_inv := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp
  inv_val := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp

private lemma glUpper_one_zero : glUpper 1 0 = 1 := by
  apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma glUpper_mem_borelSubgroup (a : (ZMod 7)ˣ) (b : ZMod 7) :
    Matrix.ProjGenLinGroup.mk (glUpper a b) ∈ borelSubgroup :=
  mem_borelSubgroup_mk_iff.mpr rfl

private lemma glUpper_mul (a₁ a₂ : (ZMod 7)ˣ) (b₁ b₂ : ZMod 7) :
    glUpper a₁ b₁ * glUpper a₂ b₂ = glUpper (a₁ * a₂) ((a₁ : ZMod 7) * b₂ + b₁) := by
  apply Units.ext; rw [Matrix.GeneralLinearGroup.coe_mul]; ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp [glUpper]

private lemma mk_glUpper_inj {a₁ a₂ : (ZMod 7)ˣ} {b₁ b₂ : ZMod 7}
    (h : Matrix.ProjGenLinGroup.mk (glUpper a₁ b₁) =
      Matrix.ProjGenLinGroup.mk (glUpper a₂ b₂)) : a₁ = a₂ ∧ b₁ = b₂ := by
  obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp h
  have h11 := (Matrix.GeneralLinearGroup.ext_iff _ _).mp hu 1 1
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
    Matrix.mul_apply, Fin.sum_univ_two] at h11
  simp only [glUpper, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
    mul_zero, zero_add, one_mul] at h11
  have hu1 : u = 1 := Units.ext h11
  subst hu1
  have h00 := (Matrix.GeneralLinearGroup.ext_iff _ _).mp hu 0 0
  have h01 := (Matrix.GeneralLinearGroup.ext_iff _ _).mp hu 0 1
  exact ⟨Units.ext (by simpa [glUpper] using h00), by simpa [glUpper] using h01⟩

private lemma exists_glUpper_of_mem_borelSubgroup {x : PGL(2, ZMod 7)} (hx : x ∈ borelSubgroup) :
    ∃ (a : (ZMod 7)ˣ) (b : ZMod 7), Matrix.ProjGenLinGroup.mk (glUpper a b) = x := by
  have _ : Fact (Nat.Prime 7) := fact_prime_seven
  rcases hx with ⟨g, hg, rfl⟩
  have hg10 : (g : Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 0 = 0 := hg
  have hdet : (g : Matrix (Fin 2) (Fin 2) (ZMod 7)).det ≠ 0 := Units.ne_zero g.det
  rw [Matrix.det_fin_two, hg10, mul_zero, sub_zero] at hdet
  have hg11 : (g : Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 1 ≠ 0 := right_ne_zero_of_mul hdet
  let u₁₁ : (ZMod 7)ˣ := Units.mk0 ((g : Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 1) hg11
  let a : (ZMod 7)ˣ :=
    Units.mk0 ((g : Matrix (Fin 2) (Fin 2) (ZMod 7)) 0 0 * (u₁₁⁻¹ : (ZMod 7)ˣ))
      (mul_ne_zero (left_ne_zero_of_mul hdet) (Units.ne_zero u₁₁⁻¹))
  let b : ZMod 7 := (g : Matrix (Fin 2) (Fin 2) (ZMod 7)) 0 1 * (u₁₁⁻¹ : (ZMod 7)ˣ)
  refine ⟨a, b, Matrix.ProjGenLinGroup.mk_eq_mk_iff.mpr ⟨u₁₁, ?_⟩⟩
  apply Units.ext; rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar]
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [glUpper, a, b, u₁₁, hg10, Matrix.scalar_apply] <;> field_simp

private lemma natCard_borelSubgroup : Nat.card borelSubgroup = 42 := by
  classical
  let e : ((ZMod 7)ˣ × ZMod 7) ≃ borelSubgroup := Equiv.ofBijective
    (fun p ↦ ⟨Matrix.ProjGenLinGroup.mk (glUpper p.1 p.2), glUpper_mem_borelSubgroup p.1 p.2⟩)
    ⟨fun ⟨_, _⟩ ⟨_, _⟩ h ↦
        let ⟨ha, hb⟩ := mk_glUpper_inj (congrArg Subtype.val h); Prod.ext ha hb,
     fun ⟨_, hx⟩ ↦ let ⟨a, b, hab⟩ := exists_glUpper_of_mem_borelSubgroup hx
        ⟨(a, b), Subtype.ext hab⟩⟩
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    (by decide : Fintype.card (ZMod 7)ˣ = 6), ZMod.card]

private lemma isSimpleGroup_psl_two_zmod_seven : IsSimpleGroup PSL(2, ZMod 7) := by
  have _ : Fact (Nat.Prime 7) := fact_prime_seven
  exact Matrix.ProjectiveSpecialLinearGroup.rank_two_simple (by rw [Nat.card_zmod]; decide)

private lemma natCard_psl_two_zmod_seven : Nat.card PSL(2, ZMod 7) = 168 := by
  have _ : Fact (Nat.Prime 7) := fact_prime_seven
  have hSL : Nat.card SL(2, ZMod 7) = 336 := by
    rw [Matrix.card_SL_field, ZMod.card 7, Fin.prod_univ_two]; decide
  have hne : (-1 : SL(2, ZMod 7)) ≠ 1 := fun h ↦ by
    have h00 := congrArg (fun g : SL(2, ZMod 7) ↦ (g : Matrix (Fin 2) (Fin 2) (ZMod 7)) 0 0) h
    revert h00; decide
  have hmul := (Subgroup.center SL(2, ZMod 7)).index_mul_card
  change Nat.card PSL(2, ZMod 7) * Nat.card (Subgroup.center SL(2, ZMod 7)) =
    Nat.card SL(2, ZMod 7) at hmul
  rw [Matrix.SpecialLinearGroup.card_center_eq_two hne, hSL] at hmul; omega

private lemma range_psl_toPGL_eq_range_sl_toPGL :
    (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ZMod 7)).range =
      (Matrix.SpecialLinearGroup.toPGL (n := Fin 2) (R := ZMod 7)).range := by
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨g, rfl⟩; obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective g; exact ⟨s, rfl⟩
  · rintro ⟨s, rfl⟩; exact ⟨QuotientGroup.mk s, rfl⟩

private lemma natCard_range_toPGL_fin_two_zmod_seven :
    Nat.card (Matrix.SpecialLinearGroup.toPGL (n := Fin 2) (R := ZMod 7)).range = 168 := by
  rw [← range_psl_toPGL_eq_range_sl_toPGL, ← Nat.card_congr (MonoidHom.ofInjective
    (Matrix.ProjectiveSpecialLinearGroup.toPGL_injective (n := Fin 2) (R := ZMod 7))).toEquiv,
    natCard_psl_two_zmod_seven]

private lemma isCoatom_borelSubgroup : IsCoatom borelSubgroup := by
  have _ : Finite PGL(2, ZMod 7) := finite_pgl_two_zmod_seven
  refine ⟨fun htop ↦ ?_, fun H hlt ↦ ?_⟩
  · have hc := natCard_borelSubgroup
    rw [htop, Subgroup.card_top,
      PaperLib.Matrix.ProjGenLinGroup.natCard_fin_two_zmod_seven] at hc
    omega
  · have hdvd_B_H : 42 ∣ Nat.card H := natCard_borelSubgroup ▸ Subgroup.card_dvd_of_le hlt.le
    have hdvd_H_G : Nat.card H ∣ 336 :=
      PaperLib.Matrix.ProjGenLinGroup.natCard_fin_two_zmod_seven ▸ H.card_subgroup_dvd_card
    have hlt_card : 42 < Nat.card H := natCard_borelSubgroup ▸ Subgroup.card_lt_of_lt hlt
    have hle_336 : Nat.card H ≤ 336 := Nat.le_of_dvd (by decide) hdvd_H_G
    have hcases : Nat.card H = 84 ∨ Nat.card H = 168 ∨ Nat.card H = 336 := by
      interval_cases h : Nat.card H <;> omega
    have _ : IsSimpleGroup PSL(2, ZMod 7) := isSimpleGroup_psl_two_zmod_seven
    rcases hcases with h84 | h168 | h336
    · exfalso
      let ψ : PSL(2, ZMod 7) →* Equiv.Perm (PGL(2, ZMod 7) ⧸ H) :=
        (MulAction.toPermHom PGL(2, ZMod 7) (PGL(2, ZMod 7) ⧸ H)).comp
          Matrix.ProjectiveSpecialLinearGroup.toPGL
      have hH_idx : H.index = 4 := Nat.eq_of_mul_eq_mul_left Nat.card_pos
        (by rw [H.card_mul_index, PaperLib.Matrix.ProjGenLinGroup.natCard_fin_two_zmod_seven, h84])
      rcases ψ.normal_ker.eq_bot_or_eq_top with hbot | htop
      · have hCardRange : Nat.card ψ.range = 168 := by
          rw [← Nat.card_congr (MonoidHom.ofInjective (ψ.ker_eq_bot_iff.mp hbot)).toEquiv,
            natCard_psl_two_zmod_seven]
        have hcardQ : Nat.card (PGL(2, ZMod 7) ⧸ H) = 4 := H.index_eq_card.symm.trans hH_idx
        have hCardPerm : Nat.card (Equiv.Perm (PGL(2, ZMod 7) ⧸ H)) = 24 := by
          have _ := Nat.finite_of_card_ne_zero (by rw [hcardQ]; decide)
          rw [Nat.card_congr (Equiv.permCongr (Finite.equivFinOfCardEq hcardQ)),
            Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
        have hdvd := ψ.range.card_subgroup_dvd_card
        rw [hCardRange, hCardPerm] at hdvd; omega
      · have hle : (Matrix.SpecialLinearGroup.toPGL (n := Fin 2) (R := ZMod 7)).range ≤ H := by
          rw [← range_psl_toPGL_eq_range_sl_toPGL]
          rintro _ ⟨g, rfl⟩
          have hfix : ψ g (QuotientGroup.mk 1) = QuotientGroup.mk (1 : PGL(2, ZMod 7)) := by
            rw [MonoidHom.mem_ker.mp (htop ▸ Subgroup.mem_top g), Equiv.Perm.coe_one, id_eq]
          have hinv : (Matrix.ProjectiveSpecialLinearGroup.toPGL g)⁻¹ * 1 ∈ H :=
            QuotientGroup.eq.mp (by simpa [ψ] using hfix)
          rwa [mul_one, inv_mem_iff] at hinv
        have hdvd := Subgroup.card_dvd_of_le hle
        rw [natCard_range_toPGL_fin_two_zmod_seven, h84] at hdvd; omega
    · exfalso
      have hH_idx : H.index = 2 := Nat.eq_of_mul_eq_mul_left Nat.card_pos
        (by
          rw [H.card_mul_index,
            PaperLib.Matrix.ProjGenLinGroup.natCard_fin_two_zmod_seven, h168])
      have _ : H.Normal := Subgroup.normal_of_index_eq_two hH_idx
      let φ : PSL(2, ZMod 7) →* PGL(2, ZMod 7) ⧸ H :=
        (QuotientGroup.mk' H).comp Matrix.ProjectiveSpecialLinearGroup.toPGL
      rcases φ.normal_ker.eq_bot_or_eq_top with hbot | htop
      · have hdvd := φ.range.card_subgroup_dvd_card
        rw [← Nat.card_congr (MonoidHom.ofInjective (φ.ker_eq_bot_iff.mp hbot)).toEquiv,
          natCard_psl_two_zmod_seven, ← H.index_eq_card, hH_idx] at hdvd; omega
      · have hle : (Matrix.SpecialLinearGroup.toPGL (n := Fin 2) (R := ZMod 7)).range ≤ H := by
          rw [← range_psl_toPGL_eq_range_sl_toPGL]
          rintro _ ⟨g, rfl⟩
          exact (QuotientGroup.eq_one_iff (Matrix.ProjectiveSpecialLinearGroup.toPGL g)).mp
            (htop ▸ Subgroup.mem_top g : g ∈ φ.ker)
        have hEq := Subgroup.eq_of_le_of_card_ge hle
          (by rw [natCard_range_toPGL_fin_two_zmod_seven, h168])
        let u3 : (ZMod 7)ˣ := ⟨3, 5, by decide, by decide⟩
        have hd3 := hEq ▸ hlt.le (glUpper_mem_borelSubgroup u3 0)
        rw [Matrix.ProjGenLinGroup.mk_mem_range_toPGL_iff] at hd3
        obtain ⟨u, hu⟩ := hd3
        have hdet : (glUpper u3 0).det = u3 := Units.ext (by
          change (glUpper u3 0 : Matrix (Fin 2) (Fin 2) (ZMod 7)).det = (u3 : ZMod 7)
          rw [Matrix.det_fin_two]; simp [glUpper])
        exact (by decide : ∀ x : ZMod 7, x ^ 2 ≠ 3) u
          (by simpa [hdet] using congrArg Units.val hu)
    · exact Subgroup.index_eq_one.mp (Nat.eq_of_mul_eq_mul_left Nat.card_pos (by
        rw [H.card_mul_index,
          PaperLib.Matrix.ProjGenLinGroup.natCard_fin_two_zmod_seven, h336, mul_one]))

private def pglU7 : PGL(2, ZMod 7) := Matrix.ProjGenLinGroup.mk (glUpper 1 1)

private def pglU3 : PGL(2, ZMod 7) :=
  Matrix.ProjGenLinGroup.mk (glUpper ⟨2, 4, by decide, by decide⟩ 0)

private def glSwap : GL (Fin 2) (ZMod 7) where
  val := Matrix.of ![![0, 1], ![1, 0]]
  inv := Matrix.of ![![0, 1], ![1, 0]]
  val_inv := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> decide
  inv_val := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> decide

private lemma pglU7_pow (n : ℕ) :
    pglU7 ^ n = Matrix.ProjGenLinGroup.mk (glUpper 1 (n : ZMod 7)) := by
  induction n with
  | zero => simp [glUpper_one_zero]
  | succ n ih => rw [pow_succ, ih, pglU7, ← map_mul, glUpper_mul]; simp [add_comm]

private lemma orderOf_pglU7 : orderOf pglU7 = 7 := by
  have _ : Fact (Nat.Prime 7) := fact_prime_seven
  refine orderOf_eq_prime ?_ ?_
  · have h7 : ((7 : ℕ) : ZMod 7) = 0 := ZMod.natCast_self 7
    rw [pglU7_pow 7, h7, glUpper_one_zero, map_one]
  · intro h1
    have h : Matrix.ProjGenLinGroup.mk (glUpper 1 1) =
        Matrix.ProjGenLinGroup.mk (glUpper 1 0) := by
      rw [glUpper_one_zero, map_one]; exact h1
    exact one_ne_zero (mk_glUpper_inj h).2

private lemma orderOf_pglU3 : orderOf pglU3 = 3 := by
  let u2 : (ZMod 7)ˣ := ⟨2, 4, by decide, by decide⟩
  have hu2_3 : u2 ^ 3 = 1 := Units.ext (by decide)
  have hu2_ne : u2 ≠ 1 := fun h ↦ (by decide : (2 : ZMod 7) ≠ 1) (congrArg Units.val h)
  refine orderOf_eq_prime ?_ ?_
  · change Matrix.ProjGenLinGroup.mk (glUpper u2 0 ^ 3) = 1
    have hpow : glUpper u2 0 ^ 3 = glUpper (u2 ^ 3) 0 := by
      rw [pow_succ, pow_succ, pow_one, glUpper_mul, glUpper_mul]; simp [pow_succ, mul_assoc]
    rw [hpow, hu2_3, glUpper_one_zero, map_one]
  · intro h1
    have h : Matrix.ProjGenLinGroup.mk (glUpper u2 0) =
        Matrix.ProjGenLinGroup.mk (glUpper 1 0) := by
      rw [glUpper_one_zero, map_one]; exact h1
    exact hu2_ne (mk_glUpper_inj h).1

private lemma not_commute_pglU3_pglU7 : ¬ Commute pglU3 pglU7 := fun hcomm ↦ by
  have h := hcomm.eq
  rw [pglU3, pglU7, ← map_mul, ← map_mul, glUpper_mul, glUpper_mul] at h
  have h21 := (mk_glUpper_inj h).2
  revert h21; decide

private lemma not_isNilpotent_borelSubgroup : ¬ Group.IsNilpotent borelSubgroup := fun _ ↦ by
  let x3 : borelSubgroup := ⟨pglU3, glUpper_mem_borelSubgroup _ _⟩
  let x7 : borelSubgroup := ⟨pglU7, glUpper_mem_borelSubgroup _ _⟩
  have hcop : Nat.Coprime (orderOf x3) (orderOf x7) := by
    rw [← Subgroup.orderOf_coe, ← Subgroup.orderOf_coe, orderOf_pglU3, orderOf_pglU7]; decide
  exact not_commute_pglU3_pglU7
    (congrArg Subtype.val (Group.IsNilpotent.commute_of_orderOf_coprime hcop).eq)

private lemma borelSubgroup_le_normalizer_pglU7 :
    borelSubgroup ≤ Subgroup.normalizer
      ((Subgroup.zpowers pglU7 : Subgroup PGL(2, ZMod 7)) : Set PGL(2, ZMod 7)) := by
  rw [Subgroup.le_normalizer_iff]
  intro y hy x hx
  obtain ⟨a, b, rfl⟩ := exists_glUpper_of_mem_borelSubgroup hy
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  have hconj1 : Matrix.ProjGenLinGroup.mk (glUpper a b) * pglU7 *
      (Matrix.ProjGenLinGroup.mk (glUpper a b))⁻¹ = pglU7 ^ (a : ZMod 7).val := by
    change Matrix.ProjGenLinGroup.mk (glUpper a b) * Matrix.ProjGenLinGroup.mk (glUpper 1 1) *
      (Matrix.ProjGenLinGroup.mk (glUpper a b))⁻¹ = pglU7 ^ (a : ZMod 7).val
    have hprod : glUpper a b * glUpper 1 1 * (glUpper a b)⁻¹ = glUpper 1 (a : ZMod 7) := by
      apply Units.ext
      rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul]
      have hinv : ((glUpper a b)⁻¹ : GL (Fin 2) (ZMod 7)).val =
          Matrix.of ![![((a⁻¹ : (ZMod 7)ˣ) : ZMod 7), -((a⁻¹ : (ZMod 7)ˣ) : ZMod 7) * b],
            ![0, 1]] := rfl
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two, hinv]
      fin_cases i <;> fin_cases j <;> simp [glUpper]
    rw [← (Matrix.ProjGenLinGroup.mk).map_inv, ← map_mul, ← map_mul, hprod, pglU7_pow,
      ZMod.natCast_zmod_val]
  have heq : Matrix.ProjGenLinGroup.mk (glUpper a b) * pglU7 ^ k *
      (Matrix.ProjGenLinGroup.mk (glUpper a b))⁻¹ = (pglU7 ^ (a : ZMod 7).val) ^ k := by
    have h := map_zpow (MulAut.conj (Matrix.ProjGenLinGroup.mk (glUpper a b))) pglU7 k
    simpa [MulAut.conj_apply, hconj1] using h
  rw [heq, ← zpow_natCast, ← zpow_mul]
  exact (Subgroup.zpowers pglU7).zpow_mem (Subgroup.mem_zpowers pglU7) _

private lemma not_normal_zpowers_pglU7 : ¬ (Subgroup.zpowers pglU7).Normal := fun hnorm ↦ by
  have h := (Subgroup.zpowers_le.mpr (glUpper_mem_borelSubgroup 1 1))
    (hnorm.conj_mem pglU7 (Subgroup.mem_zpowers pglU7) (Matrix.ProjGenLinGroup.mk glSwap))
  rw [pglU7, ← map_inv, ← map_mul, ← map_mul, mem_borelSubgroup_mk_iff,
    Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h
  simp only [glSwap, glUpper, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h
  revert h; decide

private lemma not_commute_zpowers_pglU7_and_swap :
    ∀ x ∈ borelSubgroup, Commute x pglU7 → Commute x (Matrix.ProjGenLinGroup.mk glSwap) →
      x = 1 := by
  intro x hx hcu hcw
  obtain ⟨a, b, rfl⟩ := exists_glUpper_of_mem_borelSubgroup hx
  have ha1 : a = 1 := by
    have h := hcu.eq
    rw [pglU7, ← map_mul, ← map_mul, glUpper_mul, glUpper_mul] at h
    have hab := (mk_glUpper_inj h).2
    simp only [Units.val_one, one_mul, mul_one, add_comm b 1] at hab
    exact Units.ext (add_right_cancel hab)
  subst ha1
  have hcw' := hcw.eq
  rw [← map_mul, ← map_mul, Matrix.ProjGenLinGroup.mk_eq_mk_iff] at hcw'
  obtain ⟨u, hu⟩ := hcw'
  have h00 := (Matrix.GeneralLinearGroup.ext_iff _ _).mp hu 0 0
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul,
    Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar] at h00
  simp only [glUpper, glSwap, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.scalar_apply,
    Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0),
    mul_zero, zero_mul, add_zero, mul_one] at h00
  have hb0 : b = 0 := by simpa using h00
  subst hb0; rw [glUpper_one_zero, map_one]

/-- The direct product `PGL(2, ZMod 7) × Multiplicative (ZMod 5)` is not solvable. -/
theorem not_isSolvable_pgl2_f7_prod_zmod_five :
    ¬ Group.IsSolvable (PGL(2, ZMod 7) × Multiplicative (ZMod 5)) := fun _ ↦
  PaperLib.Matrix.ProjGenLinGroup.not_isSolvable_fin_two_zmod_seven
    (Group.isSolvable_of_isSolvable_injective (fun _ _ h ↦ congrArg Prod.fst h :
      Function.Injective (MonoidHom.inl PGL(2, ZMod 7) (Multiplicative (ZMod 5)))))

/-- The finite non-solvable group `PGL(2, ZMod 7) × Multiplicative (ZMod 5)` admits a nilpotent
maximal subgroup, namely `S × ⊤` for any Sylow $2$-subgroup $S$ of `PGL(2, ZMod 7)`. -/
theorem exists_isCoatom_isNilpotent_pgl2_f7_prod_zmod_five :
    ∃ M : Subgroup (PGL(2, ZMod 7) × Multiplicative (ZMod 5)),
      IsCoatom M ∧ Group.IsNilpotent M := by
  obtain ⟨S⟩ := (inferInstance : Nonempty (Sylow 2 PGL(2, ZMod 7)))
  refine ⟨(S : Subgroup PGL(2, ZMod 7)).prod ⊤,
    isCoatom_prod_top
      (PaperLib.Matrix.ProjGenLinGroup.isCoatom_sylow_two_fin_two_zmod_seven S), ?_⟩
  have _ := PaperLib.Matrix.ProjGenLinGroup.isNilpotent_sylow_two_fin_two_zmod_seven S
  exact (Group.isNilpotent_congr
    ((S : Subgroup PGL(2, ZMod 7)).prodEquiv (⊤ : Subgroup (Multiplicative (ZMod 5))))).mpr
    inferInstance

private lemma bot_prod_top_le_sylowNormalizerMaximalInf_pgl2_f7_prod_zmod_five :
    (⊥ : Subgroup PGL(2, ZMod 7)).prod (⊤ : Subgroup (Multiplicative (ZMod 5))) ≤
      sylowNormalizerMaximalInf (PGL(2, ZMod 7) × Multiplicative (ZMod 5)) := by
  have _ : Finite PGL(2, ZMod 7) := finite_pgl_two_zmod_seven
  let G := PGL(2, ZMod 7) × Multiplicative (ZMod 5)
  let Z : Subgroup G := (⊥ : Subgroup PGL(2, ZMod 7)).prod ⊤
  have hZ_norm : ∀ M : Subgroup G, Z ≤ Subgroup.normalizer (M : Set G) := fun M ↦
    Subgroup.le_normalizer_iff.mpr fun ⟨z₁, z₂⟩ hz ⟨m₁, m₂⟩ hm ↦ by
      have hz₁ : z₁ = 1 := Subgroup.mem_bot.mp hz.1
      subst hz₁
      have heq : ((1 : PGL(2, ZMod 7)), z₂) * (m₁, m₂) * ((1 : PGL(2, ZMod 7)), z₂)⁻¹ =
          (m₁, m₂) := by ext <;> simp [mul_comm z₂ m₂]
      rwa [heq]
  refine le_trans ?_
    (nonNormalMaximalInf_le_shlykInf.trans shlykInf_le_sylowNormalizerMaximalInf)
  rw [le_nonNormalMaximalInf_iff]
  intro M hM hn
  by_contra hnotle
  have htop := hM.2 _ (lt_of_le_not_ge le_sup_left fun h ↦ hnotle (le_sup_right.trans h))
  exact hn (Subgroup.normalizer_eq_top_iff.mp (top_unique
    (htop ▸ sup_le Subgroup.le_normalizer (hZ_norm M))))

/-- On `PGL(2, ZMod 7) × Multiplicative (ZMod 5)`, `sylowNormalizerMaximalInf` equals the central
factor `⊥ × ⊤` of order $5$. -/
theorem sylowNormalizerMaximalInf_pgl2_f7_prod_zmod_five :
    sylowNormalizerMaximalInf (PGL(2, ZMod 7) × Multiplicative (ZMod 5)) =
      (⊥ : Subgroup PGL(2, ZMod 7)).prod ⊤ := by
  let PGL := PGL(2, ZMod 7)
  let Z₅ := Multiplicative (ZMod 5)
  let G := PGL × Z₅
  have _ : Finite PGL := finite_pgl_two_zmod_seven
  let M₀ : Subgroup G := borelSubgroup.prod ⊤
  have hM₀_coat : IsCoatom M₀ := isCoatom_prod_top isCoatom_borelSubgroup
  have hM₀_not_nil : ¬ Group.IsNilpotent M₀ := fun hnil ↦ by
    let fstM : M₀ →* borelSubgroup :=
      ((MonoidHom.fst PGL Z₅).comp M₀.subtype).codRestrict borelSubgroup fun ⟨⟨_, _⟩, ha, _⟩ ↦ ha
    exact not_isNilpotent_borelSubgroup
      (Group.nilpotent_of_surjective fstM fun ⟨a, ha⟩ ↦ ⟨⟨(a, 1), ha, trivial⟩, rfl⟩)
  have _ : Fact (Nat.Prime 7) := fact_prime_seven
  let U : Subgroup PGL := Subgroup.zpowers pglU7
  let P₀ : Subgroup G := U.prod ⊥
  have hP₀_card : Nat.card P₀ = 7 := by
    rw [Nat.card_congr (U.prodEquiv (⊥ : Subgroup Z₅)).toEquiv, Nat.card_prod,
      Nat.card_zpowers, orderOf_pglU7, Subgroup.card_bot, mul_one]
  have hG_card : Nat.card G = 1680 := by
    rw [Nat.card_prod, PaperLib.Matrix.ProjGenLinGroup.natCard_fin_two_zmod_seven,
      Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have hP₀_sylow : Nat.card P₀ = 7 ^ (Nat.card G).factorization 7 := by
    have hfact : (7 ^ 1 * 240 : ℕ).factorization 7 = 1 := by
      rw [Nat.factorization_mul (by decide) (by decide), Finsupp.coe_add, Pi.add_apply,
        fact_prime_seven.out.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by decide), add_zero]
    rw [hP₀_card, hG_card, show (1680 : ℕ) = 7 ^ 1 * 240 by decide, hfact, pow_one]
  let P₇ : Sylow 7 G := Sylow.ofCard P₀ hP₀_sylow
  have hM₀_le_norm : M₀ ≤ Subgroup.normalizer (P₇ : Set G) := by
    change M₀ ≤ Subgroup.normalizer ((P₇ : Subgroup G) : Set G)
    rw [Sylow.coe_ofCard, Subgroup.le_normalizer_iff]
    rintro ⟨b, c⟩ ⟨hb, _⟩ ⟨u, d⟩ ⟨hu, hd⟩
    obtain rfl : d = 1 := Subgroup.mem_bot.mp hd
    exact ⟨(Subgroup.le_normalizer_iff.mp borelSubgroup_le_normalizer_pglU7) b hb u hu,
      by change c * 1 * c⁻¹ ∈ (⊥ : Subgroup Z₅); simp⟩
  have hP₀_not_norm : ¬ P₀.Normal := fun hnorm ↦ by
    have hcomap : P₀.comap (MonoidHom.inl PGL Z₅) = Subgroup.zpowers pglU7 := by
      ext x; simp [P₀, U, Subgroup.mem_prod]
    exact not_normal_zpowers_pglU7 (hcomap ▸ Subgroup.normal_comap (MonoidHom.inl PGL Z₅))
  have hnorm_le_M₀ : Subgroup.normalizer (P₇ : Set G) ≤ M₀ := by
    by_contra hnot
    have htop := hM₀_coat.2 _ (lt_of_le_not_ge hM₀_le_norm hnot)
    change Subgroup.normalizer ((P₇ : Subgroup G) : Set G) = ⊤ at htop
    rw [Sylow.coe_ofCard] at htop
    exact hP₀_not_norm (Subgroup.normalizer_eq_top_iff.mp htop)
  let N₁ : Subgroup PGL := (sylowNormalizerMaximalInf G).comap (MonoidHom.inl PGL Z₅)
  have hN₁_norm : N₁.Normal := Subgroup.normal_comap (MonoidHom.inl PGL Z₅)
  have hN₁_le_B : N₁ ≤ borelSubgroup := fun _ hx ↦
    (sylowNormalizerMaximalInf_le hM₀_coat hM₀_not_nil P₇ hnorm_le_M₀ hx).1
  have _ : IsSimpleGroup PSL(2, ZMod 7) := isSimpleGroup_psl_two_zmod_seven
  have hN₁_bot : N₁ = ⊥ := by
    let kerN := N₁.comap (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ZMod 7))
    have hkerN_bot : kerN = ⊥ := by
      rcases (Subgroup.normal_comap _ : kerN.Normal).eq_bot_or_eq_top with hbot | htop
      · exact hbot
      · exfalso
        have hle : (Matrix.SpecialLinearGroup.toPGL (n := Fin 2) (R := ZMod 7)).range ≤ N₁ := by
          rw [← range_psl_toPGL_eq_range_sl_toPGL]
          rintro _ ⟨g, rfl⟩
          exact (htop ▸ Subgroup.mem_top g :
            g ∈ N₁.comap Matrix.ProjectiveSpecialLinearGroup.toPGL)
        have hdvd := Subgroup.card_dvd_of_le (hle.trans hN₁_le_B)
        rw [natCard_range_toPGL_fin_two_zmod_seven, natCard_borelSubgroup] at hdvd; omega
    let SLrange := (Matrix.SpecialLinearGroup.toPGL (n := Fin 2) (R := ZMod 7)).range
    have _ : SLrange.Normal := Matrix.ProjGenLinGroup.normal_range_toPGL
    let π := QuotientGroup.mk' SLrange
    have hinj : Function.Injective (π.comp N₁.subtype) := by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro ⟨x, hx⟩ hker
      have hx' : x ∈ SLrange := (QuotientGroup.eq_one_iff x).mp hker
      dsimp only [SLrange] at hx'
      rw [← range_psl_toPGL_eq_range_sl_toPGL] at hx'
      obtain ⟨g, rfl⟩ := hx'
      have hg : g ∈ kerN := hx
      rw [hkerN_bot, Subgroup.mem_bot] at hg; subst hg; exact Subtype.ext (map_one _)
    have hdvd_2 : Nat.card N₁ ∣ 2 := by
      have hCardQ : Nat.card (PGL ⧸ SLrange) = 2 := by
        have hmul := SLrange.index_mul_card
        change Nat.card (PGL ⧸ SLrange) * Nat.card SLrange = Nat.card PGL at hmul
        rw [natCard_range_toPGL_fin_two_zmod_seven,
          PaperLib.Matrix.ProjGenLinGroup.natCard_fin_two_zmod_seven] at hmul
        omega
      have hdvd := (π.comp N₁.subtype).range.card_subgroup_dvd_card
      rw [← Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv, hCardQ] at hdvd
      exact hdvd
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd_2 with h1 | h2
    · exact (Subgroup.eq_bot_iff_card N₁).mpr h1
    · exfalso
      obtain ⟨z, hz_mem, hz_ne⟩ : ∃ z ∈ N₁, z ≠ 1 := by_contra fun h ↦ by
        push Not at h
        exact absurd h2 (by rw [(eq_bot_iff.mpr fun x hx ↦ h x hx : N₁ = ⊥),
          Subgroup.card_bot]; decide)
      have hz_central : ∀ y : PGL, Commute z y := fun y ↦ by
        have hconj : y * z * y⁻¹ ∈ N₁ := hN₁_norm.conj_mem z hz_mem y
        have heq_or : y * z * y⁻¹ = 1 ∨ y * z * y⁻¹ = z := by
          let f : N₁ ≃ Fin 2 := Finite.equivFinOfCardEq h2
          have hne : f 1 ≠ f ⟨z, hz_mem⟩ :=
            fun h ↦ hz_ne (congrArg Subtype.val (f.injective h)).symm
          rcases (by decide : ∀ a b c : Fin 2, a ≠ b → c = a ∨ c = b)
              (f 1) (f ⟨z, hz_mem⟩) (f ⟨y * z * y⁻¹, hconj⟩) hne with hc | hc
          · left; exact congrArg Subtype.val (f.injective hc)
          · right; exact congrArg Subtype.val (f.injective hc)
        rcases heq_or with hconj1 | hconjz
        · exact False.elim (hz_ne (by calc z = y⁻¹ * (y * z * y⁻¹) * y := by group
            _ = 1 := by rw [hconj1]; group))
        · exact show z * y = y * z from by (conv_lhs => rw [← hconjz]); group
      exact hz_ne (not_commute_zpowers_pglU7_and_swap z (hN₁_le_B hz_mem)
        (hz_central pglU7) (hz_central _))
  refine le_antisymm ?_ bot_prod_top_le_sylowNormalizerMaximalInf_pgl2_f7_prod_zmod_five
  rintro ⟨a, b⟩ hab
  have h1b : ((1 : PGL), b) ∈ sylowNormalizerMaximalInf G :=
    bot_prod_top_le_sylowNormalizerMaximalInf_pgl2_f7_prod_zmod_five ⟨rfl, trivial⟩
  have haN₁ : a ∈ N₁ := by
    have heq : (a, b) * ((1 : PGL), b)⁻¹ = (a, 1) := by ext <;> simp
    change (a, (1 : Z₅)) ∈ sylowNormalizerMaximalInf G
    exact heq ▸ (sylowNormalizerMaximalInf G).mul_mem hab
      ((sylowNormalizerMaximalInf G).inv_mem h1b)
  exact ⟨hN₁_bot ▸ haN₁, trivial⟩

/-- Combined intended-domain joint witness on `PGL(2, ZMod 7) × Multiplicative (ZMod 5)`:
the group is non-solvable, admits a nilpotent maximal subgroup, and has nontrivial proper
nilpotent `sylowNormalizerMaximalInf` of order $5$. -/
theorem sylowNormalizerMaximalInf_pgl2_f7_prod_zmod_five_witness :
    ¬ Group.IsSolvable (PGL(2, ZMod 7) × Multiplicative (ZMod 5)) ∧
      (∃ M : Subgroup (PGL(2, ZMod 7) × Multiplicative (ZMod 5)),
        IsCoatom M ∧ Group.IsNilpotent M) ∧
      sylowNormalizerMaximalInf (PGL(2, ZMod 7) × Multiplicative (ZMod 5)) ≠ ⊥ ∧
      Nat.card ↥(sylowNormalizerMaximalInf
        (PGL(2, ZMod 7) × Multiplicative (ZMod 5))) = 5 ∧
      sylowNormalizerMaximalInf (PGL(2, ZMod 7) × Multiplicative (ZMod 5)) < ⊤ ∧
      Group.IsNilpotent
        ↥(sylowNormalizerMaximalInf (PGL(2, ZMod 7) × Multiplicative (ZMod 5))) := by
  have _ : Finite PGL(2, ZMod 7) := finite_pgl_two_zmod_seven
  have hcard :
      Nat.card ↥(sylowNormalizerMaximalInf (PGL(2, ZMod 7) × Multiplicative (ZMod 5))) = 5 := by
    rw [sylowNormalizerMaximalInf_pgl2_f7_prod_zmod_five,
      Nat.card_congr ((⊥ : Subgroup PGL(2, ZMod 7)).prodEquiv
        (⊤ : Subgroup (Multiplicative (ZMod 5)))).toEquiv,
      Nat.card_prod, Subgroup.card_bot, Subgroup.card_top, one_mul,
      Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have hne : sylowNormalizerMaximalInf (PGL(2, ZMod 7) × Multiplicative (ZMod 5)) ≠ ⊥ :=
    fun hbot ↦ by rw [hbot, Subgroup.card_bot] at hcard; omega
  exact ⟨not_isSolvable_pgl2_f7_prod_zmod_five,
    exists_isCoatom_isNilpotent_pgl2_f7_prod_zmod_five, hne, hcard,
    sylowNormalizerMaximalInf_lt_top not_isSolvable_pgl2_f7_prod_zmod_five,
    isNilpotent_sylowNormalizerMaximalInf not_isSolvable_pgl2_f7_prod_zmod_five⟩

end PGLTwoSevenWitness

end Papers.arxiv_2506_02885
