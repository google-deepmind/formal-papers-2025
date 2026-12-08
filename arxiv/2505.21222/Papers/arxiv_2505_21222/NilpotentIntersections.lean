module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Lisi, Luca Sabatini, "Sylow
   subgroups for distinct primes and intersection of nilpotent subgroups", arXiv:2505.21222v3,
   https://arxiv.org/abs/2505.21222v3, DOI: https://doi.org/10.1016/j.jalgebra.2025.12.028.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.FiniteSimpleGroup.Basic
public import PaperLib.GroupTheory.SylowIntersection.BaerSuzukiZenkov
public import PaperLib.GroupTheory.SylowIntersection.Defs
public import PaperLib.GroupTheory.SylowIntersection.MazurovZenkov

import PaperLib.GroupTheory.Finite.Fitting
import PaperLib.GroupTheory.FiniteSimpleGroup.OddOrder
import Papers.arxiv_2505_21222.Prerequisites.GroupTheory.SylowIntersection.OddOrderHall

/-!
# Hypercenter Reduction and Nilpotent Subgroup Intersections in Odd-Order Groups

Formalization of Section 2 of `Syl_Sync_Small.tex`:

- **Section 2.1 (Theorem 2.1, Lemma 2.2)**: $\mathcal{H}(G) \le F(G)$
  (`hypercenter_le_fittingSubgroup`), Baer's three hypercenter characterizations (intersection of
  maximal nilpotent subgroups, intersection of Sylow normalizers, kernel of the action on
  $\mathcal{DS}(G)$), $F(G / \mathcal{H}(G)) = F(G) / \mathcal{H}(G)$, and invariance of
  `Group.CoreSylowSynchronizationFor` and `Group.SylowSynchronizationFor` modulo $\mathcal{H}(G)$.
- **Section 2.2 (Lemma 2.4, Theorems 2.5–2.8, Lemmas 2.9–2.10)**: $C_K(v) = K \cap K^v$ in
  $G = V \rtimes K$, Itô's theorem (Theorem 2.5), unconditional special cases of Mazurov–Zenkov's
  theorem (Theorem 2.6), Brodkey's theorem
  (`hasSylowCoreIntersectionAt_of_isMulCommutative_sylow`), Bialostocki's theorem (Theorem 2.7),
  wreath-product core sharpness $H_0 \wr C_n$ (`natCard_iInf_conj_wreathVanishingZero_ge`),
  Zenkov's abelian intersection theorem (Theorem 2.8), Mann's Fitting-containing intersection
  theorem (Lemma 2.9), and Lemma 2.10 on maximal and Fitting-coprime nilpotent subgroups in
  odd-order groups.

## Formalization notes

- Cited background Theorem 2.6 (Mazurov–Zenkov 1996, a CFSG-dependent literature result not used
  in any proof in this paper) is not formalized in full generality across all finite simple
  groups; unconditional special cases (abelian prime-order cyclic simple groups, $A_5$, and
  sufficiently large $A_n$) are proved under standard Lean axioms.
- The general odd-order declarations for Theorems 2.5, 2.7 and Lemmas 2.9, 2.10 invoke the
  Feit–Thompson Odd Order Theorem (`Group.isSolvable_of_odd_natCard`), derived from the
  `PaperLib` CFSG megatheorem
  `PaperLib.GroupTheory.FiniteSimpleGroup.finite_isSimpleGroup_and_natCard_eq_iff`, and each is
  paired with a `[Group.IsSolvable G]` companion proved strictly under standard Lean axioms.
-/

public section

open scoped Pointwise commutatorElement

universe u

namespace Papers.arxiv_2505_21222

/-! ### 1. Baer's hypercenter characterizations and hypercenter reduction (Section 2.1) -/

section HypercenterAndReduction

/-- In any finite group $G$, the hypercenter $\mathcal{H}(G)$ lies in the Fitting subgroup
$F(G)$. -/
theorem hypercenter_le_fittingSubgroup (G : Type*) [Group G] [Finite G] :
    Subgroup.hypercenter G ≤ Subgroup.fittingSubgroup G :=
  Subgroup.hypercenter_le_fittingSubgroup

/-- **Theorem 2.1(i)** (Baer): $\mathcal{H}(G)$ equals the intersection of all maximal nilpotent
subgroups of $G$. -/
theorem hypercenter_eq_sInf_isMaximalNilpotent (G : Type*) [Group G] [Finite G] :
    Subgroup.hypercenter G = sInf {M : Subgroup G | M.IsMaximalNilpotent} :=
  Subgroup.hypercenter_eq_sInf_isMaximalNilpotent

/-- **Theorem 2.1(ii)** (Baer): $\mathcal{H}(G)$ equals the intersection of all Sylow normalizers
in $G$. -/
theorem hypercenter_eq_iInf_normalizer_sylow (G : Type*) [Group G] [Finite G] :
    Subgroup.hypercenter G =
      ⨅ (p : ℕ) (_ : p.Prime) (P : Sylow p G), Subgroup.normalizer (P : Set G) :=
  Subgroup.hypercenter_eq_iInf_normalizer_sylow

/-- **Theorem 2.1(iii)** (Baer): $\mathcal{H}(G)$ equals the kernel of the conjugation action of
$G$ on $\mathcal{DS}(G)$. -/
theorem hypercenter_eq_ker_mulAction_distinctSylowProduct (G : Type*) [Group G] [Finite G] :
    Subgroup.hypercenter G = (MulAction.toPermHom G (Group.DistinctSylowProduct G)).ker :=
  Subgroup.hypercenter_eq_ker_mulAction_distinctSylowProduct

/-- **Lemma 2.2**: $F(G / \mathcal{H}(G)) = F(G) / \mathcal{H}(G)$. -/
theorem fittingSubgroup_quotient_hypercenter (G : Type*) [Group G] [Finite G] :
    Subgroup.fittingSubgroup (G ⧸ Subgroup.hypercenter G) =
      (Subgroup.fittingSubgroup G).map (QuotientGroup.mk' (Subgroup.hypercenter G)) :=
  Subgroup.fittingSubgroup_quotient_hypercenter

section

variable {G : Type*} [Group G] [Finite G]

private lemma pCore_le_sylow_of_fact {K : Type*} [Group K] [Finite K] {p : ℕ} [Fact p.Prime]
    (P : Sylow p K) : Subgroup.pCore p K ≤ P := by
  rw [Subgroup.pCore_eq_iInf_sylow]; exact iInf_le _ P

private lemma mem_pCore_of_mem_sylow_of_mem_hypercenter {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) {z : G} (hzP : z ∈ P) (hzH : z ∈ Subgroup.hypercenter G) :
    z ∈ Subgroup.pCore p G := by
  let F := Subgroup.fittingSubgroup G
  let zF : F := ⟨z, Subgroup.hypercenter_le_fittingSubgroup hzH⟩
  obtain ⟨k, hk⟩ := P.isPGroup ⟨z, hzP⟩
  have hzp : IsPGroup p (Subgroup.zpowers zF) := by
    rintro ⟨_, m, rfl⟩
    refine ⟨k, Subtype.ext <| Subtype.ext ?_⟩
    change ((zF : G) ^ m) ^ p ^ k = 1
    have h1 : ((zF : G) ^ m) ^ p ^ k = ((zF : G) ^ p ^ k) ^ m := by
      calc ((zF : G) ^ m) ^ p ^ k = ((zF : G) ^ m) ^ ((p ^ k : ℕ) : ℤ) := by rw [zpow_natCast]
        _ = (zF : G) ^ (m * (p ^ k : ℕ)) := (zpow_mul (zF : G) m (p ^ k)).symm
        _ = (zF : G) ^ ((p ^ k : ℕ) * m) := by rw [mul_comm]
        _ = ((zF : G) ^ ((p ^ k : ℕ) : ℤ)) ^ m := zpow_mul (zF : G) (p ^ k) m
        _ = ((zF : G) ^ p ^ k) ^ m := by rw [zpow_natCast]
    rw [h1, show (zF : G) ^ p ^ k = 1 from Subtype.ext_iff.mp hk, one_zpow]
  have hz_pi : zF ∈ Subgroup.piCore ({p} : Set ℕ) F :=
    Subgroup.mem_piCore_iff_isPiGroup_zpowers_of_isNilpotent.mpr
      (isPiGroup_singleton_iff_isPGroup.mpr hzp)
  have : ((Subgroup.piCore ({p} : Set ℕ) F).map F.subtype).Normal :=
    ConjAct.normal_of_characteristic_of_normal
  exact Subgroup.le_pCore_of_normal_of_isPGroup
    (isPiGroup_singleton_iff_isPGroup.mp ((Subgroup.isPiGroup_piCore {p} F).map F.subtype))
    ⟨_, hz_pi, rfl⟩

private lemma exists_mul_pCore_piCoreCompl_of_isNilpotent {K : Subgroup G}
    [Group.IsNilpotent K] {p : ℕ} (hp : p.Prime) {w : G} (hw : w ∈ K) :
    ∃ u ∈ (Subgroup.pCore p K).map K.subtype,
      ∃ v ∈ (Subgroup.piCore {r : ℕ | r ≠ p} K).map K.subtype, u * v = w := by
  have : Fact p.Prime := ⟨hp⟩
  let eK := Subgroup.piCoreProdComplMulEquiv ({p} : Set ℕ) K; let pair := eK.symm ⟨w, hw⟩
  have hpi_eq : Subgroup.piCore ({p} : Set ℕ) K = Subgroup.pCore p K := le_antisymm
    ((Subgroup.le_pCore_iff_of_normal).mpr
      (isPiGroup_singleton_iff_isPGroup.mp (Subgroup.isPiGroup_piCore {p} K)))
    ((Subgroup.le_piCore_iff_of_normal).mpr
      (isPiGroup_singleton_iff_isPGroup.mpr (Subgroup.isPGroup_pCore p K)))
  exact ⟨(pair.1.1 : G), ⟨pair.1.1, hpi_eq ▸ pair.1.2, rfl⟩,
    (pair.2.1 : G), ⟨pair.2.1, pair.2.2, rfl⟩,
    congrArg (fun z : K ↦ (z : G)) (eK.apply_symm_apply ⟨w, hw⟩)⟩

private lemma pCore_quotient_hypercenter_eq_map {p : ℕ} (hp : p.Prime) :
    Subgroup.pCore p (G ⧸ Subgroup.hypercenter G) =
      (Subgroup.pCore p G).map (QuotientGroup.mk' (Subgroup.hypercenter G)) := by
  let H := Subgroup.hypercenter G; let π := QuotientGroup.mk' H
  have hfact : Fact p.Prime := ⟨hp⟩
  have hN_pi : (Subgroup.piCore {r : ℕ | r ≠ p} G).Normal := Subgroup.instNormalPiCore (G := G) _
  apply le_antisymm
  · intro q hq; obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective H q
    have hgF : g ∈ Subgroup.fittingSubgroup G := by
      have hmem : π g ∈ Subgroup.fittingSubgroup (G ⧸ H) := Subgroup.pCore_le_fittingSubgroup hq
      rw [Subgroup.fittingSubgroup_quotient_hypercenter] at hmem
      obtain ⟨f, hf, hfg⟩ := Subgroup.mem_map.mp hmem
      simpa using (Subgroup.fittingSubgroup G).mul_mem hf
        (Subgroup.hypercenter_le_fittingSubgroup (QuotientGroup.eq.mp hfg))
    let F := Subgroup.fittingSubgroup G
    obtain ⟨a, ha_F, b, hb_F, rfl⟩ := exists_mul_pCore_piCoreCompl_of_isNilpotent hp hgF
    have ha : a ∈ Subgroup.pCore p G := by
      have : ((Subgroup.pCore p F).map F.subtype).Normal :=
        ConjAct.normal_of_characteristic_of_normal
      exact Subgroup.le_pCore_of_normal_of_isPGroup ((Subgroup.isPGroup_pCore p F).map _) ha_F
    have hb_in : b ∈ Subgroup.piCore {r : ℕ | r ≠ p} G := by
      have : ((Subgroup.piCore {r : ℕ | r ≠ p} F).map F.subtype).Normal :=
        ConjAct.normal_of_characteristic_of_normal
      exact Subgroup.le_piCore_of_isPiGroup
        ((Subgroup.isPiGroup_piCore {r : ℕ | r ≠ p} F).map _) hb_F
    have hcomm : Commute a b := by
      have hdisj := IsPiGroup.disjoint_of_disjoint disjoint_compl_right
        (isPiGroup_singleton_iff_isPGroup.mpr (Subgroup.isPGroup_pCore p G))
        (Subgroup.isPiGroup_piCore {r : ℕ | r ≠ p} G)
      exact (commute_iff_eq a b).mpr <| (Subgroup.commute_of_normal_of_disjoint
        (Subgroup.pCore p G) (Subgroup.piCore {r : ℕ | r ≠ p} G)
        (Subgroup.instNormalPCore p) hN_pi hdisj a b ha hb_in).eq
    obtain ⟨ka, hka⟩ := (Subgroup.isPGroup_pCore p G) ⟨a, ha⟩
    have hdvd_a : orderOf (π a) ∣ p ^ ka := orderOf_dvd_of_pow_eq_one <| by
      rw [← map_pow, show a ^ p ^ ka = 1 from Subtype.ext_iff.mp hka, map_one]
    have hcop_pb : Nat.Coprime p (orderOf b) := hp.coprime_iff_not_dvd.mpr fun hdvd ↦
      (Subgroup.isPiGroup_piCore {r : ℕ | r ≠ p} G ⟨b, hb_in⟩).2 p hp (by simpa using hdvd) rfl
    have hcop_ab : Nat.Coprime (orderOf (π a)) (orderOf (π b)) :=
      Nat.Coprime.coprime_dvd_left hdvd_a
        ((hcop_pb.pow_left ka).coprime_dvd_right (orderOf_map_dvd π b))
    have hord_prod : orderOf (π (a * b)) = orderOf (π a) * orderOf (π b) := by
      rw [map_mul]; exact (hcomm.map π).orderOf_mul_eq_mul_orderOf_of_coprime hcop_ab
    obtain ⟨kg, hkg⟩ := (Subgroup.isPGroup_pCore p (G ⧸ H)) ⟨π (a * b), hq⟩
    have hdvd_g : orderOf (π (a * b)) ∣ p ^ kg := orderOf_dvd_of_pow_eq_one (Subtype.ext_iff.mp hkg)
    have hπb_one : π b = 1 := by
      rw [hord_prod] at hdvd_g
      exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
        ((hcop_pb.symm.pow_right kg).coprime_dvd_left (orderOf_map_dvd π b))
        (dvd_refl _) ((dvd_mul_left _ _).trans hdvd_g))
    exact Subgroup.mem_map.mpr ⟨a, ha, by rw [map_mul, hπb_one, mul_one]⟩
  · have : ((Subgroup.pCore p G).map π).Normal :=
      Subgroup.Normal.map inferInstance π (QuotientGroup.mk'_surjective H)
    exact Subgroup.le_pCore_of_normal_of_isPGroup ((Subgroup.isPGroup_pCore p G).map π)

private lemma sylow_inf_conj_map_hypercenter {p : ℕ} [Fact p.Prime] (P : Sylow p G) (g : G) :
    let H := Subgroup.hypercenter G; let π := QuotientGroup.mk' H
    ((P : Subgroup G) ⊓ ((g • P : Sylow p G) : Subgroup G)).map π =
      ((P.mapSurjective (QuotientGroup.mk'_surjective H) : Sylow p (G ⧸ H)) :
        Subgroup (G ⧸ H)) ⊓
      ((π g • P.mapSurjective (QuotientGroup.mk'_surjective H) : Sylow p (G ⧸ H)) :
        Subgroup (G ⧸ H)) := by
  intro H π; have hp : p.Prime := Fact.out
  have hN_pi : (Subgroup.piCore {r : ℕ | r ≠ p} G).Normal := Subgroup.instNormalPiCore (G := G) _
  have hP_eq : ((P.mapSurjective (QuotientGroup.mk'_surjective H) : Sylow p (G ⧸ H)) :
      Subgroup (G ⧸ H)) = (P : Subgroup G).map π :=
    Sylow.coe_mapSurjective (QuotientGroup.mk'_surjective H) P
  have hgP_eq : ((π g • P.mapSurjective (QuotientGroup.mk'_surjective H) : Sylow p (G ⧸ H)) :
      Subgroup (G ⧸ H)) = ((g • P : Sylow p G) : Subgroup G).map π := by
    rw [Sylow.coe_subgroup_smul, Sylow.coe_mapSurjective (QuotientGroup.mk'_surjective H) P,
      Sylow.coe_subgroup_smul]
    change ((P : Subgroup G).map π).map (MulAut.conj (π g)).toMonoidHom =
      ((P : Subgroup G).map (MulAut.conj g).toMonoidHom).map π
    rw [Subgroup.map_map, Subgroup.map_map]
    exact congrArg (Subgroup.map · (P : Subgroup G)) (by ext y; simp [MulAut.conj_apply])
  rw [hP_eq, hgP_eq]; apply le_antisymm (Subgroup.map_inf_le _ _ π)
  rintro _ ⟨⟨y, hyP, rfl⟩, ⟨z, hzgP, hyz⟩⟩
  have hdiff : y⁻¹ * z ∈ H := QuotientGroup.eq.mp hyz.symm
  have hH_nil : Group.IsNilpotent H :=
    (Group.isNilpotent_congr (Subgroup.subgroupOfEquivOfLe
      Subgroup.hypercenter_le_fittingSubgroup)).mp (Subgroup.isNilpotent _)
  obtain ⟨u, hu_H, v, hv_H, huv⟩ := exists_mul_pCore_piCoreCompl_of_isNilpotent hp hdiff
  have hu_core : u ∈ Subgroup.pCore p G := by
    have : ((Subgroup.pCore p H).map H.subtype).Normal := ConjAct.normal_of_characteristic_of_normal
    exact Subgroup.le_pCore_of_normal_of_isPGroup ((Subgroup.isPGroup_pCore p H).map _) hu_H
  have hv_pi : v ∈ Subgroup.piCore {r : ℕ | r ≠ p} G := by
    have : ((Subgroup.piCore {r : ℕ | r ≠ p} H).map H.subtype).Normal :=
      ConjAct.normal_of_characteristic_of_normal
    exact Subgroup.le_piCore_of_isPiGroup ((Subgroup.isPiGroup_piCore {r : ℕ | r ≠ p} H).map _) hv_H
  have hv_mem_H : v ∈ H := Subgroup.map_subtype_le _ hv_H
  have hu_mem_H : u ∈ H := Subgroup.map_subtype_le _ hu_H
  have hv_norm : v ∈ Subgroup.normalizer ((g • P : Sylow p G) : Set G) := by
    have hle : Subgroup.hypercenter G ≤ Subgroup.normalizer ((g • P : Sylow p G) : Set G) := by
      rw [Subgroup.hypercenter_eq_iInf_normalizer_sylow]
      exact iInf₂_le_of_le p hp (iInf_le _ (g • P))
    exact hle hv_mem_H
  have hcomm_zv : Commute z v⁻¹ := by
    have hdisj := IsPiGroup.disjoint_of_disjoint disjoint_compl_right
      (isPiGroup_singleton_iff_isPGroup.mpr (g • P).isPGroup)
      (Subgroup.isPiGroup_piCore {r : ℕ | r ≠ p} G)
    have hcomm_P : z⁻¹ * v⁻¹ * z * v ∈ ((g • P : Sylow p G) : Subgroup G) := by
      have hv_inv_norm : v⁻¹ ∈ Subgroup.normalizer ((g • P : Sylow p G) : Set G) :=
        (Subgroup.normalizer _).inv_mem hv_norm
      have h1 : v⁻¹ * z * (v⁻¹)⁻¹ ∈ ((g • P : Sylow p G) : Subgroup G) :=
        (Subgroup.mem_normalizer_iff.mp hv_inv_norm z).mp hzgP
      simpa [mul_assoc] using (g • P).mul_mem (Subgroup.inv_mem _ hzgP) h1
    have hcomm_pi : z⁻¹ * v⁻¹ * z * v ∈ Subgroup.piCore {r : ℕ | r ≠ p} G :=
      (Subgroup.piCore {r : ℕ | r ≠ p} G).mul_mem
        (by simpa [mul_assoc] using
          hN_pi.conj_mem v⁻¹ ((Subgroup.piCore {r : ℕ | r ≠ p} G).inv_mem hv_pi) z⁻¹) hv_pi
    have h1 : z⁻¹ * v⁻¹ * z * v = 1 :=
      Subgroup.mem_bot.mp (disjoint_iff.mp hdisj ▸ ⟨hcomm_P, hcomm_pi⟩)
    exact (commute_iff_eq z v⁻¹).mpr (by
      calc z * v⁻¹ = z * (z⁻¹ * v⁻¹ * z * v) * v⁻¹ := by rw [h1, mul_one]
        _ = v⁻¹ * z := by group)
  have h_eq : y * u = z * v⁻¹ := by
    calc y * u = y * (u * v) * v⁻¹ := by group
      _ = y * (y⁻¹ * z) * v⁻¹ := by rw [huv]
      _ = z * v⁻¹ := by group
  have hyu_P : y * u ∈ P := P.mul_mem hyP (pCore_le_sylow_of_fact P hu_core)
  obtain ⟨ku, hku⟩ := P.isPGroup ⟨y * u, hyu_P⟩; obtain ⟨kz, hkz⟩ := (g • P).isPGroup ⟨z, hzgP⟩
  have hcop_pv : Nat.Coprime p (orderOf v⁻¹) := by
    rw [orderOf_inv]; exact hp.coprime_iff_not_dvd.mpr fun hdvd ↦
      (Subgroup.isPiGroup_piCore {r : ℕ | r ≠ p} G ⟨v, hv_pi⟩).2 p hp (by simpa using hdvd) rfl
  have hcop_zv : Nat.Coprime (orderOf z) (orderOf v⁻¹) :=
    Nat.Coprime.coprime_dvd_left (orderOf_dvd_of_pow_eq_one (Subtype.ext_iff.mp hkz))
      (hcop_pv.pow_left kz)
  have hv_one : v = 1 := by
    have hdvd_v : orderOf v⁻¹ ∣ p ^ ku := by
      have h1 : orderOf v⁻¹ ∣ orderOf (z * v⁻¹) := by
        rw [hcomm_zv.orderOf_mul_eq_mul_orderOf_of_coprime hcop_zv]; exact dvd_mul_left _ _
      rw [← h_eq] at h1; exact h1.trans (orderOf_dvd_of_pow_eq_one (Subtype.ext_iff.mp hku))
    exact inv_eq_one.mp (orderOf_eq_one_iff.mp
      (Nat.eq_one_of_dvd_coprimes (hcop_pv.symm.pow_right ku) (dvd_refl (orderOf v⁻¹)) hdvd_v))
  refine Subgroup.mem_map.mpr
    ⟨y * u, ⟨hyu_P, by rw [h_eq, hv_one, inv_one, mul_one]; exact hzgP⟩, ?_⟩
  have hπu : π u = 1 :=
    (QuotientGroup.mk'_apply H u).trans ((QuotientGroup.eq_one_iff u).mpr hu_mem_H)
  rw [map_mul, hπu, mul_one]

private lemma sylow_inf_le_iff_quotient_hypercenter {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) (g x : G) :
    let H := Subgroup.hypercenter G; let π := QuotientGroup.mk' H
    ((P.mapSurjective (QuotientGroup.mk'_surjective H) : Sylow p (G ⧸ H)) : Subgroup (G ⧸ H)) ⊓
        ((π g • P.mapSurjective (QuotientGroup.mk'_surjective H) : Sylow p (G ⧸ H)) :
          Subgroup (G ⧸ H)) ≤
      ((P.mapSurjective (QuotientGroup.mk'_surjective H) : Sylow p (G ⧸ H)) : Subgroup (G ⧸ H)) ⊓
        ((π x • P.mapSurjective (QuotientGroup.mk'_surjective H) : Sylow p (G ⧸ H)) :
          Subgroup (G ⧸ H)) ↔
    (P : Subgroup G) ⊓ ((g • P : Sylow p G) : Subgroup G) ≤
      (P : Subgroup G) ⊓ ((x • P : Sylow p G) : Subgroup G) := by
  intro H π; rw [← sylow_inf_conj_map_hypercenter P g, ← sylow_inf_conj_map_hypercenter P x]
  refine ⟨fun hle a ha ↦ ?_, Subgroup.map_mono⟩
  obtain ⟨b, hb, hba⟩ := Subgroup.mem_map.mp (hle (Subgroup.mem_map_of_mem π ha))
  have hdiff_core := mem_pCore_of_mem_sylow_of_mem_hypercenter P
    (P.mul_mem (P.inv_mem hb.1) ha.1) (QuotientGroup.eq.mp hba)
  have hcore_le : Subgroup.pCore p G ≤ (P : Subgroup G) ⊓ ((x • P : Sylow p G) : Subgroup G) :=
    le_inf (pCore_le_sylow_of_fact P) (pCore_le_sylow_of_fact (x • P))
  simpa using
    ((P : Subgroup G) ⊓ ((x • P : Sylow p G) : Subgroup G)).mul_mem hb (hcore_le hdiff_core)

private lemma sylow_quotient_hypercenter_mem_goodElements_iff {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) (x : G) :
    let H := Subgroup.hypercenter G; let π := QuotientGroup.mk' H
    π x ∈ (P.mapSurjective (QuotientGroup.mk'_surjective H)).goodElements ↔ x ∈ P.goodElements := by
  intro H π; simp only [Sylow.mem_goodElements_iff_forall]
  refine ⟨fun hq g hle ↦ (sylow_inf_le_iff_quotient_hypercenter P x g).mp
    (hq (π g) ((sylow_inf_le_iff_quotient_hypercenter P g x).mpr hle)), fun hG q hle ↦ ?_⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective H q
  exact (sylow_inf_le_iff_quotient_hypercenter P x g).mpr
    (hG g ((sylow_inf_le_iff_quotient_hypercenter P g x).mp hle))

private lemma sylow_quotient_hypercenter_inf_pCore_iff {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) (x : G) :
    let H := Subgroup.hypercenter G; let π := QuotientGroup.mk' H
    ((P.mapSurjective (QuotientGroup.mk'_surjective H) : Sylow p (G ⧸ H)) : Subgroup (G ⧸ H)) ⊓
      ((π x • P.mapSurjective (QuotientGroup.mk'_surjective H) : Sylow p (G ⧸ H)) :
        Subgroup (G ⧸ H)) = Subgroup.pCore p (G ⧸ H) ↔
    (P : Subgroup G) ⊓ ((x • P : Sylow p G) : Subgroup G) = Subgroup.pCore p G := by
  intro H π; rw [← sylow_inf_conj_map_hypercenter P x, pCore_quotient_hypercenter_eq_map Fact.out]
  refine ⟨fun hquot ↦ le_antisymm ?_ (le_inf (pCore_le_sylow_of_fact P)
      (pCore_le_sylow_of_fact (x • P))), fun hG ↦ congrArg (Subgroup.map π) hG⟩
  intro y hy; obtain ⟨c, hc, hcy⟩ := Subgroup.mem_map.mp (hquot ▸ Subgroup.mem_map_of_mem π hy)
  have hdiff_core := mem_pCore_of_mem_sylow_of_mem_hypercenter P
    (P.mul_mem (P.inv_mem (pCore_le_sylow_of_fact P hc)) hy.1) (QuotientGroup.eq.mp hcy)
  simpa using (Subgroup.pCore p G).mul_mem hc hdiff_core

end

/-- **Hypercenter reduction for core Sylow synchronization (Section 2.1)**: a finite group $G$
satisfies `Group.CoreSylowSynchronizationFor G` if and only if $G / \mathcal{H}(G)$ does. -/
theorem coreSylowSynchronizationFor_quotient_hypercenter_iff (G : Type*) [Group G] [Finite G] :
    Group.CoreSylowSynchronizationFor (G ⧸ Subgroup.hypercenter G) ↔
      Group.CoreSylowSynchronizationFor G := by
  let H := Subgroup.hypercenter G; let π := QuotientGroup.mk' H
  refine ⟨fun hquot ι _ p hp_inj hp_prime P ↦ ?_, fun hG ι _ p hp_inj hp_prime Q ↦ ?_⟩
  · have : ∀ i, Fact (p i).Prime := fun i ↦ ⟨hp_prime i⟩
    obtain ⟨xbar, hxbar⟩ := hquot ι p hp_inj hp_prime fun i ↦
      (P i).mapSurjective (QuotientGroup.mk'_surjective H)
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective H xbar
    exact ⟨x, fun i ↦ (sylow_quotient_hypercenter_inf_pCore_iff (P i) x).mp (hxbar i)⟩
  · have : ∀ i, Fact (p i).Prime := fun i ↦ ⟨hp_prime i⟩
    have hlift : ∀ i, ∃ P : Sylow (p i) G,
        P.mapSurjective (QuotientGroup.mk'_surjective H) = Q i := fun i ↦
      Sylow.mapSurjective_surjective (QuotientGroup.mk'_surjective H) (p i) (Q i)
    obtain ⟨x, hx⟩ := hG ι p hp_inj hp_prime fun i ↦ (hlift i).choose
    refine ⟨π x, fun i ↦ ?_⟩; rw [← (hlift i).choose_spec]
    exact (sylow_quotient_hypercenter_inf_pCore_iff (hlift i).choose x).mpr (hx i)

/-- **Hypercenter reduction for Sylow synchronization (Section 2.1)**: a finite group $G$
satisfies `Group.SylowSynchronizationFor G` if and only if $G / \mathcal{H}(G)$ does. -/
theorem sylowSynchronizationFor_quotient_hypercenter_iff (G : Type*) [Group G] [Finite G] :
    Group.SylowSynchronizationFor (G ⧸ Subgroup.hypercenter G) ↔
      Group.SylowSynchronizationFor G := by
  let H := Subgroup.hypercenter G; let π := QuotientGroup.mk' H
  refine ⟨fun hquot ι _ p hp_inj hp_prime P ↦ ?_, fun hG ι _ p hp_inj hp_prime Q ↦ ?_⟩
  · have : ∀ i, Fact (p i).Prime := fun i ↦ ⟨hp_prime i⟩
    obtain ⟨xbar, hxbar⟩ := hquot ι p hp_inj hp_prime fun i ↦
      (P i).mapSurjective (QuotientGroup.mk'_surjective H)
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective H xbar
    exact ⟨x, fun i ↦ (sylow_quotient_hypercenter_mem_goodElements_iff (P i) x).mp (hxbar i)⟩
  · have : ∀ i, Fact (p i).Prime := fun i ↦ ⟨hp_prime i⟩
    have hlift : ∀ i, ∃ P : Sylow (p i) G,
        P.mapSurjective (QuotientGroup.mk'_surjective H) = Q i := fun i ↦
      Sylow.mapSurjective_surjective (QuotientGroup.mk'_surjective H) (p i) (Q i)
    obtain ⟨x, hx⟩ := hG ι p hp_inj hp_prime fun i ↦ (hlift i).choose
    refine ⟨π x, fun i ↦ ?_⟩; rw [← (hlift i).choose_spec]
    exact (sylow_quotient_hypercenter_mem_goodElements_iff (hlift i).choose x).mpr (hx i)

end HypercenterAndReduction

/-! ### 2. Semidirect centralizers and classical intersection theorems (Section 2.2) -/

section SemidirectAndClassical

/-- **Lemma 2.4 (external semidirect product)**: in $G = V \rtimes_\varphi K$, for every $v \in V$
we have $C_K(v) = K \cap K^v$. -/
theorem semidirectProduct_centralizer_inr_eq_inf_conj {V K : Type*} [Group V] [Group K]
    {φ : K →* MulAut V} (v : V) :
    let K_sub : Subgroup (V ⋊[φ] K) := (SemidirectProduct.inr : K →* V ⋊[φ] K).range
    K_sub ⊓ Subgroup.centralizer {(SemidirectProduct.inl v : V ⋊[φ] K)} =
      K_sub ⊓ MulAut.conj (SemidirectProduct.inl v : V ⋊[φ] K) • K_sub := by
  let N_sub : Subgroup (V ⋊[φ] K) := (SemidirectProduct.inl : V →* V ⋊[φ] K).range
  let K_sub : Subgroup (V ⋊[φ] K) := (SemidirectProduct.inr : K →* V ⋊[φ] K).range
  have : N_sub.Normal := by
    rw [show N_sub = (SemidirectProduct.rightHom : V ⋊[φ] K →* K).ker from
      SemidirectProduct.range_inl_eq_ker_rightHom]
    exact (SemidirectProduct.rightHom : V ⋊[φ] K →* K).normal_ker
  have hNK : N_sub ⊓ K_sub = ⊥ := by
    ext x; simp only [N_sub, K_sub, Subgroup.mem_inf, Subgroup.mem_bot, MonoidHom.mem_range]
    refine ⟨fun ⟨⟨w, hw⟩, ⟨k, hk⟩⟩ ↦ ?_, fun hx ↦ hx ▸ ⟨⟨1, map_one _⟩, ⟨1, map_one _⟩⟩⟩
    have hk1 : k = 1 := by simpa using (congrArg SemidirectProduct.right (hw.trans hk.symm)).symm
    rw [← hk, hk1, map_one]
  exact (Subgroup.inf_conj_eq_inf_centralizer_of_normal_disjoint hNK ⟨v, rfl⟩).symm

/-- **Lemma 2.4 (internal semidirect product)**: $K \cap (v K v^{-1}) = K \cap C_G(\{v\})$ when
$N \trianglelefteq G$, $N \cap K = \bot$, and $v \in N$. -/
theorem inf_conj_eq_inf_centralizer_of_normal_disjoint {G : Type*} [Group G]
    {N K : Subgroup G} [N.Normal] (hNK : N ⊓ K = ⊥) {v : G} (hv : v ∈ N) :
    K ⊓ MulAut.conj v • K = K ⊓ Subgroup.centralizer {v} :=
  Subgroup.inf_conj_eq_inf_centralizer_of_normal_disjoint hNK hv

/-- **Theorem 2.5 (Itô, solvable odd-order case)** at a prime $p$. -/
theorem hasSylowCoreIntersectionAt_of_isSolvable_odd {G : Type u} [Group G] [Finite G]
    [Group.IsSolvable G] (hodd : Odd (Nat.card G)) {p : ℕ} (hp : p.Prime) :
    Group.HasSylowCoreIntersectionAt p G :=
  Group.hasSylowCoreIntersectionAt_of_isSolvable_odd hodd hp

/-- **Theorem 2.5 (Itô, solvable odd-order case)**: every finite solvable group of odd order
satisfies $(*)$. -/
theorem hasSylowCoreIntersection_of_isSolvable_odd {G : Type u} [Group G] [Finite G]
    [Group.IsSolvable G] (hodd : Odd (Nat.card G)) : Group.HasSylowCoreIntersection G :=
  Group.hasSylowCoreIntersection_of_isSolvable_odd hodd

/-- **Theorem 2.5 (Itô)** at a prime $p$. -/
theorem hasSylowCoreIntersectionAt_of_odd {G : Type u} [Group G] [Finite G]
    (hodd : Odd (Nat.card G)) {p : ℕ} (hp : p.Prime) : Group.HasSylowCoreIntersectionAt p G :=
  Group.hasSylowCoreIntersectionAt_of_odd hodd hp

/-- **Theorem 2.5 (Itô)**: every finite group of odd order satisfies $(*)$. -/
theorem hasSylowCoreIntersection_of_odd {G : Type u} [Group G] [Finite G]
    (hodd : Odd (Nat.card G)) : Group.HasSylowCoreIntersection G :=
  Group.hasSylowCoreIntersection_of_odd hodd

/-- **Theorem 2.6 (Mazurov–Zenkov, prime-cyclic case)**: every abelian finite simple group
satisfies $(*)$. -/
theorem hasSylowCoreIntersection_of_isPrimeCyclicSimple {G : Type*} [Group G]
    (hG : Group.IsPrimeCyclicSimple G) : Group.HasSylowCoreIntersection G :=
  PaperLib.Group.IsPrimeCyclicSimple.hasSylowCoreIntersection hG

/-- **Theorem 2.6 (Mazurov–Zenkov, $A_5$ base case)**: the alternating group $A_5$ satisfies
$(*)$. -/
theorem hasSylowCoreIntersection_alternatingGroup_fin_five :
    Group.HasSylowCoreIntersection (alternatingGroup (Fin 5)) :=
  PaperLib.Group.hasSylowCoreIntersection_alternatingGroup_fin_five

/-- **Theorem 2.6 (Mazurov–Zenkov, asymptotic alternating family)**: for all sufficiently large $n$,
$A_n$ satisfies $(*)$. -/
theorem exists_hasSylowCoreIntersection_alternatingGroup_of_large :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, Group.HasSylowCoreIntersection (alternatingGroup (Fin n)) :=
  PaperLib.Group.exists_hasSylowCoreIntersection_alternatingGroup_of_large

/-- **Brodkey's theorem**: an abelian Sylow $p$-subgroup implies $(*)_p$. -/
theorem hasSylowCoreIntersectionAt_of_isMulCommutative_sylow {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (P : Sylow p G) [IsMulCommutative P] :
    Group.HasSylowCoreIntersectionAt p G :=
  Group.hasSylowCoreIntersectionAt_of_isMulCommutative_sylow hp P

/-- **Theorem 2.7 (Bialostocki, solvable odd-order Hall $\pi$-subgroup form)**. -/
theorem exists_conj_inf_eq_piCore_of_isHallPiSubgroup_of_isSolvable_odd
    {G : Type u} [Group G] [Finite G] [Group.IsSolvable G] (hodd : Odd (Nat.card G))
    {π : Set ℕ} {H : Subgroup G} [Group.IsNilpotent H] (hH : H.IsHallPiSubgroup π) :
    ∃ x : G, H ⊓ MulAut.conj x • H = Subgroup.piCore π G :=
  hH.exists_conj_inf_eq_piCore_of_isSolvable_odd hodd

/-- **Theorem 2.7 (Bialostocki, solvable odd-order `IsHallSubgroup` form)**. -/
theorem exists_conj_inf_eq_normalCore_of_isHallSubgroup_of_isSolvable_odd
    {G : Type u} [Group G] [Finite G] [Group.IsSolvable G] (hodd : Odd (Nat.card G))
    {H : Subgroup G} [Group.IsNilpotent H] (hH : H.IsHallSubgroup) :
    ∃ x : G, H ⊓ MulAut.conj x • H = H.normalCore :=
  hH.exists_conj_inf_eq_normalCore_of_isSolvable_odd hodd

/-- **Theorem 2.7 (Bialostocki, Hall $\pi$-subgroup form)**. -/
theorem exists_conj_inf_eq_piCore_of_isHallPiSubgroup_of_odd
    {G : Type u} [Group G] [Finite G] (hodd : Odd (Nat.card G))
    {π : Set ℕ} {H : Subgroup G} [Group.IsNilpotent H] (hH : H.IsHallPiSubgroup π) :
    ∃ x : G, H ⊓ MulAut.conj x • H = Subgroup.piCore π G :=
  hH.exists_conj_inf_eq_piCore_of_odd hodd

/-- **Theorem 2.7 (Bialostocki, `IsHallSubgroup` form)**. -/
theorem exists_conj_inf_eq_normalCore_of_isHallSubgroup_of_odd
    {G : Type u} [Group G] [Finite G] (hodd : Odd (Nat.card G))
    {H : Subgroup G} [Group.IsNilpotent H] (hH : H.IsHallSubgroup) :
    ∃ x : G, H ⊓ MulAut.conj x • H = H.normalCore :=
  hH.exists_conj_inf_eq_normalCore_of_odd hodd

/-- **Wreath-product core sharpness (Section 2.2)**: in $G = H_0 \wr C_n$ with $H_0$ finite and
$b \le n$, any $b$ conjugates of `Subgroup.wreathVanishingZero H₀ n` intersect in size
$\ge |H_0|^{n - b}$. -/
theorem natCard_iInf_conj_wreathVanishingZero_ge {H₀ : Type*} [Group H₀] [Finite H₀]
    {n : ℕ} [NeZero n] {b : ℕ} (hb : b ≤ n)
    (g : Fin b → TauCeti.PermutationWreathProduct H₀ (Multiplicative (ZMod n)) (ZMod n)) :
    Nat.card H₀ ^ (n - b) ≤
      Nat.card ↥(⨅ j : Fin b, MulAut.conj (g j) • Subgroup.wreathVanishingZero H₀ n) :=
  Subgroup.natCard_iInf_conj_wreathVanishingZero_ge hb g

/-- **Wreath-product odd-order sharpness witness (Section 2.2)** on $(\mathbb{Z}/3\mathbb{Z}) \wr
C_3$ of order $81$. -/
theorem wreathVanishingZero_odd_order_sharpness_witness :
    let H₀ := Multiplicative (ZMod 3)
    let G := TauCeti.PermutationWreathProduct H₀ H₀ (ZMod 3)
    let A := Subgroup.wreathVanishingZero H₀ 3
    Nontrivial G ∧ Nat.card G = 81 ∧ Odd (Nat.card G) ∧ IsMulCommutative A ∧ A.normalCore = ⊥ ∧
      ∀ x : G, 3 ≤ Nat.card ↥(A ⊓ MulAut.conj x • A) ∧ A ⊓ MulAut.conj x • A ≠ A.normalCore :=
  Subgroup.wreathVanishingZero_odd_order_sharpness_witness

/-- **Theorem 2.8 (Zenkov)**: for every finite group $G$ and abelian $A \le G$, there exists
$x \in G$ with $A \cap (x A x^{-1}) \le F(G)$. -/
theorem exists_conj_self_inf_le_fittingSubgroup_of_isMulCommutative {G : Type*} [Group G]
    [Finite G] (A : Subgroup G) [IsMulCommutative A] :
    ∃ x : G, A ⊓ MulAut.conj x • A ≤ Subgroup.fittingSubgroup G :=
  Subgroup.exists_conj_self_inf_le_fittingSubgroup_of_isMulCommutative A

/-- **Lemma 2.9 (Mann, solvable odd-order case)**: if $G$ is finite solvable of odd order and
$H \le G$ is nilpotent with $F(G) \le H$, then $H \cap (x H x^{-1}) = F(G)$ for some $x \in G$. -/
theorem exists_conj_inf_eq_fittingSubgroup_of_isSolvable_odd {G : Type u} [Group G] [Finite G]
    [Group.IsSolvable G] (hodd : Odd (Nat.card G)) {H : Subgroup G} [Group.IsNilpotent H]
    (hFH : Subgroup.fittingSubgroup G ≤ H) :
    ∃ x : G, H ⊓ MulAut.conj x • H = Subgroup.fittingSubgroup G :=
  Subgroup.exists_conj_inf_eq_fittingSubgroup_of_isSolvable_odd hodd hFH

/-- **Lemma 2.9 (Mann)**: if $G$ is finite of odd order and $H \le G$ is nilpotent with
$F(G) \le H$, then $H \cap (x H x^{-1}) = F(G)$ for some $x \in G$. -/
theorem exists_conj_inf_eq_fittingSubgroup_of_odd {G : Type u} [Group G] [Finite G]
    (hodd : Odd (Nat.card G)) {H : Subgroup G} [Group.IsNilpotent H]
    (hFH : Subgroup.fittingSubgroup G ≤ H) :
    ∃ x : G, H ⊓ MulAut.conj x • H = Subgroup.fittingSubgroup G :=
  Subgroup.exists_conj_inf_eq_fittingSubgroup_of_odd hodd hFH

end SemidirectAndClassical

/-! ### 3. Maximal and Fitting-coprime nilpotent subgroups in odd-order groups (Lemma 2.10) -/

section Lemma2_10

private lemma mem_sup_of_normal_left {G : Type*} [Group G] {A B : Subgroup G} [hA : A.Normal]
    {g : G} (hg : g ∈ A ⊔ B) : ∃ a ∈ A, ∃ b ∈ B, a * b = g := by
  let AB : Subgroup G :=
    { carrier := {x | ∃ a ∈ A, ∃ b ∈ B, a * b = x}
      one_mem' := ⟨1, A.one_mem, 1, B.one_mem, one_mul 1⟩
      mul_mem' := by
        rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
        exact ⟨a₁ * (b₁ * a₂ * b₁⁻¹), A.mul_mem ha₁ (hA.conj_mem a₂ ha₂ b₁),
          b₁ * b₂, B.mul_mem hb₁ hb₂, by group⟩
      inv_mem' := by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        exact ⟨b⁻¹ * a⁻¹ * b, by simpa [mul_assoc] using hA.conj_mem a⁻¹ (A.inv_mem ha) b⁻¹,
          b⁻¹, B.inv_mem hb, by group⟩ }
  exact (sup_le (fun a ha ↦ ⟨a, ha, 1, B.one_mem, mul_one a⟩)
    (fun b hb ↦ ⟨1, A.one_mem, b, hb, one_mul b⟩) : A ⊔ B ≤ AB) hg

private lemma index_eq_card_of_sup_top_of_inf_bot {G : Type*} [Group G] [Finite G]
    {N H : Subgroup G} [N.Normal] (hNH_top : N ⊔ H = ⊤) (hNH_bot : N ⊓ H = ⊥) :
    H.index = Nat.card N := by
  let φ : H →* G ⧸ N := (QuotientGroup.mk' N).comp H.subtype
  have hφ_inj : Function.Injective φ := (injective_iff_map_eq_one φ).mpr fun h hh ↦
    Subtype.ext (Subgroup.mem_bot.mp (hNH_bot ▸ ⟨(QuotientGroup.eq_one_iff (h : G)).mp hh, h.2⟩))
  have hφ_surj : Function.Surjective φ := fun q ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
    obtain ⟨n, hn, h, hh, rfl⟩ := mem_sup_of_normal_left (hNH_top ▸ Subgroup.mem_top g)
    refine ⟨⟨h, hh⟩, ?_⟩; change QuotientGroup.mk' N h = QuotientGroup.mk' N (n * h)
    rw [map_mul, QuotientGroup.mk'_apply N n, (QuotientGroup.eq_one_iff n).mpr hn, one_mul]
  have hcard_iso : Nat.card H = Nat.card (G ⧸ N) :=
    Nat.card_congr (MulEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).toEquiv
  have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup N; rw [← hcard_iso] at h2
  exact Nat.mul_left_cancel Nat.card_pos (H.card_mul_index.trans h2)

private lemma natCard_subgroup_lt_of_lt_top {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} (hH : H < ⊤) : Nat.card H < Nat.card G := by
  classical
  have : Fintype G := Fintype.ofFinite G
  obtain ⟨g, hg⟩ : ∃ g : G, g ∉ H := by
    by_contra h; push Not at h; exact hH.ne (top_unique fun x _ ↦ h x)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_not_surjective H.subtype H.subtype_injective fun hsurj ↦ by
    obtain ⟨⟨x, hx⟩, rfl⟩ := hsurj g; exact hg hx

private lemma exists_mem_center_ne_one_of_isNilpotent {G : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] {N : Subgroup G} [N.Normal] (hN : N ≠ ⊥) :
    ∃ z ∈ N, z ≠ 1 ∧ z ∈ Subgroup.center G := by
  obtain ⟨M, hMmin, hMN⟩ := Subgroup.exists_isMinimalNormal_le_of_normal_of_ne_bot hN
  have : M.Normal := hMmin.normal
  have hcomm_ne : ⁅M, (⊤ : Subgroup G)⁆ ≠ M := fun heq ↦ by
    have hstep : ∀ k : ℕ, M ≤ (⊤ : Subgroup G).lowerCentralSeries k := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Subgroup.lowerCentralSeries_succ, ← heq]; exact Subgroup.commutator_mono_left ih
    have hbot := hstep (Group.nilpotencyClass G)
    rw [Subgroup.lowerCentralSeries_nilpotencyClass, le_bot_iff] at hbot; exact hMmin.ne_bot hbot
  have hcomm_bot : ⁅M, (⊤ : Subgroup G)⁆ = ⊥ :=
    (hMmin.eq_bot_or_eq_self inferInstance (Subgroup.commutator_le_left M ⊤)).resolve_right
      hcomm_ne
  have hM_cent : M ≤ Subgroup.center G := fun m hm ↦ Subgroup.mem_center_iff.mpr fun g ↦
    (commute_iff_eq g m).mp (commutatorElement_eq_one_iff_mul_comm.mp
      (Subgroup.mem_bot.mp
        (hcomm_bot ▸ Subgroup.commutator_mem_commutator hm (Subgroup.mem_top g)))).symm
  have : Nontrivial M := (Subgroup.nontrivial_iff_ne_bot M).mpr hMmin.ne_bot
  obtain ⟨z, hz1⟩ := exists_ne (1 : M)
  exact ⟨z.1, hMN z.2, Subtype.coe_ne_coe.mpr hz1, hM_cent z.2⟩

private lemma normal_of_sup_eq_top_of_conj_mem_of_centralizer {G : Type*} [Group G]
    {V H K : Subgroup G} [V.Normal] (hVH : V ⊔ H = ⊤)
    (hV_cent : V ≤ Subgroup.centralizer (K : Set G))
    (hH_conj : ∀ h ∈ H, ∀ c ∈ K, h * c * h⁻¹ ∈ K) : K.Normal :=
  ⟨fun c hc g ↦ by
    obtain ⟨v, hv, h, hh, rfl⟩ := mem_sup_of_normal_left (hVH ▸ Subgroup.mem_top g)
    have hkc : h * c * h⁻¹ ∈ K := hH_conj h hh c hc
    have hc := Subgroup.mem_centralizer_iff.mp (hV_cent hv) (h * c * h⁻¹) hkc
    have hvc : v * (h * c * h⁻¹) * v⁻¹ = h * c * h⁻¹ := by
      calc v * (h * c * h⁻¹) * v⁻¹ = ((h * c * h⁻¹) * v) * v⁻¹ := by rw [hc]
        _ = h * c * h⁻¹ := mul_inv_cancel_right _ _
    rw [show v * h * c * (v * h)⁻¹ = v * (h * c * h⁻¹) * v⁻¹ by group, hvc]; exact hkc⟩

private lemma isMaximal_exists_conj_inf_eq_bot_of_coreFree_isSolvable_odd
    {G : Type u} [Group G] [Finite G] [Group.IsSolvable G] (hodd : Odd (Nat.card G))
    {H : Subgroup G} [Group.IsNilpotent H] (hHmax : IsCoatom H) (hcore : H.normalCore = ⊥) :
    ∃ x : G, H ⊓ MulAut.conj x • H = ⊥ := by
  have : Nontrivial G := by
    by_contra hnot
    have : Subsingleton G := not_nontrivial_iff_subsingleton.mp hnot
    exact hHmax.1 (Subsingleton.elim H ⊤)
  obtain ⟨V, hVmin, -⟩ :=
    Subgroup.exists_isMinimalNormal_le_of_normal_of_ne_bot (K := (⊤ : Subgroup G)) top_ne_bot
  have hVnorm : V.Normal := hVmin.normal
  have hVcomm : IsMulCommutative V := hVmin.isMulCommutative_of_isSolvable
  have hV_gt1 : (1 : ℕ) < Nat.card V :=
    (Subgroup.one_lt_card_iff_ne_bot (H := V)).mpr hVmin.ne_bot
  let p := (Nat.card V).minFac; have hp : p.Prime := Nat.minFac_prime hV_gt1.ne'
  have : Fact p.Prime := ⟨hp⟩
  have hVp : IsPGroup p V := by
    obtain ⟨PV⟩ : Nonempty (Sylow p V) := inferInstance
    have : (PV : Subgroup V).Normal := Subgroup.normal_of_isMulCommutative (PV : Subgroup V)
    have hPV_eq : (PV : Subgroup V) = Subgroup.pCore p V :=
      le_antisymm (Subgroup.le_pCore_of_normal_of_isPGroup PV.isPGroup) (pCore_le_sylow_of_fact PV)
    have hmap_norm : ((PV : Subgroup V).map V.subtype).Normal := by
      rw [hPV_eq]; exact ConjAct.normal_of_characteristic_of_normal
    have hmap_ne : (PV : Subgroup V).map V.subtype ≠ ⊥ := fun hbot ↦ by
      have h1 : Nat.card PV = 1 := by
        rw [show (PV : Subgroup V) = ⊥ from Subgroup.map_subtype_inj.mp (hbot.trans
          (Subgroup.map_bot V.subtype).symm), Subgroup.card_bot]
      have h2 : (1 : ℕ) < Nat.card PV := by
        rw [PV.card_eq_multiplicity]; exact one_lt_pow₀ hp.one_lt
          ((Nat.Prime.factorization_pos_of_dvd hp Nat.card_pos.ne' (Nat.minFac_dvd _)).ne')
      omega
    have hmap_eq : (PV : Subgroup V).map V.subtype = V :=
      (hVmin.eq_bot_or_eq_self hmap_norm (Subgroup.map_subtype_le _)).resolve_left hmap_ne
    exact PV.isPGroup.of_equiv ((Subgroup.equivMapOfInjective _ V.subtype V.subtype_injective).trans
      (MulEquiv.subgroupCongr hmap_eq))
  have hV_cent_self : ∀ {K : Subgroup G}, K ≤ V → V ≤ Subgroup.centralizer (K : Set G) :=
    fun hKV v hv k hk ↦ congrArg Subtype.val (mul_comm' (⟨k, hKV hk⟩ : V) ⟨v, hv⟩)
  have hV_not_le : ¬ (V ≤ H) := fun hVH ↦
    hVmin.ne_bot (le_bot_iff.mp (hcore ▸ Subgroup.normal_le_normalCore.mpr hVH))
  have hVH_top : V ⊔ H = ⊤ := hHmax.2 (V ⊔ H)
    (lt_of_le_of_ne le_sup_right fun heq ↦ hV_not_le (le_sup_left.trans heq.symm.le))
  have hVH_bot : V ⊓ H = ⊥ := by
    have hinf_norm : (V ⊓ H).Normal := normal_of_sup_eq_top_of_conj_mem_of_centralizer hVH_top
      (hV_cent_self inf_le_left) fun h hh x ⟨hxV, hxH⟩ ↦
        ⟨hVnorm.conj_mem x hxV h, H.mul_mem (H.mul_mem hh hxH) (H.inv_mem hh)⟩
    exact (hVmin.eq_bot_or_eq_self hinf_norm inf_le_left).resolve_right
      fun heq ↦ hV_not_le (heq ▸ inf_le_right)
  have hCH_bot : Subgroup.centralizer (V : Set G) ⊓ H = ⊥ := by
    let C := Subgroup.centralizer (V : Set G) ⊓ H
    have hC_norm : C.Normal := normal_of_sup_eq_top_of_conj_mem_of_centralizer hVH_top
      (fun v hv c ⟨hcC, _⟩ ↦ (Subgroup.mem_centralizer_iff.mp hcC v hv).symm)
      fun h hh c ⟨hcC, hcH⟩ ↦
        ⟨Subgroup.mem_centralizer_iff.mpr fun w hw ↦ by
          have hw' : h⁻¹ * w * h ∈ V := by simpa [mul_assoc] using hVnorm.conj_mem w hw h⁻¹
          have hcomm := Subgroup.mem_centralizer_iff.mp hcC (h⁻¹ * w * h) hw'
          calc w * (h * c * h⁻¹) = h * ((h⁻¹ * w * h) * c) * h⁻¹ := by group
            _ = h * (c * (h⁻¹ * w * h)) * h⁻¹ := by rw [hcomm]
            _ = (h * c * h⁻¹) * w := by group, H.mul_mem (H.mul_mem hh hcH) (H.inv_mem hh)⟩
    exact le_bot_iff.mp (hcore ▸ Subgroup.normal_le_normalCore.mpr (inf_le_right : C ≤ H))
  have hH_index : H.index = Nat.card V := index_eq_card_of_sup_top_of_inf_bot hVH_top hVH_bot
  have hp_not_dvd_H : ¬ p ∣ Nat.card H := by
    intro hdvd; let P : Subgroup G := (Subgroup.pCore p H).map H.subtype
    have hP_ne : P ≠ ⊥ := by
      obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := H) p hdvd
      have hz_mem : z ∈ Subgroup.pCore p H :=
        (Subgroup.le_pCore_iff_of_normal.mpr
          (isPiGroup_singleton_iff_isPGroup.mp (Subgroup.isPiGroup_piCore {p} H)))
          (Subgroup.mem_piCore_iff_isPiGroup_zpowers_of_isNilpotent.mpr <|
            isPiGroup_singleton_iff_isPGroup.mpr <|
              IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hz, pow_one]))
      intro hbot; have hz1 : z = 1 := Subtype.ext
        (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_map_of_mem H.subtype hz_mem))
      exact hp.ne_one (hz.symm.trans (by rw [hz1, orderOf_one]))
    have hP_norm_H : ∀ h ∈ H, ∀ x ∈ P, h * x * h⁻¹ ∈ P := by
      rintro h hh _ ⟨x, hx, rfl⟩
      exact ⟨⟨h, hh⟩ * x * ⟨h, hh⟩⁻¹, (Subgroup.instNormalPCore p).conj_mem x hx ⟨h, hh⟩, rfl⟩
    let G₀ : Subgroup G := V ⊔ P
    have hG₀_p : IsPGroup p G₀ := isPiGroup_singleton_iff_isPGroup.mp
      ((isPiGroup_singleton_iff_isPGroup.mpr hVp).sup_of_normal_left
        (isPiGroup_singleton_iff_isPGroup.mpr ((Subgroup.isPGroup_pCore p H).map H.subtype)))
    have : Group.IsNilpotent G₀ := hG₀_p.isNilpotent
    have : (V.subgroupOf G₀).Normal := Subgroup.normal_subgroupOf
    have hV_sub_ne : V.subgroupOf G₀ ≠ ⊥ := fun hbot ↦ hVmin.ne_bot <|
      eq_bot_iff.mpr fun v hv ↦ by
        have hv0 : (⟨v, (le_sup_left : V ≤ G₀) hv⟩ : G₀) ∈ (⊥ : Subgroup G₀) := hbot ▸ hv
        exact Subgroup.mem_bot.mpr (congrArg Subtype.val (Subgroup.mem_bot.mp hv0))
    obtain ⟨z₀, hz₀V, hz₀1, hz₀C⟩ := exists_mem_center_ne_one_of_isNilpotent hV_sub_ne
    let CVP : Subgroup G := Subgroup.centralizer (P : Set G) ⊓ V
    have hCVP_ne : CVP ≠ ⊥ := fun hbot ↦ hz₀1 <| Subtype.ext <| Subgroup.mem_bot.mp <|
      hbot ▸ ⟨Subgroup.mem_centralizer_iff.mpr fun x hx ↦
        congrArg Subtype.val
          (Subgroup.mem_center_iff.mp hz₀C ⟨x, (le_sup_right : P ≤ G₀) hx⟩), hz₀V⟩
    have hCVP_norm : CVP.Normal := normal_of_sup_eq_top_of_conj_mem_of_centralizer hVH_top
      (hV_cent_self inf_le_right) fun h hh c ⟨hcC, hcV⟩ ↦
        ⟨Subgroup.mem_centralizer_iff.mpr fun x hx ↦ by
          have hx' : h⁻¹ * x * h ∈ P := by
            simpa [mul_assoc] using hP_norm_H h⁻¹ (H.inv_mem hh) x hx
          have hcomm := Subgroup.mem_centralizer_iff.mp hcC (h⁻¹ * x * h) hx'
          calc x * (h * c * h⁻¹) = h * ((h⁻¹ * x * h) * c) * h⁻¹ := by group
            _ = h * (c * (h⁻¹ * x * h)) * h⁻¹ := by rw [hcomm]
            _ = (h * c * h⁻¹) * x := by group, hVnorm.conj_mem c hcV h⟩
    have hCVP_eq_V : CVP = V :=
      (hVmin.eq_bot_or_eq_self hCVP_norm inf_le_right).resolve_left hCVP_ne
    have hP_le_CH : P ≤ Subgroup.centralizer (V : Set G) ⊓ H :=
      le_inf (fun x hx v hv ↦
        (Subgroup.mem_centralizer_iff.mp (hCVP_eq_V.symm ▸ hv).1 x hx).symm)
        (Subgroup.map_subtype_le _)
    exact hP_ne (le_bot_iff.mp (hCH_bot ▸ hP_le_CH))
  have hH_hall : H.IsHallSubgroup := by
    rw [Subgroup.isHallSubgroup_iff_of_finite, hH_index]
    obtain ⟨m, hm⟩ := hVp.exists_card_eq; rw [hm]
    exact (hp.coprime_iff_not_dvd.mpr hp_not_dvd_H).symm.pow_right m
  obtain ⟨x, hx⟩ := hH_hall.exists_conj_inf_eq_normalCore_of_isSolvable_odd hodd
  exact ⟨x, hx.trans hcore⟩

/-- **Lemma 2.10(i) (solvable odd-order case)**: if $G$ is finite solvable of odd order and
$H < G$ is maximal and nilpotent, then $H \cap (x H x^{-1}) = \mathrm{Core}_G(H)$ for some
$x \in G$. -/
theorem isMaximal_exists_conj_inf_eq_normalCore_of_isSolvable_odd
    {G : Type u} [Group G] [Finite G] [Group.IsSolvable G] (hodd : Odd (Nat.card G))
    {H : Subgroup G} [Group.IsNilpotent H] (hHmax : IsCoatom H) :
    ∃ x : G, H ⊓ MulAut.conj x • H = H.normalCore := by
  let C := H.normalCore; let π := QuotientGroup.mk' C; let Hbar := H.map π
  have : Group.IsNilpotent Hbar :=
    Group.nilpotent_of_surjective ((π.comp H.subtype).codRestrict Hbar fun x ↦ ⟨x.1, x.2, rfl⟩)
      fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩
  have hC_le_H : C ≤ H := H.normalCore_le
  have hHbar_max : IsCoatom Hbar := by
    refine ⟨fun htop ↦ hHmax.1 (top_unique fun g _ ↦ ?_), fun Kbar hlt ↦ ?_⟩
    · obtain ⟨h, hh, hhg⟩ := Subgroup.mem_map.mp (htop ▸ Subgroup.mem_top (π g))
      simpa using H.mul_mem hh (hC_le_H (QuotientGroup.eq.mp hhg))
    · let K := Kbar.comap π
      have hK_map : K.map π = Kbar :=
        Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective C) Kbar
      have hHK : H < K := lt_of_le_of_ne (fun h hh ↦ hlt.le (Subgroup.mem_map_of_mem π hh))
        fun heq ↦ hlt.ne (by rw [← hK_map, ← heq])
      rw [← hK_map, hHmax.2 K hHK,
        Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective C)]
  have hHbar_core : Hbar.normalCore = ⊥ := by
    let M := Hbar.normalCore.comap π; have : M.Normal := Subgroup.Normal.comap inferInstance π
    have hMH : M ≤ H := fun g hg ↦ by
      obtain ⟨h, hh, hhg⟩ := Subgroup.mem_map.mp (Hbar.normalCore_le hg)
      simpa using H.mul_mem hh (hC_le_H (QuotientGroup.eq.mp hhg))
    have hM_map : M.map π = Hbar.normalCore :=
      Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective C) Hbar.normalCore
    rw [← le_bot_iff, ← hM_map, Subgroup.map_le_iff_le_comap]
    exact fun g hg ↦ (QuotientGroup.eq_one_iff g).mpr (Subgroup.normal_le_normalCore.mpr hMH hg)
  have hodd_q : Odd (Nat.card (G ⧸ C)) :=
    Odd.of_dvd_nat hodd ⟨Nat.card C, Subgroup.card_eq_card_quotient_mul_card_subgroup C⟩
  obtain ⟨xbar, hxbar⟩ := isMaximal_exists_conj_inf_eq_bot_of_coreFree_isSolvable_odd
    hodd_q hHbar_max hHbar_core
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective C xbar
  have hC_conj : C ≤ MulAut.conj x • H := by
    rw [← Subgroup.Normal.conj_smul_eq_self x C]; exact Subgroup.map_mono hC_le_H
  refine ⟨x, le_antisymm (fun y ⟨hy1, hy2⟩ ↦ ?_) (le_inf hC_le_H hC_conj)⟩
  have hconj : (MulAut.conj x • H).map π = MulAut.conj (π x) • Hbar := by
    change (H.map (MulAut.conj x).toMonoidHom).map π =
      (H.map π).map (MulAut.conj (π x)).toMonoidHom
    rw [Subgroup.map_map, Subgroup.map_map]
    exact congrArg (Subgroup.map · H) (by ext g; simp [MulAut.conj_apply])
  have hqy : π y ∈ Hbar ⊓ MulAut.conj (π x) • Hbar :=
    ⟨Subgroup.mem_map_of_mem π hy1, hconj ▸ Subgroup.mem_map_of_mem π hy2⟩
  exact (QuotientGroup.eq_one_iff y).mp (Subgroup.mem_bot.mp (hxbar ▸ hqy))

/-- **Lemma 2.10(i)**: if $G$ is finite of odd order and $H < G$ is maximal and nilpotent, then
$H \cap (x H x^{-1}) = \mathrm{Core}_G(H)$ for some $x \in G$. -/
theorem isMaximal_exists_conj_inf_eq_normalCore_of_odd
    {G : Type u} [Group G] [Finite G] (hodd : Odd (Nat.card G))
    {H : Subgroup G} [Group.IsNilpotent H] (hHmax : IsCoatom H) :
    ∃ x : G, H ⊓ MulAut.conj x • H = H.normalCore := by
  have : Group.IsSolvable G := Group.isSolvable_of_odd_natCard hodd
  exact isMaximal_exists_conj_inf_eq_normalCore_of_isSolvable_odd hodd hHmax

private lemma fittingSubgroup_sup_eq_subgroupOf_of_coprime
    {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    {H : Subgroup G}
    (hcop : Nat.Coprime (Nat.card (Subgroup.fittingSubgroup G)) (Nat.card H)) :
    Subgroup.fittingSubgroup ↥(Subgroup.fittingSubgroup G ⊔ H) =
      (Subgroup.fittingSubgroup G).subgroupOf (Subgroup.fittingSubgroup G ⊔ H) := by
  let N := Subgroup.fittingSubgroup G; let NH := N ⊔ H
  have hN_le : N ≤ NH := le_sup_left; have hH_le : H ≤ NH := le_sup_right
  have : (N.subgroupOf NH).Normal := Subgroup.normal_subgroupOf
  have : Group.IsNilpotent ↥(N.subgroupOf NH) :=
    (Group.isNilpotent_congr (Subgroup.subgroupOfEquivOfLe hN_le)).mpr
      (inferInstance : Group.IsNilpotent (Subgroup.fittingSubgroup G))
  apply le_antisymm ?_ Subgroup.le_fittingSubgroup_of_normal_of_isNilpotent
  let F_NH : Subgroup G := (Subgroup.fittingSubgroup NH).map NH.subtype
  have hF_NH_nil : Group.IsNilpotent F_NH :=
    (Group.isNilpotent_congr (Subgroup.equivMapOfInjective _ _ NH.subtype_injective)).mp
      (inferInstance : Group.IsNilpotent (Subgroup.fittingSubgroup NH))
  suffices hF_le_N : F_NH ≤ N from fun x hx ↦ hF_le_N ⟨x, hx, rfl⟩
  have hF_eq : F_NH =
      ⨆ p ∈ (Nat.card F_NH).primeFactors, (Subgroup.pCore p F_NH).map F_NH.subtype := by
    calc F_NH = (⊤ : Subgroup F_NH).map F_NH.subtype := by
          rw [Subgroup.map_top, Subgroup.range_subtype]
      _ = (Subgroup.fittingSubgroup F_NH).map F_NH.subtype := by
          rw [Subgroup.fittingSubgroup_eq_top_iff.mpr hF_NH_nil]
      _ = ⨆ p ∈ (Nat.card F_NH).primeFactors, (Subgroup.pCore p F_NH).map F_NH.subtype := by
          rw [Subgroup.fittingSubgroup_eq_iSup_pCore]; simp [Subgroup.map_iSup]
  rw [hF_eq]; refine iSup₂_le fun p hp_mem ↦ ?_
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem; have : Fact p.Prime := ⟨hp⟩
  let P : Subgroup G := (Subgroup.pCore p F_NH).map F_NH.subtype
  have hP_p : IsPGroup p P := (Subgroup.isPGroup_pCore p F_NH).map F_NH.subtype
  have hP_le_NH : P ≤ NH := (Subgroup.map_subtype_le _).trans (Subgroup.map_subtype_le _)
  have hrel_dvd : (N.subgroupOf NH).index ∣ Nat.card H := by
    let φ : H →* NH ⧸ N.subgroupOf NH :=
      (QuotientGroup.mk' (N.subgroupOf NH)).comp (Subgroup.inclusion hH_le)
    have hφ_surj : Function.Surjective φ := fun q ↦ by
      obtain ⟨⟨g, hg⟩, rfl⟩ := QuotientGroup.mk'_surjective (N.subgroupOf NH) q
      obtain ⟨n, hn, h, hh, rfl⟩ := mem_sup_of_normal_left hg
      refine ⟨⟨h, hh⟩, ?_⟩
      change QuotientGroup.mk' (N.subgroupOf NH) ⟨h, hH_le hh⟩ =
        QuotientGroup.mk' (N.subgroupOf NH) ⟨n * h, hg⟩
      have hmul : (⟨n * h, hg⟩ : NH) = ⟨n, hN_le hn⟩ * ⟨h, hH_le hh⟩ := Subtype.ext rfl
      rw [hmul, map_mul, QuotientGroup.mk'_apply (N.subgroupOf NH) ⟨n, hN_le hn⟩,
        (QuotientGroup.eq_one_iff (⟨n, hN_le hn⟩ : NH)).mpr hn, one_mul]
    rw [Subgroup.index_eq_card,
      ← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv]
    exact Subgroup.card_quotient_dvd_card φ.ker
  by_cases hp_N : p ∣ Nat.card N
  · have hp_not_H : ¬ p ∣ Nat.card H := hp.coprime_iff_not_dvd.mp (hcop.coprime_dvd_left hp_N)
    intro x hx; obtain ⟨k, hk⟩ := hP_p ⟨x, hx⟩
    have hord_x : orderOf (⟨x, hP_le_NH hx⟩ : NH) ∣ p ^ k := by
      rw [Subgroup.orderOf_mk]; exact orderOf_dvd_of_pow_eq_one (Subtype.ext_iff.mp hk)
    let q := QuotientGroup.mk' (N.subgroupOf NH) (⟨x, hP_le_NH hx⟩ : NH)
    have hdvd1 : orderOf q ∣ p ^ k := (orderOf_map_dvd _ _).trans hord_x
    have hdvd2 : orderOf q ∣ Nat.card H :=
      (orderOf_dvd_natCard q).trans (by rw [← Subgroup.index_eq_card]; exact hrel_dvd)
    have hq1 : q = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
      (Nat.Coprime.coprime_dvd_left hdvd1 ((hp.coprime_iff_not_dvd.mpr hp_not_H).pow_left k))
      (dvd_refl (orderOf q)) hdvd2)
    exact (QuotientGroup.eq_one_iff (⟨x, hP_le_NH hx⟩ : NH)).mp hq1
  · have hP_norm_NH : (P.subgroupOf NH).Normal := by
      let F0 := Subgroup.fittingSubgroup NH
      let Q_NH : Subgroup NH := (Subgroup.pCore p F0).map F0.subtype
      have hQ_norm : Q_NH.Normal := ConjAct.normal_of_characteristic_of_normal
      let e : F0 ≃* F_NH := Subgroup.equivMapOfInjective F0 NH.subtype NH.subtype_injective
      have hPQ : P.subgroupOf NH = Q_NH := le_antisymm
        (fun x ⟨y, hyP, hyx⟩ ↦ by
          have : ((Subgroup.pCore p F_NH).map e.symm.toMonoidHom).Normal :=
            (Subgroup.instNormalPCore p).map e.symm.toMonoidHom e.symm.surjective
          have hmem : e.symm y ∈ Subgroup.pCore p F0 :=
            Subgroup.le_pCore_of_normal_of_isPGroup ((Subgroup.isPGroup_pCore p F_NH).map _)
              (Subgroup.mem_map_of_mem e.symm.toMonoidHom hyP)
          refine ⟨e.symm y, hmem, NH.subtype_injective ?_⟩
          change ((e (e.symm y) : F_NH) : G) = (x : G)
          rw [e.apply_symm_apply]; exact hyx)
        (by
          rintro _ ⟨y, hyQ, rfl⟩
          have : ((Subgroup.pCore p F0).map e.toMonoidHom).Normal :=
            (Subgroup.instNormalPCore p).map e.toMonoidHom e.surjective
          have hmem : e y ∈ Subgroup.pCore p F_NH :=
            Subgroup.le_pCore_of_normal_of_isPGroup ((Subgroup.isPGroup_pCore p F0).map _)
              (Subgroup.mem_map_of_mem e.toMonoidHom hyQ)
          exact ⟨e y, hmem, rfl⟩)
      rwa [hPQ]
    have hdisj : Disjoint (P.subgroupOf NH) (N.subgroupOf NH) := by
      rw [disjoint_iff, eq_bot_iff]; intro x ⟨hxP, hxN⟩
      obtain ⟨k, hk⟩ := hP_p ⟨x.1, hxP⟩
      have hdvd1 : orderOf x.1 ∣ p ^ k := orderOf_dvd_of_pow_eq_one (Subtype.ext_iff.mp hk)
      have hdvd2 : orderOf x.1 ∣ Nat.card N :=
        orderOf_injective N.subtype N.subtype_injective (⟨x.1, hxN⟩ : N) ▸
          orderOf_dvd_natCard (⟨x.1, hxN⟩ : N)
      have hx1 : x.1 = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
        (Nat.Coprime.coprime_dvd_left hdvd1 ((hp.coprime_iff_not_dvd.mpr hp_N).pow_left k))
        (dvd_refl (orderOf x.1)) hdvd2)
      exact Subgroup.mem_bot.mpr (Subtype.ext hx1)
    have hP_cent : P ≤ Subgroup.centralizer (N : Set G) := fun x hx ↦
      Subgroup.mem_centralizer_iff.mpr fun n hn ↦ by
        have hcomm := Subgroup.commute_of_normal_of_disjoint (P.subgroupOf NH) (N.subgroupOf NH)
          hP_norm_NH inferInstance hdisj ⟨x, hP_le_NH hx⟩ ⟨n, hN_le hn⟩ hx hn
        exact (congrArg Subtype.val hcomm.eq).symm
    exact hP_cent.trans Subgroup.centralizer_fittingSubgroup_le_of_isSolvable

/-- **Lemma 2.10(ii) (solvable odd-order case)**: if $G$ is finite solvable of odd order and
$H \le G$ is nilpotent with $\gcd(|F(G)|, |H|) = 1$, then $H \cap (x H x^{-1}) = \bot$ for some
$x \in G$. -/
theorem exists_conj_inf_eq_bot_of_coprime_fittingSubgroup_of_isSolvable_odd
    {G : Type u} [Group G] [Finite G] [Group.IsSolvable G] (hodd : Odd (Nat.card G))
    {H : Subgroup G} [Group.IsNilpotent H]
    (hcop : Nat.Coprime (Nat.card (Subgroup.fittingSubgroup G)) (Nat.card H)) :
    ∃ x : G, H ⊓ MulAut.conj x • H = ⊥ := by
  suffices key : ∀ (n : ℕ) (K : Type u) [Group K] [Finite K] [Group.IsSolvable K],
      Nat.card K = n → Odd (Nat.card K) →
      ∀ {L : Subgroup K} [Group.IsNilpotent L],
        Nat.Coprime (Nat.card (Subgroup.fittingSubgroup K)) (Nat.card L) →
        ∃ x : K, L ⊓ MulAut.conj x • L = ⊥ from key (Nat.card G) G rfl hodd hcop
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro K _ _ _ hcard hoddK L hL_nil hcopL
    let N := Subgroup.fittingSubgroup K; let NL := N ⊔ L
    by_cases hNL_lt : NL < ⊤
    · have hF_NL : Subgroup.fittingSubgroup NL = N.subgroupOf NL :=
        fittingSubgroup_sup_eq_subgroupOf_of_coprime hcopL
      have hcop_NL : Nat.Coprime (Nat.card (Subgroup.fittingSubgroup NL))
          (Nat.card (L.subgroupOf NL)) := by
        rw [hF_NL, Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_left : N ≤ NL)).toEquiv,
          Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_right : L ≤ NL)).toEquiv]
        exact hcopL
      have : Group.IsNilpotent ↥(L.subgroupOf NL) :=
        (Group.isNilpotent_congr (Subgroup.subgroupOfEquivOfLe (le_sup_right : L ≤ NL))).mpr hL_nil
      obtain ⟨x, hx⟩ := ih (Nat.card NL) (hcard ▸ natCard_subgroup_lt_of_lt_top hNL_lt)
        NL rfl (Odd.of_dvd_nat hoddK NL.card_subgroup_dvd_card) hcop_NL
      refine ⟨x.1, le_bot_iff.mp fun y ⟨hy1, hy2⟩ ↦ ?_⟩
      have hy_NL : y ∈ NL := (le_sup_right : L ≤ NL) hy1
      change y ∈ MulAut.conj (x : K) • L at hy2
      have hy_sub : (⟨y, hy_NL⟩ : NL) ∈ L.subgroupOf NL ⊓ MulAut.conj x • L.subgroupOf NL := by
        refine ⟨hy1, ?_⟩
        change (⟨y, hy_NL⟩ : NL) ∈ MulAut.conj x • L.subgroupOf NL
        rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
          MulAut.conj_apply, inv_inv] at hy2 ⊢
        exact hy2
      rw [hx, Subgroup.mem_bot] at hy_sub
      exact Subgroup.mem_bot.mpr (congrArg Subtype.val hy_sub)
    · have hNL_top : NL = ⊤ := by by_contra hne; exact hNL_lt (lt_top_iff_ne_top.mpr hne)
      have hdisj : Disjoint N L := by
        rw [disjoint_iff, eq_bot_iff]; intro z ⟨hzN, hzL⟩
        have hdvd1 : orderOf z ∣ Nat.card N :=
          orderOf_injective N.subtype N.subtype_injective (⟨z, hzN⟩ : N) ▸
            orderOf_dvd_natCard (⟨z, hzN⟩ : N)
        have hdvd2 : orderOf z ∣ Nat.card L :=
          orderOf_injective L.subtype L.subtype_injective (⟨z, hzL⟩ : L) ▸
            orderOf_dvd_natCard (⟨z, hzL⟩ : L)
        exact Subgroup.mem_bot.mpr
          (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcopL hdvd1 hdvd2))
      have hL_hall : L.IsHallSubgroup := by
        rw [Subgroup.isHallSubgroup_iff_of_finite,
          index_eq_card_of_sup_top_of_inf_bot hNL_top (disjoint_iff.mp hdisj)]
        exact hcopL.symm
      have hL_core : L.normalCore = ⊥ := by
        rw [← le_bot_iff]; intro y hy
        have hy_NL := Subgroup.normalCore_le_inf_fittingSubgroup hy
        exact Subgroup.disjoint_def.mp hdisj hy_NL.2 hy_NL.1 ▸ Subgroup.mem_bot.mpr rfl
      obtain ⟨x, hx⟩ := hL_hall.exists_conj_inf_eq_normalCore_of_isSolvable_odd hoddK
      exact ⟨x, hx.trans hL_core⟩

/-- **Lemma 2.10(ii)**: if $G$ is finite of odd order and $H \le G$ is nilpotent with
$\gcd(|F(G)|, |H|) = 1$, then $H \cap (x H x^{-1}) = \bot$ for some $x \in G$. -/
theorem exists_conj_inf_eq_bot_of_coprime_fittingSubgroup_of_odd
    {G : Type u} [Group G] [Finite G] (hodd : Odd (Nat.card G))
    {H : Subgroup G} [Group.IsNilpotent H]
    (hcop : Nat.Coprime (Nat.card (Subgroup.fittingSubgroup G)) (Nat.card H)) :
    ∃ x : G, H ⊓ MulAut.conj x • H = ⊥ := by
  have : Group.IsSolvable G := Group.isSolvable_of_odd_natCard hodd
  exact exists_conj_inf_eq_bot_of_coprime_fittingSubgroup_of_isSolvable_odd hodd hcop

end Lemma2_10

end Papers.arxiv_2505_21222
