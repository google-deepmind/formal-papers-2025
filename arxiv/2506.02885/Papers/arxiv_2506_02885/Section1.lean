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

public import Mathlib.GroupTheory.Frattini
public import Papers.arxiv_2506_02885.Defs

import PaperLib.GroupTheory.Finite.SchmidtGroup.Basic
import Papers.arxiv_2506_02885.Theorem2

/-!
# Introductory Characterization and Classical Results from Section 1

This module formalizes the foundational characterizations and classical theorems cited and used in
Section 1 of Jiangtao Shi, Fanjie Xu, and Na Li, *"On an extension of Shlyk's theorem"*
(`arXiv:2506.02885v2`), unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

* **Frattini intersection identity**: `frattini G = sInf {M : Subgroup G | IsCoatom M}` for every
  group $G$.
* **Gaschütz's theorem (1953)**: in any finite group $G$, `nonNormalMaximalInf G` is nilpotent,
  and when $G$ is non-nilpotent it is a proper nilpotent subgroup of $G$.
* **Rédei's theorem (1956)**: any finite group in which every maximal subgroup is nilpotent is
  solvable.
* **Li–Shi's theorem (2019)** and existence of non-normal non-nilpotent maximal subgroups: any
  finite group in which every non-nilpotent maximal subgroup is normal is solvable, so every finite
  non-solvable group possesses a non-normal non-nilpotent maximal subgroup.
* **Shlyk's theorem (1973, Theorem 1.1)**: in any finite non-solvable group $G$, `shlykInf G` is a
  proper nilpotent subgroup of $G$.
* **Shidov's theorem (1971)** and **Frattini equality**: in any finite non-solvable group $G$,
  `nonNilpotentMaximalInf G` is a proper nilpotent subgroup equal to `frattini G` (the intersection
  of all maximal subgroups of $G$).
* **Shi–Zhang–Guo (2012, Lemma 6)**: in any finite non-solvable group $G$,
  `shlykInf G = nonNormalMaximalInf G`.

## Main declarations (`Papers.arxiv_2506_02885`)

* `frattini_eq_sInf_isCoatom`, `mem_frattini_iff`
* `sylow_inf_nonNormalMaximalInf_normal`, `isNilpotent_nonNormalMaximalInf`,
  `nonNormalMaximalInf_lt_top`, `nonNormalMaximalInf_eq_top_iff`,
  `nonNormalMaximalInf_lt_top_and_isNilpotent`
* `isSolvable_of_forall_isCoatom_isNilpotent`,
  `isSolvable_of_forall_isCoatom_not_isNilpotent_normal`,
  `exists_isCoatom_not_normal_not_isNilpotent`
* `isNilpotent_shlykInf`, `shlykInf_lt_top`, `shlykInf_lt_top_and_isNilpotent`
* `isNilpotent_nonNilpotentMaximalInf`, `nonNilpotentMaximalInf_lt_top`,
  `nonNilpotentMaximalInf_lt_top_and_isNilpotent`,
  `nonNilpotentMaximalInf_eq_frattini`, `nonNilpotentMaximalInf_eq_sInf_isCoatom`
* `shlykInf_eq_nonNormalMaximalInf`

## Source correspondence

* `On_an_extension_of_Shlyk__theorem.tex`:
  - Section 1, line 101: `frattini_eq_sInf_isCoatom`, `mem_frattini_iff`.
  - Section 1, lines 101–102 (`\cite{gasch}`): `isNilpotent_nonNormalMaximalInf`,
    `nonNormalMaximalInf_lt_top`, `nonNormalMaximalInf_lt_top_and_isNilpotent`.
  - Section 1, lines 102–103 (`\cite{shidov}`): `isNilpotent_nonNilpotentMaximalInf`,
    `nonNilpotentMaximalInf_lt_top`, `nonNilpotentMaximalInf_lt_top_and_isNilpotent`.
  - Section 1, lines 105–106: `nonNilpotentMaximalInf_eq_frattini`,
    `nonNilpotentMaximalInf_eq_sInf_isCoatom`.
  - Section 1, line 110 (`\cite{redei1956}`): `isSolvable_of_forall_isCoatom_isNilpotent`.
  - Section 1, lines 110–111 (`\cite{lishi}`):
    `isSolvable_of_forall_isCoatom_not_isNilpotent_normal`,
    `exists_isCoatom_not_normal_not_isNilpotent`.
  - Section 1, lines 114–115 (Theorem 1.1, `\cite{shlyk}`): `isNilpotent_shlykInf`,
    `shlykInf_lt_top`, `shlykInf_lt_top_and_isNilpotent`.
  - Section 1, lines 117–118 (`\cite[Lemma 6]{shizhangguo}`): `shlykInf_eq_nonNormalMaximalInf`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_02885

section Frattini

/-- The Frattini subgroup of any group $G$ equals the intersection of all maximal subgroups of
$G$. -/
theorem frattini_eq_sInf_isCoatom {G : Type*} [Group G] :
    frattini G = sInf {M : Subgroup G | IsCoatom M} := by
  rw [frattini, Order.radical, sInf_eq_iInf]

/-- An element $x \in G$ lies in `frattini G` if and only if it belongs to every maximal subgroup
of $G$. -/
theorem mem_frattini_iff {G : Type*} [Group G] {x : G} :
    x ∈ frattini G ↔ ∀ M : Subgroup G, IsCoatom M → x ∈ M := by
  rw [frattini_eq_sInf_isCoatom, Subgroup.mem_sInf]
  rfl

end Frattini

section Helpers

private lemma exists_le_isCoatom_of_lt_top {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} (hH : H < ⊤) : ∃ M : Subgroup G, H ≤ M ∧ IsCoatom M := by
  let S : Set (Subgroup G) := {M : Subgroup G | H ≤ M ∧ M < ⊤}
  obtain ⟨M, ⟨hHM, hM_lt⟩, hmax⟩ := (Set.toFinite S).exists_maximal ⟨H, le_rfl, hH⟩
  refine ⟨M, hHM, ⟨hM_lt.ne, fun K hMK ↦ ?_⟩⟩
  by_contra hK_ne
  exact hMK.not_ge (hmax ⟨hHM.trans hMK.le, lt_top_iff_ne_top.mpr hK_ne⟩ hMK.le)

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

private lemma sylow_normalizer_sup_eq_top_of_le_normal {G : Type*} [Group G] [Finite G]
    {N K : Subgroup G} [K.Normal] (hKN : K ≤ N) {p : ℕ} [Fact p.Prime]
    (Q : Sylow p N) (hQK : (Q : Subgroup N).map N.subtype ≤ K) :
    Subgroup.normalizer (((Q : Subgroup N).map N.subtype : Subgroup G) : Set G) ⊔ K = ⊤ := by
  let Q₀ : Subgroup G := (Q : Subgroup N).map N.subtype
  let QK : Subgroup K := Q₀.subgroupOf K
  have hpK : IsPGroup p QK :=
    (Q.isPGroup.map N.subtype).comap_of_injective K.subtype K.subtype_injective
  have hQK_map : QK.map K.subtype = Q₀ := by
    rw [Subgroup.subgroupOf_map_subtype, inf_eq_left.mpr hQK]
  have hcard_QK : Nat.card QK = Nat.card (Q : Subgroup N) := by
    rw [Nat.card_congr (QK.equivMapOfInjective K.subtype K.subtype_injective).toEquiv, hQK_map,
      ← Nat.card_congr ((Q : Subgroup N).equivMapOfInjective N.subtype N.subtype_injective).toEquiv]
  have hdvd_K_N : Nat.card K ∣ Nat.card N := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKN).symm.toEquiv]
    exact (K.subgroupOf N).card_subgroup_dvd_card
  have hidx_dvd : QK.index ∣ (Q : Subgroup N).index := by
    refine Nat.dvd_of_mul_dvd_mul_left (Nat.card_pos (α := (Q : Subgroup N))) ?_
    rw [← hcard_QK, QK.card_mul_index, hcard_QK, (Q : Subgroup N).card_mul_index]
    exact hdvd_K_N
  let Q' : Sylow p K := hpK.toSylow fun h ↦ Q.not_dvd_index (h.trans hidx_dvd)
  have hfrat := Sylow.normalizer_sup_eq_top Q'
  change Subgroup.normalizer ((QK.map K.subtype : Subgroup G) : Set G) ⊔ K = ⊤ at hfrat
  rw [hQK_map] at hfrat
  exact hfrat

private lemma normal_nilpotent_le_of_isCoatom_of_isNilpotent {G : Type*} [Group G]
    (hG : ¬ Group.IsSolvable G) {N M : Subgroup G} [N.Normal] (hN_nil : Group.IsNilpotent N)
    (hM : IsCoatom M) (hM_nil : Group.IsNilpotent M) : N ≤ M := by
  by_contra hnot
  have htop : M ⊔ N = ⊤ :=
    hM.2 _ (lt_of_le_not_ge le_sup_left fun h ↦ hnot (le_sup_right.trans h))
  let π := QuotientGroup.mk' N
  have hsurj : Function.Surjective (π.comp M.subtype) := fun y ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N y
    obtain ⟨m, hm, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp (htop ▸ Subgroup.mem_top g)
    have hn1 : π n = 1 := (QuotientGroup.eq_one_iff n).mpr hn
    refine ⟨⟨m, hm⟩, ?_⟩
    change π m = π (m * n)
    rw [map_mul, hn1, mul_one]
  have _ : Group.IsNilpotent (G ⧸ N) := Group.nilpotent_of_surjective (π.comp M.subtype) hsurj
  have _ : Group.IsSolvable (G ⧸ N) := inferInstance
  have _ : Group.IsSolvable N := inferInstance
  exact hG (Group.isSolvable_of_ker_le_range N.subtype π
    (by rw [QuotientGroup.ker_mk', Subgroup.range_subtype]))

end Helpers

section Gaschutz

/-- For every Sylow $p$-subgroup $P$ of a finite group $G$, the intersection
$P \sqcap \mathrm{nonNormalMaximalInf}(G)$ is normal in $G$. -/
theorem sylow_inf_nonNormalMaximalInf_normal {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) :
    ((P : Subgroup G) ⊓ nonNormalMaximalInf G).Normal := by
  let N := nonNormalMaximalInf G
  let Q₀ : Subgroup G := (P : Subgroup G) ⊓ N
  by_contra hnot_norm
  let H := Subgroup.normalizer (Q₀ : Set G)
  have hH_lt : H < ⊤ := lt_top_iff_ne_top.mpr (mt Subgroup.normalizer_eq_top_iff.mp hnot_norm)
  have hP_le_H : (P : Subgroup G) ≤ H := by
    rw [Subgroup.le_normalizer_iff]
    intro g hg x hx
    exact ⟨P.mul_mem (P.mul_mem hg hx.1) (P.inv_mem hg),
      (inferInstance : N.Normal).conj_mem x hx.2 g⟩
  obtain ⟨M, hHM, hM⟩ := exists_le_isCoatom_of_lt_top hH_lt
  let Q : Sylow p N := sylowSubgroupOfNormal P
  have hmap : (Q : Subgroup N).map N.subtype = Q₀ :=
    Subgroup.subgroupOf_map_subtype (P : Subgroup G) N
  by_cases hM_norm : M.Normal
  · let K : Subgroup G := N ⊓ M
    have _ : K.Normal := Subgroup.normal_inf_normal N M
    have hQK : (Q : Subgroup N).map N.subtype ≤ K := by
      rw [hmap]
      exact le_inf inf_le_right (inf_le_left.trans (hP_le_H.trans hHM))
    have hfrat := sylow_normalizer_sup_eq_top_of_le_normal (N := N) inf_le_left Q hQK
    rw [hmap] at hfrat
    exact hM.1 (top_unique (hfrat ▸ sup_le hHM inf_le_right))
  · have hNM : N ≤ M := nonNormalMaximalInf_le hM hM_norm
    have hfrat := Sylow.normalizer_sup_eq_top Q
    rw [hmap] at hfrat
    exact hM.1 (top_unique (hfrat ▸ sup_le hHM hNM))

/-- **Gaschütz's Theorem (1953)**: in any finite group $G$, the intersection
`nonNormalMaximalInf G` of all non-normal maximal subgroups of $G$ is nilpotent. -/
theorem isNilpotent_nonNormalMaximalInf {G : Type*} [Group G] [Finite G] :
    Group.IsNilpotent ↥(nonNormalMaximalInf G) := by
  let N := nonNormalMaximalInf G
  refine ((Group.isNilpotent_of_finite_tfae (G := N)).out 1 4).mpr fun p hp Q ↦ ?_
  have _ := hp
  obtain ⟨P, hPQ⟩ := Q.exists_comap_subtype_eq
  have _ : ((P : Subgroup G) ⊓ N).Normal := sylow_inf_nonNormalMaximalInf_normal P
  have hsub : (Q : Subgroup N) = ((P : Subgroup G) ⊓ N).comap N.subtype := by
    ext x
    rw [← hPQ]
    exact ⟨fun hx ↦ ⟨hx, x.2⟩, fun hx ↦ hx.1⟩
  rw [hsub]
  exact Subgroup.normal_comap N.subtype

/-- In any finite non-nilpotent group $G$, `nonNormalMaximalInf G` is a proper subgroup of $G$. -/
theorem nonNormalMaximalInf_lt_top {G : Type*} [Group G] [Finite G]
    (hG : ¬ Group.IsNilpotent G) : nonNormalMaximalInf G < ⊤ := by
  have hex : ∃ M : Subgroup G, IsCoatom M ∧ ¬ M.Normal := by
    by_contra h
    push Not at h
    exact hG (((Group.isNilpotent_of_finite_tfae (G := G)).out 1 3).mpr h)
  obtain ⟨M, hM, hnot⟩ := hex
  exact lt_of_le_of_lt (nonNormalMaximalInf_le hM hnot) hM.lt_top

/-- For a finite group $G$, `nonNormalMaximalInf G = ⊤` if and only if $G$ is nilpotent. -/
@[simp, grind =]
theorem nonNormalMaximalInf_eq_top_iff {G : Type*} [Group G] [Finite G] :
    nonNormalMaximalInf G = ⊤ ↔ Group.IsNilpotent G := by
  refine ⟨fun htop ↦ ?_, fun hG ↦ ?_⟩
  · by_contra hnil
    exact (nonNormalMaximalInf_lt_top hnil).ne htop
  · rw [← top_le_iff, le_nonNormalMaximalInf_iff]
    intro M hM hnot
    have hnorm : ∀ H : Subgroup G, IsCoatom H → H.Normal :=
      ((Group.isNilpotent_of_finite_tfae (G := G)).out 1 3).mp hG
    exact False.elim (hnot (hnorm M hM))

/-- **Gaschütz's Theorem (1953)**: in any finite non-nilpotent group $G$,
`nonNormalMaximalInf G` is a proper nilpotent subgroup of $G$. -/
theorem nonNormalMaximalInf_lt_top_and_isNilpotent {G : Type*} [Group G] [Finite G]
    (hG : ¬ Group.IsNilpotent G) :
    nonNormalMaximalInf G < ⊤ ∧ Group.IsNilpotent ↥(nonNormalMaximalInf G) :=
  ⟨nonNormalMaximalInf_lt_top hG, isNilpotent_nonNormalMaximalInf⟩

end Gaschutz

section SolvabilityCriteria

/-- **Rédei's Theorem (1956)**: a finite group in which every maximal subgroup is nilpotent is
solvable. -/
theorem isSolvable_of_forall_isCoatom_isNilpotent {G : Type*} [Group G] [Finite G]
    (h : ∀ M : Subgroup G, IsCoatom M → Group.IsNilpotent M) : Group.IsSolvable G := by
  by_cases hnil : Group.IsNilpotent G
  · exact inferInstance
  · have hSch : PaperLib.Group.IsSchmidtGroup G :=
      PaperLib.Group.isSchmidtGroup_iff.mpr ⟨hnil, fun H hH ↦ by
        obtain ⟨M, hHM, hM⟩ := exists_le_isCoatom_of_lt_top hH
        have _ := h M hM
        exact (Group.isNilpotent_congr (Subgroup.subgroupOfEquivOfLe hHM)).mp inferInstance⟩
    exact hSch.isSolvable

/-- **Li–Shi Theorem (2019)**: a finite group in which every non-nilpotent maximal subgroup is
normal is solvable. -/
theorem isSolvable_of_forall_isCoatom_not_isNilpotent_normal {G : Type*} [Group G] [Finite G]
    (h : ∀ M : Subgroup G, IsCoatom M → ¬ Group.IsNilpotent M → M.Normal) :
    Group.IsSolvable G := by
  by_contra hG
  obtain ⟨M, hM, hnil, _, _, _, hPM⟩ :=
    shi_xu_exists_coatom_not_isNilpotent_sylow_normalizer_le hG
  exact not_normal_of_isCoatom_of_sylow_normalizer_le hM hPM (h M hM hnil)

/-- Every finite non-solvable group possesses a non-normal, non-nilpotent maximal subgroup. -/
theorem exists_isCoatom_not_normal_not_isNilpotent {G : Type*} [Group G] [Finite G]
    (hG : ¬ Group.IsSolvable G) :
    ∃ M : Subgroup G, IsCoatom M ∧ ¬ M.Normal ∧ ¬ Group.IsNilpotent M := by
  obtain ⟨M, hM, hnil, _, _, _, hPM⟩ :=
    shi_xu_exists_coatom_not_isNilpotent_sylow_normalizer_le hG
  exact ⟨M, hM, not_normal_of_isCoatom_of_sylow_normalizer_le hM hPM, hnil⟩

end SolvabilityCriteria

section ShlykAndShidov

/-- **Shlyk's Theorem (1973, Theorem 1.1)**: in any finite non-solvable group $G$, the
intersection `shlykInf G` of all non-normal non-nilpotent maximal subgroups of $G$ is
nilpotent. -/
theorem isNilpotent_shlykInf {G : Type*} [Group G] [Finite G]
    (hG : ¬ Group.IsSolvable G) : Group.IsNilpotent ↥(shlykInf G) := by
  have _ := isNilpotent_sylowNormalizerMaximalInf hG
  exact (Group.isNilpotent_congr
    (Subgroup.subgroupOfEquivOfLe shlykInf_le_sylowNormalizerMaximalInf)).mp inferInstance

/-- In any finite non-solvable group $G$, `shlykInf G` is a proper subgroup of $G$. -/
theorem shlykInf_lt_top {G : Type*} [Group G] [Finite G]
    (hG : ¬ Group.IsSolvable G) : shlykInf G < ⊤ :=
  lt_of_le_of_lt shlykInf_le_sylowNormalizerMaximalInf (sylowNormalizerMaximalInf_lt_top hG)

/-- **Shlyk's Theorem (1973, Theorem 1.1)**: in any finite non-solvable group $G$, `shlykInf G` is
a proper nilpotent subgroup of $G$. -/
theorem shlykInf_lt_top_and_isNilpotent {G : Type*} [Group G] [Finite G]
    (hG : ¬ Group.IsSolvable G) : shlykInf G < ⊤ ∧ Group.IsNilpotent ↥(shlykInf G) :=
  ⟨shlykInf_lt_top hG, isNilpotent_shlykInf hG⟩

/-- **Shidov's Theorem (1971)**: in any finite non-solvable group $G$, the intersection
`nonNilpotentMaximalInf G` of all non-nilpotent maximal subgroups of $G$ is nilpotent. -/
theorem isNilpotent_nonNilpotentMaximalInf {G : Type*} [Group G] [Finite G]
    (hG : ¬ Group.IsSolvable G) : Group.IsNilpotent ↥(nonNilpotentMaximalInf G) := by
  have _ := isNilpotent_sylowNormalizerMaximalInf hG
  exact (Group.isNilpotent_congr (Subgroup.subgroupOfEquivOfLe
    (nonNilpotentMaximalInf_le_shlykInf.trans shlykInf_le_sylowNormalizerMaximalInf))).mp
    inferInstance

/-- In any finite non-solvable group $G$, `nonNilpotentMaximalInf G` is a proper subgroup of
$G$. -/
theorem nonNilpotentMaximalInf_lt_top {G : Type*} [Group G] [Finite G]
    (hG : ¬ Group.IsSolvable G) : nonNilpotentMaximalInf G < ⊤ :=
  lt_of_le_of_lt (nonNilpotentMaximalInf_le_shlykInf.trans shlykInf_le_sylowNormalizerMaximalInf)
    (sylowNormalizerMaximalInf_lt_top hG)

/-- **Shidov's Theorem (1971)**: in any finite non-solvable group $G$, `nonNilpotentMaximalInf G`
is a proper nilpotent subgroup of $G$. -/
theorem nonNilpotentMaximalInf_lt_top_and_isNilpotent {G : Type*} [Group G] [Finite G]
    (hG : ¬ Group.IsSolvable G) :
    nonNilpotentMaximalInf G < ⊤ ∧ Group.IsNilpotent ↥(nonNilpotentMaximalInf G) :=
  ⟨nonNilpotentMaximalInf_lt_top hG, isNilpotent_nonNilpotentMaximalInf hG⟩

/-- **Section 1 (lines 105–106)**: in any finite non-solvable group $G$, the intersection
`nonNilpotentMaximalInf G` of all non-nilpotent maximal subgroups equals the Frattini subgroup
`frattini G`. -/
theorem nonNilpotentMaximalInf_eq_frattini {G : Type*} [Group G] [Finite G]
    (hG : ¬ Group.IsSolvable G) : nonNilpotentMaximalInf G = frattini G := by
  refine le_antisymm ?_ frattini_le_nonNilpotentMaximalInf
  rw [frattini_eq_sInf_isCoatom, le_sInf_iff]
  intro M hM
  by_cases hnil : Group.IsNilpotent M
  · exact normal_nilpotent_le_of_isCoatom_of_isNilpotent hG
      (isNilpotent_nonNilpotentMaximalInf hG) hM hnil
  · exact nonNilpotentMaximalInf_le hM hnil

/-- **Section 1 (lines 105–106)**: in any finite non-solvable group $G$,
`nonNilpotentMaximalInf G` equals the intersection of all maximal subgroups of $G$. -/
theorem nonNilpotentMaximalInf_eq_sInf_isCoatom {G : Type*} [Group G] [Finite G]
    (hG : ¬ Group.IsSolvable G) :
    nonNilpotentMaximalInf G = sInf {M : Subgroup G | IsCoatom M} :=
  (nonNilpotentMaximalInf_eq_frattini hG).trans frattini_eq_sInf_isCoatom

/-- **Shi–Zhang–Guo (2012, Lemma 6)**: in any finite non-solvable group $G$, the intersection
`shlykInf G` of all non-normal non-nilpotent maximal subgroups equals the intersection
`nonNormalMaximalInf G` of all non-normal maximal subgroups of $G$. -/
theorem shlykInf_eq_nonNormalMaximalInf {G : Type*} [Group G] [Finite G]
    (hG : ¬ Group.IsSolvable G) : shlykInf G = nonNormalMaximalInf G := by
  refine le_antisymm ?_ nonNormalMaximalInf_le_shlykInf
  rw [le_nonNormalMaximalInf_iff]
  intro M hM hn
  by_cases hnil : Group.IsNilpotent M
  · exact normal_nilpotent_le_of_isCoatom_of_isNilpotent hG (isNilpotent_shlykInf hG) hM hnil
  · exact shlykInf_le hM hn hnil

end ShlykAndShidov

end Papers.arxiv_2506_02885
