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
public import Papers.arxiv_2506_02885.Defs

/-!
# Nilpotency of the Intersection of Normalizers of Non-Normal Sylow Subgroups

This module formalizes the proof that in any finite group $G$, the intersection
`nonNormalSylowNormalizerInf G` of the normalizers of all non-normal Sylow subgroups of $G$ is
nilpotent (and is a proper subgroup of $G$ whenever $G$ is non-nilpotent), following Jiangtao Shi,
Fanjie Xu, and Na Li, *"On an extension of Shlyk's theorem"* (`arXiv:2506.02885v2`), under
standard Lean axioms. It also establishes intended-domain witnesses on $\mathrm{Sym}(3)$ (where the
intersection is $\bot$) and on
$\mathrm{Sym}(3) \times \mathrm{Multiplicative}(\mathbb{Z}/5\mathbb{Z})$ (a non-nilpotent finite
group of order $30$ where the intersection is a nontrivial proper subgroup of order $5$).

## Main declarations

* `Papers.arxiv_2506_02885.exists_sylow_not_normal_of_not_isNilpotent`: every finite
  non-nilpotent group possesses a non-normal Sylow subgroup.
* `Papers.arxiv_2506_02885.nonNormalSylowNormalizerInf_lt_top`,
  `Papers.arxiv_2506_02885.nonNormalSylowNormalizerInf_eq_top_iff`: for a finite group $G$,
  `nonNormalSylowNormalizerInf G < ⊤` holds if and only if $G$ is non-nilpotent.
* `Papers.arxiv_2506_02885.sylow_inf_nonNormalSylowNormalizerInf_normal`: for every Sylow
  $p$-subgroup $P$ of a finite group $G$, $P \sqcap \mathrm{nonNormalSylowNormalizerInf}(G)$ is
  normal in $G$.
* `Papers.arxiv_2506_02885.isNilpotent_nonNormalSylowNormalizerInf`,
  `Papers.arxiv_2506_02885.instIsNilpotentNonNormalSylowNormalizerInf`,
  `Papers.arxiv_2506_02885.nonNormalSylowNormalizerInf_lt_top_and_isNilpotent`: nilpotency (and
  properness when $G$ is non-nilpotent) of `nonNormalSylowNormalizerInf G`.
* `Papers.arxiv_2506_02885.not_isNilpotent_perm_fin_three`,
  `Papers.arxiv_2506_02885.nonNormalSylowNormalizerInf_perm_fin_three`,
  `Papers.arxiv_2506_02885.isNilpotent_nonNormalSylowNormalizerInf_perm_fin_three`: evaluation on
  `Equiv.Perm (Fin 3)`.
* `Papers.arxiv_2506_02885.not_isNilpotent_perm_fin_three_prod_zmod_five`,
  `Papers.arxiv_2506_02885.nonNormalSylowNormalizerInf_perm_fin_three_prod_zmod_five`,
  `Papers.arxiv_2506_02885.natCard_nonNormalSylowNormalizerInf_perm_fin_three_prod_zmod_five`,
  `Papers.arxiv_2506_02885.nonNormalSylowNormalizerInf_perm_fin_three_prod_zmod_five_ne_bot`,
  `Papers.arxiv_2506_02885.isNilpotent_nonNormalSylowNormalizerInf_perm_fin_three_prod_zmod_five`:
  nontrivial intended-domain witness on `Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)`.

## Source correspondence

* `On_an_extension_of_Shlyk__theorem.tex`:
  - Section 3, line 179: `exists_sylow_not_normal_of_not_isNilpotent`,
    `nonNormalSylowNormalizerInf_lt_top`, `nonNormalSylowNormalizerInf_eq_top_iff`.
  - Section 3, lines 181–185: `sylow_inf_nonNormalSylowNormalizerInf_normal`.
  - Section 1, line 133, and Section 3, lines 186–187:
    `isNilpotent_nonNormalSylowNormalizerInf`, `instIsNilpotentNonNormalSylowNormalizerInf`,
    `nonNormalSylowNormalizerInf_lt_top_and_isNilpotent`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_02885

section Section3

variable {G : Type*} [Group G] [Finite G]

/-- Every finite non-nilpotent group has at least one non-normal Sylow subgroup. -/
theorem exists_sylow_not_normal_of_not_isNilpotent (hG : ¬ Group.IsNilpotent G) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (P : Sylow p G), ¬ (P : Subgroup G).Normal := by
  by_contra! h
  exact hG (((Group.isNilpotent_of_finite_tfae (G := G)).out 1 4).mpr h)

/-- In a finite non-nilpotent group $G$, `nonNormalSylowNormalizerInf G` is a proper subgroup of
$G$. -/
theorem nonNormalSylowNormalizerInf_lt_top (hG : ¬ Group.IsNilpotent G) :
    nonNormalSylowNormalizerInf G < ⊤ := by
  obtain ⟨p, hp, P, hP⟩ := exists_sylow_not_normal_of_not_isNilpotent hG
  refine lt_of_le_of_lt (nonNormalSylowNormalizerInf_le P hP) (lt_top_iff_ne_top.mpr ?_)
  rw [← P.coe_coe, ne_eq, Subgroup.normalizer_eq_top_iff]
  exact hP

/-- For a finite group $G$, `nonNormalSylowNormalizerInf G = ⊤` if and only if $G$ is nilpotent. -/
@[simp, grind =]
theorem nonNormalSylowNormalizerInf_eq_top_iff :
    nonNormalSylowNormalizerInf G = ⊤ ↔ Group.IsNilpotent G := by
  refine ⟨fun htop ↦ ?_, fun hG ↦ ?_⟩
  · by_contra hG
    exact (nonNormalSylowNormalizerInf_lt_top hG).ne htop
  · rw [← top_le_iff, le_nonNormalSylowNormalizerInf_iff]
    intro p hp P hP
    exact False.elim (hP inferInstance)

/-- For any Sylow $p$-subgroup $P$ of a finite group $G$ and any normal subgroup
$N \trianglelefteq G$, $P \sqcap N$ viewed as a subgroup of $N$ is a Sylow $p$-subgroup of $N$. -/
private noncomputable def sylowSubgroupOfNormal {N : Subgroup G} [N.Normal]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) : Sylow p N :=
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
      _ = N.relIndex ((P : Subgroup G) ⊔ N) *
            Nat.card ↥(N ⊓ ((P : Subgroup G) ⊔ N)) := by
          rw [(P : Subgroup G).relIndex_mul_card N, Subgroup.relIndex_sup_right,
            inf_of_le_left le_sup_right]
      _ = Nat.card ↥((P : Subgroup G) ⊔ N) :=
          N.relIndex_mul_card ((P : Subgroup G) ⊔ N)
      _ = (P : Subgroup G).relIndex ((P : Subgroup G) ⊔ N) *
            Nat.card ↥((P : Subgroup G) ⊓ ((P : Subgroup G) ⊔ N)) :=
          ((P : Subgroup G).relIndex_mul_card ((P : Subgroup G) ⊔ N)).symm
      _ = (P : Subgroup G).relIndex ((P : Subgroup G) ⊔ N) * Nat.card P := by
          rw [inf_of_le_left le_sup_left]
  hpK.toSylow fun hdvd ↦ by
    have hdvd' : p ∣ (P : Subgroup G).relIndex N := hdvd
    rw [hrel] at hdvd'
    exact P.not_dvd_index (hdvd'.trans (Subgroup.relIndex_dvd_index_of_le le_sup_left))

/-- For every Sylow $p$-subgroup $P$ of a finite group $G$, the intersection
$P \sqcap \mathrm{nonNormalSylowNormalizerInf}(G)$ is normal in $G$. -/
theorem sylow_inf_nonNormalSylowNormalizerInf_normal {p : ℕ} [Fact p.Prime] (P : Sylow p G) :
    ((P : Subgroup G) ⊓ nonNormalSylowNormalizerInf G).Normal := by
  let N := nonNormalSylowNormalizerInf G
  by_contra h_not_norm
  have hP_not_norm : ¬ (P : Subgroup G).Normal := fun hP ↦
    h_not_norm (Subgroup.normal_inf_normal (P : Subgroup G) N)
  have hN_le_normP : N ≤ Subgroup.normalizer (P : Set G) :=
    nonNormalSylowNormalizerInf_le P hP_not_norm
  have hnormP_le : Subgroup.normalizer (P : Set G) ≤
      Subgroup.normalizer (((P : Subgroup G) ⊓ N : Subgroup G) : Set G) := by
    intro g hg
    rw [← P.coe_coe, Subgroup.mem_normalizer_iff] at hg
    rw [Subgroup.mem_normalizer_iff]
    intro x
    have hN_conj : x ∈ N ↔ g * x * g⁻¹ ∈ N :=
      Subgroup.mem_normalizer_iff.mp
        (Subgroup.normalizer_eq_top_iff.mpr (inferInstance : N.Normal) ▸ Subgroup.mem_top g) x
    exact and_congr (hg x) hN_conj
  have hN_le : N ≤ Subgroup.normalizer (((P : Subgroup G) ⊓ N : Subgroup G) : Set G) :=
    hN_le_normP.trans hnormP_le
  let Q : Sylow p N := sylowSubgroupOfNormal P
  have hfrat := Sylow.normalizer_sup_eq_top Q
  have hmap : (Q : Subgroup N).map N.subtype = (P : Subgroup G) ⊓ N := by
    change ((P : Subgroup G).subgroupOf N).map N.subtype = (P : Subgroup G) ⊓ N
    exact Subgroup.subgroupOf_map_subtype (P : Subgroup G) N
  rw [hmap, sup_eq_left.mpr hN_le] at hfrat
  exact h_not_norm (Subgroup.normalizer_eq_top_iff.mp hfrat)

/-- For every finite group $G$, the intersection `nonNormalSylowNormalizerInf G` of the normalizers
of all non-normal Sylow subgroups of $G$ is nilpotent. (When $G$ is nilpotent, the intersection over
the empty family equals $\top \simeq G$, which is also nilpotent.) -/
theorem isNilpotent_nonNormalSylowNormalizerInf :
    Group.IsNilpotent ↥(nonNormalSylowNormalizerInf G) := by
  let N := nonNormalSylowNormalizerInf G
  refine ((Group.isNilpotent_of_finite_tfae (G := N)).out 1 4).mpr fun p hp Q ↦ ?_
  have := hp
  obtain ⟨P, hPQ⟩ := Q.exists_comap_subtype_eq
  have : ((P : Subgroup G) ⊓ N).Normal :=
    sylow_inf_nonNormalSylowNormalizerInf_normal P
  have hsub : (Q : Subgroup N) = ((P : Subgroup G) ⊓ N).comap N.subtype := by
    ext x
    simp [← hPQ]
  rw [hsub]
  exact Subgroup.normal_comap N.subtype

/-- Typeclass instance witnessing that `nonNormalSylowNormalizerInf G` is nilpotent for every finite
group $G$. -/
instance instIsNilpotentNonNormalSylowNormalizerInf :
    Group.IsNilpotent ↥(nonNormalSylowNormalizerInf G) :=
  isNilpotent_nonNormalSylowNormalizerInf

/-- In a finite non-nilpotent group $G$, the intersection of the normalizers of all non-normal
Sylow subgroups is a proper nilpotent subgroup of $G$. -/
theorem nonNormalSylowNormalizerInf_lt_top_and_isNilpotent (hG : ¬ Group.IsNilpotent G) :
    nonNormalSylowNormalizerInf G < ⊤ ∧ Group.IsNilpotent ↥(nonNormalSylowNormalizerInf G) :=
  ⟨nonNormalSylowNormalizerInf_lt_top hG, isNilpotent_nonNormalSylowNormalizerInf⟩

end Section3

/-! ### Intended-domain witnesses -/

section PermFinThreeWitness

private abbrev swap01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1

private abbrev swap12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2

private lemma natCard_perm_fin_three : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rfl

private lemma orderOf_swap_fin_three {i j : Fin 3} (hij : i ≠ j) :
    orderOf (Equiv.swap i j) = 2 :=
  orderOf_eq_prime (Equiv.swap_mul_self i j) fun h1 ↦
    hij (by simpa [eq_comm] using Equiv.Perm.ext_iff.mp h1 i)

private lemma natCard_zpowers_swap_fin_three {i j : Fin 3} (hij : i ≠ j) :
    Nat.card ↥(Subgroup.zpowers (Equiv.swap i j)) = 2 := by
  rw [Nat.card_zpowers, orderOf_swap_fin_three hij]

private lemma mem_zpowers_of_orderOf_eq_two {H : Type*} [Group H] {x g : H}
    (hx : orderOf x = 2) :
    g ∈ Subgroup.zpowers x ↔ g = 1 ∨ g = x := by
  refine ⟨fun hg ↦ ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    rw [← zpow_mod_orderOf, hx]
    rcases Int.emod_two_eq_zero_or_one k with h0 | h1
    · left; simp [h0]
    · right; simp [h1]
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers _

private noncomputable def sylowTwoSwap {i j : Fin 3} (hij : i ≠ j) :
    Sylow 2 (Equiv.Perm (Fin 3)) :=
  have hp : IsPGroup 2 (Subgroup.zpowers (Equiv.swap i j)) :=
    IsPGroup.of_card (n := 1) (by rw [natCard_zpowers_swap_fin_three hij, pow_one])
  have hndvd : ¬ 2 ∣ (Subgroup.zpowers (Equiv.swap i j)).index := by
    have hmul := (Subgroup.zpowers (Equiv.swap i j)).index_mul_card
    rw [natCard_zpowers_swap_fin_three hij, natCard_perm_fin_three] at hmul
    omega
  hp.toSylow hndvd

private lemma coe_sylowTwoSwap {i j : Fin 3} (hij : i ≠ j) :
    (sylowTwoSwap hij : Subgroup (Equiv.Perm (Fin 3))) = Subgroup.zpowers (Equiv.swap i j) :=
  rfl

private lemma not_normal_sylowTwoSwap01 :
    ¬ (sylowTwoSwap (by decide : (0 : Fin 3) ≠ 1) : Subgroup (Equiv.Perm (Fin 3))).Normal := by
  rw [coe_sylowTwoSwap]
  intro hnorm
  have hconj : swap12 * swap01 * swap12⁻¹ ∈ Subgroup.zpowers swap01 :=
    hnorm.conj_mem swap01 (Subgroup.mem_zpowers swap01) swap12
  rw [mem_zpowers_of_orderOf_eq_two (orderOf_swap_fin_three (by decide))] at hconj
  rcases hconj with h1 | h2
  · have hval := Equiv.Perm.ext_iff.mp h1 0
    revert hval; decide
  · have hval := Equiv.Perm.ext_iff.mp h2 0
    revert hval; decide

private lemma not_normal_sylowTwoSwap12 :
    ¬ (sylowTwoSwap (by decide : (1 : Fin 3) ≠ 2) : Subgroup (Equiv.Perm (Fin 3))).Normal := by
  rw [coe_sylowTwoSwap]
  intro hnorm
  have hconj : swap01 * swap12 * swap01⁻¹ ∈ Subgroup.zpowers swap12 :=
    hnorm.conj_mem swap12 (Subgroup.mem_zpowers swap12) swap01
  rw [mem_zpowers_of_orderOf_eq_two (orderOf_swap_fin_three (by decide))] at hconj
  rcases hconj with h1 | h2
  · have hval := Equiv.Perm.ext_iff.mp h1 2
    revert hval; decide
  · have hval := Equiv.Perm.ext_iff.mp h2 2
    revert hval; decide

private lemma normalizer_sylowTwoSwap_eq {i j : Fin 3} (hij : i ≠ j)
    (hnot : ¬ (sylowTwoSwap hij : Subgroup (Equiv.Perm (Fin 3))).Normal) :
    Subgroup.normalizer (sylowTwoSwap hij : Set (Equiv.Perm (Fin 3))) =
      Subgroup.zpowers (Equiv.swap i j) := by
  let H := Subgroup.zpowers (Equiv.swap i j)
  let N := Subgroup.normalizer (H : Set (Equiv.Perm (Fin 3)))
  have hle : H ≤ N := Subgroup.le_normalizer
  have hH_card : Nat.card H = 2 := natCard_zpowers_swap_fin_three hij
  have hH_mul := H.index_mul_card
  have hN_mul := N.index_mul_card
  rw [hH_card, natCard_perm_fin_three] at hH_mul
  rw [natCard_perm_fin_three] at hN_mul
  have hdvd : N.index ∣ H.index := Subgroup.index_dvd_of_le hle
  have hH_idx : H.index = 3 := by omega
  rw [hH_idx] at hdvd
  rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3
  · exfalso
    have htop : N = ⊤ := Subgroup.index_eq_one.mp h1
    exact hnot (Subgroup.normalizer_eq_top_iff.mp htop)
  · rw [h3] at hN_mul
    have hN_card : Nat.card N = 2 := by omega
    exact (Subgroup.eq_of_le_of_card_ge hle (by rw [hH_card, hN_card])).symm

private lemma zpowers_swap01_inf_swap12_eq_bot :
    Subgroup.zpowers swap01 ⊓ Subgroup.zpowers swap12 = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rcases Subgroup.mem_inf.mp hg with ⟨hg01, hg12⟩
  rw [mem_zpowers_of_orderOf_eq_two (orderOf_swap_fin_three (by decide))] at hg01
  rw [mem_zpowers_of_orderOf_eq_two (orderOf_swap_fin_three (by decide))] at hg12
  rcases hg01 with rfl | rfl
  · exact Subgroup.one_mem ⊥
  · rcases hg12 with h1 | h2
    · exact h1 ▸ Subgroup.one_mem ⊥
    · exfalso
      have hval := Equiv.Perm.ext_iff.mp h2 0
      revert hval; decide

/-- The symmetric group $\mathrm{Sym}(3)$ (`Equiv.Perm (Fin 3)`) is not nilpotent. -/
theorem not_isNilpotent_perm_fin_three :
    ¬ Group.IsNilpotent (Equiv.Perm (Fin 3)) := by
  intro hnil
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact not_normal_sylowTwoSwap01 inferInstance

/-- In $\mathrm{Sym}(3)$, the intersection of the normalizers of all non-normal Sylow subgroups is
the trivial subgroup $\bot$. -/
@[simp]
theorem nonNormalSylowNormalizerInf_perm_fin_three :
    nonNormalSylowNormalizerInf (Equiv.Perm (Fin 3)) = ⊥ := by
  rw [eq_bot_iff, ← zpowers_swap01_inf_swap12_eq_bot]
  have h01 := nonNormalSylowNormalizerInf_le (sylowTwoSwap (by decide : (0 : Fin 3) ≠ 1))
    not_normal_sylowTwoSwap01
  have h12 := nonNormalSylowNormalizerInf_le (sylowTwoSwap (by decide : (1 : Fin 3) ≠ 2))
    not_normal_sylowTwoSwap12
  rw [normalizer_sylowTwoSwap_eq _ not_normal_sylowTwoSwap01] at h01
  rw [normalizer_sylowTwoSwap_eq _ not_normal_sylowTwoSwap12] at h12
  exact le_inf h01 h12

/-- Specialization witnessing nilpotency of `nonNormalSylowNormalizerInf (Equiv.Perm (Fin 3))`. -/
theorem isNilpotent_nonNormalSylowNormalizerInf_perm_fin_three :
    Group.IsNilpotent ↥(nonNormalSylowNormalizerInf (Equiv.Perm (Fin 3))) :=
  isNilpotent_nonNormalSylowNormalizerInf

end PermFinThreeWitness

section NontrivialProdWitness

private abbrev SymThreeProdC5 := Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)

private noncomputable def sylowTwoProdSwap {i j : Fin 3} (hij : i ≠ j) :
    Sylow 2 SymThreeProdC5 :=
  let K : Subgroup SymThreeProdC5 :=
    (Subgroup.zpowers (Equiv.swap i j)).prod (⊥ : Subgroup (Multiplicative (ZMod 5)))
  have hK_card : Nat.card K = 2 := by
    rw [Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod,
      natCard_zpowers_swap_fin_three hij, Subgroup.card_bot, mul_one]
  have hp : IsPGroup 2 K := IsPGroup.of_card (n := 1) (by rw [hK_card, pow_one])
  have hndvd : ¬ 2 ∣ K.index := by
    have hmul := K.index_mul_card
    have hG : Nat.card SymThreeProdC5 = 30 := by
      rw [Nat.card_prod, natCard_perm_fin_three, Nat.card_eq_fintype_card,
        Fintype.card_multiplicative, ZMod.card]
    rw [hK_card, hG] at hmul
    omega
  hp.toSylow hndvd

private lemma coe_sylowTwoProdSwap {i j : Fin 3} (hij : i ≠ j) :
    (sylowTwoProdSwap hij : Subgroup SymThreeProdC5) =
      (Subgroup.zpowers (Equiv.swap i j)).prod ⊥ :=
  rfl

private lemma not_normal_sylowTwoProdSwap {i j : Fin 3} (hij : i ≠ j)
    (hnot : ¬ (sylowTwoSwap hij : Subgroup (Equiv.Perm (Fin 3))).Normal) :
    ¬ (sylowTwoProdSwap hij : Subgroup SymThreeProdC5).Normal := by
  rw [coe_sylowTwoProdSwap]
  rw [coe_sylowTwoSwap] at hnot
  intro hnorm
  refine hnot ⟨fun g hg s ↦ ?_⟩
  have hconj := hnorm.conj_mem (g, 1) ⟨hg, Subgroup.one_mem ⊥⟩ (s, 1)
  exact hconj.1

private lemma fst_mem_normalizer_of_mem_normalizer_prod {i j : Fin 3} (hij : i ≠ j)
    {x : SymThreeProdC5}
    (hx : x ∈ Subgroup.normalizer (sylowTwoProdSwap hij : Set SymThreeProdC5)) :
    x.1 ∈ Subgroup.normalizer (sylowTwoSwap hij : Set (Equiv.Perm (Fin 3))) := by
  rw [← (sylowTwoProdSwap hij).coe_coe, coe_sylowTwoProdSwap, Subgroup.mem_normalizer_iff] at hx
  rw [← (sylowTwoSwap hij).coe_coe, coe_sylowTwoSwap, Subgroup.mem_normalizer_iff]
  intro g
  simpa [Subgroup.mem_prod] using hx (g, 1)

/-- The finite group $\mathrm{Sym}(3) \times \mathrm{Multiplicative}(\mathbb{Z}/5\mathbb{Z})$ of
order $30$ is not nilpotent. -/
theorem not_isNilpotent_perm_fin_three_prod_zmod_five :
    ¬ Group.IsNilpotent (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)) := by
  intro hnil
  exact not_isNilpotent_perm_fin_three
    (Group.nilpotent_of_surjective
      (MonoidHom.fst (Equiv.Perm (Fin 3)) (Multiplicative (ZMod 5)))
      Prod.fst_surjective)

/-- In $\mathrm{Sym}(3) \times \mathrm{Multiplicative}(\mathbb{Z}/5\mathbb{Z})$, the intersection
of the normalizers of all non-normal Sylow subgroups equals the central factor
$\bot \times \top$ of order $5$. -/
theorem nonNormalSylowNormalizerInf_perm_fin_three_prod_zmod_five :
    nonNormalSylowNormalizerInf (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)) =
      (⊥ : Subgroup (Equiv.Perm (Fin 3))).prod ⊤ := by
  apply le_antisymm
  · intro x hx
    have h01 : x ∈ Subgroup.normalizer
        (sylowTwoProdSwap (by decide : (0 : Fin 3) ≠ 1) : Set SymThreeProdC5) :=
      nonNormalSylowNormalizerInf_le _
        (not_normal_sylowTwoProdSwap _ not_normal_sylowTwoSwap01) hx
    have h12 : x ∈ Subgroup.normalizer
        (sylowTwoProdSwap (by decide : (1 : Fin 3) ≠ 2) : Set SymThreeProdC5) :=
      nonNormalSylowNormalizerInf_le _
        (not_normal_sylowTwoProdSwap _ not_normal_sylowTwoSwap12) hx
    have hx1_01 := fst_mem_normalizer_of_mem_normalizer_prod _ h01
    have hx1_12 := fst_mem_normalizer_of_mem_normalizer_prod _ h12
    rw [normalizer_sylowTwoSwap_eq _ not_normal_sylowTwoSwap01] at hx1_01
    rw [normalizer_sylowTwoSwap_eq _ not_normal_sylowTwoSwap12] at hx1_12
    have hx1_bot : x.1 ∈ (⊥ : Subgroup (Equiv.Perm (Fin 3))) := by
      rw [← zpowers_swap01_inf_swap12_eq_bot]
      exact ⟨hx1_01, hx1_12⟩
    exact ⟨hx1_bot, Subgroup.mem_top x.2⟩
  · rw [le_nonNormalSylowNormalizerInf_iff]
    intro p hp P _ x hx
    rcases Subgroup.mem_prod.mp hx with ⟨hx1, _⟩
    rw [Subgroup.mem_bot] at hx1
    rw [← P.coe_coe, Subgroup.mem_normalizer_iff]
    intro y
    have hcomm : x * y * x⁻¹ = y := by
      ext
      · simp [hx1]
      · simp only [Prod.snd_mul, Prod.snd_inv]
        rw [mul_right_comm, mul_inv_cancel, one_mul]
    rw [hcomm]

/-- The subgroup `nonNormalSylowNormalizerInf` of
$\mathrm{Sym}(3) \times \mathrm{Multiplicative}(\mathbb{Z}/5\mathbb{Z})$ has cardinality $5$. -/
theorem natCard_nonNormalSylowNormalizerInf_perm_fin_three_prod_zmod_five :
    Nat.card ↥(nonNormalSylowNormalizerInf
      (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5))) = 5 := by
  rw [nonNormalSylowNormalizerInf_perm_fin_three_prod_zmod_five,
    Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod, Subgroup.card_bot, one_mul,
    Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

/-- Intended-domain nontriviality witness: on the non-nilpotent finite group
$\mathrm{Sym}(3) \times \mathrm{Multiplicative}(\mathbb{Z}/5\mathbb{Z})$,
`nonNormalSylowNormalizerInf` is strictly nontrivial ($\neq \bot$). -/
theorem nonNormalSylowNormalizerInf_perm_fin_three_prod_zmod_five_ne_bot :
    nonNormalSylowNormalizerInf (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)) ≠ ⊥ := by
  intro hbot
  have hc := natCard_nonNormalSylowNormalizerInf_perm_fin_three_prod_zmod_five
  rw [hbot, Subgroup.card_bot] at hc
  omega

/-- Intended-domain witness: on the non-nilpotent finite group
$\mathrm{Sym}(3) \times \mathrm{Multiplicative}(\mathbb{Z}/5\mathbb{Z})$,
`nonNormalSylowNormalizerInf` is nontrivial, proper, and nilpotent. -/
theorem isNilpotent_nonNormalSylowNormalizerInf_perm_fin_three_prod_zmod_five :
    ¬ Group.IsNilpotent (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)) ∧
      nonNormalSylowNormalizerInf (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)) ≠ ⊥ ∧
      nonNormalSylowNormalizerInf (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)) < ⊤ ∧
      Group.IsNilpotent ↥(nonNormalSylowNormalizerInf
        (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5))) :=
  ⟨not_isNilpotent_perm_fin_three_prod_zmod_five,
   nonNormalSylowNormalizerInf_perm_fin_three_prod_zmod_five_ne_bot,
   nonNormalSylowNormalizerInf_lt_top not_isNilpotent_perm_fin_three_prod_zmod_five,
   isNilpotent_nonNormalSylowNormalizerInf⟩

end NontrivialProdWitness

end Papers.arxiv_2506_02885
