module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Lisi, Luca Sabatini, "Sylow
   subgroups for distinct primes and intersection of nilpotent subgroups", arXiv:2505.21222,
   https://arxiv.org/abs/2505.21222, DOI: https://doi.org/10.1016/j.jalgebra.2025.12.028.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.SylowIntersection.Defs

import PaperLib.GroupTheory.Finite.Carter
import PaperLib.GroupTheory.Finite.Gaschutz.FrattiniSplitting
import PaperLib.GroupTheory.Finite.Hall.Solvable
import PaperLib.GroupTheory.PGroup.Frattini
import PaperLib.GroupTheory.SylowIntersection.OddOrderHall

/-!
# Simultaneous Sylow Core-Synchronization in Finite Metanilpotent Groups of Odd Order

This module formalizes Section 4.2 and Theorem 1.5 of
`Syl_Sync_Small.tex` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Key Lemma for Hall Fitting subgroups (`\label{lem:key}`, Lemma 4.3)**:
   Let $G$ be a finite group of odd order such that $F(G)$ is a Hall subgroup and $G / F(G)$ is
   nilpotent. If $(P_i)_{i \in \iota}$ are non-normal Sylow $p_i$-subgroups for pairwise distinct
   primes $p_i$, and $A \trianglelefteq G$ is an abelian normal subgroup satisfying
   $A N_G(P_i) = G$ for all $i \in \iota$, then there exists $x \in A$ such that
   $P_i \cap (x \cdot P_i) = \bot$ for all $i \in \iota$.
2. **Simultaneous core-synchronization for odd-order metanilpotent groups (`\label{thMetaNilp}`,
   Theorem 1.5)**:
   Let $G$ be a finite metanilpotent group of odd order and $(P_i)_{i \in \iota}$ be Sylow
   $p_i$-subgroups for pairwise distinct primes $p_i$. Then there exists $x \in F(G)$ such that
   $P_i \cap (x \cdot P_i) = O_{p_i}(G)$ for all $i \in \iota$.
   In particular, every finite metanilpotent group $G$ of odd order satisfies both
   `Group.CoreSylowSynchronizationFor G` and `Group.SylowSynchronizationFor G`.

## Main declarations

- `exists_fitting_smul_inf_eq_bot_of_isHallSubgroup_fittingSubgroup_of_odd` (Lemma 4.3):
  existence of $x \in A$ with $P_i \cap (x \cdot P_i) = \bot$ when $F(G)$ is a Hall subgroup,
  $G / F(G)$ is nilpotent, and $A \trianglelefteq G$ is abelian with $A N_G(P_i) = G$.
- `Group.IsMetanilpotent.exists_mem_fittingSubgroup_smul_inf_eq_pCore_of_odd` (Theorem 1.5):
  simultaneous core-synchronization $P_i \cap (x \cdot P_i) = O_{p_i}(G)$ with $x \in F(G)$ in
  finite metanilpotent groups of odd order.
- `Group.IsMetanilpotent.coreSylowSynchronizationFor_of_odd` and
  `Group.IsMetanilpotent.sylowSynchronizationFor_of_odd`:
  `Group.CoreSylowSynchronizationFor G` and `Group.SylowSynchronizationFor G` for every finite
  metanilpotent group $G$ of odd order.

## Source correspondence

- `Syl_Sync_Small.tex`:
  - `\label{lem:key}` (Lemma 4.3, lines 660–692):
    `exists_fitting_smul_inf_eq_bot_of_isHallSubgroup_fittingSubgroup_of_odd`.
  - `\label{thMetaNilp}` (Theorem 1.5, lines 264–268 and 699–782):
    `Group.IsMetanilpotent.exists_mem_fittingSubgroup_smul_inf_eq_pCore_of_odd` and corollaries
    `coreSylowSynchronizationFor_of_odd`, `sylowSynchronizationFor_of_odd`.

## Formalization notes

None.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2505_21222

/-! ### 1. Group-theoretic helper lemmas -/

section Helpers

private lemma pCore_le_sylow' {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (P : Sylow p G) : Subgroup.pCore p G ≤ P := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Subgroup.pCore_eq_iInf_sylow]
  exact iInf_le _ P

private lemma map_piCore_singleton_le_pCore {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (N : Subgroup G) [N.Normal] :
    (Subgroup.piCore ({p} : Set ℕ) N).map N.subtype ≤ Subgroup.pCore p G := by
  have : Fact p.Prime := ⟨hp⟩
  have : ((Subgroup.piCore ({p} : Set ℕ) N).map N.subtype).Normal :=
    ConjAct.normal_of_characteristic_of_normal
  exact Subgroup.le_pCore_of_normal_of_isPGroup
    (isPiGroup_singleton_iff_isPGroup.mp ((Subgroup.isPiGroup_piCore {p} N).map N.subtype))

private lemma le_pCore_of_le_fittingSubgroup_of_isPGroup {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) {K : Subgroup G} (hKF : K ≤ Subgroup.fittingSubgroup G)
    (hKp : IsPGroup p K) : K ≤ Subgroup.pCore p G := by
  have : Fact p.Prime := ⟨hp⟩
  let F := Subgroup.fittingSubgroup G
  have hKsub : K.subgroupOf F ≤ Subgroup.piCore ({p} : Set ℕ) F := fun x hx ↦
    Subgroup.mem_piCore_iff_isPiGroup_zpowers_of_isNilpotent.mpr
      ((isPiGroup_singleton_iff_isPGroup.mpr
        (hKp.of_equiv (Subgroup.subgroupOfEquivOfLe hKF).symm)).to_le (Subgroup.zpowers_le.mpr hx))
  calc K = (K.subgroupOf F).map F.subtype := (Subgroup.map_subgroupOf_eq_of_le hKF).symm
    _ ≤ (Subgroup.piCore ({p} : Set ℕ) F).map F.subtype := Subgroup.map_mono hKsub
    _ ≤ Subgroup.pCore p G := map_piCore_singleton_le_pCore hp F

private lemma fittingSubgroup_eq_pCore_sup_piCore_compl {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) :
    Subgroup.fittingSubgroup G = Subgroup.pCore p G ⊔
      (Subgroup.piCore ({p}ᶜ : Set ℕ) (Subgroup.fittingSubgroup G)).map
        (Subgroup.fittingSubgroup G).subtype := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨F, hF_def⟩ : ∃ F, F = Subgroup.fittingSubgroup G := ⟨_, rfl⟩
  have hF_norm : F.Normal := hF_def ▸ Subgroup.instNormalFittingSubgroup
  have hF_nil : Group.IsNilpotent F := hF_def ▸ inferInstance
  rw [← hF_def]
  apply le_antisymm
  · intro z hzF
    let e := Subgroup.piCoreProdComplMulEquiv ({p} : Set ℕ) F
    have hz_eq : z = (e.symm ⟨z, hzF⟩).1.1.1 * (e.symm ⟨z, hzF⟩).2.1.1 := by
      have h_app := congrArg (fun u : F ↦ (u : G)) (e.apply_symm_apply ⟨z, hzF⟩)
      exact h_app.symm
    rw [hz_eq]
    have h1 : ((e.symm ⟨z, hzF⟩).1.1 : G) ∈ Subgroup.pCore p G :=
      map_piCore_singleton_le_pCore hp F
        (Subgroup.mem_map_of_mem F.subtype (e.symm ⟨z, hzF⟩).1.2)
    have h2 : ((e.symm ⟨z, hzF⟩).2.1 : G) ∈ (Subgroup.piCore ({p}ᶜ : Set ℕ) F).map F.subtype :=
      Subgroup.mem_map_of_mem F.subtype (e.symm ⟨z, hzF⟩).2.2
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left h1) (Subgroup.mem_sup_right h2)
  · exact sup_le (hF_def ▸ Subgroup.pCore_le_fittingSubgroup) (by rintro _ ⟨w, _, rfl⟩; exact w.2)

private lemma pCore_ne_bot_of_isNilpotent_of_dvd_card {H : Type*} [Group H] [Finite H]
    [Group.IsNilpotent H] {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card H) :
    Subgroup.pCore p H ≠ ⊥ := by
  have : Fact p.Prime := ⟨hp⟩
  intro hbot
  have hpi_bot : Subgroup.piCore ({p} : Set ℕ) H = ⊥ := by
    rw [eq_bot_iff, ← hbot]
    exact Subgroup.le_pCore_of_normal_of_isPGroup
      (isPiGroup_singleton_iff_isPGroup.mp (Subgroup.isPiGroup_piCore {p} H))
  have hnot_idx := (Subgroup.isHallPiSubgroup_piCore_of_isNilpotent ({p} : Set ℕ) H).not_dvd_index
    hp rfl
  rw [hpi_bot, Subgroup.index_bot] at hnot_idx
  exact hnot_idx hdvd

private lemma exists_sylowSubgroupOfNormal {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (P : Sylow p G) (N : Subgroup G) [N.Normal] :
    ∃ Q : Sylow p N, (Q : Subgroup N).map N.subtype = (P : Subgroup G) ⊓ N := by
  have : Fact p.Prime := ⟨hp⟩
  let Q₀ : Subgroup N := (P : Subgroup G).subgroupOf N
  have hQ₀_p : IsPGroup p Q₀ :=
    P.isPGroup.of_injective ((N.subtype.comp Q₀.subtype).codRestrict (P : Subgroup G) fun x ↦ x.2)
      fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun u : (P : Subgroup G) ↦ (u : G)) h))
  have hQ₀_not_dvd : ¬ p ∣ Q₀.index := by
    intro hdvd
    let L : Subgroup G := (P : Subgroup G) ⊔ N
    have hcard_Q₀ : Nat.card Q₀ = Nat.card ↥(N.subgroupOf (P : Subgroup G)) :=
      Nat.card_congr ⟨fun x ↦ ⟨⟨x.1.1, x.2⟩, x.1.2⟩, fun y ↦ ⟨⟨y.1.1, y.2⟩, y.1.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hidx_eq : (N.subgroupOf (P : Subgroup G)).index = (N.subgroupOf L).index := by
      rw [Subgroup.index_eq_card, Subgroup.index_eq_card]
      exact Nat.card_congr
        (QuotientGroup.quotientInfEquivProdNormalQuotient (P : Subgroup G) N).toEquiv
    have hcard_N_sub : Nat.card ↥(N.subgroupOf L) = Nat.card N :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_right : N ≤ L)).toEquiv
    have hmul_eq : Nat.card ↥(P : Subgroup G) * Q₀.index = Nat.card L := by
      calc Nat.card ↥(P : Subgroup G) * Q₀.index
          = (Nat.card ↥(N.subgroupOf (P : Subgroup G)) *
              (N.subgroupOf (P : Subgroup G)).index) * Q₀.index := by rw [Subgroup.card_mul_index]
        _ = (Nat.card Q₀ * Q₀.index) * (N.subgroupOf L).index := by
              rw [← hcard_Q₀, hidx_eq]; ring
        _ = Nat.card ↥(N.subgroupOf L) * (N.subgroupOf L).index := by
              rw [Q₀.card_mul_index, hcard_N_sub]
        _ = Nat.card L := Subgroup.card_mul_index _
    have hdvd_G : Nat.card ↥(P : Subgroup G) * Q₀.index ∣
        Nat.card ↥(P : Subgroup G) * (P : Subgroup G).index := by
      rw [hmul_eq, Subgroup.card_mul_index]
      exact Subgroup.card_subgroup_dvd_card L
    exact P.not_dvd_index (hdvd.trans (Nat.dvd_of_mul_dvd_mul_left Nat.card_pos hdvd_G))
  have hQ₀_eq : Q₀ = ((P : Subgroup G) ⊓ N).subgroupOf N := by
    ext x; simp [Q₀]
  refine ⟨hQ₀_p.toSylow hQ₀_not_dvd, ?_⟩
  change Q₀.map N.subtype = (P : Subgroup G) ⊓ N
  rw [hQ₀_eq]
  exact Subgroup.map_subgroupOf_eq_of_le inf_le_right

private lemma normalizer_sup_eq_top_of_isNilpotent_quotient {G : Type*} [Group G] [Finite G]
    {F : Subgroup G} [F.Normal] (hGF : Group.IsNilpotent (G ⧸ F)) {p : ℕ} (hp : p.Prime)
    (P : Sylow p G) : Subgroup.normalizer (P : Set G) ⊔ F = ⊤ := by
  have : Fact p.Prime := ⟨hp⟩
  let π := QuotientGroup.mk' F
  let Pbar : Sylow p (G ⧸ F) := P.mapSurjective (QuotientGroup.mk'_surjective F)
  have hPbar_norm : ((P : Subgroup G).map π).Normal :=
    (inferInstance : (Pbar : Subgroup (G ⧸ F)).Normal)
  let L : Subgroup G := (P : Subgroup G) ⊔ F
  have hL_eq : L = ((P : Subgroup G).map π).comap π := by
    change (P : Subgroup G) ⊔ F = _
    rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_comm]
  have hL_norm : L.Normal := hL_eq ▸ hPbar_norm.comap π
  have hfrat := Sylow.normalizer_sup_eq_top' P (le_sup_left : (P : Subgroup G) ≤ L)
  exact top_le_iff.mp <| by
    rw [← hfrat]
    exact sup_le le_sup_left (sup_le (Subgroup.le_normalizer.trans le_sup_left) le_sup_right)

private lemma exists_pow_eq_of_commute_of_coprime {G : Type*} [Group G] {a b : G}
    (hcomm : Commute a b) (hcop : Nat.Coprime (orderOf a) (orderOf b)) :
    ∃ k : ℕ, (a * b) ^ k = a := by
  let cr := Nat.chineseRemainder hcop 1 0
  refine ⟨cr.1, ?_⟩
  have ha_pow : a ^ cr.1 = a := by
    rw [← pow_mod_orderOf, show cr.1 % orderOf a = 1 % orderOf a from cr.2.1,
      pow_mod_orderOf, pow_one]
  have hb_pow : b ^ cr.1 = 1 := by
    rw [← pow_mod_orderOf, show cr.1 % orderOf b = 0 % orderOf b from cr.2.2,
      Nat.zero_mod, pow_zero]
  rw [hcomm.mul_pow, ha_pow, hb_pow, mul_one]

private lemma centralizer_mul_eq_inf_of_commute_of_coprime {G : Type*} [Group G]
    {a b : G} (hcomm : Commute a b) (hcop : Nat.Coprime (orderOf a) (orderOf b)) :
    Subgroup.centralizer {a * b} = Subgroup.centralizer {a} ⊓ Subgroup.centralizer {b} := by
  apply le_antisymm
  · obtain ⟨k₁, hk₁⟩ := exists_pow_eq_of_commute_of_coprime hcomm hcop
    obtain ⟨k₂, hk₂⟩ := exists_pow_eq_of_commute_of_coprime hcomm.symm hcop.symm
    rw [hcomm.symm.eq] at hk₂
    intro g hg
    have hgab : Commute g (a * b) :=
      (commute_iff_eq g (a * b)).mpr (Subgroup.mem_centralizer_singleton_iff.mp hg)
    refine ⟨Subgroup.mem_centralizer_singleton_iff.mpr ?_,
      Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩
    · rw [← hk₁]; exact (hgab.pow_right k₁).eq
    · rw [← hk₂]; exact (hgab.pow_right k₂).eq
  · rintro g ⟨hga, hgb⟩
    have ha : Commute g a :=
      (commute_iff_eq g a).mpr (Subgroup.mem_centralizer_singleton_iff.mp hga)
    have hb : Commute g b :=
      (commute_iff_eq g b).mpr (Subgroup.mem_centralizer_singleton_iff.mp hgb)
    exact Subgroup.mem_centralizer_singleton_iff.mpr (ha.mul_right hb).eq

private lemma fittingSubgroup_eq_pCore_of_piCore_compl_eq_bot {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime)
    (hcompl : Subgroup.piCore ({p}ᶜ : Set ℕ) (Subgroup.fittingSubgroup G) = ⊥) :
    Subgroup.fittingSubgroup G = Subgroup.pCore p G := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨F, hF_def⟩ : ∃ F, F = Subgroup.fittingSubgroup G := ⟨_, rfl⟩
  have hF_norm : F.Normal := hF_def ▸ Subgroup.instNormalFittingSubgroup
  have hF_nil : Group.IsNilpotent F := hF_def ▸ inferInstance
  rw [← hF_def]
  apply le_antisymm
  · have hFp : IsPGroup p F := by
      intro x
      let e := Subgroup.piCoreProdComplMulEquiv ({p} : Set ℕ) F
      have hx_eq : x = (e.symm x).1.1 * (e.symm x).2.1 := by
        have h_app := e.apply_symm_apply x
        exact Subtype.ext (congrArg (fun z : F ↦ (z : G)) h_app).symm
      have h2_one : (e.symm x).2.1 = 1 :=
        Subgroup.mem_bot.mp ((hF_def ▸ hcompl) ▸ (e.symm x).2.2)
      rw [hx_eq, h2_one, mul_one]
      obtain ⟨k, hk⟩ :=
        (isPiGroup_singleton_iff_isPGroup.mp (Subgroup.isPiGroup_piCore ({p} : Set ℕ) F))
          (e.symm x).1
      exact ⟨k, Subtype.ext (congrArg (fun u : F ↦ (u : G)) (Subtype.ext_iff.mp hk))⟩
    exact Subgroup.le_pCore_of_normal_of_isPGroup hFp
  · exact hF_def ▸ Subgroup.pCore_le_fittingSubgroup

private lemma isMulCommutative_pCore_of_frattini_eq_bot {G : Type*} [Group G] [Finite G]
    (hΦ : frattini G = ⊥) {p : ℕ} (hp : p.Prime) :
    IsMulCommutative ↥(Subgroup.pCore p G) := by
  have : Fact p.Prime := ⟨hp⟩
  have hfrat : frattini ↥(Subgroup.pCore p G) = ⊥ := by
    have hm := PaperLib.Subgroup.map_frattini_le_frattini_of_normal (Subgroup.pCore p G)
    rw [hΦ, le_bot_iff, Subgroup.map_eq_bot_iff, Subgroup.ker_subtype] at hm
    exact le_bot_iff.mp hm
  exact ((Subgroup.isPGroup_pCore p G).frattini_eq_bot_iff.mp hfrat).1

private lemma fittingSubgroup_map_of_normal_of_le {G : Type*} [Group G] [Finite G]
    {M : Subgroup G} [M.Normal] (hFM : Subgroup.fittingSubgroup G ≤ M) :
    (Subgroup.fittingSubgroup M).map M.subtype = Subgroup.fittingSubgroup G := by
  apply le_antisymm
  · have : ((Subgroup.fittingSubgroup M).map M.subtype).Normal :=
      ConjAct.normal_of_characteristic_of_normal
    have : Group.IsNilpotent ↥((Subgroup.fittingSubgroup M).map M.subtype) :=
      (Group.isNilpotent_congr
        ((Subgroup.fittingSubgroup M).equivMapOfInjective M.subtype M.subtype_injective)).mp
        inferInstance
    exact Subgroup.le_fittingSubgroup_of_normal_of_isNilpotent
  · have : ((Subgroup.fittingSubgroup G).subgroupOf M).Normal := Subgroup.normal_subgroupOf
    have hnil_sub : Group.IsNilpotent ↥((Subgroup.fittingSubgroup G).subgroupOf M) :=
      (Group.isNilpotent_congr (Subgroup.subgroupOfEquivOfLe hFM)).mpr inferInstance
    calc Subgroup.fittingSubgroup G
        = ((Subgroup.fittingSubgroup G).subgroupOf M).map M.subtype :=
            (Subgroup.map_subgroupOf_eq_of_le hFM).symm
      _ ≤ (Subgroup.fittingSubgroup M).map M.subtype :=
            Subgroup.map_mono (@Subgroup.le_fittingSubgroup_of_normal_of_isNilpotent
              _ _ ((Subgroup.fittingSubgroup G).subgroupOf M) inferInstance hnil_sub)

end Helpers

/-! ### 2. Lemma 4.3 (`\label{lem:key}`) -/

section KeyLemma

/-- **Key Lemma (`\label{lem:key}`, Lemma 4.3)**:
Let $G$ be a finite group of odd order such that $F(G)$ is a Hall subgroup and $G / F(G)$ is
nilpotent. Let $(P_i)_{i \in \iota}$ be non-normal Sylow $p_i$-subgroups for pairwise distinct
primes $p_i$. If $A \trianglelefteq G$ is abelian and $A N_G(P_i) = G$ for all $i \in \iota$, then
there exists $x \in A$ such that $P_i \cap (x \cdot P_i) = \bot$ for all $i \in \iota$. -/
theorem exists_fitting_smul_inf_eq_bot_of_isHallSubgroup_fittingSubgroup_of_odd
    {G : Type*} [Group G] [Finite G] (hodd : Odd (Nat.card G))
    (hHall : (Subgroup.fittingSubgroup G).IsHallSubgroup)
    (hGF : Group.IsNilpotent (G ⧸ Subgroup.fittingSubgroup G))
    {ι : Type*} {p : ι → ℕ} (_hp_inj : Function.Injective p) (hp : ∀ i, (p i).Prime)
    (P : ∀ i, Sylow (p i) G) (hP_nonnorm : ∀ i, ¬ (P i : Subgroup G).Normal)
    {A : Subgroup G} [A.Normal] [IsMulCommutative A]
    (hAN : ∀ i, (A : Set G) * (Subgroup.normalizer (P i : Set G) : Set G) = Set.univ) :
    ∃ x ∈ A, ∀ i,
      (P i : Subgroup G) ⊓ ((x • P i : Sylow (p i) G) : Subgroup G) = ⊥ := by
  classical
  obtain ⟨F, hF_def⟩ : ∃ F, F = Subgroup.fittingSubgroup G := ⟨_, rfl⟩
  have hF_norm : F.Normal := hF_def ▸ Subgroup.instNormalFittingSubgroup
  have hA_le_F : A ≤ F := hF_def ▸ Subgroup.le_fittingSubgroup_of_normal_of_isNilpotent
  have hG_meta : Group.IsMetanilpotent G :=
    Group.isMetanilpotent_iff_isNilpotent_quotient_fittingSubgroup.mpr hGF
  have hG_solv : Group.IsSolvable G := hG_meta.isSolvable
  have hcop_F : (Nat.card F).Coprime F.index := by
    rw [F.index_eq_card]; exact (hF_def ▸ hHall).2.2
  obtain ⟨K, hFK⟩ := Subgroup.exists_right_complement'_of_coprime hcop_F
  have hK_nil : Group.IsNilpotent K :=
    (Group.isNilpotent_congr hFK.symm.QuotientMulEquiv).mp (hF_def ▸ hGF)
  have hK_card : Nat.card K = F.index := by
    have h1 := K.card_mul_index
    rw [hFK.index_eq_card, ← F.card_mul_index, mul_comm (Nat.card F)] at h1
    exact Nat.mul_right_cancel Nat.card_pos h1
  have hK_hall : K.IsHallSubgroup :=
    ⟨Nat.card_pos.ne', Subgroup.index_ne_zero_of_finite, by
      rw [hFK.index_eq_card, hK_card]
      exact hcop_F.symm⟩
  have hF_nil : Group.IsNilpotent F := hF_def ▸ inferInstance
  let π₀ : Set ℕ := Set.range p
  obtain ⟨K₀, hK₀_def⟩ : ∃ K₀, K₀ = (Subgroup.piCore π₀ K).map K.subtype := ⟨_, rfl⟩
  have hK₀_le_K : K₀ ≤ K := hK₀_def ▸ Subgroup.map_subtype_le _
  have hK₀_nil : Group.IsNilpotent K₀ :=
    hK₀_def ▸ (Group.isNilpotent_congr
      ((Subgroup.piCore π₀ K).equivMapOfInjective K.subtype K.subtype_injective)).mp
      inferInstance
  have hp_not_dvd_F : ∀ i, ¬ p i ∣ Nat.card F := by
    intro i hdvd
    have : Fact (p i).Prime := ⟨hp i⟩
    have hnot_idx : ¬ p i ∣ F.index := fun hidx ↦
      (hp i).not_dvd_one (hcop_F.gcd_eq_one ▸ Nat.dvd_gcd hdvd hidx)
    let Q_pi := Subgroup.piCore ({p i} : Set ℕ) F
    let Q_compl := Subgroup.piCore ({p i}ᶜ : Set ℕ) F
    have hcomp := Subgroup.isComplement'_piCore_piCore_compl_of_isNilpotent ({p i} : Set ℕ) F
    have hQF_norm : (Q_pi.map F.subtype).Normal :=
      ConjAct.normal_of_characteristic_of_normal
    have hQF_p : IsPGroup (p i) (Q_pi.map F.subtype) :=
      (isPiGroup_singleton_iff_isPGroup.mp
        (Subgroup.isPiGroup_piCore ({p i} : Set ℕ) F)).map F.subtype
    have hnot_compl : ¬ p i ∣ Nat.card Q_compl := fun hd ↦
      (isPiGroup_iff_prime_dvd_card.mp
        (Subgroup.isPiGroup_piCore ({p i}ᶜ : Set ℕ) F)) (p i) (hp i) hd rfl
    have hQF_card : Nat.card ↥(Q_pi.map F.subtype) = Nat.card (P i) := by
      rw [(Nat.card_congr
            (Q_pi.equivMapOfInjective F.subtype F.subtype_injective).toEquiv).symm,
        (P i).card_eq_multiplicity]
      obtain ⟨r, hr⟩ :=
        (isPiGroup_singleton_iff_isPGroup.mp
          (Subgroup.isPiGroup_piCore ({p i} : Set ℕ) F)).exists_card_eq
      rw [hr]
      congr 1
      rw [← F.card_mul_index, Nat.factorization_mul Nat.card_pos.ne' F.index_ne_zero_of_finite,
        Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnot_idx, add_zero,
        ← hcomp.card_mul_card,
        Nat.factorization_mul Nat.card_pos.ne' Nat.card_pos.ne',
        Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnot_compl, add_zero,
        hr, (hp i).factorization_pow, Finsupp.single_eq_same]
    let Q' : Sylow (p i) G :=
      hQF_p.toSylow fun hidx ↦ by
        have h1 : Nat.card ↥(Q_pi.map F.subtype) * (Q_pi.map F.subtype).index = Nat.card G :=
          Subgroup.card_mul_index _
        rw [hQF_card, ← (P i).card_mul_index] at h1
        exact (P i).not_dvd_index ((Nat.mul_left_cancel Nat.card_pos h1) ▸ hidx)
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G Q' (P i)
    have hQ'_norm : (Q' : Subgroup G).Normal := hQF_norm
    have hPi_eq : (P i : Subgroup G) = (Q' : Subgroup G) := by
      rw [← hg, Sylow.smul_eq_of_normal]
    exact hP_nonnorm i (hPi_eq ▸ hQ'_norm)
  have hp_dvd_K : ∀ i, p i ∣ Nat.card K := by
    intro i
    have : Fact (p i).Prime := ⟨hp i⟩
    have hdvd_G : p i ∣ Nat.card G := by
      have hcardP := (P i).card_eq_multiplicity
      by_contra hndvd
      rw [Nat.factorization_eq_zero_of_not_dvd hndvd, pow_zero] at hcardP
      have hsub : Subsingleton (P i) := (Nat.card_eq_one_iff_unique.mp hcardP).1
      have hbot : (P i : Subgroup G) = ⊥ := Subgroup.eq_bot_of_subsingleton _
      exact hP_nonnorm i (hbot ▸ inferInstance)
    rw [← hFK.card_mul_card] at hdvd_G
    exact ((hp i).dvd_mul.mp hdvd_G).resolve_left (hp_not_dvd_F i)
  have hK₀_hall_K : (Subgroup.piCore π₀ K).IsHallPiSubgroup π₀ :=
    Subgroup.isHallPiSubgroup_piCore_of_isNilpotent π₀ K
  have hK₀_hall_G : K₀.IsHallPiSubgroup π₀ := by
    rw [Subgroup.isHallPiSubgroup_iff_of_finite]
    refine ⟨hK₀_def ▸ (Subgroup.isPiGroup_piCore π₀ K).map K.subtype, fun q hq hqπ hdvd ↦ ?_⟩
    have hmul : K₀.index = (Subgroup.piCore π₀ K).index * K.index := by
      have h1 : Nat.card K₀ * K₀.index = Nat.card G := K₀.card_mul_index
      have h4 : Nat.card K₀ = Nat.card (Subgroup.piCore π₀ K) := hK₀_def ▸
        (Nat.card_congr
          ((Subgroup.piCore π₀ K).equivMapOfInjective K.subtype K.subtype_injective).toEquiv).symm
      rw [h4] at h1
      have h5 : Nat.card (Subgroup.piCore π₀ K) * K₀.index =
          Nat.card (Subgroup.piCore π₀ K) * ((Subgroup.piCore π₀ K).index * K.index) := by
        rw [h1, ← K.card_mul_index, ← (Subgroup.piCore π₀ K).card_mul_index, mul_assoc]
      exact Nat.mul_left_cancel Nat.card_pos h5
    rw [hmul] at hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h2
    · exact hK₀_hall_K.not_dvd_index hq hqπ h1
    · rcases hqπ with ⟨i, rfl⟩
      exact (hp i).not_dvd_one (hK_hall.2.2.gcd_eq_one ▸ Nat.dvd_gcd (hp_dvd_K i) h2)
  have hA_trans : ∀ i, ∀ Q₁ Q₂ : Sylow (p i) G, ∃ a ∈ A, a • Q₁ = Q₂ := by
    intro i Q₁ Q₂
    have : Fact (p i).Prime := ⟨hp i⟩
    obtain ⟨g₁, rfl⟩ := MulAction.exists_smul_eq G (P i) Q₁
    obtain ⟨g₂, rfl⟩ := MulAction.exists_smul_eq G (P i) Q₂
    obtain ⟨a', ha', n, hn, hgn⟩ := Set.mem_mul.mp (hAN i ▸ Set.mem_univ (g₁⁻¹ * g₂))
    refine ⟨g₁ * a' * g₁⁻¹, Subgroup.Normal.conj_mem a' ha' g₁, ?_⟩
    calc (g₁ * a' * g₁⁻¹) • (g₁ • P i)
        = (g₁ * a' * g₁⁻¹ * g₁) • P i := (mul_smul _ g₁ (P i)).symm
      _ = (g₁ * a' * g₁⁻¹ * g₁) • (n • P i) := by rw [Sylow.smul_eq_iff_mem_normalizer.mpr hn]
      _ = ((g₁ * a' * g₁⁻¹ * g₁) * n) • P i := (mul_smul _ n (P i)).symm
      _ = (g₁ * (a' * n)) • P i := by group
      _ = (g₁ * (g₁⁻¹ * g₂)) • P i := by rw [hgn]
      _ = g₂ • P i := by simp
  have hSylow_K₀ : ∀ i, ∃ K_i : Sylow (p i) G, (K_i : Subgroup G) ≤ K₀ := by
    intro i
    have : Fact (p i).Prime := ⟨hp i⟩
    obtain ⟨Q⟩ : Nonempty (Sylow (p i) K₀) := inferInstance
    have hcardQ : Nat.card ↥((Q : Subgroup K₀).map K₀.subtype) = Nat.card (P i) := by
      rw [(Nat.card_congr
          ((Q : Subgroup K₀).equivMapOfInjective K₀.subtype K₀.subtype_injective).toEquiv).symm,
        Q.card_eq_multiplicity, (P i).card_eq_multiplicity]
      congr 1
      rw [← K₀.card_mul_index, Nat.factorization_mul Nat.card_pos.ne' K₀.index_ne_zero_of_finite,
        Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (hK₀_hall_G.not_dvd_index (hp i) ⟨i, rfl⟩),
        add_zero]
    refine ⟨(Q.isPGroup.map K₀.subtype).toSylow fun hidx ↦ ?_, Subgroup.map_subtype_le _⟩
    have h1 : Nat.card ↥((Q : Subgroup K₀).map K₀.subtype) *
        ((Q : Subgroup K₀).map K₀.subtype).index = Nat.card G := Subgroup.card_mul_index _
    rw [hcardQ, ← (P i).card_mul_index] at h1
    exact (P i).not_dvd_index ((Nat.mul_left_cancel Nat.card_pos h1) ▸ hidx)
  have hAK₀_norm : (A ⊔ K₀).Normal := by
    rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff]
    intro g _
    obtain ⟨⟨f, k⟩, rfl⟩ := hFK.2 g
    refine (Subgroup.normalizer ((A ⊔ K₀ : Subgroup G) : Set G)).mul_mem ?_ ?_
    · rw [Subgroup.mem_normalizer_iff_map_conj_eq]
      change (A ⊔ K₀).map (MulAut.conj (f : G)).toMonoidHom = A ⊔ K₀
      have hconj_A : A.map (MulAut.conj (f : G)).toMonoidHom = A :=
        Subgroup.Normal.conj_smul_eq_self (f : G) A
      suffices hconj_K₀ : K₀.map (MulAut.conj (f : G)).toMonoidHom ≤ A ⊔ K₀ by
        have hle : (A ⊔ K₀).map (MulAut.conj (f : G)).toMonoidHom ≤ A ⊔ K₀ := by
          rw [Subgroup.map_sup, hconj_A]; exact sup_le le_sup_left hconj_K₀
        have hcard : Nat.card ↥(A ⊔ K₀) ≤
            Nat.card ↥((A ⊔ K₀).map (MulAut.conj (f : G)).toMonoidHom) :=
          (Nat.card_congr ((MulAut.conj (f : G)).subgroupMap (A ⊔ K₀)).toEquiv).le
        exact Subgroup.eq_of_le_of_card_ge hle hcard
      have hK₀_eq : K₀ = ⨆ q ∈ (Nat.card K₀).primeFactors,
          (Subgroup.pCore q K₀).map K₀.subtype := by
        calc K₀ = (⊤ : Subgroup K₀).map K₀.subtype := by
              rw [Subgroup.map_top, Subgroup.range_subtype]
          _ = (Subgroup.fittingSubgroup K₀).map K₀.subtype := by
              rw [Subgroup.fittingSubgroup_eq_top_iff.mpr hK₀_nil]
          _ = ⨆ q ∈ (Nat.card K₀).primeFactors, (Subgroup.pCore q K₀).map K₀.subtype := by
              rw [Subgroup.fittingSubgroup_eq_iSup_pCore]; simp [Subgroup.map_iSup]
      conv_lhs => rw [hK₀_eq]
      rw [Subgroup.map_iSup]
      refine iSup_le fun q ↦ ?_
      rw [Subgroup.map_iSup]
      refine iSup_le fun hq_mem ↦ ?_
      have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
      have : Fact q.Prime := ⟨hq⟩
      obtain ⟨i, rfl⟩ : q ∈ π₀ :=
        (isPiGroup_iff_prime_dvd_card.mp hK₀_hall_G.isPiGroup) q hq
          (Nat.dvd_of_mem_primeFactors hq_mem)
      obtain ⟨K_i, hKi_le⟩ := hSylow_K₀ i
      have hKi₀_p : IsPGroup (p i) ((K_i : Subgroup G).subgroupOf K₀) := fun ⟨x, hx⟩ ↦ by
        obtain ⟨r, hr⟩ := K_i.isPGroup ⟨x.1, hx⟩
        have hr' : ((⟨x.1, hx⟩ : (K_i : Subgroup G)) ^ p i ^ r : G) = 1 := Subtype.ext_iff.mp hr
        exact ⟨r, Subtype.ext (Subtype.ext hr')⟩
      let K_i₀ : Sylow (p i) K₀ := hKi₀_p.toSylow fun hdvd ↦
        K_i.not_dvd_index (hdvd.trans (Subgroup.relIndex_dvd_index_of_le hKi_le))
      have hcore_le_Ki : (Subgroup.pCore (p i) K₀).map K₀.subtype ≤ (K_i : Subgroup G) := by
        have hle1 : Subgroup.pCore (p i) K₀ ≤ (K_i : Subgroup G).subgroupOf K₀ :=
          pCore_le_sylow' (hp i) K_i₀
        calc (Subgroup.pCore (p i) K₀).map K₀.subtype
            ≤ ((K_i : Subgroup G).subgroupOf K₀).map K₀.subtype := Subgroup.map_mono hle1
          _ = (K_i : Subgroup G) := Subgroup.map_subgroupOf_eq_of_le hKi_le
      obtain ⟨a, haA, ha_conj⟩ := hA_trans i K_i ((f : G) • K_i)
      have hconj_Ki : (K_i : Subgroup G).map (MulAut.conj (f : G)).toMonoidHom =
          (K_i : Subgroup G).map (MulAut.conj a).toMonoidHom := by
        change MulAut.conj (f : G) • (K_i : Subgroup G) = MulAut.conj a • (K_i : Subgroup G)
        rw [← Sylow.coe_subgroup_smul, ← Sylow.coe_subgroup_smul, ha_conj]
      calc ((Subgroup.pCore (p i) K₀).map K₀.subtype).map (MulAut.conj (f : G)).toMonoidHom
          ≤ (K_i : Subgroup G).map (MulAut.conj (f : G)).toMonoidHom :=
            Subgroup.map_mono hcore_le_Ki
        _ = (K_i : Subgroup G).map (MulAut.conj a).toMonoidHom := hconj_Ki
        _ ≤ A ⊔ K₀ := by
          rintro _ ⟨z, hz, rfl⟩
          change a * z * a⁻¹ ∈ A ⊔ K₀
          exact (A ⊔ K₀).mul_mem
            ((A ⊔ K₀).mul_mem (Subgroup.mem_sup_left haA) (Subgroup.mem_sup_right (hKi_le hz)))
            ((A ⊔ K₀).inv_mem (Subgroup.mem_sup_left haA))
    · rw [Subgroup.mem_normalizer_iff_map_conj_eq]
      change (A ⊔ K₀).map (MulAut.conj (k : G)).toMonoidHom = A ⊔ K₀
      have hconj_A : A.map (MulAut.conj (k : G)).toMonoidHom = A :=
        Subgroup.Normal.conj_smul_eq_self (k : G) A
      have hconj_K₀ : K₀.map (MulAut.conj (k : G)).toMonoidHom = K₀ := by
        rw [hK₀_def, Subgroup.map_map]
        have hchar : (Subgroup.piCore π₀ K).map (MulAut.conj k).toMonoidHom =
            Subgroup.piCore π₀ K :=
          ((Subgroup.piCore π₀ K).characteristic_iff_map_eq.mp inferInstance) (MulAut.conj k)
        calc (Subgroup.piCore π₀ K).map ((MulAut.conj (k : G)).toMonoidHom.comp K.subtype)
            = (Subgroup.piCore π₀ K).map (K.subtype.comp (MulAut.conj k).toMonoidHom) := by
              congr 1
          _ = ((Subgroup.piCore π₀ K).map (MulAut.conj k).toMonoidHom).map K.subtype :=
              (Subgroup.map_map _ _ _).symm
          _ = (Subgroup.piCore π₀ K).map K.subtype := by rw [hchar]
      rw [Subgroup.map_sup, hconj_A, hconj_K₀]
  obtain ⟨M, hM_def⟩ : ∃ M, M = A ⊔ K₀ := ⟨_, rfl⟩
  have hM_norm : M.Normal := hM_def ▸ hAK₀_norm
  have hM_inf_F : M ⊓ F = A := by
    apply le_antisymm
    · rintro z ⟨hzM, hzF⟩
      rw [hM_def, sup_comm] at hzM
      change z ∈ ((K₀ ⊔ A : Subgroup G) : Set G) at hzM
      rw [Subgroup.mul_normal K₀ A] at hzM
      obtain ⟨k₀, hk₀, a, haA, rfl⟩ := Set.mem_mul.mp hzM
      have hk₀F : k₀ ∈ F := by simpa using F.mul_mem hzF (F.inv_mem (hA_le_F haA))
      have hk₀1 : k₀ = 1 :=
        Subgroup.mem_bot.mp ((disjoint_iff.mp hFK.disjoint) ▸ ⟨hk₀F, hK₀_le_K hk₀⟩)
      simpa [hk₀1] using haA
    · exact le_inf (hM_def ▸ le_sup_left) hA_le_F
  have hFM_eq : (Subgroup.fittingSubgroup M).map M.subtype = A := by
    apply le_antisymm
    · have : ((Subgroup.fittingSubgroup M).map M.subtype).Normal :=
        ConjAct.normal_of_characteristic_of_normal
      have : Group.IsNilpotent ↥((Subgroup.fittingSubgroup M).map M.subtype) :=
        (Group.isNilpotent_congr
          ((Subgroup.fittingSubgroup M).equivMapOfInjective M.subtype M.subtype_injective)).mp
          inferInstance
      rw [← hM_inf_F]
      exact le_inf (Subgroup.map_subtype_le _)
        (hF_def ▸ Subgroup.le_fittingSubgroup_of_normal_of_isNilpotent)
    · have hA_le_M : A ≤ M := hM_def ▸ le_sup_left
      have : (A.subgroupOf M).Normal := Subgroup.normal_subgroupOf
      have : Group.IsNilpotent ↥(A.subgroupOf M) :=
        (Group.isNilpotent_congr (Subgroup.subgroupOfEquivOfLe hA_le_M)).mpr inferInstance
      calc A = (A.subgroupOf M).map M.subtype := (Subgroup.map_subgroupOf_eq_of_le hA_le_M).symm
        _ ≤ (Subgroup.fittingSubgroup M).map M.subtype :=
            Subgroup.map_mono Subgroup.le_fittingSubgroup_of_normal_of_isNilpotent
  have hM_solv : Group.IsSolvable M := Group.isSolvable_of_isSolvable_injective M.subtype_injective
  have hM_odd : Odd (Nat.card M) := Odd.of_dvd_nat hodd M.card_subgroup_dvd_card
  have hK₀_le_M : K₀ ≤ M := hM_def ▸ le_sup_right
  let H₀ : Subgroup M := K₀.subgroupOf M
  have hH₀_nil : Group.IsNilpotent H₀ :=
    (Group.isNilpotent_congr (Subgroup.subgroupOfEquivOfLe hK₀_le_M)).mpr hK₀_nil
  have hH₀_hall : H₀.IsHallPiSubgroup π₀ := hK₀_hall_G.subgroupOf hK₀_le_M
  obtain ⟨m, hm⟩ := hH₀_hall.exists_conj_inf_eq_piCore_of_isSolvable_odd hM_odd
  have hpiM_bot : Subgroup.piCore π₀ M = ⊥ := by
    rw [← hH₀_hall.normalCore_eq_piCore]
    have hcore_le_A : H₀.normalCore.map M.subtype ≤ A :=
      hFM_eq ▸ Subgroup.map_mono
        ((Subgroup.normalCore_le_inf_fittingSubgroup (H := H₀)).trans inf_le_right)
    have hcore_le_K₀ : H₀.normalCore.map M.subtype ≤ K₀ := by
      calc H₀.normalCore.map M.subtype ≤ H₀.map M.subtype := Subgroup.map_mono H₀.normalCore_le
        _ = K₀ := Subgroup.map_subgroupOf_eq_of_le hK₀_le_M
    have hK₀_inf_A : K₀ ⊓ A = ⊥ :=
      le_bot_iff.mp ((inf_le_inf hK₀_le_K hA_le_F).trans (disjoint_iff.mp hFK.disjoint.symm).le)
    have hmap_bot : H₀.normalCore.map M.subtype = ⊥ :=
      le_bot_iff.mp (hK₀_inf_A ▸ le_inf hcore_le_K₀ hcore_le_A)
    rw [eq_bot_iff]
    intro z hz
    exact Subgroup.mem_bot.mpr
      (Subtype.ext (Subgroup.mem_bot.mp (hmap_bot ▸ Subgroup.mem_map_of_mem M.subtype hz)))
  rw [hpiM_bot] at hm
  have hK₀_conj_m : K₀ ⊓ MulAut.conj (m : G) • K₀ = ⊥ := by
    have hmap := congrArg (Subgroup.map M.subtype) hm
    rw [Subgroup.map_inf _ _ M.subtype M.subtype_injective, Subgroup.map_bot] at hmap
    have hH₀_map : H₀.map M.subtype = K₀ := Subgroup.map_subgroupOf_eq_of_le hK₀_le_M
    have hconj_map : (MulAut.conj m • H₀).map M.subtype = MulAut.conj (m : G) • K₀ := by
      rw [← hH₀_map]
      change (H₀.map (MulAut.conj m).toMonoidHom).map M.subtype =
        (H₀.map M.subtype).map (MulAut.conj (m : G)).toMonoidHom
      rw [Subgroup.map_map, Subgroup.map_map]
      exact congrArg (Subgroup.map · H₀) (by ext u; rfl)
    rwa [hH₀_map, hconj_map] at hmap
  have hm_mul : (m : G) ∈ (K₀ : Set G) * (A : Set G) := by
    have hm' : (m : G) ∈ ((K₀ ⊔ A : Subgroup G) : Set G) := by
      rw [SetLike.mem_coe, sup_comm, ← hM_def]; exact m.2
    rwa [Subgroup.mul_normal K₀ A] at hm'
  obtain ⟨k₀, hk₀, a', ha'A, hmk₀a'⟩ := Set.mem_mul.mp hm_mul
  let x := k₀ * a' * k₀⁻¹
  have hxA : x ∈ A := Subgroup.Normal.conj_mem a' ha'A k₀
  have hmxk₀ : x * k₀ = (m : G) := by simp [x, hmk₀a', mul_assoc]
  have hK₀_conj_x : K₀ ⊓ MulAut.conj x • K₀ = ⊥ := by
    have hconj_k₀ : MulAut.conj k₀ • K₀ = K₀ :=
      Subgroup.mem_normalizer_iff_map_conj_eq.mp (Subgroup.le_normalizer hk₀)
    have hconj_eq : MulAut.conj (m : G) • K₀ = MulAut.conj x • K₀ := by
      rw [← hmxk₀, map_mul, mul_smul, hconj_k₀]
    rwa [← hconj_eq]
  refine ⟨x, hxA, fun i ↦ ?_⟩
  obtain ⟨K_i, hKi_le⟩ := hSylow_K₀ i
  have hKi_bot : (K_i : Subgroup G) ⊓ ((x • K_i : Sylow (p i) G) : Subgroup G) = ⊥ := by
    rw [Sylow.coe_subgroup_smul, eq_bot_iff, ← hK₀_conj_x]
    exact inf_le_inf hKi_le (Subgroup.map_mono hKi_le)
  obtain ⟨b_i, hb_iA, hbi_eq⟩ := hA_trans i K_i (P i)
  have hcomm_bx : Commute b_i x :=
    congrArg Subtype.val (mul_comm' (⟨b_i, hb_iA⟩ : A) ⟨x, hxA⟩)
  have hsmul_comm : x • P i = b_i • (x • K_i) := by
    rw [← hbi_eq, ← mul_smul, ← hcomm_bx.eq, mul_smul]
  have hmap_bi := congrArg (Subgroup.map (MulAut.conj b_i : G →* G)) hKi_bot
  rw [Subgroup.map_inf _ _ (MulAut.conj b_i : G →* G) (MulAut.conj b_i).injective,
    Subgroup.map_bot] at hmap_bi
  have h1 : (K_i : Subgroup G).map (MulAut.conj b_i : G →* G) = (P i : Subgroup G) := by
    rw [← hbi_eq, Sylow.coe_subgroup_smul]; rfl
  have h2 : ((x • K_i : Sylow (p i) G) : Subgroup G).map (MulAut.conj b_i : G →* G) =
      ((x • P i : Sylow (p i) G) : Subgroup G) := by
    rw [hsmul_comm, Sylow.coe_subgroup_smul]; rfl
  rwa [h1, h2] at hmap_bi

end KeyLemma

/-! ### 3. Modular reduction helpers for Theorem 1.5 -/

section MainTheoremHelpers

universe u v

private lemma sylow_mapSurjective_smul_eq {G H : Type*} [Group G] [Group H] [Finite G]
    {p : ℕ} [Fact p.Prime] {f : G →* H} (hf : Function.Surjective f) (P : Sylow p G) (g : G) :
    (f g) • P.mapSurjective hf = (g • P).mapSurjective hf := by
  apply Sylow.ext
  rw [Sylow.coe_subgroup_smul, Sylow.coe_mapSurjective hf, Sylow.coe_mapSurjective hf,
    Sylow.coe_subgroup_smul]
  change ((P : Subgroup G).map f).map (MulAut.conj (f g)).toMonoidHom =
    ((P : Subgroup G).map (MulAut.conj g).toMonoidHom).map f
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1; ext x; simp [MulAut.conj_apply]

private lemma fittingSubgroup_quotient_piCore_compl_eq_pCore {G : Type*} [Group G] [Finite G]
    {p₀ : ℕ} (hp₀ : p₀.Prime) :
    Subgroup.fittingSubgroup (G ⧸ Subgroup.piCore ({p₀}ᶜ : Set ℕ) G) =
      Subgroup.pCore p₀ (G ⧸ Subgroup.piCore ({p₀}ᶜ : Set ℕ) G) := by
  have : Fact p₀.Prime := ⟨hp₀⟩
  let N := Subgroup.piCore ({p₀}ᶜ : Set ℕ) G
  refine fittingSubgroup_eq_pCore_of_piCore_compl_eq_bot hp₀ ?_
  have hle : Subgroup.piCore ({p₀}ᶜ : Set ℕ) (Subgroup.fittingSubgroup (G ⧸ N)) ≤
      (Subgroup.piCore ({p₀}ᶜ : Set ℕ) (G ⧸ N)).subgroupOf
        (Subgroup.fittingSubgroup (G ⧸ N)) := by
    intro z hz
    have : ((Subgroup.piCore ({p₀}ᶜ : Set ℕ) (Subgroup.fittingSubgroup (G ⧸ N))).map
        (Subgroup.fittingSubgroup (G ⧸ N)).subtype).Normal :=
      ConjAct.normal_of_characteristic_of_normal
    exact Subgroup.le_piCore_of_isPiGroup
      ((Subgroup.isPiGroup_piCore ({p₀}ᶜ : Set ℕ) _).map _) (Subgroup.mem_map_of_mem _ hz)
  rw [Subgroup.piCore_quotient_piCore_eq_bot] at hle
  rw [eq_bot_iff]
  intro z hz
  exact Subgroup.mem_bot.mpr (Subtype.ext (Subgroup.mem_bot.mp (hle hz)))

private lemma metanilpotent_frattini_step {G : Type*} [Group G] [Finite G]
    {ι : Type*} {p : ι → ℕ} [∀ i, Fact (p i).Prime] (hp : ∀ i, (p i).Prime)
    (P : ∀ i, Sylow (p i) G)
    {xbar : G ⧸ frattini G} (hxbar_F : xbar ∈ Subgroup.fittingSubgroup (G ⧸ frattini G))
    (hxbar_eq : ∀ i,
      (((P i).mapSurjective (QuotientGroup.mk'_surjective (frattini G)) :
        Sylow (p i) (G ⧸ frattini G)) : Subgroup (G ⧸ frattini G)) ⊓
      (((xbar • ((P i).mapSurjective (QuotientGroup.mk'_surjective (frattini G)))) :
        Sylow (p i) (G ⧸ frattini G)) : Subgroup (G ⧸ frattini G)) =
      Subgroup.pCore (p i) (G ⧸ frattini G)) :
    ∃ x ∈ Subgroup.fittingSubgroup G, ∀ i,
      (P i : Subgroup G) ⊓ ((x • P i : Sylow (p i) G) : Subgroup G) =
        Subgroup.pCore (p i) G := by
  let Φ := frattini G
  let π := QuotientGroup.mk' Φ
  rw [Subgroup.fittingSubgroup_quotient_frattini] at hxbar_F
  obtain ⟨x, hxF, rfl⟩ := Subgroup.mem_map.mp hxbar_F
  refine ⟨x, hxF, fun i ↦ le_antisymm ?_
    (le_inf (pCore_le_sylow' (hp i) (P i)) (pCore_le_sylow' (hp i) (x • P i)))⟩
  refine le_pCore_of_le_fittingSubgroup_of_isPGroup (hp i) (fun y ⟨hy1, hy2⟩ ↦ ?_)
    (fun ⟨y, hy⟩ ↦ by
      obtain ⟨k, hk⟩ := (P i).isPGroup ⟨y, hy.1⟩
      have hyk : y ^ p i ^ k = 1 := Subtype.ext_iff.mp hk
      exact ⟨k, Subtype.ext hyk⟩)
  let Pbar := (P i).mapSurjective (QuotientGroup.mk'_surjective Φ)
  have hπy : π y ∈ (Pbar : Subgroup (G ⧸ Φ)) ⊓ (((π x) • Pbar : Sylow (p i) (G ⧸ Φ)) :
      Subgroup (G ⧸ Φ)) := by
    refine ⟨(Sylow.coe_mapSurjective (QuotientGroup.mk'_surjective Φ) (P i)).symm ▸
      Subgroup.mem_map_of_mem π hy1, ?_⟩
    rw [sylow_mapSurjective_smul_eq (QuotientGroup.mk'_surjective Φ) (P i) x,
      Sylow.coe_mapSurjective (QuotientGroup.mk'_surjective Φ)]
    exact Subgroup.mem_map_of_mem π hy2
  rw [hxbar_eq i] at hπy
  have hπy_F : π y ∈ (Subgroup.fittingSubgroup G).map π := by
    rw [← Subgroup.fittingSubgroup_quotient_frattini]
    exact Subgroup.pCore_le_fittingSubgroup hπy
  obtain ⟨f, hfF, hfy⟩ := Subgroup.mem_map.mp hπy_F
  have hdiff : f⁻¹ * y ∈ Φ := QuotientGroup.eq.mp hfy
  simpa using (Subgroup.fittingSubgroup G).mul_mem hfF (Subgroup.frattini_le_fittingSubgroup hdiff)

private lemma fittingSubgroup_quotient_pCore_subgroupOf_eq
    {G : Type*} [Group G] [Finite G] {p₀ : ℕ} (hp₀ : p₀.Prime)
    {P₀ : Sylow p₀ G} {N A M : Subgroup G} [A.Normal] [M.Normal]
    (hN : N = Subgroup.piCore ({p₀}ᶜ : Set ℕ) G)
    (hA : A = Subgroup.pCore p₀ G)
    (hM : M = N ⊔ (P₀ : Subgroup G)) :
    Subgroup.fittingSubgroup (M ⧸ A.subgroupOf M) =
      (Subgroup.fittingSubgroup M).map (QuotientGroup.mk' (A.subgroupOf M)) := by
  have : Fact p₀.Prime := ⟨hp₀⟩
  have hN_norm : N.Normal := hN ▸ inferInstance
  obtain ⟨A_M, hAM_def⟩ : ∃ A_M, A_M = A.subgroupOf M := ⟨_, rfl⟩
  have hA_M_norm : A_M.Normal := hAM_def ▸ Subgroup.normal_subgroupOf
  let π_A := QuotientGroup.mk' A_M
  obtain ⟨F_M, hFM_def⟩ : ∃ F_M, F_M = Subgroup.fittingSubgroup M := ⟨_, rfl⟩
  have hFM_norm : F_M.Normal := hFM_def ▸ inferInstance
  have hFM_nil : Group.IsNilpotent F_M := hFM_def ▸ inferInstance
  obtain ⟨Kbar, hKbar_def⟩ : ∃ Kbar, Kbar = Subgroup.fittingSubgroup (M ⧸ A_M) := ⟨_, rfl⟩
  have hKbar_norm : Kbar.Normal := hKbar_def ▸ inferInstance
  have hKbar_nil : Group.IsNilpotent Kbar := hKbar_def ▸ inferInstance
  have hKbar_le : Kbar ≤ F_M.map π_A := by
    let K := Kbar.comap π_A
    have hK_norm : K.Normal := hKbar_norm.comap π_A
    have hA_M_le_K : A_M ≤ K :=
      (QuotientGroup.ker_mk' A_M).symm.le.trans (MonoidHom.ker_le_comap π_A Kbar)
    let N_M : Subgroup M := N.subgroupOf M
    have hN_M_norm : N_M.Normal := Subgroup.normal_subgroupOf
    have hN_M_pi : IsPiGroup ({p₀}ᶜ : Set ℕ) N_M := fun x ↦ by
      refine ⟨isOfFinOrder_of_finite x, fun q hq hdvd ↦ ?_⟩
      have hxN : x.1.1 ∈ Subgroup.piCore ({p₀}ᶜ : Set ℕ) G := hN ▸ x.2
      have hord : orderOf (⟨x.1.1, hxN⟩ : Subgroup.piCore ({p₀}ᶜ : Set ℕ) G) = orderOf x := by
        rw [Subgroup.orderOf_mk, Subgroup.orderOf_coe, Subgroup.orderOf_coe]
      exact (Subgroup.isPiGroup_piCore ({p₀}ᶜ : Set ℕ) G ⟨x.1.1, hxN⟩).2 q hq (hord ▸ hdvd)
    have hNbar_idx_p : IsPGroup p₀ ((M ⧸ A_M) ⧸ (N_M.map π_A)) := by
      intro q
      obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective _ q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective A_M m
      have hgM : (g : G) ∈ (((P₀ : Subgroup G) ⊔ N : Subgroup G) : Set G) := by
        change (g : G) ∈ (P₀ : Subgroup G) ⊔ N
        rw [sup_comm, ← hM]; exact g.2
      rw [Subgroup.mul_normal (P₀ : Subgroup G) N] at hgM
      obtain ⟨v, hvP, u, huN, huv⟩ := Set.mem_mul.mp hgM
      have hvM : v ∈ M := hM ▸ Subgroup.mem_sup_right hvP
      have huM : u ∈ M := hM ▸ Subgroup.mem_sup_left huN
      obtain ⟨k, hk⟩ := P₀.isPGroup ⟨v, hvP⟩
      refine ⟨k, ?_⟩
      have hg_eq : g = ⟨v, hvM⟩ * ⟨u, huM⟩ := Subtype.ext huv.symm
      rw [hg_eq, map_mul, map_mul]
      have hu_ker : QuotientGroup.mk' (N_M.map π_A) (π_A ⟨u, huM⟩) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_map_of_mem π_A huN)
      have hv_pow : (⟨v, hvM⟩ : M) ^ p₀ ^ k = 1 :=
        Subtype.ext (by simpa using Subtype.ext_iff.mp hk)
      rw [hu_ker, mul_one, ← map_pow, ← map_pow, hv_pow, map_one, map_one]
    have hA_le_M : A ≤ M := (hA ▸ pCore_le_sylow' hp₀ P₀).trans (hM ▸ le_sup_right)
    have hA_M_p : IsPGroup p₀ A_M :=
      (hA ▸ Subgroup.isPGroup_pCore p₀ G).of_injective
        ((Subgroup.subgroupOfEquivOfLe hA_le_M).toMonoidHom.comp (Subgroup.inclusion hAM_def.le))
        ((Subgroup.subgroupOfEquivOfLe hA_le_M).injective.comp (Subgroup.inclusion_injective _))
    have hOp₀_Kbar : Subgroup.pCore p₀ Kbar = ⊥ := by
      let L : Subgroup M := ((Subgroup.pCore p₀ Kbar).map Kbar.subtype).comap π_A
      have hchar_norm : ((Subgroup.pCore p₀ Kbar).map Kbar.subtype).Normal :=
        ConjAct.normal_of_characteristic_of_normal
      have hL_norm : L.Normal := hchar_norm.comap π_A
      have hL_p : IsPGroup p₀ L := by
        rw [← isPiGroup_singleton_iff_isPGroup] at hA_M_p ⊢
        refine ((isPiGroup_singleton_iff_isPGroup.mpr
          ((Subgroup.isPGroup_pCore p₀ Kbar).map Kbar.subtype)).comap_of_ker_isPiGroup
          π_A ?_)
        rw [QuotientGroup.ker_mk']; exact hA_M_p
      have hL_le_pCoreM : L ≤ Subgroup.pCore p₀ M :=
        Subgroup.le_pCore_of_normal_of_isPGroup hL_p
      have hpCoreM_le_A : (Subgroup.pCore p₀ M).map M.subtype ≤ A := by
        have : ((Subgroup.pCore p₀ M).map M.subtype).Normal :=
          ConjAct.normal_of_characteristic_of_normal
        rw [hA]
        exact Subgroup.le_pCore_of_normal_of_isPGroup
          ((Subgroup.isPGroup_pCore p₀ M).map M.subtype)
      have hL_le_AM : L ≤ A_M := fun z hz ↦ by
        rw [hAM_def]; exact hpCoreM_le_A (Subgroup.mem_map_of_mem M.subtype (hL_le_pCoreM hz))
      rw [eq_bot_iff]
      intro z hz
      have hz_mem : z.1 ∈ (Subgroup.pCore p₀ Kbar).map Kbar.subtype :=
        Subgroup.mem_map_of_mem Kbar.subtype hz
      obtain ⟨w, hwm⟩ := QuotientGroup.mk'_surjective A_M z.1
      have hw_in_L : w ∈ L := by rw [Subgroup.mem_comap, hwm]; exact hz_mem
      have hz1 : z.1 = 1 := hwm ▸ (QuotientGroup.eq_one_iff w).mpr (hL_le_AM hw_in_L)
      exact Subgroup.mem_bot.mpr (Subtype.ext hz1)
    have hKbar_pi : IsPiGroup ({p₀}ᶜ : Set ℕ) Kbar := by
      rw [isPiGroup_iff_prime_dvd_card]
      intro q hq hdvd hqp₀
      rw [Set.mem_singleton_iff] at hqp₀
      subst hqp₀
      exact pCore_ne_bot_of_isNilpotent_of_dvd_card hq hdvd hOp₀_Kbar
    have hKbar_le_Nbar : Kbar ≤ N_M.map π_A := by
      intro y hy
      have hy_pi : IsPiGroup ({p₀}ᶜ : Set ℕ) (Subgroup.zpowers y) :=
        hKbar_pi.to_le (Subgroup.zpowers_le.mpr hy)
      obtain ⟨k, hk⟩ := hNbar_idx_p (QuotientGroup.mk' (N_M.map π_A) y)
      have hy_pow_mem : y ^ p₀ ^ k ∈ N_M.map π_A := by
        rw [← QuotientGroup.eq_one_iff]
        exact (map_pow (QuotientGroup.mk' (N_M.map π_A)) y (p₀ ^ k)).trans hk
      have hcop_y : Nat.Coprime (orderOf y) (p₀ ^ k) := by
        refine ((hp₀.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_).pow_left k).symm
        exact False.elim ((hy_pi ⟨y, Subgroup.mem_zpowers y⟩).2 p₀ hp₀
          ((Subgroup.orderOf_coe ⟨y, Subgroup.mem_zpowers y⟩).symm ▸ hdvd) rfl)
      let cr := Nat.chineseRemainder hcop_y 1 0
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero cr.2.2
      have hy_eq : y = (y ^ p₀ ^ k) ^ q := by
        calc y = y ^ 1 := (pow_one y).symm
          _ = y ^ (1 % orderOf y) := by rw [pow_mod_orderOf]
          _ = y ^ (cr.1 % orderOf y) := by rw [cr.2.1]
          _ = y ^ cr.1 := pow_mod_orderOf y cr.1
          _ = (y ^ p₀ ^ k) ^ q := by rw [hq, pow_mul]
      rw [hy_eq]
      exact (N_M.map π_A).pow_mem hy_pow_mem q
    have hK_nil : Group.IsNilpotent K := by
      let π_N_M := QuotientGroup.mk' N_M
      have hK_le_AN : K ≤ A_M ⊔ N_M := by
        intro m hm
        obtain ⟨n, hnN, hnm⟩ := hKbar_le_Nbar hm
        have ha : n⁻¹ * m ∈ A_M := QuotientGroup.eq.mp hnm
        simpa [sup_comm] using
          Subgroup.mul_mem _ (Subgroup.mem_sup_left hnN) (Subgroup.mem_sup_right ha)
      let φ : K →* (A_M.map π_N_M) × Kbar :=
        MonoidHom.prod
          ((π_N_M.domRestrict K).codRestrict (A_M.map π_N_M) fun x ↦ by
            have hx : x.1 ∈ ((A_M ⊔ N_M : Subgroup M) : Set M) := hK_le_AN x.2
            rw [Subgroup.normal_mul A_M N_M] at hx
            obtain ⟨a, haA, n, hnN, han⟩ := Set.mem_mul.mp hx
            refine ⟨a, haA, ?_⟩
            have hn1 : π_N_M n = 1 := (QuotientGroup.eq_one_iff n).mpr (SetLike.mem_coe.mp hnN)
            change π_N_M a = π_N_M x.1
            rw [← han, map_mul, hn1, mul_one])
          ((π_A.domRestrict K).codRestrict Kbar fun x ↦ x.2)
      have hφ_inj : Function.Injective φ := by
        rw [injective_iff_map_eq_one]
        intro x hx
        have h1 : π_N_M x.1 = 1 := congrArg (fun p ↦ (p.1 : M ⧸ N_M)) hx
        have h2 : π_A x.1 = 1 := congrArg (fun p ↦ (p.2 : M ⧸ A_M)) hx
        have hxN : x.1 ∈ N_M := (QuotientGroup.eq_one_iff x.1).mp h1
        have hxA : x.1 ∈ A_M := (QuotientGroup.eq_one_iff x.1).mp h2
        have hdisj : Disjoint A_M N_M :=
          IsPiGroup.disjoint_of_disjoint disjoint_compl_right
            (isPiGroup_singleton_iff_isPGroup.mpr hA_M_p) hN_M_pi
        exact Subtype.ext (Subgroup.mem_bot.mp
          ((disjoint_iff.mp hdisj) ▸ (⟨hxA, hxN⟩ : x.1 ∈ A_M ⊓ N_M)))
      have hA_nil : Group.IsNilpotent A := hA ▸ (Subgroup.isPGroup_pCore p₀ G).isNilpotent
      have hA_M_nil : Group.IsNilpotent A_M := hAM_def ▸
        (Group.isNilpotent_congr (Subgroup.subgroupOfEquivOfLe hA_le_M)).mpr inferInstance
      have hA_bar_nil : Group.IsNilpotent (A_M.map π_N_M) :=
        Group.nilpotent_of_surjective
          ((π_N_M.domRestrict A_M).codRestrict (A_M.map π_N_M) fun x ↦ ⟨x.1, x.2, rfl⟩)
          fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩
      exact (Group.isNilpotent_congr (MonoidHom.ofInjective hφ_inj).symm).mp
        (Subgroup.isNilpotent _)
    have hK_le_FM : K ≤ F_M :=
      hFM_def ▸ Subgroup.le_fittingSubgroup_of_normal_of_isNilpotent
    calc Kbar = K.map π_A :=
          (Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective A_M) Kbar).symm
      _ ≤ F_M.map π_A := Subgroup.map_mono hK_le_FM
  have hFM_map_le : F_M.map π_A ≤ Kbar := by
    have : Group.IsNilpotent (F_M.map π_A) :=
      Group.nilpotent_of_surjective
        ((π_A.domRestrict F_M).codRestrict (F_M.map π_A) fun x ↦ ⟨x.1, x.2, rfl⟩)
        fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩
    exact hKbar_def ▸ Subgroup.le_fittingSubgroup_of_normal_of_isNilpotent
  have heq : Subgroup.fittingSubgroup (M ⧸ A_M) = F_M.map π_A := by
    rw [← hKbar_def]; exact le_antisymm hKbar_le hFM_map_le
  exact hFM_def ▸ (hAM_def ▸ heq)

private lemma metanilpotent_quotient_piCore_compl_step
    {G : Type*} [Group G] [Finite G] (hG : Group.IsMetanilpotent G)
    (hodd : Odd (Nat.card G)) (hΦ : frattini G = ⊥) {p₀ : ℕ} (hp₀ : p₀.Prime)
    {ι' : Type*} {p' : ι' → ℕ} (hp'_inj : Function.Injective p') (hp' : ∀ j, (p' j).Prime)
    (P' : ∀ j, Sylow (p' j) G) {i₀ : ι'} (hi₀ : p' i₀ = p₀)
    {N A M : Subgroup G} [A.Normal]
    (hN : N = Subgroup.piCore ({p₀}ᶜ : Set ℕ) G)
    (hA : A = Subgroup.pCore p₀ G)
    (hM : M = N ⊔ (P' i₀ : Subgroup G)) :
    M.Normal ∧ Subgroup.fittingSubgroup G ≤ M ∧
      ∃ a₀ ∈ A, ∀ (j : ι') (b : G), b ∈ N →
        (P' j : Subgroup G) ⊓ (((a₀ * b) • P' j : Sylow (p' j) G) : Subgroup G) ≤ M := by
  have : Fact p₀.Prime := ⟨hp₀⟩
  have hN_norm : N.Normal := hN ▸ inferInstance
  obtain ⟨F, hF_def⟩ : ∃ F, F = Subgroup.fittingSubgroup G := ⟨_, rfl⟩
  have hF_norm : F.Normal := hF_def ▸ inferInstance
  obtain ⟨B, hB⟩ : ∃ B, B = (Subgroup.piCore ({p₀}ᶜ : Set ℕ) (Subgroup.fittingSubgroup G)).map
      (Subgroup.fittingSubgroup G).subtype := ⟨_, rfl⟩
  have hB_norm : B.Normal := hB ▸ ConjAct.normal_of_characteristic_of_normal
  have hB_le_N : B ≤ N := by
    rw [hB, hN]
    exact Subgroup.le_piCore_of_isPiGroup ((Subgroup.isPiGroup_piCore ({p₀}ᶜ : Set ℕ) _).map _)
  have hA_comm : IsMulCommutative A := hA ▸ isMulCommutative_pCore_of_frattini_eq_bot hΦ hp₀
  have hF_eq_AB : F = A ⊔ B := by
    rw [hF_def, hA, hB]; exact fittingSubgroup_eq_pCore_sup_piCore_compl hp₀
  let π_N := QuotientGroup.mk' N
  have hGN_meta : Group.IsMetanilpotent (G ⧸ N) := hG.quotient N
  have hGN_odd : Odd (Nat.card (G ⧸ N)) :=
    Odd.of_dvd_nat hodd ⟨Nat.card N, by rw [Subgroup.card_eq_card_quotient_mul_card_subgroup N]⟩
  have hGN_F : Subgroup.fittingSubgroup (G ⧸ N) = Subgroup.pCore p₀ (G ⧸ N) := by
    cases hN; exact fittingSubgroup_quotient_piCore_compl_eq_pCore hp₀
  have hGN_hall : (Subgroup.fittingSubgroup (G ⧸ N)).IsHallSubgroup :=
    (hGN_meta.isHallPiSubgroup_fittingSubgroup_of_eq_pCore hp₀ hGN_F).isHallSubgroup
  have hGN_nil : Group.IsNilpotent ((G ⧸ N) ⧸ Subgroup.fittingSubgroup (G ⧸ N)) :=
    Group.isMetanilpotent_iff_isNilpotent_quotient_fittingSubgroup.mp hGN_meta
  let P'bar : ∀ j, Sylow (p' j) (G ⧸ N) := fun j ↦
    have : Fact (p' j).Prime := ⟨hp' j⟩
    (P' j).mapSurjective (QuotientGroup.mk'_surjective N)
  let Abar : Subgroup (G ⧸ N) := A.map π_N
  have hAbar_norm : Abar.Normal :=
    Subgroup.Normal.map inferInstance π_N (QuotientGroup.mk'_surjective N)
  have hAbar_comm : IsMulCommutative Abar := by
    let φ : A →* Abar := (π_N.domRestrict A).codRestrict Abar fun x ↦ ⟨x.1, x.2, rfl⟩
    have hφ_surj : Function.Surjective φ := fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩
    exact ⟨⟨fun u v ↦ by
      obtain ⟨a, rfl⟩ := hφ_surj u; obtain ⟨b, rfl⟩ := hφ_surj v
      rw [← map_mul, ← map_mul, mul_comm' a b]⟩⟩
  obtain ⟨a₀bar, ha₀bar_A, ha₀bar_nn⟩ :=
    exists_fitting_smul_inf_eq_bot_of_isHallSubgroup_fittingSubgroup_of_odd hGN_odd
      hGN_hall hGN_nil (fun j₁ j₂ h ↦ Subtype.ext (hp'_inj h))
      (fun j ↦ hp' j.1) (fun j ↦ P'bar j.1)
      (fun (j : {j : ι' // ¬ (P'bar j : Subgroup (G ⧸ N)).Normal}) ↦ j.2)
      (A := Abar) fun (j : {j : ι' // ¬ (P'bar j : Subgroup (G ⧸ N)).Normal}) ↦ by
        have hF_le_AN : F.map π_N ≤ Abar := by
          rw [hF_eq_AB, Subgroup.map_sup]
          refine sup_le le_rfl (fun _ ⟨b, hb, hbeq⟩ ↦ ?_)
          have hb1 : π_N b = 1 := (QuotientGroup.eq_one_iff b).mpr (hB_le_N hb)
          rw [← hbeq, hb1]
          exact Abar.one_mem
        have hN_le_Nbar : (Subgroup.normalizer (P' j.1 : Set G)).map π_N ≤
            Subgroup.normalizer (P'bar j.1 : Set (G ⧸ N)) := by
          rintro _ ⟨g, hg, rfl⟩
          rw [SetLike.mem_coe, ← Sylow.smul_eq_iff_mem_normalizer] at hg
          rw [← Sylow.smul_eq_iff_mem_normalizer]
          dsimp only [P'bar]
          have : Fact (p' j.1).Prime := ⟨hp' j.1⟩
          rw [sylow_mapSurjective_smul_eq (QuotientGroup.mk'_surjective N) (P' j.1) g, hg]
        have hsup_top : Abar ⊔ Subgroup.normalizer (P'bar j.1 : Set (G ⧸ N)) = ⊤ := by
          rw [eq_top_iff]
          have h1 : (Subgroup.normalizer (P' j.1 : Set G) ⊔ F).map π_N = ⊤ := by
            rw [hF_def, normalizer_sup_eq_top_of_isNilpotent_quotient
              (Group.isMetanilpotent_iff_isNilpotent_quotient_fittingSubgroup.mp hG)
              (hp' j.1) (P' j.1), Subgroup.map_top,
              MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective N)]
          rw [← h1, Subgroup.map_sup]
          exact sup_le (hN_le_Nbar.trans le_sup_right) (hF_le_AN.trans le_sup_left)
        calc (Abar : Set (G ⧸ N)) *
              (Subgroup.normalizer (P'bar j.1 : Set (G ⧸ N)) : Set (G ⧸ N))
            = ((Abar ⊔ Subgroup.normalizer (P'bar j.1 : Set (G ⧸ N)) :
                Subgroup (G ⧸ N)) : Set (G ⧸ N)) := (Subgroup.normal_mul Abar _).symm
          _ = Set.univ := by rw [hsup_top, Subgroup.coe_top]
  obtain ⟨a₀, ha₀A, rfl⟩ := Subgroup.mem_map.mp ha₀bar_A
  have hPi₀_bar_eq : (P'bar i₀ : Subgroup (G ⧸ N)) = Subgroup.fittingSubgroup (G ⧸ N) := by
    have hHall_p₀ : (Subgroup.fittingSubgroup (G ⧸ N)).IsHallPiSubgroup {p₀} :=
      hGN_meta.isHallPiSubgroup_fittingSubgroup_of_eq_pCore hp₀ hGN_F
    obtain ⟨S₀, hS₀⟩ := Subgroup.isHallPiSubgroup_singleton_iff.mp hHall_p₀
    let Pi₀_p₀ : Sylow p₀ (G ⧸ N) := hi₀ ▸ P'bar i₀
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (G ⧸ N) S₀ Pi₀_p₀
    have hS₀_norm : (S₀ : Subgroup (G ⧸ N)).Normal := hS₀.symm ▸ inferInstance
    have hPi₀_eq : (Pi₀_p₀ : Subgroup (G ⧸ N)) = Subgroup.fittingSubgroup (G ⧸ N) := by
      rw [← hg, Sylow.smul_eq_of_normal, hS₀]
    have hcast : (P'bar i₀ : Subgroup (G ⧸ N)) = (Pi₀_p₀ : Subgroup (G ⧸ N)) := by
      subst hi₀; rfl
    exact hcast.trans hPi₀_eq
  have hM_eq_comap : M = (Subgroup.fittingSubgroup (G ⧸ N)).comap π_N := by
    rw [← hPi₀_bar_eq, hM]
    change N ⊔ (P' i₀ : Subgroup G) = ((P' i₀ : Subgroup G).map π_N).comap π_N
    rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_comm]
  have hM_norm : M.Normal := hM_eq_comap ▸ Subgroup.instNormalFittingSubgroup.comap π_N
  have hA_le_Pi₀ : A ≤ (P' i₀ : Subgroup G) := by
    have h1 : Subgroup.pCore (p' i₀) G ≤ (P' i₀ : Subgroup G) := pCore_le_sylow' (hp' i₀) (P' i₀)
    have hcast : A = Subgroup.pCore (p' i₀) G := by rw [hA, hi₀]
    exact hcast ▸ h1
  have hF_le_M : Subgroup.fittingSubgroup G ≤ M := by
    rw [← hF_def, hF_eq_AB, hM]
    exact sup_le (hA_le_Pi₀.trans le_sup_right) (hB_le_N.trans le_sup_left)
  refine ⟨hM_norm, hF_le_M, a₀, ha₀A, fun j b hbN ↦ ?_⟩
  have : Fact (p' j).Prime := ⟨hp' j⟩
  by_cases hnorm_bar : (P'bar j : Subgroup (G ⧸ N)).Normal
  · have : Group.IsNilpotent ↥(P'bar j : Subgroup (G ⧸ N)) := (P'bar j).isPGroup.isNilpotent
    have hle_Fbar : (P'bar j : Subgroup (G ⧸ N)) ≤ Subgroup.fittingSubgroup (G ⧸ N) :=
      Subgroup.le_fittingSubgroup_of_normal_of_isNilpotent
    have hle_M : (P' j : Subgroup G) ≤ M := by
      rw [hM_eq_comap]
      exact fun y hy ↦ hle_Fbar (Subgroup.mem_map_of_mem π_N hy)
    exact inf_le_left.trans hle_M
  · intro y ⟨hy1, hy2⟩
    rw [hM_eq_comap, Subgroup.mem_comap]
    have hπb : π_N b = 1 := (QuotientGroup.eq_one_iff b).mpr hbN
    have hπab : π_N (a₀ * b) = π_N a₀ := by rw [map_mul, hπb, mul_one]
    have hπy : π_N y ∈ (P'bar j : Subgroup (G ⧸ N)) ⊓
        (((π_N a₀) • P'bar j : Sylow (p' j) (G ⧸ N)) : Subgroup (G ⧸ N)) := by
      refine ⟨(Sylow.coe_mapSurjective (QuotientGroup.mk'_surjective N) (P' j)).symm ▸
        Subgroup.mem_map_of_mem π_N hy1, ?_⟩
      have hsmul : ((π_N a₀) • P'bar j : Sylow (p' j) (G ⧸ N)) =
          ((a₀ * b) • P' j).mapSurjective (QuotientGroup.mk'_surjective N) := by
        rw [← hπab]
        exact sylow_mapSurjective_smul_eq (QuotientGroup.mk'_surjective N) (P' j) (a₀ * b)
      rw [hsmul, Sylow.coe_mapSurjective (QuotientGroup.mk'_surjective N)]
      exact Subgroup.mem_map_of_mem π_N hy2
    rw [ha₀bar_nn ⟨j, hnorm_bar⟩, Subgroup.mem_bot] at hπy
    rw [hπy]
    exact (Subgroup.fittingSubgroup (G ⧸ N)).one_mem

private lemma metanilpotent_combine_a₀_b₀_step {G : Type*} [Group G] [Finite G]
    {p₀ : ℕ} (hp₀ : p₀.Prime)
    {ι' : Type*} {p' : ι' → ℕ} (hp'_inj : Function.Injective p') (hp' : ∀ j, (p' j).Prime)
    (P' : ∀ j, Sylow (p' j) G) {i₀ : ι'} (hi₀ : p' i₀ = p₀)
    {N A M : Subgroup G} [A.Normal]
    (hN : N = Subgroup.piCore ({p₀}ᶜ : Set ℕ) G)
    (hA : A = Subgroup.pCore p₀ G)
    (hM : M = N ⊔ (P' i₀ : Subgroup G))
    {a₀ b₀ : G} (ha₀A : a₀ ∈ A)
    (hb₀B : b₀ ∈ (Subgroup.piCore ({p₀}ᶜ : Set ℕ) (Subgroup.fittingSubgroup G)).map
      (Subgroup.fittingSubgroup G).subtype)
    (hF_le_M : Subgroup.fittingSubgroup G ≤ M)
    (hinsideM : ∀ (j : ι') (b : G), b ∈ N →
      (P' j : Subgroup G) ⊓ (((a₀ * b) • P' j : Sylow (p' j) G) : Subgroup G) ≤ M)
    (hinsideF : ∀ (j : ι') (a : G), a ∈ A →
      ((P' j : Subgroup G) ⊓ M) ⊓ (MulAut.conj (a * b₀) • ((P' j : Subgroup G) ⊓ M)) ≤
        Subgroup.fittingSubgroup G) :
    a₀ * b₀ ∈ Subgroup.fittingSubgroup G ∧ ∀ j : ι',
      (P' j : Subgroup G) ⊓ (((a₀ * b₀) • P' j : Sylow (p' j) G) : Subgroup G) =
        Subgroup.pCore (p' j) G := by
  have : Fact p₀.Prime := ⟨hp₀⟩
  have hN_norm : N.Normal := hN ▸ inferInstance
  obtain ⟨F, hF_def⟩ : ∃ F, F = Subgroup.fittingSubgroup G := ⟨_, rfl⟩
  have hF_norm : F.Normal := hF_def ▸ inferInstance
  have hF_nil : Group.IsNilpotent F := hF_def ▸ inferInstance
  let Q_G : ∀ j, Subgroup G := fun j ↦ (P' j : Subgroup G) ⊓ M
  have hB_le_N : (Subgroup.piCore ({p₀}ᶜ : Set ℕ) F).map F.subtype ≤ N := by
    have : ((Subgroup.piCore ({p₀}ᶜ : Set ℕ) F).map F.subtype).Normal :=
      ConjAct.normal_of_characteristic_of_normal
    rw [hN]
    exact Subgroup.le_piCore_of_isPiGroup ((Subgroup.isPiGroup_piCore ({p₀}ᶜ : Set ℕ) F).map _)
  have hb₀B' : b₀ ∈ (Subgroup.piCore ({p₀}ᶜ : Set ℕ) F).map F.subtype := hF_def ▸ hb₀B
  have hb₀F : b₀ ∈ F := by rcases hb₀B' with ⟨w, _, rfl⟩; exact w.2
  have ha₀F : a₀ ∈ F := hF_def ▸ (hA ▸ Subgroup.pCore_le_fittingSubgroup) ha₀A
  let x := a₀ * b₀
  have hxF : x ∈ F := F.mul_mem ha₀F hb₀F
  refine ⟨hF_def ▸ hxF, fun j ↦ le_antisymm ?_
    (le_inf (pCore_le_sylow' (hp' j) (P' j)) (pCore_le_sylow' (hp' j) (x • P' j)))⟩
  refine le_pCore_of_le_fittingSubgroup_of_isPGroup (hp' j) ?_
    (fun ⟨y, hy⟩ ↦ by
      obtain ⟨k, hk⟩ := (P' j).isPGroup ⟨y, hy.1⟩
      have hyk : y ^ p' j ^ k = 1 := Subtype.ext_iff.mp hk
      exact ⟨k, Subtype.ext hyk⟩)
  have hstep1 : (P' j : Subgroup G) ⊓ ((x • P' j : Sylow (p' j) G) : Subgroup G) =
      Q_G j ⊓ (MulAut.conj x • Q_G j) := by
    have hxM : x ∈ M := (hF_def ▸ hF_le_M) hxF
    have hsubM : (P' j : Subgroup G) ⊓ ((x • P' j : Sylow (p' j) G) : Subgroup G) ≤ M :=
      hinsideM j b₀ (hB_le_N hb₀B')
    apply le_antisymm
    · intro y ⟨hy1, hy2⟩
      have hyM : y ∈ M := hsubM ⟨hy1, hy2⟩
      refine ⟨⟨hy1, hyM⟩, ?_⟩
      rw [Sylow.coe_subgroup_smul] at hy2
      obtain ⟨z, hzP, rfl⟩ := Subgroup.mem_map.mp hy2
      have hzM : z ∈ M := by
        have hconj_z : MulAut.conj x z ∈ M := hyM
        change x * z * x⁻¹ ∈ M at hconj_z
        simpa [mul_assoc] using M.mul_mem (M.inv_mem hxM) (M.mul_mem hconj_z hxM)
      exact ⟨z, ⟨hzP, hzM⟩, rfl⟩
    · rintro y ⟨⟨hy1, _⟩, ⟨z, ⟨hzP, _⟩, rfl⟩⟩
      exact ⟨hy1, by rw [Sylow.coe_subgroup_smul]; exact ⟨z, hzP, rfl⟩⟩
  rw [hstep1, ← hF_def]
  by_cases hji₀ : j = i₀
  · subst hji₀; exact hF_def ▸ hinsideF j a₀ ha₀A
  · have hq_ne_p₀ : p' j ≠ p₀ := fun h ↦ hji₀ (hp'_inj (h.trans hi₀.symm))
    have : Fact (p' j).Prime := ⟨hp' j⟩
    let e_j := Subgroup.piCoreProdComplMulEquiv ({p' j} : Set ℕ) F
    let c_j : G := (e_j.symm ⟨b₀, hb₀F⟩).1.1.1
    let bhat_j : G := (e_j.symm ⟨b₀, hb₀F⟩).2.1.1
    have hb₀_decomp : b₀ = c_j * bhat_j :=
      (congrArg (fun u : F ↦ (u : G)) (e_j.apply_symm_apply ⟨b₀, hb₀F⟩)).symm
    have hc_j_QG : c_j ∈ Q_G j := by
      have hcj_in_core : c_j ∈ Subgroup.pCore (p' j) G :=
        map_piCore_singleton_le_pCore (hp' j) F
          (Subgroup.mem_map_of_mem F.subtype (e_j.symm ⟨b₀, hb₀F⟩).1.2)
      exact ⟨pCore_le_sylow' (hp' j) (P' j) hcj_in_core,
        (hF_def ▸ hF_le_M) (e_j.symm ⟨b₀, hb₀F⟩).1.1.2⟩
    have hbhat_j_pi : bhat_j ∈ Subgroup.piCore ({p' j}ᶜ : Set ℕ) G := by
      have : ((Subgroup.piCore ({p' j}ᶜ : Set ℕ) F).map F.subtype).Normal :=
        ConjAct.normal_of_characteristic_of_normal
      exact Subgroup.le_piCore_of_isPiGroup
        ((Subgroup.isPiGroup_piCore ({p' j}ᶜ : Set ℕ) F).map F.subtype)
        (Subgroup.mem_map_of_mem F.subtype (e_j.symm ⟨b₀, hb₀F⟩).2.2)
    have ha₀_pi : a₀ ∈ Subgroup.piCore ({p' j}ᶜ : Set ℕ) G :=
      Subgroup.le_piCore_of_isPiGroup
        ((isPiGroup_singleton_iff_isPGroup.mpr (hA ▸ Subgroup.isPGroup_pCore p₀ G)).mono
          (Set.singleton_subset_iff.mpr hq_ne_p₀.symm)) ha₀A
    have hcomm_c_bhat : Commute c_j bhat_j :=
      congrArg Subtype.val (Subgroup.commute_of_normal_of_disjoint
        (Subgroup.piCore ({p' j} : Set ℕ) F) (Subgroup.piCore ({p' j}ᶜ : Set ℕ) F)
        inferInstance inferInstance
        (Subgroup.isComplement'_piCore_piCore_compl_of_isNilpotent ({p' j} : Set ℕ) F).disjoint
        (e_j.symm ⟨b₀, hb₀F⟩).1.1 (e_j.symm ⟨b₀, hb₀F⟩).2.1
        (e_j.symm ⟨b₀, hb₀F⟩).1.2 (e_j.symm ⟨b₀, hb₀F⟩).2.2).eq
    have hbhat_in_N : bhat_j ∈ N := by
      have hcop_cb : Nat.Coprime (orderOf c_j) (orderOf bhat_j) := by
        obtain ⟨r, hr⟩ := (isPiGroup_singleton_iff_isPGroup.mp
          ((Subgroup.isPiGroup_piCore ({p' j} : Set ℕ) F).map F.subtype))
          ⟨c_j, Subgroup.mem_map_of_mem F.subtype (e_j.symm ⟨b₀, hb₀F⟩).1.2⟩
        have hdvd_c : orderOf c_j ∣ (p' j) ^ r :=
          orderOf_dvd_of_pow_eq_one (Subtype.ext_iff.mp hr)
        refine Nat.Coprime.coprime_dvd_left hdvd_c (Nat.Coprime.pow_left r ?_)
        refine (hp' j).coprime_iff_not_dvd.mpr fun hd ↦ ?_
        exact False.elim ((Subgroup.isPiGroup_piCore ({p' j}ᶜ : Set ℕ) G ⟨bhat_j, hbhat_j_pi⟩).2
          (p' j) (hp' j) ((Subgroup.orderOf_coe ⟨bhat_j, hbhat_j_pi⟩).symm ▸ hd) rfl)
      obtain ⟨r, hr⟩ := exists_pow_eq_of_commute_of_coprime hcomm_c_bhat.symm hcop_cb.symm
      rw [hcomm_c_bhat.symm.eq, ← hb₀_decomp] at hr
      rw [← hr]
      exact N.pow_mem (hB_le_N hb₀B') r
    have hcomm_a₀_bhat : Commute a₀ bhat_j :=
      (Subgroup.commute_of_normal_of_disjoint A N ‹A.Normal› hN_norm
        (IsPiGroup.disjoint_of_disjoint disjoint_compl_right
          (isPiGroup_singleton_iff_isPGroup.mpr (hA ▸ Subgroup.isPGroup_pCore p₀ G))
          (hN ▸ Subgroup.isPiGroup_piCore ({p₀}ᶜ : Set ℕ) G))
        a₀ bhat_j ha₀A hbhat_in_N).eq
    have hcop_a₀_bhat : Nat.Coprime (orderOf a₀) (orderOf bhat_j) := by
      obtain ⟨k, hk⟩ := (hA ▸ Subgroup.isPGroup_pCore p₀ G) ⟨a₀, ha₀A⟩
      have hdvd_a : orderOf a₀ ∣ p₀ ^ k := orderOf_dvd_of_pow_eq_one (Subtype.ext_iff.mp hk)
      refine Nat.Coprime.coprime_dvd_left hdvd_a (Nat.Coprime.pow_left k ?_)
      refine hp₀.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
      exact False.elim (((hN ▸ Subgroup.isPiGroup_piCore ({p₀}ᶜ : Set ℕ) G) ⟨bhat_j, hbhat_in_N⟩).2
        p₀ hp₀ ((Subgroup.orderOf_coe ⟨bhat_j, hbhat_in_N⟩).symm ▸ hdvd) rfl)
    have hdisj_QG : Subgroup.piCore ({p' j}ᶜ : Set ℕ) G ⊓ Q_G j = ⊥ :=
      disjoint_iff.mp (IsPiGroup.disjoint_of_disjoint disjoint_compl_left
        (Subgroup.isPiGroup_piCore ({p' j}ᶜ : Set ℕ) G)
        (isPiGroup_singleton_iff_isPGroup.mpr (fun ⟨y, hy⟩ ↦ by
          obtain ⟨k, hk⟩ := (P' j).isPGroup ⟨y, hy.1⟩
          have hyk : y ^ p' j ^ k = 1 := Subtype.ext_iff.mp hk
          exact ⟨k, Subtype.ext hyk⟩)))
    have hconj_cj : MulAut.conj c_j • Q_G j = Q_G j :=
      Subgroup.mem_normalizer_iff_map_conj_eq.mp (Subgroup.le_normalizer hc_j_QG)
    have hx_conj_QG : MulAut.conj x • Q_G j = MulAut.conj (a₀ * bhat_j) • Q_G j := by
      have hx_eq : x = (a₀ * bhat_j) * c_j := by
        calc x = a₀ * (c_j * bhat_j) := by rw [← hb₀_decomp]
          _ = (a₀ * bhat_j) * c_j := by rw [hcomm_c_bhat.eq, mul_assoc]
      rw [hx_eq, map_mul, mul_smul, hconj_cj]
    have hb₀_conj_QG : MulAut.conj b₀ • Q_G j = MulAut.conj bhat_j • Q_G j := by
      rw [hb₀_decomp, hcomm_c_bhat.eq, map_mul, mul_smul, hconj_cj]
    have ha₀bhat_mem : a₀ * bhat_j ∈ Subgroup.piCore ({p' j}ᶜ : Set ℕ) G :=
      (Subgroup.piCore ({p' j}ᶜ : Set ℕ) G).mul_mem ha₀_pi hbhat_j_pi
    calc Q_G j ⊓ (MulAut.conj x • Q_G j)
        = Q_G j ⊓ (MulAut.conj (a₀ * bhat_j) • Q_G j) := by rw [hx_conj_QG]
      _ = Q_G j ⊓ Subgroup.centralizer {a₀ * bhat_j} :=
            Subgroup.inf_conj_eq_inf_centralizer_of_normal_disjoint hdisj_QG ha₀bhat_mem
      _ = Q_G j ⊓ (Subgroup.centralizer {a₀} ⊓ Subgroup.centralizer {bhat_j}) := by
            rw [centralizer_mul_eq_inf_of_commute_of_coprime hcomm_a₀_bhat hcop_a₀_bhat]
      _ ≤ Q_G j ⊓ Subgroup.centralizer {bhat_j} := inf_le_inf_left _ inf_le_right
      _ = Q_G j ⊓ (MulAut.conj bhat_j • Q_G j) :=
            (Subgroup.inf_conj_eq_inf_centralizer_of_normal_disjoint hdisj_QG hbhat_j_pi).symm
      _ = Q_G j ⊓ (MulAut.conj (1 * b₀) • Q_G j) := by rw [one_mul, hb₀_conj_QG]
      _ ≤ F := hF_def ▸ hinsideF j 1 (hA ▸ (Subgroup.pCore p₀ G).one_mem)

private lemma metanilpotent_frattini_eq_bot_step
    {G : Type u} [Group G] [Finite G] (hG : Group.IsMetanilpotent G)
    (hodd : Odd (Nat.card G)) (hF_ne : Subgroup.fittingSubgroup G ≠ ⊥)
    (hΦ : frattini G = ⊥) {ι : Type v} {p : ι → ℕ}
    (hp_inj : Function.Injective p) (hp : ∀ i, (p i).Prime)
    (P : ∀ i, Sylow (p i) G)
    (ih : ∀ (H : Type u) [Group H] [Finite H],
      Group.IsMetanilpotent H → Odd (Nat.card H) → Nat.card H < Nat.card G →
      ∀ {κ : Type v} {q : κ → ℕ}, Function.Injective q → (∀ j, (q j).Prime) →
        ∀ Q : ∀ j, Sylow (q j) H,
          ∃ x ∈ Subgroup.fittingSubgroup H, ∀ j,
            (Q j : Subgroup H) ⊓ ((x • Q j : Sylow (q j) H) : Subgroup H) =
              Subgroup.pCore (q j) H) :
    ∃ x ∈ Subgroup.fittingSubgroup G, ∀ i,
      (P i : Subgroup G) ⊓ ((x • P i : Sylow (p i) G) : Subgroup G) =
        Subgroup.pCore (p i) G := by
  classical
  obtain ⟨F, hF_def⟩ : ∃ F, F = Subgroup.fittingSubgroup G := ⟨_, rfl⟩
  have hF_norm : F.Normal := hF_def ▸ inferInstance
  have hF_nil : Group.IsNilpotent F := hF_def ▸ inferInstance
  let Extra := {q : ℕ // q ∈ (Nat.card F).primeFactors ∧ q ∉ Set.range p}
  let ι' := ι ⊕ Extra
  let p' : ι' → ℕ := Sum.elim p Subtype.val
  have hp'_inj : Function.Injective p' := by
    rintro (i₁ | q₁) (i₂ | q₂) h
    · exact congrArg Sum.inl (hp_inj h)
    · exact False.elim (q₂.2.2 ⟨i₁, h⟩)
    · exact False.elim (q₁.2.2 ⟨i₂, h.symm⟩)
    · exact congrArg Sum.inr (Subtype.ext h)
  have hp' : ∀ j, (p' j).Prime := by
    rintro (i | q)
    · exact hp i
    · exact Nat.prime_of_mem_primeFactors q.2.1
  obtain ⟨P', hP'_inl⟩ : ∃ P' : ∀ j, Sylow (p' j) G, ∀ i, P' (.inl i) = P i := by
    refine ⟨fun j ↦ match j with
      | .inl i => P i
      | .inr q =>
        have : Fact q.1.Prime := ⟨Nat.prime_of_mem_primeFactors q.2.1⟩
        Classical.arbitrary (Sylow q.1 G), fun _ ↦ rfl⟩
  suffices hex_all : ∃ x ∈ F, ∀ j : ι',
      (P' j : Subgroup G) ⊓ ((x • P' j : Sylow (p' j) G) : Subgroup G) =
        Subgroup.pCore (p' j) G by
    obtain ⟨x, hxF, hx_all⟩ := hex_all
    refine ⟨x, hF_def ▸ hxF, fun i ↦ ?_⟩
    rw [← hP'_inl i]
    exact hx_all (.inl i)
  obtain ⟨p₀, hp₀_def⟩ : ∃ p₀, p₀ = (Nat.card F).minFac := ⟨_, rfl⟩
  have hF_card_gt : 1 < Nat.card F := F.one_lt_card_iff_ne_bot.mpr (hF_def ▸ hF_ne)
  have hp₀ : p₀.Prime := hp₀_def ▸ Nat.minFac_prime hF_card_gt.ne'
  have : Fact p₀.Prime := ⟨hp₀⟩
  have hp₀_dvd_F : p₀ ∣ Nat.card F := hp₀_def ▸ Nat.minFac_dvd _
  have hp₀_mem_F : p₀ ∈ (Nat.card F).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp₀, hp₀_dvd_F, Nat.card_pos.ne'⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι', p' i₀ = p₀ := by
    by_cases hr : p₀ ∈ Set.range p
    · obtain ⟨i, hi⟩ := hr; exact ⟨.inl i, hi⟩
    · exact ⟨.inr ⟨p₀, hp₀_mem_F, hr⟩, rfl⟩
  have hOp₀_ne : Subgroup.pCore p₀ G ≠ ⊥ := by
    intro hbot
    apply pCore_ne_bot_of_isNilpotent_of_dvd_card hp₀ hp₀_dvd_F
    rw [eq_bot_iff]
    intro z hz
    have hz_in : (z : G) ∈ Subgroup.pCore p₀ G := by
      have hchar : ((Subgroup.pCore p₀ F).map F.subtype).Normal :=
        ConjAct.normal_of_characteristic_of_normal
      exact Subgroup.le_pCore_of_normal_of_isPGroup
        ((Subgroup.isPGroup_pCore p₀ F).map F.subtype)
        (Subgroup.mem_map_of_mem F.subtype hz)
    have hz1 : (z : G) = 1 := Subgroup.mem_bot.mp (hbot ▸ hz_in)
    exact Subgroup.mem_bot.mpr (Subtype.ext hz1)
  by_cases hOp' : Subgroup.piCore ({p₀}ᶜ : Set ℕ) F = ⊥
  · have hF_eq : F = Subgroup.pCore p₀ G :=
      hF_def ▸ fittingSubgroup_eq_pCore_of_piCore_compl_eq_bot hp₀ (hF_def ▸ hOp')
    have hF_comm : IsMulCommutative F :=
      hF_eq ▸ isMulCommutative_pCore_of_frattini_eq_bot hΦ hp₀
    have hF_hall : F.IsHallSubgroup := hF_def ▸
      (hG.isHallPiSubgroup_fittingSubgroup_of_eq_pCore hp₀ (hF_def ▸ hF_eq)).isHallSubgroup
    have hGF : Group.IsNilpotent (G ⧸ F) := hF_def ▸
      Group.isMetanilpotent_iff_isNilpotent_quotient_fittingSubgroup.mp hG
    obtain ⟨x, hxF, hx_nn⟩ :=
      exists_fitting_smul_inf_eq_bot_of_isHallSubgroup_fittingSubgroup_of_odd hodd
        (hF_def ▸ hF_hall) (hF_def ▸ hGF) (fun j₁ j₂ h ↦ Subtype.ext (hp'_inj h))
        (fun j ↦ hp' j.1) (fun j ↦ P' j.1)
        (fun (j : {j : ι' // ¬ (P' j : Subgroup G).Normal}) ↦ j.2)
        (A := F) fun (j : {j : ι' // ¬ (P' j : Subgroup G).Normal}) ↦ by
          rw [← Subgroup.normal_mul F _, sup_comm,
            normalizer_sup_eq_top_of_isNilpotent_quotient hGF (hp' j.1) (P' j.1),
            Subgroup.coe_top]
    refine ⟨x, hxF, fun j ↦ ?_⟩
    by_cases hnorm : (P' j : Subgroup G).Normal
    · have : Fact (p' j).Prime := ⟨hp' j⟩
      have hcore_eq : (P' j : Subgroup G).normalCore = (P' j : Subgroup G) :=
        le_antisymm (P' j : Subgroup G).normalCore_le (Subgroup.normal_le_normalCore.mpr le_rfl)
      rw [Sylow.smul_eq_of_normal, inf_idem, Subgroup.pCore_eq_normalCore_sylow (P' j), hcore_eq]
    · refine le_antisymm ?_
        (le_inf (pCore_le_sylow' (hp' j) (P' j)) (pCore_le_sylow' (hp' j) (x • P' j)))
      rw [hx_nn ⟨j, hnorm⟩]; exact bot_le
  · obtain ⟨N, hN⟩ : ∃ N, N = Subgroup.piCore ({p₀}ᶜ : Set ℕ) G := ⟨_, rfl⟩
    obtain ⟨A, hA⟩ : ∃ A, A = Subgroup.pCore p₀ G := ⟨_, rfl⟩
    have hA_norm : A.Normal := hA ▸ inferInstance
    obtain ⟨M, hM⟩ : ∃ M, M = N ⊔ (P' i₀ : Subgroup G) := ⟨_, rfl⟩
    obtain ⟨hM_norm, hF_le_M, a₀, ha₀A, hinsideM⟩ :=
      metanilpotent_quotient_piCore_compl_step hG hodd hΦ hp₀ hp'_inj hp' P' hi₀ hN hA hM
    obtain ⟨B, hB⟩ : ∃ B, B = (Subgroup.piCore ({p₀}ᶜ : Set ℕ) (Subgroup.fittingSubgroup G)).map
        (Subgroup.fittingSubgroup G).subtype := ⟨_, rfl⟩
    have hB_norm : B.Normal := hB ▸ ConjAct.normal_of_characteristic_of_normal
    have hF_eq_AB : F = A ⊔ B := by
      rw [hF_def, hA, hB]; exact fittingSubgroup_eq_pCore_sup_piCore_compl hp₀
    obtain ⟨A_M, hAM_def⟩ : ∃ A_M, A_M = A.subgroupOf M := ⟨_, rfl⟩
    have hA_M_norm : A_M.Normal := hAM_def ▸ Subgroup.normal_subgroupOf
    have hA_le_M : A ≤ M := (hA ▸ Subgroup.pCore_le_fittingSubgroup).trans hF_le_M
    have hA_M_ne : A_M ≠ ⊥ := by
      intro hbot; apply hOp₀_ne; rw [eq_bot_iff, ← hA]; intro z hzA
      have hz1 : (⟨z, hA_le_M hzA⟩ : M) = 1 :=
        Subgroup.mem_bot.mp (hbot ▸ (by rw [hAM_def]; exact hzA))
      exact Subtype.ext_iff.mp hz1
    let π_A := QuotientGroup.mk' A_M
    have hMA_lt : Nat.card (M ⧸ A_M) < Nat.card G := by
      have h1 : Nat.card (M ⧸ A_M) < Nat.card M := by
        rw [← A_M.card_mul_index, A_M.index_eq_card]
        exact lt_mul_of_one_lt_left Nat.card_pos (A_M.one_lt_card_iff_ne_bot.mpr hA_M_ne)
      exact h1.trans_le (Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card M))
    have hMA_hdvd : Nat.card (M ⧸ A_M) ∣ Nat.card G :=
      Nat.dvd_trans ⟨Nat.card A_M, by rw [Subgroup.card_eq_card_quotient_mul_card_subgroup A_M]⟩
        (Subgroup.card_subgroup_dvd_card M)
    obtain ⟨F_M, hFM_def⟩ : ∃ F_M, F_M = Subgroup.fittingSubgroup M := ⟨_, rfl⟩
    have hFM_eq : F_M.map M.subtype = F :=
      hFM_def ▸ hF_def ▸ fittingSubgroup_map_of_normal_of_le hF_le_M
    obtain ⟨P₀_G, hP₀_eq⟩ : ∃ P₀_G : Sylow p₀ G, (P₀_G : Subgroup G) = (P' i₀ : Subgroup G) := by
      cases hi₀; exact ⟨P' i₀, rfl⟩
    have hFMA_eq : Subgroup.fittingSubgroup (M ⧸ A_M) = F_M.map π_A := by
      have h1 : Subgroup.fittingSubgroup (M ⧸ A.subgroupOf M) =
          (Subgroup.fittingSubgroup M).map (QuotientGroup.mk' (A.subgroupOf M)) :=
        fittingSubgroup_quotient_pCore_subgroupOf_eq hp₀
          (P₀ := P₀_G) hN hA (hM.trans (by rw [hP₀_eq]))
      cases hAM_def; exact hFM_def ▸ h1
    choose Q hQ_map using fun j ↦ exists_sylowSubgroupOfNormal (hp' j) (P' j) M
    let Qbar : ∀ j, Sylow (p' j) (M ⧸ A_M) := fun j ↦
      have : Fact (p' j).Prime := ⟨hp' j⟩
      (Q j).mapSurjective (QuotientGroup.mk'_surjective A_M)
    obtain ⟨b₀bar, hb₀bar_F, hb₀bar_eq⟩ := ih (M ⧸ A_M) ((hG.subgroup M).quotient A_M)
      (Odd.of_dvd_nat hodd hMA_hdvd) hMA_lt hp'_inj hp' Qbar
    rw [hFMA_eq] at hb₀bar_F
    obtain ⟨b₀M, hb₀M_FM, rfl⟩ := Subgroup.mem_map.mp hb₀bar_F
    have hb₀_in_F : (b₀M : G) ∈ F := hFM_eq ▸ Subgroup.mem_map_of_mem M.subtype hb₀M_FM
    have hb₀_in_AB : (b₀M : G) ∈ (A : Set G) * (B : Set G) := by
      have h1 : (b₀M : G) ∈ ((A ⊔ B : Subgroup G) : Set G) := by
        change (b₀M : G) ∈ A ⊔ B; rw [← hF_eq_AB]; exact hb₀_in_F
      rw [← Subgroup.normal_mul A B]; exact h1
    obtain ⟨a', ha'A, b₀, hb₀B, hb₀_split⟩ := Set.mem_mul.mp hb₀_in_AB
    have hb₀_in_M : b₀ ∈ M :=
      (hF_def ▸ hF_le_M) (by rw [hF_eq_AB]; exact Subgroup.mem_sup_right hb₀B)
    have ha'_in_M : a' ∈ M :=
      (hF_def ▸ hF_le_M) (by rw [hF_eq_AB]; exact Subgroup.mem_sup_left ha'A)
    have hπ_b₀ : π_A b₀M = π_A ⟨b₀, hb₀_in_M⟩ := by
      have hb₀M_eq : b₀M = ⟨a', ha'_in_M⟩ * ⟨b₀, hb₀_in_M⟩ := Subtype.ext hb₀_split.symm
      have ha'_ker : π_A ⟨a', ha'_in_M⟩ = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (by rw [hAM_def]; exact ha'A)
      rw [hb₀M_eq, map_mul, ha'_ker, one_mul]
    have hinsideF : ∀ (j : ι') (a : G), a ∈ A →
        ((P' j : Subgroup G) ⊓ M) ⊓ (MulAut.conj (a * b₀) • ((P' j : Subgroup G) ⊓ M)) ≤
          Subgroup.fittingSubgroup G := by
      intro j a haA
      have : Fact (p' j).Prime := ⟨hp' j⟩
      have haM : a ∈ M := (hF_def ▸ hF_le_M) (by rw [hF_eq_AB]; exact Subgroup.mem_sup_left haA)
      let ab_M : M := ⟨a, haM⟩ * ⟨b₀, hb₀_in_M⟩
      have hπ_ab₀ : π_A ab_M = π_A b₀M := by
        have ha_ker : π_A ⟨a, haM⟩ = 1 :=
          (QuotientGroup.eq_one_iff _).mpr (by rw [hAM_def]; exact haA)
        rw [map_mul, ha_ker, one_mul, hπ_b₀]
      intro y ⟨hy1, hy2⟩
      rw [← hQ_map j] at hy1 hy2
      obtain ⟨u₁, hu₁Q, hu₁_eq⟩ := Subgroup.mem_map.mp hy1
      obtain ⟨z, hz_map, hz_eq⟩ := Subgroup.mem_map.mp hy2
      obtain ⟨u₂, hu₂Q, hu₂_eq⟩ := Subgroup.mem_map.mp hz_map
      have hu₂_in : u₁ ∈ MulAut.conj ab_M • (Q j : Subgroup M) := by
        refine ⟨u₂, hu₂Q, Subtype.ext ?_⟩
        change (a * b₀) * M.subtype u₂ * (a * b₀)⁻¹ = M.subtype u₁
        rw [hu₂_eq]; exact hz_eq.trans hu₁_eq.symm
      have hπu : π_A u₁ ∈ (Qbar j : Subgroup (M ⧸ A_M)) ⊓
          (((π_A b₀M) • Qbar j : Sylow (p' j) (M ⧸ A_M)) : Subgroup (M ⧸ A_M)) := by
        refine ⟨(Sylow.coe_mapSurjective (QuotientGroup.mk'_surjective A_M) (Q j)).symm ▸
          Subgroup.mem_map_of_mem π_A hu₁Q, ?_⟩
        have hsmul : ((π_A b₀M) • Qbar j : Sylow (p' j) (M ⧸ A_M)) =
            (ab_M • Q j).mapSurjective (QuotientGroup.mk'_surjective A_M) := by
          rw [← hπ_ab₀]
          exact sylow_mapSurjective_smul_eq (QuotientGroup.mk'_surjective A_M) (Q j) ab_M
        rw [hsmul, Sylow.coe_mapSurjective (QuotientGroup.mk'_surjective A_M)]
        exact Subgroup.mem_map_of_mem π_A hu₂_in
      rw [hb₀bar_eq j] at hπu
      have hπu_F : π_A u₁ ∈ F_M.map π_A := by
        rw [← hFMA_eq]; exact Subgroup.pCore_le_fittingSubgroup hπu
      obtain ⟨w, hwFM, hwu⟩ := Subgroup.mem_map.mp hπu_F
      have hdiff : w⁻¹ * u₁ ∈ A_M := QuotientGroup.eq.mp hwu
      have hAM_nil : Group.IsNilpotent A_M := by
        rw [hAM_def]
        exact (Group.isNilpotent_congr (Subgroup.subgroupOfEquivOfLe hA_le_M).symm).mp
          (hA ▸ (Subgroup.isPGroup_pCore p₀ G).isNilpotent)
      have ha_FM : w⁻¹ * u₁ ∈ F_M := hFM_def ▸
        (@Subgroup.le_fittingSubgroup_of_normal_of_isNilpotent _ _ A_M hA_M_norm hAM_nil) hdiff
      have hu₁_FM : u₁ ∈ F_M := by simpa using F_M.mul_mem hwFM ha_FM
      rw [← hu₁_eq]
      exact hF_def ▸ (hFM_eq ▸ Subgroup.mem_map_of_mem M.subtype hu₁_FM)
    obtain ⟨hxF, hall⟩ := metanilpotent_combine_a₀_b₀_step hp₀ hp'_inj hp' P' hi₀ hN hA hM
      ha₀A (hB ▸ hb₀B) hF_le_M hinsideM hinsideF
    exact ⟨a₀ * b₀, hF_def ▸ hxF, hall⟩

end MainTheoremHelpers

/-! ### 4. Theorem 1.5 (`\label{thMetaNilp}`) and synchronization corollaries -/

section MainTheorem

universe u v

/-- **Simultaneous Core-Synchronization for Odd-Order Metanilpotent Groups (`\label{thMetaNilp}`,
Theorem 1.5)**:
Let $G$ be a finite metanilpotent group of odd order and let $(P_i)_{i \in \iota}$ be Sylow
$p_i$-subgroups for pairwise distinct primes $p_i$. Then there exists $x \in F(G)$ such that
$P_i \cap (x \cdot P_i) = O_{p_i}(G)$ for all $i \in \iota$. -/
theorem Group.IsMetanilpotent.exists_mem_fittingSubgroup_smul_inf_eq_pCore_of_odd
    {G : Type u} [Group G] [Finite G] (hG : Group.IsMetanilpotent G)
    (hodd : Odd (Nat.card G)) {ι : Type v} {p : ι → ℕ}
    (hp_inj : Function.Injective p) (hp : ∀ i, (p i).Prime)
    (P : ∀ i, Sylow (p i) G) :
    ∃ x ∈ Subgroup.fittingSubgroup G, ∀ i,
      (P i : Subgroup G) ⊓ ((x • P i : Sylow (p i) G) : Subgroup G) =
        Subgroup.pCore (p i) G := by
  suffices key : ∀ (n : ℕ) (H : Type u) [Group H] [Finite H],
      Group.IsMetanilpotent H → Odd (Nat.card H) → Nat.card H = n →
      ∀ {κ : Type v} {q : κ → ℕ}, Function.Injective q → (∀ j, (q j).Prime) →
        ∀ Q : ∀ j, Sylow (q j) H, ∃ x ∈ Subgroup.fittingSubgroup H, ∀ j,
          (Q j : Subgroup H) ⊓ ((x • Q j : Sylow (q j) H) : Subgroup H) =
            Subgroup.pCore (q j) H from
    key (Nat.card G) G hG hodd rfl hp_inj hp P
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ hG hodd hcard ι p hp_inj hp P
    by_cases hnt : Nontrivial G
    · have hG_solv : Group.IsSolvable G := hG.isSolvable
      have hF_ne : Subgroup.fittingSubgroup G ≠ ⊥ := Subgroup.fittingSubgroup_ne_bot_of_isSolvable
      by_cases hΦ_ne : frattini G ≠ ⊥
      · let Φ := frattini G
        have hlt : Nat.card (G ⧸ Φ) < n := by
          rw [← hcard, ← Φ.card_mul_index, Φ.index_eq_card]
          exact lt_mul_of_one_lt_left Nat.card_pos (Φ.one_lt_card_iff_ne_bot.mpr hΦ_ne)
        have hdvd : Nat.card (G ⧸ Φ) ∣ Nat.card G :=
          ⟨Nat.card Φ, by rw [Subgroup.card_eq_card_quotient_mul_card_subgroup Φ]⟩
        have : ∀ i, Fact (p i).Prime := fun i ↦ ⟨hp i⟩
        obtain ⟨xbar, hxbar_F, hxbar_eq⟩ := ih (Nat.card (G ⧸ Φ)) hlt (G ⧸ Φ)
          (hG.quotient Φ) (Odd.of_dvd_nat hodd hdvd) rfl hp_inj hp
          fun i ↦ (P i).mapSurjective (QuotientGroup.mk'_surjective Φ)
        exact metanilpotent_frattini_step hp P hxbar_F hxbar_eq
      · push Not at hΦ_ne
        exact metanilpotent_frattini_eq_bot_step hG hodd hF_ne hΦ_ne hp_inj hp P
          fun H _ _ hH hoddH hltH {_} {_} hq_inj hq Q ↦
            ih (Nat.card H) (hcard ▸ hltH) H hH hoddH rfl hq_inj hq Q
    · rw [not_nontrivial_iff_subsingleton] at hnt
      exact ⟨1, (Subgroup.fittingSubgroup G).one_mem, fun i ↦ Subsingleton.elim _ _⟩

/-- Every finite metanilpotent group $G$ of odd order satisfies
`Group.CoreSylowSynchronizationFor G`. -/
theorem Group.IsMetanilpotent.coreSylowSynchronizationFor_of_odd
    {G : Type*} [Group G] [Finite G] (hG : Group.IsMetanilpotent G)
    (hodd : Odd (Nat.card G)) : Group.CoreSylowSynchronizationFor G := by
  intro _ _ _ hp_inj hp P
  obtain ⟨x, _, hx⟩ :=
    Group.IsMetanilpotent.exists_mem_fittingSubgroup_smul_inf_eq_pCore_of_odd hG hodd hp_inj hp P
  exact ⟨x, hx⟩

/-- Every finite metanilpotent group $G$ of odd order satisfies
`Group.SylowSynchronizationFor G`. -/
theorem Group.IsMetanilpotent.sylowSynchronizationFor_of_odd
    {G : Type*} [Group G] [Finite G] (hG : Group.IsMetanilpotent G)
    (hodd : Odd (Nat.card G)) : Group.SylowSynchronizationFor G := by
  intro _ _ p hp_inj hp P
  obtain ⟨x, _, hx⟩ :=
    Group.IsMetanilpotent.exists_mem_fittingSubgroup_smul_inf_eq_pCore_of_odd hG hodd hp_inj hp P
  have : Group.IsSolvable G := hG.isSolvable
  have hcore := Group.hasSylowCoreIntersection_of_isSolvable_odd hodd
  exact ⟨x, fun i ↦ by
    rw [Sylow.goodElements_eq_of_hasSylowCoreIntersectionAt (hp i) (hcore (p i) (hp i)),
      Set.mem_ofPred_eq]
    exact hx i⟩

end MainTheorem

end Papers.arxiv_2505_21222
