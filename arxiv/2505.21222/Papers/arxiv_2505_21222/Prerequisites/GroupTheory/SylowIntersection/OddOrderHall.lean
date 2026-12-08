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

public import PaperLib.GroupTheory.SylowIntersection.OddRegularOrbit

import PaperLib.GroupTheory.Finite.Carter
import PaperLib.GroupTheory.Finite.Hall.Solvable
import PaperLib.GroupTheory.FiniteSimpleGroup.OddOrder
import PaperLib.GroupTheory.Finite.Gaschutz.FrattiniSplitting
import PaperLib.GroupTheory.PGroup.Frattini
import PaperLib.Meta.Megatheorem

/-!
# Bialostocki, Itô, and Mann Theorems for Odd-Order Solvable and Odd-Order Groups

Proofs (under standard Lean axioms) of Bialostocki's nilpotent Hall intersection theorem, Itô's
Sylow
core-intersection theorem, and Mann's nilpotent injector and Fitting-intersection theorems for
finite solvable groups of odd order (with Mann's injector structure and conjugacy theorems
established at full finite solvable generality without parity assumptions), a under standard Lean
axioms
`[Nontrivial]` nonabelian odd-order witness on $C_7 \rtimes C_3$ of order $21$, and
`@[megatheorem_corollary]` unconditional odd-order corollaries via the Feit–Thompson Odd Order
Theorem (including the implication from `Group.CoreSylowSynchronizationConjecture` to
`Group.OddOrderNilpotentFittingConjecture`).

## Main declarations

- `Subgroup.IsHallPiSubgroup.exists_conj_inf_eq_piCore_of_isSolvable_odd`,
  `Subgroup.IsHallSubgroup.exists_conj_inf_eq_normalCore_of_isSolvable_odd`: Bialostocki's theorem
  for finite solvable groups of odd order.
- `Group.hasSylowCoreIntersectionAt_of_isSolvable_odd`,
  `Group.hasSylowCoreIntersection_of_isSolvable_odd`: Itô's theorem for finite solvable groups of
  odd order.
- `Subgroup.fittingComplCentralizer`, `Subgroup.fittingComplCentralizer_def`,
  `Subgroup.mem_fittingComplCentralizer_iff`, `MulEquiv.map_fittingComplCentralizer`,
  `Subgroup.instCharacteristicFittingComplCentralizer`,
  `Subgroup.instNormalFittingComplCentralizer`,
  `Subgroup.pCore_le_fittingComplCentralizer`, `Subgroup.map_pCore_fittingComplCentralizer_eq`,
  `Subgroup.fittingComplCentralizer_le_normalizer_sylow_of_ne`,
  `Subgroup.commutator_sylow_fittingComplCentralizer_eq_bot_of_ne`,
  `Subgroup.isMaximalNilpotent_biSup_sylow_fittingComplCentralizer`,
  `Subgroup.isMaximalNilpotent_and_fittingSubgroup_le_iff`,
  `Subgroup.IsMaximalNilpotent.exists_conj_eq_of_fittingSubgroup_le`,
  `Subgroup.exists_conj_inf_eq_fittingSubgroup_of_isSolvable_odd`: Mann's $p'$-Fitting centralizers
  $C_p = C_G(O_{p'}(F(G)))$, Sylow commuting/normalizing properties, injector characterization and
  conjugacy in finite solvable groups, and Mann's intersection theorem for solvable odd-order
  groups.
- `Group.F7SemidirectC3`, `Group.odd_natCard_and_hasSylowCoreIntersection_f7SemidirectC3`,
  `Subgroup.bialostocki_witness_f7SemidirectC3`: under standard Lean axioms `[Nontrivial]`
  nonabelian solvable
  witness of odd order $21$.
- `@[megatheorem_corollary]` unconditional odd-order theorems:
  `Subgroup.IsHallPiSubgroup.exists_conj_inf_eq_piCore_of_odd`,
  `Subgroup.IsHallSubgroup.exists_conj_inf_eq_normalCore_of_odd`,
  `Group.hasSylowCoreIntersectionAt_of_odd`, `Group.hasSylowCoreIntersection_of_odd`,
  `Subgroup.exists_conj_inf_eq_fittingSubgroup_of_odd`,
  `Group.oddOrderNilpotentFittingConjecture_of_coreSylowSynchronizationConjecture`,
  `Group.oddOrderNilpotentFittingConjecture_of_sylowSynchronizationConjecture`.
-/

@[expose] public section

open scoped Pointwise commutatorElement

universe u

/-! ### 1. Bialostocki's and Itô's theorems for finite solvable groups of odd order -/

section BialostockiAndItoSolvable

private lemma piCore_singleton_eq_pCore {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) :
    Subgroup.piCore ({p} : Set ℕ) G = Subgroup.pCore p G := by
  have : Fact p.Prime := ⟨hp⟩
  apply le_antisymm
  · rw [Subgroup.le_pCore_iff_of_normal, ← isPiGroup_singleton_iff_isPGroup]
    exact Subgroup.isPiGroup_piCore {p} G
  · rw [Subgroup.le_piCore_iff_of_normal, isPiGroup_singleton_iff_isPGroup]
    exact Subgroup.isPGroup_pCore p G

private lemma isMulCommutative_sup_of_commute {G : Type*} [Group G] {A B : Subgroup G}
    [IsMulCommutative A] [IsMulCommutative B] (hcomm : ∀ a ∈ A, ∀ b ∈ B, Commute a b) :
    IsMulCommutative ↥(A ⊔ B) := by
  have ha_cent : A ⊔ B ≤ Subgroup.centralizer (A : Set G) :=
    sup_le (fun x hx y hy ↦ congrArg Subtype.val (mul_comm' (⟨y, hy⟩ : A) ⟨x, hx⟩))
      fun x hx y hy ↦ (hcomm y hy x hx).eq
  have hb_cent : A ⊔ B ≤ Subgroup.centralizer (B : Set G) :=
    sup_le (fun x hx y hy ↦ (hcomm x hx y hy).symm.eq)
      fun x hx y hy ↦ congrArg Subtype.val (mul_comm' (⟨y, hy⟩ : B) ⟨x, hx⟩)
  have hsup_cent : A ⊔ B ≤ Subgroup.centralizer ((A ⊔ B : Subgroup G) : Set G) :=
    sup_le (fun x hx _ hy ↦ (ha_cent hy x hx).symm) fun x hx _ hy ↦ (hb_cent hy x hx).symm
  exact ⟨⟨fun u v ↦ Subtype.ext (hsup_cent v.2 u.1 u.2)⟩⟩

private lemma isMulCommutative_biSup_of_normal_disjoint {G ι : Type*} [Group G] (s : Finset ι)
    (N : ι → Subgroup G) (hnorm : ∀ i ∈ s, (N i).Normal)
    (hcomm : ∀ i ∈ s, IsMulCommutative ↥(N i))
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (N i) (N j)) :
    IsMulCommutative ↥(⨆ i ∈ s, N i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show (⨆ i ∈ (∅ : Finset ι), N i) = ⊥ by simp]
    infer_instance
  | insert a s has ih =>
    rw [Finset.iSup_insert]
    have ha_norm : (N a).Normal := hnorm a (Finset.mem_insert_self a s)
    have ha_comm : IsMulCommutative ↥(N a) := hcomm a (Finset.mem_insert_self a s)
    have hs_comm : IsMulCommutative ↥(⨆ i ∈ s, N i) :=
      ih (fun i hi ↦ hnorm i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hcomm i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj hij ↦ hdisj i (Finset.mem_insert_of_mem hi) j
          (Finset.mem_insert_of_mem hj) hij)
    refine isMulCommutative_sup_of_commute fun x hx y hy ↦ ?_
    have hle_cent : (⨆ i ∈ s, N i) ≤ Subgroup.centralizer (N a : Set G) :=
      iSup₂_le fun i hi z hz w hw ↦ by
        have hia : i ≠ a := fun h ↦ has (h ▸ hi)
        exact (Subgroup.commute_of_normal_of_disjoint (N a) (N i) ha_norm
          (hnorm i (Finset.mem_insert_of_mem hi))
          (hdisj a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi) hia.symm)
          w z hw hz).eq
    exact (commute_iff_eq x y).mpr (hle_cent hy x hx)

private lemma map_conj_quotient {G : Type*} [Group G] {N : Subgroup G} [N.Normal]
    (H : Subgroup G) (x : G) :
    (MulAut.conj x • H).map (QuotientGroup.mk' N) =
      MulAut.conj (QuotientGroup.mk' N x) • H.map (QuotientGroup.mk' N) := by
  change (H.map (MulAut.conj x).toMonoidHom).map (QuotientGroup.mk' N) =
    (H.map (QuotientGroup.mk' N)).map (MulAut.conj (QuotientGroup.mk' N x)).toMonoidHom
  rw [Subgroup.map_map, Subgroup.map_map]
  exact congrArg (Subgroup.map · H) (by ext g; simp [MulAut.conj_apply])

/-- **Bialostocki's theorem (solvable odd-order case)**: if $G$ is a finite solvable group of odd
order and $H \le G$ is a nilpotent Hall $\pi$-subgroup of $G$, then there exists $x \in G$ such
that $H \cap (x H x^{-1}) = O_\pi(G)$. -/
theorem Subgroup.IsHallPiSubgroup.exists_conj_inf_eq_piCore_of_isSolvable_odd
    {G : Type u} [Group G] [Finite G] [Group.IsSolvable G] (hodd : Odd (Nat.card G))
    {π : Set ℕ} {H : Subgroup G} [Group.IsNilpotent H] (hH : H.IsHallPiSubgroup π) :
    ∃ x : G, H ⊓ MulAut.conj x • H = Subgroup.piCore π G := by
  suffices key : ∀ (n : ℕ) (K : Type u) [Group K] [Finite K] [Group.IsSolvable K],
      Nat.card K = n → Odd (Nat.card K) →
      ∀ {L : Subgroup K} [Group.IsNilpotent L], L.IsHallPiSubgroup π →
        ∃ x : K, L ⊓ MulAut.conj x • L = Subgroup.piCore π K from
    key (Nat.card G) G rfl hodd hH
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro K _ _ _ hcard hoddK L _ hL
    have hO_le_L : Subgroup.piCore π K ≤ L := hL.normalCore_eq_piCore ▸ L.normalCore_le
    have hO_le_inf : ∀ x : K, Subgroup.piCore π K ≤ L ⊓ MulAut.conj x • L := fun x ↦
      le_inf hO_le_L
        ((Subgroup.Normal.conj_smul_eq_self x (Subgroup.piCore π K)).symm ▸
          Subgroup.map_mono hO_le_L)
    by_cases hO_ne : Subgroup.piCore π K ≠ ⊥
    · let O := Subgroup.piCore π K
      let q := QuotientGroup.mk' O
      have hlt : Nat.card (K ⧸ O) < n := by
        rw [← hcard, ← O.card_mul_index, O.index_eq_card]
        exact lt_mul_of_one_lt_left Nat.card_pos (O.one_lt_card_iff_ne_bot.mpr hO_ne)
      have hdvd : Nat.card (K ⧸ O) ∣ Nat.card K :=
        ⟨Nat.card O, by rw [Subgroup.card_eq_card_quotient_mul_card_subgroup O]⟩
      let Lbar := L.map q
      have : Group.IsNilpotent Lbar :=
        Group.nilpotent_of_surjective
          ((q.comp L.subtype).codRestrict Lbar fun x ↦ ⟨x.1, x.2, rfl⟩)
          fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩
      obtain ⟨xbar, hxbar⟩ := ih (Nat.card (K ⧸ O)) hlt (K ⧸ O) rfl
        (Odd.of_dvd_nat hoddK hdvd) (hL.map_quotient O)
      rw [Subgroup.piCore_quotient_piCore_eq_bot] at hxbar
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective O xbar
      refine ⟨x, le_antisymm (fun y ⟨hy1, hy2⟩ ↦ ?_) (hO_le_inf x)⟩
      have hqy : q y ∈ Lbar ⊓ MulAut.conj (q x) • Lbar :=
        ⟨Subgroup.mem_map_of_mem q hy1,
          map_conj_quotient (N := O) L x ▸ Subgroup.mem_map_of_mem q hy2⟩
      have hqy1 : q y = 1 := Subgroup.mem_bot.mp (hxbar ▸ hqy)
      have hy_ker : y ∈ q.ker := MonoidHom.mem_ker.mpr hqy1
      rwa [QuotientGroup.ker_mk' O] at hy_ker
    · push Not at hO_ne
      let F := Subgroup.fittingSubgroup K
      have hF_pic : IsPiGroup πᶜ F := by
        let KF : Subgroup K := (Subgroup.piCore π F).map F.subtype
        have : KF.Normal := ConjAct.normal_of_characteristic_of_normal
        have hKF_bot : KF = ⊥ :=
          le_bot_iff.mp (hO_ne ▸ Subgroup.le_piCore_of_isPiGroup
            ((Subgroup.isPiGroup_piCore π F).map F.subtype))
        rw [isPiGroup_iff_prime_dvd_card]
        intro r hr hdvd hrπ
        have : Fact r.Prime := ⟨hr⟩
        obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := F) r hdvd
        have hz_mem : z ∈ Subgroup.piCore π F :=
          Subgroup.mem_piCore_iff_isPiGroup_zpowers_of_isNilpotent.mpr <|
            (isPiGroup_singleton_iff_isPGroup.mpr
              (IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hz, pow_one]))).mono
              (Set.singleton_subset_iff.mpr hrπ)
        have hz1 : z = 1 := Subtype.ext
          (Subgroup.mem_bot.mp (hKF_bot ▸ Subgroup.mem_map_of_mem _ hz_mem))
        exact hr.ne_one (hz.symm.trans (by rw [hz1, orderOf_one]))
      have hFL_bot : F ⊓ L = ⊥ :=
        disjoint_iff.mp (IsPiGroup.disjoint_of_disjoint disjoint_compl_left hF_pic hL.isPiGroup)
      by_cases hΦ_ne : frattini K ≠ ⊥
      · let Φ := frattini K
        let q := QuotientGroup.mk' Φ
        have hΦL_bot : Φ ⊓ L = ⊥ :=
          le_bot_iff.mp ((inf_le_inf_right L Subgroup.frattini_le_fittingSubgroup).trans hFL_bot.le)
        have hlt : Nat.card (K ⧸ Φ) < n := by
          rw [← hcard, ← Φ.card_mul_index, Φ.index_eq_card]
          exact lt_mul_of_one_lt_left Nat.card_pos (Φ.one_lt_card_iff_ne_bot.mpr hΦ_ne)
        have hdvd : Nat.card (K ⧸ Φ) ∣ Nat.card K :=
          ⟨Nat.card Φ, by rw [Subgroup.card_eq_card_quotient_mul_card_subgroup Φ]⟩
        let Lbar := L.map q
        have : Group.IsNilpotent Lbar :=
          Group.nilpotent_of_surjective
            ((q.comp L.subtype).codRestrict Lbar fun x ↦ ⟨x.1, x.2, rfl⟩)
            fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩
        have hLbar : Lbar.IsHallPiSubgroup π := hL.map_quotient Φ
        have hObar_bot : Subgroup.piCore π (K ⧸ Φ) = ⊥ := by
          have hle_Lbar : Subgroup.piCore π (K ⧸ Φ) ≤ Lbar :=
            hLbar.normalCore_eq_piCore ▸ Lbar.normalCore_le
          have : Group.IsNilpotent ↥(Subgroup.piCore π (K ⧸ Φ)) :=
            (Group.isNilpotent_congr (Subgroup.subgroupOfEquivOfLe hle_Lbar)).mp
              (Subgroup.isNilpotent _)
          have hle_Fbar : Subgroup.piCore π (K ⧸ Φ) ≤ Subgroup.fittingSubgroup (K ⧸ Φ) :=
            Subgroup.le_fittingSubgroup_of_normal_of_isNilpotent
          rw [Subgroup.fittingSubgroup_quotient_frattini] at hle_Fbar
          have hpic_Obar : IsPiGroup πᶜ ↥(Subgroup.piCore π (K ⧸ Φ)) :=
            (hF_pic.map q).to_le hle_Fbar
          have : Subsingleton ↥(Subgroup.piCore π (K ⧸ Φ)) :=
            IsPiGroup.subsingleton_of_disjoint disjoint_compl_right
              (Subgroup.isPiGroup_piCore π _) hpic_Obar
          exact Subgroup.eq_bot_of_subsingleton _
        obtain ⟨xbar, hxbar⟩ := ih (Nat.card (K ⧸ Φ)) hlt (K ⧸ Φ) rfl
          (Odd.of_dvd_nat hoddK hdvd) hLbar
        rw [hObar_bot] at hxbar
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective Φ xbar
        rw [hO_ne]
        refine ⟨x, eq_bot_iff.mpr fun y ⟨hy1, hy2⟩ ↦ ?_⟩
        have hqy : q y ∈ Lbar ⊓ MulAut.conj (q x) • Lbar :=
          ⟨Subgroup.mem_map_of_mem q hy1,
            map_conj_quotient (N := Φ) L x ▸ Subgroup.mem_map_of_mem q hy2⟩
        have hqy1 : q y = 1 := Subgroup.mem_bot.mp (hxbar ▸ hqy)
        have hyΦ : y ∈ Φ := by
          have hy_ker : y ∈ q.ker := MonoidHom.mem_ker.mpr hqy1
          rwa [QuotientGroup.ker_mk' Φ] at hy_ker
        exact hΦL_bot ▸ ⟨hyΦ, hy1⟩
      · push Not at hΦ_ne
        classical
        let S : Finset ℕ := (Nat.card K).primeFactors.filter (· ∉ π)
        have hF_eq : F = ⨆ q ∈ S, Subgroup.pCore q K := by
          rw [show F = Subgroup.fittingSubgroup K from rfl, Subgroup.fittingSubgroup_eq_iSup_pCore]
          apply le_antisymm
          · refine iSup₂_le fun q hq_mem ↦ ?_
            have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
            have : Fact q.Prime := ⟨hq⟩
            by_cases hqπ : q ∈ π
            · have hbot : Subgroup.pCore q K = ⊥ :=
                le_bot_iff.mp (hO_ne ▸ Subgroup.le_piCore_of_isPiGroup
                  ((isPiGroup_singleton_iff_isPGroup.mpr (Subgroup.isPGroup_pCore q K)).mono
                    (Set.singleton_subset_iff.mpr hqπ)))
              rw [hbot]; exact bot_le
            · exact le_biSup (Subgroup.pCore · K) (Finset.mem_filter.mpr ⟨hq_mem, hqπ⟩)
          · exact iSup₂_le fun q hqS ↦ le_biSup (Subgroup.pCore · K) (Finset.mem_filter.mp hqS).1
        have hpCore_elem : ∀ {q : ℕ}, q ∈ S →
            q.Prime ∧ q ≠ 2 ∧ (Nat.card L).Coprime q ∧
            IsMulCommutative ↥(Subgroup.pCore q K) ∧
            ∀ x ∈ Subgroup.pCore q K, x ^ q = 1 := by
          intro q hqS
          obtain ⟨hq_pf, hq_nπ⟩ := Finset.mem_filter.mp hqS
          have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
          have : Fact q.Prime := ⟨hq⟩
          have hdvd_K : q ∣ Nat.card K := Nat.dvd_of_mem_primeFactors hq_pf
          have hq2 : q ≠ 2 := by
            rintro rfl
            exact (Nat.not_even_iff_odd.mpr hoddK) (even_iff_two_dvd.mpr hdvd_K)
          have hcop_Lq : (Nat.card L).Coprime q :=
            (hq.coprime_iff_not_dvd.mpr fun hd ↦
              hq_nπ ((isPiGroup_iff_prime_dvd_card.mp hL.isPiGroup) q hq hd)).symm
          have hfrat_q : frattini ↥(Subgroup.pCore q K) = ⊥ := by
            have hm := PaperLib.Subgroup.map_frattini_le_frattini_of_normal (Subgroup.pCore q K)
            rw [hΦ_ne, le_bot_iff, Subgroup.map_eq_bot_iff, Subgroup.ker_subtype] at hm
            exact le_bot_iff.mp hm
          obtain ⟨hcomm_q, hexp_q⟩ :=
            (Subgroup.isPGroup_pCore q K).frattini_eq_bot_iff.mp hfrat_q
          exact ⟨hq, hq2, hcop_Lq, hcomm_q,
            fun x hx ↦ congrArg Subtype.val (hexp_q ⟨x, hx⟩)⟩
        have hex_vq : ∀ q : S, ∃ v ∈ Subgroup.pCore q.1 K,
            L ⊓ Subgroup.centralizer {v} =
              L ⊓ Subgroup.centralizer (Subgroup.pCore q.1 K : Set K) :=
          fun ⟨q, hqS⟩ ↦ by
            obtain ⟨hq, hq2, hcop_Lq, hcomm_q, hexp_q⟩ := hpCore_elem hqS
            exact Subgroup.exists_inf_centralizer_singleton_eq_inf_centralizer_of_odd_isNilpotent
              hq hq2 hexp_q (Odd.of_dvd_nat hoddK L.card_subgroup_dvd_card) hcop_Lq
        have hF_comm : IsMulCommutative ↥F := by
          have hcomm_sup : IsMulCommutative ↥(⨆ q ∈ S, Subgroup.pCore q K) :=
            isMulCommutative_biSup_of_normal_disjoint S (Subgroup.pCore · K)
              (fun _ _ ↦ inferInstance) (fun _ hqS ↦ (hpCore_elem hqS).2.2.2.1)
              (fun q₁ hq₁ q₂ hq₂ hne ↦ by
                have h1 := (hpCore_elem hq₁).1; have h2 := (hpCore_elem hq₂).1
                have : Fact q₁.Prime := ⟨h1⟩; have : Fact q₂.Prime := ⟨h2⟩
                exact IsPiGroup.disjoint_of_disjoint
                  (Set.disjoint_singleton.mpr hne)
                  (isPiGroup_singleton_iff_isPGroup.mpr (Subgroup.isPGroup_pCore q₁ K))
                  (isPiGroup_singleton_iff_isPGroup.mpr (Subgroup.isPGroup_pCore q₂ K)))
          exact hF_eq ▸ hcomm_sup
        let _ : CommGroup ↥F := { Subgroup.toGroup F with mul_comm := mul_comm' }
        let vqF : S → ↥F := fun q ↦ ⟨(hex_vq q).choose, by
          have : Fact q.1.Prime := ⟨(hpCore_elem q.2).1⟩
          exact Subgroup.pCore_le_fittingSubgroup (hex_vq q).choose_spec.1⟩
        let vF : ↥F := ∏ q : S, vqF q
        let v : K := vF.1
        have hL_cent_v : L ⊓ Subgroup.centralizer {v} = ⊥ := by
          rw [eq_bot_iff]
          rintro g ⟨hgL, hgCv⟩
          have hconj_vF : MulAut.conjNormal g vF = vF := by
            ext; change g * v * g⁻¹ = v
            rw [← Subgroup.mem_centralizer_iff.mp hgCv v rfl, mul_inv_cancel_right]
          let zq : S → ↥F := fun q ↦ MulAut.conjNormal g (vqF q) * (vqF q)⁻¹
          have hprod_zq : ∏ q : S, zq q = 1 := by
            simp only [zq, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
            rw [← map_prod (MulAut.conjNormal g : ↥F ≃* ↥F), hconj_vF, mul_inv_cancel]
          have hzq_one : ∀ q₀ : S, zq q₀ = 1 := fun q₀ ↦ by
            have hinv_eq : (zq q₀)⁻¹ = ∏ q ∈ Finset.univ.erase q₀, zq q := by
              have h1 := Finset.mul_prod_erase Finset.univ zq (Finset.mem_univ q₀)
              rw [hprod_zq] at h1
              exact inv_eq_of_mul_eq_one_right h1
            have hzq_mem : ∀ q : S, (zq q : K) ∈ Subgroup.pCore q.1 K := fun q ↦ by
              change (g * (vqF q : K) * g⁻¹) * (vqF q : K)⁻¹ ∈ Subgroup.pCore q.1 K
              exact (Subgroup.pCore q.1 K).mul_mem
                ((Subgroup.instNormalPCore q.1).conj_mem _ (hex_vq q).choose_spec.1 g)
                ((Subgroup.pCore q.1 K).inv_mem (hex_vq q).choose_spec.1)
            have hlhs_p : (((zq q₀)⁻¹ : ↥F) : K) ∈ Subgroup.pCore q₀.1 K :=
              (Subgroup.pCore q₀.1 K).inv_mem (hzq_mem q₀)
            have hrhs_pc : (((zq q₀)⁻¹ : ↥F) : K) ∈ Subgroup.piCore ({q₀.1}ᶜ : Set ℕ) K := by
              have hmem_prod : ∀ s : Finset S, q₀ ∉ s →
                  ((∏ q ∈ s, zq q : ↥F) : K) ∈ Subgroup.piCore ({q₀.1}ᶜ : Set ℕ) K := by
                intro s
                induction s using Finset.induction_on with
                | empty => intro _; simp
                | insert q s hqs ih =>
                  intro hq₀_not
                  rw [Finset.prod_insert hqs, Subgroup.coe_mul]
                  have hne_q : q.1 ≠ q₀.1 :=
                    Subtype.coe_ne_coe.mpr fun h ↦ hq₀_not (h ▸ Finset.mem_insert_self q s)
                  have : Fact q.1.Prime := ⟨(hpCore_elem q.2).1⟩
                  have hq_pc : (zq q : K) ∈ Subgroup.piCore ({q₀.1}ᶜ : Set ℕ) K :=
                    Subgroup.le_piCore_of_isPiGroup
                      ((isPiGroup_singleton_iff_isPGroup.mpr (Subgroup.isPGroup_pCore q.1 K)).mono
                        (Set.singleton_subset_iff.mpr hne_q)) (hzq_mem q)
                  exact (Subgroup.piCore ({q₀.1}ᶜ : Set ℕ) K).mul_mem hq_pc
                    (ih fun h ↦ hq₀_not (Finset.mem_insert_of_mem h))
              have hval_eq : (((zq q₀)⁻¹ : ↥F) : K) =
                  ((∏ q ∈ Finset.univ.erase q₀, zq q : ↥F) : K) := congrArg Subtype.val hinv_eq
              rw [hval_eq]
              exact hmem_prod (Finset.univ.erase q₀) (Finset.notMem_erase q₀ Finset.univ)
            have : Fact q₀.1.Prime := ⟨(hpCore_elem q₀.2).1⟩
            have hdisj_q₀ := IsPiGroup.disjoint_of_disjoint disjoint_compl_right
              (isPiGroup_singleton_iff_isPGroup.mpr (Subgroup.isPGroup_pCore q₀.1 K))
              (Subgroup.isPiGroup_piCore ({q₀.1}ᶜ : Set ℕ) K)
            have h1_K : (((zq q₀)⁻¹ : ↥F) : K) = 1 :=
              Subgroup.mem_bot.mp (disjoint_iff.mp hdisj_q₀ ▸ ⟨hlhs_p, hrhs_pc⟩)
            exact inv_eq_one.mp (Subtype.ext h1_K)
          have hg_cent_F : g ∈ Subgroup.centralizer (F : Set K) := by
            have hle_cent : F ≤ Subgroup.centralizer {g} := by
              rw [hF_eq]
              refine iSup₂_le fun q hqS x hx ↦ ?_
              have hzq1 := congrArg Subtype.val (mul_inv_eq_one.mp (hzq_one ⟨q, hqS⟩))
              change g * (vqF ⟨q, hqS⟩ : K) * g⁻¹ = (vqF ⟨q, hqS⟩ : K) at hzq1
              have hg_vq : g ∈ L ⊓ Subgroup.centralizer {(vqF ⟨q, hqS⟩ : K)} := by
                refine ⟨hgL, Subgroup.mem_centralizer_iff.mpr fun w hw ↦ ?_⟩
                rw [Set.mem_singleton_iff.mp hw]
                exact eq_comm.mp (mul_inv_eq_iff_eq_mul.mp hzq1)
              rw [(hex_vq ⟨q, hqS⟩).choose_spec.2] at hg_vq
              exact Subgroup.mem_centralizer_singleton_iff.mpr (hg_vq.2 x hx)
            exact Subgroup.mem_centralizer_iff.mpr fun x hx ↦
              Subgroup.mem_centralizer_singleton_iff.mp (hle_cent hx)
          have hgF : g ∈ F := Subgroup.centralizer_fittingSubgroup_le_of_isSolvable hg_cent_F
          exact hFL_bot ▸ ⟨hgF, hgL⟩
        refine ⟨v, ?_⟩
        rw [Subgroup.inf_conj_eq_inf_centralizer_of_normal_disjoint hFL_bot vF.2, hL_cent_v, hO_ne]

/-- `IsHallSubgroup` specialization of Bialostocki's theorem in finite solvable groups of odd
order: for any nilpotent Hall subgroup $H \le G$, there exists $x \in G$ with
$H \cap (x H x^{-1}) = \mathrm{Core}_G(H)$. -/
theorem Subgroup.IsHallSubgroup.exists_conj_inf_eq_normalCore_of_isSolvable_odd
    {G : Type u} [Group G] [Finite G] [Group.IsSolvable G] (hodd : Odd (Nat.card G))
    {H : Subgroup G} [Group.IsNilpotent H] (hH : H.IsHallSubgroup) :
    ∃ x : G, H ⊓ MulAut.conj x • H = H.normalCore := by
  have hHπ := hH.isHallPiSubgroup_setOf_dvd
  obtain ⟨x, hx⟩ := hHπ.exists_conj_inf_eq_piCore_of_isSolvable_odd hodd
  exact ⟨x, hx.trans hHπ.normalCore_eq_piCore.symm⟩

/-- **Itô's theorem at a prime $p$ (solvable odd-order case)**: every finite solvable group $G$ of
odd order satisfies $(*)_p$ for any prime $p$. -/
theorem Group.hasSylowCoreIntersectionAt_of_isSolvable_odd
    {G : Type u} [Group G] [Finite G] [Group.IsSolvable G] (hodd : Odd (Nat.card G))
    {p : ℕ} (hp : p.Prime) :
    Group.HasSylowCoreIntersectionAt p G := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  have : Group.IsNilpotent (P : Subgroup G) := P.isPGroup.isNilpotent
  have hHall : (P : Subgroup G).IsHallPiSubgroup {p} :=
    Subgroup.isHallPiSubgroup_singleton_iff.mpr ⟨P, rfl⟩
  obtain ⟨x, hx⟩ := hHall.exists_conj_inf_eq_piCore_of_isSolvable_odd hodd
  rw [piCore_singleton_eq_pCore hp] at hx
  exact ⟨P, x • P, hx⟩

/-- **Itô's theorem (solvable odd-order case)**: every finite solvable group of odd order satisfies
the Sylow core-intersection property $(*)$. -/
theorem Group.hasSylowCoreIntersection_of_isSolvable_odd
    {G : Type u} [Group G] [Finite G] [Group.IsSolvable G] (hodd : Odd (Nat.card G)) :
    Group.HasSylowCoreIntersection G :=
  fun _ hp ↦ Group.hasSylowCoreIntersectionAt_of_isSolvable_odd hodd hp

end BialostockiAndItoSolvable

/-! ### 2. Mann's nilpotent injectors and Fitting intersection theorem -/

section MannInjectorDefs

/-- Mann's $p'$-Fitting centralizer $C_p(G) = C_G(O_{p'}(F(G)))$, defined as the centralizer in $G$
of the image of $O_{\{p\}^c}(F(G))$ (`Subgroup.piCore {p}ᶜ (Subgroup.fittingSubgroup G)`). -/
def Subgroup.fittingComplCentralizer (p : ℕ) (G : Type*) [Group G] : Subgroup G :=
  Subgroup.centralizer
    (((Subgroup.piCore ({p}ᶜ : Set ℕ) (Subgroup.fittingSubgroup G)).map
      (Subgroup.fittingSubgroup G).subtype) : Set G)

/-- Definitional expansion of `Subgroup.fittingComplCentralizer`. -/
theorem Subgroup.fittingComplCentralizer_def (p : ℕ) (G : Type*) [Group G] :
    Subgroup.fittingComplCentralizer p G =
      Subgroup.centralizer
        (((Subgroup.piCore ({p}ᶜ : Set ℕ) (Subgroup.fittingSubgroup G)).map
          (Subgroup.fittingSubgroup G).subtype) : Set G) := rfl

/-- Membership characterization for `Subgroup.fittingComplCentralizer`. -/
@[simp, grind =]
theorem Subgroup.mem_fittingComplCentralizer_iff {p : ℕ} {G : Type*} [Group G] {g : G} :
    g ∈ Subgroup.fittingComplCentralizer p G ↔
      ∀ x : Subgroup.fittingSubgroup G,
        x ∈ Subgroup.piCore ({p}ᶜ : Set ℕ) (Subgroup.fittingSubgroup G) →
          (x : G) * g = g * (x : G) := by
  rw [Subgroup.fittingComplCentralizer_def, Subgroup.mem_centralizer_iff]
  exact ⟨fun hg x hx ↦ hg x.1 ⟨x, hx, rfl⟩, fun hg _ ⟨x, hx, hx_eq⟩ ↦ hx_eq ▸ hg x hx⟩

/-- Group isomorphisms transport `Subgroup.fittingComplCentralizer`. -/
@[simp, grind =]
theorem MulEquiv.map_fittingComplCentralizer {G G' : Type*} [Group G] [Group G']
    (p : ℕ) (e : G ≃* G') :
    (Subgroup.fittingComplCentralizer p G).map (e : G →* G') =
      Subgroup.fittingComplCentralizer p G' := by
  let F := Subgroup.fittingSubgroup G
  let F' := Subgroup.fittingSubgroup G'
  let eF : F ≃* F' :=
    (e.subgroupMap F).trans (MulEquiv.subgroupCongr (e.map_fittingSubgroup))
  have heF_coe : ∀ x : F, (eF x : G') = e x.1 := fun _ ↦ rfl
  have hpi : ∀ x : F,
      x ∈ Subgroup.piCore ({p}ᶜ : Set ℕ) F ↔ eF x ∈ Subgroup.piCore ({p}ᶜ : Set ℕ) F' := fun x ↦ by
    rw [← eF.map_piCore ({p}ᶜ : Set ℕ)]
    exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ eF.injective hyx ▸ hy⟩
  ext y
  simp only [Subgroup.mem_map, Subgroup.mem_fittingComplCentralizer_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩ x' hx'
    obtain ⟨x, rfl⟩ := eF.surjective x'
    change e x.1 * e g = e g * e x.1
    rw [← map_mul, hg x ((hpi x).mpr hx'), map_mul]
  · intro hy
    refine ⟨e.symm y, fun x hx ↦ ?_, e.apply_symm_apply y⟩
    have h1 := hy (eF x) ((hpi x).mp hx)
    rw [heF_coe] at h1
    apply e.injective
    rw [map_mul, map_mul, e.apply_symm_apply]
    exact h1

namespace Subgroup

/-- `Subgroup.fittingComplCentralizer p G` is a characteristic subgroup of $G$. -/
instance instCharacteristicFittingComplCentralizer (p : ℕ) (G : Type*) [Group G] :
    (fittingComplCentralizer p G).Characteristic :=
  characteristic_iff_map_eq.mpr fun ϕ ↦ ϕ.map_fittingComplCentralizer p

/-- `Subgroup.fittingComplCentralizer p G` is a normal subgroup of $G$. -/
instance instNormalFittingComplCentralizer (p : ℕ) (G : Type*) [Group G] :
    (fittingComplCentralizer p G).Normal :=
  normal_of_characteristic _

end Subgroup

section Finite

variable {G : Type*} [Group G] [Finite G]

/-- In any finite group $G$, the $p$-core $O_p(G)$ is contained in $C_p(G)$ for every prime $p$. -/
theorem Subgroup.pCore_le_fittingComplCentralizer {p : ℕ} (hp : p.Prime) :
    Subgroup.pCore p G ≤ Subgroup.fittingComplCentralizer p G := by
  have : Fact p.Prime := ⟨hp⟩
  let F := Subgroup.fittingSubgroup G
  intro g hg
  rw [Subgroup.mem_fittingComplCentralizer_iff]
  intro x hx
  have hgF : g ∈ F := Subgroup.pCore_le_fittingSubgroup hg
  have hg_pi : (⟨g, hgF⟩ : F) ∈ Subgroup.piCore ({p} : Set ℕ) F := by
    refine Subgroup.mem_piCore_iff_isPiGroup_zpowers_of_isNilpotent.mpr ?_
    rw [isPiGroup_singleton_iff_isPGroup]
    exact ((Subgroup.isPGroup_pCore p G).of_equiv
      (Subgroup.subgroupOfEquivOfLe Subgroup.pCore_le_fittingSubgroup).symm).to_le
      (Subgroup.zpowers_le.mpr hg)
  have hcomm := Subgroup.commute_of_normal_of_disjoint
    (Subgroup.piCore ({p}ᶜ : Set ℕ) F) (Subgroup.piCore ({p} : Set ℕ) F)
    inferInstance inferInstance
    (Subgroup.isComplement'_piCore_piCore_compl_of_isNilpotent ({p} : Set ℕ) F).symm.disjoint
    x ⟨g, hgF⟩ hx hg_pi
  exact congrArg Subtype.val hcomm.eq

/-- In any finite group $G$ and prime $p$, $O_p(C_p(G)) = O_p(G)$. -/
theorem Subgroup.map_pCore_fittingComplCentralizer_eq {p : ℕ} (hp : p.Prime) :
    (Subgroup.pCore p (Subgroup.fittingComplCentralizer p G)).map
      (Subgroup.fittingComplCentralizer p G).subtype = Subgroup.pCore p G := by
  let C_p := Subgroup.fittingComplCentralizer p G
  apply le_antisymm
  · have : ((Subgroup.pCore p C_p).map C_p.subtype).Normal :=
      ConjAct.normal_of_characteristic_of_normal
    exact Subgroup.le_pCore_of_normal_of_isPGroup
      ((Subgroup.isPGroup_pCore p C_p).map C_p.subtype)
  · have hle := Subgroup.pCore_le_fittingComplCentralizer (G := G) hp
    have : ((Subgroup.pCore p G).subgroupOf C_p).Normal := Subgroup.normal_subgroupOf
    have hsub : (Subgroup.pCore p G).subgroupOf C_p ≤ Subgroup.pCore p C_p :=
      Subgroup.le_pCore_of_normal_of_isPGroup
        ((Subgroup.isPGroup_pCore p G).of_equiv (Subgroup.subgroupOfEquivOfLe hle).symm)
    calc Subgroup.pCore p G = ((Subgroup.pCore p G).subgroupOf C_p).map C_p.subtype :=
          (Subgroup.map_subgroupOf_eq_of_le hle).symm
      _ ≤ (Subgroup.pCore p C_p).map C_p.subtype := Subgroup.map_mono hsub

end Finite

end MannInjectorDefs

section MannSolvable

variable {G : Type u} [Group G] [Finite G] [Group.IsSolvable G]

private lemma inf_fittingComplCentralizer_le_center_fitting {p q : ℕ} (hpq : p ≠ q) :
    Subgroup.fittingComplCentralizer p G ⊓ Subgroup.fittingComplCentralizer q G ≤
      (Subgroup.center (Subgroup.fittingSubgroup G)).map (Subgroup.fittingSubgroup G).subtype := by
  let F := Subgroup.fittingSubgroup G
  let Op' := Subgroup.piCore ({p}ᶜ : Set ℕ) F
  let Oq' := Subgroup.piCore ({q}ᶜ : Set ℕ) F
  have hsup_top : Op' ⊔ Oq' = ⊤ := by
    have hHall_p := Subgroup.isHallPiSubgroup_piCore_of_isNilpotent ({p}ᶜ : Set ℕ) F
    have hHall_q := Subgroup.isHallPiSubgroup_piCore_of_isNilpotent ({q}ᶜ : Set ℕ) F
    have hdvd_p : (Op' ⊔ Oq').index ∣ Op'.index := Subgroup.index_dvd_of_le le_sup_left
    have hdvd_q : (Op' ⊔ Oq').index ∣ Oq'.index := Subgroup.index_dvd_of_le le_sup_right
    apply Subgroup.index_eq_one.mp
    by_contra hne1
    let r := (Op' ⊔ Oq').index.minFac
    have hr : r.Prime := Nat.minFac_prime hne1
    have hrdvd : r ∣ (Op' ⊔ Oq').index := Nat.minFac_dvd _
    have hrp : r = p := by
      by_contra hne; exact hHall_p.not_dvd_index hr hne (hrdvd.trans hdvd_p)
    have hrq : r = q := by
      by_contra hne; exact hHall_q.not_dvd_index hr hne (hrdvd.trans hdvd_q)
    exact hpq (hrp.symm.trans hrq)
  rw [← Subgroup.centralizer_fittingSubgroup_eq_map_center_of_isSolvable]
  have hF_sup : F = Op'.map F.subtype ⊔ Oq'.map F.subtype := by
    calc F = (⊤ : Subgroup F).map F.subtype := by rw [Subgroup.map_top, Subgroup.range_subtype]
      _ = (Op' ⊔ Oq').map F.subtype := by rw [hsup_top]
      _ = Op'.map F.subtype ⊔ Oq'.map F.subtype := Subgroup.map_sup Op' Oq' F.subtype
  intro g ⟨hgp, hgq⟩
  have hle_c : F ≤ Subgroup.centralizer {g} := by
    rw [hF_sup]
    refine sup_le ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact Subgroup.mem_centralizer_singleton_iff.mpr
        (Subgroup.mem_fittingComplCentralizer_iff.mp hgp x hx)
    · rintro _ ⟨x, hx, rfl⟩
      exact Subgroup.mem_centralizer_singleton_iff.mpr
        (Subgroup.mem_fittingComplCentralizer_iff.mp hgq x hx)
  exact Subgroup.mem_centralizer_iff.mpr fun x hx ↦
    Subgroup.mem_centralizer_singleton_iff.mp (hle_c hx)

private lemma isPiGroup_zpowers_map {H K : Type*} [Group H] [Group K] (f : H →* K)
    {π : Set ℕ} {x : H} (hx : IsPiGroup π (Subgroup.zpowers x)) :
    IsPiGroup π (Subgroup.zpowers (f x)) := by
  have heq : (Subgroup.zpowers x).map f = Subgroup.zpowers (f x) := MonoidHom.map_zpowers f x
  exact heq ▸ hx.map f

/-- **Mann's Sylow normalization lemma**: in a finite solvable group $G$, for distinct primes
$p \neq q$ and any Sylow $p$-subgroup $S_p \in \mathrm{Syl}_p(C_p(G))$, $C_q(G)$ normalizes the
image of $S_p$ in $G$. -/
theorem Subgroup.fittingComplCentralizer_le_normalizer_sylow_of_ne {p q : ℕ}
    (hp : p.Prime) (hpq : p ≠ q) (S_p : Sylow p (Subgroup.fittingComplCentralizer p G)) :
    Subgroup.fittingComplCentralizer q G ≤
      Subgroup.normalizer
        (((S_p : Subgroup (Subgroup.fittingComplCentralizer p G)).map
          (Subgroup.fittingComplCentralizer p G).subtype) : Set G) := by
  have : Fact p.Prime := ⟨hp⟩
  let C_p := Subgroup.fittingComplCentralizer p G
  let C_q := Subgroup.fittingComplCentralizer q G
  let T_p : Subgroup G := (S_p : Subgroup C_p).map C_p.subtype
  let F := Subgroup.fittingSubgroup G
  let Z := Subgroup.center F
  let _ : CommGroup Z := { Subgroup.toGroup Z with mul_comm := mul_comm' }
  have hTp_p : IsPGroup p T_p := S_p.isPGroup.map C_p.subtype
  have hOp_le_Tp : Subgroup.pCore p G ≤ T_p := by
    rw [← Subgroup.map_pCore_fittingComplCentralizer_eq hp]
    refine Subgroup.map_mono ?_
    rw [Subgroup.pCore_eq_iInf_sylow]
    exact iInf_le _ S_p
  have conj_mem_Tp : ∀ c ∈ C_q, ∀ r ∈ T_p, c * r * c⁻¹ ∈ T_p := by
    intro c hc r hr
    have hr_Cp : r ∈ C_p := Subgroup.map_subtype_le _ hr
    let z : G := r⁻¹ * (c * r * c⁻¹)
    have hz_Cp : z ∈ C_p :=
      C_p.mul_mem (C_p.inv_mem hr_Cp)
        ((Subgroup.instNormalFittingComplCentralizer p G).conj_mem r hr_Cp c)
    have hz_Cq : z ∈ C_q := by
      have h1 := (Subgroup.instNormalFittingComplCentralizer q G).conj_mem c hc r⁻¹
      simpa [z, mul_assoc] using C_q.mul_mem h1 (C_q.inv_mem hc)
    obtain ⟨f_Z, hf_Z, hfz⟩ :=
      inf_fittingComplCentralizer_le_center_fitting hpq ⟨hz_Cp, hz_Cq⟩
    have : Group.IsNilpotent Z := CommGroup.isNilpotent
    let eZ := Subgroup.piCoreProdComplMulEquiv ({p} : Set ℕ) Z
    let pair := eZ.symm ⟨f_Z, hf_Z⟩
    let zp : G := ((pair.1.1 : Z) : F)
    let zp' : G := ((pair.2.1 : Z) : F)
    have hz_eq : z = zp * zp' := by
      have hZ_eq : eZ pair = ⟨f_Z, hf_Z⟩ := eZ.apply_symm_apply ⟨f_Z, hf_Z⟩
      have hF_eq : ((eZ pair : Z) : F) = f_Z := congrArg Subtype.val hZ_eq
      have hG_eq : (((eZ pair : Z) : F) : G) = z := (congrArg Subtype.val hF_eq).trans hfz
      exact hG_eq.symm
    have hzp_Tp : zp ∈ T_p := by
      have hpi_Z : IsPiGroup ({p} : Set ℕ) (Subgroup.zpowers pair.1.1) :=
        (Subgroup.isPiGroup_piCore ({p} : Set ℕ) Z).to_le (Subgroup.zpowers_le.mpr pair.1.2)
      have hpi_F : (pair.1.1 : F) ∈ Subgroup.piCore ({p} : Set ℕ) F :=
        Subgroup.mem_piCore_iff_isPiGroup_zpowers_of_isNilpotent.mpr
          (isPiGroup_zpowers_map Z.subtype hpi_Z)
      have : ((Subgroup.piCore ({p} : Set ℕ) F).map F.subtype).Normal :=
        ConjAct.normal_of_characteristic_of_normal
      have hle_Op : (Subgroup.piCore ({p} : Set ℕ) F).map F.subtype ≤ Subgroup.pCore p G :=
        Subgroup.le_pCore_of_normal_of_isPGroup
          (isPiGroup_singleton_iff_isPGroup.mp
            ((Subgroup.isPiGroup_piCore ({p} : Set ℕ) F).map F.subtype))
      exact hOp_le_Tp (hle_Op ⟨(pair.1.1 : F), hpi_F, rfl⟩)
    have hzp'_pi : (pair.2.1 : F) ∈ Subgroup.piCore ({p}ᶜ : Set ℕ) F := by
      have hpi_Z : IsPiGroup ({p}ᶜ : Set ℕ) (Subgroup.zpowers pair.2.1) :=
        (Subgroup.isPiGroup_piCore ({p}ᶜ : Set ℕ) Z).to_le (Subgroup.zpowers_le.mpr pair.2.2)
      exact Subgroup.mem_piCore_iff_isPiGroup_zpowers_of_isNilpotent.mpr
        (isPiGroup_zpowers_map Z.subtype hpi_Z)
    have hcomm_r_zp' : Commute r zp' :=
      (commute_iff_eq r zp').mpr
        (Subgroup.mem_fittingComplCentralizer_iff.mp hr_Cp (pair.2.1 : F) hzp'_pi).symm
    have hcomm_zp_zp' : Commute zp zp' :=
      (commute_iff_eq zp zp').mpr
        (congrArg (fun u : Z ↦ ((u : F) : G)) (mul_comm pair.1.1 pair.2.1))
    have hcomm_rzp_zp' : Commute (r * zp) zp' := hcomm_r_zp'.mul_left hcomm_zp_zp'
    have hrzp_Tp : r * zp ∈ T_p := T_p.mul_mem hr hzp_Tp
    obtain ⟨a, ha⟩ := hTp_p ⟨r, hr⟩
    obtain ⟨b, hb⟩ := hTp_p ⟨r * zp, hrzp_Tp⟩
    let m := a + b
    have hra1 : r ^ p ^ a = 1 := congrArg Subtype.val ha
    have hrzpb1 : (r * zp) ^ p ^ b = 1 := congrArg Subtype.val hb
    have hr_pow : r ^ p ^ m = 1 := by
      rw [show m = a + b from rfl, pow_add, pow_mul, hra1, one_pow]
    have hrzp_pow : (r * zp) ^ p ^ m = 1 := by
      rw [show m = b + a by omega, pow_add, pow_mul, hrzpb1, one_pow]
    have hrz_pow : (r * z) ^ p ^ m = 1 := by
      have hrz_eq : r * z = MulAut.conj c r := by simp [z, MulAut.conj_apply]
      rw [hrz_eq, ← map_pow, hr_pow, map_one]
    have hzp'_pow : zp' ^ p ^ m = 1 := by
      rw [hz_eq, ← mul_assoc, hcomm_rzp_zp'.mul_pow, hrzp_pow, one_mul] at hrz_pow
      exact hrz_pow
    have hzp'_one : zp' = 1 := by
      by_contra hne1
      have hord_ne1 : orderOf zp' ≠ 1 := mt orderOf_eq_one_iff.mp hne1
      let r₀ := (orderOf zp').minFac
      have hr₀ : r₀.Prime := Nat.minFac_prime hord_ne1
      have hr₀_dvd_ord : r₀ ∣ orderOf zp' := Nat.minFac_dvd _
      have hr₀_eq_p : r₀ = p :=
        (Nat.prime_dvd_prime_iff_eq hr₀ hp).mp
          (hr₀.dvd_of_dvd_pow (hr₀_dvd_ord.trans (orderOf_dvd_of_pow_eq_one hzp'_pow)))
      have hord_F : orderOf (pair.2.1 : F) = orderOf zp' :=
        (orderOf_injective F.subtype F.subtype_injective (pair.2.1 : F)).symm
      have hr₀_mem : r₀ ∈ ({p}ᶜ : Set ℕ) :=
        ((Subgroup.isPiGroup_piCore ({p}ᶜ : Set ℕ) F) ⟨(pair.2.1 : F), hzp'_pi⟩).2 r₀ hr₀
          (by rwa [Subgroup.orderOf_mk, hord_F])
      exact hr₀_mem hr₀_eq_p
    have hcr : c * r * c⁻¹ = r * zp := by
      calc c * r * c⁻¹ = r * z := by simp [z]
        _ = r * zp := by rw [hz_eq, hzp'_one, mul_one]
    rw [hcr]
    exact hrzp_Tp
  intro c hc r
  change r ∈ T_p ↔ c * r * c⁻¹ ∈ T_p
  refine ⟨fun hr ↦ conj_mem_Tp c hc r hr, fun hr ↦ ?_⟩
  have h1 := conj_mem_Tp c⁻¹ (C_q.inv_mem hc) (c * r * c⁻¹) hr
  rwa [show c⁻¹ * (c * r * c⁻¹) * c⁻¹⁻¹ = r by group] at h1

/-- **Mann's Sylow commutativity lemma**: in a finite solvable group $G$, for distinct primes
$p \neq q$ and Sylow subgroups $S_p \in \mathrm{Syl}_p(C_p(G))$ and
$S_q \in \mathrm{Syl}_q(C_q(G))$, their images in $G$ commute elementwise. -/
theorem Subgroup.commutator_sylow_fittingComplCentralizer_eq_bot_of_ne {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (S_p : Sylow p (Subgroup.fittingComplCentralizer p G))
    (S_q : Sylow q (Subgroup.fittingComplCentralizer q G)) :
    ⁅(S_p : Subgroup (Subgroup.fittingComplCentralizer p G)).map
        (Subgroup.fittingComplCentralizer p G).subtype,
      (S_q : Subgroup (Subgroup.fittingComplCentralizer q G)).map
        (Subgroup.fittingComplCentralizer q G).subtype⁆ = ⊥ := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  let T_p := (S_p : Subgroup (Subgroup.fittingComplCentralizer p G)).map
    (Subgroup.fittingComplCentralizer p G).subtype
  let T_q := (S_q : Subgroup (Subgroup.fittingComplCentralizer q G)).map
    (Subgroup.fittingComplCentralizer q G).subtype
  have hnorm_p := Subgroup.fittingComplCentralizer_le_normalizer_sylow_of_ne hp hpq S_p
  have hnorm_q := Subgroup.fittingComplCentralizer_le_normalizer_sylow_of_ne hq hpq.symm S_q
  rw [Subgroup.commutator_eq_bot_iff_le_centralizer]
  intro y hy x hx
  change y ∈ T_p at hy
  change x ∈ T_q at hx
  have hy_Cp : y ∈ Subgroup.fittingComplCentralizer p G := Subgroup.map_subtype_le _ hy
  have hx_Cq : x ∈ Subgroup.fittingComplCentralizer q G := Subgroup.map_subtype_le _ hx
  let comm : G := ⁅y, x⁆
  have hcomm_Tp : comm ∈ T_p := by
    have h1 := (Subgroup.mem_normalizer_iff.mp (hnorm_p hx_Cq) y⁻¹).mp (T_p.inv_mem hy)
    rw [show comm = y * (x * y⁻¹ * x⁻¹) by simp [comm, commutatorElement_def, mul_assoc]]
    exact T_p.mul_mem hy h1
  have hcomm_Tq : comm ∈ T_q := by
    have h1 := (Subgroup.mem_normalizer_iff.mp (hnorm_q hy_Cp) x).mp hx
    rw [show comm = (y * x * y⁻¹) * x⁻¹ by simp [comm, commutatorElement_def, mul_assoc]]
    exact T_q.mul_mem h1 (T_q.inv_mem hx)
  have hdisj := IsPiGroup.disjoint_of_disjoint (Set.disjoint_singleton.mpr hpq)
    (isPiGroup_singleton_iff_isPGroup.mpr
      (S_p.isPGroup.map (Subgroup.fittingComplCentralizer p G).subtype))
    (isPiGroup_singleton_iff_isPGroup.mpr
      (S_q.isPGroup.map (Subgroup.fittingComplCentralizer q G).subtype))
  exact (commutatorElement_eq_one_iff_mul_comm.mp
    (Subgroup.mem_bot.mp (disjoint_iff.mp hdisj ▸ ⟨hcomm_Tp, hcomm_Tq⟩))).symm

omit [Group.IsSolvable G] in
private lemma map_pCore_le_fittingComplCentralizer_of_fitting_le
    {M : Subgroup G} [Group.IsNilpotent M] (hFM : Subgroup.fittingSubgroup G ≤ M) {p : ℕ}
    (hp : p.Prime) :
    (Subgroup.pCore p M).map M.subtype ≤ Subgroup.fittingComplCentralizer p G := by
  have : Fact p.Prime := ⟨hp⟩
  let F := Subgroup.fittingSubgroup G
  rintro _ ⟨m, hm, rfl⟩
  rw [Subgroup.mem_fittingComplCentralizer_iff]
  intro x hx
  let inc : F →* M := Subgroup.inclusion hFM
  have hx_pi_F : IsPiGroup ({p}ᶜ : Set ℕ) (Subgroup.zpowers x) :=
    (Subgroup.isPiGroup_piCore ({p}ᶜ : Set ℕ) F).to_le (Subgroup.zpowers_le.mpr hx)
  have hx_pi_M : inc x ∈ Subgroup.piCore ({p}ᶜ : Set ℕ) M :=
    Subgroup.mem_piCore_iff_isPiGroup_zpowers_of_isNilpotent.mpr
      (isPiGroup_zpowers_map inc hx_pi_F)
  have hm_pi_M : m ∈ Subgroup.piCore ({p} : Set ℕ) M := by
    rw [piCore_singleton_eq_pCore hp]; exact hm
  have hcomm := Subgroup.commute_of_normal_of_disjoint
    (Subgroup.piCore ({p}ᶜ : Set ℕ) M) (Subgroup.piCore ({p} : Set ℕ) M)
    inferInstance inferInstance
    (Subgroup.isComplement'_piCore_piCore_compl_of_isNilpotent ({p} : Set ℕ) M).symm.disjoint
    (inc x) m hx_pi_M hm_pi_M
  exact congrArg Subtype.val hcomm.eq

/-- **Mann's injector construction**: in a finite solvable group $G$, for any choice of Sylow
$p$-subgroups $S_p \in \mathrm{Syl}_p(C_p(G))$ indexed by the prime factors of $|G|$, their join
$S = \bigvee_{p \mid |G|} S_p$ is a maximal nilpotent subgroup of $G$ containing $F(G)$, and each
$S_p$ is the $p$-core $O_p(S)$. -/
theorem Subgroup.isMaximalNilpotent_biSup_sylow_fittingComplCentralizer
    (S_p : ∀ p ∈ (Nat.card G).primeFactors, Sylow p (Subgroup.fittingComplCentralizer p G)) :
    Subgroup.fittingSubgroup G ≤
        (⨆ p : {p // p ∈ (Nat.card G).primeFactors},
          (S_p p.1 p.2 : Subgroup (Subgroup.fittingComplCentralizer p.1 G)).map
            (Subgroup.fittingComplCentralizer p.1 G).subtype) ∧
      (⨆ p : {p // p ∈ (Nat.card G).primeFactors},
        (S_p p.1 p.2 : Subgroup (Subgroup.fittingComplCentralizer p.1 G)).map
          (Subgroup.fittingComplCentralizer p.1 G).subtype).IsMaximalNilpotent ∧
      ∀ p : {p // p ∈ (Nat.card G).primeFactors},
        (Subgroup.pCore p.1
          ↥(⨆ q : {q // q ∈ (Nat.card G).primeFactors},
            (S_p q.1 q.2 : Subgroup (Subgroup.fittingComplCentralizer q.1 G)).map
              (Subgroup.fittingComplCentralizer q.1 G).subtype)).map
          (⨆ q : {q // q ∈ (Nat.card G).primeFactors},
            (S_p q.1 q.2 : Subgroup (Subgroup.fittingComplCentralizer q.1 G)).map
              (Subgroup.fittingComplCentralizer q.1 G).subtype).subtype =
        (S_p p.1 p.2 : Subgroup (Subgroup.fittingComplCentralizer p.1 G)).map
          (Subgroup.fittingComplCentralizer p.1 G).subtype := by
  classical
  let primes := (Nat.card G).primeFactors
  let T : primes → Subgroup G :=
    fun p ↦ (S_p p.1 p.2 : Subgroup (Subgroup.fittingComplCentralizer p.1 G)).map
      (Subgroup.fittingComplCentralizer p.1 G).subtype
  let S : Subgroup G := ⨆ p : primes, T p
  have hS_norm_T : ∀ p : primes, S ≤ Subgroup.normalizer (T p : Set G) := fun p ↦ by
    refine iSup_le fun q ↦ ?_
    by_cases hpq : p = q
    · subst hpq; exact Subgroup.le_normalizer
    · have hp_pr : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
      have hpq_val : p.1 ≠ q.1 := Subtype.coe_ne_coe.mpr hpq
      exact (Subgroup.map_subtype_le _).trans
        (Subgroup.fittingComplCentralizer_le_normalizer_sylow_of_ne hp_pr hpq_val (S_p p.1 p.2))
  have hT_sub_norm : ∀ p : primes, ((T p).subgroupOf S).Normal := fun p ↦ by
    refine ⟨fun x hx y ↦ ?_⟩
    rw [Subgroup.mem_subgroupOf] at hx ⊢
    exact (Subgroup.mem_normalizer_iff.mp (hS_norm_T p y.2) x.1).mp hx
  have hS_nil : Group.IsNilpotent S := by
    have hsup_top : (⨆ p ∈ (Finset.univ : Finset primes), (T p).subgroupOf S) = ⊤ := by
      rw [eq_top_iff]
      have hmap : (⨆ p ∈ (Finset.univ : Finset primes), (T p).subgroupOf S).map S.subtype = S := by
        rw [Subgroup.map_iSup]
        simp only [Finset.mem_univ, iSup_pos, Subgroup.map_subgroupOf_eq_of_le (le_iSup T _), S]
      intro x _
      have hx_map : x.1 ∈ (⨆ p ∈ (Finset.univ : Finset primes), (T p).subgroupOf S).map S.subtype :=
        hmap.symm ▸ x.2
      obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp hx_map
      have hy_eq : y = x := Subtype.ext hyx
      exact hy_eq ▸ hy
    have hnil_biSup : Group.IsNilpotent
        ↥(⨆ p ∈ (Finset.univ : Finset primes), (T p).subgroupOf S) :=
      Subgroup.isNilpotent_biSup_of_normal Finset.univ (fun p ↦ (T p).subgroupOf S)
        (fun p _ ↦ hT_sub_norm p)
        (fun p _ ↦ by
          have : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
          exact ((S_p p.1 p.2).isPGroup.map _ |>.of_equiv
            (Subgroup.subgroupOfEquivOfLe (le_iSup T p)).symm).isNilpotent)
    exact (Group.isNilpotent_congr
      ((MulEquiv.subgroupCongr hsup_top).trans Subgroup.topEquiv)).mp hnil_biSup
  have hF_le_S : Subgroup.fittingSubgroup G ≤ S := by
    rw [Subgroup.fittingSubgroup_eq_iSup_pCore]
    refine iSup₂_le fun p hp_mem ↦ ?_
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have : Fact p.Prime := ⟨hp⟩
    have hOp_le : Subgroup.pCore p G ≤ T ⟨p, hp_mem⟩ := by
      rw [← Subgroup.map_pCore_fittingComplCentralizer_eq hp]
      refine Subgroup.map_mono ?_
      rw [Subgroup.pCore_eq_iInf_sylow]
      exact iInf_le _ (S_p p hp_mem)
    exact hOp_le.trans (le_iSup T ⟨p, hp_mem⟩)
  have hpCore_S : ∀ p : primes, (Subgroup.pCore p.1 S).map S.subtype = T p := fun p ↦ by
    have hp : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
    have : Fact p.1.Prime := ⟨hp⟩
    have := hT_sub_norm p
    have hTp_le_pCore : (T p).subgroupOf S ≤ Subgroup.pCore p.1 S :=
      Subgroup.le_pCore_of_normal_of_isPGroup
        (((S_p p.1 p.2).isPGroup.map _).of_equiv
          (Subgroup.subgroupOfEquivOfLe (le_iSup T p)).symm)
    let Rem : Subgroup S := ⨆ q ∈ (Finset.univ.erase p : Finset primes), (T q).subgroupOf S
    have hRem_pi : IsPiGroup ({p.1}ᶜ : Set ℕ) Rem := by
      have aux : ∀ s : Finset primes, p ∉ s →
          IsPiGroup ({p.1}ᶜ : Set ℕ) ↥(⨆ q ∈ s, (T q).subgroupOf S) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          intro _
          rw [show (⨆ q ∈ (∅ : Finset primes), (T q).subgroupOf S) = ⊥ by simp]
          exact IsPiGroup.of_bot _ S
        | insert q s hqs ih =>
          intro hps
          have hqp : q.1 ≠ p.1 :=
            Subtype.coe_ne_coe.mpr fun h ↦ hps (h ▸ Finset.mem_insert_self q s)
          have hq_pr : q.1.Prime := Nat.prime_of_mem_primeFactors q.2
          have : Fact q.1.Prime := ⟨hq_pr⟩
          have := hT_sub_norm q
          have hTq_pi : IsPiGroup ({p.1}ᶜ : Set ℕ) ↥((T q).subgroupOf S) :=
            (isPiGroup_singleton_iff_isPGroup.mpr
              (((S_p q.1 q.2).isPGroup.map _).of_equiv
                (Subgroup.subgroupOfEquivOfLe (le_iSup T q)).symm)).mono
              (Set.singleton_subset_iff.mpr hqp)
          rw [Finset.iSup_insert]
          exact hTq_pi.sup_of_normal_left (ih fun hp_in ↦ hps (Finset.mem_insert_of_mem hp_in))
      exact aux (Finset.univ.erase p) (Finset.notMem_erase p Finset.univ)
    have hsup_S : (T p).subgroupOf S ⊔ Rem = ⊤ := by
      rw [eq_top_iff]
      have hmap : ((T p).subgroupOf S ⊔ Rem).map S.subtype = S := by
        rw [Subgroup.map_sup, Subgroup.map_subgroupOf_eq_of_le (le_iSup T p),
          show Rem = ⨆ q ∈ Finset.univ.erase p, (T q).subgroupOf S from rfl, Subgroup.map_iSup]
        apply le_antisymm (sup_le (le_iSup T p) (iSup_le fun _ ↦ Subgroup.map_subtype_le _))
        refine iSup_le fun q ↦ ?_
        by_cases hqp : q = p
        · subst hqp; exact le_sup_left
        · refine le_trans ?_ le_sup_right
          refine le_trans ?_ (le_iSup _ q)
          rw [iSup_pos (Finset.mem_erase.mpr ⟨hqp, Finset.mem_univ q⟩),
            Subgroup.map_subgroupOf_eq_of_le (le_iSup T q)]
      intro x _
      have hx_map : x.1 ∈ ((T p).subgroupOf S ⊔ Rem).map S.subtype := hmap.symm ▸ x.2
      obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp hx_map
      have hy_eq : y = x := Subtype.ext hyx
      exact hy_eq ▸ hy
    have hpCore_le : Subgroup.pCore p.1 S ≤ (T p).subgroupOf S := by
      have hHall : ((T p).subgroupOf S).IsHallPiSubgroup {p.1} := by
        rw [Subgroup.isHallPiSubgroup_iff_of_finite]
        refine ⟨isPiGroup_singleton_iff_isPGroup.mpr
          (((S_p p.1 p.2).isPGroup.map _).of_equiv
            (Subgroup.subgroupOfEquivOfLe (le_iSup T p)).symm),
          fun r hr hrp hdvd ↦ ?_⟩
        rw [Set.mem_singleton_iff.mp hrp] at hdvd
        have hrel_dvd : ((T p).subgroupOf S).index ∣ Nat.card Rem := by
          have h1 : ((T p).subgroupOf S).relIndex ((T p).subgroupOf S ⊔ Rem) =
              ((T p).subgroupOf S).relIndex Rem :=
            Subgroup.relIndex_sup_left (K := (T p).subgroupOf S) (H := Rem)
          rw [hsup_S, Subgroup.relIndex_top_right] at h1
          rw [h1]
          exact Subgroup.relIndex_dvd_card _ Rem
        exact (isPiGroup_iff_prime_dvd_card.mp hRem_pi p.1 hp (hdvd.trans hrel_dvd)) rfl
      rw [← piCore_singleton_eq_pCore hp]
      exact (Subgroup.isHallPiSubgroup_iff_eq_piCore_of_isNilpotent.mp hHall).symm.le
    rw [le_antisymm hpCore_le hTp_le_pCore, Subgroup.map_subgroupOf_eq_of_le (le_iSup T p)]
  refine ⟨hF_le_S, ⟨hS_nil, fun M hM_nil hSM ↦ ?_⟩, hpCore_S⟩
  have hFM : Subgroup.fittingSubgroup G ≤ M := hF_le_S.trans hSM
  apply le_antisymm ?_ hSM
  have hM_eq : M = ⨆ q ∈ (Nat.card M).primeFactors, (Subgroup.pCore q M).map M.subtype := by
    calc M = (⊤ : Subgroup M).map M.subtype := by rw [Subgroup.map_top, Subgroup.range_subtype]
      _ = (Subgroup.fittingSubgroup M).map M.subtype := by
            rw [Subgroup.fittingSubgroup_eq_top_iff.mpr hM_nil]
      _ = ⨆ q ∈ (Nat.card M).primeFactors, (Subgroup.pCore q M).map M.subtype := by
            rw [Subgroup.fittingSubgroup_eq_iSup_pCore]; simp [Subgroup.map_iSup]
  rw [hM_eq]
  refine iSup₂_le fun p hp_M ↦ ?_
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_M
  have : Fact p.Prime := ⟨hp⟩
  have hp_G : p ∈ primes := Nat.mem_primeFactors.mpr
    ⟨hp, (Nat.dvd_of_mem_primeFactors hp_M).trans M.card_subgroup_dvd_card, Nat.card_pos.ne'⟩
  let Mp := (Subgroup.pCore p M).map M.subtype
  have hMp_Cp : Mp ≤ Subgroup.fittingComplCentralizer p G :=
    map_pCore_le_fittingComplCentralizer_of_fitting_le hFM hp
  have hTp_Mp : T ⟨p, hp_G⟩ ≤ Mp := by
    have hTp_M : T ⟨p, hp_G⟩ ≤ M := (le_iSup T ⟨p, hp_G⟩).trans hSM
    have hsub_le : (T ⟨p, hp_G⟩).subgroupOf M ≤ Subgroup.pCore p M := by
      rw [← piCore_singleton_eq_pCore hp]
      intro x hx
      refine Subgroup.mem_piCore_iff_isPiGroup_zpowers_of_isNilpotent.mpr ?_
      rw [isPiGroup_singleton_iff_isPGroup]
      exact (((S_p p hp_G).isPGroup.map _).of_equiv
        (Subgroup.subgroupOfEquivOfLe hTp_M).symm).to_le (Subgroup.zpowers_le.mpr hx)
    calc T ⟨p, hp_G⟩ = ((T ⟨p, hp_G⟩).subgroupOf M).map M.subtype :=
          (Subgroup.map_subgroupOf_eq_of_le hTp_M).symm
      _ ≤ Mp := Subgroup.map_mono hsub_le
  let C_p := Subgroup.fittingComplCentralizer p G
  have hsub_S_le : (S_p p hp_G : Subgroup C_p) ≤ Mp.subgroupOf C_p := by
    have h1 : (T ⟨p, hp_G⟩).subgroupOf C_p = (S_p p hp_G : Subgroup C_p) :=
      Subgroup.comap_map_eq_self_of_injective C_p.subtype_injective _
    rw [← h1]
    exact Subgroup.subgroupOf_mono C_p hTp_Mp
  have hMp_p : IsPGroup p ↥(Mp.subgroupOf C_p) :=
    ((Subgroup.isPGroup_pCore p M).map M.subtype).of_equiv
      (Subgroup.subgroupOfEquivOfLe hMp_Cp).symm
  have heq_sub : Mp.subgroupOf C_p = (S_p p hp_G : Subgroup C_p) :=
    (S_p p hp_G).maximal_isPGroup.eq_of_ge hMp_p hsub_S_le
  have hMp_eq_Tp : Mp = T ⟨p, hp_G⟩ := by
    calc Mp = (Mp.subgroupOf C_p).map C_p.subtype := (Subgroup.map_subgroupOf_eq_of_le hMp_Cp).symm
      _ = T ⟨p, hp_G⟩ := congrArg (Subgroup.map C_p.subtype) heq_sub
  exact hMp_eq_Tp.le.trans (le_iSup T ⟨p, hp_G⟩)

/-- **Mann's injector characterization**: in a finite solvable group $G$, a subgroup $K \le G$ is a
maximal nilpotent subgroup containing $F(G)$ if and only if $K$ arises as $\bigvee_{p \mid |G|} S_p$
for Sylow subgroups $S_p \in \mathrm{Syl}_p(C_p(G))$. -/
theorem Subgroup.isMaximalNilpotent_and_fittingSubgroup_le_iff {K : Subgroup G} :
    (Subgroup.fittingSubgroup G ≤ K ∧ K.IsMaximalNilpotent) ↔
      ∃ S_p : ∀ p ∈ (Nat.card G).primeFactors, Sylow p (Subgroup.fittingComplCentralizer p G),
        K = ⨆ p : {p // p ∈ (Nat.card G).primeFactors},
          (S_p p.1 p.2 : Subgroup (Subgroup.fittingComplCentralizer p.1 G)).map
            (Subgroup.fittingComplCentralizer p.1 G).subtype := by
  constructor
  · rintro ⟨hFK, hK⟩
    have : Group.IsNilpotent K := hK.1
    let primes := (Nat.card G).primeFactors
    have hex : ∀ p : primes, ∃ P : Sylow p.1 (Subgroup.fittingComplCentralizer p.1 G),
        ((Subgroup.pCore p.1 K).map K.subtype).subgroupOf
          (Subgroup.fittingComplCentralizer p.1 G) ≤ P := fun p ↦ by
      have hp : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
      have : Fact p.1.Prime := ⟨hp⟩
      have hle_Cp := map_pCore_le_fittingComplCentralizer_of_fitting_le hFK hp
      have hp_sub : IsPGroup p.1
          ↥(((Subgroup.pCore p.1 K).map K.subtype).subgroupOf
            (Subgroup.fittingComplCentralizer p.1 G)) :=
        ((Subgroup.isPGroup_pCore p.1 K).map K.subtype).of_equiv
          (Subgroup.subgroupOfEquivOfLe hle_Cp).symm
      exact hp_sub.exists_le_sylow
    let S_p : ∀ p ∈ primes, Sylow p (Subgroup.fittingComplCentralizer p G) :=
      fun p hp ↦ (hex ⟨p, hp⟩).choose
    obtain ⟨_, hS_max, _⟩ := Subgroup.isMaximalNilpotent_biSup_sylow_fittingComplCentralizer S_p
    let S := ⨆ p : primes, (S_p p.1 p.2 : Subgroup _).map
      (Subgroup.fittingComplCentralizer p.1 G).subtype
    have hK_le_S : K ≤ S := by
      have hK_eq : K = ⨆ p ∈ (Nat.card K).primeFactors, (Subgroup.pCore p K).map K.subtype := by
        calc K = (⊤ : Subgroup K).map K.subtype := by rw [Subgroup.map_top, Subgroup.range_subtype]
          _ = (Subgroup.fittingSubgroup K).map K.subtype := by
                rw [Subgroup.fittingSubgroup_eq_top_iff.mpr hK.1]
          _ = ⨆ p ∈ (Nat.card K).primeFactors, (Subgroup.pCore p K).map K.subtype := by
                rw [Subgroup.fittingSubgroup_eq_iSup_pCore]; simp [Subgroup.map_iSup]
      rw [hK_eq]
      refine iSup₂_le fun p hp_K ↦ ?_
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_K
      have hp_G : p ∈ primes := Nat.mem_primeFactors.mpr
        ⟨hp, (Nat.dvd_of_mem_primeFactors hp_K).trans K.card_subgroup_dvd_card, Nat.card_pos.ne'⟩
      have hle_Cp := map_pCore_le_fittingComplCentralizer_of_fitting_le hFK hp
      have hm := Subgroup.map_mono (f := (Subgroup.fittingComplCentralizer p G).subtype)
        (hex ⟨p, hp_G⟩).choose_spec
      rw [Subgroup.map_subgroupOf_eq_of_le hle_Cp] at hm
      exact hm.trans (le_iSup (fun q : primes ↦ (S_p q.1 q.2 : Subgroup _).map
        (Subgroup.fittingComplCentralizer q.1 G).subtype) ⟨p, hp_G⟩)
    exact ⟨S_p, (hK.2 S hS_max.1 hK_le_S).symm⟩
  · rintro ⟨S_p, rfl⟩
    obtain ⟨hF, hmax, _⟩ := Subgroup.isMaximalNilpotent_biSup_sylow_fittingComplCentralizer S_p
    exact ⟨hF, hmax⟩

private lemma exists_simultaneous_conj_sylow_fittingComplCentralizer
    (P Q : ∀ p ∈ (Nat.card G).primeFactors, Sylow p (Subgroup.fittingComplCentralizer p G)) :
    ∃ x : G, ∀ p : {p // p ∈ (Nat.card G).primeFactors},
      MulAut.conj x • ((P p.1 p.2 : Subgroup _).map
        (Subgroup.fittingComplCentralizer p.1 G).subtype) =
      (Q p.1 p.2 : Subgroup _).map (Subgroup.fittingComplCentralizer p.1 G).subtype := by
  classical
  let primes := (Nat.card G).primeFactors
  let T₁ : primes → Subgroup G := fun p ↦ (P p.1 p.2 : Subgroup _).map
    (Subgroup.fittingComplCentralizer p.1 G).subtype
  let T₂ : primes → Subgroup G := fun p ↦ (Q p.1 p.2 : Subgroup _).map
    (Subgroup.fittingComplCentralizer p.1 G).subtype
  have conj_eq_of_norm : ∀ {A : Subgroup G} {g : G},
      g ∈ Subgroup.normalizer (A : Set G) → MulAut.conj g • A = A :=
    fun hg ↦ Subgroup.mem_normalizer_iff_map_conj_eq.mp hg
  suffices step : ∀ s : Finset primes,
      ∃ x ∈ (⨆ p ∈ s, Subgroup.fittingComplCentralizer p.1 G),
        ∀ p ∈ s, MulAut.conj x • T₁ p = T₂ p by
    obtain ⟨x, -, hx⟩ := step Finset.univ
    exact ⟨x, fun p ↦ hx p (Finset.mem_univ p)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1, Subgroup.one_mem _, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | insert q s hqs ih =>
    obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := ih
    have hle_norm : (⨆ p ∈ s, Subgroup.fittingComplCentralizer p.1 G) ≤
        Subgroup.normalizer (T₁ q : Set G) :=
      iSup₂_le fun p hps ↦ Subgroup.fittingComplCentralizer_le_normalizer_sylow_of_ne
        (Nat.prime_of_mem_primeFactors q.2)
        (Subtype.coe_ne_coe.mpr fun h ↦ hqs (h ▸ hps)) (P q.1 q.2)
    have hx₀_norm_q : x₀ ∈ Subgroup.normalizer (T₁ q : Set G) := hle_norm hx₀_mem
    have hq_pr : q.1.Prime := Nat.prime_of_mem_primeFactors q.2
    have : Fact q.1.Prime := ⟨hq_pr⟩
    let C_q := Subgroup.fittingComplCentralizer q.1 G
    obtain ⟨c, hc⟩ := MulAction.exists_smul_eq C_q (P q.1 q.2) (Q q.1 q.2)
    have hc_conj : MulAut.conj (c : G) • T₁ q = T₂ q := by
      have hT₂ : T₂ q = ((c • P q.1 q.2 : Sylow q.1 C_q) : Subgroup C_q).map C_q.subtype :=
        congrArg (fun R : Sylow q.1 C_q ↦ (R : Subgroup C_q).map C_q.subtype) hc.symm
      rw [hT₂, Sylow.coe_subgroup_smul]
      change ((P q.1 q.2 : Subgroup C_q).map C_q.subtype).map (MulAut.conj (c : G)).toMonoidHom =
        ((P q.1 q.2 : Subgroup C_q).map (MulAut.conj c).toMonoidHom).map C_q.subtype
      rw [Subgroup.map_map, Subgroup.map_map]
      exact congrArg (Subgroup.map · _) (by ext y; simp [MulAut.conj_apply])
    refine ⟨(c : G) * x₀, ?_, fun r hr ↦ ?_⟩
    · rw [Finset.iSup_insert]
      exact Subgroup.mul_mem_sup c.2 hx₀_mem
    · rw [map_mul, mul_smul]
      rcases Finset.mem_insert.mp hr with rfl | hrs
      · rw [conj_eq_of_norm hx₀_norm_q, hc_conj]
      · rw [hx₀_eq r hrs]
        have hrq : r.1 ≠ q.1 := Subtype.coe_ne_coe.mpr fun h ↦ hqs (h ▸ hrs)
        exact conj_eq_of_norm (Subgroup.fittingComplCentralizer_le_normalizer_sylow_of_ne
          (Nat.prime_of_mem_primeFactors r.2) hrq (Q r.1 r.2) c.2)

/-- **Mann's injector conjugacy theorem**: in a finite solvable group $G$, any two maximal nilpotent
subgroups containing $F(G)$ are conjugate in $G$. -/
theorem Subgroup.IsMaximalNilpotent.exists_conj_eq_of_fittingSubgroup_le
    {S₁ S₂ : Subgroup G} (hS₁ : S₁.IsMaximalNilpotent) (hF₁ : Subgroup.fittingSubgroup G ≤ S₁)
    (hS₂ : S₂.IsMaximalNilpotent) (hF₂ : Subgroup.fittingSubgroup G ≤ S₂) :
    ∃ x : G, MulAut.conj x • S₁ = S₂ := by
  obtain ⟨P, rfl⟩ := Subgroup.isMaximalNilpotent_and_fittingSubgroup_le_iff.mp ⟨hF₁, hS₁⟩
  obtain ⟨Q, rfl⟩ := Subgroup.isMaximalNilpotent_and_fittingSubgroup_le_iff.mp ⟨hF₂, hS₂⟩
  obtain ⟨x, hx⟩ := exists_simultaneous_conj_sylow_fittingComplCentralizer P Q
  refine ⟨x, ?_⟩
  change Subgroup.map (MulAut.conj x).toMonoidHom _ = _
  rw [Subgroup.map_iSup]
  exact iSup_congr hx

/-- **Mann's intersection theorem (solvable odd-order case)**: if $G$ is a finite solvable group of
odd order and $H \le G$ is a nilpotent subgroup containing $F(G)$, then there exists $x \in G$ such
that $H \cap (x H x^{-1}) = F(G)$. -/
theorem Subgroup.exists_conj_inf_eq_fittingSubgroup_of_isSolvable_odd
    (hodd : Odd (Nat.card G)) {H : Subgroup G} [Group.IsNilpotent H]
    (hFH : Subgroup.fittingSubgroup G ≤ H) :
    ∃ x : G, H ⊓ MulAut.conj x • H = Subgroup.fittingSubgroup G := by
  obtain ⟨S, hHS, hS_max⟩ := Subgroup.exists_le_isMaximalNilpotent (K := H)
  have hFS : Subgroup.fittingSubgroup G ≤ S := hFH.trans hHS
  obtain ⟨P, rfl⟩ := Subgroup.isMaximalNilpotent_and_fittingSubgroup_le_iff.mp ⟨hFS, hS_max⟩
  obtain ⟨_, _, hpCore_S⟩ := Subgroup.isMaximalNilpotent_biSup_sylow_fittingComplCentralizer P
  let primes := (Nat.card G).primeFactors
  let S := ⨆ p : primes, (P p.1 p.2 : Subgroup _).map
    (Subgroup.fittingComplCentralizer p.1 G).subtype
  have hex_Q : ∀ p : primes, ∃ Q_p : Sylow p.1 (Subgroup.fittingComplCentralizer p.1 G),
      ((P p.1 p.2 : Subgroup _).map (Subgroup.fittingComplCentralizer p.1 G).subtype) ⊓
        ((Q_p : Subgroup _).map (Subgroup.fittingComplCentralizer p.1 G).subtype) =
      Subgroup.pCore p.1 G := fun p ↦ by
    have hp : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
    let C_p := Subgroup.fittingComplCentralizer p.1 G
    have hodd_Cp : Odd (Nat.card C_p) := Odd.of_dvd_nat hodd C_p.card_subgroup_dvd_card
    have hcore_Cp : Group.HasSylowCoreIntersectionAt p.1 C_p :=
      Group.hasSylowCoreIntersectionAt_of_isSolvable_odd hodd_Cp hp
    obtain ⟨y, hy⟩ :=
      (Group.hasSylowCoreIntersectionAt_iff_forall_sylow hp).mp hcore_Cp (P p.1 p.2)
    refine ⟨y • P p.1 p.2, ?_⟩
    rw [← Subgroup.map_inf _ _ C_p.subtype C_p.subtype_injective, hy,
      Subgroup.map_pCore_fittingComplCentralizer_eq hp]
  let Q : ∀ p ∈ primes, Sylow p (Subgroup.fittingComplCentralizer p G) :=
    fun p hp ↦ (hex_Q ⟨p, hp⟩).choose
  obtain ⟨x, hx⟩ := exists_simultaneous_conj_sylow_fittingComplCentralizer P Q
  have : Group.IsNilpotent S := hS_max.1
  have hS_inf_le : S ⊓ MulAut.conj x • S ≤ Subgroup.fittingSubgroup G := by
    rw [Subgroup.inf_conj_le_fittingSubgroup_iff_forall_prime_pCore]
    intro p hp
    by_cases hp_G : p ∈ primes
    · have hpS_eq : (Subgroup.pCore p S).map S.subtype =
          (P p hp_G : Subgroup _).map (Subgroup.fittingComplCentralizer p G).subtype :=
        hpCore_S ⟨p, hp_G⟩
      rw [hpS_eq, hx ⟨p, hp_G⟩, (hex_Q ⟨p, hp_G⟩).choose_spec]
    · have : Fact p.Prime := ⟨hp⟩
      have hp_bot : Subgroup.pCore p S = ⊥ := by
        obtain ⟨k, hk⟩ := (Subgroup.isPGroup_pCore p S).exists_card_eq
        rcases eq_or_ne k 0 with rfl | hk0
        · exact Subgroup.card_eq_one.mp (pow_zero p ▸ hk)
        · exfalso
          exact hp_G (Nat.mem_primeFactors.mpr ⟨hp,
            (dvd_pow_self p hk0).trans
              ((hk ▸ (Subgroup.pCore p S).card_subgroup_dvd_card).trans S.card_subgroup_dvd_card),
            Nat.card_pos.ne'⟩)
      rw [hp_bot, Subgroup.map_bot, bot_inf_eq]
      exact bot_le
  refine ⟨x, le_antisymm ?_ ?_⟩
  · exact (inf_le_inf hHS (Subgroup.map_mono hHS)).trans hS_inf_le
  · exact le_inf hFH
      ((Subgroup.Normal.conj_smul_eq_self x (Subgroup.fittingSubgroup G)).symm ▸
        Subgroup.map_mono hFH)

end MannSolvable

/-! ### 3. Under standard Lean axioms `[Nontrivial]` odd-order solvable witness ($C_7 \rtimes C_3$)
-/

section OddOrderWitness

namespace Group

/-- The nonabelian semidirect product $C_7 \rtimes C_3$ of odd order $21$ induced by
`Group.c3ZMod7Action`. -/
abbrev F7SemidirectC3 :=
  SemidirectProduct (Multiplicative (ZMod 7)) (Multiplicative (ZMod 3)) Group.c3ZMod7Action

end Group

private def f7SemidirectC3EquivProd :
    Group.F7SemidirectC3 ≃ Multiplicative (ZMod 7) × Multiplicative (ZMod 3) :=
  ⟨fun x ↦ (x.left, x.right), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private instance instFiniteF7SemidirectC3 : Finite Group.F7SemidirectC3 :=
  Finite.of_equiv _ f7SemidirectC3EquivProd.symm

private lemma natCard_f7SemidirectC3 : Nat.card Group.F7SemidirectC3 = 21 := by
  rw [Nat.card_congr f7SemidirectC3EquivProd, Nat.card_prod,
    Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
    Nat.card_zmod, Nat.card_zmod]

private lemma isSolvable_f7SemidirectC3 : Group.IsSolvable Group.F7SemidirectC3 :=
  Group.isSolvable_of_ker_le_range
    (SemidirectProduct.inl : Multiplicative (ZMod 7) →* Group.F7SemidirectC3)
    (SemidirectProduct.rightHom : Group.F7SemidirectC3 →* Multiplicative (ZMod 3))
    SemidirectProduct.range_inl_eq_ker_rightHom.symm.le

/-- **Under standard Lean axioms `[Nontrivial]` odd-order witness**: `Group.F7SemidirectC3` ($C_7
  \rtimes C_3$)
is a nontrivial, nonabelian, non-nilpotent, finite solvable group of odd order $21$ satisfying
$(*)$. -/
theorem Group.odd_natCard_and_hasSylowCoreIntersection_f7SemidirectC3 :
    Nontrivial Group.F7SemidirectC3 ∧
      Nat.card Group.F7SemidirectC3 = 21 ∧
      Odd (Nat.card Group.F7SemidirectC3) ∧
      ¬ IsMulCommutative Group.F7SemidirectC3 ∧
      ¬ Group.IsNilpotent Group.F7SemidirectC3 ∧
      Group.IsSolvable Group.F7SemidirectC3 ∧
      Group.HasSylowCoreIntersection Group.F7SemidirectC3 := by
  have hcard := natCard_f7SemidirectC3
  have hodd : Odd (Nat.card Group.F7SemidirectC3) := by rw [hcard]; exact ⟨10, rfl⟩
  have hsolv := isSolvable_f7SemidirectC3
  let a : Group.F7SemidirectC3 := SemidirectProduct.inl (Multiplicative.ofAdd 1)
  let b : Group.F7SemidirectC3 := SemidirectProduct.inr (Multiplicative.ofAdd 1)
  have hab_ne : a * b ≠ b * a := by
    intro heq
    have hleft := congrArg SemidirectProduct.left heq
    simp only [a, b, SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, SemidirectProduct.left_inr, SemidirectProduct.right_inr,
      map_one, mul_one, one_mul, Group.c3ZMod7Action_apply] at hleft
    have h1 := Multiplicative.ofAdd.injective hleft
    revert h1; decide
  have hnt : Nontrivial Group.F7SemidirectC3 := ⟨a * b, b * a, hab_ne⟩
  have hnot_comm : ¬ IsMulCommutative Group.F7SemidirectC3 := fun hc ↦
    hab_ne (@mul_comm' Group.F7SemidirectC3 _ hc a b)
  have hnot_nil : ¬ Group.IsNilpotent Group.F7SemidirectC3 := fun hnil ↦ by
    have ha7 : a ^ 7 = 1 := by
      rw [← map_pow]
      have h0 : (Multiplicative.ofAdd (1 : ZMod 7)) ^ 7 = 1 := by
        rw [← ofAdd_nsmul]; decide
      rw [h0, map_one]
    have hb3 : b ^ 3 = 1 := by
      rw [← map_pow]
      have h0 : (Multiplicative.ofAdd (1 : ZMod 3)) ^ 3 = 1 := by
        rw [← ofAdd_nsmul]; decide
      rw [h0, map_one]
    have hcop : (orderOf a).Coprime (orderOf b) :=
      Nat.Coprime.coprime_dvd_left (orderOf_dvd_of_pow_eq_one ha7)
        (Nat.Coprime.coprime_dvd_right (orderOf_dvd_of_pow_eq_one hb3) (by decide))
    exact hab_ne (Group.IsNilpotent.commute_of_orderOf_coprime hcop).eq
  exact ⟨hnt, hcard, hodd, hnot_comm, hnot_nil, hsolv,
    @Group.hasSylowCoreIntersection_of_isSolvable_odd Group.F7SemidirectC3 _ _ hsolv hodd⟩

/-- **Under standard Lean axioms active Bialostocki witness on $C_7 \rtimes C_3$**: the complement
$H = \mathrm{inr}(C_3) \le C_7 \rtimes C_3$ is a nontrivial, non-normal, nilpotent Hall
$\{3\}$-subgroup with $O_{\{3\}}(C_7 \rtimes C_3) = \bot$ and
$H \cap (x H x^{-1}) = \bot$ for some $x \in C_7 \rtimes C_3$. -/
theorem Subgroup.bialostocki_witness_f7SemidirectC3 :
    let H : Subgroup Group.F7SemidirectC3 :=
      (SemidirectProduct.inr : Multiplicative (ZMod 3) →* Group.F7SemidirectC3).range
    H ≠ ⊥ ∧
      ¬ H.Normal ∧
      Group.IsNilpotent H ∧
      H.IsHallPiSubgroup {3} ∧
      Subgroup.piCore {3} Group.F7SemidirectC3 = ⊥ ∧
      ∃ x : Group.F7SemidirectC3, H ⊓ MulAut.conj x • H = ⊥ := by
  let inrHom : Multiplicative (ZMod 3) →* Group.F7SemidirectC3 := SemidirectProduct.inr
  let H : Subgroup Group.F7SemidirectC3 := inrHom.range
  have hsolv := isSolvable_f7SemidirectC3
  have hcardG := natCard_f7SemidirectC3
  have hodd : Odd (Nat.card Group.F7SemidirectC3) := by rw [hcardG]; exact ⟨10, rfl⟩
  let eH : Multiplicative (ZMod 3) ≃* H := MonoidHom.ofInjective SemidirectProduct.inr_injective
  have hcardH : Nat.card H = 3 := by
    rw [Nat.card_congr eH.symm.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hindH : H.index = 7 := by
    have hm := H.card_mul_index
    rw [hcardH, hcardG] at hm; omega
  have hH_ne : H ≠ ⊥ := fun hb ↦ by
    have h1 : Nat.card H = 1 := hb ▸ Subgroup.card_bot
    omega
  have hH_nil : Group.IsNilpotent H := (Group.isNilpotent_congr eH).mp CommGroup.isNilpotent
  have hH_hall : H.IsHallPiSubgroup {3} := by
    rw [Subgroup.isHallPiSubgroup_iff_of_finite]
    refine ⟨isPiGroup_iff_prime_dvd_card.mpr fun p hp hdvd ↦ ?_, fun p _ hp3 ↦ ?_⟩
    · rw [hcardH] at hdvd
      exact Set.mem_singleton_iff.mpr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hdvd)
    · rw [Set.mem_singleton_iff.mp hp3, hindH]; decide
  have hH_not_norm : ¬ H.Normal := fun hHn ↦ by
    let a : Group.F7SemidirectC3 := SemidirectProduct.inl (Multiplicative.ofAdd 1)
    let b : Group.F7SemidirectC3 := SemidirectProduct.inr (Multiplicative.ofAdd 1)
    have hconj : a * b * a⁻¹ ∈ H := hHn.conj_mem b ⟨Multiplicative.ofAdd 1, rfl⟩ a
    obtain ⟨c, hc⟩ := hconj
    have hc' : a * b = inrHom c * a := eq_mul_of_mul_inv_eq hc.symm
    have hl := congrArg SemidirectProduct.left hc'
    have hr := congrArg SemidirectProduct.right hc'
    simp only [inrHom, a, b, SemidirectProduct.right_inr, SemidirectProduct.mul_right,
      SemidirectProduct.right_inl, one_mul, mul_one] at hr
    subst hr
    simp only [inrHom, a, b, SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, SemidirectProduct.left_inr, SemidirectProduct.right_inr,
      map_one, mul_one, one_mul, Group.c3ZMod7Action_apply] at hl
    have hl' := Multiplicative.ofAdd.injective hl
    revert hl'; decide
  have hpi3_bot : Subgroup.piCore {3} Group.F7SemidirectC3 = ⊥ := by
    have hle : Subgroup.piCore {3} Group.F7SemidirectC3 ≤ H :=
      hH_hall.normalCore_eq_piCore.symm.le.trans H.normalCore_le
    have hdvd : Nat.card ↥(Subgroup.piCore {3} Group.F7SemidirectC3) ∣ 3 := by
      conv_rhs => rw [← hcardH]
      exact Subgroup.card_dvd_of_injective (Subgroup.inclusion hle)
        (Subgroup.inclusion_injective hle)
    rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3
    · exact Subgroup.card_eq_one.mp h1
    · exfalso
      have heq : Subgroup.piCore {3} Group.F7SemidirectC3 = H :=
        Subgroup.eq_of_le_of_card_ge hle (hcardH.trans h3.symm).le
      exact hH_not_norm (heq ▸ inferInstance)
  obtain ⟨x, hx⟩ := @Subgroup.IsHallPiSubgroup.exists_conj_inf_eq_piCore_of_isSolvable_odd
    Group.F7SemidirectC3 _ _ hsolv hodd {3} H hH_nil hH_hall
  rw [hpi3_bot] at hx
  exact ⟨hH_ne, hH_not_norm, hH_nil, hH_hall, hpi3_bot, x, hx⟩

end OddOrderWitness

/-! ### 4. Unconditional odd-order corollaries via the Feit–Thompson Odd Order Theorem -/

section FeitThompsonCorollaries

/-- **Bialostocki's theorem**: in any finite group $G$ of odd order, every nilpotent Hall
$\pi$-subgroup $H \le G$ admits $x \in G$ such that $H \cap (x H x^{-1}) = O_\pi(G)$. -/
@[megatheorem_corollary]
theorem Subgroup.IsHallPiSubgroup.exists_conj_inf_eq_piCore_of_odd
    {G : Type u} [Group G] [Finite G] (hodd : Odd (Nat.card G))
    {π : Set ℕ} {H : Subgroup G} [Group.IsNilpotent H] (hH : H.IsHallPiSubgroup π) :
    ∃ x : G, H ⊓ MulAut.conj x • H = Subgroup.piCore π G := by
  have : Group.IsSolvable G := Group.isSolvable_of_odd_natCard hodd
  exact hH.exists_conj_inf_eq_piCore_of_isSolvable_odd hodd

/-- `IsHallSubgroup` form of Bialostocki's theorem for finite groups of odd order: every nilpotent
Hall subgroup $H \le G$ admits $x \in G$ such that $H \cap (x H x^{-1}) = \mathrm{Core}_G(H)$. -/
@[megatheorem_corollary]
theorem Subgroup.IsHallSubgroup.exists_conj_inf_eq_normalCore_of_odd
    {G : Type u} [Group G] [Finite G] (hodd : Odd (Nat.card G))
    {H : Subgroup G} [Group.IsNilpotent H] (hH : H.IsHallSubgroup) :
    ∃ x : G, H ⊓ MulAut.conj x • H = H.normalCore := by
  have : Group.IsSolvable G := Group.isSolvable_of_odd_natCard hodd
  exact hH.exists_conj_inf_eq_normalCore_of_isSolvable_odd hodd

/-- **Itô's theorem at a prime $p$**: every finite group of odd order satisfies $(*)_p$ for any
prime $p$. -/
@[megatheorem_corollary]
theorem Group.hasSylowCoreIntersectionAt_of_odd
    {G : Type u} [Group G] [Finite G] (hodd : Odd (Nat.card G)) {p : ℕ} (hp : p.Prime) :
    Group.HasSylowCoreIntersectionAt p G := by
  have : Group.IsSolvable G := Group.isSolvable_of_odd_natCard hodd
  exact Group.hasSylowCoreIntersectionAt_of_isSolvable_odd hodd hp

/-- **Itô's theorem**: every finite group of odd order satisfies the Sylow core-intersection
property $(*)$. -/
@[megatheorem_corollary]
theorem Group.hasSylowCoreIntersection_of_odd
    {G : Type u} [Group G] [Finite G] (hodd : Odd (Nat.card G)) :
    Group.HasSylowCoreIntersection G :=
  fun _ hp ↦ Group.hasSylowCoreIntersectionAt_of_odd hodd hp

/-- **Mann's intersection theorem**: in any finite group $G$ of odd order, every nilpotent subgroup
$H \le G$ containing $F(G)$ admits $x \in G$ such that $H \cap (x H x^{-1}) = F(G)$. -/
@[megatheorem_corollary]
theorem Subgroup.exists_conj_inf_eq_fittingSubgroup_of_odd
    {G : Type u} [Group G] [Finite G] (hodd : Odd (Nat.card G))
    {H : Subgroup G} [Group.IsNilpotent H] (hFH : Subgroup.fittingSubgroup G ≤ H) :
    ∃ x : G, H ⊓ MulAut.conj x • H = Subgroup.fittingSubgroup G := by
  have : Group.IsSolvable G := Group.isSolvable_of_odd_natCard hodd
  exact Subgroup.exists_conj_inf_eq_fittingSubgroup_of_isSolvable_odd hodd hFH

/-- By Itô's theorem (`Group.hasSylowCoreIntersection_of_odd`),
`Group.CoreSylowSynchronizationConjecture` implies `Group.OddOrderNilpotentFittingConjecture`. -/
@[megatheorem_corollary]
theorem Group.oddOrderNilpotentFittingConjecture_of_coreSylowSynchronizationConjecture
    (h : Group.CoreSylowSynchronizationConjecture.{u}) :
    Group.OddOrderNilpotentFittingConjecture.{u} :=
  fun G _ _ hodd H _ ↦
    Group.exists_conj_inf_le_fittingSubgroup_of_coreSylowSynchronizationFor
      (h G (Group.hasSylowCoreIntersection_of_odd hodd)) H

/-- `Group.SylowSynchronizationConjecture` implies `Group.OddOrderNilpotentFittingConjecture`. -/
@[megatheorem_corollary]
theorem Group.oddOrderNilpotentFittingConjecture_of_sylowSynchronizationConjecture
    (h : Group.SylowSynchronizationConjecture.{u}) :
    Group.OddOrderNilpotentFittingConjecture.{u} :=
  Group.oddOrderNilpotentFittingConjecture_of_coreSylowSynchronizationConjecture
    (Group.coreSylowSynchronizationConjecture_of_sylowSynchronizationConjecture h)

end FeitThompsonCorollaries
