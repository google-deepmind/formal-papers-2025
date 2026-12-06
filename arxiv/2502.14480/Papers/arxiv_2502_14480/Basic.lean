module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Loukaki, "Groups with 5 nontrivial
   conjugacy classes of non self-normalizing subgroups are solvable", arXiv:2502.14480,
   https://arxiv.org/abs/2502.14480, DOI: https://doi.org/10.1007/s00025-025-02560-w. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.LatticeNormalReflection.NonSelfNormalizing
public import PaperLib.GroupTheory.Solvable.DerivedLength
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.ZGroup

import PaperLib.GroupTheory.Finite.PCriterion
import PaperLib.GroupTheory.Finite.UpperPSeries
import PaperLib.GroupTheory.LatticeNormalReflection.ClassCountBounds
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import TauCeti.RepresentationTheory.CharacterTable.Solvable

/-!
# Basic Definitions, Quotient Bounds, $\mathcal{D}_0$ Characterization, and Normal Subgroups

This module formalizes the preliminary definitions, quotient inequalities, characterization of
$\mathcal{D}_0$, and normal-subgroup case analysis for Maria Loukaki's paper *"Groups with 5
nontrivial conjugacy classes of non self-normalizing subgroups are solvable"*, proved under
standard Lean axioms.

## Main declarations

- **Z-group derived length**: `isZGroup_isMetabelian`, `isZGroup_derivedLength_le_two`.
- **Quotient decomposition bounds**: `lemma_D_quotient_add`, `lemma_D_quotient`.
- **Characterization of $\mathcal{D}_0$**: `prop_D0_counterexample_punit`, `prop_D0_iff`,
  `prop_D0_iff_isCyclic_and_prime`.
- **Equality case $\mathcal{D}(G/N) = \mathcal{D}(G) - 1$**:
  `lemma_D_quotient_eq_sub_one_counterexample`, `lemma_D_quotient_eq_sub_one`,
  `lemma_D_quotient_eq_sub_one_witness`.
- **Proper normal subgroups in $\mathcal{D}_5$**: `remark_normal_cases`.

## Source correspondence

- `main.tex` (lines 108–155):
  - Notation $\mathcal{D}(G)$, $\mathcal{D}_G(N)$, and $\varpi(G)$:
    `Group.nonSelfNormalizingClassCount`, `Group.nonSelfNormalizingClassCountIn`, and
    `(Nat.card G).primeFactors`.
  - `Lem:D(G/N)`: `lemma_D_quotient_add`, `lemma_D_quotient`.
  - `Prop:D_{0-4}`, first bullet: `prop_D0_counterexample_punit` (trivial group erratum),
    `prop_D0_iff`, `prop_D0_iff_isCyclic_and_prime`.
  - `Lem:D(G/N)=D(G)-1`: `lemma_D_quotient_eq_sub_one_counterexample` ($N = G$ erratum),
    `lemma_D_quotient_eq_sub_one`, `lemma_D_quotient_eq_sub_one_witness`.
  - `Rem:NnormalG`: `remark_normal_cases` and Z-group derived length bounds.

## Formalization Notes

See `README.md#formalization-notes` for the `PUnit` nontriviality guard on
`Prop:D_{0-4}` (bullet 1) and the `N ≠ ⊥, ⊤` guards on `Lem:D(G/N)=D(G)-1`.
-/

public section

namespace Papers.arxiv_2502_14480

open scoped Pointwise

/-! ### 1. Z-Groups and Derived Length -/

/-- Every finite Z-group is metabelian, since its commutator subgroup is cyclic. -/
theorem isZGroup_isMetabelian {G : Type*} [Group G] [Finite G] (hZ : IsZGroup G) :
    Group.IsMetabelian G := by
  have hcyc : IsCyclic (_root_.commutator G) := IsZGroup.isCyclic_commutator G
  exact Group.isMetabelian_iff_isMulCommutative_commutator.mpr inferInstance

/-- Every finite Z-group has derived length at most `2`. -/
theorem isZGroup_derivedLength_le_two {G : Type*} [Group G] [Finite G] (hZ : IsZGroup G) :
    Group.derivedLength G ≤ 2 := by
  have hMet : Group.IsMetabelian G := isZGroup_isMetabelian hZ
  exact Group.derivedLength_le_two_iff_isMetabelian.mpr hMet

/-! ### 2. Quotient Decomposition Bounds -/

/-- Additive quotient decomposition bound for a proper nontrivial normal subgroup `N` of a finite
group `G`: $|\mathcal{D}(G/N)| + |\mathcal{D}_G(N)| + 1 \le |\mathcal{D}(G)|$. -/
theorem lemma_D_quotient_add {G : Type*} [Group G] [Finite G] {N : Subgroup G} [N.Normal]
    (hbot : N ≠ ⊥) (htop : N ≠ ⊤) :
    Group.nonSelfNormalizingClassCount (G ⧸ N) + Group.nonSelfNormalizingClassCountIn N + 1 ≤
      Group.nonSelfNormalizingClassCount G :=
  Group.nonSelfNormalizingClassCount_quotient_add_countIn_add_one_le hbot htop

/-- Subtraction form of the quotient decomposition bound for a proper nontrivial normal subgroup `N`
of a finite group `G`. -/
theorem lemma_D_quotient {G : Type*} [Group G] [Finite G] {N : Subgroup G} [N.Normal]
    (hbot : N ≠ ⊥) (htop : N ≠ ⊤) :
    Group.nonSelfNormalizingClassCount (G ⧸ N) ≤
      Group.nonSelfNormalizingClassCount G - Group.nonSelfNormalizingClassCountIn N - 1 ∧
    Group.nonSelfNormalizingClassCount G - Group.nonSelfNormalizingClassCountIn N - 1 ≤
      Group.nonSelfNormalizingClassCount G - 1 := by
  have h := lemma_D_quotient_add hbot htop
  omega

/-! ### 3. Characterization of $\mathcal{D}_0$ -/

/-- The trivial group `PUnit` satisfies $|\mathcal{D}(\mathrm{PUnit})| = 0$ while its order is
not prime, witnessing the necessity of `[Nontrivial G]` in the $\mathcal{D}_0$ equivalence. -/
theorem prop_D0_counterexample_punit :
    Group.nonSelfNormalizingClassCount PUnit = 0 ∧ ¬ (Nat.card PUnit).Prime := by
  refine ⟨Group.nonSelfNormalizingClassCount_eq_zero_of_subsingleton, ?_⟩
  rw [Nat.card_unique]
  exact Nat.not_prime_one

/-- A nontrivial finite group `G` satisfies $|\mathcal{D}(G)| = 0$ if and only if $|G|$ is
prime. -/
theorem prop_D0_iff {G : Type*} [Group G] [Finite G] [Nontrivial G] :
    Group.nonSelfNormalizingClassCount G = 0 ↔ (Nat.card G).Prime := by
  constructor
  · intro hD
    have hgt1 : 1 < Nat.card G := Finite.one_lt_card
    let p : ℕ := (Nat.card G).minFac
    have hp : p.Prime := Nat.minFac_prime hgt1.ne'
    have : Fact p.Prime := ⟨hp⟩
    have hpdvd : p ∣ Nat.card G := Nat.minFac_dvd (Nat.card G)
    obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
    have hP_ne_bot : (P : Subgroup G) ≠ ⊥ := P.ne_bot_of_dvd_card hpdvd
    obtain ⟨a, ha_card⟩ := P.isPGroup.exists_card_eq
    have ha_pos : 1 ≤ a := by
      have h1 : 1 < Nat.card (P : Subgroup G) :=
        (Subgroup.one_lt_card_iff_ne_bot (P : Subgroup G)).mpr hP_ne_bot
      rw [ha_card] at h1
      by_contra ha0
      have ha_zero : a = 0 := by omega
      simp [ha_zero] at h1
    have hle : a - 1 ≤ Group.nonSelfNormalizingClassCount G :=
      P.isPGroup.card_sub_one_le_nonSelfNormalizingClassCount_of_le ha_pos ha_card
    have ha1 : a = 1 := by omega
    have hP_card : Nat.card (P : Subgroup G) = p := by
      rw [ha_card, ha1, pow_one]
    have hP_cyc : IsCyclic P := isCyclic_of_prime_card (by simpa using hP_card)
    have hmin : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → p ≤ q :=
      fun q hq hqdvd ↦ Nat.minFac_le_of_dvd hq.two_le hqdvd
    have hpNil : Group.IsPNilpotent p G :=
      Group.isPNilpotent_of_isCyclic_sylow_minFac hp hmin ⟨P, hP_cyc⟩
    obtain ⟨K, hK_norm, hK_pi, hK_comp⟩ :=
      (Group.isPNilpotent_iff_exists_normal_isComplement'_sylow hp).mp hpNil
    have hK_ndvd : ¬ p ∣ Nat.card K := by
      intro hpk
      have hmem := (isPiGroup_iff_prime_dvd_card.mp hK_pi) p hp hpk
      exact hmem rfl
    have hK_top : K ≠ ⊤ := by
      intro htop
      apply hK_ndvd
      rw [htop, Subgroup.card_top]
      exact hpdvd
    have hK_bot : K = ⊥ := by
      by_contra hbot
      have hsn : K.IsSelfNormalizing :=
        (Group.nonSelfNormalizingClassCount_eq_zero_iff.mp hD) K hbot
      exact Subgroup.normal_not_isSelfNormalizing_of_ne_top hK_top hsn
    have hmul : Nat.card K * Nat.card (P : Subgroup G) = Nat.card G :=
      (hK_comp P).card_mul_card
    have hcard_eq : Nat.card G = p := by
      rw [hK_bot, Subgroup.card_bot, one_mul, hP_card] at hmul
      exact hmul.symm
    rwa [hcard_eq]
  · intro hp
    exact Group.nonSelfNormalizingClassCount_eq_zero_of_natCard_prime hp rfl

/-- A nontrivial finite group `G` satisfies $|\mathcal{D}(G)| = 0$ if and only if `G` is cyclic
of prime order. -/
theorem prop_D0_iff_isCyclic_and_prime {G : Type*} [Group G] [Finite G] [Nontrivial G] :
    Group.nonSelfNormalizingClassCount G = 0 ↔ IsCyclic G ∧ (Nat.card G).Prime := by
  rw [prop_D0_iff]
  refine ⟨fun hp ↦ ⟨?_, hp⟩, fun h ↦ h.2⟩
  have : Fact (Nat.card G).Prime := ⟨hp⟩
  exact isCyclic_of_prime_card rfl

/-! ### 4. The Equality $\mathcal{D}(G/N) = \mathcal{D}(G) - 1$ and $C_4$ Analysis -/

private lemma natCard_multiplicative_zmod_four :
    Nat.card (Multiplicative (ZMod 4)) = 4 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private noncomputable def zmod4OrderTwoSubgroup : Subgroup (Multiplicative (ZMod 4)) :=
  Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4))

private lemma natCard_zmod4OrderTwoSubgroup :
    Nat.card zmod4OrderTwoSubgroup = 2 := by
  have hne : Multiplicative.ofAdd (2 : ZMod 4) ≠ 1 := by decide
  have hsq : (Multiplicative.ofAdd (2 : ZMod 4)) ^ 2 = 1 := by decide
  have hord : orderOf (Multiplicative.ofAdd (2 : ZMod 4)) = 2 := by
    have hdvd : orderOf (Multiplicative.ofAdd (2 : ZMod 4)) ∣ 2 :=
      orderOf_dvd_iff_pow_eq_one.mpr hsq
    have hne1 : orderOf (Multiplicative.ofAdd (2 : ZMod 4)) ≠ 1 :=
      mt orderOf_eq_one_iff.mp hne
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
    · exact absurd h1 hne1
    · exact h2
  rw [zmod4OrderTwoSubgroup, Nat.card_zpowers, hord]

private lemma zmod4OrderTwoSubgroup_ne_bot : zmod4OrderTwoSubgroup ≠ ⊥ := by
  rw [← Subgroup.one_lt_card_iff_ne_bot, natCard_zmod4OrderTwoSubgroup]
  decide

private lemma zmod4OrderTwoSubgroup_ne_top : zmod4OrderTwoSubgroup ≠ ⊤ := by
  intro htop
  have hc := congrArg (fun H : Subgroup (Multiplicative (ZMod 4)) ↦ Nat.card H) htop
  rw [natCard_zmod4OrderTwoSubgroup, Subgroup.card_top,
    natCard_multiplicative_zmod_four] at hc
  omega

private lemma zmod4_subgroup_eq_orderTwo {H : Subgroup (Multiplicative (ZMod 4))}
    (hbot : H ≠ ⊥) (htop : H ≠ ⊤) : H = zmod4OrderTwoSubgroup := by
  have hdvd : Nat.card H ∣ 4 := by
    simpa [natCard_multiplicative_zmod_four] using Subgroup.card_subgroup_dvd_card H
  have hgt1 : 1 < Nat.card H := (Subgroup.one_lt_card_iff_ne_bot H).mpr hbot
  have hne4 : Nat.card H ≠ 4 := fun h4 ↦
    htop (Subgroup.eq_top_of_card_eq H (h4.trans natCard_multiplicative_zmod_four.symm))
  have hle4 : Nat.card H ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  have hcard2 : Nat.card H = 2 := by
    have hmod : 4 % Nat.card H = 0 := Nat.mod_eq_zero_of_dvd hdvd
    interval_cases h : Nat.card H <;> simp_all
  have : Nontrivial H := (Subgroup.nontrivial_iff_ne_bot H).mpr hbot
  obtain ⟨⟨x, hx⟩, hne1⟩ := exists_ne (1 : H)
  have hxne1 : x ≠ 1 := fun h1 ↦ hne1 (Subtype.ext h1)
  have hxsq : x ^ 2 = 1 := by
    let _ := Fintype.ofFinite H
    have hp : (⟨x, hx⟩ : H) ^ Fintype.card H = 1 := pow_card_eq_one
    rw [← Nat.card_eq_fintype_card, hcard2] at hp
    simpa using congrArg Subtype.val hp
  have hx2 : x = Multiplicative.ofAdd (2 : ZMod 4) := by
    have hadd_ne : Multiplicative.toAdd x ≠ (0 : ZMod 4) := by
      intro h0
      exact hxne1 (by simpa using congrArg Multiplicative.ofAdd h0)
    have hadd_sq : Multiplicative.toAdd x + Multiplicative.toAdd x = (0 : ZMod 4) := by
      have hmul : x * x = 1 := by simpa [sq] using hxsq
      simpa using congrArg Multiplicative.toAdd hmul
    have hZ : ∀ a : ZMod 4, a ≠ 0 → a + a = 0 → a = 2 := by decide
    have heq := hZ (Multiplicative.toAdd x) hadd_ne hadd_sq
    exact congrArg Multiplicative.ofAdd heq
  have hmem : Multiplicative.ofAdd (2 : ZMod 4) ∈ H := hx2 ▸ hx
  have hle : zmod4OrderTwoSubgroup ≤ H := Subgroup.zpowers_le.mpr hmem
  exact (Subgroup.eq_of_le_of_card_ge hle
    (by rw [natCard_zmod4OrderTwoSubgroup, hcard2])).symm

private lemma isSelfNormalizing_iff_eq_top_of_comm {G : Type*} [CommGroup G]
    (H : Subgroup G) : H.IsSelfNormalizing ↔ H = ⊤ :=
  ⟨fun h ↦ h.eq_top_of_normal, fun h ↦ h ▸ Subgroup.isSelfNormalizing_top⟩

private lemma orbit_eq_singleton_of_comm {G : Type*} [CommGroup G] (H : Subgroup G) :
    MulAction.orbit (ConjAct G) H = {H} := by
  ext K
  rw [Set.mem_singleton_iff, Subgroup.mem_conjAct_orbit_iff_exists_mulAut_conj]
  constructor
  · rintro ⟨g, rfl⟩
    ext x
    simp
  · intro hK
    exact ⟨1, by simp [hK]⟩

private lemma nonSelfNormalizingClassCount_zmod4 :
    Group.nonSelfNormalizingClassCount (Multiplicative (ZMod 4)) = 1 := by
  rw [Group.nonSelfNormalizingClassCount_def]
  have hsub : Group.nonSelfNormalizingSubgroups (Multiplicative (ZMod 4)) =
      {zmod4OrderTwoSubgroup} := by
    ext H
    rw [Group.mem_nonSelfNormalizingSubgroups_iff, Set.mem_singleton_iff,
      isSelfNormalizing_iff_eq_top_of_comm]
    constructor
    · rintro ⟨hbot, htop⟩
      exact zmod4_subgroup_eq_orderTwo hbot htop
    · rintro rfl
      exact ⟨zmod4OrderTwoSubgroup_ne_bot, zmod4OrderTwoSubgroup_ne_top⟩
  have hcls : Group.nonSelfNormalizingConjClasses (Multiplicative (ZMod 4)) =
      {{zmod4OrderTwoSubgroup}} := by
    rw [Group.nonSelfNormalizingConjClasses_def, hsub, Set.image_singleton,
      orbit_eq_singleton_of_comm]
  rw [hcls, Nat.card_coe_set_eq, Set.ncard_singleton]

private lemma nonSelfNormalizingClassCountIn_top_zmod4 :
    Group.nonSelfNormalizingClassCountIn (⊤ : Subgroup (Multiplicative (ZMod 4))) = 1 := by
  rw [Group.nonSelfNormalizingClassCountIn_def]
  have hsub : Group.nonSelfNormalizingSubgroupsIn (⊤ : Subgroup (Multiplicative (ZMod 4))) =
      {zmod4OrderTwoSubgroup} := by
    ext H
    rw [Group.mem_nonSelfNormalizingSubgroupsIn_iff, Set.mem_singleton_iff,
      isSelfNormalizing_iff_eq_top_of_comm]
    constructor
    · rintro ⟨hbot, hlt, htop⟩
      exact zmod4_subgroup_eq_orderTwo hbot htop
    · rintro rfl
      exact ⟨zmod4OrderTwoSubgroup_ne_bot, lt_top_iff_ne_top.mpr zmod4OrderTwoSubgroup_ne_top,
        zmod4OrderTwoSubgroup_ne_top⟩
  have hcls : Group.nonSelfNormalizingConjClassesIn (⊤ : Subgroup (Multiplicative (ZMod 4))) =
      {{zmod4OrderTwoSubgroup}} := by
    rw [Group.nonSelfNormalizingConjClassesIn_def, hsub, Set.image_singleton,
      orbit_eq_singleton_of_comm]
  rw [hcls, Nat.card_coe_set_eq, Set.ncard_singleton]

/-- Counterexample showing that `N ≠ ⊤` is essential in the equality criterion
$|\mathcal{D}(G/N)| = |\mathcal{D}(G)| - 1$: taking $G = C_4$ and $N = G$ yields
$|\mathcal{D}(G/N)| = 0 = |\mathcal{D}(G)| - 1$ while $|\mathcal{D}_G(N)| = |\mathcal{D}(N)| = 1$
and $|N| = 4$ is composite. -/
theorem lemma_D_quotient_eq_sub_one_counterexample :
    let N : Subgroup (Multiplicative (ZMod 4)) := ⊤
    N.Normal ∧
      (Group.nonSelfNormalizingClassCount (Multiplicative (ZMod 4) ⧸ N) : ℤ) =
        (Group.nonSelfNormalizingClassCount (Multiplicative (ZMod 4)) : ℤ) - 1 ∧
      Group.nonSelfNormalizingClassCountIn N ≠ 0 ∧
      Group.nonSelfNormalizingClassCount N ≠ 0 ∧
      ¬ (Nat.card N).Prime := by
  intro N
  have hN_norm : N.Normal := inferInstance
  have hsub : Subsingleton (Multiplicative (ZMod 4) ⧸ N) := by
    change Subsingleton (Multiplicative (ZMod 4) ⧸ (⊤ : Subgroup (Multiplicative (ZMod 4))))
    exact QuotientGroup.subsingleton_quotient_top
  have hq : Group.nonSelfNormalizingClassCount (Multiplicative (ZMod 4) ⧸ N) = 0 :=
    Group.nonSelfNormalizingClassCount_eq_zero_of_subsingleton
  have hG : Group.nonSelfNormalizingClassCount (Multiplicative (ZMod 4)) = 1 :=
    nonSelfNormalizingClassCount_zmod4
  have hIn : Group.nonSelfNormalizingClassCountIn N = 1 :=
    nonSelfNormalizingClassCountIn_top_zmod4
  have hN : Group.nonSelfNormalizingClassCount N = 1 := by
    rw [Group.nonSelfNormalizingClassCount_congr (Subgroup.topEquiv), hG]
  have hcard : Nat.card N = 4 := by
    change Nat.card (⊤ : Subgroup (Multiplicative (ZMod 4))) = 4
    rw [Subgroup.card_top, natCard_multiplicative_zmod_four]
  refine ⟨hN_norm, ?_, ?_, ?_, ?_⟩
  · rw [hq, hG]
    norm_num
  · omega
  · omega
  · rw [hcard]
    decide

/-- If a proper nontrivial normal subgroup $N \trianglelefteq G$ of a finite group `G` satisfies
$|\mathcal{D}(G/N)| = |\mathcal{D}(G)| - 1$, then $|\mathcal{D}_G(N)| = |\mathcal{D}(N)| = 0$
and $N$ is cyclic of prime order. -/
theorem lemma_D_quotient_eq_sub_one {G : Type*} [Group G] [Finite G] {N : Subgroup G}
    [N.Normal] (hbot : N ≠ ⊥) (htop : N ≠ ⊤)
    (hEq : Group.nonSelfNormalizingClassCount (G ⧸ N) =
      Group.nonSelfNormalizingClassCount G - 1) :
    Group.nonSelfNormalizingClassCountIn N = 0 ∧
      Group.nonSelfNormalizingClassCount N = 0 ∧
      IsCyclic N ∧ (Nat.card N).Prime := by
  have hadd := lemma_D_quotient_add hbot htop
  have hIn : Group.nonSelfNormalizingClassCountIn N = 0 := by omega
  have hN : Group.nonSelfNormalizingClassCount N = 0 :=
    Group.nonSelfNormalizingClassCount_eq_zero_of_nonSelfNormalizingClassCountIn_eq_zero hIn
  have : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hbot
  obtain ⟨hcyc, hprime⟩ := prop_D0_iff_isCyclic_and_prime.mp hN
  exact ⟨hIn, hN, hcyc, hprime⟩

/-- Non-vacuity witness for `lemma_D_quotient_eq_sub_one`, exhibited by the order-$2$ subgroup
of `Multiplicative (ZMod 4)`. -/
theorem lemma_D_quotient_eq_sub_one_witness :
    ∃ N : Subgroup (Multiplicative (ZMod 4)),
      N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ ∧
      Group.nonSelfNormalizingClassCount (Multiplicative (ZMod 4) ⧸ N) =
        Group.nonSelfNormalizingClassCount (Multiplicative (ZMod 4)) - 1 ∧
      Group.nonSelfNormalizingClassCountIn N = 0 ∧
      Group.nonSelfNormalizingClassCount N = 0 ∧
      IsCyclic N ∧ (Nat.card N).Prime := by
  let N := zmod4OrderTwoSubgroup
  have hN_norm : N.Normal := inferInstance
  have hbot : N ≠ ⊥ := zmod4OrderTwoSubgroup_ne_bot
  have htop : N ≠ ⊤ := zmod4OrderTwoSubgroup_ne_top
  have hq_card : Nat.card (Multiplicative (ZMod 4) ⧸ N) = 2 := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup N
    rw [natCard_multiplicative_zmod_four, natCard_zmod4OrderTwoSubgroup] at hmul
    omega
  have hq : Group.nonSelfNormalizingClassCount (Multiplicative (ZMod 4) ⧸ N) = 0 :=
    Group.nonSelfNormalizingClassCount_eq_zero_of_natCard_prime Nat.prime_two hq_card
  have hEq : Group.nonSelfNormalizingClassCount (Multiplicative (ZMod 4) ⧸ N) =
      Group.nonSelfNormalizingClassCount (Multiplicative (ZMod 4)) - 1 := by
    rw [hq, nonSelfNormalizingClassCount_zmod4]
  obtain ⟨hIn, hN, hcyc, hp⟩ := lemma_D_quotient_eq_sub_one hbot htop hEq
  exact ⟨N, hN_norm, hbot, htop, hEq, hIn, hN, hcyc, hp⟩

/-! ### 5. Proper Normal Subgroups of Groups in $\mathcal{D}_5$ -/

private lemma padicValNat_eq_factorization {n p : ℕ} (hp : p.Prime) :
    padicValNat p n = n.factorization p := by
  rw [Nat.padicValNat_def, Nat.multiplicity_eq_factorization hp]

private lemma prod_primeFactors_padicValNat {n : ℕ} (hn : n ≠ 0) :
    n = ∏ p ∈ n.primeFactors, p ^ padicValNat p n := by
  have h := Nat.prod_primeFactors_pow_factorization hn
  refine h.trans (Finset.prod_congr rfl fun p hp ↦ ?_)
  rw [padicValNat_eq_factorization (Nat.prime_of_mem_primeFactors hp)]

private lemma one_le_padicValNat_of_mem_primeFactors {n p : ℕ} (hn : n ≠ 0)
    (hp : p ∈ n.primeFactors) : 1 ≤ padicValNat p n := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  rw [padicValNat_eq_factorization hp_prime]
  exact hp_prime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)

private lemma isZGroup_case_of_forall_padicValNat_le_one {N : Type*} [Group N] [Finite N]
    (hsq : ∀ p ∈ (Nat.card N).primeFactors, padicValNat p (Nat.card N) ≤ 1) :
    IsZGroup N ∧ Group.IsSolvable N ∧ Group.derivedLength N ≤ 2 := by
  have hne : Nat.card N ≠ 0 := Nat.card_pos.ne'
  have hsf : Squarefree (Nat.card N) := by
    rw [Nat.squarefree_iff_factorization_le_one hne]
    intro p
    by_cases hp : p ∈ (Nat.card N).primeFactors
    · rw [← padicValNat_eq_factorization (Nat.prime_of_mem_primeFactors hp)]
      exact hsq p hp
    · rw [Finsupp.notMem_support_iff.mp (Nat.support_factorization (Nat.card N) ▸ hp)]
      exact Nat.zero_le 1
  have hZ : IsZGroup N := IsZGroup.of_squarefree hsf
  have : Group.IsSolvable N := inferInstance
  exact ⟨hZ, inferInstance, isZGroup_derivedLength_le_two hZ⟩

/-- Every proper normal subgroup $N \trianglelefteq G$ of a finite group $G$ with
$|\mathcal{D}(G)| = 5$ is either a Z-group (hence solvable of derived length $\le 2$), a nilpotent
$p$-group of order $p^a$ ($a \le 5$), a solvable group of order $p^2 q^2$, $p^3 q$, or $p^2 q$, or
a group of order $p^2 q r$ with three distinct prime factors. -/
theorem remark_normal_cases {G : Type*} [Group G] [Finite G]
    (hD : Group.nonSelfNormalizingClassCount G = 5) {N : Subgroup G} [N.Normal]
    (hNtop : N ≠ ⊤) :
    (IsZGroup N ∧ Group.IsSolvable N ∧ Group.derivedLength N ≤ 2) ∨
      ((Nat.card N).primeFactors.card = 1 ∧ Group.IsNilpotent N ∧
        ∃ p a : ℕ, p.Prime ∧ a ≤ 5 ∧ Nat.card N = p ^ a) ∨
      ((Nat.card N).primeFactors.card = 2 ∧ Group.IsSolvable N ∧
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
          (Nat.card N = p ^ 2 * q ^ 2 ∨ Nat.card N = p ^ 3 * q ∨
            Nat.card N = p ^ 2 * q)) ∨
      ((Nat.card N).primeFactors.card = 3 ∧
        ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
          Nat.card N = p ^ 2 * q * r) := by
  by_cases hsq : ∀ p ∈ (Nat.card N).primeFactors, padicValNat p (Nat.card N) ≤ 1
  · exact Or.inl (isZGroup_case_of_forall_padicValNat_le_one hsq)
  · push Not at hsq
    obtain ⟨p₀, hp₀_mem, hp₀_ge⟩ := hsq
    have hNne : Nat.card N ≠ 0 := Nat.card_pos.ne'
    have hN_gt1 : 1 < Nat.card N := by
      by_contra hle
      have hcard1 : Nat.card N = 1 := by
        have := Nat.card_pos (α := N)
        omega
      simp [hcard1] at hp₀_mem
    have hNbot : N ≠ ⊥ := (Subgroup.one_lt_card_iff_ne_bot N).mp hN_gt1
    by_cases hcard1 : (Nat.card N).primeFactors.card = 1
    · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard1
      have hp_mem : p ∈ (Nat.card N).primeFactors := hp_eq ▸ Finset.mem_singleton_self p
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hsum : ∑ q ∈ (Nat.card N).primeFactors, padicValNat q (Nat.card N) ≤ 5 := by
        simpa [hD] using Subgroup.sum_padicValNat_le_nonSelfNormalizingClassCount_of_normal
          hNbot hNtop
      have ha_le : padicValNat p (Nat.card N) ≤ 5 := by
        simpa [hp_eq] using hsum
      have hN_eq : Nat.card N = p ^ padicValNat p (Nat.card N) := by
        have hprod := prod_primeFactors_padicValNat hNne
        simpa [hp_eq] using hprod
      have : Fact p.Prime := ⟨hp_prime⟩
      have hP : IsPGroup p N := IsPGroup.of_card hN_eq
      have hnil : Group.IsNilpotent N := hP.isNilpotent
      exact Or.inr (Or.inl ⟨hcard1, hnil, p, padicValNat p (Nat.card N), hp_prime, ha_le, hN_eq⟩)
    · have hcard_pos : 0 < (Nat.card N).primeFactors.card :=
        Finset.card_pos.mpr ⟨p₀, hp₀_mem⟩
      have hmulti : 2 ≤ (Nat.card N).primeFactors.card := by omega
      have hIn_le : Group.nonSelfNormalizingClassCountIn N ≤ 4 := by
        have hadd := lemma_D_quotient_add hNbot hNtop
        omega
      have hsum_le : ∑ p ∈ (Nat.card N).primeFactors, padicValNat p (Nat.card N) ≤ 4 :=
        (Subgroup.sum_padicValNat_le_nonSelfNormalizingClassCountIn_of_normal
          hNtop hmulti).trans hIn_le
      have hcard_le_three : (Nat.card N).primeFactors.card ≤ 3 := by
        have herase : ∑ p ∈ (Nat.card N).primeFactors.erase p₀, padicValNat p (Nat.card N) ≥
            ((Nat.card N).primeFactors.erase p₀).card := by
          calc
            ((Nat.card N).primeFactors.erase p₀).card
                = ∑ _ ∈ (Nat.card N).primeFactors.erase p₀, 1 := by simp
            _ ≤ ∑ p ∈ (Nat.card N).primeFactors.erase p₀, padicValNat p (Nat.card N) := by
                refine Finset.sum_le_sum fun q hq ↦ ?_
                exact one_le_padicValNat_of_mem_primeFactors hNne (Finset.mem_of_mem_erase hq)
        have hsplit := Finset.add_sum_erase (Nat.card N).primeFactors
          (fun p ↦ padicValNat p (Nat.card N)) hp₀_mem
        have hcard_er : ((Nat.card N).primeFactors.erase p₀).card + 1 =
            (Nat.card N).primeFactors.card := by
          rw [Finset.card_erase_of_mem hp₀_mem]
          omega
        omega
      have hcases : (Nat.card N).primeFactors.card = 2 ∨
          (Nat.card N).primeFactors.card = 3 := by omega
      rcases hcases with hcard2 | hcard3
      · obtain ⟨p, q, hpq, hpf_eq⟩ := Finset.card_eq_two.mp hcard2
        have hp_mem : p ∈ (Nat.card N).primeFactors := hpf_eq ▸ by simp
        have hq_mem : q ∈ (Nat.card N).primeFactors := hpf_eq ▸ by simp
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
        have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
        have ha_ge : 1 ≤ padicValNat p (Nat.card N) :=
          one_le_padicValNat_of_mem_primeFactors hNne hp_mem
        have hb_ge : 1 ≤ padicValNat q (Nat.card N) :=
          one_le_padicValNat_of_mem_primeFactors hNne hq_mem
        have hsum_pq : padicValNat p (Nat.card N) + padicValNat q (Nat.card N) ≤ 4 := by
          have h := hsum_le
          rw [hpf_eq, Finset.sum_pair hpq] at h
          exact h
        have hN_eq : Nat.card N =
            p ^ padicValNat p (Nat.card N) * q ^ padicValNat q (Nat.card N) := by
          have hprod := prod_primeFactors_padicValNat hNne
          rw [hpf_eq, Finset.prod_pair hpq] at hprod
          exact hprod
        have hsolv : Group.IsSolvable N :=
          TauCeti.isSolvable_of_card_eq_prime_pow_mul_prime_pow hp_prime hq_prime hN_eq
        have hnot_both : ¬ (padicValNat p (Nat.card N) = 1 ∧
            padicValNat q (Nat.card N) = 1) := by
          rintro ⟨h1, h2⟩
          have hp0_eq : p₀ = p ∨ p₀ = q := by
            have := hp₀_mem
            rw [hpf_eq, Finset.mem_insert, Finset.mem_singleton] at this
            exact this
          rcases hp0_eq with rfl | rfl <;> omega
        refine Or.inr (Or.inr (Or.inl ⟨hcard2, hsolv, ?_⟩))
        by_cases ha_ge2 : 2 ≤ padicValNat p (Nat.card N)
        · have hb_cases : padicValNat q (Nat.card N) = 1 ∨
              padicValNat q (Nat.card N) = 2 := by omega
          rcases hb_cases with hb1 | hb2
          · have ha_cases : padicValNat p (Nat.card N) = 2 ∨
                padicValNat p (Nat.card N) = 3 := by omega
            rcases ha_cases with ha2 | ha3
            · refine ⟨p, q, hp_prime, hq_prime, hpq, Or.inr (Or.inr ?_)⟩
              rw [hN_eq, ha2, hb1, pow_one]
            · refine ⟨p, q, hp_prime, hq_prime, hpq, Or.inr (Or.inl ?_)⟩
              rw [hN_eq, ha3, hb1, pow_one]
          · have ha2 : padicValNat p (Nat.card N) = 2 := by omega
            refine ⟨p, q, hp_prime, hq_prime, hpq, Or.inl ?_⟩
            rw [hN_eq, ha2, hb2]
        · have ha1 : padicValNat p (Nat.card N) = 1 := by omega
          have hb_cases : padicValNat q (Nat.card N) = 2 ∨
              padicValNat q (Nat.card N) = 3 := by omega
          rcases hb_cases with hb2 | hb3
          · refine ⟨q, p, hq_prime, hp_prime, hpq.symm, Or.inr (Or.inr ?_)⟩
            rw [hN_eq, ha1, hb2, pow_one, mul_comm]
          · refine ⟨q, p, hq_prime, hp_prime, hpq.symm, Or.inr (Or.inl ?_)⟩
            rw [hN_eq, ha1, hb3, pow_one, mul_comm]
      · have her_card : ((Nat.card N).primeFactors.erase p₀).card = 2 := by
          rw [Finset.card_erase_of_mem hp₀_mem, hcard3]
        obtain ⟨q, r, hqr, her_eq⟩ := Finset.card_eq_two.mp her_card
        have hp₀_prime : p₀.Prime := Nat.prime_of_mem_primeFactors hp₀_mem
        have hq_in : q ∈ (Nat.card N).primeFactors.erase p₀ := by rw [her_eq]; simp
        have hr_in : r ∈ (Nat.card N).primeFactors.erase p₀ := by rw [her_eq]; simp
        have hq_mem : q ∈ (Nat.card N).primeFactors := Finset.mem_of_mem_erase hq_in
        have hr_mem : r ∈ (Nat.card N).primeFactors := Finset.mem_of_mem_erase hr_in
        have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
        have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
        have hp₀q : p₀ ≠ q := by
          intro heq
          rw [← heq] at hq_in
          exact (Finset.notMem_erase p₀ (Nat.card N).primeFactors) hq_in
        have hp₀r : p₀ ≠ r := by
          intro heq
          rw [← heq] at hr_in
          exact (Finset.notMem_erase p₀ (Nat.card N).primeFactors) hr_in
        have hpf_eq : (Nat.card N).primeFactors = insert p₀ {q, r} := by
          rw [← her_eq, Finset.insert_erase hp₀_mem]
        have hsum_er : padicValNat q (Nat.card N) + padicValNat r (Nat.card N) =
            ∑ x ∈ (Nat.card N).primeFactors.erase p₀, padicValNat x (Nat.card N) := by
          rw [her_eq, Finset.sum_pair hqr]
        have hsplit := Finset.add_sum_erase (Nat.card N).primeFactors
          (fun p ↦ padicValNat p (Nat.card N)) hp₀_mem
        have hq_ge : 1 ≤ padicValNat q (Nat.card N) :=
          one_le_padicValNat_of_mem_primeFactors hNne hq_mem
        have hr_ge : 1 ≤ padicValNat r (Nat.card N) :=
          one_le_padicValNat_of_mem_primeFactors hNne hr_mem
        have hp₀_val : padicValNat p₀ (Nat.card N) = 2 := by omega
        have hq_val : padicValNat q (Nat.card N) = 1 := by omega
        have hr_val : padicValNat r (Nat.card N) = 1 := by omega
        have hN_eq : Nat.card N = p₀ ^ 2 * q * r := by
          have hprod := prod_primeFactors_padicValNat hNne
          have hp₀_not : p₀ ∉ ({q, r} : Finset ℕ) := by simp [hp₀q, hp₀r]
          rw [hpf_eq, Finset.prod_insert hp₀_not, Finset.prod_pair hqr,
            hp₀_val, hq_val, hr_val, pow_one, pow_one, ← mul_assoc] at hprod
          exact hprod
        exact Or.inr (Or.inr (Or.inr
          ⟨hcard3, p₀, q, r, hp₀_prime, hq_prime, hr_prime, hp₀q, hp₀r, hqr, hN_eq⟩))

end Papers.arxiv_2502_14480
