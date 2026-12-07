module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Bera, Peter J. Cameron, "On the
   difference of the intersection power graph and the power graph of a finite group",
   arXiv:2509.03919v2, https://arxiv.org/abs/2509.03919v2, DOI:
   https://doi.org/10.1016/j.disc.2026.115387. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.GroupTheory.Sylow
public import Papers.arxiv_2509_03919.WhenEmpty

import Mathlib.GroupTheory.Index

/-!
# Difference Graphs of Finite $p$-Groups and Groups with a Unique Involution

This module formalizes Section 5 and Section 8 of S. Bera and P. J. Cameron, *"On the difference
of the intersection power graph and the power graph of a finite group"* (`arXiv:2509.03919v2`),
under standard Lean axioms on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

1. **Generalized quaternion groups**: counterexamples on
   `QuaternionGroup 2` ($Q_8$), repaired difference-graph adjacency, isolated non-identity
   vertices in $\mathbb{D}(Q_{2^n})$, and non-emptiness of $\mathcal{D}(Q_{2^n})$.
2. **Finite $p$-groups with empty difference graph**:
   `HasCyclicTrivialIntersectionCover`, emptiness characterization, and $\mathbb{Z}_p \times
   \mathbb{Z}_p$ instantiation.
3. **Groups with a unique involution**: `evenOrderSet`,
   centrality and normality of $\langle z \rangle$, half-cardinality bound, clique and power-graph
   properties, counterexamples on $\mathbb{Z}_6$, repaired difference-graph adjacency $(g, g^d z)$
   with witness on $\mathbb{Z}_{18}$, and Sylow $2$-subgroup dichotomies for $G$ and
   $G / \langle z \rangle$.

## Source correspondence (`Diff-R2_DM_-Unmarked.tex`)

- Lines 796–827:
  `HasCyclicTrivialIntersectionCover`, `isEmpty_diffGraphVertex_iff_of_isPGroup`,
  `quaternionGroup_two_three_cyclic_index_two_subgroups`,
  `not_undeletedDiffGraph_adj_one_quaternionGroup_two`,
  `undeletedDiffGraph_adj_of_isGeneralizedQuaternion`,
  `diffGraph_adj_of_isGeneralizedQuaternion`,
  `isIsolated_undeletedDiffGraph_iff_of_isGeneralizedQuaternion`,
  `nonempty_diffGraphVertex_of_isGeneralizedQuaternion`.
- Lines 831–871:
  `isEmpty_diffGraphVertex_of_hasCyclicTrivialIntersectionCover`,
  `isEmpty_diffGraphVertex_iff_hasCyclicTrivialIntersectionCover`,
  `hasCyclicTrivialIntersectionCover_zmod_prod_zmod`.
- Lines 1195–1226: `evenOrderSet`,
  `mem_center_of_unique_involution`, `normal_zpowers_of_unique_involution`,
  `card_le_two_mul_card_evenOrderSet`, `isClique_intersectionPowerGraph_evenOrderSet`,
  `powerGraph_adj_mul_unique_involution_of_notMem_evenOrderSet`,
  `not_undeletedDiffGraph_adj_pow_mul_unique_involution_zmod_six`,
  `undeletedDiffGraph_adj_pow_mul_unique_involution`, `diffGraph_adj_pow_mul_unique_involution`,
  `undeletedDiffGraph_adj_pow_mul_unique_involution_zmod_eighteen`,
  `mem_sylow_two_and_existsUnique_involution_of_unique_involution`,
  `isCyclic_or_isGeneralizedQuaternion_sylow_two_of_unique_involution`,
  `isCyclic_or_dihedral_sylow_two_quotient_of_unique_involution`.

## Formalization Notes

1. **Lemma 5.2 (lines 807–813)**: `QuaternionGroup 2` ($Q_8$, $n = 3$) has three cyclic
   subgroups of index $2$ (`quaternionGroup_two_three_cyclic_index_two_subgroups`), and $h = 1$
   has $\mathrm{o}(h) \neq 2$ yet is isolated
   (`not_undeletedDiffGraph_adj_one_quaternionGroup_two`); requiring $H$ cyclic of index $2$ and
   $h \neq 1$ repairs the statement (`undeletedDiffGraph_adj_of_isGeneralizedQuaternion`).
2. **Section 8 (lines 1209–1210)**: On $G = \mathbb{Z}_6$ with $z = 3$ and $g = 2$
   (`not_undeletedDiffGraph_adj_pow_mul_unique_involution_zmod_six`), neither $d = 2 \mid
   \lvert G \rvert$ nor $d = 1 \mid \mathrm{o}(g)$ yields an edge $(g, g^d z)$ in $\mathcal{D}(G)$;
   requiring $d \mid \mathrm{o}(g)$ and $1 < d < \mathrm{o}(g)$ repairs the claim
   (`undeletedDiffGraph_adj_pow_mul_unique_involution`).
-/

public section

namespace Papers.arxiv_2509_03919

/-! ### 1. Generalized Quaternion Groups and Isolated Vertices -/

section GeneralizedQuaternion

private lemma zmod4_cases (j : ZMod 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by revert j; decide
private lemma q8_a3_eq_inv : (QuaternionGroup.a 3 : QuaternionGroup 2) = (.a 1)⁻¹ := by decide
private lemma q8_xa_mul_ne :
    (QuaternionGroup.xa 0 : QuaternionGroup 2) * .xa 1 ≠ .xa 1 * .xa 0 := by decide

/-- In `QuaternionGroup 2` ($Q_8$, of order $2^3$), there exist three pairwise distinct cyclic
subgroups of index $2$. -/
theorem quaternionGroup_two_three_cyclic_index_two_subgroups :
    ∃ H₁ H₂ H₃ : Subgroup (QuaternionGroup 2),
      H₁ ≠ H₂ ∧ H₁ ≠ H₃ ∧ H₂ ≠ H₃ ∧ IsCyclic H₁ ∧ IsCyclic H₂ ∧ IsCyclic H₃ ∧
        H₁.index = 2 ∧ H₂.index = 2 ∧ H₃.index = 2 := by
  let H₁ : Subgroup (QuaternionGroup 2) := Subgroup.zpowers (.a 1)
  let H₂ : Subgroup (QuaternionGroup 2) := Subgroup.zpowers (.xa 0)
  let H₃ : Subgroup (QuaternionGroup 2) := Subgroup.zpowers (.xa 1)
  have hind : ∀ {x : QuaternionGroup 2}, orderOf x = 4 → (Subgroup.zpowers x).index = 2 := by
    intro x hx; have hm := Subgroup.card_mul_index (Subgroup.zpowers x)
    rw [Nat.card_zpowers, hx, QuaternionGroup.nat_card] at hm; omega
  have hle : H₁ ≤ _ := Subgroup.zpowers_le.mpr (TauCeti.a_mem_quaternionRotations 1)
  have hne₂₃ : H₂ ≠ H₃ := fun h ↦ by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp
      (h ▸ Subgroup.mem_zpowers (QuaternionGroup.xa 1 : QuaternionGroup 2) : .xa 1 ∈ H₂)
    exact q8_xa_mul_ne (hk ▸ ((Commute.refl _).zpow_right k).eq)
  exact ⟨H₁, H₂, H₃,
    fun h ↦ TauCeti.xa_notMem_quaternionRotations 0
      (hle (h ▸ Subgroup.mem_zpowers (QuaternionGroup.xa 0))),
    fun h ↦ TauCeti.xa_notMem_quaternionRotations 1
      (hle (h ▸ Subgroup.mem_zpowers (QuaternionGroup.xa 1))),
    hne₂₃, Subgroup.isCyclic_zpowers _, Subgroup.isCyclic_zpowers _, Subgroup.isCyclic_zpowers _,
    hind QuaternionGroup.orderOf_a_one, hind (QuaternionGroup.orderOf_xa 0),
    hind (QuaternionGroup.orderOf_xa 1)⟩

/-- In `QuaternionGroup 2` ($Q_8$), `1 ∈ TauCeti.quaternionRotations 2` satisfies `orderOf 1 ≠ 2`,
yet no element outside `TauCeti.quaternionRotations 2` is adjacent to `1` in
`undeletedDiffGraph (QuaternionGroup 2)`. -/
theorem not_undeletedDiffGraph_adj_one_quaternionGroup_two :
    IsCyclic (TauCeti.quaternionRotations 2) ∧ (TauCeti.quaternionRotations 2).index = 2 ∧
      (1 : QuaternionGroup 2) ∈ TauCeti.quaternionRotations 2 ∧
      orderOf (1 : QuaternionGroup 2) ≠ 2 ∧
      (QuaternionGroup.xa 0 : QuaternionGroup 2) ∉ TauCeti.quaternionRotations 2 ∧
      ∀ g : QuaternionGroup 2, g ∉ TauCeti.quaternionRotations 2 →
        ¬ (undeletedDiffGraph (QuaternionGroup 2)).Adj g 1 :=
  ⟨TauCeti.isCyclic_quaternionRotations 2, TauCeti.index_quaternionRotations 2, one_mem _, by simp,
    TauCeti.xa_notMem_quaternionRotations 0,
    fun _ _ hadj ↦ (ne_one_of_undeletedDiffGraph_adj hadj).2 rfl⟩

variable {G : Type*} [Group G]

private lemma orderOf_eq_four_of_notMem_cyclic_index_two
    (hG : Group.IsGeneralizedQuaternion G) {H : Subgroup G} [IsCyclic H] (hHind : H.index = 2)
    {g : G} (hg : g ∉ H) : orderOf g = 4 := by
  obtain ⟨k, hk, ⟨e⟩⟩ := Group.isGeneralizedQuaternion_iff_exists_pos.mp hG
  have : NeZero (2 ^ k) := ⟨(Nat.two_pow_pos k).ne'⟩
  let H' : Subgroup (QuaternionGroup (2 ^ k)) := H.map e.toMonoidHom
  have hH'cyc : IsCyclic H' := (e.subgroupMap H).isCyclic.mp ‹IsCyclic H›
  have hcard_eq : Nat.card H = Nat.card H' := Nat.card_congr (e.subgroupMap H).toEquiv
  have hcardH' : Nat.card H' = 2 * 2 ^ k := by
    have hm := Subgroup.card_mul_index H
    rw [hcard_eq, hHind, Nat.card_congr e.toEquiv, QuaternionGroup.nat_card] at hm; omega
  rw [← MulEquiv.orderOf_eq e g]; set q : QuaternionGroup (2 ^ k) := e g
  have hg' : q ∉ H' := fun ⟨_, hu, hueq⟩ ↦ hg (e.injective hueq ▸ hu)
  obtain ⟨x, hx⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hH'cyc
  have hord_x : orderOf (x : QuaternionGroup (2 ^ k)) = 2 * 2 ^ k := by
    rw [Subgroup.orderOf_coe, ← Nat.card_zpowers, hx, Subgroup.card_top, hcardH']
  by_cases hk1 : k = 1
  · subst hk1
    have hsq : orderOf ((x : QuaternionGroup 2) ^ 2) = 2 := by
      rw [orderOf_pow' _ (by decide : 2 ≠ 0), hord_x]; decide
    have ha2 : (QuaternionGroup.a 2 : QuaternionGroup 2) ∈ H' :=
      ((QuaternionGroup.orderOf_eq_two_iff (by decide)).mp hsq) ▸ pow_mem x.2 2
    rcases q with i | i
    · rcases zmod4_cases i with rfl | rfl | rfl | rfl
      · exact absurd (QuaternionGroup.a_zero ▸ H'.one_mem) hg'
      · exact QuaternionGroup.orderOf_a_one
      · exact absurd ha2 hg'
      · rw [q8_a3_eq_inv, orderOf_inv]; exact QuaternionGroup.orderOf_a_one
    · exact QuaternionGroup.orderOf_xa i
  · have hn4 : 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ k)
    have hx_rot : (x : QuaternionGroup (2 ^ k)) ∈ TauCeti.quaternionRotations (2 ^ k) := by
      rcases hxv : (x : QuaternionGroup (2 ^ k)) with i | i
      · exact TauCeti.a_mem_quaternionRotations i
      · rw [hxv, QuaternionGroup.orderOf_xa] at hord_x; omega
    have hle : H' ≤ TauCeti.quaternionRotations (2 ^ k) := fun u hu ↦ by
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hx ▸ Subgroup.mem_top (⟨u, hu⟩ : H'))
      have hu_eq : u = (x : QuaternionGroup (2 ^ k)) ^ m := (congrArg Subtype.val hm).symm
      exact hu_eq ▸ zpow_mem hx_rot m
    rw [Subgroup.eq_of_le_of_card_ge hle
      (by rw [QuaternionGroup.card_quaternionRotations, hcardH'])] at hg'
    rcases q with i | i
    · exact absurd (TauCeti.a_mem_quaternionRotations i) hg'
    · exact QuaternionGroup.orderOf_xa i

/-- In any generalized quaternion group `G`, if `H` is a cyclic subgroup of index $2$, `g ∉ H`,
and `h ∈ H` satisfies `h ≠ 1` and `orderOf h ≠ 2`, then `(undeletedDiffGraph G).Adj g h`. -/
theorem undeletedDiffGraph_adj_of_isGeneralizedQuaternion
    (hG : Group.IsGeneralizedQuaternion G) {H : Subgroup G} [IsCyclic H] (hHind : H.index = 2)
    {g h : G} (hg : g ∉ H) (hh : h ∈ H) (hh1 : h ≠ 1) (hh2 : orderOf h ≠ 2) :
    (undeletedDiffGraph G).Adj g h := by
  have : Finite G := hG.finite
  rw [undeletedDiffGraph_adj_iff_sdiff,
    Group.intersectionPowerGraph_eq_top_of_isGeneralizedQuaternion hG, SimpleGraph.top_adj,
    Group.powerGraph_adj]
  refine ⟨fun heq ↦ hg (heq ▸ hh), ?_⟩
  rintro ⟨-, hgh | hhg⟩
  · exact hg (Subgroup.zpowers_le.mpr hh hgh)
  · have hord_g : orderOf g = 4 := orderOf_eq_four_of_notMem_cyclic_index_two hG hHind hg
    have hdvd : orderOf h ∣ 4 := hord_g ▸ orderOf_dvd_of_mem_zpowers hhg
    have hpos := orderOf_pos h; have hne1 := mt orderOf_eq_one_iff.mp hh1
    have hle4 := Nat.le_of_dvd (by decide) hdvd
    have hord_h : orderOf h = 4 := by interval_cases orderOf h <;> omega
    have hsub_eq : Subgroup.zpowers h = Subgroup.zpowers g :=
      Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hhg)
        (by rw [Nat.card_zpowers, Nat.card_zpowers, hord_g, hord_h])
    exact hg (Subgroup.zpowers_le.mpr hh (hsub_eq ▸ Subgroup.mem_zpowers g))

/-- Induced `diffGraph G` form of adjacency in a generalized quaternion group `G`. -/
theorem diffGraph_adj_of_isGeneralizedQuaternion
    (hG : Group.IsGeneralizedQuaternion G) {H : Subgroup G} [IsCyclic H] (hHind : H.index = 2)
    {g h : G} (hg : g ∉ H) (hh : h ∈ H) (hh1 : h ≠ 1) (hh2 : orderOf h ≠ 2) :
    ∃ (ug : g ∈ diffGraphVertex G) (uh : h ∈ diffGraphVertex G),
      (diffGraph G).Adj ⟨g, ug⟩ ⟨h, uh⟩ := by
  have hadj := undeletedDiffGraph_adj_of_isGeneralizedQuaternion hG hHind hg hh hh1 hh2
  exact ⟨mem_diffGraphVertex_iff_exists_adj.mpr ⟨h, hadj⟩,
    mem_diffGraphVertex_iff_exists_adj.mpr ⟨g, (undeletedDiffGraph G).adj_symm hadj⟩,
    diffGraph_adj.mpr hadj⟩

/-- In a generalized quaternion group `G`, a non-identity element `g ≠ 1` is isolated in
`undeletedDiffGraph G` if and only if `orderOf g = 2`. -/
theorem isIsolated_undeletedDiffGraph_iff_of_isGeneralizedQuaternion
    (hG : Group.IsGeneralizedQuaternion G) {g : G} (hg1 : g ≠ 1) :
    (undeletedDiffGraph G).IsIsolated g ↔ orderOf g = 2 := by
  refine ⟨fun hiso ↦ ?_, fun hg2 ↦
    isIsolated_undeletedDiffGraph_of_prime_orderOf (hg2 ▸ Nat.prime_two)⟩
  by_contra hg2
  obtain ⟨k, hk, ⟨e⟩⟩ := Group.isGeneralizedQuaternion_iff_exists_pos.mp hG
  have hQ := Group.isGeneralizedQuaternion_quaternionGroup_two_pow hk
  have hHind := TauCeti.index_quaternionRotations (2 ^ k)
  have heg1 : e g ≠ 1 := fun h ↦ hg1 (e.injective (h.trans e.map_one.symm))
  have heg2 : orderOf (e g) ≠ 2 := by rwa [MulEquiv.orderOf_eq]
  by_cases hmem : e g ∈ TauCeti.quaternionRotations (2 ^ k)
  · have hadjQ := undeletedDiffGraph_adj_of_isGeneralizedQuaternion hQ hHind
      (TauCeti.xa_notMem_quaternionRotations 0) hmem heg1 heg2
    exact hiso (e.symm (.xa 0)) ((undeletedDiffGraphIso e).map_rel_iff.mp
      (by simpa using (undeletedDiffGraph _).adj_symm hadjQ))
  · have h2k : 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    have hord_a1 : orderOf (QuaternionGroup.a 1 : QuaternionGroup (2 ^ k)) = 2 * 2 ^ k :=
      QuaternionGroup.orderOf_a_one
    have ha1_ne1 : (QuaternionGroup.a 1 : QuaternionGroup (2 ^ k)) ≠ 1 :=
      fun h ↦ by rw [h, orderOf_one] at hord_a1; omega
    have hadjQ := undeletedDiffGraph_adj_of_isGeneralizedQuaternion hQ hHind hmem
      (TauCeti.a_mem_quaternionRotations 1) ha1_ne1 (by omega)
    exact hiso (e.symm (.a 1)) ((undeletedDiffGraphIso e).map_rel_iff.mp (by simpa using hadjQ))

/-- Every generalized quaternion group `G` has a non-empty difference graph. -/
theorem nonempty_diffGraphVertex_of_isGeneralizedQuaternion
    (hG : Group.IsGeneralizedQuaternion G) : Nonempty (diffGraphVertex G) := by
  obtain ⟨k, _, ⟨e⟩⟩ := Group.isGeneralizedQuaternion_iff_exists_pos.mp hG
  have : NeZero (2 ^ k) := ⟨(Nat.two_pow_pos k).ne'⟩
  have hord : orderOf (e.symm (.xa 0) : G) = 4 := by
    rw [MulEquiv.orderOf_eq, QuaternionGroup.orderOf_xa]
  have hg1 : (e.symm (.xa 0) : G) ≠ 1 := fun h ↦ by rw [h, orderOf_one] at hord; omega
  refine ⟨⟨e.symm (.xa 0), mem_diffGraphVertex_iff.mpr ?_⟩⟩
  rw [isIsolated_undeletedDiffGraph_iff_of_isGeneralizedQuaternion hG hg1]; omega

end GeneralizedQuaternion

/-! ### 2. Finite $p$-Groups with Empty Difference Graph -/

section PGroups

/-- A group `G` admits a cover by at least three cyclic subgroups whose pairwise intersections are
trivial. -/
def HasCyclicTrivialIntersectionCover (G : Type*) [Group G] : Prop :=
  ∃ 𝒞 : Finset (Subgroup G), 3 ≤ 𝒞.card ∧ (∀ H ∈ 𝒞, IsCyclic H) ∧
    (∀ H₁ ∈ 𝒞, ∀ H₂ ∈ 𝒞, H₁ ≠ H₂ → H₁ ⊓ H₂ = ⊥) ∧ (⋃ H ∈ 𝒞, (H : Set G)) = Set.univ

/-- Definitional expansion of `HasCyclicTrivialIntersectionCover`. -/
theorem hasCyclicTrivialIntersectionCover_def (G : Type*) [Group G] :
    HasCyclicTrivialIntersectionCover G ↔
      ∃ 𝒞 : Finset (Subgroup G), 3 ≤ 𝒞.card ∧ (∀ H ∈ 𝒞, IsCyclic H) ∧
        (∀ H₁ ∈ 𝒞, ∀ H₂ ∈ 𝒞, H₁ ≠ H₂ → H₁ ⊓ H₂ = ⊥) ∧ (⋃ H ∈ 𝒞, (H : Set G)) = Set.univ := by
  rfl

variable {G : Type*} [Group G]

private lemma powerGraph_eq_top_of_isCyclic_isPGroup [Finite G] {p : ℕ}
    (hp : p.Prime) (hG : IsPGroup p G) [IsCyclic G] : Group.powerGraph G = ⊤ := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hG
  refine Group.powerGraph_eq_top_iff.mpr ⟨‹IsCyclic G›, ?_⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · exact Or.inl (Finite.card_le_one_iff_subsingleton.mp (by rw [hk, pow_zero]))
  · exact Or.inr (hk ▸ hp.isPrimePow.pow hk0)

/-- If a finite $p$-group `G` has a cover by cyclic subgroups with pairwise trivial intersections,
then `diffGraphVertex G` is empty. -/
theorem isEmpty_diffGraphVertex_of_hasCyclicTrivialIntersectionCover [Finite G] {p : ℕ}
    (hp : p.Prime) (hG : IsPGroup p G) (hcov : HasCyclicTrivialIntersectionCover G) :
    IsEmpty (diffGraphVertex G) := by
  obtain ⟨𝒞, -, hcyc, htriv, huniv⟩ := hcov
  rw [isEmpty_diffGraphVertex_iff, SimpleGraph.eq_bot_iff_isIsolated]; intro x y hadj
  obtain ⟨hinf, hxny, hynx⟩ := undeletedDiffGraph_adj.mp hadj
  obtain ⟨c, hc_ne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hinf
  obtain ⟨H₁, hH₁, hxH₁⟩ := Set.mem_iUnion₂.mp (huniv.symm ▸ Set.mem_univ x)
  obtain ⟨H₂, hH₂, hyH₂⟩ := Set.mem_iUnion₂.mp (huniv.symm ▸ Set.mem_univ y)
  have hH_eq : H₁ = H₂ := by
    by_contra hne
    have hcmem : (c : G) ∈ H₁ ⊓ H₂ :=
      ⟨Subgroup.zpowers_le.mpr hxH₁ c.2.1, Subgroup.zpowers_le.mpr hyH₂ c.2.2⟩
    rw [htriv H₁ hH₁ H₂ hH₂ hne, Subgroup.mem_bot] at hcmem
    exact Subtype.coe_ne_coe.mpr hc_ne hcmem
  subst hH_eq; have : IsCyclic H₁ := hcyc H₁ hH₁
  have htop : Group.powerGraph H₁ = ⊤ :=
    powerGraph_eq_top_of_isCyclic_isPGroup hp (hG.to_subgroup H₁)
  have hadjH₁ : (Group.powerGraph H₁).Adj ⟨x, hxH₁⟩ ⟨y, hyH₂⟩ := by
    rw [htop, SimpleGraph.top_adj]; intro h
    have heq : x = y := congrArg Subtype.val h; exact hxny (heq ▸ Subgroup.mem_zpowers y)
  exact (Group.powerGraph_adj.mp (H₁.powerGraphEmbedding.map_rel_iff.mpr hadjH₁)).2.elim hxny hynx

private lemma exists_primeOrderSubgroup_le_zpowers_of_isPGroup {p : ℕ}
    (hp : p.Prime) (hG : IsPGroup p G) {g : G} (hg : g ≠ 1) :
    ∃ P ∈ Group.primeOrderSubgroups p G, P ≤ Subgroup.zpowers g := by
  obtain ⟨k, hk⟩ := hG g
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hk)
  have hm_pos : 1 ≤ m := by
    by_contra hm0; rw [show m = 0 by omega, pow_zero] at hm; exact hg (orderOf_eq_one_iff.mp hm)
  have hu_ord : orderOf (g ^ (p ^ (m - 1))) = p := by
    rw [orderOf_pow' g (pow_ne_zero _ hp.ne_zero), hm,
      Nat.gcd_eq_right (Nat.pow_dvd_pow p (by omega : m - 1 ≤ m)),
      Nat.pow_div (by omega) hp.pos, show m - (m - 1) = 1 by omega, pow_one]
  exact ⟨Subgroup.zpowers (g ^ (p ^ (m - 1))),
    by rw [Group.mem_primeOrderSubgroups_iff, Nat.card_zpowers, hu_ord],
    Subgroup.zpowers_le.mpr (Subgroup.npow_mem_zpowers g _)⟩

private lemma exists_zpowers_eq_of_mem_primeOrderSubgroups {p : ℕ}
    (hp : p.Prime) {P : Subgroup G} (hP : P ∈ Group.primeOrderSubgroups p G) :
    ∃ a : G, a ≠ 1 ∧ P = Subgroup.zpowers a := by
  have hcard : Nat.card P = p := Group.mem_primeOrderSubgroups_iff.mp hP
  obtain ⟨a, ha⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (@isCyclic_of_prime_card P _ p ⟨hp⟩ hcard)
  have ha_ord : orderOf (a : G) = p := by
    rw [Subgroup.orderOf_coe, ← Nat.card_zpowers, ha, Subgroup.card_top, hcard]
  refine ⟨(a : G), fun h ↦ hp.ne_one (by rw [h, orderOf_one] at ha_ord; exact ha_ord.symm), ?_⟩
  ext u; refine ⟨fun hu ↦ ?_, fun ⟨n, hn⟩ ↦ hn ▸ zpow_mem a.2 n⟩
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (ha ▸ Subgroup.mem_top (⟨u, hu⟩ : P))
  exact Subgroup.mem_zpowers_iff.mpr ⟨n, congrArg Subtype.val hn⟩

private lemma eq_of_primeOrderSubgroups_le_zpowers_of_isPGroup [Finite G] {p : ℕ}
    (hp : p.Prime) (hG : IsPGroup p G) {g : G} {P₁ P₂ : Subgroup G}
    (hP₁ : P₁ ∈ Group.primeOrderSubgroups p G) (hP₂ : P₂ ∈ Group.primeOrderSubgroups p G)
    (hle₁ : P₁ ≤ Subgroup.zpowers g) (hle₂ : P₂ ≤ Subgroup.zpowers g) : P₁ = P₂ := by
  have hcard₁ : Nat.card P₁ = p := Group.mem_primeOrderSubgroups_iff.mp hP₁
  have hcard₂ : Nat.card P₂ = p := Group.mem_primeOrderSubgroups_iff.mp hP₂
  obtain ⟨a₁, -, hP₁_eq⟩ := exists_zpowers_eq_of_mem_primeOrderSubgroups hp hP₁
  obtain ⟨a₂, -, hP₂_eq⟩ := exists_zpowers_eq_of_mem_primeOrderSubgroups hp hP₂
  by_cases ha_eq : a₁ = a₂
  · rw [hP₁_eq, hP₂_eq, ha_eq]
  · let Z := Subgroup.zpowers g
    have htop : Group.powerGraph Z = ⊤ :=
      powerGraph_eq_top_of_isCyclic_isPGroup hp (hG.to_subgroup Z)
    have hadjZ : (Group.powerGraph Z).Adj ⟨a₁, hle₁ (hP₁_eq ▸ Subgroup.mem_zpowers a₁)⟩
        ⟨a₂, hle₂ (hP₂_eq ▸ Subgroup.mem_zpowers a₂)⟩ := by
      rw [htop, SimpleGraph.top_adj]; exact fun h ↦ ha_eq (congrArg Subtype.val h)
    rcases (Group.powerGraph_adj.mp (Z.powerGraphEmbedding.map_rel_iff.mpr hadjZ)).2 with h12 | h21
    · exact Subgroup.eq_of_le_of_card_ge (by rwa [hP₁_eq, hP₂_eq, Subgroup.zpowers_le])
        (by rw [hcard₁, hcard₂])
    · exact (Subgroup.eq_of_le_of_card_ge (by rwa [hP₁_eq, hP₂_eq, Subgroup.zpowers_le])
        (by rw [hcard₁, hcard₂])).symm

/-- For a finite $p$-group `G` that is neither cyclic nor generalized quaternion, `diffGraph G`
is empty if and only if `G` admits a cyclic cover with pairwise trivial intersections. -/
theorem isEmpty_diffGraphVertex_iff_hasCyclicTrivialIntersectionCover [Finite G] {p : ℕ}
    (hp : p.Prime) (hG : IsPGroup p G) (hncyc : ¬ IsCyclic G)
    (hngq : ¬ Group.IsGeneralizedQuaternion G) :
    IsEmpty (diffGraphVertex G) ↔ HasCyclicTrivialIntersectionCover G := by
  classical
  have : Fintype G := .ofFinite G; have : Fintype (Subgroup G) := .ofFinite _
  refine ⟨fun hemp ↦ ?_, isEmpty_diffGraphVertex_of_hasCyclicTrivialIntersectionCover hp hG⟩
  have hbot : undeletedDiffGraph G = ⊥ := isEmpty_diffGraphVertex_iff.mp hemp
  have hs := Group.three_le_natCard_primeOrderSubgroups_of_not_isCyclic hp hG hncyc hngq
  have hmax : ∀ P ∈ Group.primeOrderSubgroups p G, ∃ x : G,
      P ≤ Subgroup.zpowers x ∧ ∀ y : G, P ≤ Subgroup.zpowers y → y ∈ Subgroup.zpowers x := by
    intro P hP; obtain ⟨a, ha1, hP_eq⟩ := exists_zpowers_eq_of_mem_primeOrderSubgroups hp hP
    obtain ⟨x, hxS, hxmax⟩ := Finset.exists_max_image
      (Finset.univ.filter fun g : G ↦ P ≤ Subgroup.zpowers g) (orderOf (G := G))
      ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP_eq.le⟩⟩
    have hxP : P ≤ Subgroup.zpowers x := (Finset.mem_filter.mp hxS).2
    refine ⟨x, hxP, fun y hyP ↦ ?_⟩
    have hord_le := hxmax y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyP⟩)
    have hinf_ne : Subgroup.zpowers x ⊓ Subgroup.zpowers y ≠ ⊥ := fun hinf_bot ↦ by
      have haP : a ∈ P := hP_eq ▸ Subgroup.mem_zpowers a
      have hamem : a ∈ Subgroup.zpowers x ⊓ Subgroup.zpowers y := ⟨hxP haP, hyP haP⟩
      rw [hinf_bot, Subgroup.mem_bot] at hamem; exact ha1 hamem
    have hnadj : ¬ (undeletedDiffGraph G).Adj x y := by simp [hbot]
    rw [undeletedDiffGraph_adj] at hnadj; by_contra hy_not
    have hx_mem : x ∈ Subgroup.zpowers y := by
      by_contra hx_not; exact hnadj ⟨hinf_ne, hx_not, hy_not⟩
    have hsub_eq := Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hx_mem)
      (by rw [Nat.card_zpowers, Nat.card_zpowers]; exact hord_le)
    exact hy_not (hsub_eq ▸ Subgroup.mem_zpowers y)
  let ℐ : Finset (Subgroup G) := (Group.primeOrderSubgroups p G).toFinset
  let M : Subgroup G → Subgroup G := fun P ↦
    if hP : P ∈ Group.primeOrderSubgroups p G then Subgroup.zpowers (hmax P hP).choose else ⊥
  have hM_eq : ∀ {P : Subgroup G} (hP : P ∈ Group.primeOrderSubgroups p G),
      M P = Subgroup.zpowers (hmax P hP).choose := fun hP ↦ by simp only [M, hP, ↓reduceDIte]
  have hP_eq : ∀ {P₁ P₂ : Subgroup G}, P₁ ∈ Group.primeOrderSubgroups p G →
      P₂ ∈ Group.primeOrderSubgroups p G → M P₁ ⊓ M P₂ ≠ ⊥ → P₁ = P₂ := by
    intro P₁ P₂ hP₁ hP₂ hne_bot
    obtain ⟨c, hc_ne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hne_bot; let cval : G := c.1
    obtain ⟨Q, hQ, hQc⟩ := exists_primeOrderSubgroup_le_zpowers_of_isPGroup hp hG
      (Subtype.coe_ne_coe.mpr hc_ne : cval ≠ 1)
    have hc₁ : cval ∈ M P₁ := c.2.1; rw [hM_eq hP₁] at hc₁
    have hc₂ : cval ∈ M P₂ := c.2.2; rw [hM_eq hP₂] at hc₂
    exact (eq_of_primeOrderSubgroups_le_zpowers_of_isPGroup hp hG hQ hP₁
      (hQc.trans (Subgroup.zpowers_le.mpr hc₁)) (hmax P₁ hP₁).choose_spec.1).symm.trans
      (eq_of_primeOrderSubgroups_le_zpowers_of_isPGroup hp hG hQ hP₂
        (hQc.trans (Subgroup.zpowers_le.mpr hc₂)) (hmax P₂ hP₂).choose_spec.1)
  let 𝒞 : Finset (Subgroup G) := ℐ.image M
  have hinj : Set.InjOn M (ℐ : Set (Subgroup G)) := by
    intro P₁ hP₁ P₂ hP₂ heq; have hP₁' := Set.mem_toFinset.mp hP₁
    have hM₁_ne : M P₁ ≠ ⊥ := fun hbotM ↦ by
      have hP₁_bot := eq_bot_iff.mpr (hbotM ▸ (hM_eq hP₁').symm ▸ (hmax P₁ hP₁').choose_spec.1)
      have hcard₁ := Group.mem_primeOrderSubgroups_iff.mp hP₁'
      rw [hP₁_bot, Subgroup.card_bot] at hcard₁; exact hp.ne_one hcard₁.symm
    exact hP_eq hP₁' (Set.mem_toFinset.mp hP₂) (by rwa [← heq, inf_idem])
  have h𝒞_card : 3 ≤ 𝒞.card := by
    rw [Finset.card_image_of_injOn hinj, Set.toFinset_card, ← Nat.card_eq_fintype_card]; exact hs
  refine ⟨𝒞, h𝒞_card, fun H hH ↦ ?_, fun H₁ hH₁ H₂ hH₂ hne ↦ ?_, ?_⟩
  · obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hH
    rw [hM_eq (Set.mem_toFinset.mp hP)]; exact Subgroup.isCyclic_zpowers _
  · obtain ⟨P₁, hP₁, rfl⟩ := Finset.mem_image.mp hH₁
    obtain ⟨P₂, hP₂, rfl⟩ := Finset.mem_image.mp hH₂
    exact not_ne_iff.mp fun hinf ↦ hne (congrArg M (hP_eq
      (Set.mem_toFinset.mp hP₁) (Set.mem_toFinset.mp hP₂) hinf))
  · ext g; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases eq_or_ne g 1 with rfl | hg1
    · obtain ⟨H, hH⟩ := Finset.card_pos.mp (by omega : 0 < 𝒞.card); exact ⟨H, hH, one_mem H⟩
    · obtain ⟨P, hP, hPg⟩ := exists_primeOrderSubgroup_le_zpowers_of_isPGroup hp hG hg1
      exact ⟨M P, Finset.mem_image_of_mem M (Set.mem_toFinset.mpr hP),
        (hM_eq hP).symm ▸ (hmax P hP).choose_spec.2 g hPg⟩

/-- For any finite $p$-group `G`, the difference graph `diffGraph G` is empty if and only if
`G` is either cyclic or covered by at least three cyclic subgroups with pairwise trivial
intersections. -/
theorem isEmpty_diffGraphVertex_iff_of_isPGroup [Finite G] {p : ℕ}
    (hp : p.Prime) (hG : IsPGroup p G) :
    IsEmpty (diffGraphVertex G) ↔ IsCyclic G ∨ HasCyclicTrivialIntersectionCover G := by
  refine ⟨fun hemp ↦ ?_, ?_⟩
  · by_cases hcyc : IsCyclic G
    · exact Or.inl hcyc
    · have hngq : ¬ Group.IsGeneralizedQuaternion G := fun hgq ↦
        (nonempty_diffGraphVertex_of_isGeneralizedQuaternion hgq).elim hemp.false
      exact Or.inr ((isEmpty_diffGraphVertex_iff_hasCyclicTrivialIntersectionCover
        hp hG hcyc hngq).mp hemp)
  · rintro (hcyc | hcov)
    · rw [isEmpty_diffGraphVertex_iff_intersectionPowerGraph_eq_powerGraph]
      have htop : Group.powerGraph G = ⊤ := powerGraph_eq_top_of_isCyclic_isPGroup hp hG
      exact (top_unique (htop.symm.le.trans (Group.powerGraph_le_intersectionPowerGraph G))).trans
        htop.symm
    · exact isEmpty_diffGraphVertex_of_hasCyclicTrivialIntersectionCover hp hG hcov

/-- For every prime $p$, `Multiplicative (ZMod p) × Multiplicative (ZMod p)`
($\mathbb{Z}_p \times \mathbb{Z}_p$) is a non-cyclic finite $p$-group with empty difference graph
and a cyclic trivial-intersection cover. -/
theorem hasCyclicTrivialIntersectionCover_zmod_prod_zmod {p : ℕ} (hp : p.Prime) :
    let G := Multiplicative (ZMod p) × Multiplicative (ZMod p)
    IsPGroup p G ∧ ¬ IsCyclic G ∧ IsEmpty (diffGraphVertex G) ∧
      HasCyclicTrivialIntersectionCover G := by
  have : Fact p.Prime := ⟨hp⟩; let G := Multiplicative (ZMod p) × Multiplicative (ZMod p)
  have hcard : Nat.card G = p ^ 2 := by
    change Nat.card (Multiplicative (ZMod p) × Multiplicative (ZMod p)) = p ^ 2
    rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, sq]
  have hPG : IsPGroup p G := IsPGroup.iff_card.mpr ⟨2, hcard⟩
  have hp1 : ∀ x : Multiplicative (ZMod p), x ^ p = 1 := fun x ↦
    Multiplicative.toAdd.injective (by simp [toAdd_pow, nsmul_eq_mul])
  have hpow_p : ∀ g : G, g ^ p = 1 := fun ⟨g₁, g₂⟩ ↦ Prod.ext (hp1 g₁) (hp1 g₂)
  have hncyc : ¬ IsCyclic G := by
    intro hcyc; obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcyc
    have hord_le := orderOf_le_of_pow_eq_one hp.pos (hpow_p g)
    have hord_eq : orderOf g = p ^ 2 := by rw [← Nat.card_zpowers, hg, Subgroup.card_top, hcard]
    have hp2 : p < p ^ 2 := sq p ▸ lt_mul_of_one_lt_left hp.pos hp.one_lt; omega
  have hemp : IsEmpty (diffGraphVertex G) :=
    isEmpty_diffGraphVertex_of_forall_prime_orderOf fun a ha1 ↦
      (orderOf_eq_prime (hpow_p a) ha1).symm ▸ hp
  exact ⟨hPG, hncyc, hemp,
    ((isEmpty_diffGraphVertex_iff_of_isPGroup hp hPG).mp hemp).resolve_left hncyc⟩

end PGroups

/-! ### 3. Groups with a Unique Involution -/

section UniqueInvolution

/-- The subset $F = \{g \in G \mid \mathrm{Even}(\mathrm{orderOf}(g))\}$ of elements of even order
in a group `G`. -/
def evenOrderSet (G : Type*) [Group G] : Set G := {g : G | Even (orderOf g)}

/-- Definitional expansion of `evenOrderSet`. -/
theorem evenOrderSet_def (G : Type*) [Group G] :
    evenOrderSet G = {g : G | Even (orderOf g)} := by rfl

variable {G : Type*} [Group G]

@[simp, grind =]
theorem mem_evenOrderSet_iff {g : G} : g ∈ evenOrderSet G ↔ Even (orderOf g) := by rfl

/-- If `z` is the unique element of order $2$ in a group `G`, then `z` belongs to the center of
`G`. -/
theorem mem_center_of_unique_involution {z : G}
    (hz : orderOf z = 2) (huniq : ∀ w : G, orderOf w = 2 → w = z) : z ∈ Subgroup.center G :=
  Subgroup.mem_center_iff.mpr fun g ↦ mul_inv_eq_iff_eq_mul.mp
    (huniq (MulAut.conj g z) (by rw [MulEquiv.orderOf_eq, hz]))

private lemma commute_of_unique_involution {z : G}
    (hz : orderOf z = 2) (huniq : ∀ w : G, orderOf w = 2 → w = z) (g : G) : Commute g z :=
  Subgroup.mem_center_iff.mp (mem_center_of_unique_involution hz huniq) g

/-- If `z` is the unique element of order $2$ in `G`, then `Subgroup.zpowers z` is a normal
subgroup of `G`. -/
theorem normal_zpowers_of_unique_involution {z : G}
    (hz : orderOf z = 2) (huniq : ∀ w : G, orderOf w = 2 → w = z) :
    (Subgroup.zpowers z).Normal :=
  Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr (mem_center_of_unique_involution hz huniq))

private lemma orderOf_mul_unique_involution_of_notMem_evenOrderSet {z : G}
    (hz : orderOf z = 2) (huniq : ∀ w : G, orderOf w = 2 → w = z)
    {g : G} (hg : g ∉ evenOrderSet G) : orderOf (g * z) = 2 * orderOf g := by
  have hcop : (orderOf g).Coprime (orderOf z) := hz ▸ (Nat.not_even_iff_odd.mp hg).coprime_two_right
  rw [(commute_of_unique_involution hz huniq g).orderOf_mul_eq_mul_orderOf_of_coprime hcop,
    hz, mul_comm]

/-- In a finite group `G` containing a unique involution `z`, `evenOrderSet G` contains at least
half of the elements of `G`: `Nat.card G ≤ 2 * Nat.card (evenOrderSet G)`. -/
theorem card_le_two_mul_card_evenOrderSet [Finite G] {z : G}
    (hz : orderOf z = 2) (huniq : ∀ w : G, orderOf w = 2 → w = z) :
    Nat.card G ≤ 2 * Nat.card (evenOrderSet G) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  let F : Finset G := (evenOrderSet G).toFinset
  have hcardF : Nat.card (evenOrderSet G) = F.card := by
    rw [Nat.card_eq_fintype_card, Set.toFinset_card]
  have hcardG : Nat.card G = F.card + Fᶜ.card := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_add_card_compl F]
  have hmaps : Set.MapsTo (fun g : G ↦ g * z) ((Fᶜ : Finset G) : Set G) (F : Set G) := by
    intro g hg; have hg_not : g ∉ evenOrderSet G := by simpa [F] using hg
    simp [F, mem_evenOrderSet_iff,
      orderOf_mul_unique_involution_of_notMem_evenOrderSet hz huniq hg_not]
  have hle := Finset.card_le_card_of_injOn (fun g ↦ g * z) hmaps
    (fun _ _ _ _ h ↦ mul_right_cancel h)
  omega

/-- In a finite group `G` containing a unique involution `z`, `evenOrderSet G` spans a clique in
`Group.intersectionPowerGraph G`. -/
theorem isClique_intersectionPowerGraph_evenOrderSet [Finite G] {z : G}
    (hz : orderOf z = 2) (huniq : ∀ w : G, orderOf w = 2 → w = z) :
    (Group.intersectionPowerGraph G).IsClique (evenOrderSet G) := by
  have hz1 : z ≠ 1 := fun h ↦ by rw [h, orderOf_one] at hz; omega
  have hz_mem : ∀ x ∈ evenOrderSet G, z ∈ Subgroup.zpowers x := by
    intro x ⟨k, hk⟩
    have hpos := orderOf_pos x; have hk_pos : 0 < k := by omega
    have hord_pow : orderOf (x ^ k) = 2 := by
      rw [orderOf_pow' x hk_pos.ne', show orderOf x = 2 * k by omega,
        Nat.gcd_eq_right (dvd_mul_left k 2), Nat.mul_div_cancel _ hk_pos]
    exact huniq (x ^ k) hord_pow ▸ Subgroup.npow_mem_zpowers x k
  intro x hx y hy hne
  refine Group.intersectionPowerGraph_adj.mpr ⟨hne, Or.inr (Or.inr fun hbot ↦ hz1 ?_)⟩
  have hmem : z ∈ Subgroup.zpowers x ⊓ Subgroup.zpowers y := ⟨hz_mem x hx, hz_mem y hy⟩
  rwa [hbot, Subgroup.mem_bot] at hmem

/-- In a group `G` with unique involution `z`, every element `g ∉ evenOrderSet G` satisfies
`g * z ∈ evenOrderSet G` and is adjacent to `g * z` in `Group.powerGraph G`. -/
theorem powerGraph_adj_mul_unique_involution_of_notMem_evenOrderSet {z : G}
    (hz : orderOf z = 2) (huniq : ∀ w : G, orderOf w = 2 → w = z)
    {g : G} (hg : g ∉ evenOrderSet G) :
    g * z ∈ evenOrderSet G ∧ (Group.powerGraph G).Adj g (g * z) := by
  have hord_gz := orderOf_mul_unique_involution_of_notMem_evenOrderSet hz huniq hg
  refine ⟨by rw [mem_evenOrderSet_iff, hord_gz]; exact even_two_mul _, ?_⟩
  have hz1 : z ≠ 1 := fun h ↦ by rw [h, orderOf_one] at hz; omega
  have hne : g ≠ g * z := fun h ↦ hz1 (mul_left_cancel (h.symm.trans (mul_one g).symm))
  obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hg
  have hz2 : z ^ 2 = 1 := hz ▸ pow_orderOf_eq_one z
  have hpow : (g * z) ^ (orderOf g + 1) = g := by
    rw [(commute_of_unique_involution hz huniq g).mul_pow, pow_succ, pow_orderOf_eq_one, one_mul,
      show orderOf g + 1 = 2 * (k + 1) by omega, pow_mul, hz2, one_pow, mul_one]
  exact Group.powerGraph_adj.mpr ⟨hne, Or.inl (Subgroup.mem_zpowers_iff.mpr
    ⟨((orderOf g + 1 : ℕ) : ℤ), by rw [zpow_natCast, hpow]⟩)⟩

/-- On `Multiplicative (ZMod 6)` with unique involution `ofAdd 3` and odd-order element
`g = ofAdd 2`, neither `d = 2` (`1 < d < Nat.card G` and `d ∣ Nat.card G`) nor `d = 1`
(`d ∣ orderOf g` and `d < orderOf g`) makes `g` adjacent to `g ^ d * z` in `undeletedDiffGraph`. -/
theorem not_undeletedDiffGraph_adj_pow_mul_unique_involution_zmod_six :
    let G := Multiplicative (ZMod 6); let z : G := .ofAdd 3; let g : G := .ofAdd 2
    orderOf z = 2 ∧ (∀ w : G, orderOf w = 2 → w = z) ∧ g ∉ evenOrderSet G ∧
      ((2 : ℕ) ∣ Nat.card G ∧ 1 < 2 ∧ 2 < Nat.card G ∧
        ¬ (undeletedDiffGraph G).Adj g (g ^ 2 * z)) ∧
      ((1 : ℕ) ∣ orderOf g ∧ 1 < orderOf g ∧ ¬ (undeletedDiffGraph G).Adj g (g ^ 1 * z)) := by
  have hall : ∀ w : Multiplicative (ZMod 6), w ^ 2 = 1 ∧ w ≠ 1 → w = .ofAdd 3 := by decide
  have hpow : ((Multiplicative.ofAdd (2 : ZMod 6)) ^ 2 * .ofAdd 3) ^ (2 : ℕ) = .ofAdd 2 := by
    decide
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hz : orderOf (Multiplicative.ofAdd (3 : ZMod 6)) = 2 := by rw [orderOf_eq_prime_iff]; decide
  have huniq : ∀ w : Multiplicative (ZMod 6), orderOf w = 2 → w = .ofAdd 3 :=
    fun w hw ↦ hall w (orderOf_eq_prime_iff.mp hw)
  have hg_ord : orderOf (Multiplicative.ofAdd (2 : ZMod 6)) = 3 := by
    rw [orderOf_eq_prime_iff]; decide
  have hg_ne : Multiplicative.ofAdd (2 : ZMod 6) ∉ evenOrderSet _ := by
    rw [mem_evenOrderSet_iff, hg_ord]; decide
  have hcard : Nat.card (Multiplicative (ZMod 6)) = 6 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  refine ⟨hz, huniq, hg_ne, ⟨by rw [hcard]; decide, by decide, by rw [hcard]; decide,
    fun hadj ↦ (undeletedDiffGraph_adj.mp hadj).2.1
      (Subgroup.mem_zpowers_iff.mpr ⟨(2 : ℕ), by rw [zpow_natCast, hpow]⟩)⟩,
    ⟨one_dvd _, by rw [hg_ord]; decide, fun hadj ↦ ?_⟩⟩
  rw [pow_one] at hadj; exact (undeletedDiffGraph_adj_iff_sdiff.mp hadj).2
    (powerGraph_adj_mul_unique_involution_of_notMem_evenOrderSet hz huniq hg_ne).2

/-- In a finite group `G` with unique involution `z`, for any element `g ∉ evenOrderSet G` and any
divisor `d` of `orderOf g` with `1 < d < orderOf g`, the element `g ^ d * z` belongs to
`evenOrderSet G` and is adjacent to `g` in `undeletedDiffGraph G`. -/
theorem undeletedDiffGraph_adj_pow_mul_unique_involution [Finite G] {z : G}
    (hz : orderOf z = 2) (huniq : ∀ w : G, orderOf w = 2 → w = z) {g : G} (hg : g ∉ evenOrderSet G)
    {d : ℕ} (hd : d ∣ orderOf g) (hd1 : 1 < d) (hdlt : d < orderOf g) :
    g ^ d * z ∈ evenOrderSet G ∧ (undeletedDiffGraph G).Adj g (g ^ d * z) := by
  set m : ℕ := orderOf g; set k : ℕ := m / d
  have hm_pos : 0 < m := orderOf_pos g; have hdk : d * k = m := Nat.mul_div_cancel' hd
  have hm_odd : Odd m := Nat.not_even_iff_odd.mp hg
  have hk_odd : Odd k := (Nat.even_or_odd k).resolve_left fun hk_ev ↦ hg
    (by rw [mem_evenOrderSet_iff, show orderOf g = d * k from hdk.symm]; exact hk_ev.mul_left d)
  have hk_gt1 : 1 < k := by
    by_contra hk_le; have : k ≤ 1 := by omega
    have : m ≤ d := by nlinarith
    omega
  have hk_lt_m : k < m := Nat.div_lt_self hm_pos hd1
  have hord_gd : orderOf (g ^ d) = k := by
    rw [orderOf_pow' g (by omega : d ≠ 0), Nat.gcd_eq_right hd]
  have hgd_ne : g ^ d ∉ evenOrderSet G := by
    rw [mem_evenOrderSet_iff, hord_gd]; exact Nat.not_even_iff_odd.mpr hk_odd
  have hord_gdz : orderOf (g ^ d * z) = 2 * k := by
    rw [orderOf_mul_unique_involution_of_notMem_evenOrderSet hz huniq hgd_ne, hord_gd]
  refine ⟨by rw [mem_evenOrderSet_iff, hord_gdz]; exact even_two_mul k,
    undeletedDiffGraph_adj.mpr ⟨fun hbot ↦ ?_, fun hmem ↦ ?_, fun hmem ↦ hg (even_iff_two_dvd.mpr
      ((dvd_mul_right 2 k).trans (hord_gdz ▸ orderOf_dvd_of_mem_zpowers hmem)))⟩⟩
  · have hz2 : z ^ 2 = 1 := hz ▸ pow_orderOf_eq_one z
    have hc_eq : (g ^ d * z) ^ 2 = g ^ (2 * d) := by
      rw [(commute_of_unique_involution hz huniq (g ^ d)).mul_pow 2, hz2, mul_one, ← pow_mul,
        mul_comm]
    have hc_ord : orderOf ((g ^ d * z) ^ 2) = k := by
      rw [orderOf_pow' _ (by decide : 2 ≠ 0), hord_gdz, Nat.gcd_eq_right (dvd_mul_right 2 k),
        Nat.mul_div_cancel_left k (by decide)]
    have hmem : (g ^ d * z) ^ 2 ∈ Subgroup.zpowers g ⊓ Subgroup.zpowers (g ^ d * z) :=
      ⟨hc_eq ▸ Subgroup.npow_mem_zpowers g (2 * d), Subgroup.npow_mem_zpowers (g ^ d * z) 2⟩
    rw [hbot, Subgroup.mem_bot] at hmem; rw [hmem, orderOf_one] at hc_ord; omega
  · have hdvd : m ∣ 2 * k := hord_gdz ▸ orderOf_dvd_of_mem_zpowers hmem
    have := Nat.le_of_dvd (by omega) (hm_odd.coprime_two_right.dvd_of_dvd_mul_left hdvd); omega

/-- Induced `diffGraph G` form of `undeletedDiffGraph_adj_pow_mul_unique_involution`. -/
theorem diffGraph_adj_pow_mul_unique_involution [Finite G] {z : G}
    (hz : orderOf z = 2) (huniq : ∀ w : G, orderOf w = 2 → w = z) {g : G} (hg : g ∉ evenOrderSet G)
    {d : ℕ} (hd : d ∣ orderOf g) (hd1 : 1 < d) (hdlt : d < orderOf g) :
    ∃ (ug : g ∈ diffGraphVertex G) (uv : g ^ d * z ∈ diffGraphVertex G),
      (diffGraph G).Adj ⟨g, ug⟩ ⟨g ^ d * z, uv⟩ := by
  have hadj := (undeletedDiffGraph_adj_pow_mul_unique_involution hz huniq hg hd hd1 hdlt).2
  exact ⟨mem_diffGraphVertex_iff_exists_adj.mpr ⟨g ^ d * z, hadj⟩,
    mem_diffGraphVertex_iff_exists_adj.mpr ⟨g, (undeletedDiffGraph G).adj_symm hadj⟩,
    diffGraph_adj.mpr hadj⟩

/-- Concrete instantiation on `Multiplicative (ZMod 18)` with unique involution `ofAdd 9`,
odd-order element `g = ofAdd 2` (`orderOf g = 9`), and proper non-unit divisor `d = 3`. -/
theorem undeletedDiffGraph_adj_pow_mul_unique_involution_zmod_eighteen :
    let G := Multiplicative (ZMod 18); let z : G := .ofAdd 9; let g : G := .ofAdd 2
    orderOf z = 2 ∧ (∀ w : G, orderOf w = 2 → w = z) ∧ g ∉ evenOrderSet G ∧
      g ^ 3 * z ∈ evenOrderSet G ∧ (undeletedDiffGraph G).Adj g (g ^ 3 * z) := by
  have hall : ∀ w : Multiplicative (ZMod 18), w ^ 2 = 1 ∧ w ≠ 1 → w = .ofAdd 9 := by decide
  have hg9 : (Multiplicative.ofAdd (2 : ZMod 18)) ^ (9 : ℕ) = 1 := by decide
  have hg3_ne : (Multiplicative.ofAdd (2 : ZMod 18)) ^ (3 : ℕ) ≠ 1 := by decide
  have hg1_ne : Multiplicative.ofAdd (2 : ZMod 18) ≠ 1 := by decide
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hz : orderOf (Multiplicative.ofAdd (9 : ZMod 18)) = 2 := by rw [orderOf_eq_prime_iff]; decide
  have huniq : ∀ w : Multiplicative (ZMod 18), orderOf w = 2 → w = .ofAdd 9 :=
    fun w hw ↦ hall w (orderOf_eq_prime_iff.mp hw)
  have hg_ord : orderOf (Multiplicative.ofAdd (2 : ZMod 18)) = 9 := by
    have hdvd := orderOf_dvd_of_pow_eq_one hg9; have hle := Nat.le_of_dvd (by decide) hdvd
    have hpos := orderOf_pos (Multiplicative.ofAdd (2 : ZMod 18))
    have hne1 := mt orderOf_eq_one_iff.mp hg1_ne
    have hne3 : orderOf (Multiplicative.ofAdd (2 : ZMod 18)) ≠ 3 :=
      fun h3 ↦ hg3_ne (h3 ▸ pow_orderOf_eq_one _)
    interval_cases orderOf (Multiplicative.ofAdd (2 : ZMod 18)) <;> omega
  have hg_ne : Multiplicative.ofAdd (2 : ZMod 18) ∉ evenOrderSet _ := by
    rw [mem_evenOrderSet_iff, hg_ord]; decide
  have hres := undeletedDiffGraph_adj_pow_mul_unique_involution hz huniq hg_ne
    (d := 3) (by rw [hg_ord]; decide) (by decide) (by rw [hg_ord]; decide)
  exact ⟨hz, huniq, hg_ne, hres.1, hres.2⟩

/-- In a finite group `G` with unique involution `z`, every Sylow $2$-subgroup `P` of `G` contains
`z` and has `⟨z, hzP⟩` as its unique element of order $2$. -/
theorem mem_sylow_two_and_existsUnique_involution_of_unique_involution
    [Finite G] {z : G} (hz : orderOf z = 2) (huniq : ∀ w : G, orderOf w = 2 → w = z)
    (P : Sylow 2 G) : z ∈ (P : Subgroup G) ∧ ∃! w : P, orderOf w = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2_cardP : 2 ∣ Nat.card P := by
    have hdvd : 2 ∣ Nat.card P * (P : Subgroup G).index := by
      rw [Subgroup.card_mul_index, ← hz]; exact orderOf_dvd_natCard z
    exact (Nat.Prime.dvd_mul Nat.prime_two |>.mp hdvd).resolve_right P.not_dvd_index
  have hposP : 0 < Nat.card P := Nat.card_pos
  have : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x, hx1⟩ := exists_ne (1 : P)
  obtain ⟨K, hK, -⟩ := exists_primeOrderSubgroup_le_zpowers_of_isPGroup Nat.prime_two P.isPGroup hx1
  obtain ⟨w, -, hK_eq⟩ := exists_zpowers_eq_of_mem_primeOrderSubgroups Nat.prime_two hK
  have hw : orderOf w = 2 := by
    rw [← Nat.card_zpowers, ← hK_eq, Group.mem_primeOrderSubgroups_iff.mp hK]
  have hzP : z ∈ (P : Subgroup G) := by
    rw [← huniq (w : G) ((Subgroup.orderOf_coe w).trans hw)]; exact w.2
  exact ⟨hzP, ⟨z, hzP⟩, show orderOf (⟨z, hzP⟩ : P) = 2 by rw [← Subgroup.orderOf_coe, hz],
    fun u hu ↦ Subtype.ext (huniq (u : G) ((Subgroup.orderOf_coe u).trans hu))⟩

/-- Every Sylow $2$-subgroup of a finite group `G` containing a unique involution is cyclic or
generalized quaternion. -/
theorem isCyclic_or_isGeneralizedQuaternion_sylow_two_of_unique_involution
    [Finite G] {z : G} (hz : orderOf z = 2) (huniq : ∀ w : G, orderOf w = 2 → w = z)
    (P : Sylow 2 G) : IsCyclic P ∨ Group.IsGeneralizedQuaternion P := by
  obtain ⟨-, w₀, -, hw₀_uniq⟩ :=
    mem_sylow_two_and_existsUnique_involution_of_unique_involution hz huniq P
  refine Group.isCyclic_or_isGeneralizedQuaternion_of_subsingleton_primeOrderSubgroups
    Nat.prime_two P.isPGroup ⟨fun ⟨K₁, hK₁⟩ ⟨K₂, hK₂⟩ ↦ Subtype.ext ?_⟩
  have h_eq : ∀ {K : Subgroup P}, K ∈ Group.primeOrderSubgroups 2 P → K = Subgroup.zpowers w₀ := by
    intro K hK
    obtain ⟨u, -, hK_eq⟩ := exists_zpowers_eq_of_mem_primeOrderSubgroups Nat.prime_two hK
    have hu2 : orderOf u = 2 := by
      rw [← Nat.card_zpowers, ← hK_eq, Group.mem_primeOrderSubgroups_iff.mp hK]
    rw [hK_eq, hw₀_uniq u hu2]
  exact (h_eq hK₁).trans (h_eq hK₂).symm

/-- In a finite group `G` with unique involution `z`, every Sylow $2$-subgroup of the quotient
`G ⧸ Subgroup.zpowers z` is either cyclic or isomorphic to a $2$-power dihedral group
`DihedralGroup (2 ^ k)` ($k \ge 1$). -/
theorem isCyclic_or_dihedral_sylow_two_quotient_of_unique_involution
    [Finite G] {z : G} (hz : orderOf z = 2) (huniq : ∀ w : G, orderOf w = 2 → w = z)
    [(Subgroup.zpowers z).Normal] (Q : Sylow 2 (G ⧸ Subgroup.zpowers z)) :
    IsCyclic Q ∨ ∃ k : ℕ, 1 ≤ k ∧ Nonempty (Q ≃* DihedralGroup (2 ^ k)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; let Z : Subgroup G := Subgroup.zpowers z
  obtain ⟨P, rfl⟩ := Sylow.mapSurjective_surjective (QuotientGroup.mk'_surjective Z) 2 Q
  rcases isCyclic_or_isGeneralizedQuaternion_sylow_two_of_unique_involution hz huniq P with
    hcyc | hgq
  · exact Or.inl (isCyclic_of_surjective ((QuotientGroup.mk' Z).subgroupMap (P : Subgroup G))
      ((QuotientGroup.mk' Z).subgroupMap_surjective (P : Subgroup G)))
  · obtain ⟨k, hk, ⟨e⟩⟩ := Group.isGeneralizedQuaternion_iff_exists_pos.mp hgq
    obtain ⟨hzP, -⟩ := mem_sylow_two_and_existsUnique_involution_of_unique_involution hz huniq P
    let φ : P →* G ⧸ Z := (QuotientGroup.mk' Z).comp (P : Subgroup G).subtype
    have hrange : φ.range = (P : Subgroup G).map (QuotientGroup.mk' Z) := by
      ext u; simp [φ, Subgroup.mem_map]
    have hker : φ.ker = Subgroup.zpowers (⟨z, hzP⟩ : P) := by
      ext u; simp only [φ, MonoidHom.mem_ker, MonoidHom.coe_comp, Function.comp_apply,
        QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Z, Subgroup.mem_zpowers_iff]
      exact ⟨fun ⟨n, hn⟩ ↦ ⟨n, Subtype.ext hn⟩, fun ⟨n, hn⟩ ↦ ⟨n, congrArg Subtype.val hn⟩⟩
    have hez_eq : e ⟨z, hzP⟩ = QuaternionGroup.a ((2 ^ k : ℕ) : ZMod (2 * 2 ^ k)) :=
      (QuaternionGroup.orderOf_eq_two_iff (Nat.two_pow_pos k).ne').mp
        (by rw [MulEquiv.orderOf_eq, ← Subgroup.orderOf_coe, hz])
    have hmap_ker : φ.ker.map e.toMonoidHom =
        Subgroup.zpowers (.a ((2 ^ k : ℕ) : ZMod (2 * 2 ^ k)) : QuaternionGroup (2 ^ k)) := by
      rw [hker, MonoidHom.map_zpowers, MulEquiv.coe_toMonoidHom, hez_eq]
    exact Or.inr ⟨k, hk, ⟨(MulEquiv.subgroupCongr hrange.symm).trans
      ((QuotientGroup.quotientKerEquivRange φ).symm.trans ((QuotientGroup.congr φ.ker _ e
        hmap_ker).trans (QuaternionGroup.quotientZPowersAMulEquiv (2 ^ k))))⟩⟩

end UniqueInvolution

end Papers.arxiv_2509_03919
