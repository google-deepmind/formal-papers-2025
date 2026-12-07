module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramesh Prasad Panda, Papi Ray,
   "Characterizing finite groups whose order supergraphs satisfy a connectivity condition",
   arXiv:2501.12307, https://arxiv.org/abs/2501.12307. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.CyclicConnectivity
public import PaperLib.GroupTheory.PowerGraph.OrderSupergraph
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import PaperLib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# Cyclic Separability of Order Supergraphs of EPPO, EPO, Symmetric, and Alternating Groups

This module formalizes Theorem 2.3, Corollary 2.4, Theorem 2.6, and Theorem 2.7 of Panda and Ray
(`arXiv:2501.12307`), characterizing when the order supergraph `Group.orderSupergraph G` is
cyclically separable for finite EPPO groups, finite EPO groups, symmetric groups `S_n`, and
alternating groups `A_n`:

1. **Star-of-cliques decomposition and EPPO/EPO characterizations (Theorem 2.3 & Corollary 2.4)**:
   removing the universal identity vertex `{1}` from `Group.orderSupergraph G` for an EPPO group `G`
   yields the disjoint anti-complete union of the prime-power cliques `Group.pElementSet G p`
   (capturing the join decompositions `S({e}) ∨ (Γ₁ + Γ₂)` and `S({e}) ∨ (Γ₁ + Γ₂ + Γ₃)` of
   Figures 2 and 3 in `main.tex`), from which cyclic separability is equivalent to the existence of
   two distinct primes whose `p`-element sets each have size at least `3`. Combining this with the
   Cauchy/Sylow cardinality thresholds yields Theorem 2.3
   (`isCyclicallySeparable_orderSupergraph_of_isEPPO_iff`) and Corollary 2.4
   (`isCyclicallySeparable_orderSupergraph_of_isEPO_iff`).
2. **Symmetric and alternating groups (Theorems 2.6 & 2.7)**: constructs explicit families of
   `n`-cycles, `(n - 1)`-cycles, and double transpositions in `Equiv.Perm (Fin n)` and
   `alternatingGroup (Fin n)` for `4 ≤ n`, and combines them with minimum-order obstructions for
   `1 ≤ n ≤ 3` to establish `isCyclicallySeparable_orderSupergraph_perm_iff` and
   `isCyclicallySeparable_orderSupergraph_alternatingGroup_iff`.
3. **Intended-domain witnesses**: verifies that `alternatingGroup (Fin 4)` is a finite EPO group
   whose order supergraph is cyclically separable, and contrasts `DihedralGroup 3` (non-separable
   EPO group of order `6`) with `DihedralGroup 5` (separable EPO group of order `10`).

## Main declarations

* `Papers.arxiv_2501_12307.isCyclicallySeparable_orderSupergraph_of_isEPPO_iff`:
  characterization of cyclic separability of `Group.orderSupergraph G` for finite EPPO groups
  (Theorem 2.3).
* `Papers.arxiv_2501_12307.isCyclicallySeparable_orderSupergraph_of_isEPO_iff`:
  characterization of cyclic separability of `Group.orderSupergraph G` for finite EPO groups
  (Corollary 2.4).
* `Papers.arxiv_2501_12307.isCyclicallySeparable_orderSupergraph_perm_iff`: characterization of
  cyclic separability of `Group.orderSupergraph (Equiv.Perm (Fin n))` for `n ≥ 1` (Theorem 2.6).
* `Papers.arxiv_2501_12307.isCyclicallySeparable_orderSupergraph_alternatingGroup_iff`:
  characterization of cyclic separability of `Group.orderSupergraph (alternatingGroup (Fin n))` for
  `n ≥ 1` (Theorem 2.7).

## Source correspondence

* `main.tex` (`arXiv:2501.12307v2`, Theorem 2.3,
  lines 183–262, including Figures 2 and 3):
  `isCyclicallySeparable_orderSupergraph_of_isEPPO_iff`.
* `main.tex` (`arXiv:2501.12307v2`, Corollary 2.4, lines 265–272):
  `isCyclicallySeparable_orderSupergraph_of_isEPO_iff`.
* `main.tex` (`arXiv:2501.12307v2`, Theorem 2.6,
  lines 379–386): `isCyclicallySeparable_orderSupergraph_perm_iff`.
* `main.tex` (`arXiv:2501.12307v2`, Theorem 2.7, lines 388–397):
  `isCyclicallySeparable_orderSupergraph_alternatingGroup_iff`.

## Formalization notes

* In the proof of Theorem 2.6 (`main.tex`, line 385), the cardinality of the conjugacy class of
  `n`-cycles in `S_n` (`n ≥ 4`) is written `n! / (n * 1!) = n - 1 ≥ 3` rather than `(n - 1)! ≥ 3`
  (a counterexample at `n = 4` is formalized in
  `Papers/arxiv_2501_12307/NilpotentCounterexamples.lean`); the lower bound `≥ 3` remains valid.
-/

public section

namespace Papers.arxiv_2501_12307

/-! ### 1. EPPO and EPO Groups (Theorem 2.3 and Corollary 2.4) -/

/-- In a finite EPPO group `G`, deleting the universal vertex `1` decomposes
`Group.orderSupergraph G` into the pairwise disjoint, pairwise anti-complete cliques
`Group.pElementSet G p` over all primes `p` (Figures 2 and 3 of Panda–Ray). Consequently,
`Group.orderSupergraph G` is cyclically separable if and only if at least two distinct primes `p`
and `q` satisfy `3 ≤ (Group.pElementSet G p).encard` and `3 ≤ (Group.pElementSet G q).encard`. -/
theorem isCyclicallySeparable_orderSupergraph_iff_exists_pElementSet_of_isEPPO
    {G : Type*} [Group G] [Finite G] [Group.IsEPPO G] :
    (Group.orderSupergraph G).IsCyclicallySeparable ↔
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
        3 ≤ (Group.pElementSet G p).encard ∧ 3 ≤ (Group.pElementSet G q).encard := by
  have huniv : ∀ u ∈ ({1} : Set G), ∀ v : G, u ≠ v → (Group.orderSupergraph G).Adj u v := by
    rintro _ rfl v hne
    exact Group.orderSupergraph_adj_one_left.mpr hne.symm
  rw [← SimpleGraph.isCyclicallySeparable_induce_compl_iff_of_universal huniv]
  let P : {p : ℕ // p.Prime} → Set ↑(({1} : Set G)ᶜ) :=
    fun p ↦ Subtype.val ⁻¹' Group.pElementSet G p.1
  have hcover : (⋃ p : {p : ℕ // p.Prime}, P p) = Set.univ := by
    ext x
    simp only [P, Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
    exact Set.mem_iUnion.mp
      ((Set.ext_iff.mp (Group.iUnion_pElementSet_eq_compl_one (G := G)) x.1).mpr x.2)
  have hdisj : Pairwise fun p q : {p : ℕ // p.Prime} ↦ Disjoint (P p) (P q) := fun p q hpq ↦
    (Group.disjoint_pElementSet p.2 q.2 (Subtype.coe_ne_coe.mpr hpq)).preimage Subtype.val
  have hcl : ∀ p : {p : ℕ // p.Prime},
      ((Group.orderSupergraph G).induce ({1} : Set G)ᶜ).IsClique (P p) :=
    fun p _ hx _ hy hxy ↦
      Group.isClique_orderSupergraph_pElementSet p.2 hx hy (Subtype.coe_ne_coe.mpr hxy)
  have hanti : ∀ p q : {p : ℕ // p.Prime}, p ≠ q → ∀ x ∈ P p, ∀ y ∈ P q,
      ¬ ((Group.orderSupergraph G).induce ({1} : Set G)ᶜ).Adj x y :=
    fun p q hpq _ hx _ hy ↦
      Group.not_orderSupergraph_adj_of_mem_pElementSet p.2 q.2 (Subtype.coe_ne_coe.mpr hpq) hx hy
  have hencard : ∀ p : {p : ℕ // p.Prime}, (P p).encard = (Group.pElementSet G p.1).encard := by
    intro p
    rw [← Subtype.val_injective.encard_image (P p)]
    congr 1
    ext g
    simp only [P, Set.mem_image, Set.mem_preimage, Subtype.exists]
    exact ⟨fun ⟨_, _, hg, rfl⟩ ↦ hg, fun hg ↦ ⟨g, hg.1, hg, rfl⟩⟩
  rw [SimpleGraph.isCyclicallySeparable_iff_of_antiComplete_clique_cover hcover hdisj hcl hanti]
  constructor
  · rintro ⟨⟨p, hp⟩, ⟨q, hq⟩, hpq, h3p, h3q⟩
    rw [hencard] at h3p h3q
    exact ⟨p, q, hp, hq, Subtype.coe_ne_coe.mpr hpq, h3p, h3q⟩
  · rintro ⟨p, q, hp, hq, hpq, h3p, h3q⟩
    refine ⟨⟨p, hp⟩, ⟨q, hq⟩, fun h ↦ hpq (congrArg Subtype.val h), ?_, ?_⟩ <;> rwa [hencard]

/-- Star-of-cliques non-separability obstruction (Figures 2 and 3 of Panda–Ray): if `G` is a
finite EPPO group in which every prime `q ≠ p₀` satisfies `(Group.pElementSet G q).encard ≤ 2`,
then `Group.orderSupergraph G` is not cyclically separable. -/
theorem not_isCyclicallySeparable_orderSupergraph_of_encard_pElementSet_le_two
    {G : Type*} [Group G] [Finite G] [Group.IsEPPO G] (p₀ : ℕ)
    (hsmall : ∀ q : ℕ, q.Prime → q ≠ p₀ → (Group.pElementSet G q).encard ≤ 2) :
    ¬ (Group.orderSupergraph G).IsCyclicallySeparable := by
  rw [isCyclicallySeparable_orderSupergraph_iff_exists_pElementSet_of_isEPPO]
  rintro ⟨p, q, hp, hq, hpq, h3p, h3q⟩
  by_cases hpp₀ : p = p₀
  · subst hpp₀
    exact (by decide : ¬ ((3 : ℕ∞) ≤ 2)) (h3q.trans (hsmall q hq hpq.symm))
  · exact (by decide : ¬ ((3 : ℕ∞) ≤ 2)) (h3p.trans (hsmall p hp hpp₀))

private lemma three_le_encard_pElementSet_iff_dvd_of_five_le
    {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    3 ≤ (Group.pElementSet G p).encard ↔ p ∣ Nat.card G := by
  refine ⟨fun h3 ↦ ?_, fun hdvd ↦
    (by decide : (3 : ℕ∞) ≤ 4).trans (Group.four_le_encard_pElementSet_of_five_le hp hp5 hdvd)⟩
  by_contra hndvd
  rw [Group.pElementSet_eq_empty_of_not_dvd hp hndvd, Set.encard_empty] at h3
  exact (by decide : ¬ ((3 : ℕ∞) ≤ 0)) h3

private lemma prime_eq_two_or_three_or_five_le {p : ℕ} (hp : p.Prime) :
    p = 2 ∨ p = 3 ∨ 5 ≤ p := by
  have h2 : 2 ≤ p := hp.two_le
  by_cases h5 : 5 ≤ p
  · exact Or.inr (Or.inr h5)
  · interval_cases p
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact absurd hp (by decide)

private lemma eppos_ordered_pair_imp
    {G : Type*} [Group G] [Finite G] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p)
    (h3p : 3 ≤ (Group.pElementSet G p).encard)
    (h3q : 3 ≤ (Group.pElementSet G q).encard) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 ≤ q ∧ q < p ∧ p * q ∣ Nat.card G) ∨
      (((∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ Nat.card G) ∧
          (∃ P : Sylow 3 G,
            (P : Subgroup G) ≠ ⊥ ∧ (Nat.card P ≠ 3 ∨ ¬ (P : Subgroup G).Normal))) ∨
        ((∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ Nat.card G) ∧
          (∃ P : Sylow 2 G,
            (P : Subgroup G) ≠ ⊥ ∧ (Nat.card P ≠ 2 ∨ ¬ (P : Subgroup G).Normal))) ∨
        ((∃ P : Sylow 3 G,
            (P : Subgroup G) ≠ ⊥ ∧ (Nat.card P ≠ 3 ∨ ¬ (P : Subgroup G).Normal)) ∧
          (∃ P : Sylow 2 G,
            (P : Subgroup G) ≠ ⊥ ∧ (Nat.card P ≠ 2 ∨ ¬ (P : Subgroup G).Normal)))) := by
  rcases prime_eq_two_or_three_or_five_le hq with rfl | rfl | hq5
  · have hsyl2 := (Group.three_le_encard_pElementSet_iff_of_two_or_three (Or.inl rfl)).mp h3q
    rcases prime_eq_two_or_three_or_five_le hp with rfl | rfl | hp5
    · omega
    · have hsyl3 := (Group.three_le_encard_pElementSet_iff_of_two_or_three (Or.inr rfl)).mp h3p
      exact Or.inr (Or.inr (Or.inr ⟨hsyl3, hsyl2⟩))
    · have hdvd := (three_le_encard_pElementSet_iff_dvd_of_five_le hp hp5).mp h3p
      exact Or.inr (Or.inr (Or.inl ⟨⟨p, hp, hp5, hdvd⟩, hsyl2⟩))
  · have hsyl3 := (Group.three_le_encard_pElementSet_iff_of_two_or_three (Or.inr rfl)).mp h3q
    rcases prime_eq_two_or_three_or_five_le hp with rfl | rfl | hp5
    · omega
    · omega
    · have hdvd := (three_le_encard_pElementSet_iff_dvd_of_five_le hp hp5).mp h3p
      exact Or.inr (Or.inl ⟨⟨p, hp, hp5, hdvd⟩, hsyl3⟩)
  · have hp5 : 5 ≤ p := by omega
    have hpdvd := (three_le_encard_pElementSet_iff_dvd_of_five_le hp hp5).mp h3p
    have hqdvd := (three_le_encard_pElementSet_iff_dvd_of_five_le hq hq5).mp h3q
    have hcop : Nat.Coprime p q :=
      hp.coprime_iff_not_dvd.mpr fun hdvd ↦ (Nat.le_of_dvd hq.pos hdvd).not_gt hqp
    exact Or.inl ⟨p, q, hp, hq, hq5, hqp, hcop.mul_dvd_of_dvd_of_dvd hpdvd hqdvd⟩

/-- **Theorem 2.3** (Panda–Ray): for a finite EPPO group `G`, the order supergraph
`Group.orderSupergraph G` is cyclically separable if and only if either `p * q ∣ Nat.card G` for
some primes `p > q ≥ 5`, or at least two of the following hold: (i) `p ∣ Nat.card G` for some prime
`p ≥ 5`; (ii) `G` has a nontrivial Sylow `3`-subgroup that is not of order `3` or not normal;
(iii) `G` has a nontrivial Sylow `2`-subgroup that is not of order `2` or not normal. -/
theorem isCyclicallySeparable_orderSupergraph_of_isEPPO_iff
    {G : Type*} [Group G] [Finite G] [Group.IsEPPO G] :
    (Group.orderSupergraph G).IsCyclicallySeparable ↔
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 ≤ q ∧ q < p ∧ p * q ∣ Nat.card G) ∨
        (((∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ Nat.card G) ∧
            (∃ P : Sylow 3 G,
              (P : Subgroup G) ≠ ⊥ ∧ (Nat.card P ≠ 3 ∨ ¬ (P : Subgroup G).Normal))) ∨
          ((∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ Nat.card G) ∧
            (∃ P : Sylow 2 G,
              (P : Subgroup G) ≠ ⊥ ∧ (Nat.card P ≠ 2 ∨ ¬ (P : Subgroup G).Normal))) ∨
          ((∃ P : Sylow 3 G,
              (P : Subgroup G) ≠ ⊥ ∧ (Nat.card P ≠ 3 ∨ ¬ (P : Subgroup G).Normal)) ∧
            (∃ P : Sylow 2 G,
              (P : Subgroup G) ≠ ⊥ ∧ (Nat.card P ≠ 2 ∨ ¬ (P : Subgroup G).Normal)))) := by
  rw [isCyclicallySeparable_orderSupergraph_iff_exists_pElementSet_of_isEPPO]
  constructor
  · rintro ⟨p, q, hp, hq, hpq, h3p, h3q⟩
    rcases lt_or_gt_of_ne hpq with hpq_lt | hqp_lt
    · exact eppos_ordered_pair_imp hq hp hpq_lt h3q h3p
    · exact eppos_ordered_pair_imp hp hq hqp_lt h3p h3q
  · rintro (⟨p, q, hp, hq, hq5, hqp, hpq_dvd⟩ |
        ⟨⟨p, hp, hp5, hpdvd⟩, hsyl3⟩ | ⟨⟨p, hp, hp5, hpdvd⟩, hsyl2⟩ | ⟨hsyl3, hsyl2⟩)
    · have hp5 : 5 ≤ p := by omega
      exact ⟨p, q, hp, hq, by omega,
        (three_le_encard_pElementSet_iff_dvd_of_five_le hp hp5).mpr
          ((dvd_mul_right p q).trans hpq_dvd),
        (three_le_encard_pElementSet_iff_dvd_of_five_le hq hq5).mpr
          ((dvd_mul_left q p).trans hpq_dvd)⟩
    · exact ⟨p, 3, hp, Nat.prime_three, by omega,
        (three_le_encard_pElementSet_iff_dvd_of_five_le hp hp5).mpr hpdvd,
        (Group.three_le_encard_pElementSet_iff_of_two_or_three (Or.inr rfl)).mpr hsyl3⟩
    · exact ⟨p, 2, hp, Nat.prime_two, by omega,
        (three_le_encard_pElementSet_iff_dvd_of_five_le hp hp5).mpr hpdvd,
        (Group.three_le_encard_pElementSet_iff_of_two_or_three (Or.inl rfl)).mpr hsyl2⟩
    · exact ⟨3, 2, Nat.prime_three, Nat.prime_two, by decide,
        (Group.three_le_encard_pElementSet_iff_of_two_or_three (Or.inr rfl)).mpr hsyl3,
        (Group.three_le_encard_pElementSet_iff_of_two_or_three (Or.inl rfl)).mpr hsyl2⟩

/-- **Corollary 2.4** (Panda–Ray): for a finite EPO group `G`, the order supergraph
`Group.orderSupergraph G` is cyclically separable if and only if either `p * q ∣ Nat.card G` for
some primes `p > q ≥ 5`, or at least two of the following hold: (i) `p ∣ Nat.card G` for some prime
`p ≥ 5`; (ii) `G` has a Sylow `3`-subgroup that is not cyclic or not normal; (iii) `G` has a Sylow
`2`-subgroup that is not cyclic or not normal. -/
theorem isCyclicallySeparable_orderSupergraph_of_isEPO_iff
    {G : Type*} [Group G] [Finite G] [Group.IsEPO G] :
    (Group.orderSupergraph G).IsCyclicallySeparable ↔
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 ≤ q ∧ q < p ∧ p * q ∣ Nat.card G) ∨
        (((∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ Nat.card G) ∧
            (∃ P : Sylow 3 G, ¬ IsCyclic P ∨ ¬ (P : Subgroup G).Normal)) ∨
          ((∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ Nat.card G) ∧
            (∃ P : Sylow 2 G, ¬ IsCyclic P ∨ ¬ (P : Subgroup G).Normal)) ∨
          ((∃ P : Sylow 3 G, ¬ IsCyclic P ∨ ¬ (P : Subgroup G).Normal) ∧
            (∃ P : Sylow 2 G, ¬ IsCyclic P ∨ ¬ (P : Subgroup G).Normal))) := by
  rw [isCyclicallySeparable_orderSupergraph_of_isEPPO_iff,
    Group.sylow_nontrivial_and_card_ne_or_not_normal_iff_of_isEPO (G := G) (Or.inr rfl),
    Group.sylow_nontrivial_and_card_ne_or_not_normal_iff_of_isEPO (G := G) (Or.inl rfl)]

/-! ### 2. Symmetric Groups `S_n` (Theorem 2.6) -/

private lemma three_le_encard_of_mem {α : Type*} {S : Set α} {x₁ x₂ x₃ : α}
    (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) (hx₃ : x₃ ∈ S)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) :
    3 ≤ S.encard := by
  classical
  let F : Finset α := {x₁, x₂, x₃}
  have hsub : (F : Set α) ⊆ S := by
    intro x hx
    simp only [F, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : F.card = 3 := by
    simp [F, h12, h13, h23]
  calc (3 : ℕ∞) = (F.card : ℕ∞) := by rw [hcard]; rfl
    _ = (F : Set α).encard := (Set.encard_coe_eq_coe_finsetCard F).symm
    _ ≤ S.encard := Set.encard_le_encard hsub

private lemma isCyclicallySeparable_orderSupergraph_of_orderOf_slices
    {G : Type*} [Group G] {d₁ d₂ : ℕ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hnd₁₂ : ¬ d₁ ∣ d₂) (hnd₂₁ : ¬ d₂ ∣ d₁)
    (hc₁ : 3 ≤ {g : G | orderOf g = d₁}.encard)
    (hc₂ : 3 ≤ {g : G | orderOf g = d₂}.encard) :
    (Group.orderSupergraph G).IsCyclicallySeparable := by
  refine SimpleGraph.isCyclicallySeparable_of_antiComplete_cliques
    (Group.isClique_orderSupergraph_setOf_orderOf_eq hd₁)
    (Group.isClique_orderSupergraph_setOf_orderOf_eq hd₂)
    hc₁ hc₂ ?_ ?_
  · refine Set.disjoint_left.mpr fun g hg₁ hg₂ ↦ hnd₁₂ ?_
    rw [← hg₁, ← hg₂]
  · intro a ha b hb hadj
    rcases (Group.orderSupergraph_adj.mp hadj).2.2.2 with hdvd | hdvd
    · exact hnd₁₂ (ha ▸ hb ▸ hdvd)
    · exact hnd₂₁ (ha ▸ hb ▸ hdvd)

private lemma orderOf_formPerm_of_nodup {α : Type*} [Finite α] [DecidableEq α] {l : List α}
    (hl : l.Nodup) (h2 : 2 ≤ l.length) :
    orderOf l.formPerm = l.length := by
  let _ := Fintype.ofFinite α
  have hne : ∀ x : α, l ≠ [x] := fun x hx ↦ by rw [hx, List.length_singleton] at h2; omega
  rw [(List.isCycle_formPerm hl h2).orderOf, List.support_formPerm_of_nodup l hl hne,
    List.card_toFinset, List.dedup_eq_self.mpr hl]

private lemma formPerm_mem_alternatingGroup_of_odd {α : Type*} [Fintype α] [DecidableEq α]
    {l : List α} (hl : l.Nodup) (h2 : 2 ≤ l.length) (hodd : Odd l.length) :
    l.formPerm ∈ alternatingGroup α := by
  have hne : ∀ x : α, l ≠ [x] := fun x hx ↦ by rw [hx, List.length_singleton] at h2; omega
  rw [Equiv.Perm.mem_alternatingGroup, (List.isCycle_formPerm hl h2).sign,
    List.support_formPerm_of_nodup l hl hne, List.card_toFinset, List.dedup_eq_self.mpr hl]
  obtain ⟨k, hk⟩ := hodd
  rw [hk, pow_add, pow_mul, Int.units_sq, one_pow, one_mul, pow_one, neg_neg]

private lemma sign_conj_eq {α : Type*} [Fintype α] [DecidableEq α]
    (τ σ : Equiv.Perm α) :
    Equiv.Perm.sign (MulAut.conj τ σ) = Equiv.Perm.sign σ := by
  rw [MulAut.conj_apply, map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]

private lemma exists_three_full_cycles_fin {n : ℕ} (hn : 4 ≤ n) :
    ∃ σ₁ σ₂ σ₃ : Equiv.Perm (Fin n),
      orderOf σ₁ = n ∧ orderOf σ₂ = n ∧ orderOf σ₃ = n ∧
      (Odd n → σ₁ ∈ alternatingGroup (Fin n) ∧
        σ₂ ∈ alternatingGroup (Fin n) ∧ σ₃ ∈ alternatingGroup (Fin n)) ∧
      σ₁ ≠ σ₂ ∧ σ₁ ≠ σ₃ ∧ σ₂ ≠ σ₃ := by
  let a₀ : Fin n := ⟨0, by omega⟩
  let a₁ : Fin n := ⟨1, by omega⟩
  let a₂ : Fin n := ⟨2, by omega⟩
  let a₃ : Fin n := ⟨3, by omega⟩
  let l : List (Fin n) := List.finRange n
  have hl : l.Nodup := List.nodup_finRange n
  have hlen : l.length = n := List.length_finRange
  have h2 : 2 ≤ l.length := by omega
  let σ₁ : Equiv.Perm (Fin n) := l.formPerm
  let σ₂ : Equiv.Perm (Fin n) := MulAut.conj (Equiv.swap a₁ a₂) σ₁
  let σ₃ : Equiv.Perm (Fin n) := MulAut.conj (Equiv.swap a₁ a₃) σ₁
  have hord₁ : orderOf σ₁ = n := (orderOf_formPerm_of_nodup hl h2).trans hlen
  have hord₂ : orderOf σ₂ = n := ((MulAut.conj (Equiv.swap a₁ a₂)).orderOf_eq σ₁).trans hord₁
  have hord₃ : orderOf σ₃ = n := ((MulAut.conj (Equiv.swap a₁ a₃)).orderOf_eq σ₁).trans hord₁
  have hσ₁_a₀ : σ₁ a₀ = a₁ := by
    simpa [l, a₀, a₁] using List.formPerm_apply_lt_getElem l hl 0 (by omega)
  have hσ₂_a₀ : σ₂ a₀ = a₂ := by
    have hsw : Equiv.swap a₁ a₂ a₀ = a₀ :=
      Equiv.swap_apply_of_ne_of_ne (by simp [a₀, a₁]) (by simp [a₀, a₂])
    change (Equiv.swap a₁ a₂ * σ₁ * (Equiv.swap a₁ a₂)⁻¹) a₀ = a₂
    rw [Equiv.swap_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hsw, hσ₁_a₀,
      Equiv.swap_apply_left]
  have hσ₃_a₀ : σ₃ a₀ = a₃ := by
    have hsw : Equiv.swap a₁ a₃ a₀ = a₀ :=
      Equiv.swap_apply_of_ne_of_ne (by simp [a₀, a₁]) (by simp [a₀, a₃])
    change (Equiv.swap a₁ a₃ * σ₁ * (Equiv.swap a₁ a₃)⁻¹) a₀ = a₃
    rw [Equiv.swap_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hsw, hσ₁_a₀,
      Equiv.swap_apply_left]
  refine ⟨σ₁, σ₂, σ₃, hord₁, hord₂, hord₃, fun hodd ↦ ?_, ?_, ?_, ?_⟩
  · have hmem₁ : σ₁ ∈ alternatingGroup (Fin n) :=
      formPerm_mem_alternatingGroup_of_odd hl h2 (hlen.symm ▸ hodd)
    have hs₁ : Equiv.Perm.sign σ₁ = 1 := Equiv.Perm.mem_alternatingGroup.mp hmem₁
    exact ⟨hmem₁,
      Equiv.Perm.mem_alternatingGroup.mpr ((sign_conj_eq _ _).trans hs₁),
      Equiv.Perm.mem_alternatingGroup.mpr ((sign_conj_eq _ _).trans hs₁)⟩
  · intro h; have := congrArg (· a₀) h; simp [hσ₁_a₀, hσ₂_a₀, a₁, a₂] at this
  · intro h; have := congrArg (· a₀) h; simp [hσ₁_a₀, hσ₃_a₀, a₁, a₃] at this
  · intro h; have := congrArg (· a₀) h; simp [hσ₂_a₀, hσ₃_a₀, a₂, a₃] at this

private lemma exists_three_subfull_cycles_fin {n : ℕ} (hn : 4 ≤ n) :
    ∃ μ₁ μ₂ μ₃ : Equiv.Perm (Fin n),
      orderOf μ₁ = n - 1 ∧ orderOf μ₂ = n - 1 ∧ orderOf μ₃ = n - 1 ∧
      (Odd (n - 1) → μ₁ ∈ alternatingGroup (Fin n) ∧
        μ₂ ∈ alternatingGroup (Fin n) ∧ μ₃ ∈ alternatingGroup (Fin n)) ∧
      μ₁ ≠ μ₂ ∧ μ₁ ≠ μ₃ ∧ μ₂ ≠ μ₃ := by
  let a₀ : Fin n := ⟨0, by omega⟩
  let a₁ : Fin n := ⟨1, by omega⟩
  let a₂ : Fin n := ⟨2, by omega⟩
  let l : List (Fin n) := (List.finRange n).tail
  have hl : l.Nodup := (List.nodup_finRange n).tail
  have hlen : l.length = n - 1 := by rw [List.length_tail, List.length_finRange]
  have h2 : 2 ≤ l.length := by omega
  have ha₀_notMem : a₀ ∉ l := by
    have hnd := List.nodup_finRange n
    have hget : (List.finRange n)[0]'(by simp; omega) = a₀ := by simp [a₀]
    rcases hfr : List.finRange n with _ | ⟨x, xs⟩
    · have := congrArg List.length hfr; simp at this; omega
    · simp only [hfr, List.getElem_cons_zero] at hget
      rw [hfr, hget, List.nodup_cons] at hnd
      simpa [l, hfr] using hnd.1
  let μ₁ : Equiv.Perm (Fin n) := l.formPerm
  let μ₂ : Equiv.Perm (Fin n) := MulAut.conj (Equiv.swap a₀ a₁) μ₁
  let μ₃ : Equiv.Perm (Fin n) := MulAut.conj (Equiv.swap a₀ a₂) μ₁
  have hord₁ : orderOf μ₁ = n - 1 := (orderOf_formPerm_of_nodup hl h2).trans hlen
  have hord₂ : orderOf μ₂ = n - 1 := ((MulAut.conj (Equiv.swap a₀ a₁)).orderOf_eq μ₁).trans hord₁
  have hord₃ : orderOf μ₃ = n - 1 := ((MulAut.conj (Equiv.swap a₀ a₂)).orderOf_eq μ₁).trans hord₁
  have hμ₁_a₀ : μ₁ a₀ = a₀ := List.formPerm_apply_of_notMem ha₀_notMem
  have hμ₁_a₁ : μ₁ a₁ = a₂ := by
    have hstep := List.formPerm_apply_lt_getElem l hl 0 (by omega)
    have hl0 : l[0]'(by omega) = a₁ := by simp [l, a₁]
    have hl1 : l[1]'(by omega) = a₂ := by simp [l, a₂]
    rwa [hl0, hl1] at hstep
  have hμ₂_a₁ : μ₂ a₁ = a₁ := by
    change (Equiv.swap a₀ a₁ * μ₁ * (Equiv.swap a₀ a₁)⁻¹) a₁ = a₁
    rw [Equiv.swap_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      Equiv.swap_apply_right, hμ₁_a₀, Equiv.swap_apply_left]
  have hμ₃_a₁ : μ₃ a₁ = a₀ := by
    have hsw : Equiv.swap a₀ a₂ a₁ = a₁ :=
      Equiv.swap_apply_of_ne_of_ne (by simp [a₁, a₀]) (by simp [a₁, a₂])
    change (Equiv.swap a₀ a₂ * μ₁ * (Equiv.swap a₀ a₂)⁻¹) a₁ = a₀
    rw [Equiv.swap_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hsw, hμ₁_a₁,
      Equiv.swap_apply_right]
  refine ⟨μ₁, μ₂, μ₃, hord₁, hord₂, hord₃, fun hodd ↦ ?_, ?_, ?_, ?_⟩
  · have hmem₁ : μ₁ ∈ alternatingGroup (Fin n) :=
      formPerm_mem_alternatingGroup_of_odd hl h2 (hlen.symm ▸ hodd)
    have hs₁ : Equiv.Perm.sign μ₁ = 1 := Equiv.Perm.mem_alternatingGroup.mp hmem₁
    exact ⟨hmem₁,
      Equiv.Perm.mem_alternatingGroup.mpr ((sign_conj_eq _ _).trans hs₁),
      Equiv.Perm.mem_alternatingGroup.mpr ((sign_conj_eq _ _).trans hs₁)⟩
  · intro h; have := congrArg (· a₁) h; simp [hμ₁_a₁, hμ₂_a₁, a₁, a₂] at this
  · intro h; have := congrArg (· a₁) h; simp [hμ₁_a₁, hμ₃_a₁, a₀, a₂] at this
  · intro h; have := congrArg (· a₁) h; simp [hμ₂_a₁, hμ₃_a₁, a₀, a₁] at this

/-- **Theorem 2.6** (Panda–Ray): for every positive integer `1 ≤ n`, the order supergraph of the
symmetric group `Equiv.Perm (Fin n)` is cyclically separable if and only if `4 ≤ n`. -/
theorem isCyclicallySeparable_orderSupergraph_perm_iff {n : ℕ} (hn : 1 ≤ n) :
    (Group.orderSupergraph (Equiv.Perm (Fin n))).IsCyclicallySeparable ↔ 4 ≤ n := by
  refine ⟨fun hsep ↦ ?_, fun hn4 ↦ ?_⟩
  · by_contra! hlt
    interval_cases n
    · exact SimpleGraph.not_isCyclicallySeparable_of_natCard_lt_six
        (by rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide) hsep
    · exact SimpleGraph.not_isCyclicallySeparable_of_natCard_lt_six
        (by rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide) hsep
    · refine SimpleGraph.not_isCyclicallySeparable_of_preconnected_of_encard_le_six
        Group.connected_orderSupergraph.preconnected ?_ hsep
      rw [ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
      decide
  · obtain ⟨σ₁, σ₂, σ₃, hσ₁, hσ₂, hσ₃, -, hneσ₁₂, hneσ₁₃, hneσ₂₃⟩ :=
      exists_three_full_cycles_fin hn4
    obtain ⟨μ₁, μ₂, μ₃, hμ₁, hμ₂, hμ₃, -, hneμ₁₂, hneμ₁₃, hneμ₂₃⟩ :=
      exists_three_subfull_cycles_fin hn4
    have hnd1 : ¬ n ∣ n - 1 := fun hdvd ↦ by
      have := Nat.le_of_dvd (by omega) hdvd; omega
    have hnd2 : ¬ (n - 1) ∣ n := fun hdvd ↦ by
      have h1 : n - 1 ∣ 1 := by
        have heq : n = (n - 1) + 1 := by omega
        exact (Nat.dvd_add_right (dvd_refl (n - 1))).mp (heq ▸ hdvd)
      have := Nat.le_of_dvd (by omega) h1
      omega
    exact isCyclicallySeparable_orderSupergraph_of_orderOf_slices
      (by omega) (by omega) hnd1 hnd2
      (three_le_encard_of_mem hσ₁ hσ₂ hσ₃ hneσ₁₂ hneσ₁₃ hneσ₂₃)
      (three_le_encard_of_mem hμ₁ hμ₂ hμ₃ hneμ₁₂ hneμ₁₃ hneμ₂₃)

/-! ### 3. Alternating Groups `A_n` (Theorem 2.7) -/

private lemma doubleSwap_mem_and_orderOf_two {α : Type*} [Fintype α] [DecidableEq α]
    {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Equiv.swap a b * Equiv.swap c d ∈ alternatingGroup α ∧
      orderOf (Equiv.swap a b * Equiv.swap c d) = 2 ∧
      (Equiv.swap a b * Equiv.swap c d) a = b := by
  have hmem : Equiv.swap a b * Equiv.swap c d ∈ alternatingGroup α :=
    Equiv.Perm.mul_mem_alternatingGroup_of_isSwap
      (Equiv.Perm.swap_isSwap_iff.mpr hab) (Equiv.Perm.swap_isSwap_iff.mpr hcd)
  have hap : (Equiv.swap a b * Equiv.swap c d) a = b := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hac had, Equiv.swap_apply_left]
  have hsq : (Equiv.swap a b * Equiv.swap c d) ^ 2 = 1 := by
    ext x
    simp only [sq, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, Equiv.swap_apply_def]
    split_ifs <;> simp_all
  have hne1 : Equiv.swap a b * Equiv.swap c d ≠ 1 := fun h1 ↦ by
    have := congrArg (· a) h1
    rw [hap, Equiv.Perm.one_apply] at this
    exact hab this.symm
  exact ⟨hmem, orderOf_eq_prime hsq hne1, hap⟩

private lemma three_le_encard_orderOf_two_alternatingGroup {n : ℕ} (hn : 4 ≤ n) :
    3 ≤ {g : alternatingGroup (Fin n) | orderOf g = 2}.encard := by
  let a₀ : Fin n := ⟨0, by omega⟩
  let a₁ : Fin n := ⟨1, by omega⟩
  let a₂ : Fin n := ⟨2, by omega⟩
  let a₃ : Fin n := ⟨3, by omega⟩
  have h01 : a₀ ≠ a₁ := by simp [a₀, a₁]
  have h02 : a₀ ≠ a₂ := by simp [a₀, a₂]
  have h03 : a₀ ≠ a₃ := by simp [a₀, a₃]
  have h12 : a₁ ≠ a₂ := by simp [a₁, a₂]
  have h13 : a₁ ≠ a₃ := by simp [a₁, a₃]
  have h23 : a₂ ≠ a₃ := by simp [a₂, a₃]
  obtain ⟨hm₁, ho₁, ha₁⟩ := doubleSwap_mem_and_orderOf_two h01 h02 h03 h12 h13 h23
  obtain ⟨hm₂, ho₂, ha₂⟩ := doubleSwap_mem_and_orderOf_two h02 h01 h03 h12.symm h23 h13
  obtain ⟨hm₃, ho₃, ha₃⟩ := doubleSwap_mem_and_orderOf_two h03 h01 h02 h13.symm h23.symm h12
  let g₁ : alternatingGroup (Fin n) := ⟨_, hm₁⟩
  let g₂ : alternatingGroup (Fin n) := ⟨_, hm₂⟩
  let g₃ : alternatingGroup (Fin n) := ⟨_, hm₃⟩
  refine three_le_encard_of_mem (x₁ := g₁) (x₂ := g₂) (x₃ := g₃)
    ((Subgroup.orderOf_coe g₁).symm.trans ho₁)
    ((Subgroup.orderOf_coe g₂).symm.trans ho₂)
    ((Subgroup.orderOf_coe g₃).symm.trans ho₃) ?_ ?_ ?_
  · intro h; have := congrArg (fun g : alternatingGroup (Fin n) ↦ (g : Equiv.Perm (Fin n)) a₀) h
    exact h12 (ha₁.symm.trans (this.trans ha₂))
  · intro h; have := congrArg (fun g : alternatingGroup (Fin n) ↦ (g : Equiv.Perm (Fin n)) a₀) h
    exact h13 (ha₁.symm.trans (this.trans ha₃))
  · intro h; have := congrArg (fun g : alternatingGroup (Fin n) ↦ (g : Equiv.Perm (Fin n)) a₀) h
    exact h23 (ha₂.symm.trans (this.trans ha₃))

/-- **Theorem 2.7** (Panda–Ray): for every positive integer `1 ≤ n`, the order supergraph of the
alternating group `alternatingGroup (Fin n)` is cyclically separable if and only if `4 ≤ n`. -/
theorem isCyclicallySeparable_orderSupergraph_alternatingGroup_iff {n : ℕ} (hn : 1 ≤ n) :
    (Group.orderSupergraph (alternatingGroup (Fin n))).IsCyclicallySeparable ↔ 4 ≤ n := by
  refine ⟨fun hsep ↦ ?_, fun hn4 ↦ ?_⟩
  · by_contra! hlt
    interval_cases n
    · exact SimpleGraph.not_isCyclicallySeparable_of_natCard_lt_six
        (by rw [Nat.card_unique]; decide) hsep
    · exact SimpleGraph.not_isCyclicallySeparable_of_natCard_lt_six
        (by rw [nat_card_alternatingGroup, Nat.card_fin]; decide) hsep
    · exact SimpleGraph.not_isCyclicallySeparable_of_natCard_lt_six
        (by rw [nat_card_alternatingGroup, Nat.card_fin]; decide) hsep
  · have hc2 := three_le_encard_orderOf_two_alternatingGroup hn4
    rcases Nat.even_or_odd n with heven | hodd
    · have hodd_sub : Odd (n - 1) := by
        obtain ⟨k, hk⟩ := heven
        exact ⟨k - 1, by omega⟩
      obtain ⟨μ₁, μ₂, μ₃, hμ₁, hμ₂, hμ₃, hmem, hne₁₂, hne₁₃, hne₂₃⟩ :=
        exists_three_subfull_cycles_fin hn4
      obtain ⟨hm₁, hm₂, hm₃⟩ := hmem hodd_sub
      let g₁ : alternatingGroup (Fin n) := ⟨μ₁, hm₁⟩
      let g₂ : alternatingGroup (Fin n) := ⟨μ₂, hm₂⟩
      let g₃ : alternatingGroup (Fin n) := ⟨μ₃, hm₃⟩
      have hc_sub : 3 ≤ {g : alternatingGroup (Fin n) | orderOf g = n - 1}.encard :=
        three_le_encard_of_mem (x₁ := g₁) (x₂ := g₂) (x₃ := g₃)
          ((Subgroup.orderOf_coe g₁).symm.trans hμ₁)
          ((Subgroup.orderOf_coe g₂).symm.trans hμ₂)
          ((Subgroup.orderOf_coe g₃).symm.trans hμ₃)
          (fun h ↦ hne₁₂ (congrArg Subtype.val h))
          (fun h ↦ hne₁₃ (congrArg Subtype.val h))
          (fun h ↦ hne₂₃ (congrArg Subtype.val h))
      have hnd1 : ¬ 2 ∣ n - 1 := by obtain ⟨k, hk⟩ := hodd_sub; omega
      have hnd2 : ¬ (n - 1) ∣ 2 := fun hdvd ↦ by have := Nat.le_of_dvd (by omega) hdvd; omega
      exact isCyclicallySeparable_orderSupergraph_of_orderOf_slices
        (by omega) (by omega) hnd1 hnd2 hc2 hc_sub
    · obtain ⟨σ₁, σ₂, σ₃, hσ₁, hσ₂, hσ₃, hmem, hne₁₂, hne₁₃, hne₂₃⟩ :=
        exists_three_full_cycles_fin hn4
      obtain ⟨hm₁, hm₂, hm₃⟩ := hmem hodd
      let g₁ : alternatingGroup (Fin n) := ⟨σ₁, hm₁⟩
      let g₂ : alternatingGroup (Fin n) := ⟨σ₂, hm₂⟩
      let g₃ : alternatingGroup (Fin n) := ⟨σ₃, hm₃⟩
      have hc_full : 3 ≤ {g : alternatingGroup (Fin n) | orderOf g = n}.encard :=
        three_le_encard_of_mem (x₁ := g₁) (x₂ := g₂) (x₃ := g₃)
          ((Subgroup.orderOf_coe g₁).symm.trans hσ₁)
          ((Subgroup.orderOf_coe g₂).symm.trans hσ₂)
          ((Subgroup.orderOf_coe g₃).symm.trans hσ₃)
          (fun h ↦ hne₁₂ (congrArg Subtype.val h))
          (fun h ↦ hne₁₃ (congrArg Subtype.val h))
          (fun h ↦ hne₂₃ (congrArg Subtype.val h))
      have hnd1 : ¬ 2 ∣ n := by obtain ⟨k, hk⟩ := hodd; omega
      have hnd2 : ¬ n ∣ 2 := fun hdvd ↦ by have := Nat.le_of_dvd (by omega) hdvd; omega
      exact isCyclicallySeparable_orderSupergraph_of_orderOf_slices
        (by omega) (by omega) hnd1 hnd2 hc2 hc_full

/-! ### 4. Concrete Domain Witnesses (`A_4`, `D_6`, and `D_{10}`) -/

/-- The alternating group `alternatingGroup (Fin 4)` of order `12` is an EPO group: every
non-identity element is either a `3`-cycle of prime order `3` or a double transposition of prime
order `2`. -/
theorem isEPO_alternatingGroup_fin_four : Group.IsEPO (alternatingGroup (Fin 4)) := by
  refine ⟨fun g hg1 ↦ ?_⟩
  rw [← Subgroup.orderOf_coe]
  have hne1 : (g : Equiv.Perm (Fin 4)) ≠ 1 := fun h ↦ hg1 (Subtype.ext h)
  have hsign : Equiv.Perm.sign (g : Equiv.Perm (Fin 4)) = 1 :=
    Equiv.Perm.mem_alternatingGroup.mp g.2
  have hpow : (g : Equiv.Perm (Fin 4)) ^ 2 = 1 ∨ (g : Equiv.Perm (Fin 4)) ^ 3 = 1 := by
    have hall : ∀ σ : Equiv.Perm (Fin 4),
        Equiv.Perm.sign σ = 1 → σ ^ 2 = 1 ∨ σ ^ 3 = 1 := by decide
    exact hall (g : Equiv.Perm (Fin 4)) hsign
  rcases hpow with h2 | h3
  · rw [orderOf_eq_prime h2 hne1]; exact Nat.prime_two
  · rw [orderOf_eq_prime h3 hne1]; exact Nat.prime_three

/-- Joint witness for Theorem 2.3, Corollary 2.4, and Theorem 2.7: `alternatingGroup (Fin 4)` is a
finite EPO group (hence also an EPPO group) whose order supergraph is cyclically separable. -/
theorem isCyclicallySeparable_orderSupergraph_alternatingGroup_fin_four :
    Group.IsEPO (alternatingGroup (Fin 4)) ∧
      (Group.orderSupergraph (alternatingGroup (Fin 4))).IsCyclicallySeparable :=
  ⟨isEPO_alternatingGroup_fin_four,
    (isCyclicallySeparable_orderSupergraph_alternatingGroup_iff (by decide)).mpr (by decide)⟩

/-- Boundary witness for Corollary 2.4 and Figure 2: `DihedralGroup 3` (of order `6`, isomorphic
to `S_3`) is a finite EPO group whose order supergraph is not cyclically separable. -/
theorem not_isCyclicallySeparable_orderSupergraph_dihedral_three :
    Group.IsEPO (DihedralGroup 3) ∧
      ¬ (Group.orderSupergraph (DihedralGroup 3)).IsCyclicallySeparable := by
  refine ⟨inferInstance, ?_⟩
  refine SimpleGraph.not_isCyclicallySeparable_of_preconnected_of_encard_le_six
    Group.connected_orderSupergraph.preconnected ?_
  rw [ENat.card_eq_coe_natCard, DihedralGroup.nat_card]
  decide

/-- Positive witness for the `(p ≥ 5, Sylow 2)` branch of Theorem 2.3 and Corollary 2.4:
`DihedralGroup 5` (of order `10`) is a finite EPO group whose order supergraph is cyclically
separable. -/
theorem isCyclicallySeparable_orderSupergraph_dihedral_five :
    Group.IsEPO (DihedralGroup 5) ∧
      (Group.orderSupergraph (DihedralGroup 5)).IsCyclicallySeparable := by
  have hepo : Group.IsEPO (DihedralGroup 5) :=
    DihedralGroup.isEPO_of_odd_prime Nat.prime_five (by decide)
  refine ⟨hepo, ?_⟩
  have h5 : 4 ≤ (Group.pElementSet (DihedralGroup 5) 5).encard :=
    Group.four_le_encard_pElementSet_of_five_le Nat.prime_five (by decide)
      (by rw [DihedralGroup.nat_card]; decide)
  have h2 : 3 ≤ (Group.pElementSet (DihedralGroup 5) 2).encard :=
    three_le_encard_of_mem
      (x₁ := DihedralGroup.sr 0) (x₂ := DihedralGroup.sr 1) (x₃ := DihedralGroup.sr 2)
      ((Group.mem_pElementSet_iff_orderOf_eq_of_isEPO Nat.prime_two).mpr
        (DihedralGroup.orderOf_sr 0))
      ((Group.mem_pElementSet_iff_orderOf_eq_of_isEPO Nat.prime_two).mpr
        (DihedralGroup.orderOf_sr 1))
      ((Group.mem_pElementSet_iff_orderOf_eq_of_isEPO Nat.prime_two).mpr
        (DihedralGroup.orderOf_sr 2))
      (fun h ↦ absurd (DihedralGroup.sr.inj h) (by decide))
      (fun h ↦ absurd (DihedralGroup.sr.inj h) (by decide))
      (fun h ↦ absurd (DihedralGroup.sr.inj h) (by decide))
  exact isCyclicallySeparable_orderSupergraph_iff_exists_pElementSet_of_isEPPO.mpr
    ⟨5, 2, Nat.prime_five, Nat.prime_two, by decide,
      (by decide : (3 : ℕ∞) ≤ 4).trans h5, h2⟩

end Papers.arxiv_2501_12307
