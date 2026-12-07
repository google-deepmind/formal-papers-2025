module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Lakshmanan, "Computational Complexity of
   Finding Subgroups of a Given Order", arXiv:2503.11238 (v2), https://arxiv.org/abs/2503.11238.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11238.PrimaryDecomposition

/-!
# Cyclic Component Pruning and Structure of Retained Generators

This module formalizes the cyclic-component pruning loop of Section 2 (Algorithm 1:
`FindSubgroup`) and Section 3.3 (Structure of the Remaining Elements, Lemma 3.2
`\label{generatedequals}`) of K. Lakshmanan, *Computational Complexity of Finding Subgroups of a
Given Order* (`arXiv:2503.11238v2`).

All loop definitions and invariants are parameterized over an arbitrary non-identity element
selection rule `(pick, hpick)` matching Line 4 of Algorithm 1 (*Choose $a \in U, a \neq e$*), with
default specializations using `Classical.choice`.

## Main declarations

- `Papers.arxiv_2503_11238.removeCyclic`, `Papers.arxiv_2503_11238.updateGenerators`,
  `Papers.arxiv_2503_11238.PruningInvariant`, `Papers.arxiv_2503_11238.prunedGeneratorsWith`,
  `Papers.arxiv_2503_11238.prunedGenerators`: the cyclic-removal step
  $U \leftarrow U \setminus \langle a \rangle$, generator retention step $S \leftarrow S \cup \{a\}$
  when $\gcd(|a|, m) > 1$, loop invariant, and full pruning generator set of Algorithm 1 under
  arbitrary element-selection rules.
- `Papers.arxiv_2503_11238.mPrimarySubgroup_le_closure_of_pruningInvariant`,
  `Papers.arxiv_2503_11238.mPrimarySubgroup_le_closure_prunedGeneratorsWith`,
  `Papers.arxiv_2503_11238.mPrimarySubgroup_le_closure_prunedGenerators`,
  `Papers.arxiv_2503_11238.closure_eq_mPrimarySubgroup_of_pruningInvariant`,
  `Papers.arxiv_2503_11238.closure_mPrimaryProjection_eq_mPrimarySubgroup`,
  `Papers.arxiv_2503_11238.counterexample_lemma_3_2_prunedGeneratorsWith`,
  `Papers.arxiv_2503_11238.counterexample_lemma_3_2_retained_not_le_mPrimarySubgroup`:
  Section 3.3, Lemma 3.2 establishing the unconditional containment
  $G_m \le \langle a_1, \dots, a_i \rangle$, the exact equalities
  $\langle a_1, \dots, a_i \rangle = G_m$ (when retained orders have prime factors dividing $m$)
  and $\langle \pi_m(a_1), \dots, \pi_m(a_i) \rangle = G_m$, and counterexamples on
  $\mathbb{Z}_2 \times \mathbb{Z}_6$ ($n = 12, m = 4$) showing that for every selection rule the
  pruning loop produces $\langle S \rangle = G \neq G_4$.

## Source correspondence

- `recnew.tex` (`arXiv:2503.11238v2`):
  - Section 2, lines 117--152 (Algorithm 1 pruning steps): `removeCyclic`, `updateGenerators`,
    `PruningInvariant`, `prunedGeneratorsWithAux`, `prunedGeneratorsWith`, `prunedGenerators`.
  - Section 3.3, lines 200--214 (`\label{generatedequals}`, Lemma 3.2):
    `mPrimarySubgroup_le_closure_of_pruningInvariant`,
    `mPrimarySubgroup_le_closure_prunedGeneratorsWith`,
    `mPrimarySubgroup_le_closure_prunedGenerators`,
    `closure_eq_mPrimarySubgroup_of_pruningInvariant`,
    `closure_mPrimaryProjection_eq_mPrimarySubgroup`,
    `counterexample_lemma_3_2_prunedGeneratorsWith`,
    `counterexample_lemma_3_2_retained_not_le_mPrimarySubgroup`.

## Formalization Notes

In Section 3.3, Lemma 3.2 (`\label{generatedequals}`, lines 200--214), the proof argues that
because only elements whose order shares a prime divisor with $m$ ($\gcd(|a|, m) > 1$) are
retained, every retained element lies in $G_m = \bigoplus_{p \mid m} G_p$. When $G$ contains
elements of mixed order divisible by both a prime $p \mid m$ and a prime $q \nmid m$ (such as
$a = (0, 1)$ of order $6$ in $G = \mathbb{Z}_2 \times \mathbb{Z}_6$ of order $n = 12$ with
$m = 4 \mid 12$, where $m \nmid |a|$ and $\gcd(|a|, m) = 2 > 1$), every execution of the full
pruning loop retains mixed-order elements so that $\langle S \rangle = G$ of order $12$, strictly
containing $G_4$ of order $4$ (`counterexample_lemma_3_2_prunedGeneratorsWith`). The containment
$G_m \le \langle S \rangle$ (`mPrimarySubgroup_le_closure_of_pruningInvariant`) always holds —
which suffices for $m \mid |G_m| \mid |\langle S \rangle|$ and Theorem 3.3 — and exact equality
holds either for the $m$-primary projections $\langle \pi_m(S) \rangle = G_m$
(`closure_mPrimaryProjection_eq_mPrimarySubgroup`) or when all prime factors of retained element
orders divide $m$ (`closure_eq_mPrimarySubgroup_of_pruningInvariant`).
-/

public section

namespace Papers.arxiv_2503_11238

/-! ### 1. Section 2: Cyclic Removal, Generator Retention, and Pruning Invariant -/

section PruningSteps

variable {G : Type*} [Group G]

/-- Removes the cyclic subgroup $C = \langle a \rangle$ from the unprocessed element set $U$
(Line 17 of Algorithm 1: $U \leftarrow U \setminus C$). -/
noncomputable def removeCyclic (U : Finset G) (a : G) : Finset G := by
  classical
  exact U.filter fun x ↦ x ∉ Subgroup.zpowers a

/-- Membership in `removeCyclic U a`. -/
@[simp]
theorem mem_removeCyclic_iff {U : Finset G} {a x : G} :
    x ∈ removeCyclic U a ↔ x ∈ U ∧ x ∉ Subgroup.zpowers a := by
  classical
  simp [removeCyclic]

/-- `removeCyclic U a` is a subset of `U`. -/
theorem removeCyclic_subset (U : Finset G) (a : G) :
    removeCyclic U a ⊆ U := by
  intro x hx
  exact (mem_removeCyclic_iff.mp hx).1

/-- The chosen element $a$ is removed from `removeCyclic U a`. -/
theorem not_mem_removeCyclic_self (U : Finset G) (a : G) :
    a ∉ removeCyclic U a := by
  rw [mem_removeCyclic_iff, not_and]
  intro _
  exact not_not.mpr (Subgroup.mem_zpowers a)

/-- The identity element $1 \in G$ is never in `removeCyclic U a`. -/
theorem one_not_mem_removeCyclic (U : Finset G) (a : G) :
    (1 : G) ∉ removeCyclic U a := by
  rw [mem_removeCyclic_iff, not_and]
  intro _
  exact not_not.mpr (Subgroup.one_mem (Subgroup.zpowers a))

/-- At each iteration of Algorithm 1, choosing $a \in U$ and setting
$U \leftarrow U \setminus \langle a \rangle$ strictly decreases $|U|$. -/
theorem card_removeCyclic_lt {U : Finset G} {a : G} (ha : a ∈ U) :
    (removeCyclic U a).card < U.card := by
  refine Finset.card_lt_card ⟨removeCyclic_subset U a, fun hsub ↦ ?_⟩
  exact not_mem_removeCyclic_self U a (hsub ha)

/-- Updates the selected generator set $S$ at Lines 9--10 of Algorithm 1: retains $a$ if and only
if $\gcd(|a|, m) > 1$. -/
noncomputable def updateGenerators (m : ℕ) (S : Finset G) (a : G) : Finset G := by
  classical
  exact if 1 < Nat.gcd (orderOf a) m then insert a S else S

/-- The generator set $S$ grows monotonically under `updateGenerators`. -/
theorem subset_updateGenerators (m : ℕ) (S : Finset G) (a : G) :
    S ⊆ updateGenerators m S a := by
  classical
  rw [updateGenerators]
  split_ifs
  · exact Finset.subset_insert a S
  · exact Finset.Subset.rfl

/-- An element belongs to `updateGenerators m S a` if and only if it belongs to $S$ or equals $a$
with $\gcd(|a|, m) > 1$. -/
theorem mem_updateGenerators_iff {m : ℕ} {S : Finset G} {a x : G} :
    x ∈ updateGenerators m S a ↔ x ∈ S ∨ (1 < Nat.gcd (orderOf a) m ∧ x = a) := by
  classical
  rw [updateGenerators]
  split_ifs with h
  · simp [h, or_comm]
  · simp [h]

/-- When $\gcd(|a|, m) > 1$, `updateGenerators m S a` inserts $a$ into $S$. -/
theorem updateGenerators_of_one_lt_gcd [DecidableEq G] {m : ℕ} (S : Finset G) {a : G}
    (h : 1 < Nat.gcd (orderOf a) m) :
    updateGenerators m S a = insert a S := by
  ext x
  rw [mem_updateGenerators_iff, Finset.mem_insert]
  tauto

/-- When $\neg (1 < \gcd(|a|, m))$, `updateGenerators m S a` leaves $S$ unchanged. -/
theorem updateGenerators_of_not_one_lt_gcd {m : ℕ} (S : Finset G) {a : G}
    (h : ¬ 1 < Nat.gcd (orderOf a) m) :
    updateGenerators m S a = S := by
  ext x
  rw [mem_updateGenerators_iff]
  tauto

/-- Loop invariant of Algorithm 1: every element $x \in G$ already removed from $U$ is either the
identity $1$, has order coprime to $m$, or belongs to $\langle a \rangle$ for some retained
generator $a \in S$. -/
def PruningInvariant (m : ℕ) (U S : Finset G) : Prop :=
  ∀ x : G, x ∉ U → x = 1 ∨ Nat.Coprime (orderOf x) m ∨ ∃ a ∈ S, x ∈ Subgroup.zpowers a

/-- Definitional unfolding of `PruningInvariant`. -/
theorem pruningInvariant_def (m : ℕ) (U S : Finset G) :
    PruningInvariant m U S =
      (∀ x : G, x ∉ U → x = 1 ∨ Nat.Coprime (orderOf x) m ∨ ∃ a ∈ S, x ∈ Subgroup.zpowers a) :=
  (rfl)

/-- Equivalence characterization of `PruningInvariant`. -/
@[simp]
theorem pruningInvariant_iff {m : ℕ} {U S : Finset G} :
    PruningInvariant m U S ↔
      ∀ x : G, x ∉ U → x = 1 ∨ Nat.Coprime (orderOf x) m ∨ ∃ a ∈ S, x ∈ Subgroup.zpowers a :=
  Iff.rfl

/-- At initialization ($U = G, S = \emptyset$), `PruningInvariant` holds vacuously. -/
theorem pruningInvariant_init [Fintype G] (m : ℕ) :
    PruningInvariant m (Finset.univ : Finset G) (∅ : Finset G) := by
  intro x hx
  exact absurd (Finset.mem_univ x) hx

/-- One iteration of Algorithm 1 preserves `PruningInvariant`. -/
theorem PruningInvariant.step [Finite G] {m : ℕ} {U S : Finset G}
    (hinv : PruningInvariant m U S) (a : G) :
    PruningInvariant m (removeCyclic U a) (updateGenerators m S a) := by
  intro x hx
  rw [mem_removeCyclic_iff, not_and_or, not_not] at hx
  rcases hx with hxU | hxa
  · rcases hinv x hxU with rfl | hcop | ⟨b, hbS, hxb⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hcop)
    · exact Or.inr (Or.inr ⟨b, subset_updateGenerators m S a hbS, hxb⟩)
  · by_cases hgcd : 1 < Nat.gcd (orderOf a) m
    · refine Or.inr (Or.inr ⟨a, ?_, hxa⟩)
      rw [mem_updateGenerators_iff]
      exact Or.inr ⟨hgcd, rfl⟩
    · refine Or.inr (Or.inl ?_)
      have ha_pos : 0 < orderOf a := orderOf_pos a
      have hgcd_pos : 0 < Nat.gcd (orderOf a) m := Nat.gcd_pos_of_pos_left m ha_pos
      have hcop_a : Nat.Coprime (orderOf a) m := by
        rw [Nat.Coprime]
        omega
      have hdvd : orderOf x ∣ orderOf a := by
        rw [← Nat.card_zpowers a]
        exact Subgroup.orderOf_dvd_natCard (Subgroup.zpowers a) hxa
      exact hcop_a.coprime_dvd_left hdvd

/-- Default choice of a non-identity element $a \in U \setminus \{1\}$ via `Classical.choice`. -/
noncomputable def chooseNonOne (U : Finset G) (hU : ∃ a ∈ U, a ≠ 1) : G :=
  hU.choose

/-- `chooseNonOne U hU` belongs to `U` and is distinct from `1`. -/
theorem chooseNonOne_spec (U : Finset G) (hU : ∃ a ∈ U, a ≠ 1) :
    chooseNonOne U hU ∈ U ∧ chooseNonOne U hU ≠ 1 :=
  hU.choose_spec

/-- Full pruning recursion collecting the retained generator set $S = \{a_1, \dots, a_i\}$ across
all iterations of the while-loop of Algorithm 1 under an arbitrary non-identity selection rule
`(pick, hpick)` until $U \subseteq \{1\}$. -/
noncomputable def prunedGeneratorsWithAux
    (pick : ∀ U : Finset G, (∃ a ∈ U, a ≠ 1) → G)
    (hpick : ∀ U hU, pick U hU ∈ U ∧ pick U hU ≠ 1)
    (m : ℕ) (U S : Finset G) : Finset G := by
  classical
  exact if hU : ∃ a ∈ U, a ≠ 1 then
    let a := pick U hU
    have hcard_lt : (removeCyclic U a).card < U.card :=
      card_removeCyclic_lt (hpick U hU).1
    prunedGeneratorsWithAux pick hpick m (removeCyclic U a) (updateGenerators m S a)
  else
    S
termination_by U.card

/-- Full pruning recursion using the default non-identity selection rule `chooseNonOne`. -/
noncomputable def prunedGeneratorsAux (m : ℕ) (U S : Finset G) : Finset G :=
  prunedGeneratorsWithAux chooseNonOne chooseNonOne_spec m U S

end PruningSteps

/-- The set of generators $S = \{a_1, \dots, a_i\}$ retained by running the pruning loop of
Algorithm 1 on a finite group $G$ and target order $m$ under an arbitrary selection rule
`(pick, hpick)`. -/
noncomputable def prunedGeneratorsWith {G : Type*} [Group G] [Finite G]
    (pick : ∀ U : Finset G, (∃ a ∈ U, a ≠ 1) → G)
    (hpick : ∀ U hU, pick U hU ∈ U ∧ pick U hU ≠ 1)
    (m : ℕ) : Finset G :=
  let _ := Fintype.ofFinite G
  prunedGeneratorsWithAux pick hpick m Finset.univ ∅

/-- The set of generators $S = \{a_1, \dots, a_i\}$ retained by running the pruning loop of
Algorithm 1 on a finite group $G$ and target order $m$ under `chooseNonOne`. -/
noncomputable def prunedGenerators (G : Type*) [Group G] [Finite G] (m : ℕ) :
    Finset G :=
  prunedGeneratorsWith (G := G) chooseNonOne chooseNonOne_spec m

section PrunedGeneratorsSpec

variable {G : Type*} [Group G] [Finite G]

/-- `prunedGeneratorsWithAux` terminates at a state satisfying `PruningInvariant` on $\{1\}$, and
every element added during recursion satisfies $\gcd(|a|, m) > 1$. -/
theorem pruningInvariant_prunedGeneratorsWithAux
    (pick : ∀ U : Finset G, (∃ a ∈ U, a ≠ 1) → G)
    (hpick : ∀ U hU, pick U hU ∈ U ∧ pick U hU ≠ 1)
    (m : ℕ) (U S : Finset G) (hinv : PruningInvariant m U S) :
    PruningInvariant m ({1} : Finset G) (prunedGeneratorsWithAux pick hpick m U S) ∧
      ∀ a ∈ prunedGeneratorsWithAux pick hpick m U S, a ∈ S ∨ 1 < Nat.gcd (orderOf a) m := by
  classical
  generalize hn : U.card = n
  induction n using Nat.strong_induction_on generalizing U S with
  | ind n ih =>
    by_cases hU : ∃ a ∈ U, a ≠ 1
    · let a := pick U hU
      have ha : a ∈ U := (hpick U hU).1
      have hlt : (removeCyclic U a).card < n := by
        rw [← hn]
        exact card_removeCyclic_lt ha
      rw [prunedGeneratorsWithAux]
      simp only [hU, ↓reduceDIte]
      obtain ⟨hinv', hmem'⟩ :=
        ih _ hlt (removeCyclic U a) (updateGenerators m S a) (hinv.step a) rfl
      refine ⟨hinv', fun x hx ↦ ?_⟩
      rcases hmem' x hx with hxS | hgcd
      · rw [mem_updateGenerators_iff] at hxS
        rcases hxS with hxS | ⟨hgcd, rfl⟩
        · exact Or.inl hxS
        · exact Or.inr hgcd
      · exact Or.inr hgcd
    · rw [prunedGeneratorsWithAux]
      simp only [hU, ↓reduceDIte]
      refine ⟨?_, fun a ha ↦ Or.inl ha⟩
      intro x hx
      rw [Finset.mem_singleton] at hx
      have hxU : x ∉ U := fun hmem ↦ hU ⟨x, hmem, hx⟩
      exact hinv x hxU

/-- `prunedGeneratorsAux` terminates at a state satisfying `PruningInvariant` for $\{1\}$. -/
theorem pruningInvariant_prunedGeneratorsAux (m : ℕ) (U S : Finset G)
    (hinv : PruningInvariant m U S) :
    PruningInvariant m ({1} : Finset G) (prunedGeneratorsAux m U S) ∧
      ∀ a ∈ prunedGeneratorsAux m U S, a ∈ S ∨ 1 < Nat.gcd (orderOf a) m :=
  pruningInvariant_prunedGeneratorsWithAux chooseNonOne chooseNonOne_spec m U S hinv

/-- For every valid selection rule `(pick, hpick)`, the pruned generator set
`prunedGeneratorsWith pick hpick m` satisfies `PruningInvariant` on $\{1\}$, and every retained
generator $a$ satisfies $\gcd(|a|, m) > 1$. -/
theorem pruningInvariant_prunedGeneratorsWith
    (pick : ∀ U : Finset G, (∃ a ∈ U, a ≠ 1) → G)
    (hpick : ∀ U hU, pick U hU ∈ U ∧ pick U hU ≠ 1) (m : ℕ) :
    PruningInvariant m ({1} : Finset G) (prunedGeneratorsWith pick hpick m) ∧
      ∀ a ∈ prunedGeneratorsWith pick hpick m, 1 < Nat.gcd (orderOf a) m := by
  let _ := Fintype.ofFinite G
  obtain ⟨hinv, hmem⟩ :=
    pruningInvariant_prunedGeneratorsWithAux pick hpick m (Finset.univ : Finset G) ∅
      (pruningInvariant_init m)
  refine ⟨hinv, fun a ha ↦ ?_⟩
  rcases hmem a ha with ha0 | hgcd
  · simp at ha0
  · exact hgcd

/-- The full pruned generator set `prunedGenerators G m` satisfies `PruningInvariant` on $\{1\}$,
and every retained generator $a \in \mathrm{prunedGenerators}\;G\;m$ satisfies
$\gcd(|a|, m) > 1$. -/
theorem pruningInvariant_prunedGenerators (m : ℕ) :
    PruningInvariant m ({1} : Finset G) (prunedGenerators G m) ∧
      ∀ a ∈ prunedGenerators G m, 1 < Nat.gcd (orderOf a) m :=
  pruningInvariant_prunedGeneratorsWith chooseNonOne chooseNonOne_spec m

end PrunedGeneratorsSpec

/-! ### 2. Section 3.3: Structure of the Remaining Elements (Lemma 3.2) -/

section RemainingElements

variable {G : Type*} [CommGroup G] [Finite G]

/-- **Lemma 3.2 (`\label{generatedequals}`, Unconditional Containment)**: at termination of the
pruning loop of Algorithm 1 (when $U \subseteq \{1\}$), the subgroup $\langle S \rangle$ generated
by the retained elements $S = \{a_1, \dots, a_i\}$ contains the $m$-primary direct sum
$G_m = \bigoplus_{p \mid m} G_p$. -/
theorem mPrimarySubgroup_le_closure_of_pruningInvariant {m : ℕ} {U S : Finset G}
    (hinv : PruningInvariant m U S) (hU : ∀ x ∈ U, x = 1) :
    mPrimarySubgroup G m ≤ Subgroup.closure (S : Set G) := by
  intro x hx
  by_cases hx1 : x = 1
  · subst hx1
    exact Subgroup.one_mem _
  · have hxU : x ∉ U := fun hmem ↦ hx1 (hU x hmem)
    rcases hinv x hxU with rfl | hcop | ⟨a, haS, hxa⟩
    · exact Subgroup.one_mem _
    · exfalso
      rw [mem_mPrimarySubgroup_iff] at hx
      have hord_ne_one : orderOf x ≠ 1 := by
        rw [ne_eq, orderOf_eq_one_iff]
        exact hx1
      obtain ⟨p, hp_prime, hp_dvd_x⟩ := Nat.exists_prime_and_dvd hord_ne_one
      have hp_mem_x : p ∈ (orderOf x).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd_x, (orderOf_pos x).ne'⟩
      have hp_mem_m : p ∈ m.primeFactors := hx hp_mem_x
      have hp_dvd_m : p ∣ m := Nat.dvd_of_mem_primeFactors hp_mem_m
      exact hp_prime.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hp_dvd_x hp_dvd_m)
    · have hle : Subgroup.zpowers a ≤ Subgroup.closure (S : Set G) :=
        Subgroup.zpowers_le.mpr (Subgroup.subset_closure haS)
      exact hle hxa

/-- **Lemma 3.2 (`\label{generatedequals}`, Unconditional Containment under Arbitrary Selection)**:
for any finite abelian group $G$, any $m \in \mathbb{N}$, and any valid selection rule
`(pick, hpick)`, $G_m$ is contained in
$\langle \mathrm{prunedGeneratorsWith}\;\mathrm{pick}\;\mathrm{hpick}\;m \rangle$. -/
theorem mPrimarySubgroup_le_closure_prunedGeneratorsWith
    (pick : ∀ U : Finset G, (∃ a ∈ U, a ≠ 1) → G)
    (hpick : ∀ U hU, pick U hU ∈ U ∧ pick U hU ≠ 1) (m : ℕ) :
    mPrimarySubgroup G m ≤ Subgroup.closure (prunedGeneratorsWith pick hpick m : Set G) := by
  refine mPrimarySubgroup_le_closure_of_pruningInvariant
    (pruningInvariant_prunedGeneratorsWith pick hpick m).1 ?_
  intro x hx
  exact Finset.mem_singleton.mp hx

/-- **Lemma 3.2 (`\label{generatedequals}`, Unconditional Containment for `prunedGenerators`)**:
for any finite abelian group $G$ and any $m \in \mathbb{N}$,
$G_m \le \langle \mathrm{prunedGenerators}\;G\;m \rangle$. -/
theorem mPrimarySubgroup_le_closure_prunedGenerators (m : ℕ) :
    mPrimarySubgroup G m ≤ Subgroup.closure (prunedGenerators G m : Set G) :=
  mPrimarySubgroup_le_closure_prunedGeneratorsWith chooseNonOne chooseNonOne_spec m

/-- **Lemma 3.2 (`\label{generatedequals}`, Repaired Conditional Equality)**: if every retained
generator $a \in S$ has order whose prime factors all divide $m$, then at termination of the
pruning loop ($U \subseteq \{1\}$), $\langle S \rangle = G_m$. -/
theorem closure_eq_mPrimarySubgroup_of_pruningInvariant {m : ℕ} {U S : Finset G}
    (hinv : PruningInvariant m U S) (hU : ∀ x ∈ U, x = 1)
    (hS : ∀ a ∈ S, (orderOf a).primeFactors ⊆ m.primeFactors) :
    Subgroup.closure (S : Set G) = mPrimarySubgroup G m := by
  refine le_antisymm ?_ (mPrimarySubgroup_le_closure_of_pruningInvariant hinv hU)
  rw [Subgroup.closure_le]
  intro a ha
  rw [SetLike.mem_coe, mem_mPrimarySubgroup_iff]
  exact hS a ha

/-- **Lemma 3.2 (`\label{generatedequals}`, Repaired Projected Equality)**: for any state $(U, S)$
at termination of the pruning loop ($U \subseteq \{1\}$), the subgroup generated by the
$m$-primary projections $\pi_m(S) = \{\pi_m(a) \mid a \in S\}$ is contained in $\langle S \rangle$
and equals $G_m$ exactly, and $\langle S \rangle \cap G_m = G_m$. -/
theorem closure_mPrimaryProjection_eq_mPrimarySubgroup {m : ℕ} {U S : Finset G}
    (hinv : PruningInvariant m U S) (hU : ∀ x ∈ U, x = 1) :
    Subgroup.closure (mPrimaryProjection G m '' (S : Set G)) = mPrimarySubgroup G m ∧
      Subgroup.closure (mPrimaryProjection G m '' (S : Set G)) ≤
        Subgroup.closure (S : Set G) ∧
      Subgroup.closure (S : Set G) ⊓ mPrimarySubgroup G m = mPrimarySubgroup G m := by
  have hle_G : mPrimarySubgroup G m ≤ Subgroup.closure (S : Set G) :=
    mPrimarySubgroup_le_closure_of_pruningInvariant hinv hU
  have hproj_le_S :
      Subgroup.closure (mPrimaryProjection G m '' (S : Set G)) ≤
        Subgroup.closure (S : Set G) := by
    rw [Subgroup.closure_le]
    rintro _ ⟨a, haS, rfl⟩
    have hmem := mPrimaryProjection_mem_zpowers (G := G) m a
    exact (Subgroup.zpowers_le.mpr (Subgroup.subset_closure haS)) hmem
  have hproj_eq :
      Subgroup.closure (mPrimaryProjection G m '' (S : Set G)) = mPrimarySubgroup G m := by
    refine le_antisymm ?_ ?_
    · rw [Subgroup.closure_le]
      rintro _ ⟨a, _, rfl⟩
      exact mPrimaryProjection_mem m a
    · intro x hx
      have hxS : x ∈ Subgroup.closure (S : Set G) := hle_G hx
      rw [← mPrimaryProjection_eq_self_of_mem hx, ← MonoidHom.map_closure]
      exact ⟨x, hxS, rfl⟩
  exact ⟨hproj_eq, hproj_le_S, inf_eq_right.mpr hle_G⟩

/-- **Counterexample to the literal equality $\langle S \rangle = G_m$ in Lemma 3.2 (Every Execution
of the Pruning Loop)**: on the finite abelian group
$G = \mathrm{Multiplicative}(\mathrm{ZMod}\;2 \times \mathrm{ZMod}\;6)$ of order $n = 12$ with
target divisor $m = 4 \mid 12$, for **every** valid selection rule `(pick, hpick)`, the retained
generator set $S = \mathrm{prunedGeneratorsWith}\;\mathrm{pick}\;\mathrm{hpick}\;4$ generates the
entire group $\langle S \rangle = \top$ of order $12$, strictly containing $G_4$ of order $4$. -/
theorem counterexample_lemma_3_2_prunedGeneratorsWith :
    let G := Multiplicative (ZMod 2 × ZMod 6)
    let m : ℕ := 4
    let a : G := Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 6))
    Nat.card G = 12 ∧
      0 < m ∧
      m ∣ Nat.card G ∧
      Nat.card (mPrimarySubgroup G m) = 4 ∧
      a ∉ mPrimarySubgroup G m ∧
      ∀ (pick : ∀ U : Finset G, (∃ x ∈ U, x ≠ 1) → G)
        (hpick : ∀ U hU, pick U hU ∈ U ∧ pick U hU ≠ 1),
        let S := prunedGeneratorsWith pick hpick m
        a ∈ Subgroup.closure (S : Set G) ∧
          Subgroup.closure (S : Set G) = ⊤ ∧
          Nat.card (Subgroup.closure (S : Set G)) = 12 ∧
          Subgroup.closure (S : Set G) ≠ mPrimarySubgroup G m := by
  dsimp only
  let G := Multiplicative (ZMod 2 × ZMod 6)
  let a : G := Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 6))
  let b : G := Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 6))
  have hcardG : Nat.card G = 12 := by
    rw [Nat.card_eq_fintype_card]
    decide
  have hcardG4 : Nat.card (mPrimarySubgroup G 4) = 4 := by
    rw [card_mPrimarySubgroup G 4, hcardG]
    have hp4 : (4 : ℕ).primeFactors = {2} := by
      rw [show (4 : ℕ) = 2 ^ 2 from rfl, Nat.primeFactors_pow 2 (by decide),
        Nat.Prime.primeFactors (by decide)]
    have hf12 : (12 : ℕ).factorization 2 = 2 := by
      rw [show (12 : ℕ) = 2 ^ 2 * 3 from rfl,
        Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.Prime.factorization_pow (by decide), Finsupp.single_eq_same,
        Nat.Prime.factorization (by decide), Finsupp.single_eq_of_ne (by decide)]
      rfl
    rw [hp4, Finset.prod_singleton, hf12]
    rfl
  have hord_a : orderOf a = 6 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) fun p hp hpd ↦ ?_
    have h6 : p = 2 ∨ p = 3 := by
      have hle : p ≤ 6 := Nat.le_of_dvd (by decide) hpd
      interval_cases p <;> simp_all +decide
    rcases h6 with rfl | rfl <;> decide
  have hord_b : orderOf b = 2 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) fun p hp hpd ↦ ?_
    have hp2 : p = 2 := by
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hpd
      interval_cases p <;> simp_all +decide
    subst hp2
    decide
  have ha_not_mem : a ∉ mPrimarySubgroup G 4 := by
    rw [mem_mPrimarySubgroup_iff, hord_a]
    intro hsub
    have h3 : 3 ∈ (6 : ℕ).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩
    have h3' : 3 ∈ (4 : ℕ).primeFactors := hsub h3
    rw [Nat.mem_primeFactors] at h3'
    revert h3'
    decide
  have hb_mem : b ∈ mPrimarySubgroup G 4 := by
    rw [mem_mPrimarySubgroup_iff, hord_b]
    intro p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    exact ⟨hp.1, hp.2.1.trans (by decide), by decide⟩
  refine ⟨hcardG, by decide, by rw [hcardG]; decide, hcardG4, ha_not_mem, ?_⟩
  intro pick hpick
  let S := prunedGeneratorsWith pick hpick 4
  have hinv := (pruningInvariant_prunedGeneratorsWith pick hpick 4).1
  have ha_not_sing : a ∉ ({1} : Finset G) := by
    rw [Finset.mem_singleton]
    decide
  have ha_cl : a ∈ Subgroup.closure (S : Set G) := by
    rcases hinv a ha_not_sing with ha1 | hcop | ⟨g, hgS, hag⟩
    · exact absurd ha1 (by decide)
    · exfalso
      rw [hord_a] at hcop
      revert hcop
      decide
    · exact (Subgroup.zpowers_le.mpr (Subgroup.subset_closure hgS)) hag
  have hb_cl : b ∈ Subgroup.closure (S : Set G) :=
    mPrimarySubgroup_le_closure_prunedGeneratorsWith pick hpick 4 hb_mem
  have htop : Subgroup.closure (S : Set G) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨⟨u, v⟩, rfl⟩ : ∃ p : ZMod 2 × ZMod 6, Multiplicative.ofAdd p = x :=
      ⟨Multiplicative.toAdd x, rfl⟩
    have hx_eq : Multiplicative.ofAdd (u, v) = b ^ u.val * a ^ v.val := by
      rw [← ofAdd_nsmul, ← ofAdd_nsmul, ← ofAdd_add]
      congr 1
      ext
      · simp
      · simp
    rw [hx_eq]
    exact Subgroup.mul_mem _ (Subgroup.pow_mem _ hb_cl u.val) (Subgroup.pow_mem _ ha_cl v.val)
  have hcard_cl : Nat.card (Subgroup.closure (S : Set G)) = 12 := by
    rw [htop, Subgroup.card_top, hcardG]
  have hne : Subgroup.closure (S : Set G) ≠ mPrimarySubgroup G 4 := by
    intro heq
    apply ha_not_mem
    rwa [← heq]
  exact ⟨ha_cl, htop, hcard_cl, hne⟩

/-- **Counterexample to the literal equality $\langle S \rangle = G_m$ in Lemma 3.2 (Mixed-Order
Element Criterion)**: in $G = \mathrm{Multiplicative}(\mathrm{ZMod}\;2 \times \mathrm{ZMod}\;6)$
of order $n = 12$ with divisor $m = 4 \mid 12$, the element $a = \mathrm{ofAdd}(0, 1) \in G$ has
order $r = 6$, satisfies $m \nmid r$ (so the early cyclic return at Line 6 does not trigger) and
$\gcd(r, m) = \gcd(6, 4) = 2 > 1$ (so Algorithm 1 retains $a$ in $S$), yet $a \notin G_4$ and any
retained generator set $S$ containing $a$ satisfies $\langle S \rangle \neq G_4$. -/
theorem counterexample_lemma_3_2_retained_not_le_mPrimarySubgroup :
    let G := Multiplicative (ZMod 2 × ZMod 6)
    let m : ℕ := 4
    let a : G := Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 6))
    Nat.card G = 12 ∧
      0 < m ∧
      m ∣ Nat.card G ∧
      a ≠ 1 ∧
      orderOf a = 6 ∧
      ¬ (m ∣ orderOf a) ∧
      1 < Nat.gcd (orderOf a) m ∧
      a ∉ mPrimarySubgroup G m ∧
      ∀ S : Finset G, a ∈ S → Subgroup.closure (S : Set G) ≠ mPrimarySubgroup G m := by
  dsimp only
  let G := Multiplicative (ZMod 2 × ZMod 6)
  let a : G := Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 6))
  have hcardG : Nat.card G = 12 := by
    rw [Nat.card_eq_fintype_card]
    decide
  have hord_a : orderOf a = 6 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) fun p hp hpd ↦ ?_
    have h6 : p = 2 ∨ p = 3 := by
      have hle : p ≤ 6 := Nat.le_of_dvd (by decide) hpd
      interval_cases p <;> simp_all +decide
    rcases h6 with rfl | rfl <;> decide
  have ha_not_mem : a ∉ mPrimarySubgroup G 4 := by
    rw [mem_mPrimarySubgroup_iff, hord_a]
    intro hsub
    have h3 : 3 ∈ (6 : ℕ).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩
    have h3' : 3 ∈ (4 : ℕ).primeFactors := hsub h3
    rw [Nat.mem_primeFactors] at h3'
    revert h3'
    decide
  refine ⟨hcardG, by decide, by rw [hcardG]; decide, by decide, hord_a,
    by rw [hord_a]; decide, by rw [hord_a]; decide, ha_not_mem, ?_⟩
  intro S haS heq
  apply ha_not_mem
  rw [← heq]
  exact Subgroup.subset_closure haS

end RemainingElements

end Papers.arxiv_2503_11238

end
