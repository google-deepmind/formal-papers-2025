module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Bardyla, L. Elliott, J. D. Mitchell, Y.
   Péresse, "A note on intrinsic topologies of groups", arXiv:2506.11500v2,
   https://arxiv.org/abs/2506.11500. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Algebra.IntrinsicTopology.Zariski

/-!
# Group and Semigroup Hausdorff–Markov and Fréchet–Markov Topologies

This module formalizes the intrinsic Markov topologies introduced in Section 1 of S. Bardyla,
L. Elliott, J. D. Mitchell, and Y. Péresse, *A note on intrinsic topologies of groups*
(`arXiv:2506.11500v2`), together with their basic lattice comparisons against the Zariski
topologies:

1. **Group Hausdorff–Markov topology**: the intersection of all Hausdorff group topologies on a
   group $G$ (realized as `sSup` in Mathlib's `TopologicalSpace G` lattice).
2. **Semigroup Hausdorff–Markov topology $\mathcal{HM}(S)$**: the intersection of all Hausdorff
   semigroup topologies on a semigroup $S$.
3. **Semigroup Fréchet–Markov topology $\mathcal{FM}(S)$**: the intersection of all $T_1$
   semigroup topologies on a semigroup $S$.
4. **Lattice and Zariski comparisons**: $\mathcal{HM}(S) \subseteq \mathcal{FM}(S)$,
   $\mathfrak{Z}(S) \subseteq \mathcal{HM}(S)$, $\mathfrak{Z}^{\pm}(G) \subseteq
   \mathcal{HM}_{\mathrm{grp}}(G)$, and discreteness characterization of $\mathcal{FM}(S)$.

## Main declarations

* `Papers.arxiv_2506_11500.groupHausdorffMarkovTopology`: intersection of all Hausdorff group
  topologies on `G`.
* `Papers.arxiv_2506_11500.semigroupHausdorffMarkovTopology`: semigroup Hausdorff–Markov
  topology $\mathcal{HM}(S)$.
* `Papers.arxiv_2506_11500.semigroupFrechetMarkovTopology`: semigroup Fréchet–Markov
  topology $\mathcal{FM}(S)$.
* `Papers.arxiv_2506_11500.semigroupZariskiTopology_le_semigroupHausdorffMarkovTopology`:
  inclusion $\mathfrak{Z}(S) \subseteq \mathcal{HM}(S)$ (`semigroupHausdorffMarkovTopology S ≤
  semigroupZariskiTopology S`).
* `Papers.arxiv_2506_11500.discreteTopology_semigroupFrechetMarkov_iff`: characterization of
  discreteness of $\mathcal{FM}(S)$ via discreteness of every $T_1$ semigroup topology on `S`.

## Source correspondence

* `Group_paper__Serhii_version___1_.tex`:
  Section 1 (Definitions at lines 293–301 and Zariski inclusion at line 304).

## Formalization notes

None.
-/

public section

open Set Topology

namespace Papers.arxiv_2506_11500

section GroupMarkov

variable (G : Type*) [Group G]

/-- The group Hausdorff–Markov topology on a group `G`, defined as the intersection of all
Hausdorff group topologies on `G` (`sSup` in Mathlib's `TopologicalSpace` lattice). -/
@[expose, instance_reducible]
def groupHausdorffMarkovTopology : TopologicalSpace G :=
  sSup {τ : TopologicalSpace G | @IsTopologicalGroup G τ _ ∧ @T2Space G τ}

/-- Unfolding lemma for `groupHausdorffMarkovTopology`. -/
theorem groupHausdorffMarkovTopology_def :
    groupHausdorffMarkovTopology G =
      sSup {τ : TopologicalSpace G | @IsTopologicalGroup G τ _ ∧ @T2Space G τ} :=
  rfl

variable {G}

/-- A set `U` is open in `groupHausdorffMarkovTopology G` if and only if it is open in every
Hausdorff group topology on `G`. -/
theorem isOpen_groupHausdorffMarkov_iff {U : Set G} :
    @IsOpen G (groupHausdorffMarkovTopology G) U ↔
      ∀ (τ : TopologicalSpace G), @IsTopologicalGroup G τ _ → @T2Space G τ → @IsOpen G τ U := by
  rw [groupHausdorffMarkovTopology_def, isOpen_sSup_iff]
  simp only [mem_ofPred_eq, and_imp]

/-- Every Hausdorff group topology on `G` refines `groupHausdorffMarkovTopology G`. -/
theorem groupHausdorffMarkovTopology_le_of_t2
    (τ : TopologicalSpace G) [IsTopologicalGroup G] [T2Space G] :
    τ ≤ groupHausdorffMarkovTopology G :=
  le_sSup ⟨‹_›, ‹_›⟩

/-- The group Zariski topology is contained in the group Hausdorff–Markov topology:
$\mathfrak{Z}^{\pm}(G) \subseteq \mathcal{HM}_{\mathrm{grp}}(G)$. -/
theorem groupZariskiTopology_le_groupHausdorffMarkovTopology :
    groupHausdorffMarkovTopology G ≤ groupZariskiTopology G := by
  rw [groupHausdorffMarkovTopology_def]
  refine sSup_le ?_
  rintro τ ⟨hgrp, ht2⟩
  exact @groupZariskiTopology_le_of_isTopologicalGroup_t2Space G _ τ hgrp ht2

end GroupMarkov

section SemigroupMarkov

variable (S : Type*) [Semigroup S]

/-- The semigroup Hausdorff–Markov topology $\mathcal{HM}(S)$ on a semigroup `S`, defined as the
intersection of all Hausdorff semigroup topologies on `S`. -/
@[expose, instance_reducible]
def semigroupHausdorffMarkovTopology : TopologicalSpace S :=
  sSup {τ : TopologicalSpace S | @ContinuousMul S τ _ ∧ @T2Space S τ}

/-- Unfolding lemma for `semigroupHausdorffMarkovTopology`. -/
theorem semigroupHausdorffMarkovTopology_def :
    semigroupHausdorffMarkovTopology S =
      sSup {τ : TopologicalSpace S | @ContinuousMul S τ _ ∧ @T2Space S τ} :=
  rfl

/-- The semigroup Fréchet–Markov topology $\mathcal{FM}(S)$ on a semigroup `S`, defined as the
intersection of all $T_1$ semigroup topologies on `S`. -/
@[expose, instance_reducible]
def semigroupFrechetMarkovTopology : TopologicalSpace S :=
  sSup {τ : TopologicalSpace S | @ContinuousMul S τ _ ∧ @T1Space S τ}

/-- Unfolding lemma for `semigroupFrechetMarkovTopology`. -/
theorem semigroupFrechetMarkovTopology_def :
    semigroupFrechetMarkovTopology S =
      sSup {τ : TopologicalSpace S | @ContinuousMul S τ _ ∧ @T1Space S τ} :=
  rfl

variable {S}

/-- A set `U` is open in `semigroupHausdorffMarkovTopology S` if and only if it is open in every
Hausdorff semigroup topology on `S`. -/
theorem isOpen_semigroupHausdorffMarkov_iff {U : Set S} :
    @IsOpen S (semigroupHausdorffMarkovTopology S) U ↔
      ∀ (τ : TopologicalSpace S), @ContinuousMul S τ _ → @T2Space S τ → @IsOpen S τ U := by
  rw [semigroupHausdorffMarkovTopology_def, isOpen_sSup_iff]
  simp only [mem_ofPred_eq, and_imp]

/-- A set `U` is open in `semigroupFrechetMarkovTopology S` if and only if it is open in every
$T_1$ semigroup topology on `S`. -/
theorem isOpen_semigroupFrechetMarkov_iff {U : Set S} :
    @IsOpen S (semigroupFrechetMarkovTopology S) U ↔
      ∀ (τ : TopologicalSpace S), @ContinuousMul S τ _ → @T1Space S τ → @IsOpen S τ U := by
  rw [semigroupFrechetMarkovTopology_def, isOpen_sSup_iff]
  simp only [mem_ofPred_eq, and_imp]

/-- Every Hausdorff semigroup topology refines `semigroupHausdorffMarkovTopology S`. -/
theorem semigroupHausdorffMarkovTopology_le_of_t2
    (τ : TopologicalSpace S) [ContinuousMul S] [T2Space S] :
    τ ≤ semigroupHausdorffMarkovTopology S :=
  le_sSup ⟨‹_›, ‹_›⟩

/-- Every $T_1$ semigroup topology refines `semigroupFrechetMarkovTopology S`. -/
theorem semigroupFrechetMarkovTopology_le_of_t1
    (τ : TopologicalSpace S) [ContinuousMul S] [T1Space S] :
    τ ≤ semigroupFrechetMarkovTopology S :=
  le_sSup ⟨‹_›, ‹_›⟩

/-- Every Hausdorff semigroup topology is $T_1$, so $\mathcal{FM}(S) \subseteq \mathcal{HM}(S)$
(`semigroupHausdorffMarkovTopology S ≤ semigroupFrechetMarkovTopology S`). -/
theorem semigroupHausdorffMarkovTopology_le_semigroupFrechetMarkovTopology :
    semigroupHausdorffMarkovTopology S ≤ semigroupFrechetMarkovTopology S := by
  rw [semigroupHausdorffMarkovTopology_def]
  refine sSup_le ?_
  rintro τ ⟨hmul, ht2⟩
  have : T2Space S := ht2
  exact le_sSup ⟨hmul, T2Space.t1Space⟩

/-- Every Hausdorff group topology has jointly continuous multiplication, so
$\mathcal{HM}(G) \subseteq \mathcal{HM}_{\mathrm{grp}}(G)$
(`groupHausdorffMarkovTopology G ≤ semigroupHausdorffMarkovTopology G`). -/
theorem groupHausdorffMarkovTopology_le_semigroupHausdorffMarkovTopology {G : Type*} [Group G] :
    groupHausdorffMarkovTopology G ≤ semigroupHausdorffMarkovTopology G := by
  rw [groupHausdorffMarkovTopology_def]
  refine sSup_le ?_
  rintro τ ⟨hgrp, ht2⟩
  have : IsTopologicalGroup G := hgrp
  exact le_sSup ⟨IsTopologicalGroup.toContinuousMul, ht2⟩

/-- For every semigroup `S`, $\mathfrak{Z}(S) \subseteq \mathcal{HM}(S)$
(`semigroupHausdorffMarkovTopology S ≤ semigroupZariskiTopology S`). -/
theorem semigroupZariskiTopology_le_semigroupHausdorffMarkovTopology :
    semigroupHausdorffMarkovTopology S ≤ semigroupZariskiTopology S := by
  rw [semigroupHausdorffMarkovTopology_def]
  refine sSup_le ?_
  rintro τ ⟨hmul, ht2⟩
  exact @semigroupZariskiTopology_le_of_t2Space S _ τ hmul ht2

/-- The semigroup Fréchet–Markov topology $\mathcal{FM}(S)$ is discrete if and only if every
$T_1$ semigroup topology on `S` is discrete. -/
theorem discreteTopology_semigroupFrechetMarkov_iff :
    @DiscreteTopology S (semigroupFrechetMarkovTopology S) ↔
      ∀ (τ : TopologicalSpace S), @ContinuousMul S τ _ → @T1Space S τ →
        @DiscreteTopology S τ := by
  constructor
  · intro hdisc τ hmul ht1
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    have hx : @IsOpen S (semigroupFrechetMarkovTopology S) ({x} : Set S) :=
      @isOpen_discrete S (semigroupFrechetMarkovTopology S) hdisc {x}
    exact (isOpen_semigroupFrechetMarkov_iff.mp hx) τ hmul ht1
  · intro hall
    let : TopologicalSpace S := semigroupFrechetMarkovTopology S
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    rw [isOpen_semigroupFrechetMarkov_iff]
    intro τ hmul ht1
    exact @isOpen_discrete S τ (hall τ hmul ht1) {x}

end SemigroupMarkov

end Papers.arxiv_2506_11500
