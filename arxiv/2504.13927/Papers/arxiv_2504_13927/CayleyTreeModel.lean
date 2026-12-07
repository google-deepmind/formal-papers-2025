module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Herrera, U. A. Rozikov, M. V. Velasco,
   "Ising Models with Hidden Markov Structure: Applications to Probabilistic Inference in
   Machine Learning", arXiv:2504.13927 (v2), https://arxiv.org/abs/2504.13927. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.GroupTheory.GeometricGroupTheory.InvolutionCayleyTree
public import PaperLib.Probability.StatisticalMechanics.IsingModel

import Mathlib.Tactic.Ring

/-!
# Cayley Trees, Bilayer Ising–HMM Hamiltonians, and Finite-Volume Gibbs Distributions

This module formalizes the geometric tree framework, bilayer spin configuration spaces,
Hamiltonians, and finite-volume Boltzmann–Gibbs distributions of F. Herrera, U. A. Rozikov, and
M. V. Velasco, *Ising Models with Hidden Markov Structure: Applications to Probabilistic Inference
in Machine Learning* (`arXiv:2504.13927v2`, Sections 2–3):

1. **Rooted tree geometry (`volumeBall`, `boundarySphere`, `directSuccessors`)**: closed root
   balls $V_n$, spheres $W_n$, and direct successor sets $S(x)$ on any locally finite rooted tree
   `(G, x₀)`, together with the inductive shell decomposition $V_{n+1} = V_n \sqcup W_{n+1}$ and
   partition $W_{n+1} = \bigsqcup_{x \in W_n} S(x)$.
2. **Cayley tree realization (`cayleyTreeGraph`, `card_directSuccessors_cayleyTree_root`,
   `card_directSuccessors_cayleyTree_ne_root`)**: realization of the $k$-branching Cayley tree
   $\Gamma^k$ of degree $k + 1$ as `SimpleGraph.involutionCayleyTree (Fin (k + 1))` rooted at
   `1`, proving $|S(1)| = k + 1$ and $|S(x)| = k$ for every $x \ne 1$.
3. **Bilayer Hamiltonians and finite-volume distributions (`generalBilayerHamiltonian`,
   `bilayerHamiltonian`, `finiteVolumeWeight`, `finiteVolumePartition`, `finiteVolumeProb`)**:
   the bilayer Ising–HMM Hamiltonian coupling hidden spins $s(x) \in \{\pm 1\}$ and observed
   spins $\sigma(x) \in \{\pm 1\}$ via `ProbabilityTheory.isingSpin`, its two-coupling extension,
   the inductive volume Hamiltonian decomposition, and normalized finite-volume Gibbs weights.

## Main declarations

* `Papers.arxiv_2504_13927.volumeBall`, `Papers.arxiv_2504_13927.boundarySphere`,
  `Papers.arxiv_2504_13927.directSuccessors`, `Papers.arxiv_2504_13927.volumeBall_succ`,
  `Papers.arxiv_2504_13927.boundarySphere_succ_eq_biUnion`.
* `Papers.arxiv_2504_13927.cayleyTreeGraph`, `Papers.arxiv_2504_13927.cayleyTree_isTree`,
  `Papers.arxiv_2504_13927.card_directSuccessors_cayleyTree_root`,
  `Papers.arxiv_2504_13927.card_directSuccessors_cayleyTree_ne_root`.
* `Papers.arxiv_2504_13927.generalBilayerHamiltonian`,
  `Papers.arxiv_2504_13927.bilayerHamiltonian`,
  `Papers.arxiv_2504_13927.bilayerHamiltonian_succ`,
  `Papers.arxiv_2504_13927.finiteVolumeWeight`,
  `Papers.arxiv_2504_13927.finiteVolumePartition`,
  `Papers.arxiv_2504_13927.finiteVolumeProb`,
  `Papers.arxiv_2504_13927.sum_finiteVolumeProb`.

## Source correspondence

Compiled source `HRV-GibbsML-revised.tex` (`arXiv:2504.13927v2`):
* `\label{lp*}`, `\label{sx}` (Section 2): `volumeBall`, `boundarySphere`, `directSuccessors`,
  `volumeBall_succ`, `boundarySphere_succ_eq_biUnion`, `cayleyTreeGraph`.
* `\label{Ha}`, `\label{Hag}` (Section 2): `generalBilayerHamiltonian`, `bilayerHamiltonian`.
* `\label{p*}`, `\label{hx}` (Section 3): `finiteVolumeWeight`, `finiteVolumePartition`,
  `finiteVolumeProb`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for discrepancies in later sections.
-/

@[expose] public section

namespace Papers.arxiv_2504_13927

open Finset SimpleGraph ProbabilityTheory

section RootedTreeShells

variable {V : Type*} {G : SimpleGraph V}

/-- Closed root ball $V_n = \{x \in V \mid d(x, x_0) \le n\}$ in a locally finite rooted tree. -/
noncomputable def volumeBall (hG : G.IsTree) [G.LocallyFinite] (x₀ : V) (n : ℕ) : Finset V :=
  hG.ballFinset x₀ n

/-- Membership characterization for `volumeBall`. -/
@[simp, grind =]
theorem mem_volumeBall_iff (hG : G.IsTree) [G.LocallyFinite] {x₀ x : V} {n : ℕ} :
    x ∈ volumeBall hG x₀ n ↔ G.dist x₀ x ≤ n := by
  simp [volumeBall, hG.mem_ballFinset_iff, G.vertexLength_def]

/-- Boundary sphere $W_n = \{x \in V \mid d(x, x_0) = n\}$ at depth $n$ from the root $x_0$. -/
noncomputable def boundarySphere (hG : G.IsTree) [G.LocallyFinite] (x₀ : V) (n : ℕ) : Finset V :=
  by classical exact (volumeBall hG x₀ n).filter fun x ↦ G.dist x₀ x = n

/-- Membership characterization for `boundarySphere`. -/
@[simp, grind =]
theorem mem_boundarySphere_iff (hG : G.IsTree) [G.LocallyFinite] {x₀ x : V} {n : ℕ} :
    x ∈ boundarySphere hG x₀ n ↔ G.dist x₀ x = n := by
  classical
  simp only [boundarySphere, mem_filter, mem_volumeBall_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.le, h⟩⟩

/-- Direct successor set $S(x) = \{y \in V \mid \langle x, y \rangle \in L,\, d(x_0, y) =
d(x_0, x) + 1\}$ in a locally finite rooted tree. -/
noncomputable def directSuccessors (hG : G.IsTree) [G.LocallyFinite] (x₀ x : V) : Finset V :=
  hG.childrenFinset x₀ x

/-- Membership characterization for `directSuccessors`. -/
@[simp, grind =]
theorem mem_directSuccessors_iff (hG : G.IsTree) [G.LocallyFinite] {x₀ x y : V} :
    y ∈ directSuccessors hG x₀ x ↔ G.Adj x y ∧ G.dist x₀ y = G.dist x₀ x + 1 := by
  simp [directSuccessors, hG.mem_childrenFinset_iff, hG.isChild_iff_adj_and_dist_eq]

/-- The $0$-ball consists solely of the root $x_0$. -/
@[simp]
theorem volumeBall_zero (hG : G.IsTree) [G.LocallyFinite] (x₀ : V) :
    volumeBall hG x₀ 0 = {x₀} := by
  ext x
  simp only [mem_volumeBall_iff, Nat.le_zero, SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable,
    mem_singleton]
  exact ⟨fun h ↦ (h.resolve_right (not_not.mpr (hG.connected x₀ x))).symm, fun h ↦ Or.inl h.symm⟩

/-- The $0$-sphere consists solely of the root $x_0$. -/
@[simp]
theorem boundarySphere_zero (hG : G.IsTree) [G.LocallyFinite] (x₀ : V) :
    boundarySphere hG x₀ 0 = {x₀} := by
  ext x
  simp only [mem_boundarySphere_iff, SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable,
    mem_singleton]
  exact ⟨fun h ↦ (h.resolve_right (not_not.mpr (hG.connected x₀ x))).symm, fun h ↦ Or.inl h.symm⟩

/-- Every vertex in $W_n$ belongs to $V_n$. -/
theorem boundarySphere_subset_volumeBall (hG : G.IsTree) [G.LocallyFinite] (x₀ : V) (n : ℕ) :
    boundarySphere hG x₀ n ⊆ volumeBall hG x₀ n := by
  intro x hx
  rw [mem_boundarySphere_iff] at hx
  rw [mem_volumeBall_iff]
  exact hx.le

/-- $V_n$ and $W_{n+1}$ are disjoint. -/
theorem disjoint_volumeBall_boundarySphere_succ (hG : G.IsTree) [G.LocallyFinite] (x₀ : V)
    (n : ℕ) : Disjoint (volumeBall hG x₀ n) (boundarySphere hG x₀ (n + 1)) := by
  rw [Finset.disjoint_left]
  intro x hxV hxW
  rw [mem_volumeBall_iff] at hxV
  rw [mem_boundarySphere_iff] at hxW
  omega

/-- Inductive shell decomposition $V_{n+1} = V_n \cup W_{n+1}$. -/
theorem volumeBall_succ (hG : G.IsTree) [G.LocallyFinite] [DecidableEq V] (x₀ : V) (n : ℕ) :
    volumeBall hG x₀ (n + 1) = volumeBall hG x₀ n ∪ boundarySphere hG x₀ (n + 1) := by
  ext x
  simp only [mem_volumeBall_iff, mem_union, mem_boundarySphere_iff]
  omega

/-- Direct successors of vertices in $W_n$ are pairwise disjoint across distinct parents. -/
theorem pairwiseDisjoint_directSuccessors (hG : G.IsTree) [G.LocallyFinite] (x₀ : V) (n : ℕ) :
    (boundarySphere hG x₀ n : Set V).PairwiseDisjoint (directSuccessors hG x₀) := by
  intro x₁ _ x₂ _ hne
  change Disjoint (directSuccessors hG x₀ x₁) (directSuccessors hG x₀ x₂)
  rw [Finset.disjoint_left]
  intro y hy₁ hy₂
  rw [mem_directSuccessors_iff] at hy₁ hy₂
  have hc₁ : hG.IsChild x₀ x₁ y := hG.isChild_iff_adj_and_dist_eq.mpr hy₁
  have hc₂ : hG.IsChild x₀ x₂ y := hG.isChild_iff_adj_and_dist_eq.mpr hy₂
  exact hne (hc₁.unique_parent hc₂)

/-- Inductive sphere decomposition $W_{n+1} = \bigcup_{x \in W_n} S(x)$. -/
theorem boundarySphere_succ_eq_biUnion (hG : G.IsTree) [G.LocallyFinite] [DecidableEq V]
    (x₀ : V) (n : ℕ) :
    boundarySphere hG x₀ (n + 1) = (boundarySphere hG x₀ n).biUnion (directSuccessors hG x₀) := by
  ext y
  simp only [mem_boundarySphere_iff, mem_biUnion, mem_directSuccessors_iff]
  constructor
  · intro hy
    have hy_ne : y ≠ x₀ := by
      rintro rfl
      simp at hy
    refine ⟨hG.treeParent x₀ y, ?_, hG.adj_treeParent hy_ne, ?_⟩
    · have hlen := hG.vertexLength_treeParent_add_one (o := x₀) hy_ne
      simp only [G.vertexLength_def] at hlen
      omega
    · have hlen := hG.vertexLength_treeParent_add_one (o := x₀) hy_ne
      simp only [G.vertexLength_def] at hlen
      omega
  · rintro ⟨x, hx, _, hy⟩
    omega

/-- Any vertex `y` lies in `volumeBall hG x₀ (G.dist x₀ y)`. -/
theorem mem_volumeBall_self_dist (hG : G.IsTree) [G.LocallyFinite] (x₀ y : V) :
    y ∈ volumeBall hG x₀ (G.dist x₀ y) := by
  rw [mem_volumeBall_iff]

/-- Every finite subset `J : Finset V` is contained in `volumeBall hG x₀ n` for sufficiently large
radius `n`. -/
theorem exists_subset_volumeBall (hG : G.IsTree) [G.LocallyFinite] (x₀ : V) (J : Finset V) :
    ∃ n : ℕ, J ⊆ volumeBall hG x₀ n := by
  refine ⟨J.sup (G.dist x₀), fun x hx ↦ ?_⟩
  rw [mem_volumeBall_iff]
  exact Finset.le_sup hx

end RootedTreeShells

section CayleyTreeRealization

/-- The $k$-branching Cayley tree $\Gamma^k$ of uniform vertex degree $k + 1$, realized as the
Cayley graph of the $(k + 1)$-fold free product of order-$2$ cyclic groups. -/
abbrev cayleyTreeGraph (k : ℕ) : SimpleGraph (Group.InvolutionFreeProduct (Fin (k + 1))) :=
  SimpleGraph.involutionCayleyTree (Fin (k + 1))

/-- $\Gamma^k$ is a combinatorial tree for every $k \in \mathbb{N}$. -/
theorem cayleyTree_isTree (k : ℕ) : (cayleyTreeGraph k).IsTree :=
  SimpleGraph.isTree_involutionCayleyTree (Fin (k + 1))

/-- Every vertex of $\Gamma^k$ has degree $k + 1$. -/
theorem degree_cayleyTree (k : ℕ) (x : Group.InvolutionFreeProduct (Fin (k + 1))) :
    (cayleyTreeGraph k).degree x = k + 1 := by
  simpa [cayleyTreeGraph] using
    SimpleGraph.degree_involutionCayleyTree (α := Fin (k + 1)) x

/-- At the root `1`, all $k + 1$ neighbors are direct successors: $|S(1)| = k + 1$. -/
theorem card_directSuccessors_cayleyTree_root (k : ℕ) :
    (directSuccessors (cayleyTree_isTree k) 1 1).card = k + 1 := by
  classical
  have heq :
      directSuccessors (cayleyTree_isTree k) 1 1 = (cayleyTreeGraph k).neighborFinset 1 := by
    ext y
    simp only [mem_directSuccessors_iff, mem_neighborFinset, dist_self, zero_add,
      and_iff_left_iff_imp]
    intro hadj
    exact SimpleGraph.dist_eq_one_iff_adj.mpr hadj
  rw [heq, SimpleGraph.card_neighborFinset_eq_degree, degree_cayleyTree]

/-- Every non-root vertex $x \ne 1$ in $\Gamma^k$ has exactly $k$ direct successors:
$|S(x)| = k$. -/
theorem card_directSuccessors_cayleyTree_ne_root (k : ℕ)
    {x : Group.InvolutionFreeProduct (Fin (k + 1))} (hx : x ≠ 1) :
    (directSuccessors (cayleyTree_isTree k) 1 x).card = k := by
  classical
  have hp_mem :
      (cayleyTree_isTree k).treeParent 1 x ∈ (cayleyTreeGraph k).neighborFinset x := by
    rw [mem_neighborFinset]
    exact ((cayleyTree_isTree k).adj_treeParent hx).symm
  have heq :
      directSuccessors (cayleyTree_isTree k) 1 x =
        ((cayleyTreeGraph k).neighborFinset x).erase ((cayleyTree_isTree k).treeParent 1 x) := by
    ext y
    simp only [mem_directSuccessors_iff, mem_erase, mem_neighborFinset]
    constructor
    · rintro ⟨hadj, hdist⟩
      refine ⟨?_, hadj⟩
      rintro rfl
      have hlen := (cayleyTree_isTree k).vertexLength_treeParent_add_one (o := 1) hx
      simp only [SimpleGraph.vertexLength_def] at hlen
      omega
    · rintro ⟨hne, hadj⟩
      refine ⟨hadj, ?_⟩
      rcases (cayleyTree_isTree k).adj_iff_isChild_or_isChild (o := 1) |>.mp hadj with
        hchild | hparent
      · exact hchild.vertexLength_eq
      · exfalso
        exact hne (((cayleyTree_isTree k).treeParent_eq_iff hx).mpr hparent).symm
  rw [heq, Finset.card_erase_of_mem hp_mem, SimpleGraph.card_neighborFinset_eq_degree,
    degree_cayleyTree, Nat.add_sub_cancel]

end CayleyTreeRealization

section BilayerHamiltonianAndGibbs

variable {V : Type*} {G : SimpleGraph V}

/-- Two-coupling finite-volume bilayer Hamiltonian $H_n^{(J_1, J_2)}(s_n, \sigma_n)$ on $V_n$,
summing directed parent-to-child edges `(x, y)` for $x \in V_n$, $y \in S(x) \cap V_n$ and
single-site log-likelihood terms $p(s_n(x), \sigma_n(x))$ over $x \in V_n$. -/
noncomputable def generalBilayerHamiltonian (hG : G.IsTree) [G.LocallyFinite] [DecidableEq V]
    (x₀ : V) (J₁ J₂ : ℝ) (p : Bool → Bool → ℝ) (n : ℕ)
    (s σ : volumeBall hG x₀ n → Bool) : ℝ :=
  -(∑ x : volumeBall hG x₀ n,
      ∑ y ∈ directSuccessors hG x₀ x.1,
        if hy : y ∈ volumeBall hG x₀ n then
          J₁ * isingSpin (s x) * isingSpin (s ⟨y, hy⟩) -
            J₂ * isingSpin (σ x) * isingSpin (σ ⟨y, hy⟩)
        else 0) -
    ∑ x : volumeBall hG x₀ n, p (s x) (σ x)

/-- Finite-volume bilayer Ising–HMM Hamiltonian $H_n(s_n, \sigma_n)$ with $J_1 = J_2 = J$. -/
noncomputable def bilayerHamiltonian (hG : G.IsTree) [G.LocallyFinite] [DecidableEq V]
    (x₀ : V) (J : ℝ) (p : Bool → Bool → ℝ) (n : ℕ)
    (s σ : volumeBall hG x₀ n → Bool) : ℝ :=
  generalBilayerHamiltonian hG x₀ J J p n s σ

/-- Definitional bridge equating `bilayerHamiltonian` with the $J_1 = J_2 = J$ specialization of
`generalBilayerHamiltonian`. -/
theorem bilayerHamiltonian_eq_general (hG : G.IsTree) [G.LocallyFinite] [DecidableEq V]
    (x₀ : V) (J : ℝ) (p : Bool → Bool → ℝ) (n : ℕ) (s σ : volumeBall hG x₀ n → Bool) :
    bilayerHamiltonian hG x₀ J p n s σ =
      -(∑ x : volumeBall hG x₀ n,
          ∑ y ∈ directSuccessors hG x₀ x.1,
            if hy : y ∈ volumeBall hG x₀ n then
              J * (isingSpin (s x) * isingSpin (s ⟨y, hy⟩) -
                isingSpin (σ x) * isingSpin (σ ⟨y, hy⟩))
            else 0) -
        ∑ x : volumeBall hG x₀ n, p (s x) (σ x) := by
  simp only [bilayerHamiltonian, generalBilayerHamiltonian]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  split_ifs with hy
  · ring
  · rfl

/-- Definitional unfolding of `generalBilayerHamiltonian`. -/
theorem generalBilayerHamiltonian_def (hG : G.IsTree) [G.LocallyFinite] [DecidableEq V]
    (x₀ : V) (J₁ J₂ : ℝ) (p : Bool → Bool → ℝ) (n : ℕ) (s σ : volumeBall hG x₀ n → Bool) :
    generalBilayerHamiltonian hG x₀ J₁ J₂ p n s σ =
      -(∑ x : volumeBall hG x₀ n,
          ∑ y ∈ directSuccessors hG x₀ x.1,
            if hy : y ∈ volumeBall hG x₀ n then
              J₁ * isingSpin (s x) * isingSpin (s ⟨y, hy⟩) -
                J₂ * isingSpin (σ x) * isingSpin (σ ⟨y, hy⟩)
            else 0) -
        ∑ x : volumeBall hG x₀ n, p (s x) (σ x) :=
  rfl

/-- Definitional unfolding of `bilayerHamiltonian`. -/
theorem bilayerHamiltonian_def (hG : G.IsTree) [G.LocallyFinite] [DecidableEq V]
    (x₀ : V) (J : ℝ) (p : Bool → Bool → ℝ) (n : ℕ) (s σ : volumeBall hG x₀ n → Bool) :
    bilayerHamiltonian hG x₀ J p n s σ =
      generalBilayerHamiltonian hG x₀ J J p n s σ :=
  rfl

/-- Restriction of a configuration on `volumeBall hG x₀ (n + 1)` to `volumeBall hG x₀ n`. -/
def restrictBallSucc (hG : G.IsTree) [G.LocallyFinite] (x₀ : V) (n : ℕ)
    (s : volumeBall hG x₀ (n + 1) → Bool) : volumeBall hG x₀ n → Bool :=
  fun x ↦ s ⟨x.1, by
    rw [mem_volumeBall_iff]
    have hx := (mem_volumeBall_iff hG).mp x.2
    omega⟩

@[simp]
theorem restrictBallSucc_apply (hG : G.IsTree) [G.LocallyFinite] (x₀ : V) (n : ℕ)
    (s : volumeBall hG x₀ (n + 1) → Bool) (x : volumeBall hG x₀ n) :
    restrictBallSucc hG x₀ n s x =
      s ⟨x.1, by
        rw [mem_volumeBall_iff]
        have hx := (mem_volumeBall_iff hG).mp x.2
        omega⟩ :=
  rfl

private lemma split_volumeBall_succ_sum (hG : G.IsTree) [G.LocallyFinite] [DecidableEq V]
    (x₀ : V) (n : ℕ) (f : volumeBall hG x₀ (n + 1) → ℝ) :
    (∑ x : volumeBall hG x₀ (n + 1), f x) =
      (∑ x : volumeBall hG x₀ n,
        f ⟨x.1, by
          rw [mem_volumeBall_iff]
          have hx := (mem_volumeBall_iff hG).mp x.2
          omega⟩) +
        ∑ x ∈ boundarySphere hG x₀ (n + 1),
          if hx : x ∈ volumeBall hG x₀ (n + 1) then f ⟨x, hx⟩ else 0 := by
  have hsplit := Finset.sum_union (disjoint_volumeBall_boundarySphere_succ hG x₀ n)
    (f := fun x : V ↦ if hx : x ∈ volumeBall hG x₀ (n + 1) then f ⟨x, hx⟩ else 0)
  rw [← volumeBall_succ hG x₀ n] at hsplit
  have h1 :
      (∑ x ∈ volumeBall hG x₀ (n + 1),
        if hx : x ∈ volumeBall hG x₀ (n + 1) then f ⟨x, hx⟩ else 0) =
        ∑ x : volumeBall hG x₀ (n + 1), f x := by
    rw [← Finset.sum_coe_sort (volumeBall hG x₀ (n + 1))]
    exact Finset.sum_congr rfl fun x _ ↦ dite_eq_left x.2
  have h2 :
      (∑ x ∈ volumeBall hG x₀ n,
        if hx : x ∈ volumeBall hG x₀ (n + 1) then f ⟨x, hx⟩ else 0) =
        ∑ x : volumeBall hG x₀ n,
          f ⟨x.1, by
            rw [mem_volumeBall_iff]
            have hx := (mem_volumeBall_iff hG).mp x.2
            omega⟩ := by
    rw [← Finset.sum_coe_sort (volumeBall hG x₀ n)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hx' : x.1 ∈ volumeBall hG x₀ (n + 1) := by
      rw [mem_volumeBall_iff]
      have hxl := (mem_volumeBall_iff hG).mp x.2
      omega
    exact dite_eq_left hx'
  rw [h1, h2] at hsplit
  exact hsplit

/-- Inductive volume decomposition of `bilayerHamiltonian` from $V_n$ to $V_{n+1}$. -/
theorem bilayerHamiltonian_succ (hG : G.IsTree) [G.LocallyFinite] [DecidableEq V]
    (x₀ : V) (J : ℝ) (p : Bool → Bool → ℝ) (n : ℕ)
    (s σ : volumeBall hG x₀ (n + 1) → Bool) :
    bilayerHamiltonian hG x₀ J p (n + 1) s σ =
      bilayerHamiltonian hG x₀ J p n (restrictBallSucc hG x₀ n s) (restrictBallSucc hG x₀ n σ) -
        (∑ x ∈ boundarySphere hG x₀ n,
          if hx : x ∈ volumeBall hG x₀ (n + 1) then
            ∑ y ∈ directSuccessors hG x₀ x,
              if hy : y ∈ volumeBall hG x₀ (n + 1) then
                J * (isingSpin (s ⟨x, hx⟩) * isingSpin (s ⟨y, hy⟩) -
                  isingSpin (σ ⟨x, hx⟩) * isingSpin (σ ⟨y, hy⟩))
              else 0
          else 0) -
        ∑ x ∈ boundarySphere hG x₀ (n + 1),
          if hx : x ∈ volumeBall hG x₀ (n + 1) then p (s ⟨x, hx⟩) (σ ⟨x, hx⟩) else 0 := by
  simp only [bilayerHamiltonian_eq_general, restrictBallSucc]
  rw [split_volumeBall_succ_sum hG x₀ n
    (fun x : volumeBall hG x₀ (n + 1) ↦
      ∑ y ∈ directSuccessors hG x₀ x.1,
        if hy : y ∈ volumeBall hG x₀ (n + 1) then
          J * (isingSpin (s x) * isingSpin (s ⟨y, hy⟩) -
            isingSpin (σ x) * isingSpin (σ ⟨y, hy⟩))
        else 0)]
  rw [split_volumeBall_succ_sum hG x₀ n (fun x : volumeBall hG x₀ (n + 1) ↦ p (s x) (σ x))]
  have houter_zero :
      (∑ x ∈ boundarySphere hG x₀ (n + 1),
        if hx : x ∈ volumeBall hG x₀ (n + 1) then
          ∑ y ∈ directSuccessors hG x₀ x,
            if hy : y ∈ volumeBall hG x₀ (n + 1) then
              J * (isingSpin (s ⟨x, hx⟩) * isingSpin (s ⟨y, hy⟩) -
                isingSpin (σ ⟨x, hx⟩) * isingSpin (σ ⟨y, hy⟩))
            else 0
        else 0) = 0 := by
    refine Finset.sum_eq_zero fun x hxB ↦ ?_
    rw [dite_eq_left (boundarySphere_subset_volumeBall hG x₀ (n + 1) hxB)]
    refine Finset.sum_eq_zero fun y hyS ↦ ?_
    have hnot : y ∉ volumeBall hG x₀ (n + 1) := by
      rw [mem_volumeBall_iff]
      have hxm := (mem_boundarySphere_iff hG).mp hxB
      have hxy := ((mem_directSuccessors_iff hG).mp hyS).2
      omega
    exact dite_eq_right hnot
  have hinner_term :
      ∀ (x : volumeBall hG x₀ n) (y : V) (hyS : y ∈ directSuccessors hG x₀ x.1),
        (if hy : y ∈ volumeBall hG x₀ (n + 1) then
          J * (isingSpin (s ⟨x.1, by
              rw [mem_volumeBall_iff]
              have hx := (mem_volumeBall_iff hG).mp x.2
              omega⟩) * isingSpin (s ⟨y, hy⟩) -
            isingSpin (σ ⟨x.1, by
              rw [mem_volumeBall_iff]
              have hx := (mem_volumeBall_iff hG).mp x.2
              omega⟩) * isingSpin (σ ⟨y, hy⟩))
        else 0) =
          (if hy : y ∈ volumeBall hG x₀ n then
            J * (isingSpin (s ⟨x.1, by
                rw [mem_volumeBall_iff]
                have hx := (mem_volumeBall_iff hG).mp x.2
                omega⟩) * isingSpin (s ⟨y, by
                rw [mem_volumeBall_iff]
                have hyl := (mem_volumeBall_iff hG).mp hy
                omega⟩) -
              isingSpin (σ ⟨x.1, by
                rw [mem_volumeBall_iff]
                have hx := (mem_volumeBall_iff hG).mp x.2
                omega⟩) * isingSpin (σ ⟨y, by
                rw [mem_volumeBall_iff]
                have hyl := (mem_volumeBall_iff hG).mp hy
                omega⟩))
          else 0) +
          if x.1 ∈ boundarySphere hG x₀ n then
            J * (isingSpin (s ⟨x.1, by
                rw [mem_volumeBall_iff]
                have hx := (mem_volumeBall_iff hG).mp x.2
                omega⟩) * isingSpin (s ⟨y, by
                rw [mem_volumeBall_iff]
                have hx := (mem_volumeBall_iff hG).mp x.2
                have hxy := ((mem_directSuccessors_iff hG).mp hyS).2
                omega⟩) -
              isingSpin (σ ⟨x.1, by
                rw [mem_volumeBall_iff]
                have hx := (mem_volumeBall_iff hG).mp x.2
                omega⟩) * isingSpin (σ ⟨y, by
                rw [mem_volumeBall_iff]
                have hx := (mem_volumeBall_iff hG).mp x.2
                have hxy := ((mem_directSuccessors_iff hG).mp hyS).2
                omega⟩))
          else 0 := by
    intro x y hyS
    have hy1 : y ∈ volumeBall hG x₀ (n + 1) := by
      rw [mem_volumeBall_iff]
      have hx := (mem_volumeBall_iff hG).mp x.2
      have hxy := ((mem_directSuccessors_iff hG).mp hyS).2
      omega
    rw [dite_eq_left hy1]
    by_cases hxb : x.1 ∈ boundarySphere hG x₀ n
    · have hyn : y ∉ volumeBall hG x₀ n := by
        rw [mem_volumeBall_iff]
        have hxm := (mem_boundarySphere_iff hG).mp hxb
        have hxy := ((mem_directSuccessors_iff hG).mp hyS).2
        omega
      rw [dite_eq_right hyn, ite_eq_left hxb, zero_add]
    · have hyn : y ∈ volumeBall hG x₀ n := by
        rw [mem_volumeBall_iff]
        have hx := (mem_volumeBall_iff hG).mp x.2
        have hxm : G.dist x₀ x.1 ≠ n := fun h ↦ hxb ((mem_boundarySphere_iff hG).mpr h)
        have hxy := ((mem_directSuccessors_iff hG).mp hyS).2
        omega
      rw [dite_eq_left hyn, ite_eq_right hxb, add_zero]
  have hinner_split :
      (∑ x : volumeBall hG x₀ n,
        ∑ y ∈ directSuccessors hG x₀ x.1,
          if hy : y ∈ volumeBall hG x₀ (n + 1) then
            J * (isingSpin (s ⟨x.1, by
                rw [mem_volumeBall_iff]
                have hx := (mem_volumeBall_iff hG).mp x.2
                omega⟩) * isingSpin (s ⟨y, hy⟩) -
              isingSpin (σ ⟨x.1, by
                rw [mem_volumeBall_iff]
                have hx := (mem_volumeBall_iff hG).mp x.2
                omega⟩) * isingSpin (σ ⟨y, hy⟩))
          else 0) =
        (∑ x : volumeBall hG x₀ n,
          ∑ y ∈ directSuccessors hG x₀ x.1,
            if hy : y ∈ volumeBall hG x₀ n then
              J * (isingSpin (s ⟨x.1, by
                  rw [mem_volumeBall_iff]
                  have hx := (mem_volumeBall_iff hG).mp x.2
                  omega⟩) * isingSpin (s ⟨y, by
                  rw [mem_volumeBall_iff]
                  have hyl := (mem_volumeBall_iff hG).mp hy
                  omega⟩) -
                isingSpin (σ ⟨x.1, by
                  rw [mem_volumeBall_iff]
                  have hx := (mem_volumeBall_iff hG).mp x.2
                  omega⟩) * isingSpin (σ ⟨y, by
                  rw [mem_volumeBall_iff]
                  have hyl := (mem_volumeBall_iff hG).mp hy
                  omega⟩))
            else 0) +
        ∑ x ∈ boundarySphere hG x₀ n,
          if hx : x ∈ volumeBall hG x₀ (n + 1) then
            ∑ y ∈ directSuccessors hG x₀ x,
              if hy : y ∈ volumeBall hG x₀ (n + 1) then
                J * (isingSpin (s ⟨x, hx⟩) * isingSpin (s ⟨y, hy⟩) -
                  isingSpin (σ ⟨x, hx⟩) * isingSpin (σ ⟨y, hy⟩))
              else 0
          else 0 := by
    have hrewrite :
        (∑ x : volumeBall hG x₀ n,
          ∑ y ∈ directSuccessors hG x₀ x.1,
            if hy : y ∈ volumeBall hG x₀ (n + 1) then
              J * (isingSpin (s ⟨x.1, by
                  rw [mem_volumeBall_iff]
                  have hx := (mem_volumeBall_iff hG).mp x.2
                  omega⟩) * isingSpin (s ⟨y, hy⟩) -
                isingSpin (σ ⟨x.1, by
                  rw [mem_volumeBall_iff]
                  have hx := (mem_volumeBall_iff hG).mp x.2
                  omega⟩) * isingSpin (σ ⟨y, hy⟩))
            else 0) =
          (∑ x : volumeBall hG x₀ n,
            ∑ y ∈ directSuccessors hG x₀ x.1,
              if hy : y ∈ volumeBall hG x₀ n then
                J * (isingSpin (s ⟨x.1, by
                    rw [mem_volumeBall_iff]
                    have hx := (mem_volumeBall_iff hG).mp x.2
                    omega⟩) * isingSpin (s ⟨y, by
                    rw [mem_volumeBall_iff]
                    have hyl := (mem_volumeBall_iff hG).mp hy
                    omega⟩) -
                  isingSpin (σ ⟨x.1, by
                    rw [mem_volumeBall_iff]
                    have hx := (mem_volumeBall_iff hG).mp x.2
                    omega⟩) * isingSpin (σ ⟨y, by
                    rw [mem_volumeBall_iff]
                    have hyl := (mem_volumeBall_iff hG).mp hy
                    omega⟩))
              else 0) +
          ∑ x : volumeBall hG x₀ n,
            ∑ y ∈ (directSuccessors hG x₀ x.1).attach,
              if x.1 ∈ boundarySphere hG x₀ n then
                J * (isingSpin (s ⟨x.1, by
                    rw [mem_volumeBall_iff]
                    have hx := (mem_volumeBall_iff hG).mp x.2
                    omega⟩) * isingSpin (s ⟨y.1, by
                    rw [mem_volumeBall_iff]
                    have hx := (mem_volumeBall_iff hG).mp x.2
                    have hxy := ((mem_directSuccessors_iff hG).mp y.2).2
                    omega⟩) -
                  isingSpin (σ ⟨x.1, by
                    rw [mem_volumeBall_iff]
                    have hx := (mem_volumeBall_iff hG).mp x.2
                    omega⟩) * isingSpin (σ ⟨y.1, by
                    rw [mem_volumeBall_iff]
                    have hx := (mem_volumeBall_iff hG).mp x.2
                    have hxy := ((mem_directSuccessors_iff hG).mp y.2).2
                    omega⟩))
              else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_attach (s := directSuccessors hG x₀ x.1)
        (f := fun y ↦ if hy : y ∈ volumeBall hG x₀ (n + 1) then
          J * (isingSpin (s ⟨x.1, by
              rw [mem_volumeBall_iff]
              have hx := (mem_volumeBall_iff hG).mp x.2
              omega⟩) * isingSpin (s ⟨y, hy⟩) -
            isingSpin (σ ⟨x.1, by
              rw [mem_volumeBall_iff]
              have hx := (mem_volumeBall_iff hG).mp x.2
              omega⟩) * isingSpin (σ ⟨y, hy⟩))
        else 0)]
      rw [← Finset.sum_attach (s := directSuccessors hG x₀ x.1)
        (f := fun y ↦ if hy : y ∈ volumeBall hG x₀ n then
          J * (isingSpin (s ⟨x.1, by
              rw [mem_volumeBall_iff]
              have hx := (mem_volumeBall_iff hG).mp x.2
              omega⟩) * isingSpin (s ⟨y, by
              rw [mem_volumeBall_iff]
              have hyl := (mem_volumeBall_iff hG).mp hy
              omega⟩) -
            isingSpin (σ ⟨x.1, by
              rw [mem_volumeBall_iff]
              have hx := (mem_volumeBall_iff hG).mp x.2
              omega⟩) * isingSpin (σ ⟨y, by
              rw [mem_volumeBall_iff]
              have hyl := (mem_volumeBall_iff hG).mp hy
              omega⟩))
        else 0)]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ hinner_term x y.1 y.2
    rw [hrewrite]
    congr 1
    have hsub := boundarySphere_subset_volumeBall hG x₀ n
    have hball_eq :
        (∑ x : volumeBall hG x₀ n,
          ∑ y ∈ (directSuccessors hG x₀ x.1).attach,
            if x.1 ∈ boundarySphere hG x₀ n then
              J * (isingSpin (s ⟨x.1, by
                  rw [mem_volumeBall_iff]
                  have hx := (mem_volumeBall_iff hG).mp x.2
                  omega⟩) * isingSpin (s ⟨y.1, by
                  rw [mem_volumeBall_iff]
                  have hx := (mem_volumeBall_iff hG).mp x.2
                  have hxy := ((mem_directSuccessors_iff hG).mp y.2).2
                  omega⟩) -
                isingSpin (σ ⟨x.1, by
                  rw [mem_volumeBall_iff]
                  have hx := (mem_volumeBall_iff hG).mp x.2
                  omega⟩) * isingSpin (σ ⟨y.1, by
                  rw [mem_volumeBall_iff]
                  have hx := (mem_volumeBall_iff hG).mp x.2
                  have hxy := ((mem_directSuccessors_iff hG).mp y.2).2
                  omega⟩))
            else 0) =
          ∑ x ∈ volumeBall hG x₀ n,
            if hxV : x ∈ volumeBall hG x₀ n then
              ∑ y ∈ (directSuccessors hG x₀ x).attach,
                if x ∈ boundarySphere hG x₀ n then
                  J * (isingSpin (s ⟨x, by
                      rw [mem_volumeBall_iff]
                      have hx := (mem_volumeBall_iff hG).mp hxV
                      omega⟩) * isingSpin (s ⟨y.1, by
                      rw [mem_volumeBall_iff]
                      have hx := (mem_volumeBall_iff hG).mp hxV
                      have hxy := ((mem_directSuccessors_iff hG).mp y.2).2
                      omega⟩) -
                    isingSpin (σ ⟨x, by
                      rw [mem_volumeBall_iff]
                      have hx := (mem_volumeBall_iff hG).mp hxV
                      omega⟩) * isingSpin (σ ⟨y.1, by
                      rw [mem_volumeBall_iff]
                      have hx := (mem_volumeBall_iff hG).mp hxV
                      have hxy := ((mem_directSuccessors_iff hG).mp y.2).2
                      omega⟩))
                else 0
            else 0 := by
      rw [← Finset.sum_coe_sort (volumeBall hG x₀ n)]
      exact Finset.sum_congr rfl fun x _ ↦ by simp only [x.2, ↓reduceDIte]
    rw [hball_eq, ← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx1 : x ∈ volumeBall hG x₀ (n + 1) := by
        rw [mem_volumeBall_iff]
        have hxl := (mem_volumeBall_iff hG).mp (hsub hx)
        omega
      rw [dite_eq_left (hsub hx), dite_eq_left hx1,
        ← Finset.sum_attach (s := directSuccessors hG x₀ x)]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hy1 : y.1 ∈ volumeBall hG x₀ (n + 1) := by
        rw [mem_volumeBall_iff]
        have hxm := (mem_boundarySphere_iff hG).mp hx
        have hxy := ((mem_directSuccessors_iff hG).mp y.2).2
        omega
      rw [ite_eq_left hx, dite_eq_left hy1]
    · intro x hxV hxB
      rw [dite_eq_left hxV]
      refine Finset.sum_eq_zero fun y _ ↦ ite_eq_right hxB
  rw [hinner_split, houter_zero]
  ring

/-- Unnormalized finite-volume Boltzmann–Gibbs weight on $V_n$ with boundary fields
$h : V \to \mathrm{Bool} \to \mathrm{Bool} \to \mathbb{R}$. -/
noncomputable def finiteVolumeWeight (hG : G.IsTree) [G.LocallyFinite] [DecidableEq V]
    (x₀ : V) (β J : ℝ) (p : Bool → Bool → ℝ) (h : V → Bool → Bool → ℝ) (n : ℕ)
    (s σ : volumeBall hG x₀ n → Bool) : ℝ :=
  Real.exp (-β * bilayerHamiltonian hG x₀ J p n s σ +
    ∑ x ∈ boundarySphere hG x₀ n,
      if hx : x ∈ volumeBall hG x₀ n then h x (s ⟨x, hx⟩) (σ ⟨x, hx⟩) else 0)

/-- Definitional unfolding of `finiteVolumeWeight`. -/
theorem finiteVolumeWeight_def (hG : G.IsTree) [G.LocallyFinite] [DecidableEq V]
    (x₀ : V) (β J : ℝ) (p : Bool → Bool → ℝ) (h : V → Bool → Bool → ℝ) (n : ℕ)
    (s σ : volumeBall hG x₀ n → Bool) :
    finiteVolumeWeight hG x₀ β J p h n s σ =
      Real.exp (-β * bilayerHamiltonian hG x₀ J p n s σ +
        ∑ x ∈ boundarySphere hG x₀ n,
          if hx : x ∈ volumeBall hG x₀ n then h x (s ⟨x, hx⟩) (σ ⟨x, hx⟩) else 0) :=
  rfl

/-- Every finite-volume Boltzmann–Gibbs weight is strictly positive. -/
theorem finiteVolumeWeight_pos (hG : G.IsTree) [G.LocallyFinite] [DecidableEq V]
    (x₀ : V) (β J : ℝ) (p : Bool → Bool → ℝ) (h : V → Bool → Bool → ℝ) (n : ℕ)
    (s σ : volumeBall hG x₀ n → Bool) :
    0 < finiteVolumeWeight hG x₀ β J p h n s σ :=
  Real.exp_pos _

/-- Finite-volume partition function $Z_n$ normalizing `finiteVolumeWeight` over all spin pairs
$(s_n, \sigma_n) \in \{ \pm 1 \}^{V_n} \times \{ \pm 1 \}^{V_n}$. -/
noncomputable def finiteVolumePartition (hG : G.IsTree) [G.LocallyFinite] [DecidableEq V]
    (x₀ : V) (β J : ℝ) (p : Bool → Bool → ℝ) (h : V → Bool → Bool → ℝ) (n : ℕ) : ℝ :=
  ∑ cfg : (volumeBall hG x₀ n → Bool) × (volumeBall hG x₀ n → Bool),
    finiteVolumeWeight hG x₀ β J p h n cfg.1 cfg.2

/-- The finite-volume partition function $Z_n$ is strictly positive. -/
theorem finiteVolumePartition_pos (hG : G.IsTree) [G.LocallyFinite] [DecidableEq V]
    (x₀ : V) (β J : ℝ) (p : Bool → Bool → ℝ) (h : V → Bool → Bool → ℝ) (n : ℕ) :
    0 < finiteVolumePartition hG x₀ β J p h n := by
  unfold finiteVolumePartition
  exact Finset.sum_pos (fun cfg _ ↦ finiteVolumeWeight_pos hG x₀ β J p h n cfg.1 cfg.2)
    Finset.univ_nonempty

/-- Finite-volume Gibbs probability mass $\mu_n(s_n, \sigma_n) = Z_n^{-1} w_n(s_n, \sigma_n)$. -/
noncomputable def finiteVolumeProb (hG : G.IsTree) [G.LocallyFinite] [DecidableEq V]
    (x₀ : V) (β J : ℝ) (p : Bool → Bool → ℝ) (h : V → Bool → Bool → ℝ) (n : ℕ)
    (s σ : volumeBall hG x₀ n → Bool) : ℝ :=
  finiteVolumeWeight hG x₀ β J p h n s σ / finiteVolumePartition hG x₀ β J p h n

/-- Definitional unfolding of `finiteVolumeProb`. -/
theorem finiteVolumeProb_def (hG : G.IsTree) [G.LocallyFinite] [DecidableEq V]
    (x₀ : V) (β J : ℝ) (p : Bool → Bool → ℝ) (h : V → Bool → Bool → ℝ) (n : ℕ)
    (s σ : volumeBall hG x₀ n → Bool) :
    finiteVolumeProb hG x₀ β J p h n s σ =
      finiteVolumeWeight hG x₀ β J p h n s σ / finiteVolumePartition hG x₀ β J p h n :=
  rfl

/-- Every finite-volume Gibbs probability mass is strictly positive. -/
theorem finiteVolumeProb_pos (hG : G.IsTree) [G.LocallyFinite] [DecidableEq V]
    (x₀ : V) (β J : ℝ) (p : Bool → Bool → ℝ) (h : V → Bool → Bool → ℝ) (n : ℕ)
    (s σ : volumeBall hG x₀ n → Bool) :
    0 < finiteVolumeProb hG x₀ β J p h n s σ :=
  div_pos (finiteVolumeWeight_pos hG x₀ β J p h n s σ)
    (finiteVolumePartition_pos hG x₀ β J p h n)

/-- The finite-volume Gibbs probabilities $\mu_n(s_n, \sigma_n)$ sum to $1$ over all bilayer
configurations on $V_n$. -/
theorem sum_finiteVolumeProb (hG : G.IsTree) [G.LocallyFinite] [DecidableEq V]
    (x₀ : V) (β J : ℝ) (p : Bool → Bool → ℝ) (h : V → Bool → Bool → ℝ) (n : ℕ) :
    (∑ cfg : (volumeBall hG x₀ n → Bool) × (volumeBall hG x₀ n → Bool),
      finiteVolumeProb hG x₀ β J p h n cfg.1 cfg.2) = 1 := by
  unfold finiteVolumeProb
  rw [← Finset.sum_div]
  exact div_self (finiteVolumePartition_pos hG x₀ β J p h n).ne'

end BilayerHamiltonianAndGibbs

end Papers.arxiv_2504_13927
