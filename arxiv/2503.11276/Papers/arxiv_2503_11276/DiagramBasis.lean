module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward Pearce-Crump, "Permutation
   Equivariant Neural Networks for Symmetric Tensors", arXiv:2503.11276 (v2),
   https://arxiv.org/abs/2503.11276v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_2503_11276.Bipartitions
public import Papers.arxiv_2503_11276.OrbitBasis
public import Papers.arxiv_2503_11276.SymRep

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Diagram Basis of $\Hom_{S_n}(S^k(\mathbb{R}^n), S^l(\mathbb{R}^n))$

This module formalizes Section 5 and the diagram-basis results of Appendix A of
`arXiv:2503.11276` (`v1`) under standard Lean axioms, building on `Bipartitions.lean`,
`SymRep.lean`, and `OrbitBasis.lean`.

## Main definitions

- `Papers.arxiv_2503_11276.SphericalPartitionSpace`, `Papers.arxiv_2503_11276.orbitBasisSP`:
  the spherical partition vector space $SP_k^l(n)$ and its orbit basis $\{x_\pi\}$.
- `Papers.arxiv_2503_11276.gammaMap`: the linear map $\Gamma_{k,n}^l$ sending $x_\pi$ to
  $X_\pi$ when $\pi$ has at most $n$ blocks and to $0$ otherwise.
- `Papers.arxiv_2503_11276.diagramElemSP`, `Papers.arxiv_2503_11276.diagramBasisSP`: the
  diagram elements $d_\pi = \sum_{\pi \preceq \theta} x_\theta$ and diagram basis $\{d_\pi\}$ of
  $SP_k^l(n)$.
- `Papers.arxiv_2503_11276.diagramElemHom`, `Papers.arxiv_2503_11276.thetaMap`: the diagram
  basis maps $D_\pi = \sum_{\pi \preceq \theta,\, b(\theta) \le n} X_\theta$ and the linear map
  $\Theta_{k,n}^l$ defined on $\{d_\pi\}$.
- `Papers.arxiv_2503_11276.diagramBasisHom`: the diagram basis $\{D_\pi\}$ of
  `SymEquivHom n k l` indexed by `(k, l)`-bipartitions with at most `n` blocks.
- `Papers.arxiv_2503_11276.propagateDiagramPair`,
  `Papers.arxiv_2503_11276.tupleDiagramHom`, `Papers.arxiv_2503_11276.rawTupleDiagramHom`:
  arbitrary (possibly non-injective) spider-label propagation, its deduplicated diagram-basis
  sum repairing the multiplicity discrepancy, and the literal raw tuple sum.

## Main results

- `Papers.arxiv_2503_11276.surjective_gammaMap`,
  `Papers.arxiv_2503_11276.surjective_thetaMap`,
  `Papers.arxiv_2503_11276.thetaMap_eq_gammaMap`: surjectivity of $\Gamma_{k,n}^l$ and
  $\Theta_{k,n}^l$ and agreement $\Theta_{k,n}^l = \Gamma_{k,n}^l$.
- `Papers.arxiv_2503_11276.blockTriangular_diagramToOrbitMatrix`,
  `Papers.arxiv_2503_11276.isUpperTriangular_diagramToOrbitMatrix_reindex`,
  `Papers.arxiv_2503_11276.det_diagramToOrbitMatrix_reindex`: explicit unitriangularity of
  the transition from $\{d_\pi\}$ to $\{x_\pi\}$ for any block-count-ordered enumeration.
- `Papers.arxiv_2503_11276.toMatrix_diagramBasisHom`,
  `Papers.arxiv_2503_11276.symEquivHom_eq_sum_diagramBasis`: $0/1$ coarsening-indicator matrix
  entries of $D_\pi$ and unique expansion in the diagram basis.
- `Papers.arxiv_2503_11276.orbitBipartition_propagateDiagramPair`,
  `Papers.arxiv_2503_11276.mem_range_propagateDiagramPair_iff`,
  `Papers.arxiv_2503_11276.tupleDiagramHom_eq_diagramBasisHom`: spider-fusion realization of
  the coarsening interval and correctness of the deduplicated sum.
- `Papers.arxiv_2503_11276.toMatrix_rawTupleDiagramHom_eq_fiber_card`,
  `Papers.arxiv_2503_11276.rawTupleDiagramHom_eq_diagramBasisHom_iff`: fiber-cardinality
  formula for the raw tuple sum.
-/

@[expose] public section

namespace Papers.arxiv_2503_11276

open scoped Papers.arxiv_2503_11276 TensorProduct
open Module

private theorem intertwiningMap_finset_sum_toLinearMap {n k l : ℕ} {ι : Type*}
    (s : Finset ι) (g : ι → SymEquivHom n k l) :
    (∑ i ∈ s, g i).toLinearMap = ∑ i ∈ s, (g i).toLinearMap := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (g a + ∑ i ∈ s, g i).toLinearMap = (g a).toLinearMap + ∑ i ∈ s, (g i).toLinearMap
    rw [Representation.IntertwiningMap.add_toLinearMap, ih]

private theorem multiset_map_le_sum' {α : Type*} (M : Multiset α) (f g : α → ℕ)
    (h : ∀ a ∈ M, f a ≤ g a) : (M.map f).sum ≤ (M.map g).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact Nat.add_le_add (h a (Multiset.mem_cons_self a M))
      (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))

private theorem multiset_map_add_split' {α β : Type*} (f : α → β) (N : Multiset α)
    (A B : Multiset β) (h : N.map f = A + B) :
    ∃ N₁ N₂ : Multiset α, N = N₁ + N₂ ∧ N₁.map f = A ∧ N₂.map f = B := by
  induction N using Multiset.induction_on generalizing A B with
  | empty =>
    simp only [Multiset.map_zero, eq_comm, add_eq_zero] at h
    exact ⟨0, 0, rfl, by simp [h.1], by simp [h.2]⟩
  | cons a N ih =>
    rw [Multiset.map_cons] at h
    have hmem : f a ∈ A + B := h ▸ Multiset.mem_cons_self (f a) (N.map f)
    rcases Multiset.mem_add.mp hmem with ha | ha
    · obtain ⟨A', rfl⟩ := Multiset.exists_cons_of_mem ha
      rw [Multiset.cons_add, Multiset.cons_inj_right] at h
      obtain ⟨N₁, N₂, rfl, h1, h2⟩ := ih A' B h
      exact ⟨a ::ₘ N₁, N₂, (Multiset.cons_add a N₁ N₂).symm,
        by rw [Multiset.map_cons, h1], h2⟩
    · obtain ⟨B', rfl⟩ := Multiset.exists_cons_of_mem ha
      rw [Multiset.add_cons, Multiset.cons_inj_right] at h
      obtain ⟨N₁, N₂, rfl, h1, h2⟩ := ih A B' h
      exact ⟨N₁, a ::ₘ N₂, (Multiset.add_cons a N₁ N₂).symm, h1,
        by rw [Multiset.map_cons, h2]⟩

private theorem multiset_map_listSum_split' {α β : Type*} (f : α → β) (N : Multiset α)
    (L : List (Multiset β)) (h : N.map f = (L : Multiset (Multiset β)).sum) :
    ∃ K : List (Multiset α),
      K.length = L.length ∧ (K : Multiset (Multiset α)).sum = N ∧
      ∀ (i : ℕ) (hiK : i < K.length) (hiL : i < L.length), K[i].map f = L[i] := by
  induction L generalizing N with
  | nil =>
    simp only [Multiset.coe_nil, Multiset.sum_zero, Multiset.map_eq_zero] at h
    subst h
    exact ⟨[], rfl, rfl, fun i _ hiL => (Nat.not_lt_zero i hiL).elim⟩
  | cons B L ih =>
    simp only [← Multiset.cons_coe, Multiset.sum_cons] at h
    obtain ⟨N₁, N₂, rfl, h1, h2⟩ := multiset_map_add_split' f N B (L : Multiset _).sum h
    obtain ⟨K, hlen, hsum, hget⟩ := ih N₂ h2
    refine ⟨N₁ :: K, by simp [hlen], ?_, fun i hiK hiL => ?_⟩
    · simp only [← Multiset.cons_coe, Multiset.sum_cons, hsum]
    · cases i with
      | zero => simpa using h1
      | succ j => exact hget j (Nat.lt_of_succ_lt_succ hiK) (Nat.lt_of_succ_lt_succ hiL)

private theorem multiset_map_list_split' {α β : Type*} (f : α → β) (N : Multiset α)
    (L : List β) (h : N.map f = (L : Multiset β)) :
    ∃ K : List α, K.length = L.length ∧ (K : Multiset α) = N ∧
      ∀ (i : ℕ) (hiK : i < K.length) (hiL : i < L.length), f K[i] = L[i] := by
  induction L generalizing N with
  | nil =>
    simp only [Multiset.coe_nil, Multiset.map_eq_zero] at h
    subst h
    exact ⟨[], rfl, rfl, fun i _ hiL => (Nat.not_lt_zero i hiL).elim⟩
  | cons b L ih =>
    simp only [← Multiset.cons_coe] at h
    have hb : b ∈ N.map f := h ▸ Multiset.mem_cons_self b (L : Multiset β)
    rcases Multiset.mem_map.mp hb with ⟨a, ha, rfl⟩
    obtain ⟨N', rfl⟩ := Multiset.exists_cons_of_mem ha
    rw [Multiset.map_cons, Multiset.cons_inj_right] at h
    obtain ⟨K, hlen, hsum, hget⟩ := ih N' h
    refine ⟨a :: K, by simp [hlen], ?_, fun i hiK hiL => ?_⟩
    · simp only [← Multiset.cons_coe, hsum]
    · cases i with
      | zero => rfl
      | succ j => exact hget j (Nat.lt_of_succ_lt_succ hiK) (Nat.lt_of_succ_lt_succ hiL)

private theorem finset_univ_val_map_eq_ofFn_diag {t : ℕ} {α : Type*} (f : Fin t → α) :
    (Finset.univ : Finset (Fin t)).val.map f = ↑(List.ofFn f) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Fin.univ_succ, Finset.cons_val, Multiset.map_cons, List.ofFn_succ, ← Multiset.cons_coe]
    congr 1
    rw [Finset.map_val, Multiset.map_map]
    exact ih (f ∘ Fin.succ)

/-! ### Spherical Partition Vector Space $SP_k^l(n)$ and Map $\Gamma_{k,n}^l$ -/

/-- The spherical partition vector space $SP_k^l(n)$, defined as the formal $\mathbb{R}$-linear
span of all `(k, l)`-orbit bipartition diagrams. -/
abbrev SphericalPartitionSpace (k l : ℕ) : Type :=
  Bipartition k l →₀ ℝ

/-- The orbit basis $\{x_\pi\}$ of `SphericalPartitionSpace k l`. -/
noncomputable def orbitBasisSP (k l : ℕ) :
    Basis (Bipartition k l) ℝ (SphericalPartitionSpace k l) :=
  Finsupp.basisSingleOne

theorem orbitBasisSP_eq_single (k l : ℕ) (π : Bipartition k l) :
    orbitBasisSP k l π = Finsupp.single π (1 : ℝ) :=
  congrFun Finsupp.coe_basisSingleOne π

@[simp]
theorem orbitBasisSP_apply (k l : ℕ) (π θ : Bipartition k l) :
    orbitBasisSP k l π θ = if π = θ then (1 : ℝ) else 0 := by
  rw [orbitBasisSP_eq_single, Finsupp.single_apply]

@[simp]
theorem orbitBasisSP_repr_apply (k l : ℕ) (x : SphericalPartitionSpace k l)
    (π : Bipartition k l) :
    (orbitBasisSP k l).repr x π = x π := rfl

theorem finrank_sphericalPartitionSpace (k l : ℕ) :
    Module.finrank ℝ (SphericalPartitionSpace k l) = pTotal k l :=
  Module.finrank_eq_card_basis (orbitBasisSP k l)

/-- **Definition `\ref{partmatrixmap}`**: linear map $\Gamma_{k,n}^l : SP_k^l(n) \to
\Hom_{S_n}(S^k(\mathbb{R}^n), S^l(\mathbb{R}^n))$ sending $x_\pi$ to $X_\pi$ if $\pi$ has at
most $n$ blocks and to $0$ otherwise. -/
noncomputable def gammaMap (n k l : ℕ) :
    SphericalPartitionSpace k l →ₗ[ℝ] SymEquivHom n k l :=
  (orbitBasisSP k l).constr ℝ fun π =>
    if h : π.parts.card ≤ n then orbitBasisHom n k l ⟨π, h⟩ else 0

@[simp]
theorem gammaMap_orbitBasisSP (n k l : ℕ) (π : Bipartition k l) :
    gammaMap n k l (orbitBasisSP k l π) =
      if h : π.parts.card ≤ n then orbitBasisHom n k l ⟨π, h⟩ else 0 :=
  (orbitBasisSP k l).constr_basis ℝ _ π

theorem gammaMap_orbitBasisSP_of_le (n k l : ℕ) {π : Bipartition k l}
    (h : π.parts.card ≤ n) :
    gammaMap n k l (orbitBasisSP k l π) = orbitBasisHom n k l ⟨π, h⟩ := by
  rw [gammaMap_orbitBasisSP]
  split_ifs
  rfl

theorem gammaMap_orbitBasisSP_of_gt (n k l : ℕ) {π : Bipartition k l}
    (h : n < π.parts.card) :
    gammaMap n k l (orbitBasisSP k l π) = 0 := by
  rw [gammaMap_orbitBasisSP]
  split_ifs with hle
  · exact False.elim ((Nat.not_le.mpr h) hle)
  · rfl

/-- The map $\Gamma_{k,n}^l$ is surjective onto
$\Hom_{S_n}(S^k(\mathbb{R}^n), S^l(\mathbb{R}^n))$. -/
theorem surjective_gammaMap (n k l : ℕ) :
    Function.Surjective (gammaMap n k l) := by
  intro f
  refine ⟨∑ π : {π : Bipartition k l // π.parts.card ≤ n},
    (orbitBasisHom n k l).repr f π • orbitBasisSP k l π.1, ?_⟩
  rw [map_sum]
  refine Eq.trans ?_ ((orbitBasisHom n k l).sum_repr f)
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [map_smul, gammaMap_orbitBasisSP_of_le n k l π.2]

/-! ### Diagram Basis $\{d_\pi\}$ of $SP_k^l(n)$ and Unitriangularity -/

/-- If `π ≤ θ` in the coarsening order and `θ` has the same number of blocks as `π`, then
`π = θ`. -/
theorem eq_of_le_of_card_eq {k l : ℕ} {π θ : Bipartition k l}
    (hle : π ≤ θ) (hcard : θ.parts.card = π.parts.card) : π = θ := by
  rcases (Bipartition.le_iff_refines π θ).mp hle with ⟨M, hne, hsum, hmap⟩
  have hsum_card : (M.map Multiset.card).sum = π.parts.card := by
    rw [← hsum]
    clear hne hsum hmap hcard
    induction M using Multiset.induction_on with
    | empty => simp
    | cons g M ih => simp [ih]
  have hM_card : M.card = (M.map Multiset.card).sum := by
    rw [hsum_card, ← hcard, ← hmap, Multiset.card_map]
  have hcard_one : ∀ g ∈ M, g.card = 1 := by
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨g₀, hg₀, hne1⟩
    have hge1 : ∀ g ∈ M, 1 ≤ g.card := fun g hg =>
      Nat.pos_of_ne_zero fun hc => hne g hg (Multiset.card_eq_zero.mp hc)
    have hlt : 1 < g₀.card := lt_of_le_of_ne (hge1 g₀ hg₀) (Ne.symm hne1)
    obtain ⟨M', rfl⟩ := Multiset.exists_cons_of_mem hg₀
    have hle_rest : M'.card ≤ (M'.map Multiset.card).sum := by
      calc
        M'.card = (M'.map (fun _ => (1 : ℕ))).sum := by simp
        _ ≤ (M'.map Multiset.card).sum :=
          multiset_map_le_sum' M' _ _ fun g hg => hge1 g (Multiset.mem_cons_of_mem hg)
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons] at hM_card
    omega
  have hsing : M.map (fun g => ({g.sum} : Multiset (ℕ × ℕ))) = M := by
    conv_rhs => rw [← Multiset.map_id' M]
    refine Multiset.map_congr rfl fun g hg => ?_
    obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp (hcard_one g hg)
    simp [ha]
  refine Bipartition.ext ?_
  calc
    π.parts = M.sum := hsum.symm
    _ = (M.map (fun g => ({g.sum} : Multiset (ℕ × ℕ)))).sum := by rw [hsing]
    _ = ((M.map Multiset.sum).map (fun a => ({a} : Multiset (ℕ × ℕ)))).sum := by
      simp [Multiset.map_map]
    _ = (θ.parts.map (fun a => ({a} : Multiset (ℕ × ℕ)))).sum := by rw [hmap]
    _ = θ.parts := by simp

/-- Strict coarsening `π < θ` strictly decreases the number of blocks. -/
theorem card_lt_of_lt {k l : ℕ} {π θ : Bipartition k l} (h : π < θ) :
    θ.parts.card < π.parts.card :=
  lt_of_le_of_ne (Bipartition.card_le_of_refines h.le) fun hcard =>
    h.ne (eq_of_le_of_card_eq h.le hcard)

/-- The diagram basis element $d_\pi = \sum_{\pi \preceq \theta} x_\theta$ in $SP_k^l(n)$. -/
noncomputable def diagramElemSP (k l : ℕ) (π : Bipartition k l) :
    SphericalPartitionSpace k l :=
  ∑ θ ∈ Finset.univ.filter (fun θ : Bipartition k l => π ≤ θ), orbitBasisSP k l θ

theorem diagramElemSP_def (k l : ℕ) (π : Bipartition k l) :
    diagramElemSP k l π =
      ∑ θ ∈ Finset.univ.filter (fun θ : Bipartition k l => π ≤ θ), orbitBasisSP k l θ :=
  rfl

@[simp]
theorem diagramElemSP_apply (k l : ℕ) (π θ : Bipartition k l) :
    diagramElemSP k l π θ = if π ≤ θ then (1 : ℝ) else 0 := by
  rw [diagramElemSP_def k l π, Finsupp.coe_finsetSum, Finset.sum_apply]
  simp only [orbitBasisSP_apply, Finset.sum_ite_eq', Finset.mem_filter,
    Finset.mem_univ, true_and]

/-- Expresses $x_\pi$ recursively via $d_\pi$ and strictly coarser orbit elements:
$x_\pi = d_\pi - \sum_{\pi < \theta} x_\theta$. -/
theorem orbitBasisSP_eq_diagramElemSP_sub (k l : ℕ) (π : Bipartition k l) :
    orbitBasisSP k l π = diagramElemSP k l π -
      ∑ θ ∈ Finset.univ.filter (fun θ : Bipartition k l => π < θ), orbitBasisSP k l θ := by
  have hfilt : Finset.univ.filter (fun θ : Bipartition k l => π ≤ θ) =
      insert π (Finset.univ.filter (fun θ : Bipartition k l => π < θ)) := by
    ext θ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, le_iff_eq_or_lt,
      eq_comm]
  have hnot : π ∉ Finset.univ.filter (fun θ : Bipartition k l => π < θ) := by
    simp
  have hsub : diagramElemSP k l π = orbitBasisSP k l π +
      ∑ θ ∈ Finset.univ.filter (fun θ : Bipartition k l => π < θ), orbitBasisSP k l θ := by
    rw [diagramElemSP_def, hfilt, Finset.sum_insert hnot]
  exact (eq_sub_iff_add_eq.mpr hsub.symm)

/-- Linear independence of $\{d_\pi\}$ over $\mathbb{R}$, proved by inspecting a block-maximal
element in the support of a linear relation. -/
theorem linearIndependent_diagramElemSP (k l : ℕ) :
    LinearIndependent ℝ (diagramElemSP k l) := by
  classical
  refine linearIndependent_iff.mpr fun c hc => ?_
  by_contra hne0
  have hne : c.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne0
  obtain ⟨π₀, hπ₀_mem, hπ₀_max⟩ :=
    Finset.exists_max_image c.support (fun π => π.parts.card) hne
  have heval : (Finsupp.linearCombination ℝ (diagramElemSP k l) c) π₀ = 0 := by
    rw [hc]
    rfl
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    at heval
  have hterm : ∀ π ∈ c.support,
      (c π • diagramElemSP k l π) π₀ = if π = π₀ then c π₀ else 0 := by
    intro π hπ
    rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, diagramElemSP_apply]
    by_cases heq : π = π₀
    · subst heq
      simp
    · have hnotle : ¬ π ≤ π₀ := by
        intro hle
        have h1 : π.parts.card ≤ π₀.parts.card := hπ₀_max π hπ
        have h2 : π₀.parts.card ≤ π.parts.card := Bipartition.card_le_of_refines hle
        exact heq (eq_of_le_of_card_eq hle (le_antisymm h2 h1))
      simp [heq, hnotle]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
    ite_eq_left_iff.mpr (fun h => absurd hπ₀_mem h)] at heval
  exact (Finsupp.mem_support_iff.mp hπ₀_mem) heval

/-- Spanning of $\{d_\pi\}$ over `SphericalPartitionSpace k l`, proved by strong induction on
the block count `π.parts.card`. -/
theorem top_le_span_diagramElemSP (k l : ℕ) :
    ⊤ ≤ Submodule.span ℝ (Set.range (diagramElemSP k l)) := by
  classical
  have hmem_le : ∀ m : ℕ, ∀ π : Bipartition k l, π.parts.card ≤ m →
      orbitBasisSP k l π ∈ Submodule.span ℝ (Set.range (diagramElemSP k l)) := by
    intro m
    induction m with
    | zero =>
      intro π hπ
      rw [orbitBasisSP_eq_diagramElemSP_sub]
      have hempty : Finset.univ.filter (fun θ : Bipartition k l => π < θ) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro θ _ hlt
        have hlt_card := card_lt_of_lt hlt
        omega
      rw [hempty, Finset.sum_empty, sub_zero]
      exact Submodule.subset_span ⟨π, rfl⟩
    | succ m ih =>
      intro π hπ
      rw [orbitBasisSP_eq_diagramElemSP_sub]
      refine Submodule.sub_mem _ (Submodule.subset_span ⟨π, rfl⟩) ?_
      refine Submodule.sum_mem _ fun θ hθ => ?_
      have hlt : π < θ := (Finset.mem_filter.mp hθ).2
      have hlt_card : θ.parts.card < π.parts.card := card_lt_of_lt hlt
      exact ih θ (Nat.le_of_lt_succ (hlt_card.trans_le hπ))
  have hrange : Set.range (orbitBasisSP k l) ⊆
      Submodule.span ℝ (Set.range (diagramElemSP k l)) := by
    rintro _ ⟨π, rfl⟩
    exact hmem_le π.parts.card π le_rfl
  rw [← (orbitBasisSP k l).span_eq]
  exact Submodule.span_le.mpr hrange

/-- Transition matrix from the diagram elements `{d_\pi}` to the orbit basis `{x_\theta}`. -/
noncomputable def diagramToOrbitMatrix (k l : ℕ) :
    Matrix (Bipartition k l) (Bipartition k l) ℝ :=
  fun θ π => diagramElemSP k l π θ

theorem diagramToOrbitMatrix_apply (k l : ℕ) (θ π : Bipartition k l) :
    diagramToOrbitMatrix k l θ π = if π ≤ θ then 1 else 0 :=
  diagramElemSP_apply k l π θ

/-- Block triangularity of `diagramToOrbitMatrix k l` with respect to block count `parts.card`. -/
theorem blockTriangular_diagramToOrbitMatrix (k l : ℕ) :
    (diagramToOrbitMatrix k l).BlockTriangular (fun π => π.parts.card) := by
  intro θ π hlt
  rw [diagramToOrbitMatrix_apply]
  have hnotle : ¬ π ≤ θ := fun hle =>
    Nat.not_lt.mpr (Bipartition.card_le_of_refines hle) hlt
  simp [hnotle]

/-- Reindexing `diagramToOrbitMatrix k l` by any enumeration ordered from smallest to largest
number of blocks yields an upper triangular matrix. -/
theorem isUpperTriangular_diagramToOrbitMatrix_reindex {k l : ℕ}
    (e : Fin (pTotal k l) ≃ Bipartition k l)
    (he : Monotone (fun i => (e i).parts.card)) :
    ((diagramToOrbitMatrix k l).reindex e.symm e.symm).IsUpperTriangular := by
  intro i j hji
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    diagramToOrbitMatrix_apply]
  have hnotle : ¬ e j ≤ e i := by
    intro hle
    have h1 : (e j).parts.card ≤ (e i).parts.card := he hji.le
    have h2 : (e i).parts.card ≤ (e j).parts.card := Bipartition.card_le_of_refines hle
    have heq : e j = e i := eq_of_le_of_card_eq hle (le_antisymm h2 h1)
    exact hji.ne (e.injective heq)
  simp [hnotle]

/-- Every diagonal entry of the reindexed transition matrix equals `1`. -/
theorem diag_diagramToOrbitMatrix_reindex {k l : ℕ}
    (e : Fin (pTotal k l) ≃ Bipartition k l) (i : Fin (pTotal k l)) :
    ((diagramToOrbitMatrix k l).reindex e.symm e.symm) i i = 1 := by
  simp [Matrix.reindex_apply, diagramToOrbitMatrix_apply]

/-- The reindexed transition matrix is unitriangular and hence has determinant `1`. -/
theorem det_diagramToOrbitMatrix_reindex {k l : ℕ}
    (e : Fin (pTotal k l) ≃ Bipartition k l)
    (he : Monotone (fun i => (e i).parts.card)) :
    ((diagramToOrbitMatrix k l).reindex e.symm e.symm).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (isUpperTriangular_diagramToOrbitMatrix_reindex e he)]
  simp [diag_diagramToOrbitMatrix_reindex]

private theorem exists_enum_monotone {α : Type*} [Fintype α] (c : α → ℕ) :
    ∃ e : Fin (Fintype.card α) ≃ α, Monotone (fun i => c (e i)) := by
  classical
  let leRel : α → α → Bool := fun a b => decide (c a ≤ c b)
  let L : List α := (Finset.univ : Finset α).toList.mergeSort leRel
  have hperm : L.Perm (Finset.univ : Finset α).toList := List.mergeSort_perm _ _
  have hnodup : L.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hmem : ∀ x : α, x ∈ L := fun x =>
    hperm.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ x))
  have hlen : L.length = Fintype.card α := by
    rw [hperm.length_eq, Finset.length_toList]
    rfl
  let eFin : Fin L.length ≃ α :=
    { toFun := fun i => L[i]
      invFun := fun x => ⟨L.idxOf x, List.idxOf_lt_length_iff.mpr (hmem x)⟩
      left_inv := fun i => Fin.ext (hnodup.idxOf_getElem i.1 i.2)
      right_inv := fun x => List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hmem x)) }
  let e : Fin (Fintype.card α) ≃ α := (Fin.castOrderIso hlen).symm.toEquiv.trans eFin
  have hpair : L.Pairwise (fun a b => c a ≤ c b) := by
    have hp := List.pairwise_mergeSort
      (le := leRel)
      (fun a b d hab hbd => by
        simp only [leRel, decide_eq_true_eq] at hab hbd ⊢
        exact hab.trans hbd)
      (fun a b => by
        simp only [leRel, Bool.or_eq_true, decide_eq_true_eq]
        exact le_total (c a) (c b))
      (Finset.univ : Finset α).toList
    exact hp.imp fun hab => by simpa [leRel] using hab
  refine ⟨e, fun i j hij => ?_⟩
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hpair i.1 j.1 (by omega) (by omega) hlt

/-- Existence of a block-count-monotone enumeration of `Bipartition k l`. -/
theorem exists_enum_bipartition_monotone_card (k l : ℕ) :
    ∃ e : Fin (pTotal k l) ≃ Bipartition k l, Monotone (fun i => (e i).parts.card) :=
  exists_enum_monotone (fun π : Bipartition k l => π.parts.card)

/-- The diagram-to-orbit transition matrix `diagramToOrbitMatrix k l` is invertible. -/
theorem isUnit_diagramToOrbitMatrix (k l : ℕ) : IsUnit (diagramToOrbitMatrix k l) := by
  obtain ⟨e, he⟩ := exists_enum_bipartition_monotone_card k l
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet : (diagramToOrbitMatrix k l).det = 1 := by
    rw [← Matrix.det_reindex_self e.symm (diagramToOrbitMatrix k l),
      det_diagramToOrbitMatrix_reindex e he]
  rw [hdet]
  exact isUnit_one

/-- **Lemma `\ref{Homdiagbasis}`**: the diagram basis $\{d_\pi\}$ of $SP_k^l(n)$. -/
noncomputable def diagramBasisSP (k l : ℕ) :
    Basis (Bipartition k l) ℝ (SphericalPartitionSpace k l) :=
  Basis.mk (linearIndependent_diagramElemSP k l) (top_le_span_diagramElemSP k l)

@[simp]
theorem diagramBasisSP_apply (k l : ℕ) (π : Bipartition k l) :
    diagramBasisSP k l π = diagramElemSP k l π :=
  Basis.mk_apply _ _ π

/-! ### Map $\Theta_{k,n}^l$, Diagram Basis Elements $D_\pi$, and Theorem `\ref{diagbasisSn}` -/

/-- The diagram basis element $D_\pi = \sum_{\pi \preceq \theta,\, b(\theta) \le n} X_\theta$ in
$\Hom_{S_n}(S^k(\mathbb{R}^n), S^l(\mathbb{R}^n))$. -/
noncomputable def diagramElemHom (n k l : ℕ) (π : Bipartition k l) : SymEquivHom n k l :=
  ∑ θ ∈ Finset.univ.filter
      (fun θ : {θ : Bipartition k l // θ.parts.card ≤ n} => π ≤ θ.1),
    orbitBasisHom n k l θ

theorem diagramElemHom_def (n k l : ℕ) (π : Bipartition k l) :
    diagramElemHom n k l π =
      ∑ θ ∈ Finset.univ.filter
          (fun θ : {θ : Bipartition k l // θ.parts.card ≤ n} => π ≤ θ.1),
        orbitBasisHom n k l θ :=
  rfl

theorem diagramElemHom_eq_sum_subtype (n k l : ℕ) (π : Bipartition k l) :
    diagramElemHom n k l π =
      ∑ θ : {θ : Bipartition k l // π ≤ θ ∧ θ.parts.card ≤ n},
        orbitBasisHom n k l ⟨θ.1, θ.2.2⟩ := by
  rw [diagramElemHom_def]
  symm
  refine Finset.sum_bij (fun θ _ => ⟨θ.1, θ.2.2⟩) ?_ ?_ ?_ ?_
  · intro θ _
    simp [θ.2.1]
  · intro θ₁ _ θ₂ _ h
    exact Subtype.ext (congrArg (fun x : {θ : Bipartition k l // θ.parts.card ≤ n} => x.1) h)
  · intro θ hθ
    have hmem : π ≤ θ.1 := (Finset.mem_filter.mp hθ).2
    exact ⟨⟨θ.1, hmem, θ.2⟩, Finset.mem_univ _, Subtype.ext rfl⟩
  · intro _ _
    rfl

/-- Relationship $D_\pi = \Gamma_{k,n}^l(d_\pi)$ (equation `\ref{diagbasiscalcs}`). -/
theorem diagramElemHom_eq_gammaMap (n k l : ℕ) (π : Bipartition k l) :
    diagramElemHom n k l π = gammaMap n k l (diagramElemSP k l π) := by
  classical
  rw [diagramElemSP_def, map_sum, diagramElemHom_def, Finset.sum_filter, Finset.sum_filter]
  have hsub :
      (∑ θ : {θ : Bipartition k l // θ.parts.card ≤ n},
        if π ≤ θ.1 then orbitBasisHom n k l θ else 0) =
      ∑ θ : Bipartition k l,
        if h : θ.parts.card ≤ n then
          (if π ≤ θ then orbitBasisHom n k l ⟨θ, h⟩ else 0)
        else 0 := by
    rw [← Fintype.sum_subtype_add_sum_subtype
      (p := fun θ : Bipartition k l => θ.parts.card ≤ n)
      (f := fun θ : Bipartition k l =>
        if h : θ.parts.card ≤ n then
          (if π ≤ θ then orbitBasisHom n k l ⟨θ, h⟩ else 0)
        else 0)]
    have h1 : (∑ θ : {θ : Bipartition k l // θ.parts.card ≤ n},
          if π ≤ θ.1 then orbitBasisHom n k l θ else 0) =
        ∑ θ : {θ : Bipartition k l // θ.parts.card ≤ n},
          if h : θ.1.parts.card ≤ n then
            (if π ≤ θ.1 then orbitBasisHom n k l ⟨θ.1, h⟩ else 0)
          else 0 := by
      refine Finset.sum_congr rfl fun θ _ => ?_
      simp [θ.2]
    have h2 : (∑ θ : {θ : Bipartition k l // ¬ θ.parts.card ≤ n},
          if h : θ.1.parts.card ≤ n then
            (if π ≤ θ.1 then orbitBasisHom n k l ⟨θ.1, h⟩ else 0)
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun θ _ => ?_
      simp [θ.2]
    rw [h1, h2, add_zero]
  rw [hsub]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [gammaMap_orbitBasisSP]
  by_cases hle : π ≤ θ <;> by_cases hc : θ.parts.card ≤ n <;> simp [hle, hc]

/-- **Definition `\ref{mapthetakl}`**: linear map $\Theta_{k,n}^l : SP_k^l(n) \to
\Hom_{S_n}(S^k(\mathbb{R}^n), S^l(\mathbb{R}^n))$ sending $d_\pi$ to $D_\pi$. -/
noncomputable def thetaMap (n k l : ℕ) :
    SphericalPartitionSpace k l →ₗ[ℝ] SymEquivHom n k l :=
  (diagramBasisSP k l).constr ℝ (diagramElemHom n k l)

theorem thetaMap_diagramBasisSP (n k l : ℕ) (π : Bipartition k l) :
    thetaMap n k l (diagramBasisSP k l π) = diagramElemHom n k l π :=
  (diagramBasisSP k l).constr_basis ℝ (diagramElemHom n k l) π

@[simp]
theorem thetaMap_diagramElemSP (n k l : ℕ) (π : Bipartition k l) :
    thetaMap n k l (diagramElemSP k l π) = diagramElemHom n k l π := by
  rw [← diagramBasisSP_apply k l π, thetaMap_diagramBasisSP]

/-- The maps $\Theta_{k,n}^l$ and $\Gamma_{k,n}^l$ coincide on all of $SP_k^l(n)$. -/
theorem thetaMap_eq_gammaMap (n k l : ℕ) :
    thetaMap n k l = gammaMap n k l := by
  refine (diagramBasisSP k l).ext fun π => ?_
  rw [thetaMap_diagramBasisSP, diagramBasisSP_apply, diagramElemHom_eq_gammaMap]

/-- Matrix entries of $D_\pi$ in the standard symmetric power bases are `0`/`1` indicators of
`π ≤ orbitBipartition (I, J)`. -/
@[simp]
theorem toMatrix_diagramElemHom (n k l : ℕ) (π : Bipartition k l)
    (I : Sym (Fin n) l) (J : Sym (Fin n) k) :
    LinearMap.toMatrix (symStdBasis n k) (symStdBasis n l)
        (diagramElemHom n k l π).toLinearMap I J =
      if π ≤ orbitBipartition (I, J) then (1 : ℝ) else 0 := by
  rw [diagramElemHom_def, intertwiningMap_finset_sum_toLinearMap, map_sum, Matrix.sum_apply]
  have hterm : ∀ θ : {θ : Bipartition k l // θ.parts.card ≤ n},
      LinearMap.toMatrix (symStdBasis n k) (symStdBasis n l)
          (orbitBasisHom n k l θ).toLinearMap I J =
        if θ = ⟨orbitBipartition (I, J), card_orbitBipartition_le (I, J)⟩ then 1 else 0 := by
    intro θ
    rw [toMatrix_orbitBasisHom]
    simp [Subtype.ext_iff, eq_comm]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem toMatrix_diagramElemHom_of_le (n k l : ℕ) {π : Bipartition k l}
    {I : Sym (Fin n) l} {J : Sym (Fin n) k} (h : π ≤ orbitBipartition (I, J)) :
    LinearMap.toMatrix (symStdBasis n k) (symStdBasis n l)
        (diagramElemHom n k l π).toLinearMap I J = 1 := by
  simp [h]

theorem toMatrix_diagramElemHom_of_not_le (n k l : ℕ) {π : Bipartition k l}
    {I : Sym (Fin n) l} {J : Sym (Fin n) k} (h : ¬ π ≤ orbitBipartition (I, J)) :
    LinearMap.toMatrix (symStdBasis n k) (symStdBasis n l)
        (diagramElemHom n k l π).toLinearMap I J = 0 := by
  simp [h]

/-- Restricted transition matrix from $\{D_\pi\}_{\pi \text{ has }\le n\text{ blocks}}$ to
$\{X_\theta\}_{\theta \text{ has }\le n\text{ blocks}}$. -/
noncomputable def diagramToOrbitMatrixBounded (n k l : ℕ) :
    Matrix {π : Bipartition k l // π.parts.card ≤ n}
      {π : Bipartition k l // π.parts.card ≤ n} ℝ :=
  fun θ π => if π.1 ≤ θ.1 then 1 else 0

theorem diagramToOrbitMatrixBounded_apply (n k l : ℕ)
    (θ π : {π : Bipartition k l // π.parts.card ≤ n}) :
    diagramToOrbitMatrixBounded n k l θ π = if π.1 ≤ θ.1 then 1 else 0 :=
  rfl

theorem blockTriangular_diagramToOrbitMatrixBounded (n k l : ℕ) :
    (diagramToOrbitMatrixBounded n k l).BlockTriangular (fun π => π.1.parts.card) := by
  intro θ π hlt
  rw [diagramToOrbitMatrixBounded_apply]
  have hnotle : ¬ π.1 ≤ θ.1 := fun hle =>
    Nat.not_lt.mpr (Bipartition.card_le_of_refines hle) hlt
  simp [hnotle]

theorem isUpperTriangular_diagramToOrbitMatrixBounded_reindex {n k l : ℕ}
    (e : Fin (pBounded n k l) ≃ {π : Bipartition k l // π.parts.card ≤ n})
    (he : Monotone (fun i => (e i).1.parts.card)) :
    ((diagramToOrbitMatrixBounded n k l).reindex e.symm e.symm).IsUpperTriangular := by
  intro i j hji
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    diagramToOrbitMatrixBounded_apply]
  have hnotle : ¬ (e j).1 ≤ (e i).1 := by
    intro hle
    have h1 : (e j).1.parts.card ≤ (e i).1.parts.card := he hji.le
    have h2 : (e i).1.parts.card ≤ (e j).1.parts.card := Bipartition.card_le_of_refines hle
    have heq : (e j).1 = (e i).1 := eq_of_le_of_card_eq hle (le_antisymm h2 h1)
    exact hji.ne (e.injective (Subtype.ext heq))
  simp [hnotle]

theorem det_diagramToOrbitMatrixBounded_reindex {n k l : ℕ}
    (e : Fin (pBounded n k l) ≃ {π : Bipartition k l // π.parts.card ≤ n})
    (he : Monotone (fun i => (e i).1.parts.card)) :
    ((diagramToOrbitMatrixBounded n k l).reindex e.symm e.symm).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular
    (isUpperTriangular_diagramToOrbitMatrixBounded_reindex e he)]
  simp [Matrix.reindex_apply, diagramToOrbitMatrixBounded_apply]

theorem exists_enum_bounded_monotone_card (n k l : ℕ) :
    ∃ e : Fin (pBounded n k l) ≃ {π : Bipartition k l // π.parts.card ≤ n},
      Monotone (fun i => (e i).1.parts.card) :=
  exists_enum_monotone (fun π : {π : Bipartition k l // π.parts.card ≤ n} => π.1.parts.card)

theorem det_diagramToOrbitMatrixBounded (n k l : ℕ) :
    (diagramToOrbitMatrixBounded n k l).det = 1 := by
  obtain ⟨e, he⟩ := exists_enum_bounded_monotone_card n k l
  rw [← Matrix.det_reindex_self e.symm (diagramToOrbitMatrixBounded n k l),
    det_diagramToOrbitMatrixBounded_reindex e he]

theorem isUnit_diagramToOrbitMatrixBounded (n k l : ℕ) :
    IsUnit (diagramToOrbitMatrixBounded n k l) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_diagramToOrbitMatrixBounded]
  exact isUnit_one

/-- Linear automorphism of `SymEquivHom n k l` mapping each orbit basis element $X_\pi$ to the
diagram basis element $D_\pi$. -/
noncomputable def diagramChangeEquiv (n k l : ℕ) :
    SymEquivHom n k l ≃ₗ[ℝ] SymEquivHom n k l :=
  Matrix.toLinOfInv (orbitBasisHom n k l) (orbitBasisHom n k l)
    (Matrix.mul_nonsing_inv (diagramToOrbitMatrixBounded n k l)
      (det_diagramToOrbitMatrixBounded n k l ▸ isUnit_one))
    (Matrix.nonsing_inv_mul (diagramToOrbitMatrixBounded n k l)
      (det_diagramToOrbitMatrixBounded n k l ▸ isUnit_one))

/-- **Theorem `\ref{diagbasisSn}`**: the diagram basis $\{D_\pi\}$ of
$\Hom_{S_n}(S^k(\mathbb{R}^n), S^l(\mathbb{R}^n))$ indexed by `(k, l)`-bipartitions with at
most `n` blocks, obtained via the unitriangular change of basis from `orbitBasisHom n k l`. -/
noncomputable def diagramBasisHom (n k l : ℕ) :
    Basis {π : Bipartition k l // π.parts.card ≤ n} ℝ (SymEquivHom n k l) :=
  (orbitBasisHom n k l).map (diagramChangeEquiv n k l)

@[simp]
theorem diagramBasisHom_apply (n k l : ℕ)
    (π : {π : Bipartition k l // π.parts.card ≤ n}) :
    diagramBasisHom n k l π = diagramElemHom n k l π.1 := by
  rw [diagramBasisHom, Basis.map_apply]
  change Matrix.toLin (orbitBasisHom n k l) (orbitBasisHom n k l)
      (diagramToOrbitMatrixBounded n k l) (orbitBasisHom n k l π) = diagramElemHom n k l π.1
  rw [Matrix.toLin_self, diagramElemHom_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [diagramToOrbitMatrixBounded_apply]
  by_cases h : π.1 ≤ θ.1 <;> simp [h]

theorem diagramBasisHom_eq_sum_orbitBasis (n k l : ℕ)
    (π : {π : Bipartition k l // π.parts.card ≤ n}) :
    diagramBasisHom n k l π =
      ∑ θ ∈ Finset.univ.filter
          (fun θ : {θ : Bipartition k l // θ.parts.card ≤ n} => π.1 ≤ θ.1),
        orbitBasisHom n k l θ := by
  rw [diagramBasisHom_apply, diagramElemHom_def]

theorem toMatrix_diagramBasisHom (n k l : ℕ)
    (π : {π : Bipartition k l // π.parts.card ≤ n})
    (I : Sym (Fin n) l) (J : Sym (Fin n) k) :
    LinearMap.toMatrix (symStdBasis n k) (symStdBasis n l)
        (diagramBasisHom n k l π).toLinearMap I J =
      if π.1 ≤ orbitBipartition (I, J) then (1 : ℝ) else 0 := by
  rw [diagramBasisHom_apply, toMatrix_diagramElemHom]

theorem toMatrix_diagramBasisHom_of_le (n k l : ℕ)
    {π : {π : Bipartition k l // π.parts.card ≤ n}}
    {I : Sym (Fin n) l} {J : Sym (Fin n) k} (h : π.1 ≤ orbitBipartition (I, J)) :
    LinearMap.toMatrix (symStdBasis n k) (symStdBasis n l)
        (diagramBasisHom n k l π).toLinearMap I J = 1 := by
  simp [h]

theorem toMatrix_diagramBasisHom_of_not_le (n k l : ℕ)
    {π : {π : Bipartition k l // π.parts.card ≤ n}}
    {I : Sym (Fin n) l} {J : Sym (Fin n) k} (h : ¬ π.1 ≤ orbitBipartition (I, J)) :
    LinearMap.toMatrix (symStdBasis n k) (symStdBasis n l)
        (diagramBasisHom n k l π).toLinearMap I J = 0 := by
  simp [h]

theorem diagramBasisHom_eq_sum_matrixUnits (n k l : ℕ)
    (π : {π : Bipartition k l // π.parts.card ≤ n}) :
    (diagramBasisHom n k l π).toLinearMap =
      ∑ p ∈ Finset.univ.filter
          (fun p : Sym (Fin n) l × Sym (Fin n) k => π.1 ≤ orbitBipartition p),
        symHomMatrixUnitBasis n k l p := by
  apply (LinearMap.toMatrix (symStdBasis n k) (symStdBasis n l)).injective
  ext I J
  simp only [map_sum, toMatrix_diagramBasisHom, toMatrix_symHomMatrixUnitBasis,
    Matrix.sum_apply, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]

/-- **Theorem `\ref{diagbasisSn}` (surjectivity)**: the map $\Theta_{k,n}^l$ is surjective. -/
theorem surjective_thetaMap (n k l : ℕ) :
    Function.Surjective (thetaMap n k l) := by
  rw [thetaMap_eq_gammaMap]
  exact surjective_gammaMap n k l

/-- **Section 5 Corollary**: every equivariant linear map `f : SymEquivHom n k l` expands
uniquely as a linear combination of the diagram basis elements `{D_\pi}`. -/
theorem symEquivHom_eq_sum_diagramBasis (n k l : ℕ) (f : SymEquivHom n k l) :
    ∃! c : {π : Bipartition k l // π.parts.card ≤ n} → ℝ,
      f = ∑ π : {π : Bipartition k l // π.parts.card ≤ n}, c π • diagramBasisHom n k l π := by
  refine ⟨fun π => (diagramBasisHom n k l).repr f π,
    ((diagramBasisHom n k l).sum_repr f).symm, fun c hc => ?_⟩
  funext π
  rw [hc, map_sum, Finsupp.finsetSum_apply]
  simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Basis.repr_self,
    Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

/-! ### Direct Spider-Fusion Construction and Repaired Proposition `\ref{diagbasisdirect}` -/

private theorem sum_fst_of_ofFn_diag {k l t : ℕ} {π : Bipartition k l}
    {f : Fin t → ℕ × ℕ} (hf : (List.ofFn f : Multiset (ℕ × ℕ)) = π.parts) :
    ∑ i : Fin t, (f i).1 = k := by
  have h := π.sum_fst
  rwa [← hf, Multiset.map_coe, List.map_ofFn, Multiset.sum_coe, List.sum_ofFn] at h

private theorem sum_snd_of_ofFn_diag {k l t : ℕ} {π : Bipartition k l}
    {f : Fin t → ℕ × ℕ} (hf : (List.ofFn f : Multiset (ℕ × ℕ)) = π.parts) :
    ∑ i : Fin t, (f i).2 = l := by
  have h := π.sum_snd
  rwa [← hf, Multiset.map_coe, List.map_ofFn, Multiset.sum_coe, List.sum_ofFn] at h

/-- Propagates arbitrary (possibly non-injective) spider labels `v : Fin t → Fin n` along the
block sizes `f : Fin t → ℕ × ℕ` of a `(k, l)`-bipartition `π`, fusing equal labels into a pair
`(I, J) : Sym (Fin n) l × Sym (Fin n) k` (Steps 2–3 of the paper's orange-box procedure). -/
def propagateDiagramPair {n k l t : ℕ} {π : Bipartition k l}
    (f : Fin t → ℕ × ℕ) (hf : (List.ofFn f : Multiset (ℕ × ℕ)) = π.parts)
    (v : Fin t → Fin n) : Sym (Fin n) l × Sym (Fin n) k :=
  (⟨(Finset.univ : Finset (Fin t)).val.bind fun i => Multiset.replicate (f i).2 (v i), by
    simp only [Multiset.card_bind, Function.comp_def, Multiset.card_replicate]
    exact sum_snd_of_ofFn_diag hf⟩,
   ⟨(Finset.univ : Finset (Fin t)).val.bind fun i => Multiset.replicate (f i).1 (v i), by
    simp only [Multiset.card_bind, Function.comp_def, Multiset.card_replicate]
    exact sum_fst_of_ofFn_diag hf⟩)

@[simp]
theorem count_fst_propagateDiagramPair {n k l t : ℕ} {π : Bipartition k l}
    (f : Fin t → ℕ × ℕ) (hf : (List.ofFn f : Multiset (ℕ × ℕ)) = π.parts)
    (v : Fin t → Fin n) (c : Fin n) :
    Multiset.count c ((propagateDiagramPair f hf v).1 : Multiset (Fin n)) =
      ∑ i ∈ Finset.univ.filter (fun i => v i = c), (f i).2 := by
  simp only [propagateDiagramPair, Sym.coe_mk, Multiset.count_bind, Multiset.count_replicate]
  change (∑ i : Fin t, if v i = c then (f i).2 else 0) = _
  rw [Finset.sum_filter]

@[simp]
theorem count_snd_propagateDiagramPair {n k l t : ℕ} {π : Bipartition k l}
    (f : Fin t → ℕ × ℕ) (hf : (List.ofFn f : Multiset (ℕ × ℕ)) = π.parts)
    (v : Fin t → Fin n) (c : Fin n) :
    Multiset.count c ((propagateDiagramPair f hf v).2 : Multiset (Fin n)) =
      ∑ i ∈ Finset.univ.filter (fun i => v i = c), (f i).1 := by
  simp only [propagateDiagramPair, Sym.coe_mk, Multiset.count_bind, Multiset.count_replicate]
  change (∑ i : Fin t, if v i = c then (f i).1 else 0) = _
  rw [Finset.sum_filter]

theorem count_fst_propagateDiagramPair_apply {n k l t : ℕ} {π : Bipartition k l}
    (f : Fin t → ℕ × ℕ) (hf : (List.ofFn f : Multiset (ℕ × ℕ)) = π.parts)
    (v : Fin t → Fin n) (i : Fin t) :
    Multiset.count (v i) (propagateDiagramPair f hf v).1.1 =
      ∑ j ∈ Finset.univ.filter (fun j => v j = v i), (f j).2 :=
  count_fst_propagateDiagramPair f hf v (v i)

theorem count_snd_propagateDiagramPair_apply {n k l t : ℕ} {π : Bipartition k l}
    (f : Fin t → ℕ × ℕ) (hf : (List.ofFn f : Multiset (ℕ × ℕ)) = π.parts)
    (v : Fin t → Fin n) (i : Fin t) :
    Multiset.count (v i) (propagateDiagramPair f hf v).2.1 =
      ∑ j ∈ Finset.univ.filter (fun j => v j = v i), (f j).1 :=
  count_snd_propagateDiagramPair f hf v (v i)

/-- The orbit bipartition of `propagateDiagramPair f hf v` equals `Bipartition.fuseBipartition π
f hf v`. -/
theorem orbitBipartition_propagateDiagramPair {n k l t : ℕ} {π : Bipartition k l}
    (f : Fin t → ℕ × ℕ) (hf : (List.ofFn f : Multiset (ℕ × ℕ)) = π.parts)
    (v : Fin t → Fin n) :
    orbitBipartition (propagateDiagramPair f hf v) =
      Bipartition.fuseBipartition π f hf v := by
  let I := (propagateDiagramPair f hf v).1
  let J := (propagateDiagramPair f hf v).2
  have hprof : ∀ c : Fin n,
      fullProfile I J c = (Finset.univ.filter (fun i => v i = c)).sum f := by
    intro c
    ext1
    · change Multiset.count c ((propagateDiagramPair f hf v).2 : Multiset (Fin n)) =
        ((Finset.univ.filter (fun i => v i = c)).sum f).1
      rw [Prod.fst_sum, count_snd_propagateDiagramPair f hf v c]
    · change Multiset.count c ((propagateDiagramPair f hf v).1 : Multiset (Fin n)) =
        ((Finset.univ.filter (fun i => v i = c)).sum f).2
      rw [Prod.snd_sum, count_fst_propagateDiagramPair f hf v c]
  have hact : activeColors I J = Finset.univ.image v := by
    ext c
    rw [mem_activeColors_iff, hprof c, Finset.mem_image]
    constructor
    · intro h
      by_contra hnot
      have hempty : Finset.univ.filter (fun i => v i = c) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i _ hi
        exact hnot ⟨i, Finset.mem_univ i, hi⟩
      rw [hempty, Finset.sum_empty] at h
      exact h rfl
    · rintro ⟨i, _, rfl⟩ h0
      have hmem : f i ∈ π.parts := by
        rw [← hf]
        exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)
      have hi_mem : i ∈ Finset.univ.filter (fun j => v j = v i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
      have h1 : (f i).1 ≤ ((Finset.univ.filter (fun j => v j = v i)).sum f).1 := by
        simpa [Prod.fst_sum] using
          Finset.single_le_sum (f := fun j => (f j).1) (fun _ _ => Nat.zero_le _) hi_mem
      have h2 : (f i).2 ≤ ((Finset.univ.filter (fun j => v j = v i)).sum f).2 := by
        simpa [Prod.snd_sum] using
          Finset.single_le_sum (f := fun j => (f j).2) (fun _ _ => Nat.zero_le _) hi_mem
      have h01 : ((Finset.univ.filter (fun j => v j = v i)).sum f).1 = 0 := congrArg Prod.fst h0
      have h02 : ((Finset.univ.filter (fun j => v j = v i)).sum f).2 = 0 := congrArg Prod.snd h0
      exact π.parts_ne_zero hmem
        (Prod.ext (Nat.eq_zero_of_le_zero (h01 ▸ h1)) (Nat.eq_zero_of_le_zero (h02 ▸ h2)))
  ext1
  change (activeColors I J).val.map (fullProfile I J) =
    (Finset.univ.image v).val.map fun c => (Finset.univ.filter (fun i => v i = c)).sum f
  rw [hact]
  refine Multiset.map_congr rfl fun c _ => hprof c

theorem le_orbitBipartition_propagateDiagramPair {n k l t : ℕ} {π : Bipartition k l}
    (f : Fin t → ℕ × ℕ) (hf : (List.ofFn f : Multiset (ℕ × ℕ)) = π.parts)
    (v : Fin t → Fin n) :
    π ≤ orbitBipartition (propagateDiagramPair f hf v) := by
  rw [orbitBipartition_propagateDiagramPair]
  exact Bipartition.le_fuseBipartition π f hf v

theorem propagateDiagramPair_smul {n k l t : ℕ} {π : Bipartition k l}
    (f : Fin t → ℕ × ℕ) (hf : (List.ofFn f : Multiset (ℕ × ℕ)) = π.parts)
    (σ : Equiv.Perm (Fin n)) (v : Fin t → Fin n) :
    σ • propagateDiagramPair f hf v = propagateDiagramPair f hf (σ ∘ v) := by
  ext1
  · apply Sym.coe_injective
    rw [Prod.smul_fst, sym_smul_eq_map, Sym.coe_map]
    simp [propagateDiagramPair, Multiset.map_bind]
  · apply Sym.coe_injective
    rw [Prod.smul_snd, sym_smul_eq_map, Sym.coe_map]
    simp [propagateDiagramPair, Multiset.map_bind]

/-- A pair `(I, J) : Sym (Fin n) l × Sym (Fin n) k` lies in the range of `propagateDiagramPair f
hf` if and only if `π ≤ orbitBipartition (I, J)`. -/
theorem mem_range_propagateDiagramPair_iff {n k l t : ℕ} {π : Bipartition k l}
    (f : Fin t → ℕ × ℕ) (hf : (List.ofFn f : Multiset (ℕ × ℕ)) = π.parts)
    (p : Sym (Fin n) l × Sym (Fin n) k) :
    p ∈ Set.range (propagateDiagramPair f hf) ↔ π ≤ orbitBipartition p := by
  constructor
  · rintro ⟨v, rfl⟩
    exact le_orbitBipartition_propagateDiagramPair f hf v
  · intro hle
    rcases p with ⟨I, J⟩
    rcases (Bipartition.le_iff_refines π (orbitBipartition (I, J))).mp hle with
      ⟨M, _, hMsum, hMmap⟩
    let Lc : List (Fin n) := (activeColors I J).toList
    have hLc_nodup : Lc.Nodup := Finset.nodup_toList _
    have hLc_coe : (Lc : Multiset (Fin n)) = (activeColors I J).val := by
      simp [Lc]
    have hMmap' :
        M.map Multiset.sum = ((Lc.map (fullProfile I J) : List (ℕ × ℕ)) : Multiset _) := by
      rw [hMmap]
      change (activeColors I J).val.map (fullProfile I J) = _
      rw [← hLc_coe, Multiset.map_coe]
    obtain ⟨K, hKlen, hKsum, hKget⟩ :=
      multiset_map_list_split' Multiset.sum M (Lc.map (fullProfile I J)) hMmap'
    have hsum_univ :
        (Finset.univ : Finset (Fin t)).val.map f = (K : Multiset (Multiset (ℕ × ℕ))).sum := by
      rw [finset_univ_val_map_eq_ofFn_diag, hf, ← hMsum, ← hKsum]
    obtain ⟨A, hAlen, hAsum, hAget⟩ := multiset_map_listSum_split' f _ K hsum_univ
    have hAlen' : A.length = Lc.length := by
      rw [hAlen, hKlen, List.length_map]
    have hex : ∀ i : Fin t, ∃ r : Fin Lc.length, i ∈ A[r.1]'(by omega) := by
      intro i
      have hsum_A_mem : ∀ (S : Finset (Fin A.length)) (g : Fin A.length → Multiset (Fin t)),
          i ∈ ∑ s ∈ S, g s → ∃ s ∈ S, i ∈ g s := by
        intro S g hiS
        classical
        induction S using Finset.induction_on with
        | empty => simp at hiS
        | insert a S ha ih =>
          rw [Finset.sum_insert ha, Multiset.mem_add] at hiS
          rcases hiS with hia | hiS'
          · exact ⟨a, Finset.mem_insert_self a S, hia⟩
          · obtain ⟨s, hs, his⟩ := ih hiS'
            exact ⟨s, Finset.mem_insert_of_mem hs, his⟩
      have hsum_A0 : (A : Multiset (Multiset (Fin t))).sum = ∑ s : Fin A.length, A[s] := by
        have hof : List.ofFn (fun s : Fin A.length => A[s]) = A := List.ofFn_getElem
        conv_lhs => rw [← hof, ← finset_univ_val_map_eq_ofFn_diag]
        rfl
      have hi : i ∈ ∑ s : Fin A.length, A[s] := by
        rw [← hsum_A0, hAsum]
        exact Finset.mem_val.mpr (Finset.mem_univ i)
      obtain ⟨s, _, his⟩ := hsum_A_mem Finset.univ (fun s => A[s]) hi
      exact ⟨⟨s.1, by omega⟩, his⟩
    let rOf : Fin t → Fin Lc.length := fun i => Classical.choose (hex i)
    have hrOf_spec : ∀ i : Fin t, i ∈ A[(rOf i).1]'(by omega) := fun i =>
      Classical.choose_spec (hex i)
    have hsum_A : (A : Multiset (Multiset (Fin t))).sum = ∑ s : Fin A.length, A[s] := by
      have hof : List.ofFn (fun s : Fin A.length => A[s]) = A := List.ofFn_getElem
      conv_lhs => rw [← hof, ← finset_univ_val_map_eq_ofFn_diag]
      rfl
    have hrOf_unique : ∀ (i : Fin t) (r : Fin Lc.length),
        i ∈ A[r.1]'(by omega) → r = rOf i := by
      intro i r hir
      by_contra hne_r
      have hcnt1 : 1 ≤ Multiset.count i (A[r.1]'(by omega)) := Multiset.count_pos.mpr hir
      have hcnt2 : 1 ≤ Multiset.count i (A[(rOf i).1]'(by omega)) :=
        Multiset.count_pos.mpr (hrOf_spec i)
      let r1 : Fin A.length := ⟨r.1, by omega⟩
      let r2 : Fin A.length := ⟨(rOf i).1, by omega⟩
      have h1' : Multiset.count i A[r1] = Multiset.count i (A[r.1]'(by omega)) := rfl
      have h2' : Multiset.count i A[r2] = Multiset.count i (A[(rOf i).1]'(by omega)) := rfl
      have hne12 : r2 ≠ r1 := fun h => hne_r (Fin.ext (congrArg Fin.val h).symm)
      have hmem2 : r2 ∈ Finset.univ.erase r1 := Finset.mem_erase.mpr ⟨hne12, Finset.mem_univ r2⟩
      have hle_sum : Multiset.count i A[r1] + Multiset.count i A[r2] ≤
          ∑ s : Fin A.length, Multiset.count i A[s] := by
        rw [← Finset.add_sum_erase _ (fun s : Fin A.length => Multiset.count i A[s])
          (Finset.mem_univ r1)]
        have hsingle : Multiset.count i A[r2] ≤
            ∑ s ∈ Finset.univ.erase r1, Multiset.count i A[s] :=
          Finset.single_le_sum (f := fun s : Fin A.length => Multiset.count i A[s])
            (fun _ _ => Nat.zero_le _) hmem2
        omega
      have hcnt_i : (∑ s : Fin A.length, Multiset.count i A[s]) = 1 := by
        have hc : ∀ (S : Finset (Fin A.length)) (g : Fin A.length → Multiset (Fin t)),
            Multiset.count i (∑ s ∈ S, g s) = ∑ s ∈ S, Multiset.count i (g s) := by
          intro S g
          classical
          induction S using Finset.induction_on with
          | empty => simp
          | insert a S ha ih => simp [ha, ih, Multiset.count_add]
        rw [← hc, ← hsum_A, hAsum]
        exact Multiset.count_eq_one_of_mem (Finset.univ : Finset (Fin t)).nodup
          (Finset.mem_univ i)
      omega
    let v : Fin t → Fin n := fun i => Lc[(rOf i).1]
    have hv_filter : ∀ r : Fin Lc.length,
        (Finset.univ.filter (fun i => v i = Lc[r.1])).val = A[r.1]'(by omega) := by
      intro r
      have hiff : ∀ i : Fin t, v i = Lc[r.1] ↔ i ∈ A[r.1]'(by omega) := by
        intro i
        constructor
        · intro hv
          have hinj : (rOf i).1 = r.1 :=
            (List.Nodup.getElem_inj_iff hLc_nodup).mp hv
          simpa [hinj] using hrOf_spec i
        · intro hir
          have heq := hrOf_unique i r hir
          simp [v, heq]
      ext i
      by_cases hi : i ∈ A[r.1]'(by omega)
      · have hvi : v i = Lc[r.1] := (hiff i).mpr hi
        have h1 : Multiset.count i (Finset.univ.filter (fun j => v j = Lc[r.1])).val = 1 :=
          Multiset.count_eq_one_of_mem
            ((Finset.univ : Finset (Fin t)).filter (fun j => v j = Lc[r.1])).nodup
            (Finset.mem_val.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩))
        have hnodup_A : (A[r.1]'(by omega)).Nodup := by
          have hsub : A[r.1]'(by omega) ≤ (Finset.univ : Finset (Fin t)).val := by
            rw [← hAsum]
            exact Multiset.le_sum_of_mem (Multiset.mem_coe.mpr (List.getElem_mem (by omega)))
          exact Multiset.nodup_of_le hsub (Finset.univ : Finset (Fin t)).nodup
        have h2 : Multiset.count i (A[r.1]'(by omega)) = 1 :=
          Multiset.count_eq_one_of_mem hnodup_A hi
        omega
      · have hvi : v i ≠ Lc[r.1] := fun hv => hi ((hiff i).mp hv)
        have h1 : Multiset.count i (Finset.univ.filter (fun j => v j = Lc[r.1])).val = 0 :=
          Multiset.count_eq_zero_of_notMem fun hm =>
            hvi (Finset.mem_filter.mp (Finset.mem_val.mp hm)).2
        have h2 : Multiset.count i (A[r.1]'(by omega)) = 0 :=
          Multiset.count_eq_zero_of_notMem hi
        omega
    refine ⟨v, ?_⟩
    have hprof_eq : ∀ c : Fin n,
        (∑ i ∈ Finset.univ.filter (fun i => v i = c), f i) = fullProfile I J c := by
      intro c
      by_cases hc : c ∈ activeColors I J
      · have hcL : c ∈ Lc := Finset.mem_toList.mpr hc
        obtain ⟨r, hr, hrc⟩ := List.mem_iff_getElem.mp hcL
        let r' : Fin Lc.length := ⟨r, hr⟩
        have hfilt_r : (Finset.univ.filter (fun i => v i = c)).val = A[r'.1]'(by omega) := by
          rw [← hrc]
          exact hv_filter r'
        have hsum_f : (Finset.univ.filter (fun i => v i = c)).sum f =
            ((A[r'.1]'(by omega)).map f).sum := by
          change ((Finset.univ.filter (fun i => v i = c)).val.map f).sum = _
          rw [hfilt_r]
        rw [hsum_f, hAget r'.1 (by omega) (by omega), hKget r'.1 (by omega) (by simp [r', hr])]
        simp [r', hrc]
      · have hempty : Finset.univ.filter (fun i => v i = c) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro i _ hvic
          have hcL : c ∈ Lc := hvic ▸ List.getElem_mem (rOf i).2
          exact hc (Finset.mem_toList.mp hcL)
        rw [hempty, Finset.sum_empty]
        have h0 := (mem_activeColors_iff I J c).not.mp hc
        push Not at h0
        exact h0.symm
    ext1
    · apply Sym.coe_injective
      ext c
      rw [count_fst_propagateDiagramPair f hf v c]
      have h2 := congrArg Prod.snd (hprof_eq c)
      rw [Prod.snd_sum] at h2
      exact h2
    · apply Sym.coe_injective
      ext c
      rw [count_snd_propagateDiagramPair f hf v c]
      have h1 := congrArg Prod.fst (hprof_eq c)
      rw [Prod.fst_sum] at h1
      exact h1

private theorem tupleDiagramHom_linearMap_eq {n k l t : ℕ}
    (π : {π : Bipartition k l // π.parts.card ≤ n})
    (f : Fin t → ℕ × ℕ) (hf : (List.ofFn f : Multiset (ℕ × ℕ)) = π.1.parts) :
    (∑ p ∈ Finset.univ.image (propagateDiagramPair f hf),
        symHomMatrixUnitBasis n k l p) =
      (diagramBasisHom n k l π).toLinearMap := by
  classical
  have himg : Finset.univ.image (propagateDiagramPair f hf) =
      Finset.univ.filter (fun p : Sym (Fin n) l × Sym (Fin n) k =>
        π.1 ≤ orbitBipartition p) := by
    ext p
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    exact mem_range_propagateDiagramPair_iff f hf p
  rw [himg, ← diagramBasisHom_eq_sum_matrixUnits]

/-- **Repaired Proposition `\ref{diagbasisdirect}` / Orange Box**: direct spider-fusion
construction of the diagram basis element $D_\pi$, summing matrix units over the deduplicated
image of `propagateDiagramPair`. -/
noncomputable def tupleDiagramHom {n k l t : ℕ}
    (π : {π : Bipartition k l // π.parts.card ≤ n})
    (f : Fin t → ℕ × ℕ) (hf : (List.ofFn f : Multiset (ℕ × ℕ)) = π.1.parts) :
    SymEquivHom n k l where
  toLinearMap := ∑ p ∈ Finset.univ.image (propagateDiagramPair f hf),
    symHomMatrixUnitBasis n k l p
  isIntertwining' σ := by
    rw [tupleDiagramHom_linearMap_eq π f hf]
    exact (diagramBasisHom n k l π).isIntertwining' σ

@[simp]
theorem tupleDiagramHom_toLinearMap {n k l t : ℕ}
    (π : {π : Bipartition k l // π.parts.card ≤ n})
    (f : Fin t → ℕ × ℕ) (hf : (List.ofFn f : Multiset (ℕ × ℕ)) = π.1.parts) :
    (tupleDiagramHom π f hf).toLinearMap =
      ∑ p ∈ Finset.univ.image (propagateDiagramPair f hf),
        symHomMatrixUnitBasis n k l p := rfl

/-- The deduplicated spider-fusion construction `tupleDiagramHom` equals `diagramBasisHom n k l
π`. -/
theorem tupleDiagramHom_eq_diagramBasisHom {n k l t : ℕ}
    (π : {π : Bipartition k l // π.parts.card ≤ n})
    (f : Fin t → ℕ × ℕ) (hf : (List.ofFn f : Multiset (ℕ × ℕ)) = π.1.parts) :
    tupleDiagramHom π f hf = diagramBasisHom n k l π :=
  Representation.IntertwiningMap.ext (tupleDiagramHom_linearMap_eq π f hf)

/-- Literal un-deduplicated sum of matrix units over all tuples `v : Fin t → Fin n`
(allowing repetitions), modeling the literal wording of the paper's orange-box procedure. -/
noncomputable def rawTupleDiagramHom {n k l t : ℕ}
    (π : {π : Bipartition k l // π.parts.card ≤ n})
    (f : Fin t → ℕ × ℕ) (hf : (List.ofFn f : Multiset (ℕ × ℕ)) = π.1.parts) :
    SymEquivHom n k l where
  toLinearMap := ∑ v : Fin t → Fin n,
    symHomMatrixUnitBasis n k l (propagateDiagramPair f hf v)
  isIntertwining' σ := by
    let T : Sym[ℝ]^k(Fin n → ℝ) →ₗ[ℝ] Sym[ℝ]^l(Fin n → ℝ) :=
      ∑ v : Fin t → Fin n, symHomMatrixUnitBasis n k l (propagateDiagramPair f hf v)
    have hlin : ∀ g : Equiv.Perm (Fin n),
        Representation.linHom (symPermRep n k) (symPermRep n l) g T = T := by
      intro g
      simp only [T, map_sum, linHom_symHomMatrixUnitBasis, propagateDiagramPair_smul]
      let e : (Fin t → Fin n) ≃ (Fin t → Fin n) :=
        { toFun := fun v => g ∘ v
          invFun := fun v => g.symm ∘ v
          left_inv := fun v => by ext i; simp
          right_inv := fun v => by ext i; simp }
      exact Fintype.sum_equiv e _ _ fun _ => rfl
    have hinter : (symPermRep n k).IsIntertwiningMap (symPermRep n l) T :=
      (Representation.mem_linHom_invariants_iff_isIntertwining T).mp hlin
    exact LinearMap.ext fun v =>
      (Representation.isIntertwiningMap_iff (symPermRep n k) (symPermRep n l) T).mp hinter σ v

@[simp]
theorem rawTupleDiagramHom_toLinearMap {n k l t : ℕ}
    (π : {π : Bipartition k l // π.parts.card ≤ n})
    (f : Fin t → ℕ × ℕ) (hf : (List.ofFn f : Multiset (ℕ × ℕ)) = π.1.parts) :
    (rawTupleDiagramHom π f hf).toLinearMap =
      ∑ v : Fin t → Fin n,
        symHomMatrixUnitBasis n k l (propagateDiagramPair f hf v) := rfl

/-- Each `(I, J)` matrix entry of `rawTupleDiagramHom π f hf` counts the cardinality of the
fiber `{v : Fin t → Fin n // propagateDiagramPair f hf v = (I, J)}`. -/
theorem toMatrix_rawTupleDiagramHom_eq_fiber_card {n k l t : ℕ}
    (π : {π : Bipartition k l // π.parts.card ≤ n})
    (f : Fin t → ℕ × ℕ) (hf : (List.ofFn f : Multiset (ℕ × ℕ)) = π.1.parts)
    (I : Sym (Fin n) l) (J : Sym (Fin n) k) :
    LinearMap.toMatrix (symStdBasis n k) (symStdBasis n l)
        (rawTupleDiagramHom π f hf).toLinearMap I J =
      (Fintype.card {v : Fin t → Fin n // propagateDiagramPair f hf v = (I, J)} : ℝ) := by
  classical
  simp only [rawTupleDiagramHom_toLinearMap, map_sum, Matrix.sum_apply,
    toMatrix_symHomMatrixUnitBasis]
  rw [Fintype.card_subtype]
  have hsum :
      (∑ v : Fin t → Fin n, if propagateDiagramPair f hf v = (I, J) then (1 : ℝ) else 0) =
      ∑ v ∈ Finset.univ.filter
          (fun v : Fin t → Fin n => propagateDiagramPair f hf v = (I, J)),
        (1 : ℝ) := by
    rw [Finset.sum_filter]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- The raw tuple sum equals `diagramBasisHom n k l π` if and only if `propagateDiagramPair f
hf` is injective. -/
theorem rawTupleDiagramHom_eq_diagramBasisHom_iff {n k l t : ℕ}
    (π : {π : Bipartition k l // π.parts.card ≤ n})
    (f : Fin t → ℕ × ℕ) (hf : (List.ofFn f : Multiset (ℕ × ℕ)) = π.1.parts) :
    rawTupleDiagramHom π f hf = diagramBasisHom n k l π ↔
      Function.Injective (propagateDiagramPair (n := n) f hf) := by
  classical
  have heq_mat : rawTupleDiagramHom π f hf = diagramBasisHom n k l π ↔
      ∀ (I : Sym (Fin n) l) (J : Sym (Fin n) k),
        LinearMap.toMatrix (symStdBasis n k) (symStdBasis n l)
            (rawTupleDiagramHom π f hf).toLinearMap I J =
          LinearMap.toMatrix (symStdBasis n k) (symStdBasis n l)
            (diagramBasisHom n k l π).toLinearMap I J := by
    constructor
    · intro h I J
      rw [h]
    · intro h
      exact Representation.IntertwiningMap.ext
        ((LinearMap.toMatrix (symStdBasis n k) (symStdBasis n l)).injective (Matrix.ext h))
  rw [heq_mat]
  constructor
  · intro h v₁ v₂ hv
    let p := propagateDiagramPair f hf v₁
    have hp := h p.1 p.2
    rw [toMatrix_rawTupleDiagramHom_eq_fiber_card, toMatrix_diagramBasisHom] at hp
    have hle : π.1 ≤ orbitBipartition (p.1, p.2) :=
      le_orbitBipartition_propagateDiagramPair f hf v₁
    rw [ite_eq_left_iff.mpr (fun hnot => absurd hle hnot)] at hp
    have hcard :
        Fintype.card {v : Fin t → Fin n // propagateDiagramPair f hf v = (p.1, p.2)} = 1 :=
      Nat.cast_injective (R := ℝ) (hp.trans Nat.cast_one.symm)
    have hsub : Subsingleton {v : Fin t → Fin n // propagateDiagramPair f hf v = (p.1, p.2)} :=
      Fintype.card_le_one_iff_subsingleton.mp hcard.le
    exact congrArg Subtype.val
      (@Subsingleton.elim {v : Fin t → Fin n // propagateDiagramPair f hf v = (p.1, p.2)} hsub
        ⟨v₁, rfl⟩ ⟨v₂, hv.symm⟩)
  · intro hinj I J
    rw [toMatrix_rawTupleDiagramHom_eq_fiber_card, toMatrix_diagramBasisHom]
    by_cases hle : π.1 ≤ orbitBipartition (I, J)
    · rw [ite_eq_left_iff.mpr (fun hnot => absurd hle hnot)]
      obtain ⟨v₀, hv₀⟩ := (mem_range_propagateDiagramPair_iff f hf (I, J)).mpr hle
      have hcard :
          Fintype.card {v : Fin t → Fin n // propagateDiagramPair f hf v = (I, J)} = 1 :=
        Fintype.card_eq_one_iff.mpr
          ⟨⟨v₀, hv₀⟩, fun ⟨v, hv⟩ => Subtype.ext (hinj (hv.trans hv₀.symm))⟩
      simp [hcard]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hle)]
      have hempty : IsEmpty {v : Fin t → Fin n // propagateDiagramPair f hf v = (I, J)} :=
        ⟨fun ⟨v, hv⟩ => hle ((mem_range_propagateDiagramPair_iff f hf (I, J)).mp ⟨v, hv⟩)⟩
      simp [Fintype.card_eq_zero]

end Papers.arxiv_2503_11276
