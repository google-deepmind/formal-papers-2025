module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saeed Shaebani,
   "On Fair and Tolerant Colorings of Graphs", arXiv:2511.14871,
   https://arxiv.org/abs/2511.14871 (2025-11-21). Original paper copyright (c) 2025
   Saeed Shaebani, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

import Mathlib.Tactic.Linarith

/-!
# Fair and Tolerant Graph Colorings

This module develops Fair and Tolerant (FAT) vertex colorings and the FAT chromatic number
$\chi^{\mathrm{FAT}}(G)$ on `SimpleGraph V`, introduced by Beers and Mulas (2025, *Fair and
Tolerant (FAT) graph colorings*, arXiv:2510.18494):

1. **Neighbor-into-subset counts (`SimpleGraph.neighborInterCard`)**: `e_G(v, S)`, finite bounds,
   disjointness/inclusion/positivity characterizations, `Finset.filter` reduction, fiberwise degree
   summation, and graph-isomorphism invariance.
2. **FAT colorings, partitions, and $\chi^{\mathrm{FAT}}(G)$**:
   `SimpleGraph.IsFairTolerantColoringWith`, `SimpleGraph.IsFairTolerantPartitionWith`,
   `SimpleGraph.IsFairTolerantColoring`, `SimpleGraph.IsFairTolerantColorable`, and
   `SimpleGraph.fatChromaticNumber` without `DecidableEq` or `DecidableRel` binders, with partition
   equivalence, functoriality, `1 ≤ G.fatChromaticNumber ≤ Nat.card V`, attainment, and surjectivity
   necessity (`SimpleGraph.monochromatic_fat_degree_eqs`).
3. **Structural theorems (Beers–Mulas)**: `β + (|γ| - 1) * α = 1` at positive-degree vertices,
   proper colorings at `β = 0`, component-constant colorings at `(0, 1)` and walk constancy at
   `β = 1`, disconnected lower bounds, and `G.fatChromaticNumber ≤ G.minDegree + 1` when connected.
4. **Canonical graphs and trichotomy witnesses**: `fatChromaticNumber_bot`,
   `fatChromaticNumber_top`, and explicit connected and disconnected witnesses
   (`pendantTriangleGraph`, `⊤` on `Fin 3`, `⊥` on `Fin 2`, `cycleGraph 6`) for `χ^FAT < χ`,
   `χ^FAT = χ`, and `χ^FAT > χ`.

## Main declarations

* `SimpleGraph.neighborInterCard`, `SimpleGraph.sum_neighborInterCard_preimage`
* `SimpleGraph.IsFairTolerantColoringWith`, `SimpleGraph.IsFairTolerantPartitionWith`,
  `SimpleGraph.IsFairTolerantColoring`, `SimpleGraph.IsFairTolerantColorable`,
  `SimpleGraph.fatChromaticNumber`
* `SimpleGraph.IsFairTolerantColoringWith.beta_add_card_sub_one_mul_alpha_eq_one`,
  `SimpleGraph.IsFairTolerantColoringWith.toColoringOfBetaEqZero`,
  `SimpleGraph.isFairTolerantColoringWith_connectedComponentMk`,
  `SimpleGraph.natCard_connectedComponent_le_fatChromaticNumber`,
  `SimpleGraph.IsFairTolerantColoringWith.card_le_ncard_neighborSet_add_one_of_connected`,
  `SimpleGraph.fatChromaticNumber_le_minDegree_add_one_of_connected`
* `SimpleGraph.fatChromaticNumber_bot`, `SimpleGraph.fatChromaticNumber_top`,
  `SimpleGraph.pendantTriangleGraph`, `SimpleGraph.fatChromaticNumber_pendantTriangleGraph`,
  `SimpleGraph.fatChromaticNumber_cycleGraph_six`,
  `SimpleGraph.exists_connected_fatChromaticNumber_trichotomy`,
  `SimpleGraph.exists_fatChromaticNumber_trichotomy`
-/

@[expose] public section

open Function
open scoped Finset

namespace SimpleGraph

/-! ### 1. Neighbor-into-Subset Cardinality -/

section NeighborInterCard
variable {V W γ : Type*} {G : SimpleGraph V}

/-- The number of neighbors of vertex `v` in `G` belonging to `S ⊆ V`, defined via `Set.ncard` on
`S ∩ G.neighborSet v` without requiring `Fintype` or `Decidable` instances. -/
noncomputable def neighborInterCard (G : SimpleGraph V) (v : V) (S : Set V) : ℕ :=
  (S ∩ G.neighborSet v).ncard

theorem neighborInterCard_def (G : SimpleGraph V) (v : V) (S : Set V) :
    G.neighborInterCard v S = (S ∩ G.neighborSet v).ncard := rfl

@[simp, grind =] theorem neighborInterCard_empty (G : SimpleGraph V) (v : V) :
    G.neighborInterCard v ∅ = 0 := by simp [neighborInterCard_def]

@[simp, grind =] theorem neighborInterCard_univ (G : SimpleGraph V) (v : V) :
    G.neighborInterCard v Set.univ = (G.neighborSet v).ncard := by simp [neighborInterCard_def]

@[simp, grind =] theorem neighborInterCard_bot (v : V) (S : Set V) :
    (⊥ : SimpleGraph V).neighborInterCard v S = 0 := by simp [neighborInterCard_def]

/-- Upper bound `G.neighborInterCard v S ≤ (G.neighborSet v).ncard` for finite `G.neighborSet v`. -/
theorem neighborInterCard_le_ncard_neighborSet {v : V} (hfin : (G.neighborSet v).Finite)
    (S : Set V) : G.neighborInterCard v S ≤ (G.neighborSet v).ncard :=
  Set.ncard_le_ncard Set.inter_subset_right hfin

/-- For finite `G.neighborSet v`, `G.neighborInterCard v S = 0 ↔ Disjoint S (G.neighborSet v)`. -/
theorem neighborInterCard_eq_zero_iff {v : V} (hfin : (G.neighborSet v).Finite) {S : Set V} :
    G.neighborInterCard v S = 0 ↔ Disjoint S (G.neighborSet v) := by
  rw [neighborInterCard_def, Set.ncard_eq_zero (hfin.subset Set.inter_subset_right),
    Set.disjoint_iff_inter_eq_empty]

/-- When `G.neighborSet v` is finite, `G.neighborInterCard v S = (G.neighborSet v).ncard` iff
`G.neighborSet v ⊆ S`. -/
theorem neighborInterCard_eq_ncard_neighborSet_iff {v : V} (hfin : (G.neighborSet v).Finite)
    {S : Set V} : G.neighborInterCard v S = (G.neighborSet v).ncard ↔ G.neighborSet v ⊆ S := by
  rw [neighborInterCard_def]
  exact ⟨fun h ↦ Set.inter_eq_right.mp
      (Set.eq_of_subset_of_ncard_le Set.inter_subset_right (ge_of_eq h) hfin),
    fun h ↦ by rw [Set.inter_eq_right.mpr h]⟩

/-- For finite `G.neighborSet v`, `0 < G.neighborInterCard v S` iff `v` has a neighbor in `S`. -/
theorem neighborInterCard_pos_iff {v : V} (hfin : (G.neighborSet v).Finite) {S : Set V} :
    0 < G.neighborInterCard v S ↔ ∃ w ∈ S, G.Adj v w := by
  rw [Nat.pos_iff_ne_zero, ne_eq, neighborInterCard_eq_zero_iff hfin, Set.not_disjoint_iff]; rfl

/-- `Finset.filter` representation of `SimpleGraph.neighborInterCard`. -/
theorem neighborInterCard_eq_card_filter (G : SimpleGraph V) (v : V) (S : Set V)
    [Fintype (G.neighborSet v)] [DecidablePred (· ∈ S)] :
    G.neighborInterCard v S = #((G.neighborFinset v).filter (· ∈ S)) := by
  rw [neighborInterCard_def, ← Set.ncard_coe_finset]
  congr 1; ext w; simp [mem_neighborFinset, and_comm]

/-- Partitioning a finite neighborhood `G.neighborSet v` across fibers of `c : V → γ` sums to
`(G.neighborSet v).ncard`. -/
theorem sum_neighborInterCard_preimage [Fintype γ] {v : V} (hfin : (G.neighborSet v).Finite)
    (c : V → γ) : ∑ r : γ, G.neighborInterCard v (c ⁻¹' {r}) = (G.neighborSet v).ncard := by
  classical
  let _ : Fintype (G.neighborSet v) := hfin.fintype
  have hterm : ∀ r : γ,
      G.neighborInterCard v (c ⁻¹' {r}) = #((G.neighborFinset v).filter fun w ↦ c w = r) :=
    fun r ↦ by
      simpa [Set.mem_preimage, Set.mem_singleton_iff] using
        G.neighborInterCard_eq_card_filter v (c ⁻¹' {r})
  simp_rw [hterm]
  rw [(Finset.card_eq_sum_card_fiberwise (f := c) (s := G.neighborFinset v) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)).symm, card_neighborFinset_eq_degree, ncard_neighborSet]

/-- Graph isomorphisms preserve `SimpleGraph.neighborInterCard` along preimages. -/
theorem Iso.neighborInterCard_preimage {H : SimpleGraph W} (φ : G ≃g H) (v : V) (T : Set W) :
    G.neighborInterCard v (φ ⁻¹' T) = H.neighborInterCard (φ v) T := by
  rw [neighborInterCard_def, neighborInterCard_def, ← Set.ncard_image_of_injective _ φ.injective]
  congr 1; ext y
  refine ⟨?_, fun ⟨hyT, hadj⟩ ↦ ⟨φ.symm y, ⟨?_, ?_⟩, φ.apply_symm_apply y⟩⟩
  · rintro ⟨w, ⟨hwT, hadj⟩, rfl⟩; exact ⟨hwT, φ.map_adj_iff.mpr hadj⟩
  · simpa [Set.mem_preimage] using hyT
  · exact φ.map_adj_iff.mp (by simpa using hadj)

end NeighborInterCard

/-! ### 2. Fair and Tolerant Colorings, Partitions, and the FAT Chromatic Number -/

section FATDefs
variable {V W γ δ ι : Type*} {G : SimpleGraph V} {c : V → γ} {α β : ℝ}

/-- A map `c : V → γ` is a *Fair and Tolerant (FAT) coloring* of `G` with parameters `α, β ∈ [0, 1]`
(Beers and Mulas, 2025, arXiv:2510.18494) if `c` is surjective, every open neighborhood is finite,
every vertex `v` has `α * deg(v)` neighbors in each foreign color class `c ⁻¹' {r}` (`c v ≠ r`),
and `β * deg(v)` neighbors in its own color class `c ⁻¹' {c v}`. -/
def IsFairTolerantColoringWith (G : SimpleGraph V) (c : V → γ) (α β : ℝ) : Prop :=
  Surjective c ∧ α ∈ Set.Icc (0 : ℝ) 1 ∧ β ∈ Set.Icc (0 : ℝ) 1 ∧
    (∀ v : V, (G.neighborSet v).Finite) ∧
    (∀ (v : V) (r : γ), c v ≠ r →
      (G.neighborInterCard v (c ⁻¹' {r}) : ℝ) = α * ((G.neighborSet v).ncard : ℝ)) ∧
    (∀ v : V, (G.neighborInterCard v (c ⁻¹' {c v}) : ℝ) = β * ((G.neighborSet v).ncard : ℝ))

theorem isFairTolerantColoringWith_def (G : SimpleGraph V) (c : V → γ) (α β : ℝ) :
    G.IsFairTolerantColoringWith c α β =
      (Surjective c ∧ α ∈ Set.Icc (0 : ℝ) 1 ∧ β ∈ Set.Icc (0 : ℝ) 1 ∧
        (∀ v : V, (G.neighborSet v).Finite) ∧
        (∀ (v : V) (r : γ), c v ≠ r →
          (G.neighborInterCard v (c ⁻¹' {r}) : ℝ) = α * ((G.neighborSet v).ncard : ℝ)) ∧
        (∀ v : V,
          (G.neighborInterCard v (c ⁻¹' {c v}) : ℝ) = β * ((G.neighborSet v).ncard : ℝ))) := rfl

@[simp, grind =] theorem isFairTolerantColoringWith_iff :
    G.IsFairTolerantColoringWith c α β ↔
      Surjective c ∧ α ∈ Set.Icc (0 : ℝ) 1 ∧ β ∈ Set.Icc (0 : ℝ) 1 ∧
        (∀ v : V, (G.neighborSet v).Finite) ∧
        (∀ (v : V) (r : γ), c v ≠ r →
          (G.neighborInterCard v (c ⁻¹' {r}) : ℝ) = α * ((G.neighborSet v).ncard : ℝ)) ∧
        (∀ v : V,
          (G.neighborInterCard v (c ⁻¹' {c v}) : ℝ) = β * ((G.neighborSet v).ncard : ℝ)) :=
  Iff.rfl

/-- Surjectivity of a Fair and Tolerant coloring. -/
theorem IsFairTolerantColoringWith.surjective (hc : G.IsFairTolerantColoringWith c α β) :
    Surjective c := hc.1

/-- Every color class `c ⁻¹' {r}` of a Fair and Tolerant coloring is nonempty. -/
theorem IsFairTolerantColoringWith.colorClass_nonempty (hc : G.IsFairTolerantColoringWith c α β)
    (r : γ) : (c ⁻¹' {r}).Nonempty := let ⟨v, hv⟩ := hc.surjective r; ⟨v, hv⟩

/-- The fairness parameter `α` lies in `[0, 1]`. -/
theorem IsFairTolerantColoringWith.alpha_mem_Icc (hc : G.IsFairTolerantColoringWith c α β) :
    α ∈ Set.Icc (0 : ℝ) 1 := hc.2.1

/-- Nonnegativity `0 ≤ α` of the fairness parameter. -/
theorem IsFairTolerantColoringWith.alpha_nonneg (hc : G.IsFairTolerantColoringWith c α β) :
    0 ≤ α := hc.2.1.1

/-- Upper bound `α ≤ 1` on the fairness parameter. -/
theorem IsFairTolerantColoringWith.alpha_le_one (hc : G.IsFairTolerantColoringWith c α β) :
    α ≤ 1 := hc.2.1.2

/-- The tolerance parameter `β` lies in `[0, 1]`. -/
theorem IsFairTolerantColoringWith.beta_mem_Icc (hc : G.IsFairTolerantColoringWith c α β) :
    β ∈ Set.Icc (0 : ℝ) 1 := hc.2.2.1

/-- Nonnegativity `0 ≤ β` of the tolerance parameter. -/
theorem IsFairTolerantColoringWith.beta_nonneg (hc : G.IsFairTolerantColoringWith c α β) :
    0 ≤ β := hc.2.2.1.1

/-- Upper bound `β ≤ 1` on the tolerance parameter. -/
theorem IsFairTolerantColoringWith.beta_le_one (hc : G.IsFairTolerantColoringWith c α β) :
    β ≤ 1 := hc.2.2.1.2

/-- Every vertex neighborhood `G.neighborSet v` is finite under a FAT coloring. -/
theorem IsFairTolerantColoringWith.neighborSet_finite (hc : G.IsFairTolerantColoringWith c α β)
    (v : V) : (G.neighborSet v).Finite := hc.2.2.2.1 v

/-- Foreign-color neighbor count equation for `c v ≠ r`. -/
theorem IsFairTolerantColoringWith.neighborInterCard_of_ne
    (hc : G.IsFairTolerantColoringWith c α β) (v : V) (r : γ) (hne : c v ≠ r) :
    (G.neighborInterCard v (c ⁻¹' {r}) : ℝ) = α * ((G.neighborSet v).ncard : ℝ) :=
  hc.2.2.2.2.1 v r hne

/-- Same-color neighbor count equation for `c ⁻¹' {c v}`. -/
theorem IsFairTolerantColoringWith.neighborInterCard_same
    (hc : G.IsFairTolerantColoringWith c α β) (v : V) :
    (G.neighborInterCard v (c ⁻¹' {c v}) : ℝ) = β * ((G.neighborSet v).ncard : ℝ) :=
  hc.2.2.2.2.2 v

/-- Combined `ite` formula for `G.neighborInterCard v (c ⁻¹' {r})`. -/
theorem IsFairTolerantColoringWith.neighborInterCard_eq_ite [DecidableEq γ]
    (hc : G.IsFairTolerantColoringWith c α β) (v : V) (r : γ) :
    (G.neighborInterCard v (c ⁻¹' {r}) : ℝ) =
      (if c v = r then β else α) * ((G.neighborSet v).ncard : ℝ) := by
  split_ifs with h
  · subst h; exact hc.neighborInterCard_same v
  · exact hc.neighborInterCard_of_ne v r h

/-- Characterization of `SimpleGraph.IsFairTolerantColoringWith` via a single `ite` equation. -/
theorem isFairTolerantColoringWith_iff_ite [DecidableEq γ] :
    G.IsFairTolerantColoringWith c α β ↔
      Surjective c ∧ α ∈ Set.Icc (0 : ℝ) 1 ∧ β ∈ Set.Icc (0 : ℝ) 1 ∧
        (∀ v : V, (G.neighborSet v).Finite) ∧
        (∀ (v : V) (r : γ), (G.neighborInterCard v (c ⁻¹' {r}) : ℝ) =
          (if c v = r then β else α) * ((G.neighborSet v).ncard : ℝ)) :=
  ⟨fun hc ↦ ⟨hc.surjective, hc.alpha_mem_Icc, hc.beta_mem_Icc, hc.neighborSet_finite,
      hc.neighborInterCard_eq_ite⟩,
   fun ⟨hsurj, hα, hβ, hfin, hite⟩ ↦ ⟨hsurj, hα, hβ, hfin,
      fun v r hne ↦ by simpa [hne] using hite v r, fun v ↦ by simpa using hite v (c v)⟩⟩

/-- Constructor for `SimpleGraph.IsFairTolerantColoringWith` phrased via `G.degree`. -/
theorem IsFairTolerantColoringWith.of_degree [LocallyFinite G]
    (hsurj : Surjective c) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hne : ∀ (v : V) (r : γ), c v ≠ r →
      (G.neighborInterCard v (c ⁻¹' {r}) : ℝ) = α * (G.degree v : ℝ))
    (hsame : ∀ v : V, (G.neighborInterCard v (c ⁻¹' {c v}) : ℝ) = β * (G.degree v : ℝ)) :
    G.IsFairTolerantColoringWith c α β :=
  ⟨hsurj, hα, hβ, fun _ ↦ Set.toFinite _,
    fun v r h ↦ by simpa only [ncard_neighborSet] using hne v r h,
    fun v ↦ by simpa only [ncard_neighborSet] using hsame v⟩

/-- Foreign-color neighbor count equation phrased in terms of `G.degree v`. -/
theorem IsFairTolerantColoringWith.neighborInterCard_of_ne_degree
    (hc : G.IsFairTolerantColoringWith c α β) (v : V) [Fintype (G.neighborSet v)] (r : γ)
    (hne : c v ≠ r) : (G.neighborInterCard v (c ⁻¹' {r}) : ℝ) = α * (G.degree v : ℝ) := by
  simpa only [ncard_neighborSet] using hc.neighborInterCard_of_ne v r hne

/-- Same-color neighbor count equation phrased in terms of `G.degree v`. -/
theorem IsFairTolerantColoringWith.neighborInterCard_same_degree
    (hc : G.IsFairTolerantColoringWith c α β) (v : V) [Fintype (G.neighborSet v)] :
    (G.neighborInterCard v (c ⁻¹' {c v}) : ℝ) = β * (G.degree v : ℝ) := by
  simpa only [ncard_neighborSet] using hc.neighborInterCard_same v

/-- Post-composing a FAT coloring with a color equivalence `e : γ ≃ δ` preserves its parameters. -/
theorem IsFairTolerantColoringWith.comp_equiv (hc : G.IsFairTolerantColoringWith c α β)
    (e : γ ≃ δ) : G.IsFairTolerantColoringWith (e ∘ c) α β := by
  have hpre : ∀ d : δ, (e ∘ c) ⁻¹' {d} = c ⁻¹' {e.symm d} := fun d ↦ by
    ext v; simp [e.eq_symm_apply]
  refine ⟨e.surjective.comp hc.surjective, hc.alpha_mem_Icc, hc.beta_mem_Icc,
    hc.neighborSet_finite, fun v d hne ↦ ?_, fun v ↦ ?_⟩
  · rw [hpre d]; exact hc.neighborInterCard_of_ne v (e.symm d) fun h ↦ hne (by simp [h])
  · change (G.neighborInterCard v ((e ∘ c) ⁻¹' {e (c v)}) : ℝ) = _
    rw [hpre (e (c v)), e.symm_apply_apply]; exact hc.neighborInterCard_same v

/-- Invariance of `SimpleGraph.IsFairTolerantColoringWith` under bijective color relabeling. -/
theorem isFairTolerantColoringWith_comp_equiv_iff (e : γ ≃ δ) :
    G.IsFairTolerantColoringWith (e ∘ c) α β ↔ G.IsFairTolerantColoringWith c α β :=
  ⟨fun h ↦ by
    have h' := h.comp_equiv e.symm
    have heq : (e.symm ∘ (e ∘ c)) = c := funext fun v ↦ e.symm_apply_apply (c v)
    rwa [heq] at h', fun h ↦ h.comp_equiv e⟩

private lemma IsFairTolerantColoringWith.comp_iso {H : SimpleGraph W} {c' : W → γ}
    (hc : H.IsFairTolerantColoringWith c' α β) (φ : G ≃g H) :
    G.IsFairTolerantColoringWith (c' ∘ φ) α β := by
  have hdeg : ∀ v : V, (G.neighborSet v).ncard = (H.neighborSet (φ v)).ncard := fun v ↦ by
    simpa only [Set.preimage_univ, neighborInterCard_univ] using
      φ.neighborInterCard_preimage v Set.univ
  refine ⟨hc.surjective.comp φ.surjective, hc.alpha_mem_Icc, hc.beta_mem_Icc,
    fun v ↦ ((hc.neighborSet_finite (φ v)).image φ.symm).subset
      fun x hx ↦ ⟨φ x, φ.map_adj_iff.mpr hx, φ.symm_apply_apply x⟩,
    fun v r hne ↦ ?_, fun v ↦ ?_⟩
  · change (G.neighborInterCard v (φ ⁻¹' (c' ⁻¹' {r})) : ℝ) = _
    rw [φ.neighborInterCard_preimage, hdeg v]; exact hc.neighborInterCard_of_ne (φ v) r hne
  · change (G.neighborInterCard v (φ ⁻¹' (c' ⁻¹' {c' (φ v)})) : ℝ) = _
    rw [φ.neighborInterCard_preimage, hdeg v]; exact hc.neighborInterCard_same (φ v)

/-- Pushing forward a FAT coloring along a graph isomorphism `φ : G ≃g H`. -/
theorem IsFairTolerantColoringWith.map_iso {H : SimpleGraph W}
    (hc : G.IsFairTolerantColoringWith c α β) (φ : G ≃g H) :
    H.IsFairTolerantColoringWith (c ∘ φ.symm) α β := hc.comp_iso φ.symm

/-- Pulling back a coloring along `φ : G ≃g H` preserves
`SimpleGraph.IsFairTolerantColoringWith`. -/
theorem Iso.isFairTolerantColoringWith_comp_iff {H : SimpleGraph W} (φ : G ≃g H) {c' : W → γ} :
    G.IsFairTolerantColoringWith (c' ∘ φ) α β ↔ H.IsFairTolerantColoringWith c' α β :=
  ⟨fun h ↦ by
    have h' := h.map_iso φ
    have heq : (c' ∘ φ) ∘ φ.symm = c' := funext fun w ↦ congrArg c' (φ.apply_symm_apply w)
    rwa [heq] at h', fun h ↦ h.comp_iso φ⟩

/-- Partition formulation of Fair and Tolerant colorings: an indexed family `P : ι → Set V` of
nonempty pairwise disjoint blocks covering `Set.univ` satisfying the `(α, β)` degree equations. -/
def IsFairTolerantPartitionWith (G : SimpleGraph V) (P : ι → Set V) (α β : ℝ) : Prop :=
  (∀ i : ι, (P i).Nonempty) ∧ Pairwise (Disjoint on P) ∧ (⋃ i : ι, P i) = Set.univ ∧
    α ∈ Set.Icc (0 : ℝ) 1 ∧ β ∈ Set.Icc (0 : ℝ) 1 ∧ (∀ v : V, (G.neighborSet v).Finite) ∧
    (∀ (v : V) (i : ι), v ∉ P i →
      (G.neighborInterCard v (P i) : ℝ) = α * ((G.neighborSet v).ncard : ℝ)) ∧
    (∀ (v : V) (i : ι), v ∈ P i →
      (G.neighborInterCard v (P i) : ℝ) = β * ((G.neighborSet v).ncard : ℝ))

theorem isFairTolerantPartitionWith_def (G : SimpleGraph V) (P : ι → Set V) (α β : ℝ) :
    G.IsFairTolerantPartitionWith P α β =
      ((∀ i : ι, (P i).Nonempty) ∧ Pairwise (Disjoint on P) ∧ (⋃ i : ι, P i) = Set.univ ∧
        α ∈ Set.Icc (0 : ℝ) 1 ∧ β ∈ Set.Icc (0 : ℝ) 1 ∧ (∀ v : V, (G.neighborSet v).Finite) ∧
        (∀ (v : V) (i : ι), v ∉ P i →
          (G.neighborInterCard v (P i) : ℝ) = α * ((G.neighborSet v).ncard : ℝ)) ∧
        (∀ (v : V) (i : ι), v ∈ P i →
          (G.neighborInterCard v (P i) : ℝ) = β * ((G.neighborSet v).ncard : ℝ))) := rfl

@[simp, grind =] theorem isFairTolerantPartitionWith_iff {P : ι → Set V} :
    G.IsFairTolerantPartitionWith P α β ↔
      (∀ i : ι, (P i).Nonempty) ∧ Pairwise (Disjoint on P) ∧ (⋃ i : ι, P i) = Set.univ ∧
        α ∈ Set.Icc (0 : ℝ) 1 ∧ β ∈ Set.Icc (0 : ℝ) 1 ∧ (∀ v : V, (G.neighborSet v).Finite) ∧
        (∀ (v : V) (i : ι), v ∉ P i →
          (G.neighborInterCard v (P i) : ℝ) = α * ((G.neighborSet v).ncard : ℝ)) ∧
        (∀ (v : V) (i : ι), v ∈ P i →
          (G.neighborInterCard v (P i) : ℝ) = β * ((G.neighborSet v).ncard : ℝ)) := Iff.rfl

/-- A coloring `c : V → γ` is a FAT coloring with parameters `(α, β)` iff its fiber family
`r ↦ c ⁻¹' {r}` is a FAT partition with parameters `(α, β)`. -/
theorem isFairTolerantColoringWith_iff_isFairTolerantPartitionWith :
    G.IsFairTolerantColoringWith c α β ↔
      G.IsFairTolerantPartitionWith (fun r : γ ↦ c ⁻¹' {r}) α β := by
  refine ⟨fun hc ↦ ?_, fun ⟨hne, _, _, hα, hβ, hfin, hout, hin⟩ ↦
    ⟨fun r ↦ let ⟨v, hv⟩ := hne r; ⟨v, hv⟩, hα, hβ, hfin,
      fun v r hcv ↦ hout v r hcv, fun v ↦ hin v (c v) rfl⟩⟩
  refine ⟨hc.colorClass_nonempty,
    fun r₁ r₂ hne ↦ Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ hne (hv₁.symm.trans hv₂),
    Set.ext fun v ↦ ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_iUnion.mpr ⟨c v, rfl⟩⟩,
    hc.alpha_mem_Icc, hc.beta_mem_Icc, hc.neighborSet_finite,
    fun v r hnot ↦ hc.neighborInterCard_of_ne v r hnot, fun v r hmem ↦ ?_⟩
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hmem
  subst hmem; exact hc.neighborInterCard_same v

/-- Existence of a FAT coloring `V → ι` with parameters `(α, β)` is equivalent to existence of an
`ι`-indexed FAT partition of `V` with parameters `(α, β)`. -/
theorem exists_isFairTolerantColoringWith_iff_exists_isFairTolerantPartitionWith :
    (∃ c : V → ι, G.IsFairTolerantColoringWith c α β) ↔
      ∃ P : ι → Set V, G.IsFairTolerantPartitionWith P α β := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨_, isFairTolerantColoringWith_iff_isFairTolerantPartitionWith.mp hc⟩, ?_⟩
  rintro ⟨P, hne, hdisj, hcov, hα, hβ, hfin, hout, hin⟩
  have hex : ∀ v : V, ∃ i : ι, v ∈ P i := fun v ↦ Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ v)
  let c : V → ι := fun v ↦ Classical.choose (hex v)
  have hmem_c : ∀ v : V, v ∈ P (c v) := fun v ↦ Classical.choose_spec (hex v)
  have hfib : (fun i : ι ↦ c ⁻¹' {i}) = P := by
    funext i; ext v; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨fun h ↦ h ▸ hmem_c v, fun hvi ↦ ?_⟩
    by_contra hne_i; exact Set.disjoint_left.mp (hdisj hne_i) (hmem_c v) hvi
  refine ⟨c, isFairTolerantColoringWith_iff_isFairTolerantPartitionWith.mpr ?_⟩
  rw [hfib]; exact ⟨hne, hdisj, hcov, hα, hβ, hfin, hout, hin⟩

/-- A map `c : V → γ` is a *Fair and Tolerant (FAT) coloring* of `G` if
`G.IsFairTolerantColoringWith c α β` holds for some `α, β : ℝ`. -/
def IsFairTolerantColoring (G : SimpleGraph V) (c : V → γ) : Prop :=
  ∃ α β : ℝ, G.IsFairTolerantColoringWith c α β

theorem isFairTolerantColoring_def (G : SimpleGraph V) (c : V → γ) :
    G.IsFairTolerantColoring c = ∃ α β : ℝ, G.IsFairTolerantColoringWith c α β := rfl

@[simp, grind =] theorem isFairTolerantColoring_iff :
    G.IsFairTolerantColoring c ↔ ∃ α β : ℝ, G.IsFairTolerantColoringWith c α β := Iff.rfl

/-- Color-bijection invariance of `SimpleGraph.IsFairTolerantColoring`. -/
theorem isFairTolerantColoring_comp_equiv_iff (e : γ ≃ δ) :
    G.IsFairTolerantColoring (e ∘ c) ↔ G.IsFairTolerantColoring c := by
  simp_rw [isFairTolerantColoring_iff, isFairTolerantColoringWith_comp_equiv_iff]

/-- Graph-isomorphism invariance of `SimpleGraph.IsFairTolerantColoring`. -/
theorem Iso.isFairTolerantColoring_comp_iff {H : SimpleGraph W} (φ : G ≃g H) {c' : W → γ} :
    G.IsFairTolerantColoring (c' ∘ φ) ↔ H.IsFairTolerantColoring c' := by
  simp_rw [isFairTolerantColoring_iff, φ.isFairTolerantColoringWith_comp_iff]

/-- A graph `G` is *FAT `k`-colorable* if it admits a FAT coloring with color type `Fin k`. -/
def IsFairTolerantColorable (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (c : V → Fin k) (α β : ℝ), G.IsFairTolerantColoringWith c α β

theorem isFairTolerantColorable_def (G : SimpleGraph V) (k : ℕ) :
    G.IsFairTolerantColorable k =
      ∃ (c : V → Fin k) (α β : ℝ), G.IsFairTolerantColoringWith c α β := rfl

@[simp, grind =] theorem isFairTolerantColorable_iff {k : ℕ} :
    G.IsFairTolerantColorable k ↔
      ∃ (c : V → Fin k) (α β : ℝ), G.IsFairTolerantColoringWith c α β := Iff.rfl

/-- Graph isomorphisms preserve FAT `k`-colorability. -/
theorem Iso.isFairTolerantColorable_iff {H : SimpleGraph W} (φ : G ≃g H) {k : ℕ} :
    G.IsFairTolerantColorable k ↔ H.IsFairTolerantColorable k :=
  ⟨fun ⟨c, α, β, hc⟩ ↦ ⟨c ∘ φ.symm, α, β, hc.map_iso φ⟩,
   fun ⟨c, α, β, hc⟩ ↦ ⟨c ∘ φ, α, β, φ.isFairTolerantColoringWith_comp_iff.mpr hc⟩⟩

/-- Equivalence between `G.IsFairTolerantColorable k` and FAT colorings into `γ ≃ Fin k`. -/
theorem isFairTolerantColorable_iff_exists_of_equiv {k : ℕ} (e : γ ≃ Fin k) :
    G.IsFairTolerantColorable k ↔ ∃ c : V → γ, G.IsFairTolerantColoring c :=
  ⟨fun ⟨c, α, β, hc⟩ ↦ ⟨e.symm ∘ c, α, β, hc.comp_equiv e.symm⟩,
   fun ⟨c, α, β, hc⟩ ↦ ⟨e ∘ c, α, β, hc.comp_equiv e⟩⟩

/-- For `[Fintype γ]` with `Fintype.card γ = k`, `G.IsFairTolerantColorable k` iff `G` admits a FAT
coloring `c : V → γ`. -/
theorem isFairTolerantColorable_iff_of_equiv [Fintype γ] {k : ℕ} (hk : Fintype.card γ = k) :
    G.IsFairTolerantColorable k ↔ ∃ c : V → γ, G.IsFairTolerantColoring c :=
  isFairTolerantColorable_iff_exists_of_equiv (Fintype.equivFinOfCardEq hk)

/-- A graph `G` on `V` is FAT `0`-colorable iff `V` is empty. -/
theorem isFairTolerantColorable_zero_iff : G.IsFairTolerantColorable 0 ↔ IsEmpty V :=
  ⟨fun ⟨c, _, _, _⟩ ↦ ⟨fun v ↦ (c v).elim0⟩, fun hV ↦ ⟨isEmptyElim, 0, 1,
    fun r ↦ r.elim0, ⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩,
    fun v ↦ (hV.false v).elim, fun v ↦ (hV.false v).elim, fun v ↦ (hV.false v).elim⟩⟩

/-- Every nonempty locally finite graph is FAT `1`-colorable with parameters `(0, 1)`. -/
theorem isFairTolerantColorable_one [Nonempty V] (hfin : ∀ v : V, (G.neighborSet v).Finite) :
    G.IsFairTolerantColorable 1 := by
  refine ⟨fun _ ↦ 0, 0, 1, fun r ↦ ⟨Classical.arbitrary V, Subsingleton.elim _ r⟩,
    ⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩, hfin,
    fun _ _ hne ↦ False.elim (hne (Subsingleton.elim _ _)), fun v ↦ ?_⟩
  have huniv : (fun _ : V ↦ (0 : Fin 1)) ⁻¹' {0} = Set.univ :=
    Set.ext fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ rfl⟩
  simp [huniv]

/-- On a finite vertex type `V`, any FAT `k`-colorable graph satisfies `k ≤ Nat.card V`. -/
theorem le_natCard_of_isFairTolerantColorable [Finite V] {k : ℕ}
    (hk : G.IsFairTolerantColorable k) : k ≤ Nat.card V := by
  obtain ⟨c, _, _, hc⟩ := hk; simpa using Nat.card_le_card_of_surjective c hc.surjective

/-- On a `Fintype` vertex type `V`, any FAT `k`-colorable graph satisfies `k ≤ Fintype.card V`. -/
theorem le_card_of_isFairTolerantColorable [Fintype V] {k : ℕ} (hk : G.IsFairTolerantColorable k) :
    k ≤ Fintype.card V := by
  rw [← Nat.card_eq_fintype_card]; exact le_natCard_of_isFairTolerantColorable hk

/-- The *FAT chromatic number* $\chi^{\mathrm{FAT}}(G)$ of `G` (Beers and Mulas, 2025,
arXiv:2510.18494), defined as `sSup {k : ℕ | G.IsFairTolerantColorable k}`. -/
noncomputable def fatChromaticNumber (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | G.IsFairTolerantColorable k}

theorem fatChromaticNumber_def (G : SimpleGraph V) :
    G.fatChromaticNumber = sSup {k : ℕ | G.IsFairTolerantColorable k} := rfl

/-- Graph isomorphisms preserve `SimpleGraph.fatChromaticNumber`. -/
theorem Iso.fatChromaticNumber_eq {H : SimpleGraph W} (φ : G ≃g H) :
    G.fatChromaticNumber = H.fatChromaticNumber := by
  simp_rw [fatChromaticNumber_def, φ.isFairTolerantColorable_iff]

/-- The FAT chromatic number of an empty graph is `0`. -/
@[simp] theorem fatChromaticNumber_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    G.fatChromaticNumber = 0 := by
  have hset : {k : ℕ | G.IsFairTolerantColorable k} = {0} := by
    ext k; change G.IsFairTolerantColorable k ↔ k = 0
    refine ⟨fun hk ↦ ?_, fun hk ↦ hk ▸ isFairTolerantColorable_zero_iff.mpr ‹_›⟩
    by_contra hne; obtain ⟨c, _, _, hc⟩ := hk
    obtain ⟨v, _⟩ := hc.surjective ⟨0, Nat.pos_of_ne_zero hne⟩; exact IsEmpty.false v
  rw [fatChromaticNumber_def, hset, csSup_singleton]

private lemma bddAbove_isFairTolerantColorable [Finite V] (G : SimpleGraph V) :
    BddAbove {k : ℕ | G.IsFairTolerantColorable k} :=
  ⟨Nat.card V, fun _ hk ↦ le_natCard_of_isFairTolerantColorable hk⟩

private lemma nonempty_isFairTolerantColorable [Finite V] (G : SimpleGraph V) :
    {k : ℕ | G.IsFairTolerantColorable k}.Nonempty := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨0, isFairTolerantColorable_zero_iff.mpr hV⟩
  · exact ⟨1, isFairTolerantColorable_one fun _ ↦ Set.toFinite _⟩

/-- On a finite graph, `G.IsFairTolerantColorable k` implies `k ≤ G.fatChromaticNumber`. -/
theorem IsFairTolerantColorable.le_fatChromaticNumber [Finite V] {k : ℕ}
    (hk : G.IsFairTolerantColorable k) : k ≤ G.fatChromaticNumber :=
  le_csSup (bddAbove_isFairTolerantColorable G) hk

/-- Every finite graph `G` attains its FAT chromatic number. -/
theorem isFairTolerantColorable_fatChromaticNumber [Finite V] (G : SimpleGraph V) :
    G.IsFairTolerantColorable G.fatChromaticNumber :=
  Nat.sSup_mem (nonempty_isFairTolerantColorable G) (bddAbove_isFairTolerantColorable G)

/-- Upper bound `G.fatChromaticNumber ≤ Nat.card V` on any finite vertex type. -/
theorem fatChromaticNumber_le_natCard [Finite V] (G : SimpleGraph V) :
    G.fatChromaticNumber ≤ Nat.card V :=
  le_natCard_of_isFairTolerantColorable G.isFairTolerantColorable_fatChromaticNumber

/-- Upper bound `G.fatChromaticNumber ≤ Fintype.card V` on any `Fintype` vertex type. -/
theorem fatChromaticNumber_le_card [Fintype V] (G : SimpleGraph V) :
    G.fatChromaticNumber ≤ Fintype.card V := by
  rw [← Nat.card_eq_fintype_card]; exact G.fatChromaticNumber_le_natCard

/-- Every finite nonempty simple graph satisfies `1 ≤ G.fatChromaticNumber`. -/
theorem one_le_fatChromaticNumber [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.fatChromaticNumber :=
  (isFairTolerantColorable_one (G := G) fun _ ↦ Set.toFinite _).le_fatChromaticNumber

/-- Upper bound criterion for `G.fatChromaticNumber`. -/
theorem fatChromaticNumber_le_of_forall {k : ℕ}
    (h : ∀ m : ℕ, G.IsFairTolerantColorable m → m ≤ k) : G.fatChromaticNumber ≤ k := by
  rw [fatChromaticNumber_def]
  rcases Set.eq_empty_or_nonempty {m : ℕ | G.IsFairTolerantColorable m} with hemp | hne
  · rw [hemp, csSup_empty]; exact bot_le
  · exact csSup_le hne h

/-- Maximum characterization of `SimpleGraph.fatChromaticNumber` on finite vertex types. -/
theorem fatChromaticNumber_eq_iff [Finite V] {k : ℕ} :
    G.fatChromaticNumber = k ↔
      G.IsFairTolerantColorable k ∧ ∀ m : ℕ, G.IsFairTolerantColorable m → m ≤ k :=
  ⟨fun hk ↦ ⟨hk ▸ G.isFairTolerantColorable_fatChromaticNumber,
      fun _ hm ↦ hk ▸ hm.le_fatChromaticNumber⟩,
   fun ⟨hk, hle⟩ ↦ le_antisymm (fatChromaticNumber_le_of_forall hle) hk.le_fatChromaticNumber⟩

/-- Necessity of nonempty color classes (surjectivity): for any `1 ≤ k`, the monochromatic map
`fun _ : V ↦ ⟨0, hk⟩` satisfies the `(0, 1)` FAT degree equations yet fails surjectivity whenever
`2 ≤ k` or `V` is empty. -/
theorem monochromatic_fat_degree_eqs (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    let c : V → Fin k := fun _ ↦ ⟨0, hk⟩
    (∀ (v : V) (r : Fin k), c v ≠ r →
        (G.neighborInterCard v (c ⁻¹' {r}) : ℝ) = 0 * ((G.neighborSet v).ncard : ℝ)) ∧
      (∀ v : V,
        (G.neighborInterCard v (c ⁻¹' {c v}) : ℝ) = 1 * ((G.neighborSet v).ncard : ℝ)) ∧
      (2 ≤ k → ¬ Surjective c) ∧ (IsEmpty V → ¬ Surjective c) := by
  intro c; refine ⟨fun v r hne ↦ ?_, fun v ↦ ?_, fun hk2 hsurj ↦ ?_, fun hV hsurj ↦ ?_⟩
  · have hemp : c ⁻¹' {r} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ hw ↦ hne hw
    simp [hemp]
  · have huniv : c ⁻¹' {c v} = Set.univ := Set.ext fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ rfl⟩
    simp [huniv]
  · obtain ⟨v, hv⟩ := hsurj ⟨1, hk2⟩; exact absurd (congrArg Fin.val hv) (by simp [c])
  · obtain ⟨v, _⟩ := hsurj ⟨0, hk⟩; exact hV.false v

end FATDefs

/-! ### 3. Parameter Relation, Properness, Components, and the Connected Minimum-Degree Bound -/

section StructuralTheorems
variable {V γ : Type*} {G : SimpleGraph V} {c : V → γ} {α β : ℝ}

/-- **Beers–Mulas linear parameter relation**: if `c : V → γ` is a FAT coloring onto `[Fintype γ]`
and `0 < (G.neighborSet v).ncard`, then `β + (Fintype.card γ - 1) * α = 1`. -/
theorem IsFairTolerantColoringWith.beta_add_card_sub_one_mul_alpha_eq_one [Fintype γ]
    (hc : G.IsFairTolerantColoringWith c α β) {v : V} (hv : 0 < (G.neighborSet v).ncard) :
    β + ((Fintype.card γ : ℝ) - 1) * α = 1 := by
  classical
  have hsum : (∑ r : γ, (G.neighborInterCard v (c ⁻¹' {r}) : ℝ)) =
      ((G.neighborSet v).ncard : ℝ) := by
    exact_mod_cast sum_neighborInterCard_preimage (hc.neighborSet_finite v) c
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (c v)),
    hc.neighborInterCard_same v] at hsum
  have herase : (∑ r ∈ Finset.univ.erase (c v), (G.neighborInterCard v (c ⁻¹' {r}) : ℝ)) =
      (((Fintype.card γ : ℝ) - 1) * α) * ((G.neighborSet v).ncard : ℝ) := by
    have hcongr : ∀ r ∈ Finset.univ.erase (c v),
        (G.neighborInterCard v (c ⁻¹' {r}) : ℝ) = α * ((G.neighborSet v).ncard : ℝ) :=
      fun r hr ↦ hc.neighborInterCard_of_ne v r (Finset.mem_erase.mp hr).1.symm
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, nsmul_eq_mul,
      Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨c v⟩), Nat.cast_one, mul_assoc]
  rw [herase] at hsum
  have hd_pos : (0 : ℝ) < ((G.neighborSet v).ncard : ℝ) := Nat.cast_pos.mpr hv
  nlinarith

/-- `Fin k` specialization of the linear parameter relation in `ℝ`. -/
theorem IsFairTolerantColoringWith.beta_add_sub_one_mul_alpha_eq_one {k : ℕ} {c : V → Fin k}
    (hc : G.IsFairTolerantColoringWith c α β) {v : V} (hv : 0 < (G.neighborSet v).ncard) :
    β + ((k : ℝ) - 1) * α = 1 := by simpa using hc.beta_add_card_sub_one_mul_alpha_eq_one hv

/-- `Fin k` specialization of the linear parameter relation with natural subtraction `k - 1`. -/
theorem IsFairTolerantColoringWith.beta_add_natCast_sub_one_mul_alpha_eq_one {k : ℕ}
    {c : V → Fin k} (hc : G.IsFairTolerantColoringWith c α β) {v : V}
    (hv : 0 < (G.neighborSet v).ncard) : β + ((k - 1 : ℕ) : ℝ) * α = 1 := by
  rw [Nat.cast_sub (Nat.succ_le_of_lt (c v).pos), Nat.cast_one]
  exact hc.beta_add_sub_one_mul_alpha_eq_one hv

/-- When `β = 0`, adjacent vertices receive distinct colors under any FAT coloring. -/
theorem IsFairTolerantColoringWith.ne_of_adj_of_beta_eq_zero
    (hc : G.IsFairTolerantColoringWith c α β) (hβ : β = 0) {u w : V} (hadj : G.Adj u w) :
    c u ≠ c w := fun heq ↦ by
  have hpos : 0 < G.neighborInterCard u (c ⁻¹' {c u}) :=
    (neighborInterCard_pos_iff (hc.neighborSet_finite u)).mpr ⟨w, heq.symm, hadj⟩
  have hzero : (G.neighborInterCard u (c ⁻¹' {c u}) : ℝ) = 0 := by
    simpa [hβ] using hc.neighborInterCard_same u
  exact absurd (Nat.cast_eq_zero.mp hzero) hpos.ne'

/-- A FAT coloring with `β = 0` bundled as a proper vertex coloring `G.Coloring γ`. -/
def IsFairTolerantColoringWith.toColoringOfBetaEqZero
    (hc : G.IsFairTolerantColoringWith c α β) (hβ : β = 0) : G.Coloring γ :=
  Coloring.mk c fun hadj ↦ hc.ne_of_adj_of_beta_eq_zero hβ hadj

@[simp, grind =] theorem IsFairTolerantColoringWith.toColoringOfBetaEqZero_apply
    (hc : G.IsFairTolerantColoringWith c α β) (hβ : β = 0) (v : V) :
    hc.toColoringOfBetaEqZero hβ v = c v := rfl

/-- Any FAT coloring with `β = 0` into `[Fintype γ]` witnesses `G.Colorable (Fintype.card γ)`. -/
theorem IsFairTolerantColoringWith.colorable_of_beta_eq_zero [Fintype γ]
    (hc : G.IsFairTolerantColoringWith c α β) (hβ : β = 0) : G.Colorable (Fintype.card γ) :=
  (hc.toColoringOfBetaEqZero hβ).colorable

/-- Any FAT coloring with `β = 0` into `[Fintype γ]` gives `G.chromaticNumber ≤ Fintype.card γ`. -/
theorem IsFairTolerantColoringWith.chromaticNumber_le_card_of_beta_eq_zero [Fintype γ]
    (hc : G.IsFairTolerantColoringWith c α β) (hβ : β = 0) : G.chromaticNumber ≤ Fintype.card γ :=
  (hc.colorable_of_beta_eq_zero hβ).chromaticNumber_le

/-- Every surjective edge-constant map on a locally finite graph is a FAT coloring with `(0, 1)`. -/
theorem isFairTolerantColoringWith_of_adj_imp_eq (hsurj : Surjective c)
    (hfin : ∀ v : V, (G.neighborSet v).Finite) (hadj : ∀ ⦃u w : V⦄, G.Adj u w → c u = c w) :
    G.IsFairTolerantColoringWith c 0 1 := by
  refine ⟨hsurj, ⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩, hfin, fun v r hne ↦ ?_, fun v ↦ ?_⟩
  · have hzero : G.neighborInterCard v (c ⁻¹' {r}) = 0 :=
      (neighborInterCard_eq_zero_iff (hfin v)).mpr <|
        Set.disjoint_left.mpr fun _ hw hvw ↦ hne ((hadj hvw).trans hw)
    simp [hzero]
  · have hall : G.neighborInterCard v (c ⁻¹' {c v}) = (G.neighborSet v).ncard :=
      (neighborInterCard_eq_ncard_neighborSet_iff (hfin v)).mpr fun _ hvw ↦ (hadj hvw).symm
    simp [hall]

/-- On any locally finite graph `G`, `G.connectedComponentMk` is a FAT coloring with `(0, 1)`. -/
theorem isFairTolerantColoringWith_connectedComponentMk
    (hfin : ∀ v : V, (G.neighborSet v).Finite) :
    G.IsFairTolerantColoringWith G.connectedComponentMk 0 1 :=
  isFairTolerantColoringWith_of_adj_imp_eq Quot.exists_rep hfin
    fun _ _ h ↦ ConnectedComponent.eq.mpr h.reachable

/-- For every finite simple graph `G`, `Nat.card G.ConnectedComponent ≤ G.fatChromaticNumber`. -/
theorem natCard_connectedComponent_le_fatChromaticNumber [Finite V] (G : SimpleGraph V) :
    Nat.card G.ConnectedComponent ≤ G.fatChromaticNumber := by
  have : Finite G.ConnectedComponent := Finite.of_surjective G.connectedComponentMk Quot.exists_rep
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  have hcol : G.IsFairTolerantColorable (Nat.card G.ConnectedComponent) := by
    rw [isFairTolerantColorable_iff_of_equiv (γ := G.ConnectedComponent)
      Nat.card_eq_fintype_card.symm]
    exact ⟨G.connectedComponentMk, 0, 1,
      isFairTolerantColoringWith_connectedComponentMk fun _ ↦ Set.toFinite _⟩
  exact hcol.le_fatChromaticNumber

/-- `Fintype.card` form of `SimpleGraph.natCard_connectedComponent_le_fatChromaticNumber`. -/
theorem card_connectedComponent_le_fatChromaticNumber [Finite V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] :
    Fintype.card G.ConnectedComponent ≤ G.fatChromaticNumber := by
  rw [← Nat.card_eq_fintype_card]; exact G.natCard_connectedComponent_le_fatChromaticNumber

/-- Every finite nonempty disconnected simple graph satisfies `1 < G.fatChromaticNumber`. -/
theorem one_lt_fatChromaticNumber_of_not_connected [Finite V] [Nonempty V] (hnot : ¬ G.Connected) :
    1 < G.fatChromaticNumber := by
  have hnot_pre : ¬ ∀ u w : V, G.Reachable u w := fun hpre ↦ hnot ⟨hpre⟩
  push Not at hnot_pre; obtain ⟨u, w, hnreach⟩ := hnot_pre
  have : Finite G.ConnectedComponent := Finite.of_surjective G.connectedComponentMk Quot.exists_rep
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  have : Nontrivial G.ConnectedComponent :=
    ⟨⟨G.connectedComponentMk u, G.connectedComponentMk w,
      fun heq ↦ hnreach (ConnectedComponent.eq.mp heq)⟩⟩
  have hgt : 1 < Nat.card G.ConnectedComponent := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  exact hgt.trans_le G.natCard_connectedComponent_le_fatChromaticNumber

/-- Converse at `β = 1`: any FAT coloring with `β = 1` is constant across edges. -/
theorem IsFairTolerantColoringWith.eq_of_adj_of_beta_eq_one
    (hc : G.IsFairTolerantColoringWith c α β) (hβ : β = 1) {u w : V} (hadj : G.Adj u w) :
    c u = c w := by
  have hsame : G.neighborInterCard u (c ⁻¹' {c u}) = (G.neighborSet u).ncard := by
    exact_mod_cast (by simpa [hβ] using hc.neighborInterCard_same u :
      (G.neighborInterCard u (c ⁻¹' {c u}) : ℝ) = ((G.neighborSet u).ncard : ℝ))
  exact ((neighborInterCard_eq_ncard_neighborSet_iff (hc.neighborSet_finite u)).mp hsame hadj).symm

/-- Any FAT coloring with `β = 1` is constant on connected components (along `G.Reachable`). -/
theorem IsFairTolerantColoringWith.eq_of_reachable_of_beta_eq_one
    (hc : G.IsFairTolerantColoringWith c α β) (hβ : β = 1) {u w : V} (hr : G.Reachable u w) :
    c u = c w := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (hc.eq_of_adj_of_beta_eq_one hβ hadj).trans ih

/-- On `[Finite V]`, any FAT coloring `c : V → γ` with `β = 1` uses at most
`Nat.card G.ConnectedComponent` colors. -/
theorem IsFairTolerantColoringWith.natCard_le_natCard_connectedComponent_of_beta_eq_one [Finite V]
    (hc : G.IsFairTolerantColoringWith c α β) (hβ : β = 1) :
    Nat.card γ ≤ Nat.card G.ConnectedComponent := by
  have : Finite G.ConnectedComponent := Finite.of_surjective G.connectedComponentMk Quot.exists_rep
  let cbar : G.ConnectedComponent → γ :=
    Quot.lift c fun _ _ hr ↦ hc.eq_of_reachable_of_beta_eq_one hβ hr
  exact Nat.card_le_card_of_surjective cbar fun r ↦
    let ⟨v, hv⟩ := hc.surjective r; ⟨G.connectedComponentMk v, hv⟩

/-- `Fintype.card` variant of `natCard_le_natCard_connectedComponent_of_beta_eq_one`. -/
theorem IsFairTolerantColoringWith.card_le_natCard_connectedComponent_of_beta_eq_one [Finite V]
    [Fintype γ] (hc : G.IsFairTolerantColoringWith c α β) (hβ : β = 1) :
    Fintype.card γ ≤ Nat.card G.ConnectedComponent := by
  rw [← Nat.card_eq_fintype_card]; exact hc.natCard_le_natCard_connectedComponent_of_beta_eq_one hβ

/-- On a connected graph `G`, any FAT coloring into `[Nontrivial γ]` has a bichromatic edge. -/
theorem IsFairTolerantColoringWith.exists_adj_ne_of_connected
    (hc : G.IsFairTolerantColoringWith c α β) (hG : G.Connected) [Nontrivial γ] :
    ∃ u w : V, G.Adj u w ∧ c u ≠ c w := by
  obtain ⟨r₁, r₂, hr⟩ := exists_pair_ne γ
  obtain ⟨v₁, hv₁⟩ := hc.surjective r₁; obtain ⟨v₂, hv₂⟩ := hc.surjective r₂
  have hne : c v₁ ≠ c v₂ := by rw [hv₁, hv₂]; exact hr
  clear hv₁ hv₂ hr r₁ r₂; obtain ⟨p⟩ := hG.preconnected v₁ v₂
  induction p with
  | nil => exact absurd rfl hne
  | @cons a b _ hadj _ ih =>
    by_cases hab : c a = c b
    · exact ih fun h ↦ hne (hab.trans h)
    · exact ⟨a, b, hadj, hab⟩

/-- On a connected graph `G`, any FAT coloring into `[Nontrivial γ]` satisfies `0 < α`. -/
theorem IsFairTolerantColoringWith.alpha_pos_of_connected
    (hc : G.IsFairTolerantColoringWith c α β) (hG : G.Connected) [Nontrivial γ] : 0 < α := by
  obtain ⟨u, w, hadj, hne⟩ := hc.exists_adj_ne_of_connected hG
  have hpos : 0 < G.neighborInterCard u (c ⁻¹' {c w}) :=
    (neighborInterCard_pos_iff (hc.neighborSet_finite u)).mpr ⟨w, rfl, hadj⟩
  have hpos_real : (0 : ℝ) < (G.neighborInterCard u (c ⁻¹' {c w}) : ℝ) := Nat.cast_pos.mpr hpos
  rw [hc.neighborInterCard_of_ne u (c w) hne] at hpos_real
  have hd_nonneg : (0 : ℝ) ≤ ((G.neighborSet u).ncard : ℝ) := Nat.cast_nonneg _
  nlinarith [hc.alpha_nonneg]

/-- On a connected graph `G` with `[Nontrivial γ]`, every vertex `v` has at least one neighbor in
every foreign color class `c ⁻¹' {r}` (`c v ≠ r`). -/
theorem IsFairTolerantColoringWith.pos_neighborInterCard_of_ne_of_connected
    (hc : G.IsFairTolerantColoringWith c α β) (hG : G.Connected) [Nontrivial γ] {v : V} {r : γ}
    (hne : c v ≠ r) : 0 < G.neighborInterCard v (c ⁻¹' {r}) := by
  obtain ⟨z, hz⟩ := hc.surjective r
  have hvz : v ≠ z := fun h ↦ hne (h ▸ hz)
  obtain ⟨p⟩ := hG.preconnected v z
  have hd_pos : 0 < (G.neighborSet v).ncard := by
    cases p with
    | nil => exact absurd rfl hvz
    | @cons _ w _ hadj _ => exact (Set.ncard_pos (hc.neighborSet_finite v)).mpr ⟨w, hadj⟩
  have hreal : (0 : ℝ) < (G.neighborInterCard v (c ⁻¹' {r}) : ℝ) := by
    rw [hc.neighborInterCard_of_ne v r hne]
    exact mul_pos (hc.alpha_pos_of_connected hG) (Nat.cast_pos.mpr hd_pos)
  exact Nat.cast_pos.mp hreal

/-- **Beers–Mulas pointwise connected degree bound**: for connected `G` and `c : V → γ` with
`[Fintype γ]`, `Fintype.card γ ≤ (G.neighborSet v).ncard + 1` for every `v : V`. -/
theorem IsFairTolerantColoringWith.card_le_ncard_neighborSet_add_one_of_connected [Fintype γ]
    (hc : G.IsFairTolerantColoringWith c α β) (hG : G.Connected) (v : V) :
    Fintype.card γ ≤ (G.neighborSet v).ncard + 1 := by
  classical
  by_cases hcard : Fintype.card γ ≤ 1
  · omega
  · have : Nontrivial γ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hsum := sum_neighborInterCard_preimage (hc.neighborSet_finite v) c
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (c v))] at hsum
    have hge : Fintype.card γ - 1 ≤
        ∑ r ∈ Finset.univ.erase (c v), G.neighborInterCard v (c ⁻¹' {r}) := by
      calc Fintype.card γ - 1
          = #(Finset.univ.erase (c v)) := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
        _ = ∑ _r ∈ Finset.univ.erase (c v), 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ r ∈ Finset.univ.erase (c v), G.neighborInterCard v (c ⁻¹' {r}) :=
            Finset.sum_le_sum fun r hr ↦
              hc.pos_neighborInterCard_of_ne_of_connected hG (Finset.mem_erase.mp hr).1.symm
    omega

/-- On any finite connected graph `G`, `G.fatChromaticNumber ≤ (G.neighborSet v).ncard + 1`. -/
theorem fatChromaticNumber_le_ncard_neighborSet_add_one_of_connected [Finite V] (hG : G.Connected)
    (v : V) : G.fatChromaticNumber ≤ (G.neighborSet v).ncard + 1 := by
  obtain ⟨c, α, β, hc⟩ := G.isFairTolerantColorable_fatChromaticNumber
  simpa using hc.card_le_ncard_neighborSet_add_one_of_connected hG v

/-- Degree form of `SimpleGraph.fatChromaticNumber_le_ncard_neighborSet_add_one_of_connected`. -/
theorem fatChromaticNumber_le_degree_add_one_of_connected [Finite V] (hG : G.Connected) (v : V)
    [Fintype (G.neighborSet v)] : G.fatChromaticNumber ≤ G.degree v + 1 := by
  simpa only [ncard_neighborSet] using
    fatChromaticNumber_le_ncard_neighborSet_add_one_of_connected hG v

/-- **Beers–Mulas minimum-degree bound**: for every finite connected simple graph `G`,
`G.fatChromaticNumber ≤ G.minDegree + 1`. -/
theorem fatChromaticNumber_le_minDegree_add_one_of_connected [Fintype V] [DecidableRel G.Adj]
    (hG : G.Connected) : G.fatChromaticNumber ≤ G.minDegree + 1 := by
  have : Nonempty V := hG.nonempty
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  rw [hv]; exact fatChromaticNumber_le_degree_add_one_of_connected hG v

end StructuralTheorems

/-! ### 4. Canonical Graphs and Beers–Mulas Trichotomy Witnesses -/

section CanonicalAndTrichotomy
variable {V : Type*}

/-- Exact FAT chromatic number of a finite edgeless graph:
`(⊥ : SimpleGraph V).fatChromaticNumber = Nat.card V`. -/
@[simp] theorem fatChromaticNumber_bot [Finite V] :
    (⊥ : SimpleGraph V).fatChromaticNumber = Nat.card V := by
  refine le_antisymm (⊥ : SimpleGraph V).fatChromaticNumber_le_natCard ?_
  let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
  exact IsFairTolerantColorable.le_fatChromaticNumber
    ⟨e, 0, 1, isFairTolerantColoringWith_of_adj_imp_eq e.surjective
      (fun _ ↦ Set.toFinite _) fun _ _ h ↦ False.elim h⟩

/-- `Fintype.card` form of `SimpleGraph.fatChromaticNumber_bot`. -/
theorem fatChromaticNumber_bot_fintype [Fintype V] :
    (⊥ : SimpleGraph V).fatChromaticNumber = Fintype.card V := by
  rw [fatChromaticNumber_bot, Nat.card_eq_fintype_card]

/-- Exact FAT chromatic number of a finite complete graph:
`(⊤ : SimpleGraph V).fatChromaticNumber = Nat.card V`. -/
@[simp] theorem fatChromaticNumber_top [Finite V] :
    (⊤ : SimpleGraph V).fatChromaticNumber = Nat.card V := by
  refine le_antisymm (⊤ : SimpleGraph V).fatChromaticNumber_le_natCard ?_
  set n := Nat.card V
  rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
  · rw [hn0]; exact Nat.zero_le _
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn_pos) with hn1 | hn2
    · have : Nonempty V := (Nat.card_pos_iff.mp hn_pos).1
      rw [← hn1]; exact (⊤ : SimpleGraph V).one_le_fatChromaticNumber
    · let e : V ≃ Fin n := Finite.equivFin V
      have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have hn_sub_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      have hα_mem : (1 : ℝ) / ((n : ℝ) - 1) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hn_sub_pos).mpr (by linarith)⟩
      have hdeg_top : ∀ v : V, ((⊤ : SimpleGraph V).neighborSet v).ncard = n - 1 := fun v ↦ by
        rw [neighborSet_top, Set.ncard_compl ({v} : Set V), Set.ncard_singleton]
      refine IsFairTolerantColorable.le_fatChromaticNumber
        ⟨e, 1 / ((n : ℝ) - 1), 0, e.surjective, hα_mem, ⟨le_rfl, zero_le_one⟩,
          fun _ ↦ Set.toFinite _, fun v r hne ↦ ?_, fun v ↦ ?_⟩
      · have hinter : (e ⁻¹' {r}) ∩ (⊤ : SimpleGraph V).neighborSet v = {e.symm r} := by
          ext w; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
            mem_neighborSet, top_adj, ne_eq]
          refine ⟨fun ⟨hw, _⟩ ↦ by rw [← hw, e.symm_apply_apply], fun hw ↦ ?_⟩
          subst hw; exact ⟨e.apply_symm_apply r, fun hv ↦ hne (by rw [hv, e.apply_symm_apply])⟩
        rw [neighborInterCard_def, hinter, Set.ncard_singleton, hdeg_top v, Nat.cast_one,
          Nat.cast_sub hn_pos, Nat.cast_one, one_div_mul_cancel hn_sub_pos.ne']
      · have hinter : (e ⁻¹' {e v}) ∩ (⊤ : SimpleGraph V).neighborSet v = ∅ := by
          ext w; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
            mem_neighborSet, top_adj, Set.mem_empty_iff_false, iff_false, not_and]
          exact fun hw hvw ↦ hvw (e.injective hw).symm
        rw [neighborInterCard_def, hinter]; simp

/-- `Fintype.card` form of `SimpleGraph.fatChromaticNumber_top`. -/
theorem fatChromaticNumber_top_fintype [Fintype V] :
    (⊤ : SimpleGraph V).fatChromaticNumber = Fintype.card V := by
  rw [fatChromaticNumber_top, Nat.card_eq_fintype_card]

/-- The $4$-vertex paw graph on `Fin 4`: a triangle on `{0, 1, 2}` together with the pendant edge
`{0, 3}`. Named `pendantTriangleGraph` to avoid colliding with `SimpleGraph.pawGraph` in
`PaperLib.Combinatorics.SimpleGraph.CoTreeBridge`. -/
def pendantTriangleGraph : SimpleGraph (Fin 4) :=
  fromEdgeSet (({s(0, 1), s(1, 2), s(0, 2), s(0, 3)} : Finset (Sym2 (Fin 4))) : Set (Sym2 (Fin 4)))

theorem pendantTriangleGraph_def :
    pendantTriangleGraph = fromEdgeSet
      (({s(0, 1), s(1, 2), s(0, 2), s(0, 3)} : Finset (Sym2 (Fin 4))) : Set (Sym2 (Fin 4))) := rfl

@[simp, grind =] theorem pendantTriangleGraph_adj (u v : Fin 4) :
    pendantTriangleGraph.Adj u v ↔
      s(u, v) ∈ ({s(0, 1), s(1, 2), s(0, 2), s(0, 3)} : Finset (Sym2 (Fin 4))) ∧ u ≠ v := by
  simp [pendantTriangleGraph_def, fromEdgeSet_adj]

/-- Decidable adjacency instance for `SimpleGraph.pendantTriangleGraph`. -/
instance instDecidableRelPendantTriangleGraphAdj : DecidableRel pendantTriangleGraph.Adj :=
  fun u v ↦ decidable_of_iff _ (pendantTriangleGraph_adj u v).symm

/-- The $4$-vertex paw graph `pendantTriangleGraph` is connected. -/
theorem connected_pendantTriangleGraph : pendantTriangleGraph.Connected := by
  have h0 : ∀ v : Fin 4, pendantTriangleGraph.Reachable 0 v := fun v ↦ by
    fin_cases v <;> first | exact Reachable.refl 0 | exact Adj.reachable (by decide)
  exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩

/-- The $4$-vertex paw graph `pendantTriangleGraph` has chromatic number `3`. -/
theorem chromaticNumber_pendantTriangleGraph : pendantTriangleGraph.chromaticNumber = 3 := by
  refine le_antisymm ?_ ?_
  · exact Colorable.chromaticNumber_le ⟨Coloring.mk (![0, 1, 2, 1] : Fin 4 → Fin 3) (by decide)⟩
  · have h01 : pendantTriangleGraph.Adj 0 1 := by decide
    have h12 : pendantTriangleGraph.Adj 1 2 := by decide
    have h20 : pendantTriangleGraph.Adj 2 0 := by decide
    exact Walk.three_le_chromaticNumber_of_odd_loop
      (Walk.cons h01 (Walk.cons h12 (Walk.cons h20 Walk.nil))) (show Odd 3 by decide)

/-- The $4$-vertex paw graph `pendantTriangleGraph` has FAT chromatic number `1` (`< 3`). -/
theorem fatChromaticNumber_pendantTriangleGraph :
    pendantTriangleGraph.fatChromaticNumber = 1 := by
  have h1 := pendantTriangleGraph.one_le_fatChromaticNumber
  have hdeg3 : pendantTriangleGraph.degree 3 = 1 := by decide
  have hle2 := fatChromaticNumber_le_degree_add_one_of_connected connected_pendantTriangleGraph 3
  have hnot2 : ¬ pendantTriangleGraph.IsFairTolerantColorable 2 := by
    rintro ⟨c, α, β, hc⟩
    have hncard3 : (pendantTriangleGraph.neighborSet 3).ncard = 1 := by
      rw [ncard_neighborSet, hdeg3]
    have hne : c 3 ≠ 1 - c 3 := (by decide : ∀ x : Fin 2, x ≠ 1 - x) (c 3)
    have hpos := hc.pos_neighborInterCard_of_ne_of_connected connected_pendantTriangleGraph hne
    have hle1 := neighborInterCard_le_ncard_neighborSet (hc.neighborSet_finite 3) (c ⁻¹' {1 - c 3})
    have hinter1 : pendantTriangleGraph.neighborInterCard 3 (c ⁻¹' {1 - c 3}) = 1 := by omega
    have hα1 : α = 1 := by
      have eq1 := hc.neighborInterCard_of_ne 3 (1 - c 3) hne
      rw [hinter1, hncard3, Nat.cast_one, mul_one] at eq1; exact eq1.symm
    have hrel := hc.beta_add_sub_one_mul_alpha_eq_one (v := 3) (by omega)
    rw [Nat.cast_ofNat, hα1] at hrel
    have hchr := hc.chromaticNumber_le_card_of_beta_eq_zero (by linarith)
    rw [Fintype.card_fin, chromaticNumber_pendantTriangleGraph] at hchr; norm_cast at hchr
  by_contra hne1
  have heq2 : pendantTriangleGraph.fatChromaticNumber = 2 := by omega
  exact hnot2 (heq2 ▸ pendantTriangleGraph.isFairTolerantColorable_fatChromaticNumber)

/-- Connected witness for `χ^FAT = χ`: `⊤` on `Fin 3` has `χ = 3` and `χ^FAT = 3`. -/
theorem fatChromaticNumber_trichotomy_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).Connected ∧ (⊤ : SimpleGraph (Fin 3)).chromaticNumber = 3 ∧
      (⊤ : SimpleGraph (Fin 3)).fatChromaticNumber = 3 := ⟨connected_top, by simp, by simp⟩

/-- Disconnected witness for `χ^FAT > χ`: `⊥` on `Fin 2` has `χ = 1` and `χ^FAT = 2`. -/
theorem fatChromaticNumber_trichotomy_bot_fin_two :
    ¬ (⊥ : SimpleGraph (Fin 2)).Connected ∧ (⊥ : SimpleGraph (Fin 2)).chromaticNumber = 1 ∧
      (⊥ : SimpleGraph (Fin 2)).fatChromaticNumber = 2 := by
  refine ⟨fun h ↦ ?_, chromaticNumber_bot, by simp⟩
  obtain ⟨p⟩ := h.preconnected 0 1; cases p with | cons hadj _ => exact hadj

private lemma connected_cycleGraph_six : (cycleGraph 6).Connected := by
  have h01 : (cycleGraph 6).Adj 0 1 := by decide
  have h12 : (cycleGraph 6).Adj 1 2 := by decide
  have h23 : (cycleGraph 6).Adj 2 3 := by decide
  have h05 : (cycleGraph 6).Adj 0 5 := by decide
  have h54 : (cycleGraph 6).Adj 5 4 := by decide
  have h0 : ∀ v : Fin 6, (cycleGraph 6).Reachable 0 v := fun v ↦ by
    fin_cases v
    · exact Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h01.reachable.trans (h12.reachable.trans h23.reachable)
    · exact h05.reachable.trans h54.reachable
    · exact h05.reachable
  exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩

/-- Exact FAT chromatic number of the $6$-cycle: `(cycleGraph 6).fatChromaticNumber = 3`. -/
theorem fatChromaticNumber_cycleGraph_six : (cycleGraph 6).fatChromaticNumber = 3 := by
  refine le_antisymm ?_ ?_
  · have hdeg0 : (cycleGraph 6).degree 0 = 2 := by decide
    have h := fatChromaticNumber_le_degree_add_one_of_connected connected_cycleGraph_six 0; omega
  · let c : Fin 6 → Fin 3 := fun v ↦ ⟨v.val % 3, Nat.mod_lt _ (by decide)⟩
    have hsurj : Surjective c := by decide
    have hdeg : ∀ v : Fin 6, (cycleGraph 6).degree v = 2 := by decide
    have hinter_ne : ∀ (v : Fin 6) (r : Fin 3), c v ≠ r →
        #(((cycleGraph 6).neighborFinset v).filter fun w ↦ c w = r) = 1 := by decide
    have hinter_same : ∀ v : Fin 6,
        #(((cycleGraph 6).neighborFinset v).filter fun w ↦ c w = c v) = 0 := by decide
    have hfilter_eq : ∀ (v : Fin 6) (r : Fin 3),
        (cycleGraph 6).neighborInterCard v (c ⁻¹' {r}) =
          #(((cycleGraph 6).neighborFinset v).filter fun w ↦ c w = r) := fun v r ↦ by
      rw [neighborInterCard_def, ← Set.ncard_coe_finset]
      congr 1; ext w; simp [mem_neighborFinset, and_comm]
    have hc : (cycleGraph 6).IsFairTolerantColoringWith c (1 / 2) 0 :=
      IsFairTolerantColoringWith.of_degree hsurj ⟨by norm_num, by norm_num⟩ ⟨le_rfl, zero_le_one⟩
        (fun v r hne ↦ by rw [hfilter_eq v r, hinter_ne v r hne, hdeg v]; norm_num)
        (fun v ↦ by rw [hfilter_eq v (c v), hinter_same v, hdeg v]; norm_num)
    exact IsFairTolerantColorable.le_fatChromaticNumber ⟨c, 1 / 2, 0, hc⟩

/-- Connected witness for `χ^FAT > χ`: `cycleGraph 6` has `χ = 2` and `χ^FAT = 3`. -/
theorem fatChromaticNumber_trichotomy_cycleGraph_six :
    (cycleGraph 6).Connected ∧ (cycleGraph 6).chromaticNumber = 2 ∧
      (cycleGraph 6).fatChromaticNumber = 3 :=
  ⟨connected_cycleGraph_six, chromaticNumber_cycleGraph_of_even 6 (by decide) (by decide),
    fatChromaticNumber_cycleGraph_six⟩

/-- **Beers–Mulas connected trichotomy**: there exist finite connected simple graphs `G₁, G₂, G₃`
with `χ^FAT(G₁) < χ(G₁)`, `χ^FAT(G₂) = χ(G₂)`, and `χ^FAT(G₃) > χ(G₃)`. -/
theorem exists_connected_fatChromaticNumber_trichotomy :
    ∃ (n₁ n₂ n₃ : ℕ) (G₁ : SimpleGraph (Fin n₁)) (G₂ : SimpleGraph (Fin n₂))
      (G₃ : SimpleGraph (Fin n₃)), G₁.Connected ∧ G₂.Connected ∧ G₃.Connected ∧
        G₁.fatChromaticNumber < G₁.chromaticNumber.toNat ∧
        G₂.fatChromaticNumber = G₂.chromaticNumber.toNat ∧
        G₃.fatChromaticNumber > G₃.chromaticNumber.toNat := by
  refine ⟨4, 3, 6, pendantTriangleGraph, ⊤, cycleGraph 6, connected_pendantTriangleGraph,
    fatChromaticNumber_trichotomy_top_fin_three.1,
    fatChromaticNumber_trichotomy_cycleGraph_six.1, ?_, ?_, ?_⟩
  · rw [fatChromaticNumber_pendantTriangleGraph, chromaticNumber_pendantTriangleGraph]; decide
  · rw [fatChromaticNumber_trichotomy_top_fin_three.2.2,
      fatChromaticNumber_trichotomy_top_fin_three.2.1]; decide
  · rw [fatChromaticNumber_trichotomy_cycleGraph_six.2.2,
      fatChromaticNumber_trichotomy_cycleGraph_six.2.1]; decide

/-- **Beers–Mulas trichotomy**: there exist finite nonempty simple graphs `G₁, G₂, G₃` with
`χ^FAT(G₁) < χ(G₁)`, `χ^FAT(G₂) = χ(G₂)`, and `χ^FAT(G₃) > χ(G₃)`. -/
theorem exists_fatChromaticNumber_trichotomy :
    ∃ (n₁ n₂ n₃ : ℕ) (_ : NeZero n₁) (_ : NeZero n₂) (_ : NeZero n₃)
      (G₁ : SimpleGraph (Fin n₁)) (G₂ : SimpleGraph (Fin n₂)) (G₃ : SimpleGraph (Fin n₃)),
      G₁.fatChromaticNumber < G₁.chromaticNumber.toNat ∧
        G₂.fatChromaticNumber = G₂.chromaticNumber.toNat ∧
        G₃.fatChromaticNumber > G₃.chromaticNumber.toNat := by
  refine ⟨4, 3, 2, inferInstance, inferInstance, inferInstance, pendantTriangleGraph, ⊤, ⊥,
    ?_, ?_, ?_⟩
  · rw [fatChromaticNumber_pendantTriangleGraph, chromaticNumber_pendantTriangleGraph]; decide
  · rw [fatChromaticNumber_trichotomy_top_fin_three.2.2,
      fatChromaticNumber_trichotomy_top_fin_three.2.1]; decide
  · rw [fatChromaticNumber_trichotomy_bot_fin_two.2.2,
      fatChromaticNumber_trichotomy_bot_fin_two.2.1]; decide

end CanonicalAndTrichotomy

end SimpleGraph
