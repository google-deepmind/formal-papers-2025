module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Khanna, "Transition Matrices between
   Plethystic Bases of Polysymmetric Functions via Bijective Methods", arXiv:2510.12723v1,
   https://arxiv.org/abs/2510.12723. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_12723.PSymBasis
public import Papers.arxiv_2510_12723.HEPMarked
public import Papers.arxiv_2510_12723.HEInEPlus
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Plethystic Bases of `PSymDeg` and Section 6 Expansion Helpers

Assembles the plethystic bases `basisH`, `basisE`, and `basisEPlus` of `PSymDeg R n` alongside
`basisP` over any `ℚ`-algebra `R`, and provides generic row-concatenation and coordinate-extraction
helpers for the Section 6 transition-matrix formulas of `arXiv:2510.12723v1`.

## Main declarations

- `Papers.arxiv_2510_12723.mulPolyComp`, `Papers.arxiv_2510_12723.concatRowComps`:
  multiplicity-sorted combination and row-scaled concatenation of polycompositions.
- `Papers.arxiv_2510_12723.span_evalType_eq_top_of_block_span`: generic span-transfer theorem
  from block expansions to `PSymDeg R n`.
- `Papers.arxiv_2510_12723.evalType_prod_sum_adams`,
  `Papers.arxiv_2510_12723.basis_repr_evalType_eq_sum_fiber`,
  `Papers.arxiv_2510_12723.basis_repr_evalType_eq_sum_equiv`: generic Section 6 fiber and
  bijection coordinate-extraction lemmas.
- `Papers.arxiv_2510_12723.span_evalType_H`, `Papers.arxiv_2510_12723.span_evalType_E`,
  `Papers.arxiv_2510_12723.span_evalType_EPlus`: spanning of `PSymDeg R n` over `[Algebra ℚ R]`.
- `Papers.arxiv_2510_12723.basisH`, `Papers.arxiv_2510_12723.basisE`,
  `Papers.arxiv_2510_12723.basisEPlus`: the `H`, `E`, and `E^+` `Module.Basis` objects of
  `PSymDeg R n` over any `[CommRing R] [Algebra ℚ R]`, with `@[simp]` evaluation lemmas and linear
  independence theorems.

## Source correspondence

Source file: `psymTM_draft7.tex`:
- Section 1.3 (lines 227, 248): spanning, linear independence, and bases `{H_τ}`, `{E_τ}`,
  `{E^+_τ}` of `PSym(n)` via `prop:P-H,P-E` and `prop:HinE+` (`basisP` in `PSymBasis.lean`).
- Section 6 (lines 1555–3139): product expansion `F_σ = ∏_{d^r ∈ σ} F_{d^r}` and coordinate
  collection over `τ ∈ Typ(n)`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2510_12723

open Finset

/-! ### Block Products, Concatenation, and Span Transfer -/

section ConcatAndSpan

private theorem evalComp_blocks_eq_prod {R : Type*} [CommRing R] (F : ℕ → PSym R)
    {n : ℕ} (δ : PolyComp n) :
    evalComp F δ = ∏ i : Fin δ.blocks.length, evalBlock F δ.blocks[i] := by
  rw [evalComp_def, ← List.ofFn_getElem_eq_map δ.blocks (evalBlock F), List.prod_ofFn]
  rfl

/-- Evaluate `evalComp F δ` as a finite product over block indices `Fin δ.blocks.length`. -/
theorem evalComp_eq_prod {R : Type*} [CommRing R] (F : ℕ → PSym R) {n : ℕ} (δ : PolyComp n) :
    evalComp F δ = ∏ i : Fin δ.blocks.length, evalBlock F δ.blocks[i] :=
  evalComp_blocks_eq_prod F δ

/-- Evaluate `evalType F τ` as a finite product over block indices of `τ`. -/
theorem evalType_eq_prod {R : Type*} [CommRing R] (F : ℕ → PSym R) {n : ℕ} (τ : PolyType n) :
    evalType F τ = ∏ i : Fin τ.toPolyComp.blocks.length, evalBlock F τ.toPolyComp.blocks[i] :=
  evalComp_blocks_eq_prod F τ.toPolyComp

/-- Every Adams-scaled evaluation `evalComp G (δ.adams r)` lies in the `R`-span of
`{evalType G τ : τ ∈ PolyType m}` when `d * r = m`. -/
theorem evalComp_adams_mem_span_evalType {R : Type*} [CommRing R] (G : ℕ → PSym R)
    {d : ℕ} (r : ℕ+) (δ : PolyComp d) {m : ℕ} (hm : d * (r : ℕ) = m) :
    evalComp G (δ.adams r) ∈
      Submodule.span R (Set.range (fun τ : PolyType m ↦ evalType G τ)) := by
  have hcast : (r : ℕ) * d = m := (mul_comm (r : ℕ) d).trans hm
  rw [← evalComp_cast G hcast (δ.adams r), evalComp_eq_evalType_psort]
  exact Submodule.subset_span ⟨psort ((δ.adams r).cast hcast), rfl⟩

private def polyTypeOfMultiset {n : ℕ} (M : Multiset PolyBlock)
    (hs : (M.map PolyBlock.size).sum = n) : PolyType n where
  toPolyComp :=
    { blocks := M.sort (· ≤ ·)
      mult_sorted := List.pairwise_map.mpr
        ((Multiset.pairwise_sort M (· ≤ ·)).imp fun h ↦ PolyBlock.mult_le_of_le h)
      sum_size := by rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.sort_eq, hs] }
  sorted := Multiset.pairwise_sort M (· ≤ ·)

private theorem evalType_mul_evalType {R : Type*} [CommRing R] (G : ℕ → PSym R)
    {m k : ℕ} (τ₁ : PolyType m) (τ₂ : PolyType k) :
    ∃ τ : PolyType (m + k), evalType G τ = evalType G τ₁ * evalType G τ₂ := by
  let M : Multiset PolyBlock :=
    (τ₁.toPolyComp.blocks : Multiset PolyBlock) + (τ₂.toPolyComp.blocks : Multiset PolyBlock)
  have hs : (M.map PolyBlock.size).sum = m + k := by
    simp [M, τ₁.toPolyComp.sum_size, τ₂.toPolyComp.sum_size]
  refine ⟨polyTypeOfMultiset M hs, ?_⟩
  rw [evalType_def, evalComp_def, evalType_def, evalComp_def, evalType_def, evalComp_def]
  change (((M.sort (· ≤ ·)).map (evalBlock G)).prod) =
    (τ₁.toPolyComp.blocks.map (evalBlock G)).prod *
      (τ₂.toPolyComp.blocks.map (evalBlock G)).prod
  rw [← List.prod_append, ← List.map_append]
  exact ((Multiset.coe_eq_coe.mp (Multiset.sort_eq M (· ≤ ·))).map (evalBlock G)).prod_eq

private theorem mul_mem_span_evalType {R : Type*} [CommRing R] (G : ℕ → PSym R)
    {m k : ℕ} {x y : PSym R}
    (hx : x ∈ Submodule.span R (Set.range (fun τ : PolyType m ↦ evalType G τ)))
    (hy : y ∈ Submodule.span R (Set.range (fun τ : PolyType k ↦ evalType G τ))) :
    x * y ∈ Submodule.span R (Set.range (fun τ : PolyType (m + k) ↦ evalType G τ)) := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ hx₁ hx₂ => rw [add_mul]; exact add_mem hx₁ hx₂
  | smul r _ _ hx₁ => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx₁
  | mem x hx' =>
    rcases hx' with ⟨τ₁, rfl⟩
    induction hy using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ hy₁ hy₂ => rw [mul_add]; exact add_mem hy₁ hy₂
    | smul r _ _ hy₁ => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hy₁
    | mem y hy' =>
      rcases hy' with ⟨τ₂, rfl⟩
      obtain ⟨τ, hτ⟩ := evalType_mul_evalType G τ₁ τ₂
      rw [← hτ]
      exact Submodule.subset_span ⟨τ, rfl⟩

private theorem list_prod_mem_span_evalType {R : Type*} [CommRing R] (F G : ℕ → PSym R)
    (hblock : ∀ b : PolyBlock,
      evalBlock F b ∈ Submodule.span R (Set.range (fun τ : PolyType b.size ↦ evalType G τ))) :
    ∀ l : List PolyBlock, (l.map (evalBlock F)).prod ∈
      Submodule.span R (Set.range (fun τ : PolyType (l.map PolyBlock.size).sum ↦ evalType G τ))
  | [] => by
    simp only [List.map_nil, List.prod_nil]
    exact Submodule.subset_span ⟨PolyType.empty, rfl⟩
  | b :: bs => by
    simp only [List.map_cons, List.prod_cons]
    exact mul_mem_span_evalType G (hblock b) (list_prod_mem_span_evalType F G hblock bs)

/-- If `F`-types span `PSymDeg R n`, `G` maps into `PSymDeg`, and each `F`-block lies in the
`R`-span of `G`-types of the same weighted size, then `G`-types span `PSymDeg R n`. -/
theorem span_evalType_eq_top_of_block_span {R : Type*} [CommRing R] (F G : ℕ → PSym R)
    (hG : ∀ d, G d ∈ PSymDeg R d)
    (hspanF : ∀ n, Submodule.span R (Set.range (fun τ : PolyType n ↦ evalType F τ)) = PSymDeg R n)
    (hblock : ∀ b : PolyBlock,
      evalBlock F b ∈ Submodule.span R (Set.range (fun τ : PolyType b.size ↦ evalType G τ)))
    (n : ℕ) :
    Submodule.span R (Set.range (fun τ : PolyType n ↦ evalType G τ)) = PSymDeg R n := by
  refine le_antisymm (Submodule.span_le.mpr fun _ ⟨τ, hτ⟩ ↦ hτ ▸ evalType_mem_PSymDeg hG τ) ?_
  rw [← hspanF n, Submodule.span_le]
  rintro _ ⟨τ, rfl⟩
  have hmem := list_prod_mem_span_evalType F G hblock τ.toPolyComp.blocks
  rw [← evalComp_def, ← evalType_def, τ.toPolyComp.sum_size] at hmem
  exact hmem

/-- Combine two polycompositions `δ₁ : PolyComp m₁` and `δ₂ : PolyComp m₂` with `m₁ + m₂ = d` into
a `PolyComp d` sorted by `PolyBlock.instLinearOrder`. -/
def mulPolyComp {m₁ m₂ d : ℕ} (hm : m₁ + m₂ = d) (δ₁ : PolyComp m₁) (δ₂ : PolyComp m₂) :
    PolyComp d where
  blocks := (δ₁.blocks ++ δ₂.blocks).mergeSort (· ≤ ·)
  mult_sorted := by
    rw [List.pairwise_map]
    exact ((δ₁.blocks ++ δ₂.blocks).sortedLE_mergeSort).pairwise.imp
      fun h ↦ PolyBlock.mult_le_of_le h
  sum_size := by
    have hp := List.mergeSort_perm (δ₁.blocks ++ δ₂.blocks) (· ≤ ·)
    rw [(hp.map PolyBlock.size).sum_eq, List.map_append, List.sum_append, δ₁.sum_size, δ₂.sum_size,
      hm]

theorem mulPolyComp_blocks_perm {m₁ m₂ d : ℕ} (hm : m₁ + m₂ = d)
    (δ₁ : PolyComp m₁) (δ₂ : PolyComp m₂) :
    (mulPolyComp hm δ₁ δ₂).blocks.Perm (δ₁.blocks ++ δ₂.blocks) :=
  List.mergeSort_perm (δ₁.blocks ++ δ₂.blocks) (· ≤ ·)

theorem mulPolyComp_blocks_coe {m₁ m₂ d : ℕ} (hm : m₁ + m₂ = d)
    (δ₁ : PolyComp m₁) (δ₂ : PolyComp m₂) :
    ((mulPolyComp hm δ₁ δ₂).blocks : Multiset PolyBlock) =
      (δ₁.blocks : Multiset PolyBlock) + (δ₂.blocks : Multiset PolyBlock) :=
  (Multiset.coe_eq_coe.mpr (mulPolyComp_blocks_perm hm δ₁ δ₂)).trans (Multiset.coe_add _ _)

@[simp]
theorem mulPolyComp_length {m₁ m₂ d : ℕ} (hm : m₁ + m₂ = d)
    (δ₁ : PolyComp m₁) (δ₂ : PolyComp m₂) :
    (mulPolyComp hm δ₁ δ₂).length = δ₁.length + δ₂.length := by
  rw [PolyComp.length_def, (mulPolyComp_blocks_perm hm δ₁ δ₂).length_eq, List.length_append]
  rfl

theorem evalComp_mulPolyComp {R : Type*} [CommRing R] (G : ℕ → PSym R)
    {m₁ m₂ d : ℕ} (hm : m₁ + m₂ = d) (δ₁ : PolyComp m₁) (δ₂ : PolyComp m₂) :
    evalComp G (mulPolyComp hm δ₁ δ₂) = evalComp G δ₁ * evalComp G δ₂ := by
  rw [evalComp_def, evalComp_def, evalComp_def,
    ((mulPolyComp_blocks_perm hm δ₁ δ₂).map (evalBlock G)).prod_eq,
    List.map_append, List.prod_append]

private theorem sum_fin_val_eq_coe_flatten {α ι : Type*} (l : List ι) (f : ι → List α) :
    ((l.flatMap f : List α) : Multiset α) =
      ((l : Multiset ι).map fun i ↦ (f i : Multiset α)).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons, ← Multiset.coe_add, ih]
    simp

/-- Concatenate and sort a row-indexed family `c i : PolyComp d_i` scaled by the block
multiplicities `r_i` of `σ`. -/
def concatRowComps {n : ℕ} (σ : PolyType n)
    (c : (i : Fin σ.toPolyComp.blocks.length) → PolyComp (σ.toPolyComp.blocks[i].deg : ℕ)) :
    PolyComp n where
  blocks :=
    ((List.ofFn fun i ↦ ((c i).adams σ.toPolyComp.blocks[i].mult).blocks).flatten).mergeSort
      (· ≤ ·)
  mult_sorted := by
    rw [List.pairwise_map]
    exact (((List.ofFn fun i ↦
      ((c i).adams σ.toPolyComp.blocks[i].mult).blocks).flatten).sortedLE_mergeSort).pairwise.imp
      fun h ↦ PolyBlock.mult_le_of_le h
  sum_size := by
    have hp := List.mergeSort_perm
      (List.ofFn fun i ↦ ((c i).adams σ.toPolyComp.blocks[i].mult).blocks).flatten (· ≤ ·)
    rw [(hp.map PolyBlock.size).sum_eq, List.map_flatten, List.sum_flatten, List.map_map,
      List.map_ofFn]
    have hof : (List.ofFn ((List.sum ∘ List.map PolyBlock.size) ∘ fun i ↦
        ((c i).adams σ.toPolyComp.blocks[i].mult).blocks)) =
        σ.toPolyComp.blocks.map PolyBlock.size := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      have hi' : i < σ.toPolyComp.blocks.length := by simpa using hi
      simp only [List.getElem_ofFn, List.getElem_map, Function.comp_apply]
      rw [((c ⟨i, hi'⟩).adams _).sum_size, PolyBlock.size_def, mul_comm]; rfl
    rw [hof, σ.toPolyComp.sum_size]

theorem concatRowComps_blocks_perm {n : ℕ} (σ : PolyType n)
    (c : (i : Fin σ.toPolyComp.blocks.length) → PolyComp (σ.toPolyComp.blocks[i].deg : ℕ)) :
    (concatRowComps σ c).blocks.Perm
      (List.ofFn fun i ↦ ((c i).adams σ.toPolyComp.blocks[i].mult).blocks).flatten :=
  List.mergeSort_perm
    (List.ofFn fun i ↦ ((c i).adams σ.toPolyComp.blocks[i].mult).blocks).flatten
    (fun a b : PolyBlock ↦ decide (a ≤ b))

theorem concatRowComps_blocks_coe {n : ℕ} (σ : PolyType n)
    (c : (i : Fin σ.toPolyComp.blocks.length) → PolyComp (σ.toPolyComp.blocks[i].deg : ℕ)) :
    ((concatRowComps σ c).blocks : Multiset PolyBlock) =
      ∑ i : Fin σ.toPolyComp.blocks.length,
        (((c i).adams σ.toPolyComp.blocks[i].mult).blocks : Multiset PolyBlock) := by
  rw [Multiset.coe_eq_coe.mpr (concatRowComps_blocks_perm σ c), List.flatten_eq_flatMap,
    List.ofFn_eq_map, List.flatMap_map, sum_fin_val_eq_coe_flatten, Finset.sum_eq_multiset_sum]
  congr 1

/-- Total block length of `concatRowComps σ c` equals the sum of row lengths `∑ i, (c i).length`. -/
theorem concatRowComps_length {n : ℕ} (σ : PolyType n)
    (c : (i : Fin σ.toPolyComp.blocks.length) → PolyComp (σ.toPolyComp.blocks[i].deg : ℕ)) :
    (concatRowComps σ c).length =
      ∑ i : Fin σ.toPolyComp.blocks.length, (c i).length := by
  have hcard := congrArg Multiset.card (concatRowComps_blocks_coe σ c)
  rw [Multiset.coe_card, ← PolyComp.length_def, Multiset.card_sum] at hcard
  refine hcard.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  simp [PolyComp.length_def]

/-- Sorting `concatRowComps σ c` yields `τ` iff the multiset of row blocks equals `τ.blocks`. -/
theorem psort_concatRowComps_eq_iff {n : ℕ} (σ τ : PolyType n)
    (c : (i : Fin σ.toPolyComp.blocks.length) → PolyComp (σ.toPolyComp.blocks[i].deg : ℕ)) :
    psort (concatRowComps σ c) = τ ↔
      (∑ i : Fin σ.toPolyComp.blocks.length,
        (((c i).adams σ.toPolyComp.blocks[i].mult).blocks : Multiset PolyBlock)) =
        (τ.toPolyComp.blocks : Multiset PolyBlock) := by
  rw [← concatRowComps_blocks_coe σ c, Multiset.coe_eq_coe]
  refine ⟨fun h ↦ (psort_perm _).symm.trans (h ▸ List.Perm.refl _), fun h ↦ ?_⟩
  exact PolyType.blocks_eq_of_perm ((psort_perm _).trans h)

/-- If `psort (concatRowComps σ c) = τ`, then the sum of row lengths equals `τ.length`. -/
theorem sum_length_eq_of_psort_concatRowComps {n : ℕ} {σ τ : PolyType n}
    {c : (i : Fin σ.toPolyComp.blocks.length) → PolyComp (σ.toPolyComp.blocks[i].deg : ℕ)}
    (h : psort (concatRowComps σ c) = τ) :
    (∑ i : Fin σ.toPolyComp.blocks.length, (c i).length) = τ.toPolyComp.length := by
  rw [← concatRowComps_length σ c, ← psort_length, h]

theorem evalComp_concatRowComps {R : Type*} [CommRing R] (G : ℕ → PSym R) {n : ℕ} (σ : PolyType n)
    (c : (i : Fin σ.toPolyComp.blocks.length) → PolyComp (σ.toPolyComp.blocks[i].deg : ℕ)) :
    evalComp G (concatRowComps σ c) =
      ∏ i : Fin σ.toPolyComp.blocks.length,
        evalComp G ((c i).adams σ.toPolyComp.blocks[i].mult) := by
  rw [evalComp_def, ((concatRowComps_blocks_perm σ c).map (evalBlock G)).prod_eq,
    List.map_flatten, List.prod_flatten, List.map_ofFn, List.map_ofFn, List.prod_ofFn]
  rfl

end ConcatAndSpan

/-! ### Coordinate Extraction and Section 6 Expansion Helpers -/

section CoordAndExpansion

/-- Extract the coordinate of `x` along `B` from a finite linear-combination identity in `M`. -/
theorem basis_repr_eq_of_sum {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Fintype ι] (B : Module.Basis ι R M) (x : M) (c : ι → R)
    (hx : x = ∑ τ : ι, c τ • B τ) (τ : ι) : B.repr x τ = c τ := by
  classical
  rw [hx, map_sum, Finsupp.finsetSum_apply]
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self_apply,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single τ (fun τ' _ hne ↦ ite_eq_right fun h ↦ hne h)
    (fun hnm ↦ absurd (mem_univ τ) hnm), ite_eq_left rfl]

/-- Extract the coordinate of `x : S` along a basis `B` of a submodule `S ≤ PSym R` from an
equality in `PSym R`. -/
theorem basis_repr_eq_of_eq_sum {R : Type*} [CommRing R] {S : Submodule R (PSym R)}
    {ι : Type*} [Fintype ι] (B : Module.Basis ι R S) (x : S) (c : ι → R)
    (hx : (x : PSym R) = ∑ τ : ι, c τ • (B τ : PSym R)) (τ : ι) :
    B.repr x τ = c τ := by
  refine basis_repr_eq_of_sum B x c (Subtype.ext ?_) τ
  simpa only [Submodule.coe_sum, SetLike.val_smul] using hx

/-- Lift a degree-indexed `evalType`-expansion `F d = ∑ a, w d a • evalType G (t d a)` to an
Adams-scaled block expansion `evalBlock F b`. -/
theorem evalBlock_eq_sum_of_eq_sum_evalType {R : Type*} [CommRing R] (F G : ℕ → PSym R)
    {idx : ℕ → Type*} [∀ d, Fintype (idx d)]
    (w : ∀ d, idx d → R) (t : ∀ d, idx d → PolyType d)
    (hgen : ∀ d : ℕ, F d = ∑ a : idx d, w d a • evalType G (t d a)) (b : PolyBlock) :
    evalBlock F b =
      ∑ a : idx (b.deg : ℕ), w b.deg a • evalComp G ((t b.deg a).toPolyComp.adams b.mult) := by
  rw [evalBlock_def, hgen (b.deg : ℕ), map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_smul, evalType_def, evalComp_adams]

/-- Lift a convolution split `F d = ∑ k ≤ d / 2, A (d - 2 * k) * adamsHom 2 (B k)` with
`evalType G`-expansions of `A` and `B` to an Adams-scaled block expansion of `evalBlock F b`
indexed by partition/index pairs. -/
theorem evalBlock_eq_sum_of_sum_mul_adamsTwo {R : Type*} [CommRing R] (F A B G : ℕ → PSym R)
    {idx₁ idx₂ : ℕ → Type*} [∀ d, Fintype (idx₁ d)] [∀ d, Fintype (idx₂ d)]
    (w₁ : ∀ d, idx₁ d → R) (t₁ : ∀ d, idx₁ d → PolyType d)
    (w₂ : ∀ d, idx₂ d → R) (t₂ : ∀ d, idx₂ d → PolyType d)
    (hsplit : ∀ d : ℕ,
      F d = ∑ k ∈ Finset.range (d / 2 + 1), A (d - 2 * k) * adamsHom 2 (B k))
    (hA : ∀ m : ℕ, A m = ∑ a : idx₁ m, w₁ m a • evalType G (t₁ m a))
    (hB : ∀ k : ℕ, B k = ∑ c : idx₂ k, w₂ k c • evalType G (t₂ k c)) (b : PolyBlock) :
    evalBlock F b =
      ∑ p : (Σ k : Fin ((b.deg : ℕ) / 2 + 1), idx₁ ((b.deg : ℕ) - 2 * k.1) × idx₂ k.1),
        (w₁ _ p.2.1 * w₂ _ p.2.2) • evalComp G ((mulPolyComp
          (by have := p.1.isLt; simp; omega :
            ((b.deg : ℕ) - 2 * p.1.1) + ((2 : ℕ+) : ℕ) * p.1.1 = (b.deg : ℕ))
          (t₁ _ p.2.1).toPolyComp ((t₂ _ p.2.2).toPolyComp.adams 2)).adams b.mult) := by
  rw [evalBlock_def, hsplit (b.deg : ℕ),
    ← Fin.sum_univ_eq_sum_range (fun k ↦ A ((b.deg : ℕ) - 2 * k) * adamsHom 2 (B k)),
    map_sum, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hA ((b.deg : ℕ) - 2 * k.1), hB k.1, map_sum, Finset.sum_mul_sum, ← Fintype.sum_prod_type',
    map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [evalType_def, evalType_def, map_smul, ← evalComp_adams, smul_mul_smul_comm,
    ← evalComp_mulPolyComp G (by have := k.isLt; simp; omega :
      ((b.deg : ℕ) - 2 * k.1) + ((2 : ℕ+) : ℕ) * k.1 = (b.deg : ℕ))
      (t₁ _ p.1).toPolyComp ((t₂ _ p.2).toPolyComp.adams 2),
    map_smul, ← evalComp_adams]

/-- Expand `evalType F σ` into a `PolyType n`-sum of fiber sums whenever every block `evalBlock F b`
admits an Adams-scaled `G`-expansion. -/
theorem evalType_prod_sum_adams {R : Type*} [CommRing R] (F G : ℕ → PSym R)
    {idx : ℕ → Type*} [∀ d, Fintype (idx d)]
    (w : ∀ d, idx d → R) (comp : ∀ d, idx d → PolyComp d)
    (hblock : ∀ b : PolyBlock, evalBlock F b =
      ∑ a : idx b.deg, w b.deg a • evalComp G ((comp b.deg a).adams b.mult))
    {n : ℕ} (σ : PolyType n) :
    evalType F σ = ∑ τ : PolyType n,
      (∑ f : { f : (i : Fin σ.toPolyComp.blocks.length) →
          idx (σ.toPolyComp.blocks[i].deg : ℕ) //
          psort (concatRowComps σ fun i ↦ comp _ (f i)) = τ },
        ∏ i : Fin σ.toPolyComp.blocks.length, w _ (f.1 i)) • evalType G τ := by
  classical
  rw [evalType_eq_prod]
  simp_rw [hblock]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  have hterm (f : (i : Fin σ.toPolyComp.blocks.length) →
      idx (σ.toPolyComp.blocks[i].deg : ℕ)) :
      (∏ i : Fin σ.toPolyComp.blocks.length,
        w _ (f i) • evalComp G ((comp _ (f i)).adams σ.toPolyComp.blocks[i].mult)) =
      (∏ i : Fin σ.toPolyComp.blocks.length, w _ (f i)) •
        evalType G (psort (concatRowComps σ fun i ↦ comp _ (f i))) := by
    rw [Finset.prod_smul, ← evalComp_concatRowComps G σ (fun i ↦ comp _ (f i)),
      evalComp_eq_evalType_psort]
  simp_rw [hterm]
  rw [← Fintype.sum_fiberwise (fun f ↦ psort (concatRowComps σ fun i ↦ comp _ (f i)))]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun f _ ↦ by rw [f.2]

/-- Variant of `evalType_prod_sum_adams` taking a generator expansion
`F d = ∑ a, w d a • evalType G (t d a)`. -/
theorem evalType_prod_sum_evalType {R : Type*} [CommRing R] (F G : ℕ → PSym R)
    {idx : ℕ → Type*} [∀ d, Fintype (idx d)]
    (w : ∀ d, idx d → R) (t : ∀ d, idx d → PolyType d)
    (hgen : ∀ d : ℕ, F d = ∑ a : idx d, w d a • evalType G (t d a))
    {n : ℕ} (σ : PolyType n) :
    evalType F σ = ∑ τ : PolyType n,
      (∑ f : { f : (i : Fin σ.toPolyComp.blocks.length) →
          idx (σ.toPolyComp.blocks[i].deg : ℕ) //
          psort (concatRowComps σ fun i ↦ (t _ (f i)).toPolyComp) = τ },
        ∏ i : Fin σ.toPolyComp.blocks.length, w _ (f.1 i)) • evalType G τ :=
  evalType_prod_sum_adams F G w (fun d a ↦ (t d a).toPolyComp)
    (evalBlock_eq_sum_of_eq_sum_evalType F G w t hgen) σ

/-- Extract the coordinate of `evalType F σ` in any `G`-type basis `BG` directly as a fiber sum. -/
theorem basis_repr_evalType_eq_sum_fiber {R : Type*} [CommRing R] {F G : ℕ → PSym R}
    (hF : ∀ d, F d ∈ PSymDeg R d) {n : ℕ} (BG : Module.Basis (PolyType n) R (PSymDeg R n))
    (hBG : ∀ τ : PolyType n, (BG τ : PSym R) = evalType G τ)
    {idx : ℕ → Type*} [∀ d, Fintype (idx d)]
    (w : ∀ d, idx d → R) (comp : ∀ d, idx d → PolyComp d)
    (hblock : ∀ b : PolyBlock, evalBlock F b =
      ∑ a : idx b.deg, w b.deg a • evalComp G ((comp b.deg a).adams b.mult))
    (σ τ : PolyType n) :
    BG.repr ⟨evalType F σ, evalType_mem_PSymDeg hF σ⟩ τ =
      ∑ f : { f : (i : Fin σ.toPolyComp.blocks.length) →
          idx (σ.toPolyComp.blocks[i].deg : ℕ) //
          psort (concatRowComps σ fun i ↦ comp _ (f i)) = τ },
        ∏ i : Fin σ.toPolyComp.blocks.length, w _ (f.1 i) := by
  refine basis_repr_eq_of_eq_sum BG ⟨evalType F σ, evalType_mem_PSymDeg hF σ⟩
    (fun τ' ↦ ∑ f : { f : (i : Fin σ.toPolyComp.blocks.length) →
        idx (σ.toPolyComp.blocks[i].deg : ℕ) //
        psort (concatRowComps σ fun i ↦ comp _ (f i)) = τ' },
      ∏ i : Fin σ.toPolyComp.blocks.length, w _ (f.1 i)) ?_ τ
  change evalType F σ = _
  rw [evalType_prod_sum_adams F G w comp hblock σ]
  exact Finset.sum_congr rfl fun τ' _ ↦ by rw [hBG τ']

/-- Extract the coordinate of `evalType F σ` in `BG` transported along a fiber equivalence `e`. -/
theorem basis_repr_evalType_eq_sum_equiv {R : Type*} [CommRing R] {F G : ℕ → PSym R}
    (hF : ∀ d, F d ∈ PSymDeg R d) {n : ℕ} (BG : Module.Basis (PolyType n) R (PSymDeg R n))
    (hBG : ∀ τ : PolyType n, (BG τ : PSym R) = evalType G τ)
    {idx : ℕ → Type*} [∀ d, Fintype (idx d)]
    (w : ∀ d, idx d → R) (comp : ∀ d, idx d → PolyComp d)
    (hblock : ∀ b : PolyBlock, evalBlock F b =
      ∑ a : idx b.deg, w b.deg a • evalComp G ((comp b.deg a).adams b.mult))
    (σ τ : PolyType n) {T : Type*} [Fintype T]
    (e : T ≃ { f : (i : Fin σ.toPolyComp.blocks.length) →
        idx (σ.toPolyComp.blocks[i].deg : ℕ) //
        psort (concatRowComps σ fun i ↦ comp _ (f i)) = τ }) :
    BG.repr ⟨evalType F σ, evalType_mem_PSymDeg hF σ⟩ τ =
      ∑ t : T, ∏ i : Fin σ.toPolyComp.blocks.length, w _ ((e t).1 i) := by
  rw [basis_repr_evalType_eq_sum_fiber hF BG hBG w comp hblock σ τ]
  exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm

/-- Unit-weight specialization of `basis_repr_evalType_eq_sum_equiv` returning `Fintype.card T`. -/
theorem basis_repr_evalType_eq_card_equiv {R : Type*} [CommRing R] {F G : ℕ → PSym R}
    (hF : ∀ d, F d ∈ PSymDeg R d) {n : ℕ} (BG : Module.Basis (PolyType n) R (PSymDeg R n))
    (hBG : ∀ τ : PolyType n, (BG τ : PSym R) = evalType G τ)
    {idx : ℕ → Type*} [∀ d, Fintype (idx d)]
    (comp : ∀ d, idx d → PolyComp d)
    (hblock : ∀ b : PolyBlock, evalBlock F b =
      ∑ a : idx b.deg, evalComp G ((comp b.deg a).adams b.mult))
    (σ τ : PolyType n) {T : Type*} [Fintype T]
    (e : T ≃ { f : (i : Fin σ.toPolyComp.blocks.length) →
        idx (σ.toPolyComp.blocks[i].deg : ℕ) //
        psort (concatRowComps σ fun i ↦ comp _ (f i)) = τ }) :
    BG.repr ⟨evalType F σ, evalType_mem_PSymDeg hF σ⟩ τ = (Fintype.card T : R) := by
  rw [basis_repr_evalType_eq_sum_equiv hF BG hBG (fun _ _ ↦ (1 : R)) comp
    (fun b ↦ by simpa using hblock b) σ τ e]
  simp

end CoordAndExpansion

/-! ### Plethystic Bases `H`, `E`, and `E^+` over `ℚ`-Algebras -/

section QAlgebra

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Over a `ℚ`-algebra `R`, `{H_τ : τ ∈ PolyType n}` spans `PSymDeg R n`. -/
theorem span_evalType_H (n : ℕ) :
    Submodule.span R (Set.range (fun τ : PolyType n ↦ evalType (HGen R) τ)) = PSymDeg R n :=
  span_evalType_eq_top_of_block_span (PGen R) (HGen R) HGen_mem_PSymDeg (span_evalType_P R)
    (fun b ↦ by
      rw [evalBlock_PGen_eq_sum_squarefree_lastSize_HGen R b]
      exact Submodule.sum_mem _ fun δ _ ↦ Submodule.smul_mem _ _
        (evalComp_adams_mem_span_evalType (HGen R) b.mult δ.1 rfl)) n

/-- Over a `ℚ`-algebra `R`, `{E_τ : τ ∈ PolyType n}` spans `PSymDeg R n`. -/
theorem span_evalType_E (n : ℕ) :
    Submodule.span R (Set.range (fun τ : PolyType n ↦ evalType (EGen R) τ)) = PSymDeg R n :=
  span_evalType_eq_top_of_block_span (PGen R) (EGen R) EGen_mem_PSymDeg (span_evalType_P R)
    (fun b ↦ by
      rw [evalBlock_PGen_eq_sum_squarefree_lastSize_EGen R b]
      exact Submodule.sum_mem _ fun δ _ ↦ Submodule.smul_mem _ _
        (evalComp_adams_mem_span_evalType (EGen R) b.mult δ.1 rfl)) n

/-- Over a `ℚ`-algebra `R`, `{E^+_τ : τ ∈ PolyType n}` spans `PSymDeg R n`. -/
theorem span_evalType_EPlus (n : ℕ) :
    Submodule.span R (Set.range (fun τ : PolyType n ↦ evalType (EPlusGen R) τ)) = PSymDeg R n :=
  span_evalType_eq_top_of_block_span (HGen R) (EPlusGen R) EPlusGen_mem_PSymDeg
    (span_evalType_H R) (fun b ↦ by
      rw [evalBlock_HGen_eq_sum_dyadicPrime_EPlusGen R b]
      exact Submodule.sum_mem _ fun δ _ ↦
        evalComp_adams_mem_span_evalType (EPlusGen R) b.mult δ.1 rfl) n

private noncomputable def basisOfSpanEvalType (F : ℕ → PSym R) (hF : ∀ d, F d ∈ PSymDeg R d)
    (hspan : ∀ n, Submodule.span R (Set.range (fun τ : PolyType n ↦ evalType F τ)) = PSymDeg R n)
    (n : ℕ) : Module.Basis (PolyType n) R (PSymDeg R n) := by
  classical
  exact if hnt : Nontrivial R then
    basisOfTopLeSpanOfCardEqFinrank
      (fun τ : PolyType n ↦ ⟨evalType F τ, evalType_mem_PSymDeg hF τ⟩)
      ((Submodule.span_range_subtype_eq_top_iff (PSymDeg R n)
        (fun τ ↦ evalType_mem_PSymDeg hF τ)).mpr (hspan n)).ge
      (Module.finrank_eq_card_basis (basisP R n)).symm
  else
    have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hnt
    Module.Basis.mk
      linearIndependent_of_subsingleton
      ((Submodule.span_range_subtype_eq_top_iff (PSymDeg R n)
        (fun τ ↦ evalType_mem_PSymDeg hF τ)).mpr (hspan n)).ge

private theorem basisOfSpanEvalType_apply (F : ℕ → PSym R) (hF : ∀ d, F d ∈ PSymDeg R d)
    (hspan : ∀ n, Submodule.span R (Set.range (fun τ : PolyType n ↦ evalType F τ)) = PSymDeg R n)
    {n : ℕ} (τ : PolyType n) :
    ((basisOfSpanEvalType R F hF hspan n τ : PSymDeg R n) : PSym R) = evalType F τ := by
  classical
  dsimp only [basisOfSpanEvalType]
  split_ifs
  · simp [coe_basisOfTopLeSpanOfCardEqFinrank]
  · simp [Module.Basis.coe_mk]

omit [Algebra ℚ R] in
private theorem linearIndependent_of_basisEvalType (F : ℕ → PSym R)
    {n : ℕ} (B : Module.Basis (PolyType n) R (PSymDeg R n))
    (hB : ∀ τ : PolyType n, (B τ : PSym R) = evalType F τ) :
    LinearIndependent R (fun τ : PolyType n ↦ evalType F τ) := by
  have hli := B.linearIndependent.map' (PSymDeg R n).subtype (Submodule.ker_subtype _)
  rwa [show ((PSymDeg R n).subtype ∘ ⇑B) = fun τ ↦ evalType F τ from funext hB] at hli

/-- The complete homogeneous basis `(H_τ)_{τ ∈ PolyType n}` of `PSymDeg R n` over any
`ℚ`-algebra `R`. -/
noncomputable def basisH (n : ℕ) : Module.Basis (PolyType n) R (PSymDeg R n) :=
  basisOfSpanEvalType R (HGen R) HGen_mem_PSymDeg (span_evalType_H R) n

@[simp]
theorem basisH_apply {n : ℕ} (τ : PolyType n) :
    (basisH R n τ : PSym R) = evalType (HGen R) τ :=
  basisOfSpanEvalType_apply R (HGen R) HGen_mem_PSymDeg (span_evalType_H R) τ

/-- Over a `ℚ`-algebra `R`, `{H_τ : τ ∈ PolyType n}` is `R`-linearly independent. -/
theorem linearIndependent_evalType_H (n : ℕ) :
    LinearIndependent R (fun τ : PolyType n ↦ evalType (HGen R) τ) :=
  linearIndependent_of_basisEvalType R (HGen R) (basisH R n) (basisH_apply R)

/-- The signed elementary basis `(E_τ)_{τ ∈ PolyType n}` of `PSymDeg R n` over any
`ℚ`-algebra `R`. -/
noncomputable def basisE (n : ℕ) : Module.Basis (PolyType n) R (PSymDeg R n) :=
  basisOfSpanEvalType R (EGen R) EGen_mem_PSymDeg (span_evalType_E R) n

@[simp]
theorem basisE_apply {n : ℕ} (τ : PolyType n) :
    (basisE R n τ : PSym R) = evalType (EGen R) τ :=
  basisOfSpanEvalType_apply R (EGen R) EGen_mem_PSymDeg (span_evalType_E R) τ

/-- Over a `ℚ`-algebra `R`, `{E_τ : τ ∈ PolyType n}` is `R`-linearly independent. -/
theorem linearIndependent_evalType_E (n : ℕ) :
    LinearIndependent R (fun τ : PolyType n ↦ evalType (EGen R) τ) :=
  linearIndependent_of_basisEvalType R (EGen R) (basisE R n) (basisE_apply R)

/-- The unsigned elementary basis `(E^+_τ)_{τ ∈ PolyType n}` of `PSymDeg R n` over any
`ℚ`-algebra `R`. -/
noncomputable def basisEPlus (n : ℕ) : Module.Basis (PolyType n) R (PSymDeg R n) :=
  basisOfSpanEvalType R (EPlusGen R) EPlusGen_mem_PSymDeg (span_evalType_EPlus R) n

@[simp]
theorem basisEPlus_apply {n : ℕ} (τ : PolyType n) :
    (basisEPlus R n τ : PSym R) = evalType (EPlusGen R) τ :=
  basisOfSpanEvalType_apply R (EPlusGen R) EPlusGen_mem_PSymDeg (span_evalType_EPlus R) τ

/-- Over a `ℚ`-algebra `R`, `{E^+_τ : τ ∈ PolyType n}` is `R`-linearly independent. -/
theorem linearIndependent_evalType_EPlus (n : ℕ) :
    LinearIndependent R (fun τ : PolyType n ↦ evalType (EPlusGen R) τ) :=
  linearIndependent_of_basisEvalType R (EPlusGen R) (basisEPlus R n) (basisEPlus_apply R)

end QAlgebra

end Papers.arxiv_2510_12723
