module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Cornillault, Samuel Belliard,
   "Modified rational six vertex model on a rectangular lattice : new formula, homogeneous and
   thermodynamic limits", arXiv:2509.11797, https://arxiv.org/abs/2509.11797v3, DOI:
   https://doi.org/10.21468/SciPostPhys.20.3.076. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2509_11797.LatticeModel

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Lattice Reductions, Transposition Duality, and Sequential Cobounded Limits

This module establishes the zero-size base cases, row-column transposition duality, column
permutation symmetry, single-parameter polynomiality, and single-step and sequential cobounded
asymptotic reductions of the inhomogeneous modified rational six-vertex (MR6V) partition function
`partitionFn` under standard Lean axioms:

1. Zero-size base cases (`partitionFn_zero_left` and `partitionFn_zero_right`), proved from a
   factorwise trace formula on `LatticeTensor n m`.
2. Row-column swap duality (`partitionFn_swap_duality`) relating `Z_{nm}(ū | v̄ | B | Ĉ)` to
   `Z_{mn}(-v̄ | -ū | Ĉ | B)` via commutation of vertex `R`-operators on disjoint row/column pairs
   and `Equiv.sumComm` tensor reindexing, yielding column-parameter permutation symmetry
   (`partitionFn_perm_cols`).
3. Single-vertex `R`-matrix asymptotics along `Bornology.cobounded ℂ`, exact polynomiality of degree
   at most `m` (and leading `z^m` coefficient) of `partitionFn` in an added row parameter, one-step
   row and column cobounded limits, and multi-step sequential cobounded reductions from a square
   lattice `Z_{mm}` or `Z_{nn}` down to a rectangular lattice `Z_{nm}`.

Exact Korepin pinching recursions for rank-one boundary twists are formalized in
`Papers.arxiv_2509_11797.LatticePinching`.

## Main declarations

- `trace_fullTwistOp`, `partitionFn_zero_left`, `partitionFn_zero_right`: factorwise trace of
  `fullTwistOp` and zero-row / zero-column evaluations of `partitionFn`.
- `partitionFn_swap_duality`, `partitionFn_perm_cols`: row-column transposition duality and column
  spectral-parameter permutation symmetry.
- `tendsto_rMatrix2_row_cobounded`, `tendsto_rMatrix2_col_cobounded`: single-site `R`-matrix
  cobounded limits.
- `exists_poly_partitionFn_cons`, `exists_poly_partitionFn_snoc`,
  `tendsto_partitionFn_cons_row`, `tendsto_partitionFn_snoc_row`,
  `tendsto_partitionFn_cons_col`, `tendsto_partitionFn_snoc_col`: polynomiality in a single
  inhomogeneity parameter and one-step asymptotic row/column removal limits.
- `extendFinLe`, `SeqCoboundedTendsto`, `seqCoboundedLim`,
  `seqCoboundedTendsto_mul_partitionFn_row_le`, `seqCoboundedTendsto_partitionFn_row_le`,
  `partitionFn_eq_seqCoboundedLim_row_le`, `seqCoboundedTendsto_mul_partitionFn_col_le`,
  `seqCoboundedTendsto_partitionFn_col_le`, `partitionFn_eq_seqCoboundedLim_col_le`: multi-step
  sequential cobounded reductions from square to rectangular lattices.

## Source correspondence

- Section 1.1 (`\label{defZ1}`, line 361 of `arXiv:2509.11797`): `partitionFn_zero_left`,
  `partitionFn_zero_right`, `partitionFn_swap_duality`, `partitionFn_perm_cols`,
  `exists_poly_partitionFn_cons`, `exists_poly_partitionFn_snoc`.
- Section 1.3 (`\label{defZt}`, lines 440–454 of `arXiv:2509.11797`):
  `tendsto_rMatrix2_row_cobounded`, `tendsto_rMatrix2_col_cobounded`,
  `tendsto_partitionFn_cons_row`, `tendsto_partitionFn_snoc_row`,
  `tendsto_partitionFn_cons_col`, `tendsto_partitionFn_snoc_col`,
  `seqCoboundedTendsto_partitionFn_row_le`, `partitionFn_eq_seqCoboundedLim_row_le`,
  `seqCoboundedTendsto_partitionFn_col_le`, `partitionFn_eq_seqCoboundedLim_col_le`.

## Formalization Notes

None.
-/

public section

open scoped TensorProduct Topology

namespace Papers.arxiv_2509_11797

/-! ### Section 1: Factorwise trace and zero-size base cases -/

private lemma fullTwistOp_eq_map {n m : ℕ} (B Chat : Matrix (Fin 2) (Fin 2) ℂ) :
    fullTwistOp (n := n) (m := m) B Chat =
      PiTensorProduct.map (Sum.elim (fun _ ↦ B.toLin') (fun _ ↦ Chat.toLin')) := rfl

private lemma rowTransferOp_eq_foldr {n m : ℕ} (c : ℂ) (i : Fin n) (ui : ℂ) (v : Fin m → ℂ) :
    rowTransferOp c i ui v =
      (List.finRange m).foldr (fun j acc ↦ vertexROp c i j (ui - v j) ∘ₗ acc) LinearMap.id := rfl

private lemma slotSwapOp_eq_slotPermOp {n m : ℕ} (i : Fin n) (j : Fin m) :
    slotSwapOp i j = slotPermOp (Sum.inl i) (Sum.inr j) := rfl

private lemma vertexROp_eq_slotROp {n m : ℕ} (c : ℂ) (i : Fin n) (j : Fin m) (x : ℂ) :
    vertexROp c i j x = slotROp c (Sum.inl i) (Sum.inr j) x := rfl

private lemma foldr_comp_eq_list_prod {M α : Type*} [AddCommMonoid M] [Module ℂ M]
    (f : α → Module.End ℂ M) (l : List α) :
    l.foldr (fun a acc ↦ f a ∘ₗ acc) LinearMap.id = (l.map f).prod := by
  induction l with
  | nil => rfl
  | cons a tl ih => rw [List.foldr_cons, List.map_cons, List.prod_cons, ih]; rfl

private lemma linearEquiv_conj_mul {M₁ M₂ : Type*} [AddCommMonoid M₁] [AddCommMonoid M₂]
    [Module ℂ M₁] [Module ℂ M₂] (E : M₁ ≃ₗ[ℂ] M₂) (A B : Module.End ℂ M₁) :
    E.conj (A * B) = E.conj A * E.conj B := by
  ext x; simp [LinearEquiv.conj_apply]

private lemma linearEquiv_conj_list_prod {M₁ M₂ : Type*} [AddCommMonoid M₁] [AddCommMonoid M₂]
    [Module ℂ M₁] [Module ℂ M₂] (E : M₁ ≃ₗ[ℂ] M₂) (l : List (Module.End ℂ M₁)) :
    E.conj l.prod = (l.map E.conj).prod := by
  induction l with
  | nil => ext x; simp [LinearEquiv.conj_apply]
  | cons A tl ih => rw [List.map_cons, List.prod_cons, List.prod_cons, linearEquiv_conj_mul, ih]

private lemma trace_piTensorProduct_map_toLin' {ι : Type*} [Fintype ι]
    (M : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    LinearMap.trace ℂ (⨂[ℂ] _ : ι, SpinSpace)
        (PiTensorProduct.map fun k ↦ (M k).toLin') =
      ∏ k : ι, (M k).trace := by
  classical
  let b : Module.Basis (ι → Fin 2) ℂ (⨂[ℂ] _ : ι, SpinSpace) :=
    Basis.piTensorProduct fun _ ↦ Pi.basisFun ℂ (Fin 2)
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  have hdiag : ∀ σ : ι → Fin 2,
      LinearMap.toMatrix b b (PiTensorProduct.map fun k ↦ (M k).toLin') σ σ =
        ∏ k : ι, M k (σ k) (σ k) := fun σ ↦ by
    rw [LinearMap.toMatrix_apply]
    change PiTensorProduct.piFunEquiv (fun _ : ι ↦ Fin 2)
        ((PiTensorProduct.map fun k ↦ (M k).toLin') (b σ)) σ = _
    rw [Basis.piTensorProduct_apply, PiTensorProduct.map_tprod,
      PiTensorProduct.piFunEquiv_tprod_apply]
    exact Finset.prod_congr rfl fun k _ ↦ by simp [Pi.basisFun_apply, Matrix.toLin'_apply]
  simp_rw [Matrix.diag_apply, hdiag]
  let g : ι → Fin 2 → ℂ := fun k s ↦ M k s s
  exact (Fintype.prod_sum g).symm.trans
    (Finset.prod_congr rfl fun k _ ↦ by simp [g, Matrix.trace, Matrix.diag])

/-- The trace of the factorwise boundary twist operator `fullTwistOp B Chat` on
`LatticeTensor n m` equals `B.trace ^ n * Chat.trace ^ m`. -/
theorem trace_fullTwistOp {n m : ℕ} (B Chat : Matrix (Fin 2) (Fin 2) ℂ) :
    LinearMap.trace ℂ (LatticeTensor n m) (fullTwistOp B Chat) =
      B.trace ^ n * Chat.trace ^ m := by
  have hmap : fullTwistOp (n := n) (m := m) B Chat =
      PiTensorProduct.map (fun k : Fin n ⊕ Fin m ↦
        (Sum.elim (fun _ ↦ B) (fun _ ↦ Chat) k).toLin') := by
    rw [fullTwistOp_eq_map]; congr 1; ext (i | j) <;> rfl
  rw [hmap, trace_piTensorProduct_map_toLin', Fintype.prod_sum_type]; simp

/-- Zero-row base case of the partition function: when `n = 0`, the bulk transfer operator is the
identity on the `m` column spin spaces and `Z_{0, m}(∅ | v̄ | B | Ĉ) = tr(Ĉ)^m`. -/
theorem partitionFn_zero_left (c : ℂ) {m : ℕ} (u : Fin 0 → ℂ) (v : Fin m → ℂ)
    (B Chat : Matrix (Fin 2) (Fin 2) ℂ) :
    partitionFn c u v B Chat = Chat.trace ^ m := by
  have hbulk : bulkTransferOp c u v = LinearMap.id := by
    rw [bulkTransferOp_def, List.finRange_zero, List.foldr_nil]
  rw [partitionFn_eq_trace_fullTwistOp, hbulk, LinearMap.comp_id, trace_fullTwistOp, pow_zero,
    one_mul]

/-- Zero-column base case of the partition function: when `m = 0`, every row transfer operator is
the identity on the `n` row spin spaces and `Z_{n, 0}(ū | ∅ | B | Ĉ) = tr(B)^n`. -/
theorem partitionFn_zero_right (c : ℂ) {n : ℕ} (u : Fin n → ℂ) (v : Fin 0 → ℂ)
    (B Chat : Matrix (Fin 2) (Fin 2) ℂ) :
    partitionFn c u v B Chat = B.trace ^ n := by
  have hbulk : bulkTransferOp c u v = LinearMap.id := by
    rw [bulkTransferOp_def]
    simp only [List.finRange_zero, List.foldr_nil, LinearMap.id_comp]
    induction List.finRange n with
    | nil => rfl
    | cons _ _ ih => exact ih
  rw [partitionFn_eq_trace_fullTwistOp, hbulk, LinearMap.comp_id, trace_fullTwistOp, pow_zero,
    mul_one]

/-! ### Section 2: Row-column swap duality and column permutation symmetry -/

private lemma vertexROp_comm_of_ne_of_ne {n m : ℕ} (c : ℂ) {i i' : Fin n} {j j' : Fin m}
    (hi : i ≠ i') (hj : j ≠ j') (x y : ℂ) :
    vertexROp c i j x * vertexROp c i' j' y =
      vertexROp c i' j' y * vertexROp c i j x := by
  have hperm : slotSwapOp i j ∘ₗ slotSwapOp i' j' = slotSwapOp i' j' ∘ₗ slotSwapOp i j := by
    rw [slotSwapOp_eq_slotPermOp, slotSwapOp_eq_slotPermOp]
    refine PiTensorProduct.ext <| MultilinearMap.ext fun f ↦ ?_
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, slotPermOp_tprod]
    have hne1 : (Sum.inl i : Fin n ⊕ Fin m) ≠ Sum.inl i' := Sum.inl_injective.ne hi
    have hne2 : (Sum.inr j : Fin n ⊕ Fin m) ≠ Sum.inr j' := Sum.inr_injective.ne hj
    congr 1; funext k; congr 1; grind
  change vertexROp c i j x ∘ₗ vertexROp c i' j' y = vertexROp c i' j' y ∘ₗ vertexROp c i j x
  simp only [vertexROp_def, LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp,
    LinearMap.comp_smul, LinearMap.id_comp, LinearMap.comp_id, hperm]
  module

private lemma single_comm_list_prod_of_not_mem {R α β : Type*} [Ring R] (A : α → β → R)
    (hcomm : ∀ i i' j j', i ≠ i' → j ≠ j' → A i j * A i' j' = A i' j' * A i j)
    {i : α} {l₁ : List α} (hi : i ∉ l₁) {j j' : β} (hjj' : j' ≠ j) :
    A i j' * (l₁.map fun i' ↦ A i' j).prod = (l₁.map fun i' ↦ A i' j).prod * A i j' := by
  induction l₁ with
  | nil => simp
  | cons i' tl₁ ih₁ =>
    rw [List.map_cons, List.prod_cons, ← mul_assoc,
      hcomm i i' j' j (fun h ↦ hi (h ▸ List.mem_cons_self)) hjj', mul_assoc,
      ih₁ (fun h ↦ hi (List.mem_cons_of_mem i' h)), ← mul_assoc]

private lemma list_prod_comm_of_pairwise {R α β : Type*} [Ring R] (A : α → β → R)
    (hcomm : ∀ i i' j j', i ≠ i' → j ≠ j' → A i j * A i' j' = A i' j' * A i j)
    {i : α} {l₁ : List α} (hi : i ∉ l₁) {j : β} {l₂ : List β} (hj : j ∉ l₂) :
    (l₂.map fun j' ↦ A i j').prod * (l₁.map fun i' ↦ A i' j).prod =
      (l₁.map fun i' ↦ A i' j).prod * (l₂.map fun j' ↦ A i j').prod := by
  induction l₂ with
  | nil => simp
  | cons j' tl₂ ih =>
    have hsingle := single_comm_list_prod_of_not_mem A hcomm hi
      (fun h : j' = j ↦ hj (h ▸ List.mem_cons_self))
    rw [List.map_cons, List.prod_cons, mul_assoc, ih (fun h ↦ hj (List.mem_cons_of_mem j' h)),
      ← mul_assoc, hsingle, mul_assoc]

private lemma list_prod_prod_comm {R α β : Type*} [Ring R] (A : α → β → R)
    (hcomm : ∀ i i' j j', i ≠ i' → j ≠ j' → A i j * A i' j' = A i' j' * A i j)
    (l₁ : List α) (hnd₁ : l₁.Nodup) (l₂ : List β) (hnd₂ : l₂.Nodup) :
    (l₁.map fun i ↦ (l₂.map fun j ↦ A i j).prod).prod =
      (l₂.map fun j ↦ (l₁.map fun i ↦ A i j).prod).prod := by
  induction l₁ with
  | nil => simp
  | cons i tl₁ ih₁ =>
    obtain ⟨hi_tl, hnd_tl₁⟩ := List.nodup_cons.mp hnd₁
    rw [List.map_cons, List.prod_cons, ih₁ hnd_tl₁]
    have hstep : ∀ (m₂ : List β), m₂.Nodup →
        (m₂.map fun j ↦ A i j).prod *
          (m₂.map fun j ↦ (tl₁.map fun i' ↦ A i' j).prod).prod =
          (m₂.map fun j ↦ A i j * (tl₁.map fun i' ↦ A i' j).prod).prod := by
      intro m₂ hm₂
      induction m₂ with
      | nil => simp
      | cons j tl₂ ih₂ =>
        obtain ⟨hj_tl, hnd_tl₂⟩ := List.nodup_cons.mp hm₂
        simp only [List.map_cons, List.prod_cons]
        have hPQ := list_prod_comm_of_pairwise A hcomm hi_tl hj_tl
        calc
          (A i j * (tl₂.map fun j' ↦ A i j').prod) *
              ((tl₁.map fun i' ↦ A i' j).prod *
                (tl₂.map fun j' ↦ (tl₁.map fun i' ↦ A i' j').prod).prod)
            = A i j * ((tl₂.map fun j' ↦ A i j').prod *
                (tl₁.map fun i' ↦ A i' j).prod) *
                (tl₂.map fun j' ↦ (tl₁.map fun i' ↦ A i' j').prod).prod := by
              simp only [mul_assoc]
          _ = (A i j * (tl₁.map fun i' ↦ A i' j).prod) *
                ((tl₂.map fun j' ↦ A i j').prod *
                  (tl₂.map fun j' ↦ (tl₁.map fun i' ↦ A i' j').prod).prod) := by
              rw [hPQ]; simp only [mul_assoc]
          _ = _ := by rw [ih₂ hnd_tl₂]
    simpa only [List.map_cons, List.prod_cons] using hstep l₂ hnd₂

private noncomputable def latticeSwapEquiv (n m : ℕ) :
    LatticeTensor n m ≃ₗ[ℂ] LatticeTensor m n :=
  PiTensorProduct.reindex ℂ (fun _ ↦ SpinSpace) (Equiv.sumComm (Fin n) (Fin m))

private lemma latticeSwapEquiv_conj_vertexROp {n m : ℕ} (c : ℂ) (i : Fin n) (j : Fin m) (x : ℂ) :
    (latticeSwapEquiv n m).conj (vertexROp c i j x) = vertexROp c j i x := by
  rw [LinearEquiv.conj_apply, vertexROp_eq_slotROp, vertexROp_eq_slotROp]
  refine PiTensorProduct.ext <| MultilinearMap.ext fun f ↦ ?_
  simp only [latticeSwapEquiv, LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, PiTensorProduct.reindex_symm, Equiv.sumComm_symm,
    PiTensorProduct.reindex_tprod, slotROp_tprod, map_add, map_smul]
  have h1 : (fun k ↦ f (Equiv.sumComm (Fin n) (Fin m) (Equiv.sumComm (Fin m) (Fin n) k))) = f :=
    funext fun k ↦ by simp
  have h2 : (fun k ↦ f (Equiv.sumComm (Fin n) (Fin m)
      (Equiv.swap (Sum.inl i) (Sum.inr j) (Equiv.sumComm (Fin m) (Fin n) k)))) =
      fun k ↦ f (Equiv.swap (Sum.inl j) (Sum.inr i) k) := by
    funext k; congr 1
    rcases k with j' | i'
    · by_cases hjj : j' = j
      · subst hjj; simp
      · have h1 : (Sum.inr j' : Fin n ⊕ Fin m) ≠ Sum.inl i := by simp
        have h2 : (Sum.inr j' : Fin n ⊕ Fin m) ≠ Sum.inr j := Sum.inr_injective.ne hjj
        have h3 : (Sum.inl j' : Fin m ⊕ Fin n) ≠ Sum.inl j := Sum.inl_injective.ne hjj
        have h4 : (Sum.inl j' : Fin m ⊕ Fin n) ≠ Sum.inr i := by simp
        simp [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
    · by_cases hii : i' = i
      · subst hii; simp
      · have h1 : (Sum.inl i' : Fin n ⊕ Fin m) ≠ Sum.inl i := Sum.inl_injective.ne hii
        have h2 : (Sum.inl i' : Fin n ⊕ Fin m) ≠ Sum.inr j := by simp
        have h3 : (Sum.inr i' : Fin m ⊕ Fin n) ≠ Sum.inl j := by simp
        have h4 : (Sum.inr i' : Fin m ⊕ Fin n) ≠ Sum.inr i := Sum.inr_injective.ne hii
        simp [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
  rw [h1, h2]

private lemma latticeSwapEquiv_conj_fullTwistOp {n m : ℕ} (B Chat : Matrix (Fin 2) (Fin 2) ℂ) :
    (latticeSwapEquiv n m).conj (fullTwistOp B Chat) = fullTwistOp Chat B := by
  rw [LinearEquiv.conj_apply, fullTwistOp_eq_map, fullTwistOp_eq_map]
  refine PiTensorProduct.ext <| MultilinearMap.ext fun f ↦ ?_
  simp only [latticeSwapEquiv, LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, PiTensorProduct.reindex_symm, Equiv.sumComm_symm,
    PiTensorProduct.reindex_tprod, PiTensorProduct.map_tprod]
  congr 1; ext (j | i) <;> rfl

/-- Row-column swap duality of the partition function: exchanging rows and columns while negating
and swapping the spectral parameter tuples `(ū, v̄) ↦ (-v̄, -ū)` and swapping the boundary twist
matrices `(B, Ĉ) ↦ (Ĉ, B)` leaves the partition function unchanged:
`Z_{nm}(ū | v̄ | B | Ĉ) = Z_{mn}(-v̄ | -ū | Ĉ | B)`. -/
theorem partitionFn_swap_duality (c : ℂ) {n m : ℕ} (u : Fin n → ℂ) (v : Fin m → ℂ)
    (B Chat : Matrix (Fin 2) (Fin 2) ℂ) :
    partitionFn c u v B Chat = partitionFn c (-v) (-u) Chat B := by
  have hbulk_col : bulkTransferOp c u v =
      ((List.finRange m).map fun j ↦
        ((List.finRange n).map fun i ↦ vertexROp c i j (u i - v j)).prod).prod := by
    rw [bulkTransferOp_def, foldr_comp_eq_list_prod (M := LatticeTensor n m)]
    have h1 : (List.finRange n).map
        (fun i ↦ (List.finRange m).foldr
          (fun j acc' ↦ vertexROp c i j (u i - v j) ∘ₗ acc') LinearMap.id) =
        (List.finRange n).map
          (fun i ↦ ((List.finRange m).map fun j ↦ vertexROp c i j (u i - v j)).prod) := by
      congr 1; funext i; exact foldr_comp_eq_list_prod (M := LatticeTensor n m) _ _
    rw [h1]
    exact list_prod_prod_comm (fun i j ↦ vertexROp c i j (u i - v j))
      (fun _ _ _ _ hi hj ↦ vertexROp_comm_of_ne_of_ne c hi hj _ _)
      (List.finRange n) (List.nodup_finRange n)
      (List.finRange m) (List.nodup_finRange m)
  let E := latticeSwapEquiv n m
  have hconj_bulk : E.conj (bulkTransferOp c u v) = bulkTransferOp c (-v) (-u) := by
    rw [hbulk_col, linearEquiv_conj_list_prod]
    have h2 : bulkTransferOp c (-v) (-u) =
        ((List.finRange m).map fun j ↦
          ((List.finRange n).map fun i ↦ vertexROp c j i ((-v) j - (-u) i)).prod).prod := by
      rw [bulkTransferOp_def, foldr_comp_eq_list_prod (M := LatticeTensor m n)]
      congr 2; funext j; exact foldr_comp_eq_list_prod (M := LatticeTensor m n) _ _
    rw [h2, List.map_map]
    congr 1; apply List.map_congr_left; intro j _
    simp only [Function.comp_apply, linearEquiv_conj_list_prod, List.map_map]
    congr 1; apply List.map_congr_left; intro i _
    simp only [Function.comp_apply]
    have hsub : u i - v j = (-v) j - (-u) i := by simp [sub_eq_add_neg, add_comm]
    rw [hsub, latticeSwapEquiv_conj_vertexROp]
  rw [partitionFn_eq_trace_fullTwistOp, partitionFn_eq_trace_fullTwistOp,
    ← LinearMap.trace_conj' _ E]
  congr 1
  change E.conj (fullTwistOp B Chat * bulkTransferOp c u v) =
    fullTwistOp Chat B * bulkTransferOp c (-v) (-u)
  rw [linearEquiv_conj_mul, latticeSwapEquiv_conj_fullTwistOp, hconj_bulk]

/-- Column-inhomogeneity permutation symmetry:
`Z_{nm}(ū | v̄ ∘ σ | B | Ĉ) = Z_{nm}(ū | v̄ | B | Ĉ)` for every permutation
`σ : Equiv.Perm (Fin m)` and arbitrary boundary twist matrices `B, Chat`. -/
theorem partitionFn_perm_cols (c : ℂ) {n m : ℕ} (σ : Equiv.Perm (Fin m))
    (u : Fin n → ℂ) (v : Fin m → ℂ) (B Chat : Matrix (Fin 2) (Fin 2) ℂ) :
    partitionFn c u (v ∘ σ) B Chat = partitionFn c u v B Chat := by
  have hneg : -(v ∘ σ) = (-v) ∘ σ := rfl
  rw [partitionFn_swap_duality, hneg, partitionFn_perm_rows, ← partitionFn_swap_duality]

/-! ### Section 3: Asymptotics, single-parameter polynomiality, and sequential cobounded limits -/

private noncomputable def snocConsPerm (k : ℕ) : Equiv.Perm (Fin (k + 1)) where
  toFun := Fin.lastCases 0 Fin.succ
  invFun := Fin.cases (Fin.last k) Fin.castSucc
  left_inv r := Fin.lastCases (by simp) (fun i ↦ by simp) r
  right_inv r := Fin.cases (by simp) (fun i ↦ by simp) r

private lemma fin_cons_comp_snocConsPerm {k : ℕ} (z : ℂ) (u' : Fin k → ℂ) :
    Fin.cons z u' ∘ snocConsPerm k = Fin.snoc u' z := by
  funext r
  exact Fin.lastCases (by simp [snocConsPerm]) (fun j ↦ by simp [snocConsPerm]) r

private lemma partitionFn_snoc_row_eq_cons (c : ℂ) {n m : ℕ} (u' : Fin n → ℂ) (z : ℂ)
    (v : Fin m → ℂ) (B Chat : Matrix (Fin 2) (Fin 2) ℂ) :
    partitionFn c (Fin.snoc u' z) v B Chat =
      partitionFn c (Fin.cons z u') v B Chat := by
  rw [← fin_cons_comp_snocConsPerm, partitionFn_perm_rows]

private lemma partitionFn_snoc_col_eq_cons (c : ℂ) {n m : ℕ} (u : Fin n → ℂ)
    (v' : Fin m → ℂ) (z : ℂ) (B Chat : Matrix (Fin 2) (Fin 2) ℂ) :
    partitionFn c u (Fin.snoc v' z) B Chat =
      partitionFn c u (Fin.cons z v') B Chat := by
  rw [← fin_cons_comp_snocConsPerm, partitionFn_perm_cols]

private lemma tendsto_inv_cobounded_zero :
    Filter.Tendsto (fun z : ℂ ↦ z⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact (tendsto_inv_atTop_zero.comp (tendsto_norm_cobounded_atTop (E := ℂ))).congr
    fun z ↦ (norm_inv z).symm

private lemma eventually_cobounded_ne_zero :
    ∀ᶠ z : ℂ in Bornology.cobounded ℂ, z ≠ 0 := by
  filter_upwards [eventually_cobounded_le_norm (E := ℂ) 1] with z hz h0
  subst h0; norm_num at hz

/-- Single-vertex row-parameter cobounded limit: when `c ≠ 0`,
`(c / u) • R(u - v)` tends to the `4 × 4` identity matrix `1` as `u → ∞` along
`Bornology.cobounded ℂ`. -/
theorem tendsto_rMatrix2_row_cobounded {c : ℂ} (hc : c ≠ 0) (v : ℂ) :
    Filter.Tendsto (fun u : ℂ ↦ (c / u) • rMatrix2 c (u - v))
      (Bornology.cobounded ℂ) (𝓝 1) := by
  have hcu : Filter.Tendsto (fun u : ℂ ↦ c / u) (Bornology.cobounded ℂ) (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul tendsto_inv_cobounded_zero
  have hdiag : Filter.Tendsto (fun u : ℂ ↦ (c / u) * ((u - v) / c))
      (Bornology.cobounded ℂ) (𝓝 1) := by
    have hlim : Filter.Tendsto (fun u : ℂ ↦ 1 - v * u⁻¹)
        (Bornology.cobounded ℂ) (𝓝 (1 - v * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_inv_cobounded_zero)
    rw [mul_zero, sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_cobounded_ne_zero] with u hu
    field_simp [hc, hu]
  have hlim := (hdiag.smul (tendsto_const_nhds (x := (1 : Matrix (Fin 2 × Fin 2) _ ℂ)))).add
    (hcu.smul (tendsto_const_nhds (x := permMatrix2)))
  rw [one_smul, zero_smul, add_zero] at hlim
  exact hlim.congr fun u ↦ by rw [rMatrix2_def, smul_add, smul_smul]

/-- Single-vertex column-parameter cobounded limit: when `c ≠ 0`,
`(c / (-v)) • R(u - v)` tends to the `4 × 4` identity matrix `1` as `v → ∞` along
`Bornology.cobounded ℂ`. -/
theorem tendsto_rMatrix2_col_cobounded {c : ℂ} (hc : c ≠ 0) (u : ℂ) :
    Filter.Tendsto (fun v : ℂ ↦ (c / (-v)) • rMatrix2 c (u - v))
      (Bornology.cobounded ℂ) (𝓝 1) := by
  have h := (tendsto_rMatrix2_row_cobounded hc (-u)).comp
    (Filter.tendsto_neg_cobounded (E := ℂ))
  exact h.congr fun v ↦ by simp [Function.comp_apply, sub_eq_add_neg, add_comm]

private def leftMulEnd {M : Type*} [AddCommGroup M] [Module ℂ M]
    (L : Module.End ℂ M) : Module.End ℂ M →ₗ[ℂ] Module.End ℂ M where
  toFun X := L * X
  map_add' X Y := by simp [mul_add]
  map_smul' r X := by ext x; simp

private lemma exists_poly_list_vertexROp (c : ℂ) {n m : ℕ} (i : Fin (n + 1))
    (v : Fin m → ℂ) (l : List (Fin m))
    (ψ : Module.Dual ℂ (Module.End ℂ (LatticeTensor (n + 1) m))) :
    ∃ P : Polynomial ℂ,
      (∀ z : ℂ, P.eval z = ψ ((l.map fun j ↦ vertexROp c i j (z - v j)).prod)) ∧
      (∀ d : ℕ, l.length < d → P.coeff d = 0) ∧
      P.coeff l.length = c⁻¹ ^ l.length * ψ 1 := by
  induction l generalizing ψ with
  | nil =>
    exact ⟨Polynomial.C (ψ 1), fun _ ↦ by simp,
      fun d hd ↦ Polynomial.coeff_C_of_ne_zero (Nat.ne_of_gt hd), by simp⟩
  | cons j tl ih =>
    obtain ⟨P₁, hP₁_eval, hP₁_hi, hP₁_top⟩ := ih ψ
    obtain ⟨P₂, hP₂_eval, hP₂_hi, _⟩ := ih (ψ.comp (leftMulEnd (slotSwapOp i j)))
    refine ⟨Polynomial.C c⁻¹ * (Polynomial.X * P₁) - Polynomial.C (c⁻¹ * v j) * P₁ + P₂,
      fun z ↦ ?_, fun d hd ↦ ?_, ?_⟩
    · simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_C, hP₁_eval z, hP₂_eval z]
      rw [List.map_cons, List.prod_cons, vertexROp_def, add_mul, smul_mul_assoc,
        ← Module.End.one_eq_id, one_mul, map_add, map_smul, smul_eq_mul]
      simp only [leftMulEnd, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, div_eq_mul_inv]
      ring
    · rw [List.length_cons] at hd
      rcases d with _ | d'
      · omega
      · have hd₁ : tl.length < d' := by omega
        have hd₂ : tl.length < d' + 1 := by omega
        simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_mul, hP₁_hi d' hd₁, hP₁_hi (d' + 1) hd₂, hP₂_hi (d' + 1) hd₂,
          mul_zero, sub_zero, add_zero]
    · rw [List.length_cons]
      have hd₂ : tl.length < tl.length + 1 := Nat.lt_succ_self _
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul, hP₁_top, hP₁_hi _ hd₂, hP₂_hi _ hd₂, mul_zero, sub_zero, add_zero]
      rw [pow_succ', mul_assoc]

private def tailComplEquiv (n m : ℕ) :
    Fin n ⊕ Fin m ≃ ({(Sum.inl 0 : Fin (n + 1) ⊕ Fin m)}ᶜ : Set (Fin (n + 1) ⊕ Fin m)) where
  toFun
    | Sum.inl i => ⟨Sum.inl i.succ, by simp⟩
    | Sum.inr j => ⟨Sum.inr j, by simp⟩
  invFun
    | ⟨Sum.inl i, hi⟩ => Sum.inl (i.pred fun h0 ↦ hi (by simp [h0]))
    | ⟨Sum.inr j, _⟩ => Sum.inr j
  left_inv
    | Sum.inl i => by simp
    | Sum.inr j => rfl
  right_inv
    | ⟨Sum.inl i, hi⟩ => by ext; simp [Fin.succ_pred]
    | ⟨Sum.inr j, _⟩ => rfl

private noncomputable def splitRowZeroEquiv (n m : ℕ) :
    SpinSpace ⊗[ℂ] LatticeTensor n m ≃ₗ[ℂ] LatticeTensor (n + 1) m :=
  LinearEquiv.lTensor SpinSpace
    (PiTensorProduct.reindex ℂ (fun _ ↦ SpinSpace) (tailComplEquiv n m)) ≪≫ₗ
    PiTensorProduct.singleSlotInsertEquiv ℂ
      (fun _ : Fin (n + 1) ⊕ Fin m ↦ SpinSpace) (Sum.inl 0)

private lemma splitRowZeroEquiv_tmul_tprod {n m : ℕ} (x : SpinSpace)
    (f : Fin n ⊕ Fin m → SpinSpace) :
    splitRowZeroEquiv n m (x ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ f) =
      PiTensorProduct.tprod ℂ
        (Sum.elim (Fin.cons x fun i ↦ f (Sum.inl i)) (fun j ↦ f (Sum.inr j))) := by
  simp only [splitRowZeroEquiv, LinearEquiv.trans_apply, LinearEquiv.lTensor_tmul,
    PiTensorProduct.reindex_tprod, PiTensorProduct.singleSlotInsertEquiv_tmul_tprod]
  congr 1; ext (i | j)
  · refine Fin.cases (by rw [Function.subtypeNeLift_compl_self]; rfl) (fun i' ↦ ?_) i
    rw [Function.subtypeNeLift_compl_of_ne _ _ _ _ (Sum.inl_injective.ne (Fin.succ_ne_zero i'))]
    simp [tailComplEquiv]
  · rw [Function.subtypeNeLift_compl_of_ne _ _ _ _ (by simp)]; rfl

private lemma vertexROp_succ_comp_splitRowZeroEquiv {n m : ℕ} (c : ℂ) (i : Fin n) (j : Fin m)
    (w : ℂ) :
    vertexROp c i.succ j w ∘ₗ (splitRowZeroEquiv n m).toLinearMap =
      (splitRowZeroEquiv n m).toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id (vertexROp c i j w) := by
  rw [vertexROp_eq_slotROp, vertexROp_eq_slotROp]
  refine TensorProduct.ext (LinearMap.ext fun x ↦ PiTensorProduct.ext <|
    MultilinearMap.ext fun f ↦ ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.compr₂ₛₗ_apply,
    TensorProduct.mk_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    splitRowZeroEquiv_tmul_tprod, TensorProduct.map_tmul, LinearMap.id_apply,
    slotROp_tprod, map_add, map_smul, TensorProduct.tmul_add, TensorProduct.tmul_smul]
  congr 2; funext k
  rcases k with r | s
  · refine Fin.cases ?_ (fun r' ↦ ?_) r
    · have h1 : (Sum.inl (0 : Fin (n + 1)) : Fin (n + 1) ⊕ Fin m) ≠ Sum.inl i.succ :=
        Sum.inl_injective.ne (Fin.succ_ne_zero i).symm
      have h2 : (Sum.inl (0 : Fin (n + 1)) : Fin (n + 1) ⊕ Fin m) ≠ Sum.inr j := by simp
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; rfl
    · by_cases hri : r' = i
      · subst hri; simp
      · have h1 : (Sum.inl r'.succ : Fin (n + 1) ⊕ Fin m) ≠ Sum.inl i.succ :=
          Sum.inl_injective.ne ((Fin.succ_injective _).ne hri)
        have h2 : (Sum.inl r'.succ : Fin (n + 1) ⊕ Fin m) ≠ Sum.inr j := by simp
        have h3 : (Sum.inl r' : Fin n ⊕ Fin m) ≠ Sum.inl i := Sum.inl_injective.ne hri
        have h4 : (Sum.inl r' : Fin n ⊕ Fin m) ≠ Sum.inr j := by simp
        simp only [Equiv.swap_apply_of_ne_of_ne h1 h2, Sum.elim_inl, Fin.cons_succ,
          Equiv.swap_apply_of_ne_of_ne h3 h4]
  · by_cases hsj : s = j
    · subst hsj; simp
    · have h1 : (Sum.inr s : Fin (n + 1) ⊕ Fin m) ≠ Sum.inl i.succ := by simp
      have h2 : (Sum.inr s : Fin (n + 1) ⊕ Fin m) ≠ Sum.inr j := Sum.inr_injective.ne hsj
      have h3 : (Sum.inr s : Fin n ⊕ Fin m) ≠ Sum.inl i := by simp
      have h4 : (Sum.inr s : Fin n ⊕ Fin m) ≠ Sum.inr j := Sum.inr_injective.ne hsj
      simp only [Equiv.swap_apply_of_ne_of_ne h1 h2, Sum.elim_inr,
        Equiv.swap_apply_of_ne_of_ne h3 h4]

private lemma rowTransferOp_succ_comp_splitRowZeroEquiv {n m : ℕ} (c : ℂ) (i : Fin n)
    (ui : ℂ) (v : Fin m → ℂ) :
    rowTransferOp c i.succ ui v ∘ₗ (splitRowZeroEquiv n m).toLinearMap =
      (splitRowZeroEquiv n m).toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id (rowTransferOp c i ui v) := by
  rw [rowTransferOp_eq_foldr, rowTransferOp_eq_foldr]
  induction List.finRange m with
  | nil =>
    refine TensorProduct.ext (LinearMap.ext fun x ↦ PiTensorProduct.ext <|
      MultilinearMap.ext fun f ↦ by simp)
  | cons j tl ih =>
    simp only [List.foldr_cons]
    rw [LinearMap.comp_assoc, ih, ← LinearMap.comp_assoc,
      vertexROp_succ_comp_splitRowZeroEquiv, LinearMap.comp_assoc,
      ← TensorProduct.map_comp, LinearMap.id_comp]

private lemma fullTwistOp_comp_splitRowZeroEquiv {n m : ℕ} (B Chat : Matrix (Fin 2) (Fin 2) ℂ) :
    fullTwistOp (n := n + 1) (m := m) B Chat ∘ₗ (splitRowZeroEquiv n m).toLinearMap =
      (splitRowZeroEquiv n m).toLinearMap ∘ₗ
        TensorProduct.map B.toLin' (fullTwistOp (n := n) (m := m) B Chat) := by
  rw [fullTwistOp_eq_map, fullTwistOp_eq_map]
  refine TensorProduct.ext (LinearMap.ext fun x ↦ PiTensorProduct.ext <|
    MultilinearMap.ext fun f ↦ ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.compr₂ₛₗ_apply,
    TensorProduct.mk_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    splitRowZeroEquiv_tmul_tprod, TensorProduct.map_tmul, PiTensorProduct.map_tprod]
  congr 1; ext (i | j)
  · exact Fin.cases rfl (fun _ ↦ rfl) i
  · rfl

private lemma trace_tail_partitionFn (c : ℂ) {n m : ℕ} (u' : Fin n → ℂ) (v : Fin m → ℂ)
    (B Chat : Matrix (Fin 2) (Fin 2) ℂ) :
    LinearMap.trace ℂ (LatticeTensor (n + 1) m)
        (fullTwistOp B Chat ∘ₗ
          ((List.finRange n).map fun i : Fin n ↦ rowTransferOp c i.succ (u' i) v).prod) =
      B.trace * partitionFn c u' v B Chat := by
  let Ttail := ((List.finRange n).map fun i : Fin n ↦ rowTransferOp c i.succ (u' i) v).prod
  have hbulk_intertwine :
      Ttail ∘ₗ (splitRowZeroEquiv n m).toLinearMap =
        (splitRowZeroEquiv n m).toLinearMap ∘ₗ
          TensorProduct.map LinearMap.id (bulkTransferOp c u' v) := by
    have hgen : ∀ l : List (Fin n),
        (l.map fun i : Fin n ↦ rowTransferOp c i.succ (u' i) v).prod ∘ₗ
          (splitRowZeroEquiv n m).toLinearMap =
        (splitRowZeroEquiv n m).toLinearMap ∘ₗ
          TensorProduct.map LinearMap.id
            ((l.map fun i : Fin n ↦ rowTransferOp c i (u' i) v).prod) := by
      intro l
      induction l with
      | nil =>
        refine TensorProduct.ext (LinearMap.ext fun x ↦ PiTensorProduct.ext <|
          MultilinearMap.ext fun f ↦ by simp)
      | cons i tl ih =>
        simp only [List.map_cons, List.prod_cons]
        change (rowTransferOp c i.succ (u' i) v ∘ₗ _) ∘ₗ (splitRowZeroEquiv n m).toLinearMap =
          (splitRowZeroEquiv n m).toLinearMap ∘ₗ
            TensorProduct.map LinearMap.id (rowTransferOp c i (u' i) v ∘ₗ _)
        rw [LinearMap.comp_assoc, ih, ← LinearMap.comp_assoc,
          rowTransferOp_succ_comp_splitRowZeroEquiv, LinearMap.comp_assoc,
          ← TensorProduct.map_comp, LinearMap.id_comp]
    have hbulk_eq : bulkTransferOp c u' v =
        ((List.finRange n).map fun i : Fin n ↦ rowTransferOp c i (u' i) v).prod := by
      rw [bulkTransferOp_def, foldr_comp_eq_list_prod (M := LatticeTensor n m)]; rfl
    simpa [Ttail, ← hbulk_eq] using hgen (List.finRange n)
  have hconj : (splitRowZeroEquiv n m).symm.conj (fullTwistOp B Chat ∘ₗ Ttail) =
      TensorProduct.map B.toLin' (fullTwistOp B Chat ∘ₗ bulkTransferOp c u' v) := by
    apply LinearMap.ext; intro z
    have h1 := LinearMap.congr_fun hbulk_intertwine z
    have h2 := LinearMap.congr_fun (fullTwistOp_comp_splitRowZeroEquiv (n := n) (m := m) B Chat)
      (TensorProduct.map LinearMap.id (bulkTransferOp c u' v) z)
    simp only [LinearEquiv.conj_apply, LinearEquiv.symm_symm, LinearMap.comp_apply,
      LinearEquiv.coe_coe] at h1 h2 ⊢
    rw [h1, h2, (splitRowZeroEquiv n m).symm_apply_apply, ← LinearMap.comp_apply,
      ← TensorProduct.map_comp, LinearMap.comp_id]
  have : Module.Free ℂ (LatticeTensor n m) := Module.Free.of_basis (latticeBasis n m)
  have : Module.Finite ℂ (LatticeTensor n m) := Module.Finite.of_basis (latticeBasis n m)
  rw [← LinearMap.trace_conj' _ (splitRowZeroEquiv n m).symm, hconj,
    LinearMap.trace_tensorProduct', ← partitionFn_eq_trace_fullTwistOp]
  congr 1
  simp [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 2)), Matrix.trace, Matrix.diag]

/-- Polynomiality and leading coefficient of `partitionFn` in a prepended row inhomogeneity
parameter: `z ↦ Z_{n+1, m}(Fin.cons z u' | v̄ | B | Ĉ)` is represented by a complex polynomial `P`
of degree at most `m` whose `z^m` coefficient equals `c⁻¹ ^ m * tr(B) * Z_{nm}(u' | v̄ | B | Ĉ)`. -/
theorem exists_poly_partitionFn_cons (c : ℂ) {n m : ℕ} (u' : Fin n → ℂ) (v : Fin m → ℂ)
    (B Chat : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ P : Polynomial ℂ,
      (∀ z : ℂ, P.eval z = partitionFn c (Fin.cons z u') v B Chat) ∧
      P.natDegree ≤ m ∧
      P.coeff m = c⁻¹ ^ m * B.trace * partitionFn c u' v B Chat := by
  let Ttail := ((List.finRange n).map fun i : Fin n ↦ rowTransferOp c i.succ (u' i) v).prod
  let sandwich : Module.End ℂ (LatticeTensor (n + 1) m) →ₗ[ℂ]
      Module.End ℂ (LatticeTensor (n + 1) m) :=
    { toFun := fun X ↦ fullTwistOp B Chat ∘ₗ X ∘ₗ Ttail
      map_add' := fun X Y ↦ by simp [LinearMap.add_comp, LinearMap.comp_add]
      map_smul' := fun r X ↦ by ext y; simp }
  let ψ : Module.Dual ℂ (Module.End ℂ (LatticeTensor (n + 1) m)) :=
    (LinearMap.trace ℂ (LatticeTensor (n + 1) m)).comp sandwich
  obtain ⟨P, hP_eval, hP_hi, hP_top⟩ :=
    exists_poly_list_vertexROp c 0 v (List.finRange m) ψ
  rw [List.length_finRange] at hP_hi hP_top
  refine ⟨P, fun z ↦ (hP_eval z).trans ?_, Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hP_hi, ?_⟩
  · rw [partitionFn_eq_trace_fullTwistOp, ← foldr_comp_eq_list_prod]
    have hbulk : bulkTransferOp c (Fin.cons z u') v = rowTransferOp c 0 z v ∘ₗ Ttail := by
      rw [bulkTransferOp_def, List.finRange_succ, List.foldr_cons, Fin.cons_zero]
      congr 1
      rw [foldr_comp_eq_list_prod (M := LatticeTensor (n + 1) m), List.map_map]; rfl
    rw [hbulk, ← rowTransferOp_eq_foldr]; rfl
  · rw [hP_top]
    simp only [ψ, sandwich, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
      Module.End.one_eq_id, LinearMap.id_comp, Ttail, trace_tail_partitionFn, mul_assoc]

/-- Polynomiality and leading coefficient of `partitionFn` in an appended row inhomogeneity
parameter: `z ↦ Z_{n+1, m}(Fin.snoc u' z | v̄ | B | Ĉ)` is represented by a complex polynomial `P`
of degree at most `m` whose `z^m` coefficient equals `c⁻¹ ^ m * tr(B) * Z_{nm}(u' | v̄ | B | Ĉ)`. -/
theorem exists_poly_partitionFn_snoc (c : ℂ) {n m : ℕ} (u' : Fin n → ℂ) (v : Fin m → ℂ)
    (B Chat : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ P : Polynomial ℂ,
      (∀ z : ℂ, P.eval z = partitionFn c (Fin.snoc u' z) v B Chat) ∧
      P.natDegree ≤ m ∧
      P.coeff m = c⁻¹ ^ m * B.trace * partitionFn c u' v B Chat := by
  obtain ⟨P, hP_eval, hP_deg, hP_top⟩ := exists_poly_partitionFn_cons c u' v B Chat
  exact ⟨P, fun z ↦ (hP_eval z).trans (partitionFn_snoc_row_eq_cons c u' z v B Chat).symm,
    hP_deg, hP_top⟩

private lemma tendsto_cobounded_div_pow_mul_eval (c : ℂ) {m : ℕ}
    (P : Polynomial ℂ) (hdeg : P.natDegree ≤ m) :
    Filter.Tendsto (fun z : ℂ ↦ (c / z) ^ m * P.eval z)
      (Bornology.cobounded ℂ) (𝓝 (c ^ m * P.coeff m)) := by
  have hsum_zero : ∀ d ≤ m, Filter.Tendsto
      (fun z : ℂ ↦ ∑ k ∈ Finset.range d, c ^ m * P.coeff k * (z⁻¹) ^ (m - k))
      (Bornology.cobounded ℂ) (𝓝 0) := by
    intro d hd
    induction d with
    | zero => simp
    | succ d ih =>
      have hterm : Filter.Tendsto (fun z : ℂ ↦ c ^ m * P.coeff d * (z⁻¹) ^ (m - d))
          (Bornology.cobounded ℂ) (𝓝 0) := by
        have hp := tendsto_inv_cobounded_zero.pow (m - d)
        rw [zero_pow (by omega)] at hp
        simpa using tendsto_const_nhds.mul hp
      simpa [Finset.sum_range_succ] using (ih (by omega)).add hterm
  have htot := (hsum_zero m le_rfl).add (tendsto_const_nhds (x := c ^ m * P.coeff m))
  rw [zero_add] at htot
  refine htot.congr' ?_
  filter_upwards [eventually_cobounded_ne_zero] with z hz
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.sum_range_succ,
    mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hle : k ≤ m := Nat.le_of_lt (Finset.mem_range.mp hk)
    have hzpow : z ^ m = z ^ (m - k) * z ^ k := by rw [← pow_add, Nat.sub_add_cancel hle]
    rw [div_pow, hzpow, inv_pow]; field_simp [hz]
  · rw [div_pow]; field_simp [hz]

/-- One-step cobounded row removal limit for a prepended row parameter: when `c ≠ 0`,
`(c / z)^m * Z_{n+1, m}(Fin.cons z u' | v̄ | B | Ĉ)` tends to `tr(B) * Z_{nm}(u' | v̄ | B | Ĉ)`
as `z → ∞` along `Bornology.cobounded ℂ`. -/
theorem tendsto_partitionFn_cons_row {c : ℂ} (hc : c ≠ 0) {n m : ℕ}
    (u' : Fin n → ℂ) (v : Fin m → ℂ) (B Chat : Matrix (Fin 2) (Fin 2) ℂ) :
    Filter.Tendsto (fun z : ℂ ↦ (c / z) ^ m * partitionFn c (Fin.cons z u') v B Chat)
      (Bornology.cobounded ℂ) (𝓝 (B.trace * partitionFn c u' v B Chat)) := by
  obtain ⟨P, hP_eval, hP_deg, hP_top⟩ := exists_poly_partitionFn_cons c u' v B Chat
  have hlim := tendsto_cobounded_div_pow_mul_eval c P hP_deg
  have hval : c ^ m * P.coeff m = B.trace * partitionFn c u' v B Chat := by
    rw [hP_top, ← mul_assoc, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hc, one_pow, one_mul]
  rw [hval] at hlim
  exact hlim.congr fun z ↦ by rw [hP_eval z]

/-- One-step cobounded row removal limit for an appended row parameter: when `c ≠ 0`,
`(c / z)^m * Z_{n+1, m}(Fin.snoc u' z | v̄ | B | Ĉ)` tends to `tr(B) * Z_{nm}(u' | v̄ | B | Ĉ)`
as `z → ∞` along `Bornology.cobounded ℂ`. -/
theorem tendsto_partitionFn_snoc_row {c : ℂ} (hc : c ≠ 0) {n m : ℕ}
    (u' : Fin n → ℂ) (v : Fin m → ℂ) (B Chat : Matrix (Fin 2) (Fin 2) ℂ) :
    Filter.Tendsto (fun z : ℂ ↦ (c / z) ^ m * partitionFn c (Fin.snoc u' z) v B Chat)
      (Bornology.cobounded ℂ) (𝓝 (B.trace * partitionFn c u' v B Chat)) :=
  (tendsto_partitionFn_cons_row hc u' v B Chat).congr fun z ↦ by
    rw [partitionFn_snoc_row_eq_cons]

/-- One-step cobounded column removal limit for an appended column parameter: when `c ≠ 0`,
`(c / (-z))^n * Z_{n, m+1}(ū | Fin.snoc v' z | B | Ĉ)` tends to
`tr(Ĉ) * Z_{nm}(ū | v' | B | Ĉ)` as `z → ∞` along `Bornology.cobounded ℂ`. -/
theorem tendsto_partitionFn_snoc_col {c : ℂ} (hc : c ≠ 0) {n m : ℕ}
    (u : Fin n → ℂ) (v' : Fin m → ℂ) (B Chat : Matrix (Fin 2) (Fin 2) ℂ) :
    Filter.Tendsto (fun z : ℂ ↦ (c / (-z)) ^ n * partitionFn c u (Fin.snoc v' z) B Chat)
      (Bornology.cobounded ℂ) (𝓝 (Chat.trace * partitionFn c u v' B Chat)) := by
  have h := (tendsto_partitionFn_snoc_row hc (-v') (-u) Chat B).comp
    (Filter.tendsto_neg_cobounded (E := ℂ))
  rw [← partitionFn_swap_duality c u v' B Chat] at h
  refine h.congr fun z ↦ ?_
  simp only [Function.comp_apply]
  have hneg : -(Fin.snoc v' z) = Fin.snoc (α := fun _ ↦ ℂ) (-v') (-z) := by
    funext r; exact Fin.lastCases (by simp) (fun j ↦ by simp) r
  rw [partitionFn_swap_duality c u (Fin.snoc v' z) B Chat, hneg]

/-- One-step cobounded column removal limit for a prepended column parameter: when `c ≠ 0`,
`(c / (-z))^n * Z_{n, m+1}(ū | Fin.cons z v' | B | Ĉ)` tends to
`tr(Ĉ) * Z_{nm}(ū | v' | B | Ĉ)` as `z → ∞` along `Bornology.cobounded ℂ`. -/
theorem tendsto_partitionFn_cons_col {c : ℂ} (hc : c ≠ 0) {n m : ℕ}
    (u : Fin n → ℂ) (v' : Fin m → ℂ) (B Chat : Matrix (Fin 2) (Fin 2) ℂ) :
    Filter.Tendsto (fun z : ℂ ↦ (c / (-z)) ^ n * partitionFn c u (Fin.cons z v') B Chat)
      (Bornology.cobounded ℂ) (𝓝 (Chat.trace * partitionFn c u v' B Chat)) :=
  (tendsto_partitionFn_snoc_col hc u v' B Chat).congr fun z ↦ by
    rw [partitionFn_snoc_col_eq_cons]

/-- Extension of an `n`-tuple `u : Fin n → ℂ` (`n ≤ m`) to `Fin m → ℂ` by appending `m - n`
extra parameters `w : Fin (m - n) → ℂ`. -/
def extendFinLe {n m : ℕ} (hnm : n ≤ m) (u : Fin n → ℂ) (w : Fin (m - n) → ℂ) :
    Fin m → ℂ :=
  Fin.append u w ∘ Fin.cast (Nat.add_sub_of_le hnm).symm

/-- Unfolding identity for `extendFinLe`. -/
theorem extendFinLe_def {n m : ℕ} (hnm : n ≤ m) (u : Fin n → ℂ) (w : Fin (m - n) → ℂ) :
    extendFinLe hnm u w = Fin.append u w ∘ Fin.cast (Nat.add_sub_of_le hnm).symm := by
  rfl

/-- Multi-step sequential convergence predicate along `Bornology.cobounded ℂ`, taking limits
successively from the last coordinate `w_{k-1}` down to `w_0`. -/
def SeqCoboundedTendsto : ∀ {k : ℕ}, ((Fin k → ℂ) → ℂ) → ℂ → Prop
  | 0, F, L => ∀ w : Fin 0 → ℂ, F w = L
  | _ + 1, F, L =>
    ∃ G : (Fin _ → ℂ) → ℂ,
      (∀ w, Filter.Tendsto (fun z : ℂ ↦ F (Fin.snoc w z))
        (Bornology.cobounded ℂ) (𝓝 (G w))) ∧
      SeqCoboundedTendsto G L

@[simp]
theorem seqCoboundedTendsto_zero (F : (Fin 0 → ℂ) → ℂ) (L : ℂ) :
    SeqCoboundedTendsto F L ↔ ∀ w : Fin 0 → ℂ, F w = L := by
  rfl

@[simp]
theorem seqCoboundedTendsto_succ {k : ℕ} (F : (Fin (k + 1) → ℂ) → ℂ) (L : ℂ) :
    SeqCoboundedTendsto F L ↔
      ∃ G : (Fin k → ℂ) → ℂ,
        (∀ w, Filter.Tendsto (fun z : ℂ ↦ F (Fin.snoc w z))
          (Bornology.cobounded ℂ) (𝓝 (G w))) ∧
        SeqCoboundedTendsto G L := by
  rfl

/-- Recursive sequential limit operator along `Bornology.cobounded ℂ`, evaluating limits
successively from the last coordinate `w_{k-1}` down to `w_0`. -/
noncomputable def seqCoboundedLim : ∀ {k : ℕ}, ((Fin k → ℂ) → ℂ) → ℂ
  | 0, F => F finZeroElim
  | _ + 1, F =>
    seqCoboundedLim fun w ↦
      (Bornology.cobounded ℂ).limUnder fun z : ℂ ↦ F (Fin.snoc w z)

@[simp]
theorem seqCoboundedLim_zero (F : (Fin 0 → ℂ) → ℂ) :
    seqCoboundedLim F = F finZeroElim := by
  rfl

@[simp]
theorem seqCoboundedLim_succ {k : ℕ} (F : (Fin (k + 1) → ℂ) → ℂ) :
    seqCoboundedLim F =
      seqCoboundedLim fun w ↦
        (Bornology.cobounded ℂ).limUnder fun z : ℂ ↦ F (Fin.snoc w z) := by
  rfl

private lemma SeqCoboundedTendsto.const_mul {k : ℕ} {F : (Fin k → ℂ) → ℂ} {L : ℂ}
    (a : ℂ) (h : SeqCoboundedTendsto F L) :
    SeqCoboundedTendsto (fun w ↦ a * F w) (a * L) := by
  induction k with
  | zero => intro w; rw [seqCoboundedTendsto_zero] at h; dsimp only; rw [h w]
  | succ k ih =>
    rw [seqCoboundedTendsto_succ] at h ⊢
    obtain ⟨G, hG, hGL⟩ := h
    exact ⟨fun w ↦ a * G w, fun w ↦ tendsto_const_nhds.mul (hG w), ih hGL⟩

/-- Whenever `SeqCoboundedTendsto F L` holds, `seqCoboundedLim F` evaluates to `L`. -/
theorem SeqCoboundedTendsto.seqCoboundedLim_eq {k : ℕ} {F : (Fin k → ℂ) → ℂ} {L : ℂ}
    (h : SeqCoboundedTendsto F L) :
    seqCoboundedLim F = L := by
  induction k with
  | zero =>
    rw [seqCoboundedLim_zero]
    rw [seqCoboundedTendsto_zero] at h
    exact h finZeroElim
  | succ k ih =>
    rw [seqCoboundedTendsto_succ] at h
    obtain ⟨G, hG, hGL⟩ := h
    rw [seqCoboundedLim_succ]
    have hfun : (fun w : Fin k → ℂ ↦
        (Bornology.cobounded ℂ).limUnder fun z : ℂ ↦ F (Fin.snoc w z)) = G :=
      funext fun w ↦ (hG w).limUnder_eq
    rw [hfun]
    exact ih hGL

private lemma seqCoboundedTendsto_prod_of_step
    (G : ∀ k : ℕ, (Fin k → ℂ) → ℂ) (α : ℂ → ℂ) (τ : ℂ)
    (h0 : ∀ w : Fin 0 → ℂ, G 0 w = G 0 finZeroElim)
    (hstep : ∀ (k : ℕ) (w : Fin k → ℂ),
      Filter.Tendsto (fun z : ℂ ↦ α z * G (k + 1) (Fin.snoc w z))
        (Bornology.cobounded ℂ) (𝓝 (τ * G k w)))
    (k : ℕ) :
    SeqCoboundedTendsto (fun w : Fin k → ℂ ↦ (∏ r : Fin k, α (w r)) * G k w)
      (τ ^ k * G 0 finZeroElim) := by
  induction k with
  | zero => rw [seqCoboundedTendsto_zero]; intro w; simp [h0 w]
  | succ k ih =>
    rw [seqCoboundedTendsto_succ]
    refine ⟨fun w ↦ τ * ((∏ r : Fin k, α (w r)) * G k w), fun w ↦ ?_, ?_⟩
    · have hm := tendsto_const_nhds (x := ∏ r : Fin k, α (w r)).mul (hstep k w)
      have heq : (∏ r : Fin k, α (w r)) * (τ * G k w) =
          τ * ((∏ r : Fin k, α (w r)) * G k w) := by ring
      rw [heq] at hm
      refine hm.congr fun z ↦ ?_
      change (∏ r : Fin k, α (w r)) * (α z * G (k + 1) (Fin.snoc w z)) =
        (∏ r : Fin (k + 1), α (Fin.snoc (α := fun _ ↦ ℂ) w z r)) * G (k + 1) (Fin.snoc w z)
      rw [Fin.prod_univ_castSucc]
      simp [mul_assoc]
    · rw [pow_succ', mul_assoc]
      exact ih.const_mul τ

private lemma partitionFn_comp_finCast_left (c : ℂ) {n₁ n₂ m : ℕ} (h : n₁ = n₂)
    (u : Fin n₂ → ℂ) (v : Fin m → ℂ) (B Chat : Matrix (Fin 2) (Fin 2) ℂ) :
    partitionFn c (u ∘ Fin.cast h) v B Chat = partitionFn c u v B Chat := by
  subst h; rfl

private lemma partitionFn_comp_finCast_right (c : ℂ) {n m₁ m₂ : ℕ} (h : m₁ = m₂)
    (u : Fin n → ℂ) (v : Fin m₂ → ℂ) (B Chat : Matrix (Fin 2) (Fin 2) ℂ) :
    partitionFn c u (v ∘ Fin.cast h) B Chat = partitionFn c u v B Chat := by
  subst h; rfl

private lemma fin_append_snoc_comp_cast {n k : ℕ} (u : Fin n → ℂ) (w : Fin k → ℂ) (z : ℂ) :
    Fin.append u (Fin.snoc w z) ∘ Fin.cast (Nat.add_assoc n k 1) =
      Fin.snoc (Fin.append u w) z := by
  funext r
  refine Fin.lastCases ?_ (fun q ↦ ?_) r
  · rw [Fin.snoc_last, Function.comp_apply]
    have hlast : Fin.cast (Nat.add_assoc n k 1) (Fin.last (n + k)) =
        Fin.natAdd n (Fin.last k) := by ext; simp
    rw [hlast, Fin.append_right, Fin.snoc_last]
  · rw [Fin.snoc_castSucc, Function.comp_apply]
    refine Fin.addCases (fun i ↦ ?_) (fun s ↦ ?_) q
    · have hl : Fin.cast (Nat.add_assoc n k 1) (Fin.castAdd k i).castSucc =
          Fin.castAdd (k + 1) i := by ext; simp
      rw [hl, Fin.append_left, Fin.append_left]
    · have hr : Fin.cast (Nat.add_assoc n k 1) (Fin.natAdd n s).castSucc =
          Fin.natAdd n s.castSucc := by ext; simp
      rw [hr, Fin.append_right, Fin.append_right, Fin.snoc_castSucc]

private lemma fin_append_zero_eq_cast {n : ℕ} (u : Fin n → ℂ) (w : Fin 0 → ℂ) :
    Fin.append u w = u ∘ Fin.cast (Nat.add_zero n) := by
  funext r
  refine Fin.addCases (fun i ↦ ?_) (fun s ↦ s.elim0) r
  rw [Fin.append_left, Function.comp_apply]
  congr 1

/-- Undivided `(m - n)`-step sequential cobounded row reduction (`n ≤ m`): when `c ≠ 0`,
`(∏ r, (c / w_r)^m) * Z_{mm}(extendFinLe hnm u w | v̄ | B | Ĉ)` converges sequentially along
`Bornology.cobounded ℂ` (from `w_{m-n-1}` down to `w_0`) to
`tr(B)^{m-n} * Z_{nm}(ū | v̄ | B | Ĉ)`. -/
theorem seqCoboundedTendsto_mul_partitionFn_row_le {c : ℂ} (hc : c ≠ 0) {n m : ℕ}
    (hnm : n ≤ m) (u : Fin n → ℂ) (v : Fin m → ℂ) (B Chat : Matrix (Fin 2) (Fin 2) ℂ) :
    SeqCoboundedTendsto
      (fun w : Fin (m - n) → ℂ ↦
        (∏ r : Fin (m - n), (c / w r) ^ m) *
          partitionFn c (extendFinLe hnm u w) v B Chat)
      (B.trace ^ (m - n) * partitionFn c u v B Chat) := by
  have hgen := seqCoboundedTendsto_prod_of_step
    (fun k w ↦ partitionFn c (Fin.append u w) v B Chat)
    (fun z ↦ (c / z) ^ m) B.trace
    (fun w ↦ by rw [Subsingleton.elim w finZeroElim])
    (fun k w ↦ by
      refine (tendsto_partitionFn_snoc_row hc (Fin.append u w) v B Chat).congr fun z ↦ ?_
      rw [← fin_append_snoc_comp_cast, partitionFn_comp_finCast_left])
    (m - n)
  rw [fin_append_zero_eq_cast, partitionFn_comp_finCast_left] at hgen
  have hfun : (fun w : Fin (m - n) → ℂ ↦
      (∏ r : Fin (m - n), (c / w r) ^ m) *
        partitionFn c (extendFinLe hnm u w) v B Chat) =
      fun w ↦ (∏ r : Fin (m - n), (c / w r) ^ m) *
        partitionFn c (Fin.append u w) v B Chat := by
    funext w; rw [extendFinLe_def, partitionFn_comp_finCast_left]
  rwa [hfun]

/-- Sequential `(m - n)`-step cobounded row reduction (`n ≤ m`) from the square lattice `Z_{mm}`
down to the rectangular lattice `Z_{nm}` when `c ≠ 0` and `tr(B) ≠ 0`. -/
theorem seqCoboundedTendsto_partitionFn_row_le {c : ℂ} (hc : c ≠ 0) {n m : ℕ}
    (hnm : n ≤ m) (u : Fin n → ℂ) (v : Fin m → ℂ) (B Chat : Matrix (Fin 2) (Fin 2) ℂ)
    (hB : B.trace ≠ 0) :
    SeqCoboundedTendsto
      (fun w : Fin (m - n) → ℂ ↦
        (B.trace ^ (m - n))⁻¹ * (∏ r : Fin (m - n), (c / w r) ^ m) *
          partitionFn c (extendFinLe hnm u w) v B Chat)
      (partitionFn c u v B Chat) := by
  have hm := (seqCoboundedTendsto_mul_partitionFn_row_le hc hnm u v B Chat).const_mul
    (B.trace ^ (m - n))⁻¹
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero (m - n) hB), one_mul] at hm
  simpa only [mul_assoc] using hm

/-- Sequential-limit formula expressing `Z_{nm}(ū | v̄ | B | Ĉ)` (`n ≤ m`) as the `(m - n)`-fold
sequential cobounded limit of `tr(B)^{-(m-n)} ∏_r (c / w_r)^m Z_{mm}` when `c ≠ 0` and
`tr(B) ≠ 0`. -/
theorem partitionFn_eq_seqCoboundedLim_row_le {c : ℂ} (hc : c ≠ 0) {n m : ℕ}
    (hnm : n ≤ m) (u : Fin n → ℂ) (v : Fin m → ℂ) (B Chat : Matrix (Fin 2) (Fin 2) ℂ)
    (hB : B.trace ≠ 0) :
    partitionFn c u v B Chat =
      seqCoboundedLim fun w : Fin (m - n) → ℂ ↦
        (B.trace ^ (m - n))⁻¹ * (∏ r : Fin (m - n), (c / w r) ^ m) *
          partitionFn c (extendFinLe hnm u w) v B Chat :=
  (seqCoboundedTendsto_partitionFn_row_le hc hnm u v B Chat hB).seqCoboundedLim_eq.symm

/-- Undivided `(n - m)`-step sequential cobounded column reduction (`m ≤ n`): when `c ≠ 0`,
`(∏ r, (c / (-w_r))^n) * Z_{nn}(ū | extendFinLe hmn v w | B | Ĉ)` converges sequentially along
`Bornology.cobounded ℂ` (from `w_{n-m-1}` down to `w_0`) to
`tr(Ĉ)^{n-m} * Z_{nm}(ū | v̄ | B | Ĉ)`. -/
theorem seqCoboundedTendsto_mul_partitionFn_col_le {c : ℂ} (hc : c ≠ 0) {n m : ℕ}
    (hmn : m ≤ n) (u : Fin n → ℂ) (v : Fin m → ℂ) (B Chat : Matrix (Fin 2) (Fin 2) ℂ) :
    SeqCoboundedTendsto
      (fun w : Fin (n - m) → ℂ ↦
        (∏ r : Fin (n - m), (c / (-w r)) ^ n) *
          partitionFn c u (extendFinLe hmn v w) B Chat)
      (Chat.trace ^ (n - m) * partitionFn c u v B Chat) := by
  have hgen := seqCoboundedTendsto_prod_of_step
    (fun k w ↦ partitionFn c u (Fin.append v w) B Chat)
    (fun z ↦ (c / (-z)) ^ n) Chat.trace
    (fun w ↦ by rw [Subsingleton.elim w finZeroElim])
    (fun k w ↦ by
      refine (tendsto_partitionFn_snoc_col hc u (Fin.append v w) B Chat).congr fun z ↦ ?_
      rw [← fin_append_snoc_comp_cast, partitionFn_comp_finCast_right])
    (n - m)
  rw [fin_append_zero_eq_cast, partitionFn_comp_finCast_right] at hgen
  have hfun : (fun w : Fin (n - m) → ℂ ↦
      (∏ r : Fin (n - m), (c / (-w r)) ^ n) *
        partitionFn c u (extendFinLe hmn v w) B Chat) =
      fun w ↦ (∏ r : Fin (n - m), (c / (-w r)) ^ n) *
        partitionFn c u (Fin.append v w) B Chat := by
    funext w; rw [extendFinLe_def, partitionFn_comp_finCast_right]
  rwa [hfun]

/-- Sequential `(n - m)`-step cobounded column reduction (`m ≤ n`) from the square lattice `Z_{nn}`
down to the rectangular lattice `Z_{nm}` when `c ≠ 0` and `tr(Ĉ) ≠ 0`. -/
theorem seqCoboundedTendsto_partitionFn_col_le {c : ℂ} (hc : c ≠ 0) {n m : ℕ}
    (hmn : m ≤ n) (u : Fin n → ℂ) (v : Fin m → ℂ) (B Chat : Matrix (Fin 2) (Fin 2) ℂ)
    (hChat : Chat.trace ≠ 0) :
    SeqCoboundedTendsto
      (fun w : Fin (n - m) → ℂ ↦
        (Chat.trace ^ (n - m))⁻¹ * (∏ r : Fin (n - m), (c / (-w r)) ^ n) *
          partitionFn c u (extendFinLe hmn v w) B Chat)
      (partitionFn c u v B Chat) := by
  have hm := (seqCoboundedTendsto_mul_partitionFn_col_le hc hmn u v B Chat).const_mul
    (Chat.trace ^ (n - m))⁻¹
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero (n - m) hChat), one_mul] at hm
  simpa only [mul_assoc] using hm

/-- Sequential-limit formula expressing `Z_{nm}(ū | v̄ | B | Ĉ)` (`m ≤ n`) as the `(n - m)`-fold
sequential cobounded limit of `tr(Ĉ)^{-(n-m)} ∏_r (c / (-w_r))^n Z_{nn}` when `c ≠ 0` and
`tr(Ĉ) ≠ 0`. -/
theorem partitionFn_eq_seqCoboundedLim_col_le {c : ℂ} (hc : c ≠ 0) {n m : ℕ}
    (hmn : m ≤ n) (u : Fin n → ℂ) (v : Fin m → ℂ) (B Chat : Matrix (Fin 2) (Fin 2) ℂ)
    (hChat : Chat.trace ≠ 0) :
    partitionFn c u v B Chat =
      seqCoboundedLim fun w : Fin (n - m) → ℂ ↦
        (Chat.trace ^ (n - m))⁻¹ * (∏ r : Fin (n - m), (c / (-w r)) ^ n) *
          partitionFn c u (extendFinLe hmn v w) B Chat :=
  (seqCoboundedTendsto_partitionFn_col_le hc hmn u v B Chat hChat).seqCoboundedLim_eq.symm

end Papers.arxiv_2509_11797
