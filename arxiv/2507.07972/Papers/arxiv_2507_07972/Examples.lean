module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Garimella, Austin Ebel, Brandon
   Reagen, "EinHops: Einsum Notation for Expressive Homomorphic Operations on RNS-CKKS Tensors",
   arXiv:2507.07972v1, https://arxiv.org/abs/2507.07972. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2507_07972.Packing

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linter.Style

/-!
# Paper Benchmark Operations, Running Examples, and Joint Non-Vacuity Witnesses
(Listings 1–5, Figures 2–6, Table 1, and Section 6.2.3 of `arXiv:2507.07972v1`)

This module instantiates the general EinHops framework on the concrete einsum expressions,
running examples, level budgets, and slot-capacity configurations presented in
`main.tex` (as well as repeated-label operations such as trace `"ii->"` and diagonal `"ii->i"` /
`"i->ii"`):

- Listing 2 / Table 1 unary operations: transpose (`"ij->ji"`), full sum (`"ij->"`), column sum
  (`"ij->j"`), and row sum (`"ij->i"`).
- Repeated-index operations: matrix trace (`"ii->"`), matrix diagonal (`"ii->i"`), and diagonal
  embedding (`"i->ii"`), including end-to-end `einHopsEval` trace verification.
- Listing 3 / Table 1 matrix-vector product (`"ij,j->i"`), proving equivalence to `Matrix.mulVec`.
- Listing 5 / Section 4.4 / Figure 6 matrix-matrix multiplication (`"ij,jk->ik"`), proving
  equivalence to `Matrix.mul`, verifying the exact broadcast layout `"jik"`, power-of-two padded
  shapes `(4,8)` and `(8,2)`, stride `8`, `log₂(8) = 3` reduction rotations, level `3`, and exact
  end-to-end EinHops execution on the Listing 5 `arange` matrices.
- Listing 1 / Table 1 batched matrix multiplication (`"bij,bjk->bik"`).
- Listing 4 / Section 6.2.3 multi-head self-attention scores (`"bthd,bThd->bhtT"`), verifying exact
  slot capacity `2 * 8 * 8 * 8 * 16 = 16384 = 2^14` slots for `(b=2, t=T=5, h=8, d=16)`.
- Table 1 ternary and 5-D operations: 3-way Hadamard (`"ij,ij,ij->ij"`, depth `2`), chained matrix
  multiplication (`"ij,jk,kl->il"`, depth `4`), bilinear transform (`"ik,jkl,il->ij"`, depth `4`),
  and 5-D tensor contraction (`"pqrs,tuqvr->pstuv"`, 4096 slots).
- Figure 4 bottom sharpness witness showing inner expansion `(4,1) → (4,2)` strictly requires a
  non-identity slot permutation (moving slot `1` to slot `2`).

All theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2507_07972

open Matrix

/-! ### Helper Constructors for 1-D and 2-D Axis-Labeled Tensors -/

/-- Construct a `PosVal` on a 1-axis list `[a]` from a single index `x : Fin (dim a)`. -/
public def val1 {α : Type*} {dim : α → ℕ} (a : α) (x : Fin (dim a)) : PosVal dim [a] :=
  fun i ↦ ⟨x.val, by
    have hax : [a][i] = a := by
      change [a][i.val] = a
      simp
    rw [hax]
    exact x.isLt⟩

/-- Construct a `PosVal` on a 2-axis list `[a, b]` (allowing `a = b`) from `(x, y)`. -/
public def val2 {α : Type*} {dim : α → ℕ} (a b : α) (x : Fin (dim a)) (y : Fin (dim b)) :
    PosVal dim [a, b] :=
  fun i ↦
    match i with
    | ⟨0, _⟩ => x
    | ⟨1, _⟩ => y

/-- View a `Matrix (Fin (dim a)) (Fin (dim b)) R` as a 2-D `Tensor` on axes `[a, b]`. -/
public def matrixToTensor {α R : Type*} {dim : α → ℕ}
    (a b : α) (M : Matrix (Fin (dim a)) (Fin (dim b)) R) : Tensor dim [a, b] R :=
  fun x ↦ M (x 0) (x 1)

/-- View a vector `Fin (dim a) → R` as a 1-D `Tensor` on axis `[a]`. -/
public def vecToTensor {α R : Type*} {dim : α → ℕ}
    (a : α) (v : Fin (dim a) → R) : Tensor dim [a] R :=
  fun x ↦ v (x 0)

/-! ### Unary Matrix Operations and Repeated-Index Operations (Listing 2 & Table 1) -/

/-- Einsum spec for matrix transpose `"ij -> ji"` (`main.tex:283, 541`). -/
@[expose]
public def transposeSpec : EinsumSpec Char 1 where
  opAxes _ := ['i', 'j']
  outAxes := ['j', 'i']
  outAxes_subset a ha := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact ⟨0, by decide⟩

/-- Einsum spec for full matrix sum `"ij ->"` (`main.tex:284, 542`). -/
@[expose]
public def matSumSpec : EinsumSpec Char 1 where
  opAxes _ := ['i', 'j']
  outAxes := []
  outAxes_subset _ ha := absurd ha List.not_mem_nil

/-- Einsum spec for column sum `"ij -> j"` (`main.tex:285, 543`). -/
@[expose]
public def colSumSpec : EinsumSpec Char 1 where
  opAxes _ := ['i', 'j']
  outAxes := ['j']
  outAxes_subset a ha := by
    rw [List.mem_singleton] at ha
    subst ha
    exact ⟨0, by decide⟩

/-- Einsum spec for row sum `"ij -> i"` (`main.tex:286, 544`). -/
@[expose]
public def rowSumSpec : EinsumSpec Char 1 where
  opAxes _ := ['i', 'j']
  outAxes := ['i']
  outAxes_subset a ha := by
    rw [List.mem_singleton] at ha
    subst ha
    exact ⟨0, by decide⟩

/-- Einsum spec for matrix trace `"ii ->"` with repeated intra-operand index (`main.tex:255`). -/
@[expose]
public def traceSpec : EinsumSpec Char 1 where
  opAxes _ := ['i', 'i']
  outAxes := []
  outAxes_subset _ ha := absurd ha List.not_mem_nil

/-- Einsum spec for matrix diagonal `"ii -> i"` with repeated intra-operand index. -/
@[expose]
public def diagSpec : EinsumSpec Char 1 where
  opAxes _ := ['i', 'i']
  outAxes := ['i']
  outAxes_subset a ha := by
    rw [List.mem_singleton] at ha
    subst ha
    exact ⟨0, by decide⟩

/-- Einsum spec for diagonal matrix embedding `"i -> ii"` with repeated output index. -/
@[expose]
public def diagflatSpec : EinsumSpec Char 1 where
  opAxes _ := ['i']
  outAxes := ['i', 'i']
  outAxes_subset a ha := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact ⟨0, by decide⟩

/-- Evaluating `"ij -> ji"` on a matrix recovers `Matrix.transpose` (`main.tex:283`). -/
public theorem evalEinsum_transpose {R : Type*} [CommSemiring R] (dim : Char → ℕ)
    (M : Matrix (Fin (dim 'i')) (Fin (dim 'j')) R)
    (j : Fin (dim 'j')) (i : Fin (dim 'i')) :
    evalEinsum transposeSpec dim (fun _ ↦ matrixToTensor 'i' 'j' M) (val2 'j' 'i' j i) =
      Mᵀ j i := by
  have hcons : PosVal.Consistent (val2 (dim := dim) 'j' 'i' j i) :=
    PosVal.consistent_of_nodup (by decide : (['j', 'i'] : List Char).Nodup) _
  have hev := evalEinsum_apply_of_consistent transposeSpec dim
    (fun _ ↦ matrixToTensor 'i' 'j' M) hcons
  rw [hev]
  have hC : contractAxes transposeSpec = [] := by
    rw [contractAxes_eq, allAxes_eq]
    decide
  have hC_len : (contractAxes transposeSpec).length = 0 := by rw [hC]; rfl
  let c0 : PosVal dim (contractAxes transposeSpec) :=
    fun a ↦ absurd (Nat.lt_of_lt_of_eq a.isLt hC_len) (Nat.not_lt_zero _)
  rw [Finset.sum_eq_single c0]
  · rw [Fin.prod_univ_one]
    unfold matrixToTensor
    have h1 : (restrictPos (opAxes_subset_broadcast transposeSpec 0)
        (joinPos c0 (restrictPos (fun _ h ↦ List.mem_dedup.mp h) (val2 'j' 'i' j i)))
        ⟨0, by decide⟩).val = i.val := by
      have hB : broadcastAxes transposeSpec = ['j', 'i'] := by rw [broadcastAxes_eq, hC]; rfl
      have hr1 := restrictPos_apply_of_nodup (broadcastAxes_nodup transposeSpec)
        (opAxes_subset_broadcast transposeSpec 0)
        (joinPos c0 (restrictPos (fun _ h ↦ List.mem_dedup.mp h) (val2 'j' 'i' j i)))
        ⟨0, by decide⟩ (findAxisPos (broadcastAxes transposeSpec) 'i' (by rw [hB]; decide))
        (getElem_findAxisPos _ _ _)
      have hj := joinPos_right c0
        (restrictPos (fun _ h ↦ List.mem_dedup.mp h) (val2 'j' 'i' j i))
        ⟨1, by decide⟩
      have hpos : findAxisPos (broadcastAxes transposeSpec) 'i' (by rw [hB]; decide) =
          ⟨(contractAxes transposeSpec).length + 1, by
            rw [broadcastAxes_eq, List.length_append, hC_len]; decide⟩ := by
        let jdx : Fin (broadcastAxes transposeSpec).length :=
          ⟨(contractAxes transposeSpec).length + 1, by
            rw [broadcastAxes_eq, List.length_append, hC_len]; decide⟩
        have heq : (broadcastAxes transposeSpec)[findAxisPos (broadcastAxes transposeSpec) 'i'
            (by rw [hB]; decide)] = (broadcastAxes transposeSpec)[jdx] := by
          rw [getElem_findAxisPos]
          simp only [jdx, Fin.getElem_fin, hB, hC_len, zero_add, List.getElem_cons_succ,
            List.getElem_cons_zero]
        exact List.nodup_iff_injective_getElem.mp (broadcastAxes_nodup transposeSpec) heq
      have hr2 := restrictPos_apply_of_nodup (by decide : transposeSpec.outAxes.Nodup)
        (fun _ h ↦ List.mem_dedup.mp h) (val2 (dim := dim) 'j' 'i' j i)
        ⟨1, by decide⟩ ⟨1, by decide⟩ rfl
      rw [hpos] at hr1
      exact hr1.trans (hj.trans hr2)
    have h2 : (restrictPos (opAxes_subset_broadcast transposeSpec 0)
        (joinPos c0 (restrictPos (fun _ h ↦ List.mem_dedup.mp h) (val2 'j' 'i' j i)))
        ⟨1, by decide⟩).val = j.val := by
      have hB : broadcastAxes transposeSpec = ['j', 'i'] := by rw [broadcastAxes_eq, hC]; rfl
      have hr1 := restrictPos_apply_of_nodup (broadcastAxes_nodup transposeSpec)
        (opAxes_subset_broadcast transposeSpec 0)
        (joinPos c0 (restrictPos (fun _ h ↦ List.mem_dedup.mp h) (val2 'j' 'i' j i)))
        ⟨1, by decide⟩ (findAxisPos (broadcastAxes transposeSpec) 'j' (by rw [hB]; decide))
        (getElem_findAxisPos _ _ _)
      have hj := joinPos_right c0
        (restrictPos (fun _ h ↦ List.mem_dedup.mp h) (val2 'j' 'i' j i))
        ⟨0, by decide⟩
      have hpos : findAxisPos (broadcastAxes transposeSpec) 'j' (by rw [hB]; decide) =
          ⟨(contractAxes transposeSpec).length + 0, by
            rw [broadcastAxes_eq, List.length_append, hC_len]; decide⟩ := by
        let jdx : Fin (broadcastAxes transposeSpec).length :=
          ⟨(contractAxes transposeSpec).length + 0, by
            rw [broadcastAxes_eq, List.length_append, hC_len]; decide⟩
        have heq : (broadcastAxes transposeSpec)[findAxisPos (broadcastAxes transposeSpec) 'j'
            (by rw [hB]; decide)] = (broadcastAxes transposeSpec)[jdx] := by
          rw [getElem_findAxisPos]
          simp only [jdx, Fin.getElem_fin, hB, hC_len, zero_add, List.getElem_cons_zero]
        exact List.nodup_iff_injective_getElem.mp (broadcastAxes_nodup transposeSpec) heq
      have hr2 := restrictPos_apply_of_nodup (by decide : transposeSpec.outAxes.Nodup)
        (fun _ h ↦ List.mem_dedup.mp h) (val2 (dim := dim) 'j' 'i' j i)
        ⟨0, by decide⟩ ⟨0, by decide⟩ rfl
      rw [hpos] at hr1
      exact hr1.trans (hj.trans hr2)
    congr 1
    · exact Fin.ext h1
    · exact Fin.ext h2
  · intro c _ hne
    exfalso
    apply hne
    ext a
    exact absurd (Nat.lt_of_lt_of_eq a.isLt hC_len) (Nat.not_lt_zero _)
  · intro hmem
    exact absurd (Finset.mem_univ c0) hmem

private theorem sum_posVal_singleton {α R : Type*} [AddCommMonoid R]
    {dim : α → ℕ} {C : List α} {a : α} (hC : C = [a]) (f : PosVal dim C → R) :
    (∑ c : PosVal dim C, f c) =
      ∑ x : Fin (dim a), f (fun i ↦ Fin.cast (by subst hC; simp) x) := by
  subst hC
  let e : Fin (dim a) ≃ PosVal dim [a] :=
    { toFun := fun x i ↦ Fin.cast (by simp) x
      invFun := fun c ↦ c 0
      left_inv := fun _ ↦ rfl
      right_inv := fun c ↦ by
        ext i
        have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
        subst hi
        rfl }
  exact (Equiv.sum_comp e f).symm

/-- Evaluating `"ii ->"` on a square matrix computes `Matrix.trace M = ∑ i, M i i`
(`main.tex:255`). -/
public theorem evalEinsum_trace {R : Type*} [CommSemiring R] (dim : Char → ℕ)
    (M : Matrix (Fin (dim 'i')) (Fin (dim 'i')) R) :
    evalEinsum traceSpec dim (fun _ ↦ matrixToTensor 'i' 'i' M)
        (fun k ↦ Fin.elim0 k) = M.trace := by
  have hcons : PosVal.Consistent (fun k : Fin traceSpec.outAxes.length ↦
      (Fin.elim0 k : Fin (dim traceSpec.outAxes[k]))) :=
    PosVal.consistent_of_nodup (by decide : ([] : List Char).Nodup) _
  have hev := evalEinsum_apply_of_consistent traceSpec dim
    (fun _ ↦ matrixToTensor 'i' 'i' M) hcons
  rw [hev]
  have hC : contractAxes traceSpec = ['i'] := by rw [contractAxes_eq, allAxes_eq]; decide
  rw [sum_posVal_singleton hC]
  simp only [Matrix.trace, Matrix.diag]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.prod_univ_one]
  unfold matrixToTensor
  let jc := findAxisPos (contractAxes traceSpec) 'i' (by rw [hC]; decide)
  let c : PosVal dim (contractAxes traceSpec) := fun t ↦ Fin.cast (by
    have ht : t.val = 0 :=
      Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq t.isLt (congrArg List.length hC))
    rw [Fin.getElem_fin]
    simp only [hC, ht]
    rfl) i
  have h0 : (restrictPos (opAxes_subset_broadcast traceSpec 0)
      (joinPos c (restrictPos (fun _ h ↦ List.mem_dedup.mp h) fun k ↦ Fin.elim0 k))
      ⟨0, by decide⟩).val = i.val := by
    have hj := restrictPos_joinPos_left (broadcastAxes_nodup traceSpec)
      (opAxes_subset_broadcast traceSpec 0) c
      (restrictPos (fun _ h ↦ List.mem_dedup.mp h) fun k ↦ Fin.elim0 k)
      ⟨0, by decide⟩ jc (by rw [getElem_findAxisPos]; rfl)
    exact hj.trans (by simp only [c, Fin.val_cast])
  have h1 : (restrictPos (opAxes_subset_broadcast traceSpec 0)
      (joinPos c (restrictPos (fun _ h ↦ List.mem_dedup.mp h) fun k ↦ Fin.elim0 k))
      ⟨1, by decide⟩).val = i.val := by
    have hj := restrictPos_joinPos_left (broadcastAxes_nodup traceSpec)
      (opAxes_subset_broadcast traceSpec 0) c
      (restrictPos (fun _ h ↦ List.mem_dedup.mp h) fun k ↦ Fin.elim0 k)
      ⟨1, by decide⟩ jc (by rw [getElem_findAxisPos]; rfl)
    exact hj.trans (by simp only [c, Fin.val_cast])
  congr 1
  · exact Fin.ext h0
  · exact Fin.ext h1

/-- Evaluating `"ii -> i"` on a square matrix extracts its main diagonal `i ↦ M i i`. -/
public theorem evalEinsum_diag {R : Type*} [CommSemiring R] (dim : Char → ℕ)
    (M : Matrix (Fin (dim 'i')) (Fin (dim 'i')) R) (i : Fin (dim 'i')) :
    evalEinsum diagSpec dim (fun _ ↦ matrixToTensor 'i' 'i' M) (val1 'i' i) = M i i := by
  have hcons : PosVal.Consistent (val1 (dim := dim) 'i' i) :=
    PosVal.consistent_of_nodup (by decide : (['i'] : List Char).Nodup) _
  have hev := evalEinsum_apply_of_consistent diagSpec dim
    (fun _ ↦ matrixToTensor 'i' 'i' M) hcons
  rw [hev]
  have hC : contractAxes diagSpec = [] := by rw [contractAxes_eq, allAxes_eq]; decide
  have hC_len : (contractAxes diagSpec).length = 0 := by rw [hC]; rfl
  let c0 : PosVal dim (contractAxes diagSpec) :=
    fun a ↦ absurd (Nat.lt_of_lt_of_eq a.isLt hC_len) (Nat.not_lt_zero _)
  rw [Finset.sum_eq_single c0]
  · rw [Fin.prod_univ_one]
    unfold matrixToTensor
    have hr2 := restrictPos_apply_of_nodup (by decide : diagSpec.outAxes.Nodup)
      (fun _ h ↦ List.mem_dedup.mp h) (val1 (dim := dim) 'i' i)
      ⟨0, by decide⟩ ⟨0, by decide⟩ rfl
    have h0 : (restrictPos (opAxes_subset_broadcast diagSpec 0)
        (joinPos c0 (restrictPos (fun _ h ↦ List.mem_dedup.mp h) (val1 'i' i)))
        ⟨0, by decide⟩).val = i.val := by
      have hj := restrictPos_joinPos_right (broadcastAxes_nodup diagSpec)
        (opAxes_subset_broadcast diagSpec 0) c0
        (restrictPos (fun _ h ↦ List.mem_dedup.mp h) (val1 'i' i)) ⟨0, by decide⟩
        ⟨0, by decide⟩ rfl
      exact hj.trans hr2
    have h1 : (restrictPos (opAxes_subset_broadcast diagSpec 0)
        (joinPos c0 (restrictPos (fun _ h ↦ List.mem_dedup.mp h) (val1 'i' i)))
        ⟨1, by decide⟩).val = i.val := by
      have hj := restrictPos_joinPos_right (broadcastAxes_nodup diagSpec)
        (opAxes_subset_broadcast diagSpec 0) c0
        (restrictPos (fun _ h ↦ List.mem_dedup.mp h) (val1 'i' i)) ⟨1, by decide⟩
        ⟨0, by decide⟩ rfl
      exact hj.trans hr2
    congr 1
    · exact Fin.ext h0
    · exact Fin.ext h1
  · intro c _ hne
    exfalso
    apply hne
    ext a
    exact absurd (Nat.lt_of_lt_of_eq a.isLt hC_len) (Nat.not_lt_zero _)
  · intro hmem
    exact absurd (Finset.mem_univ c0) hmem

/-- Evaluating `"i -> ii"` on a vector embeds it onto the diagonal of a square matrix (`M i j =
if i = j then v i else 0`). -/
public theorem evalEinsum_diagflat {R : Type*} [CommSemiring R] (dim : Char → ℕ)
    (v : Fin (dim 'i') → R) (i j : Fin (dim 'i')) :
    evalEinsum diagflatSpec dim (fun _ ↦ vecToTensor 'i' v) (val2 'i' 'i' i j) =
      if i = j then v i else 0 := by
  by_cases hij : i = j
  · subst hij
    have hcons : PosVal.Consistent (val2 (dim := dim) 'i' 'i' i i) :=
      (PosVal.consistent_iff _).mpr fun p q _ ↦ by
        fin_cases p <;> fin_cases q <;> rfl
    have hev := evalEinsum_apply_of_consistent diagflatSpec dim
      (fun _ ↦ vecToTensor 'i' v) hcons
    rw [hev, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    have hC : contractAxes diagflatSpec = [] := by rw [contractAxes_eq, allAxes_eq]; decide
    have hC_len : (contractAxes diagflatSpec).length = 0 := by rw [hC]; rfl
    let c0 : PosVal dim (contractAxes diagflatSpec) :=
      fun a ↦ absurd (Nat.lt_of_lt_of_eq a.isLt hC_len) (Nat.not_lt_zero _)
    rw [Finset.sum_eq_single c0]
    · rw [Fin.prod_univ_one]
      unfold vecToTensor
      have h0 : (restrictPos (opAxes_subset_broadcast diagflatSpec 0)
          (joinPos c0 (restrictPos (fun _ h ↦ List.mem_dedup.mp h) (val2 'i' 'i' i i)))
          ⟨0, by decide⟩).val = i.val := by
        have hr1 := restrictPos_joinPos_right (broadcastAxes_nodup diagflatSpec)
          (opAxes_subset_broadcast diagflatSpec 0) c0
          (restrictPos (fun _ h ↦ List.mem_dedup.mp h) (val2 'i' 'i' i i)) ⟨0, by decide⟩
          ⟨0, by decide⟩ rfl
        have hr2 := restrictPos_apply_of_consistent (fun _ h ↦ List.mem_dedup.mp h) hcons
          ⟨0, by decide⟩ ⟨0, by decide⟩ rfl
        exact hr1.trans hr2
      congr 1
      exact Fin.ext h0
    · intro c _ hne
      exfalso
      apply hne
      ext a
      exact absurd (Nat.lt_of_lt_of_eq a.isLt hC_len) (Nat.not_lt_zero _)
    · intro hmem
      exact absurd (Finset.mem_univ c0) hmem
  · have hnc : ¬ PosVal.Consistent (val2 (dim := dim) 'i' 'i' i j) := fun hc ↦
      hij (Fin.ext ((PosVal.consistent_iff _).mp hc 0 1 rfl))
    have hev := evalEinsum_apply_of_not_consistent diagflatSpec dim
      (fun _ ↦ vecToTensor 'i' v) hnc
    rw [hev, ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]

/-- Joint non-vacuity and end-to-end EinHops correctness witness for matrix trace `"ii ->"`
on a `4 × 4` matrix packed into `16 = 2^4` CKKS slots (`traceSpec`). -/
public theorem trace_einHops_witness :
    let exp : Char → ℕ := fun _ ↦ 2
    broadcastAxes traceSpec = ['i'] ∧
      einHopsMultDepth traceSpec = 2 ∧
      (∀ (hfit : shapeProd (fun a ↦ 2 ^ exp a) (broadcastAxes traceSpec) ≤ 2 ^ 4)
         (hfit_ops : ∀ r, shapeProd (fun a ↦ 2 ^ exp a) (traceSpec.opAxes r) ≤ 2 ^ 4),
        let M : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j ↦ (4 * i.val + j.val + 1 : ℤ)
        let out := einHopsEval traceSpec exp 4 4 4 hfit hfit_ops
          (fun _ ↦ packTensor (fun _ _ ↦ Nat.two_pow_pos 2)
            (zeroPadTensor (matrixToTensor (dim := fun _ ↦ 4) 'i' 'i' M)))
        unpackTensor (axes := traceSpec.outAxes) (fun _ _ ↦ Nat.two_pow_pos 2)
          (by decide) out (fun k ↦ Fin.elim0 k) = M.trace) ∧
      (Matrix.of fun (i j : Fin 4) ↦ (4 * i.val + j.val + 1 : ℤ)).trace = 34 := by
  dsimp only
  have hC : contractAxes traceSpec = ['i'] := by rw [contractAxes_eq, allAxes_eq]; decide
  have hB : broadcastAxes traceSpec = ['i'] := by rw [broadcastAxes_eq, hC]; rfl
  have hd1 : treeMulDepth 1 = 0 := by rw [treeMulDepth_eq_clog (by decide)]; decide
  refine ⟨hB, ?_, ?_, by decide⟩
  · rw [einHopsMultDepth_eq, hB, hC, hd1]; decide
  · intro hfit hfit_ops
    let dim : Char → ℕ := fun _ ↦ 4
    let exp : Char → ℕ := fun _ ↦ 2
    let M : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j ↦ (4 * i.val + j.val + 1 : ℤ)
    have hpad : ∀ a, dim a ≤ 2 ^ exp a := fun _ ↦ le_refl 4
    have h1 := einHopsEval_unpack_logical (by decide : 1 ≤ 1) traceSpec exp hpad hfit hfit_ops
      (by decide) (by decide : 2 ^ 4 ≤ 4 * 4)
      (fun _ ↦ matrixToTensor (dim := dim) 'i' 'i' M)
      (fun k : Fin traceSpec.outAxes.length ↦ Fin.elim0 k)
    have hemb : embedPos hpad (fun k : Fin traceSpec.outAxes.length ↦
        (Fin.elim0 k : Fin (dim traceSpec.outAxes[k]))) =
        (fun k : Fin traceSpec.outAxes.length ↦ Fin.elim0 k) := by
      ext k; exact Fin.elim0 k
    rw [hemb] at h1
    exact h1.trans (evalEinsum_trace dim M)

/-- Column sum `"ij -> j"` keeps input axes `['i', 'j']` aligned as `broadcastAxes` (outer
contraction, NOP alignment, `main.tex:459, 543`), whereas row sum `"ij -> i"` requires transposing
to `['j', 'i']` (`main.tex:462, 544`). -/
public theorem colSum_vs_rowSum_layout :
    broadcastAxes colSumSpec = ['i', 'j'] ∧
      colSumSpec.opAxes 0 <:+ broadcastAxes colSumSpec ∧
      einHopsMultDepth colSumSpec = 1 ∧
      broadcastAxes rowSumSpec = ['j', 'i'] ∧
      ¬ (rowSumSpec.opAxes 0 <:+ broadcastAxes rowSumSpec) ∧
      einHopsMultDepth rowSumSpec = 2 := by
  have hcolC : contractAxes colSumSpec = ['i'] := by rw [contractAxes_eq, allAxes_eq]; decide
  have hrowC : contractAxes rowSumSpec = ['j'] := by rw [contractAxes_eq, allAxes_eq]; decide
  have hcolB : broadcastAxes colSumSpec = ['i', 'j'] := by rw [broadcastAxes_eq, hcolC]; rfl
  have hrowB : broadcastAxes rowSumSpec = ['j', 'i'] := by rw [broadcastAxes_eq, hrowC]; rfl
  have hd1 : treeMulDepth 1 = 0 := by rw [treeMulDepth_eq_clog (by decide)]; decide
  refine ⟨hcolB, ?_, ?_, hrowB, ?_, ?_⟩
  · rw [hcolB]; decide
  · rw [einHopsMultDepth_eq, hcolB, hcolC, hd1]; decide
  · rw [hrowB]; decide
  · rw [einHopsMultDepth_eq, hrowB, hrowC, hd1]; decide

/-! ### Matrix-Vector & Matrix-Matrix Multiplication (Listings 3, 5 & Section 4.4) -/

/-- Einsum spec for matrix-vector product `"ij, j -> i"` (`main.tex:309`). -/
@[expose]
public def matVecSpec : EinsumSpec Char 2 where
  opAxes r := if r.val = 0 then ['i', 'j'] else ['j']
  outAxes := ['i']
  outAxes_subset a ha := by
    rw [List.mem_singleton] at ha
    subst ha
    exact ⟨0, by decide⟩

/-- Einsum spec for matrix-matrix multiplication `"ij, jk -> ik"`
(`main.tex:401, 484, 546`). -/
@[expose]
public def matMulSpec : EinsumSpec Char 2 where
  opAxes r := if r.val = 0 then ['i', 'j'] else ['j', 'k']
  outAxes := ['i', 'k']
  outAxes_subset a ha := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩

/-- Pair of operand tensors for `"ij, j -> i"`. -/
public def matVecOps {R : Type*} (dim : Char → ℕ)
    (A : Matrix (Fin (dim 'i')) (Fin (dim 'j')) R) (v : Fin (dim 'j') → R) :
    (r : Fin 2) → Tensor dim (matVecSpec.opAxes r) R
  | ⟨0, _⟩ => matrixToTensor 'i' 'j' A
  | ⟨1, _⟩ => vecToTensor 'j' v

/-- Pair of operand tensors for `"ij, jk -> ik"`. -/
public def matMulOps {R : Type*} (dim : Char → ℕ)
    (A : Matrix (Fin (dim 'i')) (Fin (dim 'j')) R)
    (B : Matrix (Fin (dim 'j')) (Fin (dim 'k')) R) :
    (r : Fin 2) → Tensor dim (matMulSpec.opAxes r) R
  | ⟨0, _⟩ => matrixToTensor 'i' 'j' A
  | ⟨1, _⟩ => matrixToTensor 'j' 'k' B

/-- Evaluating `"ij, j -> i"` recovers `Matrix.mulVec` (`A *ᵥ v`, `main.tex:309`). -/
public theorem evalEinsum_matVec {R : Type*} [CommSemiring R] (dim : Char → ℕ)
    (A : Matrix (Fin (dim 'i')) (Fin (dim 'j')) R) (v : Fin (dim 'j') → R)
    (i : Fin (dim 'i')) :
    evalEinsum matVecSpec dim (matVecOps dim A v) (val1 'i' i) = (A *ᵥ v) i := by
  have hcons : PosVal.Consistent (val1 (dim := dim) 'i' i) :=
    PosVal.consistent_of_nodup (by decide : (['i'] : List Char).Nodup) _
  rw [evalEinsum_apply_of_consistent matVecSpec dim _ hcons]
  have hC : contractAxes matVecSpec = ['j'] := by rw [contractAxes_eq, allAxes_eq]; decide
  rw [sum_posVal_singleton hC]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.prod_univ_two]
  let jc := findAxisPos (contractAxes matVecSpec) 'j' (by rw [hC]; decide)
  let c : PosVal dim (contractAxes matVecSpec) := fun t ↦ Fin.cast (by
    have ht : t.val = 0 := Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq t.isLt (congrArg List.length hC))
    rw [Fin.getElem_fin]
    simp only [hC, ht]
    rfl) j
  have hAi : (restrictPos (opAxes_subset_broadcast matVecSpec 0)
      (joinPos c (restrictPos (fun _ h ↦ List.mem_dedup.mp h) (val1 'i' i)))
      ⟨0, by decide⟩).val = i.val := by
    have hr := restrictPos_joinPos_right (broadcastAxes_nodup matVecSpec)
      (opAxes_subset_broadcast matVecSpec 0) c
      (restrictPos (fun _ h ↦ List.mem_dedup.mp h) (val1 'i' i)) ⟨0, by decide⟩
      ⟨0, by decide⟩ rfl
    have hr2 := restrictPos_apply_of_nodup (by decide : matVecSpec.outAxes.Nodup)
      (fun _ h ↦ List.mem_dedup.mp h) (val1 (dim := dim) 'i' i)
      ⟨0, by decide⟩ ⟨0, by decide⟩ rfl
    exact hr.trans hr2
  have hAj : (restrictPos (opAxes_subset_broadcast matVecSpec 0)
      (joinPos c (restrictPos (fun _ h ↦ List.mem_dedup.mp h) (val1 'i' i)))
      ⟨1, by decide⟩).val = j.val := by
    have hr := restrictPos_joinPos_left (broadcastAxes_nodup matVecSpec)
      (opAxes_subset_broadcast matVecSpec 0) c
      (restrictPos (fun _ h ↦ List.mem_dedup.mp h) (val1 'i' i)) ⟨1, by decide⟩
      jc (by rw [getElem_findAxisPos]; rfl)
    exact hr.trans (by simp only [c, Fin.val_cast])
  have hvj : (restrictPos (opAxes_subset_broadcast matVecSpec 1)
      (joinPos c (restrictPos (fun _ h ↦ List.mem_dedup.mp h) (val1 'i' i)))
      ⟨0, by decide⟩).val = j.val := by
    have hr := restrictPos_joinPos_left (broadcastAxes_nodup matVecSpec)
      (opAxes_subset_broadcast matVecSpec 1) c
      (restrictPos (fun _ h ↦ List.mem_dedup.mp h) (val1 'i' i)) ⟨0, by decide⟩
      jc (by rw [getElem_findAxisPos]; rfl)
    exact hr.trans (by simp only [c, Fin.val_cast])
  dsimp only [matVecOps, matrixToTensor, vecToTensor]
  congr 1
  · congr 1
    · exact Fin.ext hAi
    · exact Fin.ext hAj
  · congr 1
    exact Fin.ext hvj

/-- Evaluating `"ij, jk -> ik"` recovers standard matrix multiplication `A * B`
(`main.tex:401, 484`). -/
public theorem evalEinsum_matMul {R : Type*} [CommSemiring R] (dim : Char → ℕ)
    (A : Matrix (Fin (dim 'i')) (Fin (dim 'j')) R)
    (B : Matrix (Fin (dim 'j')) (Fin (dim 'k')) R)
    (i : Fin (dim 'i')) (k : Fin (dim 'k')) :
    evalEinsum matMulSpec dim (matMulOps dim A B) (val2 'i' 'k' i k) = (A * B) i k := by
  have hcons : PosVal.Consistent (val2 (dim := dim) 'i' 'k' i k) :=
    PosVal.consistent_of_nodup (by decide : (['i', 'k'] : List Char).Nodup) _
  rw [evalEinsum_apply_of_consistent matMulSpec dim _ hcons]
  have hC : contractAxes matMulSpec = ['j'] := by rw [contractAxes_eq, allAxes_eq]; decide
  rw [sum_posVal_singleton hC]
  simp only [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.prod_univ_two]
  let jc := findAxisPos (contractAxes matMulSpec) 'j' (by rw [hC]; decide)
  let c : PosVal dim (contractAxes matMulSpec) := fun t ↦ Fin.cast (by
    have ht : t.val = 0 := Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq t.isLt (congrArg List.length hC))
    rw [Fin.getElem_fin]
    simp only [hC, ht]
    rfl) j
  let y := val2 (dim := dim) 'i' 'k' i k
  have hAi : (restrictPos (opAxes_subset_broadcast matMulSpec 0)
      (joinPos c (restrictPos (fun _ h ↦ List.mem_dedup.mp h) y))
      ⟨0, by decide⟩).val = i.val := by
    have hr := restrictPos_joinPos_right (broadcastAxes_nodup matMulSpec)
      (opAxes_subset_broadcast matMulSpec 0) c
      (restrictPos (fun _ h ↦ List.mem_dedup.mp h) y) ⟨0, by decide⟩ ⟨0, by decide⟩ rfl
    have hr2 := restrictPos_apply_of_nodup (by decide : matMulSpec.outAxes.Nodup)
      (fun _ h ↦ List.mem_dedup.mp h) y ⟨0, by decide⟩ ⟨0, by decide⟩ rfl
    exact hr.trans hr2
  have hAj : (restrictPos (opAxes_subset_broadcast matMulSpec 0)
      (joinPos c (restrictPos (fun _ h ↦ List.mem_dedup.mp h) y))
      ⟨1, by decide⟩).val = j.val := by
    have hr := restrictPos_joinPos_left (broadcastAxes_nodup matMulSpec)
      (opAxes_subset_broadcast matMulSpec 0) c
      (restrictPos (fun _ h ↦ List.mem_dedup.mp h) y) ⟨1, by decide⟩
      jc (by rw [getElem_findAxisPos]; rfl)
    exact hr.trans (by simp only [c, Fin.val_cast])
  have hBj : (restrictPos (opAxes_subset_broadcast matMulSpec 1)
      (joinPos c (restrictPos (fun _ h ↦ List.mem_dedup.mp h) y))
      ⟨0, by decide⟩).val = j.val := by
    have hr := restrictPos_joinPos_left (broadcastAxes_nodup matMulSpec)
      (opAxes_subset_broadcast matMulSpec 1) c
      (restrictPos (fun _ h ↦ List.mem_dedup.mp h) y) ⟨0, by decide⟩
      jc (by rw [getElem_findAxisPos]; rfl)
    exact hr.trans (by simp only [c, Fin.val_cast])
  have hBk : (restrictPos (opAxes_subset_broadcast matMulSpec 1)
      (joinPos c (restrictPos (fun _ h ↦ List.mem_dedup.mp h) y))
      ⟨1, by decide⟩).val = k.val := by
    have hr := restrictPos_joinPos_right (broadcastAxes_nodup matMulSpec)
      (opAxes_subset_broadcast matMulSpec 1) c
      (restrictPos (fun _ h ↦ List.mem_dedup.mp h) y) ⟨1, by decide⟩ ⟨1, by decide⟩ rfl
    have hr2 := restrictPos_apply_of_nodup (by decide : matMulSpec.outAxes.Nodup)
      (fun _ h ↦ List.mem_dedup.mp h) y ⟨1, by decide⟩ ⟨1, by decide⟩ rfl
    exact hr.trans hr2
  dsimp only [matMulOps, matrixToTensor]
  congr 1
  · congr 1
    · exact Fin.ext hAi
    · exact Fin.ext hAj
  · congr 1
    · exact Fin.ext hBj
    · exact Fin.ext hBk

/-- Section 4.4 / Listing 5 / Figure 6 running example (`main.tex:399–401, 483–496`):
`(4,5) × (5,2) → (4,2)` padded to `(4,8)` and `(8,2)` uses broadcast order `"jik"` (`64 = 2^6`
slots), contraction stride `8`, `log₂(8) = 3` reduction rotations, multiplicative depth `3`,
and `einHopsEval` computes the exact Listing 5 matrix product (with entry `(0,0) = 95`). -/
public theorem section4_4_running_example :
    let dim : Char → ℕ := fun c ↦ if c = 'i' then 4 else if c = 'j' then 5 else 2
    let exp : Char → ℕ := fun c ↦ if c = 'i' then 2 else if c = 'j' then 3 else 1
    broadcastAxes matMulSpec = ['j', 'i', 'k'] ∧
      shapeProd (fun a ↦ 2 ^ exp a) (broadcastAxes matMulSpec) = 64 ∧
      axisStride (fun a ↦ 2 ^ exp a) (broadcastAxes matMulSpec) 'j' = 8 ∧
      reduceRotCount exp (contractAxes matMulSpec) = 3 ∧
      einHopsMultDepth matMulSpec = 3 ∧
      (∀ (hfit : shapeProd (fun a ↦ 2 ^ exp a) (broadcastAxes matMulSpec) ≤ 2 ^ 6)
         (hfit_ops : ∀ r, shapeProd (fun a ↦ 2 ^ exp a) (matMulSpec.opAxes r) ≤ 2 ^ 6),
        let A : Matrix (Fin (dim 'i')) (Fin (dim 'j')) ℤ :=
          Matrix.of fun i j ↦ (5 * i.val + j.val + 1 : ℤ)
        let B : Matrix (Fin (dim 'j')) (Fin (dim 'k')) ℤ :=
          Matrix.of fun j k ↦ (2 * j.val + k.val + 1 : ℤ)
        let out := einHopsEval matMulSpec exp 6 8 8 hfit hfit_ops
          (fun r ↦ packTensor (fun a _ ↦ Nat.two_pow_pos (exp a))
            (zeroPadTensor (matMulOps dim A B r)))
        ∀ (i : Fin (dim 'i')) (k : Fin (dim 'k')),
          unpackTensor (fun a _ ↦ Nat.two_pow_pos (exp a)) (by decide) out
            (embedPos (by intro a; dsimp only [dim, exp]; split_ifs <;> omega)
              (val2 'i' 'k' i k)) = (A * B) i k) ∧
      ((Matrix.of fun (i : Fin 4) (j : Fin 5) ↦ (5 * i.val + j.val + 1 : ℤ)) *
        (Matrix.of fun (j : Fin 5) (k : Fin 2) ↦ (2 * j.val + k.val + 1 : ℤ))) 0 0 = 95 := by
  dsimp only
  have hC : contractAxes matMulSpec = ['j'] := by rw [contractAxes_eq, allAxes_eq]; decide
  have hB : broadcastAxes matMulSpec = ['j', 'i', 'k'] := by rw [broadcastAxes_eq, hC]; rfl
  have hd2 : treeMulDepth 2 = 1 := by rw [treeMulDepth_eq_clog (by decide)]; decide
  refine ⟨hB, ?_, ?_, ?_, ?_, ?_, by decide⟩
  · rw [hB]; decide
  · rw [hB, axisStride_cons]; decide
  · rw [reduceRotCount_eq, hC]; decide
  · rw [einHopsMultDepth_eq, hB, hC, hd2]; decide
  · intro hfit hfit_ops i k
    let dim : Char → ℕ := fun c ↦ if c = 'i' then 4 else if c = 'j' then 5 else 2
    let exp : Char → ℕ := fun c ↦ if c = 'i' then 2 else if c = 'j' then 3 else 1
    let A : Matrix (Fin (dim 'i')) (Fin (dim 'j')) ℤ :=
      Matrix.of fun i j ↦ (5 * i.val + j.val + 1 : ℤ)
    let B : Matrix (Fin (dim 'j')) (Fin (dim 'k')) ℤ :=
      Matrix.of fun j k ↦ (2 * j.val + k.val + 1 : ℤ)
    have hpad : ∀ a, dim a ≤ 2 ^ exp a := fun a ↦ by
      dsimp only [dim, exp]
      split_ifs <;> omega
    have h1 := einHopsEval_unpack_logical (by decide : 1 ≤ 2) matMulSpec exp hpad hfit
      hfit_ops (by decide) (by decide : 2 ^ 6 ≤ 8 * 8) (matMulOps dim A B) (val2 'i' 'k' i k)
    exact h1.trans (evalEinsum_matMul dim A B i k)

/-! ### Batched MatMul, Multi-Head Attention, Ternary Ops, and 5-D Contraction (Table 1 & §6.2.3) -/

/-- Einsum spec for batched matrix multiplication `"bij, bjk -> bik"` (`main.tex:174, 551`). -/
@[expose]
public def batchedMatMulSpec : EinsumSpec Char 2 where
  opAxes r := if r.val = 0 then ['b', 'i', 'j'] else ['b', 'j', 'k']
  outAxes := ['b', 'i', 'k']
  outAxes_subset a ha := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩

/-- Einsum spec for multi-head self-attention scores `"bthd, bThd -> bhtT"`
(`main.tex:347, 604`). -/
@[expose]
public def mhaScoresSpec : EinsumSpec Char 2 where
  opAxes r := if r.val = 0 then ['b', 't', 'h', 'd'] else ['b', 'T', 'h', 'd']
  outAxes := ['b', 'h', 't', 'T']
  outAxes_subset a ha := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩

/-- Einsum spec for 3-way Hadamard product `"ij, ij, ij -> ij"` (`main.tex:552`). -/
@[expose]
public def hadamard3Spec : EinsumSpec Char 3 where
  opAxes _ := ['i', 'j']
  outAxes := ['i', 'j']
  outAxes_subset a ha := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact ⟨0, by decide⟩

/-- Einsum spec for chained matrix multiplication `"ij, jk, kl -> il"` (`main.tex:553`). -/
@[expose]
public def chainedMatMulSpec : EinsumSpec Char 3 where
  opAxes r := if r.val = 0 then ['i', 'j'] else if r.val = 1 then ['j', 'k'] else ['k', 'l']
  outAxes := ['i', 'l']
  outAxes_subset a ha := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩

/-- Einsum spec for bilinear transform `"ik, jkl, il -> ij"` (`main.tex:554`). -/
@[expose]
public def bilinearSpec : EinsumSpec Char 3 where
  opAxes r :=
    if r.val = 0 then ['i', 'k'] else if r.val = 1 then ['j', 'k', 'l'] else ['i', 'l']
  outAxes := ['i', 'j']
  outAxes_subset a ha := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩

/-- Einsum spec for 5-D tensor contraction `"pqrs, tuqvr -> pstuv"` (`main.tex:202, 555`). -/
@[expose]
public def tensorContract5DSpec : EinsumSpec Char 2 where
  opAxes r := if r.val = 0 then ['p', 'q', 'r', 's'] else ['t', 'u', 'q', 'v', 'r']
  outAxes := ['p', 's', 't', 'u', 'v']
  outAxes_subset a ha := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨1, by decide⟩

/-- Table 1 & Section 6.1/6.2.3 resource verification (`main.tex:551–555, 590, 604`):
- `batchedMatMulSpec` has depth `3` and contract axis `['j']`.
- `mhaScoresSpec` with `(b=2, t=5, T=5, h=8, d=16)` padded to `(2, 8, 8, 8, 16)` fits in exactly
  `16384 = 2^14` slots with depth `3` and `log₂(16) = 4` reduction rotations.
- `hadamard3Spec` needs no BSGS alignment or final mask and runs in depth `2 ≤ 3`.
- `chainedMatMulSpec` and `bilinearSpec` both have exact multiplicative depth `4`.
- `tensorContract5DSpec` with Table 1 input shapes `(2, 4, 8, 8)` and `(1, 4, 4, 2, 8)` fits in
  `4096 ≤ 16384 = 2^14` slots with depth `3`. -/
public theorem table1_and_mha_configurations :
    let expMha : Char → ℕ := fun c ↦
      if c = 'b' then 1 else if c = 't' then 3 else if c = 'T' then 3
      else if c = 'h' then 3 else 4
    let exp5D : Char → ℕ := fun c ↦
      if c = 'p' then 1 else if c = 'q' then 2 else if c = 'r' then 3
      else if c = 's' then 3 else if c = 't' then 0 else if c = 'u' then 2 else 1
    einHopsMultDepth batchedMatMulSpec = 3 ∧
      einHopsMultDepth mhaScoresSpec = 3 ∧
      shapeProd (fun a ↦ 2 ^ expMha a) (broadcastAxes mhaScoresSpec) = 16384 ∧
      reduceRotCount expMha (contractAxes mhaScoresSpec) = 4 ∧
      einHopsMultDepth hadamard3Spec = 2 ∧
      einHopsMultDepth chainedMatMulSpec = 4 ∧
      einHopsMultDepth bilinearSpec = 4 ∧
      einHopsMultDepth tensorContract5DSpec = 3 ∧
      shapeProd (fun a ↦ 2 ^ exp5D a) (broadcastAxes tensorContract5DSpec) = 4096 := by
  dsimp only
  have hd2 : treeMulDepth 2 = 1 := by rw [treeMulDepth_eq_clog (by decide)]; decide
  have hd3 : treeMulDepth 3 = 2 := by rw [treeMulDepth_eq_clog (by decide)]; decide
  have hbmC : contractAxes batchedMatMulSpec = ['j'] := by
    rw [contractAxes_eq, allAxes_eq]; decide
  have hbmB : broadcastAxes batchedMatMulSpec = ['j', 'b', 'i', 'k'] := by
    rw [broadcastAxes_eq, hbmC]; decide
  have hmhaC : contractAxes mhaScoresSpec = ['d'] := by
    rw [contractAxes_eq, allAxes_eq]; decide
  have hmhaB : broadcastAxes mhaScoresSpec = ['d', 'b', 'h', 't', 'T'] := by
    rw [broadcastAxes_eq, hmhaC]; decide
  have hhadC : contractAxes hadamard3Spec = [] := by
    rw [contractAxes_eq, allAxes_eq]; decide
  have hhadB : broadcastAxes hadamard3Spec = ['i', 'j'] := by
    rw [broadcastAxes_eq, hhadC]; decide
  have hchC : contractAxes chainedMatMulSpec = ['j', 'k'] := by
    rw [contractAxes_eq, allAxes_eq]; decide
  have hchB : broadcastAxes chainedMatMulSpec = ['j', 'k', 'i', 'l'] := by
    rw [broadcastAxes_eq, hchC]; decide
  have hbilC : contractAxes bilinearSpec = ['k', 'l'] := by
    rw [contractAxes_eq, allAxes_eq]; decide
  have hbilB : broadcastAxes bilinearSpec = ['k', 'l', 'i', 'j'] := by
    rw [broadcastAxes_eq, hbilC]; decide
  have h5dC : contractAxes tensorContract5DSpec = ['q', 'r'] := by
    rw [contractAxes_eq, allAxes_eq]; decide
  have h5dB : broadcastAxes tensorContract5DSpec = ['q', 'r', 'p', 's', 't', 'u', 'v'] := by
    rw [broadcastAxes_eq, h5dC]; decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [einHopsMultDepth_eq, hbmB, hbmC, hd2]; decide
  · rw [einHopsMultDepth_eq, hmhaB, hmhaC, hd2]; decide
  · rw [hmhaB]; decide
  · rw [reduceRotCount_eq, hmhaC]; decide
  · rw [einHopsMultDepth_eq, hhadB, hhadC, hd3]; decide
  · rw [einHopsMultDepth_eq, hchB, hchC, hd3]; decide
  · rw [einHopsMultDepth_eq, hbilB, hbilC, hd3]; decide
  · rw [einHopsMultDepth_eq, h5dB, h5dC, hd2]; decide
  · rw [h5dB]; decide

/-- Figure 4 (bottom) sharpness witness (`main.tex:429, 445`):
inserting an inner dimension `(4, 1) → (4, 2)` (axis list `['i'] ↦ ['i', 'j']` with `dim i = 4`,
`dim j = 2`) strides existing elements by `2` — mapping source slot `1` to target slot `2 ≠ 1`
and leaving target slot `1` as a placeholder (`none`) — so a non-identity slot-alignment matrix
is strictly required (unlike outer expansion `outerExpand_eq_nop`). -/
public theorem inner_expand_requires_permutation :
    let dim : Char → ℕ := fun c ↦ if c = 'i' then 4 else 2
    let hsub : ∀ a ∈ (['i'] : List Char), a ∈ (['i', 'j'] : List Char) := fun a ha ↦ by
      rw [List.mem_singleton] at ha
      subst ha
      decide
    let hpos₁ : ∀ a ∈ (['i'] : List Char), 0 < dim a := fun a ha ↦ by
      rw [List.mem_singleton] at ha
      subst ha
      decide
    let hpos₂ : ∀ a ∈ (['i', 'j'] : List Char), 0 < dim a := fun a ha ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> decide
    expandAlignSrc hsub hpos₁ hpos₂ (S := 8) (by decide) ⟨2, by decide⟩ = some ⟨1, by decide⟩ ∧
      expandAlignSrc hsub hpos₁ hpos₂ (S := 8) (by decide) ⟨1, by decide⟩ = none := by
  dsimp only
  let dim : Char → ℕ := fun c ↦ if c = 'i' then 4 else 2
  let hsub : ∀ a ∈ (['i'] : List Char), a ∈ (['i', 'j'] : List Char) := fun a ha ↦ by
    rw [List.mem_singleton] at ha; subst ha; decide
  let hpos₁ : ∀ a ∈ (['i'] : List Char), 0 < dim a := fun a ha ↦ by
    rw [List.mem_singleton] at ha; subst ha; decide
  let hpos₂ : ∀ a ∈ (['i', 'j'] : List Char), 0 < dim a := fun a ha ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> decide
  constructor
  · rw [expandAlignSrc_eq_some_of_zero hsub hpos₁ hpos₂ _ ⟨2, by decide⟩ (by decide)]
    · congr 1
      apply Fin.ext
      dsimp only
      rw [flatIdx_cons, flatIdx_nil, shapeProd_nil, mul_one, add_zero]
      have hres : (restrictPos hsub (unflatVal dim ['i', 'j'] hpos₂ 2) 0).val =
          (unflatVal dim ['i', 'j'] hpos₂ 2 0).val :=
        restrictPos_apply_of_nodup (by decide) hsub _ 0 0 rfl
      rw [hres, unflatVal_cons_head]
      decide
    · exact PosVal.consistent_of_nodup (by decide : (['i', 'j'] : List Char).Nodup) _
    · intro j hna
      fin_cases j
      · exact absurd (by decide : (['i', 'j'] : List Char)[0] ∈ ['i']) hna
      · change (unflatVal dim ['i', 'j'] hpos₂ 2 (0 : Fin 1).succ).val = 0
        rw [unflatVal_cons_tail, unflatVal_cons_head]
        decide
  · apply expandAlignSrc_eq_none_of_nonzero hsub hpos₁ hpos₂ _ ⟨1, by decide⟩
      ⟨1, by decide⟩ (by decide)
    change (unflatVal dim ['i', 'j'] hpos₂ 1 (0 : Fin 1).succ).val ≠ 0
    rw [unflatVal_cons_tail, unflatVal_cons_head]
    decide

attribute [nolint defsWithUnderscore]
  val1 val2 matrixToTensor vecToTensor transposeSpec matSumSpec colSumSpec rowSumSpec traceSpec
  diagSpec diagflatSpec matVecSpec matMulSpec matVecOps matMulOps batchedMatMulSpec mhaScoresSpec
  hadamard3Spec chainedMatMulSpec bilinearSpec tensorContract5DSpec

end Papers.arxiv_2507_07972
