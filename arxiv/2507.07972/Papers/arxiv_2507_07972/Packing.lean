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

public import Papers.arxiv_2507_07972.Einsum
public import Papers.arxiv_2507_07972.SlotOps

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Infix
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Ring

/-!
# EinHops Row-Major Slot Packing and End-to-End FHE Correctness
(Section 4 of `arXiv:2507.07972v1`)

This module formalizes the complete slot-level FHE implementation of EinHops
(`main.tex`, Section 4, lines 414–496, and Section 6.1, line 590):

- Row-major linear indexing (`flatIdx`), constructive unflattening (`unflatVal`), strides
  (`axisStride`), and slot packing/unpacking (`packTensor`, `unpackTensor`) into `S = 2^logS`
  CKKS slots, supporting general einsums including repeated axis labels.
- Outer dimension expansion is a `nop` on packed slot vectors (`outerExpand_eq_nop`,
  `main.tex:435–437`), whereas arbitrary / inner dimension expansion (including diagonal extraction
  for repeated intra-operand labels such as `"ii->"`) is realized via a BSGS slot-alignment matrix
  (`bsgs_expand_eq_pack_expandPlace`, `main.tex:428–433`).
- Multi-axis logarithmic rotate-and-sum broadcasting (`broadcastSlotsAxes`, `main.tex:439–451`),
  proving exact equivalence to `broadcastTensor` with zero leakage outside active slots and
  exact rotation count `∑_{a ∈ missing} log₂(D_a)`.
- Outer-contraction logarithmic rotate-and-sum reduction (`reduceSlotsAxes`, `main.tex:456–470`)
  and final binary masking (`outputMask`, `main.tex:476, 495`), proving exact equivalence to
  `reduceTensor`, contiguous output placement in `[0, N_O)`, and the explicit 2-D outer-vs-inner
  reduction contiguity contrast (`outerReduction2D_contiguous` vs `innerReduction2D_strided`,
  `main.tex:459`, Figure 5).
- End-to-end EinHops pipeline `einHopsEval` and its main correctness theorems
  (`einHopsEval_correct`, `einHopsEval_unpack_logical`), multiplicative depth bounds
  (`einHopsMultDepth_le`, matching level 3 for binary ops and level 4 for 3-ary chained matmul /
  bilinear transforms in `main.tex:590`), and logarithmic broadcast/rotation counts.

All theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2507_07972

/-! ### Row-Major Shape Products, Strides, Flattening, and Unflattening (`main.tex:429, 436`) -/

/-- Total number of elements in a tensor of axis list `axes` and axis dimensions `dim`. -/
@[expose]
public def shapeProd {α : Type*} (dim : α → ℕ) (axes : List α) : ℕ :=
  (axes.map dim).prod

@[simp]
public theorem shapeProd_nil {α : Type*} (dim : α → ℕ) :
    shapeProd dim [] = 1 := by
  rfl

@[simp]
public theorem shapeProd_cons {α : Type*} (dim : α → ℕ) (a : α) (rest : List α) :
    shapeProd dim (a :: rest) = dim a * shapeProd dim rest := by
  simp only [shapeProd, List.map_cons, List.prod_cons]

/-- `shapeProd` multiplies across concatenated axis lists. -/
public theorem shapeProd_append {α : Type*} (dim : α → ℕ) (l₁ l₂ : List α) :
    shapeProd dim (l₁ ++ l₂) = shapeProd dim l₁ * shapeProd dim l₂ := by
  simp only [shapeProd, List.map_append, List.prod_append]

/-- Positivity of `shapeProd` when every axis has positive dimension. -/
public theorem shapeProd_pos {α : Type*} {dim : α → ℕ} {axes : List α}
    (hpos : ∀ a ∈ axes, 0 < dim a) : 0 < shapeProd dim axes := by
  induction axes with
  | nil => simp only [shapeProd_nil, Nat.zero_lt_one]
  | cons a rest ih =>
      rw [shapeProd_cons]
      exact Nat.mul_pos (hpos a List.mem_cons_self)
        (ih fun b hb ↦ hpos b (List.mem_cons_of_mem a hb))

/-- For power-of-two dimensions `dim a = 2 ^ exp a`, `shapeProd` is `2 ^ (axes.map exp).sum`. -/
public theorem shapeProd_pow2 {α : Type*} (exp : α → ℕ) (axes : List α) :
    shapeProd (fun a ↦ 2 ^ exp a) axes = 2 ^ (axes.map exp).sum := by
  induction axes with
  | nil => simp only [shapeProd_nil, List.map_nil, List.sum_nil, pow_zero]
  | cons a rest ih =>
      rw [shapeProd_cons, ih, List.map_cons, List.sum_cons, pow_add]

/-- Divisibility of `shapeProd` for a `Nodup` subset of axes. -/
public theorem shapeProd_dvd_of_subset {α : Type*} (dim : α → ℕ)
    {l₁ l₂ : List α} (hnd₁ : l₁.Nodup) (hsub : ∀ a ∈ l₁, a ∈ l₂) :
    shapeProd dim l₁ ∣ shapeProd dim l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
      rw [shapeProd_nil]
      exact one_dvd _
  | cons a rest ih =>
      rw [List.nodup_cons] at hnd₁
      have ha₂ : a ∈ l₂ := hsub a List.mem_cons_self
      obtain ⟨pre, post, rfl⟩ := List.append_of_mem ha₂
      have hsub' : ∀ b ∈ rest, b ∈ pre ++ post := fun b hb ↦ by
        have hb2 : b ∈ pre ++ a :: post := hsub b (List.mem_cons_of_mem a hb)
        rw [List.mem_append, List.mem_cons] at hb2
        rw [List.mem_append]
        rcases hb2 with hpre | rfl | hpost
        · exact Or.inl hpre
        · exact absurd hb hnd₁.1
        · exact Or.inr hpost
      have hdvd_rest := ih hnd₁.2 hsub'
      rw [shapeProd_append] at hdvd_rest
      rw [shapeProd_cons, shapeProd_append, shapeProd_cons]
      have hre : shapeProd dim pre * (dim a * shapeProd dim post) =
          dim a * (shapeProd dim pre * shapeProd dim post) := by ring
      rw [hre]
      exact Nat.mul_dvd_mul_left (dim a) hdvd_rest

/-- Size bound: a `Nodup` subset of positive-dimension axes has `shapeProd ≤` the superset. -/
public theorem shapeProd_le_of_subset {α : Type*} {dim : α → ℕ}
    {l₁ l₂ : List α} (hnd₁ : l₁.Nodup) (hpos₂ : ∀ a ∈ l₂, 0 < dim a)
    (hsub : ∀ a ∈ l₁, a ∈ l₂) :
    shapeProd dim l₁ ≤ shapeProd dim l₂ :=
  Nat.le_of_dvd (shapeProd_pos hpos₂) (shapeProd_dvd_of_subset dim hnd₁ hsub)

/-- Row-major stride of axis `a` in `axes`: the product of dimensions strictly following `a`
(`main.tex:429, 450, 495`). -/
public def axisStride {α : Type*} [DecidableEq α] (dim : α → ℕ) : List α → α → ℕ
  | [], _ => 1
  | b :: rest, a => if b = a then shapeProd dim rest else axisStride dim rest a

@[simp]
public theorem axisStride_nil {α : Type*} [DecidableEq α] (dim : α → ℕ) (a : α) :
    axisStride dim [] a = 1 := by
  rfl

@[simp]
public theorem axisStride_cons {α : Type*} [DecidableEq α] (dim : α → ℕ)
    (b : α) (rest : List α) (a : α) :
    axisStride dim (b :: rest) a =
      if b = a then shapeProd dim rest else axisStride dim rest a := by
  rfl

/-- Stride of an axis `a ∈ axes` is positive when all dimensions in `axes` are positive. -/
public theorem axisStride_pos {α : Type*} [DecidableEq α] {dim : α → ℕ}
    {axes : List α} (hpos : ∀ b ∈ axes, 0 < dim b) (a : α) :
    0 < axisStride dim axes a := by
  induction axes with
  | nil => simp only [axisStride, Nat.zero_lt_one]
  | cons b rest ih =>
      simp only [axisStride]
      split_ifs
      · exact shapeProd_pos (fun c hc ↦ hpos c (List.mem_cons_of_mem b hc))
      · exact ih (fun c hc ↦ hpos c (List.mem_cons_of_mem b hc))

/-- The block size `dim a * axisStride dim axes a` divides `shapeProd dim axes` for `a ∈ axes`. -/
public theorem dim_mul_axisStride_dvd_shapeProd {α : Type*} [DecidableEq α] (dim : α → ℕ)
    {axes : List α} {a : α} (ha : a ∈ axes) :
    dim a * axisStride dim axes a ∣ shapeProd dim axes := by
  induction axes with
  | nil => exact absurd ha List.not_mem_nil
  | cons b rest ih =>
      rw [shapeProd_cons]
      simp only [axisStride]
      split_ifs with hba
      · subst hba
        exact dvd_refl _
      · have hmem : a ∈ rest := (List.mem_cons.mp ha).resolve_left (Ne.symm hba)
        exact dvd_mul_of_dvd_right (ih hmem) (dim b)

/-- For `axes = pre ++ a :: post` with `a ∉ pre`, `axisStride dim axes a = shapeProd dim post`. -/
public theorem axisStride_append_cons {α : Type*} [DecidableEq α] (dim : α → ℕ)
    {pre post : List α} {a : α} (hnot : a ∉ pre) :
    axisStride dim (pre ++ a :: post) a = shapeProd dim post := by
  induction pre with
  | nil =>
      simp only [List.nil_append, axisStride, ↓reduceIte]
  | cons b rest ih =>
      have hne : b ≠ a := fun h ↦ hnot (h ▸ List.mem_cons_self)
      have hnot' : a ∉ rest := fun h ↦ hnot (List.mem_cons_of_mem b h)
      simp only [List.cons_append, axisStride, hne, ↓reduceIte]
      exact ih hnot'

/-- Row-major linear index of a positional multi-index `x : PosVal dim axes`
(`main.tex:429, 436`). Works for arbitrary axis lists including repeated labels. -/
public def flatIdx {α : Type*} (dim : α → ℕ) :
    (axes : List α) → PosVal dim axes → ℕ
  | [], _ => 0
  | _ :: rest, x =>
      (x 0).val * shapeProd dim rest + flatIdx dim rest (fun i ↦ x i.succ)

@[simp]
public theorem flatIdx_nil {α : Type*} (dim : α → ℕ) (x : PosVal dim []) :
    flatIdx dim [] x = 0 := by
  rfl

public theorem flatIdx_cons {α : Type*} (dim : α → ℕ) (a : α) (rest : List α)
    (x : PosVal dim (a :: rest)) :
    flatIdx dim (a :: rest) x =
      (x 0).val * shapeProd dim rest + flatIdx dim rest (fun i ↦ x i.succ) := by
  rfl

/-- `flatIdx` always lies strictly below `shapeProd dim axes`. -/
public theorem flatIdx_lt {α : Type*} {dim : α → ℕ}
    {axes : List α} (hpos : ∀ a ∈ axes, 0 < dim a) (x : PosVal dim axes) :
    flatIdx dim axes x < shapeProd dim axes := by
  induction axes with
  | nil => simp only [flatIdx, shapeProd_nil, Nat.zero_lt_one]
  | cons a rest ih =>
      simp only [flatIdx, shapeProd_cons]
      set s := shapeProd dim rest
      have hx : (x 0).val < dim a := (x 0).isLt
      have htail : flatIdx dim rest (fun i ↦ x i.succ) < s :=
        ih (fun b hb ↦ hpos b (List.mem_cons_of_mem a hb)) _
      have hle : (x 0).val + 1 ≤ dim a := hx
      calc (x 0).val * s + flatIdx dim rest (fun i ↦ x i.succ)
          < (x 0).val * s + s := Nat.add_lt_add_left htail _
        _ = ((x 0).val + 1) * s := by ring
        _ ≤ dim a * s := Nat.mul_le_mul_right s hle

/-- Row-major flattening of a concatenated axis list `l₁ ++ l₂` decomposes as
`flatIdx l₁ x₁ * shapeProd l₂ + flatIdx l₂ x₂`. -/
public theorem flatIdx_append {α : Type*} (dim : α → ℕ)
    {l₁ l₂ : List α} (x₁ : PosVal dim l₁) (x₂ : PosVal dim l₂) :
    flatIdx dim (l₁ ++ l₂) (joinPos x₁ x₂) =
      flatIdx dim l₁ x₁ * shapeProd dim l₂ + flatIdx dim l₂ x₂ := by
  induction l₁ with
  | nil =>
      simp only [List.nil_append, flatIdx, zero_mul, zero_add]
      congr 1
      ext i
      exact (congr_arg (fun t ↦ (joinPos x₁ x₂ t).val)
        (Fin.ext (Nat.zero_add i.val).symm)).trans (joinPos_right x₁ x₂ i)
  | cons a rest ih =>
      simp only [List.cons_append, flatIdx, shapeProd_append]
      have hhead : (joinPos x₁ x₂ (0 : Fin (a :: (rest ++ l₂)).length)).val = (x₁ 0).val :=
        joinPos_left x₁ x₂ 0
      rw [hhead]
      have htail : (fun i : Fin (rest ++ l₂).length ↦ joinPos x₁ x₂ i.succ) =
          joinPos (fun i : Fin rest.length ↦ x₁ i.succ) x₂ := by
        ext i
        by_cases hi : i.val < rest.length
        · have h1 := joinPos_left x₁ x₂ ⟨i.val + 1, Nat.succ_lt_succ hi⟩
          have h2 := joinPos_left (fun k : Fin rest.length ↦ x₁ k.succ) x₂ ⟨i.val, hi⟩
          exact h1.trans h2.symm
        · have hge : rest.length ≤ i.val := Nat.le_of_not_lt hi
          let j : Fin l₂.length := ⟨i.val - rest.length,
            Nat.sub_lt_left_of_lt_add hge (List.length_append ▸ i.isLt)⟩
          have hj1 : i.succ.val = (a :: rest).length + j.val := by
            simp only [Fin.val_succ, List.length_cons, j]
            omega
          have hj2 : i.val = rest.length + j.val := by simp only [j]; omega
          have h1 : (joinPos x₁ x₂ i.succ).val = (x₂ j).val := by
            have hidx : i.succ =
                ⟨(a :: rest).length + j.val, by
                  have hjlt := j.isLt
                  simp only [List.length_cons, List.length_append]
                  omega⟩ :=
              Fin.ext hj1
            rw [hidx]
            exact joinPos_right x₁ x₂ j
          have h2 : (joinPos (fun k : Fin rest.length ↦ x₁ k.succ) x₂ i).val = (x₂ j).val := by
            have hidx : i =
                ⟨rest.length + j.val, by
                  have hjlt := j.isLt
                  simp only [List.length_append]
                  omega⟩ :=
              Fin.ext hj2
            rw [hidx]
            exact joinPos_right (fun k : Fin rest.length ↦ x₁ k.succ) x₂ j
          exact h1.trans h2.symm
      rw [htail, ih (fun i ↦ x₁ i.succ)]
      ring

/-- Constructive row-major unflattening of a linear slot index `idx` into `PosVal dim axes`. -/
public def unflatVal {α : Type*} (dim : α → ℕ) :
    (axes : List α) → (∀ a ∈ axes, 0 < dim a) → ℕ → PosVal dim axes
  | [], _, _ => fun i ↦ Fin.elim0 i
  | a :: rest, hpos, idx =>
      let s := shapeProd dim rest
      fun i ↦
        if h : i.val = 0 then
          Fin.cast (by simp [h]) ⟨(idx / s) % dim a, Nat.mod_lt _ (hpos a List.mem_cons_self)⟩
        else
          have hlt : i.val - 1 < rest.length :=
            Nat.sub_lt_left_of_lt_add (Nat.pos_of_ne_zero h)
              (by simpa only [List.length_cons, Nat.add_comm] using i.isLt)
          Fin.cast (by
            have hm : i.val = (i.val - 1) + 1 :=
              (Nat.sub_add_cancel (Nat.pos_of_ne_zero h)).symm
            have h1 : (a :: rest)[i.val] = rest[i.val - 1]'hlt := by
              calc (a :: rest)[i.val]
                  = (a :: rest)[(i.val - 1) + 1]'(by rw [← hm]; exact i.isLt) := by
                      congr 1
                _ = rest[i.val - 1]'hlt := List.getElem_cons_succ _ _ _ _
            simp [h1])
            (unflatVal dim rest (fun c hc ↦ hpos c (List.mem_cons_of_mem a hc)) (idx % s)
              ⟨i.val - 1, hlt⟩)

/-- Head coordinate of `unflatVal` on `a :: rest`. -/
public theorem unflatVal_cons_head {α : Type*} (dim : α → ℕ) (a : α)
    (rest : List α) (hpos : ∀ c ∈ a :: rest, 0 < dim c) (idx : ℕ) :
    (unflatVal dim (a :: rest) hpos idx 0).val = (idx / shapeProd dim rest) % dim a := by
  simp only [unflatVal, Fin.val_zero, ↓reduceDIte, Fin.val_cast]

/-- Tail coordinate of `unflatVal` on `a :: rest`. -/
public theorem unflatVal_cons_tail {α : Type*} (dim : α → ℕ) (a : α)
    (rest : List α) (hpos : ∀ c ∈ a :: rest, 0 < dim c) (idx : ℕ) (j : Fin rest.length) :
    (unflatVal dim (a :: rest) hpos idx j.succ).val =
      (unflatVal dim rest (fun c hc ↦ hpos c (List.mem_cons_of_mem a hc))
        (idx % shapeProd dim rest) j).val := by
  simp only [unflatVal, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte, Fin.val_cast]
  congr 2

/-- `unflatVal` is a left inverse to `flatIdx` on every axis list (including repeated labels). -/
public theorem unflatVal_flatIdx {α : Type*} {dim : α → ℕ}
    {axes : List α} (hpos : ∀ a ∈ axes, 0 < dim a) (x : PosVal dim axes) :
    unflatVal dim axes hpos (flatIdx dim axes x) = x := by
  induction axes with
  | nil =>
      ext i
      exact Fin.elim0 i
  | cons a rest ih =>
      have hpos_rest : ∀ c ∈ rest, 0 < dim c := fun c hc ↦ hpos c (List.mem_cons_of_mem a hc)
      set s := shapeProd dim rest
      have hspos : 0 < s := shapeProd_pos hpos_rest
      set xtail : PosVal dim rest := fun j ↦ x j.succ
      have htail_lt : flatIdx dim rest xtail < s := flatIdx_lt hpos_rest xtail
      ext i
      refine Fin.cases ?_ ?_ i
      · rw [unflatVal_cons_head, flatIdx_cons]
        have hdiv : ((x 0).val * s + flatIdx dim rest xtail) / s = (x 0).val := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hspos,
            Nat.div_eq_of_lt htail_lt, Nat.zero_add]
        rw [hdiv]
        exact Nat.mod_eq_of_lt (x 0).isLt
      · intro j
        rw [unflatVal_cons_tail, flatIdx_cons]
        have hmod : ((x 0).val * s + flatIdx dim rest xtail) % s = flatIdx dim rest xtail := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt htail_lt]
        rw [hmod]
        exact congr_arg (fun f : PosVal dim rest ↦ (f j).val) (ih hpos_rest xtail)

/-- `unflatVal` is a right inverse to `flatIdx` for every linear index
`idx < shapeProd dim axes` (on arbitrary axis lists including repeated labels). -/
public theorem flatIdx_unflatVal {α : Type*} {dim : α → ℕ}
    {axes : List α} (hpos : ∀ a ∈ axes, 0 < dim a)
    {idx : ℕ} (hidx : idx < shapeProd dim axes) :
    flatIdx dim axes (unflatVal dim axes hpos idx) = idx := by
  induction axes generalizing idx with
  | nil =>
      simp only [shapeProd_nil] at hidx
      simp only [flatIdx]
      omega
  | cons a rest ih =>
      have hpos_rest : ∀ c ∈ rest, 0 < dim c := fun c hc ↦ hpos c (List.mem_cons_of_mem a hc)
      set s := shapeProd dim rest
      have hspos : 0 < s := shapeProd_pos hpos_rest
      rw [shapeProd_cons] at hidx
      rw [flatIdx_cons, unflatVal_cons_head]
      have hdiv_lt : idx / s < dim a := (Nat.div_lt_iff_lt_mul hspos).mpr hidx
      rw [Nat.mod_eq_of_lt hdiv_lt]
      have htail : (fun j : Fin rest.length ↦ unflatVal dim (a :: rest) hpos idx j.succ) =
          unflatVal dim rest hpos_rest (idx % s) := by
        ext j
        exact unflatVal_cons_tail dim a rest hpos idx j
      rw [htail, ih hpos_rest (Nat.mod_lt idx hspos), Nat.mul_comm (idx / s) s]
      exact Nat.div_add_mod idx s

/-- Zeroing out the single coordinate along axis `a` in a positional multi-index `x`. -/
public def zeroAxis {α : Type*} [DecidableEq α] {dim : α → ℕ} {axes : List α}
    (a : α) (ha : 0 < dim a) (x : PosVal dim axes) : PosVal dim axes :=
  fun i ↦ if h : axes[i] = a then ⟨0, h ▸ ha⟩ else x i

/-- Zeroing out all coordinates in a list `L` of axes. -/
public def zeroAxes {α : Type*} [DecidableEq α] {dim : α → ℕ} {axes : List α}
    (L : List α) (hpos : ∀ a ∈ L, 0 < dim a) (x : PosVal dim axes) : PosVal dim axes :=
  fun i ↦ if h : axes[i] ∈ L then ⟨0, hpos axes[i] h⟩ else x i

/-- Extracting coordinate `(x i).val` from `flatIdx dim axes x` on duplicate-free `axes`
via integer division by `axisStride` and modulo `dim axes[i]`. -/
public theorem flatIdx_div_axisStride_mod {α : Type*} [DecidableEq α] {dim : α → ℕ}
    {axes : List α} (hnd : axes.Nodup) (hpos : ∀ b ∈ axes, 0 < dim b)
    (i : Fin axes.length) (x : PosVal dim axes) :
    (flatIdx dim axes x / axisStride dim axes axes[i]) % dim axes[i] = (x i).val := by
  induction axes with
  | nil => exact Fin.elim0 i
  | cons b rest ih =>
      rw [List.nodup_cons] at hnd
      have hpos_rest : ∀ c ∈ rest, 0 < dim c := fun c hc ↦ hpos c (List.mem_cons_of_mem b hc)
      refine Fin.cases ?_ ?_ i
      · simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, flatIdx_cons,
          axisStride_cons, ↓reduceIte]
        have hspos : 0 < shapeProd dim rest := shapeProd_pos hpos_rest
        have hlt : flatIdx dim rest (fun j ↦ x j.succ) < shapeProd dim rest :=
          flatIdx_lt hpos_rest _
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hspos,
          Nat.div_eq_of_lt hlt, Nat.zero_add]
        exact Nat.mod_eq_of_lt (x 0).isLt
      · intro j
        have hne : b ≠ rest[j] := fun h ↦ hnd.1 (h ▸ List.getElem_mem j.isLt)
        have hst : axisStride dim (b :: rest) rest[j.val] = axisStride dim rest rest[j.val] := by
          rw [axisStride_cons, ite_eq_right_iff]
          intro h
          exact absurd h hne
        simp only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ, flatIdx_cons]
        rw [hst]
        have hamem : rest[j] ∈ rest := List.getElem_mem j.isLt
        have hst_pos : 0 < axisStride dim rest rest[j.val] :=
          axisStride_pos hpos_rest rest[j.val]
        obtain ⟨k, hk⟩ := dim_mul_axisStride_dvd_shapeProd dim hamem
        have hmul : (x 0).val * shapeProd dim rest =
            ((x 0).val * k * dim rest[j.val]) * axisStride dim rest rest[j.val] := by
          simp only [Fin.getElem_fin] at hk
          rw [hk]; ring
        rw [hmul, Nat.add_comm]
        rw [Nat.add_mul_div_right _ _ hst_pos, Nat.add_mul_mod_self_right]
        exact ih hnd.2 hpos_rest j (fun t ↦ x t.succ)

/-- Zeroing coordinate `axes[i]` on duplicate-free `axes` decreases `flatIdx` by exactly
`(x i).val * axisStride dim axes axes[i]`. -/
public theorem flatIdx_zeroAxis {α : Type*} [DecidableEq α] {dim : α → ℕ}
    {axes : List α} (hnd : axes.Nodup) (hpos : ∀ b ∈ axes, 0 < dim b)
    (i : Fin axes.length) (x : PosVal dim axes) :
    flatIdx dim axes (zeroAxis axes[i] (hpos axes[i] (List.getElem_mem i.isLt)) x) =
      flatIdx dim axes x - (x i).val * axisStride dim axes axes[i] := by
  induction axes with
  | nil => exact Fin.elim0 i
  | cons b rest ih =>
      rw [List.nodup_cons] at hnd
      have hpos_rest : ∀ c ∈ rest, 0 < dim c := fun c hc ↦ hpos c (List.mem_cons_of_mem b hc)
      refine Fin.cases ?_ ?_ i
      · have hhead : (zeroAxis (b :: rest)[(0 : Fin (b :: rest).length)]
            (hpos b List.mem_cons_self) x 0).val = 0 := by
          simp only [zeroAxis, ↓reduceDIte]
        have htail : (fun j : Fin rest.length ↦
            zeroAxis (b :: rest)[(0 : Fin (b :: rest).length)]
              (hpos b List.mem_cons_self) x j.succ) =
            fun j : Fin rest.length ↦ x j.succ := by
          ext j
          have hne : (b :: rest)[j.succ] ≠ (b :: rest)[(0 : Fin (b :: rest).length)] :=
            fun h ↦ hnd.1 ((show rest[j] = b from h) ▸ List.getElem_mem j.isLt)
          simp only [zeroAxis]
          split_ifs with hc
          · exact absurd hc hne
          · rfl
        have hst : axisStride dim (b :: rest) (b :: rest)[(0 : Fin (b :: rest).length)] =
            shapeProd dim rest := by
          simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, axisStride_cons,
            ↓reduceIte]
        rw [flatIdx_cons, flatIdx_cons, hst, hhead, zero_mul, zero_add, htail,
          Nat.add_sub_cancel_left]
      · intro j
        have hne : b ≠ rest[j] := fun h ↦ hnd.1 (h ▸ List.getElem_mem j.isLt)
        have hne' : (b :: rest)[(0 : Fin (b :: rest).length)] ≠
            (b :: rest)[j.succ] := hne
        have hhead : (zeroAxis (b :: rest)[j.succ]
            (hpos _ (List.getElem_mem j.succ.isLt)) x 0).val = (x 0).val := by
          simp only [zeroAxis]
          split_ifs with hc
          · exact absurd hc hne'
          · rfl
        have htail : (fun t : Fin rest.length ↦
            zeroAxis (b :: rest)[j.succ] (hpos _ (List.getElem_mem j.succ.isLt)) x t.succ) =
            zeroAxis rest[j] (hpos_rest rest[j] (List.getElem_mem j.isLt))
              (fun t ↦ x t.succ) := by
          ext t
          rfl
        have hst : axisStride dim (b :: rest) (b :: rest)[j.succ] =
            axisStride dim rest rest[j] := by
          change axisStride dim (b :: rest) rest[j] = axisStride dim rest rest[j]
          rw [axisStride_cons, ite_eq_right_iff]
          intro h
          exact absurd h hne
        rw [flatIdx_cons, flatIdx_cons, hst, hhead, htail,
          ih hnd.2 hpos_rest j (fun t ↦ x t.succ)]
        have hle : (x j.succ).val * axisStride dim rest rest[j] ≤
            flatIdx dim rest (fun t ↦ x t.succ) := by
          have hcoord := flatIdx_div_axisStride_mod hnd.2 hpos_rest j (fun t ↦ x t.succ)
          rw [← hcoord]
          calc ((flatIdx dim rest (fun t ↦ x t.succ) / axisStride dim rest rest[j]) %
                dim rest[j]) * axisStride dim rest rest[j]
              ≤ (flatIdx dim rest (fun t ↦ x t.succ) / axisStride dim rest rest[j]) *
                  axisStride dim rest rest[j] := Nat.mul_le_mul_right _ (Nat.mod_le _ _)
            _ ≤ flatIdx dim rest (fun t ↦ x t.succ) := Nat.div_mul_le_self _ _
        omega

/-! ### Row-Major Slot Packing and Unpacking (`main.tex:225, 418, 484`) -/

/-- Pack a tensor `T : Tensor dim axes R` in row-major order into the first `shapeProd dim axes`
slots of an `S`-slot vector, zeroing all unused slots `≥ shapeProd dim axes`. -/
public def packTensor {α R : Type*} [Zero R] {dim : α → ℕ}
    {axes : List α} (hpos : ∀ a ∈ axes, 0 < dim a) {S : ℕ}
    (T : Tensor dim axes R) : Fin S → R :=
  fun i ↦
    if i.val < shapeProd dim axes then
      T (unflatVal dim axes hpos i.val)
    else 0

/-- Unpack a tensor `Tensor dim axes R` from an `S`-slot vector by reading slot `flatIdx x`. -/
public def unpackTensor {α R : Type*} {dim : α → ℕ}
    {axes : List α} (hpos : ∀ a ∈ axes, 0 < dim a) {S : ℕ}
    (hfit : shapeProd dim axes ≤ S) (v : Fin S → R) : Tensor dim axes R :=
  fun x ↦ v ⟨flatIdx dim axes x, lt_of_lt_of_le (flatIdx_lt hpos x) hfit⟩

/-- Reading `packTensor T` at slot `flatIdx x` recovers `T x` (for arbitrary axis lists). -/
public theorem packTensor_flatIdx {α R : Type*} [Zero R] {dim : α → ℕ}
    {axes : List α} (hpos : ∀ a ∈ axes, 0 < dim a)
    {S : ℕ} (hfit : shapeProd dim axes ≤ S) (T : Tensor dim axes R) (x : PosVal dim axes) :
    packTensor (S := S) hpos T ⟨flatIdx dim axes x, lt_of_lt_of_le (flatIdx_lt hpos x) hfit⟩ =
      T x := by
  unfold packTensor
  simp only [flatIdx_lt hpos x, ↓reduceIte, unflatVal_flatIdx hpos x]

/-- `packTensor` vanishes on all unused slots `≥ shapeProd dim axes`. -/
public theorem packTensor_eq_zero_of_ge {α R : Type*} [Zero R] {dim : α → ℕ}
    {axes : List α} (hpos : ∀ a ∈ axes, 0 < dim a) {S : ℕ}
    (T : Tensor dim axes R) {i : Fin S} (hge : shapeProd dim axes ≤ i.val) :
    packTensor hpos T i = 0 := by
  unfold packTensor
  simp only [not_lt.mpr hge, ↓reduceIte]

/-- Unpacking a packed tensor recovers the original tensor identically. -/
public theorem unpackTensor_packTensor {α R : Type*} [Zero R] {dim : α → ℕ}
    {axes : List α} (hpos : ∀ a ∈ axes, 0 < dim a)
    {S : ℕ} (hfit : shapeProd dim axes ≤ S) (T : Tensor dim axes R) :
    unpackTensor hpos hfit (packTensor (S := S) hpos T) = T := by
  ext x
  exact packTensor_flatIdx hpos hfit T x

/-- Pointwise `k`-ary product of packed tensors equals packing their Hadamard product (for `k ≥ 1`,
so unused zero slots stay `0`). -/
public theorem prod_packTensor {α R : Type*} [CommSemiring R] {dim : α → ℕ}
    {axes : List α} (hpos : ∀ a ∈ axes, 0 < dim a) {S k : ℕ} (hk : 1 ≤ k)
    (Ts : Fin k → Tensor dim axes R) :
    (fun i : Fin S ↦ ∏ r : Fin k, packTensor hpos (Ts r) i) =
      packTensor hpos (hadamardProd Ts) := by
  ext i
  unfold packTensor
  by_cases hi : i.val < shapeProd dim axes
  · simp only [hi, ↓reduceIte, hadamardProd_apply]
  · simp only [hi, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hk⟩ : Fin k)) rfl

/-! ### Step 1a: Outer Expansion = NOP vs. BSGS Alignment (`main.tex:423–438`) -/

private theorem flatIdx_eq_zero_of_all_zero {α : Type*} (dim : α → ℕ) :
    ∀ (axes : List α) (y : PosVal dim axes),
      (∀ i : Fin axes.length, (y i).val = 0) → flatIdx dim axes y = 0
  | [], _, _ => rfl
  | _ :: rest, y, hall => by
      rw [flatIdx_cons, hall 0, zero_mul, zero_add]
      exact flatIdx_eq_zero_of_all_zero dim rest (fun j ↦ y j.succ) (fun j ↦ hall j.succ)

/-- Tensor-level expansion placing `T` (shape `axes₁`) into the label-consistent zero-slice of
all missing axes in `axes₂ ⊇ axes₁` (`main.tex:429, 436`). When `axes₁` has repeated labels
(e.g. `"ii->"`), this extracts the diagonal into `axes₂`; when `axes₂` has repeated labels (e.g.
`"i->ii"`), inconsistent off-diagonal coordinates are set to `0`. -/
public def expandPlace {α R : Type*} [DecidableEq α] [Zero R] {dim : α → ℕ}
    {axes₁ axes₂ : List α} (hsub : ∀ a ∈ axes₁, a ∈ axes₂)
    (T : Tensor dim axes₁ R) : Tensor dim axes₂ R :=
  fun x ↦
    if PosVal.Consistent x ∧ ∀ j : Fin axes₂.length, axes₂[j] ∉ axes₁ → (x j).val = 0 then
      T (restrictPos hsub x)
    else 0

/-- When `axes₁ ⊆ axes₂` and every label of `axes₂` lies in `axes₁`, `expandPlace` coincides
with `diagPlace`. -/
public theorem expandPlace_eq_diagPlace {α R : Type*} [DecidableEq α] [Zero R] {dim : α → ℕ}
    {axes₁ axes₂ : List α} (hsub : ∀ a ∈ axes₁, a ∈ axes₂) (hcov : ∀ a ∈ axes₂, a ∈ axes₁)
    (T : Tensor dim axes₁ R) :
    expandPlace hsub T = diagPlace hsub T := by
  ext y
  unfold expandPlace
  rw [diagPlace_apply]
  by_cases hy : PosVal.Consistent y
  · have hvac : ∀ j : Fin axes₂.length, axes₂[j] ∉ axes₁ → (y j).val = 0 := fun j hnj ↦
      absurd (hcov _ (List.getElem_mem j.isLt)) hnj
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hy, hvac⟩),
      ite_eq_left_of_eq_true _ _ (eq_true hy)]
  · have hn : ¬ (PosVal.Consistent y ∧ ∀ j : Fin axes₂.length, axes₂[j] ∉ axes₁ → (y j).val = 0) :=
      fun h ↦ hy h.1
    rw [ite_eq_right_of_eq_false _ _ (eq_false hn),
      ite_eq_right_of_eq_false _ _ (eq_false hy)]

/-- Outer dimension expansion is a `nop` in FHE (`main.tex:435–437`): prepending outer dimensions
`outerAxes` before `axes₁` leaves the packed slot vector completely unchanged (0 rotations, 0
levels). -/
public theorem outerExpand_eq_nop {α R : Type*} [DecidableEq α] [Zero R] {dim : α → ℕ}
    {outerAxes axes₁ : List α} (hnd : (outerAxes ++ axes₁).Nodup)
    (hpos : ∀ a ∈ outerAxes ++ axes₁, 0 < dim a) {S : ℕ}
    (T : Tensor dim axes₁ R) :
    packTensor (S := S) hpos
        (expandPlace (fun _ h ↦ List.mem_append_right outerAxes h) T) =
      packTensor (S := S) (fun a ha ↦ hpos a (List.mem_append_right outerAxes ha)) T := by
  have hpos₁ : ∀ a ∈ axes₁, 0 < dim a := fun a ha ↦ hpos a (List.mem_append_right outerAxes ha)
  have hposO : ∀ a ∈ outerAxes, 0 < dim a := fun a ha ↦ hpos a (List.mem_append_left axes₁ ha)
  have hd : outerAxes.Disjoint axes₁ :=
    fun _ ha hb ↦ (List.nodup_append.mp hnd).2.2 _ ha _ hb rfl
  ext i
  unfold packTensor expandPlace
  by_cases hi₁ : i.val < shapeProd dim axes₁
  · have hi₂ : i.val < shapeProd dim (outerAxes ++ axes₁) := by
      rw [shapeProd_append]
      calc i.val < shapeProd dim axes₁ := hi₁
        _ = 1 * shapeProd dim axes₁ := (one_mul _).symm
        _ ≤ shapeProd dim outerAxes * shapeProd dim axes₁ :=
          Nat.mul_le_mul_right _ (shapeProd_pos hposO)
    simp only [hi₁, hi₂, ↓reduceIte]
    let zO : PosVal dim outerAxes := fun k ↦ ⟨0, hposO _ (List.getElem_mem k.isLt)⟩
    let x₁ : PosVal dim axes₁ := unflatVal dim axes₁ hpos₁ i.val
    have hzO_flat : flatIdx dim outerAxes zO = 0 :=
      flatIdx_eq_zero_of_all_zero dim outerAxes zO (fun _ ↦ rfl)
    have hunflat : unflatVal dim (outerAxes ++ axes₁) hpos i.val = joinPos zO x₁ := by
      have hflat : flatIdx dim (outerAxes ++ axes₁) (joinPos zO x₁) = i.val := by
        rw [flatIdx_append dim zO x₁, hzO_flat, zero_mul, zero_add, flatIdx_unflatVal hpos₁ hi₁]
      rw [← hflat, unflatVal_flatIdx hpos]
    rw [hunflat]
    have hcons : PosVal.Consistent (joinPos zO x₁) := PosVal.consistent_of_nodup hnd _
    have hall : ∀ j : Fin (outerAxes ++ axes₁).length,
        (outerAxes ++ axes₁)[j] ∉ axes₁ → (joinPos zO x₁ j).val = 0 := by
      intro j hna₁
      have hj_lt : j.val < outerAxes.length := by
        by_contra hge
        have hle : outerAxes.length ≤ j.val := Nat.le_of_not_lt hge
        have hmem : (outerAxes ++ axes₁)[j] ∈ axes₁ := by
          change (outerAxes ++ axes₁)[j.val] ∈ axes₁
          rw [List.getElem_append_right hle]
          exact List.getElem_mem
            (Nat.sub_lt_left_of_lt_add hle (List.length_append ▸ j.isLt))
        exact hna₁ hmem
      exact joinPos_left zO x₁ ⟨j.val, hj_lt⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hcons, hall⟩)]
    congr 1
    ext k
    exact restrictPos_joinPos_right hnd (fun _ h ↦ List.mem_append_right outerAxes h) zO x₁ k k rfl
  · simp only [hi₁, ↓reduceIte]
    by_cases hi₂ : i.val < shapeProd dim (outerAxes ++ axes₁)
    · simp only [hi₂, ↓reduceIte]
      have hnot : ¬ (PosVal.Consistent (unflatVal dim (outerAxes ++ axes₁) hpos i.val) ∧
          ∀ j : Fin (outerAxes ++ axes₁).length,
            (outerAxes ++ axes₁)[j] ∉ axes₁ →
            (unflatVal dim (outerAxes ++ axes₁) hpos i.val j).val = 0) := by
        rintro ⟨_, hall⟩
        set x := unflatVal dim (outerAxes ++ axes₁) hpos i.val
        have hxO : flatIdx dim outerAxes (splitPosLeft x) = 0 := by
          apply flatIdx_eq_zero_of_all_zero
          intro k
          have hkmem : (outerAxes ++ axes₁)[(⟨k.val, by rw [List.length_append]; omega⟩ :
              Fin (outerAxes ++ axes₁).length)] = outerAxes[k] := by
            change (outerAxes ++ axes₁)[k.val] = outerAxes[k.val]
            exact List.getElem_append_left k.isLt
          have hna : (outerAxes ++ axes₁)[(⟨k.val, by rw [List.length_append]; omega⟩ :
              Fin (outerAxes ++ axes₁).length)] ∉ axes₁ := by
            rw [hkmem]
            exact fun ha₁ ↦ hd (List.getElem_mem k.isLt) ha₁
          rw [splitPosLeft_apply]
          exact hall ⟨k.val, by rw [List.length_append]; omega⟩ hna
        have hflat : i.val = flatIdx dim axes₁ (splitPosRight x) := by
          calc i.val = flatIdx dim (outerAxes ++ axes₁) x := (flatIdx_unflatVal hpos hi₂).symm
            _ = flatIdx dim (outerAxes ++ axes₁) (joinPos (splitPosLeft x) (splitPosRight x)) := by
                  rw [joinPos_splitPos]
            _ = flatIdx dim outerAxes (splitPosLeft x) * shapeProd dim axes₁ +
                  flatIdx dim axes₁ (splitPosRight x) := flatIdx_append dim _ _
            _ = flatIdx dim axes₁ (splitPosRight x) := by rw [hxO, zero_mul, zero_add]
        exact hi₁ (hflat ▸ flatIdx_lt hpos₁ _)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    · simp only [hi₂, ↓reduceIte]

/-- Source-slot lookup map for aligning operand `axes₁` into broadcast shape `axes₂`
(`main.tex:429, 432, 487`). Handles arbitrary axis lists including repeated intra-operand or
repeated output labels. -/
public def expandAlignSrc {α : Type*} [DecidableEq α] {dim : α → ℕ}
    {axes₁ axes₂ : List α} (hsub : ∀ a ∈ axes₁, a ∈ axes₂)
    (hpos₁ : ∀ a ∈ axes₁, 0 < dim a) (hpos₂ : ∀ a ∈ axes₂, 0 < dim a)
    {S : ℕ} (hfit₁ : shapeProd dim axes₁ ≤ S) (i : Fin S) : Option (Fin S) :=
  if i.val < shapeProd dim axes₂ then
    let x := unflatVal dim axes₂ hpos₂ i.val
    if PosVal.Consistent x ∧ ∀ j : Fin axes₂.length, axes₂[j] ∉ axes₁ → (x j).val = 0 then
      some ⟨flatIdx dim axes₁ (restrictPos hsub x),
        lt_of_lt_of_le (flatIdx_lt hpos₁ _) hfit₁⟩
    else none
  else none

/-- Evaluation formula for `expandAlignSrc` on an active slot `i < shapeProd dim axes₂` whose
multi-index `x = unflatVal dim axes₂ hpos₂ i.val` is consistent and vanishes on missing axes. -/
public theorem expandAlignSrc_eq_some_of_zero {α : Type*} [DecidableEq α] {dim : α → ℕ}
    {axes₁ axes₂ : List α} (hsub : ∀ a ∈ axes₁, a ∈ axes₂)
    (hpos₁ : ∀ a ∈ axes₁, 0 < dim a) (hpos₂ : ∀ a ∈ axes₂, 0 < dim a)
    {S : ℕ} (hfit₁ : shapeProd dim axes₁ ≤ S) (i : Fin S)
    (hi : i.val < shapeProd dim axes₂)
    (hcons : PosVal.Consistent (unflatVal dim axes₂ hpos₂ i.val))
    (hzero : ∀ j : Fin axes₂.length, axes₂[j] ∉ axes₁ →
      (unflatVal dim axes₂ hpos₂ i.val j).val = 0) :
    expandAlignSrc hsub hpos₁ hpos₂ hfit₁ i =
      some ⟨flatIdx dim axes₁ (restrictPos hsub (unflatVal dim axes₂ hpos₂ i.val)),
        lt_of_lt_of_le (flatIdx_lt hpos₁ _) hfit₁⟩ := by
  unfold expandAlignSrc
  simp only [hi, ↓reduceIte]
  exact ite_eq_left_of_eq_true _ _ (eq_true ⟨hcons, hzero⟩)

/-- Evaluation formula for `expandAlignSrc` on a placeholder slot where some missing axis has a
nonzero coordinate. -/
public theorem expandAlignSrc_eq_none_of_nonzero {α : Type*} [DecidableEq α] {dim : α → ℕ}
    {axes₁ axes₂ : List α} (hsub : ∀ a ∈ axes₁, a ∈ axes₂)
    (hpos₁ : ∀ a ∈ axes₁, 0 < dim a) (hpos₂ : ∀ a ∈ axes₂, 0 < dim a)
    {S : ℕ} (hfit₁ : shapeProd dim axes₁ ≤ S) (i : Fin S)
    (j : Fin axes₂.length) (hna : axes₂[j] ∉ axes₁)
    (hnz : (unflatVal dim axes₂ hpos₂ i.val j).val ≠ 0) :
    expandAlignSrc hsub hpos₁ hpos₂ hfit₁ i = none := by
  unfold expandAlignSrc
  by_cases hi : i.val < shapeProd dim axes₂
  · simp only [hi, ↓reduceIte]
    have hnot : ¬ (PosVal.Consistent (unflatVal dim axes₂ hpos₂ i.val) ∧
        ∀ t : Fin axes₂.length, axes₂[t] ∉ axes₁ →
          (unflatVal dim axes₂ hpos₂ i.val t).val = 0) :=
      fun h ↦ hnz (h.2 j hna)
    exact ite_eq_right_of_eq_false _ _ (eq_false hnot)
  · simp only [hi, ↓reduceIte]

/-- Evaluation formula for `expandAlignSrc` on an inconsistent diagonal placeholder slot. -/
public theorem expandAlignSrc_eq_none_of_inconsistent {α : Type*} [DecidableEq α] {dim : α → ℕ}
    {axes₁ axes₂ : List α} (hsub : ∀ a ∈ axes₁, a ∈ axes₂)
    (hpos₁ : ∀ a ∈ axes₁, 0 < dim a) (hpos₂ : ∀ a ∈ axes₂, 0 < dim a)
    {S : ℕ} (hfit₁ : shapeProd dim axes₁ ≤ S) (i : Fin S)
    (hnc : ¬ PosVal.Consistent (unflatVal dim axes₂ hpos₂ i.val)) :
    expandAlignSrc hsub hpos₁ hpos₂ hfit₁ i = none := by
  unfold expandAlignSrc
  by_cases hi : i.val < shapeProd dim axes₂
  · simp only [hi, ↓reduceIte]
    have hnot : ¬ (PosVal.Consistent (unflatVal dim axes₂ hpos₂ i.val) ∧
        ∀ t : Fin axes₂.length, axes₂[t] ∉ axes₁ →
          (unflatVal dim axes₂ hpos₂ i.val t).val = 0) :=
      fun h ↦ hnc h.1
    exact ite_eq_right_of_eq_false _ _ (eq_false hnot)
  · simp only [hi, ↓reduceIte]

/-- BSGS slot-alignment computes `packTensor (expandPlace T)` identically for every `S ≤ n₁ * n₂`
and arbitrary axis lists (including repeated intra-operand or output labels,
`main.tex:428–433, 487`). -/
public theorem bsgs_expand_eq_pack_expandPlace {α R : Type*} [DecidableEq α] [CommSemiring R]
    {dim : α → ℕ} {axes₁ axes₂ : List α}
    (hsub : ∀ a ∈ axes₁, a ∈ axes₂) (hpos₁ : ∀ a ∈ axes₁, 0 < dim a)
    (hpos₂ : ∀ a ∈ axes₂, 0 < dim a) {S : ℕ} [NeZero S]
    (hfit₁ : shapeProd dim axes₁ ≤ S) {n₁ n₂ : ℕ} (hbsgs : S ≤ n₁ * n₂)
    (T : Tensor dim axes₁ R) :
    bsgsMatVec (slotAlignMatrix (expandAlignSrc hsub hpos₁ hpos₂ hfit₁)) n₁ n₂
        (packTensor hpos₁ T) =
      packTensor hpos₂ (expandPlace hsub T) := by
  ext i
  rw [bsgsMatVec_slotAlignMatrix _ hbsgs]
  unfold expandAlignSrc packTensor expandPlace
  by_cases hi : i.val < shapeProd dim axes₂
  · simp only [hi, ↓reduceIte]
    by_cases hcond : PosVal.Consistent (unflatVal dim axes₂ hpos₂ i.val) ∧
        ∀ j : Fin axes₂.length, axes₂[j] ∉ axes₁ →
          (unflatVal dim axes₂ hpos₂ i.val j).val = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond),
        ite_eq_left_of_eq_true _ _ (eq_true hcond)]
      simp only [Option.elim_some]
      have hlt := flatIdx_lt hpos₁ (restrictPos hsub (unflatVal dim axes₂ hpos₂ i.val))
      simp only [hlt, ↓reduceIte, unflatVal_flatIdx hpos₁]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond),
        ite_eq_right_of_eq_false _ _ (eq_false hcond)]
      rfl
  · simp only [hi, ↓reduceIte, Option.elim_none]

/-- Adaptive EinHops operand alignment: executes a `nop` when `axes₁` is a suffix of `axes₂`
(outer-only expansion, `main.tex:435–437`) and BSGS linear transformation otherwise
(`main.tex:428–433`). -/
public def alignOperandSlots {α R : Type*} [DecidableEq α] [CommSemiring R] {dim : α → ℕ}
    {axes₁ axes₂ : List α} (hsub : ∀ a ∈ axes₁, a ∈ axes₂)
    (hpos₁ : ∀ a ∈ axes₁, 0 < dim a) (hpos₂ : ∀ a ∈ axes₂, 0 < dim a)
    {S : ℕ} [NeZero S] (hfit₁ : shapeProd dim axes₁ ≤ S) (n₁ n₂ : ℕ)
    (v : Fin S → R) : Fin S → R :=
  if axes₁ <:+ axes₂ then v
  else bsgsMatVec (slotAlignMatrix (expandAlignSrc hsub hpos₁ hpos₂ hfit₁)) n₁ n₂ v

/-- Expansion of `alignOperandSlots`. -/
public theorem alignOperandSlots_eq {α R : Type*} [DecidableEq α] [CommSemiring R]
    {dim : α → ℕ} {axes₁ axes₂ : List α} (hsub : ∀ a ∈ axes₁, a ∈ axes₂)
    (hpos₁ : ∀ a ∈ axes₁, 0 < dim a) (hpos₂ : ∀ a ∈ axes₂, 0 < dim a)
    {S : ℕ} [NeZero S] (hfit₁ : shapeProd dim axes₁ ≤ S) (n₁ n₂ : ℕ)
    (v : Fin S → R) :
    alignOperandSlots hsub hpos₁ hpos₂ hfit₁ n₁ n₂ v =
      if axes₁ <:+ axes₂ then v
      else bsgsMatVec (slotAlignMatrix (expandAlignSrc hsub hpos₁ hpos₂ hfit₁)) n₁ n₂ v := by
  rfl

/-- Both branches of `alignOperandSlots` (outer-expansion NOP and BSGS alignment) produce
`packTensor (expandPlace T)`. -/
public theorem alignOperandSlots_eq_pack_expandPlace {α R : Type*} [DecidableEq α]
    [CommSemiring R] {dim : α → ℕ} {axes₁ axes₂ : List α}
    (hnd₂ : axes₂.Nodup) (hsub : ∀ a ∈ axes₁, a ∈ axes₂) (hpos₁ : ∀ a ∈ axes₁, 0 < dim a)
    (hpos₂ : ∀ a ∈ axes₂, 0 < dim a) {S : ℕ} [NeZero S]
    (hfit₁ : shapeProd dim axes₁ ≤ S) {n₁ n₂ : ℕ} (hbsgs : S ≤ n₁ * n₂)
    (T : Tensor dim axes₁ R) :
    alignOperandSlots hsub hpos₁ hpos₂ hfit₁ n₁ n₂ (packTensor hpos₁ T) =
      packTensor hpos₂ (expandPlace hsub T) := by
  unfold alignOperandSlots
  split_ifs with hsuf
  · rcases hsuf with ⟨outer, rfl⟩
    exact (outerExpand_eq_nop hnd₂ hpos₂ T).symm
  · exact bsgs_expand_eq_pack_expandPlace hsub hpos₁ hpos₂ hfit₁ hbsgs T

/-! ### Step 1b: Multi-Axis Logarithmic Rotate-and-Sum Broadcasting (`main.tex:439–451`) -/

/-- Broadcast along each axis in `toBroadcast` via logarithmic `rotSumDown` (`main.tex:450`). -/
public def broadcastSlotsAxes {α R : Type*} [DecidableEq α] [Add R]
    (exp : α → ℕ) (axes : List α) {S : ℕ} [NeZero S] :
    List α → (Fin S → R) → (Fin S → R)
  | [], v => v
  | a :: rest, v =>
      broadcastSlotsAxes exp axes rest
        (rotSumDown (axisStride (fun b ↦ 2 ^ exp b) axes a) (exp a) v)

/-- Base case of `broadcastSlotsAxes`. -/
public theorem broadcastSlotsAxes_nil {α R : Type*} [DecidableEq α] [Add R]
    (exp : α → ℕ) (axes : List α) {S : ℕ} [NeZero S] (v : Fin S → R) :
    broadcastSlotsAxes exp axes ([] : List α) v = v := by rfl

/-- Step equation for `broadcastSlotsAxes`. -/
public theorem broadcastSlotsAxes_cons {α R : Type*} [DecidableEq α] [Add R]
    (exp : α → ℕ) (axes : List α) {S : ℕ} [NeZero S] (a : α) (rest : List α)
    (v : Fin S → R) :
    broadcastSlotsAxes exp axes (a :: rest) v = broadcastSlotsAxes exp axes rest
      (rotSumDown (axisStride (fun b ↦ 2 ^ exp b) axes a) (exp a) v) := by rfl

/-- Exact number of homomorphic rotations performed by `broadcastSlotsAxes` (`main.tex:450`). -/
public def broadcastRotCount {α : Type*} (exp : α → ℕ) (toBroadcast : List α) : ℕ :=
  (toBroadcast.map exp).sum

/-- Single-axis broadcast theorem on packed tensors: applying `rotSumDown (axisStride a) (exp a)`
copies the `x a = 0` slice across all `2 ^ exp a` coordinates of axis `a` with zero leakage. -/
public theorem rotSumDown_packTensor_zeroSlice {α R : Type*} [DecidableEq α] [AddCommMonoid R]
    (exp : α → ℕ) {axes : List α} (hnd : axes.Nodup) {logS : ℕ}
    (hfit : shapeProd (fun b ↦ 2 ^ exp b) axes ≤ 2 ^ logS)
    (ia : Fin axes.length)
    {T : Tensor (fun b ↦ 2 ^ exp b) axes R}
    (hslice : ∀ x : PosVal (fun b ↦ 2 ^ exp b) axes, (x ia).val ≠ 0 → T x = 0) :
    rotSumDown (S := 2 ^ logS) (axisStride (fun b ↦ 2 ^ exp b) axes axes[ia]) (exp axes[ia])
        (packTensor (fun b _ ↦ Nat.two_pow_pos (exp b)) T) =
      packTensor (fun b _ ↦ Nat.two_pow_pos (exp b))
        (fun x ↦ T (zeroAxis axes[ia] (Nat.two_pow_pos (exp axes[ia])) x)) := by
  let padDim := fun b ↦ 2 ^ exp b
  let a := axes[ia]
  have hpos : ∀ b ∈ axes, 0 < padDim b := fun b _ ↦ Nat.two_pow_pos (exp b)
  have hst_pos : 0 < axisStride padDim axes a := axisStride_pos hpos a
  have ha_mem : a ∈ axes := List.getElem_mem ia.isLt
  have hdvdT : 2 ^ exp a * axisStride padDim axes a ∣ shapeProd padDim axes :=
    dim_mul_axisStride_dvd_shapeProd padDim ha_mem
  have hdvdS : 2 ^ exp a * axisStride padDim axes a ∣ 2 ^ logS := by
    have hpow_tot : shapeProd padDim axes = 2 ^ (axes.map exp).sum := shapeProd_pow2 exp axes
    have hle_exp : (axes.map exp).sum ≤ logS := by
      rw [hpow_tot] at hfit
      exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hfit
    have htot_dvd : shapeProd padDim axes ∣ 2 ^ logS := by
      rw [hpow_tot]
      exact Nat.pow_dvd_pow 2 hle_exp
    exact dvd_trans hdvdT htot_dvd
  ext i
  rw [rotSumDown_broadcast_block hst_pos hdvdS hdvdT
    (fun j hj ↦ packTensor_eq_zero_of_ge hpos T hj)
    (fun j hj hcoord ↦ by
      unfold packTensor
      simp only [hj, ↓reduceIte]
      apply hslice
      have hEq : (unflatVal padDim axes hpos j.val ia).val =
          (j.val / axisStride padDim axes a) % 2 ^ exp a := by
        have := flatIdx_div_axisStride_mod hnd hpos ia (unflatVal padDim axes hpos j.val)
        rw [flatIdx_unflatVal hpos hj] at this
        exact this.symm
      rw [hEq]
      exact hcoord)]
  by_cases hi : i.val < shapeProd padDim axes
  · simp only [hi, ↓reduceIte]
    set x := unflatVal padDim axes hpos i.val
    have hcoord : (i.val / axisStride padDim axes a) % 2 ^ exp a = (x ia).val := by
      have := flatIdx_div_axisStride_mod hnd hpos ia x
      rw [flatIdx_unflatVal hpos hi] at this
      exact this
    have hflat_zero :
        flatIdx padDim axes (zeroAxis a (Nat.two_pow_pos (exp a)) x) =
          i.val - ((i.val / axisStride padDim axes a) % 2 ^ exp a) *
            axisStride padDim axes a := by
      rw [flatIdx_zeroAxis hnd hpos ia x, flatIdx_unflatVal hpos hi, hcoord]
    have hlt_zero : i.val - ((i.val / axisStride padDim axes a) % 2 ^ exp a) *
        axisStride padDim axes a < shapeProd padDim axes := by
      rw [← hflat_zero]
      exact flatIdx_lt hpos _
    dsimp only [padDim] at hi hlt_zero ⊢
    unfold packTensor
    simp only [hi, hlt_zero, ↓reduceIte]
    rw [← hflat_zero, unflatVal_flatIdx hpos]
  · simp only [hi, ↓reduceIte]
    exact (packTensor_eq_zero_of_ge hpos _ (not_lt.mp hi)).symm

/-- Multi-axis broadcast loop invariant: folding `rotSumDown` over `L` broadcasts the zero-slice
along every axis in `L`. -/
public theorem broadcastSlotsAxes_packTensor {α R : Type*} [DecidableEq α] [AddCommMonoid R]
    (exp : α → ℕ) {axes : List α} (hnd : axes.Nodup) {logS : ℕ}
    (hfit : shapeProd (fun b ↦ 2 ^ exp b) axes ≤ 2 ^ logS) :
    ∀ (L : List α) (_hndL : L.Nodup) (_hsubL : ∀ a ∈ L, a ∈ axes)
      (T : Tensor (fun b ↦ 2 ^ exp b) axes R)
      (_hzero : ∀ x : PosVal (fun b ↦ 2 ^ exp b) axes,
        (∃ i : Fin axes.length, axes[i] ∈ L ∧ (x i).val ≠ 0) → T x = 0),
      broadcastSlotsAxes (S := 2 ^ logS) exp axes L
          (packTensor (fun b _ ↦ Nat.two_pow_pos (exp b)) T) =
        packTensor (fun b _ ↦ Nat.two_pow_pos (exp b))
          (fun x ↦ T (zeroAxes L (fun b _ ↦ Nat.two_pow_pos (exp b)) x))
  | [], _, _, T, _ => by
      simp only [broadcastSlotsAxes]
      congr 1
  | a :: rest, hndL, hsubL, T, hzero => by
      rw [List.nodup_cons] at hndL
      have ha_mem : a ∈ axes := hsubL a List.mem_cons_self
      have hsub_rest : ∀ b ∈ rest, b ∈ axes := fun b hb ↦ hsubL b (List.mem_cons_of_mem a hb)
      let ia := findAxisPos axes a ha_mem
      have hia : axes[ia] = a := getElem_findAxisPos axes a ha_mem
      simp only [broadcastSlotsAxes]
      have hstep := rotSumDown_packTensor_zeroSlice exp hnd hfit ia (T := T)
        (fun x hx ↦ hzero x ⟨ia, hia ▸ List.mem_cons_self, hx⟩)
      rw [hia] at hstep
      rw [hstep]
      have hzero' : ∀ x : PosVal (fun b ↦ 2 ^ exp b) axes,
          (∃ i : Fin axes.length, axes[i] ∈ rest ∧ (x i).val ≠ 0) →
            T (zeroAxis a (Nat.two_pow_pos (exp a)) x) = 0 := by
        rintro x ⟨j, hj_rest, hxj⟩
        apply hzero
        refine ⟨j, List.mem_cons_of_mem a hj_rest, ?_⟩
        have hja : axes[j] ≠ a := fun h ↦ hndL.1 (h ▸ hj_rest)
        simp only [zeroAxis, hja, ↓reduceDIte]
        exact hxj
      rw [broadcastSlotsAxes_packTensor exp hnd hfit rest hndL.2 hsub_rest _ hzero']
      congr 1
      ext x
      congr 1
      ext j
      simp only [zeroAxis, zeroAxes]
      by_cases hja : axes[j] = a
      · simp only [hja, List.mem_cons_self, ↓reduceDIte]
      · by_cases hjr : axes[j] ∈ rest
        · have hmem : axes[j] ∈ a :: rest := List.mem_cons_of_mem a hjr
          simp only [hja, hjr, hmem, ↓reduceDIte]
        · have hnmem : axes[j] ∉ a :: rest := fun h ↦
            (List.mem_cons.mp h).elim hja hjr
          simp only [hja, hjr, hnmem, ↓reduceDIte]

/-- Broadcasting an aligned operand along `missingAxes spec r` yields the exact packed
`broadcastTensor` (`main.tex:439–451, 487`). -/
public theorem broadcastSlots_expandPlace_eq_pack_broadcastTensor {α R : Type*}
    [DecidableEq α] [AddCommMonoid R] {k : ℕ} (spec : EinsumSpec α k) (exp : α → ℕ)
    {logS : ℕ} (hfit : shapeProd (fun b ↦ 2 ^ exp b) (broadcastAxes spec) ≤ 2 ^ logS)
    (r : Fin k) (T : Tensor (fun b ↦ 2 ^ exp b) (spec.opAxes r) R) :
    broadcastSlotsAxes (S := 2 ^ logS) exp (broadcastAxes spec) (missingAxes spec r)
        (packTensor (fun b _ ↦ Nat.two_pow_pos (exp b))
          (expandPlace (opAxes_subset_broadcast spec r) T)) =
      packTensor (fun b _ ↦ Nat.two_pow_pos (exp b))
        (broadcastTensor (opAxes_subset_broadcast spec r) T) := by
  rw [broadcastSlotsAxes_packTensor exp (broadcastAxes_nodup spec) hfit (missingAxes spec r)
    (missingAxes_nodup spec r)
    (fun a ha ↦ ((mem_missingAxes_iff spec r a).mp ha).1)
    (expandPlace (opAxes_subset_broadcast spec r) T)
    (by
      rintro x ⟨j, hj_miss, hxj⟩
      have hna : (broadcastAxes spec)[j] ∉ spec.opAxes r :=
        ((mem_missingAxes_iff spec r _).mp hj_miss).2
      unfold expandPlace
      have hnot : ¬ (PosVal.Consistent x ∧ ∀ t : Fin (broadcastAxes spec).length,
          (broadcastAxes spec)[t] ∉ spec.opAxes r → (x t).val = 0) :=
        fun h ↦ hxj (h.2 j hna)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)])]
  congr 1
  ext x
  unfold expandPlace
  rw [broadcastTensor_apply]
  have hcons : PosVal.Consistent
      (zeroAxes (missingAxes spec r) (fun c _ ↦ Nat.two_pow_pos (exp c)) x) :=
    PosVal.consistent_of_nodup (broadcastAxes_nodup spec) _
  have hall : ∀ j : Fin (broadcastAxes spec).length,
      (broadcastAxes spec)[j] ∉ spec.opAxes r →
      (zeroAxes (missingAxes spec r) (fun c _ ↦ Nat.two_pow_pos (exp c)) x j).val = 0 := by
    intro j hnj
    have hj_miss : (broadcastAxes spec)[j] ∈ missingAxes spec r :=
      (mem_missingAxes_iff spec r _).mpr ⟨List.getElem_mem j.isLt, hnj⟩
    simp only [zeroAxes, hj_miss, ↓reduceDIte]
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hcons, hall⟩)]
  congr 1
  ext i
  let j := findAxisPos (broadcastAxes spec) (spec.opAxes r)[i]
    (opAxes_subset_broadcast spec r _ (List.getElem_mem i.isLt))
  have hj_op : (broadcastAxes spec)[j] = (spec.opAxes r)[i] := getElem_findAxisPos _ _ _
  have h1 := restrictPos_apply_of_nodup (broadcastAxes_nodup spec) (opAxes_subset_broadcast spec r)
    (zeroAxes (missingAxes spec r) (fun c _ ↦ Nat.two_pow_pos (exp c)) x) i j hj_op
  have h2 := restrictPos_apply_of_nodup (broadcastAxes_nodup spec) (opAxes_subset_broadcast spec r)
    x i j hj_op
  have hj_nmiss : (broadcastAxes spec)[j] ∉ missingAxes spec r := by
    rw [hj_op]
    intro h
    exact ((mem_missingAxes_iff spec r _).mp h).2 (List.getElem_mem i.isLt)
  have hz : (zeroAxes (missingAxes spec r) (fun c _ ↦ Nat.two_pow_pos (exp c)) x j).val =
      (x j).val := by
    simp only [zeroAxes, hj_nmiss, ↓reduceDIte]
  exact h1.trans (hz.trans h2.symm)

/-- Broadcast rotation count equals `log₂` of the total broadcast expansion factor
(`main.tex:450`). -/
public theorem broadcastRotCount_eq_log2 {α : Type*} (exp : α → ℕ) (L : List α) :
    broadcastRotCount exp L = Nat.log 2 (shapeProd (fun a ↦ 2 ^ exp a) L) := by
  rw [broadcastRotCount, shapeProd_pow2, Nat.log_pow (by omega : 1 < 2)]

/-! ### Step 3: Outer-Contraction Reduction, Contiguity, and Masking (`main.tex:456–496`) -/

/-- Logarithmic rotate-and-sum reduction over the outer contraction axes `C`
(`main.tex:457, 495`). -/
public def reduceSlotsAxes {α R : Type*} [DecidableEq α] [Add R]
    (exp : α → ℕ) (axes : List α) {S : ℕ} [NeZero S] :
    List α → (Fin S → R) → (Fin S → R)
  | [], v => v
  | c :: rest, v =>
      rotSumUp (axisStride (fun b ↦ 2 ^ exp b) axes c) (exp c)
        (reduceSlotsAxes exp axes rest v)

/-- Base case of `reduceSlotsAxes`. -/
public theorem reduceSlotsAxes_nil {α R : Type*} [DecidableEq α] [Add R]
    (exp : α → ℕ) (axes : List α) {S : ℕ} [NeZero S] (v : Fin S → R) :
    reduceSlotsAxes exp axes ([] : List α) v = v := by
  rfl

/-- Step equation for `reduceSlotsAxes`. -/
public theorem reduceSlotsAxes_cons {α R : Type*} [DecidableEq α] [Add R]
    (exp : α → ℕ) (axes : List α) {S : ℕ} [NeZero S] (c : α) (rest : List α)
    (v : Fin S → R) :
    reduceSlotsAxes exp axes (c :: rest) v =
      rotSumUp (axisStride (fun b ↦ 2 ^ exp b) axes c) (exp c)
        (reduceSlotsAxes exp axes rest v) := by
  rfl

/-- Exact number of homomorphic rotations performed by `reduceSlotsAxes` (`main.tex:457, 495`). -/
public def reduceRotCount {α : Type*} (exp : α → ℕ) (C : List α) : ℕ :=
  (C.map exp).sum

/-- Formula for `reduceRotCount`. -/
public theorem reduceRotCount_eq {α : Type*} (exp : α → ℕ) (C : List α) :
    reduceRotCount exp C = (C.map exp).sum := by
  rfl

/-- Reduction rotation count equals `log₂` of the total contracted volume (`main.tex:457, 495`). -/
public theorem reduceRotCount_eq_log2 {α : Type*} (exp : α → ℕ) (C : List α) :
    reduceRotCount exp C = Nat.log 2 (shapeProd (fun a ↦ 2 ^ exp a) C) := by
  rw [reduceRotCount, shapeProd_pow2, Nat.log_pow (by omega : 1 < 2)]

/-- Binary indicator mask selecting the contiguous output prefix `[0, N_O)`
(`main.tex:476, 495`). -/
public def outputMask {R : Type*} [Zero R] [One R] {S : ℕ} (N_O : ℕ) : Fin S → R :=
  fun i ↦ if i.val < N_O then 1 else 0

/-- Sequential per-axis outer contraction reduction equals a single outer-block `rotSumUp` with
stride `shapeProd padDim O` and exponent `(C.map exp).sum`. -/
public theorem reduceSlotsAxes_eq_rotSumUp {α R : Type*} [DecidableEq α] [AddCommMonoid R]
    (exp : α → ℕ) {S : ℕ} [NeZero S] :
    ∀ (C O : List α), (C ++ O).Nodup → ∀ (v : Fin S → R),
      reduceSlotsAxes exp (C ++ O) C v =
        rotSumUp (shapeProd (fun b ↦ 2 ^ exp b) O) (C.map exp).sum v
  | [], O, _, v => by
      simp only [reduceSlotsAxes, List.map_nil, List.sum_nil, rotSumUp_zero]
  | c :: rest, O, hnd, v => by
      have hnd' : c ∉ rest ++ O ∧ (rest ++ O).Nodup := List.nodup_cons.mp hnd
      have hreduce_tail :
          reduceSlotsAxes exp (c :: rest ++ O) rest v =
            reduceSlotsAxes exp (rest ++ O) rest v := by
        have hnot_rest : c ∉ rest := fun h ↦ hnd'.1 (List.mem_append_left O h)
        clear hnd hnd'
        induction rest generalizing v with
        | nil => rfl
        | cons d ds ih =>
            have hne : c ≠ d := fun h ↦ hnot_rest (h ▸ List.mem_cons_self)
            have hnot_ds : c ∉ ds := fun h ↦ hnot_rest (List.mem_cons_of_mem d h)
            simp only [reduceSlotsAxes, List.cons_append, axisStride, hne, ↓reduceIte]
            congr 1
            have hstep : ∀ L : List α, c ∉ L →
                reduceSlotsAxes exp (c :: (d :: ds ++ O)) L v =
                  reduceSlotsAxes exp (d :: ds ++ O) L v := by
              intro L hncL
              induction L with
              | nil => rfl
              | cons e es ihes =>
                  have hce : c ≠ e := fun h ↦ hncL (h ▸ List.mem_cons_self)
                  simp only [reduceSlotsAxes, axisStride, hce, ↓reduceIte]
                  rw [ihes (fun h ↦ hncL (List.mem_cons_of_mem e h))]
            exact hstep ds hnot_ds
      simp only [reduceSlotsAxes]
      rw [hreduce_tail, reduceSlotsAxes_eq_rotSumUp exp rest O hnd'.2 v]
      have hst : axisStride (fun b ↦ 2 ^ exp b) ((c :: rest) ++ O) c =
          2 ^ (rest.map exp).sum * shapeProd (fun b ↦ 2 ^ exp b) O := by
        simp only [List.cons_append, axisStride, ↓reduceIte, shapeProd_append, shapeProd_pow2]
      rw [hst, rotSumUp_add_exp, List.map_cons, List.sum_cons, Nat.add_comm]

/-- Masked outer-contraction reduction computes `packTensor (reduceTensor P)` contiguously in the
first `shapeProd padDim O` slots and zeros all remaining slots (`main.tex:457–463, 495`). -/
public theorem mask_reduceSlots_eq_pack_reduceTensor {α R : Type*} [DecidableEq α] [CommSemiring R]
    (exp : α → ℕ) {C O : List α} (hnd : (C ++ O).Nodup) {S : ℕ} [NeZero S]
    (hfit : shapeProd (fun b ↦ 2 ^ exp b) (C ++ O) ≤ S)
    (P : Tensor (fun b ↦ 2 ^ exp b) (C ++ O) R) :
    outputMask (S := S) (shapeProd (fun b ↦ 2 ^ exp b) O) *
        reduceSlotsAxes (S := S) exp (C ++ O) C
          (packTensor (S := S) (fun b _ ↦ Nat.two_pow_pos (exp b)) P) =
      packTensor (S := S) (fun b _ ↦ Nat.two_pow_pos (exp b)) (reduceTensor P) := by
  let padDim := fun b ↦ 2 ^ exp b
  have hpos : ∀ b ∈ C ++ O, 0 < padDim b := fun b _ ↦ Nat.two_pow_pos (exp b)
  have hposC : ∀ b ∈ C, 0 < padDim b := fun b _ ↦ Nat.two_pow_pos (exp b)
  have hposO : ∀ b ∈ O, 0 < padDim b := fun b _ ↦ Nat.two_pow_pos (exp b)
  rw [reduceSlotsAxes_eq_rotSumUp exp C O hnd]
  have hfit_pow : 2 ^ (C.map exp).sum * shapeProd padDim O ≤ S := by
    rw [← shapeProd_pow2 exp C, ← shapeProd_append]
    exact hfit
  ext i
  simp only [Pi.mul_apply, outputMask]
  by_cases hi : i.val < shapeProd padDim O
  · dsimp only [padDim] at hi ⊢
    simp only [hi, ↓reduceIte, one_mul]
    rw [rotSumUp_reduce_block hfit_pow _ i hi]
    unfold packTensor
    simp only [hi, ↓reduceIte, reduceTensor_apply]
    have hpowC : 2 ^ (C.map exp).sum = shapeProd padDim C := (shapeProd_pow2 exp C).symm
    symm
    refine Finset.sum_bij (fun c _ ↦
      (⟨flatIdx padDim C c, hpowC.symm ▸ flatIdx_lt hposC c⟩ : Fin (2 ^ (C.map exp).sum)))
      ?_ ?_ ?_ ?_
    · intro c _
      exact Finset.mem_univ _
    · intro c₁ _ c₂ _ heq
      have hval : flatIdx padDim C c₁ = flatIdx padDim C c₂ := by
        simpa only [Fin.mk.injEq] using heq
      have := congr_arg (unflatVal padDim C hposC) hval
      rwa [unflatVal_flatIdx hposC, unflatVal_flatIdx hposC] at this
    · intro k _
      have hk : k.val < shapeProd padDim C := hpowC ▸ k.isLt
      exact ⟨unflatVal padDim C hposC k.val, Finset.mem_univ _,
        Fin.ext (flatIdx_unflatVal hposC hk)⟩
    · intro c _
      have hflat_join :
          flatIdx padDim (C ++ O) (joinPos c (unflatVal padDim O hposO i.val)) =
            flatIdx padDim C c * shapeProd padDim O + i.val := by
        rw [flatIdx_append padDim, flatIdx_unflatVal hposO hi]
      have hlt_tot : flatIdx padDim C c * shapeProd padDim O + i.val <
          shapeProd padDim (C ++ O) := by
        rw [← hflat_join]
        exact flatIdx_lt hpos _
      dsimp only [padDim] at hlt_tot ⊢
      simp only [hlt_tot, ↓reduceIte]
      rw [← hflat_join, unflatVal_flatIdx hpos]
  · dsimp only [padDim] at hi ⊢
    simp only [hi, ↓reduceIte, zero_mul]
    exact (packTensor_eq_zero_of_ge hposO _ (not_lt.mp hi)).symm

/-- Outer 2-D reduction (`"ij->j"`) places every column sum contiguously in slots
`0, 1, …, 2^e₂ - 1` (`main.tex:459`, Figure 5 bottom-left). -/
public theorem outerReduction2D_contiguous {R : Type*} [AddCommMonoid R] {e₁ e₂ S : ℕ} [NeZero S]
    (hfit : 2 ^ e₁ * 2 ^ e₂ ≤ S) (A : Fin (2 ^ e₁) → Fin (2 ^ e₂) → R)
    (v : Fin S → R)
    (hv : ∀ (a : Fin (2 ^ e₁)) (b : Fin (2 ^ e₂)),
      v ⟨a.val * 2 ^ e₂ + b.val, by
        have ha : a.val + 1 ≤ 2 ^ e₁ := a.isLt
        have : a.val * 2 ^ e₂ + b.val < (a.val + 1) * 2 ^ e₂ := by
          rw [add_mul, one_mul]; omega
        exact lt_of_lt_of_le this (le_trans (Nat.mul_le_mul_right _ ha) hfit)⟩ = A a b)
    (b : Fin (2 ^ e₂)) :
    rotSumUp (2 ^ e₂) e₁ v ⟨b.val, lt_of_lt_of_le b.isLt
      (le_trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos e₁)) hfit)⟩ =
      ∑ a : Fin (2 ^ e₁), A a b := by
  rw [rotSumUp_reduce_block hfit v _ b.isLt]
  refine Finset.sum_congr rfl fun a _ ↦ hv a b

/-- Inner 2-D reduction (`"ij->i"`) places the `a`-th row sum at strided slot `a * 2^e₂`,
introducing gaps of width `2^e₂ - 1` between adjacent outputs (`main.tex:459`, Figure 5
bottom-right). -/
public theorem innerReduction2D_strided {R : Type*} [AddCommMonoid R] {e₁ e₂ S : ℕ} [NeZero S]
    (hfit : 2 ^ e₁ * 2 ^ e₂ ≤ S) (A : Fin (2 ^ e₁) → Fin (2 ^ e₂) → R)
    (v : Fin S → R)
    (hv : ∀ (a : Fin (2 ^ e₁)) (b : Fin (2 ^ e₂)),
      v ⟨a.val * 2 ^ e₂ + b.val, by
        have ha : a.val + 1 ≤ 2 ^ e₁ := a.isLt
        have : a.val * 2 ^ e₂ + b.val < (a.val + 1) * 2 ^ e₂ := by
          rw [add_mul, one_mul]; omega
        exact lt_of_lt_of_le this (le_trans (Nat.mul_le_mul_right _ ha) hfit)⟩ = A a b)
    (a : Fin (2 ^ e₁)) :
    rotSumUp 1 e₂ v ⟨a.val * 2 ^ e₂, by
      have h0 : 0 < 2 ^ e₂ := Nat.two_pow_pos e₂
      have ha : a.val + 1 ≤ 2 ^ e₁ := a.isLt
      have : a.val * 2 ^ e₂ < (a.val + 1) * 2 ^ e₂ := by rw [add_mul, one_mul]; omega
      exact lt_of_lt_of_le this (le_trans (Nat.mul_le_mul_right _ ha) hfit)⟩ =
      ∑ b : Fin (2 ^ e₂), A a b := by
  rw [rotSumUp_eq_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [rotUp_apply]
  have hlt : a.val * 2 ^ e₂ + b.val < S := by
    have ha : a.val + 1 ≤ 2 ^ e₁ := a.isLt
    have : a.val * 2 ^ e₂ + b.val < (a.val + 1) * 2 ^ e₂ := by rw [add_mul, one_mul]; omega
    exact lt_of_lt_of_le this (le_trans (Nat.mul_le_mul_right _ ha) hfit)
  have hfin :
      (⟨(a.val * 2 ^ e₂ + b.val * 1) % S, Nat.mod_lt _ (NeZero.pos S)⟩ : Fin S) =
        ⟨a.val * 2 ^ e₂ + b.val, hlt⟩ := by
    apply Fin.ext
    dsimp only
    rw [mul_one, Nat.mod_eq_of_lt hlt]
  rw [hfin, hv a b]

/-! ### End-to-End EinHops Pipeline, Correctness, and Resource Bounds (`main.tex:481–496, 590`) -/

/-- For any `EinsumSpec`, `shapeProd (2 ^ exp) spec.outAxes.dedup ≤ shapeProd (2 ^ exp)
(broadcastAxes spec)`. -/
public theorem shapeProd_outAxes_dedup_le_broadcast {α : Type*} [DecidableEq α] {k : ℕ}
    (spec : EinsumSpec α k) (exp : α → ℕ) :
    shapeProd (fun a ↦ 2 ^ exp a) spec.outAxes.dedup ≤
      shapeProd (fun a ↦ 2 ^ exp a) (broadcastAxes spec) :=
  shapeProd_le_of_subset (List.nodup_dedup spec.outAxes) (fun a _ ↦ Nat.two_pow_pos (exp a))
    (fun _ ha ↦ by rw [broadcastAxes_eq spec]; exact List.mem_append_right _ ha)

/-- The complete EinHops FHE slot-space evaluation pipeline (`main.tex:476, 481–496`):
1. Align each packed operand into `broadcastAxes` (NOP for outer-only suffixes, BSGS otherwise).
2. Broadcast each aligned operand across `missingAxes` via `rotSumDown`.
3. Multiply all `k` broadcasted slot vectors via balanced `treeMul`.
4. Reduce over outer `contractAxes` via `rotSumUp`.
5. Multiply by the binary prefix mask `outputMask` whenever contractions occurred.
6. When `spec.outAxes` has repeated labels (e.g. `"i->ii"`), align the deduplicated output into
   `spec.outAxes` via BSGS (a zero-cost identity when `spec.outAxes.Nodup`). -/
public def einHopsEval {α R : Type*} [DecidableEq α] [CommSemiring R] {k : ℕ}
    (spec : EinsumSpec α k) (exp : α → ℕ) (logS n₁ n₂ : ℕ)
    (hfit : shapeProd (fun a ↦ 2 ^ exp a) (broadcastAxes spec) ≤ 2 ^ logS)
    (hfit_ops : ∀ r, shapeProd (fun a ↦ 2 ^ exp a) (spec.opAxes r) ≤ 2 ^ logS)
    (inputs : Fin k → (Fin (2 ^ logS) → R)) : Fin (2 ^ logS) → R :=
  let padDim := fun a ↦ 2 ^ exp a
  let hpos : ∀ a, 0 < padDim a := fun a ↦ Nat.two_pow_pos (exp a)
  let aligned : Fin k → (Fin (2 ^ logS) → R) := fun r ↦
    alignOperandSlots (opAxes_subset_broadcast spec r)
      (fun a _ ↦ hpos a) (fun a _ ↦ hpos a) (hfit_ops r) n₁ n₂ (inputs r)
  let broadcasted : Fin k → (Fin (2 ^ logS) → R) := fun r ↦
    broadcastSlotsAxes exp (broadcastAxes spec) (missingAxes spec r) (aligned r)
  let prodVec : Fin (2 ^ logS) → R := treeMul (List.ofFn broadcasted)
  let reduced : Fin (2 ^ logS) → R :=
    reduceSlotsAxes exp (broadcastAxes spec) (contractAxes spec) prodVec
  let dedupOut : Fin (2 ^ logS) → R :=
    if (contractAxes spec).isEmpty then reduced
    else outputMask (shapeProd padDim spec.outAxes.dedup) * reduced
  if spec.outAxes.Nodup then dedupOut
  else
    bsgsMatVec (slotAlignMatrix (expandAlignSrc (fun _ h ↦ List.mem_dedup.mp h)
      (fun a _ ↦ hpos a) (fun a _ ↦ hpos a)
      (le_trans (shapeProd_outAxes_dedup_le_broadcast spec exp) hfit))) n₁ n₂ dedupOut

/-- Expansion of `einHopsEval`. -/
public theorem einHopsEval_eq {α R : Type*} [DecidableEq α] [CommSemiring R] {k : ℕ}
    (spec : EinsumSpec α k) (exp : α → ℕ) (logS n₁ n₂ : ℕ)
    (hfit : shapeProd (fun a ↦ 2 ^ exp a) (broadcastAxes spec) ≤ 2 ^ logS)
    (hfit_ops : ∀ r, shapeProd (fun a ↦ 2 ^ exp a) (spec.opAxes r) ≤ 2 ^ logS)
    (inputs : Fin k → (Fin (2 ^ logS) → R)) :
    einHopsEval spec exp logS n₁ n₂ hfit hfit_ops inputs =
      let padDim := fun a ↦ 2 ^ exp a
      let hpos : ∀ a, 0 < padDim a := fun a ↦ Nat.two_pow_pos (exp a)
      let aligned : Fin k → (Fin (2 ^ logS) → R) := fun r ↦ alignOperandSlots
        (opAxes_subset_broadcast spec r) (fun a _ ↦ hpos a) (fun a _ ↦ hpos a)
        (hfit_ops r) n₁ n₂ (inputs r)
      let broadcasted : Fin k → (Fin (2 ^ logS) → R) := fun r ↦
        broadcastSlotsAxes exp (broadcastAxes spec) (missingAxes spec r) (aligned r)
      let reduced := reduceSlotsAxes exp (broadcastAxes spec) (contractAxes spec)
        (treeMul (List.ofFn broadcasted))
      let dedupOut := if (contractAxes spec).isEmpty then reduced
        else outputMask (shapeProd padDim spec.outAxes.dedup) * reduced
      if spec.outAxes.Nodup then dedupOut
      else bsgsMatVec (slotAlignMatrix (expandAlignSrc (fun _ h ↦ List.mem_dedup.mp h)
        (fun a _ ↦ hpos a) (fun a _ ↦ hpos a)
        (le_trans (shapeProd_outAxes_dedup_le_broadcast spec exp) hfit))) n₁ n₂ dedupOut := by rfl

private theorem packTensor_eq_of_eq_list {α R : Type*} [Zero R] {dim : α → ℕ}
    {l₁ l₂ : List α} (hl : l₁ = l₂) (hpos₁ : ∀ a ∈ l₁, 0 < dim a)
    (hpos₂ : ∀ a ∈ l₂, 0 < dim a) {S : ℕ} (T₁ : Tensor dim l₁ R) (T₂ : Tensor dim l₂ R)
    (hT : ∀ (x₁ : PosVal dim l₁) (x₂ : PosVal dim l₂),
      (∀ (i : Fin l₁.length) (j : Fin l₂.length), i.val = j.val → (x₁ i).val = (x₂ j).val) →
      T₁ x₁ = T₂ x₂) : packTensor (S := S) hpos₁ T₁ = packTensor (S := S) hpos₂ T₂ := by
  subst hl; ext k; unfold packTensor; split_ifs
  · exact hT _ _ fun i j hij ↦ by have : i = j := Fin.ext hij; subst this; rfl
  · rfl

private theorem restrictPos_nodup_eq {α : Type*} [DecidableEq α] {dim : α → ℕ}
    {l₁ l₂ : List α} (hl : l₁ = l₂) (hnd : l₂.Nodup) (hsub : ∀ a ∈ l₁, a ∈ l₂)
    (x : PosVal dim l₂) (i : Fin l₁.length) (j : Fin l₂.length) (hij : i.val = j.val) :
    (restrictPos hsub x i).val = (x j).val := by
  subst hl
  exact restrictPos_apply_of_nodup hnd hsub x i j (by have h : i = j := Fin.ext hij; subst h; rfl)

/-- **End-to-End EinHops Correctness Theorem** (`main.tex:115, 196, 418–496`):
executing the EinHops FHE slot-space pipeline (BSGS/NOP alignment → `rotSumDown` broadcast →
`treeMul` SIMD multiplication → `rotSumUp` outer reduction → final binary mask → optional
output diagonal alignment) on zero-padded, row-major packed operands produces the exact row-major
packed encoding of the zero-padded mathematical einsum result `evalEinsum spec dim ops`. -/
public theorem einHopsEval_correct {α R : Type*} [DecidableEq α] [CommSemiring R] {k : ℕ}
    (hk : 1 ≤ k) (spec : EinsumSpec α k) {dim : α → ℕ} (exp : α → ℕ)
    (hpad : ∀ a, dim a ≤ 2 ^ exp a) {logS n₁ n₂ : ℕ}
    (hfit : shapeProd (fun a ↦ 2 ^ exp a) (broadcastAxes spec) ≤ 2 ^ logS)
    (hfit_ops : ∀ r, shapeProd (fun a ↦ 2 ^ exp a) (spec.opAxes r) ≤ 2 ^ logS)
    (hbsgs : 2 ^ logS ≤ n₁ * n₂)
    (ops : (r : Fin k) → Tensor dim (spec.opAxes r) R) :
    einHopsEval spec exp logS n₁ n₂ hfit hfit_ops
        (fun r ↦ packTensor (fun a _ ↦ Nat.two_pow_pos (exp a)) (zeroPadTensor (ops r))) =
      packTensor (fun a _ ↦ Nat.two_pow_pos (exp a)) (zeroPadTensor (evalEinsum spec dim ops)) := by
  let padDim := fun a ↦ 2 ^ exp a
  have hpos : ∀ a, 0 < padDim a := fun a ↦ Nat.two_pow_pos (exp a)
  unfold einHopsEval
  dsimp only
  have hbcast : ∀ r : Fin k,
      broadcastSlotsAxes (S := 2 ^ logS) exp (broadcastAxes spec) (missingAxes spec r)
        (alignOperandSlots (opAxes_subset_broadcast spec r)
          (fun a _ ↦ hpos a) (fun a _ ↦ hpos a) (hfit_ops r) n₁ n₂
          (packTensor (fun a _ ↦ hpos a) (zeroPadTensor (ops r)))) =
        packTensor (fun a _ ↦ hpos a)
          (broadcastTensor (opAxes_subset_broadcast spec r) (zeroPadTensor (ops r))) := by
    intro r
    rw [alignOperandSlots_eq_pack_expandPlace (broadcastAxes_nodup spec)
      (opAxes_subset_broadcast spec r) (fun a _ ↦ hpos a) (fun a _ ↦ hpos a)
      (hfit_ops r) hbsgs]
    exact broadcastSlots_expandPlace_eq_pack_broadcastTensor spec exp hfit r
      (zeroPadTensor (ops r))
  simp_rw [hbcast]
  have hprod :
      treeMul (List.ofFn fun r : Fin k ↦
        packTensor (S := 2 ^ logS) (fun a _ ↦ hpos a)
          (broadcastTensor (opAxes_subset_broadcast spec r) (zeroPadTensor (ops r)))) =
        packTensor (S := 2 ^ logS) (fun a _ ↦ hpos a)
          (hadamardProd fun r : Fin k ↦
            broadcastTensor (opAxes_subset_broadcast spec r) (zeroPadTensor (ops r))) := by
    ext i
    rw [treeMul_ofFn]
    exact congr_fun (prod_packTensor (fun a _ ↦ hpos a) hk _) i
  rw [hprod]
  set P := hadamardProd (fun r : Fin k ↦
    broadcastTensor (opAxes_subset_broadcast spec r) (zeroPadTensor (ops r)))
  have hdedup :
      (if (contractAxes spec).isEmpty then
          reduceSlotsAxes (S := 2 ^ logS) exp (broadcastAxes spec) (contractAxes spec)
            (packTensor (S := 2 ^ logS) (fun a _ ↦ hpos a) P)
        else
          outputMask (shapeProd padDim spec.outAxes.dedup) *
            reduceSlotsAxes (S := 2 ^ logS) exp (broadcastAxes spec) (contractAxes spec)
              (packTensor (S := 2 ^ logS) (fun a _ ↦ hpos a) P)) =
        packTensor (S := 2 ^ logS) (fun a _ ↦ hpos a)
          (reduceTensor (C := contractAxes spec) (O := spec.outAxes.dedup) P) := by
    by_cases hempty : (contractAxes spec).isEmpty
    · simp only [hempty, ↓reduceIte]
      have hnil : contractAxes spec = [] := List.isEmpty_iff.mp hempty
      have hmask :
          outputMask (S := 2 ^ logS) (shapeProd padDim spec.outAxes.dedup) *
              reduceSlotsAxes (S := 2 ^ logS) exp (broadcastAxes spec) (contractAxes spec)
                (packTensor (S := 2 ^ logS) (fun a _ ↦ hpos a) P) =
            reduceSlotsAxes (S := 2 ^ logS) exp (broadcastAxes spec) (contractAxes spec)
              (packTensor (S := 2 ^ logS) (fun a _ ↦ hpos a) P) := by
        have hshape : shapeProd padDim (broadcastAxes spec) =
            shapeProd padDim spec.outAxes.dedup := by
          rw [broadcastAxes_eq, hnil, List.nil_append]
        have hred : reduceSlotsAxes (S := 2 ^ logS) exp (broadcastAxes spec) (contractAxes spec)
            (packTensor (S := 2 ^ logS) (fun a _ ↦ hpos a) P) =
            packTensor (S := 2 ^ logS) (fun a _ ↦ hpos a) P := by
          rw [hnil]
          rfl
        rw [hred]
        ext i
        simp only [Pi.mul_apply, outputMask]
        by_cases hi : i.val < shapeProd padDim spec.outAxes.dedup
        · simp only [hi, ↓reduceIte, one_mul]
        · simp only [hi, ↓reduceIte, zero_mul]
          exact (packTensor_eq_zero_of_ge (fun a _ ↦ hpos a) P
            (hshape.symm ▸ not_lt.mp hi)).symm
      rw [← hmask]
      exact mask_reduceSlots_eq_pack_reduceTensor exp (broadcastAxes_nodup spec) hfit P
    · simp only [hempty]
      exact mask_reduceSlots_eq_pack_reduceTensor exp (broadcastAxes_nodup spec) hfit P
  rw [hdedup, ← evalEinsum_zeroPad spec hpad ops, ← einsum_eq_three_step_decomp spec padDim]
  split_ifs with hndO
  · refine packTensor_eq_of_eq_list hndO.dedup (fun a _ ↦ hpos a) (fun a _ ↦ hpos a) _ _ ?_
    intro x₁ x₂ hxeq
    rw [diagPlace_apply, ite_eq_left_of_eq_true _ _ (eq_true (PosVal.consistent_of_nodup hndO x₂))]
    congr 1
    ext i
    let j : Fin spec.outAxes.length :=
      ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (congrArg List.length hndO.dedup)⟩
    have h1 := restrictPos_nodup_eq hndO.dedup hndO (fun _ h ↦ List.mem_dedup.mp h) x₂ i j rfl
    exact (hxeq i j rfl).trans h1.symm
  · rw [bsgs_expand_eq_pack_expandPlace (fun _ h ↦ List.mem_dedup.mp h)
      (fun a _ ↦ hpos a) (fun a _ ↦ hpos a) _ hbsgs]
    congr 1
    exact expandPlace_eq_diagPlace (fun _ h ↦ List.mem_dedup.mp h)
      (fun _ h ↦ List.mem_dedup.mpr h) _

/-- Unpacking the output of `einHopsEval` on any logical output multi-index `y` recovers the
exact mathematical einsum value `evalEinsum spec dim ops y` (`main.tex:185, 495`). -/
public theorem einHopsEval_unpack_logical {α R : Type*} [DecidableEq α] [CommSemiring R] {k : ℕ}
    (hk : 1 ≤ k) (spec : EinsumSpec α k) {dim : α → ℕ} (exp : α → ℕ)
    (hpad : ∀ a, dim a ≤ 2 ^ exp a) {logS n₁ n₂ : ℕ}
    (hfit : shapeProd (fun a ↦ 2 ^ exp a) (broadcastAxes spec) ≤ 2 ^ logS)
    (hfit_ops : ∀ r, shapeProd (fun a ↦ 2 ^ exp a) (spec.opAxes r) ≤ 2 ^ logS)
    (hfit_out : shapeProd (fun a ↦ 2 ^ exp a) spec.outAxes ≤ 2 ^ logS)
    (hbsgs : 2 ^ logS ≤ n₁ * n₂)
    (ops : (r : Fin k) → Tensor dim (spec.opAxes r) R)
    (y : PosVal dim spec.outAxes) :
    unpackTensor (fun a _ ↦ Nat.two_pow_pos (exp a)) hfit_out
        (einHopsEval spec exp logS n₁ n₂ hfit hfit_ops
          (fun r ↦ packTensor (fun a _ ↦ Nat.two_pow_pos (exp a)) (zeroPadTensor (ops r))))
        (embedPos hpad y) =
      evalEinsum spec dim ops y := by
  rw [einHopsEval_correct hk spec exp hpad hfit hfit_ops hbsgs ops,
    unpackTensor_packTensor, zeroPadTensor_embedPos hpad]

/-- Multiplicative level budget of the EinHops pipeline (`main.tex:453, 590`):
at most 1 level if any operand requires BSGS alignment, plus `treeMulDepth k` levels for the
`k`-operand balanced SIMD product tree, plus 1 level for the final binary mask when contracting,
plus 1 alignment level only if `spec.outAxes` has repeated labels (`¬ spec.outAxes.Nodup`). -/
public def einHopsMultDepth {α : Type*} [DecidableEq α] {k : ℕ} (spec : EinsumSpec α k) : ℕ :=
  (if ∃ r : Fin k, ¬ (spec.opAxes r) <:+ broadcastAxes spec then 1 else 0) +
    treeMulDepth k +
    (if (contractAxes spec).isEmpty then 0 else 1) +
    (if spec.outAxes.Nodup then 0 else 1)

/-- Formula for `einHopsMultDepth`. -/
public theorem einHopsMultDepth_eq {α : Type*} [DecidableEq α] {k : ℕ} (spec : EinsumSpec α k) :
    einHopsMultDepth spec =
      (if ∃ r : Fin k, ¬ (spec.opAxes r) <:+ broadcastAxes spec then 1 else 0) +
        treeMulDepth k +
        (if (contractAxes spec).isEmpty then 0 else 1) +
        (if spec.outAxes.Nodup then 0 else 1) := by rfl

/-- General multiplicative level bound when `spec.outAxes.Nodup`: at most `⌈log₂ k⌉ + 2` levels
(`main.tex:453, 590`). -/
public theorem einHopsMultDepth_le {α : Type*} [DecidableEq α] {k : ℕ} (hk : 1 ≤ k)
    (spec : EinsumSpec α k) (hndO : spec.outAxes.Nodup) :
    einHopsMultDepth spec ≤ Nat.clog 2 k + 2 := by
  rw [einHopsMultDepth_eq spec, treeMulDepth_eq_clog hk,
    ite_eq_left_of_eq_true _ _ (eq_true hndO)]
  split_ifs <;> omega

/-- General multiplicative level bound allowing repeated output labels (`¬ spec.outAxes.Nodup`):
at most `⌈log₂ k⌉ + 3` levels. -/
public theorem einHopsMultDepth_le_general {α : Type*} [DecidableEq α] {k : ℕ} (hk : 1 ≤ k)
    (spec : EinsumSpec α k) :
    einHopsMultDepth spec ≤ Nat.clog 2 k + 3 := by
  rw [einHopsMultDepth_eq spec, treeMulDepth_eq_clog hk]
  split_ifs <;> omega

/-- Every binary (`k = 2`) einsum operation with distinct output axes executes within at most `3`
multiplicative levels (`main.tex:590`). -/
public theorem einHopsMultDepth_binary {α : Type*} [DecidableEq α] (spec : EinsumSpec α 2)
    (hndO : spec.outAxes.Nodup) :
    einHopsMultDepth spec ≤ 3 := by
  have h := einHopsMultDepth_le (by decide : 1 ≤ 2) spec hndO
  have hclog : Nat.clog 2 2 = 1 := by decide
  omega

/-- Every ternary (`k = 3`) einsum operation with distinct output axes (such as chained matrix
multiplication `"ij,jk,kl->il"` or bilinear transform `"ik,jkl,il->ij"`) executes within at
most `4` multiplicative levels (`main.tex:590`). -/
public theorem einHopsMultDepth_ternary {α : Type*} [DecidableEq α] (spec : EinsumSpec α 3)
    (hndO : spec.outAxes.Nodup) :
    einHopsMultDepth spec ≤ 4 := by
  have h := einHopsMultDepth_le (by decide : 1 ≤ 3) spec hndO
  have hclog : Nat.clog 2 3 = 2 := by decide
  omega

/-- Pure element-wise / suffix-aligned operations with no contraction (such as `k`-way Hadamard
products `"ij,ij,ij->ij"`) and distinct output axes require zero alignment and zero masking
levels, consuming only `Nat.clog 2 k` levels (`main.tex:590`). -/
public theorem einHopsMultDepth_of_aligned_no_contract {α : Type*} [DecidableEq α] {k : ℕ}
    (hk : 1 ≤ k) (spec : EinsumSpec α k) (hndO : spec.outAxes.Nodup)
    (haligned : ∀ r : Fin k, spec.opAxes r <:+ broadcastAxes spec)
    (hnocontract : contractAxes spec = []) :
    einHopsMultDepth spec = Nat.clog 2 k := by
  unfold einHopsMultDepth
  have hnoex : ¬ ∃ r : Fin k, ¬ (spec.opAxes r) <:+ broadcastAxes spec := by
    push Not
    exact haligned
  have hempty : (contractAxes spec).isEmpty = true := List.isEmpty_iff.mpr hnocontract
  rw [ite_eq_left_of_eq_true _ _ (eq_true hndO)]
  simp only [hnoex, hempty, ↓reduceIte, treeMulDepth_eq_clog hk, zero_add, add_zero]

attribute [nolint defsWithUnderscore]
  shapeProd axisStride flatIdx unflatVal zeroAxis zeroAxes packTensor unpackTensor expandPlace
  expandAlignSrc alignOperandSlots broadcastSlotsAxes broadcastRotCount reduceSlotsAxes
  reduceRotCount outputMask einHopsEval einHopsMultDepth

end Papers.arxiv_2507_07972
