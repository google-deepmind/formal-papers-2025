module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Whiting, "Boundary measurements of
   positive networks on a cylinder of maximal rank 2 and 3", arXiv:2503.19275,
   https://arxiv.org/abs/2503.19275. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_19275.ZeroColumnNetworks
public import TauCeti.Topology.Circle.Degree
public import Mathlib.Data.Fin.Tuple.Sort

import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Block Column Operations and Axial Level-Circle Slice Orderings

This module provides the column-block algebra on `ofColList` and the topological level-circle
slice infrastructure on `CylindricalNetwork` supporting the axial decomposition of `Section 3`
(`Definition 3.1`, `Remark 3.2`, `Proposition 3.5`):

- `concatBlocks`, `isPosConstructibleFrom_ofColList_append_comm`,
  `isPosConstructibleFrom_ofColList_sum_front`, `isPosConstructibleFrom_ofColList_smul_front`,
  `isPosConstructibleFrom_blockReplace`: contiguous column-block merge, duplication, positive
  rescaling, and cyclic block replacement under `IsPosConstructibleFrom`.
- `isConstructibleFrom_deleteZeroCols`: deleting zero columns from a matrix with at least one
  nonzero column via `colJoin` and cyclic shifts.
- `edgeAxialHomeo`, `CrossE`, `sCross`, `crossPt`, `crossArg`, `crossOrder`, `sliceCol`,
  `sliceMatrix`: unique level-circle edge intersections on `S¹ × {t}` and their sorted slice
  matrices.
- `isPosConstructibleFrom_sliceMatrix_of_no_vert`: on any vertex-free axial interval `[t₁, t₂]`,
  `Circle.exists_lift` and the Intermediate Value Theorem show that the circular order of
  crossing edges is preserved, so `sliceMatrix` changes only by cyclic column shifts.
- `exists_branch_free_shift`, `exists_branch_free_order`, `sliceMatrix_eq_blocks_of_clusters`:
  branch-cut-free angle selection and contiguous-block decomposition of `sliceMatrix`.
-/

public section

namespace Papers.arxiv_2503_19275

section BlockColOps

/-- Concatenate a list of column blocks left-to-right. -/
@[expose]
def concatBlocks {α : Type*} : List (List α) → List α
  | [] => []
  | B :: tl => B ++ concatBlocks tl

@[simp]
theorem concatBlocks_nil {α : Type*} : concatBlocks ([] : List (List α)) = [] := rfl

@[simp]
theorem concatBlocks_cons {α : Type*} (B : List α) (tl : List (List α)) :
    concatBlocks (B :: tl) = B ++ concatBlocks tl := rfl

/-- Equality of column lists yields `IsPosConstructibleFrom` on `ofColList`. -/
theorem isPosConstructibleFrom_ofColList_of_eq {m : ℕ} {L₁ L₂ : List (Fin m → ℝ)}
    (h : L₁ = L₂) : IsPosConstructibleFrom (ofColList L₂) (ofColList L₁) := by
  subst h; exact IsPosConstructibleFrom.refl _

/-- Equality of column widths reindexes `IsPosConstructibleFrom` along `finCongr`. -/
theorem isPosConstructibleFrom_submatrix_finCongr {m n₁ n₂ : ℕ}
    (M : Matrix (Fin m) (Fin n₁) ℝ) (h : n₂ = n₁) :
    IsPosConstructibleFrom M (M.submatrix id (finCongr h)) := by
  subst h; exact IsPosConstructibleFrom.refl M

/-- `IsPosConstructibleFrom` across `finCongr` on the target side. -/
theorem isPosConstructibleFrom_submatrix_finCongr_symm {m n₁ n₂ : ℕ}
    (M : Matrix (Fin m) (Fin n₁) ℝ) (h : n₂ = n₁) :
    IsPosConstructibleFrom (M.submatrix id (finCongr h)) M := by
  subst h; exact IsPosConstructibleFrom.refl M

private theorem list_getElem_of_eq {α : Type*} (l : List α) {i j : ℕ} {hi : i < l.length}
    (hj : j < l.length) (h : i = j) : l[i]'hi = l[j]'hj := by
  subst h; rfl

/-- Left cyclic shift moves the head column of `ofColList (v :: L)` to the end. -/
theorem isPosConstructibleFrom_ofColList_cons_snoc {m : ℕ} (v : Fin m → ℝ)
    (L : List (Fin m → ℝ)) :
    IsPosConstructibleFrom (ofColList (L ++ [v])) (ofColList (v :: L)) := by
  have hlen : (v :: L).length = (L ++ [v]).length := by simp
  have heq : colShiftLeft (ofColList (v :: L)) =
      (ofColList (L ++ [v])).submatrix id (finCongr hlen) := by
    ext r j
    simp only [colShiftLeft_apply, ofColList_def, Matrix.of_apply, Matrix.submatrix_apply, id_eq,
      finCongr_apply, Fin.val_cast]
    by_cases hj : j = Fin.last L.length
    · subst hj
      have hrot0 : (finRotate (L.length + 1) (Fin.last L.length)).val = 0 := by
        rw [finRotate_last]; rfl
      change (v :: L)[(finRotate (L.length + 1) (Fin.last L.length)).val] r =
        (L ++ [v])[(Fin.last L.length).val] r
      rw [list_getElem_of_eq (v :: L) (by simp) hrot0]
      simp
    · have hjlt : j.val < L.length := Fin.val_lt_last hj
      have hrot : (finRotate (L.length + 1) j).val = j.val + 1 := by
        rw [finRotate_apply, Fin.val_add_one_of_lt hjlt]
      change (v :: L)[(finRotate (L.length + 1) j).val] r = (L ++ [v])[j.val] r
      rw [list_getElem_of_eq (v :: L) (Nat.succ_lt_succ hjlt) hrot,
        List.getElem_cons_succ, List.getElem_append_left hjlt]
  have h1 := isPosConstructibleFrom_colShiftLeft (ofColList (v :: L))
  rw [heq] at h1
  exact (isPosConstructibleFrom_submatrix_finCongr (ofColList (L ++ [v])) hlen).trans h1

/-- Swapping two concatenated column blocks `A ++ B ↦ B ++ A` is a positive cyclic shift. -/
theorem isPosConstructibleFrom_ofColList_append_comm {m : ℕ} :
    ∀ (A B : List (Fin m → ℝ)),
      IsPosConstructibleFrom (ofColList (B ++ A)) (ofColList (A ++ B))
  | [], B => isPosConstructibleFrom_ofColList_of_eq (by simp)
  | v :: A, B => by
      have hstep1 : IsPosConstructibleFrom (ofColList ((A ++ B) ++ [v]))
          (ofColList (v :: (A ++ B))) :=
        isPosConstructibleFrom_ofColList_cons_snoc v (A ++ B)
      have hassoc1 : (A ++ B) ++ [v] = A ++ (B ++ [v]) := List.append_assoc A B [v]
      have hstep2 := isPosConstructibleFrom_ofColList_append_comm A (B ++ [v])
      have hassoc2 : (B ++ [v]) ++ A = B ++ (v :: A) := by simp [List.append_assoc]
      exact (isPosConstructibleFrom_ofColList_of_eq hassoc2).trans
        (hstep2.trans ((isPosConstructibleFrom_ofColList_of_eq hassoc1).trans hstep1))

/-- Merging a nonempty front block `B` into its single sum column `B.sum` via `colJoin` at `0`. -/
theorem isPosConstructibleFrom_ofColList_sum_front {m : ℕ} :
    ∀ (B : List (Fin m → ℝ)), B ≠ [] → ∀ (rest : List (Fin m → ℝ)),
      IsPosConstructibleFrom (ofColList (B.sum :: rest)) (ofColList (B ++ rest))
  | [], hne, _ => absurd rfl hne
  | [u], _, rest => isPosConstructibleFrom_ofColList_of_eq (by simp)
  | u₁ :: u₂ :: tl, _, rest => by
      let L₀ := u₁ :: u₂ :: (tl ++ rest)
      let L₁ := (u₁ + u₂) :: (tl ++ rest)
      have hlen : L₁.length = (tl ++ rest).length + 1 := rfl
      have hlen0 : L₀.length = (tl ++ rest).length + 2 := rfl
      have hjoin : colJoin ((ofColList L₀).submatrix id (finCongr hlen0.symm)) 0 =
          (ofColList L₁).submatrix id (finCongr hlen.symm) := by
        ext r j
        simp only [colJoin_apply, Matrix.submatrix_apply, id_eq, finCongr_apply, Fin.val_cast,
          ofColList_def, Matrix.of_apply]
        rcases j with ⟨_ | jv, hjv⟩
        · simp [L₀, L₁]; rfl
        · simp [L₀, L₁]
      have hstep1 : IsPosConstructibleFrom (ofColList L₁) (ofColList L₀) := by
        have hj := (PosColOpStep.join ((ofColList L₀).submatrix id (finCongr hlen0.symm))
          0).toIsPosConstructibleFrom
        rw [hjoin] at hj
        exact (isPosConstructibleFrom_submatrix_finCongr (ofColList L₁) hlen.symm).trans
          (hj.trans (isPosConstructibleFrom_submatrix_finCongr_symm (ofColList L₀) hlen0.symm))
      have hih := isPosConstructibleFrom_ofColList_sum_front ((u₁ + u₂) :: tl)
        (List.cons_ne_nil _ _) rest
      have hsum : ((u₁ + u₂) :: tl).sum = (u₁ :: u₂ :: tl).sum := by
        simp [add_assoc]
      exact (isPosConstructibleFrom_ofColList_of_eq (by rw [hsum])).trans (hih.trans hstep1)

private theorem isPosConstructibleFrom_ofColList_double_zero {m : ℕ} (u : Fin m → ℝ)
    (rest : List (Fin m → ℝ)) :
    IsPosConstructibleFrom (ofColList (u :: u :: rest)) (ofColList (u :: rest)) := by
  let L₀ := u :: rest
  let L₁ := u :: u :: rest
  have h0 : L₀.length = rest.length + 1 := rfl
  have h1 : L₁.length = rest.length + 2 := rfl
  have hdbl : colDouble ((ofColList L₀).submatrix id (finCongr h0.symm)) 0 =
      (ofColList L₁).submatrix id (finCongr h1.symm) := by
    ext r ⟨_ | _ | jv, hjv⟩
    · simp only [colDouble_apply, Fin.val_zero, le_refl, ↓reduceDIte, Matrix.submatrix_apply,
        id_eq, finCongr_apply, Fin.cast_mk, ofColList_def, Matrix.of_apply, L₀, L₁,
        List.getElem_cons_zero]
    · simp only [colDouble_apply, Fin.val_zero, Nat.zero_add, Nat.sub_self, Matrix.submatrix_apply,
        id_eq, finCongr_apply, Fin.cast_mk, ofColList_def, Matrix.of_apply, L₀, L₁,
        List.getElem_cons_zero, List.getElem_cons_succ]
      exact dite_eq_right (by omega)
    · simp only [colDouble_apply, Fin.val_zero, Nat.add_sub_cancel, Matrix.submatrix_apply,
        id_eq, finCongr_apply, Fin.cast_mk, ofColList_def, Matrix.of_apply, L₀, L₁,
        List.getElem_cons_succ]
      exact dite_eq_right (by omega)
  have hd := (PosColOpStep.double ((ofColList L₀).submatrix id (finCongr h0.symm))
    0).toIsPosConstructibleFrom
  rw [hdbl] at hd
  exact (isPosConstructibleFrom_submatrix_finCongr (ofColList L₁) h1.symm).trans
    (hd.trans (isPosConstructibleFrom_submatrix_finCongr_symm (ofColList L₀) h0.symm))

private theorem isPosConstructibleFrom_ofColList_rescale_zero {m : ℕ} (u : Fin m → ℝ)
    {w : ℝ} (hw : 0 < w) (rest : List (Fin m → ℝ)) :
    IsPosConstructibleFrom (ofColList ((w • u) :: rest)) (ofColList (u :: rest)) := by
  let L₀ := u :: rest
  let L₁ := (w • u) :: rest
  have h0 : L₀.length = rest.length + 1 := rfl
  have h1 : L₁.length = rest.length + 1 := rfl
  have hres : colRescale ((ofColList L₀).submatrix id (finCongr h0.symm)) 0 w =
      (ofColList L₁).submatrix id (finCongr h1.symm) := by
    ext r j
    simp only [colRescale_apply, Matrix.submatrix_apply, id_eq, finCongr_apply, Fin.val_cast,
      ofColList_def, Matrix.of_apply]
    rcases j with ⟨_ | jv, hjv⟩
    · have h0_eq : (⟨0, hjv⟩ : Fin (rest.length + 1)) = 0 := rfl
      rw [ite_eq_left h0_eq]
      rfl
    · have hne : (⟨jv + 1, hjv⟩ : Fin (rest.length + 1)) ≠ 0 := Fin.succ_ne_zero ⟨jv, by omega⟩
      rw [ite_eq_right hne]
      rfl
  have hr := (PosColOpStep.rescale ((ofColList L₀).submatrix id (finCongr h0.symm))
    0 hw).toIsPosConstructibleFrom
  rw [hres] at hr
  exact (isPosConstructibleFrom_submatrix_finCongr (ofColList L₁) h1.symm).trans
    (hr.trans (isPosConstructibleFrom_submatrix_finCongr_symm (ofColList L₀) h0.symm))

/-- Duplicating and positively rescaling a front column `u` by `ws : List ℝ` (`ws ≠ []`). -/
theorem isPosConstructibleFrom_ofColList_smul_front {m : ℕ} (u : Fin m → ℝ) :
    ∀ (ws : List ℝ), ws ≠ [] → (∀ w ∈ ws, 0 < w) → ∀ (rest : List (Fin m → ℝ)),
      IsPosConstructibleFrom (ofColList (ws.map (· • u) ++ rest)) (ofColList (u :: rest))
  | [], hne, _, _ => absurd rfl hne
  | [w], _, hpos, rest =>
      isPosConstructibleFrom_ofColList_rescale_zero u (hpos w (by simp)) rest
  | w₁ :: w₂ :: tl, _, hpos, rest => by
      have hw₁ : 0 < w₁ := hpos w₁ (by simp)
      have hpos_tl : ∀ w ∈ w₂ :: tl, 0 < w := fun w hw ↦ hpos w (List.mem_cons_of_mem w₁ hw)
      have h1 := isPosConstructibleFrom_ofColList_double_zero u rest
      have h2 := isPosConstructibleFrom_ofColList_rescale_zero u hw₁ (u :: rest)
      have h3 := isPosConstructibleFrom_ofColList_cons_snoc (w₁ • u) (u :: rest)
      have h3_eq : (u :: rest) ++ [w₁ • u] = u :: (rest ++ [w₁ • u]) := rfl
      have h4 := isPosConstructibleFrom_ofColList_smul_front u (w₂ :: tl)
        (List.cons_ne_nil _ _) hpos_tl (rest ++ [w₁ • u])
      have h4_eq : (w₂ :: tl).map (· • u) ++ (rest ++ [w₁ • u]) =
          ((w₂ :: tl).map (· • u) ++ rest) ++ [w₁ • u] := by simp [List.append_assoc]
      have h5 := isPosConstructibleFrom_ofColList_append_comm
        ((w₂ :: tl).map (· • u) ++ rest) [w₁ • u]
      have h5_eq : [w₁ • u] ++ ((w₂ :: tl).map (· • u) ++ rest) =
          (w₁ :: w₂ :: tl).map (· • u) ++ rest := rfl
      exact (isPosConstructibleFrom_ofColList_of_eq h5_eq).trans
        (h5.trans ((isPosConstructibleFrom_ofColList_of_eq h4_eq).trans
          (h4.trans ((isPosConstructibleFrom_ofColList_of_eq h3_eq).trans
            (h3.trans (h2.trans h1))))))

/-- Simultaneous positive block replacement across a list of `(B, C)` column-block pairs. -/
theorem isPosConstructibleFrom_blockReplace {m : ℕ}
    (pairs : List (List (Fin m → ℝ) × List (Fin m → ℝ)))
    (hpairs : ∀ p ∈ pairs, p.1 ≠ [] ∧
      (p.2 = p.1 ∨ ∃ ws : List ℝ, ws ≠ [] ∧ (∀ w ∈ ws, 0 < w) ∧ p.2 = ws.map (· • p.1.sum))) :
    IsPosConstructibleFrom (ofColList (concatBlocks (pairs.map Prod.snd)))
      (ofColList (concatBlocks (pairs.map Prod.fst))) := by
  have aux : ∀ (ps : List (List (Fin m → ℝ) × List (Fin m → ℝ))),
      (∀ p ∈ ps, p.1 ≠ [] ∧
        (p.2 = p.1 ∨ ∃ ws : List ℝ, ws ≠ [] ∧ (∀ w ∈ ws, 0 < w) ∧ p.2 = ws.map (· • p.1.sum))) →
      ∀ (rest : List (Fin m → ℝ)),
        IsPosConstructibleFrom (ofColList (rest ++ concatBlocks (ps.map Prod.snd)))
          (ofColList (concatBlocks (ps.map Prod.fst) ++ rest)) := by
    intro ps
    induction ps with
    | nil =>
        intro _ rest
        exact isPosConstructibleFrom_ofColList_of_eq (by simp)
    | cons p tl ih =>
        intro hps rest
        obtain ⟨hB_ne, hBC⟩ := hps p (by simp)
        have htl : ∀ q ∈ tl, q.1 ≠ [] ∧
            (q.2 = q.1 ∨ ∃ ws : List ℝ, ws ≠ [] ∧ (∀ w ∈ ws, 0 < w) ∧
              q.2 = ws.map (· • q.1.sum)) :=
          fun q hq ↦ hps q (List.mem_cons_of_mem p hq)
        let tailFst := concatBlocks (tl.map Prod.fst) ++ rest
        have hfront : IsPosConstructibleFrom (ofColList (p.2 ++ tailFst))
            (ofColList (p.1 ++ tailFst)) := by
          rcases hBC with hEq | ⟨ws, hws_ne, hws_pos, hC⟩
          · exact isPosConstructibleFrom_ofColList_of_eq (by rw [hEq])
          · rw [hC]
            exact (isPosConstructibleFrom_ofColList_smul_front p.1.sum ws hws_ne hws_pos
              tailFst).trans (isPosConstructibleFrom_ofColList_sum_front p.1 hB_ne tailFst)
        have hrot := isPosConstructibleFrom_ofColList_append_comm p.2 tailFst
        have hmid_eq : tailFst ++ p.2 = concatBlocks (tl.map Prod.fst) ++ (rest ++ p.2) := by
          simp [tailFst, List.append_assoc]
        have hrec := ih htl (rest ++ p.2)
        have hend_eq : (rest ++ p.2) ++ concatBlocks (tl.map Prod.snd) =
            rest ++ concatBlocks ((p :: tl).map Prod.snd) := by
          simp [List.append_assoc]
        have hstart_eq : concatBlocks ((p :: tl).map Prod.fst) ++ rest = p.1 ++ tailFst := by
          simp [tailFst, List.append_assoc]
        exact (isPosConstructibleFrom_ofColList_of_eq hend_eq).trans
          (hrec.trans ((isPosConstructibleFrom_ofColList_of_eq hmid_eq).trans
            (hrot.trans (hfront.trans (isPosConstructibleFrom_ofColList_of_eq hstart_eq)))))
  have h0 := aux pairs hpairs []
  rw [List.append_nil, List.nil_append] at h0
  exact h0

private theorem isConstructibleFrom_finCongr_local {m w₁ w₂ : ℕ}
    (B : Matrix (Fin m) (Fin w₁) ℝ) (hw : w₂ = w₁) :
    IsConstructibleFrom (B.submatrix id (finCongr hw)) B := by
  subst hw; exact IsConstructibleFrom.refl _

private theorem finRotate_symm_iter_local {n : ℕ} [NeZero n] (t : ℕ) (j : Fin n) :
    ((finRotate n).symm)^[t] j = j - Fin.ofNat n t := by
  induction t generalizing j with
  | zero =>
      have h0 : Fin.ofNat n 0 = 0 := rfl
      rw [Function.iterate_zero, id_eq, h0, sub_zero]
  | succ t ih =>
      have hsucc : Fin.ofNat n (t + 1) = Fin.ofNat n t + 1 := by
        apply Fin.ext; simp [Fin.ofNat, Fin.val_add]
      rw [Function.iterate_succ_apply', finRotate_symm_apply, ih, hsucc, sub_sub]

/-- Deleting a single zero column from a matrix with at least two columns is constructible via
cyclic shifts and `colJoin`. -/
theorem isConstructibleFrom_colDelete_of_col_eq_zero {m k : ℕ}
    (M : Matrix (Fin m) (Fin (k + 2)) ℝ) (i : Fin (k + 2)) (hi : M.col i = 0) :
    IsConstructibleFrom (colDelete M i) M := by
  let t : ℕ := (Fin.last (k + 1) - i).val
  have ht : Fin.ofNat (k + 2) t = Fin.last (k + 1) - i :=
    Fin.ext (Nat.mod_eq_of_lt (Fin.last (k + 1) - i).isLt)
  have hit : i + Fin.ofNat (k + 2) t = Fin.last (k + 1) := by
    rw [ht, add_sub_cancel]
  let M' := colShift^[t] M
  have hz' : ∀ r, M' r (Fin.last (k + 1)) = 0 := by
    intro r
    dsimp [M']
    rw [colShift_iterate_apply, finRotate_symm_iter_local]
    have hidx : Fin.last (k + 1) - Fin.ofNat (k + 2) t = i := by
      rw [← hit, add_sub_cancel_right]
    rw [hidx]
    exact congrFun hi r
  have hjoin_eq : colJoin M' (Fin.last k) = colDelete M' (Fin.last (k + 1)) := by
    ext r j
    simp only [colJoin_apply, colDelete_apply, Fin.succAbove_last]
    by_cases hj : j = Fin.last k
    · subst hj
      simp only [Fin.val_last, lt_irrefl, ↓reduceIte]
      have hz_last : M' r ⟨k + 1, by omega⟩ = 0 := hz' r
      rw [hz_last, add_zero]
      rfl
    · have hjlt : j.val < (Fin.last k).val := Fin.val_lt_last hj
      simp only [hjlt, ↓reduceIte]
      rfl
  have hdel_M' : IsConstructibleFrom (colDelete M' (Fin.last (k + 1))) M := by
    have hj := (ColOpStep.join M' (Fin.last k)).toIsConstructibleFrom
    rw [hjoin_eq] at hj
    exact hj.trans (isConstructibleFrom_colShift_iterate t M)
  have hrot : ∀ (s : ℕ) (A : Matrix (Fin m) (Fin (k + 2)) ℝ) (idx : Fin (k + 2)),
      IsPosRescaleShiftFrom
        (colDelete (colShift^[s] A) (idx + Fin.ofNat (k + 2) s))
        (colDelete A idx) := by
    intro s
    induction s with
    | zero =>
        intro A idx
        have h0 : Fin.ofNat (k + 2) 0 = 0 := rfl
        rw [Function.iterate_zero, id_eq, h0, add_zero]
        exact IsPosRescaleShiftFrom.refl _
    | succ s ihs =>
        intro A idx
        have hsucc : Fin.ofNat (k + 2) (s + 1) = Fin.ofNat (k + 2) s + 1 := by
          apply Fin.ext; simp [Fin.ofNat, Fin.val_add]
        rw [Function.iterate_succ_apply', hsucc, ← add_assoc]
        let j' := idx + Fin.ofNat (k + 2) s + 1
        have hstep_del : IsPosRescaleShiftFrom
            (colDelete (colShift (colShift^[s] A)) j')
            (colDelete (colShift^[s] A) (cycPrev j')) := by
          induction j' using Fin.cases with
          | zero =>
              rw [cycPrev_zero, colDelete_colShift_zero]
              exact IsPosRescaleShiftFrom.refl _
          | succ q =>
              rw [cycPrev_succ, colDelete_colShift_succ]
              exact (PosRescaleShiftStep.shift _).toIsPosRescaleShiftFrom
        have hprev : cycPrev j' = idx + Fin.ofNat (k + 2) s := by
          dsimp [j']; rw [cycPrev_eq_sub_one, add_sub_cancel_right]
        rw [hprev] at hstep_del
        exact hstep_del.trans (ihs A idx)
  have hs := hrot t M i
  rw [hit] at hs
  exact hs.symm.toIsConstructibleFrom.trans hdel_M'

/-- Deleting all zero columns from a matrix with at least one nonzero column is constructible via
`colJoin` and cyclic shifts. -/
theorem isConstructibleFrom_deleteZeroCols {m : ℕ} :
    ∀ {n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ), 0 < (nonzeroColList M).length →
      IsConstructibleFrom (nonzeroColsMatrix M) M
  | 0, M, hpos => by rw [nonzeroColList_def, colList_def] at hpos; simp at hpos
  | 1, M, hpos => by
      have hnz0 : M.col 0 ≠ 0 := by
        intro hz
        have : nonzeroColList M = [] := by
          classical
          rw [nonzeroColList_def, colList_def]
          simp [hz]
        simp [this] at hpos
      obtain ⟨hlen, heq⟩ := nonzeroColsMatrix_eq_of_forall_ne_zero M fun j ↦ by
        rcases j with ⟨_ | jv, hjv⟩
        · exact hnz0
        · omega
      rw [heq]
      exact isConstructibleFrom_finCongr_local M hlen
  | k + 2, M, hpos => by
      by_cases hall : ∀ j : Fin (k + 2), M.col j ≠ 0
      · obtain ⟨hlen, heq⟩ := nonzeroColsMatrix_eq_of_forall_ne_zero M hall
        rw [heq]
        exact isConstructibleFrom_finCongr_local M hlen
      · push Not at hall
        obtain ⟨i, hi⟩ := hall
        have hdel_M : IsConstructibleFrom (colDelete M i) M :=
          isConstructibleFrom_colDelete_of_col_eq_zero M i hi
        have hlist_eq : nonzeroColList (colDelete M i) = nonzeroColList M := by
          have hi_lt : i.val < (colList M).length := by
            rw [colList_def, List.length_ofFn]; exact i.isLt
          have hcol_del : colList (colDelete M i) = (colList M).eraseIdx i.val := by
            apply List.ext_getElem
            · rw [List.length_eraseIdx_of_lt hi_lt]; simp [colList_def]
            · intro q hq₁ hq₂
              simp only [colList_def, List.getElem_ofFn, List.getElem_eraseIdx]
              ext r
              simp only [colDelete_apply, Matrix.col_apply]
              split_ifs with hlt
              · rw [Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; exact hlt)]; rfl
              · have hge : i.val ≤ q := Nat.not_lt.mp hlt
                rw [Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; exact hge)]; rfl
          have hcol_get : (colList M)[i.val]'hi_lt = 0 := by
            simp only [colList_def, List.getElem_ofFn]; exact hi
          have hsplit : colList M =
              (colList M).take i.val ++ 0 :: (colList M).drop (i.val + 1) := by
            conv_lhs => rw [← List.take_append_drop i.val (colList M)]
            rw [List.drop_eq_getElem_cons hi_lt, hcol_get]
          rw [nonzeroColList_def, nonzeroColList_def, hcol_del, List.eraseIdx_eq_take_drop_succ]
          conv_rhs => rw [hsplit]
          simp [List.filter_append]
        have ih := isConstructibleFrom_deleteZeroCols (colDelete M i) (hlist_eq ▸ hpos)
        have hlen_eq : (nonzeroColList (colDelete M i)).length = (nonzeroColList M).length :=
          congrArg List.length hlist_eq
        have hmat_eq : nonzeroColsMatrix M =
            (nonzeroColsMatrix (colDelete M i)).submatrix id (finCongr hlen_eq.symm) := by
          ext r j
          simp only [nonzeroColsMatrix_def, ofColList_def, Matrix.of_apply, Matrix.submatrix_apply,
            id_eq, finCongr_apply, Fin.val_cast]
          have hget : (nonzeroColList M)[j.val] =
              (nonzeroColList (colDelete M i))[j.val]'(by omega) := by
            simp [hlist_eq]
          exact congrFun hget r
        rw [hmat_eq]
        exact (isConstructibleFrom_finCongr_local _ hlen_eq.symm).trans (ih.trans hdel_M)

end BlockColOps

section AxialSlices

/-- Homeomorphism `[0, 1] ≃ₜ [z(src e), z(dst e)]` induced by the strictly increasing axial
coordinate of `N.embedE e`. -/
@[expose]
noncomputable def edgeAxialHomeo (N : CylindricalNetwork) (e : N.E) :
    Set.Icc (0 : ℝ) 1 ≃ₜ
      Set.Icc ((N.embedV (N.src e)).2 : ℝ) ((N.embedV (N.dst e)).2 : ℝ) := by
  let a₀ : ℝ := ((N.embedV (N.src e)).2 : ℝ)
  let b₀ : ℝ := ((N.embedV (N.dst e)).2 : ℝ)
  have hmon_le : ∀ s₁ s₂ : Set.Icc (0 : ℝ) 1,
      s₁ ≤ s₂ → ((N.embedE e s₁).2 : ℝ) ≤ ((N.embedE e s₂).2 : ℝ) := by
    intro s₁ s₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact (N.embedE_strictMono e s₁ s₂ hlt).le
  have hmem : ∀ s : Set.Icc (0 : ℝ) 1, ((N.embedE e s).2 : ℝ) ∈ Set.Icc a₀ b₀ := by
    intro s
    have h0 := hmon_le ⟨0, le_rfl, zero_le_one⟩ s s.2.1
    have h1 := hmon_le s ⟨1, zero_le_one, le_rfl⟩ s.2.2
    rw [N.embedE_zero e] at h0
    rw [N.embedE_one e] at h1
    exact ⟨h0, h1⟩
  let f : Set.Icc (0 : ℝ) 1 → Set.Icc a₀ b₀ := fun s ↦ ⟨((N.embedE e s).2 : ℝ), hmem s⟩
  have hf_cont : Continuous f :=
    Continuous.subtype_mk
      (continuous_subtype_val.comp (continuous_snd.comp (N.embedE e).continuous)) _
  have hf_inj : Function.Injective f := by
    intro s₁ s₂ heq
    rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
    · exact absurd (congrArg Subtype.val heq) (N.embedE_strictMono e s₁ s₂ hlt).ne
    · rfl
    · exact absurd (congrArg Subtype.val heq) (N.embedE_strictMono e s₂ s₁ hgt).ne'
  have hf_surj : Function.Surjective f := by
    intro y
    let clamp : ℝ → Set.Icc (0 : ℝ) 1 := fun x ↦
      ⟨max 0 (min 1 x), by constructor <;> simp⟩
    have hcont : Continuous fun x : ℝ ↦ ((N.embedE e (clamp x)).2 : ℝ) :=
      continuous_subtype_val.comp
        (continuous_snd.comp ((N.embedE e).continuous.comp (by fun_prop)))
    have hc0 : clamp 0 = ⟨0, by norm_num⟩ := by ext; simp [clamp]
    have hc1 : clamp 1 = ⟨1, by norm_num⟩ := by ext; simp [clamp]
    have hy0 : ((N.embedE e (clamp 0)).2 : ℝ) ≤ (y : ℝ) := by
      rw [hc0, N.embedE_zero]; exact y.2.1
    have hy1 : (y : ℝ) ≤ ((N.embedE e (clamp 1)).2 : ℝ) := by
      rw [hc1, N.embedE_one]; exact y.2.2
    obtain ⟨s, hs_mem, hs_eq⟩ :=
      intermediate_value_Icc zero_le_one hcont.continuousOn ⟨hy0, hy1⟩
    have hcs : clamp s = ⟨s, hs_mem⟩ := by
      ext; dsimp [clamp]
      rw [min_eq_right hs_mem.2, max_eq_right hs_mem.1]
    dsimp only at hs_eq
    rw [hcs] at hs_eq
    exact ⟨⟨s, hs_mem⟩, Subtype.ext hs_eq⟩
  exact @Continuous.homeoOfEquivCompactToT2 _ _ _ _
    (isCompact_iff_compactSpace.mp isCompact_Icc) _
    (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩) hf_cont

@[simp]
theorem edgeAxialHomeo_apply_val (N : CylindricalNetwork) (e : N.E)
    (s : Set.Icc (0 : ℝ) 1) :
    (edgeAxialHomeo N e s : ℝ) = ((N.embedE e s).2 : ℝ) := rfl

@[simp]
theorem edgeAxialHomeo_symm_snd (N : CylindricalNetwork) (e : N.E)
    (y : Set.Icc ((N.embedV (N.src e)).2 : ℝ) ((N.embedV (N.dst e)).2 : ℝ)) :
    ((N.embedE e ((edgeAxialHomeo N e).symm y)).2 : ℝ) = (y : ℝ) := by
  change (edgeAxialHomeo N e ((edgeAxialHomeo N e).symm y) : ℝ) = (y : ℝ)
  rw [(edgeAxialHomeo N e).apply_symm_apply]

theorem edgeAxialHomeo_symm_mem_Ioo (N : CylindricalNetwork) (e : N.E)
    (y : Set.Icc ((N.embedV (N.src e)).2 : ℝ) ((N.embedV (N.dst e)).2 : ℝ))
    (hgt : ((N.embedV (N.src e)).2 : ℝ) < (y : ℝ))
    (hlt : (y : ℝ) < ((N.embedV (N.dst e)).2 : ℝ)) :
    0 < ((edgeAxialHomeo N e).symm y : ℝ) ∧ ((edgeAxialHomeo N e).symm y : ℝ) < 1 := by
  let s := (edgeAxialHomeo N e).symm y
  have hs_val : ((N.embedE e s).2 : ℝ) = (y : ℝ) := edgeAxialHomeo_symm_snd N e y
  refine ⟨lt_of_le_of_ne s.2.1 fun h0 ↦ ?_, lt_of_le_of_ne s.2.2 fun h1 ↦ ?_⟩
  · have hs0 : s = ⟨0, le_rfl, zero_le_one⟩ := Subtype.ext h0.symm
    rw [hs0, N.embedE_zero e] at hs_val
    exact hgt.ne hs_val
  · have hs1 : s = ⟨1, zero_le_one, le_rfl⟩ := Subtype.ext h1
    rw [hs1, N.embedE_one e] at hs_val
    exact hlt.ne hs_val.symm

/-- Edges of `N` crossing the level circle `S¹ × {t}`. -/
@[expose]
def CrossE (N : CylindricalNetwork) (t : ℝ) : Type :=
  { e : N.E // ((N.embedV (N.src e)).2 : ℝ) < t ∧ t < ((N.embedV (N.dst e)).2 : ℝ) }

noncomputable instance (N : CylindricalNetwork) (t : ℝ) : Fintype (CrossE N t) := by
  dsimp [CrossE]; infer_instance

noncomputable instance (N : CylindricalNetwork) (t : ℝ) : DecidableEq (CrossE N t) :=
  Classical.decEq _

/-- Unique parameter `s ∈ (0, 1)` where edge `e : CrossE N t` crosses `S¹ × {t}`. -/
@[expose]
noncomputable def sCross (N : CylindricalNetwork) (t : ℝ) (e : CrossE N t) :
    Set.Icc (0 : ℝ) 1 :=
  (edgeAxialHomeo N e.1).symm ⟨t, e.2.1.le, e.2.2.le⟩

/-- Definitional unfolding of `sCross`. -/
theorem sCross_def (N : CylindricalNetwork) (t : ℝ) (e : CrossE N t) :
    sCross N t e = (edgeAxialHomeo N e.1).symm ⟨t, e.2.1.le, e.2.2.le⟩ := rfl

/-- Crossing point on `Circle` of `e : CrossE N t` at height `t`. -/
@[expose]
noncomputable def crossPt (N : CylindricalNetwork) (t : ℝ) (e : CrossE N t) : Circle :=
  (N.embedE e.1 (sCross N t e)).1

/-- Definitional unfolding of `crossPt`. -/
theorem crossPt_def (N : CylindricalNetwork) (t : ℝ) (e : CrossE N t) :
    crossPt N t e = (N.embedE e.1 (sCross N t e)).1 := rfl

theorem crossPt_injective (N : CylindricalNetwork) (t : ℝ) :
    Function.Injective (crossPt N t) := by
  intro e₁ e₂ hc
  by_contra hne
  have he12 : e₁.1 ≠ e₂.1 := fun h ↦ hne (Subtype.ext h)
  have hb₁ := edgeAxialHomeo_symm_mem_Ioo N e₁.1 ⟨t, e₁.2.1.le, e₁.2.2.le⟩ e₁.2.1 e₁.2.2
  have hb₂ := edgeAxialHomeo_symm_mem_Ioo N e₂.1 ⟨t, e₂.2.1.le, e₂.2.2.le⟩ e₂.2.1 e₂.2.2
  have hz : ((N.embedE e₁.1 (sCross N t e₁)).2 : ℝ) =
      ((N.embedE e₂.1 (sCross N t e₂)).2 : ℝ) := by
    dsimp [sCross]
    rw [edgeAxialHomeo_symm_snd, edgeAxialHomeo_symm_snd]
  exact N.embedE_disjoint he12 (sCross N t e₁) (sCross N t e₂)
    hb₁.1 hb₁.2 hb₂.1 hb₂.2 (Prod.ext hc (Subtype.ext hz))

/-- Principal argument `Complex.arg (exp (-θ) * crossPt N t e) ∈ (-π, π]` at height `t`. -/
@[expose]
noncomputable def crossArg (N : CylindricalNetwork) (θ t : ℝ) (e : CrossE N t) : ℝ :=
  Complex.arg ((Circle.exp (-θ) * crossPt N t e : Circle) : ℂ)

theorem crossArg_injective (N : CylindricalNetwork) (θ t : ℝ) :
    Function.Injective (crossArg N θ t) := by
  intro e₁ e₂ harg
  have hexp := congrArg Circle.exp harg
  change Circle.exp (Complex.arg ((Circle.exp (-θ) * crossPt N t e₁ : Circle) : ℂ)) =
    Circle.exp (Complex.arg ((Circle.exp (-θ) * crossPt N t e₂ : Circle) : ℂ)) at hexp
  rw [Circle.exp_arg, Circle.exp_arg] at hexp
  have hc : crossPt N t e₁ = crossPt N t e₂ := mul_left_cancel hexp
  exact crossPt_injective N t hc

/-- Unique enumeration `Fin (Fintype.card (CrossE N t)) ≃ CrossE N t` sorted in strictly
increasing order of `crossArg N θ t`. -/
@[expose]
noncomputable def crossOrder (N : CylindricalNetwork) (θ t : ℝ) :
    Fin (Fintype.card (CrossE N t)) ≃ CrossE N t :=
  let e₀ := (Fintype.equivFin (CrossE N t)).symm
  (Tuple.sort (fun j ↦ crossArg N θ t (e₀ j))).trans e₀

theorem crossOrder_strictMono (N : CylindricalNetwork) (θ t : ℝ) :
    StrictMono (fun j ↦ crossArg N θ t (crossOrder N θ t j)) := by
  let e₀ := (Fintype.equivFin (CrossE N t)).symm
  let g : Fin (Fintype.card (CrossE N t)) → ℝ := fun j ↦ crossArg N θ t (e₀ j)
  have hmono : Monotone (g ∘ Tuple.sort g) := Tuple.monotone_sort g
  have hinj : Function.Injective (g ∘ Tuple.sort g) :=
    ((crossArg_injective N θ t).comp e₀.injective).comp (Tuple.sort g).injective
  exact fun j₁ j₂ hlt ↦ hmono.strictMono_of_injective hinj hlt

/-- Weighted source-to-edge measurement vector
`r ↦ boundaryMeasurement N (srcs r) (src e) * w(e)`. -/
@[expose]
noncomputable def sliceCol {m : ℕ} (N : CylindricalNetwork) (srcs : Fin m ↪ N.V) (e : N.E) :
    Fin m → ℝ :=
  fun r ↦ N.boundaryMeasurement (srcs r) (N.src e) * (N.weight e : ℝ)

/-- Evaluation of `sliceCol` at source index `r`. -/
@[simp]
theorem sliceCol_apply {m : ℕ} (N : CylindricalNetwork) (srcs : Fin m ↪ N.V)
    (e : N.E) (r : Fin m) :
    sliceCol N srcs e r = N.boundaryMeasurement (srcs r) (N.src e) * (N.weight e : ℝ) := rfl

/-- Boundary measurement matrix of the cut network `N_t` at height `t` ordered by `crossOrder`. -/
@[expose]
noncomputable def sliceMatrix {m : ℕ} (N : CylindricalNetwork) (srcs : Fin m ↪ N.V)
    (θ t : ℝ) : Matrix (Fin m) (Fin (Fintype.card (CrossE N t))) ℝ :=
  Matrix.of fun r j ↦ sliceCol N srcs (crossOrder N θ t j).1 r

/-- **Vertex-Free Interval Lemma**: If `[t₁, t₂]` contains no vertex axial coordinates of `N`,
then `sliceMatrix N srcs θ₂ t₂` is positively constructible from `sliceMatrix N srcs θ₁ t₁` via
cyclic column shifts. -/
theorem isPosConstructibleFrom_sliceMatrix_of_no_vert {m : ℕ} (N : CylindricalNetwork)
    (srcs : Fin m ↪ N.V) (θ₁ θ₂ t₁ t₂ : ℝ) (ht : t₁ ≤ t₂)
    (hfree : ∀ v : N.V, ((N.embedV v).2 : ℝ) < t₁ ∨ t₂ < ((N.embedV v).2 : ℝ)) :
    IsPosConstructibleFrom (sliceMatrix N srcs θ₂ t₂) (sliceMatrix N srcs θ₁ t₁) := by
  have hcross_iff : ∀ e : N.E,
      (((N.embedV (N.src e)).2 : ℝ) < t₁ ∧ t₁ < ((N.embedV (N.dst e)).2 : ℝ)) ↔
        (((N.embedV (N.src e)).2 : ℝ) < t₂ ∧ t₂ < ((N.embedV (N.dst e)).2 : ℝ)) := by
    intro e
    constructor
    · rintro ⟨hs₁, hd₁⟩
      refine ⟨hs₁.trans_le ht, ?_⟩
      rcases hfree (N.dst e) with hlt | hgt
      · linarith
      · exact hgt
    · rintro ⟨hs₂, hd₂⟩
      refine ⟨?_, ht.trans_lt hd₂⟩
      rcases hfree (N.src e) with hlt | hgt
      · exact hlt
      · linarith
  let eqvCross : CrossE N t₁ ≃ CrossE N t₂ := Equiv.subtypeEquivRight hcross_iff
  let k := Fintype.card (CrossE N t₁)
  have hk : Fintype.card (CrossE N t₂) = k := Fintype.card_congr eqvCross.symm
  let ord₁ : Fin k ≃ CrossE N t₁ := crossOrder N θ₁ t₁
  let ord₂ : Fin k ≃ CrossE N t₂ := (finCongr hk.symm).trans (crossOrder N θ₂ t₂)
  let σ : Equiv.Perm (Fin k) := ord₂.trans (eqvCross.symm.trans ord₁.symm)
  have hord₂_eq : ∀ j : Fin k, (ord₂ j).1 = (ord₁ (σ j)).1 := by
    intro j
    have h : eqvCross (ord₁ (σ j)) = ord₂ j := by
      simp [σ]
    exact congrArg Subtype.val h.symm
  have hseg : ∀ (e : CrossE N t₁) (τ : unitInterval),
      ((N.embedV (N.src e.1)).2 : ℝ) < (1 - (τ : ℝ)) * t₁ + (τ : ℝ) * t₂ ∧
        (1 - (τ : ℝ)) * t₁ + (τ : ℝ) * t₂ < ((N.embedV (N.dst e.1)).2 : ℝ) := by
    intro e τ
    have hτ0 : 0 ≤ (τ : ℝ) := τ.2.1
    have hτ1 : 0 ≤ 1 - (τ : ℝ) := sub_nonneg.mpr τ.2.2
    have hdst2 : t₂ < ((N.embedV (N.dst e.1)).2 : ℝ) := ((hcross_iff e.1).mp e.2).2
    exact ⟨by nlinarith [e.2.1], by nlinarith⟩
  let curve : CrossE N t₁ → C(unitInterval, Circle) := fun e ↦
    { toFun := fun τ ↦
        let y : Set.Icc ((N.embedV (N.src e.1)).2 : ℝ) ((N.embedV (N.dst e.1)).2 : ℝ) :=
          ⟨(1 - (τ : ℝ)) * t₁ + (τ : ℝ) * t₂, (hseg e τ).1.le, (hseg e τ).2.le⟩
        (N.embedE e.1 ((edgeAxialHomeo N e.1).symm y)).1
      continuous_toFun := by
        have hy : Continuous fun τ : unitInterval ↦
            (⟨(1 - (τ : ℝ)) * t₁ + (τ : ℝ) * t₂, (hseg e τ).1.le, (hseg e τ).2.le⟩ :
              Set.Icc ((N.embedV (N.src e.1)).2 : ℝ) ((N.embedV (N.dst e.1)).2 : ℝ)) :=
          Continuous.subtype_mk (by fun_prop) _
        exact continuous_fst.comp
          ((N.embedE e.1).continuous.comp ((edgeAxialHomeo N e.1).continuous_symm.comp hy)) }
  have hcurve_zero : ∀ i : Fin k, curve (ord₁ i) 0 = crossPt N t₁ (ord₁ i) := by
    intro i
    dsimp [curve, crossPt, sCross]
    congr 2
    ext
    simp
  have hcurve_one : ∀ i : Fin k, curve (ord₁ i) 1 = crossPt N t₂ (eqvCross (ord₁ i)) := by
    intro i
    let y₁ : Set.Icc ((N.embedV (N.src (ord₁ i).1)).2 : ℝ)
        ((N.embedV (N.dst (ord₁ i).1)).2 : ℝ) :=
      ⟨(1 - ((1 : unitInterval) : ℝ)) * t₁ + ((1 : unitInterval) : ℝ) * t₂,
        (hseg (ord₁ i) 1).1.le, (hseg (ord₁ i) 1).2.le⟩
    let y₂ : Set.Icc ((N.embedV (N.src (ord₁ i).1)).2 : ℝ)
        ((N.embedV (N.dst (ord₁ i).1)).2 : ℝ) :=
      ⟨t₂, (eqvCross (ord₁ i)).2.1.le, (eqvCross (ord₁ i)).2.2.le⟩
    have hy : y₁ = y₂ := Subtype.ext (by dsimp [y₁, y₂]; simp)
    change (N.embedE (ord₁ i).1 ((edgeAxialHomeo N (ord₁ i).1).symm y₁)).1 =
      (N.embedE (ord₁ i).1 ((edgeAxialHomeo N (ord₁ i).1).symm y₂)).1
    rw [hy]
  have hcurve_disj : ∀ {i₁ i₂ : Fin k}, i₁ ≠ i₂ → ∀ τ : unitInterval,
      curve (ord₁ i₁) τ ≠ curve (ord₁ i₂) τ := by
    intro i₁ i₂ hne τ hc
    have he_ne : (ord₁ i₁).1 ≠ (ord₁ i₂).1 :=
      fun h ↦ hne (ord₁.injective (Subtype.ext h))
    let y₁ : Set.Icc ((N.embedV (N.src (ord₁ i₁).1)).2 : ℝ)
        ((N.embedV (N.dst (ord₁ i₁).1)).2 : ℝ) :=
      ⟨(1 - (τ : ℝ)) * t₁ + (τ : ℝ) * t₂, (hseg (ord₁ i₁) τ).1.le, (hseg (ord₁ i₁) τ).2.le⟩
    let y₂ : Set.Icc ((N.embedV (N.src (ord₁ i₂).1)).2 : ℝ)
        ((N.embedV (N.dst (ord₁ i₂).1)).2 : ℝ) :=
      ⟨(1 - (τ : ℝ)) * t₁ + (τ : ℝ) * t₂, (hseg (ord₁ i₂) τ).1.le, (hseg (ord₁ i₂) τ).2.le⟩
    have hb₁ := edgeAxialHomeo_symm_mem_Ioo N (ord₁ i₁).1 y₁
      (hseg (ord₁ i₁) τ).1 (hseg (ord₁ i₁) τ).2
    have hb₂ := edgeAxialHomeo_symm_mem_Ioo N (ord₁ i₂).1 y₂
      (hseg (ord₁ i₂) τ).1 (hseg (ord₁ i₂) τ).2
    have hz : ((N.embedE (ord₁ i₁).1 ((edgeAxialHomeo N (ord₁ i₁).1).symm y₁)).2 : ℝ) =
        ((N.embedE (ord₁ i₂).1 ((edgeAxialHomeo N (ord₁ i₂).1).symm y₂)).2 : ℝ) := by
      rw [edgeAxialHomeo_symm_snd, edgeAxialHomeo_symm_snd]
    exact N.embedE_disjoint he_ne _ _ hb₁.1 hb₁.2 hb₂.1 hb₂.2 (Prod.ext hc (Subtype.ext hz))
  have hex_lift : ∀ i : Fin k, ∃ Φ : C(unitInterval, ℝ),
      Φ 0 = θ₁ + crossArg N θ₁ t₁ (ord₁ i) ∧
      ∀ τ : unitInterval, Circle.exp (Φ τ) = curve (ord₁ i) τ := by
    intro i
    let p_i : Path (crossPt N t₁ (ord₁ i)) (crossPt N t₂ (eqvCross (ord₁ i))) :=
      { toContinuousMap := curve (ord₁ i)
        source' := hcurve_zero i
        target' := hcurve_one i }
    obtain ⟨θ_raw, hθ_raw⟩ := Circle.exists_lift p_i
    let c₀ := θ₁ + crossArg N θ₁ t₁ (ord₁ i)
    let Φ : C(unitInterval, ℝ) :=
      { toFun := fun τ ↦ θ_raw τ - θ_raw 0 + c₀
        continuous_toFun := by fun_prop }
    refine ⟨Φ, by simp [Φ, c₀], fun τ ↦ ?_⟩
    have hexp_c₀ : Circle.exp c₀ = crossPt N t₁ (ord₁ i) := by
      change Circle.exp (θ₁ + Complex.arg ((Circle.exp (-θ₁) * crossPt N t₁ (ord₁ i) : Circle) : ℂ))
        = crossPt N t₁ (ord₁ i)
      rw [Circle.exp_add, Circle.exp_arg, ← mul_assoc, ← Circle.exp_add, add_neg_cancel,
        Circle.exp_zero, one_mul]
    have hexp_0 : Circle.exp (θ_raw 0) = crossPt N t₁ (ord₁ i) :=
      (hθ_raw 0).trans (hcurve_zero i)
    have hlin : Φ τ = θ_raw τ + (-(θ_raw 0) + c₀) := by dsimp [Φ]; ring
    rw [hlin, Circle.exp_add, hθ_raw τ, Circle.exp_add, Circle.exp_neg, hexp_0, hexp_c₀,
      inv_mul_cancel, mul_one]
    rfl
  let Φ : Fin k → C(unitInterval, ℝ) := fun i ↦ (hex_lift i).choose
  have hΦ_zero : ∀ i : Fin k, Φ i 0 = θ₁ + crossArg N θ₁ t₁ (ord₁ i) :=
    fun i ↦ (hex_lift i).choose_spec.1
  have hΦ_exp : ∀ (i : Fin k) (τ : unitInterval), Circle.exp (Φ i τ) = curve (ord₁ i) τ :=
    fun i τ ↦ (hex_lift i).choose_spec.2 τ
  have hΦ_one_mono : ∀ i₁ i₂ : Fin k, i₁ < i₂ → Φ i₁ 1 < Φ i₂ 1 := by
    intro i₁ i₂ hlt
    by_contra hge
    push Not at hge
    have h0 : Φ i₁ 0 < Φ i₂ 0 := by
      rw [hΦ_zero, hΦ_zero]
      linarith [crossOrder_strictMono N θ₁ t₁ hlt]
    let clamp : ℝ → unitInterval := fun x ↦ ⟨max 0 (min 1 x), by constructor <;> simp⟩
    have hcont : Continuous fun x : ℝ ↦ Φ i₁ (clamp x) - Φ i₂ (clamp x) := by fun_prop
    have hc0 : clamp 0 = 0 := by ext; simp [clamp]
    have hc1 : clamp 1 = 1 := by ext; simp [clamp]
    have hend₀ : Φ i₁ (clamp 0) - Φ i₂ (clamp 0) ≤ 0 := by rw [hc0]; linarith
    have hend₁ : 0 ≤ Φ i₁ (clamp 1) - Φ i₂ (clamp 1) := by rw [hc1]; linarith
    obtain ⟨x, _, hx_eq⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn
      ⟨hend₀, hend₁⟩
    dsimp only at hx_eq
    have heq_exp := congrArg Circle.exp (sub_eq_zero.mp hx_eq)
    rw [hΦ_exp i₁ (clamp x), hΦ_exp i₂ (clamp x)] at heq_exp
    exact hcurve_disj hlt.ne (clamp x) heq_exp
  have hΦ_one_span : ∀ i j : Fin k, Φ j 1 < Φ i 1 + 2 * Real.pi := by
    intro i j
    by_cases hij : i = j
    · subst hij; linarith [Real.pi_pos]
    · by_contra hge
      push Not at hge
      have hi_arg : -Real.pi < crossArg N θ₁ t₁ (ord₁ i) := Complex.neg_pi_lt_arg _
      have hj_arg : crossArg N θ₁ t₁ (ord₁ j) ≤ Real.pi := Complex.arg_le_pi _
      have h0 : Φ j 0 < Φ i 0 + 2 * Real.pi := by
        rw [hΦ_zero, hΦ_zero]; linarith
      let clamp : ℝ → unitInterval := fun x ↦ ⟨max 0 (min 1 x), by constructor <;> simp⟩
      have hcont : Continuous fun x : ℝ ↦ Φ j (clamp x) - (Φ i (clamp x) + 2 * Real.pi) := by
        fun_prop
      have hc0 : clamp 0 = 0 := by ext; simp [clamp]
      have hc1 : clamp 1 = 1 := by ext; simp [clamp]
      have hend₀ : Φ j (clamp 0) - (Φ i (clamp 0) + 2 * Real.pi) ≤ 0 := by rw [hc0]; linarith
      have hend₁ : 0 ≤ Φ j (clamp 1) - (Φ i (clamp 1) + 2 * Real.pi) := by rw [hc1]; linarith
      obtain ⟨x, _, hx_eq⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn
        ⟨hend₀, hend₁⟩
      dsimp only at hx_eq
      have heq_val : Φ j (clamp x) = Φ i (clamp x) + 2 * Real.pi := sub_eq_zero.mp hx_eq
      have heq_exp := congrArg Circle.exp heq_val
      have h2pi : Circle.exp (2 * Real.pi) = 1 := by ext; simp
      rw [Circle.exp_add, h2pi, mul_one, hΦ_exp i (clamp x), hΦ_exp j (clamp x)] at heq_exp
      exact hcurve_disj hij (clamp x) heq_exp.symm
  let ψ : Fin k → ℝ := fun i ↦ Φ i 1 - θ₂
  have hexp_ψ : ∀ j : Fin k,
      Circle.exp (ψ (σ j)) = Circle.exp (-θ₂) * crossPt N t₂ (ord₂ j) := by
    intro j
    have hlin : ψ (σ j) = -θ₂ + Φ (σ j) 1 := by dsimp [ψ]; ring
    have heq_ord : eqvCross (ord₁ (σ j)) = ord₂ j := by simp [σ]
    rw [hlin, Circle.exp_add, hΦ_exp (σ j) 1, hcurve_one (σ j), heq_ord]
  obtain ⟨r, hr⟩ := exists_finRotate_pow_of_lift_lt_two_pi ψ
    (fun i₁ i₂ hlt ↦ by dsimp [ψ]; linarith [hΦ_one_mono i₁ i₂ hlt])
    (fun i j ↦ by dsimp [ψ]; linarith [hΦ_one_span i j])
    σ
    (fun j₁ j₂ hlt ↦ by
      rw [hexp_ψ j₁, hexp_ψ j₂]
      exact crossOrder_strictMono N θ₂ t₂ (Fin.lt_def.mpr hlt))
  have hrot_pos : ∀ s : ℕ,
      IsPosConstructibleFrom
        ((sliceMatrix N srcs θ₁ t₁).submatrix id (finRotate k ^ s))
        (sliceMatrix N srcs θ₁ t₁) := by
    intro s
    induction s with
    | zero =>
        rw [pow_zero, Equiv.Perm.coe_one, Matrix.submatrix_id_id]
        exact IsPosConstructibleFrom.refl _
    | succ s ihs =>
        have hstep : (sliceMatrix N srcs θ₁ t₁).submatrix id (finRotate k ^ (s + 1)) =
            colShiftLeft ((sliceMatrix N srcs θ₁ t₁).submatrix id (finRotate k ^ s)) := by
          ext p q
          simp only [Matrix.submatrix_apply, id_eq, colShiftLeft_apply]
          rw [pow_succ]
          rfl
        rw [hstep]
        exact (isPosConstructibleFrom_colShiftLeft _).trans ihs
  have hmat_eq : (sliceMatrix N srcs θ₂ t₂).submatrix id (finCongr hk.symm) =
      (sliceMatrix N srcs θ₁ t₁).submatrix id (finRotate k ^ r) := by
    ext p j
    simp only [Matrix.submatrix_apply, id_eq, sliceMatrix, Matrix.of_apply]
    change sliceCol N srcs (ord₂ j).1 p = sliceCol N srcs (ord₁ ((finRotate k ^ r) j)).1 p
    rw [← hr, hord₂_eq j]
  have hbase := hrot_pos r
  rw [← hmat_eq] at hbase
  exact (isPosConstructibleFrom_submatrix_finCongr (sliceMatrix N srcs θ₂ t₂) hk.symm).trans
    hbase

/-- Shift a strictly increasing angle reference `θ₀` so that all angles of `pt : Fin L → Circle`
lie strictly inside `(-π, π)` with separation `2δ` while preserving their strict order. -/
theorem exists_branch_free_shift {L : ℕ} (hL : 0 < L) (pt : Fin L → Circle) (θ₀ : ℝ)
    (hmono : ∀ a₁ a₂ : Fin L, a₁ < a₂ →
      Complex.arg ((Circle.exp (-θ₀) * pt a₁ : Circle) : ℂ) <
        Complex.arg ((Circle.exp (-θ₀) * pt a₂ : Circle) : ℂ)) :
    ∃ (θ δ : ℝ), 0 < δ ∧
      (∀ a : Fin L,
        -Real.pi + δ < Complex.arg ((Circle.exp (-θ) * pt a : Circle) : ℂ) ∧
          Complex.arg ((Circle.exp (-θ) * pt a : Circle) : ℂ) < Real.pi - δ) ∧
      (∀ a₁ a₂ : Fin L, a₁ < a₂ →
        Complex.arg ((Circle.exp (-θ) * pt a₁ : Circle) : ℂ) + δ ≤
          Complex.arg ((Circle.exp (-θ) * pt a₂ : Circle) : ℂ) - δ) := by
  let zeroL : Fin L := ⟨0, hL⟩
  let lastL : Fin L := ⟨L - 1, by omega⟩
  let β : Fin L → ℝ := fun a ↦ Complex.arg ((Circle.exp (-θ₀) * pt a : Circle) : ℂ)
  have hβ0_gt : -Real.pi < β zeroL := Complex.neg_pi_lt_arg _
  have hβ_le : ∀ a : Fin L, β a ≤ Real.pi := fun _ ↦ Complex.arg_le_pi _
  have hβ_ge0 : ∀ a : Fin L, β zeroL ≤ β a := by
    intro a
    rcases eq_or_lt_of_le (Nat.zero_le a.val) with h0 | hpos
    · have ha : a = zeroL := Fin.ext h0.symm
      rw [ha]
    · exact (hmono zeroL a (Fin.lt_def.mpr hpos)).le
  have hβ_le_last : ∀ a : Fin L, β a ≤ β lastL := by
    intro a
    have hle : a ≤ lastL := Fin.le_def.mpr (by dsimp [lastL]; omega)
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact (hmono a lastL hlt).le
  let η : ℝ := (β zeroL + Real.pi) / 2
  have hη_pos : 0 < η := by dsimp [η]; linarith
  let θ : ℝ := θ₀ + η
  have harg_eq : ∀ a : Fin L,
      Complex.arg ((Circle.exp (-θ) * pt a : Circle) : ℂ) = β a - η := by
    intro a
    have hexp_β : Circle.exp (β a) = Circle.exp (-θ₀) * pt a := Circle.exp_arg _
    have hexp_sub : Circle.exp (β a - η) = Circle.exp (-θ) * pt a := by
      have hlin : β a - η = -η + β a := by ring
      have hθ : -θ = -η + (-θ₀) := by dsimp [θ]; ring
      rw [hlin, Circle.exp_add, hexp_β, hθ, Circle.exp_add, mul_assoc]
    rw [← hexp_sub]
    exact Circle.arg_exp
      (by have := hβ_ge0 a; dsimp [η]; linarith)
      (by have := hβ_le a; linarith)
  let bnd : ℝ := min ((β zeroL - η) - (-Real.pi)) (Real.pi - (β lastL - η))
  have hbnd_pos : 0 < bnd := by
    dsimp [bnd]
    refine lt_min ?_ ?_
    · dsimp [η]; linarith
    · have := hβ_le lastL; linarith
  by_cases hL2 : 2 ≤ L
  · let gaps : Finset ℝ := Finset.univ.image fun j : Fin (L - 1) ↦
      β ⟨j.val + 1, by omega⟩ - β ⟨j.val, by omega⟩
    have hgaps_ne : gaps.Nonempty := by
      refine ⟨_, Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩
    let minGap : ℝ := gaps.min' hgaps_ne
    have hminGap_pos : 0 < minGap := by
      obtain ⟨j, _, hj_eq⟩ := Finset.mem_image.mp (Finset.min'_mem gaps hgaps_ne)
      dsimp only [minGap]
      rw [← hj_eq]
      have hlt : (⟨j.val, by omega⟩ : Fin L) < ⟨j.val + 1, by omega⟩ :=
        Fin.lt_def.mpr (Nat.lt_succ_self _)
      linarith [hmono _ _ hlt]
    let δ : ℝ := min bnd minGap / 3
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    refine ⟨θ, δ, hδ_pos, fun a ↦ ?_, fun a₁ a₂ hlt ↦ ?_⟩
    · rw [harg_eq a]
      have h1 : δ ≤ bnd / 3 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      have hb1 : bnd ≤ (β zeroL - η) - (-Real.pi) := min_le_left _ _
      have hb2 : bnd ≤ Real.pi - (β lastL - η) := min_le_right _ _
      exact ⟨by linarith [hβ_ge0 a], by linarith [hβ_le_last a]⟩
    · rw [harg_eq a₁, harg_eq a₂]
      have hsucc_le : (⟨a₁.val + 1, by have := a₂.isLt; omega⟩ : Fin L) ≤ a₂ :=
        Fin.le_def.mpr (Nat.succ_le_of_lt hlt)
      have hβ_succ : β ⟨a₁.val + 1, by have := a₂.isLt; omega⟩ ≤ β a₂ := by
        rcases eq_or_lt_of_le hsucc_le with heq | hlt'
        · rw [heq]
        · exact (hmono _ _ hlt').le
      have hmem_gap : β ⟨a₁.val + 1, by have := a₂.isLt; omega⟩ - β a₁ ∈ gaps := by
        refine Finset.mem_image.mpr ⟨⟨a₁.val, by have := a₂.isLt; omega⟩, Finset.mem_univ _, ?_⟩
        rfl
      have hgap_le : minGap ≤ β ⟨a₁.val + 1, by have := a₂.isLt; omega⟩ - β a₁ :=
        Finset.min'_le gaps _ hmem_gap
      have hδ_gap : δ ≤ minGap / 3 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      linarith
  · refine ⟨θ, bnd / 3, by linarith, fun a ↦ ?_, fun a₁ a₂ hlt ↦ ?_⟩
    · rw [harg_eq a]
      have hb1 : bnd ≤ (β zeroL - η) - (-Real.pi) := min_le_left _ _
      have hb2 : bnd ≤ Real.pi - (β lastL - η) := min_le_right _ _
      exact ⟨by linarith [hβ_ge0 a], by linarith [hβ_le_last a]⟩
    · omega

/-- Sort an injective tuple `pt : Fin L → Circle` (`0 < L`) into a branch-cut-free strictly
increasing order on `(-π + δ, π - δ)` with pairwise separation `2δ`. -/
theorem exists_branch_free_order {L : ℕ} (hL : 0 < L) (pt : Fin L → Circle)
    (hinj : Function.Injective pt) :
    ∃ (σ : Equiv.Perm (Fin L)) (θ δ : ℝ), 0 < δ ∧
      (∀ a : Fin L,
        -Real.pi + δ < Complex.arg ((Circle.exp (-θ) * pt (σ a) : Circle) : ℂ) ∧
          Complex.arg ((Circle.exp (-θ) * pt (σ a) : Circle) : ℂ) < Real.pi - δ) ∧
      (∀ a₁ a₂ : Fin L, a₁ < a₂ →
        Complex.arg ((Circle.exp (-θ) * pt (σ a₁) : Circle) : ℂ) + δ ≤
          Complex.arg ((Circle.exp (-θ) * pt (σ a₂) : Circle) : ℂ) - δ) := by
  let f : Fin L → ℝ := fun a ↦ Complex.arg ((Circle.exp (-0) * pt a : Circle) : ℂ)
  have hf_inj : Function.Injective f := by
    intro a₁ a₂ heq
    have hexp := congrArg Circle.exp heq
    change Circle.exp (Complex.arg ((Circle.exp (-0) * pt a₁ : Circle) : ℂ)) =
      Circle.exp (Complex.arg ((Circle.exp (-0) * pt a₂ : Circle) : ℂ)) at hexp
    rw [Circle.exp_arg, Circle.exp_arg] at hexp
    exact hinj (mul_left_cancel hexp)
  let σ : Equiv.Perm (Fin L) := Tuple.sort f
  have hmono : ∀ a₁ a₂ : Fin L, a₁ < a₂ → f (σ a₁) < f (σ a₂) :=
    fun a₁ a₂ hlt ↦ (Tuple.monotone_sort f).strictMono_of_injective
      (hf_inj.comp σ.injective) hlt
  obtain ⟨θ, δ, hδ, hbnd, hsep⟩ := exists_branch_free_shift hL (pt ∘ σ) 0 hmono
  exact ⟨σ, θ, δ, hδ, hbnd, hsep⟩

/-- Contiguous-block decomposition of `sliceMatrix N srcs θ t`: when crossing edges `CrossE N t`
are partitioned into groups `grp : CrossE N t → Fin L` lying inside strictly separated angular
intervals `(α a - δ, α a + δ)`, `sliceMatrix N srcs θ t` equals `ofColList` of the concatenated
per-group sorted column lists. -/
theorem sliceMatrix_eq_blocks_of_clusters {m L : ℕ} (N : CylindricalNetwork)
    (srcs : Fin m ↪ N.V) (θ t : ℝ) (α : Fin L → ℝ) (δ : ℝ)
    (hsep : ∀ a₁ a₂ : Fin L, a₁ < a₂ → α a₁ + δ ≤ α a₂ - δ)
    (grp : CrossE N t → Fin L)
    (hclus : ∀ e : CrossE N t,
      α (grp e) - δ < crossArg N θ t e ∧ crossArg N θ t e < α (grp e) + δ) :
    let block (a : Fin L) : List (Fin m → ℝ) :=
      let S_a := { e : CrossE N t // grp e = a }
      let e_a := (Fintype.equivFin S_a).symm
      let ord_a := (Tuple.sort (fun j ↦ crossArg N θ t (e_a j).1)).trans e_a
      List.ofFn fun j : Fin (Fintype.card S_a) ↦ sliceCol N srcs (ord_a j).1.1
    ∃ hlen : (concatBlocks (List.ofFn block)).length = Fintype.card (CrossE N t),
      sliceMatrix N srcs θ t =
        (ofColList (concatBlocks (List.ofFn block))).submatrix id (finCongr hlen.symm) := by
  intro block
  let ordE : ∀ a : Fin L, Fin (Fintype.card { e : CrossE N t // grp e = a }) ≃
      { e : CrossE N t // grp e = a } := fun a ↦
    let e_a := (Fintype.equivFin { e : CrossE N t // grp e = a }).symm
    (Tuple.sort (fun j ↦ crossArg N θ t (e_a j).1)).trans e_a
  have hordE_mono : ∀ (a : Fin L),
      StrictMono (fun j ↦ crossArg N θ t (ordE a j).1) := by
    intro a
    let e_a := (Fintype.equivFin { e : CrossE N t // grp e = a }).symm
    let g := fun j ↦ crossArg N θ t (e_a j).1
    have hm : Monotone (g ∘ Tuple.sort g) := Tuple.monotone_sort g
    have hi : Function.Injective (g ∘ Tuple.sort g) :=
      ((crossArg_injective N θ t).comp (Subtype.val_injective.comp e_a.injective)).comp
        (Tuple.sort g).injective
    exact fun j₁ j₂ hlt ↦ hm.strictMono_of_injective hi hlt
  let rawBlocks : List (List (CrossE N t)) :=
    List.ofFn fun a : Fin L ↦ List.ofFn fun j ↦ (ordE a j).1
  have hmap_blocks : concatBlocks (List.ofFn block) =
      (concatBlocks rawBlocks).map (fun e ↦ sliceCol N srcs e.1) := by
    have haux : ∀ (bs : List (List (CrossE N t))),
        concatBlocks (bs.map (fun b ↦ b.map (fun e ↦ sliceCol N srcs e.1))) =
          (concatBlocks bs).map (fun e ↦ sliceCol N srcs e.1) := by
      intro bs
      induction bs with
      | nil => rfl
      | cons b tl ih => simp [ih]
    have h1 : List.ofFn block =
        rawBlocks.map (fun b ↦ b.map (fun e ↦ sliceCol N srcs e.1)) := by
      apply List.ext_getElem
      · simp [rawBlocks]
      · intro q hq₁ hq₂
        simp only [List.getElem_ofFn, rawBlocks, block, ordE, Function.comp_apply, List.map_ofFn]
        rfl
    rw [h1, haux]
  let E_list : List (CrossE N t) := concatBlocks rawBlocks
  have hmem_raw : ∀ (bs : List (List (CrossE N t))) (x : CrossE N t),
      x ∈ concatBlocks bs ↔ ∃ b ∈ bs, x ∈ b := by
    intro bs x
    induction bs with
    | nil => simp
    | cons b tl ih => simp [ih]
  have hE_strict : ∀ i j : ℕ, (hi : i < E_list.length) → (hj : j < E_list.length) →
      i < j → crossArg N θ t E_list[i] < crossArg N θ t E_list[j] := by
    have hraw_len : rawBlocks.length = L := List.length_ofFn
    have hpair : ∀ i j : ℕ, (hi : i < L) → (hj : j < L) → i < j →
        ∀ x ∈ rawBlocks[i]'(by rw [hraw_len]; exact hi),
        ∀ y ∈ rawBlocks[j]'(by rw [hraw_len]; exact hj),
          crossArg N θ t x < crossArg N θ t y := by
      intro i j hi hj hij x hx y hy
      simp only [rawBlocks, List.getElem_ofFn, List.mem_ofFn] at hx hy
      obtain ⟨jx, rfl⟩ := hx
      obtain ⟨jy, rfl⟩ := hy
      have hgx : grp (ordE ⟨i, hi⟩ jx).1 = ⟨i, hi⟩ := (ordE ⟨i, hi⟩ jx).2
      have hgy : grp (ordE ⟨j, hj⟩ jy).1 = ⟨j, hj⟩ := (ordE ⟨j, hj⟩ jy).2
      have hcx := hclus (ordE ⟨i, hi⟩ jx).1
      have hcy := hclus (ordE ⟨j, hj⟩ jy).1
      rw [hgx] at hcx
      rw [hgy] at hcy
      have hsep_ij := hsep ⟨i, hi⟩ ⟨j, hj⟩ (Fin.lt_def.mpr hij)
      linarith
    have hnd_each : ∀ b ∈ rawBlocks, b.Nodup := by
      intro b hb
      obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hb
      rw [List.nodup_ofFn]
      exact Subtype.val_injective.comp (ordE a).injective
    have hmono_each : ∀ b ∈ rawBlocks, ∀ x ∈ b, ∀ y ∈ b,
        b.idxOf x < b.idxOf y → crossArg N θ t x < crossArg N θ t y := by
      intro b hb x hx y hy hidx
      obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hb
      obtain ⟨jx, rfl⟩ := List.mem_ofFn.mp hx
      obtain ⟨jy, rfl⟩ := List.mem_ofFn.mp hy
      have hnd_a : (List.ofFn fun j ↦ (ordE a j).1).Nodup :=
        List.nodup_ofFn.mpr (Subtype.val_injective.comp (ordE a).injective)
      have hx_idx : (List.ofFn fun j ↦ (ordE a j).1).idxOf
          ((List.ofFn fun j ↦ (ordE a j).1)[jx.val]'(by simp)) = jx.val :=
        List.Nodup.idxOf_getElem hnd_a jx.val (by simp)
      have hy_idx : (List.ofFn fun j ↦ (ordE a j).1).idxOf
          ((List.ofFn fun j ↦ (ordE a j).1)[jy.val]'(by simp)) = jy.val :=
        List.Nodup.idxOf_getElem hnd_a jy.val (by simp)
      simp only [List.getElem_ofFn] at hx_idx hy_idx
      rw [hx_idx, hy_idx] at hidx
      exact hordE_mono a (Fin.lt_def.mpr hidx)
    -- Direct index proof without needing rawBlocks.Nodup (empty blocks can repeat!):
    have hidx_blocks : ∀ (bs : List (List (CrossE N t))),
        (∀ k : ℕ, (hk : k < bs.length) → ∀ x ∈ bs[k], ∀ y ∈ bs[k],
          bs[k].idxOf x < bs[k].idxOf y → crossArg N θ t x < crossArg N θ t y) →
        (∀ k : ℕ, (hk : k < bs.length) → bs[k].Nodup) →
        (∀ i j : ℕ, (hi : i < bs.length) → (hj : j < bs.length) → i < j →
          ∀ x ∈ bs[i], ∀ y ∈ bs[j], crossArg N θ t x < crossArg N θ t y) →
        ∀ i j : ℕ, (hi : i < (concatBlocks bs).length) → (hj : j < (concatBlocks bs).length) →
          i < j → crossArg N θ t (concatBlocks bs)[i] < crossArg N θ t (concatBlocks bs)[j] := by
      intro bs
      induction bs with
      | nil => intro _ _ _ i _ hi; simp at hi
      | cons b tl ih_bs =>
          intro hm_each hnd_k hbet i j hi hj hij
          simp only [concatBlocks_cons, List.length_append] at hi hj
          simp only [concatBlocks_cons]
          have hb_nd : b.Nodup := hnd_k 0 (by simp)
          by_cases hi_b : i < b.length
          · rw [List.getElem_append_left hi_b]
            by_cases hj_b : j < b.length
            · rw [List.getElem_append_left hj_b]
              have hidx_i := List.Nodup.idxOf_getElem hb_nd i hi_b
              have hidx_j := List.Nodup.idxOf_getElem hb_nd j hj_b
              exact hm_each 0 (by simp) b[i] (List.getElem_mem hi_b) b[j]
                (List.getElem_mem hj_b)
                (by change b.idxOf b[i] < b.idxOf b[j]; rw [hidx_i, hidx_j]; exact hij)
            · have hj_tl : j - b.length < (concatBlocks tl).length := by omega
              rw [List.getElem_append_right (by omega)]
              obtain ⟨b', hb'_mem, hy_mem⟩ :=
                (hmem_raw tl (concatBlocks tl)[j - b.length]).mp (List.getElem_mem hj_tl)
              obtain ⟨k, hk_lt, rfl⟩ := List.getElem_of_mem hb'_mem
              exact hbet 0 (k + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hk_lt)
                (Nat.zero_lt_succ _) b[i] (List.getElem_mem hi_b) _ hy_mem
          · have hi_tl : i - b.length < (concatBlocks tl).length := by omega
            have hj_tl : j - b.length < (concatBlocks tl).length := by omega
            rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            exact ih_bs
              (fun k hk ↦ hm_each (k + 1) (Nat.succ_lt_succ hk))
              (fun k hk ↦ hnd_k (k + 1) (Nat.succ_lt_succ hk))
              (fun i' j' hi' hj' hij' ↦
                hbet (i' + 1) (j' + 1) (Nat.succ_lt_succ hi') (Nat.succ_lt_succ hj')
                  (Nat.succ_lt_succ hij'))
              (i - b.length) (j - b.length) hi_tl hj_tl (by omega)
    exact hidx_blocks rawBlocks
      (fun k hk ↦ hmono_each rawBlocks[k] (List.getElem_mem hk))
      (fun k hk ↦ hnd_each rawBlocks[k] (List.getElem_mem hk))
      (fun i j hi hj hij ↦
        hpair i j (by simpa [rawBlocks] using hi) (by simpa [rawBlocks] using hj) hij)
  have hE_inj : Function.Injective (fun j : Fin E_list.length ↦ E_list[j.val]) := by
    intro j₁ j₂ heq
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · exact absurd (congrArg (crossArg N θ t) heq) (hE_strict j₁.val j₂.val j₁.isLt j₂.isLt hlt).ne
    · rfl
    · exact absurd (congrArg (crossArg N θ t) heq)
        (hE_strict j₂.val j₁.val j₂.isLt j₁.isLt hgt).ne'
  have hE_surj : Function.Surjective (fun j : Fin E_list.length ↦ E_list[j.val]) := by
    intro e
    have hmem_e : e ∈ E_list := by
      dsimp [E_list]
      rw [hmem_raw]
      refine ⟨rawBlocks[(grp e).val]'(by simp [rawBlocks]), List.getElem_mem _, ?_⟩
      simp only [rawBlocks, List.getElem_ofFn, List.mem_ofFn]
      exact ⟨(ordE (grp e)).symm ⟨e, rfl⟩,
        congrArg Subtype.val ((ordE (grp e)).apply_symm_apply ⟨e, rfl⟩)⟩
    obtain ⟨idx, hidx_lt, hget⟩ := List.getElem_of_mem hmem_e
    exact ⟨⟨idx, hidx_lt⟩, hget⟩
  let eqvE : Fin E_list.length ≃ CrossE N t :=
    Equiv.ofBijective (fun j : Fin E_list.length ↦ E_list[j.val]) ⟨hE_inj, hE_surj⟩
  have hlen_E : E_list.length = Fintype.card (CrossE N t) := by
    simpa using Fintype.card_congr eqvE
  have hlen_full : (concatBlocks (List.ofFn block)).length = Fintype.card (CrossE N t) := by
    rw [hmap_blocks, List.length_map]; exact hlen_E
  refine ⟨hlen_full, ?_⟩
  let π : Equiv.Perm (Fin (Fintype.card (CrossE N t))) :=
    ((finCongr hlen_E.symm).trans eqvE).trans (crossOrder N θ t).symm
  have hπ_mono : StrictMono π := by
    intro j₁ j₂ hlt
    have harg_lt : crossArg N θ t (eqvE (finCongr hlen_E.symm j₁)) <
        crossArg N θ t (eqvE (finCongr hlen_E.symm j₂)) :=
      hE_strict j₁.val j₂.val (by omega) (by omega) hlt
    have heq1 : crossOrder N θ t (π j₁) = eqvE (finCongr hlen_E.symm j₁) := by simp [π]
    have heq2 : crossOrder N θ t (π j₂) = eqvE (finCongr hlen_E.symm j₂) := by simp [π]
    rw [← heq1, ← heq2] at harg_lt
    exact (crossOrder_strictMono N θ t).lt_iff_lt.mp harg_lt
  have hπ_id : ∀ j : Fin (Fintype.card (CrossE N t)), π j = j :=
    strictMono_perm_eq_id π hπ_mono
  ext r j
  simp only [sliceMatrix, Matrix.of_apply, Matrix.submatrix_apply, id_eq, finCongr_apply,
    Fin.val_cast, ofColList_def]
  have hj_ord : crossOrder N θ t j = E_list[j.val]'(by omega) := by
    have h1 := congrArg (crossOrder N θ t) (hπ_id j)
    simp only [π, Equiv.trans_apply, Equiv.apply_symm_apply, eqvE, finCongr_apply] at h1
    exact h1.symm
  have hget_map : (concatBlocks (List.ofFn block))[j.val]'(by omega) =
      sliceCol N srcs (E_list[j.val]'(by omega)).1 := by
    simp [hmap_blocks, E_list]
  change sliceCol N srcs (crossOrder N θ t j).1 r =
    ((concatBlocks (List.ofFn block))[j.val]'(by omega)) r
  rw [hj_ord, hget_map]

end AxialSlices

end Papers.arxiv_2503_19275
