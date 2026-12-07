module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Iannotti, Gianluca Esposito,
   Lorenzo Campos Venuti, Alioscia Hamma, "Entanglement and Stabilizer entropies of random
   bipartite pure quantum states", arXiv:2501.19261 (v4), https://arxiv.org/abs/2501.19261v4, DOI:
   https://doi.org/10.22331/q-2025-07-21-1797. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_19261.PauliTwirl

/-!
# $S_8$ Conjugacy-Class Pauli Sums for Appendix D

This module formalizes the cycle-product trace formula for `permOp`, the $S_8$ orbit–subset
reduction over $\binom{8}{4} = 70$ subsets, qubit factorization of Pauli-pair traces, all 22 $S_8$
conjugacy-class partial sums `s8ClassPauliSum` of Appendix D, and the total
$S_8$ Pauli-pair sum `sum_trace_permOp_mul_pauliQ_pair`.

## Main declarations

- `Papers.arxiv_2501_19261.s8ClassPauliSum`, `Papers.arxiv_2501_19261.s8ClassPauliSum_def`,
  `Papers.arxiv_2501_19261.s8ClassPauliSum_table`:
  all 22 Appendix D $S_8$ conjugacy-class partial sums of
  $\mathrm{Tr}(T_\sigma (P^{\otimes 4} \otimes P'^{\otimes 4}))$.
- `Papers.arxiv_2501_19261.sum_trace_permOp_mul_pauliQ_pair`:
  total $S_8$ sum $16 d^3 (d+1)(d+2)(d+4)(d^2 + 15d + 68)$.

## Source correspondence

- `IEVH_quantum_ACCEPTED.tex` (`arXiv:2501.19261v4`):
  - Appendix D (lines 1432–1620): cycle-trace formula, 22 $S_8$ partial sums,
    and total $S_8$ sum.

## Formalization Notes

None in this module (the missing $1/d^2$ factor in Eq. (1620) is addressed in `HaarMoments.lean`).
-/

public section

open scoped Matrix Kronecker BigOperators

namespace Papers.arxiv_2501_19261

/-! ### Part 1: Cycle-Product Trace Formula for `permOp` -/

private lemma sum_prod_cycleList_eq_trace {m : Type*} [Fintype m] [DecidableEq m] :
    ∀ (k : ℕ) (M : Matrix m m ℂ) (rest : List (Matrix m m ℂ)) (hlen : rest.length = k),
      (∑ w : Fin (k + 1) → m,
        ∏ j : Fin (k + 1),
          ((M :: rest)[j.1]'(by simpa [hlen] using j.2))
            (w ⟨(j.1 + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) (w j)) =
        ((M :: rest).reverse.prod).trace
  | 0, M, [], _ => by
    simp only [Nat.zero_add, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.prod_cons, List.prod_nil, mul_one, Matrix.trace, Matrix.diag_apply]
    exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) m) _ (fun x ↦ M x x) (fun _ ↦ by simp)
  | 0, _, _ :: _, h => by simp at h
  | k + 1, M, N :: tail, hlen => by
    have htail : tail.length = k := by simpa using hlen
    let e : m × (Fin (k + 1) → m) ≃ (Fin (k + 2) → m) :=
      { toFun := fun p i ↦
          if i.1 = 1 then p.1
          else if _ : i.1 = 0 then p.2 0 else p.2 ⟨i.1 - 1, by omega⟩
        invFun := fun w ↦ (w 1, fun j ↦ if j.1 = 0 then w 0 else w ⟨j.1 + 1, by omega⟩)
        left_inv := fun ⟨y, w'⟩ ↦ Prod.ext rfl (funext fun j ↦ by
          dsimp
          by_cases hj : j.1 = 0
          · have hj0 : j = 0 := Fin.ext hj
            simp [hj0]
          · simp [hj])
        right_inv := fun w ↦ funext fun i ↦ by
          dsimp
          by_cases hi1 : i.1 = 1
          · have hi : i = ⟨1, by omega⟩ := Fin.ext hi1
            simp only [hi1, ↓reduceIte]
            exact congrArg w hi.symm
          · by_cases hi0 : i.1 = 0
            · have hi : i = 0 := Fin.ext hi0
              simp [hi]
            · have heq : (⟨i.1 - 1 + 1, by omega⟩ : Fin (k + 2)) = i := Fin.ext (by simp; omega)
              have hne0 : i.1 - 1 ≠ 0 := by omega
              simp [hi1, hi0, hne0, heq] }
    have hrew := Fintype.sum_equiv e.symm
      (fun w : Fin (k + 2) → m ↦ ∏ j : Fin (k + 2),
        ((M :: N :: tail)[j.1]'(by simp [htail]; omega))
          (w ⟨(j.1 + 1) % (k + 2), Nat.mod_lt _ (Nat.succ_pos _)⟩) (w j))
      (fun p : m × (Fin (k + 1) → m) ↦
        (N (p.2 ⟨1 % (k + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) p.1 * M p.1 (p.2 0)) *
          ∏ r : Fin k,
            (tail[r.1]'(by omega))
              (p.2 ⟨(r.1 + 2) % (k + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)
              (p.2 ⟨r.1 + 1, by omega⟩))
      (fun w ↦ by
        have hget0 : ∀ h, ((M :: N :: tail)[(0 : Fin (k + 2)).1]'h) = M := fun _ ↦ rfl
        have hget1 : ∀ h, ((M :: N :: tail)[(Fin.succ (0 : Fin (k + 1))).1]'h) = N := fun _ ↦ rfl
        have hgetr : ∀ (r : Fin k) h,
            ((M :: N :: tail)[r.succ.succ.1]'h) = tail[r.1]'(by omega) := fun _ _ ↦ rfl
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ, hget0, hget1]
        simp_rw [hgetr]
        have h0 : w ⟨((0 : Fin (k + 2)).1 + 1) % (k + 2), Nat.mod_lt _ (Nat.succ_pos _)⟩ =
            w 1 := rfl
        have h1 : w ⟨((Fin.succ (0 : Fin (k + 1))).1 + 1) % (k + 2),
            Nat.mod_lt _ (Nat.succ_pos _)⟩ =
            (e.symm w).2 ⟨1 % (k + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ := by
          dsimp [e, Equiv.coe_fn_symm_mk]
          cases k with
          | zero => rfl
          | succ k' =>
            have hmod1 : 1 % (k' + 2) = 1 := Nat.mod_eq_of_lt (by omega)
            have hne0 : (⟨1 % (k' + 2), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (k' + 2)).1 ≠ 0 := by
              simp [hmod1]
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne0]
            exact congrArg w (Fin.ext (by
              change ((Fin.succ (0 : Fin (k' + 2))).1 + 1) % (k' + 3) =
                (⟨1 % (k' + 2), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (k' + 2)).1 + 1
              simp [hmod1, Nat.mod_eq_of_lt (by omega : 2 < k' + 3)]))
        have hr : ∀ r : Fin k,
            (tail[r.1]'(by omega))
              (w ⟨(r.succ.succ.1 + 1) % (k + 2), Nat.mod_lt _ (Nat.succ_pos _)⟩)
              (w r.succ.succ) =
            (tail[r.1]'(by omega))
              ((e.symm w).2 ⟨(r.1 + 2) % (k + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)
              ((e.symm w).2 ⟨r.1 + 1, by omega⟩) := fun r ↦ by
          dsimp [e, Equiv.coe_fn_symm_mk]
          refine congrArg (fun a ↦ (tail[r.1]'(by omega)) a (w r.succ.succ)) ?_
          by_cases hlast : r.1 + 1 = k
          · have hm1 : (r.succ.succ.1 + 1) % (k + 2) = 0 := by
              rw [show r.succ.succ.1 + 1 = k + 2 by simp; omega, Nat.mod_self]
            have hm2 : (r.1 + 2) % (k + 1) = 0 := by
              rw [show r.1 + 2 = k + 1 by omega, Nat.mod_self]
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hm2 h]
            exact congrArg w (Fin.ext (by change (r.succ.succ.1 + 1) % (k + 2) = 0; rw [hm1]))
          · have hm1 : (r.succ.succ.1 + 1) % (k + 2) = r.1 + 3 := by
              have : r.succ.succ.1 + 1 = r.1 + 3 := by simp
              rw [this, Nat.mod_eq_of_lt (by omega)]
            have hm2 : (r.1 + 2) % (k + 1) = r.1 + 2 := Nat.mod_eq_of_lt (by omega)
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by rw [hm2]; omega)]
            exact congrArg w (Fin.ext (by
              change (r.succ.succ.1 + 1) % (k + 2) = (r.1 + 2) % (k + 1) + 1
              rw [hm1, hm2]))
        have h1' : w (Fin.succ 0) = w 1 := rfl
        have hr' : (∏ r : Fin k,
            (tail[r.1]'(by omega))
              (w ⟨(r.succ.succ.1 + 1) % (k + 2), Nat.mod_lt _ (Nat.succ_pos _)⟩)
              (w r.succ.succ)) =
            ∏ r : Fin k, (tail[r.1]'(by omega))
              ((e.symm w).2 ⟨(r.1 + 2) % (k + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)
              ((e.symm w).2 ⟨r.1 + 1, by omega⟩) :=
          Finset.prod_congr rfl fun r _ ↦ hr r
        rw [h0, h1, h1', hr']
        dsimp [e, Equiv.coe_fn_symm_mk]
        ring)
    rw [hrew, Fintype.sum_prod_type, Finset.sum_comm]
    have hcol : ∑ w' : Fin (k + 1) → m, ∑ y : m,
        (N (w' ⟨1 % (k + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) y * M y (w' 0)) *
          ∏ r : Fin k,
            (tail[r.1]'(by omega))
              (w' ⟨(r.1 + 2) % (k + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)
              (w' ⟨r.1 + 1, by omega⟩) =
        ∑ w' : Fin (k + 1) → m,
          ∏ j : Fin (k + 1),
            (((N * M) :: tail)[j.1]'(by simp [htail]; omega))
              (w' ⟨(j.1 + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) (w' j) := by
      refine Finset.sum_congr rfl fun w' _ ↦ ?_
      rw [← Finset.sum_mul]
      have hmul :
          ∑ y : m, N (w' ⟨1 % (k + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) y * M y (w' 0) =
            (N * M) (w' ⟨1 % (k + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) (w' 0) :=
        (Matrix.mul_apply).symm
      rw [hmul, Fin.prod_univ_succ]; rfl
    rw [hcol, sum_prod_cycleList_eq_trace k (N * M) tail htail]
    congr 1
    simp [List.reverse_cons, List.prod_append]

private lemma formPerm_cycles_apply_mem {α : Type*} [DecidableEq α] :
    ∀ (cs : List (List α)), cs.flatten.Nodup →
      (∀ c ∈ cs, ∀ x ∈ c, (cs.map List.formPerm).prod x = c.formPerm x) ∧
        (∀ x, x ∉ cs.flatten → (cs.map List.formPerm).prod x = x)
  | [], _ => ⟨fun _ hc ↦ by simp at hc, fun _ _ ↦ rfl⟩
  | c :: cs, hnd => by
    rw [List.flatten_cons, List.nodup_append] at hnd
    have ih := formPerm_cycles_apply_mem cs hnd.2.1
    refine ⟨fun c' hc' x hx ↦ ?_, fun x hx ↦ ?_⟩
    · simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
      rcases List.mem_cons.mp hc' with rfl | hc's
      · rw [ih.2 x (fun h ↦ hnd.2.2 x hx x h rfl)]
      · have hmem : x ∈ cs.flatten := List.mem_flatten.mpr ⟨c', hc's, hx⟩
        rw [ih.1 c' hc's x hx]
        have hc'nd : c'.Nodup := (List.nodup_flatten.mp hnd.2.1).1 c' hc's
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
        have hlt : (i + 1) % c'.length < c'.length := Nat.mod_lt _ (by omega)
        have him : c'[(i + 1) % c'.length]'hlt ∈ cs.flatten :=
          List.mem_flatten.mpr ⟨c', hc's, List.getElem_mem hlt⟩
        rw [List.formPerm_apply_getElem c' hc'nd i hi]
        exact List.formPerm_apply_of_notMem fun h ↦ hnd.2.2 _ h _ him rfl
    · simp only [List.flatten_cons, List.mem_append, not_or] at hx
      simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ih.2 x hx.2,
        List.formPerm_apply_of_notMem hx.1]

private lemma formPerm_cycles_cycleType {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (cs : List (List α)), cs.flatten.Nodup → (∀ c ∈ cs, c ≠ []) →
      (cs.map List.formPerm).prod.cycleType = ↑((cs.map List.length).filter (2 ≤ ·)) ∧
        ((cs.map List.formPerm).prod).support ⊆ cs.flatten.toFinset
  | [], _, _ => ⟨by simp, by simp⟩
  | c :: cs, hnd, hne => by
    rw [List.flatten_cons, List.nodup_append] at hnd
    have hcne : c ≠ [] := hne c (by simp)
    have ih := formPerm_cycles_cycleType cs hnd.2.1 fun c' hc' ↦ hne c' (by simp [hc'])
    have hsupp_c : c.formPerm.support ⊆ c.toFinset := fun x hx ↦ by
      rw [Equiv.Perm.mem_support] at hx
      by_contra hnot; exact hx (List.formPerm_apply_of_notMem (by simpa using hnot))
    have hdisj : c.formPerm.Disjoint (cs.map List.formPerm).prod := by
      rw [Equiv.Perm.disjoint_iff_disjoint_support, Finset.disjoint_left]
      intro x hx1 hx2
      exact hnd.2.2 x (List.mem_toFinset.mp (hsupp_c hx1)) x (List.mem_toFinset.mp (ih.2 hx2)) rfl
    have hct_c : c.formPerm.cycleType =
        if 2 ≤ c.length then ({c.length} : Multiset ℕ) else 0 := by
      by_cases h2 : 2 ≤ c.length
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
        have hcyc : c.formPerm.IsCycle := List.isCycle_formPerm hnd.1 h2
        have hsp : c.formPerm.support = c.toFinset :=
          List.support_formPerm_of_nodup c hnd.1 fun a ha ↦ by rw [ha] at h2; simp at h2
        rw [hcyc.cycleType, hsp, List.toFinset_card_of_nodup hnd.1]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2]
        cases c with
        | nil => exact absurd rfl hcne
        | cons a t =>
          have ht : t = [] := by cases t <;> simp at h2; rfl
          subst ht; simp [List.formPerm_singleton]
    refine ⟨?_, ?_⟩
    · simp only [List.map_cons, List.prod_cons, hdisj.cycleType_mul, ih.1, hct_c]
      by_cases h2 : 2 ≤ c.length <;> simp [h2]
    · intro x hx
      have hx' := Equiv.Perm.support_mul_le c.formPerm (cs.map List.formPerm).prod hx
      simp only [List.flatten_cons, List.toFinset_append, Finset.mem_union]
      rcases Finset.mem_union.mp hx' with hx1 | hx2
      · exact Or.inl (hsupp_c hx1)
      · exact Or.inr (ih.2 hx2)

private lemma formPerm_cycles_partition_parts {k : ℕ} (cs : List (List (Fin k)))
    (hnd : cs.flatten.Nodup) (hne : ∀ c ∈ cs, c ≠ []) (hlen : cs.flatten.length = k) :
    (cs.map List.formPerm).prod.partition.parts = ↑(cs.map List.length) := by
  have hsum : (cs.map List.length).sum = k := by simpa [List.length_flatten] using hlen
  have hpos : ∀ l ∈ cs.map List.length, 0 < l := by
    intro l hl; rcases List.mem_map.mp hl with ⟨c, hc, rfl⟩
    exact List.length_pos_of_ne_nil (hne c hc)
  let μ := partitionOfList k (cs.map List.length) hpos hsum
  rw [← partitionOfList_parts k (cs.map List.length) hpos hsum, partition_parts_eq_iff_cycleType_eq,
    (formPerm_cycles_cycleType cs hnd hne).1, partitionOfList_parts, Multiset.filter_coe]

private lemma formPerm_mem_of_mem {α : Type*} [DecidableEq α] {c : List α}
    (hnd : c.Nodup) {x : α} (hx : x ∈ c) : c.formPerm x ∈ c := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  rw [List.formPerm_apply_getElem c hnd i hi]
  exact List.getElem_mem _

private lemma sigma_mem_flatten_of_mem {α : Type*} [DecidableEq α] {σ : Equiv.Perm α}
    {cs : List (List α)} (hnd : cs.flatten.Nodup)
    (hσ : ∀ c ∈ cs, ∀ x ∈ c, σ x = c.formPerm x)
    {x : α} (hx : x ∈ cs.flatten.toFinset) : σ x ∈ cs.flatten.toFinset := by
  rcases List.mem_flatten.mp (List.mem_toFinset.mp hx) with ⟨c, hc, hxc⟩
  have hcnd : c.Nodup := (List.nodup_flatten.mp hnd).1 c hc
  rw [hσ c hc x hxc]
  exact List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨c, hc, formPerm_mem_of_mem hcnd hxc⟩)

private lemma trace_single_cycle {m α : Type*} [Fintype m] [DecidableEq m] [DecidableEq α]
    (A : α → Matrix m m ℂ) :
    ∀ (c : List α) (hnd : c.Nodup) (_hne : c ≠ []),
      (∑ v : c.toFinset → m,
        ∏ x : c.toFinset, A x.1
          (v ⟨c.formPerm x.1, List.mem_toFinset.mpr
            (formPerm_mem_of_mem hnd (List.mem_toFinset.mp x.2))⟩) (v x)) =
        ((c.map A).reverse.prod).trace
  | [], _, hne => absurd rfl hne
  | a :: t, hnd, _ => by
    let e : Fin (t.length + 1) ≃ (a :: t).toFinset :=
      Equiv.ofBijective
        (fun j ↦ ⟨(a :: t)[j.1], List.mem_toFinset.mpr (List.getElem_mem _)⟩)
        (by
          rw [Fintype.bijective_iff_injective_and_card]
          refine ⟨fun j₁ j₂ hj ↦ Fin.ext ?_, ?_⟩
          · exact (List.Nodup.getElem_inj_iff hnd).mp (congrArg Subtype.val hj)
          · rw [Fintype.card_fin, Fintype.card_coe, List.toFinset_card_of_nodup hnd]; rfl)
    have he := Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl m))
      (fun w : Fin (t.length + 1) → m ↦ ∏ j : Fin (t.length + 1),
        ((A a :: t.map A)[j.1]'(by simpa using j.2)) (w ⟨(j.1 + 1) % (t.length + 1),
          Nat.mod_lt _ (Nat.succ_pos _)⟩) (w j))
      (fun v : (a :: t).toFinset → m ↦ ∏ x : (a :: t).toFinset,
        A x.1 (v ⟨(a :: t).formPerm x.1, List.mem_toFinset.mpr
          (formPerm_mem_of_mem hnd (List.mem_toFinset.mp x.2))⟩) (v x))
      (fun w ↦ Fintype.prod_equiv e
        (fun j ↦ ((A a :: t.map A)[j.1]'(by simpa using j.2))
          (w ⟨(j.1 + 1) % (t.length + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) (w j))
        (fun x ↦ A x.1
          ((Equiv.arrowCongr e (Equiv.refl m)) w ⟨(a :: t).formPerm x.1,
            List.mem_toFinset.mpr (formPerm_mem_of_mem hnd (List.mem_toFinset.mp x.2))⟩)
          ((Equiv.arrowCongr e (Equiv.refl m)) w x))
        (fun j ↦ by
          have hstep : e ⟨(j.1 + 1) % (t.length + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ =
              ⟨(a :: t).formPerm (e j).1, List.mem_toFinset.mpr
                (formPerm_mem_of_mem hnd (List.mem_toFinset.mp (e j).2))⟩ := by
            apply Subtype.ext
            exact (List.formPerm_apply_getElem (a :: t) hnd j.1 j.2).symm
          have hA : ((A a :: t.map A)[j.1]'(by simpa using j.2)) = A (e j).1 := by
            rcases j with ⟨_ | r, hr⟩
            · simp [e]
            · simp [e, List.getElem_map]
          rw [hA, ← hstep]
          simp only [Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply,
            Equiv.symm_apply_apply]))
    rw [← he]
    exact sum_prod_cycleList_eq_trace t.length (A a) (t.map A) (List.length_map A)

private lemma trace_permOp_formPerm_cycles_aux {m α : Type*} [Fintype m] [DecidableEq m]
    [DecidableEq α] (A : α → Matrix m m ℂ) (σ : Equiv.Perm α) :
    ∀ (cs : List (List α)) (hnd : cs.flatten.Nodup), (∀ c ∈ cs, c ≠ []) →
      ∀ (hσ : ∀ c ∈ cs, ∀ x ∈ c, σ x = c.formPerm x),
      (∑ v : cs.flatten.toFinset → m,
        ∏ x : cs.flatten.toFinset,
          A x.1 (v ⟨σ x.1, sigma_mem_flatten_of_mem hnd hσ x.2⟩) (v x)) =
        (cs.map fun c ↦ ((c.map A).reverse.prod).trace).prod
  | [], _, _, _ => by
    simp only [List.map_nil, List.prod_nil]
    have hsub : Subsingleton (([].flatten.toFinset : Finset α) → m) :=
      ⟨fun f g ↦ funext fun x ↦ absurd x.2 (by simp)⟩
    rw [Fintype.sum_subsingleton _ (fun x ↦ absurd x.2 (by simp))]
    exact Finset.prod_eq_one fun x _ ↦ absurd x.2 (by simp)
  | c :: rest, hnd, hne, hσ => by
    have hnd' := hnd
    rw [List.flatten_cons, List.nodup_append] at hnd'
    have hc_nd : c.Nodup := hnd'.1
    have hrest_nd : rest.flatten.Nodup := hnd'.2.1
    have hrest_ne : ∀ c' ∈ rest, c' ≠ [] := fun c' hc' ↦ hne c' (by simp [hc'])
    have hrest_σ : ∀ c' ∈ rest, ∀ x ∈ c', σ x = c'.formPerm x :=
      fun c' hc' ↦ hσ c' (by simp [hc'])
    have hdisj : Disjoint c.toFinset rest.flatten.toFinset := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2; exact hnd'.2.2 x (List.mem_toFinset.mp hx1) x (List.mem_toFinset.mp hx2) rfl
    have hunion : (c :: rest).flatten.toFinset = c.toFinset ∪ rest.flatten.toFinset := by
      simp [List.flatten_cons, List.toFinset_append]
    let e : (c.toFinset → m) × (rest.flatten.toFinset → m) ≃ ((c :: rest).flatten.toFinset → m) :=
      { toFun := fun p x ↦
          if hx : x.1 ∈ c.toFinset then p.1 ⟨x.1, hx⟩
          else p.2 ⟨x.1, (Finset.mem_union.mp (hunion ▸ x.2)).resolve_left hx⟩
        invFun := fun v ↦
          (fun x ↦ v ⟨x.1, hunion.symm ▸ Finset.mem_union_left _ x.2⟩,
           fun x ↦ v ⟨x.1, hunion.symm ▸ Finset.mem_union_right _ x.2⟩)
        left_inv := fun ⟨p₁, p₂⟩ ↦ Prod.ext
          (funext fun x ↦ by
            dsimp; split_ifs with h
            · rfl
            · exact absurd x.2 h)
          (funext fun x ↦ by
            dsimp; split_ifs with h
            · exact absurd h (Finset.disjoint_right.mp hdisj x.2)
            · rfl)
        right_inv := fun v ↦ funext fun x ↦ by
          dsimp; by_cases hx : x.1 ∈ c.toFinset <;> simp [hx] }
    have hsum :
        (∑ v : (c :: rest).flatten.toFinset → m,
          ∏ x : (c :: rest).flatten.toFinset,
            A x.1 (v ⟨σ x.1, sigma_mem_flatten_of_mem hnd hσ x.2⟩) (v x)) =
        ∑ p : (c.toFinset → m) × (rest.flatten.toFinset → m),
          (∏ x : c.toFinset, A x.1 (p.1 ⟨c.formPerm x.1,
            List.mem_toFinset.mpr (formPerm_mem_of_mem hc_nd (List.mem_toFinset.mp x.2))⟩)
            (p.1 x)) *
          (∏ x : rest.flatten.toFinset, A x.1
            (p.2 ⟨σ x.1, sigma_mem_flatten_of_mem hrest_nd hrest_σ x.2⟩) (p.2 x)) := by
      refine Fintype.sum_equiv e.symm _ _ fun v ↦ ?_
      let d : c.toFinset ⊕ rest.flatten.toFinset ≃ (c :: rest).flatten.toFinset :=
        { toFun := Sum.elim
            (fun x ↦ ⟨x.1, hunion.symm ▸ Finset.mem_union_left _ x.2⟩)
            (fun x ↦ ⟨x.1, hunion.symm ▸ Finset.mem_union_right _ x.2⟩)
          invFun := fun x ↦
            if hx : x.1 ∈ c.toFinset then Sum.inl ⟨x.1, hx⟩
            else Sum.inr ⟨x.1, (Finset.mem_union.mp (hunion ▸ x.2)).resolve_left hx⟩
          left_inv := fun y ↦ by
            rcases y with x | x
            · simp only [Sum.elim_inl]; simp [x.2]
            · simp only [Sum.elim_inr]; simp [Finset.disjoint_right.mp hdisj x.2]
          right_inv := fun x ↦ by dsimp; split_ifs <;> rfl }
      rw [← Fintype.prod_equiv d
        (fun y ↦ A (d y).1 (v ⟨σ (d y).1, sigma_mem_flatten_of_mem hnd hσ (d y).2⟩) (v (d y)))
        (fun x ↦ A x.1 (v ⟨σ x.1, sigma_mem_flatten_of_mem hnd hσ x.2⟩) (v x)) (fun _ ↦ rfl),
        Fintype.prod_sum_type]
      dsimp only [d, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, e, Equiv.coe_fn_symm_mk]
      congr 1
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      have hsub :
          (⟨σ x.1, sigma_mem_flatten_of_mem hnd hσ
            (hunion.symm ▸ Finset.mem_union_left _ x.2)⟩ : (c :: rest).flatten.toFinset) =
          ⟨c.formPerm x.1, hunion.symm ▸ Finset.mem_union_left _
            (List.mem_toFinset.mpr (formPerm_mem_of_mem hc_nd (List.mem_toFinset.mp x.2)))⟩ :=
        Subtype.ext (hσ c (by simp) x.1 (List.mem_toFinset.mp x.2))
      rw [hsub]
    rw [hsum, Fintype.sum_prod_type]
    have hmul := (Finset.sum_mul_sum Finset.univ Finset.univ
      (fun p₁ : c.toFinset → m ↦ ∏ x : c.toFinset, A x.1 (p₁ ⟨c.formPerm x.1,
        List.mem_toFinset.mpr (formPerm_mem_of_mem hc_nd (List.mem_toFinset.mp x.2))⟩) (p₁ x))
      (fun p₂ : rest.flatten.toFinset → m ↦ ∏ x : rest.flatten.toFinset, A x.1
        (p₂ ⟨σ x.1, sigma_mem_flatten_of_mem hrest_nd hrest_σ x.2⟩) (p₂ x))).symm
    rw [hmul, trace_single_cycle A c hc_nd (hne c (by simp)),
      trace_permOp_formPerm_cycles_aux A σ rest hrest_nd hrest_ne hrest_σ]
    simp

private lemma trace_permOp_formPerm_cycles {m : Type*} [Fintype m] [DecidableEq m]
    {k : ℕ} (cs : List (List (Fin k))) (hnd : cs.flatten.Nodup)
    (hne : ∀ c ∈ cs, c ≠ []) (hcov : ∀ i : Fin k, i ∈ cs.flatten)
    (A : Fin k → Matrix m m ℂ) :
    (permOp m (cs.map List.formPerm).prod * Matrix.piKronecker A).trace =
      (cs.map fun c ↦ ((c.map A).reverse.prod).trace).prod := by
  rw [trace_permOp_mul_piKronecker]
  let σ := (cs.map List.formPerm).prod
  have hσ := (formPerm_cycles_apply_mem cs hnd).1
  let e : Fin k ≃ cs.flatten.toFinset :=
    { toFun := fun i ↦ ⟨i, List.mem_toFinset.mpr (hcov i)⟩
      invFun := fun x ↦ x.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have he := Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl m))
    (fun v : Fin k → m ↦ ∏ i : Fin k, A i (v (σ i)) (v i))
    (fun v : cs.flatten.toFinset → m ↦ ∏ x : cs.flatten.toFinset,
      A x.1 (v ⟨σ x.1, sigma_mem_flatten_of_mem hnd hσ x.2⟩) (v x))
    (fun v ↦ Fintype.prod_equiv e (fun i ↦ A i (v (σ i)) (v i)) (fun x ↦ A x.1
      ((Equiv.arrowCongr e (Equiv.refl m)) v ⟨σ x.1, sigma_mem_flatten_of_mem hnd hσ x.2⟩)
      ((Equiv.arrowCongr e (Equiv.refl m)) v x)) (fun i ↦ by
        simp only [Equiv.arrowCongr_apply]; rfl))
  rw [he]
  exact trace_permOp_formPerm_cycles_aux A σ cs hnd hne hσ

/-! ### Part 2: Orbit–Subset Reduction in $S_8$ -/

private lemma s8_orbit_subset_sum (l : List ℕ) (σ₀ : Equiv.Perm (Fin 8))
    (hσ₀ : σ₀.partition.parts = ↑l) (T : Equiv.Perm (Fin 8) → Finset (Fin 8) → ℂ)
    (hconj : ∀ g σ S, T (g * σ * g⁻¹) S = T σ (S.map g⁻¹.toEmbedding)) :
    let S₀ : Finset (Fin 8) := Finset.univ.filter fun i : Fin 8 ↦ i.1 < 4
    let C := Finset.univ.filter fun τ : Equiv.Perm (Fin 8) ↦ τ.partition.parts = ↑l
    let P4 := (Finset.univ : Finset (Fin 8)).powersetCard 4
    70 * ∑ τ ∈ C, T τ S₀ = (C.card : ℂ) * ∑ S ∈ P4, T σ₀ S := by
  intro S₀ C P4
  have hS₀_card : S₀.card = 4 := by decide
  have hP4_card : P4.card = 70 := by
    rw [Finset.card_powersetCard, Finset.card_fin]; decide
  have hsum_eq : ∑ g : Equiv.Perm (Fin 8), T (g * σ₀ * g⁻¹) S₀ =
      ∑ g : Equiv.Perm (Fin 8), T σ₀ (S₀.map g.toEmbedding) := by
    simp_rw [hconj]
    exact Finset.sum_bij (fun g _ ↦ g⁻¹) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ inv_inj.mp h) (fun g _ ↦ ⟨g⁻¹, Finset.mem_univ _, inv_inv g⟩)
      (fun _ _ ↦ rfl)
  let φ : Equiv.Perm (Fin 8) → Equiv.Perm (Fin 8) := fun g ↦ g * σ₀ * g⁻¹
  let z := (Finset.univ.filter fun g : Equiv.Perm (Fin 8) ↦ φ g = σ₀).card
  have hφ_mem : ∀ g ∈ Finset.univ, φ g ∈ C := fun g _ ↦ by
    dsimp only [C]
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← hσ₀]
    exact congrArg Nat.Partition.parts (Equiv.Perm.partition_eq_of_isConj.mp
      (isConj_iff.mpr ⟨g, rfl⟩)).symm
  have hφ_fiber : ∀ τ ∈ C,
      (Finset.univ.filter fun g : Equiv.Perm (Fin 8) ↦ φ g = τ).card = z := by
    intro τ hτ
    have hτp : σ₀.partition.parts = τ.partition.parts := by
      rw [hσ₀, (Finset.mem_filter.mp hτ).2]
    have hc : IsConj σ₀ τ := Equiv.Perm.isConj_iff_cycleType_eq.mpr (by
      rw [← Equiv.Perm.filter_parts_partition_eq_cycleType,
        ← Equiv.Perm.filter_parts_partition_eq_cycleType, hτp])
    rcases isConj_iff.mp hc with ⟨g₀, rfl⟩
    refine Finset.card_bij (fun g _ ↦ g₀⁻¹ * g) (fun g hg ↦ ?_) (fun _ _ _ _ h ↦ by
      simpa using congrArg (g₀ * ·) h) (fun h hh ↦ ⟨g₀ * h, ?_, by simp⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, φ] at hg ⊢
      calc (g₀⁻¹ * g) * σ₀ * (g₀⁻¹ * g)⁻¹ = g₀⁻¹ * (g * σ₀ * g⁻¹) * g₀ := by group
        _ = g₀⁻¹ * (g₀ * σ₀ * g₀⁻¹) * g₀ := by rw [hg]
        _ = σ₀ := by group
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, φ] at hh ⊢
      calc (g₀ * h) * σ₀ * (g₀ * h)⁻¹ = g₀ * (h * σ₀ * h⁻¹) * g₀⁻¹ := by group
        _ = g₀ * σ₀ * g₀⁻¹ := by rw [hh]
  have hz_card : C.card * z = 40320 := by
    have hs := Finset.sum_fiberwise_of_maps_to hφ_mem (fun _ : Equiv.Perm (Fin 8) ↦ (1 : ℕ))
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
      Fintype.card_perm, Fintype.card_fin] at hs
    have h40320 : Nat.factorial 8 = 40320 := by decide
    have hsum_z : (∑ τ ∈ C, (Finset.univ.filter fun g ↦ φ g = τ).card) = C.card * z := by
      calc ∑ τ ∈ C, (Finset.univ.filter fun g ↦ φ g = τ).card
          = ∑ _τ ∈ C, z := Finset.sum_congr rfl fun τ hτ ↦ hφ_fiber τ hτ
        _ = C.card * z := by rw [Finset.sum_const, smul_eq_mul]
    omega
  have hLHS : ∑ g : Equiv.Perm (Fin 8), T (g * σ₀ * g⁻¹) S₀ = (z : ℂ) * ∑ τ ∈ C, T τ S₀ := by
    have hs := Finset.sum_fiberwise_of_maps_to hφ_mem (fun g ↦ T (φ g) S₀)
    rw [← hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ hτ ↦ ?_
    have hcon : ∑ g ∈ Finset.univ.filter (fun g ↦ φ g = τ), T (φ g) S₀ =
        ∑ _g ∈ Finset.univ.filter (fun g ↦ φ g = τ), T τ S₀ :=
      Finset.sum_congr rfl fun g hg ↦ by rw [(Finset.mem_filter.mp hg).2]
    rw [hcon, Finset.sum_const, hφ_fiber τ hτ, nsmul_eq_mul]
  let ψ : Equiv.Perm (Fin 8) → Finset (Fin 8) := fun g ↦ S₀.map g.toEmbedding
  let w := (Finset.univ.filter fun g : Equiv.Perm (Fin 8) ↦ ψ g = S₀).card
  have hψ_mem : ∀ g ∈ Finset.univ, ψ g ∈ P4 := fun g _ ↦ by
    rw [Finset.mem_powersetCard]; exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hS₀_card]⟩
  have hψ_fiber : ∀ S ∈ P4,
      (Finset.univ.filter fun g : Equiv.Perm (Fin 8) ↦ ψ g = S).card = w := by
    intro S hS
    have hScard : S.card = 4 := (Finset.mem_powersetCard.mp hS).2
    have e₁ : {x : Fin 8 // x ∈ S₀} ≃ {x : Fin 8 // x ∈ S} :=
      Fintype.equivOfCardEq (by simp [hS₀_card, hScard])
    have e₂ : {x : Fin 8 // x ∈ Finset.univ \ S₀} ≃ {x : Fin 8 // x ∈ Finset.univ \ S} :=
      Fintype.equivOfCardEq (by simp [Fintype.card_coe, hS₀_card, hScard])
    let h₀ : Equiv.Perm (Fin 8) :=
      Equiv.ofBijective
        (fun x ↦ if hx : x ∈ S₀ then (e₁ ⟨x, hx⟩).1
          else (e₂ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).1)
        (by
          rw [Fintype.bijective_iff_injective_and_card]
          refine ⟨fun x y hxy ↦ ?_, rfl⟩
          by_cases hx : x ∈ S₀ <;> by_cases hy : y ∈ S₀
          · simp only [hx, hy, ↓reduceDIte] at hxy
            exact congrArg Subtype.val (e₁.injective (Subtype.ext hxy))
          · simp only [hx, hy, ↓reduceDIte] at hxy
            exact False.elim ((Finset.mem_sdiff.mp (e₂ ⟨y, _⟩).2).2 (hxy ▸ (e₁ ⟨x, hx⟩).2))
          · simp only [hx, hy, ↓reduceDIte] at hxy
            exact False.elim ((Finset.mem_sdiff.mp (e₂ ⟨x, _⟩).2).2 (hxy.symm ▸ (e₁ ⟨y, hy⟩).2))
          · simp only [hx, hy, ↓reduceDIte] at hxy
            exact congrArg Subtype.val (e₂.injective (Subtype.ext hxy)))
    have hh₀ : ψ h₀ = S := by
      ext y; simp only [ψ, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨x, hx, rfl⟩; simp only [h₀, Equiv.ofBijective_apply, hx, ↓reduceDIte]
        exact (e₁ ⟨x, hx⟩).2
      · intro hy
        refine ⟨(e₁.symm ⟨y, hy⟩).1, (e₁.symm ⟨y, hy⟩).2, ?_⟩
        simp only [h₀, Equiv.ofBijective_apply, (e₁.symm ⟨y, hy⟩).2, ↓reduceDIte, Subtype.coe_eta,
          Equiv.apply_symm_apply]
    have hmul_eq : ∀ g f : Equiv.Perm (Fin 8), ψ (f * g) = (ψ g).map f.toEmbedding := fun g f ↦ by
      ext y; simp only [ψ, Finset.mem_map_equiv]; rfl
    refine Finset.card_bij (fun g _ ↦ h₀⁻¹ * g) (fun g hg ↦ ?_) (fun _ _ _ _ h ↦ by
      simpa using congrArg (h₀ * ·) h) (fun g' hg' ↦ ⟨h₀ * g', ?_, by simp⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      rw [hmul_eq, hg, ← hh₀, ← hmul_eq, inv_mul_cancel,
        show ψ 1 = S₀ by ext y; simp only [ψ, Finset.mem_map_equiv]; rfl]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg' ⊢
      rw [hmul_eq, hg']; exact hh₀
  have hw_card : w = 576 := by
    have hs := Finset.sum_fiberwise_of_maps_to hψ_mem (fun _ : Equiv.Perm (Fin 8) ↦ (1 : ℕ))
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
      Fintype.card_perm, Fintype.card_fin] at hs
    have hsumw : ∑ S ∈ P4, w = 70 * w := by rw [Finset.sum_const, hP4_card, smul_eq_mul]
    have hlhs : (∑ S ∈ P4, (Finset.univ.filter fun g ↦ ψ g = S).card) = 70 * w := by
      rw [← hsumw]; exact Finset.sum_congr rfl fun S hS ↦ hψ_fiber S hS
    have h40320 : Nat.factorial 8 = 40320 := by decide
    omega
  have hRHS : ∑ g : Equiv.Perm (Fin 8), T σ₀ (S₀.map g.toEmbedding) =
      (w : ℂ) * ∑ S ∈ P4, T σ₀ S := by
    have hs := Finset.sum_fiberwise_of_maps_to hψ_mem (fun g ↦ T σ₀ (ψ g))
    rw [← hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hcon : ∑ g ∈ Finset.univ.filter (fun g ↦ ψ g = S), T σ₀ (ψ g) =
        ∑ _g ∈ Finset.univ.filter (fun g ↦ ψ g = S), T σ₀ S :=
      Finset.sum_congr rfl fun g hg ↦ by rw [(Finset.mem_filter.mp hg).2]
    rw [hcon, Finset.sum_const, hψ_fiber S hS, nsmul_eq_mul]
  have hmain := hLHS.symm.trans (hsum_eq.trans hRHS)
  have hscaled := congrArg ((C.card : ℂ) * ·) hmain
  have hcz : (C.card : ℂ) * (z : ℂ) = 70 * 576 := by exact_mod_cast hz_card
  have hwC : (w : ℂ) = 576 := by exact_mod_cast hw_card
  rw [← mul_assoc, hcz, hwC] at hscaled
  have h576 : (576 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h576
  linear_combination hscaled

/-! ### Part 3: Qubit Factorization and 5-Orbit Pauli Word Evaluation -/

private lemma trace_permOp_piKronecker_pauliString {n k : ℕ} (σ : Equiv.Perm (Fin k))
    (f : Fin k → PauliLabel n) :
    (permOp (QubitIdx n) σ * Matrix.piKronecker (fun i ↦ pauliString (f i))).trace =
      ∏ q : Fin n, (permOp (Fin 2) σ *
        Matrix.piKronecker (fun i ↦ singlePauli (f i q))).trace := by
  simp_rw [trace_permOp_mul_piKronecker, pauliString_apply]
  let e : (Fin k → QubitIdx n) ≃ (Fin n → Fin k → Fin 2) := Equiv.piComm fun _ _ ↦ Fin 2
  rw [Fintype.sum_equiv e _ (fun w : Fin n → Fin k → Fin 2 ↦
    ∏ q : Fin n, ∏ i : Fin k, singlePauli (f i q) (w q (σ i)) (w q i)) (fun v ↦ by
    change (∏ i : Fin k, ∏ q : Fin n, singlePauli (f i q) (v (σ i) q) (v i q)) = _
    rw [Finset.prod_comm]; rfl)]
  exact (Fintype.prod_sum (fun q (u : Fin k → Fin 2) ↦
    ∏ i : Fin k, singlePauli (f i q) (u (σ i)) (u i))).symm

private lemma sum_pauli2_trace_permOp_subset {k : ℕ} (σ : Equiv.Perm (Fin k))
    (S : Finset (Fin k)) (n : ℕ) :
    (∑ P : PauliLabel n, ∑ P' : PauliLabel n,
      (permOp (QubitIdx n) σ *
        Matrix.piKronecker (fun i : Fin k ↦
          if i ∈ S then pauliString P else pauliString P')).trace) =
      (∑ a : Fin 4, ∑ b : Fin 4,
        (permOp (Fin 2) σ *
          Matrix.piKronecker (fun i : Fin k ↦
            if i ∈ S then singlePauli a else singlePauli b)).trace) ^ n := by
  have h1 (P P' : PauliLabel n) :
      (permOp (QubitIdx n) σ *
        Matrix.piKronecker (fun i : Fin k ↦
          if i ∈ S then pauliString P else pauliString P')).trace =
      ∏ q : Fin n, (permOp (Fin 2) σ *
        Matrix.piKronecker (fun i : Fin k ↦
          if i ∈ S then singlePauli (P q) else singlePauli (P' q))).trace := by
    have hfn : (fun i : Fin k ↦ if i ∈ S then pauliString P else pauliString P') =
        fun i ↦ pauliString (if i ∈ S then P else P') := by funext i; split_ifs <;> rfl
    rw [hfn, trace_permOp_piKronecker_pauliString]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    have hsub : (fun i : Fin k ↦ singlePauli ((if i ∈ S then P else P') q)) =
        fun i : Fin k ↦ if i ∈ S then singlePauli (P q) else singlePauli (P' q) :=
      funext fun i ↦ by by_cases hi : i ∈ S <;> simp [hi]
    rw [hsub]
  simp_rw [h1]
  have hsum (g : Fin 4 → Fin 4 → ℂ) :
      (∑ P : PauliLabel n, ∑ P' : PauliLabel n, ∏ q : Fin n, g (P q) (P' q)) =
        (∑ a : Fin 4, ∑ b : Fin 4, g a b) ^ n := by
    have h2 (P : PauliLabel n) :
        (∑ P' : PauliLabel n, ∏ q : Fin n, g (P q) (P' q)) =
          ∏ q : Fin n, ∑ b : Fin 4, g (P q) b := (Fintype.prod_sum fun q b ↦ g (P q) b).symm
    simp_rw [h2]
    rw [← Fintype.prod_sum (fun (_ : Fin n) a ↦ ∑ b : Fin 4, g a b),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  let g : Fin 4 → Fin 4 → ℂ := fun a b ↦
    (permOp (Fin 2) σ *
      Matrix.piKronecker (fun i : Fin k ↦
        if i ∈ S then singlePauli a else singlePauli b)).trace
  exact hsum g

private def pauliWordFold : List Bool → ℤ × Bool × Bool
  | [] => (1, false, false)
  | true :: t => let r := pauliWordFold t; (r.1, !r.2.1, r.2.2)
  | false :: t => let r := pauliWordFold t; (if r.2.1 then -r.1 else r.1, r.2.1, !r.2.2)

private lemma singlePauli_antiComm_of_ne {a b : Fin 4} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    singlePauli b * singlePauli a = -(singlePauli a * singlePauli b) := by
  have hidx : singlePauliMulIdx b a = singlePauliMulIdx a b := by
    fin_cases a <;> fin_cases b <;> first | contradiction | simp [singlePauliMulIdx_def]
  have hph : singlePauliMulPhase b a = -singlePauliMulPhase a b := by
    fin_cases a <;> fin_cases b <;> first | contradiction | simp [singlePauliMulPhase_def]
  rw [singlePauli_mul_eq, singlePauli_mul_eq, hidx, hph, neg_smul]

private lemma prod_map_bool_singlePauli (a b : Fin 4) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    ∀ w : List Bool,
      (w.map fun t ↦ cond t (singlePauli a) (singlePauli b)).prod =
        let r := pauliWordFold w
        (r.1 : ℂ) • ((if r.2.1 then singlePauli a else 1) *
          (if r.2.2 then singlePauli b else 1))
  | [] => by simp [pauliWordFold]
  | true :: t => by
    have ih := prod_map_bool_singlePauli a b ha hb hab t
    rw [List.map_cons, List.prod_cons, Bool.cond_true, ih]
    dsimp only [pauliWordFold]
    rcases pauliWordFold t with ⟨s, u, v⟩
    rw [Matrix.mul_smul, ← mul_assoc]
    cases u <;> simp [singlePauli_mul_self]
  | false :: t => by
    have ih := prod_map_bool_singlePauli a b ha hb hab t
    rw [List.map_cons, List.prod_cons, Bool.cond_false, ih]
    dsimp only [pauliWordFold]
    rcases pauliWordFold t with ⟨s, u, v⟩
    rw [Matrix.mul_smul, ← mul_assoc]
    cases u
    · cases v <;> simp [singlePauli_mul_self]
    · simp only [↓reduceIte]
      rw [singlePauli_antiComm_of_ne ha hb hab, neg_mul, smul_neg, ← neg_smul, ← Int.cast_neg]
      cases v <;> simp [mul_assoc, singlePauli_mul_self]

private def pauliWordTrace (k : Fin 5) (w : List Bool) : ℤ :=
  match k.1 with
  | 0 => 2
  | 1 => if w.count false % 2 = 0 then 2 else 0
  | 2 => if w.count true % 2 = 0 then 2 else 0
  | 3 => if w.length % 2 = 0 then 2 else 0
  | _ => let r := pauliWordFold w; if !r.2.1 && !r.2.2 then 2 * r.1 else 0

private lemma trace_prod_bool_singlePauli_eq (a b : Fin 4) (w : List Bool) :
    ((w.map fun t ↦ cond t (singlePauli a) (singlePauli b)).prod).trace =
      (pauliWordTrace (if a = 0 ∧ b = 0 then 0 else if a = 0 then 1 else
        if b = 0 then 2 else if a = b then 3 else 4) w : ℂ) := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · subst ha; subst hb
    simp [pauliWordTrace]
  · subst ha
    have hprod : (w.map fun t ↦ cond t (singlePauli 0) (singlePauli b)).prod =
        singlePauli b ^ w.count false := by
      induction w with
      | nil => simp
      | cons t ts ih =>
        rw [List.map_cons, List.prod_cons, ih]
        cases t <;> simp [pow_succ']
    rw [hprod, singlePauli_pow_trace, two_mul_deltaEven]
    simp only [true_and, hb, ite_true, ite_false, pauliWordTrace]
    have hdiv : Even (w.count false) ↔ w.count false % 2 = 0 := Nat.even_iff
    rcases Nat.even_or_odd (w.count false) with he | ho
    · have hmod : w.count false % 2 = 0 := hdiv.mp he
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hmod h, he.neg_one_pow]; norm_num
    · have hmod : w.count false % 2 ≠ 0 := by
        intro h; exact absurd (hdiv.mpr h) (Nat.not_even_iff_odd.mpr ho)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmod, ho.neg_one_pow]; norm_num
  · subst hb
    have hprod : (w.map fun t ↦ cond t (singlePauli a) (singlePauli 0)).prod =
        singlePauli a ^ w.count true := by
      induction w with
      | nil => simp
      | cons t ts ih =>
        rw [List.map_cons, List.prod_cons, ih]
        cases t <;> simp [pow_succ']
    rw [hprod, singlePauli_pow_trace, two_mul_deltaEven]
    simp only [ha, false_and, ite_false, ite_true, pauliWordTrace]
    have hdiv : Even (w.count true) ↔ w.count true % 2 = 0 := Nat.even_iff
    rcases Nat.even_or_odd (w.count true) with he | ho
    · have hmod : w.count true % 2 = 0 := hdiv.mp he
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hmod h, he.neg_one_pow]; norm_num
    · have hmod : w.count true % 2 ≠ 0 := by
        intro h; exact absurd (hdiv.mpr h) (Nat.not_even_iff_odd.mpr ho)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmod, ho.neg_one_pow]; norm_num
  · by_cases hab : a = b
    · subst hab
      have hprod : (w.map fun t ↦ cond t (singlePauli a) (singlePauli a)).prod =
          singlePauli a ^ w.length := by
        induction w with
        | nil => simp
        | cons t ts ih =>
          rw [List.map_cons, List.prod_cons, ih]
          cases t <;> simp [pow_succ']
      rw [hprod, singlePauli_pow_trace, two_mul_deltaEven]
      simp only [ha, false_and, ite_false, ite_true, pauliWordTrace]
      have hdiv : Even w.length ↔ w.length % 2 = 0 := Nat.even_iff
      rcases Nat.even_or_odd w.length with he | ho
      · have hmod : w.length % 2 = 0 := hdiv.mp he
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hmod h, he.neg_one_pow]; norm_num
      · have hmod : w.length % 2 ≠ 0 := by
          intro h; exact absurd (hdiv.mpr h) (Nat.not_even_iff_odd.mpr ho)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmod, ho.neg_one_pow]; norm_num
    · rw [prod_map_bool_singlePauli a b ha hb hab w, Matrix.trace_smul, smul_eq_mul]
      simp only [ha, hb, hab, false_and, ite_false, pauliWordTrace]
      rcases pauliWordFold w with ⟨s, u, v⟩
      cases u <;> cases v <;>
        simp [Matrix.trace_one, singlePauli_trace, ha, hb, singlePauli_trace_mul, hab]; ring

private def evalS8Subset (cycles : List (List (Fin 8))) (S : List (Fin 8)) : ℤ :=
  let wt : Fin 5 → ℤ := ![1, 3, 3, 3, 6]
  ((List.finRange 5).map fun k ↦ wt k * (cycles.map fun c ↦
    pauliWordTrace k (c.reverse.map (· ∈ S))).prod).sum

private lemma sum_pauli2_cycles_eq_evalS8Subset (cycles : List (List (Fin 8)))
    (hnd : cycles.flatten.Nodup) (hne : ∀ c ∈ cycles, c ≠ [])
    (hcov : ∀ i : Fin 8, i ∈ cycles.flatten) (S : List (Fin 8)) :
    (∑ a : Fin 4, ∑ b : Fin 4,
      (permOp (Fin 2) (cycles.map List.formPerm).prod *
        Matrix.piKronecker (fun i : Fin 8 ↦
          if i ∈ S.toFinset then singlePauli a else singlePauli b)).trace) =
      (evalS8Subset cycles S : ℂ) := by
  have htr (a b : Fin 4) :
      (permOp (Fin 2) (cycles.map List.formPerm).prod *
        Matrix.piKronecker (fun i : Fin 8 ↦
          if i ∈ S.toFinset then singlePauli a else singlePauli b)).trace =
      (cycles.map fun c ↦ pauliWordTrace
        (if a = 0 ∧ b = 0 then 0 else if a = 0 then 1 else
          if b = 0 then 2 else if a = b then 3 else 4)
        (c.reverse.map (· ∈ S))).prod := by
    rw [trace_permOp_formPerm_cycles cycles hnd hne hcov]
    have hmap : ∀ c ∈ cycles,
        ((c.map fun i ↦
          if i ∈ S.toFinset then singlePauli a else singlePauli b).reverse.prod).trace =
          (pauliWordTrace (if a = 0 ∧ b = 0 then 0 else if a = 0 then 1 else
            if b = 0 then 2 else if a = b then 3 else 4) (c.reverse.map (· ∈ S)) : ℂ) := by
      intro c _
      rw [← List.map_reverse, ← trace_prod_bool_singlePauli_eq a b, List.map_map]
      congr 2; refine List.map_congr_left fun i _ ↦ ?_
      by_cases hi : i ∈ S <;> simp [hi]
    have hl : (cycles.map fun c ↦
        ((c.map fun i ↦
          if i ∈ S.toFinset then singlePauli a else singlePauli b).reverse.prod).trace) =
        (cycles.map fun c ↦ (pauliWordTrace (if a = 0 ∧ b = 0 then 0 else if a = 0 then 1 else
          if b = 0 then 2 else if a = b then 3 else 4) (c.reverse.map (· ∈ S)) : ℂ)) :=
      List.map_congr_left hmap
    have hmap2 : (cycles.map fun c ↦ (pauliWordTrace (if a = 0 ∧ b = 0 then 0 else if a = 0 then 1
        else if b = 0 then 2 else if a = b then 3 else 4) (c.reverse.map (· ∈ S)) : ℂ)) =
        (cycles.map fun c ↦ pauliWordTrace (if a = 0 ∧ b = 0 then 0 else if a = 0 then 1
          else if b = 0 then 2 else if a = b then 3 else 4)
            (c.reverse.map (· ∈ S))).map Int.cast :=
      (List.map_map).symm
    rw [hl, hmap2, Int.cast_list_prod]
  simp_rw [htr]
  let cls (p : Fin 4 × Fin 4) : Fin 5 :=
    if p.1 = 0 ∧ p.2 = 0 then 0 else if p.1 = 0 then 1 else
      if p.2 = 0 then 2 else if p.1 = p.2 then 3 else 4
  rw [← Fintype.sum_prod_type']
  have hfib := Finset.sum_fiberwise (Finset.univ : Finset (Fin 4 × Fin 4)) cls
    (fun p ↦ ((cycles.map fun c ↦ pauliWordTrace (cls p) (c.reverse.map (· ∈ S))).prod : ℂ))
  rw [← hfib]
  have hc : ∀ k : Fin 5,
      (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦ cls p = k).card =
        (![1, 3, 3, 3, 6] : Fin 5 → ℕ) k := by
    intro k; fin_cases k <;> decide
  have hsumk : ∀ k : Fin 5,
      (∑ p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 ↦ cls p = k),
        ((cycles.map fun c ↦ pauliWordTrace (cls p) (c.reverse.map (· ∈ S))).prod : ℂ)) =
      ((![1, 3, 3, 3, 6] : Fin 5 → ℤ) k : ℂ) *
        ((cycles.map fun c ↦ pauliWordTrace k (c.reverse.map (· ∈ S))).prod : ℂ) := by
    intro k
    have hcon :
        ∑ p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 ↦ cls p = k),
          ((cycles.map fun c ↦ pauliWordTrace (cls p) (c.reverse.map (· ∈ S))).prod : ℂ) =
        ∑ _p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 ↦ cls p = k),
          ((cycles.map fun c ↦ pauliWordTrace k (c.reverse.map (· ∈ S))).prod : ℂ) :=
      Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
    rw [hcon, Finset.sum_const, hc k, nsmul_eq_mul]
    congr 1; fin_cases k <;> simp
  rw [Finset.sum_congr rfl fun k _ ↦ hsumk k, Fin.sum_univ_five]
  have hfr : List.finRange 5 = [0, 1, 2, 3, 4] := by decide
  simp only [evalS8Subset, hfr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, Int.cast_add, Int.cast_mul, Int.cast_list_prod]
  ring

/-! ### Part 4: All 22 Appendix D $S_8$ Class Sums -/

private def fin8Subsets4 : List (List (Fin 8)) :=
  (List.finRange 8).flatMap fun a ↦
    ((List.finRange 8).filter fun b ↦ a < b).flatMap fun b ↦
      ((List.finRange 8).filter fun c ↦ b < c).flatMap fun c ↦
        ((List.finRange 8).filter fun d ↦ c < d).map fun d ↦ [a, b, c, d]

private lemma fin8Subsets4_ok :
    (fin8Subsets4.map List.toFinset).Nodup ∧ fin8Subsets4.length = 70 ∧
      fin8Subsets4.all (fun s ↦ decide (s.toFinset.card = 4)) = true := by
  decide

private lemma powersetCard4_eq_fin8Subsets4 :
    (Finset.univ : Finset (Fin 8)).powersetCard 4 = (fin8Subsets4.map List.toFinset).toFinset := by
  symm
  refine Finset.eq_of_subset_of_card_le (fun S hS ↦ ?_) ?_
  · rcases List.mem_map.mp (List.mem_toFinset.mp hS) with ⟨s, hs, rfl⟩
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _,
      decide_eq_true_eq.mp (List.all_eq_true.mp fin8Subsets4_ok.2.2 s hs)⟩
  · rw [List.toFinset_card_of_nodup fin8Subsets4_ok.1, List.length_map, fin8Subsets4_ok.2.1,
      Finset.card_powersetCard, Finset.card_fin]
    decide

/-- All 22 $S_8$ conjugacy-class partial sums of $(P^{\otimes 4} \otimes P'^{\otimes 4})$:
$\sum_{\sigma \in \mathcal{C}_\lambda} \sum_{P, P' \in \mathbb{P}_n}
\mathrm{Tr}(T_\sigma (P^{\otimes 4} \otimes P'^{\otimes 4}))$. -/
@[nolint defsWithUnderscore]
noncomputable def s8ClassPauliSum (l : List ℕ) (n : ℕ) : ℂ :=
  ∑ σ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin 8) ↦ τ.partition.parts = ↑l),
    ∑ P : PauliLabel n, ∑ P' : PauliLabel n,
      (permOp (QubitIdx n) σ *
        Matrix.piKronecker (fun i : Fin 8 ↦
          if i.1 < 4 then pauliString P else pauliString P')).trace

/-- Definitional unfolding of `s8ClassPauliSum`. -/
lemma s8ClassPauliSum_def (l : List ℕ) (n : ℕ) :
    s8ClassPauliSum l n =
      ∑ σ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin 8) ↦ τ.partition.parts = ↑l),
        ∑ P : PauliLabel n, ∑ P' : PauliLabel n,
          (permOp (QubitIdx n) σ *
            Matrix.piKronecker (fun i : Fin 8 ↦
              if i.1 < 4 then pauliString P else pauliString P')).trace := by
  rfl

private def s8ClassSpecs : List (List (List (Fin 8)) × ℕ × List (ℕ × ℕ)) :=
  [ ([[0],[1],[2],[3],[4],[5],[6],[7]], 1, [(8, 1)]),
    ([[0,1],[2],[3],[4],[5],[6],[7]], 28, [(7, 28)]),
    ([[0,1,2],[3],[4],[5],[6],[7]], 112, [(6, 112)]),
    ([[0,1,2,3],[4],[5],[6],[7]], 420, [(5, 408), (7, 12)]),
    ([[0,1],[2,3],[4],[5],[6],[7]], 210, [(6, 204), (8, 6)]),
    ([[0,1,2,3,4],[5],[6],[7]], 1344, [(4, 1152), (6, 192)]),
    ([[0,1,2],[3,4],[5],[6],[7]], 1120, [(5, 1024), (7, 96)]),
    ([[0,1,2,3,4,5],[6],[7]], 3360, [(3, 1920), (5, 1440)]),
    ([[0,1,2,3],[4,5],[6],[7]], 2520, [(4, 2016), (6, 504)]),
    ([[0,1],[2,3],[4,5],[6],[7]], 420, [(5, 384), (7, 36)]),
    ([[0,1,2],[3,4,5],[6],[7]], 1120, [(4, 832), (6, 288)]),
    ([[0,1,2,3,4,5,6],[7]], 5760, [(4, 5760)]),
    ([[0,1,2],[3,4],[5,6],[7]], 1680, [(4, 1344), (6, 336)]),
    ([[0,1,2,3],[4,5,6],[7]], 3360, [(3, 1536), (5, 1824)]),
    ([[0,1,2,3,4],[5,6],[7]], 4032, [(3, 2304), (5, 1728)]),
    ([[0,1],[2,3],[4,5],[6,7]], 105, [(6, 96), (8, 9)]),
    ([[0,1,2,3],[4,5],[6,7]], 1260, [(5, 1080), (7, 180)]),
    ([[0,1,2],[3,4,5],[6,7]], 1120, [(3, 640), (5, 480)]),
    ([[0,1,2,3,4,5],[6,7]], 3360, [(4, 2496), (6, 864)]),
    ([[0,1,2,3,4],[5,6,7]], 2688, [(4, 2688)]),
    ([[0,1,2,3],[4,5,6,7]], 1260, [(4, 864), (6, 396)]),
    ([[0,1,2,3,4,5,6,7]], 5040, [(3, 2304), (5, 2736)]) ]

private def s8SpecValid (e : List (List (Fin 8)) × ℕ × List (ℕ × ℕ)) : Bool :=
  e.1.flatten.Nodup && decide (e.1.flatten.length = 8) &&
  e.1.all (fun c ↦ !c.isEmpty) &&
  (List.finRange 8).all (fun i ↦ i ∈ e.1.flatten) &&
  fin8Subsets4.all (fun S ↦
    (List.finRange 9).any fun k ↦ decide (evalS8Subset e.1 S = ((2 ^ k.1 : ℕ) : ℤ))) &&
  (List.finRange 9).all (fun k ↦
    decide (e.2.1 * (fin8Subsets4.filter fun S ↦
      decide (evalS8Subset e.1 S = ((2 ^ k.1 : ℕ) : ℤ))).length =
      70 * ((e.2.2.filter fun kd ↦ kd.1 == k.1).map Prod.snd).sum)) &&
  e.2.2.all (fun kd ↦ decide (kd.1 < 9))

private lemma s8ClassSpecs_ok : s8ClassSpecs.all s8SpecValid = true := by decide

private lemma sum_filter_fin9 (n : ℕ) : ∀ (L : List (ℕ × ℕ)), (∀ kd ∈ L, kd.1 < 9) →
    ∑ k : Fin 9, ((((L.filter fun kd ↦ kd.1 == k.1).map Prod.snd).sum : ℕ) : ℂ) *
        ((2 : ℂ) ^ n) ^ k.1 =
      (L.map fun kd ↦ (kd.2 : ℂ) * ((2 : ℂ) ^ n) ^ kd.1).sum
  | [], _ => by simp
  | a :: t, hlt => by
    have ih := sum_filter_fin9 n t fun x hx ↦ hlt x (by simp [hx])
    have ha : a.1 < 9 := hlt a (by simp)
    have hsum : ∑ k : Fin 9, (if a.1 = k.1 then (a.2 : ℂ) * ((2 : ℂ) ^ n) ^ k.1 else 0) =
        (a.2 : ℂ) * ((2 : ℂ) ^ n) ^ a.1 := by
      rw [Finset.sum_eq_single ⟨a.1, ha⟩]
      · simp
      · intro k _ hk; exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hk
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [List.map_cons, List.sum_cons, ← ih, ← hsum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [List.filter_cons]; by_cases hk : a.1 = k.1 <;> simp [hk, Nat.cast_add, add_mul]

private lemma s8ClassPauliSum_of_spec {e : List (List (Fin 8)) × ℕ × List (ℕ × ℕ)}
    (he : e ∈ s8ClassSpecs) (hsz : (e.1.map List.length, e.2.1) ∈ s8ClassTable) (n : ℕ) :
    s8ClassPauliSum (e.1.map List.length) n =
      (e.2.2.map fun kd ↦ (kd.2 : ℂ) * ((2 : ℂ) ^ n) ^ kd.1).sum := by
  have hv := List.all_eq_true.mp s8ClassSpecs_ok e he
  simp only [s8SpecValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true] at hv
  rcases hv with ⟨⟨⟨⟨⟨⟨hnd, hlen⟩, hne⟩, hcov⟩, hsubpow⟩, hcnt⟩, hklt⟩
  let σ₀ := (e.1.map List.formPerm).prod
  have hpart : σ₀.partition.parts = ↑(e.1.map List.length) :=
    formPerm_cycles_partition_parts e.1 hnd (fun c hc ↦ by simpa using hne c hc) hlen
  let T : Equiv.Perm (Fin 8) → Finset (Fin 8) → ℂ := fun σ S ↦
    ∑ P : PauliLabel n, ∑ P' : PauliLabel n,
      (permOp (QubitIdx n) σ *
        Matrix.piKronecker (fun i : Fin 8 ↦ if i ∈ S then pauliString P else pauliString P')).trace
  have hTconj : ∀ g σ S, T (g * σ * g⁻¹) S = T σ (S.map g⁻¹.toEmbedding) := by
    intro g σ S
    refine Finset.sum_congr rfl fun P _ ↦ Finset.sum_congr rfl fun P' _ ↦ ?_
    rw [trace_permOp_conj_mul_piKronecker]
    refine congrArg (fun f ↦ (permOp (QubitIdx n) σ * Matrix.piKronecker f).trace)
      (funext fun i ↦ ?_)
    have hiff : g i ∈ S ↔ i ∈ S.map g⁻¹.toEmbedding := by
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun h ↦ ⟨g i, h, by simp⟩, fun ⟨x, hx, hxi⟩ ↦ by subst hxi; simpa using hx⟩
    by_cases h : g i ∈ S
    · rw [ite_eq_left_iff.mpr fun hm ↦ absurd h hm,
        ite_eq_left_iff.mpr fun hm ↦ absurd (hiff.mp h) hm]
    · rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm h,
        ite_eq_right_iff.mpr fun hm ↦ absurd (hiff.mpr hm) h]
  have horb := s8_orbit_subset_sum (e.1.map List.length) σ₀ hpart T hTconj
  dsimp only at horb
  have hs8_lhs : s8ClassPauliSum (e.1.map List.length) n =
      ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin 8) ↦
        τ.partition.parts = ↑(e.1.map List.length)),
        T τ (Finset.univ.filter fun j : Fin 8 ↦ j.1 < 4) := by
    rw [s8ClassPauliSum_def]
    refine Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun P _ ↦
      Finset.sum_congr rfl fun P' _ ↦ ?_
    refine congrArg (fun f ↦ (permOp (QubitIdx n) τ * Matrix.piKronecker f).trace)
      (funext fun i ↦ ?_)
    by_cases hi : i.1 < 4 <;> simp [hi]
  rw [← hs8_lhs, card_filter_s8 hsz] at horb
  have hRHS_sub : (∑ S ∈ (Finset.univ : Finset (Fin 8)).powersetCard 4, T σ₀ S) =
      ∑ S ∈ fin8Subsets4.toFinset, ((evalS8Subset e.1 S : ℂ) ^ n) := by
    rw [powersetCard4_eq_fin8Subsets4, List.sum_toFinset _ fin8Subsets4_ok.1, List.map_map]
    symm
    rw [List.sum_toFinset _ (List.Nodup.of_map List.toFinset fin8Subsets4_ok.1)]
    refine congrArg List.sum (List.map_congr_left fun S _ ↦ ?_)
    dsimp only [Function.comp_def, T, σ₀]
    rw [sum_pauli2_trace_permOp_subset,
      sum_pauli2_cycles_eq_evalS8Subset e.1 hnd (fun c hc ↦ by simpa using hne c hc)
        (fun i ↦ hcov i (List.mem_finRange i)) S]
  have hfib : (∑ S ∈ fin8Subsets4.toFinset, ((evalS8Subset e.1 S : ℂ) ^ n)) =
      ∑ k : Fin 9, ((fin8Subsets4.filter fun S ↦
        decide (evalS8Subset e.1 S = ((2 ^ k.1 : ℕ) : ℤ))).length : ℂ) *
        ((2 : ℂ) ^ n) ^ k.1 := by
    let fk (S : List (Fin 8)) : Fin 9 :=
      if h : S ∈ fin8Subsets4 then (hsubpow S h).choose else 0
    have hfk_eq : ∀ S ∈ fin8Subsets4, evalS8Subset e.1 S = ((2 ^ (fk S).1 : ℕ) : ℤ) :=
      fun S hS ↦ by
        have hfk : fk S = (hsubpow S hS).choose := by
          dsimp [fk]; split_ifs; rfl
        rw [hfk]
        exact (hsubpow S hS).choose_spec.2
    have hnodup_s : fin8Subsets4.Nodup := List.Nodup.of_map List.toFinset fin8Subsets4_ok.1
    rw [← Finset.sum_fiberwise fin8Subsets4.toFinset fk
      (fun S ↦ ((evalS8Subset e.1 S : ℂ) ^ n))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcon : (∑ S ∈ fin8Subsets4.toFinset.filter (fun S ↦ fk S = k),
        ((evalS8Subset e.1 S : ℂ) ^ n)) =
        ∑ _S ∈ fin8Subsets4.toFinset.filter (fun S ↦ fk S = k), (((2 : ℂ) ^ n) ^ k.1) := by
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hSm := List.mem_toFinset.mp (Finset.mem_filter.mp hS).1
      have hSk := (Finset.mem_filter.mp hS).2
      rw [hfk_eq S hSm, hSk]
      push_cast; rw [← pow_mul, mul_comm (k : ℕ) n, pow_mul]
    have hflt : (fin8Subsets4.toFinset.filter fun S ↦ fk S = k) =
        (fin8Subsets4.filter fun S ↦
          decide (evalS8Subset e.1 S = ((2 ^ k.1 : ℕ) : ℤ))).toFinset := by
      ext S; simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨hS, rfl⟩; exact ⟨hS, hfk_eq S hS⟩
      · rintro ⟨hS, heq⟩; refine ⟨hS, Fin.ext ?_⟩
        have h1 := hfk_eq S hS; rw [heq] at h1
        have hpow : (2 : ℕ) ^ k.1 = 2 ^ (fk S).1 := by exact_mod_cast h1
        exact (Nat.pow_right_injective (by norm_num) hpow).symm
    rw [hcon, Finset.sum_const, hflt, List.toFinset_card_of_nodup (hnodup_s.filter _), nsmul_eq_mul]
  rw [hRHS_sub, hfib, Finset.mul_sum] at horb
  have horb2 : 70 * s8ClassPauliSum (e.1.map List.length) n =
      70 * ∑ k : Fin 9,
        ((((e.2.2.filter fun kd ↦ kd.1 == k.1).map Prod.snd).sum : ℕ) : ℂ) *
          ((2 : ℂ) ^ n) ^ k.1 := by
    rw [horb, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hck : (e.2.1 : ℂ) * ((fin8Subsets4.filter fun S ↦
        decide (evalS8Subset e.1 S = ((2 ^ k.1 : ℕ) : ℤ))).length : ℂ) =
        70 * ((((e.2.2.filter fun kd ↦ kd.1 == k.1).map Prod.snd).sum : ℕ) : ℂ) := by
      exact_mod_cast hcnt k (List.mem_finRange k)
    linear_combination ((2 : ℂ) ^ n) ^ k.1 * hck
  rw [mul_left_cancel₀ (by norm_num : (70 : ℂ) ≠ 0) horb2]
  exact sum_filter_fin9 n e.2.2 hklt

private lemma s8ClassSpecs_table_mem :
    ∀ j : Fin 22,
      ((s8ClassSpecs[j.1]).1.map List.length, (s8ClassSpecs[j.1]).2.1) ∈ s8ClassTable := by
  intro j
  rw [s8ClassTable_def]
  revert j
  decide

private lemma s8_row (j : Fin 22) (n : ℕ) :
    s8ClassPauliSum ((s8ClassSpecs[j.1]).1.map List.length) n =
      ((s8ClassSpecs[j.1]).2.2.map fun kd ↦ (kd.2 : ℂ) * ((2 : ℂ) ^ n) ^ kd.1).sum :=
  s8ClassPauliSum_of_spec (List.getElem_mem _) (s8ClassSpecs_table_mem j) n

/-- All 22 Appendix D (lines 1443–1614) $S_8$ conjugacy-class partial sums
for $\sum_{\sigma \in \mathcal{C}_\lambda} \sum_{P, P' \in \mathbb{P}_n}
\mathrm{Tr}(T_\sigma (P^{\otimes 4} \otimes P'^{\otimes 4}))$. -/
theorem s8ClassPauliSum_table (n : ℕ) :
    let d : ℂ := (2 : ℂ) ^ n
    s8ClassPauliSum [1, 1, 1, 1, 1, 1, 1, 1] n = d ^ 8 ∧
    s8ClassPauliSum [2, 1, 1, 1, 1, 1, 1] n = 28 * d ^ 7 ∧
    s8ClassPauliSum [3, 1, 1, 1, 1, 1] n = 112 * d ^ 6 ∧
    s8ClassPauliSum [4, 1, 1, 1, 1] n = 408 * d ^ 5 + 12 * d ^ 7 ∧
    s8ClassPauliSum [2, 2, 1, 1, 1, 1] n = 204 * d ^ 6 + 6 * d ^ 8 ∧
    s8ClassPauliSum [5, 1, 1, 1] n = 1152 * d ^ 4 + 192 * d ^ 6 ∧
    s8ClassPauliSum [3, 2, 1, 1, 1] n = 1024 * d ^ 5 + 96 * d ^ 7 ∧
    s8ClassPauliSum [6, 1, 1] n = 1920 * d ^ 3 + 1440 * d ^ 5 ∧
    s8ClassPauliSum [4, 2, 1, 1] n = 2016 * d ^ 4 + 504 * d ^ 6 ∧
    s8ClassPauliSum [2, 2, 2, 1, 1] n = 384 * d ^ 5 + 36 * d ^ 7 ∧
    s8ClassPauliSum [3, 3, 1, 1] n = 832 * d ^ 4 + 288 * d ^ 6 ∧
    s8ClassPauliSum [7, 1] n = 5760 * d ^ 4 ∧
    s8ClassPauliSum [3, 2, 2, 1] n = 336 * d ^ 6 + 1344 * d ^ 4 ∧
    s8ClassPauliSum [4, 3, 1] n = 1824 * d ^ 5 + 1536 * d ^ 3 ∧
    s8ClassPauliSum [5, 2, 1] n = 2304 * d ^ 3 + 1728 * d ^ 5 ∧
    s8ClassPauliSum [2, 2, 2, 2] n = 96 * d ^ 6 + 9 * d ^ 8 ∧
    s8ClassPauliSum [4, 2, 2] n = 180 * d ^ 7 + 1080 * d ^ 5 ∧
    s8ClassPauliSum [3, 3, 2] n = 640 * d ^ 3 + 480 * d ^ 5 ∧
    s8ClassPauliSum [6, 2] n = 2496 * d ^ 4 + 864 * d ^ 6 ∧
    s8ClassPauliSum [5, 3] n = 2688 * d ^ 4 ∧
    s8ClassPauliSum [4, 4] n = 864 * d ^ 4 + 396 * d ^ 6 ∧
    s8ClassPauliSum [8] n = 2304 * d ^ 3 + 2736 * d ^ 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · simpa [s8ClassSpecs] using s8_row 0 n
  · simpa [s8ClassSpecs] using s8_row 1 n
  · simpa [s8ClassSpecs] using s8_row 2 n
  · simpa [s8ClassSpecs] using s8_row 3 n
  · simpa [s8ClassSpecs] using s8_row 4 n
  · simpa [s8ClassSpecs] using s8_row 5 n
  · simpa [s8ClassSpecs] using s8_row 6 n
  · simpa [s8ClassSpecs] using s8_row 7 n
  · simpa [s8ClassSpecs] using s8_row 8 n
  · simpa [s8ClassSpecs] using s8_row 9 n
  · simpa [s8ClassSpecs] using s8_row 10 n
  · simpa [s8ClassSpecs] using s8_row 11 n
  · simpa [s8ClassSpecs, add_comm] using s8_row 12 n
  · simpa [s8ClassSpecs, add_comm] using s8_row 13 n
  · simpa [s8ClassSpecs] using s8_row 14 n
  · simpa [s8ClassSpecs] using s8_row 15 n
  · simpa [s8ClassSpecs, add_comm] using s8_row 16 n
  · simpa [s8ClassSpecs] using s8_row 17 n
  · simpa [s8ClassSpecs] using s8_row 18 n
  · simpa [s8ClassSpecs] using s8_row 19 n
  · simpa [s8ClassSpecs] using s8_row 20 n
  · simpa [s8ClassSpecs] using s8_row 21 n

/-- Total $S_8$ Pauli-pair permutation sum (Appendix D Eq. 1620 numerator):
$\sum_{\sigma \in S_8} \sum_{P, P' \in \mathbb{P}_n}
\mathrm{Tr}(T_\sigma (P^{\otimes 4} \otimes P'^{\otimes 4})) =
16 d^3 (d + 1)(d + 2)(d + 4)(d^2 + 15 d + 68)$ where $d = 2^n$. -/
theorem sum_trace_permOp_mul_pauliQ_pair (n : ℕ) :
    ∑ σ : Equiv.Perm (Fin 8), ∑ P : PauliLabel n, ∑ P' : PauliLabel n,
      (permOp (QubitIdx n) σ *
        Matrix.piKronecker (fun i : Fin 8 ↦
          if i.1 < 4 then pauliString P else pauliString P')).trace =
      16 * ((2 : ℂ) ^ n) ^ 3 * ((2 : ℂ) ^ n + 1) * ((2 : ℂ) ^ n + 2) *
        ((2 : ℂ) ^ n + 4) * (((2 : ℂ) ^ n) ^ 2 + 15 * (2 : ℂ) ^ n + 68) := by
  simp only [sum_perm_fin8_eq_table, s8ClassTable_def, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, ← s8ClassPauliSum_def]
  rcases s8ClassPauliSum_table n with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
      h21, h22⟩
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
    h21, h22]
  ring

end Papers.arxiv_2501_19261
