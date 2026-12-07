module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Joó, "Hindrance from a wasteful
   common independent set", arXiv:2501.04342v3, https://arxiv.org/abs/2501.04342v3. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04342.TransfiniteExchange

import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Pigeonhole
import Mathlib.Tactic.TautoSet

/-!
# Preprocessing and the Popularity Matroid

This module formalizes Sections 4.1 and 4.2 of Attila Joó, *Hindrance from a wasteful common
independent set* (`arXiv:2501.04342v3`):

* **Preprocessing (Section 4.1)**: Zorn extension of a common independent set `I` to a maximal
  common independent set `I*`, rank invariance under contraction
  (`cRank_contract_eq_add_cardinalMk`), and regular minor reduction
  (`exists_regular_reduction_of_cRank_lt`).
* **The popularity matroid (Section 4.2)**: directed `b`-paths (`IsBPath`),
  `κ`-sized pairwise disjoint `b`-path-systems (`IsBPathSystem`), popular sets (`IsPopular`),
  simultaneous witnessing (`exists_bPathSystem_forall_isPopular`), strong circuit elimination for
  `𝒞(M) ∪ 𝒪` (`strongCircuitElimination_circuits_union_popular`), and the popularity matroid
  (`popularityMatroid`).

## Main declarations

* `Papers.arxiv_2501_04342.exists_maximal_common_indep`
* `Papers.arxiv_2501_04342.cRank_contract_eq_add_cardinalMk`
* `Papers.arxiv_2501_04342.exists_regular_reduction_of_cRank_lt`
* `Papers.arxiv_2501_04342.IsBPath`, `Papers.arxiv_2501_04342.IsBPathSystem`,
  `Papers.arxiv_2501_04342.IsPopular`
* `Papers.arxiv_2501_04342.exists_bPathSystem_forall_isPopular`
* `Papers.arxiv_2501_04342.strongCircuitElimination_circuits_union_popular`
* `Papers.arxiv_2501_04342.popularityMatroid`

## Source correspondence

* `quasi_hindrance.tex`:
  * Section 4.1 (`Preprocessing`): `exists_maximal_common_indep`,
    `cRank_contract_eq_add_cardinalMk`, `exists_regular_reduction_of_cRank_lt`.
  * Section 4.2 (`The popularity matroid`), Definition 4.1, Observation 4.2, Lemma 4.3, Corollary
    4.4: `IsBPath`, `IsBPathSystem`, `IsPopular`,
    `exists_bPathSystem_forall_isPopular`, `strongCircuitElimination_circuits_union_popular`,
    `popularityMatroid`, `isScrawl_popularityMatroid_of_isPopular`.

## Formalization Notes

None.
-/

@[expose] public section

open Cardinal Ordinal Order Set
open scoped Matroid

universe u

namespace Papers.arxiv_2501_04342

/-! ### 1. Preprocessing (Section 4.1) -/

section Preprocessing

variable {α : Type*} {M N : Matroid α} {I J_M J_N : Set α}

private lemma exists_mem_chain_superset_of_finite {c : Set (Set α)} (hc : IsChain (· ⊆ ·) c)
    (hcne : c.Nonempty) {F : Set α} (hFfin : F.Finite) (hFc : F ⊆ ⋃₀ c) :
    ∃ J ∈ c, F ⊆ J := by
  induction F, hFfin using Set.Finite.induction_on with
  | empty => exact ⟨hcne.some, hcne.some_mem, empty_subset _⟩
  | @insert a T _ _ ih =>
    obtain ⟨J₁, hJ₁c, hTJ₁⟩ := ih (subset_trans (subset_insert a T) hFc)
    obtain ⟨J₂, hJ₂c, haJ₂⟩ := mem_sUnion.mp (hFc (mem_insert a T))
    rcases hc.total hJ₁c hJ₂c with h₁₂ | h₂₁
    · exact ⟨J₂, hJ₂c, insert_subset haJ₂ (hTJ₁.trans h₁₂)⟩
    · exact ⟨J₁, hJ₁c, insert_subset (h₂₁ haJ₂) hTJ₁⟩

/-- Any common independent set `I` of two finitary matroids `M` and `N` extends to a maximal
common independent set `IStar`. -/
theorem exists_maximal_common_indep [M.Finitary] [N.Finitary]
    (hIM : M.Indep I) (hIN : N.Indep I) :
    ∃ IStar, I ⊆ IStar ∧ Maximal (fun J ↦ M.Indep J ∧ N.Indep J) IStar := by
  let S : Set (Set α) := {J | I ⊆ J ∧ M.Indep J ∧ N.Indep J}
  obtain ⟨IStar, ⟨hIIStar, hIStarM, hIStarN⟩, hmax⟩ := zorn_subset S fun c hcS hc_chain ↦ by
    rcases c.eq_empty_or_nonempty with rfl | hcne
    · exact ⟨I, ⟨Subset.rfl, hIM, hIN⟩, fun _ h ↦ False.elim h⟩
    · refine ⟨⋃₀ c, ⟨(hcS hcne.some_mem).1.trans (subset_sUnion_of_mem hcne.some_mem), ?_, ?_⟩,
        fun _ hs ↦ subset_sUnion_of_mem hs⟩
      · rw [M.indep_iff_forall_finite_subset_indep]; intro F hFc hFfin
        obtain ⟨J, hJc, hFJ⟩ := exists_mem_chain_superset_of_finite hc_chain hcne hFfin hFc
        exact (hcS hJc).2.1.subset hFJ
      · rw [N.indep_iff_forall_finite_subset_indep]; intro F hFc hFfin
        obtain ⟨J, hJc, hFJ⟩ := exists_mem_chain_superset_of_finite hc_chain hcne hFfin hFc
        exact (hcS hJc).2.2.subset hFJ
  exact ⟨IStar, hIIStar, ⟨hIStarM, hIStarN⟩, fun _ ⟨hJM, hJN⟩ hle ↦
    hmax ⟨hIIStar.trans hle, hJM, hJN⟩ hle⟩

/-- If `I ⊆ IStar` and `IStar` is independent in a finitary matroid `M`, then
`(M ／ I).cRank = (M ／ IStar).cRank + #(IStar \ I)`. -/
theorem cRank_contract_eq_add_cardinalMk [M.Finitary] {I IStar : Set α}
    (hsub : I ⊆ IStar) (hIM : M.Indep IStar) :
    (M ／ I).cRank = (M ／ IStar).cRank + #(IStar \ I : Set α) := by
  obtain ⟨B, hB⟩ := (M ／ IStar).exists_isBase
  have hB' : ((M ／ I) ／ (IStar \ I)).IsBase B := by
    rwa [Matroid.contract_contract, show I ∪ (IStar \ I) = IStar by tauto_set]
  obtain ⟨hBI, hBKdj⟩ := (hIM.diff_indep_contract_of_subset hsub).contract_isBase_iff.mp hB'
  rw [← hB.cardinalMk_eq_cRank, ← hBI.cardinalMk_eq_cRank, mk_union_of_disjoint hBKdj]

private lemma cardinal_lt_and_aleph0_lt_of_add_lt {m n k : Cardinal}
    (hlt : m + k < n + k) (hunc : ℵ₀ < n + k) : m < n ∧ ℵ₀ < n := by
  refine ⟨by by_contra! hnm; exact hlt.not_ge (add_le_add hnm le_rfl), ?_⟩
  by_contra! hn_le
  have hk_gt : ℵ₀ < k := by
    by_contra! hk_le; exact hunc.not_ge ((add_le_add hn_le hk_le).trans_eq (add_eq_self le_rfl))
  rw [add_eq_right hk_gt.le (hn_le.trans hk_gt.le)] at hlt; exact hlt.not_ge le_add_self

/-- Passing from `I` to a common independent superset `IStar` preserves
`(M ／ I).cRank < (N ／ I).cRank` whenever `ℵ₀ < (N ／ I).cRank`. -/
theorem cRank_contract_lt_of_subset [M.Finitary] [N.Finitary] {I IStar : Set α}
    (hsub : I ⊆ IStar) (hIM : M.Indep IStar) (hIN : N.Indep IStar)
    (hrk : (M ／ I).cRank < (N ／ I).cRank) (hunc : ℵ₀ < (N ／ I).cRank) :
    (M ／ IStar).cRank < (N ／ IStar).cRank := by
  rw [cRank_contract_eq_add_cardinalMk hsub hIM, cRank_contract_eq_add_cardinalMk hsub hIN] at hrk
  rw [cRank_contract_eq_add_cardinalMk hsub hIN] at hunc
  exact (cardinal_lt_and_aleph0_lt_of_add_lt hrk hunc).1

/-- Passing from `I` to a common independent superset `IStar` preserves `ℵ₀ < (N ／ I).cRank`
whenever `(M ／ I).cRank < (N ／ I).cRank`. -/
theorem aleph0_lt_cRank_contract_of_subset [M.Finitary] [N.Finitary] {I IStar : Set α}
    (hsub : I ⊆ IStar) (hIM : M.Indep IStar) (hIN : N.Indep IStar)
    (hrk : (M ／ I).cRank < (N ／ I).cRank) (hunc : ℵ₀ < (N ／ I).cRank) :
    ℵ₀ < (N ／ IStar).cRank := by
  rw [cRank_contract_eq_add_cardinalMk hsub hIM, cRank_contract_eq_add_cardinalMk hsub hIN] at hrk
  rw [cRank_contract_eq_add_cardinalMk hsub hIN] at hunc
  exact (cardinal_lt_and_aleph0_lt_of_add_lt hrk hunc).2

/-- If `I` is independent in `M` and `J_M` is a base of `M ／ I`, then `I ∪ J_M` is a base of `M`
and `J_M` is disjoint from `I`. -/
theorem isBase_union_of_contract_isBase (hIM : M.Indep I) (hJM : (M ／ I).IsBase J_M) :
    M.IsBase (I ∪ J_M) ∧ Disjoint J_M I := by
  obtain ⟨hB, hdj⟩ := hIM.contract_isBase_iff.mp hJM; rw [union_comm] at hB; exact ⟨hB, hdj⟩

/-- If `I` is maximal among common independent sets of `M` and `N`, and `J_M`, `J_N` are bases of
`M ／ I` and `N ／ I`, then `J_M` and `J_N` are disjoint. -/
theorem disjoint_of_maximal_common_indep
    (hmax : Maximal (fun J ↦ M.Indep J ∧ N.Indep J) I)
    (hJM : (M ／ I).IsBase J_M) (hJN : (N ／ I).IsBase J_N) : Disjoint J_M J_N := by
  obtain ⟨hBM, hJM_dj⟩ := isBase_union_of_contract_isBase hmax.prop.1 hJM
  obtain ⟨hBN, -⟩ := isBase_union_of_contract_isBase hmax.prop.2 hJN
  rw [Set.disjoint_left]; intro e heM heN
  exact hJM_dj.notMem_of_mem_left heM (hmax.2
    ⟨hBM.indep.subset (insert_subset (Or.inr heM) subset_union_left),
      hBN.indep.subset (insert_subset (Or.inr heN) subset_union_left)⟩
    (subset_insert e I) (mem_insert e I))

/-- Regular minor reduction: if `M` and `N` are finitary matroids with `M.E = N.E`,
`I ∈ ℐ(M) ∩ ℐ(N)`, `(M ／ I).cRank < (N ／ I).cRank`, and `ℵ₀ < (N ／ I).cRank`, then there exist
finitary minors `M'`, `N'` with `M'.E = N'.E`, a maximal common independent set `I'`, contracted
bases `J_M'`, `J_N'`, and an uncountable regular cardinal `κ` such that `(M' ／ I').cRank < κ`,
`(N' ／ I').cRank = κ`, and every `(M', N')`-hindrance yields an `(M, N)`-hindrance. -/
theorem exists_regular_reduction_of_cRank_lt {M N : Matroid α} [M.Finitary] [N.Finitary]
    (hE : M.E = N.E) {I : Set α} (hIM : M.Indep I) (hIN : N.Indep I)
    (hrk : (M ／ I).cRank < (N ／ I).cRank) (hunc : ℵ₀ < (N ／ I).cRank) :
    ∃ (M' N' : Matroid α) (I' J_M' J_N' : Set α) (κ : Cardinal),
      M'.Finitary ∧ N'.Finitary ∧ M'.E = N'.E ∧
      Maximal (fun J ↦ M'.Indep J ∧ N'.Indep J) I' ∧
      (M' ／ I').IsBase J_M' ∧ (N' ／ I').IsBase J_N' ∧
      κ.IsRegular ∧ ℵ₀ < κ ∧ (M' ／ I').cRank < κ ∧ (N' ／ I').cRank = κ ∧
      (Matroid.IsHindered M' N' → Matroid.IsHindered M N) := by
  classical
  obtain ⟨IStar, hIIStar, hmax⟩ := exists_maximal_common_indep hIM hIN
  have hrkStar := cRank_contract_lt_of_subset hIIStar hmax.prop.1 hmax.prop.2 hrk hunc
  have huncStar := aleph0_lt_cRank_contract_of_subset hIIStar hmax.prop.1 hmax.prop.2 hrk hunc
  by_cases hreg : ((N ／ IStar).cRank).IsRegular
  · obtain ⟨J_M, hJM⟩ := (M ／ IStar).exists_isBase; obtain ⟨J_N, hJN⟩ := (N ／ IStar).exists_isBase
    exact ⟨M, N, IStar, J_M, J_N, (N ／ IStar).cRank, inferInstance, inferInstance, hE,
      hmax, hJM, hJN, hreg, huncStar, hrkStar, rfl, id⟩
  · let κ : Cardinal := Order.succ (max ℵ₀ (M ／ IStar).cRank)
    have hκ_reg : κ.IsRegular := Cardinal.isRegular_succ (le_max_left ℵ₀ _)
    have hκ_unc : ℵ₀ < κ := (le_max_left ℵ₀ _).trans_lt (Order.lt_succ _)
    have hκ_gt_M : (M ／ IStar).cRank < κ := (le_max_right ℵ₀ _).trans_lt (Order.lt_succ _)
    obtain ⟨J_N, hJN⟩ := (N ／ IStar).exists_isBase
    obtain ⟨S, hS_card⟩ := Cardinal.le_mk_iff_exists_set.mp
      ((Order.succ_le_of_lt (max_lt huncStar hrkStar)).trans_eq hJN.cardinalMk_eq_cRank.symm)
    let B' : Set α := Subtype.val '' S; have hB'sub : B' ⊆ J_N := Subtype.coe_image_subset J_N S
    have hB'card : #B' = κ := by rw [Cardinal.mk_image_eq Subtype.val_injective, hS_card]
    let D : Set α := J_N \ B'; let M' : Matroid α := M ＼ D; let N' : Matroid α := N ／ D
    have hDI_dj : Disjoint D IStar :=
      (Set.disjoint_left.mpr fun _ heJN ↦ (hJN.subset_ground heJN).2).mono_left sdiff_subset
    have hM'IStar : M'.Indep IStar := Matroid.delete_indep_iff.mpr ⟨hmax.prop.1, hDI_dj.symm⟩
    have hN'IStar : N'.Indep IStar := by
      obtain ⟨hBN_base, -⟩ := isBase_union_of_contract_isBase hmax.prop.2 hJN
      rw [(hBN_base.indep.subset (sdiff_subset.trans subset_union_right)).contract_indep_iff]
      exact ⟨hDI_dj.symm, hBN_base.indep.subset
        (union_subset subset_union_left (sdiff_subset.trans subset_union_right))⟩
    obtain ⟨J_M', hJM'⟩ := (M' ／ IStar).exists_isBase
    have hJN' : (N' ／ IStar).IsBase B' := by
      rw [show N' ／ IStar = (N ／ IStar) ／ D by
        rw [show N' = N ／ D from rfl, Matroid.contract_contract, Matroid.contract_contract,
          union_comm]]
      have hBD : B' ∪ D = J_N := by
        ext x; simp only [mem_union, mem_sdiff, D]
        exact ⟨fun h ↦ h.elim (fun hx ↦ hB'sub hx) And.left,
          fun hx ↦ if h : x ∈ B' then Or.inl h else Or.inr ⟨hx, h⟩⟩
      rw [(hJN.indep.subset sdiff_subset).contract_isBase_iff, hBD]
      exact ⟨hJN, disjoint_sdiff_right⟩
    have hM'rk : (M' ／ IStar).cRank < κ := by
      rw [← hJM'.cardinalMk_eq_cRank]
      have hM'con : M' ／ IStar = (M ／ IStar) ＼ D :=
        (Matroid.contract_delete_comm M hDI_dj.symm).symm
      have hJM'_ind : (M ／ IStar).Indep J_M' := by rw [hM'con] at hJM'; exact hJM'.indep.of_delete
      exact hJM'_ind.cardinalMk_le_cRank.trans_lt hκ_gt_M
    exact ⟨M', N', IStar, J_M', B', κ, inferInstance, inferInstance, by simp [M', N', hE],
      ⟨⟨hM'IStar, hN'IStar⟩, fun _ ⟨h1, h2⟩ hle ↦ hmax.2 ⟨h1.of_delete, h2.of_contract⟩ hle⟩,
      hJM', hJN', hκ_reg, hκ_unc, hM'rk, by rw [← hJN'.cardinalMk_eq_cRank, hB'card],
      isHindered_of_delete_contract hE⟩

end Preprocessing

/-! ### 2. b-Paths, b-Path Systems, and Popular Sets (Section 4.2) -/

section PopularityDefs

variable {α : Type*} {M N : Matroid α} {I B_M B_N : Set α} {D : Set (α × α)}
  {κ : Cardinal} {P : List α} {Ps : Set (List α)} {K : Set α}

/-- A singleton list `[e]` is a directed path in any digraph `D`. -/
lemma isDirPath_singleton (D : Set (α × α)) (e : α) : IsDirPath D [e] :=
  (isDirPath_def _ _).mpr ⟨List.cons_ne_nil e [], List.nodup_singleton e, fun _ ha ↦ by simp at ha⟩

/-- Appending a fresh vertex `v` along an arc `(P.getLast _, v) ∈ D` preserves `IsDirPath D`. -/
lemma IsDirPath.append_singleton {v : α} (hP : IsDirPath D P)
    (hv : v ∉ listVertices P) (harc : (P.getLast hP.nonempty, v) ∈ D) :
    IsDirPath D (P ++ [v]) := by
  rw [isDirPath_def]; have hv_list : v ∉ P := fun h ↦ hv (mem_listVertices_iff.mpr h)
  refine ⟨List.append_ne_nil_of_right_ne_nil P (List.cons_ne_nil v []),
    List.nodup_append.mpr ⟨hP.nodup, List.nodup_singleton v, fun x hx y hy hxy ↦ ?_⟩,
    fun a ha ↦ ?_⟩
  · rw [List.mem_singleton] at hy; subst hy; exact hv_list (hxy ▸ hx)
  · obtain ⟨i, hi, rfl⟩ := mem_zip_tail_iff.mp ha
    rw [List.length_append, List.length_singleton] at hi
    by_cases hiP : i + 1 < P.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hiP]
      exact hP.arc_mem (mem_listArcs_iff.mpr (mem_zip_tail_iff.mpr ⟨i, hiP, rfl⟩))
    · have hi_eq : i + 1 = P.length := by omega
      have hlen_pos : 0 < P.length := List.length_pos_iff_ne_nil.mpr hP.nonempty
      have ha1 : (P ++ [v])[i] = P.getLast hP.nonempty := by
        rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]; congr 1; omega
      have ha2 : (P ++ [v])[i + 1] = v := by rw [List.getElem_append_right (by omega)]; simp [hi_eq]
      rwa [ha1, ha2]

/-- Any nonempty prefix `P.take k` (`0 < k`) of a directed path in `D` is a directed path in `D`. -/
lemma IsDirPath.take {k : ℕ} (hk : 0 < k) (hP : IsDirPath D P) :
    IsDirPath D (P.take k) := by
  rw [isDirPath_def]; have hlen_pos : 0 < P.length := List.length_pos_iff_ne_nil.mpr hP.nonempty
  refine ⟨by rw [← List.length_pos_iff_ne_nil, List.length_take]; exact lt_min hk hlen_pos,
    hP.nodup.sublist (List.take_sublist k P), fun a ha ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := mem_zip_tail_iff.mp ha; rw [List.length_take] at hi
  rw [List.getElem_take, List.getElem_take]
  exact hP.arc_mem (mem_listArcs_iff.mpr (mem_zip_tail_iff.mpr
    ⟨i, lt_of_lt_of_le hi (Nat.min_le_right k P.length), rfl⟩))

private lemma head?_take_of_pos {k : ℕ} (hk : 0 < k) (P : List α) : (P.take k).head? = P.head? := by
  cases P with
  | nil => simp
  | cons _ _ => obtain ⟨_, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'; simp

private lemma head?_append_of_ne_nil {P Q : List α} (hP : P ≠ []) : (P ++ Q).head? = P.head? := by
  cases P with | nil => exact (hP rfl).elim | cons _ _ => simp

/-- The vertex set of `P.take k` is contained in `listVertices P`. -/
lemma listVertices_take_subset (P : List α) (k : ℕ) :
    listVertices (P.take k) ⊆ listVertices P := fun _ hx ↦
  mem_listVertices_iff.mpr (List.mem_of_mem_take (mem_listVertices_iff.mp hx))

@[simp] lemma listVertices_append_singleton (P : List α) (v : α) :
    listVertices (P ++ [v]) = insert v (listVertices P) := by
  ext x
  simp only [mem_listVertices_iff, List.mem_append, List.mem_singleton, mem_insert_iff]; tauto

@[simp] lemma listVertices_singleton (v : α) : listVertices [v] = {v} := by ext x; simp

/-- The vertex set of any finite list `P` is finite. -/
lemma listVertices_finite (P : List α) : (listVertices P).Finite := by
  rw [listVertices_def]; exact P.finite_toSet

private lemma pairDigraph_subset_ground (hE : M.E = N.E) (hBM : B_M ⊆ M.E) (hBN : B_N ⊆ N.E)
    {u v : α} (h : (u, v) ∈ pairDigraph M N B_M B_N) : u ∈ M.E ∧ v ∈ M.E := by
  rw [mem_pairDigraph_iff] at h; rcases h with ⟨⟨huE, _⟩, hvC, _⟩ | ⟨⟨hvE, _⟩, huC, _⟩
  · exact ⟨huE, M.fundCircuit_subset_ground huE hBM hvC⟩
  · rw [hE]; exact ⟨N.fundCircuit_subset_ground hvE hBN huC, hvE⟩

/-- A list `P` is a `b`-path for `((M, N), (B_M, B_N))` if it is a finite directed simple path in
`pairDigraph M N B_M B_N` whose initial vertex lies in `B_N \ B_M`. -/
def IsBPath (M N : Matroid α) (B_M B_N : Set α) (P : List α) : Prop :=
  IsDirPath (pairDigraph M N B_M B_N) P ∧ ∃ e ∈ B_N \ B_M, P.head? = some e

lemma isBPath_def (M N : Matroid α) (B_M B_N : Set α) (P : List α) :
    IsBPath M N B_M B_N P =
      (IsDirPath (pairDigraph M N B_M B_N) P ∧ ∃ e ∈ B_N \ B_M, P.head? = some e) := rfl

lemma IsBPath.isDirPath (h : IsBPath M N B_M B_N P) : IsDirPath (pairDigraph M N B_M B_N) P := h.1
lemma IsBPath.nonempty (h : IsBPath M N B_M B_N P) : P ≠ [] := h.1.nonempty
lemma IsBPath.nodup (h : IsBPath M N B_M B_N P) : P.Nodup := h.1.nodup

lemma IsBPath.head_mem (h : IsBPath M N B_M B_N P) : P.head h.nonempty ∈ B_N \ B_M := by
  obtain ⟨e, he, hh⟩ := h.2
  rw [List.head?_eq_some_head h.nonempty, Option.some.injEq] at hh; exact hh ▸ he

lemma IsBPath.head?_mem (h : IsBPath M N B_M B_N P) {e : α} (he : P.head? = some e) :
    e ∈ B_N \ B_M := by
  obtain ⟨e', he', hh⟩ := h.2; rw [he, Option.some.injEq] at hh; exact hh ▸ he'

lemma IsBPath.exists_head?_mem (h : IsBPath M N B_M B_N P) :
    ∃ e ∈ B_N \ B_M, P.head? = some e := h.2

lemma IsBPath.singleton {e : α} (he : e ∈ B_N \ B_M) : IsBPath M N B_M B_N [e] :=
  ⟨isDirPath_singleton _ e, e, he, rfl⟩

lemma IsBPath.append_singleton {v : α} (hP : IsBPath M N B_M B_N P) (hv : v ∉ listVertices P)
    (harc : (P.getLast hP.nonempty, v) ∈ pairDigraph M N B_M B_N) :
    IsBPath M N B_M B_N (P ++ [v]) :=
  ⟨hP.1.append_singleton hv harc,
    let ⟨e, he, hh⟩ := hP.2; ⟨e, he, (head?_append_of_ne_nil hP.nonempty).trans hh⟩⟩

lemma IsBPath.take_succ (hP : IsBPath M N B_M B_N P) (k : ℕ) :
    IsBPath M N B_M B_N (P.take (k + 1)) :=
  ⟨hP.1.take (Nat.succ_pos k),
    let ⟨e, he, hh⟩ := hP.2; ⟨e, he, (head?_take_of_pos (Nat.succ_pos k) P).trans hh⟩⟩

lemma IsBPath.listVertices_subset_ground (hE : M.E = N.E) (hBM : B_M ⊆ M.E) (hBN : B_N ⊆ N.E)
    (hP : IsBPath M N B_M B_N P) : listVertices P ⊆ M.E := by
  intro x hx; rw [mem_listVertices_iff, List.mem_iff_getElem] at hx; obtain ⟨i, hi, rfl⟩ := hx
  cases i with
  | zero =>
    have hh : P.head? = some P[0] := by
      rw [List.head?_eq_some_head hP.nonempty, List.head_eq_getElem]
    exact hE ▸ hBN (hP.head?_mem hh).1
  | succ k =>
    exact (pairDigraph_subset_ground hE hBM hBN
      (hP.1.arc_mem (mem_listArcs_iff.mpr (mem_zip_tail_iff.mpr ⟨k, hi, rfl⟩)))).2

/-- A family `Ps` of lists is a `b`-path-system of size `κ` if every member is a `b`-path, their
vertex sets are pairwise disjoint, and `#Ps = κ`. -/
def IsBPathSystem (M N : Matroid α) (B_M B_N : Set α) (κ : Cardinal)
    (Ps : Set (List α)) : Prop :=
  (∀ P ∈ Ps, IsBPath M N B_M B_N P) ∧ Ps.PairwiseDisjoint listVertices ∧ #Ps = κ

lemma isBPathSystem_def (M N : Matroid α) (B_M B_N : Set α) (κ : Cardinal) (Ps : Set (List α)) :
    IsBPathSystem M N B_M B_N κ Ps =
      ((∀ P ∈ Ps, IsBPath M N B_M B_N P) ∧ Ps.PairwiseDisjoint listVertices ∧ #Ps = κ) := rfl

lemma IsBPathSystem.isBPath (h : IsBPathSystem M N B_M B_N κ Ps) (hP : P ∈ Ps) :
    IsBPath M N B_M B_N P := h.1 P hP
lemma IsBPathSystem.pairwiseDisjoint (h : IsBPathSystem M N B_M B_N κ Ps) :
    Ps.PairwiseDisjoint listVertices := h.2.1
lemma IsBPathSystem.card (h : IsBPathSystem M N B_M B_N κ Ps) : #Ps = κ := h.2.2

lemma IsBPathSystem.subset_card_eq {Ps' : Set (List α)}
    (h : IsBPathSystem M N B_M B_N κ Ps) (hsub : Ps' ⊆ Ps) (hcard : κ ≤ #Ps') :
    IsBPathSystem M N B_M B_N κ Ps' :=
  ⟨fun P hP ↦ h.1 P (hsub hP), h.2.1.subset hsub,
    le_antisymm ((mk_le_mk_of_subset hsub).trans_eq h.2.2) hcard⟩

lemma IsBPathSystem.sdiff_of_card_lt {Qs : Set (List α)} (hκ : ℵ₀ ≤ κ)
    (h : IsBPathSystem M N B_M B_N κ Ps) (hQs : #Qs < κ) :
    IsBPathSystem M N B_M B_N κ (Ps \ Qs) :=
  h.subset_card_eq sdiff_subset ((Cardinal.mk_sdiff_eq_left
    (Cardinal.aleph0_le_mk_set.mp (h.card.symm ▸ hκ)) (h.card.symm ▸ hQs)).trans h.card).ge

lemma IsBPathSystem.card_meet_le (h : IsBPathSystem M N B_M B_N κ Ps) (S : Set α) :
    #{P ∈ Ps | ¬ Disjoint (listVertices P) S} ≤ #S := by
  classical
  let Ps' := {P ∈ Ps | ¬ Disjoint (listVertices P) S}
  choose f hf using fun P : Ps' ↦ Set.not_disjoint_iff.mp P.2.2
  let g : Ps' → S := fun P ↦ ⟨f P, (hf P).2⟩
  refine mk_le_of_injective (f := g) fun P₁ P₂ heq ↦ ?_
  by_contra hne
  have hfeq : f P₁ = f P₂ := congrArg Subtype.val heq
  exact (h.2.1 P₁.2.1 P₂.2.1 (fun h' ↦ hne (Subtype.ext h'))).le_bot
    ⟨(hf P₁).1, hfeq ▸ (hf P₂).1⟩

lemma IsBPathSystem.getLast_injOn (h : IsBPathSystem M N B_M B_N κ Ps) :
    Set.InjOn List.getLast? Ps := by
  intro P₁ h₁ P₂ h₂ heq; by_contra hne
  have hv₁ := List.getLast?_eq_some_getLast (h.isBPath h₁).nonempty
  exact (h.pairwiseDisjoint h₁ h₂ hne).le_bot ⟨mem_listVertices_iff.mpr (List.mem_of_getLast? hv₁),
    mem_listVertices_iff.mpr (List.mem_of_getLast? (heq.symm.trans hv₁))⟩

lemma IsBPathSystem.card_pathTer_eq (h : IsBPathSystem M N B_M B_N κ Ps) : #(pathTer Ps) = κ := by
  classical
  let g : Ps → pathTer Ps := fun P ↦ ⟨P.1.getLast (h.isBPath P.2).nonempty,
    mem_pathTer_iff.mpr ⟨P.1, P.2, List.getLast?_eq_some_getLast (h.isBPath P.2).nonempty⟩⟩
  have hinj : Function.Injective g := fun P₁ P₂ heq ↦ by
    have hval : P₁.1.getLast (h.isBPath P₁.2).nonempty =
        P₂.1.getLast (h.isBPath P₂.2).nonempty := congrArg Subtype.val heq
    refine Subtype.ext (h.getLast_injOn P₁.2 P₂.2 ?_)
    rw [List.getLast?_eq_some_getLast (h.isBPath P₁.2).nonempty,
      List.getLast?_eq_some_getLast (h.isBPath P₂.2).nonempty, hval]
  have hsurj : Function.Surjective g := fun ⟨x, hx⟩ ↦ by
    obtain ⟨P, hP, hlast⟩ := mem_pathTer_iff.mp hx
    refine ⟨⟨P, hP⟩, Subtype.ext ?_⟩
    dsimp only [g]
    rw [List.getLast?_eq_some_getLast (h.isBPath hP).nonempty, Option.some.injEq] at hlast
    exact hlast
  rw [← h.card]; exact (mk_congr (Equiv.ofBijective g ⟨hinj, hsurj⟩)).symm

/-- Fewer than `κ` paths meeting `S` give strictly fewer than `κ` terminal vertices in `pathTer`. -/
lemma card_pathTer_meet_lt {Ps : Set (List α)} {S : Set α}
    (hmeet : #{P ∈ Ps | ¬ Disjoint (listVertices P) S} < κ) :
    #(pathTer {P ∈ Ps | ¬ Disjoint (listVertices P) S}) < κ := by
  classical
  let Ps' := {P ∈ Ps | ¬ Disjoint (listVertices P) S}
  choose φ hφ using (fun x (hx : x ∈ pathTer Ps') ↦ mem_pathTer_iff.mp hx)
  let g : pathTer Ps' → Ps' := fun x ↦ ⟨φ x.1 x.2, (hφ x.1 x.2).1⟩
  have hinj : Function.Injective g := fun ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ heq ↦ by
    have h1 := (hφ x₁ hx₁).2
    have heq' : φ x₁ hx₁ = φ x₂ hx₂ := congrArg Subtype.val heq
    rw [heq'] at h1
    exact Subtype.ext (Option.some.inj (h1.symm.trans (hφ x₂ hx₂).2))
  exact (mk_le_of_injective hinj).trans_lt hmeet

/-- Existence of a `b`-path-system of singleton paths whenever `κ ≤ #(B_N \ B_M)`. -/
theorem exists_isBPathSystem_of_le (hcard : κ ≤ #(B_N \ B_M : Set α)) :
    ∃ Ps : Set (List α), IsBPathSystem M N B_M B_N κ Ps := by
  obtain ⟨S, hS_card⟩ := Cardinal.le_mk_iff_exists_set.mp hcard; let T : Set α := Subtype.val '' S
  refine ⟨(fun e ↦ [e]) '' T,
    by rintro _ ⟨e, heT, rfl⟩; exact IsBPath.singleton (Subtype.coe_image_subset _ S heT),
    by rintro _ ⟨e₁, _, rfl⟩ _ ⟨e₂, _, rfl⟩ hne
       rw [Function.onFun, listVertices_singleton, listVertices_singleton, disjoint_singleton]
       exact fun h ↦ hne (congrArg (fun x ↦ [x]) h),
    by rw [Cardinal.mk_image_eq (fun _ _ h ↦ List.singleton_inj.mp h),
         Cardinal.mk_image_eq Subtype.val_injective, hS_card]⟩

lemma IsDeltaSystem.sdiff_of_card_lt {Ds Qs : Set (Set α)} {K : Set α}
    (hκ : ℵ₀ ≤ κ) (hDs : IsDeltaSystem Ds K) (hDs_card : #Ds = κ) (hQs : #Qs < κ) :
    IsDeltaSystem (Ds \ Qs) K ∧ #(Ds \ Qs : Set (Set α)) = κ :=
  ⟨hDs.mono sdiff_subset, (Cardinal.mk_sdiff_eq_left
    (Cardinal.aleph0_le_mk_set.mp (hDs_card.symm ▸ hκ)) (hDs_card.symm ▸ hQs)).trans hDs_card⟩

lemma IsDeltaSystem.petal_nonempty_of_isCircuit {Ds : Set (Set α)} {K : Set α}
    (hDs : IsDeltaSystem Ds K) (hcard : 1 < #Ds) (hcirc : ∀ C ∈ Ds, M.IsCircuit C) :
    ∀ C ∈ Ds, (C \ K).Nonempty := by
  intro C hC; by_contra! hem
  have hCK : C = K := (sdiff_eq_empty.mp hem).antisymm (hDs.1 C hC)
  obtain ⟨C', hC'Ds, hC'ne⟩ : (Ds \ {C}).Nonempty := by
    by_contra! hem2
    exact hcard.not_ge ((mk_le_mk_of_subset (sdiff_eq_empty.mp hem2)).trans_eq (mk_singleton C))
  exact hC'ne ((hcirc C hC).eq_of_subset_isCircuit (hcirc C' hC'Ds) (hCK ▸ hDs.1 C' hC'Ds)).symm

/-- A nonempty set `K` is *popular* with respect to `(M, N)` and `(I, B_M, B_N)` at cardinal `κ` if
there exist a `b`-path-system `Ps` and a `κ`-sized Δ-system `Ds` of `M`-circuits with kernel `K`
such that every petal `C \ K` (`C ∈ Ds`) is contained in `I ∪ pathTer Ps`. -/
def IsPopular (M N : Matroid α) (I B_M B_N : Set α) (κ : Cardinal) (K : Set α) : Prop :=
  K.Nonempty ∧ ∃ (Ps : Set (List α)) (Ds : Set (Set α)),
    IsBPathSystem M N B_M B_N κ Ps ∧ IsDeltaSystem Ds K ∧ #Ds = κ ∧
      (∀ C ∈ Ds, M.IsCircuit C) ∧ ∀ C ∈ Ds, C \ K ⊆ I ∪ pathTer Ps

lemma isPopular_def (M N : Matroid α) (I B_M B_N : Set α) (κ : Cardinal) (K : Set α) :
    IsPopular M N I B_M B_N κ K =
      (K.Nonempty ∧ ∃ (Ps : Set (List α)) (Ds : Set (Set α)),
        IsBPathSystem M N B_M B_N κ Ps ∧ IsDeltaSystem Ds K ∧ #Ds = κ ∧
          (∀ C ∈ Ds, M.IsCircuit C) ∧ ∀ C ∈ Ds, C \ K ⊆ I ∪ pathTer Ps) := rfl

lemma isPopular_iff :
    IsPopular M N I B_M B_N κ K ↔
      K.Nonempty ∧ ∃ (Ps : Set (List α)) (Ds : Set (Set α)),
        IsBPathSystem M N B_M B_N κ Ps ∧ IsDeltaSystem Ds K ∧ #Ds = κ ∧
          (∀ C ∈ Ds, M.IsCircuit C) ∧ ∀ C ∈ Ds, C \ K ⊆ I ∪ pathTer Ps := Iff.rfl

lemma IsPopular.nonempty (h : IsPopular M N I B_M B_N κ K) : K.Nonempty := h.1

lemma IsPopular.subset_ground (h : IsPopular M N I B_M B_N κ K) (hκ : 0 < κ) : K ⊆ M.E := by
  obtain ⟨_, _, Ds, _, hDs, hDs_card, hcirc, _⟩ := h
  obtain ⟨C, hC⟩ := mk_ne_zero_iff.mp (hDs_card ▸ hκ.ne')
  exact (hDs.1 C hC).trans (hcirc C hC).subset_ground

lemma IsPopular.finite [M.Finitary] (h : IsPopular M N I B_M B_N κ K) (hκ : 0 < κ) : K.Finite := by
  obtain ⟨_, _, Ds, _, hDs, hDs_card, hcirc, _⟩ := h
  obtain ⟨C, hC⟩ := mk_ne_zero_iff.mp (hDs_card ▸ hκ.ne')
  exact (hcirc C hC).finite.subset (hDs.1 C hC)

end PopularityDefs

/-! ### 3. Simultaneous Witness and the Popularity Matroid (Section 4.2) -/

section PopularityMatroid

variable {α : Type u} {M N : Matroid α} {I B_M B_N : Set α} {κ : Cardinal.{u}}

private lemma mk_Iio_ord_toType_lt {κ : Cardinal} (a : κ.ord.ToType) : #(Set.Iio a) < κ := by
  have h := Cardinal.mk_Iio_lt a (by rw [mk_ord_toType, Ordinal.type_toType])
  rwa [mk_ord_toType] at h

private lemma exists_seq_of_step {Out : Type*} {κ : Cardinal.{u}}
    (hκ_reg : κ.IsRegular) (hκ_unc : ℵ₀ < κ) (used : Out → Set α) (defOut : Out)
    (StepProp : κ.ord.ToType → Set α → Out → Prop)
    (hex : ∀ a (U : Set α), #U < κ → ∃ d, StepProp a U d ∧ (used d).Finite) :
    ∃ F : κ.ord.ToType → Out,
      ∀ a, StepProp a (⋃ b ∈ Set.Iio a, used (F b)) (F a) ∧ (used (F a)).Finite := by
  classical
  let stepFn (a : κ.ord.ToType) (prev : ∀ b, b < a → Out) : Out :=
    let U : Set α := ⋃ (b : κ.ord.ToType) (hb : b ∈ Set.Iio a), used (prev b hb)
    if h : ∃ d, StepProp a U d ∧ (used d).Finite then h.choose else defOut
  let F : κ.ord.ToType → Out := wellFounded_lt.fix stepFn
  refine ⟨F, fun a ↦ ?_⟩
  induction a using WellFoundedLT.induction with | ind a ih =>
    have hU : #(⋃ b ∈ Set.Iio a, used (F b)) < κ :=
      (card_biUnion_lt_iff_forall_of_isRegular hκ_reg (mk_Iio_ord_toType_lt a)).mpr
        fun b hb ↦ (ih b hb).2.lt_aleph0.trans hκ_unc
    have hF_eq : F a = stepFn a (fun b _ ↦ F b) := WellFounded.fix_eq wellFounded_lt stepFn a
    have hex_a := hex a (⋃ b ∈ Set.Iio a, used (F b)) hU
    rw [hF_eq]; dsimp only [stepFn]; rw [dite_eq_left hex_a]; exact hex_a.choose_spec

private lemma exists_surjection_fibers_eq (hκ_unc : ℵ₀ < κ)
    {Os : Set (Set α)} (hOs_ne : Os.Nonempty) (hOs_card : #Os ≤ κ) :
    ∃ target : κ.ord.ToType → ↥Os, ∀ O : ↥Os, #{a | target a = O} = κ := by
  classical
  let τ := κ.ord.ToType; have hτ_card : #τ = κ := mk_ord_toType κ
  have hprod : #(τ × τ) = #τ := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, hτ_card, Cardinal.mul_eq_self hκ_unc.le]
  obtain ⟨e⟩ := Cardinal.eq.mp hprod.symm
  obtain ⟨ι⟩ := (Cardinal.le_def ↥Os τ).mp (hOs_card.trans_eq hτ_card.symm)
  let g : τ → ↥Os := fun x ↦ if h : ∃ y, ι y = x then h.choose else ⟨hOs_ne.some, hOs_ne.some_mem⟩
  have hg : ∀ O : ↥Os, g (ι O) = O := fun O ↦ by
    have h : ∃ y, ι y = ι O := ⟨O, rfl⟩
    dsimp only [g]; rw [dite_eq_left h]; exact ι.injective h.choose_spec
  refine ⟨fun a ↦ g (e a).1, fun O ↦ le_antisymm ((mk_set_le _).trans_eq hτ_card) ?_⟩
  let inj : τ → {a : τ | g (e a).1 = O} := fun b ↦ ⟨e.symm (ι O, b), by simp [hg O]⟩
  have hinj : Function.Injective inj := fun b₁ b₂ h ↦ by
    dsimp only [inj] at h; have h1 := congrArg e (congrArg Subtype.val h)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1; exact congrArg Prod.snd h1
  exact hτ_card.symm.trans_le (Cardinal.mk_le_of_injective hinj)

private lemma exists_diag_step [M.Finitary] (hκ_reg : κ.IsRegular) (hκ_unc : ℵ₀ < κ)
    (hBN_card : κ ≤ #(B_N \ B_M : Set α)) {O : Set α} {Ps_O : Set (List α)} {Ds_O : Set (Set α)}
    (hPs_O : IsBPathSystem M N B_M B_N κ Ps_O) (hDs_O : IsDeltaSystem Ds_O O)
    (hDs_O_card : #Ds_O = κ) (hDs_O_circ : ∀ C ∈ Ds_O, M.IsCircuit C)
    (hDs_O_sub : ∀ C ∈ Ds_O, C \ O ⊆ I ∪ pathTer Ps_O) {U : Set α} (hU : #U < κ) :
    ∃ (C : Set α) (Qs : Set (List α)) (e : α) (V : Set α),
      C ∈ Ds_O ∧ (∀ P ∈ Qs, IsBPath M N B_M B_N P) ∧ Qs.PairwiseDisjoint listVertices ∧
      Qs.Finite ∧ e ∈ B_N \ B_M ∧ [e] ∈ Qs ∧ C \ O ⊆ I ∪ pathTer Qs ∧
      V = (C \ O) ∪ ⋃ P ∈ Qs, listVertices P ∧ V.Finite ∧ Disjoint V U ∧ e ∈ V := by
  classical
  let Ps_bad : Set (List α) := {P ∈ Ps_O | ¬ Disjoint (listVertices P) U}
  have hBadTer_card : #(pathTer Ps_bad) < κ :=
    card_pathTer_meet_lt ((hPs_O.card_meet_le U).trans_lt hU)
  let D₁ : Set (Set α) := {C ∈ Ds_O | ((C \ O) ∩ U).Nonempty}
  let D₂ : Set (Set α) := {C ∈ Ds_O | ((C \ O) ∩ pathTer Ps_bad).Nonempty}
  have hD_rem := hDs_O.sdiff_of_card_lt hκ_unc.le hDs_O_card ((mk_union_le D₁ D₂).trans_lt
    (add_lt_of_lt hκ_unc.le (card_petals_inter_lt_of_isDeltaSystem hDs_O hU)
      (card_petals_inter_lt_of_isDeltaSystem hDs_O hBadTer_card)))
  obtain ⟨C, hCDs, hCgood⟩ := mk_ne_zero_iff.mp (hD_rem.2.symm ▸ hκ_reg.ne_zero)
  have hCU : Disjoint (C \ O) U := disjoint_iff_inter_eq_empty.mpr
    (Set.not_nonempty_iff_eq_empty.mp fun h ↦ hCgood (Or.inl ⟨hCDs, h⟩))
  have hCBad : Disjoint (C \ O) (pathTer Ps_bad) := disjoint_iff_inter_eq_empty.mpr
    (Set.not_nonempty_iff_eq_empty.mp fun h ↦ hCgood (Or.inr ⟨hCDs, h⟩))
  have hC_fin : C.Finite := (hDs_O_circ C hCDs).finite; let S_ext : Set α := (C \ O) \ I
  have hS_ext_ter : ∀ x ∈ S_ext, ∃ P ∈ Ps_O, P.getLast? = some x ∧ Disjoint (listVertices P) U := by
    intro x hx
    obtain ⟨P, hP, hlast⟩ := mem_pathTer_iff.mp ((hDs_O_sub C hCDs hx.1).resolve_left hx.2)
    refine ⟨P, hP, hlast, ?_⟩; by_contra hnot
    exact hCBad.notMem_of_mem_left hx.1 (mem_pathTer_iff.mpr ⟨P, ⟨hP, hnot⟩, hlast⟩)
  choose pathOf hpathOf using hS_ext_ter
  let Qs₀ : Set (List α) := {P | ∃ x, ∃ hx : x ∈ S_ext, P = pathOf x hx}
  have hQs₀_fin : Qs₀.Finite := by
    have himg : Qs₀ = Set.range (fun x : S_ext ↦ pathOf x.1 x.2) := by
      ext P; exact ⟨fun ⟨x, hx, hp⟩ ↦ ⟨⟨x, hx⟩, hp.symm⟩, fun ⟨⟨x, hx⟩, hp⟩ ↦ ⟨x, hx, hp.symm⟩⟩
    rw [himg]; have _ : Finite S_ext := hC_fin.sdiff.sdiff.to_subtype; exact Set.finite_range _
  let V₀ : Set α := (C \ O) ∪ ⋃ P ∈ Qs₀, listVertices P
  have hV₀U_lt : #(U ∪ V₀ : Set α) < κ := (mk_union_le U V₀).trans_lt (add_lt_of_lt hκ_unc.le hU
    ((hC_fin.sdiff.union (hQs₀_fin.biUnion fun P _ ↦ listVertices_finite P)).lt_aleph0.trans
      hκ_unc))
  obtain ⟨e, heBN, heUV₀⟩ : ((B_N \ B_M) \ (U ∪ V₀)).Nonempty := by
    by_contra! hem
    exact hV₀U_lt.not_ge (hBN_card.trans (mk_le_mk_of_subset (sdiff_eq_empty.mp hem)))
  let Qs : Set (List α) := insert [e] Qs₀
  refine ⟨C, Qs, e, (C \ O) ∪ ⋃ P ∈ Qs, listVertices P, hCDs, ?_, ?_,
    hQs₀_fin.insert [e], heBN, mem_insert [e] Qs₀, ?_, rfl, ?_, ?_, ?_⟩
  · rintro P (rfl | ⟨x, hx, rfl⟩); exacts [IsBPath.singleton heBN, hPs_O.isBPath (hpathOf x hx).1]
  · intro P₁ h₁ P₂ h₂ hne
    rcases h₁ with rfl | ⟨x₁, hx₁, rfl⟩ <;> rcases h₂ with rfl | ⟨x₂, hx₂, rfl⟩
    · exact (hne rfl).elim
    · rw [Function.onFun, listVertices_singleton, disjoint_singleton_left]
      exact fun h ↦ heUV₀ (Or.inr (Or.inr (mem_biUnion ⟨x₂, hx₂, rfl⟩ h)))
    · rw [Function.onFun, listVertices_singleton, disjoint_singleton_right]
      exact fun h ↦ heUV₀ (Or.inr (Or.inr (mem_biUnion ⟨x₁, hx₁, rfl⟩ h)))
    · exact hPs_O.pairwiseDisjoint (hpathOf x₁ hx₁).1 (hpathOf x₂ hx₂).1 hne
  · intro x hx; by_cases hxI : x ∈ I
    · exact Or.inl hxI
    · exact Or.inr (mem_pathTer_iff.mpr
        ⟨pathOf x ⟨hx, hxI⟩, Or.inr ⟨x, ⟨hx, hxI⟩, rfl⟩, (hpathOf x ⟨hx, hxI⟩).2.1⟩)
  · exact hC_fin.sdiff.union ((hQs₀_fin.insert [e]).biUnion fun P _ ↦ listVertices_finite P)
  · rw [Set.disjoint_union_left]; refine ⟨hCU, Set.disjoint_iUnion₂_left.mpr ?_⟩
    rintro P (rfl | ⟨x, hx, rfl⟩)
    · rw [listVertices_singleton, disjoint_singleton_left]; exact fun h ↦ heUV₀ (Or.inl h)
    · exact (hpathOf x hx).2.2
  · exact Or.inr (mem_biUnion (mem_insert [e] Qs₀)
      (mem_listVertices_iff.mpr (List.mem_singleton_self e)))

/-- For every family `Os` of popular sets with `#Os ≤ κ` (where `κ` is uncountable regular and
`κ ≤ #(B_N \ B_M)`), there is a single `b`-path-system `Ps` witnessing the popularity of every
`O ∈ Os` simultaneously. -/
theorem exists_bPathSystem_forall_isPopular [M.Finitary] (hκ_reg : κ.IsRegular)
    (hκ_unc : ℵ₀ < κ) (hBN_card : κ ≤ #(B_N \ B_M : Set α)) {Os : Set (Set α)}
    (hOs_sub : Os ⊆ {K | IsPopular M N I B_M B_N κ K}) (hOs_card : #Os ≤ κ) :
    ∃ Ps : Set (List α), IsBPathSystem M N B_M B_N κ Ps ∧
      ∀ O ∈ Os, O.Nonempty ∧ ∃ Ds : Set (Set α), IsDeltaSystem Ds O ∧ #Ds = κ ∧
        (∀ C ∈ Ds, M.IsCircuit C) ∧ ∀ C ∈ Ds, C \ O ⊆ I ∪ pathTer Ps := by
  classical
  rcases Os.eq_empty_or_nonempty with rfl | hOs_ne
  · obtain ⟨Ps, hPs⟩ := exists_isBPathSystem_of_le (M := M) (N := N) hBN_card
    exact ⟨Ps, hPs, fun _ h ↦ False.elim h⟩
  obtain ⟨target, htarget⟩ := exists_surjection_fibers_eq hκ_unc hOs_ne hOs_card
  choose Ps_w Ds_w hPs_w hDs_w hDs_w_card hDs_w_circ hDs_w_sub using fun O : ↥Os ↦ (hOs_sub O.2).2
  let Out := Set α × Set (List α) × α × Set α
  let StepProp (a : κ.ord.ToType) (U : Set α) (d : Out) : Prop :=
    let O := (target a).1
    d.1 ∈ Ds_w (target a) ∧ (∀ P ∈ d.2.1, IsBPath M N B_M B_N P) ∧
    d.2.1.PairwiseDisjoint listVertices ∧ d.2.1.Finite ∧
    d.2.2.1 ∈ B_N \ B_M ∧ [d.2.2.1] ∈ d.2.1 ∧ d.1 \ O ⊆ I ∪ pathTer d.2.1 ∧
    d.2.2.2 = (d.1 \ O) ∪ ⋃ P ∈ d.2.1, listVertices P ∧ Disjoint d.2.2.2 U ∧ d.2.2.1 ∈ d.2.2.2
  obtain ⟨⟨e₀, _⟩⟩ := Cardinal.mk_ne_zero_iff.mp (hκ_reg.pos.trans_le hBN_card).ne'
  obtain ⟨F, hF_prop⟩ := exists_seq_of_step hκ_reg hκ_unc (fun d : Out ↦ d.2.2.2)
      (∅, ∅, e₀, ∅) StepProp fun a U hU ↦ by
    obtain ⟨C, Qs, e, V, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
      exists_diag_step hκ_reg hκ_unc hBN_card (hPs_w (target a)) (hDs_w (target a))
        (hDs_w_card (target a)) (hDs_w_circ (target a)) (hDs_w_sub (target a)) hU
    exact ⟨(C, Qs, e, V), ⟨h1, h2, h3, h4, h5, h6, h7, h8, h10, h11⟩, h9⟩
  have hV_disj : ∀ {a b : κ.ord.ToType}, b ≠ a → Disjoint (F a).2.2.2 (F b).2.2.2 := by
    intro a b hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hF_prop a).1.2.2.2.2.2.2.2.2.1.mono_right
        (subset_biUnion_of_mem (u := fun x ↦ (F x).2.2.2) (mem_Iio.mpr hlt))
    · exact (hF_prop b).1.2.2.2.2.2.2.2.2.1.symm.mono_left
        (subset_biUnion_of_mem (u := fun x ↦ (F x).2.2.2) (mem_Iio.mpr hgt))
  let Ps : Set (List α) := ⋃ a : κ.ord.ToType, (F a).2.1
  have hPs_disj : Ps.PairwiseDisjoint listVertices := fun P₁ h₁ P₂ h₂ hne ↦ by
    obtain ⟨a₁, ha₁⟩ := mem_iUnion.mp h₁; obtain ⟨a₂, ha₂⟩ := mem_iUnion.mp h₂
    by_cases ha : a₁ = a₂
    · subst ha; exact (hF_prop a₁).1.2.2.1 ha₁ ha₂ hne
    · exact (hV_disj (Ne.symm ha)).mono
        ((hF_prop a₁).1.2.2.2.2.2.2.2.1 ▸
          subset_union_of_subset_right (subset_biUnion_of_mem ha₁) _)
        ((hF_prop a₂).1.2.2.2.2.2.2.2.1 ▸
          subset_union_of_subset_right (subset_biUnion_of_mem ha₂) _)
  have hPs_card : #Ps = κ := le_antisymm
    ((mk_iUnion_le _).trans ((mul_le_mul' (le_of_eq (mk_ord_toType κ))
      (ciSup_le' fun a ↦ ((hF_prop a).1.2.2.2.1.lt_aleph0.trans hκ_unc).le)).trans_eq
      (Cardinal.mul_eq_self hκ_unc.le)))
    ((mk_ord_toType κ) ▸ mk_le_of_injective (f := fun a : κ.ord.ToType ↦
      (⟨[(F a).2.2.1], mem_iUnion.mpr ⟨a, (hF_prop a).1.2.2.2.2.2.1⟩⟩ : Ps)) fun a₁ a₂ heq ↦ by
      by_contra hne
      exact (hV_disj hne).notMem_of_mem_left (hF_prop a₂).1.2.2.2.2.2.2.2.2.2
        ((List.singleton_inj.mp (congrArg Subtype.val heq)) ▸ (hF_prop a₁).1.2.2.2.2.2.2.2.2.2))
  refine ⟨Ps, ⟨fun _ hP ↦ let ⟨a, ha⟩ := mem_iUnion.mp hP; (hF_prop a).1.2.1 _ ha,
    hPs_disj, hPs_card⟩, fun O hO ↦ ⟨(hOs_sub hO).1, ?_⟩⟩
  let O_sub : ↥Os := ⟨O, hO⟩
  let Ds : Set (Set α) := {C | ∃ a : κ.ord.ToType, target a = O_sub ∧ C = (F a).1}
  have hDs_sub : Ds ⊆ Ds_w O_sub := by rintro _ ⟨a, hta, rfl⟩; exact hta ▸ (hF_prop a).1.1
  have hDs_card : #Ds = κ := by
    refine le_antisymm ((mk_le_mk_of_subset hDs_sub).trans_eq (hDs_w_card O_sub)) ?_
    let g : {a : κ.ord.ToType | target a = O_sub} → Ds := fun a ↦ ⟨(F a.1).1, ⟨a.1, a.2, rfl⟩⟩
    have hginj : Function.Injective g := fun a₁ a₂ heq ↦ by
      by_contra hne
      obtain ⟨x, hx⟩ := (hDs_w O_sub).petal_nonempty_of_isCircuit
        ((hDs_w_card O_sub).symm ▸ one_lt_aleph0.trans hκ_unc) (hDs_w_circ O_sub) _
        (a₁.2 ▸ (hF_prop a₁.1).1.1)
      have hO₁ : (target a₁.1).1 = O := congrArg Subtype.val a₁.2
      have hO₂ : (target a₂.1).1 = O := congrArg Subtype.val a₂.2
      have hFeq : (F a₁.1).1 = (F a₂.1).1 := congrArg Subtype.val heq
      have hx₁ : x ∈ (F a₁.1).2.2.2 := by
        rw [(hF_prop a₁.1).1.2.2.2.2.2.2.2.1, hO₁]; exact Or.inl hx
      have hx₂ : x ∈ (F a₂.1).2.2.2 := by
        rw [(hF_prop a₂.1).1.2.2.2.2.2.2.2.1, hO₂, ← hFeq]; exact Or.inl hx
      exact (hV_disj (fun h ↦ hne (Subtype.ext h))).le_bot ⟨hx₂, hx₁⟩
    exact (htarget O_sub) ▸ mk_le_of_injective hginj
  refine ⟨Ds, (hDs_w O_sub).mono hDs_sub, hDs_card, fun C hC ↦ hDs_w_circ O_sub C (hDs_sub hC), ?_⟩
  rintro C ⟨a, hta, rfl⟩
  have hsub := (hF_prop a).1.2.2.2.2.2.2.1
  rw [(congrArg Subtype.val hta : (target a).1 = O)] at hsub
  refine hsub.trans (union_subset_union_right I fun x hx ↦ ?_)
  obtain ⟨P, hP, hlast⟩ := mem_pathTer_iff.mp hx
  exact mem_pathTer_iff.mpr ⟨P, mem_iUnion.mpr ⟨a, hP⟩, hlast⟩

private lemma exists_elim_circuit_or_popular_of_family (hκ_reg : κ.IsRegular)
    (hκ_unc : ℵ₀ < κ) {Ps : Set (List α)} (hPs : IsBPathSystem M N B_M B_N κ Ps)
    {H₀ : Set α} (hH₀_fin : H₀.Finite) {f : α} (hfH₀ : f ∈ H₀)
    {ι : Type u} (S₀ : Set ι) (hS₀_card : #S₀ = κ) (C' : ι → Set α) (P : ι → Set α)
    (hC'_circ : ∀ i ∈ S₀, M.IsCircuit (C' i)) (hfC' : ∀ i ∈ S₀, f ∈ C' i)
    (hC'_sub : ∀ i ∈ S₀, C' i ⊆ H₀ ∪ P i) (hP_sub : ∀ i ∈ S₀, P i ⊆ I ∪ pathTer Ps)
    (hP_disj : S₀.PairwiseDisjoint P) :
    ∃ G ∈ {C | M.IsCircuit C} ∪ {K | IsPopular M N I B_M B_N κ K}, f ∈ G ∧ G ⊆ H₀ := by
  classical
  let powH₀ : Set (Set α) := {G | G ⊆ H₀}
  have hpow_lt : #↥powH₀ < κ.ord.cof := by
    rw [hκ_reg.cof_ord]; exact hH₀_fin.finite_subsets.lt_aleph0.trans hκ_unc
  obtain ⟨⟨G, hGH₀⟩, S₁, hS₁_sub, hS₁_card, hS₁_eq⟩ :=
    Cardinal.infinite_pigeonhole_set (fun i : S₀ ↦ (⟨C' i.1 ∩ H₀, inter_subset_right⟩ : powH₀))
      κ hS₀_card.ge hκ_unc.le hpow_lt
  have hS₁_eq' : ∀ i ∈ S₁, C' i ∩ H₀ = G := fun i hi ↦ congrArg Subtype.val (hS₁_eq hi)
  obtain ⟨i₀, hi₀⟩ := mk_ne_zero_iff.mp (ne_of_gt (hκ_reg.pos.trans_le hS₁_card))
  have hfG : f ∈ G := (hS₁_eq' i₀ hi₀) ▸ ⟨hfC' i₀ (hS₁_sub hi₀), hfH₀⟩
  by_cases heqG : ∃ i ∈ S₁, C' i = G
  · obtain ⟨i, hi, heq⟩ := heqG; exact ⟨G, Or.inl (heq ▸ hC'_circ i (hS₁_sub hi)), hfG, hGH₀⟩
  · push Not at heqG; let Ds : Set (Set α) := C' '' S₁
    have hinj : Set.InjOn C' S₁ := fun i₁ hi₁ i₂ hi₂ heq ↦ by
      by_contra hne
      obtain ⟨x, hxC, hxG⟩ :=
        not_subset.mp fun h ↦ heqG i₁ hi₁ (h.antisymm ((hS₁_eq' i₁ hi₁) ▸ inter_subset_left))
      have hx_not_H₀ : x ∉ H₀ := fun hxH₀ ↦ hxG ((hS₁_eq' i₁ hi₁) ▸ ⟨hxC, hxH₀⟩)
      exact (hP_disj (hS₁_sub hi₁) (hS₁_sub hi₂) hne).le_bot
        ⟨(hC'_sub i₁ (hS₁_sub hi₁) hxC).resolve_left hx_not_H₀,
          (hC'_sub i₂ (hS₁_sub hi₂) (heq ▸ hxC)).resolve_left hx_not_H₀⟩
    have hDs_card : #Ds = κ := by
      rw [Cardinal.mk_image_eq_of_injOn _ _ hinj]
      exact le_antisymm ((mk_le_mk_of_subset hS₁_sub).trans_eq hS₀_card) hS₁_card
    have hDs_delta : IsDeltaSystem Ds G := by
      rw [isDeltaSystem_iff_pairwiseDisjoint]
      refine ⟨by rintro _ ⟨i, hi, rfl⟩; rw [← hS₁_eq' i hi]; exact inter_subset_left, ?_⟩
      rintro _ ⟨i₁, hi₁, rfl⟩ _ ⟨i₂, hi₂, rfl⟩ hne
      refine (hP_disj (hS₁_sub hi₁) (hS₁_sub hi₂) (fun h ↦ hne (congrArg C' h))).mono ?_ ?_
      · intro x ⟨hxC, hxG⟩; exact (hC'_sub i₁ (hS₁_sub hi₁) hxC).resolve_left
          fun hx ↦ hxG ((hS₁_eq' i₁ hi₁) ▸ ⟨hxC, hx⟩)
      · intro x ⟨hxC, hxG⟩; exact (hC'_sub i₂ (hS₁_sub hi₂) hxC).resolve_left
          fun hx ↦ hxG ((hS₁_eq' i₂ hi₂) ▸ ⟨hxC, hx⟩)
    refine ⟨G, Or.inr ⟨⟨f, hfG⟩, Ps, Ds, hPs, hDs_delta, hDs_card,
      by rintro _ ⟨i, hi, rfl⟩; exact hC'_circ i (hS₁_sub hi), ?_⟩, hfG, hGH₀⟩
    rintro _ ⟨i, hi, rfl⟩ x ⟨hxC, hxG⟩; exact hP_sub i (hS₁_sub hi)
      ((hC'_sub i (hS₁_sub hi) hxC).resolve_left fun hx ↦ hxG ((hS₁_eq' i hi) ▸ ⟨hxC, hx⟩))

private lemma strongCircuitElimination_circuit_popular [M.Finitary]
    (hκ_reg : κ.IsRegular) (hκ_unc : ℵ₀ < κ) {C₀ K₁ : Set α}
    (hC₀ : M.IsCircuit C₀) (hK₁ : IsPopular M N I B_M B_N κ K₁)
    {e f : α} (he : e ∈ C₀ ∩ K₁) (hf : f ∈ symmDiff C₀ K₁) :
    ∃ G ∈ {C | M.IsCircuit C} ∪ {K | IsPopular M N I B_M B_N κ K},
      f ∈ G ∧ G ⊆ (C₀ ∪ K₁) \ {e} := by
  classical
  have hK₁_fin : K₁.Finite := hK₁.finite hκ_reg.pos
  obtain ⟨_, Ps, Ds, hPs, hDs, hDs_card, hDs_circ, hDs_sub⟩ := hK₁
  have hDs' := hDs.sdiff_of_card_lt hκ_unc.le hDs_card
    (card_petals_inter_lt_of_isDeltaSystem hDs (hC₀.finite.lt_aleph0.trans hκ_unc))
  let S₀ : Set (Set α) := Ds \ {C ∈ Ds | ((C \ K₁) ∩ C₀).Nonempty}
  have helim : ∀ C ∈ S₀, ∃ C', M.IsCircuit C' ∧ f ∈ C' ∧ C' ⊆ (C₀ ∪ C) \ {e} := by
    intro C hC; have heC : e ∈ C := hDs'.1.1 C hC he.2
    rcases hf with ⟨hfC₀, hfK₁⟩ | ⟨hfK₁, hfC₀⟩
    · have hfC : f ∉ C := fun hfC' ↦ hC.2 ⟨hC.1, f, ⟨hfC', hfK₁⟩, hfC₀⟩
      obtain ⟨C', hC'sub, hC'circ, hfC'⟩ :=
        hC₀.strong_elimination (hDs_circ C hC.1) he.1 heC hfC₀ hfC
      exact ⟨C', hC'circ, hfC', hC'sub⟩
    · obtain ⟨C', hC'sub, hC'circ, hfC'⟩ :=
        (hDs_circ C hC.1).strong_elimination hC₀ heC he.1 (hDs'.1.1 C hC hfK₁) hfC₀
      exact ⟨C', hC'circ, hfC', by rwa [union_comm] at hC'sub⟩
  choose C' hC'_circ hfC' hC'_sub using helim
  have hf_mem : f ∈ (C₀ ∪ K₁) \ {e} := ⟨hf.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1),
    fun h ↦ hf.elim (fun h' ↦ h'.2 (h ▸ he.2)) (fun h' ↦ h'.2 (h ▸ he.1))⟩
  refine exists_elim_circuit_or_popular_of_family hκ_reg hκ_unc hPs
    (hC₀.finite.union hK₁_fin).sdiff hf_mem S₀ hDs'.2
    (fun C ↦ if h : C ∈ S₀ then C' C h else ∅) (fun C ↦ C \ K₁)
    (fun C hC ↦ by simpa [dite_eq_left hC] using hC'_circ C hC)
    (fun C hC ↦ by simpa [dite_eq_left hC] using hfC' C hC) (fun C hC x hx ↦ ?_)
    (fun C hC ↦ hDs_sub C hC.1) ((isDeltaSystem_iff_pairwiseDisjoint.mp hDs'.1).2)
  rw [dite_eq_left hC] at hx; have hx' := hC'_sub C hC hx
  by_cases hxCK : x ∈ C₀ ∪ K₁
  · exact Or.inl ⟨hxCK, hx'.2⟩
  · exact Or.inr ⟨hx'.1.elim (fun h ↦ False.elim (hxCK (Or.inl h))) id, fun h ↦ hxCK (Or.inr h)⟩

private lemma strongCircuitElimination_popular_popular [M.Finitary]
    (hκ_reg : κ.IsRegular) (hκ_unc : ℵ₀ < κ) (hBN_card : κ ≤ #(B_N \ B_M : Set α))
    {F₀ F₁ : Set α} (hF₀ : IsPopular M N I B_M B_N κ F₀)
    (hF₁ : IsPopular M N I B_M B_N κ F₁)
    {e f : α} (he : e ∈ F₀ ∩ F₁) (hf : f ∈ symmDiff F₀ F₁) :
    ∃ G ∈ {C | M.IsCircuit C} ∪ {K | IsPopular M N I B_M B_N κ K},
      f ∈ G ∧ G ⊆ (F₀ ∪ F₁) \ {e} := by
  classical
  have hOs_sub : ({F₀, F₁} : Set (Set α)) ⊆ {K | IsPopular M N I B_M B_N κ K} := by
    rintro K (rfl | rfl) <;> assumption
  obtain ⟨Ps, hPs, hboth⟩ := exists_bPathSystem_forall_isPopular hκ_reg hκ_unc hBN_card hOs_sub
    (((finite_singleton F₁).insert F₀).lt_aleph0.trans hκ_unc).le
  obtain ⟨_, Ds₀, hDs₀, hDs₀_card, hDs₀_circ, hDs₀_sub⟩ := hboth F₀ (mem_insert F₀ {F₁})
  obtain ⟨_, Ds₁, hDs₁, hDs₁_card, hDs₁_circ, hDs₁_sub⟩ := hboth F₁ (mem_insert_of_mem F₀ rfl)
  let PairOut := Set α × Set α × Set α
  let PairStep (_ : κ.ord.ToType) (U : Set α) (d : PairOut) : Prop :=
    d.1 ∈ Ds₀ ∧ d.2.1 ∈ Ds₁ ∧ d.2.2 = (d.1 \ F₀) ∪ (d.2.1 \ F₁) ∧
    Disjoint (d.1 \ F₀) (F₁ ∪ U) ∧ Disjoint (d.2.1 \ F₁) (F₀ ∪ U)
  obtain ⟨F, hF_prop⟩ := exists_seq_of_step hκ_reg hκ_unc (fun d : PairOut ↦ d.2.2)
      (∅, ∅, ∅) PairStep fun _ U hU ↦ by
    have hDs₀' := hDs₀.sdiff_of_card_lt hκ_unc.le hDs₀_card (card_petals_inter_lt_of_isDeltaSystem
      hDs₀ ((mk_union_le F₁ U).trans_lt (add_lt_of_lt hκ_unc.le
        ((IsPopular.finite hF₁ hκ_reg.pos).lt_aleph0.trans hκ_unc) hU)))
    have hDs₁' := hDs₁.sdiff_of_card_lt hκ_unc.le hDs₁_card (card_petals_inter_lt_of_isDeltaSystem
      hDs₁ ((mk_union_le F₀ U).trans_lt (add_lt_of_lt hκ_unc.le
        ((IsPopular.finite hF₀ hκ_reg.pos).lt_aleph0.trans hκ_unc) hU)))
    obtain ⟨C₀, hC₀Ds, hC₀good⟩ := mk_ne_zero_iff.mp (hDs₀'.2.symm ▸ hκ_reg.ne_zero)
    obtain ⟨C₁, hC₁Ds, hC₁good⟩ := mk_ne_zero_iff.mp (hDs₁'.2.symm ▸ hκ_reg.ne_zero)
    refine ⟨(C₀, C₁, (C₀ \ F₀) ∪ (C₁ \ F₁)), ⟨hC₀Ds, hC₁Ds, rfl,
      disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp fun h ↦ hC₀good ⟨hC₀Ds, h⟩),
      disjoint_iff_inter_eq_empty.mpr
        (Set.not_nonempty_iff_eq_empty.mp fun h ↦ hC₁good ⟨hC₁Ds, h⟩)⟩,
      (hDs₀_circ C₀ hC₀Ds).finite.sdiff.union (hDs₁_circ C₁ hC₁Ds).finite.sdiff⟩
  have helim : ∀ a : κ.ord.ToType,
      ∃ C', M.IsCircuit C' ∧ f ∈ C' ∧ C' ⊆ ((F a).1 ∪ (F a).2.1) \ {e} := by
    intro a; have h0 := (hF_prop a).1.1; have h1 := (hF_prop a).1.2.1
    rcases hf with ⟨hf0, hf1⟩ | ⟨hf1, hf0⟩
    · have hf_not : f ∉ (F a).2.1 := fun hfC ↦
        (hF_prop a).1.2.2.2.2.notMem_of_mem_left ⟨hfC, hf1⟩ (Or.inl hf0)
      obtain ⟨C', hC'sub, hC'circ, hfC'⟩ := (hDs₀_circ _ h0).strong_elimination (hDs₁_circ _ h1)
        (hDs₀.1 _ h0 he.1) (hDs₁.1 _ h1 he.2) (hDs₀.1 _ h0 hf0) hf_not
      exact ⟨C', hC'circ, hfC', hC'sub⟩
    · have hf_not : f ∉ (F a).1 := fun hfC ↦
        (hF_prop a).1.2.2.2.1.notMem_of_mem_left ⟨hfC, hf0⟩ (Or.inl hf1)
      obtain ⟨C', hC'sub, hC'circ, hfC'⟩ := (hDs₁_circ _ h1).strong_elimination (hDs₀_circ _ h0)
        (hDs₁.1 _ h1 he.2) (hDs₀.1 _ h0 he.1) (hDs₁.1 _ h1 hf1) hf_not
      exact ⟨C', hC'circ, hfC', by rwa [union_comm] at hC'sub⟩
  choose C' hC'_circ hfC' hC'_sub using helim
  have hf_mem : f ∈ (F₀ ∪ F₁) \ {e} := ⟨hf.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1),
    fun h ↦ hf.elim (fun h' ↦ h'.2 (h ▸ he.2)) (fun h' ↦ h'.2 (h ▸ he.1))⟩
  have hP_disj : (univ : Set κ.ord.ToType).PairwiseDisjoint (fun a ↦ (F a).2.2) := by
    intro a _ b _ hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [Function.onFun, (hF_prop b).1.2.2.1, Set.disjoint_union_right]
      exact ⟨(hF_prop b).1.2.2.2.1.symm.mono_left (subset_union_of_subset_right
          (subset_biUnion_of_mem (u := fun x ↦ (F x).2.2) (mem_Iio.mpr hlt)) _),
        (hF_prop b).1.2.2.2.2.symm.mono_left (subset_union_of_subset_right
          (subset_biUnion_of_mem (u := fun x ↦ (F x).2.2) (mem_Iio.mpr hlt)) _)⟩
    · rw [Function.onFun, (hF_prop a).1.2.2.1, Set.disjoint_union_left]
      exact ⟨(hF_prop a).1.2.2.2.1.mono_right (subset_union_of_subset_right
          (subset_biUnion_of_mem (u := fun x ↦ (F x).2.2) (mem_Iio.mpr hgt)) _),
        (hF_prop a).1.2.2.2.2.mono_right (subset_union_of_subset_right
          (subset_biUnion_of_mem (u := fun x ↦ (F x).2.2) (mem_Iio.mpr hgt)) _)⟩
  refine exists_elim_circuit_or_popular_of_family hκ_reg hκ_unc hPs
    ((IsPopular.finite hF₀ hκ_reg.pos).union (IsPopular.finite hF₁ hκ_reg.pos)).sdiff hf_mem
    (univ : Set κ.ord.ToType) (by simp) C' (fun a ↦ (F a).2.2) (fun a _ ↦ hC'_circ a)
    (fun a _ ↦ hfC' a) (fun a _ x hx ↦ ?_) (fun a _ ↦ ?_) hP_disj
  · have hx' := hC'_sub a hx
    by_cases hxF : x ∈ F₀ ∪ F₁
    · exact Or.inl ⟨hxF, hx'.2⟩
    · rw [(hF_prop a).1.2.2.1]
      exact hx'.1.elim (fun h ↦ Or.inr (Or.inl ⟨h, fun h' ↦ hxF (Or.inl h')⟩))
        (fun h ↦ Or.inr (Or.inr ⟨h, fun h' ↦ hxF (Or.inr h')⟩))
  · rw [(hF_prop a).1.2.2.1]
    exact union_subset (hDs₀_sub _ (hF_prop a).1.1) (hDs₁_sub _ (hF_prop a).1.2.1)

/-- The family of `M`-circuits together with all popular sets satisfies the strong circuit
elimination axiom. -/
theorem strongCircuitElimination_circuits_union_popular [M.Finitary] (I B_M B_N : Set α)
    (hκ_reg : κ.IsRegular) (hκ_unc : ℵ₀ < κ) (hBN_card : κ ≤ #(B_N \ B_M : Set α)) :
    StrongCircuitElimination ({C | M.IsCircuit C} ∪ {K | IsPopular M N I B_M B_N κ K}) := by
  intro F₀ hF₀ F₁ hF₁ e he f hf
  rcases hF₀ with hC₀ | hP₀ <;> rcases hF₁ with hC₁ | hP₁
  · rcases hf with ⟨hf₀, hf₁⟩ | ⟨hf₁, hf₀⟩
    · obtain ⟨C, hCsub, hCcirc, hfC⟩ := hC₀.strong_elimination hC₁ he.1 he.2 hf₀ hf₁
      exact ⟨C, Or.inl hCcirc, hfC, hCsub⟩
    · obtain ⟨C, hCsub, hCcirc, hfC⟩ := hC₁.strong_elimination hC₀ he.2 he.1 hf₁ hf₀
      exact ⟨C, Or.inl hCcirc, hfC, by rwa [union_comm] at hCsub⟩
  · exact strongCircuitElimination_circuit_popular hκ_reg hκ_unc hC₀ hP₁ he hf
  · obtain ⟨G, hG, hfG, hGsub⟩ :=
      strongCircuitElimination_circuit_popular hκ_reg hκ_unc hC₁ hP₀ he.symm hf.symm
    exact ⟨G, hG, hfG, by rwa [union_comm] at hGsub⟩
  · exact strongCircuitElimination_popular_popular hκ_reg hκ_unc hBN_card hP₀ hP₁ he hf

/-- The *popularity matroid* `L` on `M.E`, whose circuits are the `⊆`-minimal elements of
`{C | M.IsCircuit C} ∪ {K | IsPopular M N I B_M B_N κ K}`. -/
noncomputable def popularityMatroid (M N : Matroid α) [M.Finitary] (I B_M B_N : Set α)
    (κ : Cardinal.{u}) (hκ_reg : κ.IsRegular) (hκ_unc : ℵ₀ < κ)
    (hBN_card : κ ≤ #(B_N \ B_M : Set α)) : Matroid α :=
  ofStrongCircuitElimination M.E ({C | M.IsCircuit C} ∪ {K | IsPopular M N I B_M B_N κ K})
    (fun _ hF ↦ hF.elim Matroid.IsCircuit.nonempty IsPopular.nonempty)
    (fun _ hF ↦ hF.elim Matroid.IsCircuit.finite (fun h ↦ h.finite hκ_reg.pos))
    (strongCircuitElimination_circuits_union_popular I B_M B_N hκ_reg hκ_unc hBN_card)

private lemma circuits_union_popular_subset_ground (hκ : 0 < κ) :
    ∀ F ∈ {C | M.IsCircuit C} ∪ {K | IsPopular M N I B_M B_N κ K}, F ⊆ M.E := fun _ hF ↦
  hF.elim Matroid.IsCircuit.subset_ground (fun h ↦ h.subset_ground hκ)

@[simp] lemma popularityMatroid_ground [M.Finitary] (hκ_reg : κ.IsRegular) (hκ_unc : ℵ₀ < κ)
    (hBN_card : κ ≤ #(B_N \ B_M : Set α)) :
    (popularityMatroid M N I B_M B_N κ hκ_reg hκ_unc hBN_card).E = M.E :=
  ofStrongCircuitElimination_ground ..

lemma popularityMatroid_indep_iff [M.Finitary] (hκ_reg : κ.IsRegular) (hκ_unc : ℵ₀ < κ)
    (hBN_card : κ ≤ #(B_N \ B_M : Set α)) {J : Set α} :
    (popularityMatroid M N I B_M B_N κ hκ_reg hκ_unc hBN_card).Indep J ↔
      J ⊆ M.E ∧ ∀ F ∈ {C | M.IsCircuit C} ∪ {K | IsPopular M N I B_M B_N κ K}, ¬ F ⊆ J :=
  ofStrongCircuitElimination_indep_iff ..

/-- Every popularity matroid is finitary. -/
instance instFinitaryPopularityMatroid [M.Finitary] (hκ_reg : κ.IsRegular)
    (hκ_unc : ℵ₀ < κ) (hBN_card : κ ≤ #(B_N \ B_M : Set α)) :
    (popularityMatroid M N I B_M B_N κ hκ_reg hκ_unc hBN_card).Finitary :=
  instFinitaryOfStrongCircuitElimination ..

/-- The circuits of `popularityMatroid` are precisely the `⊆`-minimal elements of
`{C | M.IsCircuit C} ∪ {K | IsPopular M N I B_M B_N κ K}`. -/
theorem popularityMatroid_isCircuit_iff [M.Finitary] (hκ_reg : κ.IsRegular)
    (hκ_unc : ℵ₀ < κ) (hBN_card : κ ≤ #(B_N \ B_M : Set α)) {C : Set α} :
    (popularityMatroid M N I B_M B_N κ hκ_reg hκ_unc hBN_card).IsCircuit C ↔
      Minimal (· ∈ {C | M.IsCircuit C} ∪ {K | IsPopular M N I B_M B_N κ K}) C :=
  ofStrongCircuitElimination_isCircuit_iff (circuits_union_popular_subset_ground hκ_reg.pos) ..

/-- Every popular set is a scrawl (union of circuits) of `popularityMatroid`. -/
theorem isScrawl_popularityMatroid_of_isPopular [M.Finitary] (hκ_reg : κ.IsRegular)
    (hκ_unc : ℵ₀ < κ) (hBN_card : κ ≤ #(B_N \ B_M : Set α)) {K : Set α}
    (hK : IsPopular M N I B_M B_N κ K) :
    IsScrawl (popularityMatroid M N I B_M B_N κ hκ_reg hκ_unc hBN_card) K :=
  ofStrongCircuitElimination_isScrawl (circuits_union_popular_subset_ground hκ_reg.pos) _ _ _
    (Or.inr hK)

lemma mem_popularityMatroid_closure_of_isPopular [M.Finitary] (hκ_reg : κ.IsRegular)
    (hκ_unc : ℵ₀ < κ) (hBN_card : κ ≤ #(B_N \ B_M : Set α)) {K : Set α}
    (hK : IsPopular M N I B_M B_N κ K) {e : α} (he : e ∈ K) :
    e ∈ (popularityMatroid M N I B_M B_N κ hκ_reg hκ_unc hBN_card).closure (K \ {e}) := by
  let L := popularityMatroid M N I B_M B_N κ hκ_reg hκ_unc hBN_card
  obtain ⟨C, hC, heC, hCK⟩ :=
    (isScrawl_popularityMatroid_of_isPopular hκ_reg hκ_unc hBN_card hK) e he
  exact L.closure_subset_closure (sdiff_subset_sdiff_left hCK)
    (hC.mem_closure_sdiff_singleton_of_mem heC)

/-- Every independent set of the popularity matroid is independent in `M`. -/
theorem indep_of_popularityMatroid_indep [M.Finitary] (hκ_reg : κ.IsRegular)
    (hκ_unc : ℵ₀ < κ) (hBN_card : κ ≤ #(B_N \ B_M : Set α)) {J : Set α}
    (hJ : (popularityMatroid M N I B_M B_N κ hκ_reg hκ_unc hBN_card).Indep J) : M.Indep J := by
  rw [popularityMatroid_indep_iff] at hJ; rw [M.indep_iff_forall_subset_not_isCircuit hJ.1]
  exact fun C hCJ hC ↦ hJ.2 C (Or.inl hC) hCJ

/-- If `C` is an `M`-circuit and `e ∈ C`, then `e` is spanned by `C \ {e}` in the popularity
matroid. -/
theorem mem_popularityMatroid_closure_of_isCircuit [M.Finitary] (hκ_reg : κ.IsRegular)
    (hκ_unc : ℵ₀ < κ) (hBN_card : κ ≤ #(B_N \ B_M : Set α)) {C : Set α} (hC : M.IsCircuit C)
    {e : α} (he : e ∈ C) :
    e ∈ (popularityMatroid M N I B_M B_N κ hκ_reg hκ_unc hBN_card).closure (C \ {e}) := by
  let L := popularityMatroid M N I B_M B_N κ hκ_reg hκ_unc hBN_card
  obtain ⟨C', hC', heC', hC'C⟩ :=
    (ofStrongCircuitElimination_isScrawl (circuits_union_popular_subset_ground hκ_reg.pos)
      _ _ _ (Or.inl hC)) e he
  exact L.closure_subset_closure (sdiff_subset_sdiff_left hC'C)
    (hC'.mem_closure_sdiff_singleton_of_mem heC')

/-- Every `L`-circuit that is not an `M`-circuit is a popular set. -/
theorem isPopular_of_popularityMatroid_isCircuit_not_isCircuit [M.Finitary]
    (hκ_reg : κ.IsRegular) (hκ_unc : ℵ₀ < κ) (hBN_card : κ ≤ #(B_N \ B_M : Set α)) {K : Set α}
    (hK_circ : (popularityMatroid M N I B_M B_N κ hκ_reg hκ_unc hBN_card).IsCircuit K)
    (hK_not : ¬ M.IsCircuit K) : IsPopular M N I B_M B_N κ K := by
  rw [popularityMatroid_isCircuit_iff] at hK_circ; exact hK_circ.prop.resolve_left hK_not

end PopularityMatroid

end Papers.arxiv_2501_04342
