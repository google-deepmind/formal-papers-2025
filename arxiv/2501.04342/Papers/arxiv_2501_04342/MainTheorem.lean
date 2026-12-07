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

public import Papers.arxiv_2501_04342.PathSequence

import Mathlib.Tactic.TautoSet

/-!
# Construction of a Hindrance and Proof of the Main Theorem

This module formalizes the hindrance construction (Section 4.4, Claims 4.12–4.16, Observation 4.13,
Lemma 4.17) and Theorem 1.2 of Attila Joó, *Hindrance from a wasteful common independent set*
(`arXiv:2501.04342v3`):

* **Basis property in `M ＼ A`**: for a maximal valid path sequence `𝒫`, `B := (B_M \ A) ∪ ter(𝒫)`
  is a base of `M ＼ A` (`isBase_delete_badEdges_union_ter`).
* **Hindrance properties of `H* := (B_M' \ A) ∪ ter(𝒫)`**:
  * `B_N ∩ A = B_N' ∩ A` (`applyArcsRight_seq_inter_badEdges`);
  * `H* ⊆ B_N'` (`hindranceSet_subset_applyArcsRight`);
  * `H* ∈ ℐ(N ／ A)` (`contract_badEdges_indep_hindranceSet`);
  * `H*` does not span `N ／ A` (`not_contract_badEdges_spanning_hindranceSet`);
  * `H* ∈ ℬ(M ＼ A)` (`isBase_delete_badEdges_hindranceSet`).
* **Main theorem**: if `M` and `N` are finitary matroids on a common ground set and
  `I ∈ ℐ(M) ∩ ℐ(N)` satisfies `r(M ／ I) < r(N ／ I)`, then `(M, N)` is hindered
  (`isHindered_of_cRank_lt`).

## Main declarations

* `Papers.arxiv_2501_04342.isBase_delete_badEdges_union_ter`
* `Papers.arxiv_2501_04342.applyArcsRight_seq_inter_badEdges`
* `Papers.arxiv_2501_04342.hindranceSet_subset_applyArcsRight`
* `Papers.arxiv_2501_04342.contract_badEdges_indep_hindranceSet`
* `Papers.arxiv_2501_04342.not_contract_badEdges_spanning_hindranceSet`
* `Papers.arxiv_2501_04342.isBase_delete_badEdges_hindranceSet`
* `Papers.arxiv_2501_04342.isHindrance_of_regular_reduction`
* `Papers.arxiv_2501_04342.isHindered_of_cRank_lt`
* `Papers.arxiv_2501_04342.wastefulHindranceConjecture`

## Source correspondence

* `quasi_hindrance.tex`:
  * Section 4.4 (`Construction of a hindrance`), Claim 4.12: `isBase_delete_badEdges_union_ter`.
  * Observation 4.13: `applyArcsRight_seq_inter_badEdges`.
  * Claim 4.14: `hindranceSet_subset_applyArcsRight`.
  * Claim 4.15: `contract_badEdges_indep_hindranceSet`.
  * Claim 4.16: `not_contract_badEdges_spanning_hindranceSet`.
  * Lemma 4.17: `isBase_delete_badEdges_hindranceSet`.
  * Section 1 (`Introduction`), Theorem 1.2:
    `isHindrance_of_regular_reduction`, `isHindered_of_cRank_lt`,
    `wastefulHindranceConjecture`.

## Formalization Notes

None.
-/

@[expose] public section

open Cardinal Ordinal Order Set
open scoped Matroid

universe u

namespace Papers.arxiv_2501_04342

section HindranceConstruction

variable {α : Type u} {M N : Matroid α} {I B_M B_N : Set α} {κ : Cardinal.{u}}

private lemma shortcutFree_take_succ {D : Set (α × α)} {P : List α} (hsf : ShortcutFree D P)
    (k : ℕ) : ShortcutFree D (P.take (k + 1)) := by
  intro i j hij harc
  have hi_lt : (i : ℕ) < (P.take (k + 1)).length := i.isLt
  have hj_lt : (j : ℕ) < (P.take (k + 1)).length := j.isLt
  have hi_P : (i : ℕ) < P.length := lt_of_lt_of_le hi_lt (List.length_take_le' _ _)
  have hj_P : (j : ℕ) < P.length := lt_of_lt_of_le hj_lt (List.length_take_le' _ _)
  have h1 : (P.take (k + 1))[i] = P[i] := List.getElem_take
  have h2 : (P.take (k + 1))[j] = P[j] := List.getElem_take
  rw [h1, h2] at harc
  exact hsf ⟨i, hi_P⟩ ⟨j, hj_P⟩ hij harc

private lemma getLast_take_succ_eq {P : List α} {k : ℕ} (hk : k < P.length)
    (hne : P.take (k + 1) ≠ []) :
    (P.take (k + 1)).getLast hne = P[k] := by
  rw [List.getLast_eq_getElem]; simp only [List.getElem_take]
  congr 1; rw [List.length_take_of_le (Nat.succ_le_of_lt hk)]; omega

/-- For any maximal `ValidPathSeq`, `(B_M \ A) ∪ ter(𝒫)` is a base of `M ＼ A`. -/
theorem isBase_delete_badEdges_union_ter [M.Finitary] [N.Finitary]
    (hE : M.E = N.E) (hBM : M.IsBase B_M) (hBN : N.IsBase B_N)
    (hIBM : I ⊆ B_M) (hBNI : B_M ∩ B_N ⊆ I)
    (hκ_reg : κ.IsRegular) (hκ_unc : ℵ₀ < κ)
    (hJ_lt : #(B_M \ B_N : Set α) < κ) (hBN_card : κ ≤ #(B_N \ B_M : Set α))
    {Ps : ValidPathSeq M N B_M B_N
      (badEdges M N B_M B_N (popularityMatroid M N I B_M B_N κ hκ_reg hκ_unc hBN_card))}
    (hmax : ∀ Ps' : ValidPathSeq M N B_M B_N
      (badEdges M N B_M B_N (popularityMatroid M N I B_M B_N κ hκ_reg hκ_unc hBN_card)),
      Ps.Extends Ps' → Ps' = Ps) :
    (M ＼ badEdges M N B_M B_N (popularityMatroid M N I B_M B_N κ hκ_reg hκ_unc hBN_card)).IsBase
      ((B_M \ badEdges M N B_M B_N (popularityMatroid M N I B_M B_N κ hκ_reg hκ_unc hBN_card)) ∪
        Set.range Ps.ter) := by
  classical
  let L := popularityMatroid M N I B_M B_N κ hκ_reg hκ_unc hBN_card
  let A := badEdges M N B_M B_N L
  let B := (B_M \ A) ∪ Set.range Ps.ter
  have hB_sub : B ⊆ M.E \ A := by
    rintro x (hx | ⟨i, rfl⟩)
    · exact ⟨hBM.subset_ground hx.1, hx.2⟩
    · exact ⟨(Ps.last_mem_sdiff i).1,
        (Ps.disjoint_bad i).notMem_of_mem_left (Ps.ter_mem_listVertices i)⟩
  have hB_ind : (M ＼ A).Indep B :=
    Matroid.delete_indep_iff.mpr ⟨Ps.indep_union_ter, disjoint_sdiff_left.mono_left hB_sub⟩
  refine hB_ind.isBase_of_spanning ?_
  by_contra hnot_span
  rw [Matroid.spanning_iff_ground_subset_closure (by rwa [Matroid.delete_ground]),
    Matroid.delete_ground, not_subset] at hnot_span
  obtain ⟨e, heMA, he_not_clA⟩ := hnot_span
  have hclA_eq : (M ＼ A).closure B = M.closure B \ A := by
    rw [Matroid.delete_eq_restrict, M.restrict_closure_eq hB_sub sdiff_subset]
    ext x; simp only [mem_inter_iff, mem_sdiff]
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, M.closure_subset_ground B h.1, h.2⟩⟩
  have he_not_cl : e ∉ M.closure B := fun hcl ↦ he_not_clA (hclA_eq ▸ ⟨hcl, heMA.2⟩)
  have he_not_BM : e ∉ B_M := fun heBM ↦
    he_not_cl (M.mem_closure_of_mem' (Or.inl ⟨heBM, heMA.2⟩) heMA.1)
  let F_e := outNeighbors (auxDigraph M B_M) {e} \ A
  have hFe_sub : F_e ⊆ B_M \ A := fun x hx ↦ by
    dsimp only [F_e] at hx
    rw [mem_sdiff, outNeighbors_auxDigraph_singleton ⟨heMA.1, he_not_BM⟩] at hx
    exact ⟨(M.fundCircuit_subset_insert e B_M hx.1.1).resolve_left hx.1.2, hx.2⟩
  have he_not_Fe : e ∉ F_e := fun heFe ↦ he_not_BM (hFe_sub heFe).1
  have he_Lcl : e ∈ L.closure F_e :=
    closure_popularity_outNeighbors_sdiff_badEdges hBM ⟨heMA.1, fun h ↦ h.elim he_not_BM heMA.2⟩
  obtain ⟨K, hK_sub_ins, hK_circ, heK⟩ := (L.mem_closure_iff_exists_isCircuit he_not_Fe).mp he_Lcl
  have hK_sdiff_B : K \ {e} ⊆ B := fun z ⟨hzK, hze⟩ ↦
    Or.inl (hFe_sub ((hK_sub_ins hzK).resolve_left hze))
  have hK_not_M : ¬ M.IsCircuit K := fun hKM ↦
    he_not_cl (M.closure_subset_closure hK_sdiff_B (hKM.mem_closure_sdiff_singleton_of_mem heK))
  have hK_pop : IsPopular M N I B_M B_N κ K :=
    isPopular_of_popularityMatroid_isCircuit_not_isCircuit hκ_reg hκ_unc hBN_card hK_circ hK_not_M
  obtain ⟨-, Qs, Ds, hQs, hDs, hDs_card, hDs_circ, hDs_sub⟩ := hK_pop
  let Qs_bad := {Q ∈ Qs | ¬ Disjoint (listVertices Q) A}
  have hQs_bad_lt : #Qs_bad < κ :=
    card_bPathSystem_meet_badEdges_lt hBM hBN hBNI hκ_reg hκ_unc hJ_lt hBN_card hQs
  have hTer_bad_lt : #(pathTer Qs_bad) < κ := card_pathTer_meet_lt hQs_bad_lt
  let Ds_badA := {C ∈ Ds | ((C \ K) ∩ A).Nonempty}
  let Ds_badQ := {C ∈ Ds | ((C \ K) ∩ pathTer Qs_bad).Nonempty}
  have hDs_badA_lt : #Ds_badA < κ :=
    card_petals_inter_badEdges_lt hBM hBN hIBM hBNI hκ_reg hκ_unc hJ_lt hBN_card
      ⟨e, heK⟩ hQs hDs hDs_card hDs_circ hDs_sub
  have hDs_badQ_lt : #Ds_badQ < κ := card_petals_inter_lt_of_isDeltaSystem hDs hTer_bad_lt
  let Ds' := Ds \ (Ds_badA ∪ Ds_badQ)
  have hDs'_card : #Ds' = κ := by
    have hbad_lt : #(Ds_badA ∪ Ds_badQ : Set (Set α)) < κ :=
      (mk_union_le _ _).trans_lt (add_lt_of_lt hκ_unc.le hDs_badA_lt hDs_badQ_lt)
    exact (Cardinal.mk_sdiff_eq_left (Cardinal.aleph0_le_mk_set.mp (hDs_card ▸ hκ_unc.le))
      (hDs_card.symm ▸ hbad_lt)).trans hDs_card
  have hex_ep : ∀ C ∈ Ds', ∃ e_p ∈ C \ K,
      e_p ∉ M.closure B ∧ e_p ∉ A ∧ ∃ Q ∈ Qs \ Qs_bad, Q.getLast? = some e_p := by
    intro C hC
    have hnot_sub : ¬ C \ {e} ⊆ M.closure B := fun hsub ↦
      he_not_cl (M.closure_subset_closure_of_subset_closure hsub
        ((hDs_circ C hC.1).mem_closure_sdiff_singleton_of_mem (hDs.1 C hC.1 heK)))
    obtain ⟨e_p, he_pC, he_p_not_cl⟩ := not_subset.mp hnot_sub
    have he_pB : e_p ∉ B := fun hpB ↦
      he_p_not_cl (M.mem_closure_of_mem' hpB ((hDs_circ C hC.1).subset_ground he_pC.1))
    have he_p_notK : e_p ∉ K := fun hpK ↦ he_pB (hK_sdiff_B ⟨hpK, he_pC.2⟩)
    have hpCK : e_p ∈ C \ K := ⟨he_pC.1, he_p_notK⟩
    have hp_notA : e_p ∉ A := fun hpA ↦ hC.2 (Or.inl ⟨hC.1, e_p, hpCK, hpA⟩)
    have hp_notI : e_p ∉ I := fun hpI ↦ he_pB (Or.inl ⟨hIBM hpI, hp_notA⟩)
    have hp_ter : e_p ∈ pathTer Qs := (hDs_sub C hC.1 hpCK).resolve_left hp_notI
    obtain ⟨Q, hQ, hQlast⟩ := mem_pathTer_iff.mp hp_ter
    have hQ_good : Q ∈ Qs \ Qs_bad := ⟨hQ, fun hQbad ↦
      hC.2 (Or.inr ⟨hC.1, e_p, hpCK, mem_pathTer_iff.mpr ⟨Q, hQbad, hQlast⟩⟩)⟩
    exact ⟨e_p, hpCK, he_p_not_cl, hp_notA, Q, hQ_good, hQlast⟩
  choose eof heof_CK heof_not_cl heof_not_A Qof hQof_good hQof_last using hex_ep
  let U : Set α :=
    (⋃ j : Set.Iio Ps.len, pathEscortUnion M N B_M B_N (Ps.seq j)) ∪
      (⋃ j : Set.Iio Ps.len, M.fundCircuit (Ps.ter j) B_M)
  have hU_lt : #U < κ := by
    have hlen_lt : #(Set.range Ps.ter) < κ := by
      have h1 := card_validPathSeq_lt hBM hBN hBNI hκ_reg hκ_unc hJ_lt hBN_card Ps
      have h2 := Cardinal.mk_range_eq_of_injective Ps.ter_injective
      rw [Ordinal.cardinalMk_Iio, Cardinal.lift_lift] at h2
      rw [Ordinal.cardinalMk_Iio, Cardinal.lift_lt] at h1
      exact (Cardinal.lift_inj.mp h2).trans_lt h1
    let eqv : Set.range Ps.ter ≃ Set.Iio Ps.len :=
      (Equiv.ofInjective Ps.ter Ps.ter_injective).symm
    have hU1 : (⋃ j : Set.Iio Ps.len, pathEscortUnion M N B_M B_N (Ps.seq j)) =
        ⋃ t ∈ Set.range Ps.ter, pathEscortUnion M N B_M B_N (Ps.seq (eqv ⟨t, ‹_›⟩)) := by
      ext x; simp only [mem_iUnion, mem_range]
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨Ps.ter j, ⟨j, rfl⟩, by simpa [eqv] using hj⟩,
        fun ⟨_, ⟨j, rfl⟩, hj⟩ ↦ ⟨eqv ⟨Ps.ter j, j, rfl⟩, hj⟩⟩
    have hU2 : (⋃ j : Set.Iio Ps.len, M.fundCircuit (Ps.ter j) B_M) =
        ⋃ t ∈ Set.range Ps.ter, M.fundCircuit (Ps.ter (eqv ⟨t, ‹_›⟩)) B_M := by
      ext x; simp only [mem_iUnion, mem_range]
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨Ps.ter j, ⟨j, rfl⟩, by simpa [eqv] using hj⟩,
        fun ⟨_, ⟨j, rfl⟩, hj⟩ ↦ ⟨eqv ⟨Ps.ter j, j, rfl⟩, hj⟩⟩
    rw [show U = (⋃ j : Set.Iio Ps.len, pathEscortUnion M N B_M B_N (Ps.seq j)) ∪
      (⋃ j : Set.Iio Ps.len, M.fundCircuit (Ps.ter j) B_M) from rfl, hU1, hU2]
    refine (mk_union_le _ _).trans_lt (add_lt_of_lt hκ_unc.le ?_ ?_)
    · refine (card_biUnion_lt_iff_forall_of_isRegular hκ_reg hlen_lt).mpr fun t _ ↦ ?_
      exact ((pathEscortUnion_finite hBM hBN _).lt_aleph0.trans hκ_unc)
    · refine (card_biUnion_lt_iff_forall_of_isRegular hκ_reg hlen_lt).mpr fun t ht ↦ ?_
      let j := eqv ⟨t, ht⟩
      exact ((hBM.fundCircuit_isCircuit (Ps.last_mem_sdiff j).1
        (Ps.last_mem_sdiff j).2).finite.lt_aleph0.trans hκ_unc)
  have hex_good_C : ∃ C, ∃ hC : C ∈ Ds', Disjoint (listVertices (Qof C hC)) U := by
    by_contra! hmeet
    have hwit : ∀ C : Ds', ∃ u : U, u.1 ∈ listVertices (Qof C.1 C.2) := fun C ↦ by
      obtain ⟨u, huQ, huU⟩ := Set.not_disjoint_iff.mp (hmeet C.1 C.2)
      exact ⟨⟨u, huU⟩, huQ⟩
    choose uof huof using hwit
    have hu_inj : Function.Injective uof := fun C₁ C₂ heq ↦ by
      by_contra hne
      have hCne : C₁.1 ≠ C₂.1 := fun h ↦ hne (Subtype.ext h)
      have hQne : Qof C₁.1 C₁.2 ≠ Qof C₂.1 C₂.2 := fun hQeq ↦ by
        have h1 := hQof_last C₁.1 C₁.2; rw [hQeq, hQof_last C₂.1 C₂.2, Option.some.injEq] at h1
        exact ((isDeltaSystem_iff_pairwiseDisjoint.mp hDs).2 C₁.2.1 C₂.2.1 hCne).le_bot
          ⟨heof_CK C₁.1 C₁.2, h1 ▸ heof_CK C₂.1 C₂.2⟩
      exact (hQs.pairwiseDisjoint (hQof_good C₁.1 C₁.2).1 (hQof_good C₂.1 C₂.2).1 hQne).le_bot
        ⟨huof C₁, (congrArg Subtype.val heq) ▸ huof C₂⟩
    exact hU_lt.not_ge (hDs'_card ▸ mk_le_of_injective hu_inj)
  obtain ⟨C₀, hC₀, hdj_Q₀_U⟩ := hex_good_C
  let Q₀ := Qof C₀ hC₀
  have hQ₀_bp : IsBPath M N B_M B_N Q₀ := hQs.isBPath (hQof_good C₀ hC₀).1
  have hQ₀_A : Disjoint (listVertices Q₀) A :=
    not_not.mp fun h ↦ (hQof_good C₀ hC₀).2 ⟨(hQof_good C₀ hC₀).1, h⟩
  obtain ⟨Q₁, hQ₁_dir, hQ₁_sf, hQ₁_head, hQ₁_last, hQ₁_sub⟩ :=
    exists_shortcutFree_subpath hQ₀_bp.isDirPath
  have hQ₁_bp : IsBPath M N B_M B_N Q₁ :=
    ⟨hQ₁_dir, let ⟨x, hx, hh⟩ := hQ₀_bp.2; ⟨x, hx, hQ₁_head.trans hh⟩⟩
  have hQ₁_A : Disjoint (listVertices Q₁) A := hQ₀_A.mono_left hQ₁_sub
  have hQ₁_U : Disjoint (listVertices Q₁) U := hdj_Q₀_U.mono_left hQ₁_sub
  have hex_k : ∃ k : ℕ, ∃ hk : k < Q₁.length, Q₁[k] ∉ M.closure B := by
    have hlen_pos : 0 < Q₁.length := List.length_pos_iff_ne_nil.mpr hQ₁_bp.nonempty
    refine ⟨Q₁.length - 1, Nat.sub_lt hlen_pos Nat.one_pos, ?_⟩
    have hlast_eq : Q₁[Q₁.length - 1] = eof C₀ hC₀ := by
      have h1 := List.getLast?_eq_some_getLast hQ₁_bp.nonempty
      rw [hQ₁_last, hQof_last C₀ hC₀, Option.some.injEq, List.getLast_eq_getElem] at h1
      exact h1.symm
    rw [hlast_eq]; exact heof_not_cl C₀ hC₀
  let k : ℕ := Nat.find hex_k
  obtain ⟨hk_lt, hk_not_cl⟩ := Nat.find_spec hex_k
  let P_new : List α := Q₁.take (k + 1)
  have hP_bp : IsBPath M N B_M B_N P_new := hQ₁_bp.take_succ k
  have hP_sf : ShortcutFree (pairDigraph M N B_M B_N) P_new := shortcutFree_take_succ hQ₁_sf k
  have hP_last_eq : P_new.getLast hP_bp.nonempty = Q₁[k] :=
    getLast_take_succ_eq hk_lt hP_bp.nonempty
  have hP_last_mem_V : P_new.getLast hP_bp.nonempty ∈ listVertices Q₁ := by
    rw [hP_last_eq, mem_listVertices_iff]; exact List.getElem_mem hk_lt
  have hP_last_not_A : P_new.getLast hP_bp.nonempty ∉ A := hQ₁_A.notMem_of_mem_left hP_last_mem_V
  have hP_last_E : P_new.getLast hP_bp.nonempty ∈ M.E :=
    hQ₁_bp.listVertices_subset_ground hE hBM.subset_ground hBN.subset_ground hP_last_mem_V
  have hP_last_sdiff : P_new.getLast hP_bp.nonempty ∈ M.E \ B_M := by
    refine ⟨hP_last_E, fun hBM' ↦ hk_not_cl ?_⟩
    rw [← hP_last_eq]
    exact M.mem_closure_of_mem' (Or.inl ⟨hBM', hP_last_not_A⟩) hP_last_E
  have hP_ind : M.Indep (insert (P_new.getLast hP_bp.nonempty) B) := by
    have hB_ind_M : M.Indep B := Ps.indep_union_ter
    rw [hB_ind_M.insert_indep_iff_of_notMem
      (fun h ↦ hk_not_cl (hP_last_eq ▸ M.mem_closure_of_mem' h hP_last_E))]
    exact ⟨hP_last_sdiff.1, hP_last_eq ▸ hk_not_cl⟩
  have hP_A : Disjoint (listVertices P_new) A := hQ₁_A.mono_left (listVertices_take_subset Q₁ _)
  have hP_U : Disjoint (listVertices P_new) U := hQ₁_U.mono_left (listVertices_take_subset Q₁ _)
  have hP_esc : ∀ j : Set.Iio Ps.len,
      Disjoint (listVertices P_new) (pathEscortUnion M N B_M B_N (Ps.seq j)) := fun j ↦
    hP_U.mono_right (subset_union_of_subset_left
      (subset_iUnion (fun i : Set.Iio Ps.len ↦ pathEscortUnion M N B_M B_N (Ps.seq i)) j) _)
  have hP_fc : ∀ j : Set.Iio Ps.len,
      Disjoint (listVertices P_new) (M.fundCircuit (Ps.ter j) B_M) := fun j ↦
    hP_U.mono_right (subset_union_of_subset_right
      (subset_iUnion (fun i : Set.Iio Ps.len ↦ M.fundCircuit (Ps.ter i) B_M) j) _)
  have hP_tail : ∀ a ∈ listArcs P_new ∩ auxDigraph M B_M, a.1 ∈ M.closure B := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := mem_listArcs_iff_exists_index.mp ha.1
    rw [List.length_take_of_le (Nat.succ_le_of_lt hk_lt)] at hi
    rw [List.getElem_take]
    have hi_k : i < k := by omega
    by_contra hi_not_cl
    exact Nat.find_min hex_k hi_k ⟨lt_trans hi_k hk_lt, hi_not_cl⟩
  let Ps' := Ps.snoc P_new hP_bp hP_sf hP_last_sdiff hP_ind hP_A hP_esc hP_fc hP_tail
  exact Ps.snoc_ne_self P_new hP_bp hP_sf hP_last_sdiff hP_ind hP_A hP_esc hP_fc hP_tail
    (hmax Ps' (Ps.extends_snoc P_new hP_bp hP_sf hP_last_sdiff hP_ind hP_A hP_esc hP_fc hP_tail))

/-- Along any valid path sequence disjoint from `A`, `B_N ∩ A = B_N' ∩ A`. -/
theorem applyArcsRight_seq_inter_badEdges {A : Set α}
    (Ps : ValidPathSeq M N B_M B_N A) :
    B_N ∩ A = applyArcsRight N B_N (⋃ i : Set.Iio Ps.len, listArcs (Ps.seq i)) ∩ A := by
  ext x; simp only [mem_inter_iff, applyArcsRight_def, applyArcsLeft_def, mem_union, mem_sdiff,
    mem_image, mem_revDigraph_iff, mem_iUnion]
  refine and_congr_left fun hxA ↦ ⟨fun hxBN ↦ Or.inl ⟨hxBN, ?_⟩, ?_⟩
  · rintro ⟨a, ⟨⟨i, ha⟩, _⟩, rfl⟩
    exact (Ps.disjoint_bad i).notMem_of_mem_left (listArcs_subset_vertices ha).1 hxA
  · rintro (⟨hxBN, -⟩ | ⟨a, ⟨⟨i, ha⟩, _⟩, rfl⟩)
    · exact hxBN
    · exact False.elim ((Ps.disjoint_bad i).notMem_of_mem_left (listArcs_subset_vertices ha).2 hxA)

/-- Along any valid path sequence avoiding `badEdges`, `(B_M' \ A) ∪ ter(𝒫) ⊆ B_N'`. -/
theorem hindranceSet_subset_applyArcsRight {L : Matroid α}
    (Ps : ValidPathSeq M N B_M B_N
      (badEdges M N B_M B_N L)) :
    let A := badEdges M N B_M B_N L
    let arcsP := ⋃ i : Set.Iio Ps.len, listArcs (Ps.seq i)
    ((applyArcsLeft M B_M arcsP \ A) ∪ Set.range Ps.ter) ⊆ applyArcsRight N B_N arcsP := by
  intro A arcsP x hx
  rcases hx with ⟨hxBM', hxA⟩ | ⟨i, rfl⟩
  · by_cases hxBM : x ∈ B_M
    · have hxBN : x ∈ B_N := by
        by_contra hxBN; exact hxA (sdiff_right_subset_badEdges M N B_M B_N L ⟨hxBM, hxBN⟩)
      have hx_not_delM : x ∉ Prod.snd '' (arcsP ∩ auxDigraph M B_M) := by
        rcases hxBM' with ⟨-, hnot⟩ | ⟨a, ⟨_, haM⟩, rfl⟩
        · exact hnot
        · exact False.elim (haM.1.2 hxBM)
      refine Or.inl ⟨hxBN, ?_⟩
      rintro ⟨a, ⟨ha_rev, haN⟩, rfl⟩
      rw [mem_revDigraph_iff, mem_iUnion] at ha_rev
      obtain ⟨i, ha_i⟩ := ha_rev
      have hnot_head : ∀ hne, (Ps.seq i).head hne ≠ a.2 := fun hne heq ↦
        ((Ps.isBPath i).head_mem).2 (heq.symm ▸ hxBM)
      obtain ⟨k, hk, heq⟩ := mem_listArcs_iff_exists_index.mp ha_i
      have hfst : (Ps.seq i)[k] = a.2 := (congrArg Prod.fst heq).symm
      cases k with
      | zero =>
        exact hnot_head (Ps.isBPath i).nonempty ((List.head_eq_getElem _).trans hfst)
      | succ m =>
        have harc_prev : ((Ps.seq i)[m], (Ps.seq i)[m + 1]) ∈ listArcs (Ps.seq i) :=
          mem_listArcs_iff_exists_index.mpr ⟨m, by omega, rfl⟩
        have hpair := (Ps.isBPath i).isDirPath.arc_mem harc_prev
        rw [hfst] at hpair harc_prev
        rcases mem_pairDigraph_iff_mem.mp hpair with haM | haN'
        · exact hx_not_delM ⟨((Ps.seq i)[m], a.2), ⟨mem_iUnion.mpr ⟨i, harc_prev⟩, haM⟩, rfl⟩
        · exact haN'.1.2 hxBN
    · have hx_addM : x ∈ Prod.fst '' (arcsP ∩ auxDigraph M B_M) :=
        hxBM'.resolve_left fun h ↦ hxBM h.1
      obtain ⟨a, ⟨ha_arcs, haM⟩, rfl⟩ := hx_addM
      obtain ⟨i, ha_i⟩ := mem_iUnion.mp ha_arcs
      obtain ⟨k, hk, heq⟩ := mem_listArcs_iff_exists_index.mp ha_i
      have hfst : (Ps.seq i)[k] = a.1 := (congrArg Prod.fst heq).symm
      cases k with
      | zero =>
        have hhead_eq : (Ps.seq i).head (Ps.isBPath i).nonempty = a.1 :=
          (List.head_eq_getElem _).trans hfst
        have hxBN : a.1 ∈ B_N := hhead_eq ▸ ((Ps.isBPath i).head_mem).1
        refine Or.inl ⟨hxBN, ?_⟩
        rintro ⟨b, ⟨hb_rev, hbN⟩, hb_eq⟩
        rw [mem_revDigraph_iff, mem_iUnion] at hb_rev
        obtain ⟨j, hb_j⟩ := hb_rev
        have hb2_V : b.2 ∈ listVertices (Ps.seq j) := (listArcs_subset_vertices hb_j).1
        have hji : j = i := by
          by_contra hne
          exact (Ps.pairwiseDisjoint_listVertices (mem_univ j) (mem_univ i) hne).le_bot
            ⟨hb2_V, hb_eq ▸ (listArcs_subset_vertices ha_i).1⟩
        subst hji
        obtain ⟨m, hm, heqb⟩ := mem_listArcs_iff_exists_index.mp hb_j
        have hm0_eq : (Ps.seq j)[(⟨m, by omega⟩ : Fin (Ps.seq j).length)] =
            (Ps.seq j)[(⟨0, by omega⟩ : Fin (Ps.seq j).length)] :=
          (congrArg Prod.fst heqb.symm).trans (hb_eq.trans hfst.symm)
        have hm0 : m = 0 := congrArg Fin.val
          ((List.nodup_iff_injective_getElem.mp (Ps.isBPath j).nodup) hm0_eq)
        subst hm0
        have hb1_eq : b.1 = a.2 :=
          (congrArg Prod.snd heqb).trans (congrArg Prod.snd heq.symm)
        have ha2_BM : a.2 ∈ B_M :=
          (M.fundCircuit_subset_insert a.1 B_M haM.2.1).resolve_left haM.2.2
        have ha2_not_A : a.2 ∉ A :=
          (Ps.disjoint_bad j).notMem_of_mem_left (listArcs_subset_vertices ha_i).2
        have ha2_BN : a.2 ∈ B_N := by
          by_contra ha2_not_BN
          exact ha2_not_A (sdiff_right_subset_badEdges M N B_M B_N L ⟨ha2_BM, ha2_not_BN⟩)
        exact hbN.1.2 (hb1_eq ▸ ha2_BN)
      | succ m =>
        have harc_prev : ((Ps.seq i)[m], (Ps.seq i)[m + 1]) ∈ listArcs (Ps.seq i) :=
          mem_listArcs_iff_exists_index.mpr ⟨m, by omega, rfl⟩
        have hpair := (Ps.isBPath i).isDirPath.arc_mem harc_prev
        rw [hfst] at hpair harc_prev
        rcases mem_pairDigraph_iff_mem.mp hpair with haM' | haN'
        · exact False.elim
            (hxBM ((M.fundCircuit_subset_insert _ B_M haM'.2.1).resolve_left haM'.2.2))
        · exact Or.inr ⟨(a.1, (Ps.seq i)[m]),
            ⟨mem_revDigraph_iff.mpr (mem_iUnion.mpr ⟨i, harc_prev⟩), haN'⟩, rfl⟩
  · have hlen_pos : 0 < (Ps.seq i).length :=
      List.length_pos_iff_ne_nil.mpr (Ps.isBPath i).nonempty
    rcases Nat.eq_zero_or_pos ((Ps.seq i).length - 1) with hzero | hpos
    · have hlen1 : (Ps.seq i).length = 1 := by omega
      have hter_head : Ps.ter i = (Ps.seq i).head (Ps.isBPath i).nonempty := by
        rw [ValidPathSeq.ter_def, List.getLast_eq_getElem, List.head_eq_getElem]
        congr 1
      have hter_BN : Ps.ter i ∈ B_N := hter_head ▸ ((Ps.isBPath i).head_mem).1
      refine Or.inl ⟨hter_BN, ?_⟩
      rintro ⟨b, ⟨hb_rev, _⟩, hb_eq⟩
      rw [mem_revDigraph_iff, mem_iUnion] at hb_rev
      obtain ⟨j, hb_j⟩ := hb_rev
      have hb2_V : b.2 ∈ listVertices (Ps.seq j) := (listArcs_subset_vertices hb_j).1
      have hji : j = i := by
        by_contra hne
        exact (Ps.pairwiseDisjoint_listVertices (mem_univ j) (mem_univ i) hne).le_bot
          ⟨hb2_V, hb_eq ▸ Ps.ter_mem_listVertices i⟩
      subst hji
      obtain ⟨k, hk, _⟩ := mem_listArcs_iff_exists_index.mp hb_j
      omega
    · let m := (Ps.seq i).length - 2
      have hm : m + 1 < (Ps.seq i).length := by omega
      have harc : ((Ps.seq i)[m], (Ps.seq i)[m + 1]) ∈ listArcs (Ps.seq i) :=
        mem_listArcs_iff_exists_index.mpr ⟨m, hm, rfl⟩
      have hlast_eq : (Ps.seq i)[m + 1] = Ps.ter i := by
        rw [ValidPathSeq.ter_def, List.getLast_eq_getElem]; congr 1; omega
      have hpair := (Ps.isBPath i).isDirPath.arc_mem harc
      rw [hlast_eq] at hpair harc
      rcases mem_pairDigraph_iff_mem.mp hpair with haM | haN
      · exact False.elim ((Ps.last_mem_sdiff i).2
          ((M.fundCircuit_subset_insert _ B_M haM.2.1).resolve_left haM.2.2))
      · exact Or.inr ⟨(Ps.ter i, (Ps.seq i)[m]),
          ⟨mem_revDigraph_iff.mpr (mem_iUnion.mpr ⟨i, harc⟩), haN⟩, rfl⟩

/-- Along any valid path sequence avoiding `badEdges`, `(B_M' \ A) ∪ ter(𝒫)` is independent in
`N ／ A`. -/
theorem contract_badEdges_indep_hindranceSet [M.Finitary] [N.Finitary] {L : Matroid α}
    (hE : M.E = N.E) (hBM : M.IsBase B_M) (hBN : N.IsBase B_N)
    (Ps : ValidPathSeq M N B_M B_N
      (badEdges M N B_M B_N L)) :
    let A := badEdges M N B_M B_N L
    let arcsP := ⋃ i : Set.Iio Ps.len, listArcs (Ps.seq i)
    (N ／ A).Indep ((applyArcsLeft M B_M arcsP \ A) ∪ Set.range Ps.ter) := by
  intro A arcsP
  let HStar := (applyArcsLeft M B_M arcsP \ A) ∪ Set.range Ps.ter
  let B_N' := applyArcsRight N B_N arcsP
  have hBN' : N.IsBase B_N' :=
    (isBase_applyArcs_seq hBM hBN Ps.seq (fun i ↦ ⟨(Ps.isBPath i).isDirPath, Ps.shortcutFree i⟩)
      Ps.disjoint_escort).2
  have hH_sub : HStar ⊆ B_N' := hindranceSet_subset_applyArcsRight Ps
  have hH_dj : Disjoint HStar A := by
    refine Set.disjoint_union_left.mpr ⟨disjoint_sdiff_left, Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨i, rfl⟩ hxA
    exact (Ps.disjoint_bad i).notMem_of_mem_left (Ps.ter_mem_listVertices i) hxA
  have hbasis : N.IsBasis (B_N' ∩ A) A := by
    have h1 := isBasis_right_inter_badEdges (L := L) hE hBM.subset_ground hBN
    rwa [applyArcsRight_seq_inter_badEdges Ps] at h1
  rw [hbasis.contract_indep_iff]
  exact ⟨hBN'.indep.subset (union_subset hH_sub inter_subset_left), hH_dj.symm⟩

/-- Along any valid path sequence avoiding `badEdges` in the regular-reduction setting,
`(B_M' \ A) ∪ ter(𝒫)` does not span `N ／ A`. -/
theorem not_contract_badEdges_spanning_hindranceSet [M.Finitary] [N.Finitary]
    (hE : M.E = N.E) (hBM : M.IsBase B_M) (hBN : N.IsBase B_N) (hBNI : B_M ∩ B_N ⊆ I)
    (hκ_reg : κ.IsRegular) (hκ_unc : ℵ₀ < κ)
    (hJ_lt : #(B_M \ B_N : Set α) < κ) (hBN_card : κ ≤ #(B_N \ B_M : Set α))
    (Ps : ValidPathSeq M N B_M B_N
      (badEdges M N B_M B_N (popularityMatroid M N I B_M B_N κ hκ_reg hκ_unc hBN_card))) :
    let L := popularityMatroid M N I B_M B_N κ hκ_reg hκ_unc hBN_card
    let A := badEdges M N B_M B_N L
    let arcsP := ⋃ i : Set.Iio Ps.len, listArcs (Ps.seq i)
    ¬ (N ／ A).Spanning ((applyArcsLeft M B_M arcsP \ A) ∪ Set.range Ps.ter) := by
  intro L A arcsP hspan
  let HStar := (applyArcsLeft M B_M arcsP \ A) ∪ Set.range Ps.ter
  let B_N' := applyArcsRight N B_N arcsP
  have hH_sub : HStar ⊆ B_N' := hindranceSet_subset_applyArcsRight Ps
  have hBN' : N.IsBase B_N' :=
    (isBase_applyArcs_seq hBM hBN Ps.seq (fun i ↦ ⟨(Ps.isBPath i).isDirPath, Ps.shortcutFree i⟩)
      Ps.disjoint_escort).2
  let heads : Set α :=
    Set.range fun i : Set.Iio Ps.len ↦ (Ps.seq i).head (Ps.isBPath i).nonempty
  have hheads_lt : #heads < κ := by
    have hlen_lt : #(Set.range Ps.ter) < κ := by
      have h1 := card_validPathSeq_lt hBM hBN hBNI hκ_reg hκ_unc hJ_lt hBN_card Ps
      have h2 := Cardinal.mk_range_eq_of_injective Ps.ter_injective
      rw [Ordinal.cardinalMk_Iio, Cardinal.lift_lift] at h2
      rw [Ordinal.cardinalMk_Iio, Cardinal.lift_lt] at h1
      exact (Cardinal.lift_inj.mp h2).trans_lt h1
    let g : heads → Set.range Ps.ter := fun x ↦ ⟨Ps.ter x.2.choose, x.2.choose, rfl⟩
    have hg_inj : Function.Injective g := fun x₁ x₂ heq ↦ by
      have hi : x₁.2.choose = x₂.2.choose := Ps.ter_injective (congrArg Subtype.val heq)
      exact Subtype.ext (x₁.2.choose_spec.symm.trans (by rw [hi]; exact x₂.2.choose_spec))
    exact (mk_le_of_injective hg_inj).trans_lt hlen_lt
  have hA_lt : #((B_N \ B_M) ∩ A : Set α) < κ :=
    card_inter_badEdges_lt_of_sdiff hBM hBN hBNI hκ_reg hκ_unc hJ_lt hBN_card
  let bad_sub := ((B_N \ B_M) ∩ A) ∪ heads
  have hbad_lt : #bad_sub < κ := (mk_union_le _ _).trans_lt (add_lt_of_lt hκ_unc.le hA_lt hheads_lt)
  have hJ_nonempty : ((B_N \ B_M) \ bad_sub).Nonempty := by
    by_contra! hem
    have hsub : B_N \ B_M ⊆ bad_sub := Set.sdiff_eq_empty.mp hem
    exact hbad_lt.not_ge (hBN_card.trans (mk_le_mk_of_subset hsub))
  obtain ⟨w, hw_sdiff, hw_not_bad⟩ := hJ_nonempty
  have hw_not_A : w ∉ A := fun hwA ↦ hw_not_bad (Or.inl ⟨hw_sdiff, hwA⟩)
  have hw_not_heads : w ∉ heads := fun hwh ↦ hw_not_bad (Or.inr hwh)
  have hw_not_V : ∀ i : Set.Iio Ps.len, w ∉ listVertices (Ps.seq i) := by
    intro i hwV
    obtain ⟨k, hk, hwk⟩ := List.mem_iff_getElem.mp (mem_listVertices_iff.mp hwV)
    cases k with
    | zero =>
      exact hw_not_heads ⟨i, (List.head_eq_getElem _).trans hwk⟩
    | succ m =>
      have harc : ((Ps.seq i)[m], (Ps.seq i)[m + 1]) ∈ listArcs (Ps.seq i) :=
        mem_listArcs_iff_exists_index.mpr ⟨m, hk, rfl⟩
      have hpair := (Ps.isBPath i).isDirPath.arc_mem harc
      rw [hwk] at hpair
      rcases mem_pairDigraph_iff_mem.mp hpair with haM | haN
      · exact hw_sdiff.2 ((M.fundCircuit_subset_insert _ B_M haM.2.1).resolve_left haM.2.2)
      · exact haN.1.2 hw_sdiff.1
  have hw_BN' : w ∈ B_N' := by
    refine Or.inl ⟨hw_sdiff.1, ?_⟩
    rintro ⟨a, ⟨ha_rev, _⟩, rfl⟩
    rw [mem_revDigraph_iff, mem_iUnion] at ha_rev
    obtain ⟨i, ha_i⟩ := ha_rev
    exact hw_not_V i (listArcs_subset_vertices ha_i).1
  have hw_not_H : w ∉ HStar := by
    rintro (⟨hwBM', _⟩ | ⟨i, hwi⟩)
    · rcases hwBM' with ⟨hwBM, -⟩ | ⟨a, ⟨ha_arcs, _⟩, rfl⟩
      · exact hw_sdiff.2 hwBM
      · obtain ⟨i, ha_i⟩ := mem_iUnion.mp ha_arcs
        exact hw_not_V i (listArcs_subset_vertices ha_i).1
    · exact hw_not_V i (hwi ▸ Ps.ter_mem_listVertices i)
  have hsp' := (Matroid.contract_spanning_iff'.mp hspan).1
  have hcl_sub : HStar ∪ (A ∩ N.E) ⊆ N.closure (B_N' \ {w}) := by
    refine union_subset ?_ ?_
    · intro x hxH
      have hxBN' : x ∈ B_N' := hH_sub hxH
      exact N.mem_closure_of_mem' ⟨hxBN', fun hxw ↦ hw_not_H (hxw ▸ hxH)⟩
        (hBN'.subset_ground hxBN')
    · have hA_cl : A ⊆ N.closure (B_N' \ {w}) := by
        refine (badEdges_subset_closure_right (L := L) hE hBM.subset_ground hBN).trans
          (N.closure_subset_closure fun x hx ↦ ?_)
        have hx' : x ∈ B_N' ∩ A := (applyArcsRight_seq_inter_badEdges Ps) ▸ ⟨hx.2, hx.1⟩
        exact ⟨hx'.1, fun hxw ↦ hw_not_A (hxw ▸ hx'.2)⟩
      exact inter_subset_left.trans hA_cl
  have hw_cl : w ∈ N.closure (B_N' \ {w}) :=
    N.closure_subset_closure_of_subset_closure hcl_sub
      (hsp'.closure_eq.symm.subset (hBN'.subset_ground hw_BN'))
  exact hBN'.indep.notMem_closure_sdiff_of_mem hw_BN' hw_cl

private lemma exists_finset_basis_exchange_step (hBM : M.IsBase B_M)
    {A : Set α} {T : Set α} (hT_fin : T.Finite) (hT_sub : T ⊆ M.E \ B_M)
    (hind : M.Indep ((B_M \ A) ∪ T)) (f_keep : α)
    (hf_avoid : ∀ t ∈ T, f_keep ∉ M.fundCircuit t B_M) :
    ∃ B' : Set α, M.IsBase B' ∧ (B_M \ A) ∪ T ⊆ B' ∧ B' \ B_M ⊆ T ∧
      (∀ x ∈ M.E \ B', M.fundCircuit x B' ⊆ M.fundCircuit x B_M ∪ ⋃ t ∈ T, M.fundCircuit t B_M) ∧
      ∀ e ∈ M.E \ B_M, e ∉ T → f_keep ∈ M.fundCircuit e B_M →
        e ∈ M.E \ B' ∧ f_keep ∈ M.fundCircuit e B' := by
  induction T, hT_fin using Set.Finite.induction_on with
  | empty =>
    refine ⟨B_M, hBM, by simp, by simp, fun x _ ↦ by simp, fun e he _ hf ↦ ⟨he, hf⟩⟩
  | @insert t T' ht_not _ ih =>
    obtain ⟨B₁, hB₁, hB₁_sub, hB₁_sdiff, hB₁_fc, hB₁_keep⟩ :=
      ih ((subset_insert t T').trans hT_sub)
        (hind.subset (union_subset_union_right _ (subset_insert t T')))
        (fun s hs ↦ hf_avoid s (mem_insert_of_mem t hs))
    have ht_E : t ∈ M.E := (hT_sub (mem_insert t T')).1
    have ht_not_BM : t ∉ B_M := (hT_sub (mem_insert t T')).2
    have ht_not_B₁ : t ∉ B₁ := fun htB₁ ↦ ht_not (hB₁_sdiff ⟨htB₁, ht_not_BM⟩)
    have hnot_sub_T : ¬ M.fundCircuit t B₁ ⊆ (B_M \ A) ∪ insert t T' := fun h ↦
      (hB₁.fundCircuit_isCircuit ht_E ht_not_B₁).not_indep (hind.subset h)
    obtain ⟨f, hf_C, hf_not⟩ := not_subset.mp hnot_sub_T
    have hft : f ≠ t := fun h ↦ hf_not (Or.inr (h ▸ mem_insert t T'))
    have hf_B₁ : f ∈ B₁ := (M.fundCircuit_subset_insert t B₁ hf_C).resolve_left hft
    have hf_not_T' : f ∉ T' := fun hfT' ↦ hf_not (Or.inr (mem_insert_of_mem t hfT'))
    have hf_BM : f ∈ B_M := by
      by_contra hfBM; exact hf_not_T' (hB₁_sdiff ⟨hf_B₁, hfBM⟩)
    have hf_A : f ∈ A := by
      by_contra hfA; exact hf_not (Or.inl ⟨hf_BM, hfA⟩)
    let B₂ := insert t (B₁ \ {f})
    have hB₂ : M.IsBase B₂ := by
      have hcl : t ∈ M.closure B₁ := hB₁.closure_eq ▸ ht_E
      have hind_t : M.Indep (insert t B₁ \ {f}) :=
        (hB₁.indep.mem_fundCircuit_iff hcl ht_not_B₁).mp hf_C
      dsimp only [B₂]; rw [insert_sdiff_singleton_comm hft.symm]
      exact hB₁.exchange_isBase_of_indep' hf_B₁ ht_not_B₁ hind_t
    have hB₂_sub : (B_M \ A) ∪ insert t T' ⊆ B₂ := by
      rintro z (hzBA | hzt)
      · exact Or.inr ⟨hB₁_sub (Or.inl hzBA), fun hzf ↦ hf_not (Or.inl (hzf ▸ hzBA))⟩
      · rcases hzt with rfl | hzT'
        · exact Or.inl rfl
        · exact Or.inr ⟨hB₁_sub (Or.inr hzT'), fun hzf ↦ hf_not_T' (hzf ▸ hzT')⟩
    have hB₂_sdiff : B₂ \ B_M ⊆ insert t T' := by
      rintro z ⟨hzt | ⟨hzB₁, _⟩, hzBM⟩
      · exact hzt ▸ mem_insert t T'
      · exact mem_insert_of_mem t (hB₁_sdiff ⟨hzB₁, hzBM⟩)
    have ht_fc_sub : M.fundCircuit t B₁ ⊆ M.fundCircuit t B_M ∪ ⋃ s ∈ T', M.fundCircuit s B_M :=
      hB₁_fc t ⟨ht_E, ht_not_B₁⟩
    have hf_not_tB₁ : f_keep ∉ M.fundCircuit t B₁ := by
      intro hmem; rcases ht_fc_sub hmem with h1 | h2
      · exact hf_avoid t (mem_insert t T') h1
      · obtain ⟨s, hsT', hs⟩ := mem_iUnion₂.mp h2
        exact hf_avoid s (mem_insert_of_mem t hsT') hs
    have hB₂_fc : ∀ x ∈ M.E \ B₂,
        M.fundCircuit x B₂ ⊆ M.fundCircuit x B_M ∪ ⋃ s ∈ insert t T', M.fundCircuit s B_M := by
      intro x hx
      have hU_sub : M.fundCircuit x B_M ∪ ⋃ s ∈ T', M.fundCircuit s B_M ⊆
          M.fundCircuit x B_M ∪ ⋃ s ∈ insert t T', M.fundCircuit s B_M :=
        union_subset_union_right _ (biUnion_subset_biUnion_left (subset_insert t T'))
      have ht_U_sub : M.fundCircuit t B₁ ⊆
          M.fundCircuit x B_M ∪ ⋃ s ∈ insert t T', M.fundCircuit s B_M :=
        ht_fc_sub.trans (union_subset
          (subset_union_of_subset_right
            (subset_biUnion_of_mem (u := fun s ↦ M.fundCircuit s B_M) (mem_insert t T')) _)
          (subset_union_of_subset_right (biUnion_subset_biUnion_left (subset_insert t T')) _))
      by_cases hxf : x = f
      · subst hxf
        have heq_ins : insert x B₂ = insert t B₁ := by
          ext z; simp only [B₂, mem_insert_iff, mem_sdiff, mem_singleton_iff]
          by_cases hzx : z = x <;> by_cases hzt : z = t <;> simp [hzx, hzt, hf_B₁]
        have hfc_eq : M.fundCircuit x B₂ = M.fundCircuit t B₁ :=
          ((hB₁.fundCircuit_isCircuit ht_E ht_not_B₁).eq_fundCircuit_of_subset hB₂.indep
            (heq_ins ▸ M.fundCircuit_subset_insert t B₁)).symm
        rw [hfc_eq]; exact ht_U_sub
      · have hxB₁ : x ∉ B₁ := fun hxB₁ ↦ hx.2 (Or.inr ⟨hxB₁, hxf⟩)
        have hxt : x ≠ t := fun hxt ↦ hx.2 (Or.inl hxt)
        by_cases hfx : f ∈ M.fundCircuit x B₁
        · obtain ⟨-, -, hex⟩ := fundCircuit_exchange hB₁ ht_E ht_not_B₁ hx.1 hxB₁ hxt.symm hf_C hfx
          exact hex.trans (sdiff_subset.trans (union_subset ht_U_sub
            ((hB₁_fc x ⟨hx.1, hxB₁⟩).trans hU_sub)))
        · have hsub_ins : M.fundCircuit x B₁ ⊆ insert x B₂ := fun z hz ↦ by
            rcases M.fundCircuit_subset_insert x B₁ hz with rfl | hzB₁
            · exact mem_insert _ _
            · exact mem_insert_of_mem _ (Or.inr ⟨hzB₁, fun hzf ↦ hfx (hzf ▸ hz)⟩)
          have hfc_eq := (hB₁.fundCircuit_isCircuit hx.1 hxB₁).eq_fundCircuit_of_subset
            hB₂.indep hsub_ins
          rw [← hfc_eq]; exact (hB₁_fc x ⟨hx.1, hxB₁⟩).trans hU_sub
    refine ⟨B₂, hB₂, hB₂_sub, hB₂_sdiff, hB₂_fc, fun e he he_not_T hf_e ↦ ?_⟩
    obtain ⟨he_B₁, hf_eB₁⟩ := hB₁_keep e he (fun h ↦ he_not_T (mem_insert_of_mem t h)) hf_e
    have het : e ≠ t := fun h ↦ he_not_T (h ▸ mem_insert t T')
    have he_not_B₂ : e ∉ B₂ := fun h ↦ h.elim het (fun h' ↦ he_B₁.2 h'.1)
    refine ⟨⟨he.1, he_not_B₂⟩, ?_⟩
    by_cases hfe : f ∈ M.fundCircuit e B₁
    · obtain ⟨-, hsymm, -⟩ :=
        fundCircuit_exchange hB₁ ht_E ht_not_B₁ he.1 he_B₁.2 het.symm hf_C hfe
      exact hsymm (Or.inr ⟨hf_eB₁, hf_not_tB₁⟩)
    · have hsub_ins : M.fundCircuit e B₁ ⊆ insert e B₂ := fun z hz ↦ by
        rcases M.fundCircuit_subset_insert e B₁ hz with rfl | hzB₁
        · exact mem_insert _ _
        · exact mem_insert_of_mem _ (Or.inr ⟨hzB₁, fun hzf ↦ hfe (hzf ▸ hz)⟩)
      have hfc_eq := (hB₁.fundCircuit_isCircuit he.1 he_B₁.2).eq_fundCircuit_of_subset
        hB₂.indep hsub_ins
      rwa [← hfc_eq]

private noncomputable def trimHead (M : Matroid α) (B_M : Set α) : List α → List α
  | u :: v :: rest =>
    @ite _ ((u, v) ∈ auxDigraph M B_M) (Classical.propDecidable _)
      (u :: v :: rest) (v :: rest)
  | P => P

private lemma trimHead_vertices_subset (M : Matroid α) (B_M : Set α) (P : List α) :
    listVertices (trimHead M B_M P) ⊆ listVertices P := by
  intro x hx
  cases P with
  | nil => exact hx
  | cons u rest =>
    cases rest with
    | nil => exact hx
    | cons v vs =>
      simp only [trimHead] at hx
      split_ifs at hx with huv
      · exact hx
      · exact List.mem_cons_of_mem u hx

private lemma trimHead_arcs_subset (M : Matroid α) (B_M : Set α) (P : List α) :
    listArcs (trimHead M B_M P) ⊆ listArcs P := by
  intro a ha
  cases P with
  | nil => exact ha
  | cons u rest =>
    cases rest with
    | nil => exact ha
    | cons v vs =>
      simp only [trimHead] at ha
      split_ifs at ha with huv
      · exact ha
      · exact List.mem_cons_of_mem (u, v) ha

private lemma trimHead_arcs_inter_auxDigraph (M : Matroid α) (B_M : Set α) (P : List α) :
    listArcs (trimHead M B_M P) ∩ auxDigraph M B_M = listArcs P ∩ auxDigraph M B_M := by
  ext a
  refine ⟨fun ⟨ha, haM⟩ ↦ ⟨trimHead_arcs_subset M B_M P ha, haM⟩, fun ⟨ha, haM⟩ ↦ ⟨?_, haM⟩⟩
  cases P with
  | nil => exact ha
  | cons u rest =>
    cases rest with
    | nil => exact ha
    | cons v vs =>
      simp only [trimHead]
      split_ifs with huv
      · exact ha
      · rcases List.mem_cons.mp ha with rfl | htail
        · exact (huv haM).elim
        · exact htail

private lemma trimHead_dir_shortcutFree {M N : Matroid α} {B_M B_N : Set α} {P : List α}
    (hdir : IsDirPath (pairDigraph M N B_M B_N) P)
    (hsf : ShortcutFree (pairDigraph M N B_M B_N) P) :
    IsDirPath (pairDigraph M N B_M B_N) (trimHead M B_M P) ∧
      ShortcutFree (pairDigraph M N B_M B_N) (trimHead M B_M P) := by
  cases P with
  | nil => exact (hdir.nonempty rfl).elim
  | cons u rest =>
    cases rest with
    | nil => exact ⟨hdir, hsf⟩
    | cons v vs =>
      simp only [trimHead]
      split_ifs with huv
      · exact ⟨hdir, hsf⟩
      · exact ⟨hdir.tail (List.cons_ne_nil v vs), hsf.tail⟩

private lemma trimHead_getLast_eq {M : Matroid α} {B_M : Set α} {P : List α}
    (hne : P ≠ []) (hne' : trimHead M B_M P ≠ []) :
    (trimHead M B_M P).getLast hne' = P.getLast hne := by
  cases P with
  | nil => exact (hne rfl).elim
  | cons u rest =>
    cases rest with
    | nil => rfl
    | cons v vs =>
      simp only [trimHead] at hne' ⊢
      split_ifs with huv
      · rfl
      · rfl

private lemma trimHead_first_arc_mem_auxDigraph {M N : Matroid α} {B_M B_N : Set α} {P : List α}
    (hdir : IsDirPath (pairDigraph M N B_M B_N) P)
    (hlen : 1 < (trimHead M B_M P).length) :
    ((trimHead M B_M P)[0], (trimHead M B_M P)[1]) ∈ auxDigraph M B_M := by
  cases P with
  | nil => simp [trimHead] at hlen
  | cons u rest =>
    cases rest with
    | nil => simp [trimHead] at hlen
    | cons v vs =>
      by_cases huv : (u, v) ∈ auxDigraph M B_M
      · simp [trimHead, huv]
      · simp only [trimHead, huv, ↓reduceIte] at hlen ⊢
        cases vs with
        | nil => simp at hlen
        | cons w ws =>
          have hpair0 : (u, v) ∈ pairDigraph M N B_M B_N :=
            hdir.arc_mem (mem_listArcs_iff.mpr (by simp))
          have hN0 : (v, u) ∈ auxDigraph N B_N :=
            (mem_pairDigraph_iff_mem.mp hpair0).resolve_left huv
          have hpair1 : (v, w) ∈ pairDigraph M N B_M B_N :=
            hdir.arc_mem (mem_listArcs_iff.mpr (by simp))
          refine (mem_pairDigraph_iff_mem.mp hpair1).resolve_right fun hN1 ↦ ?_
          have hv_BN : v ∈ B_N :=
            (N.fundCircuit_subset_insert w B_N hN1.2.1).resolve_left hN1.2.2
          exact hN0.1.2 hv_BN

/-- For a maximal `ValidPathSeq` in the regular-reduction setting, `(B_M' \ A) ∪ ter(𝒫)` is a base
of `M ＼ A`. -/
theorem isBase_delete_badEdges_hindranceSet [M.Finitary] [N.Finitary]
    (hE : M.E = N.E) (hBM : M.IsBase B_M) (hBN : N.IsBase B_N)
    (hIBM : I ⊆ B_M) (hBNI : B_M ∩ B_N ⊆ I)
    (hκ_reg : κ.IsRegular) (hκ_unc : ℵ₀ < κ)
    (hJ_lt : #(B_M \ B_N : Set α) < κ) (hBN_card : κ ≤ #(B_N \ B_M : Set α))
    {Ps : ValidPathSeq M N B_M B_N
      (badEdges M N B_M B_N (popularityMatroid M N I B_M B_N κ hκ_reg hκ_unc hBN_card))}
    (hmax : ∀ Ps' : ValidPathSeq M N B_M B_N
      (badEdges M N B_M B_N (popularityMatroid M N I B_M B_N κ hκ_reg hκ_unc hBN_card)),
      Ps.Extends Ps' → Ps' = Ps) :
    let L := popularityMatroid M N I B_M B_N κ hκ_reg hκ_unc hBN_card
    let A := badEdges M N B_M B_N L
    let arcsP := ⋃ i : Set.Iio Ps.len, listArcs (Ps.seq i)
    (M ＼ A).IsBase ((applyArcsLeft M B_M arcsP \ A) ∪ Set.range Ps.ter) := by
  classical
  intro L A arcsP
  let M_A := M ＼ A
  let N_A := N ／ A
  let B := (B_M \ A) ∪ Set.range Ps.ter
  let B_NA := B_N \ A
  have hMA_base : M_A.IsBase B :=
    isBase_delete_badEdges_union_ter hE hBM hBN hIBM hBNI hκ_reg hκ_unc hJ_lt hBN_card hmax
  have hbasis_N : N.IsBasis (B_N ∩ A) A :=
    isBasis_right_inter_badEdges (L := L) hE hBM.subset_ground hBN
  have hNA_base : N_A.IsBase B_NA := isBase_contract_badEdges (L := L) hE hBM.subset_ground hBN
  have hNA_fc_sub : ∀ v ∈ N_A.E \ B_NA, N_A.fundCircuit v B_NA ⊆ N.fundCircuit v B_N \ A := by
    intro v hv
    rw [Matroid.contract_ground] at hv
    have hvBN : v ∉ B_N := fun hvBN ↦ hv.2 ⟨hvBN, hv.1.2⟩
    have hdep : ¬ N_A.Indep (N.fundCircuit v B_N \ A) := by
      rw [hbasis_N.contract_indep_iff, not_and_or]
      refine Or.inl fun hind ↦ (hBN.fundCircuit_isCircuit hv.1.1 hvBN).not_indep (hind.subset ?_)
      intro z hz; by_cases hzA : z ∈ A
      · refine Or.inr ⟨?_, hzA⟩
        exact (N.fundCircuit_subset_insert v B_N hz).resolve_left (fun h ↦ hv.1.2 (h ▸ hzA))
      · exact Or.inl ⟨hz, hzA⟩
    have hsub_NA : N.fundCircuit v B_N \ A ⊆ N_A.E := by
      rw [Matroid.contract_ground]
      exact sdiff_subset_sdiff_left (N.fundCircuit_subset_ground hv.1.1 hBN.subset_ground)
    have hsub_ins : N.fundCircuit v B_N \ A ⊆ insert v B_NA := fun z ⟨hzC, hzA⟩ ↦ by
      rcases N.fundCircuit_subset_insert v B_N hzC with rfl | hzBN
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ ⟨hzBN, hzA⟩
    obtain ⟨C, hC_sub, hC⟩ := N_A.dep_iff_superset_isCircuit.mp ⟨hdep, hsub_NA⟩
    have hvC : v ∈ C := by
      by_contra hvC
      exact hC.not_indep (hNA_base.indep.subset fun z hz ↦
        (hsub_ins (hC_sub hz)).resolve_left fun h ↦ hvC (h ▸ hz))
    exact (hC.eq_fundCircuit_of_subset hNA_base.indep (hC_sub.trans hsub_ins)) ▸ hC_sub
  let P_M : Set.Iio Ps.len → List α := fun i ↦ trimHead M B_M (Ps.seq i)
  have hPM_sub_V : ∀ i : Set.Iio Ps.len, listVertices (P_M i) ⊆ listVertices (Ps.seq i) :=
    fun i ↦ trimHead_vertices_subset M B_M (Ps.seq i)
  have hPM_sub_A : ∀ i : Set.Iio Ps.len, listArcs (P_M i) ⊆ listArcs (Ps.seq i) :=
    fun i ↦ trimHead_arcs_subset M B_M (Ps.seq i)
  have hPM_arcs_M : ∀ i : Set.Iio Ps.len,
      listArcs (P_M i) ∩ auxDigraph M B_M = listArcs (Ps.seq i) ∩ auxDigraph M B_M :=
    fun i ↦ trimHead_arcs_inter_auxDigraph M B_M (Ps.seq i)
  have hPM_dir_orig : ∀ i : Set.Iio Ps.len,
      IsDirPath (pairDigraph M N B_M B_N) (P_M i) ∧
        ShortcutFree (pairDigraph M N B_M B_N) (P_M i) :=
    fun i ↦ trimHead_dir_shortcutFree (Ps.isBPath i).isDirPath (Ps.shortcutFree i)
  have hPM_last : ∀ i : Set.Iio Ps.len,
      (P_M i).getLast (hPM_dir_orig i).1.nonempty = Ps.ter i := fun i ↦ by
    rw [ValidPathSeq.ter_def]
    exact trimHead_getLast_eq (Ps.isBPath i).nonempty (hPM_dir_orig i).1.nonempty
  have hPM_out_M : ∀ (i : Set.Iio Ps.len), ∀ u ∈ listVertices (P_M i), u ∉ B →
      ∃ v : α, (u, v) ∈ listArcs (Ps.seq i) ∩ auxDigraph M B_M := by
    intro i u huV huB
    have hne_PM : P_M i ≠ [] := (hPM_dir_orig i).1.nonempty
    obtain ⟨k, hk, huk⟩ := List.mem_iff_getElem.mp (mem_listVertices_iff.mp huV)
    have hk_not_last : k + 1 < (P_M i).length := by
      by_contra hge
      have hkeq : k = (P_M i).length - 1 := by omega
      have hu_ter : u = Ps.ter i := by
        rw [← huk, ← hPM_last i, List.getLast_eq_getElem]; congr 1
      exact huB (Or.inr ⟨i, hu_ter.symm⟩)
    let v : α := (P_M i)[k + 1]
    have harc_PM : (u, v) ∈ listArcs (P_M i) :=
      huk ▸ mem_listArcs_iff_exists_index.mpr ⟨k, hk_not_last, rfl⟩
    have harc_seq : (u, v) ∈ listArcs (Ps.seq i) := hPM_sub_A i harc_PM
    refine ⟨v, harc_seq, ?_⟩
    cases k with
    | zero =>
      have hfirst := trimHead_first_arc_mem_auxDigraph (Ps.isBPath i).isDirPath hk_not_last
      simpa only [P_M, huk, v] using hfirst
    | succ m =>
      have harc_prev : ((P_M i)[m], u) ∈ listArcs (P_M i) :=
        huk ▸ mem_listArcs_iff_exists_index.mpr ⟨m, hk, rfl⟩
      have hpair_prev : ((P_M i)[m], u) ∈ pairDigraph M N B_M B_N :=
        (hPM_dir_orig i).1.arc_mem harc_prev
      have hpair_next : (u, v) ∈ pairDigraph M N B_M B_N :=
        (hPM_dir_orig i).1.arc_mem harc_PM
      have hu_not_A : u ∉ A := (Ps.disjoint_bad i).notMem_of_mem_left (hPM_sub_V i huV)
      have hu_not_BM : u ∉ B_M := fun huBM ↦ huB (Or.inl ⟨huBM, hu_not_A⟩)
      have hN_prev : (u, (P_M i)[m]) ∈ auxDigraph N B_N := by
        rcases mem_pairDigraph_iff_mem.mp hpair_prev with hM_prev | hN_prev
        · exact (hu_not_BM
            ((M.fundCircuit_subset_insert _ B_M hM_prev.2.1).resolve_left hM_prev.2.2)).elim
        · exact hN_prev
      refine (mem_pairDigraph_iff_mem.mp hpair_next).resolve_right fun hN_next ↦ ?_
      exact hN_prev.1.2 ((N.fundCircuit_subset_insert v B_N hN_next.2.1).resolve_left hN_next.2.2)
  have hMA_fc_sub : ∀ (i : Set.Iio Ps.len), ∀ u ∈ listVertices (P_M i), u ∉ B →
      M_A.fundCircuit u B ⊆ M.fundCircuit u B_M ∪
        ⋃ (j : Set.Iio Ps.len) (_ : j.1 < i.1), M.fundCircuit (Ps.ter j) B_M := by
    intro i u huV huB
    obtain ⟨v, harc⟩ := hPM_out_M i u huV huB
    have huV_seq : u ∈ listVertices (Ps.seq i) := hPM_sub_V i huV
    have hu_not_A : u ∉ A := (Ps.disjoint_bad i).notMem_of_mem_left huV_seq
    have hu_not_BM : u ∉ B_M := fun huBM ↦ huB (Or.inl ⟨huBM, hu_not_A⟩)
    have hu_E : u ∈ M.E :=
      (Ps.isBPath i).listVertices_subset_ground hE hBM.subset_ground hBN.subset_ground huV_seq
    have hu_MA : u ∈ M_A.E \ B := ⟨⟨hu_E, hu_not_A⟩, huB⟩
    have hcirc_u : M.IsCircuit (M_A.fundCircuit u B) :=
      (hMA_base.fundCircuit_isCircuit hu_MA.1 hu_MA.2).of_delete
    have hfc_eq_M : M_A.fundCircuit u B = M.fundCircuit u B :=
      hcirc_u.eq_fundCircuit_of_subset hMA_base.indep.of_delete (M_A.fundCircuit_subset_insert u B)
    have hcl_lt : u ∈ M.closure ((B_M \ A) ∪
        {e | ∃ (j : Set.Iio Ps.len), j.1 < i.1 ∧ Ps.ter j = e}) := Ps.tail_mem_closure i _ harc
    let B_lt := (B_M \ A) ∪ {e | ∃ (j : Set.Iio Ps.len), j.1 < i.1 ∧ Ps.ter j = e}
    have hBlt_sub : B_lt ⊆ B := union_subset subset_union_left
      (by rintro _ ⟨j, _, rfl⟩; exact Or.inr ⟨j, rfl⟩)
    have hfc_sub_Blt : M.fundCircuit u B ⊆ insert u B_lt := by
      obtain ⟨C', hC'_sub, hC', _⟩ :=
        (M.mem_closure_iff_exists_isCircuit (fun h ↦ huB (hBlt_sub h))).mp hcl_lt
      have heq := hC'.eq_fundCircuit_of_subset hMA_base.indep.of_delete
        (hC'_sub.trans (insert_subset_insert hBlt_sub))
      rwa [heq] at hC'_sub
    let T := M.fundCircuit u B ∩ {e | ∃ (j : Set.Iio Ps.len), j.1 < i.1 ∧ Ps.ter j = e}
    have hfc_fin : (M.fundCircuit u B).Finite := by rw [← hfc_eq_M]; exact hcirc_u.finite
    have hT_fin : T.Finite := hfc_fin.inter_of_left _
    have hT_sub : T ⊆ M.E \ B_M := by
      rintro _ ⟨_, j, _, rfl⟩; exact Ps.last_mem_sdiff j
    have hT_sub_B : T ⊆ B := inter_subset_right.trans
      (by rintro _ ⟨j, _, rfl⟩; exact Or.inr ⟨j, rfl⟩)
    have hT_ind : M.Indep ((B_M \ A) ∪ T) :=
      hMA_base.indep.of_delete.subset (union_subset subset_union_left hT_sub_B)
    have hu_avoid : ∀ t ∈ T, u ∉ M.fundCircuit t B_M := by
      rintro _ ⟨_, j, hji, rfl⟩ hmem
      exact (Ps.disjoint_fundCircuit j i hji).notMem_of_mem_left huV_seq hmem
    obtain ⟨B', hB', hB'_sub, hB'_sdiff, hB'_fc, _⟩ :=
      exists_finset_basis_exchange_step hBM hT_fin hT_sub hT_ind u hu_avoid
    have hfc_sub_B' : M.fundCircuit u B ⊆ insert u B' := by
      intro z hz
      rcases hfc_sub_Blt hz with rfl | hzBA | hzlt
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ (hB'_sub (Or.inl hzBA))
      · exact mem_insert_of_mem _ (hB'_sub (Or.inr ⟨hz, hzlt⟩))
    have hcirc_uM : M.IsCircuit (M.fundCircuit u B) := by rwa [← hfc_eq_M]
    have hfc_eq_B' : M.fundCircuit u B = M.fundCircuit u B' :=
      hcirc_uM.eq_fundCircuit_of_subset hB'.indep hfc_sub_B'
    have hu_not_B' : u ∉ B' := fun huB' ↦ huB (hT_sub_B (hB'_sdiff ⟨huB', hu_not_BM⟩))
    rw [hfc_eq_M, hfc_eq_B']
    refine (hB'_fc u ⟨hu_E, hu_not_B'⟩).trans (union_subset_union_right _ ?_)
    refine iUnion₂_subset fun t ht ↦ ?_
    obtain ⟨_, j, hji, rfl⟩ := ht
    exact subset_iUnion₂
      (s := fun (j : Set.Iio Ps.len) (_ : j.1 < i.1) ↦ M.fundCircuit (Ps.ter j) B_M) j hji
  have hMA_tail_props : ∀ (i : Set.Iio Ps.len) {a : α × α},
      a ∈ listArcs (Ps.seq i) ∩ auxDigraph M B_M → a ∈ auxDigraph M_A B := by
    intro i a ha
    have ha1_V : a.1 ∈ listVertices (Ps.seq i) := (listArcs_subset_vertices ha.1).1
    have ha2_V : a.2 ∈ listVertices (Ps.seq i) := (listArcs_subset_vertices ha.1).2
    have ha1_not_A : a.1 ∉ A := (Ps.disjoint_bad i).notMem_of_mem_left ha1_V
    have ha1_not_B : a.1 ∉ B := by
      rintro (hxBA | ⟨j, hj⟩)
      · exact ha.2.1.2 hxBA.1
      · by_cases hji : j = i
        · subst hji
          obtain ⟨k, hk, heq⟩ := mem_listArcs_iff_exists_index.mp ha.1
          have h1 : (Ps.seq j)[(⟨k, by omega⟩ : Fin (Ps.seq j).length)] =
              (Ps.seq j)[(⟨(Ps.seq j).length - 1,
                Nat.sub_lt (List.length_pos_iff_ne_nil.mpr (Ps.isBPath j).nonempty) Nat.one_pos⟩ :
                Fin (Ps.seq j).length)] := by
            have hfst' : (Ps.seq j)[k] = a.1 := (congrArg Prod.fst heq.symm)
            have hter' : Ps.ter j = (Ps.seq j)[(Ps.seq j).length - 1] := by
              rw [ValidPathSeq.ter_def, List.getLast_eq_getElem]
            exact hfst'.trans (hj.symm.trans hter')
          have hidx := (List.nodup_iff_injective_getElem.mp (Ps.isBPath j).nodup) h1
          have hk_eq : k = (Ps.seq j).length - 1 := congrArg Fin.val hidx
          omega
        · exact (Ps.pairwiseDisjoint_listVertices (mem_univ j) (mem_univ i) hji).le_bot
            ⟨Ps.ter_mem_listVertices j, hj ▸ ha1_V⟩
    have ha1_MA : a.1 ∈ M_A.E \ B := ⟨⟨ha.2.1.1, ha1_not_A⟩, ha1_not_B⟩
    have hcirc_a1 : M.IsCircuit (M_A.fundCircuit a.1 B) :=
      (hMA_base.fundCircuit_isCircuit ha1_MA.1 ha1_MA.2).of_delete
    have hfc_eq_M : M_A.fundCircuit a.1 B = M.fundCircuit a.1 B :=
      hcirc_a1.eq_fundCircuit_of_subset hMA_base.indep.of_delete
        (M_A.fundCircuit_subset_insert a.1 B)
    have hcl_lt : a.1 ∈ M.closure ((B_M \ A) ∪
        {e | ∃ (j : Set.Iio Ps.len), j.1 < i.1 ∧ Ps.ter j = e}) := Ps.tail_mem_closure i a ha
    let B_lt := (B_M \ A) ∪ {e | ∃ (j : Set.Iio Ps.len), j.1 < i.1 ∧ Ps.ter j = e}
    have hBlt_sub : B_lt ⊆ B := union_subset subset_union_left
      (by rintro _ ⟨j, _, rfl⟩; exact Or.inr ⟨j, rfl⟩)
    have hfc_sub_Blt : M.fundCircuit a.1 B ⊆ insert a.1 B_lt := by
      obtain ⟨C', hC'_sub, hC', _⟩ :=
        (M.mem_closure_iff_exists_isCircuit (fun h ↦ ha1_not_B (hBlt_sub h))).mp hcl_lt
      have heq := hC'.eq_fundCircuit_of_subset hMA_base.indep.of_delete
        (hC'_sub.trans (insert_subset_insert hBlt_sub))
      rwa [heq] at hC'_sub
    let T := M.fundCircuit a.1 B ∩ {e | ∃ (j : Set.Iio Ps.len), j.1 < i.1 ∧ Ps.ter j = e}
    have hfc_fin : (M.fundCircuit a.1 B).Finite := by rw [← hfc_eq_M]; exact hcirc_a1.finite
    have hT_fin : T.Finite := hfc_fin.inter_of_left _
    have hT_sub : T ⊆ M.E \ B_M := by
      rintro _ ⟨_, j, _, rfl⟩; exact Ps.last_mem_sdiff j
    have hT_ind : M.Indep ((B_M \ A) ∪ T) :=
      hMA_base.indep.of_delete.subset (union_subset subset_union_left (inter_subset_right.trans
        (by rintro _ ⟨j, _, rfl⟩; exact Or.inr ⟨j, rfl⟩)))
    have ha2_avoid : ∀ t ∈ T, a.2 ∉ M.fundCircuit t B_M := by
      rintro _ ⟨_, j, hji, rfl⟩ hmem
      exact (Ps.disjoint_fundCircuit j i hji).notMem_of_mem_left ha2_V hmem
    obtain ⟨B', hB', hB'_sub, _, _, hB'_keep⟩ :=
      exists_finset_basis_exchange_step hBM hT_fin hT_sub hT_ind a.2 ha2_avoid
    have hfc_sub_B' : M.fundCircuit a.1 B ⊆ insert a.1 B' := by
      intro z hz
      rcases hfc_sub_Blt hz with rfl | hzBA | hzlt
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ (hB'_sub (Or.inl hzBA))
      · exact mem_insert_of_mem _ (hB'_sub (Or.inr ⟨hz, hzlt⟩))
    have hcirc_a1M : M.IsCircuit (M.fundCircuit a.1 B) := by rwa [← hfc_eq_M]
    have hfc_eq_B' : M.fundCircuit a.1 B = M.fundCircuit a.1 B' :=
      hcirc_a1M.eq_fundCircuit_of_subset hB'.indep hfc_sub_B'
    have ha1_not_T : a.1 ∉ T := fun h ↦ ha1_not_B (hBlt_sub (Or.inr h.2))
    obtain ⟨_, ha2_fcB'⟩ := hB'_keep a.1 ha.2.1 ha1_not_T ha.2.2.1
    exact ⟨ha1_MA, hfc_eq_M ▸ hfc_eq_B' ▸ ha2_fcB', ha.2.2.2⟩
  have hP_MA : ∀ i : Set.Iio Ps.len,
      IsDirPath (pairDigraph M_A N_A B B_NA) (P_M i) ∧
        ShortcutFree (pairDigraph M_A N_A B B_NA) (P_M i) := by
    intro i
    have hV_not_A : ∀ x ∈ listVertices (Ps.seq i), x ∉ A := fun x hx ↦
      (Ps.disjoint_bad i).notMem_of_mem_left hx
    refine ⟨⟨(hPM_dir_orig i).1.nonempty, (hPM_dir_orig i).1.nodup, fun a ha ↦ ?_⟩, ?_⟩
    · have ha_seq : a ∈ listArcs (Ps.seq i) := hPM_sub_A i ha
      rcases mem_pairDigraph_iff_mem.mp ((Ps.isBPath i).isDirPath.arc_mem ha_seq) with haM | haN
      · exact mem_pairDigraph_iff_mem.mpr (Or.inl (hMA_tail_props i ⟨ha_seq, haM⟩))
      · refine mem_pairDigraph_iff_mem.mpr (Or.inr ?_)
        have ha2_not_A : a.2 ∉ A := hV_not_A a.2 (listArcs_subset_vertices ha_seq).2
        have ha2_NA : a.2 ∈ N_A.E \ B_NA :=
          ⟨⟨haN.1.1, ha2_not_A⟩, fun h ↦ haN.1.2 h.1⟩
        have hC_eq : N_A.fundCircuit a.2 B_NA = N.fundCircuit a.2 B_N \ A := by
          refine Subset.antisymm (hNA_fc_sub a.2 ha2_NA) ?_
          let C := N_A.fundCircuit a.2 B_NA
          have hC_NA : N_A.IsCircuit C := hNA_base.fundCircuit_isCircuit ha2_NA.1 ha2_NA.2
          have hC_dj : Disjoint C A := disjoint_sdiff_left.mono_left
            (by simpa [N_A, Matroid.contract_ground] using hC_NA.subset_ground)
          have hC_sub_ins : C ⊆ insert a.2 B_N := fun z hz ↦ by
            rcases N_A.fundCircuit_subset_insert a.2 B_NA hz with rfl | hzBNA
            · exact mem_insert _ _
            · exact mem_insert_of_mem _ hzBNA.1
          have hnot_ind : ¬ N.Indep (C ∪ (B_N ∩ A)) := fun hind ↦
            hC_NA.not_indep (hbasis_N.contract_indep_iff.mpr ⟨hind, hC_dj.symm⟩)
          have hsub_E : C ∪ (B_N ∩ A) ⊆ N.E := union_subset
            (hC_sub_ins.trans (insert_subset haN.1.1 hBN.subset_ground))
            (inter_subset_left.trans hBN.subset_ground)
          obtain ⟨K, hK_sub, hK⟩ := N.dep_iff_superset_isCircuit.mp ⟨hnot_ind, hsub_E⟩
          have ha2_K : a.2 ∈ K := by
            by_contra ha2_K
            exact hK.not_indep (hBN.indep.subset fun z hz ↦ by
              rcases hK_sub hz with hzC | hzBA
              · exact (hC_sub_ins hzC).resolve_left fun h ↦ ha2_K (h ▸ hz)
              · exact hzBA.1)
          have hK_eq : K = N.fundCircuit a.2 B_N :=
            hK.eq_fundCircuit_of_subset hBN.indep
              (hK_sub.trans (union_subset hC_sub_ins
                (inter_subset_left.trans (subset_insert _ _))))
          intro z ⟨hzC, hzA⟩
          rcases hK_sub (hK_eq ▸ hzC) with hz | hzBA
          · exact hz
          · exact False.elim (hzA hzBA.2)
        rw [mem_revDigraph_iff, mem_auxDigraph_iff]
        exact ⟨ha2_NA, hC_eq ▸ ⟨haN.2.1, hV_not_A a.1 (listArcs_subset_vertices ha_seq).1⟩,
          haN.2.2⟩
    · intro k l hkl harc
      have hk_V : (P_M i)[k] ∈ listVertices (P_M i) :=
        mem_listVertices_iff.mpr (List.getElem_mem k.isLt)
      have hl_V : (P_M i)[l] ∈ listVertices (Ps.seq i) :=
        hPM_sub_V i (mem_listVertices_iff.mpr (List.getElem_mem l.isLt))
      rcases mem_pairDigraph_iff_mem.mp harc with haM_A | haN_A
      · have hfc := hMA_fc_sub i (P_M i)[k] hk_V haM_A.1.2 haM_A.2.1
        rcases hfc with hl_M | hl_prev
        · exact (hPM_dir_orig i).2 k l hkl
            (mem_pairDigraph_iff_mem.mpr (Or.inl ⟨⟨haM_A.1.1.1, fun hBM' ↦
              haM_A.1.2 (Or.inl ⟨hBM', haM_A.1.1.2⟩)⟩, hl_M, haM_A.2.2⟩))
        · obtain ⟨j, hji, hlj⟩ := mem_iUnion₂.mp hl_prev
          exact (Ps.disjoint_fundCircuit j i hji).notMem_of_mem_left hl_V hlj
      · rw [mem_revDigraph_iff, mem_auxDigraph_iff] at haN_A
        have hl_N := hNA_fc_sub (P_M i)[l] haN_A.1 haN_A.2.1
        exact (hPM_dir_orig i).2 k l hkl
          (mem_pairDigraph_iff_mem.mpr (Or.inr ⟨⟨haN_A.1.1.1, fun hBN' ↦
            haN_A.1.2 ⟨hBN', haN_A.1.1.2⟩⟩, hl_N.1, haN_A.2.2⟩))
  have hdj_MA : ∀ (j i : Set.Iio Ps.len), j.1 < i.1 →
      Disjoint (listVertices (P_M i)) (pathEscortUnion M_A N_A B B_NA (P_M j)) := by
    intro j i hji
    refine Set.disjoint_left.mpr fun x hxV hxEsc ↦ ?_
    have hxV_seq : x ∈ listVertices (Ps.seq i) := hPM_sub_V i hxV
    obtain ⟨a, ha, hxa⟩ := mem_pathEscortUnion_iff.mp hxEsc
    have ha_seq : a ∈ listArcs (Ps.seq j) := hPM_sub_A j ha
    rcases mem_arcEscortUnion_iff.mp hxa with ⟨haM_A, hxM_A⟩ | ⟨haN_A, hxN_A⟩
    · have ha1_V : a.1 ∈ listVertices (P_M j) := (listArcs_subset_vertices ha).1
      rcases hMA_fc_sub j a.1 ha1_V haM_A.1.2 hxM_A with hxM | hx_prev
      · refine (Ps.disjoint_escort j i hji).notMem_of_mem_left hxV_seq
          (mem_pathEscortUnion_iff.mpr ⟨a, ha_seq, mem_arcEscortUnion_iff.mpr (Or.inl ⟨?_, hxM⟩)⟩)
        exact ⟨⟨haM_A.1.1.1, fun hBM' ↦ haM_A.1.2 (Or.inl ⟨hBM', haM_A.1.1.2⟩)⟩,
          (hMA_fc_sub j a.1 ha1_V haM_A.1.2 haM_A.2.1).resolve_right (fun h ↦ by
            obtain ⟨k, hkj, hka2⟩ := mem_iUnion₂.mp h
            exact (Ps.disjoint_fundCircuit k j hkj).notMem_of_mem_left
              (listArcs_subset_vertices ha_seq).2 hka2), haM_A.2.2⟩
      · obtain ⟨k, hkj, hxk⟩ := mem_iUnion₂.mp hx_prev
        exact (Ps.disjoint_fundCircuit k i (hkj.trans hji)).notMem_of_mem_left hxV_seq hxk
    · have hxN := hNA_fc_sub a.2 haN_A.1 hxN_A
      refine (Ps.disjoint_escort j i hji).notMem_of_mem_left hxV_seq
        (mem_pathEscortUnion_iff.mpr ⟨a, ha_seq, mem_arcEscortUnion_iff.mpr (Or.inr ⟨?_, hxN.1⟩)⟩)
      rw [mem_revDigraph_iff, mem_auxDigraph_iff] at haN_A ⊢
      exact ⟨⟨haN_A.1.1.1, fun hBN' ↦ haN_A.1.2 ⟨hBN', haN_A.1.1.2⟩⟩,
        (hNA_fc_sub a.2 haN_A.1 haN_A.2.1).1, haN_A.2.2⟩
  let arcsPM := ⋃ i : Set.Iio Ps.len, listArcs (P_M i)
  have hbase_seq := (isBase_applyArcs_seq hMA_base hNA_base P_M hP_MA hdj_MA).1
  have harcs_eq : arcsPM ∩ auxDigraph M_A B = arcsP ∩ auxDigraph M B_M := by
    ext a; constructor
    · rintro ⟨ha, haM_A⟩
      obtain ⟨i, ha_i⟩ := mem_iUnion.mp ha
      have ha_seq : a ∈ listArcs (Ps.seq i) := hPM_sub_A i ha_i
      refine ⟨mem_iUnion.mpr ⟨i, ha_seq⟩,
        ⟨haM_A.1.1.1, fun ha1BM ↦ haM_A.1.2 (Or.inl ⟨ha1BM, haM_A.1.1.2⟩)⟩, ?_, haM_A.2.2⟩
      exact (hMA_fc_sub i a.1 (listArcs_subset_vertices ha_i).1 haM_A.1.2 haM_A.2.1).resolve_right
        fun h ↦ by
          obtain ⟨k, hki, hka2⟩ := mem_iUnion₂.mp h
          exact (Ps.disjoint_fundCircuit k i hki).notMem_of_mem_left
            (listArcs_subset_vertices ha_seq).2 hka2
    · rintro ⟨ha, haM⟩
      obtain ⟨i, ha_i⟩ := mem_iUnion.mp ha
      have ha_PM : a ∈ listArcs (P_M i) := ((Set.ext_iff.mp (hPM_arcs_M i) a).mpr ⟨ha_i, haM⟩).1
      exact ⟨mem_iUnion.mpr ⟨i, ha_PM⟩, hMA_tail_props i ⟨ha_i, haM⟩⟩
  have heq_set :
      applyArcsLeft M_A B arcsPM = (applyArcsLeft M B_M arcsP \ A) ∪ Set.range Ps.ter := by
    rw [applyArcsLeft_def, applyArcsLeft_def, harcs_eq]
    ext x; simp only [B, mem_union, mem_sdiff, mem_image]
    constructor
    · rintro (⟨hxBM | ⟨i, rfl⟩, hx_not_del⟩ | ⟨a, ha, ha_eq⟩)
      · exact Or.inl ⟨Or.inl ⟨hxBM.1, hx_not_del⟩, hxBM.2⟩
      · exact Or.inr ⟨i, rfl⟩
      · obtain ⟨i, ha_i⟩ := mem_iUnion.mp ha.1
        exact Or.inl ⟨Or.inr ⟨a, ha, ha_eq⟩,
          ha_eq ▸ (Ps.disjoint_bad i).notMem_of_mem_left (listArcs_subset_vertices ha_i).1⟩
    · rintro (⟨⟨hxBM, hx_not_del⟩ | ⟨a, ha, ha_eq⟩, hxA⟩ | ⟨i, rfl⟩)
      · exact Or.inl ⟨Or.inl ⟨hxBM, hxA⟩, hx_not_del⟩
      · exact Or.inr ⟨a, ha, ha_eq⟩
      · refine Or.inl ⟨Or.inr ⟨i, rfl⟩, ?_⟩
        rintro ⟨a, ⟨_, haM⟩, heq⟩
        have hBM_a2 : a.2 ∈ B_M :=
          (M.fundCircuit_subset_insert a.1 B_M haM.2.1).resolve_left haM.2.2
        rw [heq] at hBM_a2
        exact (Ps.last_mem_sdiff i).2 hBM_a2
  rwa [← heq_set]

/-- Every regular reduction `(M, N, I, B_M, B_N, κ)` with `r(M / I) < κ ≤ r(N / I)` admits an
explicit `(M, N)`-hindrance `H*`. -/
theorem isHindrance_of_regular_reduction [M.Finitary] [N.Finitary]
    (hE : M.E = N.E) (hBM : M.IsBase B_M) (hBN : N.IsBase B_N)
    (hIBM : I ⊆ B_M) (hBNI : B_M ∩ B_N ⊆ I)
    (hκ_reg : κ.IsRegular) (hκ_unc : ℵ₀ < κ)
    (hJ_lt : #(B_M \ B_N : Set α) < κ) (hBN_card : κ ≤ #(B_N \ B_M : Set α)) :
    ∃ H : Set α, Matroid.IsHindrance M N H := by
  let L := popularityMatroid M N I B_M B_N κ hκ_reg hκ_unc hBN_card
  let A := badEdges M N B_M B_N L
  obtain ⟨Ps, hmax⟩ := exists_maximal_validPathSeq (M := M) (N := N) (A := A)
    (hBM.indep.subset sdiff_subset) B_N
  let arcsP := ⋃ i : Set.Iio Ps.len, listArcs (Ps.seq i)
  let HStar := (applyArcsLeft M B_M arcsP \ A) ∪ Set.range Ps.ter
  have hMA_base : (M ＼ A).IsBase HStar :=
    isBase_delete_badEdges_hindranceSet hE hBM hBN hIBM hBNI hκ_reg hκ_unc hJ_lt hBN_card hmax
  have hNA_ind : (N ／ A).Indep HStar := contract_badEdges_indep_hindranceSet hE hBM hBN Ps
  have hNA_not_span : ¬ (N ／ A).Spanning HStar :=
    not_contract_badEdges_spanning_hindranceSet hE hBM hBN hBNI hκ_reg hκ_unc hJ_lt hBN_card Ps
  have hE_minor : (M ＼ A).E = (N ／ A).E := by
    rw [Matroid.delete_ground, Matroid.contract_ground, hE]
  have hcl_eq : (M ＼ A).closure HStar = (N ／ A).E := by
    rw [hMA_base.closure_eq, hE_minor]
  have hcon_eq : (N ／ A).contractTo ((M ＼ A).closure HStar) = N ／ A := by
    rw [hcl_eq]; exact Matroid.contractTo_ground_self (N ／ A)
  refine ⟨HStar, isHindrance_of_delete_contract (A := A) hE ?_⟩
  rw [Matroid.isHindrance_def, Matroid.isWaveSet_def, hcon_eq]
  exact ⟨⟨hMA_base.indep, hNA_ind⟩, hNA_not_span⟩

/-- If `M` and `N` are finitary matroids on a common ground set and there exists a common
independent set `I` with `(M ／ I).cRank < (N ／ I).cRank`, then `(M, N)` is hindered. -/
theorem isHindered_of_cRank_lt {M N : Matroid α} [M.Finitary] [N.Finitary]
    (hE : M.E = N.E) {I : Set α} (hIM : M.Indep I) (hIN : N.Indep I)
    (hrk : (M ／ I).cRank < (N ／ I).cRank) :
    Matroid.IsHindered M N := by
  by_cases hcnt : (N ／ I).cRank ≤ ℵ₀
  · exact isHindered_of_cRank_le_aleph0 hE hIM hIN hrk hcnt
  · rw [not_le] at hcnt
    obtain ⟨M', N', I', J_M', J_N', κ, hM'fin, hN'fin, hE', hmax', hJM', hJN',
      hκ_reg, hκ_unc, hM'rk, hN'rk, hlift⟩ :=
      exists_regular_reduction_of_cRank_lt hE hIM hIN hrk hcnt
    obtain ⟨hBM, hJM_dj⟩ := isBase_union_of_contract_isBase hmax'.prop.1 hJM'
    obtain ⟨hBN, hJN_dj⟩ := isBase_union_of_contract_isBase hmax'.prop.2 hJN'
    have hMN_dj : Disjoint J_M' J_N' := disjoint_of_maximal_common_indep hmax' hJM' hJN'
    have hBNI : (I' ∪ J_M') ∩ (I' ∪ J_N') ⊆ I' := by
      rintro x ⟨hxM | hxJM, hxN | hxJN⟩
      · exact hxM
      · exact hxM
      · exact hxN
      · exact False.elim (hMN_dj.notMem_of_mem_left hxJM hxJN)
    have hJ_sdiff : (I' ∪ J_M') \ (I' ∪ J_N') = J_M' := by
      ext x; simp only [mem_sdiff, mem_union, not_or]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ h1.resolve_left h2,
        fun hx ↦ ⟨Or.inr hx, fun hxI ↦ hJM_dj.notMem_of_mem_left hx hxI,
          fun hxJN ↦ hMN_dj.notMem_of_mem_left hx hxJN⟩⟩
    have hJN_sdiff : (I' ∪ J_N') \ (I' ∪ J_M') = J_N' := by
      ext x; simp only [mem_sdiff, mem_union, not_or]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ h1.resolve_left h2,
        fun hx ↦ ⟨Or.inr hx, fun hxI ↦ hJN_dj.notMem_of_mem_left hx hxI,
          fun hxJM ↦ hMN_dj.notMem_of_mem_right hx hxJM⟩⟩
    have hJ_lt : #((I' ∪ J_M') \ (I' ∪ J_N') : Set α) < κ := by
      rw [hJ_sdiff, hJM'.cardinalMk_eq_cRank]; exact hM'rk
    have hBN_card : κ ≤ #((I' ∪ J_N') \ (I' ∪ J_M') : Set α) := by
      rw [hJN_sdiff, hJN'.cardinalMk_eq_cRank]; exact hN'rk.ge
    obtain ⟨H, hH⟩ := @isHindrance_of_regular_reduction α M' N' I' (I' ∪ J_M') (I' ∪ J_N') κ
      hM'fin hN'fin hE' hBM hBN subset_union_left hBNI hκ_reg hκ_unc hJ_lt hBN_card
    exact hlift hH.isHindered

/-- Theorem 1.2 settles `Matroid.WastefulHindranceConjecture` from
`PaperLib.Combinatorics.InfiniteMatroid.Hindrance`. -/
theorem wastefulHindranceConjecture : Matroid.WastefulHindranceConjecture.{u} :=
  Matroid.wastefulHindranceConjecture_iff.2
    fun _ _ _ _ _ hE ⟨_, hIM, hIN, hrk⟩ ↦ isHindered_of_cRank_lt hE hIM hIN hrk

end HindranceConstruction

end Papers.arxiv_2501_04342
