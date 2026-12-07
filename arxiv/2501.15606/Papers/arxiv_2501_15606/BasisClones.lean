module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christine Cho, James Oxley, "Weak maps and
   the Tutte Polynomial", arXiv:2501.15606v3, https://arxiv.org/abs/2501.15606v3, DOI:
   https://doi.org/10.1016/j.aam.2025.102933. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2501_15606.FreedomDefs
import «Papers».arxiv_2501_15606.FreedomInequalities

/-!
# Basis Equality Characterization of Clones for `arXiv:2501.15606`

Proves the basis-counting characterization of matroid clones under relative freedom: if `f` and
`g` are clones in a matroid `M`, then `b(f; M) = b(g; M)`; conversely, if `f` is freer than `g`
in a finite matroid `M` and `b(f; M) = b(g; M)`, then `f` and `g` are clones in `M`.

## Main declarations

- `numBasesContaining_eq_of_isClone`:
  `M.IsClone f g → numBasesContaining M f = numBasesContaining M g`.
- `isClone_iff_numBasesContaining_eq`: characterization `b(f; M) = b(g; M) ↔ M.IsClone f g`
  when `f` is freer than `g`.

## Source correspondence

In `tutte_rpwm.tex`:
- `\label{beq}` (`tutte_rpwm.tex:437-487`): `numBasesContaining_eq_of_isClone`,
  `isClone_iff_numBasesContaining_eq`.
-/

public section

open Set Function Matroid

namespace Papers.arxiv_2501_15606

section BasisClones

variable {α : Type*} {M : Matroid α} {e f g x : α}

/-- If `f` and `g` are clones in a matroid `M`, then `f` and `g` belong to equally many bases of
`M`. -/
theorem numBasesContaining_eq_of_isClone (hcl : M.IsClone f g) :
    numBasesContaining M f = numBasesContaining M g := by
  let _ : DecidableEq α := Classical.decEq α
  rw [numBasesContaining_def, numBasesContaining_def]
  let σ : Equiv.Perm α := Equiv.swap f g
  have hinv : ∀ S : Set α, σ '' (σ '' S) = S := fun S ↦ by
    ext z
    simp only [mem_image, σ]
    exact ⟨by rintro ⟨u, ⟨v, hvS, rfl⟩, rfl⟩; simpa using hvS,
      fun hz ↦ ⟨σ z, ⟨z, hz, rfl⟩, by simp [σ]⟩⟩
  have hbase : ∀ {B : Set α}, M.IsBase (σ '' B) ↔ M.IsBase B := by
    intro B
    have hEq := congrArg (fun K : Matroid α ↦ K.IsBase (σ '' B)) hcl.mapEquiv_swap
    rw [mapEquiv_isBase_iff, σ.symm_image_image B] at hEq
    exact hEq.symm.to_iff
  refine BijOn.ncard_eq (f := fun B ↦ σ '' B) ⟨?_, ?_, ?_⟩
  · rintro B ⟨hB, hfB⟩
    exact ⟨hbase.mpr hB, ⟨f, hfB, Equiv.swap_apply_left f g⟩⟩
  · intro B₁ _ B₂ _ heq
    have h := congrArg (fun S ↦ σ '' S) heq
    simpa only [hinv] using h
  · rintro B' ⟨hB', hgB'⟩
    refine ⟨σ '' B', ⟨hbase.mp (by rwa [hinv]), ⟨g, hgB', Equiv.swap_apply_right f g⟩⟩, hinv B'⟩

private lemma contractElem_isColoop_iff (hne : e ≠ x) :
    (M ／ {x}).IsColoop e ↔ M.IsColoop e := by
  rw [← dual_isLoop_iff_isColoop, dual_contract, delete_isLoop_iff, dual_isLoop_iff_isColoop,
    mem_singleton_iff, and_iff_left hne]

private lemma contractElem_isLoop_iff_isCircuit_pair
    (he : M.IsNonloop e) (hx : M.IsNonloop x) (hne : e ≠ x) :
    (M ／ {x}).IsLoop e ↔ M.IsCircuit {e, x} := by
  rw [contract_isLoop_iff_mem_closure, mem_singleton_iff, and_iff_left hne]
  have hpar : M.Parallel x e ↔ e ∈ M.closure {x} := by
    rw [parallel_iff_mem_closure]
    exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hx, he, h⟩⟩
  rw [← hpar, parallel_iff_isCircuit_of_ne hne.symm, pair_comm]

private lemma contractElem_deleteElem_comm (hne : x ≠ e) :
    (M ／ {x}) ＼ {e} = (M ＼ {e}) ／ {x} := by
  rw [M.delete_contract_comm' {e} {x}, sdiff_eq_left.mpr (disjoint_singleton_left.mpr hne)]

private lemma isClone_of_numBasesContaining_eq_aux :
    ∀ (n : ℕ) (M : Matroid α) [M.Finite], M.E.ncard ≤ n →
      ∀ {f g : α}, IsFreer M f g → numBasesContaining M f = numBasesContaining M g →
        M.IsClone f g
  | 0, M, _, hle, f, g, hfg, _ => by
    have hsub : ({f, g} : Set α) ⊆ M.E := pair_subset hfg.mem_ground_left hfg.mem_ground_right
    have hcard := ncard_le_ncard hsub M.ground_finite
    rw [ncard_pair hfg.ne] at hcard
    omega
  | n + 1, M, _, hle, f, g, hfg, heq => by
    by_cases hg_loop : M.IsLoop g
    · have h0 : numBasesContaining M f = 0 :=
        heq.trans (numBasesContaining_eq_zero_of_isLoop hg_loop)
      have hf_loop : M.IsLoop f := by
        by_contra hf_nl
        have hpos := (numBasesContaining_pos_iff hfg.mem_ground_left).mpr hf_nl
        omega
      exact isClone_of_isLoop hf_loop hg_loop
    · by_cases hg_coloop : M.IsColoop g
      · have hnum : numBasesContaining M f = numBases M :=
          heq.trans (numBasesContaining_eq_numBases_of_isColoop hg_coloop)
        exact isClone_of_isColoop (numBasesContaining_eq_numBases_iff.mp hnum) hg_coloop
      · by_cases hf_coloop : M.IsColoop f
        · have hnum : numBasesContaining M g = numBases M :=
            heq.symm.trans (numBasesContaining_eq_numBases_of_isColoop hf_coloop)
          exact isClone_of_isColoop hf_coloop (numBasesContaining_eq_numBases_iff.mp hnum)
        · have hf_loop : ¬ M.IsLoop f := hfg.not_isLoop_left_of_not_isLoop_right hg_loop
          have hf_nl : M.IsNonloop f := isNonloop_of_not_isLoop hfg.mem_ground_left hf_loop
          have hg_nl : M.IsNonloop g := isNonloop_of_not_isLoop hfg.mem_ground_right hg_loop
          have hsub2 : ({f, g} : Set α) ⊆ M.E :=
            pair_subset hfg.mem_ground_left hfg.mem_ground_right
          have hcard2 : 2 ≤ M.E.ncard := by
            rw [← ncard_pair hfg.ne]
            exact ncard_le_ncard hsub2 M.ground_finite
          rcases eq_or_lt_of_le hcard2 with hE2 | hE3
          · have hEeq : M.E = {f, g} :=
              (eq_of_subset_of_ncard_le hsub2
                (by rw [ncard_pair hfg.ne, ← hE2]) M.ground_finite).symm
            have hgf : IsFreer M g f := by
              rw [isFreer_def]
              refine ⟨hfg.mem_ground_right, hfg.mem_ground_left, hfg.ne.symm, fun C hC hgC ↦ ?_⟩
              by_cases hfC : f ∈ C
              · exact M.mem_closure_of_mem' hfC hfg.mem_ground_left
              · have hCg : C = {g} := by
                  ext w
                  refine ⟨fun hwC ↦ ?_, fun hwg ↦ (mem_singleton_iff.mp hwg) ▸ hgC⟩
                  have hwE : w ∈ ({f, g} : Set α) := hEeq ▸ hC.subset_ground hwC
                  rcases mem_insert_iff.mp hwE with rfl | hwg
                  · exact False.elim (hfC hwC)
                  · exact hwg
                rw [hCg] at hC
                exact False.elim (hg_loop (singleton_isCircuit.mp hC))
            exact isClone_iff_isFreer_and_isFreer.mpr
              ⟨hfg.mem_ground_left, hfg.mem_ground_right, Or.inr ⟨hfg, hgf⟩⟩
          · by_contra hncl
            have hclone_del : ∀ e ∈ M.E \ {f, g}, (M ＼ {e}).IsClone f g := by
              rintro e ⟨heE, hefg⟩
              have hef : e ≠ f := fun h ↦ hefg (h ▸ mem_insert f {g})
              have heg : e ≠ g := fun h ↦ hefg (mem_insert_of_mem f (mem_singleton_iff.mpr h))
              have hdel_fin : (M ＼ {e}).Finite := (M.delete_isRestriction {e}).finite
              have hdel_card : (M ＼ {e}).E.ncard + 1 = M.E.ncard := by
                rw [delete_ground]
                exact ncard_sdiff_singleton_add_one heE M.ground_finite
              have hdel_fg : IsFreer (M ＼ {e}) f g :=
                hfg.delete (fun h ↦ hef (mem_singleton_iff.mp h).symm)
                  (fun h ↦ heg (mem_singleton_iff.mp h).symm)
              by_cases hlc : M.IsLoop e ∨ M.IsColoop e
              · have heq_del : numBasesContaining (M ＼ {e}) f =
                    numBasesContaining (M ＼ {e}) g := by
                  rw [numBasesContaining_deleteElem_of_isLoop_or_isColoop hef.symm hlc,
                    numBasesContaining_deleteElem_of_isLoop_or_isColoop heg.symm hlc, heq]
                exact isClone_of_numBasesContaining_eq_aux n (M ＼ {e}) (by omega) hdel_fg heq_del
              · push Not at hlc
                have he_nl : M.IsNonloop e := isNonloop_of_not_isLoop heE hlc.1
                have hf_nl_del : (M ＼ {e}).IsNonloop f := by
                  rw [← not_isLoop_iff hdel_fg.mem_ground_left, delete_isLoop_iff]
                  exact fun h ↦ hf_loop h.1
                have hg_nl_del : (M ＼ {e}).IsNonloop g := by
                  rw [← not_isLoop_iff hdel_fg.mem_ground_right, delete_isLoop_iff]
                  exact fun h ↦ hg_loop h.1
                have hcon_f_fin : (M ／ {f}).Finite :=
                  ⟨M.ground_finite.subset (M.contract_ground_subset_ground {f})⟩
                have hcon_g_fin : (M ／ {g}).Finite :=
                  ⟨M.ground_finite.subset (M.contract_ground_subset_ground {g})⟩
                have hcon_e_fin : (M ／ {e}).Finite :=
                  ⟨M.ground_finite.subset (M.contract_ground_subset_ground {e})⟩
                have hcon_fe_fin : ((M ／ {f}) ／ {e}).Finite :=
                  ⟨(M ／ {f}).ground_finite.subset ((M ／ {f}).contract_ground_subset_ground {e})⟩
                have hcon_fg_del : numBasesContaining (M ＼ {e}) g ≤
                    numBasesContaining (M ＼ {e}) f :=
                  numBasesContaining_ge_of_isFreer hdel_fg
                by_cases hCef : M.IsCircuit {e, f}
                · exact False.elim (hncl (isClone_of_isParallel
                    (hfg.parallel_of_isCircuit_pair hg_loop hCef)))
                · have he_f_mem : e ∈ (M ／ {f}).E := by
                    rw [contract_ground]; exact ⟨heE, hef⟩
                  have he_f_nloop : ¬ (M ／ {f}).IsLoop e := by
                    rw [contractElem_isLoop_iff_isCircuit_pair he_nl hf_nl hef]
                    exact hCef
                  have he_f_ncol : ¬ (M ／ {f}).IsColoop e := by
                    rw [contractElem_isColoop_iff hef]
                    exact hlc.2
                  have hsplit_f : numBasesContaining M f =
                      numBasesContaining (M ＼ {e}) f + numBases ((M ／ {f}) ／ {e}) := by
                    rw [numBasesContaining_eq_numBases_contractElem hf_nl,
                      numBases_eq_add_deleteElem_contractElem he_f_mem he_f_nloop he_f_ncol,
                      contractElem_deleteElem_comm hef.symm,
                      numBasesContaining_eq_numBases_contractElem hf_nl_del]
                  by_cases hCeg : M.IsCircuit {e, g}
                  · have he_g_loop : (M ／ {g}).IsLoop e :=
                      (contractElem_isLoop_iff_isCircuit_pair he_nl hg_nl heg).mpr hCeg
                    have hsplit_g : numBasesContaining M g = numBasesContaining (M ＼ {e}) g := by
                      rw [numBasesContaining_eq_numBases_contractElem hg_nl,
                        ← numBases_deleteElem_of_isLoop_or_isColoop (Or.inl he_g_loop),
                        contractElem_deleteElem_comm heg.symm,
                        numBasesContaining_eq_numBases_contractElem hg_nl_del]
                    have hpos : 0 < numBases ((M ／ {f}) ／ {e}) := numBases_pos
                    omega
                  · have he_g_mem : e ∈ (M ／ {g}).E := by
                      rw [contract_ground]; exact ⟨heE, heg⟩
                    have he_g_nloop : ¬ (M ／ {g}).IsLoop e := by
                      rw [contractElem_isLoop_iff_isCircuit_pair he_nl hg_nl heg]
                      exact hCeg
                    have he_g_ncol : ¬ (M ／ {g}).IsColoop e := by
                      rw [contractElem_isColoop_iff heg]
                      exact hlc.2
                    have hcon_fg : IsFreer (M ／ {e}) f g :=
                      hfg.contract (fun h ↦ hef (mem_singleton_iff.mp h).symm)
                        (fun h ↦ heg (mem_singleton_iff.mp h).symm)
                    have hf_nl_con : (M ／ {e}).IsNonloop f := by
                      rw [← not_isLoop_iff hcon_fg.mem_ground_left,
                        contractElem_isLoop_iff_isCircuit_pair hf_nl he_nl hef.symm, pair_comm]
                      exact hCef
                    have hg_nl_con : (M ／ {e}).IsNonloop g := by
                      rw [← not_isLoop_iff hcon_fg.mem_ground_right,
                        contractElem_isLoop_iff_isCircuit_pair hg_nl he_nl heg.symm, pair_comm]
                      exact hCeg
                    have hcomm_f : (M ／ {f}) ／ {e} = (M ／ {e}) ／ {f} := by
                      rw [contract_contract, union_comm, ← contract_contract]
                    have hcomm_g : (M ／ {g}) ／ {e} = (M ／ {e}) ／ {g} := by
                      rw [contract_contract, union_comm, ← contract_contract]
                    have hsplit_g : numBasesContaining M g =
                        numBasesContaining (M ＼ {e}) g + numBasesContaining (M ／ {e}) g := by
                      rw [numBasesContaining_eq_numBases_contractElem hg_nl,
                        numBases_eq_add_deleteElem_contractElem he_g_mem he_g_nloop he_g_ncol,
                        contractElem_deleteElem_comm heg.symm,
                        numBasesContaining_eq_numBases_contractElem hg_nl_del, hcomm_g,
                        numBasesContaining_eq_numBases_contractElem hg_nl_con]
                    have hsplit_f' : numBasesContaining M f =
                        numBasesContaining (M ＼ {e}) f + numBasesContaining (M ／ {e}) f := by
                      rw [hsplit_f, hcomm_f,
                        numBasesContaining_eq_numBases_contractElem hf_nl_con]
                    have hcon_le : numBasesContaining (M ／ {e}) g ≤
                        numBasesContaining (M ／ {e}) f :=
                      numBasesContaining_ge_of_isFreer hcon_fg
                    have heq_del : numBasesContaining (M ＼ {e}) f =
                        numBasesContaining (M ＼ {e}) g := by
                      omega
                    exact isClone_of_numBasesContaining_eq_aux n (M ＼ {e}) (by omega)
                      hdel_fg heq_del
            have hnot_gf : ¬ IsFreer M g f := fun hgf ↦
              hncl (isClone_iff_isFreer_and_isFreer.mpr
                ⟨hfg.mem_ground_left, hfg.mem_ground_right, Or.inr ⟨hfg, hgf⟩⟩)
            rw [isFreer_def] at hnot_gf
            push Not at hnot_gf
            obtain ⟨C, hC, hgC, hfclC⟩ :=
              hnot_gf hfg.mem_ground_right hfg.mem_ground_left hfg.ne.symm
            have hfC : f ∉ C := fun hfC ↦
              hfclC (M.mem_closure_of_mem' hfC hfg.mem_ground_left)
            have hEsub : M.E ⊆ insert f C := by
              intro e heE
              by_contra henot
              have hef : e ≠ f := fun h ↦ henot (h ▸ mem_insert f C)
              have heC : e ∉ C := fun h ↦ henot (mem_insert_of_mem f h)
              have heg : e ≠ g := fun h ↦ heC (h ▸ hgC)
              have hefg : e ∉ ({f, g} : Set α) := by
                simp only [mem_insert_iff, mem_singleton_iff]
                rintro (rfl | rfl) <;> contradiction
              have hcl_del := hclone_del e ⟨heE, hefg⟩
              have hgf_del : IsFreer (M ＼ {e}) g f := by
                rcases (isClone_iff_isFreer_and_isFreer.mp hcl_del).2.2 with heq' | ⟨_, hgf'⟩
                · exact False.elim (hfg.ne heq')
                · exact hgf'
              have hC_del : (M ＼ {e}).IsCircuit C :=
                delete_isCircuit_iff.mpr ⟨hC, disjoint_singleton_right.mpr heC⟩
              have hfcl_del : f ∈ (M ＼ {e}).closure C :=
                ((isFreer_def (M ＼ {e}) g f).mp hgf_del).2.2.2 C hC_del hgC
              have hdisj_C : Disjoint C ({e} : Set α) := disjoint_singleton_right.mpr heC
              rw [delete_closure_eq, sdiff_eq_left.mpr hdisj_C] at hfcl_del
              exact hfclC hfcl_del.1
            have hCeq : C = M.E \ {f} := by
              ext x
              refine ⟨fun hxC ↦ ⟨hC.subset_ground hxC, fun hxf ↦ hfC (hxf ▸ hxC)⟩,
                fun ⟨hxE, hxf⟩ ↦ (mem_insert_iff.mp (hEsub hxE)).resolve_left hxf⟩
            rw [hCeq] at hfclC
            exact hf_coloop ((isColoop_iff_notMem_closure_compl hfg.mem_ground_left).mpr hfclC)

/-- **Basis Equality Characterization**: if `f` is freer than `g` in a finite matroid `M`, then
`f` and `g` belong to equally many bases of `M` if and only if `f` and `g` are clones in `M`. -/
theorem isClone_iff_numBasesContaining_eq [M.Finite] (hfg : IsFreer M f g) :
    numBasesContaining M f = numBasesContaining M g ↔ M.IsClone f g :=
  ⟨fun heq ↦ isClone_of_numBasesContaining_eq_aux M.E.ncard M le_rfl hfg heq,
    numBasesContaining_eq_of_isClone⟩

end BasisClones

end Papers.arxiv_2501_15606
