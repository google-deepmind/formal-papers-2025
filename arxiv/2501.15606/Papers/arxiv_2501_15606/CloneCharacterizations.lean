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
import PaperLib.Combinatorics.MatroidRelaxation.Basic
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Tactic.FinCases

/-!
# Clone Characterizations via Counting Invariants for `arXiv:2501.15606`

Formalizes the hyperplane, circuit, and truncated rank-`k` flat equality characterizations of
matroid clones together with the rank-5 cosimple spanning-circuit counterexample:

- Hyperplane equality characterization
  (`isClone_delete_parallel_iff_numHyperplanesContaining_eq`), with internal sublemmas for the
  rank `≥ 2` case.
- Circuit equality characterization via duality
  (`isClone_contract_series_iff_numCircuitsContaining_eq`).
- Rank-5 cosimple matroid counterexample (`cosimpleCounterexample`,
  `cosimple_rank_five_counterexample`) showing that equality of spanning-circuit counts does not
  force two elements to be clones even in a cosimple matroid.
- Truncation and iterated-truncation rank-`k` flat equality characterizations
  (`isClone_truncate_delete_parallel_iff_numRankFlatsContaining_eq`,
  `isClone_truncIter_delete_parallel_iff_numRankFlatsContaining_eq`).

## Source correspondence

In `tutte_rpwm.tex`:
- `\label{hypclones}` (Proposition 12, including Sublemmas 12.1 and 12.2):
  `isClone_delete_parallel_iff_numHyperplanesContaining_eq`.
- `\label{ccteq}` (Corollary 13): `isClone_contract_series_iff_numCircuitsContaining_eq`.
- Section 4 remark (`tutte_rpwm.tex:578-580`): `cosimpleCounterexampleM1`,
  `cosimpleCounterexample`, `cosimple_rank_five_counterexample`.
- `\label{trunc}` (Corollary 14):
  `isClone_truncate_delete_parallel_iff_numRankFlatsContaining_eq`.
- Section 4 final corollary (Corollary 15):
  `isClone_truncIter_delete_parallel_iff_numRankFlatsContaining_eq`.
-/

public section

open Set Function Matroid

namespace Papers.arxiv_2501_15606

section HyperplaneAndCircuitClones

variable {α : Type*} {M : Matroid α} {f g x y : α}

private lemma rk_lt_rk_of_isFlat_ssubset' [RankFinite M] {F₁ F₂ : Set α}
    (hF₁ : M.IsFlat F₁) (hF₂ : F₂ ⊆ M.E) (hss : F₁ ⊂ F₂) : M.rk F₁ < M.rk F₂ := by
  obtain ⟨e, heF₂, heF₁⟩ := exists_of_ssubset hss
  have hecl : e ∉ M.closure F₁ := by rwa [hF₁.closure]
  have h1 := M.eRk_insert_eq_add_one ⟨hF₂ heF₂, hecl⟩
  have hfin1 : M.IsRkFinite (insert e F₁) := M.isRkFinite_set _
  have hfin2 : M.IsRkFinite F₁ := M.isRkFinite_set _
  rw [← cast_rk_eq hfin1, ← cast_rk_eq hfin2, ← Nat.cast_one, ← Nat.cast_add, Nat.cast_inj] at h1
  have hle : M.rk (insert e F₁) ≤ M.rk F₂ := M.rk_mono (insert_subset heF₂ hss.subset)
  omega

private lemma isHyperplane_mapEquiv_iff [M.Finite] {σ : Equiv.Perm α}
    (hmap : M.mapEquiv σ = M) {H : Set α} (hH : H ⊆ M.E) :
    M.IsHyperplane (σ '' H) ↔ M.IsHyperplane H := by
  have hground : σ '' M.E = M.E := by
    have hEq := congrArg Matroid.E hmap
    rwa [mapEquiv_ground_eq] at hEq
  have hmem : ∀ x : α, x ∈ M.E ↔ σ x ∈ M.E := fun x ↦
    ⟨fun hx ↦ hground ▸ mem_image_of_mem σ hx, fun hx ↦ by
      rw [← hground] at hx
      rcases hx with ⟨y, hy, hyx⟩
      exact (σ.injective hyx) ▸ hy⟩
  let g : M.E ≃ M.E := σ.subtypeEquiv hmem
  let e : M.Iso M := Iso.ofForallIndep g fun I ↦ by
    have hEq := congrArg (fun K ↦ K.Indep ((↑) '' (g '' I))) hmap
    rw [mapEquiv_indep_iff] at hEq
    have himg : σ.symm '' ((↑) '' (g '' I)) = (↑) '' I := by
      ext z
      simp only [mem_image, g, Equiv.subtypeEquiv_apply]
      constructor
      · rintro ⟨_, ⟨_, ⟨w, hwI, rfl⟩, rfl⟩, rfl⟩
        exact ⟨w, hwI, (σ.symm_apply_apply w).symm⟩
      · rintro ⟨w, hwI, rfl⟩
        exact ⟨σ w, ⟨⟨σ w, (hmem w.1).mp w.2⟩, ⟨w, hwI, rfl⟩, rfl⟩, σ.symm_apply_apply w⟩
    rw [himg] at hEq
    exact hEq.to_iff
  have himg : e.image H = σ '' H := by
    ext z
    simp only [e, Iso.image_def, Iso.ofForallIndep_toEquiv, mem_image, mem_preimage,
      g, Equiv.subtypeEquiv_apply]
    constructor
    · rintro ⟨_, ⟨x, hxH, rfl⟩, rfl⟩
      exact ⟨x.1, hxH, rfl⟩
    · rintro ⟨c, hcH, rfl⟩
      exact ⟨⟨σ c, (hmem c).mp (hH hcH)⟩, ⟨⟨c, hH hcH⟩, hcH, rfl⟩, rfl⟩
  rw [← himg, isHyperplane_iff_rk_add_one_eq_rank, isHyperplane_iff_rk_add_one_eq_rank,
    e.isFlat_image_iff hH, e.rk_image hH, e.rank_eq]

private lemma numHyperplanesContaining_eq_of_isClone [M.Finite] {a b : α}
    (hcl : M.IsClone a b) :
    numHyperplanesContaining M a = numHyperplanesContaining M b := by
  let _ : DecidableEq α := Classical.decEq α
  rw [numHyperplanesContaining_def, numHyperplanesContaining_def]
  let σ : Equiv.Perm α := Equiv.swap a b
  have hground : σ '' M.E = M.E := by
    have hEq : (M.mapEquiv σ).E = M.E := congrArg Matroid.E hcl.mapEquiv_swap
    rwa [mapEquiv_ground_eq] at hEq
  have hinv : ∀ S : Set α, σ '' (σ '' S) = S := by
    intro S
    ext z
    simp only [mem_image, σ]
    exact ⟨by rintro ⟨u, ⟨v, hvS, rfl⟩, rfl⟩; simpa using hvS,
      fun hz ↦ ⟨σ z, ⟨z, hz, rfl⟩, by simp [σ]⟩⟩
  refine BijOn.ncard_eq (f := fun H ↦ σ '' H) ⟨?_, ?_, ?_⟩
  · rintro H ⟨hH, haH⟩
    exact ⟨(isHyperplane_mapEquiv_iff hcl.mapEquiv_swap hH.subset_ground).mpr hH,
      ⟨a, haH, Equiv.swap_apply_left a b⟩⟩
  · intro H₁ _ H₂ _ heq
    have h := congrArg (fun S ↦ σ '' S) heq
    simpa only [hinv] using h
  · rintro H' ⟨hH', hbH'⟩
    have hsub : σ '' H' ⊆ M.E := hground ▸ image_mono hH'.subset_ground
    refine ⟨σ '' H', ⟨(isHyperplane_mapEquiv_iff hcl.mapEquiv_swap hsub).mp (by rwa [hinv]),
      ⟨b, hbH', Equiv.swap_apply_right a b⟩⟩, hinv H'⟩

private lemma parallel_delete_iff {D : Set α} (hx : x ∉ D) (hy : y ∉ D) :
    (M ＼ D).Parallel x y ↔ M.Parallel x y := by
  rw [parallel_iff_rk, parallel_iff_rk, delete_rk_eq, delete_rk_eq, delete_rk_eq,
    sdiff_eq_left.mpr (disjoint_singleton_left.mpr hx),
    sdiff_eq_left.mpr (disjoint_singleton_left.mpr hy)]
  have hxy : ({x, y} : Set α) \ D = {x, y} := by
    rw [sdiff_eq_left, disjoint_left]
    intro z hz
    rcases mem_insert_iff.mp hz with rfl | hzy
    · exact hx
    · rwa [mem_singleton_iff.mp hzy]
  rw [hxy]

private lemma numHyperplanesContaining_delete_parallel_sdiff [M.Finite]
    (hfg : IsFreer M f g) (z : α) (hz : z ∈ ({f, g} : Set α)) :
    numHyperplanesContaining M z =
      numHyperplanesContaining (M ＼ (M.parallelClass g \ {f, g})) z := by
  let P : Set α := M.parallelClass g \ {f, g}
  let L : Matroid α := M ＼ P
  change numHyperplanesContaining M z = numHyperplanesContaining L z
  have hzP : z ∉ P := fun h ↦ h.2 hz
  by_cases hg_loop : M.IsLoop g
  · have hP : P = ∅ := by
      rw [show P = M.parallelClass g \ {f, g} from rfl,
        parallelClass_eq_empty_of_not_isNonloop hg_loop.not_isNonloop, empty_sdiff]
    have hL : L = M := by simp [L, hP]
    rw [hL]
  · have hgP : g ∉ P := fun h ↦ h.2 (mem_insert_of_mem f rfl)
    have hcl_ground : M.closure (M.E \ P) = M.E := by
      refine Subset.antisymm (M.closure_subset_ground _) fun w hwE ↦ ?_
      by_cases hwP : w ∈ P
      · have hpar : M.Parallel g w := (mem_parallelClass_iff).mp hwP.1
        have hwcl : w ∈ M.closure {g} := (parallel_iff_mem_closure.mp hpar).2.2
        exact M.closure_mono (singleton_subset_iff.mpr (show g ∈ M.E \ P from
          ⟨hfg.mem_ground_right, hgP⟩)) hwcl
      · exact M.mem_closure_of_mem' ⟨hwE, hwP⟩ hwE
    have hL_rank : L.rank = M.rank := by
      rw [← rk_ground L, delete_ground, delete_rk_eq, sdiff_sdiff_left, union_self,
        ← rk_closure_eq M (M.E \ P), hcl_ground, rk_ground]
    have hcl_hyp : ∀ {H : Set α}, M.IsHyperplane H → M.closure (H \ P) = H := by
      intro H hH
      by_cases hgH : g ∈ H
      · refine Subset.antisymm
          ((M.closure_subset_closure sdiff_subset).trans_eq hH.isFlat.closure) fun w hwH ↦ ?_
        by_cases hwP : w ∈ P
        · have hpar : M.Parallel g w := (mem_parallelClass_iff).mp hwP.1
          have hwcl : w ∈ M.closure {g} := (parallel_iff_mem_closure.mp hpar).2.2
          exact M.closure_mono (singleton_subset_iff.mpr (show g ∈ H \ P from ⟨hgH, hgP⟩)) hwcl
        · exact M.mem_closure_of_mem' ⟨hwH, hwP⟩ (hH.subset_ground hwH)
      · have hdisj : Disjoint H P := by
          rw [disjoint_left]
          intro w hwH hwP
          have hpar : M.Parallel w g := ((mem_parallelClass_iff).mp hwP.1).symm
          have hgcl : g ∈ M.closure {w} := (parallel_iff_mem_closure.mp hpar).2.2
          exact hgH ((M.closure_subset_closure (singleton_subset_iff.mpr hwH)).trans_eq
            hH.isFlat.closure hgcl)
        rw [sdiff_eq_left.mpr hdisj, hH.isFlat.closure]
    rw [numHyperplanesContaining_def, numHyperplanesContaining_def]
    refine BijOn.ncard_eq (f := fun H ↦ H \ P) ⟨?_, ?_, ?_⟩
    · rintro H ⟨hH, hzH⟩
      refine ⟨?_, hzH, hzP⟩
      rw [L.isHyperplane_iff_rk_add_one_eq_rank]
      have hflat : L.IsFlat (H \ P) := by
        rw [isFlat_iff_closure_eq]
        refine Subset.antisymm ?_ (L.subset_closure _ (sdiff_subset_sdiff_left hH.subset_ground))
        rw [delete_closure_eq, sdiff_sdiff_left, union_self]
        exact sdiff_subset_sdiff_left
          ((M.closure_subset_closure sdiff_subset).trans_eq hH.isFlat.closure)
      refine ⟨hflat, ?_⟩
      have hrk : L.rk (H \ P) = M.rk H := by
        rw [delete_rk_eq, sdiff_sdiff_left, union_self, ← rk_closure_eq M (H \ P), hcl_hyp hH]
      rw [hrk, hL_rank]
      exact (M.isHyperplane_iff_rk_add_one_eq_rank.mp hH).2
    · intro H₁ ⟨hH₁, _⟩ H₂ ⟨hH₂, _⟩ heq
      have h1 := congrArg M.closure heq
      rwa [hcl_hyp hH₁, hcl_hyp hH₂] at h1
    · rintro H' ⟨hH', hzH'⟩
      have hH'sub : H' ⊆ M.E \ P := hH'.subset_ground
      have hdisj : Disjoint H' P := disjoint_sdiff_left.mono_left hH'sub
      have hrkH : M.rk (M.closure H') = L.rk H' := by
        rw [rk_closure_eq, delete_rk_eq, sdiff_eq_left.mpr hdisj]
      have hH : M.IsHyperplane (M.closure H') := by
        rw [M.isHyperplane_iff_rk_add_one_eq_rank]
        refine ⟨M.isFlat_closure H', ?_⟩
        rw [hrkH, ← hL_rank]
        exact (L.isHyperplane_iff_rk_add_one_eq_rank.mp hH').2
      have hdiff : M.closure H' \ P = H' := by
        have h1 := hH'.isFlat.closure
        rwa [delete_closure_eq, sdiff_eq_left.mpr hdisj] at h1
      refine ⟨M.closure H', ⟨hH, ?_⟩, hdiff⟩
      rw [← hdiff] at hzH'
      exact hzH'.1

private lemma delete_parallel_sdiff_rank_eq (hfg : IsFreer M f g) :
    (M ＼ (M.parallelClass g \ {f, g})).rank = M.rank := by
  let P : Set α := M.parallelClass g \ {f, g}
  have hgP : g ∉ P := fun h ↦ h.2 (mem_insert_of_mem f rfl)
  have hcl_ground : M.closure (M.E \ P) = M.E := by
    refine Subset.antisymm (M.closure_subset_ground _) fun w hwE ↦ ?_
    by_cases hwP : w ∈ P
    · have hpar : M.Parallel g w := (mem_parallelClass_iff).mp hwP.1
      have hwcl : w ∈ M.closure {g} := (parallel_iff_mem_closure.mp hpar).2.2
      exact M.closure_mono (singleton_subset_iff.mpr (show g ∈ M.E \ P from
        ⟨hfg.mem_ground_right, hgP⟩)) hwcl
    · exact M.mem_closure_of_mem' ⟨hwE, hwP⟩ hwE
  rw [← rk_ground (M ＼ P), delete_ground, delete_rk_eq, sdiff_sdiff_left, union_self,
    ← rk_closure_eq M (M.E \ P), hcl_ground, rk_ground]

private lemma isClone_delete_parallel_of_rank_one [M.Finite]
    (hfg : IsFreer M f g) (hr1 : M.rank = 1) (hg_loop : ¬ M.IsLoop g) :
    (M ＼ (M.parallelClass g \ {f, g})).IsClone f g := by
  have hf_loop : ¬ M.IsLoop f := hfg.not_isLoop_left_of_not_isLoop_right hg_loop
  have hf_nl : M.IsNonloop f := isNonloop_of_not_isLoop hfg.mem_ground_left hf_loop
  have hg_nl : M.IsNonloop g := isNonloop_of_not_isLoop hfg.mem_ground_right hg_loop
  have hrkf : M.rk {f} = 1 := by rw [hf_nl.indep.rk_eq_ncard, ncard_singleton]
  have hrkg : M.rk {g} = 1 := by rw [hg_nl.indep.rk_eq_ncard, ncard_singleton]
  have hrkfg : M.rk {f, g} = 1 := by
    refine le_antisymm ((M.rk_le_rank {f, g}).trans_eq hr1) ?_
    rw [← hrkf]
    exact M.rk_mono (singleton_subset_iff.mpr (mem_insert f {g}))
  have hpar : M.Parallel f g := parallel_iff_rk.mpr ⟨hrkf, hrkg, hrkfg⟩
  have hfP : f ∉ M.parallelClass g \ {f, g} := fun h ↦ h.2 (mem_insert f {g})
  have hgP : g ∉ M.parallelClass g \ {f, g} := fun h ↦ h.2 (mem_insert_of_mem f rfl)
  exact isClone_of_isParallel ((parallel_delete_iff hfP hgP).mpr hpar)

private lemma prop12_psi_mem_Hfg {L : Matroid α} [L.Finite]
    (hr2 : 2 ≤ L.rank) (hLfg : IsFreer L f g)
    {J B : Set α} (hJ : L.IsHyperplane J ∧ g ∈ J ∧ f ∉ J)
    (hBJ : L.IsBasis B J) (hgB : g ∈ B) :
    L.IsHyperplane (insert f (L.closure (B \ {g}))) ∧
      f ∈ insert f (L.closure (B \ {g})) ∧ g ∉ insert f (L.closure (B \ {g})) := by
  have hBfin : B.Finite := hBJ.indep.finite
  have hBcard : B.ncard = L.rank - 1 := by
    have h1 := (L.isHyperplane_iff_rk_add_one_eq_rank.mp hJ.1).2
    rw [hBJ.rk_eq_ncard] at h1
    omega
  have hBscard : (B \ {g}).ncard = L.rank - 2 := by
    have h1 := ncard_sdiff_singleton_add_one hgB hBfin
    omega
  have hBs_ind : L.Indep (B \ {g}) := hBJ.indep.sdiff {g}
  have hrk_cl : L.rk (L.closure (B \ {g})) = L.rank - 2 := by
    rw [rk_closure_eq, hBs_ind.rk_eq_ncard, hBscard]
  have hfnot : f ∉ L.closure (B \ {g}) := by
    intro hfcl
    have hfB : f ∉ B \ {g} := fun h ↦ hJ.2.2 (hBJ.subset h.1)
    obtain ⟨C, hCss, hC, hfC⟩ := exists_isCircuit_of_mem_closure hfcl hfB
    have hgcl : g ∈ L.closure C := (isFreer_def L f g).mp hLfg |>.2.2.2 C hC hfC
    have hCsub : L.closure C ⊆ L.closure (B \ {g}) := by
      refine (L.closure_subset_closure fun w hwC ↦ ?_).trans_eq (L.closure_closure _)
      rcases mem_insert_iff.mp (hCss hwC) with rfl | hwB
      · exact hfcl
      · exact L.mem_closure_of_mem' hwB (hBs_ind.subset_ground hwB)
    exact (hBJ.indep.notMem_closure_sdiff_of_mem hgB) (hCsub hgcl)
  let F : Set α := insert f (L.closure (B \ {g}))
  have hrkF : L.rk F = L.rank - 1 := by
    have hclF : L.rk F = L.rk (L.closure (B \ {g})) + 1 := by
      have hfnot' : f ∉ L.closure (L.closure (B \ {g})) := by
        rwa [L.closure_closure (B \ {g})]
      have h1 := L.eRk_insert_eq_add_one (X := L.closure (B \ {g})) ⟨hLfg.mem_ground_left, hfnot'⟩
      have hfin1 : L.IsRkFinite (insert f (L.closure (B \ {g}))) := L.isRkFinite_set _
      have hfin2 : L.IsRkFinite (L.closure (B \ {g})) := L.isRkFinite_set _
      rw [← cast_rk_eq hfin1, ← cast_rk_eq hfin2, ← Nat.cast_one, ← Nat.cast_add, Nat.cast_inj]
        at h1
      exact h1
    rw [hclF, hrk_cl]
    omega
  have hclF_hyp : L.IsHyperplane (L.closure F) := by
    rw [L.isHyperplane_iff_rk_add_one_eq_rank]
    refine ⟨L.isFlat_closure F, ?_⟩
    rw [rk_closure_eq, hrkF]
    omega
  have hgnot_clF : g ∉ L.closure F := by
    intro hgclF
    have hBsub : B ⊆ L.closure F := by
      intro w hwB
      by_cases hwg : w = g
      · rwa [hwg]
      · exact L.subset_closure F (insert_subset hLfg.mem_ground_left (L.closure_subset_ground _))
          (mem_insert_of_mem f (L.mem_closure_of_mem' ⟨hwB, hwg⟩ (hBJ.indep.subset_ground hwB)))
    have hJsub : J ⊆ L.closure F := by
      calc J ⊆ L.closure J := L.subset_closure J hJ.1.subset_ground
        _ = L.closure B := hBJ.closure_eq_closure.symm
        _ ⊆ L.closure (L.closure F) := L.closure_subset_closure hBsub
        _ = L.closure F := L.closure_closure F
    have hEq : L.closure F = J :=
      Subset.antisymm (hJ.1.2 ⟨L.isFlat_closure F, hclF_hyp.ssubset_ground⟩ hJsub) hJsub
    have hfmem : f ∈ L.closure F :=
      L.mem_closure_of_mem' (mem_insert f _) hLfg.mem_ground_left
    rw [hEq] at hfmem
    exact hJ.2.2 hfmem
  have hf_coloop : (L ↾ L.closure F).IsColoop f := by
    by_contra hnc
    have hf_clF : f ∈ (L ↾ L.closure F).E :=
      L.mem_closure_of_mem' (mem_insert f _) hLfg.mem_ground_left
    obtain ⟨C, hC, hfC⟩ := exists_mem_isCircuit_of_not_isColoop hf_clF hnc
    rw [restrict_isCircuit_iff (L.closure_subset_ground F)] at hC
    have hgclC : g ∈ L.closure C := (isFreer_def L f g).mp hLfg |>.2.2.2 C hC.1 hfC
    have hgclF : g ∈ L.closure F :=
      (L.closure_subset_closure hC.2).trans_eq (L.closure_closure F) hgclC
    exact hgnot_clF hgclF
  have hf_not_cl_diff : f ∉ L.closure (L.closure F \ {f}) := by
    intro hfcl
    have hf_coloop' := (isColoop_iff_notMem_closure_compl (M := L ↾ L.closure F)
      (L.mem_closure_of_mem' (mem_insert f _) hLfg.mem_ground_left)).mp hf_coloop
    rw [restrict_ground_eq, restrict_closure_eq _ sdiff_subset (L.closure_subset_ground F)]
      at hf_coloop'
    exact hf_coloop' ⟨hfcl, L.mem_closure_of_mem' (mem_insert f _) hLfg.mem_ground_left⟩
  have hsub_diff : L.closure (B \ {g}) ⊆ L.closure F \ {f} := by
    intro w hw
    exact ⟨L.mem_closure_of_mem' (mem_insert_of_mem f hw) (L.closure_subset_ground _ hw),
      fun hwf ↦ hfnot (hwf ▸ hw)⟩
  have hrk_diff : L.rk (L.closure F \ {f}) = L.rank - 2 := by
    have hfnot' : f ∉ L.closure (L.closure F \ {f}) := hf_not_cl_diff
    have h1 := L.eRk_insert_eq_add_one (X := L.closure F \ {f}) ⟨hLfg.mem_ground_left, hfnot'⟩
    have hins : insert f (L.closure F \ {f}) = L.closure F := by
      rw [insert_sdiff_singleton, insert_eq_of_mem (L.mem_closure_of_mem' (mem_insert f _)
        hLfg.mem_ground_left)]
    rw [hins] at h1
    have hfin1 : L.IsRkFinite (L.closure F) := L.isRkFinite_set _
    have hfin2 : L.IsRkFinite (L.closure F \ {f}) := L.isRkFinite_set _
    rw [← cast_rk_eq hfin1, ← cast_rk_eq hfin2, ← Nat.cast_one, ← Nat.cast_add, Nat.cast_inj]
      at h1
    have hrk_clF : L.rk (L.closure F) = L.rank - 1 := by rw [rk_closure_eq, hrkF]
    omega
  have hdiff_eq : L.closure (B \ {g}) = L.closure F \ {f} := by
    by_contra hne
    have hss : L.closure (B \ {g}) ⊂ L.closure F \ {f} :=
      ssubset_iff_subset_ne.mpr ⟨hsub_diff, hne⟩
    have hlt := rk_lt_rk_of_isFlat_ssubset' (L.isFlat_closure (B \ {g}))
      (sdiff_subset.trans (L.closure_subset_ground F)) hss
    rw [hrk_cl, hrk_diff] at hlt
    exact lt_irrefl _ hlt
  have hFeq : L.closure F = F := by
    have hins : insert f (L.closure F \ {f}) = L.closure F := by
      rw [insert_sdiff_singleton, insert_eq_of_mem (L.mem_closure_of_mem' (mem_insert f _)
        hLfg.mem_ground_left)]
    rw [← hins, ← hdiff_eq]
  change L.IsHyperplane F ∧ f ∈ F ∧ g ∉ F
  rw [← hFeq]
  exact ⟨hclF_hyp, L.mem_closure_of_mem' (mem_insert f _) hLfg.mem_ground_left, hgnot_clF⟩

private lemma prop12_eq_of_image_basis {L : Matroid α} [L.Finite]
    {J₁ J₂ B₁ B₂ : Set α}
    (hJ₁ : L.IsHyperplane J₁ ∧ g ∈ J₁ ∧ f ∉ J₁)
    (hJ₂ : L.IsHyperplane J₂ ∧ g ∈ J₂ ∧ f ∉ J₂)
    (hB₁ : L.IsBasis B₁ J₁) (hB₂ : L.IsBasis B₂ J₂)
    (heq : insert f (L.closure (B₁ \ {g})) = insert f (L.closure (B₂ \ {g}))) :
    J₁ = J₂ := by
  by_contra hJne
  have hf1 : f ∉ L.closure (B₁ \ {g}) := fun hfcl ↦
    hJ₁.2.2 ((L.closure_subset_closure (sdiff_subset.trans hB₁.subset)).trans_eq
      hJ₁.1.isFlat.closure hfcl)
  have hf2 : f ∉ L.closure (B₂ \ {g}) := fun hfcl ↦
    hJ₂.2.2 ((L.closure_subset_closure (sdiff_subset.trans hB₂.subset)).trans_eq
      hJ₂.1.isFlat.closure hfcl)
  have hcl_eq : L.closure (B₁ \ {g}) = L.closure (B₂ \ {g}) := by
    have h1 := congrArg (fun S ↦ S \ {f}) heq
    rwa [insert_sdiff_self_of_notMem hf1, insert_sdiff_self_of_notMem hf2] at h1
  have hB₁_sub : B₁ ⊆ J₁ ∩ J₂ := by
    intro w hwB
    by_cases hwg : w = g
    · rw [hwg]; exact ⟨hJ₁.2.1, hJ₂.2.1⟩
    · have hw1 : w ∈ L.closure (B₁ \ {g}) :=
        L.mem_closure_of_mem' ⟨hwB, hwg⟩ (hB₁.indep.subset_ground hwB)
      have hw2 : w ∈ L.closure (B₂ \ {g}) := hcl_eq ▸ hw1
      have hsub1 : L.closure (B₁ \ {g}) ⊆ J₁ :=
        (L.closure_subset_closure (sdiff_subset.trans hB₁.subset)).trans_eq hJ₁.1.isFlat.closure
      have hsub2 : L.closure (B₂ \ {g}) ⊆ J₂ :=
        (L.closure_subset_closure (sdiff_subset.trans hB₂.subset)).trans_eq hJ₂.1.isFlat.closure
      exact ⟨hsub1 hw1, hsub2 hw2⟩
  have hss : J₁ ∩ J₂ ⊂ J₁ := by
    refine ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun hEq ↦ hJne ?_⟩
    have hsub : J₁ ⊆ J₂ := hEq ▸ inter_subset_right
    exact Subset.antisymm hsub (hJ₁.1.2 ⟨hJ₂.1.isFlat, hJ₂.1.ssubset_ground⟩ hsub)
  have hlt : L.rk (J₁ ∩ J₂) < L.rk J₁ :=
    rk_lt_rk_of_isFlat_ssubset' (hJ₁.1.isFlat.inter hJ₂.1.isFlat) hJ₁.1.subset_ground hss
  have hrkB₁ : L.rk B₁ = L.rk J₁ := by
    rw [hB₁.indep.rk_eq_ncard, hB₁.rk_eq_ncard]
  have hle : L.rk B₁ ≤ L.rk (J₁ ∩ J₂) := L.rk_mono hB₁_sub
  omega

private lemma prop12_rank_ge_two {L : Matroid α} [L.Finite]
    (hr2 : 2 ≤ L.rank) (hLfg : IsFreer L f g)
    (hnum : numHyperplanesContaining L f = numHyperplanesContaining L g)
    (hg_nl_L : L.IsNonloop g) (hno2 : ∀ h : α, L.IsNonloop h → h ≠ g → L.Indep {g, h}) :
    L.IsClone f g := by
  have hfL : f ∈ L.E := hLfg.mem_ground_left
  have hgL : g ∈ L.E := hLfg.mem_ground_right
  let Hgf : Set (Set α) := {J : Set α | L.IsHyperplane J ∧ g ∈ J ∧ f ∉ J}
  let Hfg : Set (Set α) := {H : Set α | L.IsHyperplane H ∧ f ∈ H ∧ g ∉ H}
  let Hboth : Set (Set α) := {H : Set α | L.IsHyperplane H ∧ f ∈ H ∧ g ∈ H}
  have hfin_all : {H : Set α | L.IsHyperplane H}.Finite :=
    L.ground_finite.powerset.subset fun _ hH ↦ hH.subset_ground
  have hfin_gf : Hgf.Finite := hfin_all.subset fun _ h ↦ h.1
  have hfin_fg : Hfg.Finite := hfin_all.subset fun _ h ↦ h.1
  have hfin_both : Hboth.Finite := hfin_all.subset fun _ h ↦ h.1
  have hcard_eq : Hgf.ncard = Hfg.ncard := by
    have hu1 : {H : Set α | L.IsHyperplane H ∧ f ∈ H} = Hfg ∪ Hboth := by
      ext H; simp only [mem_union, mem_ofPred_eq, Hfg, Hboth]; tauto
    have hu2 : {J : Set α | L.IsHyperplane J ∧ g ∈ J} = Hgf ∪ Hboth := by
      ext J; simp only [mem_union, mem_ofPred_eq, Hgf, Hboth]; tauto
    have hd1 : Disjoint Hfg Hboth := disjoint_left.mpr fun _ h1 h2 ↦ h1.2.2 h2.2.2
    have hd2 : Disjoint Hgf Hboth := disjoint_left.mpr fun _ h1 h2 ↦ h1.2.2 h2.2.1
    rw [numHyperplanesContaining_def, numHyperplanesContaining_def, hu1, hu2,
      ncard_union_eq hd1 hfin_fg hfin_both, ncard_union_eq hd2 hfin_gf hfin_both] at hnum
    omega
  have hbasis_exists : ∀ J ∈ Hgf, ∃ B : Set α, L.IsBasis B J ∧ g ∈ B := by
    intro J hJ
    obtain ⟨B, hBJ, hgB⟩ := hg_nl_L.indep.subset_isBasis_of_subset
      (singleton_subset_iff.mpr hJ.2.1) hJ.1.subset_ground
    exact ⟨B, hBJ, hgB (mem_singleton g)⟩
  classical
  let Bchoice : Set α → Set α := fun J ↦
    if h : J ∈ Hgf then (hbasis_exists J h).choose else ∅
  let ψ : Set α → Set α := fun J ↦ insert f (L.closure (Bchoice J \ {g}))
  have hBchoice_spec : ∀ {J : Set α} (hJ : J ∈ Hgf),
      L.IsBasis (Bchoice J) J ∧ g ∈ Bchoice J := fun {J} hJ ↦ by
    simp only [Bchoice, hJ, ↓reduceDIte]
    exact (hbasis_exists J hJ).choose_spec
  have hψ_maps : MapsTo ψ Hgf Hfg := fun J hJ ↦ by
    obtain ⟨hBJ, hgB⟩ := hBchoice_spec hJ
    exact prop12_psi_mem_Hfg hr2 hLfg hJ hBJ hgB
  have hψ_inj : InjOn ψ Hgf := fun J₁ hJ₁ J₂ hJ₂ heq ↦ by
    obtain ⟨hB₁, _⟩ := hBchoice_spec hJ₁
    obtain ⟨hB₂, _⟩ := hBchoice_spec hJ₂
    exact prop12_eq_of_image_basis hJ₁ hJ₂ hB₁ hB₂ heq
  have hψ_surj : SurjOn ψ Hgf Hfg := by
    have himg_eq : ψ '' Hgf = Hfg :=
      eq_of_subset_of_ncard_le hψ_maps.image_subset
        (by rw [hψ_inj.ncard_image, hcard_eq]) hfin_fg
    exact himg_eq.symm.subset
  have hsub12_2 : ∀ J ∈ Hgf, (L ↾ J).IsColoop g := by
    intro J hJ
    by_contra hnc
    have hg_res : g ∈ (L ↾ J).E := hJ.2.1
    have hgcl_res : g ∈ (L ↾ J).closure (J \ {g}) := by
      by_contra hgnot
      exact hnc ((isColoop_iff_notMem_closure_compl hg_res).mpr hgnot)
    rw [restrict_closure_eq _ sdiff_subset hJ.1.subset_ground] at hgcl_res
    obtain ⟨hBJ, hgB⟩ := hBchoice_spec hJ
    have hex_h : ∃ h ∈ J \ {g}, h ∉ L.closure (Bchoice J \ {g}) := by
      by_contra hno
      push Not at hno
      have hcl_sub : L.closure (J \ {g}) ⊆ L.closure (Bchoice J \ {g}) :=
        (L.closure_subset_closure hno).trans_eq (L.closure_closure _)
      exact hBJ.indep.notMem_closure_sdiff_of_mem hgB (hcl_sub hgcl_res.1)
    obtain ⟨h, ⟨hhJ, hhg⟩, hh_notcl⟩ := hex_h
    have hh_nl : L.IsNonloop h := by
      refine isNonloop_of_not_isLoop (hJ.1.subset_ground hhJ) fun hloop ↦ ?_
      exact hh_notcl (L.closure_subset_closure (empty_subset _) hloop)
    have hgh_ind : L.Indep {g, h} := hno2 h hh_nl hhg
    obtain ⟨B', hB'J, hghB'⟩ := hgh_ind.subset_isBasis_of_subset
      (pair_subset hJ.2.1 hhJ) hJ.1.subset_ground
    have hgB' : g ∈ B' := hghB' (mem_insert g {h})
    have hhB' : h ∈ B' := hghB' (mem_insert_of_mem g rfl)
    let H' : Set α := insert f (L.closure (B' \ {g}))
    have hH'_mem : H' ∈ Hfg := prop12_psi_mem_Hfg hr2 hLfg hJ hB'J hgB'
    obtain ⟨J₀, hJ₀, hψJ₀⟩ := hψ_surj hH'_mem
    obtain ⟨hB₀, _⟩ := hBchoice_spec hJ₀
    have hJeq : J₀ = J := prop12_eq_of_image_basis hJ₀ hJ hB₀ hB'J hψJ₀
    subst hJeq
    have hcl_eq : L.closure (Bchoice J₀ \ {g}) = L.closure (B' \ {g}) := by
      have h1 := congrArg (fun S ↦ S \ {f}) hψJ₀
      have hf1 : f ∉ L.closure (Bchoice J₀ \ {g}) := fun hfcl ↦
        hJ₀.2.2 ((L.closure_subset_closure (sdiff_subset.trans hB₀.subset)).trans_eq
          hJ₀.1.isFlat.closure hfcl)
      have hf2 : f ∉ L.closure (B' \ {g}) := fun hfcl ↦
        hJ₀.2.2 ((L.closure_subset_closure (sdiff_subset.trans hB'J.subset)).trans_eq
          hJ₀.1.isFlat.closure hfcl)
      rwa [insert_sdiff_self_of_notMem hf1, insert_sdiff_self_of_notMem hf2] at h1
    have hh_in_B' : h ∈ L.closure (B' \ {g}) :=
      L.mem_closure_of_mem' ⟨hhB', hhg⟩ (hB'J.indep.subset_ground hhB')
    rw [← hcl_eq] at hh_in_B'
    exact hh_notcl hh_in_B'
  have hLgf : IsFreer L g f := by
    rw [isFreer_iff_forall_isCyclicFlat]
    refine ⟨hgL, hfL, hLfg.ne.symm, fun K hK hgK ↦ ?_⟩
    by_contra hfK
    obtain ⟨B, hBK⟩ := L.exists_isBasis K hK.subset_ground
    have hf_notclB : f ∉ L.closure B := by
      rw [hBK.closure_eq_closure, hK.isFlat.closure]
      exact hfK
    have hins_ind : L.Indep (insert f B) :=
      hBK.indep.insert_indep_iff.mpr (Or.inl ⟨hfL, hf_notclB⟩)
    obtain ⟨BL, hBL, hsubBL⟩ := hins_ind.exists_isBase_superset
    have hfBL : f ∈ BL := hsubBL (mem_insert f B)
    let J : Set α := L.closure (BL \ {f})
    have hfJ : f ∉ J := hBL.indep.notMem_closure_sdiff_of_mem hfBL
    have hJ_hyp : L.IsHyperplane J := by
      rw [L.isHyperplane_iff_rk_add_one_eq_rank]
      refine ⟨L.isFlat_closure _, ?_⟩
      have h1 := ncard_sdiff_singleton_add_one hfBL hBL.finite
      rw [rk_closure_eq, (hBL.indep.sdiff {f}).rk_eq_ncard, h1, hBL.ncard_eq_rank]
    have hBsub : B ⊆ BL \ {f} := by
      intro w hwB
      refine ⟨hsubBL (mem_insert_of_mem f hwB), fun hwf ↦ hfK ?_⟩
      exact hBK.subset (hwf ▸ hwB)
    have hKJ : K ⊆ J := by
      rw [← hK.isFlat.closure, ← hBK.closure_eq_closure]
      exact L.closure_subset_closure hBsub
    have hgJ : g ∈ J := hKJ hgK
    have hcol_g : (L ↾ J).IsColoop g := hsub12_2 J ⟨hJ_hyp, hgJ, hfJ⟩
    have hg_cyc : g ∈ L.cyclicCore K := by rwa [hK.isCyclic.cyclicCore_eq]
    obtain ⟨C, hC_circ, hCK, hgC⟩ := mem_cyclicCore_iff.mp hg_cyc
    have hCJ : (L ↾ J).IsCircuit C :=
      (restrict_isCircuit_iff hJ_hyp.subset_ground).mpr ⟨hC_circ, hCK.trans hKJ⟩
    exact hcol_g.notMem_isCircuit hCJ hgC
  exact (isClone_iff_isFreer_and_isFreer).mpr ⟨hfL, hgL, Or.inr ⟨hLfg, hLgf⟩⟩

/-- **Hyperplane Equality Characterization**: if `f` is freer than `g` in a finite matroid `M`,
then `f` and `g` lie in equally many hyperplanes of `M` if and only if `f` and `g` are clones in
the matroid obtained from `M` by deleting every element outside `{f, g}` parallel to `g`. -/
theorem isClone_delete_parallel_iff_numHyperplanesContaining_eq [M.Finite]
    (hfg : IsFreer M f g) :
    numHyperplanesContaining M f = numHyperplanesContaining M g ↔
      (M ＼ (M.parallelClass g \ {f, g})).IsClone f g := by
  let P : Set α := M.parallelClass g \ {f, g}
  let L : Matroid α := M ＼ P
  change numHyperplanesContaining M f = numHyperplanesContaining M g ↔ L.IsClone f g
  have hfP : f ∉ P := fun h ↦ h.2 (mem_insert f {g})
  have hgP : g ∉ P := fun h ↦ h.2 (mem_insert_of_mem f rfl)
  have hLfg : IsFreer L f g := hfg.delete hfP hgP
  have hLfin : L.Finite := ⟨M.ground_finite.subset (delete_ground M P ▸ sdiff_subset)⟩
  have hmf : numHyperplanesContaining M f = numHyperplanesContaining L f :=
    numHyperplanesContaining_delete_parallel_sdiff hfg f (mem_insert f {g})
  have hmg : numHyperplanesContaining M g = numHyperplanesContaining L g :=
    numHyperplanesContaining_delete_parallel_sdiff hfg g (mem_insert_of_mem f rfl)
  refine ⟨fun hnum ↦ ?_, fun hcl ↦ ?_⟩
  · rw [hmf, hmg] at hnum
    by_cases hg_loop : M.IsLoop g
    · have hP_empty : P = ∅ := by
        rw [show P = M.parallelClass g \ {f, g} from rfl,
          parallelClass_eq_empty_of_not_isNonloop hg_loop.not_isNonloop, empty_sdiff]
      have hL_eq : L = M := by simp [L, hP_empty]
      rw [hL_eq] at hnum ⊢
      by_cases hf_loop : M.IsLoop f
      · exact isClone_of_isLoop hf_loop hg_loop
      · have hf_nl : M.IsNonloop f := isNonloop_of_not_isLoop hfg.mem_ground_left hf_loop
        have hlt := numHyperplanesContaining_lt_numHyperplanes_of_isNonloop hf_nl
        have heq := numHyperplanesContaining_eq_numHyperplanes_of_isLoop hg_loop
        omega
    · have hL_rank : L.rank = M.rank := delete_parallel_sdiff_rank_eq hfg
      have hg_nl : M.IsNonloop g := isNonloop_of_not_isLoop hfg.mem_ground_right hg_loop
      have hr1 : 1 ≤ M.rank := by
        calc
          1 = ({g} : Set α).ncard := (ncard_singleton g).symm
          _ = M.rk {g} := hg_nl.indep.rk_eq_ncard.symm
          _ ≤ M.rank := M.rk_le_rank {g}
      rcases Nat.eq_or_lt_of_le hr1 with hr_eq1 | hr_gt1
      · exact isClone_delete_parallel_of_rank_one hfg hr_eq1.symm hg_loop
      · have hr2 : 2 ≤ L.rank := by omega
        by_cases hpar2 : L.IsCircuit {f, g}
        · exact isClone_of_isParallel ((parallel_iff_isCircuit_of_ne hfg.ne).mpr hpar2)
        · have hg_nl_L : L.IsNonloop g := by
            rw [← indep_singleton, delete_indep_iff, disjoint_singleton_left]
            exact ⟨hg_nl.indep, hgP⟩
          have hno2 : ∀ h : α, L.IsNonloop h → h ≠ g → L.Indep {g, h} := by
            intro h hh_nl hhg
            by_contra hdep
            have hCgh : L.IsCircuit {g, h} := by
              rw [isCircuit_iff_dep_forall_sdiff_singleton_indep]
              refine ⟨⟨hdep, pair_subset ⟨hfg.mem_ground_right, hgP⟩ hh_nl.mem_ground⟩,
                fun z hz ↦ ?_⟩
              rcases mem_insert_iff.mp hz with rfl | hzh
              · rw [pair_sdiff_left hhg.symm]
                exact hh_nl.indep
              · rw [mem_singleton_iff.mp hzh, pair_sdiff_right hhg.symm]
                exact hg_nl_L.indep
            have hMgh : M.Parallel g h := by
              rw [delete_isCircuit_iff] at hCgh
              exact (parallel_iff_isCircuit_of_ne hhg.symm).mpr hCgh.1
            have hhP_not : h ∉ P := fun hhP ↦ (delete_ground M P ▸ hh_nl.mem_ground).2 hhP
            have hh_mem : h ∈ ({f, g} : Set α) := by
              by_contra hhnot
              exact hhP_not ⟨(mem_parallelClass_iff).mpr hMgh, hhnot⟩
            have hhf : h = f := (mem_insert_iff.mp hh_mem).resolve_right (by simpa using hhg)
            subst hhf
            rw [pair_comm] at hCgh
            exact hpar2 hCgh
          exact prop12_rank_ge_two hr2 hLfg hnum hg_nl_L hno2
  · rw [hmf, hmg]
    exact numHyperplanesContaining_eq_of_isClone hcl

/-- **Circuit Equality Characterization**: if `f` is freer than `g` in a finite matroid `M`, then
`f` and `g` lie in equally many circuits of `M` if and only if `f` and `g` are clones in the
matroid obtained from `M` by contracting every element outside `{f, g}` that is in series with
`f`. -/
theorem isClone_contract_series_iff_numCircuitsContaining_eq [M.Finite]
    (hfg : IsFreer M f g) :
    numCircuitsContaining M f = numCircuitsContaining M g ↔
      (M ／ {e ∈ M.E \ {f, g} | M✶.Parallel f e}).IsClone f g := by
  have hdual_fg : IsFreer M✶ g f := hfg.dual
  have hprop := isClone_delete_parallel_iff_numHyperplanesContaining_eq hdual_fg
  have hset : M✶.parallelClass f \ {g, f} = {e ∈ M.E \ {f, g} | M✶.Parallel f e} := by
    ext e
    simp only [mem_sdiff, mem_parallelClass_iff, mem_insert_iff, mem_singleton_iff,
      mem_ofPred_eq]
    refine ⟨fun ⟨hpar, hne⟩ ↦ ⟨⟨hpar.mem_ground_right, ?_⟩, hpar⟩,
      fun ⟨⟨_, hne⟩, hpar⟩ ↦ ⟨hpar, ?_⟩⟩
    · rintro (rfl | rfl) <;> exact hne (by simp)
    · rintro (rfl | rfl) <;> exact hne (by simp)
  have hcirc : numCircuitsContaining M f = numCircuitsContaining M g ↔
      numHyperplanesContaining M✶ g = numHyperplanesContaining M✶ f := by
    rw [numCircuitsContaining_eq_numHyperplanes_sub_dual hfg.mem_ground_left,
      numCircuitsContaining_eq_numHyperplanes_sub_dual hfg.mem_ground_right]
    have hle1 := numHyperplanesContaining_le_numHyperplanes (M := M✶) f
    have hle2 := numHyperplanesContaining_le_numHyperplanes (M := M✶) g
    omega
  rw [hcirc, hprop, hset, ← dual_isClone_iff (M := M ／ _), dual_contract, isClone_comm]

end HyperplaneAndCircuitClones

section Counterexample

private def m1Ground : Finset (Fin 12) := {0, 1, 2, 3, 4, 5}
private def m2Ground : Finset (Fin 12) := {5, 6, 7, 8}
private def m3Ground : Finset (Fin 12) := {5, 9, 10, 11}
private def mGround : Finset (Fin 12) := {0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11}

private def m1IndepPred (I : Finset (Fin 12)) : Prop :=
  I ⊆ m1Ground ∧ I.card ≤ 3 ∧ ¬ ({1, 2, 3} ⊆ I)

private lemma m1IndepPred_empty : m1IndepPred ∅ := by
  refine ⟨Finset.empty_subset _, by simp, fun h ↦ ?_⟩
  exact absurd (h (show (1 : Fin 12) ∈ ({1, 2, 3} : Finset (Fin 12)) by decide)) (by decide)

private lemma m1IndepPred_subset {I J : Finset (Fin 12)} (hJ : m1IndepPred J) (hIJ : I ⊆ J) :
    m1IndepPred I :=
  ⟨hIJ.trans hJ.1, (Finset.card_le_card hIJ).trans hJ.2.1, fun h ↦ hJ.2.2 (h.trans hIJ)⟩

private lemma m1IndepPred_aug {I J : Finset (Fin 12)} (hI : m1IndepPred I)
    (hJ : m1IndepPred J) (hlt : I.card < J.card) :
    ∃ e ∈ J, e ∉ I ∧ m1IndepPred (insert e I) := by
  have hJ3 : J.card ≤ 3 := hJ.2.1
  have hex_elem : ∃ e, e ∈ J \ I := Finset.sdiff_nonempty.mpr fun hsub ↦ by
    have := Finset.card_le_card hsub; omega
  rcases Nat.le_or_eq_of_le_succ (by omega : I.card ≤ 2) with hI1 | hI2
  · obtain ⟨e, he⟩ := hex_elem
    obtain ⟨heJ, heI⟩ := Finset.mem_sdiff.mp he
    have hcard : (insert e I).card ≤ 2 := by rw [Finset.card_insert_of_notMem heI]; omega
    refine ⟨e, heJ, heI, Finset.insert_subset_iff.mpr ⟨hJ.1 heJ, hI.1⟩, by omega, fun hsub ↦ ?_⟩
    have hc := Finset.card_le_card hsub
    have hc3 : ({1, 2, 3} : Finset (Fin 12)).card = 3 := by decide
    omega
  · have hJcard : J.card = 3 := by omega
    by_cases hex : ∃ e ∈ J, e ∉ I ∧ e ∉ ({1, 2, 3} : Finset (Fin 12))
    · obtain ⟨e, heJ, heI, he123⟩ := hex
      have hcard : (insert e I).card = 3 := by rw [Finset.card_insert_of_notMem heI, hI2]
      refine ⟨e, heJ, heI, Finset.insert_subset_iff.mpr ⟨hJ.1 heJ, hI.1⟩, by omega, fun hsub ↦ ?_⟩
      have hEq : ({1, 2, 3} : Finset (Fin 12)) = insert e I :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; decide)
      exact he123 (hEq ▸ Finset.mem_insert_self e I)
    · push Not at hex
      have hI_notsub : ¬ (I ⊆ {1, 2, 3}) := fun hIsub ↦ by
        have hJsub : J ⊆ {1, 2, 3} := fun x hxJ ↦
          if hxI : x ∈ I then hIsub hxI else hex x hxJ hxI
        exact hJ.2.2 (Finset.eq_of_subset_of_card_le hJsub (by rw [hJcard]; decide)).symm.subset
      obtain ⟨e, he⟩ := hex_elem
      obtain ⟨heJ, heI⟩ := Finset.mem_sdiff.mp he
      have hcard : (insert e I).card = 3 := by rw [Finset.card_insert_of_notMem heI, hI2]
      refine ⟨e, heJ, heI, Finset.insert_subset_iff.mpr ⟨hJ.1 heJ, hI.1⟩, by omega, fun hsub ↦ ?_⟩
      have hEq : ({1, 2, 3} : Finset (Fin 12)) = insert e I :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; decide)
      exact hI_notsub (hEq ▸ Finset.subset_insert e I)

/-- The 6-element rank-3 matroid `M₁` on `{0, 1, 2, 3, 4, 5} ⊆ Fin 12` (`0=f`, `1=g`, `2=a`,
`3=b`, `4=c`, `5=p`) whose sole 3-circuit is `{1, 2, 3}`. -/
def cosimpleCounterexampleM1 : Matroid (Fin 12) :=
  (IndepMatroid.ofFinset (m1Ground : Set (Fin 12)) m1IndepPred
    m1IndepPred_empty
    (fun _ _ hJ hIJ ↦ m1IndepPred_subset hJ hIJ)
    (fun _ _ hI hJ hlt ↦ m1IndepPred_aug hI hJ hlt)
    (fun _ hI ↦ Finset.coe_subset.mpr hI.1)).matroid

private lemma cosimpleCounterexampleM1_def :
    cosimpleCounterexampleM1 =
      (IndepMatroid.ofFinset (m1Ground : Set (Fin 12)) m1IndepPred
        m1IndepPred_empty
        (fun _ _ hJ hIJ ↦ m1IndepPred_subset hJ hIJ)
        (fun _ _ hI hJ hlt ↦ m1IndepPred_aug hI hJ hlt)
        (fun _ hI ↦ Finset.coe_subset.mpr hI.1)).matroid := rfl

@[simp] private lemma cosimpleCounterexampleM1_E :
    cosimpleCounterexampleM1.E = (m1Ground : Set (Fin 12)) := rfl

private lemma m1_indep_finset_iff (I : Finset (Fin 12)) :
    cosimpleCounterexampleM1.Indep (I : Set (Fin 12)) ↔
      I ⊆ m1Ground ∧ I.card ≤ 3 ∧ ¬ ({1, 2, 3} ⊆ I) := by
  rw [cosimpleCounterexampleM1_def, IndepMatroid.matroid_Indep]
  exact IndepMatroid.ofFinset_indep (m1Ground : Set (Fin 12)) m1IndepPred _ _ _ _ (I := I)

private lemma m1_indep_iff (I : Set (Fin 12)) :
    cosimpleCounterexampleM1.Indep I ↔
      I ⊆ (m1Ground : Set (Fin 12)) ∧ I.ncard ≤ 3 ∧ ¬ (({1, 2, 3} : Set (Fin 12)) ⊆ I) := by
  have hfin : I.Finite := Set.toFinite I
  rw [← hfin.coe_toFinset, m1_indep_finset_iff, ncard_coe_finset]
  have hcoe : (({1, 2, 3} : Finset (Fin 12)) : Set (Fin 12)) = {1, 2, 3} := by ext x; simp
  rw [Finset.coe_subset, ← hcoe, Finset.coe_subset]

private lemma m1_rank : cosimpleCounterexampleM1.rank = 3 := by
  have hB : cosimpleCounterexampleM1.IsBase (({0, 1, 2} : Finset (Fin 12)) : Set (Fin 12)) := by
    rw [isBase_iff_maximal_indep]
    refine ⟨(m1_indep_finset_iff {0, 1, 2}).mpr (by decide), fun J hJ hsub ↦ ?_⟩
    have hJfin : J.Finite := Set.toFinite J
    rw [← hJfin.coe_toFinset, m1_indep_finset_iff] at hJ
    have hsub' : ({0, 1, 2} : Finset (Fin 12)) ⊆ hJfin.toFinset :=
      fun x hx ↦ hJfin.mem_toFinset.mpr (hsub (Finset.mem_coe.mpr hx))
    have hc : hJfin.toFinset.card ≤ ({0, 1, 2} : Finset (Fin 12)).card := by
      have : ({0, 1, 2} : Finset (Fin 12)).card = 3 := by decide
      omega
    rw [← hJfin.coe_toFinset, Finset.eq_of_subset_of_card_le hsub' hc]
  rw [← hB.ncard_eq_rank, ncard_coe_finset]; decide

/-- First 4-point line `U_{2,4}` on `{5, 6, 7, 8} ⊆ Fin 12`. -/
noncomputable def cosimpleCounterexampleM2 : Matroid (Fin 12) :=
  (unif 2 12) ↾ (m2Ground : Set (Fin 12))

/-- Second 4-point line `U_{2,4}` on `{5, 9, 10, 11} ⊆ Fin 12`. -/
noncomputable def cosimpleCounterexampleM3 : Matroid (Fin 12) :=
  (unif 2 12) ↾ (m3Ground : Set (Fin 12))

/-- The rank-5 cosimple matroid obtained as the 2-sum across basepoint `5` of
`cosimpleCounterexampleM1`, `cosimpleCounterexampleM2`, and `cosimpleCounterexampleM3`. -/
noncomputable def cosimpleCounterexample : Matroid (Fin 12) :=
  twoSum (parallelConn cosimpleCounterexampleM1 cosimpleCounterexampleM2 5)
    cosimpleCounterexampleM3 5

private lemma cosimpleCounterexample_def :
    cosimpleCounterexample =
      twoSum (parallelConn cosimpleCounterexampleM1 cosimpleCounterexampleM2 5)
        cosimpleCounterexampleM3 5 := rfl

private lemma m2_E : cosimpleCounterexampleM2.E = (m2Ground : Set (Fin 12)) := rfl
private lemma m3_E : cosimpleCounterexampleM3.E = (m3Ground : Set (Fin 12)) := rfl

private lemma m2_indep_iff {I : Set (Fin 12)} :
    cosimpleCounterexampleM2.Indep I ↔ I ⊆ (m2Ground : Set (Fin 12)) ∧ I.ncard ≤ 2 := by
  have hfin : I.Finite := Set.toFinite I
  rw [cosimpleCounterexampleM2, restrict_indep_iff, unif_indep_iff, ← hfin.cast_ncard_eq,
    Nat.cast_le, and_comm]

private lemma m3_indep_iff {I : Set (Fin 12)} :
    cosimpleCounterexampleM3.Indep I ↔ I ⊆ (m3Ground : Set (Fin 12)) ∧ I.ncard ≤ 2 := by
  have hfin : I.Finite := Set.toFinite I
  rw [cosimpleCounterexampleM3, restrict_indep_iff, unif_indep_iff, ← hfin.cast_ncard_eq,
    Nat.cast_le, and_comm]

private lemma m12_inter :
    cosimpleCounterexampleM1.E ∩ cosimpleCounterexampleM2.E = ({5} : Set (Fin 12)) := by
  rw [cosimpleCounterexampleM1_E, m2_E, ← Finset.coe_inter]
  have h : m1Ground ∩ m2Ground = {5} := by decide
  rw [h, Finset.coe_singleton]

private lemma m1_nl5 : cosimpleCounterexampleM1.IsNonloop 5 := by
  rw [← indep_singleton, m1_indep_iff, ncard_singleton]
  refine ⟨by simp [m1Ground], by decide, fun h ↦ ?_⟩
  exact absurd (h (show (1 : Fin 12) ∈ ({1, 2, 3} : Set (Fin 12)) from Or.inl rfl)) (by decide)

private lemma m2_nl5 : cosimpleCounterexampleM2.IsNonloop 5 := by
  rw [← indep_singleton, m2_indep_iff, ncard_singleton]
  exact ⟨by simp [m2Ground], by decide⟩

private lemma m3_nl5 : cosimpleCounterexampleM3.IsNonloop 5 := by
  rw [← indep_singleton, m3_indep_iff, ncard_singleton]
  exact ⟨by simp [m3Ground], by decide⟩

private lemma m2_rank : cosimpleCounterexampleM2.rank = 2 := by
  rw [← rk_ground, cosimpleCounterexampleM2, restrict_rk_eq' _ _ _, restrict_ground_eq,
    inter_self, unif_rk_eq, ncard_coe_finset]
  have hc : m2Ground.card = 4 := by decide
  rw [hc]; decide

private lemma m3_rank : cosimpleCounterexampleM3.rank = 2 := by
  rw [← rk_ground, cosimpleCounterexampleM3, restrict_rk_eq' _ _ _, restrict_ground_eq,
    inter_self, unif_rk_eq, ncard_coe_finset]
  have hc : m3Ground.card = 4 := by decide
  rw [hc]; decide

private lemma m3_not_isColoop5 : ¬ cosimpleCounterexampleM3.IsColoop 5 := by
  intro hco
  have hB : cosimpleCounterexampleM3.IsBase (({9, 10} : Finset (Fin 12)) : Set (Fin 12)) := by
    have hind : cosimpleCounterexampleM3.Indep (({9, 10} : Finset (Fin 12)) : Set (Fin 12)) := by
      rw [m3_indep_iff, Finset.coe_subset, ncard_coe_finset]
      decide
    refine hind.isBase_of_eRk_ge (Set.toFinite _) ?_
    rw [hind.eRk_eq_encard, ← (Set.toFinite _).cast_ncard_eq, ncard_coe_finset,
      ← cosimpleCounterexampleM3.cast_rank_eq, m3_rank]
    decide
  exact absurd (hco.mem_of_isBase hB) (by decide)

private lemma p12_inter_m3 :
    (parallelConn cosimpleCounterexampleM1 cosimpleCounterexampleM2 5).E ∩
      cosimpleCounterexampleM3.E = ({5} : Set (Fin 12)) := by
  rw [parallelConn_ground, cosimpleCounterexampleM1_E, m2_E, m3_E, ← Finset.coe_union,
    ← Finset.coe_inter]
  have h : (m1Ground ∪ m2Ground) ∩ m3Ground = {5} := by decide
  rw [h, Finset.coe_singleton]

private lemma p12_nl5 :
    (parallelConn cosimpleCounterexampleM1 cosimpleCounterexampleM2 5).IsNonloop 5 := by
  rw [← indep_singleton, parallelConn_indep_iff m12_inter (.inl m1_nl5), parallelConnIndep_def]
  have h1 : ({5} : Set (Fin 12)) ∩ cosimpleCounterexampleM1.E = {5} := by
    rw [cosimpleCounterexampleM1_E]; ext x; simp [m1Ground]
  have h2 : ({5} : Set (Fin 12)) ∩ cosimpleCounterexampleM2.E = {5} := by
    rw [m2_E]; ext x; simp [m2Ground]
  refine ⟨singleton_subset_iff.mpr (Or.inl (by simp [m1Ground])), ?_, ?_, Or.inl ?_⟩
  · rw [h1]; exact m1_nl5.indep
  · rw [h2]; exact m2_nl5.indep
  · rw [h1, insert_eq_of_mem (mem_singleton 5)]; exact m1_nl5.indep

private lemma cosimpleCounterexample_rank : cosimpleCounterexample.rank = 5 := by
  rw [cosimpleCounterexample_def]
  have hp12 := parallelConn_rank_add_one m12_inter m1_nl5 m2_nl5
  have _ : RankFinite (parallelConn cosimpleCounterexampleM1 cosimpleCounterexampleM2 5) :=
    parallelConn_rankFinite m12_inter (.inl m1_nl5)
  have htwo := twoSum_rank p12_inter_m3 p12_nl5 m3_nl5 (Or.inr m3_not_isColoop5)
  rw [m1_rank, m2_rank] at hp12
  rw [m3_rank] at htwo
  omega

private lemma cosimpleCounterexample_E :
    cosimpleCounterexample.E = (mGround : Set (Fin 12)) := by
  rw [cosimpleCounterexample_def, twoSum_ground, parallelConn_ground, cosimpleCounterexampleM1_E,
    m2_E, m3_E, ← Finset.coe_union, ← Finset.coe_union, ← Finset.coe_singleton,
    ← Finset.coe_sdiff]
  have h : (m1Ground ∪ m2Ground ∪ m3Ground) \ {5} = mGround := by decide
  rw [h]

private lemma cosimpleCounterexample_indep_iff {I : Set (Fin 12)}
    (hIE : I ⊆ cosimpleCounterexample.E) :
    cosimpleCounterexample.Indep I ↔
      cosimpleCounterexampleM1.Indep (I ∩ cosimpleCounterexampleM1.E) ∧
      cosimpleCounterexampleM2.Indep (I ∩ cosimpleCounterexampleM2.E) ∧
      cosimpleCounterexampleM3.Indep (I ∩ cosimpleCounterexampleM3.E) ∧
      ((cosimpleCounterexampleM1.Indep (insert 5 (I ∩ cosimpleCounterexampleM1.E)) ∧
          cosimpleCounterexampleM2.Indep (insert 5 (I ∩ cosimpleCounterexampleM2.E))) ∨
        ((cosimpleCounterexampleM1.Indep (insert 5 (I ∩ cosimpleCounterexampleM1.E)) ∨
            cosimpleCounterexampleM2.Indep (insert 5 (I ∩ cosimpleCounterexampleM2.E))) ∧
          cosimpleCounterexampleM3.Indep (insert 5 (I ∩ cosimpleCounterexampleM3.E)))) := by
  let P12 := parallelConn cosimpleCounterexampleM1 cosimpleCounterexampleM2 5
  have h5I : (5 : Fin 12) ∉ I := fun h5 ↦
    absurd (cosimpleCounterexample_E ▸ hIE h5) (by decide)
  have hIP12 : I ⊆ P12.E ∪ cosimpleCounterexampleM3.E := fun x hx ↦ by
    have hx' := cosimpleCounterexample_E ▸ hIE hx
    rw [parallelConn_ground, cosimpleCounterexampleM1_E, m2_E, m3_E, ← Finset.coe_union,
      ← Finset.coe_union]
    have hsub : mGround ⊆ m1Ground ∪ m2Ground ∪ m3Ground := by decide
    exact Finset.mem_coe.mpr (hsub (Finset.mem_coe.mp hx'))
  have hP12E : P12.E = (m1Ground : Set (Fin 12)) ∪ m2Ground := by
    rw [parallelConn_ground, cosimpleCounterexampleM1_E, m2_E]
  have hsub1 : cosimpleCounterexampleM1.E ⊆ P12.E := by
    rw [hP12E, cosimpleCounterexampleM1_E]; exact subset_union_left
  have hsub2 : cosimpleCounterexampleM2.E ⊆ P12.E := by
    rw [hP12E, m2_E]; exact subset_union_right
  have h_inter1 : (I ∩ P12.E) ∩ cosimpleCounterexampleM1.E = I ∩ cosimpleCounterexampleM1.E := by
    rw [inter_assoc, inter_eq_right.mpr hsub1]
  have h_inter2 : (I ∩ P12.E) ∩ cosimpleCounterexampleM2.E = I ∩ cosimpleCounterexampleM2.E := by
    rw [inter_assoc, inter_eq_right.mpr hsub2]
  have h51 : (5 : Fin 12) ∈ cosimpleCounterexampleM1.E := by
    rw [cosimpleCounterexampleM1_E]; decide
  have h52 : (5 : Fin 12) ∈ cosimpleCounterexampleM2.E := by rw [m2_E]; decide
  have h5P12 : (5 : Fin 12) ∈ P12.E := hP12E ▸ Or.inl h51
  have h_ins1 : insert 5 (I ∩ P12.E) ∩ cosimpleCounterexampleM1.E =
      insert 5 (I ∩ cosimpleCounterexampleM1.E) := by rw [insert_inter_of_mem h51, h_inter1]
  have h_ins2 : insert 5 (I ∩ P12.E) ∩ cosimpleCounterexampleM2.E =
      insert 5 (I ∩ cosimpleCounterexampleM2.E) := by rw [insert_inter_of_mem h52, h_inter2]
  have hsub_P12 : I ∩ P12.E ⊆ cosimpleCounterexampleM1.E ∪ cosimpleCounterexampleM2.E :=
    inter_subset_right.trans (by rw [hP12E, cosimpleCounterexampleM1_E, m2_E])
  have hsub_insP12 :
      insert 5 (I ∩ P12.E) ⊆ cosimpleCounterexampleM1.E ∪ cosimpleCounterexampleM2.E :=
    insert_subset (Or.inl h51) hsub_P12
  have _ : RankFinite P12 := parallelConn_rankFinite m12_inter (.inl m1_nl5)
  rw [cosimpleCounterexample_def, twoSum_def, delete_indep_iff, disjoint_singleton_right,
    and_iff_left h5I, parallelConn_indep_iff p12_inter_m3 (.inl p12_nl5),
    parallelConnIndep_def, and_iff_right hIP12,
    parallelConn_indep_iff m12_inter (.inl m1_nl5), parallelConnIndep_def,
    parallelConn_indep_iff m12_inter (.inl m1_nl5), parallelConnIndep_def,
    h_inter1, h_inter2, h_ins1, h_ins2, and_iff_right hsub_P12,
    and_iff_right hsub_insP12, insert_idem, insert_idem]
  constructor
  · rintro ⟨⟨hM1, hM2, hor12⟩, hM3, ⟨h1', h2', _⟩ | h3'⟩
    · exact ⟨hM1, hM2, hM3, Or.inl ⟨h1', h2'⟩⟩
    · exact ⟨hM1, hM2, hM3, Or.inr ⟨hor12, h3'⟩⟩
  · rintro ⟨hM1, hM2, hM3, ⟨h1', h2'⟩ | ⟨hor12, h3'⟩⟩
    · exact ⟨⟨hM1, hM2, Or.inl h1'⟩, hM3, Or.inl ⟨h1', h2', Or.inl h1'⟩⟩
    · exact ⟨⟨hM1, hM2, hor12⟩, hM3, Or.inr h3'⟩

private def goodBasisPred (B : Finset (Fin 12)) : Bool :=
  decide (B ⊆ mGround) && decide (B.card = 5) &&
  ( (decide ((B ∩ m1Ground).card = 3) && decide (¬ ({1, 2, 3} ⊆ B)) &&
      decide ((B ∩ m2Ground).card = 1) && decide ((B ∩ m3Ground).card = 1)) ||
    (decide ((B ∩ m1Ground).card = 2) &&
      decide ((B ∩ m2Ground).card = 2) && decide ((B ∩ m3Ground).card = 1)) )

private lemma isBase_of_goodBasisPred {B : Finset (Fin 12)} (hB : goodBasisPred B = true) :
    cosimpleCounterexample.IsBase (B : Set (Fin 12)) := by
  have hB' := hB
  unfold goodBasisPred at hB'
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hB'
  obtain ⟨⟨hBm, hcard⟩, hcases⟩ := hB'
  have hBE : (B : Set (Fin 12)) ⊆ cosimpleCounterexample.E := by
    rw [cosimpleCounterexample_E]; exact Finset.coe_subset.mpr hBm
  have h5B : (5 : Fin 12) ∉ B := fun h5 ↦ absurd (hBm h5) (by decide)
  have h5_1 : (5 : Fin 12) ∉ B ∩ m1Ground := fun h ↦ h5B (Finset.mem_inter.mp h).1
  have h5_2 : (5 : Fin 12) ∉ B ∩ m2Ground := fun h ↦ h5B (Finset.mem_inter.mp h).1
  have h5_3 : (5 : Fin 12) ∉ B ∩ m3Ground := fun h ↦ h5B (Finset.mem_inter.mp h).1
  have hind : cosimpleCounterexample.Indep (B : Set (Fin 12)) := by
    rw [cosimpleCounterexample_indep_iff hBE, cosimpleCounterexampleM1_E, m2_E, m3_E,
      ← Finset.coe_inter, ← Finset.coe_inter, ← Finset.coe_inter]
    have hM2 : ∀ k ≤ 2, (B ∩ m2Ground).card = k →
        cosimpleCounterexampleM2.Indep ((B ∩ m2Ground : Finset (Fin 12)) : Set (Fin 12)) :=
      fun _ hk hkc ↦ m2_indep_iff.mpr
        ⟨Finset.coe_subset.mpr Finset.inter_subset_right, by rw [ncard_coe_finset, hkc]; exact hk⟩
    have hM3 : ∀ k ≤ 2, (B ∩ m3Ground).card = k →
        cosimpleCounterexampleM3.Indep ((B ∩ m3Ground : Finset (Fin 12)) : Set (Fin 12)) :=
      fun _ hk hkc ↦ m3_indep_iff.mpr
        ⟨Finset.coe_subset.mpr Finset.inter_subset_right, by rw [ncard_coe_finset, hkc]; exact hk⟩
    have hM3p : (B ∩ m3Ground).card = 1 → cosimpleCounterexampleM3.Indep
        (insert 5 ((B ∩ m3Ground : Finset (Fin 12)) : Set (Fin 12))) := fun hc3 ↦ by
      rw [← Finset.coe_insert, m3_indep_iff, Finset.coe_subset, ncard_coe_finset,
        Finset.card_insert_of_notMem h5_3, hc3]
      exact ⟨Finset.insert_subset_iff.mpr ⟨by decide, Finset.inter_subset_right⟩, le_rfl⟩
    rcases hcases with ⟨⟨⟨hc1, hn123⟩, hc2⟩, hc3⟩ | ⟨⟨hc1, hc2⟩, hc3⟩
    · refine ⟨(m1_indep_finset_iff _).mpr ⟨Finset.inter_subset_right, by omega, fun hsub ↦
          hn123 (hsub.trans Finset.inter_subset_left)⟩, hM2 1 (by decide) hc2,
        hM3 1 (by decide) hc3, Or.inr ⟨Or.inr ?_, hM3p hc3⟩⟩
      rw [← Finset.coe_insert, m2_indep_iff, Finset.coe_subset, ncard_coe_finset,
        Finset.card_insert_of_notMem h5_2, hc2]
      exact ⟨Finset.insert_subset_iff.mpr ⟨by decide, Finset.inter_subset_right⟩, le_rfl⟩
    · refine ⟨(m1_indep_finset_iff _).mpr ⟨Finset.inter_subset_right, by omega, fun hsub ↦ by
          have := Finset.card_le_card hsub
          have h3 : ({1, 2, 3} : Finset (Fin 12)).card = 3 := by decide
          omega⟩, hM2 2 le_rfl hc2, hM3 1 (by decide) hc3, Or.inr ⟨Or.inl ?_, hM3p hc3⟩⟩
      rw [← Finset.coe_insert, m1_indep_finset_iff, Finset.card_insert_of_notMem h5_1, hc1]
      refine ⟨Finset.insert_subset_iff.mpr ⟨by decide, Finset.inter_subset_right⟩, by omega,
        fun hsub ↦ ?_⟩
      have hEq : ({1, 2, 3} : Finset (Fin 12)) = insert 5 (B ∩ m1Ground) :=
        Finset.eq_of_subset_of_card_le hsub
          (by rw [Finset.card_insert_of_notMem h5_1, hc1]; decide)
      exact absurd (hEq ▸ Finset.mem_insert_self 5 _) (by decide)
  refine hind.isBase_of_eRk_ge (Set.toFinite _) ?_
  rw [hind.eRk_eq_encard, ← (Set.toFinite _).cast_ncard_eq, ncard_coe_finset, hcard,
    ← cosimpleCounterexample.cast_rank_eq, cosimpleCounterexample_rank]

private def candidateBases : List (Finset (Fin 12)) :=
  [ {0, 2, 4, 6, 9}, {1, 3, 4, 7, 10}, {0, 1, 2, 8, 11}, {2, 3, 4, 7, 11},
    {0, 1, 3, 6, 10}, {1, 2, 6, 7, 9}, {0, 3, 6, 8, 9}, {3, 4, 6, 8, 11},
    {0, 4, 7, 8, 10}, {1, 4, 6, 8, 9}, {0, 2, 3, 6, 11}, {1, 2, 4, 7, 10} ]

private lemma cosimpleCounterexample_cosimple : cosimpleCounterexample✶.Simple := by
  refine ⟨fun I hIE hcard ↦ ?_⟩
  rw [dual_ground] at hIE
  have hI_sub_pair : ∃ x y : Fin 12, I ⊆ {x, y} := by
    have hIfin : I.Finite := Set.toFinite I
    have hIc : I.ncard ≤ 2 := by
      rw [← hIfin.cast_ncard_eq] at hcard; exact Nat.cast_le.mp hcard
    rcases Nat.eq_zero_or_pos I.ncard with h0 | hpos
    · rw [(ncard_eq_zero hIfin).mp h0]; exact ⟨0, 0, empty_subset _⟩
    · rcases Nat.lt_or_eq_of_le hIc with h1 | h2
      · obtain ⟨x, hx⟩ := ncard_eq_one.mp (by omega : I.ncard = 1)
        rw [hx]; exact ⟨x, x, by simp⟩
      · obtain ⟨x, y, _, hxy⟩ := ncard_eq_two.mp h2
        rw [hxy]; exact ⟨x, y, Subset.rfl⟩
  obtain ⟨x, y, hIxy⟩ := hI_sub_pair
  have hex : ∀ a b : Fin 12, ∃ B ∈ candidateBases, a ∉ B ∧ b ∉ B ∧ goodBasisPred B = true := by
    decide
  obtain ⟨B, _, hxB, hyB, hgood⟩ := hex x y
  have hBase := isBase_of_goodBasisPred hgood
  have hdisj : Disjoint I (B : Set (Fin 12)) := disjoint_left.mpr fun z hzI hzB ↦ by
    rcases mem_insert_iff.mp (hIxy hzI) with rfl | hzy
    · exact hxB (Finset.mem_coe.mp hzB)
    · exact hyB ((mem_singleton_iff.mp hzy) ▸ Finset.mem_coe.mp hzB)
  exact dual_indep_iff_exists'.mpr ⟨hIE, B, hBase, hdisj⟩

private lemma swap01_inter_disj {C : Set (Fin 12)} {S : Finset (Fin 12)}
    (h0 : (0 : Fin 12) ∉ S) (h1 : (1 : Fin 12) ∉ S) :
    (Equiv.swap 0 1 '' C) ∩ (S : Set (Fin 12)) = C ∩ (S : Set (Fin 12)) := by
  ext z
  simp only [mem_inter_iff, mem_image, Finset.mem_coe]
  refine ⟨?_, fun ⟨hzC, hzS⟩ ↦ ⟨⟨z, hzC, Equiv.swap_apply_of_ne_of_ne (fun h ↦ h0 (h ▸ hzS))
    (fun h ↦ h1 (h ▸ hzS))⟩, hzS⟩⟩
  rintro ⟨⟨a, haC, rfl⟩, hzS⟩
  have ha0 : a ≠ 0 := fun h ↦ h1 (by subst h; simpa using hzS)
  have ha1 : a ≠ 1 := fun h ↦ h0 (by subst h; simpa using hzS)
  rw [Equiv.swap_apply_of_ne_of_ne ha0 ha1] at hzS ⊢
  exact ⟨haC, hzS⟩

private lemma swap01_inter_mem {C : Set (Fin 12)} {S : Finset (Fin 12)}
    (h0 : (0 : Fin 12) ∈ S) (h1 : (1 : Fin 12) ∈ S) :
    (Equiv.swap 0 1 '' C) ∩ (S : Set (Fin 12)) = Equiv.swap 0 1 '' (C ∩ (S : Set (Fin 12))) := by
  ext z
  simp only [mem_inter_iff, mem_image, Finset.mem_coe]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨a, haC, rfl⟩, hzS⟩
    refine ⟨a, ⟨haC, ?_⟩, rfl⟩
    by_cases ha0 : a = 0
    · exact ha0 ▸ h0
    · by_cases ha1 : a = 1
      · exact ha1 ▸ h1
      · rwa [Equiv.swap_apply_of_ne_of_ne ha0 ha1] at hzS
  · rintro ⟨a, ⟨haC, haS⟩, rfl⟩
    refine ⟨⟨a, haC, rfl⟩, ?_⟩
    by_cases ha0 : a = 0
    · subst ha0; simpa using h1
    · by_cases ha1 : a = 1
      · subst ha1; simpa using h0
      · rwa [Equiv.swap_apply_of_ne_of_ne ha0 ha1]

private lemma cosimpleCounterexample_isFreer : IsFreer cosimpleCounterexample 0 1 := by
  rw [isFreer_def]
  have h0E : (0 : Fin 12) ∈ cosimpleCounterexample.E := by rw [cosimpleCounterexample_E]; decide
  have h1E : (1 : Fin 12) ∈ cosimpleCounterexample.E := by rw [cosimpleCounterexample_E]; decide
  refine ⟨h0E, h1E, by decide, fun C hC h0C ↦ ?_⟩
  by_cases h1C : (1 : Fin 12) ∈ C
  · exact cosimpleCounterexample.mem_closure_of_mem' h1C h1E
  · by_contra h1not
    have hdiff_ind : cosimpleCounterexample.Indep (C \ {0}) := hC.sdiff_singleton_indep h0C
    have h1not_diff : (1 : Fin 12) ∉ cosimpleCounterexample.closure (C \ {0}) := fun h ↦
      h1not (cosimpleCounterexample.closure_subset_closure sdiff_subset h)
    have hins_ind : cosimpleCounterexample.Indep (insert 1 (C \ {0})) :=
      hdiff_ind.insert_indep_iff.mpr (Or.inl ⟨h1E, h1not_diff⟩)
    let σ : Equiv.Perm (Fin 12) := Equiv.swap 0 1
    have himg_eq : σ '' C = insert 1 (C \ {0}) := by
      ext z
      simp only [mem_image, mem_insert_iff, mem_sdiff, mem_singleton_iff, σ]
      constructor
      · rintro ⟨a, haC, rfl⟩
        by_cases ha0 : a = 0
        · subst ha0; exact Or.inl (Equiv.swap_apply_left 0 1)
        · by_cases ha1 : a = 1
          · exact False.elim (h1C (ha1 ▸ haC))
          · exact Or.inr ⟨by rwa [Equiv.swap_apply_of_ne_of_ne ha0 ha1],
              fun h ↦ by rw [Equiv.swap_apply_of_ne_of_ne ha0 ha1] at h; exact ha0 h⟩
      · rintro (rfl | ⟨hzC, hz0⟩)
        · exact ⟨0, h0C, Equiv.swap_apply_left 0 1⟩
        · exact ⟨z, hzC, Equiv.swap_apply_of_ne_of_ne hz0 (fun h ↦ h1C (h ▸ hzC))⟩
    rw [← himg_eq] at hins_ind
    have hσ_M1 : ∀ {S : Set (Fin 12)}, (0 : Fin 12) ∈ S →
        cosimpleCounterexampleM1.Indep (σ '' S) → cosimpleCounterexampleM1.Indep S := by
      intro S h0S hS'
      rw [m1_indep_iff] at hS' ⊢
      refine ⟨fun w hwS ↦ ?_, ?_, fun hsub ↦ ?_⟩
      · have hsw := hS'.1 (mem_image_of_mem σ hwS)
        rw [Finset.mem_coe] at hsw ⊢
        by_cases hw0 : w = 0
        · subst hw0; decide
        · by_cases hw1 : w = 1
          · subst hw1; decide
          · rwa [show σ w = w from Equiv.swap_apply_of_ne_of_ne hw0 hw1] at hsw
      · rw [← ncard_image_of_injective S σ.injective]; exact hS'.2.1
      · have hS_card : S.ncard ≤ 3 := by
          rw [← ncard_image_of_injective S σ.injective]; exact hS'.2.1
        have h0123 : (({0, 1, 2, 3} : Finset (Fin 12)) : Set (Fin 12)) ⊆ S := by
          intro x hx
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact h0S
          · exact hsub (by simp)
          · exact hsub (by simp)
          · exact hsub (by simp)
        have hc := ncard_le_ncard h0123 (Set.toFinite S)
        rw [ncard_coe_finset] at hc
        have h4 : ({0, 1, 2, 3} : Finset (Fin 12)).card = 4 := by decide
        omega
    have himgE : σ '' C ⊆ cosimpleCounterexample.E :=
      himg_eq ▸ insert_subset h1E (sdiff_subset.trans hC.subset_ground)
    have hσ_E1 : (σ '' C) ∩ cosimpleCounterexampleM1.E = σ '' (C ∩ cosimpleCounterexampleM1.E) :=
      cosimpleCounterexampleM1_E ▸ swap01_inter_mem (by decide) (by decide)
    have hσ_E2 : (σ '' C) ∩ cosimpleCounterexampleM2.E = C ∩ cosimpleCounterexampleM2.E :=
      m2_E ▸ swap01_inter_disj (by decide) (by decide)
    have hσ_E3 : (σ '' C) ∩ cosimpleCounterexampleM3.E = C ∩ cosimpleCounterexampleM3.E :=
      m3_E ▸ swap01_inter_disj (by decide) (by decide)
    have hσ_insE1 : insert 5 (σ '' (C ∩ cosimpleCounterexampleM1.E)) =
        σ '' insert 5 (C ∩ cosimpleCounterexampleM1.E) := by
      rw [image_insert_eq, show σ 5 = 5 from Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
    rw [cosimpleCounterexample_indep_iff himgE, hσ_E1, hσ_E2, hσ_E3, hσ_insE1] at hins_ind
    have h01 : (0 : Fin 12) ∈ C ∩ cosimpleCounterexampleM1.E :=
      ⟨h0C, by rw [cosimpleCounterexampleM1_E]; decide⟩
    have h01' : (0 : Fin 12) ∈ insert 5 (C ∩ cosimpleCounterexampleM1.E) :=
      mem_insert_of_mem 5 h01
    have hC_ind : cosimpleCounterexample.Indep C := by
      rw [cosimpleCounterexample_indep_iff hC.subset_ground]
      rcases hins_ind with ⟨h1, h2, h3, ⟨h1p, h2p⟩ | ⟨hor, h3p⟩⟩
      · exact ⟨hσ_M1 h01 h1, h2, h3, Or.inl ⟨hσ_M1 h01' h1p, h2p⟩⟩
      · exact ⟨hσ_M1 h01 h1, h2, h3, Or.inr ⟨hor.imp (hσ_M1 h01') id, h3p⟩⟩
    exact hC.not_indep hC_ind

private lemma disjoint_inter_sdiff {A B : Finset (Fin 12)} (hd : Disjoint A B)
    {C : Set (Fin 12)} : Disjoint (C ∩ (A : Set (Fin 12))) (C ∩ (B : Set (Fin 12))) :=
  disjoint_left.mpr fun _ ⟨_, ha⟩ ⟨_, hb⟩ ↦
    Finset.disjoint_left.mp hd (Finset.mem_coe.mp ha) (Finset.mem_coe.mp hb)

private lemma pair_union_inter_left {C₁ C₂ : Set (Fin 12)} {E₁ E₂ : Set (Fin 12)}
    (h₁ : C₁ ⊆ E₁) (h₂ : C₂ ⊆ E₂) (hd : Disjoint E₁ E₂) : (C₁ ∪ C₂) ∩ E₁ = C₁ := by
  rw [union_inter_distrib_right, inter_eq_self_of_subset_left h₁,
    (hd.symm.mono_left h₂).inter_eq, union_empty]

private lemma cosimpleCounterexample_not_isSpanningCircuit (C : Set (Fin 12)) :
    ¬ IsSpanningCircuit cosimpleCounterexample C := by
  rw [isSpanningCircuit_iff]
  rintro ⟨hC, hsp⟩
  obtain ⟨e, heC⟩ := hC.nonempty
  have hB : cosimpleCounterexample.IsBase (C \ {e}) := by
    refine (hC.sdiff_singleton_indep heC).isBase_of_spanning ?_
    rw [spanning_iff_closure_eq (sdiff_subset.trans hC.subset_ground)]
    have hsub : C ⊆ cosimpleCounterexample.closure (C \ {e}) := fun w hw ↦
      if hwe : w = e then by subst hwe; exact hC.mem_closure_sdiff_singleton_of_mem heC
      else cosimpleCounterexample.mem_closure_of_mem' ⟨hw, hwe⟩ (hC.subset_ground hw)
    exact Subset.antisymm (cosimpleCounterexample.closure_subset_ground _)
      (hsp.closure_eq.symm.subset.trans
        ((cosimpleCounterexample.closure_subset_closure hsub).trans_eq
          (cosimpleCounterexample.closure_closure _)))
  have hCcard : C.ncard = 6 := by
    have h1 := ncard_sdiff_singleton_add_one heC (Set.toFinite C)
    rw [hB.ncard_eq_rank, cosimpleCounterexample_rank] at h1
    omega
  have h5C : (5 : Fin 12) ∉ C := fun h5 ↦
    absurd (cosimpleCounterexample_E ▸ hC.subset_ground h5) (by decide)
  let G1 : Finset (Fin 12) := {0, 1, 2, 3, 4}
  let G2 : Finset (Fin 12) := {6, 7, 8}
  let G3 : Finset (Fin 12) := {9, 10, 11}
  let C1 : Set (Fin 12) := C ∩ (G1 : Set (Fin 12))
  let C2 : Set (Fin 12) := C ∩ (G2 : Set (Fin 12))
  let C3 : Set (Fin 12) := C ∩ (G3 : Set (Fin 12))
  have hC1_sub : C1 ⊆ cosimpleCounterexampleM1.E :=
    inter_subset_right.trans (cosimpleCounterexampleM1_E ▸ Finset.coe_subset.mpr (by decide))
  have hC2_sub : C2 ⊆ cosimpleCounterexampleM2.E :=
    inter_subset_right.trans (m2_E ▸ Finset.coe_subset.mpr (by decide))
  have hC3_sub : C3 ⊆ cosimpleCounterexampleM3.E :=
    inter_subset_right.trans (m3_E ▸ Finset.coe_subset.mpr (by decide))
  have hC_M1 : C ∩ cosimpleCounterexampleM1.E = C1 := by
    ext x; simp only [C1, G1, cosimpleCounterexampleM1_E, m1Ground, mem_inter_iff, Finset.mem_coe,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hxC, hx1⟩ ↦ ⟨hxC, ?_⟩, fun ⟨hxC, hx1⟩ ↦ ⟨hxC, by tauto⟩⟩
    rcases hx1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact False.elim (h5C hxC) | tauto
  have hC_M2 : C ∩ cosimpleCounterexampleM2.E = C2 := by
    ext x; simp only [C2, G2, m2_E, m2Ground, mem_inter_iff, Finset.mem_coe,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hxC, hx2⟩ ↦ ⟨hxC, ?_⟩, fun ⟨hxC, hx2⟩ ↦ ⟨hxC, by tauto⟩⟩
    rcases hx2 with rfl | rfl | rfl | rfl <;> first | exact False.elim (h5C hxC) | tauto
  have hC_M3 : C ∩ cosimpleCounterexampleM3.E = C3 := by
    ext x; simp only [C3, G3, m3_E, m3Ground, mem_inter_iff, Finset.mem_coe,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hxC, hx3⟩ ↦ ⟨hxC, ?_⟩, fun ⟨hxC, hx3⟩ ↦ ⟨hxC, by tauto⟩⟩
    rcases hx3 with rfl | rfl | rfl | rfl <;> first | exact False.elim (h5C hxC) | tauto
  have hunion : C1 ∪ C2 ∪ C3 = C := by
    ext x
    simp only [C1, C2, C3, G1, G2, G3, mem_union, mem_inter_iff, Finset.mem_coe,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨by rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h, fun hxC ↦ ?_⟩
    have hxE := cosimpleCounterexample_E ▸ hC.subset_ground hxC
    simp only [mGround, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hxE
    rcases hxE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hxC]
  have hdC12 : Disjoint C1 C2 := disjoint_inter_sdiff (by decide)
  have hdC13 : Disjoint C1 C3 := disjoint_inter_sdiff (by decide)
  have hdC23 : Disjoint C2 C3 := disjoint_inter_sdiff (by decide)
  have hsum : C1.ncard + C2.ncard + C3.ncard = 6 := by
    rw [← ncard_union_eq hdC12 (Set.toFinite C1) (Set.toFinite C2),
      ← ncard_union_eq (disjoint_union_left.mpr ⟨hdC13, hdC23⟩)
        (Set.toFinite _) (Set.toFinite C3),
      hunion, hCcard]
  have hC1_le : C1.ncard ≤ 3 := by
    have hC1_card_le : C1.ncard ≤ 5 := by
      have hle := ncard_le_ncard (inter_subset_right : C1 ⊆ (G1 : Set (Fin 12))) (Set.toFinite _)
      change C1.ncard ≤ (G1 : Set (Fin 12)).ncard at hle
      rw [ncard_coe_finset] at hle
      have : G1.card = 5 := by decide
      omega
    have hC1_ss : C1 ⊂ C := ssubset_of_subset_of_ne inter_subset_left fun hEq ↦ by
      rw [hEq, hCcard] at hC1_card_le; omega
    have hC1_ind := hC.ssubset_indep hC1_ss
    rw [cosimpleCounterexample_indep_iff (hC1_ss.subset.trans hC.subset_ground),
      inter_eq_self_of_subset_left hC1_sub, m1_indep_iff] at hC1_ind
    exact hC1_ind.1.2.1
  have hC2_le : C2.ncard ≤ 2 := by
    have hC2_card_le : C2.ncard ≤ 3 := by
      have hle := ncard_le_ncard (inter_subset_right : C2 ⊆ (G2 : Set (Fin 12))) (Set.toFinite _)
      change C2.ncard ≤ (G2 : Set (Fin 12)).ncard at hle
      rw [ncard_coe_finset] at hle
      have : G2.card = 3 := by decide
      omega
    have hC2_ss : C2 ⊂ C := ssubset_of_subset_of_ne inter_subset_left fun hEq ↦ by
      rw [hEq, hCcard] at hC2_card_le; omega
    have hC2_ind := hC.ssubset_indep hC2_ss
    rw [cosimpleCounterexample_indep_iff (hC2_ss.subset.trans hC.subset_ground),
      inter_eq_self_of_subset_left hC2_sub, m2_indep_iff] at hC2_ind
    exact hC2_ind.2.1.2
  have hC3_le : C3.ncard ≤ 2 := by
    have hC3_card_le : C3.ncard ≤ 3 := by
      have hle := ncard_le_ncard (inter_subset_right : C3 ⊆ (G3 : Set (Fin 12))) (Set.toFinite _)
      change C3.ncard ≤ (G3 : Set (Fin 12)).ncard at hle
      rw [ncard_coe_finset] at hle
      have : G3.card = 3 := by decide
      omega
    have hC3_ss : C3 ⊂ C := ssubset_of_subset_of_ne inter_subset_left fun hEq ↦ by
      rw [hEq, hCcard] at hC3_card_le; omega
    have hC3_ind := hC.ssubset_indep hC3_ss
    rw [cosimpleCounterexample_indep_iff (hC3_ss.subset.trans hC.subset_ground),
      inter_eq_self_of_subset_left hC3_sub, m3_indep_iff] at hC3_ind
    exact hC3_ind.2.2.1.2
  have hdisj_G12 : Disjoint (G1 : Set (Fin 12)) cosimpleCounterexampleM2.E :=
    m2_E ▸ Finset.disjoint_coe.mpr (by decide)
  have hdisj_G21 : Disjoint (G2 : Set (Fin 12)) cosimpleCounterexampleM1.E :=
    cosimpleCounterexampleM1_E ▸ Finset.disjoint_coe.mpr (by decide)
  have hdisj_G13 : Disjoint (G1 : Set (Fin 12)) cosimpleCounterexampleM3.E :=
    m3_E ▸ Finset.disjoint_coe.mpr (by decide)
  have hdisj_G31 : Disjoint (G3 : Set (Fin 12)) cosimpleCounterexampleM1.E :=
    cosimpleCounterexampleM1_E ▸ Finset.disjoint_coe.mpr (by decide)
  have hdisj_G23 : Disjoint (G2 : Set (Fin 12)) cosimpleCounterexampleM3.E :=
    m3_E ▸ Finset.disjoint_coe.mpr (by decide)
  have hdisj_G32 : Disjoint (G3 : Set (Fin 12)) cosimpleCounterexampleM2.E :=
    m2_E ▸ Finset.disjoint_coe.mpr (by decide)
  have hnot1 : C1.ncard = 3 → ¬ cosimpleCounterexampleM1.Indep (insert 5 C1) := fun hc1 h ↦ by
    rw [m1_indep_iff, ncard_insert_of_notMem (fun hm ↦ h5C (inter_subset_left hm))
      (Set.toFinite C1)] at h
    have hle : C1.ncard + 1 ≤ 3 := h.2.1
    omega
  have hnot2 : C2.ncard = 2 → ¬ cosimpleCounterexampleM2.Indep (insert 5 C2) := fun hc2 h ↦ by
    rw [m2_indep_iff, ncard_insert_of_notMem (fun hm ↦ h5C (inter_subset_left hm))
      (Set.toFinite C2)] at h
    have hle : C2.ncard + 1 ≤ 2 := h.2
    omega
  have hnot3 : C3.ncard = 2 → ¬ cosimpleCounterexampleM3.Indep (insert 5 C3) := fun hc3 h ↦ by
    rw [m3_indep_iff, ncard_insert_of_notMem (fun hm ↦ h5C (inter_subset_left hm))
      (Set.toFinite C3)] at h
    have hle : C3.ncard + 1 ≤ 2 := h.2
    omega
  rcases (by omega : (C1.ncard = 3 ∧ C2.ncard = 2) ∨ (C1.ncard = 3 ∧ C3.ncard = 2) ∨
      (C2.ncard = 2 ∧ C3.ncard = 2)) with ⟨hc1, hc2⟩ | ⟨hc1, hc3⟩ | ⟨hc2, hc3⟩
  · have hsub : C1 ∪ C2 ⊂ C := ssubset_of_subset_of_ne (union_subset inter_subset_left
        inter_subset_left) fun hEq ↦ by
      have hc := ncard_union_eq hdC12 (Set.toFinite C1) (Set.toFinite C2)
      rw [hEq, hCcard] at hc; omega
    have hind := hC.ssubset_indep hsub
    rw [cosimpleCounterexample_indep_iff (hsub.subset.trans hC.subset_ground),
      pair_union_inter_left hC1_sub inter_subset_right hdisj_G21.symm,
      union_comm C1 C2, pair_union_inter_left hC2_sub inter_subset_right hdisj_G12.symm] at hind
    rcases hind.2.2.2 with ⟨h1, _⟩ | ⟨h1 | h2, _⟩
    · exact hnot1 hc1 h1
    · exact hnot1 hc1 h1
    · exact hnot2 hc2 h2
  · have hsub : C1 ∪ C3 ⊂ C := ssubset_of_subset_of_ne (union_subset inter_subset_left
        inter_subset_left) fun hEq ↦ by
      have hc := ncard_union_eq hdC13 (Set.toFinite C1) (Set.toFinite C3)
      rw [hEq, hCcard] at hc; omega
    have hind := hC.ssubset_indep hsub
    rw [cosimpleCounterexample_indep_iff (hsub.subset.trans hC.subset_ground),
      pair_union_inter_left hC1_sub inter_subset_right hdisj_G31.symm,
      union_comm C1 C3, pair_union_inter_left hC3_sub inter_subset_right hdisj_G13.symm] at hind
    rcases hind.2.2.2 with ⟨h1, _⟩ | ⟨_, h3⟩
    · exact hnot1 hc1 h1
    · exact hnot3 hc3 h3
  · have hsub : C2 ∪ C3 ⊂ C := ssubset_of_subset_of_ne (union_subset inter_subset_left
        inter_subset_left) fun hEq ↦ by
      have hc := ncard_union_eq hdC23 (Set.toFinite C2) (Set.toFinite C3)
      rw [hEq, hCcard] at hc; omega
    have hind := hC.ssubset_indep hsub
    rw [cosimpleCounterexample_indep_iff (hsub.subset.trans hC.subset_ground),
      pair_union_inter_left hC2_sub inter_subset_right hdisj_G32.symm,
      union_comm C2 C3, pair_union_inter_left hC3_sub inter_subset_right hdisj_G23.symm] at hind
    rcases hind.2.2.2 with ⟨_, h2⟩ | ⟨_, h3⟩
    · exact hnot2 hc2 h2
    · exact hnot3 hc3 h3

private lemma cosimpleCounterexample_not_isClone :
    ¬ cosimpleCounterexample.IsClone 0 1 := by
  intro hcl
  have h023_E : (({0, 2, 3} : Finset (Fin 12)) : Set (Fin 12)) ⊆ cosimpleCounterexample.E := by
    rw [cosimpleCounterexample_E, Finset.coe_subset]; decide
  have h123_E : (({1, 2, 3} : Finset (Fin 12)) : Set (Fin 12)) ⊆ cosimpleCounterexample.E := by
    rw [cosimpleCounterexample_E, Finset.coe_subset]; decide
  have h023_ind : cosimpleCounterexample.Indep
      (({0, 2, 3} : Finset (Fin 12)) : Set (Fin 12)) := by
    rw [cosimpleCounterexample_indep_iff h023_E, cosimpleCounterexampleM1_E, m2_E, m3_E,
      ← Finset.coe_inter, ← Finset.coe_inter, ← Finset.coe_inter]
    have hi1 : ({0, 2, 3} : Finset (Fin 12)) ∩ m1Ground = {0, 2, 3} := by decide
    have hi2 : ({0, 2, 3} : Finset (Fin 12)) ∩ m2Ground = ∅ := by decide
    have hi3 : ({0, 2, 3} : Finset (Fin 12)) ∩ m3Ground = ∅ := by decide
    rw [hi1, hi2, hi3, Finset.coe_empty, insert_empty_eq]
    exact ⟨(m1_indep_finset_iff {0, 2, 3}).mpr (by decide), cosimpleCounterexampleM2.empty_indep,
      cosimpleCounterexampleM3.empty_indep, Or.inr ⟨Or.inr m2_nl5.indep, m3_nl5.indep⟩⟩
  have h123_not_ind : ¬ cosimpleCounterexample.Indep
      (({1, 2, 3} : Finset (Fin 12)) : Set (Fin 12)) := by
    rw [cosimpleCounterexample_indep_iff h123_E, cosimpleCounterexampleM1_E, ← Finset.coe_inter]
    have hi1 : ({1, 2, 3} : Finset (Fin 12)) ∩ m1Ground = {1, 2, 3} := by decide
    rintro ⟨hM1, _⟩
    rw [hi1, m1_indep_finset_iff] at hM1
    exact hM1.2.2 (Finset.Subset.refl _)
  have himg : Equiv.swap (0 : Fin 12) 1 '' (({1, 2, 3} : Finset (Fin 12)) : Set (Fin 12)) =
      (({0, 2, 3} : Finset (Fin 12)) : Set (Fin 12)) := by
    ext x
    simp only [mem_image, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    fin_cases x <;> decide
  have h1 := congrArg (fun K : Matroid (Fin 12) ↦
    K.Indep (({1, 2, 3} : Finset (Fin 12)) : Set (Fin 12))) hcl.mapEquiv_swap
  rw [mapEquiv_indep_iff] at h1
  have hsymm : (Equiv.swap (0 : Fin 12) 1).symm = Equiv.swap 0 1 := by ext x; simp
  rw [hsymm, himg] at h1
  exact h123_not_ind (h1.mp h023_ind)

/-- **Spanning-Circuit Counterexample**: `cosimpleCounterexample` is a rank-5 cosimple matroid
in which `0` is freer than `1` and both elements lie in `0` spanning circuits, yet `0` and `1`
are not clones. -/
theorem cosimple_rank_five_counterexample :
    cosimpleCounterexample.rank = 5 ∧ cosimpleCounterexample✶.Simple ∧
      IsFreer cosimpleCounterexample 0 1 ∧
      numSpanningCircuitsContaining cosimpleCounterexample 0 = 0 ∧
      numSpanningCircuitsContaining cosimpleCounterexample 1 = 0 ∧
      ¬ cosimpleCounterexample.IsClone 0 1 := by
  refine ⟨cosimpleCounterexample_rank, cosimpleCounterexample_cosimple,
    cosimpleCounterexample_isFreer, ?_, ?_, cosimpleCounterexample_not_isClone⟩
  · rw [numSpanningCircuitsContaining_def]
    have hempty : {C : Set (Fin 12) | IsSpanningCircuit cosimpleCounterexample C ∧ 0 ∈ C} = ∅ :=
      eq_empty_of_forall_notMem fun C hC ↦ cosimpleCounterexample_not_isSpanningCircuit C hC.1
    rw [hempty, ncard_empty]
  · rw [numSpanningCircuitsContaining_def]
    have hempty : {C : Set (Fin 12) | IsSpanningCircuit cosimpleCounterexample C ∧ 1 ∈ C} = ∅ :=
      eq_empty_of_forall_notMem fun C hC ↦ cosimpleCounterexample_not_isSpanningCircuit C hC.1
    rw [hempty, ncard_empty]

end Counterexample

section TruncationClones

variable {α : Type*} {M : Matroid α} {f g : α}

private lemma numHyperplanesContaining_truncIter_eq_numRankFlatsContaining
    (M : Matroid α) [RankFinite M] {k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ M.rank - 1)
    (hr : 2 ≤ M.rank) (z : α) :
    numHyperplanesContaining (truncIter M (M.rank - k - 1)) z =
      numRankFlatsContaining M k z := by
  rw [numHyperplanesContaining_def, numRankFlatsContaining_def, truncIter_eq_truncation]
  have hsub : M.rank - (M.rank - k - 1) = k + 1 := by omega
  rw [hsub]
  congr 1
  ext H
  simp only [mem_ofPred_eq]
  rw [isHyperplane_truncation_iff (by omega) (by omega)]
  have hsub2 : k + 1 - 1 = k := by omega
  rw [hsub2, and_assoc]

/-- **Truncation Flat Equality Characterization**: if `M` is a finite matroid of rank at least
`2` and `f` is freer than `g` in `M`, then `f` and `g` lie in equally many rank-`(M.rank - 2)`
flats of `M` if and only if `f` and `g` are clones in the matroid obtained from the truncation
`truncIter M 1` by deleting every element outside `{f, g}` parallel to `g`. -/
theorem isClone_truncate_delete_parallel_iff_numRankFlatsContaining_eq
    [M.Finite] (hr : 2 ≤ M.rank) (hfg : IsFreer M f g) :
    numRankFlatsContaining M (M.rank - 2) f = numRankFlatsContaining M (M.rank - 2) g ↔
      (truncIter M 1 ＼ ((truncIter M 1).parallelClass g \ {f, g})).IsClone f g := by
  have hk1 : 1 ≤ M.rank - 1 := by omega
  have hsub : M.rank - 1 - 1 = M.rank - 2 := by omega
  have h1 : numHyperplanesContaining (truncIter M 1) f =
      numRankFlatsContaining M (M.rank - 2) f := by
    rw [numHyperplanesContaining_def, numRankFlatsContaining_def, truncIter_eq_truncation]
    congr 1
    ext H
    simp only [mem_ofPred_eq]
    rw [isHyperplane_truncation_iff hk1 (Nat.sub_le M.rank 1), hsub, and_assoc]
  have h2 : numHyperplanesContaining (truncIter M 1) g =
      numRankFlatsContaining M (M.rank - 2) g := by
    rw [numHyperplanesContaining_def, numRankFlatsContaining_def, truncIter_eq_truncation]
    congr 1
    ext H
    simp only [mem_ofPred_eq]
    rw [isHyperplane_truncation_iff hk1 (Nat.sub_le M.rank 1), hsub, and_assoc]
  rw [← h1, ← h2]
  exact isClone_delete_parallel_iff_numHyperplanesContaining_eq (hfg.truncIter 1)

/-- **Iterated-Truncation Flat Equality Characterization**: if `M` is a finite matroid of rank at
least `2`, `f` is freer than `g` in `M`, and `1 ≤ k ≤ M.rank - 1`, then `f` and `g` lie in equally
many rank-`k` flats of `M` if and only if `f` and `g` are clones in the matroid obtained from
`truncIter M (M.rank - k - 1)` by deleting every element outside `{f, g}` parallel to `g`. -/
theorem isClone_truncIter_delete_parallel_iff_numRankFlatsContaining_eq
    [M.Finite] (hr : 2 ≤ M.rank) (hfg : IsFreer M f g)
    {k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ M.rank - 1) :
    numRankFlatsContaining M k f = numRankFlatsContaining M k g ↔
      (truncIter M (M.rank - k - 1) ＼
        ((truncIter M (M.rank - k - 1)).parallelClass g \ {f, g})).IsClone f g := by
  rw [← numHyperplanesContaining_truncIter_eq_numRankFlatsContaining M hk1 hkr hr f,
    ← numHyperplanesContaining_truncIter_eq_numRankFlatsContaining M hk1 hkr hr g]
  exact isClone_delete_parallel_iff_numHyperplanesContaining_eq (hfg.truncIter (M.rank - k - 1))

end TruncationClones

end Papers.arxiv_2501_15606
