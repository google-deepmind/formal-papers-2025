module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward Pearce-Crump, "Permutation
   Equivariant Neural Networks for Symmetric Tensors", arXiv:2503.11276 (v2),
   https://arxiv.org/abs/2503.11276v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11276.LabelledDiagrams

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma

/-!
# Partially and Fully Labelled Diagrams (Subprocedures I and II)

This module formalizes Subprocedures I and II from Section 7 and Appendix D of
`arXiv:2503.11276` (`v1`) under standard Lean axioms, constructing canonical merged partially
labelled diagrams (assigning output-having spiders) and fully labelled diagrams (assigning
remaining input-only spiders) and proving that `subprocedureIIForGrouped π g` enumerates all
coarsenings `F` of `π` whose grouped output shape equals `g`.

## Main definitions

- `Papers.arxiv_2503_11276.PartiallyLabelledDiagram`: fixed output-labelled spiders in
  grouped-output order paired with the unlabelled multiset of input-only wire counts.
- `Papers.arxiv_2503_11276.mergeOutputColoring`, `Papers.arxiv_2503_11276.subprocedureI`:
  canonical merging and enumeration of partially labelled diagrams for a grouped output `g`.
- `Papers.arxiv_2503_11276.FullyLabelledDiagram`,
  `Papers.arxiv_2503_11276.FullyLabelledDiagram.toBipartition`: fixed and free labelled
  spiders and forgetful map to `(k, l)`-bipartitions.
- `Papers.arxiv_2503_11276.mergeInputAssignment`, `Papers.arxiv_2503_11276.subprocedureII`,
  `Papers.arxiv_2503_11276.subprocedureIIForGrouped`: assignment of input-only spiders to
  fixed or free colors.

## Main results

- `Papers.arxiv_2503_11276.mem_subprocedureI_iff`: exact characterization of `subprocedureI π g`.
- `Papers.arxiv_2503_11276.mem_subprocedureIIForGrouped_iff`: `F ∈ subprocedureIIForGrouped π g`
  if and only if `F.groupedOutput = g` and `π ≤ F.toBipartition`.
-/

@[expose] public section

namespace Papers.arxiv_2503_11276

open scoped Papers.arxiv_2503_11276

private theorem finset_univ_val_map_eq_ofFn_ml {t : ℕ} {α : Type*} (f : Fin t → α) :
    (Finset.univ : Finset (Fin t)).val.map f = ↑(List.ofFn f) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Fin.univ_succ, Finset.cons_val, Multiset.map_cons, List.ofFn_succ, ← Multiset.cons_coe]
    congr 1
    rw [Finset.map_val, Multiset.map_map]
    exact ih (f ∘ Fin.succ)

private theorem multiset_sum_map {ι α β : Type*} (S : Finset ι) (g : ι → Multiset α) (f : α → β) :
    (∑ s ∈ S, (g s).map f) = (∑ s ∈ S, g s).map f := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => simp [ha, ih, Multiset.map_add]

private theorem multiset_sum_filter {ι α : Type*} (S : Finset ι) (g : ι → Multiset α)
    (p : α → Prop) [DecidablePred p] :
    (∑ s ∈ S, g s).filter p = ∑ s ∈ S, (g s).filter p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => simp [ha, ih, Multiset.filter_add]

private theorem multiset_sum_card {ι α : Type*} (S : Finset ι) (g : ι → Multiset α) :
    (∑ s ∈ S, g s).card = ∑ s ∈ S, (g s).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => simp [ha, ih]

private theorem sum_fin_list {α : Type*} (L : List α) (f : α → ℕ) :
    (∑ i : Fin L.length, f L[i.1]) = (L.map f).sum := by
  have h : List.ofFn (fun i : Fin L.length => f L[i.1]) = L.map f :=
    List.ext_getElem (by simp) fun i _ _ => by simp
  rw [← List.sum_ofFn, h]

private theorem multiset_map_add_split_fld {α β : Type*} (f : α → β) (N : Multiset α)
    (A B : Multiset β) (h : N.map f = A + B) :
    ∃ N₁ N₂ : Multiset α, N = N₁ + N₂ ∧ N₁.map f = A ∧ N₂.map f = B := by
  induction N using Multiset.induction_on generalizing A B with
  | empty =>
    simp only [Multiset.map_zero, eq_comm, add_eq_zero] at h
    exact ⟨0, 0, rfl, by simp [h.1], by simp [h.2]⟩
  | cons a N ih =>
    rw [Multiset.map_cons] at h
    rcases Multiset.mem_add.mp (h ▸ Multiset.mem_cons_self (f a) (N.map f)) with ha | ha
    · obtain ⟨A', rfl⟩ := Multiset.exists_cons_of_mem ha
      rw [Multiset.cons_add, Multiset.cons_inj_right] at h
      obtain ⟨N₁, N₂, rfl, h1, h2⟩ := ih A' B h
      exact ⟨a ::ₘ N₁, N₂, (Multiset.cons_add a N₁ N₂).symm, by rw [Multiset.map_cons, h1], h2⟩
    · obtain ⟨B', rfl⟩ := Multiset.exists_cons_of_mem ha
      rw [Multiset.add_cons, Multiset.cons_inj_right] at h
      obtain ⟨N₁, N₂, rfl, h1, h2⟩ := ih A B' h
      exact ⟨N₁, a ::ₘ N₂, (Multiset.add_cons a N₁ N₂).symm, h1, by rw [Multiset.map_cons, h2]⟩

private theorem multiset_map_fin_split {α β : Type*} (f : α → β) (N : Multiset α)
    {m : ℕ} (g : Fin m → β) (h : N.map f = Finset.univ.val.map g) :
    ∃ K : Fin m → α, Finset.univ.val.map K = N ∧ ∀ j, f (K j) = g j := by
  induction m generalizing N with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.empty_val, Multiset.map_zero,
      Multiset.map_eq_zero] at h
    subst h
    exact ⟨fun j => j.elim0, rfl, fun j => j.elim0⟩
  | succ m ih =>
    rw [Fin.univ_succ, Finset.cons_val, Multiset.map_cons] at h
    rcases Multiset.mem_map.mp (h ▸ Multiset.mem_cons_self (g 0) _) with ⟨a, ha, hfa⟩
    obtain ⟨N', rfl⟩ := Multiset.exists_cons_of_mem ha
    rw [Multiset.map_cons, hfa, Multiset.cons_inj_right, Finset.map_val, Multiset.map_map] at h
    obtain ⟨K', hK', hget⟩ := ih N' (g ∘ Fin.succ) h
    refine ⟨Fin.cons a K', ?_, Fin.cases hfa hget⟩
    rw [Fin.univ_succ, Finset.cons_val, Multiset.map_cons, Finset.map_val, Multiset.map_map]
    simpa [Function.comp_def] using congrArg (a ::ₘ ·) hK'

private theorem exists_partition_finsets {ι α : Type*} (S : Finset ι) (f : ι → α)
    {m : ℕ} (B : Fin m → Multiset α) (hsum : ∑ j, B j = S.val.map f) :
    ∃ P : Fin m → Finset ι, (∀ j, (P j).val.map f = B j) ∧ (∀ i ∈ S, ∃ j, i ∈ P j) ∧
      Pairwise (fun j₁ j₂ => Disjoint (P j₁) (P j₂)) ∧ (∀ j, P j ⊆ S) := by
  induction m generalizing S with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, eq_comm, Multiset.map_eq_zero,
      Finset.val_eq_zero] at hsum
    exact ⟨fun j => j.elim0, fun j => j.elim0,
      fun i hi => absurd (hsum ▸ hi) (Finset.notMem_empty i),
      fun j₁ => j₁.elim0, fun j => j.elim0⟩
  | succ m ih =>
    rw [Fin.sum_univ_succ] at hsum
    obtain ⟨N₁, N₂, hN, h1, h2⟩ := multiset_map_add_split_fld f S.val (B 0) _ hsum.symm
    have hnod : (N₁ + N₂).Nodup := hN ▸ S.nodup
    let S₁ : Finset ι := ⟨N₁, (Multiset.nodup_add.mp hnod).1⟩
    let S₂ : Finset ι := ⟨N₂, (Multiset.nodup_add.mp hnod).2.1⟩
    have hdisj : Disjoint S₁ S₂ :=
      Finset.disjoint_left.mpr fun _ ha hb =>
        Multiset.disjoint_left.mp (Multiset.nodup_add.mp hnod).2.2 ha hb
    have hcov : ∀ i ∈ S, i ∈ S₁ ∨ i ∈ S₂ := fun i hi =>
      Multiset.mem_add.mp (hN ▸ Finset.mem_val.mpr hi)
    have hsub₁ : S₁ ⊆ S := fun i hi =>
      Finset.mem_val.mp (hN ▸ Multiset.mem_add.mpr (Or.inl (Finset.mem_val.mpr hi)))
    have hsub₂ : S₂ ⊆ S := fun i hi =>
      Finset.mem_val.mp (hN ▸ Multiset.mem_add.mpr (Or.inr (Finset.mem_val.mpr hi)))
    obtain ⟨P', hP', hcov', hpair', hsub'⟩ := ih S₂ (fun j => B j.succ) h2.symm
    refine ⟨Fin.cons S₁ P', Fin.cases h1 hP', fun i hi => ?_, fun j₁ j₂ hne => ?_,
      Fin.cases hsub₁ fun j => (hsub' j).trans hsub₂⟩
    · rcases hcov i hi with hi1 | hi2
      · exact ⟨0, hi1⟩
      · obtain ⟨j, hj⟩ := hcov' i hi2
        exact ⟨j.succ, hj⟩
    · cases j₁ using Fin.cases with
      | zero => cases j₂ using Fin.cases with
        | zero => exact absurd rfl hne
        | succ k => exact hdisj.mono_right (hsub' k)
      | succ k₁ => cases j₂ using Fin.cases with
        | zero => exact (hdisj.mono_right (hsub' k₁)).symm
        | succ k₂ => exact hpair' (fun h => hne (congrArg Fin.succ h))

private theorem exists_partition_fin_univ {t m : ℕ} {α : Type*} (f : Fin t → α)
    (B : Fin m → Multiset α) (hsum : ∑ j, B j = Finset.univ.val.map f) :
    ∃ φ : Fin t → Fin m, ∀ j, (Finset.univ.filter fun i => φ i = j).val.map f = B j := by
  classical
  obtain ⟨P, hP, hcov, hdisj, _⟩ := exists_partition_finsets Finset.univ f B hsum
  let φ : Fin t → Fin m := fun i => Classical.choose (hcov i (Finset.mem_univ i))
  have hφ : ∀ i, i ∈ P (φ i) := fun i => Classical.choose_spec (hcov i (Finset.mem_univ i))
  refine ⟨φ, fun j => ?_⟩
  have hfilt : (Finset.univ.filter fun i => φ i = j) = P j := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h ▸ hφ i, fun hi => by_contra fun hne =>
      Finset.disjoint_left.mp (hdisj hne) (hφ i) hi⟩
  rw [hfilt]
  exact hP j

/-! ### Partially Labelled Diagrams and Subprocedure I -/

/-- A merged partially labelled diagram of a `(k, l)`-bipartition: fixed output-labelled spiders
`(fixInOut q, groupedOutput.counts q)` in grouped-output order, plus the unlabelled multiset of
input-only wire counts `unlabelledIn`. -/
structure PartiallyLabelledDiagram (k l : ℕ) where
  /-- Grouped output pattern of the labelled spiders. -/
  groupedOutput : GroupedOutput l
  /-- Input wire counts contributed by the output spiders merged into each fixed color `q`. -/
  fixInOut : Fin groupedOutput.numColors → ℕ
  /-- Input wire counts of the remaining unlabelled input-only spiders. -/
  unlabelledIn : Multiset ℕ
  /-- Total input wires across output-labelled and unlabelled spiders sum to `k`. -/
  sum_in : ∑ q, fixInOut q + unlabelledIn.sum = k

namespace PartiallyLabelledDiagram

instance instDecidableEq (k l : ℕ) : DecidableEq (PartiallyLabelledDiagram k l) := by
  rintro ⟨g₁, f₁, u₁, _⟩ ⟨g₂, f₂, u₂, _⟩
  by_cases hg : g₁ = g₂
  · subst hg
    exact decidable_of_iff (f₁ = f₂ ∧ u₁ = u₂)
      ⟨fun ⟨h1, h2⟩ => by subst h1 h2; rfl, fun h => by cases h; exact ⟨rfl, rfl⟩⟩
  · exact isFalse fun h => hg (congrArg PartiallyLabelledDiagram.groupedOutput h)

/-- Extensionality for `PartiallyLabelledDiagram k l` up to `Fin.cast` of `numColors`. -/
theorem ext_of_eq {k l : ℕ} {P₁ P₂ : PartiallyLabelledDiagram k l}
    (hg : P₁.groupedOutput = P₂.groupedOutput)
    (hf : ∀ q, P₁.fixInOut q = P₂.fixInOut (Fin.cast (congrArg GroupedOutput.numColors hg) q))
    (hu : P₁.unlabelledIn = P₂.unlabelledIn) : P₁ = P₂ := by
  rcases P₁ with ⟨g₁, f₁, u₁, _⟩
  rcases P₂ with ⟨g₂, f₂, u₂, _⟩
  simp only at hg hu
  subst hg hu
  have heq : f₁ = f₂ := funext hf
  subst heq
  rfl

end PartiallyLabelledDiagram

/-- Merges an output-spider coloring `α` into a canonical `PartiallyLabelledDiagram k l`,
sorting merged spiders by decreasing output wires and breaking ties by ascending label. -/
def mergeOutputColoring {k l : ℕ} (π : Bipartition k l)
    (α : Fin (outputSpiders π).length → Fin (outputSpiders π).length) :
    PartiallyLabelledDiagram k l :=
  let outSum (c : Fin (outputSpiders π).length) : ℕ :=
    ∑ i ∈ Finset.univ.filter fun i => α i = c, ((outputSpiders π)[i.1]).2
  let inSum (c : Fin (outputSpiders π).length) : ℕ :=
    ∑ i ∈ Finset.univ.filter fun i => α i = c, ((outputSpiders π)[i.1]).1
  let cols : List (Fin (outputSpiders π).length) := (Finset.univ.image α).sort (scoreGe outSum)
  { groupedOutput :=
      { numColors := cols.length
        counts := fun q => outSum cols[q.1]
        counts_antitone := by exact antitone_score_sort (Finset.univ.image α) outSum
        counts_pos := fun q => by
          rcases Finset.mem_image.mp ((Finset.mem_sort (scoreGe outSum)).mp (List.getElem_mem q.2))
            with ⟨i, _, hi⟩
          exact lt_of_lt_of_le (outputSpiders_pos π (List.getElem_mem i.2))
            (Finset.single_le_sum (f := fun j => ((outputSpiders π)[j.1]).2)
              (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))
        counts_sum := by
          rw [sum_sort_scoreGe (Finset.univ.image α) outSum outSum,
            Finset.sum_fiberwise_of_maps_to
              (fun _ _ => Finset.mem_image_of_mem α (Finset.mem_univ _)),
            sum_fin_list, sum_outputSpiders_snd π] }
    fixInOut := fun q => inSum cols[q.1]
    unlabelledIn := ↑((inputOnlySpiders π).map Prod.fst)
    sum_in := by
      change (∑ q : Fin cols.length, inSum cols[q.1]) + _ = k
      rw [sum_sort_scoreGe (Finset.univ.image α) outSum inSum,
        Finset.sum_fiberwise_of_maps_to
          (fun _ _ => Finset.mem_image_of_mem α (Finset.mem_univ _)),
        sum_fin_list, Multiset.sum_coe]
      exact sum_outputSpiders_fst_add_inputOnlySpiders_fst π }

/-- **Subprocedure I**: produces the set of all canonically merged partially labelled diagrams of
`π` matching grouped output `g`. -/
def subprocedureI {k l : ℕ} (π : Bipartition k l) (g : GroupedOutput l) :
    Finset (PartiallyLabelledDiagram k l) :=
  (Finset.univ.image (mergeOutputColoring π)).filter fun P => P.groupedOutput = g

/-- Characterization of membership in `subprocedureI π g` via surjections onto `Fin g.numColors`.
-/
theorem mem_subprocedureI_iff {k l : ℕ} (π : Bipartition k l) (g : GroupedOutput l)
    (P : PartiallyLabelledDiagram k l) :
    P ∈ subprocedureI π g ↔
      P.groupedOutput = g ∧ P.unlabelledIn = ↑((inputOnlySpiders π).map Prod.fst) ∧
        ∃ α : Fin (outputSpiders π).length → Fin P.groupedOutput.numColors,
          (∀ q, ∑ i ∈ Finset.univ.filter fun i => α i = q,
              ((outputSpiders π)[i.1]).2 = P.groupedOutput.counts q) ∧
            (∀ q, ∑ i ∈ Finset.univ.filter fun i => α i = q,
              ((outputSpiders π)[i.1]).1 = P.fixInOut q) := by
  simp only [subprocedureI, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨α, rfl⟩, hPg⟩
    let outSum (c : Fin (outputSpiders π).length) : ℕ :=
      ∑ i ∈ Finset.univ.filter fun i => α i = c, ((outputSpiders π)[i.1]).2
    let cols := (Finset.univ.image α).sort (scoreGe outSum)
    have hnodup : cols.Nodup := Finset.sort_nodup _ (scoreGe outSum)
    have hmem_col : ∀ i, α i ∈ cols := fun i =>
      (Finset.mem_sort (scoreGe outSum)).mpr (Finset.mem_image_of_mem α (Finset.mem_univ i))
    let α' : Fin (outputSpiders π).length →
        Fin (mergeOutputColoring π α).groupedOutput.numColors :=
      fun i => ⟨cols.idxOf (α i), List.idxOf_lt_length_iff.mpr (hmem_col i)⟩
    have hfilt_eq : ∀ q : Fin (mergeOutputColoring π α).groupedOutput.numColors,
        (Finset.univ.filter fun i => α' i = q) = Finset.univ.filter fun i => α i = cols[q.1] :=
      fun q => Finset.ext fun i => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => by
            have hc := congrArg (fun idx : Fin cols.length => cols[idx.1]) h
            simpa [α', List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hmem_col i))] using hc,
          fun h => Fin.ext (by
            change cols.idxOf (α i) = q.1
            rw [h]
            exact hnodup.idxOf_getElem q.1 q.2)⟩
    refine ⟨hPg, rfl, α', fun q => ?_, fun q => ?_⟩ <;> rw [hfilt_eq q] <;> rfl
  · rintro ⟨hg_eq, hunl, α, hout, hin⟩
    have hsurj : Function.Surjective α := fun q => by
      have hpos : 0 < ∑ i ∈ Finset.univ.filter fun i => α i = q, ((outputSpiders π)[i.1]).2 :=
        (hout q).symm ▸ P.groupedOutput.counts_pos q
      by_contra hnone
      push Not at hnone
      have hemp : (Finset.univ.filter fun i => α i = q) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun i _ => hnone i
      rw [hemp, Finset.sum_empty] at hpos
      omega
    have hle : P.groupedOutput.numColors ≤ (outputSpiders π).length := by
      simpa using Fintype.card_le_of_surjective α hsurj
    let α' : Fin (outputSpiders π).length → Fin (outputSpiders π).length :=
      fun i => Fin.castLE hle (α i)
    let outSum (c : Fin (outputSpiders π).length) : ℕ :=
      ∑ i ∈ Finset.univ.filter fun i => α' i = c, ((outputSpiders π)[i.1]).2
    have hfilt : ∀ q : Fin P.groupedOutput.numColors,
        (Finset.univ.filter fun i => α' i = Fin.castLE hle q) =
          Finset.univ.filter fun i => α i = q := fun q =>
      Finset.ext fun i => by simp [α', (Fin.castLE_injective hle).eq_iff]
    let L := List.ofFn (fun q : Fin P.groupedOutput.numColors => Fin.castLE hle q)
    have himg : Finset.univ.image α' = L.toFinset := by
      ext c
      simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset,
        List.mem_ofFn, α', L]
      exact ⟨fun ⟨i, hi⟩ => ⟨α i, hi⟩,
        fun ⟨q, hq⟩ => by obtain ⟨i, rfl⟩ := hsurj q; exact ⟨i, hq⟩⟩
    have hcols : (Finset.univ.image α').sort (scoreGe outSum) = L :=
      sort_scoreGe_eq_ofFn_castLE hle _ outSum himg fun q₁ q₂ hq => by
        simp only [outSum, hfilt, hout]
        exact P.groupedOutput.counts_antitone hq
    have hlen_cols : ((Finset.univ.image α').sort (scoreGe outSum)).length =
        P.groupedOutput.numColors := by
      rw [hcols]
      simp [L]
    have hget : ∀ q : Fin ((Finset.univ.image α').sort (scoreGe outSum)).length,
        ((Finset.univ.image α').sort (scoreGe outSum))[q.1] =
          Fin.castLE hle (Fin.cast hlen_cols q) :=
      fun q => Fin.ext (by simp [hcols, L])
    have hmerge_g : (mergeOutputColoring π α').groupedOutput = P.groupedOutput := by
      refine GroupedOutput.ext_of_eq hlen_cols fun q => ?_
      change (∑ i ∈ Finset.univ.filter fun i =>
          α' i = ((Finset.univ.image α').sort (scoreGe outSum))[q.1],
          ((outputSpiders π)[i.1]).2) = _
      rw [hget q, hfilt, hout]
      rfl
    have hmergeP : mergeOutputColoring π α' = P := by
      refine PartiallyLabelledDiagram.ext_of_eq hmerge_g (fun q => ?_) hunl.symm
      change (∑ i ∈ Finset.univ.filter fun i =>
          α' i = ((Finset.univ.image α').sort (scoreGe outSum))[q.1],
          ((outputSpiders π)[i.1]).1) = _
      rw [hget q, hfilt, hin]
      rfl
    exact ⟨⟨α', hmergeP⟩, hmergeP.symm ▸ hg_eq⟩

/-! ### Fully Labelled Diagrams and Subprocedure II -/

/-- A merged fully labelled diagram of a `(k, l)`-bipartition: `groupedOutput.numColors` fixed
colors with wire profiles `(fixIn q, groupedOutput.counts q)` and `numFree` free colors with
input-only profiles `(freeIn p, 0)` sorted in non-increasing order. -/
structure FullyLabelledDiagram (k l : ℕ) where
  /-- Grouped output pattern of the fixed colors. -/
  groupedOutput : GroupedOutput l
  /-- Total input wires assigned to each fixed color `q`. -/
  fixIn : Fin groupedOutput.numColors → ℕ
  /-- Number of distinct free colors (with zero output wires). -/
  numFree : ℕ
  /-- Input wires of each free color in non-increasing order. -/
  freeIn : Fin numFree → ℕ
  /-- Free input-wire counts are non-increasing. -/
  freeIn_antitone : Antitone freeIn
  /-- Every free color has at least one input wire. -/
  freeIn_pos : ∀ p, 0 < freeIn p
  /-- Total input wires across fixed and free colors equal `k`. -/
  sum_in : ∑ q, fixIn q + ∑ p, freeIn p = k

namespace FullyLabelledDiagram

/-- Total number of labelled spiders (`numColors + numFree`) in a fully labelled diagram. -/
def numSpiders {k l : ℕ} (F : FullyLabelledDiagram k l) : ℕ :=
  F.groupedOutput.numColors + F.numFree

theorem numSpiders_def {k l : ℕ} (F : FullyLabelledDiagram k l) :
    F.numSpiders = F.groupedOutput.numColors + F.numFree := by rfl

instance instDecidableEq (k l : ℕ) : DecidableEq (FullyLabelledDiagram k l) := by
  rintro ⟨g₁, fx₁, f₁, fr₁, _, _, _⟩ ⟨g₂, fx₂, f₂, fr₂, _, _, _⟩
  by_cases hg : g₁ = g₂
  · by_cases hf : f₁ = f₂
    · subst hg hf
      exact decidable_of_iff (fx₁ = fx₂ ∧ fr₁ = fr₂)
        ⟨fun ⟨h1, h2⟩ => by subst h1 h2; rfl, fun h => by cases h; exact ⟨rfl, rfl⟩⟩
    · exact isFalse fun h => hf (congrArg FullyLabelledDiagram.numFree h)
  · exact isFalse fun h => hg (congrArg FullyLabelledDiagram.groupedOutput h)

/-- Extensionality for `FullyLabelledDiagram k l` up to `Fin.cast` of `numColors` and `numFree`. -/
theorem ext_of_eq {k l : ℕ} {F₁ F₂ : FullyLabelledDiagram k l}
    (hg : F₁.groupedOutput = F₂.groupedOutput)
    (hfx : ∀ q, F₁.fixIn q = F₂.fixIn (Fin.cast (congrArg GroupedOutput.numColors hg) q))
    (hf : F₁.numFree = F₂.numFree)
    (hfr : ∀ p, F₁.freeIn p = F₂.freeIn (Fin.cast hf p)) : F₁ = F₂ := by
  rcases F₁ with ⟨g₁, fx₁, f₁, fr₁, _, _, _⟩
  rcases F₂ with ⟨g₂, fx₂, f₂, fr₂, _, _, _⟩
  simp only at hg hf
  subst hg hf
  have e1 : fx₁ = fx₂ := funext hfx
  have e2 : fr₁ = fr₂ := funext hfr
  subst e1 e2
  rfl

/-- Transport of `freeIn` along equality of `FullyLabelledDiagram`s. -/
theorem freeIn_eq_of_eq {k l : ℕ} {F₁ F₂ : FullyLabelledDiagram k l}
    (h : F₁ = F₂) (hf : F₁.numFree = F₂.numFree) (p : Fin F₁.numFree) :
    F₁.freeIn p = F₂.freeIn (Fin.cast hf p) := by subst h; rfl

/-- Underlying `(k, l)`-bipartition obtained by forgetting the symbolic labels of `F`. -/
def toBipartition {k l : ℕ} (F : FullyLabelledDiagram k l) : Bipartition k l where
  parts :=
    (Finset.univ : Finset (Fin F.groupedOutput.numColors)).val.map
        (fun q => (F.fixIn q, F.groupedOutput.counts q)) +
      (Finset.univ : Finset (Fin F.numFree)).val.map (fun p => (F.freeIn p, 0))
  parts_ne_zero := fun hb => by
    rcases Multiset.mem_add.mp hb with hb1 | hb2
    · rcases Multiset.mem_map.mp hb1 with ⟨q, _, rfl⟩
      exact fun h0 => (F.groupedOutput.counts_pos q).ne' (congrArg Prod.snd h0)
    · rcases Multiset.mem_map.mp hb2 with ⟨p, _, rfl⟩
      exact fun h0 => (F.freeIn_pos p).ne' (congrArg Prod.fst h0)
  sum_fst := by
    rw [Multiset.map_add, Multiset.sum_add, Multiset.map_map, Multiset.map_map]
    exact F.sum_in
  sum_snd := by
    rw [Multiset.map_add, Multiset.sum_add, Multiset.map_map, Multiset.map_map]
    simp only [Function.comp_def, Multiset.sum_map_zero, add_zero]
    exact F.groupedOutput.counts_sum

/-- Blocks of `F.toBipartition` expressed in terms of `F.fixIn`, `F.groupedOutput`, and
`F.freeIn`. -/
theorem toBipartition_parts {k l : ℕ} (F : FullyLabelledDiagram k l) :
    F.toBipartition.parts =
      (Finset.univ : Finset (Fin F.groupedOutput.numColors)).val.map
          (fun q => (F.fixIn q, F.groupedOutput.counts q)) +
        (Finset.univ : Finset (Fin F.numFree)).val.map (fun p => (F.freeIn p, 0)) := by rfl

@[simp]
theorem card_parts_toBipartition {k l : ℕ} (F : FullyLabelledDiagram k l) :
    F.toBipartition.parts.card = F.numSpiders := by
  rw [toBipartition_parts, numSpiders_def]
  simp

end FullyLabelledDiagram

/-- Merges an assignment `β` of the sorted unlabelled input-only spiders into fixed or new free
colors, normalizing free colors in decreasing order of total input wires. -/
def mergeInputAssignment {k l : ℕ} (P : PartiallyLabelledDiagram k l)
    (β : Fin (P.unlabelledIn.sort (· ≥ ·)).length →
      Fin P.groupedOutput.numColors ⊕ Fin (P.unlabelledIn.sort (· ≥ ·)).length) :
    FullyLabelledDiagram k l :=
  let inList : List ℕ := P.unlabelledIn.sort (· ≥ ·)
  let freeSum (c : Fin inList.length) : ℕ :=
    ∑ j ∈ Finset.univ.filter fun j => β j = Sum.inr c, inList[j.1]
  let freeCols : List (Fin inList.length) :=
    (Finset.univ.filter fun c => 0 < freeSum c).sort (scoreGe freeSum)
  { groupedOutput := P.groupedOutput
    fixIn := fun q =>
      P.fixInOut q + ∑ j ∈ Finset.univ.filter fun j => β j = Sum.inl q, inList[j.1]
    numFree := freeCols.length
    freeIn := fun p => freeSum freeCols[p.1]
    freeIn_antitone := by
      exact antitone_score_sort (Finset.univ.filter fun c => 0 < freeSum c) freeSum
    freeIn_pos := fun p =>
      (Finset.mem_filter.mp
        ((Finset.mem_sort (scoreGe freeSum)).mp (List.getElem_mem p.2))).2
    sum_in := by
      have hsum_free : (∑ p : Fin freeCols.length, freeSum freeCols[p.1]) =
          ∑ c : Fin inList.length, freeSum c := by
        rw [sum_sort_scoreGe (Finset.univ.filter fun c => 0 < freeSum c) freeSum freeSum]
        exact Finset.sum_subset (Finset.filter_subset _ _) fun c _ hc => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hc
          exact hc
      have hsplit_j : (∑ j : Fin inList.length, inList[j.1]) =
          (∑ q : Fin P.groupedOutput.numColors,
            ∑ j ∈ Finset.univ.filter fun j => β j = Sum.inl q, inList[j.1]) +
          (∑ c : Fin inList.length, freeSum c) := by
        have hpart : ∀ j : Fin inList.length, inList[j.1] =
            (∑ q : Fin P.groupedOutput.numColors, if β j = Sum.inl q then inList[j.1] else 0) +
            (∑ c : Fin inList.length, if β j = Sum.inr c then inList[j.1] else 0) := fun j => by
          cases hβ : β j <;> simp [Sum.inl.injEq, Sum.inr.injEq]
        conv_lhs => arg 2; ext j; rw [hpart j]
        rw [Finset.sum_add_distrib, Finset.sum_comm]
        congr 1
        · exact Finset.sum_congr rfl fun q _ => (Finset.sum_filter _ _).symm
        · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ => (Finset.sum_filter _ _).symm
      have hinSum : (∑ j : Fin inList.length, inList[j.1]) = P.unlabelledIn.sum := by
        rw [← List.sum_ofFn, List.ofFn_getElem, ← Multiset.sum_coe,
          Multiset.sort_eq P.unlabelledIn (· ≥ ·)]
      rw [Finset.sum_add_distrib, hsum_free, add_assoc, ← hsplit_j, hinSum]; exact P.sum_in }

@[simp]
theorem mergeInputAssignment_groupedOutput {k l : ℕ} (P : PartiallyLabelledDiagram k l)
    (β : Fin (P.unlabelledIn.sort (· ≥ ·)).length →
      Fin P.groupedOutput.numColors ⊕ Fin (P.unlabelledIn.sort (· ≥ ·)).length) :
    (mergeInputAssignment P β).groupedOutput = P.groupedOutput := by rfl

theorem mergeInputAssignment_fixIn {k l : ℕ} (P : PartiallyLabelledDiagram k l)
    (β : Fin (P.unlabelledIn.sort (· ≥ ·)).length →
      Fin P.groupedOutput.numColors ⊕ Fin (P.unlabelledIn.sort (· ≥ ·)).length)
    (q : Fin P.groupedOutput.numColors) :
    (mergeInputAssignment P β).fixIn
        (Fin.cast (congrArg GroupedOutput.numColors
          (mergeInputAssignment_groupedOutput P β).symm) q) =
      P.fixInOut q +
        ∑ j ∈ Finset.univ.filter fun j => β j = Sum.inl q, (P.unlabelledIn.sort (· ≥ ·))[j.1] := by
  rfl

theorem mergeInputAssignment_numFree {k l : ℕ} (P : PartiallyLabelledDiagram k l)
    (β : Fin (P.unlabelledIn.sort (· ≥ ·)).length →
      Fin P.groupedOutput.numColors ⊕ Fin (P.unlabelledIn.sort (· ≥ ·)).length) :
    (mergeInputAssignment P β).numFree =
      ((Finset.univ.filter fun c : Fin (P.unlabelledIn.sort (· ≥ ·)).length =>
          0 < ∑ j ∈ Finset.univ.filter fun j => β j = Sum.inr c,
            (P.unlabelledIn.sort (· ≥ ·))[j.1]).sort
        (scoreGe fun c => ∑ j ∈ Finset.univ.filter fun j => β j = Sum.inr c,
          (P.unlabelledIn.sort (· ≥ ·))[j.1])).length := by rfl

theorem mergeInputAssignment_freeIn {k l : ℕ} (P : PartiallyLabelledDiagram k l)
    (β : Fin (P.unlabelledIn.sort (· ≥ ·)).length →
      Fin P.groupedOutput.numColors ⊕ Fin (P.unlabelledIn.sort (· ≥ ·)).length)
    (p : Fin (mergeInputAssignment P β).numFree) :
    (mergeInputAssignment P β).freeIn p =
      ∑ j ∈ Finset.univ.filter fun j =>
        β j = Sum.inr
          (((Finset.univ.filter fun c : Fin (P.unlabelledIn.sort (· ≥ ·)).length =>
              0 < ∑ j ∈ Finset.univ.filter fun j => β j = Sum.inr c,
                (P.unlabelledIn.sort (· ≥ ·))[j.1]).sort
            (scoreGe fun c => ∑ j ∈ Finset.univ.filter fun j => β j = Sum.inr c,
              (P.unlabelledIn.sort (· ≥ ·))[j.1]))[p.1]),
        (P.unlabelledIn.sort (· ≥ ·))[j.1] := by rfl

/-- **Subprocedure II**: enumerates all distinct merged fully labelled diagrams reachable from a
partially labelled diagram `P` by assigning its unlabelled input-only spiders to fixed or free
colors. -/
def subprocedureII {k l : ℕ} (P : PartiallyLabelledDiagram k l) :
    Finset (FullyLabelledDiagram k l) :=
  Finset.univ.image (mergeInputAssignment P)

theorem subprocedureII_def {k l : ℕ} (P : PartiallyLabelledDiagram k l) :
    subprocedureII P = Finset.univ.image (mergeInputAssignment P) := by rfl

/-- Combined output of Subprocedures I and II for a `(k, l)`-bipartition `π` and grouped output
`g`. -/
def subprocedureIIForGrouped {k l : ℕ} (π : Bipartition k l) (g : GroupedOutput l) :
    Finset (FullyLabelledDiagram k l) :=
  (subprocedureI π g).biUnion subprocedureII

private theorem multiset_filter_split_pos_zero (M : Multiset (ℕ × ℕ)) :
    M.filter (fun p => 0 < p.2) + M.filter (fun p => p.2 = 0) = M := by
  ext p
  rw [Multiset.count_add, Multiset.count_filter, Multiset.count_filter]
  by_cases h : p.2 = 0 <;> simp [h]

private theorem multiset_map_fst_sum (M : Multiset (ℕ × ℕ)) :
    (M.map Prod.fst).sum = M.sum.1 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih => simp [ih]

private theorem multiset_map_snd_sum (M : Multiset (ℕ × ℕ)) :
    (M.map Prod.snd).sum = M.sum.2 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih => simp [ih]

private theorem finset_sum_prod_fst {ι : Type*} (S : Finset ι) (g : ι → ℕ × ℕ) :
    (∑ x ∈ S, g x).1 = ∑ x ∈ S, (g x).1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => simp [ha, ih]

private theorem finset_sum_prod_snd {ι : Type*} (S : Finset ι) (g : ι → ℕ × ℕ) :
    (∑ x ∈ S, g x).2 = ∑ x ∈ S, (g x).2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => simp [ha, ih]

private theorem sort_unlabelledIn_eq_inputOnly {k l : ℕ} (π : Bipartition k l)
    {P : PartiallyLabelledDiagram k l}
    (hunl : P.unlabelledIn = ↑((inputOnlySpiders π).map Prod.fst)) :
    P.unlabelledIn.sort (· ≥ ·) = (inputOnlySpiders π).map Prod.fst := by
  have hpair_sp : (inputOnlySpiders π).Pairwise spiderGe := by
    rw [inputOnlySpiders_def, sortedSpiders_def]
    exact (Multiset.pairwise_sort π.parts spiderGe).sublist List.filter_sublist
  have hpair_fst : ((inputOnlySpiders π).map Prod.fst).Pairwise (· ≥ ·) := by
    rw [List.pairwise_iff_getElem] at hpair_sp ⊢
    intro i j hi hj hij
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map]
    have ha0 := inputOnlySpiders_snd_zero π (List.getElem_mem hi)
    have hb0 := inputOnlySpiders_snd_zero π (List.getElem_mem hj)
    have hsp := hpair_sp i j hi hj hij
    rw [spiderGe_def] at hsp
    rcases hsp with hlt | ⟨_, hle⟩ <;> [omega; exact hle]
  have hperm : List.Perm (P.unlabelledIn.sort (· ≥ ·)) ((inputOnlySpiders π).map Prod.fst) :=
    Multiset.coe_eq_coe.mp ((Multiset.sort_eq P.unlabelledIn (· ≥ ·)).trans hunl)
  exact hperm.eq_of_pairwise' (Multiset.pairwise_sort _ _) hpair_fst

private theorem mem_subprocedureIIForGrouped_mp {k l : ℕ} {π : Bipartition k l}
    {g : GroupedOutput l} {F : FullyLabelledDiagram k l}
    (hmem : F ∈ subprocedureIIForGrouped π g) :
    F.groupedOutput = g ∧ π ≤ F.toBipartition := by
  classical
  simp only [subprocedureIIForGrouped, Finset.mem_biUnion, subprocedureII, Finset.mem_image,
    Finset.mem_univ, true_and] at hmem
  rcases hmem with ⟨P, hP, β, rfl⟩
  rcases (mem_subprocedureI_iff π g P).mp hP with ⟨hg, hunl, α, hout, hin⟩
  refine ⟨hg, ?_⟩
  let inList : List ℕ := P.unlabelledIn.sort (· ≥ ·)
  have hinList : inList = (inputOnlySpiders π).map Prod.fst := sort_unlabelledIn_eq_inputOnly π hunl
  have hinLen : inList.length = (inputOnlySpiders π).length := by rw [hinList, List.length_map]
  let f : Fin ((outputSpiders π).length + inList.length) → ℕ × ℕ := fun x =>
    if h : x.1 < (outputSpiders π).length then (outputSpiders π)[x.1]
    else (inList[x.1 - (outputSpiders π).length]'(by
      show x.1 - (outputSpiders π).length < inList.length
      have := x.2
      omega), 0)
  have hf : (List.ofFn f : Multiset (ℕ × ℕ)) = π.parts := by
    have hL : List.ofFn f = outputSpiders π ++ inputOnlySpiders π := by
      refine List.ext_getElem (by simp [hinLen]) fun x hx1 hx2 => ?_
      by_cases hlt : x < (outputSpiders π).length
      · simp [f, hlt, List.getElem_append_left]
      · have hge : (outputSpiders π).length ≤ x := Nat.le_of_not_lt hlt
        have hx_sub : x - (outputSpiders π).length < inList.length := by
          simp only [List.length_ofFn] at hx1
          omega
        simp only [List.getElem_ofFn, f, hlt, ↓reduceDIte, List.getElem_append_right hge]
        ext1
        · simp [hinList]
        · exact (inputOnlySpiders_snd_zero π (List.getElem_mem (by omega))).symm
    rw [hL, ← sortedSpiders_eq_append π, coe_sortedSpiders]
  let v : Fin ((outputSpiders π).length + inList.length) →
      Fin P.groupedOutput.numColors ⊕ Fin inList.length := fun x =>
    if h : x.1 < (outputSpiders π).length then Sum.inl (α ⟨x.1, h⟩)
    else β (⟨x.1 - (outputSpiders π).length, by have := x.2; omega⟩ : Fin inList.length)
  let freeSum (c : Fin inList.length) : ℕ :=
    ∑ j ∈ Finset.univ.filter fun j => β j = Sum.inr c, inList[j.1]
  have hsum_v : ∀ z, (∑ x ∈ Finset.univ.filter fun x => v x = z, f x) =
      (∑ i ∈ Finset.univ.filter fun i => Sum.inl (α i) = z, (outputSpiders π)[i.1]) +
      (∑ j ∈ Finset.univ.filter fun j => β j = z, (inList[j.1], 0)) := fun z => by
    simp only [Finset.sum_filter, Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [f, v, i.2]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hnot : ¬ ((outputSpiders π).length + j.1 < (outputSpiders π).length) := by omega
      simp [f, v, hnot]
  have himg : Finset.univ.image v =
      (Finset.univ : Finset (Fin P.groupedOutput.numColors)).image Sum.inl ∪
        (Finset.univ.filter fun c => 0 < freeSum c).image Sum.inr := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_filter]
    constructor
    · rintro ⟨x, hx⟩
      rw [← hx]
      dsimp only [v]
      split_ifs with hlt
      · exact Or.inl ⟨α ⟨x.1, hlt⟩, rfl⟩
      · let j : Fin inList.length :=
          ⟨x.1 - (outputSpiders π).length, by have := x.2; omega⟩
        cases hβ : β j with
        | inl q => exact Or.inl ⟨q, rfl⟩
        | inr c =>
          refine Or.inr ⟨c, ?_, rfl⟩
          have hcpos : 0 < inList[j.1] := by
            have hmem : (inputOnlySpiders π)[j.1]'(by omega) ∈ inputOnlySpiders π :=
              List.getElem_mem _
            simpa [hinList] using inputOnlySpiders_fst_pos π hmem
          exact lt_of_lt_of_le hcpos (Finset.single_le_sum (f := fun j => inList[j.1])
            (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hβ⟩))
    · rintro (⟨q, rfl⟩ | ⟨c, hpos, rfl⟩)
      · have hposq : 0 < ∑ i ∈ Finset.univ.filter fun i => α i = q,
            ((outputSpiders π)[i.1]).2 := (hout q).symm ▸ P.groupedOutput.counts_pos q
        by_contra hnone
        push Not at hnone
        have hemp : (Finset.univ.filter fun i => α i = q) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun i _ hi =>
            hnone (Fin.castAdd inList.length i) (by simp [v, i.2, hi])
        rw [hemp, Finset.sum_empty] at hposq
        omega
      · by_contra hnone
        push Not at hnone
        have hemp : (Finset.univ.filter fun j : Fin inList.length => β j = Sum.inr c) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun j _ hj => by
            have hnot : ¬ ((outputSpiders π).length + j.1 < (outputSpiders π).length) := by omega
            apply hnone (Fin.natAdd (outputSpiders π).length j)
            simp [v, hnot, hj]
        dsimp only [freeSum] at hpos
        rw [hemp, Finset.sum_empty] at hpos
        omega
  have hdisj : Disjoint ((Finset.univ : Finset (Fin P.groupedOutput.numColors)).image Sum.inl)
      ((Finset.univ.filter fun c => 0 < freeSum c).image Sum.inr) :=
    Finset.disjoint_left.mpr fun _ ha hb => by
      rcases Finset.mem_image.mp ha with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨_, _, h⟩
      cases h
  have hfuse : Bipartition.fuseBipartition π f hf v = (mergeInputAssignment P β).toBipartition := by
    ext1
    rw [FullyLabelledDiagram.toBipartition_parts]
    change (Finset.univ.image v).val.map (fun z => (Finset.univ.filter fun x => v x = z).sum f) =
      (Finset.univ : Finset (Fin (mergeInputAssignment P β).groupedOutput.numColors)).val.map
          (fun q => ((mergeInputAssignment P β).fixIn q,
            (mergeInputAssignment P β).groupedOutput.counts q)) +
        (Finset.univ : Finset (Fin (mergeInputAssignment P β).numFree)).val.map
          (fun p => ((mergeInputAssignment P β).freeIn p, 0))
    rw [himg, ← Finset.disjUnion_eq_union _ _ hdisj, Finset.disjUnion_val, Multiset.map_add,
      Finset.image_val_of_injOn Sum.inl_injective.injOn,
      Finset.image_val_of_injOn Sum.inr_injective.injOn, Multiset.map_map, Multiset.map_map]
    congr 1
    · refine Multiset.map_congr rfl fun q _ => ?_
      change (Finset.univ.filter fun x => v x = Sum.inl q).sum f = _
      rw [hsum_v]
      have hfst1 :
          (∑ i ∈ Finset.univ.filter fun i =>
            Sum.inl (α i) = (Sum.inl q : Fin P.groupedOutput.numColors ⊕ Fin inList.length),
            (outputSpiders π)[i.1]).1 = P.fixInOut q := by
        rw [finset_sum_prod_fst]
        simp only [Sum.inl.injEq]
        exact hin q
      have hsnd1 :
          (∑ i ∈ Finset.univ.filter fun i =>
            Sum.inl (α i) = (Sum.inl q : Fin P.groupedOutput.numColors ⊕ Fin inList.length),
            (outputSpiders π)[i.1]).2 = P.groupedOutput.counts q := by
        rw [finset_sum_prod_snd]
        simp only [Sum.inl.injEq]
        exact hout q
      ext1
      · have hcast_q : (mergeInputAssignment P β).fixIn q =
            (mergeInputAssignment P β).fixIn
              (Fin.cast (congrArg GroupedOutput.numColors
                (mergeInputAssignment_groupedOutput P β).symm) q) :=
          congrArg (mergeInputAssignment P β).fixIn (Fin.ext rfl)
        rw [Prod.fst_add, hfst1, finset_sum_prod_fst, hcast_q, mergeInputAssignment_fixIn P β q]
      · rw [Prod.snd_add, hsnd1, finset_sum_prod_snd, Finset.sum_const_zero, add_zero]
        rfl
    · rw [finset_univ_val_map_eq_ofFn_ml]
      have hofFn : ((List.ofFn (fun p : Fin (mergeInputAssignment P β).numFree =>
          ((mergeInputAssignment P β).freeIn p, 0)) : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)) =
          ((Finset.univ.filter fun c : Fin inList.length => 0 < freeSum c).sort
            (scoreGe freeSum)).map (fun c => (freeSum c, 0)) := by
        congr 1
        refine List.ext_getElem ?_ fun p _ _ => ?_
        · rw [List.length_ofFn, List.length_map, mergeInputAssignment_numFree]
        · simp only [List.getElem_ofFn, List.getElem_map, mergeInputAssignment_freeIn]
          rfl
      rw [hofFn, ← Multiset.map_coe, Finset.sort_eq _ (scoreGe freeSum)]
      refine Multiset.map_congr rfl fun c _ => ?_
      change (Finset.univ.filter fun x => v x = Sum.inr c).sum f = (freeSum c, 0)
      rw [hsum_v]
      have hemp : (Finset.univ.filter fun i => Sum.inl (α i) = Sum.inr c) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun _ _ h => by cases h
      rw [hemp, Finset.sum_empty, zero_add]
      ext1
      · rw [finset_sum_prod_fst]
      · rw [finset_sum_prod_snd]
        simp
  rw [← hfuse]
  exact Bipartition.le_fuseBipartition π f hf v

private theorem mem_subprocedureIIForGrouped_mpr {k l : ℕ} {π : Bipartition k l}
    {g : GroupedOutput l} {F : FullyLabelledDiagram k l}
    (hg_eq : F.groupedOutput = g) (hle : π ≤ F.toBipartition) :
    F ∈ subprocedureIIForGrouped π g := by
  classical
  subst hg_eq
  rcases (Bipartition.le_iff_refines π F.toBipartition).mp hle with ⟨M, hMne, hMsum, hMmap⟩
  let r := F.groupedOutput.numColors
  let f := F.numFree
  let target : Fin (r + f) → ℕ × ℕ :=
    Fin.addCases (fun q => (F.fixIn q, F.groupedOutput.counts q)) (fun p => (F.freeIn p, 0))
  have hL : List.ofFn target =
      List.ofFn (fun q : Fin r => (F.fixIn q, F.groupedOutput.counts q)) ++
        List.ofFn (fun p : Fin f => (F.freeIn p, 0)) := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    by_cases hlt : i < r
    · simp [target, Fin.addCases, hlt, List.getElem_append_left]
    · have hge : r ≤ i := Nat.le_of_not_lt hlt
      have hlen_l :
          (List.ofFn (fun q : Fin r => (F.fixIn q, F.groupedOutput.counts q))).length ≤ i := by
        simpa using hge
      rw [List.getElem_ofFn, List.getElem_append_right hlen_l, List.getElem_ofFn]
      dsimp only [target, Fin.addCases]
      rw [dite_eq_right (fun h : i < r => absurd h hlt)]
      simp
  have hMmap' : M.map Multiset.sum = Finset.univ.val.map target := by
    calc M.map Multiset.sum = F.toBipartition.parts := hMmap
      _ = (Finset.univ : Finset (Fin r)).val.map
            (fun q => (F.fixIn q, F.groupedOutput.counts q)) +
          (Finset.univ : Finset (Fin f)).val.map (fun p => (F.freeIn p, 0)) :=
        FullyLabelledDiagram.toBipartition_parts F
      _ = ((List.ofFn (fun q : Fin r => (F.fixIn q, F.groupedOutput.counts q)) ++
            List.ofFn (fun p : Fin f => (F.freeIn p, 0)) : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)) := by
        rw [finset_univ_val_map_eq_ofFn_ml, finset_univ_val_map_eq_ofFn_ml, Multiset.coe_add]
      _ = (List.ofFn target : Multiset (ℕ × ℕ)) := by rw [← hL]
      _ = Finset.univ.val.map target := (finset_univ_val_map_eq_ofFn_ml target).symm
  obtain ⟨K, hKmem, hKsum⟩ := multiset_map_fin_split Multiset.sum M target hMmap'
  let Kfix : Fin r → Multiset (ℕ × ℕ) := fun q => K (Fin.castAdd f q)
  let Kfree : Fin f → Multiset (ℕ × ℕ) := fun p => K (Fin.natAdd r p)
  have hKfix_sum : ∀ q : Fin r, (Kfix q).sum = (F.fixIn q, F.groupedOutput.counts q) :=
    fun q => (hKsum (Fin.castAdd f q)).trans (by simp [target])
  have hKfree_sum : ∀ p : Fin f, (Kfree p).sum = (F.freeIn p, 0) :=
    fun p => (hKsum (Fin.natAdd r p)).trans (by simp [target])
  have hKfree_snd0 : ∀ p : Fin f, ∀ x ∈ Kfree p, x.2 = 0 := fun p x hx => by
    have hle2 := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem Prod.snd hx)
    rw [multiset_map_snd_sum, hKfree_sum p] at hle2
    exact Nat.eq_zero_of_le_zero hle2
  have hKfree_ne : ∀ p : Fin f, Kfree p ≠ 0 := fun p =>
    hMne (Kfree p) (hKmem ▸ Multiset.mem_map_of_mem K (Finset.mem_val.mpr (Finset.mem_univ _)))
  let KfixOut : Fin r → Multiset (ℕ × ℕ) := fun q => (Kfix q).filter fun x => 0 < x.2
  let KfixIn : Fin r → Multiset (ℕ × ℕ) := fun q => (Kfix q).filter fun x => x.2 = 0
  have hK_parts_sum : (∑ q : Fin r, Kfix q) + (∑ p : Fin f, Kfree p) = π.parts := by
    rw [← Fin.sum_univ_add, ← hMsum, ← hKmem]
    rfl
  have hsum_out : ∑ q : Fin r, KfixOut q =
      Finset.univ.val.map fun i : Fin (outputSpiders π).length => (outputSpiders π)[i.1] := by
    have h2 : π.parts.filter (fun x => 0 < x.2) = outputSpiders π := by
      rw [← coe_outputSpiders_add_inputOnlySpiders π, Multiset.filter_add,
        Multiset.filter_eq_self.mpr (fun x hx => outputSpiders_pos π (Multiset.mem_coe.mp hx)),
        Multiset.filter_eq_nil.mpr (fun x hx => by
          have := inputOnlySpiders_snd_zero π (Multiset.mem_coe.mp hx); omega), add_zero]
    rw [finset_univ_val_map_eq_ofFn_ml, List.ofFn_getElem, ← h2, ← hK_parts_sum,
      Multiset.filter_add, multiset_sum_filter, multiset_sum_filter]
    have hfree0 : (∑ p : Fin f, (Kfree p).filter fun x => 0 < x.2) = 0 :=
      Finset.sum_eq_zero fun p _ => Multiset.filter_eq_nil.mpr fun x hx => by
        have := hKfree_snd0 p x hx; omega
    rw [hfree0, add_zero]
  obtain ⟨α, hα⟩ := exists_partition_fin_univ (fun i => (outputSpiders π)[i.1]) KfixOut hsum_out
  have hα_sum : ∀ q : Fin r,
      (∑ i ∈ Finset.univ.filter fun i => α i = q, (outputSpiders π)[i.1]) = (KfixOut q).sum :=
    fun q => by change ((Finset.univ.filter _).val.map _).sum = _; rw [hα q]
  have hα_snd : ∀ q : Fin r,
      (∑ i ∈ Finset.univ.filter fun i => α i = q, ((outputSpiders π)[i.1]).2) =
        F.groupedOutput.counts q := fun q => by
    have hsum_in0 : ((KfixIn q).map Prod.snd).sum = 0 := Multiset.sum_eq_zero fun y hy => by
      rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact (Multiset.mem_filter.mp hx).2
    have htot := congrArg Prod.snd (hKfix_sum q)
    rw [← multiset_filter_split_pos_zero (Kfix q), Multiset.sum_add, Prod.snd_add,
      ← multiset_map_snd_sum (KfixIn q), hsum_in0, add_zero] at htot
    have hsnd := congrArg Prod.snd (hα_sum q)
    rw [finset_sum_prod_snd] at hsnd
    exact hsnd.trans htot
  let fixInOut_val : Fin r → ℕ := fun q => (KfixOut q).sum.1
  have hα_fst : ∀ q : Fin r,
      (∑ i ∈ Finset.univ.filter fun i => α i = q, ((outputSpiders π)[i.1]).1) =
        fixInOut_val q :=
    fun q => (finset_sum_prod_fst _ _).symm.trans (congrArg Prod.fst (hα_sum q))
  let P : PartiallyLabelledDiagram k l :=
    { groupedOutput := F.groupedOutput, fixInOut := fixInOut_val,
      unlabelledIn := ↑((inputOnlySpiders π).map Prod.fst),
      sum_in := by
        have h1 : (∑ q : Fin r, fixInOut_val q) = ((outputSpiders π).map Prod.fst).sum := by
          simp_rw [← hα_fst]
          rw [Finset.sum_fiberwise Finset.univ α (fun i => ((outputSpiders π)[i.1]).1),
            sum_fin_list]
        rw [h1, Multiset.sum_coe]
        exact sum_outputSpiders_fst_add_inputOnlySpiders_fst π }
  have hP_mem : P ∈ subprocedureI π F.groupedOutput :=
    (mem_subprocedureI_iff π F.groupedOutput P).mpr ⟨rfl, rfl, α, hα_snd, hα_fst⟩
  let inList : List ℕ := P.unlabelledIn.sort (· ≥ ·)
  have hcoe_in : (inList : Multiset ℕ) = ↑((inputOnlySpiders π).map Prod.fst) := by
    dsimp only [inList, P]
    rw [Multiset.sort_eq]
  have hsum_in_m : (∑ q : Fin r, KfixIn q) + (∑ p : Fin f, Kfree p) =
      (inputOnlySpiders π : Multiset (ℕ × ℕ)) := by
    have h2 : π.parts.filter (fun x => x.2 = 0) = inputOnlySpiders π := by
      rw [← coe_outputSpiders_add_inputOnlySpiders π, Multiset.filter_add,
        Multiset.filter_eq_nil.mpr (fun x hx => by
          have := outputSpiders_pos π (Multiset.mem_coe.mp hx); omega),
        Multiset.filter_eq_self.mpr (fun x hx =>
          inputOnlySpiders_snd_zero π (Multiset.mem_coe.mp hx)),
        zero_add]
    rw [← h2, ← hK_parts_sum, Multiset.filter_add, multiset_sum_filter, multiset_sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    symm
    exact Multiset.filter_eq_self.mpr (hKfree_snd0 p)
  let Bin : Fin (r + f) → Multiset ℕ :=
    Fin.addCases (fun q => (KfixIn q).map Prod.fst) (fun p => (Kfree p).map Prod.fst)
  have hBin_sum : ∑ idx : Fin (r + f), Bin idx =
      Finset.univ.val.map fun j : Fin inList.length => inList[j.1] := by
    rw [Fin.sum_univ_add, finset_univ_val_map_eq_ofFn_ml, List.ofFn_getElem, hcoe_in,
      ← Multiset.map_coe, ← hsum_in_m, Multiset.map_add]
    dsimp only [Bin]
    simp only [Fin.addCases_left, Fin.addCases_right, multiset_sum_map]
  obtain ⟨β₀, hβ₀⟩ := exists_partition_fin_univ (fun j => inList[j.1]) Bin hBin_sum
  have hf_le : f ≤ inList.length := by
    have hcard_free : (∑ p : Fin f, (Kfree p).card) ≤ inList.length := by
      have hlen_m : inList.length = (inputOnlySpiders π : Multiset (ℕ × ℕ)).card := by
        simpa using congrArg Multiset.card hcoe_in
      rw [hlen_m, ← hsum_in_m, Multiset.card_add, multiset_sum_card, multiset_sum_card]
      exact Nat.le_add_left _ _
    exact le_trans (by
      calc f = ∑ _ : Fin f, (1 : ℕ) := by simp
        _ ≤ ∑ p : Fin f, (Kfree p).card :=
          Finset.sum_le_sum fun p _ => Multiset.card_pos.mpr (hKfree_ne p)) hcard_free
  let toLabel : Fin (r + f) → Fin r ⊕ Fin inList.length :=
    Fin.addCases Sum.inl (fun p => Sum.inr (Fin.castLE hf_le p))
  let β : Fin inList.length → Fin r ⊕ Fin inList.length := fun j => toLabel (β₀ j)
  have hβ_inj : Function.Injective toLabel := by
    intro a b hab
    dsimp only [toLabel] at hab
    revert a b
    refine Fin.addCases (fun q₁ => Fin.addCases (fun q₂ h => ?_) (fun p₂ h => ?_))
        (fun p₁ => Fin.addCases (fun q₂ h => ?_) (fun p₂ h => ?_))
    · simp only [Fin.addCases_left] at h
      exact congrArg (Fin.castAdd f) (Sum.inl.inj h)
    · simp only [Fin.addCases_left, Fin.addCases_right] at h
      cases h
    · simp only [Fin.addCases_right, Fin.addCases_left] at h
      cases h
    · simp only [Fin.addCases_right] at h
      exact congrArg (Fin.natAdd r) (Fin.castLE_injective hf_le (Sum.inr.inj h))
  have hfix_sum : ∀ q : Fin r,
      (∑ j ∈ Finset.univ.filter fun j : Fin inList.length => β j = Sum.inl q, inList[j.1]) =
        (KfixIn q).sum.1 :=
    fun q => by
      have hfilt : (Finset.univ.filter fun j : Fin inList.length => β j = Sum.inl q) =
          Finset.univ.filter fun j : Fin inList.length => β₀ j = Fin.castAdd f q := by
        ext j
        simp [β, toLabel, ← hβ_inj.eq_iff]
      rw [hfilt]
      change ((Finset.univ.filter fun j : Fin inList.length =>
        β₀ j = Fin.castAdd f q).val.map fun j => inList[j.1]).sum = _
      rw [hβ₀ (Fin.castAdd f q)]
      dsimp only [Bin]
      rw [Fin.addCases_left, multiset_map_fst_sum]
  have hfree_sum : ∀ p : Fin f,
      (∑ j ∈ Finset.univ.filter fun j : Fin inList.length =>
          β j = Sum.inr (Fin.castLE hf_le p), inList[j.1]) = F.freeIn p := fun p => by
      have hfilt : (Finset.univ.filter fun j : Fin inList.length =>
            β j = Sum.inr (Fin.castLE hf_le p)) =
          Finset.univ.filter fun j : Fin inList.length => β₀ j = Fin.natAdd r p := by
        ext j
        simp [β, toLabel, ← hβ_inj.eq_iff]
      rw [hfilt]
      change ((Finset.univ.filter fun j : Fin inList.length =>
        β₀ j = Fin.natAdd r p).val.map fun j => inList[j.1]).sum = _
      rw [hβ₀ (Fin.natAdd r p)]
      dsimp only [Bin]
      rw [Fin.addCases_right, multiset_map_fst_sum, hKfree_sum p]
  let freeScore (c : Fin inList.length) : ℕ :=
    ∑ j ∈ Finset.univ.filter fun j => β j = Sum.inr c, inList[j.1]
  have hfree_zero : ∀ c : Fin inList.length, f ≤ c.1 → freeScore c = 0 := fun c hc =>
    Finset.sum_eq_zero fun j hj => by
      have hmem := (Finset.mem_filter.mp hj).2
      dsimp only [β, toLabel] at hmem
      revert hmem
      refine Fin.addCases (fun q h => ?_) (fun p h => ?_) (β₀ j)
      · simp only [Fin.addCases_left] at h
        cases h
      · simp only [Fin.addCases_right] at h
        have hcval : c.1 = p.1 := congrArg Fin.val (Sum.inr.inj h).symm
        omega
  let LfreeCols := List.ofFn (fun p : Fin f => Fin.castLE hf_le p)
  have hfree_filter : (Finset.univ.filter fun c : Fin inList.length => 0 < freeScore c) =
      LfreeCols.toFinset := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
      List.mem_ofFn, LfreeCols]
    constructor
    · intro hpos
      by_cases hlt : c.1 < f
      · exact ⟨⟨c.1, hlt⟩, Fin.ext rfl⟩
      · have h0 := hfree_zero c (Nat.le_of_not_lt hlt)
        omega
    · rintro ⟨p, rfl⟩
      rw [show freeScore (Fin.castLE hf_le p) = F.freeIn p from hfree_sum p]
      exact F.freeIn_pos p
  have hfree_cols :
      (Finset.univ.filter fun c : Fin inList.length => 0 < freeScore c).sort (scoreGe freeScore) =
        LfreeCols :=
    sort_scoreGe_eq_ofFn_castLE hf_le _ freeScore hfree_filter fun p₁ p₂ hp => by
      dsimp only [freeScore]
      rw [hfree_sum p₂, hfree_sum p₁]
      exact F.freeIn_antitone hp
  have hmerge : mergeInputAssignment P β = F := by
    have hlen_free : (mergeInputAssignment P β).numFree = F.numFree := by
      change ((Finset.univ.filter _).sort (scoreGe freeScore)).length = F.numFree
      rw [hfree_cols]
      simp [LfreeCols, f]
    refine FullyLabelledDiagram.ext_of_eq (mergeInputAssignment_groupedOutput P β)
      (fun q => ?_) hlen_free (fun p => ?_)
    · let q₀ : Fin P.groupedOutput.numColors :=
        Fin.cast (congrArg GroupedOutput.numColors (mergeInputAssignment_groupedOutput P β)) q
      have hcast_q : (mergeInputAssignment P β).fixIn q =
          (mergeInputAssignment P β).fixIn
            (Fin.cast (congrArg GroupedOutput.numColors
              (mergeInputAssignment_groupedOutput P β).symm) q₀) :=
        congrArg (mergeInputAssignment P β).fixIn (Fin.ext rfl)
      rw [hcast_q, mergeInputAssignment_fixIn P β q₀]
      change P.fixInOut q₀ +
        ∑ j ∈ Finset.univ.filter fun j : Fin inList.length => β j = Sum.inl q₀, inList[j.1] =
          F.fixIn q₀
      rw [hfix_sum q₀]
      have htot := congrArg Prod.fst (hKfix_sum q₀)
      rw [← multiset_filter_split_pos_zero (Kfix q₀), Multiset.sum_add, Prod.fst_add] at htot
      exact htot
    · change freeScore ((Finset.univ.filter fun c : Fin inList.length => 0 < freeScore c).sort
          (scoreGe freeScore))[p.1] = F.freeIn (Fin.cast hlen_free p)
      have hget : ((Finset.univ.filter fun c : Fin inList.length => 0 < freeScore c).sort
          (scoreGe freeScore))[p.1] = Fin.castLE hf_le (Fin.cast hlen_free p) :=
        Fin.ext (by simp [hfree_cols, LfreeCols])
      rw [hget]
      exact hfree_sum (Fin.cast hlen_free p)
  exact Finset.mem_biUnion.mpr ⟨P, hP_mem, Finset.mem_image.mpr ⟨β, Finset.mem_univ β, hmerge⟩⟩

/-- **Subprocedures I + II Characterization**: a fully labelled diagram `F` belongs to
`subprocedureIIForGrouped π g` if and only if its grouped output shape is `g` and its underlying
bipartition coarsens `π` (`π ≤ F.toBipartition`). -/
theorem mem_subprocedureIIForGrouped_iff {k l : ℕ} (π : Bipartition k l) (g : GroupedOutput l)
    (F : FullyLabelledDiagram k l) :
    F ∈ subprocedureIIForGrouped π g ↔ F.groupedOutput = g ∧ π ≤ F.toBipartition :=
  ⟨mem_subprocedureIIForGrouped_mp, fun ⟨hg, hle⟩ => mem_subprocedureIIForGrouped_mpr hg hle⟩

end Papers.arxiv_2503_11276
