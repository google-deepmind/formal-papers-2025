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
import Mathlib.Combinatorics.Matroid.IndepAxioms

/-!
# Figure 2 Rank-3 Matroid Witness for `arXiv:2501.15606`

Constructs the rank-3 7-element matroid `qSixMatroid` depicted in Figure 2 (`\label{qsix}`)
and verifies all relative-freedom, freeness, parallel-class, clone-pair, rank-2 flat, and
rank-2 cyclic-flat claims made in the paper for `x₁, x₂, x₃, x₃', x₄, x₅, x₆`.
-/

public section

open Set Function Matroid

namespace Papers.arxiv_2501_15606

section QSixWitness

/-- Boolean independence predicate on `Finset (Fin 7)` for the rank-3 7-element matroid witness,
where `0 = x₁, 1 = x₂, 2 = x₃, 3 = x₃', 4 = x₄, 5 = x₅, 6 = x₆`. -/
def qSixIndep (I : Finset (Fin 7)) : Bool :=
  (I.card ≤ 3) &&
  !(2 ∈ I && 3 ∈ I) &&
  !(0 ∈ I && 1 ∈ I && 2 ∈ I) &&
  !(0 ∈ I && 1 ∈ I && 3 ∈ I) &&
  !(2 ∈ I && 4 ∈ I && 5 ∈ I) &&
  !(3 ∈ I && 4 ∈ I && 5 ∈ I)

private def bitOf (I : Finset (Fin 7)) (i : Fin 7) : ℕ :=
  if i ∈ I then 1 else 0

private lemma bitOf_le_one (I : Finset (Fin 7)) (i : Fin 7) : bitOf I i ≤ 1 := by
  unfold bitOf; split_ifs <;> omega

private lemma card_eq_sum_bitOf (I : Finset (Fin 7)) :
    I.card = bitOf I 0 + bitOf I 1 + bitOf I 2 + bitOf I 3 + bitOf I 4 + bitOf I 5 + bitOf I 6 := by
  have h1 : I.card = ∑ i ∈ (Finset.univ : Finset (Fin 7)), bitOf I i := by
    simp [bitOf]
  rw [h1, Fin.sum_univ_seven]

private lemma qSixIndep_iff_arith (I : Finset (Fin 7)) :
    qSixIndep I = true ↔
      bitOf I 0 + bitOf I 1 + bitOf I 2 + bitOf I 3 + bitOf I 4 + bitOf I 5 + bitOf I 6 ≤ 3 ∧
      bitOf I 2 + bitOf I 3 ≤ 1 ∧
      bitOf I 0 + bitOf I 1 + bitOf I 2 ≤ 2 ∧
      bitOf I 0 + bitOf I 1 + bitOf I 3 ≤ 2 ∧
      bitOf I 2 + bitOf I 4 + bitOf I 5 ≤ 2 ∧
      bitOf I 3 + bitOf I 4 + bitOf I 5 ≤ 2 := by
  unfold qSixIndep
  rw [card_eq_sum_bitOf]
  unfold bitOf
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_true_eq, decide_eq_false_iff_not]
  by_cases h0 : (0 : Fin 7) ∈ I <;> by_cases h1 : (1 : Fin 7) ∈ I <;>
    by_cases h2 : (2 : Fin 7) ∈ I <;> by_cases h3 : (3 : Fin 7) ∈ I <;>
    by_cases h4 : (4 : Fin 7) ∈ I <;> by_cases h5 : (5 : Fin 7) ∈ I <;>
    by_cases h6 : (6 : Fin 7) ∈ I <;>
    simp [h0, h1, h2, h3, h4, h5, h6]

private lemma qSixIndep_subset {I J : Finset (Fin 7)} (hJ : qSixIndep J = true) (hIJ : I ⊆ J) :
    qSixIndep I = true := by
  rw [qSixIndep_iff_arith] at hJ ⊢
  have hb : ∀ i : Fin 7, bitOf I i ≤ bitOf J i := by
    intro i; unfold bitOf; split_ifs with h1 h2
    · exact le_rfl
    · exact False.elim (h2 (hIJ h1))
    · exact zero_le_one
    · exact le_rfl
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3
  have h4 := hb 4; have h5 := hb 5; have h6 := hb 6
  omega

private lemma qSixIndep_aug {I J : Finset (Fin 7)} (hI : qSixIndep I = true)
    (hJ : qSixIndep J = true) (hlt : I.card < J.card) :
    ∃ e ∈ J, e ∉ I ∧ qSixIndep (insert e I) = true := by
  have hJcard : J.card ≤ 3 := by
    unfold qSixIndep at hJ
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hJ
    exact hJ.1.1.1.1.1
  have hIcard : I.card ≤ 2 := by omega
  rcases Nat.eq_zero_or_pos I.card with h0 | hpos
  · obtain rfl := Finset.card_eq_zero.mp h0
    obtain ⟨e, heJ⟩ := Finset.card_pos.mp (by omega : 0 < J.card)
    refine ⟨e, heJ, Finset.notMem_empty e, ?_⟩
    fin_cases e <;> decide
  · rcases Nat.le_or_eq_of_le_succ hIcard with hle1 | h2
    · have h1 : I.card = 1 := by omega
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
      by_contra hno
      push Not at hno
      have hgood : ∀ z : Fin 7, z ≠ x → qSixIndep (insert z {x}) = true → bitOf J z = 0 := by
        intro z hzx hzind
        unfold bitOf
        rw [ite_eq_right]
        intro hzJ
        exact absurd hzind (hno z hzJ (Finset.notMem_singleton.mpr hzx))
      rw [qSixIndep_iff_arith] at hJ
      rw [card_eq_sum_bitOf J] at hlt
      simp only [Finset.card_singleton] at hlt
      have j0 := bitOf_le_one J 0; have j1 := bitOf_le_one J 1; have j2 := bitOf_le_one J 2
      have j3 := bitOf_le_one J 3; have j4 := bitOf_le_one J 4; have j5 := bitOf_le_one J 5
      have j6 := bitOf_le_one J 6
      fin_cases x
      all_goals
        have g0 : (0 : Fin 7) ≠ _ → qSixIndep (insert 0 _) = true → bitOf J 0 = 0 := hgood 0
        have g1 : (1 : Fin 7) ≠ _ → qSixIndep (insert 1 _) = true → bitOf J 1 = 0 := hgood 1
        have g2 : (2 : Fin 7) ≠ _ → qSixIndep (insert 2 _) = true → bitOf J 2 = 0 := hgood 2
        have g3 : (3 : Fin 7) ≠ _ → qSixIndep (insert 3 _) = true → bitOf J 3 = 0 := hgood 3
        have g4 : (4 : Fin 7) ≠ _ → qSixIndep (insert 4 _) = true → bitOf J 4 = 0 := hgood 4
        have g5 : (5 : Fin 7) ≠ _ → qSixIndep (insert 5 _) = true → bitOf J 5 = 0 := hgood 5
        have g6 : (6 : Fin 7) ≠ _ → qSixIndep (insert 6 _) = true → bitOf J 6 = 0 := hgood 6
        try (specialize g0 (by decide) (by decide))
        try (specialize g1 (by decide) (by decide))
        try (specialize g2 (by decide) (by decide))
        try (specialize g3 (by decide) (by decide))
        try (specialize g4 (by decide) (by decide))
        try (specialize g5 (by decide) (by decide))
        try (specialize g6 (by decide) (by decide))
        generalize bitOf J 0 = b0, bitOf J 1 = b1, bitOf J 2 = b2, bitOf J 3 = b3,
          bitOf J 4 = b4, bitOf J 5 = b5, bitOf J 6 = b6 at *
        omega
    · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h2
      by_contra hno
      push Not at hno
      have hgood : ∀ z : Fin 7, z ∉ ({x, y} : Finset (Fin 7)) →
          qSixIndep (insert z {x, y}) = true → bitOf J z = 0 := by
        intro z hzxy hzind
        unfold bitOf
        rw [ite_eq_right]
        intro hzJ
        exact absurd hzind (hno z hzJ hzxy)
      rw [qSixIndep_iff_arith] at hJ
      rw [card_eq_sum_bitOf J] at hlt
      rw [Finset.card_pair hxy] at hlt
      have j0 := bitOf_le_one J 0; have j1 := bitOf_le_one J 1; have j2 := bitOf_le_one J 2
      have j3 := bitOf_le_one J 3; have j4 := bitOf_le_one J 4; have j5 := bitOf_le_one J 5
      have j6 := bitOf_le_one J 6
      fin_cases x <;> fin_cases y
      all_goals
        first
        | exact False.elim (hxy rfl)
        | (exfalso; revert hI; decide)
        | (have g0 : (0 : Fin 7) ∉ _ → qSixIndep (insert 0 _) = true → bitOf J 0 = 0 := hgood 0
           have g1 : (1 : Fin 7) ∉ _ → qSixIndep (insert 1 _) = true → bitOf J 1 = 0 := hgood 1
           have g2 : (2 : Fin 7) ∉ _ → qSixIndep (insert 2 _) = true → bitOf J 2 = 0 := hgood 2
           have g3 : (3 : Fin 7) ∉ _ → qSixIndep (insert 3 _) = true → bitOf J 3 = 0 := hgood 3
           have g4 : (4 : Fin 7) ∉ _ → qSixIndep (insert 4 _) = true → bitOf J 4 = 0 := hgood 4
           have g5 : (5 : Fin 7) ∉ _ → qSixIndep (insert 5 _) = true → bitOf J 5 = 0 := hgood 5
           have g6 : (6 : Fin 7) ∉ _ → qSixIndep (insert 6 _) = true → bitOf J 6 = 0 := hgood 6
           try (specialize g0 (by decide) (by decide))
           try (specialize g1 (by decide) (by decide))
           try (specialize g2 (by decide) (by decide))
           try (specialize g3 (by decide) (by decide))
           try (specialize g4 (by decide) (by decide))
           try (specialize g5 (by decide) (by decide))
           try (specialize g6 (by decide) (by decide))
           generalize bitOf J 0 = b0, bitOf J 1 = b1, bitOf J 2 = b2, bitOf J 3 = b3,
             bitOf J 4 = b4, bitOf J 5 = b5, bitOf J 6 = b6 at *
           omega)

/-- The rank-3 7-element matroid witness `M` on `Fin 7`. -/
def qSixMatroid : Matroid (Fin 7) :=
  (IndepMatroid.ofFinset univ (fun I ↦ qSixIndep I = true)
    (by decide)
    (fun _ _ hJ hIJ ↦ qSixIndep_subset hJ hIJ)
    (fun _ _ hI hJ hlt ↦ qSixIndep_aug hI hJ hlt)
    (fun I _ ↦ by intro x _; exact mem_univ x)).matroid

@[simp] lemma qSixMatroid_E : qSixMatroid.E = univ := by
  unfold qSixMatroid
  rfl

lemma qSixMatroid_indep_finset_iff (I : Finset (Fin 7)) :
    qSixMatroid.Indep (I : Set (Fin 7)) ↔ qSixIndep I = true := by
  unfold qSixMatroid
  rw [IndepMatroid.matroid_Indep]
  exact IndepMatroid.ofFinset_indep univ (fun I ↦ qSixIndep I = true) _ _ _ _ (I := I)

/-- `qSixMatroid` has rank `3`. -/
lemma qSixMatroid_rank : qSixMatroid.rank = 3 := by
  have hB : qSixMatroid.IsBase ({0, 4, 6} : Set (Fin 7)) := by
    rw [isBase_iff_maximal_indep]
    refine ⟨?_, fun J hJ hsub ↦ ?_⟩
    · have h1 : qSixMatroid.Indep (({0, 4, 6} : Finset (Fin 7)) : Set (Fin 7)) :=
        (qSixMatroid_indep_finset_iff {0, 4, 6}).mpr (by decide)
      simpa using h1
    · have hJfin : J.Finite := Set.toFinite J
      have hsub' : ({0, 4, 6} : Finset (Fin 7)) ⊆ hJfin.toFinset := by
        intro x hx
        rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx
        refine hJfin.mem_toFinset.mpr (hsub ?_)
        rcases hx with rfl | rfl | rfl <;> simp
      have hJ' : qSixIndep hJfin.toFinset = true := by
        rw [← qSixMatroid_indep_finset_iff, hJfin.coe_toFinset]
        exact hJ
      have hcard : hJfin.toFinset.card ≤ 3 := by
        unfold qSixIndep at hJ'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hJ'
        exact hJ'.1.1.1.1.1
      have heq : hJfin.toFinset = {0, 4, 6} :=
        (Finset.eq_of_subset_of_card_le hsub' (by simpa using hcard)).symm
      rw [← hJfin.coe_toFinset, heq]
      simp
  rw [← hB.ncard_eq_rank]
  have hset : ({0, 4, 6} : Set (Fin 7)) = (({0, 4, 6} : Finset (Fin 7)) : Set (Fin 7)) := by
    simp
  rw [hset, ncard_coe_finset]
  decide

private lemma qSixMatroid_isClone_of_bool (a b : Fin 7)
    (h : ∀ I : Finset (Fin 7),
      qSixIndep (I.map (Equiv.swap a b).toEmbedding) = qSixIndep I) :
    qSixMatroid.IsClone a b := by
  rw [isClone_def]
  refine ⟨by simp, by simp, ?_⟩
  ext I
  · simp
  · simp only [mapEquiv_indep_iff]
    have hsymm : (Equiv.swap a b).symm = Equiv.swap a b := by ext w; simp
    rw [hsymm]
    have hfin : I.Finite := Set.toFinite I
    rw [← hfin.coe_toFinset]
    have himg : ((Equiv.swap a b) '' (hfin.toFinset : Set (Fin 7))) =
        ((hfin.toFinset.map (Equiv.swap a b).toEmbedding : Finset (Fin 7)) : Set (Fin 7)) := by
      ext x
      simp
    rw [himg, qSixMatroid_indep_finset_iff, qSixMatroid_indep_finset_iff, h]

private lemma qSixMatroid_isFreer_of_arith (f g : Fin 7) (hne : f ≠ g)
    (h : ∀ C : Finset (Fin 7),
      qSixIndep C = false → (∀ x ∈ C, qSixIndep (C.erase x) = true) → f ∈ C →
      g ∈ C ∨ qSixIndep (insert g (C.erase f)) = false) :
    IsFreer qSixMatroid f g := by
  rw [isFreer_def]
  refine ⟨by simp, by simp, hne, fun C hC hfC ↦ ?_⟩
  have hCfin : C.Finite := Set.toFinite C
  let C₀ : Finset (Fin 7) := hCfin.toFinset
  have hCeq : (C₀ : Set (Fin 7)) = C := hCfin.coe_toFinset
  rw [← hCeq] at hC hfC ⊢
  have hnotInd : qSixIndep C₀ = false := by
    cases hb : qSixIndep C₀
    · rfl
    · exact False.elim (hC.not_indep ((qSixMatroid_indep_finset_iff C₀).mpr hb))
  have herase : ∀ x ∈ C₀, qSixIndep (C₀.erase x) = true := by
    intro x hx
    have h1 := hC.sdiff_singleton_indep (Finset.mem_coe.mpr hx)
    rw [← Finset.coe_erase, qSixMatroid_indep_finset_iff] at h1
    exact h1
  rcases h C₀ hnotInd herase (Finset.mem_coe.mp hfC) with hgC | hdep
  · exact qSixMatroid.mem_closure_of_mem' (Finset.mem_coe.mpr hgC) (by simp)
  · have hfC₀ : f ∈ C₀ := Finset.mem_coe.mp hfC
    have hCf_ind : qSixMatroid.Indep ((C₀.erase f : Finset (Fin 7)) : Set (Fin 7)) :=
      (qSixMatroid_indep_finset_iff _).mpr (herase f hfC₀)
    have hfcl : f ∈ qSixMatroid.closure ((C₀.erase f : Finset (Fin 7)) : Set (Fin 7)) := by
      have h1 := hC.mem_closure_sdiff_singleton_of_mem (Finset.mem_coe.mpr hfC₀)
      rwa [← Finset.coe_erase] at h1
    have hcl_eq : qSixMatroid.closure ((C₀.erase f : Finset (Fin 7)) : Set (Fin 7)) =
        qSixMatroid.closure (C₀ : Set (Fin 7)) := by
      apply Subset.antisymm
      · exact qSixMatroid.closure_subset_closure (Finset.coe_subset.mpr (Finset.erase_subset f C₀))
      · rw [closure_subset_closure_iff_subset_closure]
        intro w hw
        rw [Finset.mem_coe] at hw
        by_cases hwf : w = f
        · rwa [hwf]
        · exact qSixMatroid.mem_closure_of_mem'
            (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hwf, hw⟩)) (by simp)
    rw [← hcl_eq]
    by_contra hgnot
    have hgnot' : g ∉ ((C₀.erase f : Finset (Fin 7)) : Set (Fin 7)) := by
      intro hmem
      exact hgnot (qSixMatroid.mem_closure_of_mem' hmem (by simp))
    have hins : qSixMatroid.Indep (insert g ((C₀.erase f : Finset (Fin 7)) : Set (Fin 7))) :=
      hCf_ind.insert_indep_iff.mpr (Or.inl ⟨by simp, hgnot⟩)
    rw [← Finset.coe_insert, qSixMatroid_indep_finset_iff] at hins
    rw [hins] at hdep
    exact Bool.noConfusion hdep

private lemma qSixMatroid_not_isFreer_of_witness (f g : Fin 7) (C : Finset (Fin 7))
    (hdep : qSixIndep C = false)
    (herase : ∀ x ∈ C, qSixIndep (C.erase x) = true)
    (hfC : f ∈ C)
    (hno : ∀ I : Finset (Fin 7), I ⊆ C → qSixIndep I = true →
      g ∉ I ∧ qSixIndep (insert g I) = true) :
    ¬ IsFreer qSixMatroid f g := by
  intro hfr
  rw [isFreer_def] at hfr
  have hC : qSixMatroid.IsCircuit (C : Set (Fin 7)) := by
    rw [isCircuit_iff_dep_forall_sdiff_singleton_indep]
    refine ⟨⟨fun hind ↦ ?_, by simp⟩, fun x hx ↦ ?_⟩
    · rw [qSixMatroid_indep_finset_iff, hdep] at hind
      exact Bool.noConfusion hind
    · rw [← Finset.coe_erase, qSixMatroid_indep_finset_iff]
      exact herase x (Finset.mem_coe.mp hx)
  have hgcl : g ∈ qSixMatroid.closure (C : Set (Fin 7)) :=
    hfr.2.2.2 _ hC (Finset.mem_coe.mpr hfC)
  obtain ⟨I, hI⟩ := qSixMatroid.exists_isBasis (C : Set (Fin 7)) (by simp)
  have hIfin : I.Finite := Set.toFinite I
  let I₀ : Finset (Fin 7) := hIfin.toFinset
  have hIeq : (I₀ : Set (Fin 7)) = I := hIfin.coe_toFinset
  rw [← hIeq] at hI
  have hIC : I₀ ⊆ C := Finset.coe_subset.mp hI.subset
  have hIind : qSixIndep I₀ = true := (qSixMatroid_indep_finset_iff I₀).mp hI.indep
  obtain ⟨hgnot, hinsInd⟩ := hno I₀ hIC hIind
  have hgclI : g ∈ qSixMatroid.closure (I₀ : Set (Fin 7)) := by
    rwa [hI.closure_eq_closure]
  have hins : qSixMatroid.Indep (insert g (I₀ : Set (Fin 7))) := by
    rw [← Finset.coe_insert, qSixMatroid_indep_finset_iff]
    exact hinsInd
  exact (hI.indep.notMem_closure_iff (by simp)).mpr ⟨hins, by simpa using hgnot⟩ hgclI

private lemma qSixMatroid_isClone_of_arith (a b : Fin 7)
    (h : ∀ I : Finset (Fin 7),
      bitOf I 0 + bitOf I 1 + bitOf I 2 + bitOf I 3 + bitOf I 4 + bitOf I 5 + bitOf I 6 ≤ 3 ∧
      bitOf I 2 + bitOf I 3 ≤ 1 ∧
      bitOf I 0 + bitOf I 1 + bitOf I 2 ≤ 2 ∧
      bitOf I 0 + bitOf I 1 + bitOf I 3 ≤ 2 ∧
      bitOf I 2 + bitOf I 4 + bitOf I 5 ≤ 2 ∧
      bitOf I 3 + bitOf I 4 + bitOf I 5 ≤ 2 →
      bitOf I (Equiv.swap a b 0) + bitOf I (Equiv.swap a b 1) +
        bitOf I (Equiv.swap a b 2) + bitOf I (Equiv.swap a b 3) +
        bitOf I (Equiv.swap a b 4) + bitOf I (Equiv.swap a b 5) +
        bitOf I (Equiv.swap a b 6) ≤ 3 ∧
      bitOf I (Equiv.swap a b 2) + bitOf I (Equiv.swap a b 3) ≤ 1 ∧
      bitOf I (Equiv.swap a b 0) + bitOf I (Equiv.swap a b 1) +
        bitOf I (Equiv.swap a b 2) ≤ 2 ∧
      bitOf I (Equiv.swap a b 0) + bitOf I (Equiv.swap a b 1) +
        bitOf I (Equiv.swap a b 3) ≤ 2 ∧
      bitOf I (Equiv.swap a b 2) + bitOf I (Equiv.swap a b 4) +
        bitOf I (Equiv.swap a b 5) ≤ 2 ∧
      bitOf I (Equiv.swap a b 3) + bitOf I (Equiv.swap a b 4) +
        bitOf I (Equiv.swap a b 5) ≤ 2) :
    qSixMatroid.IsClone a b := by
  refine qSixMatroid_isClone_of_bool a b fun I ↦ ?_
  have hb : ∀ j : Fin 7,
      bitOf (I.map (Equiv.swap a b).toEmbedding) j = bitOf I (Equiv.swap a b j) := by
    intro j
    unfold bitOf
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.swap_apply_eq_iff, exists_eq_right]
  rw [Bool.eq_iff_iff, qSixIndep_iff_arith, qSixIndep_iff_arith]
  simp only [hb]
  refine ⟨fun h' ↦ ?_, h I⟩
  have h'' := h (I.map (Equiv.swap a b).toEmbedding)
  simp only [hb, Equiv.swap_apply_self] at h''
  exact h'' h'

private lemma bitOf_insert_eq (e : Fin 7) (C : Finset (Fin 7)) (j : Fin 7) :
    bitOf (insert e C) j = if j = e then 1 else bitOf C j := by
  unfold bitOf
  simp only [Finset.mem_insert]
  split_ifs with h1 h2 h3 <;> simp_all

private lemma bitOf_erase_eq (C : Finset (Fin 7)) (x j : Fin 7) :
    bitOf (C.erase x) j = if j = x then 0 else bitOf C j := by
  unfold bitOf
  simp only [Finset.mem_erase]
  split_ifs with h1 h2 h3 <;> simp_all

/-- In `qSixMatroid`, element `6` (`x₆`) is free: every circuit containing `6` is spanning. -/
theorem qSixMatroid_isFree_six : IsFree qSixMatroid 6 := by
  rw [isFree_def]
  refine ⟨by simp, fun C hC h6C ↦ ?_⟩
  have hCfin : C.Finite := Set.toFinite C
  let C₀ : Finset (Fin 7) := hCfin.toFinset
  have hCeq : (C₀ : Set (Fin 7)) = C := hCfin.coe_toFinset
  have h6C₀ : (6 : Fin 7) ∈ C₀ := by
    rw [← Finset.mem_coe, hCeq]
    exact h6C
  have hdep : qSixIndep C₀ = false := by
    cases hb : qSixIndep C₀
    · rfl
    · exact False.elim (hC.not_indep (by rw [← hCeq, qSixMatroid_indep_finset_iff]; exact hb))
  have hEr : qSixIndep (C₀.erase 6) = true := by
    have h1 := hC.sdiff_singleton_indep h6C
    rw [← hCeq, ← Finset.coe_erase, qSixMatroid_indep_finset_iff] at h1
    exact h1
  have hcard : (C₀.erase 6).card = 3 := by
    have h6bit : bitOf C₀ 6 = 1 := by unfold bitOf; simp [h6C₀]
    rw [Bool.eq_false_iff, ne_eq, qSixIndep_iff_arith] at hdep
    rw [qSixIndep_iff_arith] at hEr
    rw [card_eq_sum_bitOf]
    simp only [bitOf_erase_eq, Fin.reduceEq, ite_true, ite_false] at hEr ⊢
    omega
  have hind : qSixMatroid.Indep ((C₀.erase 6 : Finset (Fin 7)) : Set (Fin 7)) :=
    (qSixMatroid_indep_finset_iff _).mpr hEr
  have hB : qSixMatroid.IsBase ((C₀.erase 6 : Finset (Fin 7)) : Set (Fin 7)) := by
    refine Matroid.Indep.isBase_of_maximal hind fun J hJ hsub ↦ ?_
    have hJfin : J.Finite := Set.toFinite J
    have hsub' : C₀.erase 6 ⊆ hJfin.toFinset := by
      intro x hx
      exact hJfin.mem_toFinset.mpr (hsub (Finset.mem_coe.mpr hx))
    have hJ' : qSixIndep hJfin.toFinset = true := by
      rw [← qSixMatroid_indep_finset_iff, hJfin.coe_toFinset]
      exact hJ
    have hJcard : hJfin.toFinset.card ≤ 3 := by
      unfold qSixIndep at hJ'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hJ'
      exact hJ'.1.1.1.1.1
    have heq : hJfin.toFinset = C₀.erase 6 :=
      (Finset.eq_of_subset_of_card_le hsub' (by omega)).symm
    rw [← hJfin.coe_toFinset, heq]
  refine hB.spanning.superset ?_ (by simp)
  rw [← hCeq]
  exact Finset.coe_subset.mpr (Finset.erase_subset 6 C₀)

/-- In `qSixMatroid`, `{2, 3}` (`{x₃, x₃'}`) is a parallel pair and its parallel class is
exactly `{2, 3}`. -/
theorem qSixMatroid_parallel_two_three :
    qSixMatroid.Parallel 2 3 ∧ qSixMatroid.parallelClass 2 = {2, 3} := by
  have hC23 : qSixMatroid.IsCircuit ({2, 3} : Set (Fin 7)) := by
    rw [isCircuit_iff_dep_forall_sdiff_singleton_indep]
    refine ⟨⟨fun hind ↦ ?_, by simp⟩, fun x hx ↦ ?_⟩
    · have h1 : qSixMatroid.Indep (({2, 3} : Finset (Fin 7)) : Set (Fin 7)) := by simpa using hind
      rw [qSixMatroid_indep_finset_iff] at h1
      revert h1; decide
    · rcases mem_insert_iff.mp hx with rfl | hx3
      · rw [pair_sdiff_left (by decide : (2 : Fin 7) ≠ 3)]
        have h1 : qSixMatroid.Indep (({3} : Finset (Fin 7)) : Set (Fin 7)) :=
          (qSixMatroid_indep_finset_iff {3}).mpr (by decide)
        simpa using h1
      · rw [mem_singleton_iff.mp hx3, pair_sdiff_right (by decide : (2 : Fin 7) ≠ 3)]
        have h1 : qSixMatroid.Indep (({2} : Finset (Fin 7)) : Set (Fin 7)) :=
          (qSixMatroid_indep_finset_iff {2}).mpr (by decide)
        simpa using h1
  have hpar : qSixMatroid.Parallel 2 3 :=
    (parallel_iff_isCircuit_of_ne (by decide)).mpr hC23
  refine ⟨hpar, ?_⟩
  ext x
  rw [mem_parallelClass_iff]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · by_cases hx2 : x = 2
    · subst hx2; exact mem_insert 2 {3}
    · have hCx : qSixMatroid.IsCircuit ({2, x} : Set (Fin 7)) :=
        (parallel_iff_isCircuit_of_ne (Ne.symm hx2)).mp hx
      have hdep : qSixIndep ({2, x} : Finset (Fin 7)) = false := by
        cases hb : qSixIndep ({2, x} : Finset (Fin 7))
        · rfl
        · exfalso
          have h1 : qSixMatroid.Indep (({2, x} : Finset (Fin 7)) : Set (Fin 7)) :=
            (qSixMatroid_indep_finset_iff {2, x}).mpr hb
          exact hCx.not_indep (by simpa using h1)
      fin_cases x
      all_goals
        first
        | exact False.elim (hx2 rfl)
        | (exfalso; revert hdep; decide)
        | exact mem_insert_of_mem 2 rfl
  · rcases mem_insert_iff.mp hx with rfl | hx3
    · exact hpar.isNonloop_left.parallel_refl
    · rw [mem_singleton_iff.mp hx3]
      exact hpar

/-- Relative-freedom and clone verification on `qSixMatroid`: `x₆ = 6` is freer than all other
elements, `x₁ = 0` is freer than `x₃ = 2` and `x₃' = 3`, `{x₃, x₃'}`, `{x₁, x₂}`, `{x₄, x₅}` are
clone pairs, and neither `x₁ = 0` nor `x₅ = 5` is freer than the other. -/
theorem qSixMatroid_freedom_and_clones :
    (∀ i : Fin 7, i ≠ 6 → IsFreer qSixMatroid 6 i) ∧
    IsFreer qSixMatroid 0 2 ∧
    IsFreer qSixMatroid 0 3 ∧
    IsFreer qSixMatroid 2 3 ∧
    IsFreer qSixMatroid 3 2 ∧
    IsFreer qSixMatroid 0 1 ∧
    IsFreer qSixMatroid 1 0 ∧
    qSixMatroid.IsClone 2 3 ∧
    qSixMatroid.IsClone 0 1 ∧
    qSixMatroid.IsClone 4 5 ∧
    ¬ IsFreer qSixMatroid 0 5 ∧
    ¬ IsFreer qSixMatroid 5 0 := by
  have h23 : qSixMatroid.IsClone 2 3 := by
    refine qSixMatroid_isClone_of_arith 2 3 fun I hI ↦ ?_
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 7) ≠ 2) (by decide : (0 : Fin 7) ≠ 3),
      Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 7) ≠ 2) (by decide : (1 : Fin 7) ≠ 3),
      Equiv.swap_apply_of_ne_of_ne (by decide : (4 : Fin 7) ≠ 2) (by decide : (4 : Fin 7) ≠ 3),
      Equiv.swap_apply_of_ne_of_ne (by decide : (5 : Fin 7) ≠ 2) (by decide : (5 : Fin 7) ≠ 3),
      Equiv.swap_apply_of_ne_of_ne (by decide : (6 : Fin 7) ≠ 2) (by decide : (6 : Fin 7) ≠ 3)]
    omega
  have h01 : qSixMatroid.IsClone 0 1 := by
    refine qSixMatroid_isClone_of_arith 0 1 fun I hI ↦ ?_
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 7) ≠ 0) (by decide : (2 : Fin 7) ≠ 1),
      Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 7) ≠ 0) (by decide : (3 : Fin 7) ≠ 1),
      Equiv.swap_apply_of_ne_of_ne (by decide : (4 : Fin 7) ≠ 0) (by decide : (4 : Fin 7) ≠ 1),
      Equiv.swap_apply_of_ne_of_ne (by decide : (5 : Fin 7) ≠ 0) (by decide : (5 : Fin 7) ≠ 1),
      Equiv.swap_apply_of_ne_of_ne (by decide : (6 : Fin 7) ≠ 0) (by decide : (6 : Fin 7) ≠ 1)]
    omega
  have h45 : qSixMatroid.IsClone 4 5 := by
    refine qSixMatroid_isClone_of_arith 4 5 fun I hI ↦ ?_
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 7) ≠ 4) (by decide : (0 : Fin 7) ≠ 5),
      Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 7) ≠ 4) (by decide : (1 : Fin 7) ≠ 5),
      Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 7) ≠ 4) (by decide : (2 : Fin 7) ≠ 5),
      Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 7) ≠ 4) (by decide : (3 : Fin 7) ≠ 5),
      Equiv.swap_apply_of_ne_of_ne (by decide : (6 : Fin 7) ≠ 4) (by decide : (6 : Fin 7) ≠ 5)]
    omega
  have hfr23 := ((isClone_iff_isFreer_and_isFreer.mp h23).2.2).resolve_left (by decide)
  have hfr01 := ((isClone_iff_isFreer_and_isFreer.mp h01).2.2).resolve_left (by decide)
  refine ⟨fun i hi ↦ qSixMatroid_isFree_six.isFreer (by simp) hi.symm, ?_, ?_,
    hfr23.1, hfr23.2, hfr01.1, hfr01.2, h23, h01, h45, ?_, ?_⟩
  · refine qSixMatroid_isFreer_of_arith 0 2 (by decide) fun C hdep herase h0C ↦ ?_
    by_cases h2C : 2 ∈ C
    · exact Or.inl h2C
    · refine Or.inr ?_
      have he0 := herase 0 h0C
      have hb0 : bitOf C 0 = 1 := by unfold bitOf; simp [h0C]
      have hb2 : bitOf C 2 = 0 := by unfold bitOf; simp [h2C]
      rw [Bool.eq_false_iff, ne_eq, qSixIndep_iff_arith] at hdep ⊢
      rw [qSixIndep_iff_arith] at he0
      simp only [bitOf_erase_eq, bitOf_insert_eq, Fin.reduceEq, ite_true, ite_false] at he0 ⊢
      have d0 := bitOf_le_one C 0; have d1 := bitOf_le_one C 1; have d2 := bitOf_le_one C 2
      have d3 := bitOf_le_one C 3; have d4 := bitOf_le_one C 4; have d5 := bitOf_le_one C 5
      have d6 := bitOf_le_one C 6
      omega
  · refine qSixMatroid_isFreer_of_arith 0 3 (by decide) fun C hdep herase h0C ↦ ?_
    by_cases h3C : 3 ∈ C
    · exact Or.inl h3C
    · refine Or.inr ?_
      have he0 := herase 0 h0C
      have hb0 : bitOf C 0 = 1 := by unfold bitOf; simp [h0C]
      have hb3 : bitOf C 3 = 0 := by unfold bitOf; simp [h3C]
      rw [Bool.eq_false_iff, ne_eq, qSixIndep_iff_arith] at hdep ⊢
      rw [qSixIndep_iff_arith] at he0
      simp only [bitOf_erase_eq, bitOf_insert_eq, Fin.reduceEq, ite_true, ite_false] at he0 ⊢
      have d0 := bitOf_le_one C 0; have d1 := bitOf_le_one C 1; have d2 := bitOf_le_one C 2
      have d3 := bitOf_le_one C 3; have d4 := bitOf_le_one C 4; have d5 := bitOf_le_one C 5
      have d6 := bitOf_le_one C 6
      omega
  · refine qSixMatroid_not_isFreer_of_witness 0 5 {0, 1, 2} (by decide) (by decide) (by decide)
      fun I hIsub hI ↦ ?_
    have h3 : 3 ∉ I := fun h ↦ by have := hIsub h; revert this; decide
    have h4 : 4 ∉ I := fun h ↦ by have := hIsub h; revert this; decide
    have h5 : 5 ∉ I := fun h ↦ by have := hIsub h; revert this; decide
    have h6 : 6 ∉ I := fun h ↦ by have := hIsub h; revert this; decide
    refine ⟨h5, ?_⟩
    rw [qSixIndep_iff_arith] at hI ⊢
    simp only [bitOf_insert_eq]
    unfold bitOf at hI ⊢
    simp only [h3, h4, h5, h6, Fin.reduceEq, ite_true, ite_false] at hI ⊢
    omega
  · refine qSixMatroid_not_isFreer_of_witness 5 0 {2, 4, 5} (by decide) (by decide) (by decide)
      fun I hIsub hI ↦ ?_
    have h0 : 0 ∉ I := fun h ↦ by have := hIsub h; revert this; decide
    have h1 : 1 ∉ I := fun h ↦ by have := hIsub h; revert this; decide
    have h3 : 3 ∉ I := fun h ↦ by have := hIsub h; revert this; decide
    have h6 : 6 ∉ I := fun h ↦ by have := hIsub h; revert this; decide
    refine ⟨h0, ?_⟩
    rw [qSixIndep_iff_arith] at hI ⊢
    simp only [bitOf_insert_eq]
    unfold bitOf at hI ⊢
    simp only [h0, h1, h3, h6, Fin.reduceEq, ite_true, ite_false] at hI ⊢
    omega

private lemma qSixMatroid_not_isFreer_witness_012 {f g : Fin 7}
    (hf : f ∈ ({0, 1, 2} : Finset (Fin 7))) (hg : g ∉ ({0, 1, 2, 3} : Finset (Fin 7))) :
    ¬ IsFreer qSixMatroid f g := by
  refine qSixMatroid_not_isFreer_of_witness f g {0, 1, 2} (by decide) (by decide) hf
    fun I hIsub hI ↦ ?_
  have h3 : 3 ∉ I := fun h ↦ by have := hIsub h; revert this; decide
  have h4 : 4 ∉ I := fun h ↦ by have := hIsub h; revert this; decide
  have h5 : 5 ∉ I := fun h ↦ by have := hIsub h; revert this; decide
  have h6 : 6 ∉ I := fun h ↦ by have := hIsub h; revert this; decide
  have hgI : g ∉ I := fun h ↦ hg (by
    have := hIsub h
    fin_cases g <;> revert this <;> decide)
  refine ⟨hgI, ?_⟩
  rw [qSixIndep_iff_arith] at hI ⊢
  simp only [bitOf_insert_eq]
  unfold bitOf at hI ⊢
  simp only [h3, h4, h5, h6] at hI ⊢
  fin_cases g <;> (try exact False.elim (hg (by decide))) <;> (simp; omega)

private lemma qSixMatroid_not_isFreer_witness_23 {f g : Fin 7} (hf : f ∈ ({2, 3} : Finset (Fin 7)))
    (hg : g ∉ ({2, 3} : Finset (Fin 7))) : ¬ IsFreer qSixMatroid f g := by
  refine qSixMatroid_not_isFreer_of_witness f g {2, 3} (by decide) (by decide) hf
    fun I hIsub hI ↦ ?_
  have h0 : 0 ∉ I := fun h ↦ by have := hIsub h; revert this; decide
  have h1 : 1 ∉ I := fun h ↦ by have := hIsub h; revert this; decide
  have h4 : 4 ∉ I := fun h ↦ by have := hIsub h; revert this; decide
  have h5 : 5 ∉ I := fun h ↦ by have := hIsub h; revert this; decide
  have h6 : 6 ∉ I := fun h ↦ by have := hIsub h; revert this; decide
  have hgI : g ∉ I := fun h ↦ hg (by
    have := hIsub h
    fin_cases g <;> revert this <;> decide)
  refine ⟨hgI, ?_⟩
  rw [qSixIndep_iff_arith] at hI ⊢
  simp only [bitOf_insert_eq]
  unfold bitOf at hI ⊢
  simp only [h0, h1, h4, h5, h6] at hI ⊢
  fin_cases g <;> (try exact False.elim (hg (by decide))) <;> (simp; omega)

private lemma qSixMatroid_not_isFreer_witness_245 {f : Fin 7}
    (hf : f ∈ ({2, 4, 5} : Finset (Fin 7))) : ¬ IsFreer qSixMatroid f 6 := by
  refine qSixMatroid_not_isFreer_of_witness f 6 {2, 4, 5} (by decide) (by decide) hf
    fun I hIsub hI ↦ ?_
  have h0 : 0 ∉ I := fun h ↦ by have := hIsub h; revert this; decide
  have h1 : 1 ∉ I := fun h ↦ by have := hIsub h; revert this; decide
  have h3 : 3 ∉ I := fun h ↦ by have := hIsub h; revert this; decide
  have h6 : 6 ∉ I := fun h ↦ by have := hIsub h; revert this; decide
  refine ⟨h6, ?_⟩
  rw [qSixIndep_iff_arith] at hI ⊢
  simp only [bitOf_insert_eq]
  unfold bitOf at hI ⊢
  simp only [h0, h1, h3, h6, Fin.reduceEq, ite_true, ite_false] at hI ⊢
  omega

/-- `{2, 3}`, `{0, 1}`, and `{4, 5}` are the only distinct clone pairs in `qSixMatroid`. -/
theorem qSixMatroid_isClone_iff_pairs {a b : Fin 7} (hab : a ≠ b) :
    qSixMatroid.IsClone a b ↔
      ({a, b} : Set (Fin 7)) = {2, 3} ∨
      ({a, b} : Set (Fin 7)) = {0, 1} ∨
      ({a, b} : Set (Fin 7)) = {4, 5} := by
  have hcl := qSixMatroid_freedom_and_clones.2.2.2.2.2.2.2
  constructor
  · intro h
    obtain ⟨hfr_ab, hfr_ba⟩ := ((isClone_iff_isFreer_and_isFreer.mp h).2.2).resolve_left hab
    fin_cases a <;> fin_cases b <;> dsimp
    all_goals
      first
      | exact False.elim (hab rfl)
      | (left; rfl)
      | (left; exact Set.pair_comm _ _)
      | (right; left; rfl)
      | (right; left; exact Set.pair_comm _ _)
      | (right; right; rfl)
      | (right; right; exact Set.pair_comm _ _)
      | exact False.elim (qSixMatroid_not_isFreer_witness_012 (by decide) (by decide) hfr_ab)
      | exact False.elim (qSixMatroid_not_isFreer_witness_012 (by decide) (by decide) hfr_ba)
      | exact False.elim (qSixMatroid_not_isFreer_witness_23 (by decide) (by decide) hfr_ab)
      | exact False.elim (qSixMatroid_not_isFreer_witness_23 (by decide) (by decide) hfr_ba)
      | exact False.elim (qSixMatroid_not_isFreer_witness_245 (by decide) hfr_ab)
      | exact False.elim (qSixMatroid_not_isFreer_witness_245 (by decide) hfr_ba)
  · rintro (heq | heq | heq)
    · have ha : a = 2 ∨ a = 3 := by
        have := (Set.ext_iff.mp heq a).mp (mem_insert a {b}); simpa using this
      have hb : b = 2 ∨ b = 3 := by
        have := (Set.ext_iff.mp heq b).mp (mem_insert_of_mem a rfl); simpa using this
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact False.elim (hab rfl)
      · exact hcl.1
      · exact hcl.1.symm
      · exact False.elim (hab rfl)
    · have ha : a = 0 ∨ a = 1 := by
        have := (Set.ext_iff.mp heq a).mp (mem_insert a {b}); simpa using this
      have hb : b = 0 ∨ b = 1 := by
        have := (Set.ext_iff.mp heq b).mp (mem_insert_of_mem a rfl); simpa using this
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact False.elim (hab rfl)
      · exact hcl.2.1
      · exact hcl.2.1.symm
      · exact False.elim (hab rfl)
    · have ha : a = 4 ∨ a = 5 := by
        have := (Set.ext_iff.mp heq a).mp (mem_insert a {b}); simpa using this
      have hb : b = 4 ∨ b = 5 := by
        have := (Set.ext_iff.mp heq b).mp (mem_insert_of_mem a rfl); simpa using this
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact False.elim (hab rfl)
      · exact hcl.2.2.1
      · exact hcl.2.2.1.symm
      · exact False.elim (hab rfl)

private lemma qSixMatroid_indep_of_finset (I : Finset (Fin 7)) (h : qSixIndep I = true) :
    qSixMatroid.Indep (I : Set (Fin 7)) :=
  (qSixMatroid_indep_finset_iff I).mpr h

private lemma qSixMatroid_isCircuit_of_finset (C : Finset (Fin 7))
    (hdep : qSixIndep C = false) (herase : ∀ x ∈ C, qSixIndep (C.erase x) = true) :
    qSixMatroid.IsCircuit (C : Set (Fin 7)) := by
  rw [isCircuit_iff_dep_forall_sdiff_singleton_indep]
  refine ⟨⟨fun hind ↦ ?_, by simp⟩, fun x hx ↦ ?_⟩
  · rw [qSixMatroid_indep_finset_iff, hdep] at hind
    exact Bool.noConfusion hind
  · rw [← Finset.coe_erase, qSixMatroid_indep_finset_iff]
    exact herase x (Finset.mem_coe.mp hx)

private lemma qSixMatroid_isFlat_and_rk_two (A B : Finset (Fin 7))
    (hBA : B ⊆ A) (hBind : qSixIndep B = true) (hBcard : B.card = 2)
    (hAcard : ∀ x ∈ A, x ∉ B → qSixIndep (insert x B) = false)
    (hExt : ∀ x : Fin 7, x ∉ A → qSixIndep (insert x B) = true) :
    qSixMatroid.IsFlat (A : Set (Fin 7)) ∧ qSixMatroid.rk (A : Set (Fin 7)) = 2 := by
  have hBind' : qSixMatroid.Indep (B : Set (Fin 7)) := qSixMatroid_indep_of_finset B hBind
  have hAcl : (A : Set (Fin 7)) ⊆ qSixMatroid.closure (B : Set (Fin 7)) := by
    intro x hx
    rw [Finset.mem_coe] at hx
    by_cases hxB : x ∈ B
    · exact qSixMatroid.mem_closure_of_mem' (Finset.mem_coe.mpr hxB) (by simp)
    · have hdep := hAcard x hx hxB
      by_contra hxnot
      have hins : qSixMatroid.Indep (insert x (B : Set (Fin 7))) :=
        hBind'.insert_indep_iff.mpr (Or.inl ⟨by simp, hxnot⟩)
      rw [← Finset.coe_insert, qSixMatroid_indep_finset_iff, hdep] at hins
      exact Bool.noConfusion hins
  have hcl_eq : qSixMatroid.closure (A : Set (Fin 7)) = qSixMatroid.closure (B : Set (Fin 7)) :=
    Subset.antisymm ((qSixMatroid.closure_subset_closure_iff_subset_closure).mpr hAcl)
      (qSixMatroid.closure_subset_closure (Finset.coe_subset.mpr hBA))
  have hflat : qSixMatroid.IsFlat (A : Set (Fin 7)) := by
    rw [isFlat_iff_closure_eq]
    apply Subset.antisymm _ (qSixMatroid.subset_closure (A : Set (Fin 7)) (by simp))
    intro x hx
    by_contra hxA
    have hxB : x ∉ B := fun h ↦ hxA (Finset.mem_coe.mpr (hBA h))
    have hins : qSixMatroid.Indep (insert x (B : Set (Fin 7))) := by
      rw [← Finset.coe_insert, qSixMatroid_indep_finset_iff]
      exact hExt x (Finset.mem_coe.not.mp hxA)
    rw [hcl_eq] at hx
    exact (hBind'.notMem_closure_iff (by simp)).mpr ⟨hins, hxB⟩ hx
  refine ⟨hflat, ?_⟩
  rw [← hflat.closure, hcl_eq, rk_closure_eq, hBind'.rk_eq_ncard, ncard_coe_finset, hBcard]

private lemma eq_of_isFlat_rk_two_of_subset {F : Set (Fin 7)} {A B : Finset (Fin 7)}
    (hF : qSixMatroid.IsFlat F) (hrkF : qSixMatroid.rk F = 2)
    (hBF : (B : Set (Fin 7)) ⊆ F) (hBind : qSixIndep B = true) (hBcard : B.card = 2)
    (hAflat : qSixMatroid.IsFlat (A : Set (Fin 7)))
    (hBA : B ⊆ A)
    (hAcard : ∀ x ∈ A, x ∉ B → qSixIndep (insert x B) = false) :
    F = (A : Set (Fin 7)) := by
  have hBind' : qSixMatroid.Indep (B : Set (Fin 7)) := qSixMatroid_indep_of_finset B hBind
  have hAcl : (A : Set (Fin 7)) ⊆ qSixMatroid.closure (B : Set (Fin 7)) := by
    intro x hx
    rw [Finset.mem_coe] at hx
    by_cases hxB : x ∈ B
    · exact qSixMatroid.mem_closure_of_mem' (Finset.mem_coe.mpr hxB) (by simp)
    · have hdep := hAcard x hx hxB
      by_contra hxnot
      have hins : qSixMatroid.Indep (insert x (B : Set (Fin 7))) :=
        hBind'.insert_indep_iff.mpr (Or.inl ⟨by simp, hxnot⟩)
      rw [← Finset.coe_insert, qSixMatroid_indep_finset_iff, hdep] at hins
      exact Bool.noConfusion hins
  have hAF : (A : Set (Fin 7)) ⊆ F :=
    hAcl.trans ((qSixMatroid.closure_subset_closure hBF).trans_eq hF.closure)
  apply Subset.antisymm _ hAF
  intro x hxF
  by_contra hxA
  have hxB : x ∉ (B : Set (Fin 7)) := fun h ↦ hxA (Finset.coe_subset.mpr hBA h)
  by_cases hxcl : x ∈ qSixMatroid.closure (B : Set (Fin 7))
  · have hBcl : qSixMatroid.closure (B : Set (Fin 7)) ⊆ (A : Set (Fin 7)) :=
      (qSixMatroid.closure_subset_closure (Finset.coe_subset.mpr hBA)).trans_eq hAflat.closure
    exact hxA (hBcl hxcl)
  · have hins : qSixMatroid.Indep (insert x (B : Set (Fin 7))) :=
      hBind'.insert_indep_iff.mpr (Or.inl ⟨by simp, hxcl⟩)
    have hle : qSixMatroid.rk (insert x (B : Set (Fin 7))) ≤ qSixMatroid.rk F :=
      qSixMatroid.rk_mono (insert_subset hxF hBF)
    rw [hins.rk_eq_ncard, ncard_insert_of_notMem hxB (Set.toFinite _),
      ncard_coe_finset, hBcard, hrkF] at hle
    omega

private lemma mem_three_of_isFlat_rk_two_two {F : Set (Fin 7)}
    (hF : qSixMatroid.IsFlat F) (h2F : (2 : Fin 7) ∈ F) : (3 : Fin 7) ∈ F := by
  have hcl : (3 : Fin 7) ∈ qSixMatroid.closure ({2} : Set (Fin 7)) := by
    rw [qSixMatroid_parallel_two_three.1.closure_eq]
    exact qSixMatroid.mem_closure_self 3 (by simp)
  exact ((qSixMatroid.closure_subset_closure (singleton_subset_iff.mpr h2F)).trans_eq hF.closure)
    hcl

private lemma pair_finset_subset {F : Set (Fin 7)} {a b : Fin 7} (ha : a ∈ F) (hb : b ∈ F) :
    (({a, b} : Finset (Fin 7)) : Set (Fin 7)) ⊆ F := by
  intro x hx
  rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> assumption

private lemma qSixMatroid_rk_two_flats_zero :
    {F : Set (Fin 7) | qSixMatroid.IsFlat F ∧ qSixMatroid.rk F = 2 ∧ (0 : Fin 7) ∈ F} =
      {(({0, 1, 2, 3} : Finset (Fin 7)) : Set (Fin 7)),
       (({0, 4} : Finset (Fin 7)) : Set (Fin 7)),
       (({0, 5} : Finset (Fin 7)) : Set (Fin 7)),
       (({0, 6} : Finset (Fin 7)) : Set (Fin 7))} := by
  have f0123 := qSixMatroid_isFlat_and_rk_two {0, 1, 2, 3} {0, 2} (by decide) (by decide)
    (by decide) (fun x hx hxB ↦ by fin_cases x <;> revert hx hxB <;> decide)
    (fun x hx ↦ by fin_cases x <;> revert hx <;> decide)
  have f04 := qSixMatroid_isFlat_and_rk_two {0, 4} {0, 4} (by decide) (by decide)
    (by decide) (fun x hx hxB ↦ by exfalso; exact hxB hx)
    (fun x hx ↦ by fin_cases x <;> revert hx <;> decide)
  have f05 := qSixMatroid_isFlat_and_rk_two {0, 5} {0, 5} (by decide) (by decide)
    (by decide) (fun x hx hxB ↦ by exfalso; exact hxB hx)
    (fun x hx ↦ by fin_cases x <;> revert hx <;> decide)
  have f06 := qSixMatroid_isFlat_and_rk_two {0, 6} {0, 6} (by decide) (by decide)
    (by decide) (fun x hx hxB ↦ by exfalso; exact hxB hx)
    (fun x hx ↦ by fin_cases x <;> revert hx <;> decide)
  ext F
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hF, hrkF, h0F⟩
    by_cases h4F : (4 : Fin 7) ∈ F
    · right; left
      exact eq_of_isFlat_rk_two_of_subset hF hrkF (pair_finset_subset h0F h4F)
        (by decide) (by decide) f04.1 (by decide) (fun x hx hxB ↦ by exfalso; exact hxB hx)
    · by_cases h5F : (5 : Fin 7) ∈ F
      · right; right; left
        exact eq_of_isFlat_rk_two_of_subset hF hrkF (pair_finset_subset h0F h5F)
          (by decide) (by decide) f05.1 (by decide) (fun x hx hxB ↦ by exfalso; exact hxB hx)
      · by_cases h6F : (6 : Fin 7) ∈ F
        · right; right; right
          exact eq_of_isFlat_rk_two_of_subset hF hrkF (pair_finset_subset h0F h6F)
            (by decide) (by decide) f06.1 (by decide) (fun x hx hxB ↦ by exfalso; exact hxB hx)
        · left
          by_cases h2F : (2 : Fin 7) ∈ F
          · exact eq_of_isFlat_rk_two_of_subset hF hrkF (pair_finset_subset h0F h2F)
              (by decide) (by decide) f0123.1 (by decide)
              (fun x hx hxB ↦ by fin_cases x <;> revert hx hxB <;> decide)
          · by_cases h1F : (1 : Fin 7) ∈ F
            · exact eq_of_isFlat_rk_two_of_subset hF hrkF (pair_finset_subset h0F h1F)
                (by decide) (by decide) f0123.1 (by decide)
                (fun x hx hxB ↦ by fin_cases x <;> revert hx hxB <;> decide)
            · by_cases h3F : (3 : Fin 7) ∈ F
              · exact eq_of_isFlat_rk_two_of_subset hF hrkF (pair_finset_subset h0F h3F)
                  (by decide) (by decide) f0123.1 (by decide)
                  (fun x hx hxB ↦ by fin_cases x <;> revert hx hxB <;> decide)
              · exfalso
                have hFsub : F ⊆ ({0} : Set (Fin 7)) := by
                  intro x hx
                  fin_cases x <;> simp_all
                have hle : qSixMatroid.rk F ≤ 1 := by
                  calc qSixMatroid.rk F ≤ qSixMatroid.rk ({0} : Set (Fin 7)) :=
                        qSixMatroid.rk_mono hFsub
                    _ ≤ ({0} : Set (Fin 7)).ncard := qSixMatroid.rk_le_ncard (finite_singleton 0)
                    _ = 1 := ncard_singleton 0
                omega
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨f0123.1, f0123.2, by simp⟩
    · exact ⟨f04.1, f04.2, by simp⟩
    · exact ⟨f05.1, f05.2, by simp⟩
    · exact ⟨f06.1, f06.2, by simp⟩

private lemma qSixMatroid_rk_two_flats_two :
    {F : Set (Fin 7) | qSixMatroid.IsFlat F ∧ qSixMatroid.rk F = 2 ∧ (2 : Fin 7) ∈ F} =
      {(({0, 1, 2, 3} : Finset (Fin 7)) : Set (Fin 7)),
       (({2, 3, 4, 5} : Finset (Fin 7)) : Set (Fin 7)),
       (({2, 3, 6} : Finset (Fin 7)) : Set (Fin 7))} := by
  have f0123 := qSixMatroid_isFlat_and_rk_two {0, 1, 2, 3} {0, 2} (by decide) (by decide)
    (by decide) (fun x hx hxB ↦ by fin_cases x <;> revert hx hxB <;> decide)
    (fun x hx ↦ by fin_cases x <;> revert hx <;> decide)
  have f2345 := qSixMatroid_isFlat_and_rk_two {2, 3, 4, 5} {2, 4} (by decide) (by decide)
    (by decide) (fun x hx hxB ↦ by fin_cases x <;> revert hx hxB <;> decide)
    (fun x hx ↦ by fin_cases x <;> revert hx <;> decide)
  have f236 := qSixMatroid_isFlat_and_rk_two {2, 3, 6} {2, 6} (by decide) (by decide)
    (by decide) (fun x hx hxB ↦ by fin_cases x <;> revert hx hxB <;> decide)
    (fun x hx ↦ by fin_cases x <;> revert hx <;> decide)
  ext F
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hF, hrkF, h2F⟩
    have h3F : (3 : Fin 7) ∈ F := mem_three_of_isFlat_rk_two_two hF h2F
    by_cases h6F : (6 : Fin 7) ∈ F
    · right; right
      exact eq_of_isFlat_rk_two_of_subset hF hrkF (pair_finset_subset h2F h6F)
        (by decide) (by decide) f236.1 (by decide)
        (fun x hx hxB ↦ by fin_cases x <;> revert hx hxB <;> decide)
    · by_cases h0F : (0 : Fin 7) ∈ F
      · left
        exact eq_of_isFlat_rk_two_of_subset hF hrkF (pair_finset_subset h0F h2F)
          (by decide) (by decide) f0123.1 (by decide)
          (fun x hx hxB ↦ by fin_cases x <;> revert hx hxB <;> decide)
      · by_cases h1F : (1 : Fin 7) ∈ F
        · left
          exact eq_of_isFlat_rk_two_of_subset hF hrkF (pair_finset_subset h1F h2F)
            (by decide) (by decide) f0123.1 (by decide)
            (fun x hx hxB ↦ by fin_cases x <;> revert hx hxB <;> decide)
        · by_cases h4F : (4 : Fin 7) ∈ F
          · right; left
            exact eq_of_isFlat_rk_two_of_subset hF hrkF (pair_finset_subset h2F h4F)
              (by decide) (by decide) f2345.1 (by decide)
              (fun x hx hxB ↦ by fin_cases x <;> revert hx hxB <;> decide)
          · by_cases h5F : (5 : Fin 7) ∈ F
            · right; left
              exact eq_of_isFlat_rk_two_of_subset hF hrkF (pair_finset_subset h2F h5F)
                (by decide) (by decide) f2345.1 (by decide)
                (fun x hx hxB ↦ by fin_cases x <;> revert hx hxB <;> decide)
            · exfalso
              have hFsub : F ⊆ ({2, 3} : Set (Fin 7)) := by
                intro x hx
                fin_cases x <;> simp_all
              have hle : qSixMatroid.rk F ≤ 1 := by
                have hrk23 : qSixMatroid.rk ({2, 3} : Set (Fin 7)) = 1 :=
                  (parallel_iff_rk.mp qSixMatroid_parallel_two_three.1).2.2
                exact (qSixMatroid.rk_mono hFsub).trans_eq hrk23
              omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨f0123.1, f0123.2, by simp⟩
    · exact ⟨f2345.1, f2345.2, by simp⟩
    · exact ⟨f236.1, f236.2, by simp⟩

/-- In `qSixMatroid`, `W₂(x₁; M) = 4` and `W₂(x₃; M) = 3` (`x₁ = 0`, `x₃ = 2`). -/
theorem qSixMatroid_numRankFlatsContaining_two :
    numRankFlatsContaining qSixMatroid 2 0 = 4 ∧
    numRankFlatsContaining qSixMatroid 2 2 = 3 := by
  rw [numRankFlatsContaining_def, numRankFlatsContaining_def,
    qSixMatroid_rk_two_flats_zero, qSixMatroid_rk_two_flats_two]
  have hne0123_04 : (({0, 1, 2, 3} : Finset (Fin 7)) : Set (Fin 7)) ≠ ({0, 4} : Finset (Fin 7)) :=
    fun h ↦ by
      have : (1 : Fin 7) ∈ (({0, 4} : Finset (Fin 7)) : Set (Fin 7)) :=
        h ▸ Finset.mem_coe.mpr (by decide)
      revert this; decide
  have hne0123_05 : (({0, 1, 2, 3} : Finset (Fin 7)) : Set (Fin 7)) ≠ ({0, 5} : Finset (Fin 7)) :=
    fun h ↦ by
      have : (1 : Fin 7) ∈ (({0, 5} : Finset (Fin 7)) : Set (Fin 7)) :=
        h ▸ Finset.mem_coe.mpr (by decide)
      revert this; decide
  have hne0123_06 : (({0, 1, 2, 3} : Finset (Fin 7)) : Set (Fin 7)) ≠ ({0, 6} : Finset (Fin 7)) :=
    fun h ↦ by
      have : (1 : Fin 7) ∈ (({0, 6} : Finset (Fin 7)) : Set (Fin 7)) :=
        h ▸ Finset.mem_coe.mpr (by decide)
      revert this; decide
  have hne04_05 : (({0, 4} : Finset (Fin 7)) : Set (Fin 7)) ≠ ({0, 5} : Finset (Fin 7)) :=
    fun h ↦ by
      have : (4 : Fin 7) ∈ (({0, 5} : Finset (Fin 7)) : Set (Fin 7)) :=
        h ▸ Finset.mem_coe.mpr (by decide)
      revert this; decide
  have hne04_06 : (({0, 4} : Finset (Fin 7)) : Set (Fin 7)) ≠ ({0, 6} : Finset (Fin 7)) :=
    fun h ↦ by
      have : (4 : Fin 7) ∈ (({0, 6} : Finset (Fin 7)) : Set (Fin 7)) :=
        h ▸ Finset.mem_coe.mpr (by decide)
      revert this; decide
  have hne05_06 : (({0, 5} : Finset (Fin 7)) : Set (Fin 7)) ≠ ({0, 6} : Finset (Fin 7)) :=
    fun h ↦ by
      have : (5 : Fin 7) ∈ (({0, 6} : Finset (Fin 7)) : Set (Fin 7)) :=
        h ▸ Finset.mem_coe.mpr (by decide)
      revert this; decide
  have hne2_1 : (({0, 1, 2, 3} : Finset (Fin 7)) : Set (Fin 7)) ≠
      ({2, 3, 4, 5} : Finset (Fin 7)) := fun h ↦ by
    have : (0 : Fin 7) ∈ (({2, 3, 4, 5} : Finset (Fin 7)) : Set (Fin 7)) :=
      h ▸ Finset.mem_coe.mpr (by decide)
    revert this; decide
  have hne2_2 : (({0, 1, 2, 3} : Finset (Fin 7)) : Set (Fin 7)) ≠
      ({2, 3, 6} : Finset (Fin 7)) := fun h ↦ by
    have : (0 : Fin 7) ∈ (({2, 3, 6} : Finset (Fin 7)) : Set (Fin 7)) :=
      h ▸ Finset.mem_coe.mpr (by decide)
    revert this; decide
  have hne2_3 : (({2, 3, 4, 5} : Finset (Fin 7)) : Set (Fin 7)) ≠
      ({2, 3, 6} : Finset (Fin 7)) := fun h ↦ by
    have : (4 : Fin 7) ∈ (({2, 3, 6} : Finset (Fin 7)) : Set (Fin 7)) :=
      h ▸ Finset.mem_coe.mpr (by decide)
    revert this; decide
  refine ⟨?_, ?_⟩
  · rw [ncard_insert_of_notMem (by
        simp only [mem_insert_iff, mem_singleton_iff, not_or]
        exact ⟨hne0123_04, hne0123_05, hne0123_06⟩) (Set.toFinite _),
      ncard_insert_of_notMem (by
        simp only [mem_insert_iff, mem_singleton_iff, not_or]
        exact ⟨hne04_05, hne04_06⟩) (Set.toFinite _),
      ncard_insert_of_notMem (by
        simp only [mem_singleton_iff]
        exact hne05_06) (Set.toFinite _),
      ncard_singleton]
  · rw [ncard_insert_of_notMem (by
        simp only [mem_insert_iff, mem_singleton_iff, not_or]
        exact ⟨hne2_1, hne2_2⟩) (Set.toFinite _),
      ncard_insert_of_notMem (by
        simp only [mem_singleton_iff]
        exact hne2_3) (Set.toFinite _),
      ncard_singleton]

/-- In `qSixMatroid`, there are `2` rank-2 cyclic flats containing `x₃ = 2` and `1` rank-2
cyclic flat containing `x₁ = 0`. -/
theorem qSixMatroid_rankTwo_cyclicFlats_counts :
    {Z : Set (Fin 7) | qSixMatroid.IsCyclicFlat Z ∧ qSixMatroid.rk Z = 2 ∧ (2 : Fin 7) ∈ Z}.ncard =
      2 ∧
    {Z : Set (Fin 7) | qSixMatroid.IsCyclicFlat Z ∧ qSixMatroid.rk Z = 2 ∧ (0 : Fin 7) ∈ Z}.ncard =
      1 := by
  have hC012 : qSixMatroid.IsCircuit (({0, 1, 2} : Finset (Fin 7)) : Set (Fin 7)) :=
    qSixMatroid_isCircuit_of_finset {0, 1, 2} (by decide) (by decide)
  have hC013 : qSixMatroid.IsCircuit (({0, 1, 3} : Finset (Fin 7)) : Set (Fin 7)) :=
    qSixMatroid_isCircuit_of_finset {0, 1, 3} (by decide) (by decide)
  have hC245 : qSixMatroid.IsCircuit (({2, 4, 5} : Finset (Fin 7)) : Set (Fin 7)) :=
    qSixMatroid_isCircuit_of_finset {2, 4, 5} (by decide) (by decide)
  have hC345 : qSixMatroid.IsCircuit (({3, 4, 5} : Finset (Fin 7)) : Set (Fin 7)) :=
    qSixMatroid_isCircuit_of_finset {3, 4, 5} (by decide) (by decide)
  have hcyc0123 : qSixMatroid.IsCyclic (({0, 1, 2, 3} : Finset (Fin 7)) : Set (Fin 7)) := by
    have hs : ({0, 1, 2, 3} : Finset (Fin 7)) = {0, 1, 2} ∪ {0, 1, 3} := by decide
    rw [hs, Finset.coe_union]
    exact hC012.isCyclic.union hC013.isCyclic
  have hcyc2345 : qSixMatroid.IsCyclic (({2, 3, 4, 5} : Finset (Fin 7)) : Set (Fin 7)) := by
    have hs : ({2, 3, 4, 5} : Finset (Fin 7)) = {2, 4, 5} ∪ {3, 4, 5} := by decide
    rw [hs, Finset.coe_union]
    exact hC245.isCyclic.union hC345.isCyclic
  have hnotCyc_indep : ∀ A : Finset (Fin 7), qSixIndep A = true →
      (A : Set (Fin 7)).Nonempty → ¬ qSixMatroid.IsCyclic (A : Set (Fin 7)) := by
    intro A hA ⟨e, heA⟩ hcyc
    have hec : e ∈ qSixMatroid.cyclicCore (A : Set (Fin 7)) := by
      rw [hcyc.cyclicCore_eq]
      exact heA
    obtain ⟨C, hC, hCA, _⟩ := mem_cyclicCore_iff.mp hec
    exact hC.not_indep ((qSixMatroid_indep_of_finset A hA).subset hCA)
  have hnotCyc_236 : ¬ qSixMatroid.IsCyclic (({2, 3, 6} : Finset (Fin 7)) : Set (Fin 7)) := by
    intro hcyc
    have hec : (6 : Fin 7) ∈ qSixMatroid.cyclicCore (({2, 3, 6} : Finset (Fin 7)) : Set (Fin 7)) :=
      by rw [hcyc.cyclicCore_eq]; simp
    obtain ⟨C, hC, hCA, h6C⟩ := mem_cyclicCore_iff.mp hec
    have hsp := ((isFree_def _ _).mp qSixMatroid_isFree_six).2 C hC h6C
    have f236 := qSixMatroid_isFlat_and_rk_two {2, 3, 6} {2, 6} (by decide) (by decide)
      (by decide) (fun x hx hxB ↦ by fin_cases x <;> revert hx hxB <;> decide)
      (fun x hx ↦ by fin_cases x <;> revert hx <;> decide)
    have hle : qSixMatroid.rank ≤ qSixMatroid.rk (({2, 3, 6} : Finset (Fin 7)) : Set (Fin 7)) := by
      calc qSixMatroid.rank = qSixMatroid.rk C := by
            rw [← rk_ground, ← hsp.closure_eq, rk_closure_eq]
        _ ≤ qSixMatroid.rk (({2, 3, 6} : Finset (Fin 7)) : Set (Fin 7)) :=
            qSixMatroid.rk_mono hCA
    rw [qSixMatroid_rank, f236.2] at hle
    omega
  have hset2 :
      {Z : Set (Fin 7) | qSixMatroid.IsCyclicFlat Z ∧ qSixMatroid.rk Z = 2 ∧ (2 : Fin 7) ∈ Z} =
        {(({0, 1, 2, 3} : Finset (Fin 7)) : Set (Fin 7)),
         (({2, 3, 4, 5} : Finset (Fin 7)) : Set (Fin 7))} := by
    ext Z
    constructor
    · rintro ⟨hZ, hrkZ, h2Z⟩
      have hmem : Z ∈ {F : Set (Fin 7) | qSixMatroid.IsFlat F ∧ qSixMatroid.rk F = 2 ∧
          (2 : Fin 7) ∈ F} := ⟨hZ.isFlat, hrkZ, h2Z⟩
      rw [qSixMatroid_rk_two_flats_two] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ rfl
      · exact False.elim (hnotCyc_236 hZ.isCyclic)
    · rintro (rfl | rfl)
      · have hfl : qSixMatroid.IsFlat (({0, 1, 2, 3} : Finset (Fin 7)) : Set (Fin 7)) ∧
            qSixMatroid.rk (({0, 1, 2, 3} : Finset (Fin 7)) : Set (Fin 7)) = 2 :=
          qSixMatroid_isFlat_and_rk_two {0, 1, 2, 3} {0, 2} (by decide) (by decide)
            (by decide) (fun x hx hxB ↦ by fin_cases x <;> revert hx hxB <;> decide)
            (fun x hx ↦ by fin_cases x <;> revert hx <;> decide)
        exact ⟨⟨hfl.1, hcyc0123⟩, hfl.2, by simp⟩
      · have hfl : qSixMatroid.IsFlat (({2, 3, 4, 5} : Finset (Fin 7)) : Set (Fin 7)) ∧
            qSixMatroid.rk (({2, 3, 4, 5} : Finset (Fin 7)) : Set (Fin 7)) = 2 :=
          qSixMatroid_isFlat_and_rk_two {2, 3, 4, 5} {2, 4} (by decide) (by decide)
            (by decide) (fun x hx hxB ↦ by fin_cases x <;> revert hx hxB <;> decide)
            (fun x hx ↦ by fin_cases x <;> revert hx <;> decide)
        exact ⟨⟨hfl.1, hcyc2345⟩, hfl.2, by simp⟩
  have hset0 :
      {Z : Set (Fin 7) | qSixMatroid.IsCyclicFlat Z ∧ qSixMatroid.rk Z = 2 ∧ (0 : Fin 7) ∈ Z} =
        {(({0, 1, 2, 3} : Finset (Fin 7)) : Set (Fin 7))} := by
    ext Z
    constructor
    · rintro ⟨hZ, hrkZ, h0Z⟩
      have hmem : Z ∈ {F : Set (Fin 7) | qSixMatroid.IsFlat F ∧ qSixMatroid.rk F = 2 ∧
          (0 : Fin 7) ∈ F} := ⟨hZ.isFlat, hrkZ, h0Z⟩
      rw [qSixMatroid_rk_two_flats_zero] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · rfl
      · exact False.elim (hnotCyc_indep {0, 4} (by decide) ⟨0, by simp⟩ hZ.isCyclic)
      · exact False.elim (hnotCyc_indep {0, 5} (by decide) ⟨0, by simp⟩ hZ.isCyclic)
      · exact False.elim (hnotCyc_indep {0, 6} (by decide) ⟨0, by simp⟩ hZ.isCyclic)
    · rintro rfl
      have hfl : qSixMatroid.IsFlat (({0, 1, 2, 3} : Finset (Fin 7)) : Set (Fin 7)) ∧
            qSixMatroid.rk (({0, 1, 2, 3} : Finset (Fin 7)) : Set (Fin 7)) = 2 :=
        qSixMatroid_isFlat_and_rk_two {0, 1, 2, 3} {0, 2} (by decide) (by decide)
          (by decide) (fun x hx hxB ↦ by fin_cases x <;> revert hx hxB <;> decide)
          (fun x hx ↦ by fin_cases x <;> revert hx <;> decide)
      exact ⟨⟨hfl.1, hcyc0123⟩, hfl.2, by simp⟩
  have hne : (({0, 1, 2, 3} : Finset (Fin 7)) : Set (Fin 7)) ≠
      ({2, 3, 4, 5} : Finset (Fin 7)) := fun h ↦ by
    have : (0 : Fin 7) ∈ (({2, 3, 4, 5} : Finset (Fin 7)) : Set (Fin 7)) :=
      h ▸ Finset.mem_coe.mpr (by decide)
    revert this; decide
  rw [hset2, hset0, ncard_pair hne, ncard_singleton]
  exact ⟨rfl, rfl⟩

end QSixWitness

end Papers.arxiv_2501_15606
