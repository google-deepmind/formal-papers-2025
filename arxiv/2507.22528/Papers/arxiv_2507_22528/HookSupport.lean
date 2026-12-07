module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dang Tuan Hiep, Khai-Hoan Nguyen-Dang,
   "Supersymmetric Schur polynomials have saturated Newton polytopes", arXiv:2507.22528v2,
   https://arxiv.org/abs/2507.22528. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_22528.Defs

import PaperLib.Combinatorics.Young.DominanceKostka
import PaperLib.Combinatorics.Young.HookSum
import PaperLib.Combinatorics.Young.RowLens
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Combinatorics.Young.Corner
import TauCeti.Combinatorics.Young.Diagram
import TauCeti.Combinatorics.Young.OfRowLens
import TauCeti.Combinatorics.Young.VerticalStrip

/-!
# Hook-Content Characterization and Support of Supersymmetric Schur Polynomials

This module establishes the forward tableau inequalities, the complete hook-content
characterization of `(k, ℓ)`-semistandard Young tableaux, and the exponent support description
for supersymmetric and ordinary Schur polynomials:

* `SuperYoungTableau.satisfiesJointHookInequalities` and
  `SuperYoungTableau.satisfiesHookInequalities`: every `(k, ℓ)`-semistandard Young tableau
  satisfies all joint subset hook inequalities (and hence the initial-segment hook inequalities).
* `exists_superYoungTableau_iff_satisfiesJointHookInequalities`: a content pair `(a, b)` is
  realized by a `(k, ℓ)`-semistandard Young tableau of hook shape `lam` if and only if `(a, b)`
  satisfies `SatisfiesJointHookInequalities k ℓ lam a b`. The converse reduces to antitone
  contents via `superSchurPoly` symmetry and proceeds by induction on `ℓ` via submodular corner
  peeling and `TauCeti.diagramKostkaNumber_pos_of_dominates` in the base case `ℓ = 0`.
* `mem_support_superSchurPoly_iff_satisfiesJointHookInequalities`, `support_superSchurPoly_eq`,
  and `exponentSupport_superSchurPoly_eq`: support characterization of `superSchurPoly k ℓ R lam`.
* `mem_support_diagramSchurPoly_iff_forall_subset` and
  `mem_support_diagramSchurPoly_iff_of_antitone`: Rado's support characterization for
  `TauCeti.diagramSchurPoly` (general subset form and antitone initial-segment form).

All declarations live in `namespace Papers.arxiv_2507_22528` and use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2507_22528

/-! ### Symmetry transport and subset-to-prefix permutations -/

private lemma rename_superSchurPoly (k ℓ : ℕ) (R : Type*) [CommSemiring R] (lam : YoungDiagram)
    (π : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin ℓ)) :
    MvPolynomial.rename (Equiv.sumCongr π τ) (superSchurPoly k ℓ R lam) =
      superSchurPoly k ℓ R lam := by
  have hcomp :
      (Equiv.sumCongr π τ : Fin k ⊕ Fin ℓ → Fin k ⊕ Fin ℓ) =
        (Equiv.sumCongr (Equiv.refl (Fin k)) τ) ∘
          (Equiv.sumCongr π (Equiv.refl (Fin ℓ))) := by
    ext x
    cases x <;> rfl
  rw [hcomp, ← MvPolynomial.rename_rename, isSymmetric_superSchurPoly_left,
    isSymmetric_superSchurPoly_right]

private lemma exists_superYoungTableau_comp_perm {k ℓ : ℕ} {lam : YoungDiagram}
    (T : SuperYoungTableau k ℓ lam) (π : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin ℓ)) :
    ∃ T' : SuperYoungTableau k ℓ lam,
      (∀ i, tCount T' i = tCount T (π i)) ∧ (∀ j, uCount T' j = uCount T (τ j)) := by
  let e : Fin k ⊕ Fin ℓ ≃ Fin k ⊕ Fin ℓ := Equiv.sumCongr π.symm τ.symm
  let u : Fin k ⊕ Fin ℓ →₀ ℕ := superWeight T
  have hu : u ∈ (superSchurPoly k ℓ ℕ lam).support :=
    mem_support_superSchurPoly_iff.mpr ⟨T, rfl⟩
  have hcoeff : (superSchurPoly k ℓ ℕ lam).coeff u ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hu
  have hcoeff' : (superSchurPoly k ℓ ℕ lam).coeff (Finsupp.mapDomain e u) ≠ 0 := by
    rw [← rename_superSchurPoly k ℓ ℕ lam π.symm τ.symm]
    rw [MvPolynomial.coeff_rename_mapDomain e e.injective]
    exact hcoeff
  have hu' : Finsupp.mapDomain e u ∈ (superSchurPoly k ℓ ℕ lam).support :=
    MvPolynomial.mem_support_iff.mpr hcoeff'
  obtain ⟨T', hT'⟩ := mem_support_superSchurPoly_iff.mp hu'
  refine ⟨T', ?_, ?_⟩
  · intro i
    have h := congrArg (fun f : Fin k ⊕ Fin ℓ →₀ ℕ ↦ f (Sum.inl i)) hT'
    rw [superWeight_inl, Finsupp.mapDomain_equiv_apply] at h
    simpa [u, e] using h
  · intro j
    have h := congrArg (fun f : Fin k ⊕ Fin ℓ →₀ ℕ ↦ f (Sum.inr j)) hT'
    rw [superWeight_inr, Finsupp.mapDomain_equiv_apply] at h
    simpa [u, e] using h

private lemma exists_perm_mem_iff_lt_card {n : ℕ} (I : Finset (Fin n)) :
    ∃ π : Equiv.Perm (Fin n), ∀ i : Fin n, π i ∈ I ↔ (i : ℕ) < I.card := by
  let P : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < I.card
  have hI_le : I.card ≤ n := by simpa using I.card_le_univ
  let eP : {i : Fin n // i ∈ P} ≃ Fin I.card :=
    { toFun := fun i ↦ ⟨i.1.1, (Finset.mem_filter.mp i.2).2⟩
      invFun := fun j ↦
        ⟨⟨j.1, lt_of_lt_of_le j.2 hI_le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩
      left_inv := fun ⟨⟨i, hi⟩, h⟩ ↦ rfl
      right_inv := fun ⟨j, hj⟩ ↦ rfl }
  have hP_card : P.card = I.card := by
    simpa [Fintype.card_coe] using Fintype.card_congr eP
  have h1 : Fintype.card {i : Fin n // i ∈ P} = Fintype.card {i : Fin n // i ∈ I} := by
    simpa [Fintype.card_coe] using hP_card
  have h2 : Fintype.card {i : Fin n // i ∉ P} = Fintype.card {i : Fin n // i ∉ I} := by
    have hP_c := Fintype.card_subtype_compl (· ∈ P)
    have hI_c := Fintype.card_subtype_compl (· ∈ I)
    omega
  let e1 : {i : Fin n // i ∈ P} ≃ {i : Fin n // i ∈ I} := Fintype.equivOfCardEq h1
  let e2 : {i : Fin n // i ∉ P} ≃ {i : Fin n // i ∉ I} := Fintype.equivOfCardEq h2
  let π : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ P)).symm.trans
      ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ I)))
  refine ⟨π, fun i ↦ ?_⟩
  by_cases hi : i ∈ P
  · have hi_lt : (i : ℕ) < I.card := (Finset.mem_filter.mp hi).2
    have hπ : π i = (e1 ⟨i, hi⟩ : Fin n) := by
      dsimp only [π, Equiv.trans_apply]
      rw [Equiv.sumCompl_symm_apply_of_pos hi, Equiv.sumCongr_apply, Sum.map_inl,
        Equiv.sumCompl_apply_inl]
    rw [hπ]
    exact iff_of_true (e1 ⟨i, hi⟩).2 hi_lt
  · have hi_not_lt : ¬ (i : ℕ) < I.card := by
      intro hlt
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    have hπ : π i = (e2 ⟨i, hi⟩ : Fin n) := by
      dsimp only [π, Equiv.trans_apply]
      rw [Equiv.sumCompl_symm_apply_of_neg hi, Equiv.sumCongr_apply, Sum.map_inr,
        Equiv.sumCompl_apply_inr]
    rw [hπ]
    exact iff_of_false (e2 ⟨i, hi⟩).2 hi_not_lt

private lemma sum_le_sum_filter_lt_of_antitone {n : ℕ} {f : Fin n → ℕ} (hf : Antitone f)
    (I : Finset (Fin n)) :
    ∑ i ∈ I, f i ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < I.card), f i := by
  let e : Fin I.card ↪o Fin n := I.orderEmbOfFin rfl
  have hI_le : I.card ≤ n := by simpa using I.card_le_univ
  have he_le : ∀ m (hm : m < I.card), m ≤ (e ⟨m, hm⟩ : ℕ) := by
    intro m
    induction m with
    | zero => intro hm; exact Nat.zero_le _
    | succ m ih =>
      intro hm
      have hm' : m < I.card := Nat.lt_of_succ_lt hm
      have hlt : e ⟨m, hm'⟩ < e ⟨m + 1, hm⟩ :=
        e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
      have hih := ih hm'
      omega
  have hsum1 : ∑ i ∈ I, f i = ∑ t : Fin I.card, f (e t) := by
    symm
    refine Finset.sum_bij (fun t _ ↦ e t) ?_ ?_ ?_ ?_
    · intro t _; exact Finset.orderEmbOfFin_mem I rfl t
    · intro t₁ _ t₂ _ h; exact e.injective h
    · intro i hi
      have hi_mem : i ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]
        exact hi
      obtain ⟨t, rfl⟩ := hi_mem
      exact ⟨t, Finset.mem_univ t, rfl⟩
    · intro t _; rfl
  have hsum2 :
      ∑ t : Fin I.card, f ⟨t.1, lt_of_lt_of_le t.2 hI_le⟩ =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < I.card), f i := by
    refine Finset.sum_bij (fun t _ ↦ ⟨t.1, lt_of_lt_of_le t.2 hI_le⟩) ?_ ?_ ?_ ?_
    · intro t _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩
    · intro t₁ _ t₂ _ h; ext; simpa using congrArg Fin.val h
    · intro i hi
      have hilt : (i : ℕ) < I.card := (Finset.mem_filter.mp hi).2
      refine ⟨⟨i.1, hilt⟩, Finset.mem_univ _, ?_⟩
      ext; rfl
    · intro t _; rfl
  rw [hsum1, ← hsum2]
  refine Finset.sum_le_sum fun t _ ↦ hf ?_
  exact he_le t.1 t.2

/-! ### Forward Tableau Inequalities -/

private lemma sum_tCount_filter_lt_add_sum_uCount_filter_lt_le_hookCap {k ℓ : ℕ}
    {lam : YoungDiagram} (T : SuperYoungTableau k ℓ lam) (r s : ℕ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) < r), tCount T i +
      ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ (j : ℕ) < s), uCount T j ≤
      hookCap lam r s := by
  let I : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ (i : ℕ) < r
  let J : Finset (Fin ℓ) := Finset.univ.filter fun j : Fin ℓ ↦ (j : ℕ) < s
  let fT : Fin k → Finset (ℕ × ℕ) := fun i ↦ lam.cells.filter fun c ↦ T c.1 c.2 = i.1
  let fU : Fin ℓ → Finset (ℕ × ℕ) := fun j ↦ lam.cells.filter fun c ↦ T c.1 c.2 = k + j.1
  let ST : Finset (ℕ × ℕ) := lam.cells.filter fun c ↦ T c.1 c.2 < k ∧ T c.1 c.2 < r
  let SU : Finset (ℕ × ℕ) := lam.cells.filter fun c ↦ k ≤ T c.1 c.2 ∧ T c.1 c.2 < k + s
  have hST : ∑ i ∈ I, tCount T i = ST.card := by
    have hdisj : (I : Set (Fin k)).PairwiseDisjoint fT := by
      intro i₁ _ i₂ _ hne
      change Disjoint (fT i₁) (fT i₂)
      rw [Finset.disjoint_left]
      intro c hc₁ hc₂
      rw [Finset.mem_filter] at hc₁ hc₂
      exact hne (Fin.ext (hc₁.2.symm.trans hc₂.2))
    have hbi : I.biUnion fT = ST := by
      ext c
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, I, fT, ST]
      constructor
      · rintro ⟨i, hi, hc, hT⟩
        exact ⟨hc, hT ▸ i.2, hT ▸ hi⟩
      · rintro ⟨hc, hk, hr⟩
        exact ⟨⟨T c.1 c.2, hk⟩, hr, hc, rfl⟩
    simp_rw [tCount_def]
    rw [← Finset.card_biUnion hdisj, hbi]
  have hSU : ∑ j ∈ J, uCount T j = SU.card := by
    have hdisj : (J : Set (Fin ℓ)).PairwiseDisjoint fU := by
      intro j₁ _ j₂ _ hne
      change Disjoint (fU j₁) (fU j₂)
      rw [Finset.disjoint_left]
      intro c hc₁ hc₂
      rw [Finset.mem_filter] at hc₁ hc₂
      apply hne
      ext
      omega
    have hbi : J.biUnion fU = SU := by
      ext c
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, J, fU, SU]
      constructor
      · rintro ⟨j, hj, hc, hT⟩
        refine ⟨hc, ?_, ?_⟩ <;> omega
      · rintro ⟨hc, hge, hlt⟩
        have hcell : (c.1, c.2) ∈ lam := by simpa using hc
        have hlt_kl : T c.1 c.2 < k + ℓ := T.entry_lt hcell
        exact ⟨⟨T c.1 c.2 - k, by omega⟩, by simp; omega, hc, by simp; omega⟩
    simp_rw [uCount_def]
    rw [← Finset.card_biUnion hdisj, hbi]
  have hdisj_SU : Disjoint ST SU := by
    rw [Finset.disjoint_left]
    intro c hc₁ hc₂
    rw [Finset.mem_filter] at hc₁ hc₂
    omega
  have hcomb :
      ST.card + SU.card =
        (lam.cells.filter fun c ↦
          (T c.1 c.2 < k ∧ T c.1 c.2 < r) ∨ (k ≤ T c.1 c.2 ∧ T c.1 c.2 < k + s)).card := by
    rw [← Finset.card_union_of_disjoint hdisj_SU]
    congr 1
    ext c
    simp only [Finset.mem_union, Finset.mem_filter, ST, SU]
    tauto
  rw [hST, hSU, hcomb]
  rw [YoungDiagram.card_filter_cells lam _ (le_refl (lam.colLen 0))]
  rw [hookCap_eq_sum_rowLen lam r s (le_refl (lam.colLen 0))]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hir : i < r
  · rw [ite_eq_left hir]
    calc
      ((Finset.range (lam.rowLen i)).filter fun j ↦
          (T i j < k ∧ T i j < r) ∨ (k ≤ T i j ∧ T i j < k + s)).card
        ≤ (Finset.range (lam.rowLen i)).card := Finset.card_filter_le _ _
      _ = lam.rowLen i := Finset.card_range _
  · rw [ite_eq_right hir]
    have hri : r ≤ i := Nat.le_of_not_lt hir
    let Bi : Finset ℕ :=
      (Finset.range (lam.rowLen i)).filter fun j ↦ k ≤ T i j ∧ T i j < k + s
    have hsub :
        (Finset.range (lam.rowLen i)).filter
            (fun j ↦ (T i j < k ∧ T i j < r) ∨ (k ≤ T i j ∧ T i j < k + s)) ⊆ Bi := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨hj.1, ?_⟩
      rcases hj.2 with ⟨hk, hr⟩ | hodd
      · have hcell : (i, j) ∈ lam := YoungDiagram.mem_iff_lt_rowLen.mpr (Finset.mem_range.mp hj.1)
        have hle := T.row_le_entry_of_lt hcell hk
        omega
      · exact hodd
    have hBi_le_row : Bi.card ≤ lam.rowLen i :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    have hBi_le_s : Bi.card ≤ s := by
      have hinj : Set.InjOn (fun j ↦ T i j) (Bi : Set ℕ) := by
        intro j₁ hj₁ j₂ hj₂ heq
        dsimp only at heq
        rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
        · rw [Finset.mem_coe, Finset.mem_filter] at hj₁ hj₂
          have hcell : (i, j₂) ∈ lam :=
            YoungDiagram.mem_iff_lt_rowLen.mpr (Finset.mem_range.mp hj₂.1)
          have hstrict := T.row_strict_odd hlt hcell hj₁.2.1
          omega
        · rfl
        · rw [Finset.mem_coe, Finset.mem_filter] at hj₁ hj₂
          have hcell : (i, j₁) ∈ lam :=
            YoungDiagram.mem_iff_lt_rowLen.mpr (Finset.mem_range.mp hj₁.1)
          have hstrict := T.row_strict_odd hgt hcell hj₂.2.1
          omega
      have hmaps : Set.MapsTo (fun j ↦ T i j) (Bi : Set ℕ) (Finset.Ico k (k + s) : Set ℕ) := by
        intro j hj
        rw [Finset.mem_coe, Finset.mem_filter] at hj
        rw [Finset.mem_coe, Finset.mem_Ico]
        exact hj.2
      calc
        Bi.card ≤ (Finset.Ico k (k + s)).card := Finset.card_le_card_of_injOn _ hmaps hinj
        _ = s := by simp
    exact (Finset.card_le_card hsub).trans (le_min hBi_le_row hBi_le_s)

/-- Every `(k, ℓ)`-semistandard Young tableau satisfies the joint subset hook inequalities. -/
theorem SuperYoungTableau.satisfiesJointHookInequalities {k ℓ : ℕ} {lam : YoungDiagram}
    (T : SuperYoungTableau k ℓ lam) :
    SatisfiesJointHookInequalities k ℓ lam (tCount T) (uCount T) := by
  rw [satisfiesJointHookInequalities_iff]
  refine ⟨?_, sum_tCount_add_sum_uCount T⟩
  intro I J
  obtain ⟨π, hπ⟩ := exists_perm_mem_iff_lt_card I
  obtain ⟨τ, hτ⟩ := exists_perm_mem_iff_lt_card J
  obtain ⟨T', hT'_t, hT'_u⟩ := exists_superYoungTableau_comp_perm T π τ
  have hsumI :
      ∑ i ∈ I, tCount T i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) < I.card), tCount T' i := by
    symm
    refine Finset.sum_bij (fun i _ ↦ π i) ?_ ?_ ?_ ?_
    · intro i hi
      exact (hπ i).mpr (Finset.mem_filter.mp hi).2
    · intro i₁ _ i₂ _ heq; exact π.injective heq
    · intro a ha
      refine ⟨π.symm a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, π.apply_symm_apply a⟩
      exact (hπ (π.symm a)).mp (by simpa using ha)
    · intro i _; exact hT'_t i
  have hsumJ :
      ∑ j ∈ J, uCount T j =
        ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ (j : ℕ) < J.card), uCount T' j := by
    symm
    refine Finset.sum_bij (fun j _ ↦ τ j) ?_ ?_ ?_ ?_
    · intro j hj
      exact (hτ j).mpr (Finset.mem_filter.mp hj).2
    · intro j₁ _ j₂ _ heq; exact τ.injective heq
    · intro b hb
      refine ⟨τ.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, τ.apply_symm_apply b⟩
      exact (hτ (τ.symm b)).mp (by simpa using hb)
    · intro j _; exact hT'_u j
  rw [hsumI, hsumJ]
  exact sum_tCount_filter_lt_add_sum_uCount_filter_lt_le_hookCap T' I.card J.card

/-- Every `(k, ℓ)`-semistandard Young tableau satisfies the initial-segment hook inequalities. -/
theorem SuperYoungTableau.satisfiesHookInequalities {k ℓ : ℕ} {lam : YoungDiagram}
    (T : SuperYoungTableau k ℓ lam) :
    SatisfiesHookInequalities k ℓ lam (tCount T) (uCount T) :=
  (SuperYoungTableau.satisfiesJointHookInequalities T).satisfiesHookInequalities

/-! ### Submodular corner peeling and hook-content characterization -/

/-- Submodularity of the hook capacity `hookCap ν` on `ℕ × ℕ`. -/
theorem hookCap_submodular (ν : YoungDiagram) (r₁ r₂ s₁ s₂ : ℕ) :
    hookCap ν (max r₁ r₂) (max s₁ s₂) + hookCap ν (min r₁ r₂) (min s₁ s₂) ≤
      hookCap ν r₁ s₁ + hookCap ν r₂ s₂ := by
  simp only [hookCap_def]
  let S₁ : Finset (ℕ × ℕ) := ν.cells.filter fun c ↦ c.1 < r₁ ∨ c.2 < s₁
  let S₂ : Finset (ℕ × ℕ) := ν.cells.filter fun c ↦ c.1 < r₂ ∨ c.2 < s₂
  have hunion : S₁ ∪ S₂ = ν.cells.filter fun c ↦ c.1 < max r₁ r₂ ∨ c.2 < max s₁ s₂ := by
    ext c
    simp only [Finset.mem_union, Finset.mem_filter, lt_sup_iff, S₁, S₂]
    tauto
  have hinter : (ν.cells.filter fun c ↦ c.1 < min r₁ r₂ ∨ c.2 < min s₁ s₂) ⊆ S₁ ∩ S₂ := by
    intro c hc
    simp only [Finset.mem_inter, Finset.mem_filter, lt_inf_iff, S₁, S₂] at hc ⊢
    tauto
  calc
    (ν.cells.filter fun c ↦ c.1 < max r₁ r₂ ∨ c.2 < max s₁ s₂).card +
        (ν.cells.filter fun c ↦ c.1 < min r₁ r₂ ∨ c.2 < min s₁ s₂).card
      ≤ (S₁ ∪ S₂).card + (S₁ ∩ S₂).card := by
        rw [hunion]
        exact Nat.add_le_add_left (Finset.card_le_card hinter) _
    _ = S₁.card + S₂.card := Finset.card_union_add_card_inter S₁ S₂

private lemma peel_verticalStrip_hookCap
    {k ℓ : ℕ} {lam : YoungDiagram}
    {A B : ℕ → ℕ} {m : ℕ}
    (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hA_mod : ∀ r₁ r₂, A (max r₁ r₂) + A (min r₁ r₂) = A r₁ + A r₂)
    (hB_mod : ∀ s₁ s₂, B (max s₁ s₂) + B (min s₁ s₂) = B s₁ + B s₂)
    (hAB_lam : ∀ r ≤ k, ∀ s ≤ ℓ, A r + B s + m ≤ hookCap lam r (s + 1))
    (hlam_card : lam.card = A k + B ℓ + m)
    (m' : ℕ) :
    ∀ nu : YoungDiagram,
      nu ≤ lam →
      nu.IsHookPartition k ℓ →
      lam.IsVerticalStrip nu →
      (∀ r ≤ k, ∀ s ≤ ℓ, A r + B s ≤ hookCap nu r s) →
      nu.card = A k + B ℓ + m' →
      ∃ lam' : YoungDiagram,
        lam' ≤ lam ∧
        lam'.IsHookPartition k ℓ ∧
        lam.IsVerticalStrip lam' ∧
        (∀ r ≤ k, ∀ s ≤ ℓ, A r + B s ≤ hookCap lam' r s) ∧
        lam'.card = A k + B ℓ := by
  induction m' with
  | zero =>
    intro nu hnu_le hnu_hook hnu_strip hnu_cap hnu_card
    exact ⟨nu, hnu_le, hnu_hook, hnu_strip, hnu_cap, by simpa using hnu_card⟩
  | succ m'' ih =>
    intro nu hnu_le hnu_hook hnu_strip hnu_cap hnu_card
    have hm'_le_m : m'' + 1 ≤ m := by
      have hcard_le : nu.card ≤ lam.card := Finset.card_le_card hnu_le
      omega
    let T : Finset (ℕ × ℕ) :=
      ((Finset.range (k + 1)) ×ˢ (Finset.range (ℓ + 1))).filter
        fun p ↦ A p.1 + B p.2 = hookCap nu p.1 p.2
    have h00_mem : (0, 0) ∈ T := by
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      refine ⟨⟨Nat.succ_pos k, Nat.succ_pos ℓ⟩, ?_⟩
      simp [hA0, hB0]
    have hT_closed : ∀ p₁ ∈ T, ∀ p₂ ∈ T, (max p₁.1 p₂.1, max p₁.2 p₂.2) ∈ T := by
      intro p₁ hp₁ p₂ hp₂
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp₁ hp₂ ⊢
      have hr_max : max p₁.1 p₂.1 ≤ k := max_le (Nat.lt_succ_iff.mp hp₁.1.1)
        (Nat.lt_succ_iff.mp hp₂.1.1)
      have hs_max : max p₁.2 p₂.2 ≤ ℓ := max_le (Nat.lt_succ_iff.mp hp₁.1.2)
        (Nat.lt_succ_iff.mp hp₂.1.2)
      have hr_min : min p₁.1 p₂.1 ≤ k := min_le_of_left_le (Nat.lt_succ_iff.mp hp₁.1.1)
      have hs_min : min p₁.2 p₂.2 ≤ ℓ := min_le_of_left_le (Nat.lt_succ_iff.mp hp₁.1.2)
      refine ⟨⟨Nat.lt_succ_of_le hr_max, Nat.lt_succ_of_le hs_max⟩, ?_⟩
      have hsub := hookCap_submodular nu p₁.1 p₂.1 p₁.2 p₂.2
      have hle_max := hnu_cap _ hr_max _ hs_max
      have hle_min := hnu_cap _ hr_min _ hs_min
      have hmodA := hA_mod p₁.1 p₂.1
      have hmodB := hB_mod p₁.2 p₂.2
      dsimp only at *
      omega
    have hsup_mem : ∀ S : Finset (ℕ × ℕ), S.Nonempty → S ⊆ T →
        (S.sup Prod.fst, S.sup Prod.snd) ∈ T := by
      intro S hS hST
      induction S using Finset.induction_on with
      | empty => simp at hS
      | @insert x S' hx ihS =>
        by_cases hS' : S'.Nonempty
        · have hxT : x ∈ T := hST (Finset.mem_insert_self x S')
          have hS'T : S' ⊆ T := Finset.Subset.trans (Finset.subset_insert x S') hST
          simpa [Finset.sup_insert] using hT_closed x hxT _ (ihS hS' hS'T)
        · rw [Finset.not_nonempty_iff_eq_empty] at hS'
          subst hS'
          simpa using hST (Finset.mem_insert_self x ∅)
    let rstar : ℕ := T.sup Prod.fst
    let sstar : ℕ := T.sup Prod.snd
    have hrs_mem : (rstar, sstar) ∈ T := hsup_mem T ⟨(0, 0), h00_mem⟩ (Finset.Subset.refl T)
    have hrstar_le : rstar ≤ k :=
      Nat.lt_succ_iff.mp
        (Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hrs_mem).1).1)
    have hsstar_le : sstar ≤ ℓ :=
      Nat.lt_succ_iff.mp
        (Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hrs_mem).1).2)
    have hrs_eq : A rstar + B sstar = hookCap nu rstar sstar :=
      (Finset.mem_filter.mp hrs_mem).2
    have hrs_max : ∀ r ≤ k, ∀ s ≤ ℓ, A r + B s = hookCap nu r s → r ≤ rstar ∧ s ≤ sstar := by
      intro r hr s hs heq
      have hmem : (r, s) ∈ T := by
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨⟨Nat.lt_succ_of_le hr, Nat.lt_succ_of_le hs⟩, heq⟩
      exact ⟨Finset.le_sup (f := Prod.fst) hmem, Finset.le_sup (f := Prod.snd) hmem⟩
    let U : Finset ℕ := (Finset.range (lam.colLen 0)).filter
      fun i ↦ rstar ≤ i ∧ sstar < nu.rowLen i ∧ nu.rowLen i = lam.rowLen i
    have hU : U.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hU_empty
      let Clam : Finset (ℕ × ℕ) := lam.cells.filter fun c ↦ c.1 < rstar ∨ c.2 < sstar + 1
      let Cnu : Finset (ℕ × ℕ) := nu.cells.filter fun c ↦ c.1 < rstar ∨ c.2 < sstar
      have hC_sub : Cnu ⊆ Clam := by
        intro c hc
        rw [Finset.mem_filter] at hc ⊢
        refine ⟨hnu_le hc.1, ?_⟩
        rcases hc.2 with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Nat.lt_succ_of_lt h2)
      let P1 : Finset (ℕ × ℕ) := (Clam \ Cnu).filter fun c ↦ c ∈ nu
      let P2 : Finset (ℕ × ℕ) := (Clam \ Cnu).filter fun c ↦ c ∉ nu
      have hP1_sub : P1 ⊆ (Finset.Ico rstar (nu.colLen sstar)).image (fun i ↦ (i, sstar)) := by
        intro c hc
        rw [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hc
        rcases hc with ⟨⟨⟨_, h1_or_2⟩, hnot_Cnu⟩, hmem_nu⟩
        have hc_nu_cells : c ∈ nu.cells := hmem_nu
        have hnot_lt : ¬ (c.1 < rstar ∨ c.2 < sstar) := fun h ↦ hnot_Cnu ⟨hc_nu_cells, h⟩
        have hr_le : rstar ≤ c.1 := by omega
        have hc2_eq : c.2 = sstar := by omega
        have hi_lt : c.1 < nu.colLen sstar := by
          rw [← YoungDiagram.mem_iff_lt_colLen, ← hc2_eq]
          exact hmem_nu
        rw [Finset.mem_image]
        exact ⟨c.1, Finset.mem_Ico.mpr ⟨hr_le, hi_lt⟩, by ext <;> simp [hc2_eq]⟩
      have hP1_card : P1.card ≤ nu.colLen sstar - rstar := by
        calc
          P1.card ≤ ((Finset.Ico rstar (nu.colLen sstar)).image (fun i ↦ (i, sstar))).card :=
            Finset.card_le_card hP1_sub
          _ ≤ (Finset.Ico rstar (nu.colLen sstar)).card := Finset.card_image_le
          _ = nu.colLen sstar - rstar := Nat.card_Ico rstar (nu.colLen sstar)
      let Q : Finset (ℕ × ℕ) :=
        (Finset.Ico rstar (nu.colLen sstar)).image (fun i ↦ (i, nu.rowLen i))
      have hQ_sub : Q ⊆ lam.cells \ nu.cells := by
        intro c hc
        rw [Finset.mem_image] at hc
        obtain ⟨i, hi, rfl⟩ := hc
        rw [Finset.mem_Ico] at hi
        have hmem_nu_s : (i, sstar) ∈ nu := YoungDiagram.mem_iff_lt_colLen.mpr hi.2
        have hs_lt : sstar < nu.rowLen i := YoungDiagram.mem_iff_lt_rowLen.mp hmem_nu_s
        have hi_col0 : i < lam.colLen 0 := by
          have h0 : (i, 0) ∈ lam :=
            hnu_le (nu.isLowerSet (Prod.mk_le_mk.mpr ⟨le_rfl, Nat.zero_le _⟩) hmem_nu_s)
          exact YoungDiagram.lt_colLen_zero_of_mem h0
        have hi_ne : nu.rowLen i ≠ lam.rowLen i := by
          intro heq
          have hiU : i ∈ U :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi_col0, hi.1, hs_lt, heq⟩
          rw [hU_empty] at hiU
          simp at hiU
        have hstrip1 := hnu_strip.rowLen_le i
        have hstrip2 := hnu_strip.rowLen_le_succ i
        have hlam_eq : lam.rowLen i = nu.rowLen i + 1 := by omega
        rw [Finset.mem_sdiff]
        refine ⟨?_, ?_⟩
        · change (i, nu.rowLen i) ∈ lam
          rw [YoungDiagram.mem_iff_lt_rowLen, hlam_eq]
          exact Nat.lt_succ_self _
        · change (i, nu.rowLen i) ∉ nu
          rw [YoungDiagram.mem_iff_lt_rowLen]
          exact lt_irrefl _
      have hP2_sub : P2 ⊆ lam.cells \ nu.cells := by
        intro c hc
        rw [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_filter] at hc
        exact Finset.mem_sdiff.mpr ⟨hc.1.1.1, hc.2⟩
      have hP2Q_disj : Disjoint P2 Q := by
        rw [Finset.disjoint_left]
        intro c hcP2 hcQ
        rw [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_filter] at hcP2
        rw [Finset.mem_image] at hcQ
        obtain ⟨i, hi, rfl⟩ := hcQ
        rw [Finset.mem_Ico] at hi
        have hmem_nu_s : (i, sstar) ∈ nu := YoungDiagram.mem_iff_lt_colLen.mpr hi.2
        have hs_lt : sstar < nu.rowLen i := YoungDiagram.mem_iff_lt_rowLen.mp hmem_nu_s
        rcases hcP2.1.1.2 with h1 | h2 <;> omega
      have hQ_card : Q.card = nu.colLen sstar - rstar := by
        rw [Finset.card_image_of_injective]
        · exact Nat.card_Ico rstar (nu.colLen sstar)
        · intro i₁ i₂ h; exact congrArg Prod.fst h
      have hP2Q_le : P2.card + Q.card ≤ lam.card - nu.card := by
        rw [← Finset.card_union_of_disjoint hP2Q_disj]
        have hsub : P2 ∪ Q ⊆ lam.cells \ nu.cells := Finset.union_subset hP2_sub hQ_sub
        calc
          (P2 ∪ Q).card ≤ (lam.cells \ nu.cells).card := Finset.card_le_card hsub
          _ = lam.cells.card - nu.cells.card := Finset.card_sdiff_of_subset hnu_le
          _ = lam.card - nu.card := rfl
      have hsdiff_eq : (Clam \ Cnu).card = P1.card + P2.card := by
        have hdisj : Disjoint P1 P2 := by
          rw [Finset.disjoint_left]
          intro c hc1 hc2
          rw [Finset.mem_filter] at hc1 hc2
          exact hc2.2 hc1.2
        have hun : P1 ∪ P2 = Clam \ Cnu := by
          ext c
          simp only [Finset.mem_union, Finset.mem_filter, P1, P2]
          tauto
        rw [← hun, Finset.card_union_of_disjoint hdisj]
      have hcap_diff :
          hookCap lam rstar (sstar + 1) - hookCap nu rstar sstar ≤ m - (m'' + 1) := by
        have h1 : hookCap lam rstar (sstar + 1) - hookCap nu rstar sstar = (Clam \ Cnu).card := by
          rw [hookCap_def, hookCap_def, ← Finset.card_sdiff_of_subset hC_sub]
        have h2 : lam.card - nu.card = m - (m'' + 1) := by omega
        omega
      have hlam_bound := hAB_lam rstar hrstar_le sstar hsstar_le
      omega
    let i0 : ℕ := U.max' hU
    have hi0_mem : i0 ∈ U := Finset.max'_mem U hU
    rw [Finset.mem_filter, Finset.mem_range] at hi0_mem
    rcases hi0_mem with ⟨hi0_col0, hrstar_le_i0, hsstar_lt_row, hrow_eq⟩
    let c : ℕ × ℕ := (i0, nu.rowLen i0 - 1)
    have hnu_pos : 0 < nu.rowLen i0 := lt_of_le_of_lt (Nat.zero_le _) hsstar_lt_row
    have hc_corner : nu.IsCorner c := by
      rw [YoungDiagram.isCorner_def]
      refine ⟨?_, ?_, ?_⟩
      · change (i0, nu.rowLen i0 - 1) ∈ nu
        rw [YoungDiagram.mem_iff_lt_rowLen]
        omega
      · change (i0, (nu.rowLen i0 - 1) + 1) ∉ nu
        rw [YoungDiagram.mem_iff_lt_rowLen]
        omega
      · change (i0 + 1, nu.rowLen i0 - 1) ∉ nu
        rw [YoungDiagram.mem_iff_lt_rowLen]
        intro hlt
        have hanti_nu : nu.rowLen (i0 + 1) ≤ nu.rowLen i0 :=
          nu.rowLen_anti i0 (i0 + 1) (Nat.le_succ i0)
        have hrow_succ_nu : nu.rowLen (i0 + 1) = nu.rowLen i0 := by omega
        have hstrip_succ : nu.rowLen (i0 + 1) ≤ lam.rowLen (i0 + 1) :=
          hnu_strip.rowLen_le (i0 + 1)
        have hanti_lam : lam.rowLen (i0 + 1) ≤ lam.rowLen i0 :=
          lam.rowLen_anti i0 (i0 + 1) (Nat.le_succ i0)
        have hrow_succ_eq : nu.rowLen (i0 + 1) = lam.rowLen (i0 + 1) := by omega
        have hpos_lam_succ : 0 < lam.rowLen (i0 + 1) := by omega
        have hmem_lam_succ : (i0 + 1, 0) ∈ lam := YoungDiagram.mem_iff_lt_rowLen.mpr hpos_lam_succ
        have hcol_succ : i0 + 1 < lam.colLen 0 := YoungDiagram.lt_colLen_zero_of_mem hmem_lam_succ
        have hi0_succ_U : i0 + 1 ∈ U :=
          Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr hcol_succ, Nat.le_trans hrstar_le_i0 (Nat.le_succ i0),
              by omega, hrow_succ_eq⟩
        have hle := Finset.le_max' U (i0 + 1) hi0_succ_U
        omega
    let nu' : YoungDiagram := nu.erase c
    have hnu'_le : nu' ≤ lam := le_trans (nu.erase_le c) hnu_le
    have hnu'_hook : nu'.IsHookPartition k ℓ := hnu_hook.mono_diagram (nu.erase_le c)
    have hnu'_strip : lam.IsVerticalStrip nu' := by
      rw [YoungDiagram.isVerticalStrip_iff]
      intro i
      rw [hc_corner.rowLen_erase]
      by_cases hi : i0 = i
      · subst hi
        rw [ite_eq_left rfl]
        have h1 := hnu_strip.rowLen_le i0
        have h2 := hnu_strip.rowLen_le_succ i0
        omega
      · rw [ite_eq_right hi]
        exact ⟨hnu_strip.rowLen_le i, hnu_strip.rowLen_le_succ i⟩
    have hnu'_card : nu'.card = A k + B ℓ + m'' := by
      have hce := hc_corner.card_erase
      dsimp only [nu']
      omega
    have hnu'_cap : ∀ r ≤ k, ∀ s ≤ ℓ, A r + B s ≤ hookCap nu' r s := by
      intro r hr s hs
      have hcells_eq :
          nu'.cells.filter (fun d ↦ d.1 < r ∨ d.2 < s) =
            (nu.cells.filter (fun d ↦ d.1 < r ∨ d.2 < s)).erase c := by
        rw [hc_corner.cells_erase]
        ext d
        simp only [Finset.mem_filter, Finset.mem_erase]
        tauto
      have hcap_eq :
          hookCap nu' r s =
            ((nu.cells.filter (fun d ↦ d.1 < r ∨ d.2 < s)).erase c).card := by
        rw [hookCap_def, hcells_eq]
      by_cases hc_in : c ∈ nu.cells.filter (fun d ↦ d.1 < r ∨ d.2 < s)
      · have hnot_tight : A r + B s ≠ hookCap nu r s := by
          intro heq
          have hle := hrs_max r hr s hs heq
          rw [Finset.mem_filter] at hc_in
          have hs_le_c2 : sstar ≤ c.2 := by dsimp only [c]; omega
          have hr_le_c1 : rstar ≤ c.1 := hrstar_le_i0
          omega
        have hlt : A r + B s < hookCap nu r s := lt_of_le_of_ne (hnu_cap r hr s hs) hnot_tight
        have hcard_erase : hookCap nu' r s + 1 = hookCap nu r s := by
          rw [hcap_eq, Finset.card_erase_add_one hc_in, hookCap_def]
        omega
      · have hcard_erase : hookCap nu' r s = hookCap nu r s := by
          rw [hcap_eq, Finset.erase_eq_of_notMem hc_in, hookCap_def]
        rw [hcard_erase]
        exact hnu_cap r hr s hs
    exact ih nu' hnu'_le hnu'_hook hnu'_strip hnu'_cap hnu'_card

private lemma satisfiesJointHookInequalities_of_antitone_prefix {k ℓ : ℕ} {lam : YoungDiagram}
    {a : Fin k → ℕ} {b : Fin ℓ → ℕ} (ha : Antitone a) (hb : Antitone b)
    (hpre : ∀ r ≤ k, ∀ s ≤ ℓ,
      ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) < r), a i +
        ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ (j : ℕ) < s), b j ≤
        hookCap lam r s)
    (hcard : ∑ i, a i + ∑ j, b j = lam.card) :
    SatisfiesJointHookInequalities k ℓ lam a b := by
  rw [satisfiesJointHookInequalities_iff]
  refine ⟨?_, hcard⟩
  intro I J
  have ha_le := sum_le_sum_filter_lt_of_antitone ha I
  have hb_le := sum_le_sum_filter_lt_of_antitone hb J
  have hI_le : I.card ≤ k := by simpa using I.card_le_univ
  have hJ_le : J.card ≤ ℓ := by simpa using J.card_le_univ
  exact le_trans (add_le_add ha_le hb_le) (hpre I.card hI_le J.card hJ_le)

private lemma exists_superYoungTableau_of_antitone {k ℓ : ℕ} :
    ∀ {lam : YoungDiagram}, lam.IsHookPartition k ℓ →
    ∀ {a : Fin k → ℕ} {b : Fin ℓ → ℕ}, Antitone a → Antitone b →
      SatisfiesJointHookInequalities k ℓ lam a b →
      ∃ T : SuperYoungTableau k ℓ lam, tCount T = a ∧ uCount T = b := by
  induction ℓ with
  | zero =>
    intro lam hlam a b ha hb h
    rw [satisfiesJointHookInequalities_iff] at h
    rcases h with ⟨hsub, hcard⟩
    let μ : YoungDiagram := YoungDiagram.ofRowLensFin a ha
    have hμ_card : μ.card = lam.card := by
      rw [YoungDiagram.card_ofRowLensFin a ha]
      simpa using hcard
    have hdom : lam.Dominates μ := by
      rw [YoungDiagram.dominates_iff]
      intro r
      let I : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ (i : ℕ) < r
      have hI_card_le : I.card ≤ r := by
        have : I.card ≤ (Finset.range r).card := by
          refine Finset.card_le_card_of_injOn (fun i : Fin k ↦ (i : ℕ)) ?_ ?_
          · intro i hi
            rw [Finset.mem_coe, Finset.mem_filter] at hi
            exact Finset.mem_coe.mpr (Finset.mem_range.mpr hi.2)
          · intro i₁ _ i₂ _ h; exact Fin.ext h
        simpa using this
      have hsum_μ : ∑ i ∈ Finset.range r, μ.rowLen i = ∑ i ∈ I, a i := by
        have hzero : ∑ i ∈ (Finset.range r).filter (fun i ↦ ¬ i < k), μ.rowLen i = 0 :=
          Finset.sum_eq_zero fun i hi ↦
            YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le a ha
              (Nat.le_of_not_lt (Finset.mem_filter.mp hi).2)
        have hbij :
            ∑ i ∈ (Finset.range r).filter (· < k), μ.rowLen i = ∑ i ∈ I, a i := by
          refine Finset.sum_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
          · intro i hi
            rw [Finset.mem_filter] at hi
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hi.1⟩
          · intro i₁ _ i₂ _ h; exact congrArg Fin.val h
          · intro i hi
            exact ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Finset.mem_filter.mp hi).2,
              i.2⟩, by ext; rfl⟩
          · intro i hi
            exact YoungDiagram.rowLen_ofRowLensFin a ha ⟨i, (Finset.mem_filter.mp hi).2⟩
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range r) (· < k), hzero, add_zero, hbij]
      have hhook := hsub I ∅
      simp only [Finset.card_empty, Finset.sum_empty, add_zero, hookCap_zero_right] at hhook
      have hlam_mono : ∑ i ∈ Finset.range I.card, lam.rowLen i ≤
          ∑ i ∈ Finset.range r, lam.rowLen i :=
        Finset.sum_le_sum_of_subset (Finset.range_mono hI_card_le)
      rw [hsum_μ]
      exact le_trans hhook hlam_mono
    have hpos : 0 < TauCeti.diagramKostkaNumber lam μ.rowLen :=
      TauCeti.diagramKostkaNumber_pos_of_dominates hμ_card.symm hdom
    obtain ⟨P0, hP0⟩ := TauCeti.diagramKostkaNumber_ne_zero_iff.mp (Nat.ne_of_gt hpos)
    have hP0_lt : ∀ i j, (i, j) ∈ lam → P0 i j < k := by
      intro i j hmem
      by_contra hge
      have hge' : k ≤ P0 i j := Nat.le_of_not_lt hge
      have h0 : P0.content (P0 i j) = 0 := by
        have := congrArg (fun f : ℕ → ℕ ↦ f (P0 i j)) hP0
        rw [this]
        exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le a ha hge'
      have hpos_c : 0 < P0.content (P0 i j) := by
        rw [SemistandardYoungTableau.content_apply]
        exact Finset.card_pos.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨hmem, rfl⟩⟩
      omega
    let P : TauCeti.BoundedSSYT k lam := ⟨P0, hP0_lt⟩
    let T : SuperYoungTableau k 0 lam := glueSuperTableau (le_refl lam) P default
    refine ⟨T, ?_, ?_⟩
    · ext i
      rw [tCount_glueSuperTableau, TauCeti.BoundedSSYT.weight_apply]
      have := congrArg (fun f : ℕ → ℕ ↦ f i.1) hP0
      simpa [μ, YoungDiagram.rowLen_ofRowLensFin] using this
    · ext j; exact j.elim0
  | succ ℓ ih =>
    intro lam hlam a b ha hb h
    rw [satisfiesJointHookInequalities_iff] at h
    rcases h with ⟨hsub, hcard⟩
    let m : ℕ := b (Fin.last ℓ)
    let b' : Fin ℓ → ℕ := Fin.init b
    have hb' : Antitone b' := by
      intro j₁ j₂ hj
      exact hb (Fin.castSucc_le_castSucc_iff.mpr hj)
    let A : ℕ → ℕ := fun r ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) < r), a i
    let B : ℕ → ℕ := fun s ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ (j : ℕ) < s), b' j
    have hA0 : A 0 = 0 := by simp [A]
    have hB0 : B 0 = 0 := by simp [B]
    have hA_mod : ∀ r₁ r₂, A (max r₁ r₂) + A (min r₁ r₂) = A r₁ + A r₂ := by
      intro r₁ r₂
      rcases le_total r₁ r₂ with h12 | h21
      · rw [max_eq_right h12, min_eq_left h12, add_comm]
      · rw [max_eq_left h21, min_eq_right h21]
    have hB_mod : ∀ s₁ s₂, B (max s₁ s₂) + B (min s₁ s₂) = B s₁ + B s₂ := by
      intro s₁ s₂
      rcases le_total s₁ s₂ with h12 | h21
      · rw [max_eq_right h12, min_eq_left h12, add_comm]
      · rw [max_eq_left h21, min_eq_right h21]
    have hAk : A k = ∑ i, a i := by simp [A]
    have hBℓ : B ℓ = ∑ j, b' j := by simp [B]
    have hsum_b : ∑ j, b j = ∑ j, b' j + m := Fin.sum_univ_castSucc b
    have hlam_card : lam.card = A k + B ℓ + m := by
      rw [hAk, hBℓ, ← hcard, hsum_b]
      omega
    have hB_eq_b : ∀ s ≤ ℓ,
        B s = ∑ j ∈ Finset.univ.filter (fun j : Fin (ℓ + 1) ↦ (j : ℕ) < s), b j := by
      intro s hs
      symm
      refine Finset.sum_bij (fun j hj ↦ ⟨j.1, lt_of_lt_of_le (Finset.mem_filter.mp hj).2 hs⟩)
        ?_ ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
      · intro j₁ _ j₂ _ heq; ext; simpa using congrArg Fin.val heq
      · intro j hj
        have hj' : (j : ℕ) < s := (Finset.mem_filter.mp hj).2
        refine ⟨j.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩, ?_⟩
        ext; rfl
      · intro j _; rfl
    have hAB_lam_le : ∀ r ≤ k, ∀ s ≤ ℓ, A r + B s ≤ hookCap lam r s := by
      intro r _ s hs
      let I : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ (i : ℕ) < r
      let J : Finset (Fin (ℓ + 1)) := Finset.univ.filter fun j : Fin (ℓ + 1) ↦ (j : ℕ) < s
      have hI_card : I.card ≤ r := by
        have : I.card ≤ (Finset.range r).card := by
          refine Finset.card_le_card_of_injOn (fun i : Fin k ↦ (i : ℕ)) ?_ ?_
          · intro i hi
            rw [Finset.mem_coe, Finset.mem_filter] at hi
            exact Finset.mem_coe.mpr (Finset.mem_range.mpr hi.2)
          · intro i₁ _ i₂ _ h12; exact Fin.ext h12
        simpa using this
      have hJ_card : J.card ≤ s := by
        have : J.card ≤ (Finset.range s).card := by
          refine Finset.card_le_card_of_injOn (fun j : Fin (ℓ + 1) ↦ (j : ℕ)) ?_ ?_
          · intro j hj
            rw [Finset.mem_coe, Finset.mem_filter] at hj
            exact Finset.mem_coe.mpr (Finset.mem_range.mpr hj.2)
          · intro j₁ _ j₂ _ h12; exact Fin.ext h12
        simpa using this
      rw [hB_eq_b s hs]
      exact le_trans (hsub I J) (hookCap_mono lam hI_card hJ_card)
    have hAB_lam : ∀ r ≤ k, ∀ s ≤ ℓ, A r + B s + m ≤ hookCap lam r (s + 1) := by
      intro r hr s hs
      let I : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ (i : ℕ) < r
      let J : Finset (Fin (ℓ + 1)) := Finset.univ.filter fun j : Fin (ℓ + 1) ↦ (j : ℕ) < s + 1
      have hI_card : I.card ≤ r := by
        have : I.card ≤ (Finset.range r).card := by
          refine Finset.card_le_card_of_injOn (fun i : Fin k ↦ (i : ℕ)) ?_ ?_
          · intro i hi
            rw [Finset.mem_coe, Finset.mem_filter] at hi
            exact Finset.mem_coe.mpr (Finset.mem_range.mpr hi.2)
          · intro i₁ _ i₂ _ h12; exact Fin.ext h12
        simpa using this
      have hJ_card : J.card ≤ s + 1 := by
        have : J.card ≤ (Finset.range (s + 1)).card := by
          refine Finset.card_le_card_of_injOn (fun j : Fin (ℓ + 1) ↦ (j : ℕ)) ?_ ?_
          · intro j hj
            rw [Finset.mem_coe, Finset.mem_filter] at hj
            exact Finset.mem_coe.mpr (Finset.mem_range.mpr hj.2)
          · intro j₁ _ j₂ _ h12; exact Fin.ext h12
        simpa using this
      have hJ_split :
          B s + m ≤ ∑ j ∈ J, b j := by
        by_cases hsℓ : s < ℓ
        · have hm_le : m ≤ b ⟨s, lt_trans hsℓ (Nat.lt_succ_self ℓ)⟩ :=
            hb (Fin.mk_le_mk.mpr (Nat.le_of_lt hsℓ))
          have hB_succ :
              B s + b ⟨s, lt_trans hsℓ (Nat.lt_succ_self ℓ)⟩ = ∑ j ∈ J, b j := by
            rw [hB_eq_b s (Nat.le_of_lt hsℓ)]
            have hJ_eq : J = insert ⟨s, lt_trans hsℓ (Nat.lt_succ_self ℓ)⟩
                (Finset.univ.filter fun j : Fin (ℓ + 1) ↦ (j : ℕ) < s) := by
              ext j
              simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, J]
              constructor
              · intro hj
                rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
                · exact Or.inr hlt
                · exact Or.inl (Fin.ext heq)
              · rintro (rfl | hj)
                · exact Nat.lt_succ_self _
                · exact Nat.lt_succ_of_lt hj
            have hnot : (⟨s, lt_trans hsℓ (Nat.lt_succ_self ℓ)⟩ : Fin (ℓ + 1)) ∉
                Finset.univ.filter (fun j : Fin (ℓ + 1) ↦ (j : ℕ) < s) := by
              simp
            rw [hJ_eq, Finset.sum_insert hnot, add_comm]
          omega
        · have hs_eq : s = ℓ := by omega
          subst hs_eq
          have hJ_univ : J = Finset.univ := by
            ext j; simp [J, Nat.le_of_lt_succ j.2]
          rw [hBℓ, hJ_univ, hsum_b]
      have hsub_le := hsub I J
      have hmono := hookCap_mono lam hI_card hJ_card
      have hA_eq : A r = ∑ i ∈ I, a i := rfl
      omega
    let μ₀ : YoungDiagram :=
      { cells := lam.cells.filter fun c ↦ ¬ (k ≤ c.1 ∧ c.2 = ℓ)
        isLowerSet := by
          intro c₂ c₁ hc hc₂
          rw [Finset.mem_coe, Finset.mem_filter] at hc₂ ⊢
          have hmem₂ : (c₂.1, c₂.2) ∈ lam := hc₂.1
          refine ⟨lam.isLowerSet hc hc₂.1, ?_⟩
          rintro ⟨hk₁, hl₁⟩
          have hk₂ : k ≤ c₂.1 := le_trans hk₁ hc.1
          have hc₂_lt : c₂.2 < ℓ + 1 :=
            YoungDiagram.col_lt_of_isHookPartition_of_le_row hlam hmem₂ hk₂
          have hl₂ : c₂.2 = ℓ := by
            have : ℓ ≤ c₂.2 := hl₁ ▸ hc.2
            omega
          exact hc₂.2 ⟨hk₂, hl₂⟩ }
    have hmem_μ₀ : ∀ c, c ∈ μ₀.cells ↔ c ∈ lam.cells ∧ ¬ (k ≤ c.1 ∧ c.2 = ℓ) :=
      fun c ↦ Finset.mem_filter
    have hμ₀_le : μ₀ ≤ lam := by
      intro c hc
      exact (Finset.mem_filter.mp hc).1
    have hμ₀_hook : μ₀.IsHookPartition k ℓ := by
      rw [YoungDiagram.isHookPartition_iff_notMem]
      intro hmem
      have hmem' : (k, ℓ) ∈ μ₀.cells := hmem
      rw [Finset.mem_filter] at hmem'
      exact hmem'.2 ⟨le_rfl, rfl⟩
    have hμ₀_strip : lam.IsVerticalStrip μ₀ := by
      rw [YoungDiagram.isVerticalStrip_iff]
      intro i
      refine ⟨YoungDiagram.rowLen_le_of_le hμ₀_le i, ?_⟩
      by_cases h0 : lam.rowLen i = 0
      · omega
      · have hle_row : lam.rowLen i - 1 ≤ μ₀.rowLen i := by
          apply YoungDiagram.le_rowLen_of_forall_mem
          intro j hj
          have hj_lam : (i, j) ∈ lam := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
          have hj1_lam : (i, j + 1) ∈ lam := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
          change (i, j) ∈ μ₀.cells
          rw [Finset.mem_filter]
          refine ⟨hj_lam, ?_⟩
          rintro ⟨hk, rfl⟩
          have hlt := YoungDiagram.col_lt_of_isHookPartition_of_le_row hlam hj1_lam hk
          omega
        omega
    have hμ₀_cap : ∀ r ≤ k, ∀ s ≤ ℓ, hookCap μ₀ r s = hookCap lam r s := by
      intro r hr s hs
      simp only [hookCap_def]
      congr 1
      ext c
      simp only [Finset.mem_filter, hmem_μ₀]
      constructor
      · rintro ⟨⟨hc, _⟩, h⟩; exact ⟨hc, h⟩
      · rintro ⟨hc, h⟩
        refine ⟨⟨hc, ?_⟩, h⟩
        rintro ⟨hk, rfl⟩
        omega
    have hμ₀_card : μ₀.card = hookCap lam k ℓ := by
      rw [hookCap_def]
      have hcells : μ₀.cells = lam.cells.filter fun c ↦ c.1 < k ∨ c.2 < ℓ := by
        ext c
        simp only [Finset.mem_filter, hmem_μ₀]
        constructor
        · rintro ⟨hc, hnot⟩
          refine ⟨hc, ?_⟩
          by_cases hk : c.1 < k
          · exact Or.inl hk
          · have hmemc : (c.1, c.2) ∈ lam := hc
            have hlt := YoungDiagram.col_lt_of_isHookPartition_of_le_row hlam hmemc
              (Nat.le_of_not_lt hk)
            omega
        · rintro ⟨hc, hlt⟩
          refine ⟨hc, ?_⟩
          rintro ⟨hk, rfl⟩
          omega
      change μ₀.cells.card = _
      rw [hcells]
    have hAB_μ₀ : ∀ r ≤ k, ∀ s ≤ ℓ, A r + B s ≤ hookCap μ₀ r s := by
      intro r hr s hs
      rw [hμ₀_cap r hr s hs]
      exact hAB_lam_le r hr s hs
    have hAkBℓ_le : A k + B ℓ ≤ μ₀.card := by
      rw [hμ₀_card]
      exact hAB_lam_le k le_rfl ℓ le_rfl
    let m' : ℕ := μ₀.card - (A k + B ℓ)
    have hμ₀_card_eq : μ₀.card = A k + B ℓ + m' := by omega
    obtain ⟨lam', hlam'_le, hlam'_hook, hlam'_strip, hlam'_cap, hlam'_card⟩ :=
      peel_verticalStrip_hookCap hA0 hB0 hA_mod hB_mod hAB_lam hlam_card m' μ₀
        hμ₀_le hμ₀_hook hμ₀_strip hAB_μ₀ hμ₀_card_eq
    have hjoint_lam' : SatisfiesJointHookInequalities k ℓ lam' a b' :=
      satisfiesJointHookInequalities_of_antitone_prefix ha hb' hlam'_cap
        (by rw [← hAk, ← hBℓ, hlam'_card])
    obtain ⟨T', hT'_t, hT'_u⟩ := ih hlam'_hook ha hb' hjoint_lam'
    let entry : ℕ → ℕ → ℕ :=
      fun i j ↦ if (i, j) ∈ lam' then T' i j else if (i, j) ∈ lam then k + ℓ else 0
    have hnot_two : ∀ {i j₁ j₂}, j₁ < j₂ → (i, j₂) ∈ lam → (i, j₂) ∉ lam' → (i, j₁) ∈ lam' := by
      intro i j₁ j₂ hj h2 hnot2
      rw [YoungDiagram.mem_iff_lt_rowLen] at h2 hnot2 ⊢
      have hstrip := hlam'_strip.rowLen_le_succ i
      omega
    let T : SuperYoungTableau k (ℓ + 1) lam :=
      { entry := entry
        entry_lt' := by
          intro i j hcell
          dsimp [entry]
          by_cases h1 : (i, j) ∈ lam'
          · simp only [h1, ↓reduceIte]
            exact Nat.lt_succ_of_lt (T'.entry_lt h1)
          · simp only [h1, hcell, ↓reduceIte]
            omega
        row_weak' := by
          intro i j₁ j₂ hj h2
          dsimp [entry]
          by_cases h1' : (i, j₁) ∈ lam' <;> by_cases h2' : (i, j₂) ∈ lam'
          · simp only [h1', h2', ↓reduceIte]
            exact T'.row_weak hj h2'
          · simp only [h1', h2', h2, ↓reduceIte]
            exact le_of_lt (T'.entry_lt h1')
          · exact absurd (lam'.up_left_mem le_rfl hj.le h2') h1'
          · exact absurd (hnot_two hj h2 h2') h1'
        col_weak' := by
          intro i₁ i₂ j hi h2
          have h1 : (i₁, j) ∈ lam := lam.isLowerSet (Prod.mk_le_mk.mpr ⟨hi.le, le_rfl⟩) h2
          dsimp [entry]
          by_cases h1' : (i₁, j) ∈ lam' <;> by_cases h2' : (i₂, j) ∈ lam'
          · simp only [h1', h2', ↓reduceIte]
            exact T'.col_weak hi h2'
          · simp only [h1', h2', h2, ↓reduceIte]
            exact le_of_lt (T'.entry_lt h1')
          · exact absurd (lam'.up_left_mem hi.le le_rfl h2') h1'
          · simp only [h1', h2', h1, h2, ↓reduceIte, le_rfl]
        row_strict_odd' := by
          intro i j₁ j₂ hj h2 hodd
          dsimp [entry] at hodd ⊢
          by_cases h1' : (i, j₁) ∈ lam' <;> by_cases h2' : (i, j₂) ∈ lam'
          · simp only [h1', h2', ↓reduceIte] at hodd ⊢
            exact T'.row_strict_odd hj h2' hodd
          · simp only [h1', h2', h2, ↓reduceIte]
            exact T'.entry_lt h1'
          · exact absurd (lam'.up_left_mem le_rfl hj.le h2') h1'
          · exact absurd (hnot_two hj h2 h2') h1'
        col_strict_even' := by
          intro i₁ i₂ j hi h2 heven
          dsimp [entry] at heven ⊢
          by_cases h1' : (i₁, j) ∈ lam' <;> by_cases h2' : (i₂, j) ∈ lam'
          · simp only [h1', h2', ↓reduceIte] at heven ⊢
            exact T'.col_strict_even hi h2' heven
          · simp only [h2', h2, ↓reduceIte] at heven
            omega
          · exact absurd (lam'.up_left_mem hi.le le_rfl h2') h1'
          · simp only [h2', h2, ↓reduceIte] at heven
            omega
        zeros' := by
          intro i j hnot
          have hnot' : (i, j) ∉ lam' := fun h ↦ hnot (hlam'_le h)
          simp [entry, hnot', hnot] }
    refine ⟨T, ?_, ?_⟩
    · ext i
      rw [← hT'_t, tCount_def, tCount_def]
      congr 1
      ext c
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hc, hT⟩
        have hmem_lam : (c.1, c.2) ∈ lam := hc
        change entry c.1 c.2 = i.1 at hT
        dsimp [entry] at hT
        by_cases h1 : (c.1, c.2) ∈ lam'
        · simp only [h1, ↓reduceIte] at hT
          exact ⟨h1, hT⟩
        · simp only [h1, hmem_lam, ↓reduceIte] at hT
          exfalso; have := i.2; omega
      · rintro ⟨hc, hT'⟩
        refine ⟨hlam'_le hc, ?_⟩
        have hc' : (c.1, c.2) ∈ lam' := hc
        change entry c.1 c.2 = i.1
        simp [entry, hc', hT']
    · ext j
      refine Fin.lastCases ?_ ?_ j
      · rw [uCount_def]
        have hfilter :
            (lam.cells.filter fun c ↦ T c.1 c.2 = k + (Fin.last ℓ : Fin (ℓ + 1)).1) =
              lam.cells \ lam'.cells := by
          ext c
          simp only [Finset.mem_filter, Finset.mem_sdiff, Fin.val_last]
          constructor
          · rintro ⟨hc, hT⟩
            refine ⟨hc, ?_⟩
            intro hc'
            have hT' := T'.entry_lt hc'
            have hc'' : (c.1, c.2) ∈ lam' := hc'
            change entry c.1 c.2 = k + ℓ at hT
            simp only [entry, hc'', ↓reduceIte] at hT
            omega
          · rintro ⟨hc, hnot⟩
            refine ⟨hc, ?_⟩
            have hnot' : (c.1, c.2) ∉ lam' := hnot
            have hc_lam : (c.1, c.2) ∈ lam := hc
            change entry c.1 c.2 = k + ℓ
            simp [entry, hnot', hc_lam]
        rw [hfilter, Finset.card_sdiff_of_subset hlam'_le]
        have h1 : lam.cells.card = lam.card := rfl
        have h2 : lam'.cells.card = lam'.card := rfl
        rw [h1, h2, hlam_card, hlam'_card]
        simp [m]
      · intro j'
        have hcast : uCount T' j' = b j'.castSucc :=
          congrArg (fun f : Fin ℓ → ℕ ↦ f j') hT'_u
        rw [← hcast, uCount_def, uCount_def]
        congr 1
        ext c
        simp only [Finset.mem_filter, Fin.val_castSucc]
        constructor
        · rintro ⟨hc, hT⟩
          have hmem_lam : (c.1, c.2) ∈ lam := hc
          change entry c.1 c.2 = k + j'.1 at hT
          dsimp [entry] at hT
          by_cases h1 : (c.1, c.2) ∈ lam'
          · simp only [h1, ↓reduceIte] at hT
            exact ⟨h1, hT⟩
          · simp only [h1, hmem_lam, ↓reduceIte] at hT
            exfalso; have := j'.2; omega
        · rintro ⟨hc, hT'⟩
          refine ⟨hlam'_le hc, ?_⟩
          have hc' : (c.1, c.2) ∈ lam' := hc
          change entry c.1 c.2 = k + j'.1
          simp [entry, hc', hT']

/-- Characterization of realizable `(k, ℓ)`-semistandard tableau contents on a hook shape:
a weight `(a, b)` is the content of some `T : SuperYoungTableau k ℓ lam` if and only if
`(a, b)` satisfies `SatisfiesJointHookInequalities k ℓ lam a b`. -/
theorem exists_superYoungTableau_iff_satisfiesJointHookInequalities {k ℓ : ℕ}
    {lam : YoungDiagram} (hlam : lam.IsHookPartition k ℓ)
    {a : Fin k → ℕ} {b : Fin ℓ → ℕ} :
    (∃ T : SuperYoungTableau k ℓ lam, tCount T = a ∧ uCount T = b) ↔
      SatisfiesJointHookInequalities k ℓ lam a b := by
  constructor
  · rintro ⟨T, rfl, rfl⟩
    exact SuperYoungTableau.satisfiesJointHookInequalities T
  · intro h
    let σ : Equiv.Perm (Fin k) := Tuple.sortDesc a
    let τ : Equiv.Perm (Fin ℓ) := Tuple.sortDesc b
    have ha : Antitone (a ∘ σ) := Tuple.antitone_sortDesc a
    have hb : Antitone (b ∘ τ) := Tuple.antitone_sortDesc b
    have hperm : SatisfiesJointHookInequalities k ℓ lam (a ∘ σ) (b ∘ τ) := h.perm σ τ
    obtain ⟨T', hT'_t, hT'_u⟩ := exists_superYoungTableau_of_antitone hlam ha hb hperm
    obtain ⟨T, hT_t, hT_u⟩ := exists_superYoungTableau_comp_perm T' σ.symm τ.symm
    refine ⟨T, ?_, ?_⟩
    · ext i
      rw [hT_t, hT'_t]
      simp
    · ext j
      rw [hT_u, hT'_u]
      simp

/-! ### Support of Supersymmetric and Ordinary Schur Polynomials -/

/-- A monomial exponent `u : Fin k ⊕ Fin ℓ →₀ ℕ` lies in the support of `superSchurPoly k ℓ R lam`
(over a characteristic-zero semiring `R`) if and only if its `(a, b)` components satisfy
`SatisfiesJointHookInequalities k ℓ lam a b`. -/
theorem mem_support_superSchurPoly_iff_satisfiesJointHookInequalities {k ℓ : ℕ}
    {R : Type*} [CommSemiring R] [CharZero R] {lam : YoungDiagram}
    (hlam : lam.IsHookPartition k ℓ) {u : Fin k ⊕ Fin ℓ →₀ ℕ} :
    u ∈ (superSchurPoly k ℓ R lam).support ↔
      SatisfiesJointHookInequalities k ℓ lam (fun i ↦ u (Sum.inl i)) (fun j ↦ u (Sum.inr j)) := by
  rw [mem_support_superSchurPoly_iff]
  have heq :
      (∃ T : SuperYoungTableau k ℓ lam, superWeight T = u) ↔
        ∃ T : SuperYoungTableau k ℓ lam,
          tCount T = (fun i ↦ u (Sum.inl i)) ∧ uCount T = (fun j ↦ u (Sum.inr j)) := by
    constructor
    · rintro ⟨T, rfl⟩
      refine ⟨T, ?_, ?_⟩ <;> ext x <;> simp [superWeight_inl, superWeight_inr]
    · rintro ⟨T, ht, hu⟩
      refine ⟨T, ?_⟩
      ext x
      rcases x with i | j
      · simpa [superWeight_inl] using congrFun ht i
      · simpa [superWeight_inr] using congrFun hu j
  rw [heq]
  exact exists_superYoungTableau_iff_satisfiesJointHookInequalities hlam

/-- The support of `superSchurPoly k ℓ R lam` equals the set of weights satisfying the joint
hook inequalities. -/
theorem support_superSchurPoly_eq {k ℓ : ℕ} {R : Type*} [CommSemiring R] [CharZero R]
    {lam : YoungDiagram} (hlam : lam.IsHookPartition k ℓ) :
    ((superSchurPoly k ℓ R lam).support : Set (Fin k ⊕ Fin ℓ →₀ ℕ)) =
      {u | SatisfiesJointHookInequalities k ℓ lam
        (fun i ↦ u (Sum.inl i)) (fun j ↦ u (Sum.inr j))} := by
  ext u
  exact mem_support_superSchurPoly_iff_satisfiesJointHookInequalities hlam

/-- The real exponent support of `superSchurPoly k ℓ R lam` is the `exponentCast` image of the
joint hook inequality weights. -/
theorem exponentSupport_superSchurPoly_eq {k ℓ : ℕ} {R : Type*} [CommSemiring R] [CharZero R]
    {lam : YoungDiagram} (hlam : lam.IsHookPartition k ℓ) :
    (superSchurPoly k ℓ R lam).exponentSupport =
      MvPolynomial.exponentCast ''
        {u : Fin k ⊕ Fin ℓ →₀ ℕ |
          SatisfiesJointHookInequalities k ℓ lam
            (fun i ↦ u (Sum.inl i)) (fun j ↦ u (Sum.inr j))} := by
  rw [MvPolynomial.exponentSupport_def, support_superSchurPoly_eq hlam]

/-- Rado's support characterization for the ordinary Schur polynomial `TauCeti.diagramSchurPoly`:
for `lam.colLen 0 ≤ k`, a weight `d : Fin k →₀ ℕ` lies in
`(TauCeti.diagramSchurPoly k R lam).support` if and only if every subset sum `∑ i ∈ I, d i` is at
most `∑ i ∈ Finset.range I.card, lam.rowLen i` and `∑ i, d i = lam.card`. -/
theorem mem_support_diagramSchurPoly_iff_forall_subset {k : ℕ} {R : Type*} [CommSemiring R]
    [CharZero R] {lam : YoungDiagram} (hlam : lam.colLen 0 ≤ k) {d : Fin k →₀ ℕ} :
    d ∈ (TauCeti.diagramSchurPoly k R lam).support ↔
      (∀ I : Finset (Fin k),
          ∑ i ∈ I, d i ≤ ∑ i ∈ Finset.range I.card, lam.rowLen i) ∧
        ∑ i, d i = lam.card := by
  have hhook : lam.IsHookPartition k 0 := YoungDiagram.isHookPartition_iff_colLen_le.mpr hlam
  have hmem :
      d ∈ (TauCeti.diagramSchurPoly k R lam).support ↔
        Finsupp.mapDomain Sum.inl d ∈ (superSchurPoly k 0 R lam).support := by
    rw [superSchurPoly_zero_right, MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff,
      MvPolynomial.coeff_rename_mapDomain Sum.inl Sum.inl_injective]
  rw [hmem, mem_support_superSchurPoly_iff_satisfiesJointHookInequalities hhook,
    satisfiesJointHookInequalities_iff]
  have hleft :
      (fun i : Fin k ↦ Finsupp.mapDomain (Sum.inl : Fin k → Fin k ⊕ Fin 0) d (Sum.inl i)) =
        (d : Fin k → ℕ) := by
    ext i
    exact Finsupp.mapDomain_apply_of_injective Sum.inl_injective d i
  have hright :
      (fun j : Fin 0 ↦ Finsupp.mapDomain (Sum.inl : Fin k → Fin k ⊕ Fin 0) d (Sum.inr j)) =
        Fin.elim0 := by
    ext j; exact j.elim0
  rw [hleft, hright]
  constructor
  · rintro ⟨hsub, hsum⟩
    refine ⟨fun I ↦ ?_, by simpa using hsum⟩
    have hI0 := hsub I ∅
    simpa [hookCap_zero_right] using hI0
  · rintro ⟨hsub, hsum⟩
    refine ⟨fun I J ↦ ?_, by simpa using hsum⟩
    have hJ0 : J = ∅ := by ext j; exact j.elim0
    subst hJ0
    simpa [hookCap_zero_right] using hsub I

/-- Initial-segment specialization of Rado's theorem for antitone weights `d : Fin k →₀ ℕ`. -/
theorem mem_support_diagramSchurPoly_iff_of_antitone {k : ℕ} {R : Type*} [CommSemiring R]
    [CharZero R] {lam : YoungDiagram} (hlam : lam.colLen 0 ≤ k) {d : Fin k →₀ ℕ}
    (hd : Antitone (d : Fin k → ℕ)) :
    d ∈ (TauCeti.diagramSchurPoly k R lam).support ↔
      (∀ r : Fin k,
          ∑ i with i ≤ r, d i ≤ ∑ i ∈ Finset.range ((r : ℕ) + 1), lam.rowLen i) ∧
        ∑ i, d i = lam.card := by
  rw [mem_support_diagramSchurPoly_iff_forall_subset hlam]
  constructor
  · rintro ⟨hsub, hsum⟩
    refine ⟨fun r ↦ ?_, hsum⟩
    let I : Finset (Fin k) := Finset.univ.filter (· ≤ r)
    have hI_card : I.card = (r : ℕ) + 1 := by
      have hbij : I.card = (Finset.range ((r : ℕ) + 1)).card := by
        refine Finset.card_bij (fun i _ ↦ (i : ℕ)) ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_filter] at hi
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp hi.2))
        · intro i₁ _ i₂ _ h; exact Fin.ext h
        · intro m hm
          have hm' : m < (r : ℕ) + 1 := Finset.mem_range.mp hm
          refine ⟨⟨m, lt_of_le_of_lt (Nat.le_of_lt_succ hm') r.2⟩, ?_, rfl⟩
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Fin.mk_le_mk.mpr (Nat.le_of_lt_succ hm')⟩
      simpa using hbij
    simpa [I, hI_card] using hsub I
  · rintro ⟨hpre, hsum⟩
    refine ⟨fun I ↦ ?_, hsum⟩
    by_cases hI : I.Nonempty
    · have hpos : 0 < I.card := Finset.card_pos.mpr hI
      have hcard_le : I.card ≤ k := by simpa using I.card_le_univ
      let r : Fin k := ⟨I.card - 1, by omega⟩
      have hr_succ : (r : ℕ) + 1 = I.card := by simp [r]; omega
      have hfilt :
          Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) < I.card) =
            Finset.univ.filter (· ≤ r) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val, r]
        omega
      have h1 := sum_le_sum_filter_lt_of_antitone hd I
      rw [hfilt] at h1
      have h2 := hpre r
      rw [hr_succ] at h2
      exact le_trans h1 h2
    · rw [Finset.not_nonempty_iff_eq_empty] at hI
      subst hI
      simp

end Papers.arxiv_2507_22528
