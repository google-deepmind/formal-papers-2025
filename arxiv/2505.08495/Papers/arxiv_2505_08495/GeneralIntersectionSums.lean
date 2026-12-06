module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ka Hin Leung, Ran Tao, Daohua Wang, Tao
   Zhang, "On lattice tilings of $\mathbb{Z}^n$ by limited magnitude error balls
   $\mathcal{B}(n,2,k_{1},k_{2})$ with $k_1>k_2$", arXiv:2505.08495,
   https://arxiv.org/abs/2505.08495. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_08495.GeneralMixedSums
public import Papers.arxiv_2505_08495.FiberBounds

/-!
# Section 5 Third-Term, Partition, and Pairwise Intersection Bounds for `𝓑(n, 2, k₁, k₂)`

This module formalizes Section 5 Lemmas 5.10–5.11, inequalities `(7)` and `(8)`, the Bonferroni
union bound, the partition upper bound on
`⋃_{(i, j) ∈ 𝒳} S(i, j)`, and the five pairwise `pairPowerSet` intersection bounds from
`arXiv:2505.08495v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_08495.two_mul_sum_ncard_le_biUnion_add_inter`:
  Bonferroni union bound for a finite family of sets.
* `Papers.arxiv_2505_08495.IsBallTilingSet.sum_third_idxX1_le`:
  guarded Lemma 5.10 (`\label{ld}`, `L876–909`) third-term `ψ` bound over `𝒳₁ × 𝒳₁` and `𝒳₁ × 𝒳₂`.
* `Papers.arxiv_2505_08495.IsBallTilingSet.sum_third_idxX1_literal_le`:
  literal Lemma 5.10 (`\label{ld}`, `L876–881`), unguarded third-term `ψ` bound over `𝒳₁ × 𝒳₁`
  and `𝒳₁ × 𝒳₂`.
* `Papers.arxiv_2505_08495.IsBallTilingSet.sum_third_idxX1_idxY_le`:
  Lemma 5.11 (`\label{le}`, `L912–926`), third-term `ψ` bound over `𝒳₁ × 𝒴`.
* `Papers.arxiv_2505_08495.IsBallTilingSet.sum_eq_idxX2_idxY_le`:
  inequality `(7)` (`\label{x1}`, `L939`), diagonal `i₂ = j₁` bound on `𝒳₂ × 𝒴`.
* `Papers.arxiv_2505_08495.IsBallTilingSet.sum_third_idxX2_idxY_le`:
  inequality `(8)` (`\label{x3}`, `L946`), third-term `ψ` bound on `𝒳₂ × 𝒴` for `i₂ ≠ j₁`.
* `Papers.arxiv_2505_08495.IsBallTilingSet.ncard_biUnion_idxX_le`:
  partition upper bound on `2 * |⋃_{(i, j) ∈ 𝒳} S(i, j)|`.
* `Papers.arxiv_2505_08495.IsBallTilingSet.inter_pairPowerSet_idxX1_idxY_le`,
  `Papers.arxiv_2505_08495.IsBallTilingSet.inter_pairPowerSet_idxX2_idxY_ne_le`,
  `Papers.arxiv_2505_08495.IsBallTilingSet.inter_pairPowerSet_idxX1_idxX1_le`,
  `Papers.arxiv_2505_08495.IsBallTilingSet.inter_pairPowerSet_idxX1_idxX2_le`,
  `Papers.arxiv_2505_08495.IsBallTilingSet.inter_pairPowerSet_idxX2_idxX2_le`:
  pairwise `pairPowerSet` intersection bounds on index blocks via Lemma 2.12.

## Source correspondence

* Section 5, Lemma 5.10 (`\label{ld}`, `L876–909`): `sum_third_idxX1_le`,
  `sum_third_idxX1_literal_le`.
* Section 5, Lemma 5.11 (`\label{le}`, `L912–926`): `sum_third_idxX1_idxY_le`.
* Section 5, Eq. `(7)` (`\label{x1}`, `L939`): `sum_eq_idxX2_idxY_le`.
* Section 5, Eq. `(8)` (`\label{x3}`, `L946`): `sum_third_idxX2_idxY_le`.
* Section 5, Bonferroni union, partition, and Lemma 2.12 pairwise bounds
  (`L646–661`, `L690–700`): `two_mul_sum_ncard_le_biUnion_add_inter`, `ncard_biUnion_idxX_le`,
  `inter_pairPowerSet_idxX1_idxY_le`, `inter_pairPowerSet_idxX2_idxY_ne_le`,
  `inter_pairPowerSet_idxX1_idxX1_le`, `inter_pairPowerSet_idxX1_idxX2_le`,
  `inter_pairPowerSet_idxX2_idxX2_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_08495

/-! ### 1. Bonferroni union bound -/

private theorem ncard_biUnion_le {α β : Type*} (s : Finset α) (F : α → Set β) :
    (⋃ a ∈ s, F a).ncard ≤ ∑ a ∈ s, (F a).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [show (⋃ x ∈ insert a s, F x) = F a ∪ ⋃ x ∈ s, F x by ext y; simp, Finset.sum_insert ha]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

/-- Bonferroni union bound: `2 ∑_{p ∈ s} |A p| ≤ 2 |⋃_{p ∈ s} A p| + ∑_{p ≠ q} |A p ∩ A q|`. -/
theorem two_mul_sum_ncard_le_biUnion_add_inter {α β : Type*} [DecidableEq α] [Finite β]
    (s : Finset α) (A : α → Set β) :
    2 * ∑ p ∈ s, (A p).ncard ≤
      2 * (⋃ p ∈ s, A p).ncard +
        ∑ p ∈ s, ∑ q ∈ s.filter (fun q ↦ q ≠ p), (A p ∩ A q).ncard := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hunion_eq : (⋃ p ∈ insert a s, A p) = A a ∪ ⋃ p ∈ s, A p := by ext y; simp
    have hinter_eq : A a ∩ (⋃ p ∈ s, A p) = ⋃ q ∈ s, (A a ∩ A q) := by ext y; simp
    have hmod := Set.ncard_union_add_ncard_inter (A a) (⋃ p ∈ s, A p)
      (Set.toFinite _) (Set.toFinite _)
    have hsub : (A a ∩ ⋃ p ∈ s, A p).ncard ≤ ∑ q ∈ s, (A a ∩ A q).ncard := by
      rw [hinter_eq]; exact ncard_biUnion_le s (fun q ↦ A a ∩ A q)
    have hstep1 : 2 * (A a).ncard + 2 * (⋃ p ∈ s, A p).ncard ≤
        2 * (⋃ p ∈ insert a s, A p).ncard +
          (∑ q ∈ s, (A a ∩ A q).ncard + ∑ q ∈ s, (A q ∩ A a).ncard) := by
      rw [hunion_eq]
      have hcomm : ∑ q ∈ s, (A q ∩ A a).ncard = ∑ q ∈ s, (A a ∩ A q).ncard :=
        Finset.sum_congr rfl fun q _ ↦ by rw [Set.inter_comm]
      omega
    have hfilt_a : (insert a s).filter (fun q ↦ q ≠ a) = s := by
      ext q; simp only [Finset.mem_filter, Finset.mem_insert, ne_eq]
      exact ⟨fun ⟨h1, hne⟩ ↦ h1.elim (absurd · hne) id,
        fun hq ↦ ⟨Or.inr hq, fun hEq ↦ ha (hEq ▸ hq)⟩⟩
    have hfilt_q : ∀ q ∈ s, (insert a s).filter (fun r ↦ r ≠ q) =
        insert a (s.filter (fun r ↦ r ≠ q)) := by
      intro q hq; ext r; simp only [Finset.mem_filter, Finset.mem_insert, ne_eq]
      constructor
      · rintro ⟨rfl | hr, hne⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hr, hne⟩
      · rintro (rfl | ⟨hr, hne⟩)
        · exact ⟨Or.inl rfl, fun hEq ↦ ha (hEq ▸ hq)⟩
        · exact ⟨Or.inr hr, hne⟩
    have hinner :
        ∑ q ∈ s, ∑ r ∈ (insert a s).filter (fun r ↦ r ≠ q), (A q ∩ A r).ncard =
        ∑ q ∈ s, ((A q ∩ A a).ncard +
          ∑ r ∈ s.filter (fun r ↦ r ≠ q), (A q ∩ A r).ncard) :=
      Finset.sum_congr rfl fun q hq ↦ by
        rw [hfilt_q q hq, Finset.sum_insert (fun hm ↦ ha (Finset.mem_filter.mp hm).1)]
    have hsum_ins :
        ∑ p ∈ insert a s, ∑ q ∈ (insert a s).filter (fun q ↦ q ≠ p), (A p ∩ A q).ncard =
        (∑ q ∈ s, (A a ∩ A q).ncard + ∑ q ∈ s, (A q ∩ A a).ncard) +
          ∑ p ∈ s, ∑ q ∈ s.filter (fun q ↦ q ≠ p), (A p ∩ A q).ncard := by
      rw [Finset.sum_insert ha, hfilt_a, hinner, Finset.sum_add_distrib]
      ring
    rw [Finset.sum_insert ha, Nat.mul_add, hsum_ins]
    omega

namespace IsBallTilingSet

section CommGroup

variable {k₁ k₂ M : ℕ} {G : Type*} [CommGroup G] {T : Set G}

/-! ### 2. Third-term and diagonal `𝒳₂ × 𝒴` intersection sums -/

/-- Guarded Lemma 5.10 (`\label{ld}`, `L876–909`): third-term `ψ(j₁ - i₂, j₂ - i₁)` bound
over `𝒳₁ × 𝒳₁` and `𝒳₁ × 𝒳₂`. -/
theorem sum_third_idxX1_le (h : IsBallTilingSet k₁ k₂ T)
    (hk : k₂ ≤ k₁) (hM : M ≤ k₁ - k₂) :
    (∑ p ∈ idxX1 k₁ k₂,
      ∑ q ∈ (idxX1 k₁ k₂).filter (fun q ↦ q ≠ p ∧ q.2 - p.1 ≤ p.2 - q.1),
        if (k₁ : ℤ) + (k₂ : ℤ) + 1 ≤ p.2 - q.1 then
          psiPow T (p.2 - q.1) (q.2 - p.1) else 0) +
    (∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ idxX2 k₂ M,
      if (k₁ : ℤ) + (k₂ : ℤ) + 1 ≤ p.2 - q.1 then
        psiPow T (p.2 - q.1) (q.2 - p.1) else 0) ≤
      ((k₁ - k₂) * (k₁ - k₂ + 1) / 2) * (k₁ - k₂) * T.ncard := by
  let L := Finset.Icc ((k₁ : ℤ) + (k₂ : ℤ) + 1) (2 * (k₁ : ℤ))
  let A := Finset.Icc ((k₂ : ℤ) + 1) (k₁ : ℤ)
  let B := puncturedIcc (-(k₂ : ℤ)) (k₂ : ℤ)
  let I := puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)
  let P : (ℤ × ℤ) × (ℤ × ℤ) → Prop :=
    fun x ↦ (k₁ : ℤ) + (k₂ : ℤ) + 1 ≤ x.1.1 + x.1.2 ∧ x.2.1 + x.2.2 ≤ (k₁ : ℤ) + (k₂ : ℤ)
  have h1 :
      ∑ p ∈ idxX1 k₁ k₂,
        ∑ q ∈ (idxX1 k₁ k₂).filter (fun q ↦ q ≠ p ∧ q.2 - p.1 ≤ p.2 - q.1),
          (if (k₁ : ℤ) + (k₂ : ℤ) + 1 ≤ p.2 - q.1 then
            psiPow T (p.2 - q.1) (q.2 - p.1) else 0) ≤
      ∑ x ∈ ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter P, psiPow T (x.1.1 + x.1.2) (x.2.1 + x.2.2) := by
    simp_rw [Finset.sum_filter]; rw [← Finset.sum_product']
    refine sum_le_sum_of_injOn_filter (idxX1 k₁ k₂ ×ˢ idxX1 k₁ k₂) _
      (fun u ↦ u.2 ≠ u.1 ∧ u.2.2 - u.1.1 ≤ u.1.2 - u.2.1 ∧
        (k₁ : ℤ) + (k₂ : ℤ) + 1 ≤ u.1.2 - u.2.1)
      (fun u ↦ ((u.1.2, -u.2.1), (u.2.2, -u.1.1))) _ _
      (fun u _ hP ↦ by
        split_ifs with h1 h2
        · exact absurd ⟨h1.1, h1.2, h2⟩ hP
        · rfl
        · rfl)
      (fun u hu hP ↦ by
        simp only [A, idxX1_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hu hP ⊢
        omega)
      (fun u _ v _ heq ↦ by
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext (Prod.ext (by omega) heq.1.1) (Prod.ext (by omega) heq.2.1))
      (fun u hu hP ↦ by
        dsimp only [P]
        have hne_c : u.2.1 ≠ u.1.1 ∨ u.2.2 ≠ u.1.2 := by
          by_contra hall; push Not at hall
          exact hP.1 (Prod.ext hall.1 hall.2)
        have hlt : (k₁ : ℤ) + (k₂ : ℤ) + 1 ≤ u.1.2 + -u.2.1 ∧
            u.2.2 + -u.1.1 ≤ (k₁ : ℤ) + (k₂ : ℤ) := by
          simp only [idxX1_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hu
          omega
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hP.1, hP.2.1⟩ h,
          ite_eq_left_iff.mpr fun h ↦ absurd hP.2.2 h,
          ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
        ring_nf; exact le_rfl)
  have h2 :
      ∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ idxX2 k₂ M,
        (if (k₁ : ℤ) + (k₂ : ℤ) + 1 ≤ p.2 - q.1 then
          psiPow T (p.2 - q.1) (q.2 - p.1) else 0) ≤
      ∑ x ∈ ((A ×ˢ A) ×ˢ (B ×ˢ A)).filter P, psiPow T (x.1.1 + x.1.2) (x.2.1 + x.2.2) := by
    rw [← Finset.sum_product']
    refine sum_le_sum_of_injOn_filter (idxX1 k₁ k₂ ×ˢ idxX2 k₂ M) _
      (fun u ↦ (k₁ : ℤ) + (k₂ : ℤ) + 1 ≤ u.1.2 - u.2.1)
      (fun u ↦ ((u.1.2, -u.2.1), (u.2.2, -u.1.1))) _ _
      (fun _ _ hP ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hP)
      (fun u hu hP ↦ by
        simp only [P, A, B, idxX1_def, idxX2_def, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Icc, mem_puncturedIcc] at hu hP ⊢; omega)
      (fun u _ v _ heq ↦ by
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext (Prod.ext (by omega) heq.1.1) (Prod.ext (by omega) heq.2.1))
      (fun _ _ hP ↦ by
        dsimp only [P]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hP h]; ring_nf; exact le_rfl)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [A, B, Finset.mem_Icc, mem_puncturedIcc] at hx1 hx2; omega
  have hunion : A ∪ B = I := by
    ext x; simp only [A, B, I, Finset.mem_union, Finset.mem_Icc, mem_puncturedIcc]; omega
  let IA := (I ×ˢ A).filter fun r : ℤ × ℤ ↦ r.1 + r.2 ≤ (k₁ : ℤ) + (k₂ : ℤ)
  let P1 : (ℤ × ℤ) × (ℤ × ℤ) → Prop := fun x ↦ (k₁ : ℤ) + (k₂ : ℤ) + 1 ≤ x.1.1 + x.1.2
  have hcomb :
      ∑ x ∈ ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter P, psiPow T (x.1.1 + x.1.2) (x.2.1 + x.2.2) +
      ∑ x ∈ ((A ×ˢ A) ×ˢ (B ×ˢ A)).filter P, psiPow T (x.1.1 + x.1.2) (x.2.1 + x.2.2) ≤
      ∑ x ∈ ((A ×ˢ A) ×ˢ IA).filter P1, psiPow T (x.1.1 + x.1.2) (x.2.1 + x.2.2) := by
    have hdisjU : Disjoint (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter P)
        (((A ×ˢ A) ×ˢ (B ×ˢ A)).filter P) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_product] at hx1 hx2
      exact Finset.disjoint_left.mp hdisj hx1.1.2.1 hx2.1.2.1
    rw [← Finset.sum_union hdisjU]
    refine Finset.sum_le_sum_of_subset fun x hx ↦ ?_
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · simp only [IA, P1, P, Finset.mem_filter, Finset.mem_product] at hx1 ⊢
      exact ⟨⟨⟨hx1.1.1.1, hx1.1.1.2⟩,
        ⟨hunion ▸ Finset.mem_union_left _ hx1.1.2.1, hx1.1.2.2⟩, hx1.2.2⟩, hx1.2.1⟩
    · simp only [IA, P1, P, Finset.mem_filter, Finset.mem_product] at hx2 ⊢
      exact ⟨⟨⟨hx2.1.1.1, hx2.1.1.2⟩,
        ⟨hunion ▸ Finset.mem_union_right _ hx2.1.2.1, hx2.1.2.2⟩, hx2.2.2⟩, hx2.2.1⟩
  refine (Nat.add_le_add h1 h2).trans (hcomb.trans ((sum_pairOp_mul_le A A IA L
    (fun p ↦ p.1 + p.2) P1 (fun x hx hP ↦ by
      simp only [A, L, P1, Finset.mem_product, Finset.mem_Icc] at hx hP ⊢; omega)
    (fun ℓ r ↦ psiPow T ℓ (r.1 + r.2))).trans ?_))
  have hinner : ∀ ℓ : ℤ, ∑ r ∈ IA, psiPow T ℓ (r.1 + r.2) ≤ (k₁ - k₂) * T.ncard := fun ℓ ↦ by
    let AI := (A ×ˢ I).filter fun q : ℤ × ℤ ↦ q.1 + q.2 ≤ (k₁ : ℤ) + (k₂ : ℤ)
    refine (sum_le_sum_of_injOn IA AI (fun r ↦ (r.2, r.1))
      (fun r ↦ psiPow T ℓ (r.1 + r.2)) (fun r ↦ psiPow T ℓ (r.1 + r.2))
      (fun r hr ↦ by
        simp only [IA, AI, Finset.mem_filter, Finset.mem_product] at hr ⊢
        exact ⟨⟨hr.1.2, hr.1.1⟩, by omega⟩)
      (fun _ _ _ _ heq ↦ Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1)
      (fun _ _ ↦ by dsimp only; rw [add_comm])).trans ?_
    simp_rw [AI, Finset.sum_filter]; rw [Finset.sum_product]
    refine (Finset.sum_le_sum (g := fun _ ↦ T.ncard) fun a ha ↦ ?_).trans ?_
    · rw [← Finset.sum_filter]
      refine (sum_le_sum_of_injOn (I.filter fun j : ℤ ↦ a + j ≤ (k₁ : ℤ) + (k₂ : ℤ))
        (Finset.Icc 0 ((k₁ : ℤ) + (k₂ : ℤ))) (fun j ↦ a + j)
        (fun j ↦ psiPow T ℓ (a + j)) (fun m ↦ psiPow T ℓ m)
        (fun j hj ↦ by
          simp only [I, A, Finset.mem_filter, Finset.mem_Icc, mem_puncturedIcc] at ha hj ⊢
          omega)
        (fun _ _ _ _ heq ↦ add_left_cancel heq) (fun _ _ ↦ le_rfl)).trans ?_
      have h0 : -((k₁ : ℤ) + (k₂ : ℤ)) ≤ (0 : ℤ) := by omega
      simpa using h.sum_psiPow_le hk ℓ h0 le_rfl
    · rw [Finset.sum_const, smul_eq_mul]
      have hAcard : A.card = k₁ - k₂ := by dsimp only [A]; rw [Int.card_Icc]; omega
      rw [hAcard]
  refine (Finset.sum_le_sum fun ℓ _ ↦ Nat.mul_le_mul_left _ (hinner ℓ)).trans ?_
  simp_rw [← mul_assoc]; rw [← Finset.sum_mul, ← Finset.sum_mul]
  dsimp only [L, A]
  simp_rw [← countC1_def]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (sum_countC1_hi_eq hk).le)

private theorem two_mul_sum_range_id (n : ℕ) : 2 * ∑ i ∈ Finset.range n, i = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    cases m with
    | zero => simp
    | succ k => simp; ring

private theorem sum_three_mul_id_mul_pred (d : ℕ) :
    ∑ a ∈ Finset.range d, 3 * (a * (a - 1)) = d * (d - 1) * (d - 2) := by
  induction d with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases n with _ | _ | k
    · simp
    · simp
    · simp; ring

private theorem six_mul_sum_range_succ_mul_sub (m : ℕ) :
    6 * ∑ i ∈ Finset.range m, (i + 1) * (m - i) = m * (m + 1) * (m + 2) := by
  induction m with
  | zero => simp
  | succ n ih =>
    have hsplit : ∑ i ∈ Finset.range (n + 1), (i + 1) * (n + 1 - i) =
        (∑ i ∈ Finset.range n, (i + 1) * (n - i)) + ∑ i ∈ Finset.range (n + 1), (i + 1) := by
      rw [Finset.sum_range_succ (fun i ↦ (i + 1) * (n + 1 - i)) n,
        show n + 1 - n = 1 by omega, mul_one, Finset.sum_range_succ (fun i ↦ i + 1) n]
      have h1 : ∑ i ∈ Finset.range n, (i + 1) * (n + 1 - i) =
          ∑ i ∈ Finset.range n, (i + 1) * (n - i) + ∑ i ∈ Finset.range n, (i + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hin : i < n := Finset.mem_range.mp hi
        rw [show n + 1 - i = (n - i) + 1 by omega, mul_add, mul_one]
      rw [h1, add_assoc]
    have htri : 2 * ∑ i ∈ Finset.range (n + 1), (i + 1) = (n + 1) * (n + 2) := by
      have h := two_mul_sum_range_id (n + 2)
      rw [Finset.sum_range_succ' (fun i ↦ i) (n + 1), add_zero,
        show n + 2 - 1 = n + 1 by omega] at h
      rw [h, mul_comm]
    calc 6 * ∑ i ∈ Finset.range (n + 1), (i + 1) * (n + 1 - i)
        = 6 * ∑ i ∈ Finset.range n, (i + 1) * (n - i) +
            3 * (2 * ∑ i ∈ Finset.range (n + 1), (i + 1)) := by omega
      _ = (n + 1) * (n + 2) * (n + 3) := by rw [ih, htri]; ring

private theorem cubic_sum_le_three_mul_sq_mul_succ (d : ℕ) :
    d * (d + 1) * (d + 2) + d * (d - 1) * (d - 2) + (d - 1) * d * (d + 1) ≤
      3 * d ^ 2 * (d + 1) := by
  rcases d with _ | _ | m
  · simp
  · decide
  · rw [show (m + 2) - 1 = m + 1 by omega, show (m + 2) - 2 = m by omega]
    have hdiff : 3 * (m + 2) ^ 2 * ((m + 2) + 1) =
        ((m + 2) * ((m + 2) + 1) * ((m + 2) + 2) + (m + 2) * (m + 1) * m +
          (m + 1) * (m + 2) * ((m + 2) + 1)) + (3 * m ^ 2 + 9 * m + 6) := by ring
    rw [hdiff]
    exact Nat.le_add_right _ _

private theorem sum_prod_swap_eq {α : Type*} (s : Finset α) (f : α × α → ℕ) :
    ∑ u ∈ s ×ˢ s, f (u.2, u.1) = ∑ u ∈ s ×ˢ s, f u :=
  Finset.sum_bij (fun u _ ↦ (u.2, u.1))
    (fun _ hu ↦ Finset.mem_product.mpr
      ⟨(Finset.mem_product.mp hu).2, (Finset.mem_product.mp hu).1⟩)
    (fun _ _ _ _ heq ↦ Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1)
    (fun u hu ↦ ⟨(u.2, u.1), Finset.mem_product.mpr
      ⟨(Finset.mem_product.mp hu).2, (Finset.mem_product.mp hu).1⟩, rfl⟩)
    (fun _ _ ↦ rfl)

private theorem psiPow_eq_zero_of_nonneg_le (h : IsBallTilingSet k₁ k₂ T) (hk : k₂ ≤ k₁)
    {a b : ℤ} (ha0 : 0 ≤ a) (ha : a ≤ (k₁ : ℤ) + (k₂ : ℤ))
    (hb0 : 0 ≤ b) (hb : b ≤ (k₁ : ℤ) + (k₂ : ℤ)) (hab : a ≠ b) :
    psiPow T a b = 0 := by
  have hemp : {t ∈ T | t ^ a ∈ powerSet T b} = ∅ := by
    ext t; simp only [Set.mem_sep_iff, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun ht hmem ↦ Set.disjoint_left.mp
      (h.disjoint_powerSet_of_sub_le hk (i := 0) (by omega) le_rfl
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hab)
      ⟨t, ht, rfl⟩ hmem
  rw [psiPow_def, hemp, Set.ncard_empty]

private theorem psiPow_le_swap_of_pos_le (h : IsBallTilingSet k₁ k₂ T) {a b : ℤ}
    (ha1 : 1 ≤ a) (ha2 : a ≤ (k₁ : ℤ) + (k₂ : ℤ)) :
    psiPow T a b ≤ psiPow T b a := by
  rw [psiPow_def, psiPow_def]
  let S₁ : Set G := {t ∈ T | t ^ a ∈ powerSet T b}
  let S₂ : Set G := {s ∈ T | s ^ b ∈ powerSet T a}
  have hS₂ : S₂.Finite := h.finite_set.subset fun _ hs ↦ hs.1
  have hinj : Set.InjOn (fun t : G ↦ t ^ a) S₁ :=
    (h.injOn_zpow_of_pos_le_sum ha1 ha2).mono fun _ ht ↦ ht.1
  have hsub : (fun t : G ↦ t ^ a) '' S₁ ⊆ (fun s : G ↦ s ^ b) '' S₂ := by
    rintro _ ⟨t, ⟨ht, hmem⟩, rfl⟩
    obtain ⟨s, hs, hst⟩ := mem_powerSet.mp hmem
    exact ⟨s, ⟨hs, mem_powerSet.mpr ⟨t, ht, hst.symm⟩⟩, hst⟩
  calc S₁.ncard
      = ((fun t : G ↦ t ^ a) '' S₁).ncard := hinj.ncard_image.symm
    _ ≤ ((fun s : G ↦ s ^ b) '' S₂).ncard := Set.ncard_le_ncard hsub (hS₂.image _)
    _ ≤ S₂.ncard := Set.ncard_image_le hS₂

private theorem six_mul_off_idxX1_le (h : IsBallTilingSet k₁ k₂ T)
    (hk : k₂ ≤ k₁) (hM : M ≤ k₁ - k₂) :
    3 * ((∑ p ∈ idxX1 k₁ k₂,
        ∑ q ∈ (idxX1 k₁ k₂).filter (fun q ↦ q ≠ p ∧ p.2 - q.1 ≠ q.2 - p.1),
          psiPow T (p.2 - q.1) (q.2 - p.1)) +
      2 * ∑ p ∈ idxX1 k₁ k₂,
        ∑ q ∈ (idxX2 k₂ M).filter (fun q ↦ p.2 - q.1 ≠ q.2 - p.1),
          psiPow T (p.2 - q.1) (q.2 - p.1)) ≤
      (k₁ - k₂) * (k₁ - k₂ + 1) * (k₁ - k₂ + 2) * T.ncard := by
  have hk_int : (k₂ : ℤ) ≤ (k₁ : ℤ) := Int.ofNat_le.mpr hk
  have hM_int : (M : ℤ) ≤ (k₁ : ℤ) - (k₂ : ℤ) := by omega
  let Q1 : (ℤ × ℤ) × (ℤ × ℤ) → Prop :=
    fun u ↦ u.2 ≠ u.1 ∧ u.2.2 - u.1.1 < u.1.2 - u.2.1 ∧
      (k₁ : ℤ) + (k₂ : ℤ) + 1 ≤ u.1.2 - u.2.1
  let S1 := (idxX1 k₁ k₂ ×ˢ idxX1 k₁ k₂).filter Q1
  let S2 := (idxX1 k₁ k₂ ×ˢ idxX2 k₂ M).filter
    fun u ↦ (k₁ : ℤ) + (k₂ : ℤ) + 1 ≤ u.1.2 - u.2.1
  set s1 := ∑ u ∈ S1, psiPow T (u.1.2 - u.2.1) (u.2.2 - u.1.1)
  set s2 := ∑ u ∈ S2, psiPow T (u.1.2 - u.2.1) (u.2.2 - u.1.1)
  have hX1_off :
      ∑ p ∈ idxX1 k₁ k₂,
        ∑ q ∈ (idxX1 k₁ k₂).filter (fun q ↦ q ≠ p ∧ p.2 - q.1 ≠ q.2 - p.1),
          psiPow T (p.2 - q.1) (q.2 - p.1) ≤ 2 * s1 := by
    simp_rw [Finset.sum_filter]; rw [← Finset.sum_product']
    have hpt : ∀ u ∈ idxX1 k₁ k₂ ×ˢ idxX1 k₁ k₂,
        (if u.2 ≠ u.1 ∧ u.1.2 - u.2.1 ≠ u.2.2 - u.1.1 then
          psiPow T (u.1.2 - u.2.1) (u.2.2 - u.1.1) else 0) ≤
        (if Q1 u then psiPow T (u.1.2 - u.2.1) (u.2.2 - u.1.1) else 0) +
        (if Q1 (u.2, u.1) then psiPow T (u.2.2 - u.1.1) (u.1.2 - u.2.1) else 0) := by
      intro u hu
      simp only [idxX1_def, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc] at hu
      by_cases hcond : u.2 ≠ u.1 ∧ u.1.2 - u.2.1 ≠ u.2.2 - u.1.1
      · rw [ite_eq_left_iff.mpr fun h' ↦ absurd hcond h']
        rcases lt_or_gt_of_ne hcond.2 with hlt | hgt
        · have hQ1_false : ¬ Q1 u := fun hq ↦ by dsimp only [Q1] at hq; omega
          rw [ite_eq_right_iff.mpr fun hq ↦ absurd hq hQ1_false, zero_add]
          by_cases hhi : (k₁ : ℤ) + (k₂ : ℤ) + 1 ≤ u.2.2 - u.1.1
          · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd ⟨hcond.1.symm, hlt, hhi⟩ h')]
            exact psiPow_le_swap_of_pos_le h (by omega) (by omega)
          · rw [psiPow_eq_zero_of_nonneg_le h hk (by omega) (by omega) (by omega) (by omega)
              hcond.2]
            exact Nat.zero_le _
        · have hQ1_swap : ¬ Q1 (u.2, u.1) := fun hq ↦ by dsimp only [Q1] at hq; omega
          rw [ite_eq_right_iff.mpr fun hq ↦ absurd hq hQ1_swap, add_zero]
          by_cases hhi : (k₁ : ℤ) + (k₂ : ℤ) + 1 ≤ u.1.2 - u.2.1
          · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd ⟨hcond.1, hgt, hhi⟩ h')]
          · rw [psiPow_eq_zero_of_nonneg_le h hk (by omega) (by omega) (by omega) (by omega)
              hcond.2]
            exact Nat.zero_le _
      · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hcond]; exact Nat.zero_le _
    refine (Finset.sum_le_sum hpt).trans ?_
    dsimp only [s1, S1]
    rw [Finset.sum_add_distrib, sum_prod_swap_eq (idxX1 k₁ k₂)
      (fun u ↦ if Q1 u then psiPow T (u.1.2 - u.2.1) (u.2.2 - u.1.1) else 0),
      ← two_mul, ← Finset.sum_filter]
  have hX12_off :
      ∑ p ∈ idxX1 k₁ k₂,
        ∑ q ∈ (idxX2 k₂ M).filter (fun q ↦ p.2 - q.1 ≠ q.2 - p.1),
          psiPow T (p.2 - q.1) (q.2 - p.1) ≤ s2 := by
    dsimp only [s2, S2]
    simp_rw [Finset.sum_filter]; rw [← Finset.sum_product']
    refine Finset.sum_le_sum fun u hu ↦ ?_
    simp only [idxX1_def, idxX2_def, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc,
      mem_puncturedIcc] at hu
    by_cases hne : u.1.2 - u.2.1 ≠ u.2.2 - u.1.1
    · rw [ite_eq_left_iff.mpr fun h' ↦ absurd hne h']
      by_cases hhi : (k₁ : ℤ) + (k₂ : ℤ) + 1 ≤ u.1.2 - u.2.1
      · rw [ite_eq_left_iff.mpr fun h' ↦ absurd hhi h']
      · rw [psiPow_eq_zero_of_nonneg_le h hk (by omega) (by omega) (by omega) (by omega) hne]
        exact Nat.zero_le _
    · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hne]; exact Nat.zero_le _
  let A := Finset.Icc ((k₂ : ℤ) + 1) (k₁ : ℤ)
  let I := puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)
  let Toff := ((A ×ˢ A) ×ˢ A).filter fun t : (ℤ × ℤ) × ℤ ↦
    (k₁ : ℤ) + (k₂ : ℤ) + 1 ≤ t.1.1 + t.1.2 ∧ t.1.1 + t.2 ≤ (k₁ : ℤ) + (k₂ : ℤ) + 1
  let Target := (Toff ×ˢ I).filter fun q : ((ℤ × ℤ) × ℤ) × ℤ ↦
    q.2 + q.1.2 ≤ (k₁ : ℤ) + (k₂ : ℤ)
  let φ : (ℤ × ℤ) × (ℤ × ℤ) → ((ℤ × ℤ) × ℤ) × ℤ :=
    fun u ↦ (((u.1.2, -u.2.1), -u.1.1), u.2.2)
  have hφ_inj : ∀ u₁ u₂, φ u₁ = φ u₂ → u₁ = u₂ := by
    rintro ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩ ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩ heq
    simp only [φ, Prod.mk.injEq, neg_inj] at heq; rcases heq with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; rfl
  have hS1_le : s1 ≤
      ∑ q ∈ Target.filter (fun q ↦ q.2 ∈ A), psiPow T (q.1.1.1 + q.1.1.2) (q.2 + q.1.2) :=
    sum_le_sum_of_injOn S1 _ φ _ _ (fun u hu ↦ by
      dsimp only [S1, Q1, Target, Toff, A, I, φ] at hu ⊢
      simp only [idxX1_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        mem_puncturedIcc] at hu ⊢; omega)
      (fun u₁ _ u₂ _ ↦ hφ_inj u₁ u₂) (fun u _ ↦ by dsimp only [φ]; ring_nf; exact le_rfl)
  have hS2_le : s2 ≤
      ∑ q ∈ Target.filter (fun q ↦ ¬ (q.2 ∈ A)), psiPow T (q.1.1.1 + q.1.1.2) (q.2 + q.1.2) :=
    sum_le_sum_of_injOn S2 _ φ _ _ (fun u hu ↦ by
      dsimp only [S2, Target, Toff, A, I, φ] at hu ⊢
      simp only [idxX1_def, idxX2_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        mem_puncturedIcc] at hu ⊢; omega)
      (fun u₁ _ u₂ _ ↦ hφ_inj u₁ u₂) (fun u _ ↦ by dsimp only [φ]; ring_nf; exact le_rfl)
  have hTarget_le : ∑ q ∈ Target, psiPow T (q.1.1.1 + q.1.1.2) (q.2 + q.1.2) ≤
      Toff.card * T.ncard := by
    simp_rw [Target, Finset.sum_filter]; rw [Finset.sum_product]; simp_rw [← Finset.sum_filter]
    refine (Finset.sum_le_sum (g := fun _ ↦ T.ncard) fun t ht ↦ ?_).trans
      (by rw [Finset.sum_const, smul_eq_mul])
    have htA' := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).2
    exact (sum_le_sum_of_injOn (I.filter fun w : ℤ ↦ w + t.2 ≤ (k₁ : ℤ) + (k₂ : ℤ))
      (Finset.Icc 0 ((k₁ : ℤ) + (k₂ : ℤ))) (fun w ↦ w + t.2) _ (fun m ↦ psiPow T (t.1.1 + t.1.2) m)
      (fun w hw ↦ by
        dsimp only [I] at hw
        simp only [Finset.mem_filter, Finset.mem_Icc, mem_puncturedIcc] at hw ⊢; omega)
      (fun _ _ _ _ ↦ add_right_cancel) (fun _ _ ↦ le_rfl)).trans
      (by simpa using h.sum_psiPow_le hk (t.1.1 + t.1.2) (i := 0) (by omega) le_rfl)
  let OffSigma : ℕ → Finset (Σ _ : ℕ, ℕ × ℕ) :=
    fun d ↦ (Finset.range d).sigma fun b ↦ Finset.Ico (d - 1 - b) d ×ˢ Finset.range (d - b)
  have hToff_card : Toff.card ≤ (OffSigma (k₁ - k₂)).card := by
    refine Finset.card_le_card_of_injOn
      (fun t ↦ ⟨(t.1.1 - ((k₂ : ℤ) + 1)).toNat,
        ((t.1.2 - ((k₂ : ℤ) + 1)).toNat, (t.2 - ((k₂ : ℤ) + 1)).toNat)⟩)
      (fun t ht ↦ by
        dsimp only [Toff, OffSigma, A] at ht ⊢
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at ht ⊢; omega)
      (fun t₁ ht₁ t₂ ht₂ heq ↦ by
        dsimp only [Toff, A] at ht₁ ht₂
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Icc] at ht₁ ht₂
        have hb := congr_arg Sigma.fst heq
        obtain ⟨hby, hbz⟩ := Prod.ext_iff.mp (eq_of_heq (Sigma.ext_iff.mp heq).2)
        dsimp only at hb hby hbz; exact Prod.ext (Prod.ext (by omega) (by omega)) (by omega))
  have hS12 : s1 + s2 ≤ Toff.card * T.ncard :=
    ((Nat.add_le_add hS1_le hS2_le).trans_eq
      (Finset.sum_filter_add_sum_filter_not Target (fun q ↦ q.2 ∈ A) _)).trans hTarget_le
  calc 3 * ((∑ p ∈ idxX1 k₁ k₂,
          ∑ q ∈ (idxX1 k₁ k₂).filter (fun q ↦ q ≠ p ∧ p.2 - q.1 ≠ q.2 - p.1),
            psiPow T (p.2 - q.1) (q.2 - p.1)) +
        2 * ∑ p ∈ idxX1 k₁ k₂,
          ∑ q ∈ (idxX2 k₂ M).filter (fun q ↦ p.2 - q.1 ≠ q.2 - p.1),
            psiPow T (p.2 - q.1) (q.2 - p.1))
      ≤ 3 * (2 * s1 + 2 * s2) :=
          Nat.mul_le_mul_left 3 (Nat.add_le_add hX1_off (Nat.mul_le_mul_left 2 hX12_off))
    _ = 6 * (s1 + s2) := by ring
    _ ≤ 6 * (Toff.card * T.ncard) := Nat.mul_le_mul_left 6 hS12
    _ ≤ 6 * ((OffSigma (k₁ - k₂)).card * T.ncard) :=
        Nat.mul_le_mul_left 6 (Nat.mul_le_mul_right _ hToff_card)
    _ = (k₁ - k₂) * (k₁ - k₂ + 1) * (k₁ - k₂ + 2) * T.ncard := by
        have hOff : (OffSigma (k₁ - k₂)).card =
            ∑ b ∈ Finset.range (k₁ - k₂), (b + 1) * (k₁ - k₂ - b) := by
          dsimp only [OffSigma]; rw [Finset.card_sigma]
          refine Finset.sum_congr rfl fun b hb ↦ ?_
          have hbd := Finset.mem_range.mp hb
          rw [Finset.card_product, Nat.card_Ico, Finset.card_range]; congr 1; omega
        rw [← mul_assoc, hOff, six_mul_sum_range_succ_mul_sub]

private theorem three_mul_diag_idxX1_le (h : IsBallTilingSet k₁ k₂ T) (hk : k₂ ≤ k₁) :
    3 * ∑ p ∈ idxX1 k₁ k₂,
      ∑ q ∈ (idxX1 k₁ k₂).filter (fun q ↦ q ≠ p ∧ p.2 - q.1 = q.2 - p.1),
        psiPow T (p.2 - q.1) (q.2 - p.1) ≤
      (k₁ - k₂) * (k₁ - k₂ - 1) * (k₁ - k₂ - 2) * T.ncard := by
  have hk_int : (k₂ : ℤ) ≤ (k₁ : ℤ) := Int.ofNat_le.mpr hk
  simp_rw [Finset.sum_filter]; rw [← Finset.sum_product']
  let D1_pairs := (idxX1 k₁ k₂ ×ˢ idxX1 k₁ k₂).filter
    fun u ↦ u.1.1 < u.2.1 ∧ u.1.1 + u.1.2 = u.2.1 + u.2.2
  set d1 := ∑ u ∈ D1_pairs, psiPow T (u.1.2 - u.2.1) (u.2.2 - u.1.1)
  have hdouble :
      ∑ u ∈ idxX1 k₁ k₂ ×ˢ idxX1 k₁ k₂,
        (if u.2 ≠ u.1 ∧ u.1.2 - u.2.1 = u.2.2 - u.1.1 then
          psiPow T (u.1.2 - u.2.1) (u.2.2 - u.1.1) else 0) = 2 * d1 := by
    have hpt : ∀ u ∈ idxX1 k₁ k₂ ×ˢ idxX1 k₁ k₂,
        (if u.2 ≠ u.1 ∧ u.1.2 - u.2.1 = u.2.2 - u.1.1 then
          psiPow T (u.1.2 - u.2.1) (u.2.2 - u.1.1) else 0) =
        (if u.1.1 < u.2.1 ∧ u.1.1 + u.1.2 = u.2.1 + u.2.2 then
          psiPow T (u.1.2 - u.2.1) (u.2.2 - u.1.1) else 0) +
        (if u.2.1 < u.1.1 ∧ u.2.1 + u.2.2 = u.1.1 + u.1.2 then
          psiPow T (u.2.2 - u.1.1) (u.1.2 - u.2.1) else 0) := by
      intro u _
      by_cases hsum : u.1.1 + u.1.2 = u.2.1 + u.2.2
      · have heq_diff : u.1.2 - u.2.1 = u.2.2 - u.1.1 := by omega
        rcases lt_trichotomy u.1.1 u.2.1 with hlt | heq1 | hgt
        · simp [hlt, hsum, heq_diff, show u.2 ≠ u.1 from fun h ↦ by rw [h] at hlt; omega,
            show ¬ (u.2.1 < u.1.1) by omega]
        · have heq_pair : u.2 = u.1 := Prod.ext heq1.symm (by omega)
          simp [heq_pair]
        · simp [hgt, hsum.symm, heq_diff, show u.2 ≠ u.1 from fun h ↦ by rw [h] at hgt; omega,
            show ¬ (u.1.1 < u.2.1) by omega]
      · simp [hsum, show u.2.1 + u.2.2 ≠ u.1.1 + u.1.2 by omega,
          show u.1.2 - u.2.1 ≠ u.2.2 - u.1.1 by omega]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, sum_prod_swap_eq (idxX1 k₁ k₂)
      (fun u ↦ if u.1.1 < u.2.1 ∧ u.1.1 + u.1.2 = u.2.1 + u.2.2 then
        psiPow T (u.1.2 - u.2.1) (u.2.2 - u.1.1) else 0),
      ← two_mul, ← Finset.sum_filter]
  have hsum_le : d1 ≤ D1_pairs.card * T.ncard :=
    (Finset.sum_le_sum fun _ _ ↦ psiPow_le_ncard h.finite_set _ _).trans
      (by rw [Finset.sum_const, smul_eq_mul])
  let Diag1Sigma : ℕ → Finset (Σ _ : ℕ, Σ _ : ℕ, ℕ) :=
    fun d ↦ (Finset.range d).sigma fun a₂ ↦ (Finset.range a₂).sigma fun b₁ ↦ Finset.range b₁
  have hD1_card : D1_pairs.card ≤ (Diag1Sigma (k₁ - k₂)).card := by
    refine Finset.card_le_card_of_injOn
      (fun u ↦ ⟨(u.2.1 + (k₁ : ℤ)).toNat,
        ⟨(u.1.2 - ((k₂ : ℤ) + 1)).toNat, (u.2.2 - ((k₂ : ℤ) + 1)).toNat⟩⟩)
      (fun u hu ↦ by
        dsimp only [D1_pairs, Diag1Sigma] at hu ⊢
        simp only [idxX1_def, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Icc, Finset.mem_sigma, Finset.mem_range] at hu ⊢; omega)
      (fun u₁ hu₁ u₂ hu₂ heq ↦ by
        dsimp only [D1_pairs] at hu₁ hu₂
        simp only [idxX1_def, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Icc] at hu₁ hu₂
        have ha₂ := congr_arg Sigma.fst heq
        have hbc := eq_of_heq (Sigma.ext_iff.mp heq).2
        have hb₁ := congr_arg Sigma.fst hbc
        have hb₂ := eq_of_heq (Sigma.ext_iff.mp hbc).2
        dsimp only at ha₂ hb₁ hb₂
        exact Prod.ext (Prod.ext (by omega) (by omega)) (Prod.ext (by omega) (by omega)))
  calc 3 * ∑ u ∈ idxX1 k₁ k₂ ×ˢ idxX1 k₁ k₂,
          (if u.2 ≠ u.1 ∧ u.1.2 - u.2.1 = u.2.2 - u.1.1 then
            psiPow T (u.1.2 - u.2.1) (u.2.2 - u.1.1) else 0)
      = 6 * d1 := by rw [hdouble]; ring
    _ ≤ 6 * (D1_pairs.card * T.ncard) := Nat.mul_le_mul_left 6 hsum_le
    _ ≤ 6 * ((Diag1Sigma (k₁ - k₂)).card * T.ncard) :=
        Nat.mul_le_mul_left 6 (Nat.mul_le_mul_right _ hD1_card)
    _ = (k₁ - k₂) * (k₁ - k₂ - 1) * (k₁ - k₂ - 2) * T.ncard := by
        have hSigma1 : 6 * (Diag1Sigma (k₁ - k₂)).card =
            (k₁ - k₂) * (k₁ - k₂ - 1) * (k₁ - k₂ - 2) := by
          dsimp only [Diag1Sigma]; rw [Finset.card_sigma, Finset.mul_sum]
          have h1 : (∑ a₂ ∈ Finset.range (k₁ - k₂),
              6 * ((Finset.range a₂).sigma fun b₁ ↦ Finset.range b₁).card) =
              ∑ a₂ ∈ Finset.range (k₁ - k₂), 3 * (a₂ * (a₂ - 1)) := by
            refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
            rw [Finset.card_sigma]; simp only [Finset.card_range]
            rw [show 6 * ∑ b₁ ∈ Finset.range a₂, b₁ =
              3 * (2 * ∑ b₁ ∈ Finset.range a₂, b₁) by ring, two_mul_sum_range_id a₂]
          rw [h1, sum_three_mul_id_mul_pred (k₁ - k₂)]
        rw [← mul_assoc, hSigma1]

private theorem three_mul_two_mul_diag_idxX1_idxX2_le (h : IsBallTilingSet k₁ k₂ T)
    (hk : k₂ ≤ k₁) (hM : M ≤ k₁ - k₂) :
    3 * (2 * ∑ p ∈ idxX1 k₁ k₂,
        ∑ q ∈ (idxX2 k₂ M).filter (fun q ↦ p.2 - q.1 = q.2 - p.1),
          psiPow T (p.2 - q.1) (q.2 - p.1)) ≤
      (k₁ - k₂ - 1) * (k₁ - k₂) * (k₁ - k₂ + 1) * T.ncard := by
  have hk_int : (k₂ : ℤ) ≤ (k₁ : ℤ) := Int.ofNat_le.mpr hk
  have hM_int : (M : ℤ) ≤ (k₁ : ℤ) - (k₂ : ℤ) := by omega
  simp_rw [Finset.sum_filter]; rw [← Finset.sum_product', ← Finset.sum_filter]
  let D2_pairs := (idxX1 k₁ k₂ ×ˢ idxX2 k₂ M).filter fun u ↦ u.1.2 - u.2.1 = u.2.2 - u.1.1
  set d2 := ∑ u ∈ D2_pairs, psiPow T (u.1.2 - u.2.1) (u.2.2 - u.1.1)
  have hsum_le : d2 ≤ D2_pairs.card * T.ncard :=
    (Finset.sum_le_sum fun _ _ ↦ psiPow_le_ncard h.finite_set _ _).trans
      (by rw [Finset.sum_const, smul_eq_mul])
  let Diag2Sigma : ℕ → Finset (Σ _ : ℕ, ℕ × ℕ) :=
    fun d ↦ (Finset.range (d - 1)).sigma fun s ↦ Finset.range (s + 1) ×ˢ Finset.range (d - 1 - s)
  have hD2_card : D2_pairs.card ≤ (Diag2Sigma (k₁ - k₂)).card := by
    refine Finset.card_le_card_of_injOn
      (fun u ↦ ⟨(u.1.1 + (k₁ : ℤ)).toNat + (u.1.2 - ((k₂ : ℤ) + 1)).toNat,
        ((u.1.1 + (k₁ : ℤ)).toNat, (-u.2.1 - ((k₂ : ℤ) + 1)).toNat)⟩)
      (fun u hu ↦ by
        dsimp only [D2_pairs, Diag2Sigma] at hu ⊢
        simp only [idxX1_def, idxX2_def, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Icc, mem_puncturedIcc, Finset.mem_sigma, Finset.mem_range] at hu ⊢; omega)
      (fun u₁ hu₁ u₂ hu₂ heq ↦ by
        dsimp only [D2_pairs] at hu₁ hu₂
        simp only [idxX1_def, idxX2_def, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Icc, mem_puncturedIcc] at hu₁ hu₂
        have hs := congr_arg Sigma.fst heq
        obtain ⟨ha₁, hc⟩ := Prod.ext_iff.mp (eq_of_heq (Sigma.ext_iff.mp heq).2)
        dsimp only at hs ha₁ hc
        exact Prod.ext (Prod.ext (by omega) (by omega)) (Prod.ext (by omega) (by omega)))
  calc 3 * (2 * d2) = 6 * d2 := by ring
    _ ≤ 6 * (D2_pairs.card * T.ncard) := Nat.mul_le_mul_left 6 hsum_le
    _ ≤ 6 * ((Diag2Sigma (k₁ - k₂)).card * T.ncard) :=
        Nat.mul_le_mul_left 6 (Nat.mul_le_mul_right _ hD2_card)
    _ = (k₁ - k₂ - 1) * (k₁ - k₂) * (k₁ - k₂ + 1) * T.ncard := by
        have hSigma2 : 6 * (Diag2Sigma (k₁ - k₂)).card =
            (k₁ - k₂ - 1) * (k₁ - k₂) * (k₁ - k₂ + 1) := by
          dsimp only [Diag2Sigma]; rw [Finset.card_sigma]
          simp only [Finset.card_product, Finset.card_range]
          rw [six_mul_sum_range_succ_mul_sub (k₁ - k₂ - 1)]
          rcases k₁ - k₂ with _ | m <;> simp
        rw [← mul_assoc, hSigma2]

/-- Literal Lemma 5.10 (`\label{ld}`, `L876–881`, cleared of the `1/2` factor):
`∑_{p ∈ 𝒳₁} ∑_{q ∈ 𝒳₁, q ≠ p} ψ(p.2 - q.1, q.2 - p.1) +
  2 * ∑_{p ∈ 𝒳₁} ∑_{q ∈ 𝒳₂} ψ(p.2 - q.1, q.2 - p.1) ≤ (k₁ - k₂)^2 * (k₁ - k₂ + 1) * |T|`. -/
theorem sum_third_idxX1_literal_le (h : IsBallTilingSet k₁ k₂ T)
    (hk : k₂ ≤ k₁) (hM : M ≤ k₁ - k₂) :
    (∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ (idxX1 k₁ k₂).filter (fun q ↦ q ≠ p),
      psiPow T (p.2 - q.1) (q.2 - p.1)) +
    2 * (∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ idxX2 k₂ M, psiPow T (p.2 - q.1) (q.2 - p.1)) ≤
      (k₁ - k₂) ^ 2 * (k₁ - k₂ + 1) * T.ncard := by
  set D1 := ∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ (idxX1 k₁ k₂).filter
    (fun q ↦ q ≠ p ∧ p.2 - q.1 = q.2 - p.1), psiPow T (p.2 - q.1) (q.2 - p.1)
  set O1 := ∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ (idxX1 k₁ k₂).filter
    (fun q ↦ q ≠ p ∧ p.2 - q.1 ≠ q.2 - p.1), psiPow T (p.2 - q.1) (q.2 - p.1)
  set D2 := ∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ (idxX2 k₂ M).filter
    (fun q ↦ p.2 - q.1 = q.2 - p.1), psiPow T (p.2 - q.1) (q.2 - p.1)
  set O2 := ∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ (idxX2 k₂ M).filter
    (fun q ↦ p.2 - q.1 ≠ q.2 - p.1), psiPow T (p.2 - q.1) (q.2 - p.1)
  have hsplit1 :
      ∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ (idxX1 k₁ k₂).filter (fun q ↦ q ≠ p),
        psiPow T (p.2 - q.1) (q.2 - p.1) = D1 + O1 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_filter_add_sum_filter_not ((idxX1 k₁ k₂).filter fun q ↦ q ≠ p)
      (fun q ↦ p.2 - q.1 = q.2 - p.1)]
    congr 1 <;> [congr 1; congr 1] <;> (ext q; simp only [Finset.mem_filter]; tauto)
  have hsplit2 :
      ∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ idxX2 k₂ M, psiPow T (p.2 - q.1) (q.2 - p.1) = D2 + O2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦
      (Finset.sum_filter_add_sum_filter_not (idxX2 k₂ M) (fun q ↦ p.2 - q.1 = q.2 - p.1) _).symm
  rw [hsplit1, hsplit2]
  set d := k₁ - k₂
  have h3 : 3 * (D1 + O1 + 2 * (D2 + O2)) ≤ 3 * (d ^ 2 * (d + 1) * T.ncard) := by
    calc 3 * (D1 + O1 + 2 * (D2 + O2))
        = 3 * (O1 + 2 * O2) + 3 * D1 + 3 * (2 * D2) := by ring
      _ ≤ d * (d + 1) * (d + 2) * T.ncard + d * (d - 1) * (d - 2) * T.ncard +
          (d - 1) * d * (d + 1) * T.ncard :=
          Nat.add_le_add (Nat.add_le_add (six_mul_off_idxX1_le h hk hM)
            (three_mul_diag_idxX1_le h hk)) (three_mul_two_mul_diag_idxX1_idxX2_le h hk hM)
      _ = (d * (d + 1) * (d + 2) + d * (d - 1) * (d - 2) +
          (d - 1) * d * (d + 1)) * T.ncard := by ring
      _ ≤ (3 * d ^ 2 * (d + 1)) * T.ncard :=
          Nat.mul_le_mul_right T.ncard (cubic_sum_le_three_mul_sq_mul_succ d)
      _ = 3 * (d ^ 2 * (d + 1) * T.ncard) := by ring
  omega

/-- Lemma 5.11 (`\label{le}`, `L912–926`): third-term `ψ(j₂ - i₁, j₁ - i₂)` bound over
`𝒳₁ × 𝒴`. -/
theorem sum_third_idxX1_idxY_le (h : IsBallTilingSet k₁ k₂ T) (hk : k₂ ≤ k₁) :
    ∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ idxY k₁ k₂,
      (if (k₁ : ℤ) + (k₂ : ℤ) + 1 ≤ q.2 - p.1 then psiPow T (q.2 - p.1) (p.2 - q.1) else 0) ≤
      ((k₁ - k₂) * (k₁ - k₂ + 1) / 2) * (k₁ - k₂) * T.ncard := by
  let L := Finset.Icc ((k₁ : ℤ) + (k₂ : ℤ) + 1) (2 * (k₁ : ℤ))
  let A := Finset.Icc ((k₂ : ℤ) + 1) (k₁ : ℤ)
  let B := puncturedIcc (-(k₂ : ℤ)) (k₂ : ℤ)
  let P : (ℤ × ℤ) × (ℤ × ℤ) → Prop := fun x ↦ (k₁ : ℤ) + (k₂ : ℤ) + 1 ≤ x.1.1 + x.1.2
  rw [← Finset.sum_product']
  have hbij :
      ∑ u ∈ idxX1 k₁ k₂ ×ˢ idxY k₁ k₂,
        (if (k₁ : ℤ) + (k₂ : ℤ) + 1 ≤ u.2.2 - u.1.1 then
          psiPow T (u.2.2 - u.1.1) (u.1.2 - u.2.1) else 0) ≤
      ∑ x ∈ ((A ×ˢ A) ×ˢ (A ×ˢ B)).filter P, psiPow T (x.1.1 + x.1.2) (x.2.1 + x.2.2) := by
    refine sum_le_sum_of_injOn_filter (idxX1 k₁ k₂ ×ˢ idxY k₁ k₂) _
      (fun u ↦ (k₁ : ℤ) + (k₂ : ℤ) + 1 ≤ u.2.2 - u.1.1)
      (fun u ↦ ((u.2.2, -u.1.1), (u.1.2, -u.2.1))) _ _
      (fun _ _ hP ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hP)
      (fun u hu hP ↦ by
        simp only [P, A, B, idxX1_def, idxY_def, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Icc, mem_puncturedIcc] at hu hP ⊢; omega)
      (fun u _ v _ heq ↦ by
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext (Prod.ext (by omega) heq.2.1) (Prod.ext (by omega) heq.1.1))
      (fun _ _ hP ↦ by
        dsimp only [P]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hP h]; ring_nf; exact le_rfl)
  have hinner : ∀ ℓ : ℤ, ∑ r ∈ A ×ˢ B, psiPow T ℓ (r.1 + r.2) ≤ (k₁ - k₂) * T.ncard := fun ℓ ↦ by
    refine (sum_prod_psiPow_le h hk ℓ A B (fun _ ↦ 0) (fun j₁ b ↦ j₁ + b)
      (fun _ _ ↦ by omega) (fun _ _ ↦ le_rfl) (fun j₁ hj₁ b hb ↦ ?_)
      (fun _ _ _ _ _ _ heq ↦ add_left_cancel heq)).trans ?_
    · simp only [A, B, Finset.mem_Icc, mem_puncturedIcc] at hj₁ hb ⊢; omega
    · have hAcard : A.card = k₁ - k₂ := by dsimp only [A]; rw [Int.card_Icc]; omega
      rw [hAcard]
  refine hbij.trans ((sum_pairOp_mul_le A A (A ×ˢ B) L (fun p ↦ p.1 + p.2) P (fun x hx hP ↦ by
    simp only [A, L, P, Finset.mem_product, Finset.mem_Icc] at hx hP ⊢; omega)
    (fun ℓ r ↦ psiPow T ℓ (r.1 + r.2))).trans
    ((Finset.sum_le_sum fun ℓ _ ↦ Nat.mul_le_mul_left _ (hinner ℓ)).trans ?_))
  simp_rw [← mul_assoc]; rw [← Finset.sum_mul, ← Finset.sum_mul]
  dsimp only [L, A]
  simp_rw [← countC1_def]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (sum_countC1_hi_eq hk).le)

/-- Inequality `(7)` (`\label{x1}`, `L939`): diagonal `i₂ = j₁` contribution on `𝒳₂ × 𝒴`. -/
theorem sum_eq_idxX2_idxY_le (h : IsBallTilingSet k₁ k₂ T)
    (hk : k₂ < k₁) (hM : M ≤ k₁ - k₂)
    (hcomp : ∀ m ∈ Finset.Icc (k₁ + k₂ + 1) (k₁ + k₂ + M), ¬ m.Prime) :
    ∑ p ∈ idxX2 k₂ M, ∑ q ∈ (idxY k₁ k₂).filter (fun q ↦ q.1 = p.2),
      (psi T (q.2 - p.1) (-p.2) p.2 + (T.ncard - 1) * psiOne T (q.2 - p.1)) ≤
      5 * k₂ * M * (M + 1) * T.ncard := by
  by_cases hk₂0 : k₂ = 0
  · subst hk₂0
    have hX2_empty : idxX2 0 M = ∅ := by
      ext p; simp only [idxX2_def, Finset.mem_product, Nat.cast_zero, neg_zero,
        mem_puncturedIcc, Finset.notMem_empty, iff_false]; omega
    simp [hX2_empty]
  have hM_int : (M : ℤ) ≤ (k₁ : ℤ) - (k₂ : ℤ) := by omega
  let Llo := Finset.Icc ((k₁ : ℤ) + 1) ((k₁ : ℤ) + (k₂ : ℤ))
  let Lhi := Finset.Icc ((k₁ : ℤ) + (k₂ : ℤ) + 1) ((k₁ : ℤ) + (k₂ : ℤ) + (M : ℤ))
  let L := Finset.Icc ((k₁ : ℤ) + 1) ((k₁ : ℤ) + (k₂ : ℤ) + (M : ℤ))
  let I := puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)
  let AM := Finset.Icc ((k₂ : ℤ) + 1) ((k₂ : ℤ) + (M : ℤ))
  let B := puncturedIcc (-(k₂ : ℤ)) (k₂ : ℤ)
  let P : (ℤ × ℤ) × ℤ → Prop := fun x ↦ (k₁ : ℤ) + 1 ≤ x.1.1 + x.1.2
  let U := (idxX2 k₂ M ×ˢ idxY k₁ k₂).filter fun u : (ℤ × ℤ) × (ℤ × ℤ) ↦ u.2.1 = u.1.2
  have hrewrite :
      ∑ p ∈ idxX2 k₂ M, ∑ q ∈ (idxY k₁ k₂).filter (fun q ↦ q.1 = p.2),
        (psi T (q.2 - p.1) (-p.2) p.2 + (T.ncard - 1) * psiOne T (q.2 - p.1)) =
      ∑ u ∈ U, (psi T (u.2.2 - u.1.1) (-u.1.2) u.1.2 +
        (T.ncard - 1) * psiOne T (u.2.2 - u.1.1)) := by
    simp_rw [Finset.sum_filter]; rw [← Finset.sum_product', ← Finset.sum_filter]
  rw [hrewrite]
  have hbij :
      ∑ u ∈ U, (psi T (u.2.2 - u.1.1) (-u.1.2) u.1.2 +
        (T.ncard - 1) * psiOne T (u.2.2 - u.1.1)) ≤
      ∑ x ∈ ((I ×ˢ AM) ×ˢ B).filter P,
        (psi T (x.1.1 + x.1.2) (-x.2) x.2 + (T.ncard - 1) * psiOne T (x.1.1 + x.1.2)) := by
    refine sum_le_sum_of_injOn_filter U (((I ×ˢ AM) ×ˢ B).filter P)
      (fun u ↦ (k₁ : ℤ) + 1 ≤ u.2.2 - u.1.1)
      (fun u ↦ ((u.2.2, -u.1.1), u.1.2)) _ _
      (fun u hu hP ↦ ?_) (fun u hu hP ↦ ?_)
      (fun u hu₁ v hu₂ heq ↦ by
        have hu1' := (Finset.mem_filter.mp (Set.mem_sep_iff.mp hu₁).1).2
        have hu2' := (Finset.mem_filter.mp (Set.mem_sep_iff.mp hu₂).1).2
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext (Prod.ext (by omega) heq.2) (Prod.ext (by omega) heq.1.1))
      (fun _ _ _ ↦ by ring_nf; exact le_rfl)
    · have hP' : ¬ ((k₁ : ℤ) + 1 ≤ u.2.2 - u.1.1) := hP
      simp only [U, idxX2_def, idxY_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        mem_puncturedIcc] at hu
      have hm := mem_puncturedIcc_of_bounds k₁ k₂ (u.2.2 - u.1.1) (by omega) (by omega) (by omega)
      have hone0 : psiOne T (u.2.2 - u.1.1) = 0 := by
        by_contra hne; obtain ⟨t, ht, htm⟩ := Set.nonempty_of_ncard_ne_zero hne
        exact h.one_notMem_powerSet hm ⟨t, ht, htm⟩
      rw [h.psi_eq_zero_of_mem_puncturedIcc hm
        (mem_puncturedIcc_of_bounds k₁ k₂ (-u.1.2) (by omega) (by omega) (by omega))
        (mem_puncturedIcc_of_bounds k₁ k₂ u.1.2 (by omega) (by omega) (by omega)), hone0]; simp
    · simp only [U, idxX2_def, idxY_def, Finset.mem_filter, Finset.mem_product,
        Finset.mem_Icc, mem_puncturedIcc] at hu
      have hP' : (k₁ : ℤ) + 1 ≤ u.2.2 - u.1.1 := hP
      simp only [P, I, AM, B, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        mem_puncturedIcc]
      omega
  have hdisjL : Disjoint Llo Lhi := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp only [Llo, Lhi, Finset.mem_Icc] at h1 h2; omega
  have hunionL : Llo ∪ Lhi = L := by
    ext x; simp only [Llo, Lhi, L, Finset.mem_union, Finset.mem_Icc]; omega
  have hpsi_sum : ∀ ℓ : ℤ, ∑ b ∈ B, psi T ℓ (-b) b ≤ 2 * T.ncard := fun ℓ ↦ by
    let Bpos := B.filter fun b : ℤ ↦ 0 < b
    let Bneg := B.filter fun b : ℤ ↦ ¬ (0 < b)
    rw [← Finset.sum_filter_add_sum_filter_not B (fun b : ℤ ↦ 0 < b)]
    have hpos : ∑ b ∈ Bpos, psi T ℓ (-b) b ≤ T.ncard :=
      (sum_le_sum_of_injOn Bpos (idxY k₁ k₂ ∪ idxZ k₁ k₂) (fun b ↦ (-b, b)) _ _
        (fun b hb ↦ by
          simp only [Bpos, B, Finset.mem_filter, Finset.mem_union, idxY_def, Finset.mem_product,
            mem_puncturedIcc] at hb ⊢; omega)
        (fun _ _ _ _ heq ↦ (Prod.mk.inj heq).2) (fun _ _ ↦ le_rfl)).trans
        ((sum_psiPow_add_psi_le h ℓ).1.trans' (Nat.le_add_left _ _))
    have hneg : ∑ b ∈ Bneg, psi T ℓ (-b) b ≤ T.ncard :=
      (sum_le_sum_of_injOn Bneg (idxY k₁ k₂ ∪ idxZ k₁ k₂) (fun b ↦ (b, -b)) _ _
        (fun b hb ↦ by
          simp only [Bneg, B, Finset.mem_filter, Finset.mem_union, idxY_def, Finset.mem_product,
            mem_puncturedIcc] at hb ⊢; omega)
        (fun _ _ _ _ heq ↦ (Prod.mk.inj heq).1) (fun _ _ ↦ by rw [psi_comm])).trans
        ((sum_psiPow_add_psi_le h ℓ).1.trans' (Nat.le_add_left _ _))
    dsimp only [Bpos, Bneg] at hpos hneg; omega
  have hfib_step : ∀ ℓ : ℤ,
      ∑ x ∈ (((I ×ˢ AM) ×ˢ B).filter P).filter (fun x ↦ x.1.1 + x.1.2 = ℓ),
        (psi T (x.1.1 + x.1.2) (-x.2) x.2 + (T.ncard - 1) * psiOne T (x.1.1 + x.1.2)) ≤
      ((I ×ˢ AM).filter (fun p ↦ p.1 + p.2 = ℓ)).card *
        ∑ b ∈ B, (psi T ℓ (-b) b + (T.ncard - 1) * psiOne T ℓ) := fun ℓ ↦ by
    have hcongr :
        ∑ x ∈ (((I ×ˢ AM) ×ˢ B).filter P).filter (fun x ↦ x.1.1 + x.1.2 = ℓ),
          (psi T (x.1.1 + x.1.2) (-x.2) x.2 + (T.ncard - 1) * psiOne T (x.1.1 + x.1.2)) =
        ∑ x ∈ (((I ×ˢ AM) ×ˢ B).filter P).filter (fun x ↦ x.1.1 + x.1.2 = ℓ),
          (psi T ℓ (-x.2) x.2 + (T.ncard - 1) * psiOne T ℓ) :=
      Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
    rw [hcongr]
    have hsub : (((I ×ˢ AM) ×ˢ B).filter P).filter (fun x ↦ x.1.1 + x.1.2 = ℓ) ⊆
        ((I ×ˢ AM).filter (fun p ↦ p.1 + p.2 = ℓ)) ×ˢ B := by
      intro x hx; obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
      obtain ⟨hxP, _⟩ := Finset.mem_filter.mp hx1; obtain ⟨hp, hb⟩ := Finset.mem_product.mp hxP
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hp, hx2⟩, hb⟩
    refine (Finset.sum_le_sum_of_subset hsub).trans ?_
    simp only [Finset.sum_product, Finset.sum_const, smul_eq_mul]; exact le_rfl
  refine hbij.trans ?_
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : (ℤ × ℤ) × ℤ ↦ x.1.1 + x.1.2)
    (s := ((I ×ˢ AM) ×ˢ B).filter P) (t := L)
    (f := fun x ↦ psi T (x.1.1 + x.1.2) (-x.2) x.2 + (T.ncard - 1) * psiOne T (x.1.1 + x.1.2))
    (fun x hx ↦ by
      simp only [I, AM, L, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        mem_puncturedIcc] at hx ⊢; omega)]
  rw [← hunionL, Finset.sum_union hdisjL]
  have hpart_lo :
      ∑ ℓ ∈ Llo, ∑ x ∈ (((I ×ˢ AM) ×ˢ B).filter P).filter (fun x ↦ x.1.1 + x.1.2 = ℓ),
        (psi T (x.1.1 + x.1.2) (-x.2) x.2 + (T.ncard - 1) * psiOne T (x.1.1 + x.1.2)) ≤
      2 * k₂ * M * T.ncard := by
    refine (Finset.sum_le_sum (g := fun _ ↦ M * (2 * T.ncard)) fun ℓ hℓ ↦ ?_).trans ?_
    · refine (hfib_step ℓ).trans ?_
      have hone0 : psiOne T ℓ = 0 := by
        have h0 : psiOne T ℓ = psiPow T ℓ 0 := by
          by_cases hT : T.Nonempty
          · obtain ⟨t₀, ht₀⟩ := hT
            rw [psiOne_def, psiPow_def]; congr 1; ext t
            simp only [Set.mem_sep_iff, mem_powerSet, zpow_zero]
            exact ⟨fun ⟨ht, hl⟩ ↦ ⟨ht, t₀, ht₀, hl.symm⟩, fun ⟨ht, _, _, hl⟩ ↦ ⟨ht, hl.symm⟩⟩
          · rw [Set.not_nonempty_iff_eq_empty] at hT; subst hT; simp [psiOne_def, psiPow_def]
        rw [h0]; simp only [Llo, Finset.mem_Icc] at hℓ
        exact h.psiPow_eq_zero_of_sub_le hk.le (by omega) le_rfl (by omega) (by omega)
      have hfib_le : ((I ×ˢ AM).filter (fun p ↦ p.1 + p.2 = ℓ)).card ≤ M := by
        have hAMcard : AM.card = M := by dsimp only [AM]; rw [Int.card_Icc]; omega
        rw [← hAMcard]
        refine Finset.card_le_card_of_injOn (fun p ↦ p.2)
          (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2)
          (fun p₁ hp₁ p₂ hp₂ heq ↦ by
            have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
            dsimp only at heq; exact Prod.ext (by omega) heq)
      simp only [hone0, mul_zero, add_zero]
      exact Nat.mul_le_mul hfib_le (hpsi_sum ℓ)
    · rw [Finset.sum_const, smul_eq_mul]
      have hLlocard : Llo.card = k₂ := by dsimp only [Llo]; rw [Int.card_Icc]; omega
      rw [hLlocard]; ring_nf; exact le_rfl
  have hpart_hi :
      ∑ ℓ ∈ Lhi, ∑ x ∈ (((I ×ˢ AM) ×ˢ B).filter P).filter (fun x ↦ x.1.1 + x.1.2 = ℓ),
        (psi T (x.1.1 + x.1.2) (-x.2) x.2 + (T.ncard - 1) * psiOne T (x.1.1 + x.1.2)) ≤
      4 * k₂ * M * (M + 1) * T.ncard := by
    refine (Finset.sum_le_sum (g := fun ℓ ↦ ((I ×ˢ AM).filter fun p ↦ p.1 + p.2 = ℓ).card *
      (8 * k₂ * T.ncard)) fun ℓ hℓ ↦ (hfib_step ℓ).trans ?_).trans ?_
    · refine Nat.mul_le_mul_left _ ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      have hℓ_nat : ℓ = ((ℓ.toNat : ℕ) : ℤ) := by
        have := (Finset.mem_Icc.mp hℓ).1; omega
      have hℓ_mem : ℓ.toNat ∈ Finset.Icc (k₁ + k₂ + 1) (k₁ + k₂ + M) := by
        rw [Finset.mem_Icc] at hℓ ⊢; omega
      have hpsi1 := h.psiOne_le hk (hcomp ℓ.toNat hℓ_mem) (Finset.mem_Icc.mp hℓ_mem).1
        (by have := (Finset.mem_Icc.mp hℓ_mem).2; omega)
      have hone_le : psiOne T ℓ ≤ 3 := by
        rw [hℓ_nat]
        have hℓ_lo : k₁ + k₂ + 1 ≤ ℓ.toNat := (Finset.mem_Icc.mp hℓ_mem).1
        by_cases hk3 : k₁ + k₂ = 3
        · exact hpsi1.1 hk3
        · by_cases heq : ℓ.toNat = k₁ + k₂ + 1
          · have hk4 : k₁ + k₂ ≠ 4 := fun h4 ↦ by
              have hp5 : ℓ.toNat.Prime := by rw [heq, h4]; decide
              exact hcomp ℓ.toNat hℓ_mem hp5
            exact (hpsi1.2.1 ⟨heq, by omega⟩).trans (by omega)
          · exact hpsi1.2.2 (by omega)
      rw [card_puncturedIcc_neg_natCast_natCast]
      calc (∑ b ∈ B, psi T ℓ (-b) b) + (k₂ + k₂) * ((T.ncard - 1) * psiOne T ℓ)
          = (∑ b ∈ B, psi T ℓ (-b) b) + 2 * k₂ * ((T.ncard - 1) * psiOne T ℓ) := by ring
        _ ≤ 2 * T.ncard + 2 * k₂ * (T.ncard * 3) :=
            Nat.add_le_add (hpsi_sum ℓ)
              (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.sub_le _ _) hone_le))
        _ ≤ 8 * k₂ * T.ncard := by
            have hk₂_ge1 : 2 ≤ 2 * k₂ := by omega
            have : 2 * T.ncard ≤ 2 * k₂ * T.ncard := Nat.mul_le_mul_right _ hk₂_ge1
            calc 2 * T.ncard + 2 * k₂ * (T.ncard * 3)
                ≤ 2 * k₂ * T.ncard + 2 * k₂ * (T.ncard * 3) := Nat.add_le_add_right this _
              _ = 8 * k₂ * T.ncard := by ring
    · have hfib_eq :
          ∀ ℓ ∈ Lhi, ((I ×ˢ AM).filter fun p ↦ p.1 + p.2 = ℓ).card = countC5 k₁ k₂ M ℓ :=
        fun ℓ hℓ ↦ by
          rw [countC5_def]
          exact Finset.card_bij (fun p _ ↦ (p.1, -p.2))
            (fun p hp ↦ by
              have hmem := (Finset.mem_Icc.mp hℓ)
              simp only [I, AM, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
                mem_puncturedIcc] at hp ⊢
              omega)
            (fun _ _ _ _ heq ↦ Prod.ext (Prod.mk.inj heq).1 (neg_inj.mp (Prod.mk.inj heq).2))
            (fun q hq ↦ by
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq
              exact ⟨(q.1, -q.2), by
                simp only [I, AM, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
                  mem_puncturedIcc]; omega,
                by simp⟩)
      rw [Finset.sum_congr rfl fun ℓ hℓ ↦ by rw [hfib_eq ℓ hℓ], ← Finset.sum_mul]
      calc (∑ ℓ ∈ Lhi, countC5 k₁ k₂ M ℓ) * (8 * k₂ * T.ncard)
          ≤ (M * (M + 1) / 2) * (8 * k₂ * T.ncard) := Nat.mul_le_mul_right _ (sum_countC5_le hM)
        _ = (2 * (M * (M + 1) / 2)) * (4 * k₂ * T.ncard) := by ring
        _ = (M * (M + 1)) * (4 * k₂ * T.ncard) := by rw [two_mul_half_mul_succ]
        _ = 4 * k₂ * M * (M + 1) * T.ncard := by ring
  have hM2 : 2 * M ≤ M * (M + 1) := by
    cases M with
    | zero => simp
    | succ m => nlinarith only [Nat.zero_le m]
  have hlo' : 2 * k₂ * M * T.ncard ≤ k₂ * M * (M + 1) * T.ncard := by
    calc 2 * k₂ * M * T.ncard = k₂ * (2 * M) * T.ncard := by ring
      _ ≤ k₂ * (M * (M + 1)) * T.ncard :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hM2)
      _ = k₂ * M * (M + 1) * T.ncard := by ring
  calc _ ≤ 2 * k₂ * M * T.ncard + 4 * k₂ * M * (M + 1) * T.ncard :=
          Nat.add_le_add hpart_lo hpart_hi
    _ ≤ k₂ * M * (M + 1) * T.ncard + 4 * k₂ * M * (M + 1) * T.ncard :=
        Nat.add_le_add_right hlo' _
    _ = 5 * k₂ * M * (M + 1) * T.ncard := by ring

/-- Inequality `(8)` (`\label{x3}`, `L946`): third-term `ψ(j₂ - i₁, j₁ - i₂)` bound on `𝒳₂ × 𝒴`
for `i₂ ≠ j₁`. -/
theorem sum_third_idxX2_idxY_le (h : IsBallTilingSet k₁ k₂ T)
    (hk : k₂ ≤ k₁) (hM : M ≤ k₁ - k₂) :
    ∑ p ∈ idxX2 k₂ M, ∑ q ∈ (idxY k₁ k₂).filter (fun q ↦ q.1 ≠ p.2),
      (if (k₁ : ℤ) + (k₂ : ℤ) + 1 ≤ q.2 - p.1 then psiPow T (q.2 - p.1) (p.2 - q.1) else 0) ≤
      k₂ * M * (M + 1) * T.ncard := by
  let L := Finset.Icc ((k₁ : ℤ) + (k₂ : ℤ) + 1) ((k₁ : ℤ) + (k₂ : ℤ) + (M : ℤ))
  let A := Finset.Icc ((k₂ : ℤ) + 1) (k₁ : ℤ)
  let AM := Finset.Icc ((k₂ : ℤ) + 1) ((k₂ : ℤ) + (M : ℤ))
  let B := puncturedIcc (-(k₂ : ℤ)) (k₂ : ℤ)
  let P : (ℤ × ℤ) × (ℤ × ℤ) → Prop := fun x ↦ (k₁ : ℤ) + (k₂ : ℤ) + 1 ≤ x.1.1 + x.1.2
  have hbij :
      ∑ u ∈ idxX2 k₂ M ×ˢ idxY k₁ k₂,
        (if u.2.1 ≠ u.1.2 then
          (if (k₁ : ℤ) + (k₂ : ℤ) + 1 ≤ u.2.2 - u.1.1 then
            psiPow T (u.2.2 - u.1.1) (u.1.2 - u.2.1) else 0)
        else 0) ≤
      ∑ x ∈ ((A ×ˢ AM) ×ˢ (B ×ˢ B)).filter P, psiPow T (x.1.1 + x.1.2) (x.2.1 - x.2.2) := by
    refine sum_le_sum_of_injOn_filter (idxX2 k₂ M ×ˢ idxY k₁ k₂) _
      (fun u ↦ u.2.1 ≠ u.1.2 ∧ (k₁ : ℤ) + (k₂ : ℤ) + 1 ≤ u.2.2 - u.1.1)
      (fun u ↦ ((u.2.2, -u.1.1), (u.1.2, u.2.1))) _ _
      (fun u _ hP ↦ by
        split_ifs with h1 h2
        · exact absurd ⟨h1, h2⟩ hP
        · rfl
        · rfl)
      (fun u hu hP ↦ by
        simp only [P, A, AM, B, idxX2_def, idxY_def, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Icc, mem_puncturedIcc] at hu hP ⊢; omega)
      (fun u _ v _ heq ↦ by
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext (Prod.ext (by omega) heq.2.1) (Prod.ext (by omega) heq.1.1))
      (fun _ _ hP ↦ by
        dsimp only [P]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hP.1 h, ite_eq_left_iff.mpr fun h ↦ absurd hP.2 h]
        ring_nf; exact le_rfl)
  have hrewrite :
      ∑ p ∈ idxX2 k₂ M, ∑ q ∈ (idxY k₁ k₂).filter (fun q ↦ q.1 ≠ p.2),
        (if (k₁ : ℤ) + (k₂ : ℤ) + 1 ≤ q.2 - p.1 then psiPow T (q.2 - p.1) (p.2 - q.1) else 0) =
      ∑ u ∈ idxX2 k₂ M ×ˢ idxY k₁ k₂,
        (if u.2.1 ≠ u.1.2 then
          (if (k₁ : ℤ) + (k₂ : ℤ) + 1 ≤ u.2.2 - u.1.1 then
            psiPow T (u.2.2 - u.1.1) (u.1.2 - u.2.1) else 0)
        else 0) := by
    simp_rw [Finset.sum_filter]; rw [← Finset.sum_product']
  rw [hrewrite]
  have hinner : ∀ ℓ : ℤ, ∑ r ∈ B ×ˢ B, psiPow T ℓ (r.1 - r.2) ≤ 2 * k₂ * T.ncard := fun ℓ ↦ by
    refine (sum_prod_psiPow_le h hk ℓ B B (fun j₁ ↦ j₁ - (k₂ : ℤ)) (fun j₁ i₂ ↦ j₁ - i₂)
      (fun j₁ hj₁ ↦ by simp only [B, mem_puncturedIcc] at hj₁; omega)
      (fun j₁ hj₁ ↦ by simp only [B, mem_puncturedIcc] at hj₁; omega)
      (fun j₁ hj₁ i₂ hi₂ ↦ by simp only [B, Finset.mem_Icc, mem_puncturedIcc] at hj₁ hi₂ ⊢; omega)
      (fun _ _ _ _ _ _ heq ↦ sub_right_inj.mp heq)).trans ?_
    rw [card_puncturedIcc_neg_natCast_natCast]; ring_nf; exact le_rfl
  refine hbij.trans ((sum_pairOp_mul_le A AM (B ×ˢ B) L (fun p ↦ p.1 + p.2) P (fun x hx hP ↦ by
    simp only [A, AM, L, P, Finset.mem_product, Finset.mem_Icc] at hx hP ⊢; omega)
    (fun ℓ r ↦ psiPow T ℓ (r.1 - r.2))).trans
    ((Finset.sum_le_sum fun ℓ _ ↦ Nat.mul_le_mul_left _ (hinner ℓ)).trans ?_))
  have hfib_eq : ∀ ℓ : ℤ, ((A ×ˢ AM).filter fun p ↦ p.1 + p.2 = ℓ).card = countC5 k₁ k₂ M ℓ := by
    intro ℓ; rw [countC5_def]
    refine Finset.card_bij (fun p _ ↦ (p.1, -p.2))
      (fun p hp ↦ by
        simp only [A, AM, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢; omega)
      (fun _ _ _ _ heq ↦ Prod.ext (Prod.mk.inj heq).1 (neg_inj.mp (Prod.mk.inj heq).2))
      (fun q hq ↦ by
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq
        exact ⟨(q.1, -q.2), by
          simp only [A, AM, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]; omega,
          by simp⟩)
  simp_rw [hfib_eq]; rw [← Finset.sum_mul]
  calc (∑ ℓ ∈ L, countC5 k₁ k₂ M ℓ) * (2 * k₂ * T.ncard)
      ≤ (M * (M + 1) / 2) * (2 * k₂ * T.ncard) :=
        Nat.mul_le_mul_right _ (sum_countC5_le hM)
    _ = (2 * (M * (M + 1) / 2)) * (k₂ * T.ncard) := by ring
    _ = k₂ * M * (M + 1) * T.ncard := by rw [two_mul_half_mul_succ]; ring

/-! ### 3. Partition bound on `⋃_{(i, j) ∈ 𝒳} S(i, j)` -/

/-- Upper bound on `2 * |⋃_{(i, j) ∈ 𝒳} S(i, j)|` via the partition of `G`. -/
theorem ncard_biUnion_idxX_le (h : IsBallTilingSet k₁ k₂ T)
    (hk : k₂ < k₁) (hM : M ≤ k₁ - k₂) :
    2 * (⋃ p ∈ idxX k₁ k₂ M, pairPowerSet T p.1 p.2).ncard ≤
      (k₁ - k₂) ^ 2 * (T.ncard ^ 2 - T.ncard) +
      2 * (∑ p ∈ idxX k₁ k₂ M, ∑ u ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ),
            (pairPowerSet T p.1 p.2 ∩ powerSet T u).ncard) +
      2 * (∑ p ∈ idxX k₁ k₂ M, ∑ q ∈ idxY k₁ k₂,
            (pairPowerSet T p.1 p.2 ∩ pairPowerSet T q.1 q.2).ncard) := by
  have := h.finite_group
  let UX : Set G := ⋃ p ∈ idxX k₁ k₂ M, pairPowerSet T p.1 p.2
  let UP : Set G := ⋃ u ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ), powerSet T u
  let UY : Set G := ⋃ q ∈ idxY k₁ k₂, pairPowerSet T q.1 q.2
  let UZ : Set G := ⋃ z ∈ idxZ k₁ k₂, pairPowerSet T z.1 z.2
  let A : Set G := ({1} : Set G) ∪ UP ∪ UY
  have hsplit : (UX ∩ A).ncard + (UX \ A).ncard = UX.ncard :=
    Set.ncard_inter_add_ncard_sdiff_eq_ncard UX A (Set.toFinite _)
  have hsubA : UX ∩ A ⊆ (UX ∩ UP) ∪ (UX ∩ UY) := by
    rintro g ⟨hgX, (rfl | hgP) | hgY⟩
    · obtain ⟨p, hp, hgp⟩ := Set.mem_iUnion₂.mp hgX
      exact absurd hgp (one_notMem_pairPowerSet_of_mem_idxX h hM hp)
    · exact Or.inl ⟨hgX, hgP⟩
    · exact Or.inr ⟨hgX, hgY⟩
  have hsubZ : UX \ A ⊆ UZ := by
    rintro g ⟨_, hgA⟩
    have hg1 : g ≠ 1 := fun hEq ↦ hgA (Or.inl (Or.inl hEq))
    have hgP : g ∉ UP := fun hP ↦ hgA (Or.inl (Or.inr hP))
    have hgY : g ∉ UY := fun hY ↦ hgA (Or.inr hY)
    rcases h.mem_partition g with rfl | ⟨u, hu, hgu⟩ | ⟨i, hi, j, hj, hij, hgij⟩
    · exact absurd rfl hg1
    · exact absurd (Set.mem_iUnion₂.mpr ⟨u, hu, hgu⟩) hgP
    · by_cases hi_le : i ≤ (k₂ : ℤ)
      · have hi' : i ∈ puncturedIcc (-(k₂ : ℤ)) (k₂ : ℤ) :=
          mem_puncturedIcc.mpr ⟨(mem_puncturedIcc.mp hi).1, hi_le, (mem_puncturedIcc.mp hi).2.2⟩
        have hqY : (i, j) ∈ idxY k₁ k₂ := by
          simp only [idxY_def, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨hi', hj⟩, hij⟩
        exact absurd (Set.mem_iUnion₂.mpr ⟨(i, j), hqY, hgij⟩) hgY
      · have hzZ : (i, j) ∈ idxZ k₁ k₂ := by
          simp only [idxZ_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
          have hi' := mem_puncturedIcc.mp hi
          have hj' := mem_puncturedIcc.mp hj
          omega
        exact Set.mem_iUnion₂.mpr ⟨(i, j), hzZ, hgij⟩
  have h1 : (UX ∩ UP).ncard ≤
      ∑ p ∈ idxX k₁ k₂ M, ∑ u ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ),
        (pairPowerSet T p.1 p.2 ∩ powerSet T u).ncard := by
    calc (UX ∩ UP).ncard
        = (⋃ u ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ), (UX ∩ powerSet T u)).ncard := by
          congr 1; exact Set.inter_iUnion₂ _ _
      _ ≤ ∑ u ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ), (UX ∩ powerSet T u).ncard :=
          ncard_biUnion_le (puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)) _
      _ ≤ ∑ u ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ),
            ∑ p ∈ idxX k₁ k₂ M, (pairPowerSet T p.1 p.2 ∩ powerSet T u).ncard := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          rw [Set.iUnion₂_inter]
          exact ncard_biUnion_le (idxX k₁ k₂ M) _
      _ = ∑ p ∈ idxX k₁ k₂ M, ∑ u ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ),
            (pairPowerSet T p.1 p.2 ∩ powerSet T u).ncard := Finset.sum_comm
  have h2 : (UX ∩ UY).ncard ≤
      ∑ p ∈ idxX k₁ k₂ M, ∑ q ∈ idxY k₁ k₂,
        (pairPowerSet T p.1 p.2 ∩ pairPowerSet T q.1 q.2).ncard := by
    calc (UX ∩ UY).ncard
        = (⋃ q ∈ idxY k₁ k₂, (UX ∩ pairPowerSet T q.1 q.2)).ncard := by
          congr 1; exact Set.inter_iUnion₂ _ _
      _ ≤ ∑ q ∈ idxY k₁ k₂, (UX ∩ pairPowerSet T q.1 q.2).ncard :=
          ncard_biUnion_le (idxY k₁ k₂) _
      _ ≤ ∑ q ∈ idxY k₁ k₂, ∑ p ∈ idxX k₁ k₂ M,
            (pairPowerSet T p.1 p.2 ∩ pairPowerSet T q.1 q.2).ncard := by
          refine Finset.sum_le_sum fun q _ ↦ ?_
          rw [Set.iUnion₂_inter]
          exact ncard_biUnion_le (idxX k₁ k₂ M) _
      _ = ∑ p ∈ idxX k₁ k₂ M, ∑ q ∈ idxY k₁ k₂,
            (pairPowerSet T p.1 p.2 ∩ pairPowerSet T q.1 q.2).ncard := Finset.sum_comm
  have hA_le : (UX ∩ A).ncard ≤
      (∑ p ∈ idxX k₁ k₂ M, ∑ u ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ),
        (pairPowerSet T p.1 p.2 ∩ powerSet T u).ncard) +
      (∑ p ∈ idxX k₁ k₂ M, ∑ q ∈ idxY k₁ k₂,
        (pairPowerSet T p.1 p.2 ∩ pairPowerSet T q.1 q.2).ncard) :=
    (Set.ncard_le_ncard hsubA (Set.toFinite _)).trans ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add h1 h2))
  have hZ_le : (UX \ A).ncard ≤ ∑ z ∈ idxZ k₁ k₂, (pairPowerSet T z.1 z.2).ncard :=
    (Set.ncard_le_ncard hsubZ (Set.toFinite _)).trans (ncard_biUnion_le (idxZ k₁ k₂) _)
  have hZ_eq := two_mul_sum_ncard_pairPowerSet_idxZ_eq h hk.le
  change 2 * UX.ncard ≤ _
  omega

/-! ### 4. Pairwise `pairPowerSet` intersection bounds (Lemma 2.12) -/

private theorem inter_pairPowerSet_of_int_bounds (h : IsBallTilingSet k₁ k₂ T) (hk : k₂ ≤ k₁)
    {p q : ℤ × ℤ} (hne : p ≠ q) (hle : q.2 - p.1 ≤ p.2 - q.1)
    (hb : -(k₁ : ℤ) ≤ p.1 ∧ p.1 ≤ (k₂ : ℤ) ∧ p.1 ≠ 0 ∧
      -(k₂ : ℤ) ≤ p.2 ∧ p.2 ≤ (k₁ : ℤ) ∧ p.2 ≠ 0 ∧
      -(k₁ : ℤ) ≤ q.1 ∧ q.1 ≤ (k₂ : ℤ) ∧ q.1 ≠ 0 ∧
      -(k₂ : ℤ) ≤ q.2 ∧ q.2 ≤ (k₁ : ℤ) ∧ q.2 ≠ 0 ∧
      -2 * (k₂ : ℤ) ≤ q.2 - p.1 ∧ q.2 - p.1 ≤ (k₁ : ℤ) + (k₂ : ℤ) ∧ q.2 - p.1 ≠ 0) :
    (pairPowerSet T p.1 p.2 ∩ pairPowerSet T q.1 q.2).ncard ≤
      (if -p.1 = q.2 then 2 else 1) * psi T (p.2 - q.1) (-p.1) q.2 +
      (if -q.1 = p.2 then 2 else 1) * psi T (q.2 - p.1) (-q.1) p.2 +
      (if (k₁ : ℤ) + (k₂ : ℤ) + 1 ≤ p.2 - q.1 then
        psiPow T (p.2 - q.1) (q.2 - p.1) else 0) := by
  have hgen := ncard_pairPowerSet_inter_pairPowerSet_le_general h hk
    (mem_puncturedIcc_left k₁ k₂ p.1 hb.1 hb.2.1 hb.2.2.1)
    (mem_puncturedIcc_of_bounds k₁ k₂ p.2 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1)
    (mem_puncturedIcc_left k₁ k₂ q.1 hb.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.1)
    (mem_puncturedIcc_of_bounds k₁ k₂ q.2 hb.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2.1
      hb.2.2.2.2.2.2.2.2.2.2.2.1)
    hne hle
    (mem_puncturedIcc_diff k₁ k₂ (q.2 - p.1) hb.2.2.2.2.2.2.2.2.2.2.2.2.1
      hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
  simpa only [Int.lt_iff_add_one_le] using hgen

private theorem inter_pairPowerSet_swap_of_int_bounds (h : IsBallTilingSet k₁ k₂ T) (hk : k₂ ≤ k₁)
    {p q : ℤ × ℤ} (hne : p ≠ q) (hle : p.2 - q.1 ≤ q.2 - p.1)
    (hb : -(k₁ : ℤ) ≤ p.1 ∧ p.1 ≤ (k₂ : ℤ) ∧ p.1 ≠ 0 ∧
      -(k₂ : ℤ) ≤ p.2 ∧ p.2 ≤ (k₁ : ℤ) ∧ p.2 ≠ 0 ∧
      -(k₁ : ℤ) ≤ q.1 ∧ q.1 ≤ (k₂ : ℤ) ∧ q.1 ≠ 0 ∧
      -(k₂ : ℤ) ≤ q.2 ∧ q.2 ≤ (k₁ : ℤ) ∧ q.2 ≠ 0 ∧
      -2 * (k₂ : ℤ) ≤ p.2 - q.1 ∧ p.2 - q.1 ≤ (k₁ : ℤ) + (k₂ : ℤ) ∧ p.2 - q.1 ≠ 0) :
    (pairPowerSet T p.1 p.2 ∩ pairPowerSet T q.1 q.2).ncard ≤
      (if -p.1 = q.2 then 2 else 1) * psi T (p.2 - q.1) (-p.1) q.2 +
      (if -q.1 = p.2 then 2 else 1) * psi T (q.2 - p.1) (-q.1) p.2 +
      (if (k₁ : ℤ) + (k₂ : ℤ) + 1 ≤ q.2 - p.1 then
        psiPow T (q.2 - p.1) (p.2 - q.1) else 0) := by
  rw [Set.inter_comm]
  have hgen := inter_pairPowerSet_of_int_bounds h hk hne.symm hle (by omega)
  omega

/-- Pairwise intersection bound for `p ∈ 𝒳₁` and `q ∈ 𝒴`. -/
theorem inter_pairPowerSet_idxX1_idxY_le (h : IsBallTilingSet k₁ k₂ T)
    (hk : k₂ < k₁) {p q : ℤ × ℤ} (hp : p ∈ idxX1 k₁ k₂) (hq : q ∈ idxY k₁ k₂) :
    (pairPowerSet T p.1 p.2 ∩ pairPowerSet T q.1 q.2).ncard ≤
      (if -p.1 = q.2 then 2 else 1) * psi T (p.2 - q.1) (-p.1) q.2 +
      (if -q.1 = p.2 then 2 else 1) * psi T (q.2 - p.1) (-q.1) p.2 +
      (if (k₁ : ℤ) + (k₂ : ℤ) + 1 ≤ q.2 - p.1 then psiPow T (q.2 - p.1) (p.2 - q.1) else 0) := by
  simp only [idxX1_def, idxY_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    mem_puncturedIcc] at hp hq
  have hne : p ≠ q := fun heq ↦ by rw [heq] at hp; omega
  by_cases hle : p.2 - q.1 ≤ q.2 - p.1
  · exact inter_pairPowerSet_swap_of_int_bounds h hk.le hne hle (by omega)
  · have hgen := inter_pairPowerSet_of_int_bounds h hk.le hne (by omega) (by omega)
    have hzero1 : ¬ ((k₁ : ℤ) + (k₂ : ℤ) + 1 ≤ p.2 - q.1) := by omega
    have hzero2 : ¬ ((k₁ : ℤ) + (k₂ : ℤ) + 1 ≤ q.2 - p.1) := by omega
    simp only [hzero1, hzero2, ite_false] at hgen ⊢; exact hgen

/-- Pairwise intersection bound for `p ∈ 𝒳₂` and `q ∈ 𝒴` with `q.1 ≠ p.2`. -/
theorem inter_pairPowerSet_idxX2_idxY_ne_le (h : IsBallTilingSet k₁ k₂ T)
    (hk : k₂ < k₁) (hM : M ≤ k₁ - k₂) {p q : ℤ × ℤ}
    (hp : p ∈ idxX2 k₂ M) (hq : q ∈ idxY k₁ k₂) (hne2 : q.1 ≠ p.2) :
    (pairPowerSet T p.1 p.2 ∩ pairPowerSet T q.1 q.2).ncard ≤
      (if -p.1 = q.2 then 2 else 1) * psi T (p.2 - q.1) (-p.1) q.2 +
      (if -q.1 = p.2 then 2 else 1) * psi T (q.2 - p.1) (-q.1) p.2 +
      (if (k₁ : ℤ) + (k₂ : ℤ) + 1 ≤ q.2 - p.1 then psiPow T (q.2 - p.1) (p.2 - q.1) else 0) := by
  have hM_int : (M : ℤ) ≤ (k₁ : ℤ) - (k₂ : ℤ) := by omega
  simp only [idxX2_def, idxY_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    mem_puncturedIcc] at hp hq
  have hne : p ≠ q := fun heq ↦ by rw [heq] at hp; omega
  by_cases hle : p.2 - q.1 ≤ q.2 - p.1
  · exact inter_pairPowerSet_swap_of_int_bounds h hk.le hne hle (by omega)
  · have hgen := inter_pairPowerSet_of_int_bounds h hk.le hne (by omega) (by omega)
    have hzero1 : ¬ ((k₁ : ℤ) + (k₂ : ℤ) + 1 ≤ p.2 - q.1) := by omega
    have hzero2 : ¬ ((k₁ : ℤ) + (k₂ : ℤ) + 1 ≤ q.2 - p.1) := by omega
    simp only [hzero1, hzero2, ite_false] at hgen ⊢; exact hgen

/-- Pairwise intersection bound for distinct `p, q ∈ 𝒳₁` with `q.2 - p.1 ≤ p.2 - q.1`. -/
theorem inter_pairPowerSet_idxX1_idxX1_le (h : IsBallTilingSet k₁ k₂ T)
    (hk : k₂ < k₁) {p q : ℤ × ℤ} (hp : p ∈ idxX1 k₁ k₂) (hq : q ∈ idxX1 k₁ k₂)
    (hne : q ≠ p) (hle : q.2 - p.1 ≤ p.2 - q.1) :
    (pairPowerSet T p.1 p.2 ∩ pairPowerSet T q.1 q.2).ncard ≤
      (if -p.1 = q.2 then 2 else 1) * psi T (p.2 - q.1) (-p.1) q.2 +
      (if -q.1 = p.2 then 2 else 1) * psi T (q.2 - p.1) (-q.1) p.2 +
      (if (k₁ : ℤ) + (k₂ : ℤ) + 1 ≤ p.2 - q.1 then psiPow T (p.2 - q.1) (q.2 - p.1) else 0) := by
  have hne_c : q.1 ≠ p.1 ∨ q.2 ≠ p.2 := by
    by_contra hall; push Not at hall; exact hne (Prod.ext hall.1 hall.2)
  simp only [idxX1_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp hq
  exact inter_pairPowerSet_of_int_bounds h hk.le hne.symm hle (by omega)

/-- Pairwise intersection bound for `p ∈ 𝒳₁` and `q ∈ 𝒳₂`. -/
theorem inter_pairPowerSet_idxX1_idxX2_le (h : IsBallTilingSet k₁ k₂ T)
    (hk : k₂ < k₁) (hM : M ≤ k₁ - k₂) {p q : ℤ × ℤ}
    (hp : p ∈ idxX1 k₁ k₂) (hq : q ∈ idxX2 k₂ M) :
    (pairPowerSet T p.1 p.2 ∩ pairPowerSet T q.1 q.2).ncard ≤
      (if -p.1 = q.2 then 2 else 1) * psi T (p.2 - q.1) (-p.1) q.2 +
      (if -q.1 = p.2 then 2 else 1) * psi T (q.2 - p.1) (-q.1) p.2 +
      (if (k₁ : ℤ) + (k₂ : ℤ) + 1 ≤ p.2 - q.1 then psiPow T (p.2 - q.1) (q.2 - p.1) else 0) := by
  have hM_int : (M : ℤ) ≤ (k₁ : ℤ) - (k₂ : ℤ) := by omega
  simp only [idxX1_def, idxX2_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    mem_puncturedIcc] at hp hq
  have hne : p ≠ q := fun heq ↦ by rw [heq] at hp; omega
  by_cases hle : q.2 - p.1 ≤ p.2 - q.1
  · exact inter_pairPowerSet_of_int_bounds h hk.le hne hle (by omega)
  · have hgen := inter_pairPowerSet_swap_of_int_bounds h hk.le hne (by omega) (by omega)
    have hzero1 : ¬ ((k₁ : ℤ) + (k₂ : ℤ) + 1 ≤ q.2 - p.1) := by omega
    have hzero2 : ¬ ((k₁ : ℤ) + (k₂ : ℤ) + 1 ≤ p.2 - q.1) := by omega
    simp only [hzero1, hzero2, ite_false] at hgen ⊢; exact hgen

/-- Pairwise intersection bound for distinct `p, q ∈ 𝒳₂`. -/
theorem inter_pairPowerSet_idxX2_idxX2_le (h : IsBallTilingSet k₁ k₂ T)
    (hk : k₂ < k₁) (hM : M ≤ k₁ - k₂) {p q : ℤ × ℤ}
    (hp : p ∈ idxX2 k₂ M) (hq : q ∈ idxX2 k₂ M) (hne : q ≠ p) :
    (pairPowerSet T p.1 p.2 ∩ pairPowerSet T q.1 q.2).ncard ≤
      (if -p.1 = q.2 then 2 else 1) * psi T (p.2 - q.1) (-p.1) q.2 +
      (if -q.1 = p.2 then 2 else 1) * psi T (q.2 - p.1) (-q.1) p.2 := by
  have hM_int : (M : ℤ) ≤ (k₁ : ℤ) - (k₂ : ℤ) := by omega
  simp only [idxX2_def, Finset.mem_product, Finset.mem_Icc, mem_puncturedIcc] at hp hq
  by_cases hle : q.2 - p.1 ≤ p.2 - q.1
  · have hgen := inter_pairPowerSet_of_int_bounds h hk.le hne.symm hle (by omega)
    have hzero : ¬ ((k₁ : ℤ) + (k₂ : ℤ) + 1 ≤ p.2 - q.1) := by omega
    simp only [hzero, ite_false, add_zero] at hgen; exact hgen
  · have hgen := inter_pairPowerSet_swap_of_int_bounds h hk.le hne.symm (by omega) (by omega)
    have hzero : ¬ ((k₁ : ℤ) + (k₂ : ℤ) + 1 ≤ q.2 - p.1) := by omega
    simp only [hzero, ite_false, add_zero] at hgen; exact hgen

end CommGroup

end IsBallTilingSet

end Papers.arxiv_2505_08495
