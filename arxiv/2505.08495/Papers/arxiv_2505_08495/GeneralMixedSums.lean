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

public import Papers.arxiv_2505_08495.GeneralIndexBounds

/-!
# Section 5 Mixed `ψ` and Power-Set Intersection Bounds for `𝓑(n, 2, k₁, k₂)`

This module formalizes the mixed `ψ`-intersection bounds from Section 5 of `arXiv:2505.08495v1`
(`Lemmas 5.4–5.9`: `\label{m1}`, `\label{l1}`–`\label{l4}`, off-diagonal `𝒳₂ × 𝒳₂`, and
`\label{lc}`, Eq. `(6)` `\label{3eq}`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_08495.IsBallTilingSet.psi_eq_zero_of_sub_mem`,
  `Papers.arxiv_2505_08495.IsBallTilingSet.sum_square_psi_eq_two_mul_idxZ`,
  `Papers.arxiv_2505_08495.IsBallTilingSet.sum_neg_k2_k1_psi_le_two_mul`,
  `Papers.arxiv_2505_08495.IsBallTilingSet.sum_punctured_sq_psi_le_two_mul`:
  reusable vanishing, doubling, and domain-reduction bounds for weighted `ψ` sums.
* `Papers.arxiv_2505_08495.IsBallTilingSet.sum_inter_powerSet_idxX_le`:
  Lemma 5.4, bounding `S₁`.
* `Papers.arxiv_2505_08495.IsBallTilingSet.sum_mixed_idxX1_idxX1_le`,
  `Papers.arxiv_2505_08495.IsBallTilingSet.sum_mixed_idxX1_idxX2_le`,
  `Papers.arxiv_2505_08495.IsBallTilingSet.sum_mixed_idxX1_idxY_literal_le`,
  `Papers.arxiv_2505_08495.IsBallTilingSet.sum_mixed_idxX1_idxY_le`,
  `Papers.arxiv_2505_08495.IsBallTilingSet.sum_mixed_idxX2_idxY_le`:
  Lemmas 5.5–5.8 (`\label{l1}`–`\label{l4}`), bounding `S₂` through `S₅`.
* `Papers.arxiv_2505_08495.IsBallTilingSet.sum_mixed_idxX2_idxX2_le`:
  bound on the off-diagonal `𝒳₂ × 𝒳₂` mixed `ψ` sum.
* `Papers.arxiv_2505_08495.IsBallTilingSet.sum_mixed_five_le_of_four_mul_le`,
  `Papers.arxiv_2505_08495.IsBallTilingSet.sum_mixed_all_le`:
  Lemma 5.9 (`\label{lc}`, Eq. `(6)` `\label{3eq}`), literal `2 * (S₁ + S₂ + S₃ + S₄ + S₅)` bound
  under `4 * k₂ ≤ k₁` and general combined bound on `2 * (S₁ + S₂ + S₃ + S₄ + S₅ + S_{𝒳₂ × 𝒳₂})`.

## Source correspondence

* Section 5, Lemma 5.4 (`\label{m1}`, `L717–733`): `sum_inter_powerSet_idxX_le`.
* Section 5, Lemma 5.5 (`\label{l1}`, `L739–756`): `sum_mixed_idxX1_idxX1_le`.
* Section 5, Lemma 5.6 (`\label{l2}`, `L763–773`): `sum_mixed_idxX1_idxX2_le`.
* Section 5, Lemma 5.7 (`\label{l3}`, `L778–796`): `sum_mixed_idxX1_idxY_literal_le`,
  `sum_mixed_idxX1_idxY_le`.
* Section 5, Lemma 5.8 (`\label{l4}`, `L802–824`): `sum_mixed_idxX2_idxY_le`.
* Section 5, Lemma 5.9 (`\label{lc}`, Eq. `(6)` `\label{3eq}`, `L834–866`):
  `sum_mixed_five_le_of_four_mul_le`, `sum_mixed_idxX2_idxX2_le`, `sum_mixed_all_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_08495

namespace IsBallTilingSet

section CommGroup

variable {k₁ k₂ M : ℕ} {G : Type*} [CommGroup G] {T : Set G}

/-! ### 1. Reusable `ψ`-vanishing and domain-reduction helpers -/

/-- Weighted `ψ(m, a, b)` vanishes whenever `m, a, b ∈ [-k₂, k₁]^*`. -/
theorem psi_eq_zero_of_sub_mem (h : IsBallTilingSet k₁ k₂ T) {m a b : ℤ}
    (hm : m ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (ha : a ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (hb : b ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)) :
    (if a = b then 2 else 1) * psi T m a b = 0 := by
  rw [h.psi_eq_zero_of_mem_puncturedIcc hm ha hb, mul_zero]

private theorem psi_eq_zero_of_bounds' (h : IsBallTilingSet k₁ k₂ T) {m a b : ℤ}
    (hm1 : -(k₂ : ℤ) ≤ m) (hm2 : m ≤ (k₁ : ℤ)) (hm0 : m ≠ 0)
    (ha1 : -(k₂ : ℤ) ≤ a) (ha2 : a ≤ (k₁ : ℤ)) (ha0 : a ≠ 0)
    (hb1 : -(k₂ : ℤ) ≤ b) (hb2 : b ≤ (k₁ : ℤ)) (hb0 : b ≠ 0) :
    psi T m a b = 0 :=
  h.psi_eq_zero_of_mem_puncturedIcc (mem_puncturedIcc_of_bounds k₁ k₂ m hm1 hm2 hm0)
    (mem_puncturedIcc_of_bounds k₁ k₂ a ha1 ha2 ha0)
    (mem_puncturedIcc_of_bounds k₁ k₂ b hb1 hb2 hb0)

private theorem psi_eq_zero_of_bounds (h : IsBallTilingSet k₁ k₂ T) {m a b : ℤ}
    (hm1 : -(k₂ : ℤ) ≤ m) (hm2 : m ≤ (k₁ : ℤ)) (hm0 : m ≠ 0)
    (ha1 : -(k₂ : ℤ) ≤ a) (ha2 : a ≤ (k₁ : ℤ)) (ha0 : a ≠ 0)
    (hb1 : -(k₂ : ℤ) ≤ b) (hb2 : b ≤ (k₁ : ℤ)) (hb0 : b ≠ 0) :
    (if a = b then 2 else 1) * psi T m a b = 0 := by
  rw [psi_eq_zero_of_bounds' h hm1 hm2 hm0 ha1 ha2 ha0 hb1 hb2 hb0, mul_zero]

private theorem psi_zero_eq_zero_of_bounds (h : IsBallTilingSet k₁ k₂ T) {a b : ℤ}
    (ha1 : -(k₂ : ℤ) ≤ a) (ha2 : a ≤ (k₁ : ℤ)) (ha0 : a ≠ 0)
    (hb1 : -(k₂ : ℤ) ≤ b) (hb2 : b ≤ (k₁ : ℤ)) (hb0 : b ≠ 0) :
    psi T 0 a b = 0 := by
  have hemp : {t ∈ T | t ^ (0 : ℤ) ∈ pairPowerSet T a b} = ∅ := by
    ext t; simp only [zpow_zero, Set.mem_sep_iff, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun _ hmem ↦ h.one_notMem_pairPowerSet
      (mem_puncturedIcc_of_bounds k₁ k₂ a ha1 ha2 ha0)
      (mem_puncturedIcc_of_bounds k₁ k₂ b hb1 hb2 hb0) hmem
  rw [psi_def, hemp, Set.ncard_empty]

private theorem disjoint_Icc_punctured (k₁ k₂ : ℕ) :
    Disjoint (Finset.Icc ((k₂ : ℤ) + 1) (k₁ : ℤ)) (puncturedIcc (-(k₂ : ℤ)) (k₂ : ℤ)) :=
  Finset.disjoint_left.mpr fun _ hx1 hx2 ↦ by
    simp only [Finset.mem_Icc, mem_puncturedIcc] at hx1 hx2; omega

private theorem Icc_union_punctured_eq (hk : k₂ ≤ k₁) :
    Finset.Icc ((k₂ : ℤ) + 1) (k₁ : ℤ) ∪ puncturedIcc (-(k₂ : ℤ)) (k₂ : ℤ) =
      puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ) := by
  ext x; simp only [Finset.mem_union, Finset.mem_Icc, mem_puncturedIcc]; omega

private theorem card_filter_sub_eq_countC3 (k₁ k₂ : ℕ) (ℓ : ℤ) :
    ((Finset.Icc ((k₂ : ℤ) + 1) (k₁ : ℤ) ×ˢ puncturedIcc (-(k₂ : ℤ)) (k₂ : ℤ)).filter
      fun p ↦ p.1 - p.2 = ℓ).card = countC3 k₁ k₂ ℓ := by
  rw [countC3_def]
  refine Finset.card_bij (fun p _ ↦ (p.1, -p.2))
    (fun p hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        mem_puncturedIcc] at hp ⊢; omega)
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (by omega))
    (fun q hq ↦ ⟨(q.1, -q.2), by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        mem_puncturedIcc] at hq ⊢; omega, by simp⟩)

private theorem card_filter_add_Icc_punctured_eq (hk : k₂ ≤ k₁) (ℓ : ℤ) :
    ((Finset.Icc ((k₂ : ℤ) + 1) (k₁ : ℤ) ×ˢ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)).filter
      fun p ↦ p.1 + p.2 = ℓ).card = countC1 k₁ k₂ ℓ + countC3 k₁ k₂ ℓ := by
  let A := Finset.Icc ((k₂ : ℤ) + 1) (k₁ : ℤ)
  let B := puncturedIcc (-(k₂ : ℤ)) (k₂ : ℤ)
  have hdisj : Disjoint (A ×ˢ A) (A ×ˢ B) :=
    Finset.disjoint_left.mpr fun p hp1 hp2 ↦ Finset.disjoint_left.mp (disjoint_Icc_punctured k₁ k₂)
      (Finset.mem_product.mp hp1).2 (Finset.mem_product.mp hp2).2
  rw [← Icc_union_punctured_eq hk, Finset.product_union, Finset.filter_union,
    Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
    countC1_def, countC3_def]

private theorem weighted_psi_eq_le_add (c : ℕ) (a b : ℤ) :
    (if a = b then 2 else 1) * c = (if a ≤ b then c else 0) + (if b ≤ a then c else 0) := by
  split_ifs <;> omega

private theorem sum_idxY_union_idxZ_psi_le (h : IsBallTilingSet k₁ k₂ T) (ℓ : ℤ) :
    ∑ r ∈ idxY k₁ k₂ ∪ idxZ k₁ k₂, psi T ℓ r.1 r.2 ≤ T.ncard :=
  (Nat.le_add_left _ _).trans (sum_psiPow_add_psi_le h ℓ).1

private theorem sum_idxZ_psi_le (h : IsBallTilingSet k₁ k₂ T) (ℓ : ℤ) :
    ∑ r ∈ idxZ k₁ k₂, psi T ℓ r.1 r.2 ≤ T.ncard :=
  (Finset.sum_le_sum_of_subset Finset.subset_union_right).trans (sum_idxY_union_idxZ_psi_le h ℓ)

private theorem sum_Icc_prod_punctured_psi_le (h : IsBallTilingSet k₁ k₂ T) {U : Finset ℤ}
    (hU : U ⊆ Finset.Icc ((k₂ : ℤ) + 1) (k₁ : ℤ)) (ℓ : ℤ) :
    ∑ r ∈ U ×ˢ puncturedIcc (-(k₂ : ℤ)) (k₂ : ℤ), psi T ℓ r.1 r.2 ≤ T.ncard := by
  refine (sum_le_sum_of_injOn _ (idxY k₁ k₂ ∪ idxZ k₁ k₂) (fun r ↦ (r.2, r.1)) _ _
    (fun r hr ↦ ?_)
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ heq ↦ Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1)
    (fun _ _ ↦ by rw [psi_comm])).trans (sum_idxY_union_idxZ_psi_le h ℓ)
  obtain ⟨hr1, hr2⟩ := Finset.mem_product.mp hr
  have hr1' := Finset.mem_Icc.mp (hU hr1)
  simp only [Finset.mem_union, idxY_def, Finset.mem_filter, Finset.mem_product,
    mem_puncturedIcc] at hr2 ⊢; omega

private theorem sum_filter_le_pairOp_mul {α β : Type*} (U : Finset α)
    (A B : Finset ℤ) (R : Finset β) (L : Finset ℤ) (op : ℤ × ℤ → ℤ)
    (Q : α → Prop) (φ : α → (ℤ × ℤ) × β) (g : α → ℕ) (w : ℤ → β → ℕ)
    (hzero : ∀ u ∈ U, ¬ Q u → g u = 0)
    (hmaps : ∀ u ∈ U, Q u → (φ u).1 ∈ A ×ˢ B ∧ (φ u).2 ∈ R ∧ op (φ u).1 ∈ L)
    (hinj : Set.InjOn φ {u ∈ U | Q u})
    (hle : ∀ u ∈ U, Q u → g u ≤ w (op (φ u).1) (φ u).2) :
    ∑ u ∈ U, g u ≤ ∑ ℓ ∈ L, ((A ×ˢ B).filter fun p ↦ op p = ℓ).card * ∑ r ∈ R, w ℓ r := by
  classical
  let P : (ℤ × ℤ) × β → Prop := fun q ↦ op q.1 ∈ L
  have h1 : ∑ u ∈ U, g u ≤ ∑ q ∈ ((A ×ˢ B) ×ˢ R).filter P, w (op q.1) q.2 :=
    sum_le_sum_of_injOn_filter U (((A ×ˢ B) ×ˢ R).filter P) Q φ g (fun q ↦ w (op q.1) q.2)
      hzero (fun u hu hQ ↦ by
        obtain ⟨h1, h2, h3⟩ := hmaps u hu hQ
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, h3⟩)
      hinj hle
  exact h1.trans (sum_pairOp_mul_le A B R L op P (fun _ _ hP ↦ hP) w)

/-- Doubling identity for the weighted `ψ` sum over `[k₂ + 1, k₁]²` in terms of `𝒵`. -/
theorem sum_square_psi_eq_two_mul_idxZ (ℓ : ℤ) :
    ∑ p ∈ Finset.Icc ((k₂ : ℤ) + 1) (k₁ : ℤ) ×ˢ Finset.Icc ((k₂ : ℤ) + 1) (k₁ : ℤ),
      (if p.1 = p.2 then 2 else 1) * psi T ℓ p.1 p.2 =
      2 * ∑ r ∈ idxZ k₁ k₂, psi T ℓ r.1 r.2 := by
  let A := Finset.Icc ((k₂ : ℤ) + 1) (k₁ : ℤ)
  have h1 : ∑ p ∈ A ×ˢ A, (if p.1 = p.2 then 2 else 1) * psi T ℓ p.1 p.2 =
      ∑ p ∈ (A ×ˢ A).filter (fun p : ℤ × ℤ ↦ p.1 ≤ p.2), psi T ℓ p.1 p.2 +
        ∑ p ∈ (A ×ˢ A).filter (fun p : ℤ × ℤ ↦ p.2 ≤ p.1), psi T ℓ p.1 p.2 := by
    simp_rw [weighted_psi_eq_le_add, Finset.sum_add_distrib, ← Finset.sum_filter]
  have h2 : ∑ p ∈ (A ×ˢ A).filter (fun p : ℤ × ℤ ↦ p.2 ≤ p.1), psi T ℓ p.1 p.2 =
      ∑ r ∈ idxZ k₁ k₂, psi T ℓ r.1 r.2 := by
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ by
        simp only [idxZ_def, A, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
        omega)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ heq ↦ Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1)
      (fun r hr ↦ by
        simp only [idxZ_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hr
        exact ⟨(r.2, r.1), by
          simp only [A, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]; omega, rfl⟩)
      (fun _ _ ↦ psi_comm _ _ _ _)
  change ∑ p ∈ A ×ˢ A, _ = _
  rw [h1, ← idxZ_def, h2, two_mul]

/-- Bound on the weighted `ψ` sum over `[k₂ + 1, k₁] × [-k₂, k₁]^*` in terms of `𝒴 ∪ 𝒵`. -/
theorem sum_neg_k2_k1_psi_le_two_mul (ℓ : ℤ) :
    ∑ p ∈ Finset.Icc ((k₂ : ℤ) + 1) (k₁ : ℤ) ×ˢ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ),
      (if p.1 = p.2 then 2 else 1) * psi T ℓ p.1 p.2 ≤
      2 * ∑ r ∈ idxY k₁ k₂ ∪ idxZ k₁ k₂, psi T ℓ r.1 r.2 := by
  let A := Finset.Icc ((k₂ : ℤ) + 1) (k₁ : ℤ)
  have hsplit := (Finset.sum_filter_add_sum_filter_not (A ×ˢ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (fun p : ℤ × ℤ ↦ p.2 ≤ (k₂ : ℤ))
    (fun p ↦ (if p.1 = p.2 then 2 else 1) * psi T ℓ p.1 p.2)).symm
  have h1 : ∑ p ∈ (A ×ˢ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)).filter (fun p ↦ p.2 ≤ (k₂ : ℤ)),
      (if p.1 = p.2 then 2 else 1) * psi T ℓ p.1 p.2 ≤
      ∑ r ∈ idxY k₁ k₂, psi T ℓ r.1 r.2 :=
    sum_le_sum_of_injOn _ _ (fun p ↦ (p.2, p.1)) _ _
      (fun p hp ↦ by
        simp only [idxY_def, A, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          mem_puncturedIcc] at hp ⊢; omega)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ heq ↦ Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1)
      (fun p hp ↦ by
        simp only [A, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, mem_puncturedIcc] at hp
        rw [ite_eq_right_iff.mpr (by omega), one_mul, psi_comm])
  have h2 : ∑ p ∈ (A ×ˢ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)).filter (fun p ↦ ¬ p.2 ≤ (k₂ : ℤ)),
      (if p.1 = p.2 then 2 else 1) * psi T ℓ p.1 p.2 =
      2 * ∑ r ∈ idxZ k₁ k₂, psi T ℓ r.1 r.2 := by
    have heq : (A ×ˢ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)).filter (fun p ↦ ¬ p.2 ≤ (k₂ : ℤ)) =
        A ×ˢ A := by
      ext p; simp only [A, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, mem_puncturedIcc]
      omega
    rw [heq]; exact sum_square_psi_eq_two_mul_idxZ ℓ
  rw [hsplit, h2, Finset.sum_union (disjoint_idxY_idxZ k₁ k₂)]; omega

/-- Bound on the weighted `ψ` sum over `([-k₂, k₂]^*)²` in terms of `𝒴 ∪ 𝒵`. -/
theorem sum_punctured_sq_psi_le_two_mul (hk : k₂ ≤ k₁) (ℓ : ℤ) :
    ∑ p ∈ puncturedIcc (-(k₂ : ℤ)) (k₂ : ℤ) ×ˢ puncturedIcc (-(k₂ : ℤ)) (k₂ : ℤ),
      (if p.1 = p.2 then 2 else 1) * psi T ℓ p.1 p.2 ≤
      2 * ∑ r ∈ idxY k₁ k₂ ∪ idxZ k₁ k₂, psi T ℓ r.1 r.2 := by
  let B := puncturedIcc (-(k₂ : ℤ)) (k₂ : ℤ)
  have h1 : ∑ p ∈ B ×ˢ B, (if p.1 = p.2 then 2 else 1) * psi T ℓ p.1 p.2 =
      ∑ p ∈ (B ×ˢ B).filter (fun p : ℤ × ℤ ↦ p.1 ≤ p.2), psi T ℓ p.1 p.2 +
        ∑ p ∈ (B ×ˢ B).filter (fun p : ℤ × ℤ ↦ p.2 ≤ p.1), psi T ℓ p.1 p.2 := by
    simp_rw [weighted_psi_eq_le_add, Finset.sum_add_distrib, ← Finset.sum_filter]
  have hle : ∑ p ∈ (B ×ˢ B).filter (fun p : ℤ × ℤ ↦ p.1 ≤ p.2), psi T ℓ p.1 p.2 ≤
      ∑ r ∈ idxY k₁ k₂, psi T ℓ r.1 r.2 :=
    Finset.sum_le_sum_of_subset fun p hp ↦ by
      simp only [idxY_def, B, Finset.mem_filter, Finset.mem_product, mem_puncturedIcc] at hp ⊢
      omega
  have hge : ∑ p ∈ (B ×ˢ B).filter (fun p : ℤ × ℤ ↦ p.2 ≤ p.1), psi T ℓ p.1 p.2 ≤
      ∑ r ∈ idxY k₁ k₂, psi T ℓ r.1 r.2 :=
    sum_le_sum_of_injOn _ _ (fun p ↦ (p.2, p.1)) _ _
      (fun p hp ↦ by
        simp only [idxY_def, B, Finset.mem_filter, Finset.mem_product, mem_puncturedIcc] at hp ⊢
        omega)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ heq ↦ Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1)
      (fun _ _ ↦ by rw [psi_comm])
  have hsub := Finset.sum_le_sum_of_subset (f := fun r : ℤ × ℤ ↦ psi T ℓ r.1 r.2)
    (Finset.subset_union_left (s₁ := idxY k₁ k₂) (s₂ := idxZ k₁ k₂))
  change ∑ p ∈ B ×ˢ B, _ ≤ _; omega

private theorem sum_square_psi_le_two_mul_ncard (h : IsBallTilingSet k₁ k₂ T) (ℓ : ℤ) :
    ∑ p ∈ Finset.Icc ((k₂ : ℤ) + 1) (k₁ : ℤ) ×ˢ Finset.Icc ((k₂ : ℤ) + 1) (k₁ : ℤ),
      (if p.1 = p.2 then 2 else 1) * psi T ℓ p.1 p.2 ≤ 2 * T.ncard := by
  rw [sum_square_psi_eq_two_mul_idxZ ℓ]
  exact Nat.mul_le_mul_left 2 (sum_idxZ_psi_le h ℓ)

private theorem sum_neg_k2_k1_psi_le_two_mul_ncard (h : IsBallTilingSet k₁ k₂ T) (ℓ : ℤ) :
    ∑ p ∈ Finset.Icc ((k₂ : ℤ) + 1) (k₁ : ℤ) ×ˢ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ),
      (if p.1 = p.2 then 2 else 1) * psi T ℓ p.1 p.2 ≤ 2 * T.ncard :=
  (sum_neg_k2_k1_psi_le_two_mul ℓ).trans (Nat.mul_le_mul_left 2 (sum_idxY_union_idxZ_psi_le h ℓ))

private theorem sum_punctured_sq_psi_le_two_mul_ncard (h : IsBallTilingSet k₁ k₂ T)
    (hk : k₂ ≤ k₁) (ℓ : ℤ) :
    ∑ p ∈ puncturedIcc (-(k₂ : ℤ)) (k₂ : ℤ) ×ˢ puncturedIcc (-(k₂ : ℤ)) (k₂ : ℤ),
      (if p.1 = p.2 then 2 else 1) * psi T ℓ p.1 p.2 ≤ 2 * T.ncard :=
  (sum_punctured_sq_psi_le_two_mul (k₁ := k₁) hk ℓ).trans
    (Nat.mul_le_mul_left 2 (sum_idxY_union_idxZ_psi_le h ℓ))

/-! ### 2. Intersection sums `S₁` through `S₅`, `𝒳₂ × 𝒳₂`, and Lemma 5.9 -/

private theorem sum_inter_powerSet_box_le (h : IsBallTilingSet k₁ k₂ T)
    (hk : k₂ ≤ k₁) {S : Finset (ℤ × ℤ)} {U R : Finset ℤ}
    (hU : U ⊆ Finset.Icc ((k₂ : ℤ) + 1) (k₁ : ℤ))
    (hR : R ⊆ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (hS : ∀ p ∈ S, -p.1 ∈ U ∧ p.2 ∈ R) :
    ∑ p ∈ S, ∑ u ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ),
      (pairPowerSet T p.1 p.2 ∩ powerSet T u).ncard ≤
      ∑ ℓ ∈ Finset.Icc ((k₁ : ℤ) + (k₂ : ℤ) + 1) (2 * (k₁ : ℤ)),
        countC1 k₁ k₂ ℓ * ∑ j ∈ R, psiPow T ℓ j := by
  let I := puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)
  let L := Finset.Icc ((k₁ : ℤ) + (k₂ : ℤ) + 1) (2 * (k₁ : ℤ))
  let A := Finset.Icc ((k₂ : ℤ) + 1) (k₁ : ℤ)
  have hle_pt : ∀ x ∈ S ×ˢ I,
      (pairPowerSet T x.1.1 x.1.2 ∩ powerSet T x.2).ncard ≤
        if (k₁ : ℤ) + (k₂ : ℤ) + 1 ≤ x.2 - x.1.1 then psiPow T (x.2 - x.1.1) x.1.2 else 0 := by
    intro x hx
    have hp := hS x.1 (Finset.mem_product.mp hx).1
    have hu1 := Finset.mem_Icc.mp (hU hp.1)
    have hr2 := mem_puncturedIcc.mp (hR hp.2)
    exact ncard_pairPowerSet_inter_powerSet_le h hk
      (mem_puncturedIcc_of_bounds k₂ k₁ x.1.1 (by omega) (by omega) (by omega))
      (mem_puncturedIcc_of_bounds k₁ k₂ x.1.2 (by omega) (by omega) (by omega))
      (Finset.mem_product.mp hx).2
  rw [← Finset.sum_product']
  refine (sum_filter_le_pairOp_mul (S ×ˢ I) U A R L (fun p ↦ p.1 + p.2)
    (fun x ↦ (k₁ : ℤ) + (k₂ : ℤ) + 1 ≤ x.2 - x.1.1) (fun x ↦ ((-x.1.1, x.2), x.1.2)) _
    (fun ℓ j ↦ psiPow T ℓ j)
    (fun x hx hP ↦ by
      have h1 := hle_pt x hx
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hP] at h1; exact Nat.eq_zero_of_le_zero h1)
    (fun x hx hP ↦ by
      have hp := hS x.1 (Finset.mem_product.mp hx).1
      have hu1 := Finset.mem_Icc.mp (hU hp.1)
      have hx2 := (Finset.mem_product.mp hx).2
      simp only [A, L, I, Finset.mem_product, Finset.mem_Icc, mem_puncturedIcc] at hx2 ⊢
      exact ⟨⟨hp.1, by omega⟩, hp.2, by omega⟩)
    (fun _ _ _ _ heq ↦ by
      simp only [Prod.mk.injEq] at heq; exact Prod.ext (Prod.ext (by omega) heq.2) heq.1.2)
    (fun x hx hP ↦ by
      have h1 := hle_pt x hx; rw [ite_eq_left_iff.mpr fun h ↦ absurd hP h] at h1
      exact h1.trans (by ring_nf; exact le_rfl))).trans
    (Finset.sum_le_sum fun ℓ _ ↦ Nat.mul_le_mul_right _ ?_)
  rw [countC1_def]
  exact Finset.card_le_card fun p hp ↦ by
    have hp' := Finset.mem_filter.mp hp; have hp1 := Finset.mem_product.mp hp'.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hU hp1.1, hp1.2⟩, hp'.2⟩

/-! #### Lemma 5.4 -/

/-- Lemma 5.4: upper bound on
`S₁ = ∑_{(i, j) ∈ 𝒳} ∑_{u ∈ [-k₂, k₁]^*} |S(i, j) ∩ T^{(u)}|`. -/
theorem sum_inter_powerSet_idxX_le (h : IsBallTilingSet k₁ k₂ T)
    (hk : k₂ ≤ k₁) (hM : M ≤ k₁ - k₂) :
    ∑ p ∈ idxX k₁ k₂ M, ∑ u ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ),
      (pairPowerSet T p.1 p.2 ∩ powerSet T u).ncard ≤
      ∑ ℓ ∈ Finset.Icc ((k₁ : ℤ) + (k₂ : ℤ) + 1) (2 * (k₁ : ℤ)),
        countC1 k₁ k₂ ℓ * ∑ j ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ), psiPow T ℓ j := by
  let I := puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)
  let A := Finset.Icc ((k₂ : ℤ) + 1) (k₁ : ℤ)
  let AM := Finset.Icc ((k₂ : ℤ) + 1) ((k₂ : ℤ) + (M : ℤ))
  let B := puncturedIcc (-(k₂ : ℤ)) (k₂ : ℤ)
  have hAI : A ⊆ I := fun x hx ↦ by
    simp only [A, I, Finset.mem_Icc, mem_puncturedIcc] at hx ⊢; omega
  have hBI : B ⊆ I := fun x hx ↦ by
    simp only [B, I, mem_puncturedIcc] at hx ⊢; omega
  have hAMA : AM ⊆ A := fun x hx ↦ by simp only [AM, A, Finset.mem_Icc] at hx ⊢; omega
  have hX1 := sum_inter_powerSet_box_le h hk (U := A) (R := A) Finset.Subset.rfl hAI
    (S := idxX1 k₁ k₂) fun p hp ↦ by
      simp only [idxX1_def, A, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      omega
  have hX2 := sum_inter_powerSet_box_le h hk (S := idxX2 k₂ M) (U := AM) (R := B) hAMA hBI
    fun p hp ↦ by
      simp only [idxX2_def, AM, B, Finset.mem_product, Finset.mem_Icc, mem_puncturedIcc] at hp ⊢
      omega
  rw [idxX_def, Finset.sum_union (disjoint_idxX1_idxX2 k₁ k₂ M)]
  refine (Nat.add_le_add hX1 hX2).trans ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  rw [← Nat.mul_add, ← Finset.sum_union (disjoint_Icc_punctured k₁ k₂),
    Icc_union_punctured_eq hk]

/-! #### Lemma 5.5 -/

/-- Lemma 5.5: upper bound on `S₂` over `𝒳₁ × 𝒳₁`. -/
theorem sum_mixed_idxX1_idxX1_le (h : IsBallTilingSet k₁ k₂ T) :
    ∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ idxX1 k₁ k₂,
      (if -p.1 = q.2 then 2 else 1) * psi T (p.2 - q.1) (-p.1) q.2 ≤
      ∑ ℓ ∈ Finset.Icc ((k₁ : ℤ) + 1) (2 * (k₁ : ℤ)),
        2 * countC1 k₁ k₂ ℓ * ∑ r ∈ idxZ k₁ k₂, psi T ℓ r.1 r.2 := by
  let L := Finset.Icc ((k₁ : ℤ) + 1) (2 * (k₁ : ℤ))
  let A := Finset.Icc ((k₂ : ℤ) + 1) (k₁ : ℤ)
  rw [← Finset.sum_product']
  refine (sum_filter_le_pairOp_mul (idxX1 k₁ k₂ ×ˢ idxX1 k₁ k₂) A A (A ×ˢ A) L (fun p ↦ p.1 + p.2)
    (fun u ↦ (k₁ : ℤ) + 1 ≤ u.1.2 - u.2.1) (fun u ↦ ((u.1.2, -u.2.1), (-u.1.1, u.2.2))) _
    (fun ℓ r ↦ (if r.1 = r.2 then 2 else 1) * psi T ℓ r.1 r.2)
    (fun u hu _ ↦ by
      simp only [idxX1_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hu
      exact psi_eq_zero_of_bounds h (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (fun u hu _ ↦ by
      simp only [A, L, idxX1_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hu ⊢
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩)
    (fun _ _ _ _ heq ↦ by
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (Prod.ext (by omega) heq.1.1) (Prod.ext (by omega) heq.2.2))
    (fun _ _ _ ↦ by ring_nf; exact le_rfl)).trans (Finset.sum_le_sum fun ℓ _ ↦ ?_)
  rw [← countC1_def, sum_square_psi_eq_two_mul_idxZ ℓ]; exact le_of_eq (by ring)

/-! #### Lemma 5.6 -/

/-- Lemma 5.6: upper bound on `S₃` over `𝒳₁ × 𝒳₂`. -/
theorem sum_mixed_idxX1_idxX2_le (h : IsBallTilingSet k₁ k₂ T)
    (hk : k₂ ≤ k₁) (hM : M ≤ k₁ - k₂) :
    ∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ idxX2 k₂ M,
      ((if -p.1 = q.2 then 2 else 1) * psi T (p.2 - q.1) (-p.1) q.2 +
       (if -q.1 = p.2 then 2 else 1) * psi T (q.2 - p.1) (-q.1) p.2) ≤
      (M * (k₁ - k₂) + 2 * (k₁ - k₂) * k₂) * T.ncard := by
  let L := Finset.Icc ((k₁ : ℤ) + 1) (2 * (k₁ : ℤ))
  let A := Finset.Icc ((k₂ : ℤ) + 1) (k₁ : ℤ)
  let AM := Finset.Icc ((k₂ : ℤ) + 1) ((k₂ : ℤ) + (M : ℤ))
  let B := puncturedIcc (-(k₂ : ℤ)) (k₂ : ℤ)
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h1 : ∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ idxX2 k₂ M,
        (if -p.1 = q.2 then 2 else 1) * psi T (p.2 - q.1) (-p.1) q.2 ≤
      M * (k₁ - k₂) * T.ncard := by
    rw [← Finset.sum_product']
    refine (sum_filter_le_pairOp_mul (idxX1 k₁ k₂ ×ˢ idxX2 k₂ M) AM A (A ×ˢ B) L
      (fun p ↦ p.1 + p.2) (fun u ↦ (k₁ : ℤ) + 1 ≤ u.1.2 - u.2.1)
      (fun u ↦ ((-u.2.1, u.1.2), (-u.1.1, u.2.2))) _ (fun ℓ r ↦ psi T ℓ r.1 r.2)
      (fun u hu _ ↦ by
        simp only [idxX1_def, idxX2_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          mem_puncturedIcc] at hu
        exact psi_eq_zero_of_bounds h (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (fun u hu _ ↦ by
        simp only [AM, A, B, L, idxX1_def, idxX2_def, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Icc, mem_puncturedIcc] at hu ⊢
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩)
      (fun _ _ _ _ heq ↦ by
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext (Prod.ext (by omega) heq.1.2) (Prod.ext (by omega) heq.2.2))
      (fun u hu _ ↦ by
        simp only [idxX1_def, idxX2_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          mem_puncturedIcc] at hu
        rw [ite_eq_right_iff.mpr (by omega), one_mul]; ring_nf; exact le_rfl)).trans
      ((Finset.sum_le_sum fun ℓ _ ↦ Nat.mul_le_mul_left _
        (sum_Icc_prod_punctured_psi_le h Finset.Subset.rfl ℓ)).trans ?_)
    dsimp only [AM, A]; simp_rw [← countC2_def]; rw [← Finset.sum_mul]
    exact Nat.mul_le_mul_right _ (sum_countC2_le hk L)
  have h2 : ∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ idxX2 k₂ M,
        (if -q.1 = p.2 then 2 else 1) * psi T (q.2 - p.1) (-q.1) p.2 ≤
      2 * (k₁ - k₂) * k₂ * T.ncard := by
    rw [← Finset.sum_product']
    refine (sum_filter_le_pairOp_mul (idxX1 k₁ k₂ ×ˢ idxX2 k₂ M) A B (A ×ˢ A) L
      (fun p ↦ p.1 + p.2) (fun u ↦ (k₁ : ℤ) + 1 ≤ u.2.2 - u.1.1)
      (fun u ↦ ((-u.1.1, u.2.2), (-u.2.1, u.1.2))) _
      (fun ℓ r ↦ (if r.1 = r.2 then 2 else 1) * psi T ℓ r.1 r.2)
      (fun u hu _ ↦ by
        simp only [idxX1_def, idxX2_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          mem_puncturedIcc] at hu
        exact psi_eq_zero_of_bounds h (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (fun u hu _ ↦ by
        simp only [A, B, L, idxX1_def, idxX2_def, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Icc, mem_puncturedIcc] at hu ⊢
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩)
      (fun _ _ _ _ heq ↦ by
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext (Prod.ext (by omega) heq.2.2) (Prod.ext (by omega) heq.1.2))
      (fun _ _ _ ↦ by ring_nf; exact le_rfl)).trans
      ((Finset.sum_le_sum fun ℓ _ ↦ Nat.mul_le_mul_left _
        (sum_square_psi_le_two_mul_ncard h ℓ)).trans ?_)
    dsimp only [A, B]; simp_rw [← countC3_def]; rw [← Finset.sum_mul, ← mul_assoc]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right 2
      (sum_countC3_le hk (L := L) fun ℓ hℓ ↦ (Finset.mem_Icc.mp hℓ).1)).trans_eq (by ring))
  exact (Nat.add_le_add h1 h2).trans_eq (by rw [Nat.add_mul])

/-! #### Lemma 5.7 -/

/-- Literal Lemma 5.7: unweighted upper bound on `S₄` over `𝒳₁ × 𝒴`. -/
theorem sum_mixed_idxX1_idxY_literal_le (h : IsBallTilingSet k₁ k₂ T) (hk : k₂ ≤ k₁) :
    ∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ idxY k₁ k₂,
      (psi T (p.2 - q.1) (-p.1) q.2 + psi T (q.2 - p.1) (-q.1) p.2) ≤
    ∑ ℓ ∈ Finset.Icc ((k₁ : ℤ) + 1) (2 * (k₁ : ℤ)),
      ∑ r ∈ Finset.Icc ((k₂ : ℤ) + 1) (k₁ : ℤ) ×ˢ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ),
        countC3 k₁ k₂ ℓ * psi T ℓ r.1 r.2 +
    ∑ ℓ ∈ Finset.Icc ((k₁ : ℤ) + 1) (2 * (k₁ : ℤ)),
      ∑ r ∈ puncturedIcc (-(k₂ : ℤ)) (k₂ : ℤ) ×ˢ Finset.Icc ((k₂ : ℤ) + 1) (k₁ : ℤ),
        (countC1 k₁ k₂ ℓ + countC3 k₁ k₂ ℓ) * psi T ℓ (-r.1) r.2 := by
  let L := Finset.Icc ((k₁ : ℤ) + 1) (2 * (k₁ : ℤ))
  let A := Finset.Icc ((k₂ : ℤ) + 1) (k₁ : ℤ)
  let B := puncturedIcc (-(k₂ : ℤ)) (k₂ : ℤ)
  let I := puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h1 : ∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ idxY k₁ k₂, psi T (p.2 - q.1) (-p.1) q.2 ≤
      ∑ ℓ ∈ L, ∑ r ∈ A ×ˢ I, countC3 k₁ k₂ ℓ * psi T ℓ r.1 r.2 := by
    rw [← Finset.sum_product']
    refine (sum_filter_le_pairOp_mul (idxX1 k₁ k₂ ×ˢ idxY k₁ k₂) A B (A ×ˢ I) L
      (fun p ↦ p.1 - p.2) (fun u ↦ (k₁ : ℤ) + 1 ≤ u.1.2 - u.2.1)
      (fun u ↦ ((u.1.2, u.2.1), (-u.1.1, u.2.2)))
      (fun u ↦ psi T (u.1.2 - u.2.1) (-u.1.1) u.2.2) (fun ℓ r ↦ psi T ℓ r.1 r.2)
      (fun u hu _ ↦ by
        simp only [idxX1_def, idxY_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          mem_puncturedIcc] at hu
        exact psi_eq_zero_of_bounds' h (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (fun u hu _ ↦ by
        simp only [A, B, I, L, idxX1_def, idxY_def, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Icc, mem_puncturedIcc] at hu ⊢
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩)
      (fun _ _ _ _ heq ↦ by
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext (Prod.ext (by omega) heq.1.1) (Prod.ext heq.1.2 heq.2.2))
      (fun _ _ _ ↦ le_rfl)).trans (Finset.sum_le_sum fun ℓ _ ↦ ?_)
    dsimp only [A, B]; rw [card_filter_sub_eq_countC3, Finset.mul_sum]
  have h2 : ∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ idxY k₁ k₂, psi T (q.2 - p.1) (-q.1) p.2 ≤
      ∑ ℓ ∈ L, ∑ r ∈ B ×ˢ A, (countC1 k₁ k₂ ℓ + countC3 k₁ k₂ ℓ) * psi T ℓ (-r.1) r.2 := by
    rw [← Finset.sum_product']
    refine (sum_filter_le_pairOp_mul (idxX1 k₁ k₂ ×ˢ idxY k₁ k₂) A I (B ×ˢ A) L
      (fun p ↦ p.1 + p.2) (fun u ↦ (k₁ : ℤ) + 1 ≤ u.2.2 - u.1.1)
      (fun u ↦ ((-u.1.1, u.2.2), (u.2.1, u.1.2)))
      (fun u ↦ psi T (u.2.2 - u.1.1) (-u.2.1) u.1.2) (fun ℓ r ↦ psi T ℓ (-r.1) r.2)
      (fun u hu _ ↦ by
        simp only [idxX1_def, idxY_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          mem_puncturedIcc] at hu
        exact psi_eq_zero_of_bounds' h (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (fun u hu _ ↦ by
        simp only [A, B, I, L, idxX1_def, idxY_def, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Icc, mem_puncturedIcc] at hu ⊢
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩)
      (fun _ _ _ _ heq ↦ by
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext (Prod.ext (by omega) heq.2.2) (Prod.ext heq.2.1 heq.1.2))
      (fun _ _ _ ↦ by ring_nf; exact le_rfl)).trans (Finset.sum_le_sum fun ℓ _ ↦ ?_)
    dsimp only [A, I]; rw [card_filter_add_Icc_punctured_eq hk, Finset.mul_sum]
  exact Nat.add_le_add h1 h2

/-- Lemma 5.7: multiplicity-weighted upper bound on `S₄` over `𝒳₁ × 𝒴`. -/
theorem sum_mixed_idxX1_idxY_le (h : IsBallTilingSet k₁ k₂ T) (hk : k₂ ≤ k₁) :
    ∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ idxY k₁ k₂,
      ((if -p.1 = q.2 then 2 else 1) * psi T (p.2 - q.1) (-p.1) q.2 +
       (if -q.1 = p.2 then 2 else 1) * psi T (q.2 - p.1) (-q.1) p.2) ≤
      3 * (k₁ - k₂) * k₂ * T.ncard +
      ∑ ℓ ∈ Finset.Icc ((k₁ : ℤ) + (k₂ : ℤ) + 1) (2 * (k₁ : ℤ)),
        countC1 k₁ k₂ ℓ * ∑ r ∈ idxY k₁ k₂, psi T ℓ r.1 r.2 := by
  let I := puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)
  let A := Finset.Icc ((k₂ : ℤ) + 1) (k₁ : ℤ)
  let B := puncturedIcc (-(k₂ : ℤ)) (k₂ : ℤ)
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h1 : ∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ idxY k₁ k₂,
        (if -p.1 = q.2 then 2 else 1) * psi T (p.2 - q.1) (-p.1) q.2 ≤
      2 * (k₁ - k₂) * k₂ * T.ncard := by
    let L1 := Finset.Icc ((k₁ : ℤ) + 1) ((k₁ : ℤ) + (k₂ : ℤ))
    rw [← Finset.sum_product']
    refine (sum_filter_le_pairOp_mul (idxX1 k₁ k₂ ×ˢ idxY k₁ k₂) A B (A ×ˢ I) L1
      (fun p ↦ p.1 - p.2) (fun u ↦ (k₁ : ℤ) + 1 ≤ u.1.2 - u.2.1)
      (fun u ↦ ((u.1.2, u.2.1), (-u.1.1, u.2.2))) _
      (fun ℓ r ↦ (if r.1 = r.2 then 2 else 1) * psi T ℓ r.1 r.2)
      (fun u hu _ ↦ by
        simp only [idxX1_def, idxY_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          mem_puncturedIcc] at hu
        exact psi_eq_zero_of_bounds h (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (fun u hu _ ↦ by
        simp only [A, B, I, L1, idxX1_def, idxY_def, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Icc, mem_puncturedIcc] at hu ⊢
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩)
      (fun _ _ _ _ heq ↦ by
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext (Prod.ext (by omega) heq.1.1) (Prod.ext heq.1.2 heq.2.2))
      (fun _ _ _ ↦ by ring_nf; exact le_rfl)).trans ?_
    dsimp only [A, B]; simp_rw [card_filter_sub_eq_countC3]
    refine (Finset.sum_le_sum fun ℓ _ ↦
      Nat.mul_le_mul_left _ (sum_neg_k2_k1_psi_le_two_mul_ncard h ℓ)).trans ?_
    rw [← Finset.sum_mul, ← mul_assoc]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right 2
      (sum_countC3_le hk (L := L1) fun ℓ hℓ ↦ (Finset.mem_Icc.mp hℓ).1)).trans_eq (by ring))
  have h2 : ∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ idxY k₁ k₂,
        (if -q.1 = p.2 then 2 else 1) * psi T (q.2 - p.1) (-q.1) p.2 ≤
      (k₁ - k₂) * k₂ * T.ncard +
      ∑ ℓ ∈ Finset.Icc ((k₁ : ℤ) + (k₂ : ℤ) + 1) (2 * (k₁ : ℤ)),
        countC1 k₁ k₂ ℓ * ∑ r ∈ idxY k₁ k₂, psi T ℓ r.1 r.2 := by
    let L1 := Finset.Icc ((k₁ : ℤ) + 1) ((k₁ : ℤ) + (k₂ : ℤ))
    let L2 := Finset.Icc ((k₁ : ℤ) + (k₂ : ℤ) + 1) (2 * (k₁ : ℤ))
    let U := idxX1 k₁ k₂ ×ˢ idxY k₁ k₂
    let f : (ℤ × ℤ) × (ℤ × ℤ) → ℕ :=
      fun u ↦ (if -u.2.1 = u.1.2 then 2 else 1) * psi T (u.2.2 - u.1.1) (-u.2.1) u.1.2
    rw [← Finset.sum_product']
    change ∑ u ∈ U, f u ≤ _
    rw [← Finset.sum_filter_add_sum_filter_not U (fun u ↦ u.2.2 - u.1.1 ≤ (k₁ : ℤ) + (k₂ : ℤ)) f]
    have hBA_sub : B ×ˢ A ⊆ idxY k₁ k₂ := fun r hr ↦ by
      simp only [B, A, idxY_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        mem_puncturedIcc] at hr ⊢; omega
    have hpart1 : ∑ u ∈ U.filter (fun u ↦ u.2.2 - u.1.1 ≤ (k₁ : ℤ) + (k₂ : ℤ)), f u ≤
        (k₁ - k₂) * k₂ * T.ncard := by
      refine (sum_filter_le_pairOp_mul _ I A (B ×ˢ A) L1 (fun p ↦ p.1 + p.2)
        (fun u ↦ (k₁ : ℤ) + 1 ≤ u.2.2 - u.1.1) (fun u ↦ ((u.2.2, -u.1.1), (-u.2.1, u.1.2))) _
        (fun ℓ r ↦ psi T ℓ r.1 r.2)
        (fun u hu _ ↦ by
          simp only [U, idxX1_def, idxY_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
            mem_puncturedIcc] at hu
          exact psi_eq_zero_of_bounds h (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (fun u hu _ ↦ by
          simp only [U, I, B, A, L1, idxX1_def, idxY_def, Finset.mem_filter, Finset.mem_product,
            Finset.mem_Icc, mem_puncturedIcc] at hu ⊢
          exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩)
        (fun _ _ _ _ heq ↦ by
          simp only [Prod.mk.injEq] at heq
          exact Prod.ext (Prod.ext (by omega) heq.2.2) (Prod.ext (by omega) heq.1.1))
        (fun u hu _ ↦ by
          simp only [U, idxX1_def, idxY_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
            mem_puncturedIcc] at hu
          dsimp only [f]; rw [ite_eq_right_iff.mpr (by omega), one_mul]
          ring_nf; exact le_rfl)).trans ((Finset.sum_le_sum fun ℓ _ ↦ Nat.mul_le_mul_left _
            ((Finset.sum_le_sum_of_subset (hBA_sub.trans Finset.subset_union_left)).trans
              (sum_idxY_union_idxZ_psi_le h ℓ))).trans ?_)
      rw [← Finset.sum_mul]
      have hfib : ∀ ℓ ∈ L1, ((I ×ˢ A).filter fun p ↦ p.1 + p.2 = ℓ).card ≤ A.card := fun ℓ _ ↦
        Finset.card_le_card_of_injOn (fun p ↦ p.2)
          (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2)
          (fun p₁ hp₁ p₂ hp₂ heq ↦ by
            have h1' := (Finset.mem_filter.mp hp₁).2
            have h2' := (Finset.mem_filter.mp hp₂).2
            dsimp only at h1' h2' heq; exact Prod.ext (by omega) heq)
      have hL1card : L1.card = k₂ := by dsimp only [L1]; rw [Int.card_Icc]; omega
      have hAcard : A.card = k₁ - k₂ := by dsimp only [A]; rw [Int.card_Icc]; omega
      exact Nat.mul_le_mul_right _ (calc
        ∑ ℓ ∈ L1, ((I ×ˢ A).filter fun p ↦ p.1 + p.2 = ℓ).card ≤ ∑ _ ∈ L1, A.card :=
          Finset.sum_le_sum hfib
        _ = (k₁ - k₂) * k₂ := by rw [Finset.sum_const, smul_eq_mul, hL1card, hAcard, mul_comm])
    have hpart2 : ∑ u ∈ U.filter (fun u ↦ ¬ u.2.2 - u.1.1 ≤ (k₁ : ℤ) + (k₂ : ℤ)), f u ≤
        ∑ ℓ ∈ L2, countC1 k₁ k₂ ℓ * ∑ r ∈ idxY k₁ k₂, psi T ℓ r.1 r.2 := by
      refine (sum_filter_le_pairOp_mul _ A A (B ×ˢ A) L2 (fun p ↦ p.1 + p.2) (fun _ ↦ True)
        (fun u ↦ ((u.2.2, -u.1.1), (-u.2.1, u.1.2))) _ (fun ℓ r ↦ psi T ℓ r.1 r.2)
        (fun _ _ h ↦ absurd trivial h)
        (fun u hu _ ↦ by
          simp only [U, A, B, L2, idxX1_def, idxY_def, Finset.mem_filter, Finset.mem_product,
            Finset.mem_Icc, mem_puncturedIcc] at hu ⊢
          exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩)
        (fun _ _ _ _ heq ↦ by
          simp only [Prod.mk.injEq] at heq
          exact Prod.ext (Prod.ext (by omega) heq.2.2) (Prod.ext (by omega) heq.1.1))
        (fun u hu _ ↦ by
          simp only [U, idxX1_def, idxY_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
            mem_puncturedIcc] at hu
          dsimp only [f]; rw [ite_eq_right_iff.mpr (by omega), one_mul]
          ring_nf; exact le_rfl)).trans (Finset.sum_le_sum fun ℓ _ ↦ ?_)
      rw [← countC1_def]; exact Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset hBA_sub)
    exact Nat.add_le_add hpart1 hpart2
  calc _ ≤ 2 * (k₁ - k₂) * k₂ * T.ncard + ((k₁ - k₂) * k₂ * T.ncard + _) := Nat.add_le_add h1 h2
    _ = 3 * (k₁ - k₂) * k₂ * T.ncard + _ := by ring

/-! #### Lemma 5.8 -/

private theorem sum_mixed_idxX2_idxY_unfiltered_le (h : IsBallTilingSet k₁ k₂ T)
    (hk : k₂ ≤ k₁) (hM : M ≤ k₁ - k₂) :
    ∑ p ∈ idxX2 k₂ M, ∑ q ∈ idxY k₁ k₂,
      ((if -p.1 = q.2 then 2 else 1) * psi T (p.2 - q.1) (-p.1) q.2 +
       (if -q.1 = p.2 then 2 else 1) * psi T (q.2 - p.1) (-q.1) p.2) ≤
      (k₂ * (k₂ + 1) + 2 * (k₂ - (k₁ - k₂)) * (k₂ - (k₁ - k₂) + 1) +
        2 * M * (k₁ - k₂) + 2 * M * k₂) * T.ncard := by
  let I := puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)
  let AM := Finset.Icc ((k₂ : ℤ) + 1) ((k₂ : ℤ) + (M : ℤ))
  let B := puncturedIcc (-(k₂ : ℤ)) (k₂ : ℤ)
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_add_distrib, Finset.sum_add_distrib]
  let U0 := idxX2 k₂ M ×ˢ idxY k₁ k₂
  have hinner_AMI : ∀ ℓ : ℤ,
      ∑ r ∈ AM ×ˢ I, (if r.1 = r.2 then 2 else 1) * psi T ℓ r.1 r.2 ≤ 2 * T.ncard := fun ℓ ↦
    (Finset.sum_le_sum_of_subset fun r hr ↦ by
      refine Finset.mem_product.mpr ⟨?_, (Finset.mem_product.mp hr).2⟩
      have hr1 := (Finset.mem_product.mp hr).1
      simp only [AM, Finset.mem_Icc] at hr1 ⊢; omega).trans
      (sum_neg_k2_k1_psi_le_two_mul_ncard h ℓ)
  have h1 : ∑ p ∈ idxX2 k₂ M, ∑ q ∈ idxY k₁ k₂,
        (if -p.1 = q.2 then 2 else 1) * psi T (p.2 - q.1) (-p.1) q.2 ≤
      (k₂ * (k₂ + 1) + 2 * (k₂ - (k₁ - k₂)) * (k₂ - (k₁ - k₂) + 1)) * T.ncard := by
    let f : (ℤ × ℤ) × (ℤ × ℤ) → ℕ :=
      fun u ↦ (if -u.1.1 = u.2.2 then 2 else 1) * psi T (u.1.2 - u.2.1) (-u.1.1) u.2.2
    rw [← Finset.sum_product']
    change ∑ u ∈ U0, f u ≤ _
    rw [← Finset.sum_filter_add_sum_filter_not U0 (fun u ↦ u.1.2 - u.2.1 ≤ -(k₂ : ℤ) - 1) f]
    have hlo : ∑ u ∈ U0.filter (fun u ↦ u.1.2 - u.2.1 ≤ -(k₂ : ℤ) - 1), f u ≤
        k₂ * (k₂ + 1) * T.ncard := by
      let Llo := Finset.Icc (-2 * (k₂ : ℤ)) (-(k₂ : ℤ) - 1)
      refine (sum_filter_le_pairOp_mul _ B B (AM ×ˢ I) Llo (fun p ↦ p.2 - p.1) (fun _ ↦ True)
        (fun u ↦ ((u.2.1, u.1.2), (-u.1.1, u.2.2))) _
        (fun ℓ r ↦ (if r.1 = r.2 then 2 else 1) * psi T ℓ r.1 r.2)
        (fun _ _ h ↦ absurd trivial h)
        (fun u hu _ ↦ by
          simp only [U0, Llo, B, AM, I, idxX2_def, idxY_def, Finset.mem_filter,
            Finset.mem_product, Finset.mem_Icc, mem_puncturedIcc] at hu ⊢
          exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩)
        (fun _ _ _ _ heq ↦ by
          simp only [Prod.mk.injEq] at heq
          exact Prod.ext (Prod.ext (by omega) heq.1.2) (Prod.ext heq.1.1 heq.2.2))
        (fun _ _ _ ↦ by dsimp only [f]; ring_nf; exact le_rfl)).trans ?_
      dsimp only [B]; simp_rw [← countC4_def]
      refine (Finset.sum_le_sum fun ℓ _ ↦ Nat.mul_le_mul_left _ (hinner_AMI ℓ)).trans ?_
      rw [← Finset.sum_mul, ← mul_assoc]
      exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right 2 (sum_countC4_le k₂)).trans
        (Nat.div_mul_le_self _ 2))
    let d := k₂ - (k₁ - k₂)
    let D := Finset.Icc ((k₁ : ℤ) + 1 - (k₂ : ℤ)) (k₂ : ℤ)
    let Lhi := Finset.Icc ((k₁ : ℤ) + 1) (2 * (k₂ : ℤ))
    have hhi : ∑ u ∈ U0.filter (fun u ↦ ¬ u.1.2 - u.2.1 ≤ -(k₂ : ℤ) - 1), f u ≤
        2 * d * (d + 1) * T.ncard := by
      refine (sum_filter_le_pairOp_mul _ D D (AM ×ˢ I) Lhi (fun p ↦ p.1 + p.2)
        (fun u ↦ (k₁ : ℤ) + 1 ≤ u.1.2 - u.2.1) (fun u ↦ ((u.1.2, -u.2.1), (-u.1.1, u.2.2))) _
        (fun ℓ r ↦ (if r.1 = r.2 then 2 else 1) * psi T ℓ r.1 r.2)
        (fun u hu _ ↦ by
          simp only [U0, idxX2_def, idxY_def, Finset.mem_filter, Finset.mem_product,
            Finset.mem_Icc, mem_puncturedIcc] at hu
          by_cases hm0 : u.1.2 - u.2.1 = 0
          · dsimp only [f]
            rw [hm0, psi_zero_eq_zero_of_bounds h (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega), mul_zero]
          · exact psi_eq_zero_of_bounds h (by omega) (by omega) hm0
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (fun u hu _ ↦ by
          simp only [U0, D, Lhi, AM, I, idxX2_def, idxY_def, Finset.mem_filter, Finset.mem_product,
            Finset.mem_Icc, mem_puncturedIcc] at hu ⊢
          exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩)
        (fun _ _ _ _ heq ↦ by
          simp only [Prod.mk.injEq] at heq
          exact Prod.ext (Prod.ext (by omega) heq.1.1) (Prod.ext (by omega) heq.2.2))
        (fun _ _ _ ↦ by dsimp only [f]; ring_nf; exact le_rfl)).trans
        ((Finset.sum_le_sum fun ℓ _ ↦ Nat.mul_le_mul_left _ (hinner_AMI ℓ)).trans ?_)
      rw [← Finset.sum_mul, ← mul_assoc]
      refine Nat.mul_le_mul_right _ ?_
      have hcard_le : ∑ ℓ ∈ Lhi, ((D ×ˢ D).filter fun p ↦ p.1 + p.2 = ℓ).card ≤ d * d := by
        rw [sum_card_filter_eq]; refine (Finset.card_filter_le _ _).trans ?_
        rw [Finset.card_product, Int.card_Icc]; dsimp only [d]
        exact Nat.mul_self_le_mul_self (by omega)
      calc (∑ ℓ ∈ Lhi, ((D ×ˢ D).filter fun p ↦ p.1 + p.2 = ℓ).card) * 2
          ≤ d * d * 2 := Nat.mul_le_mul_right 2 hcard_le
        _ ≤ 2 * d * (d + 1) := by nlinarith only [Nat.zero_le d]
    rw [Nat.add_mul]; exact Nat.add_le_add hlo hhi
  have h2 : ∑ p ∈ idxX2 k₂ M, ∑ q ∈ idxY k₁ k₂,
        (if -q.1 = p.2 then 2 else 1) * psi T (q.2 - p.1) (-q.1) p.2 ≤
      (2 * M * (k₁ - k₂) + 2 * M * k₂) * T.ncard := by
    let P : Finset (ℤ × ℤ) := Finset.Icc 1 (k₁ : ℤ) ×ˢ AM
    let f : (ℤ × ℤ) × (ℤ × ℤ) → ℕ :=
      fun u ↦ (if -u.2.1 = u.1.2 then 2 else 1) * psi T (u.2.2 - u.1.1) (-u.2.1) u.1.2
    rw [← Finset.sum_product']
    have hbij : ∑ u ∈ U0, f u ≤
        ∑ x ∈ P ×ˢ (B ×ˢ B),
          (if x.2.1 = x.2.2 then 2 else 1) * psi T (x.1.1 + x.1.2) x.2.1 x.2.2 :=
      sum_le_sum_of_injOn_filter U0 (P ×ˢ (B ×ˢ B))
        (fun u ↦ (k₁ : ℤ) + 1 ≤ u.2.2 - u.1.1)
        (fun u ↦ ((u.2.2, -u.1.1), (-u.2.1, u.1.2))) _ _
        (fun u hu _ ↦ by
          simp only [U0, idxX2_def, idxY_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
            mem_puncturedIcc] at hu
          exact psi_eq_zero_of_bounds h (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (fun u hu _ ↦ by
          simp only [U0, P, AM, B, idxX2_def, idxY_def, Finset.mem_filter, Finset.mem_product,
            Finset.mem_Icc, mem_puncturedIcc] at hu ⊢; omega)
        (fun _ _ _ _ heq ↦ by
          simp only [Prod.mk.injEq] at heq
          exact Prod.ext (Prod.ext (by omega) heq.2.2) (Prod.ext (by omega) heq.1.1))
        (fun _ _ _ ↦ by dsimp only [f]; ring_nf; exact le_rfl)
    have hinner2 : ∀ x : ℤ × ℤ,
        ∑ r ∈ B ×ˢ B, (if r.1 = r.2 then 2 else 1) * psi T (x.1 + x.2) r.1 r.2 ≤ 2 * T.ncard :=
      fun x ↦ sum_punctured_sq_psi_le_two_mul_ncard h hk (x.1 + x.2)
    refine hbij.trans ?_
    rw [Finset.sum_product]; dsimp only
    refine (Finset.sum_le_sum fun x _ ↦ hinner2 x).trans ?_
    rw [Finset.sum_const, smul_eq_mul]
    have hPcard : P.card = M * (k₁ - k₂) + M * k₂ := by
      dsimp only [P, AM]; rw [Finset.card_product, Int.card_Icc, Int.card_Icc]
      have hc1 : ((k₁ : ℤ) + 1 - 1).toNat = k₁ := by omega
      have hc2 : ((k₂ : ℤ) + (M : ℤ) + 1 - ((k₂ : ℤ) + 1)).toNat = M := by omega
      rw [hc1, hc2, mul_comm, ← Nat.mul_add, Nat.sub_add_cancel hk]
    rw [hPcard]; exact le_of_eq (by ring)
  exact (Nat.add_le_add h1 h2).trans_eq (by ring)

/-- Lemma 5.8: upper bound on `S₅` over `𝒳₂ × 𝒴` (excluding `i₂ = j₁`). -/
theorem sum_mixed_idxX2_idxY_le (h : IsBallTilingSet k₁ k₂ T)
    (hk : k₂ < k₁) (hM : M ≤ k₁ - k₂) :
    ∑ p ∈ idxX2 k₂ M, ∑ q ∈ (idxY k₁ k₂).filter (fun q ↦ q.1 ≠ p.2),
      ((if -p.1 = q.2 then 2 else 1) * psi T (p.2 - q.1) (-p.1) q.2 +
       (if -q.1 = p.2 then 2 else 1) * psi T (q.2 - p.1) (-q.1) p.2) ≤
      (k₂ * (k₂ + 1) + 2 * (k₂ - (k₁ - k₂)) * (k₂ - (k₁ - k₂) + 1) +
        2 * M * (k₁ - k₂) + 2 * M * k₂) * T.ncard :=
  (Finset.sum_le_sum fun _ _ ↦
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans
    (sum_mixed_idxX2_idxY_unfiltered_le h hk.le hM)

/-- Upper bound on the off-diagonal `𝒳₂ × 𝒳₂` mixed `ψ` sum. -/
theorem sum_mixed_idxX2_idxX2_le (h : IsBallTilingSet k₁ k₂ T)
    (hk : k₂ ≤ k₁) (hM : M ≤ k₁ - k₂) :
    ∑ p ∈ idxX2 k₂ M, ∑ q ∈ (idxX2 k₂ M).filter (fun q ↦ q ≠ p),
      (if -p.1 = q.2 then 2 else 1) * psi T (p.2 - q.1) (-p.1) q.2 ≤
      M * k₂ * T.ncard := by
  let AM := Finset.Icc ((k₂ : ℤ) + 1) ((k₂ : ℤ) + (M : ℤ))
  let B := puncturedIcc (-(k₂ : ℤ)) (k₂ : ℤ)
  let P : Finset (ℤ × ℤ) := Finset.Icc 1 (k₂ : ℤ) ×ˢ AM
  let U := (idxX2 k₂ M ×ˢ idxX2 k₂ M).filter fun u : (ℤ × ℤ) × (ℤ × ℤ) ↦ u.2 ≠ u.1
  let f : (ℤ × ℤ) × (ℤ × ℤ) → ℕ :=
    fun u ↦ (if -u.1.1 = u.2.2 then 2 else 1) * psi T (u.1.2 - u.2.1) (-u.1.1) u.2.2
  have hbij : ∑ u ∈ U, f u ≤ ∑ x ∈ P ×ˢ (AM ×ˢ B), psi T (x.1.1 + x.1.2) x.2.1 x.2.2 :=
    sum_le_sum_of_injOn_filter U (P ×ˢ (AM ×ˢ B))
      (fun u ↦ (k₁ : ℤ) + 1 ≤ u.1.2 - u.2.1)
      (fun u ↦ ((u.1.2, -u.2.1), (-u.1.1, u.2.2))) _ _
      (fun u hu _ ↦ by
        simp only [U, idxX2_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          mem_puncturedIcc] at hu
        exact psi_eq_zero_of_bounds h (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (fun u hu _ ↦ by
        simp only [U, P, AM, B, idxX2_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          mem_puncturedIcc] at hu ⊢; omega)
      (fun _ _ _ _ heq ↦ by
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext (Prod.ext (by omega) heq.1.1) (Prod.ext (by omega) heq.2.2))
      (fun u hu _ ↦ by
        simp only [U, idxX2_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          mem_puncturedIcc] at hu
        dsimp only [f]; rw [ite_eq_right_iff.mpr (by omega), one_mul]; ring_nf; exact le_rfl)
  have hAM_sub : AM ⊆ Finset.Icc ((k₂ : ℤ) + 1) (k₁ : ℤ) := fun a ha ↦ by
    simp only [AM, Finset.mem_Icc] at ha ⊢; omega
  change ∑ p ∈ idxX2 k₂ M, ∑ q ∈ (idxX2 k₂ M).filter (fun q ↦ q ≠ p), f (p, q) ≤ _
  simp_rw [Finset.sum_filter]; rw [← Finset.sum_product', ← Finset.sum_filter]
  refine hbij.trans ?_
  rw [Finset.sum_product]; dsimp only
  refine (Finset.sum_le_sum fun x _ ↦
    sum_Icc_prod_punctured_psi_le h hAM_sub (x.1 + x.2)).trans ?_
  rw [Finset.sum_const, smul_eq_mul]
  have hPcard : P.card = M * k₂ := by
    dsimp only [P, AM]; rw [Finset.card_product, Int.card_Icc, Int.card_Icc]
    have hc1 : ((k₂ : ℤ) + 1 - 1).toNat = k₂ := by omega
    have hc2 : ((k₂ : ℤ) + (M : ℤ) + 1 - ((k₂ : ℤ) + 1)).toNat = M := by omega
    rw [hc1, hc2, mul_comm]
  rw [hPcard]

/-! #### Lemma 5.9 (`\label{lc}`, Eq. `(6)` `\label{3eq}`) -/

private theorem sum_mixed_five_weighted_le (h : IsBallTilingSet k₁ k₂ T)
    (hk : k₂ ≤ k₁) (hM : M ≤ k₁ - k₂) :
    2 * (∑ p ∈ idxX k₁ k₂ M, ∑ u ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ),
          (pairPowerSet T p.1 p.2 ∩ powerSet T u).ncard) +
    2 * (∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ idxX1 k₁ k₂,
      (if -p.1 = q.2 then 2 else 1) * psi T (p.2 - q.1) (-p.1) q.2) +
    2 * (∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ idxX2 k₂ M,
      ((if -p.1 = q.2 then 2 else 1) * psi T (p.2 - q.1) (-p.1) q.2 +
       (if -q.1 = p.2 then 2 else 1) * psi T (q.2 - p.1) (-q.1) p.2)) +
    2 * (∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ idxY k₁ k₂,
      ((if -p.1 = q.2 then 2 else 1) * psi T (p.2 - q.1) (-p.1) q.2 +
       (if -q.1 = p.2 then 2 else 1) * psi T (q.2 - p.1) (-q.1) p.2)) +
    2 * (∑ p ∈ idxX2 k₂ M, ∑ q ∈ idxY k₁ k₂,
      ((if -p.1 = q.2 then 2 else 1) * psi T (p.2 - q.1) (-p.1) q.2 +
       (if -q.1 = p.2 then 2 else 1) * psi T (q.2 - p.1) (-q.1) p.2)) ≤
    ((6 * M + 10 * k₂) * (k₁ - k₂) + 4 * (k₁ - k₂) ^ 2 + 2 * k₂ * (k₂ + 1) +
      4 * (k₂ - (k₁ - k₂)) * (k₂ - (k₁ - k₂) + 1) + 4 * M * k₂) * T.ncard := by
  let I := puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)
  let L1 := Finset.Icc ((k₁ : ℤ) + 1) ((k₁ : ℤ) + (k₂ : ℤ))
  let L2 := Finset.Icc ((k₁ : ℤ) + (k₂ : ℤ) + 1) (2 * (k₁ : ℤ))
  let L := Finset.Icc ((k₁ : ℤ) + 1) (2 * (k₁ : ℤ))
  have hdisjL : Disjoint L1 L2 := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
    simp only [L1, L2, Finset.mem_Icc] at hx1 hx2; omega
  have hunionL : L1 ∪ L2 = L := by
    ext x; simp only [L1, L2, L, Finset.mem_union, Finset.mem_Icc]; omega
  have hcomb124 :
      2 * (∑ ℓ ∈ L2, countC1 k₁ k₂ ℓ * ∑ j ∈ I, psiPow T ℓ j) +
      2 * (∑ ℓ ∈ L, 2 * countC1 k₁ k₂ ℓ * ∑ r ∈ idxZ k₁ k₂, psi T ℓ r.1 r.2) +
      2 * (∑ ℓ ∈ L2, countC1 k₁ k₂ ℓ * ∑ r ∈ idxY k₁ k₂, psi T ℓ r.1 r.2) ≤
      4 * (k₁ - k₂) ^ 2 * T.ncard := by
    rw [← hunionL, Finset.sum_union hdisjL, Nat.mul_add]
    have hL1 : 2 * (∑ ℓ ∈ L1, 2 * countC1 k₁ k₂ ℓ * ∑ r ∈ idxZ k₁ k₂, psi T ℓ r.1 r.2) ≤
        ∑ ℓ ∈ L1, 4 * countC1 k₁ k₂ ℓ * T.ncard := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ℓ _ ↦ (Nat.mul_le_mul_left (4 * countC1 k₁ k₂ ℓ)
        (sum_idxZ_psi_le h ℓ)).trans_eq' (by ring)
    have hL2 :
        2 * (∑ ℓ ∈ L2, countC1 k₁ k₂ ℓ * ∑ j ∈ I, psiPow T ℓ j) +
        2 * (∑ ℓ ∈ L2, 2 * countC1 k₁ k₂ ℓ * ∑ r ∈ idxZ k₁ k₂, psi T ℓ r.1 r.2) +
        2 * (∑ ℓ ∈ L2, countC1 k₁ k₂ ℓ * ∑ r ∈ idxY k₁ k₂, psi T ℓ r.1 r.2) ≤
        ∑ ℓ ∈ L2, 4 * countC1 k₁ k₂ ℓ * T.ncard := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ℓ _ ↦ ?_
      have htot := (sum_psiPow_add_psi_le h ℓ).1
      rw [Finset.sum_union (disjoint_idxY_idxZ k₁ k₂)] at htot
      have hmul := Nat.mul_le_mul_left (2 * countC1 k₁ k₂ ℓ)
        (Nat.add_le_add htot (sum_idxZ_psi_le h ℓ))
      calc 2 * (countC1 k₁ k₂ ℓ * ∑ j ∈ I, psiPow T ℓ j) +
            2 * (2 * countC1 k₁ k₂ ℓ * ∑ r ∈ idxZ k₁ k₂, psi T ℓ r.1 r.2) +
            2 * (countC1 k₁ k₂ ℓ * ∑ r ∈ idxY k₁ k₂, psi T ℓ r.1 r.2)
          ≤ 2 * countC1 k₁ k₂ ℓ * (T.ncard + T.ncard) :=
            hmul.trans' (le_of_eq (by ring))
        _ = 4 * countC1 k₁ k₂ ℓ * T.ncard := by ring
    calc _ ≤ (∑ ℓ ∈ L1, 4 * countC1 k₁ k₂ ℓ * T.ncard) +
            (∑ ℓ ∈ L2, 4 * countC1 k₁ k₂ ℓ * T.ncard) := by omega
      _ = ∑ ℓ ∈ L, 4 * countC1 k₁ k₂ ℓ * T.ncard := by rw [← Finset.sum_union hdisjL, hunionL]
      _ = 4 * (∑ ℓ ∈ L, countC1 k₁ k₂ ℓ) * T.ncard := by rw [Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ 4 * (k₁ - k₂) ^ 2 * T.ncard :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (sum_countC1_le hk L))
  have hsum := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left 2 (sum_inter_powerSet_idxX_le h hk hM))
    (Nat.mul_le_mul_left 2 (sum_mixed_idxX1_idxX1_le h)))
    (Nat.mul_le_mul_left 2 (sum_mixed_idxX1_idxX2_le h hk hM)))
    (Nat.mul_le_mul_left 2 (sum_mixed_idxX1_idxY_le h hk)))
    (Nat.mul_le_mul_left 2 (sum_mixed_idxX2_idxY_unfiltered_le h hk hM))
  calc _ ≤ _ := hsum
    _ = (2 * (∑ ℓ ∈ L2, countC1 k₁ k₂ ℓ * ∑ j ∈ I, psiPow T ℓ j) +
          2 * (∑ ℓ ∈ L, 2 * countC1 k₁ k₂ ℓ * ∑ r ∈ idxZ k₁ k₂, psi T ℓ r.1 r.2) +
          2 * (∑ ℓ ∈ L2, countC1 k₁ k₂ ℓ * ∑ r ∈ idxY k₁ k₂, psi T ℓ r.1 r.2)) +
        ((6 * M + 10 * k₂) * (k₁ - k₂) + 2 * k₂ * (k₂ + 1) +
          4 * (k₂ - (k₁ - k₂)) * (k₂ - (k₁ - k₂) + 1) + 4 * M * k₂) * T.ncard := by ring
    _ ≤ _ := (Nat.add_le_add_right hcomb124 _).trans_eq (by ring)

/-- Lemma 5.9: combined bound on `2 * (S₁ + S₂ + S₃ + S₄ + S₅ + S_{𝒳₂ × 𝒳₂})`. -/
theorem sum_mixed_all_le (h : IsBallTilingSet k₁ k₂ T)
    (hk : k₂ < k₁) (hM : M ≤ k₁ - k₂) :
    2 * (∑ p ∈ idxX k₁ k₂ M, ∑ u ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ),
          (pairPowerSet T p.1 p.2 ∩ powerSet T u).ncard) +
    2 * (∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ idxX1 k₁ k₂,
      (if -p.1 = q.2 then 2 else 1) * psi T (p.2 - q.1) (-p.1) q.2) +
    2 * (∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ idxX2 k₂ M,
      ((if -p.1 = q.2 then 2 else 1) * psi T (p.2 - q.1) (-p.1) q.2 +
       (if -q.1 = p.2 then 2 else 1) * psi T (q.2 - p.1) (-q.1) p.2)) +
    2 * (∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ idxY k₁ k₂,
      ((if -p.1 = q.2 then 2 else 1) * psi T (p.2 - q.1) (-p.1) q.2 +
       (if -q.1 = p.2 then 2 else 1) * psi T (q.2 - p.1) (-q.1) p.2)) +
    2 * (∑ p ∈ idxX2 k₂ M, ∑ q ∈ (idxY k₁ k₂).filter (fun q ↦ q.1 ≠ p.2),
      ((if -p.1 = q.2 then 2 else 1) * psi T (p.2 - q.1) (-p.1) q.2 +
       (if -q.1 = p.2 then 2 else 1) * psi T (q.2 - p.1) (-q.1) p.2)) +
    2 * (∑ p ∈ idxX2 k₂ M, ∑ q ∈ (idxX2 k₂ M).filter (fun q ↦ q ≠ p),
      (if -p.1 = q.2 then 2 else 1) * psi T (p.2 - q.1) (-p.1) q.2) ≤
    ((6 * M + 10 * k₂) * (k₁ - k₂) + 4 * (k₁ - k₂) ^ 2 + 2 * k₂ * (k₂ + 1) +
      4 * (k₂ - (k₁ - k₂)) * (k₂ - (k₁ - k₂) + 1) + 6 * M * k₂) * T.ncard := by
  have hk' := hk.le
  have h5 := sum_mixed_five_weighted_le h hk' hM
  have hfilt : ∑ p ∈ idxX2 k₂ M, ∑ q ∈ (idxY k₁ k₂).filter (fun q ↦ q.1 ≠ p.2),
        ((if -p.1 = q.2 then 2 else 1) * psi T (p.2 - q.1) (-p.1) q.2 +
         (if -q.1 = p.2 then 2 else 1) * psi T (q.2 - p.1) (-q.1) p.2) ≤
      ∑ p ∈ idxX2 k₂ M, ∑ q ∈ idxY k₁ k₂,
        ((if -p.1 = q.2 then 2 else 1) * psi T (p.2 - q.1) (-p.1) q.2 +
         (if -q.1 = p.2 then 2 else 1) * psi T (q.2 - p.1) (-q.1) p.2) :=
    Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hXX := sum_mixed_idxX2_idxX2_le h hk' hM
  calc _ ≤ _ := Nat.add_le_add
        (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hfilt) _)
        (Nat.mul_le_mul_left 2 hXX)
    _ ≤ _ := (Nat.add_le_add_right h5 _).trans_eq (by ring)

/-- Literal Lemma 5.9 (`\label{lc}`, Eq. `(6)` `\label{3eq}`): combined bound on
`2 * (S₁ + S₂ + S₃ + S₄ + S₅)` when `4 * k₂ ≤ k₁`. -/
theorem sum_mixed_five_le_of_four_mul_le (h : IsBallTilingSet k₁ k₂ T)
    (hk : 4 * k₂ ≤ k₁) (hM : M ≤ k₁ - k₂) :
    2 * (∑ p ∈ idxX k₁ k₂ M, ∑ u ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ),
          (pairPowerSet T p.1 p.2 ∩ powerSet T u).ncard) +
    2 * (∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ idxX1 k₁ k₂,
      psi T (p.2 - q.1) (-p.1) q.2) +
    2 * (∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ idxX2 k₂ M,
      (psi T (p.2 - q.1) (-p.1) q.2 + psi T (q.2 - p.1) (-q.1) p.2)) +
    2 * (∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ idxY k₁ k₂,
      (psi T (p.2 - q.1) (-p.1) q.2 + psi T (q.2 - p.1) (-q.1) p.2)) +
    2 * (∑ p ∈ idxX2 k₂ M, ∑ q ∈ idxY k₁ k₂,
      (psi T (p.2 - q.1) (-p.1) q.2 + psi T (q.2 - p.1) (-q.1) p.2)) ≤
    ((4 * M + 8 * k₂) * (k₁ - k₂) + 8 * (k₁ - k₂) ^ 2 + 2 * k₂ * (k₂ + 1)) * T.ncard := by
  have hwt : ∀ m a b : ℤ, psi T m a b ≤ (if a = b then 2 else 1) * psi T m a b := by
    intro m a b; split_ifs <;> omega
  have h5 := sum_mixed_five_weighted_le h (by omega : k₂ ≤ k₁) hM
  have hle_lhs :
      2 * (∑ p ∈ idxX k₁ k₂ M, ∑ u ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ),
            (pairPowerSet T p.1 p.2 ∩ powerSet T u).ncard) +
      2 * (∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ idxX1 k₁ k₂,
        psi T (p.2 - q.1) (-p.1) q.2) +
      2 * (∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ idxX2 k₂ M,
        (psi T (p.2 - q.1) (-p.1) q.2 + psi T (q.2 - p.1) (-q.1) p.2)) +
      2 * (∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ idxY k₁ k₂,
        (psi T (p.2 - q.1) (-p.1) q.2 + psi T (q.2 - p.1) (-q.1) p.2)) +
      2 * (∑ p ∈ idxX2 k₂ M, ∑ q ∈ idxY k₁ k₂,
        (psi T (p.2 - q.1) (-p.1) q.2 + psi T (q.2 - p.1) (-q.1) p.2)) ≤
      2 * (∑ p ∈ idxX k₁ k₂ M, ∑ u ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ),
            (pairPowerSet T p.1 p.2 ∩ powerSet T u).ncard) +
      2 * (∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ idxX1 k₁ k₂,
        (if -p.1 = q.2 then 2 else 1) * psi T (p.2 - q.1) (-p.1) q.2) +
      2 * (∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ idxX2 k₂ M,
        ((if -p.1 = q.2 then 2 else 1) * psi T (p.2 - q.1) (-p.1) q.2 +
         (if -q.1 = p.2 then 2 else 1) * psi T (q.2 - p.1) (-q.1) p.2)) +
      2 * (∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ idxY k₁ k₂,
        ((if -p.1 = q.2 then 2 else 1) * psi T (p.2 - q.1) (-p.1) q.2 +
         (if -q.1 = p.2 then 2 else 1) * psi T (q.2 - p.1) (-q.1) p.2)) +
      2 * (∑ p ∈ idxX2 k₂ M, ∑ q ∈ idxY k₁ k₂,
        ((if -p.1 = q.2 then 2 else 1) * psi T (p.2 - q.1) (-p.1) q.2 +
         (if -q.1 = p.2 then 2 else 1) * psi T (q.2 - p.1) (-q.1) p.2)) := by
    refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl ?_) ?_) ?_) ?_
    · exact Nat.mul_le_mul_left 2 (Finset.sum_le_sum fun p _ ↦
        Finset.sum_le_sum fun q _ ↦ hwt _ _ _)
    all_goals
      exact Nat.mul_le_mul_left 2 (Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦
        Nat.add_le_add (hwt _ _ _) (hwt _ _ _))
  refine hle_lhs.trans (h5.trans ?_)
  set d := k₁ - k₂
  have hsub : k₂ - d = 0 := by omega
  have hd : 3 * k₂ ≤ d := by omega
  rw [hsub]
  refine Nat.mul_le_mul_right _ ?_
  nlinarith only [hM, hd]

end CommGroup

end IsBallTilingSet

end Papers.arxiv_2505_08495
