module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Fanaskov, Vladislav Trifonov,
   Alexander Rudikov, Ekaterina Muravleva, Ivan Oseledets, "Deep Learning for Subspace
   Regression", arXiv:2509.23249 (v4), https://arxiv.org/abs/2509.23249. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_23249.ParametricEigenproblemBounds
public import Mathlib.Order.LiminfLimsup

import Mathlib.Tactic

/-!
# Theorem 3 Part 6: Fixed-`k` Large-`D` Lower Bound, Asymptotic, and Joint Witness

This module formalizes Part 6 of Theorem 3 in `arXiv:2509.23249v4` (`subreg.tex`), proving the
combinatorial lower bounds `Nat.choose D (k - 1) ≤ #_G(k, D)` and
`Nat.choose D (k - 1) + (k - 2) * Nat.choose D (k - 2) ≤ #_G(k, D)`, the eventual inequality
`D^{k - 1} / (k - 1)! ≤ #_G(k, D)`, the liminf asymptotic
`1 ≤ liminf_{D → ∞} #_G(k, D) / (D^{k - 1} / (k - 1)!)`, and a joint standing-hypothesis witness
for Theorem 3 Parts 1 and 4–6 under standard Lean axioms.

## Main declarations

* Part 6 (`subreg.tex:165`, Appendix D.5): `choose_pred_le_countGk`,
  `choose_pred_add_le_countGk`, `theorem3_part6_eventually`, `theorem3_part6_asymptotic`.
* Joint non-vacuity witness: `theorem3_nonvacuity_witness`.

## Source correspondence

- Section 2.3 (`subreg.tex:165`, Theorem 3 Part 6) and
  Appendix D.5 (`subreg.tex:718-719`).
- Basis verification and Part 1 live in `ParametricEigenproblem.lean`; Parts 4–5 live in
  `ParametricEigenproblemBounds.lean`; Parts 2–3 refutations live in
  `ParametricEigenproblemRefutations.lean`.

## Formalization notes

None in this module; Parts 2 and 3 of Theorem 3 are refuted in
`ParametricEigenproblemRefutations.lean` and logged in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2509_23249

/-! ### 1. Strict-Gap Families in Large Dimension `D` -/

section Part6

private def oneMode (D : ℕ) : ModeIndex D := fun _ ↦ 1

private def bump2Mode {D : ℕ} (j : Fin D) : ModeIndex D := fun r ↦ if r = j then 2 else 1

private def bump3Mode {D : ℕ} (j : Fin D) : ModeIndex D := fun r ↦ if r = j then 3 else 1

private lemma bump2Mode_injective (D : ℕ) : Function.Injective (bump2Mode (D := D)) := by
  intro j₁ j₂ h; by_contra hne
  have := congrArg PNat.val (congrFun h j₁); simp [bump2Mode, hne] at this

private lemma bump2Mode_ne_one (D : ℕ) (j : Fin D) : bump2Mode j ≠ oneMode D := fun h ↦ by
  have := congrArg PNat.val (congrFun h j); simp [bump2Mode, oneMode] at this

private lemma bump2Mode_mem_mk1 {D : ℕ} (T : Finset (Fin D)) (j : Fin D) :
    bump2Mode j ∈ insert (oneMode D) (T.image bump2Mode) ↔ j ∈ T := by
  simp only [Finset.mem_insert, Finset.mem_image]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ absurd h1 (bump2Mode_ne_one D j))
      fun ⟨j', hj', heq⟩ ↦ bump2Mode_injective D heq ▸ hj',
    fun hj ↦ Or.inr ⟨j, hj, rfl⟩⟩

private lemma exists_two_coords_or_single {D : ℕ} (y : ModeIndex D) (hy1 : y ≠ oneMode D)
    (hy2 : ∀ j : Fin D, (y j : ℕ) ≤ 2) :
    (∃ j : Fin D, y = bump2Mode j) ∨
      (∃ j₁ j₂ : Fin D, j₁ ≠ j₂ ∧ 2 ≤ (y j₁ : ℕ) ∧ 2 ≤ (y j₂ : ℕ)) := by
  let supp := Finset.univ.filter fun j : Fin D ↦ 2 ≤ (y j : ℕ)
  have hsupp_ne : supp.Nonempty := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hy1
    have hj1 : (y j : ℕ) ≠ 1 := fun h ↦ hj (PNat.coe_inj.mp (by simpa [oneMode] using h))
    have := (y j).pos
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩⟩
  by_cases hcard : 2 ≤ supp.card
  · obtain ⟨j₁, hj₁, j₂, hj₂, hj12⟩ := Finset.one_lt_card.mp hcard
    exact Or.inr ⟨j₁, j₂, hj12, (Finset.mem_filter.mp hj₁).2, (Finset.mem_filter.mp hj₂).2⟩
  · refine Or.inl ?_
    rcases Finset.card_eq_one.mp (le_antisymm (by omega) (Finset.card_pos.mpr hsupp_ne)) with
      ⟨j, hj⟩
    refine ⟨j, ?_⟩
    ext r; apply PNat.coe_inj.mp
    by_cases hrj : r = j
    · subst hrj
      have hm : (2 : ℕ) ≤ (y r : ℕ) := by
        have hmem : r ∈ supp := by rw [hj]; exact Finset.mem_singleton_self r
        exact (Finset.mem_filter.mp hmem).2
      have h2 := hy2 r
      simp [bump2Mode]; omega
    · have hr_not : r ∉ supp := by rw [hj, Finset.mem_singleton]; exact hrj
      have hrp : 0 < (y r : ℕ) := (y r).pos
      have hr_lt : (y r : ℕ) < 2 :=
        not_le.mp fun h ↦ hr_not (Finset.mem_filter.mpr ⟨Finset.mem_univ r, h⟩)
      have hr_eq : (y r : ℕ) = 1 := by omega
      simp [bump2Mode, hrj, hr_eq]

private lemma latticeEnergy_sub_oneMode {D : ℕ} (a : Fin D → ℝ) (y : ModeIndex D) :
    latticeEnergy D a y - latticeEnergy D a (oneMode D) =
      ∑ j : Fin D, a j * ((y j : ℝ) ^ 2 - 1) := by
  simp only [latticeEnergy_def, oneMode, PNat.val_ofNat, Nat.cast_one, one_pow, mul_one,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma term_nonneg_of_posCoeffs {D : ℕ} {a : Fin D → ℝ} (ha : IsPosCoeffs a)
    (y : ModeIndex D) (j : Fin D) : 0 ≤ a j * ((y j : ℝ) ^ 2 - 1) := by
  have h1 : (1 : ℝ) ≤ ((y j : ℕ) : ℝ) := by exact_mod_cast (y j).pos
  exact mul_nonneg ((isPosCoeffs_def a).mp ha j).le (by nlinarith)

private lemma single_term_le_sum {D : ℕ} {a : Fin D → ℝ} (ha : IsPosCoeffs a)
    (y : ModeIndex D) (j : Fin D) :
    a j * ((y j : ℝ) ^ 2 - 1) ≤ latticeEnergy D a y - latticeEnergy D a (oneMode D) := by
  rw [latticeEnergy_sub_oneMode]
  exact Finset.single_le_sum (fun r _ ↦ term_nonneg_of_posCoeffs ha y r) (Finset.mem_univ j)

private lemma pair_term_le_sum {D : ℕ} {a : Fin D → ℝ} (ha : IsPosCoeffs a)
    (y : ModeIndex D) {j₁ j₂ : Fin D} (h12 : j₁ ≠ j₂) :
    a j₁ * ((y j₁ : ℝ) ^ 2 - 1) + a j₂ * ((y j₂ : ℝ) ^ 2 - 1) ≤
      latticeEnergy D a y - latticeEnergy D a (oneMode D) := by
  rw [latticeEnergy_sub_oneMode]
  have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({j₁, j₂} : Finset (Fin D)))
    (fun r _ _ ↦ term_nonneg_of_posCoeffs ha y r)
  rwa [Finset.sum_pair h12] at h

private lemma isStrictGapKSubset_mk1 {D k : ℕ} (hk : 2 ≤ k) {T : Finset (Fin D)}
    (hT : T.card = k - 1) :
    IsStrictGapKSubset D k (insert (oneMode D) (T.image bump2Mode)) := by
  let S : Finset (ModeIndex D) := insert (oneMode D) (T.image bump2Mode)
  have hone_not : oneMode D ∉ T.image bump2Mode := fun h ↦ by
    rcases Finset.mem_image.mp h with ⟨j, _, hj⟩; exact bump2Mode_ne_one D j hj
  have hS_card : S.card = k := by
    rw [Finset.card_insert_of_notMem hone_not,
      Finset.card_image_of_injective _ (bump2Mode_injective D), hT]; omega
  let a : Fin D → ℝ := fun j ↦ if j ∈ T then (3 / 2 : ℝ) else 10
  have ha : IsPosCoeffs a := (isPosCoeffs_def _).mpr fun j ↦ by dsimp [a]; split_ifs <;> norm_num
  have ha_ge : ∀ j : Fin D, (3 / 2 : ℝ) ≤ a j := fun j ↦ by
    dsimp [a]; split_ifs <;> norm_num
  have hgap : ∀ x ∈ S, ∀ y ∉ S, latticeEnergy D a x < latticeEnergy D a y := fun x hx y hy ↦ by
    have hx_ub : latticeEnergy D a x - latticeEnergy D a (oneMode D) ≤ (9 / 2 : ℝ) := by
      rw [latticeEnergy_sub_oneMode]
      rcases Finset.mem_insert.mp hx with rfl | hx_im
      · simp [oneMode]; norm_num
      · rcases Finset.mem_image.mp hx_im with ⟨j, hj, rfl⟩
        rw [Finset.sum_eq_single j (fun r _ hr ↦ by simp [bump2Mode, hr])
          (fun h ↦ absurd (Finset.mem_univ j) h)]
        dsimp [a]; simp [bump2Mode, hj]; norm_num
    have hy_lb : (9 : ℝ) ≤ latticeEnergy D a y - latticeEnergy D a (oneMode D) := by
      by_cases hge3 : ∃ j : Fin D, 3 ≤ (y j : ℕ)
      · obtain ⟨j, hj⟩ := hge3
        have hsq : (8 : ℝ) ≤ (y j : ℝ) ^ 2 - 1 := by
          have : (3 : ℝ) ≤ (y j : ℝ) := by exact_mod_cast hj
          nlinarith
        calc (9 : ℝ) ≤ (3 / 2 : ℝ) * 8 := by norm_num
          _ ≤ a j * ((y j : ℝ) ^ 2 - 1) :=
              mul_le_mul (ha_ge j) hsq (by positivity) (by positivity)
          _ ≤ _ := single_term_le_sum ha y j
      · have hy2 : ∀ j : Fin D, (y j : ℕ) ≤ 2 := fun j ↦ by
          by_contra h; exact hge3 ⟨j, by omega⟩
        rcases exists_two_coords_or_single y (fun h ↦ hy (h ▸ Finset.mem_insert_self _ _)) hy2
          with ⟨j, rfl⟩ | ⟨j₁, j₂, h12, hj1, hj2⟩
        · have hjT : j ∉ T := fun h ↦ hy ((bump2Mode_mem_mk1 T j).mpr h)
          have h1 := single_term_le_sum ha (bump2Mode j) j
          have ha_j : a j = 10 := by dsimp [a]; simp [hjT]
          simp [bump2Mode, ha_j] at h1; linarith
        · have hb1 : (3 : ℝ) ≤ (y j₁ : ℝ) ^ 2 - 1 := by
            have : (2 : ℝ) ≤ (y j₁ : ℝ) := by exact_mod_cast hj1
            nlinarith
          have hb2 : (3 : ℝ) ≤ (y j₂ : ℝ) ^ 2 - 1 := by
            have : (2 : ℝ) ≤ (y j₂ : ℝ) := by exact_mod_cast hj2
            nlinarith
          have h1 := mul_le_mul (ha_ge j₁) hb1 (by positivity) (by positivity)
          have h2 := mul_le_mul (ha_ge j₂) hb2 (by positivity) (by positivity)
          linarith [pair_term_le_sum ha y h12]
    linarith
  obtain ⟨a', ha', hinj', hgap'⟩ :=
    basePerturb_strictGap_of_gap (Finset.card_pos.mp (by omega : 0 < S.card)) ha hgap
  exact (isStrictGapKSubset_def _ _ _).mpr ⟨hS_card, a', ha', hinj', hgap'⟩

private lemma isStrictGapKSubset_mk2 {D k : ℕ} (hk : 3 ≤ k) {U : Finset (Fin D)}
    (hU : U.card = k - 2) {j₀ : Fin D} (hj₀ : j₀ ∈ U) :
    IsStrictGapKSubset D k (insert (bump3Mode j₀) (insert (oneMode D) (U.image bump2Mode))) := by
  let S : Finset (ModeIndex D) := insert (bump3Mode j₀) (insert (oneMode D) (U.image bump2Mode))
  have hone_not : oneMode D ∉ U.image bump2Mode := fun h ↦ by
    rcases Finset.mem_image.mp h with ⟨j, _, hj⟩; exact bump2Mode_ne_one D j hj
  have hb3_not : bump3Mode j₀ ∉ insert (oneMode D) (U.image bump2Mode) := fun h ↦ by
    rcases Finset.mem_insert.mp h with h1 | h2
    · have := congrArg PNat.val (congrFun h1 j₀); simp [bump3Mode, oneMode] at this
    · rcases Finset.mem_image.mp h2 with ⟨j, _, hj⟩
      have := congrArg PNat.val (congrFun hj j₀)
      by_cases hj0 : j₀ = j <;> simp [bump3Mode, bump2Mode, hj0] at this
  have hS_card : S.card = k := by
    rw [Finset.card_insert_of_notMem hb3_not, Finset.card_insert_of_notMem hone_not,
      Finset.card_image_of_injective _ (bump2Mode_injective D), hU]; omega
  let a : Fin D → ℝ := fun j ↦ if j = j₀ then 1 else if j ∈ U then (19 / 10 : ℝ) else 10
  have ha : IsPosCoeffs a := (isPosCoeffs_def _).mpr fun j ↦ by dsimp [a]; split_ifs <;> norm_num
  have ha_ge : ∀ j : Fin D, j ≠ j₀ → (19 / 10 : ℝ) ≤ a j := fun j hne ↦ by
    dsimp [a]; simp [hne]; split_ifs <;> norm_num
  have ha0 : a j₀ = 1 := by dsimp [a]; simp
  have hgap : ∀ x ∈ S, ∀ y ∉ S, latticeEnergy D a x < latticeEnergy D a y := fun x hx y hy ↦ by
    have hx_ub : latticeEnergy D a x - latticeEnergy D a (oneMode D) ≤ (8 : ℝ) := by
      rw [latticeEnergy_sub_oneMode]
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · rw [Finset.sum_eq_single j₀ (fun r _ hr ↦ by simp [bump3Mode, hr])
          (fun h ↦ absurd (Finset.mem_univ j₀) h)]
        simp [bump3Mode, ha0]; norm_num
      · rcases Finset.mem_insert.mp hx1 with rfl | hx2
        · simp [oneMode]
        · rcases Finset.mem_image.mp hx2 with ⟨j, hj, rfl⟩
          rw [Finset.sum_eq_single j (fun r _ hr ↦ by simp [bump2Mode, hr])
            (fun h ↦ absurd (Finset.mem_univ j) h)]
          dsimp [a]; simp [bump2Mode]; split_ifs <;> norm_num
    have hy_lb : (87 / 10 : ℝ) ≤ latticeEnergy D a y - latticeEnergy D a (oneMode D) := by
      by_cases hout : ∃ j ∉ U, 2 ≤ (y j : ℕ)
      · obtain ⟨j, hjU, hj2⟩ := hout
        have hjne : j ≠ j₀ := fun h ↦ hjU (h ▸ hj₀)
        have ha_j : a j = 10 := by dsimp [a]; simp [hjne, hjU]
        have hsq : (3 : ℝ) ≤ (y j : ℝ) ^ 2 - 1 := by
          have : (2 : ℝ) ≤ (y j : ℝ) := by exact_mod_cast hj2
          nlinarith
        calc (87 / 10 : ℝ) ≤ 10 * 3 := by norm_num
          _ ≤ a j * ((y j : ℝ) ^ 2 - 1) := by
              rw [ha_j]; exact mul_le_mul_of_nonneg_left hsq (by norm_num)
          _ ≤ _ := single_term_le_sum ha y j
      · have hyU : ∀ j : Fin D, 2 ≤ (y j : ℕ) → j ∈ U := fun j hj ↦ by
          by_contra hn; exact hout ⟨j, hn, hj⟩
        by_cases h4 : 4 ≤ (y j₀ : ℕ)
        · have hsq : (15 : ℝ) ≤ (y j₀ : ℝ) ^ 2 - 1 := by
            have : (4 : ℝ) ≤ (y j₀ : ℝ) := by exact_mod_cast h4
            nlinarith
          calc (87 / 10 : ℝ) ≤ 1 * 15 := by norm_num
            _ ≤ a j₀ * ((y j₀ : ℝ) ^ 2 - 1) := by
                rw [ha0]; exact mul_le_mul_of_nonneg_left hsq (by norm_num)
            _ ≤ _ := single_term_le_sum ha y j₀
        · by_cases h3 : ∃ j : Fin D, j ≠ j₀ ∧ 3 ≤ (y j : ℕ)
          · obtain ⟨j, hjne, hj3⟩ := h3
            have hsq : (8 : ℝ) ≤ (y j : ℝ) ^ 2 - 1 := by
              have : (3 : ℝ) ≤ (y j : ℝ) := by exact_mod_cast hj3
              nlinarith
            calc (87 / 10 : ℝ) ≤ (19 / 10 : ℝ) * 8 := by norm_num
              _ ≤ a j * ((y j : ℝ) ^ 2 - 1) :=
                  mul_le_mul (ha_ge j hjne) hsq (by positivity) (by positivity)
              _ ≤ _ := single_term_le_sum ha y j
          · have hy0_le : (y j₀ : ℕ) ≤ 3 := by omega
            have hy_other_le : ∀ j : Fin D, j ≠ j₀ → (y j : ℕ) ≤ 2 := fun j hj ↦ by
              by_contra h; exact h3 ⟨j, hj, by omega⟩
            by_cases h20 : 2 ≤ (y j₀ : ℕ)
            · have hex : ∃ j₁ : Fin D, j₁ ≠ j₀ ∧ 2 ≤ (y j₁ : ℕ) := by
                by_contra hnone
                have hy_eq : ∀ r ≠ j₀, y r = 1 := fun r hr ↦ by
                  have hrp : 0 < (y r : ℕ) := (y r).pos
                  have hrlt : ¬ 2 ≤ (y r : ℕ) := fun h2 ↦ hnone ⟨r, hr, h2⟩
                  exact PNat.coe_inj.mp (by rw [PNat.val_ofNat]; omega)
                by_cases h30 : (y j₀ : ℕ) = 3
                · have : y = bump3Mode j₀ := by
                    ext r; apply PNat.coe_inj.mp
                    by_cases hr : r = j₀ <;> simp [bump3Mode, hr, h30, hy_eq]
                  exact hy (this ▸ Finset.mem_insert_self _ _)
                · have h20' : (y j₀ : ℕ) = 2 := by omega
                  have : y = bump2Mode j₀ := by
                    ext r; apply PNat.coe_inj.mp
                    by_cases hr : r = j₀ <;> simp [bump2Mode, hr, h20', hy_eq]
                  exact hy (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_image.mpr ⟨j₀, hj₀, this.symm⟩)))
              obtain ⟨j₁, hj1_ne, hj1⟩ := hex
              have hb0 : (3 : ℝ) ≤ (y j₀ : ℝ) ^ 2 - 1 := by
                have : (2 : ℝ) ≤ (y j₀ : ℝ) := by exact_mod_cast h20
                nlinarith
              have hb1 : (3 : ℝ) ≤ (y j₁ : ℝ) ^ 2 - 1 := by
                have : (2 : ℝ) ≤ (y j₁ : ℝ) := by exact_mod_cast hj1
                nlinarith
              have h1 := mul_le_mul (ha_ge j₁ hj1_ne) hb1 (by positivity) (by positivity)
              have h2 := pair_term_le_sum ha y hj1_ne.symm
              rw [ha0] at h2; linarith
            · have hy10 : (y j₀ : ℕ) = 1 := by have := (y j₀).pos; omega
              have hy2 : ∀ j : Fin D, (y j : ℕ) ≤ 2 := fun j ↦ by
                by_cases hj : j = j₀
                · subst hj; omega
                · exact hy_other_le j hj
              have hy_ne1 : y ≠ oneMode D := fun h ↦
                hy (Finset.mem_insert_of_mem (h ▸ Finset.mem_insert_self _ _))
              rcases exists_two_coords_or_single y hy_ne1 hy2 with
                ⟨j, rfl⟩ | ⟨j₁, j₂, h12, hj1, hj2⟩
              · have hj2 : 2 ≤ (bump2Mode j j : ℕ) := by simp [bump2Mode]
                exact False.elim
                  (hy (Finset.mem_insert_of_mem ((bump2Mode_mem_mk1 U j).mpr (hyU j hj2))))
              · have hj1_ne : j₁ ≠ j₀ := fun h ↦ by subst h; omega
                have hj2_ne : j₂ ≠ j₀ := fun h ↦ by subst h; omega
                have hb1 : (3 : ℝ) ≤ (y j₁ : ℝ) ^ 2 - 1 := by
                  have : (2 : ℝ) ≤ (y j₁ : ℝ) := by exact_mod_cast hj1
                  nlinarith
                have hb2 : (3 : ℝ) ≤ (y j₂ : ℝ) ^ 2 - 1 := by
                  have : (2 : ℝ) ≤ (y j₂ : ℝ) := by exact_mod_cast hj2
                  nlinarith
                have h1 := mul_le_mul (ha_ge j₁ hj1_ne) hb1 (by positivity) (by positivity)
                have h2 := mul_le_mul (ha_ge j₂ hj2_ne) hb2 (by positivity) (by positivity)
                linarith [pair_term_le_sum ha y h12]
    linarith
  obtain ⟨a', ha', hinj', hgap'⟩ :=
    basePerturb_strictGap_of_gap (Finset.card_pos.mp (by omega : 0 < S.card)) ha hgap
  exact (isStrictGapKSubset_def _ _ _).mpr ⟨hS_card, a', ha', hinj', hgap'⟩

private lemma mk1_injective (D : ℕ) :
    Function.Injective (fun T : Finset (Fin D) ↦ insert (oneMode D) (T.image bump2Mode)) := by
  intro T₁ T₂ heq; ext j
  have hmem := Finset.ext_iff.mp heq (bump2Mode j)
  simp only [bump2Mode_mem_mk1] at hmem
  exact hmem

/-- Combinatorial lower bound `Nat.choose D (k - 1) ≤ #_G(k, D)` for all `1 ≤ D, 1 ≤ k`. -/
theorem choose_pred_le_countGk {D k : ℕ} (hD : 1 ≤ D) (hk : 1 ≤ k)
    {ord : (Fin D → ℝ) → ℕ → ModeIndex D} (hord : IsValidOrderingSelector D ord) :
    Nat.choose D (k - 1) ≤ countGk ord k := by
  by_cases hk1 : k = 1
  · subst hk1
    rw [Nat.sub_self, Nat.choose_zero_right, countGk_def]
    exact (Set.ncard_pos (finite_setGk hord 1)).mpr ⟨eigenspaceUpTo ord 1 (fun _ ↦ 1),
      by rw [setGk_def]; exact ⟨fun _ ↦ 1, (isPosCoeffs_def _).mpr fun _ ↦ zero_lt_one, rfl⟩⟩
  · let A := ((Finset.univ : Finset (Fin D)).powersetCard (k - 1)).image
      fun T ↦ insert (oneMode D) (T.image bump2Mode)
    have hsub : (A : Set (Finset (ModeIndex D))) ⊆
        {S : Finset (ModeIndex D) | IsStrictGapKSubset D k S} := fun S hS ↦ by
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hS) with ⟨T, hT, rfl⟩
      exact isStrictGapKSubset_mk1 (by omega) (Finset.mem_powersetCard.mp hT).2
    calc Nat.choose D (k - 1)
        = ((Finset.univ : Finset (Fin D)).powersetCard (k - 1)).card := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      _ = A.card := (Finset.card_image_of_injective _ (mk1_injective D)).symm
      _ = (A : Set (Finset (ModeIndex D))).ncard := (Set.ncard_coe_finset A).symm
      _ ≤ {S : Finset (ModeIndex D) | IsStrictGapKSubset D k S}.ncard :=
          Set.ncard_le_ncard hsub (strictGapKSubset_finite D k hD)
      _ ≤ countGk ord k := strictGapKSubset_ncard_le_countGk hord

/-- Refined combinatorial lower bound for `3 ≤ k` and `1 ≤ D`:
`Nat.choose D (k - 1) + (k - 2) * Nat.choose D (k - 2) ≤ #_G(k, D)`. -/
theorem choose_pred_add_le_countGk {D k : ℕ} (hD : 1 ≤ D) (hk : 3 ≤ k)
    {ord : (Fin D → ℝ) → ℕ → ModeIndex D} (hord : IsValidOrderingSelector D ord) :
    Nat.choose D (k - 1) + (k - 2) * Nat.choose D (k - 2) ≤ countGk ord k := by
  let T1 := (Finset.univ : Finset (Fin D)).powersetCard (k - 1)
  let P2 := ((Finset.univ : Finset (Fin D)).powersetCard (k - 2)).sigma (fun U ↦ U)
  let mk1 : Finset (Fin D) → Finset (ModeIndex D) :=
    fun T ↦ insert (oneMode D) (T.image bump2Mode)
  let mk2 : (Σ _ : Finset (Fin D), Fin D) → Finset (ModeIndex D) :=
    fun p ↦ insert (bump3Mode p.2) (insert (oneMode D) (p.1.image bump2Mode))
  have hmk2_inj : Function.Injective mk2 := fun ⟨U₁, j₁⟩ ⟨U₂, j₂⟩ heq ↦ by
    have hj_eq : j₁ = j₂ := by
      have hmem : bump3Mode j₁ ∈ mk2 ⟨U₂, j₂⟩ := heq ▸ Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp hmem with h3 | h12
      · by_contra hne
        have := congrArg PNat.val (congrFun h3 j₁); simp [bump3Mode, hne] at this
      · rcases Finset.mem_insert.mp h12 with h1 | h2
        · have := congrArg PNat.val (congrFun h1 j₁); simp [bump3Mode, oneMode] at this
        · rcases Finset.mem_image.mp h2 with ⟨r, _, hr⟩
          have := congrArg PNat.val (congrFun hr j₁)
          by_cases hrj : j₁ = r <;> simp [bump3Mode, bump2Mode, hrj] at this
    subst hj_eq
    have hU_eq : U₁ = U₂ := by
      ext j
      have hmem : ∀ {U : Finset (Fin D)}, bump2Mode j ∈ mk2 ⟨U, j₁⟩ ↔ j ∈ U := fun {U} ↦ by
        simp only [mk2, Finset.mem_insert, Finset.mem_image]
        refine ⟨fun h ↦ ?_, fun hj ↦ Or.inr (Or.inr ⟨j, hj, rfl⟩)⟩
        rcases h with h3 | h1 | ⟨j', hj', heq'⟩
        · have := congrArg PNat.val (congrFun h3 j₁)
          by_cases hjj : j₁ = j <;> simp [bump2Mode, bump3Mode, hjj] at this
        · exact absurd h1 (bump2Mode_ne_one D j)
        · exact bump2Mode_injective D heq' ▸ hj'
      rw [← hmem (U := U₁), heq, hmem (U := U₂)]
    subst hU_eq; rfl
  let A1 : Finset (Finset (ModeIndex D)) := T1.image mk1
  let A2 : Finset (Finset (ModeIndex D)) := P2.image mk2
  have hdisj : Disjoint A1 A2 := Finset.disjoint_left.mpr fun S hS1 hS2 ↦ by
    rcases Finset.mem_image.mp hS1 with ⟨T, _, rfl⟩
    rcases Finset.mem_image.mp hS2 with ⟨⟨U, j₀⟩, _, hEq⟩
    have hmem : bump3Mode j₀ ∈ mk1 T := hEq ▸ Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hmem with h1 | h2
    · have := congrArg PNat.val (congrFun h1 j₀); simp [bump3Mode, oneMode] at this
    · rcases Finset.mem_image.mp h2 with ⟨r, _, hr⟩
      have := congrArg PNat.val (congrFun hr j₀)
      by_cases hjr : j₀ = r <;> simp [bump3Mode, bump2Mode, hjr] at this
  have hP2_card : P2.card = (k - 2) * Nat.choose D (k - 2) := by
    rw [Finset.card_sigma]
    calc ∑ U ∈ (Finset.univ : Finset (Fin D)).powersetCard (k - 2), U.card
        = ∑ _ ∈ (Finset.univ : Finset (Fin D)).powersetCard (k - 2), (k - 2) :=
          Finset.sum_congr rfl fun U hU ↦ (Finset.mem_powersetCard.mp hU).2
      _ = (k - 2) * Nat.choose D (k - 2) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_comm]
  have hsub : ((A1 ∪ A2 : Finset (Finset (ModeIndex D))) : Set (Finset (ModeIndex D))) ⊆
      {S : Finset (ModeIndex D) | IsStrictGapKSubset D k S} := fun S hS ↦ by
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hS) with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨T, hT, rfl⟩
      exact isStrictGapKSubset_mk1 (by omega) (Finset.mem_powersetCard.mp hT).2
    · rcases Finset.mem_image.mp h2 with ⟨⟨U, j₀⟩, hp, rfl⟩
      rcases Finset.mem_sigma.mp hp with ⟨hU, hj₀⟩
      exact isStrictGapKSubset_mk2 hk (Finset.mem_powersetCard.mp hU).2 hj₀
  calc Nat.choose D (k - 1) + (k - 2) * Nat.choose D (k - 2)
      = T1.card + P2.card := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, hP2_card]
    _ = A1.card + A2.card := by
        rw [Finset.card_image_of_injective _ (mk1_injective D),
          Finset.card_image_of_injective _ hmk2_inj]
    _ = (A1 ∪ A2).card := (Finset.card_union_of_disjoint hdisj).symm
    _ = ((A1 ∪ A2 : Finset (Finset (ModeIndex D))) : Set (Finset (ModeIndex D))).ncard :=
        (Set.ncard_coe_finset _).symm
    _ ≤ {S : Finset (ModeIndex D) | IsStrictGapKSubset D k S}.ncard :=
        Set.ncard_le_ncard hsub (strictGapKSubset_finite D k hD)
    _ ≤ countGk ord k := strictGapKSubset_ncard_le_countGk hord

end Part6

/-! ### 2. Theorem 3 Part 6: Eventual Lower Bound and Liminf Asymptotic -/

section Asymptotic

private lemma prod_one_sub_ge_one_sub_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (hc0 : ∀ i ∈ s, 0 ≤ c i) (hc1 : ∀ i ∈ s, c i ≤ 1) :
    1 - ∑ i ∈ s, c i ≤ ∏ i ∈ s, (1 - c i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have ha0 := hc0 a (Finset.mem_insert_self _ _)
    have h1a := sub_nonneg.mpr (hc1 a (Finset.mem_insert_self _ _))
    have hs_nn := Finset.sum_nonneg fun i hi ↦ hc0 i (Finset.mem_insert_of_mem hi)
    have ih' := ih (fun i hi ↦ hc0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hc1 i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    nlinarith [mul_le_mul_of_nonneg_left ih' h1a, mul_nonneg ha0 hs_nn]

private lemma descFactorial_real_ge_of_large {D r : ℕ} (hr : 2 ≤ r)
    (hD : 2 * r * (r - 1) + r ≤ D) :
    (D : ℝ) ^ r ≤ ((D.descFactorial r + r * (r - 1) * D.descFactorial (r - 1) : ℕ) : ℝ) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hprod : ∀ m ≤ r, ((D.descFactorial m : ℕ) : ℝ) / (D : ℝ) ^ m =
      ∏ i ∈ Finset.range m, (1 - (i : ℝ) / (D : ℝ)) := fun m hm ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.descFactorial_succ, Finset.prod_range_succ, pow_succ, Nat.cast_mul, ← ih (by omega),
        show ((D - m : ℕ) : ℝ) = (D : ℝ) - (m : ℝ) by rw [Nat.cast_sub (by omega)],
        show 1 - (m : ℝ) / (D : ℝ) = ((D : ℝ) - (m : ℝ)) / (D : ℝ) by field_simp [hD_pos.ne']]
      ring
  have hlb : ∀ m ≤ r, 1 - (m * (m - 1) : ℝ) / (2 * (D : ℝ)) ≤
      ((D.descFactorial m : ℕ) : ℝ) / (D : ℝ) ^ m := fun m hm ↦ by
    rw [hprod m hm]
    have hsum : ∑ i ∈ Finset.range m, (i : ℝ) / (D : ℝ) = (m * (m - 1) : ℝ) / (2 * (D : ℝ)) := by
      rw [← Finset.sum_div]
      have hid_r : (∑ i ∈ Finset.range m, (i : ℝ)) * 2 = (m : ℝ) * ((m : ℝ) - 1) := by
        by_cases hm0 : m = 0
        · subst hm0; simp
        · have hreal : (∑ i ∈ Finset.range m, (i : ℝ)) * 2 = ((m * (m - 1) : ℕ) : ℝ) := by
            rw [← Nat.cast_sum]; exact_mod_cast Finset.sum_range_id_mul_two m
          rw [hreal, Nat.cast_mul, Nat.cast_sub (by omega)]; simp
      field_simp [hD_pos.ne']; linarith
    rw [← hsum]
    refine prod_one_sub_ge_one_sub_sum _ _ (fun i _ ↦ by positivity) fun i hi ↦ ?_
    rw [div_le_one hD_pos]
    exact_mod_cast (Finset.mem_range.mp hi).le.trans (hm.trans (by omega : r ≤ D))
  have hr1 : 1 - ((r : ℝ) * ((r : ℝ) - 1)) / (2 * (D : ℝ)) ≤
      ((D.descFactorial r : ℕ) : ℝ) / (D : ℝ) ^ r := by
    simpa [Nat.cast_sub (by omega : 1 ≤ r)] using hlb r le_rfl
  have hr2 : (3 / 4 : ℝ) ≤ ((D.descFactorial (r - 1) : ℕ) : ℝ) / (D : ℝ) ^ (r - 1) := by
    have h2 := hlb (r - 1) (Nat.sub_le r 1)
    have hD_real : 2 * (r : ℝ) * ((r : ℝ) - 1) ≤ (D : ℝ) := by
      have h1 : (2 * r * (r - 1) : ℕ) ≤ D := by omega
      have h2' : ((2 * r * (r - 1) : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast h1
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)] at h2'
      simpa [mul_assoc] using h2'
    have hr1_ge : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
    have hle : ((r - 1 : ℕ) * ((r - 1 : ℕ) - 1) : ℝ) ≤ (r : ℝ) * ((r : ℝ) - 1) := by
      rw [Nat.cast_sub (by omega)]; simp; nlinarith only [hr1_ge]
    have hdiv_le : ((r - 1 : ℕ) * ((r - 1 : ℕ) - 1) : ℝ) / (2 * (D : ℝ)) ≤ (1 / 4 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  have hm1 : (D : ℝ) ^ r * (1 - ((r : ℝ) * ((r : ℝ) - 1)) / (2 * (D : ℝ))) ≤
      ((D.descFactorial r : ℕ) : ℝ) := by rwa [← le_div_iff₀' (pow_pos hD_pos r)]
  have hrr : 0 ≤ (r : ℝ) * ((r : ℝ) - 1) := by
    have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
    nlinarith only [this]
  have hm2 : (r : ℝ) * ((r : ℝ) - 1) * (3 / 4 : ℝ) * (D : ℝ) ^ (r - 1) ≤
      (r : ℝ) * ((r : ℝ) - 1) * ((D.descFactorial (r - 1) : ℕ) : ℝ) := by
    have h1 : (3 / 4 : ℝ) * (D : ℝ) ^ (r - 1) ≤ ((D.descFactorial (r - 1) : ℕ) : ℝ) := by
      rwa [← le_div_iff₀ (pow_pos hD_pos (r - 1))]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h1 hrr
  have hDr : (D : ℝ) ^ r = (D : ℝ) * (D : ℝ) ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  have hring : (D : ℝ) ^ r * (1 - ((r : ℝ) * ((r : ℝ) - 1)) / (2 * (D : ℝ))) +
      (r : ℝ) * ((r : ℝ) - 1) * (3 / 4 : ℝ) * (D : ℝ) ^ (r - 1) =
      (D : ℝ) ^ r + (1 / 4 : ℝ) * (r : ℝ) * ((r : ℝ) - 1) * (D : ℝ) ^ (r - 1) := by
    rw [hDr]; field_simp [hD_pos.ne']; ring
  have hr1_nn : (0 : ℝ) ≤ (r : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
    linarith
  have hextra : 0 ≤ (1 / 4 : ℝ) * (r : ℝ) * ((r : ℝ) - 1) * (D : ℝ) ^ (r - 1) := by positivity
  push_cast [Nat.cast_sub (by omega : 1 ≤ r)]
  linarith

/-- Theorem 3 Part 6 (eventual lower bound, `subreg.tex:165`): for any fixed `1 ≤ k` and any
valid ordering selector family `ord D`, eventually
`(D : ℝ) ^ (k - 1) / (k - 1)! ≤ countGk (ord D) k`. -/
theorem theorem3_part6_eventually {k : ℕ} (hk : 1 ≤ k)
    (ord : ∀ D : ℕ, (Fin D → ℝ) → ℕ → ModeIndex D)
    (hord : ∀ D : ℕ, 1 ≤ D → IsValidOrderingSelector D (ord D)) :
    ∀ᶠ D : ℕ in Filter.atTop,
      (D : ℝ) ^ (k - 1) / ((k - 1).factorial : ℝ) ≤ (countGk (ord D) k : ℝ) := by
  rw [Filter.eventually_atTop]
  by_cases hk1 : k = 1
  · subst hk1; refine ⟨1, fun D hD ↦ ?_⟩
    simpa using (by exact_mod_cast choose_pred_le_countGk hD hk (hord D hD) :
      ((Nat.choose D 0 : ℕ) : ℝ) ≤ (countGk (ord D) 1 : ℝ))
  · by_cases hk2 : k = 2
    · subst hk2; refine ⟨1, fun D hD ↦ ?_⟩
      simpa using (by exact_mod_cast choose_pred_le_countGk hD hk (hord D hD) :
        ((Nat.choose D 1 : ℕ) : ℝ) ≤ (countGk (ord D) 2 : ℝ))
    · have hk3 : 3 ≤ k := by omega
      let r : ℕ := k - 1
      refine ⟨2 * r * (r - 1) + r + 1, fun D hD ↦ ?_⟩
      have hD1 : 1 ≤ D := by omega
      have h1 := descFactorial_real_ge_of_large (D := D) (r := r) (by omega) (by omega)
      have hfact : r.factorial * (Nat.choose D r + (r - 1) * Nat.choose D (r - 1)) =
          D.descFactorial r + r * (r - 1) * D.descFactorial (r - 1) := by
        have er : r.factorial = r * (r - 1).factorial := by
          conv_lhs => rw [show r = (r - 1) + 1 by omega]
          rw [Nat.factorial_succ, show r - 1 + 1 = r by omega]
        rw [mul_add, ← Nat.descFactorial_eq_factorial_mul_choose D r]
        congr 1
        calc r.factorial * ((r - 1) * Nat.choose D (r - 1))
            = r * (r - 1) * ((r - 1).factorial * Nat.choose D (r - 1)) := by rw [er]; ring
          _ = r * (r - 1) * D.descFactorial (r - 1) := by
              rw [Nat.descFactorial_eq_factorial_mul_choose D (r - 1)]
      have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
      have hdiv : (D : ℝ) ^ r / (r.factorial : ℝ) ≤
          ((Nat.choose D r + (r - 1) * Nat.choose D (r - 1) : ℕ) : ℝ) := by
        rw [div_le_iff₀ hfac_pos, mul_comm]
        have hcast : ((r.factorial * (Nat.choose D r + (r - 1) * Nat.choose D (r - 1)) : ℕ) : ℝ) =
            ((D.descFactorial r + r * (r - 1) * D.descFactorial (r - 1) : ℕ) : ℝ) := by
          exact_mod_cast hfact
        push_cast [Nat.cast_sub (by omega : 1 ≤ r)] at h1 hcast ⊢; linarith
      have hcount : ((Nat.choose D r + (r - 1) * Nat.choose D (r - 1) : ℕ) : ℝ) ≤
          (countGk (ord D) k : ℝ) := by
        have hr1 : k - 2 = r - 1 := by omega
        rw [← hr1]
        exact_mod_cast choose_pred_add_le_countGk hD1 hk3 (hord D hD1)
      exact hdiv.trans hcount

private noncomputable def mapMode {D m : ℕ} (g : Fin m → Option (Fin D)) (u : ModeIndex m) :
    ModeIndex D :=
  fun r ↦ ⟨∏ j : Fin m, if g j = some r then (u j : ℕ) else 1,
    Finset.prod_pos fun j _ ↦ by split_ifs <;> [exact (u j).pos; exact Nat.one_pos]⟩

private noncomputable def mapSubOfModes (D m : ℕ)
    (p : (Fin m → Option (Fin D)) × Finset (ModeIndex m)) : Submodule ℝ ((Fin D → ℝ) → ℝ) :=
  Submodule.span ℝ ((eigenfun D) '' ((p.2.image (mapMode p.1) : Finset (ModeIndex D)) :
    Set (ModeIndex D)))

private noncomputable def upperDimFinset (D k : ℕ) :
    Finset ((Fin (k - 1) → Option (Fin D)) × Finset (ModeIndex (k - 1))) :=
  (Finset.univ : Finset (Fin (k - 1) → Option (Fin D))) ×ˢ (eligibleModes k (k - 1)).powerset

private lemma setGk_subset_mapSubOfModes {D k : ℕ} (hk : 1 ≤ k)
    {ord : (Fin D → ℝ) → ℕ → ModeIndex D} (hord : IsValidOrderingSelector D ord) :
    setGk ord k ⊆ (mapSubOfModes D (k - 1)) '' ↑(upperDimFinset D k) := by
  have hord' := (isValidOrderingSelector_def D ord).mp hord
  intro V hV; rw [setGk_def] at hV; rcases hV with ⟨a, ha, rfl⟩
  let σ := ord a; have hσ := hord' a ha; have hσ' := (isEigenOrdering_def D a σ).mp hσ
  let S : Finset (ModeIndex D) := (Finset.range k).image σ
  have h1_mem : oneMode D ∈ S :=
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hk, ord_zero_eq_oneMode ha hσ⟩
  let T : Finset (Fin D) := Finset.univ.filter fun r ↦ bump2Mode r ∈ S
  have hT_sub : T.image bump2Mode ⊆ S.erase (oneMode D) := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
    exact Finset.mem_erase.mpr ⟨bump2Mode_ne_one D r, (Finset.mem_filter.mp hr).2⟩
  have hT_card : T.card ≤ k - 1 := by
    have hS_le : S.card ≤ k := (Finset.card_image_le).trans (Finset.card_range k).le
    calc T.card = (T.image bump2Mode).card :=
          (Finset.card_image_of_injective _ (bump2Mode_injective D)).symm
      _ ≤ (S.erase (oneMode D)).card := Finset.card_le_card hT_sub
      _ = S.card - 1 := Finset.card_erase_of_mem h1_mem
      _ ≤ k - 1 := by omega
  have hi_supp : ∀ i ∈ S, ∀ r ∉ T, i r = 1 := fun i hi r hr ↦ by
    by_contra hne1
    have hpos := (i r).pos
    have hr2 : 2 ≤ (i r : ℕ) := by
      have : (i r : ℕ) ≠ 1 := fun h ↦ hne1 (PNat.coe_inj.mp h)
      omega
    have hb_in : bump2Mode r ∈ S := by
      by_cases heq : i = bump2Mode r
      · exact heq ▸ hi
      · have hbox : bump2Mode r ∈ modeBox i := mem_modeBox_iff.mpr fun q ↦ by
          by_cases hqr : q = r
          · simp only [bump2Mode, hqr, ↓reduceIte, PNat.val_ofNat]; exact hr2
          · simp only [bump2Mode, hqr, ↓reduceIte, PNat.val_ofNat]
            exact Nat.succ_le_of_lt ((i q).pos)
        rcases Finset.mem_image.mp hi with ⟨m, hm, rfl⟩
        obtain ⟨n, hn⟩ := hσ'.1.surjective (bump2Mode r)
        have hlt : n < m := by
          by_contra hge
          exact not_le_of_gt (eigenEnergy_lt_of_mem_modeBox_ne ha hbox (Ne.symm heq))
            (hn ▸ hσ'.2 (not_lt.mp hge))
        exact Finset.mem_image.mpr
          ⟨n, Finset.mem_range.mpr (lt_trans hlt (Finset.mem_range.mp hm)), hn⟩
    exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hb_in⟩)
  let g : Fin (k - 1) → Option (Fin D) :=
    fun m ↦ if hm : (m : ℕ) < T.card then some (T.equivFin.symm ⟨m.1, hm⟩).1 else none
  let u_of : ModeIndex D → ModeIndex (k - 1) :=
    fun i m ↦ match g m with | some r => i r | none => 1
  have hg_uniq : ∀ m₁ m₂ : Fin (k - 1), ∀ r : Fin D,
      g m₁ = some r → g m₂ = some r → m₁ = m₂ := fun m₁ m₂ r h1 h2 ↦ by
    by_cases hm1 : (m₁ : ℕ) < T.card
    · by_cases hm2 : (m₂ : ℕ) < T.card
      · simp only [g, hm1, hm2, ↓reduceDIte] at h1 h2
        have h12 : T.equivFin.symm ⟨m₁.1, hm1⟩ = T.equivFin.symm ⟨m₂.1, hm2⟩ :=
          Subtype.ext ((Option.some.inj h1).trans (Option.some.inj h2).symm)
        exact Fin.ext (congrArg (Fin.val : Fin T.card → ℕ) (T.equivFin.symm.injective h12))
      · simp [g, hm2] at h2
    · simp [g, hm1] at h1
  have hmap_u : ∀ i ∈ S, mapMode g (u_of i) = i := fun i hi ↦ by
    ext r; apply PNat.coe_inj.mp; dsimp [mapMode]
    by_cases hr : r ∈ T
    · let m' := T.equivFin ⟨r, hr⟩
      let m₀ : Fin (k - 1) := ⟨m'.1, m'.2.trans_le hT_card⟩
      have hm0 : g m₀ = some r := by simp [g, m₀, m'.2, m']
      rw [Finset.prod_eq_single m₀ (fun m _ hm ↦ by
        have hne : g m ≠ some r := fun h ↦ hm (hg_uniq m m₀ r h hm0)
        simp [hne]) (fun h ↦ absurd (Finset.mem_univ m₀) h)]
      simp [hm0, u_of]
    · have hnone : ∀ m : Fin (k - 1), g m ≠ some r := fun m hm ↦ by
        by_cases hlt : (m : ℕ) < T.card
        · simp only [g, hlt, ↓reduceDIte] at hm
          exact hr ((Option.some.inj hm) ▸ (T.equivFin.symm ⟨m.1, hlt⟩).2)
        · simp [g, hlt] at hm
      rw [Finset.prod_eq_one fun m _ ↦ by simp [hnone m]]
      exact (congrArg PNat.val (hi_supp i hi r hr)).symm
  let S' : Finset (ModeIndex (k - 1)) := S.image u_of
  have hS'_mem : S' ∈ (eligibleModes k (k - 1)).powerset :=
    Finset.mem_powerset.mpr fun u hu ↦ by
      rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
      rw [mem_eligibleModes_iff]
      have hsplit : (∏ m : Fin (k - 1), (u_of i m : ℕ)) =
          ∏ m : Fin T.card, (i (T.equivFin.symm m).1 : ℕ) := by
        have hsub' : (Finset.univ.filter fun m : Fin (k - 1) ↦ (m : ℕ) < T.card).prod
            (fun m ↦ (u_of i m : ℕ)) = ∏ m : Fin (k - 1), (u_of i m : ℕ) :=
          Finset.prod_subset (Finset.filter_subset _ _) fun m _ hm ↦ by
            have hm' : ¬ (m : ℕ) < T.card :=
              fun h ↦ hm (Finset.mem_filter.mpr ⟨Finset.mem_univ m, h⟩)
            simp [u_of, g, hm']
        rw [← hsub']
        refine Finset.prod_bij (fun m hm ↦ ⟨m.1, (Finset.mem_filter.mp hm).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin T.card → ℕ) h))
          (fun m _ ↦ ⟨⟨m.1, m.2.trans_le hT_card⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.2⟩, Fin.ext rfl⟩)
          (fun m hm ↦ by simp [u_of, g, (Finset.mem_filter.mp hm).2])
      rw [hsplit]
      have heqT : (∏ m : Fin T.card, (i (T.equivFin.symm m).1 : ℕ)) = ∏ r ∈ T, (i r : ℕ) := by
        rw [← Finset.prod_attach T (fun r ↦ (i r : ℕ))]
        exact Fintype.prod_equiv T.equivFin.symm _ _ fun _ ↦ rfl
      rw [heqT,
        Finset.prod_subset (Finset.subset_univ T) fun r _ hr ↦ by simp [hi_supp i hi r hr]]
      rcases Finset.mem_image.mp hi with ⟨m, hm, rfl⟩
      exact mem_eligibleModes_iff.mp (prod_le_of_pos_le ha hσ (Finset.mem_range.mp hm))
  have himg_eq : S'.image (mapMode g) = S := by
    ext i; simp only [Finset.mem_image, S']
    exact ⟨fun ⟨_, ⟨i', hi', rfl⟩, h⟩ ↦ h ▸ (hmap_u i' hi').symm ▸ hi',
      fun hi ↦ ⟨u_of i, ⟨i, hi, rfl⟩, hmap_u i hi⟩⟩
  refine ⟨(g, S'), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ g, hS'_mem⟩), ?_⟩
  dsimp only [mapSubOfModes]; rw [himg_eq, eigenspaceUpTo_def]; congr 2; ext i; simp [S, σ]

private lemma countGk_le_upper_dim {D k : ℕ} (hk : 1 ≤ k)
    {ord : (Fin D → ℝ) → ℕ → ModeIndex D} (hord : IsValidOrderingSelector D ord) :
    countGk ord k ≤ (D + 1) ^ (k - 1) * 2 ^ (eligibleModes k (k - 1)).card := by
  classical
  let U := upperDimFinset D k
  let f := mapSubOfModes D (k - 1)
  have hsub : setGk ord k ⊆ ((U.image f : Finset (Submodule ℝ ((Fin D → ℝ) → ℝ))) :
      Set (Submodule ℝ ((Fin D → ℝ) → ℝ))) := by
    rw [Finset.coe_image]; exact setGk_subset_mapSubOfModes hk hord
  have h1 : (setGk ord k).ncard ≤ (U.image f).card := by
    rw [← Set.ncard_coe_finset (U.image f)]
    exact Set.ncard_le_ncard hsub (U.image f).finite_toSet
  have h2 : (U.image f).card ≤ U.card := Finset.card_image_le
  have h3 : U.card = (D + 1) ^ (k - 1) * 2 ^ (eligibleModes k (k - 1)).card := by
    dsimp only [U]
    rw [upperDimFinset, Finset.card_product, Finset.card_univ, Finset.card_powerset,
      Fintype.card_fun, Fintype.card_option]
    simp_rw [Fintype.card_fin]
  rw [countGk_def]
  exact (h1.trans h2).trans h3.le

/-- Theorem 3 Part 6 (liminf asymptotic bound, `subreg.tex:165`): for any fixed `1 ≤ k` and any
valid ordering selector family `ord D`,
`1 ≤ liminf_{D → ∞} #_G(k, D) / (D^{k-1} / (k-1)!)`. -/
theorem theorem3_part6_asymptotic {k : ℕ} (hk : 1 ≤ k)
    (ord : ∀ D : ℕ, (Fin D → ℝ) → ℕ → ModeIndex D)
    (hord : ∀ D : ℕ, 1 ≤ D → IsValidOrderingSelector D (ord D)) :
    (1 : ℝ) ≤ Filter.liminf
      (fun D : ℕ ↦ (countGk (ord D) k : ℝ) / ((D : ℝ) ^ (k - 1) / ((k - 1).factorial : ℝ)))
      Filter.atTop := by
  let u : ℕ → ℝ := fun D ↦
    (countGk (ord D) k : ℝ) / ((D : ℝ) ^ (k - 1) / ((k - 1).factorial : ℝ))
  have hev : ∀ᶠ D : ℕ in Filter.atTop, (1 : ℝ) ≤ u D := by
    filter_upwards [theorem3_part6_eventually hk ord hord, Filter.eventually_ge_atTop 1]
      with D hle hD
    have hden : (0 : ℝ) < (D : ℝ) ^ (k - 1) / ((k - 1).factorial : ℝ) := by
      have : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
      have : (0 : ℝ) < ((k - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k - 1)
      positivity
    rwa [le_div_iff₀ hden, one_mul]
  let M : ℝ := 2 ^ (k - 1) * (2 ^ (eligibleModes k (k - 1)).card : ℝ) * ((k - 1).factorial : ℝ)
  have hub : ∀ᶠ D : ℕ in Filter.atTop, u D ≤ M := by
    filter_upwards [Filter.eventually_ge_atTop 1] with D hD
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
    have hfac_pos : (0 : ℝ) < ((k - 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (k - 1)
    have hcnt : (countGk (ord D) k : ℝ) ≤
        ((D + 1 : ℝ) ^ (k - 1)) * (2 ^ (eligibleModes k (k - 1)).card : ℝ) := by
      have hr : (countGk (ord D) k : ℝ) ≤
          (((D + 1) ^ (k - 1) * 2 ^ (eligibleModes k (k - 1)).card : ℕ) : ℝ) := by
        exact_mod_cast countGk_le_upper_dim hk (hord D hD)
      push_cast at hr; simpa using hr
    have h2D : (D + 1 : ℝ) ^ (k - 1) ≤ (2 * (D : ℝ)) ^ (k - 1) :=
      pow_le_pow_left₀ (by positivity) (by
        have h1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
        linarith) _
    rw [mul_pow] at h2D
    dsimp [u, M]
    rw [div_le_iff₀ (div_pos (pow_pos hD_pos _) hfac_pos)]
    calc (countGk (ord D) k : ℝ)
        ≤ (2 ^ (k - 1) * (D : ℝ) ^ (k - 1)) * (2 ^ (eligibleModes k (k - 1)).card : ℝ) :=
          hcnt.trans (mul_le_mul_of_nonneg_right h2D (by positivity))
      _ = (2 ^ (k - 1) * (2 ^ (eligibleModes k (k - 1)).card : ℝ) * ((k - 1).factorial : ℝ)) *
            ((D : ℝ) ^ (k - 1) / ((k - 1).factorial : ℝ)) := by field_simp [hfac_pos.ne']
  exact Filter.le_liminf_of_le (Filter.isCoboundedUnder_ge_of_eventually_le Filter.atTop hub) hev

/-- Joint non-vacuity witness for the standing hypotheses of Theorem 3 (`D = 2`, `k = 3`,
`a = ![1, 2]`, `ord = canonicalEigenOrder 2 (by omega)`), verifying Parts 1 and 4–5 explicitly
alongside the fixed-`k = 3` asymptotic family for Part 6. -/
theorem theorem3_nonvacuity_witness :
    ∃ (a : Fin 2 → ℝ) (ord : (Fin 2 → ℝ) → ℕ → ModeIndex 2)
      (ordFam : ∀ D : ℕ, (Fin D → ℝ) → ℕ → ModeIndex D),
      a = ![1, 2] ∧
      ord = canonicalEigenOrder 2 (by omega) ∧
      IsPosCoeffs a ∧
      IsValidOrderingSelector 2 ord ∧
      countFk ord 3 ≤ divisorSum 2 3 ∧
      (countFk ord 3 : ℝ) ≤ 3 * (2 : ℝ) ^ Real.logb 2 3 ∧
      Nat.choose (3 + 2 - 2) (2 - 1) ≤ countGk ord 3 ∧
      (3 : ℝ) ^ (2 - 1) / ((2 - 1).factorial : ℝ) ≤ (countGk ord 3 : ℝ) ∧
      (∀ D : ℕ, 1 ≤ D → IsValidOrderingSelector D (ordFam D)) ∧
      (∀ᶠ D : ℕ in Filter.atTop,
        (D : ℝ) ^ (3 - 1) / ((3 - 1).factorial : ℝ) ≤ (countGk (ordFam D) 3 : ℝ)) ∧
      (1 : ℝ) ≤ Filter.liminf
        (fun D : ℕ ↦ (countGk (ordFam D) 3 : ℝ) / ((D : ℝ) ^ (3 - 1) / ((3 - 1).factorial : ℝ)))
        Filter.atTop := by
  let a : Fin 2 → ℝ := ![1, 2]
  let ord : (Fin 2 → ℝ) → ℕ → ModeIndex 2 := canonicalEigenOrder 2 (by omega)
  let ordFam : ∀ D : ℕ, (Fin D → ℝ) → ℕ → ModeIndex D :=
    fun D ↦ if hD : 1 ≤ D then canonicalEigenOrder D hD else fun _ _ ↦ 1
  have ha : IsPosCoeffs a := (isPosCoeffs_def a).mpr fun j ↦ by fin_cases j <;> norm_num [a]
  have hord : IsValidOrderingSelector 2 ord :=
    isValidOrderingSelector_canonicalEigenOrder 2 (by omega)
  have hordFam : ∀ D : ℕ, 1 ≤ D → IsValidOrderingSelector D (ordFam D) := fun D hD ↦ by
    simp only [ordFam, hD, ↓reduceDIte]
    exact isValidOrderingSelector_canonicalEigenOrder D hD
  refine ⟨a, ord, ordFam, rfl, rfl, ha, hord,
    countFk_le_divisorSum hord (by omega),
    theorem3_part4_upper_bound (D := 2) (k := 3) (by omega) (by omega) hord,
    choose_le_countGk (D := 2) (k := 3) (by omega) (by omega) hord,
    by simpa using theorem3_part5_lower_bound (D := 2) (k := 3) (by omega) (by omega) hord,
    hordFam,
    theorem3_part6_eventually (by omega) ordFam hordFam,
    theorem3_part6_asymptotic (by omega) ordFam hordFam⟩

end Asymptotic

end Papers.arxiv_2509_23249
