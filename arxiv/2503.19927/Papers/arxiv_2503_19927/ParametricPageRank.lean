module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Contreras-Aso, Regino Criado,
   Miguel Romance, "Fully personalized PageRank and algebraic methods to distribute a random
   walker", arXiv:2503.19927 (v1), https://arxiv.org/abs/2503.19927v1, DOI:
   https://doi.org/10.1007/s40314-025-03336-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_19927.Defs

/-!
# Parametric Controllability of Classical PageRank

Formalization of Sections 4.1 and 4.2 (`content_PRcontrol.tex:333-486`) of Contreras-Aso, Criado,
and Romance (`arXiv:2503.19927v1`), proved under standard Lean axioms:

1. **Localization of classical PageRank** (Definition 1 and Theorem 6,
   `content_PRcontrol.tex:342-356`): for a row-stochastic transition matrix `P` on a
   nontrivial finite vertex set `V` and damping factor `α ∈ (0, 1)`, the set of achievable
   PageRank scores `prLocalization P α i` at node `i` as the personalization vector `v` varies
   over the open probability simplex `stdSimplexInterior V` equals the open interval
   `(min_j X j i, X i i)`, where `X = (1 - α) • (1 - α • P)⁻¹`.
2. **Complete control characterization** (Theorem 7, `content_PRcontrol.tex:426-428`): a target
   positive probability vector `π₀ ∈ stdSimplexInterior V` is realized as `pageRankVec P α v` for
   some `v ∈ stdSimplexInterior V` if and only if `α * (π₀ ᵥ* P) j < π₀ j` for every node `j`.
3. **Barycenter and ranking control characterization** (Theorem 8, Eq. (15), and Eq. (16),
   `content_PRcontrol.tex:450-462`): the uniform barycenter
   `(1 / |V|, ..., 1 / |V|)` is achievable, and every total preorder (`IsPreorder`, `Std.Total`,
   realized via `RepresentsTotalPreorder`) or strict linear order on `V` is realizable by some
   `v ∈ stdSimplexInterior V`, if and only if `α * ∑ i, P i j < 1` for every node `j`,
   equivalently `max_j ∑ i, P i j < α⁻¹` (Eq. (16)).

## Main declarations

- `Papers.arxiv_2503_19927.prLocalization`: reachable PageRank score set at a fixed node.
- `Papers.arxiv_2503_19927.prFundMatrix`: fundamental resolvent matrix
  `X = (1 - α) • (1 - α • P)⁻¹`.
- `Papers.arxiv_2503_19927.prFundMatrix_offDiag_lt_diag`: strict column-entry diagonal
  dominance `X j i < X i i` for `j ≠ i`.
- `Papers.arxiv_2503_19927.prLocalization_eq_Ioo`: open-interval characterization of
  `prLocalization P α i`.
- `Papers.arxiv_2503_19927.exists_posSimplex_pageRankVec_iff`: necessary and sufficient
  condition for complete parametric control.
- `Papers.arxiv_2503_19927.barycenter_mem_range_pageRankVec_iff`: characterization of when
  the simplex barycenter lies in the PageRank image.
- `Papers.arxiv_2503_19927.colSum_sup'_lt_inv_iff`: equivalence between
  `∀ j, α * ∑ i, P i j < 1` and `sup'_j ∑ i, P i j < α⁻¹` (Eq. (16)).
- `Papers.arxiv_2503_19927.preorder_rankingControl_iff` and
  `Papers.arxiv_2503_19927.preorder_rankingControl_iff_sup'`: characterization of total preorder
  ranking control (Theorem 8, Eq. (16)).
- `Papers.arxiv_2503_19927.strictOrder_rankingControl_iff` and
  `Papers.arxiv_2503_19927.strictOrder_rankingControl_iff_sup'`: characterization of strict
  linear ranking control (Theorem 8, Eq. (16)).

## Source correspondence

- `content_PRcontrol.tex` (`arXiv:2503.19927v1`):
  - Section 4.1: Definition 1 (`content_PRcontrol.tex:342-347`, `prLocalization`) and Theorem 6
    (`content_PRcontrol.tex:350-356`, `prLocalization_eq_Ioo`).
  - Section 4.2.1: Theorem 7 (`content_PRcontrol.tex:426-428`,
    `exists_posSimplex_pageRankVec_iff`).
  - Section 4.2.2: Eq. (15) (`content_PRcontrol.tex:450`,
    `barycenter_mem_range_pageRankVec_iff`) and Theorem 8 with Eq. (16)
    (`content_PRcontrol.tex:457-462`, `colSum_sup'_lt_inv_iff`, `preorder_rankingControl_iff`,
    `preorder_rankingControl_iff_sup'`, `strictOrder_rankingControl_iff`,
    `strictOrder_rankingControl_iff_sup'`).

## Formalization Notes

- `prLocalization_eq_Ioo` requires `[Nontrivial V]` (`|V| ≥ 2`) because on a 1-vertex graph,
  `stdSimplexInterior V` is a singleton `{1}` whereas `Set.Ioo 1 1 = ∅`. See
  `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2503_19927

open Matrix Finset TopologicalSpace Order

public section

section Localization

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The localization of classical PageRank at node `i`: the set of all `i`-th PageRank scores
attained as the personalization vector `v` ranges over `stdSimplexInterior V`. -/
def prLocalization (P : Matrix V V ℝ) (α : ℝ) (i : V) : Set ℝ :=
  {x : ℝ | ∃ v ∈ stdSimplexInterior V, pageRankVec P α v i = x}

/-- Membership characterization for `prLocalization`. -/
@[simp] theorem mem_prLocalization_iff {P : Matrix V V ℝ} {α : ℝ} {i : V} {x : ℝ} :
    x ∈ prLocalization P α i ↔ ∃ v ∈ stdSimplexInterior V, pageRankVec P α v i = x :=
  Iff.rfl

/-- The fundamental PageRank resolvent matrix `X = (1 - α) • (1 - α • P)⁻¹`. -/
noncomputable def prFundMatrix (P : Matrix V V ℝ) (α : ℝ) : Matrix V V ℝ :=
  (1 - α) • (1 - α • P)⁻¹

/-- Definitional expansion of `prFundMatrix`. -/
theorem prFundMatrix_def (P : Matrix V V ℝ) (α : ℝ) :
    prFundMatrix P α = (1 - α) • (1 - α • P)⁻¹ := by
  simp [prFundMatrix]

/-- Entry formula for `prFundMatrix`. -/
@[simp] theorem prFundMatrix_apply (P : Matrix V V ℝ) (α : ℝ) (i j : V) :
    prFundMatrix P α i j = (1 - α) * (1 - α • P)⁻¹ i j := by
  simp [prFundMatrix]

/-- Entrywise expansion of `pageRankVec` as a `v`-weighted column combination of `prFundMatrix`. -/
theorem pageRankVec_apply_eq_sum_prFundMatrix (P : Matrix V V ℝ) (α : ℝ) (v : V → ℝ) (i : V) :
    pageRankVec P α v i = ∑ j, v j * prFundMatrix P α j i := by
  simp only [pageRankVec_apply, prFundMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Entrywise nonnegativity of `prFundMatrix P α` for row-stochastic `P` and `α ∈ [0, 1)`. -/
theorem prFundMatrix_nonneg {P : Matrix V V ℝ} (hP : P ∈ Matrix.rowStochastic ℝ V)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (i j : V) :
    0 ≤ prFundMatrix P α i j :=
  mul_nonneg (sub_nonneg.mpr hα1.le) (inv_one_sub_smul_rowStochastic_nonneg hP hα0 hα1 i j)

private lemma prFundMatrix_row_eq {P : Matrix V V ℝ} (hP : P ∈ Matrix.rowStochastic ℝ V)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (k i : V) :
    prFundMatrix P α k i - α * ∑ r, P k r * prFundMatrix P α r i =
      if k = i then 1 - α else 0 := by
  have hu := isUnit_one_sub_smul_rowStochastic hP hα0 hα1
  have hdet : IsUnit (1 - α • P).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hmul : (1 - α • P) * prFundMatrix P α = (1 - α) • (1 : Matrix V V ℝ) := by
    rw [prFundMatrix_def, Matrix.mul_smul, Matrix.mul_nonsing_inv _ hdet]
  have hki := congrFun (congrFun hmul k) i
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    smul_eq_mul, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero, mul_one,
    mul_assoc, ← Finset.mul_sum] at hki
  exact hki

/-- Each diagonal entry of `prFundMatrix P α` is strictly positive for `α ∈ [0, 1)`. -/
theorem prFundMatrix_diag_pos {P : Matrix V V ℝ} (hP : P ∈ Matrix.rowStochastic ℝ V)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (i : V) :
    0 < prFundMatrix P α i i := by
  have hrow := prFundMatrix_row_eq hP hα0 hα1 i i
  simp only [↓reduceIte] at hrow
  have hsum_nonneg : 0 ≤ α * ∑ r, P i r * prFundMatrix P α r i :=
    mul_nonneg hα0 (Finset.sum_nonneg fun r _ ↦
      mul_nonneg (hP.1 i r) (prFundMatrix_nonneg hP hα0 hα1 r i))
  linarith [sub_pos.mpr hα1]

/-- Strict column-entry diagonal dominance of `prFundMatrix P α`: for `α ∈ (0, 1)` and `j ≠ i`,
`prFundMatrix P α j i < prFundMatrix P α i i`. -/
theorem prFundMatrix_offDiag_lt_diag {P : Matrix V V ℝ} (hP : P ∈ Matrix.rowStochastic ℝ V)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (j i : V) (hji : j ≠ i) :
    prFundMatrix P α j i < prFundMatrix P α i i := by
  have : Nonempty V := ⟨i⟩
  obtain ⟨k, _, hk⟩ :=
    Finset.exists_max_image Finset.univ (fun r ↦ prFundMatrix P α r i) Finset.univ_nonempty
  have hki : k = i := by
    by_contra hne
    have hrow := prFundMatrix_row_eq hP hα.1.le hα.2 k i
    simp only [hne, ↓reduceIte] at hrow
    have hle : ∑ r, P k r * prFundMatrix P α r i ≤ prFundMatrix P α k i := by
      calc ∑ r, P k r * prFundMatrix P α r i
          ≤ ∑ r, P k r * prFundMatrix P α k i :=
            Finset.sum_le_sum fun r _ ↦
              mul_le_mul_of_nonneg_left (hk r (Finset.mem_univ r)) (hP.1 k r)
        _ = (∑ r, P k r) * prFundMatrix P α k i := (Finset.sum_mul _ _ _).symm
        _ = prFundMatrix P α k i := by
            rw [Matrix.sum_row_of_mem_rowStochastic hP k, one_mul]
    have hk_nonneg := prFundMatrix_nonneg hP hα.1.le hα.2 k i
    have hk_eq : prFundMatrix P α k i = 0 := by nlinarith [hα.1, hα.2]
    have hii_le : prFundMatrix P α i i ≤ 0 := hk_eq ▸ hk i (Finset.mem_univ i)
    linarith [prFundMatrix_diag_pos hP hα.1.le hα.2 i]
  subst hki
  have hrow_j := prFundMatrix_row_eq hP hα.1.le hα.2 j k
  simp only [hji, ↓reduceIte] at hrow_j
  have hle_j : ∑ r, P j r * prFundMatrix P α r k ≤ prFundMatrix P α k k := by
    calc ∑ r, P j r * prFundMatrix P α r k
        ≤ ∑ r, P j r * prFundMatrix P α k k :=
          Finset.sum_le_sum fun r _ ↦
            mul_le_mul_of_nonneg_left (hk r (Finset.mem_univ r)) (hP.1 j r)
      _ = (∑ r, P j r) * prFundMatrix P α k k := (Finset.sum_mul _ _ _).symm
      _ = prFundMatrix P α k k := by
          rw [Matrix.sum_row_of_mem_rowStochastic hP j, one_mul]
  have hkk_pos := prFundMatrix_diag_pos hP hα.1.le hα.2 k
  nlinarith [hα.1, hα.2]

private lemma prFundMatrix_le_diag {P : Matrix V V ℝ} (hP : P ∈ Matrix.rowStochastic ℝ V)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (j i : V) :
    prFundMatrix P α j i ≤ prFundMatrix P α i i := by
  by_cases hji : j = i
  · subst hji; exact le_rfl
  · exact (prFundMatrix_offDiag_lt_diag hP hα j i hji).le

/-- Localization theorem for classical PageRank: for a
nontrivial finite vertex set `V`, row-stochastic `P`, and `α ∈ (0, 1)`, the reachable PageRank
scores at node `i` form the open interval `(min_j X j i, X i i)`. -/
theorem prLocalization_eq_Ioo [Nontrivial V] {P : Matrix V V ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (i : V) :
    prLocalization P α i =
      Set.Ioo (Finset.univ.inf' Finset.univ_nonempty fun j ↦ prFundMatrix P α j i)
        (prFundMatrix P α i i) := by
  set m : ℝ := Finset.univ.inf' Finset.univ_nonempty fun j ↦ prFundMatrix P α j i
  obtain ⟨j₀, hj₀⟩ := exists_ne i
  have hm_lt_diag : m < prFundMatrix P α i i :=
    lt_of_le_of_lt (Finset.inf'_le _ (Finset.mem_univ j₀))
      (prFundMatrix_offDiag_lt_diag hP hα j₀ i hj₀)
  ext x
  simp only [mem_prLocalization_iff, mem_stdSimplexInterior_iff, Set.mem_Ioo]
  constructor
  · rintro ⟨v, ⟨hv_pos, hv_sum⟩, rfl⟩
    rw [pageRankVec_apply_eq_sum_prFundMatrix]
    refine ⟨?_, ?_⟩
    · calc m = (∑ j, v j) * m := by rw [hv_sum, one_mul]
        _ = ∑ j, v j * m := Finset.sum_mul _ _ _
        _ < ∑ j, v j * prFundMatrix P α j i :=
          Finset.sum_lt_sum
            (fun j _ ↦ mul_le_mul_of_nonneg_left
              (Finset.inf'_le _ (Finset.mem_univ j)) (hv_pos j).le)
            ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hm_lt_diag (hv_pos i)⟩
    · calc ∑ j, v j * prFundMatrix P α j i
          < ∑ j, v j * prFundMatrix P α i i :=
            Finset.sum_lt_sum
              (fun j _ ↦ mul_le_mul_of_nonneg_left
                (prFundMatrix_le_diag hP hα j i) (hv_pos j).le)
              ⟨j₀, Finset.mem_univ j₀,
                mul_lt_mul_of_pos_left (prFundMatrix_offDiag_lt_diag hP hα j₀ i hj₀) (hv_pos j₀)⟩
        _ = (∑ j, v j) * prFundMatrix P α i i := (Finset.sum_mul _ _ _).symm
        _ = prFundMatrix P α i i := by rw [hv_sum, one_mul]
  · rintro ⟨hmx, hxi⟩
    obtain ⟨j₁, _, hj₁_eq⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ prFundMatrix P α j i)
    have hj₁_val : prFundMatrix P α j₁ i = m := hj₁_eq.symm
    have hj₁_ne : j₁ ≠ i := by
      intro h
      subst h
      linarith
    have hN_gt : (1 : ℝ) < (Fintype.card V : ℝ) := by
      exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card V)
    set N : ℝ := (Fintype.card V : ℝ)
    have hN1_pos : 0 < N - 1 := sub_pos.mpr hN_gt
    set D : ℝ := prFundMatrix P α i i - m
    have hD_pos : 0 < D := sub_pos.mpr hm_lt_diag
    set ε : ℝ := min (1 / 2) (min (x - m) (prFundMatrix P α i i - x) / (2 * D))
    have hε_pos : 0 < ε := by
      refine lt_min (by norm_num) (div_pos (lt_min (sub_pos.mpr hmx) (sub_pos.mpr hxi)) ?_)
      linarith
    have hε_lt_one : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hεD_lt1 : ε * D < x - m := by
      have h1 : ε ≤ (x - m) / (2 * D) :=
        le_trans (min_le_right _ _)
          (div_le_div_of_nonneg_right (min_le_left _ _) (by linarith))
      have h2 : ε * (2 * D) ≤ x - m := (le_div_iff₀ (by linarith)).mp h1
      nlinarith [sub_pos.mpr hmx]
    have hεD_lt2 : ε * D < prFundMatrix P α i i - x := by
      have h1 : ε ≤ (prFundMatrix P α i i - x) / (2 * D) :=
        le_trans (min_le_right _ _)
          (div_le_div_of_nonneg_right (min_le_right _ _) (by linarith))
      have h2 : ε * (2 * D) ≤ prFundMatrix P α i i - x := (le_div_iff₀ (by linarith)).mp h1
      nlinarith [sub_pos.mpr hxi]
    let u : V → V → ℝ := fun s r ↦ if r = s then 1 - ε else ε / (N - 1)
    have hu_pos : ∀ s r, 0 < u s r := by
      intro s r
      dsimp only [u]
      split_ifs
      · exact sub_pos.mpr hε_lt_one
      · exact div_pos hε_pos hN1_pos
    have hu_sum : ∀ s, ∑ r, u s r = 1 := by
      intro s
      dsimp only [u]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s)]
      simp only [↓reduceIte]
      have herase :
          ∑ r ∈ Finset.univ.erase s, (if r = s then 1 - ε else ε / (N - 1)) =
            (N - 1) * (ε / (N - 1)) := by
        have hcongr :
            ∑ r ∈ Finset.univ.erase s, (if r = s then 1 - ε else ε / (N - 1)) =
              ∑ _r ∈ Finset.univ.erase s, ε / (N - 1) := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hrs : r ≠ s := Finset.ne_of_mem_erase hr
          simp [hrs]
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ s),
          Finset.card_univ, nsmul_eq_mul, Nat.cast_sub (Nat.one_le_of_lt Fintype.one_lt_card),
          Nat.cast_one]
      rw [herase, mul_div_cancel₀ _ hN1_pos.ne']
      ring
    set A : ℝ := ∑ r, u i r * prFundMatrix P α r i
    set B : ℝ := ∑ r, u j₁ r * prFundMatrix P α r i
    have hA_gt : x < A := by
      have hlow : prFundMatrix P α i i - ε * D ≤ A := by
        have hsplit : ∑ r, u i r * (prFundMatrix P α r i - m) = A - m := by
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hu_sum i, one_mul, A]
        have hterm : u i i * (prFundMatrix P α i i - m) ≤
            ∑ r, u i r * (prFundMatrix P α r i - m) :=
          Finset.single_le_sum (f := fun r ↦ u i r * (prFundMatrix P α r i - m))
            (fun r _ ↦ mul_nonneg (hu_pos i r).le
              (sub_nonneg.mpr (Finset.inf'_le _ (Finset.mem_univ r))))
            (Finset.mem_univ i)
        have hui : u i i = 1 - ε := by simp [u]
        rw [hui] at hterm
        dsimp only [D] at hterm ⊢
        linarith
      linarith
    have hB_lt : B < x := by
      have hhigh : B ≤ m + ε * D := by
        have hsplit : ∑ r, u j₁ r * (prFundMatrix P α i i - prFundMatrix P α r i) =
            prFundMatrix P α i i - B := by
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hu_sum j₁, one_mul, B]
        have hterm : u j₁ j₁ * (prFundMatrix P α i i - prFundMatrix P α j₁ i) ≤
            ∑ r, u j₁ r * (prFundMatrix P α i i - prFundMatrix P α r i) :=
          Finset.single_le_sum (f := fun r ↦ u j₁ r * (prFundMatrix P α i i - prFundMatrix P α r i))
            (fun r _ ↦ mul_nonneg (hu_pos j₁ r).le
              (sub_nonneg.mpr (prFundMatrix_le_diag hP hα r i)))
            (Finset.mem_univ j₁)
        have huj : u j₁ j₁ = 1 - ε := by simp [u]
        rw [huj, hj₁_val] at hterm
        dsimp only [D] at hterm ⊢
        linarith
      linarith
    set t : ℝ := (x - B) / (A - B)
    have hAB_pos : 0 < A - B := sub_pos.mpr (lt_trans hB_lt hA_gt)
    have ht_pos : 0 < t := div_pos (sub_pos.mpr hB_lt) hAB_pos
    have ht_lt_one : t < 1 := (div_lt_one hAB_pos).mpr (sub_lt_sub_right hA_gt B)
    let w : V → ℝ := fun r ↦ t * u i r + (1 - t) * u j₁ r
    refine ⟨w, ⟨fun r ↦ ?_, ?_⟩, ?_⟩
    · exact add_pos (mul_pos ht_pos (hu_pos i r))
        (mul_pos (sub_pos.mpr ht_lt_one) (hu_pos j₁ r))
    · simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum, hu_sum]
      ring
    · rw [pageRankVec_apply_eq_sum_prFundMatrix]
      calc ∑ r, w r * prFundMatrix P α r i
          = t * A + (1 - t) * B := by
            simp only [w, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, A, B]
        _ = B + t * (A - B) := by ring
        _ = B + (x - B) := by
            dsimp only [t]
            rw [div_mul_cancel₀ _ hAB_pos.ne']
        _ = x := by ring

end Localization

section CompleteControl

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Complete parametric control characterization: for row-stochastic
`P`, damping `α ∈ (0, 1)`, and target `π₀ ∈ stdSimplexInterior V`, there exists
`v ∈ stdSimplexInterior V` with `pageRankVec P α v = π₀` if and only if
`α * (π₀ ᵥ* P) j < π₀ j` for every `j : V`. -/
theorem exists_posSimplex_pageRankVec_iff {P : Matrix V V ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {π₀ : V → ℝ} (hπ₀ : π₀ ∈ stdSimplexInterior V) :
    (∃ v ∈ stdSimplexInterior V, pageRankVec P α v = π₀) ↔
      ∀ j : V, α * (π₀ ᵥ* P) j < π₀ j := by
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα.2
  simp only [mem_stdSimplexInterior_iff] at hπ₀ ⊢
  constructor
  · rintro ⟨v, ⟨hv_pos, _⟩, rfl⟩ j
    have hsub := congrFun (pageRankVec_vecMul_one_sub hP hα.1.le hα.2 v) j
    simp only [Matrix.vecMul, dotProduct, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply] at hsub
    have hmul : ∑ x, pageRankVec P α v x * (α * P x j) =
        α * ∑ x, pageRankVec P α v x * P x j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    have hvj : 0 < (1 - α) * v j := mul_pos h1α_pos (hv_pos j)
    simp only [Matrix.vecMul, dotProduct]
    linarith
  · intro hcond
    let v : V → ℝ := (1 - α)⁻¹ • (π₀ ᵥ* (1 - α • P))
    have hv_apply : ∀ j, v j = (1 - α)⁻¹ * (π₀ j - α * (π₀ ᵥ* P) j) := by
      intro j
      simp only [v, Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct, Matrix.sub_apply,
        Matrix.one_apply, Matrix.smul_apply, mul_sub, mul_ite, mul_one, mul_zero,
        Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hmul : ∑ x, π₀ x * (α * P x j) = α * ∑ x, π₀ x * P x j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hmul]
    refine ⟨v, ⟨fun j ↦ ?_, ?_⟩, ?_⟩
    · rw [hv_apply]
      exact mul_pos (inv_pos.mpr h1α_pos) (sub_pos.mpr (hcond j))
    · have hsumP : ∑ j, (π₀ ᵥ* P) j = 1 := by
        simp only [Matrix.vecMul, dotProduct]
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, Matrix.sum_row_of_mem_rowStochastic hP, mul_one, hπ₀.2]
      simp only [hv_apply, ← Finset.mul_sum, Finset.sum_sub_distrib, hπ₀.2, hsumP, mul_one,
        inv_mul_cancel₀ h1α_pos.ne']
    · have hu := isUnit_one_sub_smul_rowStochastic hP hα.1.le hα.2
      have hdet : IsUnit (1 - α • P).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
      have hsub_eq : pageRankVec P α v ᵥ* (1 - α • P) = π₀ ᵥ* (1 - α • P) := by
        rw [pageRankVec_vecMul_one_sub hP hα.1.le hα.2 v]
        simp only [v, smul_smul, mul_inv_cancel₀ h1α_pos.ne', one_smul]
      have hinv := congrArg (· ᵥ* (1 - α • P)⁻¹) hsub_eq
      simpa only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdet,
        Matrix.vecMul_one] using hinv

end CompleteControl

section PreorderHelpers

variable {V : Type*} [Fintype V]

private def preorderRank (r : V → V → Prop) [DecidableRel r] (i : V) : ℕ :=
  (Finset.univ.filter fun k ↦ r k i).card

private lemma preorderRank_le_iff {r : V → V → Prop} [DecidableRel r]
    (hr₁ : IsPreorder V r) (hr₂ : Std.Total r) (i j : V) :
    preorderRank r i ≤ preorderRank r j ↔ r i j := by
  constructor
  · intro hcard
    rcases hr₂.total i j with hij | hji
    · exact hij
    · have hsub :
          (Finset.univ.filter fun k ↦ r k j) ⊆ (Finset.univ.filter fun k ↦ r k i) := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact hr₁.trans k j i hk hji
      have heq :
          (Finset.univ.filter fun k ↦ r k j) = (Finset.univ.filter fun k ↦ r k i) :=
        Finset.eq_of_subset_of_card_le hsub hcard
      have hi_mem : i ∈ (Finset.univ.filter fun k ↦ r k i) := by
        simp [hr₁.refl i]
      rw [← heq] at hi_mem
      simpa using hi_mem
  · intro hij
    refine Finset.card_le_card fun k hk ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hr₁.trans k i j hk hij

end PreorderHelpers

section RankingControl

variable {V : Type*} [Fintype V]

/-- Explicit maximum column-sum reformulation of the ranking-control condition
(Eq. (16), `content_PRcontrol.tex:459`): for `α ∈ (0, 1)`, `α * ∑ i, P i j < 1` for every `j : V`
if and only if `max_j ∑ i, P i j < α⁻¹`. -/
theorem colSum_sup'_lt_inv_iff [Nonempty V] {P : Matrix V V ℝ} {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    (∀ j : V, α * ∑ i, P i j < 1) ↔
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ∑ i, P i j) < α⁻¹ := by
  rw [Finset.sup'_lt_iff]
  simp only [Finset.mem_univ, forall_const, ← one_div, lt_div_iff₀' hα.1]

variable [DecidableEq V]

/-- Barycenter reachability characterization (Eq. (15) and Eq. (16),
`content_PRcontrol.tex:450,459`): the uniform vector `fun _ ↦ |V|⁻¹` is attained as
`pageRankVec P α v` for some `v ∈ stdSimplexInterior V` if and only if `α * ∑ i, P i j < 1` for
every node `j`. -/
theorem barycenter_mem_range_pageRankVec_iff [Nonempty V] {P : Matrix V V ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    (∃ v ∈ stdSimplexInterior V, pageRankVec P α v = fun _ ↦ (Fintype.card V : ℝ)⁻¹) ↔
      ∀ j : V, α * ∑ i, P i j < 1 := by
  set e₀ : V → ℝ := fun _ ↦ (Fintype.card V : ℝ)⁻¹
  have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  have he₀ : e₀ ∈ stdSimplexInterior V := by
    rw [mem_stdSimplexInterior_iff]
    refine ⟨fun _ ↦ inv_pos.mpr hN_pos, ?_⟩
    simp only [e₀, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ hN_pos.ne']
  rw [exists_posSimplex_pageRankVec_iff hP hα he₀]
  refine forall_congr' fun j ↦ ?_
  have hmul : α * (e₀ ᵥ* P) j = (Fintype.card V : ℝ)⁻¹ * (α * ∑ i, P i j) := by
    simp only [e₀, Matrix.vecMul, dotProduct, ← Finset.mul_sum]
    ring
  rw [hmul]
  dsimp only [e₀]
  constructor
  · intro h
    by_contra! hge
    have hle : (Fintype.card V : ℝ)⁻¹ ≤ (Fintype.card V : ℝ)⁻¹ * (α * ∑ i, P i j) :=
      le_mul_of_one_le_right (inv_nonneg.mpr hN_pos.le) hge
    linarith
  · intro hlt
    simpa [one_mul] using mul_lt_mul_of_pos_left hlt (inv_pos.mpr hN_pos)

/-- Total-preorder ranking control characterization: every total preorder
on `V` (`IsPreorder V r`, `Std.Total r`) is realized (`RepresentsTotalPreorder`) by
`pageRankVec P α v` for some `v ∈ stdSimplexInterior V` if and only if `α * ∑ i, P i j < 1` for
every node `j`. -/
theorem preorder_rankingControl_iff [Nonempty V] {P : Matrix V V ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    (∀ r : V → V → Prop, IsPreorder V r → Std.Total r →
      ∃ v ∈ stdSimplexInterior V, RepresentsTotalPreorder r (pageRankVec P α v)) ↔
      ∀ j : V, α * ∑ i, P i j < 1 := by
  constructor
  · intro hreach j₀
    by_contra! hj₀
    let r : V → V → Prop := fun a b ↦ a = j₀ ∨ b ≠ j₀
    have hr₁ : IsPreorder V r :=
      { refl := fun x ↦ by
          by_cases hx : x = j₀
          · exact Or.inl hx
          · exact Or.inr hx
        trans := fun x y z hxy hyz ↦ by
          rcases hxy with rfl | hy
          · exact Or.inl rfl
          · rcases hyz with rfl | hz
            · exact False.elim (hy rfl)
            · exact Or.inr hz }
    have hr₂ : Std.Total r :=
      { total := fun x y ↦ by
          by_cases hx : x = j₀
          · exact Or.inl (Or.inl hx)
          · exact Or.inr (Or.inr hx) }
    obtain ⟨v, hv, hreal⟩ := hreach r hr₁ hr₂
    rw [mem_stdSimplexInterior_iff] at hv
    rw [representsTotalPreorder_iff] at hreal
    set π := pageRankVec P α v
    have hπ_mem :=
      pageRankVec_mem_stdSimplexInterior hP hα.1.le hα.2 (mem_stdSimplexInterior_iff.mpr hv)
    rw [mem_stdSimplexInterior_iff] at hπ_mem
    have hmin : ∀ i, π j₀ ≤ π i := fun i ↦ (hreal j₀ i).mp (Or.inl rfl)
    have hsub := congrFun (pageRankVec_vecMul_one_sub hP hα.1.le hα.2 v) j₀
    simp only [Matrix.vecMul, dotProduct, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply] at hsub
    have hsum_ge : π j₀ * (α * ∑ i, P i j₀) ≤ α * ∑ i, π i * P i j₀ := by
      calc π j₀ * (α * ∑ i, P i j₀)
          = α * (π j₀ * ∑ i, P i j₀) := by ring
        _ = α * ∑ i, π j₀ * P i j₀ := by rw [Finset.mul_sum]
        _ ≤ α * ∑ i, π i * P i j₀ :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hmin i) (hP.1 i j₀))
              hα.1.le
    have hprod_ge : π j₀ ≤ π j₀ * (α * ∑ i, P i j₀) :=
      le_mul_of_one_le_right (hπ_mem.1 j₀).le hj₀
    have hvj₀ : 0 < (1 - α) * v j₀ := mul_pos (sub_pos.mpr hα.2) (hv.1 j₀)
    have hsub' : π j₀ - α * ∑ i, π i * P i j₀ = (1 - α) * v j₀ := by
      have hmul : ∑ x, π x * (α * P x j₀) = α * ∑ i, π i * P i j₀ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      dsimp only [π] at hmul ⊢
      linarith
    linarith
  · intro hcol r hr₁ hr₂
    classical
    let s : V → ℝ := fun i ↦ (preorderRank r i : ℝ)
    have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
    set N : ℝ := (Fintype.card V : ℝ)
    set μ : ℝ := (∑ k, s k) / N
    let δ : V → ℝ := fun i ↦ s i - μ
    have hδ_sum : ∑ i, δ i = 0 := by
      calc ∑ i, δ i = ∑ i, (s i - μ) := rfl
        _ = (∑ i, s i) - N * μ := by
          simp [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, N]
        _ = 0 := by
          dsimp only [μ]
          rw [mul_div_cancel₀ _ hN_pos.ne', sub_self]
    set B : ℝ := 1 + ∑ i, |δ i|
    have hB_pos : 0 < B := by
      have : 0 ≤ ∑ i, |δ i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
      linarith
    have hδ_abs_le : ∀ i, |δ i| ≤ B := fun i ↦ by
      have hi : |δ i| ≤ ∑ k, |δ k| :=
        Finset.single_le_sum (f := fun k ↦ |δ k|)
          (fun k _ ↦ abs_nonneg _) (Finset.mem_univ i)
      linarith
    let g : V → ℝ := fun j ↦ N⁻¹ * (1 - α * ∑ i, P i j)
    have hg_pos : ∀ j, 0 < g j := fun j ↦
      mul_pos (inv_pos.mpr hN_pos) (sub_pos.mpr (hcol j))
    set gmin : ℝ := Finset.univ.inf' Finset.univ_nonempty g
    have hgmin_pos : 0 < gmin :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hg_pos j
    have h1N_pos : 0 < 1 + N := by linarith
    set ε : ℝ := min (N⁻¹ / (2 * B)) (gmin / (2 * B * (1 + N)))
    have hε_pos : 0 < ε :=
      lt_min (div_pos (inv_pos.mpr hN_pos) (by linarith))
        (div_pos hgmin_pos (mul_pos (by linarith) h1N_pos))
    let π : V → ℝ := fun i ↦ N⁻¹ + ε * δ i
    have hπ_pos : ∀ i, 0 < π i := by
      intro i
      have hεB : ε * B < N⁻¹ := by
        have h1 : ε ≤ N⁻¹ / (2 * B) := min_le_left _ _
        have h2 : ε * (2 * B) ≤ N⁻¹ := (le_div_iff₀ (by linarith)).mp h1
        have hNinv : 0 < N⁻¹ := inv_pos.mpr hN_pos
        nlinarith
      have hlow : -B ≤ δ i := neg_le_of_abs_le (hδ_abs_le i)
      dsimp only [π]
      nlinarith
    have hπ_sum : ∑ i, π i = 1 := by
      calc ∑ i, π i = ∑ i, (N⁻¹ + ε * δ i) := rfl
        _ = N * N⁻¹ + ε * ∑ i, δ i := by
          simp [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ← Finset.mul_sum, N]
        _ = 1 := by rw [hδ_sum, mul_zero, add_zero, mul_inv_cancel₀ hN_pos.ne']
    have hπ_cond : ∀ j, α * (π ᵥ* P) j < π j := by
      intro j
      have hcol_le : ∑ i, P i j ≤ N := by
        calc ∑ i, P i j ≤ ∑ _i : V, (1 : ℝ) :=
              Finset.sum_le_sum fun i _ ↦ Matrix.le_one_of_mem_rowStochastic hP
          _ = N := by simp [N]
      have hsum_δP : ∑ i, δ i * P i j ≤ B * ∑ i, P i j := by
        calc ∑ i, δ i * P i j ≤ ∑ i, B * P i j :=
              Finset.sum_le_sum fun i _ ↦
                mul_le_mul_of_nonneg_right (le_of_abs_le (hδ_abs_le i)) (hP.1 i j)
          _ = B * ∑ i, P i j := (Finset.mul_sum _ _ _).symm
      have hsum_δP_low : -(B * ∑ i, P i j) ≤ ∑ i, δ i * P i j := by
        have h1 : ∑ i, (-B) * P i j ≤ ∑ i, δ i * P i j :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (neg_le_of_abs_le (hδ_abs_le i)) (hP.1 i j)
        simpa [← Finset.mul_sum] using h1
      have hdiff : π j - α * (π ᵥ* P) j =
          g j + ε * (δ j - α * ∑ i, δ i * P i j) := by
        simp only [π, g, Matrix.vecMul, dotProduct, add_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum]
        have hmul : ∑ x, ε * δ x * P x j = ε * ∑ x, δ x * P x j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ by ring
        rw [hmul]
        ring
      have herr_low : -(B * (1 + N)) ≤ δ j - α * ∑ i, δ i * P i j := by
        have hδj : -B ≤ δ j := neg_le_of_abs_le (hδ_abs_le j)
        have hP_nonneg : 0 ≤ ∑ i, P i j := Finset.sum_nonneg fun i _ ↦ hP.1 i j
        nlinarith [hα.1, hα.2]
      have hε_err : ε * (B * (1 + N)) < gmin := by
        have h1 : ε ≤ gmin / (2 * B * (1 + N)) := min_le_right _ _
        have h2 : ε * (2 * B * (1 + N)) ≤ gmin :=
          (le_div_iff₀ (mul_pos (by linarith) h1N_pos)).mp h1
        nlinarith
      have hg_le : gmin ≤ g j := Finset.inf'_le _ (Finset.mem_univ j)
      nlinarith
    have hπ_mem : π ∈ stdSimplexInterior V := mem_stdSimplexInterior_iff.mpr ⟨hπ_pos, hπ_sum⟩
    obtain ⟨v, hv, hv_eq⟩ := (exists_posSimplex_pageRankVec_iff hP hα hπ_mem).mpr hπ_cond
    refine ⟨v, hv, ?_⟩
    rw [representsTotalPreorder_iff]
    intro i j
    rw [hv_eq]
    dsimp only [π, δ, s]
    rw [← preorderRank_le_iff hr₁ hr₂ i j]
    constructor
    · intro hij
      have hcast : (preorderRank r i : ℝ) ≤ (preorderRank r j : ℝ) := Nat.cast_le.mpr hij
      nlinarith
    · intro hle
      have hcast : (preorderRank r i : ℝ) ≤ (preorderRank r j : ℝ) := by nlinarith
      exact Nat.cast_le.mp hcast

/-- Total-preorder ranking control in the explicit Eq. (16) (`content_PRcontrol.tex:459`) maximum
column-sum form: every total preorder on `V` is realized by `pageRankVec P α v`
for some `v ∈ stdSimplexInterior V` if and only if `max_j ∑ i, P i j < α⁻¹`. -/
theorem preorder_rankingControl_iff_sup' [Nonempty V] {P : Matrix V V ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    (∀ r : V → V → Prop, IsPreorder V r → Std.Total r →
      ∃ v ∈ stdSimplexInterior V, RepresentsTotalPreorder r (pageRankVec P α v)) ↔
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ∑ i, P i j) < α⁻¹ :=
  (preorder_rankingControl_iff hP hα).trans (colSum_sup'_lt_inv_iff hα)

/-- Strict-order ranking control characterization: every strict linear
ranking `σ : V ≃ Fin (Fintype.card V)` is realized by `pageRankVec P α v` for some
`v ∈ stdSimplexInterior V` if and only if `α * ∑ i, P i j < 1` for every node `j`. -/
theorem strictOrder_rankingControl_iff [Nonempty V] {P : Matrix V V ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    (∀ σ : V ≃ Fin (Fintype.card V),
      ∃ v ∈ stdSimplexInterior V, RealizesStrictOrder σ (pageRankVec P α v)) ↔
      ∀ j : V, α * ∑ i, P i j < 1 := by
  constructor
  · intro hreach j₀
    by_contra! hj₀
    let σ : V ≃ Fin (Fintype.card V) :=
      (Fintype.equivFin V).trans (Equiv.swap (Fintype.equivFin V j₀) ⟨0, Fintype.card_pos⟩)
    have hσj₀ : σ j₀ = ⟨0, Fintype.card_pos⟩ := by simp [σ]
    obtain ⟨v, hv, hreal⟩ := hreach σ
    rw [mem_stdSimplexInterior_iff] at hv
    rw [realizesStrictOrder_iff] at hreal
    set π := pageRankVec P α v
    have hπ_mem :=
      pageRankVec_mem_stdSimplexInterior hP hα.1.le hα.2 (mem_stdSimplexInterior_iff.mpr hv)
    rw [mem_stdSimplexInterior_iff] at hπ_mem
    have hmin : ∀ i, π j₀ ≤ π i := by
      intro i
      by_cases hij : i = j₀
      · subst hij; exact le_rfl
      · have hlt : σ j₀ < σ i := by
          rw [Fin.lt_def, hσj₀]
          exact Nat.pos_of_ne_zero fun h0 ↦ hij (σ.injective (Fin.ext (by simp [hσj₀, h0])))
        exact ((hreal j₀ i).mp hlt).le
    have hsub := congrFun (pageRankVec_vecMul_one_sub hP hα.1.le hα.2 v) j₀
    simp only [Matrix.vecMul, dotProduct, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply] at hsub
    have hsum_ge : π j₀ * (α * ∑ i, P i j₀) ≤ α * ∑ i, π i * P i j₀ := by
      calc π j₀ * (α * ∑ i, P i j₀)
          = α * (π j₀ * ∑ i, P i j₀) := by ring
        _ = α * ∑ i, π j₀ * P i j₀ := by rw [Finset.mul_sum]
        _ ≤ α * ∑ i, π i * P i j₀ :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hmin i) (hP.1 i j₀))
              hα.1.le
    have hprod_ge : π j₀ ≤ π j₀ * (α * ∑ i, P i j₀) :=
      le_mul_of_one_le_right (hπ_mem.1 j₀).le hj₀
    have hvj₀ : 0 < (1 - α) * v j₀ := mul_pos (sub_pos.mpr hα.2) (hv.1 j₀)
    have hsub' : π j₀ - α * ∑ i, π i * P i j₀ = (1 - α) * v j₀ := by
      have hmul : ∑ x, π x * (α * P x j₀) = α * ∑ i, π i * P i j₀ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      dsimp only [π] at hmul ⊢
      linarith
    linarith
  · intro hcol σ
    let r : V → V → Prop := fun i j ↦ σ i ≤ σ j
    have hr₁ : IsPreorder V r :=
      { refl := fun _ ↦ le_rfl
        trans := fun _ _ _ ↦ le_trans }
    have hr₂ : Std.Total r :=
      { total := fun a b ↦ le_total (σ a) (σ b) }
    obtain ⟨v, hv, hreal⟩ := (preorder_rankingControl_iff hP hα).mpr hcol r hr₁ hr₂
    exact ⟨v, hv, realizesStrictOrder_iff_representsTotalPreorder.mpr hreal⟩

/-- Strict-order ranking control in the explicit Eq. (16) (`content_PRcontrol.tex:459`) maximum
column-sum form: every strict linear ranking `σ : V ≃ Fin (Fintype.card V)` is
realized by `pageRankVec P α v` for some `v ∈ stdSimplexInterior V` if and only if
`max_j ∑ i, P i j < α⁻¹`. -/
theorem strictOrder_rankingControl_iff_sup' [Nonempty V] {P : Matrix V V ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    (∀ σ : V ≃ Fin (Fintype.card V),
      ∃ v ∈ stdSimplexInterior V, RealizesStrictOrder σ (pageRankVec P α v)) ↔
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ∑ i, P i j) < α⁻¹ :=
  (strictOrder_rankingControl_iff hP hα).trans (colSum_sup'_lt_inv_iff hα)

end RankingControl

end

end Papers.arxiv_2503_19927
