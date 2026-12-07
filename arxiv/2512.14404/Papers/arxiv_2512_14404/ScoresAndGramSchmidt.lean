module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hangjun Cho, Fabio V. G. Amaral, Andrei A.
   Klishin, Cassio M. Oishi, Steven L. Brunton, "From STLS to Projection-based Dictionary
   Selection in Sparse Regression for System Identification", arXiv:2512.14404 (v1),
   https://arxiv.org/abs/2512.14404. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_14404.Projections
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Coefficient-Score Identities, Score Bounds, and Gram–Schmidt Decomposition

Formalizes Lemma 1, Remark 1 (Eq. (2.2)), Lemma 3, non-strict monotonicity (Eq. (3.3)), and
the Gram–Schmidt orthogonal telescoping decomposition (Eqs. (3.1)–(3.2)) from Sections 2–3 of
`arXiv:2512.14404v1`.

## Main declarations

* `norm_sub_dictProj_erase_pos`, `dictProj_sub_erase_eq`, `abs_constrainedPinvCoeffs_eq`,
  `abs_pinv_mulVec_eq`, `stls_first_drop_iff`, `stls_first_drop_of_mem_colSubspace_erase`:
  Lemma 1 and Remark 1 (Eq. (2.2)).
* `dictScore_nonneg`, `dictScore_le_one`, `dictScore_mono`, `itemScore_le_dictScore_of_mem`,
  `dictScore_sq_add_step`:
  Lemma 3, repaired non-strict monotonicity (Eq. (3.3)), and stepwise score update identity.
* `norm_sq_projDiff_eq_sum_telescoping`, `norm_sq_projDiff_eq_sum_gramSchmidt`,
  `dictScore_sq_eq_sum_stepwise_itemScore`:
  Gram–Schmidt orthogonal decomposition (Eqs. (3.1)–(3.2)).

## Source correspondence

* Section 2.2 (Lemma 1, Remark 1, Eq. (2.2), lines 329–346; proof lines 1208–1240):
  `abs_pinv_mulVec_eq`, `stls_first_drop_iff`, `stls_first_drop_of_mem_colSubspace_erase`.
* Section 3.1 (Lemma 3, lines 464–470; proof lines 1242–1255): `dictScore_nonneg`,
  `dictScore_le_one`.
* Section 3.1 (Eqs. (3.1)–(3.3), lines 472–491):
  `norm_sq_projDiff_eq_sum_gramSchmidt`, `dictScore_sq_eq_sum_stepwise_itemScore`,
  `itemScore_le_dictScore_of_mem`.
-/

public section

noncomputable section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2512_14404

section LemmaOneAndTwo

section ErasePos

variable {m n : Type*} [Fintype m] [DecidableEq n]

/-- If `D_S` has full column rank and `i ∈ S`, then `colVec D i` does not belong to
`colSubspace (subDict D (S \ {i}))`, so the orthogonal residual norm is strictly positive. -/
theorem norm_sub_dictProj_erase_pos {D : Matrix m n ℝ} {S : Finset n}
    (hS : FullColumnRank (subDict D S)) {i : n} (hi : i ∈ S) :
    0 < ‖colVec D i - dictProj D (S \ {i}) (colVec D i)‖ := by
  rw [norm_pos_iff, sub_ne_zero, ne_comm, ne_eq, dictProj_def,
    Submodule.starProjection_eq_self_iff, colSubspace_subDict_eq_span]
  intro hmem
  rw [fullColumnRank_iff_linearIndependent] at hS
  have hnot : colVec D i ∉ Submodule.span ℝ (colVec D '' ((S \ {i} : Finset n) : Set n)) := by
    have hcomp : colVec (subDict D S) = colVec D ∘ (Subtype.val : S → n) := by
      ext j r
      simp
    rw [hcomp] at hS
    have hli := hS.notMem_span_image (s := ({⟨i, hi⟩}ᶜ : Set S)) (x := ⟨i, hi⟩) (by simp)
    have himg : colVec D '' ((S \ {i} : Finset n) : Set n) =
        (colVec D ∘ (Subtype.val : S → n)) '' ({⟨i, hi⟩}ᶜ : Set S) := by
      ext v
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_singleton,
        Set.mem_compl_iff, Set.mem_singleton_iff, Function.comp_apply, Subtype.exists]
      constructor
      · rintro ⟨j, ⟨hjS, hji⟩, rfl⟩
        exact ⟨j, hjS, fun heq ↦ hji (congr_arg Subtype.val heq), rfl⟩
      · rintro ⟨j, hjS, hji, rfl⟩
        exact ⟨j, ⟨hjS, fun heq ↦ hji (Subtype.ext heq)⟩, rfl⟩
    rw [himg]
    exact hli
  exact hnot hmem

/-- Core column-deletion identity: for any active subset `S`, `i ∈ S`, and constrained minimum-norm
least-squares vector `ξ = constrainedPinvCoeffs D S y`,
`(dictProj D S - dictProj D (S \ {i})) y = ξ i • (colVec D i - dictProj D (S \ {i}) (colVec D i))`.
-/
theorem dictProj_sub_erase_eq {D : Matrix m n ℝ} {S : Finset n}
    {i : n} (hi : i ∈ S) (y : EuclideanSpace ℝ m) :
    (dictProj D S - dictProj D (S \ {i})) y =
      constrainedPinvCoeffs D S y i •
        (colVec D i - dictProj D (S \ {i}) (colVec D i)) := by
  let ξ := constrainedPinvCoeffs D S y
  have hdecomp : dictProj D S y =
      ξ i • colVec D i + ∑ j ∈ S \ {i}, ξ j • colVec D j := by
    have hsum : dictProj D S y = ∑ j ∈ S, ξ j • colVec D j := by
      rw [dictProj_def, Matrix.starProjection_colSubspace_eq (subDict D S) y.ofLp,
        Matrix.orthColProjMatrix_def, ← Matrix.mulVec_mulVec]
      ext r
      rw [PiLp.toLp_apply, Matrix.mulVec, dotProduct]
      have hcoe' : ∑ j : S, subDict D S r j * (Matrix.pinv (subDict D S) *ᵥ y.ofLp) j =
          ∑ j : S, subDict D S r j * ξ j.1 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show ξ j.1 = (Matrix.pinv (subDict D S) *ᵥ y.ofLp) j from
          constrainedPinvCoeffs_of_mem D y j.2]
      have hvec : (∑ j ∈ S, ξ j • colVec D j).ofLp r = ∑ j ∈ S, ξ j * D r j := by
        have hmap := map_sum (WithLp.linearEquiv 2 ℝ (m → ℝ)) (fun j ↦ ξ j • colVec D j) S
        calc (∑ j ∈ S, ξ j • colVec D j).ofLp r
            = (WithLp.linearEquiv 2 ℝ (m → ℝ)) (∑ j ∈ S, ξ j • colVec D j) r := rfl
          _ = (∑ j ∈ S, (WithLp.linearEquiv 2 ℝ (m → ℝ)) (ξ j • colVec D j)) r :=
            congr_fun hmap r
          _ = ∑ j ∈ S, ξ j * D r j := by
            simp [WithLp.linearEquiv, smul_eq_mul, colVec_apply]
      rw [hcoe', hvec]
      simp only [subDict_apply]
      rw [Finset.sum_coe_sort S (fun j ↦ D r j * ξ j)]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hsum, ← Finset.add_sum_erase S (fun j ↦ ξ j • colVec D j) hi,
      Finset.sdiff_singleton_eq_erase]
  have hmem_erase :
      ∑ j ∈ S \ {i}, ξ j • colVec D j ∈ Matrix.colSubspace (subDict D (S \ {i})) := by
    rw [colSubspace_subDict_eq_span]
    exact Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
  have hP_erase : dictProj D (S \ {i}) (dictProj D S y) = dictProj D (S \ {i}) y := by
    have hle : Matrix.colSubspace (subDict D (S \ {i})) ≤ Matrix.colSubspace (subDict D S) :=
      colSubspace_subDict_mono Finset.sdiff_subset
    have hc := Submodule.starProjection_comp_starProjection_of_le hle
    simpa [dictProj_def] using
      congr_arg (fun T : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m ↦ T y) hc
  rw [sub_apply, ← hP_erase]
  conv_lhs => rw [hdecomp]
  rw [map_add, map_smul]
  have hfix : dictProj D (S \ {i}) (∑ j ∈ S \ {i}, ξ j • colVec D j) =
      ∑ j ∈ S \ {i}, ξ j • colVec D j := by
    rw [dictProj_def, Submodule.starProjection_eq_self_iff]
    exact hmem_erase
  rw [hfix, smul_sub]
  abel

/-- Constrained coefficient magnitude formula on an active subset `S` with
`FullColumnRank (subDict D S)` and `i ∈ S`:
`|(D_S† y)_i| = ‖(P_{D_S} - P_{D_{S\{i}}}) y‖₂ / ‖d_i - P_{D_{S\{i}}} d_i‖₂`. -/
theorem abs_constrainedPinvCoeffs_eq {D : Matrix m n ℝ} {S : Finset n}
    (hS : FullColumnRank (subDict D S)) {i : n} (hi : i ∈ S) (y : EuclideanSpace ℝ m) :
    |constrainedPinvCoeffs D S y i| =
      ‖(dictProj D S - dictProj D (S \ {i})) y‖ /
        ‖colVec D i - dictProj D (S \ {i}) (colVec D i)‖ := by
  have hpos := norm_sub_dictProj_erase_pos hS hi
  have hid := congr_arg norm (dictProj_sub_erase_eq (D := D) hi y)
  rw [norm_smul, Real.norm_eq_abs] at hid
  exact (eq_div_iff hpos.ne').mpr hid.symm

end ErasePos

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Under `FullColumnRank D`, for every `i : n`,
`|[D† y]_i| = ‖(P_D - P_{D_{[n]\{i}}}) y‖₂ / ‖d_i - P_{D_{[n]\{i}}} d_i‖₂`. -/
theorem abs_pinv_mulVec_eq {D : Matrix m n ℝ} (hD : FullColumnRank D) (i : n)
    (y : EuclideanSpace ℝ m) :
    |(Matrix.pinv D *ᵥ y.ofLp) i| =
      ‖(fullProj D - dictProj D (Finset.univ \ {i})) y‖ /
        ‖colVec D i - dictProj D (Finset.univ \ {i}) (colVec D i)‖ := by
  have huniv := abs_constrainedPinvCoeffs_eq (hD.subDict_fullColumnRank Finset.univ)
    (Finset.mem_univ i) y
  rw [dictProj_univ] at huniv
  have hsol : IsConstrainedLsSol D y Finset.univ (Matrix.pinv D *ᵥ y.ofLp) := by
    rw [isConstrainedLsSol_iff_dictProj]
    refine ⟨Finset.subset_univ _, ?_⟩
    have hstar := Matrix.starProjection_colSubspace_eq D y.ofLp
    have hy : WithLp.toLp 2 y.ofLp = y := rfl
    rw [hy, Matrix.orthColProjMatrix_mulVec_eq, Matrix.pinvLsCoeffs_def] at hstar
    rw [dictProj_univ, fullProj_def, hstar, toEuclideanLin_toLp]
  have heq := hsol.eq_constrainedPinvCoeffs (hD.subDict_fullColumnRank Finset.univ)
  rw [← heq] at huniv
  exact huniv

/-- Under `FullColumnRank D`, index `i` is deleted in the first STLS step at threshold `lam` iff
`‖(P_D - P_{D_{[n]\{i}}}) y‖₂ < lam * ‖d_i - P_{D_{[n]\{i}}} d_i‖₂`. -/
theorem stls_first_drop_iff {D : Matrix m n ℝ} (hD : FullColumnRank D) (lam : ℝ) (i : n)
    (y : EuclideanSpace ℝ m) :
    i ∉ stlsNextSupport lam (stlsSeq D y lam 0) ↔
      ‖(fullProj D - dictProj D (Finset.univ \ {i})) y‖ <
        lam * ‖colVec D i - dictProj D (Finset.univ \ {i}) (colVec D i)‖ := by
  rw [mem_stlsNextSupport, not_le, stlsSeq_zero, abs_pinv_mulVec_eq hD i y]
  have hpos := norm_sub_dictProj_erase_pos (hD.subDict_fullColumnRank Finset.univ)
    (Finset.mem_univ i)
  exact div_lt_iff₀ hpos

/-- If `y` lies in the span of `D_{[n]\{i}}` and `D` has full column rank, then `(D† y)_i = 0`,
so `i` is eliminated in the first STLS iteration for every threshold `0 < lam`. -/
theorem stls_first_drop_of_mem_colSubspace_erase {D : Matrix m n ℝ} (hD : FullColumnRank D)
    {i : n} {y : EuclideanSpace ℝ m}
    (hy : y ∈ Matrix.colSubspace (subDict D (Finset.univ \ {i})))
    {lam : ℝ} (hlam : 0 < lam) :
    (Matrix.pinv D *ᵥ y.ofLp) i = 0 ∧ i ∉ stlsNextSupport lam (stlsSeq D y lam 0) := by
  have hyFull : y ∈ Matrix.colSubspace D := colSubspace_subDict_le D _ hy
  have hdiff : (fullProj D - dictProj D (Finset.univ \ {i})) y = 0 := by
    rw [sub_apply, fullProj_def, dictProj_def,
      Submodule.starProjection_eq_self_iff.mpr hyFull,
      Submodule.starProjection_eq_self_iff.mpr hy, sub_self]
  have hzero : (Matrix.pinv D *ᵥ y.ofLp) i = 0 := by
    have habs := abs_pinv_mulVec_eq hD i y
    rw [hdiff, norm_zero, zero_div] at habs
    exact abs_eq_zero.mp habs
  refine ⟨hzero, ?_⟩
  rw [mem_stlsNextSupport, stlsSeq_zero, hzero, abs_zero]
  exact not_le.mpr hlam

/-- Nonnegativity of the projected dictionary score `dictScore D S y`. -/
theorem dictScore_nonneg (D : Matrix m n ℝ) (S : Finset n) (y : EuclideanSpace ℝ m) :
    0 ≤ dictScore D S y := by
  rw [dictScore_def]
  exact div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Upper bound `dictScore D S y ≤ 1` for every dictionary `D`, subset `S`, and target `y`. -/
theorem dictScore_le_one (D : Matrix m n ℝ) (S : Finset n) (y : EuclideanSpace ℝ m) :
    dictScore D S y ≤ 1 := by
  rw [dictScore_def]
  by_cases hy : y = 0
  · simp [hy]
  · have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    rw [div_le_one hypos]
    have hsplit := norm_sq_fullProj_eq_add_norm_sq_diff D (Finset.univ \ S) y
    have hle_full : ‖fullProj D y‖ ≤ ‖y‖ := by
      rw [fullProj_def]
      exact (Matrix.colSubspace D).norm_starProjection_apply_le y
    have hsq : ‖(fullProj D - dictProj D (Finset.univ \ S)) y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      have h1 : ‖(fullProj D - dictProj D (Finset.univ \ S)) y‖ ^ 2 ≤ ‖fullProj D y‖ ^ 2 := by
        linarith [sq_nonneg ‖dictProj D (Finset.univ \ S) y‖]
      have h2 : ‖fullProj D y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
        nlinarith [norm_nonneg (fullProj D y), norm_nonneg y]
      linarith
    nlinarith [norm_nonneg ((fullProj D - dictProj D (Finset.univ \ S)) y), norm_nonneg y]

/-- Monotonicity of `dictScore` under subset inclusion of removed items (`S₁ ⊆ S₂`). -/
theorem dictScore_mono {D : Matrix m n ℝ} {S₁ S₂ : Finset n} (hS : S₁ ⊆ S₂)
    (y : EuclideanSpace ℝ m) :
    dictScore D S₁ y ≤ dictScore D S₂ y := by
  rw [dictScore_def, dictScore_def]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg y)
  have hcomp : Finset.univ \ S₂ ⊆ Finset.univ \ S₁ :=
    Finset.sdiff_subset_sdiff Finset.Subset.rfl hS
  have h1 := norm_sq_fullProj_eq_add_norm_sq_diff D (Finset.univ \ S₁) y
  have h2 := norm_sq_fullProj_eq_add_norm_sq_diff D (Finset.univ \ S₂) y
  have h3 := norm_sq_dictProj_eq_add_norm_sq_diff (D := D) hcomp y
  have hsq : ‖(fullProj D - dictProj D (Finset.univ \ S₁)) y‖ ^ 2 ≤
      ‖(fullProj D - dictProj D (Finset.univ \ S₂)) y‖ ^ 2 := by
    linarith [sq_nonneg ‖(dictProj D (Finset.univ \ S₁) - dictProj D (Finset.univ \ S₂)) y‖]
  nlinarith [norm_nonneg ((fullProj D - dictProj D (Finset.univ \ S₁)) y),
    norm_nonneg ((fullProj D - dictProj D (Finset.univ \ S₂)) y)]

/-- Non-strict single-item vs sub-dictionary score bound: for every `i ∈ S`,
`itemScore D i y ≤ dictScore D S y`. -/
theorem itemScore_le_dictScore_of_mem {D : Matrix m n ℝ} {S : Finset n} {i : n} (hi : i ∈ S)
    (y : EuclideanSpace ℝ m) :
    itemScore D i y ≤ dictScore D S y := by
  rw [itemScore_def]
  exact dictScore_mono (Finset.singleton_subset_iff.mpr hi) y

/-- One-step squared-score Pythagorean update for `dictScore` when adding `i` to the removed
set `R`. -/
theorem dictScore_sq_add_step {D : Matrix m n ℝ} (R : Finset n) (i : n)
    (y : EuclideanSpace ℝ m) :
    dictScore D (R ∪ {i}) y ^ 2 = dictScore D R y ^ 2 +
      ‖(dictProj D (Finset.univ \ R) - dictProj D (Finset.univ \ (R ∪ {i}))) y‖ ^ 2 / ‖y‖ ^ 2 := by
  have hsub : Finset.univ \ (R ∪ {i}) ⊆ Finset.univ \ R :=
    Finset.sdiff_subset_sdiff Finset.Subset.rfl Finset.subset_union_left
  have h1 := norm_sq_fullProj_eq_add_norm_sq_diff D (Finset.univ \ R) y
  have h2 := norm_sq_fullProj_eq_add_norm_sq_diff D (Finset.univ \ (R ∪ {i})) y
  have h3 := norm_sq_dictProj_eq_add_norm_sq_diff (D := D) hsub y
  rw [dictScore_def, dictScore_def, div_pow, div_pow, ← add_div]
  congr 1
  linarith

end LemmaOneAndTwo

section GramSchmidtDecomposition

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

private theorem norm_sq_sum_orthonormal {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {h : ι → E} (horth : Orthonormal ℝ h) (s : Finset ι)
    (a : ι → ℝ) :
    ‖∑ r ∈ s, a r • h r‖ ^ 2 = ∑ r ∈ s, a r ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [real_inner_smul_left, inner_sum]
  rw [Finset.sum_eq_single r]
  · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, horth.1 r]
    ring
  · intro j _ hj
    rw [real_inner_smul_right, horth.inner_eq_zero hj.symm, mul_zero]
  · intro hnot
    exact False.elim (hnot hr)

/-- Telescoping squared-norm identity along any prefix chain of removed indices. -/
theorem norm_sq_projDiff_eq_sum_telescoping (D : Matrix m n ℝ)
    (σ : Fin (Fintype.card n) ≃ n) (ℓ : ℕ)
    (y : EuclideanSpace ℝ m) :
    let rem : ℕ → Finset n := fun k ↦
      Finset.univ.filter fun j : n ↦ (σ.symm j).1 < k
    ‖(fullProj D - dictProj D (Finset.univ \ rem ℓ)) y‖ ^ 2 =
      ∑ j : Fin ℓ,
        ‖(dictProj D (Finset.univ \ rem j.1) -
          dictProj D (Finset.univ \ rem (j.1 + 1))) y‖ ^ 2 := by
  intro rem
  induction ℓ with
  | zero =>
    have hrem0 : Finset.univ \ rem 0 = Finset.univ := by
      ext x
      simp [rem]
    rw [hrem0, dictProj_univ, sub_self, zero_apply, norm_zero]
    simp
  | succ k ih =>
    have hsub : Finset.univ \ rem (k + 1) ⊆ Finset.univ \ rem k := by
      refine Finset.sdiff_subset_sdiff Finset.Subset.rfl ?_
      intro x hx
      simp only [rem, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      omega
    have hpyth1 := norm_sq_fullProj_eq_add_norm_sq_diff D (Finset.univ \ rem k) y
    have hpyth2 := norm_sq_fullProj_eq_add_norm_sq_diff D (Finset.univ \ rem (k + 1)) y
    have hpyth3 := norm_sq_dictProj_eq_add_norm_sq_diff (D := D) hsub y
    have hstep : ‖(fullProj D - dictProj D (Finset.univ \ rem (k + 1))) y‖ ^ 2 =
        ‖(fullProj D - dictProj D (Finset.univ \ rem k)) y‖ ^ 2 +
          ‖(dictProj D (Finset.univ \ rem k) - dictProj D (Finset.univ \ rem (k + 1))) y‖ ^ 2 := by
      linarith
    rw [hstep, ih, Fin.sum_univ_castSucc]
    simp

/-- Gram–Schmidt orthonormalization identity: letting `h_1, ..., h_n` be the normalized
Gram–Schmidt basis of `d_{σ(n)}, ..., d_{σ(1)}`, the squared residual projection norm onto the
complement of the first `ℓ` removed items equals `∑ r ≥ n - ℓ, ⟪h_r, y⟫²`. -/
theorem norm_sq_projDiff_eq_sum_gramSchmidt {D : Matrix m n ℝ} (hD : FullColumnRank D)
    (σ : Fin (Fintype.card n) ≃ n) {ℓ : ℕ} (hℓ : ℓ ≤ Fintype.card n)
    (y : EuclideanSpace ℝ m) :
    let N := Fintype.card n
    let rem : Finset n := Finset.univ.filter fun j : n ↦ (σ.symm j).1 < ℓ
    let dRev : Fin N → EuclideanSpace ℝ m := fun r ↦ colVec D (σ ⟨N - 1 - r.1, by omega⟩)
    let h := InnerProductSpace.gramSchmidtNormed ℝ dRev
    ‖(fullProj D - dictProj D (Finset.univ \ rem)) y‖ ^ 2 =
      ∑ r ∈ Finset.univ.filter (fun r : Fin N ↦ N - ℓ ≤ r.1), ⟪h r, y⟫_ℝ ^ 2 := by
  intro N rem dRev h
  have hli_rev : LinearIndependent ℝ dRev := by
    rw [fullColumnRank_iff_linearIndependent] at hD
    let perm : Fin N ≃ n :=
      Equiv.trans ⟨fun r : Fin N ↦ ⟨N - 1 - r.1, by omega⟩,
        fun r : Fin N ↦ ⟨N - 1 - r.1, by omega⟩,
        fun r ↦ by ext; dsimp; omega, fun r ↦ by ext; dsimp; omega⟩ σ
    exact hD.comp perm perm.injective
  have horth : Orthonormal ℝ h := InnerProductSpace.gramSchmidtNormed_orthonormal hli_rev
  have hspan_full : Matrix.colSubspace D = Submodule.span ℝ (Set.range h) := by
    rw [← colSubspace_subDict_univ D, colSubspace_subDict_eq_span, Finset.coe_univ, Set.image_univ,
      InnerProductSpace.span_gramSchmidtNormed_range, InnerProductSpace.span_gramSchmidt ℝ dRev]
    congr 1
    ext v
    simp only [Set.mem_range]
    constructor
    · rintro ⟨j, rfl⟩
      refine ⟨⟨N - 1 - (σ.symm j).1, by omega⟩, ?_⟩
      simp only [dRev]
      have hidx : N - 1 - (N - 1 - (σ.symm j).1) = (σ.symm j).1 := by
        have := (σ.symm j).2
        omega
      congr 1
      apply σ.symm.injective
      ext
      simp [hidx]
    · rintro ⟨r, rfl⟩
      exact ⟨_, rfl⟩
  have hspan_keep : Matrix.colSubspace (subDict D (Finset.univ \ rem)) =
      Submodule.span ℝ (h '' {r : Fin N | r.1 < N - ℓ}) := by
    by_cases h0 : N - ℓ = 0
    · have hemp_rem : Finset.univ \ rem = ∅ := by
        ext j
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, rem, Finset.mem_filter,
          Finset.notMem_empty, iff_false, not_not]
        have := (σ.symm j).2
        omega
      have hemp_set : {r : Fin N | r.1 < N - ℓ} = ∅ := by
        ext r
        simp [h0]
      rw [hemp_rem, hemp_set, colSubspace_subDict_empty, Set.image_empty, Submodule.span_empty]
    · rw [colSubspace_subDict_eq_span]
      have himg : (colVec D '' ((Finset.univ \ rem : Finset n) : Set n)) =
          dRev '' {r : Fin N | r.1 < N - ℓ} := by
        ext v
        simp only [Set.mem_image, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Set.mem_ofPred_eq, rem, Finset.mem_filter, not_lt]
        constructor
        · rintro ⟨j, hj, rfl⟩
          refine ⟨⟨N - 1 - (σ.symm j).1, by omega⟩, by dsimp; omega, ?_⟩
          simp only [dRev]
          have hidx : N - 1 - (N - 1 - (σ.symm j).1) = (σ.symm j).1 := by
            have := (σ.symm j).2
            omega
          congr 1
          apply σ.symm.injective
          ext
          simp [hidx]
        · rintro ⟨r, hr, rfl⟩
          refine ⟨σ ⟨N - 1 - r.1, by omega⟩, ?_, rfl⟩
          rw [σ.symm_apply_apply]
          dsimp
          omega
      have hmax : ∃ k : Fin N, k.1 + 1 = N - ℓ := ⟨⟨N - ℓ - 1, by omega⟩, by dsimp; omega⟩
      rcases hmax with ⟨k, hk⟩
      have hset : {r : Fin N | r.1 < N - ℓ} = Set.Iic k := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_Iic, Fin.le_def]
        omega
      rw [himg, hset, InnerProductSpace.span_gramSchmidtNormed,
        InnerProductSpace.span_gramSchmidt_Iic ℝ dRev k]
  have hfull_eq : fullProj D y = ∑ r : Fin N, ⟪h r, y⟫_ℝ • h r := by
    rw [fullProj_def]
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact Submodule.sum_mem _ fun r _ ↦
        Submodule.smul_mem _ _ (hspan_full ▸ Submodule.subset_span ⟨r, rfl⟩)
    · intro w hw
      rw [hspan_full] at hw
      refine Submodule.span_induction (p := fun w _ ↦ ⟪y - ∑ i : Fin N, ⟪h i, y⟫_ℝ • h i, w⟫_ℝ = 0)
        ?_ (inner_zero_right _)
        (fun _ _ _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
        (fun a _ _ ha ↦ by rw [real_inner_smul_right, ha, mul_zero]) hw
      rintro _ ⟨r, rfl⟩
      rw [inner_sub_left, sum_inner, Finset.sum_eq_single r]
      · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, horth.1 r, one_pow, mul_one,
          real_inner_comm, sub_self]
      · intro j _ hj
        rw [real_inner_smul_left, horth.inner_eq_zero hj, mul_zero]
      · intro hr
        exact False.elim (hr (Finset.mem_univ r))
  have hkeep_eq : dictProj D (Finset.univ \ rem) y =
      ∑ r ∈ Finset.univ.filter (fun r : Fin N ↦ r.1 < N - ℓ), ⟪h r, y⟫_ℝ • h r := by
    rw [dictProj_def]
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · rw [hspan_keep]
      exact Submodule.sum_mem _ fun r hr ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, by simpa using hr, rfl⟩)
    · intro w hw
      rw [hspan_keep] at hw
      refine Submodule.span_induction
        (p := fun w _ ↦
          ⟪y - ∑ i ∈ Finset.univ.filter (fun r : Fin N ↦ r.1 < N - ℓ),
            ⟪h i, y⟫_ℝ • h i, w⟫_ℝ = 0)
        ?_ (inner_zero_right _)
        (fun _ _ _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
        (fun a _ _ ha ↦ by rw [real_inner_smul_right, ha, mul_zero]) hw
      rintro _ ⟨r, hr, rfl⟩
      have hr' : r ∈ Finset.univ.filter (fun x : Fin N ↦ x.1 < N - ℓ) := by simpa using hr
      rw [inner_sub_left, sum_inner, Finset.sum_eq_single r]
      · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, horth.1 r, one_pow, mul_one,
          real_inner_comm, sub_self]
      · intro j _ hj
        rw [real_inner_smul_left, horth.inner_eq_zero hj, mul_zero]
      · intro hnot
        exact False.elim (hnot hr')
  rw [sub_apply, hfull_eq, hkeep_eq]
  have hdiff_sum : (∑ r : Fin N, ⟪h r, y⟫_ℝ • h r) -
      ∑ r ∈ Finset.univ.filter (fun r : Fin N ↦ r.1 < N - ℓ), ⟪h r, y⟫_ℝ • h r =
      ∑ r ∈ Finset.univ.filter (fun r : Fin N ↦ N - ℓ ≤ r.1), ⟪h r, y⟫_ℝ • h r := by
    have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun r : Fin N ↦ r.1 < N - ℓ) (fun r : Fin N ↦ ⟪h r, y⟫_ℝ • h r)).symm
    have hcompl : Finset.univ.filter (fun r : Fin N ↦ ¬ r.1 < N - ℓ) =
        Finset.univ.filter (fun r : Fin N ↦ N - ℓ ≤ r.1) := by
      ext x; simp [not_lt]
    rw [hcompl] at hpart
    rw [hpart]
    abel
  rw [hdiff_sum, norm_sq_sum_orthonormal horth]

/-- Sequential single-item score decomposition:
`Score(D_S; D, y)² = ∑_{j=0}^{ℓ-1} Score(d_{σ(j)}; D_{[n]\{σ(0),...,σ(j-1)}}, y)²`. -/
theorem dictScore_sq_eq_sum_stepwise_itemScore (D : Matrix m n ℝ)
    (σ : Fin (Fintype.card n) ≃ n) {ℓ : ℕ} (hℓ : ℓ ≤ Fintype.card n)
    (y : EuclideanSpace ℝ m) :
    let rem : ℕ → Finset n := fun k ↦ Finset.univ.filter fun j : n ↦ (σ.symm j).1 < k
    dictScore D (rem ℓ) y ^ 2 =
      ∑ j : Fin ℓ,
        itemScore (subDict D (Finset.univ \ rem j.1))
          ⟨σ ⟨j.1, lt_of_lt_of_le j.2 hℓ⟩, by
            simp [rem, σ.symm_apply_apply]⟩ y ^ 2 := by
  intro rem
  have htel := norm_sq_projDiff_eq_sum_telescoping D σ ℓ y
  by_cases hy : y = 0
  · simp [dictScore_def, itemScore_def, hy]
  · rw [dictScore_def, div_pow, htel, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [itemScore_def, dictScore_def, div_pow]
    congr 1
    let S := Finset.univ \ rem j.1
    let idx : S := ⟨σ ⟨j.1, lt_of_lt_of_le j.2 hℓ⟩, by
      simp [S, rem, σ.symm_apply_apply]⟩
    have hcol : ∀ (x : n) (hx : x ∈ S), colVec (subDict D S) ⟨x, hx⟩ = colVec D x := by
      intro x hx
      ext r
      simp
    have hfullS : fullProj (subDict D S) = dictProj D S := by
      rw [fullProj_def, dictProj_def]
    have heraseS : dictProj (subDict D S) (Finset.univ \ {idx}) =
        dictProj D (Finset.univ \ rem (j.1 + 1)) := by
      rw [dictProj_def, dictProj_def]
      congr 1
      rw [colSubspace_subDict_eq_span, colSubspace_subDict_eq_span]
      congr 1
      ext v
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_singleton, Subtype.exists]
      constructor
      · rintro ⟨x, hxS, hne, rfl⟩
        refine ⟨x, ?_, (hcol x hxS).symm⟩
        simp only [rem, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hxS ⊢
        have hxS' : j.1 ≤ (σ.symm x).1 := by
          simpa [S, rem] using hxS
        have hne' : x ≠ σ ⟨j.1, lt_of_lt_of_le j.2 hℓ⟩ := fun h ↦
          hne (Subtype.ext h)
        have hne'' : (σ.symm x).1 ≠ j.1 := fun h ↦ hne' (by
          apply σ.symm.injective
          ext
          simpa using h)
        omega
      · rintro ⟨x, hx, rfl⟩
        simp only [rem, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
        have hxS : x ∈ S := by
          simp only [S, Finset.mem_sdiff, Finset.mem_univ, true_and, rem, Finset.mem_filter,
            not_lt]
          omega
        refine ⟨x, hxS, ?_, hcol x hxS⟩
        intro heq
        have hx' := congr_arg Subtype.val heq
        dsimp [idx] at hx'
        have hlt := congr_arg (fun z : n ↦ (σ.symm z).1) hx'
        simp at hlt
        omega
    rw [hfullS, heraseS]

end GramSchmidtDecomposition

end Papers.arxiv_2512_14404
