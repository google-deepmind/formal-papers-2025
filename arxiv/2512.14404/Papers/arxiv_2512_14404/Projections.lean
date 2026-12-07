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

public import Papers.arxiv_2512_14404.Defs

/-!
# Orthogonal Projection Calculus and Constrained Least Squares

Formalizes the projection-difference characterization, comparison-error identity, extra-sum-of-
squares formulas, and Foucart–Rauhut Lemma 3.4 characterization of support-constrained least
squares from Section 2.2, Section 3.1, and Appendix C of `arXiv:2512.14404v1`.

## Main declarations

* `starProjection_sub_eq_inf_orthogonal`, `starProjection_sub_isIdempotentElem_iff`:
  characterization of when `P_U - P_V` is an orthogonal projection (`V ≤ U`), repairing the
  inclusion order in the citation of Szedmák (2024) Theorem 8.
* `norm_sq_sub_dictProj_eq`, `ssRegTotal_eq_inner`, `ssRegDiff_eq_norm_sq`:
  comparison-error identity (Eq. (2.3)) and extra-sum-of-squares formulas.
* `toEuclideanLin_subDict_eq`, `isConstrainedLsSol_iff_dictProj`, `IsConstrainedLsSol.normal_eq`,
  `isConstrainedLsSol_constrainedPinvCoeffs`, `IsConstrainedLsSol.eq_constrainedPinvCoeffs`:
  Foucart–Rauhut Lemma 3.4 characterization of support-constrained least squares.

## Source correspondence

* Appendix C (Szedmák (2024) Theorem 8, lines 1202–1204):
  `starProjection_sub_eq_inf_orthogonal`, `starProjection_sub_isIdempotentElem_iff`.
* Section 2.2 (Eq. (2.3), lines 348–350): `norm_sq_sub_dictProj_eq`.
* Section 2.2 (Foucart–Rauhut (2013) Lemma 3.4, lines 353–361):
  `isConstrainedLsSol_iff_dictProj`, `IsConstrainedLsSol.normal_eq`,
  `isConstrainedLsSol_constrainedPinvCoeffs`, `IsConstrainedLsSol.eq_constrainedPinvCoeffs`.
* Section 3.1 (Extra-SS, lines 493–509): `ssRegTotal_eq_inner`, `ssRegTotal_eq_pinv_dotProduct`,
  `ssRegDiff_eq_norm_sq`.
-/

public section

noncomputable section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2512_14404

section ProjectionDifferences

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- When `V ≤ U`, the difference `U.starProjection - V.starProjection` equals the orthogonal
projection onto `U ⊓ Vᗮ`. -/
theorem starProjection_sub_eq_inf_orthogonal (U V : Submodule ℝ E)
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] [(U ⊓ Vᗮ).HasOrthogonalProjection]
    (hVU : V ≤ U) (x : E) :
    (U.starProjection - V.starProjection) x = (U ⊓ Vᗮ).starProjection x := by
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · refine ⟨U.sub_mem (U.starProjection_apply_mem x) (hVU (V.starProjection_apply_mem x)), ?_⟩
    have hVUproj : V.starProjection (U.starProjection x) = V.starProjection x :=
      congr_arg (fun T : E →L[ℝ] E ↦ T x)
        (Submodule.starProjection_comp_starProjection_of_le hVU)
    have horth : U.starProjection x - V.starProjection (U.starProjection x) ∈ Vᗮ :=
      V.sub_starProjection_mem_orthogonal (U.starProjection x)
    rwa [hVUproj] at horth
  · intro w hw
    have h1 : ⟪x - U.starProjection x, w⟫_ℝ = 0 :=
      U.starProjection_inner_eq_zero x w hw.1
    have h2 : ⟪V.starProjection x, w⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal' V w).mp hw.2 (V.starProjection x)
        (V.starProjection_apply_mem x)
    have heq : x - (U.starProjection x - V.starProjection x) =
        (x - U.starProjection x) + V.starProjection x := by abel
    rw [sub_apply, heq, inner_add_left, h1, h2, add_zero]

/-- On any real inner product space, `U.starProjection - V.starProjection` is an orthogonal
projection (idempotent) if and only if `V ≤ U` (Szedmák (2024) Theorem 8, corrected direction).
-/
theorem starProjection_sub_isIdempotentElem_iff (U V : Submodule ℝ E)
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] :
    IsIdempotentElem (U.starProjection - V.starProjection) ↔ V ≤ U := by
  constructor
  · intro hid v hv
    have hPv : V.starProjection v = v := V.starProjection_eq_self_iff.mpr hv
    have hUU : U.starProjection (U.starProjection v) = U.starProjection v :=
      U.starProjection_eq_self_iff.mpr (U.starProjection_apply_mem v)
    have hsq : (U.starProjection - V.starProjection) ((U.starProjection - V.starProjection) v) =
        (U.starProjection - V.starProjection) v :=
      congr_arg (fun T : E →L[ℝ] E ↦ T v) hid.eq
    simp only [sub_apply, hPv, map_sub, hUU] at hsq
    have hsum : (2 : ℝ) • v = U.starProjection v + V.starProjection (U.starProjection v) := by
      rw [two_smul]
      have hsq' : v - V.starProjection (U.starProjection v) = U.starProjection v - v := by
        calc v - V.starProjection (U.starProjection v)
            = U.starProjection v - V.starProjection (U.starProjection v) -
                (U.starProjection v - v) := by abel
          _ = U.starProjection v - v := hsq
      calc v + v = (v - V.starProjection (U.starProjection v)) + v +
            V.starProjection (U.starProjection v) := by abel
        _ = (U.starProjection v - v) + v + V.starProjection (U.starProjection v) := by rw [hsq']
        _ = U.starProjection v + V.starProjection (U.starProjection v) := by abel
    have hnorm : ‖U.starProjection v‖ = ‖v‖ := by
      have hin := congr_arg (fun z : E ↦ ⟪v, z⟫_ℝ) hsum
      rw [inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq] at hin
      have hVinner : ⟪v, V.starProjection (U.starProjection v)⟫_ℝ = ⟪v, U.starProjection v⟫_ℝ := by
        rw [real_inner_comm, Submodule.inner_starProjection_left_eq_right V, hPv, real_inner_comm]
      have hUinner : ⟪v, U.starProjection v⟫_ℝ = ‖U.starProjection v‖ ^ 2 := by
        have horth : ⟪v - U.starProjection v, U.starProjection v⟫_ℝ = 0 :=
          U.starProjection_inner_eq_zero v _ (U.starProjection_apply_mem v)
        calc ⟪v, U.starProjection v⟫_ℝ
            = ⟪(v - U.starProjection v) + U.starProjection v, U.starProjection v⟫_ℝ := by
              rw [sub_add_cancel]
          _ = ⟪v - U.starProjection v, U.starProjection v⟫_ℝ +
                ⟪U.starProjection v, U.starProjection v⟫_ℝ := inner_add_left _ _ _
          _ = ‖U.starProjection v‖ ^ 2 := by rw [horth, zero_add, real_inner_self_eq_norm_sq]
      rw [hVinner, hUinner] at hin
      have hsq' : ‖U.starProjection v‖ ^ 2 = ‖v‖ ^ 2 := by linarith
      nlinarith [norm_nonneg v, norm_nonneg (U.starProjection v)]
    exact (U.mem_iff_norm_starProjection v).mpr hnorm
  · intro hVU
    have hUV : U.starProjection ∘L V.starProjection = V.starProjection := by
      ext x
      exact U.starProjection_eq_self_iff.mpr (hVU (V.starProjection_apply_mem x))
    have hVU' : V.starProjection ∘L U.starProjection = V.starProjection :=
      Submodule.starProjection_comp_starProjection_of_le hVU
    rw [IsIdempotentElem, ContinuousLinearMap.mul_def]
    ext x
    simp only [ContinuousLinearMap.comp_apply, sub_apply, map_sub]
    have hUU := congr_arg (fun T : E →L[ℝ] E ↦ T x) U.isIdempotentElem_starProjection.eq
    have hVV := congr_arg (fun T : E →L[ℝ] E ↦ T x) V.isIdempotentElem_starProjection.eq
    have h1 := congr_arg (fun T : E →L[ℝ] E ↦ T x) hUV
    have h2 := congr_arg (fun T : E →L[ℝ] E ↦ T x) hVU'
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] at hUU hVV h1 h2
    rw [hUU, h1, h2, hVV]
    abel

end ProjectionDifferences

section SumOfSquaresAndComparison

section SubDictOnly

variable {m n : Type*} [Fintype m]

/-- Orthogonality of `(dictProj D S₂ - dictProj D S₁) y` and `dictProj D S₁ y` when `S₁ ⊆ S₂`. -/
theorem inner_dictProj_diff_dictProj_eq_zero {D : Matrix m n ℝ} {S₁ S₂ : Finset n}
    (hS : S₁ ⊆ S₂) (y : EuclideanSpace ℝ m) :
    ⟪(dictProj D S₂ - dictProj D S₁) y, dictProj D S₁ y⟫_ℝ = 0 := by
  have hle : Matrix.colSubspace (subDict D S₁) ≤ Matrix.colSubspace (subDict D S₂) :=
    colSubspace_subDict_mono hS
  have hcomp := Submodule.starProjection_comp_starProjection_of_le hle
  have h12 : dictProj D S₁ (dictProj D S₂ y) = dictProj D S₁ y := by
    simpa [dictProj_def] using
      congr_arg (fun T : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m ↦ T y) hcomp
  rw [sub_apply, dictProj_def, dictProj_def]
  have heq : (Matrix.colSubspace (subDict D S₂)).starProjection y -
      (Matrix.colSubspace (subDict D S₁)).starProjection y =
      (Matrix.colSubspace (subDict D S₂)).starProjection y -
        (Matrix.colSubspace (subDict D S₁)).starProjection
          ((Matrix.colSubspace (subDict D S₂)).starProjection y) := by
    rw [← dictProj_def, ← dictProj_def, h12]
  rw [heq]
  exact (Matrix.colSubspace (subDict D S₁)).starProjection_inner_eq_zero
    ((Matrix.colSubspace (subDict D S₂)).starProjection y) _
    (Submodule.starProjection_apply_mem _ _)

/-- Pythagorean splitting for nested sub-dictionaries `S₁ ⊆ S₂`:
`‖dictProj D S₂ y‖² = ‖dictProj D S₁ y‖² + ‖(dictProj D S₂ - dictProj D S₁) y‖²`. -/
theorem norm_sq_dictProj_eq_add_norm_sq_diff {D : Matrix m n ℝ} {S₁ S₂ : Finset n}
    (hS : S₁ ⊆ S₂) (y : EuclideanSpace ℝ m) :
    ‖dictProj D S₂ y‖ ^ 2 = ‖dictProj D S₁ y‖ ^ 2 + ‖(dictProj D S₂ - dictProj D S₁) y‖ ^ 2 := by
  have hadd : dictProj D S₂ y = dictProj D S₁ y + (dictProj D S₂ - dictProj D S₁) y := by
    simp [sub_apply]
  have horth : ⟪dictProj D S₁ y, (dictProj D S₂ - dictProj D S₁) y⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact inner_dictProj_diff_dictProj_eq_zero hS y
  conv_lhs => rw [hadd]
  rw [norm_add_sq_real, horth]
  ring

end SubDictOnly

section FullDict

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Orthogonality of `(fullProj D - dictProj D S) y` and `y - fullProj D y`. -/
theorem inner_projDiff_sub_fullProj_eq_zero (D : Matrix m n ℝ) (S : Finset n)
    (y : EuclideanSpace ℝ m) :
    ⟪(fullProj D - dictProj D S) y, y - fullProj D y⟫_ℝ = 0 := by
  have hmem : (fullProj D - dictProj D S) y ∈ Matrix.colSubspace D := by
    rw [sub_apply, fullProj_def, dictProj_def]
    exact (Matrix.colSubspace D).sub_mem (Submodule.starProjection_apply_mem _ _)
      (colSubspace_subDict_le D S (Submodule.starProjection_apply_mem _ _))
  rw [fullProj_def] at hmem ⊢
  rw [real_inner_comm]
  exact (Matrix.colSubspace D).starProjection_inner_eq_zero y _ hmem

/-- Pythagorean splitting between `fullProj D` and `dictProj D S`:
`‖fullProj D y‖² = ‖dictProj D S y‖² + ‖(fullProj D - dictProj D S) y‖²`. -/
theorem norm_sq_fullProj_eq_add_norm_sq_diff (D : Matrix m n ℝ) (S : Finset n)
    (y : EuclideanSpace ℝ m) :
    ‖fullProj D y‖ ^ 2 = ‖dictProj D S y‖ ^ 2 + ‖(fullProj D - dictProj D S) y‖ ^ 2 := by
  have h := norm_sq_dictProj_eq_add_norm_sq_diff (D := D) (Finset.subset_univ S) y
  simpa using h

/-- Comparison-error identity (`eq:comparison-error`, line 349):
`‖y - dictProj D S y‖² - ‖dictProj D S y - fullProj D y‖² = ‖y - fullProj D y‖²`. -/
theorem norm_sq_sub_dictProj_eq (D : Matrix m n ℝ) (S : Finset n)
    (y : EuclideanSpace ℝ m) :
    ‖y - dictProj D S y‖ ^ 2 - ‖dictProj D S y - fullProj D y‖ ^ 2 = ‖y - fullProj D y‖ ^ 2 := by
  have hsplit : y - dictProj D S y = (y - fullProj D y) + (fullProj D - dictProj D S) y := by
    simp [sub_apply]
  have horth : ⟪y - fullProj D y, (fullProj D - dictProj D S) y⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact inner_projDiff_sub_fullProj_eq_zero D S y
  have hpyth : ‖y - dictProj D S y‖ ^ 2 =
      ‖y - fullProj D y‖ ^ 2 + ‖(fullProj D - dictProj D S) y‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real, horth]
    ring
  have hsymm : ‖dictProj D S y - fullProj D y‖ = ‖(fullProj D - dictProj D S) y‖ := by
    rw [sub_apply, norm_sub_rev]
  rw [hsymm]
  linarith

/-- Strict positivity in Eq. (2.3) holds iff `y ∉ Matrix.colSubspace D`. -/
theorem norm_sq_sub_fullProj_pos_iff (D : Matrix m n ℝ) (y : EuclideanSpace ℝ m) :
    0 < ‖y - fullProj D y‖ ^ 2 ↔ y ∉ Matrix.colSubspace D := by
  rw [sq_pos_iff, norm_ne_zero_iff, sub_ne_zero, ne_comm, fullProj_def, ne_eq,
    Submodule.starProjection_eq_self_iff]

/-- Extra sum of squares (`sec:3.1`, line 496):
`ssRegTotal D y = ⟪y, fullProj D y⟫_ℝ`. -/
theorem ssRegTotal_eq_inner (D : Matrix m n ℝ) (y : EuclideanSpace ℝ m) :
    ssRegTotal D y = ⟪y, fullProj D y⟫_ℝ := by
  rw [ssRegTotal_def, fullProj_def]
  have horth : ⟪y - (Matrix.colSubspace D).starProjection y,
      (Matrix.colSubspace D).starProjection y⟫_ℝ = 0 :=
    (Matrix.colSubspace D).starProjection_inner_eq_zero y _
      (Submodule.starProjection_apply_mem _ _)
  calc ‖(Matrix.colSubspace D).starProjection y‖ ^ 2
      = ⟪(Matrix.colSubspace D).starProjection y,
          (Matrix.colSubspace D).starProjection y⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
    _ = ⟪(y - (Matrix.colSubspace D).starProjection y) +
          (Matrix.colSubspace D).starProjection y,
          (Matrix.colSubspace D).starProjection y⟫_ℝ := by rw [inner_add_left, horth, zero_add]
    _ = ⟪y, (Matrix.colSubspace D).starProjection y⟫_ℝ := by rw [sub_add_cancel]

/-- Matrix formula for `ssRegTotal D y = (D.pinv *ᵥ y.ofLp) ⬝ᵥ (Dᵀ *ᵥ y.ofLp)`. -/
theorem ssRegTotal_eq_pinv_dotProduct (D : Matrix m n ℝ) (y : EuclideanSpace ℝ m) :
    ssRegTotal D y = (Matrix.pinv D *ᵥ y.ofLp) ⬝ᵥ (Dᵀ *ᵥ y.ofLp) := by
  rw [ssRegTotal_def, fullProj_def, Matrix.starProjection_colSubspace_eq]
  rw [Matrix.orthColProjMatrix_mulVec_eq, EuclideanSpace.norm_sq_eq]
  have hdot : (∑ i : m, ‖((D *ᵥ Matrix.pinvLsCoeffs D y.ofLp) i)‖ ^ 2) =
      (D *ᵥ Matrix.pinvLsCoeffs D y.ofLp) ⬝ᵥ (D *ᵥ Matrix.pinvLsCoeffs D y.ofLp) := by
    simp [dotProduct, pow_two]
  rw [hdot, Matrix.dotProduct_pinvColProj_self, Matrix.pinvLsCoeffs_def]
  exact dotProduct_comm _ _

/-- Extra sum of squares (`sec:3.1`, line 508):
`ssRegDiff D S y = ‖fullProj D y - dictProj D S y‖²`. -/
theorem ssRegDiff_eq_norm_sq (D : Matrix m n ℝ) (S : Finset n) (y : EuclideanSpace ℝ m) :
    ssRegDiff D S y = ‖fullProj D y - dictProj D S y‖ ^ 2 := by
  rw [ssRegDiff_def, ssRegTotal_def, ssRegSub_def, norm_sq_fullProj_eq_add_norm_sq_diff D S y]
  simp [sub_apply]

end FullDict

end SumOfSquaresAndComparison

section ConstrainedLeastSquares

/-- Action of `D.toEuclideanLin` on `WithLp.toLp 2 x` in terms of matrix-vector multiplication. -/
theorem toEuclideanLin_toLp {m n : Type*} [Fintype n] [DecidableEq n]
    (D : Matrix m n ℝ) (x : n → ℝ) :
    D.toEuclideanLin (WithLp.toLp 2 x) = WithLp.toLp 2 (D *ᵥ x) := by
  ext i
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- When `vecSupport z ⊆ S`, `D *ᵥ z` equals `(subDict D S) *ᵥ (fun j : S ↦ z j.1)`. -/
theorem mulVec_eq_subDict_mulVec {m n : Type*} [Fintype n]
    {D : Matrix m n ℝ} {S : Finset n} (z : n → ℝ) (hz : vecSupport z ⊆ S) :
    D *ᵥ z = subDict D S *ᵥ (fun j : S ↦ z j.1) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, subDict_apply]
  rw [Finset.sum_coe_sort S (fun j ↦ D i j * z j)]
  refine (Finset.sum_subset (Finset.subset_univ S) ?_).symm
  intro j _ hjS
  have hj0 : z j = 0 := by
    by_contra hnz
    exact hjS (hz (mem_vecSupport.mpr hnz))
  simp [hj0]

/-- When `vecSupport z ⊆ S`, `D.toEuclideanLin` coincides with `(subDict D S).toEuclideanLin`
restricted to `S`. -/
theorem toEuclideanLin_subDict_eq {m n : Type*} [Fintype n] [DecidableEq n]
    {D : Matrix m n ℝ} {S : Finset n} (z : n → ℝ) (hz : vecSupport z ⊆ S) :
    D.toEuclideanLin (WithLp.toLp 2 z) =
      (subDict D S).toEuclideanLin (WithLp.toLp 2 fun j : S ↦ z j.1) := by
  rw [toEuclideanLin_toLp, toEuclideanLin_toLp, mulVec_eq_subDict_mulVec z hz]

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Characterization of support-constrained least-squares minimizers via `dictProj`
(Foucart–Rauhut (2013) Lemma 3.4, lines 353–361). -/
theorem isConstrainedLsSol_iff_dictProj (D : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (S : Finset n) (ξ : n → ℝ) :
    IsConstrainedLsSol D y S ξ ↔
      vecSupport ξ ⊆ S ∧ D.toEuclideanLin (WithLp.toLp 2 ξ) = dictProj D S y := by
  rw [isConstrainedLsSol_def]
  constructor
  · rintro ⟨hsupp, hmin⟩
    refine ⟨hsupp, ?_⟩
    rw [toEuclideanLin_subDict_eq ξ hsupp, dictProj_def]
    symm
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · rw [Matrix.mem_colSubspace_iff]
      refine ⟨fun j : S ↦ ξ j.1, ?_⟩
      rw [toEuclideanLin_toLp]
    · intro w hw
      rw [Matrix.mem_colSubspace_iff] at hw
      rcases hw with ⟨u, rfl⟩
      let uExt : n → ℝ := fun j ↦ if h : j ∈ S then u ⟨j, h⟩ else 0
      have huExt : vecSupport uExt ⊆ S := by
        intro j hj
        by_contra hnot
        simp [uExt, hnot] at hj
      have huLin : WithLp.toLp 2 (subDict D S *ᵥ u) =
          D.toEuclideanLin (WithLp.toLp 2 uExt) := by
        rw [← toEuclideanLin_toLp (subDict D S) u]
        symm
        convert toEuclideanLin_subDict_eq uExt huExt using 2
        ext j
        simp [uExt, j.2]
      rw [huLin, ← toEuclideanLin_subDict_eq ξ hsupp]
      let r : EuclideanSpace ℝ m := y - D.toEuclideanLin (WithLp.toLp 2 ξ)
      let v : EuclideanSpace ℝ m := D.toEuclideanLin (WithLp.toLp 2 uExt)
      have hquad : ∀ t : ℝ, ‖r‖ ^ 2 ≤ ‖r - t • v‖ ^ 2 := fun t ↦ by
        have hzt : vecSupport (fun j ↦ ξ j + t * uExt j) ⊆ S := by
          intro j hj
          rw [mem_vecSupport] at hj
          by_contra hnot
          have h1 : ξ j = 0 := by
            by_contra hnz; exact hnot (hsupp (mem_vecSupport.mpr hnz))
          have h2 : uExt j = 0 := by
            by_contra hnz; exact hnot (huExt (mem_vecSupport.mpr hnz))
          simp [h1, h2] at hj
        have hle := hmin (fun j ↦ ξ j + t * uExt j) hzt
        have heq : y - D.toEuclideanLin (WithLp.toLp 2 fun j ↦ ξ j + t * uExt j) = r - t • v := by
          ext i
          simp only [r, v, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
            toEuclideanLin_toLp, Matrix.mulVec, dotProduct]
          have hsum : ∑ j : n, D i j * (ξ j + t * uExt j) =
              ∑ j : n, D i j * ξ j + t * ∑ j : n, D i j * uExt j := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hsum]
          ring
        rw [heq] at hle
        have hle' : ‖r‖ ≤ ‖r - t • v‖ := hle
        nlinarith [norm_nonneg r, norm_nonneg (r - t • v)]
      have hderiv : ∀ t : ℝ, 0 ≤ t ^ 2 * ‖v‖ ^ 2 - 2 * t * ⟪r, v⟫_ℝ := fun t ↦ by
        have h0 := hquad t
        rw [norm_sub_sq_real r (t • v), norm_smul, Real.norm_eq_abs, inner_smul_right] at h0
        have hsq : (|t| * ‖v‖) ^ 2 = t ^ 2 * ‖v‖ ^ 2 := by
          rw [mul_pow, sq_abs]
        linarith
      by_contra hnz
      change ⟪r, v⟫_ℝ ≠ 0 at hnz
      have hv0 : v ≠ 0 := by
        intro hvz
        rw [hvz, inner_zero_right] at hnz
        exact hnz rfl
      have hvpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0)
      have hbad := hderiv (⟪r, v⟫_ℝ / ‖v‖ ^ 2)
      have hcalc : (⟪r, v⟫_ℝ / ‖v‖ ^ 2) ^ 2 * ‖v‖ ^ 2 -
          2 * (⟪r, v⟫_ℝ / ‖v‖ ^ 2) * ⟪r, v⟫_ℝ = -(⟪r, v⟫_ℝ ^ 2 / ‖v‖ ^ 2) := by
        field_simp
        ring
      rw [hcalc] at hbad
      have hpos : 0 < ⟪r, v⟫_ℝ ^ 2 / ‖v‖ ^ 2 := div_pos (sq_pos_of_ne_zero hnz) hvpos
      linarith
  · rintro ⟨hsupp, hproj⟩
    refine ⟨hsupp, fun z hz ↦ ?_⟩
    have hzmem : D.toEuclideanLin (WithLp.toLp 2 z) ∈ Matrix.colSubspace (subDict D S) := by
      rw [toEuclideanLin_subDict_eq z hz, Matrix.mem_colSubspace_iff]
      refine ⟨fun j : S ↦ z j.1, ?_⟩
      rw [toEuclideanLin_toLp]
    rw [hproj, dictProj_def]
    let P := (Matrix.colSubspace (subDict D S)).starProjection y
    have hPmem : P ∈ Matrix.colSubspace (subDict D S) := Submodule.starProjection_apply_mem _ y
    have horth : ⟪y - P, P - D.toEuclideanLin (WithLp.toLp 2 z)⟫_ℝ = 0 :=
      (Matrix.colSubspace (subDict D S)).starProjection_inner_eq_zero y _
        ((Matrix.colSubspace (subDict D S)).sub_mem hPmem hzmem)
    have hdecomp : y - D.toEuclideanLin (WithLp.toLp 2 z) =
        (y - P) + (P - D.toEuclideanLin (WithLp.toLp 2 z)) := by abel
    have hsq : ‖y - D.toEuclideanLin (WithLp.toLp 2 z)‖ ^ 2 =
        ‖y - P‖ ^ 2 + ‖P - D.toEuclideanLin (WithLp.toLp 2 z)‖ ^ 2 := by
      rw [hdecomp, norm_add_sq_real, horth]
      ring
    nlinarith [norm_nonneg (y - P), norm_nonneg (y - D.toEuclideanLin (WithLp.toLp 2 z)),
      sq_nonneg ‖P - D.toEuclideanLin (WithLp.toLp 2 z)‖]

/-- Normal equations (Foucart–Rauhut (2013) Lemma 3.4, line 358):
for every minimizer `ξ` supported in `S`, `(Dᵀ *ᵥ (y - D *ᵥ ξ))_S = 0`. -/
theorem IsConstrainedLsSol.normal_eq {D : Matrix m n ℝ} {y : EuclideanSpace ℝ m}
    {S : Finset n} {ξ : n → ℝ} (hξ : IsConstrainedLsSol D y S ξ) {i : n} (hi : i ∈ S) :
    ⟪colVec D i, y - D.toEuclideanLin (WithLp.toLp 2 ξ)⟫_ℝ = 0 := by
  rw [isConstrainedLsSol_iff_dictProj] at hξ
  rw [hξ.2, dictProj_def, real_inner_comm]
  refine (Matrix.colSubspace (subDict D S)).starProjection_inner_eq_zero y (colVec D i) ?_
  rw [colSubspace_subDict_eq_span]
  exact Submodule.subset_span ⟨i, hi, rfl⟩

/-- `constrainedPinvCoeffs D S y` solves the constrained least-squares problem on `S`. -/
theorem isConstrainedLsSol_constrainedPinvCoeffs (D : Matrix m n ℝ) (S : Finset n)
    (y : EuclideanSpace ℝ m) :
    IsConstrainedLsSol D y S (constrainedPinvCoeffs D S y) := by
  rw [isConstrainedLsSol_iff_dictProj]
  refine ⟨vecSupport_constrainedPinvCoeffs_subset D S y, ?_⟩
  rw [toEuclideanLin_subDict_eq _ (vecSupport_constrainedPinvCoeffs_subset D S y),
    toEuclideanLin_toLp, dictProj_def]
  have hstar := Matrix.starProjection_colSubspace_eq (subDict D S) y.ofLp
  have hy : WithLp.toLp 2 y.ofLp = y := rfl
  rw [hy, Matrix.orthColProjMatrix_mulVec_eq, Matrix.pinvLsCoeffs_def] at hstar
  rw [hstar]
  congr 1
  congr 1
  ext j
  simp [constrainedPinvCoeffs_of_mem, j.2]

/-- Under full column rank on `S`, any constrained least-squares minimizer equals
`constrainedPinvCoeffs D S y`. -/
theorem IsConstrainedLsSol.eq_constrainedPinvCoeffs {D : Matrix m n ℝ} {y : EuclideanSpace ℝ m}
    {S : Finset n} (hS : FullColumnRank (subDict D S)) {ξ : n → ℝ}
    (hξ : IsConstrainedLsSol D y S ξ) :
    ξ = constrainedPinvCoeffs D S y := by
  have h1 := (isConstrainedLsSol_iff_dictProj D y S ξ).mp hξ
  have h2 := (isConstrainedLsSol_iff_dictProj D y S (constrainedPinvCoeffs D S y)).mp
    (isConstrainedLsSol_constrainedPinvCoeffs D S y)
  have heq : (subDict D S).toEuclideanLin (WithLp.toLp 2 fun j : S ↦ ξ j.1) =
      (subDict D S).toEuclideanLin (WithLp.toLp 2 fun j : S ↦ constrainedPinvCoeffs D S y j.1) := by
    rw [← toEuclideanLin_subDict_eq _ h1.1, ← toEuclideanLin_subDict_eq _ h2.1, h1.2, h2.2]
  have hmul : subDict D S *ᵥ (fun j : S ↦ ξ j.1) =
      subDict D S *ᵥ (fun j : S ↦ constrainedPinvCoeffs D S y j.1) := by
    rw [toEuclideanLin_toLp, toEuclideanLin_toLp] at heq
    exact congr_arg WithLp.ofLp heq
  rw [fullColumnRank_iff] at hS
  have hsub := hS hmul
  ext j
  by_cases hj : j ∈ S
  · exact congr_fun hsub ⟨j, hj⟩
  · have h10 : ξ j = 0 := by
      by_contra hnz
      exact hj (h1.1 (mem_vecSupport.mpr hnz))
    have h20 : constrainedPinvCoeffs D S y j = 0 :=
      constrainedPinvCoeffs_of_notMem D y hj
    rw [h10, h20]

end ConstrainedLeastSquares

end Papers.arxiv_2512_14404
