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
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Papers.arxiv_2512_14404.Projections
import Papers.arxiv_2512_14404.ScoresAndGramSchmidt

/-!
# Z-SINDy Free Energy and Orthogonal Matching Pursuit Identities

Formalizes the Bayesian free-energy equivalence and greedy projection identities from
Appendix D.1 and Appendix D.3 of `arXiv:2512.14404v1`.

## Main declarations

* `ssRegSub_eq_gram_inv_quadForm`, `norm_sq_sub_dictProj_eq_sub_ssRegSub`,
  `zSindyFreeEnergy`, `zSindy_freeEnergy_eq_residual_form`, `zSindy_tradeoff_sq_eq`:
  Z-SINDy free-energy equivalence and sparsity-tradeoff identities.
* `omp_inner_residual_eq`, `constrainedPinvCoeffs_insert_eq`, `omp_abs_coeff_eq_score_div`,
  `omp_inner_residual_eq_norm_projDiff`, `omp_inner_residual_eq_score`, `IsOmpRun.residual_eq`:
  Orthogonal Matching Pursuit correlation, block-pseudoinverse, and score identities.

## Source correspondence

* Appendix D.1 (lines 1361–1391): `ssRegSub_eq_gram_inv_quadForm`,
  `norm_sq_sub_dictProj_eq_sub_ssRegSub`, `zSindyFreeEnergy`,
  `zSindy_freeEnergy_eq_residual_form`, `zSindy_tradeoff_sq_eq`.
* Appendix D.3 (Eqs. (D.3)–(D.7), lines 1404–1435):
  `omp_inner_residual_eq`, `constrainedPinvCoeffs_insert_eq`, `omp_abs_coeff_eq_score_div`,
  `omp_inner_residual_eq_norm_projDiff`, `omp_inner_residual_eq_score`, `IsOmpRun.residual_eq`.
-/

public section

noncomputable section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2512_14404

section ZSindy

variable {m n : Type*} [Fintype m]

/-- Inner-product representation `ssRegSub D S y = ⟪y, dictProj D S y⟫_ℝ`. -/
theorem ssRegSub_eq_inner (D : Matrix m n ℝ) (S : Finset n) (y : EuclideanSpace ℝ m) :
    ssRegSub D S y = ⟪y, dictProj D S y⟫_ℝ := by
  simpa [ssRegSub_def, ssRegTotal_def, dictProj_def, fullProj_def] using
    ssRegTotal_eq_inner (subDict D S) y

/-- Residual norm splitting `‖y - dictProj D S y‖² = ‖y‖² - ssRegSub D S y`. -/
theorem norm_sq_sub_dictProj_eq_sub_ssRegSub (D : Matrix m n ℝ) (S : Finset n)
    (y : EuclideanSpace ℝ m) :
    ‖y - dictProj D S y‖ ^ 2 = ‖y‖ ^ 2 - ssRegSub D S y := by
  have horth : ⟪y - dictProj D S y, dictProj D S y⟫_ℝ = 0 := by
    rw [dictProj_def]
    exact (Matrix.colSubspace (subDict D S)).starProjection_inner_eq_zero y _
      (Submodule.starProjection_apply_mem _ _)
  have hdecomp : y = (y - dictProj D S y) + dictProj D S y := (sub_add_cancel y _).symm
  have hpyth : ‖y‖ ^ 2 = ‖y - dictProj D S y‖ ^ 2 + ‖dictProj D S y‖ ^ 2 := by
    conv_lhs => rw [hdecomp]
    rw [norm_add_sq_real, horth]
    ring
  rw [ssRegSub_def]
  linarith

/-- Residual norm splitting `‖y - dictProj D S y‖² = ‖y‖² - ⟪y, dictProj D S y⟫_ℝ`. -/
theorem norm_sq_sub_dictProj_eq_sub_inner (D : Matrix m n ℝ) (S : Finset n)
    (y : EuclideanSpace ℝ m) :
    ‖y - dictProj D S y‖ ^ 2 = ‖y‖ ^ 2 - ⟪y, dictProj D S y⟫_ℝ := by
  rw [norm_sq_sub_dictProj_eq_sub_ssRegSub, ssRegSub_eq_inner]

section ZSindyGram

variable [DecidableEq n]

/-- Gram-inverse quadratic form representation of `ssRegSub` (Appendix D.1, lines 1368, 1389):
under `FullColumnRank (subDict D S)`,
`ssRegSub D S y` equals `((subDict D S)ᵀ *ᵥ y.ofLp) ⬝ᵥ` applied to
`((subDict D S)ᵀ * subDict D S)⁻¹ *ᵥ ((subDict D S)ᵀ *ᵥ y.ofLp)`. -/
theorem ssRegSub_eq_gram_inv_quadForm {D : Matrix m n ℝ} {S : Finset n}
    (hS : FullColumnRank (subDict D S)) (y : EuclideanSpace ℝ m) :
    ssRegSub D S y =
      ((subDict D S)ᵀ *ᵥ y.ofLp) ⬝ᵥ
        (((subDict D S)ᵀ * subDict D S)⁻¹ *ᵥ ((subDict D S)ᵀ *ᵥ y.ofLp)) := by
  have hpd : (Matrix.colGram (subDict D S)).PosDef :=
    (fullColumnRank_iff_colGram_posDef (subDict D S)).mp hS
  have hpinv : Matrix.pinv (subDict D S) =
      ((subDict D S)ᵀ * subDict D S)⁻¹ * (subDict D S)ᵀ := by
    simpa [Matrix.colGram_def] using Matrix.pinv_eq_inv_colGram_mul_transpose hpd
  have htot : ssRegSub D S y = ssRegTotal (subDict D S) y := by
    rw [ssRegSub_def, ssRegTotal_def, dictProj_def, fullProj_def]
  rw [htot, ssRegTotal_eq_pinv_dotProduct, hpinv, ← Matrix.mulVec_mulVec, dotProduct_comm]

/-- Z-SINDy free energy `F_S` of a sub-dictionary `S` (Appendix D.1, line 1366). -/
def zSindyFreeEnergy (D : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (Z₀ ρ lam T dt : ℝ) (S : Finset n) : ℝ :=
  -Real.log Z₀ - (S.card : ℝ) / 2 * Real.log (2 * Real.pi * ρ ^ 2) +
    (1 / 2) * Real.log (Matrix.det ((subDict D S)ᵀ * subDict D S)) -
    (1 / (2 * ρ ^ 2)) *
      (((subDict D S)ᵀ *ᵥ y.ofLp) ⬝ᵥ
        (((subDict D S)ᵀ * subDict D S)⁻¹ *ᵥ ((subDict D S)ᵀ *ᵥ y.ofLp))) +
    lam * (T / dt) * (S.card : ℝ)

/-- Definitional equation for `zSindyFreeEnergy`. -/
theorem zSindyFreeEnergy_def (D : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (Z₀ ρ lam T dt : ℝ) (S : Finset n) :
    zSindyFreeEnergy D y Z₀ ρ lam T dt S =
      -Real.log Z₀ - (S.card : ℝ) / 2 * Real.log (2 * Real.pi * ρ ^ 2) +
        (1 / 2) * Real.log (Matrix.det ((subDict D S)ᵀ * subDict D S)) -
        (1 / (2 * ρ ^ 2)) *
          (((subDict D S)ᵀ *ᵥ y.ofLp) ⬝ᵥ
            (((subDict D S)ᵀ * subDict D S)⁻¹ *ᵥ ((subDict D S)ᵀ *ᵥ y.ofLp))) +
        lam * (T / dt) * (S.card : ℝ) := by rfl

/-- Residual-error form of the Z-SINDy free energy (Appendix D.1, lines 1371–1375): under
`FullColumnRank (subDict D S)` and `ρ ≠ 0`, `zSindyFreeEnergy` equals an affine rescaling of
`‖y - dictProj D S y‖² + c₁ |S| + c₂ log det (D_Sᵀ D_S)`. -/
theorem zSindy_freeEnergy_eq_residual_form {D : Matrix m n ℝ} {S : Finset n}
    (hS : FullColumnRank (subDict D S)) (y : EuclideanSpace ℝ m)
    (Z₀ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (lam T dt : ℝ) :
    zSindyFreeEnergy D y Z₀ ρ lam T dt S =
      (-Real.log Z₀ - ‖y‖ ^ 2 / (2 * ρ ^ 2)) +
        (1 / (2 * ρ ^ 2)) *
          (‖y - dictProj D S y‖ ^ 2 +
            (2 * ρ ^ 2 * (lam * (T / dt) - (1 / 2) * Real.log (2 * Real.pi * ρ ^ 2))) *
              (S.card : ℝ) +
            ρ ^ 2 * Real.log (Matrix.det ((subDict D S)ᵀ * subDict D S))) := by
  have hgram := ssRegSub_eq_gram_inv_quadForm hS y
  have hres := norm_sq_sub_dictProj_eq_sub_ssRegSub D S y
  rw [zSindyFreeEnergy_def, ← hgram, hres]
  field_simp [hρ]
  ring

/-- Pairwise minimization equivalence between `zSindyFreeEnergy` and the residual objective
`‖y - dictProj D S y‖² + c₁ |S| + c₂ log det (D_Sᵀ D_S)` (Appendix D.1, line 1374). -/
theorem zSindy_freeEnergy_le_iff_residual {D : Matrix m n ℝ} {S₁ S₂ : Finset n}
    (hS₁ : FullColumnRank (subDict D S₁)) (hS₂ : FullColumnRank (subDict D S₂))
    (y : EuclideanSpace ℝ m) (Z₀ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (lam T dt : ℝ) :
    let c₁ := 2 * ρ ^ 2 * (lam * (T / dt) - (1 / 2) * Real.log (2 * Real.pi * ρ ^ 2))
    let c₂ := ρ ^ 2
    zSindyFreeEnergy D y Z₀ ρ lam T dt S₁ ≤ zSindyFreeEnergy D y Z₀ ρ lam T dt S₂ ↔
      ‖y - dictProj D S₁ y‖ ^ 2 + c₁ * (S₁.card : ℝ) +
          c₂ * Real.log (Matrix.det ((subDict D S₁)ᵀ * subDict D S₁)) ≤
        ‖y - dictProj D S₂ y‖ ^ 2 + c₁ * (S₂.card : ℝ) +
          c₂ * Real.log (Matrix.det ((subDict D S₂)ᵀ * subDict D S₂)) := by
  intro c₁ c₂
  rw [zSindy_freeEnergy_eq_residual_form hS₁ y Z₀ hρ lam T dt,
    zSindy_freeEnergy_eq_residual_form hS₂ y Z₀ hρ lam T dt]
  have hpos : 0 < (1 : ℝ) / (2 * ρ ^ 2) := by positivity
  rw [add_le_add_iff_left, mul_le_mul_iff_right₀ hpos]

/-- Pairwise equivalence between minimizing `zSindyFreeEnergy` and maximizing
`⟪y, dictProj D S y⟫_ℝ - c₁ |S| - c₂ log det (D_Sᵀ D_S)` (Appendix D.1, lines 1371–1372). -/
theorem zSindy_freeEnergy_le_iff_projected {D : Matrix m n ℝ} {S₁ S₂ : Finset n}
    (hS₁ : FullColumnRank (subDict D S₁)) (hS₂ : FullColumnRank (subDict D S₂))
    (y : EuclideanSpace ℝ m) (Z₀ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (lam T dt : ℝ) :
    let c₁ := 2 * ρ ^ 2 * (lam * (T / dt) - (1 / 2) * Real.log (2 * Real.pi * ρ ^ 2))
    let c₂ := ρ ^ 2
    zSindyFreeEnergy D y Z₀ ρ lam T dt S₁ ≤ zSindyFreeEnergy D y Z₀ ρ lam T dt S₂ ↔
      ⟪y, dictProj D S₂ y⟫_ℝ - c₁ * (S₂.card : ℝ) -
          c₂ * Real.log (Matrix.det ((subDict D S₂)ᵀ * subDict D S₂)) ≤
        ⟪y, dictProj D S₁ y⟫_ℝ - c₁ * (S₁.card : ℝ) -
          c₂ * Real.log (Matrix.det ((subDict D S₁)ᵀ * subDict D S₁)) := by
  intro c₁ c₂
  have hres := zSindy_freeEnergy_le_iff_residual hS₁ hS₂ y Z₀ hρ lam T dt
  dsimp only at hres
  rw [hres, norm_sq_sub_dictProj_eq_sub_inner, norm_sq_sub_dictProj_eq_sub_inner]
  dsimp only [c₁, c₂]
  constructor <;> intro h <;> linarith

/-- Global `IsMinOn`/`IsMaxOn` equivalence for Z-SINDy free energy over full-column-rank
sub-dictionaries (Appendix D.1, lines 1371–1375). -/
theorem zSindy_freeEnergy_isMinOn_iff_isMaxOn (D : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (Z₀ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (lam T dt : ℝ) (S : Finset n)
    (hS : FullColumnRank (subDict D S)) :
    let ℱ : Set (Finset n) := {T : Finset n | FullColumnRank (subDict D T)}
    let c₁ := 2 * ρ ^ 2 * (lam * (T / dt) - (1 / 2) * Real.log (2 * Real.pi * ρ ^ 2))
    let c₂ := ρ ^ 2
    IsMinOn (zSindyFreeEnergy D y Z₀ ρ lam T dt) ℱ S ↔
      IsMaxOn (fun A : Finset n ↦ ⟪y, dictProj D A y⟫_ℝ - c₁ * (A.card : ℝ) -
        c₂ * Real.log (Matrix.det ((subDict D A)ᵀ * subDict D A))) ℱ S := by
  intro ℱ c₁ c₂
  constructor
  · intro hmin A hA
    exact (zSindy_freeEnergy_le_iff_projected hS hA y Z₀ hρ lam T dt).mp (hmin hA)
  · intro hmax A hA
    exact (zSindy_freeEnergy_le_iff_projected hS hA y Z₀ hρ lam T dt).mpr (hmax hA)

/-- Gram-inverse form of the Z-SINDy projected tradeoff objective (Appendix D.1, lines 1388–1389):
when `FullColumnRank (subDict D S)`,
`⟪y, dictProj D S y⟫_ℝ - lam * |S|` equals
`((subDict D S)ᵀ *ᵥ y.ofLp) ⬝ᵥ (((subDict D S)ᵀ * subDict D S)⁻¹ *ᵥ ((subDict D S)ᵀ *ᵥ y.ofLp))`
minus `lam * |S|`. -/
theorem zSindy_tradeoff_gram_inv_eq {D : Matrix m n ℝ} {S : Finset n}
    (hS : FullColumnRank (subDict D S)) (y : EuclideanSpace ℝ m) (lam : ℝ) :
    ⟪y, dictProj D S y⟫_ℝ - lam * (S.card : ℝ) =
      ((subDict D S)ᵀ *ᵥ y.ofLp) ⬝ᵥ
        (((subDict D S)ᵀ * subDict D S)⁻¹ *ᵥ ((subDict D S)ᵀ *ᵥ y.ofLp)) - lam * (S.card : ℝ) := by
  rw [← ssRegSub_eq_inner, ssRegSub_eq_gram_inv_quadForm hS y]

end ZSindyGram

section ZSindyTradeoff

variable [Fintype n]

/-- Sparsity-accuracy tradeoff identity when `y ∈ Matrix.colSubspace D` (Appendix D.1, lines
1382–1384, repairing the sign slip `+ λ |S|` in line 1384):
`‖(fullProj D - dictProj D S) y‖² + lam * |S| = ‖y‖² - (⟪y, dictProj D S y⟫_ℝ - lam * |S|)`. -/
theorem zSindy_tradeoff_sq_eq {D : Matrix m n ℝ} {y : EuclideanSpace ℝ m}
    (hy : y ∈ Matrix.colSubspace D) (S : Finset n) (lam : ℝ) :
    ‖(fullProj D - dictProj D S) y‖ ^ 2 + lam * (S.card : ℝ) =
      ‖y‖ ^ 2 - (⟪y, dictProj D S y⟫_ℝ - lam * (S.card : ℝ)) := by
  have hfull : fullProj D y = y := by
    rw [fullProj_def]
    exact (Matrix.colSubspace D).starProjection_eq_self_iff.mpr hy
  rw [sub_apply, hfull, norm_sq_sub_dictProj_eq_sub_inner]
  ring

/-- Pairwise minimization-maximization equivalence for the Z-SINDy sparsity tradeoff (Appendix D.1,
lines 1382–1389). -/
theorem zSindy_tradeoff_le_iff {D : Matrix m n ℝ} {y : EuclideanSpace ℝ m}
    (hy : y ∈ Matrix.colSubspace D) (S₁ S₂ : Finset n) (lam : ℝ) :
    ‖(fullProj D - dictProj D S₁) y‖ ^ 2 + lam * (S₁.card : ℝ) ≤
        ‖(fullProj D - dictProj D S₂) y‖ ^ 2 + lam * (S₂.card : ℝ) ↔
      ⟪y, dictProj D S₂ y⟫_ℝ - lam * (S₂.card : ℝ) ≤
        ⟪y, dictProj D S₁ y⟫_ℝ - lam * (S₁.card : ℝ) := by
  rw [zSindy_tradeoff_sq_eq hy S₁ lam, zSindy_tradeoff_sq_eq hy S₂ lam]
  constructor <;> intro h <;> linarith

end ZSindyTradeoff

end ZSindy

section OmpIdentities

variable {m n : Type*} [Fintype m]

/-- Signed symmetry of the orthogonal residual projector (Appendix D.3, Eq. (D.3)):
`⟪colVec D i, y - dictProj D S y⟫_ℝ = ⟪colVec D i - dictProj D S (colVec D i), y⟫_ℝ`. -/
theorem inner_colVec_sub_dictProj_eq (D : Matrix m n ℝ) (S : Finset n) (i : n)
    (y : EuclideanSpace ℝ m) :
    ⟪colVec D i, y - dictProj D S y⟫_ℝ = ⟪colVec D i - dictProj D S (colVec D i), y⟫_ℝ := by
  rw [inner_sub_right, inner_sub_left, dictProj_def,
    Submodule.inner_starProjection_left_eq_right]

/-- OMP correlation identity (Appendix D.3, Eq. (D.3), line 1414):
`|⟪colVec D i, y - dictProj D S y⟫_ℝ| = |⟪colVec D i - dictProj D S (colVec D i), y⟫_ℝ|`. -/
theorem omp_inner_residual_eq (D : Matrix m n ℝ) (S : Finset n) (i : n)
    (y : EuclideanSpace ℝ m) :
    |⟪colVec D i, y - dictProj D S y⟫_ℝ| = |⟪colVec D i - dictProj D S (colVec D i), y⟫_ℝ| := by
  rw [inner_colVec_sub_dictProj_eq]

section OmpDecidable

variable [DecidableEq n]

/-- Bridge between `itemScore (subDict D (insert i S))` and the projection-difference norm
`‖(dictProj D (insert i S) - dictProj D S) y‖` when `i ∉ S`. -/
theorem itemScore_subDict_insert_mul_norm {D : Matrix m n ℝ} {S : Finset n} {i : n}
    (hi : i ∉ S) {y : EuclideanSpace ℝ m} (hy : y ≠ 0) :
    itemScore (subDict D (insert i S)) ⟨i, Finset.mem_insert_self i S⟩ y * ‖y‖ =
      ‖(dictProj D (insert i S) - dictProj D S) y‖ := by
  let T := insert i S
  let idx : T := ⟨i, Finset.mem_insert_self i S⟩
  have hcol : ∀ (x : n) (hx : x ∈ T), colVec (subDict D T) ⟨x, hx⟩ = colVec D x := by
    intro x hx
    ext r
    simp [T]
  have hfullT : fullProj (subDict D T) = dictProj D T := by
    rw [fullProj_def, dictProj_def]
  have heraseT : dictProj (subDict D T) (Finset.univ \ {idx}) = dictProj D S := by
    rw [dictProj_def, dictProj_def]
    congr 1
    rw [colSubspace_subDict_eq_span, colSubspace_subDict_eq_span]
    congr 1
    ext v
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_singleton, Subtype.exists]
    constructor
    · rintro ⟨x, hxT, hne, rfl⟩
      have hxne : x ≠ i := fun h ↦ hne (Subtype.ext h)
      have hxS : x ∈ S := (Finset.mem_insert.mp hxT).resolve_left hxne
      exact ⟨x, hxS, (hcol x hxT).symm⟩
    · rintro ⟨x, hxS, rfl⟩
      have hxT : x ∈ T := Finset.mem_insert_of_mem hxS
      have hne : (⟨x, hxT⟩ : T) ≠ idx := by
        intro h
        have hx' : x = i := congrArg Subtype.val h
        exact hi (hx' ▸ hxS)
      exact ⟨x, hxT, hne, hcol x hxT⟩
  rw [itemScore_def, dictScore_def, hfullT, heraseT]
  have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  exact div_mul_cancel₀ _ hypos.ne'

/-- OMP residual-correlation identity (Appendix D.3, Eq. (D.4) first line): for `i ∉ S` and
`FullColumnRank (subDict D (insert i S))`, `|⟪colVec D i, y - dictProj D S y⟫_ℝ|` equals
`‖(dictProj D (insert i S) - dictProj D S) y‖ * ‖colVec D i - dictProj D S (colVec D i)‖`. -/
theorem omp_inner_residual_eq_norm_projDiff {D : Matrix m n ℝ} {S : Finset n} {i : n}
    (hi : i ∉ S) (hFull : FullColumnRank (subDict D (insert i S))) (y : EuclideanSpace ℝ m) :
    |⟪colVec D i, y - dictProj D S y⟫_ℝ| =
      ‖(dictProj D (insert i S) - dictProj D S) y‖ *
        ‖colVec D i - dictProj D S (colVec D i)‖ := by
  have herase : (insert i S) \ {i} = S := by
    rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert hi]
  let u : EuclideanSpace ℝ m := colVec D i - dictProj D S (colVec D i)
  let v : EuclideanSpace ℝ m := (dictProj D (insert i S) - dictProj D S) y
  have hpos : 0 < ‖u‖ := by
    have h := norm_sub_dictProj_erase_pos hFull (Finset.mem_insert_self i S)
    simpa [u, herase] using h
  have hv_mem : v ∈ Matrix.colSubspace (subDict D (insert i S)) := by
    dsimp only [v]
    rw [sub_apply]
    refine (Matrix.colSubspace (subDict D (insert i S))).sub_mem ?_ ?_
    · rw [dictProj_def]
      exact Submodule.starProjection_apply_mem _ _
    · refine colSubspace_subDict_mono (Finset.subset_insert i S) ?_
      rw [dictProj_def]
      exact Submodule.starProjection_apply_mem _ _
  have hspan : Matrix.colSubspace (subDict D (insert i S)) =
      (Submodule.span ℝ {colVec D i}) ⊔ Matrix.colSubspace (subDict D S) := by
    rw [colSubspace_subDict_eq_span, colSubspace_subDict_eq_span, Finset.coe_insert,
      Set.image_insert_eq, Submodule.span_insert]
  rcases Submodule.mem_sup.mp (hspan ▸ hv_mem) with ⟨w₁, hw₁, w₂, hw₂, hw_eq⟩
  rcases Submodule.mem_span_singleton.mp hw₁ with ⟨c, rfl⟩
  let z : EuclideanSpace ℝ m := c • dictProj D S (colVec D i) + w₂
  have hz : z ∈ Matrix.colSubspace (subDict D S) := by
    refine (Matrix.colSubspace (subDict D S)).add_mem ?_ hw₂
    refine (Matrix.colSubspace (subDict D S)).smul_mem c ?_
    rw [dictProj_def]
    exact Submodule.starProjection_apply_mem _ _
  have hv_decomp : v = c • u + z := by
    dsimp only [u, z]
    rw [← hw_eq, smul_sub]
    abel
  have hu_orth : ⟪u, z⟫_ℝ = 0 := by
    dsimp only [u]
    rw [dictProj_def]
    exact (Matrix.colSubspace (subDict D S)).starProjection_inner_eq_zero (colVec D i) z hz
  have hv_orth : ⟪v, z⟫_ℝ = 0 := by
    have hz_ins : z ∈ Matrix.colSubspace (subDict D (insert i S)) :=
      colSubspace_subDict_mono (Finset.subset_insert i S) hz
    have h1 : ⟪y - dictProj D S y, z⟫_ℝ = 0 := by
      rw [dictProj_def]
      exact (Matrix.colSubspace (subDict D S)).starProjection_inner_eq_zero y z hz
    have h2 : ⟪y - dictProj D (insert i S) y, z⟫_ℝ = 0 := by
      rw [dictProj_def]
      exact (Matrix.colSubspace (subDict D (insert i S))).starProjection_inner_eq_zero y z hz_ins
    have hv_sub : v = (y - dictProj D S y) - (y - dictProj D (insert i S) y) := by
      dsimp only [v]
      rw [sub_apply]
      abel
    rw [hv_sub, inner_sub_left, h1, h2, sub_self]
  have hz_zero : z = 0 := by
    have hzz : ⟪z, z⟫_ℝ = 0 := by
      have hz_eq : z = v - c • u := by rw [hv_decomp]; abel
      calc ⟪z, z⟫_ℝ = ⟪v - c • u, z⟫_ℝ := by rw [← hz_eq]
        _ = ⟪v, z⟫_ℝ - c * ⟪u, z⟫_ℝ := by rw [inner_sub_left, inner_smul_left]; simp
        _ = 0 := by rw [hv_orth, hu_orth, mul_zero, sub_self]
    exact inner_self_eq_zero.mp hzz
  have hv_eq : v = c • u := by rw [hv_decomp, hz_zero, add_zero]
  have hu_mem : u ∈ Matrix.colSubspace (subDict D (insert i S)) := by
    have hi_mem : colVec D i ∈ Matrix.colSubspace (subDict D (insert i S)) := by
      rw [colSubspace_subDict_eq_span]
      exact Submodule.subset_span ⟨i, Finset.mem_insert_self i S, rfl⟩
    have hP_mem : dictProj D S (colVec D i) ∈ Matrix.colSubspace (subDict D (insert i S)) := by
      refine colSubspace_subDict_mono (Finset.subset_insert i S) ?_
      rw [dictProj_def]
      exact Submodule.starProjection_apply_mem _ _
    exact (Matrix.colSubspace (subDict D (insert i S))).sub_mem hi_mem hP_mem
  have horth_full : ⟪u, y - dictProj D (insert i S) y⟫_ℝ = 0 := by
    rw [real_inner_comm, dictProj_def]
    exact (Matrix.colSubspace (subDict D (insert i S))).starProjection_inner_eq_zero y u hu_mem
  have horth_sub : ⟪u, dictProj D S y⟫_ℝ = 0 := by
    dsimp only [u]
    rw [dictProj_def]
    exact (Matrix.colSubspace (subDict D S)).starProjection_inner_eq_zero (colVec D i) _
      (Submodule.starProjection_apply_mem _ _)
  have huy : ⟪u, y⟫_ℝ = c * ‖u‖ ^ 2 := by
    have hinner_v : ⟪u, v⟫_ℝ = ⟪u, y⟫_ℝ := by
      dsimp only [v]
      rw [sub_apply, inner_sub_right, horth_sub, sub_zero]
      have hy : y = (y - dictProj D (insert i S) y) + dictProj D (insert i S) y :=
        (sub_add_cancel y _).symm
      conv_rhs => rw [hy]
      rw [inner_add_right, horth_full, zero_add]
    rw [← hinner_v, hv_eq, inner_smul_right, real_inner_self_eq_norm_sq]
  have hc : c = ⟪u, y⟫_ℝ / ‖u‖ ^ 2 := (eq_div_iff (sq_pos_of_pos hpos).ne').mpr huy.symm
  rw [omp_inner_residual_eq]
  change |⟪u, y⟫_ℝ| = ‖v‖ * ‖u‖
  rw [hv_eq, hc, norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ‖u‖)]
  field_simp [hpos.ne']

/-- OMP residual-correlation identity via `itemScore` (Appendix D.3, Eq. (D.4) second line):
when `y ≠ 0`, `i ∉ S`, and `FullColumnRank (subDict D (insert i S))`,
`|⟪colVec D i, y - dictProj D S y⟫_ℝ|` equals
`itemScore (subDict D (insert i S)) ⟨i, _⟩ y * ‖y‖ * ‖colVec D i - dictProj D S (colVec D i)‖`. -/
theorem omp_inner_residual_eq_score {D : Matrix m n ℝ} {S : Finset n} {i : n} (hi : i ∉ S)
    (hFull : FullColumnRank (subDict D (insert i S))) {y : EuclideanSpace ℝ m} (hy : y ≠ 0) :
    |⟪colVec D i, y - dictProj D S y⟫_ℝ| =
      itemScore (subDict D (insert i S)) ⟨i, Finset.mem_insert_self i S⟩ y * ‖y‖ *
        ‖colVec D i - dictProj D S (colVec D i)‖ := by
  rw [omp_inner_residual_eq_norm_projDiff hi hFull y, itemScore_subDict_insert_mul_norm hi hy]

/-- Signed block-pseudoinverse coefficient formula (Appendix D.3, Eq. (D.6) signed and
footnote 3 at line 1228): for `i ∉ S` and `FullColumnRank (subDict D (insert i S))`,
`constrainedPinvCoeffs D (insert i S) y i` equals
`⟪colVec D i - dictProj D S (colVec D i), y⟫_ℝ / ‖colVec D i - dictProj D S (colVec D i)‖ ^ 2`. -/
theorem constrainedPinvCoeffs_insert_eq {D : Matrix m n ℝ} {S : Finset n} {i : n} (hi : i ∉ S)
    (hFull : FullColumnRank (subDict D (insert i S))) (y : EuclideanSpace ℝ m) :
    constrainedPinvCoeffs D (insert i S) y i =
      ⟪colVec D i - dictProj D S (colVec D i), y⟫_ℝ /
        ‖colVec D i - dictProj D S (colVec D i)‖ ^ 2 := by
  have herase : (insert i S) \ {i} = S := by
    rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert hi]
  have hdiff := dictProj_sub_erase_eq (D := D) (S := insert i S) (Finset.mem_insert_self i S) y
  rw [herase] at hdiff
  let u : EuclideanSpace ℝ m := colVec D i - dictProj D S (colVec D i)
  have hu_mem : u ∈ Matrix.colSubspace (subDict D (insert i S)) := by
    have hi_mem : colVec D i ∈ Matrix.colSubspace (subDict D (insert i S)) := by
      rw [colSubspace_subDict_eq_span]
      exact Submodule.subset_span ⟨i, Finset.mem_insert_self i S, rfl⟩
    have hP_mem : dictProj D S (colVec D i) ∈ Matrix.colSubspace (subDict D (insert i S)) := by
      refine colSubspace_subDict_mono (Finset.subset_insert i S) ?_
      rw [dictProj_def]
      exact Submodule.starProjection_apply_mem _ _
    exact (Matrix.colSubspace (subDict D (insert i S))).sub_mem hi_mem hP_mem
  have horth_full : ⟪u, y - dictProj D (insert i S) y⟫_ℝ = 0 := by
    rw [real_inner_comm, dictProj_def]
    exact (Matrix.colSubspace (subDict D (insert i S))).starProjection_inner_eq_zero y u hu_mem
  have horth_sub : ⟪u, dictProj D S y⟫_ℝ = 0 := by
    dsimp only [u]
    rw [dictProj_def]
    exact (Matrix.colSubspace (subDict D S)).starProjection_inner_eq_zero (colVec D i) _
      (Submodule.starProjection_apply_mem _ _)
  have hinner_lhs : ⟪u, (dictProj D (insert i S) - dictProj D S) y⟫_ℝ = ⟪u, y⟫_ℝ := by
    rw [sub_apply, inner_sub_right, horth_sub, sub_zero]
    have hy : y = (y - dictProj D (insert i S) y) + dictProj D (insert i S) y :=
      (sub_add_cancel y _).symm
    conv_rhs => rw [hy]
    rw [inner_add_right, horth_full, zero_add]
  have hinner_rhs :
      ⟪u, constrainedPinvCoeffs D (insert i S) y i • u⟫_ℝ =
        constrainedPinvCoeffs D (insert i S) y i * ‖u‖ ^ 2 := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
  have hpos : 0 < ‖u‖ := by
    have h := norm_sub_dictProj_erase_pos hFull (Finset.mem_insert_self i S)
    simpa [u, herase] using h
  have hsq_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos hpos
  have heq := congrArg (fun v : EuclideanSpace ℝ m ↦ ⟪u, v⟫_ℝ) hdiff
  change ⟪u, (dictProj D (insert i S) - dictProj D S) y⟫_ℝ =
    ⟪u, constrainedPinvCoeffs D (insert i S) y i • u⟫_ℝ at heq
  rw [hinner_lhs, hinner_rhs] at heq
  exact (eq_div_iff hsq_pos.ne').mpr heq.symm

/-- OMP projection-ratio formula (Appendix D.3, Eq. (D.7) left equality): for `i ∉ S` and
`FullColumnRank (subDict D (insert i S))`,
`‖(dictProj D (insert i S) - dictProj D S) y‖ / ‖colVec D i - dictProj D S (colVec D i)‖`
equals `|constrainedPinvCoeffs D (insert i S) y i|`. -/
theorem omp_abs_coeff_eq_score_div {D : Matrix m n ℝ} {S : Finset n} {i : n} (hi : i ∉ S)
    (hFull : FullColumnRank (subDict D (insert i S))) (y : EuclideanSpace ℝ m) :
    ‖(dictProj D (insert i S) - dictProj D S) y‖ /
        ‖colVec D i - dictProj D S (colVec D i)‖ =
      |constrainedPinvCoeffs D (insert i S) y i| := by
  have herase : (insert i S) \ {i} = S := by
    rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert hi]
  have h := abs_constrainedPinvCoeffs_eq hFull (Finset.mem_insert_self i S) y
  rw [herase] at h
  exact h.symm

/-- OMP absolute-coefficient formula (Appendix D.3, Eq. (D.7) right equality):
`|constrainedPinvCoeffs D (insert i S) y i|` equals
`|⟪colVec D i - dictProj D S (colVec D i), y⟫_ℝ| / ‖colVec D i - dictProj D S (colVec D i)‖ ^ 2`.
-/
theorem omp_abs_coeff_eq_abs_inner_div {D : Matrix m n ℝ} {S : Finset n} {i : n} (hi : i ∉ S)
    (hFull : FullColumnRank (subDict D (insert i S))) (y : EuclideanSpace ℝ m) :
    |constrainedPinvCoeffs D (insert i S) y i| =
      |⟪colVec D i - dictProj D S (colVec D i), y⟫_ℝ| /
        ‖colVec D i - dictProj D S (colVec D i)‖ ^ 2 := by
  rw [constrainedPinvCoeffs_insert_eq hi hFull y, abs_div,
    abs_of_nonneg (sq_nonneg ‖colVec D i - dictProj D S (colVec D i)‖)]

/-- OMP score-to-coefficient formula (Appendix D.3, Eq. (D.7) with `itemScore` when `y ≠ 0`):
`itemScore (subDict D (insert i S)) ⟨i, _⟩ y * ‖y‖ / ‖colVec D i - dictProj D S (colVec D i)‖`
equals `|constrainedPinvCoeffs D (insert i S) y i|`. -/
theorem omp_abs_coeff_eq_itemScore_mul {D : Matrix m n ℝ} {S : Finset n} {i : n} (hi : i ∉ S)
    (hFull : FullColumnRank (subDict D (insert i S))) {y : EuclideanSpace ℝ m} (hy : y ≠ 0) :
    itemScore (subDict D (insert i S)) ⟨i, Finset.mem_insert_self i S⟩ y * ‖y‖ /
        ‖colVec D i - dictProj D S (colVec D i)‖ =
      |constrainedPinvCoeffs D (insert i S) y i| := by
  rw [itemScore_subDict_insert_mul_norm hi hy, omp_abs_coeff_eq_score_div hi hFull y]

end OmpDecidable

section OmpFintype

variable [Fintype n] [DecidableEq n]

/-- Residual projection characterization for an OMP run (Appendix D.3, lines 1409–1415): for every
`r < k`, `R (r + 1) = y - dictProj D (S (r + 1)) y`. -/
theorem IsOmpRun.residual_eq {D : Matrix m n ℝ} {y : EuclideanSpace ℝ m} {k : ℕ}
    {γ : ℕ → n} {S : ℕ → Finset n} {x : ℕ → (n → ℝ)} {R : ℕ → EuclideanSpace ℝ m}
    (hrun : IsOmpRun D y k γ S x R) {r : ℕ} (hr : r < k) :
    R (r + 1) = y - dictProj D (S (r + 1)) y := by
  rw [hrun.step_res r hr]
  have hsol := (isConstrainedLsSol_iff_dictProj D y (S (r + 1)) (x (r + 1))).mp
    (hrun.step_ls r hr)
  rw [hsol.2]

/-- Residual projection characterization for an OMP run for every `r ≤ k`. -/
theorem IsOmpRun.residual_eq_of_le {D : Matrix m n ℝ} {y : EuclideanSpace ℝ m} {k : ℕ}
    {γ : ℕ → n} {S : ℕ → Finset n} {x : ℕ → (n → ℝ)} {R : ℕ → EuclideanSpace ℝ m}
    (hrun : IsOmpRun D y k γ S x R) : ∀ {r : ℕ}, r ≤ k → R r = y - dictProj D (S r) y := by
  intro r hr
  cases r with
  | zero => rw [hrun.init_res, hrun.init_set, dictProj_empty, zero_apply, sub_zero]
  | succ r => exact hrun.residual_eq (Nat.lt_of_succ_le hr)

/-- OMP correlation-score identity along any valid `IsOmpRun` (Appendix D.3, Eqs. (D.3)–(D.4)): at
every step `r < k`, for every candidate `i ∉ S r`, `|⟪colVec D i, R r⟫_ℝ|` equals
`itemScore (subDict D (insert i (S r))) ⟨i, _⟩ y * ‖y‖ *`
`‖colVec D i - dictProj D (S r) (colVec D i)‖`
whenever `FullColumnRank (subDict D (insert i (S r)))` and `y ≠ 0`. -/
theorem IsOmpRun.inner_residual_eq_score {D : Matrix m n ℝ} {y : EuclideanSpace ℝ m} {k : ℕ}
    {γ : ℕ → n} {S : ℕ → Finset n} {x : ℕ → (n → ℝ)} {R : ℕ → EuclideanSpace ℝ m}
    (hrun : IsOmpRun D y k γ S x R) {r : ℕ} (hr : r < k) {i : n} (hi : i ∉ S r)
    (hFull : FullColumnRank (subDict D (insert i (S r)))) (hy : y ≠ 0) :
    |⟪colVec D i, R r⟫_ℝ| =
      itemScore (subDict D (insert i (S r))) ⟨i, Finset.mem_insert_self i (S r)⟩ y * ‖y‖ *
        ‖colVec D i - dictProj D (S r) (colVec D i)‖ := by
  rw [hrun.residual_eq_of_le hr.le]
  exact omp_inner_residual_eq_score hi hFull hy

end OmpFintype

end OmpIdentities

end Papers.arxiv_2512_14404
