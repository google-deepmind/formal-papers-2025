module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kazimierz Chomicz, Miłosz Płatek, Konstanty Smolira, Dylan Wyrzykowski, "A Family of Eight-Point
Conics Associated with the Cyclic Quadrilateral", arXiv:2511.13298 (v1),
https://arxiv.org/abs/2511.13298. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2511_13298.Defs
public import Papers.arxiv_2511_13298.ProjectivePrelims

/-!
# Isogonal Conjugates of the Perpendicular Bisector (Lemma 2.7)

Formalization of **Lemma 2.7** from `arXiv:2511.13298v1`
(`A_Family_of_Eight-Point_Conics_arXiv.tex`):

* Barycentric and Cartesian equations of the perpendicular bisector of `BC` and its isogonal
  conjugate $\mathcal{H}_1$ with respect to $\triangle BCD$ (`perpBisectorBaryCoeffs`,
  `perpBisectorIsogonalMatrix`, `mem_baryLine_perpBisectorBaryCoeffs_iff`).
* Projective isogonal conjugate of a circumconic of $BC$ with respect to $\triangle ABC$
  (`isogonalConicBaryMatrix`, `isogonalConicMatrix`, `isogonalConicMatrix_isSymm`).
* **Lemma 2.7**: For four distinct points $A, B, C, D$ on a circle (in general
  position `dist D B ≠ dist D C` and `¬ IsAffineOnConic H₁ A`), both $\mathcal{H}_1$ and its
  isogonal conjugate $\mathcal{H}_2$ with respect to $\triangle ABC$ are rectangular hyperbolas
  whose unique center is `midpoint ℝ B C` (`perpBisector_isogonal_rectangularHyperbolas`).

## Source correspondence
* `A_Family_of_Eight-Point_Conics_arXiv.tex` (`arXiv:2511.13298v1`),
  Section 2.2, Lemma 2.7.

## Formalization Notes
None.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2511_13298

open EuclideanGeometry Matrix

local notation "P2" => EuclideanSpace ℝ (Fin 2)
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ

/-! ### Complex Conic Helpers and Similarity Scaling -/

section ComplexConicHelpers
private lemma vec3_zero {α : Type*} (a b c : α) : ![a, b, c] (0 : Fin 3) = a := rfl
private lemma vec3_one {α : Type*} (a b c : α) : ![a, b, c] (1 : Fin 3) = b := rfl
private lemma vec3_two {α : Type*} (a b c : α) : ![a, b, c] (2 : Fin 3) = c := rfl

private lemma ne_zero_unit {z : ℂ} (hz : ‖z‖ = 1) : z ≠ 0 :=
  norm_ne_zero_iff.mp (hz ▸ one_ne_zero)

private lemma star_eq_inv_unit {z : ℂ} (hz : ‖z‖ = 1) : star z = z⁻¹ := by
  have hmul : z * star z = 1 := by simpa [Complex.normSq_eq_norm_sq, hz] using Complex.mul_conj z
  exact mul_left_cancel₀ (ne_zero_unit hz) (hmul.trans (mul_inv_cancel₀ (ne_zero_unit hz)).symm)

private lemma add_star_eq_two_re (w : ℂ) : w + star w = 2 * (w.re : ℂ) := by
  apply Complex.ext <;> simp [two_mul]

private lemma conicEval_complexConicMatrix (α β : ℂ) (δ : ℝ) (z : ℂ) :
    dotProduct (affineToProj (complexToEuc z))
      ((complexConicMatrix α β 0 δ).mulVec (affineToProj (complexToEuc z))) =
      (α * z ^ 2 + β * z).re + δ := by
  simp only [complexConicMatrix_def, affineToProj_def, complexToEuc_def, mulVec, dotProduct,
    Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val, add_zero, Complex.add_re,
    Complex.mul_re, sq, Complex.mul_im]; ring

private lemma two_mul_conicEval_complexConicMatrix (α β : ℂ) (δ : ℝ) (z : ℂ) :
    2 * ((dotProduct (affineToProj (complexToEuc z))
      ((complexConicMatrix α β 0 δ).mulVec (affineToProj (complexToEuc z))) : ℝ) : ℂ) =
      α * z ^ 2 + β * z + star α * star z ^ 2 + star β * star z + 2 * (δ : ℂ) := by
  rw [conicEval_complexConicMatrix]
  have hconj := add_star_eq_two_re (α * z ^ 2 + β * z)
  simp only [star_add, star_mul, star_pow] at hconj
  calc 2 * (((α * z ^ 2 + β * z).re + δ : ℝ) : ℂ)
      = 2 * ((α * z ^ 2 + β * z).re : ℂ) + 2 * (δ : ℂ) := by push_cast; ring
    _ = α * z ^ 2 + β * z + star α * star z ^ 2 + star β * star z + 2 * (δ : ℂ) := by
          rw [← hconj]; ring

private lemma complexConicMatrix_re_eq_zero_iff (α β : ℂ) (δ : ℝ) (z : ℂ) :
    IsAffineOnConic (complexConicMatrix α β 0 δ) (complexToEuc z) ↔
      α * z ^ 2 + β * z + star α * star z ^ 2 + star β * star z + 2 * (δ : ℂ) = 0 := by
  rw [isAffineOnConic_iff, isOnConic_iff, ← two_mul_conicEval_complexConicMatrix]
  refine ⟨fun h ↦ by rw [h, Complex.ofReal_zero, mul_zero], fun h ↦ ?_⟩
  have hR : 2 * dotProduct (affineToProj (complexToEuc z))
      ((complexConicMatrix α β 0 δ).mulVec (affineToProj (complexToEuc z))) = 0 := by
    exact_mod_cast h
  linarith

private lemma unit_isAffineOnConic_complexConicMatrix_iff {α β : ℂ} {δ : ℝ} {z : ℂ}
    (hz : ‖z‖ = 1) :
    IsAffineOnConic (complexConicMatrix α β 0 δ) (complexToEuc z) ↔
      α * z ^ 4 + β * z ^ 3 + 2 * (δ : ℂ) * z ^ 2 + star β * z + star α = 0 := by
  rw [complexConicMatrix_re_eq_zero_iff, star_eq_inv_unit hz]
  have hz0 := ne_zero_unit hz
  have hfac : α * z ^ 4 + β * z ^ 3 + 2 * (δ : ℂ) * z ^ 2 + star β * z + star α =
      z ^ 2 * (α * z ^ 2 + β * z + star α * z⁻¹ ^ 2 + star β * z⁻¹ + 2 * (δ : ℂ)) := by
    field_simp [hz0]; ring
  rw [hfac, mul_eq_zero, or_iff_right (pow_ne_zero 2 hz0)]

private lemma eq_complexConicMatrix_of_isRectangularHyperbola {M : M3}
    (hM : IsRectangularHyperbolaMatrix M) :
    ∃ (α β : ℂ) (δ : ℝ), α ≠ 0 ∧ M = complexConicMatrix α β 0 δ := by
  have hM' := isRectangularHyperbolaMatrix_iff.mp hM
  let α : ℂ := ⟨M 0 0, -M 0 1⟩; let β : ℂ := ⟨2 * M 0 2, -2 * M 1 2⟩; let δ : ℝ := M 2 2
  have hs01 : M 1 0 = M 0 1 := congrFun (congrFun hM'.1 0) 1
  have hs02 : M 2 0 = M 0 2 := congrFun (congrFun hM'.1 0) 2
  have hs12 : M 2 1 = M 1 2 := congrFun (congrFun hM'.1 1) 2
  have hEq : M = complexConicMatrix α β 0 δ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [α, β, δ, complexConicMatrix_def, hs01, hs02, hs12,
        (by linarith [hM'.2.1] : M 1 1 = -M 0 0)]
  exact ⟨α, β, δ, ((isRectangularHyperbolaMatrix_complexConicMatrix_iff α β 0 δ).mp
    (hEq ▸ hM)).2, hEq⟩

private lemma isSymm_conj (A S : M3) (hS : S.IsSymm) : (Aᵀ * S * A).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose,
    hS.eq, Matrix.mul_assoc]

private lemma isRectangularHyperbolaMatrix_smul {M : M3}
    (hM : IsRectangularHyperbolaMatrix M) {c : ℝ} (hc : c ≠ 0) :
    IsRectangularHyperbolaMatrix (c • M) := by
  have hM' := isRectangularHyperbolaMatrix_iff.mp hM
  rw [isRectangularHyperbolaMatrix_iff]
  refine ⟨by rw [Matrix.IsSymm, Matrix.transpose_smul, hM'.1.eq],
    by simp only [Matrix.smul_apply, smul_eq_mul]; linear_combination c * hM'.2.1, ?_⟩
  simp only [Matrix.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, hc, false_or]; exact hM'.2.2

private lemma isConicCenter_smul_iff {M : M3} {p : P2} {c : ℝ} (hc : c ≠ 0) :
    IsConicCenter (c • M) p ↔ IsConicCenter M p := by
  rw [isConicCenter_iff, isConicCenter_iff]; simp only [Matrix.smul_apply, smul_eq_mul]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(mul_eq_zero.mp (by linear_combination h1)).resolve_left hc,
      (mul_eq_zero.mp (by linear_combination h2)).resolve_left hc⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linear_combination c * h1, by linear_combination c * h2⟩⟩

private lemma simNormalize_neg_inv_eq_simDenormalize (O : P2) {R : ℝ} (hR : R ≠ 0) (q : P2) :
    simNormalize (-R⁻¹ • O) R⁻¹ q = simDenormalize O R q := by
  rw [simNormalize_def, simDenormalize_def, inv_inv]
  calc R • (q - -R⁻¹ • O) = R • q + (R * R⁻¹) • O := by module
    _ = R • q + O := by rw [mul_inv_cancel₀ hR, one_smul]

private noncomputable def conicPushforwardSim (O : P2) (R : ℝ) (M : M3) : M3 :=
  conicPullbackSim (-R⁻¹ • O) R⁻¹ M

private lemma isAffineOnConic_conicPushforwardSim_iff (O : P2) {R : ℝ} (hR : R ≠ 0)
    (M : M3) (q : P2) :
    IsAffineOnConic (conicPushforwardSim O R M) q ↔ IsAffineOnConic M (simDenormalize O R q) := by
  rw [conicPushforwardSim, isAffineOnConic_conicPullbackSim_iff,
    simNormalize_neg_inv_eq_simDenormalize O hR]

private lemma isRectangularHyperbolaMatrix_conicPushforwardSim (O : P2) {R : ℝ} (hR : R ≠ 0)
    {M : M3} (hM : IsRectangularHyperbolaMatrix M) :
    IsRectangularHyperbolaMatrix (conicPushforwardSim O R M) :=
  isRectangularHyperbolaMatrix_conicPullbackSim (-R⁻¹ • O) (inv_ne_zero hR) hM

private lemma vec3_eq_linComb_affineToProj (v : Fin 3 → ℝ) :
    v = v 0 • affineToProj !₂[1, 0] + v 1 • affineToProj !₂[0, 1] +
      (v 2 - v 0 - v 1) • affineToProj 0 := by
  ext i; fin_cases i <;> simp [affineToProj_def]

private lemma simNormalizeMatrix_inv_mulVec (O : P2) {R : ℝ} (hR : R ≠ 0) (v : Fin 3 → ℝ) :
    (simNormalizeMatrix (-R⁻¹ • O) R⁻¹).mulVec ((simNormalizeMatrix O R).mulVec v) = v := by
  have hpt (p : P2) : (simNormalizeMatrix (-R⁻¹ • O) R⁻¹).mulVec
      ((simNormalizeMatrix O R).mulVec (affineToProj p)) = affineToProj p := by
    rw [simNormalizeMatrix_mulVec_affineToProj, simNormalizeMatrix_mulVec_affineToProj,
      simNormalize_neg_inv_eq_simDenormalize O hR, simDenormalize_simNormalize O hR]
  conv_lhs => rw [vec3_eq_linComb_affineToProj v]
  simp only [mulVec_add, mulVec_smul, hpt]; exact (vec3_eq_linComb_affineToProj v).symm

private lemma mat3_entry_eq_dotProduct (A : M3) (i j : Fin 3) :
    A i j = dotProduct (Pi.single i 1) (A.mulVec (Pi.single j 1)) := by
  fin_cases i <;> fin_cases j <;> simp [mulVec, dotProduct, Fin.sum_univ_three]

private lemma conicPullbackSim_conicPushforwardSim (O : P2) {R : ℝ} (hR : R ≠ 0) (M : M3) :
    conicPullbackSim O R (conicPushforwardSim O R M) = M := by
  ext i j
  rw [mat3_entry_eq_dotProduct (conicPullbackSim O R _) i j, mat3_entry_eq_dotProduct M i j]
  simp only [conicPullbackSim_def, conicPushforwardSim, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose, simNormalizeMatrix_inv_mulVec O hR]

private lemma dotProduct_mulVec_conj (S M : M3) (v : Fin 3 → ℝ) :
    dotProduct (S.mulVec v) (M.mulVec (S.mulVec v)) =
      dotProduct v ((Sᵀ * M * S).mulVec v) := by
  simp only [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

private lemma baryPoint_baryToProj_eq_self {A B C : P2} (h : AffineIndependent ℝ ![A, B, C])
    (X : P2) :
    baryPoint A B C (baryToProj h X 0) (baryToProj h X 1) (baryToProj h X 2) = X := by
  simp only [baryToProj_apply]; exact baryPoint_orthBaryCoord_eq_self h X

private lemma symm_mat3_eq_of_quad_basis {B B' : M3} (hB : B.IsSymm) (hB' : B'.IsSymm)
    (h00 : dotProduct ![1, 0, 0] (B.mulVec ![1, 0, 0]) =
      dotProduct ![1, 0, 0] (B'.mulVec ![1, 0, 0]))
    (h11 : dotProduct ![0, 1, 0] (B.mulVec ![0, 1, 0]) =
      dotProduct ![0, 1, 0] (B'.mulVec ![0, 1, 0]))
    (h22 : dotProduct ![0, 0, 1] (B.mulVec ![0, 0, 1]) =
      dotProduct ![0, 0, 1] (B'.mulVec ![0, 0, 1]))
    (h01 : dotProduct ![1, 1, 0] (B.mulVec ![1, 1, 0]) =
      dotProduct ![1, 1, 0] (B'.mulVec ![1, 1, 0]))
    (h02 : dotProduct ![1, 0, 1] (B.mulVec ![1, 0, 1]) =
      dotProduct ![1, 0, 1] (B'.mulVec ![1, 0, 1]))
    (h12 : dotProduct ![0, 1, 1] (B.mulVec ![0, 1, 1]) =
      dotProduct ![0, 1, 1] (B'.mulVec ![0, 1, 1])) : B = B' := by
  have hs : ∀ i j, B j i = B i j := fun i j ↦ congrFun (congrFun hB i) j
  have hs' : ∀ i j, B' j i = B' i j := fun i j ↦ congrFun (congrFun hB' i) j
  simp only [mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val, hs 0 1, hs 0 2, hs 1 2,
    hs' 0 1, hs' 0 2, hs' 1 2] at h00 h11 h22 h01 h02 h12
  ext i j; fin_cases i <;> fin_cases j <;> dsimp <;>
    linarith [hs 0 1, hs 0 2, hs 1 2, hs' 0 1, hs' 0 2, hs' 1 2]

private lemma circumconicMatrix_eq_smul_iff {u v w u' v' w' r : ℝ} :
    circumconicMatrix u v w = r • circumconicMatrix u' v' w' ↔
      u = r * u' ∧ v = r * v' ∧ w = r * w' := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨hu, hv, hw⟩ ↦ ?_⟩
  · simpa [circumconicMatrix_def] using congrFun (congrFun h 1) 2
  · simpa [circumconicMatrix_def] using congrFun (congrFun h 0) 2
  · simpa [circumconicMatrix_def] using congrFun (congrFun h 0) 1
  · ext i j; fin_cases i <;> fin_cases j <;> simp [circumconicMatrix_def, hu, hv, hw]

private lemma circumconicMatrix_quad_midpoints (u v w : ℝ) :
    dotProduct ![1, 1, 0] ((circumconicMatrix u v w).mulVec ![1, 1, 0]) = 2 * w ∧
      dotProduct ![1, 0, 1] ((circumconicMatrix u v w).mulVec ![1, 0, 1]) = 2 * v ∧
      dotProduct ![0, 1, 1] ((circumconicMatrix u v w).mulVec ![0, 1, 1]) = 2 * u := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp [circumconicMatrix_def, mulVec, dotProduct, Fin.sum_univ_three]; ring)


private lemma norm_eucToComplex_simNormalize (O : P2) {R : ℝ} (hR : 0 < R) {P : P2}
    (hP : dist P O = R) : ‖eucToComplex (simNormalize O R P)‖ = 1 := by
  rw [norm_eucToComplex, norm_simNormalize_eq_one O hR hP]

private lemma eucToComplex_simNormalize_ne (O : P2) {R : ℝ} (hR : R ≠ 0) {X Y : P2} (hXY : X ≠ Y) :
    eucToComplex (simNormalize O R X) ≠ eucToComplex (simNormalize O R Y) :=
  fun h ↦ hXY (simNormalize_injective O hR (eucToComplex_injective h))

private lemma unit_alpha_props {w : ℂ} (hw_norm : ‖w‖ = 1) :
    let α := if w = -1 then Complex.I else 1 + star w
    α ≠ 0 ∧ star α = w * α := by
  intro α; have hw0 := ne_zero_unit hw_norm; dsimp only [α]; split_ifs with hw
  · refine ⟨Complex.I_ne_zero, ?_⟩; simp only [RCLike.star_def, Complex.conj_I]; rw [hw]; ring
  · refine ⟨fun h0 ↦ hw ?_, ?_⟩
    · rw [star_eq_inv_unit hw_norm] at h0
      have h1 : w * (1 + w⁻¹) = 0 := by rw [h0, mul_zero]
      field_simp [hw0] at h1; linear_combination h1
    · rw [star_add, star_one, star_star, star_eq_inv_unit hw_norm]; field_simp [hw0]; ring


end ComplexConicHelpers

/-! ### Lemma 2.7: Isogonal Conjugates of the Perpendicular Bisector -/

section PerpendicularBisectorIsogonals

/-- Homogeneous barycentric line coefficients `[u, v, w]` of the perpendicular bisector of `BC`
with respect to `(B, C, D)`. -/
noncomputable def perpBisectorBaryCoeffs (B C D : P2) : Fin 3 → ℝ :=
  ![-‖B -ᵥ C‖ ^ 2, ‖B -ᵥ C‖ ^ 2, ‖D -ᵥ B‖ ^ 2 - ‖D -ᵥ C‖ ^ 2]

/-- Definitional unfolding of `perpBisectorBaryCoeffs`. -/
theorem perpBisectorBaryCoeffs_def (B C D : P2) :
    perpBisectorBaryCoeffs B C D =
      ![-‖B -ᵥ C‖ ^ 2, ‖B -ᵥ C‖ ^ 2, ‖D -ᵥ B‖ ^ 2 - ‖D -ᵥ C‖ ^ 2] := by rfl

@[simp, grind =] theorem perpBisectorBaryCoeffs_zero (B C D : P2) :
    perpBisectorBaryCoeffs B C D 0 = -‖B -ᵥ C‖ ^ 2 := by rfl

@[simp, grind =] theorem perpBisectorBaryCoeffs_one (B C D : P2) :
    perpBisectorBaryCoeffs B C D 1 = ‖B -ᵥ C‖ ^ 2 := by rfl

@[simp, grind =] theorem perpBisectorBaryCoeffs_two (B C D : P2) :
    perpBisectorBaryCoeffs B C D 2 = ‖D -ᵥ B‖ ^ 2 - ‖D -ᵥ C‖ ^ 2 := by rfl

/-- Symmetric $3 \times 3$ matrix of the circumconic of $\triangle BCD$ obtained as the isogonal
conjugate of the perpendicular bisector of `BC` with respect to $\triangle BCD$. -/
noncomputable def perpBisectorIsogonalMatrix (B C D : P2) : M3 :=
  let u := perpBisectorBaryCoeffs B C D
  ((baryToAffineMatrix B C D)⁻¹)ᵀ *
    circumconicMatrix (u 0 * ‖C -ᵥ D‖ ^ 2) (u 1 * ‖D -ᵥ B‖ ^ 2) (u 2 * ‖B -ᵥ C‖ ^ 2) *
    (baryToAffineMatrix B C D)⁻¹

/-- Definitional unfolding of `perpBisectorIsogonalMatrix`. -/
theorem perpBisectorIsogonalMatrix_def (B C D : P2) :
    perpBisectorIsogonalMatrix B C D =
      let u := perpBisectorBaryCoeffs B C D
      ((baryToAffineMatrix B C D)⁻¹)ᵀ *
        circumconicMatrix (u 0 * ‖C -ᵥ D‖ ^ 2) (u 1 * ‖D -ᵥ B‖ ^ 2) (u 2 * ‖B -ᵥ C‖ ^ 2) *
        (baryToAffineMatrix B C D)⁻¹ := by rfl

/-- Barycentric $3 \times 3$ conic matrix of the projective isogonal conjugate with respect to
$\triangle ABC$ of a conic `M_bary` passing through `B` and `C`. -/
noncomputable def isogonalConicBaryMatrix (A B C : P2) (M_bary : M3) : M3 :=
  let a₂ := ‖B -ᵥ C‖ ^ 2
  let b₂ := ‖C -ᵥ A‖ ^ 2
  let c₂ := ‖A -ᵥ B‖ ^ 2
  Matrix.of
    ![![2 * M_bary 1 2 * b₂ * c₂, M_bary 0 2 * a₂ * c₂, M_bary 0 1 * a₂ * b₂],
      ![M_bary 0 2 * a₂ * c₂, 0, M_bary 0 0 * a₂ ^ 2 / 2],
      ![M_bary 0 1 * a₂ * b₂, M_bary 0 0 * a₂ ^ 2 / 2, 0]]

/-- Definitional unfolding of `isogonalConicBaryMatrix`. -/
theorem isogonalConicBaryMatrix_def (A B C : P2) (M_bary : M3) :
    isogonalConicBaryMatrix A B C M_bary =
      let a₂ := ‖B -ᵥ C‖ ^ 2
      let b₂ := ‖C -ᵥ A‖ ^ 2
      let c₂ := ‖A -ᵥ B‖ ^ 2
      Matrix.of
        ![![2 * M_bary 1 2 * b₂ * c₂, M_bary 0 2 * a₂ * c₂, M_bary 0 1 * a₂ * b₂],
          ![M_bary 0 2 * a₂ * c₂, 0, M_bary 0 0 * a₂ ^ 2 / 2],
          ![M_bary 0 1 * a₂ * b₂, M_bary 0 0 * a₂ ^ 2 / 2, 0]] := by rfl

/-- Cartesian symmetric $3 \times 3$ conic matrix of the projective isogonal conjugate with respect
to $\triangle ABC$ of a planar conic `M` passing through `B` and `C`. -/
noncomputable def isogonalConicMatrix (A B C : P2) (M : M3) : M3 :=
  ((baryToAffineMatrix A B C)⁻¹)ᵀ *
    isogonalConicBaryMatrix A B C
      ((baryToAffineMatrix A B C)ᵀ * M * baryToAffineMatrix A B C) *
    (baryToAffineMatrix A B C)⁻¹

/-- Definitional unfolding of `isogonalConicMatrix`. -/
theorem isogonalConicMatrix_def (A B C : P2) (M : M3) :
    isogonalConicMatrix A B C M =
      ((baryToAffineMatrix A B C)⁻¹)ᵀ *
        isogonalConicBaryMatrix A B C
          ((baryToAffineMatrix A B C)ᵀ * M * baryToAffineMatrix A B C) *
        (baryToAffineMatrix A B C)⁻¹ := by rfl

/-- Symmetry of `isogonalConicMatrix`. -/
theorem isogonalConicMatrix_isSymm (A B C : P2) (M : M3) :
    (isogonalConicMatrix A B C M).IsSymm := by
  refine isSymm_conj _ _ ?_; ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma isogonalConicMatrix_smul (A B C : P2) (r : ℝ) (M : M3) :
    isogonalConicMatrix A B C (r • M) = r • isogonalConicMatrix A B C M := by
  have hb : isogonalConicBaryMatrix A B C
      (r • ((baryToAffineMatrix A B C)ᵀ * M * baryToAffineMatrix A B C)) =
      r • isogonalConicBaryMatrix A B C
        ((baryToAffineMatrix A B C)ᵀ * M * baryToAffineMatrix A B C) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [isogonalConicBaryMatrix_def] <;> ring
  rw [isogonalConicMatrix_def, isogonalConicMatrix_def, Matrix.mul_smul, Matrix.smul_mul, hb,
    Matrix.mul_smul, Matrix.smul_mul]

/-- Incidence on the barycentric perpendicular bisector line of `BC` is equivalent to
equidistance from `B` and `C`. -/
theorem mem_baryLine_perpBisectorBaryCoeffs_iff {B C D : P2}
    (hBCD : AffineIndependent ℝ ![B, C, D]) (X : P2) :
    let u := perpBisectorBaryCoeffs B C D
    X ∈ baryLine hBCD (u 0) (u 1) (u 2) ↔ dist X B = dist X C := by
  intro u
  have hsum0 : baryToProj hBCD X 0 + baryToProj hBCD X 1 + baryToProj hBCD X 2 = 1 := by
    simpa only [Fin.sum_univ_three, add_assoc] using sum_baryToProj hBCD X
  have hX0 : X = baryPoint B C D (baryToProj hBCD X 0) (baryToProj hBCD X 1)
      (baryToProj hBCD X 2) := (baryPoint_baryToProj_eq_self hBCD X).symm
  generalize baryToProj hBCD X 0 = x, baryToProj hBCD X 1 = y, baryToProj hBCD X 2 = z
    at hsum0 hX0 ⊢
  have hdB : dist X B ^ 2 = -(dist C D ^ 2 * y * z + dist D B ^ 2 * z * (x - 1) +
      dist B C ^ 2 * (x - 1) * y) := by
    have h1 := dist_baryPoint_sq_of_sum_eq_one B C D hsum0 (by norm_num : (1 : ℝ) + 0 + 0 = 1)
    rw [baryPoint_one_zero_zero, ← hX0] at h1; simpa only [sub_zero] using h1
  have hdC : dist X C ^ 2 = -(dist C D ^ 2 * (y - 1) * z + dist D B ^ 2 * z * x +
      dist B C ^ 2 * x * (y - 1)) := by
    have h1 := dist_baryPoint_sq_of_sum_eq_one B C D hsum0 (by norm_num : (0 : ℝ) + 1 + 0 = 1)
    rw [baryPoint_zero_one_zero, ← hX0] at h1; simpa only [sub_zero] using h1
  have hdiff : dist X B ^ 2 - dist X C ^ 2 = u 0 * x + u 1 * y + u 2 * z := by
    rw [hdB, hdC]; simp only [u, perpBisectorBaryCoeffs_zero, perpBisectorBaryCoeffs_one,
      perpBisectorBaryCoeffs_two, ← dist_eq_norm_vsub P2, dist_comm D C]; ring
  rw [show X ∈ baryLine hBCD (u 0) (u 1) (u 2) ↔ u 0 * x + u 1 * y + u 2 * z = 0 by
      rw [hX0]; exact baryPoint_mem_baryLine_iff hBCD (hsum0 ▸ one_ne_zero) (u 0) (u 1) (u 2),
    ← hdiff, sub_eq_zero, sq_eq_sq₀ dist_nonneg dist_nonneg]

private lemma baryConj_mulVec_baryToProj {A B C : P2} (hABC : AffineIndependent ℝ ![A, B, C])
    (N_bary : M3) (X : P2) :
    dotProduct (affineToProj X)
      ((((baryToAffineMatrix A B C)⁻¹)ᵀ * N_bary * (baryToAffineMatrix A B C)⁻¹).mulVec
        (affineToProj X)) =
      dotProduct (baryToProj hABC X) (N_bary.mulVec (baryToProj hABC X)) := by
  have hinv : (baryToAffineMatrix A B C)⁻¹ * baryToAffineMatrix A B C = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (baryToAffineMatrix_det_ne_zero hABC))
  have hconj : (baryToAffineMatrix A B C)ᵀ *
      (((baryToAffineMatrix A B C)⁻¹)ᵀ * N_bary * (baryToAffineMatrix A B C)⁻¹) *
      baryToAffineMatrix A B C = N_bary := by
    calc _ = ((baryToAffineMatrix A B C)⁻¹ * baryToAffineMatrix A B C)ᵀ * N_bary *
              ((baryToAffineMatrix A B C)⁻¹ * baryToAffineMatrix A B C) := by
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = N_bary := by rw [hinv, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  rw [← baryToAffineMatrix_mulVec_baryToProj hABC X, dotProduct_mulVec_conj, hconj]

private lemma baryToProj_verts {A B C : P2} (hABC : AffineIndependent ℝ ![A, B, C]) :
    baryToProj hABC A = ![1, 0, 0] ∧ baryToProj hABC B = ![0, 1, 0] ∧
      baryToProj hABC C = ![0, 0, 1] := by
  refine ⟨?_, ?_, ?_⟩ <;> (ext i; fin_cases i <;> simp [baryToProj_apply])

private lemma isogonalConicMatrix_vertices_BC {A B C : P2} (hABC : AffineIndependent ℝ ![A, B, C])
    (M : M3) :
    IsAffineOnConic (isogonalConicMatrix A B C M) B ∧
      IsAffineOnConic (isogonalConicMatrix A B C M) C := by
  obtain ⟨_, hB, hC⟩ := baryToProj_verts hABC
  rw [isAffineOnConic_iff, isOnConic_iff, isAffineOnConic_iff, isOnConic_iff,
    isogonalConicMatrix_def, baryConj_mulVec_baryToProj hABC, baryConj_mulVec_baryToProj hABC,
    hB, hC]
  refine ⟨?_, ?_⟩ <;> simp [isogonalConicBaryMatrix_def, mulVec, dotProduct, Fin.sum_univ_three]

private lemma isogonalConicMatrix_isogonalConjugate_eval {A B C : P2}
    (hABC : AffineIndependent ℝ ![A, B, C]) {M : M3} (hMsym : M.IsSymm)
    (hMB : IsAffineOnConic M B) (hMC : IsAffineOnConic M C) {P : P2}
    (hcirc : dist P (Affine.Simplex.circumcenter (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ P2)) ≠
      Affine.Simplex.circumradius (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ P2)) :
    let a₂ := ‖B -ᵥ C‖ ^ 2; let b₂ := ‖C -ᵥ A‖ ^ 2; let c₂ := ‖A -ᵥ B‖ ^ 2
    let x := baryToProj hABC P 0; let y := baryToProj hABC P 1; let z := baryToProj hABC P 2
    let s := a₂ * y * z + b₂ * z * x + c₂ * x * y
    s ≠ 0 ∧ dotProduct (affineToProj (isogonalConjugate hABC P))
        ((isogonalConicMatrix A B C M).mulVec (affineToProj (isogonalConjugate hABC P))) =
        s⁻¹ ^ 2 * a₂ ^ 2 * b₂ * c₂ * y * z *
          dotProduct (affineToProj P) (M.mulVec (affineToProj P)) := by
  intro a₂ b₂ c₂ x y z s
  have hsum : x + y + z = 1 := by
    simpa only [Fin.sum_univ_three, add_assoc] using sum_baryToProj hABC P
  have hP_eq : P = baryPoint A B C x y z := (baryPoint_baryToProj_eq_self hABC P).symm
  have hs_ne : s ≠ 0 := by
    intro hs0; apply hcirc; rw [hP_eq]
    refine (dist_baryPoint_circumcenter_eq_circumradius_iff
      (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ P2) (hsum ▸ one_ne_zero)).mpr ?_
    have hs0' : ‖B -ᵥ C‖ ^ 2 * y * z + ‖C -ᵥ A‖ ^ 2 * x * z + ‖A -ᵥ B‖ ^ 2 * x * y = 0 := by
      have : s = 0 := hs0; dsimp only [s, a₂, b₂, c₂] at this; linarith
    simpa only [dist_eq_norm_vsub P2, Matrix.cons_val] using hs0'
  refine ⟨hs_ne, ?_⟩
  generalize hMb : (baryToAffineMatrix A B C)ᵀ * M * baryToAffineMatrix A B C = M_bary
  have hM_bary_sym : M_bary.IsSymm := by
    rw [← hMb, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose,
      hMsym.eq, Matrix.mul_assoc]
  have hs_bary : ∀ i j, M_bary j i = M_bary i j := fun i j ↦ congrFun (congrFun hM_bary_sym i) j
  obtain ⟨_, hBv, hCv⟩ := baryToProj_verts hABC
  have hdiag0 (k : Fin 3) (V : P2) (hMV : IsAffineOnConic M V)
      (h0 : ∀ j ≠ k, baryToProj hABC V j = 0) : M_bary k k = 0 := by
    have hsumV : baryToProj hABC V 0 + baryToProj hABC V 1 + baryToProj hABC V 2 = 1 := by
      simpa only [Fin.sum_univ_three, add_assoc] using sum_baryToProj hABC V
    have h1 : dotProduct (baryToProj hABC V) (M_bary.mulVec (baryToProj hABC V)) = 0 := by
      rw [← hMb, ← dotProduct_mulVec_conj, baryToAffineMatrix_mulVec_baryToProj hABC V]
      exact isOnConic_iff.mp (isAffineOnConic_iff.mp hMV)
    simp only [mulVec, dotProduct, Fin.sum_univ_three] at h1
    fin_cases k
    · have hv1 := h0 1 (by decide); have hv2 := h0 2 (by decide)
      have hv0 : baryToProj hABC V 0 = 1 := by linarith
      rw [hv0, hv1, hv2] at h1
      simp only [one_mul, mul_one, zero_mul, mul_zero, add_zero] at h1; exact h1
    · have hv0 := h0 0 (by decide); have hv2 := h0 2 (by decide)
      have hv1 : baryToProj hABC V 1 = 1 := by linarith
      rw [hv0, hv1, hv2] at h1
      simp only [one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add] at h1; exact h1
    · have hv0 := h0 0 (by decide); have hv1 := h0 1 (by decide)
      have hv2 : baryToProj hABC V 2 = 1 := by linarith
      rw [hv0, hv1, hv2] at h1
      simp only [one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add] at h1; exact h1
  have hM11 : M_bary 1 1 = 0 := hdiag0 1 B hMB (fun j hj ↦ by
    fin_cases j <;> simp only [hBv] <;> first | exact absurd rfl hj | rfl)
  have hM22 : M_bary 2 2 = 0 := hdiag0 2 C hMC (fun j hj ↦ by
    fin_cases j <;> simp only [hCv] <;> first | exact absurd rfl hj | rfl)
  have hQ_eq : isogonalConjugate hABC P =
      baryPoint A B C (a₂ * y * z) (b₂ * z * x) (c₂ * x * y) := by
    rw [hP_eq, isogonalConjugate_baryPoint hABC (hsum ▸ one_ne_zero)]
    dsimp only [a₂, b₂, c₂]; congr 1; ring
  have hQ_proj : baryToProj hABC (isogonalConjugate hABC P) =
      baryWeights (a₂ * y * z) (b₂ * z * x) (c₂ * x * y) := by
    rw [hQ_eq]; exact baryToProj_baryPoint hABC hs_ne
  have hP_quad : dotProduct (affineToProj P) (M.mulVec (affineToProj P)) =
      dotProduct (baryToProj hABC P) (M_bary.mulVec (baryToProj hABC P)) := by
    rw [← hMb, ← dotProduct_mulVec_conj, baryToAffineMatrix_mulVec_baryToProj hABC P]
  rw [isogonalConicMatrix_def, hMb, baryConj_mulVec_baryToProj hABC, hQ_proj, hP_quad]
  simp only [isogonalConicBaryMatrix_def, baryWeights_zero, baryWeights_one, baryWeights_two,
    mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, vec3_zero, vec3_one, vec3_two,
    hs_bary 0 1, hs_bary 0 2, hs_bary 1 2, hM11, hM22]
  dsimp only [s, a₂, b₂, c₂, x, y, z]
  generalize ‖B -ᵥ C‖ ^ 2 = va, ‖C -ᵥ A‖ ^ 2 = vb, ‖A -ᵥ B‖ ^ 2 = vc,
    baryToProj hABC P 0 = vx, baryToProj hABC P 1 = vy, baryToProj hABC P 2 = vz,
    M_bary 0 0 = m00, M_bary 0 1 = m01, M_bary 0 2 = m02, M_bary 1 2 = m12
  ring

private lemma isAffineOnConic_isogonalConicMatrix_of_isAffineOnConic {A B C : P2}
    (hABC : AffineIndependent ℝ ![A, B, C]) {M : M3} (hMsym : M.IsSymm)
    (hMB : IsAffineOnConic M B) (hMC : IsAffineOnConic M C) {P : P2}
    (hMP : IsAffineOnConic M P)
    (hcirc : dist P (Affine.Simplex.circumcenter (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ P2)) ≠
      Affine.Simplex.circumradius (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ P2)) :
    IsAffineOnConic (isogonalConicMatrix A B C M) (isogonalConjugate hABC P) := by
  obtain ⟨_, heval⟩ := isogonalConicMatrix_isogonalConjugate_eval hABC hMsym hMB hMC hcirc
  rw [isAffineOnConic_iff, isOnConic_iff, heval, isOnConic_iff.mp (isAffineOnConic_iff.mp hMP),
    mul_zero]

private lemma isAffineOnConic_of_isAffineOnConic_isogonalConicMatrix {A B C : P2}
    (hABC : AffineIndependent ℝ ![A, B, C]) {M : M3} (hMsym : M.IsSymm)
    (hMA_not : ¬ IsAffineOnConic M A) (hMB : IsAffineOnConic M B) (hMC : IsAffineOnConic M C)
    {Q : P2} (hHQ : IsAffineOnConic (isogonalConicMatrix A B C M) Q)
    (hQA : Q ≠ A) (hQB : Q ≠ B) (hQC : Q ≠ C)
    (hcirc : dist Q (Affine.Simplex.circumcenter (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ P2)) ≠
      Affine.Simplex.circumradius (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ P2)) :
    IsAffineOnConic M (isogonalConjugate hABC Q) := by
  let a₂ := ‖B -ᵥ C‖ ^ 2; let b₂ := ‖C -ᵥ A‖ ^ 2; let c₂ := ‖A -ᵥ B‖ ^ 2
  have ha₂ : a₂ ≠ 0 := (dist_eq_norm_vsub P2 B C ▸ dist_sq_BC_pos hABC).ne'
  have hb₂ : b₂ ≠ 0 := (dist_eq_norm_vsub P2 C A ▸ dist_sq_CA_pos hABC).ne'
  have hc₂ : c₂ ≠ 0 := (dist_eq_norm_vsub P2 A B ▸ dist_sq_AB_pos hABC).ne'
  let u := baryToProj hABC Q 0; let v := baryToProj hABC Q 1; let w := baryToProj hABC Q 2
  have hsum : u + v + w = 1 := by
    simpa only [Fin.sum_univ_three, add_assoc] using sum_baryToProj hABC Q
  have hQ_eq : Q = baryPoint A B C u v w := (baryPoint_baryToProj_eq_self hABC Q).symm
  by_cases hv0 : v = 0
  · have hu0 : u ≠ 0 := fun hu ↦
      hQC (by rw [hQ_eq, hu, hv0, (by linarith : w = 1), baryPoint_zero_zero_one])
    have hw0 : w ≠ 0 := fun hw ↦
      hQA (by rw [hQ_eq, (by linarith : u = 1), hv0, hw, baryPoint_one_zero_zero])
    have hsm := baryPoint_smul A B C (mul_ne_zero (mul_ne_zero hb₂ hu0) hw0) 0 1 0
    simp only [mul_zero, mul_one] at hsm
    rwa [show isogonalConjugate hABC Q = B by
      rw [hQ_eq, isogonalConjugate_baryPoint hABC (hsum ▸ one_ne_zero), hv0, mul_zero, zero_mul,
        mul_zero, hsm, baryPoint_zero_one_zero]]
  · by_cases hw0 : w = 0
    · have hu0 : u ≠ 0 := fun hu ↦
        hQB (by rw [hQ_eq, hu, (by linarith : v = 1), hw0, baryPoint_zero_one_zero])
      have hsm := baryPoint_smul A B C (mul_ne_zero (mul_ne_zero hc₂ hu0) hv0) 0 0 1
      simp only [mul_zero, mul_one] at hsm
      rwa [show isogonalConjugate hABC Q = C by
        rw [hQ_eq, isogonalConjugate_baryPoint hABC (hsum ▸ one_ne_zero), hw0, mul_zero,
          mul_zero, hsm, baryPoint_zero_zero_one]]
    · by_cases hu0 : u = 0
      · exfalso
        let M_bary := (baryToAffineMatrix A B C)ᵀ * M * baryToAffineMatrix A B C
        have hM00 : M_bary 0 0 ≠ 0 := by
          intro h0; apply hMA_not
          have h1 : dotProduct (baryToProj hABC A) (M_bary.mulVec (baryToProj hABC A)) = 0 := by
            simp [baryToProj_apply, mulVec, dotProduct, h0]
          rw [← dotProduct_mulVec_conj, baryToAffineMatrix_mulVec_baryToProj hABC A] at h1
          exact isAffineOnConic_iff.mpr (isOnConic_iff.mpr h1)
        have hev := isOnConic_iff.mp (isAffineOnConic_iff.mp hHQ)
        have hQ_proj : baryToProj hABC Q = ![0, v, w] := by
          ext i; fin_cases i <;> first | exact hu0 | rfl
        rw [isogonalConicMatrix_def, baryConj_mulVec_baryToProj hABC, hQ_proj] at hev
        simp only [isogonalConicBaryMatrix_def, mulVec, dotProduct, Fin.sum_univ_three,
          Matrix.of_apply, Matrix.cons_val, zero_mul, mul_zero, zero_add, add_zero] at hev
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero hM00 (pow_ne_zero 2 ha₂)) hv0) hw0
          (by linear_combination hev)
      · have hs0' : ‖B -ᵥ C‖ ^ 2 * v * w + ‖C -ᵥ A‖ ^ 2 * u * w + ‖A -ᵥ B‖ ^ 2 * u * v ≠ 0 := by
          intro h0; apply hcirc; rw [hQ_eq]
          refine (dist_baryPoint_circumcenter_eq_circumradius_iff
            (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ P2) (hsum ▸ one_ne_zero)).mpr ?_
          simpa only [dist_eq_norm_vsub P2, Matrix.cons_val] using h0
        have hs_pos : a₂ * v * w + b₂ * w * u + c₂ * u * v ≠ 0 := by
          dsimp only [a₂, b₂, c₂]; intro h0; apply hs0'; linear_combination h0
        let P := isogonalConjugate hABC Q
        have hP_inv : isogonalConjugate hABC P = Q := by
          change isogonalConjugate hABC (isogonalConjugate hABC Q) = Q
          rw [hQ_eq]; exact isogonalConjugate_involutive hABC hu0 hv0 hw0 (hsum ▸ one_ne_zero) hs0'
        have hP_eq : P = baryPoint A B C (a₂ * v * w) (b₂ * w * u) (c₂ * u * v) := by
          dsimp only [P, a₂, b₂, c₂]
          rw [hQ_eq, isogonalConjugate_baryPoint hABC (hsum ▸ one_ne_zero)]; congr 1; ring
        have hP_bary : baryToProj hABC P = baryWeights (a₂ * v * w) (b₂ * w * u) (c₂ * u * v) := by
          rw [hP_eq]; exact baryToProj_baryPoint hABC hs_pos
        have hP_circ : dist P
            (Affine.Simplex.circumcenter (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ P2)) ≠
            Affine.Simplex.circumradius (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ P2) := by
          intro hPc; apply hcirc
          have hP_sum : baryToProj hABC P 0 + baryToProj hABC P 1 + baryToProj hABC P 2 = 1 := by
            simpa only [Fin.sum_univ_three, add_assoc] using sum_baryToProj hABC P
          have h1 := (dist_baryPoint_circumcenter_eq_circumradius_iff
            (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ P2) (hP_sum ▸ one_ne_zero)).mp
            (by simpa only [Matrix.cons_val, baryPoint_baryToProj_eq_self hABC P] using hPc)
          rw [hP_bary, baryWeights_zero, baryWeights_one, baryWeights_two] at h1
          simp only [Matrix.cons_val, a₂, b₂, c₂, ← dist_eq_norm_vsub P2] at h1
          generalize hs : dist B C ^ 2 * v * w + dist C A ^ 2 * w * u + dist A B ^ 2 * u * v = s
            at h1
          have hs_ne : s ≠ 0 := by
            rw [← hs]; simpa only [a₂, b₂, c₂, ← dist_eq_norm_vsub P2] using hs_pos
          have h2 : a₂ * b₂ * c₂ * u * v * w * s⁻¹ ^ 2 = 0 := by
            have hsum' : u + v + w = 1 := hsum; dsimp only [a₂, b₂, c₂]
            simp only [← dist_eq_norm_vsub P2]
            linear_combination h1 -
              (dist B C ^ 2 * dist C A ^ 2 * dist A B ^ 2 * u * v * w * s⁻¹ ^ 2) * hsum'
          exact absurd h2 (by simp [ha₂, hb₂, hc₂, hu0, hv0, hw0, hs_ne])
        obtain ⟨sP_ne, heval⟩ :=
          isogonalConicMatrix_isogonalConjugate_eval hABC hMsym hMB hMC hP_circ
        rw [hP_inv] at heval
        have hHQ' := isOnConic_iff.mp (isAffineOnConic_iff.mp hHQ); rw [heval] at hHQ'
        have hyP : baryToProj hABC P 1 ≠ 0 := by
          rw [hP_bary, baryWeights_one]
          exact mul_ne_zero (inv_ne_zero hs_pos) (mul_ne_zero (mul_ne_zero hb₂ hw0) hu0)
        have hzP : baryToProj hABC P 2 ≠ 0 := by
          rw [hP_bary, baryWeights_two]
          exact mul_ne_zero (inv_ne_zero hs_pos) (mul_ne_zero (mul_ne_zero hc₂ hu0) hv0)
        have hfac_ne := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (pow_ne_zero 2 (inv_ne_zero sP_ne)) (pow_ne_zero 2 ha₂)) hb₂) hc₂) hyP) hzP
        exact isAffineOnConic_iff.mpr
          (isOnConic_iff.mpr ((mul_eq_zero.mp hHQ').resolve_left hfac_ne))

private lemma baryToAffineMatrix_mulVec_eq (X Y Z : P2) (v : Fin 3 → ℝ) :
    (baryToAffineMatrix X Y Z).mulVec v =
      v 0 • affineToProj X + v 1 • affineToProj Y + v 2 • affineToProj Z := by
  ext i; fin_cases i <;>
    simp [baryToAffineMatrix_def, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

private lemma simNormalizeMatrix_inv_baryToAffineMatrix (O : P2) {R : ℝ} (hR : R ≠ 0)
    (X Y Z : P2) (v : Fin 3 → ℝ) :
    (simNormalizeMatrix (-R⁻¹ • O) R⁻¹).mulVec
      ((baryToAffineMatrix (simNormalize O R X) (simNormalize O R Y) (simNormalize O R Z)).mulVec
        v) = (baryToAffineMatrix X Y Z).mulVec v := by
  simp only [baryToAffineMatrix_mulVec_eq, mulVec_add, mulVec_smul,
    simNormalizeMatrix_mulVec_affineToProj, simNormalize_neg_inv_eq_simDenormalize O hR,
    simDenormalize_simNormalize O hR]

private lemma baryToAffineMatrix_inv_simNormalize_mulVec (O : P2) {R : ℝ} (hR : R ≠ 0)
    {X Y Z : P2} (hXYZ : AffineIndependent ℝ ![X, Y, Z]) (w : Fin 3 → ℝ) :
    (baryToAffineMatrix X Y Z)⁻¹.mulVec ((simNormalizeMatrix (-R⁻¹ • O) R⁻¹).mulVec w) =
      (baryToAffineMatrix (simNormalize O R X) (simNormalize O R Y)
        (simNormalize O R Z))⁻¹.mulVec w := by
  let S := baryToAffineMatrix X Y Z
  let S₀ := baryToAffineMatrix (simNormalize O R X) (simNormalize O R Y) (simNormalize O R Z)
  have hS := baryToAffineMatrix_det_ne_zero hXYZ
  have hS₀ :=
    baryToAffineMatrix_det_ne_zero ((affineIndependent_simNormalize_fin_three O hR).mpr hXYZ)
  calc S⁻¹.mulVec ((simNormalizeMatrix (-R⁻¹ • O) R⁻¹).mulVec w)
      = S⁻¹.mulVec ((simNormalizeMatrix (-R⁻¹ • O) R⁻¹).mulVec (S₀.mulVec (S₀⁻¹.mulVec w))) := by
        rw [show S₀.mulVec (S₀⁻¹.mulVec w) = (S₀ * S₀⁻¹).mulVec w from mulVec_mulVec w S₀ S₀⁻¹,
          Matrix.mul_nonsing_inv S₀ (isUnit_iff_ne_zero.mpr hS₀), one_mulVec]
    _ = (S⁻¹ * S).mulVec (S₀⁻¹.mulVec w) := by
        rw [simNormalizeMatrix_inv_baryToAffineMatrix O hR, mulVec_mulVec]
    _ = S₀⁻¹.mulVec w := by
        rw [Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS), one_mulVec]

private lemma conj_baryToAffineMatrix_eq {X Y Z : P2} (hXYZ : AffineIndependent ℝ ![X, Y, Z])
    {M M' : M3}
    (hB : (baryToAffineMatrix X Y Z)ᵀ * M * baryToAffineMatrix X Y Z =
      (baryToAffineMatrix X Y Z)ᵀ * M' * baryToAffineMatrix X Y Z) : M = M' := by
  let S := baryToAffineMatrix X Y Z
  have hinv : S * S⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (baryToAffineMatrix_det_ne_zero hXYZ))
  have hinvT : (S⁻¹)ᵀ * Sᵀ = 1 := by rw [← Matrix.transpose_mul, hinv, Matrix.transpose_one]
  have hid (N : M3) : (S⁻¹)ᵀ * (Sᵀ * N * S) * S⁻¹ = N := by
    calc (S⁻¹)ᵀ * (Sᵀ * N * S) * S⁻¹ = ((S⁻¹)ᵀ * Sᵀ) * N * (S * S⁻¹) := by simp [Matrix.mul_assoc]
      _ = N := by rw [hinvT, hinv, Matrix.one_mul, Matrix.mul_one]
  rw [← hid M, hB, hid M']

private lemma norm_vsub_sq_simNormalize (O : P2) (R : ℝ) (X Y : P2) :
    ‖simNormalize O R X -ᵥ simNormalize O R Y‖ ^ 2 = R⁻¹ ^ 2 * ‖X -ᵥ Y‖ ^ 2 := by
  rw [vsub_eq_sub, vsub_eq_sub, simNormalize_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

private lemma conicPushforwardSim_perpBisectorIsogonalMatrix (O : P2) {R : ℝ} (hR : R ≠ 0)
    (B C D : P2) (hBCD : AffineIndependent ℝ ![B, C, D]) :
    conicPushforwardSim O R (perpBisectorIsogonalMatrix B C D) =
      (R ^ 4) • perpBisectorIsogonalMatrix
        (simNormalize O R B) (simNormalize O R C) (simNormalize O R D) := by
  let B₀ := simNormalize O R B; let C₀ := simNormalize O R C; let D₀ := simNormalize O R D
  have hmid : circumconicMatrix (perpBisectorBaryCoeffs B C D 0 * ‖C -ᵥ D‖ ^ 2)
      (perpBisectorBaryCoeffs B C D 1 * ‖D -ᵥ B‖ ^ 2)
      (perpBisectorBaryCoeffs B C D 2 * ‖B -ᵥ C‖ ^ 2) =
      (R ^ 4) • circumconicMatrix (perpBisectorBaryCoeffs B₀ C₀ D₀ 0 * ‖C₀ -ᵥ D₀‖ ^ 2)
        (perpBisectorBaryCoeffs B₀ C₀ D₀ 1 * ‖D₀ -ᵥ B₀‖ ^ 2)
        (perpBisectorBaryCoeffs B₀ C₀ D₀ 2 * ‖B₀ -ᵥ C₀‖ ^ 2) := by
    rw [circumconicMatrix_eq_smul_iff]; refine ⟨?_, ?_, ?_⟩ <;>
      (simp only [B₀, C₀, D₀, perpBisectorBaryCoeffs_zero, perpBisectorBaryCoeffs_one,
        perpBisectorBaryCoeffs_two, norm_vsub_sq_simNormalize O R, inv_pow]; field_simp [hR])
  ext i j
  rw [mat3_entry_eq_dotProduct (conicPushforwardSim O R _) i j,
    mat3_entry_eq_dotProduct ((R ^ 4) • perpBisectorIsogonalMatrix B₀ C₀ D₀) i j]
  simp only [conicPushforwardSim, conicPullbackSim_def, perpBisectorIsogonalMatrix_def,
    ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
    baryToAffineMatrix_inv_simNormalize_mulVec O hR hBCD, hmid, smul_mulVec,
    dotProduct_smul, smul_eq_mul]; rfl

private lemma conicPushforwardSim_isogonalConicMatrix (O : P2) {R : ℝ} (hR : R ≠ 0)
    (A B C : P2) (hABC : AffineIndependent ℝ ![A, B, C]) (M : M3) :
    conicPushforwardSim O R (isogonalConicMatrix A B C M) =
      (R ^ 4) • isogonalConicMatrix
        (simNormalize O R A) (simNormalize O R B) (simNormalize O R C)
        (conicPushforwardSim O R M) := by
  let A₀ := simNormalize O R A; let B₀ := simNormalize O R B; let C₀ := simNormalize O R C
  have hmul_eq : simNormalizeMatrix (-R⁻¹ • O) R⁻¹ * baryToAffineMatrix A₀ B₀ C₀ =
      baryToAffineMatrix A B C := by
    ext i j
    have hcol := congrFun (simNormalizeMatrix_inv_baryToAffineMatrix O hR A B C (Pi.single j 1)) i
    simpa [mulVec, dotProduct, Matrix.mul_apply, Pi.single_apply, Fin.sum_univ_three] using hcol
  have hbary_eq : (baryToAffineMatrix A₀ B₀ C₀)ᵀ * conicPushforwardSim O R M *
      baryToAffineMatrix A₀ B₀ C₀ = (baryToAffineMatrix A B C)ᵀ * M * baryToAffineMatrix A B C := by
    calc _ = (simNormalizeMatrix (-R⁻¹ • O) R⁻¹ * baryToAffineMatrix A₀ B₀ C₀)ᵀ * M *
              (simNormalizeMatrix (-R⁻¹ • O) R⁻¹ * baryToAffineMatrix A₀ B₀ C₀) := by
            simp [conicPushforwardSim, conicPullbackSim_def, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hmul_eq]
  have hmid : isogonalConicBaryMatrix A B C
      ((baryToAffineMatrix A B C)ᵀ * M * baryToAffineMatrix A B C) =
      (R ^ 4) • isogonalConicBaryMatrix A₀ B₀ C₀
        ((baryToAffineMatrix A₀ B₀ C₀)ᵀ * conicPushforwardSim O R M *
          baryToAffineMatrix A₀ B₀ C₀) := by
    have hmul1 : ∀ x : ℝ, x = x * R ^ 4 * (R ^ 4)⁻¹ := fun x ↦
      (mul_inv_cancel_right₀ (pow_ne_zero 4 hR) x).symm
    rw [hbary_eq]; generalize ((baryToAffineMatrix A B C)ᵀ * M * baryToAffineMatrix A B C) = N
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, isogonalConicBaryMatrix_def,
        Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.cons_val,
        Matrix.cons_val_zero, Matrix.cons_val_one, A₀, B₀, C₀,
        norm_vsub_sq_simNormalize O R, inv_pow, ← pow_mul];
       refine (hmul1 _).trans ?_; ring)
  change conicPushforwardSim O R (isogonalConicMatrix A B C M) =
    (R ^ 4) • isogonalConicMatrix A₀ B₀ C₀ (conicPushforwardSim O R M)
  ext i j
  rw [mat3_entry_eq_dotProduct (conicPushforwardSim O R _) i j,
    mat3_entry_eq_dotProduct ((R ^ 4) • _) i j]
  simp only [conicPushforwardSim, conicPullbackSim_def, isogonalConicMatrix_def,
    ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
    baryToAffineMatrix_inv_simNormalize_mulVec O hR hABC, hmid, smul_mulVec,
    dotProduct_smul, smul_eq_mul]; rfl

private lemma isSymm_smul_complexConic (r : ℝ) (α β : ℂ) (γ δ : ℝ) :
    (r • complexConicMatrix α β γ δ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_smul, (complexConicMatrix_isSymm α β γ δ).eq]

private noncomputable def unitSymmHyp (b c u : ℂ) : M3 :=
  let w := -b * c * u
  let α : ℂ := if w = -1 then Complex.I else 1 + star w
  complexConicMatrix α (-α * (b + c)) 0 (((α * (b * c - u)) / 2).re)

private lemma unitSymmHyp_star_alpha {b c u : ℂ} (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hu : ‖u‖ = 1) :
    let α := if -b * c * u = -1 then Complex.I else 1 + star (-b * c * u)
    α ≠ 0 ∧ star α = -b * c * u * α :=
  unit_alpha_props (by simp [hb, hc, hu])

private lemma unitSymmHyp_props {b c u : ℂ} (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hu : ‖u‖ = 1) :
    IsRectangularHyperbolaMatrix (unitSymmHyp b c u) ∧
    IsConicCenter (unitSymmHyp b c u) (complexToEuc ((b + c) / 2)) ∧
    (∀ z : ℂ, 2 * ((dotProduct (affineToProj (complexToEuc z))
      ((unitSymmHyp b c u).mulVec (affineToProj (complexToEuc z))) : ℝ) : ℂ) =
      (if -b * c * u = -1 then Complex.I else 1 + star (-b * c * u)) *
        (z ^ 2 - (b + c) * z - b * c * u * star z ^ 2 +
          (b + c) * u * star z + b * c - u)) ∧
    IsAffineOnConic (unitSymmHyp b c u) (complexToEuc b) ∧
    IsAffineOnConic (unitSymmHyp b c u) (complexToEuc c) ∧
    (∀ z : ℂ, ‖z‖ = 1 → z ^ 2 = u → IsAffineOnConic (unitSymmHyp b c u) (complexToEuc z)) := by
  have hb0 := ne_zero_unit hb; have hc0 := ne_zero_unit hc; have hu0 := ne_zero_unit hu
  let α : ℂ := if -b * c * u = -1 then Complex.I else 1 + star (-b * c * u)
  obtain ⟨hα0, hstar_α⟩ := unitSymmHyp_star_alpha hb hc hu
  have hself : star (α * (b * c - u)) = α * (b * c - u) := by
    dsimp only [α] at hstar_α ⊢
    rw [star_mul, star_sub, star_mul, star_eq_inv_unit hb, star_eq_inv_unit hc,
      star_eq_inv_unit hu, hstar_α]; field_simp [hb0, hc0, hu0]; ring
  have h2δ : 2 * ((((α * (b * c - u)) / 2).re : ℝ) : ℂ) = α * (b * c - u) := by
    have hre := (add_star_eq_two_re ((α * (b * c - u)) / 2)).symm
    rw [star_div₀, hself, show star (2 : ℂ) = 2 by simp] at hre; linear_combination hre
  have hQ : ∀ z : ℂ, 2 * ((dotProduct (affineToProj (complexToEuc z))
      ((unitSymmHyp b c u).mulVec (affineToProj (complexToEuc z))) : ℝ) : ℂ) =
      α * (z ^ 2 - (b + c) * z - b * c * u * star z ^ 2 +
        (b + c) * u * star z + b * c - u) := fun z ↦ by
    change 2 * ((dotProduct (affineToProj (complexToEuc z))
      ((complexConicMatrix α (-α * (b + c)) 0 (((α * (b * c - u)) / 2).re)).mulVec
        (affineToProj (complexToEuc z))) : ℝ) : ℂ) = _
    change star α = -b * c * u * α at hstar_α
    rw [two_mul_conicEval_complexConicMatrix, h2δ,
      show star (-α * (b + c)) = -(-b * c * u * α) * (star b + star c) by
        rw [star_mul, star_neg, star_add, hstar_α]; ring,
      hstar_α, star_eq_inv_unit hb, star_eq_inv_unit hc]; field_simp [hb0, hc0]; ring
  have hon_of_Q (z : ℂ) (hz0 : α * (z ^ 2 - (b + c) * z - b * c * u * star z ^ 2 +
      (b + c) * u * star z + b * c - u) = 0) :
      IsAffineOnConic (unitSymmHyp b c u) (complexToEuc z) := by
    have hR : 2 * dotProduct (affineToProj (complexToEuc z))
        ((unitSymmHyp b c u).mulVec (affineToProj (complexToEuc z))) = 0 := by
      exact_mod_cast (hQ z).trans hz0
    exact isAffineOnConic_iff.mpr (isOnConic_iff.mpr (by linarith))
  refine ⟨(isRectangularHyperbolaMatrix_complexConicMatrix_iff _ _ _ _).mpr ⟨rfl, hα0⟩,
    ?_, hQ, ?_, ?_, ?_⟩
  · rw [unitSymmHyp, isConicCenter_complexConicMatrix_iff, eucToComplex_complexToEuc]; ring
  · apply hon_of_Q; rw [star_eq_inv_unit hb]; field_simp [hb0]; ring
  · apply hon_of_Q; rw [star_eq_inv_unit hc]; field_simp [hc0]; ring
  · intro z hz hz2; apply hon_of_Q; rw [star_eq_inv_unit hz, ← hz2]
    have hz0 := ne_zero_unit hz; field_simp [hz0]; ring

private lemma unitCircle_side_sq {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ((‖complexToEuc x -ᵥ complexToEuc y‖ ^ 2 : ℝ) : ℂ) = -(x - y) ^ 2 / (x * y) := by
  rw [show ‖complexToEuc x -ᵥ complexToEuc y‖ ^ 2 = ‖x - y‖ ^ 2 by
    simp only [vsub_eq_sub, ← complexToEuc_sub, norm_complexToEuc],
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    show (((x - y).re * (x - y).re + (x - y).im * (x - y).im : ℝ) : ℂ) = (x - y) * star (x - y) by
      simpa [Complex.normSq_apply] using (Complex.mul_conj (x - y)).symm,
    star_sub, star_eq_inv_unit hx, star_eq_inv_unit hy]
  field_simp [ne_zero_unit hx, ne_zero_unit hy]; ring

private lemma baryToAffineMatrix_unit_cols_mids (x y z : ℂ) :
    let M := baryToAffineMatrix (complexToEuc x) (complexToEuc y) (complexToEuc z)
    M.mulVec ![1, 0, 0] = (1 : ℝ) • affineToProj (complexToEuc x) ∧
    M.mulVec ![0, 1, 0] = (1 : ℝ) • affineToProj (complexToEuc y) ∧
    M.mulVec ![0, 0, 1] = (1 : ℝ) • affineToProj (complexToEuc z) ∧
    M.mulVec ![1, 1, 0] = (2 : ℝ) • affineToProj (complexToEuc ((x + y) / 2)) ∧
    M.mulVec ![1, 0, 1] = (2 : ℝ) • affineToProj (complexToEuc ((x + z) / 2)) ∧
    M.mulVec ![0, 1, 1] = (2 : ℝ) • affineToProj (complexToEuc ((y + z) / 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (ext i; fin_cases i <;>
    simp [baryToAffineMatrix_def, affineToProj_def, complexToEuc_def,
      mulVec, dotProduct, Fin.sum_univ_three] <;> ring)

private lemma real_of_star_eq_self {κ : ℂ} (hκ : star κ = κ) : (κ.re : ℂ) = κ := by
  have hre := add_star_eq_two_re κ; rw [hκ] at hre; linear_combination -hre / 2

private lemma unitCircle_H1_params {b c d : ℂ}
    (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ r₁ : ℝ, r₁ ≠ 0 ∧
      perpBisectorIsogonalMatrix (complexToEuc b) (complexToEuc c) (complexToEuc d) =
        r₁ • unitSymmHyp b c (d ^ 2) := by
  let B₀ := complexToEuc b; let C₀ := complexToEuc c; let D₀ := complexToEuc d
  have hb0 := ne_zero_unit hb; have hc0 := ne_zero_unit hc; have hd0 := ne_zero_unit hd
  have hd2_norm : ‖d ^ 2‖ = 1 := by simp [hd]
  obtain ⟨_, _, hQ₁, hH₁b, hH₁c, hH₁z⟩ := unitSymmHyp_props hb hc hd2_norm
  have hH₁d := hH₁z d hd rfl
  let α₁ : ℂ := if -b * c * d ^ 2 = -1 then Complex.I else 1 + star (-b * c * d ^ 2)
  obtain ⟨hα₁0, hstar_α₁⟩ := unitSymmHyp_star_alpha hb hc hd2_norm
  generalize (if -b * c * d ^ 2 = -1 then Complex.I else 1 + star (-b * c * d ^ 2)) = α
    at hQ₁ hα₁0 hstar_α₁ ⊢
  let κ : ℂ := -4 * (b - c) / (α * b * c * d)
  have hκ0 : κ ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hbc))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hα₁0 hb0) hc0) hd0)
  have hκ_eq : (κ.re : ℂ) = κ := real_of_star_eq_self (by
    simp only [κ, star_div₀, star_mul, star_neg, star_sub, star_ofNat, hstar_α₁,
      star_eq_inv_unit hb, star_eq_inv_unit hc, star_eq_inv_unit hd]
    field_simp [hα₁0, hb0, hc0, hd0]; ring)
  have hr₁0 : κ.re ≠ 0 := fun h0 ↦ hκ0 (by rw [← hκ_eq, h0, Complex.ofReal_zero])
  have hBCD0 : AffineIndependent ℝ ![B₀, C₀, D₀] :=
    affineIndependent_complexToEuc_of_unit_circle hb hc hd hbc hbd hcd
  let S := baryToAffineMatrix B₀ C₀ D₀
  let B₁ := Sᵀ * perpBisectorIsogonalMatrix B₀ C₀ D₀ * S
  let B₁' := Sᵀ * (κ.re • unitSymmHyp b c (d ^ 2)) * S
  have hinvL : S⁻¹ * S = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (baryToAffineMatrix_det_ne_zero hBCD0))
  let C_bary := circumconicMatrix (perpBisectorBaryCoeffs B₀ C₀ D₀ 0 * ‖C₀ -ᵥ D₀‖ ^ 2)
      (perpBisectorBaryCoeffs B₀ C₀ D₀ 1 * ‖D₀ -ᵥ B₀‖ ^ 2)
      (perpBisectorBaryCoeffs B₀ C₀ D₀ 2 * ‖B₀ -ᵥ C₀‖ ^ 2)
  have hB₁_eq : B₁ = C_bary := by
    calc B₁ = (S⁻¹ * S)ᵀ * C_bary * (S⁻¹ * S) := by
          simp only [B₁, perpBisectorIsogonalMatrix_def, C_bary, S, Matrix.transpose_mul,
            Matrix.mul_assoc]
      _ = C_bary := by rw [hinvL, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  have hB₁_sym : B₁.IsSymm := hB₁_eq ▸ circumconicMatrix_isSymm _ _ _
  have hB₁'_sym : B₁'.IsSymm := isSymm_conj _ _ (isSymm_smul_complexConic _ _ _ _ _)
  have hv_eval (v : Fin 3 → ℝ) (z : ℂ) (s : ℝ)
      (hv : (baryToAffineMatrix B₀ C₀ D₀).mulVec v = s • affineToProj (complexToEuc z)) :
      dotProduct v (B₁'.mulVec v) = s ^ 2 * κ.re *
        dotProduct (affineToProj (complexToEuc z))
          ((unitSymmHyp b c (d ^ 2)).mulVec (affineToProj (complexToEuc z))) := by
    dsimp only [B₁', S]; simp only [← dotProduct_mulVec_conj, hv, Matrix.mulVec_smul,
      Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
  have h2mul (x : ℂ) : ((2 ^ 2 : ℝ) : ℂ) * (κ.re : ℂ) * x = 2 * (κ.re : ℂ) * (2 * x) := by
    push_cast; ring
  obtain ⟨hcol0, hcol1, hcol2, hm01, hm02, hm12⟩ := baryToAffineMatrix_unit_cols_mids b c d
  have hdiag (v : Fin 3 → ℝ) (z : ℂ)
      (hv : (baryToAffineMatrix B₀ C₀ D₀).mulVec v = (1 : ℝ) • affineToProj (complexToEuc z))
      (hz : IsAffineOnConic (unitSymmHyp b c (d ^ 2)) (complexToEuc z)) :
      dotProduct v (B₁'.mulVec v) = 0 := by
    rw [hv_eval v z 1 hv, isOnConic_iff.mp (isAffineOnConic_iff.mp hz), mul_zero]
  have hB₁_eq_B₁' : B₁ = B₁' := by
    obtain ⟨hm_bc, hm_bd, hm_cd⟩ := circumconicMatrix_quad_midpoints
      (perpBisectorBaryCoeffs B₀ C₀ D₀ 0 * ‖C₀ -ᵥ D₀‖ ^ 2)
      (perpBisectorBaryCoeffs B₀ C₀ D₀ 1 * ‖D₀ -ᵥ B₀‖ ^ 2)
      (perpBisectorBaryCoeffs B₀ C₀ D₀ 2 * ‖B₀ -ᵥ C₀‖ ^ 2)
    refine symm_mat3_eq_of_quad_basis hB₁_sym hB₁'_sym ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hdiag ![1, 0, 0] b hcol0 hH₁b, hB₁_eq]
      simp [C_bary, circumconicMatrix_def, mulVec, dotProduct, Fin.sum_univ_three]
    · rw [hdiag ![0, 1, 0] c hcol1 hH₁c, hB₁_eq]
      simp [C_bary, circumconicMatrix_def, mulVec, dotProduct, Fin.sum_univ_three]
    · rw [hdiag ![0, 0, 1] d hcol2 hH₁d, hB₁_eq]
      simp [C_bary, circumconicMatrix_def, mulVec, dotProduct, Fin.sum_univ_three]
    · apply Complex.ofReal_injective; rw [hv_eval ![1, 1, 0] ((b + c) / 2) 2 hm01, hB₁_eq, hm_bc]
      simp only [Complex.ofReal_mul]; rw [h2mul, hκ_eq, hQ₁]
      simp only [B₀, C₀, D₀, perpBisectorBaryCoeffs_two, Complex.ofReal_sub,
        Complex.ofReal_ofNat, unitCircle_side_sq hd hb, unitCircle_side_sq hd hc,
        unitCircle_side_sq hb hc, star_div₀, star_add, star_ofNat,
        star_eq_inv_unit hb, star_eq_inv_unit hc, κ]; field_simp [hα₁0, hb0, hc0, hd0]; ring
    · apply Complex.ofReal_injective; rw [hv_eval ![1, 0, 1] ((b + d) / 2) 2 hm02, hB₁_eq, hm_bd]
      simp only [Complex.ofReal_mul]; rw [h2mul, hκ_eq, hQ₁]
      simp only [B₀, C₀, D₀, perpBisectorBaryCoeffs_one, Complex.ofReal_ofNat,
        unitCircle_side_sq hb hc, unitCircle_side_sq hd hb, star_div₀, star_add, star_ofNat,
        star_eq_inv_unit hb, star_eq_inv_unit hd, κ]; field_simp [hα₁0, hb0, hc0, hd0]; ring
    · apply Complex.ofReal_injective; rw [hv_eval ![0, 1, 1] ((c + d) / 2) 2 hm12, hB₁_eq, hm_cd]
      simp only [Complex.ofReal_mul]; rw [h2mul, hκ_eq, hQ₁]
      simp only [B₀, C₀, D₀, perpBisectorBaryCoeffs_zero, Complex.ofReal_neg,
        Complex.ofReal_ofNat, unitCircle_side_sq hb hc, unitCircle_side_sq hc hd,
        star_div₀, star_add, star_ofNat, star_eq_inv_unit hc, star_eq_inv_unit hd, κ]
      field_simp [hα₁0, hb0, hc0, hd0]; ring
  exact ⟨κ.re, hr₁0, conj_baryToAffineMatrix_eq hBCD0 hB₁_eq_B₁'⟩

private noncomputable def complexQuad (M : M3) (z : ℂ) : ℂ :=
  ((dotProduct (affineToProj (complexToEuc z))
    (M.mulVec (affineToProj (complexToEuc z))) : ℝ) : ℂ)

private lemma complexQuad_symm_formulas {M : M3} (hM : M.IsSymm) :
    (complexQuad M 1 + complexQuad M (-1) + complexQuad M Complex.I + complexQuad M (-Complex.I) -
        4 * complexQuad M 0 = 2 * ((M 0 0 + M 1 1 : ℝ) : ℂ)) ∧
      (complexQuad M 1 + complexQuad M (-1) - complexQuad M Complex.I - complexQuad M (-Complex.I) -
        2 * Complex.I * (complexQuad M (1 + Complex.I) - complexQuad M 1 - complexQuad M Complex.I +
          complexQuad M 0) =
        2 * ((M 0 0 - M 1 1 : ℝ) : ℂ) - 4 * Complex.I * ((M 0 1 : ℝ) : ℂ)) ∧
      ((complexQuad M 1 - complexQuad M (-1)) -
        Complex.I * (complexQuad M Complex.I - complexQuad M (-Complex.I)) =
        4 * (((M 0 2 : ℝ) : ℂ) - Complex.I * ((M 1 2 : ℝ) : ℂ))) := by
  have hs : ∀ i j, M j i = M i j := fun i j ↦ congrFun (congrFun hM i) j
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp [complexQuad, affineToProj_def, complexToEuc_def, mulVec, dotProduct, Fin.sum_univ_three,
      hs 0 1, hs 0 2, hs 1 2]; ring)

private lemma isRectangularHyperbola_and_center_of_complexQuad {M : M3} (hM : M.IsSymm) (w : ℂ)
    (h1 : complexQuad M 1 + complexQuad M (-1) + complexQuad M Complex.I +
      complexQuad M (-Complex.I) - 4 * complexQuad M 0 = 0)
    (h2 : complexQuad M 1 + complexQuad M (-1) - complexQuad M Complex.I -
      complexQuad M (-Complex.I) - 2 * Complex.I * (complexQuad M (1 + Complex.I) -
        complexQuad M 1 - complexQuad M Complex.I + complexQuad M 0) ≠ 0)
    (h3 : (complexQuad M 1 + complexQuad M (-1) - complexQuad M Complex.I -
        complexQuad M (-Complex.I) - 2 * Complex.I * (complexQuad M (1 + Complex.I) -
          complexQuad M 1 - complexQuad M Complex.I + complexQuad M 0)) * w +
      ((complexQuad M 1 - complexQuad M (-1)) -
        Complex.I * (complexQuad M Complex.I - complexQuad M (-Complex.I))) = 0) :
    IsRectangularHyperbolaMatrix M ∧ IsConicCenter M (complexToEuc w) := by
  obtain ⟨hf1, hf2, hf3⟩ := complexQuad_symm_formulas hM
  have htr : M 0 0 + M 1 1 = 0 := by
    exact_mod_cast (mul_eq_zero.mp (hf1 ▸ h1 : 2 * ((M 0 0 + M 1 1 : ℝ) : ℂ) = 0)).resolve_left
      (by norm_num)
  have h11 : M 1 1 = -M 0 0 := by linarith
  have hf2' : 4 * (((M 0 0 : ℝ) : ℂ) - Complex.I * ((M 0 1 : ℝ) : ℂ)) ≠ 0 := by
    rw [hf2, h11, Complex.ofReal_sub, Complex.ofReal_neg] at h2; convert h2 using 1; ring
  have hnz : M 0 0 ≠ 0 ∨ M 0 1 ≠ 0 := by
    by_contra h0; push Not at h0; apply hf2'; simp [h0.1, h0.2]
  refine ⟨isRectangularHyperbolaMatrix_iff.mpr ⟨hM, htr, hnz⟩, ?_⟩
  rw [hf2, hf3, h11, Complex.ofReal_sub, Complex.ofReal_neg] at h3
  have hre := congrArg Complex.re h3; have him := congrArg Complex.im h3
  simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.zero_re, Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.mul_im,
    Complex.zero_im] at hre him
  rw [isConicCenter_iff, h11]; simp only [complexToEuc_apply_zero, complexToEuc_apply_one]
  exact ⟨by linarith, by linarith⟩

private lemma unit_bary_coord_re {x y z : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hxy : x - y ≠ 0) (hxz : x - z ≠ 0) (w : ℂ) :
    ((x * (w + y * z * star w - y - z) / ((x - y) * (x - z))).re : ℂ) =
      x * (w + y * z * star w - y - z) / ((x - y) * (x - z)) := by
  have hx0 := ne_zero_unit hx; have hy0 := ne_zero_unit hy; have hz0 := ne_zero_unit hz
  have hyx : y - x ≠ 0 := neg_ne_zero.mp (by convert hxy using 1; ring)
  have hzx : z - x ≠ 0 := neg_ne_zero.mp (by convert hxz using 1; ring)
  refine real_of_star_eq_self ?_
  simp only [star_div₀, star_mul, star_sub, star_add, star_star,
    star_eq_inv_unit hx, star_eq_inv_unit hy, star_eq_inv_unit hz]
  field_simp [hx0, hy0, hz0, hxy, hxz, hyx, hzx]; ring

private noncomputable def unitH2NumPoly (a b c d w : ℂ) : ℂ :=
  let p₀ := w + b * c * star w - b - c
  let p₁ := w + c * a * star w - c - a
  let p₂ := w + a * b * star w - a - b
  let qₐ := a ^ 4 - (b + c) * a ^ 3 + (b * c - d ^ 2) * a ^ 2 + (b + c) * d ^ 2 * a - b * c * d ^ 2
  (b * c - d ^ 2) * p₀ ^ 2 * (a ^ 2 * (b - a) * (c - a)) -
    (a * c - d ^ 2) * p₀ * p₁ * (a * b * (b - a) * (c - a)) -
    (a * b - d ^ 2) * p₀ * p₂ * (a * c * (b - a) * (c - a)) +
    qₐ * p₁ * p₂ * (b * c)

private lemma unitH2NumPoly_trace (a b c d : ℂ) :
    unitH2NumPoly a b c d 1 + unitH2NumPoly a b c d (-1) +
      unitH2NumPoly a b c d Complex.I + unitH2NumPoly a b c d (-Complex.I) -
      4 * unitH2NumPoly a b c d 0 = 0 := by
  dsimp only [unitH2NumPoly]
  simp only [star_one, star_neg, star_zero, Complex.star_def, Complex.conj_I]
  ring_nf; simp only [Complex.I_sq]; ring

private lemma unitH2NumPoly_fourPts (a b c d : ℂ) :
    unitH2NumPoly a b c d 1 + unitH2NumPoly a b c d (-1) -
      unitH2NumPoly a b c d Complex.I - unitH2NumPoly a b c d (-Complex.I) -
      2 * Complex.I * (unitH2NumPoly a b c d (1 + Complex.I) -
        unitH2NumPoly a b c d 1 - unitH2NumPoly a b c d Complex.I + unitH2NumPoly a b c d 0) =
      -8 * d ^ 2 * (a - b) ^ 2 * (a - c) ^ 2 := by
  dsimp only [unitH2NumPoly]
  simp only [star_add, star_one, star_neg, star_zero, Complex.star_def, Complex.conj_I]
  ring_nf; simp only [Complex.I_sq]; ring

private lemma unitH2NumPoly_center (a b c d : ℂ) :
    (-8 * d ^ 2 * (a - b) ^ 2 * (a - c) ^ 2) * ((b + c) / 2) +
      ((unitH2NumPoly a b c d 1 - unitH2NumPoly a b c d (-1)) -
        Complex.I *
          (unitH2NumPoly a b c d Complex.I - unitH2NumPoly a b c d (-Complex.I))) = 0 := by
  dsimp only [unitH2NumPoly]
  simp only [star_one, star_neg, Complex.star_def, Complex.conj_I]
  ring_nf; simp only [Complex.I_sq]; ring

private lemma unitCircle_H2_quad_formula {a b c d : ℂ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    let α₁ := if -b * c * d ^ 2 = -1 then Complex.I else 1 + star (-b * c * d ^ 2)
    let M := isogonalConicMatrix (complexToEuc a) (complexToEuc b) (complexToEuc c)
      (unitSymmHyp b c (d ^ 2))
    ∃ D : ℂ, D ≠ 0 ∧
      ∀ w : ℂ, D * complexQuad M w = -α₁ * (b - c) ^ 2 * unitH2NumPoly a b c d w := by
  intro α₁ M
  let A₀ := complexToEuc a; let B₀ := complexToEuc b; let C₀ := complexToEuc c
  have ha0 := ne_zero_unit ha; have hb0 := ne_zero_unit hb
  have hc0 := ne_zero_unit hc; have hd0 := ne_zero_unit hd
  have hab_ne : a - b ≠ 0 := sub_ne_zero.mpr hab; have hac_ne : a - c ≠ 0 := sub_ne_zero.mpr hac
  have hbc_ne : b - c ≠ 0 := sub_ne_zero.mpr hbc
  have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hca_ne : c - a ≠ 0 := sub_ne_zero.mpr hac.symm
  have hcb_ne : c - b ≠ 0 := sub_ne_zero.mpr hbc.symm
  have hu₁ : ‖d ^ 2‖ = 1 := by simp [hd]
  obtain ⟨_, _, hQ₁, hH₁b, hH₁c, _⟩ := unitSymmHyp_props hb hc hu₁
  dsimp only [α₁]
  generalize (if -b * c * d ^ 2 = -1 then Complex.I else 1 + star (-b * c * d ^ 2)) = α at hQ₁ ⊢
  have hABC0 : AffineIndependent ℝ ![A₀, B₀, C₀] :=
    affineIndependent_complexToEuc_of_unit_circle ha hb hc hab hac hbc
  let S := baryToAffineMatrix A₀ B₀ C₀; let M_bary := Sᵀ * unitSymmHyp b c (d ^ 2) * S
  let N₂ := isogonalConicBaryMatrix A₀ B₀ C₀ M_bary
  have hMb_sym : M_bary.IsSymm := isSymm_conj _ _ (complexConicMatrix_isSymm _ _ _ _)
  have hsMb : ∀ i j, M_bary j i = M_bary i j := fun i j ↦ congrFun (congrFun hMb_sym i) j
  let q₁ (z : ℂ) := dotProduct (affineToProj (complexToEuc z))
    ((unitSymmHyp b c (d ^ 2)).mulVec (affineToProj (complexToEuc z)))
  have hquad_eval (v : Fin 3 → ℝ) (z : ℂ) (s : ℝ)
      (hv : S.mulVec v = s • affineToProj (complexToEuc z)) :
      dotProduct v (M_bary.mulVec v) = s ^ 2 * q₁ z := by
    dsimp only [q₁, M_bary]; simp only [← dotProduct_mulVec_conj, hv, Matrix.mulVec_smul,
      dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
  obtain ⟨hcol0, hcol1, hcol2, hm01, hm02, hm12⟩ := baryToAffineMatrix_unit_cols_mids a b c
  have hMb11 : M_bary 1 1 = 0 := by
    have h1 := hquad_eval ![0, 1, 0] b 1 hcol1; dsimp only [q₁] at h1
    rw [isOnConic_iff.mp (isAffineOnConic_iff.mp hH₁b), mul_zero] at h1
    simpa [mulVec, dotProduct, Fin.sum_univ_three] using h1
  have hMb22 : M_bary 2 2 = 0 := by
    have h1 := hquad_eval ![0, 0, 1] c 1 hcol2; dsimp only [q₁] at h1
    rw [isOnConic_iff.mp (isAffineOnConic_iff.mp hH₁c), mul_zero] at h1
    simpa [mulVec, dotProduct, Fin.sum_univ_three] using h1
  have hMb00 : M_bary 0 0 = q₁ a := by
    simpa [mulVec, dotProduct, Fin.sum_univ_three] using hquad_eval ![1, 0, 0] a 1 hcol0
  have hMb12 : M_bary 1 2 = 2 * q₁ ((b + c) / 2) := by
    have h1 := hquad_eval ![0, 1, 1] ((b + c) / 2) 2 hm12
    simp only [mulVec, dotProduct, Fin.sum_univ_three, vec3_zero, vec3_one, vec3_two,
      hMb11, hMb22, hsMb 1 2] at h1; linarith
  have hMb01 : M_bary 0 1 = 2 * q₁ ((a + b) / 2) - M_bary 0 0 / 2 := by
    have h1 := hquad_eval ![1, 1, 0] ((a + b) / 2) 2 hm01
    simp only [mulVec, dotProduct, Fin.sum_univ_three, vec3_zero, vec3_one, vec3_two,
      hMb11, hsMb 0 1] at h1; linarith
  have hMb02 : M_bary 0 2 = 2 * q₁ ((a + c) / 2) - M_bary 0 0 / 2 := by
    have h1 := hquad_eval ![1, 0, 1] ((a + c) / 2) 2 hm02
    simp only [mulVec, dotProduct, Fin.sum_univ_three, vec3_zero, vec3_one, vec3_two,
      hMb22, hsMb 0 2] at h1; linarith
  let uc (z : ℂ) : ℂ := a * (z + b * c * star z - b - c) / ((a - b) * (a - c))
  let vc (z : ℂ) : ℂ := b * (z + c * a * star z - c - a) / ((b - c) * (b - a))
  let wc (z : ℂ) : ℂ := c * (z + a * b * star z - a - b) / ((c - a) * (c - b))
  have hS_inv (z : ℂ) :
      S⁻¹.mulVec (affineToProj (complexToEuc z)) = ![(uc z).re, (vc z).re, (wc z).re] := by
    have hmul : S.mulVec ![(uc z).re, (vc z).re, (wc z).re] = affineToProj (complexToEuc z) := by
      have hsum1 : uc z + vc z + wc z = 1 := by
        dsimp only [uc, vc, wc]; field_simp [hab_ne, hac_ne, hbc_ne, hba_ne, hca_ne, hcb_ne]; ring
      have hlin : uc z * a + vc z * b + wc z * c = z := by
        dsimp only [uc, vc, wc]; field_simp [hab_ne, hac_ne, hbc_ne, hba_ne, hca_ne, hcb_ne]; ring
      have huc_im : (uc z).im = 0 := by
        simpa [uc] using (congrArg Complex.im (unit_bary_coord_re ha hb hc hab_ne hac_ne z)).symm
      have hvc_im : (vc z).im = 0 := by
        simpa [vc] using (congrArg Complex.im (unit_bary_coord_re hb hc ha hbc_ne hba_ne z)).symm
      have hwc_im : (wc z).im = 0 := by
        simpa [wc] using (congrArg Complex.im (unit_bary_coord_re hc ha hb hca_ne hcb_ne z)).symm
      have hre1 := congrArg Complex.re hsum1; have hre2 := congrArg Complex.re hlin
      have him2 := congrArg Complex.im hlin
      simp only [Complex.add_re, Complex.mul_re, Complex.one_re, Complex.add_im, Complex.mul_im,
        huc_im, hvc_im, hwc_im] at hre1 hre2 him2
      ext i; fin_cases i <;> simp [S, A₀, B₀, C₀, baryToAffineMatrix_def, affineToProj_def,
        complexToEuc_def, mulVec, dotProduct, Fin.sum_univ_three] <;> linarith
    have hinvL : S⁻¹ * S = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (baryToAffineMatrix_det_ne_zero hABC0))
    calc S⁻¹.mulVec (affineToProj (complexToEuc z))
        = (S⁻¹ * S).mulVec ![(uc z).re, (vc z).re, (wc z).re] := by rw [← mulVec_mulVec, hmul]
      _ = ![(uc z).re, (vc z).re, (wc z).re] := by rw [hinvL, one_mulVec]
  have hQ_eval (z : ℂ) : complexQuad M z =
      (N₂ 0 0 : ℂ) * uc z ^ 2 + 2 * (N₂ 0 1 : ℂ) * uc z * vc z +
        2 * (N₂ 0 2 : ℂ) * uc z * wc z + 2 * (N₂ 1 2 : ℂ) * vc z * wc z := by
    have h1 : dotProduct (affineToProj (complexToEuc z))
        (M.mulVec (affineToProj (complexToEuc z))) =
        dotProduct (S⁻¹.mulVec (affineToProj (complexToEuc z)))
          (N₂.mulVec (S⁻¹.mulVec (affineToProj (complexToEuc z)))) := by
      dsimp only [M]
      rw [isogonalConicMatrix_def]
      simp only [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      rfl
    rw [hS_inv] at h1
    rw [show complexQuad M z = ↑(dotProduct ![(uc z).re, (vc z).re, (wc z).re]
      (N₂.mulVec ![(uc z).re, (vc z).re, (wc z).re])) from congrArg Complex.ofReal h1]
    simp only [N₂, isogonalConicBaryMatrix_def, mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.of_apply, vec3_zero, vec3_one, vec3_two]
    dsimp only [uc, vc, wc]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_zero, Complex.ofReal_ofNat,
      Complex.ofReal_div, Complex.ofReal_pow, unit_bary_coord_re ha hb hc hab_ne hac_ne z,
      unit_bary_coord_re hb hc ha hbc_ne hba_ne z,
      unit_bary_coord_re hc ha hb hca_ne hcb_ne z]; ring
  have h2q : ∀ w : ℂ, (q₁ w : ℂ) = (2 * (q₁ w : ℂ)) / 2 := fun w ↦ by ring
  have hN00 : (N₂ 0 0 : ℂ) = -α * (b - c) ^ 2 * (b * c - d ^ 2) * (c - a) ^ 2 * (a - b) ^ 2 /
      (2 * a ^ 2 * b ^ 2 * c ^ 2) := by
    simp only [N₂, isogonalConicBaryMatrix_def, Matrix.of_apply, vec3_zero, hMb12,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [h2q ((b + c) / 2)]; dsimp only [q₁, A₀, B₀, C₀]
    rw [hQ₁ ((b + c) / 2), unitCircle_side_sq hc ha, unitCircle_side_sq ha hb]
    simp only [star_div₀, star_add, star_ofNat, star_eq_inv_unit hb, star_eq_inv_unit hc]
    field_simp [ha0, hb0, hc0, hd0]; ring
  have hN01 : (N₂ 0 1 : ℂ) = α * (a - c) * (c - b) * (a * c - d ^ 2) * (b - c) ^ 2 *
      (a - b) ^ 2 / (4 * a ^ 2 * b ^ 2 * c ^ 2) := by
    simp only [N₂, isogonalConicBaryMatrix_def, Matrix.of_apply, vec3_zero, vec3_one, hMb02, hMb00,
      Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_ofNat]
    rw [h2q ((a + c) / 2), h2q a]; dsimp only [q₁, A₀, B₀, C₀]
    rw [hQ₁ ((a + c) / 2), hQ₁ a, unitCircle_side_sq hb hc, unitCircle_side_sq ha hb]
    simp only [star_div₀, star_add, star_ofNat, star_eq_inv_unit ha, star_eq_inv_unit hc]
    field_simp [ha0, hb0, hc0, hd0]; ring
  have hN02 : (N₂ 0 2 : ℂ) = α * (a - b) * (b - c) * (a * b - d ^ 2) * (b - c) ^ 2 *
      (c - a) ^ 2 / (4 * a ^ 2 * b ^ 2 * c ^ 2) := by
    simp only [N₂, isogonalConicBaryMatrix_def, Matrix.of_apply, vec3_zero, vec3_two, hMb01, hMb00,
      Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_ofNat]
    rw [h2q ((a + b) / 2), h2q a]; dsimp only [q₁, A₀, B₀, C₀]
    rw [hQ₁ ((a + b) / 2), hQ₁ a, unitCircle_side_sq hb hc, unitCircle_side_sq hc ha]
    simp only [star_div₀, star_add, star_ofNat, star_eq_inv_unit ha, star_eq_inv_unit hb]
    field_simp [ha0, hb0, hc0, hd0]; ring
  let qₐ : ℂ :=
    a ^ 4 - (b + c) * a ^ 3 + (b * c - d ^ 2) * a ^ 2 + (b + c) * d ^ 2 * a - b * c * d ^ 2
  have hN12 : (N₂ 1 2 : ℂ) = α * qₐ * (b - c) ^ 4 / (4 * a ^ 2 * b ^ 2 * c ^ 2) := by
    simp only [N₂, isogonalConicBaryMatrix_def, Matrix.of_apply, vec3_one, vec3_two, hMb00,
      Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
    rw [h2q a]; dsimp only [q₁, qₐ, B₀, C₀]
    rw [hQ₁ a, Complex.ofReal_pow (‖complexToEuc b -ᵥ complexToEuc c‖ ^ 2) 2,
      unitCircle_side_sq hb hc, star_eq_inv_unit ha]
    field_simp [ha0, hb0, hc0, hd0]; ring
  let p₀ (w : ℂ) := w + b * c * star w - b - c
  let p₁ (w : ℂ) := w + c * a * star w - c - a
  let p₂ (w : ℂ) := w + a * b * star w - a - b
  have huc_sq (w : ℂ) : (a * p₀ w / ((a - b) * (a - c))) ^ 2 *
      (-α * (b - c) ^ 2 * (b * c - d ^ 2) * (c - a) ^ 2 * (a - b) ^ 2 /
        (2 * a ^ 2 * b ^ 2 * c ^ 2)) =
      -α * (b - c) ^ 2 * (b * c - d ^ 2) * p₀ w ^ 2 / (2 * b ^ 2 * c ^ 2) := by
    dsimp only [p₀]; field_simp [ha0, hb0, hc0, hab_ne, hac_ne]; ring
  have huv (w : ℂ) : 2 * (α * (a - c) * (c - b) * (a * c - d ^ 2) * (b - c) ^ 2 * (a - b) ^ 2 /
        (4 * a ^ 2 * b ^ 2 * c ^ 2)) *
      (a * p₀ w / ((a - b) * (a - c))) * (b * p₁ w / ((b - c) * (b - a))) =
      α * (b - c) ^ 2 * (a * c - d ^ 2) * p₀ w * p₁ w / (2 * a * b * c ^ 2) := by
    dsimp only [p₀, p₁]; field_simp [ha0, hb0, hc0, hab_ne, hac_ne, hbc_ne, hba_ne]; ring
  have huw (w : ℂ) : 2 * (α * (a - b) * (b - c) * (a * b - d ^ 2) * (b - c) ^ 2 * (c - a) ^ 2 /
        (4 * a ^ 2 * b ^ 2 * c ^ 2)) *
      (a * p₀ w / ((a - b) * (a - c))) * (c * p₂ w / ((c - a) * (c - b))) =
      α * (b - c) ^ 2 * (a * b - d ^ 2) * p₀ w * p₂ w / (2 * a * b ^ 2 * c) := by
    dsimp only [p₀, p₂]; field_simp [ha0, hb0, hc0, hab_ne, hac_ne, hca_ne, hcb_ne]; ring
  have hvw (w : ℂ) : 2 * (α * qₐ * (b - c) ^ 4 / (4 * a ^ 2 * b ^ 2 * c ^ 2)) *
      (b * p₁ w / ((b - c) * (b - a))) * (c * p₂ w / ((c - a) * (c - b))) =
      -α * qₐ * (b - c) ^ 2 * p₁ w * p₂ w / (2 * a ^ 2 * b * c * (b - a) * (c - a)) := by
    dsimp only [p₁, p₂]; field_simp [hb0, hc0, hbc_ne, hba_ne, hca_ne, hcb_ne]; ring
  let D := 2 * a ^ 2 * b ^ 2 * c ^ 2 * (b - a) * (c - a)
  have hD0 : D ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (pow_ne_zero 2 ha0)) (pow_ne_zero 2 hb0)) (pow_ne_zero 2 hc0)) hba_ne) hca_ne
  have hd1 (X : ℂ) : D * (X / (2 * b ^ 2 * c ^ 2)) = X * (a ^ 2 * (b - a) * (c - a)) := by
    dsimp only [D]; field_simp [hb0, hc0]
  have hd2 (X : ℂ) : D * (X / (2 * a * b * c ^ 2)) = X * (a * b * (b - a) * (c - a)) := by
    dsimp only [D]; field_simp [ha0, hb0, hc0]
  have hd3 (X : ℂ) : D * (X / (2 * a * b ^ 2 * c)) = X * (a * c * (b - a) * (c - a)) := by
    dsimp only [D]; field_simp [ha0, hb0, hc0]
  have hd4 (X : ℂ) : D * (X / (2 * a ^ 2 * b * c * (b - a) * (c - a))) = X * (b * c) := by
    dsimp only [D]; field_simp [ha0, hb0, hc0, hba_ne, hca_ne]
  refine ⟨D, hD0, fun w ↦ ?_⟩
  rw [hQ_eval w, hN00, hN01, hN02, hN12]; dsimp only [uc, vc, wc]
  rw [mul_comm (-α * (b - c) ^ 2 * (b * c - d ^ 2) * (c - a) ^ 2 * (a - b) ^ 2 /
      (2 * a ^ 2 * b ^ 2 * c ^ 2)),
    huc_sq, huv, huw, hvw, mul_add, mul_add, mul_add, hd1, hd2, hd3, hd4,
    show -α * qₐ * (b - c) ^ 2 * p₁ w * p₂ w = (-α * (b - c) ^ 2) * qₐ * p₁ w * p₂ w by ring,
    show α * (b - c) ^ 2 = -(-α * (b - c) ^ 2) by ring]
  change _ = (-α * (b - c) ^ 2) * ((b * c - d ^ 2) * p₀ w ^ 2 * (a ^ 2 * (b - a) * (c - a)) -
    (a * c - d ^ 2) * p₀ w * p₁ w * (a * b * (b - a) * (c - a)) -
    (a * b - d ^ 2) * p₀ w * p₂ w * (a * c * (b - a) * (c - a)) +
    qₐ * p₁ w * p₂ w * (b * c))
  generalize p₀ w = x₀, p₁ w = x₁, p₂ w = x₂, qₐ = q, (-α * (b - c) ^ 2) = k
  ring

private lemma unitCircle_H2_props {a b c d : ℂ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    IsRectangularHyperbolaMatrix
      (isogonalConicMatrix (complexToEuc a) (complexToEuc b) (complexToEuc c)
        (unitSymmHyp b c (d ^ 2))) ∧
    IsConicCenter
      (isogonalConicMatrix (complexToEuc a) (complexToEuc b) (complexToEuc c)
        (unitSymmHyp b c (d ^ 2)))
      (complexToEuc ((b + c) / 2)) := by
  let A₀ := complexToEuc a; let B₀ := complexToEuc b; let C₀ := complexToEuc c
  let M := isogonalConicMatrix A₀ B₀ C₀ (unitSymmHyp b c (d ^ 2))
  let α₁ := if -b * c * d ^ 2 = -1 then Complex.I else 1 + star (-b * c * d ^ 2)
  obtain ⟨hα₁0, _⟩ := unitSymmHyp_star_alpha hb hc (u := d ^ 2) (by simp [hd])
  obtain ⟨D, hD0, hDw⟩ := unitCircle_H2_quad_formula ha hb hc hd hab hac hbc
  change ∀ w : ℂ, D * complexQuad M w = -α₁ * (b - c) ^ 2 * unitH2NumPoly a b c d w at hDw
  have htr0 : complexQuad M 1 + complexQuad M (-1) + complexQuad M Complex.I +
      complexQuad M (-Complex.I) - 4 * complexQuad M 0 = 0 := by
    apply mul_left_cancel₀ hD0
    simp only [mul_zero, mul_sub, mul_add, mul_left_comm D, hDw]
    linear_combination (-α₁ * (b - c) ^ 2) * unitH2NumPoly_trace a b c d
  have h4pts : D * (complexQuad M 1 + complexQuad M (-1) - complexQuad M Complex.I -
      complexQuad M (-Complex.I) - 2 * Complex.I * (complexQuad M (1 + Complex.I) -
        complexQuad M 1 - complexQuad M Complex.I + complexQuad M 0)) =
      -α₁ * (b - c) ^ 2 * (-8 * d ^ 2 * (a - b) ^ 2 * (a - c) ^ 2) := by
    simp only [mul_sub, mul_add, mul_left_comm D, hDw]
    linear_combination (-α₁ * (b - c) ^ 2) * unitH2NumPoly_fourPts a b c d
  have hcent0 : (complexQuad M 1 + complexQuad M (-1) - complexQuad M Complex.I -
      complexQuad M (-Complex.I) - 2 * Complex.I * (complexQuad M (1 + Complex.I) -
        complexQuad M 1 - complexQuad M Complex.I + complexQuad M 0)) * ((b + c) / 2) +
      ((complexQuad M 1 - complexQuad M (-1)) -
        Complex.I * (complexQuad M Complex.I - complexQuad M (-Complex.I))) = 0 := by
    apply mul_left_cancel₀ hD0
    rw [mul_zero, mul_add, ← mul_assoc D _ ((b + c) / 2), h4pts]
    simp only [mul_sub, mul_left_comm D, hDw]
    linear_combination (-α₁ * (b - c) ^ 2) * unitH2NumPoly_center a b c d
  refine isRectangularHyperbola_and_center_of_complexQuad
    (isogonalConicMatrix_isSymm A₀ B₀ C₀ _) ((b + c) / 2) htr0 ?_ hcent0
  intro h0; have h1 := congrArg (D * ·) h0; rw [mul_zero, h4pts] at h1
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hα₁0) (pow_ne_zero 2 (sub_ne_zero.mpr hbc)))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 (ne_zero_unit hd)))
      (pow_ne_zero 2 (sub_ne_zero.mpr hab))) (pow_ne_zero 2 (sub_ne_zero.mpr hac))) h1

private lemma dist_baryPoint_eq_iff_of_dist_eq {B C D O : P2} {R x y z : ℝ}
    (hB : dist B O = R) (hC : dist C O = R) (hD : dist D O = R) (hsum : x + y + z = 1) :
    dist (baryPoint B C D x y z) O = R ↔
      ‖C -ᵥ D‖ ^ 2 * y * z + ‖D -ᵥ B‖ ^ 2 * z * x + ‖B -ᵥ C‖ ^ 2 * x * y = 0 := by
  have hB' : ‖B - O‖ = R := dist_eq_norm B O ▸ hB
  have hC' : ‖C - O‖ = R := dist_eq_norm C O ▸ hC
  have hD' : ‖D - O‖ = R := dist_eq_norm D O ▸ hD
  have hdiff : baryPoint B C D x y z - O = x • (B - O) + y • (C - O) + z • (D - O) := by
    rw [baryPoint_eq_linear_combination B C D (hsum ▸ one_ne_zero),
      hsum, inv_one, one_mul, one_mul, one_mul,
      show (x • B + y • C + z • D) - O = (x • B + y • C + z • D) - (x + y + z) • O by
        rw [hsum, one_smul]]; module
  have hpair (U V : P2) (hU : ‖U - O‖ = R) (hV : ‖V - O‖ = R) :
      2 * inner ℝ (U - O) (V - O) = 2 * R ^ 2 - ‖U -ᵥ V‖ ^ 2 := by
    have h1 := norm_sub_sq_real (U - O) (V - O)
    rw [show (U - O) - (V - O) = U -ᵥ V by rw [vsub_eq_sub]; abel, hU, hV] at h1; linarith
  have hsq : dist (baryPoint B C D x y z) O ^ 2 - R ^ 2 =
      -(‖C -ᵥ D‖ ^ 2 * y * z + ‖D -ᵥ B‖ ^ 2 * z * x + ‖B -ᵥ C‖ ^ 2 * x * y) := by
    rw [dist_eq_norm, hdiff, norm_add_sq_real, norm_add_sq_real]
    simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hB', hC', hD']
    have hBC := hpair B C hB' hC'; have hCD := hpair C D hC' hD'; have hDB := hpair D B hD' hB'
    rw [real_inner_comm (B - O) (D - O)] at hDB
    linear_combination R ^ 2 * (by linear_combination (x + y + z + 1) * hsum :
      x ^ 2 + y ^ 2 + z ^ 2 + 2 * x * y + 2 * y * z + 2 * z * x = 1) +
      x * y * hBC + y * z * hCD + z * x * hDB
  rw [← sq_eq_sq₀ dist_nonneg (hB ▸ dist_nonneg), ← sub_eq_zero, hsq, neg_eq_zero]

/-- **Lemma 2.7**: for a cyclic quadrilateral `IsCyclicQuad A B C D O R` in general position
where `D` does not lie on the perpendicular bisector of `BC` (`dist D B ≠ dist D C`) and `A`
does not lie on the isogonal conjugate $\mathcal{H}_1$ of the perpendicular bisector of `BC`
with respect to $\triangle BCD$, both $\mathcal{H}_1$ and its isogonal conjugate $\mathcal{H}_2$
with respect to $\triangle ABC$ are rectangular hyperbolas whose unique center is
`midpoint ℝ B C`. -/
theorem perpBisector_isogonal_rectangularHyperbolas
    {A B C D O : P2} {R : ℝ} (h : IsCyclicQuad A B C D O R)
    (hD_perp : dist D B ≠ dist D C)
    (hA_not_H1 : ¬ IsAffineOnConic (perpBisectorIsogonalMatrix B C D) A) :
    let H₁ := perpBisectorIsogonalMatrix B C D
    let H₂ := isogonalConicMatrix A B C H₁
    IsRectangularHyperbolaMatrix H₁ ∧ IsRectangularHyperbolaMatrix H₂ ∧
    IsConicCenter H₁ (midpoint ℝ B C) ∧ IsConicCenter H₂ (midpoint ℝ B C) ∧
    (∀ c : P2, IsConicCenter H₁ c → c = midpoint ℝ B C) ∧
    (∀ c : P2, IsConicCenter H₂ c → c = midpoint ℝ B C) ∧
    IsAffineOnConic H₁ B ∧ IsAffineOnConic H₁ C ∧ IsAffineOnConic H₁ D ∧
    IsAffineOnConic H₂ B ∧ IsAffineOnConic H₂ C ∧
    (∀ X : P2, dist X B = dist X C →
      dist X h.subTriangleA.circumcenter ≠ h.subTriangleA.circumradius →
      IsAffineOnConic H₁ (isogonalConjugate h.affineIndependent_BCD X)) ∧
    (∀ P : P2, IsAffineOnConic H₁ P → P ≠ B → P ≠ C →
      dist P h.subTriangleD.circumcenter ≠ h.subTriangleD.circumradius →
      IsAffineOnConic H₂ (isogonalConjugate h.affineIndependent_ABC P)) ∧
    (∀ Q : P2, IsAffineOnConic H₂ Q → Q ≠ A → Q ≠ B → Q ≠ C →
      dist Q h.subTriangleD.circumcenter ≠ h.subTriangleD.circumradius →
      IsAffineOnConic H₁ (isogonalConjugate h.affineIndependent_ABC Q)) := by
  intro H₁ H₂
  obtain ⟨hR, hA, hB, hC, hD, hAB, hAC, _hAD, hBC, hBD, hCD⟩ := isCyclicQuad_iff.mp h
  let a := eucToComplex (simNormalize O R A); let b := eucToComplex (simNormalize O R B)
  let c := eucToComplex (simNormalize O R C); let d := eucToComplex (simNormalize O R D)
  have ha := norm_eucToComplex_simNormalize O hR hA
  have hb := norm_eucToComplex_simNormalize O hR hB
  have hc' := norm_eucToComplex_simNormalize O hR hC
  have hd := norm_eucToComplex_simNormalize O hR hD
  have hnorm (P : P2) : simNormalize O R P = complexToEuc (eucToComplex (simNormalize O R P)) :=
    (complexToEuc_eucToComplex _).symm
  obtain ⟨r₁, hr₁0, hH₁_unit⟩ := unitCircle_H1_params hb hc' hd
    (eucToComplex_simNormalize_ne O hR.ne' hBC) (eucToComplex_simNormalize_ne O hR.ne' hBD)
    (eucToComplex_simNormalize_ne O hR.ne' hCD)
  obtain ⟨hU₁_hyp, hU₁_cent, _, _, _, _⟩ :=
    unitSymmHyp_props hb hc' (u := d ^ 2) (by rw [norm_pow, hd, one_pow])
  obtain ⟨hU₂_hyp, hU₂_cent⟩ := unitCircle_H2_props ha hb hc' hd
    (eucToComplex_simNormalize_ne O hR.ne' hAB) (eucToComplex_simNormalize_ne O hR.ne' hAC)
    (eucToComplex_simNormalize_ne O hR.ne' hBC)
  let U₂ := isogonalConicMatrix (complexToEuc a) (complexToEuc b) (complexToEuc c)
    (unitSymmHyp b c (d ^ 2))
  have hH₁_push : conicPushforwardSim O R H₁ = (R ^ 4 * r₁) • unitSymmHyp b c (d ^ 2) := by
    rw [conicPushforwardSim_perpBisectorIsogonalMatrix O hR.ne' B C D h.affineIndependent_BCD,
      hnorm B, hnorm C, hnorm D, hH₁_unit, smul_smul]
  have hR4 : R ^ 4 ≠ 0 := pow_ne_zero 4 hR.ne'; have hsc₁ : R ^ 4 * r₁ ≠ 0 := mul_ne_zero hR4 hr₁0
  have hH₂_push : conicPushforwardSim O R H₂ = (R ^ 4 * (R ^ 4 * r₁)) • U₂ := by
    dsimp only [U₂]; rw [conicPushforwardSim_isogonalConicMatrix O hR.ne' A B C
      h.affineIndependent_ABC, hH₁_push, hnorm A, hnorm B, hnorm C,
      isogonalConicMatrix_smul, smul_smul]
  have hpull_props {M' U : M3} {r : ℝ} (hr : r ≠ 0) (hp : conicPushforwardSim O R M' = r • U)
      (hU : IsRectangularHyperbolaMatrix U) (hUc : IsConicCenter U (complexToEuc ((b + c) / 2))) :
      IsRectangularHyperbolaMatrix M' ∧ IsConicCenter M' (midpoint ℝ B C) := by
    have hrU := isRectangularHyperbolaMatrix_smul hU hr
    rw [show M' = conicPullbackSim O R (r • U) by
        rw [← hp, conicPullbackSim_conicPushforwardSim O hR.ne'],
      isConicCenter_conicPullbackSim_iff O hR.ne' (isRectangularHyperbolaMatrix_iff.mp hrU).1,
      isConicCenter_smul_iff hr, simNormalize_midpoint, hnorm B, hnorm C, complexToEuc_midpoint]
    exact ⟨isRectangularHyperbolaMatrix_conicPullbackSim O hR.ne' hrU, hUc⟩
  obtain ⟨hH₁_hyp, hcH₁⟩ := hpull_props hsc₁ hH₁_push hU₁_hyp hU₁_cent
  obtain ⟨hH₂_hyp, hcH₂⟩ := hpull_props (mul_ne_zero hR4 hsc₁) hH₂_push hU₂_hyp hU₂_cent
  have hH₁_verts := circumconicMatrix_vertices (perpBisectorBaryCoeffs B C D 0 * ‖C -ᵥ D‖ ^ 2)
    (perpBisectorBaryCoeffs B C D 1 * ‖D -ᵥ B‖ ^ 2)
    (perpBisectorBaryCoeffs B C D 2 * ‖B -ᵥ C‖ ^ 2)
  have hH₁V (P : P2) (v : Fin 3 → ℝ) (hv : baryToProj h.affineIndependent_BCD P = v)
      (h0 : IsOnConic (circumconicMatrix (perpBisectorBaryCoeffs B C D 0 * ‖C -ᵥ D‖ ^ 2)
        (perpBisectorBaryCoeffs B C D 1 * ‖D -ᵥ B‖ ^ 2)
        (perpBisectorBaryCoeffs B C D 2 * ‖B -ᵥ C‖ ^ 2)) v) : IsAffineOnConic H₁ P := by
    dsimp only [H₁]; rw [isAffineOnConic_iff, isOnConic_iff, perpBisectorIsogonalMatrix_def,
      baryConj_mulVec_baryToProj h.affineIndependent_BCD, hv]; exact isOnConic_iff.mp h0
  obtain ⟨hBv_bcd, hCv_bcd, hDv_bcd⟩ := baryToProj_verts h.affineIndependent_BCD
  have hH₁B := hH₁V B _ hBv_bcd hH₁_verts.1; have hH₁C := hH₁V C _ hCv_bcd hH₁_verts.2.1
  have hH₂_verts := isogonalConicMatrix_vertices_BC h.affineIndependent_ABC H₁
  have hBCD_perp : ∀ X : P2, dist X B = dist X C →
      dist X h.subTriangleA.circumcenter ≠ h.subTriangleA.circumradius →
      IsAffineOnConic H₁ (isogonalConjugate h.affineIndependent_BCD X) := fun X hXperp hXcirc ↦ by
    let u := perpBisectorBaryCoeffs B C D; let hBCD := h.affineIndependent_BCD
    have hBC_sq : ‖B -ᵥ C‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (vsub_ne_zero.mpr hBC))
    have hu0 : u 0 ≠ 0 := by simpa only [u, perpBisectorBaryCoeffs_zero, neg_ne_zero] using hBC_sq
    have hu1 : u 1 ≠ 0 := by simpa only [u, perpBisectorBaryCoeffs_one] using hBC_sq
    have hu2 : u 2 ≠ 0 := by
      simp only [u, perpBisectorBaryCoeffs_two, ← dist_eq_norm_vsub P2, sub_ne_zero]
      exact fun hsq ↦ hD_perp ((sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq)
    let p' := projIsogonal (‖C -ᵥ D‖ ^ 2) (‖D -ᵥ B‖ ^ 2) (‖B -ᵥ C‖ ^ 2) (baryToProj hBCD X)
    have hp'sum : p' 0 + p' 1 + p' 2 ≠ 0 := by
      intro hp0; apply hXcirc
      let x := baryToProj hBCD X 0; let y := baryToProj hBCD X 1; let z := baryToProj hBCD X 2
      have hsumX : x + y + z = 1 := by
        simpa only [x, y, z, Fin.sum_univ_three, add_assoc] using sum_baryToProj _ X
      rw [h.subTriangleA_centers.1, h.subTriangleA_centers.2.1,
        ← baryPoint_baryToProj_eq_self hBCD X, dist_baryPoint_eq_iff_of_dist_eq hB hC hD hsumX]
      simpa only [p', x, y, z, projIsogonal_zero, projIsogonal_one, projIsogonal_two] using hp0
    dsimp only [H₁]; rw [isAffineOnConic_iff, isOnConic_iff, perpBisectorIsogonalMatrix_def,
      baryConj_mulVec_baryToProj hBCD, ← isOnConic_iff,
      ← isOnConic_cartesianCircumconicMatrix_iff hBCD]
    exact ((isogonalConjugate_mem_line_or_circumconic hBCD
      (fun h0 ↦ hu0 (congrFun h0 0))).2 hu0 hu1 hu2).2.2.2.2.2 X
      ((mem_baryLine_perpBisectorBaryCoeffs_iff hBCD X).mpr hXperp) hp'sum
  have hcircABC : ∀ P : P2, dist P h.subTriangleD.circumcenter ≠ h.subTriangleD.circumradius →
      dist P (Affine.Simplex.circumcenter (⟨![A, B, C], h.affineIndependent_ABC⟩ :
        Affine.Triangle ℝ P2)) ≠ Affine.Simplex.circumradius
        (⟨![A, B, C], h.affineIndependent_ABC⟩ : Affine.Triangle ℝ P2) := fun P hP ↦ by
    rw [circumcenter_of_dist_eq hA hB hC h.affineIndependent_ABC,
      circumradius_of_dist_eq hA hB hC h.affineIndependent_ABC,
      h.subTriangleD_centers.1, h.subTriangleD_centers.2.1] at *; exact hP
  have hsymH₁ := (isRectangularHyperbolaMatrix_iff.mp hH₁_hyp).1
  refine ⟨hH₁_hyp, hH₂_hyp, hcH₁, hcH₂,
    fun c' hc' ↦ IsConicCenter.unique_of_isRectangularHyperbolaMatrix hH₁_hyp hc' hcH₁,
    fun c' hc' ↦ IsConicCenter.unique_of_isRectangularHyperbolaMatrix hH₂_hyp hc' hcH₂,
    hH₁B, hH₁C, hH₁V D _ hDv_bcd hH₁_verts.2.2, hH₂_verts.1, hH₂_verts.2, hBCD_perp,
    fun P hHP _ _ hPcirc ↦ isAffineOnConic_isogonalConicMatrix_of_isAffineOnConic
      h.affineIndependent_ABC hsymH₁ hH₁B hH₁C hHP (hcircABC P hPcirc),
    fun Q hHQ hQA hQB hQC hQcirc ↦ isAffineOnConic_of_isAffineOnConic_isogonalConicMatrix
      h.affineIndependent_ABC hsymH₁ hA_not_H1 hH₁B hH₁C hHQ hQA hQB hQC (hcircABC Q hQcirc)⟩

end PerpendicularBisectorIsogonals

end Papers.arxiv_2511_13298
