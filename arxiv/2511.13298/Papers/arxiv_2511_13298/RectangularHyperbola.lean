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
import Papers.arxiv_2511_13298.ProjectivePrelims

/-!
# Rectangular Circumhyperbolas and the Eight-Point Orthocenter Conic

Formalization of the rectangular hyperbola lemmas and Proposition 1.1 from
`arXiv:2511.13298v1` (`A_Family_of_Eight-Point_Conics_arXiv.tex`):

* Every rectangular hyperbola passing through the vertices of a triangle passes through its
  orthocenter (`orthocenter_isOnConic_rectangularHyperbola`).
* **Lemma 2.4**: If a rectangular hyperbola passes through four distinct points
  $A, B, C, D$ on a circle, then the midpoint of $H_D D$ is its unique center
  (`midpoint_orthocenter_isConicCenter_rectangularHyperbola`).
* **Proposition 1.1**: For any cyclic quadrilateral $ABCD$, the four
  vertices $A, B, C, D$ and the four sub-triangle orthocenters $H_A, H_B, H_C, H_D$ lie on a
  single rectangular hyperbola (`exists_rectangularHyperbola_vertices_and_orthocenters`).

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

end ComplexConicHelpers

/-! ### Orthocenter on a Rectangular Circumhyperbola and Lemma 2.4 -/

section OrthocenterAndCenter

private lemma unitCircle_three_points_coeffs {α β : ℂ} {δ : ℝ} {a b c : ℂ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hMa : IsAffineOnConic (complexConicMatrix α β 0 δ) (complexToEuc a))
    (hMb : IsAffineOnConic (complexConicMatrix α β 0 δ) (complexToEuc b))
    (hMc : IsAffineOnConic (complexConicMatrix α β 0 δ) (complexToEuc c)) :
    2 * (δ : ℂ) = -α * (a ^ 2 + b ^ 2 + c ^ 2 + a * b + b * c + c * a) - β * (a + b + c) ∧
      star β = α * (a + b) * (b + c) * (c + a) + β * (a * b + b * c + c * a) ∧
      β = -α * (a + b + c) - star α / (a * b * c) := by
  have hPa := (unit_isAffineOnConic_complexConicMatrix_iff ha).mp hMa
  have hPb := (unit_isAffineOnConic_complexConicMatrix_iff hb).mp hMb
  have hPc := (unit_isAffineOnConic_complexConicMatrix_iff hc).mp hMc
  have hQab : α * (a + b) * (a ^ 2 + b ^ 2) + β * (a ^ 2 + a * b + b ^ 2) +
      2 * (δ : ℂ) * (a + b) + star β = 0 :=
    (mul_eq_zero.mp (by linear_combination hPa - hPb)).resolve_left (sub_ne_zero.mpr hab)
  have hQac : α * (a + c) * (a ^ 2 + c ^ 2) + β * (a ^ 2 + a * c + c ^ 2) +
      2 * (δ : ℂ) * (a + c) + star β = 0 :=
    (mul_eq_zero.mp (by linear_combination hPa - hPc)).resolve_left (sub_ne_zero.mpr hac)
  have hδ : 2 * (δ : ℂ) =
      -α * (a ^ 2 + b ^ 2 + c ^ 2 + a * b + b * c + c * a) - β * (a + b + c) := by
    have hlin : (b - c) * (2 * (δ : ℂ) +
        α * (a ^ 2 + b ^ 2 + c ^ 2 + a * b + b * c + c * a) + β * (a + b + c)) = 0 := by
      linear_combination hQab - hQac
    linear_combination (mul_eq_zero.mp hlin).resolve_left (sub_ne_zero.mpr hbc)
  have hsβ : star β = α * (a + b) * (b + c) * (c + a) + β * (a * b + b * c + c * a) := by
    linear_combination hQab - (a + b) * hδ
  have habc0 := mul_ne_zero (mul_ne_zero (ne_zero_unit ha) (ne_zero_unit hb)) (ne_zero_unit hc)
  have hβ : β = -α * (a + b + c) - star α / (a * b * c) := by
    have hnum : (β + α * (a + b + c)) * (a * b * c) = -star α := by
      linear_combination hPa - a ^ 2 * hδ - a * hsβ
    linear_combination (eq_div_iff habc0).mpr hnum
  exact ⟨hδ, hsβ, hβ⟩

private lemma unitCircle_orthocenter_isAffineOnConic {α β : ℂ} {δ : ℝ} {a b c : ℂ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hMa : IsAffineOnConic (complexConicMatrix α β 0 δ) (complexToEuc a))
    (hMb : IsAffineOnConic (complexConicMatrix α β 0 δ) (complexToEuc b))
    (hMc : IsAffineOnConic (complexConicMatrix α β 0 δ) (complexToEuc c)) :
    IsAffineOnConic (complexConicMatrix α β 0 δ) (complexToEuc (a + b + c)) := by
  obtain ⟨hδ, hsβ, hβ⟩ := unitCircle_three_points_coeffs ha hb hc hab hac hbc hMa hMb hMc
  have ha0 := ne_zero_unit ha; have hb0 := ne_zero_unit hb; have hc0 := ne_zero_unit hc
  have hstar_h : star (a + b + c) = (a * b + b * c + c * a) / (a * b * c) := by
    simp only [star_add, star_eq_inv_unit ha, star_eq_inv_unit hb, star_eq_inv_unit hc]
    field_simp [ha0, hb0, hc0]; ring
  rw [complexConicMatrix_re_eq_zero_iff, hstar_h, hsβ, hδ, hβ]
  field_simp [mul_ne_zero (mul_ne_zero ha0 hb0) hc0]; ring

private lemma norm_eucToComplex_simNormalize (O : P2) {R : ℝ} (hR : 0 < R) {P : P2}
    (hP : dist P O = R) : ‖eucToComplex (simNormalize O R P)‖ = 1 := by
  rw [norm_eucToComplex, norm_simNormalize_eq_one O hR hP]

private lemma eucToComplex_simNormalize_ne (O : P2) {R : ℝ} (hR : R ≠ 0) {X Y : P2} (hXY : X ≠ Y) :
    eucToComplex (simNormalize O R X) ≠ eucToComplex (simNormalize O R Y) :=
  fun h ↦ hXY (simNormalize_injective O hR (eucToComplex_injective h))

private lemma simNormalize_orthocenter_unit {A B C O : P2} {R : ℝ} (hR : 0 < R)
    (hA : dist A O = R) (hB : dist B O = R) (hC : dist C O = R)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) (hABC : AffineIndependent ℝ ![A, B, C]) :
    simNormalize O R (Affine.Triangle.orthocenter ⟨![A, B, C], hABC⟩) =
      complexToEuc (eucToComplex (simNormalize O R A) +
        eucToComplex (simNormalize O R B) + eucToComplex (simNormalize O R C)) := by
  have hT_eq : simNormalizeTriangle O hR.ne' ⟨![A, B, C], hABC⟩ =
      unitCircleTriangle (norm_eucToComplex_simNormalize O hR hA)
        (norm_eucToComplex_simNormalize O hR hB) (norm_eucToComplex_simNormalize O hR hC)
        (eucToComplex_simNormalize_ne O hR.ne' hAB) (eucToComplex_simNormalize_ne O hR.ne' hAC)
        (eucToComplex_simNormalize_ne O hR.ne' hBC) := by
    ext i : 1; fin_cases i <;> simp [simNormalizeTriangle_points, unitCircleTriangle_points_zero,
      unitCircleTriangle_points_one, unitCircleTriangle_points_two, complexToEuc_eucToComplex]
  rw [← orthocenter_simNormalizeTriangle O hR ⟨![A, B, C], hABC⟩, hT_eq,
    orthocenter_unitCircleTriangle]

/-- **Orthocenter on a Rectangular Circumhyperbola**: if a symmetric $3 \times 3$ matrix `M`
satisfies `IsRectangularHyperbolaMatrix M` and passes through three pairwise distinct points
`A, B, C` on a circle `(O, R)` (`0 < R`), then `M` passes through the orthocenter of `△ABC`. -/
theorem orthocenter_isOnConic_rectangularHyperbola
    {M : M3} (hM : IsRectangularHyperbolaMatrix M)
    {A B C O : P2} {R : ℝ} (hR : 0 < R)
    (hA : dist A O = R) (hB : dist B O = R) (hC : dist C O = R)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hMA : IsAffineOnConic M A) (hMB : IsAffineOnConic M B) (hMC : IsAffineOnConic M C)
    {hABC : AffineIndependent ℝ ![A, B, C]} :
    IsAffineOnConic M (Affine.Triangle.orthocenter ⟨![A, B, C], hABC⟩) := by
  let M₀ := conicPushforwardSim O R M
  obtain ⟨α, β, δ, _, hM₀_eq⟩ := eq_complexConicMatrix_of_isRectangularHyperbola
    (isRectangularHyperbolaMatrix_conicPushforwardSim O hR.ne' hM)
  have hpush (P : P2) (hP : IsAffineOnConic M P) :
      IsAffineOnConic (complexConicMatrix α β 0 δ)
        (complexToEuc (eucToComplex (simNormalize O R P))) := by
    rw [← hM₀_eq, isAffineOnConic_conicPushforwardSim_iff O hR.ne', complexToEuc_eucToComplex,
      simDenormalize_simNormalize O hR.ne']; exact hP
  have hH_unit := unitCircle_orthocenter_isAffineOnConic
    (norm_eucToComplex_simNormalize O hR hA) (norm_eucToComplex_simNormalize O hR hB)
    (norm_eucToComplex_simNormalize O hR hC) (eucToComplex_simNormalize_ne O hR.ne' hAB)
    (eucToComplex_simNormalize_ne O hR.ne' hAC) (eucToComplex_simNormalize_ne O hR.ne' hBC)
    (hpush A hMA) (hpush B hMB) (hpush C hMC)
  rw [← hM₀_eq, isAffineOnConic_conicPushforwardSim_iff O hR.ne',
    ← simNormalize_orthocenter_unit hR hA hB hC hAB hAC hBC hABC,
    simDenormalize_simNormalize O hR.ne'] at hH_unit
  exact hH_unit

/-- **Lemma 2.4**: if `M` satisfies `IsRectangularHyperbolaMatrix M` and passes through four
pairwise distinct points `A, B, C, D` on a circle `(O, R)` (`0 < R`), then `midpoint ℝ H D`
(where `H` is the orthocenter of `△ABC`) is the unique center of `M`. -/
theorem midpoint_orthocenter_isConicCenter_rectangularHyperbola
    {M : M3} (hM : IsRectangularHyperbolaMatrix M)
    {A B C D O : P2} {R : ℝ} (hR : 0 < R)
    (hA : dist A O = R) (hB : dist B O = R) (hC : dist C O = R) (hD : dist D O = R)
    (hAB : A ≠ B) (hAC : A ≠ C) (hAD : A ≠ D) (hBC : B ≠ C) (hBD : B ≠ D) (hCD : C ≠ D)
    (hMA : IsAffineOnConic M A) (hMB : IsAffineOnConic M B)
    (hMC : IsAffineOnConic M C) (hMD : IsAffineOnConic M D)
    {hABC : AffineIndependent ℝ ![A, B, C]} :
    let H := Affine.Triangle.orthocenter ⟨![A, B, C], hABC⟩
    IsConicCenter M (midpoint ℝ H D) ∧
      ∀ c : P2, IsConicCenter M c → c = midpoint ℝ H D := by
  intro H
  let M₀ := conicPushforwardSim O R M
  have hM₀ := isRectangularHyperbolaMatrix_conicPushforwardSim O hR.ne' hM
  obtain ⟨α, β, δ, _, hM₀_eq⟩ := eq_complexConicMatrix_of_isRectangularHyperbola hM₀
  let a := eucToComplex (simNormalize O R A); let b := eucToComplex (simNormalize O R B)
  let c := eucToComplex (simNormalize O R C); let d := eucToComplex (simNormalize O R D)
  have hpush (P : P2) (hP : IsAffineOnConic M P) :
      IsAffineOnConic (complexConicMatrix α β 0 δ)
        (complexToEuc (eucToComplex (simNormalize O R P))) := by
    rw [← hM₀_eq, isAffineOnConic_conicPushforwardSim_iff O hR.ne', complexToEuc_eucToComplex,
      simDenormalize_simNormalize O hR.ne']; exact hP
  obtain ⟨hδc, _, _⟩ := unitCircle_three_points_coeffs
    (norm_eucToComplex_simNormalize O hR hA) (norm_eucToComplex_simNormalize O hR hB)
    (norm_eucToComplex_simNormalize O hR hC) (eucToComplex_simNormalize_ne O hR.ne' hAB)
    (eucToComplex_simNormalize_ne O hR.ne' hAC) (eucToComplex_simNormalize_ne O hR.ne' hBC)
    (hpush A hMA) (hpush B hMB) (hpush C hMC)
  obtain ⟨hδd, _, _⟩ := unitCircle_three_points_coeffs
    (norm_eucToComplex_simNormalize O hR hA) (norm_eucToComplex_simNormalize O hR hB)
    (norm_eucToComplex_simNormalize O hR hD) (eucToComplex_simNormalize_ne O hR.ne' hAB)
    (eucToComplex_simNormalize_ne O hR.ne' hAD) (eucToComplex_simNormalize_ne O hR.ne' hBD)
    (hpush A hMA) (hpush B hMB) (hpush D hMD)
  have hβ : β = -α * (a + b + c + d) := by
    have hlin : (c - d) * (β + α * (a + b + c + d)) = 0 := by
      dsimp only [a, b, c, d]; linear_combination hδc - hδd
    linear_combination (mul_eq_zero.mp hlin).resolve_left
      (sub_ne_zero.mpr (eucToComplex_simNormalize_ne O hR.ne' hCD))
  have hc₀ : IsConicCenter M₀ (simNormalize O R (midpoint ℝ H D)) := by
    rw [simNormalize_midpoint, simNormalize_orthocenter_unit hR hA hB hC hAB hAC hBC hABC,
      show simNormalize O R D = complexToEuc d by simp [d], complexToEuc_midpoint,
      show M₀ = complexConicMatrix α β 0 δ from hM₀_eq,
      isConicCenter_complexConicMatrix_iff, eucToComplex_complexToEuc, hβ]; ring
  have hc : IsConicCenter M (midpoint ℝ H D) := by
    rw [← conicPullbackSim_conicPushforwardSim O hR.ne' M]
    exact (isConicCenter_conicPullbackSim_iff O hR.ne'
      (isRectangularHyperbolaMatrix_iff.mp hM₀).1 (midpoint ℝ H D)).mpr hc₀
  exact ⟨hc, fun c' hc' ↦ IsConicCenter.unique_of_isRectangularHyperbolaMatrix hM hc' hc⟩

end OrthocenterAndCenter

/-! ### Proposition 1.1: Eight-Point Rectangular Circumhyperbola of a Cyclic Quadrilateral -/

section EightPointOrthocenterConic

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

private lemma unitCircle_four_points_hyperbola {a b c d : ℂ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1) :
    ∃ (α β : ℂ) (δ : ℝ), α ≠ 0 ∧
      IsAffineOnConic (complexConicMatrix α β 0 δ) (complexToEuc a) ∧
      IsAffineOnConic (complexConicMatrix α β 0 δ) (complexToEuc b) ∧
      IsAffineOnConic (complexConicMatrix α β 0 δ) (complexToEuc c) ∧
      IsAffineOnConic (complexConicMatrix α β 0 δ) (complexToEuc d) := by
  have ha0 := ne_zero_unit ha; have hb0 := ne_zero_unit hb
  have hc0 := ne_zero_unit hc; have hd0 := ne_zero_unit hd
  let w := a * b * c * d; have hw_norm : ‖w‖ = 1 := by simp [w, ha, hb, hc, hd]
  let α : ℂ := if w = -1 then Complex.I else 1 + star w
  obtain ⟨hα0, hstar_α⟩ := unit_alpha_props hw_norm
  change star α = w * α at hstar_α
  let s₂ := a * b + a * c + a * d + b * c + b * d + c * d
  have hstar_s₂ : star s₂ = s₂ / w := by
    simp only [s₂, w, star_add, star_mul, star_eq_inv_unit ha, star_eq_inv_unit hb,
      star_eq_inv_unit hc, star_eq_inv_unit hd]; field_simp [ha0, hb0, hc0, hd0]; ring
  have hself : star (α * s₂) = α * s₂ := by
    rw [star_mul, hstar_α, hstar_s₂]; field_simp [ne_zero_unit hw_norm]
  let β : ℂ := -α * (a + b + c + d); let δ : ℝ := ((α * s₂) / 2).re
  have h2δ : 2 * (δ : ℂ) = α * s₂ := by
    have hre := (add_star_eq_two_re ((α * s₂) / 2)).symm
    rw [star_div₀, hself, show star (2 : ℂ) = 2 by simp] at hre; linear_combination hre
  have hstar_β : star β = -α * (b * c * d + a * c * d + a * b * d + a * b * c) := by
    simp only [β, w, star_mul, star_neg, star_add, hstar_α, star_eq_inv_unit ha,
      star_eq_inv_unit hb, star_eq_inv_unit hc, star_eq_inv_unit hd]
    field_simp [ha0, hb0, hc0, hd0]
  have hroot (z : ℂ) (hz : ‖z‖ = 1) (hzmem : z = a ∨ z = b ∨ z = c ∨ z = d) :
      IsAffineOnConic (complexConicMatrix α β 0 δ) (complexToEuc z) := by
    rw [unit_isAffineOnConic_complexConicMatrix_iff hz, h2δ, hstar_β, hstar_α,
      show α * z ^ 4 + β * z ^ 3 + α * s₂ * z ^ 2 +
        -α * (b * c * d + a * c * d + a * b * d + a * b * c) * z + w * α =
        α * (z - a) * (z - b) * (z - c) * (z - d) by dsimp only [β, s₂, w]; ring]
    rcases hzmem with rfl | rfl | rfl | rfl <;> simp
  exact ⟨α, β, δ, hα0, hroot a ha (Or.inl rfl), hroot b hb (Or.inr (Or.inl rfl)),
    hroot c hc (Or.inr (Or.inr (Or.inl rfl))), hroot d hd (Or.inr (Or.inr (Or.inr rfl)))⟩

/-- **Proposition 1.1**: for any cyclic quadrilateral `IsCyclicQuad A B C D O R`, there exists a
rectangular hyperbola `M` (`IsRectangularHyperbolaMatrix M`) passing through all four vertices
`A, B, C, D` and all four sub-triangle orthocenters `H_A, H_B, H_C, H_D`. -/
theorem exists_rectangularHyperbola_vertices_and_orthocenters
    {A B C D O : P2} {R : ℝ} (h : IsCyclicQuad A B C D O R) :
    ∃ M : M3, IsRectangularHyperbolaMatrix M ∧
      IsAffineOnConic M A ∧ IsAffineOnConic M B ∧
      IsAffineOnConic M C ∧ IsAffineOnConic M D ∧
      IsAffineOnConic M h.subTriangleA.orthocenter ∧
      IsAffineOnConic M h.subTriangleB.orthocenter ∧
      IsAffineOnConic M h.subTriangleC.orthocenter ∧
      IsAffineOnConic M h.subTriangleD.orthocenter := by
  obtain ⟨hR, hA, hB, hC, hD, hAB, hAC, hAD, hBC, hBD, hCD⟩ := isCyclicQuad_iff.mp h
  obtain ⟨α, β, δ, hα0, hMa0, hMb0, hMc0, hMd0⟩ := unitCircle_four_points_hyperbola
    (norm_eucToComplex_simNormalize O hR hA) (norm_eucToComplex_simNormalize O hR hB)
    (norm_eucToComplex_simNormalize O hR hC) (norm_eucToComplex_simNormalize O hR hD)
  let M₀ := complexConicMatrix α β 0 δ; let M := conicPullbackSim O R M₀
  have hM : IsRectangularHyperbolaMatrix M := isRectangularHyperbolaMatrix_conicPullbackSim
    O hR.ne' ((isRectangularHyperbolaMatrix_complexConicMatrix_iff α β 0 δ).mpr ⟨rfl, hα0⟩)
  have hpull (P : P2)
      (hP0 : IsAffineOnConic M₀ (complexToEuc (eucToComplex (simNormalize O R P)))) :
      IsAffineOnConic M P := by
    rwa [isAffineOnConic_conicPullbackSim_iff, ← complexToEuc_eucToComplex (simNormalize O R P)]
  have horth {X Y Z : P2} (hX : dist X O = R) (hY : dist Y O = R) (hZ : dist Z O = R)
      (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z)
      (hMX0 : IsAffineOnConic M₀ (complexToEuc (eucToComplex (simNormalize O R X))))
      (hMY0 : IsAffineOnConic M₀ (complexToEuc (eucToComplex (simNormalize O R Y))))
      (hMZ0 : IsAffineOnConic M₀ (complexToEuc (eucToComplex (simNormalize O R Z)))) :
      IsAffineOnConic M (O + (X - O) + (Y - O) + (Z - O)) := by
    have hsum : simNormalize O R (O + (X - O) + (Y - O) + (Z - O)) =
        complexToEuc (eucToComplex (simNormalize O R X) +
          eucToComplex (simNormalize O R Y) + eucToComplex (simNormalize O R Z)) := by
      ext i; fin_cases i <;> simp [simNormalize_def, eucToComplex_def, complexToEuc_def,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply] <;> ring
    rw [isAffineOnConic_conicPullbackSim_iff, hsum]
    exact unitCircle_orthocenter_isAffineOnConic (norm_eucToComplex_simNormalize O hR hX)
      (norm_eucToComplex_simNormalize O hR hY) (norm_eucToComplex_simNormalize O hR hZ)
      (eucToComplex_simNormalize_ne O hR.ne' hXY) (eucToComplex_simNormalize_ne O hR.ne' hXZ)
      (eucToComplex_simNormalize_ne O hR.ne' hYZ) hMX0 hMY0 hMZ0
  rw [h.subTriangleA_centers.2.2, h.subTriangleB_centers.2.2,
    h.subTriangleC_centers.2.2, h.subTriangleD_centers.2.2]
  exact ⟨M, hM, hpull A hMa0, hpull B hMb0, hpull C hMc0, hpull D hMd0,
    horth hB hC hD hBC hBD hCD hMb0 hMc0 hMd0, horth hA hC hD hAC hAD hCD hMa0 hMc0 hMd0,
    horth hA hB hD hAB hAD hBD hMa0 hMb0 hMd0, horth hA hB hC hAB hAC hBC hMa0 hMb0 hMc0⟩

end EightPointOrthocenterConic

end Papers.arxiv_2511_13298
