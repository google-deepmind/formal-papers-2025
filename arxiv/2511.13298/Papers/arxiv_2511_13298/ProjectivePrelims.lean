module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kazimierz Chomicz, Miłosz Płatek, Konstanty Smolira, Dylan Wyrzykowski, "A Family of Eight-Point
Conics Associated with the Cyclic Quadrilateral", arXiv:2511.13298 (v1),
https://arxiv.org/abs/2511.13298. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Geometry.Euclidean.BarycentricLine
public import PaperLib.Geometry.Euclidean.ProjectiveConic
public import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# Projective Conic Preliminaries: Steiner's Theorem and Isogonal Conjugate of a Line

Formalization of the projective and Euclidean preliminaries in `arXiv:2511.13298v1`:
Steiner's theorem on projectively related pencils of lines and the projective and Euclidean
isogonal conjugate of a line.

## Main declarations
* Steiner's theorem: `pencilLine`, `steinerPoint`,
  `steiner_fixed_common_line_iff`, `steiner_fixed_common_line`, `steiner_nonfixed_conic`.
* Isogonal conjugate of a line: `projIsogonal`, `circumconicMatrix`,
  `projIsogonal_line_through_vertex`, `projIsogonal_line_avoiding_vertices`,
  `baryToProj`, `baryToProj_baryPoint`, `baryToAffineMatrix`, `cartesianCircumconicMatrix`,
  `isOnConic_cartesianCircumconicMatrix_iff`, `isogonalConjugate_mem_line_or_circumconic`.

## Source correspondence
`A_Family_of_Eight-Point_Conics_arXiv.tex` (`arXiv:2511.13298v1`):
* Lemma 2.1: `pencilLine`, `steinerPoint`, `steiner_fixed_common_line_iff`,
  `steiner_fixed_common_line`, `steiner_nonfixed_conic`.
* Lemma 2.2: `projIsogonal`, `circumconicMatrix`, `projIsogonal_line_through_vertex`,
  `projIsogonal_line_avoiding_vertices`, `isogonalConjugate_mem_line_or_circumconic`.

## Formalization Notes
None.
-/

public section

open scoped Matrix LinearAlgebra.Projectivization

namespace Papers.arxiv_2511_13298

open EuclideanGeometry Matrix

/-! ### Section 1: Steiner's Theorem -/

section SteinerDefs
variable {K : Type*} [CommRing K]

/-- Line $s L_1 + u L_2$ in the projective pencil spanned by homogeneous lines $L_1, L_2$. -/
def pencilLine (L₁ L₂ : Fin 3 → K) (s u : K) : Fin 3 → K :=
  s • L₁ + u • L₂

/-- Definitional unfolding of `EuclideanGeometry.pencilLine`. -/
theorem pencilLine_def (L₁ L₂ : Fin 3 → K) (s u : K) :
    pencilLine L₁ L₂ s u = s • L₁ + u • L₂ := by rfl

@[simp, grind =]
theorem pencilLine_apply (L₁ L₂ : Fin 3 → K) (s u : K) (i : Fin 3) :
    pencilLine L₁ L₂ s u i = s * L₁ i + u * L₂ i := by rfl

/-- Intersection point $x(s, u) \times_3 \phi(x(s, u))$ of corresponding lines in the pencils
spanned by $(L_1, L_2)$ and $(M_1, M_2)$ under the $2 \times 2$ projectivity matrix `A`. -/
def steinerPoint (L₁ L₂ M₁ M₂ : Fin 3 → K) (A : Matrix (Fin 2) (Fin 2) K) (s u : K) : Fin 3 → K :=
  pencilLine L₁ L₂ s u ⨯₃
    pencilLine M₁ M₂ ((A.mulVec ![s, u]) 0) ((A.mulVec ![s, u]) 1)

/-- Definitional unfolding of `EuclideanGeometry.steinerPoint`. -/
theorem steinerPoint_def (L₁ L₂ M₁ M₂ : Fin 3 → K) (A : Matrix (Fin 2) (Fin 2) K) (s u : K) :
    steinerPoint L₁ L₂ M₁ M₂ A s u =
      pencilLine L₁ L₂ s u ⨯₃
        pencilLine M₁ M₂ ((A.mulVec ![s, u]) 0) ((A.mulVec ![s, u]) 1) := by rfl

/-- Homogeneity of degree $2$ of `steinerPoint` under simultaneous scaling of $(s, u)$. -/
theorem steinerPoint_smul (L₁ L₂ M₁ M₂ : Fin 3 → K) (A : Matrix (Fin 2) (Fin 2) K) (t s u : K) :
    steinerPoint L₁ L₂ M₁ M₂ A (t * s) (t * u) = t ^ 2 • steinerPoint L₁ L₂ M₁ M₂ A s u := by
  ext i; fin_cases i <;>
    simp [steinerPoint_def, pencilLine_def, cross_apply, mulVec, dotProduct,
      Fin.sum_univ_two] <;> ring

end SteinerDefs

section SteinerField
variable {K : Type*} [Field K]

private lemma isSymm_conj_aux {M A : Matrix (Fin 3) (Fin 3) K} (hM : M.IsSymm) :
    (Aᵀ * M * A).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose, hM.eq]
  simp only [Matrix.mul_assoc]

private lemma det_inv_ne_zero_aux {A : Matrix (Fin 3) (Fin 3) K} (hA : A.det ≠ 0) :
    A⁻¹.det ≠ 0 := by
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hA

private lemma det_conj_ne_zero_aux {M A : Matrix (Fin 3) (Fin 3) K}
    (hM : M.det ≠ 0) (hA : A.det ≠ 0) : (Aᵀ * M * A).det ≠ 0 := by
  simp only [Matrix.det_mul, Matrix.det_transpose]
  exact mul_ne_zero (mul_ne_zero hA hM) hA

private lemma mulVec_eq_zero_of_det_ne_zero_aux {A : Matrix (Fin 3) (Fin 3) K}
    (hA : A.det ≠ 0) {v : Fin 3 → K} (hv : A.mulVec v = 0) : v = 0 := by
  have h := congrArg A⁻¹.mulVec hv
  rwa [mulVec_mulVec, nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA), one_mulVec, mulVec_zero] at h

private lemma exists_smul_eq_of_cross_eq_zero {u v : Fin 3 → K}
    (hu : u ≠ 0) (h : u ⨯₃ v = 0) : ∃ c : K, v = c • u := by
  by_contra hnot
  have hli : LinearIndependent K ![u, v] := by
    rw [LinearIndependent.pair_iff' hu]
    intro c hc
    exact hnot ⟨c, hc.symm⟩
  exact (crossProduct_ne_zero_iff_linearIndependent.mpr hli) h

private lemma pencil_span_of_dot_eq_zero {P L₁ L₂ L : Fin 3 → K}
    (hP : P ≠ 0) (hL₁P : dotProduct L₁ P = 0) (hL₂P : dotProduct L₂ P = 0)
    (hL₁₂ : L₁ ⨯₃ L₂ ≠ 0) (hLP : dotProduct L P = 0) :
    ∃ s u : K, L = pencilLine L₁ L₂ s u := by
  have hdet0 : Matrix.det ![L₁, L₂, L] = 0 := by
    by_contra hdet
    exact hP (mulVec_eq_zero_of_det_ne_zero_aux (A := Matrix.of ![L₁, L₂, L]) hdet
      (by ext i; fin_cases i; exacts [hL₁P, hL₂P, hLP]))
  obtain ⟨c, hc0, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
    (show (Matrix.of ![L₁, L₂, L])ᵀ.det = 0 by rw [Matrix.det_transpose]; exact hdet0)
  have hlin : c 0 • L₁ + c 1 • L₂ + c 2 • L = 0 := by
    ext i; simpa [mulVec, dotProduct, Fin.sum_univ_three, mul_comm] using congrFun hMc i
  have hc2 : c 2 ≠ 0 := by
    intro h2
    have h12 : c 0 • L₁ + c 1 • L₂ = 0 := by simpa [h2] using hlin
    have hli := crossProduct_ne_zero_iff_linearIndependent.mp hL₁₂
    have h01 := LinearIndependent.pair_iff.mp hli (c 0) (c 1) h12
    exact hc0 (by ext i; fin_cases i; exacts [h01.1, h01.2, h2])
  refine ⟨-(c 0 / c 2), -(c 1 / c 2), ?_⟩
  ext i; have hi := congrFun hlin i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
  simp only [pencilLine_apply]; field_simp [hc2]; linear_combination hi

private lemma pencilLine_eq_zero_iff {L₁ L₂ : Fin 3 → K} (hL₁₂ : L₁ ⨯₃ L₂ ≠ 0) {s u : K} :
    pencilLine L₁ L₂ s u = 0 ↔ s = 0 ∧ u = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hs, hu⟩ ↦ by simp [pencilLine_def, hs, hu]⟩
  have hli := crossProduct_ne_zero_iff_linearIndependent.mp hL₁₂
  exact LinearIndependent.pair_iff.mp hli s u h

private lemma cross_cross_zero_of_dot_zero {u v w : Fin 3 → K}
    (huw : dotProduct u w = 0) (hvw : dotProduct v w = 0) :
    w ⨯₃ (u ⨯₃ v) = 0 := by
  simp only [dotProduct, Fin.sum_univ_three] at huw hvw
  ext i; fin_cases i
  · change w 1 * (u 0 * v 1 - u 1 * v 0) - w 2 * (u 2 * v 0 - u 0 * v 2) = 0
    linear_combination u 0 * hvw - v 0 * huw
  · change w 2 * (u 1 * v 2 - u 2 * v 1) - w 0 * (u 0 * v 1 - u 1 * v 0) = 0
    linear_combination u 1 * hvw - v 1 * huw
  · change w 0 * (u 2 * v 0 - u 0 * v 2) - w 1 * (u 1 * v 2 - u 2 * v 1) = 0
    linear_combination u 2 * hvw - v 2 * huw

private lemma cross_eq_smul_of_dot_eq_zero {P L₁ L₂ : Fin 3 → K}
    (hP : P ≠ 0) (hL₁P : dotProduct L₁ P = 0) (hL₂P : dotProduct L₂ P = 0)
    (hL₁₂ : L₁ ⨯₃ L₂ ≠ 0) : ∃ c : K, c ≠ 0 ∧ L₁ ⨯₃ L₂ = c • P := by
  obtain ⟨c, hc⟩ := exists_smul_eq_of_cross_eq_zero hP (cross_cross_zero_of_dot_zero hL₁P hL₂P)
  exact ⟨c, fun h0 ↦ hL₁₂ (by rw [h0, zero_smul] at hc; exact hc), hc⟩

private lemma pair_ne_zero_of_mat_det_ne_zero {M : Matrix (Fin 2) (Fin 2) K} (hM : M.det ≠ 0)
    {s u : K} (hsu : s ≠ 0 ∨ u ≠ 0) :
    (M.mulVec ![s, u]) 0 ≠ 0 ∨ (M.mulVec ![s, u]) 1 ≠ 0 := by
  by_contra h; push Not at h
  have hv := congrArg M⁻¹.mulVec (by ext i; fin_cases i; exacts [h.1, h.2] : M.mulVec ![s, u] = 0)
  rw [mulVec_mulVec, nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM), one_mulVec, mulVec_zero] at hv
  exact hsu.elim (fun h' ↦ h' (congrFun hv 0)) (fun h' ↦ h' (congrFun hv 1))

private lemma steiner_standard_reduction {P Q L₁ L₂ M₁ M₂ : Fin 3 → K}
    (hPQ : P ⨯₃ Q ≠ 0)
    (hL₁P : dotProduct L₁ P = 0) (hL₂P : dotProduct L₂ P = 0) (hL₁₂ : L₁ ⨯₃ L₂ ≠ 0)
    (hM₁Q : dotProduct M₁ Q = 0) (hM₂Q : dotProduct M₂ Q = 0) (hM₁₂ : M₁ ⨯₃ M₂ ≠ 0)
    {A : Matrix (Fin 2) (Fin 2) K} (hA : A.det ≠ 0) :
    ∃ (S : Matrix (Fin 3) (Fin 3) K) (B : Matrix (Fin 2) (Fin 2) K) (a b c d : K),
      S.det ≠ 0 ∧ B.det ≠ 0 ∧ a * d - b * c ≠ 0 ∧
      S.mulVec ![1, 0, 0] = P ∧ S.mulVec ![0, 0, 1] = Q ∧
      (∀ s u : K,
        let v := B.mulVec ![s, u]
        steinerPoint L₁ L₂ M₁ M₂ A s u =
          S.det⁻¹ • S.mulVec
            ![-v 1 * (a * v 0 + b * v 1),
              v 1 * (c * v 0 + d * v 1),
              -v 0 * (c * v 0 + d * v 1)]) := by
  have hP0 : P ≠ 0 := fun h ↦ hPQ (by simp [h])
  have hQ0 : Q ≠ 0 := fun h ↦ hPQ (by simp [h])
  let K0 : Fin 3 → K := P ⨯₃ Q
  have hK0P : dotProduct K0 P = 0 := by rw [dotProduct_comm]; exact dot_self_cross P Q
  have hK0Q : dotProduct K0 Q = 0 := by rw [dotProduct_comm]; exact dot_cross_self P Q
  obtain ⟨s₁, u₁, hK0L⟩ := pencil_span_of_dot_eq_zero hP0 hL₁P hL₂P hL₁₂ hK0P
  obtain ⟨t₁, w₁, hK0M⟩ := pencil_span_of_dot_eq_zero hQ0 hM₁Q hM₂Q hM₁₂ hK0Q
  have hsu₁ : s₁ ≠ 0 ∨ u₁ ≠ 0 := by
    by_contra h; push Not at h
    exact hPQ (by change K0 = 0; rw [hK0L, h.1, h.2]; simp [pencilLine_def])
  have htw₁ : t₁ ≠ 0 ∨ w₁ ≠ 0 := by
    by_contra h; push Not at h
    exact hPQ (by change K0 = 0; rw [hK0M, h.1, h.2]; simp [pencilLine_def])
  obtain ⟨s₂, u₂, hdetL⟩ : ∃ s₂ u₂ : K, s₁ * u₂ - u₁ * s₂ ≠ 0 :=
    hsu₁.elim (fun h ↦ ⟨0, 1, by simp [h]⟩) (fun h ↦ ⟨1, 0, by simp [h]⟩)
  obtain ⟨t₂, w₂, hdetM⟩ : ∃ t₂ w₂ : K, t₁ * w₂ - w₁ * t₂ ≠ 0 :=
    htw₁.elim (fun h ↦ ⟨0, 1, by simp [h]⟩) (fun h ↦ ⟨1, 0, by simp [h]⟩)
  let L' := pencilLine L₁ L₂ s₂ u₂; let M' := pencilLine M₁ M₂ t₂ w₂
  have hL'P : dotProduct L' P = 0 := by
    simp [L', pencilLine_def, add_dotProduct, smul_dotProduct, hL₁P, hL₂P]
  have hM'Q : dotProduct M' Q = 0 := by
    simp [M', pencilLine_def, add_dotProduct, smul_dotProduct, hM₁Q, hM₂Q]
  have hKL' : K0 ⨯₃ L' ≠ 0 := by
    have : K0 ⨯₃ L' = (s₁ * u₂ - u₁ * s₂) • (L₁ ⨯₃ L₂) := by
      rw [hK0L]; ext i; fin_cases i <;> simp [L', pencilLine_def, cross_apply] <;> ring
    rw [this]; exact smul_ne_zero hdetL hL₁₂
  have hKM' : K0 ⨯₃ M' ≠ 0 := by
    have : K0 ⨯₃ M' = (t₁ * w₂ - w₁ * t₂) • (M₁ ⨯₃ M₂) := by
      rw [hK0M]; ext i; fin_cases i <;> simp [M', pencilLine_def, cross_apply] <;> ring
    rw [this]; exact smul_ne_zero hdetM hM₁₂
  have hL'Q : dotProduct L' Q ≠ 0 := fun h0 ↦ by
    obtain ⟨c, hc0, hc⟩ := cross_eq_smul_of_dot_eq_zero hP0 hK0P hL'P hKL'
    have hq := cross_cross_zero_of_dot_zero hK0Q h0
    rw [hc, map_smul, ← cross_anticomm P Q, smul_neg, neg_eq_zero] at hq
    exact hPQ ((smul_eq_zero.mp hq).resolve_left hc0)
  have hM'P : dotProduct M' P ≠ 0 := fun h0 ↦ by
    obtain ⟨c, hc0, hc⟩ := cross_eq_smul_of_dot_eq_zero hQ0 hK0Q hM'Q hKM'
    have hp := cross_cross_zero_of_dot_zero hK0P h0
    rw [hc, map_smul] at hp
    exact hPQ ((smul_eq_zero.mp hp).resolve_left hc0)
  let R0 : Fin 3 → K := L' ⨯₃ M'
  have hK0R0 : dotProduct K0 R0 ≠ 0 := fun h0 ↦ by
    have hM'L' : dotProduct M' (K0 ⨯₃ L') = 0 := by
      rw [triple_product_permutation, triple_product_eq_det, ← triple_product_eq_det]; exact h0
    obtain ⟨c, hc0, hc⟩ := cross_eq_smul_of_dot_eq_zero hP0 hK0P hL'P hKL'
    rw [hc, dotProduct_smul, smul_eq_mul] at hM'L'
    exact hM'P ((mul_eq_zero.mp hM'L').resolve_left hc0)
  let R : Fin 3 → K := (dotProduct K0 R0)⁻¹ • R0
  have hK0R : dotProduct K0 R = 1 := by rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hK0R0]
  have hL'R : dotProduct L' R = 0 := by
    rw [dotProduct_smul, smul_eq_mul, dot_self_cross L' M', mul_zero]
  have hM'R : dotProduct M' R = 0 := by
    rw [dotProduct_smul, smul_eq_mul, dot_cross_self L' M', mul_zero]
  let S : Matrix (Fin 3) (Fin 3) K := (Matrix.of ![P, R, Q])ᵀ
  let T : Matrix (Fin 3) (Fin 3) K :=
    Matrix.of ![(dotProduct M' P)⁻¹ • M', K0, (dotProduct L' Q)⁻¹ • L']
  have hTS : T * S = 1 := by
    ext i j
    have hij : (T * S) i j = dotProduct (T i) (![P, R, Q] j) := by
      simp [S, Matrix.mul_apply, dotProduct, Fin.sum_univ_three]
    rw [hij]; fin_cases i <;> fin_cases j
    · change dotProduct ((dotProduct M' P)⁻¹ • M') P = 1
      rw [smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ hM'P]
    · change dotProduct ((dotProduct M' P)⁻¹ • M') R = 0
      rw [smul_dotProduct, smul_eq_mul, hM'R, mul_zero]
    · change dotProduct ((dotProduct M' P)⁻¹ • M') Q = 0
      rw [smul_dotProduct, smul_eq_mul, hM'Q, mul_zero]
    · change dotProduct K0 P = 0; exact hK0P
    · change dotProduct K0 R = 1; exact hK0R
    · change dotProduct K0 Q = 0; exact hK0Q
    · change dotProduct ((dotProduct L' Q)⁻¹ • L') P = 0
      rw [smul_dotProduct, smul_eq_mul, hL'P, mul_zero]
    · change dotProduct ((dotProduct L' Q)⁻¹ • L') R = 0
      rw [smul_dotProduct, smul_eq_mul, hL'R, mul_zero]
    · change dotProduct ((dotProduct L' Q)⁻¹ • L') Q = 1
      rw [smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ hL'Q]
  have hSdet : S.det ≠ 0 := fun h0 ↦ by
    have h1 := congrArg Matrix.det hTS; rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1
    exact one_ne_zero h1.symm
  have hSinv : S⁻¹ = T := by
    calc S⁻¹ = 1 * S⁻¹ := (Matrix.one_mul _).symm
      _ = (T * S) * S⁻¹ := by rw [hTS]
      _ = T * (S * S⁻¹) := Matrix.mul_assoc _ _ _
      _ = T := by rw [Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hSdet), Matrix.mul_one]
  have hSinv_row : ∀ x y z : K, (S⁻¹)ᵀ.mulVec ![x, y, z] =
      x • ((dotProduct M' P)⁻¹ • M') + y • K0 + z • ((dotProduct L' Q)⁻¹ • L') := fun x y z ↦ by
    rw [hSinv]; ext i; fin_cases i <;> simp [T, mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  let P_L : Matrix (Fin 2) (Fin 2) K :=
    Matrix.of ![![s₁, (dotProduct L' Q)⁻¹ * s₂], ![u₁, (dotProduct L' Q)⁻¹ * u₂]]
  have hPL_det : P_L.det ≠ 0 := by
    rw [det_fin_two]; simp only [P_L, Matrix.of_apply, Matrix.cons_val]
    rw [show s₁ * ((dotProduct L' Q)⁻¹ * u₂) - (dotProduct L' Q)⁻¹ * s₂ * u₁ =
      (dotProduct L' Q)⁻¹ * (s₁ * u₂ - u₁ * s₂) by ring]
    exact mul_ne_zero (inv_ne_zero hL'Q) hdetL
  let P_M : Matrix (Fin 2) (Fin 2) K :=
    Matrix.of ![![t₁, (dotProduct M' P)⁻¹ * t₂], ![w₁, (dotProduct M' P)⁻¹ * w₂]]
  have hPM_det : P_M.det ≠ 0 := by
    rw [det_fin_two]; simp only [P_M, Matrix.of_apply, Matrix.cons_val]
    rw [show t₁ * ((dotProduct M' P)⁻¹ * w₂) - (dotProduct M' P)⁻¹ * t₂ * w₁ =
      (dotProduct M' P)⁻¹ * (t₁ * w₂ - w₁ * t₂) by ring]
    exact mul_ne_zero (inv_ne_zero hM'P) hdetM
  let B := P_L⁻¹; let C := P_M⁻¹
  have hBdet : B.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hPL_det
  have hCdet : C.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hPM_det
  let A' := C * A * P_L
  have hA'det : A'.det ≠ 0 := by
    simp only [A', Matrix.det_mul]; exact mul_ne_zero (mul_ne_zero hCdet hA) hPL_det
  let a := A' 0 0; let b := A' 0 1; let c := A' 1 0; let d := A' 1 1
  have habcd : a * d - b * c ≠ 0 := by rwa [← det_fin_two]
  have hPL_B : ∀ s u : K, P_L.mulVec (B.mulVec ![s, u]) = ![s, u] := fun s u ↦ by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv P_L (isUnit_iff_ne_zero.mpr hPL_det), one_mulVec]
  have hPM_C : ∀ t w : K, P_M.mulVec (C.mulVec ![t, w]) = ![t, w] := fun t w ↦ by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv P_M (isUnit_iff_ne_zero.mpr hPM_det), one_mulVec]
  have hL_eq : ∀ s u : K,
      pencilLine L₁ L₂ s u = (S⁻¹)ᵀ.mulVec ![0, (B.mulVec ![s, u]) 0, (B.mulVec ![s, u]) 1] := by
    intro s u
    have hv0 : s₁ * (B.mulVec ![s, u]) 0 + (dotProduct L' Q)⁻¹ * s₂ * (B.mulVec ![s, u]) 1 = s := by
      simpa [P_L, mulVec, dotProduct, Fin.sum_univ_two] using congrFun (hPL_B s u) 0
    have hv1 : u₁ * (B.mulVec ![s, u]) 0 + (dotProduct L' Q)⁻¹ * u₂ * (B.mulVec ![s, u]) 1 = u := by
      simpa [P_L, mulVec, dotProduct, Fin.sum_univ_two] using congrFun (hPL_B s u) 1
    rw [hSinv_row, zero_smul, zero_add, hK0L]; ext i
    simp only [pencilLine_apply, L', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc s * L₁ i + u * L₂ i = (s₁ * (B.mulVec ![s, u]) 0 +
          (dotProduct L' Q)⁻¹ * s₂ * (B.mulVec ![s, u]) 1) * L₁ i + (u₁ * (B.mulVec ![s, u]) 0 +
          (dotProduct L' Q)⁻¹ * u₂ * (B.mulVec ![s, u]) 1) * L₂ i := by rw [hv0, hv1]
      _ = _ := by ring
  have hM_eq : ∀ t w : K,
      pencilLine M₁ M₂ t w = (S⁻¹)ᵀ.mulVec ![(C.mulVec ![t, w]) 1, (C.mulVec ![t, w]) 0, 0] := by
    intro t w
    have hv0 : t₁ * (C.mulVec ![t, w]) 0 + (dotProduct M' P)⁻¹ * t₂ * (C.mulVec ![t, w]) 1 = t := by
      simpa [P_M, mulVec, dotProduct, Fin.sum_univ_two] using congrFun (hPM_C t w) 0
    have hv1 : w₁ * (C.mulVec ![t, w]) 0 + (dotProduct M' P)⁻¹ * w₂ * (C.mulVec ![t, w]) 1 = w := by
      simpa [P_M, mulVec, dotProduct, Fin.sum_univ_two] using congrFun (hPM_C t w) 1
    rw [hSinv_row, zero_smul, add_zero, hK0M]; ext i
    simp only [pencilLine_apply, M', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc t * M₁ i + w * M₂ i = (t₁ * (C.mulVec ![t, w]) 0 +
          (dotProduct M' P)⁻¹ * t₂ * (C.mulVec ![t, w]) 1) * M₁ i + (w₁ * (C.mulVec ![t, w]) 0 +
          (dotProduct M' P)⁻¹ * w₂ * (C.mulVec ![t, w]) 1) * M₂ i := by rw [hv0, hv1]
      _ = _ := by ring
  have hCA_eq : ∀ s u : K, C.mulVec (A.mulVec ![s, u]) =
      ![a * (B.mulVec ![s, u]) 0 + b * (B.mulVec ![s, u]) 1,
        c * (B.mulVec ![s, u]) 0 + d * (B.mulVec ![s, u]) 1] := by
    intro s u
    have hmul : C.mulVec (A.mulVec ![s, u]) = A'.mulVec (B.mulVec ![s, u]) := by
      rw [mulVec_mulVec, mulVec_mulVec]; congr 1
      calc C * A = C * A * (P_L * B) := by
            rw [Matrix.mul_nonsing_inv P_L (isUnit_iff_ne_zero.mpr hPL_det), Matrix.mul_one]
        _ = A' * B := by simp only [A', Matrix.mul_assoc]
    rw [hmul]; ext i; fin_cases i <;> simp [a, b, c, d, mulVec, dotProduct, Fin.sum_univ_two]
  have hcross_S : ∀ x y : Fin 3 → K,
      ((S⁻¹)ᵀ.mulVec x) ⨯₃ ((S⁻¹)ᵀ.mulVec y) = S.det⁻¹ • S.mulVec (x ⨯₃ y) := by
    intro x y; rw [crossProduct_mulVec]
    have hadj : ((S⁻¹)ᵀ).adjugateᵀ = S.det⁻¹ • S := by
      have h1 : (S⁻¹)ᵀ * ((S⁻¹)ᵀ).adjugate = S.det⁻¹ • (1 : Matrix (Fin 3) (Fin 3) K) := by
        have hdetSinv : ((S⁻¹)ᵀ).det = S.det⁻¹ := by
          rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
        rw [← hdetSinv]
        exact mul_adjugate _
      have h2 := congrArg (Sᵀ * ·) h1
      rw [← Matrix.mul_assoc, ← Matrix.transpose_mul,
        Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hSdet),
        Matrix.transpose_one, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at h2
      simpa [Matrix.transpose_smul] using congrArg Matrix.transpose h2
    rw [hadj, smul_mulVec]
  refine ⟨S, B, a, b, c, d, hSdet, hBdet, habcd,
    by ext i; fin_cases i <;> simp [S, mulVec, dotProduct, Fin.sum_univ_three],
    by ext i; fin_cases i <;> simp [S, mulVec, dotProduct, Fin.sum_univ_three], ?_⟩
  intro s u
  rw [steinerPoint_def, hL_eq s u, hM_eq ((A.mulVec ![s, u]) 0) ((A.mulVec ![s, u]) 1),
    show ![(A.mulVec ![s, u]) 0, (A.mulVec ![s, u]) 1] = A.mulVec ![s, u] by
      ext i; fin_cases i <;> rfl,
    hCA_eq s u, hcross_S]
  congr 2; ext i; fin_cases i <;> simp [cross_apply]

/-- Equivalence between `φ` fixing the common line `P ⨯₃ Q` and vanishing of `steinerPoint` at
some nonzero parameter `(s, u)`. -/
theorem steiner_fixed_common_line_iff {P Q L₁ L₂ M₁ M₂ : Fin 3 → K}
    (hPQ : P ⨯₃ Q ≠ 0)
    (hL₁P : dotProduct L₁ P = 0) (hL₂P : dotProduct L₂ P = 0) (hL₁₂ : L₁ ⨯₃ L₂ ≠ 0)
    (hM₁Q : dotProduct M₁ Q = 0) (hM₂Q : dotProduct M₂ Q = 0) (hM₁₂ : M₁ ⨯₃ M₂ ≠ 0)
    {A : Matrix (Fin 2) (Fin 2) K} (hA : A.det ≠ 0) :
    (∃ s₀ u₀ : K, (s₀ ≠ 0 ∨ u₀ ≠ 0) ∧
      (∃ c₁ : K, pencilLine L₁ L₂ s₀ u₀ = c₁ • (P ⨯₃ Q)) ∧
      (∃ c₂ : K, pencilLine M₁ M₂ ((A.mulVec ![s₀, u₀]) 0) ((A.mulVec ![s₀, u₀]) 1) =
        c₂ • (P ⨯₃ Q))) ↔
    (∃ s₀ u₀ : K, (s₀ ≠ 0 ∨ u₀ ≠ 0) ∧ steinerPoint L₁ L₂ M₁ M₂ A s₀ u₀ = 0) := by
  constructor
  · rintro ⟨s₀, u₀, hsu, ⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩
    exact ⟨s₀, u₀, hsu, by rw [steinerPoint_def, hc₁, hc₂, map_smul, map_smul,
      LinearMap.smul_apply, cross_self, smul_zero, smul_zero]⟩
  · rintro ⟨s₀, u₀, hsu, hzero⟩
    have hLne : pencilLine L₁ L₂ s₀ u₀ ≠ 0 := by
      intro h0
      have hli := (pencilLine_eq_zero_iff hL₁₂).mp h0
      exact hsu.elim (fun h ↦ h hli.1) (fun h ↦ h hli.2)
    obtain ⟨μ, hμ⟩ := exists_smul_eq_of_cross_eq_zero hLne hzero
    have hLP : dotProduct (pencilLine L₁ L₂ s₀ u₀) P = 0 := by
      simp [pencilLine_def, add_dotProduct, smul_dotProduct, hL₁P, hL₂P]
    have hMQ : dotProduct (pencilLine M₁ M₂ ((A.mulVec ![s₀, u₀]) 0) ((A.mulVec ![s₀, u₀]) 1)) Q =
        0 := by simp [pencilLine_def, add_dotProduct, smul_dotProduct, hM₁Q, hM₂Q]
    have hMne : pencilLine M₁ M₂ ((A.mulVec ![s₀, u₀]) 0) ((A.mulVec ![s₀, u₀]) 1) ≠ 0 :=
      fun h0 ↦ by
        have hli := (pencilLine_eq_zero_iff hM₁₂).mp h0
        exact (pair_ne_zero_of_mat_det_ne_zero hA hsu).elim (· hli.1) (· hli.2)
    have hμ0 : μ ≠ 0 := fun h ↦ hMne (by rw [hμ, h, zero_smul])
    have hLQ : dotProduct (pencilLine L₁ L₂ s₀ u₀) Q = 0 := by
      rw [hμ, smul_dotProduct, smul_eq_mul] at hMQ
      exact (mul_eq_zero.mp hMQ).resolve_left hμ0
    have hcross : (P ⨯₃ Q) ⨯₃ pencilLine L₁ L₂ s₀ u₀ = 0 := by
      rw [← cross_anticomm (pencilLine L₁ L₂ s₀ u₀) (P ⨯₃ Q),
        cross_cross_zero_of_dot_zero
          (dotProduct_comm P (pencilLine L₁ L₂ s₀ u₀) ▸ hLP)
          (dotProduct_comm Q (pencilLine L₁ L₂ s₀ u₀) ▸ hLQ), neg_zero]
    obtain ⟨c₁, hc₁⟩ := exists_smul_eq_of_cross_eq_zero hPQ hcross
    exact ⟨s₀, u₀, hsu, ⟨c₁, hc₁⟩, ⟨μ * c₁, by rw [hμ, hc₁, smul_smul]⟩⟩

/-- **Steiner's Theorem (Part 1, fixed common line)**: if the projectivity `A` between the pencils
through distinct points `P` and `Q` fixes their joining line `P ⨯₃ Q`, then the intersections
`steinerPoint L₁ L₂ M₁ M₂ A s u` lie on a straight line `Γ ≠ 0`, and there is a linear projective
parametrization `T : (Fin 2 → K) →ₗ[K] (Fin 3 → K)` with `Γ ⬝ᵥ T v = 0`, `steinerPoint` equal to
a linear factor times `T ![s, u]`, and `T` inducing a bijection between nonzero parameters up to
scaling and nonzero points on `Γ` up to scaling. -/
theorem steiner_fixed_common_line {P Q L₁ L₂ M₁ M₂ : Fin 3 → K}
    (hPQ : P ⨯₃ Q ≠ 0)
    (hL₁P : dotProduct L₁ P = 0) (hL₂P : dotProduct L₂ P = 0) (hL₁₂ : L₁ ⨯₃ L₂ ≠ 0)
    (hM₁Q : dotProduct M₁ Q = 0) (hM₂Q : dotProduct M₂ Q = 0) (hM₁₂ : M₁ ⨯₃ M₂ ≠ 0)
    {A : Matrix (Fin 2) (Fin 2) K} (hA : A.det ≠ 0)
    (hfix : ∃ s₀ u₀ : K, (s₀ ≠ 0 ∨ u₀ ≠ 0) ∧
      (∃ c₁ : K, pencilLine L₁ L₂ s₀ u₀ = c₁ • (P ⨯₃ Q)) ∧
      (∃ c₂ : K, pencilLine M₁ M₂ ((A.mulVec ![s₀, u₀]) 0) ((A.mulVec ![s₀, u₀]) 1) =
        c₂ • (P ⨯₃ Q))) :
    ∃ (Γ : Fin 3 → K) (T : (Fin 2 → K) →ₗ[K] (Fin 3 → K)) (α : (Fin 2 → K) →ₗ[K] K),
      Γ ≠ 0 ∧ α ≠ 0 ∧
      Function.Injective T ∧
      (∀ v : Fin 2 → K, dotProduct Γ (T v) = 0) ∧
      (∀ s u : K, steinerPoint L₁ L₂ M₁ M₂ A s u = α ![s, u] • T ![s, u]) ∧
      (∀ s u : K, dotProduct Γ (steinerPoint L₁ L₂ M₁ M₂ A s u) = 0) ∧
      (∀ X : Fin 3 → K, dotProduct Γ X = 0 → ∃! v : Fin 2 → K, T v = X) := by
  obtain ⟨S, B, a, b, c, d, hSdet, hBdet, habcd, _, _, hSteiner⟩ :=
    steiner_standard_reduction hPQ hL₁P hL₂P hL₁₂ hM₁Q hM₂Q hM₁₂ hA
  obtain ⟨s₀, u₀, hsu₀, hzero₀⟩ :=
    (steiner_fixed_common_line_iff hPQ hL₁P hL₂P hL₁₂ hM₁Q hM₂Q hM₁₂ hA).mp hfix
  have hSteiner0 := hSteiner s₀ u₀; rw [hzero₀] at hSteiner0
  have hv0_ne := pair_ne_zero_of_mat_det_ne_zero hBdet hsu₀
  have hSvec0 := mulVec_eq_zero_of_det_ne_zero_aux hSdet
    ((smul_eq_zero.mp hSteiner0.symm).resolve_left (inv_ne_zero hSdet))
  have hc0 : c = 0 := by
    set v := B.mulVec ![s₀, u₀]
    have h0 := congrFun hSvec0 0; have h1 := congrFun hSvec0 1; have h2 := congrFun hSvec0 2
    simp only [Matrix.cons_val, Pi.zero_apply] at h0 h1 h2
    by_cases hv1 : v 1 = 0
    · have hv0 : v 0 ≠ 0 := hv0_ne.elim id fun h ↦ (h hv1).elim
      rw [hv1, mul_zero, add_zero] at h2
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left
        (neg_ne_zero.mpr hv0))).resolve_right hv0
    · have hl1 := (mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr hv1)
      have hl2 := (mul_eq_zero.mp h1).resolve_left hv1
      have hv0 := (mul_eq_zero.mp (by linear_combination d * hl1 - b * hl2 :
        (a * d - b * c) * v 0 = 0)).resolve_left habcd
      have hd0 : d = 0 := (mul_eq_zero.mp (by simpa [hv0] using hl2)).resolve_right hv1
      have hb0 : b = 0 := (mul_eq_zero.mp (by simpa [hv0] using hl1)).resolve_right hv1
      exact (habcd (by simp [hd0, hb0])).elim
  have hd0 : d ≠ 0 := right_ne_zero_of_mul (by simpa [hc0] using habcd)
  let Γ₀ : Fin 3 → K := ![d, b, -a]; let Γ : Fin 3 → K := (S⁻¹)ᵀ.mulVec Γ₀
  let T₀ : (Fin 2 → K) →ₗ[K] (Fin 3 → K) :=
    { toFun := fun v ↦ ![-a * v 0 - b * v 1, d * v 1, -d * v 0]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }
  let T : (Fin 2 → K) →ₗ[K] (Fin 3 → K) :=
    ((Matrix.toLin' (S.det⁻¹ • S)).comp T₀).comp (Matrix.toLin' B)
  let α : (Fin 2 → K) →ₗ[K] K := (LinearMap.proj 1).comp (Matrix.toLin' B)
  have hΓne : Γ ≠ 0 := fun h0 ↦ hd0 (congrFun (mulVec_eq_zero_of_det_ne_zero_aux
    (by rw [Matrix.det_transpose]; exact det_inv_ne_zero_aux hSdet) h0) 0)
  have hαne : α ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun f : (Fin 2 → K) →ₗ[K] K ↦ f (B⁻¹.mulVec ![0, 1])) h0
    simp only [α, LinearMap.comp_apply, Matrix.toLin'_apply, LinearMap.proj_apply,
      LinearMap.zero_apply, mulVec_mulVec,
      Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hBdet), one_mulVec] at h1
    exact one_ne_zero h1
  have hT_eval : ∀ v : Fin 2 → K, T v = S.det⁻¹ • S.mulVec (T₀ (B.mulVec v)) := fun v ↦ by
    simp [T]
  have hT_inj : Function.Injective T := fun v₁ v₂ hEq ↦ by
    rw [hT_eval, hT_eval] at hEq
    have h2 : T₀ (B.mulVec v₁) = T₀ (B.mulVec v₂) := sub_eq_zero.mp <|
      mulVec_eq_zero_of_det_ne_zero_aux hSdet (by
        rw [mulVec_sub]; apply sub_eq_zero.mpr
        have h := congrArg (S.det • ·) hEq
        rwa [smul_smul, smul_smul, mul_inv_cancel₀ hSdet, one_smul, one_smul] at h)
    have hBv : B.mulVec v₁ = B.mulVec v₂ := by
      ext i; fin_cases i
      · exact mul_left_cancel₀ (neg_ne_zero.mpr hd0) (congrFun h2 2)
      · exact mul_left_cancel₀ hd0 (congrFun h2 1)
    simpa [mulVec_mulVec, nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hBdet)] using
      congrArg B⁻¹.mulVec hBv
  have hdot_S : ∀ x : Fin 3 → K, dotProduct Γ (S.mulVec x) = dotProduct Γ₀ x := fun x ↦ by
    rw [dotProduct_mulVec, ← mulVec_transpose]
    have : Sᵀ.mulVec ((S⁻¹)ᵀ.mulVec Γ₀) = Γ₀ := by
      rw [mulVec_mulVec, ← Matrix.transpose_mul,
        Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hSdet), Matrix.transpose_one, one_mulVec]
    rw [this]
  have hΓT : ∀ v : Fin 2 → K, dotProduct Γ (T v) = 0 := fun v ↦ by
    rw [hT_eval, dotProduct_smul, smul_eq_mul, hdot_S]
    simp only [Γ₀, T₀, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val]; ring
  have hfactor : ∀ s u : K, steinerPoint L₁ L₂ M₁ M₂ A s u = α ![s, u] • T ![s, u] := fun s u ↦ by
    rw [hSteiner s u, hT_eval, smul_comm]; congr 1; rw [← mulVec_smul]; congr 1
    change _ = (B.mulVec ![s, u]) 1 • T₀ (B.mulVec ![s, u])
    ext i; fin_cases i <;> simp [T₀, hc0] <;> ring
  refine ⟨Γ, T, α, hΓne, hαne, hT_inj, hΓT, hfactor, fun s u ↦ by
    rw [hfactor s u, dotProduct_smul, smul_eq_mul, hΓT, mul_zero], ?_⟩
  intro X hΓX
  let Y : Fin 3 → K := S.det • S⁻¹.mulVec X
  have hSY : S.det⁻¹ • S.mulVec Y = X := by
    rw [mulVec_smul, smul_smul, inv_mul_cancel₀ hSdet, one_smul, mulVec_mulVec,
      Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hSdet), one_mulVec]
  have hΓ₀Y : dotProduct Γ₀ Y = 0 := by
    have h2 : dotProduct Γ (S.det⁻¹ • S.mulVec Y) = S.det⁻¹ * dotProduct Γ₀ Y := by
      rw [dotProduct_smul, smul_eq_mul, hdot_S]
    rw [hSY, hΓX] at h2; exact (mul_eq_zero.mp h2.symm).resolve_left (inv_ne_zero hSdet)
  let w : Fin 2 → K := ![-(Y 2 / d), Y 1 / d]
  have hT₀w : T₀ w = Y := by
    ext i; fin_cases i
    · change -a * (-(Y 2 / d)) - b * (Y 1 / d) = Y 0
      simp only [Γ₀, dotProduct, Fin.sum_univ_three, Matrix.cons_val] at hΓ₀Y
      field_simp [hd0]; linear_combination -hΓ₀Y
    · change d * (Y 1 / d) = Y 1; exact mul_div_cancel₀ _ hd0
    · change -d * (-(Y 2 / d)) = Y 2; rw [neg_mul_neg]; exact mul_div_cancel₀ _ hd0
  have hTw : T (B⁻¹.mulVec w) = X := by
    rw [hT_eval, mulVec_mulVec, Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hBdet),
      one_mulVec, hT₀w, hSY]
  exact ⟨B⁻¹.mulVec w, hTw, fun v' hv' ↦ hT_inj (hv'.trans hTw.symm)⟩

/-- **Steiner's Theorem (Part 2, non-fixed common line)**: over a field $K$ with $(2 : K) \ne 0$,
if the projectivity `A` between pencils through distinct points `P` and `Q` does not fix `P ⨯₃ Q`,
then there exists a nonsingular symmetric conic matrix `M` passing through `P` and `Q` such that
`steinerPoint L₁ L₂ M₁ M₂ A` maps nonzero parameter pairs `(s, u)` onto nonzero points of `M`,
inducing a bijection on projective classes (`ℙ¹ → {X ∈ M}`). -/
theorem steiner_nonfixed_conic (h2 : (2 : K) ≠ 0) {P Q L₁ L₂ M₁ M₂ : Fin 3 → K}
    (hPQ : P ⨯₃ Q ≠ 0)
    (hL₁P : dotProduct L₁ P = 0) (hL₂P : dotProduct L₂ P = 0) (hL₁₂ : L₁ ⨯₃ L₂ ≠ 0)
    (hM₁Q : dotProduct M₁ Q = 0) (hM₂Q : dotProduct M₂ Q = 0) (hM₁₂ : M₁ ⨯₃ M₂ ≠ 0)
    {A : Matrix (Fin 2) (Fin 2) K} (hA : A.det ≠ 0)
    (hnfix : ¬ ∃ s₀ u₀ : K, (s₀ ≠ 0 ∨ u₀ ≠ 0) ∧
      (∃ c₁ : K, pencilLine L₁ L₂ s₀ u₀ = c₁ • (P ⨯₃ Q)) ∧
      (∃ c₂ : K, pencilLine M₁ M₂ ((A.mulVec ![s₀, u₀]) 0) ((A.mulVec ![s₀, u₀]) 1) =
        c₂ • (P ⨯₃ Q))) :
    ∃ M : Matrix (Fin 3) (Fin 3) K,
      M.IsSymm ∧ M.det ≠ 0 ∧
      IsOnConic M P ∧ IsOnConic M Q ∧
      (∀ s u : K, (s ≠ 0 ∨ u ≠ 0) → steinerPoint L₁ L₂ M₁ M₂ A s u ≠ 0) ∧
      (∀ s u : K, IsOnConic M (steinerPoint L₁ L₂ M₁ M₂ A s u)) ∧
      (∀ X : Fin 3 → K, X ≠ 0 → IsOnConic M X →
        ∃ (s u μ : K), (s ≠ 0 ∨ u ≠ 0) ∧ μ ≠ 0 ∧
          X = μ • steinerPoint L₁ L₂ M₁ M₂ A s u) ∧
      (∀ s₁ u₁ s₂ u₂ μ : K, (s₁ ≠ 0 ∨ u₁ ≠ 0) → (s₂ ≠ 0 ∨ u₂ ≠ 0) → μ ≠ 0 →
        steinerPoint L₁ L₂ M₁ M₂ A s₁ u₁ = μ • steinerPoint L₁ L₂ M₁ M₂ A s₂ u₂ →
        ∃ t : K, t ≠ 0 ∧ s₁ = t * s₂ ∧ u₁ = t * u₂) := by
  obtain ⟨S, B, a, b, c, d, hSdet, hBdet, habcd, hSP, hSQ, hSteiner⟩ :=
    steiner_standard_reduction hPQ hL₁P hL₂P hL₁₂ hM₁Q hM₂Q hM₁₂ hA
  have hne0 : ∀ s u : K, (s ≠ 0 ∨ u ≠ 0) → steinerPoint L₁ L₂ M₁ M₂ A s u ≠ 0 := fun s u hsu h0 ↦
    hnfix ((steiner_fixed_common_line_iff hPQ hL₁P hL₂P hL₁₂ hM₁Q hM₂Q hM₁₂ hA).mpr ⟨s, u, hsu, h0⟩)
  have hc0 : c ≠ 0 := fun hc ↦ by
    let w := B⁻¹.mulVec ![1, 0]
    have hBw : B.mulVec ![w 0, w 1] = ![1, 0] := by
      rw [show ![w 0, w 1] = w by ext i; fin_cases i <;> rfl, mulVec_mulVec,
        Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hBdet), one_mulVec]
    have hw : w 0 ≠ 0 ∨ w 1 ≠ 0 := by
      by_contra h; push Not at h
      have h0 : ![w 0, w 1] = (0 : Fin 2 → K) := by ext i; fin_cases i; exacts [h.1, h.2]
      rw [h0, mulVec_zero] at hBw
      exact one_ne_zero (congrFun hBw.symm 0)
    refine hne0 (w 0) (w 1) hw ?_
    have hz := hSteiner (w 0) (w 1); rw [hBw, hc] at hz
    rw [hz]
    have hz0 : ![-((![1, 0] : Fin 2 → K) 1) * (a * ![1, 0] 0 + b * ![1, 0] 1),
        (![1, 0] : Fin 2 → K) 1 * ((0 : K) * ![1, 0] 0 + d * ![1, 0] 1),
        -(![1, 0] : Fin 2 → K) 0 * ((0 : K) * ![1, 0] 0 + d * ![1, 0] 1)] = 0 := by
      ext i; fin_cases i <;> simp
    rw [hz0, mulVec_zero, smul_zero]
  let M₀ : Matrix (Fin 3) (Fin 3) K := Matrix.of ![![0, -d, c], ![-d, -(2 * b), a], ![c, a, 0]]
  have hM₀sym : M₀.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hM₀det : M₀.det ≠ 0 := by
    rw [show M₀.det = -(2 * c * (a * d - b * c)) by
      rw [det_fin_three]; simp only [M₀, Matrix.of_apply, Matrix.cons_val]; ring]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h2 hc0) habcd)
  let M : Matrix (Fin 3) (Fin 3) K := (S⁻¹)ᵀ * M₀ * S⁻¹
  have hM_mulVec : ∀ y : Fin 3 → K, IsOnConic M (S.mulVec y) ↔ IsOnConic M₀ y := fun y ↦ by
    rw [isOnConic_mulVec, show Sᵀ * ((S⁻¹)ᵀ * M₀ * S⁻¹) * S = M₀ by
      calc _ = (S⁻¹ * S)ᵀ * M₀ * (S⁻¹ * S) := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = M₀ := by rw [Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hSdet),
            Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]]
  refine ⟨M, isSymm_conj_aux hM₀sym, det_conj_ne_zero_aux hM₀det (det_inv_ne_zero_aux hSdet),
    ?_, ?_, hne0, ?_, ?_, ?_⟩
  · rw [← hSP, hM_mulVec]; simp [M₀, isOnConic_iff, mulVec, dotProduct, Fin.sum_univ_three]
  · rw [← hSQ, hM_mulVec]; simp [M₀, isOnConic_iff, mulVec, dotProduct, Fin.sum_univ_three]
  · intro s u; rw [hSteiner s u, isOnConic_smul_iff (inv_ne_zero hSdet), hM_mulVec]
    simp [M₀, isOnConic_iff, mulVec, dotProduct, Fin.sum_univ_three]; ring
  · intro X hX0 hXM
    let Y := S⁻¹.mulVec X
    have hSY : S.mulVec Y = X := by
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hSdet), one_mulVec]
    have hY0 : Y ≠ 0 := fun h ↦ hX0 (by rw [← hSY, h, mulVec_zero])
    have hYM₀ : IsOnConic M₀ Y := (hM_mulVec Y).mp (by rwa [hSY])
    have hquad : c * Y 0 * Y 2 - d * Y 0 * Y 1 + a * Y 1 * Y 2 - b * Y 1 ^ 2 = 0 := by
      rw [isOnConic_iff] at hYM₀
      simp only [M₀, mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val] at hYM₀
      exact (mul_eq_zero.mp (by linear_combination hYM₀ :
        2 * (c * Y 0 * Y 2 - d * Y 0 * Y 1 + a * Y 1 * Y 2 - b * Y 1 ^ 2) = 0)).resolve_left h2
    have hparam : ∃ (v : Fin 2 → K) (κ : K), (v 0 ≠ 0 ∨ v 1 ≠ 0) ∧ κ ≠ 0 ∧
        Y = κ • ![-v 1 * (a * v 0 + b * v 1), v 1 * (c * v 0 + d * v 1),
          -v 0 * (c * v 0 + d * v 1)] := by
      by_cases hY1 : Y 1 = 0
      · have hY02 : Y 0 * Y 2 = 0 := (mul_eq_zero.mp (by
          linear_combination hquad + (d * Y 0 - a * Y 2 + b * Y 1) * hY1 :
            c * (Y 0 * Y 2) = 0)).resolve_left hc0
        rcases mul_eq_zero.mp hY02 with hY0' | hY2'
        · have hY2ne : Y 2 ≠ 0 := fun h ↦ hY0 (by ext i; fin_cases i; exacts [hY0', hY1, h])
          refine ⟨![1, 0], -(Y 2 / c), Or.inl one_ne_zero, neg_ne_zero.mpr (div_ne_zero hY2ne hc0),
            ?_⟩
          ext i; fin_cases i <;> simp [hY0', hY1, div_mul_cancel₀ _ hc0]
        · have hY0ne : Y 0 ≠ 0 := fun h ↦ hY0 (by ext i; fin_cases i; exacts [h, hY1, hY2'])
          refine ⟨![-d, c], Y 0 / (c * (a * d - b * c)), Or.inr hc0,
            div_ne_zero hY0ne (mul_ne_zero hc0 habcd), ?_⟩
          ext i; fin_cases i
          · change Y 0 = Y 0 / (c * (a * d - b * c)) * (-c * (a * (-d) + b * c))
            rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hc0 habcd)]; ring
          · change Y 1 = Y 0 / (c * (a * d - b * c)) * (c * (c * (-d) + d * c))
            rw [hY1]; ring
          · change Y 2 = Y 0 / (c * (a * d - b * c)) * (-(-d) * (c * (-d) + d * c))
            rw [hY2']; ring
      · have hL : c * (-Y 2) + d * Y 1 ≠ 0 := fun h0 ↦ by
          have hY2_eq : c * Y 2 = d * Y 1 := by linear_combination -h0
          have hq' : (a * d - b * c) * Y 1 ^ 2 = 0 := by
            linear_combination c * hquad - (c * Y 0 + a * Y 1) * hY2_eq
          exact hY1 (sq_eq_zero_iff.mp ((mul_eq_zero.mp hq').resolve_left habcd))
        refine ⟨![-Y 2, Y 1], (c * (-Y 2) + d * Y 1)⁻¹, Or.inr hY1, inv_ne_zero hL, ?_⟩
        ext i; fin_cases i
        · change Y 0 = (c * (-Y 2) + d * Y 1)⁻¹ * (-Y 1 * (a * (-Y 2) + b * Y 1))
          rw [eq_inv_mul_iff_mul_eq₀ hL]; linear_combination -hquad
        · change Y 1 = (c * (-Y 2) + d * Y 1)⁻¹ * (Y 1 * (c * (-Y 2) + d * Y 1))
          rw [eq_inv_mul_iff_mul_eq₀ hL, mul_comm]
        · change Y 2 = (c * (-Y 2) + d * Y 1)⁻¹ * (-(-Y 2) * (c * (-Y 2) + d * Y 1))
          rw [eq_inv_mul_iff_mul_eq₀ hL, neg_neg, mul_comm]
    obtain ⟨v, κ, hv0, hκ0, hYv⟩ := hparam
    let p := B⁻¹.mulVec v
    have hBp : B.mulVec ![p 0, p 1] = v := by
      rw [show ![p 0, p 1] = p by ext i; fin_cases i <;> rfl, mulVec_mulVec,
        Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hBdet), one_mulVec]
    have hp : p 0 ≠ 0 ∨ p 1 ≠ 0 := by
      by_contra h; push Not at h
      have hp0 : ![p 0, p 1] = 0 := by ext i; fin_cases i; exacts [h.1, h.2]
      rw [hp0, mulVec_zero] at hBp
      exact hv0.elim (· (congrFun hBp.symm 0)) (· (congrFun hBp.symm 1))
    refine ⟨p 0, p 1, κ * S.det, hp, mul_ne_zero hκ0 hSdet, ?_⟩
    rw [hSteiner (p 0) (p 1), hBp, smul_smul,
      show κ * S.det * S.det⁻¹ = κ by field_simp [hSdet], ← mulVec_smul, ← hYv, hSY]
  · intro s₁ u₁ s₂ u₂ μ hsu₁ hsu₂ hμ hEq
    rw [hSteiner s₁ u₁, hSteiner s₂ u₂] at hEq
    set v₁ := B.mulVec ![s₁, u₁]; set v₂ := B.mulVec ![s₂, u₂]
    set w₁ : Fin 3 → K := ![-v₁ 1 * (a * v₁ 0 + b * v₁ 1), v₁ 1 * (c * v₁ 0 + d * v₁ 1),
      -v₁ 0 * (c * v₁ 0 + d * v₁ 1)]
    set w₂ : Fin 3 → K := ![-v₂ 1 * (a * v₂ 0 + b * v₂ 1), v₂ 1 * (c * v₂ 0 + d * v₂ 1),
      -v₂ 0 * (c * v₂ 0 + d * v₂ 1)]
    have hVec : w₁ - μ • w₂ = 0 := mulVec_eq_zero_of_det_ne_zero_aux hSdet (by
      rw [mulVec_sub, mulVec_smul]; apply sub_eq_zero.mpr
      have h2' := congrArg (S.det • ·) hEq
      have hl : S.det • (S.det⁻¹ • S.mulVec w₁) = S.mulVec w₁ := by
        rw [smul_smul, mul_inv_cancel₀ hSdet, one_smul]
      have hr : S.det • (μ • (S.det⁻¹ • S.mulVec w₂)) = μ • S.mulVec w₂ := by
        rw [smul_comm S.det μ, smul_smul]
        change (μ * S.det) • S.det⁻¹ • S.mulVec w₂ = μ • S.mulVec w₂
        rw [smul_smul, mul_assoc, mul_inv_cancel₀ hSdet, mul_one]
      rwa [hl, hr] at h2')
    have hv₁ := pair_ne_zero_of_mat_det_ne_zero hBdet hsu₁
    have hv₂ := pair_ne_zero_of_mat_det_ne_zero hBdet hsu₂
    have h1 : v₁ 1 * (c * v₁ 0 + d * v₁ 1) = μ * (v₂ 1 * (c * v₂ 0 + d * v₂ 1)) :=
      sub_eq_zero.mp (congrFun hVec 1)
    have h2' : -v₁ 0 * (c * v₁ 0 + d * v₁ 1) = μ * (-v₂ 0 * (c * v₂ 0 + d * v₂ 1)) :=
      sub_eq_zero.mp (congrFun hVec 2)
    have hcross_v : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 = 0 := by
      by_cases hlin₂ : c * v₂ 0 + d * v₂ 1 = 0
      · have hlin₁ : c * v₁ 0 + d * v₁ 1 = 0 := by
          rcases hv₁ with hv₁0 | hv₁1
          · exact (mul_eq_zero.mp (by rw [h2', hlin₂, mul_zero, mul_zero])).resolve_left
              (neg_ne_zero.mpr hv₁0)
          · exact (mul_eq_zero.mp (by rw [h1, hlin₂, mul_zero, mul_zero])).resolve_left hv₁1
        exact (mul_eq_zero.mp (by linear_combination v₂ 1 * hlin₁ - v₁ 1 * hlin₂ :
          c * (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) = 0)).resolve_left hc0
      · have hlin₁ : c * v₁ 0 + d * v₁ 1 ≠ 0 := fun hL1 ↦ hv₂.elim
          (fun hv₂0 ↦ hlin₂ ((mul_eq_zero.mp
            ((mul_eq_zero.mp (by rw [← h2', hL1, mul_zero])).resolve_left hμ)).resolve_left
            (neg_ne_zero.mpr hv₂0)))
          (fun hv₂1 ↦ hlin₂ ((mul_eq_zero.mp
            ((mul_eq_zero.mp (by rw [← h1, hL1, mul_zero])).resolve_left hμ)).resolve_left hv₂1))
        exact (mul_eq_zero.mp (by linear_combination -v₂ 1 * h2' - v₂ 0 * h1 :
          (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) * (c * v₁ 0 + d * v₁ 1) = 0)).resolve_right hlin₁
    obtain ⟨t, ht0, htv⟩ : ∃ t : K, t ≠ 0 ∧ v₁ = t • v₂ := by
      rcases hv₂ with hv₂0 | hv₂1
      · refine ⟨v₁ 0 / v₂ 0, div_ne_zero (fun h0 ↦ hv₁.elim (· h0) fun h1' ↦ h1'
          ((mul_eq_zero.mp (neg_eq_zero.mp (by simpa [h0] using hcross_v :
            -(v₁ 1 * v₂ 0) = 0))).resolve_right hv₂0)) hv₂0, ?_⟩
        ext i; fin_cases i
        · exact (div_mul_cancel₀ _ hv₂0).symm
        · change v₁ 1 = (v₁ 0 / v₂ 0) * v₂ 1
          rw [div_mul_eq_mul_div, eq_div_iff hv₂0]; linear_combination -hcross_v
      · refine ⟨v₁ 1 / v₂ 1, div_ne_zero (fun h1' ↦ hv₁.elim
          (fun h0 ↦ h0 ((mul_eq_zero.mp (by simpa [h1'] using hcross_v :
            v₁ 0 * v₂ 1 = 0)).resolve_right hv₂1))
          (· h1')) hv₂1, ?_⟩
        ext i; fin_cases i
        · change v₁ 0 = (v₁ 1 / v₂ 1) * v₂ 0
          rw [div_mul_eq_mul_div, eq_div_iff hv₂1]; linear_combination hcross_v
        · exact (div_mul_cancel₀ _ hv₂1).symm
    have hsu := congrArg B⁻¹.mulVec htv
    rw [mulVec_smul] at hsu
    have hsu' : ![s₁, u₁] = t • ![s₂, u₂] := by
      simpa [v₁, v₂, mulVec_mulVec, nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hBdet)] using hsu
    exact ⟨t, ht0, congrFun hsu' 0, congrFun hsu' 1⟩

end SteinerField

/-! ### Section 2: Isogonal Conjugate of a Line -/

section IsogonalLine

/-- Projective algebraic isogonal conjugation
$(x, y, z) \mapsto (a_2 y z, b_2 z x, c_2 x y)$ on homogeneous coordinates `Fin 3 → ℝ`. -/
def projIsogonal (a₂ b₂ c₂ : ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a₂ * p 1 * p 2, b₂ * p 2 * p 0, c₂ * p 0 * p 1]

/-- Definitional unfolding of `EuclideanGeometry.projIsogonal`. -/
theorem projIsogonal_def (a₂ b₂ c₂ : ℝ) (p : Fin 3 → ℝ) :
    projIsogonal a₂ b₂ c₂ p = ![a₂ * p 1 * p 2, b₂ * p 2 * p 0, c₂ * p 0 * p 1] := by rfl

@[simp, grind =]
theorem projIsogonal_zero (a₂ b₂ c₂ : ℝ) (p : Fin 3 → ℝ) :
    projIsogonal a₂ b₂ c₂ p 0 = a₂ * p 1 * p 2 := by rfl

@[simp, grind =]
theorem projIsogonal_one (a₂ b₂ c₂ : ℝ) (p : Fin 3 → ℝ) :
    projIsogonal a₂ b₂ c₂ p 1 = b₂ * p 2 * p 0 := by rfl

@[simp, grind =]
theorem projIsogonal_two (a₂ b₂ c₂ : ℝ) (p : Fin 3 → ℝ) :
    projIsogonal a₂ b₂ c₂ p 2 = c₂ * p 0 * p 1 := by rfl

/-- Symmetric matrix defining the circumconic $\alpha y z + \beta z x + \gamma x y = 0$. -/
def circumconicMatrix (α β γ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, γ, β], ![γ, 0, α], ![β, α, 0]]

/-- Definitional unfolding of `EuclideanGeometry.circumconicMatrix`. -/
theorem circumconicMatrix_def (α β γ : ℝ) :
    circumconicMatrix α β γ = Matrix.of ![![0, γ, β], ![γ, 0, α], ![β, α, 0]] := by rfl

/-- Symmetry of `circumconicMatrix`. -/
theorem circumconicMatrix_isSymm (α β γ : ℝ) : (circumconicMatrix α β γ).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Determinant of `circumconicMatrix α β γ`, equal to $2 \alpha \beta \gamma$. -/
theorem circumconicMatrix_det (α β γ : ℝ) :
    (circumconicMatrix α β γ).det = 2 * α * β * γ := by
  rw [circumconicMatrix_def, det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val]; ring

/-- Incidence characterization on `circumconicMatrix α β γ`. -/
@[grind =]
theorem isOnConic_circumconicMatrix_iff (α β γ : ℝ) (p : Fin 3 → ℝ) :
    IsOnConic (circumconicMatrix α β γ) p ↔
      α * p 1 * p 2 + β * p 2 * p 0 + γ * p 0 * p 1 = 0 := by
  rw [isOnConic_iff, circumconicMatrix_def]
  simp only [mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val]
  constructor <;> intro h <;> linarith

/-- Every reference triangle vertex `(1, 0, 0), (0, 1, 0), (0, 0, 1)` lies on
`circumconicMatrix α β γ`. -/
theorem circumconicMatrix_vertices (α β γ : ℝ) :
    IsOnConic (circumconicMatrix α β γ) ![1, 0, 0] ∧
    IsOnConic (circumconicMatrix α β γ) ![0, 1, 0] ∧
    IsOnConic (circumconicMatrix α β γ) ![0, 0, 1] := by
  simp only [isOnConic_circumconicMatrix_iff, Matrix.cons_val, mul_zero, zero_mul, add_zero,
    and_self]

private lemma projIsogonal_single_vertex_zero {a₂ b₂ c₂ v w : ℝ}
    (ha : a₂ ≠ 0) (hb : b₂ ≠ 0) (_hc : c₂ ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    let Γ : Fin 3 → ℝ := ![0, c₂ * w, b₂ * v]
    ∃ (T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) (α : (Fin 3 → ℝ) →ₗ[ℝ] ℝ),
      (∃ p : Fin 3 → ℝ, dotProduct ![0, v, w] p = 0 ∧ α p ≠ 0) ∧
      (∀ p : Fin 3 → ℝ, dotProduct ![0, v, w] p = 0 →
        projIsogonal a₂ b₂ c₂ p = α p • T p ∧ dotProduct Γ (T p) = 0) ∧
      (∀ q : Fin 3 → ℝ, dotProduct Γ q = 0 →
        ∃! p : Fin 3 → ℝ, dotProduct ![0, v, w] p = 0 ∧ T p = q) := by
  intro Γ
  let T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun p ↦ ![-(a₂ * w * p 2), b₂ * v * p 0, -(c₂ * w * p 0)]
      map_add' := fun p q ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r p ↦ by ext i; fin_cases i <;> simp <;> ring }
  let α : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun p ↦ v⁻¹ * p 2
      map_add' := fun p q ↦ by simp; ring
      map_smul' := fun r p ↦ by simp; ring }
  refine ⟨T, α, ⟨![0, -w, v], by simp [dotProduct, Fin.sum_univ_three]; ring,
    by simp [α, hv]⟩, ?_, ?_⟩
  · intro p hp
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val, zero_mul, zero_add] at hp
    refine ⟨?_, ?_⟩
    · ext i; fin_cases i
      · change a₂ * p 1 * p 2 = v⁻¹ * p 2 * -(a₂ * w * p 2)
        have hp' : v * p 1 = -(w * p 2) := by linarith
        calc a₂ * p 1 * p 2 = a₂ * (v⁻¹ * (v * p 1)) * p 2 := by rw [inv_mul_cancel_left₀ hv]
          _ = v⁻¹ * p 2 * -(a₂ * w * p 2) := by rw [hp']; ring
      · change b₂ * p 2 * p 0 = v⁻¹ * p 2 * (b₂ * v * p 0); field_simp [hv]
      · change c₂ * p 0 * p 1 = v⁻¹ * p 2 * -(c₂ * w * p 0)
        have hp' : v * p 1 = -(w * p 2) := by linarith
        calc c₂ * p 0 * p 1 = c₂ * p 0 * (v⁻¹ * (v * p 1)) := by rw [inv_mul_cancel_left₀ hv]
          _ = v⁻¹ * p 2 * -(c₂ * w * p 0) := by rw [hp']; ring
    · simp only [Γ, T, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val]; ring
  · intro q hq
    simp only [Γ, dotProduct, Fin.sum_univ_three, Matrix.cons_val, zero_mul, zero_add] at hq
    refine ⟨![(b₂ * v)⁻¹ * q 1, q 0 / (a₂ * v), -(a₂ * w)⁻¹ * q 0], ⟨?_, ?_⟩, ?_⟩
    · simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val, zero_mul, zero_add]
      field_simp [ha, hv, hw]; ring
    · ext i; fin_cases i
      · change -(a₂ * w * (-(a₂ * w)⁻¹ * q 0)) = q 0; field_simp [ha, hw]
      · change b₂ * v * ((b₂ * v)⁻¹ * q 1) = q 1; field_simp [hb, hv]
      · change -(c₂ * w * ((b₂ * v)⁻¹ * q 1)) = q 2
        field_simp [hb, hv]; linear_combination -hq
    · intro p ⟨hp, hTp⟩
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val, zero_mul, zero_add] at hp
      have h0 : -(a₂ * w * p 2) = q 0 := congrFun hTp 0
      have h1 : b₂ * v * p 0 = q 1 := congrFun hTp 1
      ext i; fin_cases i
      · change p 0 = (b₂ * v)⁻¹ * q 1; rw [← h1]; field_simp [hb, hv]
      · change p 1 = q 0 / (a₂ * v)
        rw [← h0, eq_div_iff (mul_ne_zero ha hv)]; linear_combination a₂ * hp
      · change p 2 = -(a₂ * w)⁻¹ * q 0; rw [← h0]; field_simp [ha, hw]

/-- **Lemma 2.2, Part (1)**: If a homogeneous line $\ell = (u, v, w) \ne 0$
passes through a vertex of the reference triangle ($u = 0 \lor v = 0 \lor w = 0$), then the
projective isogonal conjugate of every point on $\ell$ lies on an explicit nonzero line $\Gamma$,
and whenever $\ell$ passes through exactly one vertex, the induced map $\ell \to \Gamma$ is a
projective linear bijection. -/
theorem projIsogonal_line_through_vertex {a₂ b₂ c₂ : ℝ} (ha : 0 < a₂) (hb : 0 < b₂) (hc : 0 < c₂)
    {u v w : ℝ} (hℓ : ![u, v, w] ≠ (0 : Fin 3 → ℝ)) (hvtx : u = 0 ∨ v = 0 ∨ w = 0) :
    ∃ Γ : Fin 3 → ℝ, Γ ≠ 0 ∧
      (∀ p : Fin 3 → ℝ, dotProduct ![u, v, w] p = 0 →
        dotProduct Γ (projIsogonal a₂ b₂ c₂ p) = 0) ∧
      ((u = 0 ∧ v ≠ 0 ∧ w ≠ 0) ∨ (v = 0 ∧ w ≠ 0 ∧ u ≠ 0) ∨ (w = 0 ∧ u ≠ 0 ∧ v ≠ 0) →
        ∃ (T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) (α : (Fin 3 → ℝ) →ₗ[ℝ] ℝ),
          (∃ p : Fin 3 → ℝ, dotProduct ![u, v, w] p = 0 ∧ α p ≠ 0) ∧
          (∀ p : Fin 3 → ℝ, dotProduct ![u, v, w] p = 0 →
            projIsogonal a₂ b₂ c₂ p = α p • T p ∧ dotProduct Γ (T p) = 0) ∧
          (∀ q : Fin 3 → ℝ, dotProduct Γ q = 0 →
            ∃! p : Fin 3 → ℝ, dotProduct ![u, v, w] p = 0 ∧ T p = q)) := by
  let rot : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun p ↦ ![p 1, p 2, p 0]
      invFun := fun p ↦ ![p 2, p 0, p 1]
      left_inv := fun p ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun p ↦ by ext i; fin_cases i <;> rfl
      map_add' := fun p q ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun r p ↦ by ext i; fin_cases i <;> rfl }
  have hrot_dot : ∀ x y : Fin 3 → ℝ, dotProduct (rot x) (rot y) = dotProduct x y := fun x y ↦ by
    simp [rot, dotProduct, Fin.sum_univ_three]; ring
  have hrot_isog : ∀ (x y z : ℝ) (p : Fin 3 → ℝ),
      rot (projIsogonal x y z p) = projIsogonal y z x (rot p) := fun x y z p ↦ by
    ext i; fin_cases i <;> simp [rot, projIsogonal]
  rcases hvtx with hu0 | hv0 | hw0
  · refine ⟨![0, c₂ * w, b₂ * v], ?_, ?_, ?_⟩
    · intro h0
      have hv_or_w : v ≠ 0 ∨ w ≠ 0 := by
        by_contra h; push Not at h
        exact hℓ (by ext i; fin_cases i; exacts [hu0, h.1, h.2])
      rcases hv_or_w with hv | hw
      · exact mul_ne_zero hb.ne' hv (congrFun h0 2)
      · exact mul_ne_zero hc.ne' hw (congrFun h0 1)
    · intro p hp
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val, hu0, zero_mul, zero_add] at hp
      simp only [dotProduct, Fin.sum_univ_three, projIsogonal_zero, projIsogonal_one,
        projIsogonal_two, Matrix.cons_val]
      linear_combination b₂ * c₂ * p 0 * hp
    · rintro (⟨_, hv, hw⟩ | ⟨_, _, hu⟩ | ⟨_, hu, _⟩)
      · subst hu0; exact projIsogonal_single_vertex_zero ha.ne' hb.ne' hc.ne' hv hw
      · exact (hu hu0).elim
      · exact (hu hu0).elim
  · refine ⟨![c₂ * w, 0, a₂ * u], ?_, ?_, ?_⟩
    · intro h0
      have hw_or_u : w ≠ 0 ∨ u ≠ 0 := by
        by_contra h; push Not at h
        exact hℓ (by ext i; fin_cases i; exacts [h.2, hv0, h.1])
      rcases hw_or_u with hw | hu
      · exact mul_ne_zero hc.ne' hw (congrFun h0 0)
      · exact mul_ne_zero ha.ne' hu (congrFun h0 2)
    · intro p hp
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val, hv0, zero_mul, add_zero] at hp
      simp only [dotProduct, Fin.sum_univ_three, projIsogonal_zero, projIsogonal_one,
        projIsogonal_two, Matrix.cons_val]
      linear_combination a₂ * c₂ * p 1 * hp
    · rintro (⟨_, hv, _⟩ | ⟨_, hw, hu⟩ | ⟨_, _, hv⟩)
      · exact (hv hv0).elim
      · obtain ⟨T₀, α₀, ⟨p₀, hp₀, hα₀⟩, hmap, huniq⟩ :=
          projIsogonal_single_vertex_zero hb.ne' hc.ne' ha.ne' hw hu
        let T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := (rot.symm.toLinearMap.comp T₀).comp rot.toLinearMap
        let α : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := α₀.comp rot.toLinearMap
        have hΓeq : rot ![c₂ * w, 0, a₂ * u] = ![0, a₂ * u, c₂ * w] := by
          ext i; fin_cases i <;> rfl
        have hℓeq : rot ![u, v, w] = ![0, w, u] := by
          ext i; fin_cases i <;> simp [rot, hv0]
        refine ⟨T, α, ⟨rot.symm p₀, by rwa [← hrot_dot, hℓeq, rot.apply_symm_apply],
          by simpa [α] using hα₀⟩, ?_, ?_⟩
        · intro p hp
          have h1 := hmap (rot p) (by rwa [← hrot_dot, hℓeq] at hp)
          refine ⟨?_, ?_⟩
          · apply rot.injective
            rw [hrot_isog, h1.1, map_smul]; simp [α, T]
          · rw [← hrot_dot, hΓeq]; exact h1.2
        · intro q hq
          obtain ⟨p', ⟨hp', hTp'⟩, hp'u⟩ := huniq (rot q) (by rwa [← hrot_dot, hΓeq] at hq)
          refine ⟨rot.symm p', ⟨by rwa [← hrot_dot, hℓeq, rot.apply_symm_apply],
            by simp [T, hTp']⟩, fun p ⟨hp, hTp⟩ ↦ ?_⟩
          have hrotp := hp'u (rot p) ⟨by rwa [← hrot_dot, hℓeq] at hp,
            by apply rot.symm.injective; simpa [T] using hTp⟩
          exact (rot.eq_symm_apply).mpr hrotp
      · exact (hv hv0).elim
  · refine ⟨![b₂ * v, a₂ * u, 0], ?_, ?_, ?_⟩
    · intro h0
      have hu_or_v : u ≠ 0 ∨ v ≠ 0 := by
        by_contra h; push Not at h
        exact hℓ (by ext i; fin_cases i; exacts [h.1, h.2, hw0])
      rcases hu_or_v with hu | hv
      · exact mul_ne_zero ha.ne' hu (congrFun h0 1)
      · exact mul_ne_zero hb.ne' hv (congrFun h0 0)
    · intro p hp
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val, hw0, zero_mul, add_zero] at hp
      simp only [dotProduct, Fin.sum_univ_three, projIsogonal_zero, projIsogonal_one,
        projIsogonal_two, Matrix.cons_val]
      linear_combination a₂ * b₂ * p 2 * hp
    · rintro (⟨_, _, hw⟩ | ⟨_, hw, _⟩ | ⟨_, hu, hv⟩)
      · exact (hw hw0).elim
      · exact (hw hw0).elim
      · obtain ⟨T₀, α₀, ⟨p₀, hp₀, hα₀⟩, hmap, huniq⟩ :=
          projIsogonal_single_vertex_zero hc.ne' ha.ne' hb.ne' hu hv
        let rot2 := rot.trans rot
        have hrot2_dot : ∀ x y : Fin 3 → ℝ, dotProduct (rot2 x) (rot2 y) = dotProduct x y :=
          fun x y ↦ by change dotProduct (rot (rot x)) (rot (rot y)) = _; rw [hrot_dot, hrot_dot]
        have hrot2_isog : ∀ p : Fin 3 → ℝ,
            rot2 (projIsogonal a₂ b₂ c₂ p) = projIsogonal c₂ a₂ b₂ (rot2 p) := fun p ↦ by
          change rot (rot (projIsogonal a₂ b₂ c₂ p)) = projIsogonal c₂ a₂ b₂ (rot (rot p))
          rw [hrot_isog, hrot_isog]
        let T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
          (rot2.symm.toLinearMap.comp T₀).comp rot2.toLinearMap
        let α : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := α₀.comp rot2.toLinearMap
        have hΓeq : rot2 ![b₂ * v, a₂ * u, 0] = ![0, b₂ * v, a₂ * u] := by
          ext i; fin_cases i <;> rfl
        have hℓeq : rot2 ![u, v, w] = ![0, u, v] := by
          ext i; fin_cases i <;> simp [rot2, rot, hw0]
        refine ⟨T, α, ⟨rot2.symm p₀, by rwa [← hrot2_dot, hℓeq, rot2.apply_symm_apply],
          by simpa [α] using hα₀⟩, ?_, ?_⟩
        · intro p hp
          have h1 := hmap (rot2 p) (by rwa [← hrot2_dot, hℓeq] at hp)
          refine ⟨?_, ?_⟩
          · apply rot2.injective
            rw [hrot2_isog, h1.1, map_smul]; simp [α, T]
          · rw [← hrot2_dot, hΓeq]; exact h1.2
        · intro q hq
          obtain ⟨p', ⟨hp', hTp'⟩, hp'u⟩ := huniq (rot2 q) (by rwa [← hrot2_dot, hΓeq] at hq)
          refine ⟨rot2.symm p', ⟨by rwa [← hrot2_dot, hℓeq, rot2.apply_symm_apply],
            by simp [T, hTp']⟩, fun p ⟨hp, hTp⟩ ↦ ?_⟩
          have hrotp := hp'u (rot2 p) ⟨by rwa [← hrot2_dot, hℓeq] at hp,
            by apply rot2.symm.injective; simpa [T] using hTp⟩
          exact (rot2.eq_symm_apply).mpr hrotp

/-- **Lemma 2.2, Part (2)**: If a homogeneous line $\ell = (u, v, w)$ avoids all
three vertices ($u, v, w \ne 0$), then `projIsogonal a₂ b₂ c₂` maps $\ell$ projectively onto the
nonsingular circumconic `circumconicMatrix (u * a₂) (v * b₂) (w * c₂)` through the vertices. -/
theorem projIsogonal_line_avoiding_vertices {a₂ b₂ c₂ : ℝ} (ha : 0 < a₂) (hb : 0 < b₂)
    (hc : 0 < c₂) {u v w : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    let M := circumconicMatrix (u * a₂) (v * b₂) (w * c₂)
    M.IsSymm ∧ M.det ≠ 0 ∧
    IsOnConic M ![1, 0, 0] ∧ IsOnConic M ![0, 1, 0] ∧ IsOnConic M ![0, 0, 1] ∧
    (∀ p : Fin 3 → ℝ, dotProduct ![u, v, w] p = 0 →
      IsOnConic M (projIsogonal a₂ b₂ c₂ p)) ∧
    (∀ p : Fin 3 → ℝ, p ≠ 0 → dotProduct ![u, v, w] p = 0 →
      projIsogonal a₂ b₂ c₂ p ≠ 0) ∧
    (∀ q : Fin 3 → ℝ, q ≠ 0 → IsOnConic M q →
      ∃ (p : Fin 3 → ℝ) (κ : ℝ), p ≠ 0 ∧ dotProduct ![u, v, w] p = 0 ∧ κ ≠ 0 ∧
        q = κ • projIsogonal a₂ b₂ c₂ p) ∧
    (∀ p₁ p₂ : Fin 3 → ℝ, ∀ μ : ℝ,
      p₁ ≠ 0 → p₂ ≠ 0 → dotProduct ![u, v, w] p₁ = 0 → dotProduct ![u, v, w] p₂ = 0 →
      μ ≠ 0 → projIsogonal a₂ b₂ c₂ p₁ = μ • projIsogonal a₂ b₂ c₂ p₂ →
      ∃ t : ℝ, t ≠ 0 ∧ p₁ = t • p₂) := by
  intro M
  refine ⟨circumconicMatrix_isSymm _ _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [circumconicMatrix_det]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero hu ha.ne'))
      (mul_ne_zero hv hb.ne')) (mul_ne_zero hw hc.ne')
  · exact (circumconicMatrix_vertices _ _ _).1
  · exact (circumconicMatrix_vertices _ _ _).2.1
  · exact (circumconicMatrix_vertices _ _ _).2.2
  · intro p hp
    rw [isOnConic_circumconicMatrix_iff]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val] at hp
    simp only [projIsogonal_zero, projIsogonal_one, projIsogonal_two]
    calc u * a₂ * (b₂ * p 2 * p 0) * (c₂ * p 0 * p 1) +
          v * b₂ * (c₂ * p 0 * p 1) * (a₂ * p 1 * p 2) +
          w * c₂ * (a₂ * p 1 * p 2) * (b₂ * p 2 * p 0)
        = a₂ * b₂ * c₂ * p 0 * p 1 * p 2 * (u * p 0 + v * p 1 + w * p 2) := by ring
      _ = 0 := by rw [hp, mul_zero]
  · intro p hp0 hp hzero
    have h0' : a₂ * (p 1 * p 2) = 0 := by
      have := congrFun hzero 0; simp only [projIsogonal_zero, Pi.zero_apply] at this; linarith
    have h1' : b₂ * (p 2 * p 0) = 0 := by
      have := congrFun hzero 1; simp only [projIsogonal_one, Pi.zero_apply] at this; linarith
    have h2' : c₂ * (p 0 * p 1) = 0 := by
      have := congrFun hzero 2; simp only [projIsogonal_two, Pi.zero_apply] at this; linarith
    have h0 := mul_eq_zero.mp ((mul_eq_zero.mp h0').resolve_left ha.ne')
    have h1 := mul_eq_zero.mp ((mul_eq_zero.mp h1').resolve_left hb.ne')
    have h2 := mul_eq_zero.mp ((mul_eq_zero.mp h2').resolve_left hc.ne')
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val] at hp
    apply hp0; ext i; fin_cases i
    · rcases h1 with hp2 | hp0'
      · rcases h2 with hp0' | hp1
        · exact hp0'
        · exact (mul_eq_zero.mp (by simpa [hp1, hp2] using hp : u * p 0 = 0)).resolve_left hu
      · exact hp0'
    · rcases h0 with hp1 | hp2
      · exact hp1
      · rcases h2 with hp0' | hp1
        · exact (mul_eq_zero.mp (by simpa [hp0', hp2] using hp : v * p 1 = 0)).resolve_left hv
        · exact hp1
    · rcases h0 with hp1 | hp2
      · rcases h1 with hp2 | hp0'
        · exact hp2
        · exact (mul_eq_zero.mp (by simpa [hp0', hp1] using hp : w * p 2 = 0)).resolve_left hw
      · exact hp2
  · intro q hq0 hqM
    rw [isOnConic_circumconicMatrix_iff] at hqM
    by_cases hq1 : q 1 = 0
    · have hq02 : q 0 * q 2 = 0 := by
        have h' : (v * b₂) * (q 0 * q 2) = 0 := by
          linear_combination hqM - (w * c₂ * q 0 + u * a₂ * q 2) * hq1
        exact (mul_eq_zero.mp h').resolve_left (mul_ne_zero hv hb.ne')
      rcases mul_eq_zero.mp hq02 with hq0' | hq2'
      · have hq2ne : q 2 ≠ 0 := fun h ↦ hq0 (by ext i; fin_cases i; exacts [hq0', hq1, h])
        refine ⟨![-v, u, 0], -(q 2 / (c₂ * u * v)), fun h ↦ hu (congrFun h 1),
          by simp [dotProduct, Fin.sum_univ_three]; ring,
          neg_ne_zero.mpr (div_ne_zero hq2ne (mul_ne_zero (mul_ne_zero hc.ne' hu) hv)), ?_⟩
        ext i; fin_cases i
        · simp [projIsogonal, hq0']
        · simp [projIsogonal, hq1]
        · change q 2 = -(q 2 / (c₂ * u * v)) * (c₂ * (-v) * u)
          field_simp [hc.ne', hu, hv]
      · have hq0ne : q 0 ≠ 0 := fun h ↦ hq0 (by ext i; fin_cases i; exacts [h, hq1, hq2'])
        refine ⟨![0, -w, v], -(q 0 / (a₂ * v * w)), fun h ↦ hv (congrFun h 2),
          by simp [dotProduct, Fin.sum_univ_three]; ring,
          neg_ne_zero.mpr (div_ne_zero hq0ne (mul_ne_zero (mul_ne_zero ha.ne' hv) hw)), ?_⟩
        ext i; fin_cases i
        · change q 0 = -(q 0 / (a₂ * v * w)) * (a₂ * (-w) * v)
          field_simp [ha.ne', hv, hw]
        · simp [projIsogonal, hq1]
        · simp [projIsogonal, hq2']
    · by_cases hq2 : q 2 = 0
      · have hq0' : q 0 = 0 := by
          have h' : (w * c₂) * (q 0 * q 1) = 0 := by
            linear_combination hqM - (u * a₂ * q 1 + v * b₂ * q 0) * hq2
          exact (mul_eq_zero.mp ((mul_eq_zero.mp h').resolve_left
            (mul_ne_zero hw hc.ne'))).resolve_right hq1
        refine ⟨![-w, 0, u], -(q 1 / (b₂ * u * w)), fun h ↦ hu (congrFun h 2),
          by simp [dotProduct, Fin.sum_univ_three]; ring,
          neg_ne_zero.mpr (div_ne_zero hq1 (mul_ne_zero (mul_ne_zero hb.ne' hu) hw)), ?_⟩
        ext i; fin_cases i
        · simp [projIsogonal, hq0']
        · change q 1 = -(q 1 / (b₂ * u * w)) * (b₂ * u * (-w))
          field_simp [hb.ne', hu, hw]
        · simp [projIsogonal, hq2]
      · by_cases hq0' : q 0 = 0
        · exfalso
          have h' : (u * a₂) * (q 1 * q 2) = 0 := by
            linear_combination hqM - (v * b₂ * q 2 + w * c₂ * q 1) * hq0'
          exact (mul_eq_zero.mp ((mul_eq_zero.mp h').resolve_left (mul_ne_zero hu ha.ne'))).elim
            hq1 hq2
        · refine ⟨![a₂ / q 0, b₂ / q 1, c₂ / q 2],
            q 0 * q 1 * q 2 / (a₂ * b₂ * c₂), ?_, ?_, ?_, ?_⟩
          · intro h; exact div_ne_zero ha.ne' hq0' (congrFun h 0)
          · simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val]
            have h1 : u * (a₂ / q 0) + v * (b₂ / q 1) + w * (c₂ / q 2) =
                (u * a₂ * q 1 * q 2 + v * b₂ * q 2 * q 0 + w * c₂ * q 0 * q 1) /
                  (q 0 * q 1 * q 2) := by
              field_simp [hq0', hq1, hq2]
            rw [h1, show u * a₂ * q 1 * q 2 + v * b₂ * q 2 * q 0 + w * c₂ * q 0 * q 1 = 0 by
              linear_combination hqM, zero_div]
          · exact div_ne_zero (mul_ne_zero (mul_ne_zero hq0' hq1) hq2)
              (mul_ne_zero (mul_ne_zero ha.ne' hb.ne') hc.ne')
          · ext i; fin_cases i
            · change q 0 = (q 0 * q 1 * q 2 / (a₂ * b₂ * c₂)) * (a₂ * (b₂ / q 1) * (c₂ / q 2))
              field_simp [ha.ne', hb.ne', hc.ne', hq1, hq2]
            · change q 1 = (q 0 * q 1 * q 2 / (a₂ * b₂ * c₂)) * (b₂ * (c₂ / q 2) * (a₂ / q 0))
              field_simp [ha.ne', hb.ne', hc.ne', hq0', hq2]
            · change q 2 = (q 0 * q 1 * q 2 / (a₂ * b₂ * c₂)) * (c₂ * (a₂ / q 0) * (b₂ / q 1))
              field_simp [ha.ne', hb.ne', hc.ne', hq0', hq1]
  · intro p₁ p₂ μ hp₁ hp₂ hp₁ℓ hp₂ℓ hμ hEq
    have h0 := congrFun hEq 0; have h1 := congrFun hEq 1; have h2 := congrFun hEq 2
    simp only [projIsogonal_zero, projIsogonal_one, projIsogonal_two, Pi.smul_apply,
      smul_eq_mul] at h0 h1 h2
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val] at hp₁ℓ hp₂ℓ
    have hp12 : p₁ 1 * p₁ 2 = μ * (p₂ 1 * p₂ 2) :=
      mul_left_cancel₀ ha.ne' (by linear_combination h0)
    have hp20 : p₁ 2 * p₁ 0 = μ * (p₂ 2 * p₂ 0) :=
      mul_left_cancel₀ hb.ne' (by linear_combination h1)
    have hp01 : p₁ 0 * p₁ 1 = μ * (p₂ 0 * p₂ 1) :=
      mul_left_cancel₀ hc.ne' (by linear_combination h2)
    have hzero_case : ∀ (q₁ q₂ : Fin 3 → ℝ) (k : ℝ), q₁ ≠ 0 → q₂ ≠ 0 →
        u * q₁ 0 + v * q₁ 1 + w * q₁ 2 = 0 → u * q₂ 0 + v * q₂ 1 + w * q₂ 2 = 0 → k ≠ 0 →
        q₁ 1 * q₁ 2 = k * (q₂ 1 * q₂ 2) → q₁ 2 * q₁ 0 = k * (q₂ 2 * q₂ 0) →
        q₁ 0 * q₁ 1 = k * (q₂ 0 * q₂ 1) → (q₁ 0 = 0 ∨ q₁ 1 = 0 ∨ q₁ 2 = 0) →
        ∃ t : ℝ, t ≠ 0 ∧ q₁ = t • q₂ := by
      intro q₁ q₂ k hq₁ hq₂ hq₁ℓ hq₂ℓ hk hk12 hk20 hk01 hz
      rcases hz with hq0 | hq1 | hq2
      · have hq₁_2 : q₁ 2 ≠ 0 := fun h2' ↦ hq₁ (by
          ext i; fin_cases i; exacts [hq0,
            (mul_eq_zero.mp (by simpa [hq0, h2'] using hq₁ℓ : v * q₁ 1 = 0)).resolve_left hv, h2'])
        have hq₁_1 : q₁ 1 ≠ 0 := fun h1' ↦ hq₁_2
          ((mul_eq_zero.mp (by simpa [hq0, h1'] using hq₁ℓ : w * q₁ 2 = 0)).resolve_left hw)
        have hprod2 : q₂ 1 * q₂ 2 ≠ 0 := fun h0' ↦ mul_ne_zero hq₁_1 hq₁_2
          (by rw [hk12, h0', mul_zero])
        have hq₂_1 := left_ne_zero_of_mul hprod2; have hq₂_2 := right_ne_zero_of_mul hprod2
        have hk0 : q₂ 0 = 0 := by
          by_contra h0'
          exact (mul_eq_zero.mp ((mul_eq_zero.mp (by simpa [hq0] using hk20.symm :
            k * (q₂ 2 * q₂ 0) = 0)).resolve_left hk)).elim hq₂_2 h0'
        refine ⟨q₁ 1 / q₂ 1, div_ne_zero hq₁_1 hq₂_1, ?_⟩
        ext i; fin_cases i
        · simp [hq0, hk0]
        · exact (div_mul_cancel₀ _ hq₂_1).symm
        · change q₁ 2 = (q₁ 1 / q₂ 1) * q₂ 2
          rw [div_mul_eq_mul_div, eq_div_iff hq₂_1]
          have hw0 : w * (q₁ 2 * q₂ 1 - q₁ 1 * q₂ 2) = 0 := by
            linear_combination q₂ 1 * (by simpa [hq0] using hq₁ℓ : v * q₁ 1 + w * q₁ 2 = 0) -
              q₁ 1 * (by simpa [hk0] using hq₂ℓ : v * q₂ 1 + w * q₂ 2 = 0)
          exact sub_eq_zero.mp ((mul_eq_zero.mp hw0).resolve_left hw)
      · have hq₁_2 : q₁ 2 ≠ 0 := fun h2' ↦ hq₁ (by
          ext i; fin_cases i; exacts
            [(mul_eq_zero.mp (by simpa [hq1, h2'] using hq₁ℓ : u * q₁ 0 = 0)).resolve_left hu,
              hq1, h2'])
        have hq₁_0 : q₁ 0 ≠ 0 := fun h0' ↦ hq₁_2
          ((mul_eq_zero.mp (by simpa [hq1, h0'] using hq₁ℓ : w * q₁ 2 = 0)).resolve_left hw)
        have hprod2 : q₂ 2 * q₂ 0 ≠ 0 := fun h0' ↦ mul_ne_zero hq₁_2 hq₁_0
          (by rw [hk20, h0', mul_zero])
        have hq₂_2 := left_ne_zero_of_mul hprod2; have hq₂_0 := right_ne_zero_of_mul hprod2
        have hk1 : q₂ 1 = 0 := by
          by_contra h1'
          exact (mul_eq_zero.mp ((mul_eq_zero.mp (by simpa [hq1] using hk01.symm :
            k * (q₂ 0 * q₂ 1) = 0)).resolve_left hk)).elim hq₂_0 h1'
        refine ⟨q₁ 0 / q₂ 0, div_ne_zero hq₁_0 hq₂_0, ?_⟩
        ext i; fin_cases i
        · exact (div_mul_cancel₀ _ hq₂_0).symm
        · simp [hq1, hk1]
        · change q₁ 2 = (q₁ 0 / q₂ 0) * q₂ 2
          rw [div_mul_eq_mul_div, eq_div_iff hq₂_0]
          have hw0 : w * (q₁ 2 * q₂ 0 - q₁ 0 * q₂ 2) = 0 := by
            linear_combination q₂ 0 * (by simpa [hq1] using hq₁ℓ : u * q₁ 0 + w * q₁ 2 = 0) -
              q₁ 0 * (by simpa [hk1] using hq₂ℓ : u * q₂ 0 + w * q₂ 2 = 0)
          exact sub_eq_zero.mp ((mul_eq_zero.mp hw0).resolve_left hw)
      · have hq₁_0 : q₁ 0 ≠ 0 := fun h0' ↦ hq₁ (by
          ext i; fin_cases i; exacts [h0',
            (mul_eq_zero.mp (by simpa [hq2, h0'] using hq₁ℓ : v * q₁ 1 = 0)).resolve_left hv, hq2])
        have hq₁_1 : q₁ 1 ≠ 0 := fun h1' ↦ hq₁_0
          ((mul_eq_zero.mp (by simpa [hq2, h1'] using hq₁ℓ : u * q₁ 0 = 0)).resolve_left hu)
        have hprod2 : q₂ 0 * q₂ 1 ≠ 0 := fun h0' ↦ mul_ne_zero hq₁_0 hq₁_1
          (by rw [hk01, h0', mul_zero])
        have hq₂_0 := left_ne_zero_of_mul hprod2; have hq₂_1 := right_ne_zero_of_mul hprod2
        have hk2 : q₂ 2 = 0 := by
          by_contra h2'
          exact (mul_eq_zero.mp ((mul_eq_zero.mp (by simpa [hq2] using hk12.symm :
            k * (q₂ 1 * q₂ 2) = 0)).resolve_left hk)).elim hq₂_1 h2'
        refine ⟨q₁ 0 / q₂ 0, div_ne_zero hq₁_0 hq₂_0, ?_⟩
        ext i; fin_cases i
        · exact (div_mul_cancel₀ _ hq₂_0).symm
        · change q₁ 1 = (q₁ 0 / q₂ 0) * q₂ 1
          rw [div_mul_eq_mul_div, eq_div_iff hq₂_0]
          have hv0 : v * (q₁ 1 * q₂ 0 - q₁ 0 * q₂ 1) = 0 := by
            linear_combination q₂ 0 * (by simpa [hq2] using hq₁ℓ : u * q₁ 0 + v * q₁ 1 = 0) -
              q₁ 0 * (by simpa [hk2] using hq₂ℓ : u * q₂ 0 + v * q₂ 1 = 0)
          exact sub_eq_zero.mp ((mul_eq_zero.mp hv0).resolve_left hv)
        · simp [hq2, hk2]
    by_cases hz₁ : p₁ 0 = 0 ∨ p₁ 1 = 0 ∨ p₁ 2 = 0
    · exact hzero_case p₁ p₂ μ hp₁ hp₂ hp₁ℓ hp₂ℓ hμ hp12 hp20 hp01 hz₁
    · push Not at hz₁
      by_cases hz₂ : p₂ 0 = 0 ∨ p₂ 1 = 0 ∨ p₂ 2 = 0
      · obtain ⟨t, ht0, ht⟩ := hzero_case p₂ p₁ μ⁻¹ hp₂ hp₁ hp₂ℓ hp₁ℓ (inv_ne_zero hμ)
          (by rw [hp12, ← mul_assoc, inv_mul_cancel₀ hμ, one_mul])
          (by rw [hp20, ← mul_assoc, inv_mul_cancel₀ hμ, one_mul])
          (by rw [hp01, ← mul_assoc, inv_mul_cancel₀ hμ, one_mul]) hz₂
        exact ⟨t⁻¹, inv_ne_zero ht0, by rw [ht, smul_smul, inv_mul_cancel₀ ht0, one_smul]⟩
      · push Not at hz₂
        have hr02 : p₁ 0 * p₂ 2 = p₁ 2 * p₂ 0 := sub_eq_zero.mp ((mul_eq_zero.mp
          (by linear_combination p₂ 2 * hp01 - p₂ 0 * hp12 :
            (p₁ 0 * p₂ 2 - p₁ 2 * p₂ 0) * p₁ 1 = 0)).resolve_right hz₁.2.1)
        have hr01 : p₁ 0 * p₂ 1 = p₁ 1 * p₂ 0 := sub_eq_zero.mp ((mul_eq_zero.mp
          (by linear_combination p₂ 1 * hp20 - p₂ 0 * hp12 :
            (p₁ 0 * p₂ 1 - p₁ 1 * p₂ 0) * p₁ 2 = 0)).resolve_right hz₁.2.2)
        refine ⟨p₁ 0 / p₂ 0, div_ne_zero hz₁.1 hz₂.1, ?_⟩
        ext i; fin_cases i
        · exact (div_mul_cancel₀ _ hz₂.1).symm
        · change p₁ 1 = (p₁ 0 / p₂ 0) * p₂ 1
          rw [div_mul_eq_mul_div, eq_div_iff hz₂.1]; exact hr01.symm
        · change p₁ 2 = (p₁ 0 / p₂ 0) * p₂ 2
          rw [div_mul_eq_mul_div, eq_div_iff hz₂.1]; exact hr02.symm

/-- Barycentric-to-projective coordinate conversion for an affinely independent planar triangle
$(A, B, C)$ in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def baryToProj {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) (X : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ :=
  fun i ↦ orthBaryCoord h i X

/-- Definitional unfolding of `EuclideanGeometry.baryToProj`. -/
theorem baryToProj_def {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) (X : EuclideanSpace ℝ (Fin 2)) :
    baryToProj h X = fun i ↦ orthBaryCoord h i X := by rfl

@[simp, grind =]
theorem baryToProj_apply {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) (X : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    baryToProj h X i = orthBaryCoord h i X := by rfl

theorem sum_baryToProj {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) (X : EuclideanSpace ℝ (Fin 2)) :
    ∑ i : Fin 3, baryToProj h X i = 1 :=
  sum_orthBaryCoord h X

@[simp]
theorem baryToProj_baryPoint {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) {u v w : ℝ} (huvw : u + v + w ≠ 0) :
    baryToProj h (baryPoint A B C u v w) = baryWeights u v w := by
  ext i; exact orthBaryCoord_baryPoint h huvw i

/-- Linear transformation $S_{A,B,C}$ mapping barycentric coordinates $(x, y, z)$ to Cartesian
projective coordinates $x \cdot \mathrm{affineToProj}(A) + y \cdot \mathrm{affineToProj}(B) +
z \cdot \mathrm{affineToProj}(C)$. -/
def baryToAffineMatrix (A B C : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 3) (Fin 3) ℝ :=
  (Matrix.of ![affineToProj A, affineToProj B, affineToProj C])ᵀ

/-- Definitional unfolding of `EuclideanGeometry.baryToAffineMatrix`. -/
theorem baryToAffineMatrix_def (A B C : EuclideanSpace ℝ (Fin 2)) :
    baryToAffineMatrix A B C =
      (Matrix.of ![affineToProj A, affineToProj B, affineToProj C])ᵀ := by rfl

theorem baryToAffineMatrix_det_ne_zero {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) :
    (baryToAffineMatrix A B C).det ≠ 0 := by
  rw [baryToAffineMatrix_def, Matrix.det_transpose]
  exact (affineToProj_det_eq_zero_iff_collinear A B C).not.mpr
    (affineIndependent_iff_not_collinear_set.mp h)

theorem baryToAffineMatrix_mulVec_baryToProj {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) (X : EuclideanSpace ℝ (Fin 2)) :
    (baryToAffineMatrix A B C).mulVec (baryToProj h X) = affineToProj X := by
  have hmem : X ∈ affineSpan ℝ (Set.range ![A, B, C]) := by
    have htop : affineSpan ℝ (Set.range ![A, B, C]) = ⊤ :=
      (h.affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr (by simp)
    rw [htop]; exact AffineSubspace.mem_top ℝ _ X
  have hrec : baryPoint A B C (baryToProj h X 0) (baryToProj h X 1) (baryToProj h X 2) = X := by
    have h1 := baryPoint_orthBaryCoord h X
    rw [triangleOrthProj_of_mem_affineSpan A B C hmem] at h1
    exact h1
  have hsum : baryToProj h X 0 + baryToProj h X 1 + baryToProj h X 2 = 1 := by
    simpa [Fin.sum_univ_three, add_assoc] using sum_baryToProj h X
  have hlin : X = baryToProj h X 0 • A + baryToProj h X 1 • B + baryToProj h X 2 • C := by
    nth_rw 1 [← hrec, baryPoint_eq_linear_combination A B C (hsum ▸ one_ne_zero)]
    simp only [baryToProj_apply] at hsum ⊢
    rw [hsum, inv_one, one_mul, one_mul, one_mul]
  ext i; fin_cases i
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hlin
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0
    simp only [Fin.zero_eta, Fin.isValue, baryToAffineMatrix_def, affineToProj_def, mulVec,
      dotProduct, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val,
      mul_comm]
    exact h0.symm
  · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hlin
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1
    simp only [Fin.mk_one, Fin.isValue, baryToAffineMatrix_def, affineToProj_def, mulVec,
      dotProduct, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val,
      mul_comm]
    exact h1.symm
  · simp only [Fin.reduceFinMk, Fin.isValue, baryToAffineMatrix_def, affineToProj_def, mulVec,
      dotProduct, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val,
      one_mul]
    exact hsum

/-- Cartesian symmetric conic matrix of the circumconic $\alpha y z + \beta z x + \gamma x y = 0$
relative to the planar triangle $(A, B, C)$ in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def cartesianCircumconicMatrix (A B C : EuclideanSpace ℝ (Fin 2))
    (α β γ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ((baryToAffineMatrix A B C)⁻¹)ᵀ * circumconicMatrix α β γ * (baryToAffineMatrix A B C)⁻¹

/-- Zero parameters produce the zero Cartesian circumconic matrix. -/
theorem cartesianCircumconicMatrix_zero (A B C : EuclideanSpace ℝ (Fin 2)) :
    cartesianCircumconicMatrix A B C 0 0 0 = 0 := by
  have hz : circumconicMatrix (0 : ℝ) 0 0 = 0 := by
    rw [circumconicMatrix_def]; ext i j; fin_cases i <;> fin_cases j <;> rfl
  simp [cartesianCircumconicMatrix, hz]

/-- Recover a Cartesian circumconic matrix from its barycentric congruence. -/
theorem cartesianCircumconicMatrix_eq_of_bary_conj {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) {M : Matrix (Fin 3) (Fin 3) ℝ} {α β γ : ℝ}
    (hM : (baryToAffineMatrix A B C)ᵀ * M * baryToAffineMatrix A B C = circumconicMatrix α β γ) :
    M = cartesianCircumconicMatrix A B C α β γ := by
  have hu := isUnit_iff_ne_zero.mpr (baryToAffineMatrix_det_ne_zero h)
  have hinvL : (baryToAffineMatrix A B C)⁻¹ * baryToAffineMatrix A B C = 1 :=
    Matrix.nonsing_inv_mul _ hu
  have hinvT : ((baryToAffineMatrix A B C)⁻¹)ᵀ * (baryToAffineMatrix A B C)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hu, Matrix.transpose_one]
  rw [cartesianCircumconicMatrix, ← hM]
  calc M = 1 * M * 1 := by simp
    _ = (((baryToAffineMatrix A B C)⁻¹)ᵀ * (baryToAffineMatrix A B C)ᵀ) * M *
          ((baryToAffineMatrix A B C)⁻¹ * baryToAffineMatrix A B C) := by
          rw [hinvT, hinvL]
    _ = ((baryToAffineMatrix A B C)⁻¹)ᵀ *
          ((baryToAffineMatrix A B C)ᵀ * M * baryToAffineMatrix A B C) *
          (baryToAffineMatrix A B C)⁻¹ := by
        simp [Matrix.mul_assoc, hinvL, Matrix.mul_nonsing_inv _ hu]

theorem cartesianCircumconicMatrix_isSymm (A B C : EuclideanSpace ℝ (Fin 2)) (α β γ : ℝ) :
    (cartesianCircumconicMatrix A B C α β γ).IsSymm :=
  isSymm_conj_aux (circumconicMatrix_isSymm α β γ)

theorem cartesianCircumconicMatrix_det_ne_zero {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) {α β γ : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0) :
    (cartesianCircumconicMatrix A B C α β γ).det ≠ 0 := by
  refine det_conj_ne_zero_aux ?_ (det_inv_ne_zero_aux (baryToAffineMatrix_det_ne_zero h))
  rw [circumconicMatrix_det]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hα) hβ) hγ

theorem isOnConic_cartesianCircumconicMatrix_iff {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) (α β γ : ℝ) (X : EuclideanSpace ℝ (Fin 2)) :
    IsOnConic (cartesianCircumconicMatrix A B C α β γ) (affineToProj X) ↔
      IsOnConic (circumconicMatrix α β γ) (baryToProj h X) := by
  rw [← baryToAffineMatrix_mulVec_baryToProj h X, cartesianCircumconicMatrix, isOnConic_mulVec]
  have hS := baryToAffineMatrix_det_ne_zero h
  have hinv : (baryToAffineMatrix A B C)⁻¹ * baryToAffineMatrix A B C = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hS)
  have hconj : (baryToAffineMatrix A B C)ᵀ * (((baryToAffineMatrix A B C)⁻¹)ᵀ *
      circumconicMatrix α β γ * (baryToAffineMatrix A B C)⁻¹) * baryToAffineMatrix A B C =
      circumconicMatrix α β γ := by
    calc _ = ((baryToAffineMatrix A B C)⁻¹ * baryToAffineMatrix A B C)ᵀ *
          circumconicMatrix α β γ * ((baryToAffineMatrix A B C)⁻¹ * baryToAffineMatrix A B C) := by
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = circumconicMatrix α β γ := by
            rw [hinv, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  rw [hconj]

/-- **Euclidean Lemma 2.2**: Given an affinely independent planar triangle
$(A, B, C)$ in `EuclideanSpace ℝ (Fin 2)` and a homogeneous barycentric line `baryLine h u v w`,
geometric isogonal conjugation maps points on the line (away from the circumcircle) onto a line
when $u = 0 \lor v = 0 \lor w = 0$, and onto a nonsingular circumconic otherwise. -/
theorem isogonalConjugate_mem_line_or_circumconic {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) {u v w : ℝ} (hℓ : ![u, v, w] ≠ (0 : Fin 3 → ℝ)) :
    (u = 0 ∨ v = 0 ∨ w = 0 →
      ∃ Γ : Fin 3 → ℝ, Γ ≠ 0 ∧ ∀ X : EuclideanSpace ℝ (Fin 2), X ∈ baryLine h u v w →
        dotProduct Γ (projIsogonal (‖B -ᵥ C‖ ^ 2) (‖C -ᵥ A‖ ^ 2) (‖A -ᵥ B‖ ^ 2)
          (baryToProj h X)) = 0 ∧
        (let p' := projIsogonal (‖B -ᵥ C‖ ^ 2) (‖C -ᵥ A‖ ^ 2) (‖A -ᵥ B‖ ^ 2) (baryToProj h X)
         p' 0 + p' 1 + p' 2 ≠ 0 → isogonalConjugate h X ∈ baryLine h (Γ 0) (Γ 1) (Γ 2))) ∧
    (u ≠ 0 → v ≠ 0 → w ≠ 0 →
      let M := cartesianCircumconicMatrix A B C
        (u * ‖B -ᵥ C‖ ^ 2) (v * ‖C -ᵥ A‖ ^ 2) (w * ‖A -ᵥ B‖ ^ 2)
      M.IsSymm ∧ M.det ≠ 0 ∧
      IsOnConic M (affineToProj A) ∧ IsOnConic M (affineToProj B) ∧
      IsOnConic M (affineToProj C) ∧
      ∀ X : EuclideanSpace ℝ (Fin 2), X ∈ baryLine h u v w →
        let p' := projIsogonal (‖B -ᵥ C‖ ^ 2) (‖C -ᵥ A‖ ^ 2) (‖A -ᵥ B‖ ^ 2) (baryToProj h X)
        p' 0 + p' 1 + p' 2 ≠ 0 → IsOnConic M (affineToProj (isogonalConjugate h X))) := by
  have ha : 0 < ‖B -ᵥ C‖ ^ 2 := by
    rw [← dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2))]; exact dist_sq_BC_pos h
  have hb : 0 < ‖C -ᵥ A‖ ^ 2 := by
    rw [← dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2))]; exact dist_sq_CA_pos h
  have hc : 0 < ‖A -ᵥ B‖ ^ 2 := by
    rw [← dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2))]; exact dist_sq_AB_pos h
  have hX_dot : ∀ X : EuclideanSpace ℝ (Fin 2), X ∈ baryLine h u v w →
      dotProduct ![u, v, w] (baryToProj h X) = 0 := fun X hX ↦ by
    rcases (mem_baryLine_iff h u v w X).mp hX with ⟨hXs, hform⟩
    have hproj : ∀ i : Fin 3, baryToProj h X i = spanBaryCoord h i ⟨X, hXs⟩ := fun i ↦ by
      rw [baryToProj_apply, orthBaryCoord_of_mem_affineSpan h hXs i]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val, hproj 0, hproj 1, hproj 2]
    exact hform
  have hIsog_eq : ∀ X : EuclideanSpace ℝ (Fin 2),
      isogonalConjugate h X = baryPoint A B C
        ((projIsogonal (‖B -ᵥ C‖ ^ 2) (‖C -ᵥ A‖ ^ 2) (‖A -ᵥ B‖ ^ 2) (baryToProj h X)) 0)
        ((projIsogonal (‖B -ᵥ C‖ ^ 2) (‖C -ᵥ A‖ ^ 2) (‖A -ᵥ B‖ ^ 2) (baryToProj h X)) 1)
        ((projIsogonal (‖B -ᵥ C‖ ^ 2) (‖C -ᵥ A‖ ^ 2) (‖A -ᵥ B‖ ^ 2) (baryToProj h X)) 2) :=
    fun X ↦ by
      simp only [isogonalConjugate_def, paramIsogonalPoint_def, projIsogonal_zero,
        projIsogonal_one, projIsogonal_two, baryToProj_apply]
      congr 1; ring
  constructor
  · intro hvtx
    obtain ⟨Γ, hΓne, hΓdot, _⟩ := projIsogonal_line_through_vertex ha hb hc hℓ hvtx
    refine ⟨Γ, hΓne, fun X hX ↦ ⟨hΓdot _ (hX_dot X hX), fun hsum ↦ ?_⟩⟩
    rw [hIsog_eq X, baryPoint_mem_baryLine_iff h hsum]
    simpa only [dotProduct, Fin.sum_univ_three] using hΓdot _ (hX_dot X hX)
  · intro hu hv hw M
    have hpart2 := projIsogonal_line_avoiding_vertices ha hb hc hu hv hw
    refine ⟨cartesianCircumconicMatrix_isSymm _ _ _ _ _ _,
      cartesianCircumconicMatrix_det_ne_zero h (mul_ne_zero hu ha.ne')
        (mul_ne_zero hv hb.ne') (mul_ne_zero hw hc.ne'),
      ?_, ?_, ?_, ?_⟩
    · rw [isOnConic_cartesianCircumconicMatrix_iff h]
      have hA : baryToProj h A = ![1, 0, 0] := by ext i; fin_cases i <;> simp [baryToProj_apply]
      rw [hA]; exact hpart2.2.2.1
    · rw [isOnConic_cartesianCircumconicMatrix_iff h]
      have hB : baryToProj h B = ![0, 1, 0] := by ext i; fin_cases i <;> simp [baryToProj_apply]
      rw [hB]; exact hpart2.2.2.2.1
    · rw [isOnConic_cartesianCircumconicMatrix_iff h]
      have hC : baryToProj h C = ![0, 0, 1] := by ext i; fin_cases i <;> simp [baryToProj_apply]
      rw [hC]; exact hpart2.2.2.2.2.1
    · intro X hX p' hp'sum
      change p' 0 + p' 1 + p' 2 ≠ 0 at hp'sum
      rw [isOnConic_cartesianCircumconicMatrix_iff h, hIsog_eq X]
      have hbary := baryToProj_baryPoint (u := p' 0) (v := p' 1) (w := p' 2) h hp'sum
      change baryToProj h (baryPoint A B C (p' 0) (p' 1) (p' 2)) =
        baryWeights (p' 0) (p' 1) (p' 2) at hbary
      rw [hbary, isOnConic_circumconicMatrix_iff]
      have hM' := hpart2.2.2.2.2.2.1 (baryToProj h X) (hX_dot X hX)
      rw [isOnConic_circumconicMatrix_iff] at hM'
      simp only [baryWeights_zero, baryWeights_one, baryWeights_two]
      linear_combination (p' 0 + p' 1 + p' 2)⁻¹ ^ 2 * hM'

end IsogonalLine

end Papers.arxiv_2511_13298
