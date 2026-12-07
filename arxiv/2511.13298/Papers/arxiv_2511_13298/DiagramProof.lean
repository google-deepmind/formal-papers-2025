module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kazimierz Chomicz, Miłosz Płatek, Konstanty Smolira, Dylan Wyrzykowski, "A Family of Eight-Point
Conics Associated with the Cyclic Quadrilateral", arXiv:2511.13298 (v1),
https://arxiv.org/abs/2511.13298. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2511_13298.PencilProjectivity

/-!
# Projective Commutative-Diagram Proof of the Eight-Point Conic Theorem

Formalization of the Section 2.3 projective commutative-diagram (`\begin{tikzcd}`) proof of
Theorem 2.5 in `arXiv:2511.13298v1`:

* Perspective projection between the Euler lines `OH_A` and `OH_D` from `∞_{H_A H_D}`
  (`H_A - H_D = D - A`).
* Three-point equality of `φ_A` and `φ_D ∘ π_{OH_D} ∘ π_{∞_{H_A H_D}}` at `∞` (circumcircle),
  `H_A`/`H_D` (five-point conic through `A, B, C, D, O`), and `O` (rectangular circumhyperbola).
* Six-point conic existence theorem `exists_conic_six_points_pencil`.

## Main declarations
* `eulerLinePoint`, `IsCyclicQuad.orthocenter_sub_orthocenter`,
  `IsCyclicQuad.eulerLinePoint_sub_eq_smul`, `eulerPencilWeight`, `phiAPencil`,
  `phiDPencil`, `phiA_pencil_linear`, `phiA_pencil_four_points`, `phiA_pencil_at_lam`,
  `phiD_pencil_at_lam`, `phiA_pencil_eq_smul_phiD_pencil`, `exists_conic_six_points_pencil`.

## Source correspondence
* `A_Family_of_Eight-Point_Conics_arXiv.tex` (`arXiv:2511.13298v1`),
  Section 2.3, `\begin{tikzcd}` proof of Theorem 2.5.

## Formalization Notes
None.
-/

public section

open EuclideanGeometry Matrix
open scoped InnerProductSpace Matrix LinearAlgebra.Projectivization

namespace Papers.arxiv_2511_13298

local notation "P2" => EuclideanSpace ℝ (Fin 2)
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ


/-! ### Section 2.3 Commutative-Diagram Proof of Theorem 2.5 -/

section DiagramProof

/-- Affine point `O + lam • (H - O)` on the Euler line of a triangle with circumcenter `O` and
orthocenter `H`. -/
def eulerLinePoint (O H : P2) (lam : ℝ) : P2 := O + lam • (H - O)

/-- Definitional unfolding of `eulerLinePoint`. -/
theorem eulerLinePoint_def (O H : P2) (lam : ℝ) :
    eulerLinePoint O H lam = O + lam • (H - O) := by rfl

/-- In a cyclic quadrilateral `ABCD`, the difference `H_A - H_D` of the orthocenters of `△BCD`
and `△ABC` equals `D - A`. -/
theorem IsCyclicQuad.orthocenter_sub_orthocenter {A B C D O : P2} {R : ℝ}
    (h : IsCyclicQuad A B C D O R) :
    h.subTriangleA.orthocenter - h.subTriangleD.orthocenter = D - A := by
  rw [h.subTriangleA_centers.2.2, h.subTriangleD_centers.2.2]; module

/-- **Perspective projection from `∞_{H_A H_D}`**: for every `lam : ℝ`, the displacement
`P_A(lam) - P_D(lam)` between corresponding Euler-line points on `OH_A` and `OH_D` equals
`lam • (D - A)`, parallel to the line `H_A H_D`. -/
theorem IsCyclicQuad.eulerLinePoint_sub_eq_smul {A B C D O : P2} {R : ℝ}
    (h : IsCyclicQuad A B C D O R) (lam : ℝ) :
    eulerLinePoint O h.subTriangleA.orthocenter lam -
        eulerLinePoint O h.subTriangleD.orthocenter lam = lam • (D - A) := by
  rw [eulerLinePoint_def, eulerLinePoint_def, ← h.orthocenter_sub_orthocenter]; module

/-- Homogeneous barycentric coordinates `s • w_O + t • (w_H - w_O)` parametrizing the projective
Euler line of a triangle with side lengths `(a, b, c)` (`(s, t) = (1, lam)` gives `O + lam(H - O)`
and `(s, t) = (0, 1)` gives the Euler infinity point). -/
noncomputable def eulerPencilWeight (a b c s t : ℝ) : Fin 3 → ℝ :=
  ![s * (doubleAreaSq a b c - halfConwaySB a b c * halfConwaySC a b c) +
      t * (3 * halfConwaySB a b c * halfConwaySC a b c - doubleAreaSq a b c),
    s * (doubleAreaSq b c a - halfConwaySC a b c * halfConwaySA a b c) +
      t * (3 * halfConwaySC a b c * halfConwaySA a b c - doubleAreaSq b c a),
    s * (doubleAreaSq c a b - halfConwaySA a b c * halfConwaySB a b c) +
      t * (3 * halfConwaySA a b c * halfConwaySB a b c - doubleAreaSq c a b)]

private noncomputable def triPencil {X Y Z : P2}
    (hXYZ : AffineIndependent ℝ ![X, Y, Z]) (W : P2) (s t : ℝ) : M3 :=
  baryConicToCartesianMatrix X Y Z (lemksLinearMap (dist Y Z ^ 2) (dist Z X ^ 2) (dist X Y ^ 2)
    (orthBaryCoord hXYZ 0 W) (orthBaryCoord hXYZ 1 W) (orthBaryCoord hXYZ 2 W)
    (eulerPencilWeight (dist Y Z) (dist Z X) (dist X Y) s t))

/-- Projective pencil map `φ_A : OH_A → C(A, B, C, D)` obtained from Lemma 2.9 applied to
triangle `△BCD`, point `A`, and Euler line `OH_A`. -/
noncomputable def phiAPencil {A B C D O : P2} {R : ℝ}
    (h : IsCyclicQuad A B C D O R) (s t : ℝ) : M3 := triPencil h.affineIndependent_BCD A s t

/-- Projective pencil map `φ_D : OH_D → C(A, B, C, D)` obtained from Lemma 2.9 applied to
triangle `△ABC`, point `D`, and Euler line `OH_D`. -/
noncomputable def phiDPencil {A B C D O : P2} {R : ℝ}
    (h : IsCyclicQuad A B C D O R) (s t : ℝ) : M3 := triPencil h.affineIndependent_ABC D s t

private noncomputable def circleMatrix (O : P2) (R : ℝ) : M3 :=
  complexConicMatrix 0 (-2 * star (eucToComplex O)) 1 (‖O‖ ^ 2 - R ^ 2)

private lemma circleMatrix_quad_eval (O : P2) (R : ℝ) (p : P2) :
    dotProduct (affineToProj p) ((circleMatrix O R).mulVec (affineToProj p)) =
      ‖p - O‖ ^ 2 - R ^ 2 := by
  simp only [circleMatrix, complexConicMatrix_def, mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.of_apply, Matrix.cons_val, affineToProj_zero, affineToProj_one, affineToProj_two,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
    Complex.star_def, Complex.conj_re, Complex.conj_im, eucToComplex_re, eucToComplex_im,
    Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.re_ofNat,
    Complex.im_ofNat, Complex.zero_re, Complex.zero_im]; ring

private lemma circleMatrix_eq_smul_baryConicToCartesianMatrix {X Y Z O : P2} {R : ℝ}
    (hXYZ : AffineIndependent ℝ ![X, Y, Z])
    (hX : dist X O = R) (hY : dist Y O = R) (hZ : dist Z O = R) :
    circleMatrix O R = (-1 / 2 : ℝ) • baryConicToCartesianMatrix X Y Z
      (circumconicMatrix (dist Y Z ^ 2) (dist Z X ^ 2) (dist X Y ^ 2)) := by
  set M₁ := circleMatrix O R
  set M₂ := (-1 / 2 : ℝ) • baryConicToCartesianMatrix X Y Z
    (circumconicMatrix (dist Y Z ^ 2) (dist Z X ^ 2) (dist X Y ^ 2))
  have hs₁ : ∀ i j, M₁ j i = M₁ i j :=
    fun i j ↦ congrFun (congrFun (complexConicMatrix_isSymm _ _ _ _) i) j
  have hM₂sym : M₂.IsSymm := by
    dsimp only [M₂]; rw [Matrix.IsSymm, Matrix.transpose_smul,
      (baryConicToCartesianMatrix_isSymm X Y Z (circumconicMatrix_isSymm _ _ _)).eq]
  have hs₂ : ∀ i j, M₂ j i = M₂ i j := fun i j ↦ congrFun (congrFun hM₂sym i) j
  have hquad_eq : ∀ p : P2,
      dotProduct (affineToProj p) (M₁.mulVec (affineToProj p)) =
        dotProduct (affineToProj p) (M₂.mulVec (affineToProj p)) := by
    intro p
    set u := orthBaryCoord hXYZ 0 p; set v := orthBaryCoord hXYZ 1 p
    set w := orthBaryCoord hXYZ 2 p
    have hsum : u + v + w = 1 := by
      simpa only [Fin.sum_univ_three, add_assoc] using sum_orthBaryCoord hXYZ p
    have hlin := smul_baryPoint X Y Z (hsum ▸ one_ne_zero); rw [hsum, one_smul] at hlin
    have h0 : baryPoint X Y Z u v w 0 = u * X 0 + v * Y 0 + w * Z 0 := by
      simpa using congrArg (fun q : P2 ↦ q 0) hlin
    have h1 : baryPoint X Y Z u v w 1 = u * X 1 + v * Y 1 + w * Z 1 := by
      simpa using congrArg (fun q : P2 ↦ q 1) hlin
    have hXO : ‖X - O‖ ^ 2 = R ^ 2 := by rw [← dist_eq_norm, hX]
    have hYO : ‖Y - O‖ ^ 2 = R ^ 2 := by rw [← dist_eq_norm, hY]
    have hZO : ‖Z - O‖ ^ 2 = R ^ 2 := by rw [← dist_eq_norm, hZ]
    have hdist_sq (P Q : P2) : dist P Q ^ 2 = (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have hdist_bary : ‖baryPoint X Y Z u v w - O‖ ^ 2 - R ^ 2 =
        -(dist Y Z ^ 2 * v * w + dist Z X ^ 2 * u * w + dist X Y ^ 2 * u * v) := by
      have hu : u = 1 - v - w := by linarith
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hXO hYO hZO ⊢
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] at hXO hYO hZO ⊢
      rw [h0, h1, hdist_sq Y Z, hdist_sq Z X, hdist_sq X Y, hu]
      linear_combination (1 - v - w) * hXO + v * hYO + w * hZO
    have hM₂val : dotProduct (affineToProj p) (M₂.mulVec (affineToProj p)) =
        -(dist Y Z ^ 2 * v * w + dist Z X ^ 2 * u * w + dist X Y ^ 2 * u * v) := by
      simp only [M₂, smul_mulVec, dotProduct_smul, smul_eq_mul, baryConicToCartesianMatrix_def,
        Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
        projToBaryMatrix_mulVec_affineToProj hXYZ p, circumconicMatrix_def]
      simp only [u, v, w, vecMul, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val]; ring
    rw [circleMatrix_quad_eval, hM₂val, ← baryPoint_orthBaryCoord_eq_self hXYZ p, hdist_bary]
  have hDiff_eval (p : P2) :
      (M₁ - M₂) 0 0 * p 0 ^ 2 + 2 * (M₁ - M₂) 0 1 * p 0 * p 1 + (M₁ - M₂) 1 1 * p 1 ^ 2 +
        2 * (M₁ - M₂) 0 2 * p 0 + 2 * (M₁ - M₂) 1 2 * p 1 + (M₁ - M₂) 2 2 = 0 := by
    have h := sub_eq_zero.mpr (hquad_eq p)
    simp only [Matrix.sub_apply, mulVec, dotProduct, Fin.sum_univ_three,
      affineToProj_zero, affineToProj_one, affineToProj_two, hs₁, hs₂] at h ⊢
    linear_combination h
  have e0 := hDiff_eval !₂[0, 0]; have e1 := hDiff_eval !₂[1, 0]; have e2 := hDiff_eval !₂[-1, 0]
  have e3 := hDiff_eval !₂[0, 1]; have e4 := hDiff_eval !₂[0, -1]; have e5 := hDiff_eval !₂[1, 1]
  simp only [Matrix.sub_apply, Matrix.cons_val] at e0 e1 e2 e3 e4 e5
  norm_num at e0 e1 e2 e3 e4 e5
  have h10 : M₁ 1 0 = M₁ 0 1 := hs₁ 0 1
  have h20 : M₁ 2 0 = M₁ 0 2 := hs₁ 0 2
  have h21 : M₁ 2 1 = M₁ 1 2 := hs₁ 1 2
  have h10' : M₂ 1 0 = M₂ 0 1 := hs₂ 0 1
  have h20' : M₂ 2 0 = M₂ 0 2 := hs₂ 0 2
  have h21' : M₂ 2 1 = M₂ 1 2 := hs₂ 1 2
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h10, h20, h21, h10', h20', h21'] <;>
    exact sub_eq_zero.mp (by linarith)

private lemma triPencil_linear {X Y Z : P2}
    (hXYZ : AffineIndependent ℝ ![X, Y, Z]) (W : P2) (s t : ℝ) :
    triPencil hXYZ W s t = s • triPencil hXYZ W 1 0 + t • triPencil hXYZ W 0 1 := by
  have hw : eulerPencilWeight (dist Y Z) (dist Z X) (dist X Y) s t =
      s • eulerPencilWeight (dist Y Z) (dist Z X) (dist X Y) 1 0 +
      t • eulerPencilWeight (dist Y Z) (dist Z X) (dist X Y) 0 1 := by
    ext i; fin_cases i <;> simp [eulerPencilWeight]
  dsimp only [triPencil]
  rw [hw, map_add, map_smul, map_smul, baryConicToCartesianMatrix_def,
    baryConicToCartesianMatrix_def, baryConicToCartesianMatrix_def]
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.transpose_apply, smul_eq_mul, Fin.sum_univ_three]; ring

private lemma triPencil_four_points {X Y Z : P2}
    (hXYZ : AffineIndependent ℝ ![X, Y, Z]) (W : P2) (s t : ℝ) :
    (triPencil hXYZ W s t).IsSymm ∧
      IsAffineOnConic (triPencil hXYZ W s t) W ∧ IsAffineOnConic (triPencil hXYZ W s t) X ∧
      IsAffineOnConic (triPencil hXYZ W s t) Y ∧ IsAffineOnConic (triPencil hXYZ W s t) Z := by
  have hv := lemksLinearMap_isOnConic_vertices_and_target
    (dist Y Z ^ 2) (dist Z X ^ 2) (dist X Y ^ 2)
    (orthBaryCoord hXYZ 0 W) (orthBaryCoord hXYZ 1 W) (orthBaryCoord hXYZ 2 W)
    (eulerPencilWeight (dist Y Z) (dist Z X) (dist X Y) s t)
  have hX : ![orthBaryCoord hXYZ 0 X, orthBaryCoord hXYZ 1 X, orthBaryCoord hXYZ 2 X] =
      ![1, 0, 0] := by ext i; fin_cases i <;> simp
  have hY : ![orthBaryCoord hXYZ 0 Y, orthBaryCoord hXYZ 1 Y, orthBaryCoord hXYZ 2 Y] =
      ![0, 1, 0] := by ext i; fin_cases i <;> simp
  have hZ : ![orthBaryCoord hXYZ 0 Z, orthBaryCoord hXYZ 1 Z, orthBaryCoord hXYZ 2 Z] =
      ![0, 0, 1] := by ext i; fin_cases i <;> simp
  refine ⟨baryConicToCartesianMatrix_isSymm X Y Z (lemksLinearMap_isSymm _ _ _ _ _ _ _),
    ?_, ?_, ?_, ?_⟩
  · rw [isAffineOnConic_iff, triPencil, isOnConic_baryConicToCartesianMatrix_iff hXYZ]
    exact hv.2.2.2
  · rw [isAffineOnConic_iff, triPencil, isOnConic_baryConicToCartesianMatrix_iff hXYZ, hX]
    exact hv.1
  · rw [isAffineOnConic_iff, triPencil, isOnConic_baryConicToCartesianMatrix_iff hXYZ, hY]
    exact hv.2.1
  · rw [isAffineOnConic_iff, triPencil, isOnConic_baryConicToCartesianMatrix_iff hXYZ, hZ]
    exact hv.2.2.1

private lemma triPencil_one_lam {X Y Z : P2}
    (hXYZ : AffineIndependent ℝ ![X, Y, Z]) (W : P2) (lam : ℝ) :
    triPencil hXYZ W 1 lam =
      (2 * doubleAreaSq (dist Y Z) (dist Z X) (dist X Y)) •
        euclideanLemksMap hXYZ W
          (eulerLinePoint (Affine.Simplex.mk ![X, Y, Z] hXYZ).circumcenter
            (Affine.Triangle.orthocenter ⟨![X, Y, Z], hXYZ⟩) lam) := by
  set T : Affine.Triangle ℝ P2 := ⟨![X, Y, Z], hXYZ⟩
  set a := dist Y Z; set b := dist Z X; set c := dist X Y
  set S2 := doubleAreaSq a b c
  have hS2 : S2 ≠ 0 := (doubleAreaSq_dist_pos hXYZ).ne'
  have hw_sh : eulerPencilWeight a b c 1 lam =
      ![shinagawaWeight (1 - lam) (3 * lam - 1) a b c,
        shinagawaWeight (1 - lam) (3 * lam - 1) b c a,
        shinagawaWeight (1 - lam) (3 * lam - 1) c a b] := by
    ext i; fin_cases i <;>
      simp [eulerPencilWeight, shinagawaWeight_apply, doubleAreaSq_apply, heronPoly16_apply,
        halfConwaySA_apply, halfConwaySB_apply, halfConwaySC_apply] <;> ring
  have hP : eulerLinePoint T.circumcenter T.orthocenter lam =
      baryPoint X Y Z (eulerPencilWeight a b c 1 lam 0) (eulerPencilWeight a b c 1 lam 1)
        (eulerPencilWeight a b c 1 lam 2) := by
    have hT0 : T.points 0 = X := rfl; have hT1 : T.points 1 = Y := rfl
    have hT2 : T.points 2 = Z := rfl
    rw [hw_sh]; apply eq_of_vsub_eq_zero; simp only [Matrix.cons_val]
    rw [← hT0, ← hT1, ← hT2, show a = dist (T.points 1) (T.points 2) from rfl,
      show b = dist (T.points 2) (T.points 0) from rfl,
      show c = dist (T.points 0) (T.points 1) from rfl,
      ← shinagawaCenter_def (T.points 0) (T.points 1) (T.points 2) (1 - lam) (3 * lam - 1),
      ← vsub_sub_vsub_cancel_right _ _ T.circumcenter,
      shinagawaCenter_vsub_circumcenter T (by ring_nf; norm_num),
      show ((1 - lam) + (3 * lam - 1)) / (3 * (1 - lam) + (3 * lam - 1)) = lam by ring,
      eulerLinePoint_def, vsub_eq_sub, vsub_eq_sub, add_sub_cancel_left, sub_self]
  have hsum : eulerPencilWeight a b c 1 lam 0 + eulerPencilWeight a b c 1 lam 1 +
      eulerPencilWeight a b c 1 lam 2 = 2 * S2 := by
    rw [hw_sh]; simp only [Matrix.cons_val]
    linarith [shinagawaWeight_sum (1 - lam) (3 * lam - 1) a b c]
  have hproj : baryToProj hXYZ (eulerLinePoint T.circumcenter T.orthocenter lam) =
      (2 * S2)⁻¹ • eulerPencilWeight a b c 1 lam := by
    rw [hP, baryToProj_baryPoint hXYZ (hsum ▸ mul_ne_zero (by norm_num) hS2)]
    ext i; fin_cases i <;>
      simp only [baryWeights_zero, baryWeights_one, baryWeights_two, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Pi.smul_apply, smul_eq_mul] <;> rw [hsum]
  rw [euclideanLemksMap_def, hproj, map_smul, baryConicToCartesianMatrix_def,
    Matrix.mul_smul, Matrix.smul_mul, ← baryConicToCartesianMatrix_def, ← triPencil,
    smul_smul, mul_inv_cancel₀ (mul_ne_zero (by norm_num) hS2), one_smul]

/-- Evaluation of `phiAPencil h 1 lam` in terms of `euclideanLemksMap`. -/
theorem phiA_pencil_at_lam {A B C D O : P2} {R : ℝ} (h : IsCyclicQuad A B C D O R) (lam : ℝ) :
    phiAPencil h 1 lam =
      (2 * doubleAreaSq (dist C D) (dist D B) (dist B C)) •
        euclideanLemksMap h.affineIndependent_BCD A
          (eulerLinePoint (Affine.Simplex.mk ![B, C, D] h.affineIndependent_BCD).circumcenter
            (Affine.Triangle.orthocenter ⟨![B, C, D], h.affineIndependent_BCD⟩) lam) :=
  triPencil_one_lam h.affineIndependent_BCD A lam

/-- Evaluation of `phiDPencil h 1 lam` in terms of `euclideanLemksMap`. -/
theorem phiD_pencil_at_lam {A B C D O : P2} {R : ℝ} (h : IsCyclicQuad A B C D O R) (lam : ℝ) :
    phiDPencil h 1 lam =
      (2 * doubleAreaSq (dist B C) (dist C A) (dist A B)) •
        euclideanLemksMap h.affineIndependent_ABC D
          (eulerLinePoint (Affine.Simplex.mk ![A, B, C] h.affineIndependent_ABC).circumcenter
            (Affine.Triangle.orthocenter ⟨![A, B, C], h.affineIndependent_ABC⟩) lam) :=
  triPencil_one_lam h.affineIndependent_ABC D lam

/-- Linearity of `phiAPencil` in homogeneous Euler-line parameters `(s, t)`. -/
theorem phiA_pencil_linear {A B C D O : P2} {R : ℝ} (h : IsCyclicQuad A B C D O R) (s t : ℝ) :
    phiAPencil h s t = s • phiAPencil h 1 0 + t • phiAPencil h 0 1 :=
  triPencil_linear h.affineIndependent_BCD A s t

/-- Symmetry and incidence of `phiAPencil h s t` on the four vertices `A, B, C, D`. -/
theorem phiA_pencil_four_points {A B C D O : P2} {R : ℝ}
    (h : IsCyclicQuad A B C D O R) (s t : ℝ) :
    (phiAPencil h s t).IsSymm ∧
      IsAffineOnConic (phiAPencil h s t) A ∧ IsAffineOnConic (phiAPencil h s t) B ∧
      IsAffineOnConic (phiAPencil h s t) C ∧ IsAffineOnConic (phiAPencil h s t) D :=
  triPencil_four_points h.affineIndependent_BCD A s t

private lemma cyclic_triangle_bary_on_circumcircle {X Y Z W O : P2} {R : ℝ}
    (hXYZ : AffineIndependent ℝ ![X, Y, Z])
    (hW : dist W O = R) (hX : dist X O = R) (hY : dist Y O = R) (hZ : dist Z O = R) :
    (Affine.Simplex.mk ![X, Y, Z] hXYZ).circumcenter = O ∧
      dist Y Z ^ 2 * orthBaryCoord hXYZ 1 W * orthBaryCoord hXYZ 2 W +
      dist Z X ^ 2 * orthBaryCoord hXYZ 2 W * orthBaryCoord hXYZ 0 W +
      dist X Y ^ 2 * orthBaryCoord hXYZ 0 W * orthBaryCoord hXYZ 1 W = 0 := by
  have hsum : orthBaryCoord hXYZ 0 W + orthBaryCoord hXYZ 1 W + orthBaryCoord hXYZ 2 W = 1 := by
    simpa only [Fin.sum_univ_three, add_assoc] using sum_orthBaryCoord hXYZ W
  have htop : affineSpan ℝ (Set.range (Affine.Simplex.mk ![X, Y, Z] hXYZ).points) = ⊤ :=
    (hXYZ.affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr (by simp)
  have hc := (Affine.Simplex.mk ![X, Y, Z] hXYZ).eq_circumcenter_of_dist_eq
    (htop ▸ AffineSubspace.mem_top ℝ _ O) (r := R) fun i ↦ by fin_cases i <;> assumption
  have hr : (Affine.Simplex.mk ![X, Y, Z] hXYZ).circumradius = R := by
    rw [← (Affine.Simplex.mk ![X, Y, Z] hXYZ).dist_circumcenter_eq_circumradius 0, ← hc]; exact hX
  have hWeq := baryPoint_orthBaryCoord_eq_self hXYZ W
  have h1 := (dist_baryPoint_circumcenter_eq_circumradius_iff
    (Affine.Simplex.mk ![X, Y, Z] hXYZ) (hsum ▸ one_ne_zero)).mp
    (by simp only [Matrix.cons_val]; rw [hWeq, ← hc, hr]; exact hW)
  refine ⟨hc.symm, ?_⟩
  simp only [Matrix.cons_val] at h1; linear_combination h1

private lemma triPencil_at_inf {X Y Z W O : P2} {R : ℝ}
    (hXYZ : AffineIndependent ℝ ![X, Y, Z])
    (hW : dist W O = R) (hX : dist X O = R) (hY : dist Y O = R) (hZ : dist Z O = R) :
    ∃ k : ℝ, triPencil hXYZ W 0 1 = k • circleMatrix O R := by
  have h01sum : eulerPencilWeight (dist Y Z) (dist Z X) (dist X Y) 0 1 0 +
      eulerPencilWeight (dist Y Z) (dist Z X) (dist X Y) 0 1 1 +
      eulerPencilWeight (dist Y Z) (dist Z X) (dist X Y) 0 1 2 = 0 := by
    simp only [eulerPencilWeight, Matrix.cons_val, doubleAreaSq_apply, heronPoly16_apply,
      halfConwaySA_apply, halfConwaySB_apply, halfConwaySC_apply]; ring
  obtain ⟨k, hk⟩ := lemksLinearMap_of_sum_eq_zero_circumcircle
    (cyclic_triangle_bary_on_circumcircle hXYZ hW hX hY hZ).2 h01sum
  refine ⟨-2 * k, ?_⟩
  rw [triPencil, hk, baryConicToCartesianMatrix_def, Matrix.mul_smul, Matrix.smul_mul,
    ← baryConicToCartesianMatrix_def,
    circleMatrix_eq_smul_baryConicToCartesianMatrix hXYZ hX hY hZ, smul_smul]
  congr 1; ring

private lemma triPencil_one_one_props {X Y Z W O : P2} {R : ℝ}
    (hXYZ : AffineIndependent ℝ ![X, Y, Z])
    (hW : dist W O = R) (hX : dist X O = R) (hY : dist Y O = R) (hZ : dist Z O = R)
    (_hw0 : orthBaryCoord hXYZ 0 W ≠ 0) (hw1 : orthBaryCoord hXYZ 1 W ≠ 0)
    (hw2 : orthBaryCoord hXYZ 2 W ≠ 0) :
    triPencil hXYZ W 1 1 ≠ 0 ∧ IsAffineOnConic (triPencil hXYZ W 1 1) O := by
  set T : Affine.Triangle ℝ P2 := ⟨![X, Y, Z], hXYZ⟩
  set a := dist Y Z; set b := dist Z X; set c := dist X Y
  set S2 := doubleAreaSq a b c
  have hS2 : S2 ≠ 0 := (doubleAreaSq_dist_pos hXYZ).ne'
  obtain ⟨hOc, hCirc⟩ := cyclic_triangle_bary_on_circumcircle hXYZ hW hX hY hZ
  refine ⟨?_, ?_⟩
  · rw [triPencil_one_lam]
    refine smul_ne_zero (mul_ne_zero (by norm_num) hS2) ?_
    rw [euclideanLemksMap_def, baryConicToCartesianMatrix_ne_zero_iff hXYZ]
    intro h0
    have ha_ne : a ≠ 0 := dist_ne_zero.mpr (hXYZ.injective.ne (by decide : (1 : Fin 3) ≠ 2))
    have hb_ne : b ≠ 0 := dist_ne_zero.mpr (hXYZ.injective.ne (by decide : (2 : Fin 3) ≠ 0))
    have hc_ne : c ≠ 0 := dist_ne_zero.mpr (hXYZ.injective.ne (by decide : (0 : Fin 3) ≠ 1))
    have hH1 : eulerLinePoint T.circumcenter T.orthocenter 1 = T.orthocenter := by
      rw [eulerLinePoint_def]; module
    have hsumH : halfConwaySB a b c * halfConwaySC a b c +
        halfConwaySC a b c * halfConwaySA a b c +
        halfConwaySA a b c * halfConwaySB a b c = S2 :=
      (doubleAreaSq_eq_sum_mul_halfConway a b c).symm
    have hHbary : baryToProj hXYZ (eulerLinePoint T.circumcenter T.orthocenter 1) =
        S2⁻¹ • ![halfConwaySB a b c * halfConwaySC a b c,
          halfConwaySC a b c * halfConwaySA a b c,
          halfConwaySA a b c * halfConwaySB a b c] := by
      rw [hH1, ← baryOrthocenter_eq_orthocenter T, baryOrthocenter_def]
      simp only [T, Matrix.cons_val]
      rw [← halfConwaySA_dist X Y Z, ← halfConwaySB_dist X Y Z, ← halfConwaySC_dist X Y Z,
        baryToProj_baryPoint hXYZ (hsumH ▸ hS2)]
      ext i; fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, baryWeights_zero, baryWeights_one,
          baryWeights_two, Matrix.cons_val, Pi.smul_apply, smul_eq_mul, a, b, c] <;>
        rw [hsumH]
    rw [hHbary, map_smul, smul_eq_zero] at h0
    obtain ⟨t, ht⟩ := (lemksLinearMap_eq_zero_iff
      (pow_ne_zero 2 ha_ne) (pow_ne_zero 2 hb_ne) (pow_ne_zero 2 hc_ne) hw1 hw2
      ![halfConwaySB a b c * halfConwaySC a b c,
        halfConwaySC a b c * halfConwaySA a b c,
        halfConwaySA a b c * halfConwaySB a b c]).mp (h0.resolve_left (inv_ne_zero hS2))
    have h0' := congrFun ht 0; have h1' := congrFun ht 1; have h2' := congrFun ht 2
    simp only [Pi.smul_apply, projIsogonal_zero, projIsogonal_one, projIsogonal_two,
      Matrix.cons_val, smul_eq_mul] at h0' h1' h2'
    apply hS2; rw [← hsumH, h0', h1', h2']
    dsimp only [a, b, c]
    linear_combination t * hCirc
  · have hO_eq : O = baryPoint X Y Z (a ^ 2 * halfConwaySA a b c) (b ^ 2 * halfConwaySB a b c)
        (c ^ 2 * halfConwaySC a b c) := by
      rw [← hOc, ← baryCircumcenter_eq_circumcenter T, baryCircumcenter_def]
      simp only [T, Matrix.cons_val, ← dist_eq_norm_vsub P2]
      rw [← halfConwaySA_dist X Y Z, ← halfConwaySB_dist X Y Z, ← halfConwaySC_dist X Y Z]
    have hOsum : a ^ 2 * halfConwaySA a b c + b ^ 2 * halfConwaySB a b c +
        c ^ 2 * halfConwaySC a b c = 2 * S2 := by
      simp only [S2, doubleAreaSq_apply, heronPoly16_apply, halfConwaySA_apply, halfConwaySB_apply,
        halfConwaySC_apply]; ring
    rw [isAffineOnConic_iff, triPencil, hO_eq,
      isOnConic_baryConicToCartesianMatrix_baryPoint_iff hXYZ _
        (hOsum ▸ mul_ne_zero (by norm_num) hS2),
      isOnConic_iff, lemksLinearMap_def, circumconicMatrix_def]
    simp only [eulerPencilWeight, mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val, doubleAreaSq_apply, heronPoly16_apply, halfConwaySA_apply,
      halfConwaySB_apply, halfConwaySC_apply]; ring

private lemma triPencil_one_zero_rh {X Y Z W : P2}
    (hXYZ : AffineIndependent ℝ ![X, Y, Z])
    (hw0 : orthBaryCoord hXYZ 0 W ≠ 0) (hw1 : orthBaryCoord hXYZ 1 W ≠ 0)
    (hw2 : orthBaryCoord hXYZ 2 W ≠ 0)
    (hWH : W ≠ Affine.Triangle.orthocenter ⟨![X, Y, Z], hXYZ⟩) :
    IsRectangularHyperbolaMatrix (triPencil hXYZ W 1 0) := by
  rw [triPencil_one_lam]
  have hO0 : eulerLinePoint (Affine.Simplex.mk ![X, Y, Z] hXYZ).circumcenter
      (Affine.Triangle.orthocenter ⟨![X, Y, Z], hXYZ⟩) 0 =
      (Affine.Simplex.mk ![X, Y, Z] hXYZ).circumcenter := by
    rw [eulerLinePoint_def]; module
  rw [hO0]
  have hrh := euclideanLemksMap_at_circumcenter_isRectangularHyperbola hXYZ hw0 hw1 hw2 hWH
  have hs : 2 * doubleAreaSq (dist Y Z) (dist Z X) (dist X Y) ≠ 0 :=
    mul_ne_zero (by norm_num) (doubleAreaSq_dist_pos hXYZ).ne'
  rw [isRectangularHyperbolaMatrix_iff] at hrh ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.IsSymm, Matrix.transpose_smul, hrh.1.eq]
  · simp only [Matrix.smul_apply, smul_eq_mul, ← mul_add, hrh.2.1, mul_zero]
  · simp only [Matrix.smul_apply, smul_eq_mul]; exact hrh.2.2.imp (mul_ne_zero hs) (mul_ne_zero hs)

private lemma orthBaryCoord_cycle_one {X Y Z : P2}
    (hXYZ : AffineIndependent ℝ ![X, Y, Z]) (hYZX : AffineIndependent ℝ ![Y, Z, X]) (P : P2) :
    orthBaryCoord hXYZ 1 P = orthBaryCoord hYZX 0 P ∧
      orthBaryCoord hXYZ 2 P = orthBaryCoord hYZX 1 P := by
  have h1 := baryPoint_orthBaryCoord_eq_self hXYZ P
  have h2 := baryPoint_orthBaryCoord_eq_self hYZX P
  have hsum1 : orthBaryCoord hXYZ 0 P + orthBaryCoord hXYZ 1 P + orthBaryCoord hXYZ 2 P = 1 := by
    simpa only [Fin.sum_univ_three, add_assoc] using sum_orthBaryCoord hXYZ P
  have hsum2 : orthBaryCoord hYZX 0 P + orthBaryCoord hYZX 1 P + orthBaryCoord hYZX 2 P = 1 := by
    simpa only [Fin.sum_univ_three, add_assoc] using sum_orthBaryCoord hYZX P
  have hlin1 := smul_baryPoint X Y Z (hsum1 ▸ one_ne_zero)
  have hlin2 := smul_baryPoint Y Z X (hsum2 ▸ one_ne_zero)
  rw [hsum1, one_smul, h1] at hlin1
  rw [hsum2, one_smul, h2] at hlin2
  have hdep := Fintype.linearIndependent_iff.mp
    (affineIndependent_fin_three_iff_linearIndependent_vsub.mp hXYZ)
    ![orthBaryCoord hXYZ 1 P - orthBaryCoord hYZX 0 P,
      orthBaryCoord hXYZ 2 P - orthBaryCoord hYZX 1 P]
  have hcomb : (∑ i : Fin 2, ![orthBaryCoord hXYZ 1 P - orthBaryCoord hYZX 0 P,
      orthBaryCoord hXYZ 2 P - orthBaryCoord hYZX 1 P] i • ![Y -ᵥ X, Z -ᵥ X] i) = 0 := by
    rw [Fin.sum_univ_two]; simp only [Matrix.cons_val, vsub_eq_sub]
    have hx : orthBaryCoord hXYZ 0 P - orthBaryCoord hYZX 2 P =
        -((orthBaryCoord hXYZ 1 P - orthBaryCoord hYZX 0 P) +
          (orthBaryCoord hXYZ 2 P - orthBaryCoord hYZX 1 P)) := by linarith
    have hdiff : (orthBaryCoord hXYZ 0 P • X + orthBaryCoord hXYZ 1 P • Y +
        orthBaryCoord hXYZ 2 P • Z) -
        (orthBaryCoord hYZX 0 P • Y + orthBaryCoord hYZX 1 P • Z +
        orthBaryCoord hYZX 2 P • X) = 0 := by rw [← hlin1, ← hlin2, sub_self]
    calc _ = ((orthBaryCoord hXYZ 0 P • X + orthBaryCoord hXYZ 1 P • Y +
          orthBaryCoord hXYZ 2 P • Z) -
          (orthBaryCoord hYZX 0 P • Y + orthBaryCoord hYZX 1 P • Z +
          orthBaryCoord hYZX 2 P • X)) -
          ((orthBaryCoord hXYZ 0 P - orthBaryCoord hYZX 2 P) +
           (orthBaryCoord hXYZ 1 P - orthBaryCoord hYZX 0 P) +
           (orthBaryCoord hXYZ 2 P - orthBaryCoord hYZX 1 P)) • X := by module
      _ = 0 := by rw [hdiff, hx]; module
  have hv := hdep hcomb 0; have hw := hdep hcomb 1; simp only [Matrix.cons_val] at hv hw
  exact ⟨sub_eq_zero.mp hv, sub_eq_zero.mp hw⟩

private lemma orthBaryCoord_cyclicQuad_ne_zero_fst {X Y Z W O : P2} {R : ℝ}
    (hX : dist X O = R) (hZ : dist Z O = R) (hW : dist W O = R)
    (hR : 0 < R) (hXZ : X ≠ Z) (hXW : X ≠ W) (hZW : Z ≠ W)
    (hYZW : AffineIndependent ℝ ![Y, Z, W]) :
    orthBaryCoord hYZW 0 X ≠ 0 := by
  intro h0
  have hXeq := (baryPoint_orthBaryCoord_eq_self hYZW X).symm
  have hsum : orthBaryCoord hYZW 0 X + orthBaryCoord hYZW 1 X + orthBaryCoord hYZW 2 X = 1 := by
    simpa only [Fin.sum_univ_three, add_assoc] using sum_orthBaryCoord hYZW X
  have hlin := smul_baryPoint Y Z W (hsum ▸ one_ne_zero)
  rw [← hXeq, hsum, one_smul, h0, zero_smul, zero_add] at hlin
  have hdep := Fintype.linearIndependent_iff.mp
    (affineIndependent_fin_three_iff_linearIndependent_vsub.mp
      (affineIndependent_of_dist_eq hR hX hZ hW hXZ hXW hZW))
    ![orthBaryCoord hYZW 1 X, orthBaryCoord hYZW 2 X]
  have hcomb : (∑ i : Fin 2, ![orthBaryCoord hYZW 1 X, orthBaryCoord hYZW 2 X] i •
      ![Z -ᵥ X, W -ᵥ X] i) = 0 := by
    rw [Fin.sum_univ_two]; simp only [Matrix.cons_val, vsub_eq_sub]
    calc orthBaryCoord hYZW 1 X • (Z - X) + orthBaryCoord hYZW 2 X • (W - X)
        = (orthBaryCoord hYZW 1 X • Z + orthBaryCoord hYZW 2 X • W) -
            (orthBaryCoord hYZW 1 X + orthBaryCoord hYZW 2 X) • X := by module
      _ = 0 := by rw [← hlin, show orthBaryCoord hYZW 1 X + orthBaryCoord hYZW 2 X = 1 by
          linarith, one_smul, sub_self]
  have hv := hdep hcomb 0; have hw := hdep hcomb 1; simp at hv hw; linarith

private lemma orthBaryCoord_cyclicQuad_ne_zero {X Y Z W O : P2} {R : ℝ}
    (hX : dist X O = R) (hY : dist Y O = R) (hZ : dist Z O = R) (hW : dist W O = R)
    (hR : 0 < R) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hXW : X ≠ W)
    (hYZ : Y ≠ Z) (hYW : Y ≠ W) (hZW : Z ≠ W) :
    let hYZW := affineIndependent_of_dist_eq hR hY hZ hW hYZ hYW hZW
    orthBaryCoord hYZW 0 X ≠ 0 ∧ orthBaryCoord hYZW 1 X ≠ 0 ∧ orthBaryCoord hYZW 2 X ≠ 0 := by
  intro hYZW
  have hZWY := affineIndependent_of_dist_eq hR hZ hW hY hZW hYZ.symm hYW.symm
  have hWYZ := affineIndependent_of_dist_eq hR hW hY hZ hYW.symm hZW.symm hYZ
  have h1 := orthBaryCoord_cyclicQuad_ne_zero_fst hX hW hY hR hXW hXY hYW.symm hZWY
  have h2 := orthBaryCoord_cyclicQuad_ne_zero_fst hX hY hZ hR hXY hXZ hYZ hWYZ
  refine ⟨orthBaryCoord_cyclicQuad_ne_zero_fst hX hZ hW hR hXZ hXW hZW hYZW, ?_, ?_⟩
  · rw [(orthBaryCoord_cycle_one hYZW hZWY X).1]; exact h1
  · rw [(orthBaryCoord_cycle_one hYZW hZWY X).2, (orthBaryCoord_cycle_one hZWY hWYZ X).1]; exact h2

private lemma ne_orthocenter_of_cyclicQuad {X Y Z W O : P2} {R : ℝ}
    (hX : dist X O = R) (hY : dist Y O = R) (hZ : dist Z O = R) (hW : dist W O = R)
    (hR : 0 < R) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hXW : X ≠ W)
    (_hYZ : Y ≠ Z) (_hYW : Y ≠ W) (_hZW : Z ≠ W) :
    X ≠ O + (Y - O) + (Z - O) + (W - O) := by
  intro hEq
  set a := eucToComplex (simNormalize O R X); set b := eucToComplex (simNormalize O R Y)
  set c := eucToComplex (simNormalize O R Z); set d := eucToComplex (simNormalize O R W)
  have ha : ‖a‖ = 1 := by rw [norm_eucToComplex, norm_simNormalize_eq_one O hR hX]
  have hb : ‖b‖ = 1 := by rw [norm_eucToComplex, norm_simNormalize_eq_one O hR hY]
  have hc : ‖c‖ = 1 := by rw [norm_eucToComplex, norm_simNormalize_eq_one O hR hZ]
  have hd : ‖d‖ = 1 := by rw [norm_eucToComplex, norm_simNormalize_eq_one O hR hW]
  have ha0 : a ≠ 0 := norm_ne_zero_iff.mp (ha ▸ one_ne_zero)
  have hb0 : b ≠ 0 := norm_ne_zero_iff.mp (hb ▸ one_ne_zero)
  have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (hc ▸ one_ne_zero)
  have hd0 : d ≠ 0 := norm_ne_zero_iff.mp (hd ▸ one_ne_zero)
  have hstar (z : ℂ) (hz : ‖z‖ = 1) (hz0 : z ≠ 0) : star z = z⁻¹ :=
    mul_left_cancel₀ hz0
      ((by simpa [Complex.normSq_eq_norm_sq, hz] using Complex.mul_conj z : z * star z = 1).trans
        (mul_inv_cancel₀ hz0).symm)
  have had : a = b + c + d := by
    have h1 := congrArg (fun p ↦ eucToComplex (simNormalize O R p)) hEq
    rw [show eucToComplex (simNormalize O R X) = a from rfl] at h1
    simp only [b, c, d, simNormalize_def, eucToComplex_smul, eucToComplex_add, eucToComplex_sub]
      at h1 ⊢
    linear_combination h1
  have hbc_eq : b + c = a - d := by linear_combination -had
  have hconj := congrArg star hbc_eq
  simp only [star_add, star_sub, hstar a ha ha0, hstar b hb hb0, hstar c hc hc0, hstar d hd hd0]
    at hconj
  have hprod : (b + c) * (a * d + b * c) = 0 := by
    have hmul : (b * c * (a * d)) * ((b⁻¹ + c⁻¹) - (a⁻¹ - d⁻¹)) = 0 := by
      rw [hconj, sub_self, mul_zero]
    have hring : (b * c * (a * d)) * ((b⁻¹ + c⁻¹) - (a⁻¹ - d⁻¹)) =
        (b + c) * (a * d) + (a - d) * (b * c) := by field_simp [ha0, hb0, hc0, hd0]; ring
    rw [hring, ← hbc_eq] at hmul; linear_combination hmul
  rcases mul_eq_zero.mp hprod with hbc0 | hadbc0
  · apply hXW (simNormalize_injective O hR.ne' (eucToComplex_injective ?_))
    change a = d; linear_combination hbc0 - hbc_eq
  · have hfac : (d + b) * (d + c) = 0 := by linear_combination hadbc0 - d * had
    rcases mul_eq_zero.mp hfac with hdb | hdc
    · apply hXZ (simNormalize_injective O hR.ne' (eucToComplex_injective ?_))
      change a = c; linear_combination had + hdb
    · apply hXY (simNormalize_injective O hR.ne' (eucToComplex_injective ?_))
      change a = b; linear_combination had + hdc

private lemma proportional_of_two_linear_constraints_fst
    {U₀ U₁ U₂ α₁ β₁ γ₁ α₂ β₂ γ₂ : ℝ} (h0 : U₀ ≠ 0)
    (h₂ : α₂ ≠ 0 ∨ β₂ ≠ 0 ∨ γ₂ ≠ 0)
    (p₁ : U₀ * β₁ = U₁ * α₁ ∧ U₂ * α₁ = U₀ * γ₁)
    (p₂ : U₀ * β₂ = U₁ * α₂ ∧ U₂ * α₂ = U₀ * γ₂) :
    ∃ c : ℝ, α₁ = c * α₂ ∧ β₁ = c * β₂ ∧ γ₁ = c * γ₂ := by
  have hα₂ : α₂ ≠ 0 := fun ha ↦ h₂.elim (· ha) (fun h' ↦ h'.elim
    (fun hb ↦ hb (mul_left_cancel₀ h0 (by rw [p₂.1, ha, mul_zero, mul_zero])))
    (fun hc ↦ hc (mul_left_cancel₀ h0 (by rw [← p₂.2, ha, mul_zero, mul_zero]))))
  refine ⟨α₁ / α₂, by field_simp [hα₂], ?_, ?_⟩
  · apply mul_left_cancel₀ h0
    rw [p₁.1, show U₀ * (α₁ / α₂ * β₂) = (α₁ / α₂) * (U₀ * β₂) by ring, p₂.1]; field_simp [hα₂]
  · apply mul_left_cancel₀ h0
    rw [← p₁.2, show U₀ * (α₁ / α₂ * γ₂) = (α₁ / α₂) * (U₀ * γ₂) by ring, ← p₂.2]
    field_simp [hα₂]

private lemma proportional_of_two_linear_constraints
    {U₀ U₁ U₂ α₁ β₁ γ₁ α₂ β₂ γ₂ : ℝ}
    (hU : U₀ ≠ 0 ∨ U₁ ≠ 0 ∨ U₂ ≠ 0)
    (h₂ : α₂ ≠ 0 ∨ β₂ ≠ 0 ∨ γ₂ ≠ 0)
    (p₁ : U₀ * β₁ = U₁ * α₁ ∧ U₁ * γ₁ = U₂ * β₁ ∧ U₂ * α₁ = U₀ * γ₁)
    (p₂ : U₀ * β₂ = U₁ * α₂ ∧ U₁ * γ₂ = U₂ * β₂ ∧ U₂ * α₂ = U₀ * γ₂) :
    ∃ c : ℝ, α₁ = c * α₂ ∧ β₁ = c * β₂ ∧ γ₁ = c * γ₂ := by
  rcases hU with h0 | h1 | h2
  · exact proportional_of_two_linear_constraints_fst h0 h₂ ⟨p₁.1, p₁.2.2⟩ ⟨p₂.1, p₂.2.2⟩
  · obtain ⟨c, hc1, hc2, hc0⟩ := proportional_of_two_linear_constraints_fst h1
      (h₂.elim (fun h ↦ Or.inr (Or.inr h)) (fun h' ↦ h'.elim Or.inl (fun h ↦ Or.inr (Or.inl h))))
      ⟨p₁.2.1, p₁.1⟩ ⟨p₂.2.1, p₂.1⟩
    exact ⟨c, hc0, hc1, hc2⟩
  · obtain ⟨c, hc2, hc0, hc1⟩ := proportional_of_two_linear_constraints_fst h2
      (h₂.elim (fun h ↦ Or.inr (Or.inl h)) (fun h' ↦ h'.elim (fun h ↦ Or.inr (Or.inr h)) Or.inl))
      ⟨p₁.2.2, p₁.2.1⟩ ⟨p₂.2.2, p₂.2.1⟩
    exact ⟨c, hc0, hc1, hc2⟩

private lemma pullback_circumconic_of_four_points {A B C D : P2}
    (hBCD : AffineIndependent ℝ ![B, C, D]) {M : M3}
    (hMsym : M.IsSymm) (hMA : IsAffineOnConic M A) (hMB : IsAffineOnConic M B)
    (hMC : IsAffineOnConic M C) (hMD : IsAffineOnConic M D) :
    let N := (baryToProjMatrix B C D)ᵀ * M * baryToProjMatrix B C D
    N = circumconicMatrix (N 1 2) (N 0 2) (N 0 1) ∧
      N 1 2 * orthBaryCoord hBCD 1 A * orthBaryCoord hBCD 2 A +
      N 0 2 * orthBaryCoord hBCD 2 A * orthBaryCoord hBCD 0 A +
      N 0 1 * orthBaryCoord hBCD 0 A * orthBaryCoord hBCD 1 A = 0 := by
  intro N
  have hNsym : N.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hMsym.eq, ← Matrix.mul_assoc]
  have hs : ∀ i j, N j i = N i j := fun i j ↦ congrFun (congrFun hNsym i) j
  have hB_vec : (baryToProjMatrix B C D).mulVec ![1, 0, 0] = affineToProj B := by
    ext i; fin_cases i <;> simp [baryToProjMatrix_def, mulVec, dotProduct, Fin.sum_univ_three]
  have hC_vec : (baryToProjMatrix B C D).mulVec ![0, 1, 0] = affineToProj C := by
    ext i; fin_cases i <;> simp [baryToProjMatrix_def, mulVec, dotProduct, Fin.sum_univ_three]
  have hD_vec : (baryToProjMatrix B C D).mulVec ![0, 0, 1] = affineToProj D := by
    ext i; fin_cases i <;> simp [baryToProjMatrix_def, mulVec, dotProduct, Fin.sum_univ_three]
  have h00 : N 0 0 = 0 := by
    simpa [isOnConic_iff, mulVec, dotProduct, Fin.sum_univ_three] using
      (show IsOnConic N ![1, 0, 0] by
        rw [← isOnConic_mulVec, hB_vec]; exact isAffineOnConic_iff.mp hMB)
  have h11 : N 1 1 = 0 := by
    simpa [isOnConic_iff, mulVec, dotProduct, Fin.sum_univ_three] using
      (show IsOnConic N ![0, 1, 0] by
        rw [← isOnConic_mulVec, hC_vec]; exact isAffineOnConic_iff.mp hMC)
  have h22 : N 2 2 = 0 := by
    simpa [isOnConic_iff, mulVec, dotProduct, Fin.sum_univ_three] using
      (show IsOnConic N ![0, 0, 1] by
        rw [← isOnConic_mulVec, hD_vec]; exact isAffineOnConic_iff.mp hMD)
  refine ⟨?_, ?_⟩
  · rw [circumconicMatrix_def]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [h00, h11, h22, hs 0 1, hs 0 2, hs 1 2]
  · have hNA : IsOnConic N ![orthBaryCoord hBCD 0 A, orthBaryCoord hBCD 1 A,
        orthBaryCoord hBCD 2 A] := by
      rw [← isOnConic_mulVec, baryToProjMatrix_mulVec_orthBaryCoord hBCD A]
      exact isAffineOnConic_iff.mp hMA
    rw [isOnConic_iff] at hNA
    simp only [mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val] at hNA
    rw [h00, h11, h22, hs 0 1, hs 0 2, hs 1 2] at hNA; linear_combination (1 / 2 : ℝ) * hNA

/-- **Commutative-diagram equality (`\begin{tikzcd}`)**: the projective pencil maps `φ_A` on
`OH_A` and `φ_D` on `OH_D` agree up to a uniform nonzero scalar across the entire projective Euler
line (`(s, t)`). -/
theorem phiA_pencil_eq_smul_phiD_pencil {A B C D O : P2} {R : ℝ}
    (h : IsCyclicQuad A B C D O R) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ s t : ℝ, phiAPencil h s t = c • phiDPencil h s t := by
  obtain ⟨hR, hA, hB, hC, hD, hAB, hAC, hAD, hBC, hBD, hCD⟩ := (isCyclicQuad_iff).mp h
  have hAcoords := orthBaryCoord_cyclicQuad_ne_zero hA hB hC hD hR hAB hAC hAD hBC hBD hCD
  have hDcoords :=
    orthBaryCoord_cyclicQuad_ne_zero hD hA hB hC hR hAD.symm hBD.symm hCD.symm hAB hAC hBC
  have hAHA : A ≠ Affine.Triangle.orthocenter ⟨![B, C, D], h.affineIndependent_BCD⟩ := by
    rw [orthocenter_of_dist_eq hB hC hD h.affineIndependent_BCD]
    exact ne_orthocenter_of_cyclicQuad hA hB hC hD hR hAB hAC hAD hBC hBD hCD
  have hDHD : D ≠ Affine.Triangle.orthocenter ⟨![A, B, C], h.affineIndependent_ABC⟩ := by
    rw [orthocenter_of_dist_eq hA hB hC h.affineIndependent_ABC]
    exact ne_orthocenter_of_cyclicQuad hD hA hB hC hR hAD.symm hBD.symm hCD.symm hAB hAC hBC
  obtain ⟨kA, hkA⟩ : ∃ kA : ℝ, phiAPencil h 0 1 = kA • circleMatrix O R :=
    triPencil_at_inf h.affineIndependent_BCD hA hB hC hD
  obtain ⟨kD, hkD⟩ : ∃ kD : ℝ, phiDPencil h 0 1 = kD • circleMatrix O R :=
    triPencil_at_inf h.affineIndependent_ABC hD hA hB hC
  obtain ⟨h11_A_ne, hO_on_11A⟩ :=
    triPencil_one_one_props h.affineIndependent_BCD hA hB hC hD hAcoords.1 hAcoords.2.1 hAcoords.2.2
  obtain ⟨h11_D_ne, hO_on_11D⟩ :=
    triPencil_one_one_props h.affineIndependent_ABC hD hA hB hC hDcoords.1 hDcoords.2.1 hDcoords.2.2
  have h10_A_rh :=
    triPencil_one_zero_rh h.affineIndependent_BCD hAcoords.1 hAcoords.2.1 hAcoords.2.2 hAHA
  have h10_D_rh :=
    triPencil_one_zero_rh h.affineIndependent_ABC hDcoords.1 hDcoords.2.1 hDcoords.2.2 hDHD
  have h10_D_ne : phiDPencil h 1 0 ≠ 0 := h10_D_rh.ne_zero
  have hinvBCD : baryToProjMatrix B C D * projToBaryMatrix B C D = 1 := by
    rw [projToBaryMatrix_def]
    exact Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr (baryToProjMatrix_det_ne_zero h.affineIndependent_BCD))
  have hpull_rec : ∀ M : M3, baryConicToCartesianMatrix B C D
      ((baryToProjMatrix B C D)ᵀ * M * baryToProjMatrix B C D) = M := fun M ↦ by
    rw [baryConicToCartesianMatrix_def]; simp only [Matrix.mul_assoc]
    rw [hinvBCD, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.transpose_mul, hinvBCD,
      Matrix.transpose_one, Matrix.one_mul]
  set xA := orthBaryCoord h.affineIndependent_BCD 0 A
  set yA := orthBaryCoord h.affineIndependent_BCD 1 A
  set zA := orthBaryCoord h.affineIndependent_BCD 2 A
  have hpull_prop : ∀ M₁ M₂ : M3, M₂ ≠ 0 →
      (let N₁ := (baryToProjMatrix B C D)ᵀ * M₁ * baryToProjMatrix B C D
       let N₂ := (baryToProjMatrix B C D)ᵀ * M₂ * baryToProjMatrix B C D
       N₁ = circumconicMatrix (N₁ 1 2) (N₁ 0 2) (N₁ 0 1) ∧
         N₂ = circumconicMatrix (N₂ 1 2) (N₂ 0 2) (N₂ 0 1) ∧
         (∃ c : ℝ, N₁ 1 2 = c * N₂ 1 2 ∧ N₁ 0 2 = c * N₂ 0 2 ∧ N₁ 0 1 = c * N₂ 0 1)) →
      ∃ c : ℝ, M₁ = c • M₂ := by
    intro M₁ M₂ _ ⟨f₁, f₂, c, hc12, hc02, hc01⟩; refine ⟨c, ?_⟩
    rw [← hpull_rec M₁, ← hpull_rec M₂, f₁, f₂, hc12, hc02, hc01]
    have hsm : ∀ a b c0 : ℝ, circumconicMatrix (c * a) (c * b) (c * c0) =
        c • circumconicMatrix a b c0 := fun a b c0 ↦ by
      rw [circumconicMatrix_def, circumconicMatrix_def]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hsm, baryConicToCartesianMatrix_def, Matrix.mul_smul, Matrix.smul_mul,
      ← baryConicToCartesianMatrix_def]
  have hN_nz : ∀ M : M3, M ≠ 0 → let N := (baryToProjMatrix B C D)ᵀ * M * baryToProjMatrix B C D
      N = circumconicMatrix (N 1 2) (N 0 2) (N 0 1) → N 1 2 ≠ 0 ∨ N 0 2 ≠ 0 ∨ N 0 1 ≠ 0 := by
    intro M hM N hNeq; by_contra hall; push Not at hall; apply hM; rw [← hpull_rec M]
    have hN0 : N = 0 := by
      rw [hNeq, hall.1, hall.2.1, hall.2.2, circumconicMatrix_def]
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    change baryConicToCartesianMatrix B C D N = 0
    rw [hN0, baryConicToCartesianMatrix_def, Matrix.mul_zero, Matrix.zero_mul]
  have huniq : ∀ (s t P₀ P₁ P₂ : ℝ),
      triPencil h.affineIndependent_BCD A s t ≠ 0 → triPencil h.affineIndependent_ABC D s t ≠ 0 →
      (∀ M : M3, M = triPencil h.affineIndependent_BCD A s t ∨
          M = triPencil h.affineIndependent_ABC D s t →
        let N := (baryToProjMatrix B C D)ᵀ * M * baryToProjMatrix B C D
        N = circumconicMatrix (N 1 2) (N 0 2) (N 0 1) → N 1 2 * P₀ + N 0 2 * P₁ + N 0 1 * P₂ = 0) →
      (xA * (yA * P₁ - zA * P₂) ≠ 0 ∨ yA * (zA * P₂ - xA * P₀) ≠ 0 ∨
        zA * (xA * P₀ - yA * P₁) ≠ 0) →
      ∃ c : ℝ, c ≠ 0 ∧ phiAPencil h s t = c • phiDPencil h s t := by
    intro s t P₀ P₁ P₂ hMA_ne hMD_ne hP_eq hV
    have h4A := triPencil_four_points h.affineIndependent_BCD A s t
    have h4D := triPencil_four_points h.affineIndependent_ABC D s t
    have fA := pullback_circumconic_of_four_points h.affineIndependent_BCD
      h4A.1 h4A.2.1 h4A.2.2.1 h4A.2.2.2.1 h4A.2.2.2.2
    have fD := pullback_circumconic_of_four_points h.affineIndependent_BCD
      h4D.1 h4D.2.2.1 h4D.2.2.2.1 h4D.2.2.2.2 h4D.2.1
    set V₀ := xA * (yA * P₁ - zA * P₂); set V₁ := yA * (zA * P₂ - xA * P₀)
    set V₂ := zA * (xA * P₀ - yA * P₁)
    have hlin2 (α β γ : ℝ) (h1 : α * yA * zA + β * zA * xA + γ * xA * yA = 0)
        (h2 : α * P₀ + β * P₁ + γ * P₂ = 0) :
        V₀ * β = V₁ * α ∧ V₁ * γ = V₂ * β ∧ V₂ * α = V₀ * γ :=
      ⟨by linear_combination xA * yA * h2 - P₂ * h1,
       by linear_combination yA * zA * h2 - P₀ * h1,
       by linear_combination zA * xA * h2 - P₁ * h1⟩
    obtain ⟨c, hc⟩ : ∃ c : ℝ, phiAPencil h s t = c • phiDPencil h s t :=
      hpull_prop _ _ hMD_ne ⟨fA.1, fD.1,
        proportional_of_two_linear_constraints hV (hN_nz _ hMD_ne fD.1)
          (hlin2 _ _ _ fA.2 (hP_eq _ (Or.inl rfl) fA.1))
          (hlin2 _ _ _ fD.2 (hP_eq _ (Or.inr rfl) fD.1))⟩
    refine ⟨c, fun hc0 ↦ hMA_ne ?_, hc⟩; rw [phiAPencil] at hc; rw [hc, hc0, zero_smul]
  obtain ⟨c₁, hc₁_ne, hc₁⟩ : ∃ c₁ : ℝ, c₁ ≠ 0 ∧ phiAPencil h 1 1 = c₁ • phiDPencil h 1 1 := by
    set xO := orthBaryCoord h.affineIndependent_BCD 0 O
    set yO := orthBaryCoord h.affineIndependent_BCD 1 O
    set zO := orthBaryCoord h.affineIndependent_BCD 2 O
    refine huniq 1 1 (yO * zO) (zO * xO) (xO * yO) h11_A_ne h11_D_ne ?_ ?_
    · intro M hM N hNeq
      have hMO : IsAffineOnConic M O := hM.elim (· ▸ hO_on_11A) (· ▸ hO_on_11D)
      have hN_on : IsOnConic N ![xO, yO, zO] := by
        rw [← isOnConic_mulVec, baryToProjMatrix_mulVec_orthBaryCoord h.affineIndependent_BCD O]
        exact isAffineOnConic_iff.mp hMO
      rw [hNeq, isOnConic_circumconicMatrix_iff] at hN_on
      simp only [Matrix.cons_val] at hN_on; linear_combination hN_on
    · by_contra hall; push Not at hall
      have hsumO : xO + yO + zO = 1 := by
        simpa [Fin.sum_univ_three, add_assoc] using sum_orthBaryCoord h.affineIndependent_BCD O
      have hsumA : xA + yA + zA = 1 := by
        simpa [Fin.sum_univ_three, add_assoc] using sum_orthBaryCoord h.affineIndependent_BCD A
      have hO : O = baryPoint B C D xO yO zO :=
        (baryPoint_orthBaryCoord_eq_self h.affineIndependent_BCD O).symm
      have hvx : ¬(yO = 0 ∧ zO = 0) := fun ⟨hy0, hz0⟩ ↦ hR.ne' (by
        rw [show xO = 1 by linarith, hy0, hz0, baryPoint_one_zero_zero] at hO
        rw [← hB, hO, dist_self])
      have hvy : ¬(xO = 0 ∧ zO = 0) := fun ⟨hx0, hz0⟩ ↦ hR.ne' (by
        rw [hx0, show yO = 1 by linarith, hz0, baryPoint_zero_one_zero] at hO
        rw [← hC, hO, dist_self])
      have hvz : ¬(xO = 0 ∧ yO = 0) := fun ⟨hx0, hy0⟩ ↦ hR.ne' (by
        rw [hx0, hy0, show zO = 1 by linarith, baryPoint_zero_zero_one] at hO
        rw [← hD, hO, dist_self])
      have h1 := sub_eq_zero.mp ((mul_eq_zero.mp hall.1).resolve_left hAcoords.1)
      have h2 := sub_eq_zero.mp ((mul_eq_zero.mp hall.2.1).resolve_left hAcoords.2.1)
      have h3 := sub_eq_zero.mp ((mul_eq_zero.mp hall.2.2).resolve_left hAcoords.2.2)
      have hxO : xO ≠ 0 := fun hx0 ↦ by
        rw [hx0, zero_mul, mul_zero] at h2
        rcases mul_eq_zero.mp h2.symm with hxA | hyz
        · exact hAcoords.1 hxA
        · exact (mul_eq_zero.mp hyz).elim (fun hy0 ↦ hvz ⟨hx0, hy0⟩) (fun hz0 ↦ hvy ⟨hx0, hz0⟩)
      have hyO : yO ≠ 0 := fun hy0 ↦ by
        rw [hy0, zero_mul, mul_zero] at h3
        rcases mul_eq_zero.mp h3.symm with hyA | hzx
        · exact hAcoords.2.1 hyA
        · exact (mul_eq_zero.mp hzx).elim (fun hz0 ↦ hvx ⟨hy0, hz0⟩) hxO
      have hzO : zO ≠ 0 := fun hz0 ↦ by
        rw [hz0, zero_mul, mul_zero] at h1
        rcases mul_eq_zero.mp h1.symm with hzA | hxy
        · exact hAcoords.2.2 hzA
        · exact (mul_eq_zero.mp hxy).elim hxO hyO
      have hzy : yA * zO = zA * yO := mul_left_cancel₀ hxO (by linear_combination h1)
      have hzx : zA * xO = xA * zO := mul_left_cancel₀ hyO (by linear_combination h2)
      have hyx : xA * yO = yA * xO := mul_left_cancel₀ hzO (by linear_combination h3)
      apply hR.ne'
      have hx_eq : xO = xA := by
        linear_combination xA * (hsumO - hsumA) - hyx + hzx - (xO - xA) * hsumA
      have hy_eq : yO = yA :=
        mul_left_cancel₀ (hAcoords.1 : xA ≠ 0) (by linear_combination yA * hx_eq + hyx)
      have hz_eq : zO = zA := by linarith
      have hOA : O = A := by
        rw [hO, (baryPoint_orthBaryCoord_eq_self h.affineIndependent_BCD A).symm]
        change baryPoint B C D xO yO zO = baryPoint B C D xA yA zA; rw [hx_eq, hy_eq, hz_eq]
      rw [← hA, ← hOA, dist_self]
  obtain ⟨c₀, hc₀_ne, hc₀⟩ : ∃ c₀ : ℝ, c₀ ≠ 0 ∧ phiAPencil h 1 0 = c₀ • phiDPencil h 1 0 := by
    set SA := halfConwaySA (dist C D) (dist D B) (dist B C)
    set SB := halfConwaySB (dist C D) (dist D B) (dist B C)
    set SC := halfConwaySC (dist C D) (dist D B) (dist B C)
    refine huniq 1 0 SA SB SC h10_A_rh.ne_zero h10_D_ne ?_ ?_
    · intro M hM N hNeq
      have hMrh : IsRectangularHyperbolaMatrix M := hM.elim (· ▸ h10_A_rh) (· ▸ h10_D_rh)
      have htr := trace_baryConicToCartesianMatrix_circumconic h.affineIndependent_BCD
        (N 1 2) (N 0 2) (N 0 1)
      dsimp only at htr; rw [← hNeq, hpull_rec M,
        ((isRectangularHyperbolaMatrix_iff).mp hMrh).2.1, mul_zero] at htr; linarith
    · by_contra hall; push Not at hall
      have h1 := sub_eq_zero.mp ((mul_eq_zero.mp hall.1).resolve_left hAcoords.1)
      have h2 := sub_eq_zero.mp ((mul_eq_zero.mp hall.2.1).resolve_left hAcoords.2.1)
      apply hAHA
      have hS2 := (doubleAreaSq_dist_pos h.affineIndependent_BCD).ne'
      have hsumH := (doubleAreaSq_eq_sum_mul_halfConway (dist C D) (dist D B) (dist B C)).symm
      have hsumA : xA + yA + zA = 1 := by
        simpa [Fin.sum_univ_three, add_assoc] using sum_orthBaryCoord h.affineIndependent_BCD A
      have hcross : (SB * SC + SC * SA + SA * SB) * xA = SB * SC := by
        linear_combination (SB * SC) * hsumA - SC * h1 - (SC + SB) * h2
      have hy_eq : (SB * SC + SC * SA + SA * SB) * yA = SC * SA := by
        linear_combination (SC * SA) * hsumA + SC * h2 + (SC + SA) * h1
      have hz_eq : (SB * SC + SC * SA + SA * SB) * zA = SA * SB := by
        linear_combination (SA * SB) * hsumA + SB * h2 - SA * h1
      have hA_bary : A = baryPoint B C D xA yA zA :=
        (baryPoint_orthBaryCoord_eq_self h.affineIndependent_BCD A).symm
      have hH_bary : Affine.Triangle.orthocenter ⟨![B, C, D], h.affineIndependent_BCD⟩ =
          baryPoint B C D xA yA zA := by
        rw [← baryOrthocenter_eq_orthocenter ⟨![B, C, D], h.affineIndependent_BCD⟩,
          baryOrthocenter_def]; simp only [Matrix.cons_val]
        rw [← halfConwaySA_dist B C D, ← halfConwaySB_dist B C D,
          ← halfConwaySC_dist B C D, ← baryPoint_smul B C D (hsumH ▸ hS2) xA yA zA,
          hcross, hy_eq, hz_eq]
      exact hA_bary.trans hH_bary.symm
  have htr_circ : (circleMatrix O R) 0 0 + (circleMatrix O R) 1 1 ≠ 0 := by
    simp [circleMatrix, complexConicMatrix_def]
  have hlinA : ∀ s t : ℝ, phiAPencil h s t = s • phiAPencil h 1 0 + t • phiAPencil h 0 1 :=
    fun s t ↦ triPencil_linear h.affineIndependent_BCD A s t
  have hlinD : ∀ s t : ℝ, phiDPencil h s t = s • phiDPencil h 1 0 + t • phiDPencil h 0 1 :=
    fun s t ↦ triPencil_linear h.affineIndependent_ABC D s t
  have hinfA : phiAPencil h 0 1 = phiAPencil h 1 1 - phiAPencil h 1 0 := by
    rw [hlinA 1 1, hlinA 1 0]; module
  have hinfD : phiDPencil h 0 1 = phiDPencil h 1 1 - phiDPencil h 1 0 := by
    rw [hlinD 1 1, hlinD 1 0]; module
  have h10_D_tr := ((isRectangularHyperbolaMatrix_iff).mp h10_D_rh).2.1
  have hc0_eq_c1 : c₀ = c₁ := by
    by_cases hkD0 : kD = 0
    · have hD_eq : phiDPencil h 1 1 = phiDPencil h 1 0 :=
        sub_eq_zero.mp (by rw [← hinfD, hkD, hkD0, zero_smul])
      have hdiff : kA • circleMatrix O R = (c₁ - c₀) • phiDPencil h 1 0 := by
        rw [← hkA, hinfA, hc₁, hc₀, hD_eq, sub_smul]
      have htr : kA * ((circleMatrix O R) 0 0 + (circleMatrix O R) 1 1) =
          (c₁ - c₀) * ((phiDPencil h 1 0) 0 0 + (phiDPencil h 1 0) 1 1) := by
        simpa only [Matrix.smul_apply, smul_eq_mul, ← mul_add] using
          congrArg (fun M : M3 ↦ M 0 0 + M 1 1) hdiff
      dsimp only [phiDPencil] at htr; rw [h10_D_tr, mul_zero] at htr
      have hkA0 : kA = 0 := (mul_eq_zero.mp htr).resolve_right htr_circ
      rw [hkA0, zero_smul, eq_comm, smul_eq_zero] at hdiff
      exact (sub_eq_zero.mp (hdiff.resolve_right h10_D_ne)).symm
    · set μ := kA / kD
      have hinf_rel : phiAPencil h 0 1 = μ • phiDPencil h 0 1 := by
        rw [hkA, hkD, smul_smul]; congr 1; exact (div_mul_cancel₀ kA hkD0).symm
      have hcomb : (c₁ - μ) • phiDPencil h 1 1 = (c₀ - μ) • phiDPencil h 1 0 := by
        calc (c₁ - μ) • phiDPencil h 1 1
            = (phiAPencil h 1 1 - phiAPencil h 1 0) + c₀ • phiDPencil h 1 0 -
                μ • phiDPencil h 1 1 := by rw [hc₁, hc₀, sub_smul]; module
          _ = μ • (phiDPencil h 1 1 - phiDPencil h 1 0) + c₀ • phiDPencil h 1 0 -
                μ • phiDPencil h 1 1 := by rw [← hinfA, hinf_rel, hinfD]
          _ = (c₀ - μ) • phiDPencil h 1 0 := by rw [smul_sub, sub_smul]; module
      have hc0μ : c₀ - μ = 0 := by
        by_contra hc0μ_ne
        have h10_eq : phiDPencil h 1 0 = ((c₁ - μ) / (c₀ - μ)) • phiDPencil h 1 1 := by
          rw [div_eq_inv_mul, mul_smul, hcomb, smul_smul, inv_mul_cancel₀ hc0μ_ne, one_smul]
        have hcirc_eq : kD • circleMatrix O R =
            (1 - (c₁ - μ) / (c₀ - μ)) • phiDPencil h 1 1 := by
          rw [← hkD, hinfD, h10_eq, sub_smul, one_smul]
        have hO_circ : IsAffineOnConic (kD • circleMatrix O R) O := by
          rw [hcirc_eq, isAffineOnConic_iff]
          exact isOnConic_smul_matrix _ (isAffineOnConic_iff.mp hO_on_11D)
        rw [isAffineOnConic_iff, isOnConic_smul_matrix_iff hkD0, isOnConic_iff,
          circleMatrix_quad_eval, sub_self, norm_zero, zero_pow (by decide), zero_sub,
          neg_eq_zero, sq_eq_zero_iff] at hO_circ
        exact hR.ne' hO_circ
      have hc1μ : c₁ - μ = 0 := by
        rw [hc0μ, zero_smul, smul_eq_zero] at hcomb; exact hcomb.resolve_right h11_D_ne
      linarith
  refine ⟨c₀, hc₀_ne, fun s t ↦ ?_⟩
  rw [hlinA s t, hlinD s t, smul_add, smul_smul, smul_smul, hinfA, hinfD, hc₁, hc₀, hc0_eq_c1]
  module

/-- For every cyclic quadrilateral and Euler-line parameter `lam : ℝ`, the conic matrix
`phiAPencil h 1 lam` is nonzero. -/
theorem phiA_pencil_ne_zero {A B C D O : P2} {R : ℝ}
    (h : IsCyclicQuad A B C D O R) (lam : ℝ) :
    phiAPencil h 1 lam ≠ 0 := by
  obtain ⟨hR, hA, hB, hC, hD, hAB, hAC, hAD, hBC, hBD, hCD⟩ := (isCyclicQuad_iff).mp h
  have hAcoords := orthBaryCoord_cyclicQuad_ne_zero hA hB hC hD hR hAB hAC hAD hBC hBD hCD
  have hAHA : A ≠ Affine.Triangle.orthocenter ⟨![B, C, D], h.affineIndependent_BCD⟩ := by
    rw [orthocenter_of_dist_eq hB hC hD h.affineIndependent_BCD]
    exact ne_orthocenter_of_cyclicQuad hA hB hC hD hR hAB hAC hAD hBC hBD hCD
  have hlinA : ∀ s t : ℝ, phiAPencil h s t = s • phiAPencil h 1 0 + t • phiAPencil h 0 1 :=
    fun s t ↦ triPencil_linear h.affineIndependent_BCD A s t
  intro h0
  have h10_rh :=
    triPencil_one_zero_rh h.affineIndependent_BCD hAcoords.1 hAcoords.2.1 hAcoords.2.2 hAHA
  obtain ⟨_, h10_tr, _⟩ := (isRectangularHyperbolaMatrix_iff).mp h10_rh
  have htr_lam : (phiAPencil h 1 lam) 0 0 + (phiAPencil h 1 lam) 1 1 = 0 := by rw [h0]; simp
  rw [hlinA 1 lam, one_smul] at htr_lam
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at htr_lam
  dsimp only [phiAPencil] at htr_lam
  have hlam01 : lam * ((phiAPencil h 0 1) 0 0 + (phiAPencil h 0 1) 1 1) = 0 := by
    dsimp only [phiAPencil]; linear_combination htr_lam - h10_tr
  have heq0 : phiAPencil h 1 0 + lam • phiAPencil h 0 1 = 0 := by
    rw [← one_smul ℝ (phiAPencil h 1 0), ← hlinA 1 lam, h0]
  rcases mul_eq_zero.mp hlam01 with hlam0 | htr01
  · rw [hlam0, zero_smul, add_zero] at heq0; exact h10_rh.ne_zero heq0
  · obtain ⟨k, hk⟩ := triPencil_at_inf h.affineIndependent_BCD hA hB hC hD
    dsimp only [phiAPencil] at htr01 heq0; rw [hk] at htr01 heq0
    simp only [Matrix.smul_apply, smul_eq_mul, ← mul_add, mul_eq_zero] at htr01
    have hk0 : k = 0 := htr01.resolve_right (by simp [circleMatrix, complexConicMatrix_def])
    rw [hk0, zero_smul, smul_zero, add_zero] at heq0; exact h10_rh.ne_zero heq0

/-- **Section 2.3 Commutative-Diagram Proof of Theorem 2.5**: for every
cyclic quadrilateral `IsCyclicQuad A B C D O R` and every Euler-line parameter `lam : ℝ` such that
`P_A = O + lam • (H_A - O)` and `P_D = O + lam • (H_D - O)` do not lie on the circumcircle `(O, R)`,
there exists a nonzero symmetric conic matrix `M` passing through all six points `A, B, C, D`,
`Q_A = isogonalConjugate h.affineIndependent_BCD P_A`, and
`Q_D = isogonalConjugate h.affineIndependent_ABC P_D`. -/
theorem exists_conic_six_points_pencil {A B C D O : P2} {R : ℝ}
    (h : IsCyclicQuad A B C D O R) (lam : ℝ)
    (hPA : dist (eulerLinePoint O h.subTriangleA.orthocenter lam) O ≠ R)
    (hPD : dist (eulerLinePoint O h.subTriangleD.orthocenter lam) O ≠ R) :
    ∃ M : M3, M.IsSymm ∧ M ≠ 0 ∧
      IsAffineOnConic M A ∧ IsAffineOnConic M B ∧ IsAffineOnConic M C ∧ IsAffineOnConic M D ∧
      IsAffineOnConic M (isogonalConjugate h.affineIndependent_BCD
        (eulerLinePoint O h.subTriangleA.orthocenter lam)) ∧
      IsAffineOnConic M (isogonalConjugate h.affineIndependent_ABC
        (eulerLinePoint O h.subTriangleD.orthocenter lam)) := by
  obtain ⟨c, hc_ne, heq⟩ := phiA_pencil_eq_smul_phiD_pencil h
  obtain ⟨hR, hA, hB, hC, hD, _, _, _, _, _, _⟩ := (isCyclicQuad_iff).mp h
  have h4 := triPencil_four_points h.affineIndependent_BCD A 1 lam
  have hS2A : 2 * doubleAreaSq (dist C D) (dist D B) (dist B C) ≠ 0 :=
    mul_ne_zero (by norm_num) (doubleAreaSq_dist_pos h.affineIndependent_BCD).ne'
  have hS2D : 2 * doubleAreaSq (dist B C) (dist C A) (dist A B) ≠ 0 :=
    mul_ne_zero (by norm_num) (doubleAreaSq_dist_pos h.affineIndependent_ABC).ne'
  have hcA := circumcenter_of_dist_eq hB hC hD h.affineIndependent_BCD
  have hrA := circumradius_of_dist_eq hB hC hD h.affineIndependent_BCD
  have hhA : Affine.Triangle.orthocenter ⟨![B, C, D], h.affineIndependent_BCD⟩ =
      h.subTriangleA.orthocenter :=
    (orthocenter_of_dist_eq hB hC hD h.affineIndependent_BCD).trans h.subTriangleA_centers.2.2.symm
  have hcD := circumcenter_of_dist_eq hA hB hC h.affineIndependent_ABC
  have hrD := circumradius_of_dist_eq hA hB hC h.affineIndependent_ABC
  have hhD : Affine.Triangle.orthocenter ⟨![A, B, C], h.affineIndependent_ABC⟩ =
      h.subTriangleD.orthocenter :=
    (orthocenter_of_dist_eq hA hB hC h.affineIndependent_ABC).trans h.subTriangleD_centers.2.2.symm
  refine ⟨phiAPencil h 1 lam, h4.1, phiA_pencil_ne_zero h lam,
    h4.2.1, h4.2.2.1, h4.2.2.2.1, h4.2.2.2.2, ?_, ?_⟩
  · rw [phiAPencil, triPencil_one_lam, hcA, hhA, isAffineOnConic_iff,
      isOnConic_smul_matrix_iff hS2A, ← isAffineOnConic_iff]
    exact euclideanLemksMap_isAffineOnConic_isogonalConjugate h.affineIndependent_BCD A _
      (by rw [hcA, hrA]; exact hPA)
  · rw [heq 1 lam, isAffineOnConic_iff, isOnConic_smul_matrix_iff hc_ne, phiDPencil,
      triPencil_one_lam, hcD, hhD, isOnConic_smul_matrix_iff hS2D, ← isAffineOnConic_iff]
    exact euclideanLemksMap_isAffineOnConic_isogonalConjugate h.affineIndependent_ABC D _
      (by rw [hcD, hrD]; exact hPD)

end DiagramProof

end Papers.arxiv_2511_13298
