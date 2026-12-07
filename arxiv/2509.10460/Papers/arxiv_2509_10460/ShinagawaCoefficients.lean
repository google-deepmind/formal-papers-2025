module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dylan Wyrzykowski, "Cycling along Euler
   road", arXiv:2509.10460v2, https://arxiv.org/abs/2509.10460, DOI:
   https://doi.org/10.1007/s00022-025-00782-5. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10460.PLambdaPoints
public import PaperLib.Geometry.Euclidean.Barycentric

import PaperLib.Geometry.Euclidean.BarycentricLine

/-!
# Shinagawa Coefficients and Triangle Centers on the Euler Line

This module formalizes Section 3 of Dylan Wyrzykowski, *"Cycling along Euler road"*
(`arXiv:2509.10460v2`) under standard Lean axioms, relating triangle centers in the Encyclopedia of
Triangle Centers (ETC) that possess constant Shinagawa coefficients $(u, v)$ to $P_\lambda$
points via the transformation $\tau(u, v) = \frac{u + v}{3u + v}$.

## Main declarations

- `sideLengthA`, `sideLengthB`, `sideLengthC`: the side lengths $a, b, c$ of a planar triangle.
- `conwaySA`, `conwaySB`, `conwaySC`, `conwaySSq`, `conwayDoubleArea`: the Conway triangle
  symbols $S_A, S_B, S_C, S^2$, and $S = 2 \cdot \mathrm{Area}$ built via
  `EuclideanGeometry.innerFactorA/B/C`.
- `bary_shinagawa_combination`, `conway_inscribed_barycentric_identity`: general and
  unit-circle-inscribed barycentric weight identities via `EuclideanGeometry.baryOrthocenter`.
- `shinagawaCoord`, `HasShinagawaCoeffs`, `HasConstantShinagawaCoeffs`: homogeneous barycentric
  coordinates given by Shinagawa coefficients $(\psi, \delta)$ and the constant case $(u, v)$ via
  `EuclideanGeometry.HasHomogeneousBarycentric`.
- `shinagawa_vector_GX_general`, `shinagawa_vector_GX`: general affine triangle and unit-circle
  forms of $\overrightarrow{GX} = \frac{2v}{3u + v} \overrightarrow{OG}$.
- `shinagawaLambda`, `shinagawaTau`, `shinagawa_eq_pLambdaPoint`,
  `hasConstantShinagawaCoeffs_of_affine_euler`, `hasConstantShinagawaCoeffs_pLambdaPoint`: the
  conversion map $(u, v) \mapsto \frac{u + v}{3u + v}$ (and $\infty$ when $3u + v = 0$) and its
  forward and converse correspondences with Euler-line and $P_\lambda$ points.
- `etcX2_centroid_shinagawa`, `etcX3_circumcenter_shinagawa`, `etcX4_orthocenter_shinagawa`,
  `etcX5_ninePointCenter_shinagawa`, `etcX20_deLongchamps_shinagawa`,
  `etcX30_eulerInfinity_shinagawa`, `etcX140_midpointX3X5_shinagawa`: verification of the
  seven notable ETC centers cited in Section 3 on arbitrary non-degenerate triangles.
- `sampleInscribedTriangle`, `sampleInscribedTriangle_valid`,
  `sampleInscribedTriangle_shinagawa_witness`: non-vacuity and sharpness witness.

## Source correspondence

- Section 3, Definition 3.1 (`Shinagawa Coefficients`, Eq. 3.1): `conwaySA`, `conwaySB`,
  `conwaySC`, `conwaySSq`, `conwayDoubleArea`, `shinagawaCoord`, `HasShinagawaCoeffs`,
  `HasConstantShinagawaCoeffs`.
- Section 3, Lemma 3.2 (Eq. 3.2): `shinagawa_vector_GX_general`, `shinagawa_vector_GX`.
- Section 3, Proposition 3.3 (`Conversion of Shinagawa coefficients`,
  Eq. 3.3–3.6): `shinagawaLambda`, `shinagawaTau`, `shinagawa_eq_pLambdaPoint`,
  `hasConstantShinagawaCoeffs_of_affine_euler`, `hasConstantShinagawaCoeffs_pLambdaPoint`.
- Section 3, cataloged ETC centers $X_2, X_3, X_4, X_5, X_{20}, X_{30}, X_{140}$:
  `etcX2_centroid_shinagawa` through `etcX140_midpointX3X5_shinagawa`.

## Formalization Notes

None in Section 3.
-/

public section

namespace Papers.arxiv_2509_10460

open Finset

/-- Side length $a = \mathrm{dist}(B, C)$ opposite vertex $A = T_0$. -/
noncomputable def sideLengthA (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  dist (T 1) (T 2)

/-- Function-level unfolding of `sideLengthA`. -/
theorem sideLengthA_def :
    sideLengthA = fun T : Fin 3 → EuclideanSpace ℝ (Fin 2) ↦ dist (T 1) (T 2) := by
  rfl

/-- Pointwise evaluation formula for `sideLengthA`. -/
theorem sideLengthA_apply (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    sideLengthA T = dist (T 1) (T 2) := by
  rfl

/-- Side length $b = \mathrm{dist}(C, A)$ opposite vertex $B = T_1$. -/
noncomputable def sideLengthB (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  dist (T 2) (T 0)

/-- Function-level unfolding of `sideLengthB`. -/
theorem sideLengthB_def :
    sideLengthB = fun T : Fin 3 → EuclideanSpace ℝ (Fin 2) ↦ dist (T 2) (T 0) := by
  rfl

/-- Pointwise evaluation formula for `sideLengthB`. -/
theorem sideLengthB_apply (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    sideLengthB T = dist (T 2) (T 0) := by
  rfl

/-- Side length $c = \mathrm{dist}(A, B)$ opposite vertex $C = T_2$. -/
noncomputable def sideLengthC (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  dist (T 0) (T 1)

/-- Function-level unfolding of `sideLengthC`. -/
theorem sideLengthC_def :
    sideLengthC = fun T : Fin 3 → EuclideanSpace ℝ (Fin 2) ↦ dist (T 0) (T 1) := by
  rfl

/-- Pointwise evaluation formula for `sideLengthC`. -/
theorem sideLengthC_apply (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    sideLengthC T = dist (T 0) (T 1) := by
  rfl

/-- Conway triangle symbol $S_A = \langle B - A, C - A \rangle$ at vertex $A = T_0$. -/
noncomputable def conwaySA (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  EuclideanGeometry.innerFactorA (T 0) (T 1) (T 2)

/-- Function-level unfolding of `conwaySA`. -/
theorem conwaySA_def :
    conwaySA = fun T : Fin 3 → EuclideanSpace ℝ (Fin 2) ↦
      EuclideanGeometry.innerFactorA (T 0) (T 1) (T 2) := by
  rfl

/-- Pointwise evaluation formula for `conwaySA`. -/
theorem conwaySA_apply (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    conwaySA T = EuclideanGeometry.innerFactorA (T 0) (T 1) (T 2) := by
  rfl

/-- Conway triangle symbol $S_B = \langle C - B, A - B \rangle$ at vertex $B = T_1$. -/
noncomputable def conwaySB (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  EuclideanGeometry.innerFactorB (T 0) (T 1) (T 2)

/-- Function-level unfolding of `conwaySB`. -/
theorem conwaySB_def :
    conwaySB = fun T : Fin 3 → EuclideanSpace ℝ (Fin 2) ↦
      EuclideanGeometry.innerFactorB (T 0) (T 1) (T 2) := by
  rfl

/-- Pointwise evaluation formula for `conwaySB`. -/
theorem conwaySB_apply (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    conwaySB T = EuclideanGeometry.innerFactorB (T 0) (T 1) (T 2) := by
  rfl

/-- Conway triangle symbol $S_C = \langle A - C, B - C \rangle$ at vertex $C = T_2$. -/
noncomputable def conwaySC (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  EuclideanGeometry.innerFactorC (T 0) (T 1) (T 2)

/-- Function-level unfolding of `conwaySC`. -/
theorem conwaySC_def :
    conwaySC = fun T : Fin 3 → EuclideanSpace ℝ (Fin 2) ↦
      EuclideanGeometry.innerFactorC (T 0) (T 1) (T 2) := by
  rfl

/-- Pointwise evaluation formula for `conwaySC`. -/
theorem conwaySC_apply (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    conwaySC T = EuclideanGeometry.innerFactorC (T 0) (T 1) (T 2) := by
  rfl

/-- Law-of-cosines formula $S_A = \frac{1}{2}(b^2 + c^2 - a^2)$. -/
theorem conwaySA_eq_half_sides (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    conwaySA T = (1 / 2) * (sideLengthB T ^ 2 + sideLengthC T ^ 2 - sideLengthA T ^ 2) := by
  have h := EuclideanGeometry.two_mul_innerFactorA (T 0) (T 1) (T 2)
  rw [← conwaySA_apply, ← sideLengthC_apply, ← sideLengthB_apply, ← sideLengthA_apply] at h
  linarith

/-- Law-of-cosines formula $S_B = \frac{1}{2}(c^2 + a^2 - b^2)$. -/
theorem conwaySB_eq_half_sides (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    conwaySB T = (1 / 2) * (sideLengthC T ^ 2 + sideLengthA T ^ 2 - sideLengthB T ^ 2) := by
  have h := EuclideanGeometry.two_mul_innerFactorB (T 0) (T 1) (T 2)
  rw [← conwaySB_apply, ← sideLengthA_apply, ← sideLengthC_apply, ← sideLengthB_apply] at h
  linarith

/-- Law-of-cosines formula $S_C = \frac{1}{2}(a^2 + b^2 - c^2)$. -/
theorem conwaySC_eq_half_sides (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    conwaySC T = (1 / 2) * (sideLengthA T ^ 2 + sideLengthB T ^ 2 - sideLengthC T ^ 2) := by
  have h := EuclideanGeometry.two_mul_innerFactorC (T 0) (T 1) (T 2)
  rw [← conwaySC_apply, ← sideLengthB_apply, ← sideLengthA_apply, ← sideLengthC_apply] at h
  linarith

/-- Squared double-area symbol $S^2 = S_A S_B + S_B S_C + S_C S_A$. -/
noncomputable def conwaySSq (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  conwaySA T * conwaySB T + conwaySB T * conwaySC T + conwaySC T * conwaySA T

/-- Function-level unfolding of `conwaySSq`. -/
theorem conwaySSq_def :
    conwaySSq = fun T : Fin 3 → EuclideanSpace ℝ (Fin 2) ↦
      conwaySA T * conwaySB T + conwaySB T * conwaySC T + conwaySC T * conwaySA T := by
  rfl

/-- Pointwise evaluation formula for `conwaySSq`. -/
theorem conwaySSq_apply (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    conwaySSq T = conwaySA T * conwaySB T + conwaySB T * conwaySC T + conwaySC T * conwaySA T := by
  rfl

/-- Conway double-area symbol $S = 2 \cdot \mathrm{Area}(\triangle ABC) = \sqrt{S^2}$. -/
noncomputable def conwayDoubleArea (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (conwaySSq T)

/-- Function-level unfolding of `conwayDoubleArea`. -/
theorem conwayDoubleArea_def :
    conwayDoubleArea = fun T : Fin 3 → EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (conwaySSq T) := by
  rfl

/-- Pointwise evaluation formula for `conwayDoubleArea`. -/
theorem conwayDoubleArea_apply (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    conwayDoubleArea T = Real.sqrt (conwaySSq T) := by
  rfl

private lemma dist_sq_coords (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p.ofLp 0 - q.ofLp 0) ^ 2 + (p.ofLp 1 - q.ofLp 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

/-- Coordinate determinant formula $S^2 = ((x_1 - x_0)(y_2 - y_0) - (y_1 - y_0)(x_2 - x_0))^2$. -/
theorem conwaySSq_eq_det_sq (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    conwaySSq T =
      (((T 1).ofLp 0 - (T 0).ofLp 0) * ((T 2).ofLp 1 - (T 0).ofLp 1) -
        ((T 1).ofLp 1 - (T 0).ofLp 1) * ((T 2).ofLp 0 - (T 0).ofLp 0)) ^ 2 := by
  rw [conwaySSq_apply, conwaySA_eq_half_sides, conwaySB_eq_half_sides, conwaySC_eq_half_sides,
    sideLengthA_apply, sideLengthB_apply, sideLengthC_apply,
    dist_sq_coords, dist_sq_coords, dist_sq_coords]
  ring

/-- `conwaySSq T` is always nonnegative. -/
theorem conwaySSq_nonneg (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) : 0 ≤ conwaySSq T := by
  rw [conwaySSq_eq_det_sq]
  exact sq_nonneg _

/-- $S^2$ equals the square of $S = 2 \cdot \mathrm{Area}(\triangle ABC)$. -/
theorem conwayDoubleArea_sq (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    conwayDoubleArea T ^ 2 = conwaySSq T :=
  Real.sq_sqrt (conwaySSq_nonneg T)

/-- Cyclic sum identity $S_B + S_C = a^2$. -/
theorem conwaySB_add_conwaySC (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    conwaySB T + conwaySC T = sideLengthA T ^ 2 := by
  rw [conwaySB_eq_half_sides, conwaySC_eq_half_sides]
  ring

/-- Cyclic sum identity $S_C + S_A = b^2$. -/
theorem conwaySC_add_conwaySA (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    conwaySC T + conwaySA T = sideLengthB T ^ 2 := by
  rw [conwaySC_eq_half_sides, conwaySA_eq_half_sides]
  ring

/-- Cyclic sum identity $S_A + S_B = c^2$. -/
theorem conwaySA_add_conwaySB (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    conwaySA T + conwaySB T = sideLengthC T ^ 2 := by
  rw [conwaySA_eq_half_sides, conwaySB_eq_half_sides]
  ring

/-- For any non-degenerate planar triangle (`AffineIndependent ℝ T`), $S^2 > 0$. -/
theorem conwaySSq_pos_of_affineIndependent {T : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hT : AffineIndependent ℝ T) : 0 < conwaySSq T := by
  have hp : ![T 0, T 1, T 2] = T := by
    ext i
    fin_cases i <;> rfl
  have hpos := EuclideanGeometry.orthocenter_weight_sum_pos (hp ▸ hT)
  rw [conwaySSq_apply, conwaySA_apply, conwaySB_apply, conwaySC_apply]
  linarith

private lemma baryOrthocenter_weights_smul
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    (conwaySB t.points * conwaySC t.points) • t.points 0 +
        (conwaySC t.points * conwaySA t.points) • t.points 1 +
        (conwaySA t.points * conwaySB t.points) • t.points 2 =
      conwaySSq t.points • t.orthocenter := by
  have hS2 : conwaySSq t.points ≠ 0 :=
    (conwaySSq_pos_of_affineIndependent t.independent).ne'
  have hsum : conwaySB t.points * conwaySC t.points +
      conwaySC t.points * conwaySA t.points +
      conwaySA t.points * conwaySB t.points ≠ 0 := by
    rwa [show conwaySB t.points * conwaySC t.points +
        conwaySC t.points * conwaySA t.points +
        conwaySA t.points * conwaySB t.points = conwaySSq t.points by
      rw [conwaySSq_apply]; ring]
  have hH : EuclideanGeometry.baryPoint (t.points 0) (t.points 1) (t.points 2)
      (conwaySB t.points * conwaySC t.points)
      (conwaySC t.points * conwaySA t.points)
      (conwaySA t.points * conwaySB t.points) = t.orthocenter := by
    rw [conwaySA_apply, conwaySB_apply, conwaySC_apply,
      ← EuclideanGeometry.baryOrthocenter_def, EuclideanGeometry.baryOrthocenter_eq_orthocenter t]
  have hsmul := EuclideanGeometry.smul_baryPoint
    (t.points 0) (t.points 1) (t.points 2) hsum
  rw [hH, show conwaySB t.points * conwaySC t.points +
      conwaySC t.points * conwaySA t.points +
      conwaySA t.points * conwaySB t.points = conwaySSq t.points by
    rw [conwaySSq_apply]; ring] at hsmul
  exact hsmul.symm

/-- General triangle Shinagawa vector combination identity: for any non-degenerate triangle $t$ and
constants $u, v \in \mathbb{R}$,
$(u S^2 + v S_B S_C) A + (u S^2 + v S_C S_A) B + (u S^2 + v S_A S_B) C =
S^2 (3 u G + v H)$. -/
theorem bary_shinagawa_combination
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (u v : ℝ) :
    (u * conwaySSq t.points + v * (conwaySB t.points * conwaySC t.points)) • t.points 0 +
        (u * conwaySSq t.points + v * (conwaySC t.points * conwaySA t.points)) • t.points 1 +
        (u * conwaySSq t.points + v * (conwaySA t.points * conwaySB t.points)) • t.points 2 =
      conwaySSq t.points • ((3 * u) • t.centroid + v • t.orthocenter) := by
  have hG : t.points 0 + t.points 1 + t.points 2 = (3 : ℝ) • t.centroid := by
    have hsmul := EuclideanGeometry.smul_baryPoint
      (t.points 0) (t.points 1) (t.points 2) (by norm_num : (1 + 1 + 1 : ℝ) ≠ 0)
    rw [EuclideanGeometry.baryPoint_triangle_one_one_one t] at hsmul
    calc
      t.points 0 + t.points 1 + t.points 2
        = (1 : ℝ) • t.points 0 + (1 : ℝ) • t.points 1 + (1 : ℝ) • t.points 2 := by module
      _ = (1 + 1 + 1 : ℝ) • t.centroid := hsmul.symm
      _ = (3 : ℝ) • t.centroid := by norm_num
  have hH := baryOrthocenter_weights_smul t
  calc
    (u * conwaySSq t.points + v * (conwaySB t.points * conwaySC t.points)) • t.points 0 +
        (u * conwaySSq t.points + v * (conwaySC t.points * conwaySA t.points)) • t.points 1 +
        (u * conwaySSq t.points + v * (conwaySA t.points * conwaySB t.points)) • t.points 2
      = (u * conwaySSq t.points) • (t.points 0 + t.points 1 + t.points 2) +
          v • ((conwaySB t.points * conwaySC t.points) • t.points 0 +
            (conwaySC t.points * conwaySA t.points) • t.points 1 +
            (conwaySA t.points * conwaySB t.points) • t.points 2) := by
        module
    _ = (u * conwaySSq t.points) • ((3 : ℝ) • t.centroid) +
          v • (conwaySSq t.points • t.orthocenter) := by
        rw [hG, hH]
    _ = conwaySSq t.points • ((3 * u) • t.centroid + v • t.orthocenter) := by
        module

/-- Circumcenter-at-origin Conway identity: for any triangle $T$ inscribed in the unit circle
$\mathbb{S}^1(O, 1)$, $S_B S_C A + S_C S_A B + S_A S_B C = S^2 (A + B + C)$. -/
theorem conway_inscribed_barycentric_identity {T : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hS : IsInscribedUnitSphere T) :
    (conwaySB T * conwaySC T) • T 0 + (conwaySC T * conwaySA T) • T 1 +
      (conwaySA T * conwaySB T) • T 2 =
      conwaySSq T • (T 0 + T 1 + T 2) := by
  by_cases h01 : T 0 = T 1
  · have hA : conwaySA T = 0 := by
      rw [conwaySA_apply, EuclideanGeometry.innerFactorA_apply, h01, vsub_self, inner_zero_left]
    have hB : conwaySB T = 0 := by
      rw [conwaySB_apply, EuclideanGeometry.innerFactorB_apply, h01, vsub_self, inner_zero_right]
    simp [conwaySSq_apply, hA, hB]
  by_cases h12 : T 1 = T 2
  · have hB : conwaySB T = 0 := by
      rw [conwaySB_apply, EuclideanGeometry.innerFactorB_apply, h12, vsub_self, inner_zero_left]
    have hC : conwaySC T = 0 := by
      rw [conwaySC_apply, EuclideanGeometry.innerFactorC_apply, h12, vsub_self, inner_zero_right]
    simp [conwaySSq_apply, hB, hC]
  by_cases h20 : T 2 = T 0
  · have hC : conwaySC T = 0 := by
      rw [conwaySC_apply, EuclideanGeometry.innerFactorC_apply, h20, vsub_self, inner_zero_left]
    have hA : conwaySA T = 0 := by
      rw [conwaySA_apply, EuclideanGeometry.innerFactorA_apply, h20, vsub_self, inner_zero_right]
    simp [conwaySSq_apply, hC, hA]
  have hinj : Function.Injective T := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  let t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
    ⟨T, affineIndependent_of_isInscribedUnitSphere hinj hS⟩
  have hH : t.orthocenter = T 0 + T 1 + T 2 := by
    rw [← pLambdaPoint_one_eq_triangle_orthocenter t hS, pLambdaPoint_def, one_smul,
      Fin.sum_univ_three, add_assoc]
  simpa [t, hH] using baryOrthocenter_weights_smul t

/-- Homogeneous barycentric coordinate $f(a, b, c) = \psi(a, b, c) S^2 + \delta(a, b, c) S_B S_C$
determined by Shinagawa coefficient functions $(\psi, \delta)$. -/
noncomputable def shinagawaCoord (ψ δ : ℝ → ℝ → ℝ → ℝ)
    (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ψ (sideLengthA T) (sideLengthB T) (sideLengthC T) * conwaySSq T +
    δ (sideLengthA T) (sideLengthB T) (sideLengthC T) * (conwaySB T * conwaySC T)

/-- Function-level unfolding of `shinagawaCoord`. -/
theorem shinagawaCoord_def :
    shinagawaCoord = fun (ψ δ : ℝ → ℝ → ℝ → ℝ) (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) ↦
      ψ (sideLengthA T) (sideLengthB T) (sideLengthC T) * conwaySSq T +
        δ (sideLengthA T) (sideLengthB T) (sideLengthC T) * (conwaySB T * conwaySC T) := by
  rfl

/-- Pointwise evaluation formula for `shinagawaCoord`. -/
theorem shinagawaCoord_apply (ψ δ : ℝ → ℝ → ℝ → ℝ)
    (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    shinagawaCoord ψ δ T =
      ψ (sideLengthA T) (sideLengthB T) (sideLengthC T) * conwaySSq T +
        δ (sideLengthA T) (sideLengthB T) (sideLengthC T) * (conwaySB T * conwaySC T) := by
  rfl

/-- Constant Shinagawa functions $\psi(a, b, c) = u$, $\delta(a, b, c) = v$ specialize
`shinagawaCoord` to the first barycentric weight $u S^2 + v S_B S_C$. -/
@[simp]
theorem shinagawaCoord_const (u v : ℝ) (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    shinagawaCoord (fun _ _ _ ↦ u) (fun _ _ _ ↦ v) T =
      u * conwaySSq T + v * (conwaySB T * conwaySC T) := by
  rfl

/-- General cyclic Shinagawa coefficient relation: a point $X \in \mathbb{R}^2$ has Shinagawa
coefficients $(\psi, \delta)$ with respect to $\triangle ABC$ when it satisfies
`EuclideanGeometry.HasHomogeneousBarycentric` with cyclic weights
$(\psi(a,b,c) S^2 + \delta(a,b,c) S_B S_C, \psi(b,c,a) S^2 + \delta(b,c,a) S_C S_A,
\psi(c,a,b) S^2 + \delta(c,a,b) S_A S_B)$. -/
def HasShinagawaCoeffs (T : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (X : EuclideanSpace ℝ (Fin 2)) (ψ δ : ℝ → ℝ → ℝ → ℝ) : Prop :=
  EuclideanGeometry.HasHomogeneousBarycentric (T 0) (T 1) (T 2) X
    (ψ (sideLengthA T) (sideLengthB T) (sideLengthC T) * conwaySSq T +
      δ (sideLengthA T) (sideLengthB T) (sideLengthC T) * (conwaySB T * conwaySC T))
    (ψ (sideLengthB T) (sideLengthC T) (sideLengthA T) * conwaySSq T +
      δ (sideLengthB T) (sideLengthC T) (sideLengthA T) * (conwaySC T * conwaySA T))
    (ψ (sideLengthC T) (sideLengthA T) (sideLengthB T) * conwaySSq T +
      δ (sideLengthC T) (sideLengthA T) (sideLengthB T) * (conwaySA T * conwaySB T))

/-- Function-level unfolding of `HasShinagawaCoeffs`. -/
theorem hasShinagawaCoeffs_def :
    HasShinagawaCoeffs = fun (T : Fin 3 → EuclideanSpace ℝ (Fin 2))
        (X : EuclideanSpace ℝ (Fin 2)) (ψ δ : ℝ → ℝ → ℝ → ℝ) ↦
      EuclideanGeometry.HasHomogeneousBarycentric (T 0) (T 1) (T 2) X
        (ψ (sideLengthA T) (sideLengthB T) (sideLengthC T) * conwaySSq T +
          δ (sideLengthA T) (sideLengthB T) (sideLengthC T) * (conwaySB T * conwaySC T))
        (ψ (sideLengthB T) (sideLengthC T) (sideLengthA T) * conwaySSq T +
          δ (sideLengthB T) (sideLengthC T) (sideLengthA T) * (conwaySC T * conwaySA T))
        (ψ (sideLengthC T) (sideLengthA T) (sideLengthB T) * conwaySSq T +
          δ (sideLengthC T) (sideLengthA T) (sideLengthB T) * (conwaySA T * conwaySB T)) := by
  rfl

/-- Equivalence unfolding of `HasShinagawaCoeffs`. -/
theorem hasShinagawaCoeffs_iff (T : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (X : EuclideanSpace ℝ (Fin 2)) (ψ δ : ℝ → ℝ → ℝ → ℝ) :
    HasShinagawaCoeffs T X ψ δ ↔
      EuclideanGeometry.HasHomogeneousBarycentric (T 0) (T 1) (T 2) X
        (ψ (sideLengthA T) (sideLengthB T) (sideLengthC T) * conwaySSq T +
          δ (sideLengthA T) (sideLengthB T) (sideLengthC T) * (conwaySB T * conwaySC T))
        (ψ (sideLengthB T) (sideLengthC T) (sideLengthA T) * conwaySSq T +
          δ (sideLengthB T) (sideLengthC T) (sideLengthA T) * (conwaySC T * conwaySA T))
        (ψ (sideLengthC T) (sideLengthA T) (sideLengthB T) * conwaySSq T +
          δ (sideLengthC T) (sideLengthA T) (sideLengthB T) * (conwaySA T * conwaySB T)) :=
  Iff.rfl

/-- Constant Shinagawa coefficients: a point $X \in \mathbb{R}^2$ has constant Shinagawa
coefficients $(u, v)$ with respect to $\triangle ABC$ when `HasShinagawaCoeffs` holds for the
constant functions $\psi \equiv u$ and $\delta \equiv v$. -/
def HasConstantShinagawaCoeffs (T : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (X : EuclideanSpace ℝ (Fin 2)) (u v : ℝ) : Prop :=
  HasShinagawaCoeffs T X (fun _ _ _ ↦ u) (fun _ _ _ ↦ v)

/-- Function-level unfolding of `HasConstantShinagawaCoeffs`. -/
theorem hasConstantShinagawaCoeffs_def :
    HasConstantShinagawaCoeffs = fun (T : Fin 3 → EuclideanSpace ℝ (Fin 2))
        (X : EuclideanSpace ℝ (Fin 2)) (u v : ℝ) ↦
      HasShinagawaCoeffs T X (fun _ _ _ ↦ u) (fun _ _ _ ↦ v) := by
  rfl

/-- Equivalence unfolding of `HasConstantShinagawaCoeffs` into nonzero total weight
$(3u + v) S^2 \neq 0$ and the homogeneous barycentric vector identity. -/
theorem hasConstantShinagawaCoeffs_iff (T : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (X : EuclideanSpace ℝ (Fin 2)) (u v : ℝ) :
    HasConstantShinagawaCoeffs T X u v ↔
      (3 * u + v) * conwaySSq T ≠ 0 ∧
        ((3 * u + v) * conwaySSq T) • X =
          (u * conwaySSq T + v * (conwaySB T * conwaySC T)) • T 0 +
            (u * conwaySSq T + v * (conwaySC T * conwaySA T)) • T 1 +
            (u * conwaySSq T + v * (conwaySA T * conwaySB T)) • T 2 := by
  rw [HasConstantShinagawaCoeffs, hasShinagawaCoeffs_iff,
    EuclideanGeometry.hasHomogeneousBarycentric_iff]
  have hsum : (u * conwaySSq T + v * (conwaySB T * conwaySC T)) +
      (u * conwaySSq T + v * (conwaySC T * conwaySA T)) +
      (u * conwaySSq T + v * (conwaySA T * conwaySB T)) =
      (3 * u + v) * conwaySSq T := by
    rw [conwaySSq_apply]
    ring
  rw [hsum]

/-- Any point with constant Shinagawa coefficients $(u, v)$ satisfies $3u + v \neq 0$. -/
theorem hasConstantShinagawaCoeffs_ne_zero {T : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    {X : EuclideanSpace ℝ (Fin 2)} {u v : ℝ}
    (hX : HasConstantShinagawaCoeffs T X u v) : 3 * u + v ≠ 0 :=
  left_ne_zero_of_mul ((hasConstantShinagawaCoeffs_iff T X u v).mp hX).1

/-- No point can have constant Shinagawa coefficients $(0, 0)$. -/
theorem not_hasConstantShinagawaCoeffs_zero_zero
    (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) (X : EuclideanSpace ℝ (Fin 2)) :
    ¬ HasConstantShinagawaCoeffs T X 0 0 := by
  intro hX
  have huv := hasConstantShinagawaCoeffs_ne_zero hX
  norm_num at huv

private lemma orthocenter_eq_three_centroid_sub_two_circumcenter
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    t.orthocenter = (3 : ℝ) • t.centroid - (2 : ℝ) • t.circumcenter := by
  have hHO : t.orthocenter -ᵥ t.circumcenter = (3 : ℝ) • (t.centroid -ᵥ t.circumcenter) :=
    EuclideanGeometry.orthocenter_vsub_circumcenter t
  simp only [vsub_eq_sub] at hHO
  calc
    t.orthocenter = (t.orthocenter - t.circumcenter) + t.circumcenter := by abel
    _ = (3 : ℝ) • (t.centroid - t.circumcenter) + t.circumcenter := by rw [hHO]
    _ = (3 : ℝ) • t.centroid - (2 : ℝ) • t.circumcenter := by module

/-- For any non-degenerate planar triangle $t$, if $X$ has constant Shinagawa coefficients
$(u, v)$, then $\overrightarrow{GX} = \frac{2v}{3u + v} \overrightarrow{OG}$. -/
theorem shinagawa_vector_GX_general
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {X : EuclideanSpace ℝ (Fin 2)} {u v : ℝ}
    (hX : HasConstantShinagawaCoeffs t.points X u v) :
    X - t.centroid = (2 * v / (3 * u + v)) • (t.centroid - t.circumcenter) := by
  rcases (hasConstantShinagawaCoeffs_iff t.points X u v).mp hX with ⟨hprod, hsmul⟩
  have huv : 3 * u + v ≠ 0 := left_ne_zero_of_mul hprod
  have hS2 : conwaySSq t.points ≠ 0 := right_ne_zero_of_mul hprod
  rw [bary_shinagawa_combination t u v] at hsmul
  have hH := orthocenter_eq_three_centroid_sub_two_circumcenter t
  have hdiff : ((3 * u + v) * conwaySSq t.points) • (X - t.centroid) =
      ((2 * v) * conwaySSq t.points) • (t.centroid - t.circumcenter) := by
    calc
      ((3 * u + v) * conwaySSq t.points) • (X - t.centroid)
        = ((3 * u + v) * conwaySSq t.points) • X -
            ((3 * u + v) * conwaySSq t.points) • t.centroid := by module
      _ = conwaySSq t.points • ((3 * u) • t.centroid + v • t.orthocenter) -
            ((3 * u + v) * conwaySSq t.points) • t.centroid := by rw [hsmul]
      _ = conwaySSq t.points •
            ((3 * u) • t.centroid + v • ((3 : ℝ) • t.centroid - (2 : ℝ) • t.circumcenter)) -
            ((3 * u + v) * conwaySSq t.points) • t.centroid := by rw [hH]
      _ = ((2 * v) * conwaySSq t.points) • (t.centroid - t.circumcenter) := by module
  have hscaled := congrArg (((3 * u + v) * conwaySSq t.points)⁻¹ • ·) hdiff
  rw [smul_smul, inv_mul_cancel₀ hprod, one_smul, smul_smul] at hscaled
  have hcoeff : ((3 * u + v) * conwaySSq t.points)⁻¹ * ((2 * v) * conwaySSq t.points) =
      2 * v / (3 * u + v) := by
    field_simp [huv, hS2]
  rwa [hcoeff] at hscaled

/-- For any non-degenerate triangle inscribed in $\mathbb{S}^1(O, 1)$ ($O = (0, 0)$), if $X$ has
constant Shinagawa coefficients $(u, v)$, then
$\overrightarrow{GX} = \frac{2v}{3u + v} \overrightarrow{OG}$. -/
theorem shinagawa_vector_GX {T : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    {X : EuclideanSpace ℝ (Fin 2)} {u v : ℝ}
    (hT : AffineIndependent ℝ T) (hS : IsInscribedUnitSphere T)
    (hX : HasConstantShinagawaCoeffs T X u v) :
    X - Finset.univ.centroid ℝ T =
      (2 * v / (3 * u + v)) • (Finset.univ.centroid ℝ T - 0) := by
  let t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) := ⟨T, hT⟩
  have hO : t.circumcenter = 0 := triangle_circumcenter_eq_zero t hS
  simpa [t, Affine.Simplex.centroid, hO] using shinagawa_vector_GX_general t hX

/-- Finite $\lambda$-conversion $\tau(u, v) = \frac{u + v}{3u + v}$ for $3u + v \neq 0$. -/
noncomputable def shinagawaLambda (u v : ℝ) : ℝ :=
  (u + v) / (3 * u + v)

/-- Function-level unfolding of `shinagawaLambda`. -/
theorem shinagawaLambda_def :
    shinagawaLambda = fun u v : ℝ ↦ (u + v) / (3 * u + v) := by
  rfl

/-- Pointwise evaluation formula for `shinagawaLambda`. -/
theorem shinagawaLambda_apply (u v : ℝ) :
    shinagawaLambda u v = (u + v) / (3 * u + v) := by
  rfl

/-- Extended conversion $\tau : \mathbb{R}^2 \setminus \{(0, 0)\} \to \mathbb{R} \cup \{\infty\}$
sending $(u, v)$ to $\frac{u + v}{3u + v}$ when $3u + v \neq 0$ and to $\infty$ (`⊤ : WithTop ℝ`)
when $3u + v = 0$. -/
noncomputable def shinagawaTau (u v : ℝ) : WithTop ℝ :=
  if 3 * u + v = 0 then ⊤ else ↑(shinagawaLambda u v)

/-- Function-level unfolding of `shinagawaTau`. -/
theorem shinagawaTau_def :
    shinagawaTau = fun u v : ℝ ↦ if 3 * u + v = 0 then ⊤ else ↑(shinagawaLambda u v) := by
  rfl

/-- Pointwise evaluation formula for `shinagawaTau`. -/
theorem shinagawaTau_apply (u v : ℝ) :
    shinagawaTau u v = if 3 * u + v = 0 then ⊤ else ↑(shinagawaLambda u v) := by
  rfl

/-- Evaluation of `shinagawaTau` away from the line at infinity $3u + v = 0$. -/
@[simp]
theorem shinagawaTau_of_ne_zero {u v : ℝ} (huv : 3 * u + v ≠ 0) :
    shinagawaTau u v = ↑(shinagawaLambda u v) := by
  simp [shinagawaTau, huv]

/-- Evaluation of `shinagawaTau` on the line at infinity $3u + v = 0$. -/
@[simp]
theorem shinagawaTau_of_eq_zero {u v : ℝ} (huv : 3 * u + v = 0) :
    shinagawaTau u v = ⊤ := by
  simp [shinagawaTau, huv]

/-- Nonzero scalar rescaling invariance of `shinagawaTau`. -/
theorem shinagawaTau_smul {k u v : ℝ} (hk : k ≠ 0) :
    shinagawaTau (k * u) (k * v) = shinagawaTau u v := by
  have hlin : 3 * (k * u) + k * v = k * (3 * u + v) := by ring
  by_cases huv : 3 * u + v = 0
  · have hkuv : 3 * (k * u) + k * v = 0 := by rw [hlin, huv, mul_zero]
    rw [shinagawaTau_of_eq_zero hkuv, shinagawaTau_of_eq_zero huv]
  · have hkuv : 3 * (k * u) + k * v ≠ 0 := by rw [hlin]; exact mul_ne_zero hk huv
    rw [shinagawaTau_of_ne_zero hkuv, shinagawaTau_of_ne_zero huv]
    congr 1
    simp only [shinagawaLambda_apply]
    field_simp [hk, huv]

/-- For $(u, v) \neq (0, 0)$, $\tau(u, v) = \infty$ if and only if $(u, v)$ is a nonzero scalar
multiple of $(1, -3)$. -/
theorem shinagawaTau_eq_top_iff {u v : ℝ} (huv : u ≠ 0 ∨ v ≠ 0) :
    shinagawaTau u v = ⊤ ↔ ∃ k : ℝ, k ≠ 0 ∧ u = k * 1 ∧ v = k * (-3) := by
  constructor
  · intro htop
    have h3 : 3 * u + v = 0 := by
      by_contra hne
      rw [shinagawaTau_of_ne_zero hne] at htop
      exact WithTop.coe_ne_top htop
    have hu : u ≠ 0 := by
      intro hu0
      have hv0 : v = 0 := by linarith
      rcases huv with hu' | hv'
      · exact hu' hu0
      · exact hv' hv0
    exact ⟨u, hu, by ring, by linarith⟩
  · rintro ⟨k, _, rfl, rfl⟩
    exact shinagawaTau_of_eq_zero (by ring)

/-- If a center $X$ has constant Shinagawa coefficients $(u, v)$ on a non-degenerate triangle
inscribed in $\mathbb{S}^1(O, 1)$, then $X = P_{\tau(u, v)}$ where
$\tau(u, v) = \frac{u + v}{3u + v}$. -/
theorem shinagawa_eq_pLambdaPoint {T : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    {X : EuclideanSpace ℝ (Fin 2)} {u v : ℝ}
    (hT : AffineIndependent ℝ T) (hS : IsInscribedUnitSphere T)
    (hX : HasConstantShinagawaCoeffs T X u v) :
    X = pLambdaPoint T (shinagawaLambda u v) := by
  have huv : 3 * u + v ≠ 0 := hasConstantShinagawaCoeffs_ne_zero hX
  have hGX := shinagawa_vector_GX hT hS hX
  have hG : Finset.univ.centroid ℝ T = pLambdaPoint T ((3 : ℕ)⁻¹ : ℝ) :=
    (pLambdaPoint_inv_nat_eq_centroid (by decide : 0 < 3) T).symm
  have hX_eq : X = (1 + 2 * v / (3 * u + v)) • Finset.univ.centroid ℝ T := by
    calc
      X = (X - Finset.univ.centroid ℝ T) + Finset.univ.centroid ℝ T := by abel
      _ = (2 * v / (3 * u + v)) • (Finset.univ.centroid ℝ T - 0) +
            Finset.univ.centroid ℝ T := by rw [hGX]
      _ = (1 + 2 * v / (3 * u + v)) • Finset.univ.centroid ℝ T := by module
  rw [hX_eq, hG, pLambdaPoint_def, pLambdaPoint_def, shinagawaLambda_apply, smul_smul]
  congr 1
  push_cast
  field_simp [huv]
  ring

/-- General affine Euler-line converse: for any non-degenerate planar triangle $t$ and constants
$u, v \in \mathbb{R}$ with $3u + v \neq 0$, the Euler-line point
$\mathrm{lineMap}\ O\ H\ \tau(u, v)$ has constant Shinagawa coefficients $(u, v)$. -/
theorem hasConstantShinagawaCoeffs_of_affine_euler
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {u v : ℝ} (huv : 3 * u + v ≠ 0) :
    HasConstantShinagawaCoeffs t.points
      (AffineMap.lineMap t.circumcenter t.orthocenter (shinagawaLambda u v)) u v := by
  rw [hasConstantShinagawaCoeffs_iff]
  have hS2 : conwaySSq t.points ≠ 0 :=
    (conwaySSq_pos_of_affineIndependent t.independent).ne'
  refine ⟨mul_ne_zero huv hS2, ?_⟩
  rw [bary_shinagawa_combination t u v, AffineMap.lineMap_apply_module, shinagawaLambda_apply]
  have hH := orthocenter_eq_three_centroid_sub_two_circumcenter t
  have h1 : ((3 * u + v) * conwaySSq t.points) * (1 - (u + v) / (3 * u + v)) =
      conwaySSq t.points * (2 * u) := by
    field_simp [huv]
    ring
  have h2 : ((3 * u + v) * conwaySSq t.points) * ((u + v) / (3 * u + v)) =
      conwaySSq t.points * (u + v) := by
    field_simp [huv]
  rw [smul_add, smul_smul, smul_smul, h1, h2, hH]
  module

/-- Inscribed unit-circle converse: for any non-degenerate triangle $T$ inscribed in
$\mathbb{S}^1(O, 1)$ and any $\lambda \in \mathbb{R}$, $P_\lambda$ has constant Shinagawa
coefficients $(1 - \lambda, 3\lambda - 1)$ with $\tau(1 - \lambda, 3\lambda - 1) = \lambda$. -/
theorem hasConstantShinagawaCoeffs_pLambdaPoint {T : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hT : AffineIndependent ℝ T) (hS : IsInscribedUnitSphere T) (lam : ℝ) :
    HasConstantShinagawaCoeffs T (pLambdaPoint T lam) (1 - lam) (3 * lam - 1) ∧
      shinagawaLambda (1 - lam) (3 * lam - 1) = lam := by
  have huv : 3 * (1 - lam) + (3 * lam - 1) ≠ 0 := by
    intro h
    linarith
  have hlam : shinagawaLambda (1 - lam) (3 * lam - 1) = lam := by
    simp only [shinagawaLambda_apply]
    ring
  refine ⟨?_, hlam⟩
  let t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) := ⟨T, hT⟩
  have hEuler := hasConstantShinagawaCoeffs_of_affine_euler t huv
  have hO : t.circumcenter = 0 := triangle_circumcenter_eq_zero t hS
  have hH : t.orthocenter = pLambdaPoint T 1 := (pLambdaPoint_one_eq_triangle_orthocenter t hS).symm
  have hpt : AffineMap.lineMap t.circumcenter t.orthocenter
      (shinagawaLambda (1 - lam) (3 * lam - 1)) = pLambdaPoint T lam := by
    rw [hlam, AffineMap.lineMap_apply_module, hO, hH]
    simp [pLambdaPoint_def]
  simpa [t, hpt] using hEuler

/-- ETC center $X_2 = G$ (centroid) has constant Shinagawa coefficients $(1, 0)$, converting to
$\tau(1, 0) = 1/3$ (and coinciding with $P_{1/3}$ when inscribed in $\mathbb{S}^1(O, 1)$). -/
theorem etcX2_centroid_shinagawa (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    shinagawaLambda 1 0 = 1 / 3 ∧
      HasConstantShinagawaCoeffs t.points t.centroid 1 0 ∧
      (IsInscribedUnitSphere t.points → t.centroid = pLambdaPoint t.points (1 / 3)) := by
  have hlam : shinagawaLambda 1 0 = 1 / 3 := by
    simp only [shinagawaLambda_apply]
    norm_num
  refine ⟨hlam, ?_, fun _ ↦ ?_⟩
  · have hEuler := hasConstantShinagawaCoeffs_of_affine_euler t (by norm_num : 3 * (1 : ℝ) + 0 ≠ 0)
    have hH := orthocenter_eq_three_centroid_sub_two_circumcenter t
    have hpt : AffineMap.lineMap t.circumcenter t.orthocenter (shinagawaLambda 1 0) =
        t.centroid := by
      rw [hlam, AffineMap.lineMap_apply_module, hH]
      module
    rwa [hpt] at hEuler
  · have hG := (pLambdaPoint_inv_nat_eq_centroid (by decide : 0 < 3) t.points).symm
    simpa [Affine.Simplex.centroid, one_div] using hG

/-- ETC center $X_3 = O$ (circumcenter) has constant Shinagawa coefficients $(1, -1)$, converting
to $\tau(1, -1) = 0$ (and coinciding with $P_0 = 0$ when inscribed in $\mathbb{S}^1(O, 1)$). -/
theorem etcX3_circumcenter_shinagawa (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    shinagawaLambda 1 (-1) = 0 ∧
      HasConstantShinagawaCoeffs t.points t.circumcenter 1 (-1) ∧
      (IsInscribedUnitSphere t.points → t.circumcenter = pLambdaPoint t.points 0) := by
  have hlam : shinagawaLambda 1 (-1) = 0 := by
    simp only [shinagawaLambda_apply]
    norm_num
  refine ⟨hlam, ?_, fun hS ↦ ?_⟩
  · have hEuler :=
      hasConstantShinagawaCoeffs_of_affine_euler t (by norm_num : 3 * (1 : ℝ) + -1 ≠ 0)
    rwa [hlam, AffineMap.lineMap_apply_zero] at hEuler
  · rw [triangle_circumcenter_eq_zero t hS, pLambdaPoint_zero]

/-- ETC center $X_4 = H$ (orthocenter) has constant Shinagawa coefficients $(0, 1)$, converting
to $\tau(0, 1) = 1$ (and coinciding with $P_1$ when inscribed in $\mathbb{S}^1(O, 1)$). -/
theorem etcX4_orthocenter_shinagawa (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    shinagawaLambda 0 1 = 1 ∧
      HasConstantShinagawaCoeffs t.points t.orthocenter 0 1 ∧
      (IsInscribedUnitSphere t.points → t.orthocenter = pLambdaPoint t.points 1) := by
  have hlam : shinagawaLambda 0 1 = 1 := by
    simp only [shinagawaLambda_apply]
    norm_num
  refine ⟨hlam, ?_, fun hS ↦ ?_⟩
  · have hEuler :=
      hasConstantShinagawaCoeffs_of_affine_euler t (by norm_num : 3 * (0 : ℝ) + 1 ≠ 0)
    rwa [hlam, AffineMap.lineMap_apply_one] at hEuler
  · exact (pLambdaPoint_one_eq_triangle_orthocenter t hS).symm

/-- ETC center $X_5 = N$ (nine-point center) has constant Shinagawa coefficients $(1, 1)$,
converting to $\tau(1, 1) = 1/2$ (and coinciding with $P_{1/2}$ when inscribed in
$\mathbb{S}^1(O, 1)$). -/
theorem etcX5_ninePointCenter_shinagawa (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    shinagawaLambda 1 1 = 1 / 2 ∧
      HasConstantShinagawaCoeffs t.points t.ninePointCircle.center 1 1 ∧
      (IsInscribedUnitSphere t.points →
        t.ninePointCircle.center = pLambdaPoint t.points (1 / 2)) := by
  have hlam : shinagawaLambda 1 1 = 1 / 2 := by
    simp only [shinagawaLambda_apply]
    norm_num
  refine ⟨hlam, ?_, fun hS ↦ ?_⟩
  · have hEuler :=
      hasConstantShinagawaCoeffs_of_affine_euler t (by norm_num : 3 * (1 : ℝ) + 1 ≠ 0)
    have hpt : AffineMap.lineMap t.circumcenter t.orthocenter (shinagawaLambda 1 1) =
        t.ninePointCircle.center := by
      rw [hlam, triangle_ninePointCircle_center_eq_midpoint t, AffineMap.lineMap_apply_module,
        midpoint_eq_smul_add, invOf_eq_inv]
      module
    rwa [hpt] at hEuler
  · exact (pLambdaPoint_half_eq_triangle_ninePointCenter t hS).symm

/-- ETC center $X_{20} = L$ (the de Longchamps point, reflection of $H$ across $O$) has constant
Shinagawa coefficients $(1, -2)$, converting to $\tau(1, -2) = -1$ (and coinciding with $P_{-1}$
when inscribed in $\mathbb{S}^1(O, 1)$). -/
theorem etcX20_deLongchamps_shinagawa (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    shinagawaLambda 1 (-2) = -1 ∧
      HasConstantShinagawaCoeffs t.points
        (AffineMap.homothety t.circumcenter (-1 : ℝ) t.orthocenter) 1 (-2) ∧
      (IsInscribedUnitSphere t.points →
        AffineMap.homothety t.circumcenter (-1 : ℝ) t.orthocenter =
          pLambdaPoint t.points (-1)) := by
  have hlam : shinagawaLambda 1 (-2) = -1 := by
    simp only [shinagawaLambda_apply]
    norm_num
  refine ⟨hlam, ?_, fun hS ↦ ?_⟩
  · have hEuler :=
      hasConstantShinagawaCoeffs_of_affine_euler t (by norm_num : 3 * (1 : ℝ) + -2 ≠ 0)
    have hpt : AffineMap.lineMap t.circumcenter t.orthocenter (shinagawaLambda 1 (-2)) =
        AffineMap.homothety t.circumcenter (-1 : ℝ) t.orthocenter := by
      rw [hlam, AffineMap.lineMap_apply_module, AffineMap.homothety_apply]
      simp only [vsub_eq_sub, vadd_eq_add]
      module
    rwa [hpt] at hEuler
  · rw [AffineMap.homothety_apply, triangle_circumcenter_eq_zero t hS,
      ← pLambdaPoint_one_eq_triangle_orthocenter t hS]
    simp

/-- ETC center $X_{30}$ (the Euler infinity point) has constant Shinagawa coefficients $(1, -3)$
satisfying $3u + v = 0$, so $\tau(1, -3) = \infty$ (`⊤`), its homogeneous barycentric weights sum
to `0`, and its weighted vector combination equals $-2 S^2 (H - O)$. -/
theorem etcX30_eulerInfinity_shinagawa (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    shinagawaTau 1 (-3) = ⊤ ∧
      (1 * conwaySSq t.points + -3 * (conwaySB t.points * conwaySC t.points)) +
        (1 * conwaySSq t.points + -3 * (conwaySC t.points * conwaySA t.points)) +
        (1 * conwaySSq t.points + -3 * (conwaySA t.points * conwaySB t.points)) = 0 ∧
      (1 * conwaySSq t.points + -3 * (conwaySB t.points * conwaySC t.points)) • t.points 0 +
        (1 * conwaySSq t.points + -3 * (conwaySC t.points * conwaySA t.points)) • t.points 1 +
        (1 * conwaySSq t.points + -3 * (conwaySA t.points * conwaySB t.points)) • t.points 2 =
        (-2 * conwaySSq t.points) • (t.orthocenter -ᵥ t.circumcenter) ∧
      (IsInscribedUnitSphere t.points →
        (1 * conwaySSq t.points + -3 * (conwaySB t.points * conwaySC t.points)) • t.points 0 +
          (1 * conwaySSq t.points + -3 * (conwaySC t.points * conwaySA t.points)) •
            t.points 1 +
          (1 * conwaySSq t.points + -3 * (conwaySA t.points * conwaySB t.points)) •
            t.points 2 =
          (-2 * conwaySSq t.points) • (t.points 0 + t.points 1 + t.points 2)) := by
  have hvec :
      (1 * conwaySSq t.points + -3 * (conwaySB t.points * conwaySC t.points)) • t.points 0 +
        (1 * conwaySSq t.points + -3 * (conwaySC t.points * conwaySA t.points)) • t.points 1 +
        (1 * conwaySSq t.points + -3 * (conwaySA t.points * conwaySB t.points)) • t.points 2 =
        (-2 * conwaySSq t.points) • (t.orthocenter -ᵥ t.circumcenter) := by
    rw [bary_shinagawa_combination t 1 (-3), orthocenter_eq_three_centroid_sub_two_circumcenter t]
    simp only [vsub_eq_sub]
    module
  refine ⟨shinagawaTau_of_eq_zero (by norm_num), ?_, hvec, fun hS ↦ ?_⟩
  · rw [conwaySSq_apply]
    ring
  · rw [hvec, triangle_circumcenter_eq_zero t hS, ← pLambdaPoint_one_eq_triangle_orthocenter t hS,
      vsub_eq_sub, sub_zero, pLambdaPoint_def, one_smul, Fin.sum_univ_three, add_assoc]

/-- ETC center $X_{140}$ (the midpoint of $X_3 = O$ and $X_5 = N$) has constant Shinagawa
coefficients $(3, -1)$, converting to $\tau(3, -1) = 1/4$ (and coinciding with $P_{1/4}$ when
inscribed in $\mathbb{S}^1(O, 1)$). -/
theorem etcX140_midpointX3X5_shinagawa (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    shinagawaLambda 3 (-1) = 1 / 4 ∧
      HasConstantShinagawaCoeffs t.points
        (midpoint ℝ t.circumcenter t.ninePointCircle.center) 3 (-1) ∧
      (IsInscribedUnitSphere t.points →
        midpoint ℝ t.circumcenter t.ninePointCircle.center = pLambdaPoint t.points (1 / 4)) := by
  have hlam : shinagawaLambda 3 (-1) = 1 / 4 := by
    simp only [shinagawaLambda_apply]
    norm_num
  have hmid : midpoint ℝ t.circumcenter t.ninePointCircle.center =
      AffineMap.lineMap t.circumcenter t.orthocenter (1 / 4 : ℝ) := by
    rw [triangle_ninePointCircle_center_eq_midpoint t, midpoint_eq_smul_add, midpoint_eq_smul_add,
      AffineMap.lineMap_apply_module, invOf_eq_inv]
    module
  refine ⟨hlam, ?_, fun hS ↦ ?_⟩
  · have hEuler :=
      hasConstantShinagawaCoeffs_of_affine_euler t (by norm_num : 3 * (3 : ℝ) + -1 ≠ 0)
    rwa [hlam, ← hmid] at hEuler
  · rw [hmid, AffineMap.lineMap_apply_module, triangle_circumcenter_eq_zero t hS,
      ← pLambdaPoint_one_eq_triangle_orthocenter t hS]
    simp [pLambdaPoint_def]

/-- Concrete non-degenerate triangle witness inscribed in $\mathbb{S}^1(O, 1)$ with rational
Pythagorean vertices $T_0 = (1, 0)$, $T_1 = (3/5, 4/5)$, $T_2 = (-4/5, 3/5)$. -/
noncomputable def sampleInscribedTriangle : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![3 / 5, 4 / 5]
  | 2 => WithLp.toLp 2 ![-4 / 5, 3 / 5]

/-- Function-level unfolding of `sampleInscribedTriangle`. -/
theorem sampleInscribedTriangle_def :
    sampleInscribedTriangle = fun i : Fin 3 ↦ match i with
      | 0 => WithLp.toLp 2 ![1, 0]
      | 1 => WithLp.toLp 2 ![3 / 5, 4 / 5]
      | 2 => WithLp.toLp 2 ![-4 / 5, 3 / 5] := by
  rfl

/-- `sampleInscribedTriangle` is inscribed in the unit circle and affinely independent. -/
theorem sampleInscribedTriangle_valid :
    IsInscribedUnitSphere sampleInscribedTriangle ∧
      AffineIndependent ℝ sampleInscribedTriangle := by
  have hS : IsInscribedUnitSphere sampleInscribedTriangle := by
    rw [isInscribedUnitSphere_iff]
    intro i
    have hsq : ‖sampleInscribedTriangle i‖ ^ 2 = 1 := by
      fin_cases i <;>
        norm_num [sampleInscribedTriangle, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    nlinarith [norm_nonneg (sampleInscribedTriangle i)]
  have hinj : Function.Injective sampleInscribedTriangle := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first | rfl | exfalso
    all_goals
      have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
      norm_num [sampleInscribedTriangle] at h0
  exact ⟨hS, affineIndependent_of_isInscribedUnitSphere hinj hS⟩

/-- Sharpness and non-vacuity witness on `sampleInscribedTriangle`: the centroid has constant
Shinagawa coefficients $(1, 0)$, whereas vertex $T_0$ fails constant Shinagawa coefficients
$(1, 0)$ and no point satisfies $(0, 0)$ coefficients. -/
theorem sampleInscribedTriangle_shinagawa_witness :
    HasConstantShinagawaCoeffs sampleInscribedTriangle
        (Finset.univ.centroid ℝ sampleInscribedTriangle) 1 0 ∧
      ¬ HasConstantShinagawaCoeffs sampleInscribedTriangle (sampleInscribedTriangle 0) 1 0 ∧
      ¬ HasConstantShinagawaCoeffs sampleInscribedTriangle
        (Finset.univ.centroid ℝ sampleInscribedTriangle) 0 0 := by
  let t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
    ⟨sampleInscribedTriangle, sampleInscribedTriangle_valid.2⟩
  refine ⟨(etcX2_centroid_shinagawa t).2.1, fun h0 ↦ ?_,
    not_hasConstantShinagawaCoeffs_zero_zero sampleInscribedTriangle _⟩
  have heq := shinagawa_eq_pLambdaPoint
    sampleInscribedTriangle_valid.2 sampleInscribedTriangle_valid.1 h0
  have hlam : shinagawaLambda 1 0 = (1 / 3 : ℝ) := (etcX2_centroid_shinagawa t).1
  rw [hlam, pLambdaPoint_def, Fin.sum_univ_three] at heq
  have hx := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
  norm_num [sampleInscribedTriangle] at hx

end Papers.arxiv_2509_10460
